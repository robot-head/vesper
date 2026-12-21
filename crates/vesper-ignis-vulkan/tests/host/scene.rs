//! Real compute dispatches, replay, slot retirement and GPU readback.

pub mod observations;

mod common;
use common::{device, record_validation};
use vesper_ignis_vulkan::VulkanError;
use vesper_ignis_vulkan::scene::*;

const WIDTH: u32 = 33;
const HEIGHT: u32 = 17;
const TIMEOUT_NS: u64 = 30_000_000_000;
const RGBA_BYTES: usize = 4;
const BACK: Triangle = Triangle {
    vertices: [[-1., -1., 0.], [3., -1., 0.], [-1., 3., 0.]],
    albedo: [0., 0., 1.],
};
const FRONT: Triangle = Triangle {
    vertices: [[-0.2, -0.2, 0.], [0.2, -0.2, 0.], [0., 0.2, 0.]],
    albedo: [1., 0., 0.],
};
const WALL: Instance = Instance {
    position: [0., 0., 0.5],
    velocity: [0.; 3],
    first: 0,
    count: 1,
    occluder: true,
};
const OBJECT: Instance = Instance {
    position: [0., 0., 0.75],
    velocity: [0., 0., -0.25],
    first: 1,
    count: 1,
    occluder: false,
};

#[cfg(target_os = "linux")]
#[test]
fn pulse_load_failure_retry_and_gpu_notification() {
    use std::fs::OpenOptions;
    use std::io::Write;
    use stream::AssetStream;
    use vesper_ignis_vulkan::pulse::SyncFdWaiter;
    use vesper_pulse::select::Preference;

    let Some(device) = device() else { return };
    crate::observations::collect(
        "scene/pulse_load_failure_retry_and_gpu_notification",
        || {
            let path = std::env::temp_dir().join(format!("ignis-scene-{}.bin", std::process::id()));
            let mut file = OpenOptions::new()
                .create_new(true)
                .read(true)
                .write(true)
                .open(&path)
                .unwrap();
            std::fs::remove_file(path).unwrap();
            let prefix = b"scene";
            file.write_all(prefix).unwrap();
            for word in BACK.vertices.into_iter().flatten().chain(BACK.albedo) {
                file.write_all(&word.to_le_bytes()).unwrap();
            }
            let mut stream = AssetStream::new(2, Preference::Auto).unwrap();
            eprintln!("{}", stream.report());
            let start = prefix.len() as u64;
            crate::observations::sample(
                "request overflow",
                &stream.request(&file, u64::MAX, 1, &[WALL]).is_err(),
            );
            let short = stream.request(&file, start, 2, &[WALL]).unwrap();
            let valid = stream.request(&file, start, 1, &[WALL]).unwrap();
            crate::observations::pair(
                "pending",
                &stream.request(&file, start, 1, &[WALL]),
                &Err(VulkanError::Pending),
            );
            let mut scene = None;
            let mut rejected = false;
            while stream.pending() != 0 {
                let batch = stream.poll(true);
                crate::observations::sample("batch error", &batch.error);
                for item in batch.completed {
                    if item.id == short {
                        crate::observations::sample(
                            "short read",
                            &matches!(item.result, Err(VulkanError::OutOfBounds(_))),
                        );
                        rejected = true;
                    } else {
                        crate::observations::pair("completed id", &item.id, &valid);
                        scene = Some(item.result.unwrap());
                    }
                }
            }
            crate::observations::sample("retry accepted", &rejected);
            let retry = stream.request(&file, start, 1, &[WALL]).unwrap();
            drop(file);
            let item = stream.poll(true).completed.pop().unwrap();
            crate::observations::pair("retried id", &item.id, &retry);
            item.result.unwrap();

            let mut renderer = Renderer::new(&device, SceneConfig::new(1, 1, 1, 1)).unwrap();
            let mut waiter = SyncFdWaiter::new(1).unwrap();
            let scene = scene.unwrap();
            let frame = renderer.submit(&scene, 0.).unwrap();
            let next = renderer.submit(&scene, 1.).unwrap();
            let token = valid.get();
            renderer.watch(frame, &mut waiter, token).unwrap();
            crate::observations::sample(
                "watch frame",
                &renderer.watch(frame, &mut waiter, token).is_err(),
            );
            crate::observations::sample(
                "watch again",
                &renderer.watch(next, &mut waiter, retry.get()).is_err(),
            );
            let start = std::time::Instant::now();
            loop {
                let received = waiter.poll(false).unwrap();
                if !received.is_empty() {
                    crate::observations::pair("notification", &received, &[token]);
                    break;
                }
                if start.elapsed() >= std::time::Duration::from_nanos(TIMEOUT_NS) {
                    panic!("notification deadline exceeded");
                }
                std::thread::yield_now();
            }
            crate::observations::pair(
                "pixels before wait",
                &renderer.pixels(frame),
                &Err(VulkanError::Pending),
            );
            renderer.watch(next, &mut waiter, retry.get()).unwrap();
            crate::observations::pair(
                "retry notification",
                &waiter.poll(true).unwrap(),
                &[retry.get()],
            );
            renderer.wait(next, TIMEOUT_NS).unwrap();
            renderer.wait(frame, TIMEOUT_NS).unwrap();
            crate::observations::pair("max depth", &renderer.farthest_depth(frame).unwrap(), &0.5);
            crate::observations::ordering("center", &renderer.pixels(frame).unwrap()[2], &128);
            drop(renderer);
            record_validation(&device);
        },
    )
}

fn center(pixels: &[u8]) -> &[u8] {
    let offset = (WIDTH * HEIGHT / 2) as usize * RGBA_BYTES;
    &pixels[offset..offset + RGBA_BYTES]
}

#[test]
fn stream_validation_is_atomic_and_bounded() {
    crate::observations::collect("scene/stream_validation_is_atomic_and_bounded", || {
        let mut bytes = Vec::new();
        for word in BACK.vertices.into_iter().flatten().chain(BACK.albedo) {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        let mut short = &bytes[..bytes.len() - 1];
        crate::observations::sample(
            "malformed scene",
            &matches!(Scene::read(&[WALL], 1, &mut short), Err(VulkanError::Io(_))),
        );
        bytes.push(7);
        let mut input = &bytes[..];
        Scene::read(&[WALL], 1, &mut input).unwrap();
        crate::observations::pair("unconsumed input", &input, &&[7]);
        crate::observations::sample(
            "invalid instance",
            &Scene::new(
                &[Instance {
                    first: u32::MAX,
                    ..WALL
                }],
                &[BACK],
            )
            .is_err(),
        );
        crate::observations::sample(
            "invalid range",
            &Scene::new(&[Instance { count: 0, ..WALL }], &[BACK]).is_err(),
        );
        crate::observations::sample(
            "invalid vertices",
            &Scene::new(
                &[Instance {
                    velocity: [f32::INFINITY; 3],
                    ..WALL
                }],
                &[BACK],
            )
            .is_err(),
        );
        crate::observations::sample(
            "invalid scene",
            &Scene::new(
                &[WALL],
                &[Triangle {
                    albedo: [f32::NAN; 3],
                    ..BACK
                }],
            )
            .is_err(),
        );
        for config in [
            SceneConfig::new(0, HEIGHT, 1, 1),
            SceneConfig::new(u32::MAX, HEIGHT, 1, 1),
            SceneConfig::new(WIDTH, HEIGHT, u32::MAX, 1),
            SceneConfig {
                slots: 0,
                ..SceneConfig::new(WIDTH, HEIGHT, 1, 1)
            },
        ] {
            crate::observations::sample("invalid plan", &ScenePlan::new(config).is_err());
        }
    })
}

#[test]
fn two_slots_motion_occlusion_and_replacement() {
    let Some(device) = device() else { return };
    crate::observations::collect("scene/two_slots_motion_occlusion_and_replacement", || {
        // Last lane of a partial second tile moves from behind to equal to in
        // front of the wall. Every intermediate instance is outside the view.
        let mut instances = [Instance {
            position: [2., 0., 0.],
            ..OBJECT
        }; 17];
        instances[0] = WALL;
        instances[16] = OBJECT;
        let mut bytes = Vec::new();
        for tri in [BACK, FRONT] {
            for word in tri.vertices.into_iter().flatten().chain(tri.albedo) {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
        }
        let scene = Scene::read(&instances, 2, &mut &bytes[..]).unwrap();
        let mut renderer = Renderer::new(&device, SceneConfig::new(WIDTH, HEIGHT, 17, 2)).unwrap();
        let hidden = renderer.submit(&scene, 0.).unwrap();
        let equal = renderer.submit(&scene, 1.).unwrap();
        crate::observations::pair(
            "pixels before wait",
            &renderer.pixels(hidden),
            &Err(VulkanError::Pending),
        );
        crate::observations::pair(
            "busy slot",
            &renderer.submit(&scene, 2.),
            &Err(VulkanError::Pending),
        );
        renderer.wait(equal, TIMEOUT_NS).unwrap();
        crate::observations::sample("equal depth", &renderer.visible(equal, 16).unwrap());
        crate::observations::pair(
            "submit busy",
            &renderer.submit(&scene, 2.),
            &Err(VulkanError::Pending),
        );
        renderer.wait(hidden, TIMEOUT_NS).unwrap();
        crate::observations::sample("hidden visibility", &renderer.visible(hidden, 0).unwrap());
        crate::observations::sample("hidden", &renderer.visible(hidden, 1).unwrap());
        crate::observations::sample("occluded", &renderer.visible(hidden, 16).unwrap());
        crate::observations::pair("depth", &renderer.farthest_depth(hidden).unwrap(), &0.5);
        crate::observations::ordering("center", &center(renderer.pixels(hidden).unwrap())[2], &128);
        crate::observations::sample("visible", &renderer.visible(equal, 17).is_err());
        crate::observations::pair(
            "bad frame",
            &renderer.submit(&scene, f32::NAN),
            &Err(VulkanError::InvalidDesc("non-finite scene time")),
        );
        crate::observations::sample("stale pixels", &renderer.pixels(hidden).is_ok());

        let front = renderer.submit(&scene, 2.).unwrap();
        crate::observations::pair(
            "stale wait",
            &renderer.wait(hidden, 0),
            &Err(VulkanError::StaleFrame),
        );
        crate::observations::pair(
            "replaced",
            &renderer.pixels(hidden),
            &Err(VulkanError::StaleFrame),
        );
        let empty = Scene::new(&[], &[]).unwrap();
        let clear = renderer.submit(&empty, 0.).unwrap();
        renderer.wait(front, TIMEOUT_NS).unwrap();
        renderer.wait(clear, TIMEOUT_NS).unwrap();
        crate::observations::sample("front visible", &renderer.visible(front, 16).unwrap());
        crate::observations::ordering(
            "front center",
            &center(renderer.pixels(front).unwrap())[0],
            &128,
        );
        crate::observations::pair("far depth", &renderer.farthest_depth(clear).unwrap(), &1.);
        crate::observations::pair(
            "clear",
            &center(renderer.pixels(clear).unwrap()),
            &&[5, 10, 20, 255],
        );
        crate::observations::sample("clear visibility", &renderer.visible(clear, 0).is_err());

        let outside = renderer.submit(&scene, 4.).unwrap();
        renderer.wait(outside, TIMEOUT_NS).unwrap();
        crate::observations::sample("outside", &renderer.visible(outside, 16).unwrap());
        drop(renderer);
        record_validation(&device);
    })
}

#[test]
fn max_depth_keeps_the_unpaired_last_column_and_row() {
    let Some(device) = device() else { return };
    crate::observations::collect(
        "scene/max_depth_keeps_the_unpaired_last_column_and_row",
        || {
            let mut renderer =
                Renderer::new(&device, SceneConfig::new(WIDTH, HEIGHT, 1, 2)).unwrap();
            for (right, bottom, expected) in [(0.95, -1., 1.), (1., -0.9, 1.), (1., -1., 0.5)] {
                let a = [-1., bottom, 0.];
                let b = [right, bottom, 0.];
                let c = [right, 1., 0.];
                let d = [-1., 1., 0.];
                let scene = Scene::new(
                    &[Instance { count: 2, ..WALL }],
                    &[
                        Triangle {
                            vertices: [a, b, c],
                            ..BACK
                        },
                        Triangle {
                            vertices: [a, c, d],
                            ..BACK
                        },
                    ],
                )
                .unwrap();
                let frame = renderer.submit(&scene, 0.).unwrap();
                renderer.wait(frame, TIMEOUT_NS).unwrap();
                crate::observations::pair(
                    "edge depth",
                    &renderer.farthest_depth(frame).unwrap(),
                    &expected,
                );
            }
            drop(renderer);
            record_validation(&device);
        },
    )
}

#[test]
fn a_secondary_ray_darkens_the_receiver() {
    let Some(device) = device() else { return };
    crate::observations::collect("scene/a_secondary_ray_darkens_the_receiver", || {
        let mut renderer = Renderer::new(&device, SceneConfig::new(WIDTH, HEIGHT, 2, 2)).unwrap();
        // At z=.1 the shadow ray from the center of the wall hits (-.2, .3).
        let blocker = Instance {
            position: [-0.2, 0.3, 0.1],
            ..OBJECT
        };
        let scene = Scene::new(&[WALL, blocker], &[BACK, FRONT]).unwrap();
        let shadow = renderer.submit(&scene, 0.).unwrap();
        renderer.wait(shadow, TIMEOUT_NS).unwrap();
        let blue = center(renderer.pixels(shadow).unwrap())[2];
        crate::observations::sample("shadow", &(37..=39).contains(&blue));
        drop(renderer);
        record_validation(&device);
    })
}

#[test]
fn offscreen_occluders_still_cast_shadows() {
    let Some(device) = device() else { return };
    crate::observations::collect("scene/offscreen_occluders_still_cast_shadows", || {
        let mut renderer = Renderer::new(&device, SceneConfig::new(WIDTH, HEIGHT, 2, 2)).unwrap();
        // At the leftmost pixel the shadow ray crosses x=-1.17 at z=0.1.
        // Keep the entire blocker beyond x=-1, then move it away from the ray.
        let blocker = Instance {
            position: [-1.17, 0.30, 0.1],
            velocity: [-1., 0., 0.],
            ..OBJECT
        };
        let small = Triangle {
            vertices: FRONT.vertices.map(|v| v.map(|x| x * 0.5)),
            ..FRONT
        };
        let scene = Scene::new(&[WALL, blocker], &[BACK, small]).unwrap();
        let blue = ((HEIGHT / 2) * WIDTH) as usize * RGBA_BYTES + 2;
        for (time, lit) in [(0., false), (1., true), (0., false)] {
            let frame = renderer.submit(&scene, time).unwrap();
            renderer.wait(frame, TIMEOUT_NS).unwrap();
            crate::observations::sample("offscreen", &renderer.visible(frame, 1).unwrap());
            crate::observations::pair("lit", &(renderer.pixels(frame).unwrap()[blue] > 128), &lit);
        }
        drop(renderer);
        record_validation(&device);
    })
}

// Run explicitly through `aspect acceptance test-vulkan-scene`. The candidate
// is an independently linked Vesper executable using Vesper-generated SPIR-V.
// This test owns only fixture serialization and the existing ash oracle.
#[test]
#[ignore = "requires the Vesper scene CLI and validated SPIR-V directory"]
fn vesper_scene_matches_ash() {
    crate::observations::collect("scene/vesper_scene_matches_ash", || {
        use std::{fs, path::PathBuf};

        const CASES: [f32; 4] = [0., 1., 2., 4.];
        const TILES_WITH_TAIL: usize = 17;
        let dir =
            PathBuf::from(std::env::var_os("VESPER_IGNIS_SCENE").expect("missing scene directory"));
        let input = dir.join("scene.bin");
        let output = dir.join("result.bin");
        const SINGLE: &str = "--scene";
        const SEQUENCE: &str = "--scene-sequence";
        const PRESENT: &str = "--scene-present";
        let invoke = |mode: &str, display: bool| {
            let mut child = common::scene_command(&dir, mode, &input, &output);
            if !display {
                child.env_remove("DISPLAY");
            }
            child.status().unwrap()
        };
        let dispatch = |mode: &str| invoke(mode, true);

        let device = device().expect("Vulkan device is required");
        let mut renderer = Renderer::new(
            &device,
            SceneConfig::new(WIDTH, HEIGHT, TILES_WITH_TAIL as u32, 2),
        )
        .unwrap();
        let mut tail = [Instance {
            position: [2., 0., 0.],
            ..OBJECT
        }; TILES_WITH_TAIL];
        tail[0] = WALL;
        tail[TILES_WITH_TAIL - 1] = OBJECT;
        let blocker = Instance {
            position: [-0.125, 0.1875, 0.25],
            ..OBJECT
        };
        let shadow = [WALL, blocker];
        let mut cases = CASES.map(|time| (&tail[..], time)).to_vec();
        cases.push((&[], 0.));
        cases.push((&shadow, 0.));
        let mut records = Vec::new();
        let mut frames = Vec::new();
        for (instances, time) in cases {
            // One range differs from the rest so a repeated read at offset zero
            // or reuse of the wrong asset would change the rendered pixels.
            let mut triangles = [BACK, FRONT];
            if time == *CASES.last().unwrap() {
                triangles[0].albedo = [0., 1., 0.];
            }
            let scene = Scene::new(instances, &triangles).unwrap();
            let frame = renderer.submit(&scene, time).unwrap();
            renderer.wait(frame, TIMEOUT_NS).unwrap();
            let mut expected = renderer.pixels(frame).unwrap().to_vec();
            for i in 0..instances.len() {
                expected.push(u8::from(renderer.visible(frame, i as u32).unwrap()));
            }
            expected.extend_from_slice(&renderer.farthest_depth(frame).unwrap().to_le_bytes());

            let mut bytes = Vec::new();
            for word in [
                WIDTH,
                HEIGHT,
                instances.len() as u32,
                time.to_bits(),
                triangles.len() as u32,
            ] {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            for instance in instances {
                for scalar in instance.position.into_iter().chain(instance.velocity) {
                    bytes.extend_from_slice(&scalar.to_le_bytes());
                }
                for word in [instance.first, instance.count, u32::from(instance.occluder)] {
                    bytes.extend_from_slice(&word.to_le_bytes());
                }
            }
            for tri in triangles {
                for scalar in tri.vertices.into_iter().flatten().chain(tri.albedo) {
                    bytes.extend_from_slice(&scalar.to_le_bytes());
                }
            }
            fs::write(&input, &bytes).unwrap();
            crate::observations::sample("single scene", &dispatch(SINGLE).success());
            let actual = fs::read(&output).unwrap();
            fs::remove_file(&output).unwrap();
            crate::observations::bytes("single pixels", &actual, &expected);
            println!(
                "PASS scene t={time}, {} instances, {} exact bytes",
                instances.len(),
                actual.len()
            );

            #[cfg(target_os = "linux")]
            if records.is_empty()
                && (std::env::var_os("VESPER_IGNIS_VULKAN_CHECK_EXPORTS").is_some()
                    || std::env::var_os("VESPER_IGNIS_VULKAN_REQUIRE_DMA_BUF").is_some())
            {
                const UNAVAILABLE: i32 = 77;
                let check_plane = || {
                    type Header = [[u8; size_of::<u32>()]; 4];
                    let frame = fs::read(&output).unwrap();
                    fs::remove_file(&output).unwrap();
                    let (layout, rendered) = frame.split_at(size_of::<Header>());
                    let words: Header = layout.as_chunks().0.try_into().unwrap();
                    let [width, height, offset, stride] = words.map(u32::from_le_bytes);
                    crate::observations::pair("plane size", &(width, height), &(WIDTH, HEIGHT));
                    crate::observations::sample("stride", &(stride >= WIDTH * RGBA_BYTES as u32));
                    crate::observations::bytes("plane bytes", rendered, &expected);
                    (offset, stride)
                };
                // OPAQUE_FD exercises allocation, layout and surviving device
                // teardown even where the kernel cannot create a DMA-BUF.
                crate::observations::sample(
                    "opaque handle",
                    &dispatch("--scene-opaque-fd").success(),
                );
                check_plane();
                println!("PASS opaque memory FD, {} exact bytes", expected.len());

                let result = Renderer::dma_buf(
                    &device,
                    SceneConfig::new(
                        WIDTH,
                        HEIGHT,
                        instances.len() as u32,
                        triangles.len() as u32,
                    ),
                    &scene,
                    time,
                    None,
                    TIMEOUT_NS,
                );
                let status = dispatch("--scene-dma-buf");
                match result {
                    Err(VulkanError::Unsupported(reason))
                        if std::env::var_os("VESPER_IGNIS_VULKAN_REQUIRE_DMA_BUF").is_none() =>
                    {
                        crate::observations::pair(
                            "unavailable",
                            &status.code(),
                            &Some(UNAVAILABLE),
                        );
                        crate::observations::sample("unavailable output", &output.exists());
                        println!("PASS DMA-BUF refusal matched ash ({reason})");
                    }
                    other => {
                        let plane = other.unwrap();
                        crate::observations::pair(
                            "plane extent",
                            &(plane.width, plane.height),
                            &(WIDTH, HEIGHT),
                        );
                        crate::observations::sample(
                            "stride bytes",
                            &(plane.stride >= WIDTH * RGBA_BYTES as u32),
                        );
                        crate::observations::sample("DMA export", &status.success());
                        crate::observations::pair(
                            "plane layout",
                            &check_plane(),
                            &(plane.offset, plane.stride),
                        );
                        println!("PASS DMA-BUF export, {} exact bytes", expected.len());
                    }
                }
            }

            let mut record = u32::try_from(bytes.len()).unwrap().to_le_bytes().to_vec();
            record.extend_from_slice(&bytes);
            records.push(record);
            frames.push(expected);
            bytes.pop();
            fs::write(&input, &bytes).unwrap();
            crate::observations::sample("short scene", &dispatch(SINGLE).code());
            crate::observations::sample("partial output", &output.exists());
        }
        // Two in-flight slots, each replaying one recorded command buffer.
        // Geometry changes on the third pair. Repeat the original scene once
        // more to exercise replacement and the unpaired final retirement.
        let mut batch = records.concat();
        batch.extend_from_slice(&records[0]);
        let mut expected = frames.concat();
        expected.extend_from_slice(&frames[0]);
        fs::write(&input, &batch).unwrap();
        crate::observations::sample("sequence", &dispatch(SEQUENCE).success());
        let actual = fs::read(&output).unwrap();
        fs::remove_file(&output).unwrap();
        crate::observations::bytes("sequence pixels", &actual, &expected);
        println!(
            "PASS two reusable scene slots, {} exact bytes",
            actual.len()
        );

        // Reuse every slot at least twice and end with a partial group for
        // the largest ring. Compare in submission order after reverse waits.
        const MAX_SLOTS: usize = 8;
        const REPLAYS: usize = 3;
        let repeated = batch.repeat(REPLAYS);
        fs::write(&input, &repeated).unwrap();
        let oracle = expected.repeat(REPLAYS);
        let ring = |slots: &str| {
            common::scene_command(&dir, SEQUENCE, &input, &output)
                .arg(slots)
                .status()
                .unwrap()
        };
        for slots in 1..=MAX_SLOTS {
            crate::observations::sample("ring", &ring(&slots.to_string()).success());
            let result = fs::read(&output).unwrap();
            fs::remove_file(&output).unwrap();
            crate::observations::pair("ring size", &result.len(), &oracle.len());
            crate::observations::bytes("ring pixels", &result, &oracle);
        }
        for invalid in ["0", "9", "10", "two"] {
            crate::observations::sample("invalid ring", &ring(invalid).code());
            crate::observations::sample("ring output", &output.exists());
        }
        println!(
            "PASS all {MAX_SLOTS} ring sizes, {} exact bytes each",
            oracle.len()
        );

        fs::write(&input, &batch).unwrap();

        #[cfg(target_os = "linux")]
        verify_streamed_assets(&dir, &records, &frames);

        #[cfg(target_os = "linux")]
        if std::env::var_os("VESPER_IGNIS_VULKAN_REQUIRE_SYNC_FD").is_some() {
            crate::observations::sample("sync fd", &dispatch("--scene-syncfd").success());
            let notified = fs::read(&output).unwrap();
            fs::remove_file(&output).unwrap();
            crate::observations::bytes("notified pixels", &notified, &expected);
            println!(
                "PASS native SYNC_FD notifications, {} exact bytes",
                notified.len()
            );
        }

        // Replay the same frames on one window. The candidate compares every X11
        // pixel with nearest-neighbor sampling of its retired RGBA lighting image.
        crate::observations::sample("invalid present", &invoke(PRESENT, false).code());
        crate::observations::sample("partial presentation", &output.exists());
        crate::observations::sample("presentation", &dispatch(PRESENT).success());
        let shown = fs::read(&output).unwrap();
        fs::remove_file(&output).unwrap();
        crate::observations::pair("presentation size", &shown.len(), &expected.len());
        crate::observations::bytes("presented pixels", &shown, &expected);
        println!(
            "PASS X11 scene replay, {} frames on one swapchain",
            records.len() + 1
        );

        // Fail after a submission is already in flight. No partial output or
        // teardown of live resources is allowed, even on malformed input.
        let mut truncated = records[0].clone();
        truncated.extend_from_slice(&records[1][..records[1].len() - 1]);
        let mut smaller = records.last().unwrap().clone();
        smaller.extend_from_slice(&records[0]);
        let mut changed = records[0].clone();
        changed.extend_from_slice(&records[0]);
        let width = records[0].len() + size_of::<u32>();
        changed[width..width + size_of::<u32>()].copy_from_slice(&(WIDTH + 1).to_le_bytes());
        let mut bad_color = records[0].clone();
        let channel = bad_color.len() - size_of::<f32>();
        bad_color[channel..].copy_from_slice(&1.5f32.to_le_bytes());
        for invalid in [truncated, smaller, changed, bad_color] {
            fs::write(&input, invalid).unwrap();
            crate::observations::sample("invalid sequence", &dispatch(SEQUENCE).code());
            crate::observations::sample("sequence output", &output.exists());
        }
        drop(renderer);
        record_validation(&device);
    })
}

#[cfg(target_os = "linux")]
fn verify_streamed_assets(dir: &std::path::Path, records: &[Vec<u8>], frames: &[Vec<u8>]) {
    use std::fs;
    const PREFIX: &[u8] = b"scene";
    const STREAM: &str = "--scene-stream";
    const EPOLL: &str = "--scene-epoll";
    const PREFIX_BYTES: usize = size_of::<u32>();
    const OFFSET_BYTES: usize = size_of::<u64>();
    const TRIANGLES: usize = 2;
    const VECTORS: usize = 4;
    const CHANNELS: usize = 3;
    const PACKED: usize = TRIANGLES * VECTORS * CHANNELS * size_of::<f32>();

    let manifest = dir.join("stream.bin");
    let assets = dir.join("triangles.bin");
    let output = dir.join("stream-out.bin");
    let mut ranges = Vec::new();
    let mut data = PREFIX.to_vec();
    for record in records {
        let end = record.len() - PACKED;
        ranges.extend_from_slice(&(data.len() as u64).to_le_bytes());
        ranges.extend_from_slice(&record[PREFIX_BYTES..end]);
        data.extend_from_slice(&record[end..]);
    }
    fs::write(&assets, &data).unwrap();
    let load = |mode: &str| {
        common::scene_command(dir, mode, &manifest, &output)
            .arg(&assets)
            .status()
            .unwrap()
    };
    let expected = frames.concat();
    for mode in [EPOLL, STREAM] {
        let mut overflow = ranges.clone();
        overflow[..OFFSET_BYTES].copy_from_slice(&u64::MAX.to_le_bytes());
        fs::write(&manifest, overflow).unwrap();
        crate::observations::sample("verify_streamed_assets.overflow", &load(mode).code());
        crate::observations::sample("verify_streamed_assets.overflow output", &output.exists());
        fs::write(&manifest, &ranges[..ranges.len() - 1]).unwrap();
        crate::observations::sample("verify_streamed_assets.short file", &load(mode).code());
        crate::observations::sample("verify_streamed_assets.short output", &output.exists());

        // Truncate the final read after earlier completions succeeded.
        // The stream may be retried after the file is restored.
        fs::write(&manifest, &ranges).unwrap();
        fs::write(&assets, &data[..data.len() - 1]).unwrap();
        crate::observations::sample("verify_streamed_assets.invalid asset", &load(mode).code());
        crate::observations::sample("verify_streamed_assets.invalid output", &output.exists());
        fs::write(&assets, &data).unwrap();
        crate::observations::sample(
            "verify_streamed_assets.streamed assets",
            &load(mode).success(),
        );
        let actual = fs::read(&output).unwrap();
        crate::observations::pair(
            "verify_streamed_assets.streamed size",
            &actual.len(),
            &expected.len(),
        );
        crate::observations::bytes("verify_streamed_assets.streamed pixels", &actual, &expected);
        fs::remove_file(&output).unwrap();
        println!("PASS Pulse {mode}, {} exact bytes", actual.len());
    }
}
