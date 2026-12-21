//! `UmemConfig` validation: the geometry the rings and the UMEM accept.

pub mod observations;

use vesper_warp_umem::UmemConfig;

#[test]
fn config_validation_rejects_bad_geometry() {
    crate::observations::collect("config/config_validation_rejects_bad_geometry", || {
        crate::observations::sample("defaults", &UmemConfig::default().validate().is_ok());
        let base = UmemConfig::with_frames(64);
        let cases = [
            UmemConfig {
                frame_count: 0,
                ..base
            },
            UmemConfig {
                frame_size: 3000,
                ..base
            },
            UmemConfig {
                frame_size: 1024,
                ..base
            },
            UmemConfig {
                frame_size: 65536,
                ..base
            },
            UmemConfig {
                headroom: 4096 - 63,
                ..base
            },
            UmemConfig {
                fill_size: 32,
                ..base
            },
            UmemConfig {
                rx_size: 100,
                ..base
            },
            UmemConfig { tx_size: 0, ..base },
        ];
        for bad in cases {
            crate::observations::sample("invalid", &bad.validate());
        }
        crate::observations::sample(
            "headroom boundary",
            &UmemConfig {
                headroom: 4096 - 64,
                ..base
            }
            .validate()
            .is_ok(),
        );
        crate::observations::sample("chunk base", &base.chunk_base(3));
    })
}
