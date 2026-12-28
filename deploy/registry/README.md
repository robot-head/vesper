# Registry server

Terraform for the first real Vesper package registry, at
`libs.vesper-lang.org`: one small machine in the Google Cloud project
`robot-head`.

It creates:

- an `e2-small` Ubuntu machine with a fixed public address, gVisor's `runsc`,
  Google's `gcloud` and the Caddy web server installed, and a separate disk,
  mounted at `/var/lib/loom` and snapshotted daily, for the registry's files;
- the four daily signing keys in Cloud KMS, which the machine's service
  account may sign with and read the public half of: `loom-metadata` as an
  ECDSA P-256 key, and `loom-package`, `loom-countersign` and `loom-log` as
  Ed25519 keys;
- a network that admits HTTP and HTTPS from anywhere, and SSH only through
  Identity-Aware Proxy;
- the `A` record for the name, in the Cloudflare zone `vesper-lang.org`.

Caddy gets a certificate for the name, serves the registry's published files
and passes uploads and yanks to `loom-local`
([a public registry](../../docs/package-workflows.md#a-public-registry)), which
listens on the machine alone. The `loom-local` service starts once its programs
are copied in and the registry is made ([Starting the registry](#starting-the-registry)).
The root key is not part of this configuration; it is kept offline.

## Limits

`loom-local` takes one request at a time, so Caddy holds each request in memory
until the whole of it has come. To keep that bounded:

- only an upload that carries a token may be large, up to 4 MiB; other requests
  may be 64 KiB, and only `GET`, `HEAD` and the registry's own `POST` and `PUT`
  paths are answered;
- a client has 10 seconds to send a request's headers and 60 to send its body;
- one address may hold 32 connections at once ([`web-limits.nft`](web-limits.nft)),
  and Caddy speaks HTTP/1.1, so that is also its requests at once;
- Caddy may use 512 MiB of memory and is started again if it dies
  ([`caddy-limits.conf`](caddy-limits.conf)); `loom-local` and the compiler it
  runs may use 1300 MiB.

## Cost

About US$20 a month at list prices, most of it the machine, its disks and its
public address. The Cloud KMS keys and the snapshots are under US$1.

## What cannot be undone

Google Cloud keeps a key ring and its keys for the life of the project; only
key versions can be destroyed. Terraform refuses to destroy the keys or the
data disk.

## Applying

You need [Terraform](https://developer.hashicorp.com/terraform/install) 1.9 or
later, the [gcloud CLI](https://cloud.google.com/sdk/docs/install) signed in as
an owner of `robot-head` with billing enabled, and a Cloudflare API token that
may read the `vesper-lang.org` zone and edit its DNS records. In PowerShell:

```powershell
gcloud auth application-default login
$env:CLOUDFLARE_API_TOKEN = "<token>"
terraform -chdir=deploy/registry init
terraform -chdir=deploy/registry plan "-out=registry.tfplan"
terraform -chdir=deploy/registry apply registry.tfplan
```

Read the plan before you apply it. The `key_ring` output is the argument of
`loom-local init --kms`.

Terraform records what it created in `deploy/registry/terraform.tfstate`, which
is not committed. Keep that file: without it Terraform does not know the
resources are its own.

`cloud-init.yaml` runs at a machine's first boot, so a change to it or to a file
it carries reaches the server only when the machine is replaced, or when the
file is copied there by hand:

```powershell
terraform -chdir=deploy/registry apply "-replace=google_compute_instance.server"
```

The data disk stays and is attached to the new machine, with the registry and
the standard library catalog on it. The programs are on the boot disk, so copy
them to the new machine's `/opt/loom` again as under
[Starting the registry](#starting-the-registry), leave out `init`, and start the
service with `sudo systemctl start loom-local`.

## SSH

```powershell
gcloud compute ssh loom-registry --project=robot-head --zone=us-east1-b --tunnel-through-iap
```

## Starting the registry

Build the server's programs on a Linux x86-64 machine whose C library is no newer
than Ubuntu 24.04's, with the link directories that
[a registry in a directory](../../docs/package-workflows.md#a-registry-in-a-directory)
needs:

```sh
vesper build packages/vesper-cli -o vesper
vesper build packages/vesper-loom-local -o loom-local --link-search <crypto> --link-search <warp-keys>
vesper build packages/vesper-tool-gvisor -o vesper-gvisor
```

Copy them to the machine with `gcloud compute scp --tunnel-through-iap`, and
install them in `/opt/loom` as root, readable and executable by all.

A release may depend on `@vesper-std` packages, which the compiler finds above
the registry. Copy `packages/vesper-std` to `/var/lib/loom/share/vesper/std` and
`packages/vesper-ffi` to `/var/lib/loom/share/vesper/vesper-ffi`, both from the
commit the compiler is built from and owned by root.

Then make the registry, as the service's account. `<ring>` is the `key_ring`
output:

```sh
sudo -u loom env HOME=/var/lib/loom/home /opt/loom/loom-local root-request /var/lib/loom/registry --kms <ring>
```

Copy `/var/lib/loom/registry/root.request` to the machine that keeps the root
key, sign it there with `vesper-loom-root`, and copy the `root.json` it writes
back. Then:

```sh
sudo -u loom env HOME=/var/lib/loom/home /opt/loom/loom-local init /var/lib/loom/registry --kms <ring> --root root.json --public-url https://libs.vesper-lang.org
sudo -u loom /opt/loom/loom-local grant /var/lib/loom/registry <owner>/<repository> @<owner>/<package>
sudo systemctl start loom-local
journalctl -u loom-local
```

The service's log prints the `[registries.default]` table that consumers put in
`Loom.toml`. `grant` needs no restart.
