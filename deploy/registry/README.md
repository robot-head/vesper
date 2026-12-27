# Registry server

Terraform for the first real Vesper package registry, at
`libs.vesper-lang.org`: one small machine in the Google Cloud project
`robot-head`.

It creates:

- an `e2-small` Ubuntu machine with a fixed public address, gVisor's `runsc`
  installed and a separate disk, mounted at `/var/lib/loom` and snapshotted
  daily, for the registry's files;
- the four daily signing keys in Cloud KMS, which the machine's service
  account may sign with and read the public half of: `loom-metadata` as an
  ECDSA P-256 key, and `loom-package`, `loom-countersign` and `loom-log` as
  Ed25519 keys;
- a network that admits HTTP and HTTPS from anywhere, and SSH only through
  Identity-Aware Proxy;
- the `A` record for the name, in the Cloudflare zone `vesper-lang.org`.

It puts no registry service on the machine, so nothing answers at the name.
The folder registry (`packages/vesper-loom-local`) is not fit to serve the
public: it listens on 127.0.0.1 only, and its root key, witness key and
capability token key are fixed public test keys. The root key is not part of
this configuration; it is kept offline.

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

`cloud-init.yaml` runs at a machine's first boot, so a change to it reaches the
server only when the machine is replaced:

```powershell
terraform -chdir=deploy/registry apply "-replace=google_compute_instance.server"
```

The data disk stays and is attached to the new machine.

## SSH

```powershell
gcloud compute ssh loom-registry --project=robot-head --zone=us-east1-b --tunnel-through-iap
```
