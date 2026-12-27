# The first real Vesper package registry: one machine, the four daily signing
# keys in Cloud KMS and a DNS name. See README.md.

locals {
  name = "loom-registry"

  services = [
    "cloudkms.googleapis.com",
    "compute.googleapis.com",
    "iam.googleapis.com",
  ]
}

resource "google_project_service" "registry" {
  for_each = toset(local.services)

  service            = each.value
  disable_on_destroy = false
}
