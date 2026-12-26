# The daily signing keys. The root key is not here: it stays offline.

locals {
  # The names `loom-local init --kms` asks the ring for.
  daily_keys = [
    "loom-countersign",
    "loom-log",
    "loom-metadata",
    "loom-package",
  ]
}

# Google Cloud keeps a key ring and its keys for the life of the project.
resource "google_kms_key_ring" "registry" {
  name     = local.name
  location = var.region

  depends_on = [google_project_service.registry]
}

resource "google_kms_crypto_key" "daily" {
  for_each = toset(local.daily_keys)

  name     = each.value
  key_ring = google_kms_key_ring.registry.id
  purpose  = "ASYMMETRIC_SIGN"

  version_template {
    algorithm        = "EC_SIGN_ED25519"
    protection_level = "SOFTWARE"
  }

  lifecycle {
    prevent_destroy = true
  }
}

# The server may sign with each key and read its public half, and no more.
resource "google_kms_crypto_key_iam_member" "server" {
  for_each = google_kms_crypto_key.daily

  crypto_key_id = each.value.id
  role          = "roles/cloudkms.signerVerifier"
  member        = google_service_account.server.member
}
