locals {
  image = "ubuntu-os-cloud/ubuntu-2404-lts-amd64"
  # The name the data disk has on the machine; cloud-init.yaml mounts it.
  data_device = "loom-data"
  # When the daily snapshot starts, in UTC.
  snapshot_time = "07:00"
  # What the machine is set up with at its first boot. Each file goes in as a
  # JSON string, which YAML reads as the same text.
  user_data = templatefile("${path.module}/cloud-init.yaml", {
    apparmor  = jsonencode(file("${path.module}/runsc.apparmor"))
    caddyfile = jsonencode(templatefile("${path.module}/Caddyfile.tftpl", { domain = var.domain }))
    limits    = jsonencode(file("${path.module}/caddy-limits.conf"))
    firewall  = jsonencode(file("${path.module}/web-limits.nft"))
    service   = jsonencode(file("${path.module}/loom-local.service"))
  })
}

resource "google_service_account" "server" {
  account_id   = local.name
  display_name = "Vesper package registry server"

  depends_on = [google_project_service.registry]
}

# The registry's journal and published files, kept apart from the machine so
# that replacing the machine keeps them.
resource "google_compute_disk" "data" {
  name = "${local.name}-data"
  type = "pd-balanced"
  size = var.data_disk_gb

  depends_on = [google_project_service.registry]

  lifecycle {
    prevent_destroy = true
  }
}

resource "google_compute_resource_policy" "daily_snapshot" {
  name = "${local.name}-daily"

  snapshot_schedule_policy {
    schedule {
      daily_schedule {
        days_in_cycle = 1
        start_time    = local.snapshot_time
      }
    }

    retention_policy {
      max_retention_days = var.snapshot_days
    }
  }

  depends_on = [google_project_service.registry]
}

resource "google_compute_disk_resource_policy_attachment" "data" {
  name = google_compute_resource_policy.daily_snapshot.name
  disk = google_compute_disk.data.name
}

resource "google_compute_instance" "server" {
  name         = local.name
  machine_type = var.machine_type
  tags         = [local.name]

  allow_stopping_for_update = true

  boot_disk {
    initialize_params {
      image = local.image
      size  = var.boot_disk_gb
      type  = "pd-balanced"
    }
  }

  attached_disk {
    source      = google_compute_disk.data.id
    device_name = local.data_device
  }

  network_interface {
    subnetwork = google_compute_subnetwork.registry.id

    access_config {
      nat_ip = google_compute_address.registry.address
    }
  }

  # What the account may do is decided by its IAM roles, in kms.tf.
  service_account {
    email  = google_service_account.server.email
    scopes = ["cloud-platform"]
  }

  shielded_instance_config {
    enable_secure_boot          = true
    enable_vtpm                 = true
    enable_integrity_monitoring = true
  }

  metadata = {
    user-data              = local.user_data
    enable-oslogin         = "TRUE"
    block-project-ssh-keys = "TRUE"
  }

  lifecycle {
    # A newer image of the family does not replace a running server.
    ignore_changes = [boot_disk[0].initialize_params[0].image]
  }
}
