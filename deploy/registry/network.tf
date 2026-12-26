locals {
  subnet_range = "10.10.0.0/24"
  web_ports    = ["80", "443"]
  ssh_port     = "22"
  # Where Identity-Aware Proxy forwards SSH from.
  iap_range = "35.235.240.0/20"
}

resource "google_compute_network" "registry" {
  name                    = local.name
  auto_create_subnetworks = false

  depends_on = [google_project_service.registry]
}

resource "google_compute_subnetwork" "registry" {
  name          = local.name
  network       = google_compute_network.registry.id
  ip_cidr_range = local.subnet_range
}

resource "google_compute_firewall" "web" {
  name    = "${local.name}-web"
  network = google_compute_network.registry.id

  allow {
    protocol = "tcp"
    ports    = local.web_ports
  }

  source_ranges = ["0.0.0.0/0"]
  target_tags   = [local.name]
}

# SSH only through Identity-Aware Proxy, which signs the caller in first.
resource "google_compute_firewall" "ssh" {
  name    = "${local.name}-ssh"
  network = google_compute_network.registry.id

  allow {
    protocol = "tcp"
    ports    = [local.ssh_port]
  }

  source_ranges = [local.iap_range]
  target_tags   = [local.name]
}

resource "google_compute_address" "registry" {
  name = local.name

  depends_on = [google_project_service.registry]
}
