locals {
  dns_ttl_seconds = 300
}

data "cloudflare_zone" "registry" {
  filter = {
    name = var.dns_zone
  }
}

# Not proxied: clients and the certificate authority reach the server itself.
resource "cloudflare_dns_record" "registry" {
  zone_id = data.cloudflare_zone.registry.zone_id
  name    = var.domain
  type    = "A"
  content = google_compute_address.registry.address
  ttl     = local.dns_ttl_seconds
  proxied = false
}
