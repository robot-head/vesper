output "key_ring" {
  description = "Argument of `loom-local init --kms`."
  value       = google_kms_key_ring.registry.id
}

output "address" {
  description = "Public address of the server."
  value       = google_compute_address.registry.address
}

output "url" {
  description = "Where the registry is reached."
  value       = "https://${var.domain}"
}
