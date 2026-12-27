variable "project" {
  description = "Google Cloud project that holds the registry."
  type        = string
  default     = "robot-head"
}

variable "region" {
  description = "Region of the machine, its address and the key ring."
  type        = string
  default     = "us-east1"
}

variable "zone" {
  description = "Zone of the machine and its disks, within the region."
  type        = string
  default     = "us-east1-b"
}

variable "machine_type" {
  description = "Machine type of the server."
  type        = string
  default     = "e2-small"
}

variable "boot_disk_gb" {
  description = "Size of the boot disk, in GB."
  type        = number
  default     = 10
}

variable "data_disk_gb" {
  description = "Size of the disk that holds the registry, in GB."
  type        = number
  default     = 10
}

variable "snapshot_days" {
  description = "Days each daily snapshot of the registry disk is kept."
  type        = number
  default     = 7
}

variable "dns_zone" {
  description = "Cloudflare zone that holds the registry's name."
  type        = string
  default     = "vesper-lang.org"
}

variable "domain" {
  description = "Name the registry is reached at."
  type        = string
  default     = "libs.vesper-lang.org"
}
