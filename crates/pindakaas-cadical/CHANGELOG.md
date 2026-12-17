# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.5.0](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.4.2...pindakaas-cadical-v0.5.0) - 2026-12-17

### Added

- The `api-trace` feature compiles the API trace of CaDiCaL, which it writes to the file named by the `CADICAL_API_TRACE` environment variable.
- `ccadical_set_fixed_listener`, which connects a fixed assignment listener as a data pointer and a callback, or disconnects it when given `None`.

### Changed

- Update CaDiCaL to version 3.1.1.
- [**breaking**] `CFixedAssignmentListener`, `ccadical_connect_fixed_listener`, and `ccadical_disconnect_fixed_listener` are removed: use `ccadical_set_fixed_listener`.
- [**breaking**] `ccadical_limit` takes the limit as an `i64`.

### Fixed

- CaDiCaL counts leading zeros correctly with MSVC on CPUs without the LZCNT instruction.

## [0.4.2](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.4.1...pindakaas-cadical-v0.4.2) - 2026-10-19

### Changed

- The crate metadata no longer repeats the repository as its homepage.

## [0.4.1](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.4.0...pindakaas-cadical-v0.4.1) - 2026-10-13

### Changed

- Update CaDiCaL to 3.0.1.

### Fixed

- Disable C assertions in every build profile except `debug`.

## [0.4.0](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.3.2...pindakaas-cadical-v0.4.0) - 2026-06-09

### Added

- *(external-propagation)* clone solvers with external propagator

## [0.3.2](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.3.1...pindakaas-cadical-v0.3.2) - 2026-02-21

### Added

- Windows ARM compatibility

## [0.3.1](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.3.0...pindakaas-cadical-v0.3.1) - 2026-02-10

### Added

- update CaDiCaL to version 3.0.0

## [0.3.0](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.2.1...pindakaas-cadical-v0.3.0) - 2025-11-26

### Added

- update CaDiCaL to version 2.2.0

## [0.2.1](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.2.0...pindakaas-cadical-v0.2.1) - 2025-09-30

### Fixed

- package unistd.h for windows release

## [0.2.0](https://github.com/pindakaashq/pindakaas/compare/pindakaas-cadical-v0.1.0...pindakaas-cadical-v0.2.0) - 2025-09-25

### Added

- add bindings to CaDiCaL's proof tracer interface
- allow the separate PersistentAssignmentListener
- redesign the way that IPASIR solvers are defined in pindakaas

## [0.1.0](https://github.com/pindakaashq/pindakaas/releases/tag/pindakaas-cadical-v0.1.0) - 2025-07-09

### Added

- Initial release of the `pindakaas-cadical` crate, which provides Rust bindings
  to the [CaDiCaL](https://github.com/arminbiere/cadical) SAT solver for
  `pindakaas`.
