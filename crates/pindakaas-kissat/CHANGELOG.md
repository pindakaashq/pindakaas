# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.5](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.2.4...pindakaas-kissat-v0.2.5) - 2026-12-17

### Changed

- Update Kissat to version 4.0.5.

## [0.2.4](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.2.3...pindakaas-kissat-v0.2.4) - 2026-10-19

### Changed

- The crate metadata no longer repeats the repository as its homepage.

## [0.2.3](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.2.2...pindakaas-kissat-v0.2.3) - 2026-10-13

### Fixed

- Disable C assertions in every build profile except `debug`.
- The build no longer fails when `git`, `date`, or `uname` is unavailable.

## [0.2.2](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.2.1...pindakaas-kissat-v0.2.2) - 2026-02-21

### Added

- Windows ARM compatibility

## [0.2.1](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.2.0...pindakaas-kissat-v0.2.1) - 2025-11-26

### Added

- update Kissat to version 4.0.4

## [0.2.0](https://github.com/pindakaashq/pindakaas/compare/pindakaas-kissat-v0.1.0...pindakaas-kissat-v0.2.0) - 2025-09-25

### Added

- redesign the way that IPASIR solvers are defined in pindakaas

### Fixed

- ensure MSVC compatibility

## [0.1.0](https://github.com/pindakaashq/pindakaas/releases/tag/pindakaas-kissat-v0.1.0) - 2025-07-09

### Added

- Initial release of the `pindakaas-kissat` crate, which provides Rust bindings
  to the [Kissat](https://github.com/arminbiere/kissat) SAT solver
  for `pindakaas`.
