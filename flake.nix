{
  description = "A Rust library to transform integer and pseudo Boolean constraints into conjunctive normal form";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    rust-item-sort = {
      url = "github:Dekker1/rust-item-sort";
      flake = false;
    };
  };

  outputs =
    {
      nixpkgs,
      rust-overlay,
      rust-item-sort,
      ...
    }:
    let
      forAllSystems =
        f:
        nixpkgs.lib.genAttrs
          [
            "x86_64-linux"
            "aarch64-linux"
            "aarch64-darwin"
          ]
          (
            system:
            f (
              import nixpkgs {
                inherit system;
                overlays = [ rust-overlay.overlays.default ];
              }
            )
          );
    in
    {
      devShells = forAllSystems (
        pkgs:
        let
          # Stable, as in CI; `minimal` leaves out rustfmt so the nightly one below is used.
          rust = pkgs.rust-bin.stable.latest.minimal.override {
            extensions = [
              "clippy"
              "llvm-tools-preview"
              "rust-analyzer"
              "rust-docs"
              "rust-src"
            ];
          };
          # `rustfmt.toml` uses unstable options, which stable rustfmt silently ignores.
          rustfmt = pkgs.rust-bin.selectLatestNightlyWith (toolchain: toolchain.rustfmt);
          rustPlatform = pkgs.makeRustPlatform {
            cargo = rust;
            rustc = rust;
          };
          cargo-item-sort = rustPlatform.buildRustPackage {
            pname = "rust-item-sort";
            version = (builtins.fromTOML (builtins.readFile "${rust-item-sort}/Cargo.toml")).package.version;
            src = rust-item-sort;
            cargoLock.lockFile = "${rust-item-sort}/Cargo.lock";
            doCheck = false;
          };
          python = pkgs.python3.withPackages (ps: [ ps.pytest ]);
        in
        {
          default = pkgs.mkShell {
            packages = [
              rustfmt
              rust
              cargo-item-sort
              pkgs.cargo-llvm-cov
              pkgs.cargo-nextest
              pkgs.maturin
              pkgs.ruff
              python
            ];

            # The solvers build without optimization in debug, where `_FORTIFY_SOURCE` warns for every
            # C and C++ file.
            hardeningDisable = [ "fortify" ];

            # `maturin develop` installs into a virtual environment; its `pytest` must run the venv's
            # interpreter to see that install.
            shellHook = ''
              venv="$(git rev-parse --show-toplevel 2>/dev/null || pwd)/.venv"
              if ! "$venv/bin/python" -c "" 2>/dev/null; then
                ${python}/bin/python -m venv --clear --system-site-packages "$venv"
                printf '#!/bin/sh\nexec "%s/bin/python" -m pytest "$@"\n' "$venv" > "$venv/bin/pytest"
                chmod +x "$venv/bin/pytest"
              fi
              source "$venv/bin/activate"
            '';
          };
        }
      );

      formatter = forAllSystems (pkgs: pkgs.nixfmt);
    };
}
