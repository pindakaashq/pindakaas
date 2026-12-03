//! This module contains the build script for the `pindakaas-minisat` crate. It
//! is responsible for compiling the MiniSat SAT solver, extended with
//! IPASIR-UP, using a C++ compiler and linking it to the crate.

fn main() {
	println!("cargo:rerun-if-changed=vendor/minisat");

	let src = [
		"vendor/minisat/minisat/cminisat.cc",
		"vendor/minisat/minisat/core/Solver.cc",
		"vendor/minisat/minisat/utils/Options.cc",
		"vendor/minisat/minisat/utils/System.cc",
	];

	let mut build = cc::Build::new();
	let _ = build
		.cpp(true)
		.include("vendor/minisat")
		.flag_if_supported("-std=c++11")
		.define("__STDC_FORMAT_MACROS", None)
		.define("__STDC_LIMIT_MACROS", None);

	if std::env::var("PROFILE").as_deref() != Ok("debug") {
		let _ = build.define("NDEBUG", None);
	}

	// The vendored sources trigger many warnings that are not ours to fix.
	build.files(src).cargo_warnings(false).compile("minisat");
}
