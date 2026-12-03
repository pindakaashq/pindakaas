//! This module contains the build script for the `pindakaas-cadical` crate. It
//! is responsible for compiling the CaDiCaL SAT solver using a C++ compiler and
//! linking it to the crate.

fn main() {
	assert_eq!(
		include_str!("vendor/cadical/VERSION").trim(),
		"3.1.1-dev",
		"unexpected version of CaDiCaL detected"
	);

	println!("cargo:rerun-if-changed=vendor/cadical");

	let src = [
		"vendor/cadical/contrib/craigtracer.cpp",
		"vendor/cadical/src/analyze.cpp",
		"vendor/cadical/src/arena.cpp",
		"vendor/cadical/src/assume.cpp",
		"vendor/cadical/src/averages.cpp",
		"vendor/cadical/src/backbone.cpp",
		"vendor/cadical/src/backtrack.cpp",
		"vendor/cadical/src/backward.cpp",
		"vendor/cadical/src/bins.cpp",
		"vendor/cadical/src/block.cpp",
		"vendor/cadical/src/ccadical.cpp",
		"vendor/cadical/src/checker.cpp",
		"vendor/cadical/src/citterr.cpp",
		"vendor/cadical/src/clause.cpp",
		"vendor/cadical/src/collect.cpp",
		"vendor/cadical/src/compact.cpp",
		"vendor/cadical/src/condition.cpp",
		"vendor/cadical/src/congruence.cpp",
		"vendor/cadical/src/config.cpp",
		"vendor/cadical/src/constrain.cpp",
		"vendor/cadical/src/contract.cpp",
		"vendor/cadical/src/cover.cpp",
		"vendor/cadical/src/ddfw.cpp",
		"vendor/cadical/src/decide.cpp",
		"vendor/cadical/src/definition.cpp",
		"vendor/cadical/src/decompose.cpp",
		"vendor/cadical/src/deduplicate.cpp",
		"vendor/cadical/src/drattracer.cpp",
		"vendor/cadical/src/elim.cpp",
		"vendor/cadical/src/elimfast.cpp",
		"vendor/cadical/src/ema.cpp",
		"vendor/cadical/src/extend.cpp",
		"vendor/cadical/src/external.cpp",
		"vendor/cadical/src/extprop.cpp",
		"vendor/cadical/src/exttoint.cpp",
		"vendor/cadical/src/factor.cpp",
		"vendor/cadical/src/file.cpp",
		"vendor/cadical/src/flags.cpp",
		"vendor/cadical/src/flip.cpp",
		"vendor/cadical/src/format.cpp",
		"vendor/cadical/src/frattracer.cpp",
		"vendor/cadical/src/gates.cpp",
		"vendor/cadical/src/idruptracer.cpp",
		"vendor/cadical/src/instantiate.cpp",
		"vendor/cadical/src/internal.cpp",
		"vendor/cadical/src/lidruptracer.cpp",
		"vendor/cadical/src/limit.cpp",
		"vendor/cadical/src/logging.cpp",
		"vendor/cadical/src/lookahead.cpp",
		"vendor/cadical/src/lratchecker.cpp",
		"vendor/cadical/src/lrattracer.cpp",
		"vendor/cadical/src/lucky.cpp",
		"vendor/cadical/src/message.cpp",
		"vendor/cadical/src/minimize.cpp",
		"vendor/cadical/src/occs.cpp",
		"vendor/cadical/src/options.cpp",
		"vendor/cadical/src/parse.cpp",
		"vendor/cadical/src/phases.cpp",
		"vendor/cadical/src/probe.cpp",
		"vendor/cadical/src/profile.cpp",
		"vendor/cadical/src/proof.cpp",
		"vendor/cadical/src/propagate.cpp",
		"vendor/cadical/src/queue.cpp",
		"vendor/cadical/src/random.cpp",
		"vendor/cadical/src/reap.cpp",
		"vendor/cadical/src/reduce.cpp",
		"vendor/cadical/src/rephase.cpp",
		"vendor/cadical/src/report.cpp",
		"vendor/cadical/src/resources.cpp",
		"vendor/cadical/src/restart.cpp",
		"vendor/cadical/src/restore.cpp",
		"vendor/cadical/src/score.cpp",
		"vendor/cadical/src/shrink.cpp",
		"vendor/cadical/src/signal.cpp",
		"vendor/cadical/src/solution.cpp",
		"vendor/cadical/src/solver.cpp",
		"vendor/cadical/src/stable.cpp",
		"vendor/cadical/src/stats.cpp",
		"vendor/cadical/src/subsume.cpp",
		"vendor/cadical/src/sweep.cpp",
		"vendor/cadical/src/terminal.cpp",
		"vendor/cadical/src/ternary.cpp",
		"vendor/cadical/src/tier.cpp",
		"vendor/cadical/src/transred.cpp",
		"vendor/cadical/src/unstable.cpp",
		"vendor/cadical/src/util.cpp",
		"vendor/cadical/src/var.cpp",
		"vendor/cadical/src/veripbtracer.cpp",
		"vendor/cadical/src/version.cpp",
		"vendor/cadical/src/vivify.cpp",
		"vendor/cadical/src/walk.cpp",
		"vendor/cadical/src/warmup.cpp",
		"vendor/cadical/src/watch.cpp",
	];

	// The defines that the C and the C++ sources share.
	let configure = |build: &mut cc::Build| {
		let _ = build
			.include("vendor/cadical/src")
			.define("NBUILD", None)
			.define("NUNLOCKED", None);

		// The API trace costs a counter and a branch in every call, so it is
		// only compiled on request.
		if !cfg!(feature = "api-trace") {
			let _ = build.define("NTRACING", None);
		}

		if cfg!(feature = "tracing") {
			let _ = build.define("LOGGING", None);
		} else {
			let _ = build.define("QUIET", None);
		}

		if std::env::var("PROFILE").as_deref() != Ok("debug") {
			let _ = build.define("NDEBUG", None);
		}
	};

	// CaDiCaL's "citten" is C that is not valid C++, so it is compiled by the
	// C compiler.
	let mut citten = cc::Build::new();
	configure(&mut citten);
	let citten = citten
		// Old GCC versions use C89 by default.
		.flag_if_supported("-std=gnu99")
		.file("vendor/cadical/src/citten.c")
		.compile_intermediates();

	let mut build = cc::Build::new();
	configure(&mut build);
	let _ = build.cpp(true).flag_if_supported("-std=c++11");

	let _ = build.files(src).objects(citten);

	build.compile("cadical");

	// CaDiCaL sets `_WIN32_WINNT` to Vista, so `GetProcessMemoryInfo` comes
	// from `psapi` instead of `kernel32`.
	if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("windows") {
		println!("cargo:rustc-link-lib=psapi");
	}
}
