//! This crate provides low-level bindings to the
//! [MiniSat](https://github.com/niklasso/minisat) SAT solver, extended with the
//! IPASIR-UP interface by [Chenqi Hao](https://github.com/hchenqide/minisat),
//! aimed at the [Pindakaas](https://crates.io/crates/pindakaas) library.

use std::ffi::{c_int, c_void};

#[repr(C)]
#[derive(Debug, Copy, Clone)]
/// Type used to represent an external propagator for the IPASIR-UP interface.
///
/// The layout is the same as the one used by the CaDiCaL bindings.
pub struct CExternalPropagator {
	/// Pointer to the data associated with the propagator.
	pub data: *mut c_void,
	/// Whether the propagator only checks solutions.
	pub is_lazy: bool,
	/// Whether the reasons the propagator produces are safe to forget (i.e.
	/// they will be reproduced by the propagator if required).
	pub are_reasons_forgettable: bool,
	/// Callback to notify the propagator of assignments to observed literals.
	pub notify_assignment: unsafe extern "C" fn(data: *mut c_void, lits: *const c_int, size: usize),
	/// Callback to notify the propagator of new decision levels.
	pub notify_new_decision_level: unsafe extern "C" fn(data: *mut c_void),
	/// Callback to notify the propagator of backtracks.
	pub notify_backtrack: unsafe extern "C" fn(data: *mut c_void, new_level: usize, restart: bool),
	/// Callback to check if a model (i.e. solution) is valid.
	pub check_found_model:
		unsafe extern "C" fn(data: *mut c_void, model: *const c_int, size: usize) -> bool,
	/// Callback to allow the propagator to make the next branching decision,
	/// allowing `0` to be returned to leave the decision up to the SAT solver.
	pub decide: unsafe extern "C" fn(data: *mut c_void) -> c_int,
	/// Callback to allow the propagator to propagate literals.
	pub propagate: unsafe extern "C" fn(data: *mut c_void) -> c_int,
	/// Callback to allow the propagator to add a literal to the reason of a
	/// literal that is propagated, allowing `0` to be returned to end the
	/// clause.
	pub add_reason_clause_lit:
		unsafe extern "C" fn(data: *mut c_void, propagated_lit: c_int) -> c_int,
	/// Callback to check whether the propagator wants to add an additional
	/// clause.
	pub has_external_clause:
		unsafe extern "C" fn(data: *mut c_void, is_forgettable: *mut bool) -> bool,
	/// Callback to allow the propagator to add a literal to the current
	/// additional clause or end the clause with a `0` return.
	pub add_external_clause_lit: unsafe extern "C" fn(data: *mut c_void) -> c_int,
}

type CMiniSat = c_void;

extern "C" {
	/// MiniSat implementation of `ipasir_add`.
	pub fn cminisat_add(slv: *mut CMiniSat, lit: c_int);
	/// C binding to the IPASIR-UP `add_observed_var` function.
	pub fn cminisat_add_observed_var(slv: *mut CMiniSat, var: c_int);
	/// MiniSat implementation of `ipasir_assume`.
	pub fn cminisat_assume(slv: *mut CMiniSat, lit: c_int);
	/// C binding to the IPASIR-UP `connect_external_propagator` function.
	pub fn cminisat_connect_external_propagator(slv: *mut CMiniSat, prop: CExternalPropagator);
	/// Declare `num_vars` new variables, returning the largest new variable.
	pub fn cminisat_declare_more_variables(slv: *mut CMiniSat, num_vars: c_int) -> c_int;
	/// Declare a new variable, returning it.
	pub fn cminisat_declare_one_more_variable(slv: *mut CMiniSat) -> c_int;
	/// C binding to the IPASIR-UP `disconnect_external_propagator` function.
	pub fn cminisat_disconnect_external_propagator(slv: *mut CMiniSat);
	/// MiniSat implementation of `ipasir_failed`.
	pub fn cminisat_failed(slv: *mut CMiniSat, lit: c_int) -> c_int;
	/// C binding to the IPASIR-UP `force_backtrack` function.
	pub fn cminisat_force_backtrack(slv: *mut CMiniSat, new_level: usize);
	/// MiniSat implementation of `ipasir_init`.
	pub fn cminisat_init() -> *mut CMiniSat;
	/// C binding to the IPASIR-UP `is_decision` function.
	pub fn cminisat_is_decision(slv: *mut CMiniSat, lit: c_int) -> bool;
	/// Set the default decision phase of the variable of `lit` to `lit`.
	pub fn cminisat_phase(slv: *mut CMiniSat, lit: c_int);
	/// MiniSat implementation of `ipasir_release`.
	pub fn cminisat_release(slv: *mut CMiniSat);
	/// C binding to the IPASIR-UP `remove_observed_var` function.
	pub fn cminisat_remove_observed_var(slv: *mut CMiniSat, var: c_int);
	/// C binding to the IPASIR-UP `reset_observed_vars` function.
	pub fn cminisat_reset_observed_vars(slv: *mut CMiniSat);
	/// Set the listener of fixed assignments, or disconnect it if `fixed` is
	/// `None`. The listener is notified of root-level assignments found after
	/// it connects.
	pub fn cminisat_set_fixed_listener(
		slv: *mut CMiniSat,
		data: *mut c_void,
		fixed: Option<unsafe extern "C" fn(data: *mut c_void, lit: c_int)>,
	);
	/// MiniSat implementation of `ipasir_set_learn`.
	pub fn cminisat_set_learn(
		slv: *mut CMiniSat,
		state: *mut c_void,
		max_length: c_int,
		learn: Option<unsafe extern "C" fn(state: *mut c_void, clause: *const c_int)>,
	);
	/// MiniSat implementation of `ipasir_set_terminate`.
	pub fn cminisat_set_terminate(
		slv: *mut CMiniSat,
		state: *mut c_void,
		terminate: Option<unsafe extern "C" fn(state: *mut c_void) -> c_int>,
	);
	/// MiniSat implementation of `ipasir_solve`.
	pub fn cminisat_solve(slv: *mut CMiniSat) -> c_int;
	/// Remove the default decision phase of the variable of `lit`.
	pub fn cminisat_unphase(slv: *mut CMiniSat, lit: c_int);
	/// MiniSat implementation of `ipasir_val`.
	pub fn cminisat_val(slv: *mut CMiniSat, lit: c_int) -> c_int;
}
