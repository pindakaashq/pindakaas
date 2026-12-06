//! Interface to the [MiniSat](https://github.com/niklasso/minisat) SAT solver,
//! extended with the IPASIR-UP interface by
//! [Chenqi Hao](https://github.com/hchenqide/minisat).
//!
//! The `minisat` feature enables this backend. Together with the
//! `external-propagation` feature, it also supports external propagators.

use std::ffi::{c_int, c_void};

#[cfg(feature = "external-propagation")]
use pindakaas_cadical::CExternalPropagator;
use pindakaas_minisat::{
	cminisat_add, cminisat_assume, cminisat_declare_more_variables,
	cminisat_declare_one_more_variable, cminisat_failed, cminisat_init, cminisat_phase,
	cminisat_release, cminisat_set_learn, cminisat_set_terminate, cminisat_solve, cminisat_unphase,
	cminisat_val,
};
#[cfg(feature = "external-propagation")]
use pindakaas_minisat::{
	cminisat_add_observed_var, cminisat_connect_external_propagator,
	cminisat_disconnect_external_propagator, cminisat_force_backtrack, cminisat_is_decision,
	cminisat_remove_observed_var, cminisat_reset_observed_vars, cminisat_set_fixed_listener,
};

#[cfg(feature = "external-propagation")]
use crate::solver::ipasir::user_propagation::{
	FixedAssignmentCallback, IpasirFixedAssignmentMethods, IpasirUserPropagationMethods,
};
use crate::{
	solver::ipasir::{
		AccessIpasirStore, BasicIpasirStorage, IpasirAssumptionMethods, IpasirLearnCallbackMethod,
		IpasirLiteralMethods, IpasirSolverMethods, IpasirStore, IpasirTermCallbackMethod,
	},
	ClauseDatabase, ClauseDatabaseTools, Cnf, Lit,
};

#[derive(Debug, Default)]
/// Representation of an instance of the
/// [MiniSat](https://github.com/niklasso/minisat) SAT solver.
pub struct Minisat {
	store: IpasirStore<Minisat, (), 1, 1, 1>,
}

/// Connects a propagator, copied from the CaDiCaL bindings' type into the
/// MiniSat bindings' type with the same fields.
#[cfg(feature = "external-propagation")]
unsafe extern "C" fn minisat_connect_external_propagator(
	slv: *mut c_void,
	prop: CExternalPropagator,
) {
	let prop = pindakaas_minisat::CExternalPropagator {
		data: prop.data,
		is_lazy: prop.is_lazy,
		are_reasons_forgettable: prop.are_reasons_forgettable,
		notify_assignment: prop.notify_assignment,
		notify_new_decision_level: prop.notify_new_decision_level,
		notify_backtrack: prop.notify_backtrack,
		check_found_model: prop.check_found_model,
		decide: prop.decide,
		propagate: prop.propagate,
		add_reason_clause_lit: prop.add_reason_clause_lit,
		has_external_clause: prop.has_external_clause,
		add_external_clause_lit: prop.add_external_clause_lit,
	};
	// SAFETY: The caller passes a valid solver pointer and propagator.
	unsafe { cminisat_connect_external_propagator(slv, prop) }
}

fn minisat_next_var(slv: *mut c_void, _: *mut c_void) -> i32 {
	// SAFETY: Pointer is guaranteed to point to a valid and initialized
	// MiniSat instance.
	unsafe { cminisat_declare_one_more_variable(slv) }
}

fn minisat_next_var_range(slv: *mut c_void, _: *mut c_void, len: usize) -> [i32; 2] {
	// SAFETY: Pointer is guaranteed to point to a valid and initialized
	// MiniSat instance.
	let end = unsafe { cminisat_declare_more_variables(slv, len as i32) };
	[end + 1 - len as i32, end]
}

impl Minisat {
	/// Set the default decision phase of a variable to the given [`Lit`].
	pub fn phase(&mut self, lit: Lit) {
		// SAFETY: Pointer known to be non-null, no other known safety concerns.
		unsafe { cminisat_phase(self.ipasir_store().solver_ptr(), lit.0.get()) }
	}

	/// Remove the default decision phase of the given variable (given as a
	/// [`Lit`]).
	pub fn unphase(&mut self, lit: Lit) {
		// SAFETY: Pointer known to be non-null, no other known safety concerns.
		unsafe { cminisat_unphase(self.ipasir_store().solver_ptr(), lit.0.get()) }
	}
}

impl AccessIpasirStore for Minisat {
	type Store = IpasirStore<Self, (), 1, 1, 1>;

	fn ipasir_store(&self) -> &Self::Store {
		&self.store
	}

	fn ipasir_store_mut(&mut self) -> &mut Self::Store {
		&mut self.store
	}
}

impl From<&Cnf> for Minisat {
	fn from(value: &Cnf) -> Self {
		let mut slv: Self = Default::default();
		let _r = slv.new_var_range(value.num_vars());
		debug_assert_eq!(_r.end(), value.nvar.emitted_vars().end());
		for cl in value.iter() {
			// Ignore early detected unsatisfiability.
			let _ = slv.add_clause(cl.iter().copied());
		}
		slv
	}
}

impl IpasirAssumptionMethods for Minisat {
	const IPASIR_ASSUME: unsafe extern "C" fn(*mut c_void, i32) = cminisat_assume;
	const IPASIR_FAILED: unsafe extern "C" fn(*mut c_void, i32) -> c_int = cminisat_failed;
}

#[cfg(feature = "external-propagation")]
impl IpasirFixedAssignmentMethods for Minisat {
	const IPASIR_SET_FIXED_ASSIGNMENT_LISTENER: unsafe extern "C" fn(
		slv: *mut c_void,
		data: *mut c_void,
		cb: Option<FixedAssignmentCallback>,
	) = cminisat_set_fixed_listener;
}

impl IpasirLearnCallbackMethod for Minisat {
	const IPASIR_SET_LEARN_CALLBACK: unsafe extern "C" fn(
		*mut c_void,
		*mut c_void,
		c_int,
		Option<unsafe extern "C" fn(*mut c_void, *const i32)>,
	) = cminisat_set_learn;
}

impl IpasirLiteralMethods for Minisat {
	const IPASIR_NEW_RANGE: fn(slv: *mut c_void, vars: *mut c_void, len: usize) -> [i32; 2] =
		minisat_next_var_range;
	const IPASIR_NEW_VAR: fn(slv: *mut c_void, vars: *mut c_void) -> i32 = minisat_next_var;
}

impl IpasirSolverMethods for Minisat {
	const IPASIR_ADD: unsafe extern "C" fn(*mut c_void, i32) = cminisat_add;
	const IPASIR_INIT: unsafe extern "C" fn() -> *mut c_void = cminisat_init;
	const IPASIR_RELEASE: unsafe extern "C" fn(*mut c_void) = cminisat_release;
	const IPASIR_SOLVE: unsafe extern "C" fn(*mut c_void) -> c_int = cminisat_solve;
	const IPASIR_VAL: unsafe extern "C" fn(*mut c_void, i32) -> i32 = cminisat_val;
}

impl IpasirTermCallbackMethod for Minisat {
	const IPASIR_SET_TERMINATE_CALLBACK: unsafe extern "C" fn(
		*mut c_void,
		*mut c_void,
		Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
	) = cminisat_set_terminate;
}

#[cfg(feature = "external-propagation")]
impl IpasirUserPropagationMethods for Minisat {
	const IPASIR_ADD_OBSERVED_VAR: unsafe extern "C" fn(slv: *mut c_void, lit: i32) =
		cminisat_add_observed_var;
	const IPASIR_CONNECT_EXTERNAL_PROPAGATOR: unsafe extern "C" fn(
		slv: *mut c_void,
		propagator: CExternalPropagator,
	) = minisat_connect_external_propagator;
	const IPASIR_DISCONNECT_EXTERNAL_PROPAGATOR: unsafe extern "C" fn(slv: *mut c_void) =
		cminisat_disconnect_external_propagator;
	const IPASIR_FORCE_BACKTRACK: unsafe extern "C" fn(slv: *mut c_void, level: usize) =
		cminisat_force_backtrack;
	const IPASIR_IS_DECISION: unsafe extern "C" fn(slv: *mut c_void, lit: i32) -> bool =
		cminisat_is_decision;
	const IPASIR_PHASE: unsafe extern "C" fn(slv: *mut c_void, lit: i32) = cminisat_phase;
	const IPASIR_REMOVE_OBSERVED_VAR: unsafe extern "C" fn(slv: *mut c_void, lit: i32) =
		cminisat_remove_observed_var;
	const IPASIR_RESET_OBSERVED_VARS: unsafe extern "C" fn(slv: *mut c_void) =
		cminisat_reset_observed_vars;
	const IPASIR_UNPHASE: unsafe extern "C" fn(slv: *mut c_void, lit: i32) = cminisat_unphase;
}

#[cfg(test)]
mod tests {
	use itertools::Itertools;
	use traced_test::test;

	use crate::{
		constraint::{
			cardinality_one::{CardinalityOne, PairwiseEncoder},
			linear::LimitComp,
		},
		solver::{
			minisat::Minisat, Assumptions, FailedAssumptions, LearnCallback, SolveResult, Solver,
			TermSignal, TerminateCallback,
		},
		BoolVal, ClauseDatabase, ClauseDatabaseTools, Cnf, Encoder, Lit, Unsatisfiable, Valuation,
	};

	/// Enumerates the solutions over `vars`, blocking each one.
	fn all_solutions(slv: &mut Minisat, vars: &[Lit]) -> Vec<Vec<Lit>> {
		let mut solns = Vec::new();
		while let SolveResult::Satisfied(sol) = slv.solve() {
			let sol = vars
				.iter()
				.map(|&l| if sol.value(l) { l } else { !l })
				.collect_vec();
			let blocking = sol.iter().map(|&l| !l).collect_vec();
			solns.push(sol);
			if slv.add_clause(blocking).is_err() {
				break;
			}
		}
		solns.sort();
		solns
	}

	#[test]
	fn empty_clause() {
		let mut slv = Minisat::default();
		const EMPTY: [BoolVal; 0] = [];
		assert_eq!(slv.add_clause(EMPTY), Err(Unsatisfiable));
		assert!(matches!(slv.solve(), SolveResult::Unsatisfiable(_)));
	}

	#[test]
	fn learn_callback() {
		let mut slv = Minisat::default();
		let vars = slv.new_var_range(4).iter_lits().collect_vec();
		// All 16 sign combinations over 4 variables: unsatisfiable, and the
		// search must learn clauses.
		for signs in 0..16 {
			slv.add_clause(
				vars.iter()
					.enumerate()
					.map(|(i, &l)| if signs & (1 << i) == 0 { l } else { !l }),
			)
			.unwrap();
		}
		let learned = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
		let rec = std::sync::Arc::clone(&learned);
		slv.set_learn_callback(Some(move |cl: &mut dyn Iterator<Item = Lit>| {
			rec.lock().unwrap().push(cl.collect_vec());
		}));
		assert!(matches!(slv.solve(), SolveResult::Unsatisfiable(_)));
		let learned = learned.lock().unwrap();
		assert!(!learned.is_empty());
		assert!(learned
			.iter()
			.all(|cl| cl.iter().all(|l| vars.contains(l) || vars.contains(&!*l))));
	}

	/// Adds the clauses that put at most one pigeon in each hole.
	fn one_pigeon_per_hole(slv: &mut Minisat, x: &[Vec<Lit>]) {
		for hole in 0..x[0].len() {
			for [p, q] in (0..x.len()).array_combinations() {
				slv.add_clause([!x[p][hole], !x[q][hole]]).unwrap();
			}
		}
	}

	#[cfg(feature = "external-propagation")]
	#[test]
	fn persistent_assignment_listener() {
		use std::{cell::RefCell, rc::Rc};

		use crate::solver::propagation::{
			PersistentAssignmentListener, PersistentAssignmentNotifier,
		};

		#[derive(Default)]
		struct Recorder(Vec<Lit>);
		impl PersistentAssignmentListener for Recorder {
			fn notify_persistent_assignment(&mut self, lit: Lit) {
				self.0.push(lit);
			}
		}

		let mut slv = Minisat::default();
		let (a, b, c, d) = slv.new_var_range(4).iter_lits().collect_tuple().unwrap();
		// A root-level assignment before the listener connects is not notified.
		slv.add_clause([d]).unwrap();
		let listener = Rc::new(RefCell::new(Recorder::default()));
		slv.connect_persistent_assignment_listener(Rc::clone(&listener));
		assert_eq!(Rc::strong_count(&listener), 2);

		// The unit clause fixes `a`, and unit propagation then fixes `!b`.
		slv.add_clause([a]).unwrap();
		slv.add_clause([!a, !b]).unwrap();
		assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
		assert_eq!(listener.borrow().0, vec![a, !b]);

		// A disconnected listener is released and no longer notified.
		slv.disconnect_persistent_assignment_listener();
		assert_eq!(Rc::strong_count(&listener), 1);
		slv.add_clause([c]).unwrap();
		assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
		assert_eq!(listener.borrow().0, vec![a, !b]);
	}

	#[test]
	fn phase_and_unphase() {
		let mut slv = Minisat::default();
		let (a, b) = slv.new_var_range(2).iter_lits().collect_tuple().unwrap();
		let mut values = |slv: &mut Minisat| {
			let SolveResult::Satisfied(sol) = slv.solve() else {
				unreachable!()
			};
			(sol.value(a), sol.value(b))
		};
		slv.phase(a);
		slv.phase(!b);
		assert_eq!(values(&mut slv), (true, false));
		slv.phase(!a);
		slv.phase(b);
		assert_eq!(values(&mut slv), (false, true));
		// Without a phase, MiniSat decides the value it saved last, here from
		// the assumption.
		slv.phase(!b);
		assert!(matches!(slv.solve_assuming([b]), SolveResult::Satisfied(_)));
		slv.unphase(b);
		assert_eq!(values(&mut slv), (false, true));
	}

	/// Adds a clause for each of `pigeons` pigeons that puts it in one of
	/// `holes` holes, and returns the literal of each pigeon and hole.
	fn pigeons(slv: &mut Minisat, pigeons: usize, holes: usize) -> Vec<Vec<Lit>> {
		let x = (0..pigeons)
			.map(|_| slv.new_var_range(holes).iter_lits().collect_vec())
			.collect_vec();
		for pigeon in &x {
			slv.add_clause(pigeon.iter().copied()).unwrap();
		}
		x
	}

	#[test]
	fn solve() {
		let mut slv = Minisat::default();

		let a = slv.new_var().into();
		let b = slv.new_var().into();
		PairwiseEncoder::default()
			.encode(
				&mut slv,
				&CardinalityOne {
					lits: vec![a, b],
					cmp: LimitComp::Equal,
				},
			)
			.unwrap();
		let SolveResult::Satisfied(solution) = slv.solve() else {
			unreachable!()
		};
		assert!(
			(solution.value(!a) && solution.value(b)) || (solution.value(a) && solution.value(!b))
		);
	}

	#[test]
	fn solve_all_solutions() {
		let mut cnf = Cnf::default();
		let (a, b, c) = (cnf.new_lit(), cnf.new_lit(), cnf.new_lit());
		cnf.add_clause([a, b]).unwrap();
		cnf.add_clause([!a, c]).unwrap();
		let mut slv = Minisat::from(&cnf);
		assert_eq!(
			all_solutions(&mut slv, &[a, b, c]),
			vec![
				vec![a, b, c],
				vec![a, !b, c],
				vec![!a, b, c],
				vec![!a, b, !c],
			]
		);
	}

	#[test]
	fn terminate_callback() {
		let mut slv = Minisat::default();
		// The pigeonhole problem with 10 pigeons and 9 holes is hard to refute.
		let x = pigeons(&mut slv, 10, 9);
		one_pigeon_per_hole(&mut slv, &x);
		slv.set_terminate_callback(Some(|| TermSignal::Terminate));
		assert!(matches!(slv.solve(), SolveResult::Unknown));
	}

	#[test]
	fn terminate_callback_once() {
		let mut slv = Minisat::default();
		let (a, b) = slv.new_var_range(2).iter_lits().collect_tuple().unwrap();
		slv.add_clause([a, b]).unwrap();
		// The solver must stop at the first request, also if later polls
		// continue.
		let mut asked = false;
		slv.set_terminate_callback(Some(move || {
			if std::mem::replace(&mut asked, true) {
				TermSignal::Continue
			} else {
				TermSignal::Terminate
			}
		}));
		assert!(matches!(slv.solve(), SolveResult::Unknown));
		// The request holds for one call only.
		assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
	}

	#[test]
	fn test_failed() {
		let mut cnf = Cnf::default();
		let x = cnf.new_lit();
		let y = cnf.new_lit();
		cnf.add_clause([x, y]).unwrap();
		cnf.add_clause([!x, !y]).unwrap();
		cnf.add_clause([!x, y]).unwrap();
		let mut slv = Minisat::from(&cnf);
		match slv.solve_assuming([x, y]) {
			SolveResult::Unsatisfiable(fail) => {
				assert!(fail.fail(x), "`x` should be responsible");
			}
			_ => panic!(),
		};
		// Assumptions only hold for a single call.
		assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
	}

	#[test]
	fn unused_variable() {
		let mut slv = Minisat::default();
		let a = slv.new_lit();
		slv.add_clause([a]).unwrap();
		let SolveResult::Satisfied(sol) = slv.solve() else {
			unreachable!()
		};
		assert!(sol.value(a));
		// A variable declared after the last call and in no clause.
		let b = slv.new_lit();
		let SolveResult::Satisfied(sol) = slv.solve() else {
			unreachable!()
		};
		assert!(sol.value(a));
		let _ = sol.value(b);
	}

	#[cfg(feature = "external-propagation")]
	mod propagation {
		use std::{
			cell::RefCell,
			rc::Rc,
			sync::{
				atomic::{AtomicBool, Ordering},
				Arc,
			},
		};

		use itertools::Itertools;
		use traced_test::test;

		use crate::{
			solver::{
				minisat::{
					tests::{all_solutions, one_pigeon_per_hole, pigeons},
					Minisat,
				},
				propagation::{
					ClauseBuilder, ClausePersistence, ExternalPropagation, Propagator,
					PropagatorConfig, SearchDecision, Solution, SolvingActions,
				},
				Assumptions, FailedAssumptions, LearnCallback, SolveResult, Solver,
			},
			ClauseDatabase, ClauseDatabaseTools, Lit, Valuation, Var, VarRange,
		};

		/// Propagates that at most one variable of each group is true, and
		/// checks every notification.
		struct AtMostOne {
			groups: Vec<Vec<Var>>,
			/// Variables of `groups` that the solver observes.
			observed: Vec<Var>,
			trail: Trail,
			/// Propagated literal and the true literal that implies it.
			reasons: Vec<(Lit, Lit)>,
			/// Whether the propagator was notified of a restart.
			restarted: bool,
			/// Whether the solver learned a clause and has not yet notified the
			/// backtrack that follows it.
			learned: Arc<AtomicBool>,
		}

		/// Propagates `then` when `when` holds, but only above the root.
		struct LateImplication {
			when: Lit,
			then: Lit,
			trail: Trail,
		}

		#[derive(Default)]
		/// The assigned literals that a propagator was notified of.
		struct Trail {
			/// Assigned literals in notification order.
			lits: Vec<Lit>,
			/// Length of `lits` at the start of each decision level above the
			/// root.
			levels: Vec<usize>,
		}

		#[test]
		fn check_solution_sees_observed_only() {
			struct Literals(Vec<Lit>);
			impl Propagator for Literals {
				fn check_solution(
					&mut self,
					_: &mut dyn SolvingActions,
					sol: Solution<'_>,
				) -> bool {
					self.0 = sol.literals().to_vec();
					true
				}
			}
			impl PropagatorConfig for Literals {}

			let mut slv = Minisat::default();
			let vars = slv.new_var_range(5).collect_vec();
			let p = Rc::new(RefCell::new(Literals(Vec::new())));
			slv.connect_propagator(Rc::clone(&p));
			slv.add_observed_var(vars[1]);
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			let lits = &p.borrow().0;
			assert_eq!(lits.len(), 1);
			assert_eq!(lits[0].var(), vars[1]);
		}

		#[test]
		fn connect_after_root_units() {
			let mut slv = Minisat::default();
			let vars = slv.new_var_range(3).collect_vec();
			slv.add_clause([!Lit::from(vars[0])]).unwrap();
			let p = Rc::new(RefCell::new(AtMostOne::new(vars.clone())));
			slv.connect_propagator(Rc::clone(&p));
			for &v in &vars {
				slv.add_observed_var(v);
			}
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			assert!(p.borrow().trail.lits.contains(&!Lit::from(vars[0])));
			// The propagator keeps the full assignment until the next solve, as
			// in CaDiCaL, which then notifies the backtrack before new
			// assignments.
			assert_eq!(p.borrow().trail.lits.len(), vars.len());
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
		}

		#[test]
		fn decide_backtrack_and_assigned_literal() {
			/// Decides the negation of the first unassigned variable, but every
			/// odd decision names an assigned literal, and every fourth
			/// decision asks to backtrack one level.
			struct Decide {
				vars: Vec<Var>,
				trail: Trail,
				count: usize,
				backtracks: usize,
				assigned: usize,
				/// The requested level that the solver has not yet backtracked
				/// to.
				requested: Option<usize>,
			}
			impl Propagator for Decide {
				fn decide(&mut self, _: &mut dyn SolvingActions) -> SearchDecision {
					assert_eq!(self.requested, None, "the solver ignored a backtrack");
					self.count += 1;
					if self.count % 4 == 0 && !self.trail.levels.is_empty() {
						self.backtracks += 1;
						let level = self.trail.levels.len() - 1;
						self.requested = Some(level);
						return SearchDecision::Backtrack(level);
					}
					if self.count % 2 == 1 {
						if let Some(&l) = self.trail.lits.first() {
							self.assigned += 1;
							return SearchDecision::Assign(l);
						}
					}
					let lits = &self.trail.lits;
					self.vars
						.iter()
						.find(|&&v| !lits.iter().any(|l| l.var() == v))
						.map_or(SearchDecision::Free, |&v| {
							SearchDecision::Assign(!Lit::from(v))
						})
				}
				fn notify_assignment(&mut self, lits: &[Lit]) {
					self.trail.lits.extend_from_slice(lits);
				}
				fn notify_backtrack(&mut self, new_level: usize, _: bool) {
					if self.requested.is_some_and(|level| new_level <= level) {
						self.requested = None;
					}
					self.trail.backtrack(new_level);
				}
				fn notify_new_decision_level(&mut self) {
					self.trail.new_level();
				}
			}
			impl PropagatorConfig for Decide {}

			let clauses = |slv: &mut Minisat| {
				let lits = slv.new_var_range(5).iter_lits().collect_vec();
				let (a, b, c, d, e) = lits.iter().copied().collect_tuple().unwrap();
				slv.add_clause([a, b, c]).unwrap();
				slv.add_clause([!a, d]).unwrap();
				slv.add_clause([!b, !d, e]).unwrap();
				lits
			};
			let mut plain = Minisat::default();
			let lits = clauses(&mut plain);
			let expected = all_solutions(&mut plain, &lits);

			let mut slv = Minisat::default();
			let lits = clauses(&mut slv);
			let p = Rc::new(RefCell::new(Decide {
				vars: lits.iter().map(|l| l.var()).collect(),
				trail: Trail::default(),
				count: 0,
				backtracks: 0,
				assigned: 0,
				requested: None,
			}));
			slv.connect_propagator(Rc::clone(&p));
			for l in &lits {
				slv.add_observed_var(l.var());
			}
			assert_eq!(all_solutions(&mut slv, &lits), expected);
			assert!(p.borrow().backtracks > 0);
			assert!(p.borrow().assigned > 0);
		}

		#[test]
		fn disconnect_then_solve() {
			let mut slv = Minisat::default();
			let vars = slv.new_var_range(3).collect_vec();
			slv.add_clause(vars.iter().map(|&v| Lit::from(v))).unwrap();
			let p = Rc::new(RefCell::new(AtMostOne::new(vars.clone())));
			slv.connect_propagator(Rc::clone(&p));
			for &v in &vars {
				slv.add_observed_var(v);
			}
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			slv.disconnect_propagator();
			assert_eq!(Rc::strong_count(&p), 1);
			let lits = vars.iter().map(|&v| Lit::from(v)).collect_vec();
			// Without the propagator, all 7 solutions of the clause remain.
			assert_eq!(all_solutions(&mut slv, &lits).len(), 7);
		}

		#[test]
		fn explain_after_backtrack_notification() {
			// The propagator alone puts at most one pigeon in each hole.
			let mut slv = Minisat::default();
			let x = pigeons(&mut slv, 8, 7);
			let holes = (0..7)
				.map(|hole| x.iter().map(|pigeon| pigeon[hole].var()).collect_vec())
				.collect_vec();
			let p = Rc::new(RefCell::new(AtMostOne::groups(holes)));
			let learned = Arc::clone(&p.borrow().learned);
			slv.set_learn_callback(Some(move |_: &mut dyn Iterator<Item = Lit>| {
				learned.store(true, Ordering::Relaxed);
			}));
			slv.connect_propagator(Rc::clone(&p));
			for pigeon in &x {
				for l in pigeon {
					slv.add_observed_var(l.var());
				}
			}
			assert!(matches!(slv.solve(), SolveResult::Unsatisfiable(_)));
		}

		#[test]
		fn failed_assumption_through_late_root_propagation() {
			let mut slv = Minisat::default();
			// `z` comes first, so that it is the first decision without
			// assumptions.
			let (z, a, x, y) = slv.new_var_range(4).iter_lits().collect_tuple().unwrap();
			slv.add_clause([x]).unwrap();
			slv.add_clause([!z, !y]).unwrap();
			let p = Rc::new(RefCell::new(LateImplication::new(x, z)));
			slv.connect_propagator(Rc::clone(&p));
			slv.add_observed_var(x.var());
			slv.add_observed_var(z.var());

			// The propagator implies `z` from the root literal `x` above the
			// root, so `z` gets a lazy reason of only root literals.
			match slv.solve_assuming([a, y]) {
				SolveResult::Unsatisfiable(fail) => {
					assert!(fail.fail(y));
					assert!(!fail.fail(a));
				}
				_ => unreachable!(),
			}

			// The analysis must not leave marks that corrupt later conflicts.
			assert_eq!(
				all_solutions(&mut slv, &[a, x, y, z]),
				vec![vec![a, x, !y, z], vec![!a, x, !y, z],]
			);
		}

		#[test]
		fn is_decision() {
			/// Records which of `vars` are decisions in the accepted model.
			struct Decisions {
				vars: Vec<Var>,
				decisions: Vec<bool>,
			}
			impl Propagator for Decisions {
				fn check_solution(
					&mut self,
					slv: &mut dyn SolvingActions,
					sol: Solution<'_>,
				) -> bool {
					self.decisions = self
						.vars
						.iter()
						.map(|&v| {
							let lit = if sol.value(v.into()) {
								v.into()
							} else {
								!Lit::from(v)
							};
							slv.is_decision(lit)
						})
						.collect();
					true
				}
			}
			impl PropagatorConfig for Decisions {}

			let mut slv = Minisat::default();
			let (x, y, z) = slv.new_var_range(3).iter_lits().collect_tuple().unwrap();
			slv.add_clause([x]).unwrap();
			slv.add_clause([!y, z]).unwrap();
			slv.add_clause([y, !z]).unwrap();
			let p = Rc::new(RefCell::new(Decisions {
				vars: vec![x.var(), y.var(), z.var()],
				decisions: Vec::new(),
			}));
			slv.connect_propagator(Rc::clone(&p));
			for l in [x, y, z] {
				slv.add_observed_var(l.var());
			}
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			// `x` is fixed at the root, and `y` and `z` are equal, so the
			// decision on one implies the other.
			let decisions = &p.borrow().decisions;
			assert!(!decisions[0]);
			assert_eq!(decisions[1..].iter().filter(|&&d| d).count(), 1);
		}

		#[test]
		fn new_variable_in_accepted_model() {
			struct NewVarOnCheck {
				created: Option<Var>,
			}
			impl Propagator for NewVarOnCheck {
				fn check_solution(
					&mut self,
					slv: &mut dyn SolvingActions,
					_: Solution<'_>,
				) -> bool {
					if self.created.is_none() {
						self.created = Some(slv.new_observed_var());
					}
					true
				}
			}
			impl PropagatorConfig for NewVarOnCheck {}

			let mut slv = Minisat::default();
			let a = slv.new_lit();
			slv.add_clause([a]).unwrap();
			let p = Rc::new(RefCell::new(NewVarOnCheck { created: None }));
			slv.connect_propagator(Rc::clone(&p));
			let SolveResult::Satisfied(sol) = slv.solve() else {
				unreachable!()
			};
			let created = p.borrow().created.unwrap();
			// Both values are possible, but the variable must be assigned.
			let _ = sol.value(created.into());
			assert!(sol.value(a));
		}

		#[test]
		fn notify_restart() {
			// The pigeonhole problem with 7 pigeons and 6 holes takes enough
			// conflicts to restart.
			let mut slv = Minisat::default();
			let x = pigeons(&mut slv, 7, 6);
			one_pigeon_per_hole(&mut slv, &x);
			let hole = x.iter().map(|pigeon| pigeon[0].var()).collect_vec();
			let p = Rc::new(RefCell::new(AtMostOne::new(hole.clone())));
			slv.connect_propagator(Rc::clone(&p));
			for v in hole {
				slv.add_observed_var(v);
			}
			assert!(matches!(slv.solve(), SolveResult::Unsatisfiable(_)));
			assert!(p.borrow().restarted);
		}

		#[test]
		fn observe_root_unit_after_connect() {
			let mut slv = Minisat::default();
			let vars = slv.new_var_range(3).collect_vec();
			let p = Rc::new(RefCell::new(AtMostOne::new(vars.clone())));
			p.borrow_mut().observed = vec![vars[1], vars[2]];
			slv.connect_propagator(Rc::clone(&p));
			slv.add_observed_var(vars[1]);
			slv.add_observed_var(vars[2]);
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			// Fix the first variable at the root before the solver observes it.
			slv.add_clause([Lit::from(vars[0])]).unwrap();
			assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
			slv.add_observed_var(vars[0]);
			p.borrow_mut().observed.push(vars[0]);
			let SolveResult::Satisfied(sol) = slv.solve() else {
				unreachable!()
			};
			assert!(sol.value(vars[0].into()));
			assert!(!sol.value(vars[1].into()));
			assert!(!sol.value(vars[2].into()));
			assert!(p.borrow().trail.lits.contains(&Lit::from(vars[0])));
		}

		#[test]
		fn propagate_at_most_one() {
			let mut slv = Minisat::default();
			let vars = slv.new_var_range(4).collect_vec();
			let free = slv.new_lit();
			let p = Rc::new(RefCell::new(AtMostOne::new(vars.clone())));
			slv.connect_propagator(Rc::clone(&p));
			for &v in &vars {
				slv.add_observed_var(v);
			}
			slv.add_clause(vars.iter().map(|&v| Lit::from(v))).unwrap();
			slv.add_clause([free, Lit::from(vars[3])]).unwrap();

			let mut lits = vars.iter().map(|&v| Lit::from(v)).collect_vec();
			lits.push(free);
			let solns = all_solutions(&mut slv, &lits);
			// Exactly one of `vars`, and `free` must hold unless `vars[3]`
			// does.
			let expected = (0..4)
				.flat_map(|i| {
					let base = (0..4)
						.map(|j| {
							if i == j {
								Lit::from(vars[j])
							} else {
								!Lit::from(vars[j])
							}
						})
						.collect_vec();
					let frees = if i == 3 {
						vec![free, !free]
					} else {
						vec![free]
					};
					frees.into_iter().map(move |f| {
						let mut s = base.clone();
						s.push(f);
						s
					})
				})
				.sorted()
				.collect_vec();
			assert_eq!(solns, expected);
		}

		#[test]
		fn remove_and_reset_observed_vars() {
			struct Record(Vec<Lit>);
			impl Propagator for Record {
				fn notify_assignment(&mut self, lits: &[Lit]) {
					self.0.extend_from_slice(lits);
				}
			}
			impl PropagatorConfig for Record {}

			let mut slv = Minisat::default();
			let vars = slv.new_var_range(3).collect_vec();
			let p = Rc::new(RefCell::new(Record(Vec::new())));
			slv.connect_propagator(Rc::clone(&p));
			for &v in &vars {
				slv.add_observed_var(v);
			}
			let mut notified = |slv: &mut Minisat| {
				p.borrow_mut().0.clear();
				assert!(matches!(slv.solve(), SolveResult::Satisfied(_)));
				p.borrow().0.iter().map(|l| l.var()).sorted().collect_vec()
			};
			assert_eq!(notified(&mut slv), vars);
			slv.remove_observed_var(vars[2]);
			assert_eq!(notified(&mut slv), vars[..2]);
			slv.reset_observed_vars();
			assert_eq!(notified(&mut slv), []);
		}

		#[test]
		fn user_propagator_check_only() {
			struct Dist2 {
				vars: VarRange,
				tmp: Vec<Vec<Lit>>,
				/// Whether the propagator rejected a model and still provides
				/// clauses.
				rejected: bool,
			}
			impl Propagator for Dist2 {
				fn check_solution(
					&mut self,
					_slv: &mut dyn SolvingActions,
					model: Solution<'_>,
				) -> bool {
					let mut vars = self.vars.clone();
					while let Some(v) = vars.next() {
						if model.value(v.into()) {
							for o in vars.clone().take(2) {
								if model.value(o.into()) {
									self.tmp.push(vec![!v, !o]);
								}
							}
						}
					}
					self.rejected |= !self.tmp.is_empty();
					self.tmp.is_empty()
				}
				fn notify_assignment(&mut self, _: &[Lit]) {
					panic!("a lazy propagator is not notified");
				}
				fn provide_clause(
					&mut self,
					_slv: &mut dyn SolvingActions,
					mut clause: ClauseBuilder<'_>,
				) -> Option<ClausePersistence> {
					assert!(self.rejected, "asked for clauses before a rejected model");
					let Some(c) = self.tmp.pop() else {
						self.rejected = false;
						return None;
					};
					clause.extend(c);
					Some(ClausePersistence::Forgettable)
				}
			}
			impl PropagatorConfig for Dist2 {
				const CHECK_ONLY: bool = true;
			}

			let mut slv = Minisat::default();
			let vars = slv.new_var_range(5);
			let p = Rc::new(RefCell::new(Dist2 {
				vars,
				tmp: Vec::new(),
				rejected: false,
			}));
			slv.connect_propagator(Rc::clone(&p));
			slv.add_clause(vars).unwrap();
			for v in vars {
				slv.add_observed_var(v)
			}

			let lits = vars.clone().iter_lits().collect_vec();
			let (a, b, c, d, e) = lits.iter().copied().collect_tuple().unwrap();
			assert_eq!(
				all_solutions(&mut slv, &lits),
				vec![
					vec![a, !b, !c, d, !e],
					vec![a, !b, !c, !d, e],
					vec![a, !b, !c, !d, !e],
					vec![!a, b, !c, !d, e],
					vec![!a, b, !c, !d, !e],
					vec![!a, !b, c, !d, !e],
					vec![!a, !b, !c, d, !e],
					vec![!a, !b, !c, !d, e],
				]
			);
			assert!(p.borrow().tmp.is_empty());

			slv.disconnect_propagator();
			assert_eq!(Rc::strong_count(&p), 1);
		}

		impl AtMostOne {
			fn groups(groups: Vec<Vec<Var>>) -> Self {
				Self {
					observed: groups.concat(),
					groups,
					trail: Trail::default(),
					reasons: Vec::new(),
					restarted: false,
					learned: Arc::default(),
				}
			}

			fn new(vars: Vec<Var>) -> Self {
				Self::groups(vec![vars])
			}
		}
		impl Propagator for AtMostOne {
			fn check_solution(&mut self, _: &mut dyn SolvingActions, sol: Solution<'_>) -> bool {
				for group in &self.groups {
					let count = group
						.iter()
						.filter(|&&v| self.observed.contains(&v) && sol.value(v.into()))
						.count();
					assert!(count <= 1, "propagation should prevent this model");
				}
				// Every observed variable is assigned and notified.
				for &v in &self.observed {
					let l = if sol.value(v.into()) {
						v.into()
					} else {
						!Lit::from(v)
					};
					assert!(self.trail.lits.contains(&l), "{l:?} was not notified");
				}
				true
			}
			fn explain_propagation(&mut self, propagated_lit: Lit, mut clause: ClauseBuilder<'_>) {
				assert!(
					!self.learned.load(Ordering::Relaxed),
					"asked to explain {propagated_lit:?} before the backtrack notification"
				);
				let &(_, cause) = self
					.reasons
					.iter()
					.find(|(l, _)| *l == propagated_lit)
					.unwrap();
				clause.extend([propagated_lit, !cause]);
			}
			fn notify_assignment(&mut self, lits: &[Lit]) {
				for &l in lits {
					assert!(self.observed.contains(&l.var()), "{l:?} is not observed");
					assert!(!self.trail.lits.contains(&l), "{l:?} notified twice");
				}
				self.trail.lits.extend_from_slice(lits);
			}
			fn notify_backtrack(&mut self, new_level: usize, restart: bool) {
				self.learned.store(false, Ordering::Relaxed);
				self.restarted |= restart;
				self.trail.backtrack(new_level);
				let lits = &self.trail.lits;
				self.reasons.retain(|(l, _)| lits.contains(l));
			}
			fn notify_new_decision_level(&mut self) {
				self.trail.new_level();
			}
			fn propagate(&mut self, _: &mut dyn SolvingActions) -> Option<Lit> {
				let lits = &self.trail.lits;
				let (other, cause) = self.groups.iter().find_map(|group| {
					let &cause = lits
						.iter()
						.find(|l| !l.is_negated() && group.contains(&l.var()))?;
					// Propagating a false literal reports a conflict.
					let other = group
						.iter()
						.map(|&v| !Lit::from(v))
						.find(|&l| l.var() != cause.var() && !lits.contains(&l))?;
					Some((other, cause))
				})?;
				if !self.reasons.iter().any(|(l, _)| *l == other) {
					self.reasons.push((other, cause));
				}
				Some(other)
			}
		}
		impl PropagatorConfig for AtMostOne {}
		impl LateImplication {
			fn new(when: Lit, then: Lit) -> Self {
				Self {
					when,
					then,
					trail: Trail::default(),
				}
			}
		}
		impl Propagator for LateImplication {
			fn check_solution(&mut self, _: &mut dyn SolvingActions, sol: Solution<'_>) -> bool {
				!sol.value(self.when) || sol.value(self.then)
			}
			fn explain_propagation(&mut self, propagated_lit: Lit, mut clause: ClauseBuilder<'_>) {
				assert_eq!(propagated_lit, self.then);
				clause.extend([self.then, !self.when]);
			}
			fn notify_assignment(&mut self, lits: &[Lit]) {
				self.trail.lits.extend_from_slice(lits);
			}
			fn notify_backtrack(&mut self, new_level: usize, _: bool) {
				self.trail.backtrack(new_level);
			}
			fn notify_new_decision_level(&mut self) {
				self.trail.new_level();
			}
			fn propagate(&mut self, _: &mut dyn SolvingActions) -> Option<Lit> {
				let fire = !self.trail.levels.is_empty()
					&& self.trail.lits.contains(&self.when)
					&& !self.trail.lits.contains(&self.then);
				fire.then_some(self.then)
			}
		}
		impl PropagatorConfig for LateImplication {}

		impl Trail {
			/// Forgets the literals assigned above `new_level`.
			fn backtrack(&mut self, new_level: usize) {
				if new_level < self.levels.len() {
					self.lits.truncate(self.levels[new_level]);
					self.levels.truncate(new_level);
				}
			}

			fn new_level(&mut self) {
				self.levels.push(self.lits.len());
			}
		}
	}
}
