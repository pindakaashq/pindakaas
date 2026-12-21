//! Internal `pindakaas.pindakaas` Python bindings.
//!
//! The Python package wraps these types with modelling and solver interfaces.
//! Solver results borrow backend state; their context managers keep the solver
//! checked out until the borrowed result has been dropped.
#![expect(
	clippy::upper_case_acronyms,
	reason = "Python naming for exposed types"
)]

use std::sync::PoisonError;

use pyo3::{create_exception, exceptions::PyException, prelude::*};

// Avoid orphan rule preventing impl PyErr on pindakaas::Unsatisfiable
struct ErrWrapper(PyErr);

// The wrapper lets `?` convert Rust errors into Python exceptions.
type Result<R = (), E = ErrWrapper> = std::result::Result<R, E>;

impl From<::pindakaas::Unsatisfiable> for ErrWrapper {
	fn from(_: ::pindakaas::Unsatisfiable) -> Self {
		Self(Unsatisfiable::new_err(
			"The given constraint was found to be Unsatisfiable during encoding",
		))
	}
}

impl<T> From<PoisonError<T>> for ErrWrapper {
	fn from(e: PoisonError<T>) -> Self {
		Self(PyException::new_err(e.to_string()))
	}
}

impl From<PyErr> for ErrWrapper {
	fn from(err: PyErr) -> Self {
		ErrWrapper(err)
	}
}

impl From<ErrWrapper> for PyErr {
	fn from(err: ErrWrapper) -> Self {
		err.0
	}
}

create_exception! {
	pindakaas,
	InvalidEncoder,
	PyException,
	"Raised when the chosen encoder does not support the constraint (e.g. when the `PairwiseEncoder` encoder for AMO constraints is used to encode a PB constraint)."
}
create_exception! {
	pindakaas,
	Unsatisfiable,
	PyException,
	"Raised when the given constraint is found to be Unsatisfiable during encoding."
}

#[pymodule]
mod pindakaas {
	use std::{
		cell::RefCell,
		fmt::{self, Display},
		num::NonZeroI32,
		rc::Rc,
	};

	use itertools::Itertools;
	use pindakaas::{
		constraint::{
			bool_linear::NormalizedBoolLinear,
			cardinality::Cardinality,
			cardinality_one::{
				BitwiseEncoder, CardinalityOne, LadderEncoder, PairwiseEncoder, ProductEncoder,
			},
			count::{Count, SortingNetworkEncoder, SortingNetworkStrategy},
			implied::Implied as BaseImplied,
			int_linear::NormalizedIntLinear,
			linear::{
				AdderEncoder, Comparator, DecisionDiagramEncoder, LinExp as BaseBoolLinExp,
				Linear as BaseBoolLinCon, LinearEncoder, MixedRadixEncoder,
				SequentialCounterEncoder, TotalizerEncoder, WatchdogEncoder,
			},
			propositional_logic::{Formula as BaseFormula, TseitinEncoder},
		},
		decision::integer::IntVar as BaseIntVar,
		BoolVal as BaseBoolVal, ClauseDatabase, ClauseDatabaseTools, Cnf, Encoder as EncoderTrait,
		Lit as BaseLit, RangeList, VarRange as BaseVarRange, Wcnf,
	};
	use pyo3::{
		exceptions::PyValueError,
		prelude::*,
		types::{PyDict, PyIterator},
	};

	#[pymodule_export]
	use crate::InvalidEncoder;
	use crate::Result;
	#[pymodule_export]
	use crate::Unsatisfiable;

	#[derive(FromPyObject)]
	/// Argument capture for types that can become :class:`LinExp`.
	enum BoolLinArg {
		Bool(bool),
		BoolLin(LinExp),
		Int(i64),
		IntVar(IntVar),
		Lit(Lit),
	}

	#[pyclass(frozen, from_py_object, unsendable)]
	#[derive(Clone, Debug)]
	/// A Boolean linear constraint, also known as a pseudo-Boolean constraint.
	struct BoolLinCon(BaseBoolLinCon);

	#[pyclass(frozen, from_py_object)]
	#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
	/// A Boolean literal, or a constant where the answer is already settled.
	///
	/// Asking an integer variable about a value gives one of these: the literal
	/// that says it, or `True`/`False` where the domain already decides. It is
	/// accepted anywhere a :class:`Lit` is, so a clause can be written without
	/// checking which it is.
	struct BoolVal(BaseBoolVal);

	#[pyclass]
	#[derive(Clone, Debug, Default)]
	/// The internal representation of a CNF formula.
	struct CNFInner(Cnf);

	#[derive(FromPyObject)]
	/// Argument capture for what a clause can be written over.
	enum ClauseArg {
		Bool(bool),
		BoolVal(BoolVal),
		Lit(Lit),
	}

	#[derive(FromPyObject)]
	/// Argument capture for types that represent constraint that can be encoded
	/// into a CNF formula.
	enum ConstraintArg {
		/// A Boolean linear constraint
		BoolLin(BoolLinCon),
		/// A propositional formula to be enforced.
		Formula(Formula),
		/// A constraint that holds only where its condition does.
		Implied(Implied),
	}

	#[expect(non_camel_case_types, reason = "match python naming convention")]
	#[pyclass(eq, eq_int, frozen, from_py_object)]
	#[derive(Clone, Copy, Debug, PartialEq)]
	/// Encoding algorithm.
	///
	/// Selecting an incompatible constraint type raises
	/// :class:`InvalidEncoder`.
	enum Encoder {
		// TODO These doc-strings do not show up, upstream issue: https://github.com/PyO3/pyo3/issues/5197
		/// A binary adder circuit for Boolean linear constraints.
		ADDER,
		/// Binary-index at-most-one encoding.
		BITWISE,
		/// A decision diagram for Boolean linear constraints.
		DECISION_DIAGRAM,
		/// Ladder at-most-one encoding.
		LADDER,
		/// Mixed-radix partial sums for Boolean linear constraints.
		MIXED_RADIX,
		/// Pairwise at-most-one clauses, without auxiliary variables.
		PAIRWISE,
		/// Recursive product at-most-one encoding.
		PRODUCT,
		/// Running totals for Boolean linear constraints.
		SEQUENTIAL_COUNTER,
		/// A comparator network for Boolean linear constraints.
		SORTING_NETWORK,
		/// A balanced tree of partial sums for Boolean linear constraints.
		TOTALIZER,
		/// The Tseitin transformation for propositional formulas.
		TSEITIN,
		/// A polynomial watchdog for Boolean linear constraints.
		WATCHDOG,
	}

	#[pyclass(frozen, from_py_object)]
	#[derive(Clone, Debug)]
	/// A propositional logic formula.
	struct Formula(BaseFormula<BaseBoolVal>);

	#[derive(FromPyObject)]
	/// Argument capture for types that can become :class:`Formula`.
	enum FormulaArg {
		Const(bool),
		Formula(Formula),
		Lit(Lit),
	}

	#[pyclass(frozen, from_py_object, unsendable)]
	#[derive(Clone, Debug)]
	/// A Boolean linear constraint that holds only where its condition does,
	/// made by :meth:`BoolLinCon.implied_by`.
	struct Implied(BaseImplied<BaseBoolLinCon>);

	#[pyclass(frozen, from_py_object, unsendable)]
	#[derive(Clone, Debug)]
	/// An integer decision variable, or a view of one.
	///
	/// The variable holds whichever Boolean encodings the constraints it
	/// appears in turn out to need, and channels between them where more than
	/// one is called for. Nothing is encoded until it is used.
	///
	/// Arithmetic with an integer gives a view of the same variable, see the
	/// Rust documentation of `IntVar`.
	struct IntVar(BaseIntVar);

	#[derive(IntoPyObject)]
	/// The result of arithmetic on an :class:`IntVar`.
	enum IntVarArithmetic {
		IntVar(IntVar),
		LinExp(LinExp),
	}

	struct LinEncoderWrapper<'py> {
		/// Method chosen by the user.
		method: Option<Encoder>,
		/// Options for the encoder that runs, read just before it does.
		options: Bound<'py, PyDict>,
		/// Why the encoder did not run, raised once aggregation has settled the
		/// form of the constraint.
		error: RefCell<Option<PyErr>>,
	}

	#[pyclass(from_py_object, unsendable)]
	#[derive(Clone, Debug)]
	/// A Boolean linear expression, also known as a pseudo-Boolean expression.
	///
	/// Using operators `<`, `<=`, `==`, `>=`, and `>` with a `int` right hand
	/// side, the expression can be turned into a :class:`BoolLinCon`.
	///
	/// Internally a shared, immutable tree of the sums and multiplications
	/// that built it, so that `+` and `*` take constant time and Python's
	/// `sum` stays linear. The tree is flattened once into the Rust `LinExp`
	/// when it is compared into a constraint.
	struct LinExp(Rc<LinNode>);

	#[derive(Debug)]
	/// A node of the expression tree of :class:`LinExp`. A wrapper around
	/// [`LinNodeKind`] so that its `Drop` can still move the children out.
	struct LinNode(LinNodeKind);

	#[derive(Debug)]
	enum LinNodeKind {
		/// An expression built directly.
		Leaf(BaseBoolLinExp),
		/// The sum of two expressions, left first.
		Add(Rc<LinNode>, Rc<LinNode>),
		/// An expression multiplied by a constant.
		Scale(Rc<LinNode>, i64),
	}

	impl LinNode {
		fn new(kind: LinNodeKind) -> Rc<Self> {
			Rc::new(Self(kind))
		}
	}

	#[pyclass(frozen, from_py_object)]
	#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
	/// A Boolean literal, representing a Boolean variable or its negation.
	struct Lit(BaseLit);

	struct PyDbWrapper<'a>(&'a Bound<'a, PyAny>);

	#[pyclass]
	#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
	/// Representation of a continuous range of variables.
	struct VarRange(BaseVarRange);

	#[pyclass]
	#[derive(Clone, Debug, Default)]
	/// The internal representation of a CNF formula where clauses have optional
	/// associated weights.
	struct WCNFInner(Wcnf);

	#[pyfunction]
	fn _wrap_encode_constraint(
		obj: &Bound<'_, PyAny>,
		con: ConstraintArg,
		enc: Option<Encoder>,
		options: Bound<'_, PyDict>,
	) -> Result {
		encode_constraint(&mut PyDbWrapper(obj), con, enc, &options)
	}

	#[pyfunction]
	/// Create an integer variable held in the binary encoding it was found on.
	fn _wrap_int_var_from_binary_literals(
		domain: Vec<(i64, i64)>,
		bits: Vec<Lit>,
		counts_from: i64,
	) -> IntVar {
		let bits = bits
			.into_iter()
			.map(|l| BaseBoolVal::Lit(l.0))
			.collect_vec();
		let x = BaseIntVar::from_binary_encoding(int_var_domain(domain), &bits, counts_from);
		IntVar(x)
	}

	#[pyfunction]
	/// Create an integer variable held in the direct encoding it was found on.
	fn _wrap_int_var_from_direct_literals(domain: Vec<(i64, i64)>, literals: Vec<Lit>) -> IntVar {
		let literals = literals.into_iter().map(|l| l.0).collect_vec();
		let x = BaseIntVar::from_direct_encoding(int_var_domain(domain), &literals);
		IntVar(x)
	}

	#[pyfunction]
	/// Create an integer variable held in the order encoding it was found on.
	fn _wrap_int_var_from_order_literals(domain: Vec<(i64, i64)>, literals: Vec<Lit>) -> IntVar {
		let literals = literals.into_iter().map(|l| l.0).collect_vec();
		let x = BaseIntVar::from_order_encoding(int_var_domain(domain), &literals);
		IntVar(x)
	}

	/// Internal function to help with the encoding of a constraint given an
	/// optional encoder.
	fn encode_constraint<Db>(
		db: &mut Db,
		con: ConstraintArg,
		enc: Option<Encoder>,
		options: &Bound<'_, PyDict>,
	) -> Result
	where
		Db: ClauseDatabase + ?Sized,
	{
		let con = match con {
			// `true → C` is `C`, which the encoders give its plain encoding.
			ConstraintArg::BoolLin(lin) => BaseImplied::new(BaseBoolVal::Const(true), lin.0),
			ConstraintArg::Formula(f) => {
				return match enc.unwrap_or(Encoder::TSEITIN) {
					Encoder::TSEITIN => {
						Encoder::TSEITIN.take_no_options(options)?;
						TseitinEncoder.encode(db, &f.0)?;
						Ok(())
					}
					enc => Err(enc.unable_to_encode("Formula").into()),
				};
			}
			ConstraintArg::Implied(con) => con.0,
		};
		let wrapper = LinEncoderWrapper {
			method: enc,
			options: options.clone(),
			error: RefCell::new(None),
		};
		// Aggregation may settle the constraint without the encoder, so the
		// options are checked first.
		wrapper.check_options()?;
		let encoder = LinearEncoder::new(wrapper);
		encoder.encode(db, &con)?;
		// The form is only known once the constraint is aggregated, so an
		// encoder that cannot run is reported here.
		if let Some(err) = encoder.variant_encoder().error.take() {
			return Err(err.into());
		}
		Ok(())
	}

	/// The domain of an integer variable, from the inclusive intervals Python
	/// put it in.
	fn int_var_domain(domain: Vec<(i64, i64)>) -> RangeList<i64> {
		RangeList::from_iter(domain.into_iter().map(|(start, end)| start..=end))
	}

	impl From<ClauseArg> for BaseBoolVal {
		fn from(arg: ClauseArg) -> Self {
			match arg {
				ClauseArg::Bool(b) => BaseBoolVal::Const(b),
				ClauseArg::BoolVal(v) => v.0,
				ClauseArg::Lit(l) => BaseBoolVal::Lit(l.0),
			}
		}
	}

	impl BoolLinArg {
		fn as_bool_lin_exp(&self) -> LinExp {
			match self {
				&BoolLinArg::Bool(b) => LinExp::leaf(b.into()),
				BoolLinArg::BoolLin(exp) => exp.clone(),
				&BoolLinArg::Int(i) => LinExp::leaf(i.into()),
				BoolLinArg::IntVar(x) => LinExp::leaf(x.0.clone().into()),
				&BoolLinArg::Lit(l) => LinExp::leaf(l.0.into()),
			}
		}
	}

	#[pymethods]
	impl BoolLinCon {
		fn __str__(&self) -> String {
			self.0.to_string()
		}

		/// The constraint ``condition → self``.
		fn implied_by(&self, condition: ClauseArg) -> Implied {
			Implied(self.0.clone().implied_by(BaseBoolVal::from(condition)))
		}
	}

	#[pymethods]
	impl BoolVal {
		fn __invert__(&self) -> Self {
			Self(!self.0)
		}

		fn __repr__(&self) -> String {
			match self.0 {
				BaseBoolVal::Const(b) => format!("{b}"),
				BaseBoolVal::Lit(l) => format!("{l}"),
			}
		}

		/// Returns the literal, or `None` where the value is already settled.
		fn lit(&self) -> Option<Lit> {
			match self.0 {
				BaseBoolVal::Lit(l) => Some(Lit(l)),
				BaseBoolVal::Const(_) => None,
			}
		}

		/// Returns the constant value, or `None` if the value is not yet
		/// settled.
		fn value(&self) -> Option<bool> {
			match self.0 {
				BaseBoolVal::Const(b) => Some(b),
				BaseBoolVal::Lit(_) => None,
			}
		}
	}

	#[pymethods]
	impl CNFInner {
		fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
			let clause: Vec<ClauseArg> = clause
				.into_iter()
				.map(|any| any.and_then(|lit| lit.extract::<ClauseArg>()))
				.try_collect()?;
			self.0
				.add_clause(clause.into_iter().map(BaseBoolVal::from))?;
			Ok(())
		}

		fn add_encoding(
			&mut self,
			con: ConstraintArg,
			enc: Option<Encoder>,
			options: Bound<'_, PyDict>,
		) -> Result {
			encode_constraint(&mut self.0, con, enc, &options)
		}

		fn clauses(&self) -> Vec<Vec<Lit>> {
			self.0
				.iter()
				.map(|c| c.iter().map(|&lit| Lit(lit)).collect())
				.collect()
		}

		/// The clauses as lists of DIMACS integers, without creating a `Lit`
		/// object for each literal.
		#[pyo3(name = "_clauses_as_int")]
		fn clauses_as_int(&self) -> Vec<Vec<i32>> {
			self.0
				.iter()
				.map(|c| c.iter().map(|&lit| lit.into()).collect())
				.collect()
		}

		#[new]
		fn new() -> Self {
			Self(Default::default())
		}

		fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
			let range = self.0.new_var_range(num_vars);
			Ok(VarRange(range))
		}

		fn to_dimacs(&self) -> String {
			self.0.to_string()
		}

		fn variables(&self) -> VarRange {
			VarRange(self.0.variables())
		}
	}

	impl Encoder {
		/// Give each of `options` to `take`, which says whether this encoder
		/// takes it.
		fn read_options(
			self,
			options: &Bound<'_, PyDict>,
			mut take: impl FnMut(&str, &Bound<'_, PyAny>) -> PyResult<bool>,
		) -> PyResult<()> {
			for (key, value) in options {
				let key: String = key.extract()?;
				if !take(&key, &value)? {
					return Err(InvalidEncoder::new_err(format!(
						"{self:?} does not take the option `{key}'"
					)));
				}
			}
			Ok(())
		}

		/// Refuse `options` unless there are none, for an encoder that takes
		/// none.
		fn take_no_options(self, options: &Bound<'_, PyDict>) -> PyResult<()> {
			self.read_options(options, |_, _| Ok(false))
		}

		/// The error for a constraint form this encoder does not take.
		fn unable_to_encode(self, con_ty: &str) -> PyErr {
			InvalidEncoder::new_err(format!(
				"Unable to encode object of type `{con_ty}' using {self:?}"
			))
		}
	}

	#[pymethods]
	impl Formula {
		fn __and__(&self, other: FormulaArg) -> Self {
			Self(self.0.clone() & other.as_formula())
		}

		fn __eq__(&self, other: FormulaArg) -> Self {
			use BaseFormula::*;

			Formula(Equiv(vec![self.0.clone(), other.as_formula()]))
		}

		fn __ge__(&self, other: FormulaArg) -> Self {
			use BaseFormula::*;

			Self(Implies(other.as_formula().into(), self.0.clone().into()))
		}

		fn __gt__(&self, other: FormulaArg) -> Self {
			Self(self.0.clone() & !other.as_formula())
		}

		fn __invert__(&self) -> Self {
			Self(!self.0.clone())
		}

		fn __le__(&self, other: FormulaArg) -> Self {
			use BaseFormula::*;

			Self(Implies(self.0.clone().into(), other.as_formula().into()))
		}

		fn __lt__(&self, other: FormulaArg) -> Self {
			Self(!self.0.clone() & other.as_formula())
		}

		fn __ne__(&self, other: FormulaArg) -> Self {
			self.__xor__(other)
		}

		fn __or__(&self, other: FormulaArg) -> Self {
			Formula(self.0.clone() | other.as_formula())
		}

		fn __rand__(&self, other: FormulaArg) -> Self {
			self.__and__(other)
		}

		fn __ror__(&self, other: FormulaArg) -> Self {
			self.__or__(other)
		}

		fn __rxor__(&self, other: FormulaArg) -> Self {
			self.__xor__(other)
		}

		fn __str__(&self) -> String {
			self.0.to_string()
		}

		fn __xor__(&self, other: FormulaArg) -> Self {
			Formula(self.0.clone() ^ other.as_formula())
		}

		/// The formula ``condition → self``.
		fn implied_by(&self, condition: ClauseArg) -> Self {
			Self(self.0.clone().implied_by(BaseBoolVal::from(condition)))
		}
	}

	impl FormulaArg {
		/// Internal method used to convert the :class:`FormulaArg` into a
		/// :class:`BaseFormula<BaseBoolVal>`.
		fn as_formula(&self) -> BaseFormula<BaseBoolVal> {
			use BaseFormula::*;

			match self {
				FormulaArg::Const(b) => Atom(BaseBoolVal::Const(*b)),
				FormulaArg::Formula(formula) => formula.0.clone(),
				FormulaArg::Lit(lit) => lit.as_formula(),
			}
		}
	}

	#[pymethods]
	impl IntVar {
		/// The view `x + k` where `other` is an integer `k`, and the expression
		/// `x + other` otherwise.
		fn __add__(&self, other: BoolLinArg) -> IntVarArithmetic {
			match other {
				BoolLinArg::Int(k) => IntVarArithmetic::IntVar(Self(self.0.clone() + k)),
				other => IntVarArithmetic::LinExp(self.as_bool_lin_exp().__add__(other)),
			}
		}

		fn __eq__(&self, other: i64) -> BoolLinCon {
			self.as_bool_lin_exp().__eq__(other)
		}

		fn __ge__(&self, other: i64) -> BoolLinCon {
			self.as_bool_lin_exp().__ge__(other)
		}

		fn __gt__(&self, other: i64) -> BoolLinCon {
			self.as_bool_lin_exp().__gt__(other)
		}

		fn __le__(&self, other: i64) -> BoolLinCon {
			self.as_bool_lin_exp().__le__(other)
		}

		fn __lt__(&self, other: i64) -> BoolLinCon {
			self.as_bool_lin_exp().__lt__(other)
		}

		/// The view `c·x`, or the constant zero where `c` is zero.
		fn __mul__(&self, other: i64) -> Self {
			Self(self.0.clone() * other)
		}

		/// The view `-x`.
		fn __neg__(&self) -> Self {
			Self(-self.0.clone())
		}

		fn __radd__(&self, other: BoolLinArg) -> IntVarArithmetic {
			self.__add__(other)
		}

		fn __rmul__(&self, other: i64) -> Self {
			self.__mul__(other)
		}

		/// The view `k - x` where `other` is an integer `k`, and the
		/// expression `other - x` otherwise.
		fn __rsub__(&self, other: BoolLinArg) -> IntVarArithmetic {
			match other {
				BoolLinArg::Int(k) => IntVarArithmetic::IntVar(Self(-self.0.clone() + k)),
				other => IntVarArithmetic::LinExp(
					other
						.as_bool_lin_exp()
						.__sub__(BoolLinArg::IntVar(self.clone())),
				),
			}
		}

		fn __str__(&self) -> String {
			format!("{}", self.0)
		}

		/// The view `x - k` where `other` is an integer `k`, and the expression
		/// `x - other` otherwise.
		fn __sub__(&self, other: BoolLinArg) -> IntVarArithmetic {
			match other {
				BoolLinArg::Int(k) => IntVarArithmetic::IntVar(Self(self.0.clone() - k)),
				other => IntVarArithmetic::LinExp(self.as_bool_lin_exp().__sub__(other)),
			}
		}

		/// Returns the literal for the variable reaching at least `value`.
		///
		/// Args:
		///     db: Database in which a required encoding is created.
		///     value: Lower bound to test.
		///     create: Whether to create a missing order encoding.
		///
		/// Returns:
		///     The literal, a settled Boolean, or `None` when creation was
		/// disabled.
		///
		/// Raises:
		///     Unsatisfiable: Creating or channelling the view causes a
		/// contradiction.
		#[pyo3(signature = (db, value, create = true))]
		fn at_least(
			&self,
			db: &Bound<'_, PyAny>,
			value: i64,
			create: bool,
		) -> Result<Option<BoolVal>> {
			if !create {
				// What the domain or an existing view settles, Rust answers
				// without creating anything.
				return Ok(self.0.encoded().at_least(value).map(BoolVal));
			}
			Ok(Some(BoolVal(self.0.at_least(&mut PyDbWrapper(db), value)?)))
		}

		/// Returns the literal for the variable reaching at most `value`.
		///
		/// Args:
		///     db: Database in which a required encoding is created.
		///     value: Upper bound to test.
		///     create: Whether to create a missing order encoding.
		///
		/// Returns:
		///     The literal, a settled Boolean, or `None` when creation was
		/// disabled.
		///
		/// Raises:
		///     Unsatisfiable: Creating or channelling the view causes a
		/// contradiction.
		#[pyo3(signature = (db, value, create = true))]
		fn at_most(
			&self,
			db: &Bound<'_, PyAny>,
			value: i64,
			create: bool,
		) -> Result<Option<BoolVal>> {
			if !create {
				// What the domain or an existing view settles, Rust answers
				// without creating anything.
				return Ok(self.0.encoded().at_most(value).map(BoolVal));
			}
			Ok(Some(BoolVal(self.0.at_most(&mut PyDbWrapper(db), value)?)))
		}

		/// Returns the number of values the variable can take.
		fn card(&self) -> usize {
			self.0.card()
		}

		/// Consistency clauses restricting the variable to its domain.
		///
		/// Use after `int_var_from_*` when the supplied literals do not already
		/// enforce the domain.
		///
		/// Args:
		///     db: Database receiving the consistency clauses.
		///
		/// Raises:
		///     Unsatisfiable: The consistency clauses cause a contradiction.
		fn constrain(&self, db: &Bound<'_, PyAny>) -> Result {
			self.0.constrain(&mut PyDbWrapper(db))?;
			Ok(())
		}

		/// Returns the literal for the variable taking `value`.
		///
		/// Args:
		///     db: Database in which a required encoding is created.
		///     value: Value to test.
		///     create: Whether to create a missing direct encoding.
		///
		/// Returns:
		///     The literal, a settled Boolean, or `None` when creation was
		/// disabled.
		///
		/// Raises:
		///     Unsatisfiable: Creating or channelling the view causes a
		/// contradiction.
		#[pyo3(signature = (db, value, create = true))]
		fn equals(
			&self,
			db: &Bound<'_, PyAny>,
			value: i64,
			create: bool,
		) -> Result<Option<BoolVal>> {
			if !create {
				// What the domain or an existing view settles, Rust answers
				// without creating anything.
				return Ok(self.0.encoded().equals(value).map(BoolVal));
			}
			Ok(Some(BoolVal(self.0.equals(&mut PyDbWrapper(db), value)?)))
		}

		/// Returns the greatest value the variable can take.
		fn max(&self) -> i64 {
			self.0.max()
		}

		/// Returns the least value the variable can take.
		fn min(&self) -> i64 {
			self.0.min()
		}

		#[new]
		/// Creates an integer variable over inclusive `(start, end)` intervals.
		///
		/// Args:
		///     domain: Non-empty inclusive intervals containing the allowed
		/// values.
		///
		/// Returns:
		///     An integer variable whose Boolean views are created on demand.
		///
		/// Raises:
		///     ValueError: `domain` is empty.
		fn new(domain: Vec<(i64, i64)>) -> PyResult<Self> {
			if domain.is_empty() {
				return Err(PyValueError::new_err(
					"an integer variable needs at least one value",
				));
			}
			Ok(Self(BaseIntVar::new(int_var_domain(domain))))
		}

		/// The integer value represented in a solution.
		///
		/// Without a Boolean view, the domain minimum is returned. Otherwise
		/// the supplied model must belong to this variable's database;
		/// unassigned literal values (`None`) are read as false.
		///
		/// Args:
		///     solution: Object whose `value(Lit)` method supplies model
		/// values.
		///
		/// Returns:
		///     The integer represented by the supplied literal values.
		fn value(&self, solution: &Bound<'_, PyAny>) -> i64 {
			let read = |lit: BaseLit| -> bool {
				solution
					.call_method1("value", (Lit(lit),))
					.expect("unexpected error in value implementation")
					.extract::<Option<bool>>()
					.expect("value did not return an optional bool")
					.unwrap_or(false)
			};
			self.0.value(&read)
		}
	}

	impl IntVar {
		fn as_bool_lin_exp(&self) -> LinExp {
			LinExp::leaf(self.0.clone().into())
		}
	}

	impl LinEncoderWrapper<'_> {
		/// Build the chosen encoder to see that it takes the options, if one
		/// was chosen.
		fn check_options(&self) -> PyResult<()> {
			let Some(method) = self.method else {
				return Ok(());
			};
			match method {
				Encoder::DECISION_DIAGRAM => self.decision_diagram().map(drop),
				Encoder::MIXED_RADIX => self.mixed_radix().map(drop),
				Encoder::PRODUCT => self.product().map(drop),
				Encoder::SEQUENTIAL_COUNTER => self.sequential_counter().map(drop),
				Encoder::SORTING_NETWORK => self.sorting_network().map(drop),
				Encoder::TOTALIZER => self.totalizer().map(drop),
				Encoder::WATCHDOG => self.watchdog().map(drop),
				Encoder::ADDER
				| Encoder::BITWISE
				| Encoder::LADDER
				| Encoder::PAIRWISE
				| Encoder::TSEITIN => method.take_no_options(&self.options),
			}
		}

		/// The decision diagram encoder with the options the user chose.
		fn decision_diagram(&self) -> PyResult<DecisionDiagramEncoder> {
			let mut enc = DecisionDiagramEncoder::default();
			Encoder::DECISION_DIAGRAM.read_options(&self.options, |key, value| {
				match key {
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"cutoff" => {
						let _ = enc.with_cutoff(value.extract()?);
					}
					"propagation" => {
						let _ = enc.with_propagation(value.extract()?);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// Encode `con` with `enc`, or keep the error that stopped `enc` from
		/// being built for the caller to raise.
		fn encode_with<Db, C, E>(
			&self,
			db: &mut Db,
			con: &C,
			enc: PyResult<E>,
		) -> Result<(), pindakaas::Unsatisfiable>
		where
			Db: ClauseDatabase + ?Sized,
			E: EncoderTrait<Db, C>,
		{
			match enc {
				Ok(enc) => enc.encode(db, con),
				Err(err) => {
					let _ = self.error.replace(Some(err));
					Ok(())
				}
			}
		}

		/// The mixed-radix encoder with the options the user chose.
		fn mixed_radix(&self) -> PyResult<MixedRadixEncoder> {
			let mut enc = MixedRadixEncoder::default();
			Encoder::MIXED_RADIX.read_options(&self.options, |key, value| {
				match key {
					"base" => {
						let base: Option<Vec<i64>> = value.extract()?;
						// Rust trusts the base it is given.
						if base
							.as_ref()
							.is_some_and(|b| b.is_empty() || b.iter().any(|&r| r < 2))
						{
							return Err(PyValueError::new_err(
								"a base needs at least one radix, each at least two",
							));
						}
						let _ = enc.with_base(base);
					}
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"cutoff" => {
						let _ = enc.with_cutoff(value.extract()?);
					}
					"propagation" => {
						let _ = enc.with_propagation(value.extract()?);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// An encoder that takes no options, once the user has given it none.
		fn plain<E: Default>(&self, method: Encoder) -> PyResult<E> {
			method.take_no_options(&self.options)?;
			Ok(E::default())
		}

		/// The product encoder with the options the user chose.
		fn product(&self) -> PyResult<ProductEncoder> {
			let mut enc = ProductEncoder::default();
			Encoder::PRODUCT.read_options(&self.options, |key, value| {
				match key {
					"pairwise_cutoff" => {
						let cutoff: i64 = value.extract()?;
						// Rust panics below two.
						if cutoff < 2 {
							return Err(PyValueError::new_err(
								"the pairwise cutoff is at least two",
							));
						}
						let _ = enc.with_pairwise_cutoff(cutoff as usize);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// The sequential counter with the options the user chose.
		fn sequential_counter(&self) -> PyResult<SequentialCounterEncoder> {
			let mut enc = SequentialCounterEncoder::default();
			Encoder::SEQUENTIAL_COUNTER.read_options(&self.options, |key, value| {
				match key {
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"cutoff" => {
						let _ = enc.with_cutoff(value.extract()?);
					}
					"propagation" => {
						let _ = enc.with_propagation(value.extract()?);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// Record that the chosen encoder does not take this constraint form,
		/// for the caller to raise once the encoding is done.
		fn set_err(&self, con_ty: &'static str) {
			let method = self
				.method
				.expect("a default encoder takes the form it is the default for");
			let _ = self.error.replace(Some(method.unable_to_encode(con_ty)));
		}

		/// The sorting network encoder with the options the user chose.
		fn sorting_network(&self) -> PyResult<SortingNetworkEncoder> {
			let mut enc = SortingNetworkEncoder::default();
			Encoder::SORTING_NETWORK.read_options(&self.options, |key, value| {
				match key {
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"strategy" => match value.extract::<String>()?.as_str() {
						"direct" => {
							let _ = enc.with_strategy(SortingNetworkStrategy::Direct);
						}
						"recursive" => {
							let _ = enc.with_strategy(SortingNetworkStrategy::Recursive);
						}
						// The default strategy is the mixed one, with its own
						// weight.
						"mixed" => {}
						other => {
							return Err(PyValueError::new_err(format!(
								"unknown strategy `{other}', expected `direct', `recursive', \
								 or `mixed'"
							)))
						}
					},
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// The totalizer with the options the user chose.
		fn totalizer(&self) -> PyResult<TotalizerEncoder> {
			let mut enc = TotalizerEncoder::default();
			Encoder::TOTALIZER.read_options(&self.options, |key, value| {
				match key {
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"cutoff" => {
						let _ = enc.with_cutoff(value.extract()?);
					}
					"propagation" => {
						let _ = enc.with_propagation(value.extract()?);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}

		/// The watchdog with the options the user chose.
		fn watchdog(&self) -> PyResult<WatchdogEncoder> {
			let mut enc = WatchdogEncoder::default();
			Encoder::WATCHDOG.read_options(&self.options, |key, value| {
				match key {
					"consistency" => {
						let _ = enc.with_consistency(value.extract()?);
					}
					"cutoff" => {
						let _ = enc.with_cutoff(value.extract()?);
					}
					"local" => {
						let _ = enc.with_local(value.extract()?);
					}
					"propagation" => {
						let _ = enc.with_propagation(value.extract()?);
					}
					"sorting_networks" => {
						let _ = enc.with_sorting_networks(value.extract()?);
					}
					_ => return Ok(false),
				}
				Ok(true)
			})?;
			Ok(enc)
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, BaseImplied<Cardinality, BaseLit>>
		for LinEncoderWrapper<'_>
	{
		fn encode(
			&self,
			db: &mut Db,
			con: &BaseImplied<Cardinality, BaseLit>,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Cardinality");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, BaseImplied<CardinalityOne, BaseLit>>
		for LinEncoderWrapper<'_>
	{
		fn encode(
			&self,
			db: &mut Db,
			con: &BaseImplied<CardinalityOne, BaseLit>,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::PRODUCT) {
				Encoder::BITWISE => {
					self.encode_with(db, con, self.plain::<BitwiseEncoder>(Encoder::BITWISE))
				}
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::LADDER => {
					self.encode_with(db, con, self.plain::<LadderEncoder>(Encoder::LADDER))
				}
				Encoder::PAIRWISE => {
					self.encode_with(db, con, self.plain::<PairwiseEncoder>(Encoder::PAIRWISE))
				}
				Encoder::PRODUCT => self.encode_with(db, con, self.product()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("CardinalityOne");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, BaseImplied<Count, BaseLit>>
		for LinEncoderWrapper<'_>
	{
		fn encode(
			&self,
			db: &mut Db,
			con: &BaseImplied<Count, BaseLit>,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				// A sorting network states a count directly; the linear
				// encoders read it as the linear constraint it is.
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Count");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, BaseImplied<NormalizedBoolLinear, BaseLit>>
		for LinEncoderWrapper<'_>
	{
		fn encode(
			&self,
			db: &mut Db,
			con: &BaseImplied<NormalizedBoolLinear, BaseLit>,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("BoolLinear");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, BaseImplied<NormalizedIntLinear, BaseLit>>
		for LinEncoderWrapper<'_>
	{
		fn encode(
			&self,
			db: &mut Db,
			con: &BaseImplied<NormalizedIntLinear, BaseLit>,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::MIXED_RADIX) {
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Linear");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, Cardinality> for LinEncoderWrapper<'_> {
		fn encode(&self, db: &mut Db, con: &Cardinality) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Cardinality");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, CardinalityOne> for LinEncoderWrapper<'_> {
		fn encode(
			&self,
			db: &mut Db,
			con: &CardinalityOne,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::PRODUCT) {
				Encoder::BITWISE => {
					self.encode_with(db, con, self.plain::<BitwiseEncoder>(Encoder::BITWISE))
				}
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::LADDER => {
					self.encode_with(db, con, self.plain::<LadderEncoder>(Encoder::LADDER))
				}
				Encoder::PAIRWISE => {
					self.encode_with(db, con, self.plain::<PairwiseEncoder>(Encoder::PAIRWISE))
				}
				Encoder::PRODUCT => self.encode_with(db, con, self.product()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("CardinalityOne");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, Count> for LinEncoderWrapper<'_> {
		fn encode(&self, db: &mut Db, con: &Count) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				// A sorting network states a count directly; the linear
				// encoders read it as the linear constraint it is.
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Count");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, NormalizedBoolLinear> for LinEncoderWrapper<'_> {
		fn encode(
			&self,
			db: &mut Db,
			con: &NormalizedBoolLinear,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::TOTALIZER) {
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("BoolLinear");
					Ok(())
				}
			}
		}
	}

	impl<Db: ClauseDatabase + ?Sized> EncoderTrait<Db, NormalizedIntLinear> for LinEncoderWrapper<'_> {
		fn encode(
			&self,
			db: &mut Db,
			con: &NormalizedIntLinear,
		) -> Result<(), pindakaas::Unsatisfiable> {
			match self.method.unwrap_or(Encoder::MIXED_RADIX) {
				Encoder::ADDER => {
					self.encode_with(db, con, self.plain::<AdderEncoder>(Encoder::ADDER))
				}
				Encoder::WATCHDOG => self.encode_with(db, con, self.watchdog()),
				Encoder::SEQUENTIAL_COUNTER => self.encode_with(db, con, self.sequential_counter()),
				Encoder::DECISION_DIAGRAM => self.encode_with(db, con, self.decision_diagram()),
				Encoder::MIXED_RADIX => self.encode_with(db, con, self.mixed_radix()),
				Encoder::SORTING_NETWORK => self.encode_with(db, con, self.sorting_network()),
				Encoder::TOTALIZER => self.encode_with(db, con, self.totalizer()),
				_ => {
					self.set_err("Linear");
					Ok(())
				}
			}
		}
	}

	impl LinExp {
		/// An expression that is a leaf of the tree.
		fn leaf(exp: BaseBoolLinExp) -> Self {
			Self(LinNode::new(LinNodeKind::Leaf(exp)))
		}

		/// The Rust expression the tree stands for, with the terms in the
		/// order they were added.
		///
		/// Iterative, since `sum` builds a tree as deep as it has terms.
		fn flatten(&self) -> BaseBoolLinExp {
			let mut acc = BaseBoolLinExp::default();
			let mut stack: Vec<(&LinNode, i64)> = vec![(&self.0, 1)];
			while let Some((node, mult)) = stack.pop() {
				match &node.0 {
					LinNodeKind::Leaf(exp) => {
						let mut exp = exp.clone();
						if mult != 1 {
							exp *= mult;
						}
						acc += exp;
					}
					LinNodeKind::Add(left, right) => {
						stack.push((right, mult));
						stack.push((left, mult));
					}
					LinNodeKind::Scale(inner, k) => stack.push((inner, mult * k)),
				}
			}
			acc
		}
	}

	impl Drop for LinNode {
		/// Drop the subtrees iteratively, since the recursive default
		/// overflows the stack on the deep trees that `sum` builds.
		fn drop(&mut self) {
			fn take_children(node: &mut LinNode, stack: &mut Vec<Rc<LinNode>>) {
				match std::mem::replace(&mut node.0, LinNodeKind::Leaf(BaseBoolLinExp::default())) {
					LinNodeKind::Leaf(_) => {}
					LinNodeKind::Add(left, right) => {
						stack.push(left);
						stack.push(right);
					}
					LinNodeKind::Scale(inner, _) => stack.push(inner),
				}
			}
			let mut stack = Vec::new();
			take_children(self, &mut stack);
			while let Some(rc) = stack.pop() {
				// A subtree still shared with another expression stays.
				if let Ok(mut node) = Rc::try_unwrap(rc) {
					take_children(&mut node, &mut stack);
				}
			}
		}
	}

	#[pymethods]
	impl LinExp {
		fn __add__(&self, other: BoolLinArg) -> Self {
			let mut res = self.clone();
			res.__iadd__(other);
			res
		}

		fn __eq__(&self, other: i64) -> BoolLinCon {
			BoolLinCon(BaseBoolLinCon::new(
				self.flatten(),
				Comparator::Equal,
				other,
			))
		}

		fn __ge__(&self, other: i64) -> BoolLinCon {
			BoolLinCon(BaseBoolLinCon::new(
				self.flatten(),
				Comparator::GreaterEq,
				other,
			))
		}

		fn __gt__(&self, other: i64) -> BoolLinCon {
			self.__ge__(other + 1)
		}

		fn __iadd__(&mut self, other: BoolLinArg) {
			self.0 = LinNode::new(LinNodeKind::Add(
				Rc::clone(&self.0),
				other.as_bool_lin_exp().0,
			));
		}

		fn __imul__(&mut self, other: i64) {
			self.0 = LinNode::new(LinNodeKind::Scale(Rc::clone(&self.0), other));
		}

		fn __isub__(&mut self, other: BoolLinArg) {
			let neg = LinNode::new(LinNodeKind::Scale(other.as_bool_lin_exp().0, -1));
			self.0 = LinNode::new(LinNodeKind::Add(Rc::clone(&self.0), neg));
		}

		fn __le__(&self, other: i64) -> BoolLinCon {
			BoolLinCon(BaseBoolLinCon::new(
				self.flatten(),
				Comparator::LessEq,
				other,
			))
		}

		fn __lt__(&self, other: i64) -> BoolLinCon {
			self.__le__(other - 1)
		}

		fn __mul__(&self, other: i64) -> Self {
			let mut res = self.clone();
			res.__imul__(other);
			res
		}

		fn __neg__(&self) -> Self {
			Self(LinNode::new(LinNodeKind::Scale(Rc::clone(&self.0), -1)))
		}

		fn __radd__(&self, other: BoolLinArg) -> Self {
			self.__add__(other)
		}

		fn __rmul__(&self, other: i64) -> Self {
			self.__mul__(other)
		}

		fn __str__(&self) -> String {
			self.flatten().to_string()
		}

		fn __sub__(&self, other: BoolLinArg) -> Self {
			let mut res = self.clone();
			res.__isub__(other);
			res
		}
	}

	impl Lit {
		fn as_bool_lin_exp(&self) -> LinExp {
			LinExp::leaf(self.0.into())
		}

		fn as_formula(&self) -> BaseFormula<BaseBoolVal> {
			BaseFormula::Atom(self.0.into())
		}
	}

	#[pymethods]
	impl Lit {
		fn __add__(&self, other: BoolLinArg) -> LinExp {
			self.as_bool_lin_exp().__add__(other)
		}

		fn __and__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__and__(other)
		}

		fn __eq__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__eq__(other)
		}

		fn __ge__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__ge__(other)
		}

		fn __gt__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__gt__(other)
		}

		fn __int__(&self) -> i32 {
			self.0.into()
		}

		fn __invert__(&self) -> Self {
			Self(!self.0)
		}

		fn __le__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__le__(other)
		}

		fn __lt__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__lt__(other)
		}

		fn __mul__(&self, other: i64) -> LinExp {
			self.as_bool_lin_exp().__mul__(other)
		}

		fn __ne__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__ne__(other)
		}

		fn __or__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__or__(other)
		}

		fn __radd__(&self, other: BoolLinArg) -> LinExp {
			self.__add__(other)
		}

		fn __rand__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__and__(other)
		}

		fn __rmul__(&self, other: i64) -> LinExp {
			self.__mul__(other)
		}

		fn __ror__(&self, other: FormulaArg) -> Formula {
			self.__or__(other)
		}

		fn __rxor__(&self, other: FormulaArg) -> Formula {
			self.__xor__(other)
		}

		fn __str__(&self) -> String {
			self.0.to_string()
		}

		fn __sub__(&self, other: BoolLinArg) -> LinExp {
			self.as_bool_lin_exp().__sub__(other)
		}

		fn __xor__(&self, other: FormulaArg) -> Formula {
			Formula(self.as_formula()).__xor__(other)
		}

		#[staticmethod]
		fn from_raw(value: NonZeroI32) -> Self {
			Self(BaseLit::from_raw(value))
		}

		/// Reports whether this literal is the negative polarity of its
		/// variable.
		fn is_negated(&self) -> bool {
			self.0.is_negated()
		}

		/// Returns the same variable as a positive literal.
		fn var(&self) -> Self {
			Self(self.0.var().into())
		}
	}

	impl Display for Lit {
		fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
			self.0.fmt(f)
		}
	}

	impl ClauseDatabase for PyDbWrapper<'_> {
		fn add_clause_from_slice(
			&mut self,
			clause: &[BaseLit],
		) -> Result<(), pindakaas::Unsatisfiable> {
			let clause_vec = clause.iter().map(|&l| Lit(l)).collect_vec();
			let res = self.0.call_method1("add_clause", (clause_vec,));
			match res {
				Err(e) if e.is_instance_of::<Unsatisfiable>(self.0.py()) => {
					Err(pindakaas::Unsatisfiable)
				}
				Err(e) => {
					panic!("unexpected error in add_clause implementation: {}", e)
				}
				// Encoders rely on an empty clause reporting `Unsatisfiable`,
				// even when the Python database fails to raise it.
				Ok(_) if clause.is_empty() => Err(pindakaas::Unsatisfiable),
				Ok(_) => Ok(()),
			}
		}

		fn new_var_range(&mut self, len: usize) -> BaseVarRange {
			let range = self
				.0
				.call_method1("new_var_range", (len,))
				.expect("unexpected error in new_var_range implementation");
			// Read the ends rather than the type, so that an implementation of
			// the database written in Python is taken on the same terms.
			let ends: Vec<Lit> = ["start", "end"]
				.iter()
				.map(|m| {
					let v = range
						.call_method0(m)
						.expect("new_var_range did not return a range of variables");
					v.extract()
						.expect("a range of variables is bounded by two literals")
				})
				.collect();
			BaseVarRange::new(ends[0].0.var(), ends[1].0.var())
		}
	}

	#[pymethods]
	impl VarRange {
		fn __iter__(slf: PyRef<'_, Self>) -> PyRef<'_, Self> {
			slf
		}

		fn __len__(&self) -> usize {
			self.0.len()
		}

		fn __next__(mut slf: PyRefMut<'_, Self>) -> Option<Lit> {
			slf.0.next().map(|lit| Lit(lit.into()))
		}

		/// Returns the inclusive final variable.
		fn end(&self) -> Lit {
			Lit(self.0.end().into())
		}

		#[new]
		/// Creates an inclusive range between two positive literals.
		///
		/// Args:
		///     start: First variable as a positive literal.
		///     end: Final variable as a positive literal.
		///
		/// Raises:
		///     ValueError: Either endpoint is negated.
		fn new(start: Lit, end: Lit) -> PyResult<Self> {
			if start.is_negated() || end.is_negated() {
				return Err(PyValueError::new_err(
					"`start' and `end' must be positive literals (directly representing variables)",
				));
			}
			Ok(Self(BaseVarRange::new(start.0.var(), end.0.var())))
		}

		/// Returns the inclusive first variable.
		fn start(&self) -> Lit {
			Lit(self.0.start().into())
		}
	}

	#[pymethods]
	impl WCNFInner {
		fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
			let clause: Vec<ClauseArg> = clause
				.into_iter()
				.map(|any| any.and_then(|lit| lit.extract::<ClauseArg>()))
				.try_collect()?;
			self.0
				.add_clause(clause.into_iter().map(BaseBoolVal::from))?;
			Ok(())
		}

		fn add_encoding(
			&mut self,
			con: ConstraintArg,
			enc: Option<Encoder>,
			options: Bound<'_, PyDict>,
		) -> Result {
			encode_constraint(&mut self.0, con, enc, &options)
		}

		fn add_weighted_clause(&mut self, clause: Bound<'_, PyIterator>, weight: i64) -> Result {
			let clause: Vec<Lit> = clause
				.into_iter()
				.map(|any| any.and_then(|lit| lit.extract::<Lit>().map_err(PyErr::from)))
				.try_collect()?;
			self.0
				.add_weighted_clause(clause.into_iter().map(|lit| lit.0), weight)?;
			Ok(())
		}

		fn clauses(&self) -> Vec<Vec<Lit>> {
			self.0
				.iter()
				.filter(|(_, w)| w.is_none())
				.map(|(c, _)| c.iter().map(|&lit| Lit(lit)).collect_vec())
				.collect()
		}

		/// The hard clauses as lists of DIMACS integers, without creating a
		/// `Lit` object for each literal.
		#[pyo3(name = "_clauses_as_int")]
		fn clauses_as_int(&self) -> Vec<Vec<i32>> {
			self.0
				.iter()
				.filter(|(_, w)| w.is_none())
				.map(|(c, _)| c.iter().map(|&lit| lit.into()).collect())
				.collect()
		}

		#[new]
		fn new() -> Self {
			Self(Default::default())
		}

		fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
			let range = self.0.new_var_range(num_vars);
			Ok(VarRange(range))
		}

		fn to_dimacs(&self) -> String {
			self.0.to_string()
		}

		fn variables(&self) -> VarRange {
			VarRange(self.0.variables())
		}

		fn weighted_clauses(&self) -> Vec<(Option<i64>, Vec<Lit>)> {
			self.0
				.iter()
				.map(|(c, &w)| (w, (c.iter().map(|&lit| Lit(lit)).collect())))
				.collect()
		}
	}

	#[pymodule]
	mod solver {
		macro_rules! py_solver_result {
			($name:ident, $owner:ident, $solver:ty) => {
				#[pymethods]
				impl $name {
					fn __enter__(slf: Py<Self>) -> Py<Self> {
						slf
					}

					fn __exit__(
						&mut self,
						py: Python<'_>,
						_exc_type: Option<&Bound<'_, PyAny>>,
						_exc: Option<&Bound<'_, PyAny>>,
						_traceback: Option<&Bound<'_, PyAny>>,
					) -> PyResult<bool> {
						self.0.exit(py, |owner| &mut owner.0)
					}

					fn failed(&self, lit: Lit) -> PyResult<Option<bool>> {
						self.0.failed(lit)
					}

					#[getter]
					fn status(&self) -> PyResult<Status> {
						self.0.status()
					}

					fn value(&self, lit: Lit) -> PyResult<Option<bool>> {
						self.0.value(lit)
					}
				}
			};
		}

		use std::{
			mem::transmute,
			time::{Duration, SystemTime},
		};

		use itertools::Itertools;
		use pindakaas::{
			solver::{
				cadical::Cadical, kissat::Kissat, minisat::Minisat, Assumptions, FailedAssumptions,
				SolveResult, Solver, TermSignal, TerminateCallback,
			},
			BoolVal as BaseBoolVal, ClauseDatabase, ClauseDatabaseTools, Lit as BaseLit, Valuation,
		};
		use pyo3::{
			exceptions::{PyNotImplementedError, PyRuntimeError},
			prelude::*,
			pyclass::boolean_struct::False,
			types::{PyAny, PyDict, PyIterator},
			PyClass,
		};

		use crate::{
			pindakaas::{encode_constraint, ClauseArg, ConstraintArg, Encoder, Lit, VarRange},
			Result,
		};

		const CHECKED_OUT_ERROR: &str = "solver is currently checked out by an active result";
		const INACTIVE_RESULT_ERROR: &str = "solver result is no longer active";
		const RESTORED_ERROR: &str = "solver was already restored to its owner";

		#[pyclass(unsendable)]
		#[derive(Debug)]
		struct CaDiCaLInner(SolverImpl<Cadical>);

		#[pyclass(unsendable)]
		struct CaDiCaLResult(SolverResultImpl<CaDiCaLInner, Cadical>);

		#[pyclass(unsendable)]
		#[derive(Debug)]
		struct KissatInner(SolverImpl<Kissat>);

		#[pyclass(unsendable)]
		struct KissatResult(SolverResultImpl<KissatInner, Kissat>);

		#[pyclass(unsendable)]
		#[derive(Debug)]
		struct MiniSatInner(SolverImpl<Minisat>);

		#[pyclass(unsendable)]
		struct MiniSatResult(SolverResultImpl<MiniSatInner, Minisat>);

		#[derive(Debug)]
		struct SolverImpl<S> {
			solver: Option<S>,
		}

		/// A solve call holding exclusive ownership of its solver.
		///
		/// The boxed result borrows the solver despite its erased `'static`
		/// lifetime. Keep the solver alive and unmutated until the result is
		/// cleared; `exit` must drop the result before returning the solver
		/// to its owner.
		struct SolverResultImpl<Owner, S> {
			owner: Py<Owner>,
			/// The laundered borrow of `solver`; see the type-level invariant.
			///
			/// Must be dropped before `solver` is released back to `owner`.
			result: Option<SolverResultState>,
			solver: Option<S>,
			supports_assumptions: bool,
		}

		/// The outcome of a solve call.
		///
		/// The boxed values borrow from the solver that produced them, despite
		/// the `'static` bound; see the invariant on [`SolverResultImpl`].
		enum SolverResultState {
			/// A satisfying valuation for the current solve call.
			Satisfied(Box<dyn Valuation + 'static>),
			/// Failed assumptions for the current solve call.
			Unsatisfiable(Box<dyn Fn(BaseLit) -> Option<bool> + 'static>),
			/// The solver terminated without a definitive result.
			Unknown,
		}

		#[pyclass(eq, eq_int, frozen)]
		#[derive(Clone, Copy, Debug, PartialEq)]
		/// The resulting status of solving a problem.
		enum Status {
			/// A solution was found.
			SATISFIED,
			/// No solution exists for the given problem.
			UNSATISFIABLE,
			/// The solving process was interrupted before a result was found.
			UNKNOWN,
		}

		#[pymethods]
		impl CaDiCaLInner {
			fn _set_option(&mut self, name: &str, value: i32) -> PyResult<()> {
				self.0.solver_mut()?.set_option(name, value);
				Ok(())
			}

			fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
				self.0.add_clause(clause)
			}

			fn add_encoding(
				&mut self,
				con: ConstraintArg,
				enc: Option<Encoder>,
				options: Bound<'_, PyDict>,
			) -> Result {
				self.0.add_encoding(con, enc, options)
			}

			#[new]
			fn new() -> Self {
				Self(SolverImpl::default())
			}

			fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
				self.0.new_var_range(num_vars)
			}

			fn set_time_limit(&mut self, limit: Option<Duration>) -> Result {
				self.0.set_time_limit(limit)
			}

			fn solve_assuming(
				slf: Py<Self>,
				py: Python<'_>,
				assumptions: Vec<Lit>,
			) -> Result<Py<CaDiCaLResult>> {
				let mut inner = slf.bind(py).borrow_mut();
				let solver = inner.0.take()?;
				Ok(Py::new(
					py,
					CaDiCaLResult(SolverResultImpl::from_assumptions_solver(
						slf.clone_ref(py),
						solver,
						&assumptions,
					)),
				)?)
			}
		}

		#[pymethods]
		impl KissatInner {
			fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
				self.0.add_clause(clause)
			}

			fn add_encoding(
				&mut self,
				con: ConstraintArg,
				enc: Option<Encoder>,
				options: Bound<'_, PyDict>,
			) -> Result {
				self.0.add_encoding(con, enc, options)
			}

			#[new]
			fn new() -> Self {
				Self(SolverImpl::default())
			}

			fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
				self.0.new_var_range(num_vars)
			}

			fn set_time_limit(&mut self, limit: Option<Duration>) -> Result {
				self.0.set_time_limit(limit)
			}

			fn solve_assuming(
				slf: Py<Self>,
				py: Python<'_>,
				assumptions: Vec<Lit>,
			) -> Result<Py<KissatResult>> {
				if !assumptions.is_empty() {
					return Err(PyNotImplementedError::new_err(
						"solver does not support assumptions",
					)
					.into());
				}
				let mut inner = slf.bind(py).borrow_mut();
				let solver = inner.0.take()?;
				Ok(Py::new(
					py,
					KissatResult(SolverResultImpl::from_solver(slf.clone_ref(py), solver)),
				)?)
			}
		}

		#[pymethods]
		impl MiniSatInner {
			fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
				self.0.add_clause(clause)
			}

			fn add_encoding(
				&mut self,
				con: ConstraintArg,
				enc: Option<Encoder>,
				options: Bound<'_, PyDict>,
			) -> Result {
				self.0.add_encoding(con, enc, options)
			}

			#[new]
			fn new() -> Self {
				Self(SolverImpl::default())
			}

			fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
				self.0.new_var_range(num_vars)
			}

			fn set_time_limit(&mut self, limit: Option<Duration>) -> Result {
				self.0.set_time_limit(limit)
			}

			fn solve_assuming(
				slf: Py<Self>,
				py: Python<'_>,
				assumptions: Vec<Lit>,
			) -> Result<Py<MiniSatResult>> {
				let mut inner = slf.bind(py).borrow_mut();
				let solver = inner.0.take()?;
				Ok(Py::new(
					py,
					MiniSatResult(SolverResultImpl::from_assumptions_solver(
						slf.clone_ref(py),
						solver,
						&assumptions,
					)),
				)?)
			}
		}

		impl<S> SolverImpl<S> {
			fn solver_mut(&mut self) -> PyResult<&mut S> {
				self.solver
					.as_mut()
					.ok_or_else(|| PyRuntimeError::new_err(CHECKED_OUT_ERROR))
			}

			fn take(&mut self) -> PyResult<S> {
				self.solver
					.take()
					.ok_or_else(|| PyRuntimeError::new_err(CHECKED_OUT_ERROR))
			}
		}

		impl<S: ClauseDatabase> SolverImpl<S> {
			fn add_clause(&mut self, clause: Bound<'_, PyIterator>) -> Result {
				let clause: Vec<ClauseArg> = clause
					.into_iter()
					.map(|any| any.and_then(|lit| lit.extract::<ClauseArg>()))
					.try_collect()?;
				self.solver_mut()?
					.add_clause(clause.into_iter().map(BaseBoolVal::from))?;
				Ok(())
			}

			fn add_encoding(
				&mut self,
				con: ConstraintArg,
				enc: Option<Encoder>,
				options: Bound<'_, PyDict>,
			) -> Result {
				encode_constraint(self.solver_mut()?, con, enc, &options)
			}

			fn new_var_range(&mut self, num_vars: usize) -> PyResult<VarRange> {
				Ok(VarRange(self.solver_mut()?.new_var_range(num_vars)))
			}
		}

		impl<S: TerminateCallback> SolverImpl<S> {
			fn set_time_limit(&mut self, limit: Option<Duration>) -> Result {
				self.solver_mut()?.set_terminate_callback(limit.map(|dur| {
					let deadline = SystemTime::now() + dur;
					move || {
						if SystemTime::now() > deadline {
							TermSignal::Terminate
						} else {
							TermSignal::Continue
						}
					}
				}));
				Ok(())
			}
		}

		impl<S: Default> Default for SolverImpl<S> {
			fn default() -> Self {
				Self {
					solver: Some(S::default()),
				}
			}
		}

		impl<Owner: PyClass<Frozen = False>, S> SolverResultImpl<Owner, S> {
			fn exit(
				&mut self,
				py: Python<'_>,
				slot: fn(&mut Owner) -> &mut SolverImpl<S>,
			) -> PyResult<bool> {
				// Drop the borrowed result before restoring access to its
				// solver.
				self.result = None;
				if let Some(solver) = self.solver.take() {
					let mut owner = self.owner.bind(py).borrow_mut();
					let inner = slot(std::ops::DerefMut::deref_mut(&mut owner));
					if inner.solver.is_some() {
						return Err(PyRuntimeError::new_err(RESTORED_ERROR));
					}
					inner.solver = Some(solver);
				}
				Ok(false)
			}
		}

		impl<Owner, S: Solver> SolverResultImpl<Owner, S> {
			fn from_solver(owner: Py<Owner>, mut solver: S) -> Self {
				let result = match solver.solve() {
					SolveResult::Satisfied(sol) => {
						let sol: Box<dyn Valuation + '_> = Box::new(sol);
						// SAFETY: The result owns the solver and drops the
						// valuation before restoring solver access.
						let sol: Box<dyn Valuation + 'static> = unsafe { transmute(sol) };
						SolverResultState::Satisfied(sol)
					}
					SolveResult::Unsatisfiable(_) => {
						SolverResultState::Unsatisfiable(Box::new(|_| None))
					}
					SolveResult::Unknown => SolverResultState::Unknown,
				};
				Self::new(owner, result, solver, false)
			}
		}

		impl<Owner, S: Assumptions> SolverResultImpl<Owner, S> {
			fn from_assumptions_solver(
				owner: Py<Owner>,
				mut solver: S,
				assumptions: &[Lit],
			) -> Self {
				let result = match solver.solve_assuming(assumptions.iter().map(|lit| lit.0)) {
					SolveResult::Satisfied(sol) => {
						let sol: Box<dyn Valuation + '_> = Box::new(sol);
						// SAFETY: The solver stays alive and unchanged until
						// the valuation is dropped.
						let sol: Box<dyn Valuation + 'static> = unsafe { transmute(sol) };
						SolverResultState::Satisfied(sol)
					}
					SolveResult::Unsatisfiable(fail) => {
						let fail: Box<dyn FailedAssumptions + '_> = Box::new(fail);
						// SAFETY: Same reasoning as above for the
						// failed-assumptions object.
						let fail: Box<dyn FailedAssumptions + 'static> = unsafe { transmute(fail) };
						let fail = move |lit: BaseLit| Some(fail.fail(lit));
						SolverResultState::Unsatisfiable(Box::new(fail))
					}
					SolveResult::Unknown => SolverResultState::Unknown,
				};
				Self::new(owner, result, solver, true)
			}
		}

		impl<Owner, S> SolverResultImpl<Owner, S> {
			fn failed(&self, lit: Lit) -> PyResult<Option<bool>> {
				let Some(result) = self.result.as_ref() else {
					return Err(PyRuntimeError::new_err(INACTIVE_RESULT_ERROR));
				};
				if !self.supports_assumptions {
					return Ok(None);
				}
				Ok(match result {
					SolverResultState::Unsatisfiable(fail) => fail(lit.0),
					_ => None,
				})
			}

			fn new(
				owner: Py<Owner>,
				result: SolverResultState,
				solver: S,
				supports_assumptions: bool,
			) -> Self {
				Self {
					owner,
					result: Some(result),
					solver: Some(solver),
					supports_assumptions,
				}
			}

			fn status(&self) -> PyResult<Status> {
				let Some(result) = self.result.as_ref() else {
					return Err(PyRuntimeError::new_err(INACTIVE_RESULT_ERROR));
				};
				Ok(match result {
					SolverResultState::Satisfied(_) => Status::SATISFIED,
					SolverResultState::Unsatisfiable(_) => Status::UNSATISFIABLE,
					SolverResultState::Unknown => Status::UNKNOWN,
				})
			}

			fn value(&self, lit: Lit) -> PyResult<Option<bool>> {
				let Some(result) = self.result.as_ref() else {
					return Err(PyRuntimeError::new_err(INACTIVE_RESULT_ERROR));
				};
				Ok(match result {
					SolverResultState::Satisfied(sol) => Some(sol.value(lit.0)),
					_ => None,
				})
			}
		}

		py_solver_result!(CaDiCaLResult, CaDiCaLInner, Cadical);

		py_solver_result!(KissatResult, KissatInner, Kissat);

		py_solver_result!(MiniSatResult, MiniSatInner, Minisat);
	}
}
