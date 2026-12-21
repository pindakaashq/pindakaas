import pindakaas


def test_bool_lin():
    f = pindakaas.CNF()
    x, y, z = f.new_vars(3)
    assert str(x + 2) == "x₁ + 2", "__add__ incorrect"
    assert str(2 + x) == "x₁ + 2", "__radd__ incorrect"
    assert str(x - 2) == "x₁ + -2", "__sub__ incorrect"
    assert str(2 * x) == "2*x₁", "__mul__ incorrect"
    assert str(x * 2) == "2*x₁", "__rmul__ incorrect"
    assert str(x + y - z + 2) == "x₁ + x₂ + -x₃ + 2"
    c = sum([x, y, z])
    assert str(c) == "x₁ + x₂ + x₃"
    c *= 2
    assert str(c) == "2*x₁ + 2*x₂ + 2*x₃"
    c = x + y + z
    d = c == 2
    assert str(d) == "x₁ + x₂ + x₃ == 2"
    d = c < 2
    assert str(d) == "x₁ + x₂ + x₃ <= 1"
    d = c >= 2
    assert str(d) == "x₁ + x₂ + x₃ >= 2"


def test_bool_lin_ops():
    f = pindakaas.CNF()
    x, y, z = f.new_vars(3)
    f = x + y
    g = x - z
    assert str(f + 2) == "x₁ + x₂ + 2", "__add__ incorrect"
    assert str(2 + f) == "x₁ + x₂ + 2", "__radd__ incorrect"
    assert str(f + g) == "x₁ + x₂ + x₁ + -x₃", "__add__ incorrect"
    assert str(f * 2) == "2*x₁ + 2*x₂", "__mul__ incorrect"
    assert str(2 * f) == "2*x₁ + 2*x₂", "__rmul__ incorrect"


def test_bool_lin_shared_subexpressions():
    f = pindakaas.CNF()
    x, y, z = f.new_vars(3)
    e = x + 2 * y
    g = e + z
    assert str(e) == "x₁ + 2*x₂", "__add__ changed its left operand"
    assert str(g) == "x₁ + 2*x₂ + x₃"
    assert str((e - z) * 3) == "3*x₁ + 6*x₂ + -3*x₃"
    assert str(-(e + g)) == "-x₁ + -2*x₂ + -x₁ + -2*x₂ + -x₃"
    # two extensions of the same expression do not see each other
    h1 = e + z
    h2 = e + 3
    h1 += y
    assert str(h1) == "x₁ + 2*x₂ + x₃ + x₂"
    assert str(h2) == "x₁ + 2*x₂ + 3"
    assert str(e) == "x₁ + 2*x₂"


def test_bool_lin_long_sum():
    # `sum` adds one term at a time, so the expression is as deep as it is
    # long: building, comparing, and dropping it must stay iterative.
    f = pindakaas.CNF()
    n = 200_000
    xs = list(f.new_vars(n))
    c = sum(xs) >= 1
    assert str(c).startswith("x₁ + x₂ + x₃ + ")
    del c, xs


def test_formula_ops():
    f = pindakaas.CNF()
    x, y, z = f.new_vars(3)
    f = x & y
    g = x | z
    assert str(f & True) == "x₁ ∧ x₂ ∧ true", "__and__ incorrect"
    assert str(True & f) == "x₁ ∧ x₂ ∧ true", "__rand__ incorrect"
    assert str(f & g) == "x₁ ∧ x₂ ∧ (x₁ ∨ x₃)", "__and__ incorrect"
    assert str(f | True) == "(x₁ ∧ x₂) ∨ true", "__or__ incorrect"
    assert str(True | f) == "(x₁ ∧ x₂) ∨ true", "__ror__ incorrect"
    assert str(f | g) == "x₁ ∨ x₃ ∨ (x₁ ∧ x₂)", "__or__ incorrect"
    assert str(f ^ True) == "(x₁ ∧ x₂) ⊻ true", "__xor__ incorrect"
    assert str(True ^ f) == "(x₁ ∧ x₂) ⊻ true", "__rxor__ incorrect"
    assert str(f ^ g) == "(x₁ ∧ x₂) ⊻ (x₁ ∨ x₃)", "__xor__ incorrect"


def test_lit_ops():
    f = pindakaas.CNF()
    x, y = f.new_vars(2)
    assert str(x & True) == "x₁ ∧ true", "__and__ incorrect"
    assert str(True & x) == "x₁ ∧ true", "__rand__ incorrect"
    assert str(x | True) == "x₁ ∨ true", "__or__ incorrect"
    assert str(True | x) == "x₁ ∨ true", "__ror__ incorrect"
    assert str(x ^ True) == "x₁ ⊻ true", "__xor__ incorrect"
    assert str(True ^ x) == "x₁ ⊻ true", "__rxor__ incorrect"
    assert str(~x | ~y) == "¬x₁ ∨ ¬x₂"
    assert str(x & y) == "x₁ ∧ x₂"
    assert str(x ^ y) == "x₁ ⊻ x₂"
    assert str(x == y) == "x₁ ≡ x₂"
