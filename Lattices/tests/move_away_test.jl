# Tests for move_away_with_data and move_away in GeometricPointDivisor.jl.
# Load the implementation first, then:
#   include("/absolute/path/to/move_away_test.jl")
#   MoveAwayTests.runtests(Main)
# To select groups: MoveAwayTests.runtests(Main; groups=(:finite, :infinity))
# The slower genus-two example is opt-in: MoveAwayTests.runtests(Main; groups=:hard)
# To include it with the regular tests, pass groups=MoveAwayTests.ALL_GROUPS.
# Including this file defines the suite; it does not run it.
#
# Contract: (E, f) has E = D + div(f), E avoids S2, and f is regular and
# nonzero on S1. We deliberately do NOT require f(P) == 1, any particular
# representative, deterministic choices, or unchanged lazy caches.
# The oracle uses native Hecke divisors and valuations, not the fractional
# ideal membership test used to choose candidates in the implementation.
# The hard group uses exact polynomial orders on its hyperelliptic model
# instead of costly ideal valuations of the returned divisor.

module MoveAwayTests

using Hecke
using Test

const GROUPS = (:bindings, :validation, :trivial, :finite, :representations,
  :infinity, :elliptic, :branches, :regressions, :wrapper)
const ALL_GROUPS = (GROUPS..., :hard)
const REJECTION = Union{ArgumentError, AssertionError}

function _curve(api, equation)
  K, t = rational_function_field(QQBar, :move_test_x; cached=false)
  _, Y = polynomial_ring(K, :move_test_Y; cached=false)
  F, y = function_field(equation(t, Y), :move_test_y; cached=false)
  C = api.punctured_marked_curve(F)
  return (; C, F, x=F(t), y)
end

function _line(api)
  curve = _curve(api, (x, y) -> y - x)
  C = curve.C
  return (; curve..., P=C(0, 0), Q=C(1, 1), R=C(2, 2),
    U=C(3, 3), O=C(1, 1, 0))
end

_points(api, points...) = api.GeometricPoint[points...]
_terms(api, terms) = Tuple{Int,api.GeometricPoint}[terms...]

function _raw(C, terms)
  return sum(n * divisor(P) for (n, P) in terms;
    init=trivial_divisor(function_field(C)))
end

function _divisor(api, C, terms; representation=:points)
  representation in (:points, :ideals, :both) ||
    throw(ArgumentError("Unknown representation: $representation"))
  if representation === :ideals
    return api.geometric_point_divisor(C, _raw(C, terms))
  end
  D = api.geometric_point_divisor(C, _terms(api, terms))
  representation === :both && divisor(D)
  return D
end

# Native valuation(::Divisor, q) computes and factors the whole support.
# Only the valuation at the already-known place is needed here.
function _valuation_at(D::Divisor, q)
  Ifin, Iinf = ideals(D)
  if order(q) === order(Ifin)
    return valuation(Ifin, q)
  end
  @assert order(q) === order(Iinf)
  return valuation(Iinf, q)
end

function _check_result(api, C, original, S1, S2, result; function_valuation=nothing)
  @test result isa Tuple
  result isa Tuple || return
  @test length(result) == 2
  length(result) == 2 || return
  E, f = result
  @test E isa api.GeometricPointDivisor
  E isa api.GeometricPointDivisor || return
  F = function_field(C)
  @test parent(E) === C
  @test f isa typeof(one(F))
  f isa typeof(one(F)) || return
  @test parent(f) === F
  parent(f) === F || return
  @test !iszero(f)
  iszero(f) && return

  moved = divisor(E)
  @test moved == original + divisor(f)
  @test degree(moved) == degree(original)
  for (i, Q) in enumerate(S2)
    @testset "Forbidden point $i" begin
      q = api.place(Q)
      if isnothing(function_valuation)
        @test iszero(_valuation_at(moved, q))
        @test valuation(f * order(q), q) == -_valuation_at(original, q)
      else
        # Together with moved == original + div(f), this also proves
        # that the moved divisor has coefficient zero at Q.
        @test function_valuation(f, Q) == -_valuation_at(original, q)
      end
    end
  end
  for (i, Q) in enumerate(S1)
    @testset "Unit at puncture $i" begin
      # A pole raises an error; zero fails. Any other value is allowed.
      if isnothing(function_valuation)
        @test !iszero(evaluate(f, Q))
      else
        @test iszero(function_valuation(f, Q))
      end
    end
  end
end

function _case(api, C, terms, S1, S2; representation=:points, function_valuation=nothing)
  # Build an independent reference before calling the implementation.
  original = _raw(C, terms)
  D = _divisor(api, C, terms; representation)
  saved_S1, saved_S2 = copy(S1), copy(S2)
  result = api.move_away_with_data(D, S1, S2)
  _check_result(api, C, original, S1, S2, result; function_valuation)
  @test divisor(D) == original
  @test length(S1) == length(saved_S1)
  @test length(S2) == length(saved_S2)
  @test all(P === Q for (P, Q) in zip(S1, saved_S1))
  @test all(P === Q for (P, Q) in zip(S2, saved_S2))
  return result
end

function _bindings(api)
  for name in (:move_away_with_data, :move_away, :GeometricPointDivisor,
    :GeometricPoint, :geometric_point_divisor, :place)
    @test isdefined(api, name)
  end
end

function _validation(api)
  (; C, P, Q, R) = _line(api)
  foreign = _line(api)
  Qagain = C(2, 2, 2)
  @test Q == Qagain
  empty_points = _points(api)
  # Fresh inputs for each entry point; all invalid inputs must be rejected
  # even if no moving would otherwise be needed.
  cases = (
    ("S1 is not a subset of S2", (), _points(api, Q), _points(api, R)),
    ("S1 meets positive support", ((1, P),), _points(api, P), _points(api, P, Q)),
    ("S1 meets negative support", ((-1, P),), _points(api, P), _points(api, P, Q)),
    ("Foreign point in S1", (), _points(api, foreign.Q), _points(api, Q)),
    ("Foreign point in S2", (), empty_points, _points(api, foreign.Q)),
    ("Repeated point in S1", (), _points(api, Q, Q), _points(api, Q)),
    ("Equal instances in S1", (), _points(api, Q, Qagain), _points(api, Q)),
    ("Repeated point in S2", (), empty_points, _points(api, Q, Q)),
    ("Equal instances in S2", (), empty_points, _points(api, Q, Qagain))
  )
  for name in (:move_away_with_data, :move_away)
    action = getfield(api, name)
    for (label, terms, S1, S2) in cases
      @testset "$name: $label" begin
        D = _divisor(api, C, terms)
        @test_throws REJECTION action(D, copy(S1), copy(S2))
      end
    end
  end
end

function _trivial(api)
  (; C, P, Q, R, O) = _line(api)
  cases = (
    ("Zero divisor and empty sets", (), _points(api), _points(api)),
    ("Nonzero divisor and empty sets", ((1, P), (-1, Q)), _points(api), _points(api)),
    ("Zero divisor and nonempty sets", (), _points(api, Q), _points(api, P, Q, O)),
    ("Already disjoint, S1 equals S2", ((1, P), (-1, Q)), _points(api, R), _points(api, R)),
    ("Already disjoint, empty S1", ((1, P),), _points(api), _points(api, Q, R))
  )
  for (label, terms, S1, S2) in cases
    @testset "$label" begin
      _case(api, C, terms, S1, S2)
    end
  end
end

function _finite(api)
  (; C, P, Q, R, U) = _line(api)
  cases = (
    ("Positive multiplicity", ((3, P),), _points(api, Q), _points(api, P, Q, R)),
    ("Negative multiplicity", ((-3, P),), _points(api, Q), _points(api, P, Q, R)),
    ("Mixed signs and an additional forbidden point", ((2, P), (-3, Q)),
      _points(api, R), _points(api, P, Q, R, U)),
    ("No punctures but extra forbidden points", ((2, P),), _points(api),
      _points(api, P, Q, R, U)),
    ("Two punctures", ((1, P),), _points(api, Q, R), _points(api, P, Q, R, U))
  )
  for (label, terms, S1, S2) in cases
    @testset "$label" begin
      _case(api, C, terms, S1, S2)
    end
  end
  @testset "Algebraic coordinates" begin
    a = sqrt(QQBar(2))
    A, B = C(a, a), C(-a, -a)
    _case(api, C, ((2, A), (-1, B)), _points(api, Q), _points(api, A, B, Q))
  end
end

function _representations(api)
  (; C, P, Q, R, U) = _line(api)
  for representation in (:points, :ideals, :both)
    @testset "$representation" begin
      _case(api, C, ((2, P), (-1, Q)), _points(api, R),
        _points(api, P, Q, R, U); representation)
    end
  end
end

function _infinity(api)
  (; C, P, Q, R, O) = _line(api)
  cases = (
    ("Infinite puncture must remain a unit", ((1, P),), _points(api, O), _points(api, P, O)),
    ("Remove positive multiplicity at infinity", ((2, O),), _points(api, Q), _points(api, O, Q, R)),
    ("Remove negative multiplicity at infinity", ((-2, O),), _points(api, Q), _points(api, O, Q, R)),
    ("Finite and infinite forbidden support", ((2, P), (-1, O)), _points(api, Q), _points(api, P, O, Q))
  )
  for (label, terms, S1, S2) in cases
    @testset "$label" begin
      _case(api, C, terms, S1, S2)
    end
  end
  @testset "Two distinct infinite places" begin
    curve = _curve(api, (x, y) -> y^2 - x^2 - 1)
    C = curve.C
    A, B, P = C(1, 1, 0), C(1, -1, 0), C(0, 1)
    @test A != B
    _case(api, C, ((1, A),), _points(api, B), _points(api, A, B, P))
  end
end

function _elliptic(api)
  curve = _curve(api, (x, y) -> y^2 - x^3 - 1)
  C = curve.C
  P, Q, R, U, O = C(0, 1), C(0, -1), C(2, 3), C(2, -3), C(0, 1, 0)
  @test genus(curve.F) == 1
  @testset "Nonprincipal degree-zero input" begin
    @test !is_principal(divisor(P) - divisor(O))
    _case(api, C, ((1, P), (-1, O)), _points(api, Q), _points(api, P, Q, O))
  end
  @testset "Different places over the same x coordinate" begin
    _case(api, C, ((2, P), (-1, Q)), _points(api, R), _points(api, P, Q, R, U))
  end
  @testset "Principal divisor with triple zero and pole" begin
    @test divisor(curve.y - 1) == 3 * divisor(P) - 3 * divisor(O)
    _case(api, C, ((3, P), (-3, O)), _points(api, Q, R), _points(api, P, Q, R, O))
  end
end

# Local orders for the hard fixture y^2 = x^5 - x + 1 only. Its finite
# test points have y != 0, so x-u is a uniformizer. No support factorization
# or fractional-ideal membership is used in this independent oracle.
function _genus_two_valuation(f, P)
  @assert !iszero(f)
  n, d = numerator(f), denominator(f)
  @assert degree(n) <= 1
  a, b = coeff(n, 0), coeff(n, 1)

  if is_infinite(P)
    # v_O(x)=-2 and v_O(y)=-5. The two possible orders have opposite
    # parity, so the nonzero summands cannot cancel at infinity.
    orders = Int[]
    !iszero(a) && push!(orders, -2 * degree(a))
    !iszero(b) && push!(orders, -2 * degree(b) - 5)
    return minimum(orders) + 2 * degree(d)
  end

  X, Y, Z = coordinates(P)
  u, v = X / Z, Y / Z
  @assert !iszero(v)
  t = gen(parent(d))
  q = t - u
  s = minimum(valuation(c, q) for c in (a, b) if !iszero(c))
  a0, b0 = divexact(a, q^s), divexact(b, q^s)
  if !iszero(a0(u) + b0(u) * v)
    return s - valuation(d, q)
  end

  # At the conjugate branch the numerator has order exactly s. The
  # norm gives the sum of the orders at the two unramified branches.
  h = t^5 - t + 1
  return valuation(a^2 - b^2 * h, q) - s - valuation(d, q)
end

function _hard(api)
  @testset "Genus two: mixed multiplicities and singular infinity" begin
    curve = _curve(api, (x, y) -> y^2 - x^5 + x - 1)
    C = curve.C
    P, Q = C(0, 1), C(0, -1)
    R, U, V = C(1, 1), C(-1, 1), C(-1, -1)
    O = C(0, 1, 0; index=1)

    @test genus(curve.F) == 2
    @test api.is_singular(O) # The plane image is singular; O selects its branch.
    @test is_infinite(O)
    @test divisor(curve.x) == divisor(P) + divisor(Q) - 2 * divisor(O)

    terms = ((3, P), (-2, Q), (-1, O))
    # D is equivalent to 5(P-O), which is nonprincipal on this curve.
    # The principal-input shortcut must not bypass the moving calculation.
    @test !is_principal(_raw(C, terms))

    @testset "Independent local-order oracle" begin
      points = (P, Q, R, U, V, O)
      examples = (
        (curve.x, (1, 1, 0, 0, 0, -2)),
        (inv(curve.x), (-1, -1, 0, 0, 0, 2)),
        ((curve.y - 1) / curve.x, (0, -1, 1, 1, 0, -3))
      )
      for (f, expected) in examples
        for (point, value) in zip(points, expected)
          @test _genus_two_valuation(f, point) == value
        end
      end
    end

    # These rational inputs admit (1,-1) as an auxiliary point. The current
    # bound gives n=11 and a ten-dimensional Riemann-Roch space. No particular
    # auxiliary point, function, or output representative is required here.
    # V has coefficient zero and must remain outside the moved support.
    _case(api, C, terms, _points(api, R, U), _points(api, P, Q, O, R, U, V);
      function_valuation=_genus_two_valuation)
  end
end

function _branches(api)
  @testset "Branches at a node" begin
    curve = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    C = curve.C
    A, B, R = C(0, 0; index=1), C(0, 0; index=2), C(3, 6)
    @test coordinates(A) == coordinates(B)
    @test A != B
    @testset "Protect one branch while moving the other" begin
      _case(api, C, ((1, A),), _points(api, B), _points(api, A, B, R))
    end
    @testset "Both branches with opposite coefficients" begin
      _case(api, C, ((2, A), (-1, B)), _points(api, R), _points(api, A, B, R))
    end
  end
  @testset "Distinct branches at singular infinity" begin
    curve = _curve(api, (x, y) -> y^2 - x^4 - 1)
    C = curve.C
    A, B, P = C(0, 1, 0; index=1), C(0, 1, 0; index=2), C(0, 1)
    @test coordinates(A) == coordinates(B)
    @test A != B
    _case(api, C, ((1, B),), _points(api, A), _points(api, A, B, P))
  end
end

function _regressions(api)
  (; C, F, x, P, Q, R, U) = _line(api)
  @testset "Large negative part outside the forbidden set" begin
    # Computing L(np + D), with n bounded using only D|S2, can give the
    # zero space here. Only the part supported on S2 belongs in that bound.
    _case(api, C, ((1, P), (-20, R)), _points(api, Q), _points(api, P, Q))
  end
  @testset "Many forbidden points and a higher-dimensional candidate space" begin
    # At c = 30, machine-integer powers already overflow at exponent 13.
    # This is a contract test, not a requirement to use any particular search.
    forbidden = _points(api, (C(i, i) for i in 0:15)...)
    _case(api, C, ((4, P),), _points(api, Q, R), forbidden)
  end
  @testset "The oracle permits non-one values on S1" begin
    # A hand-checked valid result: div((x-3)/x) = [3] - [0].
    # This safeguards the relaxed contract; it does not prescribe what the
    # implementation itself must choose.
    h = (x - 3) // x
    @test evaluate(h, Q) == QQBar(-2)
    @test evaluate(h, R) == -inv(QQBar(2))
    E = _divisor(api, C, ((1, U),))
    _check_result(api, C, divisor(P), _points(api, Q, R),
      _points(api, P, Q, R), (E, h))
  end
end

function _wrapper(api)
  (; C, P, Q, R, U) = _line(api)
  for terms in (((2, P), (-1, Q)), ())
    @testset "Divisor-only wrapper, $(length(terms)) terms" begin
      original = _raw(C, terms)
      D = _divisor(api, C, terms)
      S1, S2 = _points(api, R), _points(api, P, Q, R, U)
      E = api.move_away(D, S1, S2)
      @test E isa api.GeometricPointDivisor
      E isa api.GeometricPointDivisor || continue
      @test parent(E) === C
      @test degree(E) == degree(original)
      moved = divisor(E)
      @test all(iszero(_valuation_at(moved, api.place(P))) for P in S2)
      flag, h = is_principal_with_data(moved - original)
      @test flag
      if flag
        @test divisor(h) == moved - original
        @test all(!iszero(evaluate(h, P)) for P in S1)
      end
      @test divisor(D) == original
    end
  end
end

function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  isempty(selected) && throw(ArgumentError("Select at least one test group"))
  unknown = setdiff(selected, ALL_GROUPS)
  isempty(unknown) || throw(ArgumentError("Unknown test groups: $(join(unknown, ", "))"))
  return @testset verbose=verbose "Moving divisors" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__, Symbol("_", group))(api)
      end
    end
  end
end

end # module
