# Tests for correspondences and their induced Jacobian and lattice homomorphisms.
# Load the project definitions first, then run:
#   include(raw"/Users/stefnomden/period_relations/Lattices/&tests/jacobian_hom_test.jl")
#   JacobianHomTests.runtests(Main)
#
# Including this file defines the suite; it does not run it automatically.
# All groups run by default. To focus on one part:
#   JacobianHomTests.runtests(Main; groups=(:constructors, :divisor_action))
#   JacobianHomTests.runtests(Main; groups=(:lattice_induced,
#     :lattice_correspondences, :lattice_validation, :lattice_zero))
#
# Tests use independent divisor formulas for a ramified map of rational curves
# and nonzero 2- and 3-torsion classes on y^2 = x^3 + 1.
# Curve and function-field parents are distinct between fixture curves.
# No implementation methods are replaced, and no known failures are skipped.
# Missing fixes should appear as test failures/errors, not expected-broken tests.
#
# JacobianHom equality is deferred: no test calls == or != on homomorphisms.
# Arithmetic and duality are checked through endpoints, stored correspondences,
# and actions on points. Equality of correspondences and Jacobian points is used.
# A convention for degree(CC) and future composition APIs are not required here.
# Duality is called through the same public api.dual binding as the torus suite.

module JacobianHomTests

using Hecke
using Test

const GROUPS = (:bindings, :constructors, :arithmetic, :transpose,
  :divisor_action, :admissibility, :lattice_induced, :lattice_correspondences,
  :lattice_validation, :lattice_zero, :hom_constructors, :hom_arithmetic,
  :hom_points, :hom_identity, :hom_duality, :display)
const REJECTION = Union{ArgumentError, AssertionError}

# Helpers build fresh curve and function-field parents for every group.
function _curve(api, equation)
  K, t = rational_function_field(QQBar, :jh_test_t; cached=false)
  _, Y = polynomial_ring(K, :jh_test_Y; cached=false)
  F, y = function_field(equation(t, Y), :jh_test_y; cached=false)
  return (; C=api.punctured_marked_curve(F), F, x=F(t), y)
end

_line(api) = _curve(api, (x, y) -> y - x)
_map(api, C1, C2, ims) = api.punctured_marked_curve_morphism(C1, C2, ims)
_span(api, f1, f2) = api.irreducible_correspondence(f1, f2)
_terms(api, pairs) = Tuple{Int, api.IrreducibleCorrespondence}[(n, C) for (n, C) in pairs]
_corr(api, pairs, C1, C2) = api.correspondence(_terms(api, pairs), C1, C2)
_gdiv(api, C, pairs) = api.geometric_point_divisor(C,
  Tuple{Int, api.GeometricPoint}[(n, P) for (n, P) in pairs])

function _represented_divisor(api, C, terms, representation)
  D = _gdiv(api, C, terms)
  representation === :ideal && return api.geometric_point_divisor(C, divisor(D))
  representation === :both && divisor(D)
  return D
end

function _bindings(api)
  for name in (:IrreducibleCorrespondence, :Correspondence, :JacobianHom,
    :irreducible_correspondence, :correspondence, :trivial_correspondence,
    :functions, :divisor_action, :jacobian_hom, :action_on_points,
    :is_correspondence_of_MC, :is_correspondence_of_PC, :is_correspondence_of_PMC,
    :GeometricPointDivisor, :geometric_point_divisor, :dual,
    :DivisorLattice, :LatticeHom, :divisor_lattice, :induced_map)
    @test isdefined(api, name)
  end
end

function _cover_fixture(api)
  middle, source, target = _line(api), _line(api), _line(api)
  f1 = _map(api, middle.C, source.C, (middle.x^2, middle.x^2))
  f2 = _map(api, middle.C, target.C, (middle.x, middle.x))
  gamma = _span(api, f1, f2)
  CC = api.correspondence(gamma)
  Q0, Q1, Qi = source.C(0, 0), source.C(1, 1), source.C(1, 1, 0)
  R0, R1, Rm, Ri = target.C(0, 0), target.C(1, 1), target.C(-1, -1), target.C(1, 1, 0)
  return (; middle, source, target, f1, f2, gamma, CC, Q0, Q1, Qi, R0, R1, Rm, Ri)
end

function _elliptic_fixture(api)
  source = _curve(api, (x, y) -> y^2 - x^3 - 1)
  target = _curve(api, (x, y) -> y^2 - x^3 - 1)
  id_source = identity(source.C)
  forward = _map(api, source.C, target.C, (source.x, source.y))
  negative = _map(api, source.C, target.C, (source.x, -source.y))
  gamma, eta = _span(api, id_source, forward), _span(api, id_source, negative)
  CC, NN = api.correspondence(gamma), api.correspondence(eta)
  J1, J2 = api.jacobian(source.C), api.jacobian(target.C)
  Phi, Psi = api.jacobian_hom(J1, J2, CC), api.jacobian_hom(J1, J2, NN)
  A1, B1, T1, O1 = source.C(0, 1), source.C(0, -1), source.C(-1, 0), source.C(0, 1, 0)
  A2, B2, T2, O2 = target.C(0, 1), target.C(0, -1), target.C(-1, 0), target.C(0, 1, 0)
  D1, D2 = A1 - O1, A2 - O2
  P, Q = J1(D1), J2(D2)
  return (; source, target, gamma, eta, CC, NN, J1, J2, Phi, Psi,
    A1, B1, T1, O1, A2, B2, T2, O2, D1, D2, P, Q)
end

function _correspondence_fixture(api)
  middle = _line(api)
  source = _line(api)
  target = _line(api)
  f1 = _map(api, middle.C, source.C, (middle.x, middle.x))
  f2 = _map(api, middle.C, target.C, (middle.x, middle.x))
  f3 = _map(api, middle.C, target.C, (middle.x + 1, middle.x + 1))
  alpha = _span(api, f1, f2)
  beta = _span(api, f1, f3)
  alpha_copy = _span(
    api,
    _map(api, middle.C, source.C, (middle.x, middle.x)),
    _map(api, middle.C, target.C, (middle.x, middle.x))
  )
  return (; middle, source, target, f1, f2, f3, alpha, beta, alpha_copy)
end

function _constructors(api)
  A = _correspondence_fixture(api)
  C1, C2 = A.source.C, A.target.C
  alpha, beta = A.alpha, A.beta

  @testset "Irreducible spans and exact endpoint parents" begin
    @test api.functions(alpha) == (A.f1, A.f2)
    @test api.domain(alpha) === C1
    @test api.codomain(alpha) === C2
    @test alpha[1] === A.middle.C
    @test alpha[2] === A.f1
    @test alpha[3] === A.f2
    @test_throws BoundsError alpha[0]
    @test_throws BoundsError alpha[4]
    @test alpha == A.alpha_copy
    @test alpha != beta
    other_middle = _line(api)
    other_map = _map(api, other_middle.C, C2, (other_middle.x, other_middle.x))
    @test_throws REJECTION _span(api, A.f1, other_map)
  end

  @testset "Conversion and coefficient lookup" begin
    CC = api.correspondence(alpha)
    @test CC isa api.Correspondence
    @test api.domain(CC) === C1
    @test api.codomain(CC) === C2
    @test api.factor(CC) == _terms(api, [(1, alpha)])
    @test api.support(CC) == [alpha]
    @test alpha in CC
    @test A.alpha_copy in CC
    @test !(beta in CC)
    @test CC[alpha] == 1
    @test CC[A.alpha_copy] == 1
    @test CC[beta] == 0
    @test !iszero(CC)
  end

  @testset "Repeated components are combined and zero terms removed" begin
    data = _terms(api, [(2, alpha), (-1, A.alpha_copy), (0, beta), (4, beta)])
    original = copy(data)
    CC = api.correspondence(data, C1, C2)
    @test data == original
    @test length(api.factor(CC)) == 2
    @test CC[alpha] == 1
    @test CC[beta] == 4
    @test all(!iszero(n) for (n, _) in api.factor(CC))
    @test CC == _corr(api, [(4, beta), (1, alpha)], C1, C2)
  end

  @testset "Cancellation and empty correspondences retain endpoints" begin
    for CC in (
      _corr(api, [(1, alpha), (-1, A.alpha_copy)], C1, C2),
      _corr(api, [(0, alpha)], C1, C2),
      _corr(api, [], C1, C2),
      api.trivial_correspondence(C1, C2)
    )
      @test iszero(CC)
      @test isempty(api.factor(CC))
      @test isempty(api.support(CC))
      @test CC[alpha] == 0
      @test api.domain(CC) === C1
      @test api.codomain(CC) === C2
    end
  end

  @testset "Endpoint validation and presentation equality" begin
    @test_throws REJECTION _corr(api, [(1, alpha)], C2, C2)
    @test_throws REJECTION _corr(api, [(1, alpha)], C1, C1)
    CC = _corr(api, [(2, alpha), (-3, beta)], C1, C2)
    @test CC == CC
    @test CC == _corr(api, [(-3, beta), (2, A.alpha_copy)], C1, C2)
    @test CC != _corr(api, [(2, alpha), (-2, beta)], C1, C2)
    @test CC != api.correspondence(alpha)
    zero12 = api.trivial_correspondence(C1, C2)
    @test zero12 != api.trivial_correspondence(C2, C2)
    @test zero12 != api.trivial_correspondence(C1, C1)
  end
end

function _arithmetic(api)
  A = _correspondence_fixture(api)
  C1, C2 = A.source.C, A.target.C
  alpha, beta = A.alpha, A.beta
  ca, cb = api.correspondence(alpha), api.correspondence(beta)

  @testset "All correspondence addition and subtraction overloads" begin
    for left in (alpha, ca), right in (beta, cb)
      @testset "$(typeof(left)) with $(typeof(right))" begin
        added = left + right
        subtracted = left - right
        @test added isa api.Correspondence
        @test subtracted isa api.Correspondence
        @test api.domain(added) === C1
        @test api.codomain(added) === C2
        @test api.domain(subtracted) === C1
        @test api.codomain(subtracted) === C2
        @test added[alpha] == 1
        @test added[beta] == 1
        @test subtracted[alpha] == 1
        @test subtracted[beta] == -1
        @test added == right + left
        @test subtracted == -(right - left)
      end
    end
    repeated = alpha + A.alpha_copy
    @test length(api.factor(repeated)) == 1
    @test repeated[alpha] == 2
    @test iszero(alpha - A.alpha_copy)
  end

  @testset "Signed scalar multiplication and negation" begin
    CC = _corr(api, [(2, alpha), (-3, beta)], C1, C2)
    for (input, na, nb) in ((alpha, 1, 0), (CC, 2, -3))
      for n in (-3, 0, 1, 2)
        scaled = n * input
        @test scaled == input * n
        @test api.domain(scaled) === C1
        @test api.codomain(scaled) === C2
        @test scaled[alpha] == n * na
        @test scaled[beta] == n * nb
        @test iszero(scaled) == iszero(n)
      end
      @test -input == (-1) * input
      @test -(-input) == (1 * input)
    end
  end

  @testset "Additive identities and operands are not mutated" begin
    left = _corr(api, [(2, alpha), (-1, beta)], C1, C2)
    right = _corr(api, [(-2, A.alpha_copy), (4, beta)], C1, C2)
    original_left = copy(api.factor(left))
    original_right = copy(api.factor(right))
    result = left + right
    @test result == _corr(api, [(3, beta)], C1, C2)
    @test length(api.factor(result)) == 1
    @test !(alpha in result)
    @test api.factor(result) !== api.factor(left)
    @test api.factor(result) !== api.factor(right)
    Z = api.trivial_correspondence(C1, C2)
    @test Z + left == left
    @test left + Z == left
    @test iszero(left - left)
    @test iszero(left + (-left))
    @test 3 * (left + right) == 3 * left + 3 * right
    @test (left + right) + ca == left + (right + ca)
    @test api.factor(left) == original_left
    @test api.factor(right) == original_right
    @test all(!iszero(n) for (n, _) in api.factor(result))
  end

  @testset "Arithmetic rejects incompatible endpoints" begin
    wrong_source = api.trivial_correspondence(C2, C2)
    wrong_target = api.trivial_correspondence(C1, C1)
    for wrong in (wrong_source, wrong_target)
      @test_throws REJECTION ca + wrong
      @test_throws REJECTION wrong + ca
      @test_throws REJECTION ca - wrong
      @test_throws REJECTION alpha + wrong
      @test_throws REJECTION wrong + alpha
    end
  end
end

function _transpose(api)
  A = _correspondence_fixture(api)
  C1, C2 = A.source.C, A.target.C
  alpha, beta = A.alpha, A.beta

  @testset "Transpose reverses an irreducible span" begin
    transposed = api.transpose(alpha)
    @test transposed isa api.IrreducibleCorrespondence
    @test api.domain(transposed) === C2
    @test api.codomain(transposed) === C1
    @test api.functions(transposed) == (A.f2, A.f1)
    @test transposed[1] === A.middle.C
    @test api.transpose(transposed) == alpha
    @test api.functions(alpha) == (A.f1, A.f2)
  end

  @testset "Transpose is linear and preserves coefficients" begin
    CC = _corr(api, [(2, alpha), (-3, beta)], C1, C2)
    original = copy(api.factor(CC))
    transposed = api.transpose(CC)
    @test transposed isa api.Correspondence
    @test api.domain(transposed) === C2
    @test api.codomain(transposed) === C1
    @test transposed[api.transpose(alpha)] == 2
    @test transposed[api.transpose(beta)] == -3
    @test api.transpose(transposed) == CC
    @test transposed == 2 * api.transpose(alpha) - 3 * api.transpose(beta)
    @test api.transpose(CC + api.correspondence(beta)) == transposed + api.transpose(beta)
    @test api.transpose(-CC) == -transposed
    @test api.factor(CC) == original
  end

  @testset "Transpose of zero swaps endpoints" begin
    transposed = api.transpose(api.trivial_correspondence(C1, C2))
    @test iszero(transposed)
    @test api.domain(transposed) === C2
    @test api.codomain(transposed) === C1
  end
end

function _display(api)
  A = _correspondence_fixture(api)

  @testset "Compact displays write to the supplied stream" begin
    for CC in (A.alpha, api.correspondence(A.alpha), api.trivial_correspondence(A.source.C, A.target.C))
      compact = sprint(show, CC)
      @test !isempty(strip(compact))
      @test occursin("correspondence", lowercase(compact))
    end
  end

  @testset "Detailed irreducible display" begin
    detailed = sprint(show, MIME"text/plain"(), A.alpha)
    @test !isempty(strip(detailed))
    @test occursin("correspondence", lowercase(detailed))
    @test occursin("coordinate", lowercase(detailed))
    @test occursin("= 0", detailed)
    @test api.functions(A.alpha) == (A.f1, A.f2)
  end
end

function _divisor_action(api)
  f = _cover_fixture(api)
  (; source, target, gamma, CC, Q0, Q1, Qi, R0, R1, Rm, Ri) = f

  @testset "Geometric divisor representations" begin
    for representation in (:points, :ideal, :both)
      @testset "$representation" begin
        D = _represented_divisor(api, source.C,
          [(3, Q1), (-1, Q0), (-2, Qi)], representation)
        expected = _gdiv(api, target.C,
          [(3, R1), (3, Rm), (-2, R0), (-4, Ri)])
        @test isnothing(D.support_and_coeff) == (representation === :ideal)
        @test isnothing(D.ideal_divisor) == (representation === :points)
        before = _gdiv(api, source.C, [(3, Q1), (-1, Q0), (-2, Qi)])
        # Check each entry point separately: an error in a formal sum must
        # not conceal whether the irreducible action works.
        for (name, action) in ((:irreducible, D -> gamma(D)),
          (:sum, D -> CC(D)), (:named, D -> api.divisor_action(CC, D)))
          @testset "$name" begin
            result = action(D)
            @test result isa api.GeometricPointDivisor
            @test parent(result) === target.C
            @test function_field(result) === target.F
            @test result == expected
            @test degree(result) == 2 * degree(D)
            @test D == before
          end
        end
      end
    end
  end

  @testset "Finite ramification, two distinct preimages, and infinity" begin
    for (label, P, terms) in (
      (:ramified, Q0, [(2, R0)]),
      (:unramified, Q1, [(1, R1), (1, Rm)]),
      (:infinity, Qi, [(2, Ri)]))
      @testset "$label" begin
        actual = gamma(api.geometric_divisor(P))
        @test actual == _gdiv(api, target.C, terms)
        @test degree(actual) == 2
      end
    end
  end

  @testset "Raw Hecke divisors remain raw" begin
    D = divisor(Q1 - Q0)
    expected = divisor(_gdiv(api, target.C, [(1, R1), (1, Rm), (-2, R0)]))
    for (name, action) in ((:irreducible, D -> gamma(D)),
      (:sum, D -> CC(D)), (:named, D -> api.divisor_action(CC, D)))
      @testset "$name" begin
        result = action(D)
        @test result isa Divisor
        @test function_field(result) === target.F
        @test result == expected
      end
    end
  end

  @testset "Signed linearity and zero actions" begin
    D, E = Q1 - Q0, Q0 - Qi
    expected_D = _gdiv(api, target.C, [(1, R1), (1, Rm), (-2, R0)])
    @test CC(D + E) == CC(D) + CC(E)
    @test CC(-D) == -expected_D
    @test (3 * CC)(D) == 3 * expected_D
    @test (-CC)(D) == -expected_D
    @test (CC - CC)(D) == trivial_divisor(target.C)
    Z = api.trivial_correspondence(source.C, target.C)
    @test Z(D) isa api.GeometricPointDivisor
    @test parent(Z(D)) === target.C
    @test iszero(Z(D))
    @test Z(divisor(D)) isa Divisor
    @test function_field(Z(divisor(D))) === target.F
    @test iszero(Z(divisor(D)))
    @test iszero(CC(trivial_divisor(source.C)))
    @test iszero(gamma(trivial_divisor(source.F)))
  end

  @testset "Input parents are checked even for a zero correspondence" begin
    foreign = _line(api)
    wrong = foreign.C(1, 1) - foreign.C(0, 0)
    same_field_curve = api.punctured_marked_curve(source.F)
    wrong_curve = same_field_curve(1, 1) - same_field_curve(0, 0)
    for action in (gamma, CC, api.trivial_correspondence(source.C, target.C))
      @test_throws REJECTION action(wrong)
      @test_throws REJECTION action(divisor(wrong))
      @test_throws REJECTION action(wrong_curve)
    end
  end

  @testset "Pushforward after pullback multiplies by the covering degree" begin
    norm = _span(api, f.f1, f.f1)
    D = Q1 - Qi
    @test norm(D) == 2 * D
    @test norm(divisor(D)) == 2 * divisor(D)
    reverse = transpose(gamma)
    @test reverse(api.geometric_divisor(Rm)) == api.geometric_divisor(Q1)
    @test reverse(api.geometric_divisor(Ri)) == api.geometric_divisor(Qi)
  end
end

function _admissibility(api)
  function decorate(C; marks = (), punctures = ())
    api.set_punctures_and_marks!(
      C;
      marks = api.GeometricPoint[marks...],
      punctures = api.GeometricPoint[punctures...]
    )
  end

  function check(CC, marked, punctured)
    @test api.is_correspondence_of_MC(CC) === marked
    @test api.is_correspondence_of_PC(CC) === punctured
    @test api.is_correspondence_of_PMC(CC) === (marked && punctured)
  end

  @testset "Empty decorations and the zero correspondence" begin
    A, B = _line(api), _line(api)
    idA = _map(api, A.C, A.C, (A.x, A.y))
    square = _map(api, A.C, B.C, (A.x^2, A.x^2))
    gamma = _span(api, idA, square)
    Z = _corr(api, [], A.C, B.C)

    check(gamma, true, true)
    check(_corr(api, [(-2, gamma)], A.C, B.C), true, true)
    check(Z, true, true)

    decorate(A.C; marks = [A.C(0, 0)], punctures = [A.C(1, 1)])
    decorate(B.C; marks = [B.C(1, 1)], punctures = [B.C(4, 4)])
    check(gamma, false, false)
    check(_corr(api, [(-2, gamma)], A.C, B.C), false, false)
    # An empty sum has no component whose admissibility can fail.
    check(Z, true, true)
  end

  @testset "Marks follow the forward correspondence" begin
    A, B = _line(api), _line(api)
    idA = _map(api, A.C, A.C, (A.x, A.y))
    square = _map(api, A.C, B.C, (A.x^2, A.x^2))
    gamma = _span(api, idA, square)

    decorate(A.C; marks = [A.C(-1, -1), A.C(1, 1)])
    decorate(B.C; marks = [B.C(1, 1)])
    check(gamma, true, true)
    check(_corr(api, [(3, gamma)], A.C, B.C), true, true)

    decorate(B.C)
    check(gamma, false, true)

    # Inclusion is sufficient: the target may have additional marks.
    decorate(B.C; marks = [B.C(1, 1), B.C(4, 4)])
    check(gamma, true, true)
  end

  @testset "Every branch over a mark must be included" begin
    S, A, B = _line(api), _line(api), _line(api)
    left = _map(api, S.C, A.C, (S.x^2, S.x^2))
    right = _map(api, S.C, B.C, (S.x, S.y))
    gamma = _span(api, left, right)

    # left^-1(1) consists of both 1 and -1.
    decorate(A.C; marks = [A.C(1, 1)])
    decorate(B.C; marks = [B.C(1, 1), B.C(-1, -1)])
    check(gamma, true, true)

    decorate(B.C; marks = [B.C(1, 1)])
    check(gamma, false, true)
    check(_corr(api, [(1, gamma)], A.C, B.C), false, true)

    # Ramification changes multiplicity, not membership in the marked set.
    decorate(A.C; marks = [A.C(0, 0)])
    decorate(B.C; marks = [B.C(0, 0)])
    check(gamma, true, true)

    decorate(A.C; marks = [A.C(1, 1, 0)])
    decorate(B.C; marks = [B.C(1, 1, 0)])
    check(gamma, true, true)
  end

  @testset "Punctures follow the reverse correspondence" begin
    A, B = _line(api), _line(api)
    idA = _map(api, A.C, A.C, (A.x, A.y))
    square = _map(api, A.C, B.C, (A.x^2, A.x^2))
    gamma = _span(api, idA, square)

    decorate(A.C; punctures = [A.C(1, 1), A.C(-1, -1)])
    decorate(B.C; punctures = [B.C(1, 1)])
    check(gamma, true, true)
    check(_corr(api, [(2, gamma)], A.C, B.C), true, true)

    decorate(A.C; punctures = [A.C(1, 1)])
    check(gamma, true, false)
    check(_corr(api, [(1, gamma)], A.C, B.C), true, false)

    # Extra source punctures are allowed.
    decorate(A.C; punctures = [A.C(1, 1), A.C(-1, -1), A.C(2, 2)])
    check(gamma, true, true)

    decorate(A.C; punctures = [A.C(0, 0)])
    decorate(B.C; punctures = [B.C(0, 0)])
    check(gamma, true, true)
  end

  @testset "Two nontrivial legs and componentwise conditions" begin
    S, A, B = _line(api), _line(api), _line(api)
    left = _map(api, S.C, A.C, (S.x^2, S.x^2))
    right = _map(api, S.C, B.C, (S.x^3, S.x^3))
    shifted = _map(api, S.C, B.C, (S.x^3 + 1, S.x^3 + 1))
    gamma = _span(api, left, right)
    delta = _span(api, left, shifted)

    decorate(A.C; marks = [A.C(1, 1)], punctures = [A.C(0, 0)])
    decorate(B.C; marks = [B.C(1, 1), B.C(-1, -1)], punctures = [B.C(0, 0)])
    check(gamma, true, true)
    check(delta, false, false)
    check(_corr(api, [(2, gamma)], A.C, B.C), true, true)
    # A negative coefficient does not excuse an inadmissible component.
    check(_corr(api, [(3, gamma), (-1, delta)], A.C, B.C), false, false)
  end
end

# Compare the data an operation should retain, without invoking hom equality.
# Matching presentations is sufficient for these checks; this helper does not
# attempt to decide equality of arbitrary induced Jacobian homomorphisms.
function _check_hom_data(api, actual, expected)
  @test actual isa api.JacobianHom
  @test domain(actual) === domain(expected)
  @test codomain(actual) === codomain(expected)
  @test api.correspondence(actual) == api.correspondence(expected)
end

function _hom_constructors(api)
  f = _elliptic_fixture(api)
  (; J1, J2, Phi, Psi, CC, source, target) = f
  @test Phi isa api.JacobianHom
  @test domain(Phi) === J1
  @test codomain(Phi) === J2
  @test api.correspondence(Phi) == CC
  @test api.curve(domain(Phi)) === source.C
  @test api.curve(codomain(Phi)) === target.C

  @testset "Stored correspondences and exact parents" begin
    reconstructed = api.jacobian_hom(J1, J2, api.correspondence(f.gamma))
    _check_hom_data(api, reconstructed, Phi)
    @test api.correspondence(Phi) != api.correspondence(Psi)
    # Separate Jacobian parents remain distinct even on the same curve.
    other_J1 = api.Jacobian(source.C)
    other_J2 = api.Jacobian(target.C)
    other_source = api.jacobian_hom(other_J1, J2, CC)
    other_target = api.jacobian_hom(J1, other_J2, CC)
    @test domain(other_source) === other_J1
    @test domain(other_source) !== domain(Phi)
    @test codomain(other_source) === J2
    @test domain(other_target) === J1
    @test codomain(other_target) === other_J2
    @test codomain(other_target) !== codomain(Phi)
    @test api.correspondence(other_source) == CC
    @test api.correspondence(other_target) == CC
  end

  @testset "Correspondence endpoints must match the Jacobian curves" begin
    @test_throws REJECTION api.jacobian_hom(J2, J2, CC)
    @test_throws REJECTION api.jacobian_hom(J1, J1, CC)
    @test_throws REJECTION api.jacobian_hom(J2, J1, CC)
    Z = api.trivial_correspondence(source.C, target.C)
    @test_throws REJECTION api.jacobian_hom(J2, J2, Z)
    @test_throws REJECTION api.jacobian_hom(J1, J1, Z)
  end
end

function _hom_arithmetic(api)
  f = _elliptic_fixture(api)
  (; Phi, Psi, J1, J2, CC, NN, source, target) = f
  Z = api.jacobian_hom(J1, J2, api.trivial_correspondence(source.C, target.C))
  original_Phi, original_Psi = copy(factor(CC)), copy(factor(NN))
  _check_hom_data(api, Phi + Psi, Psi + Phi)
  _check_hom_data(api, (Phi + Psi) + Phi, Phi + (Psi + Phi))
  _check_hom_data(api, Phi + Z, Phi)
  _check_hom_data(api, Phi - Phi, Z)
  _check_hom_data(api, Phi + (-Phi), Z)
  _check_hom_data(api, -(-Phi), Phi)
  _check_hom_data(api, 0 * Phi, Z)
  _check_hom_data(api, 1 * Phi, Phi)
  _check_hom_data(api, 3 * Phi, Phi * 3)
  _check_hom_data(api, 3 * Phi, Phi + Phi + Phi)
  _check_hom_data(api, (-2) * Phi, -(2 * Phi))
  _check_hom_data(api, 2 * (Phi + Psi), 2 * Phi + 2 * Psi)
  @test api.correspondence(Phi + Psi) == CC + NN
  @test api.correspondence(Phi - Psi) == CC - NN
  for H in (Phi + Psi, -Phi, Phi - Psi, 0 * Phi, 3 * Phi)
    @test domain(H) === J1
    @test codomain(H) === J2
  end
  @test factor(api.correspondence(Phi)) == original_Phi
  @test factor(api.correspondence(Psi)) == original_Psi

  other_source = api.jacobian_hom(api.Jacobian(source.C), J2, CC)
  other_target = api.jacobian_hom(J1, api.Jacobian(target.C), CC)
  @test_throws REJECTION Phi + other_source
  @test_throws REJECTION Phi + other_target
  @test_throws REJECTION Phi - other_source
  @test_throws REJECTION Phi - other_target
end

function _hom_points(api)
  f = _elliptic_fixture(api)
  (; source, target, J1, J2, Phi, Psi, A1, B1, T1, O1, A2, B2, T2, O2, D1, D2, P, Q) = f

  @testset "The fixture contains genuinely nonzero Jacobian classes" begin
    @test !iszero(P)
    @test iszero(3 * P)
    @test !iszero(J1(T1 - O1))
    @test iszero(2 * J1(T1 - O1))
    @test divisor(source.y - 1) == divisor(3 * D1)
    @test divisor(source.x) == divisor(A1 + B1 - 2 * O1)
  end

  @testset "Exact image divisors and parent preservation" begin
    for representation in (:points, :ideal, :both)
      @testset "$representation" begin
        D = _represented_divisor(api, source.C, [(1, A1), (-1, O1)], representation)
        @test isnothing(D.support_and_coeff) == (representation === :ideal)
        @test isnothing(D.ideal_divisor) == (representation === :points)
        input = J1(D)
        result = Phi(input)
        @test result isa api.JacobianPoint
        @test parent(result) === J2
        @test divisor(result) isa api.GeometricPointDivisor
        @test parent(divisor(result)) === target.C
        @test divisor(result) == D2
        @test divisor(input) == D1
        @test result == Q
      end
    end
    @test divisor(api.action_on_points(Phi, P)) == D2
    @test divisor(Psi(P)) == B2 - O2
    @test divisor(Psi(J1(T1 - O1))) == T2 - O2
    @test Phi(zero(J1)) == zero(J2)
  end

  @testset "Induced class action and additivity" begin
    T = J1(T1 - O1)
    @test Phi(P + T) == Phi(P) + Phi(T)
    @test Phi(-P) == -Phi(P)
    @test Phi(2 * P) == 2 * Phi(P)
    @test Psi(P) == -Q
    @test (Phi + Psi)(P) == Phi(P) + Psi(P)
    @test iszero((Phi + Psi)(P))
    @test (Phi - Psi)(P) == 2 * Q
    @test (2 * Phi)(P) == 2 * Q
    @test iszero((3 * Phi)(P))
    @test iszero((0 * Phi)(P))
    @test parent((0 * Phi)(P)) === J2
    # We test the induced action here, not equality of different presentations
    # of the zero homomorphism: deciding that is a separate mathematical API.
  end

  @testset "Changing a representative by a principal divisor" begin
    principal = api.geometric_point_divisor(source.C, divisor(source.x))
    equivalent = J1(D1 + principal)
    @test equivalent == P
    @test Phi(equivalent) == Q
    @test Psi(equivalent) == -Q
    @test iszero(Phi(J1(principal)))
  end

  @testset "Reject points with a different Jacobian parent" begin
    same_curve_other_J = api.Jacobian(source.C)
    @test_throws REJECTION Phi(same_curve_other_J(D1))
    @test_throws REJECTION Phi(Q)
    @test_throws REJECTION api.action_on_points(Phi, Q)
  end
end

function _hom_identity(api)
  f = _elliptic_fixture(api)
  (; J1, P, D1, source) = f
  I = identity(J1)
  @test I isa api.JacobianHom
  @test domain(I) === J1
  @test codomain(I) === J1
  @test domain(api.correspondence(I)) === source.C
  @test codomain(api.correspondence(I)) === source.C
  @test I(P) == P
  @test divisor(I(P)) == D1
  @test I(zero(J1)) == zero(J1)
  @test I(2 * P) == 2 * P
  @test !iszero(I(P))
end

function _hom_duality(api)
  f = _elliptic_fixture(api)
  (; J1, J2, Phi, Psi, P, Q, D1, CC) = f
  # Use the project's public dual binding, as for its tori and lattice maps.
  dPhi = api.dual(Phi)
  @test dPhi isa api.JacobianHom
  @test domain(dPhi) === J2
  @test codomain(dPhi) === J1
  @test api.correspondence(dPhi) == transpose(CC)
  @test dPhi(Q) == P
  @test divisor(dPhi(Q)) == D1
  _check_hom_data(api, api.dual(dPhi), Phi)
  @test api.dual(Psi)(Q) == -P
  _check_hom_data(api, api.dual(Phi + Psi), api.dual(Phi) + api.dual(Psi))
  _check_hom_data(api, api.dual(-Phi), -dPhi)
  _check_hom_data(api, api.dual(2 * Phi), 2 * dPhi)
  @test iszero(api.dual(0 * Phi)(Q))
end

# These fixtures have visibly independent bases. Constructor validation is
# covered by lattice_test.jl; check=false here isolates the induced-map API.
_lattice(api, C, divisors...) = api.divisor_lattice(
  C, api.GeometricPointDivisor[D for D in divisors]; check=false)

function _check_lattice_map(api, H, L, K, expected)
  @test H isa api.LatticeHom
  @test domain(H) === L
  @test codomain(H) === K
  @test size(matrix(H)) == (rank(L), rank(K))
  @test matrix(H) == expected
end

function _lattice_cover_fixture(api)
  f = _cover_fixture(api)
  L = _lattice(api, f.source.C, f.Q0 - f.Qi, f.Q1 - f.Qi)
  K = _lattice(api, f.target.C,
    f.R0 - f.Ri, f.R1 - f.Ri, f.Rm - f.Ri)
  return (; f..., L, K)
end

function _lattice_induced(api)
  f = _lattice_cover_fixture(api)
  (; L, K, gamma, source, target, Q0, Qi, R0, R1, Rm, Ri) = f
  # Pull back by t -> t^2, then push forward by t -> t.
  # [0]-[infinity] -> 2[0]-2[infinity]
  # [1]-[infinity] -> [1]+[-1]-2[infinity].
  A = matrix(ZZ, 2, 3, [2, 0, 0, 0, 1, 1])

  for check in (true, false)
    @testset "Ramification, split fibers and row convention; check=$check" begin
      H = check ? api.induced_map(L, K, gamma) :
        api.induced_map(L, K, gamma; check=false)
      _check_lattice_map(api, H, L, K, A)
      @test H(L(1, 0)) == K(2, 0, 0)
      @test H(L(0, 1)) == K(0, 1, 1)
      @test H(L(2, -3)) == K(4, -3, -3)
      @test parent(H(L(2, -3))) === K
      @test H(zero(L)) == zero(K)
      @test divisor(H(L(2, -3))) == 4 * R0 - 3 * R1 - 3 * Rm + 2 * Ri
      @test divisor(H(L(2, -3))) == gamma(divisor(L(2, -3)))
    end
  end

  @testset "Transposing the span reverses pullback and pushforward" begin
    H = api.induced_map(L, K, gamma)
    G = api.induced_map(K, L, transpose(gamma))
    B = matrix(ZZ, 3, 2, [1, 0, 0, 1, 0, 1])
    _check_lattice_map(api, G, K, L, B)
    @test G(K(2, -3, 4)) == L(2, 1)
    @test matrix(H) * matrix(G) == 2 * identity_matrix(ZZ, 2)
    @test G(H(L(2, -3))) == L(4, -6)
  end

  @testset "Identity correspondence with different lattice bases" begin
    D1, D2 = basis(L)
    Kchanged = _lattice(api, source.C, D1 + D2, D2)
    id = identity(source.C)
    diagonal = _span(api, id, id)
    H = api.induced_map(L, Kchanged, diagonal)
    _check_lattice_map(api, H, L, Kchanged,
      matrix(ZZ, 2, 2, [1, -1, 0, 1]))
    @test H(L(2, -3)) == Kchanged(2, -5)
    @test divisor(H(L(2, -3))) == divisor(L(2, -3))
    _check_lattice_map(api, api.induced_map(L, L, diagonal),
      L, L, identity_matrix(ZZ, 2))
  end

  for representation in (:points, :ideal, :both)
    @testset "Rank-one bases represented as $representation" begin
      D = _represented_divisor(api, source.C, [(1, Q0), (-1, Qi)], representation)
      E = _represented_divisor(api, target.C, [(2, R0), (-2, Ri)], representation)
      Lsmall, Ksmall = _lattice(api, source.C, D), _lattice(api, target.C, E)
      # The image is exactly the target generator, even though that generator
      # spans a proper sublattice of all degree-zero divisors on {0,infinity}.
      H = api.induced_map(Lsmall, Ksmall, gamma)
      _check_lattice_map(api, H, Lsmall, Ksmall, matrix(ZZ, 1, 1, [1]))
      @test H(Lsmall(-3)) == Ksmall(-3)
    end
  end
end

function _lattice_correspondences(api)
  f = _correspondence_fixture(api)
  (; source, target, alpha, beta) = f
  Q0, Q1, Qi = source.C(0, 0), source.C(1, 1), source.C(1, 1, 0)
  R0, R1, R2, Ri = target.C(0, 0), target.C(1, 1), target.C(2, 2), target.C(1, 1, 0)
  L = _lattice(api, source.C, Q0 - Qi, Q1 - Qi)
  K = _lattice(api, target.C, R0 - Ri, R1 - Ri, R2 - Ri)
  # alpha is the identity on coordinates; beta sends t to t+1.
  A = matrix(ZZ, 2, 3, [1, 0, 0, 0, 1, 0])
  B = matrix(ZZ, 2, 3, [0, 1, 0, 0, 0, 1])
  cases = (
    ("single component", api.correspondence(alpha), A),
    ("negative coefficient", _corr(api, [(-2, beta)], source.C, target.C), -2 * B),
    ("signed sum", _corr(api, [(2, alpha), (-3, beta)], source.C, target.C),
      matrix(ZZ, 2, 3, [2, -3, 0, 0, 2, -3]))
  )

  for (label, CC, expected) in cases, check in (true, false)
    @testset "$label; check=$check" begin
      original = copy(factor(CC))
      H = api.induced_map(L, K, CC; check)
      _check_lattice_map(api, H, L, K, expected)
      v = L(2, -1)
      @test coordinates(H(v)) == coordinates(v) * expected
      @test divisor(H(v)) == CC(divisor(v))
      @test factor(CC) == original
    end
  end

  @testset "Induction is linear in the correspondence coefficients" begin
    Halpha = api.induced_map(L, K, alpha)
    Hbeta = api.induced_map(L, K, beta)
    Hsum = api.induced_map(L, K, 2 * alpha - 3 * beta)
    @test matrix(Hsum) == 2 * matrix(Halpha) - 3 * matrix(Hbeta)
    @test Hsum(L(2, -1)) == K(4, -8, 3)
    @test divisor(Hsum(L(2, -1))) == 4 * R0 - 8 * R1 + 3 * R2 + Ri
  end
end

function _lattice_validation(api)
  f = _lattice_cover_fixture(api)
  (; L, K, gamma, CC, source, target, Q0, Qi, R0, R1, Rm, Ri) = f

  @testset "Images outside the target support are rejected" begin
    Kmissing = _lattice(api, target.C, R0 - Ri, R1 - Ri)
    for C in (gamma, CC), check in (true, false)
      @test_throws REJECTION api.induced_map(L, Kmissing, C; check)
    end
  end

  @testset "Support inclusion is insufficient for integral membership" begin
    Lsmall = _lattice(api, source.C, Q0 - Qi)
    Kindex3 = _lattice(api, target.C, 3 * (R0 - Ri))
    # The actual image is 2([0]-[infinity]), not an integral multiple of
    # 3([0]-[infinity]). Hecke may report a failed ZZ solve as ErrorException.
    for C in (gamma, CC), check in (true, false)
      @test_throws Union{ArgumentError, AssertionError, ErrorException} api.induced_map(
        Lsmall, Kindex3, C; check)
    end
  end

  @testset "Support inclusion is insufficient even for rational membership" begin
    Kline = _lattice(api, target.C, R0 + R1 + Rm - 3 * Ri)
    for C in (gamma, CC), check in (true, false)
      @test_throws Union{ArgumentError, AssertionError, ErrorException} api.induced_map(
        L, Kline, C; check)
    end
  end

  @testset "Exact curve parents are checked even when check=false" begin
    # Deliberately share the function fields, but use different curve objects.
    other_source = api.punctured_marked_curve(source.F)
    other_target = api.punctured_marked_curve(target.F)
    Lother = _lattice(api, other_source,
      other_source(0, 0) - other_source(1, 1, 0))
    Kother = _lattice(api, other_target,
      other_target(0, 0) - other_target(1, 1, 0))
    @test other_source !== source.C
    @test other_target !== target.C
    @test function_field(other_source) === source.F
    @test function_field(other_target) === target.F
    for C in (gamma, CC, api.trivial_correspondence(source.C, target.C)), check in (true, false)
      @test_throws REJECTION api.induced_map(Lother, K, C; check)
      @test_throws REJECTION api.induced_map(L, Kother, C; check)
    end
  end
end

function _lattice_zero(api)
  f = _lattice_cover_fixture(api)
  (; L, K, gamma, source, target) = f
  Z1, Z2 = _lattice(api, source.C), _lattice(api, target.C)

  for (label, CC) in (
    ("empty", api.trivial_correspondence(source.C, target.C)),
    ("cancelled", gamma - gamma),
    ("zero scalar", 0 * gamma)
  )
    @testset "$label correspondence returns a lattice homomorphism" begin
      H = api.induced_map(L, K, CC)
      _check_lattice_map(api, H, L, K, zero_matrix(ZZ, 2, 3))
      @test H(L(2, -3)) == zero(K)
      @test parent(H(L(2, -3))) === K
    end
  end

  for (Lin, Kout) in ((Z1, K), (L, Z2), (Z1, Z2)), check in (true, false)
    @testset "Zero correspondence of ranks $(rank(Lin)), $(rank(Kout)); check=$check" begin
      CC = api.trivial_correspondence(source.C, target.C)
      H = api.induced_map(Lin, Kout, CC; check)
      _check_lattice_map(api, H, Lin, Kout,
        zero_matrix(ZZ, rank(Lin), rank(Kout)))
      @test H(zero(Lin)) == zero(Kout)
    end
  end

  for Kout in (K, Z2), check in (true, false)
    @testset "Irreducible correspondence from rank zero to $(rank(Kout)); check=$check" begin
      H = api.induced_map(Z1, Kout, gamma; check)
      _check_lattice_map(api, H, Z1, Kout, zero_matrix(ZZ, 0, rank(Kout)))
      @test H(zero(Z1)) == zero(Kout)
    end
  end
end

"""
    runtests(api::Module=Main; groups=GROUPS, verbose=true)

Run the selected groups against the implementation loaded in `api`.
The default runs every group. No implementation methods are replaced.
"""
function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  isempty(selected) && throw(ArgumentError("Select at least one test group"))
  unknown = setdiff(selected, GROUPS)
  isempty(unknown) || throw(ArgumentError("Unknown test groups: $(join(unknown, ", "))"))
  return @testset verbose=verbose "JacobianHom" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__, Symbol("_", group))(api)
      end
    end
  end
end

end # module JacobianHomTests
