# Tests for GenJacHom.jl. Load the project, including OneMotive.jl, first, then:
#   include(raw"/Users/stefnomden/period_relations/Lattices/&tests/generalized_jacobian_hom_test.jl")
#   GeneralizedJacobianHomTests.runtests(Main)
# Including this file only defines the suite; it does not run it.
# Select groups with runtests(Main; groups=(:induced, :quotient)).
# Checked general maps are expected to act successfully. Unchecked, non-induced
# maps without structure functions are tested separately as unsupported inputs.
# General-action regressions can be selected with:
#   runtests(Main; groups=(:structure_functions, :non_induced, :generic_moving,
#     :general_elliptic, :general_rank_zero, :moving_representatives))
# No replacement implementation methods or JacobianHom equality assumptions.

module GeneralizedJacobianHomTests

using Hecke
using Test

const GROUPS = (:bindings, :constructors, :compatibility, :induced,
  :validation, :points, :quotient, :elliptic, :identity_zero,
  :structure_functions, :non_induced, :generic_moving, :general_elliptic,
  :general_rank_zero, :moving_representatives, :display)
const REJECTION = Union{ArgumentError, AssertionError}
const UNSUPPORTED = Union{ArgumentError, ErrorException}

function _curve(api, equation)
  K, x = rational_function_field(QQBar, :gjh_x; cached=false)
  _, Y = polynomial_ring(K, :gjh_Y; cached=false)
  F, y = function_field(equation(x, Y), :gjh_y; cached=false)
  return (; C=api.punctured_marked_curve(F), F, x=F(x), y)
end

_line(api) = _curve(api, (x, y) -> y - x)
_map(api, C, D, images) = api.punctured_marked_curve_morphism(C, D, images)
_span(api, p, q) = api.irreducible_correspondence(p, q)
_matrix(entries) = matrix(ZZ, entries)

function _decorate(api, C, ps; marks=api.GeometricPoint[])
  api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[ps...], marks)
  return api.generalized_jacobian(C)
end

function _div(api, C, terms)
  return api.geometric_point_divisor(C,
    Tuple{Int,api.GeometricPoint}[(n, P) for (n, P) in terms])
end

function _square(api)
  s, t = _line(api), _line(api)
  C, D = s.C, t.C
  G = _decorate(api, C, [C(0, 0), C(1, 1), C(-1, -1), C(1, 1, 0)])
  H = _decorate(api, D, [D(0, 0), D(1, 1), D(1, 1, 0)])
  square = _map(api, C, D, (s.x^2, s.x^2))
  CC = _span(api, identity(C), square)
  E = C(2, 2) - C(3, 3)
  image_E = D(4, 4) - D(9, 9)
  return (; s, t, C, D, G, H, square, CC, E, image_E)
end

function _elliptic(api; torsion_puncture=false)
  f = _curve(api, (x, y) -> y^2 - x^3 - 1)
  C = f.C
  O, A, B = C(0, 1, 0), C(0, 1), C(0, -1)
  puncture = torsion_puncture ? A : C(-1, 0)
  G = _decorate(api, C, [puncture, O])
  return merge(f, (; G, J=api.jacobian(G), T=api.torus(G), O, A, B))
end

function _check_map(api, phi, G, H, A; induced)
  @test phi isa api.GeneralizedJacobianHom
  @test domain(phi) === G
  @test codomain(phi) === H
  @test phi.is_induced === induced
  @test api.torus_part(phi) isa api.TorusHom
  @test api.jacobian_part(phi) isa api.JacobianHom
  @test domain(api.torus_part(phi)) === api.torus(G)
  @test codomain(api.torus_part(phi)) === api.torus(H)
  @test domain(api.jacobian_part(phi)) === api.jacobian(G)
  @test codomain(api.jacobian_part(phi)) === api.jacobian(H)
  @test matrix(api.torus_part(phi)) == A
end

function _check_point(api, P, G, t, D)
  @test P isa api.GeneralizedJacobianPoint
  @test parent(P) === G
  @test parent(api.torus_part(P)) === api.torus(G)
  @test parent(api.jacobian_part(P)) === api.jacobian(G)
  @test api.torus_part(P) == t
  # Compare actual divisors, not just their ordinary Jacobian classes.
  @test divisor(api.jacobian_part(P)) == D
end

function _bindings(api)
  for name in (:GeneralizedJacobianHom, :generalized_jacobian_morphism,
    :induced_hom, :zero_map, :action_on_points, :structure_functions,
    :move_away, :move_away_with_data)
    @test isdefined(api, name)
  end
  @test api.domain === Hecke.domain
  @test api.codomain === Hecke.codomain
  @test api.evaluate === Hecke.evaluate
end

function _constructors(api)
  f = _square(api)
  (; G, H, CC) = f
  A = _matrix([2 0; 0 1; 0 1])
  t = hom(api.torus(G), api.torus(H), A)
  j = api.jacobian_hom(api.jacobian(G), api.jacobian(H), CC)
  for check in (true, false)
    @testset "Compatible pair; check=$check" begin
      phi = api.generalized_jacobian_morphism(G, H, t, j; check)
      _check_map(api, phi, G, H, A; induced=false)
      @test api.torus_part(phi) === t
      @test api.jacobian_part(phi) === j
    end
  end

  @testset "Curve constructors reuse the component parents" begin
    @test api.jacobian(f.C) === api.jacobian(G)
    @test api.jacobian(f.D) === api.jacobian(H)
    @test api.generalized_jacobian(f.C) === G
    @test api.generalized_jacobian(f.D) === H
  end

  @testset "No punctures retain a generalized-Jacobian wrapper" begin
    line = _line(api)
    C = line.C
    J = api.jacobian(C)
    G0 = api.generalized_jacobian(C)
    M = api.jacobian_one_motive(C)
    @test G0 isa api.GeneralizedJacobian
    @test isempty(api.punctures(G0))
    @test dim(api.torus(G0)) == 0
    @test api.jacobian(G0) === J
    @test api.generalized_jacobian(C) === G0
    @test api.jacobian(C) === J
    @test api.semi_abelian_part(M) === G0
    @test api.abelian_core(M) === J
  end

  @testset "Component endpoints are checked even with check=false" begin
    other = _square(api)
    wrong_source_t = hom(api.torus(other.G), api.torus(H), A)
    wrong_target_t = hom(api.torus(G), api.torus(other.H), A)
    # The public jacobian(C) constructor now reuses the curve's cached motive.
    # Use the low-level constructor to deliberately create different parents.
    fresh_source_j = api.Jacobian(f.C)
    fresh_target_j = api.Jacobian(f.D)
    @test fresh_source_j !== api.jacobian(G)
    @test fresh_target_j !== api.jacobian(H)
    wrong_source_j = api.jacobian_hom(fresh_source_j, api.jacobian(H), CC)
    wrong_target_j = api.jacobian_hom(api.jacobian(G), fresh_target_j, CC)
    for check in (true, false)
      @test_throws REJECTION api.generalized_jacobian_morphism(G, H, wrong_source_t, j; check)
      @test_throws REJECTION api.generalized_jacobian_morphism(G, H, wrong_target_t, j; check)
      @test_throws REJECTION api.generalized_jacobian_morphism(G, H, t, wrong_source_j; check)
      @test_throws REJECTION api.generalized_jacobian_morphism(G, H, t, wrong_target_j; check)
    end
  end
end

function _compatibility(api)
  f = _elliptic(api; torsion_puncture=true)
  (; G, J, T, C, A, O, y) = f
  extension_class = J(A - O)
  @test !iszero(extension_class)
  @test iszero(3 * extension_class)
  @test divisor(y - 1) == divisor(3 * (A - O))
  jzero = api.jacobian_hom(J, J, api.trivial_correspondence(C, C))

  @testset "Compatibility compares classes, not literal divisors" begin
    for n in (0, 3, -3)
      t = hom(T, T, _matrix(reshape([n], 1, 1)))
      phi = api.generalized_jacobian_morphism(G, G, t, jzero)
      _check_map(api, phi, G, G, matrix(t); induced=false)
    end
    for n in (1, 2, -1)
      t = hom(T, T, _matrix(reshape([n], 1, 1)))
      @test_throws ArgumentError api.generalized_jacobian_morphism(G, G, t, jzero)
    end
    unchecked = api.generalized_jacobian_morphism(G, G, identity(T), jzero; check=false)
    @test unchecked.is_induced === false
    compatible = api.generalized_jacobian_morphism(G, G, identity(T), identity(J))
    _check_map(api, compatible, G, G, identity_matrix(ZZ, 1); induced=false)
  end
end

function _induced(api)
  f = _square(api)
  (; G, H, CC) = f
  for correspondence in (CC, api.correspondence(CC))
    @testset "Square graph: $(nameof(typeof(correspondence)))" begin
      phi = api.induced_hom(G, H, correspondence)
      _check_map(api, phi, G, H, _matrix([2 0; 0 1; 0 1]); induced=true)
      @test api.correspondence(api.jacobian_part(phi)) == api.correspondence(CC)
    end
  end
  reverse = api.induced_hom(H, G, transpose(CC))
  _check_map(api, reverse, H, G, _matrix([1 0 0; 0 1 1]); induced=true)

  @testset "Signed and cancelled correspondences" begin
    for n in (-2, 0, 3)
      phi = api.induced_hom(G, H, n * CC)
      _check_map(api, phi, G, H, n * _matrix([2 0; 0 1; 0 1]); induced=true)
      P = G(api.torus(G)(2, 3, 5), api.jacobian(G)(f.E))
      _check_point(api, phi(P), H, api.torus(H)(QQBar(4)^n, QQBar(15)^n), n * f.image_E)
    end
    phi = api.induced_hom(G, H, CC - CC)
    @test iszero(phi(G(api.torus(G)(2, 3, 5))))
  end
end

function _validation(api)
  f = _square(api)
  other = _square(api)
  @testset "Checked general maps reject wrong input parents" begin
    t = hom(api.torus(f.G), api.torus(f.H), _matrix([2 0; 0 1; 0 1]))
    j = api.jacobian_hom(api.jacobian(f.G), api.jacobian(f.H), f.CC)
    phi = api.generalized_jacobian_morphism(f.G, f.H, t, j)
    for input in (zero(other.G), one(api.torus(other.G)), zero(api.jacobian(other.G)),
      zero(f.H), one(api.torus(f.H)), zero(api.jacobian(f.H)))
      @test_throws REJECTION phi(input)
    end
  end
  @testset "Correspondence endpoints, including empty support" begin
    for CC in (f.CC, api.correspondence(f.CC), api.trivial_correspondence(f.C, f.D))
      @test_throws REJECTION api.induced_hom(other.G, f.H, CC)
      @test_throws REJECTION api.induced_hom(f.G, other.H, CC)
    end
  end

  @testset "Missing inverse image of a target puncture" begin
    s, t = _line(api), _line(api)
    C, D = s.C, t.C
    G = _decorate(api, C, [C(0, 0), C(1, 1, 0)])
    H = _decorate(api, D, [D(0, 0), D(1, 1), D(1, 1, 0)])
    CC = _span(api, identity(C), _map(api, C, D, (s.x^2, s.x^2)))
    @test !api.is_correspondence_of_PC(CC)
    @test_throws ArgumentError api.induced_hom(G, H, CC)
    @test_throws ArgumentError api.induced_hom(G, H, api.correspondence(CC))
  end

  @testset "Marks are not required for a generalized Jacobian map" begin
    s, t = _line(api), _line(api)
    C, D = s.C, t.C
    G = _decorate(api, C, [C(0, 0), C(1, 1, 0)]; marks=api.GeometricPoint[C(2, 2)])
    H = _decorate(api, D, [D(0, 0), D(1, 1, 0)]; marks=api.GeometricPoint[D(3, 3)])
    CC = _span(api, identity(C), _map(api, C, D, (s.x, s.x)))
    @test api.is_correspondence_of_PC(CC)
    @test !api.is_correspondence_of_MC(CC)
    phi = api.induced_hom(G, H, CC)
    @test phi.is_induced
    @test matrix(api.torus_part(phi)) == identity_matrix(ZZ, 1)
  end
end

function _points(api)
  f = _square(api)
  (; G, H, E, image_E) = f
  phi = api.induced_hom(G, H, f.CC)
  t = api.torus(G)(2, 3, 5)
  for representation in (:points, :ideal, :both)
    @testset "Divisor stored as $representation" begin
      D = f.C(2, 2) - f.C(3, 3)
      if representation == :ideal
        D = api.geometric_point_divisor(f.C, divisor(D))
      elseif representation == :both
        api.assure_has_ideal_divisor(D)
      end
      P = G(t, api.jacobian(G)(D))
      _check_point(api, phi(P), H, api.torus(H)(4, 15), image_E)
      @test api.action_on_points(phi, P) == phi(P)
      @test divisor(api.jacobian_part(P)) == E
      @test api.torus_part(P) == t
    end
  end

  @testset "Coercions retain the chosen divisor representative" begin
    Q = api.jacobian(G)(E)
    _check_point(api, phi(t), H, api.torus(H)(4, 15), api.trivial_divisor(f.D))
    _check_point(api, phi(Q), H, one(api.torus(H)), image_E)
    @test phi(t) == phi(G(t))
    @test phi(Q) == phi(G(Q))
  end

  @testset "Additivity and integer multiples" begin
    P = G(t, api.jacobian(G)(E))
    Q = G(api.torus(G)(7, 11, 13))
    @test iszero(phi(zero(G)))
    @test phi(P + Q) == phi(P) + phi(Q)
    @test phi(-P) == -phi(P)
    for n in (-2, 0, 3)
      @test phi(n * P) == n * phi(P)
    end
  end

  @testset "Wrong input parent is rejected" begin
    other = _square(api)
    for input in (zero(other.G), one(api.torus(other.G)), zero(api.jacobian(other.G)))
      @test_throws REJECTION phi(input)
    end
  end

  @testset "Transpose pulls back divisors with all preimages" begin
    psi = api.induced_hom(H, G, transpose(f.CC))
    D = _div(api, f.C, [(1, f.C(2, 2)), (1, f.C(-2, -2)),
      (-1, f.C(3, 3)), (-1, f.C(-3, -3))])
    P = H(api.torus(H)(2, 3), api.jacobian(H)(image_E))
    _check_point(api, psi(P), G, api.torus(G)(2, 3, 3), D)
    @test phi(psi(P)) == 2 * P
  end
end

function _quotient(api)
  f = _square(api)
  (; G, H, E, image_E) = f
  phi = api.induced_hom(G, H, f.CC)
  psi = api.induced_hom(H, G, transpose(f.CC))
  # h=(x-2)/(x-3). Its ratios at 0,1,-1 relative to infinity
  # are 2/3,1/2,3/4. The convention is (ev(h), div(h)) = 0.
  h = (f.s.x - 2) // (f.s.x - 3)
  @test divisor(h) == divisor(E)
  zero_rep = G(api.torus(G)(2//3, 1//2, 3//4), api.jacobian(G)(E))
  @test iszero(zero_rep)
  image_zero = phi(zero_rep)
  _check_point(api, image_zero, H, api.torus(H)(4//9, 3//8), image_E)
  @test iszero(image_zero)
  @test iszero(psi(image_zero))

  P = G(api.torus(G)(2, 3, 5))
  @test P + zero_rep == P
  @test phi(P + zero_rep) == phi(P)
  @test phi(zero_rep) == phi(zero(G))
  # A principal ordinary Jacobian divisor is generally nonzero in G.
  principal_lift = G(api.jacobian(G)(E))
  @test iszero(api.jacobian_part(principal_lift))
  @test !iszero(principal_lift)
  @test !iszero(phi(principal_lift))
  @test phi(principal_lift) == H(api.torus(H)(9//4, 8//3))
end

function _elliptic(api, ::Val{:tests})
  f = _elliptic(api)
  (; C, G, J, T, A, B, x, y) = f
  negation = _map(api, C, C, (x, -y))
  idCC = _span(api, identity(C), identity(C))
  negCC = _span(api, identity(C), negation)
  phi = api.induced_hom(G, G, negCC)
  _check_map(api, phi, G, G, identity_matrix(ZZ, 1); induced=true)
  E = A - B
  @test !iszero(J(E))
  @test iszero(3 * J(E))
  P = G(T(2), J(E))
  _check_point(api, phi(P), G, T(2), -E)
  @test api.jacobian_part(phi(P)) == -api.jacobian_part(P)
  @test phi(phi(P)) == P
  @test phi(P) != -P  # Negation fixes the punctures, hence acts as +1 on T.

  sum_phi = api.induced_hom(G, G, idCC + negCC)
  _check_map(api, sum_phi, G, G, _matrix(reshape([2], 1, 1)); induced=true)
  _check_point(api, sum_phi(P), G, T(4), api.trivial_divisor(C))

  # (y-2)/(y+2) is regular and nonzero at both punctures.
  h = (y - 2) // (y + 2)
  Dh = api.geometric_point_divisor(C, divisor(h))
  zero_rep = G(T(-1), J(Dh))
  @test iszero(zero_rep)
  @test iszero(phi(zero_rep))
  @test phi(P + zero_rep) == phi(P)
end

function _identity_zero(api)
  f = _square(api)
  @testset "Identity retains both representatives" begin
    phi = identity(f.G)
    _check_map(api, phi, f.G, f.G, identity_matrix(ZZ, 3); induced=true)
    P = f.G(api.torus(f.G)(2, 3, 5), api.jacobian(f.G)(f.E))
    _check_point(api, phi(P), f.G, api.torus(f.G)(2, 3, 5), f.E)
    @test phi(P) == P
  end

  @testset "Zero maps with rectangular and zero rank tori" begin
    line = _line(api)
    G0 = _decorate(api, line.C, [line.C(1, 1, 0)])
    @test G0 isa api.GeneralizedJacobian
    @test dim(api.torus(G0)) == 0
    for (G, H) in ((f.G, f.H), (G0, f.H), (f.G, G0), (G0, G0))
      phi = api.zero_map(G, H)
      _check_map(api, phi, G, H,
        zero_matrix(ZZ, dim(api.torus(G)), dim(api.torus(H))); induced=true)
      P = G(api.torus(G)(QQBarFieldElem[2 for _ in 1:dim(api.torus(G))]))
      _check_point(api, phi(P), H, one(api.torus(H)), api.trivial_divisor(api.curve(H)))
      @test iszero(phi(P))
    end
    phi = identity(G0)
    _check_map(api, phi, G0, G0, zero_matrix(ZZ, 0, 0); induced=true)
    @test iszero(phi(zero(G0)))
  end
end

function _check_structure_functions(api, phi)
  G, H = domain(phi), codomain(phi)
  funcs = api.structure_functions(phi)
  @test !isnothing(funcs)
  isnothing(funcs) && return nothing
  @test funcs isa AbstractVector
  @test length(funcs) == dim(api.torus(H))

  target_basis = api.vector_basis(dual(api.torus(H)))
  @test length(funcs) == length(target_basis)
  torus_dual = dual(api.torus_part(phi))
  jacobian_dual = dual(api.jacobian_part(phi))
  source_structure = api.extension_structure(G)
  target_structure = api.extension_structure(H)
  F = function_field(api.curve(G))

  for (i, (u, e)) in enumerate(zip(funcs, target_basis))
    @testset "Target character $i" begin
      @test parent(u) === F
      @test !iszero(u)
      iszero(u) && continue
      lhs = source_structure(torus_dual(e))
      rhs = jacobian_dual(target_structure(e))
      @test divisor(u) == divisor(divisor(lhs) - divisor(rhs))
    end
  end
  return funcs
end

function _structure_functions(api)
  f = _square(api)
  (; G, H, C, D) = f
  T, U = api.torus(G), api.torus(H)
  J, K = api.jacobian(G), api.jacobian(H)

  @testset "Checked correspondence pair stores target-character functions" begin
    t = hom(T, U, _matrix([2 0; 0 1; 0 1]))
    j = api.jacobian_hom(J, K, f.CC)
    phi = api.generalized_jacobian_morphism(G, H, t, j)
    @test !api.is_induced(phi)
    _check_structure_functions(api, phi)
  end

  @testset "Rectangular general action uses both ordered character corrections" begin
    A = _matrix([1 -2; 2 0; -1 3])
    t = hom(T, U, A)
    j = api.jacobian_hom(J, K, api.trivial_correspondence(C, D))
    phi = api.generalized_jacobian_morphism(G, H, t, j)
    _check_map(api, phi, G, H, A; induced=false)
    funcs = _check_structure_functions(api, phi)

    # Source character order is [0]-[infinity], [1]-[infinity],
    # [-1]-[infinity]. These divisors independently check the matrix columns.
    expected_divisors = (
      _div(api, C, [(1, C(0, 0)), (2, C(1, 1)),
        (-1, C(-1, -1)), (-2, C(1, 1, 0))]),
      _div(api, C, [(-2, C(0, 0)), (3, C(-1, -1)),
        (-1, C(1, 1, 0))])
    )
    if !isnothing(funcs) && length(funcs) == 2
      @test divisor(funcs[1]) == divisor(expected_divisors[1])
      @test divisor(funcs[2]) == divisor(expected_divisors[2])
    end

    P = G(T(2, 3, 5), J(f.E))
    # For h=(x-2)/(x-3), ev(h)=(2/3,1/2,3/4). Thus P is represented
    # by the pure torus point (3,6,20/3). Applying the two monomials in A
    # gives (81/5,8000/243), independently of the stored functions.
    expected = U(QQBar(81) / 5, QQBar(8000) / 243)
    _check_point(api, phi(P), H, expected, api.trivial_divisor(D))
    @test phi(P) == H(expected)
    _check_point(api, phi(T(2, 3, 5)), H,
      U(QQBar(18) / 5, QQBar(125) / 4), api.trivial_divisor(D))

    if !isnothing(funcs) && length(funcs) == 2
      # Principal functions are only determined up to a nonzero constant.
      scaled = copy(funcs)
      scaled[1] = 2 * scaled[1]
      scaled[2] = -3 * scaled[2]
      phi.functions = scaled
      _check_structure_functions(api, phi)
      _check_point(api, phi(P), H, expected, api.trivial_divisor(D))
      phi.functions = funcs
    end

    unchecked = api.generalized_jacobian_morphism(G, H, t, j; check=false)
    @test isnothing(api.structure_functions(unchecked))
    @test !api.is_induced(unchecked)
    for input in (P, zero(G), one(T), zero(J))
      @test_throws UNSUPPORTED unchecked(input)
    end
    if !isnothing(funcs)
      unchecked.functions = copy(funcs)
      _check_point(api, unchecked(P), H, expected, api.trivial_divisor(D))
    end
  end

  @testset "Induced maps act without stored structure functions" begin
    phi = api.induced_hom(G, H, f.CC)
    @test api.is_induced(phi)
    @test isnothing(api.structure_functions(phi))
    P = G(T(2, 3, 5), J(f.E))
    _check_point(api, phi(P), H, U(4, 15), f.image_E)
  end
end

function _general_rank_zero(api)
  f = _square(api)
  line = _line(api)
  G0 = _decorate(api, line.C, [line.C(1, 1, 0)])
  @test dim(api.torus(G0)) == 0

  for (G, H) in ((G0, G0), (G0, f.H), (f.G, G0))
    r, s = dim(api.torus(G)), dim(api.torus(H))
    @testset "General zero pair with torus ranks $r -> $s" begin
      C, D = api.curve(G), api.curve(H)
      T, U = api.torus(G), api.torus(H)
      J, K = api.jacobian(G), api.jacobian(H)
      A = zero_matrix(ZZ, r, s)
      t = hom(T, U, A)
      j = api.jacobian_hom(J, K, api.trivial_correspondence(C, D))
      phi = api.generalized_jacobian_morphism(G, H, t, j)
      _check_map(api, phi, G, H, A; induced=false)
      funcs = _check_structure_functions(api, phi)
      if s == 0 && !isnothing(funcs)
        @test isempty(funcs) # A checked empty list is different from nothing.
      end

      E = C(2, 2) - C(3, 3)
      torus_point = T(QQBarFieldElem[2 + i for i in 1:r])
      P = G(torus_point, J(E))
      for input in (P, zero(G), torus_point, J(E))
        _check_point(api, phi(input), H, one(U), api.trivial_divisor(D))
        @test iszero(phi(input))
      end

      unchecked = api.generalized_jacobian_morphism(G, H, t, j; check=false)
      @test isnothing(api.structure_functions(unchecked))
      @test_throws UNSUPPORTED unchecked(P)
      @test_throws UNSUPPORTED unchecked(zero(G))
      if !isnothing(funcs)
        unchecked.functions = copy(funcs)
        _check_point(api, unchecked(P), H, one(U), api.trivial_divisor(D))
      end
    end
  end
end

function _generic_rational_fixture(api)
  f = _line(api)
  C = f.C
  O, I = C(0, 0), C(1, 1, 0)
  G = _decorate(api, C, [O, I])
  J, T = api.jacobian(G), api.torus(G)
  A, B = C(-1, -1), C(2, 2)
  D = A - B
  P = G(T(3), J(D))
  Z = G(T(-1//2), J(D))
  return merge(f, (; G, J, T, O, I, A, B, D, P, Z))
end

function _non_induced(api)
  f = _generic_rational_fixture(api)
  (; C, G, J, T, A, B, D, P, Z, x) = f

  # For h=(x+1)/(x-2), div(h)=D and h(0)/h(infinity)=-1/2.
  # Thus (3,D) represents 3/(-1/2)=-6 in this copy of G_m.
  h = (x + 1) // (x - 2)
  @test divisor(h) == divisor(D)
  @test iszero(Z)
  @test !iszero(P)
  @test P == G(T(-6))

  @testset "Checked identity acts on every divisor representation" begin
    phi = api.generalized_jacobian_morphism(G, G, identity(T), identity(J))
    @test !api.is_induced(phi)
    for representation in (:points, :ideal, :both)
      @testset "$representation" begin
        E = _div(api, C, [(1, A), (-1, B)])
        if representation === :ideal
          E = api.geometric_point_divisor(C, divisor(E))
        elseif representation === :both
          api.assure_has_ideal_divisor(E)
        end
        @test isnothing(E.support_and_coeff) == (representation === :ideal)
        @test isnothing(E.ideal_divisor) == (representation === :points)
        input = G(T(3), J(E))
        output = phi(input)
        @test output isa api.GeneralizedJacobianPoint
        @test parent(output) === G
        @test parent(api.torus_part(output)) === T
        @test parent(api.jacobian_part(output)) === J
        @test output == input
        @test output == G(T(-6))
        @test divisor(api.jacobian_part(input)) == D
        @test api.torus_part(input) == T(3)
      end
    end
    @test api.action_on_points(phi, P) == P
    @test phi(T(5)) == G(T(5))
    @test phi(J(D)) == G(T(-2))
    @test phi(zero(G)) == zero(G)
    @test iszero(phi(Z))
    @test phi(P + Z) == phi(P)
  end

  @testset "An empty correspondence still needs its correction functions" begin
    jzero = api.jacobian_hom(J, J, api.trivial_correspondence(C, C))
    for n in (-2, 0, 1, 3)
      @testset "Torus exponent $n" begin
        t = hom(T, T, matrix(ZZ, 1, 1, [n]))
        phi = api.generalized_jacobian_morphism(G, G, t, jzero)
        @test !api.is_induced(phi)
        output = phi(P)
        # This expectation uses the independent rational quotient coordinate;
        # it is not obtained by evaluating the implementation's witnesses.
        _check_point(api, output, G, T(QQBar(-6)^n), api.trivial_divisor(C))
        @test output == G(T(QQBar(-6)^n))
        @test phi(T(5)) == G(T(QQBar(5)^n))
        @test phi(J(D)) == G(T(QQBar(-2)^n))
        @test phi(zero(G)) == zero(G)
        @test iszero(phi(Z))
        @test phi(P + Z) == output
      end
    end
  end
end

function _generic_moving(api)
  f = _generic_rational_fixture(api)
  (; C, G, J, T, O, I, D, P, Z, x) = f
  translation = _map(api, C, C, (x + 1, x + 1))
  shifted = _span(api, identity(C), translation)
  @test !api.is_correspondence_of_PC(shifted)
  j = api.jacobian_hom(J, J, shifted)
  phi = api.generalized_jacobian_morphism(G, G, identity(T), j)
  @test !api.is_induced(phi)

  @testset "Correction with a representative already away from the extra point" begin
    E = C(1, 1) - C(2, 2)
    input = G(T(3), J(E))
    # u=x/(x+1), up to a constant: u(-E)=4/3. The image
    # divisor is [2]-[3], so the result represents 4/(2/3)=6.
    output = phi(input)
    @test parent(output) === G
    @test output == G(T(4), J(C(2, 2) - C(3, 3)))
    @test input == G(T(6))
    @test output == G(T(6))
  end

  @testset "Moving away from an inverse image of a target puncture" begin
    @test C(-1, -1) in D
    @test translation(C(-1, -1)) == O
    output = phi(P)
    @test parent(output) === G
    @test output == G(T(-6))
    @test output == P
    image_D = divisor(api.jacobian_part(output))
    @test !(O in image_D)
    @test !(I in image_D)
    @test iszero(phi(Z))
    @test phi(P + Z) == output
    @test phi(-P) == -output
    @test phi(2 * P) == 2 * output
    @test phi(P + G(T(5))) == output + G(T(5))
    @test phi(zero(G)) == zero(G)
    @test divisor(api.jacobian_part(P)) == D
    @test api.torus_part(P) == T(3)
  end

  @testset "Repeated forbidden points do not hide later components" begin
    diagonal = _span(api, identity(C), identity(C))
    # The first component supplies 0 and infinity, already in the punctures.
    # The second contributes -1. Stopping at the first duplicate omits -1
    # and makes the correction function undefined on the input divisor.
    for (n, shifted_weight) in ((2, 1), (-1, -2))
      @testset "Torus exponent $n, translation coefficient $shifted_weight" begin
        CC = api.correspondence(
          Tuple{Int, api.IrreducibleCorrespondence}[(1, diagonal), (shifted_weight, shifted)],
          C, C
        )
        @test api.functions(first(api.support(CC))) == (identity(C), identity(C))
        @test !api.is_correspondence_of_PC(CC)
        t = hom(T, T, matrix(ZZ, 1, 1, [n]))
        combined = api.generalized_jacobian_morphism(G, G, t,
          api.jacobian_hom(J, J, CC))
        @test !api.is_induced(combined)
        output = combined(P)
        @test parent(output) === G
        @test output == G(T(QQBar(-6)^n))
        image_D = divisor(api.jacobian_part(output))
        @test !(O in image_D)
        @test !(I in image_D)
        @test iszero(combined(Z))
        @test combined(P + Z) == output
        @test combined(G(T(5))) == G(T(QQBar(5)^n))
        @test combined(zero(G)) == zero(G)
      end
    end
  end
end

function _general_elliptic(api)
  @testset "Nonconstant correction on a three-torsion extension" begin
    fixture = _elliptic(api; torsion_puncture=true)
    (; C, G, J, T, A, B, O, x, y) = fixture
    R, U, V = C(-1, 0), C(2, 3), C(2, -3)
    D = _div(api, C, [(1, B), (-1, R)])
    E = _div(api, C, [(1, U), (-1, V)])
    P, Q = G(T(2), J(D)), G(T(3), J(E))
    empty_divisor = api.trivial_divisor(C)
    jzero = api.jacobian_hom(J, J, api.trivial_correspondence(C, C))

    # div(y-1) = 3(A-O). Its evaluations on D and E are 2 and -1/2.
    @test divisor(y - 1) == divisor(3 * (A - O))
    @test evaluate(y - 1, D) == QQBar(2)
    @test evaluate(y - 1, E) == QQBar(-1//2)

    # h has neither zeros nor poles at A or O, and h(A)/h(O) = -2.
    # Hence Z = (ev(h), div(h)) is a nontrivial representative of zero.
    h = (x - 2) // (x + 1)
    Dh = _div(api, C, [(1, U), (1, V), (-2, R)])
    @test divisor(h) == divisor(Dh)
    @test evaluate(h, A) / evaluate(h, O) == QQBar(-2)
    Z = G(T(-2), J(Dh))
    @test iszero(Z)
    @test P + Z == P

    for (n, expected) in ((3, QQBar(4)), (-3, QQBar(1//4)), (0, QQBar(1)))
      @testset "Torus exponent $n, zero Jacobian component" begin
        t = hom(T, T, _matrix(reshape([n], 1, 1)))
        phi = api.generalized_jacobian_morphism(G, G, t, jzero)
        @test !api.is_induced(phi)
        funcs = api.structure_functions(phi)
        @test funcs isa AbstractVector
        @test length(funcs) == 1
        u = only(funcs)
        @test parent(u) === function_field(C)
        # Verify the defining divisor, not a particular scalar normalization.
        @test divisor(u) == divisor(n * (A - O))
        @test evaluate(u, D) == QQBar(2)^(n ÷ 3)

        image_P = phi(P)
        _check_point(api, image_P, G, T(expected), empty_divisor)
        @test image_P == G(T(expected))
        @test iszero(phi(zero(G)))
        @test iszero(phi(Z))
        @test phi(P + Z) == image_P
        @test phi(-P) == -image_P
        @test phi(2 * P) == 2 * image_P

        image_Q = phi(Q)
        expected_Q = QQBar(3)^n / QQBar(-1//2)^(n ÷ 3)
        _check_point(api, image_Q, G, T(expected_Q), empty_divisor)
        @test phi(P + Q) == image_P + image_Q
        @test phi(T(2)) == G(T(QQBar(2)^n))
      end
    end
  end

  @testset "Checked general action agrees with induced elliptic negation" begin
    fixture = _elliptic(api)
    (; C, G, J, T, A, B, x, y) = fixture
    negation = _map(api, C, C, (x, -y))
    CC = _span(api, identity(C), negation)
    induced = api.induced_hom(G, G, CC)
    checked = api.generalized_jacobian_morphism(
      G, G, identity(T), api.jacobian_hom(J, J, CC)
    )
    @test api.is_induced(induced)
    @test !api.is_induced(checked)
    @test length(api.structure_functions(checked)) == 1

    D = _div(api, C, [(1, A), (-1, B)])
    P = G(T(2), J(D))
    image = checked(P)
    @test image == induced(P)
    @test api.torus_part(image) == T(2)
    @test api.jacobian_part(image) == -J(D)
    @test checked(image) == P
    @test checked(P + G(T(3))) == image + checked(G(T(3)))
    @test checked(-P) == -image
  end
end

function _moving_representatives(api)
  f = _line(api)
  C = f.C
  O, A = C(1, 1, 0), C(0, 0)
  G = _decorate(api, C, [A, O])
  J, T = api.jacobian(G), api.torus(G)
  R, Q = C(-1, -1), C(2, 2)
  D = R - Q
  S1 = api.GeometricPoint[A, O]
  S2 = api.GeometricPoint[A, O, R, Q]
  xi = J(D)
  P = G(T(3), xi)

  @testset "Moving a Jacobian representative returns principal data" begin
    moved, a = api.move_away_with_data(xi, S1, S2)
    @test parent(moved) === J
    @test parent(a) === f.F
    @test !iszero(a)
    @test divisor(moved) == D + api.geometric_point_divisor(C, divisor(a))
    @test all(Q -> !(Q in divisor(moved)), S2)
    @test all(Q -> !iszero(api.evaluate(a, Q)), S1)
    @test moved == xi
    moved_without_data = api.move_away(xi, S1, S2)
    @test parent(moved_without_data) === J
    @test moved_without_data == xi
    @test all(Q -> !(Q in divisor(moved_without_data)), S2)
    @test divisor(xi) == D
  end

  @testset "Moving also updates the torus coordinate" begin
    moved, a = api.move_away_with_data(P, S1, S2)
    @test parent(moved) === G
    @test parent(a) === f.F
    @test !iszero(a)
    @test divisor(api.jacobian_part(moved)) ==
      D + api.geometric_point_divisor(C, divisor(a))
    @test all(Q -> !(Q in divisor(api.jacobian_part(moved))), S2)
    ratio = api.evaluate(a, A) / api.evaluate(a, O)
    @test !iszero(ratio)
    @test api.torus_part(moved) == T(3 * ratio)
    # (x+1)/(x-2) has divisor D and ratio -1/2 at A,O.
    @test moved == G(T(-6))
    @test moved == P
    moved_without_data = api.move_away(P, S1, S2)
    @test parent(moved_without_data) === G
    @test moved_without_data == P
    @test all(Q -> !(Q in divisor(api.jacobian_part(moved_without_data))), S2)
    @test divisor(api.jacobian_part(P)) == D
    @test api.torus_part(P) == T(3)
  end
end

function _display(api)
  f = _square(api)
  phi = api.induced_hom(f.G, f.H, f.CC)
  for render in (show, (io, x) -> show(io, MIME"text/plain"(), x))
    io = IOBuffer()
    render(io, phi)
    text = lowercase(String(take!(io)))
    @test occursin("morphism", text)
    @test occursin("generalized jacobian", text)
  end
end

function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  all(group -> group in GROUPS, selected) || throw(ArgumentError("Unknown test group"))
  @testset verbose=verbose "GenJacHom" begin
    for group in selected
      @testset "$group" begin
        if group == :elliptic
          _elliptic(api, Val(:tests))
        else
          getfield(@__MODULE__, Symbol("_", group))(api)
        end
      end
    end
  end
end

end # module
