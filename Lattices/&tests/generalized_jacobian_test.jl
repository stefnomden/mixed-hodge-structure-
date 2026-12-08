# Regression tests for GeneralizedJacobian.jl; indentation is two spaces.
# Load the implementation first, then:
#   include(raw"/Users/stefnomden/period_relations/Lattices/&tests/generalized_jacobian_test.jl")
#   GeneralizedJacobianTests.runtests(Main)
#
# The suite installs no replacement implementation methods. Punctures and marks
# belong to the defining curve; its setter rejects repeated places.
# Distinct normalization branches remain distinct.
# They use the convention (evaluation_ratios(f), divisor(f)) = 0.
# Principal witnesses are compared via divisors, not by their scalar factor.
# Run selected groups with runtests(Main; groups=(:quotient, :branches)).
# GeometricPointDivisor.jl must be loaded with the implementation. A Jacobian
# representative is a geometric-point divisor, whereas divisor(f) for a
# function f remains a raw Hecke divisor. Witness comparisons unwrap explicitly.

module GeneralizedJacobianTests

using Hecke
using Test

const GROUPS = (:bindings, :constructors, :validation, :points, :support,
  :representations, :arithmetic, :zero_data, :quotient, :structure,
  :branches, :infinity, :display)
const REJECTION = Union{ArgumentError, AssertionError}

function _field(eq)
  K, x = rational_function_field(QQBar, :gj_test_x; cached=false)
  _, Y = polynomial_ring(K, :gj_test_Y; cached=false)
  F, y = function_field(eq(x, Y), :gj_test_y; cached=false)
  return F, F(x), y
end

function _elliptic(api; punctured=false)
  F, x, y = _field((x, y) -> y^2 - x^3 - 1)
  C = api.punctured_marked_curve(F)
  A, B = C(-1, 0), C(2, 3)
  if punctured
    api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[A, B])
    A, B = api.punctures(C)
  end
  J = api.jacobian(C)
  R, S = C(0, 1), C(0, -1)
  puncts = api.GeometricPoint[A, B]
  D0 = api.geometric_divisor(R) - api.geometric_divisor(S)
  h = y + 2
  Dh = api.geometric_point_divisor(C, divisor(h))
  return (; F, x, y, C, J, A, B, R, S, puncts, D0, h, Dh)
end

function _extension_for_curve(api, C)
  # The public generalized_jacobian(C) factory has its own constructor tests.
  # Build a valid object through its actual low-level constructor here, so a
  # factory regression does not hide point, cache, torus, and quotient bugs.
  ps = api.punctures(C)
  @assert !isempty(ps)
  divisors = api.GeometricPointDivisor[
    api.geometric_divisor(P) - api.geometric_divisor(ps[end]) for P in ps[1:end-1]
  ]
  L = api.divisor_lattice(C, divisors; check=false)
  return api.GeneralizedJacobian(api.jacobian(C), api.dual(L))
end

function _generalized(api)
  f = _elliptic(api; punctured=true)
  G = _extension_for_curve(api, f.C)
  # Use the core owned by G: jacobian(C) is not required to be cached yet.
  return merge(f, (; G, J=api.jacobian(G), T=api.torus(G)))
end

_raw(D) = divisor(D)

function _known_puncture_divisor(api, G)
  return api.geometric_point_divisor(api.curve(G),
    Tuple{Int,api.GeometricPoint}[(1, P) for P in api.punctures(G)])
end

function _prepare_puncture_cache(api, G)
  # Explicit fixture state for tests of checked point construction. Cache
  # construction itself is tested separately, starting from an empty cache.
  # This isolates support validation from a broken puncture-cache builder.
  G.puncture_divisor = _known_puncture_divisor(api, G)
  return G
end

function _components(api, P, G, t, D)
  @test P isa api.GeneralizedJacobianPoint
  @test Hecke.parent(P) === G
  @test Hecke.function_field(P) === Hecke.function_field(G)
  @test api.torus_part(P) == t
  @test divisor(api.jacobian_part(P)) isa api.GeometricPointDivisor
  @test parent(divisor(api.jacobian_part(P))) === api.curve(G)
  @test divisor(api.jacobian_part(P)) == D
  @test Hecke.parent(api.torus_part(P)) === api.torus(G)
  @test Hecke.parent(api.jacobian_part(P)) === api.jacobian(G)
  @test P[1] === api.torus_part(P)
  @test P[2] === api.jacobian_part(P)
end

function _witness(api, P, expected; principal)
  result = api.iszero_with_data(P)
  @test result isa Tuple && length(result) == 2
  if result isa Tuple && length(result) == 2
    flag, f = result
    @test flag === expected
    if principal
      @test f isa Hecke.AbstractAlgebra.Generic.FunctionFieldElem
      if f isa Hecke.AbstractAlgebra.Generic.FunctionFieldElem
        @test Hecke.parent(f) === function_field(Hecke.parent(P))
        @test !iszero(f)
        @test divisor(f) == _raw(divisor(api.jacobian_part(P)))
      end
    else
      @test f === nothing
    end
  end
  @test Base.iszero(P) === expected
  return result
end

function _bindings(api)
  @test api.parent === Hecke.parent
  @test api.iszero === Base.iszero
  @test api.divisor === Hecke.divisor
end

function _constructors(api)
  f = _elliptic(api)
  (; F, C) = f
  @testset "No punctures" begin
    @test isempty(api.punctures(C))
    G = api.generalized_jacobian(C)
    @test G isa api.GeneralizedJacobian
    @test api.curve(G) === C
    @test function_field(G) === F
    @test dim(G) == 1
  end

  @testset "One puncture has zero toric rank" begin
    one_point = _elliptic(api)
    C1 = one_point.C
    api.set_punctures_and_marks!(C1; punctures=api.GeometricPoint[one_point.A])
    G = api.generalized_jacobian(C1)
    @test G isa Union{api.Jacobian, api.GeneralizedJacobian}
    @test api.curve(G) === C1
    @test function_field(G) === one_point.F
    @test dim(G) == 1
    @test iszero(zero(G))
    if G isa api.GeneralizedJacobian
      @test dim(api.torus(G)) == 0
      @test rank(api.dual(api.torus(G))) == 0
      @test function_field(api.torus(G)) === one_point.F
      @test api.punctures(G) === api.punctures(C1)
      @test parent(only(api.punctures(G))) === C1
      @test coordinates(only(api.punctures(G))) == coordinates(one_point.A)
      @test basis(api.dual(api.torus(G))) isa Vector{api.GeometricPointDivisor}
    end
  end

  for count in (2, 3)
    @testset "$count punctures" begin
      fixture = _elliptic(api)
      curve_with_punctures = fixture.C
      ps = count == 2 ? fixture.puncts :
        api.GeometricPoint[fixture.A, fixture.B, curve_with_punctures(2, -3)]
      marked_points = api.GeometricPoint[fixture.R, fixture.S]
      api.set_punctures_and_marks!(curve_with_punctures;
        punctures=ps, marks=marked_points)
      decorated = curve_with_punctures
      G = api.generalized_jacobian(decorated)
      J = api.jacobian(G)
      T = api.torus(G)
      L = api.dual(T)
      @test G isa api.GeneralizedJacobian
      @test api.abelian_core(G) === J
      @test api.curve(G) === api.curve(J) === decorated
      @test function_field(G) === fixture.F
      @test api.plane_equation(api.curve(G)) === api.plane_equation(curve_with_punctures)
      @test coordinates.(api.punctures(G)) == coordinates.(ps)
      @test api.punctures(G) === api.punctures(decorated)
      @test all(parent(P) === decorated for P in api.punctures(G))
      @test coordinates.(api.marks(decorated)) == coordinates.(marked_points)
      @test dim(T) == rank(L) == length(ps) - 1
      @test dim(G) == 1 + length(ps) - 1
      @test function_field(T) === function_field(L) === fixture.F
      @test all(degree(D) == 0 for D in basis(L))
      @test all(D isa api.GeometricPointDivisor for D in basis(L))
      @test api.curve(L) === decorated
      @test all(parent(D) === decorated for D in basis(L))
      actual_ps = api.punctures(G)
      @test basis(L) == [api.geometric_divisor(P) - api.geometric_divisor(actual_ps[end])
        for P in actual_ps[1:end-1]]
      @test all(!iszero(D) for D in basis(L))
    end
  end

  @testset "Curve constructed from a polynomial" begin
    eq = api.plane_equation(C)
    CP = api.punctured_marked_curve(eq)
    ps = api.GeometricPoint[CP(-1, 0), CP(2, 3)]
    api.set_punctures_and_marks!(CP; punctures=ps)
    GP = api.generalized_jacobian(CP)
    @test GP isa api.GeneralizedJacobian
    @test api.curve(GP) === CP
    @test api.plane_equation(api.curve(GP)) === eq
    @test function_field(GP) === function_field(CP)
    @test coordinates.(api.punctures(GP)) == coordinates.(ps)
    @test all(parent(P) === CP for P in api.punctures(GP))
    @test dim(GP) == 2
  end

end

function _validation(api)
  f, other = _elliptic(api), _elliptic(api)
  @test f.F !== other.F
  @testset "Points belong to the exact defining curve" begin
    @test_throws REJECTION api.set_punctures_and_marks!(f.C; punctures=api.GeometricPoint[other.A])
    @test_throws REJECTION api.set_punctures_and_marks!(f.C; marks=api.GeometricPoint[other.A])
    @test_throws REJECTION api.set_punctures_and_marks!(f.C; punctures=api.GeometricPoint[f.A, other.B])
    @test_throws REJECTION api.set_punctures_and_marks!(f.C; marks=api.GeometricPoint[f.R, other.S])
    same_field_curve = api.punctured_marked_curve(f.F)
    @test function_field(same_field_curve) === f.F
    @test_throws REJECTION api.set_punctures_and_marks!(f.C;
      punctures=api.GeometricPoint[same_field_curve(-1, 0)])
    @test_throws REJECTION api.set_punctures_and_marks!(f.C;
      marks=api.GeometricPoint[same_field_curve(0, 1)])
  end
  @testset "Repeated punctures and marks are rejected" begin
    for ps in (api.GeometricPoint[f.A, f.A],
      api.GeometricPoint[f.A, f.C(-2, 0, 2)],
      api.GeometricPoint[f.A, f.B, f.A])
      @test_throws REJECTION api.set_punctures_and_marks!(f.C; punctures=ps)
      @test_throws REJECTION api.set_punctures_and_marks!(f.C; marks=ps)
    end
  end
  @testset "Punctures and marks are disjoint" begin
    for Q in (f.A, f.C(-2, 0, 2))
      @test_throws REJECTION api.set_punctures_and_marks!(f.C;
        punctures=f.puncts, marks=api.GeometricPoint[Q])
    end
    C = f.C
    api.set_punctures_and_marks!(C; punctures=f.puncts,
      marks=api.GeometricPoint[f.R, f.S])
    @test coordinates.(api.punctures(C)) == coordinates.(f.puncts)
    @test coordinates.(api.marks(C)) == coordinates.([f.R, f.S])
    @test all(parent(P) === C for P in api.punctures(C))
    @test all(parent(P) === C for P in api.marks(C))
  end
end

function _points(api)
  f = _generalized(api)
  _prepare_puncture_cache(api, f.G)
  (; G, J, T, D0, F) = f
  t, E = T(QQBarFieldElem[3]), J(D0)
  @testset "Checked constructors" begin
    for (label, make_point) in (("named constructor", () -> api.generalized_jacobian_point(G, t, E)),
      ("callable parent", () -> G(t, E)))
      @testset "$label" begin
        P = make_point()
        _components(api, P, G, t, D0)
        @test_throws BoundsError P[0]
        @test_throws BoundsError P[3]
      end
    end
  end
  @testset "Convenience constructors" begin
    _components(api, G(t), G, t, trivial_divisor(f.C))
    for (label, argument) in (("Jacobian point", E), ("geometric divisor", D0))
      @testset "$label" begin
        _components(api, G(argument), G, one(T), D0)
      end
    end
  end
  @testset "Unchecked still checks parents" begin
    _components(api, G(t, E; check=false), G, t, D0)
    Gother = _generalized(api).G
    Jother = api.Jacobian(f.C)
    @test Jother !== J
    @test api.curve(Jother) === f.C
    for check in (true, false)
      @test_throws REJECTION G(one(api.torus(Gother)), E; check)
      @test_throws REJECTION G(t, Jother(D0); check)
    end
    @test_throws REJECTION G(api.geometric_divisor(f.R))
    Cother = api.punctured_marked_curve(F)
    Dother = api.geometric_point_divisor(Cother, _raw(D0))
    @test_throws REJECTION G(Dother)
  end
end

function _support(api)
  @testset "Puncture divisor cache builds a geometric divisor" begin
    f = _generalized(api)
    G = f.G
    @test isnothing(G.puncture_divisor)
    Dp = api.puncture_divisor(G)
    @test Dp isa api.GeometricPointDivisor
    @test parent(Dp) === f.C
    @test Dp == api.geometric_divisor(f.A) + api.geometric_divisor(f.B)
    @test degree(Dp) == 2
    @test api.puncture_divisor(G) === Dp
    api.assure_has_puncture_divisor(G)
    @test G.puncture_divisor === Dp
  end

  f = _generalized(api)
  (; G, J, T, D0) = f
  _prepare_puncture_cache(api, G)
  Dp = G.puncture_divisor
  @testset "Signed divisors away from punctures are accepted" begin
    for (label, D) in (("zero", trivial_divisor(f.C)), ("positive difference", D0),
      ("negative difference", -D0), ("multiple", 2D0),
      ("principal", f.Dh), ("negative principal", -f.Dh))
      @testset "$label" begin
        @test iszero(gcd(lcm(_raw(D), -_raw(D)), _raw(Dp)))
        P = G(one(T), J(D))
        @test divisor(api.jacobian_part(P)) == D
      end
    end
  end
  @testset "Either sign at a puncture is rejected" begin
    DA = api.geometric_divisor(f.A) - api.geometric_divisor(f.R)
    DB = api.geometric_divisor(f.B) - api.geometric_divisor(f.S)
    for D in (DA, -DA, DB, -DB, api.geometric_divisor(f.A) - api.geometric_divisor(f.B))
      @test !iszero(gcd(lcm(_raw(D), -_raw(D)), _raw(Dp)))
      @test_throws ArgumentError G(one(T), J(D))
      @test_throws ArgumentError G(J(D))
      @test_throws ArgumentError G(D)
      # Bypassing only support validation is an explicitly supported option.
      @test G(one(T), J(D); check=false) isa api.GeneralizedJacobianPoint
    end
  end
end

function _representations(api)
  f = _generalized(api)
  (; G, J, T, C, R, S) = f
  _prepare_puncture_cache(api, G)
  for state in (:points, :ideal, :both)
    @testset "Jacobian representative cached as $state" begin
      D = api.geometric_point_divisor(C, Tuple{Int,api.GeometricPoint}[(1, R), (-1, S)])
      if state === :ideal
        D = api.geometric_point_divisor(C, _raw(D))
      elseif state === :both
        _raw(D)
      end
      E = J(D)
      P = G(T(QQBarFieldElem[3]), E; check=false)
      @test api.jacobian_part(P) === E
      @test divisor(E) === D
      @test isnothing(D.support_and_coeff) == (state === :ideal)
      @test isnothing(D.ideal_divisor) == (state === :points)
      @test E.is_principal_with_data === (nothing, nothing)

      for n in (-2, 0, 3)
        Q = n * P
        @test divisor(api.jacobian_part(Q)) isa api.GeometricPointDivisor
        @test parent(divisor(api.jacobian_part(Q))) === C
        @test _raw(divisor(api.jacobian_part(Q))) == n * _raw(f.D0)
        @test api.torus_part(Q) == T(QQBarFieldElem[QQBar(3)^n])
      end
      @test _raw(divisor(api.jacobian_part(P + P))) == 2 * _raw(f.D0)
      @test _raw(divisor(api.jacobian_part(-P))) == -_raw(f.D0)
      @test E.is_principal_with_data === (nothing, nothing)
      if state === :ideal
        @test isnothing(D.support_and_coeff)
      end

      @testset "Checked geometric-divisor constructor" begin
        Q = G(D)
        _components(api, Q, G, one(T), D)
        if state === :ideal
          @test isnothing(D.support_and_coeff)
        end
      end
    end
  end
end

function _arithmetic(api)
  f = _generalized(api)
  (; G, J, T, D0, F) = f
  # Explicitly skip support recomputation here to isolate arithmetic from the
  # checked-constructor tests. Both representatives are independently disjoint.
  P = G(T(QQBarFieldElem[3]), J(D0); check=false)
  Q = G(T(QQBarFieldElem[5]), J(2D0); check=false)
  Z = zero(G)
  @testset "Representatives and component order" begin
    _components(api, Z, G, one(T), trivial_divisor(f.C))
    _components(api, zero(P), G, one(T), trivial_divisor(f.C))
    _components(api, P + Q, G, T(QQBarFieldElem[15]), 3D0)
    _components(api, -P, G, T(QQBarFieldElem[QQBar(1) / 3]), -D0)
    _components(api, P - Q, G, T(QQBarFieldElem[QQBar(3) / 5]), -D0)
  end
  @testset "Integer action" begin
    for n in (-3, -1, 0, 1, 2, 3)
      _components(api, n * P, G, T(QQBarFieldElem[QQBar(3)^n]), n * D0)
      @test P * n == n * P
    end
    @test ZZ(-3) * P == -3 * P
    @test iszero(ZZ(0) * P)
  end
  @testset "Group laws" begin
    @test P + Z == Z + P == P
    @test P + Q == Q + P
    @test (P + Q) + P == P + (Q + P)
    @test iszero(P - P)
    @test iszero(P + (-P))
    @test -(-P) == P
    @test 2 * (P + Q) == 2 * P + 2 * Q
    @test -3 * P == -(3 * P)
    @test P != Q
    Gother = _generalized(api).G
    W = zero(Gother)
    @test Z != W
    @test_throws REJECTION P + W
    @test_throws REJECTION P - W
  end
end

function _zero_data(api)
  f = _generalized(api)
  (; G, J, T, D0) = f
  @testset "Identity and pure torus" begin
    _witness(api, zero(G), true; principal=true)
    _witness(api, G(T(QQBarFieldElem[3])), false; principal=true)
  end
  @testset "Nonprincipal component returns a pair" begin
    @test !iszero(J(D0))
    P = G(one(T), J(D0); check=false)
    @test isnothing(P[2].is_principal_with_data[1])
    _witness(api, P, false; principal=false)
    @test P[2].is_principal_with_data == (false, nothing)
    _witness(api, P, false; principal=false)
  end
  @testset "Nontrivial principal representative" begin
    P = G(T(QQBarFieldElem[QQBar(2) / 5]), J(f.Dh); check=false)
    @test !isone(P[1])
    @test !iszero(divisor(P[2]))
    _witness(api, P, true; principal=true)
    _witness(api, G(one(T), J(f.Dh); check=false), false; principal=true)
  end
end

function _quotient(api)
  f = _generalized(api)
  (; G, J, T, D0, y, Dh) = f
  @test evaluate(f.h, f.A) == 2
  @test evaluate(f.h, f.B) == 5
  P = G(T(QQBarFieldElem[3]), J(D0); check=false)
  Q = G(T(QQBarFieldElem[QQBar(6) / 5]), J(D0 + Dh); check=false)
  @test P == Q
  result = api.is_equal_with_data(P, Q)
  @test result isa Tuple && length(result) == 2
  if result isa Tuple && length(result) == 2
    @test result[1] === true
    @test divisor(result[2]) == -_raw(Dh)
  end
  @test P != G(T(QQBarFieldElem[3]), J(D0 + Dh); check=false)

  # Jacobian torsion does not imply torsion of the same order in the extension.
  k = (y - 1) / (y + 1)
  @test divisor(k) == 3 * _raw(D0)
  @test evaluate(k, f.A) / evaluate(k, f.B) == -2
  U = G(one(T), J(D0); check=false)
  @test 3U == G(T(QQBarFieldElem[-QQBar(1) / 2]))
  @test !iszero(3U)

  @testset "Two torus coordinates and pivot normalization" begin
    F, x, y = _field((x, y) -> y^2 - x^2 - 1)
    C = api.punctured_marked_curve(F)
    ps = api.GeometricPoint[C(0, 1), C(0, -1), C(3, 5, 4)]
    api.set_punctures_and_marks!(C; punctures=ps)
    H = _extension_for_curve(api, C)
    J = api.jacobian(H)
    T = api.torus(H)
    D = api.geometric_point_divisor(C, divisor(y + 2))
    r = T(QQBarFieldElem[QQBar(12) / 13, QQBar(4) / 13])
    @test dim(T) == 2
    @test iszero(H(r, J(D); check=false))
    @test H(T(QQBarFieldElem[5, 7]), J(D); check=false) ==
      H(T(QQBarFieldElem[QQBar(65) / 12, QQBar(91) / 4]))
  end
end

function _structure(api)
  f = _generalized(api)
  (; G, J, T) = f
  @test isnothing(G.structure_morphism)
  phi = api.extension_structure(G)
  @test phi isa api.MarkingMorphism
  @test api.domain(phi) === api.dual(T)
  @test api.codomain(phi) === J
  @test api.images(phi) isa Vector{api.JacobianPoint}
  @test length(api.images(phi)) == 1
  expected = api.geometric_divisor(f.A) - api.geometric_divisor(f.B)
  @test divisor(only(api.images(phi))) isa api.GeometricPointDivisor
  @test parent(divisor(only(api.images(phi)))) === f.C
  @test divisor(only(api.images(phi))) == expected
  @test api.extension_structure(G) === phi
  api.assure_has_structure(G)
  @test G.structure_morphism === phi
  L = api.domain(phi)
  for n in (-2, 0, 1, 3)
    @test divisor(phi(L(n))) == n * expected
  end

  @testset "One puncture and a rank-zero extension lattice" begin
    f0 = _elliptic(api)
    C = f0.C
    api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[f0.A])
    H = _extension_for_curve(api, C)
    J0, T0 = api.jacobian(H), api.torus(H)
    L0 = api.dual(T0)
    @test dim(T0) == rank(L0) == 0
    @test isempty(basis(L0))
    @test iszero(zero(H))
    phi0 = api.extension_structure(H)
    @test api.domain(phi0) === L0
    @test api.codomain(phi0) === J0
    @test isempty(api.images(phi0))
    @test api.extension_structure(H) === phi0
    image_zero = phi0(zero(L0))
    @test image_zero isa api.JacobianPoint
    @test parent(image_zero) === J0
    @test iszero(image_zero)
  end
end

function _branches(api)
  F, x, y = _field((x, y) -> y^2 - x^2 * (x + 1))
  C = api.punctured_marked_curve(F)
  A, B = C(0, 0; index=1), C(0, 0; index=2)
  @test coordinates(A) == coordinates(B)
  @test api.place(A) != api.place(B)
  @test api.is_singular(A) && api.is_singular(B)
  @test_throws REJECTION api.set_punctures_and_marks!(C;
    punctures=api.GeometricPoint[A, C(0, 0; index=1)])
  @test_throws REJECTION api.set_punctures_and_marks!(C;
    punctures=api.GeometricPoint[A], marks=api.GeometricPoint[C(0, 0; index=1)])
  # Equal plane coordinates can represent different normalization branches.
  @testset "Setting punctures and marks preserves both chosen branches" begin
    api.set_punctures_and_marks!(C;
      punctures=api.GeometricPoint[A], marks=api.GeometricPoint[B])
    AP, BM = only(api.punctures(C)), only(api.marks(C))
    @test parent(AP) === parent(BM) === C
    @test AP === A
    @test BM === B
    @test api.place(AP) == api.place(A)
    @test api.place(BM) == api.place(B)
    @test AP != BM
  end
  @testset "Two branches can both be punctures" begin
    api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[A, B])
    @test length(api.punctures(C)) == 2
    @test api.punctures(C)[1] === A
    @test api.punctures(C)[2] === B
    @test api.place(api.punctures(C)[1]) == api.place(A)
    @test api.place(api.punctures(C)[2]) == api.place(B)
  end

  # The setter retains the parent-correct points and their chosen branches.
  api.set_punctures_and_marks!(C;
    punctures=api.GeometricPoint[A, B], marks=api.GeometricPoint[])
  G = _extension_for_curve(api, C)
  _prepare_puncture_cache(api, G)
  J = api.jacobian(G)
  @test api.curve(G) === C
  @test api.punctures(G) == api.GeometricPoint[A, B]
  T = api.torus(G)
  h = y / x
  @test dim(T) == 1
  @test degree(api.puncture_divisor(G)) == 2
  @test Set([evaluate(h, A), evaluate(h, B)]) == Set(QQBarFieldElem[-1, 1])
  D = api.geometric_point_divisor(C, divisor(h))
  @test iszero(gcd(lcm(_raw(D), -_raw(D)), _raw(api.puncture_divisor(G))))
  @test iszero(G(T(QQBarFieldElem[-1]), J(D); check=false))
  @test !iszero(G(one(T), J(D); check=false))
  @testset "Branch support validation" begin
    @test iszero(G(T(QQBarFieldElem[-1]), J(D)))
    for Q in (A, B)
      bad = api.geometric_divisor(Q) - api.geometric_divisor(C(-1, 0))
      @test_throws ArgumentError G(bad)
      @test_throws ArgumentError G(-bad)
    end
  end
end

function _infinity(api)
  @testset "Smooth infinite puncture" begin
    F, x, y = _field((x, y) -> y^2 - x^2 - 1)
    C = api.punctured_marked_curve(F)
    A, B = C(1, 1, 0), C(0, 1)
    api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[A, B])
    A, B = api.punctures(C)
    G = _extension_for_curve(api, C)
    _prepare_puncture_cache(api, G)
    J = api.jacobian(G)
    h = (x + 1) / (x + 2)
    @test is_infinite(A)
    @test evaluate(h, A) == 1
    @test evaluate(h, B) == QQBar(1) / 2
    D = api.geometric_point_divisor(C, divisor(h))
    @test iszero(G(api.torus(G)(QQBarFieldElem[2]), J(D); check=false))
    @test iszero(G(api.torus(G)(QQBarFieldElem[2]), J(D)))
  end
  @testset "Distinct branches at singular infinity" begin
    F, x, y = _field((x, y) -> y^2 - x^4 - 1)
    C = api.punctured_marked_curve(F)
    A, B = C(0, 1, 0; index=1), C(0, 1, 0; index=2)
    @test api.is_singular(A) && is_infinite(A)
    @test api.place(A) != api.place(B)
    @testset "Setting punctures preserves infinite branches" begin
      api.set_punctures_and_marks!(C; punctures=api.GeometricPoint[A, B])
      @test api.punctures(C)[1] === A
      @test api.punctures(C)[2] === B
      @test api.place(api.punctures(C)[1]) == api.place(A)
      @test api.place(api.punctures(C)[2]) == api.place(B)
    end
    api.set_punctures_and_marks!(C;
      punctures=api.GeometricPoint[A, B], marks=api.GeometricPoint[])
    G = _extension_for_curve(api, C)
    _prepare_puncture_cache(api, G)
    J = api.jacobian(G)
    h = y / x^2
    @test Set([evaluate(h, A), evaluate(h, B)]) == Set(QQBarFieldElem[-1, 1])
    @test dim(api.torus(G)) == 1
    D = api.geometric_point_divisor(C, divisor(h))
    @test iszero(G(api.torus(G)(QQBarFieldElem[-1]), J(D); check=false))
    @test iszero(G(api.torus(G)(QQBarFieldElem[-1]), J(D)))
  end
end

function _display(api)
  f = _generalized(api)
  P = f.G(one(f.T), f.J(f.D0); check=false)
  @test P[2].is_principal_with_data === (nothing, nothing)
  old_structure, old_punctures = f.G.structure_morphism, f.G.puncture_divisor
  for (label, object) in (("variety", f.G), ("point", P))
    @testset "$label display uses its IO argument" begin
      # A temporary stream captures accidental print/println calls to stdout.
      # IOBuffer is not a supported redirect_stdout target in Julia.
      text, leaked = mktemp() do _, stream
        text = redirect_stdout(stream) do
          sprint(show, object)
        end
        flush(stream)
        seekstart(stream)
        return text, read(stream, String)
      end
      @test !isempty(strip(text))
      @test isempty(leaked)
      @test !isempty(sprint(show, MIME"text/plain"(), object))
    end
  end
  @test P[2].is_principal_with_data === (nothing, nothing)
  @test f.G.structure_morphism === old_structure
  @test f.G.puncture_divisor === old_punctures
end

"""
  runtests(api::Module=Main; groups=GROUPS, verbose=true)

Test an already-loaded implementation without adding or replacing its methods.
Each group has independent setup so one failed group does not stop the others.
"""
function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  isempty(selected) && throw(ArgumentError("Select at least one test group"))
  all(g -> g in GROUPS, selected) || throw(ArgumentError("Unknown test group"))
  return @testset verbose=verbose "GeneralizedJacobian" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__, Symbol("_", group))(api)
      end
    end
  end
end

end # module
