# Tests for PuncMarkCurMor.jl. All indentation is two spaces.
#
# Load your implementation, then:
#   include("puncmarkcurmor_test.jl")
#   PuncMarkCurMorTests.runtests(Main)
#
# Alternatively, include run_puncmarkcurmor_tests.jl in a fresh Julia session.
# Loading this file alone defines the suite; it does not execute it.
# Select groups with runtests(Main; groups=(:constructors, :preimage)).
#
# Fixtures use separate function-field parents, even for isomorphic curves.
# Checked construction is tested explicitly. Other groups use the public
# constructor with check=false so a validation bug cannot hide their tests.
# No replacement implementation methods or expected-broken tests are installed.

module PuncMarkCurMorTests

using Hecke
using Test

const GROUPS = (:bindings, :constructors, :function_pullback, :coordinates,
  :points, :branches, :pullback, :preimage, :pushforward, :degree, :trace)
const REJECTION = Union{ArgumentError, AssertionError}

function _curve(api, equation)
  K, t = rational_function_field(QQBar, :pmcm_test_t; cached=false)
  _, Y = polynomial_ring(K, :pmcm_test_Y; cached=false)
  F, y = function_field(equation(t, Y), :pmcm_test_y; cached=false)
  C = api.punctured_marked_curve(F)
  return (; C, F, x=F(t), y)
end

function _map(api, source, target, image_pair)
  return api.punctured_marked_curve_morphism(source, target, image_pair; check=false)
end

function _projectively_equal(a, b)
  length(a) == length(b) == 3 || return false
  all(iszero, a) && return false
  all(iszero, b) && return false
  return all(a[i] * b[j] == a[j] * b[i] for i in 1:3 for j in (i + 1):3)
end

# Point equality is projective/branch-aware; do not assume compatible hashing.
function _same_points(xs, ys)
  length(xs) == length(ys) || return false
  used = falses(length(ys))
  for x in xs
    j = findfirst(i -> !used[i] && x == ys[i], eachindex(ys))
    isnothing(j) && return false
    used[j] = true
  end
  return true
end

function _bindings(api)
  for name in (:PuncturedMarkedCurveMorphism, :PMCM, :GeometricPoint,
    :punctured_marked_curve, :punctured_marked_curve_morphism,
    :is_constant_image, :images, :point_preimage_to_divisor, :preimage,
    :divisor_pullback, :effective_divisor_pullback, :divisor_pushforward,
    :trace_map)
    @test isdefined(api, name)
  end
  @test api.PMCM === api.PuncturedMarkedCurveMorphism
end

function _constructors(api)
  source = _curve(api, (x, y) -> y - x)
  target = _curve(api, (x, y) -> y - x)
  foreign = _curve(api, (x, y) -> y - x)
  @test source.F !== target.F
  @test source.F !== foreign.F

  @testset "Checked nonconstant morphism" begin
    phi = api.punctured_marked_curve_morphism(source.C, target.C,
      (source.x^2, source.x^2))
    @test phi isa api.PMCM
    @test domain(phi) === source.C
    @test codomain(phi) === target.C
    @test api.images(phi) == (source.x^2, source.x^2)
    @test isnothing(phi.coordinates)
  end

  @testset "One coordinate may be constant" begin
    axis = _curve(api, (x, y) -> y)
    phi = api.punctured_marked_curve_morphism(source.C, axis.C,
      (source.x, zero(source.F)))
    @test domain(phi) === source.C
    @test codomain(phi) === axis.C
    @test api.images(phi)[2] == zero(source.F)
  end

  @testset "Validation and unchecked construction" begin
    @test_throws REJECTION api.punctured_marked_curve_morphism(
      source.C, target.C, (source.x, source.x + 1))
    @test_throws REJECTION api.punctured_marked_curve_morphism(
      source.C, target.C, (zero(source.F), zero(source.F)))
    for check in (true, false)
      @test_throws REJECTION api.punctured_marked_curve_morphism(
        source.C, target.C, (foreign.x, source.y); check)
      @test_throws REJECTION api.punctured_marked_curve_morphism(
        source.C, target.C, (source.x, foreign.y); check)
    end
    phi = _map(api, source.C, target.C, (source.x, source.y))
    @test domain(phi) === source.C
    @test codomain(phi) === target.C
    @test api.images(phi) == (source.x, source.y)
    @test isnothing(phi.coordinates)
  end

  @testset "Constant detection in its own parent field" begin
    extension = _curve(api, (x, y) -> y^2 - x^3 - 1)
    for curve in (source, extension)
      @testset "Field degree $(degree(curve.F))" begin
        for h in (zero(curve.F), one(curve.F), curve.F(sqrt(QQBar(2))))
          @test api.is_constant_image(h)
        end
        for h in (curve.x, curve.y, inv(curve.x + 1), curve.x + curve.y)
          @test !api.is_constant_image(h)
        end
      end
    end
  end
end

function _function_pullback(api)
  @testset "Substitution with distinct field parents" begin
    source = _curve(api, (x, y) -> y^2 - x^6 - 1)
    target = _curve(api, (u, v) -> v^2 - u^3 - 1)
    phi = _map(api, source.C, target.C, (source.x^2, source.y))
    x, y, u, v = source.x, source.y, target.x, target.y
    @test phi(u) == x^2
    @test phi(v) == y
    @test phi(zero(target.F)) == zero(source.F)
    @test phi(one(target.F)) == one(source.F)
    a = sqrt(QQBar(2))
    @test phi(target.F(a)) == source.F(a)
    h = (v + u^2 + a) / (u + 1)
    expected = (y + x^4 + a) / (x^2 + 1)
    @test phi(h) == expected
    @test parent(phi(h)) === source.F
    @test iszero(phi(v^2 - u^3 - 1))
    k = (u*v + 2) / (u^2 + 3)
    @test phi(h + k) == phi(h) + phi(k)
    @test phi(h * k) == phi(h) * phi(k)
    @test phi(-h) == -phi(h)
    @test phi(inv(h)) == inv(phi(h))
    @test phi(h / k) == phi(h) / phi(k)
    @test_throws REJECTION phi(source.x)
    other = _curve(api, (u, v) -> v^2 - u^3 - 1)
    @test_throws REJECTION phi(other.x)
  end

  @testset "Pullbacks compose contravariantly" begin
    source = _curve(api, (x, y) -> y - x)
    middle = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x)
    phi = _map(api, source.C, middle.C, (source.x^2, source.x^2))
    psi = _map(api, middle.C, target.C, (middle.x + 1, middle.x + 1))
    composite = _map(api, source.C, target.C,
      (source.x^2 + 1, source.x^2 + 1))
    h = (target.x^2 + 2target.x + 3) / (target.x - 4)
    @test phi(psi(h)) == composite(h)
    @test parent(composite(h)) === source.F
  end
end



function _coordinates(api)
  @testset "Common denominator and coordinate cache" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y - x)
    # These unchecked images isolate coordinate algebra from map validation.
    phi = _map(api, source.C, target.C,
      ((source.x + 1) / source.x, source.y / source.x))
    coords = coordinates(phi)
    R = parent(first(coords))
    X, Y, Z = gens(R)
    @test coords isa Tuple
    @test length(coords) == 3
    @test all(parent(p) === R for p in coords)
    @test coords == (X + Z, Y, X)
    @test coordinates(phi) === coords
    @test phi.coordinates === coords
  end

  @testset "Different denominators and termwise homogenization" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y - x)
    x, y = source.x, source.y
    # Coordinate construction itself does not depend on the target equation.
    phi = _map(api, source.C, target.C,
      ((x^2 + 1) / x, ((x + 2) * y + 1) / (x + 1)))
    coords = coordinates(phi)
    X, Y, Z = gens(parent(first(coords)))
    @test coords == (
      (X^2 + Z^2) * (X + Z),
      X * ((X + 2Z) * Y + Z^2),
      X * (X + Z) * Z
    )
    @test all(total_degree(t) == 3 for p in coords for t in Hecke.terms(p))
    @test _projectively_equal(
      [p(QQBar(2), QQBar(3), one(QQBar)) for p in coords],
      (QQBar(5) / 2, QQBar(13) / 3, one(QQBar))
    )
  end

  @testset "Zero coordinate and differing degrees" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y)
    phi = _map(api, source.C, target.C, (source.x^2 + 1, zero(source.F)))
    coords = coordinates(phi)
    X, Y, Z = gens(parent(first(coords)))
    @test coords == (X^2 + Z^2, zero(parent(X)), Z^2)
    @test _projectively_equal([p(1, 1, 0) for p in coords], (1, 0, 0))
  end

  @testset "Constant coordinate triple with checking disabled" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x)
    for c in (0, 2)
      @testset "Constant $c" begin
        phi = _map(api, source.C, target.C, (source.F(c), source.F(c)))
        coords = coordinates(phi)
        R = parent(first(coords))
        @test coords == (R(c), R(c), one(R))
        @test coordinates(phi) === coords
      end
    end
  end
end

function _points(api)
  @testset "Affine image and projective scaling" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x)
    phi = _map(api, source.C, target.C, (2 * source.x + 1, 2 * source.x + 1))
    P = source.C(6, 6, 3)
    Q = phi(P)
    @test Q == target.C(5, 5)
    @test parent(Q) === target.C
    @test isnothing(P.place)
    @test isnothing(P.ev)
    @test isnothing(Q.place)
    @test_throws AssertionError phi(target.C(2, 2))
  end

  @testset "Vectors preserve order and repeated points" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x)
    phi = _map(api, source.C, target.C, (source.x^2, source.x^2))
    P, Q = source.C(2, 2), source.C(-2, -2)
    inputs = api.GeometricPoint[P, Q, P]
    outputs = phi(inputs)
    @test outputs isa Vector{api.GeometricPoint}
    @test length(outputs) == 3
    @test outputs == api.GeometricPoint[target.C(4, 4), target.C(4, 4), target.C(4, 4)]
    @test length(inputs) == 3
    @test isempty(phi(api.GeometricPoint[]))
    @test_throws AssertionError phi(api.GeometricPoint[P, target.C(2, 2)])
  end

  @testset "Reciprocal exchanges zero and infinity" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x)
    phi = _map(api, source.C, target.C, (inv(source.x), inv(source.x)))
    @testset "Finite pole" begin
      @test phi(source.C(0, 0)) == target.C(1, 1, 0)
    end
    @testset "Source infinity" begin
      @test phi(source.C(1, 1, 0)) == target.C(0, 0)
    end
  end

  @testset "Polynomial map at infinity" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y - x^2)
    phi = _map(api, source.C, target.C, (source.x, source.x^2))
    @test phi(source.C(2, 2)) == target.C(2, 4)
    @test phi(source.C(1, 1, 0)) == target.C(0, 1, 0)
  end

  @testset "Smooth base point with a pole after cancellation" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y - x)
    h = source.y / source.x
    phi = _map(api, source.C, target.C, (h, h))
    P = source.C(0, 0)
    @test all(iszero(p(coordinates(P)...)) for p in coordinates(phi))
    @test phi(P) == target.C(1, 1, 0)
  end

  @testset "Infinity base point with a finite image" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y - x^2)
    h = source.x / source.y
    phi = _map(api, source.C, target.C, (h, h^2))
    P = source.C(0, 1, 0)
    @test all(iszero(p(coordinates(P)...)) for p in coordinates(phi))
    @test phi(P) == target.C(0, 0)
  end

  @testset "Exceptional image with an identically zero coordinate" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y)
    phi = _map(api, source.C, target.C,
      (source.x^2 / source.y, zero(source.F)))
    @test phi(source.C(0, 1, 0)) == target.C(1, 0, 0)
  end

  @testset "Different pole orders at a smooth base point" begin
    source = _curve(api, (x, y) -> y^2 - x^3 + x)
    target = _curve(api, (x, y) -> y - x^3)
    h = source.y / source.x
    phi = _map(api, source.C, target.C, (h, h^3))
    Q = phi(source.C(0, 0))
    @test parent(Q) === target.C
    @test _projectively_equal(coordinates(Q), (0, 1, 0))
    @test api.is_singular(Q)
    @test iszero(evaluate(inv(target.x), Q))
  end
end

function _branches(api)
  @testset "Normalization map distinguishes the two node branches" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    t = source.x
    phi = _map(api, source.C, target.C, (t^2 - 1, t * (t^2 - 1)))
    branch_images = api.GeometricPoint[]
    for a in (-1, 1)
      @testset "Branch parameter $a" begin
        Q = phi(source.C(a, a))
        @test parent(Q) === target.C
        @test api.is_singular(Q)
        @test _projectively_equal(coordinates(Q), (0, 0, 1))
        @test evaluate(target.y / target.x, Q) == QQBar(a)
        push!(branch_images, Q)
      end
    end
    @test length(branch_images) == 2
    if length(branch_images) == 2
      @test branch_images[1] != branch_images[2]
      @test api.place(branch_images[1]) != api.place(branch_images[2])
    end
  end

  @testset "Ramification does not erase the selected node branch" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    t = source.x^2 + 1
    phi = _map(api, source.C, target.C, (t^2 - 1, t * (t^2 - 1)))
    Q = phi(source.C(0, 0))
    @test api.is_singular(Q)
    @test evaluate(target.y / target.x, Q) == one(QQBar)
  end

  @testset "Identity on each nodal branch" begin
    source = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    phi = _map(api, source.C, source.C, (source.x, source.y))
    for i in 1:2
      @testset "Branch index $i" begin
        P = source.C(0, 0; index = i)
        @test phi(P) == P
      end
    end
  end

  @testset "Singular-source branches mapping to a smooth point" begin
    source = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    target = _curve(api, (x, y) -> y - x)
    phi = _map(api, source.C, target.C, (source.x, source.x))
    for i in 1:2
      @testset "Branch index $i" begin
        @test phi(source.C(0, 0; index = i)) == target.C(0, 0)
      end
    end
  end

  @testset "Rational function separates singular-source branches" begin
    source = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    target = _curve(api, (x, y) -> y - x)
    h = source.y / source.x
    phi = _map(api, source.C, target.C, (h, h))
    for i in 1:2
      @testset "Branch index $i" begin
        P = source.C(0, 0; index = i)
        a = evaluate(h, P)
        @test a^2 == one(QQBar)
        @test phi(P) == target.C(a, a)
      end
    end
  end

  @testset "Cusp has one normalization branch" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y^2 - x^3)
    phi = _map(api, source.C, target.C, (source.x^2, source.x^3))
    Q = phi(source.C(0, 0))
    @test api.is_singular(Q)
    @test _projectively_equal(coordinates(Q), (0, 0, 1))
    @test iszero(evaluate(target.y / target.x, Q))
    @test length(api.places_above(Q)) == 1
  end

  @testset "Cusp branch maps back to its normalization parameter" begin
    source = _curve(api, (x, y) -> y^2 - x^3)
    target = _curve(api, (x, y) -> y - x)
    h = source.y / source.x
    phi = _map(api, source.C, target.C, (h, h))
    @test phi(source.C(0, 0; index = 1)) == target.C(0, 0)
  end

  @testset "Two target branches at the same point at infinity" begin
    source = _curve(api, (x, y) -> y - x)
    target = _curve(api, (x, y) -> y^2 - x^3 * (x + 1))
    t = source.x
    phi = _map(api, source.C, target.C,
      (inv(t^2 - 1), t / (t^2 - 1)^2))
    branch_images = api.GeometricPoint[]
    for a in (-1, 1)
      @testset "Branch parameter $a" begin
        Q = phi(source.C(a, a))
        @test api.is_singular(Q)
        @test is_infinite(Q)
        @test _projectively_equal(coordinates(Q), (0, 1, 0))
        @test evaluate(target.y / target.x^2, Q) == QQBar(a)
        push!(branch_images, Q)
      end
    end
    @test length(branch_images) == 2
    if length(branch_images) == 2
      @test branch_images[1] != branch_images[2]
    end
  end
end


function _pullback(api)
  S = _curve(api, (x, y) -> y - x)
  T = _curve(api, (x, y) -> y - x)
  square = _map(api, S.C, T.C, (S.x^2, S.x^2))
  identity = _map(api, S.C, S.C, (S.x, S.y))
  inversion = _map(api, S.C, T.C, (inv(S.x), inv(S.x)))
  P0, P1, Pm1, Pinf = S.C(0, 0), S.C(1, 1), S.C(-1, -1), S.C(1, 1, 0)
  Q0, Q1, Qinf = T.C(0, 0), T.C(1, 1), T.C(1, 1, 0)
  d0, d1, dm1, dinf = divisor(P0), divisor(P1), divisor(Pm1), divisor(Pinf)
  e0, e1, einf = divisor(Q0), divisor(Q1), divisor(Qinf)
  zS, zT = trivial_divisor(S.F), trivial_divisor(T.F)

  @testset "Point pullback and ramification" begin
    @test api.point_preimage_to_divisor(square, Q0) == 2 * d0
    @test api.point_preimage_to_divisor(square, Q1) == d1 + dm1
    @test api.point_preimage_to_divisor(square, Qinf) == 2 * dinf
    @test degree(api.point_preimage_to_divisor(square, Q1)) == 2
    @test function_field(api.point_preimage_to_divisor(square, Q1)) === S.F
    @test api.point_preimage_to_divisor(inversion, Q0) == dinf
    @test api.point_preimage_to_divisor(inversion, Qinf) == d0
    @test api.point_preimage_to_divisor(inversion, Q1) == d1
    @test api.point_preimage_to_divisor(identity, P0) == d0
    @test api.point_preimage_to_divisor(identity, Pinf) == dinf
  end

  @testset "Effective divisors" begin
    D = 2 * e0 + 3 * e1 + einf
    expected = 4 * d0 + 3 * d1 + 3 * dm1 + 2 * dinf
    @test api.effective_divisor_pullback(square, D) == expected
    @test api.effective_divisor_pullback(square, D; check = false) == expected
    @test api.effective_divisor_pullback(square, zT) == zS
    @test is_effective(api.effective_divisor_pullback(square, D))
    @test degree(api.effective_divisor_pullback(square, D)) == 2 * degree(D)
    @test api.effective_divisor_pullback(inversion, e0 + 2 * einf) == dinf + 2 * d0
    @test_throws REJECTION api.effective_divisor_pullback(square, e0 - einf)
  end

  @testset "Signed divisors and principal divisors" begin
    D = 3 * e0 - 2 * e1 - einf
    expected = 6 * d0 - 2 * d1 - 2 * dm1 - 2 * dinf
    @test api.divisor_pullback(square, D) == expected
    @test api.divisor_pullback(square, -D) == -expected
    @test api.divisor_pullback(square, zT) == zS
    @test api.divisor_pullback(square, D + e1) == expected + d1 + dm1
    @test api.divisor_pullback(square, 3 * D) == 3 * expected
    @test api.divisor_pullback(identity, d0 - 2 * d1 + dinf) == d0 - 2 * d1 + dinf
    @test api.divisor_pullback(inversion, e0 - einf) == dinf - d0
    h = (T.x - 1)^3 / (T.x + 1)
    @test api.divisor_pullback(square, divisor(h)) == divisor(square(h))
    @test api.divisor_pullback(square, divisor(one(T.F))) == zS
    @test api.divisor_pullback(inversion, divisor(h)) == divisor(inversion(h))
  end

  @testset "Pullback composition" begin
    U = _curve(api, (x, y) -> y - x)
    second_square = _map(api, T.C, U.C, (T.x^2, T.x^2))
    fourth_power = _map(api, S.C, U.C, (S.x^4, S.x^4))
    D = divisor(U.C(1, 1)) - divisor(U.C(1, 1, 0))
    @test api.divisor_pullback(fourth_power, D) ==
      api.divisor_pullback(square, api.divisor_pullback(second_square, D))
  end

  @testset "Higher-degree source field" begin
    E = _curve(api, (x, y) -> y^2 - x^3 + x)
    projection = _map(api, E.C, T.C, (E.x, E.x))
    r = sqrt(QQBar(6))
    @test api.point_preimage_to_divisor(projection, Q0) == 2 * divisor(E.C(0, 0))
    @test api.point_preimage_to_divisor(projection, Qinf) == 2 * divisor(E.C(0, 1, 0))
    @test api.point_preimage_to_divisor(projection, T.C(2, 2)) ==
      divisor(E.C(2, r)) + divisor(E.C(2, -r))
    @test api.divisor_pullback(projection, divisor(T.x)) == divisor(E.x)
  end

  @testset "Distinct branches over a node" begin
    N = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    normalization = _map(api, S.C, N.C, (S.x^2 - 1, S.x * (S.x^2 - 1)))
    branches = api.places_above(N.C, QQBarFieldElem[0, 0, 1])
    @test length(branches) == 2
    for Q in branches
      a = evaluate(N.y / N.x, Q)
      @test a == 1 || a == -1
      @test api.point_preimage_to_divisor(normalization, Q) == divisor(S.C(a, a))
    end
  end

  @testset "Parent checks" begin
    other_target = api.punctured_marked_curve(T.F)
    @test_throws REJECTION api.point_preimage_to_divisor(square, P0)
    @test_throws REJECTION api.point_preimage_to_divisor(square, other_target(0, 0))
    @test_throws REJECTION api.effective_divisor_pullback(square, d0)
    @test_throws REJECTION api.divisor_pullback(square, d0 - dinf)
    @test_throws REJECTION api.divisor_pullback(square, zS)
  end
end

function _preimage(api)
  GP = api.GeometricPoint
  S = _curve(api, (x, y) -> y - x)
  T = _curve(api, (x, y) -> y - x)
  square = _map(api, S.C, T.C, (S.x^2, S.x^2))
  inversion = _map(api, S.C, T.C, (inv(S.x), inv(S.x)))
  P0, P1, Pm1, Pinf = S.C(0, 0), S.C(1, 1), S.C(-1, -1), S.C(1, 1, 0)
  Q0, Q1, Qinf = T.C(0, 0), T.C(1, 1), T.C(1, 1, 0)

  @testset "Finite point fibres" begin
    @test _same_points(api.preimage(square, Q1), GP[P1, Pm1])
    @test _same_points(api.preimage(square, Q0), GP[P0])
    @test api.preimage(square, Q1) isa Vector{GP}
    @test all(parent(P) === S.C for P in api.preimage(square, Q1))
    @test all(square(P) == Q1 for P in api.preimage(square, Q1))
  end

  @testset "Infinite and pole fibres" begin
    @test _same_points(api.preimage(square, Qinf), GP[Pinf])
    @test _same_points(api.preimage(inversion, Q0), GP[Pinf])
    @test _same_points(api.preimage(inversion, Qinf), GP[P0])
  end

  @testset "Unions, repeated targets, and empty input" begin
    @test _same_points(api.preimage(square, GP[Q0, Q1, Qinf]), GP[P0, P1, Pm1, Pinf])
    @test _same_points(api.preimage(square, GP[Q1, Q1]), GP[P1, Pm1])
    @test _same_points(api.preimage(square, GP[Q0, Q0]), GP[P0])
    @test _same_points(api.preimage(square, GP[Q1]), api.preimage(square, Q1))
    @test isempty(api.preimage(square, GP[]))
    @test api.preimage(square, GP[]) isa Vector{GP}
  end

  @testset "Singular target branches" begin
    N = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    normalization = _map(api, S.C, N.C, (S.x^2 - 1, S.x * (S.x^2 - 1)))
    branches = api.places_above(N.C, QQBarFieldElem[0, 0, 1])
    @test length(branches) == 2
    for Q in branches
      a = evaluate(N.y / N.x, Q)
      @test _same_points(api.preimage(normalization, Q), GP[S.C(a, a)])
    end
    @test _same_points(api.preimage(normalization, GP[branches...]), GP[P1, Pm1])
  end

  @testset "Parent checks" begin
    other_target = api.punctured_marked_curve(T.F)
    @test_throws REJECTION api.preimage(square, P0)
    @test_throws REJECTION api.preimage(square, GP[Q0, P0])
    @test_throws REJECTION api.preimage(square, other_target(0, 0))
  end
end

function _pushforward(api)
  GP = api.GeometricPoint
  S = _curve(api, (x, y) -> y - x)
  T = _curve(api, (x, y) -> y - x)
  square = _map(api, S.C, T.C, (S.x^2, S.x^2))
  inversion = _map(api, S.C, T.C, (inv(S.x), inv(S.x)))
  identity = _map(api, S.C, S.C, (S.x, S.y))
  P0, P1, Pm1, Pinf = S.C(0, 0), S.C(1, 1), S.C(-1, -1), S.C(1, 1, 0)
  Q0, Q1, Qinf = T.C(0, 0), T.C(1, 1), T.C(1, 1, 0)
  d0, d1, dm1, dinf = divisor(P0), divisor(P1), divisor(Pm1), divisor(Pinf)
  e0, e1, einf = divisor(Q0), divisor(Q1), divisor(Qinf)
  zS, zT = trivial_divisor(S.F), trivial_divisor(T.F)

  @testset "Divisor images preserve coefficients" begin
    @test api.divisor_pushforward(square, d0) == e0
    @test api.divisor_pushforward(square, dinf) == einf
    @test api.divisor_pushforward(square, d1 + dm1) == 2 * e1
    @test api.divisor_pushforward(square, d1 - dm1) == zT
    D = 3 * d0 + 2 * d1 - dm1 - 4 * dinf
    expected = 3 * e0 + e1 - 4 * einf
    @test api.divisor_pushforward(square, D) == expected
    @test square(D) == expected
    @test api.divisor_pushforward(square, -D) == -expected
    @test api.divisor_pushforward(square, 2 * D) == 2 * expected
    @test api.divisor_pushforward(square, zS) == zT
    @test function_field(api.divisor_pushforward(square, D)) === T.F
    @test degree(api.divisor_pushforward(square, D)) == degree(D)
    @test api.divisor_pushforward(identity, D) == D
  end

  @testset "Poles and push-pull identity" begin
    @test api.divisor_pushforward(inversion, d0) == einf
    @test api.divisor_pushforward(inversion, dinf) == e0
    @test api.divisor_pushforward(inversion, d0 - dinf) == einf - e0
    @test api.divisor_pushforward(square, divisor(S.x)) == e0 - einf
    D = e0 + 2 * e1 - 3 * einf
    @test api.divisor_pushforward(square, api.divisor_pullback(square, D)) == 2 * D
  end

  @testset "Weighted point images retain order and multiplicities" begin
    terms = Tuple{GP, Int}[(P1, 3), (Pm1, -2), (P0, 0), (P1, -1)]
    expected = Tuple{GP, Int}[(Q1, 3), (Q1, -2), (Q0, 0), (Q1, -1)]
    @test square(terms) == expected
    @test square(terms) isa Vector{Tuple{GP, Int}}
    @test length(square(terms)) == length(terms)
    @test terms[1][1] === P1
    @test [n for (_, n) in square(terms)] == [3, -2, 0, -1]
    @test isempty(square(Tuple{GP, Int}[]))
    @test square(Tuple{GP, Int}[]) isa Vector{Tuple{GP, Int}}
    @test square(Tuple{GP, Int}[(P0, 1)]) == Tuple{GP, Int}[(Q0, 1)]
    @test inversion(Tuple{GP, Int}[(P0, 2), (Pinf, -3)]) ==
      Tuple{GP, Int}[(Qinf, 2), (Q0, -3)]
    D = sum(n * divisor(P) for (P, n) in terms; init = zS)
    E = sum(n * divisor(Q) for (Q, n) in square(terms); init = zT)
    @test E == api.divisor_pushforward(square, D)
  end

  @testset "Parent checks" begin
    other_source = api.punctured_marked_curve(S.F)
    @test_throws REJECTION api.divisor_pushforward(square, e0)
    @test_throws REJECTION square(e0)
    @test_throws REJECTION api.divisor_pushforward(square, zT)
    @test_throws REJECTION square(Tuple{GP, Int}[(Q0, 1)])
    @test_throws REJECTION square(Tuple{GP, Int}[(P0, 1), (Q0, -1)])
    @test_throws REJECTION square(Tuple{GP, Int}[(other_source(0, 0), 1)])
  end
end


# Included inside PuncMarkCurMorTests, after _curve and _map are defined.

function _degree(api)
  @testset "Map degree" begin
    @testset "Rational covers and a Mobius isomorphism" begin
      source = _curve(api, (x, y) -> y - x)
      target = _curve(api, (u, v) -> v - u)
      x = source.x
      square = _map(api, source.C, target.C, (x^2, x^2))
      inverse_square = _map(api, source.C, target.C, (1/x^2, 1/x^2))
      mobius = (x + 1)/(x - 1)
      iso = _map(api, source.C, target.C, (mobius, mobius))

      @test degree(square) == 2
      @test degree(inverse_square) == 2
      @test degree(iso) == 1
    end

    @testset "The target's base-field degree must be divided out" begin
      source = _curve(api, (x, y) -> y^2 - x^3 - 1)
      target = _curve(api, (u, v) -> v^2 - u^3 - 1)
      identity = _map(api, source.C, target.C, (source.x, source.y))

      @test source.F !== target.F
      @test degree(target.F) == 2
      @test degree(pole_divisor(source.x)) == 2
      @test degree(identity) == 1

      cover = _curve(api, (x, y) -> y^2 - x^6 - 1)
      phi = _map(api, cover.C, target.C, (cover.x^2, cover.y))
      @test degree(pole_divisor(cover.x^2)) == 4
      @test degree(phi) == 2
    end

    @testset "Images involving the algebraic generator" begin
      source = _curve(api, (x, y) -> y^2 - x^2 + x)
      target = _curve(api, (u, v) -> v - u)
      t = source.y/source.x
      iso = _map(api, source.C, target.C, (t, t))
      cubic = _map(api, source.C, target.C, (t + source.x, t + source.x))

      @test degree(iso) == 1
      @test degree(cubic) == 3
    end

    @testset "Exact algebraic coefficients" begin
      a = sqrt(QQBar(2))
      source = _curve(api, (x, y) -> y - x)
      target = _curve(api, (u, v) -> v - u)
      f = a * source.x^2
      phi = _map(api, source.C, target.C, (f, f))
      @test degree(phi) == 2
    end
  end
end

function _check_relative_trace(api, source, target, phi, relative_degree, cases)
  tr = api.trace_map(phi)
  u, v = target.x, target.y
  x, y = source.x, source.y
  h = (u + v + 1)/(u + 2)

  @test tr(zero(source.F)) == zero(target.F)
  @test tr(one(source.F)) == relative_degree * one(target.F)
  @test parent(tr(x)) === target.F
  @test tr(phi(h)) == relative_degree * h
  @test tr(phi(h) * x + y) == h * tr(x) + tr(y)
  for (f, expected) in cases
    @test tr(f) == expected
  end
  return tr
end

function _trace(api)
  @testset "Relative trace" begin
    @testset "Quadratic rational cover: conjugation x maps to -x" begin
      source = _curve(api, (x, y) -> y - x)
      target = _curve(api, (u, v) -> v - u)
      x, u = source.x, target.x
      phi = _map(api, source.C, target.C, (x^2, x^2))
      tr = _check_relative_trace(api, source, target, phi, 2, [
        (x, zero(target.F)),
        (x^2, 2u),
        (1/(x + 1), 2/(1 - u)),
      ])

      @test domain(tr) === source.F
      @test codomain(tr) === target.F
      @test_throws REJECTION tr(target.x)
      foreign = _curve(api, (x, y) -> y - x)
      @test_throws REJECTION tr(foreign.x)
    end

    @testset "Mobius isomorphism uses the inverse substitution" begin
      source = _curve(api, (x, y) -> y - x)
      target = _curve(api, (u, v) -> v - u)
      x, u = source.x, target.x
      f = (x + 1)/(x - 1)
      phi = _map(api, source.C, target.C, (f, f))
      _check_relative_trace(api, source, target, phi, 1, [
        (x, (u + 1)/(u - 1)),
        (1/(x + 1), (u - 1)/(2u)),
      ])
    end

    @testset "Elliptic identity with distinct function-field parents" begin
      source = _curve(api, (x, y) -> y^2 - x^3 - 1)
      target = _curve(api, (u, v) -> v^2 - u^3 - 1)
      x, y, u, v = source.x, source.y, target.x, target.y
      phi = _map(api, source.C, target.C, (x, y))
      _check_relative_trace(api, source, target, phi, 1, [
        (x, u),
        (y, v),
        (1/(x + y + 1), 1/(u + v + 1)),
      ])
    end

    @testset "Degree-two cover of an elliptic curve" begin
      source = _curve(api, (x, y) -> y^2 - x^6 - 1)
      target = _curve(api, (u, v) -> v^2 - u^3 - 1)
      x, y, u, v = source.x, source.y, target.x, target.y
      phi = _map(api, source.C, target.C, (x^2, y))
      _check_relative_trace(api, source, target, phi, 2, [
        (x, zero(target.F)),
        (y, 2v),
        (x^2, 2u),
        (x*y, zero(target.F)),
        (1/(x + 1), 2/(1 - u)),
      ])
    end

    @testset "Nonlinear coordinate image with a plane base point" begin
      source = _curve(api, (x, y) -> y^2 - x^2 + x)
      target = _curve(api, (u, v) -> v - u)
      x, y, u = source.x, source.y, target.x
      f = y/x
      phi = _map(api, source.C, target.C, (f, f))
      _check_relative_trace(api, source, target, phi, 1, [
        (x, 1/(1 - u^2)),
        (y, u/(1 - u^2)),
        (x/y, 1/u),
      ])
    end

    @testset "Irrational QQBar coefficients remain exact" begin
      a = sqrt(QQBar(2))
      source = _curve(api, (x, y) -> y - x)
      target = _curve(api, (u, v) -> v - u)
      x, u = source.x, target.x
      f = a*x^2
      phi = _map(api, source.C, target.C, (f, f))
      _check_relative_trace(api, source, target, phi, 2, [
        (x, zero(target.F)),
        (x^2, 2u/a),
        (1/(x + 1), 2/(1 - u/a)),
      ])
    end

    @testset "Retry when the first primitive-element candidate is constant" begin
      source = _curve(api, (x, y) -> y + x)
      target = _curve(api, (u, v) -> v - u)
      x, y, u = source.x, source.y, target.x
      phi = _map(api, source.C, target.C, (x^2, x^2))
      # The first candidate x + y vanishes, so c = 1 cannot succeed.
      @test iszero(x + y)
      _check_relative_trace(api, source, target, phi, 2, [
        (x, zero(target.F)),
        (y, zero(target.F)),
        (x*y, -2u),
      ])
    end
  end
end

"""
    runtests(api::Module=Main; groups=GROUPS, verbose=true)

Run the selected groups against the implementation loaded in `api`.
The complete suite is the default. No implementation methods are replaced.
"""
function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  isempty(selected) && throw(ArgumentError("Select at least one test group"))
  unknown = setdiff(selected, GROUPS)
  isempty(unknown) || throw(ArgumentError("Unknown test groups: $(join(unknown, ", "))"))
  return @testset verbose=verbose "PuncMarkCurMor" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__, Symbol("_", group))(api)
      end
    end
  end
end

end # module PuncMarkCurMorTests
