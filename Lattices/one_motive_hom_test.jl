# Tests for OneMotiveHom.jl. Load the implementation before running:
#   include(joinpath("&tests", "one_motive_hom_test.jl"))
#   OneMotiveHomTests.runtests(Main)
# Including this file defines the suite; it does not run it.
# A selected group can be run with runtests(Main; groups=:compatibility),
# or several with groups=(:constructors, :actions).
#
# The suite does not redefine implementation methods or compare homomorphisms
# using ==. Maps are checked through their endpoints, matrices, and actions.
# Duality tests do not require dual(M) to be cached.
# Motives are constructed from decorated curves. No custom-marking motive
# constructor is required; compatibility tests vary the component maps instead.

module OneMotiveHomTests

using Hecke
using Test

const GROUPS = (:bindings, :motives, :constructors, :parents, :compatibility,
  :induced, :validation, :actions, :general_action, :identity,
  :degenerate, :elliptic, :dual_objects, :duality, :display)
const REJECTION = Union{ArgumentError, AssertionError}

function _curve(api, equation)
  K, x = rational_function_field(QQBar, :omh_x; cached=false)
  _, Y = polynomial_ring(K, :omh_Y; cached=false)
  F, y = function_field(equation(x,Y), :omh_y; cached=false)
  return (; C=api.punctured_marked_curve(F), F, x=F(x), y)
end

_line(api) = _curve(api, (x,y) -> y-x)

function _decorate(api, C; punctures=[], marks=[])
  api.set_punctures_and_marks!(C;
    punctures=api.GeometricPoint[punctures...],
    marks=api.GeometricPoint[marks...])
  return api.jacobian_one_motive(C)
end

function _identity_correspondence(api, C)
  id = identity(C)
  return api.irreducible_correspondence(id,id)
end

_vec(api, L, ints) = L(matrix(ZZ, 1, rank(L), collect(ints)))

function _fixture(api; two_generators=false)
  s = _line(api)
  C = s.C
  ps = [C(0,0), C(1,1,0)]
  ms = two_generators ? [C(1,1), C(2,2), C(3,3)] : [C(1,1), C(2,2)]
  M = _decorate(api,C;punctures=ps,marks=ms)
  return merge(s, (; M, L=lattice(M), G=api.semi_abelian_part(M)))
end

function _check_hom(api, H, M1, M2)
  @test H isa api.OneMotiveHom
  @test domain(H) === M1
  @test codomain(H) === M2
  f, Phi = api.lattice_part(H), api.semi_abelian_part(H)
  @test f isa api.LatticeHom
  @test Phi isa api.GeneralizedJacobianHom
  @test domain(f) === lattice(M1)
  @test codomain(f) === lattice(M2)
  @test domain(Phi) === api.semi_abelian_part(M1)
  @test codomain(Phi) === api.semi_abelian_part(M2)
  @test lattice(H) === f
  @test H[1] === f
  @test H[2] === Phi
  @test api.abelian_part(H) === api.jacobian_part(Phi)
end

function _check_square(api, H)
  M1, M2 = domain(H), codomain(H)
  for e in api.vector_basis(lattice(M1))
    @test api.marking(M2)(H(e)) == H(api.marking(M1)(e))
  end
end

function _bindings(api)
  for name in (:OneMotiveHom, :one_motive_hom, :induced_hom,
    :lattice_action, :semi_ab_var_action, :lattice_part,
    :semi_abelian_part, :abelian_part)
    @test isdefined(api,name)
  end
  @test api.domain === Hecke.domain
  @test api.codomain === Hecke.codomain
  @test api.lattice === Hecke.lattice
  @test api.dual === Hecke.dual
end

function _motives(api)
  (; C,M,L,G) = _fixture(api;two_generators=true)
  T, J = api.torus(G), api.jacobian(G)
  u = api.marking(M)
  @test M isa api.JacobianOneMotive
  @test api.jacobian_one_motive(C) === M
  @test api.generalized_jacobian(C) === G
  @test api.jacobian(C) === J
  @test api.curve(M) === C
  @test api.curve(L) === C
  @test api.curve(G) === C
  @test api.curve(J) === C
  @test domain(u) === L
  @test codomain(u) === G
  @test rank(L) == 2
  @test dim(T) == 1
  @test basis(L) == [C(1,1)-C(3,3), C(2,2)-C(3,3)]
  @test basis(dual(T)) == [C(0,0)-C(1,1,0)]
  for (e,D) in zip(api.vector_basis(L),basis(L))
    P = u(e)
    @test parent(P) === G
    @test api.torus_part(P) == one(T)
    @test divisor(api.jacobian_part(P)) == D
  end
end

function _constructors(api)
  (; M,L,G) = _fixture(api)
  f, Phi = identity(L), identity(G)
  for check in (true,false)
    @testset "Identity components; check=$check" begin
      H = api.one_motive_hom(M,M,Phi,f;check)
      _check_hom(api,H,M,M)
      @test api.lattice_part(H) === f
      @test api.semi_abelian_part(H) === Phi
      _check_square(api,H)
    end
  end
  @testset "Compatibility checking is the default" begin
    H = api.one_motive_hom(M,M,Phi,f)
    _check_square(api,H)
    @test_throws REJECTION api.one_motive_hom(M,M,Phi,api.zero_map(L,L))
  end
  @testset "Raw container and its accessors" begin
    H = api.OneMotiveHom(M,M,Phi,f)
    _check_hom(api,H,M,M)
    @test_throws BoundsError H[0]
    @test_throws BoundsError H[3]
  end
end

function _parents(api)
  a, b = _fixture(api), _fixture(api)
  f, Phi = identity(a.L), identity(a.G)
  I = identity_matrix(ZZ,rank(a.L))
  wrong_source_f = hom(b.L,a.L,I)
  wrong_target_f = hom(a.L,b.L,I)
  wrong_source_Phi = api.zero_map(b.G,a.G)
  wrong_target_Phi = api.zero_map(a.G,b.G)
  for check in (true,false)
    @testset "Component endpoints; check=$check" begin
      @test_throws REJECTION api.one_motive_hom(a.M,a.M,Phi,wrong_source_f;check)
      @test_throws REJECTION api.one_motive_hom(a.M,a.M,Phi,wrong_target_f;check)
      @test_throws REJECTION api.one_motive_hom(a.M,a.M,wrong_source_Phi,f;check)
      @test_throws REJECTION api.one_motive_hom(a.M,a.M,wrong_target_Phi,f;check)
    end
  end
  @testset "A fresh lattice on the same curve is a different parent" begin
    Lcopy = api.divisor_lattice(a.C,copy(basis(a.L)))
    @test Lcopy !== a.L
    fcopy = hom(Lcopy,a.L,I)
    @test_throws REJECTION api.one_motive_hom(a.M,a.M,Phi,fcopy;check=false)
  end
end

function _compatibility(api)
  s = _fixture(api;two_generators=true)
  (; C,M,L,G) = s
  T = api.torus(G)
  @testset "An incompatible lattice action is rejected" begin
    @test !iszero(api.marking(M)(first(api.vector_basis(L))))
    @test_throws REJECTION api.one_motive_hom(M,M,identity(G),api.zero_map(L,L))
    # check=false skips this mathematical check, but not endpoint checks.
    H = api.one_motive_hom(M,M,identity(G),api.zero_map(L,L);check=false)
    @test domain(H) === M
    @test iszero(matrix(api.lattice_part(H)))
  end
  @testset "Every basis vector is checked, including the last" begin
    # Keep the canonical marking. This lattice map fixes the first basis
    # vector but doubles the second, while the semi-abelian map is identity.
    f = hom(L,L,matrix(ZZ,[1 0; 0 2]))
    Phi = identity(G)
    u = api.marking(M)
    es = api.vector_basis(L)
    @test u(f(es[1])) == Phi(u(es[1]))
    @test u(f(es[2])) != Phi(u(es[2]))
    @test_throws REJECTION api.one_motive_hom(M,M,Phi,f)
  end
  @testset "Multiplication by two respects the canonical marking" begin
    Phi = api.induced_hom(G,G,2 * _identity_correspondence(api,C))
    f = hom(L,L,2 * identity_matrix(ZZ,rank(L)))
    H = api.one_motive_hom(M,M,Phi,f)
    _check_hom(api,H,M,M)
    _check_square(api,H)
    v = _vec(api,L,[2,-3])
    @test H(v) == 2 * v
    @test H(G(T(5))) == G(T(25))
    @test H(api.marking(M)(v)) == 2 * api.marking(M)(v)
    @test H(api.marking(M)(v)) == api.marking(M)(H(v))
  end
end

function _actions(api)
  s, other = _fixture(api;two_generators=true), _fixture(api;two_generators=true)
  (; C,M,L,G) = s
  # Raw construction isolates the wrappers from the public constructor tests.
  H = api.OneMotiveHom(M,M,identity(G),identity(L))
  v, w = _vec(api,L,[2,-3]), _vec(api,L,[-1,4])
  @testset "Lattice action" begin
    @test H(v) == v
    @test parent(H(v)) === L
    @test api.lattice_action(H,v) == v
    @test H(v+w) == H(v)+H(w)
    @test H(-v) == -H(v)
    @test H(3*v) == 3*H(v)
    @test iszero(H(zero(L)))
    @test_throws REJECTION H(zero(other.L))
    @test_throws REJECTION api.lattice_action(H,zero(other.L))
  end
  @testset "Semi-abelian action" begin
    T, J = api.torus(G), api.jacobian(G)
    D = C(4,4)-C(5,5)
    P, Q = G(T(2),J(D)), G(T(3))
    @test H(P) == P
    @test parent(H(P)) === G
    @test api.semi_ab_var_action(H,P) == P
    @test H(P+Q) == H(P)+H(Q)
    @test H(-P) == -H(P)
    @test H(3*P) == 3*H(P)
    @test iszero(H(zero(G)))
    @test_throws REJECTION H(zero(other.G))
    @test_throws REJECTION api.semi_ab_var_action(H,zero(other.G))
  end
end

function _general_action(api)
  s = _fixture(api)
  (; C,M,L,G,x) = s
  T, J = api.torus(G), api.jacobian(G)
  D = C(2,2)-C(3,3)
  h = (x-2)//(x-3)
  @test divisor(h) == divisor(D)
  # h(0)/h(infinity)=2/3, hence (2/3,div(h)) represents zero.
  Z = G(T(QQBar(2//3)),J(D))
  P, Q = G(T(3),J(D)), G(T(5))
  @test iszero(Z)
  @test P == G(T(QQBar(9//2)))
  for n in (-1,0,2)
    @testset "General semi-abelian component, scalar $n" begin
      t = hom(T,T,matrix(ZZ,1,1,[n]))
      Phi = api.generalized_jacobian_morphism(G,G,t,identity(J))
      @test !api.is_induced(Phi)
      @test !isnothing(api.structure_functions(Phi))
      f = hom(L,L,matrix(ZZ,1,1,[n]))
      H = api.one_motive_hom(M,M,Phi,f)
      _check_hom(api,H,M,M)
      _check_square(api,H)
      @test H(P) == G(T(QQBar(9//2)^n))
      @test H(Q) == G(T(QQBar(5)^n))
      @test H(P+Z) == H(P)
      @test iszero(H(Z))
      @test H(P+Q) == H(P)+H(Q)
      @test H(-P) == -H(P)
      @test coordinates(H(_vec(api,L,[3]))) == matrix(ZZ,1,1,[3*n])
    end
  end
end

function _identity(api)
  (; M,L,G) = _fixture(api;two_generators=true)
  H = identity(M)
  _check_hom(api,H,M,M)
  _check_square(api,H)
  @test matrix(api.lattice_part(H)) == identity_matrix(ZZ,rank(L))
  @test matrix(api.torus_part(api.semi_abelian_part(H))) ==
    identity_matrix(ZZ,dim(api.torus(G)))
  @test H(_vec(api,L,[-2,5])) == _vec(api,L,[-2,5])
  @test H(G(api.torus(G)(7))) == G(api.torus(G)(7))
end

function _degenerate(api)
  # Empty and singleton decorations both give rank zero, but are different
  # geometric inputs. In particular, equality must work with no punctures.
  for (np,nm) in ((0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1))
    @testset "$np punctures, $nm marks" begin
      s = _line(api)
      C = s.C
      ps = [C(0,0),C(1,1,0)]
      ms = [C(2,2),C(3,3)]
      M = _decorate(api,C;punctures=ps[1:np],marks=ms[1:nm])
      L, G = lattice(M), api.semi_abelian_part(M)
      @test rank(L) == max(nm-1,0)
      @test dim(api.torus(G)) == max(np-1,0)
      H = api.one_motive_hom(M,M,identity(G),identity(L))
      _check_hom(api,H,M,M)
      _check_square(api,H)
      @test iszero(H(zero(L)))
      @test iszero(H(zero(G)))
      @test parent(H(zero(G))) === G
    end
  end
end

function _display(api)
  (; M,L,G) = _fixture(api)
  H = api.OneMotiveHom(M,M,identity(G),identity(L))
  short = sprint(show,H)
  @test occursin("morphism",lowercase(short))
  @test occursin("motive",lowercase(short))
  io = IOBuffer()
  println(io,H)
  @test occursin(short,String(take!(io)))
  @test !isempty(sprint(show,MIME"text/plain"(),H))
end

# These groups are included inside OneMotiveHomTests, after its shared helpers.

function _square_motives(api)
  s, t = _line(api), _line(api)
  C, D = s.C, t.C
  M = _decorate(api, C;
    punctures=[C(0, 0), C(1, 1), C(-1, -1), C(1, 1, 0)],
    marks=[C(2, 2), C(-2, -2), C(3, 3), C(-3, -3)])
  N = _decorate(api, D;
    punctures=[D(0, 0), D(1, 1), D(1, 1, 0)],
    marks=[D(4, 4), D(9, 9)])
  square = api.punctured_marked_curve_morphism(C, D, (s.x^2, s.x^2))
  CC = api.irreducible_correspondence(identity(C), square)
  return (; s, t, C, D, M, N, square, CC)
end

function _induced(api)
  f = _square_motives(api)
  (; C, D, M, N, CC) = f
  L, K = api.lattice(M), api.lattice(N)
  G, H = api.semi_abelian_part(M), api.semi_abelian_part(N)
  T, U = api.torus(G), api.torus(H)

  # Divisor bases use the last mark/puncture as pivot. The mark images are
  # 2,-2 -> 4 and 3,-3 -> 9; the ramification at puncture 0 is two.
  forward_lattice = matrix(ZZ, 3, 1, [1, 1, 0])
  reverse_lattice = matrix(ZZ, 1, 3, [1, 1, -1])
  forward_torus = matrix(ZZ, [2 0; 0 1; 0 1])
  reverse_torus = matrix(ZZ, [1 0 0; 0 1 1])

  @test rank(L) == 3
  @test rank(K) == 1
  @test dim(T) == 3
  @test dim(U) == 2
  @test api.is_correspondence_of_PMC(CC)
  @test api.is_correspondence_of_PMC(transpose(CC))

  for presentation in (CC, api.correspondence(CC))
    @testset "Square graph: $(nameof(typeof(presentation)))" begin
      Phi = api.induced_hom(M, N, presentation)
      _check_hom(api, Phi, M, N)
      @test api.is_induced(api.semi_abelian_part(Phi))
      @test matrix(api.lattice_part(Phi)) == forward_lattice
      @test matrix(api.torus_part(api.semi_abelian_part(Phi))) == forward_torus
      _check_square(api, Phi)
      @test Phi(_vec(api, L, [2, -1, 4])) == _vec(api, K, [1])

      P = G(T(2, 3, 5), api.jacobian(G)(C(2, 2) - C(3, 3)))
      Q = Phi(P)
      @test parent(Q) === H
      @test api.torus_part(Q) == U(4, 15)
      @test divisor(api.jacobian_part(Q)) == D(4, 4) - D(9, 9)
    end
  end

  @testset "Transpose pulls back marks with both points in each fibre" begin
    Psi = api.induced_hom(N, M, transpose(CC))
    _check_hom(api, Psi, N, M)
    @test matrix(api.lattice_part(Psi)) == reverse_lattice
    @test matrix(api.torus_part(api.semi_abelian_part(Psi))) == reverse_torus
    _check_square(api, Psi)
    e = _vec(api, K, [1])
    @test Psi(e) == _vec(api, L, [1, 1, -1])
    R = H(U(2, 3), api.jacobian(H)(D(4, 4) - D(9, 9)))
    image = Psi(R)
    @test api.torus_part(image) == T(2, 3, 3)
    @test divisor(api.jacobian_part(image)) ==
      C(2, 2) + C(-2, -2) - C(3, 3) - C(-3, -3)

    Phi = api.induced_hom(M, N, CC)
    @test Phi(Psi(e)) == 2 * e
    @test Phi(Psi(R)) == 2 * R
  end

  @testset "Signed sums preserve components and the marking square" begin
    P = G(T(2, 3, 5), api.jacobian(G)(C(2, 2) - C(3, 3)))
    Q = H(U(4, 15), api.jacobian(H)(D(4, 4) - D(9, 9)))
    for (n, presentation) in ((-2, -2 * CC), (3, CC + 2 * CC))
      Phi = api.induced_hom(M, N, presentation)
      _check_hom(api, Phi, M, N)
      @test matrix(api.lattice_part(Phi)) == n * forward_lattice
      @test matrix(api.torus_part(api.semi_abelian_part(Phi))) == n * forward_torus
      @test Phi(P) == n * Q
      @test Phi(_vec(api, L, [2, -1, 4])) == _vec(api, K, [n])
      _check_square(api, Phi)
    end
  end

  @testset "Zero correspondences retain different source and target ranks" begin
    for presentation in (0 * CC, CC - CC, api.trivial_correspondence(C, D))
      Phi = api.induced_hom(M, N, presentation)
      _check_hom(api, Phi, M, N)
      @test matrix(api.lattice_part(Phi)) == zero_matrix(ZZ, 3, 1)
      @test matrix(api.torus_part(api.semi_abelian_part(Phi))) == zero_matrix(ZZ, 3, 2)
      @test iszero(Phi(_vec(api, L, [2, -1, 4])))
      @test iszero(Phi(G(T(2, 3, 5))))
      _check_square(api, Phi)
    end
  end

  @testset "A sum of different correspondences can cancel only the lattice action" begin
    s = _line(api)
    C = s.C
    M = _decorate(api, C; punctures=[C(0, 0), C(1, 1, 0)],
      marks=[C(1, 1), C(-1, -1)])
    L, G = api.lattice(M), api.semi_abelian_part(M)
    T, J = api.torus(G), api.jacobian(G)
    reflection = api.punctured_marked_curve_morphism(C, C, (-s.x, -s.x))
    reflected = api.irreducible_correspondence(identity(C), reflection)
    CCsum = _identity_correspondence(api, C) + reflected
    @test length(support(CCsum)) == 2
    Phi = api.induced_hom(M, M, CCsum)
    _check_hom(api, Phi, M, M)
    @test matrix(api.lattice_part(Phi)) == zero_matrix(ZZ, 1, 1)
    @test matrix(api.torus_part(api.semi_abelian_part(Phi))) == matrix(ZZ, 1, 1, [2])
    _check_square(api, Phi)
    @test iszero(Phi(_vec(api, L, [1])))
    R = G(T(2), J(C(2, 2) - C(3, 3)))
    image = Phi(R)
    @test api.torus_part(image) == T(4)
    @test divisor(api.jacobian_part(image)) ==
      C(2, 2) + C(-2, -2) - C(3, 3) - C(-3, -3)
  end
end

function _validation(api)
  f = _square_motives(api)
  other = _square_motives(api)
  @testset "Correspondence endpoints are checked, including zero maps" begin
    for CC in (f.CC, api.correspondence(f.CC),
      api.trivial_correspondence(f.C, f.D))
      @test_throws REJECTION api.induced_hom(other.M, f.N, CC)
      @test_throws REJECTION api.induced_hom(f.M, other.N, CC)
    end
  end

  @testset "A punctured correspondence need not preserve marks" begin
    s, t = _line(api), _line(api)
    C, D = s.C, t.C
    M = _decorate(api, C; punctures=[C(0, 0), C(1, 1, 0)],
      marks=[C(2, 2), C(3, 3)])
    N = _decorate(api, D; punctures=[D(0, 0), D(1, 1, 0)],
      marks=[D(2, 2), D(4, 4)])
    map = api.punctured_marked_curve_morphism(C, D, (s.x, s.x))
    CC = api.irreducible_correspondence(identity(C), map)
    @test api.is_correspondence_of_PC(CC)
    @test !api.is_correspondence_of_MC(CC)
    for presentation in (CC, api.correspondence(CC))
      @test_throws ArgumentError api.induced_hom(M, N, presentation)
    end
  end

  @testset "A marked correspondence need not preserve punctures" begin
    s, t = _line(api), _line(api)
    C, D = s.C, t.C
    M = _decorate(api, C; punctures=[C(0, 0), C(1, 1, 0)],
      marks=[C(2, 2), C(-2, -2), C(3, 3), C(-3, -3)])
    N = _decorate(api, D; punctures=[D(0, 0), D(1, 1), D(1, 1, 0)],
      marks=[D(4, 4), D(9, 9)])
    map = api.punctured_marked_curve_morphism(C, D, (s.x^2, s.x^2))
    CC = api.irreducible_correspondence(identity(C), map)
    @test api.is_correspondence_of_MC(CC)
    @test !api.is_correspondence_of_PC(CC)
    for presentation in (CC, api.correspondence(CC))
      @test_throws ArgumentError api.induced_hom(M, N, presentation)
    end
  end

end

function _elliptic(api)
  f = _curve(api, (x, y) -> y^2 - x^3 - 1)
  (; C, x, y) = f
  O, A, B = C(0, 1, 0), C(0, 1), C(0, -1)
  P, Pminus, Q = C(2, 3), C(2, -3), C(-1, 0)
  M = _decorate(api, C; punctures=[A, B, O], marks=[P, Pminus, Q])
  L, G = api.lattice(M), api.semi_abelian_part(M)
  T, J = api.torus(G), api.jacobian(G)
  negation = api.punctured_marked_curve_morphism(C, C, (x, -y))
  CC = api.irreducible_correspondence(identity(C), negation)
  swap = matrix(ZZ, [0 1; 1 0])

  @testset "Elliptic negation acts nontrivially on all three parts" begin
    @test dim(J) == 1
    @test rank(L) == 2
    @test dim(T) == 2
    @test api.is_correspondence_of_PMC(CC)
    Phi = api.induced_hom(M, M, CC)
    _check_hom(api, Phi, M, M)
    @test matrix(api.lattice_part(Phi)) == swap
    @test matrix(api.torus_part(api.semi_abelian_part(Phi))) == swap
    _check_square(api, Phi)

    v = _vec(api, L, [2, -3])
    @test Phi(v) == _vec(api, L, [-3, 2])
    @test Phi(Phi(v)) == v
    R = G(T(2, 3), J(P - Q))
    image = Phi(R)
    @test !iszero(api.jacobian_part(R))
    @test parent(image) === G
    @test api.torus_part(image) == T(3, 2)
    @test divisor(api.jacobian_part(image)) == Pminus - Q
    @test api.jacobian_part(image) == -api.jacobian_part(R)
    @test api.jacobian_part(image) != api.jacobian_part(R)
    @test Phi(Phi(R)) == R

    # div((x-2)/(x+1)) = P + Pminus - 2Q. Its values at both
    # finite punctures are -2 and its value at infinity is 1.
    h = (x - 2) // (x + 1)
    principal = P + Pminus - 2 * Q
    @test divisor(h) == divisor(principal)
    zero_rep = G(T(-2, -2), J(principal))
    @test iszero(zero_rep)
    @test Phi(R + zero_rep) == image
    @test Phi(R + G(T(5, 7))) == image + Phi(G(T(5, 7)))
  end
end

# Integrated into OneMotiveHomTests; no replacement implementation methods.
# A dual motive may have new parents. Inspect the returned endpoints rather
# than constructing another dual(M) and requiring object identity.
function _check_dual_components(api, Hd, H)
  M1, M2 = domain(H), codomain(H)
  N2, N1 = domain(Hd), codomain(Hd)
  _check_hom(api, Hd, N2, N1)
  Phid = api.semi_abelian_part(Hd)
  @test domain(api.torus_part(Phid)) === api.torus(N2)
  @test codomain(api.torus_part(Phid)) === api.torus(N1)
  @test domain(api.jacobian_part(Phid)) === api.jacobian(N2)
  @test codomain(api.jacobian_part(Phid)) === api.jacobian(N1)
  @test rank(api.lattice(N2)) == dim(api.torus(M2))
  @test rank(api.lattice(N1)) == dim(api.torus(M1))
  @test dim(api.torus(N2)) == rank(api.lattice(M2))
  @test dim(api.torus(N1)) == rank(api.lattice(M1))
  @test dim(api.jacobian(N2)) == dim(api.jacobian(M2))
  @test dim(api.jacobian(N1)) == dim(api.jacobian(M1))
  @test matrix(api.lattice_part(Hd)) ==
    transpose(matrix(api.torus_part(api.semi_abelian_part(H))))
  @test matrix(api.torus_part(api.semi_abelian_part(Hd))) ==
    transpose(matrix(api.lattice_part(H)))
  _check_square(api, Hd)
end

# Object duality precedes morphism duality. These call the production methods;
# a failure in dual(C) is reported directly, without replacing that method.
function _dual_objects(api)
  function check_decorations(C, ps, ms)
    @test length(api.punctures(C)) == length(ps)
    @test length(api.marks(C)) == length(ms)
    for (actual, original) in ((api.punctures(C), ps), (api.marks(C), ms))
      for (Q, P) in zip(actual, original)
        @test parent(Q) === C
        # Point transport preserves the place at a singular plane point.
        @test Q == C(P)
        @test api.is_singular(Q) == api.is_singular(P)
        if api.is_singular(P)
          @test api.place(Q) == api.place(P)
        end
      end
    end
  end
  function check_canonical(M)
    C, L, G = api.curve(M), lattice(M), api.semi_abelian_part(M)
    @test M isa api.JacobianOneMotive
    @test api.curve(L) === C
    @test api.curve(G) === C
    @test domain(api.marking(M)) === L
    @test codomain(api.marking(M)) === G
    @test rank(L) == max(length(api.marks(C)) - 1, 0)
    @test dim(api.torus(G)) == max(length(api.punctures(C)) - 1, 0)
    ms = api.marks(C)
    expected = isempty(ms) ? api.GeometricPointDivisor[] :
      api.GeometricPointDivisor[P - ms[end] for P in ms[1:end-1]]
    @test basis(L) == expected
    for (e, D) in zip(api.vector_basis(L), expected)
      @test api.marking(M)(e) == G(D)
      @test parent(api.marking(M)(e)) === G
    end
  end

  @testset "Curve dual exchanges decorations and preserves the original" begin
    (; C, M) = _fixture(api; two_generators=true)
    ps, ms = copy(api.punctures(C)), copy(api.marks(C))
    D = dual(C)
    @test D isa api.PuncturedMarkedCurve
    @test function_field(D) === function_field(C)
    @test api.plane_equation(D) == api.plane_equation(C)
    check_decorations(D, ms, ps)
    check_decorations(C, ps, ms)
    @test api.jacobian_one_motive(C) === M
    E = dual(D)
    # Double duality is geometric: compare after explicit point transport.
    check_decorations(E, ps, ms)
    @test function_field(E) === function_field(C)
  end

  @testset "Motive dual has canonical marking and exchanges the two ranks" begin
    (; C, M) = _fixture(api; two_generators=true)
    ps, ms = copy(api.punctures(C)), copy(api.marks(C))
    N = dual(M)
    check_canonical(N)
    check_decorations(api.curve(N), ms, ps)
    @test rank(lattice(N)) == dim(api.torus(M))
    @test dim(api.torus(N)) == rank(lattice(M))
    @test dim(api.jacobian(N)) == dim(api.jacobian(M))
    R = dual(N)
    check_canonical(R)
    check_decorations(api.curve(R), ps, ms)
    @test rank(lattice(R)) == rank(lattice(M))
    @test dim(api.torus(R)) == dim(api.torus(M))
    check_decorations(C, ps, ms)
    @test api.jacobian_one_motive(C) === M
  end

  @testset "Generalized Jacobian dual keeps punctures as marks only" begin
    (; C, M, G) = _fixture(api; two_generators=true)
    ps, ms = copy(api.punctures(C)), copy(api.marks(C))
    N = dual(G)
    check_canonical(N)
    check_decorations(api.curve(N), api.GeometricPoint[], ps)
    @test rank(lattice(N)) == dim(api.torus(G))
    @test dim(api.torus(N)) == 0
    @test dim(api.jacobian(N)) == dim(api.jacobian(G))
    R = dual(N)
    check_canonical(R)
    check_decorations(api.curve(R), ps, api.GeometricPoint[])
    @test rank(lattice(R)) == 0
    @test dim(api.torus(R)) == dim(api.torus(G))
    check_decorations(C, ps, ms)
    @test api.jacobian_one_motive(C) === M
    @test api.semi_abelian_part(M) === G
  end

  @testset "Duality preserves the two distinct branches above a node" begin
    (; C) = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
    A, B = C(0, 0; index=1), C(0, 0; index=2)
    @test coordinates(A) == coordinates(B)
    @test A != B
    ps, ms = api.GeometricPoint[A], api.GeometricPoint[B]
    api.set_punctures_and_marks!(C; punctures=ps, marks=ms)
    D = dual(C)
    check_decorations(D, ms, ps)
    @test only(api.punctures(D)) != only(api.marks(D))
    check_decorations(dual(D), ps, ms)
    check_decorations(C, ps, ms)
  end
end

function _duality(api)
  @testset "Identity with lattice rank $r and torus rank $t" for (r, t) in
    ((0, 0), (2, 0), (0, 2), (1, 2))
    s = _line(api)
    C = s.C
    ps = t == 0 ? api.GeometricPoint[] :
      api.GeometricPoint[C(i, i) for i in 0:t]
    ms = r == 0 ? api.GeometricPoint[] :
      api.GeometricPoint[C(i, i) for i in 10:(10 + r)]
    M = _decorate(api, C; punctures=ps, marks=ms)
    H = identity(M)
    Hd = dual(H)
    _check_dual_components(api, Hd, H)
    @test matrix(api.lattice_part(Hd)) == identity_matrix(ZZ, t)
    @test matrix(api.torus_part(api.semi_abelian_part(Hd))) ==
      identity_matrix(ZZ, r)
  end

  @testset "Zero map reverses endpoints of different ranks" begin
    s, t = _line(api), _line(api)
    C, D = s.C, t.C
    M = _decorate(api, C;
      punctures=[C(0, 0), C(1, 1)],
      marks=[C(2, 2), C(3, 3), C(4, 4)])
    N = _decorate(api, D;
      punctures=[D(0, 0), D(1, 1), D(2, 2)],
      marks=[D(3, 3), D(4, 4)])
    CC = api.trivial_correspondence(C, D)
    H = api.induced_hom(M, N, CC)
    Hd = dual(H)
    _check_dual_components(api, Hd, H)
    @test size(matrix(api.lattice_part(Hd))) == (2, 1)
    @test size(matrix(api.torus_part(api.semi_abelian_part(Hd)))) == (1, 2)
    Gd = api.semi_abelian_part(domain(Hd))
    image = Hd(Gd(api.torus(Gd)(QQBarFieldElem[QQBar(2)])))
    @test parent(image) === api.semi_abelian_part(codomain(Hd))
    @test iszero(image)
  end

  @testset "Transpose matrices and checked general action" begin
    s = _line(api)
    C = s.C
    # x -> -x fixes 0, swaps +/-1, and swaps the two marks.
    # Taking -1 as the puncture pivot gives a nonsymmetric torus matrix.
    M = _decorate(api, C;
      punctures=[C(0, 0), C(1, 1), C(-1, -1)],
      marks=[C(2, 2), C(-2, -2)])
    sigma = api.punctured_marked_curve_morphism(C, C, (-s.x, -s.x))
    CC = api.irreducible_correspondence(identity(C), sigma)
    H = api.induced_hom(M, M, CC)
    Phi = api.semi_abelian_part(H)
    @test matrix(api.lattice_part(H)) == matrix(ZZ, 1, 1, [-1])
    @test matrix(api.torus_part(Phi)) == matrix(ZZ, [1 0; -1 -1])
    G = api.semi_abelian_part(M)
    checked = api.generalized_jacobian_morphism(G, G,
      api.torus_part(Phi), api.jacobian_part(Phi))
    Hchecked = api.one_motive_hom(M, M, checked, api.lattice_part(H))
    for (label, original) in (("induced", H), ("checked general", Hchecked))
      @testset "$label" begin
        Hd = dual(original)
        _check_dual_components(api, Hd, original)
        Phid = api.semi_abelian_part(Hd)
        # A non-induced dual requires the correction functions needed by its
        # public action. It may also legitimately recognize an induced map.
        @test api.is_induced(Phid) || !isnothing(api.structure_functions(Phid))
        Gd = api.semi_abelian_part(domain(Hd))
        td = api.torus(Gd)(QQBarFieldElem[QQBar(2)])
        image = Hd(Gd(td))
        @test parent(image) === api.semi_abelian_part(codomain(Hd))
        @test api.torus_part(image) == api.torus_part(Phid)(td)
        @test iszero(api.jacobian_part(image))
      end
    end
  end

  @testset "Order-four elliptic automorphism dualizes to its inverse" begin
    K, x = rational_function_field(QQBar, :omh_dual_x; cached=false)
    _, Y = polynomial_ring(K, :omh_dual_Y; cached=false)
    F, y = function_field(Y^2 - x^3 + x, :omh_dual_y; cached=false)
    C = api.punctured_marked_curve(F)
    M = _decorate(api, C;
      punctures=[C(0, 0), C(0, 1, 0)],
      marks=[C(1, 0), C(-1, 0)])
    i = sqrt(QQBar(-1))
    sigma = api.punctured_marked_curve_morphism(C, C, (-F(x), F(i) * y))
    CC = api.irreducible_correspondence(identity(C), sigma)
    H = api.induced_hom(M, M, CC)
    Hd = dual(H)
    _check_dual_components(api, Hd, H)
    jd = api.abelian_part(Hd)
    Jsource, Jtarget = domain(jd), codomain(jd)
    Csource, Ctarget = api.curve(Jsource), api.curve(Jtarget)
    a = sqrt(QQBar(6))
    P = Jsource(Csource(2, a) - Csource(0, 1, 0))
    inverse_image = Jtarget(Ctarget(-2, -i * a) - Ctarget(0, 1, 0))
    forward_image = Jtarget(Ctarget(-2, i * a) - Ctarget(0, 1, 0))
    @test inverse_image != forward_image
    @test jd(P) == inverse_image
  end
end


function runtests(api::Module=Main; groups=GROUPS, verbose::Bool=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  for group in selected
    group in GROUPS || throw(ArgumentError("Unknown group $group; choose from $GROUPS"))
  end
  isdefined(api,:OneMotiveHom) && isdefined(api,:one_motive_hom) ||
    throw(ArgumentError("Load the project and OneMotiveHom.jl before running this suite"))
  @testset verbose=verbose "OneMotiveHom" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__,Symbol("_",group))(api)
      end
    end
  end
end

end # module OneMotiveHomTests
