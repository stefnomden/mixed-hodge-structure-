function Base.show(io::IO, phi::MarkingMorphism)
  s = typeof(codomain(phi)) <: AbstractAbVar ? "abelian variety" : "semi abelian variety" 
  println(io, "Marking on a $(dim(codomain(phi)))-dimensional $(s)")
  println(io, "by a rank $(rank(domain(phi))) lattice.")
end


function extension_structure(L::DivisorLattice, J::Jacobian)
  #this function constructs the structure morphism L -> J which defines 
  #the element in Ext1(J,Hom(L,Gm)). When L is a divisor lattice, this map 
  #is obvious.
  @assert curve(L) === curve(J)
  phi = MarkingMorphism(L,J)
  divisors = basis(L)
  phi.images = JacobianPoint[J(D) for D in divisors]
  return phi
end

extension_structure(T::Torus, J::Jacobian) = extension_structure(dual(T), J)

function standard_marking(L::DivisorLattice, G::Union{Jacobian,GeneralizedJacobian})
  @assert curve(L) === curve(G)
  phi = MarkingMorphism(L,G)
  divisors = basis(L)
  phi.images = elem_type(G)[G(D) for D in divisors]
  return phi
end


function (phi::MarkingMorphism)(v::AbstractLatticeElem)
  @assert domain(phi) === parent(v)
  v_crd = coordinates(v)
  A = codomain(phi)
  return sum(a * P for (a,P) in zip(v_crd, images(phi)); init = zero(A))
end

function Base.:(==)(m1::MarkingMorphism, m2::MarkingMorphism)
  domain(m1) === domain(m2) || return false
  codomain(m1) === codomain(m2) || return false
  im1,im2 = images(m1), images(m2)
  all(any(Q -> Q == P, im2) for P in im1) || return false
  all(any(Q -> Q == P, im1) for P in im2) || return false
  return true
end

images(phi::MarkingMorphism) = phi.images
Hecke.domain(phi::MarkingMorphism) = phi.domain
Hecke.codomain(phi::MarkingMorphism) = phi.codomain