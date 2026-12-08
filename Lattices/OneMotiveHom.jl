function one_motive_hom(
  M1::AbstractOneMotive,
  M2::AbstractOneMotive,
  phi::GeneralizedJacobianHom,
  f::LatticeHom;
  check::Bool = true
)
  @assert domain(f) === lattice(M1)
  @assert codomain(f) === lattice(M2)
  @assert domain(phi) === semi_abelian_part(M1)
  @assert codomain(phi) === semi_abelian_part(M2)

  !check && return OneMotiveHom(M1,M2,phi,f)

  m1 = marking(M1)
  m2 = marking(M2)
  L1 = lattice(M1)

  for e in vector_basis(L1)
    A = (m2(f(e)) == phi(m1(e)))
    A || throw(ArgumentError(
      "The supplied data does not define a morphism of 1-motives"
    ))
  end

  return OneMotiveHom(M1,M2,phi,f)

end

function induced_hom(M1::JacobianOneMotive, M2::JacobianOneMotive, CC::Correspondence)

  @assert curve(M1) === domain(CC)
  @assert curve(M2) === codomain(CC)
  
  is_correspondence_of_MC(CC) ||
  throw(ArgumentError("Not a correspondence of *marked* curves"))

  G1 = semi_abelian_part(M1)
  G2 = semi_abelian_part(M2)

  semi_ab_part = induced_hom(G1,G2,CC)

  L1 = lattice(M1)
  L2 = lattice(M2)
  lattice_part = induced_map(L1,L2,CC;check=false)

  return one_motive_hom(M1,M2,semi_ab_part,lattice_part;check=true)
end

induced_hom(
  M1::JacobianOneMotive,
  M2::JacobianOneMotive,
  CC::IrreducibleCorrespondence
) = induced_hom(M1, M2, correspondence(CC))

function Hecke.dual(PHI::OneMotiveHom)
  M1vee = dual(domain(PHI))
  M2vee = dual(codomain(PHI))

  LD1 = lattice(M1vee)
  LD2 = lattice(M2vee)
  f_t = hom(LD2, LD1, matrix(dual(torus(PHI))))

  TE1 = torus(M1vee)
  TE2 = torus(M2vee)
  g_t = hom(TE2,TE1,matrix(dual(lattice(PHI))))

  C1vee = curve(M1vee)
  C2vee = curve(M2vee)
  CCt = transpose(correspondence(abelian_part(PHI)))
  data=Tuple{Int,IrreducibleCorrespondence}[]
  for (n,C) in factor(CCt)
    p,q = functions(C)
    pvee = punctured_marked_curve_morphism(domain(p), C2vee, images(p))
    qvee = punctured_marked_curve_morphism(domain(q), C1vee, images(q))
    push!(data, (n,irreducible_correspondence(pvee,qvee)))
  end

  CCvee = correspondence(data,C2vee,C1vee)
  G2vee = semi_abelian_part(M2vee)
  G1vee = semi_abelian_part(M1vee)
  phivee = jacobian_hom(jacobian(G2vee), jacobian(G1vee), CCvee)

  Phivee = generalized_jacobian_morphism(
    G2vee,
    G1vee,
    g_t,
    phivee; check = true
  )

  return one_motive_hom(
    M2vee, M1vee, Phivee, f_t; check = true
  )
end

function Hecke.identity(M::AbstractOneMotive)
  id = identity(curve(M))
  Cid = irreducible_correspondence(id,id)
  return induced_hom(M,M,Cid)
end

##################################################################

function Base.show(io::IO, PHI::OneMotiveHom)
  print(io, "Morphism of 1-motives")
end

##################################################################

function lattice_action(PHI::OneMotiveHom, v::AbstractLatticeElem)
  @assert parent(v) === lattice(domain(PHI))
  return lattice_part(PHI)(v)
end

function semi_ab_var_action(PHI::OneMotiveHom, P::GeneralizedJacobianPoint)
  @assert parent(P) === semi_abelian_part(domain(PHI))
  return semi_abelian_part(PHI)(P)
end

(PHI::OneMotiveHom)(v::AbstractLatticeElem) = lattice_action(PHI, v)
(PHI::OneMotiveHom)(v::GeneralizedJacobianPoint) = semi_ab_var_action(PHI, v)

Hecke.domain(PHI::OneMotiveHom) = PHI.domain
Hecke.codomain(PHI::OneMotiveHom) = PHI.codomain
lattice_part(PHI::OneMotiveHom) = PHI.lattice_part
Hecke.lattice(PHI::OneMotiveHom) = lattice_part(PHI)
semi_abelian_part(PHI::OneMotiveHom) = PHI.semi_abelian_part
torus_part(PHI::OneMotiveHom) = torus_part(semi_abelian_part(PHI))
torus(PHI::OneMotiveHom) = torus_part(PHI)
Base.getindex(PHI::OneMotiveHom, i::Int) = [
  lattice_part(PHI),
  semi_abelian_part(PHI)
][i]
abelian_part(PHI::OneMotiveHom) = jacobian_part(semi_abelian_part(PHI))

