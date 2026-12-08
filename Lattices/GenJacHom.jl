###############
# Construtors #
###############

function generalized_jacobian_morphism(
  G1::GeneralizedJacobian,
  G2::GeneralizedJacobian,
  f::TorusHom,
  phi::JacobianHom;
  check::Bool = true
)
  @assert domain(f) === torus(G1)
  @assert codomain(f) === torus(G2)
  @assert domain(phi) === jacobian(G1)
  @assert codomain(phi) === jacobian(G2)

  if check
    #L2 isa DivisorLattice by definition of GeneralizedJacobian
    L2 = dual(torus(G2))
    f_t = dual(f)
    phi_t = dual(phi)
    m1 = extension_structure(G1)
    m2 = extension_structure(G2)
    base = vector_basis(L2)
    funcs = AbstractAlgebra.Generic.AbsSimpleFunctionFieldElem[]

    for e in base
      A,u = is_equal_with_data(
        m1(f_t(e)),
        phi_t(m2(e))
      )
      A || throw(ArgumentError("This data does not define a morphism"))
      push!(funcs, u)
    end

  end

  Phi = GeneralizedJacobianHom(G1,G2,f,phi)
  if check 
    Phi.functions = funcs
  end
  return Phi
end

function induced_hom(G1::GeneralizedJacobian, G2::GeneralizedJacobian, CC::Correspondence)
  is_correspondence_of_PC(CC) || 
  throw(ArgumentError("Not a correspondence of *punctured* curves"))

  @assert domain(CC) === curve(G1)
  @assert codomain(CC) === curve(G2)

  L1 = dual(torus(G1))
  L2 = dual(torus(G2))

  #the check is false because is_correspondence_of_PC 
  #assures that the morphism is defined
  t = dual(induced_map(L2, L1, transpose(CC); check = false)) #T1 -> T2

  phi= generalized_jacobian_morphism(
    G1, G2, t,
    jacobian_hom(jacobian(G1), jacobian(G2), CC);
    check = false
  )
  phi.is_induced = true
  return phi
end

induced_hom(
  G1::GeneralizedJacobian, 
  G2::GeneralizedJacobian, 
  CC::IrreducibleCorrespondence
) = induced_hom(G1,G2,correspondence(CC))

function Hecke.identity(G::GeneralizedJacobian)
  id = identity(curve(G))
  Cid = irreducible_correspondence(id,id)
  return induced_hom(G,G,Cid)
end

function zero_map(G1::GeneralizedJacobian, G2::GeneralizedJacobian)
  CC = trivial_correspondence(curve(G1), curve(G2))
  return induced_hom(G1, G2, CC)
end

######################################################################################

function Base.show(io::IO, phi::GeneralizedJacobianHom)
  println(io, "Morphism of generalized jacobians")
end

function Base.show(io::IO, ::MIME"text/plain", phi::GeneralizedJacobianHom)
  println(io, "Morphism of generalized jacobians. From")
  show(io, domain(phi))
  println(io, "to")
  show(io,codomain(phi))
end

######################################################################################

function action_on_points(phi::GeneralizedJacobianHom, P::GeneralizedJacobianPoint)
  @assert parent(P) === domain(phi)
  is_induced(phi) && return action_on_points_induced(phi,P)
  isnothing(structure_functions(phi)) && 
  throw(ArgumentError("The input function is faulty"))

  G1 = domain(phi)
  G2 = codomain(phi)

  S1 = punctures(G1)
  S2 = punctures(G2)

  CC = correspondence(jacobian_part(phi))

  #should probably use some sort of cache to not 
  #have to do this calculation for every point
  sets = Vector{GeometricPoint}[
    p(preimage(q,S2)) for (p,q) in functions.(support(CC))
  ]

  S = copy(S1)
  
  for R in vcat(sets...)
    any(Q -> R == Q, S) && continue
    push!(S, R)
  end

  Ptilde = move_away(P,S1,S)
  funcs = structure_functions(phi)

  xi = jacobian_part(Ptilde)
  xi_div = divisor(xi)
  min_xi_div = -xi_div
  #-xi because we want to take the inverse
  ev_u_inv = torus(G2)(QQBarFieldElem[evaluate(u,min_xi_div) for u in funcs])
  im_t = torus_part(phi)(torus_part(Ptilde)) * ev_u_inv

  return G2(im_t, jacobian_part(phi)(xi))
end

function action_on_points_induced(phi::GeneralizedJacobianHom, P::GeneralizedJacobianPoint)
  is_induced(phi) || throw(ErrorException("not yet implemented for non-induced maps")) 
  @assert parent(P) === domain(phi)
  t = torus_part(P)
  Q = jacobian_part(P)

  m = torus_part(phi)
  f = jacobian_part(phi)

  return codomain(phi)(m(t), f(Q))
end

(phi::GeneralizedJacobianHom)(P::GeneralizedJacobianPoint) = action_on_points(phi,P)
(phi::GeneralizedJacobianHom)(P::Union{JacobianPoint, TorusPoint}) = action_on_points(phi,domain(phi)(P))

is_induced(phi::GeneralizedJacobianHom) = phi.is_induced
Hecke.domain(phi::GeneralizedJacobianHom) = phi.domain
Hecke.codomain(phi::GeneralizedJacobianHom) = phi.codomain
structure_functions(phi::GeneralizedJacobianHom) = phi.functions
torus_part(phi::GeneralizedJacobianHom) = phi.torus_hom
jacobian_part(phi::GeneralizedJacobianHom) = phi.jacobian_hom