##############
#CONSTRUCTORS#
##############

function generalized_jacobian(C::PuncturedMarkedCurve)
  return semi_abelian_part(jacobian_one_motive(C))
end

function generalized_jacobian(
  F::Union{AbstractAlgebra.Generic.FunctionField, MPolyRingElem}, 
  punctures::Vector{GeometricPoint}
)
  C = punctured_marked_curve(F)
  set_punctures_and_marks!(C; punctures = punctures)
  return generalized_jacobian(C)
end

function generalized_jacobian(J::Jacobian)
  L = divisor_lattice(curve(J), GeometricPointDivisor[])
  return GeneralizedJacobian(J,dual(L))
end

function generalized_jacobian_point(G::GeneralizedJacobian, P::TorusPoint, E::JacobianPoint; check = true)
  @assert parent(E) === jacobian(G)
  @assert parent(P) === torus(G)
  if check
    DE = divisor(E)
    if !isnothing(DE.support_and_coeff)
      supp_D = support(puncture_divisor(G))
      !any(P -> any(Q -> Q == P, supp_D), support(DE)) || 
      throw(ArgumentError("The divisor has support on the punctures"))
    else
      D = divisor(puncture_divisor(G))
      DDE = divisor(DE)
      iszero(gcd(D, lcm(DDE, -DDE))) || 
      throw(ArgumentError("The divisor has support on the punctures"))
    end
    
  end
  Q = GeneralizedJacobianPoint()
  Q.parent = G
  Q.torus_part = P
  Q.jacobian_part = E
  return Q
end

function (G::GeneralizedJacobian)(P::TorusPoint, E::JacobianPoint; check = true)
  return generalized_jacobian_point(G,P,E; check = check)
end

function (G::GeneralizedJacobian)(P::TorusPoint)
  return G(P, zero(jacobian(G)); check = false)
end

function (G::GeneralizedJacobian)(E::JacobianPoint)
  return G(one(torus(G)), E)
end

function (G::GeneralizedJacobian)(E::GeometricPointDivisor)
  return G(jacobian(G)(E))
end

######################################################################

function Base.show(io::IO, G::GeneralizedJacobian)
  println(io, "Generalized Jacobian:")
  println(io, "Extension of the Jacobian of")
  C = curve(G)
  println(io, "  C : $(plane_equation(C)) = 0")
  T = torus(G)
  println(io, "By a torus of dimension $(dim(T))).")
end

function Base.show(io::IO, P::GeneralizedJacobianPoint)
  println(io, "(")
  println(io)
  c = coordinates(torus_part(P))
  print(io, "(", join(c, ", "), ")")
  println(io, ",")
  println(io)
  show(io, MIME"text/plain"(), divisor(jacobian_part(P)))
  println(io)
  println(io)
  print(io, ")")
end

######################################################################

function move_away_with_data(
  P::GeneralizedJacobianPoint,
  S1::Vector{GeometricPoint},
  S2::Vector{GeometricPoint}
)
  Q,a = move_away_with_data(jacobian_part(P), S1, S2)
  G = parent(P)
  T = torus(G)
  div_basis = basis(dual(T))

  t = torus_part(P)
  new_t = t * T(QQBarFieldElem[evaluate(a,B) for B in div_basis])

  return G(new_t, Q), a 
end

function move_away(
  P::GeneralizedJacobianPoint,
  S1::Vector{GeometricPoint},
  S2::Vector{GeometricPoint}
)
  return move_away_with_data(P,S1,S2)[1]
end

Base.zero(G::GeneralizedJacobian) = generalized_jacobian_point(G, one(torus(G)), zero(jacobian(G)); check = false)
Base.zero(P::GeneralizedJacobianPoint) = zero(parent(P))

function iszero_with_data(P::GeneralizedJacobianPoint)
  A,f = iszero_with_data(P[2])

  if !A
    return A,nothing
  end

  G = parent(P)
  T = torus(G)
  puncs = punctures(G)

  isempty(puncs) && return A,nothing

  f_at_pivot = evaluate(f,puncs[end])
  constant_pivot = T(QQBarFieldElem[f_at_pivot for _ in (1:dim(T))])
  f_at_other_pts = T(QQBarFieldElem[evaluate(f,P) for P in puncs[1:end - 1]])

  return P[1] == f_at_other_pts // constant_pivot, f
end

Base.iszero(P::GeneralizedJacobianPoint) = iszero_with_data(P)[1]

function Base.:+(P::GeneralizedJacobianPoint, Q::GeneralizedJacobianPoint)
  @assert parent(P) === parent(Q) 
  G = parent(P)
  #the check is false because we know that P and Q have support disjoint from the punctures
  return G(P[1] * Q[1], P[2] + Q[2]; check = false) 
end

function Base.:-(P::GeneralizedJacobianPoint)
  #the check is false because we know that P has support disjoint from the punctures
  return parent(P)(inv(P[1]), -P[2]; check = false)
end

Base.:-(P::GeneralizedJacobianPoint, Q::GeneralizedJacobianPoint) = P + (-Q)

Base.:(==)(P::GeneralizedJacobianPoint, Q::GeneralizedJacobianPoint) = parent(P) === parent(Q) && iszero(P - Q)
is_equal_with_data(P::GeneralizedJacobianPoint, Q::GeneralizedJacobianPoint) = iszero_with_data(P - Q)

function Base.:*(n::Int, P::GeneralizedJacobianPoint)
  #the check is false because we know that P has support disjoint from the punctures
  return parent(P)(P[1]^n, n * P[2]; check = false)
end

Base.:*(P::GeneralizedJacobianPoint, n::Int) = n * P
Base.:*(n::ZZRingElem, P::GeneralizedJacobianPoint) = Int(n) * P

function assure_has_structure(G::GeneralizedJacobian)
  !isnothing(G.structure_morphism) && return 
  G.structure_morphism = extension_structure(torus(G), jacobian(G))
end

function extension_structure(G::GeneralizedJacobian)
  assure_has_structure(G)
  return G.structure_morphism
end

function assure_has_puncture_divisor(G::GeneralizedJacobian)
  if !isnothing(G.puncture_divisor)
    return
  end
  G.puncture_divisor = sum(P for P in punctures(G); init = trivial_divisor(curve(G)))
end

function puncture_divisor(G::GeneralizedJacobian)
  assure_has_puncture_divisor(G)
  return G.puncture_divisor
end

Base.getindex(P::GeneralizedJacobianPoint, i::Int) = [torus_part(P), jacobian_part(P)][i]

jacobian_part(P::GeneralizedJacobianPoint) = P.jacobian_part
torus_part(P::GeneralizedJacobianPoint) = P.torus_part
Hecke.parent(P::GeneralizedJacobianPoint) = P.parent

abelian_core(G::GeneralizedJacobian) = G.jacobian_core
jacobian(G::GeneralizedJacobian) = abelian_core(G)
curve(G::GeneralizedJacobian) = curve(jacobian(G))
Hecke.function_field(G::GeneralizedJacobian) = function_field(abelian_core(G))
Hecke.function_field(P::GeneralizedJacobianPoint) = function_field(parent(P))
torus(G::GeneralizedJacobian) = G.torus_part
Hecke.lattice(G::GeneralizedJacobian) = dual(torus(G))
Hecke.dim(G::GeneralizedJacobian) = dim(abelian_core(G)) + dim(torus(G))
curve(G::GeneralizedJacobian) = curve(jacobian(G))
punctures(G::GeneralizedJacobian) = punctures(curve(G))
elem_type(G::GeneralizedJacobian) = GeneralizedJacobianPoint