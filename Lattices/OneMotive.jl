function jacobian_one_motive(C::PuncturedMarkedCurve)
  !isnothing(C.jacobian_motive) && return C.jacobian_motive

  puncs = punctures(C)
  mks   = marks(C)

  J = Jacobian(C)

  L_D = nothing
  if isempty(puncs) 
    L_D = divisor_lattice(C,GeometricPointDivisor[])
  else
    pivot = puncs[end]
    L_D = divisor_lattice(
      C,
      GeometricPointDivisor[P - pivot for P in puncs[1:end-1]];
      check = false
    )
  end
  T = dual(L_D)
  G = GeneralizedJacobian(J,T)

  L_E = nothing
  if isempty(mks)
    L_E = divisor_lattice(C, GeometricPointDivisor[])
  else
    pivot = mks[end]
    L_E = divisor_lattice(
      C,
      GeometricPointDivisor[P - pivot for P in mks[1:end-1]];
      check = false
    )
  end

  marking = standard_marking(L_E,G)

  C.jacobian_motive = JacobianOneMotive(L_E, G, marking)
  return C.jacobian_motive
end


#you left off here: fix this mess: 
#defining the dual like this is fine but 
#you allow general constructions of one motives
#also: generalized jacobian is only constructed from
#punctures and the curve. but the generality you assume here 
#for one motives also give the idea you can do this for 
#generalized jacobians: FOOLISH
function Hecke.dual(M::JacobianOneMotive)
  C = curve(M)
  Cdual = dual(C)
  return jacobian_one_motive(Cdual)
end

function Hecke.dual(G::GeneralizedJacobian)
  Cdual = dual(curve(G))
  set_punctures_and_marks!(Cdual; marks = marks(Cdual))
  return jacobian_one_motive(Cdual)
end

######################################################################

function Base.show(io::IO, M::JacobianOneMotive)
  print(io,"Jacobian 1-motive")
end

function Base.show(io::IO, ::MIME"text/plain", M::JacobianOneMotive)
  println(io, "Jacobian 1-motive given by the data")
  show(io, MIME"text/plain"(), lattice(M))
  println(io)
  println(io, "and")
  show(io, MIME"text/plain"(), semi_abelian_part(M))
  println(io, "With the obvious marking")
end


######################################################################

function dimension_invariants(M::AbstractOneMotive)
  return (rank(lattice(M), dim(torus(M))), dim(abelian_core(M)))
end

function Base.:(==)(M1::AbstractOneMotive, M2::AbstractOneMotive)
  return (
    lattice(M1) == lattice(M2) && 
    semi_abelian_part(M1) == semi_abelian_part(M2) &&
    marking(M1) == marking(M2)
  )
end

is_baker(M::AbstractOneMotive) = iszero(abelian_core)
is_of_second_kind(M::AbstractOneMotive) = iszero(torus(M))
is_of_third_kind(M::AbstractOneMotive) = iszero(lattice(M))

semi_abelian_part(M::JacobianOneMotive) = M.generalized_jacobian
abelian_core(M::JacobianOneMotive) = abelian_core(semi_abelian_part(M))
Hecke.lattice(M::JacobianOneMotive) = M.lattice
marking(M::JacobianOneMotive) = M.marking
curve(M::JacobianOneMotive) = curve(lattice(M))
torus(M::JacobianOneMotive) = torus(semi_abelian_part(M))
jacobian(M::JacobianOneMotive) = abelian_core(M)
punctures(M::JacobianOneMotive) = puncutres(curve(M))
marks(M::JacobianOneMotive) = marks(curve(M))
Hecke.function_field(M::JacobianOneMotive) = function_field(curve(M))
Base.getindex(M::JacobianOneMotive, i::Int) = [
  lattice(M),
  semi_abelian_part(M)
][i]