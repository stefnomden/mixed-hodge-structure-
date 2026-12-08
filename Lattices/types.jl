abstract type AbstractOneMotive end
abstract type AbstractSemiAbVar <: AbstractOneMotive end
abstract type AbstractAbVar <: AbstractSemiAbVar end
abstract type AbstractLattice <: AbstractOneMotive end

mutable struct LatticeHom{S <: AbstractLattice, T <: AbstractLattice}

  domain::S
  codomain::T

  group_hom::FinGenAbGroupHom 

  function LatticeHom{S,T}() where {S<:AbstractLattice, T<:AbstractLattice}
    f = new{S,T}()
    return f
  end
end

mutable struct Torus{S <: AbstractLattice}

  character_lattice::S

  function Torus{S}() where {S <: AbstractLattice}
    return new{S}()
  end

end 

#We cache tori because they are constructed using a lattice
#this way, for a Torus T, dual(dual(T)) === T returns true.
const torus_cache = IdDict{AbstractLattice, Torus}()

MatType = Matrix{QQBarFieldElem}

mutable struct TorusPoint
  vector_realisation::MatType
  parent::Torus

  function TorusPoint()
    return new()
  end
end 

mutable struct TorusHom{S <: Torus, T <: Torus}

  domain::S
  codomain::T

  representing_matrix::ZZMatrix

  function TorusHom{S,T}() where {S <: Torus, T <: Torus}
    return new{S,T}()
  end
end 

#jacobian hom / abstractabvar hom here

abstract type AbstractGeometricPoint end

mutable struct PuncturedMarkedCurve
  plane_equation::MPolyRingElem
  function_field::AbstractAlgebra.Generic.FunctionField
  marks::Vector{<:AbstractGeometricPoint}
  punctures::Vector{<:AbstractGeometricPoint}
  jacobian_motive::Union{Nothing, AbstractOneMotive}
  function PuncturedMarkedCurve(
    C::MPolyRingElem,
    F::AbstractAlgebra.Generic.FunctionField;
    marks::Vector{<:AbstractGeometricPoint} = GeometricPoint[], 
    punctures::Vector{<:AbstractGeometricPoint} = GeometricPoint[]
  )
    return new(C,F,marks,punctures,nothing)
  end
end

mutable struct PuncturedMarkedCurveMorphism{
    S <: PuncturedMarkedCurve,
    T <: PuncturedMarkedCurve
}
  domain::S
  codomain::T
  images::NTuple{2, AbstractAlgebra.Generic.FunctionFieldElem}
  coordinates::Union{Nothing,NTuple{3, MPolyRingElem}}
end 

mutable struct GeometricPoint <: AbstractGeometricPoint
  is_singular::Bool
  is_infinite::Bool
  place::Union{Nothing, Hecke.GenOrdIdl}
  associated_places::Union{Nothing, Vector{Hecke.GenOrdIdl}}
  parent_object::PuncturedMarkedCurve
  coordinates::NTuple{3, QQBarFieldElem}
  ev::Union{Nothing, MapFromFunc{<:AbstractAlgebra.Generic.FunctionField, QQBarField}}

  function GeometricPoint()
    P = new()
    P.place = nothing
    P.ev = nothing
    P.associated_places = nothing
    return P
  end
end

mutable struct GeometricPointDivisor
  parent::PuncturedMarkedCurve
  support_and_coeff::Union{Nothing, Vector{Tuple{<:Int,GeometricPoint}}}
  ideal_divisor::Union{Nothing, Divisor}
  function GeometricPointDivisor(
    C::PuncturedMarkedCurve,
  )
    return new(C,nothing,nothing)
  end
end

mutable struct Jacobian <: AbstractAbVar
  curve::PuncturedMarkedCurve
end 

mutable struct JacobianPoint
  parent::Jacobian
  divisor_representation::GeometricPointDivisor
  is_principal_with_data::Tuple{Union{Nothing, Bool}, Union{Nothing, AbstractAlgebra.Generic.FunctionFieldElem}}
  function JacobianPoint()
    P = new()
    P.is_principal_with_data = (nothing, nothing)
    return P
  end
end 

#A correspondence between C1 and C2 is a triple (C,f1,f2)
#such that C is irreducible and fi : C -> Ci non-constant
mutable struct IrreducibleCorrespondence
  f1::PuncturedMarkedCurveMorphism
  f2::PuncturedMarkedCurveMorphism
end

#with notation as above, domain is C1 and codomain is C2
mutable struct Correspondence
  data::Vector{Tuple{Int, IrreducibleCorrespondence}}
  domain::PuncturedMarkedCurve
  codomain::PuncturedMarkedCurve
end

mutable struct JacobianHom
  domain::Jacobian
  codomain::Jacobian
  correspondence::Union{Nothing,Correspondence}
  function JacobianHom(
    domain::Jacobian,
    codomain::Jacobian
  )
    return new(domain,codomain,nothing)
  end
end


abstract type AbstractLatticeElem end

mutable struct DivisorLattice <: AbstractLattice
  divisor_basis::Vector{GeometricPointDivisor}
  curve::PuncturedMarkedCurve
  basis_support::Union{Nothing,Vector{GeometricPoint}}
  function DivisorLattice(basis,C)
    return new(basis,C,nothing)
  end
end 

mutable struct DivisorLatticeElem <: AbstractLatticeElem

  divisor_realisation::Union{Nothing, <:GeometricPointDivisor}
  divisor_summands::Union{Nothing, Vector{Tuple{<:GeometricPointDivisor, Int}}}
  parent::DivisorLattice

  #elements of the lattice Z^n are represented by row vectors
  vector_realisation::ZZMatrix

  function DivisorLatticeElem()
    return new()
  end

end 

abstract type AbstractMarking end

mutable struct GeneralizedJacobian <: AbstractSemiAbVar
  jacobian_core::Jacobian
  torus_part::Torus
  structure_morphism::Union{Nothing, AbstractMarking}
  puncture_divisor::Union{Nothing, GeometricPointDivisor}
  function GeneralizedJacobian(
    J::Jacobian,
    T::Torus,
  )
    return new(J, T, nothing, nothing)
  end
end

mutable struct GeneralizedJacobianPoint
  parent::GeneralizedJacobian
  torus_part::TorusPoint
  jacobian_part::JacobianPoint
  function GeneralizedJacobianPoint()
    P = new()
    return P
  end
end

mutable struct GeneralizedJacobianHom
  domain::GeneralizedJacobian
  codomain::GeneralizedJacobian
  torus_hom::TorusHom
  jacobian_hom::JacobianHom
  is_induced::Bool
  functions::Union{Nothing,Vector{AbstractAlgebra.Generic.AbsSimpleFunctionFieldElem}}
  function GeneralizedJacobianHom(G1,G2,f,phi)
    return new(G1,G2,f,phi,false,nothing)
  end
end

mutable struct MarkingMorphism{S <: AbstractLattice, T <: AbstractSemiAbVar} <: AbstractMarking
  domain::S
  codomain::T
  images::Union{Vector{GeneralizedJacobianPoint}, Vector{JacobianPoint}}
  function MarkingMorphism(domain::S,codomain::T) where {
    S <: AbstractLattice, 
    T <: AbstractSemiAbVar
  }
    return new{S,T}(domain,codomain)
  end
end 

mutable struct JacobianOneMotive <: AbstractOneMotive
  lattice::DivisorLattice
  generalized_jacobian::Union{GeneralizedJacobian, Jacobian}
  marking::MarkingMorphism{DivisorLattice}
end

mutable struct OneMotiveHom
  domain::AbstractOneMotive
  codomain::AbstractOneMotive
  semi_abelian_part::GeneralizedJacobianHom
  lattice_part::LatticeHom
end