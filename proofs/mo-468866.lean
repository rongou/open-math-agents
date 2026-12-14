import OMAStatements.S_mo_468866
import Mathlib

-- Problem: mo-468866
-- Upstream: https://mathoverflow.net/questions/468866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_468866

open AlgebraicTopology CategoryTheory OMA.S_mo_468866
open scoped Manifold ContDiff

universe u

theorem emptyTarget : ¬ (type_of% @OMA.S_mo_468866.main.{u}) := by
  intro h
  let : TopologicalSpace (PEmpty.{u+1}) := ⊥
  let : T2Space (PEmpty.{u+1}) := inferInstance
  let : SecondCountableTopology (PEmpty.{u+1}) := inferInstance
  let : ChartedSpace (EuclideanModel 0) (PEmpty.{u+1}) :=
    ChartedSpace.empty _ _
  let : IsManifold (𝓘(ℝ, EuclideanModel 0)) ∞ (PEmpty.{u+1}) := inferInstance
  obtain ⟨Y, tY, t2Y, scY, cY, mY, cpY, connY, f, _, _, _⟩ :=
    h 3 (by norm_num) 0 0 (PEmpty.{u+1}) 0
  let := tY
  let := connY
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact (f y).elim

end OMA.Aux_mo_468866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468866.main) := by
  exact OMA.Aux_mo_468866.emptyTarget
