-- Upstream: statements/mo-482270.lean (declaration OMA.S_mo_482270.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_482270
import Mathlib

open OMA.S_mo_482270

theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  classical
  let e : ∀ (X Y : Type) (x0 : X), ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y) :=
    fun X Y x0 =>
    { toFun := fun f x => (f.toFun x.1).get
        (Option.isSome_iff_ne_none.mpr (fun h => x.2 (f.active x.1 h)))
      invFun := fun g => ⟨fun x => if h : x = x0 then none else some (g ⟨x, h⟩), by simp,
        fun x hx => by
          by_contra h
          simp [h] at hx⟩
      left_inv := fun f => by
        cases f with
        | mk t m a =>
          have : (fun x => if h : x = x0 then none else
              some ((t x).get (Option.isSome_iff_ne_none.mpr (fun h' => h (a x h'))))) = t := by
            funext x
            by_cases h : x = x0
            · simp [h, m]
            · simp [h]
          simp only [this]
      right_inv := fun g => by
        funext x
        simp [x.2] }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro X Y x0 f x
    simp [e]
  · intro X Y Z x0 g f
    funext x
    simp [e, compActive, optionMapActive]
  · intro X₁ X₂ Y x₁ x₂ h f
    funext x
    simp [e, compActive, restrictActive]
