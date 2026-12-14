import OMAStatements.S_mo_256001
import Mathlib

namespace OMA.P_mo_256001
open OMA.S_mo_256001

def M0 : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0}, {0, 1}), ({1}, {1, 2}), ({2}, {2, 3}), ({0, 2}, {0, 2, 3}), ({1, 3}, {0, 1, 3})}

def pot (σ : Finset (Fin 4)) : ℕ :=
  if σ = {0} then 6 else if σ = {1} then 4 else if σ = {2} then 2 else if σ = {3} then 0
  else if σ = {0, 1} then 5 else if σ = {0, 2} then 9 else if σ = {0, 3} then 7
  else if σ = {1, 2} then 3 else if σ = {1, 3} then 9 else if σ = {2, 3} then 1
  else if σ = {0, 1, 2} then 10 else if σ = {0, 1, 3} then 8 else if σ = {0, 2, 3} then 8
  else if σ = {1, 2, 3} then 10 else 0

instance (σ τ : Finset (Fin 4)) : Decidable (IsHasseEdge σ τ) := by
  unfold IsHasseEdge IsCell; infer_instance

instance (M : Finset (Finset (Fin 4) × Finset (Fin 4))) (x y : Finset (Fin 4)) :
    Decidable (Arrow M x y) := by
  unfold Arrow; infer_instance

instance (M : Finset (Finset (Fin 4) × Finset (Fin 4))) : Decidable (IsMatching M) :=
  have h1 : Decidable (∀ e ∈ M, IsHasseEdge e.1 e.2) := inferInstance
  have h2 : Decidable (∀ e ∈ M, ∀ f ∈ M,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) := inferInstance
  @instDecidableAnd _ _ h1 h2

lemma pot_dec : ∀ x y : Finset (Fin 4), Arrow M0 x y → pot y < pot x := by
  decide +kernel

lemma acyc : IsAcyclic M0 := by
  intro x h
  have : ∀ a b, Relation.TransGen (Arrow M0) a b → pot b < pot a := by
    intro a b hab
    induction hab with
    | single h => exact pot_dec _ _ h
    | tail _ h ih => exact lt_trans (pot_dec _ _ h) ih
  exact lt_irrefl _ (this x x h)

lemma only_ext : ∀ e : Finset (Fin 4) × Finset (Fin 4), IsHasseEdge e.1 e.2 → e ∉ M0 →
    IsMatching (insert e M0) → e = ({3}, {0, 3}) := by
  decide +kernel

lemma cyc : Relation.TransGen (Arrow (insert ({3}, {0, 3}) M0)) {3} {3} := by
  have s : ∀ a b : Finset (Fin 4), Arrow (insert ({3}, {0, 3}) M0) a b →
      Relation.TransGen (Arrow (insert ({3}, {0, 3}) M0)) a b := fun _ _ h => .single h
  refine .trans (s {3} {0, 3} (by decide +kernel)) ?_
  refine .trans (s {0, 3} {0} (by decide +kernel)) ?_
  refine .trans (s {0} {0, 1} (by decide +kernel)) ?_
  refine .trans (s {0, 1} {1} (by decide +kernel)) ?_
  refine .trans (s {1} {1, 2} (by decide +kernel)) ?_
  refine .trans (s {1, 2} {2} (by decide +kernel)) ?_
  refine .trans (s {2} {2, 3} (by decide +kernel)) ?_
  exact s {2, 3} {3} (by decide +kernel)

theorem key : ∃ M : Finset (Finset (Fin 4) × Finset (Fin 4)),
    IsMaximalAcyclicMatching M ∧ ¬ IsPerfect M ∧
      numCritical M 0 = 1 ∧ numCritical M 1 = 1 ∧ numCritical M 2 = 2 := by
  have h1 : numCritical M0 1 = 1 := by decide +kernel
  refine ⟨M0, ⟨by decide +kernel, acyc, ?_⟩, ?_, by decide +kernel, h1, by decide +kernel⟩
  · intro e he hn hm hac
    have := only_ext e he hn hm
    subst this
    exact hac _ cyc
  · intro hp
    have := hp 1 (by norm_num)
    rw [h1] at this
    simp [bettiS2] at this

end OMA.P_mo_256001

theorem OMA.solution : type_of% @OMA.S_mo_256001.main := OMA.P_mo_256001.key
