import OMAStatements.S_mo_150490
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace OMA.MutualInverseCounterexample
open OMA.S_mo_150490
abbrev End3 := Function.End (Fin 3)
def f : End3 := fun x => if x = 0 then 1 else 0
def g : End3 := fun x => if x = 1 then 0 else 2
def generators : Set End3 := {f, g}
def carrier := Submonoid.closure generators
def a (_:Fin 1):carrier := ⟨f, Submonoid.subset_closure (by simp [generators])⟩
def b (_:Fin 1):carrier := ⟨g, Submonoid.subset_closure (by simp [generators])⟩
theorem generated : Submonoid.closure (Set.range a ∪ Set.range b) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨u,hu⟩ -
  refine Submonoid.closure_induction (motive := fun v hv => (⟨v,hv⟩:carrier) ∈ Submonoid.closure (Set.range a ∪ Set.range b)) ?_ (Submonoid.closure _).one_mem (fun _ _ _ _ hv' hw' => (Submonoid.closure _).mul_mem hv' hw') hu
  intro v hv; simp only [generators,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl
  · exact Submonoid.subset_closure (Or.inl ⟨0,rfl⟩)
  · exact Submonoid.subset_closure (Or.inr ⟨0,rfl⟩)
theorem no_commute (i:Fin 1) : ¬ Commute (a i) (b i) := by
  intro h; exact (by decide:(1:Fin 3)≠2) (congrArg (fun z:carrier => z.val 1) h.eq)
theorem no_identity (i:Fin 1) : a i * b i ≠ 1 ∧ b i * a i ≠ 1 := by
  constructor
  · intro h; exact (by decide:(0:Fin 3)≠2) (congrArg (fun z:carrier => z.val 2) h)
  · intro h; exact (by decide:(2:Fin 3)≠1) (congrArg (fun z:carrier => z.val 1) h)
theorem inverse_pair (i:Fin 1) : MutualInverse (a i) (b i) := by
  constructor <;> apply Subtype.ext <;> funext x <;> fin_cases x <;> rfl
end OMA.MutualInverseCounterexample
open OMA.MutualInverseCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150490.main) := by
  intro h
  have hword := (h (↥carrier) 1 (by decide) a b (fun _ _ => Commute.refl _) (fun _ _ => Commute.refl _) no_commute no_identity inverse_pair generated).2 [0,0]
  exact (by decide:(1:Fin 3)≠0) (congrArg (fun z:carrier => z.val 0) hword.1)
