import OMAStatements.S_mo_66194
import Mathlib
open OMA.S_mo_66194 NumberField
variable {K : Type*} [Field K] [NumberField K]
local instance (i : Idx K) : TopologicalSpace (Res K i) := ⊥
private theorem a (s : Finset (Idx K)) : ∃ j : Idx K, ∀ i ∈ s, j.val ≤ i.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊤, top_ne_bot⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b,p⟩ := ih
    refine ⟨⟨a.val * b.val, mul_ne_zero a.property b.property⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right.trans (p i hi)
private theorem b (x : Hat K) (A : Set (RingOfIntegers K)ˣ) : x ∈ closure (diag K '' A) ↔ ∀ i, ∃ u ∈ A, red K u i = x.val i := by
  rw [mem_closure_iff]
  constructor
  · intro h i
    have c : Continuous (fun y : Hat K => y.val i) := (continuous_apply i).comp continuous_subtype_val
    have d : IsOpen ({x.val i} : Set (Res K i)) := by trivial
    obtain ⟨_,g,u,l,rfl⟩ := h _ (d.preimage c) rfl
    exact ⟨u,l,g⟩
  · intro h o ho hx
    obtain ⟨v,e,rfl⟩ := isOpen_induced_iff.mp ho
    obtain ⟨s,t,n,o⟩ := isOpen_pi_iff.mp e x.val hx
    obtain ⟨j,f⟩ := a s
    obtain ⟨u,m,k⟩ := h j
    refine ⟨diag K u, o ?_, u,m,rfl⟩
    intro i hi
    have e : red K u i = x.val i := by
      apply Units.ext
      exact ((diag K u).property j i (f i hi)).symm.trans ((congrArg (fun z => Ideal.Quotient.factor (f i hi) z.val) k).trans (x.property j i (f i hi)))
    change red K u i ∈ t i
    rw [e]
    exact (n i hi).2

theorem OMA.solution : type_of% @OMA.S_mo_66194.main := by
  intro K _ _ x
  constructor
  · simpa using b x Set.univ
  · exact b x _
