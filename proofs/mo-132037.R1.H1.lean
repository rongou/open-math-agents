import OMAReductions.R_mo_132037_R1
import Mathlib

-- Step mo-132037.R1.H1: hypothesis H1 of reduction mo-132037.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_132037


namespace OMA.AuxStep

open OMA.S_mo_132037

theorem tsum_eq (c : lp (fun _ : Unit => ℝ) 1) : (∑' v : Unit, c.1 v) = c.1 () :=
  (tsum_fintype (fun v : Unit => (c.1 v : ℝ))).trans (Fintype.sum_unique _)

theorem real_sub (S : Set (Set Unit)) : Subsingleton (Realization Unit S) := by
  constructor
  rintro ⟨a, ha0, ha1, ha2⟩ ⟨b, hb0, hb1, hb2⟩
  rw [tsum_eq] at ha1 hb1
  apply Subtype.ext
  apply lp.ext
  funext v
  cases v
  rw [ha1, hb1]

theorem real_ne (S : Set (Set Unit)) (hS : ({()} : Set Unit) ∈ S) :
    Nonempty (Realization Unit S) := by
  refine ⟨⟨lp.single 1 () (1 : ℝ), ?_, ?_, ?_⟩⟩
  · intro v
    cases v
    simp
  · rw [tsum_eq]
    simp
  · have : {v : Unit | (lp.single 1 () (1 : ℝ) : lp (fun _ : Unit => ℝ) 1) v ≠ 0} = {()} := by
      ext v
      cases v
      simp
    rw [this]
    exact hS

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_132037_R1.H1 := by
  unfold OMA.R_mo_132037_R1.H1
  intro G _ hG
  letI : MulAction G Unit :=
    { smul := fun _ u => u, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hfin : Finite G := hG
  refine ⟨Unit, inferInstance, {s | s = {()}}, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ⟨1, ?_⟩, ⟨{{()}}, ?_⟩⟩
    · intro σ hσ
      rw [Set.mem_setOf_eq] at hσ
      subst hσ
      exact ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩
    · intro σ hσ τ _ hne
      rw [Set.mem_setOf_eq] at hσ ⊢
      ext v
      cases v
      simp only [Set.mem_singleton_iff, iff_true]
      obtain ⟨w, hw⟩ := hne
      cases w
      exact hw
    · intro v
      cases v
      rfl
    · intro g σ hσ
      rw [Set.mem_setOf_eq] at hσ ⊢
      ext v
      cases v
      simp [hσ]
    · intro σ hσ
      rw [Set.mem_setOf_eq] at hσ
      subst hσ
      simp
    · intro σ hσ
      rw [Set.mem_setOf_eq] at hσ
      subst hσ
      refine ⟨{()}, Finset.mem_singleton_self _, 1, ?_⟩
      ext v
      cases v
      simp
  · haveI := OMA.AuxStep.real_sub {s : Set Unit | s = {()}}
    haveI := OMA.AuxStep.real_ne {s : Set Unit | s = {()}} rfl
    infer_instance
  · intro σ _
    show Finite _
    infer_instance
