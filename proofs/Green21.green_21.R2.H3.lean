import OMAReductions.R_Green21_green_21_R2
import Mathlib

open Green21 in
-- Compactness transfer: closed nonempty nested sets of colourings in the compact product
-- space (ℕ → Fin K) have a common point, which is a colouring valid for all windows.
theorem OMA.solution : OMA.R_Green21_green_21_R2.H3 := by
  intro k K hfin a ha
  have h := hfin a ha
  let C : ℕ → Set (ℕ → Fin K) := fun N =>
    {col | ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}
  have hanti : ∀ N, C (N + 1) ⊆ C N := by
    intro N col hcol x hpos hle hmono
    exact hcol x hpos (fun i => (hle i).trans (Nat.le_succ N)) hmono
  have hne : ∀ N, (C N).Nonempty := fun N => h N
  have hcl : ∀ N, IsClosed (C N) := by
    intro N
    have e : C N = ⋂ x : Fin k → ℕ, ⋂ (_ : ∀ i, 0 < x i), ⋂ (_ : ∀ i, x i ≤ N),
        (fun col : ℕ → Fin K => fun i => col (x i)) ⁻¹'
          {c : Fin k → Fin K | (∀ i j, c i = c j) → ∑ i, a i * (x i : ℤ) ≠ 0} := by
      ext col
      simp only [C, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [e]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply (x i))
  obtain ⟨col, hcol⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hanti hne (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hcol
  apply Nat.sInf_le
  refine ⟨col, fun x hpos hmono => ?_⟩
  exact hcol (Finset.univ.sup x) x hpos (fun i => Finset.le_sup (Finset.mem_univ i)) hmono
