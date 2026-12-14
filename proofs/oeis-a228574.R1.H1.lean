import OMAReductions.R_oeis_a228574_R1
import Mathlib

-- The row and column sets follow the original proof in PR 57587.

namespace OMA.R2det

open scoped BigOperators

lemma det_zero_of_rows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (I J : Finset (Fin N))
    (hsupp : ∀ i ∈ I, ∀ k, k ∉ J → M i k = 0) (hcard : J.card < I.card) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i, hi, hj⟩ : ∃ i ∈ I, σ.symm i ∉ J := by
    by_contra! h
    exact hcard.not_ge (Finset.card_le_card_of_injOn σ.symm h σ.symm.injective.injOn)
  have hzero : (∏ j : Fin N, M (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
      (by simpa only [Equiv.apply_symm_apply] using hsupp i hi (σ.symm i) hj)
  rw [hzero, smul_zero]

lemma main_det (n : ℕ) (hn : 0 < n) :
    (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)).det = 0 := by
  classical
  set M := (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)) with hM
  set I : Finset (Fin (2 * (2 * n - 1))) := Finset.univ.filter (fun i => i.val % 4 = 0) with hI
  set J : Finset (Fin (2 * (2 * n - 1))) := Finset.univ.filter (fun j => j.val % 4 = 3) with hJ
  have hsupp : ∀ i ∈ I, ∀ k, k ∉ J → M i k = 0 := by
    intro i hi k hk
    simp only [hI, hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
    simp only [hM, Matrix.of_apply]
    split_ifs with h
    · exfalso
      exact hk (by omega)
    · simp
  have hcard : J.card < I.card := by
    let i0 : Fin (2 * (2 * n - 1)) := ⟨4 * (n - 1), by omega⟩
    have hi0 : i0 ∈ I := by
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, i0]
      omega
    have hle : J.card ≤ (I.erase i0).card := by
      apply Finset.card_le_card_of_injOn (fun k : Fin (2 * (2 * n - 1)) =>
        (⟨k.val - 3, by omega⟩ : Fin (2 * (2 * n - 1))))
      · intro k hk
        simp only [hJ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
        simp only [hI, Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, Fin.ext_iff]
        omega
      · intro k hk k' hk' h
        simp only [hJ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
        simp only [Fin.ext_iff] at h ⊢
        omega
    have := Finset.card_erase_of_mem hi0
    have : 0 < I.card := Finset.card_pos.mpr ⟨i0, hi0⟩
    omega
  exact det_zero_of_rows M I J hsupp hcard

end OMA.R2det

theorem OMA.solution : OMA.R_oeis_a228574_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a228574.a
  exact OMA.R2det.main_det n hn

