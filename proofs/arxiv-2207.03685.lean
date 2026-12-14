import OMAStatements.S_arxiv_2207_03685
import Mathlib

open OMA.S_arxiv_2207_03685

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hint
  have hr0 : 0 < r := by omega
  haveI : NeZero r := ⟨by omega⟩
  let i0 : Fin r := ⟨0, hr0⟩
  choose a ha using fun i => hint i i0
  -- r * μ i0 = N
  set N : ℤ := -∑ i, a i with hN
  have hμ0 : (r : ℚ) * μ i0 = N := by
    have h1 : ∑ i, μ i = ∑ i, (μ i0 + (a i : ℚ)) :=
      Finset.sum_congr rfl (fun i _ => by rw [← ha i]; ring)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [hN]; push_cast; linarith
  set cv : ℕ := (N % (r : ℤ)).toNat with hcv
  have hcv' : (cv : ℤ) = N % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hcvlt : cv < r := by
    have := Int.emod_lt_of_pos N (by omega : (0 : ℤ) < r)
    omega
  let c' : Fin r := ⟨cv, hcvlt⟩
  let w : Equiv.Perm (Fin r) := Equiv.addRight (-c')
  have hw : ∀ i, w.symm i = i + c' := by intro i; simp [w]
  have key : ∀ i, ∃ v : ℤ, (r : ℚ) * μ i - weylVector r i + weylVector r (w.symm i) = r * v := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (i.val + cv) / r := ⟨_, rfl⟩
    refine ⟨a i + N / r + (k : ℤ), ?_⟩
    rw [hw]
    simp only [weylVector, Fin.val_add]
    have e1 : ((((i.val + cv) % r : ℕ)) : ℚ) = (i.val + cv : ℕ) - r * (k : ℚ) := by
      have := Nat.mod_add_div (i.val + cv) r
      rw [← hk] at this
      have h' : (((i.val + cv) % r : ℕ) : ℚ) + r * (k : ℚ) = ((i.val + cv : ℕ) : ℚ) := by
        exact_mod_cast this
      linarith
    have e2 : (N : ℚ) = (cv : ℚ) + r * ((N / r : ℤ) : ℚ) := by
      have := Int.mul_ediv_add_emod N r
      rw [← hcv'] at this
      have h' : (r : ℚ) * ((N / r : ℤ) : ℚ) + ((cv : ℤ) : ℚ) = (N : ℚ) := by exact_mod_cast this
      push_cast at h'; linarith
    have e3 : μ i = μ i0 + a i := by rw [← ha i]; ring
    show (r : ℚ) * μ i - (((r : ℚ) - 1) / 2 - (i.val : ℚ)) +
      (((r : ℚ) - 1) / 2 - (((i.val + (c' : Fin r).val) % r : ℕ) : ℚ)) = _
    simp only [c']
    rw [e1, e3]
    push_cast
    linear_combination hμ0 + e2
  choose v hv using key
  refine ⟨w, v, ?_, hv⟩
  have hs : ∑ i, (r : ℚ) * v i = 0 := by
    rw [← Finset.sum_congr rfl (fun i _ => hv i)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Equiv.sum_comp w.symm (fun j => weylVector r j)]
    ring
  rw [← Finset.mul_sum] at hs
  have : ((∑ i, v i : ℤ) : ℚ) = 0 := by
    push_cast
    rcases mul_eq_zero.mp hs with h | h
    · exfalso
      have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
      exact hr' h
    · exact h
  exact_mod_cast this
