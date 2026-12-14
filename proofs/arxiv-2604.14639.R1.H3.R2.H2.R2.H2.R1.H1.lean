import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1

-- Step arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := if x_r = x_s with r < s, the two denominators D_r, D_s are congruent mod a^(l (r + 1)).
-- Proof: write x_t = N_t / D_t. Then N_r D_s = N_s D_r, and N_s = N_r + a^(l (r + 1)) E since every
-- extra term has index at least r + 1. So a^(l (r + 1)) divides N_r (D_s - D_r). Finally
-- N_r = 1 + a K is coprime to a, hence to a^(l (r + 1)).

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1.H1 := by
  intro l a m r s hl ha hrs hx
  set N : ℕ → ℕ := fun t => ∑ i ∈ Finset.range (t + 1), (m.choose i * a ^ i) ^ l with hN
  set D : ℕ → ℕ := fun t => ∑ i ∈ Finset.range (t + 1), (t.choose i * a ^ i) ^ l with hD
  show D r ≡ D s [MOD a ^ (l * (r + 1))]
  have hDpos : ∀ t, 1 ≤ D t := by
    intro t
    simp only [hD]
    rw [Finset.sum_range_succ']
    simp
  have hreal : ∀ t, OMA.S_arxiv_2604_14639.x m l (a : ℝ) t = (N t : ℝ) / (D t : ℝ) := by
    intro t
    unfold OMA.S_arxiv_2604_14639.x
    simp only [hN, hD]
    push_cast
    rfl
  rw [hreal, hreal] at hx
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by have := hDpos r; omega))
    (Nat.cast_ne_zero.mpr (by have := hDpos s; omega))] at hx
  have hnat : N r * D s = N s * D r := by exact_mod_cast hx
  have hNs : ∃ E, N s = N r + a ^ (l * (r + 1)) * E := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun i => (m.choose i * a ^ i) ^ l)
      (show r + 1 ≤ s + 1 by omega)
    have hdv : a ^ (l * (r + 1)) ∣ ∑ i ∈ Finset.Ico (r + 1) (s + 1), (m.choose i * a ^ i) ^ l := by
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [mul_pow, ← pow_mul]
      apply Dvd.dvd.mul_left
      apply pow_dvd_pow a
      rw [mul_comm i l]
      exact Nat.mul_le_mul_left l hi.1
    obtain ⟨E, hE⟩ := hdv
    exact ⟨E, by simp only [hN]; rw [← hsplit, hE]⟩
  have hNr : ∃ K, N r = 1 + a * K := by
    have hdv : a ∣ ∑ i ∈ Finset.range r, (m.choose (i + 1) * a ^ (i + 1)) ^ l := by
      apply Finset.dvd_sum
      intro i _
      exact Dvd.dvd.trans (Dvd.dvd.mul_left (dvd_pow_self a (Nat.succ_ne_zero i)) _)
        (dvd_pow_self _ (by omega))
    obtain ⟨K, hK⟩ := hdv
    refine ⟨K, ?_⟩
    simp only [hN]
    rw [Finset.sum_range_succ', hK]
    simp [add_comm]
  obtain ⟨E, hE⟩ := hNs
  obtain ⟨K, hK⟩ := hNr
  rw [Nat.modEq_iff_dvd]
  have hcop : IsCoprime ((N r : ℕ) : ℤ) ((a : ℤ) ^ (l * (r + 1))) := by
    apply IsCoprime.pow_right
    rw [hK]
    push_cast
    exact ⟨1, -(K : ℤ), by ring⟩
  have hmul : ((a : ℤ) ^ (l * (r + 1))) ∣ (N r : ℤ) * ((D s : ℤ) - D r) := by
    refine ⟨E * D r, ?_⟩
    have h1 : ((N r * D s : ℕ) : ℤ) = ((N s * D r : ℕ) : ℤ) := by rw [hnat]
    rw [hE] at h1
    push_cast at h1
    linear_combination h1
  push_cast
  exact hcop.symm.dvd_of_dvd_mul_left hmul
