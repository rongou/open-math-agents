import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1

open Filter Real

/-- An extremal estimate on the binary cube of integers with m digits.
The strict inequality handles the threshold density itself. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
      (A.card : ℝ) * (m + 1 : ℝ) ^ 4 < (2 : ℝ) ^ m

/-- On the largest dyadic initial segment, a largest color class has
density at least the reciprocal of the number of colors. The dyadic
exponent also controls the natural logarithm of the full endpoint. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ c : ℕ → Fin q,
    ∃ m ≥ M, 2 ^ m ≤ N ∧ log (N : ℝ) ≤ (m + 1 : ℝ) ∧
      ∃ j : Fin q, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) ∧
        (∀ x ∈ A, c x = j) ∧ (2 : ℝ) ^ m ≤ A.card * (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3.H1 := by
  classical
  intro hfree hclass k hk hr
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hfree k hk hr)
  filter_upwards [hclass M, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  intro q hq c
  obtain ⟨m, hm, hsize, hlog, j, A, hA, hj, hmass⟩ := hN q c
  have hbudget : (q : ℝ) ≤ (m + 1 : ℝ) ^ 4 :=
    hq.trans (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hpos)) hlog 4)
  have hex : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    by_contra! hn
    exact (hM m hm A hA hn).not_ge
      (hmass.trans (mul_le_mul_of_nonneg_left hbudget (by positivity)))
  obtain ⟨a, d, hd, hi⟩ := hex
  have ha : a ∈ A := by simpa using hi 0 (by omega)
  refine ⟨a, d, hd, fun i hik => ?_⟩
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA (hi i hik))
  exact ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans hsize⟩, (hj _ (hi i hik)).trans (hj a ha).symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1
