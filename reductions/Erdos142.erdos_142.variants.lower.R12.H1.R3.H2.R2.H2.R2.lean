import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2

open Erdos142 Filter Real

/-- A quasipolynomial interval length suffices at dyadic density. -/
def H1 : Prop :=
  ∀ k : ℕ, Nat.Prime k → 3 ≤ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ N : ℕ,
    2 ^ (j ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    N < A.card * 2 ^ j → ¬ (A : Set ℕ).IsAPOfLengthFree k

/-- A dyadic density scale can absorb the logarithmic loss while its
quasipolynomial interval length still fits inside the ambient interval. -/
def H2 : Prop :=
  ∀ C J : ℕ, ∀ᶠ N : ℕ in atTop, ∃ j ≥ J,
    2 ^ (j ^ C) ≤ N ∧ log (N : ℝ) ^ 4 < (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2.H2 := by
  intro progress scale k hp hk
  obtain ⟨C, J, hC⟩ := progress k hp hk
  filter_upwards [scale C J, eventually_ge_atTop 1] with N hN hpos
  obtain ⟨j, hj, hlen, hlog⟩ := hN
  have hcard : r k N ≤ N / 2 ^ j := by
    apply csSup_le
    · refine ⟨0, ∅, by simp, ?_, rfl⟩
      have hkpos : 0 < k := by omega
      simp [Set.IsAPOfLengthFree, Set.not_isAPOfLength_empty
        (show 0 < (k : ℕ∞) by exact_mod_cast hkpos)]
    · rintro n ⟨A, hA, hfree, rfl⟩
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact le_of_not_gt fun hdense ↦ hC j hj N hlen A hA hdense hfree
  have hmul := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ j)).mp hcard
  by_cases hz : r k N = 0
  · simp [hz]
    exact_mod_cast (show 0 < N by omega)
  · have hr : 0 < (r k N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (mul_lt_mul_of_pos_right hlog hr).trans_le
    rw [mul_comm]
    exact_mod_cast hmul

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2
