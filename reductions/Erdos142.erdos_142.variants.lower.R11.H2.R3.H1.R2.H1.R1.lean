import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1

/-- Above the density threshold, an affine progression of controlled length
has at least four times the original density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (S : Finset ℕ),
    (S : Set ℕ).IsAPOfLengthFree k →
    let δ := ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) / 2 ^ j
    C * (((j : ℝ) + 1) ^ 2)⁻¹ < δ →
    ∃ m a d : ℕ, m < j ∧ j + 1 ≤ 2 * (m + 1) ∧ 0 < d ∧
      4 * δ ≤ (((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).card : ℝ) / 2 ^ m

/-- Affine pullback followed by translation preserves progression freeness
and realizes the sampled points in the canonical dyadic interval. -/
def H2 : Prop :=
  ∀ (k m a d : ℕ) (S : Finset ℕ), 0 < d → (S : Set ℕ).IsAPOfLengthFree k →
    ∃ T : Finset ℕ, (T : Set ℕ).IsAPOfLengthFree k ∧
      ((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).card =
        (T.filter (fun x => 2 ^ m ≤ x ∧ x < 2 ^ (m + 1))).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2.H1 := by
  intro increment transfer k hk
  obtain ⟨C, hC, inc⟩ := increment k hk
  refine ⟨C, hC, fun S hS j => ?_⟩
  induction j using Nat.strong_induction_on generalizing S with
  | h j ih =>
    by_contra! hbad
    obtain ⟨m, a, d, hm, hlen, hd, hgain⟩ := inc j S hS hbad
    obtain ⟨T, hT, hcard⟩ := transfer k m a d S hd hS
    rw [hcard] at hgain
    have hb := hgain.trans (ih m hm T hT)
    have hl : (j : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hlen
    have hs : ((j : ℝ) + 1) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
      nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (j : ℝ) + 1) hl]
    have hi : (((m : ℝ) + 1) ^ 2)⁻¹ ≤ 4 * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa using hs
    linarith [mul_le_mul_of_nonneg_left hi hC]

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1
