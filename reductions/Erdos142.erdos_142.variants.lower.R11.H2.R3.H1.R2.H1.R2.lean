import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R2

/-- Above the threshold, either a progression occurs or an affine restriction
quadruples density while retaining at least half the logarithmic scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (j : ℕ),
    let D := ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) / 2 ^ j
    C < D * ((j : ℝ) + 1) ^ 2 →
    ¬ (S : Set ℕ).IsAPOfLengthFree k ∨
    ∃ i a d : ℕ, i < j ∧ j + 1 ≤ 2 * (i + 1) ∧ 0 < d ∧
      4 * D ≤ (((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter
        (fun x => a + d * x ∈ S)).card : ℝ) / 2 ^ i

/-- Pullback under an increasing affine map preserves progression freeness
on every finite domain. -/
def H2 : Prop :=
  ∀ (k a d : ℕ) (S B : Finset ℕ), 0 < d → (S : Set ℕ).IsAPOfLengthFree k →
    ((B.filter (fun x => a + d * x ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2.H1 := by
  intro inc pull k hk
  obtain ⟨C, hC, step⟩ := inc k hk
  refine ⟨C, hC, ?_⟩
  intro S hS j
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  induction j using Nat.strong_induction_on generalizing S with
  | h j ih =>
    by_contra! bad
    obtain h | ⟨i, a, d, hij, hscale, hd, hgain⟩ := step S j bad
    · exact h hS
    let B := Finset.Ico (2 ^ i) (2 ^ (i + 1))
    let T := B.filter (fun x => a + d * x ∈ S)
    have ht := ih i hij T (pull k a d S B hd hS)
    have heq : T.filter (fun x => 2 ^ i ≤ x ∧ x < 2 ^ (i + 1)) = T := by
      apply Finset.filter_true_of_mem
      intro x hx
      exact Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    rw [heq] at ht
    have hs : (j : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast hscale
    have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) + 1) hs 2
    let D := ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) / 2 ^ j
    change C < D * _ at bad
    change 4 * D ≤ (T.card : ℝ) / 2 ^ i at hgain
    have hD : 0 ≤ D := by dsimp [D]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hs' hD,
      mul_le_mul_of_nonneg_right hgain (sq_nonneg ((i : ℝ) + 1))]

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R2
