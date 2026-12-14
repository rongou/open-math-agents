import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1

open Filter Real

/-- Quantitative integer interval bound, needed only on dyadic lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ j : ℕ in atTop, ∀ A ⊆ Finset.range (2 ^ j),
    (∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A) →
    (A.card : ℝ) * (3 * (log ((2 : ℝ) ^ (j + 1))) ^ 4) < (2 : ℝ) ^ j

/-- Some cyclic translate of an interval captures at least its expected
share of the set. Lifting that intersection preserves progression avoidance. -/
def H2 : Prop :=
  ∀ p n k : ℕ, p.Prime → n ≤ p → 3 ≤ k → ∀ B : Finset (ZMod p),
    (∀ xy ∈ B.offDiag, ¬ ∀ i : Fin k,
      xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ B) →
    ∃ A ⊆ Finset.range n, n * B.card ≤ p * A.card ∧
      ∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1.H1 := by
  intro hint hwindow k hk
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hint k hk)
  filter_upwards [eventually_ge_atTop (2 ^ J)] with p hp
  intro hprime B hfree
  let j := Nat.log 2 p
  have hj : J ≤ j := (Nat.le_log_iff_pow_le (by decide) hprime.ne_zero).2 hp
  have hlo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hprime.ne_zero
  have hhi : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) p
  obtain ⟨A, hA, hd, hf⟩ := hwindow p (2 ^ j) k hprime hlo hk B hfree
  have hsmall := hJ j hj A hA hf
  have hd' : (2 : ℝ) ^ j * B.card ≤ (p : ℝ) * A.card := by exact_mod_cast hd
  have hl : log (p : ℝ) ≤ log ((2 : ℝ) ^ (j + 1)) :=
    Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hhi.le)
  have hn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  have hm := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 3 * (log (p : ℝ)) ^ 4)
  have ha : (A.card : ℝ) * (3 * (log (p : ℝ)) ^ 4) < (2 : ℝ) ^ j := by
    apply lt_of_le_of_lt _ hsmall
    gcongr
  have hb := mul_lt_mul_of_pos_left ha (by exact_mod_cast hprime.pos : 0 < (p : ℝ))
  apply lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ j) _ (by positivity)
  linarith only [hm, hb]

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1
