import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1

open Erdos142 Filter
open scoped Topology

/-- Partitioning an interval into two equal halves controls its extremal density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ j : ℕ, r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j)

/-- Weighted density decay restricted to doubly exponential interval lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m *
      ((r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m : ℕ))) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3.H2 := by
  intro halves sparse k hk ho δ hδ
  let d (j : ℕ) := (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  have anti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro j
    dsimp [d]
    rw [pow_succ (2 : ℝ)]
    have hc : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by
      exact_mod_cast halves k hk j
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((sparse k hk ho).eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)))
  filter_upwards [eventually_ge_atTop (2 ^ M)] with j hj
  let m := Nat.log 2 j
  have hm : M ≤ m := Nat.le_log_of_pow_le (by decide) hj
  have jp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have floor : 2 ^ m ≤ j := Nat.pow_log_le_self 2 jp.ne'
  have ceil : (j : ℝ) ≤ (2 : ℝ) ^ m * 2 := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le
    rw [pow_succ] at h
    exact_mod_cast h
  have cap : (2 : ℝ) ^ m * d (2 ^ m) < δ / 2 := hM m hm
  have nn : 0 ≤ d (2 ^ m) := by dsimp [d]; positivity
  change d j - d (2 * j) ≤ δ / j
  apply le_trans (sub_le_self _ (show 0 ≤ d (2 * j) by dsimp [d]; positivity))
  apply (le_div_iff₀ (by exact_mod_cast jp)).mpr
  calc
    d j * j ≤ d (2 ^ m) * ((2 : ℝ) ^ m * 2) :=
      mul_le_mul (anti floor) ceil (by positivity) nn
    _ ≤ δ := by linarith only [cap]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1
