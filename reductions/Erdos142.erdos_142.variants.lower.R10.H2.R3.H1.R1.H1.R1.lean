import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1

open Erdos142 Filter Real

/-- Weighted summability of extremal densities on dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Summable (fun j : ℕ => (j : ℝ)^3 * r k (2^j) / (2 : ℝ)^j)

/-- Partitioning the ambient interval at each dyadic scale from roughly
the square root of its length up to its length controls its density by
the weighted sum over that block of scales. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    let m := Nat.log 2 N / 2
    (r k N : ℝ) * log (N : ℝ)^4 ≤
      (N : ℝ) * (1024 * ∑ j ∈ Finset.Ico m (2*m),
        (j : ℝ)^3 * r k (2^j) / (2 : ℝ)^j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1.H1 := by
  intro hSeries hBlock k hk hOdd
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hSeries k hk hOdd)
    (1 / 1024) (by norm_num)
  let b := s.sup id + 1
  filter_upwards [hBlock k hk, eventually_ge_atTop (2^(2*b) : ℕ)] with N hN hLarge
  have hm : 2*b ≤ Nat.log 2 N := (Nat.le_log_of_pow_le (by decide : 1 < 2) hLarge)
  let m := Nat.log 2 N / 2
  have hb : b ≤ m := by dsimp [m]; omega
  have hd : Disjoint (Finset.Ico m (2*m)) s := by
    refine Finset.disjoint_left.mpr fun j hj hjs => ?_
    have hlow := (Finset.mem_Ico.mp hj).1
    have hhi : j ≤ s.sup id := Finset.le_sup (f := id) hjs
    dsimp [b] at hb
    omega
  have hSmall := (le_abs_self _).trans_lt (hs _ hd)
  have hFactor : 1024 * (∑ j ∈ Finset.Ico m (2*m),
      (j : ℝ)^3 * r k (2^j) / (2 : ℝ)^j) < 1 := by linarith
  have hPos : 0 < N := lt_of_lt_of_le (by positivity) hLarge
  have hReal : (0 : ℝ) < N := by exact_mod_cast hPos
  exact hN.trans_lt (by simpa using mul_lt_mul_of_pos_left hFactor hReal)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1
