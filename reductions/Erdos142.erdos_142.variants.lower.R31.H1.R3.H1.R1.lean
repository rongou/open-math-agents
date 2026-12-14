import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1

open Erdos142 Filter
open scoped Topology

/-- Finite density Hales–Jewett, with the variable coordinates recorded by a mask. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
    ∀ A : Finset (Fin n → Fin k), δ * k ^ n ≤ A.card →
      ∃ s : Finset (Fin n), s.Nonempty ∧ ∃ w : Fin n → Fin k,
        ∀ a : Fin k, (fun i => if i ∈ s then a else w i) ∈ A

/-- Average the inverse images of an extremal set under translated digit sums.
The sum ranges over at most n*k extra positions, and a variable mask gives
a progression with common difference equal to the size of the mask. -/
def H2 : Prop :=
  ∀ k n N : ℕ, 3 ≤ k → n*k ≤ N → 0 < N →
    ∃ A : Finset (Fin n → Fin k),
      (r k N : ℝ) / (2 * N) * k ^ n ≤ A.card ∧
      ∀ s : Finset (Fin n), s.Nonempty → ∀ w : Fin n → Fin k,
        ¬ ∀ a : Fin k, (fun i => if i ∈ s then a else w i) ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3.H1 := by
  intro line transfer k hk _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := line k hk (ε / 2) (by positivity)
  have grow : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [grow.eventually_ge_atTop (n*k)] with j hj
  obtain ⟨A, hA, hfree⟩ := transfer k n (2^j) hk hj (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_contra! h
  push_cast at hA
  have hd : ε / 2 ≤ (r k (2^j) : ℝ) / (2 * 2^j) := by
    calc
      ε / 2 ≤ ((r k (2^j) : ℝ) / 2^j) / 2 := by gcongr
      _ = _ := by ring
  obtain ⟨s, hs, w, hw⟩ := hn A ((mul_le_mul_of_nonneg_right hd (by positivity)).trans hA)
  exact hfree s hs w hw

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1
