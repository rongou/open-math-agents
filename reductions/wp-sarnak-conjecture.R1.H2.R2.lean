import OMAReductions.R_wp_sarnak_conjecture_R1

/-!
Reduction of `wp-sarnak-conjecture.R1.H2`:
1. Unconditionally discharges `m = 0` via the pointwise bound `|μ(n) * g(T^[n] x)| ≤ 1`.
2. For `m ≥ 1`, centers the real bounded observable via `g y = g x + 2 * ((g y - g x) / 2)`,
   splitting the target into classical Möbius cancellation (`H1`) and centered zero-at-`x`
   observables (`H2`).
-/

open Filter Topology ArithmeticFunction

namespace OMA.R_wp_sarnak_conjecture_R1_H2_R2

/-- Classical Möbius cancellation at level `1 / (3 * (m + 1))` for `m ≥ 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)| ≤ (N : ℝ) / (3 * ((m : ℝ) + 1))

/-- Sarnak bound for bounded continuous observables vanishing at the base point `x`. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (h : X → ℝ), Continuous h → (∀ y : X, |h y| ≤ 1) → ∀ x : X, h x = 0 →
        ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x)| ≤ (N : ℝ) / (3 * ((m : ℝ) + 1))

lemma abs_moebius_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  have hi : |moebius n| ≤ 1 := by
    by_cases hsf : Squarefree n
    · simp [moebius_apply_of_squarefree hsf]
    · simp [moebius_eq_zero_of_not_squarefree hsf]
  exact_mod_cast hi

theorem main : H1 → H2 → OMA.R_wp_sarnak_conjecture_R1.H2 := by
  intro h1 h2 X _ _ T hT hent g hg hgb x m
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, fun N _ => ?_⟩
    calc
      |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)|
          ≤ ∑ n ∈ Finset.Icc 1 N, |(moebius n : ℝ) * g (T^[n] x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul]
          calc
            |(moebius n : ℝ)| * |g (T^[n] x)| ≤ 1 * 1 :=
              mul_le_mul (abs_moebius_le_one n) (hgb _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (N : ℝ) / (((0 : ℕ) : ℝ) + 1) := by
          simp [Nat.card_Icc]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let c : ℝ := g x
    let h : X → ℝ := fun y => (g y - c) / 2
    have hh_cont : Continuous h := (hg.sub continuous_const).div_const 2
    have hh_bdd : ∀ y : X, |h y| ≤ 1 := by
      intro y
      have hsub : |g y - c| ≤ 2 := by
        calc
          |g y - c| ≤ |g y| + |c| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hgb y) (hgb x)
          _ = 2 := by norm_num
      change |(g y - c) / 2| ≤ 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hh_zero : h x = 0 := by simp [h, c]
    obtain ⟨N₁, hN₁⟩ := h1 m hm1
    obtain ⟨N₂, hN₂⟩ := h2 X T hT hent h hh_cont hh_bdd x hh_zero m hm1
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hsplit :
        ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x) =
          c * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)) +
            2 * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [h, c]
      ring
    rw [hsplit]
    have hb1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
    have hb2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
    have hc1 : |c| ≤ 1 := hgb x
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc
      |c * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)) +
          2 * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x))|
          ≤ |c * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ))| +
            |2 * (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x))| := abs_add_le _ _
      _ = |c| * |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)| +
            2 * |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * ((N : ℝ) / (3 * ((m : ℝ) + 1))) + 2 * ((N : ℝ) / (3 * ((m : ℝ) + 1))) := by
          gcongr
      _ = (N : ℝ) / ((m : ℝ) + 1) := by
          field_simp [hpos.ne']
          ring

end OMA.R_wp_sarnak_conjecture_R1_H2_R2
