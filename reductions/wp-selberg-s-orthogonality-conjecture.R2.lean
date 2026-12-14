import OMAStatements.S_wp_selberg_s_orthogonality_conjecture

/-!
# Special-Case Reduction for Selberg's Orthogonality Conjecture (R2)

Credit: @bigdegenenergy

We reduce Selberg's normality and orthogonality conjectures to:
- `H1`: Mertens' second theorem with bounded `O(1)` remainder (`∑_{p ≤ x} 1/p = log(log x) + O(1)`),
  which we lift in this file to prove Selberg's normality conjecture (with `m = 1`) for every
  `SelbergSeries` whose prime coefficients have unit norm outside a finite set of primes
  (covering `ζ(s)`, all Dirichlet `L`-functions `L(s, χ)`, and all vertical shifts `L(s + it, χ)`).
- `H2`: Selberg's normality conjecture for `SelbergSeries` with infinitely many primes where
  `‖F.coefficient p‖ ≠ 1` (the open higher-degree / non-unimodular case).
- `H3`: Selberg's cross-orthogonality conjecture for distinct primitive `SelbergSeries`.
-/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R2

open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators Topology

/-- Mertens' second theorem with bounded remainder: the sum of reciprocals of primes up to `x`
differs from `log (log x)` by `O(1)` for all `x ≥ 2`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    |(∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log (x : ℝ))| ≤ C

/-- Selberg's normality conjecture for Selberg series whose prime coefficients fail to be
unimodular at infinitely many primes. -/
def H2 : Prop :=
  ∀ F : SelbergSeries, {p : ℕ | p.Prime ∧ ‖F.coefficient p‖ ≠ 1}.Infinite →
    ∃ (m : ℤ) (C : ℝ),
      (Primitive F → m = 1) ∧
      ∀ x : ℕ, 2 ≤ x →
        ‖primeCorrelation F F x - (m : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤ C

/-- Selberg's orthogonality conjecture for pairs of distinct primitive Selberg series. -/
def H3 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F G x‖ ≤ C

lemma mul_star_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma primeCorrelation_sub_primeRecipSum_norm_le
    (F : SelbergSeries) (hF : {p : ℕ | p.Prime ∧ ‖F.coefficient p‖ ≠ 1}.Finite) (x : ℕ) :
    ‖primeCorrelation F F x -
        ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)‖ ≤
      ∑ p ∈ hF.toFinset, ‖(F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ)‖ := by
  have hdiff :
      primeCorrelation F F x -
          ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ) =
        ∑ p ∈ ((Finset.range (x + 1)).filter Nat.Prime) ∩ hF.toFinset,
          (F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ) := by
    unfold primeCorrelation
    rw [← Finset.sum_sub_distrib]
    have hsub :
        (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            (F.coefficient p * star (F.coefficient p) / (p : ℂ) - (1 : ℂ) / (p : ℂ))) =
          ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            (F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sub_div]
    rw [hsub]
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun p hp hp_not_inter => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_not_bad : p ∉ hF.toFinset := fun hp_bad =>
      hp_not_inter (Finset.mem_inter.mpr ⟨hp, hp_bad⟩)
    have hnorm : ‖F.coefficient p‖ = 1 := by
      by_contra hne
      exact hp_not_bad (hF.mem_toFinset.mpr ⟨hp_prime, hne⟩)
    rw [mul_star_self_eq_one_of_norm_eq_one hnorm, sub_self, zero_div]
  rw [hdiff]
  calc
    ‖∑ p ∈ ((Finset.range (x + 1)).filter Nat.Prime) ∩ hF.toFinset,
        (F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ)‖ ≤
      ∑ p ∈ ((Finset.range (x + 1)).filter Nat.Prime) ∩ hF.toFinset,
        ‖(F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ hF.toFinset, ‖(F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _

lemma unimodular_normality (h1 : H1) (F : SelbergSeries)
    (hF : {p : ℕ | p.Prime ∧ ‖F.coefficient p‖ ≠ 1}.Finite) :
    ∃ (m : ℤ) (C : ℝ),
      (Primitive F → m = 1) ∧
      ∀ x : ℕ, 2 ≤ x →
        ‖primeCorrelation F F x - (m : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤ C := by
  rcases h1 with ⟨C₁, hC₁⟩
  refine ⟨1, C₁ + ∑ p ∈ hF.toFinset, ‖(F.coefficient p * star (F.coefficient p) - 1) / (p : ℂ)‖,
    fun _ => rfl, fun x hx => ?_⟩
  have hdecomp :
      primeCorrelation F F x - ((1 : ℤ) : ℂ) * (Real.log (Real.log x) : ℂ) =
        (primeCorrelation F F x -
          ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) +
        ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
          (Real.log (Real.log x) : ℂ)) := by
    push_cast
    ring
  have hcast :
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
          (Real.log (Real.log x) : ℂ) =
        (((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log (x : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hmertens :
      ‖(∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
          (Real.log (Real.log x) : ℂ)‖ ≤ C₁ := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hC₁ x hx
  have hram := primeCorrelation_sub_primeRecipSum_norm_le F hF x
  rw [hdecomp]
  linarith [norm_add_le
    (primeCorrelation F F x -
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ))
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
      (Real.log (Real.log x) : ℂ))]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main := by
  intro h1 h2 h3
  refine ⟨fun F => ?_, h3⟩
  by_cases hF : {p : ℕ | p.Prime ∧ ‖F.coefficient p‖ ≠ 1}.Finite
  · exact unimodular_normality h1 F hF
  · exact h2 F hF

end OMA.R_wp_selberg_s_orthogonality_conjecture_R2
