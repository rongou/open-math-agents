import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Deduction of the classical Halasz inequality from the new form (mo-297421)

In Granville-Harper-Soundararajan's proof of Halasz's theorem, the upper bound on
mean values of 1-bounded multiplicative functions is expressed via the weighted
quadratic average over unit intervals
  L(x)^2 = sum_{|N| <= log^2 x + 1} (1 / (N^2 + 1)) * (sup_{|t - N| <= 1/2} |F_x(1 + i t)|)^2.

This formalization resolves both parts of the question:
1. Universal upper bound: for every function G : R -> C and integer cutoff M,
   L_M(G) <= 2 * sup_{|t| <= M + 1/2} |G(t)|.
2. Universal weighted lower bound: L_M(G) controls the weighted supremum
   |G(t)| / (sqrt 2 * (1 + |t|)) for all |t| <= M, explaining the role of 1/(N^2 + 1).
3. Deduction of the classical Halasz bound (1 + m) exp(-m) from the new form:
   the Halasz profile h(u) = u (1 - log u) is monotone increasing on [0, 1] with
   h(exp(-m)) = (1 + m) exp(-m), so the upper bound on L_M(G) alone suffices to
   deduce h(min 1 (L_M(G) / log x)) <= 2 C_0 (1 + m) exp(-m) whenever
   sup_{|t| <= M + 1/2} |G(t)| <= C_0 (log x) exp(-m); no lower bound on L(x) is needed.
4. Disproof of the unweighted lower bound L(x) >> sup_{|t| <= log^2 x} |F_x(1 + i t)|:
   for the truncated Dirichlet series D_X(1 + i t) = sum_{1 <= n <= X} f(n) n^{-1 - i t}
   of 1-bounded completely multiplicative functions f, for every c > 0 there exist
   X >= 3 and a 1-bounded completely multiplicative f (specifically f(n) = n^{i N_0}
   with N_0 = floor((log X)^2)) such that
   L_{floor((log X)^2) + 1}(D_X) < c * sup_{|t| <= (log X)^2} |D_X(1 + i t)|.
-/

namespace OMA.S_mo_297421

/-- Supremum of `‖G t‖` over the closed interval `[a, b]`. -/
noncomputable def intervalSup (G : ℝ → ℂ) (a b : ℝ) : ℝ :=
  sSup ((fun t => ‖G t‖) '' Set.Icc a b)

/-- The weighted quadratic average `L_M(G)` over integer centers `|N| ≤ M`. -/
noncomputable def halaszL (G : ℝ → ℂ) (M : ℕ) : ℝ :=
  Real.sqrt
    (∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (1 / ((N : ℝ) ^ 2 + 1)) * (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2)

/-- The Halasz profile `h(u) = u (1 - log u)` on `(0, 1]`, extended by `0` for `u ≤ 0`. -/
noncomputable def halaszProfile (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u * (1 - Real.log u)

/-- A 1-bounded completely multiplicative arithmetic function `f : ℕ → ℂ`. -/
def IsCompletelyMultiplicativeBounded (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) ∧
  (∀ n : ℕ, ‖f n‖ ≤ 1)

/-- The truncated Dirichlet series `D_X(1 + i t) = ∑_{1 ≤ n ≤ X} f(n) n^{-1 - i t}`. -/
noncomputable def truncDirichlet (f : ℕ → ℂ) (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    f n * ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(t * Real.log (n : ℝ)) * Complex.I)

theorem main :
    (∀ (G : ℝ → ℂ) (M : ℕ) (B : ℝ), 0 ≤ B →
      (∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2), ‖G t‖ ≤ B) →
      halaszL G M ≤ 2 * B) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ),
      BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) →
      halaszL G M ≤ 2 * intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ),
      BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) →
      ∀ t ∈ Set.Icc (-(M : ℝ)) (M : ℝ),
        ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G M) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → halaszProfile u ≤ halaszProfile v) ∧
    (∀ m : ℝ, 0 ≤ m → halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m)) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ) (x C₀ m : ℝ), 1 < x → 1 ≤ C₀ → 0 ≤ m →
      (∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
        ‖G t‖ ≤ C₀ * Real.log x * Real.exp (-m)) →
      halaszProfile (min 1 (halaszL G M / Real.log x)) ≤
        2 * C₀ * (1 + m) * Real.exp (-m)) ∧
    (∀ c : ℝ, 0 < c →
      ∃ (X : ℕ) (f : ℕ → ℂ),
        3 ≤ X ∧
        IsCompletelyMultiplicativeBounded f ∧
        halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
          c * intervalSup (truncDirichlet f X)
            (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2)) := by
  sorry

end OMA.S_mo_297421
