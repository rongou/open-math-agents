import Mathlib.Data.Real.Basic

/-!
# Ultrametric induced by a point-separating sequence of restrictions

Source: https://mathoverflow.net/questions/322397, question body ("Give $\mathcal{E}_\lambda$
the metric $d$ where $d(j, j) = 0$ and where if $j \neq k$, then $d(j, k) = \frac{1}{n + 1}$
where $n$ is the least natural number such that $j|_{V_{\alpha_n}} \neq k|_{V_{\alpha_n}}$.").

Abstracting the restriction maps `j ↦ j|_{V_{α_n}}` to any point-separating sequence of
functions `f : (n : ℕ) → E → A n` (`∀ j k, j ≠ k → ∃ n, f n j ≠ f n k`), we define
`sepDist f hsep j k := if h : j = k then 0 else 1 / (Nat.find (hsep j k h) + 1)` and
state that it defines an ultrametric on `E`: nonnegative, zero iff `j = k`, symmetric, and
satisfying the strong triangle inequality `d j l ≤ max (d j k) (d k l)`.

Credit: @yhay81

Not stated here: completeness of `E_λ` or the descriptive set-theoretic complexity of
`E_n(λ)` and `E_ω(λ)` for elementary embeddings `j : V_λ → V_λ`.
-/

namespace OMA.S_mo_322397

open Classical in
noncomputable def sepDist {E : Type} {A : ℕ → Type} (f : (n : ℕ) → E → A n)
    (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k) (j k : E) : ℝ :=
  if h : j = k then 0 else (1 : ℝ) / ((Nat.find (hsep j k h) : ℝ) + 1)

theorem main :
    ∀ (E : Type) (A : ℕ → Type) (f : (n : ℕ) → E → A n)
      (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k),
      (∀ j k : E, 0 ≤ sepDist f hsep j k) ∧
      (∀ j k : E, sepDist f hsep j k = 0 ↔ j = k) ∧
      (∀ j k : E, sepDist f hsep j k = sepDist f hsep k j) ∧
      (∀ j k l : E, sepDist f hsep j l ≤ max (sepDist f hsep j k) (sepDist f hsep k l)) := by
  sorry

end OMA.S_mo_322397
