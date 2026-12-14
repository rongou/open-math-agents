import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Data.ZMod.Defs

/-! # Minimum rank of inverse complex and real vector bundles (Chern / Stiefel-Whitney lower bounds)
Source: https://mathoverflow.net/questions/330932
Credit: @yhay81

The question asks for the minimal rank of an inverse complex vector bundle
`ν_ℂ` (such that `ξ ⊕ ν_ℂ` is trivial) over a compact `n`-manifold `M`, and
the comment asks whether the classical upper bound `n` in the real case is
sharp.

The optimal universal bounds are `⌊n / 2⌋` (complex) and `n` (real). Both are
sharp, as shown by the total Chern class `c(O(1)) = 1 + h` in
`H^*(ℂP^m; ℤ) ≅ ℤ[h] / (h^{m+1})` (real dimension `n = 2m`) and the total
Stiefel–Whitney class `w(γ₁) = 1 + w` in
`H^*(ℝP^n; ℤ/2) ≅ (ℤ/2)[w] / (w^{n+1})`:
1. Over `ℤ`, any polynomial `q ∈ ℤ[X]` satisfying `(1 + X) * q ≡ 1 (mod X^{m+1})`
   (representing `c(ν_ℂ)` for an inverse complex bundle of `O(1)` on `ℂP^m`)
   has `q.coeff j = (-1)^j` for all `j ≤ m`; in particular `q.coeff m = (-1)^m ≠ 0`,
   forcing `q.natDegree ≥ m` (hence `rank_ℂ(ν_ℂ) ≥ m = ⌊(2m)/2⌋`).
2. Over `ZMod 2`, any polynomial `q ∈ (ZMod 2)[X]` satisfying
   `(1 + X) * q ≡ 1 (mod X^{n+1})` (representing `w(ν_ℝ)` for an inverse real
   bundle of the tautological line bundle on `ℝP^n`) has `q.coeff j = 1` for
   all `j ≤ n`; in particular `q.coeff n = 1 ≠ 0`, forcing `q.natDegree ≥ n`
   (hence `rank_ℝ(ν_ℝ) ≥ n`).
3. Moreover, the explicit truncated geometric series `∑_{j=0}^m (-1)^j X^j`
   (over `ℤ`) and `∑_{j=0}^n X^j` (over `ZMod 2`) achieve these exact minimal
   degrees `m` and `n`.
-/

namespace OMA.S_mo_330932

theorem main :
    (∀ (m : ℕ) (q : Polynomial ℤ),
      Polynomial.X ^ (m + 1) ∣ (1 + Polynomial.X) * q - 1 →
      (∀ j : ℕ, j ≤ m → q.coeff j = (-1 : ℤ) ^ j) ∧ m ≤ q.natDegree) ∧
    (∀ (m : ℕ),
      let q₀ : Polynomial ℤ :=
        ∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℤ) ^ j) * Polynomial.X ^ j
      Polynomial.X ^ (m + 1) ∣ (1 + Polynomial.X) * q₀ - 1 ∧ q₀.natDegree = m) ∧
    (∀ (n : ℕ) (q : Polynomial (ZMod 2)),
      Polynomial.X ^ (n + 1) ∣ (1 + Polynomial.X) * q - 1 →
      (∀ j : ℕ, j ≤ n → q.coeff j = 1) ∧ n ≤ q.natDegree) ∧
    (∀ (n : ℕ),
      let q₁ : Polynomial (ZMod 2) :=
        ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ j
      Polynomial.X ^ (n + 1) ∣ (1 + Polynomial.X) * q₁ - 1 ∧ q₁.natDegree = n) := by
  sorry

end OMA.S_mo_330932
