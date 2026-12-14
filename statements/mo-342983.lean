import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Cardinality of `GL_m(𝔽_q)`, invertibility probability, and the `Bun_n(ℙ¹)` point-count identity

Source: https://mathoverflow.net/questions/342983 (question body and comments).
Credit: @yhay81

The question computes the point count of `Bun_n(ℙ¹)` over a finite field `𝔽_q` from Harder's
formula and the zeta function `Z(ℙ¹, t) = ((1 - t)(1 - q t))⁻¹`, rewriting it in terms of
`|GL_{n-1}(𝔽_q)|` and `|GL_n(𝔽_q)|` so that the ratio of the generic bundle `η = 𝒪^{⊕ n}`
(with weight `1 / |GL_n(𝔽_q)|`) to `[Bun_n(ℙ¹)]` equals `|GL_{n-1}(𝔽_q)| / q^{(n-1)^2}`,
the probability that an `(n - 1) × (n - 1)` matrix over `𝔽_q` is invertible.

We formalize for any finite field `F` with `q := Fintype.card F` and any `m : ℕ`:
1. `Nat.card (Matrix.GeneralLinearGroup (Fin m) F) = ∏ i : Fin m, (q ^ m - q ^ (i : ℕ))`;
2. The invertibility probability identity in `ℚ`:
   `(Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) / (q : ℚ) ^ (m ^ 2) =
     ∏ i ∈ Finset.Icc 1 m, (1 - (q : ℚ) ^ (-(i : ℤ)))`;
3. For `n ≥ 1`, the exact `Bun_n(ℙ¹)` identity in `ℚ`:
   `(q : ℚ) ^ (1 - (n : ℤ) ^ 2) / ((q : ℚ) - 1) *
     ∏ i ∈ Finset.Icc 2 n, ((1 - (q : ℚ) ^ (-(i : ℤ))) * (1 - (q : ℚ) ^ (1 - (i : ℤ))))⁻¹ =
     (q : ℚ) ^ ((n - 1) ^ 2) /
       ((Nat.card (Matrix.GeneralLinearGroup (Fin (n - 1)) F) : ℚ) *
        (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ))`.

Not stated here: a geometric parametrization of `Bun_n(ℙ¹)` by `(n - 1) × (n - 1)` matrices.
-/

namespace OMA.S_mo_342983

/-- For any finite field `F` with `q := Fintype.card F`:
(1) `|GL_m(F)| = ∏ i : Fin m, (q ^ m - q ^ i)`;
(2) `|GL_m(F)| / q ^ (m ^ 2) = ∏ i ∈ Icc 1 m, (1 - q ^ (-i))`;
(3) for `1 ≤ n`, Harder's `Bun_n(ℙ¹)` zeta-function product equals
    `q ^ ((n - 1) ^ 2) / (|GL_{n-1}(F)| * |GL_n(F)|)`. -/
theorem main :
    ∀ {F : Type} [Field F] [Fintype F],
      (∀ m : ℕ,
        Nat.card (Matrix.GeneralLinearGroup (Fin m) F) =
          ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ (i : ℕ))) ∧
      (∀ m : ℕ,
        (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) /
            (Fintype.card F : ℚ) ^ (m ^ 2) =
          ∏ i ∈ Finset.Icc 1 m, (1 - (Fintype.card F : ℚ) ^ (-(i : ℤ)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (Fintype.card F : ℚ) ^ (1 - (n : ℤ) ^ 2) / ((Fintype.card F : ℚ) - 1) *
          ∏ i ∈ Finset.Icc 2 n,
            ((1 - (Fintype.card F : ℚ) ^ (-(i : ℤ))) *
              (1 - (Fintype.card F : ℚ) ^ (1 - (i : ℤ))))⁻¹ =
        (Fintype.card F : ℚ) ^ ((n - 1) ^ 2) /
          ((Nat.card (Matrix.GeneralLinearGroup (Fin (n - 1)) F) : ℚ) *
            (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ))) := by
  sorry

end OMA.S_mo_342983
