import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-! # Necessary Easton constraints on the continuum function
Source: https://mathoverflow.net/questions/227601
Credit: @yhay81

From the Easton-type questions about the global behavior of the continuum
function `κ ↦ 2 ^ κ` in ZFC in MO 227601, we formalize the three necessary
Easton constraints satisfied by the continuum function on cardinals:
1. Strict inflation (Cantor's theorem): `∀ κ : Cardinal, κ < 2 ^ κ`.
2. Monotonicity: `∀ κ λ : Cardinal, κ ≤ λ → 2 ^ κ ≤ 2 ^ λ`.
3. König's cofinality constraints: for every infinite cardinal `κ` (`ℵ₀ ≤ κ`),
   `κ < κ ^ κ.ord.cof` and `κ < (2 ^ κ).ord.cof`.
-/
namespace OMA.S_mo_227601

open Cardinal

theorem main :
    (∀ κ : Cardinal.{0}, κ < (2 : Cardinal.{0}) ^ κ) ∧
    (∀ κ μ : Cardinal.{0}, κ ≤ μ → (2 : Cardinal.{0}) ^ κ ≤ (2 : Cardinal.{0}) ^ μ) ∧
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      κ < κ ^ κ.ord.cof ∧ κ < ((2 : Cardinal.{0}) ^ κ).ord.cof) := by
  sorry

end OMA.S_mo_227601
