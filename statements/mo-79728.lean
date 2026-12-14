import Mathlib.Algebra.Field.Defs

/-!
# Euler Class via the Splitting Principle for Real Vector Bundles

Formalization of the algebraic and cohomological structure behind the
splitting principle for the Euler class of real vector bundles:
1. Odd-rank vanishing (`-e = e → e = 0` when `2 ≠ 0`) and characteristic-2 obstruction.
2. `W(SO(2n))`-invariance of the Euler polynomial `∏ x_i` under even sign flips
   vs. orientation-reversal negation under odd sign flips, plus transposition invariance.
3. Top Pontryagin identity `p_n = e^2`, full `O(2n)`-invariance of `p_n`, and
   sign ambiguity of complexification (`p_n(x) = p_n(y)` with `e(x) ≠ e(y)`).
4. Uniqueness of the Euler class from injectivity of `g^* : H^*(M) → H^*(N)`
   and non-uniqueness in the presence of a nontrivial kernel.
-/

namespace OMA.S_mo_79728

/-- Euler polynomial `∏_{i=0}^{n-1} x_i` on splitting roots `x : Fin n → R`. -/
def eulerPoly {R : Type} [Mul R] [One R] : ∀ (n : ℕ), (Fin n → R) → R
  | 0, _ => 1
  | n + 1, x => x 0 * eulerPoly n (fun i => x i.succ)

/-- Top Pontryagin polynomial `∏_{i=0}^{n-1} x_i^2` on splitting roots `x : Fin n → R`. -/
def topPontryagin {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) : R :=
  eulerPoly n (fun i => x i ^ 2)

/-- Swap two indices `a, b : Fin n` in a tuple `x : Fin n → R`. -/
def swapFin {R : Type} {n : ℕ} (a b : Fin n) (x : Fin n → R) (i : Fin n) : R :=
  if i = a then x b else if i = b then x a else x i

theorem main :
    (∀ {F : Type} [Field F], ((2 : F) ≠ 0 → ∀ e : F, -e = e → e = 0) ∧
      ((2 : F) = 0 → ∃ e : F, e ≠ 0 ∧ -e = e)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (ε x : Fin n → R),
      eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (ε x : Fin n → R),
      (eulerPoly n ε = 1 → eulerPoly n (fun i => ε i * x i) = eulerPoly n x) ∧
      (eulerPoly n ε = -1 → eulerPoly n (fun i => ε i * x i) = -eulerPoly n x)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (a b : Fin n) (x : Fin n → R),
      eulerPoly n (swapFin a b x) = eulerPoly n x) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R),
      topPontryagin n x = (eulerPoly n x) ^ 2) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (ε x : Fin n → R),
      (∀ i, ε i = 1 ∨ ε i = -1) →
      topPontryagin n (fun i => ε i * x i) = topPontryagin n x) ∧
    (∀ {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) (hn : 1 ≤ n),
      ∃ x y : Fin n → F, topPontryagin n x = topPontryagin n y ∧
        eulerPoly n y = -eulerPoly n x ∧ eulerPoly n x ≠ eulerPoly n y) ∧
    (∀ {H_M H_N : Type} (gStar : H_M → H_N) (target : H_N) (e₁ e₂ : H_M),
      Function.Injective gStar → gStar e₁ = target → gStar e₂ = target → e₁ = e₂) ∧
    (∀ {H_M H_N : Type} [AddCommGroup H_M] [AddCommGroup H_N]
      (gStar : H_M → H_N),
      (∀ a b, gStar (a + b) = gStar a + gStar b) →
      (∃ k : H_M, k ≠ 0 ∧ gStar k = 0) →
      ∀ e : H_M, ∃ e' : H_M, e' ≠ e ∧ gStar e' = gStar e) := by
  sorry

end OMA.S_mo_79728
