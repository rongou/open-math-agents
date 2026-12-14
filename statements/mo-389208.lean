import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic

/-!
# Weierstrass Points in Artin-Schreier Extensions of k(x) (mo-389208)

Formalizes the exact valuation-theoretic resolution of MathOverflow 389208:
1. Artin-Schreier polynomial splitting `T^p - T - (b^p - b) = ∏_{j ∈ 𝔽_p} (T - (b + j))`
   in characteristic `p`, with pairwise distinct roots `b + j`.
2. Valuation localization at an unramified place `P | (x - a)`: if `∏_{j ∈ 𝔽_p} y_j = r`
   with `v(r) ≥ 1` and `v(y_i - y_j) = 0` for `i ≠ j`, then there is a unique `j₀ ∈ 𝔽_p`
   with `v(y_{j₀}) ≥ 1`, all other `j ≠ j₀` satisfy `v(y_j) = 0`, and `v(y_{j₀}) = v(r)`.
3. Exact multiplicity criterion and degree bound for the Artin-Schreier numerator
   `P_a(X) = f(X) * q(a) - f(a) * q(X)` where `q(X) = ∏ (X - a_i)^{m_i}` and `deg f < ∑ m_i`:
   `1 ≤ rootMultiplicity a P_a ≤ ∑ m_i`, and `rootMultiplicity a P_a = 1 ↔ (f' q - f q')(a) ≠ 0`.
4. Explicit counterexample showing `v_P(y - (b + j)) = 1` can fail for all `j ∈ 𝔽_p`
   (e.g. `f(X) = (X - 1)^2`, `q(X) = X^3` at `a = 1`, giving valuation `2` for `j₀` and `0` for `j ≠ j₀`).
5. Unconditional differential orders at unramified points via the local uniformizer `x - a`
   (`v_P((x - a)^n dx) = n`) and the Garcia / Riemann-Hurwitz genus parity identity.
-/

namespace OMA.S_mo_389208

open Polynomial

section Definitions

/-- Cast an element of `ZMod p` to a field `k` via its canonical representative in `ℕ`. -/
def zmodCast {p : ℕ} (k : Type) [AddMonoidWithOne k] (j : ZMod p) : k :=
  ((j.val : ℕ) : k)

/-- The denominator polynomial `q(X) = ∏_{i} (X - a_i)^{m_i}` of an Artin-Schreier
normal-form rational function `f(X) / q(X)`. -/
noncomputable def asDenom {k : Type} [Field k] {r : ℕ}
    (poles : Fin r → k) (mults : Fin r → ℕ) : Polynomial k :=
  ∏ i : Fin r, (X - C (poles i)) ^ (mults i)

/-- The numerator polynomial `P_a(X) = f(X) * q(a) - f(a) * q(X)` of `R(X) - R(a)`
for `R(X) = f(X) / q(X)` at an unramified point `a` (`q(a) ≠ 0`). -/
noncomputable def asDiffNum {k : Type} [Field k]
    (f q : Polynomial k) (a : k) : Polynomial k :=
  f * C (q.eval a) - C (f.eval a) * q

/-- Twice the genus `2g = (p - 1) * (-2 + ∑ (m_i + 1))` of the Artin-Schreier curve
`y^p - y = f(x) / ∏ (x - a_i)^{m_i}` with `r ≥ 1` ramified places and `p ∤ m_i`. -/
def garciaTwiceGenus {r : ℕ} (p : ℕ) (mults : Fin r → ℕ) : ℕ :=
  (p - 1) * (∑ i : Fin r, (mults i + 1) - 2)

end Definitions

/-- Complete formalization of the valuation and differential-order problem in
Artin-Schreier extensions of `k(x)` (MathOverflow 389208). -/
theorem main :
    -- Part 1: Artin-Schreier polynomial splitting and pairwise distinctness of roots b + j
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (b : k),
      (X ^ p - X - C (b ^ p - b) : Polynomial k) =
        ∏ j : ZMod p, (X - C (b + zmodCast k j)) ∧
      (∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ →
        (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0)) ∧
    -- Part 2: Exact valuation localization at an unramified place P | (x - a)
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (v : R → ℕ)
      (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
      (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
      (y : ZMod p → R) (r : R)
      (hprod : (∏ j : ZMod p, y j) = r)
      (hnz : ∀ j : ZMod p, y j ≠ 0) (hrnz : r ≠ 0)
      (hr : 1 ≤ v r)
      (hsep : ∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0),
      ∃ j₀ : ZMod p,
        1 ≤ v (y j₀) ∧
        (∀ j : ZMod p, j ≠ j₀ → v (y j) = 0) ∧
        v (y j₀) = v r) ∧
    -- Part 3: Multiplicity bounds 1 ≤ v_a(R(x) - R(a)) ≤ ∑ m_i and derivative criterion
    (∀ (k : Type) [Field k] (r : ℕ) (poles : Fin r → k) (mults : Fin r → ℕ)
      (f : Polynomial k) (a : k)
      (hm_pos : ∀ i : Fin r, 1 ≤ mults i)
      (hpoles : ∀ i : Fin r, a ≠ poles i)
      (hf_nz : f ≠ 0)
      (hf_deg : f.natDegree < ∑ i : Fin r, mults i),
      let q := asDenom poles mults
      let P := asDiffNum f q a
      P ≠ 0 ∧
      1 ≤ Polynomial.rootMultiplicity a P ∧
      Polynomial.rootMultiplicity a P ≤ ∑ i : Fin r, mults i ∧
      (Polynomial.rootMultiplicity a P = 1 ↔
        f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a ≠ 0)) ∧
    -- Part 4: Explicit counterexample where v_P(y - (b + j)) = 1 fails for all j ∈ 𝔽_p
    (∃ (p : ℕ) (_ : Fact p.Prime) (f : Polynomial (ZMod p)) (poles : Fin 1 → ZMod p)
      (mults : Fin 1 → ℕ) (a : ZMod p),
      (∀ i : Fin 1, 1 ≤ mults i) ∧
      (∀ i : Fin 1, a ≠ poles i) ∧
      f ≠ 0 ∧
      f.natDegree < ∑ i : Fin 1, mults i ∧
      let q := asDenom poles mults
      let P := asDiffNum f q a
      2 ≤ Polynomial.rootMultiplicity a P ∧
      ∀ (R : Type) [CommRing R] (v : R → ℕ)
        (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
        (y : ZMod p → R) (r : R),
        (∏ j : ZMod p, y j) = r →
        (∀ j : ZMod p, y j ≠ 0) → r ≠ 0 →
        v r = Polynomial.rootMultiplicity a P →
        (∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) →
        ∀ j : ZMod p, v (y j) ≠ 1) ∧
    -- Part 5: Unconditional differential orders via uniformizer x - a and Garcia genus parity
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) (mults : Fin r → ℕ),
      (∀ i : Fin r, 1 ≤ mults i) →
      (∀ i : Fin r, ¬ p ∣ mults i) →
      2 ∣ garciaTwiceGenus p mults ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (v : R → ℕ)
        (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (t : R) (ht_nz : t ≠ 0) (ht_unif : v t = 1) (n : ℕ),
        n < garciaTwiceGenus p mults / 2 →
        t ^ n ≠ 0 ∧ v (t ^ n) = n)) := by
  sorry

end OMA.S_mo_389208
