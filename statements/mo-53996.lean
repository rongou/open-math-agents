import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.S_mo_53996

/--
MathOverflow 53996: Tate-Shafarevich group of a non-principally polarized abelian
variety `A/k` with a polarization of degree `d`.

Formalizes both the alternating-pairing square-order theorem (Cassels-Tate /
Tate-Flach) and the resulting factorization `|Sha(A/k)| = k * m²` with `k ∣ 2 * d`:
1. (Nondegenerate alternating pairing implies square order) Let `H` be a finite
   abelian group and `N ≥ 1` a multiple of the exponent of `H` (`∀ x : H, N • x = 0`).
   If `H` admits a nondegenerate alternating bilinear pairing `B : H →+ H →+ ZMod N`
   (`∀ x, B x x = 0`, and `(∀ y, B x y = 0) → x = 0`), then `IsSquare (Fintype.card H)`.
2. (Order of `Sha(A/k)` for a degree-`d` polarization) For any `N ≥ 1` and `d ≥ 1`,
   if for every odd prime `p` not dividing `d` the `p`-primary part
   `p ^ (N.factorization p)` is a square (as given by Tate-Flach for `Sha(A/k)[p^∞]`),
   then there exist `k, m : ℕ` with `1 ≤ k`, `1 ≤ m`, `k ∣ 2 * d`, and `N = k * m ^ 2`.

Credit: @yhay81
-/
theorem main :
    (∀ (H : Type*) [AddCommGroup H] [Fintype H] (N : ℕ) [NeZero N],
      (∀ x : H, N • x = 0) →
      ∀ (B : H →+ H →+ ZMod N),
        (∀ x : H, B x x = 0) →
        (∀ x : H, (∀ y : H, B x y = 0) → x = 0) →
        IsSquare (Fintype.card H)) ∧
    (∀ (N d : ℕ), 1 ≤ N → 1 ≤ d →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ d) → IsSquare (p ^ (N.factorization p))) →
      ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ k ∣ 2 * d ∧ N = k * m ^ 2) := by
  sorry

end OMA.S_mo_53996
