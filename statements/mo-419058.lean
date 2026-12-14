import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Pushforward of a line bundle need not equal the line bundle of the pushforward divisor for a birational contraction

Source: https://mathoverflow.net/questions/419058

Credit: @yhay81

The question asks under what conditions a morphism `f : X → Y` of normal varieties and a
Cartier divisor `D` satisfy `f_* ℒ(D) ≃ ℒ(f_* D)`, suggesting in particular the case of a
birational contraction.

As noted in the comment, this fails for birational contractions when `D` is not effective:
for the blow-up `f : Bl_0(𝔸²_k) → 𝔸²_k = Spec k[X, Y]` at the origin with exceptional
divisor `E`, the divisor pushforward is `f_*(-E) = 0` so `ℒ(f_*(-E)) = 𝒪_{𝔸²}` (with
global sections `R = k[X, Y]`), whereas the sheaf pushforward `f_* ℒ(-E)` has global
sections equal to the maximal ideal `𝔪₀ = (X, Y) ⊂ k[X, Y]` of polynomials vanishing at
the origin. Since `𝔪₀` is not a free rank-1 `k[X, Y]`-module (not a principal ideal),
`f_* ℒ(-E)` is not a line bundle and cannot be isomorphic to `ℒ(f_*(-E))`.

We represent `k[X, Y]` as `Polynomial (Polynomial k)` and `𝔪₀` as the ideal of
polynomials with zero constant term `(p.coeff 0).coeff 0 = 0`. The statement asserts that
`R ≃ₗ[R] 𝔪₀` as `R`-modules (corresponding to `f_* ℒ(-E) ≃ ℒ(f_*(-E))`), which is false.
-/

namespace OMA.S_mo_419058

open Polynomial

/-- The maximal ideal `𝔪₀ = (X, Y)` of `k[X][Y]` consisting of polynomials vanishing at `(0, 0)`. -/
def originIdeal (k : Type) [Field k] : Ideal (Polynomial (Polynomial k)) where
  carrier := {p | (p.eval 0).eval 0 = 0}
  add_mem' {a b} ha hb := by
    change ((a + b).eval 0).eval 0 = 0
    change (a.eval 0).eval 0 = 0 at ha
    change (b.eval 0).eval 0 = 0 at hb
    simp [ha, hb]
  zero_mem' := by
    change ((0 : Polynomial (Polynomial k)).eval 0).eval 0 = 0
    simp
  smul_mem' r {p} hp := by
    change ((r * p).eval 0).eval 0 = 0
    change (p.eval 0).eval 0 = 0 at hp
    simp [hp]

theorem main :
    ∀ (k : Type) [Field k],
      Nonempty (Polynomial (Polynomial k) ≃ₗ[Polynomial (Polynomial k)] originIdeal k) := by
  sorry

end OMA.S_mo_419058
