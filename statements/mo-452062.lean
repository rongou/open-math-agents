import Mathlib.Algebra.DualNumber

/-! # Finality of residual gerbes (dual numbers non-reducedness and factorization)
Source: https://mathoverflow.net/questions/452062
Credit: @yhay81

In the question on finality of residual gerbes, the reducedness hypothesis on
the test stack `𝒴` is needed because of non-reduced counterexamples such as the
identity map on the dual numbers `Spec (k[ε]/(ε²))`.

We formalize the underlying algebraic facts over any nontrivial commutative ring `k`:
1. The dual numbers `DualNumber k` are not reduced (`¬ IsReduced (DualNumber k)`),
   since `DualNumber.eps ≠ 0` while `DualNumber.eps ^ 2 = 0`.
2. The identity ring homomorphism `RingHom.id (DualNumber k)` does not factor
   through the residue projection `(TrivSqZeroExt.fstHom k k k).toRingHom : DualNumber k →+* k`.
3. Conversely, for every commutative ring `R` that is reduced (`IsReduced R`), every
   ring homomorphism `f : DualNumber k →+* R` annihilates `DualNumber.eps` and
   factors uniquely through `(TrivSqZeroExt.fstHom k k k).toRingHom`.
-/
namespace OMA.S_mo_452062

theorem main :
    ∀ (k : Type) [CommRing k] [Nontrivial k],
      (¬ IsReduced (DualNumber k)) ∧
      (¬ ∃ g : k →+* DualNumber k,
        g.comp (TrivSqZeroExt.fstHom k k k).toRingHom = RingHom.id (DualNumber k)) ∧
      (∀ (R : Type) [CommRing R] [IsReduced R] (f : DualNumber k →+* R),
        f DualNumber.eps = 0 ∧
        ∃! g : k →+* R, g.comp (TrivSqZeroExt.fstHom k k k).toRingHom = f) := by
  sorry

end OMA.S_mo_452062
