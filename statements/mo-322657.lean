import Mathlib

/-!
Source: https://mathoverflow.net/questions/322657

The question asks how to calculate the ordinary ideal class group of the finite abelian
extension of ℚ attached to an open finite-index subgroup U of the rational idèle class group.

Use the finite cyclotomic encoding of U described in the source's first comment. Choose a
modulus n > 0 for which U contains the principal congruence subgroup, and let H be the resulting
subgroup of (ℤ/nℤ)ˣ. By the class field correspondence in the question, the field attached to
U is the fixed field of H in ℚ(ζₙ), using the usual action on ζₙ. The claim below takes this
finite encoding as input and constructs a multiplication table for its ideal class group.

Use the nonzero integral ideals of norm at most the rounded-up Minkowski bound B, enlarged
to include the unit ideal. Choose units whose logarithms form a real basis after omitting one
infinite place. Such units exist, and a search over algebraic integers and their inverses can
find them by certifying a nonzero real determinant with interval approximations.

For any such basis and any natural R greater than its displayed archimedean bound, use the
finite box of algebraic integers with absolute value at most R at every infinite place.
An ideal that is a product of at most three of the bounded ideals is principal exactly when
it has a generator in this box. The table entry (I,J,K) holds if some bounded ideal L gives
two principal products IJL and KL. Every class is represented. Taking J to be the unit
ideal gives equality of representatives, and the ternary table gives multiplication on
the resulting classes. The fixed field, its ring of integers, bounded ideals, and bounded
algebraic integers can be enumerated using ordinary exact number field arithmetic.
-/

namespace OMA.S_mo_322657

open scoped nonZeroDivisors NumberField Classical
open NumberField NumberField.InfinitePlace NumberField.Units

noncomputable abbrev FieldOf (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) :=
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast (NeZero.ne n)⟩
  letI : Algebra ℚ (CyclotomicField n ℚ) := CyclotomicField.algebra n ℚ
  let hK := CyclotomicField.isCyclotomicExtension n ℚ
  IntermediateField.fixedField
    (H.comap (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) (hK := hK)).toMonoidHom)

noncomputable def idealBound (K : Type) [Field K] [NumberField K] : ℕ :=
  max 1 ⌈(4 / Real.pi) ^ nrComplexPlaces K *
    ((Nat.factorial (Module.finrank ℚ K) : ℝ) / (Module.finrank ℚ K : ℝ) ^
      Module.finrank ℚ K * Real.sqrt |(discr K : ℝ)|)⌉₊

abbrev SmallIdeal (K : Type) [Field K] [NumberField K] :=
  {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ idealBound K}

abbrev LogBasis (K : Type) [Field K] [NumberField K] :=
  Module.Basis (Fin (rank K)) ℝ (dirichletUnitTheorem.logSpace K)

def IsUnitBasis {K : Type} [Field K] [NumberField K] (b : LogBasis K) : Prop :=
  ∀ i, ∃ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = b i

noncomputable def generatorBound {K : Type} [Field K] [NumberField K] (b : LogBasis K) : ℝ :=
  Real.exp (Real.log ((idealBound K : ℝ) ^ 3) +
    (Nat.card (InfinitePlace K) : ℝ) * ∑ i, ‖b i‖)

abbrev IntegerBox (K : Type) [Field K] (R : ℕ) :=
  {x : 𝓞 K // ∀ w : InfinitePlace K, w (x : K) ≤ (R : ℝ)}

def FoundGenerator {K : Type} [Field K] (R : ℕ) (I : Ideal (𝓞 K)) : Prop :=
  ∃ x : IntegerBox K R, Ideal.span {x.1} = I

def Entry {K : Type} [Field K] [NumberField K] (R : ℕ)
    (I J T : SmallIdeal K) : Prop :=
  ∃ L : SmallIdeal K,
    FoundGenerator R (I.1.1 * J.1.1 * L.1.1) ∧ FoundGenerator R (T.1.1 * L.1.1)

theorem main : ∀ (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ),
    let K := FieldOf n H
    Finite (SmallIdeal K) ∧
    (∃ b : LogBasis K, IsUnitBasis b) ∧
    Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) ∧
    ∀ (b : LogBasis K), IsUnitBasis b → ∀ (R : ℕ), generatorBound b < (R : ℝ) →
      Finite (IntegerBox K R) ∧
      (∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
        (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1)) ∧
      ∀ I J T : SmallIdeal K,
        Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
  sorry

end OMA.S_mo_322657
