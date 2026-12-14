import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Image of the ideal class group of an imaginary quadratic field under a homomorphism

Source: https://mathoverflow.net/questions/284560

A quadratic number field of discriminant `-(d : ℤ)`, with `d > 0`, is the
imaginary quadratic field of fundamental discriminant `-d` in the question.
The integer `classMinimum K C` is the least absolute norm of a nonzero integral
ideal in the class `C`. In Gauss's correspondence this is the least positive
integer represented by the form. Indeed, for a nonzero integral ideal
`I`, the form on its lattice is the element norm divided by the ideal norm.
For each nonzero element `x` of `I`, the ideal `(x) / I` is integral and its
norm is this quotient. Conversely, every integral ideal of class `[I]⁻¹`
is obtained this way. The inverse convention for Gauss's correspondence also
gives the same count since inversion permutes the fourth powers.

The answer is a finite formula. For every nonzero ideal `J` of norm at most
`d`, test elements of `J^4` with positive absolute norm at most
`n * absNorm(J)^4`. Count `n` once if `n^4 ≤ d` and some such `J` has a
nonempty test set in which every element has norm exactly
`n * absNorm(J)^4`. This uses ideal arithmetic and element norms. The bound
`d` for the ideal search follows from Minkowski's bound. The element search
uses a bound on the norms of the complex embeddings. The ideals of norm
`m` can be enumerated as inverse images of ideals of index `m` in
`𝓞 K / (m)`. For an embedding bound `B`, the element search is over
algebraic integers of degree at most two. Their monic minimal polynomials
have coefficients bounded in absolute value by `2 * max B 1 ^ 2`.
-/

open scoped NumberField nonZeroDivisors

namespace OMA.S_mo_284560

open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The absolute norm of a nonzero integral ideal. -/
noncomputable def idealNorm (I : (Ideal (𝓞 K))⁰) : ℕ :=
  Ideal.absNorm (I : Ideal (𝓞 K))

/-- The least positive integral ideal norm in a class. -/
noncomputable def classMinimum (C : ClassGroup (𝓞 K)) : ℕ := by
  classical
  refine Nat.find (p := fun n => ∃ I : (Ideal (𝓞 K))⁰,
    ClassGroup.mk0 I = C ∧ idealNorm K I = n) ?_
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C
  exact ⟨_, I, hI, rfl⟩

/-- The absolute value of the field norm of an algebraic integer. -/
noncomputable def elementNorm (x : 𝓞 K) : ℕ :=
  (Algebra.norm ℤ x).natAbs

/-- Nonzero integral ideals of absolute norm at most the specified bound. -/
noncomputable def idealsUpTo (B : ℕ) : Finset (Ideal (𝓞 K))⁰ :=
  (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) B).toFinset

/-- Algebraic integers whose complex conjugates have norm at most the specified bound. -/
noncomputable def elementsUpTo (B : ℕ) : Finset (𝓞 K) :=
  (Set.Finite.preimage (Set.injOn_of_injective (RingOfIntegers.coe_injective (K := K)))
    (NumberField.Embeddings.finite_of_norm_le K ℂ (B : ℝ))).toFinset

/-- The finite element search for the ideal `J^4` and the candidate minimum `n`. -/
noncomputable def normTest (J : (Ideal (𝓞 K))⁰) (n : ℕ) : Finset (𝓞 K) := by
  classical
  let B := n * (idealNorm K J) ^ 4
  exact (elementsUpTo K B).filter fun x =>
    x ∈ (J : Ideal (𝓞 K)) ^ 4 ∧ 0 < elementNorm K x ∧ elementNorm K x ≤ B

/-- An explicit count using bounded ideals and bounded algebraic integers. -/
noncomputable def cardinalityFormula (d : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 d).filter fun n => n ^ 4 ≤ d ∧
    ∃ J ∈ idealsUpTo K d, (normTest K J n).Nonempty ∧
      ∀ x ∈ normTest K J n, elementNorm K x = n * (idealNorm K J) ^ 4).card

/-- Count the distinct minima represented by fourth-power classes under the cutoff. -/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] (d : ℕ),
      0 < d → Module.finrank ℚ K = 2 → discr K = -(d : ℤ) →
      {n : ℕ | ∃ C : ClassGroup (𝓞 K),
        classMinimum K (C ^ 4) = n ∧ n ^ 4 ≤ d}.ncard = cardinalityFormula K d := by sorry

end OMA.S_mo_284560
