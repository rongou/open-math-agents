import Mathlib

/-!
# Random sets and invariant extensions of Lebesgue measure

Credit: @evnsnclr
-/

namespace OMA.S_mo_279866

open Set MeasureTheory

abbrev UnitInterval := ↥(Set.Icc (0 : ℝ) 1)

def IsLebesgueExtension (m : MeasurableSpace UnitInterval)
    (lam : @Measure UnitInterval m) : Prop :=
  ∀ B : Set UnitInterval,
    NullMeasurableSet (Subtype.val '' B) (volume : Measure ℝ) →
      @MeasurableSet UnitInterval m B ∧ lam B = volume (Subtype.val '' B)

def IsTranslationInvariant (m : MeasurableSpace UnitInterval)
    (lam : @Measure UnitInterval m) : Prop :=
  ∀ (A : Set UnitInterval) (t : ℝ),
    @MeasurableSet UnitInterval m A →
      let shifted := (fun x : UnitInterval => (x : ℝ) + t) '' A
      shifted ⊆ Set.Icc (0 : ℝ) 1 →
        @MeasurableSet UnitInterval m (Subtype.val ⁻¹' shifted) ∧
          lam (Subtype.val ⁻¹' shifted) = lam A

/--
Alexander Pruss, https://mathoverflow.net/questions/279866.

The first question asks whether there is a probability law on subsets of the closed unit
interval and a translation-invariant Lebesgue extension such that, for each fixed permutation
and each fixed Lebesgue-measurable test set, the image of a sampled subset is measurable for
the extension and occupies half the test set by measure, almost surely.

The phrase Given AC is read in Lean's classical foundations. A probability measure on
`2^[0,1]` has the full collection of subsets as its sample space, with an existentially
quantified sigma-algebra since the question specifies no sigma-algebra on that space.
The phrase almost all is interpreted as holding outside a null set for this law.
An extension of Lebesgue measure contains all sets measurable for completed Lebesgue
measure and agrees with it there. Here `NullMeasurableSet` for real `volume` describes
that completion. Translation invariance on `[0,1]` means that every real translate
of a measurable set that lies entirely in `[0,1]` is measurable with the same measure.
Pruss confirms that a permutation is any bijection of `[0,1]` and that it is fixed
before the almost-sure condition (https://mathoverflow.net/questions/279866#comment691059_279866).
The order of the test-set quantifier is likewise taken from the first question.

Controls compare the half-measure equation against exact rational arithmetic for the
identity and a nonidentity permutation on a four-point uniform model, with the full set,
a two-point set and a singleton as test sets. For the sampled set `{0, 1}`, the full
test set gave `1/2` on both sides for both permutations. The test set `{0, 1}` gave
`1/2` under the identity and `1/4` under the swap of `1` and `2`, against `1/4` on
the right. The test set `{0}` gave `1/4` against `1/8` in both cases.

Not stated here: The follow-up variants dropping translation invariance, the half-measure
equation, or both are separate questions. This statement covers the first question.
-/
theorem main :
    ∃ (mSample : MeasurableSpace (Set UnitInterval))
      (mu : @Measure (Set UnitInterval) mSample)
      (mInterval : MeasurableSpace UnitInterval)
      (lam : @Measure UnitInterval mInterval),
      mu Set.univ = 1 ∧
      IsLebesgueExtension mInterval lam ∧
      IsTranslationInvariant mInterval lam ∧
      ∀ (pi : Equiv.Perm UnitInterval) (B : Set UnitInterval),
        NullMeasurableSet (Subtype.val '' B) (volume : Measure ℝ) →
          ∀ᵐ A ∂mu, @MeasurableSet UnitInterval mInterval (pi '' A) ∧
            lam (pi '' A ∩ B) = (1 / 2 : ENNReal) * lam B := by
  sorry

end OMA.S_mo_279866

