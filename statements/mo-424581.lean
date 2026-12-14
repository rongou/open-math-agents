import Mathlib

/-!
# Is it possible to reconstruct the universally measurable sets in X from the $C^*$-algebra $C(X)^{**}$?

Source: https://mathoverflow.net/questions/424581
Credit: @myonlinecode1988

Sergei Akbarov (MathOverflow, 2022) asks, for compact Hausdorff spaces, whether the following
proposition can be true:

  If `X` and `Y` are two compact Hausdorff topological spaces such that their spaces
  `C(X)**` and `C(Y)**` are isomorphic as `C*`-algebras, then there exists a bijection
  `φ : X → Y` such that for each set `M ⊆ X`, `M` is universally measurable in `X` if and only
  if `φ(M)` is universally measurable in `Y`.

This is an OPEN yes/no QUESTION of the source, not a claim made by the source: the asker only
hopes it is true. We state it in its affirmative polarity; a proof of `main` or a proof of its
negation both settle the question. The thread has no answers or comments.

Conventions, taken from the source:
* `C(X)` is the `C*`-algebra of continuous complex-valued functions on `X` (sup norm),
  `C(X)* = M(X)` is its Banach dual (the regular Borel measures) and `C(X)**` the Banach bidual.
* The `C*`-algebra structure on `C(X)**` is the standard one of Dales, Dashiell, Lau and Strauss
  (`C_0(X)''`): the (first) Arens product
    `(f · a)(b) = f (a b)`,  `(Ψ · f)(a) = Ψ (f · a)`,  `(Φ □ Ψ)(f) = Φ (Ψ · f)`
  (`a b ∈ C(X)`, `f ∈ C(X)*`, `Φ Ψ ∈ C(X)**`), the involution
    `f*(a) = conj (f (a*))`,  `Φ*(f) = conj (Φ (f*))`,
  and the bidual norm. For `C(X)` the two Arens products coincide (Arens regularity).
  An isomorphism of `C*`-algebras is a linear bijection preserving product and involution
  (it is then automatically isometric), which is how the hypothesis is encoded.
* A set `M ⊆ X` is universally measurable if it is measurable with respect to each measure
  `μ ∈ C(X)*`, i.e. with respect to the completion of every (complex, hence of every positive)
  regular Borel measure. By the Riesz-Markov-Kakutani theorem the positive elements of `C(X)*`
  are exactly the finite regular Borel measures on `X` (Mathlib: `IsFiniteMeasure` and
  `Measure.Regular`), and measurability for the completion is `NullMeasurableSet`.
* `φ(M)` is the image `φ '' M`.
-/

open MeasureTheory

namespace OMA.S_mo_424581

section Bidual

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The bounded linear map `f ↦ (a ↦ f · a)` from `A*` to `L(A, A*)`, where
`(f · a)(b) = f (a * b)`; definitionally `dualActLL f a b = f (a * b)`. -/
noncomputable def dualActLL : StrongDual ℂ A →L[ℂ] (A →L[ℂ] StrongDual ℂ A) :=
  ((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
      (ContinuousLinearMap.mul ℂ A)).comp (ContinuousLinearMap.compL ℂ A A ℂ)

/-- The first Arens product on `A**`: `(Φ □ Ψ)(f) = Φ (Ψ · f)` where
`(Ψ · f)(a) = Ψ (f · a)` and `(f · a)(b) = f (a * b)`. -/
noncomputable def arensMul (Φ Ψ : StrongDual ℂ (StrongDual ℂ A)) :
    StrongDual ℂ (StrongDual ℂ A) :=
  Φ.comp ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ Ψ).comp dualActLL)

/-- The involution on `A*`: `f*(a) = conj (f (a*))`. -/
noncomputable def dualStar (f : StrongDual ℂ A) : StrongDual ℂ A where
  toFun a := star (f (star a))
  map_add' a b := by simp
  map_smul' c a := by simp [star_smul]
  cont := continuous_star.comp (f.continuous.comp continuous_star)

/-- `dualStar` as an additive map (it is conjugate-linear). -/
noncomputable def dualStarAdd : StrongDual ℂ A →+ StrongDual ℂ A where
  toFun := dualStar
  map_zero' := by ext a; simp [dualStar]
  map_add' f g := by ext a; simp [dualStar]

/-- The involution on `A**`: `Φ*(f) = conj (Φ (f*))`. -/
noncomputable def bidualStar (Φ : StrongDual ℂ (StrongDual ℂ A)) :
    StrongDual ℂ (StrongDual ℂ A) where
  toFun f := star (Φ (dualStar f))
  map_add' f g := by
    have : dualStar (f + g) = dualStar f + dualStar g := by ext a; simp [dualStar]
    simp [this]
  map_smul' c f := by
    have : dualStar (c • f) = star c • dualStar f := by ext a; simp [dualStar]
    simp [this]
  cont := by
    -- `dualStar` is continuous: it is additive and norm-nonincreasing
    have hb : ∀ f : StrongDual ℂ A, ‖dualStarAdd f‖ ≤ 1 * ‖f‖ := fun f => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => ?_)
      change ‖star (f (star a))‖ ≤ ‖f‖ * ‖a‖
      rw [norm_star]
      calc ‖f (star a)‖ ≤ ‖f‖ * ‖star a‖ := f.le_opNorm _
        _ = ‖f‖ * ‖a‖ := by rw [norm_star]
    exact continuous_star.comp
      (Φ.continuous.comp (AddMonoidHomClass.continuous_of_bound dualStarAdd 1 hb))

end Bidual

/-- `C(X)**`, the Banach bidual of the `C*`-algebra `C(X)` of continuous complex functions;
its `C*`-algebra structure is given by `arensMul` and `bidualStar`. -/
abbrev Bidual (X : Type*) [TopologicalSpace X] [CompactSpace X] :=
  StrongDual ℂ (StrongDual ℂ C(X, ℂ))

/-- `M ⊆ X` is universally measurable: it is measurable for the completion of every finite
regular Borel measure on `X`, i.e. of every (positive part of a) measure in `C(X)* = M(X)`. -/
def IsUniversallyMeasurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (M : Set X) : Prop :=
  ∀ μ : Measure X, IsFiniteMeasure μ → μ.Regular → NullMeasurableSet M μ

/-- Open question (Akbarov, MathOverflow 424581), stated affirmatively: if `C(X)**` and
`C(Y)**` are isomorphic as `C*`-algebras, then some bijection `φ : X → Y` maps exactly the
universally measurable subsets of `X` onto the universally measurable subsets of `Y`. -/
theorem main : ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y],
    (∃ T : Bidual X ≃ₗ[ℂ] Bidual Y,
      (∀ Φ Ψ : Bidual X, T (arensMul Φ Ψ) = arensMul (T Φ) (T Ψ)) ∧
      (∀ Φ : Bidual X, T (bidualStar Φ) = bidualStar (T Φ))) →
    ∃ φ : X ≃ Y, ∀ M : Set X,
      IsUniversallyMeasurable M ↔ IsUniversallyMeasurable (φ '' M) := by
  sorry

end OMA.S_mo_424581
