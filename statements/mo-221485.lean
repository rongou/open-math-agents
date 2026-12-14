import Mathlib

/-!
# Weakly null sequences in the bidual quotient

Source: https://mathoverflow.net/questions/221485
Asker: Dongyang Chen
Credit: @evnsnclr

The first question asks whether every weakly null sequence in the quotient of
a Banach space's bidual by its canonical image has a weakly Cauchy lift through
the canonical quotient map, with equality at every index.

Conventions:
* The opening sentence takes X to be a space. The Banach-spaces tag and the
  final reference to copies of ℓ₁ give the Banach-space reading. The question
  leaves the scalar field unspecified, so the statement covers real and
  complex Banach spaces.
* In the opening sentence, X is identified with the range of the canonical
  evaluation embedding into the normed bidual. The quotient has its quotient
  norm.
* The sentences describing the weakly null sequence and asking for a weakly
  Cauchy sequence use the continuous scalar-valued dual of each respective
  space. Sequences are indexed by ℕ, and the requested equality holds for
  every index.

Not stated here: the follow-up restricted to spaces containing no copy of ℓ₁,
because main states the first, unrestricted question.

Counterexample reference: the Foiaş–Singer dense-jump construction on real
C[0,1], Section 2 and Lemma 2.2 of
https://matematicas.unex.es/~fcabello/files/printable/32pub.pdf#page=5.
The jump functions can be represented in the bidual using weak-star cluster
points of continuous ramps.

Numerical control: for one, two, and three jumps with disjoint ramp intervals,
compared the maximum sampled absolute error of the step sum minus the ramp sum
with the largest absolute coefficient. The bound held on a 65-point rational
grid for all coefficients in {-2, -1, 0, 1, 2}.
Lean also checked the one-dimensional real and complex specializations and
verified the zero lift of the zero sequence over ℝ.
-/

namespace OMA.S_mo_221485

open Filter Topology

variable (𝕜 : Type*) [RCLike 𝕜]
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

abbrev Bidual := StrongDual 𝕜 (StrongDual 𝕜 X)

noncomputable abbrev canonicalImage : Submodule 𝕜 (Bidual 𝕜 X) :=
  (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap.range

abbrev BidualQuotient :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := 𝕜) (M := Bidual 𝕜 X))
    (canonicalImage 𝕜 X)

noncomputable def quotientMap (x : Bidual 𝕜 X) : BidualQuotient 𝕜 X :=
  Quotient.mk _ x

theorem main :
    ∀ [CompleteSpace X] (f : ℕ → BidualQuotient 𝕜 X),
      (∀ φ : StrongDual 𝕜 (BidualQuotient 𝕜 X),
        Tendsto (fun n => φ (f n)) atTop (𝓝 0)) →
      ∃ x : ℕ → Bidual 𝕜 X,
        (∀ ψ : StrongDual 𝕜 (Bidual 𝕜 X), CauchySeq (fun n => ψ (x n))) ∧
        ∀ n, quotientMap 𝕜 X (x n) = f n := by
  sorry

end OMA.S_mo_221485
