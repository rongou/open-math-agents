import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Nat

/-!
# The ultraproduct null-sequence set I_U is a closed two-sided ideal of ℓ^∞(ℕ, A)

Source: https://mathoverflow.net/questions/179257 (question body on the unanswered question).
Credit: @yhay81

In the setup of the question, the ultraproduct of a Banach/$C^*$-algebra $A$ along an
ultrafilter $\mathcal{U}$ on $\mathbb{N}$ is defined as the quotient of
$\ell^\infty(\mathbb{N}, A)$ by the null-sequence ideal
$$I_{\mathcal{U}} = \{(f_n)_n \in \ell^\infty(\mathbb{N}, A) \mid \lim_{n \to \mathcal{U}} \|f_n\| = 0\}.$$
This statement formalizes that for any normed ring `A` and any ultrafilter `𝒰 : Ultrafilter ℕ`,
modeling $\ell^\infty(\mathbb{N}, A)$ as `BoundedContinuousFunction ℕ A` with the sup-norm,
the set `nullSeqIdeal A 𝒰` is a closed two-sided ideal: it contains `0`, is closed under
addition, negation, and left/right multiplication by arbitrary elements of
`BoundedContinuousFunction ℕ A`, and is topologically closed in the sup-norm topology.

Not stated here: $C(X)$-algebras, ultracopowers $X^{\mathcal{U}}$, or Bankston's reduced
coproducts.
-/

namespace OMA.S_mo_179257

/-- The set of bounded sequences `f : ℕ →ᵇ A` whose norms tend to `0` along `𝒰`. -/
def nullSeqIdeal (A : Type) [NormedRing A] (𝒰 : Ultrafilter ℕ) :
    Set (BoundedContinuousFunction ℕ A) :=
  {f | Filter.Tendsto (fun n : ℕ => ‖f n‖) (𝒰 : Filter ℕ) (nhds 0)}

/-- For any normed ring `A` and ultrafilter `𝒰` on `ℕ`, `nullSeqIdeal A 𝒰` is a closed
two-sided ideal of `BoundedContinuousFunction ℕ A`. -/
theorem main :
    ∀ (A : Type) [NormedRing A] (𝒰 : Ultrafilter ℕ),
      let I := nullSeqIdeal A 𝒰
      (0 : BoundedContinuousFunction ℕ A) ∈ I ∧
      (∀ f ∈ I, ∀ g ∈ I, f + g ∈ I) ∧
      (∀ f ∈ I, -f ∈ I) ∧
      (∀ (g : BoundedContinuousFunction ℕ A), ∀ f ∈ I, g * f ∈ I ∧ f * g ∈ I) ∧
      IsClosed I := by
  sorry

end OMA.S_mo_179257
