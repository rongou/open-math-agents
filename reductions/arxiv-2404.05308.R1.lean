import OMAStatements.S_arxiv_2404_05308

/-!
# Reduction of arxiv-2404.05308 (crossing numbers of twisted knots)

For a smooth knot K in the solid torus complement of the axis with wrapping number w ≥ 2, the
target is c(Tⁿ K)/n → w(w-1), where Tⁿ is the n-fold full twist along the axis.

The limit is split into its two one-sided halves, which are proved by quite different means:

* H1 (lower bound): every b < w(w-1) is eventually below c(Tⁿ K)/n. This is the hard
  direction: it needs a lower bound on the crossing number of every diagram of the twisted
  knot (via the wrapping number, bridge or braid index arguments).
* H2 (upper bound): every b > w(w-1) is eventually above c(Tⁿ K)/n. This comes from exhibiting
  explicit diagrams: twisting a diagram of K adds n·w(w-1) crossings plus a bounded number.

The main theorem combines them with the order characterisation of convergence in ℝ.
-/

namespace OMA.R_arxiv_2404_05308_R1

open Filter Set OMA.S_arxiv_2404_05308
open scoped ContDiff Topology

/-- Asymptotic lower bound for the crossing numbers of the twisted knots. -/
def H1 : Prop :=
  ∀ K : Knot, IsSmoothKnot K → (∀ z : Circle, K z ∈ axisComplement) →
    2 ≤ wrappingNumber K →
    ∀ b : ℝ, b < (wrappingNumber K : ℝ) * ((wrappingNumber K : ℝ) - 1) →
      ∀ᶠ n : ℕ in atTop, b < (crossingNumber (twist n ∘ K) : ℝ) / (n : ℝ)

/-- Asymptotic upper bound for the crossing numbers of the twisted knots. -/
def H2 : Prop :=
  ∀ K : Knot, IsSmoothKnot K → (∀ z : Circle, K z ∈ axisComplement) →
    2 ≤ wrappingNumber K →
    ∀ b : ℝ, (wrappingNumber K : ℝ) * ((wrappingNumber K : ℝ) - 1) < b →
      ∀ᶠ n : ℕ in atTop, (crossingNumber (twist n ∘ K) : ℝ) / (n : ℝ) < b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_05308.main := by
  intro h1 h2 K hK hax hw
  exact tendsto_order.2 ⟨fun b hb => h1 K hK hax hw b hb, fun b hb => h2 K hK hax hw b hb⟩

end OMA.R_arxiv_2404_05308_R1
