import Mathlib

/-!
# Federer's product question for the mass norm

Source: MathOverflow question 364707, https://mathoverflow.net/questions/364707

Let `V` be a finite-dimensional real inner product space. The Euclidean norm of a simple
`p`-vector `v₁ ∧ ⋯ ∧ vₚ` is `√det (⟪vᵢ, vⱼ⟫)`, and the mass `‖ξ‖` of a `p`-vector `ξ` (the
dual norm of the comass) is the infimum of `∑ |ξᵢ|` over all decompositions `ξ = ∑ ξᵢ` into simple
`p`-vectors (Federer, Geometric Measure Theory, 1.8.1). In 1.8.4 Federer considers mutually
orthogonal subspaces `S` and `T` of `V`, a `p`-vector `ξ` of `S` and a `q`-vector `η` of `T`
(viewed in `Λ V` through the inclusions), proves `‖ξ ∧ η‖ = ‖ξ‖ ‖η‖` when `ξ` or `η` is simple,
and writes that he does not know whether this equation holds when neither is simple. The question
asks whether these matters are understood by now. Morgan (1985) proved some low-dimensional
cases. Züst (arXiv 2503.12402, to appear in Crelle) showed that the analogous equation fails for
the comass, using a calibration in `Λ⁸ ℝ¹⁶`, and notes that strictly speaking Federer's question
concerns the mass; failure of multiplicativity for the comass does not decide it for the mass.
`main` states the yes answer to Federer's 1.8.4 question for the mass. (The post also asks about
the extreme points of the comass unit ball, which is not a yes-or-no question and is not part of
`main`.)

Formalization. `Λ V` is Mathlib's `ExteriorAlgebra ℝ V`, whose product is the wedge product, and
`ιMulti ℝ p v` is `v 0 ∧ ⋯ ∧ v (p - 1)`. A simple `p`-vector is `c • ιMulti ℝ p v` for a scalar `c`
and `v : Fin p → V` (the scalar matters only for `p = 0`, where `Λ₀ V = ℝ`), with Euclidean norm
`|c| √det (⟪vᵢ, vⱼ⟫)`. `mass p ξ` is the infimum of the total norm over all finite decompositions
of `ξ` into simple `p`-vectors; every element of `Λₚ V` has such decompositions, and the mass is
computed in `Λ V`, as in Federer. A `p`-vector of `S` is a finite sum of simple `p`-vectors whose
factors lie in `S`, which is the image of `Λₚ S` under the map induced by the inclusion.
Orthogonality is Mathlib's `S ⟂ T`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_364707

noncomputable def simpleNorm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}
    (v : Fin p → V) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (v i) (v j)))

noncomputable def mass {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ℕ)
    (ξ : ExteriorAlgebra ℝ V) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V),
    ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧ r = ∑ k, |c k| * simpleNorm (v k)}

def IsPVectorOf {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Submodule ℝ V)
    (p : ℕ) (ξ : ExteriorAlgebra ℝ V) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V), (∀ k i, v k i ∈ S) ∧
    ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k)

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (S T : Submodule ℝ V), S ⟂ T → ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
        IsPVectorOf S p ξ → IsPVectorOf T q η →
          mass (p + q) (ξ * η) = mass p ξ * mass q η := by
  sorry

end OMA.S_mo_364707
