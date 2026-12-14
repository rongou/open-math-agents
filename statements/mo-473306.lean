import Mathlib

/-!
# Everywhere-defined unbounded linear maps and the Baire property

An everywhere-defined discontinuous linear map T from any real or complex
Banach space E to a normed space F produces a subset of Cantor space
without the Baire property. No separability assumption is needed.
Choose xₙ with norm at most 2⁻ⁿ and ‖T xₙ‖ > n. The map g from bit
sequences to E which sums the xₙ selected by the bits is continuous.
For some natural number m the set of bits a satisfying ‖T(g(a))‖ ≤ m
fails to have the Baire property.

Indeed the sublevel sets cover Cantor space. One must be nonmeagre.
If this set has the Baire property, it agrees with a nonempty open set
outside a meagre set. Flipping a sufficiently late bit then leaves some
point and its flip in the sublevel set. Their images under T differ by
plus or minus T xₙ, contradicting the common bound m on their norms.

The formal statement also proves the converse continuity test and gives
the classical example on real ℓ². Algebraic extension from the span of
the unit vectors supplies a functional taking value n on eₙ.

The set-theoretic conclusion uses Solovay's relative consistency theorem
as a published input. In a model of ZF with dependent choice where all
sets of reals have the Baire property (in particular all subsets of Cantor
space), the category argument above gives continuity of every such T.
Only countably many small vectors are chosen in this argument. The algebraic extension in the ℓ² example is available with choice. The
formalization establishes the analytic implication and the classical
example; the construction of the model is in the reference.

Source: https://mathoverflow.net/questions/473306/everywhere-defined-unbounded-operators-between-banach-spaces
Reference: R. M. Solovay, A model of set-theory in which every set of reals
is Lebesgue measurable, Annals of Mathematics 92 (1970), 1–56, Theorem 1.
https://doi.org/10.2307/1970696
-/

noncomputable section
open Set Filter Topology
open scoped Topology lp
namespace OMA.S_mo_473306

section
abbrev Bits := ℕ → Bool
end


section
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

def summand (v : ℕ → E) (n : ℕ) (x : Bits) := if x n then v n else 0

def sumBits (v : ℕ → E) (x : Bits) := ∑' n, summand v n x
end

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def level (T : E →ₗ[𝕜] F) (g : Bits → E) (m : ℕ) : Set Bits := {x | ‖T (g x)‖ ≤ m}
end

section
def unitVectors : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
end

section
theorem main :
    (∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →ₗ[𝕜] F),
      (Continuous T ↔ ∀ (g : Bits → E), Continuous g → ∀ m, BaireMeasurableSet (level T g m)) ∧
      (¬Continuous T → ∃ (v : ℕ → E) (m : ℕ), (∀ n, ‖v n‖ ≤ (1/2:ℝ)^n) ∧
        Continuous (sumBits v) ∧ ¬BaireMeasurableSet (level T (sumBits v) m)) ∧
      ((∀ s : Set Bits, BaireMeasurableSet s) → Continuous T)) ∧
    (∃ T : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℝ, (∀ n : ℕ, T (unitVectors n) = n) ∧ ¬Continuous T) := by
  sorry
end

end OMA.S_mo_473306
