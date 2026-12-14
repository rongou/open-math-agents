import Mathlib

/-!
# Banach space admitting a unique subsymmetric basis but not a symmetric one

Source: https://mathoverflow.net/questions/251924
Credit: @Eloitor

The final paragraph asks for both properties in the same space. Garling sequence
spaces give an affirmative answer over the real or complex field. See Albiac,
Ansorena and Wallis, On Garling sequence spaces, https://arxiv.org/abs/1703.07772,
§1 for the conventions and §§4–5 for uniqueness and absence of symmetric bases.
-/

namespace OMA.S_mo_251924

variable (𝕜 : Type) [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The norms of corresponding finite linear combinations are comparable
with a single constant independent of the coefficients and support. -/
def EquivalentSequences (x y : ℕ → X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
    ‖∑ i ∈ s, a i • x i‖ ≤ C * ‖∑ i ∈ s, a i • y i‖ ∧
    ‖∑ i ∈ s, a i • y i‖ ≤ C * ‖∑ i ∈ s, a i • x i‖

/-- An unconditional basis equivalent to each of its subsequences. -/
def Subsymmetric (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → EquivalentSequences 𝕜 b (fun i => b (φ i))

/-- A Schauder basis equivalent to each of its permutations. -/
def SymmetricBasis (b : SchauderBasis 𝕜 X) : Prop :=
  ∀ σ : Equiv.Perm ℕ, EquivalentSequences 𝕜 b (fun i => b (σ i))

/-- There is a Banach space with a unique subsymmetric basis up to
equivalence and with no symmetric basis. -/
theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E) (_ : CompleteSpace E),
      ∃ b : UnconditionalSchauderBasis ℕ 𝕜 E,
        Subsymmetric 𝕜 b ∧
        (∀ c : UnconditionalSchauderBasis ℕ 𝕜 E,
          Subsymmetric 𝕜 c → EquivalentSequences 𝕜 b c) ∧
        ¬ ∃ d : SchauderBasis 𝕜 E, SymmetricBasis 𝕜 d := by
  sorry

end OMA.S_mo_251924

