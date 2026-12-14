import Mathlib

/-!
# Modulus of Convexity of a Direct Sum

Source: https://mathoverflow.net/questions/256020
Credit: @bufoproover

James Kilbane asks for the modulus of convexity of the ℓ₂-direct sum of
Banach spaces B₁, B₂, … in terms of their moduli δ₁, δ₂, …. A numerical
bound for the given norm suffices; an isomorphic characterization does not.
The question tentatively suggests the pointwise infimum of the summand
moduli, but expects that this is not an equality in general. The motivating
example has summands L^{pᵢ}, with pᵢ in [α, β] and 1 < α < β < ∞, and
moduli described as decreasing and bounded away from zero in i for each
positive ε. These are not hypotheses on the general family. ([mathoverflow.net](https://mathoverflow.net/questions/256020/modulus-of-convexity-of-a-direct-sum))

The summands are real or complex Banach spaces over a common scalar field,
indexed by ℕ starting at zero. The sum consists of the square-summable
families with their usual ℓ₂ norm. For ε in [0, 2], the modulus is the
infimum of 1 − ‖x + y‖ / 2 over pairs of unit vectors at distance at least ε.
The infimum is taken to be 1 when there are no admissible pairs, including
in the zero space.

The quantitative bound stated here is
1 − √(1 − (ε² / 16) infᵢ δᵢ(ε / 2)) ≤ δ_B(ε) ≤ infᵢ δᵢ(ε).
The lower bound is positive at every positive ε for which the infimum at
ε / 2 is positive. No optimality of the lower bound is asserted. The
pointwise-infimum identity is not universal. For the reference requested
in the question, the thread points to Theodossios Zachariades,
Rocky Mountain J. Math. 41 (2011), 971–997, which treats quantitative
estimates for the more general infinite ψ-direct sums. ([mathoverflow.net](https://mathoverflow.net/questions/256020/modulus-of-convexity-of-a-direct-sum))
-/

namespace OMA.S_mo_256020

noncomputable def convexityModulus (E : Type*) [NormedAddCommGroup E]
    (ε : ℝ) : ℝ :=
  sInf (insert 1 {d : ℝ | ∃ x y : E,
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ d = 1 - ‖x + y‖ / 2})

theorem main :
    letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by
      first | exact one_le_two | norm_num⟩
    (∀ (𝕜 : Type*) [RCLike 𝕜] (B : ℕ → Type*)
      [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]
      [∀ i, CompleteSpace (B i)] (ε : Set.Icc (0 : ℝ) 2),
      let δSum := convexityModulus (lp B (2 : ENNReal)) ε.val
      1 - Real.sqrt (1 - ε.val ^ 2 / 16 *
          iInf (fun i : ℕ => convexityModulus (B i) (ε.val / 2))) ≤ δSum ∧
        δSum ≤ iInf (fun i : ℕ => convexityModulus (B i) ε.val)) ∧
    ¬ (∀ (𝕜 : Type*) [RCLike 𝕜] (B : ℕ → Type*)
      [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]
      [∀ i, CompleteSpace (B i)] (ε : Set.Icc (0 : ℝ) 2),
      convexityModulus (lp B (2 : ENNReal)) ε.val =
        iInf (fun i : ℕ => convexityModulus (B i) ε.val)) := by
  sorry

end OMA.S_mo_256020
