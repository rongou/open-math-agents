import Mathlib

/-!
Source: https://mathoverflow.net/questions/309177
Formalization: AI-generated with Codex, submitted by @Genbox.

For the centered-square random variable Z²−1 appearing in the constant-kernel second Wiener chaos example, the threshold event is empty below -1 and otherwise is the interval [-√(x+1), √(x+1)]. This gives the deterministic event identity used to compute its CDF; the stochastic integral identity and Gaussian distribution are not formalized.
-/
namespace OMA.S_mo_309177

theorem main : ∀ x : ℝ,
    {z : ℝ | z ^ 2 - 1 ≤ x} =
      if x < -1 then ∅ else Set.Icc (-Real.sqrt (x + 1)) (Real.sqrt (x + 1)) := by sorry

end OMA.S_mo_309177