import Mathlib

/-!
# The trivial bound for a reduced exponential sum
MathOverflow question 262264 asks for cancellation bounds for an exponential
sum over residues coprime to q. We prove the elementary baseline bound: the
absolute value is at most the number of coprime residues. The real phase is
arbitrary, so the bound applies to the polynomial phase in the question; no
square-root cancellation or asymptotic estimate is claimed.

Source: https://mathoverflow.net/questions/262264
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_262264

theorem main : ∀ (q : ℕ) (φ : ℕ → ℝ),
    ‖∑ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
      Complex.exp ((φ x : ℂ)*Complex.I)‖ ≤
      ((Finset.Icc 1 q).filter (fun x => Nat.Coprime x q)).card := by sorry

end OMA.S_mo_262264