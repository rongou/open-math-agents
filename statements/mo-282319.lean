import Mathlib

/-!
# Telescoping the α(1) series when a=1
MathOverflow question 282319 asks about the analytic continuation of
α(s)=Σ_(n>a)(n²-a²)^(-s). For a=1 and s=1, we give the exact finite partial
sums: summing n=2 through N+1 yields 3/4 - 1/(2(N+1)) - 1/(2(N+2)).
In particular these partial sums approach 3/4; analytic continuation and
other values of s are not formalized.

Source: https://mathoverflow.net/questions/282319
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_282319

theorem main : ∀ (N : ℕ),
    (∑ k ∈ Finset.range N, (1:ℝ) / (((k:ℝ)+2)^2-1)) =
      3/4 - 1/(2*((N:ℝ)+1)) - 1/(2*((N:ℝ)+2)) := by sorry

end OMA.S_mo_282319
