import Mathlib

/-! # Extending orbit equivalences
Source: https://mathoverflow.net/questions/47417

The stated hypotheses do not suffice, even for the Lie group (ℝ,+) acting
on ℝ² and the smooth family of embedded horizontal lines
Y_s = {(x,s) | x ∈ ℝ}. We use x as the global smooth coordinate on Y_s.
The conclusion below gives smooth actions, preserving every such line,
a smooth orbit equivalence on Y_0, and failure of even a set-theoretic
orbit equivalence on some line in every neighborhood of 0.
-/
namespace OMA.S_mo_47417

theorem main :
    ∃ A B : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
      ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) => A p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) => B p.1 p.2) ∧
      (∀ z, A 0 z = z) ∧ (∀ t u z, A (t + u) z = A t (A u z)) ∧
      (∀ z, B 0 z = z) ∧ (∀ t u z, B (t + u) z = B t (B u z)) ∧
      (∀ t x s, (A t (x,s)).2 = s ∧ (B t (x,s)).2 = s) ∧
      (∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ Φ ∧
        ∀ t x, A t (x,0) = B (Φ (t,x)) (x,0)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ s : ℝ, |s| < δ ∧ s ≠ 0 ∧
        ¬ ∃ Ψ : ℝ × ℝ → ℝ, ∀ t x, A t (x,s) = B (Ψ (t,x)) (x,s)) := by
  sorry
end OMA.S_mo_47417
