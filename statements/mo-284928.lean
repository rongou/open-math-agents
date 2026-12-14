import Mathlib

/-!
# An integral by rough path
https://mathoverflow.net/questions/284928

We use the scalar Friz–Hairer controlled rough integral. Its input requires
a Gubinelli derivative with a twice-Hölder-order remainder. We also test
the output directly: can any primitive have the compensated local expansion
with a superlinear error? Even allowing any exponent above one fails.
The second level below is the canonical geometric lift. An arbitrary
Hölder perturbation vanishing on the initial interval is allowed, so the
obstruction persists with an arbitrary rough continuation. This concerns
rough integration, not existence by other methods such as bounded variation.
-/

namespace OMA.S_mo_284928
open Set

def Holder (a : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ∀ t ∈ S, |g t - g s| ≤ C * |t-s| ^ a

def Rough (a : ℝ) (b : ℝ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 3) ∧ Holder a (Icc 0 3) b ∧
  (∀ s u t, A s t = A s u + A u t + (b u - b s) * (b t - b u)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 3, ∀ t ∈ Icc (0:ℝ) 3,
    |A s t| ≤ C * |t-s| ^ (2*a)

def Controlled (a : ℝ) (b Y : ℝ → ℝ) : Prop :=
  ∃ D : ℝ → ℝ, Holder a (Icc 0 3) D ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ Icc (0:ℝ) 3, ∀ t ∈ Icc (0:ℝ) 3, s < t →
      |Y t - Y s - D s * (b t - b s)| ≤ C * (t-s) ^ (2*a)

def Expansion (b Y : ℝ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∃ D I : ℝ → ℝ, ContinuousOn D (Icc 0 3) ∧ ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ s ∈ Icc (0:ℝ) 3, ∀ t ∈ Icc (0:ℝ) 3, s < t →
      |I t - I s - Y s * (b t - b s) - D s * A s t| ≤ C * (t-s) ^ p

/-- Neither a controlled integrand nor a compensated rough primitive is guaranteed. -/
theorem main : ∀ a : ℝ, 1/3 < a → a < 1/2 →
    ∃ b f : ℝ → ℝ, ∀ g : ℝ → ℝ, Continuous g → Holder a (Icc 0 3) g →
      (∀ t ∈ Icc (0:ℝ) 2, g t = 0) →
      let x := fun t => b t + g t
      let A := fun s t => (x t - x s)^2 / 2
      let B := fun t => ∫ s in (0:ℝ)..t, x s
      let Y := fun t => f (B t)
      Rough a x A ∧ (∀ β : ℝ, 0 < β → β < 1/2 → Holder β univ f) ∧
      ¬ Controlled a x Y ∧ ¬ Expansion x Y A := by
  sorry

end OMA.S_mo_284928
