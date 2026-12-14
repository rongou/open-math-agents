import Mathlib

namespace OMA.S_mo_401016

/-- The center of projection `p = [1 : 0 : ... : 0]` in `ℙ^{n+1}(ℂ)`. -/
noncomputable def projCenter (n : ℕ) : Projectivization ℂ (Fin (n + 2) → ℂ) :=
  Projectivization.mk ℂ (Pi.single (0 : Fin (n + 2)) (1 : ℂ)) (by
    intro h
    have := congr_fun h 0
    simp at this)

/-- The blow-up `Bl_p(ℙ^{n+1}(ℂ)) ⊆ ℙ^{n+1}(ℂ) × ℙ^n(ℂ)` resolving the indeterminacy
of the rational projection `[x₀ : x₁ : ... : x_{n+1}] ↦ [x₁ : ... : x_{n+1}]`. -/
def blowUp (n : ℕ) : Type :=
  {q : Projectivization ℂ (Fin (n + 2) → ℂ) × Projectivization ℂ (Fin (n + 1) → ℂ) //
    ∀ i j : Fin (n + 1), q.1.rep i.succ * q.2.rep j = q.1.rep j.succ * q.2.rep i}

/-- For every `n ≥ 1`, the blow-up `W = Bl_p(ℙ^{n+1}(ℂ))` resolves the indeterminacy of
the rational projection `ℙ^{n+1}(ℂ) ⇢ ℙ^n(ℂ)` (so `g : W → ℙ^{n+1}(ℂ)` is bijective away
from `p`), and the resolved morphism `h : W → ℙ^n(ℂ)` maps the exceptional divisor
`E = g⁻¹(p)` surjectively onto `ℙ^n(ℂ)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ x : Projectivization ℂ (Fin (n + 2) → ℂ),
        x ≠ projCenter n → ∃! w : blowUp n, w.1.1 = x) ∧
      (∀ y : Projectivization ℂ (Fin (n + 1) → ℂ),
        ∃ w : blowUp n, w.1.1 = projCenter n ∧ w.1.2 = y) := by
  sorry

end OMA.S_mo_401016
