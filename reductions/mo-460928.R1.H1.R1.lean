import OMAReductions.R_mo_460928_R1
import Mathlib

-- Source: reductions/mo-460928.R1.lean
namespace OMA.R_mo_460928_R1_H1_R1

/- Express sixteen times the sum of fifth powers using only the
   pair sum and the square of its gap. -/
private def form (s e : ℕ) : ℕ := s ^ 5 + 10 * s ^ 3 * e ^ 2 + 5 * s * e ^ 4

private theorem identity (a e : ℕ) :
    form (a + (a + e)) e = 16 * (a ^ 5 + (a + e) ^ 5) := by
  unfold form
  ring

def H1 : Prop :=
  ∀ s t e : ℕ, Even s → Even t → Even e → 32 ≤ e → e < s →
    s + 30 ≤ t → 30 ∣ (t - s) → t < s + e →
    form s e ≠ t ^ 5

def H2 : Prop :=
  ∀ s t e f : ℕ, Even s → Even t → Even e → Even f →
    32 ≤ e → e < s → 0 < f → s + 30 ≤ t → 30 ∣ (t - s) →
    t + f < s + e → form s e ≠ form t f

theorem main : H1 → H2 → OMA.R_mo_460928_R1.H1 := by
  intro diag off a b c d ha hac hcd hdb hb gap divides _ even eqn
  obtain ⟨e, rfl⟩ : ∃ e, b = a + e := ⟨b - a, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, d = c + f := ⟨d - c, by omega⟩
  have scaled : form (a + (a + e)) e = form (c + (c + f)) f := by
    rw [identity, identity, eqn]
  have parity := Nat.even_iff.mp even
  have et : Even (c + (c + f)) := Nat.even_iff.mpr (by omega)
  have ee : Even e := Nat.even_iff.mpr (by omega)
  have ef : Even f := Nat.even_iff.mpr (by omega)
  by_cases hz : f = 0
  · subst f
    apply diag _ _ _ even et ee (by omega) (by omega) gap divides (by omega)
    simpa [form] using scaled
  · exact off _ _ _ _ even et ee ef (by omega) (by omega) (by omega)
      gap divides (by omega) scaled

end OMA.R_mo_460928_R1_H1_R1
