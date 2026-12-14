import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1
import Mathlib

/-!
# The derangement recurrence modulo p

A zero interior sum forces the penultimate recurrence value to be
(p-2)!. The final step then gives (p-1)! + 1, zero by Wilson.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1

/-- Normalizing the recurrence by a factorial below the characteristic. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ D : ℕ → ZMod p, D 0 = 1 →
    (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) →
    ∀ n : ℕ, n < p →
      D n = (n.factorial : ZMod p) *
        (1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)

/-- Find a nonzero terminal value by iterating without division. -/
def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → p % 4 = 1 →
    ∃ D : ℕ → ZMod p, D 0 = 1 ∧
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧
      D (p - 1) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1.H1 := by
  intro normalize terminal p hlarge hp hm hz
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, base, step, nonzero⟩ := terminal p hlarge hp hm
  have prev := normalize p hp D base step (p - 2) (by omega)
  rw [hz, add_zero, mul_one] at prev
  have last := step (p - 2)
  have index : p - 2 + 1 = p - 1 := by omega
  have sign : (-1 : ZMod p) ^ (p - 1) = 1 := by
    have even : Even (p - 1) := Nat.even_iff.mpr (by omega)
    exact even.neg_one_pow
  have fact : ((p - 2 + 1 : ℕ) : ZMod p) * ((p - 2).factorial : ZMod p) = -1 := by
    rw [← Nat.cast_mul, ← Nat.factorial_succ, index, ZMod.wilsons_lemma p]
  rw [prev, fact, index, sign, neg_add_cancel] at last
  exact nonzero last

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1
