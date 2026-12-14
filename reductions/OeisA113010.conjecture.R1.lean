import FormalConjectures.OEIS.«113010»

/-! A decimal power with matching digit statistics gives a new fixed point. -/

namespace OMA.R_OeisA113010_conjecture_R1

/-- A power with at least three decimal digits whose base and exponent match
its digit count and digit sum, respectively. -/
def H1 : Prop :=
  ∃ k s : ℕ, 3 ≤ k ∧ (Nat.digits 10 (k ^ s)).length = k ∧
    (Nat.digits 10 (k ^ s)).sum = s

/-- The two known fixed points each have fewer than three decimal digits. -/
def H2 : Prop :=
  (Nat.digits 10 1).length < 3 ∧ (Nat.digits 10 32).length < 3

theorem main : H1 → H2 → type_of% @OeisA113010.conjecture := by
  rintro ⟨k, s, hk, hlength, hsum⟩ ⟨hone, hthirtyTwo⟩
  have hlarge : 3 ≤ (Nat.digits 10 (k ^ s)).length := hlength.symm ▸ hk
  refine ⟨k ^ s, ?_, ?_, ?_⟩
  · unfold OeisA113010.a
    rw [hlength, hsum]
  · intro heq
    rw [heq] at hlarge
    exact (Nat.not_lt_of_ge hlarge) hone
  · intro heq
    rw [heq] at hlarge
    exact (Nat.not_lt_of_ge hlarge) hthirtyTwo

end OMA.R_OeisA113010_conjecture_R1
