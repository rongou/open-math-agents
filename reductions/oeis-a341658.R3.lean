import OMAStatements.S_oeis_a341658

/-!
OEIS A341658 records the possible factorizations of p - 1 and p + 1 and
lists the exceptional primes 53, 107 and 193. H1 expresses this classification
using four systems of affine forms. H2 asks whether arbitrarily large parameters
produce a prime triplet in one of these systems.
Source: https://oeis.org/A341658
-/
namespace OMA.R_oeis_a341658_R3

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 193 < p → ((p^2 - 1).divisors.card = 32 ↔
    ∃ t : ℕ, (t.Prime ∧ (6*t-1).Prime ∧ p = 12*t-1) ∨
      ((3*t+1).Prime ∧ (2*t+1).Prime ∧ p = 12*t+5) ∨
      ((2*t+1).Prime ∧ (3*t+2).Prime ∧ p = 12*t+7) ∨
      (t.Prime ∧ (6*t+1).Prime ∧ p = 12*t+1))

def H2 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    ((t.Prime ∧ (6*t-1).Prime ∧ (12*t-1).Prime) ∨
      ((3*t+1).Prime ∧ (2*t+1).Prime ∧ (12*t+5).Prime) ∨
      ((2*t+1).Prime ∧ (3*t+2).Prime ∧ (12*t+7).Prime) ∨
      (t.Prime ∧ (6*t+1).Prime ∧ (12*t+1).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341658.main := by
  intro classify unbounded
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨t, ht, h⟩ := unbounded (B + 193)
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact ⟨_, ⟨c, (classify _ c (by omega)).2 ⟨t, Or.inl ⟨a,b,rfl⟩⟩⟩, by omega⟩
  · exact ⟨_, ⟨c, (classify _ c (by omega)).2 ⟨t, Or.inr (Or.inl ⟨a,b,rfl⟩)⟩⟩, by omega⟩
  · exact ⟨_, ⟨c, (classify _ c (by omega)).2 ⟨t, Or.inr (Or.inr (Or.inl ⟨a,b,rfl⟩))⟩⟩, by omega⟩
  · exact ⟨_, ⟨c, (classify _ c (by omega)).2 ⟨t, Or.inr (Or.inr (Or.inr ⟨a,b,rfl⟩))⟩⟩, by omega⟩

end OMA.R_oeis_a341658_R3
