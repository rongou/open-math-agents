import OMAReductions.R_oeis_a376118_R1_H3_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a376118.R1.H2.R1.lean

/-!
Partition the target by the number of symbols in the digit-equality pattern.
All 249 eligible terms have one or two symbols. The three exclusion hypotheses
allow the remaining equality patterns to be checked independently.
-/

namespace OMA.R_oeis_a376118_R1_H3_R1_H1_R1

open OMA.S_oeis_a376118

/-- Exact count among words with at most two symbols. -/
def H1 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ p < 100^10 ∧
  (Nat.digits 10 p).toFinset.card ≤ 2} = 249

/-- No pattern with three or four symbols gives a singleton. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 → False

/-- No pattern with five symbols gives a singleton. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 5 → False

/-- No pattern with at least six symbols gives a singleton. -/
def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  6 ≤ (Nat.digits 10 p).toFinset.card → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H3_R1.H1 := by
  intro count middle five many
  change Set.ncard {p : ℕ | IsTerm p ∧ p < 100^10} = 249
  have sets : {p : ℕ | IsTerm p ∧ p < 100^10} = {p : ℕ | IsTerm p ∧ p < 100^10 ∧
      (Nat.digits 10 p).toFinset.card ≤ 2} := by
    ext p
    change (IsTerm p ∧ p < 100^10) ↔ IsTerm p ∧ p < 100^10 ∧ _
    refine ⟨?_, fun ⟨ht, hb, _⟩ => ⟨ht, hb⟩⟩
    rintro ⟨ht, hb⟩
    refine ⟨ht, hb, ?_⟩
    by_contra! h
    by_cases h4 : (Nat.digits 10 p).toFinset.card ≤ 4
    · exact middle p ht hb (by omega) h4
    by_cases h5 : (Nat.digits 10 p).toFinset.card = 5
    · exact five p ht hb h5
    exact many p ht hb (by omega)
  rw [sets]
  exact count

end OMA.R_oeis_a376118_R1_H3_R1_H1_R1
