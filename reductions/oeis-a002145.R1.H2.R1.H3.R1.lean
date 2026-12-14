import OMAReductions.R_oeis_a002145_R1_H2_R1
import Mathlib

/-! Cover the remaining primes by four finite lists of shifts, indexed by residue modulo five. -/
-- Source: reductions/oeis-a002145.R1.H2.R1.lean
namespace OMA.R_oeis_a002145_R1_H2_R1_H3_R1

open OMA.S_oeis_a002145 (SumOfThreePrimesOneModFour)

private def valid (t : ℕ × ℕ) : Bool :=
  decide (t.1.Prime ∧ t.2.Prime ∧ t.1 % 4 = 1 ∧ t.2 % 4 = 1 ∧ t.1 + t.2 ≤ 500)

private theorem finish {p : ℕ} (lo : 100000 < p) (res : p % 24 = 23)
    {table : List (ℕ × ℕ)}
    (hit : ∃ t ∈ table, (p - (t.1 + t.2)).Prime)
    (ok : table.all valid = true) : SumOfThreePrimesOneModFour p := by
  obtain ⟨t, ht, prime⟩ := hit
  have check := List.all_eq_true.mp ok t ht
  unfold valid at check
  obtain ⟨ha, hb, ra, rb, small⟩ := of_decide_eq_true check
  exact ⟨t.1, t.2, p - (t.1 + t.2), ha, hb, prime, ra, rb, by omega, by omega⟩

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 23 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    p % 5 ≤ 1 →
    ∃ t ∈ ([(29, 53), (17, 73), (5, 89), (5, 97), (5, 109), (5, 113), (17, 113), (29, 109), (5, 137), (13, 137), (5, 149), (5, 157), (17, 157), (5, 173), (17, 173), (5, 193), (5, 197), (13, 197), (17, 197), (29, 193), (5, 229), (5, 233), (17, 233), (17, 241), (5, 257), (13, 257), (5, 269), (5, 277), (13, 281), (5, 293), (17, 293), (5, 317), (5, 349)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 23 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    p % 5 = 2 →
    ∃ t ∈ ([(17, 73), (5, 89), (5, 101), (5, 109), (5, 113), (13, 113), (17, 113), (29, 109), (13, 137), (5, 149), (17, 149), (17, 157), (5, 173), (5, 181), (17, 173), (5, 193), (13, 197), (17, 197), (29, 197), (5, 229), (5, 233), (5, 241), (17, 233), (17, 241), (13, 257), (5, 269), (5, 281), (13, 281), (5, 293), (13, 293), (5, 313), (13, 317), (29, 317), (5, 421)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 23 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    p % 5 = 3 →
    ∃ t ∈ ([(29, 53), (17, 73), (5, 89), (5, 97), (5, 101), (5, 109), (13, 113), (17, 113), (5, 137), (13, 137), (5, 149), (5, 157), (17, 149), (17, 157), (5, 181), (17, 173), (5, 197), (13, 197), (17, 197), (29, 193), (29, 197), (5, 229), (5, 241), (17, 233), (5, 257), (13, 257), (5, 269), (5, 277), (5, 281), (13, 281), (17, 293), (13, 317), (17, 317), (5, 337), (29, 317)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 23 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    p % 5 = 4 →
    ∃ t ∈ ([(29, 53), (17, 73), (5, 97), (5, 101), (5, 113), (13, 113), (17, 113), (29, 109), (5, 137), (13, 137), (5, 157), (17, 149), (5, 173), (5, 181), (17, 173), (5, 193), (5, 197), (13, 197), (29, 193), (29, 197), (5, 233), (5, 241), (17, 233), (17, 241), (5, 257), (13, 257), (5, 277), (5, 281), (5, 293), (13, 293), (17, 293), (5, 313), (5, 317)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002145_R1_H2_R1.H3 := by
  intro c1 c2 c3 c4 p hp lo hi res h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78
  have classes : p % 5 ≤ 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases classes with h | h | h | h
  · exact finish lo res (c1 p hp lo hi res h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78 h) (by decide +kernel)
  · exact finish lo res (c2 p hp lo hi res h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78 h) (by decide +kernel)
  · exact finish lo res (c3 p hp lo hi res h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78 h) (by decide +kernel)
  · exact finish lo res (c4 p hp lo hi res h10 h18 h22 h30 h34 h42 h46 h54 h58 h66 h70 h78 h) (by decide +kernel)

end OMA.R_oeis_a002145_R1_H2_R1_H3_R1
