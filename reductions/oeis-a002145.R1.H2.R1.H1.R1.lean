import OMAReductions.R_oeis_a002145_R1_H2_R1
import Mathlib

/-! Cover the remaining primes by four finite lists of shifts, indexed by residue modulo five. -/
-- Source: reductions/oeis-a002145.R1.H2.R1.lean
namespace OMA.R_oeis_a002145_R1_H2_R1_H1_R1

open OMA.S_oeis_a002145 (SumOfThreePrimesOneModFour)

private def valid (t : ℕ × ℕ) : Bool :=
  decide (t.1.Prime ∧ t.2.Prime ∧ t.1 % 4 = 1 ∧ t.2 % 4 = 1 ∧ t.1 + t.2 ≤ 500)

private theorem finish {p : ℕ} (lo : 100000 < p) (res : p % 24 = 7)
    {table : List (ℕ × ℕ)}
    (hit : ∃ t ∈ table, (p - (t.1 + t.2)).Prime)
    (ok : table.all valid = true) : SumOfThreePrimesOneModFour p := by
  obtain ⟨t, ht, prime⟩ := hit
  have check := List.all_eq_true.mp ok t ht
  unfold valid at check
  obtain ⟨ha, hb, ra, rb, small⟩ := of_decide_eq_true check
  exact ⟨t.1, t.2, p - (t.1 + t.2), ha, hb, prime, ra, rb, by omega, by omega⟩

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 ≤ 1 →
    ∃ t ∈ ([(5, 97), (13, 97), (5, 109), (13, 109), (37, 97), (29, 109), (13, 137), (61, 97), (5, 157), (13, 157), (17, 157), (73, 109), (13, 181), (5, 193), (13, 197), (37, 181), (29, 193), (37, 193), (5, 229), (13, 229), (13, 241), (17, 241), (13, 257), (37, 241), (5, 277), (13, 277), (13, 281), (61, 241), (37, 277), (5, 313), (13, 317), (61, 277), (13, 337), (5, 349), (5, 373)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 2 →
    ∃ t ∈ ([(13, 97), (5, 109), (13, 113), (37, 97), (29, 109), (37, 109), (13, 137), (61, 97), (13, 157), (17, 157), (5, 181), (13, 181), (5, 193), (13, 193), (13, 197), (37, 181), (37, 193), (5, 229), (5, 241), (13, 241), (17, 241), (37, 229), (13, 257), (37, 241), (13, 277), (13, 281), (13, 293), (5, 313), (13, 317), (61, 277), (13, 337)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 3 →
    ∃ t ∈ ([(5, 97), (13, 97), (5, 109), (13, 109), (13, 113), (37, 97), (37, 109), (13, 137), (5, 157), (13, 157), (17, 157), (73, 109), (5, 181), (13, 181), (13, 193), (13, 197), (29, 193), (37, 193), (5, 229), (13, 229), (5, 241), (13, 241), (37, 229), (13, 257), (5, 277), (13, 277), (13, 281), (61, 241), (13, 293), (37, 277), (13, 349)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 4 →
    ∃ t ∈ ([(5, 97), (13, 97), (13, 109), (13, 113), (29, 109), (37, 109), (13, 137), (61, 97), (5, 157), (13, 157), (73, 109), (5, 181), (5, 193), (13, 193), (13, 197), (37, 181), (29, 193), (37, 193), (13, 229), (5, 241), (17, 241), (37, 229), (13, 257), (37, 241), (5, 277), (13, 277), (61, 241), (13, 293), (5, 313), (13, 313), (61, 277), (13, 337), (13, 349), (13, 373)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002145_R1_H2_R1.H1 := by
  intro c1 c2 c3 c4 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98
  have classes : p % 5 ≤ 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases classes with h | h | h | h
  · exact finish lo res (c1 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c2 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c3 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c4 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)

end OMA.R_oeis_a002145_R1_H2_R1_H1_R1
