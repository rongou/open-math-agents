import OMAReductions.R_oeis_a091508_R1

-- Reduction oeis-a091508.R1.H2.R1 of step oeis-a091508.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a091508_R1_H2_R1

open OMA.S_oeis_a091508

/-- The odd seeds needed directly or as representatives after merging. -/
def H1 : Prop := ∀ n : ℕ, 149 ≤ n → n % 2 = 1 → ∃ j, b n j = 1

/-- The remaining even seeds. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → n % 4 = 0 → ∃ j, b n j = 1

section Proof

private lemma sync (n m j : ℕ) (h : b n j = b m j) (k : ℕ) :
    b n (j+k) = b m (j+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact congrArg (fun v => if Nat.gcd (j+k+2) v = 1 then v+(j+k+2) else v / Nat.gcd (j+k+2) v) ih

private lemma first_merge (n : ℕ) (hn : 300 < n) (hr : n % 4 = 2) :
    b n 1 = b (n/2-2) 1 := by
  have he : Nat.gcd 2 n = 2 := Nat.gcd_eq_left (by omega)
  have ho : Nat.gcd 2 (n/2-2) = 1 := by
    simp [Nat.odd_iff]; omega
  simp [b, he, ho]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1.H2 := by
  intro oddSeed fourSeed n hn _
  by_cases ho : n%2=1
  · exact oddSeed n (by omega) ho
  by_cases hz : n%4=0
  · exact fourSeed n hn hz
  have hr : n%4=2 := by omega
  obtain ⟨j,hj⟩ := oddSeed (n/2-2) (by omega) (by omega)
  cases j with
  | zero => simp [b] at hj; omega
  | succ k =>
    exact ⟨1+k, (sync _ _ 1 (first_merge n hn hr) k).trans (by simpa [Nat.add_comm] using hj)⟩

end Proof

end OMA.R_oeis_a091508_R1_H2_R1
