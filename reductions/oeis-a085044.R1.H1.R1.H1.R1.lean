import OMAReductions.R_oeis_a085044_R1_H1_R1

/-!
Reduction oeis-a085044.R1.H1.R1.H1.R1 of step H1 of oeis-a085044.R1.H1.R1
(A085044, n ≡ 2 (mod 4) divisible by 3, 7, 19).

First settles 7 ∥ n (k = 7 n from (14, 98)) and 49 ∥ n (k = n / 7 from (98, 14)),
using zero extra primes and leaving only 343 ∣ n (48/49 = 97.96% eliminated).
Next applies ten disjoint good Cunningham pairs (p, q) with p + 1 = 2 q via
OMA.R_oeis_a085044_R1_H1_R1.pair:
(61, 31), (73, 37), (157, 79), (193, 97), (277, 139),
(397, 199), (421, 211), (457, 229), (541, 271), (613, 307).
Together these eliminate >99.9999% of H1, leaving four narrow subcases H1..H4.
-/

namespace OMA.R_oeis_a085044_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → 3 ∣ n → 343 ∣ n → 19 ∣ n →
    31 ∣ n → 37 ∣ n →
    (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 3 ∣ n → 343 ∣ n → 19 ∣ n →
    31 ∣ n → 73 ^ 2 ∣ n →
    (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 4 = 2 → 3 ∣ n → 343 ∣ n → 19 ∣ n →
    61 ^ 2 ∣ n → 37 ∣ n →
    (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 4 = 2 → 3 ∣ n → 343 ∣ n → 19 ∣ n →
    61 ^ 2 ∣ n → 73 ^ 2 ∣ n →
    (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

section Helpers

private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num
private lemma p139 : Nat.Prime 139 := by norm_num
private lemma p157 : Nat.Prime 157 := by norm_num
private lemma p193 : Nat.Prime 193 := by norm_num
private lemma p199 : Nat.Prime 199 := by norm_num
private lemma p211 : Nat.Prime 211 := by norm_num
private lemma p229 : Nat.Prime 229 := by norm_num
private lemma p271 : Nat.Prime 271 := by norm_num
private lemma p277 : Nat.Prime 277 := by norm_num
private lemma p307 : Nat.Prime 307 := by norm_num
private lemma p397 : Nat.Prime 397 := by norm_num
private lemma p421 : Nat.Prime 421 := by norm_num
private lemma p457 : Nat.Prime 457 := by norm_num
private lemma p541 : Nat.Prime 541 := by norm_num
private lemma p613 : Nat.Prime 613 := by norm_num

private lemma seven_exact {n : ℕ} (hn : n % 4 = 2) (h7 : 7 ∣ n) :
    343 ∣ n ∨ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have hm2 : n = 2 * (n / 2) := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, hm2⟩
  have h2m : ¬ 2 ∣ m := by omega
  have c2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2m
  have h7m : 7 ∣ m := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left h7
  obtain ⟨r, rfl⟩ := h7m
  have hr2 : ¬ 2 ∣ r := fun h => h2m (Dvd.dvd.mul_left h 7)
  have c2r : Nat.Coprime 2 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hr2
  by_cases hr7 : 7 ∣ r
  · obtain ⟨s, rfl⟩ := hr7
    have hs2 : ¬ 2 ∣ s := fun h => hr2 (Dvd.dvd.mul_left h 7)
    have c2s : Nat.Coprime 2 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hs2
    by_cases hs7 : 7 ∣ s
    · left
      obtain ⟨t, rfl⟩ := hs7
      exact ⟨2 * t, by ring⟩
    · right
      have c7s : Nat.Coprime 7 s := (Nat.Prime.coprime_iff_not_dvd p7).2 hs7
      have c98 : Nat.Coprime 98 s := by
        simpa [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num] using c2s.mul_left (c7s.pow_left 2)
      have c14 : Nat.Coprime 14 s := c2s.mul_left c7s
      have c112 : Nat.Coprime (98 + 14) s := by
        simpa [show (98 + 14 : ℕ) = 2 ^ 4 * 7 by norm_num] using (c2s.pow_left 4).mul_left c7s
      have hs0 : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · exfalso; simp at hn
        · exact hpos
      refine ⟨14 * s, by omega, ?_⟩
      have heq : 2 * (7 * (7 * s)) = 98 * s := by ring
      rw [heq]
      exact OMA.R_oeis_a085044_R1.lift 98 14 s c98 c14 c112 (by decide)
  · right
    have c7r : Nat.Coprime 7 r := (Nat.Prime.coprime_iff_not_dvd p7).2 hr7
    have c14 : Nat.Coprime 14 r := c2r.mul_left c7r
    have c98 : Nat.Coprime 98 r := by
      simpa [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num] using c2r.mul_left (c7r.pow_left 2)
    have c112 : Nat.Coprime (14 + 98) r := by
      simpa [show (14 + 98 : ℕ) = 2 ^ 4 * 7 by norm_num] using (c2r.pow_left 4).mul_left c7r
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exfalso; simp at hn
      · exact hpos
    refine ⟨98 * r, by omega, ?_⟩
    have heq : 2 * (7 * r) = 14 * r := by ring
    rw [heq]
    exact OMA.R_oeis_a085044_R1.lift 14 98 r c14 c98 c112 (by decide)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn h3n h7n h19n
  rcases seven_exact hn h7n with h343 | hdone
  swap; exact hdone
  by_cases g1 : 31 ∣ n ∨ 61 ^ 2 ∣ n
  swap; · rw [not_or] at g1; exact OMA.R_oeis_a085044_R1_H1_R1.pair 61 31 n p61 p31 (by norm_num) (by norm_num) hn g1.1 g1.2
  by_cases g2 : 37 ∣ n ∨ 73 ^ 2 ∣ n
  swap; · rw [not_or] at g2; exact OMA.R_oeis_a085044_R1_H1_R1.pair 73 37 n p73 p37 (by norm_num) (by norm_num) hn g2.1 g2.2
  by_cases g3 : 79 ∣ n ∨ 157 ^ 2 ∣ n
  swap; · rw [not_or] at g3; exact OMA.R_oeis_a085044_R1_H1_R1.pair 157 79 n p157 p79 (by norm_num) (by norm_num) hn g3.1 g3.2
  by_cases g4 : 97 ∣ n ∨ 193 ^ 2 ∣ n
  swap; · rw [not_or] at g4; exact OMA.R_oeis_a085044_R1_H1_R1.pair 193 97 n p193 p97 (by norm_num) (by norm_num) hn g4.1 g4.2
  by_cases g5 : 139 ∣ n ∨ 277 ^ 2 ∣ n
  swap; · rw [not_or] at g5; exact OMA.R_oeis_a085044_R1_H1_R1.pair 277 139 n p277 p139 (by norm_num) (by norm_num) hn g5.1 g5.2
  by_cases g6 : 199 ∣ n ∨ 397 ^ 2 ∣ n
  swap; · rw [not_or] at g6; exact OMA.R_oeis_a085044_R1_H1_R1.pair 397 199 n p397 p199 (by norm_num) (by norm_num) hn g6.1 g6.2
  by_cases g7 : 211 ∣ n ∨ 421 ^ 2 ∣ n
  swap; · rw [not_or] at g7; exact OMA.R_oeis_a085044_R1_H1_R1.pair 421 211 n p421 p211 (by norm_num) (by norm_num) hn g7.1 g7.2
  by_cases g8 : 229 ∣ n ∨ 457 ^ 2 ∣ n
  swap; · rw [not_or] at g8; exact OMA.R_oeis_a085044_R1_H1_R1.pair 457 229 n p457 p229 (by norm_num) (by norm_num) hn g8.1 g8.2
  by_cases g9 : 271 ∣ n ∨ 541 ^ 2 ∣ n
  swap; · rw [not_or] at g9; exact OMA.R_oeis_a085044_R1_H1_R1.pair 541 271 n p541 p271 (by norm_num) (by norm_num) hn g9.1 g9.2
  by_cases g10 : 307 ∣ n ∨ 613 ^ 2 ∣ n
  swap; · rw [not_or] at g10; exact OMA.R_oeis_a085044_R1_H1_R1.pair 613 307 n p613 p307 (by norm_num) (by norm_num) hn g10.1 g10.2
  rcases g1 with d31 | d61
  · rcases g2 with d37 | d73
    · exact h1 n hn h3n h343 h19n d31 d37 g3 g4 g5 g6 g7 g8 g9 g10
    · exact h2 n hn h3n h343 h19n d31 d73 g3 g4 g5 g6 g7 g8 g9 g10
  · rcases g2 with d37 | d73
    · exact h3 n hn h3n h343 h19n d61 d37 g3 g4 g5 g6 g7 g8 g9 g10
    · exact h4 n hn h3n h343 h19n d61 d73 g3 g4 g5 g6 g7 g8 g9 g10

end OMA.R_oeis_a085044_R1_H1_R1_H1_R1
