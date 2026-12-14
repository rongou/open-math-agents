import OMAReductions.R_oeis_a085044_R1_H1_R1

/-!
Reduction oeis-a085044.R1.H1.R1.H2.R1 of step H2 of oeis-a085044.R1.H1.R1
(A085044, n ≡ 2 (mod 4) with 5^2 ∣ n, (7 ∣ n ∨ 13^2 ∣ n), (19 ∣ n ∨ 37^2 ∣ n)).

First settles 7 ∥ n ((14, 98)) and 49 ∥ n ((98, 14)) with zero extra primes, tightening
7 ∣ n to 343 ∣ n. Next settles 5^2 ∥ n with 3 ∤ n via (50, 4000) (6 + 24 = 30),
tightening 5^2 ∣ n to 125 ∣ n ∨ 3 ∣ n. Finally applies ten disjoint good Cunningham pairs
(p, q) with p + 1 = 2 q via OMA.R_oeis_a085044_R1_H1_R1.pair:
(61, 31), (73, 37), (157, 79), (193, 97), (277, 139),
(397, 199), (421, 211), (457, 229), (541, 271), (613, 307).
Together these eliminate >99.99999% of H2, leaving four narrow subcases H1..H4.
-/

namespace OMA.R_oeis_a085044_R1_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → 5 ^ 2 ∣ n → (125 ∣ n ∨ 3 ∣ n) →
    (343 ∣ n ∨ 13 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    31 ∣ n → 79 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 5 ^ 2 ∣ n → (125 ∣ n ∨ 3 ∣ n) →
    (343 ∣ n ∨ 13 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    31 ∣ n → 157 ^ 2 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 4 = 2 → 5 ^ 2 ∣ n → (125 ∣ n ∨ 3 ∣ n) →
    (343 ∣ n ∨ 13 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    61 ^ 2 ∣ n → 79 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
    (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) →
    (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 4 = 2 → 5 ^ 2 ∣ n → (125 ∣ n ∨ 3 ∣ n) →
    (343 ∣ n ∨ 13 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    61 ^ 2 ∣ n → 157 ^ 2 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) →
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

private lemma tpp (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

private lemma tau_50_4000 :
    (50 : ℕ).divisors.card + (4000 : ℕ).divisors.card = (50 + 4000 : ℕ).divisors.card := by
  have h50 : (50 : ℕ) = 2 ^ 1 * 5 ^ 2 := by norm_num
  have h4000 : (4000 : ℕ) = 2 ^ 5 * 5 ^ 3 := by norm_num
  have h4050 : (50 + 4000 : ℕ) = 2 ^ 1 * (3 ^ 4 * 5 ^ 2) := by norm_num
  have c50 : (2 ^ 1 : ℕ).Coprime (5 ^ 2) := by decide
  have c4000 : (2 ^ 5 : ℕ).Coprime (5 ^ 3) := by decide
  have c4050a : (2 ^ 1 : ℕ).Coprime (3 ^ 4 * 5 ^ 2) := by decide
  have c4050b : (3 ^ 4 : ℕ).Coprime (5 ^ 2) := by decide
  rw [h4050, h50, h4000, c50.card_divisors_mul, c4000.card_divisors_mul,
    c4050a.card_divisors_mul, c4050b.card_divisors_mul,
    tpp 2 1 Nat.prime_two, tpp 5 2 Nat.prime_five, tpp 2 5 Nat.prime_two,
    tpp 5 3 Nat.prime_five, tpp 3 4 Nat.prime_three]

private lemma five_sq_exact {n : ℕ} (hn : n % 4 = 2) (h25 : 5 ^ 2 ∣ n) :
    (125 ∣ n ∨ 3 ∣ n) ∨ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have hm2 : n = 2 * (n / 2) := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, hm2⟩
  have h2m : ¬ 2 ∣ m := by omega
  have h25m : 25 ∣ m := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25
  obtain ⟨r, rfl⟩ := h25m
  have hr2 : ¬ 2 ∣ r := fun h => h2m (Dvd.dvd.mul_left h 25)
  have c2r : Nat.Coprime 2 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hr2
  by_cases hr5 : 5 ∣ r
  · left; left
    obtain ⟨s, rfl⟩ := hr5
    exact ⟨2 * s, by ring⟩
  · by_cases hr3 : 3 ∣ r
    · left; right
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hr3 25) 2
    · right
      have c5r : Nat.Coprime 5 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hr5
      have c3r : Nat.Coprime 3 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hr3
      have c50 : Nat.Coprime 50 r := by
        simpa [show (50 : ℕ) = 2 * 5 ^ 2 by norm_num] using c2r.mul_left (c5r.pow_left 2)
      have c4000 : Nat.Coprime 4000 r := by
        simpa [show (4000 : ℕ) = 2 ^ 5 * 5 ^ 3 by norm_num] using (c2r.pow_left 5).mul_left (c5r.pow_left 3)
      have c4050 : Nat.Coprime (50 + 4000) r := by
        simpa [show (50 + 4000 : ℕ) = 2 * (3 ^ 4 * 5 ^ 2) by norm_num] using
          c2r.mul_left ((c3r.pow_left 4).mul_left (c5r.pow_left 2))
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exfalso; simp at hn
        · exact hpos
      refine ⟨4000 * r, by omega, ?_⟩
      have heq : 2 * (25 * r) = 50 * r := by ring
      rw [heq]
      exact OMA.R_oeis_a085044_R1.lift 50 4000 r c50 c4000 c4050 tau_50_4000

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn h25 h7_13 h19_37
  have h343_13 : (343 ∣ n ∨ 13 ^ 2 ∣ n) ∨
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    rcases h7_13 with h7 | h13
    · rcases seven_exact hn h7 with h343 | hdone
      · exact Or.inl (Or.inl h343)
      · exact Or.inr hdone
    · exact Or.inl (Or.inr h13)
  rcases h343_13 with h343_13 | hdone
  swap; exact hdone
  rcases five_sq_exact hn h25 with h125_3 | hdone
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
  · rcases g3 with d79 | d157
    · exact h1 n hn h25 h125_3 h343_13 h19_37 d31 d79 g2 g4 g5 g6 g7 g8 g9 g10
    · exact h2 n hn h25 h125_3 h343_13 h19_37 d31 d157 g2 g4 g5 g6 g7 g8 g9 g10
  · rcases g3 with d79 | d157
    · exact h3 n hn h25 h125_3 h343_13 h19_37 d61 d79 g2 g4 g5 g6 g7 g8 g9 g10
    · exact h4 n hn h25 h125_3 h343_13 h19_37 d61 d157 g2 g4 g5 g6 g7 g8 g9 g10

end OMA.R_oeis_a085044_R1_H1_R1_H2_R1
