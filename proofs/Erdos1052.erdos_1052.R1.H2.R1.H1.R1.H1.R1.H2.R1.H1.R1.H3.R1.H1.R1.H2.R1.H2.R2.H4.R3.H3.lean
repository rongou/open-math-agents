import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_3909843799 : Nat.Prime 3909843799 := L _ 3 [2, 3, 7, 37, 509, 4943]
@[simp] theorem prime_281508753527 : Nat.Prime 281508753527 := L _ 7 [2, 7, 11, 13, 3823, 36781]
@[simp] theorem c8 : Nat.Prime 1593583 := L _ 5 [2, 3, 47, 5651]
@[simp] theorem prime_1988170086631 : Nat.Prime 1988170086631 := L _ 6 [2, 3, 5, 7, 13, 457, 1593583]
@[simp] theorem c10 : Nat.Prime 59005559 := L _ 7 [2, 983, 30013]
@[simp] theorem c9 : Nat.Prime 439827436787 := L _ 2 [2, 3727, 59005559]
@[simp] theorem prime_6059942424051287 : Nat.Prime 6059942424051287 := L _ 5 [2, 83, 83, 439827436787]
@[simp] theorem prime_2024020769633129857 : Nat.Prime 2024020769633129857 := L _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341]
@[simp] theorem c11 : Nat.Prime 19419649 := L _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 269]
@[simp] theorem c12 : Nat.Prime 371316733 := L _ 2 [2, 2, 3, 47, 571, 1153]
@[simp] theorem prime_16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := L _ 21 [2, 2, 2, 2, 2, 3, 5, 13, 197, 1879, 19419649, 371316733]
@[simp] theorem c16 : Nat.Prime 86574721 := L _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 67, 673]
@[simp] theorem c15 : Nat.Prime 47616096551 := L _ 7 [2, 5, 5, 11, 86574721]
@[simp] theorem c14 : Nat.Prime 1245514201104379165363 := L _ 3 [2, 3, 3, 3, 3, 13, 157, 79111, 47616096551]
@[simp] theorem c17 : Nat.Prime 1831882271 := L _ 7 [2, 5, 3119, 58733]
@[simp] theorem c13 : Nat.Prime 31942895365945771388863597711223 := L _ 7 [2, 7, 1831882271, 1245514201104379165363]
@[simp] theorem prime_31564691484812973455619452714322119681 : Nat.Prime 31564691484812973455619452714322119681 := L _ 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 193, 31942895365945771388863597711223]
@[simp] theorem c19 : Nat.Prime 27855029 := L _ 2 [2, 2, 991, 7027]
@[simp] theorem c18 : Nat.Prime 54660981897803 := L _ 2 [2, 7, 140167, 27855029]
@[simp] theorem c21 : Nat.Prime 589793557 := L _ 5 [2, 2, 3, 11, 113, 39541]
@[simp] theorem c20 : Nat.Prime 1958346987901459 := L _ 3 [2, 3, 7, 11, 7187, 589793557]
@[simp] theorem prime_3649242312614474433351969822813739057633 : Nat.Prime 3649242312614474433351969822813739057633 := L _ 5 [2, 2, 2, 2, 2, 3, 3, 223, 281, 1889, 54660981897803, 1958346987901459]

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({193, 281, 197, 157} : Finset ℕ), m % (16 * k) = 8 * k) :
    False := by
  have supported : ∀ q : ℕ, q.Prime → q ∣ 3 ^ e → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨fromParent, fromSeed, uniqueParent, _, _, noSquare, _⟩ := facts hP supported hbalance
  have outsideThree : ∀ {q : ℕ}, q ≠ 3 → q ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨k, hk, hresidue⟩ := hclass
  have seedDivisor : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    have h : m % (2 * (8 * k)) = 8 * k := by simpa [← Nat.mul_assoc] using hresidue
    simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- The residue class k = 193.
    have h37057 : 37057 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 37057) ^ (8 * 193) = -1) |>.trans seedDivisor)
    have h31564691484812973455619452714322119681 : 31564691484812973455619452714322119681 ∈ P := fromSeed _ prime_31564691484812973455619452714322119681 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 31564691484812973455619452714322119681) ^ (8 * 193) = -1) |>.trans seedDivisor)
    exact (by norm_num : 37057 ≠ 31564691484812973455619452714322119681) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h37057 _ h31564691484812973455619452714322119681 (by norm_num) (by norm_num))
  · -- The residue class k = 281.
    have h3649242312614474433351969822813739057633 : 3649242312614474433351969822813739057633 ∈ P := fromSeed _ prime_3649242312614474433351969822813739057633 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 3649242312614474433351969822813739057633) ^ (8 * 281) = -1) |>.trans seedDivisor)
    have h46643 : 46643 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h3649242312614474433351969822813739057633 (by norm_num)
    exact noSquare 13 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h46643 (by norm_num)
  · -- The residue class k = 197.
    have h16655723119873239323195041 : 16655723119873239323195041 ∈ P := fromSeed _ prime_16655723119873239323195041 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 16655723119873239323195041) ^ (8 * 197) = -1) |>.trans seedDivisor)
    have h281508753527 : 281508753527 ∈ P := fromParent _ prime_281508753527 (by norm_num)
      (outsideThree (by norm_num)) _ h16655723119873239323195041 (by norm_num)
    have h3909843799 : 3909843799 ∈ P := fromParent _ prime_3909843799 (by norm_num)
      (outsideThree (by norm_num)) _ h281508753527 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h3909843799 (by norm_num)
  · -- The residue class k = 157.
    have h2024020769633129857 : 2024020769633129857 ∈ P := fromSeed _ prime_2024020769633129857 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 2024020769633129857) ^ (8 * 157) = -1) |>.trans seedDivisor)
    have h167 : 167 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2024020769633129857 (by norm_num)
    have h6059942424051287 : 6059942424051287 ∈ P := fromParent _ prime_6059942424051287 (by norm_num)
      (outsideThree (by norm_num)) _ h2024020769633129857 (by norm_num)
    have h1988170086631 : 1988170086631 ∈ P := fromParent _ prime_1988170086631 (by norm_num)
      (outsideThree (by norm_num)) _ h6059942424051287 (by norm_num)
    have h16693 : 16693 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1988170086631 (by norm_num)
    have h491 : 491 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h16693 (by norm_num)
    have h41 : 41 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h491 (by norm_num)
    exact (by norm_num : 167 ≠ 41) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h167 _ h41 (by norm_num) (by norm_num))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H3 := by
  refine ⟨0, fun n h hiff hclass => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq hq2 hq3
    have hp := Nat.prime_of_mem_primeFactors hq
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have hle : ¬ 2 ≤ n.factorization q := fun he =>
      hq3 ((hiff q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3 (by decide) simple
  rw [← Nat.factorization_def n Nat.prime_two] at hclass
  exact (incompatible_classes hP hbalance hclass).elim
