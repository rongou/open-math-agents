import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @muhuuh

/-!
The hypotheses are contradictory. Since `a mod 808 = 404`, `2 ^ 404 + 1` divides `2 ^ a + 1`.
The prime `P = 4126631533969610752526181761` divides `2 ^ 404 + 1` (Lucas certificate below),
so `P` is a simple prime of `n`. Also `547 ∣ 1 + 3 ^ 7` and `137 ∣ 547 + 1` make `547` and `137`
simple primes. Now `23` divides both `137 + 1` and `P + 1`, so `23` has two sources, which the
balance equation forbids.
-/

namespace OMA.P_Erdos1052_808_two_sources

lemma lucas_ne_one' {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)

theorem prime_813402229 : Nat.Prime 813402229 := by
  refine lucas_primality 813402229 (6 : ZMod 813402229) ?_ (fun q hq hd => ?_)
  · rw [show 813402229 - 1 = 813402228 from by norm_num]
    reduce_mod_char
  · have e : 813402229 - 1 = [2 ^ 2, 3 ^ 1, 37 ^ 1, 1831987 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 2 = 406701114 from by norm_num]
      exact lucas_ne_one' (r := 813402228) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 3 = 271134076 from by norm_num]
      exact lucas_ne_one' (r := 317987723) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 37 = 21983844 from by norm_num]
      exact lucas_ne_one' (r := 795824218) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 1831987 = 444 from by norm_num]
      exact lucas_ne_one' (r := 653316649) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_Q : Nat.Prime 2523228945996153559 := by
  refine lucas_primality 2523228945996153559 (3 : ZMod 2523228945996153559) ?_ (fun q hq hd => ?_)
  · rw [show 2523228945996153559 - 1 = 2523228945996153558 from by norm_num]
    reduce_mod_char
  · have e : 2523228945996153559 - 1 =
        [2 ^ 1, 3 ^ 1, 43 ^ 1, 383 ^ 1, 31393 ^ 1, 813402229 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 2 = 1261614472998076779 from by norm_num]
      exact lucas_ne_one' (r := 2523228945996153558) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 3 = 841076315332051186 from by norm_num]
      exact lucas_ne_one' (r := 1974368488956435147) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 43 = 58679742930143106 from by norm_num]
      exact lucas_ne_one' (r := 2085504406323798227) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 383 = 6588065133149226 from by norm_num]
      exact lucas_ne_one' (r := 2363772513326694570) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 31393 = 80375527856406 from by norm_num]
      exact lucas_ne_one' (r := 332718099501055114) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_813402229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 813402229 = 3102067902 from by norm_num]
      exact lucas_ne_one' (r := 1688675102040712314) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_P : Nat.Prime 4126631533969610752526181761 := by
  refine lucas_primality 4126631533969610752526181761 (3 : ZMod 4126631533969610752526181761) ?_
    (fun q hq hd => ?_)
  · rw [show 4126631533969610752526181761 - 1 = 4126631533969610752526181760 from by norm_num]
    reduce_mod_char
  · have e : 4126631533969610752526181761 - 1 =
        [2 ^ 7, 5 ^ 1, 101 ^ 1, 25301 ^ 1, 2523228945996153559 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 2 = 2063315766984805376263090880 from by norm_num]
      exact lucas_ne_one' (r := 4126631533969610752526181760) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 5 = 825326306793922150505236352 from by norm_num]
      exact lucas_ne_one' (r := 2247408024010062696730800689) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 101 = 40857737960095155965605760 from by norm_num]
      exact lucas_ne_one' (r := 16777216) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 25301 = 163101519069191366053760 from by norm_num]
      exact lucas_ne_one' (r := 261023812150575871055972966) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_Q).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 2523228945996153559 = 1635456640 from by norm_num]
      exact lucas_ne_one' (r := 2924703268466806144327913459) (by push_cast; reduce_mod_char)
        (by norm_num)

end OMA.P_Erdos1052_808_two_sources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one) in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul) in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ b5 _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, -, -, -, S7, -⟩ := facts hP hK3 E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hd : 2 ^ 404 + 1 ∣ 2 ^ n.factorization 2 + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    rw [Nat.factorization_def n Nat.prime_two]
    simpa using b5
  have hPd : 4126631533969610752526181761 ∣ 2 ^ n.factorization 2 + 1 := by
    refine dvd_trans ?_ hd
    rw [show (2:ℕ) ^ 404 = (2 ^ 200) ^ 2 * 2 ^ 4 by rw [← pow_mul, ← pow_add]]
    norm_num
  have gP := S2 4126631533969610752526181761 OMA.P_Erdos1052_808_two_sources.prime_P
    (by norm_num) (hnz (by norm_num)) hPd
  have g547 := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have h23 := S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137
    4126631533969610752526181761 gP (by norm_num) (by norm_num)
  norm_num at h23
