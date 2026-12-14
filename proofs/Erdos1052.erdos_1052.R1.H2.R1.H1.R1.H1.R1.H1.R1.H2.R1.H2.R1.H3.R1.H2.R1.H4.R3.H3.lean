import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3

/-!
Proof of hypothesis `H3` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R3`:
no unitary perfect number with `3` as its only repeated odd prime has
`padicValNat 2 n % (16 * k) = 8 * k` for `k ∈ {691, 421, 653, 683}`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem prime_74888147681 : Nat.Prime 74888147681 := by
  refine lucas_primality 74888147681 (3 : ZMod 74888147681) ?_ (fun q hq hd => ?_)
  · rw [show 74888147681 - 1 = 74888147680 from by norm_num]
    reduce_mod_char
  · have e : 74888147681 - 1 = [2 ^ 5, 5 ^ 1, 29 ^ 1, 691 ^ 1, 23357 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74888147681 - 1) / 2 = 37444073840 from by norm_num]
      have h2 : (3 : ZMod 74888147681) ^ 37444073840 = ((74888147680 : ℕ) : ZMod 74888147681) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74888147681 - 1) / 5 = 14977629536 from by norm_num]
      have h2 : (3 : ZMod 74888147681) ^ 14977629536 = ((36794788838 : ℕ) : ZMod 74888147681) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74888147681 - 1) / 29 = 2582349920 from by norm_num]
      have h2 : (3 : ZMod 74888147681) ^ 2582349920 = ((15847732022 : ℕ) : ZMod 74888147681) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74888147681 - 1) / 691 = 108376480 from by norm_num]
      have h2 : (3 : ZMod 74888147681) ^ 108376480 = ((56162477257 : ℕ) : ZMod 74888147681) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74888147681 - 1) / 23357 = 3206240 from by norm_num]
      have h2 : (3 : ZMod 74888147681) ^ 3206240 = ((29679667724 : ℕ) : ZMod 74888147681) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_3067572419617 : Nat.Prime 3067572419617 := by
  refine lucas_primality 3067572419617 (5 : ZMod 3067572419617) ?_ (fun q hq hd => ?_)
  · rw [show 3067572419617 - 1 = 3067572419616 from by norm_num]
    reduce_mod_char
  · have e : 3067572419617 - 1 = [2 ^ 5, 3 ^ 1, 17 ^ 1, 421 ^ 1, 733 ^ 1, 6091 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 2 = 1533786209808 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 1533786209808 =
          ((3067572419616 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 3 = 1022524139872 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 1022524139872 =
          ((1020730176358 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 17 = 180445436448 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 180445436448 =
          ((2739946941428 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 421 = 7286395296 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 7286395296 =
          ((65536 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 733 = 4184955552 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 4184955552 =
          ((1763857453875 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3067572419617 - 1) / 6091 = 503623776 from by norm_num]
      have h2 : (5 : ZMod 3067572419617) ^ 503623776 =
          ((1468874295104 : ℕ) : ZMod 3067572419617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_1162669968737 : Nat.Prime 1162669968737 := by
  refine lucas_primality 1162669968737 (3 : ZMod 1162669968737) ?_ (fun q hq hd => ?_)
  · rw [show 1162669968737 - 1 = 1162669968736 from by norm_num]
    reduce_mod_char
  · have e : 1162669968737 - 1 = [2 ^ 5, 317 ^ 1, 653 ^ 1, 175523 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1162669968737 - 1) / 2 = 581334984368 from by norm_num]
      have h2 : (3 : ZMod 1162669968737) ^ 581334984368 =
          ((1162669968736 : ℕ) : ZMod 1162669968737) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1162669968737 - 1) / 317 = 3667728608 from by norm_num]
      have h2 : (3 : ZMod 1162669968737) ^ 3667728608 =
          ((724991390579 : ℕ) : ZMod 1162669968737) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1162669968737 - 1) / 653 = 1780505312 from by norm_num]
      have h2 : (3 : ZMod 1162669968737) ^ 1780505312 =
          ((668041559295 : ℕ) : ZMod 1162669968737) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1162669968737 - 1) / 175523 = 6624032 from by norm_num]
      have h2 : (3 : ZMod 1162669968737) ^ 6624032 =
          ((1114751991350 : ℕ) : ZMod 1162669968737) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_221011613 : Nat.Prime 221011613 := by
  refine lucas_primality 221011613 (2 : ZMod 221011613) ?_ (fun q hq hd => ?_)
  · rw [show 221011613 - 1 = 221011612 from by norm_num]
    reduce_mod_char
  · have e : 221011613 - 1 = [2 ^ 2, 2179 ^ 1, 25357 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (221011613 - 1) / 2 = 110505806 from by norm_num]
      have h2 : (2 : ZMod 221011613) ^ 110505806 = ((221011612 : ℕ) : ZMod 221011613) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (221011613 - 1) / 2179 = 101428 from by norm_num]
      have h2 : (2 : ZMod 221011613) ^ 101428 = ((91500463 : ℕ) : ZMod 221011613) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (221011613 - 1) / 25357 = 8716 from by norm_num]
      have h2 : (2 : ZMod 221011613) ^ 8716 = ((153597548 : ℕ) : ZMod 221011613) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_9660859627457 : Nat.Prime 9660859627457 := by
  refine lucas_primality 9660859627457 (3 : ZMod 9660859627457) ?_ (fun q hq hd => ?_)
  · rw [show 9660859627457 - 1 = 9660859627456 from by norm_num]
    reduce_mod_char
  · have e : 9660859627457 - 1 = [2 ^ 6, 683 ^ 1, 221011613 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9660859627457 - 1) / 2 = 4830429813728 from by norm_num]
      have h2 : (3 : ZMod 9660859627457) ^ 4830429813728 =
          ((9660859627456 : ℕ) : ZMod 9660859627457) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9660859627457 - 1) / 683 = 14144743232 from by norm_num]
      have h2 : (3 : ZMod 9660859627457) ^ 14144743232 =
          ((9607575945312 : ℕ) : ZMod 9660859627457) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_221011613).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9660859627457 - 1) / 221011613 = 43712 from by norm_num]
      have h2 : (3 : ZMod 9660859627457) ^ 43712 =
          ((2877422587358 : ℕ) : ZMod 9660859627457) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem k_d5528 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 5528 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hd_p : 74888147681 ∣ 2 ^ 5528 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 5528 + 1) 74888147681).mp (by push_cast; reduce_mod_char)
  have gp : 74888147681 ∈ P :=
    S2 74888147681 prime_74888147681 (by norm_num) (hnz (by norm_num)) (hd_p.trans hd)
  have g149 : 149 ∈ P :=
    S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 74888147681 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)

private theorem k_d3368 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3368 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hd_p : 3067572419617 ∣ 2 ^ 3368 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 3368 + 1) 3067572419617).mp (by push_cast; reduce_mod_char)
  have gp : 3067572419617 ∈ P :=
    S2 3067572419617 prime_3067572419617 (by norm_num) (hnz (by norm_num)) (hd_p.trans hd)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 3067572419617 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

private theorem k_d5224 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 5224 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have hd_p : 1162669968737 ∣ 2 ^ 5224 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 5224 + 1) 1162669968737).mp (by push_cast; reduce_mod_char)
  have gp : 1162669968737 ∈ P :=
    S2 1162669968737 prime_1162669968737 (by norm_num) (hnz (by norm_num)) (hd_p.trans hd)
  have g5381 : 5381 ∈ P :=
    S1 5381 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162669968737 gp (by norm_num)
  exact absurd
    (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162669968737 gp 5381 g5381
      (by norm_num) (by norm_num))
    (by norm_num)

private theorem k_d5464 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 5464 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have hd_p : 9660859627457 ∣ 2 ^ 5464 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 5464 + 1) 9660859627457).mp (by push_cast; reduce_mod_char)
  have gp : 9660859627457 ∈ P :=
    S2 9660859627457 prime_9660859627457 (by norm_num) (hnz (by norm_num)) (hd_p.trans hd)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9660859627457 gp (by norm_num)
  have g29 : 29 ∈ P :=
    S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 9660859627457 gp (by norm_num)
  exact absurd
    (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29
      (by norm_num) (by norm_num))
    (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  obtain ⟨k, hk, hmod⟩ := hcls
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have hD : n.factorization 2 % (2 * 5528) = 5528 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d5528 hP E (two_pow_add_one_dvd_of_odd_mul (d := 5528) hD)
  · have hD : n.factorization 2 % (2 * 3368) = 3368 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d3368 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3368) hD)
  · have hD : n.factorization 2 % (2 * 5224) = 5224 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d5224 hP E (two_pow_add_one_dvd_of_odd_mul (d := 5224) hD)
  · have hD : n.factorization 2 % (2 * 5464) = 5464 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d5464 hP E (two_pow_add_one_dvd_of_odd_mul (d := 5464) hD)
