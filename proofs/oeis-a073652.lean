import OMAStatements.S_oeis_a073652
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A073652Certificate

-- Lucas certificates for the large primes in the recursive factorization.
lemma prime214499 : Nat.Prime 214499 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime1123145497 : Nat.Prime 1123145497 := by
  refine lucas_primality 1123145497 (7 : ZMod 1123145497) ?_ (fun q hq hd => ?_)
  · rw [show 1123145497-1 = 1123145496 by decide]
    reduce_mod_char
  · rw [show 1123145497-1 = ([2 ^ 3, 3 ^ 2, 11 ^ 1, 283 ^ 1, 5011 ^ 1] : List ℕ).prod by norm_num] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1123145497-1)/2 = 561572748 by decide]
      have h : (7 : ZMod 1123145497) ^ 561572748 = 1123145496 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1123145497-1)/3 = 374381832 by decide]
      have h : (7 : ZMod 1123145497) ^ 374381832 = 927043689 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1123145497-1)/11 = 102104136 by decide]
      have h : (7 : ZMod 1123145497) ^ 102104136 = 659957048 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1123145497-1)/283 = 3968712 by decide]
      have h : (7 : ZMod 1123145497) ^ 3968712 = 74363002 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1123145497-1)/5011 = 224136 by decide]
      have h : (7 : ZMod 1123145497) ^ 224136 = 721078355 := by reduce_mod_char
      rw [h]
      decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime90101681149415123 : Nat.Prime 90101681149415123 := by
  refine lucas_primality 90101681149415123 (2 : ZMod 90101681149415123) ?_ (fun q hq hd => ?_)
  · rw [show 90101681149415123-1 = 90101681149415122 by decide]
    reduce_mod_char
  · rw [show 90101681149415123-1 = ([2 ^ 1, 11 ^ 1, 17 ^ 1, 214499 ^ 1, 1123145497 ^ 1] : List ℕ).prod by norm_num] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (90101681149415123-1)/2 = 45050840574707561 by decide]
      have h : (2 : ZMod 90101681149415123) ^ 45050840574707561 = 90101681149415122 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (90101681149415123-1)/11 = 8191061922674102 by decide]
      have h : (2 : ZMod 90101681149415123) ^ 8191061922674102 = 51489351161927587 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (90101681149415123-1)/17 = 5300098891142066 by decide]
      have h : (2 : ZMod 90101681149415123) ^ 5300098891142066 = 54830448443859626 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq prime214499).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (90101681149415123-1)/214499 = 420056415878 by decide]
      have h : (2 : ZMod 90101681149415123) ^ 420056415878 = 25556038284909152 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq prime1123145497).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (90101681149415123-1)/1123145497 = 80222626 by decide]
      have h : (2 : ZMod 90101681149415123) ^ 80222626 = 10377935100401827 := by reduce_mod_char
      rw [h]
      decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime47867742232066880047611079 : Nat.Prime 47867742232066880047611079 := by
  refine lucas_primality 47867742232066880047611079 (3 : ZMod 47867742232066880047611079) ?_ (fun q hq hd => ?_)
  · rw [show 47867742232066880047611079-1 = 47867742232066880047611078 by decide]
    reduce_mod_char
  · rw [show 47867742232066880047611079-1 = ([2 ^ 1, 3 ^ 1, 7 ^ 2, 29 ^ 1, 62311 ^ 1, 90101681149415123 ^ 1] : List ℕ).prod by norm_num] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/2 = 23933871116033440023805539 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 23933871116033440023805539 = 47867742232066880047611078 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/3 = 15955914077355626682537026 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 15955914077355626682537026 = 26020822284154653968409069 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/7 = 6838248890295268578230154 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 6838248890295268578230154 = 16157057824763774760193163 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/29 = 1650611801105754484400382 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 1650611801105754484400382 = 600484904193366477240646 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/62311 = 768206933479913338698 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 768206933479913338698 = 13641911983459170918771049 := by reduce_mod_char
      rw [h]
      decide
    · have e := (Nat.prime_dvd_prime_iff_eq hq prime90101681149415123).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (47867742232066880047611079-1)/90101681149415123 = 531263586 by decide]
      have h : (3 : ZMod 47867742232066880047611079) ^ 531263586 = 11722344862565265680785999 := by reduce_mod_char
      rw [h]
      decide

abbrev P : ℕ := 47867742232066880047611079

lemma powers_in {base m : ℕ} (rs : List ℕ)
    (start : base ^ 2 % m ∈ rs)
    (closed : ∀ r ∈ rs, r * base % m ∈ rs)
    (a : ℕ) (ha : 2 ≤ a) : base ^ a % m ∈ rs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => exact start
  | succ k ih =>
    simpa only [Nat.add_succ, pow_succ, Nat.mod_mul_mod] using closed _ ih

lemma separate {A B q m : ℕ} (us vs : List ℕ)
    (h₁ : 2 ^ 2 % m ∈ us) (h₂ : ∀ r ∈ us, r * 2 % m ∈ us)
    (h₃ : q ^ 2 % m ∈ vs) (h₄ : ∀ r ∈ vs, r * q % m ∈ vs)
    (h₅ : ∀ u ∈ us, ∀ v ∈ vs, (u + A) % m ≠ (v + B) % m)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : 2 ^ a + A ≠ q ^ b + B := by
  intro h
  apply h₅ _ (powers_in us h₁ h₂ a ha) _ (powers_in vs h₃ h₄ b hb)
  simpa only [Nat.mod_add_mod] using congrArg (fun t => t % m) h

lemma period {q L a : ℕ} (hp : 2^L ≡ 1 [MOD q]) :
    2^a ≡ 2^(a%L) [MOD q] := by
  calc
    2^a = 2^(a%L+L*(a/L)) := by rw [Nat.mod_add_div]
    _ = 2^(a%L)*(2^L)^(a/L) := by rw [pow_add, pow_mul]
    _ ≡ 2^(a%L)*1^(a/L) [MOD q] := (hp.pow _).mul_left _
    _ = 2^(a%L) := by simp

-- Reduce the exponent modulo L, then use primality to identify the base.
lemma cover {A B L : ℕ} (qs : List ℕ) (hL : 0 < L)
    (prime_period : ∀ q ∈ qs, q.Prime ∧ 2^L ≡ 1 [MOD q])
    (table : ∀ i : Fin L, qs.any (fun q => decide ((2^(i:ℕ)+A) % q = B % q)) = true)
    {a b q : ℕ} (hq : q.Prime) (eqn : 2^a + A = q^b + B) : q ∈ qs := by
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp (table ⟨a%L, Nat.mod_lt _ hL⟩)
  have hm : 2^(a%L)+A ≡ B [MOD v] := of_decide_eq_true h
  have ht : 2^a+A ≡ B [MOD v] := ((period (prime_period v hv).2).add_right A).trans hm
  rw [eqn] at ht
  have hd : v ∣ q ^ b := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' B (by simpa using ht))
  have hp := (prime_period v hv).1
  have ev : v = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  simpa [ev] using hv

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma no_plus (a b q : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hq : q.Prime) :
    2 ^ a + P ≠ q ^ b + 0 := by
  intro h
  have hv := cover (L := 48) (A := P) (B := 0)
    [3, 5, 17, 257, 13, 97, 241]
    (by decide) (by decide) (by decide) hq h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact separate (m := 24) [4, 8, 16] [3, 9]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 4) [0] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 4) [0] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 4) [0] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 3) [1, 2] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 3) [1, 2] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 3) [1, 2] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma no_minus (a b q : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hq : q.Prime) :
    2 ^ a + 0 ≠ q ^ b + P := by
  intro h
  have hv := cover (L := 180) (A := 0) (B := P)
    [3, 7, 11, 31, 19, 73, 151, 331, 41, 37, 61, 109]
    (by decide) (by decide) (by decide) hq h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact separate (m := 60) [4, 8, 16, 32] [3, 9, 21, 27]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 85) [1, 2, 4, 8, 16, 32, 43, 64] [1, 3, 7, 9, 16, 19, 21, 27, 48, 49, 57, 59, 62, 63, 73, 81]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 20) [4, 8, 12, 16] [1, 19]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 63) [1, 2, 4, 8, 16, 32] [1, 10, 19, 37, 46, 55]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 31) [1, 2, 4, 8, 16] [1, 5, 6, 25, 26, 30]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 5) [1, 2, 3, 4] [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h
  · exact separate (m := 40) [4, 8, 16, 24, 32] [1, 29]
      (by decide) (by decide) (by decide) (by decide) (by decide) a b ha hb h

end OMA.A073652Certificate

open OMA.A073652Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073652.main) := by
  intro allGaps
  obtain ⟨l,u,⟨⟨hl,hnl⟩,⟨hu,hnu⟩,hlt,_⟩,hd⟩ := allGaps _ prime47867742232066880047611079
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff l).mp hl
  obtain ⟨q,b,hq,hb,rfl⟩ := (isPrimePow_nat_iff u).mp hu
  have ha' : 2 ≤ a := by
    by_contra! h
    have he : a = 1 := by omega
    exact hnl (by simpa [he] using hp)
  have hb' : 2 ≤ b := by
    by_contra! h
    have he : b = 1 := by omega
    exact hnu (by simpa [he] using hq)
  have hsum : p ^ a + P = q ^ b := by unfold P; omega
  rcases hp.eq_two_or_odd' with rfl | hpo
  · exact no_plus a b q ha' hb' hq (by simpa using hsum)
  rcases hq.eq_two_or_odd' with rfl | hqo
  · exact no_minus b a p hb' ha' hp (by simpa using hsum.symm)
  obtain ⟨i, hi⟩ := hpo.pow (n := a)
  obtain ⟨j, hj⟩ := hqo.pow (n := b)
  unfold P at hsum
  omega
