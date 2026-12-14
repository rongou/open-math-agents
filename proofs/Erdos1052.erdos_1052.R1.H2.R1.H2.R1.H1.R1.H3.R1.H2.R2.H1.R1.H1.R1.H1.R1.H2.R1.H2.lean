import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic

open scoped BigOperators

-- The product budget bounds the repeated odd primes and the possible sizes of new ones.


namespace Tail4673

abbrev weight (k z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))

theorem weight_one {k z : ℕ} (hz : k + 3 ≤ z) : 1 ≤ weight k z := by
  have hz' : (k : ℚ) + 3 ≤ z := by exact_mod_cast hz
  have hpos : 0 < (z : ℚ) - 2 - k := by linarith
  change 1 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - k)
  rw [le_div_iff₀ hpos]
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  linarith

theorem weight_mono {i k z : ℕ} (hik : i ≤ k) (hz : k + 3 ≤ z) :
    weight i z ≤ weight k z := by
  have hz' : (k : ℚ) + 3 ≤ z := by exact_mod_cast hz
  have hik' : (i : ℚ) ≤ k := by exact_mod_cast hik
  have hpos : 0 < (z : ℚ) - 2 - k := by linarith
  unfold weight
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

theorem weight_anti {k x y : ℕ} (hx : k + 3 ≤ x) (hxy : x ≤ y) :
    weight k y ≤ weight k x := by
  have hx' : (k : ℚ) + 3 ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hdx : (0 : ℚ) < x - 2 - (k : ℚ) := by linarith
  have hdy : (0 : ℚ) < y - 2 - (k : ℚ) := by linarith
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  unfold weight
  apply (div_le_div_iff₀ hdy hdx).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy') (show (0 : ℚ) ≤ k + 3 by positivity)]

theorem card_le_five {S : Finset ℕ} (member : 4673 ∈ S)
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, weight S.card z ≤ 2101 / 2097) : S.card ≤ 5 := by
  by_contra! hc
  have hout := Finset.prod_le_prod_of_subset_of_one_le (f := weight S.card)
    (Finset.singleton_subset_iff.mpr member)
    (fun z hz => zero_le_one.trans (weight_one (size z ((Finset.singleton_subset_iff.mpr member) hz))))
    (fun z hz _ => weight_one (size z hz))
  rw [Finset.prod_singleton] at hout
  have h := (weight_mono hc (size 4673 member)).trans (hout.trans budget)
  norm_num [weight] at h

theorem extra_weight_le {S : Finset ℕ} {z k : ℕ} (h4673 : 4673 ∈ S)
    (h65537 : 65537 ∈ S) (hz : z ∈ S) (ne4673 : z ≠ 4673) (ne65537 : z ≠ 65537)
    (hk : k ≤ S.card) (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : ∏ p ∈ S, weight S.card p ≤ 2101 / 2097) :
    weight k 4673 * weight k 65537 * weight k z ≤ 2101 / 2097 := by
  have sub : ({4673, 65537, z} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, h4673, h65537, hz]
  have product := Finset.prod_le_prod_of_subset_of_one_le (f := weight S.card) sub
    (fun p hp => zero_le_one.trans (weight_one (size p (sub hp))))
    (fun p hp _ => weight_one (size p hp))
  have h4673' := weight_mono hk (size 4673 h4673)
  have h65537' := weight_mono hk (size 65537 h65537)
  have hz' := weight_mono hk (size z hz)
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton] at product
  rotate_left
  · simp [Ne.symm ne65537]
  · simp [Ne.symm ne4673]
  have pos (p : ℕ) (hp : p ∈ S) : 0 ≤ weight k p :=
    zero_le_one.trans (weight_one ((Nat.add_le_add_right hk _).trans (size p hp)))
  have pos' (p : ℕ) (hp : p ∈ S) : 0 ≤ weight S.card p :=
    zero_le_one.trans (weight_one (size p hp))
  calc
    _ ≤ weight S.card 4673 * (weight S.card 65537 * weight S.card z) := by
      rw [mul_assoc]
      exact mul_le_mul h4673' (mul_le_mul h65537' hz' (pos z hz) (pos' 65537 h65537))
        (mul_nonneg (pos 65537 h65537) (pos z hz)) (pos' 4673 h4673)
    _ ≤ _ := product.trans budget

theorem extra_prime_floor {S : Finset ℕ} {z : ℕ} (h4673 : 4673 ∈ S)
    (h65537 : 65537 ∈ S) (hz : z ∈ S) (ne4673 : z ≠ 4673) (ne65537 : z ≠ 65537)
    (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : ∏ p ∈ S, weight S.card p ≤ 2101 / 2097) :
    (3 ≤ S.card → 11332 ≤ z) ∧
    (4 ≤ S.card → 23330 ≤ z) ∧ (5 ≤ S.card → 113425 ≤ z) := by
  have floor {k u : ℕ} (hk : k ≤ S.card) (hbad : (2101 / 2097 : ℚ) <
      weight k 4673 * weight k 65537 * weight k u) : u < z := by
    by_contra! hlu
    have hdiv := weight_anti ((Nat.add_le_add_right hk _).trans (size z hz)) hlu
    have wpos : 0 ≤ weight k 4673 * weight k 65537 := by
      exact mul_nonneg
        (zero_le_one.trans (weight_one ((Nat.add_le_add_right hk _).trans (size 4673 h4673))))
        (zero_le_one.trans (weight_one ((Nat.add_le_add_right hk _).trans (size 65537 h65537))))
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hdiv wpos).trans
      (extra_weight_le h4673 h65537 hz ne4673 ne65537 hk size budget))) hbad
  constructor
  · intro h
    exact Nat.succ_le_of_lt (floor (u := 11331) h (by norm_num [weight]))
  constructor
  · intro h
    exact Nat.succ_le_of_lt (floor (u := 23329) h (by norm_num [weight]))
  · intro h
    exact Nat.succ_le_of_lt (floor (u := 113424) h (by norm_num [weight]))

end Tail4673

-- The seven fixed primes have exponent one. Four of them already have a supplier.


namespace Tail4673

def fixedCore : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

def remainingCore : Finset ℕ := {31, 223, 607}

def simple (n : ℕ) : Finset ℕ := n.primeFactors.filter fun p =>
  p ≠ 2 ∧ n.factorization p = 1

def shifted (n p : ℕ) : ℕ := 1 + p ^ n.factorization p

def balance (n : ℕ) : Prop := ∏ p ∈ n.primeFactors, shifted n p = 2 * n

theorem mem_simple {n p : ℕ} :
    p ∈ simple n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  simp [simple, Nat.mem_primeFactors, and_assoc]

theorem mem_simple_of_not_repeated {n p : ℕ} {S : Finset ℕ}
    (n0 : n ≠ 0) (prime : p.Prime) (odd : p ≠ 2) (divides : p ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (outside : p ∉ S) :
    p ∈ simple n := by
  rw [mem_simple]
  have hn := prime.factorization_pos_of_dvd n0 divides
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro h
    exact outside ((hS p).2 ⟨prime, odd, (prime.pow_dvd_iff_le_factorization n0).2 h⟩)
  exact ⟨prime, divides, n0, odd, by omega⟩

theorem shifted_of_mem_simple {n p : ℕ} (hp : p ∈ simple n) :
    shifted n p = p + 1 := by
  simp [shifted, (mem_simple.mp hp).2.2.2.2, add_comm]

theorem mem_primes_of_mem_simple {n p : ℕ} (hp : p ∈ simple n) :
    p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1

theorem simple_shift_dvd {n p : ℕ} (good : balance n) (hp : p ∈ simple n) :
    p + 1 ∣ 2 * n := by
  have hf := Finset.dvd_prod_of_mem (shifted n) (mem_primes_of_mem_simple hp)
  rwa [good, shifted_of_mem_simple hp] at hf

theorem two_simple_shifts_dvd {n p q : ℕ} (good : balance n)
    (hp : p ∈ simple n) (hq : q ∈ simple n) (ne : p ≠ q) : (p+1)*(q+1) ∣ 2*n := by
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff, mem_primes_of_mem_simple hp, mem_primes_of_mem_simple hq]
  have hf := Finset.prod_dvd_prod_of_subset _ _ (shifted n) hsub
  rwa [good, Finset.prod_pair ne, shifted_of_mem_simple hp, shifted_of_mem_simple hq] at hf

theorem odd_dvd_of_dvd_two_mul {n p : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes prime Nat.prime_two).2 odd).dvd_of_dvd_mul_left hd

theorem no_square_two_mul_of_mem_simple {n p : ℕ} (hp : p ∈ simple n) :
    ¬ p^2 ∣ 2*n := by
  obtain ⟨prime, _, n0, odd, hval⟩ := mem_simple.mp hp
  have hcop := (Nat.coprime_primes prime Nat.prime_two).2 odd
  intro bad
  have hd := (hcop.pow_left 2).dvd_of_dvd_mul_left bad
  have h := (prime.pow_dvd_iff_le_factorization n0).1 hd
  omega

theorem no_square_simple_shift {n p q : ℕ} (good : balance n)
    (hp : p ∈ simple n) (hq : q ∈ simple n) (h : q^2 ∣ p+1) : False :=
  no_square_two_mul_of_mem_simple hq (h.trans (simple_shift_dvd good hp))

theorem unique_simple_supplier {n p p' q : ℕ} (good : balance n)
    (hp : p ∈ simple n) (hp' : p' ∈ simple n) (hq : q ∈ simple n)
    (hd : q ∣ p+1) (hd' : q ∣ p'+1) : p = p' := by
  by_contra ne
  have h := (Nat.mul_dvd_mul hd hd').trans (two_simple_shifts_dvd good hp hp' ne)
  exact no_square_two_mul_of_mem_simple hq (by simpa [pow_two] using h)

theorem fixedCore_subset_simple {n : ℕ} {S : Finset ℕ} (n0 : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (large : ∀ p ∈ S, 4673 ≤ p)
    (core : ∀ p ∈ fixedCore, p ∣ n) : fixedCore ⊆ simple n := by
  intro p hp
  have table : p.Prime ∧ p ≠ 2 ∧ p < 4673 := by
    simp [fixedCore] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact mem_simple_of_not_repeated n0 table.1 table.2.1 (core p hp) hS
    (fun hz => (not_le_of_gt table.2.2) (large p hz))

theorem extra_prime_lower {n p : ℕ} (hp : p ∈ simple n) (out : p ∉ fixedCore)
    (low : ∀ p, p.Prime → p ∣ n → p < 2100 → p = 2 ∨ p ∈ fixedCore) : 2100 ≤ p := by
  obtain ⟨prime, divides, _, odd, _⟩ := mem_simple.mp hp
  by_contra! bad
  exact (low p prime divides bad).elim odd out

theorem only_unspent_core {n p q : ℕ} (good : balance n) (cs : fixedCore ⊆ simple n)
    (hp : p ∈ simple n) (outside : p ∉ fixedCore) (hq : q ∈ fixedCore) (dvd : q ∣ p+1) :
    q ∈ remainingCore := by
  have exclude (r : ℕ) (hr : r ∈ fixedCore) (hd : q ∣ r+1) : False :=
    outside (unique_simple_supplier good hp (cs hr) (cs hq) dvd hd ▸ hr)
  have cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q ∈ remainingCore := by
    simpa [fixedCore, remainingCore, or_assoc] using hq
  rcases cases with rfl | rfl | rfl | rfl | h
  · exact (exclude 5 (by decide) (by decide)).elim
  · exact (exclude 19 (by decide) (by decide)).elim
  · exact (exclude 223 (by decide) (by decide)).elim
  · exact (exclude 607 (by decide) (by decide)).elim
  · exact h

theorem extra_prime_mod3 {n p : ℕ} (good : balance n) (cs : fixedCore ⊆ simple n)
    (hp : p ∈ simple n) (outside : p ∉ fixedCore) : p % 3 = 1 := by
  have no_dvd : ¬ 3 ∣ p+1 := fun hd => by
    have h := only_unspent_core good cs hp outside (q := 3) (by decide) hd
    exact (by decide : 3 ∉ remainingCore) h
  have no_dvd' : ¬ 3 ∣ p := fun hd => by
    have h := (Nat.dvd_prime (mem_simple.mp hp).1).1 hd
    have h3 : p = 3 := by omega
    exact outside (h3 ▸ (by decide : 3 ∈ fixedCore))
  omega

theorem simple_child_double {n q p : ℕ} (hq : q ∈ simple n) (hp : p ∈ simple n)
    (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  obtain ⟨qprime, _, _, qodd, _⟩ := mem_simple.mp hq
  obtain ⟨pprime, _, _, podd, _⟩ := mem_simple.mp hp
  have h2 : 2 ∣ p+1 := by
    rcases pprime.eq_two_or_odd with e | h
    · exact (podd e).elim
    · omega
  have hcop := (Nat.coprime_primes Nat.prime_two qprime).2 qodd.symm
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hd)

theorem odd_shift_factor {n p q : ℕ} {S : Finset ℕ} (good : balance n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p ∈ simple n) (hq : q.Prime) (odd : q ≠ 2) (hd : q ∣ p+1) :
    q ∈ S ∨ q ∈ simple n := by
  by_cases hs : q ∈ S
  · exact Or.inl hs
  · have n0 := (mem_simple.mp hp).2.2.1
    exact Or.inr (mem_simple_of_not_repeated n0 hq odd
      (odd_dvd_of_dvd_two_mul hq odd (hd.trans (simple_shift_dvd good hp))) hS hs)

end Tail4673

-- A finite table excludes the composite candidates below 1200000.


namespace Tail4673

def knownExtraList : List ℕ :=
  [8191, 16381, 18691, 19423, 37633, 63487, 131071, 155383, 253951,
   262111, 262147, 507901, 524221, 524287, 579451, 602143, 1048447,
   1048573, 1158841, 1196287]

def knownExtra : Finset ℕ := knownExtraList.toFinset

def known : Finset ℕ := fixedCore ∪ knownExtra

def coreProducts : List ℕ := [1, 31, 223, 607, 6913, 18817, 135361, 4196191]

def knownBases : List ℕ := 1 :: 4673 :: 65537 :: knownExtraList

def compositeWitness (p : ℕ) : ℕ :=
  (([(4672, 2), (4855, 5), (7135, 5), (13825, 5), (15871, 59),
    (28543, 17), (32761, 181), (32767, 7), (37381, 29), (38845, 5),
    (55303, 29), (65527, 7), (65536, 2), (74767, 7), (75265, 5),
    (77695, 5), (114175, 5), (126973, 7), (131047, 7), (144862, 2),
    (149527, 7), (150535, 5), (221215, 5), (262141, 11), (270721, 11),
    (299071, 37), (301063, 7), (310765, 5), (310783, 11), (456703, 13),
    (507841, 17), (507895, 5), (524191, 19), (524293, 7), (598111, 17),
    (621535, 5), (884863, 7), (1015621, 683), (1015801, 17), (1015807, 13),
    (1042078, 2), (1048441, 17), (1048567, 13), (1048591, 19), (1082887, 13),
    (1158901, 23)] : List (ℕ × ℕ)).find? (fun e => e.1 == p)).map Prod.snd |>.getD 0

def candidateOK (k a b : ℕ) : Bool :=
  let p := 2^k*a*b-1
  let v := compositeWitness p
  decide (2100 ≤ p ∧ p < 1200000 ∧ p % 3 = 1 ∧ p ≠ 3967 ∧ p ∉ knownExtraList →
    1 < v ∧ v < p ∧ v ∣ p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem candidate_table :
    (List.range 21).all (fun k => coreProducts.all (fun a => knownBases.all (candidateOK k a))) = true := by
  decide

theorem known_of_table {p k a b : ℕ} (prime : p.Prime) (low : 2100 ≤ p) (high : p < 1200000)
    (mod3 : p % 3 = 1) (excluded : p ≠ 3967) (ha : a ∈ coreProducts) (hb : b ∈ knownBases)
    (h : p+1 = 2^k*a*b) : p ∈ knownExtra := by
  have ha0 : a ≠ 0 := by intro e; simp [e] at h
  have hb0 : b ≠ 0 := by intro e; simp [e] at h
  have hk : k < 21 := by
    by_contra! bad
    have hpw : 2^21 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) bad
    have hl : (2:ℕ)^k ≤ (2:ℕ)^k*a*b :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0))
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0))
    omega
  have ht := List.all_eq_true.mp candidate_table k (List.mem_range.mpr hk)
  have ht := List.all_eq_true.mp ht a ha
  have ht := List.all_eq_true.mp ht b hb
  have pe : 2^k*a*b-1 = p := by omega
  unfold candidateOK at ht
  rw [pe] at ht
  by_contra bad
  have bl : p ∉ knownExtraList := by simpa [knownExtra] using bad
  have hit := of_decide_eq_true ht ⟨low, high, mod3, excluded, bl⟩
  rcases (Nat.dvd_prime prime).1 hit.2.2 with co | co <;> omega

theorem core_product_in_list (U : Finset ℕ) (sub : U ⊆ remainingCore) :
    ∏ q ∈ U, q ∈ coreProducts := by
  have filt : remainingCore.filter (· ∈ U) = U := by
    ext q
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [← filt]
  by_cases ha : 31 ∈ U <;> by_cases hb : 223 ∈ U <;> by_cases hc : 607 ∈ U <;>
    simp [remainingCore, ha, hb, hc, coreProducts, Finset.filter_insert, Finset.filter_singleton]

theorem core_product_dvd (a : ℕ) (ha : a ∈ coreProducts) : a ∣ 4196191 := by
  simp [coreProducts] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prime_dvd_core_product {p a : ℕ} (hp : p.Prime) (ha : a ∈ coreProducts) (hd : p ∣ a) :
    p ∈ remainingCore := by
  have main := hd.trans (core_product_dvd a ha)
  change p ∣ (31*223)*607 at main
  rcases hp.dvd_mul.mp main with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31)).mp h
      simp [e, remainingCore]
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 223)).mp h
      simp [e, remainingCore]
  · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 607)).mp h
    simp [e, remainingCore]

theorem two_part_shape {x : ℕ} (hx : x ≠ 0) (hsmall : x ≤ 600000)
    (hlarge : ∀ q ∈ x.primeFactors, q ∉ remainingCore → 2100 ≤ q)
    (hsimple : ∀ q ∈ remainingCore, ¬ q^2 ∣ x) :
    ∃ a ∈ coreProducts, ∃ b, (b = 1 ∨ b.Prime ∧ 2100 ≤ b) ∧ x = a*b := by
  let A := x.primeFactors.filter (· ∈ remainingCore)
  let B := x.primeFactors \ remainingCore
  have aSub : A ⊆ remainingCore := fun q hq => (Finset.mem_filter.mp hq).2
  have aProd := core_product_in_list A aSub
  have ord_le (q : ℕ) (hq : q ∈ x.primeFactors) : x.factorization q ≤ 1 := by
    have qp := (Nat.mem_primeFactors.mp hq).1
    by_contra! bad
    have hd := (qp.pow_dvd_iff_le_factorization hx).2 bad
    by_cases hqC : q ∈ remainingCore
    · exact hsimple q hqC hd
    · have hqL := hlarge q hq hqC
      have q2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
      have q2low := Nat.mul_le_mul hqL hqL
      rw [pow_two] at q2
      omega
  have ord_one (q : ℕ) (hq : q ∈ x.primeFactors) : x.factorization q = 1 := by
    have ⟨qp, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have pos := qp.factorization_pos_of_dvd hx hqdiv
    have := ord_le q hq
    omega
  have he : x = (∏ q ∈ A, q) * ∏ q ∈ B, q := by
    have hp := Nat.prod_primeFactors_pow_factorization hx
    have hprod : ∏ q ∈ x.primeFactors, q ^ x.factorization q = ∏ q ∈ x.primeFactors, q := by
      exact Finset.prod_congr rfl (fun q hq => by rw [ord_one q hq, pow_one])
    rw [hprod] at hp
    have hA : A ⊆ x.primeFactors := Finset.filter_subset _ _
    have hB : x.primeFactors \ A = B := by
      ext q
      simp only [A, B, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    calc
      x = ∏ q ∈ x.primeFactors, q := hp
      _ = (∏ q ∈ A, q) * ∏ q ∈ B, q := by
        rw [← Finset.prod_sdiff hA, hB, mul_comm]
  have card : B.card ≤ 1 := by
    by_contra! bad
    obtain ⟨q, hq, r, hr, ne⟩ := Finset.one_lt_card.mp bad
    obtain ⟨hqp, hqnc⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hrp, hrnc⟩ := Finset.mem_sdiff.mp hr
    have hsub : ({q,r} : Finset ℕ) ⊆ x.primeFactors := by
      simp [Finset.insert_subset_iff, hqp, hrp]
    have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd x)
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
    rw [Finset.prod_pair ne] at hl
    have hh := Nat.mul_le_mul (hlarge q hqp hqnc) (hlarge r hrp hrnc)
    omega
  by_cases empty : B = ∅
  · exact ⟨_, aProd, 1, Or.inl rfl, by simpa [empty] using he⟩
  · have one : B.card = 1 := by
      have up := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨q, eq⟩ := Finset.card_eq_one.mp one
    have hmem : q ∈ B := by simp [eq]
    obtain ⟨hqp, hqnc⟩ := Finset.mem_sdiff.mp hmem
    exact ⟨_, aProd, q, Or.inr ⟨(Nat.mem_primeFactors.mp hqp).1, hlarge q hqp hqnc⟩,
      by simpa [eq] using he⟩


theorem simple_shift_shape {n p : ℕ} {S : Finset ℕ} (good : balance n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (cs : fixedCore ⊆ simple n) (hp : p ∈ simple n) (out : p ∉ fixedCore)
    (low : ∀ q, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ fixedCore)
    (minS : ∀ q ∈ S, 4673 ≤ q) (high : p < 1200000) :
    ∃ k, ∃ a ∈ coreProducts, ∃ b,
      (b = 1 ∨ b.Prime ∧ 2100 ≤ b) ∧ p+1 = 2^k*a*b ∧ a*b ≤ 600000 := by
  let k := (p+1).factorization 2
  let x := (p+1)/2^k
  have nz : p+1 ≠ 0 := by omega
  have hx : x ≠ 0 := (Nat.ordCompl_pos 2 nz).ne'
  have xdvd : x ∣ p+1 := Nat.ordCompl_dvd _ _
  have eq : 2^k*x = p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have clean : ¬ 2 ∣ x := Nat.not_dvd_ordCompl Nat.prime_two nz
  have two : 2 ∣ p+1 := by
    have ap := (mem_simple.mp hp).1.eq_two_or_odd
    have ne := (mem_simple.mp hp).2.2.2.1
    rcases ap with e | h
    · exact (ne e).elim
    · omega
  have kval : 1 ≤ k := Nat.prime_two.factorization_pos_of_dvd nz two
  have xsize : x ≤ 600000 := by
    have hpw : 2^1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) kval
    have hm := Nat.mul_le_mul_right x hpw
    change 2*x ≤ 2^k*x at hm
    omega
  have structureFacts (q : ℕ) (hq : q ∈ x.primeFactors) (hout : q ∉ remainingCore) :
      2100 ≤ q := by
    obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q ≠ 2 := fun e => clean (e ▸ qd)
    have qdv := qd.trans xdvd
    rcases odd_shift_factor good hS hp qp q2 qdv with hm | hm
    · exact (by decide : 2100 ≤ 4673).trans (minS q hm)
    · exact extra_prime_lower hm (fun rhs => hout (only_unspent_core good cs hp out rhs qdv)) low
  have sq (q : ℕ) (hq : q ∈ remainingCore) : ¬ q^2 ∣ x := by
    have subset : remainingCore ⊆ fixedCore := by decide
    intro hd
    exact no_square_simple_shift good hp (cs (subset hq)) (hd.trans xdvd)
  obtain ⟨a, ha, b, hb, ex⟩ := two_part_shape hx xsize structureFacts sq
  exact ⟨k, a, ha, b, hb, by rw [mul_assoc, ← ex, eq],
    ex ▸ xsize⟩

section

variable {n : ℕ} {S : Finset ℕ}
variable (good : balance n)
variable (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
variable (cs : fixedCore ⊆ simple n)
variable (low : ∀ q, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ fixedCore)
variable (repeatGap : ∀ q ∈ S, q = 4673 ∨ q = 65537 ∨ 23330 ≤ q)
variable (no3967 : ¬ 3967 ∣ n)

include repeatGap in
theorem repeated_min : ∀ q ∈ S, 4673 ≤ q := by
  intro q hq
  rcases repeatGap q hq with rfl | rfl | hl <;> omega

include good hS cs low repeatGap no3967

theorem known_small_simple {p : ℕ} (hp : p ∈ simple n) (high : p < 46659) :
    p ∈ known := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hc : p ∈ fixedCore
    · exact Finset.mem_union_left _ hc
    have plow := extra_prime_lower hp hc low
    have pprime := (mem_simple.mp hp).1
    have pm := extra_prime_mod3 good cs hp hc
    have pne : p ≠ 3967 := fun e => no3967 (e ▸ (mem_simple.mp hp).2.1)
    obtain ⟨k, a, ha, b, hb, he, _⟩ :=
      simple_shift_shape good hS cs hp hc low (repeated_min repeatGap) (by omega)
    have bb : b ∣ p+1 := by rw [he]; exact dvd_mul_left _ _
    have haveBase : b ∈ knownBases := by
      rcases hb with rfl | ⟨bp, bl⟩
      · simp [knownBases]
      have bne : b ≠ 2 := by omega
      rcases odd_shift_factor good hS hp bp bne bb with br | bs
      · have b2 : 2*b ≤ p+1 := by
          have ev : 2 ∣ p+1 := by
            rcases pprime.eq_two_or_odd with pe | po <;> omega
          have co := (Nat.coprime_primes Nat.prime_two bp).mpr bne.symm
          exact Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd ev bb)
        rcases repeatGap b br with rfl | rfl | hh
        · simp [knownBases]
        · simp [knownBases]
        · omega
      · have hbb := simple_child_double bs hp bb
        have kbb := ih b (by omega) bs (by omega)
        have cbb : b ∉ fixedCore := by
          intro m
          have lf : b < 2100 := by simp [fixedCore] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          omega
        have hmem := (Finset.mem_union.mp kbb).resolve_left cbb
        have hlist : b ∈ knownExtraList := List.mem_toFinset.mp hmem
        simp [knownBases, hlist]
    exact Finset.mem_union_right _ (known_of_table pprime plow (by omega) pm pne ha haveBase he)

theorem known_of_known_child {p q : ℕ} (hp : p ∈ simple n) (high : p < 1200000)
    (hq : q ∈ simple n) (qknown : q ∈ known) (qd : q ∣ p+1) :
    p ∈ known := by
  by_cases hc : p ∈ fixedCore
  · exact Finset.mem_union_left _ hc
  have plow := extra_prime_lower hp hc low
  have pprime := (mem_simple.mp hp).1
  have pm := extra_prime_mod3 good cs hp hc
  have pne : p ≠ 3967 := fun e => no3967 (e ▸ (mem_simple.mp hp).2.1)
  obtain ⟨k, a, ha, b, hb, he, hlim⟩ :=
    simple_shift_shape good hS cs hp hc low (repeated_min repeatGap) high
  have bb : b ∣ p+1 := by rw [he]; exact dvd_mul_left _ _
  have qp := (mem_simple.mp hq).1
  have qodd := (mem_simple.mp hq).2.2.2.1
  have qprod : q ∣ a*b := by
    rw [he, mul_assoc] at qd
    rcases qp.dvd_mul.mp qd with h | h
    · exact (qodd (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two |>.mp (qp.dvd_of_dvd_pow h))).elim
    · exact h
  have haveBase : b ∈ knownBases := by
    rcases hb with rfl | ⟨bp, bl⟩
    · simp [knownBases]
    rcases qp.dvd_mul.mp qprod with qda | qdb
    · have qm := prime_dvd_core_product qp ha qda
      have ql : 31 ≤ q := by
        simp [remainingCore] at qm
        rcases qm with rfl | rfl | rfl <;> omega
      have a0 : 0 < a := by
        by_contra! z
        have e : a = 0 := by omega
        simp [e] at he
      have al := ql.trans (Nat.le_of_dvd a0 qda)
      have upper : b < 23330 := by
        by_contra! contra
        have hh := Nat.mul_le_mul al contra
        omega
      rcases odd_shift_factor good hS hp bp (by omega) bb with br | bs
      · rcases repeatGap b br with rfl | rfl | hh
        · simp [knownBases]
        · simp [knownBases]
        · omega
      · have bm := known_small_simple good hS cs low repeatGap no3967 bs (by omega)
        have bnot : b ∉ fixedCore := by
          intro bk
          simp [fixedCore] at bk
          rcases bk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have bL : b ∈ knownExtraList := List.mem_toFinset.mp ((Finset.mem_union.mp bm).resolve_left bnot)
        simp [knownBases, bL]
    · have e := (Nat.prime_dvd_prime_iff_eq qp bp).mp qdb
      subst q
      have bnot : b ∉ fixedCore := by
        intro bk
        simp [fixedCore] at bk
        rcases bk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have bL : b ∈ knownExtraList := List.mem_toFinset.mp ((Finset.mem_union.mp qknown).resolve_left bnot)
      simp [knownBases, bL]
  exact Finset.mem_union_right _ (known_of_table pprime plow high pm pne ha haveBase he)

end

end Tail4673

-- Each simple child has at most one supplier, and the supplier is at least twice as large minus one.


namespace Tail4673

def pathAllowance (p : ℕ) : ℚ := 2 / ((p : ℚ) - 1)

theorem pathAllowance_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ pathAllowance p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

theorem inv_le_pathAllowance {p : ℕ} (hp : 2 ≤ p) :
    1 / (p : ℚ) ≤ pathAllowance p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  change 1 / (p : ℚ) ≤ 2 / ((p : ℚ) - 1)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem pathAllowance_step {p q : ℕ} (hq : 2 ≤ q) (h : 2*q ≤ p+1) :
    1 / (q : ℚ) + pathAllowance p ≤ pathAllowance q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℚ) * q ≤ (p : ℚ) + 1 := by exact_mod_cast h
  have hpt : 2 / ((p : ℚ) - 1) ≤ 1 / ((q : ℚ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hqt : 1 / (q : ℚ) ≤ 1 / ((q : ℚ) - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold pathAllowance
  calc
    _ ≤ 1 / ((q : ℚ) - 1) + 1 / ((q : ℚ) - 1) := add_le_add hqt hpt
    _ = _ := by ring

theorem pathAllowance_anti {p q : ℕ} (hq : 2 ≤ q) (h : q ≤ p) :
    pathAllowance p ≤ pathAllowance q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hp' : (q : ℚ) ≤ p := by exact_mod_cast h
  unfold pathAllowance
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem bound_path_sum (P : Finset ℕ) (child : ℕ → ℕ)
    (large : ∀ p ∈ P, 2 ≤ p)
    (growth : ∀ p ∈ P, child p ∈ P → 2 * child p ≤ p + 1)
    (unique : ∀ p ∈ P, ∀ q ∈ P, child p ∈ P → child p = child q → p = q) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ p ∈ P.filter (fun p => child p ∉ P), pathAllowance p := by
  classical
  induction ht : P.card generalizing P with
  | zero =>
    rw [Finset.card_eq_zero.mp ht]
    simp
  | succ k ih =>
    let c := P.min' (Finset.card_pos.mp (by omega))
    have hc : c ∈ P := Finset.min'_mem _ _
    have croot : child c ∉ P := by
      intro bad
      have h := growth c hc bad
      have hy : c ≤ child c := Finset.min'_le _ _ bad
      have hl := large _ bad
      omega
    let R := P.filter fun p => child p ∉ P
    have hcR : c ∈ R := Finset.mem_filter.mpr ⟨hc, croot⟩
    let Q := P.erase c
    have sub : Q ⊆ P := Finset.erase_subset _ _
    have hcard : Q.card = k := by simp [Q, Finset.card_erase_of_mem hc, ht]
    have hsmall := ih Q (fun p hp => large p (sub hp))
      (fun p hp h => growth p (sub hp) (sub h))
      (fun p hp q hq h e => unique p (sub hp) q (sub hq) (sub h) e) hcard
    have hsum : ∑ p ∈ P, (1 : ℚ) / p = (1 : ℚ) / c + ∑ p ∈ Q, (1 : ℚ) / p :=
      (Finset.add_sum_erase _ _ hc).symm
    rw [hsum]
    change _ ≤ ∑ p ∈ R, pathAllowance p
    rw [← Finset.add_sum_erase R _ hcR]
    by_cases hex : ∃ p ∈ P, child p = c
    · obtain ⟨p, hp, he⟩ := hex
      have hpc : p ≠ c := fun eq => by
        subst p
        exact croot (show child c ∈ P by rw [he]; exact hc)
      have hpR : p ∉ R := fun hr => (Finset.mem_filter.mp hr).2 (he.symm ▸ hc)
      have hs : Q.filter (fun q => child q ∉ Q) = insert p (R.erase c) := by
        ext x
        simp only [Q, R, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
        constructor
        · rintro ⟨⟨hxc, hx⟩, hnot⟩
          by_cases e : child x = c
          · exact Or.inl (unique x hx p hp (e.symm ▸ hc) (e.trans he.symm))
          · exact Or.inr ⟨hxc, hx, hnot e⟩
        · rintro (rfl | ⟨hxc, hx, hout⟩)
          · exact ⟨⟨hpc, hp⟩, fun e => (e he).elim⟩
          · exact ⟨⟨hxc, hx⟩, fun _ => hout⟩
      rw [hs, Finset.sum_insert (fun h => hpR (Finset.mem_of_mem_erase h))] at hsmall
      have hd := growth p hp (he.symm ▸ hc)
      rw [he] at hd
      linarith [pathAllowance_step (large c hc) hd]
    · have hs : Q.filter (fun q => child q ∉ Q) = R.erase c := by
        ext x
        simp only [Q, R, Finset.mem_filter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hxc, hx⟩, hnot⟩
          exact ⟨hxc, hx, hnot (fun e => hex ⟨x, hx, e⟩)⟩
        · rintro ⟨hxc, hx, hout⟩
          exact ⟨⟨hxc, hx⟩, fun _ => hout⟩
      rw [hs] at hsmall
      linarith [inv_le_pathAllowance (large c hc)]

end Tail4673

-- The compatible simple primes from the finite window contribute at most 330 parts per million.


namespace Tail4673

def from31 : Finset ℕ := {37633, 63487, 253951, 579451, 602143, 1158841}
def from8191 : Finset ℕ := {16381, 262111, 1048447}
def leftover : Finset ℕ :=
  {8191, 18691, 19423, 131071, 155383, 262147, 507901, 524221, 524287, 1048573, 1196287}

theorem table_31 : knownExtra.filter (fun p => 31 ∣ p+1) = from31 := by decide
theorem table_8191 : knownExtra.filter (fun p => 8191 ∣ p+1) = from8191 := by decide
theorem table_left :
    knownExtra.filter (fun p => ¬ 31 ∣ p+1 ∧ ¬ 8191 ∣ p+1) = leftover := by decide

theorem sum_inv_of_card_le_one {T : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (card : T.card ≤ 1) (floor : ∀ p ∈ T, a ≤ p) :
    ∑ p ∈ T, (1:ℚ)/p ≤ (1:ℚ)/a := by
  have haq : (0:ℚ) < a := by exact_mod_cast ha
  have hcard : (T.card : ℚ) ≤ 1 := by exact_mod_cast card
  calc
    _ ≤ ∑ p ∈ T, (1:ℚ)/a := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le haq (by exact_mod_cast floor p hp)
    _ = (T.card : ℚ) * (1/a) := by simp [nsmul_eq_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcard (show (0:ℚ) ≤ 1/a by positivity)

theorem small_sum_cap {n : ℕ} {S : Finset ℕ} (good : balance n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (no8191 : 8191 ∉ S)
    (cs : fixedCore ⊆ simple n) :
    ∑ p ∈ (simple n).filter (fun p => p ∈ knownExtra), (1:ℚ)/p ≤ 330 / 1000000 := by
  let Q := (simple n).filter (fun p => p ∈ knownExtra)
  let A := Q.filter (fun p => 31 ∣ p+1)
  let D := (Q.filter (fun p => ¬ 31 ∣ p+1)).filter (fun p => 8191 ∣ p+1)
  let E := (Q.filter (fun p => ¬ 31 ∣ p+1)).filter (fun p => ¬ 8191 ∣ p+1)
  have ha : A ⊆ from31 := by
    intro p hp
    rw [← table_31]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have hd : D ⊆ from8191 := by
    intro p hp
    rw [← table_8191]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have he : E ⊆ leftover := by
    intro p hp
    rw [← table_left]
    obtain ⟨u, n8⟩ := Finset.mem_filter.mp hp
    obtain ⟨v, n31⟩ := Finset.mem_filter.mp u
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v).2, n31, n8⟩
  have aCard : A.card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq =>
    unique_simple_supplier good
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      (cs (by decide : 31 ∈ fixedCore))
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  have dMem (p : ℕ) (hp : p ∈ D) : p ∈ simple n :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have dCard : D.card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq => by
    have dv := (Finset.mem_filter.mp hp).2
    have mem := (odd_shift_factor good hS (dMem p hp) (by norm_num : (8191:ℕ).Prime)
      (by decide) dv).resolve_left no8191
    exact unique_simple_supplier good (dMem p hp) (dMem q hq) mem dv (Finset.mem_filter.mp hq).2)
  have dfloor (p : ℕ) (hp : p ∈ D) : 16381 ≤ p := by
    have m := hd hp
    simp [from8191] at m
    rcases m with rfl | rfl | rfl <;> omega
  have dCap := sum_inv_of_card_le_one (by decide : 0 < 16381) dCard dfloor
  have spl : ∑ p ∈ Q, (1:ℚ)/p =
      (∑ p ∈ A, (1:ℚ)/p) + (∑ p ∈ D, (1:ℚ)/p) + ∑ p ∈ E, (1:ℚ)/p := by
    rw [add_assoc]
    rw [Finset.sum_filter_add_sum_filter_not (Q.filter (fun p => ¬ 31 ∣ p+1))
      (fun p => 8191 ∣ p+1)]
    exact (Finset.sum_filter_add_sum_filter_not Q (fun p => 31 ∣ p+1) (fun p => (1:ℚ)/p)).symm
  change ∑ p ∈ Q, (1:ℚ)/p ≤ _
  rw [spl]
  by_cases h37 : 37633 ∈ simple n
  · have h19 : 19423 ∉ simple n := by
      intro h
      have is := unique_simple_supplier good h37 h (cs (by decide : 607 ∈ fixedCore))
        (by decide : 607 ∣ 37633+1) (by decide : 607 ∣ 19423+1)
      omega
    have aCap := sum_inv_of_card_le_one (by decide : 0 < 37633) aCard
      (fun p hp => by
        have m := ha hp
        simp [from31] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have eSub : E ⊆ leftover.erase 19423 := by
      intro p hp
      refine Finset.mem_erase.mpr ⟨?_, he hp⟩
      intro h
      subst p
      exact h19 ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
    have eCap := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℚ)/p) eSub
      (fun _ _ _ => by positivity)
    have eNum : ∑ p ∈ leftover.erase 19423, (1:ℚ)/p ≤ 202/1000000 := by
      norm_num [leftover, Finset.erase_insert, Finset.erase_singleton,
        Finset.sum_insert, Finset.mem_insert, Finset.sum_singleton]
    exact (add_le_add (add_le_add aCap dCap) (eCap.trans eNum)).trans (by norm_num)
  · have aCap := sum_inv_of_card_le_one (by decide : 0 < 63487) aCard
      (fun p hp => by
        have m := ha hp
        simp [from31] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h37 ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).elim
        all_goals omega)
    have eCap := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℚ)/p) he
      (fun _ _ _ => by positivity)
    have eNum : ∑ p ∈ leftover, (1:ℚ)/p ≤ 252526/1000000000 := by
      norm_num [leftover, Finset.sum_insert, Finset.mem_insert, Finset.sum_singleton]
    exact (add_le_add (add_le_add aCap dCap) (eCap.trans eNum)).trans (by norm_num)

end Tail4673

-- The possible roots outside the window are bounded by geometric sums.


namespace Tail4673

theorem geom_finite {T : Finset ℕ} {r : ℚ} (r0 : 0 ≤ r) (r1 : r < 1) {j : ℕ}
    (lo : ∀ i ∈ T, j ≤ i) :
    ∑ i ∈ T, r^i ≤ r^j / (1-r) := by
  let k := T.sup id + 1
  have incl : T ⊆ Finset.Ico j k := by
    intro i hi
    have hi' : i ≤ T.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨lo i hi, by omega⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => pow_nonneg r0 _)).trans
    (geom_sum_Ico_le_of_lt_one r0 r1)

theorem fiber_sum {P : Finset ℕ} {c b : ℕ} (hc : 3 ≤ c) (hb : 2 ≤ b)
    (shape : ∀ p ∈ P, ∃ k, p+1 = c*b^k) :
    ∑ p ∈ P, pathAllowance p ≤ (2 / ((c : ℚ)-2)) / (1 - 1/(b : ℚ)) := by
  classical
  choose index repr using shape
  let f (p : ℕ) : ℕ := if hp : p ∈ P then index p hp else 0
  have eq (p : ℕ) (hp : p ∈ P) : p+1 = c*b^(f p) := by simpa [f, hp] using repr p hp
  have inj : Set.InjOn f (↑P : Set ℕ) := by
    intro p hp q hq e
    have u := eq p hp
    have v := eq q hq
    rw [e] at u
    omega
  have bq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have cq : (3 : ℚ) ≤ c := by exact_mod_cast hc
  have r0 : 0 ≤ (1 : ℚ)/b := by positivity
  have r1 : (1 : ℚ)/b < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have tmp (p : ℕ) (hp : p ∈ P) :
      pathAllowance p ≤ (2 / ((c : ℚ)-2)) * ((1 : ℚ)/b)^(f p) := by
    have ep : (p : ℚ)+1 = (c : ℚ)*(b : ℚ)^(f p) := by exact_mod_cast eq p hp
    have pow_ge : 1 ≤ (b : ℚ)^(f p) := one_le_pow₀ (by linarith)
    have dp : 0 < (p : ℚ)-1 := by
      nlinarith [mul_nonneg (show 0 ≤ (c : ℚ) by linarith) (sub_nonneg.mpr pow_ge)]
    have dc : 0 < ((c : ℚ)-2)*(b : ℚ)^(f p) := mul_pos (by linarith) (by positivity)
    unfold pathAllowance
    rw [div_pow, one_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ dp dc]
    nlinarith
  calc
    _ ≤ ∑ p ∈ P, (2 / ((c : ℚ)-2)) * ((1 : ℚ)/b)^(f p) :=
      Finset.sum_le_sum tmp
    _ = (2 / ((c : ℚ)-2)) * ∑ k ∈ P.image f, ((1 : ℚ)/b)^k := by
      rw [Finset.mul_sum, Finset.sum_image inj]
    _ ≤ _ := by
      have h := geom_finite (T := P.image f) r0 r1 (j := 0) (fun _ _ => Nat.zero_le _)
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ 2/((c : ℚ)-2) from
          div_nonneg (by norm_num) (by linarith))

theorem pow_two_mod_three (k : ℕ) : 2^k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : k % 2 = 0
    · have hs : (k+1)%2 ≠ 0 := by omega
      norm_num [h, hs]
    · have hs : (k+1)%2 = 0 := by omega
      norm_num [h, hs]

theorem pure_repeated_fiber {P : Finset ℕ} {z : ℕ} (hz : 3 ≤ z)
    (shape : ∀ p ∈ P, p%3=1 ∧ ∃ k, 1 ≤ k ∧ p+1 = 2^k*z) :
    ∑ p ∈ P, pathAllowance p ≤ 4 / (3 * ((z : ℚ)-1)) := by
  have hzq : (3 : ℚ) ≤ z := by exact_mod_cast hz
  by_cases z1 : z % 3 = 1
  · have cap := fiber_sum (P := P) (c := 2*z) (b := 4) (by omega) (by decide) (fun p hp => by
      obtain ⟨modp, k, kl, h⟩ := shape p hp
      have hk : k % 2 = 1 := by
        have hm : (p+1)%3=2 := by omega
        rw [h, Nat.mul_mod, pow_two_mod_three, z1] at hm
        split at hm <;> omega
      obtain ⟨i, ei⟩ : ∃ i, k=2*i+1 := ⟨k/2, by omega⟩
      exact ⟨i, by rw [h, ei, pow_succ, pow_mul]; ring⟩)
    refine cap.trans ?_
    push_cast
    norm_num
    field_simp
    <;> ring_nf
    <;> linarith
  · have cap := fiber_sum (P := P) (c := 4*z) (b := 4) (by omega) (by decide) (fun p hp => by
      obtain ⟨modp, k, kl, h⟩ := shape p hp
      have hk : k % 2 = 0 := by
        have hm : (p+1)%3=2 := by omega
        rw [h, Nat.mul_mod, pow_two_mod_three] at hm
        have hmod : z%3=0 ∨ z%3=2 := by omega
        rcases hmod with hm0 | hm2
        · simp [hm0] at hm
        · rw [hm2] at hm
          split at hm <;> omega
      obtain ⟨i, ei⟩ : ∃ i, k=2*(i+1) := ⟨k/2-1, by omega⟩
      exact ⟨i, by rw [h, ei, pow_mul, pow_succ]; ring⟩)
    refine cap.trans ?_
    have cs : (2 : ℚ) * z - 2 ≤ (4 : ℚ)*z-2 := by linarith
    have hc : 0 < (2 : ℚ)*z-2 := by linarith
    have fin := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 2 by norm_num) hc cs
    push_cast at cap
    norm_num at cap
    calc
      _ ≤ (2 / ((4 : ℚ)*z-2)) / (1-1/(4:ℚ)) := by simpa using cap
      _ ≤ (2 / ((2 : ℚ)*z-2)) / (1-1/(4:ℚ)) := div_le_div_of_nonneg_right fin (by norm_num)
      _ = _ := by field_simp; ring

def words (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (S.product (words S k)).image fun x => x.1 :: x.2

def wordWeight (l : List ℕ) : ℚ := (l.map (fun z => 1 / (z : ℚ))).prod

theorem wordWeight_nonneg (l : List ℕ) : 0 ≤ wordWeight l := by
  induction l with
  | nil => simp [wordWeight]
  | cons z l ih => exact mul_nonneg (by positivity) ih

theorem word_mem {S : Finset ℕ} {l : List ℕ} (mem : ∀ z ∈ l, z ∈ S) :
    l ∈ words S l.length := by
  induction l with
  | nil => simp [words]
  | cons x xs ih =>
    apply Finset.mem_image.mpr
    exact ⟨(x,xs), Finset.mem_product.mpr ⟨mem x (by simp), ih (fun z hz => mem z (by simp [hz]))⟩, rfl⟩

theorem word_weight_prod (l : List ℕ) : wordWeight l = 1 / (l.prod : ℚ) := by
  induction l with
  | nil => simp [wordWeight]
  | cons x l ih =>
    change (1 / (x : ℚ)) * wordWeight l = 1 / ((x*l.prod : ℕ) : ℚ)
    rw [ih, Nat.cast_mul, div_mul_div_comm, one_mul]

theorem sum_words (S : Finset ℕ) (k : ℕ) :
    ∑ l ∈ words S k, wordWeight l = (∑ z ∈ S, 1 / (z : ℚ))^k := by
  induction k with
  | zero => simp [words, wordWeight]
  | succ k ih =>
    rw [words, Finset.sum_image (fun a _ b _ h => by cases a; cases b; simpa using h), pow_succ']
    calc
      _ = ∑ x ∈ S, ∑ l ∈ words S k, wordWeight (x :: l) :=
        Finset.sum_product S (words S k) (fun a => wordWeight (a.1 :: a.2))
      _ = ∑ x ∈ S, (1/(x:ℚ)) * (∑ l ∈ words S k, wordWeight l) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        rfl
      _ = _ := by rw [ih, Finset.sum_mul]


set_option maxHeartbeats 600000 in
theorem mixed_allowance {P S : Finset ℕ} (k : ℕ → ℕ) (l : ℕ → List ℕ)
    (hP : ∀ p ∈ P, 5 ≤ p ∧ 1 ≤ k p ∧ 2 ≤ (l p).length ∧
      (∀ z ∈ l p, z ∈ S) ∧ p+1 = 2^(k p)*(l p).prod)
    (hS : ∀ z ∈ S, 4673 ≤ z) (card : S.card ≤ 5) :
    ∑ p ∈ P, pathAllowance p ≤ 4 / 1000000 := by
  let f (p : ℕ) : ℕ × (Σ _ : ℕ, List ℕ) := (k p, ⟨(l p).length, l p⟩)
  let A := Finset.Ico 1 (P.sup k+1)
  let B := Finset.Ico 2 (P.sup (fun p => (l p).length)+1)
  let F := Finset.sigma B (words S)
  let g (x : ℕ × (Σ _ : ℕ, List ℕ)) : ℚ :=
    3 * ((1:ℚ)/2)^x.1 * wordWeight x.2.2
  have hsub : P.image f ⊆ A.product F := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hk, hl, mem, _⟩ := hP p hp
    have hku := Finset.le_sup (f := k) hp
    have hlu := Finset.le_sup (f := fun p => (l p).length) hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hk, by change k p < P.sup k+1; omega⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hl, by change (l p).length < P.sup (fun p => (l p).length)+1; omega⟩, word_mem mem⟩⟩
  have hinj : Set.InjOn f (↑P : Set ℕ) := by
    intro p hp q hq e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun x : ℕ × (Σ _ : ℕ, List ℕ) => x.2.2) e
    change k p = k q at e1
    change l p = l q at e2
    have ep := (hP p hp).2.2.2.2
    have eq := (hP q hq).2.2.2.2
    rw [e1,e2] at ep
    omega
  have hterm (p : ℕ) (hp : p ∈ P) : pathAllowance p ≤ g (f p) := by
    have hq : (5 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1
    have ep : (p : ℚ)+1 = (2:ℚ)^(k p)*((l p).prod : ℚ) := by
      exact_mod_cast (hP p hp).2.2.2.2
    change pathAllowance p ≤ 3 * ((1:ℚ)/2)^(k p) * wordWeight (l p)
    rw [word_weight_prod, div_pow, one_pow]
    have ee : 3 * (1 / (2:ℚ)^k p) * (1 / ((l p).prod : ℚ)) =
        3 / ((2:ℚ)^(k p)*((l p).prod : ℚ)) := by
      simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    rw [ee, ← ep]
    unfold pathAllowance
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  let r : ℚ := ∑ z ∈ S, 1/(z:ℚ)
  have r0 : 0 ≤ r := Finset.sum_nonneg (fun p _ => by positivity)
  have rcap : r ≤ 5/4673 := by
    have c : (S.card : ℚ) ≤ 5 := by exact_mod_cast card
    calc
      r ≤ ∑ z ∈ S, (1:ℚ)/4673 := Finset.sum_le_sum fun z hz => by
        have h : (4673 : ℚ) ≤ z := by exact_mod_cast hS z hz
        exact one_div_le_one_div_of_le (by norm_num) h
      _ = (S.card : ℚ)/4673 := by simp [div_eq_mul_inv]
      _ ≤ _ := by linarith
  have r1 : r < 1 := by linarith
  have aCap : ∑ i ∈ A, ((1:ℚ)/2)^i ≤ 1 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := P.sup k+1)
      (show (0:ℚ) ≤ 1/2 by norm_num) (show (1:ℚ)/2 < 1 by norm_num)
    norm_num at h
    exact h
  have bCap : ∑ x ∈ F, wordWeight x.2 ≤ (5/4673 : ℚ)^2 / (1-5/4673) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 2)
      (n := P.sup (fun p => (l p).length)+1) r0 r1
    dsimp [F]
    rw [Finset.sum_sigma]
    simp_rw [sum_words]
    refine h.trans ?_
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ r0 rcap 2)
      (by linarith) (by linarith)
  have hG : 0 ≤ ∑ x ∈ F, wordWeight x.2 := Finset.sum_nonneg fun _ _ => wordWeight_nonneg _
  calc
    _ ≤ ∑ p ∈ P, g (f p) := Finset.sum_le_sum hterm
    _ = ∑ x ∈ P.image f, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ A.product F, g x := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ => mul_nonneg (by positivity) (wordWeight_nonneg _)
    _ = 3*(∑ i ∈ A, ((1:ℚ)/2)^i)*(∑ x ∈ F, wordWeight x.2) := by
      calc
        _ = ∑ i ∈ A, ∑ x ∈ F, g (i,x) := Finset.sum_product A F g
        _ = ∑ i ∈ A, (3 * ((1:ℚ)/2)^i) * ∑ x ∈ F, wordWeight x.2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = (∑ i ∈ A, (3 * ((1:ℚ)/2)^i)) * ∑ x ∈ F, wordWeight x.2 :=
          (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [Finset.mul_sum A _ (3:ℚ)]
    _ ≤ 3 * 1 * ((5/4673 : ℚ)^2 / (1-5/4673)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left aCap (by norm_num)) bCap hG (by norm_num)
    _ ≤ _ := by norm_num

end Tail4673

-- The third binary seed reduces the budget for all other repeated primes.


namespace Tail4673

def beyondSeeds (S : Finset ℕ) := (S.erase 4673).erase 65537

theorem beyond_seeds_allowance {S : Finset ℕ} {w : ℕ}
    (h4673 : 4673 ∈ S) (h65537 : 65537 ∈ S) (hw : w ∈ S) (wlo : 262144 ≤ w)
    (card : S.card ≤ 5) (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : ∏ p ∈ S, weight S.card p ≤ 2101/2097) :
    ∑ z ∈ beyondSeeds S, 4 / (3 * ((z : ℚ)-1)) ≤ 64/1000000 := by
  let T := beyondSeeds S
  let U := T.erase w
  have ht : w ∈ T := by simp [T, beyondSeeds, hw, show w ≠ 4673 by omega, show w ≠ 65537 by omega]
  have tc : T.card = S.card - 2 := by
    have hf : 65537 ∈ S.erase 4673 := by simp [h65537]
    simp [T, beyondSeeds, Finset.card_erase_of_mem hf, Finset.card_erase_of_mem h4673, Nat.sub_sub]
  have uc : U.card = S.card-3 := by
    simp [U, Finset.card_erase_of_mem ht, tc, Nat.sub_sub]
  have c3 : 3 ≤ S.card := by
    have h := Finset.card_pos.mpr ⟨w, ht⟩
    omega
  have wcap : 4 / (3 * ((w : ℚ)-1)) ≤ 6/1000000 := by
    have hq : (262144 : ℚ) ≤ w := by exact_mod_cast wlo
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ucap : ∑ z ∈ U, 4 / (3 * ((z : ℚ)-1)) ≤ 58/1000000 := by
    by_cases c4 : S.card ≤ 4
    · have u1 : U.card ≤ 1 := by omega
      have uq : (U.card : ℚ) ≤ 1 := by exact_mod_cast u1
      have term (z : ℕ) (hz : z ∈ U) : 4 / (3 * ((z : ℚ)-1)) ≤ 58/1000000 := by
        have h4 : 4 ≤ S.card := by
          have h := Finset.card_pos.mpr ⟨z, hz⟩
          omega
        obtain ⟨_, zt⟩ := Finset.mem_erase.mp hz
        obtain ⟨neF, zr⟩ := Finset.mem_erase.mp zt
        obtain ⟨ne, zs⟩ := Finset.mem_erase.mp zr
        have q := (extra_prime_floor h4673 h65537 zs ne neF size budget).2.1 h4
        have qq : (23330 : ℚ) ≤ z := by exact_mod_cast q
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc
        _ ≤ ∑ _ ∈ U, (58/1000000 : ℚ) := Finset.sum_le_sum term
        _ = (U.card : ℚ) * (58/1000000) := by simp [nsmul_eq_mul]
        _ ≤ _ := by linarith
    · have u2 : U.card ≤ 2 := by omega
      have uq : (U.card : ℚ) ≤ 2 := by exact_mod_cast u2
      have term (z : ℕ) (hz : z ∈ U) : 4 / (3 * ((z : ℚ)-1)) ≤ 29/1000000 := by
        obtain ⟨_, zt⟩ := Finset.mem_erase.mp hz
        obtain ⟨neF, zr⟩ := Finset.mem_erase.mp zt
        obtain ⟨ne, zs⟩ := Finset.mem_erase.mp zr
        have q := (extra_prime_floor h4673 h65537 zs ne neF size budget).2.2 (by omega)
        have qq : (113425 : ℚ) ≤ z := by exact_mod_cast q
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc
        _ ≤ ∑ _ ∈ U, (29/1000000 : ℚ) := Finset.sum_le_sum term
        _ = (U.card : ℚ) * (29/1000000) := by simp [nsmul_eq_mul]
        _ ≤ _ := by linarith
  change ∑ z ∈ T, 4 / (3 * ((z : ℚ)-1)) ≤ _
  rw [← Finset.add_sum_erase T _ ht]
  exact (add_le_add wcap ucap).trans (by norm_num)

def oddPart (p : ℕ) : ℕ := (p+1) / 2^(p+1).factorization 2

def rootCap (z : ℕ) : ℚ :=
  if z=1 ∨ z=4673 ∨ z=65537 then 2/1000000 else 4/(3*((z:ℚ)-1))

theorem high_pure_roots {P : Finset ℕ} {z : ℕ} (zcase : z=1 ∨ z=4673 ∨ z=65537)
    (shape : ∀ p ∈ P, 1200000 ≤ p ∧ ∃ k, p+1 = 2^k*z) :
    ∑ p ∈ P, pathAllowance p ≤ 2/1000000 := by
  have bound (j : ℕ) (hc : 3 ≤ 2^j*z)
      (small : ∀ k < j, (2:ℕ)^k*z ≤ 1200000)
      (hcq : (2:ℚ) / (((2^j*z : ℕ):ℚ)-2) / (1-1/(2:ℚ)) ≤ 2/1000000) :
      ∑ p ∈ P, pathAllowance p ≤ 2/1000000 := by
    refine (fiber_sum hc (by decide : 2 ≤ 2) (P := P) (fun p hp => ?_)).trans hcq
    obtain ⟨hl, k, he⟩ := shape p hp
    have jle : j ≤ k := by by_contra! hk; have := small k hk; omega
    exact ⟨k-j, by rw [he, mul_assoc, mul_comm z, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' jle]⟩
  rcases zcase with rfl | rfl | rfl
  · apply bound 21 (by decide) _ (by norm_num)
    intro k hk
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show k ≤ 20 by omega)
    norm_num at h ⊢
    omega
  · apply bound 9 (by decide) _ (by norm_num)
    intro k hk
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show k ≤ 8 by omega)
    norm_num at h
    omega
  · apply bound 5 (by decide) _ (by norm_num)
    intro k hk
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show k ≤ 4 by omega)
    norm_num at h
    omega

theorem root_sum_cap {n : ℕ} {R S : Finset ℕ}
    (hs : ∀ z ∈ S, 4673 ≤ z) (hc : S.card ≤ 5)
    (h4673 : 4673 ∈ S) (h65537 : 65537 ∈ S)
    (pay : ∑ z ∈ beyondSeeds S, 4/(3*((z:ℚ)-1)) ≤ 64/1000000)
    (hR : ∀ p ∈ R, p ∈ simple n ∧ p ∉ known ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S) :
    ∑ p ∈ R, pathAllowance p ≤ 74/1000000 := by
  let K := R.filter (fun p => ((oddPart p).primeFactorsList).length ≤ 1)
  let M := R.filter (fun p => ¬ ((oddPart p).primeFactorsList).length ≤ 1)
  have shape (p : ℕ) (hp : p ∈ R) : 1 ≤ (p+1).factorization 2 ∧
      p+1 = 2 ^ (p+1).factorization 2 * oddPart p ∧
      (∀ q ∈ (oddPart p).primeFactorsList, q ∈ S) ∧ oddPart p ≠ 0 := by
    have nz : p+1 ≠ 0 := by omega
    obtain ⟨hsp, _, _, _, _, hR⟩ := hR p hp
    have two : 2 ∣ p+1 := by
      obtain ⟨hprime, _, _, hone, _⟩ := mem_simple.mp hsp
      rcases hprime.eq_two_or_odd with h | h
      · exact (hone h).elim
      · omega
    refine ⟨Nat.prime_two.factorization_pos_of_dvd nz two,
      (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm, ?_, (Nat.ordCompl_pos 2 nz).ne'⟩
    intro q hq
    have hdiv := Nat.dvd_of_mem_primeFactorsList hq
    have odd : q ≠ 2 := fun e => by
      subst q
      exact (Nat.not_dvd_ordCompl Nat.prime_two nz) hdiv
    exact hR q (Nat.prime_of_mem_primeFactorsList hq) odd
      (hdiv.trans (Nat.ordCompl_dvd (p+1) 2))
  have mixed : ∑ p ∈ M, pathAllowance p ≤ 4/1000000 := by
    apply mixed_allowance (fun p => (p+1).factorization 2) (fun p => (oddPart p).primeFactorsList) _ hs hc
    intro p hp
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hk, he, hl', nz⟩ := shape p hr
    refine ⟨by have := (hR p hr).2.2.1; omega, hk, by omega, hl', ?_⟩
    rw [Nat.prod_primeFactorsList nz]
    exact he
  have Kmap : ∀ p ∈ K, oddPart p ∈ insert 1 S := by
    intro p hp
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hL, nz⟩ := shape p hr
    have eq := Nat.prod_primeFactorsList nz
    cases h : (oddPart p).primeFactorsList with
    | nil =>
      rw [h] at eq
      simp [← eq]
    | cons z zs =>
      rw [h] at hl eq hL
      have e : zs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst zs
      have eq' : oddPart p = z := by simpa using eq.symm
      exact Finset.mem_insert_of_mem (eq' ▸ hL z (by simp))
  have fibers (z : ℕ) (hz : z ∈ insert 1 S) :
      ∑ p ∈ K.filter (fun p => oddPart p = z), pathAllowance p ≤ rootCap z := by
    let T := K.filter (fun p => oddPart p = z)
    have ht (p : ℕ) (hp : p ∈ T) : p ∈ R ∧ p+1 = 2^(p+1).factorization 2*z := by
      obtain ⟨hk, he⟩ := Finset.mem_filter.mp hp
      have hr := (Finset.mem_filter.mp hk).1
      exact ⟨hr, by rw [← he]; exact (shape p hr).2.1⟩
    by_cases zcase : z=1 ∨ z=4673 ∨ z=65537
    · rw [rootCap, if_pos zcase]
      apply high_pure_roots zcase
      intro p hp
      obtain ⟨hr, hrp⟩ := ht p hp
      refine ⟨?_, _, hrp⟩
      by_contra! bad
      obtain ⟨ps, pn, pl, p3, pe, _⟩ := hR p hr
      have hbase : z ∈ knownBases := by
        rcases zcase with rfl | rfl | rfl <;> simp [knownBases]
      have eq : p+1 = 2^(p+1).factorization 2*1*z := by simpa using hrp
      exact pn (Finset.mem_union_right _ (known_of_table (mem_simple.mp ps).1 pl bad p3 pe
        (by simp [coreProducts]) hbase eq))
    · rw [rootCap, if_neg zcase]
      have zS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left (fun h => zcase (Or.inl h))
      apply pure_repeated_fiber (by have := hs z zS; omega)
      intro p hp
      obtain ⟨hr, hrp⟩ := ht p hp
      exact ⟨(hR p hr).2.2.2.1, _, (shape p hr).1, hrp⟩
  have hsums := Finset.sum_fiberwise_of_maps_to Kmap (f := pathAllowance)
  have kh : ∑ p ∈ K, pathAllowance p ≤ ∑ z ∈ insert 1 S, rootCap z := by
    rw [← hsums]
    exact Finset.sum_le_sum fibers
  have no1 : 1 ∉ S := fun h => by have := hs 1 h; omega
  have no4673 : 4673 ∉ beyondSeeds S := by simp [beyondSeeds]
  have no65537 : 65537 ∉ beyondSeeds S := by simp [beyondSeeds]
  have no1' : 1 ∉ insert 4673 (insert 65537 (beyondSeeds S)) := by
    simp [beyondSeeds, no1]
  have eq : S = insert 4673 (insert 65537 (beyondSeeds S)) := by
    ext z
    simp only [beyondSeeds, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hz
      by_cases h : z=4673
      · exact Or.inl h
      by_cases h' : z=65537
      · exact Or.inr (Or.inl h')
      exact Or.inr (Or.inr ⟨h', h, hz⟩)
    · rintro (rfl | rfl | ⟨_, _, hz⟩)
      · exact h4673
      · exact h65537
      · exact hz
  have kt : ∑ z ∈ insert 1 S, rootCap z ≤ 70/1000000 := by
    nth_rw 1 [eq]
    rw [Finset.sum_insert no1', Finset.sum_insert (by simp [no4673] : 4673 ∉ insert 65537 (beyondSeeds S)),
      Finset.sum_insert no65537]
    have ec : ∑ z ∈ beyondSeeds S, rootCap z =
        ∑ z ∈ beyondSeeds S, 4/(3*((z:ℚ)-1)) := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨nF, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨n4, hz⟩ := Finset.mem_erase.mp hz
      have n1 : z ≠ 1 := fun h => no1 (h ▸ hz)
      simp [rootCap, n1, n4, nF]
    rw [ec]
    norm_num [rootCap]
    linarith
  have split := Finset.sum_filter_add_sum_filter_not R
    (fun p => ((oddPart p).primeFactorsList).length ≤ 1) pathAllowance
  change (∑ p ∈ K, pathAllowance p) + (∑ p ∈ M, pathAllowance p) = _ at split
  rw [← split]
  exact (add_le_add (kh.trans kt) mixed).trans (by norm_num)

end Tail4673

-- The resulting upper bound on the full unitary-divisor ratio is strictly below two.


namespace Tail4673

theorem simple_extra_sum_cap {n : ℕ} {S : Finset ℕ} (good : balance n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (cs : fixedCore ⊆ simple n)
    (low : ∀ q, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ fixedCore)
    (repeatGap : ∀ q ∈ S, q=4673 ∨ q=65537 ∨ 23330 ≤ q)
    (no3967 : ¬3967 ∣ n)
    (h4673 : 4673 ∈ S) (h65537 : 65537 ∈ S) (hc : S.card ≤ 5)
    (pay : ∑ z ∈ beyondSeeds S, 4/(3*((z:ℚ)-1)) ≤ 64/1000000) :
    ∑ p ∈ simple n \ fixedCore, (1:ℚ)/p ≤ 443/1000000 := by
  classical
  have no8191 : 8191 ∉ S := fun h => by
    rcases repeatGap 8191 h with e | e | e <;> omega
  have small := small_sum_cap good hS no8191 cs
  let Q := (simple n).filter (fun p => p ∉ known)
  let child (p : ℕ) : ℕ := if h : ∃ q ∈ simple n, q ∣ p+1 then Classical.choose h else 0
  have chmem (p : ℕ) (h : ∃ q ∈ simple n, q ∣ p+1) :
      child p ∈ simple n ∧ child p ∣ p+1 := by simpa [child, h] using Classical.choose_spec h
  have childDvd (p : ℕ) (h : child p ∈ simple n) : child p ∣ p+1 := by
    by_cases e : ∃ q ∈ simple n, q ∣ p+1
    · exact (chmem p e).2
    · have hh : (0:ℕ) ∈ simple n := by simpa [child,e] using h
      exact (Nat.not_prime_zero (mem_simple.mp hh).1).elim
  have lowQ (p : ℕ) (hp : p ∈ Q) : 2100 ≤ p := by
    obtain ⟨ps, pn⟩ := Finset.mem_filter.mp hp
    exact extra_prime_lower ps (fun h => pn (Finset.mem_union_left _ h)) low
  have qSub : Q ⊆ simple n := Finset.filter_subset _ _
  have uniq (p q : ℕ) (hp : p ∈ Q) (hq : q ∈ Q) (hs : child p ∈ simple n)
      (he : child p = child q) : p = q := by
    exact unique_simple_supplier good (qSub hp) (qSub hq) hs (childDvd p hs)
      (he.symm ▸ childDvd q (he ▸ hs))
  have qCap := bound_path_sum Q child (fun p hp => (by decide : 2 ≤ 2100).trans (lowQ p hp))
      (fun p hp hch => simple_child_double (qSub hch) (qSub hp) (childDvd p (qSub hch)))
      (fun p hp q hq hc he => uniq p q hp hq (qSub hc) he)
  let R := Q.filter (fun p => child p ∉ Q)
  let H := R.filter (fun p => child p ∈ simple n)
  let L := R.filter (fun p => child p ∉ simple n)
  have hrSub : R ⊆ Q := Finset.filter_subset _ _
  have hshape (p : ℕ) (hp : p ∈ H) : 1200000 ≤ p ∧ child p ∈ remainingCore ∪ knownExtra := by
    obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hout⟩ := Finset.mem_filter.mp hr
    have hk : child p ∈ known := by
      by_contra hn
      exact hout (Finset.mem_filter.mpr ⟨hs, hn⟩)
    have pd := childDvd p hs
    have hlt : 1200000 ≤ p := by
      by_contra! hh
      exact (Finset.mem_filter.mp hq).2
        (known_of_known_child good hS cs low repeatGap no3967 (qSub hq) hh hs hk pd)
    refine ⟨hlt, ?_⟩
    rcases Finset.mem_union.mp hk with c | e
    · exact Finset.mem_union_left _ (only_unspent_core good cs (qSub hq)
        (fun h => (Finset.mem_filter.mp hq).2 (Finset.mem_union_left _ h)) c pd)
    · exact Finset.mem_union_right _ e
  have hCard : H.card ≤ 23 := by
    have h := Finset.card_le_card_of_injOn child
      (t := remainingCore ∪ knownExtra) (s := H)
      (fun p hp => (hshape p hp).2)
      (fun p hp q hq he =>
        uniq p q (hrSub (Finset.mem_filter.mp hp).1) (hrSub (Finset.mem_filter.mp hq).1)
          (Finset.mem_filter.mp hp).2 he)
    exact h.trans (by decide)
  have hbound : ∑ p ∈ H, pathAllowance p ≤ 39/1000000 := by
    have hcardq : (H.card : ℚ) ≤ 23 := by exact_mod_cast hCard
    calc
      _ ≤ ∑ _ ∈ H, pathAllowance 1200000 := Finset.sum_le_sum
        (fun p hp => pathAllowance_anti (by decide) (hshape p hp).1)
      _ = (H.card : ℚ) * pathAllowance 1200000 := by simp [nsmul_eq_mul]
      _ ≤ _ := by norm_num [pathAllowance]; linarith
  have lbound : ∑ p ∈ L, pathAllowance p ≤ 74/1000000 := by
    apply root_sum_cap (n := n) (repeated_min repeatGap) hc h4673 h65537 pay
    intro p hp
    obtain ⟨hr, hchild⟩ := Finset.mem_filter.mp hp
    have hq := hrSub hr
    obtain ⟨ps, pn⟩ := Finset.mem_filter.mp hq
    have out : p ∉ fixedCore := fun h => pn (Finset.mem_union_left _ h)
    have pe : p ≠ 3967 := fun e => no3967 (e ▸ (mem_simple.mp ps).2.1)
    refine ⟨ps, pn, lowQ p hq, extra_prime_mod3 good cs ps out, pe, ?_⟩
    intro q qp qo qd
    rcases odd_shift_factor good hS ps qp qo qd with qm | qs
    · exact qm
    · exact (hchild (chmem p ⟨q, qs, qd⟩).1).elim
  have hsum := Finset.sum_filter_add_sum_filter_not R (fun p => child p ∈ simple n) pathAllowance
  change (∑ p ∈ H, pathAllowance p) + ∑ p ∈ L, pathAllowance p = _ at hsum
  have offcap : ∑ p ∈ Q, (1:ℚ)/p ≤ 113/1000000 := by
    change _ ≤ ∑ p ∈ R, pathAllowance p at qCap
    rw [← hsum] at qCap
    exact qCap.trans ((add_le_add hbound lbound).trans (by norm_num))
  let P := simple n \ fixedCore
  let K := P.filter (fun p => p ∈ known)
  have kd : K ⊆ (simple n).filter (fun p => p ∈ knownExtra) := by
    intro p hp
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hm
    exact Finset.mem_filter.mpr ⟨hs, (Finset.mem_union.mp hk).resolve_left hn⟩
  have knownCap := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℚ)/p)
    kd (fun _ _ _ => by positivity)).trans small
  have eq : P.filter (fun p => p ∉ known) = Q := by
    ext p
    simp only [P, Q, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1, fun h' => h.2 (Finset.mem_union_left _ h')⟩,h.2⟩
  change ∑ p ∈ P, (1:ℚ)/p ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ∈ known), eq]
  exact (add_le_add knownCap offcap).trans (by norm_num)

theorem prod_one_add_bound {T : Finset ℕ} {f : ℕ → ℚ} (nn : ∀ i ∈ T, 0 ≤ f i)
    {a : ℚ} (hs : ∑ i ∈ T, f i ≤ a) (ha : a < 1) :
    ∏ i ∈ T, (1+f i) ≤ 1/(1-a) := by
  have aux : (∏ i ∈ T, (1+f i)) * (1-∑ i ∈ T, f i) ≤ 1 := by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons i T hi ih =>
      have nz : 0 ≤ f i := nn i (by simp)
      have tn : ∀ j ∈ T, 0 ≤ f j := fun j hj => nn j (by simp [hj])
      have s0 := Finset.sum_nonneg tn
      have z := Finset.prod_nonneg (f := fun j => 1+f j)
        (s := T) (fun j hj => by linarith [tn j hj])
      have sl : ∑ j ∈ T, f j ≤ a := by
        rw [Finset.sum_cons] at hs
        linarith
      have ih' := ih tn sl
      rw [Finset.prod_cons, Finset.sum_cons]
      calc
        _ = (∏ j ∈ T, (1+f j)) * ((1+f i)*(1-(f i+∑ j ∈ T, f j))) := by ring
        _ ≤ (∏ j ∈ T, (1+f j)) * (1-∑ j ∈ T, f j) := by
          apply mul_le_mul_of_nonneg_left _ z
          nlinarith [mul_nonneg nz s0, mul_nonneg nz nz]
        _ ≤ _ := ih'
  have z := Finset.prod_nonneg (f := fun j => 1+f j)
    (s := T) (fun j hj => by linarith [nn j hj])
  apply (le_div_iff₀ (by linarith)).2
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-a ≤ 1-∑ j ∈ T, f j) z).trans aux

def abundance (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p

theorem abundance_bound {n : ℕ} {S : Finset ℕ} (good : balance n) (nz : n ≠ 0)
    (htwo : 2 ∣ n) (m : 80 ≤ n.factorization 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (minS : ∀ z ∈ S, 4673 ≤ z) (core : fixedCore ⊆ simple n) (card : S.card ≤ 5)
    (simpleSum : ∑ p ∈ simple n \ fixedCore, (1:ℚ)/p ≤ 443/1000000) : False := by
  have qz : (n:ℚ) ≠ 0 := by exact_mod_cast nz
  have full : ∏ p ∈ n.primeFactors, abundance n p = 2 := by
    have num : ∏ p ∈ n.primeFactors, (shifted n p : ℚ) = (2:ℚ)*n := by exact_mod_cast good
    have den : ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p = n := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization nz).symm
    calc
      _ = ∏ p ∈ n.primeFactors, (shifted n p : ℚ)/((p:ℚ)^n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
        simp [shifted, abundance, add_div, pow_ne_zero _ p0, add_comm]
      _ = _ := by rw [Finset.prod_div_distrib, num, den, mul_div_cancel_right₀ _ qz]
  have repeatedIn (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors := by
    obtain ⟨prime, _, hd⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, nz⟩
  have primes : n.primeFactors = insert 2 (S ∪ simple n) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · intro h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
      by_cases eq : p=2
      · exact Or.inl eq
      by_cases hs : p ∈ S
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr (mem_simple_of_not_repeated nz hp eq hd hS hs))
    · rintro (rfl | hp | hp)
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, nz⟩
      · exact repeatedIn p hp
      · exact mem_primes_of_mem_simple hp
  have n2 : 2 ∉ S ∪ simple n := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact ((hS _).mp h).2.1 rfl
    · exact (mem_simple.mp h).2.2.2.1 rfl
  have disj : Disjoint S (simple n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    have hd := ((hS p).mp hp).2.2
    have nn := (mem_simple.mp hs).2.2.2.2
    have hl := ((mem_simple.mp hs).1.pow_dvd_iff_le_factorization nz).mp hd
    omega
  let P := simple n \ fixedCore
  have coreval : ∏ p ∈ fixedCore, abundance n p = 8388608/4196191 := by
    have eq : ∏ p ∈ fixedCore, abundance n p = ∏ p ∈ fixedCore, (1+1/(p:ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [abundance, (mem_simple.mp (core hp)).2.2.2.2]
    rw [eq]
    norm_num [fixedCore, Finset.prod_insert, Finset.mem_insert, Finset.prod_singleton]
  have pval : ∏ p ∈ P, abundance n p ≤ 1/(1-443/1000000) := by
    have ep : ∏ p ∈ P, abundance n p = ∏ p ∈ P, (1+1/(p:ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [abundance, (mem_simple.mp (Finset.mem_sdiff.mp hp).1).2.2.2.2]
    rw [ep]
    exact prod_one_add_bound (fun p _ => by positivity) simpleSum (by norm_num)
  have twoVal : abundance n 2 ≤ 1+1/1000000 := by
    have hpow : (2:ℚ)^24 ≤ (2:ℚ)^n.factorization 2 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by positivity) hpow
    have hn : (1:ℚ)/(2:ℚ)^24 ≤ 1/1000000 := by norm_num
    change 1 + 1/(2:ℚ)^n.factorization 2 ≤ _
    exact add_le_add le_rfl (h.trans hn)
  have sVal : ∏ p ∈ S, abundance n p ≤ 1+1/1000000 := by
    have step (p : ℕ) (hp : p ∈ S) : abundance n p ≤ 1+1/(4673:ℚ)^2 := by
      have e := (((hS p).mp hp).1.pow_dvd_iff_le_factorization nz).mp ((hS p).mp hp).2.2
      have hq : (4673:ℚ) ≤ p := by exact_mod_cast minS p hp
      have hpw : (4673:ℚ)^2 ≤ (p:ℚ)^n.factorization p :=
        (pow_le_pow_left₀ (by norm_num) hq 2).trans (pow_le_pow_right₀ (by linarith) e)
      have h := one_div_le_one_div_of_le (by positivity) hpw
      unfold abundance
      linarith
    calc
      _ ≤ ∏ p ∈ S, (1+1/(4673:ℚ)^2) := Finset.prod_le_prod (fun p _ => by unfold abundance; positivity) step
      _ = (1+1/(4673:ℚ)^2)^S.card := by rw [Finset.prod_const]
      _ ≤ (1+1/(4673:ℚ)^2)^5 := pow_le_pow_right₀ (by norm_num) card
      _ ≤ _ := by norm_num
  have pn : 0 ≤ ∏ p ∈ P, abundance n p :=
    Finset.prod_nonneg fun p _ => by unfold abundance; positivity
  have sn : 0 ≤ ∏ p ∈ S, abundance n p :=
    Finset.prod_nonneg fun p _ => by unfold abundance; positivity
  rw [primes, Finset.prod_insert n2, Finset.prod_union disj, ← Finset.prod_sdiff core] at full
  change abundance n 2 * ((∏ p ∈ S, abundance n p) *
    ((∏ p ∈ P, abundance n p) * (∏ p ∈ fixedCore, abundance n p))) = 2 at full
  rw [coreval] at full
  have hmul := mul_le_mul twoVal
    (mul_le_mul sVal (mul_le_mul_of_nonneg_right pval (by norm_num : (0:ℚ) ≤ 8388608/4196191))
      (mul_nonneg pn (by norm_num)) (by norm_num))
    (mul_nonneg sn (mul_nonneg pn (by norm_num))) (by norm_num)
  rw [full] at hmul
  norm_num at hmul

end Tail4673

-- A prime divisor of the Cunningham divisor has the required size and residue.

namespace Tail4673

def cunninghamDivisor : ℕ :=
  789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993

theorem cunningham_dvd : cunninghamDivisor ∣ 2^1168+1 := by
  refine ⟨5076671963087786673216192743258191505159947342326626902748179073275979739038314933397102337380256946445789422125128782718379456517115609476204728555867215610872692052991334121724982259083099261123897178056769448948469097057769620974895216801835512449, ?_⟩
  rw [show (1168 : ℕ) = 256*4+144 by decide, pow_add, pow_mul]
  norm_num [cunninghamDivisor]

theorem force_order73 {q : ℕ} (hq : q.Prime) (hd : q ∣ cunninghamDivisor) :
    73 ∣ q-1 := by
  have d := hd.trans cunningham_dvd
  letI : Fact q.Prime := ⟨hq⟩
  let t : ZMod q := -((2 : ZMod q)^16)
  have zero : (2 : ZMod q)^1168+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^1168+1) q).2 d
  have neg : (2 : ZMod q)^1168 = -1 := eq_neg_of_add_eq_zero_left zero
  have hpw : t^73 = 1 := by
    calc
      _ = -((2 : ZMod q)^1168) := by
        dsimp [t]
        rw [neg_pow, ← pow_mul, show 16*73 = 1168 by decide]
        norm_num
      _ = _ := by rw [neg, neg_neg]
  have tn : t ≠ 1 := by
    intro eq
    have hval : (2 : ZMod q)^16 + 1 = 0 := by
      change -((2 : ZMod q)^16) = 1 at eq
      exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp eq)
    have hdiv := (ZMod.natCast_eq_zero_iff (2^16+1) q).1 (by exact_mod_cast hval)
    have gc : Nat.gcd cunninghamDivisor (2^16+1) = 1 := by decide
    have divg := Nat.dvd_gcd hd hdiv
    rw [gc] at divg
    exact hq.not_dvd_one divg
  have t0 : t ≠ 0 := by intro h; simp [h] at hpw
  letI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  rw [← orderOf_eq_prime hpw tn]
  exact ZMod.orderOf_dvd_card_sub_one t0

set_option maxRecDepth 3000 in
theorem binary_seed
    (existsMod : ∀ N : ℕ, N%3=2 → ∃ q, q.Prime ∧ q ∣ N ∧ q%3=2)
    (orderMod : ∀ {q a : ℕ}, q.Prime → q ≠ 2 → q ∣ 2^a+1 → a%32=16 → 32 ∣ q-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^1168+1 ∧ q%3=2 ∧ 262144 ≤ q := by
  obtain ⟨q, hq, hd, hm⟩ := existsMod cunninghamDivisor (by decide)
  have d := hd.trans cunningham_dvd
  have qne : q ≠ 2 := fun h => (show ¬2 ∣ cunninghamDivisor by decide) (h ▸ hd)
  have q2 := hq.two_le
  refine ⟨q, hq, d, hm, ?_⟩
  by_contra! small
  have order32 := orderMod hq qne d (by decide : 1168%32=16)
  have order73 := force_order73 hq hd
  have both : 2336 ∣ q-1 :=
    (show Nat.Coprime 32 73 by decide).mul_dvd_of_dvd_of_dvd order32 order73
  obtain ⟨k, hk⟩ := both
  have repr : q=7008*(k/3)+4673 := by
    clear * - hk q2 hm
    omega
  have sieve : (List.range 37).all (fun j => cunninghamDivisor % (7008*j+4673) != 0) = true := by decide
  have j : k/3 < 37 := by clear * - repr small; omega
  have hit := List.all_eq_true.mp sieve (k/3) (List.mem_range.mpr j)
  rw [← repr] at hit
  simpa [Nat.mod_eq_zero_of_dvd hd] using hit

end Tail4673

-- The third repeated prime gives the remaining bounds and the contradiction.


namespace Tail4673

theorem three_le_of_distinct {S : Finset ℕ} {p q r : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (npq : p ≠ q) (npr : p ≠ r) (nqr : q ≠ r) : 3 ≤ S.card := by
  have sub : ({p,q,r} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hq, hr]
  have eq : ({p,q,r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [nqr]
    · simp [npq,npr]
  exact eq ▸ Finset.card_le_card sub

theorem four_le_of_distinct {S : Finset ℕ} {p q r s : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (npq : p ≠ q) (npr : p ≠ r) (nps : p ≠ s) (nqr : q ≠ r) (nqs : q ≠ s) (nrs : r ≠ s) :
    4 ≤ S.card := by
  have sub : ({p,q,r,s} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hq, hr, hs]
  have mid : ({q,r,s} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [nrs]
    · simp [nqr,nqs]
  have eq : ({p,q,r,s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, mid]
    simp [npq,npr,nps]
  exact eq ▸ Finset.card_le_card sub

theorem close_branch {n : ℕ} {S : Finset ℕ} (good : balance n) (nz : n ≠ 0)
    (already_seed : ∃ q : ℕ, q.Prime ∧ q ∣ 2^1168+1 ∧ q%3=2 ∧ 262144 ≤ q)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : ∏ p ∈ S, weight S.card p ≤ 2101/2097)
    (coreDvd : ∀ p ∈ fixedCore, p ∣ n)
    (low : ∀ q, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ fixedCore)
    (no3967 : ¬ 3967 ∣ n)
    (m80 : 80 ≤ n.factorization 2) (phase : n.factorization 2 % 32 = 16)
    (d73 : 73 ∣ n.factorization 2)
    (h4673 : 4673 ∈ S) (h65537 : 65537 ∈ S) : False := by
  have card := card_le_five h4673 size budget
  have minS (p : ℕ) (hp : p ∈ S) : 4673 ≤ p := by
    by_cases e : p=4673
    · omega
    by_cases e' : p=65537
    · omega
    have h3 := three_le_of_distinct h4673 h65537 hp (by decide) (Ne.symm e) (Ne.symm e')
    have z := (extra_prime_floor h4673 h65537 hp e e' size budget).1 h3
    omega
  have cs := fixedCore_subset_simple nz hS minS coreDvd
  have htwo : 2 ∣ n := Nat.dvd_of_factorization_pos (by clear * - m80; omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,nz⟩
  have src := Finset.dvd_prod_of_mem (shifted n) h2mem
  rw [good, shifted, add_comm] at src
  have d16 : 16 ∣ n.factorization 2 := by clear * - phase; omega
  obtain ⟨j, hj⟩ := (show Nat.Coprime 16 73 by decide).mul_dvd_of_dvd_of_dvd d16 d73
  change n.factorization 2 = 1168*j at hj
  have odd : Odd j := by
    by_contra he
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp he
    clear * - hk hj phase
    omega
  have seed : 2^1168+1 ∣ 2*n := by
    apply dvd_trans _ src
    rw [hj, pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^1168) 1
  obtain ⟨w, wp, wd, wm, wl⟩ := already_seed
  have wne : w ≠ 2 := by clear * - wl; omega
  have wn : w ∣ n := odd_dvd_of_dvd_two_mul wp wne (wd.trans seed)
  have w4673 : w ≠ 4673 := by clear * - wl; omega
  have w65537 : w ≠ 65537 := by clear * - wl; omega
  have wS : w ∈ S := by
    by_contra h
    have wsim := mem_simple_of_not_repeated nz wp wne wn hS h
    have wout : w ∉ fixedCore := by
      intro e
      simp [fixedCore] at e
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at wl
    have tmp := extra_prime_mod3 good cs wsim wout
    clear * - tmp wm
    omega
  have gap (p : ℕ) (hp : p ∈ S) : p = 4673 ∨ p = 65537 ∨ 23330 ≤ p := by
    by_cases e : p = 4673
    · exact Or.inl e
    by_cases e' : p = 65537
    · exact Or.inr (Or.inl e')
    right; right
    by_cases e'' : p = w
    · rw [e'']
      exact (by decide : 23330 ≤ 262144).trans wl
    have h4 := four_le_of_distinct h4673 h65537 wS hp (by decide)
      (Ne.symm w4673) (Ne.symm e) (Ne.symm w65537) (Ne.symm e') (Ne.symm e'')
    exact (extra_prime_floor h4673 h65537 hp e e' size budget).2.1 h4
  have pay := beyond_seeds_allowance h4673 h65537 wS wl card size budget
  have sm := simple_extra_sum_cap good hS cs low gap no3967 h4673 h65537 card pay
  exact abundance_bound good nz htwo m80 hS minS cs card sm

end Tail4673

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2
  refine ⟨0, ?_⟩
  intro n hn _ S sets size budget _ h3 h5 h7 h19 _ _ _ h31 low h607 h223 no3967 _ _ _ _
    phase hfermat _ _ h80 h4673 _ h73 _ _ _ _
  have good : Tail4673.balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have w := Tail4673.binary_seed
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3
    (fun hp hne hdiv hmod =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2
        hp hne hdiv hmod)
  have core : ∀ p ∈ Tail4673.fixedCore, p ∣ n := by
    intro p hp
    simp [Tail4673.fixedCore] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h3,h5,h7,h19,h31,h223,h607]
  have low' : ∀ q, q.Prime → q ∣ n → q < 2100 → q=2 ∨ q ∈ Tail4673.fixedCore := by
    intro q qp qd h
    simpa [Tail4673.fixedCore, or_assoc] using low q qp qd h
  have e := Nat.factorization_def n Nat.prime_two
  have hF : 65537 ∈ S := (sets _).mpr ⟨by norm_num, by decide, hfermat⟩
  exact (Tail4673.close_branch good hn.2.ne' w sets (fun p hp => (size p hp).2)
    budget core low' no3967 (by simpa only [e] using h80) (by simpa only [e] using phase)
    (by simpa only [e] using h73) h4673 hF).elim
