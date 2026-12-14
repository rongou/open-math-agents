import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2_H1_R1
import Mathlib

-- A nonzero Mersenne product modulo m certifies that the order exceeds
-- every exponent used. Search up to 2048. For ordinary primes lift the
-- lower bound with ordinary_order_dvd, and for the rest work modulo p².
-- All reciprocal contributions are rounded upwards in units of 10⁻¹¹.
namespace OrderBudget
open OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1

def fac (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | j+1 => (j+1) * fac j

private theorem fac_eq_nat (n : ℕ) : fac n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [fac, ih, Nat.factorial_succ]

theorem prime_avoid (p : ℕ) (hp : p.Prime) (h : 1024 < p) :
    Nat.gcd (fac 1024) p = 1 := by
  rw [fac_eq_nat]
  exact (hp.coprime_factorial_of_lt h).symm.gcd_eq_one

theorem small_avoid (p : ℕ) (hp : p.Prime) :
    Nat.gcd (fac (p-1)) p = 1 := by
  rw [fac_eq_nat]
  have h : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
  exact (hp.coprime_factorial_of_lt h).symm.gcd_eq_one

-- The product over the exponents a+1 through a+2^k, grouped in a binary tree.
def productTree (a : ℕ) : ℕ → ℕ
  | 0 => 2^(a+1)-1
  | k+1 => productTree a k * productTree (a+2^k) k

private theorem tree_factor (j a k : ℕ) (ha : a < j) (hb : j ≤ a + 2^k) :
    2^j - 1 ∣ productTree a k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rw [productTree, show j = a+1 by omega]
  | succ k ih =>
    rw [pow_succ] at hb
    rw [productTree]
    by_cases h : j ≤ a + 2^k
    · exact dvd_mul_of_dvd_left (ih a ha h) _
    · exact dvd_mul_of_dvd_right (ih (a+2^k) (by omega) (by omega)) _

def descend (m a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => if productTree a k % m = 0 then descend m a k else descend m (a+2^k) k

private theorem descend_correct (m a k j : ℕ) (h : m ∣ 2^j - 1) (ha : a < j) :
    descend m a k < j := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    rw [descend]
    split
    · exact ih a ha
    · apply ih
      by_contra! hle
      exact (by assumption : productTree a k % m ≠ 0)
        (Nat.mod_eq_zero_of_dvd (h.trans (tree_factor j a k ha hle)))

def lo (m : ℕ) := if m = 1 then 100000000000 else
  if productTree 0 11 % m = 0 then descend m 0 11 + 1 else 2049

theorem lo_pos (m : ℕ) : 0 < lo m := by
  unfold lo
  split_ifs <;> omega

theorem lo_generic (m : ℕ) (hm : 1 < m) (c : Nat.Coprime 2 m) :
    lo m ≤ orderOf (2 : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hu : IsUnit (2 : ZMod m) := by
    simpa only [Nat.cast_two] using (ZMod.isUnit_iff_coprime 2 m).mpr c
  let j := orderOf (2 : ZMod m)
  have hj : 0 < j := hu.isOfFinOrder.orderOf_pos
  have he : (2 : ZMod m)^j = 1 := pow_orderOf_eq_one _
  have hd : m ∣ 2^j - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ m).mp
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^j by exact Nat.pow_pos (by decide : 0 < 2)),
      Nat.cast_pow, Nat.cast_two, Nat.cast_one, he, sub_self]
  change lo m ≤ j
  rw [lo, if_neg (by omega : m ≠ 1)]
  split
  · exact descend_correct m 0 11 j hd hj
  · by_contra! h
    exact (by assumption : productTree 0 11 % m ≠ 0)
      (Nat.mod_eq_zero_of_dvd (hd.trans (tree_factor j 0 11 hj (by norm_num; omega))))
theorem lo_le (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    lo p ≤ orderOf (2 : ZMod p) :=
  lo_generic p hp.one_lt ((Nat.coprime_primes Nat.prime_two hp).mpr h2.symm)

theorem lo_le_sq (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    lo (p*p) ≤ orderOf (2 : ZMod (p*p)) := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  exact lo_generic _ (by nlinarith [hp.two_le] : 1 < p*p) (Nat.coprime_mul_iff_right.mpr ⟨hc,hc⟩)

-- Evaluate 2^n modulo m in radix 32. With n < 2^20 each power
-- after the first reduction has exponent at most 32.
def radixPow (m : ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => (2^n) % m
  | k+1 => ((radixPow m (n/32) k)^32 * 2^(n%32)) % m

theorem radixPow_eq (m n k : ℕ) : radixPow m n k = (2^n) % m := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [radixPow, ih]
    have h : (2^(n/32) % m) ≡ 2^(n/32) [MOD m] := Nat.mod_mod _ _
    have e := (h.pow 32).mul_right (2^(n%32))
    change ((2^(n/32) % m)^32 * 2^(n%32)) % m = ((2^(n/32))^32 * 2^(n%32)) % m at e
    rw [e, ← pow_mul, ← pow_add, Nat.mul_comm (n/32) 32, Nat.div_add_mod]

theorem radix_test (p : ℕ) :
    radixPow (p*p) (p-1) 3 = 1 % (p*p) ↔ (2^(p-1)-1) % (p*p) = 0 := by
  rw [radixPow_eq, ← Nat.dvd_iff_mod_eq_zero]
  rw [eq_comm]
  exact Nat.modEq_iff_dvd' (show 1 ≤ (2:ℕ)^(p-1) by
    exact Nat.pow_pos (by decide : 0 < 2))

def cost (p : ℕ) : ℕ :=
  if Nat.gcd (fac (min 1024 (p-1))) p = 1 then
    1 + 100000000000 / (if radixPow (p*p) (p-1) 3 = 1 % (p*p) then lo (p*p) else p * lo p)
  else 0

private theorem cost_round (d t : ℕ) (hd : 0 < d) (ht : d ≤ t) :
    1 / (t : ℝ) ≤ ((1 + 100000000000 / d : ℕ) : ℝ) / 100000000000 := by
  have h : 100000000000 ≤ (1 + 100000000000 / d) * d := by
    rw [add_mul, one_mul, Nat.mul_comm (100000000000 / d)]
    have h₁ := Nat.div_add_mod 100000000000 d
    have h₂ := Nat.mod_lt 100000000000 hd
    omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (one_div_le_one_div_of_le hd' (by exact_mod_cast ht : (d : ℝ) ≤ t)).trans
  rw [div_le_div_iff₀ hd' (by norm_num : (0 : ℝ) < 100000000000), one_mul]
  exact_mod_cast h

theorem hcost (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    1 / (orderOf (2 : ZMod (p*p)) : ℝ) ≤ (cost p : ℝ) / 100000000000 := by
  have hg : Nat.gcd (fac (min 1024 (p-1))) p = 1 := by
    by_cases h : 1024 < p
    · rw [min_eq_left (by omega : 1024 ≤ p-1)]
      exact prime_avoid p hp h
    · rw [min_eq_right (by omega : p-1 ≤ 1024)]
      exact small_avoid p hp
  rw [cost, if_pos hg]
  by_cases h : (2^(p-1)-1) % (p*p) = 0
  · rw [if_pos ((radix_test p).mpr h)]
    exact cost_round _ _ (lo_pos _) (lo_le_sq p hp h2)
  · rw [if_neg (mt (radix_test p).mp h)]
    have ht := lt_of_lt_of_le (lo_pos (p*p)) (lo_le_sq p hp h2)
    have hdiv := ordinary_order_dvd hp h2 (fun hd => h (Nat.mod_eq_zero_of_dvd hd))
    exact cost_round _ _ (Nat.mul_pos hp.pos (lo_pos p))
      ((Nat.mul_le_mul_left p (lo_le p hp h2)).trans (Nat.le_of_dvd ht hdiv))

theorem combine (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ 1048576)
    (hcost : ∀ p : ℕ, p.Prime → p ≠ 2 →
      1 / (orderOf (2 : ZMod (p*p)) : ℝ) ≤ (cost p : ℝ) / 100000000000)
    (ht : (∑ i ∈ Finset.range 524288, cost (2*i+1)) ≤ 32100000000) :
    (∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p*p)) : ℝ)) ≤ 321 / 1000 := by
  have sub : S ⊆ (Finset.range 524288).image (fun i : ℕ => 2*i+1) := by
    intro p h
    obtain ⟨hp, h2, hle⟩ := hS p h
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by omega⟩
  have small : (∑ p ∈ S, cost p) ≤ 32100000000 := by
    refine (Finset.sum_le_sum_of_subset (f := cost) sub).trans ?_
    have inj : Set.InjOn (fun i : ℕ => 2*i+1) ↑(Finset.range 524288) := by
      intro i _ j _ he
      change 2*i+1 = 2*j+1 at he
      omega
    rw [Finset.sum_image inj]
    exact ht
  refine (Finset.sum_le_sum (s := S) (fun p hp =>
    hcost p (hS p hp).1 (hS p hp).2.1)).trans ?_
  rw [← Finset.sum_div]
  have bound : (∑ p ∈ S, (cost p : ℝ)) ≤ 32100000000 := by
    exact_mod_cast small
  linarith

def blk (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => cost (2*(a+j)+1) + blk a j

def total (n : ℕ) := ∑ i ∈ Finset.range n, cost (2*i+1)

theorem append_block {a n b c : ℕ} (h : total a ≤ b) (e : blk a n ≤ c) :
    total (a+n) ≤ b+c := by
  have he : (∑ i ∈ Finset.range n, cost (2*(a+i)+1)) = blk a n := by
    clear e
    induction n with
    | zero => simp [blk]
    | succ j ih => rw [Finset.sum_range_succ,ih,blk,Nat.add_comm]
  unfold total at *
  rw [Finset.sum_range_add,he]
  exact Nat.add_le_add h e

theorem extend_block (a n b c A B : ℕ) (h : total a ≤ b) (e : blk a n ≤ c)
    (hA : a+n=A) (hB : b+c=B) : total A ≤ B := by
  subst A B
  exact append_block h e

theorem zero_cost : total 0 ≤ 0 := by simp [total]

-- Keep all certificate checks in one proof so that the elaborator
-- does not schedule a separate concurrent task for every block.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem budget : total 524288 ≤ 32083878785 := by
  have p0 := extend_block 0 4096 0 32058900371 4096 32058900371 zero_cost (by decide +kernel) rfl rfl
  have p1 := extend_block 4096 4096 32058900371 5576527 8192 32064476898 p0 (by decide +kernel) rfl rfl
  have p2 := extend_block 8192 4096 32064476898 2577780 12288 32067054678 p1 (by decide +kernel) rfl rfl
  have p3 := extend_block 12288 4096 32067054678 1664431 16384 32068719109 p2 (by decide +kernel) rfl rfl
  have p4 := extend_block 16384 4096 32068719109 1158643 20480 32069877752 p3 (by decide +kernel) rfl rfl
  have p5 := extend_block 20480 4096 32069877752 959250 24576 32070837002 p4 (by decide +kernel) rfl rfl
  have p6 := extend_block 24576 4096 32070837002 800406 28672 32071637408 p5 (by decide +kernel) rfl rfl
  have p7 := extend_block 28672 4096 32071637408 661922 32768 32072299330 p6 (by decide +kernel) rfl rfl
  have p8 := extend_block 32768 4096 32072299330 649104 36864 32072948434 p7 (by decide +kernel) rfl rfl
  have p9 := extend_block 36864 4096 32072948434 482690 40960 32073431124 p8 (by decide +kernel) rfl rfl
  have p10 := extend_block 40960 4096 32073431124 466890 45056 32073898014 p9 (by decide +kernel) rfl rfl
  have p11 := extend_block 45056 4096 32073898014 405076 49152 32074303090 p10 (by decide +kernel) rfl rfl
  have p12 := extend_block 49152 4096 32074303090 365959 53248 32074669049 p11 (by decide +kernel) rfl rfl
  have p13 := extend_block 53248 4096 32074669049 328066 57344 32074997115 p12 (by decide +kernel) rfl rfl
  have p14 := extend_block 57344 4096 32074997115 324267 61440 32075321382 p13 (by decide +kernel) rfl rfl
  have p15 := extend_block 61440 4096 32075321382 341838 65536 32075663220 p14 (by decide +kernel) rfl rfl
  have p16 := extend_block 65536 4096 32075663220 266933 69632 32075930153 p15 (by decide +kernel) rfl rfl
  have p17 := extend_block 69632 4096 32075930153 239011 73728 32076169164 p16 (by decide +kernel) rfl rfl
  have p18 := extend_block 73728 4096 32076169164 251728 77824 32076420892 p17 (by decide +kernel) rfl rfl
  have p19 := extend_block 77824 4096 32076420892 211505 81920 32076632397 p18 (by decide +kernel) rfl rfl
  have p20 := extend_block 81920 4096 32076632397 204941 86016 32076837338 p19 (by decide +kernel) rfl rfl
  have p21 := extend_block 86016 4096 32076837338 243724 90112 32077081062 p20 (by decide +kernel) rfl rfl
  have p22 := extend_block 90112 4096 32077081062 185962 94208 32077267024 p21 (by decide +kernel) rfl rfl
  have p23 := extend_block 94208 4096 32077267024 173902 98304 32077440926 p22 (by decide +kernel) rfl rfl
  have p24 := extend_block 98304 4096 32077440926 176254 102400 32077617180 p23 (by decide +kernel) rfl rfl
  have p25 := extend_block 102400 4096 32077617180 160957 106496 32077778137 p24 (by decide +kernel) rfl rfl
  have p26 := extend_block 106496 4096 32077778137 152042 110592 32077930179 p25 (by decide +kernel) rfl rfl
  have p27 := extend_block 110592 4096 32077930179 156406 114688 32078086585 p26 (by decide +kernel) rfl rfl
  have p28 := extend_block 114688 4096 32078086585 135951 118784 32078222536 p27 (by decide +kernel) rfl rfl
  have p29 := extend_block 118784 4096 32078222536 137138 122880 32078359674 p28 (by decide +kernel) rfl rfl
  have p30 := extend_block 122880 4096 32078359674 134291 126976 32078493965 p29 (by decide +kernel) rfl rfl
  have p31 := extend_block 126976 4096 32078493965 122498 131072 32078616463 p30 (by decide +kernel) rfl rfl
  have p32 := extend_block 131072 4096 32078616463 141677 135168 32078758140 p31 (by decide +kernel) rfl rfl
  have p33 := extend_block 135168 4096 32078758140 120991 139264 32078879131 p32 (by decide +kernel) rfl rfl
  have p34 := extend_block 139264 4096 32078879131 116693 143360 32078995824 p33 (by decide +kernel) rfl rfl
  have p35 := extend_block 143360 4096 32078995824 108785 147456 32079104609 p34 (by decide +kernel) rfl rfl
  have p36 := extend_block 147456 4096 32079104609 105928 151552 32079210537 p35 (by decide +kernel) rfl rfl
  have p37 := extend_block 151552 4096 32079210537 105054 155648 32079315591 p36 (by decide +kernel) rfl rfl
  have p38 := extend_block 155648 4096 32079315591 106588 159744 32079422179 p37 (by decide +kernel) rfl rfl
  have p39 := extend_block 159744 4096 32079422179 102690 163840 32079524869 p38 (by decide +kernel) rfl rfl
  have p40 := extend_block 163840 4096 32079524869 95340 167936 32079620209 p39 (by decide +kernel) rfl rfl
  have p41 := extend_block 167936 4096 32079620209 94246 172032 32079714455 p40 (by decide +kernel) rfl rfl
  have p42 := extend_block 172032 4096 32079714455 94287 176128 32079808742 p41 (by decide +kernel) rfl rfl
  have p43 := extend_block 176128 4096 32079808742 89891 180224 32079898633 p42 (by decide +kernel) rfl rfl
  have p44 := extend_block 180224 4096 32079898633 86543 184320 32079985176 p43 (by decide +kernel) rfl rfl
  have p45 := extend_block 184320 4096 32079985176 82181 188416 32080067357 p44 (by decide +kernel) rfl rfl
  have p46 := extend_block 188416 4096 32080067357 83874 192512 32080151231 p45 (by decide +kernel) rfl rfl
  have p47 := extend_block 192512 4096 32080151231 82104 196608 32080233335 p46 (by decide +kernel) rfl rfl
  have p48 := extend_block 196608 4096 32080233335 77256 200704 32080310591 p47 (by decide +kernel) rfl rfl
  have p49 := extend_block 200704 4096 32080310591 74994 204800 32080385585 p48 (by decide +kernel) rfl rfl
  have p50 := extend_block 204800 4096 32080385585 78252 208896 32080463837 p49 (by decide +kernel) rfl rfl
  have p51 := extend_block 208896 4096 32080463837 74118 212992 32080537955 p50 (by decide +kernel) rfl rfl
  have p52 := extend_block 212992 4096 32080537955 73449 217088 32080611404 p51 (by decide +kernel) rfl rfl
  have p53 := extend_block 217088 4096 32080611404 71002 221184 32080682406 p52 (by decide +kernel) rfl rfl
  have p54 := extend_block 221184 4096 32080682406 69912 225280 32080752318 p53 (by decide +kernel) rfl rfl
  have p55 := extend_block 225280 4096 32080752318 66117 229376 32080818435 p54 (by decide +kernel) rfl rfl
  have p56 := extend_block 229376 4096 32080818435 65829 233472 32080884264 p55 (by decide +kernel) rfl rfl
  have p57 := extend_block 233472 4096 32080884264 67668 237568 32080951932 p56 (by decide +kernel) rfl rfl
  have p58 := extend_block 237568 4096 32080951932 65393 241664 32081017325 p57 (by decide +kernel) rfl rfl
  have p59 := extend_block 241664 4096 32081017325 62828 245760 32081080153 p58 (by decide +kernel) rfl rfl
  have p60 := extend_block 245760 4096 32081080153 62938 249856 32081143091 p59 (by decide +kernel) rfl rfl
  have p61 := extend_block 249856 4096 32081143091 61225 253952 32081204316 p60 (by decide +kernel) rfl rfl
  have p62 := extend_block 253952 4096 32081204316 59009 258048 32081263325 p61 (by decide +kernel) rfl rfl
  have p63 := extend_block 258048 4096 32081263325 70868 262144 32081334193 p62 (by decide +kernel) rfl rfl
  have p64 := extend_block 262144 4096 32081334193 60210 266240 32081394403 p63 (by decide +kernel) rfl rfl
  have p65 := extend_block 266240 4096 32081394403 56462 270336 32081450865 p64 (by decide +kernel) rfl rfl
  have p66 := extend_block 270336 4096 32081450865 55496 274432 32081506361 p65 (by decide +kernel) rfl rfl
  have p67 := extend_block 274432 4096 32081506361 56097 278528 32081562458 p66 (by decide +kernel) rfl rfl
  have p68 := extend_block 278528 4096 32081562458 53257 282624 32081615715 p67 (by decide +kernel) rfl rfl
  have p69 := extend_block 282624 4096 32081615715 53952 286720 32081669667 p68 (by decide +kernel) rfl rfl
  have p70 := extend_block 286720 4096 32081669667 53029 290816 32081722696 p69 (by decide +kernel) rfl rfl
  have p71 := extend_block 290816 4096 32081722696 52796 294912 32081775492 p70 (by decide +kernel) rfl rfl
  have p72 := extend_block 294912 4096 32081775492 50924 299008 32081826416 p71 (by decide +kernel) rfl rfl
  have p73 := extend_block 299008 4096 32081826416 55265 303104 32081881681 p72 (by decide +kernel) rfl rfl
  have p74 := extend_block 303104 4096 32081881681 49575 307200 32081931256 p73 (by decide +kernel) rfl rfl
  have p75 := extend_block 307200 4096 32081931256 50502 311296 32081981758 p74 (by decide +kernel) rfl rfl
  have p76 := extend_block 311296 4096 32081981758 46021 315392 32082027779 p75 (by decide +kernel) rfl rfl
  have p77 := extend_block 315392 4096 32082027779 46971 319488 32082074750 p76 (by decide +kernel) rfl rfl
  have p78 := extend_block 319488 4096 32082074750 46865 323584 32082121615 p77 (by decide +kernel) rfl rfl
  have p79 := extend_block 323584 4096 32082121615 49811 327680 32082171426 p78 (by decide +kernel) rfl rfl
  have p80 := extend_block 327680 4096 32082171426 44697 331776 32082216123 p79 (by decide +kernel) rfl rfl
  have p81 := extend_block 331776 4096 32082216123 45974 335872 32082262097 p80 (by decide +kernel) rfl rfl
  have p82 := extend_block 335872 4096 32082262097 44929 339968 32082307026 p81 (by decide +kernel) rfl rfl
  have p83 := extend_block 339968 4096 32082307026 44376 344064 32082351402 p82 (by decide +kernel) rfl rfl
  have p84 := extend_block 344064 4096 32082351402 43249 348160 32082394651 p83 (by decide +kernel) rfl rfl
  have p85 := extend_block 348160 4096 32082394651 43391 352256 32082438042 p84 (by decide +kernel) rfl rfl
  have p86 := extend_block 352256 4096 32082438042 44154 356352 32082482196 p85 (by decide +kernel) rfl rfl
  have p87 := extend_block 356352 4096 32082482196 40210 360448 32082522406 p86 (by decide +kernel) rfl rfl
  have p88 := extend_block 360448 4096 32082522406 43277 364544 32082565683 p87 (by decide +kernel) rfl rfl
  have p89 := extend_block 364544 4096 32082565683 41366 368640 32082607049 p88 (by decide +kernel) rfl rfl
  have p90 := extend_block 368640 4096 32082607049 38647 372736 32082645696 p89 (by decide +kernel) rfl rfl
  have p91 := extend_block 372736 4096 32082645696 39975 376832 32082685671 p90 (by decide +kernel) rfl rfl
  have p92 := extend_block 376832 4096 32082685671 40138 380928 32082725809 p91 (by decide +kernel) rfl rfl
  have p93 := extend_block 380928 4096 32082725809 39311 385024 32082765120 p92 (by decide +kernel) rfl rfl
  have p94 := extend_block 385024 4096 32082765120 38197 389120 32082803317 p93 (by decide +kernel) rfl rfl
  have p95 := extend_block 389120 4096 32082803317 38450 393216 32082841767 p94 (by decide +kernel) rfl rfl
  have p96 := extend_block 393216 4096 32082841767 38130 397312 32082879897 p95 (by decide +kernel) rfl rfl
  have p97 := extend_block 397312 4096 32082879897 37235 401408 32082917132 p96 (by decide +kernel) rfl rfl
  have p98 := extend_block 401408 4096 32082917132 36539 405504 32082953671 p97 (by decide +kernel) rfl rfl
  have p99 := extend_block 405504 4096 32082953671 35552 409600 32082989223 p98 (by decide +kernel) rfl rfl
  have p100 := extend_block 409600 4096 32082989223 38089 413696 32083027312 p99 (by decide +kernel) rfl rfl
  have p101 := extend_block 413696 4096 32083027312 34956 417792 32083062268 p100 (by decide +kernel) rfl rfl
  have p102 := extend_block 417792 4096 32083062268 35427 421888 32083097695 p101 (by decide +kernel) rfl rfl
  have p103 := extend_block 421888 4096 32083097695 34626 425984 32083132321 p102 (by decide +kernel) rfl rfl
  have p104 := extend_block 425984 4096 32083132321 35595 430080 32083167916 p103 (by decide +kernel) rfl rfl
  have p105 := extend_block 430080 4096 32083167916 35102 434176 32083203018 p104 (by decide +kernel) rfl rfl
  have p106 := extend_block 434176 4096 32083203018 34209 438272 32083237227 p105 (by decide +kernel) rfl rfl
  have p107 := extend_block 438272 4096 32083237227 33488 442368 32083270715 p106 (by decide +kernel) rfl rfl
  have p108 := extend_block 442368 4096 32083270715 33085 446464 32083303800 p107 (by decide +kernel) rfl rfl
  have p109 := extend_block 446464 4096 32083303800 32462 450560 32083336262 p108 (by decide +kernel) rfl rfl
  have p110 := extend_block 450560 4096 32083336262 33343 454656 32083369605 p109 (by decide +kernel) rfl rfl
  have p111 := extend_block 454656 4096 32083369605 31104 458752 32083400709 p110 (by decide +kernel) rfl rfl
  have p112 := extend_block 458752 4096 32083400709 33087 462848 32083433796 p111 (by decide +kernel) rfl rfl
  have p113 := extend_block 462848 4096 32083433796 31253 466944 32083465049 p112 (by decide +kernel) rfl rfl
  have p114 := extend_block 466944 4096 32083465049 31686 471040 32083496735 p113 (by decide +kernel) rfl rfl
  have p115 := extend_block 471040 4096 32083496735 30486 475136 32083527221 p114 (by decide +kernel) rfl rfl
  have p116 := extend_block 475136 4096 32083527221 30035 479232 32083557256 p115 (by decide +kernel) rfl rfl
  have p117 := extend_block 479232 4096 32083557256 31103 483328 32083588359 p116 (by decide +kernel) rfl rfl
  have p118 := extend_block 483328 4096 32083588359 30315 487424 32083618674 p117 (by decide +kernel) rfl rfl
  have p119 := extend_block 487424 4096 32083618674 28685 491520 32083647359 p118 (by decide +kernel) rfl rfl
  have p120 := extend_block 491520 4096 32083647359 29920 495616 32083677279 p119 (by decide +kernel) rfl rfl
  have p121 := extend_block 495616 4096 32083677279 29408 499712 32083706687 p120 (by decide +kernel) rfl rfl
  have p122 := extend_block 499712 4096 32083706687 29761 503808 32083736448 p121 (by decide +kernel) rfl rfl
  have p123 := extend_block 503808 4096 32083736448 29660 507904 32083766108 p122 (by decide +kernel) rfl rfl
  have p124 := extend_block 507904 4096 32083766108 28839 512000 32083794947 p123 (by decide +kernel) rfl rfl
  have p125 := extend_block 512000 4096 32083794947 27809 516096 32083822756 p124 (by decide +kernel) rfl rfl
  have p126 := extend_block 516096 4096 32083822756 28158 520192 32083850914 p125 (by decide +kernel) rfl rfl
  have p127 := extend_block 520192 4096 32083850914 27871 524288 32083878785 p126 (by decide +kernel) rfl rfl
  exact p127

end OrderBudget

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1.H2 := by
  intro S hs
  exact OrderBudget.combine S hs OrderBudget.hcost (OrderBudget.budget.trans (by decide))
