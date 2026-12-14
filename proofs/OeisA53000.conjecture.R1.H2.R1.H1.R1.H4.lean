import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H1_R1

-- Kernel prime-sieve toolkit (namespace KT) copied from proofs/OeisA130911.conjecture.R1.H1.lean, lines 24-433.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/OeisA130911.conjecture.R1.H1.lean#L24-L433 (via LTS Wiki)
namespace KT

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal: matching `m + 1` against
`k + 1` binds `k` to a numeral, so a big mask is not recomputed at every use inside `f`. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

end KT

namespace SegPi

open KT

def first (a p : ℕ) : ℕ := max (p * p) ((a + p - 1) / p * p)

theorem first_spec (a p : ℕ) (hp : 0 < p) :
    p ∣ first a p ∧ a ≤ first a p ∧ p * p ≤ first a p ∧
      ∀ m, p ∣ m → a ≤ m → p * p ≤ m → first a p ≤ m := by
  have hd := Nat.div_add_mod (a + p - 1) p
  have hr := Nat.mod_lt (a + p - 1) hp
  set c := (a + p - 1) / p
  set r := (a + p - 1) % p
  have hcp : c * p = p * c := Nat.mul_comm _ _
  refine ⟨?_, ?_, le_max_left _ _, ?_⟩
  · rcases le_total (p * p) (c * p) with h | h
    · rw [first, max_eq_right h]; exact Dvd.intro_left _ rfl
    · rw [first, max_eq_left h]; exact Dvd.intro _ rfl
  · have : a ≤ c * p := by rw [hcp]; omega
    exact le_trans this (le_max_right (p * p) (c * p))
  · intro m hm ham hpm
    obtain ⟨k, rfl⟩ := hm
    apply max_le hpm
    have : c ≤ k := by
      by_contra hck
      push_neg at hck
      have : p * (k + 1) ≤ p * c := Nat.mul_le_mul_left p hck
      rw [Nat.mul_succ] at this
      omega
    rw [hcp]; exact Nat.mul_le_mul_left p this

def smask (a S p : ℕ) : ℕ := if S ≤ first a p - a then 0 else dbl p (pj S p) <<< (first a p - a)

theorem smask_testBit (a S p i : ℕ) (hp : 0 < p) (hS : S ≤ p * 2 ^ pj S p) (hi : i < S) :
    (smask a S p).testBit i = decide (p ∣ a + i ∧ p * p ≤ a + i) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := first_spec a p hp
  unfold smask
  split_ifs with hbig
  · rw [Nat.zero_testBit]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega
  rw [Nat.testBit_shiftLeft, dbl_testBit p hp]
  by_cases hs : first a p - a ≤ i
  · have e : a + i = first a p + (i - (first a p - a)) := by omega
    have hiff : p ∣ a + i ↔ p ∣ i - (first a p - a) := by
      rw [e]; exact (Nat.dvd_add_right hf1)
    simp only [ge_iff_le, hs, decide_true, Bool.true_and]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨hiff.2 h1, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨hiff.1 h1, by omega⟩
  · have hs' : ¬ (i ≥ first a p - a) := by omega
    simp only [hs', decide_false, Bool.false_and]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega

def cmS (a S : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => smask a S p ||| cmS a S L

def segOK (S : ℕ) (L : List ℕ) : Bool :=
  L.all (fun p => decide (2 ≤ p) && decide (S ≤ p * 2 ^ pj S p))

theorem cmS_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S) :
    (cmS a S L).testBit i = decide (∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  induction L with
  | nil => simp [cmS]
  | cons p L ih =>
    simp only [segOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h2, hS⟩, hL⟩ := hL
    rw [cmS, Nat.testBit_or, smask_testBit a S p i (by omega) hS hi, ih hL]
    simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or]

def low (a : ℕ) : ℕ := if a = 0 then 2 ^ 2 - 1 else 0

def segBits (a S : ℕ) (L : List ℕ) : ℕ := (2 ^ S - 1) ^^^ ((cmS a S L ||| low a) &&& (2 ^ S - 1))

theorem segBits_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S)
    (ha : a = 0 ∨ 2 ≤ a) :
    (segBits a S L).testBit i = decide (2 ≤ a + i ∧ ¬ ∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  rw [segBits, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    cmS_testBit a S i L hL hi]
  have hlow : (low a).testBit i = decide (a = 0 ∧ i < 2) := by
    unfold low
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one]; simp [h]
    · simp [h]
  rw [hlow]
  have h2 : (2 ≤ a + i) ↔ ¬ (a = 0 ∧ i < 2) := by omega
  simp only [hi, decide_true, Bool.and_true, Bool.true_xor]
  have key : ∀ (X Y : Prop) [Decidable X] [Decidable Y], (2 ≤ a + i ↔ ¬Y) →
      (!(decide X || decide Y)) = decide (2 ≤ a + i ∧ ¬X) := by
    intro X Y _ _ h
    by_cases hX : X <;> by_cases hY : Y <;> simp [hX, hY, h]
  exact key _ _ h2

theorem prime_iff (L : List ℕ) (B n : ℕ) (hL2 : ∀ p ∈ L, 2 ≤ p)
    (hLc : ∀ p, p.Prime → p ≤ B → p ∈ L) (hn : n < (B + 1) ^ 2) :
    n.Prime ↔ (2 ≤ n ∧ ¬ ∃ p ∈ L, p ∣ n ∧ p * p ≤ n) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨p, hpL, hpd, hpp⟩
    have := hL2 p hpL
    rcases hp.eq_one_or_self_of_dvd p hpd with h | h
    · omega
    · subst h; nlinarith
  · rintro ⟨h2, hno⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hqB : n.minFac ≤ B := by
      by_contra h
      push_neg at h
      have : (B + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact hno ⟨n.minFac, hLc _ hq hqB, Nat.minFac_dvd n, by nlinarith⟩

/-- The list `L` is complete for the primes up to `B`, certified by one small segment. -/
def listOK (S0 B : ℕ) (L : List ℕ) : Bool :=
  segOK S0 L && decide (B < S0) &&
    ((List.range (B + 1)).filter (fun d => (segBits 0 S0 L).testBit d) == L)

theorem listOK_spec (S0 B : ℕ) (L : List ℕ) (h : listOK S0 B L = true) :
    (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L := by
  simp only [listOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hok, hB⟩, heq⟩ := h
  have hL2 : ∀ p ∈ L, 2 ≤ p := by
    intro p hp
    simp only [segOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (hok p hp).1
  refine ⟨hL2, fun p hp hpB => ?_⟩
  rw [← heq, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [segBits_testBit 0 S0 p L hok (by omega) (Or.inl rfl)]
  simp only [zero_add, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rintro ⟨q, hqL, hqd, hqq⟩
  have := hL2 q hqL
  rcases hp.eq_one_or_self_of_dvd q hqd with h | h
  · omega
  · subst h; nlinarith [hp.two_le]

end SegPi

namespace GapS

open KT SegPi

/-- OR of the shifts of `b` by `1, ..., k`. -/
def orSh (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orSh b k ||| (b >>> (k + 1))

theorem orSh_testBit (b : ℕ) (k i : ℕ) :
    (orSh b k).testBit i = true → ∃ j, 1 ≤ j ∧ j ≤ k ∧ b.testBit (i + j) = true := by
  induction k with
  | zero => simp [orSh]
  | succ k ih =>
    intro h
    rw [orSh, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, h1, h2, h3⟩ := ih h
      exact ⟨j, h1, by omega, h3⟩
    · rw [Nat.testBit_shiftRight] at h
      exact ⟨k + 1, by omega, le_refl _, by rwa [Nat.add_comm]⟩

/-- Gap check of one segment: every `a + i` with `i < S` has a prime in `(a+i, a+i+G]`. -/
def gapOK (a S G : ℕ) (L : List ℕ) : Bool :=
  withVal (segBits a (S + G) L) fun m => ((2 ^ S - 1) &&& orSh m G) == 2 ^ S - 1

theorem gap_step (a S G B : ℕ) (L : List ℕ)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hok : segOK (S + G) L = true) (hB : a + S + G ≤ (B + 1) ^ 2) (ha : a = 0 ∨ 2 ≤ a)
    (lo : ℕ) (hprev : ∀ x, lo ≤ x → x < a → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + G)
    (hc : gapOK a S G L = true) :
    ∀ x, lo ≤ x → x < a + S → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + G := by
  intro x hlo hx
  by_cases hxa : x < a
  · exact hprev x hlo hxa
  have hi : x - a < S := by omega
  simp only [gapOK, withVal_eq, beq_iff_eq] at hc
  have hbit : (orSh (segBits a (S + G) L) G).testBit (x - a) = true := by
    have h1 := congrArg (fun m => m.testBit (x - a)) hc
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at h1
    exact h1
  obtain ⟨j, hj1, hj2, hj3⟩ := orSh_testBit _ _ _ hbit
  have hlt : x - a + j < S + G := by omega
  rw [segBits_testBit a (S + G) (x - a + j) L hok hlt ha, decide_eq_true_eq] at hj3
  refine ⟨x + j, ?_, by omega, by omega⟩
  have e : a + (x - a + j) = x + j := by omega
  rw [e] at hj3
  exact (prime_iff L B (x + j) hlist.1 hlist.2 (by omega)).2 hj3

end GapS

namespace A53GapB4
open KT SegPi GapS
set_option maxRecDepth 100000 in
def L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997]
set_option maxRecDepth 100000 in
theorem lok : listOK 20032 20000 L = true := by decide +kernel
theorem hl : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ 20000 → p ∈ L := listOK_spec _ _ _ lok
theorem hok385281 : segOK 385531 L = true := by decide +kernel
theorem hok524288 : segOK 524538 L = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem gapAll : ∀ x, 300000000 ≤ x → x < 400000001 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := by
  have g0 : ∀ x, 300000000 ≤ x → x < 300000000 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := fun x h1 h2 => absurd h2 (by omega)
  have g1 : ∀ x, 300000000 ≤ x → x < 300524288 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 300000000 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g0 (by decide +kernel)
  have g2 : ∀ x, 300000000 ≤ x → x < 301048576 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 300524288 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g1 (by decide +kernel)
  have g3 : ∀ x, 300000000 ≤ x → x < 301572864 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 301048576 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g2 (by decide +kernel)
  have g4 : ∀ x, 300000000 ≤ x → x < 302097152 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 301572864 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g3 (by decide +kernel)
  have g5 : ∀ x, 300000000 ≤ x → x < 302621440 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 302097152 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g4 (by decide +kernel)
  have g6 : ∀ x, 300000000 ≤ x → x < 303145728 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 302621440 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g5 (by decide +kernel)
  have g7 : ∀ x, 300000000 ≤ x → x < 303670016 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 303145728 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g6 (by decide +kernel)
  have g8 : ∀ x, 300000000 ≤ x → x < 304194304 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 303670016 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g7 (by decide +kernel)
  have g9 : ∀ x, 300000000 ≤ x → x < 304718592 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 304194304 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g8 (by decide +kernel)
  have g10 : ∀ x, 300000000 ≤ x → x < 305242880 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 304718592 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g9 (by decide +kernel)
  have g11 : ∀ x, 300000000 ≤ x → x < 305767168 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 305242880 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g10 (by decide +kernel)
  have g12 : ∀ x, 300000000 ≤ x → x < 306291456 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 305767168 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g11 (by decide +kernel)
  have g13 : ∀ x, 300000000 ≤ x → x < 306815744 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 306291456 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g12 (by decide +kernel)
  have g14 : ∀ x, 300000000 ≤ x → x < 307340032 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 306815744 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g13 (by decide +kernel)
  have g15 : ∀ x, 300000000 ≤ x → x < 307864320 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 307340032 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g14 (by decide +kernel)
  have g16 : ∀ x, 300000000 ≤ x → x < 308388608 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 307864320 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g15 (by decide +kernel)
  have g17 : ∀ x, 300000000 ≤ x → x < 308912896 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 308388608 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g16 (by decide +kernel)
  have g18 : ∀ x, 300000000 ≤ x → x < 309437184 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 308912896 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g17 (by decide +kernel)
  have g19 : ∀ x, 300000000 ≤ x → x < 309961472 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 309437184 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g18 (by decide +kernel)
  have g20 : ∀ x, 300000000 ≤ x → x < 310485760 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 309961472 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g19 (by decide +kernel)
  have g21 : ∀ x, 300000000 ≤ x → x < 311010048 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 310485760 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g20 (by decide +kernel)
  have g22 : ∀ x, 300000000 ≤ x → x < 311534336 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 311010048 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g21 (by decide +kernel)
  have g23 : ∀ x, 300000000 ≤ x → x < 312058624 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 311534336 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g22 (by decide +kernel)
  have g24 : ∀ x, 300000000 ≤ x → x < 312582912 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 312058624 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g23 (by decide +kernel)
  have g25 : ∀ x, 300000000 ≤ x → x < 313107200 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 312582912 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g24 (by decide +kernel)
  have g26 : ∀ x, 300000000 ≤ x → x < 313631488 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 313107200 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g25 (by decide +kernel)
  have g27 : ∀ x, 300000000 ≤ x → x < 314155776 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 313631488 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g26 (by decide +kernel)
  have g28 : ∀ x, 300000000 ≤ x → x < 314680064 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 314155776 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g27 (by decide +kernel)
  have g29 : ∀ x, 300000000 ≤ x → x < 315204352 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 314680064 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g28 (by decide +kernel)
  have g30 : ∀ x, 300000000 ≤ x → x < 315728640 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 315204352 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g29 (by decide +kernel)
  have g31 : ∀ x, 300000000 ≤ x → x < 316252928 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 315728640 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g30 (by decide +kernel)
  have g32 : ∀ x, 300000000 ≤ x → x < 316777216 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 316252928 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g31 (by decide +kernel)
  have g33 : ∀ x, 300000000 ≤ x → x < 317301504 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 316777216 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g32 (by decide +kernel)
  have g34 : ∀ x, 300000000 ≤ x → x < 317825792 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 317301504 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g33 (by decide +kernel)
  have g35 : ∀ x, 300000000 ≤ x → x < 318350080 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 317825792 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g34 (by decide +kernel)
  have g36 : ∀ x, 300000000 ≤ x → x < 318874368 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 318350080 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g35 (by decide +kernel)
  have g37 : ∀ x, 300000000 ≤ x → x < 319398656 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 318874368 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g36 (by decide +kernel)
  have g38 : ∀ x, 300000000 ≤ x → x < 319922944 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 319398656 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g37 (by decide +kernel)
  have g39 : ∀ x, 300000000 ≤ x → x < 320447232 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 319922944 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g38 (by decide +kernel)
  have g40 : ∀ x, 300000000 ≤ x → x < 320971520 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 320447232 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g39 (by decide +kernel)
  have g41 : ∀ x, 300000000 ≤ x → x < 321495808 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 320971520 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g40 (by decide +kernel)
  have g42 : ∀ x, 300000000 ≤ x → x < 322020096 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 321495808 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g41 (by decide +kernel)
  have g43 : ∀ x, 300000000 ≤ x → x < 322544384 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 322020096 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g42 (by decide +kernel)
  have g44 : ∀ x, 300000000 ≤ x → x < 323068672 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 322544384 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g43 (by decide +kernel)
  have g45 : ∀ x, 300000000 ≤ x → x < 323592960 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 323068672 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g44 (by decide +kernel)
  have g46 : ∀ x, 300000000 ≤ x → x < 324117248 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 323592960 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g45 (by decide +kernel)
  have g47 : ∀ x, 300000000 ≤ x → x < 324641536 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 324117248 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g46 (by decide +kernel)
  have g48 : ∀ x, 300000000 ≤ x → x < 325165824 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 324641536 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g47 (by decide +kernel)
  have g49 : ∀ x, 300000000 ≤ x → x < 325690112 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 325165824 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g48 (by decide +kernel)
  have g50 : ∀ x, 300000000 ≤ x → x < 326214400 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 325690112 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g49 (by decide +kernel)
  have g51 : ∀ x, 300000000 ≤ x → x < 326738688 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 326214400 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g50 (by decide +kernel)
  have g52 : ∀ x, 300000000 ≤ x → x < 327262976 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 326738688 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g51 (by decide +kernel)
  have g53 : ∀ x, 300000000 ≤ x → x < 327787264 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 327262976 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g52 (by decide +kernel)
  have g54 : ∀ x, 300000000 ≤ x → x < 328311552 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 327787264 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g53 (by decide +kernel)
  have g55 : ∀ x, 300000000 ≤ x → x < 328835840 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 328311552 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g54 (by decide +kernel)
  have g56 : ∀ x, 300000000 ≤ x → x < 329360128 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 328835840 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g55 (by decide +kernel)
  have g57 : ∀ x, 300000000 ≤ x → x < 329884416 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 329360128 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g56 (by decide +kernel)
  have g58 : ∀ x, 300000000 ≤ x → x < 330408704 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 329884416 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g57 (by decide +kernel)
  have g59 : ∀ x, 300000000 ≤ x → x < 330932992 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 330408704 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g58 (by decide +kernel)
  have g60 : ∀ x, 300000000 ≤ x → x < 331457280 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 330932992 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g59 (by decide +kernel)
  have g61 : ∀ x, 300000000 ≤ x → x < 331981568 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 331457280 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g60 (by decide +kernel)
  have g62 : ∀ x, 300000000 ≤ x → x < 332505856 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 331981568 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g61 (by decide +kernel)
  have g63 : ∀ x, 300000000 ≤ x → x < 333030144 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 332505856 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g62 (by decide +kernel)
  have g64 : ∀ x, 300000000 ≤ x → x < 333554432 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 333030144 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g63 (by decide +kernel)
  have g65 : ∀ x, 300000000 ≤ x → x < 334078720 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 333554432 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g64 (by decide +kernel)
  have g66 : ∀ x, 300000000 ≤ x → x < 334603008 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 334078720 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g65 (by decide +kernel)
  have g67 : ∀ x, 300000000 ≤ x → x < 335127296 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 334603008 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g66 (by decide +kernel)
  have g68 : ∀ x, 300000000 ≤ x → x < 335651584 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 335127296 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g67 (by decide +kernel)
  have g69 : ∀ x, 300000000 ≤ x → x < 336175872 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 335651584 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g68 (by decide +kernel)
  have g70 : ∀ x, 300000000 ≤ x → x < 336700160 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 336175872 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g69 (by decide +kernel)
  have g71 : ∀ x, 300000000 ≤ x → x < 337224448 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 336700160 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g70 (by decide +kernel)
  have g72 : ∀ x, 300000000 ≤ x → x < 337748736 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 337224448 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g71 (by decide +kernel)
  have g73 : ∀ x, 300000000 ≤ x → x < 338273024 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 337748736 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g72 (by decide +kernel)
  have g74 : ∀ x, 300000000 ≤ x → x < 338797312 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 338273024 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g73 (by decide +kernel)
  have g75 : ∀ x, 300000000 ≤ x → x < 339321600 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 338797312 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g74 (by decide +kernel)
  have g76 : ∀ x, 300000000 ≤ x → x < 339845888 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 339321600 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g75 (by decide +kernel)
  have g77 : ∀ x, 300000000 ≤ x → x < 340370176 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 339845888 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g76 (by decide +kernel)
  have g78 : ∀ x, 300000000 ≤ x → x < 340894464 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 340370176 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g77 (by decide +kernel)
  have g79 : ∀ x, 300000000 ≤ x → x < 341418752 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 340894464 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g78 (by decide +kernel)
  have g80 : ∀ x, 300000000 ≤ x → x < 341943040 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 341418752 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g79 (by decide +kernel)
  have g81 : ∀ x, 300000000 ≤ x → x < 342467328 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 341943040 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g80 (by decide +kernel)
  have g82 : ∀ x, 300000000 ≤ x → x < 342991616 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 342467328 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g81 (by decide +kernel)
  have g83 : ∀ x, 300000000 ≤ x → x < 343515904 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 342991616 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g82 (by decide +kernel)
  have g84 : ∀ x, 300000000 ≤ x → x < 344040192 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 343515904 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g83 (by decide +kernel)
  have g85 : ∀ x, 300000000 ≤ x → x < 344564480 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 344040192 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g84 (by decide +kernel)
  have g86 : ∀ x, 300000000 ≤ x → x < 345088768 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 344564480 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g85 (by decide +kernel)
  have g87 : ∀ x, 300000000 ≤ x → x < 345613056 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 345088768 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g86 (by decide +kernel)
  have g88 : ∀ x, 300000000 ≤ x → x < 346137344 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 345613056 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g87 (by decide +kernel)
  have g89 : ∀ x, 300000000 ≤ x → x < 346661632 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 346137344 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g88 (by decide +kernel)
  have g90 : ∀ x, 300000000 ≤ x → x < 347185920 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 346661632 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g89 (by decide +kernel)
  have g91 : ∀ x, 300000000 ≤ x → x < 347710208 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 347185920 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g90 (by decide +kernel)
  have g92 : ∀ x, 300000000 ≤ x → x < 348234496 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 347710208 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g91 (by decide +kernel)
  have g93 : ∀ x, 300000000 ≤ x → x < 348758784 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 348234496 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g92 (by decide +kernel)
  have g94 : ∀ x, 300000000 ≤ x → x < 349283072 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 348758784 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g93 (by decide +kernel)
  have g95 : ∀ x, 300000000 ≤ x → x < 349807360 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 349283072 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g94 (by decide +kernel)
  have g96 : ∀ x, 300000000 ≤ x → x < 350331648 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 349807360 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g95 (by decide +kernel)
  have g97 : ∀ x, 300000000 ≤ x → x < 350855936 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 350331648 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g96 (by decide +kernel)
  have g98 : ∀ x, 300000000 ≤ x → x < 351380224 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 350855936 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g97 (by decide +kernel)
  have g99 : ∀ x, 300000000 ≤ x → x < 351904512 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 351380224 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g98 (by decide +kernel)
  have g100 : ∀ x, 300000000 ≤ x → x < 352428800 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 351904512 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g99 (by decide +kernel)
  have g101 : ∀ x, 300000000 ≤ x → x < 352953088 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 352428800 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g100 (by decide +kernel)
  have g102 : ∀ x, 300000000 ≤ x → x < 353477376 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 352953088 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g101 (by decide +kernel)
  have g103 : ∀ x, 300000000 ≤ x → x < 354001664 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 353477376 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g102 (by decide +kernel)
  have g104 : ∀ x, 300000000 ≤ x → x < 354525952 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 354001664 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g103 (by decide +kernel)
  have g105 : ∀ x, 300000000 ≤ x → x < 355050240 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 354525952 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g104 (by decide +kernel)
  have g106 : ∀ x, 300000000 ≤ x → x < 355574528 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 355050240 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g105 (by decide +kernel)
  have g107 : ∀ x, 300000000 ≤ x → x < 356098816 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 355574528 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g106 (by decide +kernel)
  have g108 : ∀ x, 300000000 ≤ x → x < 356623104 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 356098816 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g107 (by decide +kernel)
  have g109 : ∀ x, 300000000 ≤ x → x < 357147392 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 356623104 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g108 (by decide +kernel)
  have g110 : ∀ x, 300000000 ≤ x → x < 357671680 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 357147392 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g109 (by decide +kernel)
  have g111 : ∀ x, 300000000 ≤ x → x < 358195968 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 357671680 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g110 (by decide +kernel)
  have g112 : ∀ x, 300000000 ≤ x → x < 358720256 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 358195968 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g111 (by decide +kernel)
  have g113 : ∀ x, 300000000 ≤ x → x < 359244544 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 358720256 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g112 (by decide +kernel)
  have g114 : ∀ x, 300000000 ≤ x → x < 359768832 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 359244544 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g113 (by decide +kernel)
  have g115 : ∀ x, 300000000 ≤ x → x < 360293120 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 359768832 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g114 (by decide +kernel)
  have g116 : ∀ x, 300000000 ≤ x → x < 360817408 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 360293120 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g115 (by decide +kernel)
  have g117 : ∀ x, 300000000 ≤ x → x < 361341696 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 360817408 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g116 (by decide +kernel)
  have g118 : ∀ x, 300000000 ≤ x → x < 361865984 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 361341696 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g117 (by decide +kernel)
  have g119 : ∀ x, 300000000 ≤ x → x < 362390272 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 361865984 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g118 (by decide +kernel)
  have g120 : ∀ x, 300000000 ≤ x → x < 362914560 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 362390272 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g119 (by decide +kernel)
  have g121 : ∀ x, 300000000 ≤ x → x < 363438848 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 362914560 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g120 (by decide +kernel)
  have g122 : ∀ x, 300000000 ≤ x → x < 363963136 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 363438848 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g121 (by decide +kernel)
  have g123 : ∀ x, 300000000 ≤ x → x < 364487424 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 363963136 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g122 (by decide +kernel)
  have g124 : ∀ x, 300000000 ≤ x → x < 365011712 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 364487424 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g123 (by decide +kernel)
  have g125 : ∀ x, 300000000 ≤ x → x < 365536000 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 365011712 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g124 (by decide +kernel)
  have g126 : ∀ x, 300000000 ≤ x → x < 366060288 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 365536000 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g125 (by decide +kernel)
  have g127 : ∀ x, 300000000 ≤ x → x < 366584576 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 366060288 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g126 (by decide +kernel)
  have g128 : ∀ x, 300000000 ≤ x → x < 367108864 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 366584576 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g127 (by decide +kernel)
  have g129 : ∀ x, 300000000 ≤ x → x < 367633152 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 367108864 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g128 (by decide +kernel)
  have g130 : ∀ x, 300000000 ≤ x → x < 368157440 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 367633152 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g129 (by decide +kernel)
  have g131 : ∀ x, 300000000 ≤ x → x < 368681728 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 368157440 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g130 (by decide +kernel)
  have g132 : ∀ x, 300000000 ≤ x → x < 369206016 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 368681728 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g131 (by decide +kernel)
  have g133 : ∀ x, 300000000 ≤ x → x < 369730304 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 369206016 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g132 (by decide +kernel)
  have g134 : ∀ x, 300000000 ≤ x → x < 370254592 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 369730304 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g133 (by decide +kernel)
  have g135 : ∀ x, 300000000 ≤ x → x < 370778880 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 370254592 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g134 (by decide +kernel)
  have g136 : ∀ x, 300000000 ≤ x → x < 371303168 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 370778880 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g135 (by decide +kernel)
  have g137 : ∀ x, 300000000 ≤ x → x < 371827456 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 371303168 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g136 (by decide +kernel)
  have g138 : ∀ x, 300000000 ≤ x → x < 372351744 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 371827456 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g137 (by decide +kernel)
  have g139 : ∀ x, 300000000 ≤ x → x < 372876032 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 372351744 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g138 (by decide +kernel)
  have g140 : ∀ x, 300000000 ≤ x → x < 373400320 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 372876032 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g139 (by decide +kernel)
  have g141 : ∀ x, 300000000 ≤ x → x < 373924608 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 373400320 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g140 (by decide +kernel)
  have g142 : ∀ x, 300000000 ≤ x → x < 374448896 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 373924608 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g141 (by decide +kernel)
  have g143 : ∀ x, 300000000 ≤ x → x < 374973184 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 374448896 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g142 (by decide +kernel)
  have g144 : ∀ x, 300000000 ≤ x → x < 375497472 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 374973184 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g143 (by decide +kernel)
  have g145 : ∀ x, 300000000 ≤ x → x < 376021760 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 375497472 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g144 (by decide +kernel)
  have g146 : ∀ x, 300000000 ≤ x → x < 376546048 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 376021760 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g145 (by decide +kernel)
  have g147 : ∀ x, 300000000 ≤ x → x < 377070336 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 376546048 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g146 (by decide +kernel)
  have g148 : ∀ x, 300000000 ≤ x → x < 377594624 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 377070336 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g147 (by decide +kernel)
  have g149 : ∀ x, 300000000 ≤ x → x < 378118912 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 377594624 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g148 (by decide +kernel)
  have g150 : ∀ x, 300000000 ≤ x → x < 378643200 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 378118912 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g149 (by decide +kernel)
  have g151 : ∀ x, 300000000 ≤ x → x < 379167488 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 378643200 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g150 (by decide +kernel)
  have g152 : ∀ x, 300000000 ≤ x → x < 379691776 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 379167488 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g151 (by decide +kernel)
  have g153 : ∀ x, 300000000 ≤ x → x < 380216064 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 379691776 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g152 (by decide +kernel)
  have g154 : ∀ x, 300000000 ≤ x → x < 380740352 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 380216064 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g153 (by decide +kernel)
  have g155 : ∀ x, 300000000 ≤ x → x < 381264640 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 380740352 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g154 (by decide +kernel)
  have g156 : ∀ x, 300000000 ≤ x → x < 381788928 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 381264640 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g155 (by decide +kernel)
  have g157 : ∀ x, 300000000 ≤ x → x < 382313216 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 381788928 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g156 (by decide +kernel)
  have g158 : ∀ x, 300000000 ≤ x → x < 382837504 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 382313216 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g157 (by decide +kernel)
  have g159 : ∀ x, 300000000 ≤ x → x < 383361792 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 382837504 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g158 (by decide +kernel)
  have g160 : ∀ x, 300000000 ≤ x → x < 383886080 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 383361792 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g159 (by decide +kernel)
  have g161 : ∀ x, 300000000 ≤ x → x < 384410368 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 383886080 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g160 (by decide +kernel)
  have g162 : ∀ x, 300000000 ≤ x → x < 384934656 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 384410368 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g161 (by decide +kernel)
  have g163 : ∀ x, 300000000 ≤ x → x < 385458944 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 384934656 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g162 (by decide +kernel)
  have g164 : ∀ x, 300000000 ≤ x → x < 385983232 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 385458944 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g163 (by decide +kernel)
  have g165 : ∀ x, 300000000 ≤ x → x < 386507520 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 385983232 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g164 (by decide +kernel)
  have g166 : ∀ x, 300000000 ≤ x → x < 387031808 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 386507520 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g165 (by decide +kernel)
  have g167 : ∀ x, 300000000 ≤ x → x < 387556096 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 387031808 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g166 (by decide +kernel)
  have g168 : ∀ x, 300000000 ≤ x → x < 388080384 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 387556096 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g167 (by decide +kernel)
  have g169 : ∀ x, 300000000 ≤ x → x < 388604672 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 388080384 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g168 (by decide +kernel)
  have g170 : ∀ x, 300000000 ≤ x → x < 389128960 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 388604672 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g169 (by decide +kernel)
  have g171 : ∀ x, 300000000 ≤ x → x < 389653248 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 389128960 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g170 (by decide +kernel)
  have g172 : ∀ x, 300000000 ≤ x → x < 390177536 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 389653248 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g171 (by decide +kernel)
  have g173 : ∀ x, 300000000 ≤ x → x < 390701824 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 390177536 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g172 (by decide +kernel)
  have g174 : ∀ x, 300000000 ≤ x → x < 391226112 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 390701824 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g173 (by decide +kernel)
  have g175 : ∀ x, 300000000 ≤ x → x < 391750400 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 391226112 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g174 (by decide +kernel)
  have g176 : ∀ x, 300000000 ≤ x → x < 392274688 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 391750400 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g175 (by decide +kernel)
  have g177 : ∀ x, 300000000 ≤ x → x < 392798976 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 392274688 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g176 (by decide +kernel)
  have g178 : ∀ x, 300000000 ≤ x → x < 393323264 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 392798976 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g177 (by decide +kernel)
  have g179 : ∀ x, 300000000 ≤ x → x < 393847552 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 393323264 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g178 (by decide +kernel)
  have g180 : ∀ x, 300000000 ≤ x → x < 394371840 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 393847552 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g179 (by decide +kernel)
  have g181 : ∀ x, 300000000 ≤ x → x < 394896128 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 394371840 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g180 (by decide +kernel)
  have g182 : ∀ x, 300000000 ≤ x → x < 395420416 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 394896128 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g181 (by decide +kernel)
  have g183 : ∀ x, 300000000 ≤ x → x < 395944704 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 395420416 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g182 (by decide +kernel)
  have g184 : ∀ x, 300000000 ≤ x → x < 396468992 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 395944704 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g183 (by decide +kernel)
  have g185 : ∀ x, 300000000 ≤ x → x < 396993280 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 396468992 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g184 (by decide +kernel)
  have g186 : ∀ x, 300000000 ≤ x → x < 397517568 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 396993280 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g185 (by decide +kernel)
  have g187 : ∀ x, 300000000 ≤ x → x < 398041856 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 397517568 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g186 (by decide +kernel)
  have g188 : ∀ x, 300000000 ≤ x → x < 398566144 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 398041856 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g187 (by decide +kernel)
  have g189 : ∀ x, 300000000 ≤ x → x < 399090432 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 398566144 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g188 (by decide +kernel)
  have g190 : ∀ x, 300000000 ≤ x → x < 399614720 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 399090432 524288 250 20000 L hl hok524288 (by norm_num) (Or.inr (by norm_num)) 300000000 g189 (by decide +kernel)
  have g191 : ∀ x, 300000000 ≤ x → x < 400000001 → ∃ p, p.Prime ∧ x < p ∧ p ≤ x + 250 := gap_step 399614720 385281 250 20000 L hl hok385281 (by norm_num) (Or.inr (by norm_num)) 300000000 g190 (by decide +kernel)
  exact g191

end A53GapB4

theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R1_H1_R1.H4 := fun x h1 h2 => A53GapB4.gapAll x h1 (by omega)
