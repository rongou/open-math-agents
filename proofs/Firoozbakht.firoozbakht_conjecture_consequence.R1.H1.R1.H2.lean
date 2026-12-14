import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1
import Mathlib
/-!
The window sieve and population-count correctness proofs are adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates below are specialized to the prime count at ninety million.

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

-/

namespace FinitePrimeEstimate



/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]


theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]


/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-! ## The sieving primes: the primes below `9487` -/

/-- The prime bitmask of `[0, 9487)`, sieved by `2, ..., 97`. -/
def smallSieve : ℕ := sieveW 0 9487 (List.range' 2 96)

theorem testBit_smallSieve {i : ℕ} (hi : i < 9487) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 96, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 9487 → p ∈ List.range' 2 96 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 96, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 9487) _ hall h2, zero_add]



/-- The primes below `9487`. -/
def ds : List ℕ := (List.range 9487).filter (fun p => smallSieve.testBit p)

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 9487 ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hp, hbit⟩ => ⟨hp, (testBit_smallSieve hp).mp hbit⟩,
    fun ⟨hp, hprime⟩ => ⟨hp, (testBit_smallSieve hp).mpr hprime⟩⟩

/-- Sieving by `ds` is exact below `9487 ^ 2`. -/
def NMax : ℕ := 9487 * 9487

def dsUp (bound : ℕ) : List ℕ := ds.filter (fun d => decide (d * d < bound))

theorem testBit_sieveW_dsUp {lo S bound : ℕ} (hB : bound ≤ NMax) (hN : lo + S ≤ bound) :
    ∀ i < S, (sieveW lo S (dsUp bound)).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ dsUp bound, 0 < d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.pos
  have h2 : ∀ d ∈ dsUp bound, 2 ≤ d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < bound → p ∈ dsUp bound := by
    intro p hp hpp
    refine List.mem_filter.mpr ⟨mem_ds.mpr ⟨?_, hp⟩, decide_eq_true hpp⟩
    by_contra hbig
    unfold NMax at hB
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < bound) _ hall h2]

def makeMasks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, w => evenMask w (2 ^ k) :: makeMasks k (2 * w)

def swarFold : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | w, m :: ms, x => swarFold (2 * w) ms ((x &&& m) + ((x >>> w) &&& m))

theorem swarFold_eq : ∀ k w x, 0 < w →
    dsum (w * 2 ^ k) 1 (swarFold w (makeMasks k w) x) = dsum w (2 ^ k) x
  | 0, w, x, _ => by simp [makeMasks, swarFold]
  | k + 1, w, x, hw => by
    simp only [makeMasks, swarFold]
    have h1 : w * 2 ^ (k + 1) = (2 * w) * 2 ^ k := by ring
    rw [h1, swarFold_eq k (2 * w) _ (by omega)]
    change dsum (2 * w) (2 ^ k) (swar w (2 ^ k) x) = dsum w (2 ^ (k + 1)) x
    rw [dsum_swar hw, show 2 ^ (k + 1) = 2 * 2 ^ k by ring]

def pcM (k : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := swarFold 1 ms x % 2 ^ (2 ^ k)

theorem pcM_eq (k x : ℕ) : pcM k (makeMasks k 1) x = dsum 1 (2 ^ k) x := by
  have h : pcM k (makeMasks k 1) x = dsum (1 * 2 ^ k) 1 (swarFold 1 (makeMasks k 1) x) := by
    rw [pcM, one_mul, dsum, dsum, add_zero]
  rw [h, swarFold_eq k 1 x (by norm_num)]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 262144`. -/
def segCountM (m12 m16 m18 : List ℕ) (B a len : ℕ) : ℕ :=
  let x := (B >>> a) % 2 ^ len
  if len ≤ 4096 then pcM 12 m12 x
  else if len ≤ 65536 then pcM 16 m16 x
  else pcM 18 m18 x

theorem segCountM_eq (B a len : ℕ) (hlen : len ≤ 262144) :
    segCountM (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1) B a len =
      Nat.count (fun i => B.testBit (a + i) = true) len := by
  unfold segCountM
  have go (k : ℕ) (hk : len ≤ 2 ^ k) :
      pcM k (makeMasks k 1) ((B >>> a) % 2 ^ len) =
        Nat.count (fun i => B.testBit (a + i) = true) len := by
    rw [pcM_eq, dsum_one_eq_count, ← count_lt_and _ hk]
    congr 1; funext i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]
  split_ifs with h1 h2
  · exact go 12 (by omega)
  · exact go 16 (by omega)
  · exact go 18 (by omega)

def stepWM (lo d M B : ℕ) : ℕ := clear B (M <<< (firstMult lo d - lo))

def sieveWM (lo S : ℕ) (dms : List (ℕ × ℕ)) : ℕ :=
  dms.foldl (fun B dm => stepWM lo dm.1 dm.2 B) (initW lo S)

theorem sieveWM_map (lo S : ℕ) (l : List ℕ) :
    sieveWM lo S (l.map fun d => (d, multMask d (tB S d))) = sieveW lo S l := by
  unfold sieveWM sieveW
  rw [List.foldl_map]
  rfl

def claimAt (p : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ 2 ^ h ≤ p ^ 256 ∧
    let u := 693147 * h
    let v := 256000000
    p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2

def endpoint (l r count h : ℕ) : Prop :=
  0 < h ∧ 2 ^ h ≤ l ^ 256 ∧
    let u := 693147 * h
    let v := 256000000
    u * v + v ^ 2 ≤ u ^ 2 ∧ r * (u * v) ≤ count * (u ^ 2 - (u * v + v ^ 2))

theorem certify {l r c h p : ℕ} (e : endpoint l r c h)
    (hl : l ≤ p) (hr : p ≤ r) (hc : c ≤ p.primeCounting) : claimAt p := by
  obtain ⟨hp, power, sub, ineq⟩ := e
  refine ⟨h, hp, power.trans (Nat.pow_le_pow_left hl 256), ?_⟩
  dsimp only
  let u := 693147 * h
  let v := 256000000
  change p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2
  have a : p * (u * v) ≤ p.primeCounting * (u ^ 2 - (u * v + v ^ 2)) :=
    (Nat.mul_le_mul_right _ hr).trans (ineq.trans (Nat.mul_le_mul_right _ hc))
  calc
    _ = p * (u * v) + p.primeCounting * (u * v + v ^ 2) := by rw [Nat.mul_assoc p]
    _ ≤ p.primeCounting * (u ^ 2 - (u * v + v ^ 2)) + p.primeCounting * (u * v + v ^ 2) :=
      Nat.add_le_add_right a _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel sub]

def RangeResult (lo hi a b : ℕ) : Prop :=
  Nat.count Nat.Prime lo = a →
    Nat.count Nat.Prime hi = b ∧ ∀ p, 1772201 ≤ p → lo ≤ p → p < hi → claimAt p

theorem join_result {lo mid hi a b c : ℕ} (h : RangeResult lo mid a b)
    (k : RangeResult mid hi b c) : RangeResult lo hi a c := by
  intro start
  obtain ⟨middle, first⟩ := h start
  obtain ⟨last, second⟩ := k middle
  exact ⟨last, fun p low left right => by
    by_cases e : p < mid
    · exact first p low left e
    · exact second p low (by omega) right⟩

def hInv (x h : ℕ) : Prop := 0 < h ∧ 2 ^ h ≤ max x 1772201 ^ 256

def nextH (l h : ℕ) : ℕ := if 2 ^ (h + 1) ≤ l ^ 256 then h + 1 else h

theorem nextH_pos {l h : ℕ} (hh : 0 < h) : 0 < nextH l h := by
  unfold nextH; split_ifs <;> omega

theorem nextH_pow {l h : ℕ} (hl : 1772201 ≤ l) (hh : hInv l h) : 2 ^ nextH l h ≤ l ^ 256 := by
  unfold nextH
  split_ifs with h2
  · exact h2
  · have hm : max l 1772201 = l := by omega
    simpa only [hm] using hh.2

/-- A certificate records the width and binary logarithm witness for each subinterval. -/
def sweepBlock (pop : ℕ → ℕ → ℕ) (lo w : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, i, c, h =>
    if i = w then some (c, h)
    else if lo + i < 1772201 then
      let len := min (w - i) (1772201 - (lo + i))
      sweepBlock pop lo w fuel (i + len) (c + pop i len) h
    else
      let l := lo + i
      let h' := nextH l h
      let u := 693147 * h'
      let v := 256000000
      let uv := u * v
      let uvv := uv + v * v
      if uvv ≤ u * u then
        let rm := c * (u * u - uvv) / uv
        if l ≤ rm then
          let len := min (w - i) (rm + 1 - l)
          sweepBlock pop lo w fuel (i + len) (c + pop i len) h'
        else none
      else none

theorem sweepBlock_sound {pop : ℕ → ℕ → ℕ} {lo w : ℕ}
    (addCount : ∀ j len, j + len ≤ w →
      Nat.count Nat.Prime (lo + (j + len)) = Nat.count Nat.Prime (lo + j) + pop j len)
    (fuel i c h c' h' : ℕ) (hi : i ≤ w) (hh : hInv (lo + i) h)
    (hs : sweepBlock pop lo w fuel i c h = some (c', h')) :
    RangeResult (lo + i) (lo + w) c c' ∧ hInv (lo + w) h' := by
  induction fuel generalizing i c h with
  | zero => simp [sweepBlock] at hs
  | succ fuel ih =>
    unfold sweepBlock at hs
    dsimp only at hs
    split_ifs at hs with heq hlt hsub hlrm <;> try exact Option.noConfusion hs
    · injection hs with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      subst heq
      exact ⟨fun h0 => ⟨h0, fun _ _ _ _ => by omega⟩, hh⟩
    · set len := min (w - i) (1772201 - (lo + i))
      have hfit : i + len ≤ w := by omega
      have hh' : hInv (lo + (i + len)) h := by
        refine ⟨hh.1, ?_⟩
        have : max (lo + (i + len)) 1772201 = max (lo + i) 1772201 := by omega
        rw [this]; exact hh.2
      obtain ⟨hr, hinv⟩ := ih (i + len) (c + pop i len) h hfit hh' hs
      refine ⟨fun start => ?_, hinv⟩
      have next := addCount i len hfit
      rw [start] at next
      obtain ⟨last, later⟩ := hr next
      exact ⟨last, fun p low left right => later p low (by omega) right⟩
    · set l := lo + i
      set h1 := nextH l h
      set u := 693147 * h1
      set v := 256000000
      set uv := u * v
      set uvv := uv + v * v
      set rm := c * (u * u - uvv) / uv
      set len := min (w - i) (rm + 1 - l)
      have hfit : i + len ≤ w := by omega
      have hpow1 : 2 ^ h1 ≤ l ^ 256 := nextH_pow (Nat.le_of_not_lt hlt) hh
      have hpos1 : 0 < h1 := nextH_pos hh.1
      have hh1 : hInv (lo + (i + len)) h1 :=
        ⟨hpos1, hpow1.trans (Nat.pow_le_pow_left (by omega) 256)⟩
      obtain ⟨hr, hinv⟩ := ih (i + len) (c + pop i len) h1 hfit hh1 hs
      refine ⟨fun start => ?_, hinv⟩
      have next := addCount i len hfit
      rw [start] at next
      obtain ⟨last, later⟩ := hr next
      refine ⟨last, fun p low left right => ?_⟩
      by_cases after : lo + (i + len) ≤ p
      · exact later p low after right
      · have hrm : rm * uv ≤ c * (u * u - uvv) := Nat.div_mul_le_self _ _
        have hpr : (lo + i + len - 1) * uv ≤ c * (u * u - uvv) :=
          (Nat.mul_le_mul_right uv (by omega)).trans hrm
        have he : endpoint l (lo + i + len - 1) c h1 := by
          refine ⟨hpos1, hpow1, ?_, ?_⟩
          · simpa only [sq] using hsub
          · simpa only [sq] using hpr
        apply certify he left (by omega)
        change c ≤ Nat.primeCounting' (p + 1)
        rw [← start]
        exact Nat.monotone_primeCounting' (by omega)

theorem oneBlock_sweep {lo w bound c h c' h' : ℕ}
    (hw : w ≤ 262144) (hB : bound ≤ NMax) (hN : lo + w ≤ bound) (hh : hInv lo h)
    (hs : sweepBlock (segCountM (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1)
        (sieveW lo w (dsUp bound))) lo w 205 0 c h = some (c', h')) :
    RangeResult lo (lo + w) c c' ∧ hInv (lo + w) h' := by
  have inc (j len : ℕ) (hj : j + len ≤ w) :
      Nat.count Nat.Prime (lo + (j + len)) =
      Nat.count Nat.Prime (lo + j) +
        segCountM (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1)
          (sieveW lo w (dsUp bound)) j len := by
    rw [← Nat.add_assoc, Nat.count_add Nat.Prime (lo + j) len, segCountM_eq _ _ _ (by omega)]
    congr 1
    exact count_congr_lt fun t ht => by
      simpa [Nat.add_assoc] using (testBit_sieveW_dsUp hB hN (j + t) (by omega)).symm
  simpa only [Nat.add_zero] using sweepBlock_sound inc 205 0 c h c' h' (Nat.zero_le _) (by simpa using hh) hs

def sweepBlocks (m12 m16 m18 : List ℕ) (dms : List (ℕ × ℕ)) (lo : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, c, h => some (c, h)
  | k + 1, c, h =>
    let B := sieveWM lo 262144 dms
    match sweepBlock (segCountM m12 m16 m18 B) lo 262144 205 0 c h with
    | none => none
    | some (c', h') => sweepBlocks m12 m16 m18 dms (lo + 262144) k c' h'

theorem sweepBlocks_sound {lo k bound c h c' h' : ℕ}
    (hB : bound ≤ NMax) (hN : lo + k * 262144 ≤ bound) (hh : hInv lo h)
    (hs : sweepBlocks (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1)
        ((dsUp bound).map fun d => (d, multMask d (tB 262144 d))) lo k c h = some (c', h')) :
    RangeResult lo (lo + k * 262144) c c' ∧ hInv (lo + k * 262144) h' := by
  induction k generalizing lo c h with
  | zero =>
    simp only [sweepBlocks, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simpa using ⟨fun h0 => ⟨h0, fun _ _ _ _ => by omega⟩, hh⟩
  | succ k ih =>
    simp only [sweepBlocks, sieveWM_map] at hs
    cases hsb : sweepBlock (segCountM (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1)
        (sieveW lo 262144 (dsUp bound))) lo 262144 205 0 c h with
    | none => rw [hsb] at hs; simp at hs
    | some p =>
      rw [hsb] at hs
      rcases p with ⟨c1, h1⟩
      obtain ⟨hr1, hh1⟩ := oneBlock_sweep (le_refl 262144) hB (by omega) hh hsb
      obtain ⟨hr2, hh2⟩ := ih (by omega) hh1 hs
      rw [show lo + (k + 1) * 262144 = lo + 262144 + k * 262144 by omega]
      exact ⟨join_result hr1 hr2, hh2⟩

def checkChunk (lo k c h c' h' : ℕ) : Bool :=
  sweepBlocks (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1)
    ((dsUp (lo + k * 262144)).map fun d => (d, multMask d (tB 262144 d))) lo k c h == some (c', h')

def Chk (lo k c h c' h' : ℕ) := PLift (checkChunk lo k c h c' h' = true)

def go (lo k c h c' h' : ℕ) (hc : checkChunk lo k c h c' h' = true := by decide +kernel) :
    Chk lo k c h c' h' := ⟨hc⟩

theorem step {lo hi k c0 c h c' h' : ℕ}
    (prev : RangeResult lo hi c0 c ∧ hInv hi h)
    (ck : Chk hi k c h c' h')
    (hB : hi + k * 262144 ≤ NMax := by decide +kernel) :
    RangeResult lo (hi + k * 262144) c0 c' ∧ hInv (hi + k * 262144) h' :=
  let ⟨hr, hh⟩ := sweepBlocks_sound hB (le_refl _) prev.2 (beq_iff_eq.mp ck.down)
  ⟨join_result prev.1 hr, hh⟩

private def ck0 := go 0 8 0 5313 155611 5375
private def ck1 := go 2097152 8 155611 5375 295947 5631
private def ck2 := go 4194304 8 295947 5631 431502 5781
private def ck3 := go 6291456 8 431502 5781 564163 5887
private def ck4 := go 8388608 8 564163 5887 694716 5970
private def ck5 := go 10485760 8 694716 5970 823749 6037
private def ck6 := go 12582912 8 823749 6037 951351 6094
private def ck7 := go 14680064 8 951351 6094 1077871 6143
private def ck8 := go 16777216 8 1077871 6143 1203569 6187
private def ck9 := go 18874368 8 1203569 6187 1328230 6226
private def ck10 := go 20971520 8 1328230 6226 1452313 6261
private def ck11 := go 23068672 8 1452313 6261 1575661 6293
private def ck12 := go 25165824 8 1575661 6293 1698416 6323
private def ck13 := go 27262976 8 1698416 6323 1820645 6350
private def ck14 := go 29360128 8 1820645 6350 1942384 6375
private def ck15 := go 31457280 8 1942384 6375 2063689 6399
private def ck16 := go 33554432 8 2063689 6399 2184255 6422
private def ck17 := go 35651584 8 2184255 6422 2304655 6443
private def ck18 := go 37748736 8 2304655 6443 2424907 6463
private def ck19 := go 39845888 8 2424907 6463 2544401 6482
private def ck20 := go 41943040 8 2544401 6482 2663655 6500
private def ck21 := go 44040192 8 2663655 6500 2782805 6517
private def ck22 := go 46137344 8 2782805 6517 2901307 6533
private def ck23 := go 48234496 8 2901307 6533 3019815 6549
private def ck24 := go 50331648 8 3019815 6549 3137912 6564
private def ck25 := go 52428800 8 3137912 6564 3255602 6579
private def ck26 := go 54525952 8 3255602 6579 3373243 6593
private def ck27 := go 56623104 8 3373243 6593 3490654 6606
private def ck28 := go 58720256 8 3490654 6606 3607791 6619
private def ck29 := go 60817408 8 3607791 6619 3724578 6632
private def ck30 := go 62914560 8 3724578 6632 3841195 6644
private def ck31 := go 65011712 8 3841195 6644 3957809 6655
private def ck32 := go 67108864 8 3957809 6655 4074043 6667
private def ck33 := go 69206016 8 4074043 6667 4190151 6678
private def ck34 := go 71303168 8 4190151 6678 4306139 6688
private def ck35 := go 73400320 8 4306139 6688 4421818 6699
private def ck36 := go 75497472 8 4421818 6699 4537276 6709
private def ck37 := go 77594624 8 4537276 6709 4652488 6719
private def ck38 := go 79691776 8 4652488 6719 4767804 6729
private def ck39 := go 81788928 8 4767804 6729 4882806 6738
private def ck40 := go 83886080 8 4882806 6738 4997564 6747
private def ck41 := go 85983232 8 4997564 6747 5112278 6756
private def ck42 := go 88080384 7 5112278 6756 5212358 6763
private def ckTail : PLift (sweepBlock (segCountM (makeMasks 12 1) (makeMasks 16 1) (makeMasks 18 1) (sieveW 89915392 84608 (dsUp 90000000))) 89915392 84608 205 0 5212358 6763 = some (5216954, 6764)) := ⟨by decide +kernel⟩

private theorem complete : RangeResult 0 90000000 0 5216954 := by
  have h0 : RangeResult 0 0 0 0 ∧ hInv 0 5313 :=
    ⟨fun h => ⟨h, fun _ _ _ _ => by omega⟩, by unfold hInv; decide +kernel⟩
  have h := step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (h0) ck0) ck1) ck2) ck3) ck4) ck5) ck6) ck7) ck8) ck9) ck10) ck11) ck12) ck13) ck14) ck15) ck16) ck17) ck18) ck19) ck20) ck21) ck22) ck23) ck24) ck25) ck26) ck27) ck28) ck29) ck30) ck31) ck32) ck33) ck34) ck35) ck36) ck37) ck38) ck39) ck40) ck41) ck42
  exact join_result h.1 (oneBlock_sweep (by decide +kernel) (by decide +kernel) (le_refl _) h.2 ckTail.down).1

end FinitePrimeEstimate

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1.H2 := by
  intro p lower upper _
  exact (FinitePrimeEstimate.complete (by rfl)).2 p lower (Nat.zero_le _) upper
