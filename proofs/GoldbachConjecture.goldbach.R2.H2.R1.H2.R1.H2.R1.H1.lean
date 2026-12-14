import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Finite theta mesh in the R2 reduction of the binary Goldbach problem.

Each sieve mask represents (b,b+L]. Its populations in intervals of width
w ≤ 1024 give rigorous upper and lower sums, using monotonicity of log
and the leading bits of the 1024th powers of the interval endpoints.
The denominator for both sums is 1024 * 1000000.

We first accumulate theta up to 49984 (the k = 0 blocks), then test
both required inequalities on every cell in the seven bands. Each block
recomputes its final two integers from its initial integers. Adjacent
blocks agree on the shared pair, starting with theta(0) = 0. The last
cell starts at 3588096 and extends beyond the cutoff to 3596288.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.lean (via LTS Wiki)
/-
The window sieve and population-count correctness proofs are adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates in the source have been adapted to the present theta ranges.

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

namespace GoldbachTheta



/- ## Bitmask of the multiples of `d` -/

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

/- ## A windowed sieve of Eratosthenes on bitmasks -/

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

/- ## Population count by SWAR -/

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


/- ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/- ## The sieving primes: the primes below `1900` -/

/-- The prime bitmask of `[0, 1900)`, sieved by `2, ..., 44`. -/
def smallSieve : ℕ := sieveW 0 1900 (List.range' 2 43)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1900) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 43, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1900 → p ∈ List.range' 2 43 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 43, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1900) _ hall h2, zero_add]



/-- The primes below `1900`. -/
def ds : List ℕ := (List.range 1900).filter (fun p => smallSieve.testBit p)

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1900 ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hp, hbit⟩ => ⟨hp, (testBit_smallSieve hp).mp hbit⟩,
    fun ⟨hp, hprime⟩ => ⟨hp, (testBit_smallSieve hp).mpr hprime⟩⟩

/-- Sieving by `ds` is exact below `1900 ^ 2`. -/
def NMax : ℕ := 1900 * 1900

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

/-- The count in a subinterval of a larger prime mask. -/
def pop (b i w : ℕ) := pcM 10 (makeMasks 10 1) ((b >>> i) % 2^w)

theorem pop_eq (b i w : ℕ) (hw : w ≤ 1024) :
    pop b i w = Nat.count (fun t => b.testBit (i+t) = true) w := by
  unfold pop
  rw [pcM_eq, dsum_one_eq_count, ← count_lt_and _ (show w ≤ 2^10 by omega)]
  congr 1
  funext t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-- A mask for the interval (base, base + length]. -/
def mask (base length : ℕ) : ℕ :=
  sieveW (base + 1) length (dsUp (base + length + 1))

theorem pop_mask {b L i w : ℕ} (hN : b + L + 1 ≤ NMax)
    (hi : i+w ≤ L) (hw : w ≤ 1024) :
    pop (mask b L) i w = Nat.count (fun t => (b+i+1+t).Prime) w := by
  rw [pop_eq _ _ _ hw]
  apply count_congr_lt
  intro t ht
  rw [mask, testBit_sieveW_dsUp hN (by omega) _ (by omega)]
  rw [show b+1+(i+t) = b+i+1+t by omega]

end GoldbachTheta

namespace GoldbachTheta
open Real

/-- Locate the leading bit by bisecting a range of 2^k positions. -/
def findBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    let q := x >>> (2^k)
    if q == 0 then findBits k x else 2^k + findBits k q

theorem bracket (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(findBits k x) ≤ x ∧ x < 2^(findBits k x + 1) := by
  induction k generalizing x with
  | zero => simp only [findBits, pow_zero, Nat.zero_add]; exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    rw [findBits, Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact ih _ hx ((Nat.div_eq_zero_iff.mp h).resolve_left hd.ne')
    · have hlo := Nat.pos_of_ne_zero h
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

def scale : ℕ := 1024 * 1000000
def lower (n : ℕ) : ℕ := 693147 * findBits 15 (n^1024)
def upper (n : ℕ) : ℕ := 693148 * (findBits 15 (n^1024) + 1)

lemma pow_bound {n : ℕ} (h : n < 2^32) (e : ℕ) (he : e ≠ 0) :
    n^e < 2^(32 * e) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left h he) (pow_mul 2 32 e).symm

lemma log_bracket (n : ℕ) (hn : 0 < n) (hn' : n ≤ 3610000) :
    (lower n : ℝ) ≤ scale * log n ∧ scale * log n ≤ upper n := by
  have bound : n^1024 < 2^(2^15) := by
    have h : n < 2^32 := by omega
    exact pow_bound h 1024 (by decide)
  obtain ⟨hlo,hhi⟩ := bracket 15 (n^1024) (by positivity) bound
  set u := findBits 15 (n^1024)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ (n:ℝ)^1024 by exact_mod_cast hlo)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^1024)
    (show (n:ℝ)^1024 ≤ 2^(u+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h1 h2
  have l2 : (693147:ℝ)/1000000 ≤ log 2 := by linarith [log_two_gt_d9]
  have u2 : log 2 ≤ (693148:ℝ)/1000000 := by linarith [log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) u)
  have h4 := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α := ℝ) (u+1))
  unfold lower upper scale
  rw [← show findBits 15 (n^1024) = u from rfl] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

end GoldbachTheta

namespace GoldbachTheta
open Real Finset

def Encl (a l u : ℕ) : Prop :=
  (l : ℝ) ≤ (scale : ℝ) * Chebyshev.theta a ∧ (scale : ℝ) * Chebyshev.theta a ≤ (u : ℝ)

theorem encl_zero : Encl 0 0 0 := by
  simp [Encl, Chebyshev.theta]

theorem theta_add (a w : ℕ) :
    Chebyshev.theta ((a+w : ℕ) : ℝ) = Chebyshev.theta a +
      ∑ t ∈ (range w).filter (fun t => (a+1+t).Prime), log (a+1+t : ℕ) := by
  simp only [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero,
    sum_filter]
  rw [show a+w+1 = a+1+w by omega, sum_range_add]

theorem encl_step {a w c l u : ℕ} (hw : 0 < w) (ha : a+w ≤ 3610000)
    (hc : c = Nat.count (fun t => (a+1+t).Prime) w) (h : Encl a l u) :
    Encl (a+w) (l + c * lower (a+1)) (u + c * upper (a+w)) := by
  let S := (range w).filter (fun t => (a+1+t).Prime)
  have hcard : c = S.card := hc.trans (Nat.count_eq_card_filter_range _ _)
  have hl := (log_bracket (a+1) (by omega) (by omega)).1
  have hu := (log_bracket (a+w) (by omega) ha).2
  have hs : (0:ℝ) ≤ scale := by positivity
  have hl' : (∑ _t ∈ S, (lower (a+1) : ℝ)) ≤ ∑ t ∈ S, (scale : ℝ)*log (a+1+t : ℕ) := by
    refine sum_le_sum fun t _ => hl.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) ?_) hs)
    exact_mod_cast Nat.le_add_right (a+1) t
  have hu' : (∑ t ∈ S, (scale : ℝ)*log (a+1+t : ℕ)) ≤ ∑ _t ∈ S, (upper (a+w) : ℝ) := by
    refine sum_le_sum fun t ht => le_trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) ?_) hs) hu
    have : t < w := mem_range.mp (mem_filter.mp ht).1
    exact_mod_cast (show a+1+t ≤ a+w by omega)
  rw [sum_const, nsmul_eq_mul, ← hcard] at hl' hu'
  unfold Encl
  rw [theta_add, mul_add, mul_sum]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add u, Nat.cast_mul]
  exact ⟨add_le_add h.1 hl', add_le_add h.2 hu'⟩

def Cell (a s k : ℕ) : Prop :=
  (k : ℝ) * (((a+s : ℕ) : ℝ) - Chebyshev.theta a) ≤ a ∧
  (k : ℝ) * (Chebyshev.theta ((a+s : ℕ) : ℝ) - a) ≤ a

def Bounds (a s k l u' : ℕ) : Prop :=
  k * ((a+s) * scale) ≤ k * l + a * scale ∧ k * u' ≤ (k+1) * (a * scale)

instance (a s k l u' : ℕ) : Decidable (Bounds a s k l u') := by
  unfold Bounds
  infer_instance

theorem cell_of_bounds {a s k l u l' u' : ℕ} (h : Encl a l u)
    (h' : Encl (a+s) l' u') (hb : Bounds a s k l u') : Cell a s k := by
  have hs : (0:ℝ) < scale := by unfold scale; positivity
  have hl := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) k)
  have hu := mul_le_mul_of_nonneg_left h'.2 (Nat.cast_nonneg (α := ℝ) k)
  obtain ⟨hb₁,hb₂⟩ := hb
  have h₁ : (k:ℝ) * (((a+s : ℕ):ℝ) * scale) ≤ (k:ℝ) * l + (a:ℝ) * scale := by
    exact_mod_cast hb₁
  have h₂ : (k:ℝ) * u' ≤ ((k:ℝ)+1) * ((a:ℝ) * scale) := by exact_mod_cast hb₂
  constructor
  · apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hl,h₁]
  · apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hu,h₂]

end GoldbachTheta

namespace GoldbachTheta

/-- Enclose one interval by multiplying its population by bounds on its endpoint logs. -/
def update (bits b w i l u : ℕ) : ℕ × ℕ :=
  let c := pop bits i w
  (l + c * lower (b+i+1), u + c * upper (b+i+w))

abbrev Update := ℕ → ℕ → ℕ → ℕ × ℕ

/-- Advance through m subintervals of width w, reusing one prime mask. -/
def advance (step : Update) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, l, u => (l,u)
  | m+1, i, l, u =>
    let z := step i l u
    advance step w m (i+w) z.1 z.2

/-- Check both endpoints of each successive grid cell, carrying bounds for theta. -/
def sweep (step : Update) (b w m k : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, l, u => some (l,u)
  | n+1, i, l, u =>
    let z := advance step w m i l u
    if Bounds (b+i) (m*w) k l z.2 then
      sweep step b w m k n (i+m*w) z.1 z.2
    else none

def Valid (a e s k : ℕ) : Prop :=
  ∀ x, s ∣ x → a ≤ x → x < e → Cell x s k

def Block (a e s k l u l' u' : ℕ) : Prop :=
  Encl a l u → Encl e l' u' ∧ Valid a e s k

theorem join {a b c s k l u l' u' l'' u'' : ℕ}
    (h : Block a b s k l u l' u') (h' : Block b c s k l' u' l'' u'') :
    Block a c s k l u l'' u'' := by
  intro he
  obtain ⟨hf, hx⟩ := h he
  obtain ⟨hg, hy⟩ := h' hf
  refine ⟨hg, fun x hd hl hu => ?_⟩
  rcases lt_or_ge x b with hxb | hbx
  · exact hx x hd hl hxb
  · exact hy x hd hbx hu

def Good (step : Update) (b L w : ℕ) : Prop :=
  ∀ i l u, i+w ≤ L → Encl (b+i) l u → Encl (b+(i+w)) (step i l u).1 (step i l u).2

theorem reindex {a x l u : ℕ} (e : a = x) (h : Encl a l u) : Encl x l u := e ▸ h

theorem update_good {b L w : ℕ} (hN : b+L+1 ≤ NMax) (hw : 0 < w) (hw' : w ≤ 1024) :
    Good (update (mask b L) b w) b L w := by
  intro i l u hi h
  have ha : b+i+w ≤ 3610000 := by unfold NMax at hN; omega
  have hc := pop_mask hN hi hw'
  exact reindex (Nat.add_assoc b i w) (encl_step hw ha hc h)

theorem advance_sound {step : Update} {b L w : ℕ} (hp : Good step b L w)
    (m i l u : ℕ) (hi : i + m*w ≤ L) (h : Encl (b+i) l u) :
    let z := advance step w m i l u
    Encl (b+i + m*w) z.1 z.2 := by
  induction m generalizing i l u with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact h
  | succ m ih =>
    rw [Nat.succ_mul] at hi
    have heq : b+i+(m*w+w) = b+(i+w)+m*w := by omega
    have hi' : i+w+m*w ≤ L := by omega
    have he := hp i l u (by omega) h
    rw [Nat.succ_mul, heq]
    exact ih _ _ _ hi' he

theorem sweep_sound {step : Update} {b L w m k : ℕ} (hp : Good step b L w)
    (n i l u l' u' : ℕ) (hi : i + n*(m*w) ≤ L)
    (hd : m*w ∣ b+i)
    (hc : sweep step b w m k n i l u = some (l',u')) :
    Block (b+i) (b+i+n*(m*w)) (m*w) k l u l' u' := by
  induction n generalizing i l u with
  | zero =>
    simp only [sweep, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    simp only [Nat.zero_mul, Nat.add_zero]
    exact fun h => ⟨h, fun x _ hx hx' => absurd hx' (Nat.not_lt_of_ge hx)⟩
  | succ n ih =>
    intro he
    rw [Nat.succ_mul] at hi
    have hf := advance_sound hp m i l u (by omega) he
    rw [sweep] at hc
    dsimp only at hc hf
    split_ifs at hc with hb
    · have hx := cell_of_bounds he hf hb
      have hd' : m*w ∣ b+(i+m*w) := by rw [← Nat.add_assoc]; exact dvd_add hd dvd_rfl
      rw [Nat.add_assoc b i (m*w)] at hf
      obtain ⟨hg, hy⟩ := ih (i+m*w) _ _ (by omega) hd' hc hf
      rw [Nat.succ_mul, show b+i+(n*(m*w)+m*w) = b+(i+m*w)+n*(m*w) by omega]
      refine ⟨hg, fun x hx' hl hu => ?_⟩
      rcases hl.eq_or_lt with rfl | hlt
      · exact hx
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hx' hd)
        exact hy x hx' (by omega) hu

theorem block_sound {b k l u l' u' : ℕ} (n m w : ℕ)
    (hN : b+n*(m*w)+1 ≤ NMax) (hw : 0 < w) (hw' : w ≤ 1024)
    (hd : m*w ∣ b)
    (hc : sweep (update (mask b (n*(m*w))) b w) b w m k n 0 l u = some (l',u')) :
    Block b (b+n*(m*w)) (m*w) k l u l' u' := by
  have hp := update_good hN hw hw'
  simpa only [Nat.add_zero] using
    (sweep_sound hp n 0 l u l' u' (by omega) (by simpa using hd) hc)

end GoldbachTheta

namespace GoldbachTheta

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part0 : Block 0 1024 4 0 0 0 1004165524635 1011223913128 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part1 : Block 1024 2048 4 0 1004165524635 1011223913128 2029627990845 2037069783316 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part2 : Block 2048 3072 4 0 2029627990845 2037069783316 3072999989241 3080692820260 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part3 : Block 3072 4096 4 0 3072999989241 3080692820260 4120357582887 4128245313216 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part4 : Block 4096 5120 4 0 4120357582887 4128245313216 5165547705864 5173601220160 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part5 : Block 5120 6144 4 0 5165547705864 5173601220160 6191482898328 6199679294928 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part6 : Block 6144 7168 4 0 6191482898328 6199679294928 7227858964053 7236189940244 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part7 : Block 7168 8192 4 0 7227858964053 7236189940244 8253734545875 8262190382436 := by
  exact block_sound 256 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part8 : Block 8192 16384 32 0 8253734545875 8262190382436 16639851157839 16651278141824 := by
  exact block_sound 256 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part9 : Block 16384 24576 32 0 16639851157839 16651278141824 25020139096680 25033448977320 := by
  exact block_sound 256 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part10 : Block 24576 32768 32 0 25020139096680 25033448977320 33288225944337 33302962468376 := by
  exact block_sound 256 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part11 : Block 32768 40960 32 0 33288225944337 33302962468376 41640018610008 41655979498992 := by
  exact block_sound 256 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part12 : Block 40960 49152 32 0 41640018610008 41655979498992 50009720114718 50026760526552 := by
  exact block_sound 256 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part13 : Block 49152 49984 32 0 50009720114718 50026760526552 50884219323210 50901366355176 := by
  exact block_sound 26 1 32 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part14 : Block 49984 65536 64 114 50884219323210 50901366355176 66729041269254 66748795216216 := by
  exact block_sound 243 1 64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part15 : Block 65536 81920 64 132 66729041269254 66748795216216 83561275376943 83583338223500 := by
  exact block_sound 256 1 64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part16 : Block 81920 98304 64 132 83561275376943 83583338223500 100263938129628 100288041440572 := by
  exact block_sound 256 1 64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part17 : Block 98304 114688 64 132 100263938129628 100288041440572 116938776575439 116964742171592 := by
  exact block_sound 256 1 64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part18 : Block 114688 131072 64 132 116938776575439 116964742171592 133796958641073 133824666872340 := by
  exact block_sound 256 1 64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part19 : Block 131072 196608 256 144 133796958641073 133824666872340 200790619867929 200831027567580 := by
  exact block_sound 256 1 256 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part20 : Block 196608 262144 256 144 200790619867929 200831027567580 267700591912299 267750850814464 := by
  exact block_sound 256 1 256 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part21 : Block 262144 393216 512 162 267700591912299 267750850814464 402007777446366 402082197091288 := by
  exact block_sound 256 1 512 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part22 : Block 393216 524288 512 162 402007777446366 402082197091288 536187685248852 536280797901484 := by
  exact block_sound 256 1 512 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part23 : Block 524288 655360 2048 174 536187685248852 536280797901484 670012229754231 670129850413612 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part24 : Block 655360 786432 2048 174 670012229754231 670129850413612 804211524185160 804350295089880 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part25 : Block 786432 917504 2048 174 804211524185160 804350295089880 938441104287960 938598535694096 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part26 : Block 917504 1048576 2048 174 938441104287960 938598535694096 1072344504661794 1072518860456176 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part27 : Block 1048576 1179648 2048 192 1072344504661794 1072518860456176 1206925619810820 1207115574979060 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part28 : Block 1179648 1310720 2048 192 1206925619810820 1207115574979060 1340871340967886 1341075706537632 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part29 : Block 1310720 1441792 2048 192 1340871340967886 1341075706537632 1475036731499604 1475254786913852 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part30 : Block 1441792 1572864 2048 192 1475036731499604 1475254786913852 1609220351104275 1609451428887800 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part31 : Block 1572864 1703936 2048 192 1609220351104275 1609451428887800 1743210885601185 1743454342234080 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part32 : Block 1703936 1835008 2048 192 1743210885601185 1743454342234080 1877422582511385 1877677924791344 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part33 : Block 1835008 1966080 2048 192 1877422582511385 1877677924791344 2011855801578168 2012122662456340 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part34 : Block 1966080 2097152 2048 192 2011855801578168 2012122662456340 2145794013180636 2146071996155368 := by
  exact block_sound 64 2 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part35 : Block 2097152 2228224 8192 210 2145794013180636 2146071996155368 2280024775099071 2280313496588432 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part36 : Block 2228224 2359296 8192 210 2280024775099071 2280313496588432 2413732544436213 2414031761083884 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part37 : Block 2359296 2490368 8192 210 2413732544436213 2414031761083884 2547797872267011 2548107259502428 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part38 : Block 2490368 2621440 8192 210 2547797872267011 2548107259502428 2682071491464456 2682390875607972 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part39 : Block 2621440 2752512 8192 210 2682071491464456 2682390875607972 2816360465947392 2816689642542500 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part40 : Block 2752512 2883584 8192 210 2816360465947392 2816689642542500 2950899431520495 2951238259525664 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part41 : Block 2883584 3014656 8192 210 2950899431520495 2951238259525664 3085027798991502 3085376071949408 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part42 : Block 3014656 3145728 8192 210 3085027798991502 3085376071949408 3218767815606525 3219125375612300 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part43 : Block 3145728 3276800 8192 210 3218767815606525 3219125375612300 3354091743124395 3354458461458168 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part44 : Block 3276800 3407872 8192 210 3354091743124395 3354458461458168 3487901300405340 3488276957927012 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part45 : Block 3407872 3538944 8192 210 3487901300405340 3488276957927012 3620803001471565 3621187446458260 := by
  exact block_sound 16 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem part46 : Block 3538944 3596288 8192 210 3620803001471565 3621187446458260 3679292913495381 3679681138730340 := by
  exact block_sound 7 8 1024 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem band0 : Block 0 8192 4 0 0 0 8253734545875 8262190382436 :=
  (join (join (join part0 part1) (join part2 part3)) (join (join part4 part5) (join part6 part7)))

theorem band1 : Block 8192 49984 32 0 8253734545875 8262190382436 50884219323210 50901366355176 :=
  (join (join part8 (join part9 part10)) (join part11 (join part12 part13)))

theorem band2 : Block 49984 65536 64 114 50884219323210 50901366355176 66729041269254 66748795216216 :=
  part14

theorem band3 : Block 65536 131072 64 132 66729041269254 66748795216216 133796958641073 133824666872340 :=
  (join (join part15 part16) (join part17 part18))

theorem band4 : Block 131072 262144 256 144 133796958641073 133824666872340 267700591912299 267750850814464 :=
  (join part19 part20)

theorem band5 : Block 262144 524288 512 162 267700591912299 267750850814464 536187685248852 536280797901484 :=
  (join part21 part22)

theorem band6 : Block 524288 1048576 2048 174 536187685248852 536280797901484 1072344504661794 1072518860456176 :=
  (join (join part23 part24) (join part25 part26))

theorem band7 : Block 1048576 2097152 2048 192 1072344504661794 1072518860456176 2145794013180636 2146071996155368 :=
  (join (join (join part27 part28) (join part29 part30)) (join (join part31 part32) (join part33 part34)))

theorem band8 : Block 2097152 3596288 8192 210 2145794013180636 2146071996155368 3679292913495381 3679681138730340 :=
  (join (join (join part35 (join part36 part37)) (join part38 (join part39 part40))) (join (join part41 (join part42 part43)) (join part44 (join part45 part46))))

end GoldbachTheta

open GoldbachTheta

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H1 := by
  have h0 := (band0 encl_zero).1
  have h1 := (band1 h0).1
  obtain ⟨h2, v2⟩ := band2 h1
  obtain ⟨h3, v3⟩ := band3 h2
  obtain ⟨h4, v4⟩ := band4 h3
  obtain ⟨h5, v5⟩ := band5 h4
  obtain ⟨h6, v6⟩ := band6 h5
  obtain ⟨h7, v7⟩ := band7 h6
  have v8 := (band8 h7).2
  intro a s k hd ha
  rcases ha with ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ |
    ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩
  · exact v2 a hd hl hu
  · exact v3 a hd hl hu
  · exact v4 a hd hl hu
  · exact v5 a hd hl hu
  · exact v6 a hd hl hu
  · exact v7 a hd hl hu
  · exact v8 a hd hl (by omega)
