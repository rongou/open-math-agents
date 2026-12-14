import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2
import Mathlib

/-!
Vacuity of the large-power-of-three case. Write the odd number as `3 ^ a * m` with `m`
coprime to three. Abundance of the number and deficiency of its proper divisor obtained by
removing one factor three force `a = 22`, `m ≤ (10 ^ 21 - 1) / 3 ^ 22` and
`4 m + 1 ≤ 3 σ(m) ≤ 4 m + 4`. A reflective branch-and-bound search over the increasing
odd prime coordinates of `m` (size cut, abundancy-limit cut, lower cut, an exact
solve for an exponent-one last prime and enumeration of higher last exponents) shows that
no such `m` exists with the prescribed number of prime factors.
The coordinate infrastructure follows the merged proof of the sibling leaf
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.
-/

namespace OMAW_E470V

open Finset

abbrev Coordinates := List (ℕ × ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_nil : number [] = 1 := rfl

theorem divisorSum_cons (x : ℕ × ℕ) (xs : Coordinates) :
    divisorSum (x :: xs) = powerSum x.1 x.2 * divisorSum xs := rfl

theorem divisorSum_nil : divisorSum [] = 1 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean (via LTS Wiki)
theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-! ### Elementary facts about the coordinates -/

theorem powerSum_succ' (q e : ℕ) : powerSum q (e + 1) = powerSum q e * q + 1 := by
  rw [powerSum_eq_sum, powerSum_eq_sum, Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

theorem powerSum_one (q : ℕ) : powerSum q 1 = q + 1 := by
  have h : powerSum q 1 = powerSum q 0 * q + 1 := powerSum_succ' q 0
  rw [h, show powerSum q 0 = 1 from rfl, one_mul]

theorem powerSum_two (q : ℕ) : powerSum q 2 = q * q + q + 1 := by
  have h : powerSum q 2 = powerSum q 1 * q + 1 := powerSum_succ' q 1
  rw [h, powerSum_one]
  ring

theorem powerSum_pos (q e : ℕ) : 1 ≤ powerSum q e := by
  induction e with
  | zero => exact le_of_eq rfl
  | succ e ih =>
    have h : powerSum q (e + 1) = powerSum q e + q ^ (e + 1) := rfl
    rw [h]
    omega

theorem pow_le_powerSum (q e : ℕ) : q ^ e ≤ powerSum q e := by
  cases e with
  | zero => exact le_of_eq rfl
  | succ e =>
    have h : powerSum q (e + 1) = powerSum q e + q ^ (e + 1) := rfl
    rw [h]
    exact Nat.le_add_left _ _

theorem pow_add_one_le_powerSum (q : ℕ) {e : ℕ} (he : 1 ≤ e) : q ^ e + 1 ≤ powerSum q e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h : powerSum q (k + 1) = powerSum q k + q ^ (k + 1) := rfl
  have h1 := powerSum_pos q k
  rw [h]
  omega

theorem powerSum_three (c : ℕ) : 2 * powerSum 3 c + 1 = 3 * 3 ^ c := by
  induction c with
  | zero => exact rfl
  | succ c ih =>
    have h : powerSum 3 (c + 1) = powerSum 3 c + 3 ^ (c + 1) := rfl
    rw [h, pow_succ]
    omega

theorem tailFits_number_pos {p : ℕ} {ys : Coordinates} (h : TailFits p ys) : 0 < number ys := by
  induction ys generalizing p with
  | nil => exact Nat.one_pos
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, hprime, _, _, ht⟩ := h
    rw [number_cons]
    exact Nat.mul_pos (pow_pos hprime.pos _) (ih ht)

theorem number_le_divisorSum {p : ℕ} {ys : Coordinates} (h : TailFits p ys) :
    number ys ≤ divisorSum ys := by
  induction ys generalizing p with
  | nil => exact le_of_eq rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, _, ht⟩ := h
    rw [number_cons, divisorSum_cons]
    exact Nat.mul_le_mul (pow_le_powerSum q e) (ih ht)

theorem number_lt_divisorSum {p : ℕ} {ys : Coordinates} (h : TailFits p ys) (hne : ys ≠ []) :
    number ys + 1 ≤ divisorSum ys := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, hprime, _, he, ht⟩ := h
    have h1 : q ^ e + 1 ≤ powerSum q e := pow_add_one_le_powerSum q he
    have h2 : number ys ≤ divisorSum ys := number_le_divisorSum ht
    have h3 : 0 < number ys := tailFits_number_pos ht
    have h4 := Nat.mul_le_mul h1 h2
    rw [number_cons, divisorSum_cons]
    show q ^ e * number ys + 1 ≤ powerSum q e * divisorSum ys
    linarith

theorem upper_nat {lo : ℕ} {ys : Coordinates} (hlo : 1 < lo) (h : TailFits lo ys) :
    divisorSum ys * tailDen lo ys.length ≤ tailNum lo ys.length * number ys := by
  have hq := tail_prod_upper hlo h
  rw [coordinate_index_eq, tailUpper_eq hlo] at hq
  have hN : (0 : ℚ) < (number ys : ℚ) := by exact_mod_cast tailFits_number_pos h
  have hD : (0 : ℚ) < (tailDen lo ys.length : ℚ) := by exact_mod_cast tail_den_pos hlo _
  rw [div_le_div_iff₀ hN hD] at hq
  exact_mod_cast hq

/-! ### The reflective search -/

def mMax : ℕ := 31866355453

def Bad (X Y : ℕ) : Prop := X ≤ mMax ∧ 4 * X + 1 ≤ 3 * Y ∧ 3 * Y ≤ 4 * X + 4

def badB (X Y : ℕ) : Bool :=
  decide (X ≤ mMax) && decide (4 * X + 1 ≤ 3 * Y) && decide (3 * Y ≤ 4 * X + 4)

theorem badB_of_Bad {X Y : ℕ} (h : Bad X Y) : badB X Y = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [badB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h1, h2⟩, h3⟩

def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def smallFactor (q : ℕ) : Bool :=
  smallPrimes.any (fun d => decide (d < q) && decide (q % d = 0))

theorem not_prime_of_smallFactor {q : ℕ} (h : smallFactor q = true) : ¬ q.Prime := by
  intro hq
  unfold smallFactor at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, hdq⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdq
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdq.2
  have h2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  rcases hq.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

def lastLo (P S lo : ℕ) : ℕ := max ((3 * S - 4) / (4 * P - 3 * S)) lo

def lastHi (P S : ℕ) : ℕ := min ((3 * S - 1) / (4 * P - 3 * S)) (mMax / P)

def lastOneOk (P S lo : ℕ) : Bool :=
  decide (0 < P) &&
    (if 4 * P ≤ 3 * S then decide (4 < 3 * S)
     else (List.range' (lastLo P S lo) (lastHi P S + 1 - lastLo P S lo)).all
        (fun q => !badB (P * q) (S * (q + 1))))

theorem lastOneOk_sound {P S lo q : ℕ} (h : lastOneOk P S lo = true) (hlq : lo ≤ q)
    (hbad : Bad (P * q) (S * (q + 1))) : False := by
  unfold lastOneOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hP, h⟩ := h
  obtain ⟨hb1, hb2, hb3⟩ := hbad
  by_cases hc : 4 * P ≤ 3 * S
  · rw [if_pos hc, decide_eq_true_eq] at h
    have k := Nat.mul_le_mul_right q hc
    linarith
  · rw [if_neg hc, List.all_eq_true] at h
    obtain ⟨G, hGdef⟩ : ∃ G, 4 * P - 3 * S = G := ⟨_, rfl⟩
    have hG : 0 < G := by omega
    have hGe : G + 3 * S = 4 * P := by omega
    have k : (G + 3 * S) * q = 4 * P * q := by rw [hGe]
    have hq1 : q * G + 1 ≤ 3 * S := by linarith
    have hq2 : 3 * S ≤ q * G + 4 := by linarith
    have hcomm : G * q = q * G := Nat.mul_comm G q
    have hhi1 : q ≤ (3 * S - 1) / G :=
      (Nat.le_div_iff_mul_le hG).mpr (Nat.le_sub_of_add_le hq1)
    have hhi2 : q ≤ mMax / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; exact hb1)
    have hlo1 : (3 * S - 4) / G ≤ q := Nat.div_le_of_le_mul (by omega)
    have a1 : lastLo P S lo ≤ q := by
      unfold lastLo
      rw [hGdef]
      exact max_le hlo1 hlq
    have a2 : q ≤ lastHi P S := by
      unfold lastHi
      rw [hGdef]
      exact le_min hhi1 hhi2
    have hmem : q ∈ List.range' (lastLo P S lo) (lastHi P S + 1 - lastLo P S lo) := by
      rw [List.mem_range'_1]
      omega
    have hq : (!badB (P * q) (S * (q + 1))) = true := h q hmem
    rw [badB_of_Bad ⟨hb1, hb2, hb3⟩] at hq
    exact absurd hq (by decide)

/-- `Good P S lo r`: no increasing odd prime tail with `r` coordinates, all primes at least
`lo`, makes the scaled pair bad. -/
def Good (P S lo r : ℕ) : Prop :=
  ∀ ys : Coordinates, TailFits lo ys → ys.length = r →
    Bad (P * number ys) (S * divisorSum ys) → False

/-- `PowAt P S lo r pe se`: when `pe = lo ^ e` and `se = σ(lo ^ e)`, no exponent at least `e`
of the prime `lo`, followed by a tail of `r` coordinates, gives a bad pair. -/
def PowAt (P S lo r pe se : ℕ) : Prop :=
  ∀ e, 1 ≤ e → pe = lo ^ e → se = powerSum lo e → ∀ e', e ≤ e' →
    ∀ rest : Coordinates, TailFits (lo + 2) rest → rest.length = r →
      Bad (P * (lo ^ e' * number rest)) (S * (powerSum lo e' * divisorSum rest)) → False

/-- `Last2 P S lo`: no single last prime at least `lo` with exponent at least two. -/
def Last2 (P S lo : ℕ) : Prop :=
  ∀ q e, lo ≤ q → q.Prime → Odd q → 2 ≤ e → Bad (P * q ^ e) (S * powerSum q e) → False

def Sem (mode P S lo r pe se : ℕ) : Prop :=
  (mode = 0 → Good P S lo r) ∧ (mode = 1 → 0 < lo → PowAt P S lo r pe se) ∧
    (mode = 2 → Last2 P S lo)

theorem good_of_branch {P S lo r : ℕ} (hr : 2 ≤ r) (hpar : lo % 2 = 1) (hlo : 3 ≤ lo)
    (hfirst : smallFactor lo = true ∨ PowAt P S lo (r - 1) lo (lo + 1))
    (hrest : Good P S (lo + 2) r) : Good P S lo r := by
  intro ys hfit hlen hbad
  rcases ys with _ | ⟨⟨q, e⟩, rest⟩
  · have h0 : ([] : Coordinates).length = 0 := rfl
    omega
  · obtain ⟨hlq, h2q, hq, hodd, he, ht⟩ := hfit
    have hlen1 : ((q, e) :: rest).length = rest.length + 1 := rfl
    have hlen' : rest.length = r - 1 := by omega
    by_cases hql : q = lo
    · rcases hfirst with hsf | hpow
      · exact not_prime_of_smallFactor hsf (hql ▸ hq)
      · rw [hql] at hbad ht
        exact hpow 1 le_rfl (pow_one lo).symm (powerSum_one lo).symm e he rest ht hlen' hbad
    · have hq2 : lo + 2 ≤ q := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact hrest ((q, e) :: rest) ⟨hq2, h2q, hq, hodd, he, ht⟩ hlen hbad

theorem pow_of_branch {P S lo r pe se : ℕ} (hlo : 0 < lo)
    (hchild : Good (P * pe) (S * se) (lo + 2) r)
    (hnext : mMax < P * pe * lo ∨ PowAt P S lo r (pe * lo) (se * lo + 1)) :
    PowAt P S lo r pe se := by
  intro e he hpe hse e' hee' rest hfit hlen hbad
  subst hpe
  subst hse
  rcases Nat.eq_or_lt_of_le hee' with heq | hlt
  · subst heq
    apply hchild rest hfit hlen
    simpa only [mul_assoc] using hbad
  · rcases hnext with hb | hrec
    · have hN : 1 ≤ number rest := tailFits_number_pos hfit
      have k1 : lo ^ (e + 1) ≤ lo ^ e' := Nat.pow_le_pow_right hlo hlt
      have k2 : lo ^ e' * 1 ≤ lo ^ e' * number rest := Nat.mul_le_mul_left (lo ^ e') hN
      rw [Nat.mul_one] at k2
      have k3 : P * lo ^ (e + 1) ≤ P * (lo ^ e' * number rest) :=
        Nat.mul_le_mul_left P (k1.trans k2)
      have k0 : P * lo ^ e * lo = P * lo ^ (e + 1) := by rw [pow_succ, Nat.mul_assoc]
      rw [k0] at hb
      exact absurd (hb.trans_le (k3.trans hbad.1)) (lt_irrefl _)
    · exact hrec (e + 1) (by omega) (by rw [pow_succ]) (by rw [powerSum_succ'])
        e' hlt rest hfit hlen hbad

def step0 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P S lo r : ℕ) : Bool :=
  if r = 0 then !badB P S
  else if r = 1 then lastOneOk P S lo && g 2 P S lo 1 0 0
  else if lo % 2 = 0 ∨ lo < 3 then false
  else if mMax < P * tailMinimum lo r then true
  else if 3 * S * tailNum lo r ≤ 4 * P * tailDen lo r then true
  else if 4 * P ≤ 3 * S ∧ 4 < 3 * S then true
  else (smallFactor lo || g 1 P S lo (r - 1) lo (lo + 1)) && g 0 P S (lo + 2) r 0 0

def step1 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P S lo r pe se : ℕ) : Bool :=
  g 0 (P * pe) (S * se) (lo + 2) r 0 0 &&
    (decide (mMax < P * pe * lo) || g 1 P S lo r (pe * lo) (se * lo + 1))

def step2 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P S lo : ℕ) : Bool :=
  if lo % 2 = 0 ∨ lo < 3 then false
  else if mMax < P * lo * lo then true
  else (smallFactor lo || g 1 P S lo 0 (lo * lo) (lo * lo + lo + 1)) && g 2 P S (lo + 2) 1 0 0

def stepAll (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (mode P S lo r pe se : ℕ) : Bool :=
  if mode = 0 then step0 g P S lo r
  else if mode = 1 then step1 g P S lo r pe se
  else step2 g P S lo

def runCheck : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, mode, P, S, lo, r, pe, se =>
    if mode = 0 then
      (if r = 0 then !badB P S
      else if r = 1 then lastOneOk P S lo && runCheck f 2 P S lo 1 0 0
      else if lo % 2 = 0 ∨ lo < 3 then false
      else if mMax < P * tailMinimum lo r then true
      else if 3 * S * tailNum lo r ≤ 4 * P * tailDen lo r then true
      else if 4 * P ≤ 3 * S ∧ 4 < 3 * S then true
      else (smallFactor lo || runCheck f 1 P S lo (r - 1) lo (lo + 1)) && runCheck f 0 P S (lo + 2) r 0 0)
    else if mode = 1 then
      (runCheck f 0 (P * pe) (S * se) (lo + 2) r 0 0 &&
        (decide (mMax < P * pe * lo) || runCheck f 1 P S lo r (pe * lo) (se * lo + 1)))
    else
      (if lo % 2 = 0 ∨ lo < 3 then false
      else if mMax < P * lo * lo then true
      else (smallFactor lo || runCheck f 1 P S lo 0 (lo * lo) (lo * lo + lo + 1)) &&
        runCheck f 2 P S (lo + 2) 1 0 0)

theorem runCheck_succ (f mode P S lo r pe se : ℕ) :
    runCheck (f + 1) mode P S lo r pe se = stepAll (runCheck f) mode P S lo r pe se := rfl

theorem step0_sound {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hg : ∀ mode P S lo r pe se, g mode P S lo r pe se = true → Sem mode P S lo r pe se)
    {P S lo r : ℕ} (h : step0 g P S lo r = true) : Good P S lo r := by
  unfold step0 at h
  by_cases h0 : r = 0
  · rw [if_pos h0] at h
    subst h0
    intro ys hfit hlen hbad
    have hys : ys = [] := List.length_eq_zero_iff.mp hlen
    subst hys
    rw [number_nil, divisorSum_nil, Nat.mul_one, Nat.mul_one] at hbad
    rw [badB_of_Bad hbad] at h
    exact absurd h (by decide)
  rw [if_neg h0] at h
  by_cases h1 : r = 1
  · rw [if_pos h1, Bool.and_eq_true] at h
    subst h1
    obtain ⟨hlast, hg2⟩ := h
    have hL2 : Last2 P S lo := (hg _ _ _ _ _ _ _ hg2).2.2 rfl
    intro ys hfit hlen hbad
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
    subst hy
    obtain ⟨q, e⟩ := y
    obtain ⟨hlq, _, hq, hodd, he, _⟩ := hfit
    have hN : number [(q, e)] = q ^ e := by rw [number_cons, number_nil, Nat.mul_one]
    have hS : divisorSum [(q, e)] = powerSum q e := by
      rw [divisorSum_cons, divisorSum_nil, Nat.mul_one]
    rw [hN, hS] at hbad
    by_cases he1 : e = 1
    · subst he1
      rw [pow_one, powerSum_one] at hbad
      exact lastOneOk_sound hlast hlq hbad
    · exact hL2 q e hlq hq hodd (by omega) hbad
  rw [if_neg h1] at h
  have hr2 : 2 ≤ r := by omega
  by_cases hpar : lo % 2 = 0 ∨ lo < 3
  · rw [if_pos hpar] at h
    exact absurd h (by decide)
  rw [if_neg hpar] at h
  have hlo3 : 3 ≤ lo := by omega
  have hlo1 : 1 < lo := by omega
  by_cases hsize : mMax < P * tailMinimum lo r
  · intro ys hfit hlen hbad
    have k := tailMinimum_le_number hfit
    rw [hlen] at k
    have k2 := Nat.mul_le_mul_left P k
    exact absurd (hsize.trans_le (k2.trans hbad.1)) (lt_irrefl _)
  rw [if_neg hsize] at h
  by_cases hup : 3 * S * tailNum lo r ≤ 4 * P * tailDen lo r
  · intro ys hfit hlen hbad
    have hu := upper_nat hlo1 hfit
    rw [hlen] at hu
    have hTD := tail_den_pos hlo1 r
    have k1 := Nat.mul_le_mul_left (3 * S) hu
    have k2 := Nat.mul_le_mul_right (number ys) hup
    have k3 := Nat.mul_le_mul_right (tailDen lo r) hbad.2.1
    linarith
  rw [if_neg hup] at h
  by_cases hlow : 4 * P ≤ 3 * S ∧ 4 < 3 * S
  · intro ys hfit hlen hbad
    have hne : ys ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      have h0' : ([] : Coordinates).length = 0 := rfl
      omega
    have hl := number_lt_divisorSum hfit hne
    have k1 := Nat.mul_le_mul_left (3 * S) hl
    have k2 := Nat.mul_le_mul_right (number ys) hlow.1
    have k3 := hbad.2.2
    have k4 := hlow.2
    linarith
  rw [if_neg hlow, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hfirst, hrest⟩ := h
  refine good_of_branch hr2 (by omega) hlo3 ?_ ((hg _ _ _ _ _ _ _ hrest).1 rfl)
  rcases hfirst with hsf | hpow
  · exact Or.inl hsf
  · exact Or.inr ((hg _ _ _ _ _ _ _ hpow).2.1 rfl (by omega))

theorem step1_sound {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hg : ∀ mode P S lo r pe se, g mode P S lo r pe se = true → Sem mode P S lo r pe se)
    {P S lo r pe se : ℕ} (h : step1 g P S lo r pe se = true) (hlo : 0 < lo) :
    PowAt P S lo r pe se := by
  unfold step1 at h
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  refine pow_of_branch hlo ((hg _ _ _ _ _ _ _ h0).1 rfl) ?_
  rcases h1 with hb | hrec
  · exact Or.inl hb
  · exact Or.inr ((hg _ _ _ _ _ _ _ hrec).2.1 rfl hlo)

theorem step2_sound {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hg : ∀ mode P S lo r pe se, g mode P S lo r pe se = true → Sem mode P S lo r pe se)
    {P S lo : ℕ} (h : step2 g P S lo = true) : Last2 P S lo := by
  intro q e hlq hq hodd he2 hbad
  unfold step2 at h
  by_cases hpar : lo % 2 = 0 ∨ lo < 3
  · rw [if_pos hpar] at h
    exact absurd h (by decide)
  rw [if_neg hpar] at h
  by_cases hsz : mMax < P * lo * lo
  · have k1 : lo * lo ≤ q * q := Nat.mul_le_mul hlq hlq
    have k2 : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
    rw [pow_two] at k2
    have k4 : P * (lo * lo) ≤ P * q ^ e := Nat.mul_le_mul_left P (k1.trans k2)
    rw [← Nat.mul_assoc] at k4
    exact absurd (hsz.trans_le (k4.trans hbad.1)) (lt_irrefl _)
  rw [if_neg hsz, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hfirst, hrest⟩ := h
  by_cases hql : q = lo
  · have hql' : lo.Prime := hql ▸ hq
    rcases hfirst with hsf | hpow
    · exact not_prime_of_smallFactor hsf hql'
    · have hP : PowAt P S lo 0 (lo * lo) (lo * lo + lo + 1) :=
        (hg _ _ _ _ _ _ _ hpow).2.1 rfl hql'.pos
      rw [hql] at hbad
      apply hP 2 (by norm_num) (pow_two lo).symm (powerSum_two lo).symm e he2 [] trivial rfl
      rw [number_nil, divisorSum_nil, Nat.mul_one, Nat.mul_one]
      exact hbad
  · have hq2 : lo + 2 ≤ q := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact (hg _ _ _ _ _ _ _ hrest).2.2 rfl q e hq2 hq hodd he2 hbad

theorem step_sound {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hg : ∀ mode P S lo r pe se, g mode P S lo r pe se = true → Sem mode P S lo r pe se)
    {mode P S lo r pe se : ℕ} (h : stepAll g mode P S lo r pe se = true) :
    Sem mode P S lo r pe se := by
  unfold stepAll at h
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    rw [if_pos hm] at h
    exact step0_sound hg h
  · intro hm hlo
    rw [if_neg (show ¬ mode = 0 by omega), if_pos hm] at h
    exact step1_sound hg h hlo
  · intro hm
    rw [if_neg (show ¬ mode = 0 by omega), if_neg (show ¬ mode = 1 by omega)] at h
    exact step2_sound hg h

theorem runCheck_sound : ∀ (f mode P S lo r pe se : ℕ), runCheck f mode P S lo r pe se = true →
    Sem mode P S lo r pe se := by
  intro f
  induction f with
  | zero =>
    intro mode P S lo r pe se h
    have h0 : runCheck 0 mode P S lo r pe se = false := rfl
    rw [h0] at h
    exact absurd h (by decide)
  | succ f ih =>
    intro mode P S lo r pe se h
    rw [runCheck_succ] at h
    exact step_sound ih h

theorem good_of_go {F P S lo r : ℕ} (h : runCheck F 0 P S lo r 0 0 = true) : Good P S lo r :=
  (runCheck_sound F 0 P S lo r 0 0 h).1 rfl

theorem pow_of_go {F P S lo r pe se : ℕ} (hlo : 0 < lo) (h : runCheck F 1 P S lo r pe se = true) :
    PowAt P S lo r pe se :=
  (runCheck_sound F 1 P S lo r pe se h).2.1 rfl hlo

/-! ### Reduction of the leaf to the search -/

set_option maxHeartbeats 1000000 in
theorem reduce_to_search {n K : ℕ} (hK : Good 1 1 5 K) (hn : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n)
    (hc : n.primeFactors.card = K + 1) (h22 : 22 ≤ n.factorization 3) : False := by
  obtain ⟨xs, heq, h5⟩ := primeCoordinates_three ho h3
  have hn0 : n ≠ 0 := ho.pos.ne'
  have hPCn : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hnumn : number (primeCoordinates n) = n := primeCoordinates_prod hn0
  have hlenn := primeCoordinates_length n
  have hmemxs : ∀ x ∈ xs, x ∈ primeCoordinates n := by
    intro x hx
    rw [heq]
    exact List.mem_cons_of_mem _ hx
  have hfit : TailFits 5 xs := by
    apply tailFits_of_sorted (by norm_num) h5
    · intro x hx
      have hx' := hmemxs x hx
      exact ⟨(primeCoordinates_prime_pos hx').1, primeCoordinates_odd ho hx',
        (primeCoordinates_prime_pos hx').2⟩
    · have hpw := primeCoordinates_pairwise n
      rw [heq] at hpw
      exact (List.pairwise_cons.mp hpw).2
  have hxlen : xs.length = K := by
    rw [heq, hc, List.length_cons] at hlenn
    omega
  rw [heq] at hPCn hnumn
  generalize hA : n.factorization 3 = a at hPCn hnumn h22
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have hc21 : 21 ≤ c := by omega
  -- the number and its divisor sum
  have hnum : 3 ^ (c + 1) * number xs = n := hnumn
  have hmpos : 0 < number xs := tailFits_number_pos hfit
  have hsig : divisorSum ((3, c + 1) :: xs) = ∑ d ∈ n.divisors, d := by
    rw [divisorSum_eq hPCn, hnumn]
  have hab : 2 * n < divisorSum ((3, c + 1) :: xs) := by
    rw [hsig, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  have hA' : 2 * (3 ^ (c + 1) * number xs) < powerSum 3 (c + 1) * divisorSum xs := by
    rw [hnum]
    exact hab
  -- the proper divisor n / 3
  have hPCd : PrimeCoordinates ((3, c) :: xs) := by
    obtain ⟨hpr, hpw⟩ := hPCn
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact hpr x (List.mem_cons_of_mem _ hx)
    · rw [List.pairwise_cons] at hpw ⊢
      exact hpw
  have hd : number ((3, c) :: xs) = 3 ^ c * number xs := rfl
  have hdpos : 0 < 3 ^ c * number xs := Nat.mul_pos (by positivity) hmpos
  have hdvd : number ((3, c) :: xs) ∣ n := by
    refine ⟨3, ?_⟩
    rw [hd, ← hnum]
    ring
  have hdlt : number ((3, c) :: xs) < n := by
    rw [hd, ← hnum, pow_succ]
    have e1 : 3 ^ c * 3 * number xs = 3 * (3 ^ c * number xs) := by ring
    rw [e1]
    omega
  have hdef := hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩)
  have hB' : powerSum 3 c * divisorSum xs < 2 * (3 ^ c * number xs) :=
    (deficient_iff_divisorSum_lt hPCd).mp hdef
  -- arithmetic
  have hsize : 3 * 3 ^ c * number xs < 10 ^ 21 := by
    have e1 : 3 * 3 ^ c * number xs = 3 ^ (c + 1) * number xs := by ring
    rw [e1, hnum]
    exact hn
  have h2w := powerSum_three c
  have hps : powerSum 3 (c + 1) = powerSum 3 c + 3 * 3 ^ c := by
    have h : powerSum 3 (c + 1) = powerSum 3 c + 3 ^ (c + 1) := rfl
    rw [h, pow_succ, Nat.mul_comm (3 ^ c) 3]
  rw [hps, pow_succ] at hA'
  generalize ht : 3 ^ c = t at hA' hB' hsize h2w hdpos
  generalize hw : powerSum 3 c = w at hA' hB' h2w
  generalize hm : number xs = m at hA' hB' hsize hdpos
  generalize hs : divisorSum xs = s at hA' hB'
  have ht21 : 10460353203 ≤ t := by
    rw [← ht]
    have h := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hc21
    norm_num at h
    exact h
  have e1 : (2 * w + 1) * s = 3 * t * s := by rw [h2w]
  have e2 : (2 * w + 1) * m = 3 * t * m := by rw [h2w]
  have hmain1 : 4 * m + 1 ≤ 3 * s := by
    by_contra hcon
    have hcon' : 3 * s ≤ 4 * m := by omega
    have k := Nat.mul_le_mul_left t hcon'
    linarith
  have hts := Nat.mul_le_mul_left t hmain1
  have ht_lt_s : t < s := by linarith
  have hst := Nat.mul_le_mul_right s (show 1 ≤ t by omega)
  have hlt_ts : t * s < t * (2 * m) := by linarith
  have hs2m : s < 2 * m := Nat.lt_of_mul_lt_mul_left hlt_ts
  by_cases hc22 : 22 ≤ c
  · have ht22 : 31381059609 ≤ t := by
      rw [← ht]
      have h := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hc22
      norm_num at h
      exact h
    have k1 := Nat.mul_le_mul_left t (show t + 1 ≤ 2 * m by omega)
    have k2 := Nat.mul_le_mul ht22 ht22
    linarith
  · have hceq : c = 21 := by omega
    subst hceq
    have h321 : (3 : ℕ) ^ 21 = 10460353203 := by norm_num
    have htv : t = 10460353203 := ht.symm.trans h321
    subst htv
    have hwv : w = 15690529804 := by omega
    subst hwv
    norm_num at hsize
    have hmb : m ≤ mMax := by
      unfold mMax
      omega
    have hmain2 : 3 * s ≤ 4 * m + 4 := by
      by_contra hcon
      have hcon' : 4 * m + 5 ≤ 3 * s := by omega
      unfold mMax at hmb
      linarith
    apply hK xs hfit hxlen
    rw [Nat.one_mul, Nat.one_mul, hm, hs]
    exact ⟨hmb, hmain1, hmain2⟩

/-! ### Certificate pieces -/

set_option maxHeartbeats 4000000 in
theorem pK6_1 : PowAt 5 6 7 4 7 8 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_2 : PowAt 5 6 11 4 11 12 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_3 : PowAt 65 84 17 3 17 18 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_4 : PowAt 65 84 19 3 19 20 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_5 : PowAt 65 84 23 3 23 24 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_6 : PowAt 65 84 29 3 29 30 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_7 : PowAt 65 84 31 3 31 32 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_8 : PowAt 65 84 37 3 37 38 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_9 : PowAt 65 84 41 3 41 42 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_10 : PowAt 65 84 43 3 43 44 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_11 : PowAt 65 84 47 3 47 48 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_12 : PowAt 65 84 53 3 53 54 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_13 : PowAt 65 84 59 3 59 60 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_14 : Good 65 84 61 4 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_15 : Good 65 84 59 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_13) pK6_14

theorem pK6_16 : Good 65 84 57 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_15

theorem pK6_17 : Good 65 84 55 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_16

theorem pK6_18 : Good 65 84 53 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_12) pK6_17

theorem pK6_19 : Good 65 84 51 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_18

theorem pK6_20 : Good 65 84 49 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_19

theorem pK6_21 : Good 65 84 47 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_11) pK6_20

theorem pK6_22 : Good 65 84 45 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_21

theorem pK6_23 : Good 65 84 43 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_10) pK6_22

theorem pK6_24 : Good 65 84 41 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_9) pK6_23

theorem pK6_25 : Good 65 84 39 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_24

theorem pK6_26 : Good 65 84 37 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_8) pK6_25

theorem pK6_27 : Good 65 84 35 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_26

theorem pK6_28 : Good 65 84 33 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_27

theorem pK6_29 : Good 65 84 31 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_7) pK6_28

theorem pK6_30 : Good 65 84 29 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_6) pK6_29

theorem pK6_31 : Good 65 84 27 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_30

theorem pK6_32 : Good 65 84 25 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_31

theorem pK6_33 : Good 65 84 23 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_5) pK6_32

theorem pK6_34 : Good 65 84 21 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_33

theorem pK6_35 : Good 65 84 19 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_4) pK6_34

theorem pK6_36 : Good 65 84 17 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_3) pK6_35

theorem pK6_37 : Good 65 84 15 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_36

set_option maxHeartbeats 4000000 in
theorem pK6_38 : PowAt 5 6 13 4 169 183 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_39 : PowAt 5 6 13 4 13 14 :=
  pow_of_branch (by norm_num) pK6_37
    (Or.inr pK6_38)

set_option maxHeartbeats 4000000 in
theorem pK6_40 : PowAt 85 108 19 3 19 20 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_41 : PowAt 85 108 23 3 23 24 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_42 : PowAt 85 108 29 3 29 30 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_43 : Good 85 108 31 4 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_44 : Good 85 108 29 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_42) pK6_43

theorem pK6_45 : Good 85 108 27 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_44

theorem pK6_46 : Good 85 108 25 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_45

theorem pK6_47 : Good 85 108 23 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_41) pK6_46

theorem pK6_48 : Good 85 108 21 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_47

theorem pK6_49 : Good 85 108 19 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_40) pK6_48

set_option maxHeartbeats 4000000 in
theorem pK6_50 : PowAt 5 6 17 4 289 307 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_51 : PowAt 5 6 17 4 17 18 :=
  pow_of_branch (by norm_num) pK6_49
    (Or.inr pK6_50)

set_option maxHeartbeats 4000000 in
theorem pK6_52 : PowAt 95 120 23 3 23 24 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_53 : Good 95 120 25 4 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_54 : Good 95 120 23 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_52) pK6_53

theorem pK6_55 : Good 95 120 21 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_54

set_option maxHeartbeats 4000000 in
theorem pK6_56 : PowAt 5 6 19 4 361 381 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_57 : PowAt 5 6 19 4 19 20 :=
  pow_of_branch (by norm_num) pK6_55
    (Or.inr pK6_56)

set_option maxHeartbeats 4000000 in
theorem pK6_58 : Good 5 6 21 5 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_59 : Good 5 6 19 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_57) pK6_58

theorem pK6_60 : Good 5 6 17 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_51) pK6_59

theorem pK6_61 : Good 5 6 15 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_60

theorem pK6_62 : Good 5 6 13 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_39) pK6_61

theorem pK6_63 : Good 5 6 11 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_2) pK6_62

theorem pK6_64 : Good 5 6 9 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_63

theorem pK6_65 : Good 5 6 7 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_1) pK6_64

set_option maxHeartbeats 4000000 in
theorem pK6_66 : PowAt 1 1 5 5 25 31 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_67 : PowAt 1 1 5 5 5 6 :=
  pow_of_branch (by norm_num) pK6_65
    (Or.inr pK6_66)

set_option maxHeartbeats 4000000 in
theorem pK6_68 : PowAt 77 96 13 3 13 14 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_69 : PowAt 77 96 17 3 17 18 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_70 : PowAt 77 96 19 3 19 20 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_71 : Good 77 96 21 4 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_72 : Good 77 96 19 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_70) pK6_71

theorem pK6_73 : Good 77 96 17 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_69) pK6_72

theorem pK6_74 : Good 77 96 15 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_73

theorem pK6_75 : Good 77 96 13 4 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_68) pK6_74

set_option maxHeartbeats 4000000 in
theorem pK6_76 : PowAt 7 8 11 4 121 133 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_77 : PowAt 7 8 11 4 11 12 :=
  pow_of_branch (by norm_num) pK6_75
    (Or.inr pK6_76)

set_option maxHeartbeats 4000000 in
theorem pK6_78 : Good 91 112 15 4 :=
  good_of_go (F := 600) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_79 : PowAt 7 8 13 4 169 183 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_80 : PowAt 7 8 13 4 13 14 :=
  pow_of_branch (by norm_num) pK6_78
    (Or.inr pK6_79)

set_option maxHeartbeats 4000000 in
theorem pK6_81 : Good 7 8 15 5 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_82 : Good 7 8 13 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_80) pK6_81

theorem pK6_83 : Good 7 8 11 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_77) pK6_82

theorem pK6_84 : Good 7 8 9 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_83

set_option maxHeartbeats 4000000 in
theorem pK6_85 : PowAt 49 57 11 4 11 12 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem pK6_86 : Good 49 57 13 5 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_87 : Good 49 57 11 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_85) pK6_86

theorem pK6_88 : Good 49 57 9 5 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by decide)) pK6_87

set_option maxHeartbeats 4000000 in
theorem pK6_89 : PowAt 1 1 7 5 343 400 :=
  pow_of_go (F := 600) (by norm_num) (by decide +kernel)

theorem pK6_90 : PowAt 1 1 7 5 49 57 :=
  pow_of_branch (by norm_num) pK6_88
    (Or.inr pK6_89)

theorem pK6_91 : PowAt 1 1 7 5 7 8 :=
  pow_of_branch (by norm_num) pK6_84
    (Or.inr pK6_90)

set_option maxHeartbeats 4000000 in
theorem pK6_92 : Good 1 1 9 6 :=
  good_of_go (F := 600) (by decide +kernel)

theorem pK6_93 : Good 1 1 7 6 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_91) pK6_92

theorem pK6_94 : Good 1 1 5 6 :=
  good_of_branch (by norm_num) (by norm_num) (by norm_num)
    (Or.inr pK6_67) pK6_93

theorem rootGood : Good 1 1 5 6 := pK6_94

end OMAW_E470V

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2.H1 := by
  intro n hn ho ha hp h3 hc h22
  exact (OMAW_E470V.reduce_to_search OMAW_E470V.rootGood hn ho ha hp h3 hc h22).elim
