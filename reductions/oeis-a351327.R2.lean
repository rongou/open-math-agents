import OMAStatements.S_oeis_a351327
import Mathlib

-- Reduction oeis-a351327.R2 of A351327
-- Credit: @Ethant35

namespace OMA.R_oeis_a351327_R2

open OMA.S_oeis_a351327

/-!
The three questions below involve only decimal counts and integer arithmetic.
Together they are equivalent to the conjecture. The reverse implication uses
the realization of every normalized smooth root as a digit product.

Write d for the digits of a normalized smooth square. Its digit product has
prime exponents u, v, count 5, count 7 at the primes 2, 3, 5, 7 respectively.
Cancel paired factors of 2 and 5 to obtain q. Write e for the digits of q².
The terminal condition forces equality between the exponents s and count 5
for the second digit product. Its remaining exponents are i and j.

If both vanish, only one excess factor of five is possible in the first
product, since any odd multiple of 25 has a square ending in 625.
Otherwise the last square has at least 18 ones and has an exponent above
one million, by cyclic digit sums and a polynomial logarithm respectively.
-/

/-- One excess five. The intermediate normalized root is 5 times a product
of powers of three and seven. Its last digit forces a positive count of fives. -/
def H1 : Prop := ∀ p a b c : ℕ, p = 2 ∨ p = 5 →
    let r := p^a * 3^b * 7^c
    let d := Nat.digits 10 (r^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
    let e := Nat.digits 10 (q^2)
    let s := e.count 2 + 2*e.count 4 + e.count 6 + 3*e.count 8
    let i := e.count 3 + e.count 6 + 2*e.count 9
    let j := e.count 7
    d.count 5 = u+1 → i = 0 → j = 0 → e.count 5 ≠ s

/-- No excess five. Only the square endings one and four can contribute to
a nontrivial power of ten. -/
def H2 : Prop := ∀ p a b c : ℕ, p = 2 ∨ p = 5 →
    let r := p^a * 3^b * 7^c
    let d := Nat.digits 10 (r^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
    let e := Nat.digits 10 (q^2)
    let s := e.count 2 + 2*e.count 4 + e.count 6 + 3*e.count 8
    let i := e.count 3 + e.count 6 + 2*e.count 9
    let j := e.count 7
    d.count 5 ≤ u → (q^2 % 10 = 1 ∨ q^2 % 10 = 4) →
    i = 0 → j = 0 → 0 < e.count 5 → e.count 5 ≠ s

/-- A balanced histogram leaving some threes or sevens. Exclude a final
square with all digits at most one in the remaining range. -/
def H3 : Prop := ∀ p a b c : ℕ, p = 2 ∨ p = 5 →
    let r := p^a * 3^b * 7^c
    let d := Nat.digits 10 (r^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
    let e := Nat.digits 10 (q^2)
    let s := e.count 2 + 2*e.count 4 + e.count 6 + 3*e.count 8
    let i := e.count 3 + e.count 6 + 2*e.count 9
    let j := e.count 7
    e.count 5 = s → 1000000 < max i j → 50 ∣ i + 5*j →
    (if i = 0 then 31 else if j = 0 then 27 else 18) ≤ (Nat.digits 10 ((3^i*7^j)^2)).sum →
    ∃ x ∈ Nat.digits 10 ((3^i*7^j)^2), 1 < x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L177-L194 (via LTS Wiki)
lemma binary_digit {n : ℕ} (h : f n = 1) (k : ℕ) : n / 10 ^ k % 10 ≤ 1 := by
  let ds := Nat.digits 10 n
  have hp : (ds.filter (· ≠ 0)).prod = 1 := by
    change (ds.filter (· ≠ 0)).prod ^ 2 = 1 at h
    simpa only [Nat.pow_eq_one, Nat.reduceEqDiff, or_false] using h
  rw [← Nat.getD_digits n k (by decide : 2 ≤ 10)]
  change ds.getD k 0 ≤ 1
  rw [List.getD_eq_getElem?_getD]
  cases he : ds[k]? with
  | none => decide
  | some u =>
    change u ≤ 1
    by_cases hu : u = 0
    · omega
    · have hu' : u ∈ ds.filter (· ≠ 0) := List.mem_filter.mpr ⟨List.mem_of_getElem? he, by simpa using hu⟩
      have hv := List.dvd_prod hu'
      rw [hp] at hv
      exact Nat.le_of_dvd (by decide) hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L196-L208 (via LTS Wiki)
lemma binary_square_suffix {r : ℕ} (hr : ¬ 10 ∣ r) (h : f (r ^ 2) = 1) : r ^ 2 ≡ 1 [MOD 1000] := by
  have h0 := binary_digit h 0
  have h1 := binary_digit h 1
  have h2 := binary_digit h 2
  simp only [pow_zero, Nat.div_one, pow_one, Nat.reducePow] at h0 h1 h2
  have hmod : (r % 1000) ^ 2 % 1000 = r ^ 2 % 1000 := (Nat.mod_modEq r 1000).pow 2
  have check : ∀ i : Fin 1000, ¬ 10 ∣ i.val →
      let s := i.val ^ 2 % 1000
      s % 10 ≤ 1 → s / 10 % 10 ≤ 1 → s / 100 ≤ 1 → s = 1 := by decide +kernel
  change r ^ 2 % 1000 = 1
  rw [← hmod]
  apply check ⟨r % 1000, Nat.mod_lt _ (by decide)⟩ (by change ¬ 10 ∣ r % 1000; omega)
  all_goals dsimp only; rw [hmod]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L210-L224 (via LTS Wiki)
lemma terminal_residue {b c : ℕ} (h : f ((3 ^ b * 7 ^ c) ^ 2) = 1) : 50 ∣ b + 5*c := by
  have hr : Odd (3 ^ b * 7 ^ c : ℕ) := ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (7:ℕ)).pow)
  have hs := binary_square_suffix (r := 3 ^ b * 7 ^ c) (by obtain ⟨k, hk⟩ := hr; omega) h
  have hp : 9 ^ (b + 5*c) ≡ (3 ^ b * 7 ^ c)^2 [MOD 1000] := by
    rw [pow_add, pow_mul, mul_pow, pow_right_comm 3 b 2, pow_right_comm 7 c 2]
    exact (Nat.ModEq.refl _).mul ((by decide : 9 ^ 5 ≡ 7 ^ 2 [MOD 1000]).pow c)
  let m := b + 5*c
  have per : 9 ^ m ≡ 9 ^ (m % 50) [MOD 1000] := by
    calc 9 ^ m = 9 ^ (50 * (m / 50) + m % 50) := by rw [Nat.div_add_mod]
         _ = (9 ^ 50) ^ (m / 50) * 9 ^ (m % 50) := by rw [pow_add, pow_mul]
         _ ≡ 1 ^ (m / 50) * 9 ^ (m % 50) [MOD 1000] := ((by decide : 9^50 ≡ 1 [MOD 1000]).pow _).mul_right _
         _ = _ := by simp
  have H : 9 ^ (m % 50) ≡ 1 [MOD 1000] := per.symm.trans (hp.trans hs)
  have test : ∀ i : Fin 50, 9 ^ i.val ≡ 1 [MOD 1000] → i.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (test ⟨m % 50, Nat.mod_lt _ (by decide)⟩ H)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos396.erdos_396.R7.H2.R1.H3.lean#L6-L67 (via LTS Wiki)
private lemma digits_sum_le_add (p : ℕ) (hp : 1 < p) :
    ∀ s a b : ℕ, a + b ≤ s →
      (Nat.digits p (a + b)).sum ≤ (Nat.digits p a).sum + (Nat.digits p b).sum := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  | succ s ih =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hpos : 0 < a + b := by omega
    have hda : (Nat.digits p a).sum = a % p + (Nat.digits p (a / p)).sum := by
      rw [Nat.digits_def' hp (Nat.pos_of_ne_zero ha), List.sum_cons]
    have hdb : (Nat.digits p b).sum = b % p + (Nat.digits p (b / p)).sum := by
      rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hb), List.sum_cons]
    have hdab : (Nat.digits p (a + b)).sum = (a + b) % p + (Nat.digits p ((a + b) / p)).sum := by
      rw [Nat.digits_def' hp hpos, List.sum_cons]
    rw [hda, hdb, hdab]
    have h1 := Nat.div_add_mod a p
    have h2 := Nat.div_add_mod b p
    have hra : a % p < p := Nat.mod_lt a (by omega)
    have hrb : b % p < p := Nat.mod_lt b (by omega)
    by_cases hc : a % p + b % p < p
    · have hmod : (a + b) % p = a % p + b % p := by
        have hsum : a + b = p * (a / p + b / p) + (a % p + b % p) := by linarith
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hdiv : (a + b) / p = a / p + b / p := by
        have hsum : a + b = p * (a / p + b / p) + (a % p + b % p) := by linarith
        rw [hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
      have hlt : a / p + b / p ≤ s := by
        have hpa : 2 * (a / p) ≤ p * (a / p) := Nat.mul_le_mul_right _ (by omega)
        have hpb : 2 * (b / p) ≤ p * (b / p) := Nat.mul_le_mul_right _ (by omega)
        have hsum_ge : 2 * (a / p + b / p) ≤ a + b := by omega
        omega
      have hih := ih (a / p) (b / p) hlt
      rw [hmod, hdiv]
      omega
    · have hsum : a + b = p * (a / p + b / p + 1) + (a % p + b % p - p) := by
        have hmul : p * (a / p + b / p + 1) = p * (a / p) + p * (b / p) + p := by ring
        omega
      have hrem : a % p + b % p - p < p := by omega
      have hmod : (a + b) % p = a % p + b % p - p := by
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      have hdiv : (a + b) / p = (a / p + b / p) + 1 := by
        rw [hsum, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hrem, add_zero]
      have hlt1 : a / p + b / p + 1 ≤ s := by
        have hmul : p * (a / p + b / p) = p * (a / p) + p * (b / p) := by ring
        have h2le : 2 * (a / p + b / p) + 2 ≤ a + b := by nlinarith
        omega
      have hih1 := ih (a / p + b / p) 1 hlt1
      have hih2 := ih (a / p) (b / p) (by omega)
      have hd1 : (Nat.digits p 1).sum = 1 := by
        rw [Nat.digits_def' hp (by omega), Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]
        simp
      rw [hmod, hdiv]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a375824.R1.lean#L170-L181 (via LTS Wiki)
lemma decimal_split (lo hi k : ℕ) (hl : lo < 10^k) :
    (Nat.digits 10 (lo + 10^k * hi)).sum =
      (Nat.digits 10 lo).sum + (Nat.digits 10 hi).sum := by
  by_cases hz : hi = 0
  · simp [hz]
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) lo).2 hl
  have h := Nat.digits_append_zeroes_append_digits
    (k := k - (Nat.digits 10 lo).length) (n := lo) (m := hi)
    (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
  rw [show (Nat.digits 10 lo).length + (k - (Nat.digits 10 lo).length) = k by omega] at h
  rw [← h]
  simp

/-- Fold blocks of k decimal digits cyclically. The carries can only lower the sum. -/
lemma folded_sum (k m : ℕ) (hk : 10^k = m+1) (hm : 0 < m) (n : ℕ) :
    (Nat.digits 10 (n % m)).sum ≤ (Nat.digits 10 n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n m with hn | rfl | hn
    · exact le_of_eq (by rw [Nat.mod_eq_of_lt hn])
    · simp
    let a := n % 10^k
    let b := n / 10^k
    have ha : a < 10^k := Nat.mod_lt n (by positivity)
    have hb : 0 < b := Nat.div_pos (by omega) (by positivity)
    have hde : a + 10^k * b = n := Nat.mod_add_div n _
    have e : a+b + m*b = n := by rw [← hde, hk]; ring
    have hl : a+b < n := by
      have : 0 < m*b := by positivity
      omega
    have he : n % m = (a+b) % m := by rw [← e, Nat.add_mul_mod_self_left]
    rw [he]
    calc
      _ ≤ (Nat.digits 10 (a+b)).sum := ih _ hl
      _ ≤ (Nat.digits 10 a).sum + (Nat.digits 10 b).sum :=
        digits_sum_le_add 10 (by decide) (a+b) a b le_rfl
      _ = _ := (decimal_split a b k ha).symm.trans (by rw [hde])

lemma period_pos (x k m n : ℕ) (h : x^(k+1) ≡ x [MOD m]) :
    x^(n+1) ≡ x^(n%k+1) [MOD m] := by
  have aux (q t : ℕ) : x^(q*k+t+1) ≡ x^(t+1) [MOD m] := by
    induction q with
    | zero => simp [Nat.ModEq]
    | succ q ih =>
      rw [show q.succ*k+t+1 = k+1+(q*k+t) by rw [Nat.succ_mul q]; omega, pow_add]
      apply (h.mul_right _).trans
      rwa [← pow_succ']
  have e := aux (n/k) (n%k)
  rwa [Nat.div_add_mod' n k] at e

lemma weight_lift {k m n t : ℕ} (hk : 10^k = m+1) (hm : 0 < m)
    (hn : n % 10 = 1) (ht : 0 < t) (he : n ≡ t [MOD m]) :
    1 + (Nat.digits 10 ((t-1) % m)).sum ≤ (Nat.digits 10 n).sum := by
  have hs : (n-1) % m = (t-1) % m := he.sub_right' (by omega : 1 ≤ n ↔ 1 ≤ t)
  have e : (Nat.digits 10 n).sum = 1 + (Nat.digits 10 (n-1)).sum := by
    have a := decimal_split 1 (n/10) 1 (by decide)
    have b := decimal_split 0 (n/10) 1 (by decide)
    rw [show 1+10^1*(n/10) = n by rw [pow_one]; omega] at a
    rw [show 0+10^1*(n/10) = n-1 by rw [pow_one]; omega] at b
    rw [a, b, show (Nat.digits 10 1).sum = 1 by decide]
    simp
  rw [e, ← hs]
  exact Nat.add_le_add_left (folded_sum k m hk hm _) _

set_option maxHeartbeats 1500000 in
/-- The terminal congruence forces many nonzero digits independently of size.
The bound is stronger when only one generator occurs. -/
lemma terminal_weight {i j : ℕ} (h : f ((3^i*7^j)^2) = 1) (hn : 0 < i+j) :
    (if i = 0 then 31 else if j = 0 then 27 else 18) ≤ (Nat.digits 10 ((3^i*7^j)^2)).sum := by
  have hc := terminal_residue h
  have hodd : Odd (3^i*7^j : ℕ) := ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (7:ℕ)).pow)
  have hu : (3^i*7^j)^2 % 1000 = 1 := binary_square_suffix (r := 3^i*7^j)
    (by obtain ⟨z, he⟩ := hodd; omega) h
  have hd : (3^i*7^j)^2 % 10 = 1 := by omega
  have eq : (3^i*7^j : ℕ)^2 = 9^i * 49^j := by
    rw [mul_pow, pow_right_comm 3 i 2, pow_right_comm 7 j 2]
    rfl
  rw [eq] at hd ⊢
  by_cases hi : i = 0
  · subst i
    obtain ⟨a, rfl⟩ : ∃ a, j = 10*(a+1) := ⟨j/10-1, by omega⟩
    rw [if_pos rfl, pow_zero, one_mul, pow_mul]
    rw [pow_zero, one_mul, pow_mul] at hd
    have period := period_pos (49^10) 45 999999999999 a (by decide)
    have tab : ∀ q : Fin 45,
        31 ≤ 1 + (Nat.digits 10 (((49^10)^(q.val+1)-1) % 999999999999)).sum := by decide +kernel
    exact (tab ⟨a%45, by omega⟩).trans (weight_lift (k := 12) (by decide) (by decide) hd (by positivity) period)
  obtain ⟨a, ha⟩ : ∃ a, i = 5*(a+1) := ⟨i/5-1, by omega⟩
  rw [if_neg hi, ha, pow_mul]
  rw [ha, pow_mul] at hd
  have hA := period_pos (9^5) 9 999999 a (by decide)
  rcases j with _ | b
  · rw [if_pos rfl, pow_zero, mul_one]
    rw [pow_zero, mul_one] at hd
    have tab : ∀ u : Fin 9, 27 ≤ 1 + (Nat.digits 10 (((9^5)^(u.val+1)-1) % 999999)).sum := by decide +kernel
    exact (tab ⟨a%9, by omega⟩).trans (weight_lift (k := 6) (by decide) (by decide) hd (by positivity) hA)
  · rw [if_neg (by omega : b+1 ≠ 0)]
    have hB := period_pos 49 90 999999 b (by decide)
    have tab : ∀ u : Fin 9, ∀ v : Fin 90,
        18 ≤ 1 + (Nat.digits 10 (((9^5)^(u.val+1)*49^(v.val+1)-1) % 999999)).sum := by decide +kernel
    exact (tab ⟨a%9, by omega⟩ ⟨b%90, by omega⟩).trans
      (weight_lift (k := 6) (by decide) (by decide) hd (by positivity) (hA.mul hB))

set_option maxHeartbeats 2000000 in
/-- An integral truncated logarithm on numbers congruent to one modulo a thousand.
The six coefficients are those of 3 log(1+1000x)/1000 reduced modulo the
working modulus. An explicit polynomial identity suffices for additivity. -/
lemma log_mul (P : ℕ → ℕ) (hp : ∀ x, P x = 3*x + 499999999999998500*x^2 + 1000000*x^3 +
      499999999250000000*x^4 + 600000000000*x^5 + 499500000000000000*x^6) (x y : ℕ) :
    P (x+y+1000*x*y) ≡ P x + P y [MOD 500000000000000000] := by
  let K : ℕ := 2 * x^1 * y^1 +
      2000 * x^1 * y^2 +
      4 * x^1 * y^3 +
      4000 * x^1 * y^4 +
      6 * x^1 * y^5 +
      5994 * x^1 * y^6 +
      2000 * x^2 * y^1 +
      1000006 * x^2 * y^2 +
      12000 * x^2 * y^3 +
      6000015 * x^2 * y^4 +
      29982 * x^2 * y^5 +
      14985000 * x^2 * y^6 +
      4 * x^3 * y^1 +
      12000 * x^3 * y^2 +
      12000020 * x^3 * y^3 +
      4000059970 * x^3 * y^4 +
      59952000 * x^3 * y^5 +
      19980000000 * x^3 * y^6 +
      4000 * x^4 * y^1 +
      6000015 * x^4 * y^2 +
      4000059970 * x^4 * y^3 +
      1000089932500 * x^4 * y^4 +
      59946000000 * x^4 * y^5 +
      14985000000000 * x^4 * y^6 +
      6 * x^5 * y^1 +
      29982 * x^5 * y^2 +
      59952000 * x^5 * y^3 +
      59946000000 * x^5 * y^4 +
      29971200000000 * x^5 * y^5 +
      5994000000000000 * x^5 * y^6 +
      5994 * x^6 * y^1 +
      14985000 * x^6 * y^2 +
      19980000000 * x^6 * y^3 +
      14985000000000 * x^6 * y^4 +
      5994000000000000 * x^6 * y^5 +
      999000000000000000 * x^6 * y^6
  have e : P (x+y+1000*x*y) = 500000000000000000 * K + (P x + P y) := by
    simp only [hp, K]
    ring
  rw [e]
  exact Nat.ModEq.modulus_mul_add

lemma log_pow (P : ℕ → ℕ) (h0 : P 0 = 0)
    (hm : ∀ x y, P (x+y+1000*x*y) ≡ P x + P y [MOD 500000000000000000])
    (x n : ℕ) : ∃ y : ℕ, (1+1000*x)^n = 1+1000*y ∧
      P y ≡ n * P x [MOD 500000000000000000] := by
  induction n with
  | zero => exact ⟨0, by simp, by simp [h0, Nat.ModEq]⟩
  | succ n ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    refine ⟨y+x+1000*y*x, ?_, ?_⟩
    · rw [pow_succ, hxy]
      ring
    · rw [Nat.succ_mul n]
      exact (hm y x).trans (hy.add_right _)

/-- Raise both generators to the fiftieth power before taking the logarithm.
This brings both into the subgroup and produces a linear congruence in i and j. -/
lemma log_linear (P : ℕ → ℕ) (hp : ∀ x, P x = 3*x + 499999999999998500*x^2 + 1000000*x^3 +
      499999999250000000*x^4 + 600000000000*x^5 + 499500000000000000*x^6)
    {i j z : ℕ} (h : (3^i * 7^j)^2 = 1 + 1000*z) :
    484024253283596566*i + 470646571865384180*j ≡ 50 * P z [MOD 500000000000000000] := by
  let X : ℕ := 515377520732011331036461129765621272702107522
  let Y : ℕ := 3234476509624757991344647769100216810857203198904625400933895331391691459636928060
  have hx : 9^50 = 1+1000*X := by unfold X; decide
  have hy : 49^50 = 1+1000*Y := by unfold Y; decide
  have px : P X ≡ 484024253283596566 [MOD 500000000000000000] := by rw [hp]; unfold X; decide
  have py : P Y ≡ 470646571865384180 [MOD 500000000000000000] := by rw [hp]; unfold Y; decide
  have H := log_pow P (by rw [hp]; decide) (log_mul P hp)
  obtain ⟨u, hu, pu⟩ := H X i
  obtain ⟨v, hv, pv⟩ := H Y j
  obtain ⟨w, hw, pw⟩ := H z 50
  have e : (1 + 1000*u)*(1 + 1000*v) = 1 + 1000*w := by
    rw [← hu, ← hv, ← hw, ← hx, ← hy, ← h, mul_pow, mul_pow]
    rw [pow_right_comm 3 i 2, pow_right_comm 7 j 2, pow_right_comm (3^2) i 50,
      pow_right_comm (7^2) j 50]
    rfl
  have ew : u+v+1000*u*v = w := by nlinarith
  rw [mul_comm _ i, mul_comm _ j]
  apply (((pu.trans (px.mul_left i)).add (pv.trans (py.mul_left j))).symm).trans
  apply (log_mul P hp u v).symm.trans
  rwa [ew]

lemma log_congr (P : ℕ → ℕ) (hp : ∀ x, P x = 3*x + 499999999999998500*x^2 + 1000000*x^3 +
      499999999250000000*x^4 + 600000000000*x^5 + 499500000000000000*x^6)
    {x y m : ℕ} (h : x ≡ y [MOD m]) : 50 * P x ≡ 50 * P y [MOD 50*m] := by
  apply Nat.ModEq.mul_left'
  rw [hp, hp]
  exact (((((h.mul_left _).add ((h.pow 2).mul_left _)).add ((h.pow 3).mul_left _)).add
    ((h.pow 4).mul_left _)).add ((h.pow 5).mul_left _)).add ((h.pow 6).mul_left _)

/-- Scale a modular row and move the negative term to the left. -/
lemma row_with_shift {A B C D M u r i j s a : ℕ} (h : A*i + B*j ≡ s [MOD M])
    (ha : u*A + C ≡ 0 [MOD M]) (hb : u*B ≡ D [MOD M])
    (he : a + C*i = r + D*j) (hl : a < M) :
    (r + u*s) % M = a := by
  have step : u*s + C*i ≡ D*j [MOD M] := by
    calc
      _ ≡ u*(A*i + B*j) + C*i [MOD M] := (h.symm.mul_left u).add_right _
      _ = (u*A+C)*i + (u*B)*j := by ring
      _ ≡ 0*i + D*j [MOD M] := (ha.mul_right i).add (hb.mul_right j)
      _ = _ := by simp
  have aux : r + u*s ≡ a [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (C*i)
    rw [he, add_assoc]
    exact step.add_left r
  exact Eq.trans aux (Nat.mod_eq_of_lt hl)

lemma row_unshifted {A B C D M u i j s : ℕ} (h : A*i + B*j ≡ s [MOD M])
    (ha : u*A ≡ C [MOD M]) (hb : u*B ≡ D [MOD M]) (hl : C*i + D*j < M) :
    (u*s) % M = C*i + D*j := by
  have aux : u*s ≡ C*i + D*j [MOD M] := by
    calc
      _ ≡ u*(A*i+B*j) [MOD M] := h.symm.mul_left u
      _ = u*A*i + u*B*j := by ring
      _ ≡ C*i + D*j [MOD M] := (ha.mul_right i).add (hb.mul_right j)
  exact Eq.trans aux (Nat.mod_eq_of_lt hl)

lemma inverse_rows {a b i j : ℕ} (hi : i ≤ 1000000) (hj : j ≤ 1000000)
    (ha : a + 8883710*i = 8883710000000 + 3556700*j) (hb : b = 6386416*i + 8699680*j) :
    a ≤ 12440410000000 ∧ b ≤ 15086096000000 ∧
    (77285434212800000000 + 3556700*b - 8699680*a) / 100000000000000 = i ∧
    (6386416*a + 8883710*b - 56735067683360000000) / 100000000000000 = j := by
  have hi' : 77285434212800000000 + 3556700*b = 100000000000000*i + 8699680*a := by omega
  have hj' : 6386416*a + 8883710*b = 100000000000000*j + 56735067683360000000 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hi', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
  · rw [hj', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

/-- The two rows recover both exponents without wraparound. -/
lemma log_decode {i j s : ℕ} (hi : i ≤ 1000000) (hj : j ≤ 1000000)
    (h : 484024253283596566*i + 470646571865384180*j ≡ s [MOD 50000000000000]) :
    let a := (8883710000000 + 618734753315*s) % 50000000000000
    let b := (24708759343976*s) % 50000000000000
    a ≤ 12440410000000 ∧ b ≤ 15086096000000 ∧
    (77285434212800000000 + 3556700*b - 8699680*a) / 100000000000000 = i ∧
    (6386416*a + 8883710*b - 56735067683360000000) / 100000000000000 = j := by
  let a := 8883710000000 + 3556700*j - 8883710*i
  have eq : a + 8883710*i = 8883710000000 + 3556700*j := by dsimp [a]; omega
  have ea := row_with_shift (u := 618734753315) h (by decide) (by decide) eq (by omega)
  have eb := row_unshifted (u := 24708759343976) (C := 6386416) (D := 8699680)
    h (by decide) (by decide) (by omega)
  dsimp only
  rw [ea, eb]
  exact inverse_rows hi hj eq rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Test 4096 suffixes, then lift only the surviving pairs by four further digits. -/
lemma log_screen :
    let P := fun x : ℕ => 3*x + 499999999999998500*x^2 + 1000000*x^3 +
      499999999250000000*x^4 + 600000000000*x^5 + 499500000000000000*x^6
    let T : List ℕ := [0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111]
    ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
    let t := u + 10000*v + 100000000*w
    let s := 50 * P t
    let a := (8883710000000 + 618734753315*s) % 50000000000000
    let b := (24708759343976*s) % 50000000000000
    a ≤ 12440410000000 → b ≤ 15086096000000 →
    let i := (77285434212800000000 + 3556700*b - 8699680*a) / 100000000000000
    let j := (6386416*a + 8883710*b - 56735067683360000000) / 100000000000000
    i ≤ 1000000 → j ≤ 1000000 → ∀ q ∈ T,
    484024253283596566*i + 470646571865384180*j ≡ 50 * P (t + 1000000000000*q)
      [MOD 500000000000000000] → i = 0 ∧ j = 0 := by decide +kernel

lemma four_digits {n : ℕ} (h : f n = 1) (k : ℕ) :
    n / 10^k % 10000 ∈ ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ) := by
  have h0 := binary_digit h k
  have h1 := binary_digit h (k+1)
  have h2 := binary_digit h (k+2)
  have h3 := binary_digit h (k+3)
  simp only [pow_add, ← Nat.div_div_eq_div_mul, pow_one, Nat.reducePow] at h1 h2 h3
  have fill : ∀ a b c d : Fin 2, a.val + 10*b.val + 100*c.val + 1000*d.val ∈
      ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ) := by decide
  let v := n / 10^k
  have e : n / 10^k % 10000 = v % 10 + 10*(v / 10 % 10) + 100*(v / 100 % 10) +
      1000*(v / 1000 % 10) := by dsimp [v]; omega
  rw [e]
  exact fill ⟨_, by dsimp [v]; omega⟩ ⟨_, by dsimp [v]; omega⟩ ⟨_, by dsimp [v]; omega⟩ ⟨_, by dsimp [v]; omega⟩

set_option maxHeartbeats 1200000 in
/-- All exponents through a million are eliminated by the nineteen lowest digits. -/
lemma million_box {i j : ℕ} (h : f ((3^i * 7^j)^2) = 1)
    (hi : i ≤ 1000000) (hj : j ≤ 1000000) : i = 0 ∧ j = 0 := by
  let n : ℕ := (3^i*7^j)^2
  let z := n / 1000
  let u := n / 1000 % 10000
  let v := n / 10000000 % 10000
  let w := n / 100000000000 % 10000
  let q := n / 1000000000000000 % 10000
  let t := u + 10000*v + 100000000*w
  let P := fun x : ℕ => 3*x + 499999999999998500*x^2 + 1000000*x^3 +
      499999999250000000*x^4 + 600000000000*x^5 + 499500000000000000*x^6
  have odd : Odd (3^i * 7^j : ℕ) := ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (7:ℕ)).pow)
  have hmod : n % 1000 = 1 := binary_square_suffix (r := 3^i*7^j) (by obtain ⟨k, hk⟩ := odd; omega) h
  have hn : (3^i*7^j)^2 = 1 + 1000*z := by change n = _; dsimp only [z]; omega
  have hlog := log_linear P (fun _ => rfl) hn
  have ht : z ≡ t [MOD 1000000000000] := by
    unfold Nat.ModEq
    dsimp only [z,t,u,v,w]
    omega
  have hq : z ≡ t + 1000000000000*q [MOD 10000000000000000] := by
    unfold Nat.ModEq
    dsimp only [z,t,u,v,w,q]
    omega
  have hc : 484024253283596566*i + 470646571865384180*j ≡ 50*P t [MOD 50000000000000] :=
    (hlog.of_dvd (by decide : 50000000000000 ∣ 500000000000000000)).trans
      (log_congr P (fun _ => rfl) ht)
  have hd := hlog.trans (log_congr P (fun _ => rfl) hq)
  obtain ⟨ha,hb,ei,ej⟩ := log_decode hi hj hc
  have test := log_screen u (four_digits h 3) v (four_digits h 7) w (four_digits h 11) ha hb
  dsimp only [P,t] at ei ej
  dsimp only at test
  rw [ei, ej] at test
  exact test hi hj q (four_digits h 15) hd
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L66-L70 (via LTS Wiki)
lemma square_shift (e r : ℕ) : f ((10 ^ e * r) ^ 2) = f (r ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [mul_pow, ← pow_mul, f, Nat.digits_base_pow_mul (by decide) (pow_pos hr 2)]
    simp [f]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L81-L93 (via LTS Wiki)
lemma digit_factors (l : List ℕ) (h : ∀ u ∈ l, 0 < u ∧ u < 10) :
    ∃ a b c e : ℕ, l.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e := by
  induction l with
  | nil => exact ⟨0, 0, 0, 0, rfl⟩
  | cons u l ih =>
    obtain ⟨hu, hu'⟩ := h u (by simp)
    have digits : ∀ i : Fin 10, 0 < i.val → ∃ a b c e : Fin 4,
        i.val = 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ e.val := by decide +kernel
    obtain ⟨a, b, c, e, h₁⟩ := digits ⟨u, hu'⟩ hu
    obtain ⟨A, B, C, E, h₂⟩ := ih (fun v hv => h v (by simp [hv]))
    refine ⟨a.val + A, b.val + B, c.val + C, e.val + E, ?_⟩
    change u = _ at h₁
    rw [List.prod_cons, h₁, h₂]; simp only [pow_add]; ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L95-L109 (via LTS Wiki)
lemma normalized_first (x : ℕ) : ∃ z a b c : ℕ,
    f x = (10 ^ z * (2 ^ a * 3 ^ b * 7 ^ c)) ^ 2 ∨
    f x = (10 ^ z * (5 ^ (a + 1) * 3 ^ b * 7 ^ c)) ^ 2 := by
  obtain ⟨A, B, C, E, h⟩ := digit_factors ((Nat.digits 10 x).filter (· ≠ 0)) (by
    intro u hu
    obtain ⟨hd, hn⟩ := List.mem_filter.mp hu
    exact ⟨Nat.pos_of_ne_zero (by simpa using hn), Nat.digits_lt_base (by decide) hd⟩)
  unfold f; rw [h]
  rcases le_or_gt C A with hle | hlt
  · refine ⟨C, A-C, B, E, Or.inl ?_⟩
    have hA : 2 ^ A = (2 : ℕ) ^ C * 2 ^ (A - C) := by rw [← pow_add]; congr 1; omega
    rw [hA, show (10 : ℕ) = 2 * 5 by decide, mul_pow 2 5 C]; ring
  · refine ⟨A, C-A-1, B, E, Or.inr ?_⟩
    have hC : 5 ^ C = (5 : ℕ) ^ A * 5 ^ (C - A - 1 + 1) := by rw [← pow_add]; congr 1; omega
    rw [hC, show (10 : ℕ) = 2 * 5 by decide, mul_pow 2 5 A]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351327.R1.H2.R1.lean#L245-L264 (via LTS Wiki)
lemma remove_base {p a b c : ℕ} (hp : p = 2 ∨ p = 5)
    (h : f ((p ^ a * 3 ^ b * 7 ^ c) ^ 2) = 1) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    let r := p ^ (a+1) * 3 ^ b * 7 ^ c
    have hd : p ∣ r := ⟨p ^ a * 3 ^ b * 7 ^ c, by dsimp [r]; rw [pow_succ']; ring⟩
    have hd₂ : p ∣ r ^ 2 := dvd_pow hd (by decide)
    have hn : ¬ 10 ∣ r := by
      rcases hp with rfl | rfl
      · have h5 : r.Coprime 5 := (((by decide : Nat.Coprime 2 5).pow_left _).mul_left
            ((by decide : Nat.Coprime 3 5).pow_left _)).mul_left ((by decide : Nat.Coprime 7 5).pow_left _)
        intro dvd
        have := h5.symm.eq_one_of_dvd (dvd_trans (by decide : 5 ∣ 10) dvd)
        omega
      · have odd : Odd r := (((by decide : Odd (5:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow)).mul ((by decide : Odd (7:ℕ)).pow)
        obtain ⟨t, ht⟩ := odd
        omega
    have hs : r ^ 2 % 1000 = 1 := binary_square_suffix hn h
    rcases hp with rfl | rfl <;> omega


/-- Recover all four valuations directly from the decimal histogram. -/
lemma factor_counts (n : ℕ) :
    let d := Nat.digits 10 n
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    f n = (2^u * 5^(d.count 5) * 3^v * 7^(d.count 7))^2 := by
  let d := Nat.digits 10 n
  let l := d.filter (· ≠ 0)
  have hs : l.toFinset ⊆ Finset.range 10 := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by decide)
      (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  have hn : l.count 0 = 0 := List.count_eq_zero.mpr (by simp [l])
  have he (x : ℕ) (hx : x ≠ 0) : l.count x = d.count x :=
    List.count_filter (by simpa using hx)
  have e : l.prod = 2^(d.count 2) * 3^(d.count 3) * 4^(d.count 4) *
      5^(d.count 5) * 6^(d.count 6) * 7^(d.count 7) * 8^(d.count 8) * 9^(d.count 9) := by
    rw [Finset.prod_list_count_of_subset l _ hs]
    simp [Finset.prod_range_succ, hn, he]
  dsimp only
  unfold f
  change l.prod ^ 2 = _
  rw [e, show (4:ℕ) = 2^2 by decide, show (6:ℕ) = 2*3 by decide,
    show (8:ℕ) = 2^3 by decide, show (9:ℕ) = 3^2 by decide]
  congr 1
  simp only [← pow_mul, mul_pow, pow_add, d]
  ring

lemma strip_counts (n : ℕ) :
    let d := Nat.digits 10 n
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
    f n = (10^(min u (d.count 5)) * q)^2 := by
  intro d u v q
  have h2 : 2^u = (2:ℕ)^(min u (d.count 5)) * 2^(u-d.count 5) := by
    rw [← pow_add]; congr 1; omega
  have h5 : 5^(d.count 5) = (5:ℕ)^(min u (d.count 5)) * 5^(d.count 5-u) := by
    rw [← pow_add]; congr 1; omega
  have h : f n = (2^u * 5^(d.count 5) * 3^v * 7^(d.count 7))^2 := factor_counts n
  rw [h, h2, h5, show (10:ℕ) = 2*5 by decide, mul_pow 2 5]
  dsimp only [q]
  congr 1
  ring

/-- If a given root occurs, a further nonzero digit can be appended on the right. -/
lemma prepend_factor {r d : ℕ} (h : ∃ n, 0 < n ∧ f n = r^2) (hd : 0 < d) (hb : d < 10) :
    ∃ m : ℕ, 0 < m ∧ f m = (d*r)^2 := by
  obtain ⟨n, hn, hf⟩ := h
  refine ⟨d + 10*n, by omega, ?_⟩
  unfold f at hf ⊢
  rw [Nat.digits_add 10 (by decide) d n hb (Or.inl hd.ne')]
  simp [hd.ne', mul_pow]
  simpa using (Nat.pow_left_injective (by decide : 2 ≠ 0) hf)

lemma digit_power {r d : ℕ} (h : ∃ n, 0 < n ∧ f n = r^2) (hd : 0 < d) (hb : d < 10) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ f m = (d^a*r)^2 := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ' d a, mul_assoc]; exact prepend_factor ih hd hb

lemma realize_root (p a b c : ℕ) (hp : p = 2 ∨ p = 5) :
    ∃ n : ℕ, 0 < n ∧ f n = (p^a*3^b*7^c)^2 := by
  have h0 : ∃ n : ℕ, 0 < n ∧ f n = 1^2 := ⟨1, by decide, by decide⟩
  have h1 := digit_power (d := 7) h0 (by decide) (by decide) c
  have h2 := digit_power (d := 3) h1 (by decide) (by decide) b
  simpa only [mul_one, mul_assoc] using digit_power (d := p) h2 (by omega) (by omega) a

lemma binary_iff (n : ℕ) : f n = 1 ↔ ∀ d ∈ Nat.digits 10 n, d ≤ 1 := by
  unfold f
  simp only [Nat.pow_eq_one, Nat.reduceEqDiff, or_false]
  constructor
  · intro h x hx
    by_cases h0 : x = 0
    · omega
    have hx' : x ∈ (Nat.digits 10 n).filter (· ≠ 0) := List.mem_filter.mpr ⟨hx, by simpa using h0⟩
    have hd := List.dvd_prod hx'
    rw [h] at hd
    exact Nat.le_of_dvd (by decide) hd
  · intro h
    apply List.prod_eq_one
    intro d hd
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hd
    have he := h d ha
    have hn : d ≠ 0 := by simpa using hb
    omega

lemma quick_equiv : (∀ k : ℕ, IsTerm k → f^[3] k = 1) ↔
    ∀ p a b c : ℕ, p = 2 ∨ p = 5 →
      let r := p^a * 3^b * 7^c
      f (f (f (r^2))) = 1 → f (f (r^2)) = 1 := by
  constructor
  · intro H p a b c hp r hh
    obtain ⟨k,hk,he⟩ := realize_root p a b c hp
    change f k = r^2 at he
    have ht : IsTerm k := ⟨hk,4,(congrArg (fun y => f (f (f y))) he).trans hh⟩
    have hd : f (f (f k)) = 1 := H k ht
    exact (congrArg (fun y => f (f y)) he.symm).trans hd
  · intro H k hk
    obtain ⟨t,ht⟩ := hk.2
    clear hk
    induction t generalizing k with
    | zero =>
      change k = 1 at ht
      rw [ht]
      decide
    | succ t ih =>
      have h4 : f (f (f (f k))) = 1 := ih (f k) ht
      change f (f (f k)) = 1
      obtain ⟨z,a,b,c,he | he⟩ := normalized_first k
      · rw [he, square_shift] at h4 ⊢
        exact H 2 a b c (Or.inl rfl) h4
      · rw [he, square_shift] at h4 ⊢
        exact H 5 (a+1) b c (Or.inr rfl) h4

lemma nonzero_place {n k d : ℕ} (he : n / 10^k % 10 = d) (hd : d ≠ 0) :
    d ∈ Nat.digits 10 n := by
  rw [← Nat.getD_digits n k (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD] at he
  cases h : (Nat.digits 10 n)[k]? with
  | none => rw [h] at he; exact (hd he.symm).elim
  | some x =>
    rw [h] at he
    change x = d at he
    exact he ▸ List.mem_of_getElem? h

lemma suffix_625 {q : ℕ} (ho : Odd q) (hd : 25 ∣ q) :
    0 < (Nat.digits 10 (q^2)).count 6 := by
  have test : ∀ x : Fin 1000, Odd x.val → 25 ∣ x.val → x.val^2 % 1000 = 625 := by decide +kernel
  have hm : (q%1000)^2 % 1000 = q^2 % 1000 := (Nat.mod_modEq q 1000).pow 2
  have hh : q^2 % 1000 = 625 := by
    rw [← hm]
    apply test ⟨q%1000, by omega⟩
    · change Odd (q%1000)
      rw [Nat.odd_iff] at ho ⊢
      omega
    · change 25 ∣ q%1000
      omega
  exact List.count_pos_iff.mpr (nonzero_place (k := 2)
    (by change q^2 / 100 % 10 = 6; omega) (by decide))

lemma last_one_four {q : ℕ} (hq : ¬ 5 ∣ q)
    (hx : (Nat.digits 10 (q^2)).count 3 + (Nat.digits 10 (q^2)).count 6 +
      2*(Nat.digits 10 (q^2)).count 9 = 0) : q^2 % 10 = 1 ∨ q^2 % 10 = 4 := by
  have test : ∀ x : Fin 10, ¬ 5 ∣ x.val → x.val^2 % 10 = 1 ∨ x.val^2 % 10 = 4 ∨
      x.val^2 % 10 = 6 ∨ x.val^2 % 10 = 9 := by decide
  have hm : (q%10)^2 % 10 = q^2 % 10 := (Nat.mod_modEq q 10).pow 2
  have h := test ⟨q%10, by omega⟩ (by change ¬ 5 ∣ q%10; omega)
  dsimp only at h
  rw [hm] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have := List.count_pos_iff.mpr (nonzero_place (n := q^2) (k := 0) (d := 6)
      (by simpa using h) (by decide))
    omega
  · have := List.count_pos_iff.mpr (nonzero_place (n := q^2) (k := 0) (d := 9)
      (by simpa using h) (by decide))
    omega

/-- A square whose nonzero digit product has no factors three or seven
cannot start from a normalized root with two excess factors of five. -/
lemma possible_parent {u v w t q : ℕ} (hq : q = 2^(u-w) * 5^(w-u) * 3^v * 7^t)
    (hx : (Nat.digits 10 (q^2)).count 3 + (Nat.digits 10 (q^2)).count 6 +
      2*(Nat.digits 10 (q^2)).count 9 = 0) :
    w = u+1 ∨ (w ≤ u ∧ (q^2 % 10 = 1 ∨ q^2 % 10 = 4)) := by
  rcases le_or_gt w u with hw | hw
  · refine Or.inr ⟨hw, last_one_four ?_ hx⟩
    rw [Nat.sub_eq_zero_of_le hw, pow_zero, mul_one] at hq
    have hc : q.Coprime 5 := by
      rw [hq]
      exact (((by decide : Nat.Coprime 2 5).pow_left _).mul_left
        ((by decide : Nat.Coprime 3 5).pow_left _)).mul_left ((by decide : Nat.Coprime 7 5).pow_left _)
    intro hf
    have := hc.symm.eq_one_of_dvd hf
    omega
  left
  by_contra hn
  rw [Nat.sub_eq_zero_of_le hw.le, pow_zero, one_mul] at hq
  have ho : Odd q := by
    rw [hq]
    exact (((by decide : Odd (5 : ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow)).mul ((by decide : Odd (7:ℕ)).pow)
  have hd : 25 ∣ q := by
    rw [hq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 5 (by omega : 2 ≤ w-u)) _) _
  have := suffix_625 ho hd
  omega

lemma balanced_counts {n : ℕ} (h : f (f n) = 1) :
    let d := Nat.digits 10 n
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let i := d.count 3 + d.count 6 + 2*d.count 9
    d.count 5 = u ∧ f ((3^i * 7^(d.count 7))^2) = 1 := by
  intro d u i
  have hn : f n = (10^(min u (d.count 5)) *
      (2^(u-d.count 5) * 5^(d.count 5-u) * 3^i * 7^(d.count 7)))^2 := strip_counts n
  rw [hn, square_shift] at h
  rcases le_or_gt (d.count 5) u with hw | hw
  · rw [Nat.sub_eq_zero_of_le hw, pow_zero, mul_one] at h
    have hz := remove_base (Or.inl rfl) h
    rw [hz, pow_zero, one_mul] at h
    exact ⟨by omega,h⟩
  · rw [Nat.sub_eq_zero_of_le hw.le, pow_zero, one_mul] at h
    have hz := remove_base (Or.inr rfl) h
    omega

lemma balanced_value (n : ℕ) :
    let d := Nat.digits 10 n
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let i := d.count 3 + d.count 6 + 2*d.count 9
    d.count 5 = u → f n = (10^(d.count 5) * (3^i * 7^(d.count 7)))^2 := by
  intro d u i e
  have hn : f n = (10^(min u (d.count 5)) *
      (2^(u-d.count 5) * 5^(d.count 5-u) * 3^i * 7^(d.count 7)))^2 := strip_counts n
  rw [← e, min_self, Nat.sub_self, pow_zero, pow_zero, one_mul, one_mul] at hn
  exact hn

lemma unit_value {w i j : ℕ} :
    (10^w * (3^i * 7^j) : ℕ)^2 = 1 ↔ w = 0 ∧ i = 0 ∧ j = 0 := by
  simp

lemma count_criterion (r : ℕ) :
    (f (f (f (r^2))) = 1 → f (f (r^2)) = 1) ↔
    let d := Nat.digits 10 (r^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
    let e := Nat.digits 10 (q^2)
    let s := e.count 2 + 2*e.count 4 + e.count 6 + 3*e.count 8
    let i := e.count 3 + e.count 6 + 2*e.count 9
    let j := e.count 7
    e.count 5 = s → f ((3^i*7^j)^2) = 1 → e.count 5 = 0 ∧ i = 0 ∧ j = 0 := by
  let d := Nat.digits 10 (r^2)
  let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
  let v := d.count 3 + d.count 6 + 2*d.count 9
  let q := 2^(u-d.count 5) * 5^(d.count 5-u) * 3^v * 7^(d.count 7)
  have hr : f (r^2) = (10^(min u (d.count 5)) * q)^2 := strip_counts _
  rw [hr, square_shift]
  constructor
  · intro h _ _ _ _ _ _ _ _ hbal hlast
    apply unit_value.mp
    have he := balanced_value (q^2) hbal
    rw [← he]
    apply h
    rw [he, square_shift]
    exact hlast
  · intro h hhit
    obtain ⟨hbal,hlast⟩ := balanced_counts hhit
    rw [balanced_value (q^2) hbal]
    exact unit_value.mpr (h hbal hlast)

lemma last_five {u v w t q : ℕ} (hq : q = 2^(u-w) * 5^(w-u) * 3^v * 7^t)
    (he : w = u+1) : 0 < (Nat.digits 10 (q^2)).count 5 := by
  have hq' : q = 5 * 3^v * 7^t := by rw [hq, he]; simp
  have ho : Odd q := by
    rw [hq']
    exact ((by decide : Odd (5:ℕ)).mul ((by decide : Odd (3:ℕ)).pow)).mul ((by decide : Odd (7:ℕ)).pow)
  have hd : 5 ∣ q := by rw [hq']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu : q % 10 = 5 := by rw [Nat.odd_iff] at ho; omega
  have hm : (q%10)^2 % 10 = q^2 % 10 := (Nat.mod_modEq q 10).pow 2
  exact List.count_pos_iff.mpr (nonzero_place (k := 0)
    (by rw [pow_zero, Nat.div_one, ← hm, hu]; decide) (by decide))

/-- Every forbidden histogram would give a counterexample by constructing the
initial digit string. Thus all three conditions are necessary. -/
lemma necessary (H : ∀ k : ℕ, IsTerm k → f^[3] k = 1) : H1 ∧ H2 ∧ H3 := by
  have Hs := quick_equiv.mp H
  refine ⟨?_, ?_, ?_⟩
  · intro p a b c hp r d u v q e s i j hw hz hj hbal
    have last : f ((3^i * 7^j)^2) = 1 := by rw [hz, hj]; decide
    have hzero : e.count 5 = 0 := ((count_criterion r).mp (Hs p a b c hp) hbal last).1
    have hpos : 0 < e.count 5 := last_five (q := q) (v := v) (t := d.count 7) rfl hw
    exact hpos.ne' hzero
  · intro p a b c hp r d u v q e s i j _ _ hz hj hpos hbal
    have last : f ((3^i * 7^j)^2) = 1 := by rw [hz, hj]; decide
    exact hpos.ne' ((count_criterion r).mp (Hs p a b c hp) hbal last).1
  · intro p a b c hp r d u v q e s i j hbal hlarge _ _
    by_contra! h
    have last : f ((3^i * 7^j)^2) = 1 := (binary_iff _).mpr h
    have hz : i = 0 ∧ j = 0 := ((count_criterion r).mp (Hs p a b c hp) hbal last).2
    rw [hz.1, hz.2] at hlarge
    exact (by decide : ¬ 1000000 < max 0 0) hlarge

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351327.main := by
  intro h1 h2 h3
  apply quick_equiv.mpr
  intro p a b c hp r
  apply (count_criterion r).mpr
  intro d u v q e s i j hbal last
  by_cases small : max i j ≤ 1000000
  · obtain ⟨hz, hj⟩ := million_box last (max_le_iff.mp small).1 (max_le_iff.mp small).2
    refine ⟨?_,hz,hj⟩
    have shape := possible_parent (q := q) (u := u) (v := v) (w := d.count 5)
      (t := d.count 7) rfl hz
    rcases shape with hw | ⟨hw, tail⟩
    · exact (h1 p a b c hp hw hz hj hbal).elim
    · exact Nat.eq_zero_of_not_pos (fun hn => h2 p a b c hp hw tail hz hj hn hbal)
  · have large := Nat.lt_of_not_ge small
    have positive : 0 < i+j := by omega
    obtain ⟨x, hx, hx'⟩ := h3 p a b c hp hbal large (terminal_residue last) (terminal_weight last positive)
    exact (not_lt_of_ge ((binary_iff _).mp last x hx) hx').elim

end OMA.R_oeis_a351327_R2
