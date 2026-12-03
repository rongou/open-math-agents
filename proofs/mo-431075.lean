import OMAStatements.S_mo_431075
import Mathlib

/-!
# A counterexample to the coefficient-count conjecture

Use radix 1024 and take the weights in pairs. The first weight of pair n is
1024^n. The second is the degree of the product so far minus H(n+1), where
H(k) = 100*5^k - k^2*(Im (2+i)^k)^2.

Negative H separates the shifted copies of the product, multiplying its
number of unit coefficients by 1024. Nonnegative H creates an overlap at
the second weight. The radix weights supply all positions at the top of
the old product that this overlap can require, and the shifted constant
term then loses a unit coefficient.

The input weights obey a constant-coefficient recurrence. For the output,
arbitrarily late, arbitrarily long zero blocks of the difference between
the odd count times 1024 and the even count would force an eventual zero
tail if the series were rational. The Gaussian powers give both such
blocks and nonzero differences arbitrarily late.
-/

namespace MO431075

private def q12 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (q12 n).1 - (q12 n).2,
      (q12 n).1 + 2 * (q12 n).2)

def q1 (n : ℕ) : ℤ := (q12 n).2

@[simp] lemma gaussianIm_zero : q1 0 = 0 := rfl
@[simp] lemma gaussianIm_one : q1 1 = 1 := rfl

lemma q7 (n : ℕ) :
    q1 (n + 2) = 4 * q1 (n + 1) - 5 * q1 n := by
  simp only [q1, q12]
  ring

private lemma q63 (n : ℕ) : ¬ 5 ∣ q1 (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    change ¬ 5 ∣ q1 (n + 2)
    intro h
    apply ih
    have h4 := dvd_add h (dvd_mul_right (5 : ℤ) (q1 n))
    rw [q7, sub_add_cancel] at h4
    have h5 := dvd_mul_right (5 : ℤ) (q1 (n + 1))
    have hsub := dvd_sub h5 h4
    have heq : 5 * q1 (n + 1) - 4 * q1 (n + 1) = q1 (n + 1) := by
      ring
    rwa [heq] at hsub

private lemma q64 {n : ℕ} (hn : 0 < n) : q1 n ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  exact q63 k (h ▸ dvd_zero 5)

private def q38 : ℂ := ⟨2, 1⟩

private lemma q57 (n : ℕ) :
    q38 ^ n = ⟨((q12 n).1 : ℝ), (q1 n : ℝ)⟩ := by
  induction n with
  | zero => norm_num [q12, q1, Complex.ext_iff]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      simp only [q1, q12, q38, Complex.mul_re, Complex.mul_im,
        Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] <;> ring

private lemma q52 : ‖q38‖ = Real.sqrt 5 := by
  norm_num [Complex.norm_def, Complex.normSq_apply, q38]

private lemma q43 (n : ℕ) : ((Real.sqrt 5) ^ n) ^ 2 = (5 : ℝ) ^ n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]

lemma q78 (n : ℕ) : q1 n ^ 2 ≤ (5 : ℤ) ^ n := by
  have h := Complex.sq_norm_sub_sq_re (q38 ^ n)
  rw [norm_pow, q52, q43, q57] at h
  change (5 : ℝ) ^ n - ((q12 n).1 : ℝ) ^ 2 = (q1 n : ℝ) ^ 2 at h
  exact_mod_cast (show (q1 n : ℝ) ^ 2 ≤ (5 : ℝ) ^ n by
    linarith [sq_nonneg ((q12 n).1 : ℝ)])

private noncomputable def q4 : ℂ := q38 / (Real.sqrt 5 : ℂ)

private lemma q33 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

private lemma q50 : ‖q4‖ = 1 := by
  rw [q4, norm_div, q52, Complex.norm_of_nonneg q33.le,
    div_self q33.ne']

private lemma q39 (n : ℕ) : ‖q4 ^ n‖ = 1 := by
  rw [norm_pow, q50, one_pow]

private lemma q42 (n : ℕ) :
    (q4 ^ n).im = (q1 n : ℝ) / (Real.sqrt 5) ^ n := by
  rw [q4, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_im, q57]

private noncomputable def q8 (n : ℕ) : ℝ := |(q4 ^ n).im|

private lemma q21 (n : ℕ) : 0 ≤ q8 n := abs_nonneg _

private lemma q72 {n : ℕ} (hn : 0 < n) : 0 < q8 n := by
  rw [q8, q42, abs_pos]
  exact div_ne_zero (by exact_mod_cast q64 hn)
    (pow_ne_zero _ q33.ne')

def q3 (n : ℕ) : ℤ := 100 * 5 ^ n - (n : ℤ) ^ 2 * q1 n ^ 2

private lemma q25 (n : ℕ) :
    0 ≤ q3 n ↔ (n : ℝ) * q8 n ≤ 10 := by
  have hs : 0 < Real.sqrt 5 ^ n := pow_pos q33 _
  have hc : ((q3 n : ℤ) : ℝ) =
      (Real.sqrt 5 ^ n) ^ 2 * (100 - ((n : ℝ) * q8 n) ^ 2) := by
    rw [q8, q42, mul_pow, sq_abs, div_pow, q3]
    push_cast
    rw [← q43]
    field_simp
  rw [← Int.cast_nonneg_iff (R := ℝ), hc, mul_nonneg_iff_of_pos_left (pow_pos hs _),
    sub_nonneg]
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
  exact sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (q21 n)) (by norm_num)

private lemma q30 (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → d ≤ L → ε ≤ q8 d := by
  induction L with
  | zero => exact ⟨1, zero_lt_one, fun _ h hd => False.elim (by omega)⟩
  | succ L ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (q8 (L + 1)), lt_min hε (q72 (Nat.succ_pos L)), ?_⟩
    intro d hd hdL
    by_cases hd' : d ≤ L
    · exact (min_le_left _ _).trans (h d hd hd')
    · have he : d = L + 1 := by omega
      subst d
      exact min_le_right _ _

private lemma q41 (k : ℕ) :
    (q4 ^ k).im = Real.sin ((k : ℝ) * q4.arg) := by
  have h : Complex.exp ((q4.arg : ℂ) * Complex.I) = q4 := by
    simpa [q50] using Complex.norm_mul_exp_arg_mul_I q4
  calc
    (q4 ^ k).im =
        (Complex.exp ((k : ℂ) * ((q4.arg : ℂ) * Complex.I))).im := by
      rw [Complex.exp_nat_mul, h]
    _ = Real.sin ((k : ℝ) * q4.arg) := by
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_im]

private lemma q56 (k : ℕ) (a : ℤ) :
    q8 k ≤ Real.pi * |(k : ℝ) * (q4.arg / Real.pi) - (a : ℝ)| := by
  let x : ℝ := Real.pi * ((k : ℝ) * (q4.arg / Real.pi) - (a : ℝ))
  have hx : x + (a : ℝ) * Real.pi = (k : ℝ) * q4.arg := by
    dsimp [x]
    field_simp [Real.pi_ne_zero]
    ring
  rw [q8, q41, ← hx, Real.sin_add_int_mul_pi,
    abs_mul, abs_neg_one_zpow, one_mul]
  exact Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos Real.pi_pos])

private lemma q55 (Q : ℕ) (hQ : 0 < Q) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Q ∧ q8 k ≤ Real.pi / ((Q : ℝ) + 1) := by
  obtain ⟨k, hk, hkQ, ha⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (q4.arg / Real.pi) hQ
  refine ⟨k, hk, hkQ, ?_⟩
  calc
    q8 k ≤ _ := q56 k _
    _ ≤ Real.pi * (1 / ((Q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    _ = Real.pi / ((Q : ℝ) + 1) := by ring

lemma q54 (N : ℕ) : ∃ n ≥ N, 0 ≤ q3 n := by
  obtain ⟨ε, hε, hsmall⟩ := q30 N
  obtain ⟨Q, hQ⟩ := exists_nat_gt (Real.pi / ε)
  have hQpos : 0 < Q := by
    exact_mod_cast (div_pos Real.pi_pos hε).trans hQ
  have hbound : Real.pi / ((Q : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have h : Real.pi < (Q : ℝ) * ε := (div_lt_iff₀ hε).1 hQ
    nlinarith
  obtain ⟨k, hk, hkQ, hdev⟩ := q55 Q hQpos
  refine ⟨k, ?_, (q25 k).2 ?_⟩
  · by_contra! h
    exact (not_lt_of_ge (hsmall k hk h.le)) (hdev.trans_lt hbound)
  · have hq : 0 < (Q : ℝ) + 1 := by positivity
    have hkp : (k : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hkQ
    calc
      (k : ℝ) * q8 k ≤ ((Q : ℝ) + 1) * q8 k :=
        mul_le_mul_of_nonneg_right hkp (q21 k)
      _ ≤ Real.pi := by
        rw [mul_comm]
        exact (le_div_iff₀ hq).1 hdev
      _ ≤ 10 := by linarith [Real.pi_lt_four]

private lemma q67 (n d : ℕ) : q8 d ≤ q8 n + q8 (n + d) := by
  have hconj : starRingEnd ℂ (q4 ^ n) * q4 ^ n = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, q39]
    norm_num
  have heq : starRingEnd ℂ (q4 ^ n) * q4 ^ (n + d) = q4 ^ d := by
    rw [pow_add, ← mul_assoc, hconj, one_mul]
  have hreal (k : ℕ) : |(q4 ^ k).re| ≤ 1 := by
    simpa only [q39] using Complex.abs_re_le_norm (q4 ^ k)
  calc
    q8 d = |(q4 ^ n).re * (q4 ^ (n + d)).im -
        (q4 ^ n).im * (q4 ^ (n + d)).re| := by
      rw [q8, ← heq, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ = |(q4 ^ n).re| * q8 (n + d) +
        q8 n * |(q4 ^ (n + d)).re| := by simp only [q8, abs_mul]
    _ ≤ q8 n + q8 (n + d) := by
      simpa only [one_mul, mul_one, add_comm] using
        add_le_add (mul_le_mul_of_nonneg_right (hreal n) (q21 (n + d)))
          (mul_le_mul_of_nonneg_left (hreal (n + d)) (q21 n))

lemma q70 (N L : ℕ) :
    ∃ n ≥ N, ∀ j < L, q3 (n + j) < 0 := by
  obtain ⟨ε, hε, hsmall⟩ := q30 L
  obtain ⟨Q, hQ⟩ := exists_nat_gt (20 / ε)
  obtain ⟨k, hk, hpos⟩ := q54 (max N Q)
  refine ⟨k + 1, by omega, ?_⟩
  intro j hj
  have hd : j + 1 ≤ L := by omega
  rw [show k + 1 + j = k + (j + 1) by omega]
  by_contra! hpos'
  have hk' : (Q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show Q ≤ k by omega)
  have hsum := mul_le_mul_of_nonneg_left
    ((hsmall (j + 1) (Nat.succ_pos j) hd).trans (q67 k (j + 1)))
    (Nat.cast_nonneg k)
  have hn := (q25 k).1 hpos
  have hnd := (q25 (k + (j + 1))).1 hpos'
  have hlast : (k : ℝ) * q8 (k + (j + 1)) ≤ 10 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k (j + 1))
      (q21 _)).trans hnd
  have hq' : 20 < (Q : ℝ) * ε := (div_lt_iff₀ hε).1 hQ
  have hkε := hq'.trans_le (mul_le_mul_of_nonneg_right hk' hε.le)
  linarith only [hsum, hn, hlast, hkε]

end MO431075

namespace OMA.S_mo_431075

open Polynomial Finset

noncomputable def q9 (r a : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range (r + 1), X ^ (j * a)

theorem q16 (G : ℕ → ℕ) (r n : ℕ) :
    partialProduct G r (n + 1) = partialProduct G r n * q9 r (G (n + 1)) := by
  exact Finset.prod_range_succ _ _

private theorem q17 (p : Polynomial ℕ) (r a e : ℕ) :
    (p * q9 r a).coeff e =
      ∑ j ∈ range (r + 1), if j * a ≤ e then p.coeff (e - j * a) else 0 := by
  rw [q9, mul_sum]
  change Polynomial.lcoeff ℕ e (∑ j ∈ range (r + 1), p * X ^ (j * a)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_mul_X_pow']

theorem q53 (p : Polynomial ℕ) {r a j e : ℕ} (hj : j ≤ r) :
    p.coeff e ≤ (p * q9 r a).coeff (e + j * a) := by
  rw [q17]
  have h := Finset.single_le_sum
    (f := fun i : ℕ => if i * a ≤ e + j * a then p.coeff (e + j * a - i * a) else 0)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega : j < r + 1))
  simpa using h

theorem q40 {p : Polynomial ℕ} {d r a : ℕ}
    (hp : ∀ e > d, p.coeff e = 0) :
    ∀ e > d + r * a, (p * q9 r a).coeff e = 0 := by
  intro e he
  rw [q17]
  apply Finset.sum_eq_zero
  intro j hj
  have hja : j * a ≤ r * a := Nat.mul_le_mul_right a (by
    have := mem_range.mp hj
    omega)
  split
  · exact hp _ (by omega)
  · rfl

theorem q36 {p : Polynomial ℕ} {r a : ℕ} (ha : 0 < a) :
    (p * q9 r a).coeff 0 = p.coeff 0 := by
  rw [q17, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have : 0 < j * a := Nat.mul_pos (Nat.pos_of_ne_zero hj) ha
    simp [not_le.mpr this]
  · simp

def q6 (p : Polynomial ℕ) : Finset ℕ :=
  p.support.filter fun e => p.coeff e = 1

private theorem q24 {p : Polynomial ℕ} {e : ℕ} :
    e ∈ q6 p ↔ p.coeff e = 1 := by
  simp only [q6, mem_filter, mem_support_iff]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

private def q18 (p : Polynomial ℕ) (a j : ℕ) : Finset ℕ :=
  (q6 p).image fun e => e + j * a

private def q13 (p : Polynomial ℕ) (r a : ℕ) : Finset ℕ :=
  (range (r + 1)).biUnion (q18 p a)

private theorem q32 {p : Polynomial ℕ} {a j e : ℕ} :
    e ∈ q18 p a j ↔ ∃ x, p.coeff x = 1 ∧ x + j * a = e := by
  simp [q18, q24]

private theorem q27 {p : Polynomial ℕ} {r a e : ℕ} :
    e ∈ q13 p r a ↔
      ∃ j ≤ r, ∃ x, p.coeff x = 1 ∧ x + j * a = e := by
  simp only [q13, mem_biUnion, mem_range, q32]
  simp only [Nat.lt_succ_iff]

private theorem q37 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 := by
  classical
  by_contra! none
  have hz : ∀ i ∈ s, f i = 0 := by
    intro i hi
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
    rw [h] at hle
    have hne := none i hi
    omega
  rw [Finset.sum_eq_zero hz] at h
  omega

private theorem q34 (p : Polynomial ℕ) (r a : ℕ) :
    q6 (p * q9 r a) ⊆ q13 p r a := by
  intro e he
  rw [q24, q17] at he
  obtain ⟨j, hj, h⟩ := q37 _ _ he
  rw [mem_range, Nat.lt_succ_iff] at hj
  split at h
  · rename_i hja
    exact q27.mpr ⟨j, hj, e - j * a, h, by omega⟩
  · omega

private theorem q51 (p : Polynomial ℕ) (r a : ℕ) :
    (q13 p r a).card ≤ (r + 1) * (q6 p).card := by
  classical
  calc
    _ ≤ ∑ j ∈ range (r + 1), (q18 p a j).card := Finset.card_biUnion_le
    _ = _ := by
      simp [q18, Finset.card_image_of_injective _ (add_left_injective _)]

theorem q31 {p : Polynomial ℕ} {d r a : ℕ}
    (bound : ∀ e > d, p.coeff e = 0) (ha : d < a) :
    (q6 (p * q9 r a)).card = (r + 1) * (q6 p).card := by
  classical
  have sep : ∀ {x y i j : ℕ}, x ≤ d → y ≤ d → x + i * a = y + j * a → i = j := by
    intro x y i j hx hy eq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hmul := Nat.mul_le_mul_right a (show i + 1 ≤ j by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rfl
    · have hmul := Nat.mul_le_mul_right a (show j + 1 ≤ i by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have fromShift : q13 p r a ⊆ q6 (p * q9 r a) := by
    intro e he
    obtain ⟨j, hj, x, hx, rfl⟩ := q27.mp he
    have hxd : x ≤ d := by
      by_contra! h
      rw [bound x h] at hx
      omega
    rw [q24, q17, Finset.sum_eq_single j]
    · simpa [show j * a ≤ x + j * a by omega] using hx
    · intro i hi hij
      split
      · rename_i hie
        apply bound
        by_contra! hd
        exact hij (sep hd hxd (by omega))
      · rfl
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  rw [Finset.Subset.antisymm (q34 p r a) fromShift, q13,
    Finset.card_biUnion]
  · simp [q18, Finset.card_image_of_injective _ (add_left_injective _)]
  · intro i hi j hj hij
    change Disjoint (q18 p a i) (q18 p a j)
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, hxe⟩ := q32.mp he
    obtain ⟨y, hy, hye⟩ := q32.mp he'
    have hxd : x ≤ d := by
      by_contra! h
      rw [bound x h] at hx
      omega
    have hyd : y ≤ d := by
      by_contra! h
      rw [bound y h] at hy
      omega
    exact hij (sep hxd hyd (hxe.trans hye.symm))

theorem q35 {p : Polynomial ℕ} {r a : ℕ}
    (hr : 0 < r) (hp : p.coeff 0 = 1) (ha : 0 < p.coeff a) :
    (q6 (p * q9 r a)).card < (r + 1) * (q6 p).card := by
  classical
  have inShift : a ∈ q13 p r a :=
    q27.mpr ⟨1, by omega, 0, hp, by simp⟩
  have notUnit : a ∉ q6 (p * q9 r a) := by
    intro h
    rw [q24, q17] at h
    let f : ℕ → ℕ := fun i => if i * a ≤ a then p.coeff (a - i * a) else 0
    have hle : ∑ i ∈ ({0, 1} : Finset ℕ), f i ≤ ∑ i ∈ range (r + 1), f i :=
      Finset.sum_le_sum_of_subset (by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega))
    change ∑ i ∈ range (r + 1), f i = 1 at h
    rw [h] at hle
    norm_num [f, hp] at hle
    omega
  have proper : q6 (p * q9 r a) ⊂ q13 p r a := by
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨q34 p r a, fun heq => notUnit (heq ▸ inShift)⟩
  exact (Finset.card_lt_card proper).trans_le (q51 p r a)

/-- A polynomial contains every exponent within `width - 1` of its top exponent. -/
def q15 (p : Polynomial ℕ) (d width : ℕ) : Prop :=
  width ≤ d + 1 ∧ ∀ t < width, 0 < p.coeff (d - t)

/-- The base-`r+1` digit factor expands a top interval by the full radix. -/
theorem q60 {p : Polynomial ℕ} {d r a : ℕ}
    (ha : 0 < a) (h : q15 p d a) :
    q15 (p * q9 r a) (d + r * a) ((r + 1) * a) := by
  rcases h with ⟨hda, hpos⟩
  rw [q15, Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, ?_⟩
  intro t ht
  have hq : t / a ≤ r := by
    have hh : t < (r + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]
      exact ht
    have := (Nat.div_lt_iff_lt_mul ha).mpr hh
    omega
  have hm := Nat.mod_lt t ha
  have hmod := Nat.mod_add_div t a
  have hmul := Nat.sub_mul r (t / a) a
  rw [Nat.mul_comm a (t / a)] at hmod
  have hmle := Nat.mul_le_mul_right a hq
  have he : d + r * a - t = (d - t % a) + (r - t / a) * a := by omega
  rw [he]
  exact (hpos (t % a) hm).trans_le (q53 p (Nat.sub_le _ _))

theorem q65 {p : Polynomial ℕ} {d r a width : ℕ}
    (h : q15 p d width) :
    q15 (p * q9 r a) (d + r * a) width := by
  refine ⟨by have := h.1; omega, ?_⟩
  intro t ht
  have he : d + r * a - t = (d - t) + r * a := by
    have := h.1
    omega
  rw [he]
  exact (h.2 t ht).trans_le (q53 p (le_refl _))

end OMA.S_mo_431075

namespace OMA.S_mo_431075

open Filter Polynomial

/-- The accumulated degree after `n` pairs of factors. -/
def q22 (h : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let d := q22 h n + 1023 * 1024 ^ n
    d + 1023 * ((d : ℤ) - h (n + 1)).toNat

def q20 (h : ℕ → ℤ) (n : ℕ) : ℕ :=
  q22 h n + 1023 * 1024 ^ n

def q2 (h : ℕ → ℤ) (n : ℕ) : ℕ :=
  ((q20 h n : ℤ) - h (n + 1)).toNat

def q10 (h : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m % 2 = 0 then 1024 ^ (m / 2) else q2 h (m / 2)

theorem q58 (h : ℕ → ℤ) (n : ℕ) :
    q10 h (2 * n + 1) = 1024 ^ n := by
  rw [q10]
  simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

theorem q29 (h : ℕ → ℤ) (n : ℕ) :
    q10 h (2 * n + 2) = q2 h n := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, q10]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

theorem q46 (h : ℕ → ℤ) (n : ℕ) :
    q22 h (n + 1) = q20 h n + 1023 * q2 h n := rfl

theorem q19 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (q2 h n : ℤ) = (q20 h n : ℤ) - h (n + 1) := by
  unfold q2
  apply Int.toNat_of_nonneg
  have hbound := upper n
  have hprev : 0 ≤ (q22 h n : ℤ) := Int.natCast_nonneg _
  have hpow : 0 ≤ (1024 : ℤ)^n := by positivity
  unfold q20
  push_cast
  linarith

theorem q44 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    1024^n ≤ q2 h n := by
  have hcast := q19 h upper n
  have hn : ((1024^n : ℕ) : ℤ) ≤ (q2 h n : ℤ) := by
    rw [hcast]
    have hbound := upper n
    have hprev : 0 ≤ (q22 h n : ℤ) := Int.natCast_nonneg _
    have hpow : 0 ≤ (1024 : ℤ)^n := by positivity
    unfold q20
    push_cast
    linarith
  exact_mod_cast hn

theorem q48 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (m : ℕ) :
    1024^(m / 2) ≤ q10 h (m + 1) := by
  rw [q10]
  split
  · rfl
  · exact q44 h upper _

theorem q71 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) :
    ∀ n, 0 < n → 0 < q10 h n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (pow_pos (by decide : 0 < (1024 : ℕ)) _).trans_le (q48 h upper m)

theorem q77 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) :
    Tendsto (q10 h) atTop atTop := by
  refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨2*b+1, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have lower := q48 h upper n
  have hb : b ≤ n / 2 := by omega
  have hx : n / 2 ≤ (1024 : ℕ)^(n / 2) := by
    generalize n / 2 = x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [pow_succ]
      have hp : 0 < (1024 : ℕ)^x := by positivity
      omega
  exact hb.trans (hx.trans lower)

theorem q26 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (q2 h (n + 1) : ℤ) =
      1024 * (q2 h n : ℤ) +
        1023 * (1024 : ℤ)^(n + 1) + h (n + 1) - h (n + 2) := by
  have hold := q19 h upper n
  rw [q19 h upper (n + 1)]
  unfold q20
  rw [q46]
  push_cast
  linarith

private def q76 (p : Polynomial ℕ) (d w : ℕ) : Prop :=
  p.coeff 0 = 1 ∧ (∀ e > d, p.coeff e = 0) ∧ q15 p d w

private theorem q68 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    q76 (partialProduct (q10 h) 1023 (2 * n)) (q22 h n) (1024^n) ∧
      q76 (partialProduct (q10 h) 1023 (2 * n + 1))
        (q20 h n) (1024^(n + 1)) := by
  have expand (i : ℕ)
      (he : q76 (partialProduct (q10 h) 1023 (2 * i)) (q22 h i) (1024^i)) :
      q76 (partialProduct (q10 h) 1023 (2 * i + 1))
        (q20 h i) (1024^(i + 1)) := by
    rw [q16, q58]
    have hp : 0 < (1024 : ℕ)^i := by positivity
    refine ⟨(q36 hp).trans he.1, q40 he.2.1, ?_⟩
    rw [pow_succ']
    exact q60 hp he.2.2
  induction n with
  | zero =>
    have h₀ : q76 (partialProduct (q10 h) 1023 (2 * 0)) (q22 h 0) (1024^0) := by
      change q76 1 0 1
      refine ⟨by simp, fun e he => ?_, by simp [q15]⟩
      rw [Polynomial.coeff_one, if_neg (by omega)]
    exact ⟨h₀, expand 0 h₀⟩
  | succ n ih =>
    have he : q76 (partialProduct (q10 h) 1023 (2 * (n+1)))
        (q22 h (n+1)) (1024^(n+1)) := by
      rw [show 2 * (n + 1) = (2*n+1) + 1 by omega, q16]
      rw [show 2*n+1+1 = 2*n+2 by omega, q29, q46]
      have hpos := q71 h upper (2*n+2) (by omega)
      rw [q29] at hpos
      exact ⟨(q36 hpos).trans ih.2.1,
        q40 ih.2.2.1, q65 ih.2.2.2⟩
    exact ⟨he, expand (n+1) he⟩

theorem q75 (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (1024 : ℚ) * (coefficientCount (q10 h) 1023 1 (2*n+1) : ℚ) -
      (coefficientCount (q10 h) 1023 1 (2*n+2) : ℚ) = 0 ↔ h (n + 1) < 0 := by
  let p := partialProduct (q10 h) 1023 (2*n+1)
  let a := q2 h n
  have hn := (q68 h upper n).2
  have ha := q19 h upper n
  change (a : ℤ) = (q20 h n : ℤ) - h (n + 1) at ha
  have hrw : partialProduct (q10 h) 1023 (2*n+2) = p * q9 1023 a := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, q16]
    rw [show 2*n+1+1 = 2*n+2 by omega, q29]
  unfold coefficientCount
  rw [hrw]
  change (1024 : ℚ) * ((q6 p).card : ℚ) -
    ((q6 (p * q9 1023 a)).card : ℚ) = 0 ↔ _
  by_cases hh : h (n + 1) < 0
  · have da : q20 h n < a := by omega
    have heq := q31 (r := 1023) hn.2.1 da
    simp only [Nat.reduceAdd] at heq
    change (q6 (p * q9 1023 a)).card = 1024 * (q6 p).card at heq
    rw [heq]
    push_cast
    simp [hh]
  · have nonneg : 0 ≤ h (n + 1) := by omega
    have htop : (h (n+1)).toNat < 1024^(n+1) := by
      have hp : 0 < (1024 : ℤ)^n := by positivity
      have hcast := Int.toNat_of_nonneg nonneg
      have hu := upper n
      have ht : ((h (n+1)).toNat : ℤ) < ((1024^(n+1) : ℕ) : ℤ) := by
        rw [hcast]
        push_cast
        rw [pow_succ]
        linarith
      exact_mod_cast ht
    have eqa : a = q20 h n - (h (n+1)).toNat := by
      have := Int.toNat_of_nonneg nonneg
      omega
    have hcoeff : 0 < p.coeff a := by rw [eqa]; exact hn.2.2.2 _ htop
    have hlt := q35 (r := 1023) (by decide) hn.1 hcoeff
    have hlt' : ((q6 (p * q9 1023 a)).card : ℚ) <
        (1024 : ℚ) * ((q6 p).card : ℚ) := by
      exact_mod_cast hlt
    exact iff_of_false (by linarith) hh

end OMA.S_mo_431075

namespace OMA.S_mo_431075

open MO431075
open Finset

theorem q47 (n : ℕ) : q3 (n + 1) ≤ 505 * (1024 : ℤ)^n := by
  have hpow : (5 : ℤ)^n ≤ (1024 : ℤ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp : 0 ≤ (1024 : ℤ)^n := by positivity
  have hsq : 0 ≤ ((n + 1 : ℕ) : ℤ)^2 * q1 (n + 1)^2 := by positivity
  unfold q3
  rw [pow_succ]
  linarith

/-- The polynomial is `((T-5)*(T^2-6*T+25))^3`. -/
private theorem q23 (n : ℕ) :
    -1953125 * q3 n + 2578125 * q3 (n + 1) - 1650000 * q3 (n + 2) + 667000 * q3 (n + 3) - 186450 * q3 (n + 4) + 37290 * q3 (n + 5) - 5336 * q3 (n + 6) + 528 * q3 (n + 7) - 33 * q3 (n + 8) + q3 (n + 9) = 0 := by
  have h2 : q1 (n + 2) = (4) * q1 (n + 1) + (-5) * q1 n := by
    rw [show n + 2 = n + 2 by omega, q7]
    ring
  have h3 : q1 (n + 3) = (11) * q1 (n + 1) + (-20) * q1 n := by
    rw [show n + 3 = (n + 1) + 2 by omega, q7]
    change 4 * q1 (n + 2) - 5 * q1 (n + 1) = _
    rw [h2]
    ring
  have h4 : q1 (n + 4) = (24) * q1 (n + 1) + (-55) * q1 n := by
    rw [show n + 4 = (n + 2) + 2 by omega, q7]
    change 4 * q1 (n + 3) - 5 * q1 (n + 2) = _
    rw [h3, h2]
    ring
  have h5 : q1 (n + 5) = (41) * q1 (n + 1) + (-120) * q1 n := by
    rw [show n + 5 = (n + 3) + 2 by omega, q7]
    change 4 * q1 (n + 4) - 5 * q1 (n + 3) = _
    rw [h4, h3]
    ring
  have h6 : q1 (n + 6) = (44) * q1 (n + 1) + (-205) * q1 n := by
    rw [show n + 6 = (n + 4) + 2 by omega, q7]
    change 4 * q1 (n + 5) - 5 * q1 (n + 4) = _
    rw [h5, h4]
    ring
  have h7 : q1 (n + 7) = (-29) * q1 (n + 1) + (-220) * q1 n := by
    rw [show n + 7 = (n + 5) + 2 by omega, q7]
    change 4 * q1 (n + 6) - 5 * q1 (n + 5) = _
    rw [h6, h5]
    ring
  have h8 : q1 (n + 8) = (-336) * q1 (n + 1) + (145) * q1 n := by
    rw [show n + 8 = (n + 6) + 2 by omega, q7]
    change 4 * q1 (n + 7) - 5 * q1 (n + 6) = _
    rw [h7, h6]
    ring
  have h9 : q1 (n + 9) = (-1199) * q1 (n + 1) + (1680) * q1 n := by
    rw [show n + 9 = (n + 7) + 2 by omega, q7]
    change 4 * q1 (n + 8) - 5 * q1 (n + 7) = _
    rw [h8, h7]
    ring
  unfold q3
  rw [h9, h8, h7, h6, h5, h4, h3, h2]
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private theorem q11 (n : ℕ) :
    (q2 q3 (n+2) : ℤ) -
      2048 * (q2 q3 (n+1) : ℤ) +
      1048576 * (q2 q3 n : ℤ) =
        1025 * q3 (n+2) - q3 (n+3) - 1024 * q3 (n+1) := by
  have h₀ := q26 q3 q47 n
  have h₁ := q26 q3 q47 (n + 1)
  rw [pow_succ (1024 : ℤ) (n + 1)] at h₁
  linear_combination h₁ - 1024 * h₀

/-- The additional factor of `(T-1024)^2` eliminates the first-order
recursion and the powers of the radix in its forcing term. -/
private theorem q61 (n : ℕ) :
    -2048000000000 * (q2 q3 n : ℤ) + 2707360000000 * (q2 q3 (n + 1) : ℤ) - 1735432353125 * (q2 q3 (n + 2) : ℤ) + 702781970125 * (q2 q3 (n + 3) : ℤ) - 196874661200 * (q2 q3 (n + 4) : ℤ) + 39483915640 * (q2 q3 (n + 5) : ℤ) - 5671757906 * (q2 q3 (n + 6) : ℤ) + 564613546 * (q2 q3 (n + 7) : ℤ) - 35689688 * (q2 q3 (n + 8) : ℤ) + 1116688 * (q2 q3 (n + 9) : ℤ) - 2081 * (q2 q3 (n + 10) : ℤ) + (q2 q3 (n + 11) : ℤ) = 0 := by
  linear_combination -1953125 * q11 n + 2578125 * q11 (n + 1) - 1650000 * q11 (n + 2) + 667000 * q11 (n + 3) - 186450 * q11 (n + 4) + 37290 * q11 (n + 5) - 5336 * q11 (n + 6) + 528 * q11 (n + 7) - 33 * q11 (n + 8) + q11 (n + 9) +
    1025 * q23 (n+2) - q23 (n+3) -
    1024 * q23 (n+1)

private theorem q66 (n : ℕ) :
    -2048000000000 * (1024 : ℤ)^n + 2707360000000 * (1024 : ℤ)^(n + 1) - 1735432353125 * (1024 : ℤ)^(n + 2) + 702781970125 * (1024 : ℤ)^(n + 3) - 196874661200 * (1024 : ℤ)^(n + 4) + 39483915640 * (1024 : ℤ)^(n + 5) - 5671757906 * (1024 : ℤ)^(n + 6) + 564613546 * (1024 : ℤ)^(n + 7) - 35689688 * (1024 : ℤ)^(n + 8) + 1116688 * (1024 : ℤ)^(n + 9) - 2081 * (1024 : ℤ)^(n + 10) + (1024 : ℤ)^(n + 11) = 0 := by
  simp only [pow_add]
  ring

private def q5 : Fin 12 → ℤ :=
  ![-2048000000000, 2707360000000, -1735432353125, 702781970125, -196874661200, 39483915640, -5671757906, 564613546, -35689688, 1116688, -2081, 1]

private theorem q49 (n : ℕ) (hn : 0 < n) :
    ∑ j : Fin 12, q5 j * (q10 q3 (n + 2 * j.val) : ℤ) = 0 := by
  let m := (n-1)/2
  have he : n = 2*m+1 ∨ n = 2*m+2 := by dsimp [m]; omega
  rcases he with he | he
  · rw [he]
    have odd (j : Fin 12) :
        q10 q3 (2*m+1+2*j.val) = 1024^(m+j.val) := by
      rw [show 2*m+1+2*j.val = 2*(m+j.val)+1 by omega, q58]
    simp only [odd, Nat.cast_pow, Nat.cast_ofNat, q5, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination q66 m
  · rw [he]
    have even (j : Fin 12) :
        q10 q3 (2*m+2+2*j.val) = q2 q3 (m+j.val) := by
      rw [show 2*m+2+2*j.val = 2*(m+j.val)+2 by omega, q29]
    simp only [even, q5, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination q61 m

open Polynomial

private noncomputable def q14 : Polynomial ℚ :=
  ∑ j : Fin 12, Polynomial.monomial (2 * (11 - j.val)) (q5 j : ℚ)

private theorem q45 : q14.coeff 0 ≠ 0 := by
  unfold q14
  change Polynomial.lcoeff ℚ 0
    (∑ j : Fin 12, Polynomial.monomial (2 * (11 - j.val)) (q5 j : ℚ)) ≠ 0
  rw [map_sum, Finset.sum_eq_single (11 : Fin 12)]
  · norm_num [Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      show q5 (11 : Fin 12) = 1 by decide]
  · intro j _ hj
    have hj' : j.val ≠ 11 := fun h => hj (Fin.ext (by simpa using h))
    have hlt := j.isLt
    have hpos : 2 * (11 - j.val) ≠ 0 := by omega
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
  · simp

noncomputable def q28 : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (q10 q3 n : ℚ))

private theorem q62 (n : ℕ) (hn : 23 ≤ n) :
    PowerSeries.coeff n ((q14 : PowerSeries ℚ) * q28) = 0 := by
  have hsum : (q14 : PowerSeries ℚ) =
      ∑ j : Fin 12, PowerSeries.monomial (2*(11-j.val)) (q5 j : ℚ) := by
    unfold q14
    change (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (∑ j : Fin 12, Polynomial.monomial (2*(11-j.val)) (q5 j : ℚ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Polynomial.coe_monomial _ _
  rw [hsum, Finset.sum_mul, map_sum]
  have hm (j : Fin 12) : PowerSeries.coeff n
      (PowerSeries.monomial (2 * (11-j.val)) (q5 j : ℚ) * q28) =
      (q5 j : ℚ) * (q10 q3 ((n-22) + 2*j.val) : ℚ) := by
    have jlt := j.isLt
    have hle : 2 * (11-j.val) ≤ n := by omega
    rw [← Polynomial.coe_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      mul_assoc, mul_comm (_ ^ _) q28,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', if_pos hle,
      q28, PowerSeries.coeff_mk]
    rw [show n - 2 * (11 - j.val) = (n - 22) + 2 * j.val by omega]
  simp only [hm]
  exact_mod_cast q49 (n-22) (by omega)

theorem q74 : IsRational q28 := by
  classical
  let t := (q14 : PowerSeries ℚ) * q28
  refine ⟨PowerSeries.trunc 23 t, q14, q45, ?_⟩
  change t = (PowerSeries.trunc 23 t : PowerSeries ℚ)
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i h
    exact q62 n (by omega)

end OMA.S_mo_431075

namespace MO431075Recurrence

open OMA.S_mo_431075 (IsRational)
open scoped BigOperators

private theorem q59 (p : Polynomial ℚ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = p.coeff n * (-1 : ℚ) ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial k a =>
    have hx : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X := by simp
    have hpow : (-Polynomial.X : Polynomial ℚ) ^ k =
        Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
      rw [hx, mul_pow, map_pow]
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : k = n <;> simp [Polynomial.coeff_monomial, h]

private theorem q73 (q : Polynomial ℚ) (f : ℕ → ℚ) {n : ℕ}
    (hn : q.natDegree ≤ n) :
    PowerSeries.coeff n ((q : PowerSeries ℚ) * PowerSeries.mk f) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * f (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro i hi hnot
  have hdeg : q.natDegree < i := by
    simp only [Finset.mem_range, not_lt] at hnot
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-- The rational denominator can be made even by multiplying by its reflection at zero.
This gives an eventual homogeneous recurrence for a linear combination of the odd and even
decimations. A zero block of the recurrence's order then forces an identically zero tail. -/
theorem q69 (f : ℕ → ℚ) (c : ℚ)
    (hf : IsRational (PowerSeries.mk f))
    (hblocks : ∀ d B : ℕ, ∃ m : ℕ, B ≤ m ∧
      ∀ j < d, c * f (2 * (m + j) + 1) - f (2 * (m + j) + 2) = 0) :
    ∃ M : ℕ, ∀ n ≥ M, c * f (2 * n + 1) - f (2 * n + 2) = 0 := by
  obtain ⟨p, q, hq, heq⟩ := hf
  let w := q * q.comp (-Polynomial.X)
  let v := q.comp (-Polynomial.X) * p
  let d := w.natDegree
  let B := d + v.natDegree + 1
  let g (n : ℕ) := c * f (2 * n + 1) - f (2 * n + 2)
  have h0 : w.coeff 0 ≠ 0 := by
    simpa [w, Polynomial.mul_coeff_zero, q59] using mul_ne_zero hq hq
  have hreflect : w.comp (-Polynomial.X) = w := by
    unfold w
    rw [Polynomial.mul_comp_neg_X, Polynomial.comp_neg_X_comp_neg_X, mul_comm]
  have hodd (i : ℕ) (hi : Odd i) : w.coeff i = 0 := by
    have h := congrArg (fun q : Polynomial ℚ => q.coeff i) hreflect
    change (w.comp (-Polynomial.X)).coeff i = w.coeff i at h
    rw [q59, hi.neg_one_pow, mul_neg_one] at h
    linarith
  have hseries : (w : PowerSeries ℚ) * PowerSeries.mk f = (v : PowerSeries ℚ) := by
    unfold w v
    rw [mul_comm q, Polynomial.coe_mul, mul_assoc, heq, Polynomial.coe_mul]
  have hsum (n : ℕ) (hd : d ≤ n) (hn : v.natDegree < n) :
      ∑ i ∈ Finset.range (d + 1), w.coeff i * f (n - i) = 0 := by
    rw [← q73 w f hd, hseries, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  have hforce (n : ℕ) (hn : B ≤ n)
      (hprev : ∀ j, 0 < j → j ≤ d → g (n - j) = 0) : g n = 0 := by
    have hd : d ≤ n := by dsimp [B] at hn; omega
    have hv : v.natDegree < n := by dsimp [B] at hn; omega
    have hrec :
        ∑ i ∈ Finset.range (d + 1), w.coeff i *
          (c * f (2 * n + 1 - i) - f (2 * n + 2 - i)) = 0 := by
      calc
        _ = c * (∑ i ∈ Finset.range (d + 1), w.coeff i * f (2 * n + 1 - i)) -
              ∑ i ∈ Finset.range (d + 1), w.coeff i * f (2 * n + 2 - i) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 0 := by
          rw [hsum (2 * n + 1) (by omega) (by omega),
            hsum (2 * n + 2) (by omega) (by omega), mul_zero, sub_self]
    rw [Finset.sum_eq_single 0] at hrec
    · simpa [g, h0] using hrec
    · intro i hi hi0
      have hi_le : i ≤ d := by simpa using hi
      by_cases he : Even i
      · obtain ⟨j, hj⟩ := he
        have he1 : 2 * n + 1 - i = 2 * (n - j) + 1 := by omega
        have he2 : 2 * n + 2 - i = 2 * (n - j) + 2 := by omega
        rw [he1, he2]
        change w.coeff i * g (n - j) = 0
        rw [hprev j (by omega) (by omega), mul_zero]
      · rw [hodd i (Nat.not_even_iff_odd.mp he), zero_mul]
    · simp
  obtain ⟨m, hm, hblock⟩ := hblocks d B
  refine ⟨m, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmn
    by_cases hnd : n < m + d
    · have h := hblock (n - m) (by omega)
      rwa [Nat.add_sub_of_le hmn] at h
    · apply hforce n (hm.trans hmn)
      intro j hj0 hjd
      exact ih (n - j) (by omega) (by omega)

end MO431075Recurrence

open OMA.S_mo_431075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431075.main) := by
  intro claim
  let G := q10 MO431075.q3
  have hG : IsRational (PowerSeries.mk (fun n => if n = 0 then 0 else (G n : ℚ))) := by
    have h : PowerSeries.mk (fun n => if n = 0 then 0 else (G n : ℚ)) = q28 := by
      apply PowerSeries.ext
      intro n
      rw [q28, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [G, q10]
      | succ n => simp [G]
    exact h.symm ▸ q74
  let f : ℕ → ℚ := fun n => (coefficientCount G 1023 1 n : ℚ)
  have hf : IsRational (PowerSeries.mk f) :=
    claim G (q71 _ q47) (q77 _ q47) hG
      1023 1 (by decide) (by decide)
  have gap (n : ℕ) :
      1024 * f (2*n+1) - f (2*n+2) = 0 ↔ MO431075.q3 (n+1) < 0 :=
    q75 _ q47 n
  obtain ⟨M, tail⟩ := MO431075Recurrence.q69 f 1024 hf (by
    intro d B
    obtain ⟨m, hm, run⟩ := MO431075.q70 (B+1) d
    refine ⟨m-1, by omega, fun j hj => (gap _).mpr ?_⟩
    rw [show m - 1 + j + 1 = m + j by omega]
    exact run j hj)
  obtain ⟨n, hn, hsgn⟩ := MO431075.q54 (M+1)
  have hneg := (gap (n-1)).mp (tail (n-1) (by omega))
  rw [show n - 1 + 1 = n by omega] at hneg
  exact (not_lt_of_ge hsgn) hneg
