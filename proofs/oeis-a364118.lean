import OMAStatements.S_oeis_a364118
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace A364118

/-! ### Rational divisibility -/

section Divisibility

def Div (p e : ℕ) (x : ℚ) : Prop :=
  padicNorm p x ≤ (p : ℚ)⁻¹ ^ e

variable {p e f : ℕ} {x y : ℚ}

theorem Div.zero : Div p e 0 := by
  simp [Div]

theorem Div.one : Div p 0 1 := by
  simp [Div]

theorem Div.neg (hx : Div p e x) : Div p e (-x) := by
  simpa only [Div, padicNorm.neg] using hx

variable [Fact p.Prime]

private theorem primePos : 0 < (p : ℚ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

theorem Div.add (hx : Div p e x) (hy : Div p e y) : Div p e (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

theorem Div.mul (hx : Div p e x) (hy : Div p f y) : Div p (e + f) (x * y) := by
  simp only [Div, padicNorm.mul, pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (pow_nonneg (inv_nonneg.mpr primePos.le) _)

theorem Div.mono (hef : e ≤ f) (hx : Div p f x) : Div p e x :=
  hx.trans (pow_le_pow_of_le_one (inv_nonneg.mpr primePos.le)
    (le_of_lt (padicNorm.padicNorm_p_of_prime (p := p) ▸ padicNorm.padicNorm_p_lt_one_of_prime (p := p))) hef)

theorem Div.sum {ι : Type*} {s : Finset ι} {F : ι → ℚ}
    (h : ∀ i ∈ s, Div p e (F i)) : Div p e (∑ i ∈ s, F i) :=
  padicNorm.sum_le' h (pow_nonneg (inv_nonneg.mpr primePos.le) _)

private theorem normPrimePow (t : ℕ) :
    padicNorm p ((p : ℚ) ^ t) = (p : ℚ)⁻¹ ^ t := by
  induction t with
  | zero => simp
  | succ t ih => simp only [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime]

theorem Div.mul_prime_pow_iff (t : ℕ) :
    Div p (e + t) ((p : ℚ) ^ t * x) ↔ Div p e x := by
  simp only [Div, padicNorm.mul, normPrimePow, pow_add]
  rw [mul_comm _ (padicNorm p x)]
  exact mul_le_mul_iff_left₀ (pow_pos (inv_pos.mpr primePos) _)

theorem Div.div_int_iff (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    Div p e (x / (b : ℚ)) ↔ Div p e x := by
  simp only [Div, padicNorm.div, (padicNorm.int_eq_one_iff b).2 hb, div_one]

theorem Div.int_iff (z : ℤ) : Div p e (z : ℚ) ↔ (p : ℤ) ^ e ∣ z := by
  simpa only [Div, zpow_neg, zpow_natCast, inv_pow, Nat.cast_pow] using
    (padicNorm.dvd_iff_norm_le (p := p) (n := e) (z := z)).symm

theorem Div.int_witness (z : ℤ) (h : Div p e (z : ℚ)) :
    ∃ a : ℤ, (z : ℚ) = (p : ℚ) ^ e * (a : ℚ) := by
  obtain ⟨a, ha⟩ := (Div.int_iff z).1 h
  exact ⟨a, by exact_mod_cast ha⟩

private theorem den_not_dvd (hx : Div p 0 x) : ¬ p ∣ x.den := by
  intro hd
  have hn : padicNorm p x ≤ 1 := by simpa [Div] using hx
  have hden : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hd
  have heq : x * (x.den : ℚ) = (x.num : ℚ) := by
    exact (eq_div_iff (by exact_mod_cast x.den_nz)).mp x.num_div_den.symm
  have hnum : (p : ℤ) ∣ x.num := by
    apply (padicNorm.int_lt_one_iff _).1
    rw [← heq, padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right hn (padicNorm.nonneg _)).trans_lt (by simpa using hden)
  have hgcd := Nat.dvd_gcd (Int.natCast_dvd.mp hnum) hd
  rw [x.reduced.gcd_eq_one] at hgcd
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hgcd)

theorem Div.witness_iff :
    Div p e x ↔ ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = (p : ℚ) ^ e * (a : ℚ) / (b : ℚ) := by
  constructor
  · intro hx
    have hd := den_not_dvd (hx.mono (Nat.zero_le e))
    have hb : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hd
    have hfrac : Div p e ((x.num : ℚ) / ((x.den : ℤ) : ℚ)) := by
      simpa only [Int.cast_natCast, Rat.num_div_den] using hx
    obtain ⟨a, ha⟩ := Div.int_witness x.num ((Div.div_int_iff _ hb).1 hfrac)
    exact ⟨a, x.den, hb, by rw [Int.cast_natCast, ← ha, Rat.num_div_den]⟩
  · rintro ⟨a, b, hb, rfl⟩
    apply (Div.div_int_iff b hb).2
    have ha : Div p 0 (a : ℚ) := by simpa [Div] using (padicNorm.of_int (p := p) a)
    simpa only [zero_add] using (Div.mul_prime_pow_iff e).2 ha

theorem Div.of_int (z : ℤ) : Div p 0 (z : ℚ) :=
  (Div.int_iff z).2 (by simp)

theorem Div.of_nat (n : ℕ) : Div p 0 (n : ℚ) := by
  simpa only [Int.cast_natCast] using (Div.of_int (p := p) (n : ℤ))

theorem Div.inv_int (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) : Div p 0 (b : ℚ)⁻¹ := by
  rw [← one_div]
  exact (Div.div_int_iff b hb).2 Div.one

theorem Div.sub (hx : Div p e x) (hy : Div p e y) : Div p e (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Div.pow (hx : Div p e x) (k : ℕ) : Div p (e * k) (x ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using (Div.one (p := p))
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact ih.mul hx

theorem Div.prime_pow (e : ℕ) : Div p e ((p : ℚ) ^ e) := by
  simpa only [zero_add, mul_one] using (Div.mul_prime_pow_iff e).2 (Div.one (p := p))

/-- Split a positive natural into a power of the prime and a positive unit factor. -/
theorem prime_pow_factorisation {k : ℕ} (hk : 0 < k) :
    ∃ e m : ℕ, k = p ^ e * m ∧ 0 < m ∧ ¬ p ∣ m ∧ (p ∣ k → 1 ≤ e) := by
  have hd : p ^ padicValNat p k ∣ k := (padicValNat_dvd_iff_le hk.ne').2 le_rfl
  obtain ⟨m, hm⟩ := hd
  refine ⟨padicValNat p k, m, hm, ?_, ?_, one_le_padicValNat_of_dvd hk.ne'⟩
  · by_contra! h
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h
    simp [hm0, hk.ne'] at hm
  · rintro ⟨a, ha⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hk.ne'
    exact ⟨a, by rw [pow_succ, mul_assoc, ← ha, ← hm]⟩

theorem Div.prime_pow_div_nat {r k : ℕ} (hk : 0 < k) (hkr : k < p ^ r) :
    Div p 1 ((p : ℚ) ^ r / (k : ℚ)) := by
  obtain ⟨d, m, hkm, _, hm, _⟩ := prime_pow_factorisation (p := p) hk
  have hdr : d < r := by
    by_contra! h
    exact (not_le_of_gt hkr) (Nat.le_of_dvd hk ((pow_dvd_pow p h).trans ⟨m, hkm⟩))
  have hcast : (k : ℚ) = (p : ℚ) ^ d * (m : ℚ) := by exact_mod_cast hkm
  have hsplit : (p : ℚ) ^ r = (p : ℚ) ^ d * (p : ℚ) ^ (r - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdr.le]
  have hmInt : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [hcast, hsplit, mul_div_mul_left _ _ (pow_ne_zero d primePos.ne')]
  simpa only [Int.cast_natCast] using
    (Div.div_int_iff (m : ℤ) hmInt).2 ((Div.prime_pow (p := p) (r - d)).mono (by omega))

end Divisibility

/-! ### Power series -/

section Series

open PowerSeries Finset

theorem coeff_shifted_inverse (n s : ℕ) :
    coeff n (X ^ s * ((1 - X : PowerSeries ℚ) ^ (s + 1))⁻¹) =
      (n.choose s : ℚ) := by
  have hInv : ((1 - X : PowerSeries ℚ) ^ (s + 1))⁻¹ =
      (invOneSubPow ℚ (s + 1)).val := by
    apply (inv_eq_iff_mul_eq_one (by simp)).2
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℚ (s + 1)).val_inv
  rw [hInv, invOneSubPow_val_succ_eq_mk_add_choose, coeff_X_pow_mul']
  by_cases h : s ≤ n
  · rw [if_pos h, coeff_mk, Nat.add_sub_of_le h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

def positiveGeometric : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else 1

theorem coeff_geometric_mul (F : PowerSeries ℚ) (hF : coeff 0 F = 0) (s : ℕ) :
    coeff s (positiveGeometric * F) = ∑ k ∈ Ico 1 s, coeff k F := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc
    (∑ k ∈ Ico 1 s, coeff k F) =
        ∑ k ∈ Ico 1 s, coeff k F * (if s - k = 0 then 0 else 1) := by
      apply sum_congr rfl
      intro k hk
      simp [Nat.sub_ne_zero_of_lt (mem_Ico.mp hk).2]
    _ = ∑ k ∈ range (s + 1), coeff k F * (if s - k = 0 then 0 else 1) := by
      apply sum_subset
      · intro k hk
        simp only [mem_Ico, mem_range] at *
        omega
      · intro k hk hout
        simp only [mem_Ico, mem_range] at *
        have h : k = 0 ∨ k = s := by omega
        rcases h with rfl | rfl
        · simp [hF]
        · simp
    _ = _ := by simp only [positiveGeometric, coeff_mk]

def pinWeight (n k : ℕ) : ℚ := (n : ℚ) / (k : ℚ)

noncomputable def pin (n : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => pinWeight n k * coeff k F

theorem pin_mul (n : ℕ) (F K : PowerSeries ℚ)
    (hF : coeff 0 F = 0) (hK : coeff 0 K = 0) :
    pin n F * pin n K = pin n (pin n F * K + F * pin n K) := by
  apply PowerSeries.ext
  intro s
  simp only [pin, coeff_mk, map_add, coeff_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  subst s
  by_cases hi : i = 0
  · simp [hi, hF]
  by_cases hj : j = 0
  · simp [hj, hK]
  have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast hi
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hijq : (i : ℚ) + (j : ℚ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact_mod_cast (show i + j ≠ 0 by omega)
  have hw : pinWeight n i * pinWeight n j =
      pinWeight n (i + j) * (pinWeight n i + pinWeight n j) := by
    unfold pinWeight
    rw [Nat.cast_add]
    field_simp [hiq, hjq, hijq]; ring
  linear_combination (coeff i F * coeff j K) * hw

end Series

/-! ### Ordered sums and word matrices -/

def Z : List ℚ → List ℕ+ → ℚ
  | _, [] => 1
  | [], _ :: _ => 0
  | x :: l, a :: w => Z l (a :: w) + x ^ (a : ℕ) * Z l w

def segment (s : List ℕ+) (i j : ℕ) : List ℕ+ :=
  (s.drop i).take (j - i)

theorem segment_self (s : List ℕ+) (i : ℕ) : segment s i i = [] := by
  simp [segment]

theorem segment_full (s : List ℕ+) : segment s 0 s.length = s := by
  simp [segment]

theorem segment_append (s : List ℕ+) {i t j : ℕ} (hit : i ≤ t) (htj : t ≤ j) :
    segment s i t ++ segment s t j = segment s i j := by
  have he : i + (t - i) = t := by omega
  have hd : j - i - (t - i) = j - t := by omega
  have hm : min (t - i) (j - i) = t - i := min_eq_left (by omega)
  simpa only [segment, List.take_take, List.drop_take, List.drop_drop, he, hm, hd] using
    (List.take_append_drop (t - i) ((s.drop i).take (j - i)))

theorem segment_cons (s : List ℕ+) {i j : ℕ} (hij : i < j) (hi : i < s.length) :
    segment s i j = s[i] :: segment s (i + 1) j := by
  unfold segment
  rw [show j - i = (j - (i + 1)) + 1 by omega, List.drop_eq_getElem_cons hi]
  rfl

theorem segment_snoc (s : List ℕ+) {i j : ℕ} (hij : i ≤ j) (hj : j < s.length) :
    segment s i (j + 1) = segment s i j ++ [s[j]] := by
  rw [← segment_append s hij (Nat.le_succ j), segment_cons s (Nat.lt_succ_self j) hj,
    segment_self]

def weight (w : List ℕ+) : ℕ := (List.map (fun a : ℕ+ => a.val) w).sum

theorem weight_segment_append (s : List ℕ+) {i t j : ℕ} (hit : i ≤ t) (htj : t ≤ j) :
    weight (segment s i j) = weight (segment s i t) + weight (segment s t j) := by
  rw [← segment_append s hit htj]
  simp only [weight, List.map_append, List.sum_append]

theorem weight_pos {w : List ℕ+} (hw : w ≠ []) : 0 < weight w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    have ha := a.pos
    simp only [weight, List.map_cons, List.sum_cons]
    omega

theorem Z_eq_zero_of_length_lt (l : List ℚ) (w : List ℕ+)
    (hlen : l.length < w.length) : Z l w = 0 := by
  induction l generalizing w with
  | nil => cases w <;> simp_all [Z]
  | cons x l ih =>
    cases w with
    | nil => simp at hlen
    | cons a w =>
      simp only [List.length_cons] at hlen
      rw [Z, ih (a :: w) (by simp only [List.length_cons]; omega), ih w (by omega)]
      simp

theorem Z_scale (c : ℚ) (l : List ℚ) (w : List ℕ+) :
    Z (l.map (fun x => c * x)) w = c ^ weight w * Z l w := by
  induction l generalizing w with
  | nil => cases w <;> simp [Z, weight]
  | cons x l ih =>
    cases w with
    | nil => simp [Z, weight]
    | cons a w =>
      simp only [List.map_cons, Z, ih, weight, List.sum_cons, mul_pow, pow_add]
      ring

theorem Z_div {p e : ℕ} [Fact p.Prime] (l : List ℚ) (w : List ℕ+)
    (hl : ∀ x ∈ l, Div p e x) : Div p (e * weight w) (Z l w) := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => simpa [Z, weight] using (Div.one (p := p))
    | cons a w => exact Div.zero
  | cons x l ih =>
    cases w with
    | nil => simpa [Z, weight] using (Div.one (p := p))
    | cons a w =>
      have hl' : ∀ y ∈ l, Div p e y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have hx := (hl x (by simp)).pow (a : ℕ)
      rw [Z]
      apply (ih (a :: w) hl').add
      simpa only [weight, List.map_cons, List.sum_cons, Nat.mul_add] using
        hx.mul (ih w hl')

private theorem div_mul_difference {p e : ℕ} [Fact p.Prime] {a b c d : ℚ}
    (hb : Div p 0 b) (hc : Div p 0 c) (hab : Div p e (a - b))
    (hcd : Div p e (c - d)) : Div p e (a * c - b * d) := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  have h₁ : Div p e ((a - b) * c) := by simpa only [add_zero] using hab.mul hc
  have h₂ : Div p e (b * (c - d)) := by simpa only [zero_add] using hb.mul hcd
  exact h₁.add h₂

theorem Div.pow_sub_pow {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Div p 0 x) (hy : Div p 0 y) (hxy : Div p e (x - y)) (k : ℕ) :
    Div p e (x ^ k - y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, sub_self] using (Div.zero (p := p) (e := e))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact div_mul_difference (by simpa only [zero_mul] using hy.pow k) hx ih hxy

theorem Z_congr {p e : ℕ} [Fact p.Prime] {l l' : List ℚ} (w : List ℕ+)
    (hl : List.Forall₂ (fun x y => Div p 0 x ∧ Div p 0 y ∧ Div p e (x - y)) l l') :
    Div p e (Z l w - Z l' w) := by
  induction hl generalizing w with
  | nil => simpa only [sub_self] using (Div.zero (p := p) (e := e))
  | @cons x y l l' hxy hl ih =>
    cases w with
    | nil => simpa only [Z, sub_self] using (Div.zero (p := p) (e := e))
    | cons a w =>
      obtain ⟨hx, hy, hxy⟩ := hxy
      have hleft : ∀ z ∈ l, Div p 0 z :=
        ((List.forall₂_and_left l l').1 (hl.imp (fun _ _ h => ⟨h.1, trivial⟩) :
          List.Forall₂ (fun z _ => Div p 0 z ∧ True) l l')).1
      have hc : Div p 0 (Z l w) := by simpa only [zero_mul] using Z_div l w hleft
      have hb : Div p 0 (y ^ (a : ℕ)) := by simpa only [zero_mul] using hy.pow (a : ℕ)
      have hprod := div_mul_difference hb hc (hx.pow_sub_pow hy hxy (a : ℕ)) (ih w)
      rw [Z, Z, show Z l (a :: w) + x ^ (a : ℕ) * Z l w -
        (Z l' (a :: w) + y ^ (a : ℕ) * Z l' w) =
        (Z l (a :: w) - Z l' (a :: w)) +
          (x ^ (a : ℕ) * Z l w - y ^ (a : ℕ) * Z l' w) by ring]
      exact (ih (a :: w)).add hprod

/-- The first `k - 1` ratios with numerator `n`, in increasing denominator order. -/
def harmonicList (n k : ℕ) : List ℚ :=
  (List.range (k - 1)).map fun j => (n : ℚ) / ((j + 1 : ℕ) : ℚ)

def H (n k : ℕ) (w : List ℕ+) : ℚ := Z (harmonicList n k) w

def h (n : ℕ) (w : List ℕ+) : ℚ := H n n w

theorem harmonicList_length (n k : ℕ) : (harmonicList n k).length = k - 1 := by
  simp [harmonicList]

theorem H_nil (n k : ℕ) : H n k [] = 1 := by simp [H, Z]

theorem h_nil (n : ℕ) : h n [] = 1 := H_nil n n

theorem H_eq_zero_of_length_lt (n k : ℕ) (w : List ℕ+)
    (hw : k - 1 < w.length) : H n k w = 0 :=
  Z_eq_zero_of_length_lt _ _ (by rwa [harmonicList_length])

theorem h_eq_zero_of_length_lt (n : ℕ) (w : List ℕ+)
    (hw : n - 1 < w.length) : h n w = 0 :=
  H_eq_zero_of_length_lt n n w hw

theorem h_one (w : List ℕ+) (hw : w ≠ []) : h 1 w = 0 :=
  h_eq_zero_of_length_lt 1 w (List.length_pos_iff.mpr hw)

theorem H_prime_pow_div {p : ℕ} [Fact p.Prime] (r k : ℕ) (hk : k ≤ p ^ r)
    (w : List ℕ+) : Div p (weight w) (H (p ^ r) k w) := by
  have hentries : ∀ x ∈ harmonicList (p ^ r) k, Div p 1 x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    simpa only [Nat.cast_pow] using
      (Div.prime_pow_div_nat (p := p) (r := r) (k := j + 1) (by omega) (by omega))
  simpa only [H, one_mul] using Z_div (harmonicList (p ^ r) k) w hentries

theorem h_prime_pow_div {p : ℕ} [Fact p.Prime] (r : ℕ) (w : List ℕ+) :
    Div p (weight w) (h (p ^ r) w) :=
  H_prime_pow_div r (p ^ r) le_rfl w

section OrderedDecomposition

open Finset

theorem Z_snoc (l : List ℚ) (x : ℚ) (w : List ℕ+) (a : ℕ+) :
    Z (l ++ [x]) (w ++ [a]) = Z l (w ++ [a]) + x ^ (a : ℕ) * Z l w := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => simp [Z]
    | cons b w =>
      have hzero : Z [] (w ++ [a]) = 0 :=
        Z_eq_zero_of_length_lt _ _ (by simp)
      simp [Z, hzero]
  | cons y l ih =>
    cases w with
    | nil =>
      have h0 := ih []
      simp only [List.nil_append, Z, mul_one] at h0
      simp only [List.nil_append, List.cons_append, Z, mul_one, h0]
      ring
    | cons b w =>
      have hw := ih (b :: w)
      simp only [List.cons_append] at hw
      simp only [List.cons_append, Z, hw, ih w]
      ring

theorem harmonicList_succ (n k : ℕ) (hk : 1 ≤ k) :
    harmonicList n (k + 1) = harmonicList n k ++ [(n : ℚ) / (k : ℚ)] := by
  unfold harmonicList
  rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, Nat.add_sub_cancel]

theorem H_succ_snoc (n k : ℕ) (hk : 1 ≤ k) (w : List ℕ+) (a : ℕ+) :
    H n (k + 1) (w ++ [a]) =
      H n k (w ++ [a]) + ((n : ℚ) / (k : ℚ)) ^ (a : ℕ) * H n k w := by
  simp only [H, harmonicList_succ n k hk, Z_snoc]

theorem H_snoc_sum (n k : ℕ) (w : List ℕ+) (a : ℕ+) :
    H n k (w ++ [a]) = ∑ t ∈ Ico 1 k, ((n : ℚ) / (t : ℚ)) ^ (a : ℕ) * H n t w := by
  induction k with
  | zero =>
    apply (H_eq_zero_of_length_lt n 0 (w ++ [a]) (by simp)).trans
    simp
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [H_succ_snoc n k hk, ih, sum_Ico_succ_top hk]
    · have h0 : k = 0 := by omega
      subst k
      cases w <;> simp [H, harmonicList, Z]

theorem Z_distinguished (l : List ℚ) (u v : List ℕ+) (a : ℕ+) :
    Z l (u ++ [a] ++ v) =
      ∑ i : Fin l.length, Z (l.take i.val) u * l[i.val] ^ (a : ℕ) *
        Z (l.drop (i.val + 1)) v := by
  induction l generalizing u with
  | nil => cases u <;> simp [Z]
  | cons x l ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ (fun i : Fin (l.length + 1) =>
      Z ((x :: l).take i.val) u * (x :: l)[i.val] ^ (a : ℕ) *
        Z ((x :: l).drop (i.val + 1)) v)).symm
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons_append, Z, Fin.val_zero, List.getElem_cons_zero,
        List.drop_succ_cons, Fin.val_succ, List.getElem_cons_succ, one_mul]
      have hnil := ih []
      simp only [List.nil_append, List.cons_append, Z, one_mul] at hnil
      rw [hnil, List.drop_zero, add_comm]
    | cons b u =>
      simp only [List.cons_append, Z, Fin.val_zero, List.take_zero, List.getElem_cons_zero,
        List.drop_succ_cons, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        zero_mul, zero_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      have hcons := ih (b :: u)
      have htail := ih u
      simp only [List.cons_append, mul_assoc] at hcons
      simp only [mul_assoc] at htail
      rw [hcons, htail]

theorem H_distinguished (n k : ℕ) (u v : List ℕ+) (a : ℕ+) :
    H n k (u ++ [a] ++ v) =
      ∑ m ∈ Ico 1 k, H n m u * ((n : ℚ) / (m : ℚ)) ^ (a : ℕ) *
        Z ((harmonicList n k).drop m) v := by
  calc
    _ = ∑ i : Fin (harmonicList n k).length,
          H n (i.val + 1) u * ((n : ℚ) / ((i.val + 1 : ℕ) : ℚ)) ^ (a : ℕ) *
            Z ((harmonicList n k).drop (i.val + 1)) v := by
      unfold H
      rw [Z_distinguished]
      apply sum_congr rfl
      intro i _
      have hi : i.val ≤ k - 1 := i.isLt.le.trans_eq (harmonicList_length n k)
      simp only [harmonicList, ← List.map_take, List.take_range, min_eq_left hi,
        Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        H n (i + 1) u * ((n : ℚ) / ((i + 1 : ℕ) : ℚ)) ^ (a : ℕ) *
          Z ((harmonicList n k).drop (i + 1)) v),
        harmonicList_length, sum_Ico_eq_sum_range]
      simp only [Nat.add_comm 1]

end OrderedDecomposition

/-! ### Existential stuffle multiplication -/

/-- Evaluate a list of words with multiplicity on one rational input list. -/
def evalWords (l : List ℚ) (T : List (List ℕ+)) : ℚ :=
  (T.map (Z l)).sum

theorem evalWords_singleton (l : List ℚ) (w : List ℕ+) : evalWords l [w] = Z l w := by
  simp [evalWords]

theorem evalWords_append (l : List ℚ) (T₁ T₂ : List (List ℕ+)) :
    evalWords l (T₁ ++ T₂) = evalWords l T₁ + evalWords l T₂ := by
  simp only [evalWords, List.map_append, List.sum_append]

theorem evalWords_prepend_cons (x : ℚ) (l : List ℚ) (a : ℕ+) (T : List (List ℕ+)) :
    evalWords (x :: l) (T.map (List.cons a)) =
      evalWords l (T.map (List.cons a)) + x ^ (a : ℕ) * evalWords l T := by
  induction T with
  | nil => simp [evalWords]
  | cons w T ih =>
    simp only [evalWords, List.map_cons, List.sum_cons] at ih ⊢
    rw [Z, ih]
    ring

private theorem evalWords_prepend_empty_input (a : ℕ+) (T : List (List ℕ+)) :
    evalWords [] (T.map (List.cons a)) = 0 := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    simp only [evalWords, List.map_cons, List.sum_cons, Z, zero_add] at ih ⊢
    exact ih

theorem Z_stuffle (u v : List ℕ+) :
    ∃ T : List (List ℕ+),
      (∀ l : List ℚ, Z l u * Z l v = evalWords l T) ∧
      (∀ w ∈ T, weight w = weight u + weight v) ∧
      (u ≠ [] ∨ v ≠ [] → ∀ w ∈ T, w ≠ []) := by
  induction hlen : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases u with
    | nil => exact ⟨[v], by simp [evalWords_singleton, Z], by simp [weight], by simp⟩
    | cons a u =>
      cases v with
      | nil => exact ⟨[a :: u], by simp [evalWords_singleton, Z], by simp [weight], by simp⟩
      | cons b v =>
        simp only [List.length_cons] at hlen
        obtain ⟨T₁, h₁, hw₁, _⟩ := ih (u.length + (b :: v).length)
          (by simp only [List.length_cons]; omega) u (b :: v) rfl
        obtain ⟨T₂, h₂, hw₂, _⟩ := ih ((a :: u).length + v.length)
          (by simp only [List.length_cons]; omega) (a :: u) v rfl
        obtain ⟨T₃, h₃, hw₃, _⟩ := ih (u.length + v.length) (by omega) u v rfl
        let T := T₁.map (List.cons a) ++ T₂.map (List.cons b) ++ T₃.map (List.cons (a + b))
        refine ⟨T, ?_, ?_, ?_⟩
        · intro l
          induction l with
          | nil => simp only [T, Z, zero_mul, evalWords_append,
              evalWords_prepend_empty_input, add_zero]
          | cons x l ihl =>
            simp only [T, evalWords_append] at ihl
            simp only [T, evalWords_append, evalWords_prepend_cons]
            rw [← h₁ l, ← h₂ l, ← h₃ l, Z, Z]
            simp only [mul_add, add_mul, ihl, PNat.add_coe, pow_add]
            ring
        · intro w hw
          simp only [T, List.mem_append, List.mem_map] at hw
          rcases hw with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
          · have hw := hw₁ z hz
            simp only [weight, List.map_cons, List.sum_cons] at hw ⊢
            omega
          · have hw := hw₂ z hz
            simp only [weight, List.map_cons, List.sum_cons] at hw ⊢
            omega
          · have hw := hw₃ z hz
            simp only [weight, List.map_cons, List.sum_cons, PNat.add_coe] at hw ⊢
            omega
        · intro _ w hw he
          subst w
          simp [T] at hw

theorem H_stuffle (u v : List ℕ+) :
    ∃ T : List (List ℕ+),
      (∀ n k : ℕ, H n k u * H n k v = (T.map (H n k)).sum) ∧
      (∀ w ∈ T, weight w = weight u + weight v) ∧
      (u ≠ [] ∨ v ≠ [] → ∀ w ∈ T, w ≠ []) := by
  obtain ⟨T, hT, hw, hne⟩ := Z_stuffle u v
  exact ⟨T, fun n k => hT (harmonicList n k), hw, hne⟩

theorem Z_singleton_mul_singleton (l : List ℚ) (a b : ℕ+) :
    Z l [a] * Z l [b] = Z l [a, b] + Z l [b, a] + Z l [a + b] := by
  induction l with
  | nil => simp [Z]
  | cons x l ih =>
    simp only [Z, mul_one, PNat.add_coe, pow_add]
    linear_combination ih

theorem Z_one_sq (l : List ℚ) : Z l [1] ^ 2 = 2 * Z l [1, 1] + Z l [2] := by
  have h := Z_singleton_mul_singleton l 1 1
  rw [show (1 : ℕ+) + 1 = 2 by decide] at h
  linear_combination h

theorem Z_one_mul_two (l : List ℚ) :
    Z l [1] * Z l [2] = Z l [1, 2] + Z l [2, 1] + Z l [3] := by
  simpa only [show (1 : ℕ+) + 2 = 3 by decide] using Z_singleton_mul_singleton l 1 2

theorem Z_two_sq (l : List ℚ) : Z l [2] ^ 2 = 2 * Z l [2, 2] + Z l [4] := by
  have h := Z_singleton_mul_singleton l 2 2
  rw [show (2 : ℕ+) + 2 = 4 by decide] at h
  linear_combination h

theorem Z_one_mul_three (l : List ℚ) :
    Z l [1] * Z l [3] = Z l [1, 3] + Z l [3, 1] + Z l [4] := by
  simpa only [show (1 : ℕ+) + 3 = 4 by decide] using Z_singleton_mul_singleton l 1 3

theorem Z_one_mul_one_one (l : List ℚ) :
    Z l [1] * Z l [1, 1] = 3 * Z l [1, 1, 1] + Z l [1, 2] + Z l [2, 1] := by
  induction l with
  | nil => simp [Z]
  | cons x l ih =>
    simp only [Z, mul_one, PNat.one_coe, pow_one, show ((2 : ℕ+) : ℕ) = 2 by decide]
    linear_combination ih + x * Z_one_sq l

theorem Z_one_one_quadratic (l : List ℚ) :
    2 * Z l [1, 1] = Z l [1] ^ 2 - Z l [2] := by
  linear_combination -Z_one_sq l

theorem Z_one_one_one_cubic (l : List ℚ) :
    6 * Z l [1, 1, 1] = Z l [1] ^ 3 - 3 * Z l [1] * Z l [2] + 2 * Z l [3] := by
  linear_combination -Z l [1] * Z_one_sq l - 2 * Z_one_mul_one_one l + 2 * Z_one_mul_two l

theorem Z_one_mul_one_two (l : List ℚ) :
    Z l [1] * Z l [1, 2] =
      2 * Z l [1, 1, 2] + Z l [1, 2, 1] + Z l [2, 2] + Z l [1, 3] := by
  induction l with
  | nil => simp [Z]
  | cons x l ih =>
    simp only [Z, mul_one, PNat.one_coe, pow_one, show ((2 : ℕ+) : ℕ) = 2 by decide]
    linear_combination ih + x * Z_one_mul_two l

theorem Z_one_mul_one_one_one (l : List ℚ) :
    Z l [1] * Z l [1, 1, 1] =
      4 * Z l [1, 1, 1, 1] + Z l [2, 1, 1] + Z l [1, 2, 1] + Z l [1, 1, 2] := by
  induction l with
  | nil => simp [Z]
  | cons x l ih =>
    simp only [Z, mul_one, PNat.one_coe, pow_one, show ((2 : ℕ+) : ℕ) = 2 by decide]
    linear_combination ih + x * Z_one_mul_one_one l

/-! ### Pinned harmonic power series -/

section PinnedHarmonicSeries

open PowerSeries

/-- At each positive index, multiply the harmonic prefix sum by a power of its ratio. -/
def pinnedHarmonic (n : ℕ) (w : List ℕ+) (e : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else pinWeight n k ^ e * H n k w

theorem coeff_pinnedHarmonic (n : ℕ) (w : List ℕ+) (e k : ℕ) :
    coeff k (pinnedHarmonic n w e) =
      if k = 0 then 0 else pinWeight n k ^ e * H n k w :=
  coeff_mk _ _

theorem coeff_zero_pinnedHarmonic (n : ℕ) (w : List ℕ+) (e : ℕ) :
    coeff 0 (pinnedHarmonic n w e) = 0 := by
  rw [coeff_pinnedHarmonic, if_pos rfl]

theorem zz00 (n : ℕ) (w : List ℕ+) (e : ℕ) {k : ℕ}
    (hk : 0 < k) : coeff k (pinnedHarmonic n w e) = pinWeight n k ^ e * H n k w := by
  rw [coeff_pinnedHarmonic, if_neg hk.ne']

theorem coeff_pin (n k : ℕ) (F : PowerSeries ℚ) :
    coeff k (pin n F) = pinWeight n k * coeff k F :=
  coeff_mk _ _

theorem pin_add (n : ℕ) (F K : PowerSeries ℚ) :
    pin n (F + K) = pin n F + pin n K := by
  apply PowerSeries.ext
  intro k
  simp only [map_add, coeff_pin, mul_add]

theorem pin_zero (n : ℕ) : pin n 0 = 0 := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_pin, map_zero, mul_zero]

theorem pin_smul (n : ℕ) (q : ℚ) (F : PowerSeries ℚ) :
    pin n (q • F) = q • pin n F := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_pin, coeff_smul, smul_eq_mul, mul_left_comm]

theorem pin_pinnedHarmonic (n : ℕ) (w : List ℕ+) (e : ℕ) :
    pin n (pinnedHarmonic n w e) = pinnedHarmonic n w (e + 1) := by
  apply PowerSeries.ext
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [coeff_pin, coeff_zero_pinnedHarmonic, mul_zero]
  · simp only [coeff_pin, zz00 _ _ _ hk, pow_succ', mul_assoc]

theorem pinnedHarmonic_nil_zero (n : ℕ) :
    pinnedHarmonic n [] 0 = positiveGeometric := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_pinnedHarmonic, positiveGeometric, coeff_mk, H_nil, pow_zero, mul_one]

theorem zz04 (n : ℕ) (w : List ℕ+) (a : ℕ+) :
    pinnedHarmonic n (w ++ [a]) 0 = positiveGeometric * pinnedHarmonic n w (a : ℕ) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_geometric_mul _ (coeff_zero_pinnedHarmonic n w (a : ℕ))]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_pinnedHarmonic]
  · rw [zz00 _ _ _ hk, pow_zero, one_mul, H_snoc_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have htpos : 0 < t := (Finset.mem_Ico.mp ht).1
    rw [zz00 _ _ _ htpos, pinWeight]

theorem zz06 (n : ℕ) (u v : List ℕ+) (c d : ℕ) :
    pinnedHarmonic n u (c + 1) * pinnedHarmonic n v (d + 1) =
      pin n (pinnedHarmonic n u c * pinnedHarmonic n v (d + 1) +
        pinnedHarmonic n u (c + 1) * pinnedHarmonic n v d) := by
  rw [add_comm (pinnedHarmonic n u c * pinnedHarmonic n v (d + 1))]
  simpa only [pin_pinnedHarmonic] using
    pin_mul n (pinnedHarmonic n u c) (pinnedHarmonic n v d)
      (coeff_zero_pinnedHarmonic n u c) (coeff_zero_pinnedHarmonic n v d)

private theorem pinnedHarmonic_replicate_succ_zero (n k : ℕ) :
    pinnedHarmonic n (List.replicate (k + 1) 1) 0 =
      positiveGeometric * pinnedHarmonic n (List.replicate k 1) 1 := by
  rw [List.replicate_add, List.replicate_one]
  exact zz04 n (List.replicate k 1) 1

theorem pinnedHarmonic_log_step (n k : ℕ) :
    pinnedHarmonic n [] 1 * pinnedHarmonic n (List.replicate k 1) 1 =
      ((k + 2 : ℕ) : ℚ) • pinnedHarmonic n (List.replicate (k + 1) 1) 1 := by
  induction k with
  | zero =>
    have hbranch : positiveGeometric * pinnedHarmonic n [] 1 =
        pinnedHarmonic n (List.replicate 1 1) 0 :=
      (pinnedHarmonic_replicate_succ_zero n 0).symm
    change pinnedHarmonic n [] 1 * pinnedHarmonic n [] 1 =
      (2 : ℚ) • pinnedHarmonic n (List.replicate 1 1) 1
    rw [zz06 n [] [] 0 0, pinnedHarmonic_nil_zero,
      mul_comm (pinnedHarmonic n [] 1) positiveGeometric, hbranch,
      pin_add, pin_pinnedHarmonic, two_smul]
  | succ k ih =>
    rw [zz06 n [] (List.replicate (k + 1) 1) 0 0,
      pinnedHarmonic_nil_zero, ← pinnedHarmonic_replicate_succ_zero n (k + 1),
      pinnedHarmonic_replicate_succ_zero n k]
    rw [← mul_assoc, mul_comm (pinnedHarmonic n [] 1) positiveGeometric, mul_assoc, ih,
      mul_smul_comm, ← pinnedHarmonic_replicate_succ_zero n (k + 1),
      pin_add, pin_smul, pin_pinnedHarmonic]
    rw [show ((k + 1 + 2 : ℕ) : ℚ) = 1 + ((k + 2 : ℕ) : ℚ) by push_cast; ring,
      add_smul, one_smul]

theorem pinnedHarmonic_pow_factorial (n k : ℕ) :
    pinnedHarmonic n [] 1 ^ (k + 1) =
      ((k + 1).factorial : ℚ) • pinnedHarmonic n (List.replicate k 1) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm, pinnedHarmonic_log_step, smul_smul,
      Nat.factorial_succ (k + 1), Nat.cast_mul]
    rw [mul_comm (((k + 1).factorial : ℕ) : ℚ)]

/-- The formal series with coefficient `1 / s` at every positive index `s`. -/
def reciprocalLog : PowerSeries ℚ := pinnedHarmonic 1 [] 1

theorem coeff_zero_reciprocalLog : coeff 0 reciprocalLog = 0 :=
  coeff_zero_pinnedHarmonic 1 [] 1

theorem coeff_reciprocalLog {s : ℕ} (hs : 0 < s) :
    coeff s reciprocalLog = 1 / (s : ℚ) := by
  rw [reciprocalLog, zz00 _ _ _ hs, pow_one, H_nil, mul_one, pinWeight]
  rfl

theorem coeff_reciprocalLog_cube {s : ℕ} (hs : 0 < s) :
    coeff s (reciprocalLog ^ 3) = (6 / (s : ℚ)) * H 1 s [1, 1] := by
  rw [reciprocalLog, pinnedHarmonic_pow_factorial 1 2, coeff_smul,
    zz00 _ _ _ hs]
  norm_num [pinWeight, List.replicate_succ, smul_eq_mul]
  ring

theorem coeff_reciprocalLog_fourth {s : ℕ} (hs : 0 < s) :
    coeff s (reciprocalLog ^ 4) = (24 / (s : ℚ)) * H 1 s [1, 1, 1] := by
  rw [reciprocalLog, pinnedHarmonic_pow_factorial 1 3, coeff_smul,
    zz00 _ _ _ hs]
  norm_num [pinWeight, List.replicate_succ, smul_eq_mul]
  ring

end PinnedHarmonicSeries

abbrev Vertex (s : List ℕ+) := Fin (s.length + 1)
abbrev WordMatrix (s : List ℕ+) := Matrix (Vertex s) (Vertex s) ℚ

def next {s : List ℕ+} (i : Vertex s) (hi : i.val < s.length) : Vertex s :=
  ⟨i.val + 1, by omega⟩

def step (s : List ℕ+) (x : ℚ) : WordMatrix s :=
  fun i j => if h : i.val + 1 = j.val then
    x ^ (s[i.val]'(by have := j.isLt; omega) : ℕ) else 0

theorem step_mul_apply (s : List ℕ+) (x : ℚ) (B : WordMatrix s)
    (i j : Vertex s) (hi : i.val < s.length) :
    (step s x * B) i j = x ^ (s[i.val] : ℕ) * B (next i hi) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (next i hi)]
  · simp [step, next]
  · intro k _ hk
    have h : i.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [step, h]
  · simp

theorem step_mul_last (s : List ℕ+) (x : ℚ) (B : WordMatrix s)
    (i j : Vertex s) (hi : i.val = s.length) : (step s x * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have h : i.val + 1 ≠ k.val := by have := k.isLt; omega
  simp [step, h]

def phi (s : List ℕ+) (l : List ℚ) : WordMatrix s :=
  (l.map fun x => 1 + step s x).prod

theorem phi_apply (s : List ℕ+) (l : List ℚ) (i j : Vertex s) :
    phi s l i j = if i.val ≤ j.val then Z l (segment s i.val j.val) else 0 := by
  induction l generalizing i j with
  | nil =>
    by_cases h : i = j
    · subst j
      simp [phi, segment_self, Z]
    · have hv : i.val ≠ j.val := fun h' => h (Fin.ext h')
      by_cases hij : i.val ≤ j.val
      · have hi : i.val < s.length := by have := j.isLt; omega
        rw [if_pos hij, segment_cons s (by omega) hi]
        simp [phi, Matrix.one_apply_ne h, Z]
      · simp [phi, Matrix.one_apply_ne h, hij]
  | cons x l ih =>
    simp only [phi, List.map_cons, List.prod_cons] at *
    rw [add_mul, one_mul, Matrix.add_apply]
    by_cases hij : i.val < j.val
    · have hi : i.val < s.length := by have := j.isLt; omega
      have hn : (next i hi).val ≤ j.val := by change i.val + 1 ≤ j.val; omega
      rw [step_mul_apply s x _ i j hi, ih i j, ih (next i hi) j,
        if_pos hn, segment_cons s hij hi]
      simp only [if_pos hij.le, next, Z]
    · have hz : (step s x * (l.map fun y => 1 + step s y).prod) i j = 0 := by
        by_cases hi : i.val < s.length
        · have hn : ¬ (next i hi).val ≤ j.val := by change ¬ i.val + 1 ≤ j.val; omega
          rw [step_mul_apply s x _ i j hi, ih (next i hi) j, if_neg hn, mul_zero]
        · have he : i.val = s.length := by have := i.isLt; omega
          exact step_mul_last s x _ i j he
      rw [hz, add_zero, ih i j]
      by_cases he : i.val ≤ j.val
      · have heq : i.val = j.val := by omega
        simp [heq, segment_self, Z]
      · simp [he]

def prev {s : List ℕ+} (j : Vertex s) : Vertex s :=
  ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩

theorem mul_step_apply (s : List ℕ+) (y : ℚ) (G : WordMatrix s)
    (i j : Vertex s) (hj : 0 < j.val) :
    (G * step s y) i j =
      G i (prev j) * y ^ (s[j.val - 1]'(by have := j.isLt; omega) : ℕ) := by
  have hprev : (prev j).val + 1 = j.val := by
    change j.val - 1 + 1 = j.val
    omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (prev j)]
  · simp only [step, dif_pos hprev]
    rfl
  · intro k _ hk
    have h : k.val + 1 ≠ j.val := by
      intro he
      apply hk
      apply Fin.ext
      change k.val = j.val - 1
      omega
    simp [step, h]
  · simp

theorem commutator_apply (s : List ℕ+) (y : ℚ) (G : WordMatrix s)
    (g : List ℕ+ → ℚ)
    (hG : ∀ i j : Vertex s, i.val ≤ j.val → G i j = g (segment s i.val j.val))
    (i j : Vertex s) (hij : i.val < j.val) :
    (G * step s y - step s y * G) i j =
      y ^ (s[j.val - 1]'(by have := j.isLt; omega) : ℕ) *
          g (segment s i.val (j.val - 1)) -
        y ^ (s[i.val]'(by have := j.isLt; omega) : ℕ) *
          g (segment s (i.val + 1) j.val) := by
  have hi : i.val < s.length := by have := j.isLt; omega
  have hleft : i.val ≤ (prev j).val := by change i.val ≤ j.val - 1; omega
  have hright : (next i hi).val ≤ j.val := by change i.val + 1 ≤ j.val; omega
  rw [Matrix.sub_apply, mul_step_apply s y G i j (by omega), step_mul_apply s y G i j hi,
    hG i (prev j) hleft, hG (next i hi) j hright]
  rw [mul_comm (g (segment s i.val (prev j).val))]
  rfl

/-! ### Entrywise matrix filtration -/

section Filtration

def Fil {ι : Type*} (p e : ℕ) (A : Matrix ι ι ℚ) : Prop :=
  ∀ i j, Div p e (A i j)

variable {ι : Type*} {p e f : ℕ} [Fact p.Prime] {A B : Matrix ι ι ℚ}

theorem Fil.add (hA : Fil p e A) (hB : Fil p e B) : Fil p e (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (hA i j).add (hB i j)

theorem Fil.mul [Fintype ι] (hA : Fil p e A) (hB : Fil p f B) : Fil p (e + f) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Div.sum (fun k _ => (hA i k).mul (hB k j))

theorem Fil.mono (hef : e ≤ f) (hA : Fil p f A) : Fil p e A :=
  fun i j => (hA i j).mono hef

theorem Fil.sub (hA : Fil p e A) (hB : Fil p e B) : Fil p e (A - B) := by
  intro i j
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (hA i j).add (hB i j).neg

end Filtration

/-! ### Signed word witnesses -/

/-- The word lookup used in the harmonic transfer certificate. -/
def Gamma (w : List ℕ+) : ℤ :=
  match List.map (fun a : ℕ+ => a.val) w with
  | [1] => -1
  | [2] => 2
  | [1, 1] => -1
  | [1, 2] => 3
  | [2, 1] => -3
  | _ => 0

/-- A finite list of integer coefficients and their words. -/
abbrev SignedWitness := List (ℤ × List ℕ+)

/-! ### Bridge to the registered sequence -/

section RegisteredSequence

open PowerSeries Finset

theorem coeff_legendre_monomial (n s : ℕ) :
    coeff n ((1 - X : PowerSeries ℚ)⁻¹ * (X * (1 - X)⁻¹) ^ s) =
      (n.choose s : ℚ) := by
  have hinv : (1 - X : PowerSeries ℚ)⁻¹ ^ (s + 1) = ((1 - X : PowerSeries ℚ) ^ (s + 1))⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp)).2
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by simp), one_pow]
  rw [mul_pow, mul_left_comm, ← pow_succ', hinv]
  exact coeff_shifted_inverse n s

/-- The natural coefficient of degree `k` in the finite Apéry polynomial. -/
def aperyCoeff (n k : ℕ) : ℕ := n.choose k * (n + k).choose k

theorem registered_u_eq_triple_sum (n : ℕ) :
    OMA.S_oeis_a364118.u n =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        ((aperyCoeff n i * aperyCoeff n j * aperyCoeff n k * n.choose (i + j + k) : ℕ) : ℚ) := by
  let Y : PowerSeries ℚ := X * (1 - X)⁻¹
  let term (i : ℕ) : PowerSeries ℚ := (aperyCoeff n i : PowerSeries ℚ) * Y ^ i
  change coeff n ((1 - X : PowerSeries ℚ)⁻¹ * (∑ i ∈ range (n + 1), term i) ^ 3) = _
  simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  calc
    _ = coeff n ((↑(aperyCoeff n i * aperyCoeff n j * aperyCoeff n k) : PowerSeries ℚ) *
        ((1 - X : PowerSeries ℚ)⁻¹ * Y ^ (i + j + k))) := by
      congr 1
      simp only [term, Nat.cast_mul, pow_add]
      ac_rfl
    _ = _ := by
      rw [← map_natCast (PowerSeries.C (R := ℚ)), coeff_C_mul, coeff_legendre_monomial]
      simp only [Nat.cast_mul]

/-- The finite binomial sum for the registered sequence, computed in natural numbers. -/
def uNat (n : ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
    aperyCoeff n i * aperyCoeff n j * aperyCoeff n k * n.choose (i + j + k)

theorem registered_u_eq_natCast (n : ℕ) :
    OMA.S_oeis_a364118.u n = (uNat n : ℚ) := by
  simpa only [uNat, Nat.cast_sum] using registered_u_eq_triple_sum n

theorem registered_a_eq_intCast (n : ℕ) :
    OMA.S_oeis_a364118.a n = ((3 * (uNat n : ℤ) - 11 * (uNat (n - 1) : ℤ) : ℤ) : ℚ) := by
  simp only [OMA.S_oeis_a364118.a, registered_u_eq_natCast, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]

theorem registered_u_div_zero {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Div p 0 (OMA.S_oeis_a364118.u n) := by
  rw [registered_u_eq_natCast]
  exact Div.of_nat (uNat n)

/-- The finite Apéry series in the original monomial variable. -/
noncomputable def aperySeries (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (n + 1), C (aperyCoeff n k : ℚ) * X ^ k

theorem coeff_aperySeries (n k : ℕ) :
    coeff k (aperySeries n) = (aperyCoeff n k : ℚ) := by
  simp only [aperySeries, map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hnk : n < k := by
      simp only [mem_range] at hk
      omega
    simp [aperyCoeff, Nat.choose_eq_zero_of_lt hnk]

theorem coeff_zero_aperySeries (n : ℕ) : coeff 0 (aperySeries n) = 1 := by
  simp [coeff_aperySeries, aperyCoeff]

private theorem choose_sum_coeff_monomial (n d : ℕ) (a : ℚ) :
    (∑ s ∈ range (n + 1), (n.choose s : ℚ) * coeff s (C a * X ^ d)) =
      a * (n.choose d : ℚ) := by
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single d]
  · simp [mul_comm]
  · intro s _ hs
    simp [hs]
  · intro hd
    have hnd : n < d := by
      simp only [mem_range] at hd
      omega
    simp [Nat.choose_eq_zero_of_lt hnd]

theorem registered_u_eq_coeff_sum (n : ℕ) :
    OMA.S_oeis_a364118.u n =
      ∑ s ∈ range (n + 1), (n.choose s : ℚ) * coeff s (aperySeries n ^ 3) := by
  rw [registered_u_eq_triple_sum]
  symm
  simp only [aperySeries, pow_succ, pow_zero, one_mul, sum_mul, mul_sum, map_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hmonomial :
      (C (aperyCoeff n k : ℚ) * X ^ k) * (C (aperyCoeff n j : ℚ) * X ^ j) *
        (C (aperyCoeff n i : ℚ) * X ^ i) =
      C ((aperyCoeff n i * aperyCoeff n j * aperyCoeff n k : ℕ) : ℚ) *
        X ^ (i + j + k) := by
    simp only [Nat.cast_mul, map_mul, pow_add]
    ac_rfl
  rw [hmonomial, choose_sum_coeff_monomial]
  simp only [Nat.cast_mul]

end RegisteredSequence

/-! ### Complete-residue reciprocal sums -/

section ReciprocalSums

open Finset

/-- Reciprocal powers over the indices below `k` prime to `p`. -/
def reciprocalSum (p j k : ℕ) : ℚ :=
  ∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), ((i : ℚ)⁻¹) ^ j

variable {p e : ℕ} [Fact p.Prime]

theorem zz08 (j : ℕ) {i : ℕ} (hi : ¬ p ∣ i) :
    Div p 0 (((i : ℚ)⁻¹) ^ j) := by
  have hi' : ¬ (p : ℤ) ∣ (i : ℤ) := by exact_mod_cast hi
  simpa only [Int.cast_natCast, zero_mul] using (Div.inv_int (i : ℤ) hi').pow j

theorem Div.inv_int_sub_inv_int {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) (h : Div p e ((a : ℚ) - (b : ℚ))) :
    Div p e ((a : ℚ)⁻¹ - (b : ℚ)⁻¹) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from fun h => ha (h ▸ dvd_zero _))
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h => hb (h ▸ dvd_zero _))
  rw [show (a : ℚ)⁻¹ - (b : ℚ)⁻¹ = (-((a : ℚ) - (b : ℚ))) / a / b by
    field_simp
    ring]
  exact (Div.div_int_iff b hb).2 ((Div.div_int_iff a ha).2 h.neg)

private theorem reciprocalSum_of_multiplier (j : ℕ) (c : ℤ) (f : ℕ → ℕ)
    (hc : ¬ (p : ℤ) ∣ c) (hcj : ¬ (p : ℤ) ∣ c ^ j - 1)
    (hf : Set.BijOn f
      (↑((range (p ^ e)).filter (fun i => ¬ p ∣ i)) : Set ℕ)
      (↑((range (p ^ e)).filter (fun i => ¬ p ∣ i)) : Set ℕ))
    (hcongr : ∀ i < p ^ e, (p : ℤ) ^ e ∣ c * (i : ℤ) - (f i : ℤ)) :
    Div p e (reciprocalSum p j (p ^ e)) := by
  let s := (range (p ^ e)).filter (fun i => ¬ p ∣ i)
  let F : ℕ → ℚ := fun i => ((i : ℚ)⁻¹) ^ j
  have hsum : ∑ i ∈ s, F (f i) = ∑ i ∈ s, F i :=
    sum_nbij f hf.mapsTo hf.injOn hf.surjOn (fun _ _ => rfl)
  have hd : Div p e (∑ i ∈ s, ((c : ℚ) ^ j * F (f i) - F i)) := by
    apply Div.sum
    intro i hi
    have hfi := mem_filter.mp (show f i ∈ s from hf.mapsTo hi)
    have hi' := mem_filter.mp hi
    have hia : ¬ (p : ℤ) ∣ (i : ℤ) := by exact_mod_cast hi'.2
    have hfa : ¬ (p : ℤ) ∣ (f i : ℤ) := by exact_mod_cast hfi.2
    have hci : ¬ (p : ℤ) ∣ c * (i : ℤ) := by
      exact fun h => (Int.Prime.dvd_mul' (Fact.out : p.Prime) h).elim hc hia
    have hdiff : Div p e (((c * (i : ℤ) : ℤ) : ℚ) - (f i : ℚ)) := by
      exact_mod_cast (Div.int_iff (p := p) (e := e) (c * (i : ℤ) - (f i : ℤ))).2
        (hcongr i (mem_range.mp hi'.1))
    have hinv := Div.inv_int_sub_inv_int hci hfa hdiff
    have hpow := Div.pow_sub_pow (Div.inv_int _ hci) (Div.inv_int _ hfa) hinv j
    have hc0 : (c : ℚ) ≠ 0 := by
      exact_mod_cast (show c ≠ 0 from fun h => hc (h ▸ dvd_zero _))
    have hscaled := hpow.neg.mul ((Div.of_int (p := p) c).pow j)
    simp only [zero_mul, add_zero, Int.cast_mul, Int.cast_natCast] at hscaled
    have hcancel : (c : ℚ)⁻¹ ^ j * (c : ℚ) ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [neg_sub, sub_mul, mul_comm _ ((c : ℚ) ^ j), mul_inv_rev, mul_pow,
      mul_assoc, hcancel, mul_one] at hscaled
    exact hscaled
  rw [sum_sub_distrib, ← mul_sum, hsum, ← sub_one_mul] at hd
  have hd' : Div p e ((∑ i ∈ s, F i) * ((c ^ j - 1 : ℤ) : ℚ)) := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one, mul_comm] using hd
  have hcj0 : ((c ^ j - 1 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show c ^ j - 1 ≠ 0 from fun h => hcj (h ▸ dvd_zero _))
  have h := (Div.div_int_iff (c ^ j - 1) hcj).2 hd'
  rwa [mul_div_cancel_right₀ _ hcj0] at h

private theorem range_units_reflection_bijOn {p k : ℕ} (hpk : p ∣ k) :
    Set.BijOn (fun i => k - i)
      (↑((range k).filter (fun i => ¬ p ∣ i)) : Set ℕ)
      (↑((range k).filter (fun i => ¬ p ∣ i)) : Set ℕ) := by
  let s := (range k).filter (fun i => ¬ p ∣ i)
  have hmaps : Set.MapsTo (fun i => k - i) (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    have ⟨hil, hiu⟩ := mem_filter.mp (show i ∈ s from hi)
    have hlt := mem_range.mp hil
    have hpos : 0 < i := Nat.pos_of_ne_zero (fun h => hiu (h ▸ dvd_zero _))
    change k - i ∈ s
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), fun h => hiu ?_⟩
    have hsum : k - i + i = k := Nat.sub_add_cancel hlt.le
    have hd : p ∣ k - i + i := by rwa [hsum]
    exact (Nat.dvd_add_iff_right h).2 hd
  have hinv : ∀ i ∈ (↑s : Set ℕ), k - (k - i) = i := by
    intro i hi
    have hlt := mem_range.mp (mem_filter.mp (show i ∈ s from hi)).1
    omega
  refine ⟨hmaps, ?_, fun i hi => ⟨k - i, hmaps hi, hinv i hi⟩⟩
  intro i hi j hj h
  change k - i = k - j at h
  rw [← hinv i hi, ← hinv j hj, h]

theorem sum_filter_range_reflection {M : Type*} [AddCommMonoid M] {p k : ℕ}
    (hpk : p ∣ k) (f : ℕ → M) :
    (∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), f (k - i)) =
      ∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), f i := by
  have h := range_units_reflection_bijOn hpk
  exact sum_nbij (fun i => k - i) h.mapsTo h.injOn h.surjOn (fun _ _ => rfl)

private theorem reciprocalSum_reflection (hp : 7 ≤ p) (he : 0 < e) (j : ℕ)
    (hj : (-1 : ℤ) ^ j = -1) : Div p e (reciprocalSum p j (p ^ e)) := by
  let q := p ^ e
  refine reciprocalSum_of_multiplier j (-1) (fun i => q - i) ?_ ?_
    (range_units_reflection_bijOn (dvd_pow_self p he.ne')) ?_
  · rw [dvd_neg]
    exact_mod_cast (show ¬ p ∣ (1 : ℕ) from fun h => (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp h))
  · rw [hj, show (-1 : ℤ) - 1 = -2 by decide, dvd_neg]
    exact_mod_cast (show ¬ p ∣ (2 : ℕ) from fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  · intro i hi
    rw [Int.natCast_sub hi.le, show (-1 : ℤ) * i - ((q : ℤ) - i) = -(q : ℤ) by ring]
    simp [q]

private theorem reciprocalSum_doubling (hp : 7 ≤ p) (he : 0 < e) (j : ℕ)
    (hj : ¬ (p : ℤ) ∣ (2 : ℤ) ^ j - 1) : Div p e (reciprocalSum p j (p ^ e)) := by
  let q := p ^ e
  let s := (range q).filter (fun i => ¬ p ∣ i)
  let f := fun i => (2 * i) % q
  have hprime : p.Prime := Fact.out
  have hpq : p ∣ q := dvd_pow_self p he.ne'
  have hq : 0 < q := pow_pos hprime.pos _
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hcop : q.Coprime 2 := (hprime.coprime_pow_of_not_dvd hp2).symm
  have hmod (i : ℕ) : f i ≡ 2 * i [MOD q] := Nat.mod_modEq _ _
  have hmaps : Set.MapsTo f (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ hq), fun hd => ?_⟩
    exact (hprime.not_dvd_mul hp2 (mem_filter.mp hi).2) (((hmod i).dvd_iff hpq).1 hd)
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro i hi k hk hik
    have hil := mem_range.mp (mem_filter.mp hi).1
    have hkl := mem_range.mp (mem_filter.mp hk).1
    wlog hle : i ≤ k generalizing i k
    · exact (this hk hi hik.symm hkl hil (by omega)).symm
    have hh : 2 * i ≡ 2 * k [MOD q] := (hmod i).symm.trans (hik ▸ hmod k)
    have hd : q ∣ 2 * (k - i) := by
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hle)).1 hh
    have hi' : i ≡ k [MOD q] := (Nat.modEq_iff_dvd' hle).2 (hcop.dvd_mul_left.mp hd)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hkl] using hi'
  have himage : s.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hmaps
    · rw [card_image_of_injOn hinj]
  have hsurj : Set.SurjOn f (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    exact mem_image.mp (himage.symm ▸ hi)
  refine reciprocalSum_of_multiplier j 2 f (by exact_mod_cast hp2) hj ⟨hmaps, hinj, hsurj⟩ ?_
  intro i _
  simpa [q, Int.natCast_mul] using (hmod i).dvd

theorem zz02 (hp : 7 ≤ p) (he : 0 < e) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₅ : j ≤ 5) : Div p e (reciprocalSum p j (p ^ e)) := by
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp5 : ¬ p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp15 : ¬ p ∣ 15 := (Fact.out : p.Prime).not_dvd_mul hp3 hp5
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact reciprocalSum_reflection hp he 1 (by decide)
  · exact reciprocalSum_doubling hp he 2 (by
      change ¬ (p : ℤ) ∣ (3 : ℤ)
      exact_mod_cast hp3)
  · exact reciprocalSum_reflection hp he 3 (by decide)
  · exact reciprocalSum_doubling hp he 4 (by
      change ¬ (p : ℤ) ∣ (15 : ℤ)
      exact_mod_cast hp15)
  · exact reciprocalSum_reflection hp he 5 (by decide)

/-! ### Reciprocal cancellation over consecutive blocks -/

/-- Split a filtered range into blocks whose length is a multiple of the filter modulus. -/
theorem sum_filter_range_mul {M : Type*} [AddCommMonoid M] {p q : ℕ}
    (hpq : p ∣ q) (m : ℕ) (f : ℕ → M) :
    (∑ t ∈ (range (q * m)).filter (fun t => ¬ p ∣ t), f t) =
      ∑ i ∈ range m, ∑ a ∈ (range q).filter (fun a => ¬ p ∣ a), f (i * q + a) := by
  simp only [sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [Nat.mul_comm q m]
    have hdiv : p ∣ m * q + a ↔ p ∣ a :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpq m)).symm
    exact if_congr (not_congr hdiv) rfl rfl

theorem reciprocalSum_shifted_block_sub_div (he : 0 < e) (i j : ℕ) :
    Div p e
      ((∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        (((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ j) - reciprocalSum p j (p ^ e)) := by
  rw [reciprocalSum, ← sum_sub_distrib]
  apply Div.sum
  intro a ha
  have hau := (mem_filter.mp ha).2
  have hiq : p ∣ i * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') i
  have hshift : ¬ p ∣ i * p ^ e + a := fun h => hau ((Nat.dvd_add_iff_right hiq).2 h)
  have haInt : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hau
  have hsInt : ¬ (p : ℤ) ∣ ((i * p ^ e + a : ℕ) : ℤ) := by exact_mod_cast hshift
  have hdiff : Div p e (((i * p ^ e + a : ℕ) : ℚ) - (a : ℚ)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_right, zero_add]
      using (Div.of_nat (p := p) i).mul (Div.prime_pow (p := p) e)
  have hdiffInt : Div p e ((((i * p ^ e + a : ℕ) : ℤ) : ℚ) - ((a : ℤ) : ℚ)) := by
    simpa only [Int.cast_natCast] using hdiff
  simpa only [Int.cast_natCast] using
    Div.pow_sub_pow (Div.inv_int _ hsInt) (Div.inv_int _ haInt)
      (Div.inv_int_sub_inv_int hsInt haInt hdiffInt) j

theorem reciprocalSum_prime_pow_mul_div (hp : 7 ≤ p) (he : 0 < e) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₅ : j ≤ 5) (m : ℕ) : Div p e (reciprocalSum p j (p ^ e * m)) := by
  unfold reciprocalSum
  rw [sum_filter_range_mul (dvd_pow_self p he.ne')]
  apply Div.sum
  intro i _
  have hd := reciprocalSum_shifted_block_sub_div (p := p) he i j
  have hq := zz02 (p := p) hp he hj₁ hj₅
  simpa only [sub_add_cancel] using hd.add hq

theorem reciprocalSum_div_of_eq_prime_pow_mul (hp : 7 ≤ p) (he : 0 < e) {j k m : ℕ}
    (hj₁ : 1 ≤ j) (hj₅ : j ≤ 5) (hk : k = p ^ e * m) : Div p e (reciprocalSum p j k) := by
  rw [hk]
  exact reciprocalSum_prime_pow_mul_div hp he hj₁ hj₅ m

/-! ### Enhanced reciprocal reflection -/

private theorem endpoint_div {k m : ℕ} (hk : k = p ^ e * m) : Div p e (k : ℚ) := by
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  simpa only [add_zero] using (Div.prime_pow (p := p) e).mul (Div.of_nat (p := p) m)

private theorem div_of_two_mul (hp : 7 ≤ p) {x : ℚ} (hx : Div p e (2 * x)) :
    Div p e x := by
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp2Int : ¬ (p : ℤ) ∣ (2 : ℤ) := by exact_mod_cast hp2
  have h := (Div.div_int_iff (x := 2 * x) 2 hp2Int).2 hx
  rw [Int.cast_ofNat, mul_comm, mul_div_cancel_right₀ _ (by norm_num)] at h
  exact h

private theorem reflection_units {k i : ℕ} (hpk : p ∣ k)
    (hi : i ∈ (range k).filter (fun i => ¬ p ∣ i)) :
    Div p 0 (i : ℚ)⁻¹ ∧ Div p 0 ((k - i : ℕ) : ℚ)⁻¹ ∧
      (i : ℚ) ≠ 0 ∧ ((k - i : ℕ) : ℚ) ≠ 0 := by
  have hiu := (mem_filter.mp hi).2
  have hru := (mem_filter.mp ((range_units_reflection_bijOn hpk).mapsTo hi)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [pow_one] using zz08 1 hiu
  · simpa only [pow_one] using zz08 1 hru
  · exact_mod_cast (show i ≠ 0 from fun h => hiu (h ▸ dvd_zero _))
  · exact_mod_cast (show k - i ≠ 0 from fun h => hru (h ▸ dvd_zero _))

private theorem reflection_cube_remainder {x y : ℚ} (hx : x ≠ 0) (hxy : y - x ≠ 0) :
    (y - x)⁻¹ ^ 3 + x⁻¹ ^ 3 + 3 * y * x⁻¹ ^ 4 =
      y ^ 2 * ((6 * x ^ 2 - 8 * x * y + 3 * y ^ 2) * x⁻¹ ^ 4 * (y - x)⁻¹ ^ 3) := by
  field_simp
  ring

private theorem reflection_reciprocal_remainder {x y : ℚ} (hx : x ≠ 0) (hxy : y - x ≠ 0) :
    (y - x)⁻¹ + x⁻¹ + y * x⁻¹ ^ 2 + y ^ 2 * x⁻¹ ^ 3 + y ^ 3 * x⁻¹ ^ 4 =
      y ^ 4 * (x⁻¹ ^ 4 * (y - x)⁻¹) := by
  field_simp
  ring

theorem zz05 (hp : 7 ≤ p) (he : 0 < e) {k m : ℕ}
    (hk : k = p ^ e * m) : Div p (2 * e) (reciprocalSum p 3 k) := by
  have hpk : p ∣ k := hk ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.ne') m
  have hkDiv : Div p e (k : ℚ) := endpoint_div hk
  have hsum : Div p (2 * e) (2 * reciprocalSum p 3 k + 3 * (k : ℚ) * reciprocalSum p 4 k) := by
    have h : Div p (2 * e) (∑ i ∈ (range k).filter (fun i => ¬ p ∣ i),
        (((k - i : ℕ) : ℚ)⁻¹ ^ 3 + (i : ℚ)⁻¹ ^ 3 + 3 * (k : ℚ) * (i : ℚ)⁻¹ ^ 4)) := by
      apply Div.sum
      intro i hi
      obtain ⟨hui, hur, hi0, hr0⟩ := reflection_units hpk hi
      have hcast : ((k - i : ℕ) : ℚ) = (k : ℚ) - i :=
        Nat.cast_sub (mem_range.mp (mem_filter.mp hi).1).le
      rw [hcast, reflection_cube_remainder hi0 (hcast ▸ hr0), ← hcast]
      have hc : Div p 0 (6 * (i : ℚ) ^ 2 - 8 * (i : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) := by
        have hiDiv := Div.of_nat (p := p) i
        have hkZero := Div.of_nat (p := p) k
        have h6 : Div p 0 (6 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 6
        have h8 : Div p 0 (8 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 8
        have h3 : Div p 0 (3 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 3
        simpa only [zero_add, zero_mul] using
          ((h6.mul (hiDiv.pow 2)).sub ((h8.mul hiDiv).mul hkZero)).add (h3.mul (hkZero.pow 2))
      have hunit := (hc.mul (hui.pow 4)).mul (hur.pow 3)
      simpa only [zero_mul, add_zero, Nat.mul_comm e 2] using (hkDiv.pow 2).mul hunit
    simp only [sum_add_distrib, ← mul_sum] at h
    rw [sum_filter_range_reflection hpk (fun i => (i : ℚ)⁻¹ ^ 3)] at h
    simpa only [reciprocalSum, two_mul] using h
  have hfour := reciprocalSum_div_of_eq_prime_pow_mul hp he (j := 4) (by decide) (by decide) hk
  have hterm : Div p (2 * e) (3 * (k : ℚ) * reciprocalSum p 4 k) := by
    simpa only [Nat.cast_ofNat, zero_add, two_mul] using
      ((Div.of_nat (p := p) 3).mul hkDiv).mul hfour
  exact div_of_two_mul hp (by simpa only [add_sub_assoc, sub_self, add_zero] using hsum.sub hterm)

theorem reciprocalSum_principal_reflection_div (hp : 7 ≤ p) (he : 0 < e) {k m : ℕ}
    (hk : k = p ^ e * m) :
    Div p (4 * e) (2 * reciprocalSum p 1 k + (k : ℚ) * reciprocalSum p 2 k) := by
  have hpk : p ∣ k := hk ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.ne') m
  have hkDiv : Div p e (k : ℚ) := endpoint_div hk
  have h : Div p (4 * e) (∑ i ∈ (range k).filter (fun i => ¬ p ∣ i),
      (((k - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹ + (k : ℚ) * (i : ℚ)⁻¹ ^ 2 +
        (k : ℚ) ^ 2 * (i : ℚ)⁻¹ ^ 3 + (k : ℚ) ^ 3 * (i : ℚ)⁻¹ ^ 4)) := by
    apply Div.sum
    intro i hi
    obtain ⟨hui, hur, hi0, hr0⟩ := reflection_units hpk hi
    have hcast : ((k - i : ℕ) : ℚ) = (k : ℚ) - i :=
      Nat.cast_sub (mem_range.mp (mem_filter.mp hi).1).le
    rw [hcast, reflection_reciprocal_remainder hi0 (hcast ▸ hr0), ← hcast]
    simpa only [zero_mul, zero_add, add_zero, Nat.mul_comm e 4] using
      (hkDiv.pow 4).mul ((hui.pow 4).mul hur)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_filter_range_reflection hpk (fun i => (i : ℚ)⁻¹)] at h
  have hsum : Div p (4 * e) (2 * reciprocalSum p 1 k + (k : ℚ) * reciprocalSum p 2 k +
      (k : ℚ) ^ 2 * reciprocalSum p 3 k + (k : ℚ) ^ 3 * reciprocalSum p 4 k) := by
    simpa only [reciprocalSum, pow_one, two_mul] using h
  have hthree := (hkDiv.pow 2).mul (zz05 hp he hk)
  have hfour := (hkDiv.pow 3).mul
    (reciprocalSum_div_of_eq_prime_pow_mul hp he (j := 4) (by decide) (by decide) hk)
  rw [show e * 2 + 2 * e = 4 * e by omega] at hthree
  rw [show e * 3 + e = 4 * e by omega] at hfour
  simpa only [add_sub_assoc, sub_self, add_zero] using (hsum.sub hfour).sub hthree

theorem reciprocalSum_one_reflection_div (hp : 7 ≤ p) (he : 0 < e) {k m : ℕ}
    (hk : k = p ^ e * m) : Div p (2 * e) (reciprocalSum p 1 k) := by
  have htwo : Div p (2 * e) ((k : ℚ) * reciprocalSum p 2 k) := by
    simpa only [two_mul] using (endpoint_div (p := p) hk).mul
      (reciprocalSum_div_of_eq_prime_pow_mul hp he (j := 2) (by decide) (by decide) hk)
  have h := (reciprocalSum_principal_reflection_div hp he hk).mono
    (show 2 * e ≤ 4 * e by omega)
  apply div_of_two_mul hp
  simpa only [add_sub_assoc, sub_self, add_zero] using h.sub htwo

/-! ### Reciprocal-square expansion on a shifted block -/

/-- The exact cubic expansion of an inverse square, with its fourth-order remainder. -/
theorem reciprocal_square_expansion {a t : ℚ} (ha : a ≠ 0) (hat : a + t ≠ 0) :
    (a + t)⁻¹ ^ 2 =
      a⁻¹ ^ 2 - 2 * t * a⁻¹ ^ 3 + 3 * t ^ 2 * a⁻¹ ^ 4 - 4 * t ^ 3 * a⁻¹ ^ 5 +
        t ^ 4 * ((5 * a + 4 * t) * a⁻¹ ^ 5 * (a + t)⁻¹ ^ 2) := by
  field_simp
  ring

private theorem reciprocal_square_remainder_div {a t : ℕ} (ha : ¬ p ∣ a)
    (hat : ¬ p ∣ t + a) (ht : Div p e (t : ℚ)) :
    Div p (4 * e)
      ((t : ℚ) ^ 4 * ((5 * (a : ℚ) + 4 * (t : ℚ)) * (a : ℚ)⁻¹ ^ 5 *
        (((t + a : ℕ) : ℚ)⁻¹) ^ 2)) := by
  have h5 : Div p 0 (5 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 5
  have h4 : Div p 0 (4 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 4
  have hcoeff : Div p 0 (5 * (a : ℚ) + 4 * (t : ℚ)) := by
    simpa only [zero_add] using (h5.mul (Div.of_nat a)).add (h4.mul (Div.of_nat t))
  have hunit := (hcoeff.mul (zz08 5 ha)).mul (zz08 2 hat)
  simpa only [zero_add, add_zero, Nat.mul_comm e 4] using (ht.pow 4).mul hunit

theorem reciprocalSum_square_shifted_block_expansion (he : 0 < e) (i : ℕ) :
    Div p (4 * e)
      ((∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        (((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ 2) -
        (reciprocalSum p 2 (p ^ e)
          - 2 * ((i * p ^ e : ℕ) : ℚ) * reciprocalSum p 3 (p ^ e)
          + 3 * ((i * p ^ e : ℕ) : ℚ) ^ 2 * reciprocalSum p 4 (p ^ e)
          - 4 * ((i * p ^ e : ℕ) : ℚ) ^ 3 * reciprocalSum p 5 (p ^ e))) := by
  let t := i * p ^ e
  have ht : Div p e (t : ℚ) := endpoint_div (Nat.mul_comm i (p ^ e))
  have hpt : p ∣ t := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') i
  have hpoly :
      (∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        ((a : ℚ)⁻¹ ^ 2 - 2 * (t : ℚ) * (a : ℚ)⁻¹ ^ 3 +
          3 * (t : ℚ) ^ 2 * (a : ℚ)⁻¹ ^ 4 - 4 * (t : ℚ) ^ 3 * (a : ℚ)⁻¹ ^ 5)) =
        reciprocalSum p 2 (p ^ e) - 2 * (t : ℚ) * reciprocalSum p 3 (p ^ e) +
          3 * (t : ℚ) ^ 2 * reciprocalSum p 4 (p ^ e) -
          4 * (t : ℚ) ^ 3 * reciprocalSum p 5 (p ^ e) := by
    simp only [reciprocalSum, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change Div p (4 * e)
    ((∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a), (((t + a : ℕ) : ℚ)⁻¹) ^ 2) - _)
  rw [← hpoly, ← sum_sub_distrib]
  apply Div.sum
  intro a ha
  have hau := (mem_filter.mp ha).2
  have hat : ¬ p ∣ t + a := fun h => hau ((Nat.dvd_add_iff_right hpt).2 h)
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from fun h => hau (h ▸ dvd_zero _))
  have hat0 : ((t + a : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show t + a ≠ 0 from fun h => hat (h ▸ dvd_zero _))
  have hcast : ((t + a : ℕ) : ℚ) = (a : ℚ) + (t : ℚ) := by rw [Nat.cast_add, add_comm]
  rw [hcast, reciprocal_square_expansion ha0 (hcast ▸ hat0), ← hcast]
  rw [add_comm _ ((t : ℚ) ^ 4 * _), add_sub_assoc, sub_self, add_zero]
  exact reciprocal_square_remainder_div hau hat ht

theorem reciprocalSum_square_shifted_block_sub_div (hp : 7 ≤ p) (he : 0 < e) (i : ℕ) :
    Div p (3 * e)
      ((∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        (((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ 2) - reciprocalSum p 2 (p ^ e)) := by
  let t := i * p ^ e
  have ht : Div p e (t : ℚ) := endpoint_div (Nat.mul_comm i (p ^ e))
  have h3 := zz05 hp he (k := p ^ e) (m := 1) (by simp)
  have h4 := zz02 hp he (j := 4) (by decide) (by decide)
  have h5 := zz02 hp he (j := 5) (by decide) (by decide)
  have hlinear : Div p (3 * e) (2 * (t : ℚ) * reciprocalSum p 3 (p ^ e)) := by
    have h := ((Div.of_nat (p := p) 2).mul ht).mul h3
    simpa only [Nat.cast_ofNat, zero_add, show e + 2 * e = 3 * e by omega] using h
  have hquad : Div p (3 * e) (3 * (t : ℚ) ^ 2 * reciprocalSum p 4 (p ^ e)) := by
    have h := ((Div.of_nat (p := p) 3).mul (ht.pow 2)).mul h4
    simpa only [Nat.cast_ofNat, zero_add, show e * 2 + e = 3 * e by omega] using h
  have hcubic : Div p (4 * e) (4 * (t : ℚ) ^ 3 * reciprocalSum p 5 (p ^ e)) := by
    have h := ((Div.of_nat (p := p) 4).mul (ht.pow 3)).mul h5
    simpa only [Nat.cast_ofNat, zero_add, show e * 3 + e = 4 * e by omega] using h
  have hle : 3 * e ≤ 4 * e := by omega
  have h := ((reciprocalSum_square_shifted_block_expansion (p := p) he i).mono hle).sub hlinear
  have hd := (h.add hquad).sub (hcubic.mono hle)
  convert hd using 1
  ring

/-! ### Enhanced prime-power lifting -/

theorem dvd_sum_range_prime (hp : 7 ≤ p) : p ∣ ∑ i ∈ range p, i := by
  have hd : p ∣ (∑ i ∈ range p, i) * 2 := by
    rw [sum_range_id_mul_two]
    exact dvd_mul_right p (p - 1)
  exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right
    (fun h => by have := Nat.le_of_dvd (by decide) h; omega)

private theorem six_mul_sum_range_sq_succ (n : ℕ) :
    6 * (∑ i ∈ range (n + 1), i ^ 2) = (n + 1) * n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

theorem dvd_sum_range_prime_sq (hp : 7 ≤ p) : p ∣ ∑ i ∈ range p, i ^ 2 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have hd : p ∣ 6 * (∑ i ∈ range p, i ^ 2) := by
    rw [hn, six_mul_sum_range_sq_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right (n + 1) n) _
  exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_left
    (fun h => by have := Nat.le_of_dvd (by decide) h; omega)

private theorem div_one_natCast_of_dvd {n : ℕ} (hn : p ∣ n) : Div p 1 (n : ℚ) := by
  have h : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  simpa only [Int.cast_natCast] using (Div.int_iff (e := 1) (n : ℤ)).2 (by simpa only [pow_one] using h)

theorem reciprocalSum_square_prime_pow_lift (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f) :
    Div p (f + 3) (reciprocalSum p 2 (p ^ (f + 1)) - (p : ℚ) * reciprocalSum p 2 (p ^ f)) := by
  let q := p ^ f
  let S := fun j => reciprocalSum p j q
  let c₁ := 2 * (q : ℚ) * S 3
  let c₂ := 3 * (q : ℚ) ^ 2 * S 4
  let c₃ := 4 * (q : ℚ) ^ 3 * S 5
  have hq : Div p f (q : ℚ) := by
    simpa only [q, Nat.cast_pow] using Div.prime_pow (p := p) f
  have h3 : Div p (2 * f) (S 3) :=
    zz05 hp hf (k := q) (m := 1) (by simp [q])
  have h4 : Div p f (S 4) := zz02 hp hf (by decide) (by decide)
  have h5 : Div p f (S 5) := zz02 hp hf (by decide) (by decide)
  have hc₁ : Div p (3 * f) c₁ := by
    simpa only [c₁, Nat.cast_ofNat, zero_add, show f + 2 * f = 3 * f by omega] using
      ((Div.of_nat (p := p) 2).mul hq).mul h3
  have hc₂ : Div p (3 * f) c₂ := by
    simpa only [c₂, Nat.cast_ofNat, zero_add, show f * 2 + f = 3 * f by omega] using
      ((Div.of_nat (p := p) 3).mul (hq.pow 2)).mul h4
  have hc₃ : Div p (4 * f) c₃ := by
    simpa only [c₃, Nat.cast_ofNat, zero_add, show f * 3 + f = 4 * f by omega] using
      ((Div.of_nat (p := p) 4).mul (hq.pow 3)).mul h5
  have hs₁ : Div p 1 (∑ i ∈ range p, (i : ℚ)) := by
    simpa only [Nat.cast_sum] using div_one_natCast_of_dvd (dvd_sum_range_prime hp)
  have hs₂ : Div p 1 (∑ i ∈ range p, (i : ℚ) ^ 2) := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using div_one_natCast_of_dvd (dvd_sum_range_prime_sq hp)
  have hs₃ : Div p 0 (∑ i ∈ range p, (i : ℚ) ^ 3) := by
    apply Div.sum
    intro i _
    simpa only [zero_mul] using (Div.of_nat (p := p) i).pow 3
  have hblocks :
      reciprocalSum p 2 (p ^ (f + 1)) =
        ∑ i ∈ range p, ∑ a ∈ (range q).filter (fun a => ¬ p ∣ a),
          (((i * q + a : ℕ) : ℚ)⁻¹) ^ 2 := by
    rw [reciprocalSum, pow_succ, sum_filter_range_mul (dvd_pow_self p hf.ne')]
  have hr : Div p (4 * f)
      (∑ i ∈ range p,
        ((∑ a ∈ (range q).filter (fun a => ¬ p ∣ a), (((i * q + a : ℕ) : ℚ)⁻¹) ^ 2) -
          (S 2 - (i : ℚ) * c₁ + (i : ℚ) ^ 2 * c₂ - (i : ℚ) ^ 3 * c₃))) := by
    apply Div.sum
    intro i _
    have h := reciprocalSum_square_shifted_block_expansion (p := p) hf i
    have hpoly :
        S 2 - 2 * ((i * q : ℕ) : ℚ) * S 3 + 3 * ((i * q : ℕ) : ℚ) ^ 2 * S 4 -
          4 * ((i * q : ℕ) : ℚ) ^ 3 * S 5 =
        S 2 - (i : ℚ) * c₁ + (i : ℚ) ^ 2 * c₂ - (i : ℚ) ^ 3 * c₃ := by
      simp only [Nat.cast_mul, c₁, c₂, c₃]
      ring
    rw [← hpoly]
    exact h
  rw [sum_sub_distrib, ← hblocks] at hr
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul] at hr
  have hle₁ : f + 3 ≤ 3 * f + 1 := by omega
  have hle₂ : f + 3 ≤ 4 * f := by omega
  have hlinear := (hc₁.mul hs₁).mono hle₁
  have hquad := (hc₂.mul hs₂).mono hle₁
  have hcubic := (hs₃.mul hc₃).mono (show f + 3 ≤ 0 + 4 * f by omega)
  have h := (((hr.mono hle₂).sub hlinear).add hquad).sub hcubic
  change Div p (f + 3) (reciprocalSum p 2 (p ^ (f + 1)) - (p : ℚ) * S 2)
  convert h using 1
  ring

theorem reciprocalSum_square_prime_pow_normalized_step (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f) :
    Div p 2 (reciprocalSum p 2 (p ^ (f + 1)) / (p : ℚ) ^ (f + 1) -
      reciprocalSum p 2 (p ^ f) / (p : ℚ) ^ f) := by
  apply (Div.mul_prime_pow_iff (f + 1)).1
  have hp0 : (p : ℚ) ≠ 0 := (primePos (p := p)).ne'
  have hnum :
      (p : ℚ) ^ (f + 1) * (reciprocalSum p 2 (p ^ (f + 1)) / (p : ℚ) ^ (f + 1) -
        reciprocalSum p 2 (p ^ f) / (p : ℚ) ^ f) =
      reciprocalSum p 2 (p ^ (f + 1)) - (p : ℚ) * reciprocalSum p 2 (p ^ f) := by
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
    rw [show (p : ℚ) ^ (f + 1) = (p : ℚ) * (p : ℚ) ^ f by rw [pow_succ, mul_comm]]
    rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
  rw [hnum, show 2 + (f + 1) = f + 3 by omega]
  exact reciprocalSum_square_prime_pow_lift hp hf

/-! ### Normalised reciprocal estimates -/

/-- The normalised reciprocal-square sum at the prime endpoint. -/
def eta (p : ℕ) : ℚ := reciprocalSum p 2 p / (p : ℚ)

theorem eta_div_zero (hp : 7 ≤ p) : Div p 0 (eta p) := by
  apply (Div.mul_prime_pow_iff 1).1
  simpa only [eta, zero_add, pow_one, mul_div_cancel₀ _ (primePos (p := p)).ne'] using
    zz02 (p := p) hp (e := 1) (j := 2) (by decide) (by decide) (by decide)

theorem reciprocalSum_square_prime_pow_normalized (hp : 7 ≤ p) (he : 0 < e) :
    Div p 2 (reciprocalSum p 2 (p ^ e) / (p : ℚ) ^ e - eta p) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  clear he
  induction f with
  | zero => simpa only [eta, pow_one, sub_self] using (Div.zero (p := p) (e := 2))
  | succ f ih =>
    have h := (reciprocalSum_square_prime_pow_normalized_step hp (Nat.succ_pos f)).add ih
    simpa only [sub_add_sub_cancel] using h

theorem reciprocalSum_square_block_sum_sub_div (hp : 7 ≤ p) (he : 0 < e) (m : ℕ) :
    Div p (3 * e)
      (reciprocalSum p 2 (p ^ e * m) - (m : ℚ) * reciprocalSum p 2 (p ^ e)) := by
  have h : Div p (3 * e) (∑ i ∈ range m,
      ((∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        (((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ 2) - reciprocalSum p 2 (p ^ e))) :=
    Div.sum (fun i _ => reciprocalSum_square_shifted_block_sub_div hp he i)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  rw [show reciprocalSum p 2 (p ^ e * m) =
      ∑ i ∈ range m, ∑ a ∈ (range (p ^ e)).filter (fun a => ¬ p ∣ a),
        (((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ 2 by
    rw [reciprocalSum, sum_filter_range_mul (dvd_pow_self p he.ne')]]
  exact h

private theorem div_div_nat_unit {m : ℕ} {x : ℚ} (hm : ¬ p ∣ m) (hx : Div p e x) :
    Div p e (x / (m : ℚ)) := by
  have hmInt : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  simpa only [Int.cast_natCast] using (Div.div_int_iff (m : ℤ) hmInt).2 hx

theorem reciprocalSum_square_normalized_sub_prime_pow (hp : 7 ≤ p) (he : 0 < e)
    {k m : ℕ} (hk : k = p ^ e * m) (hm : 0 < m) (hmp : ¬ p ∣ m) :
    Div p (2 * e)
      (reciprocalSum p 2 k / (k : ℚ) - reciprocalSum p 2 (p ^ e) / (p : ℚ) ^ e) := by
  have hq0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (primePos (p := p)).ne'
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hkCast : (k : ℚ) = (p : ℚ) ^ e * (m : ℚ) := by exact_mod_cast hk
  apply (Div.mul_prime_pow_iff e).1
  rw [show 2 * e + e = 3 * e by omega]
  have h := reciprocalSum_square_block_sum_sub_div hp he m
  rw [← hk] at h
  have halg :
      (p : ℚ) ^ e *
          (reciprocalSum p 2 k / (k : ℚ) - reciprocalSum p 2 (p ^ e) / (p : ℚ) ^ e) =
        (reciprocalSum p 2 k - (m : ℚ) * reciprocalSum p 2 (p ^ e)) / (m : ℚ) := by
    rw [hkCast]
    field_simp
  rw [halg]
  exact div_div_nat_unit hmp h

theorem reciprocalSum_square_normalized_of_factorisation (hp : 7 ≤ p) (he : 0 < e)
    {k m : ℕ} (hk : k = p ^ e * m) (hm : 0 < m) (hmp : ¬ p ∣ m) :
    Div p 2 (reciprocalSum p 2 k / (k : ℚ) - eta p) := by
  have h := (reciprocalSum_square_normalized_sub_prime_pow hp he hk hm hmp).mono
    (show 2 ≤ 2 * e by omega)
  simpa only [sub_add_sub_cancel] using h.add (reciprocalSum_square_prime_pow_normalized hp he)

theorem reciprocalSum_one_normalized_of_factorisation (hp : 7 ≤ p) (he : 0 < e)
    {k m : ℕ} (hk : k = p ^ e * m) (hm : 0 < m) (hmp : ¬ p ∣ m) :
    Div p 2 (reciprocalSum p 1 k / (k : ℚ) ^ 2 + eta p / 2) := by
  have hq0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (primePos (p := p)).ne'
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hkCast : (k : ℚ) = (p : ℚ) ^ e * (m : ℚ) := by exact_mod_cast hk
  have hdiv : Div p (2 * e)
      (2 * (reciprocalSum p 1 k / (k : ℚ) ^ 2) + reciprocalSum p 2 k / (k : ℚ)) := by
    apply (Div.mul_prime_pow_iff (2 * e)).1
    rw [show 2 * e + 2 * e = 4 * e by omega]
    have halg : (p : ℚ) ^ (2 * e) *
          (2 * (reciprocalSum p 1 k / (k : ℚ) ^ 2) + reciprocalSum p 2 k / (k : ℚ)) =
        (2 * reciprocalSum p 1 k + (k : ℚ) * reciprocalSum p 2 k) / (m : ℚ) / (m : ℚ) := by
      rw [Nat.mul_comm 2 e, pow_mul, hkCast]
      field_simp
    rw [halg]
    exact div_div_nat_unit hmp (div_div_nat_unit hmp
      (reciprocalSum_principal_reflection_div hp he hk))
  have h := (hdiv.mono (show 2 ≤ 2 * e by omega)).sub
    (reciprocalSum_square_normalized_of_factorisation hp he hk hm hmp)
  apply div_of_two_mul hp
  convert h using 1
  ring

theorem reciprocalSum_square_normalized (hp : 7 ≤ p) {k : ℕ} (hk : 0 < k) (hpk : p ∣ k) :
    Div p 2 (reciprocalSum p 2 k / (k : ℚ) - eta p) := by
  obtain ⟨e, m, hkm, hm, hmp, he⟩ := prime_pow_factorisation (p := p) hk
  exact reciprocalSum_square_normalized_of_factorisation hp (he hpk) hkm hm hmp

theorem reciprocalSum_one_normalized (hp : 7 ≤ p) {k : ℕ} (hk : 0 < k) (hpk : p ∣ k) :
    Div p 2 (reciprocalSum p 1 k / (k : ℚ) ^ 2 + eta p / 2) := by
  obtain ⟨e, m, hkm, hm, hmp, he⟩ := prime_pow_factorisation (p := p) hk
  exact reciprocalSum_one_normalized_of_factorisation hp (he hpk) hkm hm hmp

end ReciprocalSums

/-! ### Single-letter harmonic increments -/

section HarmonicIncrements

open Finset

theorem H_singleton_sum (n k : ℕ) (a : ℕ+) :
    H n k [a] = ∑ i ∈ Ico 1 k, ((n : ℚ) / (i : ℚ)) ^ (a : ℕ) := by
  simpa only [List.nil_append, H_nil, mul_one] using H_snoc_sum n k [] a

theorem h_singleton_sum (n : ℕ) (a : ℕ+) :
    h n [a] = ∑ i ∈ Ico 1 n, ((n : ℚ) / (i : ℚ)) ^ (a : ℕ) :=
  H_singleton_sum n n a

theorem H_singleton_sum_range (n k : ℕ) (a : ℕ+) :
    H n k [a] = ∑ i ∈ range k, ((n : ℚ) / (i : ℚ)) ^ (a : ℕ) := by
  rw [H_singleton_sum]
  apply sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  intro i hi hnot
  have hi0 : i = 0 := by
    by_contra h
    exact hnot (mem_Ico.mpr ⟨Nat.pos_of_ne_zero h, mem_range.mp hi⟩)
  subst i
  simp [a.pos.ne']

theorem h_singleton_sum_range (n : ℕ) (a : ℕ+) :
    h n [a] = ∑ i ∈ range n, ((n : ℚ) / (i : ℚ)) ^ (a : ℕ) :=
  H_singleton_sum_range n n a

theorem sum_filter_range_dvd_mul {A : Type*} [AddCommMonoid A] {p : ℕ}
    (hp : 0 < p) (M : ℕ) (F : ℕ → A) :
    (∑ i ∈ (range (p * M)).filter (fun i => p ∣ i), F i) =
      ∑ t ∈ range M, F (p * t) := by
  symm
  refine sum_nbij (fun t => p * t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hp),
      dvd_mul_right p t⟩
  · intro x _ y _ hxy
    exact Nat.mul_left_cancel hp hxy
  · intro i hi
    obtain ⟨hit, t, rfl⟩ := mem_filter.mp hi
    have ht : t < M := lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left p h)) (mem_range.mp hit)
    exact ⟨t, mem_range.mpr ht, rfl⟩

theorem h_singleton_prime_pow_increment {p : ℕ} (hp : 0 < p) (r : ℕ) (a : ℕ+) :
    h (p ^ (r + 1)) [a] - h (p ^ r) [a] =
      ((p ^ (r + 1) : ℕ) : ℚ) ^ (a : ℕ) * reciprocalSum p (a : ℕ) (p ^ (r + 1)) := by
  let M := p ^ r
  let N := p ^ (r + 1)
  have hNM : N = p * M := by
    change p ^ (r + 1) = p * p ^ r
    rw [pow_succ, Nat.mul_comm]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  let F : ℕ → ℚ := fun i => ((N : ℚ) / (i : ℚ)) ^ (a : ℕ)
  have hdiv : (∑ i ∈ (range N).filter (fun i => p ∣ i), F i) = h M [a] := by
    rw [hNM, sum_filter_range_dvd_mul hp, h_singleton_sum_range]
    apply sum_congr rfl
    intro t _
    dsimp only [F]
    rw [hNM, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hp0]
  have hsplit := sum_filter_add_sum_filter_not (range N) (fun i => p ∣ i) F
  change h N [a] - h M [a] = (N : ℚ) ^ (a : ℕ) * reciprocalSum p (a : ℕ) N
  rw [h_singleton_sum_range, ← hsplit, hdiv, add_comm (h M [a]), add_sub_assoc, sub_self, add_zero]
  simp only [F, reciprocalSum, div_eq_mul_inv, mul_pow, mul_sum]

variable {p : ℕ} [Fact p.Prime]

theorem h_one_prime_pow_increment_div (hp : 7 ≤ p) (r : ℕ) :
    Div p (3 * (r + 1)) (h (p ^ (r + 1)) [1] - h (p ^ r) [1]) := by
  rw [h_singleton_prime_pow_increment (Fact.out : p.Prime).pos]
  have hS := reciprocalSum_one_reflection_div hp (Nat.succ_pos r)
    (k := p ^ (r + 1)) (m := 1) (by simp)
  change Div p (3 * (r + 1)) (((p ^ (r + 1) : ℕ) : ℚ) ^ 1 * reciprocalSum p 1 (p ^ (r + 1)))
  simpa only [Nat.cast_pow, pow_one, show r + 1 + 2 * (r + 1) = 3 * (r + 1) by omega] using
    (Div.prime_pow (p := p) (r + 1)).mul hS

theorem h_two_prime_pow_increment_div (hp : 7 ≤ p) (r : ℕ) :
    Div p (3 * (r + 1)) (h (p ^ (r + 1)) [2] - h (p ^ r) [2]) := by
  rw [h_singleton_prime_pow_increment (Fact.out : p.Prime).pos]
  have hS := zz02 hp (Nat.succ_pos r) (j := 2) (by decide) (by decide)
  change Div p (3 * (r + 1)) (((p ^ (r + 1) : ℕ) : ℚ) ^ 2 * reciprocalSum p 2 (p ^ (r + 1)))
  simpa only [Nat.cast_pow, show (r + 1) * 2 + (r + 1) = 3 * (r + 1) by omega] using
    ((Div.prime_pow (p := p) (r + 1)).pow 2).mul hS

theorem h_three_prime_pow_increment_div (hp : 7 ≤ p) (r : ℕ) :
    Div p (5 * (r + 1)) (h (p ^ (r + 1)) [3] - h (p ^ r) [3]) := by
  rw [h_singleton_prime_pow_increment (Fact.out : p.Prime).pos]
  have hS := zz05 hp (Nat.succ_pos r)
    (k := p ^ (r + 1)) (m := 1) (by simp)
  change Div p (5 * (r + 1)) (((p ^ (r + 1) : ℕ) : ℚ) ^ 3 * reciprocalSum p 3 (p ^ (r + 1)))
  simpa only [Nat.cast_pow, show (r + 1) * 3 + 2 * (r + 1) = 5 * (r + 1) by omega] using
    ((Div.prime_pow (p := p) (r + 1)).pow 3).mul hS

/-! ### Global harmonic divisibility and the paired increment -/

private theorem h_prime_pow_div_three_of_increments (w : List ℕ+) (hw : w ≠ [])
    (hinc : ∀ r : ℕ, Div p (3 * (r + 1)) (h (p ^ (r + 1)) w - h (p ^ r) w))
    (r : ℕ) : Div p 3 (h (p ^ r) w) := by
  induction r with
  | zero => simpa only [pow_zero, h_one w hw] using (Div.zero (p := p) (e := 3))
  | succ r ih =>
    have hd := ((hinc r).mono (show 3 ≤ 3 * (r + 1) by omega)).add ih
    simpa only [sub_add_cancel] using hd

theorem h_one_prime_pow_div_three (hp : 7 ≤ p) (r : ℕ) :
    Div p 3 (h (p ^ r) [1]) :=
  h_prime_pow_div_three_of_increments [1] (by simp) (h_one_prime_pow_increment_div hp) r

theorem h_two_prime_pow_div_three (hp : 7 ≤ p) (r : ℕ) :
    Div p 3 (h (p ^ r) [2]) :=
  h_prime_pow_div_three_of_increments [2] (by simp) (h_two_prime_pow_increment_div hp) r

private theorem h_one_one_quadratic (n : ℕ) :
    2 * h n [1, 1] = h n [1] ^ 2 - h n [2] :=
  Z_one_one_quadratic (harmonicList n n)

theorem h_one_one_prime_pow_div_three (hp : 7 ≤ p) (r : ℕ) :
    Div p 3 (h (p ^ r) [1, 1]) := by
  apply div_of_two_mul hp
  rw [h_one_one_quadratic]
  exact (((h_one_prime_pow_div_three hp r).pow 2).mono (by decide)).sub
    (h_two_prime_pow_div_three hp r)

theorem word_eq_of_weight_lt_three {w : List ℕ+} (hne : w ≠ []) (hw : weight w < 3) :
    w = [1] ∨ w = [2] ∨ w = [1, 1] := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    have ha := a.pos
    cases w with
    | nil =>
      simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hw
      have ha' : (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
      rcases ha' with ha₁ | ha₂
      · exact Or.inl (congrArg (fun b : ℕ+ => [b]) (Subtype.ext ha₁))
      · exact Or.inr (Or.inl (congrArg (fun b : ℕ+ => [b]) (Subtype.ext ha₂)))
    | cons b w =>
      have hb := b.pos
      cases w with
      | nil =>
        simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hw
        have ha₁ : a = (1 : ℕ+) := Subtype.ext (show (a : ℕ) = 1 by omega)
        have hb₁ : b = (1 : ℕ+) := Subtype.ext (show (b : ℕ) = 1 by omega)
        exact Or.inr (Or.inr (by rw [ha₁, hb₁]))
      | cons c w =>
        have hc := c.pos
        simp only [weight, List.map_cons, List.sum_cons] at hw
        omega

theorem h_prime_pow_div_three_of_nonempty (hp : 7 ≤ p) (r : ℕ) {w : List ℕ+}
    (hw : w ≠ []) : Div p 3 (h (p ^ r) w) := by
  by_cases hweight : 3 ≤ weight w
  · exact (h_prime_pow_div r w).mono hweight
  · rcases word_eq_of_weight_lt_three hw (Nat.lt_of_not_ge hweight) with rfl | rfl | rfl
    · exact h_one_prime_pow_div_three hp r
    · exact h_two_prime_pow_div_three hp r
    · exact h_one_one_prime_pow_div_three hp r

theorem h_one_two_prime_pow_increment_div (hp : 7 ≤ p) (r : ℕ) :
    Div p (5 * (r + 1))
      (2 * (h (p ^ (r + 1)) [1] - h (p ^ r) [1]) +
        (h (p ^ (r + 1)) [2] - h (p ^ r) [2])) := by
  have hpPos := (Fact.out : p.Prime).pos
  rw [h_singleton_prime_pow_increment hpPos r 1, h_singleton_prime_pow_increment hpPos r 2]
  let N := p ^ (r + 1)
  change Div p (5 * (r + 1))
    (2 * ((N : ℚ) ^ 1 * reciprocalSum p 1 N) + (N : ℚ) ^ 2 * reciprocalSum p 2 N)
  have hN : Div p (r + 1) (N : ℚ) := by
    simpa only [N, Nat.cast_pow] using Div.prime_pow (p := p) (r + 1)
  have href := reciprocalSum_principal_reflection_div hp (Nat.succ_pos r)
    (k := N) (m := 1) (by simp [N])
  have hd := hN.mul href
  rw [show r + 1 + 4 * (r + 1) = 5 * (r + 1) by omega] at hd
  convert hd using 1
  ring

end HarmonicIncrements

/-! ### Ordinary prime-level harmonic sums -/

section PrimeHarmonic

open Finset

def J (p : ℕ) (w : List ℕ+) : ℚ := H 1 p w

theorem h_eq_pow_mul_J (p : ℕ) (w : List ℕ+) :
    h p w = (p : ℚ) ^ weight w * J p w := by
  have hl : harmonicList p p = (harmonicList 1 p).map (fun x => (p : ℚ) * x) := by
    simp only [harmonicList, List.map_map, Function.comp_def, Nat.cast_one, div_eq_mul_inv, one_mul]
  unfold h J H
  rw [hl, Z_scale]

theorem Z_reverse (l : List ℚ) (w : List ℕ+) :
    Z l.reverse w.reverse = Z l w := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons a w => exact Z_eq_zero_of_length_lt _ _ (by simp)
  | cons x l ih =>
    cases w with
    | nil => cases l <;> simp [Z]
    | cons a w =>
      rw [List.reverse_cons, List.reverse_cons, Z_snoc, ← List.reverse_cons, ih, ih, Z]

theorem weight_reverse (w : List ℕ+) : weight w.reverse = weight w := by
  rw [weight, List.map_reverse, List.sum_reverse]
  rfl

private theorem prime_index_unit {p i : ℕ} (hi : 0 < i) (hip : i < p) : ¬ p ∣ i :=
  fun h => (not_le_of_gt hip) (Nat.le_of_dvd hi h)

variable {p : ℕ} [Fact p.Prime]

theorem H_one_div_zero_of_le {c : ℕ} (hc : c ≤ p) (w : List ℕ+) :
    Div p 0 (H 1 c w) := by
  unfold H
  have h : ∀ x ∈ harmonicList 1 c, Div p 0 x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hil := List.mem_range.mp hi
    have hu := prime_index_unit (p := p) (i := i + 1) (by omega) (by omega)
    simpa only [Nat.cast_one, one_div, pow_one] using zz08 1 hu
  simpa only [zero_mul] using Z_div _ w h

theorem J_div_zero (w : List ℕ+) : Div p 0 (J p w) :=
  H_one_div_zero_of_le le_rfl w

omit [Fact p.Prime] in
theorem J_singleton (a : ℕ+) : J p [a] = reciprocalSum p (a : ℕ) p := by
  have hfilter : (range p).filter (fun i => ¬ p ∣ i) = Ico 1 p := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hi, hu⟩
      exact ⟨Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero _)), hi⟩
    · rintro ⟨hi, hip⟩
      exact ⟨hip, prime_index_unit hi hip⟩
  rw [J, H_singleton_sum, reciprocalSum, hfilter]
  simp only [Nat.cast_one, one_div]

private theorem prime_reciprocal_reflection {i : ℕ} (hi : 0 < i) (hip : i < p) :
    Div p 0 ((p - i : ℕ) : ℚ)⁻¹ ∧ Div p 0 (-(i : ℚ)⁻¹) ∧
      Div p 1 ((((p - i : ℕ) : ℚ)⁻¹) - (-(i : ℚ)⁻¹)) := by
  have hu := prime_index_unit hi hip
  have hr := prime_index_unit (p := p) (i := p - i) (by omega) (by omega)
  have huInt : ¬ (p : ℤ) ∣ -(i : ℤ) := by
    rw [dvd_neg]
    exact_mod_cast hu
  have hrInt : ¬ (p : ℤ) ∣ ((p - i : ℕ) : ℤ) := by exact_mod_cast hr
  have hd : Div p 1 ((((p - i : ℕ) : ℤ) : ℚ) - ((-(i : ℤ) : ℤ) : ℚ)) := by
    rw [Int.cast_natCast, Int.cast_neg, Int.cast_natCast, Nat.cast_sub hip.le, sub_neg_eq_add,
      sub_add_cancel]
    simpa only [pow_one] using Div.prime_pow (p := p) 1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one] using zz08 1 hr
  · simpa only [pow_one] using (zz08 1 hu).neg
  · simpa only [Int.cast_natCast, Int.cast_neg, inv_neg] using Div.inv_int_sub_inv_int hrInt huInt hd

private theorem prime_harmonicList_reflection :
    List.Forall₂ (fun x y => Div p 0 x ∧ Div p 0 y ∧ Div p 1 (x - y))
      (harmonicList 1 p).reverse ((harmonicList 1 p).map (fun x => (-1 : ℚ) * x)) := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j hj _
  have hj' : j < p - 1 := by simpa only [List.length_reverse, harmonicList_length] using hj
  simp only [List.get_eq_getElem, List.getElem_reverse, harmonicList, List.getElem_map,
    List.getElem_range, List.length_map, List.length_range, Nat.cast_one,
    one_div, neg_one_mul]
  rw [show p - 1 - 1 - j + 1 = p - (j + 1) by omega]
  exact prime_reciprocal_reflection (by omega) (by omega)

theorem J_reflection (w : List ℕ+) :
    Div p 1 (J p w - (-1 : ℚ) ^ weight w * J p w.reverse) := by
  have h := Z_congr w.reverse (prime_harmonicList_reflection (p := p))
  rw [Z_reverse, Z_scale, weight_reverse] at h
  exact h

theorem J_one_div_two (hp : 7 ≤ p) : Div p 2 (J p [1]) := by
  rw [J_singleton]
  exact reciprocalSum_one_reflection_div hp (e := 1) (m := 1) (by decide) (by simp)

theorem J_two_div_one (hp : 7 ≤ p) : Div p 1 (J p [2]) := by
  rw [J_singleton]
  change Div p 1 (reciprocalSum p 2 p)
  simpa only [pow_one] using
    zz02 hp (e := 1) (j := 2) (by decide) (by decide) (by decide)

theorem J_three_div_two (hp : 7 ≤ p) : Div p 2 (J p [3]) := by
  rw [J_singleton]
  exact zz05 hp (e := 1) (m := 1) (by decide) (by simp)

theorem J_four_div_one (hp : 7 ≤ p) : Div p 1 (J p [4]) := by
  rw [J_singleton]
  change Div p 1 (reciprocalSum p 4 p)
  simpa only [pow_one] using
    zz02 hp (e := 1) (j := 4) (by decide) (by decide) (by decide)

theorem J_two_two_div_one (hp : 7 ≤ p) : Div p 1 (J p [2, 2]) := by
  have h : J p [2] ^ 2 = 2 * J p [2, 2] + J p [4] :=
    Z_two_sq (harmonicList 1 p)
  apply div_of_two_mul hp
  have hd := ((J_two_div_one hp).pow 2 |>.mono (by decide)).sub (J_four_div_one hp)
  simpa only [h, add_sub_assoc, sub_self, add_zero] using hd

private theorem J_one_three_sum_div_one (hp : 7 ≤ p) : Div p 1 (J p [1, 3] + J p [3, 1]) := by
  have h : J p [1] * J p [3] = J p [1, 3] + J p [3, 1] + J p [4] :=
    Z_one_mul_three (harmonicList 1 p)
  have hd := (((J_one_div_two hp).mul (J_three_div_two hp)).mono (by decide)).sub
    (J_four_div_one hp)
  simpa only [h, add_sub_assoc, sub_self, add_zero] using hd

theorem J_one_three_div_one (hp : 7 ≤ p) : Div p 1 (J p [1, 3]) := by
  have hdiff : Div p 1 (J p [1, 3] - J p [3, 1]) := by
    simpa only [show ([1, 3] : List ℕ+).reverse = [3, 1] by decide,
      show (-1 : ℚ) ^ weight [1, 3] = 1 by decide, one_mul] using J_reflection (p := p) [1, 3]
  apply div_of_two_mul hp
  have hd := (J_one_three_sum_div_one hp).add hdiff
  convert hd using 1
  ring

theorem J_three_one_div_one (hp : 7 ≤ p) : Div p 1 (J p [3, 1]) := by
  have hd := (J_one_three_sum_div_one hp).sub (J_one_three_div_one hp)
  rw [add_comm, add_sub_assoc, sub_self, add_zero] at hd
  exact hd

theorem J_one_one_one_div_two (hp : 7 ≤ p) : Div p 2 (J p [1, 1, 1]) := by
  have h3 : Div p 0 (3 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 3
  have h2 : Div p 0 (2 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 2
  have hc := ((J_one_div_two hp).pow 3).mono (show 2 ≤ 2 * 3 by decide)
  have hm := ((h3.mul (J_one_div_two hp)).mul (J_two_div_one hp)).mono (show 2 ≤ 0 + 2 + 1 by decide)
  have hl : Div p 2 (2 * J p [3]) := by simpa only [zero_add] using h2.mul (J_three_div_two hp)
  have h : 6 * J p [1, 1, 1] = J p [1] ^ 3 - 3 * J p [1] * J p [2] + 2 * J p [3] :=
    Z_one_one_one_cubic (harmonicList 1 p)
  have hd := (hc.sub hm).add hl
  rw [← h] at hd
  have hp6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp6Int : ¬ (p : ℤ) ∣ (6 : ℤ) := by exact_mod_cast hp6
  have hd' := (Div.div_int_iff (x := 6 * J p [1, 1, 1]) 6 hp6Int).2 hd
  rwa [Int.cast_ofNat, mul_comm, mul_div_cancel_right₀ _ (by norm_num)] at hd'

/-! ### Weight-four cancellation from the formal logarithm -/

open PowerSeries

theorem six_mul_J_one_one_two (k : ℕ) :
    6 * J k [1, 1, 2] =
      ∑ c ∈ Ico 1 k, coeff c (reciprocalLog ^ 3) / (c : ℚ) := by
  unfold J
  rw [show H 1 k [1, 1, 2] = H 1 k ([1, 1] ++ [2]) by rfl, H_snoc_sum, mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [coeff_reciprocalLog_cube (mem_Ico.mp hc).1]
  simp only [Nat.cast_one, show ((2 : ℕ+) : ℕ) = 2 by decide]
  ring

theorem coeff_reciprocalLog_cube_div_zero {c : ℕ} (hc : 0 < c) (hcp : c < p) :
    Div p 0 (coeff c (reciprocalLog ^ 3)) := by
  rw [coeff_reciprocalLog_cube hc, div_eq_mul_inv]
  have h6 : Div p 0 (6 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 6
  have hInv : Div p 0 (c : ℚ)⁻¹ := by
    simpa only [pow_one] using zz08 1 (prime_index_unit hc hcp)
  exact (h6.mul hInv).mul (H_one_div_zero_of_le hcp.le [1, 1])

theorem coeff_reciprocalLog_fourth_convolution (k : ℕ) :
    coeff k (reciprocalLog ^ 4) =
      ∑ c ∈ Ico 1 k, coeff c (reciprocalLog ^ 3) * coeff (k - c) reciprocalLog := by
  rw [show reciprocalLog ^ 4 = reciprocalLog ^ 3 * reciprocalLog by rw [pow_succ],
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_subset
  · intro c hc
    simp only [mem_Ico, mem_range] at *
    omega
  · intro c hc hout
    simp only [mem_Ico, mem_range] at *
    have hend : c = 0 ∨ c = k := by omega
    rcases hend with rfl | rfl
    · have hzero : coeff 0 (reciprocalLog ^ 3) = 0 := by
        rw [pow_succ, coeff_mul]
        simp [coeff_zero_reciprocalLog]
      rw [hzero, zero_mul]
    · rw [Nat.sub_self, coeff_zero_reciprocalLog, mul_zero]

private theorem six_mul_J_one_one_two_add_coeff_div :
    Div p 1 (6 * J p [1, 1, 2] + coeff p (reciprocalLog ^ 4)) := by
  rw [six_mul_J_one_one_two, coeff_reciprocalLog_fourth_convolution, ← sum_add_distrib]
  apply Div.sum
  intro c hc
  have hc0 := (mem_Ico.mp hc).1
  have hcp := (mem_Ico.mp hc).2
  have href : Div p 1 ((c : ℚ)⁻¹ + ((p - c : ℕ) : ℚ)⁻¹) := by
    have h := (prime_reciprocal_reflection hc0 hcp).2.2
    simpa only [sub_neg_eq_add, add_comm] using h
  have hd := (coeff_reciprocalLog_cube_div_zero hc0 hcp).mul href
  rw [coeff_reciprocalLog (Nat.sub_pos_of_lt hcp), one_div, div_eq_mul_inv, ← mul_add]
  exact hd

theorem coeff_reciprocalLog_fourth_prime_div_one (hp : 7 ≤ p) :
    Div p 1 (coeff p (reciprocalLog ^ 4)) := by
  have hquot : Div p 1 (J p [1, 1, 1] / (p : ℚ)) := by
    apply (Div.mul_prime_pow_iff 1).1
    simpa only [pow_one, mul_div_cancel₀ _ (primePos (p := p)).ne'] using J_one_one_one_div_two hp
  rw [coeff_reciprocalLog_fourth (Fact.out : p.Prime).pos]
  change Div p 1 (24 / (p : ℚ) * J p [1, 1, 1])
  have h24 : Div p 0 (24 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 24
  convert h24.mul hquot using 1
  ring

theorem J_one_one_two_div_one (hp : 7 ≤ p) : Div p 1 (J p [1, 1, 2]) := by
  have h := (six_mul_J_one_one_two_add_coeff_div (p := p)).sub
    (coeff_reciprocalLog_fourth_prime_div_one hp)
  rw [add_sub_assoc, sub_self, add_zero] at h
  have hp6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp6Int : ¬ (p : ℤ) ∣ (6 : ℤ) := by exact_mod_cast hp6
  have hd := (Div.div_int_iff (x := 6 * J p [1, 1, 2]) 6 hp6Int).2 h
  rwa [Int.cast_ofNat, mul_comm, mul_div_cancel_right₀ _ (by norm_num)] at hd

/-! ### All weight-four words -/

theorem J_two_one_one_div_one (hp : 7 ≤ p) : Div p 1 (J p [2, 1, 1]) := by
  have hr : Div p 1 (J p [2, 1, 1] - J p [1, 1, 2]) := by
    simpa only [show ([2, 1, 1] : List ℕ+).reverse = [1, 1, 2] by decide,
      show (-1 : ℚ) ^ weight [2, 1, 1] = 1 by decide, one_mul] using
      J_reflection (p := p) [2, 1, 1]
  simpa only [sub_add_cancel] using hr.add (J_one_one_two_div_one hp)

theorem J_one_two_one_div_one (hp : 7 ≤ p) : Div p 1 (J p [1, 2, 1]) := by
  have h : J p [1] * J p [1, 2] =
      2 * J p [1, 1, 2] + J p [1, 2, 1] + J p [2, 2] + J p [1, 3] :=
    Z_one_mul_one_two (harmonicList 1 p)
  have hprod := ((J_one_div_two hp).mul (J_div_zero [1, 2])).mono (show 1 ≤ 2 + 0 by decide)
  have h112 := (J_one_one_two_div_one hp).add (J_one_one_two_div_one hp)
  have hd := ((hprod.sub h112).sub (J_two_two_div_one hp)).sub (J_one_three_div_one hp)
  rw [h] at hd
  convert hd using 1
  ring

theorem J_one_one_one_one_div_one (hp : 7 ≤ p) : Div p 1 (J p [1, 1, 1, 1]) := by
  have h : J p [1] * J p [1, 1, 1] =
      4 * J p [1, 1, 1, 1] + J p [2, 1, 1] + J p [1, 2, 1] + J p [1, 1, 2] :=
    Z_one_mul_one_one_one (harmonicList 1 p)
  have hprod := ((J_one_div_two hp).mul (J_one_one_one_div_two hp)).mono (show 1 ≤ 2 + 2 by decide)
  have hd : Div p 1 (4 * J p [1, 1, 1, 1]) := by
    have hd := ((hprod.sub (J_two_one_one_div_one hp)).sub (J_one_two_one_div_one hp)).sub
      (J_one_one_two_div_one hp)
    rw [h] at hd
    convert hd using 1
    ring
  apply div_of_two_mul hp
  apply div_of_two_mul hp
  convert hd using 1
  ring

private theorem weight_cons (a : ℕ+) (w : List ℕ+) : weight (a :: w) = (a : ℕ) + weight w :=
  rfl

theorem word_eq_of_weight_four {w : List ℕ+} (hw : weight w = 4) :
    w = [4] ∨ w = [1, 3] ∨ w = [2, 2] ∨ w = [3, 1] ∨
    w = [1, 1, 2] ∨ w = [1, 2, 1] ∨ w = [2, 1, 1] ∨ w = [1, 1, 1, 1] := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have ha := a.pos
    cases w with
    | nil =>
      have ha4 : a = 4 := Subtype.ext (show (a : ℕ) = 4 from hw)
      simp [ha4]
    | cons b w =>
      have hb := b.pos
      cases w with
      | nil =>
        simp only [weight_cons, show weight [] = 0 by rfl, Nat.add_zero] at hw
        have hs : ((a : ℕ) = 1 ∧ (b : ℕ) = 3) ∨ ((a : ℕ) = 2 ∧ (b : ℕ) = 2) ∨
            ((a : ℕ) = 3 ∧ (b : ℕ) = 1) := by omega
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [show a = 1 from Subtype.ext h₁, show b = 3 from Subtype.ext h₂]
        · simp [show a = 2 from Subtype.ext h₁, show b = 2 from Subtype.ext h₂]
        · simp [show a = 3 from Subtype.ext h₁, show b = 1 from Subtype.ext h₂]
      | cons c w =>
        have hc := c.pos
        cases w with
        | nil =>
          simp only [weight_cons, show weight [] = 0 by rfl, Nat.add_zero] at hw
          have hs : ((a : ℕ) = 1 ∧ (b : ℕ) = 1 ∧ (c : ℕ) = 2) ∨
              ((a : ℕ) = 1 ∧ (b : ℕ) = 2 ∧ (c : ℕ) = 1) ∨
              ((a : ℕ) = 2 ∧ (b : ℕ) = 1 ∧ (c : ℕ) = 1) := by omega
          rcases hs with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
          · simp [show a = 1 from Subtype.ext h₁, show b = 1 from Subtype.ext h₂,
              show c = 2 from Subtype.ext h₃]
          · simp [show a = 1 from Subtype.ext h₁, show b = 2 from Subtype.ext h₂,
              show c = 1 from Subtype.ext h₃]
          · simp [show a = 2 from Subtype.ext h₁, show b = 1 from Subtype.ext h₂,
              show c = 1 from Subtype.ext h₃]
        | cons d w =>
          have hd := d.pos
          have hw0 : w = [] := by
            by_contra hne
            have hpos := weight_pos hne
            simp only [weight_cons] at hw
            omega
          subst w
          simp only [weight_cons, show weight [] = 0 by rfl, Nat.add_zero] at hw
          have ha₁ : a = 1 := Subtype.ext (show (a : ℕ) = 1 by omega)
          have hb₁ : b = 1 := Subtype.ext (show (b : ℕ) = 1 by omega)
          have hc₁ : c = 1 := Subtype.ext (show (c : ℕ) = 1 by omega)
          have hd₁ : d = 1 := Subtype.ext (show (d : ℕ) = 1 by omega)
          simp [ha₁, hb₁, hc₁, hd₁]

theorem J_weight_four_div_one (hp : 7 ≤ p) {w : List ℕ+} (hw : weight w = 4) :
    Div p 1 (J p w) := by
  rcases word_eq_of_weight_four hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact J_four_div_one hp
  · exact J_one_three_div_one hp
  · exact J_two_two_div_one hp
  · exact J_three_one_div_one hp
  · exact J_one_one_two_div_one hp
  · exact J_one_two_one_div_one hp
  · exact J_two_one_one_div_one hp
  · exact J_one_one_one_one_div_one hp

theorem h_prime_div_five_of_weight_ge_four (hp : 7 ≤ p) {w : List ℕ+}
    (hw : 4 ≤ weight w) : Div p 5 (h p w) := by
  by_cases h4 : weight w = 4
  · rw [h_eq_pow_mul_J, h4]
    exact (Div.prime_pow (p := p) 4).mul (J_weight_four_div_one hp h4)
  · simpa only [pow_one] using (h_prime_pow_div (p := p) 1 w).mono (show 5 ≤ weight w by omega)

end PrimeHarmonic

/-! ### Alternating-binomial harmonic identity -/

section AlternatingBinomial

open Finset

theorem alternating_binomial_reciprocal_sum (n : ℕ) :
    (∑ j ∈ range n, (-1 : ℚ) ^ j * (n.choose (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ)) =
      ∑ j ∈ range n, 1 / ((j + 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsign :
        (∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ)) = 1 := by
      have h := add_pow (-1 : ℚ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
      rw [sum_range_succ'] at h
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ,
        mul_neg_one, neg_mul, sum_neg_distrib] at h
      linear_combination h
    have hpad :
        (∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (n.choose (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ)) =
          ∑ j ∈ range n, (-1 : ℚ) ^ j * (n.choose (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ) := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    have hstep (j : ℕ) :
        (-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ) =
          (-1 : ℚ) ^ j * (n.choose (j + 1) : ℚ) / ((j + 1 : ℕ) : ℚ) +
            ((-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ)) / ((n + 1 : ℕ) : ℚ) := by
      have hc : ((n + 1 : ℕ) : ℚ) * (n.choose j : ℚ) =
          ((n + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n j
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd : (n.choose j : ℚ) / ((j + 1 : ℕ) : ℚ) =
          ((n + 1).choose (j + 1) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
        apply (div_eq_div_iff hj hn).2
        simpa only [mul_comm] using hc
      simp only [mul_div_assoc]
      rw [← hd, Nat.choose_succ_succ, Nat.cast_add]
      ring
    simp_rw [hstep, sum_add_distrib, ← sum_div, hpad, ih, hsign]
    rw [sum_range_succ]

private theorem alternating_binomial_reciprocal_interior {n : ℕ} (hn : Odd n) :
    (∑ k ∈ Ico 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) / (k : ℚ)) =
      ∑ k ∈ Ico 1 n, 1 / (k : ℚ) := by
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    simp at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have h := alternating_binomial_reciprocal_sum (m + 1)
  have hs : (-1 : ℚ) ^ m = 1 := by
    have hs : (-1 : ℚ) ^ (m + 1) = -1 := hn.neg_one_pow
    simpa only [pow_succ, mul_neg_one, neg_inj] using hs
  rw [sum_range_succ, sum_range_succ, Nat.choose_self, Nat.cast_one, hs, mul_one,
    add_right_cancel_iff] at h
  simpa only [sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm 1,
    Nat.add_sub_cancel_right, Nat.succ_sub_one] using h

private theorem signed_choose_eq_harmonic_prod (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) =
      ((n : ℚ) / (k : ℚ)) * ((harmonicList n k).map (fun x => 1 - x)).prod := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp [harmonicList]
    have hkpos := Nat.pos_of_ne_zero hk0
    have hkle : k ≤ n := by omega
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    have hs : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hchoose :
        (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
      apply (eq_div_iff hs).2
      have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_sub hkle] using h
    have hsign : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel hkpos]
    simp only [Nat.add_sub_cancel]
    rw [harmonicList_succ n k hkpos, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hchoose, hsign]
    calc
      _ = ((-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ)) *
          (-((n : ℚ) - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)) := by ring
      _ = _ := by rw [ih hkpos hkle]; field_simp; ring

private theorem prod_one_sub_eq_sum_Z (l : List ℚ) (L : ℕ) (hL : l.length < L) :
    (l.map (fun x => 1 - x)).prod =
      ∑ j ∈ range L, (-1 : ℚ) ^ j * Z l (List.replicate j 1) := by
  induction l generalizing L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [sum_eq_single 0]
    · simp [Z]
    · intro j _ hj
      rw [Z_eq_zero_of_length_lt _ _ (by simpa using Nat.pos_of_ne_zero hj), mul_zero]
    · intro h
      exact (h (mem_range.mpr hL)).elim
  | cons x l ih =>
    cases L with
    | zero => omega
    | succ L =>
      have hl : l.length < L := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hL
      have hz : Z l (List.replicate L 1) = 0 :=
        Z_eq_zero_of_length_lt _ _ (by simpa only [List.length_replicate] using hl)
      have hshift :
          (∑ j ∈ range L, (-1 : ℚ) ^ (j + 1) * Z l (List.replicate (j + 1) 1)) =
            (∑ j ∈ range L, (-1 : ℚ) ^ j * Z l (List.replicate j 1)) - 1 := by
        have h : (∑ j ∈ range (L + 1), (-1 : ℚ) ^ j * Z l (List.replicate j 1)) =
            ∑ j ∈ range L, (-1 : ℚ) ^ j * Z l (List.replicate j 1) := by
          rw [sum_range_succ, hz, mul_zero, add_zero]
        rw [sum_range_succ'] at h
        simp only [pow_zero, List.replicate_zero, Z, one_mul] at h
        linear_combination h
      have hterm (j : ℕ) :
          (-1 : ℚ) ^ (j + 1) * Z (x :: l) (List.replicate (j + 1) 1) =
            (-1 : ℚ) ^ (j + 1) * Z l (List.replicate (j + 1) 1) -
              x * ((-1 : ℚ) ^ j * Z l (List.replicate j 1)) := by
        rw [List.replicate_succ, Z, PNat.one_coe, pow_one, pow_succ]
        ring
      rw [List.map_cons, List.prod_cons, sum_range_succ']
      simp only [pow_zero, List.replicate_zero, Z, one_mul]
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, hshift, ← ih L hl]
      ring

theorem h_one_eq_alternating_harmonic_sum {n L : ℕ} (hn : Odd n) (hL : n - 1 ≤ L) :
    h n [1] = ∑ j ∈ range L, (-1 : ℚ) ^ j * h n (List.replicate j 1 ++ [2]) := by
  calc
    h n [1] = (n : ℚ) * ∑ k ∈ Ico 1 n, 1 / (k : ℚ) := by
      rw [h_singleton_sum, mul_sum]
      simp only [PNat.one_coe, pow_one, mul_one_div]
    _ = ∑ k ∈ Ico 1 n, (n : ℚ) * ((-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) / (k : ℚ)) := by
      rw [← alternating_binomial_reciprocal_interior hn, mul_sum]
    _ = ∑ k ∈ Ico 1 n, ((n : ℚ) / (k : ℚ)) ^ 2 *
        ∑ j ∈ range L, (-1 : ℚ) ^ j * H n k (List.replicate j 1) := by
      apply sum_congr rfl
      intro k hk
      have ⟨hk0, hkn⟩ := mem_Ico.mp hk
      rw [signed_choose_eq_harmonic_prod n k hk0 hkn.le,
        prod_one_sub_eq_sum_Z _ L (by rw [harmonicList_length]; omega)]
      unfold H
      ring
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [h, H_snoc_sum, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [show ((2 : ℕ+) : ℕ) = 2 by decide]
      ring

theorem h_one_relation_eq_high_weight_sum {n L : ℕ} (hn : Odd n) (hL : n ≤ L) :
    h n [1] + h n [1, 2] - h n [2] =
      ∑ j ∈ range L, (-1 : ℚ) ^ (j + 2) * h n (List.replicate (j + 2) 1 ++ [2]) := by
  have hexp := h_one_eq_alternating_harmonic_sum (L := (L + 1) + 1) hn (by omega)
  rw [sum_range_succ', sum_range_succ'] at hexp
  simp only [Nat.zero_add, pow_zero, one_mul, pow_one, neg_one_mul, List.replicate_zero,
    List.nil_append, List.replicate_succ, List.cons_append] at hexp
  change h n [1] =
    (∑ j ∈ range L, (-1 : ℚ) ^ (j + 2) * h n (List.replicate (j + 2) 1 ++ [2])) +
      -(h n [1, 2]) + h n [2] at hexp
  linear_combination hexp

theorem weight_replicate_one_append_two (j : ℕ) :
    weight (List.replicate j 1 ++ [2]) = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, weight_cons, PNat.one_coe, ih]
    omega

/-- Evaluate a finite signed list of words at the normalised harmonic sums. -/
def evalHarmonicWitness (n : ℕ) (T : SignedWitness) : ℚ :=
  (T.map fun (c, w) => (c : ℚ) * h n w).sum

end AlternatingBinomial

/-! ### Prime-level mixed harmonic normalisation -/

section PrimeMixedHarmonic

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem h_prime_one_relation_div_five (hp : 7 ≤ p) :
    Div p 5 (h p [1] + h p [1, 2] - h p [2]) := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [h_one_relation_eq_high_weight_sum ho (L := p) le_rfl]
  apply Div.sum
  intro j _
  have hsign := ((Div.one (p := p)).neg).pow (j + 2)
  have hj := h_prime_div_five_of_weight_ge_four (p := p) hp
    (w := List.replicate (j + 2) 1 ++ [2]) (by rw [weight_replicate_one_append_two]; omega)
  simpa only [zero_mul, zero_add] using hsign.mul hj

theorem h_prime_mixed_div_five (hp : 7 ≤ p) :
    Div p 5 (2 * h p [1, 2] - 3 * h p [2]) := by
  have hpaired : Div p 5 (2 * h p [1] + h p [2]) := by
    simpa only [Nat.zero_add, pow_one, pow_zero, h_one [1] (by decide), h_one [2] (by decide),
      sub_zero, mul_one] using h_one_two_prime_pow_increment_div hp 0
  have hrel := h_prime_one_relation_div_five hp
  have hd := (hrel.add hrel).sub hpaired
  convert hd using 1
  ring

theorem J_one_two_normalized (hp : 7 ≤ p) :
    Div p 2 (J p [1, 2] - 3 * eta p / 2) := by
  have heta : eta p = J p [2] / (p : ℚ) :=
    congrArg (fun x : ℚ => x / (p : ℚ)) (J_singleton (p := p) 2).symm
  have hd := h_prime_mixed_div_five hp
  rw [h_eq_pow_mul_J p [1, 2], h_eq_pow_mul_J p [2]] at hd
  have hp0 : (p : ℚ) ≠ 0 := (primePos (p := p)).ne'
  apply div_of_two_mul hp
  apply (Div.mul_prime_pow_iff 3).1
  rw [heta]
  change Div p 5 ((p : ℚ) ^ 3 * (2 * (J p [1, 2] - 3 * (J p [2] / (p : ℚ)) / 2)))
  change Div p 5 (2 * ((p : ℚ) ^ 3 * J p [1, 2]) - 3 * ((p : ℚ) ^ 2 * J p [2])) at hd
  convert hd using 1
  field_simp

end PrimeMixedHarmonic

/-! ### Matrix filtration and forward recursion -/

section MatrixTransfer

open Finset

theorem segment_length_of_le (s : List ℕ+) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.length) :
    (segment s i j).length = j - i := by
  simp only [segment, List.length_take, List.length_drop]
  exact min_eq_left (by omega)

theorem segment_weight_pos (s : List ℕ+) {i j : ℕ} (hij : i < j) (hj : j ≤ s.length) :
    0 < weight (segment s i j) := by
  apply weight_pos
  intro h
  have hl := segment_length_of_le s hij.le hj
  rw [h, List.length_nil] at hl
  omega

def wordEntries (s : List ℕ+) (g : List ℕ+ → ℚ) : WordMatrix s :=
  fun i j => if i.val ≤ j.val then g (segment s i.val j.val) else 0

theorem phi_append (s : List ℕ+) (l l' : List ℚ) :
    phi s (l ++ l') = phi s l * phi s l' := by
  simp only [phi, List.map_append, List.prod_append]

theorem Fil.one {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime] :
    Fil p 0 (1 : Matrix ι ι ℚ) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using (Div.one (p := p))
  · rw [Matrix.one_apply_ne hij]
    exact Div.zero

theorem Fil.zero {ι : Type*} {p e : ℕ} : Fil p e (0 : Matrix ι ι ℚ) :=
  fun _ _ => Div.zero

theorem Fil.sum {ι α : Type*} {p e : ℕ} [Fact p.Prime]
    {s : Finset α} {A : α → Matrix ι ι ℚ} (hA : ∀ a ∈ s, Fil p e (A a)) :
    Fil p e (∑ a ∈ s, A a) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Div.sum (fun a ha => hA a ha i j)

theorem phi_fil_zero {p : ℕ} [Fact p.Prime] (s : List ℕ+) (l : List ℚ)
    (hl : ∀ x ∈ l, Div p 0 x) : Fil p 0 (phi s l) := by
  intro i j
  rw [phi_apply]
  split
  · simpa only [zero_mul] using Z_div l (segment s i.val j.val) hl
  · exact Div.zero

theorem phi_sub_one_fil_one {p : ℕ} [Fact p.Prime] (s : List ℕ+) (l : List ℚ)
    (hl : ∀ x ∈ l, Div p 1 x) : Fil p 1 (phi s l - 1) := by
  intro i j
  rw [Matrix.sub_apply, phi_apply]
  by_cases h : i = j
  · subst j
    simp only [le_refl, if_true, segment_self, Z, Matrix.one_apply_eq, sub_self]
    exact Div.zero
  · rw [Matrix.one_apply_ne h, sub_zero]
    split
    next hij =>
      have hlt : i.val < j.val := lt_of_le_of_ne hij (fun he => h (Fin.ext he))
      have hw := segment_weight_pos s hlt (Nat.le_of_lt_succ j.isLt)
      exact (Z_div l (segment s i.val j.val) hl).mono (by omega)
    next => exact Div.zero

section Forward
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered separator product after processing k separators. -/
def separatorPrefix (F : ℕ → Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 0 => 1
  | k + 1 => separatorPrefix F k * F k

/-- Interleaved product starting with the initial unit block. -/
def interleavedPrefix (F B : ℕ → Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 0 => B 0
  | k + 1 => interleavedPrefix F B k * F k * B (k + 1)

/-- Propagate the initial defect and add the new defect at each separator. -/
def forwardCorrection (F D : ℕ → Matrix ι ι ℚ) (E : Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 0 => E
  | k + 1 => forwardCorrection F D E k * F k + separatorPrefix F k * D k

theorem forward_defect_recursion {p a b K : ℕ} [Fact p.Prime]
    (F B G : ℕ → Matrix ι ι ℚ)
    (hF : ∀ k < K, Fil p 0 (F k))
    (hB : ∀ k < K, Fil p b (B (k + 1) - 1))
    (hE : Fil p a (B 0 - G 1))
    (hD : ∀ k < K, Fil p a (G (k + 1) * F k * B (k + 1) - F k * G (k + 2))) :
    Fil p (a + b)
      (interleavedPrefix F B K - separatorPrefix F K * G (K + 1) -
        forwardCorrection F (fun k => G (k + 1) * F k * B (k + 1) - F k * G (k + 2))
          (B 0 - G 1) K) := by
  let D := fun k => G (k + 1) * F k * B (k + 1) - F k * G (k + 2)
  let E := B 0 - G 1
  have hL : ∀ k ≤ K, Fil p 0 (separatorPrefix F k) := by
    intro k
    induction k with
    | zero => intro _; exact Fil.one
    | succ k ih =>
      intro hk
      simpa only [separatorPrefix, zero_add] using (ih (by omega)).mul (hF k (by omega))
  have hC : ∀ k ≤ K, Fil p a (forwardCorrection F D E k) := by
    intro k
    induction k with
    | zero => intro _; exact hE
    | succ k ih =>
      intro hk
      have hl : Fil p a (separatorPrefix F k * D k) := by
        simpa only [zero_add] using (hL k (by omega)).mul (hD k (by omega))
      have hr : Fil p a (forwardCorrection F D E k * F k) := by
        simpa only [add_zero] using (ih (by omega)).mul (hF k (by omega))
      exact hr.add hl
  have hrec : ∀ k ≤ K, Fil p (a + b)
      (interleavedPrefix F B k - separatorPrefix F k * G (k + 1) -
        forwardCorrection F D E k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [interleavedPrefix, separatorPrefix, forwardCorrection, E, one_mul, sub_self]
        using (Fil.zero (ι := ι) (p := p) (e := a + b))
    | succ k ih =>
      intro hk
      let Δ := interleavedPrefix F B k - separatorPrefix F k * G (k + 1)
      let T := forwardCorrection F D E k
      have he : Fil p (a + b) (Δ - T) := ih (by omega)
      have hd : Fil p a Δ := by
        have hh := (he.mono (Nat.le_add_right a b)).add (hC k (by omega))
        simpa only [sub_add_cancel, T, Δ] using hh
      have h₁ : Fil p (a + b) ((Δ - T) * F k) := by
        simpa only [add_zero] using he.mul (hF k (by omega))
      have h₂ : Fil p (a + b) (Δ * F k * (B (k + 1) - 1)) := by
        simpa only [add_zero] using (hd.mul (hF k (by omega))).mul (hB k (by omega))
      have heq : interleavedPrefix F B (k + 1) -
          separatorPrefix F (k + 1) * G ((k + 1) + 1) - forwardCorrection F D E (k + 1) =
          (Δ - T) * F k + Δ * F k * (B (k + 1) - 1) := by
        simp only [interleavedPrefix, separatorPrefix, forwardCorrection, Δ, T, D]
        noncomm_ring
      rw [heq]
      exact h₁.add h₂
  exact hrec K le_rfl

end Forward

end MatrixTransfer

/-! ### Concrete unit blocks and separator products -/

section UnitBlocks

open Finset

def shiftedBlockList (n p m : ℕ) : List ℚ :=
  (List.range (p - 1)).map fun a => (n : ℚ) / ((p * m + a + 1 : ℕ) : ℚ)

def unitBlock (p m : ℕ) : List ℚ := shiftedBlockList 1 p m

def cumulativeUnitList (p : ℕ) : ℕ → List ℚ
  | 0 => []
  | m + 1 => cumulativeUnitList p m ++ unitBlock p m

def unitBlockSum (p m : ℕ) (w : List ℕ+) : ℚ := Z (unitBlock p m) w

def cumulativeUnitSum (p m : ℕ) (w : List ℕ+) : ℚ := Z (cumulativeUnitList p m) w

theorem shiftedBlockList_eq_scale (n p m : ℕ) :
    shiftedBlockList n p m = (unitBlock p m).map (fun x => (n : ℚ) * x) := by
  simp only [unitBlock, shiftedBlockList, List.map_map, Function.comp_def, Nat.cast_one,
    div_eq_mul_inv, one_mul]

private theorem harmonicList_add_tail (n k b : ℕ) (hk : 0 < k) :
    harmonicList n (k + b) = harmonicList n k ++
      (List.range b).map (fun j => (n : ℚ) / ((k + j : ℕ) : ℚ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show k + (b + 1) = (k + b) + 1 by omega, harmonicList_succ n (k + b) (by omega),
      ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

theorem harmonicList_block_succ (n p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    harmonicList n (p * (k + 1)) =
      harmonicList n (p * k) ++ [(n : ℚ) / ((p * k : ℕ) : ℚ)] ++ shiftedBlockList n p k := by
  rw [show p * (k + 1) = (p * k + 1) + (p - 1) by rw [Nat.mul_succ]; omega,
    harmonicList_add_tail n (p * k + 1) (p - 1) (by omega),
    harmonicList_succ n (p * k) (Nat.mul_pos hp hk)]
  congr 1
  unfold shiftedBlockList
  apply List.map_congr_left
  intro a _
  rw [show p * k + 1 + a = p * k + a + 1 by omega]

theorem interleavedPrefix_eq_phi (s : List ℕ+) (n p K : ℕ) (hp : 0 < p) :
    interleavedPrefix
        (fun k => 1 + step s ((n : ℚ) / ((p * (k + 1) : ℕ) : ℚ)))
        (fun k => phi s (shiftedBlockList n p k)) K =
      phi s (harmonicList n (p * (K + 1))) := by
  induction K with
  | zero => simp [interleavedPrefix, shiftedBlockList, harmonicList]
  | succ K ih =>
    rw [interleavedPrefix, ih, harmonicList_block_succ n p (K + 1) hp (by omega),
      phi_append, phi_append]
    simp [phi]

theorem separatorPrefix_eq_phi (s : List ℕ+) (M K : ℕ) :
    separatorPrefix (fun k => 1 + step s ((M : ℚ) / ((k + 1 : ℕ) : ℚ))) K =
      phi s (harmonicList M (K + 1)) := by
  induction K with
  | zero => simp [separatorPrefix, harmonicList, phi]
  | succ K ih =>
    rw [separatorPrefix, ih, harmonicList_succ M (K + 1) (by omega), phi_append]
    simp [phi]

theorem cumulative_block_matrix_succ (s : List ℕ+) (n p m : ℕ) :
    phi s ((cumulativeUnitList p (m + 1)).map (fun x => (n : ℚ) * x)) =
      phi s ((cumulativeUnitList p m).map (fun x => (n : ℚ) * x)) *
        phi s (shiftedBlockList n p m) := by
  rw [cumulativeUnitList, List.map_append, phi_append, shiftedBlockList_eq_scale]

theorem scaled_phi_entry (s : List ℕ+) (n : ℕ) (l : List ℚ) (i j : Vertex s)
    (hij : i.val ≤ j.val) :
    phi s (l.map (fun x => (n : ℚ) * x)) i j =
      (n : ℚ) ^ weight (segment s i.val j.val) * Z l (segment s i.val j.val) := by
  rw [phi_apply, if_pos hij, Z_scale]

private theorem Z_singleton_eq_list_sum (l : List ℚ) (a : ℕ+) :
    Z l [a] = (l.map fun x => x ^ (a : ℕ)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [Z, List.map_cons, List.sum_cons, mul_one, ih, add_comm]

private theorem sum_list_range_rat (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem unitBlockSum_singleton (p m : ℕ) (a : ℕ+) :
    unitBlockSum p m [a] =
      ∑ i ∈ Ico 1 p, (((p * m + i : ℕ) : ℚ)⁻¹) ^ (a : ℕ) := by
  rw [unitBlockSum, Z_singleton_eq_list_sum, unitBlock, shiftedBlockList,
    List.map_map, sum_list_range_rat, sum_Ico_eq_sum_range]
  simp only [Function.comp_def, Nat.cast_one, one_div, Nat.add_assoc, Nat.add_comm 1]

variable {p : ℕ}

theorem unitBlockSum_singleton_filtered (m : ℕ) (a : ℕ+) :
    unitBlockSum p m [a] =
      ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), (((m * p + i : ℕ) : ℚ)⁻¹) ^ (a : ℕ) := by
  rw [unitBlockSum_singleton, Nat.mul_comm p m]
  congr 1
  ext i
  simp only [mem_Ico, mem_filter, mem_range]
  constructor
  · intro ⟨hi, hip⟩
    exact ⟨hip, prime_index_unit hi hip⟩
  · intro ⟨hip, hi⟩
    exact ⟨Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero _)), hip⟩

theorem zz07 (m : ℕ) (a : ℕ+) :
    cumulativeUnitSum p m [a] = reciprocalSum p (a : ℕ) (p * m) := by
  rw [reciprocalSum, sum_filter_range_mul (dvd_refl p)]
  induction m with
  | zero => simp [cumulativeUnitSum, cumulativeUnitList, Z]
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← unitBlockSum_singleton_filtered m a]
    simp only [cumulativeUnitSum, cumulativeUnitList, unitBlockSum, Z_singleton_eq_list_sum,
      List.map_append, List.sum_append]

end UnitBlocks

/-! ### Local and cumulative unit-block estimates -/

section UnitBlockEstimates

variable {p : ℕ} [Fact p.Prime]

private theorem unitBlock_entries_integral (m : ℕ) :
    ∀ x ∈ unitBlock p m, Div p 0 x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have hal := List.mem_range.mp ha
  have hu := prime_index_unit (p := p) (i := a + 1) (by omega) (by omega)
  have hs : ¬ p ∣ p * m + (a + 1) :=
    fun h => hu ((Nat.dvd_add_iff_right (dvd_mul_right p m)).2 h)
  simpa only [Nat.cast_one, one_div, pow_one, Nat.add_assoc] using zz08 1 hs

theorem unitBlockSum_div_zero (m : ℕ) (w : List ℕ+) : Div p 0 (unitBlockSum p m w) := by
  simpa only [unitBlockSum, zero_mul] using Z_div _ w (unitBlock_entries_integral (p := p) m)

theorem zz09 (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (cumulativeUnitSum p m [1]) := by
  rw [zz07]
  exact reciprocalSum_one_reflection_div hp (e := 1) (m := m) (by decide) (by simp)

theorem cumulativeUnitSum_two_div_one (hp : 7 ≤ p) (m : ℕ) :
    Div p 1 (cumulativeUnitSum p m [2]) := by
  rw [zz07]
  exact reciprocalSum_div_of_eq_prime_pow_mul hp (e := 1) (j := 2) (m := m)
    (by decide) (by decide) (by decide) (by simp)

theorem cumulativeUnitSum_three_div_two (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (cumulativeUnitSum p m [3]) := by
  rw [zz07]
  exact zz05 hp (e := 1) (m := m) (by decide) (by simp)

private theorem cumulativeUnitSum_singleton_succ (p m : ℕ) (a : ℕ+) :
    cumulativeUnitSum p (m + 1) [a] = cumulativeUnitSum p m [a] + unitBlockSum p m [a] := by
  simp only [cumulativeUnitSum, cumulativeUnitList, unitBlockSum, Z_singleton_eq_list_sum,
    List.map_append, List.sum_append]

theorem unitBlockSum_one_div_two (hp : 7 ≤ p) (m : ℕ) : Div p 2 (unitBlockSum p m [1]) := by
  have hd := (zz09 hp (m + 1)).sub (zz09 hp m)
  rw [cumulativeUnitSum_singleton_succ, add_comm, add_sub_assoc, sub_self, add_zero] at hd
  exact hd

private theorem unitBlock_linear_relation (m : ℕ) :
    List.Forall₂ (fun a b => Div p 0 a ∧ Div p 0 b ∧
      Div p 2 (b - (a - ((p * m : ℕ) : ℚ) * a ^ 2))) (harmonicList 1 p) (unitBlock p m) := by
  apply List.forall₂_of_length_eq_of_get (by simp [unitBlock, shiftedBlockList, harmonicList_length])
  intro j hj _
  have hj' : j < p - 1 := by simpa only [harmonicList_length] using hj
  let t := p * m
  let i := j + 1
  have hiu := prime_index_unit (p := p) (i := i) (by dsimp [i]; omega) (by dsimp [i]; omega)
  have htu : p ∣ t := dvd_mul_right p m
  have hsu : ¬ p ∣ t + i := fun h => hiu ((Nat.dvd_add_iff_right htu).2 h)
  simp only [List.get_eq_getElem, unitBlock, shiftedBlockList, harmonicList, List.getElem_map,
    List.getElem_range, Nat.cast_one, one_div]
  change Div p 0 (i : ℚ)⁻¹ ∧ Div p 0 (((t + j + 1 : ℕ) : ℚ)⁻¹) ∧
    Div p 2 ((((t + j + 1 : ℕ) : ℚ)⁻¹) - ((i : ℚ)⁻¹ - (t : ℚ) * (i : ℚ)⁻¹ ^ 2))
  rw [Nat.add_assoc]
  have hi : Div p 0 (i : ℚ)⁻¹ := by simpa only [pow_one] using zz08 1 hiu
  have hs : Div p 0 ((t + i : ℕ) : ℚ)⁻¹ := by simpa only [pow_one] using zz08 1 hsu
  refine ⟨hi, hs, ?_⟩
  have ht : Div p 1 (t : ℚ) := endpoint_div (p := p) (e := 1) (m := m) (by simp [t])
  have hi0 : (i : ℚ) ≠ 0 := by dsimp [i]; positivity
  have hs0 : (t : ℚ) + (i : ℚ) ≠ 0 := by dsimp [i]; positivity
  have heq : (((t + i : ℕ) : ℚ)⁻¹) - ((i : ℚ)⁻¹ - (t : ℚ) * (i : ℚ)⁻¹ ^ 2) =
      (t : ℚ) ^ 2 * ((i : ℚ)⁻¹ ^ 2 * ((t + i : ℕ) : ℚ)⁻¹) := by
    rw [Nat.cast_add]
    field_simp
    ring
  rw [heq]
  simpa only [zero_mul, zero_add, add_zero] using (ht.pow 2).mul ((hi.pow 2).mul hs)

private theorem div_linear_shift_product {x a b c d a' b' : ℚ}
    (hx : Div p 1 x) (ha : Div p 0 a)
    (hc : Div p 0 c) (hd : Div p 0 d) (hb' : Div p 0 b')
    (hA : Div p 2 (a' - (a - x * c))) (hB : Div p 2 (b' - (b - x * d))) :
    Div p 2 (a' * b' - (a * b - x * (c * b + a * d))) := by
  have hx0 := hx.mono (by decide : 0 ≤ 1)
  have hA0 : Div p 0 (a - x * c) := ha.sub (hx0.mul hc)
  have h := div_mul_difference hA0 hb' hA hB
  have hr : Div p 2 (x ^ 2 * (c * d)) := by
    simpa only [add_zero] using (hx.pow 2).mul (hc.mul hd)
  convert h.add hr using 1
  ring

private theorem Z_linear_shift {x : ℚ} (hx : Div p 1 x) {l l' : List ℚ}
    (hl : List.Forall₂ (fun a b => Div p 0 a ∧ Div p 0 b ∧ Div p 2 (b - (a - x * a ^ 2))) l l') :
    Div p 2 (Z l' [2] - (Z l [2] - 2 * x * Z l [3])) ∧
    Div p 2 (Z l' [1, 2] - (Z l [1, 2] - x * (Z l [2, 2] + 2 * Z l [1, 3]))) := by
  have h2 : Div p 0 (2 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 2
  induction hl with
  | nil => simp only [Z, mul_zero, add_zero, sub_zero]; exact ⟨Div.zero, Div.zero⟩
  | @cons a b l l' hab hll ih =>
    obtain ⟨ha, hb, hA⟩ := hab
    have ha2 : Div p 0 (a ^ 2) := by simpa only [zero_mul] using ha.pow 2
    have hb2 : Div p 2 (b ^ 2 - (a ^ 2 - 2 * x * a ^ 3)) := by
      have h := div_linear_shift_product hx ha ha2 ha2 hb hA hA
      convert h using 1
      ring
    have hZ (w : List ℕ+) : Div p 0 (Z l w) := by
      have ht := (List.forall₂_and_left l l').1 (hll.imp (fun _ _ h => ⟨h.1, trivial⟩) :
        List.Forall₂ (fun z _ => Div p 0 z ∧ True) l l')
      simpa only [zero_mul] using Z_div l w ht.1
    have hZ' (w : List ℕ+) : Div p 0 (Z l' w) := by
      have ht := (List.forall₂_and_left l' l).1 (hll.flip.imp (fun _ _ h => ⟨h.2.1, trivial⟩) :
        List.Forall₂ (fun z _ => Div p 0 z ∧ True) l' l)
      simpa only [zero_mul] using Z_div l' w ht.1
    have hT : Div p 2 (Z l' [2] - (Z l [2] - x * (2 * Z l [3]))) := by
      convert ih.1 using 1
      ring
    have hprod := div_linear_shift_product hx ha ha2 (h2.mul (hZ [3])) (hZ' [2]) hA hT
    constructor
    · have h := ih.1.add hb2
      simp only [Z, mul_one, show ((2 : ℕ+) : ℕ) = 2 by decide, show ((3 : ℕ+) : ℕ) = 3 by decide]
      convert h using 1
      ring
    · have h := ih.2.add hprod
      simp only [Z, PNat.one_coe, pow_one, show ((2 : ℕ+) : ℕ) = 2 by decide]
      convert h using 1
      ring

theorem unitBlockSum_weight_four_div_one (hp : 7 ≤ p) (m : ℕ) {w : List ℕ+}
    (hw : weight w = 4) : Div p 1 (unitBlockSum p m w) := by
  have ht : Div p 1 ((p * m : ℕ) : ℚ) := endpoint_div (p := p) (e := 1) (m := m) (by simp)
  have hrel : List.Forall₂ (fun x y => Div p 0 x ∧ Div p 0 y ∧ Div p 1 (x - y))
      (unitBlock p m) (harmonicList 1 p) := by
    apply (unitBlock_linear_relation (p := p) m).flip.imp
    intro b a h
    obtain ⟨ha, hb, hd⟩ := h
    refine ⟨hb, ha, ?_⟩
    have hc : Div p 1 (((p * m : ℕ) : ℚ) * a ^ 2) := by
      simpa only [zero_mul, add_zero] using ht.mul (ha.pow 2)
    have hh := (hd.mono (by decide : 1 ≤ 2)).sub hc
    convert hh using 1
    ring
  have hd := (Z_congr w hrel).add (J_weight_four_div_one hp hw)
  change Div p 1 (unitBlockSum p m w - J p w + J p w) at hd
  simpa only [sub_add_cancel] using hd

theorem unitBlockSum_one_two_normalized (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (unitBlockSum p m [1, 2] - 3 * eta p / 2) := by
  have ht : Div p 1 ((p * m : ℕ) : ℚ) := endpoint_div (p := p) (e := 1) (m := m) (by simp)
  have h := (Z_linear_shift ht (unitBlock_linear_relation m)).2
  change Div p 2 (unitBlockSum p m [1, 2] - (J p [1, 2] -
    ((p * m : ℕ) : ℚ) * (J p [2, 2] + 2 * J p [1, 3]))) at h
  have hbr : Div p 1 (J p [2, 2] + 2 * J p [1, 3]) := by
    rw [two_mul]
    exact (J_two_two_div_one hp).add ((J_one_three_div_one hp).add (J_one_three_div_one hp))
  have hd := (h.sub (ht.mul hbr)).add (J_one_two_normalized hp)
  convert hd using 1
  ring

theorem word_eq_of_weight_three {w : List ℕ+} (hw : weight w = 3) :
    w = [3] ∨ w = [1, 2] ∨ w = [2, 1] ∨ w = [1, 1, 1] := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have ha := a.pos
    cases w with
    | nil =>
      have h : a = 3 := Subtype.ext (show (a : ℕ) = 3 from hw)
      simp [h]
    | cons b w =>
      have hb := b.pos
      cases w with
      | nil =>
        simp only [weight_cons, show weight [] = 0 by rfl, Nat.add_zero] at hw
        have h : ((a : ℕ) = 1 ∧ (b : ℕ) = 2) ∨ ((a : ℕ) = 2 ∧ (b : ℕ) = 1) := by omega
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [show a = 1 from Subtype.ext h₁, show b = 2 from Subtype.ext h₂]
        · simp [show a = 2 from Subtype.ext h₁, show b = 1 from Subtype.ext h₂]
      | cons c w =>
        have hc := c.pos
        have hw0 : w = [] := by
          by_contra hne
          have hpos := weight_pos hne
          simp only [weight_cons] at hw
          omega
        subst w
        simp only [weight_cons, show weight [] = 0 by rfl, Nat.add_zero] at hw
        have ha₁ : a = 1 := Subtype.ext (show (a : ℕ) = 1 by omega)
        have hb₁ : b = 1 := Subtype.ext (show (b : ℕ) = 1 by omega)
        have hc₁ : c = 1 := Subtype.ext (show (c : ℕ) = 1 by omega)
        simp [ha₁, hb₁, hc₁]

/-- The index-independent precision-two increment for weight-three words. -/
def weightThreeIncrement (p : ℕ) : List ℕ+ → ℚ
  | [1, 2] => 3 * eta p / 2
  | [2, 1] => -(3 * eta p / 2)
  | _ => 0

theorem mixed_eta_div_zero (hp : 7 ≤ p) : Div p 0 (3 * eta p / 2) := by
  have h3 : Div p 0 (3 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 3
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  simpa only [Nat.cast_ofNat] using div_div_nat_unit h2 (h3.mul (eta_div_zero hp))

theorem weightThreeIncrement_div_zero (hp : 7 ≤ p) (w : List ℕ+) :
    Div p 0 (weightThreeIncrement p w) := by
  unfold weightThreeIncrement
  split
  · exact mixed_eta_div_zero hp
  · exact (mixed_eta_div_zero hp).neg
  · exact Div.zero

private theorem Z_pair_append (l l' : List ℚ) (a b : ℕ+) :
    Z (l ++ l') [a, b] = Z l [a, b] + Z l [a] * Z l' [b] + Z l' [a, b] := by
  induction l with
  | nil => simp [Z]
  | cons x l ih =>
    have hb : Z (l ++ l') [b] = Z l [b] + Z l' [b] := by
      simp only [Z_singleton_eq_list_sum, List.map_append, List.sum_append]
    simp only [List.cons_append, Z, mul_one, ih, hb]
    ring

theorem cumulativeUnitSum_one_one_one_div_two (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (cumulativeUnitSum p m [1, 1, 1]) := by
  have hd (n : ℕ) : Div p 0 (n : ℚ) := Div.of_nat n
  have h1 := zz09 hp m
  have h2 := cumulativeUnitSum_two_div_one hp m
  have h3 := cumulativeUnitSum_three_div_two hp m
  have hmiddle : Div p 2 (3 * cumulativeUnitSum p m [1] * cumulativeUnitSum p m [2]) := by
    simpa only [Nat.cast_ofNat] using (((hd 3).mul h1).mul h2).mono (by decide : 2 ≤ 0 + 2 + 1)
  have hlast : Div p 2 (2 * cumulativeUnitSum p m [3]) := by
    simpa only [Nat.cast_ofNat, zero_add] using (hd 2).mul h3
  have h := (((h1.pow 3).mono (by decide)).sub hmiddle).add hlast
  have hc : 6 * cumulativeUnitSum p m [1, 1, 1] =
      cumulativeUnitSum p m [1] ^ 3 - 3 * cumulativeUnitSum p m [1] * cumulativeUnitSum p m [2] +
        2 * cumulativeUnitSum p m [3] := Z_one_one_one_cubic _
  rw [← hc] at h
  have h6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h' := div_div_nat_unit h6 h
  rwa [Nat.cast_ofNat, mul_comm, mul_div_cancel_right₀ _ (by norm_num)] at h'

private theorem cumulativeUnitSum_one_two_increment (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (cumulativeUnitSum p (m + 1) [1, 2] - cumulativeUnitSum p m [1, 2] - 3 * eta p / 2) := by
  have heq : cumulativeUnitSum p (m + 1) [1, 2] =
      cumulativeUnitSum p m [1, 2] + cumulativeUnitSum p m [1] * unitBlockSum p m [2] +
        unitBlockSum p m [1, 2] := Z_pair_append _ _ 1 2
  rw [heq]
  have hprod := (zz09 hp m).mul (unitBlockSum_div_zero m [2])
  rw [Nat.add_zero] at hprod
  have h := hprod.add (unitBlockSum_one_two_normalized hp m)
  convert h using 1
  ring

private theorem cumulativeUnitSum_mixed_sum_div_two (hp : 7 ≤ p) (m : ℕ) :
    Div p 2 (cumulativeUnitSum p m [1, 2] + cumulativeUnitSum p m [2, 1]) := by
  have heq : cumulativeUnitSum p m [1] * cumulativeUnitSum p m [2] =
      cumulativeUnitSum p m [1, 2] + cumulativeUnitSum p m [2, 1] + cumulativeUnitSum p m [3] :=
    Z_one_mul_two _
  have h := (((zz09 hp m).mul (cumulativeUnitSum_two_div_one hp m)).mono
    (by decide : 2 ≤ 2 + 1)).sub (cumulativeUnitSum_three_div_two hp m)
  simpa only [heq, add_sub_assoc, sub_self, add_zero] using h

theorem cumulativeUnitSum_weight_three_increment (hp : 7 ≤ p) (m : ℕ) {w : List ℕ+}
    (hw : weight w = 3) :
    Div p 2 (cumulativeUnitSum p (m + 1) w - cumulativeUnitSum p m w - weightThreeIncrement p w) := by
  rcases word_eq_of_weight_three hw with rfl | rfl | rfl | rfl
  · simpa only [weightThreeIncrement, sub_zero] using
      (cumulativeUnitSum_three_div_two hp (m + 1)).sub (cumulativeUnitSum_three_div_two hp m)
  · exact cumulativeUnitSum_one_two_increment hp m
  · have h := ((cumulativeUnitSum_mixed_sum_div_two hp (m + 1)).sub
      (cumulativeUnitSum_mixed_sum_div_two hp m)).sub (cumulativeUnitSum_one_two_increment hp m)
    change Div p 2 (cumulativeUnitSum p (m + 1) [2, 1] - cumulativeUnitSum p m [2, 1] -
      -(3 * eta p / 2))
    convert h using 1
    ring
  · simpa only [weightThreeIncrement, sub_zero] using
      (cumulativeUnitSum_one_one_one_div_two hp (m + 1)).sub (cumulativeUnitSum_one_one_one_div_two hp m)

end UnitBlockEstimates

/-! ### Weight-two gauge and scaled block precision -/

section HarmonicGauge

def unitBlockMatrix (s : List ℕ+) (n p m : ℕ) : WordMatrix s :=
  phi s (shiftedBlockList n p m)

def cumulativeUnitMatrix (s : List ℕ+) (n p m : ℕ) : WordMatrix s :=
  phi s ((cumulativeUnitList p m).map (fun x => (n : ℚ) * x))

def gaugeWord (p n m : ℕ) (w : List ℕ+) : ℚ :=
  if w ≠ [] ∧ weight w ≤ 2 then (n : ℚ) ^ weight w * cumulativeUnitSum p m w else 0

def harmonicGauge (s : List ℕ+) (p n m : ℕ) : WordMatrix s :=
  1 + wordEntries s (gaugeWord p n m)

theorem gaugeWord_nil (p n m : ℕ) : gaugeWord p n m [] = 0 := by simp [gaugeWord]

theorem gaugeWord_eq_zero_of_weight_ge_three (p n m : ℕ) {w : List ℕ+}
    (hw : 3 ≤ weight w) : gaugeWord p n m w = 0 := by
  unfold gaugeWord
  rw [if_neg (by omega)]

theorem harmonicGauge_zero (s : List ℕ+) (p n : ℕ) : harmonicGauge s p n 0 = 1 := by
  ext i j
  simp only [harmonicGauge, Matrix.add_apply, wordEntries]
  split
  · unfold gaugeWord
    split
    · rename_i h
      have hz : Z [] (segment s i.val j.val) = 0 :=
        Z_eq_zero_of_length_lt _ _ (List.length_pos_iff.mpr h.1)
      simp only [cumulativeUnitSum, cumulativeUnitList, hz, mul_zero, add_zero]
    · simp
  · simp

theorem harmonicGauge_agrees (s : List ℕ+) (p n m : ℕ) (i j : Vertex s)
    (hw : weight (segment s i.val j.val) ≤ 2) :
    harmonicGauge s p n m i j = cumulativeUnitMatrix s n p m i j := by
  by_cases hij : i.val ≤ j.val
  · rw [cumulativeUnitMatrix, scaled_phi_entry _ _ _ _ _ hij]
    by_cases he : i = j
    · subst j
      simp [harmonicGauge, wordEntries, segment_self, gaugeWord_nil, Z, weight]
    · have hs : segment s i.val j.val ≠ [] := by
        intro hz
        have hpos := segment_weight_pos s (lt_of_le_of_ne hij (fun h => he (Fin.ext h)))
          (Nat.le_of_lt_succ j.isLt)
        simp [hz, weight] at hpos
      have hsmall : segment s i.val j.val ≠ [] ∧ weight (segment s i.val j.val) ≤ 2 := ⟨hs, hw⟩
      simp only [harmonicGauge, Matrix.add_apply, Matrix.one_apply_ne he, wordEntries,
        if_pos hij, gaugeWord, if_pos hsmall, zero_add, cumulativeUnitSum]
  · have he : i ≠ j := fun h => hij (h ▸ le_rfl)
    simp only [harmonicGauge, Matrix.add_apply, Matrix.one_apply_ne he, wordEntries, if_neg hij,
      cumulativeUnitMatrix, phi_apply, zero_add]

theorem cumulativeUnitMatrix_succ (s : List ℕ+) (n p m : ℕ) :
    cumulativeUnitMatrix s n p (m + 1) = cumulativeUnitMatrix s n p m * unitBlockMatrix s n p m :=
  cumulative_block_matrix_succ s n p m

variable {p : ℕ} [Fact p.Prime]

private theorem cumulativeUnitSum_one_one_div_of_bounds {e m : ℕ} (hp : 7 ≤ p)
    (h1 : Div p e (cumulativeUnitSum p m [1])) (h2 : Div p e (cumulativeUnitSum p m [2])) :
    Div p e (cumulativeUnitSum p m [1, 1]) := by
  apply div_of_two_mul hp
  have h : 2 * cumulativeUnitSum p m [1, 1] =
      cumulativeUnitSum p m [1] ^ 2 - cumulativeUnitSum p m [2] := Z_one_one_quadratic _
  rw [h]
  exact ((h1.pow 2).mono (by omega)).sub h2

theorem gaugeWord_div (hp : 7 ≤ p) (r m : ℕ) (w : List ℕ+) :
    Div p (r * weight w + 1) (gaugeWord p (p ^ r) m w) := by
  unfold gaugeWord
  split
  next hw =>
    have h : Div p 1 (cumulativeUnitSum p m w) := by
      rcases word_eq_of_weight_lt_three hw.1 (by omega) with rfl | rfl | rfl
      · exact (zz09 hp m).mono (by decide)
      · exact cumulativeUnitSum_two_div_one hp m
      · exact cumulativeUnitSum_one_one_div_of_bounds hp
          ((zz09 hp m).mono (by decide)) (cumulativeUnitSum_two_div_one hp m)
    simpa only [Nat.cast_pow] using ((Div.prime_pow (p := p) r).pow (weight w)).mul h
  next => exact Div.zero

theorem gaugeWord_terminal_div (hp : 7 ≤ p) {r m : ℕ} (hr : 0 < r) (hm : p * m = p ^ r)
    (w : List ℕ+) : Div p (3 * r) (gaugeWord p (p ^ r) m w) := by
  have h1 : Div p (2 * r) (cumulativeUnitSum p m [1]) := by
    rw [zz07, hm]
    exact reciprocalSum_one_reflection_div hp hr (m := 1) (by simp)
  have h2 : Div p r (cumulativeUnitSum p m [2]) := by
    rw [zz07, hm]
    exact zz02 hp hr (j := 2) (by decide) (by decide)
  have h11 := cumulativeUnitSum_one_one_div_of_bounds hp (h1.mono (by omega)) h2
  unfold gaugeWord
  split
  next hw =>
    rcases word_eq_of_weight_lt_three hw.1 (by omega) with rfl | rfl | rfl
    · simpa only [Nat.cast_pow, show weight [1] = 1 by decide, pow_one,
        show r + 2 * r = 3 * r by omega] using (Div.prime_pow (p := p) r).mul h1
    · simpa only [Nat.cast_pow, show weight [2] = 2 by decide,
        show r * 2 + r = 3 * r by omega] using ((Div.prime_pow (p := p) r).pow 2).mul h2
    · simpa only [Nat.cast_pow, show weight [1, 1] = 2 by decide,
        show r * 2 + r = 3 * r by omega] using ((Div.prime_pow (p := p) r).pow 2).mul h11
  next => exact Div.zero

theorem harmonicGauge_terminal_sub_one_fil (s : List ℕ+) (hp : 7 ≤ p) {r m : ℕ}
    (hr : 0 < r) (hm : p * m = p ^ r) :
    Fil p (3 * r) (harmonicGauge s p (p ^ r) m - 1) := by
  rw [harmonicGauge, add_comm, add_sub_assoc, sub_self, add_zero]
  intro i j
  unfold wordEntries
  split
  · exact gaugeWord_terminal_div hp hr hm _
  · exact Div.zero

theorem unitBlockMatrix_entry_div (s : List ℕ+) (r m : ℕ) (i j : Vertex s) :
    Div p (r * weight (segment s i.val j.val)) (unitBlockMatrix s (p ^ r) p m i j) := by
  unfold unitBlockMatrix
  rw [shiftedBlockList_eq_scale]
  by_cases hij : i.val ≤ j.val
  · rw [scaled_phi_entry _ _ _ _ _ hij]
    simpa only [unitBlockSum, Nat.cast_pow, add_zero] using
      (((Div.prime_pow (p := p) r).pow (weight (segment s i.val j.val))).mul
        (unitBlockSum_div_zero (p := p) m (segment s i.val j.val)))
  · rw [phi_apply, if_neg hij]
    exact Div.zero

theorem unitBlockMatrix_entry_weight_four_div (s : List ℕ+) (hp : 7 ≤ p) (r m : ℕ)
    (i j : Vertex s) (hw : weight (segment s i.val j.val) = 4) :
    Div p (4 * r + 1) (unitBlockMatrix s (p ^ r) p m i j) := by
  unfold unitBlockMatrix
  rw [shiftedBlockList_eq_scale]
  by_cases hij : i.val ≤ j.val
  · rw [scaled_phi_entry _ _ _ _ _ hij, hw]
    simpa only [unitBlockSum, Nat.cast_pow, Nat.mul_comm r 4] using
      (((Div.prime_pow (p := p) r).pow 4).mul (unitBlockSum_weight_four_div_one hp m hw))
  · rw [phi_apply, if_neg hij]
    exact Div.zero

theorem unitBlockMatrix_sub_one_fil (s : List ℕ+) (hp : 7 ≤ p) {r : ℕ}
    (hr : 2 ≤ r) (m : ℕ) : Fil p (r + 2) (unitBlockMatrix s (p ^ r) p m - 1) := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases he : i = j
  · subst j
    simp only [unitBlockMatrix, phi_apply, le_refl, if_true, segment_self, Z, Matrix.one_apply_eq, sub_self]
    exact Div.zero
  · rw [Matrix.one_apply_ne he, sub_zero]
    by_cases hij : i.val ≤ j.val
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h))
      have hpos := segment_weight_pos s hlt (Nat.le_of_lt_succ j.isLt)
      by_cases hw : weight (segment s i.val j.val) = 1
      · have hword : segment s i.val j.val = [1] := by
          rcases word_eq_of_weight_lt_three (w := segment s i.val j.val)
            (by intro h; simp [h, weight] at hw) (by omega) with h | h | h
          · exact h
          · rw [h] at hw; contradiction
          · rw [h] at hw; contradiction
        unfold unitBlockMatrix
        rw [shiftedBlockList_eq_scale, scaled_phi_entry _ _ _ _ _ hij, hw, pow_one, hword]
        simpa only [unitBlockSum, Nat.cast_pow] using
          (Div.prime_pow (p := p) r).mul (unitBlockSum_one_div_two hp m)
      · have hle : r + 2 ≤ r * weight (segment s i.val j.val) := by
          have hmul := Nat.mul_le_mul_left r (show 2 ≤ weight (segment s i.val j.val) by omega)
          omega
        exact (unitBlockMatrix_entry_div (p := p) s r m i j).mono hle
    · rw [unitBlockMatrix, phi_apply, if_neg hij]
      exact Div.zero

/-! ### Gauge normalisation -/

def gaugeLimit (p : ℕ) : List ℕ+ → ℚ
  | [1] => -(eta p / 2)
  | [2] => eta p
  | [1, 1] => -(eta p / 2)
  | _ => 0

theorem gaugeWord_one (p n m : ℕ) :
    gaugeWord p n m [1] = (n : ℚ) * cumulativeUnitSum p m [1] := by
  rw [gaugeWord, if_pos (by decide : ([1] : List ℕ+) ≠ [] ∧ weight [1] ≤ 2)]
  simp only [show weight [1] = 1 by decide, pow_one]

theorem gaugeWord_two (p n m : ℕ) :
    gaugeWord p n m [2] = (n : ℚ) ^ 2 * cumulativeUnitSum p m [2] := by
  rw [gaugeWord, if_pos (by decide : ([2] : List ℕ+) ≠ [] ∧ weight [2] ≤ 2)]
  rfl

theorem gaugeWord_one_one_quadratic (p n m : ℕ) :
    2 * gaugeWord p n m [1, 1] = gaugeWord p n m [1] ^ 2 - gaugeWord p n m [2] := by
  have h : 2 * cumulativeUnitSum p m [1, 1] =
      cumulativeUnitSum p m [1] ^ 2 - cumulativeUnitSum p m [2] := Z_one_one_quadratic _
  rw [gaugeWord_one, gaugeWord_two, gaugeWord,
    if_pos (by decide : ([1, 1] : List ℕ+) ≠ [] ∧ weight [1, 1] ≤ 2)]
  simp only [show weight [1, 1] = 2 by decide]
  linear_combination (n : ℚ) ^ 2 * h

theorem gaugeLimit_div_zero (hp : 7 ≤ p) (w : List ℕ+) : Div p 0 (gaugeLimit p w) := by
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hhalf : Div p 0 (eta p / 2) := by
    simpa only [Nat.cast_ofNat] using div_div_nat_unit h2 (eta_div_zero hp)
  unfold gaugeLimit
  split
  · exact hhalf.neg
  · exact eta_div_zero hp
  · exact hhalf.neg
  · exact Div.zero

private theorem mul_height_cube_div (r : ℕ) {e : ℕ} {x : ℚ} (hx : Div p e x) :
    Div p (3 * r + e) ((((p ^ r : ℕ) : ℚ) ^ 3) * x) := by
  simpa only [Nat.cast_pow, Nat.mul_comm r 3] using ((Div.prime_pow (p := p) r).pow 3).mul hx

theorem gaugeWord_normalized (hp : 7 ≤ p) (r : ℕ) {m : ℕ} (hm : 0 < m)
    {w : List ℕ+} (hw : w ≠ []) (hw₂ : weight w ≤ 2) :
    Div p (3 * r + 2)
      (((((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) ^ (3 - weight w)) *
        gaugeWord p (p ^ r) m w - ((p ^ r : ℕ) : ℚ) ^ 3 * gaugeLimit p w) := by
  let N := p ^ r
  let k := p * m
  let y : ℚ := (N : ℚ) / (k : ℚ)
  have hk : 0 < k := Nat.mul_pos (Fact.out : p.Prime).pos hm
  have hpk : p ∣ k := dvd_mul_right p m
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hS₁ := reciprocalSum_one_normalized hp hk hpk
  have hS₂ := reciprocalSum_square_normalized hp hk hpk
  have heq₁ : y ^ 2 * gaugeWord p N m [1] = (N : ℚ) ^ 3 *
      (reciprocalSum p 1 k / (k : ℚ) ^ 2) := by
    rw [gaugeWord_one, zz07]
    change ((N : ℚ) / (k : ℚ)) ^ 2 * ((N : ℚ) * reciprocalSum p 1 k) = _
    ring
  have heq₂ : y * gaugeWord p N m [2] = (N : ℚ) ^ 3 *
      (reciprocalSum p 2 k / (k : ℚ)) := by
    rw [gaugeWord_two, zz07]
    change ((N : ℚ) / (k : ℚ)) * ((N : ℚ) ^ 2 * reciprocalSum p 2 k) = _
    ring
  have h₁ : Div p (3 * r + 2) (y ^ 2 * gaugeWord p N m [1] - (N : ℚ) ^ 3 * gaugeLimit p [1]) := by
    rw [heq₁]
    change Div p (3 * r + 2) ((N : ℚ) ^ 3 * (reciprocalSum p 1 k / (k : ℚ) ^ 2) -
      (N : ℚ) ^ 3 * (-(eta p / 2)))
    convert mul_height_cube_div r hS₁ using 1
    ring
  have h₂ : Div p (3 * r + 2) (y * gaugeWord p N m [2] - (N : ℚ) ^ 3 * eta p) := by
    rw [heq₂, ← mul_sub]
    exact mul_height_cube_div r hS₂
  have hSq : Div p (3 * r + 3) (y * gaugeWord p N m [1] ^ 2) := by
    have hhalf : Div p 0 (eta p / 2) := by
      have hh := (gaugeLimit_div_zero (p := p) hp [1]).neg
      change Div p 0 (-(-(eta p / 2))) at hh
      simpa only [neg_neg] using hh
    have hS : Div p 0 (reciprocalSum p 1 k / (k : ℚ) ^ 2) := by
      have h := (hS₁.mono (by decide : 0 ≤ 2)).sub hhalf
      simpa only [add_sub_assoc, sub_self, add_zero] using h
    have hkDiv : Div p 1 (k : ℚ) :=
      endpoint_div (p := p) (e := 1) (m := m) (by simp [k])
    have hinner : Div p 3 ((k : ℚ) ^ 3 * (reciprocalSum p 1 k / (k : ℚ) ^ 2) ^ 2) := by
      simpa only [zero_mul, add_zero] using (hkDiv.pow 3).mul (hS.pow 2)
    have h := mul_height_cube_div r hinner
    rw [gaugeWord_one, zz07]
    change Div p (3 * r + 3) (((N : ℚ) / (k : ℚ)) *
      ((N : ℚ) * reciprocalSum p 1 k) ^ 2)
    convert h using 1
    field_simp
    ring
  have h₁₁ : Div p (3 * r + 2) (y * gaugeWord p N m [1, 1] - (N : ℚ) ^ 3 * gaugeLimit p [1, 1]) := by
    apply div_of_two_mul hp
    have heq := gaugeWord_one_one_quadratic p N m
    have hh := (hSq.mono (by omega : 3 * r + 2 ≤ 3 * r + 3)).sub h₂
    change Div p (3 * r + 2) (2 * (y * gaugeWord p N m [1, 1] - (N : ℚ) ^ 3 * -(eta p / 2)))
    convert hh using 1
    linear_combination y * heq
  rcases word_eq_of_weight_lt_three hw (by omega) with rfl | rfl | rfl
  · exact h₁
  · rw [show 3 - weight [2] = 1 by decide, pow_one]
    exact h₂
  · simpa only [show 3 - weight [1, 1] = 1 by decide, pow_one] using h₁₁

/-! ### Concrete prime-power separators -/

def primePowSeparator (s : List ℕ+) (p r k : ℕ) : WordMatrix s :=
  1 + step s (((p ^ r : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ))

theorem primePow_separator_ratio {p : ℕ} (hp : 0 < p) (r m : ℕ) :
    ((p ^ (r + 1) : ℕ) : ℚ) / ((p * m : ℕ) : ℚ) =
      ((p ^ r : ℕ) : ℚ) / (m : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [pow_succ, Nat.mul_comm (p ^ r) p, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hp0]

theorem primePow_interleavedPrefix_eq_phi (s : List ℕ+) (r K : ℕ) :
    interleavedPrefix (primePowSeparator s p r) (unitBlockMatrix s (p ^ (r + 1)) p) K =
      phi s (harmonicList (p ^ (r + 1)) (p * (K + 1))) := by
  have hf :
      (fun k => 1 + step s (((p ^ (r + 1) : ℕ) : ℚ) / ((p * (k + 1) : ℕ) : ℚ))) =
        primePowSeparator s p r := by
    funext k
    rw [primePow_separator_ratio (Fact.out : p.Prime).pos, primePowSeparator]
  change interleavedPrefix (primePowSeparator s p r)
    (fun k => phi s (shiftedBlockList (p ^ (r + 1)) p k)) K = _
  simpa only [hf] using
    interleavedPrefix_eq_phi s (p ^ (r + 1)) p K (Fact.out : p.Prime).pos

theorem primePow_separatorPrefix_eq_phi (s : List ℕ+) (p r K : ℕ) :
    separatorPrefix (primePowSeparator s p r) K = phi s (harmonicList (p ^ r) (K + 1)) :=
  separatorPrefix_eq_phi s (p ^ r) K

theorem primePowSeparator_sub_one_fil (s : List ℕ+) (r k : ℕ) (hk : k + 1 < p ^ r) :
    Fil p 1 (primePowSeparator s p r k - 1) := by
  let y : ℚ := ((p ^ r : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)
  have hy : Div p 1 y := by
    simpa only [y, Nat.cast_pow] using
      (Div.prime_pow_div_nat (p := p) (r := r) (k := k + 1) (by omega) hk)
  have hphi : phi s [y] = primePowSeparator s p r k := by
    simp only [phi, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  rw [← hphi]
  exact phi_sub_one_fil_one s [y] (by simpa only [List.mem_singleton, forall_eq] using hy)

theorem primePowSeparator_fil_zero (s : List ℕ+) (r k : ℕ) (hk : k + 1 < p ^ r) :
    Fil p 0 (primePowSeparator s p r k) := by
  have h := ((primePowSeparator_sub_one_fil s r k hk).mono (by decide : 0 ≤ 1)).add (Fil.one (p := p))
  simpa only [sub_add_cancel] using h

end HarmonicGauge

/-! ### Gauge defect estimates -/

section MatrixDefects

open Finset

private def Upper {s : List ℕ+} (A : WordMatrix s) : Prop :=
  ∀ i j, j.val < i.val → A i j = 0

private theorem Upper.add {s : List ℕ+} {A B : WordMatrix s} (ha : Upper A) (hb : Upper B) :
    Upper (A + B) := by
  intro i j h
  simp only [Matrix.add_apply, ha i j h, hb i j h, add_zero]

private theorem Upper.sub {s : List ℕ+} {A B : WordMatrix s} (ha : Upper A) (hb : Upper B) :
    Upper (A - B) := by
  intro i j h
  simp only [Matrix.sub_apply, ha i j h, hb i j h, sub_self]

private theorem Upper.mul {s : List ℕ+} {A B : WordMatrix s} (ha : Upper A) (hb : Upper B) :
    Upper (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val
  · rw [ha i k hk, zero_mul]
  · rw [hb k j (by omega), mul_zero]

private theorem phi_upper (s : List ℕ+) (l : List ℚ) : Upper (phi s l) := by
  intro i j h
  rw [phi_apply, if_neg (by omega)]

private theorem wordEntries_upper (s : List ℕ+) (g : List ℕ+ → ℚ) : Upper (wordEntries s g) := by
  intro i j h
  rw [wordEntries, if_neg (by omega)]

private theorem one_upper (s : List ℕ+) : Upper (1 : WordMatrix s) := by
  intro i j h
  exact Matrix.one_apply_ne (fun he => by subst j; exact (lt_irrefl _ h))

private theorem segment_weight_split (s : List ℕ+) {i t j : Vertex s}
    (hit : i.val ≤ t.val) (htj : t.val ≤ j.val) :
    weight (segment s i.val t.val) + weight (segment s t.val j.val) =
      weight (segment s i.val j.val) :=
  (weight_segment_append s hit htj).symm

private theorem block_diagonal (s : List ℕ+) (n p m : ℕ) (j : Vertex s) :
    unitBlockMatrix s n p m j j = 1 := by
  simp only [unitBlockMatrix, phi_apply, le_refl, if_true, segment_self, Z]

def gaugeDefect (s : List ℕ+) (p n m : ℕ) : WordMatrix s :=
  harmonicGauge s p n m * unitBlockMatrix s n p m - harmonicGauge s p n (m + 1)

private theorem gauge_upper (s : List ℕ+) (p n m : ℕ) : Upper (harmonicGauge s p n m) :=
  (one_upper s).add (wordEntries_upper s _)

private theorem gaugeDefect_upper (s : List ℕ+) (p n m : ℕ) : Upper (gaugeDefect s p n m) :=
  ((gauge_upper s p n m).mul (phi_upper s _)).sub (gauge_upper s p n _)

private theorem gaugeDefect_small_eq (s : List ℕ+) (p n m : ℕ) (i j : Vertex s)
    (hw : weight (segment s i.val j.val) ≤ 3) :
    gaugeDefect s p n m i j =
      cumulativeUnitMatrix s n p (m + 1) i j - cumulativeUnitMatrix s n p m i j +
        harmonicGauge s p n m i j - harmonicGauge s p n (m + 1) i j := by
  let B := unitBlockMatrix s n p m
  let C := cumulativeUnitMatrix s n p m
  let G := harmonicGauge s p n m
  have h : ((C - G) * B) i j = (C - G) i j := by
    rw [Matrix.mul_apply, sum_eq_single j]
    · rw [show B j j = 1 from block_diagonal s n p m j, mul_one]
    · intro t _ ht
      by_cases hit : i.val ≤ t.val
      · by_cases htj : t.val ≤ j.val
        · have hlt : t.val < j.val := lt_of_le_of_ne htj (fun he => ht (Fin.ext he))
          have hpos := segment_weight_pos s hlt (Nat.le_of_lt_succ j.isLt)
          have hsplit := segment_weight_split s hit htj
          have hsmall : weight (segment s i.val t.val) ≤ 2 := by omega
          have heq : G i t = C i t := harmonicGauge_agrees s p n m i t hsmall
          rw [Matrix.sub_apply, heq, sub_self, zero_mul]
        · rw [show B t j = 0 from phi_upper s _ t j (by omega), mul_zero]
      · have hz : (C - G) i t = 0 :=
          (Upper.sub (phi_upper s _) (gauge_upper s p n m)) i t (by omega)
        rw [hz, zero_mul]
    · simp
  change ((C - G) * B) i j = (C - G) i j at h
  rw [sub_mul, Matrix.sub_apply, Matrix.sub_apply] at h
  change (C * B) i j - (G * B) i j = C i j - G i j at h
  rw [show C * B = cumulativeUnitMatrix s n p (m + 1) from
    (cumulativeUnitMatrix_succ s n p m).symm] at h
  rw [gaugeDefect, Matrix.sub_apply]
  change (G * B) i j - _ = _ - C i j + G i j - _
  linear_combination -h

theorem gaugeDefect_small_zero (s : List ℕ+) (p n m : ℕ) (i j : Vertex s)
    (hw : weight (segment s i.val j.val) ≤ 2) :
    gaugeDefect s p n m i j = 0 := by
  rw [gaugeDefect_small_eq s p n m i j (by omega),
    harmonicGauge_agrees s p n m i j hw, harmonicGauge_agrees s p n (m + 1) i j hw]
  ring

private theorem harmonicGauge_large_zero (s : List ℕ+) (p n m : ℕ) (i j : Vertex s)
    (hw : 3 ≤ weight (segment s i.val j.val)) : harmonicGauge s p n m i j = 0 := by
  have hne : i ≠ j := by
    intro h
    subst j
    simp [segment_self, weight] at hw
  simp only [harmonicGauge, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, wordEntries,
    gaugeWord_eq_zero_of_weight_ge_three p n m hw, ite_self]

variable {p : ℕ} [Fact p.Prime]

theorem gaugeDefect_weight_three (s : List ℕ+) (hp : 7 ≤ p) (r m : ℕ)
    (i j : Vertex s) (hij : i.val ≤ j.val) (hw : weight (segment s i.val j.val) = 3) :
    Div p (3 * r + 2) (gaugeDefect s p (p ^ r) m i j -
      ((p ^ r : ℕ) : ℚ) ^ 3 * weightThreeIncrement p (segment s i.val j.val)) := by
  rw [gaugeDefect_small_eq s p (p ^ r) m i j (by omega),
    harmonicGauge_large_zero s p (p ^ r) m i j (by omega),
    harmonicGauge_large_zero s p (p ^ r) (m + 1) i j (by omega), add_zero, sub_zero]
  simp only [cumulativeUnitMatrix, scaled_phi_entry _ _ _ _ _ hij, hw]
  have h := mul_height_cube_div r (cumulativeUnitSum_weight_three_increment hp m hw)
  unfold cumulativeUnitSum at h
  convert h using 1
  ring

theorem gaugeDefect_weight_ge_four (s : List ℕ+) (hp : 7 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (m : ℕ) (i j : Vertex s) (hw : 4 ≤ weight (segment s i.val j.val)) :
    Div p (3 * r + 3) (gaugeDefect s p (p ^ r) m i j) := by
  let B := unitBlockMatrix s (p ^ r) p m
  rw [gaugeDefect, Matrix.sub_apply, harmonicGauge_large_zero s p (p ^ r) (m + 1) i j (by omega),
    sub_zero, harmonicGauge, add_mul, one_mul, Matrix.add_apply]
  have hb : Div p (3 * r + 3) (B i j) := by
    by_cases he : weight (segment s i.val j.val) = 4
    · exact (unitBlockMatrix_entry_weight_four_div s hp r m i j he).mono (by omega)
    · have hmul := Nat.mul_le_mul_left r (show 5 ≤ weight (segment s i.val j.val) by omega)
      exact (unitBlockMatrix_entry_div s r m i j).mono (by omega)
  apply hb.add
  rw [Matrix.mul_apply]
  apply Div.sum
  intro t _
  by_cases hit : i.val ≤ t.val
  · by_cases htj : t.val ≤ j.val
    · have hsplit := segment_weight_split s hit htj
      have hm := Nat.mul_le_mul_left r hw
      have hd := (gaugeWord_div hp r m (segment s i.val t.val)).mul
        (unitBlockMatrix_entry_div (p := p) s r m t j)
      rw [wordEntries, if_pos hit]
      apply hd.mono
      rw [show r * weight (segment s i.val t.val) + 1 + r * weight (segment s t.val j.val) =
        r * weight (segment s i.val j.val) + 1 by rw [← hsplit, Nat.mul_add]; omega]
      omega
    · have hz : unitBlockMatrix s (p ^ r) p m t j = 0 := phi_upper s _ t j (by omega)
      rw [hz, mul_zero]
      exact Div.zero
  · rw [wordEntries_upper s _ i t (by omega), zero_mul]
    exact Div.zero

theorem gaugeDefect_fil (s : List ℕ+) (hp : 7 ≤ p) {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    Fil p (3 * r) (gaugeDefect s p (p ^ r) m) := by
  intro i j
  by_cases hij : i.val ≤ j.val
  · by_cases hsmall : weight (segment s i.val j.val) ≤ 2
    · rw [gaugeDefect_small_zero _ _ _ _ _ _ hsmall]
      exact Div.zero
    · by_cases hw : weight (segment s i.val j.val) = 3
      · have h := (gaugeDefect_weight_three s hp r m i j hij hw).mono (by omega : 3 * r ≤ 3 * r + 2)
        have hW := mul_height_cube_div r (weightThreeIncrement_div_zero hp (segment s i.val j.val))
        rw [Nat.add_zero] at hW
        simpa only [sub_add_cancel] using h.add hW
      · exact (gaugeDefect_weight_ge_four s hp hr m i j (by omega)).mono (by omega)
  · rw [gaugeDefect_upper s p (p ^ r) m i j (by omega)]
    exact Div.zero

end MatrixDefects

/-! ### Gauge commutator -/

section GaugeCommutator

open Finset

def gaugeCommutator (s : List ℕ+) (p n m : ℕ) (y : ℚ) : WordMatrix s :=
  wordEntries s (gaugeWord p n m) * step s y -
    step s y * wordEntries s (gaugeWord p n m)

def commutatorLimit (p : ℕ) (w : List ℕ+) : ℚ :=
  gaugeLimit p w.dropLast - gaugeLimit p w.tail

private theorem step_lt_support {s : List ℕ+} (y : ℚ) (i j : Vertex s)
    (h : j.val ≤ i.val) : step s y i j = 0 := by
  simp only [step, dif_neg (show i.val + 1 ≠ j.val by omega)]

private theorem gaugeCommutator_zero_of_le (s : List ℕ+) (p n m : ℕ) (y : ℚ)
    (i j : Vertex s) (h : j.val ≤ i.val) : gaugeCommutator s p n m y i j = 0 := by
  rw [gaugeCommutator, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hl : (∑ t : Vertex s, wordEntries s (gaugeWord p n m) i t * step s y t j) = 0 := by
    apply sum_eq_zero
    intro t _
    by_cases ht : t.val < i.val
    · rw [wordEntries_upper s _ i t ht, zero_mul]
    · rw [step_lt_support y t j (by omega), mul_zero]
  have hr : (∑ t : Vertex s, step s y i t * wordEntries s (gaugeWord p n m) t j) = 0 := by
    apply sum_eq_zero
    intro t _
    by_cases ht : t.val ≤ i.val
    · rw [step_lt_support y i t ht, zero_mul]
    · rw [wordEntries_upper s _ t j (by omega), mul_zero]
  rw [hl, hr, sub_self]

private theorem segment_snoc_prev (s : List ℕ+) {i j : Vertex s} (hij : i.val < j.val) :
    segment s i.val j.val = segment s i.val (j.val - 1) ++
      [s[j.val - 1]'(by have := j.isLt; omega)] := by
  have h := segment_snoc s (i := i.val) (j := j.val - 1) (by omega) (by have := j.isLt; omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] at h

private theorem segment_dropLast (s : List ℕ+) {i j : Vertex s} (hij : i.val < j.val) :
    (segment s i.val j.val).dropLast = segment s i.val (j.val - 1) := by
  rw [congrArg List.dropLast (segment_snoc_prev s hij), List.dropLast_concat]

private theorem segment_tail (s : List ℕ+) {i j : Vertex s} (hij : i.val < j.val) :
    (segment s i.val j.val).tail = segment s (i.val + 1) j.val := by
  have h := congrArg List.tail (segment_cons s hij (by have := j.isLt; omega))
  simpa only [List.tail_cons] using h

private theorem gaugeCommutator_entry_word (s : List ℕ+) (p n m : ℕ) (y : ℚ)
    (i j : Vertex s) (hij : i.val < j.val) :
    gaugeCommutator s p n m y i j =
      y ^ ((segment s i.val j.val).getLastD 1 : ℕ) *
        gaugeWord p n m (segment s i.val j.val).dropLast -
      y ^ ((segment s i.val j.val).headD 1 : ℕ) *
        gaugeWord p n m (segment s i.val j.val).tail := by
  rw [gaugeCommutator, commutator_apply s y (wordEntries s (gaugeWord p n m)) (gaugeWord p n m)
    (fun _ _ h => if_pos h) i j hij, segment_dropLast s hij, segment_tail s hij]
  have hl : (segment s i.val j.val).getLastD 1 = s[j.val - 1]'(by have := j.isLt; omega) := by
    rw [segment_snoc_prev s hij]
    exact List.getLastD_concat
  have hh : (segment s i.val j.val).headD 1 = s[i.val]'(by have := j.isLt; omega) := by
    rw [segment_cons s hij (by have := j.isLt; omega)]
    rfl
  rw [hl, hh]

theorem gaugeCommutator_small_zero (s : List ℕ+) (p n m : ℕ) (y : ℚ)
    (i j : Vertex s) (hw : weight (segment s i.val j.val) ≤ 2) :
    gaugeCommutator s p n m y i j = 0 := by
  by_cases hij : i.val < j.val
  · have hpos := segment_weight_pos s hij (Nat.le_of_lt_succ j.isLt)
    have hne : segment s i.val j.val ≠ [] := by intro h; simp [h, weight] at hpos
    rw [gaugeCommutator_entry_word s p n m y i j hij]
    rcases word_eq_of_weight_lt_three hne (by omega) with h | h | h
    · rw [h]; simp [gaugeWord_nil]
    · rw [h]; simp [gaugeWord_nil]
    · rw [h]; exact sub_self _
  · exact gaugeCommutator_zero_of_le s p n m y i j (by omega)

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem gaugeLimit_zero_of_weight_ge_three {w : List ℕ+} (hw : 3 ≤ weight w) :
    gaugeLimit p w = 0 := by
  unfold gaugeLimit
  split
  · contradiction
  · contradiction
  · contradiction
  · rfl

private theorem gaugeTerm_normalized (hp : 7 ≤ p) (r : ℕ) {m : ℕ} (hm : 0 < m)
    (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y)
    (v : List ℕ+) (a d : ℕ) (hweight : weight v + a = 3 + d) :
    Div p (3 * r + 2 + d)
      (y ^ a * gaugeWord p (p ^ r) m v - ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * gaugeLimit p v) := by
  by_cases hnil : v = []
  · subst v
    simpa only [gaugeWord_nil, show gaugeLimit p [] = 0 by rfl, mul_zero, sub_self] using
      (Div.zero (p := p) (e := 3 * r + 2 + d))
  by_cases hv : weight v ≤ 2
  · have h := gaugeWord_normalized hp r hm hnil hv
    rw [← hyEq] at h
    have hd := h.mul (hy.pow d)
    rw [one_mul] at hd
    have ha : a = 3 - weight v + d := by omega
    rw [ha, pow_add]
    convert hd using 1
    ring
  · simpa only [gaugeWord_eq_zero_of_weight_ge_three p (p ^ r) m (by omega : 3 ≤ weight v),
      gaugeLimit_zero_of_weight_ge_three (by omega : 3 ≤ weight v), mul_zero, sub_self] using
      (Div.zero (p := p) (e := 3 * r + 2 + d))

theorem commutatorLimit_div_zero (hp : 7 ≤ p) (w : List ℕ+) : Div p 0 (commutatorLimit p w) :=
  (gaugeLimit_div_zero hp w.dropLast).sub (gaugeLimit_div_zero hp w.tail)

theorem gaugeCommutator_normalized (s : List ℕ+) (hp : 7 ≤ p) (r : ℕ) {m : ℕ} (hm : 0 < m)
    (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y)
    (i j : Vertex s) (hij : i.val < j.val) (d : ℕ) (hw : weight (segment s i.val j.val) = 3 + d) :
    Div p (3 * r + 2 + d)
      (gaugeCommutator s p (p ^ r) m y i j -
        ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * commutatorLimit p (segment s i.val j.val)) := by
  have hi : i.val < s.length := by have := j.isLt; omega
  have hj : j.val - 1 < s.length := by have := j.isLt; omega
  let a := s[i.val]'hi
  let b := s[j.val - 1]'hj
  let u := segment s i.val (j.val - 1)
  let v := segment s (i.val + 1) j.val
  have hu : weight u + (b : ℕ) = 3 + d := by
    have h := congrArg weight (segment_snoc_prev s hij)
    rw [hw] at h
    simpa only [u, b, weight, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using h.symm
  have hv : weight v + (a : ℕ) = 3 + d := by
    have h := congrArg weight (segment_cons s hij hi)
    rw [hw, weight_cons] at h
    change 3 + d = (a : ℕ) + weight v at h
    omega
  have h₁ := gaugeTerm_normalized hp r hm y hyEq hy u (b : ℕ) d hu
  have h₂ := gaugeTerm_normalized hp r hm y hyEq hy v (a : ℕ) d hv
  rw [gaugeCommutator, commutator_apply s y (wordEntries s (gaugeWord p (p ^ r) m)) (gaugeWord p (p ^ r) m)
    (fun _ _ h => if_pos h) i j hij, commutatorLimit, segment_dropLast s hij, segment_tail s hij]
  change Div p (3 * r + 2 + d)
    (y ^ (b : ℕ) * gaugeWord p (p ^ r) m u - y ^ (a : ℕ) * gaugeWord p (p ^ r) m v -
      ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * (gaugeLimit p u - gaugeLimit p v))
  convert h₁.sub h₂ using 1
  ring

theorem gaugeCommutator_fil (s : List ℕ+) (hp : 7 ≤ p) (r : ℕ) {m : ℕ} (hm : 0 < m)
    (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y) :
    Fil p (3 * r) (gaugeCommutator s p (p ^ r) m y) := by
  intro i j
  by_cases hij : i.val < j.val
  · by_cases hw : weight (segment s i.val j.val) ≤ 2
    · rw [gaugeCommutator_small_zero s p _ m y i j hw]
      exact Div.zero
    · let d := weight (segment s i.val j.val) - 3
      have h := (gaugeCommutator_normalized s hp r hm y hyEq hy i j hij d
        (by dsimp [d]; omega)).mono (by omega : 3 * r ≤ 3 * r + 2 + d)
      have hy0 : Div p 0 (y ^ d) := by
        simpa only [zero_mul] using (hy.mono (by decide : 0 ≤ 1)).pow d
      have hc := mul_height_cube_div r (hy0.mul (commutatorLimit_div_zero hp (segment s i.val j.val)))
      rw [Nat.add_zero, ← mul_assoc] at hc
      simpa only [sub_add_cancel] using h.add hc
  · rw [gaugeCommutator_zero_of_le s p _ m y i j (by omega)]
    exact Div.zero

end GaugeCommutator

/-! ### Separator defect and its uniform coefficient -/

section SeparatorDefect

open Finset

def separatorDefect (s : List ℕ+) (p n m : ℕ) (y : ℚ) : WordMatrix s :=
  harmonicGauge s p n m * (1 + step s y) * unitBlockMatrix s n p m -
    (1 + step s y) * harmonicGauge s p n (m + 1)

def separatorDefectLimit (p : ℕ) (w : List ℕ+) : ℚ :=
  commutatorLimit p w + weightThreeIncrement p w.tail

theorem separatorDefect_expand (s : List ℕ+) (p n m : ℕ) (y : ℚ) :
    separatorDefect s p n m y = gaugeDefect s p n m + step s y * gaugeDefect s p n m +
      gaugeCommutator s p n m y +
      gaugeCommutator s p n m y * (unitBlockMatrix s n p m - 1) := by
  unfold separatorDefect gaugeDefect gaugeCommutator harmonicGauge
  noncomm_ring

private theorem step_gaugeDefect_zero (s : List ℕ+) (p n m : ℕ) (y : ℚ)
    (i j : Vertex s) (hw : weight (segment s i.val j.val) ≤ 3) :
    (step s y * gaugeDefect s p n m) i j = 0 := by
  by_cases hij : i.val < j.val
  · have hi : i.val < s.length := by have := j.isLt; omega
    rw [step_mul_apply s y _ i j hi]
    have h := congrArg weight (segment_cons s hij hi)
    rw [weight_cons] at h
    have ha := (s[i.val]'hi).pos
    have hsmall : weight (segment s (next i hi).val j.val) ≤ 2 := by
      change weight (segment s (i.val + 1) j.val) ≤ 2
      omega
    rw [gaugeDefect_small_zero s p n m (next i hi) j hsmall, mul_zero]
  · rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro t _
    by_cases ht : t.val ≤ i.val
    · rw [step_lt_support y i t ht, zero_mul]
    · rw [gaugeDefect_upper s p n m t j (by omega), mul_zero]

theorem separatorDefect_small_zero (s : List ℕ+) (p n m : ℕ) (y : ℚ)
    (i j : Vertex s) (hw : weight (segment s i.val j.val) ≤ 2) :
    separatorDefect s p n m y i j = 0 := by
  rw [separatorDefect_expand, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    gaugeDefect_small_zero s p n m i j hw, step_gaugeDefect_zero s p n m y i j (by omega),
    gaugeCommutator_small_zero s p n m y i j hw, zero_add, zero_add, zero_add, Matrix.mul_apply]
  apply sum_eq_zero
  intro t _
  by_cases hit : i.val < t.val
  · by_cases htj : t.val ≤ j.val
    · have hsplit := segment_weight_split s hit.le htj
      rw [gaugeCommutator_small_zero s p n m y i t (by omega), zero_mul]
    · have hz : (unitBlockMatrix s n p m - 1) t j = 0 :=
        (Upper.sub (phi_upper s _) (one_upper s)) t j (by omega)
      rw [hz, mul_zero]
  · rw [gaugeCommutator_zero_of_le s p n m y i t (by omega), zero_mul]

private theorem weightThreeIncrement_zero_of_weight_ne_three (p : ℕ) {w : List ℕ+}
    (hw : weight w ≠ 3) : weightThreeIncrement p w = 0 := by
  unfold weightThreeIncrement
  split
  · contradiction
  · contradiction
  · rfl

private theorem commutatorLimit_cancel_weight_three (p : ℕ) {w : List ℕ+} (hw : weight w = 3) :
    weightThreeIncrement p w + commutatorLimit p w = 0 := by
  rcases word_eq_of_weight_three hw with rfl | rfl | rfl | rfl
  · change (0 : ℚ) + (0 - 0) = 0
    ring
  · change 3 * eta p / 2 + (-(eta p / 2) - eta p) = 0
    ring
  · change -(3 * eta p / 2) + (eta p - -(eta p / 2)) = 0
    ring
  · change (0 : ℚ) + (-(eta p / 2) - -(eta p / 2)) = 0
    ring

variable {p : ℕ} [Fact p.Prime]

theorem separatorDefectLimit_div_zero (hp : 7 ≤ p) (w : List ℕ+) :
    Div p 0 (separatorDefectLimit p w) :=
  (commutatorLimit_div_zero hp w).add (weightThreeIncrement_div_zero hp w.tail)

private theorem separatorDefect_product_error (s : List ℕ+) (hp : 7 ≤ p) {r m : ℕ} (hr : 2 ≤ r)
    (hm : 0 < m) (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y) :
    Fil p (3 * r + 3)
      (gaugeCommutator s p (p ^ r) m y * (unitBlockMatrix s (p ^ r) p m - 1)) :=
  ((gaugeCommutator_fil s hp r hm y hyEq hy).mul (unitBlockMatrix_sub_one_fil s hp hr m)).mono
    (by omega)

theorem separatorDefect_weight_three (s : List ℕ+) (hp : 7 ≤ p) {r m : ℕ} (hr : 2 ≤ r)
    (hm : 0 < m) (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y)
    (i j : Vertex s) (hij : i.val < j.val) (hw : weight (segment s i.val j.val) = 3) :
    Div p (3 * r + 2) (separatorDefect s p (p ^ r) m y i j) := by
  have hE := gaugeDefect_weight_three s hp r m i j hij.le hw
  have hK := gaugeCommutator_normalized s hp r hm y hyEq hy i j hij 0 (by omega)
  rw [Nat.add_zero, pow_zero, mul_one] at hK
  have h := hE.add hK
  rw [sub_add_sub_comm, ← mul_add, commutatorLimit_cancel_weight_three p hw, mul_zero, sub_zero] at h
  have herr := (separatorDefect_product_error s hp hr hm y hyEq hy i j).mono
    (by omega : 3 * r + 2 ≤ 3 * r + 3)
  rw [separatorDefect_expand, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    step_gaugeDefect_zero s p (p ^ r) m y i j (by omega), add_zero]
  exact h.add herr

private theorem separatorDefect_step_term (s : List ℕ+) (hp : 7 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (m : ℕ) (y : ℚ) (hy : Div p 1 y) (i j : Vertex s) (hij : i.val < j.val)
    (d : ℕ) (hw : weight (segment s i.val j.val) = 3 + d) :
    Div p (3 * r + 3)
      ((step s y * gaugeDefect s p (p ^ r) m) i j -
        ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * weightThreeIncrement p (segment s i.val j.val).tail) := by
  have hi : i.val < s.length := by have := j.isLt; omega
  let a := s[i.val]'hi
  let v := segment s (i.val + 1) j.val
  have hwt := congrArg weight (segment_cons s hij hi)
  rw [hw, weight_cons] at hwt
  change 3 + d = (a : ℕ) + weight v at hwt
  rw [step_mul_apply s y _ i j hi, segment_tail s hij]
  change Div p (3 * r + 3)
    (y ^ (a : ℕ) * gaugeDefect s p (p ^ r) m (next i hi) j -
      ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * weightThreeIncrement p v)
  by_cases hv : weight v = 3
  · have ha : (a : ℕ) = d := by omega
    rw [ha]
    have hn : (next i hi).val ≤ j.val := by change i.val + 1 ≤ j.val; omega
    have hE := gaugeDefect_weight_three s hp r m (next i hi) j hn hv
    have h := (hE.mul (hy.pow d)).mono (show 3 * r + 3 ≤ 3 * r + 2 + 1 * d by
      have := a.pos
      omega)
    change Div p (3 * r + 3)
      ((gaugeDefect s p (p ^ r) m (next i hi) j -
        ((p ^ r : ℕ) : ℚ) ^ 3 * weightThreeIncrement p v) * y ^ d) at h
    convert h using 1
    ring
  · rw [weightThreeIncrement_zero_of_weight_ne_three p hv, mul_zero, sub_zero]
    by_cases hsmall : weight v ≤ 2
    · rw [gaugeDefect_small_zero s p _ m (next i hi) j hsmall, mul_zero]
      exact Div.zero
    · have hE := gaugeDefect_weight_ge_four s hp hr m (next i hi) j
        (show 4 ≤ weight v by omega)
      have hy0 : Div p 0 (y ^ (a : ℕ)) := by
        simpa only [zero_mul] using (hy.mono (by decide : 0 ≤ 1)).pow (a : ℕ)
      simpa only [zero_add] using hy0.mul hE

theorem separatorDefect_weight_ge_four (s : List ℕ+) (hp : 7 ≤ p) {r m : ℕ} (hr : 2 ≤ r)
    (hm : 0 < m) (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y)
    (i j : Vertex s) (hij : i.val < j.val) (d : ℕ) (hd : 0 < d)
    (hw : weight (segment s i.val j.val) = 3 + d) :
    Div p (3 * r + 3)
      (separatorDefect s p (p ^ r) m y i j -
        ((p ^ r : ℕ) : ℚ) ^ 3 * y ^ d * separatorDefectLimit p (segment s i.val j.val)) := by
  have hE := gaugeDefect_weight_ge_four s hp hr m i j (by omega)
  have hstep := separatorDefect_step_term s hp hr m y hy i j hij d hw
  have hK := (gaugeCommutator_normalized s hp r hm y hyEq hy i j hij d hw).mono
    (show 3 * r + 3 ≤ 3 * r + 2 + d by omega)
  have herr := separatorDefect_product_error s hp hr hm y hyEq hy i j
  rw [separatorDefect_expand, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, separatorDefectLimit]
  convert ((hE.add hstep).add hK).add herr using 1
  ring

theorem separatorDefect_fil (s : List ℕ+) (hp : 7 ≤ p) {r m : ℕ} (hr : 2 ≤ r)
    (hm : 0 < m) (y : ℚ) (hyEq : y = ((p ^ r : ℕ) : ℚ) / ((p * m : ℕ) : ℚ)) (hy : Div p 1 y) :
    Fil p (3 * r + 1) (separatorDefect s p (p ^ r) m y) := by
  intro i j
  by_cases hij : i.val < j.val
  · by_cases hw : weight (segment s i.val j.val) ≤ 2
    · rw [separatorDefect_small_zero s p _ m y i j hw]
      exact Div.zero
    · by_cases h3 : weight (segment s i.val j.val) = 3
      · exact (separatorDefect_weight_three s hp hr hm y hyEq hy i j hij h3).mono (by omega)
      · let d := weight (segment s i.val j.val) - 3
        have hd : 0 < d := by dsimp [d]; omega
        have h := (separatorDefect_weight_ge_four s hp hr hm y hyEq hy i j hij d hd
          (by dsimp [d]; omega)).mono (by omega : 3 * r + 1 ≤ 3 * r + 3)
        have hyD : Div p d (y ^ d) := by simpa only [one_mul] using hy.pow d
        have hc := mul_height_cube_div r (hyD.mul (separatorDefectLimit_div_zero hp (segment s i.val j.val)))
        rw [Nat.add_zero, ← mul_assoc] at hc
        simpa only [sub_add_cancel] using h.add (hc.mono (by omega : 3 * r + 1 ≤ 3 * r + d))
  · have hsmall : weight (segment s i.val j.val) ≤ 2 := by
      simp [segment, Nat.sub_eq_zero_of_le (show j.val ≤ i.val by omega), weight]
    rw [separatorDefect_small_zero s p _ m y i j hsmall]
    exact Div.zero

end SeparatorDefect

/-! ### Forward correction and the distinguished middle index -/

section MatrixAssembly

open Finset

private def separatorValue (M k : ℕ) : ℚ := (M : ℚ) / ((k + 1 : ℕ) : ℚ)

def separatorSuffix (s : List ℕ+) (M K k : ℕ) : WordMatrix s :=
  phi s ((harmonicList M (K + 1)).drop (k + 1))

private theorem separatorSuffix_succ (s : List ℕ+) (M K k : ℕ) (hk : k < K) :
    separatorSuffix s M (K + 1) k =
      separatorSuffix s M K k * (1 + step s (separatorValue M K)) := by
  unfold separatorSuffix
  rw [harmonicList_succ M (K + 1) (by omega),
    List.drop_append_of_le_length (by rw [harmonicList_length]; omega), phi_append]
  simp [phi, separatorValue]

private theorem separatorSuffix_last (s : List ℕ+) (M K : ℕ) :
    separatorSuffix s M (K + 1) K = 1 := by
  unfold separatorSuffix
  rw [List.drop_eq_nil_of_le (by rw [harmonicList_length]; omega)]
  rfl

theorem forwardCorrection_eq_separator_sum (s : List ℕ+) (M K : ℕ)
    (D : ℕ → WordMatrix s) (E : WordMatrix s) :
    forwardCorrection (fun k => 1 + step s (separatorValue M k)) D E K =
      E * phi s (harmonicList M (K + 1)) +
        ∑ k ∈ range K, phi s (harmonicList M (k + 1)) * D k * separatorSuffix s M K k := by
  let F : ℕ → WordMatrix s := fun k => 1 + step s (separatorValue M k)
  change forwardCorrection F D E K = _
  induction K with
  | zero => simp [forwardCorrection, harmonicList, phi]
  | succ K ih =>
    have hP : separatorPrefix F K = phi s (harmonicList M (K + 1)) :=
      separatorPrefix_eq_phi s M K
    have hPhi : phi s (harmonicList M (K + 1 + 1)) = phi s (harmonicList M (K + 1)) * F K := by
      rw [harmonicList_succ M (K + 1) (by omega), phi_append]
      simp [phi, F, separatorValue]
    have hsum :
        (∑ k ∈ range K, phi s (harmonicList M (k + 1)) * D k * separatorSuffix s M K k) * F K =
          ∑ k ∈ range K, phi s (harmonicList M (k + 1)) * D k * separatorSuffix s M (K + 1) k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [mul_assoc, separatorSuffix_succ s M K k (mem_range.mp hk)]
    rw [forwardCorrection, ih, hP, add_mul, mul_assoc, ← hPhi, hsum, sum_range_succ,
      separatorSuffix_last, mul_one, add_assoc]

private def firstVertex (s : List ℕ+) : Vertex s := ⟨0, by omega⟩
private def lastVertex (s : List ℕ+) : Vertex s := ⟨s.length, by omega⟩

private theorem phi_full_entry (s : List ℕ+) (l : List ℚ) :
    phi s l (firstVertex s) (lastVertex s) = Z l s := by
  rw [phi_apply]
  simp only [firstVertex, lastVertex, Nat.zero_le, if_true, segment_full]

theorem separator_distinguished_sum (s : List ℕ+) {M : ℕ} (hM : 0 < M)
    (i j : Vertex s) (a : ℕ+) :
    (∑ k ∈ range (M - 1),
      phi s (harmonicList M (k + 1)) (firstVertex s) i * separatorValue M k ^ (a : ℕ) *
        separatorSuffix s M (M - 1) k j (lastVertex s)) =
      h M (segment s 0 i.val ++ [a] ++ segment s j.val s.length) := by
  unfold h
  rw [H_distinguished M M, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro k _
  have h₁ : (firstVertex s).val ≤ i.val := Nat.zero_le _
  have h₂ : j.val ≤ (lastVertex s).val := Nat.le_of_lt_succ j.isLt
  rw [separatorSuffix, phi_apply, phi_apply, if_pos h₁, if_pos h₂, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  simp only [H, firstVertex, lastVertex, separatorValue, Nat.add_comm 1]

end MatrixAssembly

/-! ### Matrix entry estimates and high-weight transfer -/

section HighWeightTransfer

open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem harmonic_entries_div_one (f k : ℕ) (hk : k ≤ p ^ f) :
    ∀ x ∈ harmonicList (p ^ f) k, Div p 1 x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := List.mem_range.mp hj
  simpa only [Nat.cast_pow] using
    (Div.prime_pow_div_nat (p := p) (r := f) (k := j + 1) (by omega) (by omega))

private theorem phi_entry_offdiag_div_one (s : List ℕ+) (l : List ℚ)
    (hl : ∀ x ∈ l, Div p 1 x) (i j : Vertex s) (hne : i ≠ j) : Div p 1 (phi s l i j) := by
  have h := phi_sub_one_fil_one s l hl i j
  simpa only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] using h

private theorem phi_harmonic_entry_offdiag_div_three (s : List ℕ+) (hp : 7 ≤ p) (f : ℕ)
    (i j : Vertex s) (hlt : i.val < j.val) : Div p 3 (phi s (harmonicList (p ^ f) (p ^ f)) i j) := by
  have hpos := segment_weight_pos s hlt (Nat.le_of_lt_succ j.isLt)
  have hne : segment s i.val j.val ≠ [] := by intro h; simp [h, weight] at hpos
  rw [phi_apply, if_pos hlt.le]
  exact h_prime_pow_div_three_of_nonempty hp f hne

private theorem matrix_triple_entry {s : List ℕ+} (A B C : WordMatrix s) (u v : Vertex s) :
    (A * B * C) u v = ∑ i : Vertex s, ∑ j : Vertex s, A u i * B i j * C j v := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul]
  exact sum_comm

private def primePowDefect (s : List ℕ+) (p f k : ℕ) : WordMatrix s :=
  separatorDefect s p (p ^ (f + 1)) (k + 1) (separatorValue (p ^ f) k)

private theorem separatorValue_div_one (f k : ℕ) (hk : k + 1 < p ^ f) :
    Div p 1 (separatorValue (p ^ f) k) := by
  simpa only [separatorValue, Nat.cast_pow] using
    (Div.prime_pow_div_nat (p := p) (r := f) (k := k + 1) (by omega) hk)

private theorem separatorValue_eq (f k : ℕ) :
    separatorValue (p ^ f) k = ((p ^ (f + 1) : ℕ) : ℚ) / ((p * (k + 1) : ℕ) : ℚ) :=
  (primePow_separator_ratio (Fact.out : p.Prime).pos f (k + 1)).symm

private theorem initial_defect_entry (s : List ℕ+) (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f)
    (hs : 4 ≤ weight s) :
    Div p (3 * (f + 1) + 3)
      ((gaugeDefect s p (p ^ (f + 1)) 0 * phi s (harmonicList (p ^ f) (p ^ f)))
        (firstVertex s) (lastVertex s)) := by
  rw [Matrix.mul_apply]
  apply Div.sum
  intro i _
  let u := firstVertex s
  let v := lastVertex s
  let a := gaugeDefect s p (p ^ (f + 1)) 0 u i
  let b := phi s (harmonicList (p ^ f) (p ^ f)) i v
  change Div p (3 * (f + 1) + 3) (a * b)
  have hb : Div p 0 b := phi_fil_zero s _ (fun x hx =>
    (harmonic_entries_div_one (p := p) f (p ^ f) le_rfl x hx).mono (by decide)) i v
  have hfull : segment s u.val v.val = s := segment_full s
  by_cases hw : weight (segment s u.val i.val) ≤ 2
  · rw [show a = 0 from gaugeDefect_small_zero s p _ 0 u i hw, zero_mul]
    exact Div.zero
  · by_cases h3 : weight (segment s u.val i.val) = 3
    · have hlt : i.val < v.val := by
        have hil : i.val ≤ v.val := Nat.le_of_lt_succ i.isLt
        by_contra! h
        have hi : i = v := Fin.ext (by omega)
        rw [hi, hfull] at h3
        omega
      have ha : Div p (3 * (f + 1)) a := gaugeDefect_fil s hp (by omega) 0 u i
      exact ha.mul (phi_harmonic_entry_offdiag_div_three s hp f i v hlt)
    · have ha : Div p (3 * (f + 1) + 3) a := gaugeDefect_weight_ge_four s hp
        (by omega) 0 u i (by omega)
      simpa only [Nat.add_zero] using ha.mul hb

private theorem terminal_gauge_entry (s : List ℕ+) (hp : 7 ≤ p) (f : ℕ) (hs : 4 ≤ weight s) :
    Div p (3 * (f + 1) + 3)
      ((phi s (harmonicList (p ^ f) (p ^ f)) * (harmonicGauge s p (p ^ (f + 1)) (p ^ f) - 1))
        (firstVertex s) (lastVertex s)) := by
  rw [Matrix.mul_apply]
  apply Div.sum
  intro i _
  let u := firstVertex s
  let v := lastVertex s
  let A := phi s (harmonicList (p ^ f) (p ^ f))
  let G := harmonicGauge s p (p ^ (f + 1)) (p ^ f)
  change Div p (3 * (f + 1) + 3) (A u i * (G - 1) i v)
  by_cases hi : i = u
  · subst i
    have hfull : segment s u.val v.val = s := segment_full s
    have hne : u ≠ v := by
      intro he
      rw [he, segment_self] at hfull
      simp [← hfull, weight] at hs
    have hz : (G - 1) u v = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
      exact harmonicGauge_large_zero s p _ _ u v (by rw [hfull]; omega)
    rw [hz, mul_zero]
    exact Div.zero
  · have hlt : u.val < i.val := lt_of_le_of_ne (Nat.zero_le _) (fun he => hi (Fin.ext he.symm))
    have ha := phi_harmonic_entry_offdiag_div_three s hp f u i hlt
    have hG : Fil p (3 * (f + 1)) (G - 1) :=
      harmonicGauge_terminal_sub_one_fil s hp (by omega) (by rw [pow_succ, mul_comm])
    simpa only [Nat.add_comm 3] using ha.mul (hG i v)

private theorem central_defect_pair (s : List ℕ+) (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f)
    (hs : 4 ≤ weight s) (i j : Vertex s) :
    Div p (3 * (f + 1) + 3) (∑ k ∈ range (p ^ f - 1),
      phi s (harmonicList (p ^ f) (k + 1)) (firstVertex s) i *
        primePowDefect s p f k i j *
        separatorSuffix s (p ^ f) (p ^ f - 1) k j (lastVertex s)) := by
  let M := p ^ f
  let r := f + 1
  let N := p ^ r
  let u := firstVertex s
  let v := lastVertex s
  let K := M - 1
  let w := segment s i.val j.val
  let L := fun k => phi s (harmonicList M (k + 1)) u i
  let R := fun k => separatorSuffix s M K k j v
  let D := fun k => primePowDefect s p f k i j
  let y := separatorValue M
  let e := 3 * r + 3
  change Div p e (∑ k ∈ range K, L k * D k * R k)
  have hM : 0 < M := pow_pos (Fact.out : p.Prime).pos _
  have hMK : K + 1 = M := Nat.sub_add_cancel (by omega)
  have hrange {k : ℕ} (hk : k ∈ range K) : k + 1 < M := by
    have hh := mem_range.mp hk
    omega
  have hl (k : ℕ) (hk : k ∈ range K) : ∀ x ∈ harmonicList M (k + 1), Div p 1 x :=
    harmonic_entries_div_one f (k + 1) (hrange hk).le
  have hr (k : ℕ) : ∀ x ∈ (harmonicList M (K + 1)).drop (k + 1), Div p 1 x :=
    fun x hx => harmonic_entries_div_one f (K + 1) hMK.le x (List.mem_of_mem_drop hx)
  have hL (k : ℕ) (hk : k ∈ range K) : Div p 0 (L k) :=
    phi_fil_zero s _ (fun x hx => (hl k hk x hx).mono (by decide)) u i
  have hR (k : ℕ) : Div p 0 (R k) :=
    phi_fil_zero s _ (fun x hx => (hr k x hx).mono (by decide)) j v
  have hzero (hw : weight w ≤ 2) : Div p e (∑ k ∈ range K, L k * D k * R k) := by
    apply Div.sum
    intro k _
    rw [show D k = 0 from separatorDefect_small_zero s p N (k + 1) (y k) i j hw,
      mul_zero, zero_mul]
    exact Div.zero
  by_cases hij : i.val < j.val
  · by_cases hsmall : weight w ≤ 2
    · exact hzero hsmall
    · by_cases hthree : weight w = 3
      · apply Div.sum
        intro k hk
        have hy := separatorValue_div_one (p := p) f k (hrange hk)
        have hD : Div p (3 * r + 2) (D k) :=
          separatorDefect_weight_three s hp (r := f + 1) (by omega) (by omega) (y k)
            (separatorValue_eq f k) hy i j hij hthree
        by_cases hi : i = u
        · have hj : j ≠ v := by
            intro he
            have hh : w = s := by
              change segment s i.val j.val = s
              rw [hi, he]
              exact segment_full s
            rw [hh] at hthree
            omega
          have hR₁ : Div p 1 (R k) := phi_entry_offdiag_div_one s _ (hr k) j v hj
          simpa only [e, zero_add, Nat.add_assoc] using ((hL k hk).mul hD).mul hR₁
        · have hL₁ : Div p 1 (L k) := phi_entry_offdiag_div_one s _ (hl k hk) u i (fun h => hi h.symm)
          have hh := (hL₁.mul hD).mul (hR k)
          rw [Nat.add_zero, show 1 + (3 * r + 2) = e by dsimp [e]; omega] at hh
          exact hh
      · let d := weight w - 3
        have hd : 0 < d := by dsimp [d]; omega
        have hw : weight w = 3 + d := by dsimp [d]; omega
        let a : ℕ+ := ⟨d, hd⟩
        let c : ℚ := (N : ℚ) ^ 3 * separatorDefectLimit p w
        have hc : Div p (3 * r) c := by
          have hh := mul_height_cube_div r (separatorDefectLimit_div_zero hp w)
          simpa only [Nat.add_zero] using hh
        have herr : Div p e (∑ k ∈ range K,
            L k * (D k - (N : ℚ) ^ 3 * y k ^ d * separatorDefectLimit p w) * R k) := by
          apply Div.sum
          intro k hk
          have hD := separatorDefect_weight_ge_four s hp (r := r) (m := k + 1)
            (by dsimp [r]; omega) (by omega) (y k) (separatorValue_eq f k)
            (separatorValue_div_one f k (hrange hk)) i j hij d hd hw
          simpa only [e, zero_add, add_zero, D, N, w, primePowDefect] using ((hL k hk).mul hD).mul (hR k)
        simp only [mul_sub, sub_mul, sum_sub_distrib] at herr
        have hmain :
            (∑ k ∈ range K, L k * ((N : ℚ) ^ 3 * y k ^ d * separatorDefectLimit p w) * R k) =
              c * h M (segment s 0 i.val ++ [a] ++ segment s j.val s.length) := by
          rw [← separator_distinguished_sum s hM i j a, mul_sum]
          apply sum_congr rfl
          intro k _
          change L k * ((N : ℚ) ^ 3 * y k ^ d * separatorDefectLimit p w) * R k =
            c * (L k * y k ^ d * R k)
          unfold c
          ring
        have hH : Div p 3 (h M (segment s 0 i.val ++ [a] ++ segment s j.val s.length)) :=
          h_prime_pow_div_three_of_nonempty hp f (by simp)
        rw [hmain] at herr
        simpa only [sub_add_cancel] using herr.add (hc.mul hH)
  · apply hzero
    simp [w, segment, Nat.sub_eq_zero_of_le (show j.val ≤ i.val by omega), weight]

private theorem central_defect_entry (s : List ℕ+) (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f)
    (hs : 4 ≤ weight s) :
    Div p (3 * (f + 1) + 3) ((∑ k ∈ range (p ^ f - 1),
      phi s (harmonicList (p ^ f) (k + 1)) * primePowDefect s p f k *
        separatorSuffix s (p ^ f) (p ^ f - 1) k) (firstVertex s) (lastVertex s)) := by
  simp only [Matrix.sum_apply, matrix_triple_entry]
  rw [sum_comm]
  apply Div.sum
  intro i _
  rw [sum_comm]
  exact Div.sum (fun j _ => central_defect_pair s hp hf hs i j)

theorem h_prime_pow_high_weight_transfer_succ (hp : 7 ≤ p) {f : ℕ} (hf : 0 < f)
    {s : List ℕ+} (hs : 4 ≤ weight s) :
    Div p (3 * (f + 1) + 3) (h (p ^ (f + 1)) s - h (p ^ f) s) := by
  let M := p ^ f
  let r := f + 1
  let N := p ^ r
  let K := M - 1
  let E := gaugeDefect s p N 0
  let F := primePowSeparator s p f
  let B := unitBlockMatrix s N p
  let G := harmonicGauge s p N
  let D := primePowDefect s p f
  let Λ := phi s (harmonicList M M)
  let C := ∑ k ∈ range K, phi s (harmonicList M (k + 1)) * D k * separatorSuffix s M K k
  let u := firstVertex s
  let v := lastVertex s
  let e := 3 * r + 3
  have hM : 0 < M := pow_pos (Fact.out : p.Prime).pos _
  have hKM : K + 1 = M := Nat.sub_add_cancel (by omega)
  have hMN : p * M = N := by dsimp [M, N, r]; rw [pow_succ, mul_comm]
  have hB0 : B 0 - G 1 = E := by
    change unitBlockMatrix s N p 0 - harmonicGauge s p N 1 = gaugeDefect s p N 0
    rw [gaugeDefect, harmonicGauge_zero, one_mul]
  have hF (k : ℕ) (hk : k < K) : Fil p 0 (F k) :=
    primePowSeparator_fil_zero s f k (show k + 1 < M by omega)
  have hB (k : ℕ) (_ : k < K) : Fil p (r + 2) (B (k + 1) - 1) :=
    unitBlockMatrix_sub_one_fil s hp (by dsimp [r]; omega) (k + 1)
  have hE : Fil p (3 * r) (B 0 - G 1) := by
    rw [hB0]
    exact gaugeDefect_fil s hp (by dsimp [r]; omega) 0
  have hD (k : ℕ) (hk : k < K) : Fil p (3 * r) (G (k + 1) * F k * B (k + 1) - F k * G (k + 2)) := by
    change Fil p (3 * r) (D k)
    exact (separatorDefect_fil s hp (r := f + 1) (by omega) (by omega) (separatorValue M k)
      (separatorValue_eq f k) (separatorValue_div_one f k (show k + 1 < M by omega))).mono (by omega)
  have hrec := (forward_defect_recursion F B G hF hB hE hD).mono
    (show e ≤ 3 * r + (r + 2) by dsimp [e, r]; omega)
  change Fil p e (interleavedPrefix F B K - separatorPrefix F K * G (K + 1) -
    forwardCorrection F D (B 0 - G 1) K) at hrec
  have hcorr : forwardCorrection F D E K = E * Λ + C := by
    have h := forwardCorrection_eq_separator_sum s M K D E
    rw [hKM] at h
    exact h
  have hL : separatorPrefix F K = Λ := by
    change separatorPrefix (primePowSeparator s p f) K = _
    rw [primePow_separatorPrefix_eq_phi, hKM]
  have hP : interleavedPrefix F B K = phi s (harmonicList N N) := by
    change interleavedPrefix (primePowSeparator s p f) (unitBlockMatrix s (p ^ (f + 1)) p) K = _
    rw [primePow_interleavedPrefix_eq_phi, hKM, hMN]
  rw [hB0, hcorr, hL, hP, hKM] at hrec
  have hR := hrec u v
  have hI : Div p e ((E * Λ) u v) := initial_defect_entry s hp hf hs
  have hC : Div p e (C u v) := central_defect_entry s hp hf hs
  have hT : Div p e ((Λ * (G M - 1)) u v) := terminal_gauge_entry s hp f hs
  have hsum := ((hR.add hI).add hC).add hT
  have hb : Div p e (phi s (harmonicList N N) u v - Λ u v) := by
    simp only [Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_one] at hsum
    convert hsum using 1
    ring
  change Div p e (phi s (harmonicList N N) (firstVertex s) (lastVertex s) -
    phi s (harmonicList M M) (firstVertex s) (lastVertex s)) at hb
  rw [phi_full_entry, phi_full_entry] at hb
  exact hb

theorem h_prime_pow_high_weight_transfer (hp : 7 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    {s : List ℕ+} (hs : 4 ≤ weight s) :
    Div p (3 * r + 3) (h (p ^ r) s - h (p ^ (r - 1)) s) := by
  have he : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  simpa only [he] using h_prime_pow_high_weight_transfer_succ hp (f := r - 1) (by omega) hs

end HighWeightTransfer

/-! ### Unified Gamma transfer -/

section GammaTransfer

open Finset

def transferPrecision (r : ℕ) : ℕ := if r = 1 then 5 else 3 * r + 3

def harmonicIncrement (p r : ℕ) (w : List ℕ+) : ℚ :=
  h (p ^ r) w - h (p ^ (r - 1)) w

def witnessGamma (T : SignedWitness) : ℤ := (T.map fun (c, w) => c * Gamma w).sum

variable {p : ℕ} [Fact p.Prime]

private theorem transferPrecision_bounds {r : ℕ} (hr : 0 < r) :
    3 * r ≤ transferPrecision r ∧ transferPrecision r ≤ 3 * r + 3 ∧
      transferPrecision r ≤ 5 * r := by
  unfold transferPrecision
  split <;> omega

private theorem harmonicIncrement_succ (p f : ℕ) (w : List ℕ+) :
    harmonicIncrement p (f + 1) w = h (p ^ (f + 1)) w - h (p ^ f) w := by
  simp only [harmonicIncrement, Nat.add_sub_cancel]

theorem harmonicIncrement_high_weight (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r)
    {w : List ℕ+} (hw : 4 ≤ weight w) :
    Div p (transferPrecision r) (harmonicIncrement p r w) := by
  by_cases he : r = 1
  · subst r
    have hne : w ≠ [] := by intro h; simp [h, weight] at hw
    simpa only [transferPrecision, if_true, harmonicIncrement, pow_one, Nat.sub_self,
      pow_zero, h_one w hne, sub_zero] using h_prime_div_five_of_weight_ge_four hp hw
  · rw [transferPrecision, if_neg he]
    exact h_prime_pow_high_weight_transfer hp (by omega) hw

private theorem Gamma_zero_of_weight_ge_four {w : List ℕ+} (hw : 4 ≤ weight w) : Gamma w = 0 := by
  unfold Gamma
  split <;> rename_i ha <;> try rfl
  all_goals
    unfold weight at hw
    rw [ha] at hw
    contradiction

private theorem harmonicIncrement_mixed_relation (hp : 7 ≤ p) (f : ℕ) :
    Div p (transferPrecision (f + 1))
      (harmonicIncrement p (f + 1) [1] + harmonicIncrement p (f + 1) [1, 2] -
        harmonicIncrement p (f + 1) [2]) := by
  let N := p ^ (f + 1)
  let M := p ^ f
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hM : M ≤ N := by
    dsimp [N, M]
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos
  have hN := h_one_relation_eq_high_weight_sum (L := N) (ho.pow : Odd N) le_rfl
  have hL := h_one_relation_eq_high_weight_sum (L := N) (ho.pow : Odd M) hM
  change h N [1] + h N [1, 2] - h N [2] = _ at hN
  change h M [1] + h M [1, 2] - h M [2] = _ at hL
  have h : Div p (transferPrecision (f + 1)) (∑ j ∈ range N, (-1 : ℚ) ^ (j + 2) *
      harmonicIncrement p (f + 1) (List.replicate (j + 2) 1 ++ [2])) := by
    apply Div.sum
    intro j _
    have hj := harmonicIncrement_high_weight hp (Nat.succ_pos f)
      (w := List.replicate (j + 2) 1 ++ [2]) (by rw [weight_replicate_one_append_two]; omega)
    simpa only [zero_mul, zero_add] using (((Div.one (p := p)).neg).pow (j + 2)).mul hj
  simp only [harmonicIncrement_succ, mul_sub, sum_sub_distrib] at h
  change Div p (transferPrecision (f + 1))
    ((∑ j ∈ range N, (-1 : ℚ) ^ (j + 2) * A364118.h N (List.replicate (j + 2) 1 ++ [2])) -
      (∑ j ∈ range N, (-1 : ℚ) ^ (j + 2) * A364118.h M (List.replicate (j + 2) 1 ++ [2]))) at h
  rw [← hN, ← hL] at h
  simp only [harmonicIncrement_succ]
  change Div p _ ((A364118.h N [1] - A364118.h M [1]) +
    (A364118.h N [1, 2] - A364118.h M [1, 2]) - (A364118.h N [2] - A364118.h M [2]))
  convert h using 1
  ring

private theorem increment_product_div {a b c d : ℚ} {e : ℕ}
    (ha : Div p 3 b) (hc : Div p 3 c)
    (hab : Div p e (a - b)) (hcd : Div p e (c - d)) :
    Div p (e + 3) (a * c - b * d) := by
  rw [show a * c - b * d = (a - b) * c + (c - d) * b by ring]
  exact (hab.mul hc).add (hcd.mul ha)

private theorem gamma_transfer_succ (hp : 7 ≤ p) (f : ℕ) (w : List ℕ+) :
    Div p (transferPrecision (f + 1))
      (2 * harmonicIncrement p (f + 1) w -
        (Gamma w : ℚ) * harmonicIncrement p (f + 1) [2]) := by
  let q := transferPrecision (f + 1)
  let δ := harmonicIncrement p (f + 1)
  let A := h (p ^ (f + 1))
  let B := h (p ^ f)
  have hq := transferPrecision_bounds (Nat.succ_pos f)
  have h1 : Div p (3 * (f + 1)) (δ [1]) := by
    simpa only [δ, harmonicIncrement_succ] using h_one_prime_pow_increment_div hp f
  have h2 : Div p (3 * (f + 1)) (δ [2]) := by
    simpa only [δ, harmonicIncrement_succ] using h_two_prime_pow_increment_div hp f
  have h3 : Div p q (δ [3]) := by
    simpa only [δ, harmonicIncrement_succ] using (h_three_prime_pow_increment_div hp f).mono hq.2.2
  have hpair : Div p q (2 * δ [1] + δ [2]) := by
    simpa only [δ, harmonicIncrement_succ] using (h_one_two_prime_pow_increment_div hp f).mono hq.2.2
  have halternating : Div p q (δ [1] + δ [1, 2] - δ [2]) := harmonicIncrement_mixed_relation hp f
  have hmixed : Div p q (2 * δ [1, 2] - 3 * δ [2]) := by
    convert (halternating.add halternating).sub hpair using 1
    ring
  have ha1 : Div p 3 (A [1]) := h_one_prime_pow_div_three hp (f + 1)
  have hb1 : Div p 3 (B [1]) := h_one_prime_pow_div_three hp f
  have ha2 : Div p 3 (A [2]) := h_two_prime_pow_div_three hp (f + 1)
  have hsquare : Div p (3 * (f + 1) + 3) (A [1] ^ 2 - B [1] ^ 2) := by
    simp only [pow_two]
    exact increment_product_div hb1 ha1 h1 h1
  have hprod : Div p q (A [1] * A [2] - B [1] * B [2]) :=
    (increment_product_div hb1 ha2 h1 h2).mono hq.2.1
  have hcube : Div p q (A [1] ^ 3 - B [1] ^ 3) := by
    have hbSq : Div p 3 (B [1] ^ 2) := (hb1.pow 2).mono (by decide)
    have h1' : Div p (3 * (f + 1)) (A [1] - B [1]) := h1
    have hd := increment_product_div hbSq ha1 (hsquare.mono (by omega)) h1'
    rw [show A [1] ^ 3 = A [1] ^ 2 * A [1] by ring,
      show B [1] ^ 3 = B [1] ^ 2 * B [1] by ring]
    exact hd.mono hq.2.1
  have h11 : Div p q (2 * δ [1, 1] + δ [2]) := by
    have ha := h_one_one_quadratic (p ^ (f + 1))
    have hb := h_one_one_quadratic (p ^ f)
    change 2 * A [1, 1] = A [1] ^ 2 - A [2] at ha
    change 2 * B [1, 1] = B [1] ^ 2 - B [2] at hb
    convert hsquare.mono hq.2.1 using 1
    simp only [δ, harmonicIncrement_succ]
    change 2 * (A [1, 1] - B [1, 1]) + (A [2] - B [2]) = _
    linear_combination ha - hb
  have hsum : Div p q (δ [1, 2] + δ [2, 1]) := by
    have ha : A [1] * A [2] = A [1, 2] + A [2, 1] + A [3] := Z_one_mul_two _
    have hb : B [1] * B [2] = B [1, 2] + B [2, 1] + B [3] := Z_one_mul_two _
    have h := hprod.sub h3
    change Div p q (A [1] * A [2] - B [1] * B [2] - (A [3] - B [3])) at h
    rw [ha, hb] at h
    change Div p q (A [1, 2] - B [1, 2] + (A [2, 1] - B [2, 1]))
    convert h using 1
    ring
  have h21 : Div p q (2 * δ [2, 1] + 3 * δ [2]) := by
    convert (hsum.add hsum).sub hmixed using 1
    ring
  have h111 : Div p q (2 * δ [1, 1, 1]) := by
    have ha : 6 * A [1, 1, 1] = A [1] ^ 3 - 3 * A [1] * A [2] + 2 * A [3] :=
      Z_one_one_one_cubic _
    have hb : 6 * B [1, 1, 1] = B [1] ^ 3 - 3 * B [1] * B [2] + 2 * B [3] :=
      Z_one_one_one_cubic _
    have hd : Div p q (3 * (2 * δ [1, 1, 1])) := by
      convert (hcube.sub ((hprod.add hprod).add hprod)).add (h3.add h3) using 1
      change 3 * (2 * (A [1, 1, 1] - B [1, 1, 1])) =
        A [1] ^ 3 - B [1] ^ 3 -
        ((A [1] * A [2] - B [1] * B [2]) + (A [1] * A [2] - B [1] * B [2]) +
          (A [1] * A [2] - B [1] * B [2])) + ((A [3] - B [3]) + (A [3] - B [3]))
      linear_combination ha - hb
    have h3u : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h := div_div_nat_unit h3u hd
    rwa [Nat.cast_ofNat, mul_comm, mul_div_cancel_right₀ _ (by norm_num)] at h
  change Div p q (2 * δ w - (Gamma w : ℚ) * δ [2])
  by_cases he : w = []
  · subst w
    have hz : δ [] = 0 := by simp only [δ, harmonicIncrement, h_nil, sub_self]
    simp only [hz, mul_zero, show Gamma [] = 0 by rfl, Int.cast_zero, zero_mul, sub_self]
    exact Div.zero
  by_cases hhigh : 4 ≤ weight w
  · have hd : Div p q (δ w) := harmonicIncrement_high_weight hp (Nat.succ_pos f) hhigh
    simpa only [Gamma_zero_of_weight_ge_four hhigh, Int.cast_zero, zero_mul, sub_zero, two_mul] using hd.add hd
  by_cases ht : weight w = 3
  · rcases word_eq_of_weight_three ht with rfl | rfl | rfl | rfl
    · simpa only [show Gamma [3] = 0 by rfl, Int.cast_zero, zero_mul, sub_zero, two_mul] using h3.add h3
    · simpa only [show Gamma [1, 2] = 3 by rfl, Int.cast_ofNat] using hmixed
    · simpa only [show Gamma [2, 1] = -3 by rfl, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_neg_eq_add] using h21
    · simpa only [show Gamma [1, 1, 1] = 0 by rfl, Int.cast_zero, zero_mul, sub_zero] using h111
  · rcases word_eq_of_weight_lt_three he (by omega) with rfl | rfl | rfl
    · simpa only [show Gamma [1] = -1 by rfl, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] using hpair
    · simp only [show Gamma [2] = 2 by rfl, Int.cast_ofNat, sub_self]
      exact Div.zero
    · simpa only [show Gamma [1, 1] = -1 by rfl, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] using h11

theorem harmonic_gamma_transfer (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) (w : List ℕ+) :
    Div p (transferPrecision r)
      (2 * harmonicIncrement p r w - (Gamma w : ℚ) * harmonicIncrement p r [2]) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact gamma_transfer_succ hp f w

theorem harmonicIncrement_div (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) (w : List ℕ+) :
    Div p (3 * r) (harmonicIncrement p r w) := by
  have h2 : Div p (3 * r) (harmonicIncrement p r [2]) := by
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [harmonicIncrement_succ]
    exact h_two_prime_pow_increment_div hp f
  have hΓ : Div p (3 * r) ((Gamma w : ℚ) * harmonicIncrement p r [2]) := by
    simpa only [zero_add] using (Div.of_int (p := p) (Gamma w)).mul h2
  apply div_of_two_mul hp
  have h := ((harmonic_gamma_transfer hp hr w).mono (transferPrecision_bounds hr).1).add hΓ
  simpa only [sub_add_cancel] using h

theorem harmonic_witness_gamma_transfer (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) (T : SignedWitness) :
    Div p (transferPrecision r)
      (2 * (evalHarmonicWitness (p ^ r) T - evalHarmonicWitness (p ^ (r - 1)) T) -
        (witnessGamma T : ℚ) * harmonicIncrement p r [2]) := by
  induction T with
  | nil => simp only [evalHarmonicWitness, witnessGamma, List.map_nil, List.sum_nil,
      Int.cast_zero, sub_self, mul_zero, zero_mul]; exact Div.zero
  | cons t T ih =>
    obtain ⟨c, w⟩ := t
    have hd := (Div.of_int (p := p) c).mul (harmonic_gamma_transfer hp hr w)
    rw [zero_add] at hd
    simp only [evalHarmonicWitness, witnessGamma, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul] at *
    unfold harmonicIncrement at *
    convert hd.add ih using 1
    ring

theorem harmonic_witness_increment_of_Gamma_zero (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r)
    {T : SignedWitness} (hT : witnessGamma T = 0) :
    Div p (transferPrecision r) (evalHarmonicWitness (p ^ r) T - evalHarmonicWitness (p ^ (r - 1)) T) := by
  apply div_of_two_mul hp
  simpa only [hT, Int.cast_zero, zero_mul, sub_zero] using harmonic_witness_gamma_transfer hp hr T

theorem harmonic_witness_increment_div (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) (T : SignedWitness) :
    Div p (3 * r) (evalHarmonicWitness (p ^ r) T - evalHarmonicWitness (p ^ (r - 1)) T) := by
  induction T with
  | nil => simp only [evalHarmonicWitness, List.map_nil, List.sum_nil, sub_self]; exact Div.zero
  | cons t T ih =>
    obtain ⟨c, w⟩ := t
    have hd := (Div.of_int (p := p) c).mul (harmonicIncrement_div hp hr w)
    rw [zero_add] at hd
    simp only [evalHarmonicWitness, List.map_cons, List.sum_cons] at *
    unfold harmonicIncrement at hd
    convert hd.add ih using 1
    ring

theorem harmonic_witness_div_three (hp : 7 ≤ p) (r : ℕ) (T : SignedWitness)
    (hT : ∀ t ∈ T, t.2 ≠ []) : Div p 3 (evalHarmonicWitness (p ^ r) T) := by
  induction T with
  | nil => exact Div.zero
  | cons t T ih =>
    obtain ⟨c, w⟩ := t
    have hw := h_prime_pow_div_three_of_nonempty hp r (hT (c, w) (by simp))
    have hd := (Div.of_int (p := p) c).mul hw
    rw [zero_add] at hd
    exact hd.add (ih (fun t ht => hT t (List.mem_cons_of_mem _ ht)))

end GammaTransfer

/-! ### Uniform existential convolution -/

section ExistentialConvolution

open PowerSeries Finset

abbrev PinnedWitness := List (List ℕ+ × ℕ+)

noncomputable def evalPinnedWitness (n : ℕ) (T : PinnedWitness) : PowerSeries ℚ :=
  (T.map fun (w, e) => pinnedHarmonic n w (e : ℕ)).sum

def PinnedBounds (total cap : ℕ) (T : PinnedWitness) : Prop :=
  ∀ t ∈ T, weight t.1 + (t.2 : ℕ) = total ∧ (t.2 : ℕ) ≤ cap ∧ t.1 ≠ []

private theorem weight_append (a b : List ℕ+) : weight (a ++ b) = weight a + weight b := by
  simp only [weight, List.map_append, List.sum_append]

private theorem weight_snoc (a : List ℕ+) (c : ℕ+) :
    weight (a ++ [c]) = weight a + (c : ℕ) := by
  rw [weight_append]
  rfl

theorem evalPinnedWitness_append (n : ℕ) (T U : PinnedWitness) :
    evalPinnedWitness n (T ++ U) = evalPinnedWitness n T + evalPinnedWitness n U := by
  simp only [evalPinnedWitness, List.map_append, List.sum_append]

theorem pin_evalPinnedWitness (n : ℕ) (T : PinnedWitness) :
    pin n (evalPinnedWitness n T) = evalPinnedWitness n (T.map fun (w, e) => (w, e + 1)) := by
  induction T with
  | nil => exact pin_zero n
  | cons t T ih =>
    obtain ⟨w, e⟩ := t
    change pin n (pinnedHarmonic n w (e : ℕ) + evalPinnedWitness n T) =
      pinnedHarmonic n w ((e + 1 : ℕ+) : ℕ) + _
    rw [pin_add, pin_pinnedHarmonic, ih, PNat.add_coe, PNat.one_coe]
    rfl

theorem pin_geometric_evalPinnedWitness (n : ℕ) (T : PinnedWitness) :
    pin n (positiveGeometric * evalPinnedWitness n T) =
      evalPinnedWitness n (T.map fun (w, e) => (w ++ [e], 1)) := by
  induction T with
  | nil =>
    change pin n (positiveGeometric * 0) = 0
    rw [mul_zero, pin_zero]
  | cons t T ih =>
    obtain ⟨w, e⟩ := t
    change pin n (positiveGeometric * (pinnedHarmonic n w (e : ℕ) + evalPinnedWitness n T)) =
      pinnedHarmonic n (w ++ [e]) 1 + _
    rw [mul_add, pin_add, ← zz04, pin_pinnedHarmonic, ih]
    rfl

private def HasPinnedExpansion (a b : List ℕ+) (c d : ℕ) : Prop :=
  ∃ T : PinnedWitness, PinnedBounds (weight a + c + weight b + d) (c + d - 1) T ∧
    ∀ n : ℕ, pinnedHarmonic n a c * pinnedHarmonic n b d = evalPinnedWitness n T

private theorem pinned_first_branch (a b : List ℕ+) (c d : ℕ) (hd : 0 < d)
    (ih : ∀ a' b' : List ℕ+, ∀ c' d' : ℕ, 0 < c' → 0 < d' →
      weight a' + c' + weight b' + d' < weight a + (c + 1) + weight b + d →
      HasPinnedExpansion a' b' c' d') :
    ∃ T : PinnedWitness, PinnedBounds (weight a + (c + 1) + weight b + d) (c + d) T ∧
      ∀ n : ℕ, pin n (pinnedHarmonic n a c * pinnedHarmonic n b d) =
        evalPinnedWitness n T := by
  cases c with
  | zero =>
    rcases List.eq_nil_or_concat' a with rfl | ⟨a', q, rfl⟩
    · let e : ℕ+ := ⟨d, hd⟩
      refine ⟨[(b ++ [e], 1)], ?_, ?_⟩
      · intro t ht
        obtain rfl := List.mem_singleton.mp ht
        simp only [weight_snoc, PNat.one_coe, Nat.zero_add]
        change weight b + d + 1 = weight [] + 1 + weight b + d ∧ 1 ≤ d ∧ b ++ [e] ≠ []
        rw [show weight [] = 0 by rfl]
        exact ⟨by omega, hd, by simp⟩
      · intro n
        rw [pinnedHarmonic_nil_zero]
        change pin n (positiveGeometric * pinnedHarmonic n b (e : ℕ)) =
          pinnedHarmonic n (b ++ [e]) 1 + 0
        rw [← zz04, pin_pinnedHarmonic, add_zero]
    · obtain ⟨T, hT, hEval⟩ := ih a' b (q : ℕ) d q.pos hd (by rw [weight_snoc]; omega)
      refine ⟨T.map (fun (w, e) => (w ++ [e], 1)), ?_, ?_⟩
      · intro t ht
        obtain ⟨⟨w, e⟩, he, rfl⟩ := List.mem_map.mp ht
        have hew := (hT (w, e) he).1
        simp only [weight_snoc, PNat.one_coe, Nat.zero_add]
        change weight w + (e : ℕ) + 1 = weight a' + (q : ℕ) + 1 + weight b + d ∧ 1 ≤ d ∧ w ++ [e] ≠ []
        change weight w + (e : ℕ) = weight a' + (q : ℕ) + weight b + d at hew
        exact ⟨by omega, hd, by simp⟩
      · intro n
        rw [zz04, mul_assoc, hEval n, pin_geometric_evalPinnedWitness]
  | succ c =>
    obtain ⟨T, hT, hEval⟩ := ih a b (c + 1) d (by omega) hd (by omega)
    refine ⟨T.map (fun (w, e) => (w, e + 1)), ?_, ?_⟩
    · intro t ht
      obtain ⟨⟨w, e⟩, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨heq, hle, hn⟩ := hT (w, e) he
      change weight w + (e : ℕ) = weight a + (c + 1) + weight b + d at heq
      change (e : ℕ) ≤ (c + 1) + d - 1 at hle
      change weight w + ((e + 1 : ℕ+) : ℕ) = _ ∧ ((e + 1 : ℕ+) : ℕ) ≤ _ ∧ w ≠ []
      rw [PNat.add_coe, PNat.one_coe]
      exact ⟨by omega, by omega, hn⟩
    · intro n
      rw [hEval n, pin_evalPinnedWitness]

/-- The witness depends on the two words and exponents, and works for every numerator. -/
theorem pinnedHarmonic_mul_exists (a b : List ℕ+) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∃ T : PinnedWitness, PinnedBounds (weight a + c + weight b + d) (c + d - 1) T ∧
      ∀ n : ℕ, pinnedHarmonic n a c * pinnedHarmonic n b d = evalPinnedWitness n T := by
  change HasPinnedExpansion a b c d
  induction hW : weight a + c + weight b + d using Nat.strong_induction_on generalizing a b c d with
  | h W ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hrec (a' b' : List ℕ+) (c' d' : ℕ) (hc' : 0 < c') (hd' : 0 < d')
        (hlt : weight a' + c' + weight b' + d' < W) : HasPinnedExpansion a' b' c' d' :=
      ih _ hlt a' b' hc' hd' rfl
    obtain ⟨T₁, h₁, he₁⟩ := pinned_first_branch a b c (d + 1) (by omega)
      (fun a' b' c' d' hc' hd' hlt => hrec a' b' c' d' hc' hd' (by omega))
    obtain ⟨T₂, h₂, he₂⟩ := pinned_first_branch b a d (c + 1) (by omega)
      (fun a' b' c' d' hc' hd' hlt => hrec a' b' c' d' hc' hd' (by omega))
    refine ⟨T₁ ++ T₂, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨hw, he, hn⟩ := h₁ t ht
        exact ⟨by omega, by omega, hn⟩
      · obtain ⟨hw, he, hn⟩ := h₂ t ht
        exact ⟨by omega, by omega, hn⟩
    · intro n
      rw [zz06, pin_add, he₁ n,
        mul_comm (pinnedHarmonic n a (c + 1)) (pinnedHarmonic n b d), he₂ n, evalPinnedWitness_append]

/-! ### Threefold convolution and endpoint witnesses -/

end ExistentialConvolution

/-! ### Signed Apéry products -/

section AperyProducts

open PowerSeries Finset

def aperyP (n k : ℕ) : ℚ := ((harmonicList n k).map fun x => 1 - x ^ 2).prod

def aperyQ (n k : ℕ) : ℚ := ((harmonicList n k).map fun x => 1 - x).prod

def aperySignedFactor (n k : ℕ) (s : ℚ) : ℚ :=
  pinWeight n k * (1 + s * pinWeight n k) * aperyP n k

private theorem Z_replicate_map_pow (l : List ℚ) (a : ℕ+) (j : ℕ) :
    Z (l.map fun x => x ^ (a : ℕ)) (List.replicate j 1) = Z l (List.replicate j a) := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons x l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hh := ih (j + 1)
      simp only [List.replicate_succ] at hh
      simp only [List.map_cons, List.replicate_succ, Z, PNat.one_coe, pow_one, ih, hh]

theorem aperyP_eq_sum (n k L : ℕ) (hk : k - 1 < L) :
    aperyP n k = ∑ j ∈ range L, (-1 : ℚ) ^ j * H n k (List.replicate j 2) := by
  have h := prod_one_sub_eq_sum_Z ((harmonicList n k).map fun x => x ^ (2 : ℕ)) L
    (by simpa only [List.length_map, harmonicList_length] using hk)
  simp only [List.map_map, Function.comp_def] at h
  rw [aperyP, h]
  apply sum_congr rfl
  intro j _
  exact congrArg ((-1 : ℚ) ^ j * ·) (Z_replicate_map_pow (harmonicList n k) 2 j)

theorem aperyQ_eq_sum (n k L : ℕ) (hk : k - 1 < L) :
    aperyQ n k = ∑ j ∈ range L, (-1 : ℚ) ^ j * H n k (List.replicate j 1) :=
  prod_one_sub_eq_sum_Z (harmonicList n k) L (by rwa [harmonicList_length])

theorem aperyP_zero_of_lt {n k : ℕ} (hn : 0 < n) (hk : n < k) : aperyP n k = 0 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmem : (1 : ℚ) ∈ harmonicList n k := by
    refine List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hn, div_self hn0]
  unfold aperyP
  exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨1, hmem, by norm_num⟩)

private theorem aperyP_succ (n k : ℕ) (hk : 0 < k) :
    aperyP n (k + 1) = aperyP n k * (1 - pinWeight n k ^ 2) := by
  rw [aperyP, harmonicList_succ n k hk, List.map_append, List.prod_append]
  simp only [aperyP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pinWeight]

private theorem aperyCoeff_cast_succ (n k : ℕ) (hk : k ≤ n) :
    (aperyCoeff n (k + 1) : ℚ) =
      (aperyCoeff n k : ℚ) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) /
        ((k + 1 : ℕ) : ℚ) ^ 2 := by
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have ha := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  have hb := congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_one_mul_choose_eq (n + k) k)
  simp only [Nat.cast_mul, Nat.cast_sub hk] at ha
  simp only [Nat.cast_mul] at hb
  have ha' : (n.choose (k + 1) : ℚ) =
      (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := (eq_div_iff hk0).2 ha
  have hb' : ((n + (k + 1)).choose (k + 1) : ℚ) =
      ((n + k).choose k : ℚ) * ((n : ℚ) + (k : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) := by
    apply (eq_div_iff hk0).2
    rw [← Nat.add_assoc]
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hb.symm
  simp only [aperyCoeff, Nat.cast_mul, ha', hb']
  ring

private theorem apery_sign_succ {k : ℕ} (hk : 0 < k) :
    (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
  calc
    _ = (-1 : ℚ) ^ ((k - 1) + 1) := congrArg (fun j : ℕ => (-1 : ℚ) ^ j) (Nat.sub_add_cancel hk).symm
    _ = _ := by rw [pow_succ, mul_neg_one]

theorem signed_aperyCoeff (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ (k - 1) * (aperyCoeff n k : ℚ) = aperySignedFactor n k 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      simp [aperyCoeff, aperySignedFactor, aperyP, harmonicList, pinWeight, add_comm]
    have hp := Nat.pos_of_ne_zero he
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast he
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsign := apery_sign_succ hp
    simp only [Nat.add_sub_cancel]
    rw [aperySignedFactor, aperyP_succ n k hp, aperyCoeff_cast_succ n k (by omega), hsign]
    calc
      _ = ((-1 : ℚ) ^ (k - 1) * (aperyCoeff n k : ℚ)) *
          (-(((n : ℚ) - k) * ((n : ℚ) + k + 1) / ((k + 1 : ℕ) : ℚ) ^ 2)) := by ring
      _ = _ := by rw [ih hp (by omega)]; unfold aperySignedFactor pinWeight; field_simp; push_cast; ring

private theorem choose_pred_cast {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((n - 1).choose k : ℚ) * (n : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq (n - 1) k)
  rw [Nat.sub_add_cancel hn] at h
  simpa only [Nat.cast_mul, Nat.cast_sub hk] using h

theorem signed_choose_aperyQ (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) = pinWeight n k * aperyQ n k :=
  signed_choose_eq_harmonic_prod n k hk hkn

theorem signed_choose_pred_aperyQ (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ k * ((n - 1).choose k : ℚ) = (1 - pinWeight n k) * aperyQ n k := by
  have hn : 0 < n := hk.trans_le hkn
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpred := (eq_div_iff hn0).2 (choose_pred_cast hn hkn)
  have hsign := apery_sign_succ hk
  rw [hpred, hsign]
  calc
    _ = (((-1 : ℚ) ^ (k - 1)) * (n.choose k : ℚ)) * (-((n : ℚ) - k) / (n : ℚ)) := by ring
    _ = _ := by rw [signed_choose_aperyQ n k hk hkn]; unfold pinWeight; field_simp; ring

theorem signed_aperyCoeff_pred (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ k * (aperyCoeff (n - 1) k : ℚ) = aperySignedFactor n k (-1) := by
  have hn : 0 < n := hk.trans_le hkn
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsum0 : (n : ℚ) + (k : ℚ) ≠ 0 := by positivity
  have h₁ := (eq_div_iff hn0).2 (choose_pred_cast hn hkn)
  have h₂ : ((n - 1 + k).choose k : ℚ) = ((n + k).choose k : ℚ) * (n : ℚ) / ((n : ℚ) + k) := by
    have h := choose_pred_cast (n := n + k) (k := k) (by omega) (by omega)
    rw [show n + k - 1 = n - 1 + k by omega, Nat.cast_add, add_sub_cancel_right] at h
    exact (eq_div_iff hsum0).2 h
  have hsign := apery_sign_succ hk
  simp only [aperyCoeff, Nat.cast_mul, h₁, h₂, hsign]
  calc
    _ = ((-1 : ℚ) ^ (k - 1) * (aperyCoeff n k : ℚ)) * (((k : ℚ) - n) / ((n : ℚ) + k)) := by
      rw [aperyCoeff, Nat.cast_mul]
      field_simp
      ring
    _ = _ := by rw [signed_aperyCoeff n k hk hkn]; unfold aperySignedFactor pinWeight; field_simp; ring

end AperyProducts

/-! ### Exact support-size decomposition -/

section AperySupport

open PowerSeries Finset

def aperyPhi (n : ℕ) (s : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if k = 0 then 0 else aperySignedFactor n k s)

theorem coeff_aperyPhi (n : ℕ) (s : ℚ) (k : ℕ) :
    coeff k (aperyPhi n s) = if k = 0 then 0 else aperySignedFactor n k s :=
  coeff_mk _ _

private theorem aperyPhi_coeff_pos (n : ℕ) (s : ℚ) {k : ℕ} (hk : 0 < k) :
    coeff k (aperyPhi n s) = aperySignedFactor n k s := by
  rw [coeff_aperyPhi, if_neg hk.ne']

private theorem apery_sign_sq (k : ℕ) : ((-1 : ℚ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem aperySeries_eq_signed (n : ℕ) (hn : 0 < n) :
    aperySeries n = 1 - PowerSeries.rescale (-1 : ℚ) (aperyPhi n 1) := by
  apply PowerSeries.ext
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_aperySeries, map_sub, coeff_one, if_pos rfl, coeff_rescale, coeff_aperyPhi,
      if_pos rfl, mul_zero, sub_zero]
  rw [coeff_aperySeries, map_sub, coeff_one, if_neg hk.ne', coeff_rescale, aperyPhi_coeff_pos _ _ hk]
  by_cases hkn : k ≤ n
  · rw [← signed_aperyCoeff n k hk hkn, apery_sign_succ hk]
    have h := apery_sign_sq (k - 1)
    linear_combination -(aperyCoeff n k : ℚ) * h
  · simp [aperySignedFactor, aperyP_zero_of_lt hn (by omega : n < k),
      aperyCoeff, Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem aperySeries_pred_eq_signed (n : ℕ) (hn : 0 < n) :
    aperySeries (n - 1) = 1 + PowerSeries.rescale (-1 : ℚ) (aperyPhi n (-1)) := by
  apply PowerSeries.ext
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_aperySeries, map_add, coeff_one, if_pos rfl, coeff_rescale, coeff_aperyPhi,
      if_pos rfl, mul_zero, add_zero]
  rw [coeff_aperySeries, map_add, coeff_one, if_neg hk.ne', coeff_rescale, aperyPhi_coeff_pos _ _ hk]
  by_cases hkn : k ≤ n
  · rw [← signed_aperyCoeff_pred n k hk hkn]
    linear_combination -(aperyCoeff (n - 1) k : ℚ) * apery_sign_sq k
  · simp [aperySignedFactor, aperyP_zero_of_lt hn (by omega : n < k),
      aperyCoeff, Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]

private theorem coeff_cube_signed {F : PowerSeries ℚ} (k : ℕ) (hk : 0 < k) :
    coeff k ((1 + PowerSeries.rescale (-1 : ℚ) F) ^ 3) =
      (-1 : ℚ) ^ k * (3 * coeff k F + 3 * coeff k (F ^ 2) + coeff k (F ^ 3)) := by
  have h : (1 + PowerSeries.rescale (-1 : ℚ) F) ^ 3 =
      1 + (C (3 : ℚ) * PowerSeries.rescale (-1 : ℚ) F) +
        (C (3 : ℚ) * PowerSeries.rescale (-1 : ℚ) (F ^ 2)) +
        PowerSeries.rescale (-1 : ℚ) (F ^ 3) := by
    simp only [map_pow, map_ofNat]
    ring
  rw [h]
  simp only [map_add, coeff_C_mul, coeff_rescale, coeff_one, if_neg hk.ne', zero_add]
  ring

private theorem apery_outer_u {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (n.choose k : ℚ) * (-1 : ℚ) ^ k = -(pinWeight n k * aperyQ n k) := by
  rw [apery_sign_succ hk, mul_neg, mul_comm (n.choose k : ℚ), signed_choose_aperyQ n k hk hkn]

private theorem apery_outer_v {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ((n - 1).choose k : ℚ) * (-1 : ℚ) ^ k = (1 - pinWeight n k) * aperyQ n k := by
  rw [mul_comm]
  exact signed_choose_pred_aperyQ n k hk hkn

noncomputable def aperyUInterior (n j : ℕ) : ℚ :=
  ∑ k ∈ Ico 1 n, pinWeight n k * aperyQ n k * coeff k (aperyPhi n 1 ^ j)

noncomputable def aperyVInterior (n j : ℕ) : ℚ :=
  ∑ k ∈ Ico 1 n, (1 - pinWeight n k) * aperyQ n k * coeff k (aperyPhi n (-1) ^ j)

private theorem sum_range_zero_add_Ico (F : ℕ → ℚ) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ range n, F k) = F 0 + ∑ k ∈ Ico 1 n, F k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ', sum_Ico_eq_sum_range, Nat.succ_sub_one, add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.add_comm]

theorem registered_u_apery_support (n : ℕ) (hn : Odd n) :
    OMA.S_oeis_a364118.u n =
      1 + 3 * (2 * aperyP n n + aperyUInterior n 1) -
        3 * aperyUInterior n 2 - 3 * coeff n (aperyPhi n 1 ^ 2) +
        aperyUInterior n 3 + coeff n (aperyPhi n 1 ^ 3) := by
  have hn0 : 0 < n := hn.pos
  have hnr : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  let F := aperyPhi n 1
  have hs (k : ℕ) (hk : 0 < k) :
      coeff k (aperySeries n ^ 3) =
        (-1 : ℚ) ^ k * (-3 * coeff k F + 3 * coeff k (F ^ 2) - coeff k (F ^ 3)) := by
    rw [aperySeries_eq_signed n hn0, sub_eq_add_neg, ← map_neg]
    change coeff k ((1 + PowerSeries.rescale (-1 : ℚ) (-F)) ^ 3) = _
    rw [coeff_cube_signed k hk]
    rw [show (-F) ^ 2 = F ^ 2 by ring, show (-F) ^ 3 = -(F ^ 3) by ring, map_neg, map_neg]
    ring
  have hzero : coeff 0 (aperySeries n ^ 3) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      coeff_zero_aperySeries, one_pow]
  have hEnd : coeff n F = 2 * aperyP n n := by
    rw [show F = aperyPhi n 1 from rfl, aperyPhi_coeff_pos _ _ hn0, aperySignedFactor,
      show pinWeight n n = 1 from div_self hnr]
    ring
  have hinter :
      (∑ k ∈ Ico 1 n, (n.choose k : ℚ) * coeff k (aperySeries n ^ 3)) =
        3 * aperyUInterior n 1 - 3 * aperyUInterior n 2 + aperyUInterior n 3 := by
    simp only [aperyUInterior, pow_one, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [hs k (mem_Ico.mp hk).1, ← mul_assoc, apery_outer_u (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le]
    change -(pinWeight n k * aperyQ n k) * _ = _
    dsimp only [F]
    ring
  rw [registered_u_eq_coeff_sum, sum_range_succ, sum_range_zero_add_Ico _ hn0,
    Nat.choose_zero_right, Nat.cast_one, hzero, mul_one, hinter, Nat.choose_self, Nat.cast_one,
    one_mul, hs n hn0, hn.neg_one_pow, hEnd]
  dsimp only [F]
  ring

theorem registered_u_pred_apery_support (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a364118.u (n - 1) =
      1 + 3 * aperyVInterior n 1 + 3 * aperyVInterior n 2 + aperyVInterior n 3 := by
  let F := aperyPhi n (-1)
  have hzero : coeff 0 (aperySeries (n - 1) ^ 3) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      coeff_zero_aperySeries, one_pow]
  have hinter :
      (∑ k ∈ Ico 1 n, ((n - 1).choose k : ℚ) * coeff k (aperySeries (n - 1) ^ 3)) =
        3 * aperyVInterior n 1 + 3 * aperyVInterior n 2 + aperyVInterior n 3 := by
    simp only [aperyVInterior, pow_one, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [aperySeries_pred_eq_signed n hn, coeff_cube_signed k (mem_Ico.mp hk).1, ← mul_assoc,
      apery_outer_v (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le]
    ring
  rw [registered_u_eq_coeff_sum, Nat.sub_add_cancel hn, sum_range_zero_add_Ico _ hn,
    Nat.choose_zero_right, Nat.cast_one, hzero, mul_one, hinter]
  ring

end AperySupport

/-! ### Bounded finite harmonic witnesses -/

section AperyWitnesses

open PowerSeries Finset

/-- A finite signed harmonic witness valid throughout the bounded odd domain. -/
def UniformHarmonic (L b : ℕ) (F : ℕ → ℚ) : Prop :=
  ∃ T : SignedWitness, (∀ t ∈ T, b ≤ weight t.2) ∧
    ∀ n ≤ L, Odd n → F n = evalHarmonicWitness n T

private theorem evalHarmonicWitness_append (n : ℕ) (T U : SignedWitness) :
    evalHarmonicWitness n (T ++ U) = evalHarmonicWitness n T + evalHarmonicWitness n U := by
  simp only [evalHarmonicWitness, List.map_append, List.sum_append]

private theorem evalHarmonicWitness_scale (n : ℕ) (c : ℤ) (T : SignedWitness) :
    evalHarmonicWitness n (T.map fun (d, w) => (c * d, w)) =
      (c : ℚ) * evalHarmonicWitness n T := by
  induction T with
  | nil => simp [evalHarmonicWitness]
  | cons t T ih =>
    obtain ⟨d, w⟩ := t
    change ((c * d : ℤ) : ℚ) * h n w + evalHarmonicWitness n (T.map _) =
      (c : ℚ) * ((d : ℚ) * h n w + evalHarmonicWitness n T)
    rw [ih, Int.cast_mul]
    ring

private theorem UniformHarmonic.congr {L b : ℕ} {F G : ℕ → ℚ} (hF : UniformHarmonic L b F)
    (h : ∀ n ≤ L, Odd n → G n = F n) : UniformHarmonic L b G := by
  obtain ⟨T, hT, he⟩ := hF
  exact ⟨T, hT, fun n hn ho => (h n hn ho).trans (he n hn ho)⟩

private theorem UniformHarmonic.mono {L a b : ℕ} {F : ℕ → ℚ} (hF : UniformHarmonic L b F)
    (h : a ≤ b) : UniformHarmonic L a F := by
  obtain ⟨T, hT, he⟩ := hF
  exact ⟨T, fun t ht => h.trans (hT t ht), he⟩

private theorem UniformHarmonic.zero (L b : ℕ) : UniformHarmonic L b (fun _ => 0) :=
  ⟨[], by simp, by intros; rfl⟩

private theorem UniformHarmonic.add {L b : ℕ} {F G : ℕ → ℚ}
    (hF : UniformHarmonic L b F) (hG : UniformHarmonic L b G) :
    UniformHarmonic L b (fun n => F n + G n) := by
  obtain ⟨T, hT, he⟩ := hF
  obtain ⟨U, hU, hf⟩ := hG
  refine ⟨T ++ U, ?_, fun n hn ho => ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hT t) (hU t)
  · change F n + G n = _
    rw [evalHarmonicWitness_append, he n hn ho, hf n hn ho]

private theorem UniformHarmonic.scale {L b : ℕ} {F : ℕ → ℚ} (hF : UniformHarmonic L b F)
    (c : ℤ) : UniformHarmonic L b (fun n => (c : ℚ) * F n) := by
  obtain ⟨T, hT, he⟩ := hF
  refine ⟨T.map (fun (d, w) => (c * d, w)), ?_, fun n hn ho => ?_⟩
  · intro t ht
    obtain ⟨⟨d, w⟩, hm, rfl⟩ := List.mem_map.mp ht
    exact hT (d, w) hm
  · change (c : ℚ) * F n = _
    rw [evalHarmonicWitness_scale, he n hn ho]

private theorem UniformHarmonic.sum {ι : Type*} {L b : ℕ} {s : Finset ι} {F : ι → ℕ → ℚ}
    (hF : ∀ i ∈ s, UniformHarmonic L b (F i)) :
    UniformHarmonic L b (fun n => ∑ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (UniformHarmonic.zero L b).congr (by intros; simp)
  | @insert a s ha ih =>
    exact ((hF a (mem_insert_self _ _)).add (ih (fun i hi => hF i (mem_insert_of_mem hi)))).congr
      (fun n _ _ => sum_insert ha)

private theorem UniformHarmonic.word (L : ℕ) (w : List ℕ+) :
    UniformHarmonic L (weight w) (fun n => h n w) :=
  ⟨[(1, w)], by simp, by intros; simp [evalHarmonicWitness]⟩

private theorem UniformHarmonic.list {ι : Type*} (l : List ι) (L b : ℕ) (F : ι → ℕ → ℚ)
    (hF : ∀ i ∈ l, UniformHarmonic L b (F i)) :
    UniformHarmonic L b (fun n => (l.map (fun i => F i n)).sum) := by
  induction l with
  | nil => exact UniformHarmonic.zero L b
  | cons i l ih =>
    exact (hF i (by simp)).add (ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)))

private theorem uniform_pinned_interior_word (L : ℕ) (u v : List ℕ+) (e : ℕ+)
    (j : ℕ) :
    UniformHarmonic L (weight u + weight v + (e : ℕ) + j)
      (fun n => ∑ k ∈ Ico 1 n,
        pinWeight n k ^ j * H n k v * (pinWeight n k ^ (e : ℕ) * H n k u)) := by
  obtain ⟨T, hT, hw, hne⟩ := H_stuffle v u
  let a : ℕ+ := ⟨(e : ℕ) + j, by have := e.pos; omega⟩
  have hExpand : UniformHarmonic L (weight u + weight v + (e : ℕ) + j)
      (fun n => (T.map fun w => h n (w ++ [a])).sum) := by
    apply UniformHarmonic.list
    intro w hmem
    apply (UniformHarmonic.word L (w ++ [a])).mono
    rw [weight_snoc, hw w hmem]
    change weight u + weight v + (e : ℕ) + j ≤ weight v + weight u + ((e : ℕ) + j)
    omega
  apply hExpand.congr
  intro n _ _
  have hstep (k : ℕ) : pinWeight n k ^ j * H n k v *
      (pinWeight n k ^ (e : ℕ) * H n k u) =
        ((T.map fun w => pinWeight n k ^ (a : ℕ) * H n k w)).sum := by
    rw [show pinWeight n k ^ j * H n k v *
        (pinWeight n k ^ (e : ℕ) * H n k u) =
          pinWeight n k ^ (a : ℕ) * (H n k v * H n k u) by
        change _ = pinWeight n k ^ ((e : ℕ) + j) * _
        rw [pow_add]
        ring, hT n k]
    clear hT hw hne hExpand
    induction T with
    | nil => simp
    | cons w T ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
  simp_rw [hstep]
  clear hT hw hne hExpand hstep
  induction T with
  | nil => simp
  | cons w T ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    congr 1
    exact (H_snoc_sum n n w a).symm

end AperyWitnesses

/-! ### Weight bounds for finite pinned witnesses -/

section AperyPinnedBounds

open PowerSeries Finset

private abbrev SignedPinned := List (ℤ × List ℕ+ × ℕ+)

private noncomputable def evalSignedPinned (n : ℕ) : SignedPinned → PowerSeries ℚ
  | [] => 0
  | (c, w, e) :: T => C (c : ℚ) * pinnedHarmonic n w (e : ℕ) + evalSignedPinned n T

private def UniformPinned (b t : ℕ) (F : ℕ → PowerSeries ℚ) : Prop :=
  ∃ T : SignedPinned, (∀ a ∈ T, b ≤ weight a.2.1 ∧ t ≤ weight a.2.1 + (a.2.2 : ℕ)) ∧
    ∀ n, F n = evalSignedPinned n T

private theorem evalSignedPinned_append (n : ℕ) (T U : SignedPinned) :
    evalSignedPinned n (T ++ U) = evalSignedPinned n T + evalSignedPinned n U := by
  induction T with
  | nil => simp [evalSignedPinned]
  | cons a T ih => simp [evalSignedPinned, ih, add_assoc]

private theorem evalSignedPinned_scale (n : ℕ) (d : ℤ) (T : SignedPinned) :
    evalSignedPinned n (T.map fun (c, w, e) => (d * c, w, e)) =
      C (d : ℚ) * evalSignedPinned n T := by
  induction T with
  | nil => simp [evalSignedPinned]
  | cons a T ih =>
    obtain ⟨c,w,e⟩ := a
    simp only [List.map_cons, evalSignedPinned, Int.cast_mul, map_mul, ih, mul_add, mul_assoc]

private theorem UniformPinned.congr {b t : ℕ} {F G : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (h : ∀ n, G n = F n) : UniformPinned b t G := by
  obtain ⟨T, hT, he⟩ := hF
  exact ⟨T, hT, fun n => (h n).trans (he n)⟩

private theorem UniformPinned.mono {b t b' t' : ℕ} {F : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (hb : b' ≤ b) (ht : t' ≤ t) : UniformPinned b' t' F := by
  obtain ⟨T,hT,hE⟩ := hF
  exact ⟨T, fun a ha => ⟨hb.trans (hT a ha).1, ht.trans (hT a ha).2⟩, hE⟩

private theorem UniformPinned.add {b t : ℕ} {F G : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (hG : UniformPinned b t G) :
    UniformPinned b t (fun n => F n + G n) := by
  obtain ⟨T,hT,hE⟩ := hF
  obtain ⟨U,hU,hD⟩ := hG
  refine ⟨T ++ U, fun a ha => (List.mem_append.mp ha).elim (hT a) (hU a), ?_⟩
  intro n
  change F n + G n = _
  rw [evalSignedPinned_append, hE, hD]

private theorem UniformPinned.scale {b t : ℕ} {F : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (c : ℤ) : UniformPinned b t (fun n => C (c : ℚ) * F n) := by
  obtain ⟨T,hT,hE⟩ := hF
  refine ⟨T.map fun (d,w,e) => (c*d,w,e), ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨d,w,e⟩, hd, rfl⟩ := List.mem_map.mp ha
    exact hT (d,w,e) hd
  · intro n
    change C (c : ℚ) * F n = _
    rw [evalSignedPinned_scale, hE]

private theorem UniformPinned.zero (b t : ℕ) : UniformPinned b t (fun _ => 0) :=
  ⟨[], by simp, fun _ => rfl⟩

private theorem UniformPinned.sum {ι : Type*} {b t : ℕ} {s : Finset ι}
    {F : ι → ℕ → PowerSeries ℚ} (hF : ∀ a ∈ s, UniformPinned b t (F a)) :
    UniformPinned b t (fun n => ∑ a ∈ s, F a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (UniformPinned.zero b t).congr (by simp)
  | @insert a s ha ih =>
    exact ((hF a (mem_insert_self _ _)).add (ih (fun i hi => hF i (mem_insert_of_mem hi)))).congr
      (fun n => sum_insert ha)

private theorem UniformPinned.term (w : List ℕ+) (e : ℕ+) :
    UniformPinned (weight w) (weight w + (e : ℕ)) (fun n => pinnedHarmonic n w (e : ℕ)) :=
  ⟨[(1,w,e)], by simp, fun n => by simp [evalSignedPinned]⟩

private theorem UniformPinned.from_unsigned (b t : ℕ) (T : PinnedWitness)
    (hT : ∀ a ∈ T, b ≤ weight a.1 ∧ t ≤ weight a.1 + (a.2 : ℕ)) :
    UniformPinned b t (fun n => evalPinnedWitness n T) := by
  refine ⟨T.map fun (w,e) => (1,w,e), ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨w,e⟩, he, rfl⟩ := List.mem_map.mp ha
    exact hT (w,e) he
  · clear hT
    intro n
    induction T with
    | nil => rfl
    | cons a T ih =>
      obtain ⟨w,e⟩ := a
      change pinnedHarmonic n w (e : ℕ) + evalPinnedWitness n T =
        C (1 : ℚ) * pinnedHarmonic n w (e : ℕ) + _
      change evalPinnedWitness n T = _ at ih
      rw [map_one, one_mul, ih]

private theorem UniformPinned.mul_terms (a b : List ℕ+) (c d : ℕ+) :
    UniformPinned (weight a + weight b + 1) (weight a + (c : ℕ) + weight b + (d : ℕ))
      (fun n => pinnedHarmonic n a (c : ℕ) * pinnedHarmonic n b (d : ℕ)) := by
  obtain ⟨T,hT,hE⟩ := pinnedHarmonic_mul_exists a b c.pos d.pos
  apply (UniformPinned.from_unsigned _ _ T ?_).congr hE
  intro u hu
  obtain ⟨he,hcap,_⟩ := hT u hu
  have hc := c.pos
  have hd := d.pos
  exact ⟨by omega, by omega⟩

private theorem UniformPinned.eval_mul_term (T : SignedPinned) (b t : ℕ)
    (hT : ∀ a ∈ T, b ≤ weight a.2.1 ∧ t ≤ weight a.2.1 + (a.2.2 : ℕ))
    (v : List ℕ+) (d : ℕ+) :
    UniformPinned (b + weight v + 1) (t + weight v + (d : ℕ))
      (fun n => evalSignedPinned n T * pinnedHarmonic n v (d : ℕ)) := by
  induction T with
  | nil => exact (UniformPinned.zero _ _).congr (by simp [evalSignedPinned])
  | cons a T ih =>
    obtain ⟨c,w,e⟩ := a
    have hh : b ≤ weight w ∧ t ≤ weight w + (e : ℕ) := hT (c,w,e) (by simp)
    have h₁ := ((UniformPinned.mul_terms w v e d).mono
      (show b + weight v + 1 ≤ weight w + weight v + 1 by omega)
      (show t + weight v + (d : ℕ) ≤ weight w + (e : ℕ) + weight v + (d : ℕ) by omega)).scale c
    have h₂ := ih (fun a ha => hT a (List.mem_cons_of_mem _ ha))
    apply (h₁.add h₂).congr
    intro n
    simp only [evalSignedPinned, add_mul, mul_assoc]

private theorem UniformPinned.mul {b t b' t' : ℕ} {F G : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (hG : UniformPinned b' t' G) :
    UniformPinned (b + b' + 1) (t + t') (fun n => F n * G n) := by
  obtain ⟨T,hT,hE⟩ := hF
  obtain ⟨U,hU,hD⟩ := hG
  have h : UniformPinned (b + b' + 1) (t + t')
      (fun n => evalSignedPinned n T * evalSignedPinned n U) := by
    clear hE hD
    induction U with
    | nil => exact (UniformPinned.zero _ _).congr (by simp [evalSignedPinned])
    | cons a U ih =>
      obtain ⟨c,w,e⟩ := a
      have hh : b' ≤ weight w ∧ t' ≤ weight w + (e : ℕ) := hU (c,w,e) (by simp)
      have h₁ := ((UniformPinned.eval_mul_term T b t hT w e).mono
        (show b + b' + 1 ≤ b + weight w + 1 by omega)
        (show t + t' ≤ t + weight w + (e : ℕ) by omega)).scale c
      have h₂ := ih (fun a ha => hU a (List.mem_cons_of_mem _ ha))
      apply (h₁.add h₂).congr
      intro n
      simp only [evalSignedPinned, mul_add]
      ring
  exact h.congr (fun n => by rw [hE, hD])

private theorem UniformPinned.endpoint {b t : ℕ} {F : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (L : ℕ) : UniformHarmonic L b (fun n => coeff n (F n)) := by
  obtain ⟨T,hT,hE⟩ := hF
  refine ⟨T.map fun (c,w,_) => (c,w), ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨c,w,e⟩,he,rfl⟩ := List.mem_map.mp ha
    exact (hT (c,w,e) he).1
  · intro n _ ho
    change coeff n (F n) = _
    rw [hE]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast ho.pos.ne'
    clear hE hT
    induction T with
    | nil => exact map_zero _
    | cons a T ih =>
      obtain ⟨c,w,e⟩ := a
      change coeff n (C (c : ℚ) * pinnedHarmonic n w (e : ℕ) + evalSignedPinned n T) =
        (c : ℚ) * h n w + _
      rw [map_add, coeff_C_mul, zz00 _ _ _ ho.pos,
        show pinWeight n n = 1 from div_self hn, one_pow, one_mul, ih]
      rfl

private theorem UniformPinned.interior {b t : ℕ} {F : ℕ → PowerSeries ℚ}
    (hF : UniformPinned b t F) (L : ℕ) (v : List ℕ+) (j : ℕ) :
    UniformHarmonic L (t + weight v + j)
      (fun n => ∑ k ∈ Ico 1 n, pinWeight n k ^ j * H n k v * coeff k (F n)) := by
  obtain ⟨T,hT,hE⟩ := hF
  have hh : UniformHarmonic L (t + weight v + j)
      (fun n => ∑ k ∈ Ico 1 n, pinWeight n k ^ j * H n k v * coeff k (evalSignedPinned n T)) := by
    clear hE
    induction T with
    | nil => exact (UniformHarmonic.zero _ _).congr (by simp [evalSignedPinned])
    | cons a T ih =>
      obtain ⟨c,w,e⟩ := a
      have ht : t ≤ weight w + (e : ℕ) := (hT (c,w,e) (by simp)).2
      have h₁ := ((uniform_pinned_interior_word L w v e j).mono
        (show t + weight v + j ≤ weight w + weight v + (e : ℕ) + j by omega)).scale c
      have h₂ := ih (fun a ha => hT a (List.mem_cons_of_mem _ ha))
      apply (h₁.add h₂).congr
      intro n _ _
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      simp only [evalSignedPinned, map_add, coeff_C_mul,
        zz00 _ _ _ (mem_Ico.mp hk).1]
      ring
  exact hh.congr (fun n _ _ => by simp only [hE])

end AperyPinnedBounds

/-! ### Uniform Apéry expansions -/

section UniformApery

open PowerSeries Finset

private def SeriesEqThrough (L : ℕ) (F G : PowerSeries ℚ) : Prop :=
  ∀ k ≤ L, coeff k F = coeff k G

private theorem SeriesEqThrough.mul {L : ℕ} {F G U V : PowerSeries ℚ}
    (h₁ : SeriesEqThrough L F G) (h₂ : SeriesEqThrough L U V) : SeriesEqThrough L (F * U) (G * V) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h₁ ij.1 (by omega), h₂ ij.2 (by omega)]

private theorem SeriesEqThrough.pow {L : ℕ} {F G : PowerSeries ℚ}
    (h : SeriesEqThrough L F G) (j : ℕ) : SeriesEqThrough L (F ^ j) (G ^ j) := by
  induction j with
  | zero => intro k hk; rw [pow_zero, pow_zero]
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem weight_replicate_letter (a : ℕ+) (j : ℕ) :
    weight (List.replicate j a) = j * (a : ℕ) := by
  induction j with
  | zero => simp [weight]
  | succ j ih => rw [List.replicate_succ, weight_cons, ih, Nat.succ_mul, Nat.add_comm]

private noncomputable def aperyPinnedTerm (n : ℕ) (s : ℤ) (j : ℕ) : PowerSeries ℚ :=
  C (((-1 : ℤ) ^ j : ℤ) : ℚ) *
    (pinnedHarmonic n (List.replicate j 2) 1 + C (s : ℚ) * pinnedHarmonic n (List.replicate j 2) 2)

private noncomputable def aperyPinnedTail (L b : ℕ) (s : ℤ) (n : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Ico b L, aperyPinnedTerm n s j

private theorem zz03 (L b : ℕ) (s : ℤ) :
    UniformPinned (2 * b) (2 * b + 1) (aperyPinnedTail L b s) := by
  apply UniformPinned.sum
  intro j hj
  have hb := (mem_Ico.mp hj).1
  let w := List.replicate j (2 : ℕ+)
  have hw : weight w = 2 * j := by
    change weight (List.replicate j (2 : ℕ+)) = 2 * j
    rw [weight_replicate_letter]
    change j * 2 = 2 * j
    omega
  have h1 := (UniformPinned.term w 1).mono (show 2 * b ≤ weight w by omega)
    (show 2 * b + 1 ≤ weight w + ((1 : ℕ+) : ℕ) by change _ ≤ weight w + 1; omega)
  have h2 := (UniformPinned.term w 2).mono (show 2 * b ≤ weight w by omega)
    (show 2 * b + 1 ≤ weight w + ((2 : ℕ+) : ℕ) by change _ ≤ weight w + 2; omega)
  exact (h1.add (h2.scale s)).scale ((-1 : ℤ) ^ j)

private theorem aperyPhi_eqThrough (n L : ℕ) (s : ℤ) :
    SeriesEqThrough L (aperyPhi n (s : ℚ)) (aperyPinnedTail L 0 s n) := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [coeff_aperyPhi, if_true, aperyPinnedTail, map_sum, aperyPinnedTerm,
      coeff_C_mul, map_add, coeff_zero_pinnedHarmonic, mul_zero, add_zero, sum_const_zero]
  · rw [aperyPhi_coeff_pos _ _ hk0, aperySignedFactor, aperyP_eq_sum n k L (by omega)]
    simp only [aperyPinnedTail, Nat.Ico_zero_eq_range, map_sum, aperyPinnedTerm, coeff_C_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, map_add, zz00 _ _ _ hk0,
      pow_one, mul_sum]
    apply sum_congr rfl
    intro j _
    ring

private def aperyQTail (L b n k : ℕ) : ℚ :=
  ∑ j ∈ Ico b L, (-1 : ℚ) ^ j * H n k (List.replicate j 1)

private theorem aperyQ_eq_tail (n k L : ℕ) (hk : k - 1 < L) :
    aperyQ n k = aperyQTail L 0 n k := by
  rw [aperyQ_eq_sum n k L hk, aperyQTail, Nat.Ico_zero_eq_range]

private noncomputable def aperyInteriorTerm (Q : ℕ → ℕ → ℚ) (j : ℕ)
    (F : ℕ → PowerSeries ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Ico 1 n, pinWeight n k ^ j * Q n k * coeff k (F n)

private theorem uniform_aperyInteriorTerm {a t : ℕ} {F : ℕ → PowerSeries ℚ}
    (hF : UniformPinned a t F) (L b j : ℕ) :
    UniformHarmonic L (t + b + j) (aperyInteriorTerm (aperyQTail L b) j F) := by
  have hh : UniformHarmonic L (t + b + j) (fun n =>
      ∑ i ∈ Ico b L, (-1 : ℚ) ^ i *
        ∑ k ∈ Ico 1 n, pinWeight n k ^ j * H n k (List.replicate i 1) * coeff k (F n)) := by
    apply UniformHarmonic.sum
    intro i hi
    have hw : weight (List.replicate i (1 : ℕ+)) = i := by
      rw [weight_replicate_letter, PNat.one_coe, Nat.mul_one]
    have h := ((hF.interior L (List.replicate i 1) j).mono (show t + b + j ≤ t + weight (List.replicate i (1 : ℕ+)) + j by rw [hw]; have := (mem_Ico.mp hi).1; omega)).scale
      ((-1 : ℤ) ^ i)
    apply h.congr
    intro n _ _
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply hh.congr
  intro n _ _
  unfold aperyInteriorTerm aperyQTail
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

private theorem uniform_aperyUInterior (L j a t : ℕ)
    (hF : UniformPinned a t (fun n => aperyPinnedTail L 0 1 n ^ j)) :
    UniformHarmonic L (t + 1) (fun n => aperyUInterior n j) := by
  apply (uniform_aperyInteriorTerm hF L 0 1).congr
  intro n hn _
  unfold aperyUInterior aperyInteriorTerm
  apply sum_congr rfl
  intro k hk
  have hkl := (mem_Ico.mp hk).2
  have hc := (aperyPhi_eqThrough n L 1).pow j k (by omega)
  rw [Int.cast_one] at hc
  rw [aperyQ_eq_tail n k L (by omega), hc, pow_one]

private theorem uniform_aperyVInterior (L j a t : ℕ)
    (hF : UniformPinned a t (fun n => aperyPinnedTail L 0 (-1) n ^ j)) :
    UniformHarmonic L t (fun n => aperyVInterior n j) := by
  have h₁ := uniform_aperyInteriorTerm hF L 0 0
  have h₂ := ((uniform_aperyInteriorTerm hF L 0 1).mono (show t ≤ t + 0 + 1 by omega)).scale (-1)
  apply (h₁.add h₂).congr
  intro n hn _
  unfold aperyVInterior aperyInteriorTerm
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, pow_zero, pow_one, one_mul]
  rw [← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hkl := (mem_Ico.mp hk).2
  have hc := (aperyPhi_eqThrough n L (-1)).pow j k (by omega)
  rw [Int.cast_neg, Int.cast_one] at hc
  rw [aperyQ_eq_tail n k L (by omega), hc]
  ring

private theorem uniform_aperyP_sub_one (L : ℕ) (hL : 0 < L) :
    UniformHarmonic L 2 (fun n => aperyP n n - 1) := by
  let F := fun (i n : ℕ) => (-1 : ℚ) ^ (i + 1) * h n (List.replicate (i + 1) 2)
  have hh : UniformHarmonic L 2 (fun n => ∑ i ∈ range (L - 1), F i n) := by
    apply UniformHarmonic.sum
    intro i _
    have hw : 2 ≤ weight (List.replicate (i + 1) (2 : ℕ+)) := by
      rw [weight_replicate_letter]; change 2 ≤ (i + 1) * 2; omega
    apply (((UniformHarmonic.word L _).mono hw).scale ((-1 : ℤ) ^ (i + 1))).congr
    intro n _ _
    simp only [F, Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply hh.congr
  intro n hn ho
  rw [aperyP_eq_sum n n L (by have := ho.pos; omega)]
  conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), sum_range_succ']
  simp only [pow_zero, List.replicate_zero, H_nil, one_mul, add_sub_cancel_right]
  rfl

private theorem uniform_aperyEndpoint_pow (L j b t : ℕ) (s : ℤ)
    (hF : UniformPinned b t (fun n => aperyPinnedTail L 0 s n ^ j)) :
    UniformHarmonic L b (fun n => coeff n (aperyPhi n (s : ℚ) ^ j)) := by
  apply (hF.endpoint L).congr
  exact fun n hn _ => (aperyPhi_eqThrough n L s).pow j n hn

private theorem uniform_registered_u_sub_seven (L : ℕ) (hL : 0 < L) :
    UniformHarmonic L 1 (fun n => OMA.S_oeis_a364118.u n - 7) := by
  have h1 := zz03 L 0 1
  have h2 := h1.mul h1
  have h3 := h2.mul h1
  have hP := ((uniform_aperyP_sub_one L hL).mono (by decide : 1 ≤ 2)).scale 6
  have hu1 := ((uniform_aperyUInterior L 1 0 1 (by simpa only [pow_one] using h1)).mono (by decide : 1 ≤ 2)).scale 3
  have hu2 := ((uniform_aperyUInterior L 2 1 2 (by simpa only [pow_two] using h2)).mono (by decide : 1 ≤ 3)).scale (-3)
  have he2 := (uniform_aperyEndpoint_pow L 2 1 2 1 (by simpa only [pow_two] using h2)).scale (-3)
  have hu3 := (uniform_aperyUInterior L 3 2 3 (by simpa only [pow_succ, pow_zero, one_mul] using h3)).mono (by decide : 1 ≤ 4)
  have he3 := (uniform_aperyEndpoint_pow L 3 2 3 1 (by simpa only [pow_succ, pow_zero, one_mul] using h3)).mono (by decide : 1 ≤ 2)
  apply (((((hP.add hu1).add hu2).add he2).add hu3).add he3).congr
  intro n hn ho
  rw [registered_u_apery_support n ho]
  push_cast
  ring

private theorem uniform_registered_u_pred_sub_one (L : ℕ) :
    UniformHarmonic L 1 (fun n => OMA.S_oeis_a364118.u (n - 1) - 1) := by
  have h1 := zz03 L 0 (-1)
  have h2 := h1.mul h1
  have h3 := h2.mul h1
  have hv1 := (uniform_aperyVInterior L 1 0 1 (by simpa only [pow_one] using h1)).scale 3
  have hv2 := ((uniform_aperyVInterior L 2 1 2 (by simpa only [pow_two] using h2)).mono (by decide : 1 ≤ 2)).scale 3
  have hv3 := (uniform_aperyVInterior L 3 2 3 (by simpa only [pow_succ, pow_zero, one_mul] using h3)).mono (by decide : 1 ≤ 3)
  apply ((hv1.add hv2).add hv3).congr
  intro n _ ho
  rw [registered_u_pred_apery_support n ho.pos]
  push_cast
  ring

theorem registered_u_sub_seven_witness (L : ℕ) (hL : 0 < L) :
    ∃ T : SignedWitness, (∀ t ∈ T, t.2 ≠ []) ∧
      ∀ n ≤ L, Odd n → OMA.S_oeis_a364118.u n - 7 = evalHarmonicWitness n T := by
  obtain ⟨T,hT,he⟩ := uniform_registered_u_sub_seven L hL
  refine ⟨T, ?_, he⟩
  intro t ht h
  have hh := hT t ht
  rw [h] at hh
  contradiction

theorem registered_u_pred_sub_one_witness (L : ℕ) :
    ∃ T : SignedWitness, (∀ t ∈ T, t.2 ≠ []) ∧
      ∀ n ≤ L, Odd n → OMA.S_oeis_a364118.u (n - 1) - 1 = evalHarmonicWitness n T := by
  obtain ⟨T,hT,he⟩ := uniform_registered_u_pred_sub_one L
  refine ⟨T, ?_, he⟩
  intro t ht h
  have hh := hT t ht
  rw [h] at hh
  contradiction

end UniformApery

/-! ### Basic Apéry convolutions and endpoint rows -/

section AperyConvolutionRows

open PowerSeries

private theorem pin_C_mul (n : ℕ) (c : ℚ) (F : PowerSeries ℚ) :
    pin n (C c * F) = C c * pin n F := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_pin, coeff_C_mul]
  ring

private theorem pin_geo_pinned (n : ℕ) (w : List ℕ+) (a : ℕ+) :
    pin n (positiveGeometric * pinnedHarmonic n w (a : ℕ)) =
      pinnedHarmonic n (w ++ [a]) 1 := by
  rw [← zz04, pin_pinnedHarmonic]

theorem apery_pinned_C11 (n : ℕ) :
    pinnedHarmonic n [] 1 * pinnedHarmonic n [] 1 =
      C (2 : ℚ) * pinnedHarmonic n [1] 1 := by
  rw [zz06 n [] [] 0 0, pin_add, pinnedHarmonic_nil_zero,
    mul_comm (pinnedHarmonic n [] 1) positiveGeometric]
  have h : pin n (positiveGeometric * pinnedHarmonic n [] 1) = pinnedHarmonic n [1] 1 :=
    pin_geo_pinned n [] 1
  rw [h, map_ofNat]
  ring

theorem apery_pinned_C21 (n : ℕ) :
    pinnedHarmonic n [] 2 * pinnedHarmonic n [] 1 =
      pinnedHarmonic n [2] 1 + C (2 : ℚ) * pinnedHarmonic n [1] 2 := by
  rw [zz06 n [] [] 1 0, pin_add, apery_pinned_C11, pin_C_mul,
    pin_pinnedHarmonic, pinnedHarmonic_nil_zero, mul_comm (pinnedHarmonic n [] 2) positiveGeometric]
  have h : pin n (positiveGeometric * pinnedHarmonic n [] 2) = pinnedHarmonic n [2] 1 :=
    pin_geo_pinned n [] 2
  rw [h, add_comm]

theorem apery_pinned_C22 (n : ℕ) :
    pinnedHarmonic n [] 2 * pinnedHarmonic n [] 2 =
      C (2 : ℚ) * pinnedHarmonic n [2] 2 + C (4 : ℚ) * pinnedHarmonic n [1] 3 := by
  rw [zz06 n [] [] 1 1, pin_add,
    mul_comm (pinnedHarmonic n [] 1) (pinnedHarmonic n [] 2), apery_pinned_C21, pin_add, pin_C_mul,
    pin_pinnedHarmonic, pin_pinnedHarmonic]
  simp only [map_ofNat]
  ring

private theorem apery_singleton_C11 (n : ℕ) (a : ℕ+) :
    pinnedHarmonic n [a] 1 * pinnedHarmonic n [] 1 =
      pin n (positiveGeometric * (pinnedHarmonic n [] (a : ℕ) * pinnedHarmonic n [] 1)) +
        pinnedHarmonic n [a, 1] 1 := by
  have hz : pinnedHarmonic n [a] 0 = positiveGeometric * pinnedHarmonic n [] (a : ℕ) :=
    zz04 n [] a
  rw [zz06 n [a] [] 0 0, pin_add, hz, mul_assoc, pinnedHarmonic_nil_zero,
    mul_comm (pinnedHarmonic n [a] 1) positiveGeometric]
  have h : pin n (positiveGeometric * pinnedHarmonic n [a] 1) = pinnedHarmonic n [a, 1] 1 :=
    pin_geo_pinned n [a] 1
  rw [h]

theorem apery_pinned_B11 (n : ℕ) :
    pinnedHarmonic n [1] 1 * pinnedHarmonic n [] 1 = C (3 : ℚ) * pinnedHarmonic n [1, 1] 1 := by
  rw [apery_singleton_C11]
  change pin n (positiveGeometric * (pinnedHarmonic n [] 1 * pinnedHarmonic n [] 1)) + _ = _
  rw [apery_pinned_C11, mul_left_comm, pin_C_mul]
  have h : pin n (positiveGeometric * pinnedHarmonic n [1] 1) = pinnedHarmonic n [1, 1] 1 :=
    pin_geo_pinned n [1] 1
  rw [h]
  simp only [map_ofNat]
  ring

theorem apery_pinned_A11 (n : ℕ) :
    pinnedHarmonic n [2] 1 * pinnedHarmonic n [] 1 =
      C (2 : ℚ) * pinnedHarmonic n [2, 1] 1 + C (2 : ℚ) * pinnedHarmonic n [1, 2] 1 := by
  rw [apery_singleton_C11]
  change pin n (positiveGeometric * (pinnedHarmonic n [] 2 * pinnedHarmonic n [] 1)) + _ = _
  rw [apery_pinned_C21, mul_add, pin_add, mul_left_comm, pin_C_mul]
  have h₁ : pin n (positiveGeometric * pinnedHarmonic n [2] 1) = pinnedHarmonic n [2, 1] 1 :=
    pin_geo_pinned n [2] 1
  have h₂ : pin n (positiveGeometric * pinnedHarmonic n [1] 2) = pinnedHarmonic n [1, 2] 1 :=
    pin_geo_pinned n [1] 2
  rw [h₁, h₂]
  simp only [map_ofNat]
  ring

private noncomputable def singletonEndpoint (n : ℕ) (a : ℕ+) (c d : ℕ) : ℚ :=
  coeff n (pinnedHarmonic n [a] c * pinnedHarmonic n [] d)

private theorem coeff_endpoint_pin (n : ℕ) (hn : 0 < n) (F : PowerSeries ℚ) :
    coeff n (pin n F) = coeff n F := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [coeff_pin, show pinWeight n n = 1 from div_self hn0, one_mul]

private theorem coeff_endpoint_pinned (n : ℕ) (hn : 0 < n) (w : List ℕ+) (e : ℕ) :
    coeff n (pinnedHarmonic n w e) = h n w := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [zz00 _ _ _ hn, show pinWeight n n = 1 from div_self hn0, one_pow, one_mul]
  rfl

private theorem singletonEndpoint_left_succ (n : ℕ) (hn : 0 < n) (a b : ℕ+) :
    singletonEndpoint n a ((b : ℕ) + 1) 1 =
      singletonEndpoint n a (b : ℕ) 1 + h n [a, b + 1] := by
  unfold singletonEndpoint
  rw [zz06 n [a] [] (b : ℕ) 0, pin_add, map_add, coeff_endpoint_pin n hn,
    pinnedHarmonic_nil_zero, mul_comm (pinnedHarmonic n [a] ((b : ℕ) + 1)) positiveGeometric]
  have he : pin n (positiveGeometric * pinnedHarmonic n [a] ((b : ℕ) + 1)) =
      pinnedHarmonic n [a, b + 1] 1 := by
    have hp := pin_geo_pinned n [a] (b + 1)
    simpa only [PNat.add_coe, PNat.one_coe, List.cons_append, List.nil_append] using hp
  rw [he, coeff_endpoint_pinned n hn]

private theorem singletonEndpoint_succ_two (n : ℕ) (hn : 0 < n) (a : ℕ+) (c : ℕ) :
    singletonEndpoint n a (c + 1) 2 =
      singletonEndpoint n a c 2 + singletonEndpoint n a (c + 1) 1 := by
  unfold singletonEndpoint
  rw [zz06 n [a] [] c 1, coeff_endpoint_pin n hn, map_add]

private theorem singletonEndpoint_one_two (n : ℕ) (hn : 0 < n) (a : ℕ+) :
    singletonEndpoint n a 1 2 = singletonEndpoint n a 1 1 +
      coeff n (positiveGeometric * (pinnedHarmonic n [] (a : ℕ) * pinnedHarmonic n [] 2)) := by
  have hz : pinnedHarmonic n [a] 0 = positiveGeometric * pinnedHarmonic n [] (a : ℕ) :=
    zz04 n [] a
  unfold singletonEndpoint
  rw [zz06 n [a] [] 0 1, coeff_endpoint_pin n hn, map_add, hz, mul_assoc, add_comm]

theorem apery_endpoint_A_rows (n : ℕ) (hn : 0 < n) :
    let A := singletonEndpoint n 2
    A 1 1 = 2*h n [1,2] + 2*h n [2,1] ∧
    A 2 1 = A 1 1 + h n [2,2] ∧
    A 1 2 = A 1 1 + (2*h n [2,2] + 4*h n [1,3]) ∧
    A 2 2 = A 1 2 + A 2 1 := by
  dsimp only
  refine ⟨?_, singletonEndpoint_left_succ n hn 2 1, ?_, singletonEndpoint_succ_two n hn 2 1⟩
  · unfold singletonEndpoint
    rw [apery_pinned_A11, map_add, coeff_C_mul, coeff_C_mul,
      coeff_endpoint_pinned n hn, coeff_endpoint_pinned n hn]
    ring
  · rw [singletonEndpoint_one_two n hn 2]
    change _ + coeff n (positiveGeometric * (pinnedHarmonic n [] 2 * pinnedHarmonic n [] 2)) = _
    rw [apery_pinned_C22, mul_add, mul_left_comm positiveGeometric, mul_left_comm positiveGeometric,
      map_add, coeff_C_mul, coeff_C_mul]
    have h₁ : positiveGeometric * pinnedHarmonic n [2] 2 = pinnedHarmonic n [2,2] 0 :=
      (zz04 n [2] 2).symm
    have h₂ : positiveGeometric * pinnedHarmonic n [1] 3 = pinnedHarmonic n [1,3] 0 :=
      (zz04 n [1] 3).symm
    rw [h₁, h₂, coeff_endpoint_pinned n hn, coeff_endpoint_pinned n hn]

theorem apery_endpoint_B_rows (n : ℕ) (hn : 0 < n) :
    let B := singletonEndpoint n 1
    B 1 1 = 3*h n [1,1] ∧ B 2 1 = B 1 1 + h n [1,2] ∧ B 3 1 = B 2 1 + h n [1,3] ∧
    B 1 2 = B 1 1 + (h n [2,1] + 2*h n [1,2]) ∧
    B 2 2 = B 1 2 + B 2 1 ∧ B 3 2 = B 2 2 + B 3 1 := by
  dsimp only
  refine ⟨?_, singletonEndpoint_left_succ n hn 1 1, singletonEndpoint_left_succ n hn 1 2,
    ?_, singletonEndpoint_succ_two n hn 1 1, singletonEndpoint_succ_two n hn 1 2⟩
  · unfold singletonEndpoint
    rw [apery_pinned_B11, coeff_C_mul, coeff_endpoint_pinned n hn]
  · rw [singletonEndpoint_one_two n hn 1]
    change _ + coeff n (positiveGeometric * (pinnedHarmonic n [] 1 * pinnedHarmonic n [] 2)) = _
    rw [mul_comm (pinnedHarmonic n [] 1) (pinnedHarmonic n [] 2), apery_pinned_C21,
      mul_add, mul_left_comm positiveGeometric (C (2 : ℚ)), map_add, coeff_C_mul]
    have h₁ : positiveGeometric * pinnedHarmonic n [2] 1 = pinnedHarmonic n [2,1] 0 :=
      (zz04 n [2] 1).symm
    have h₂ : positiveGeometric * pinnedHarmonic n [1] 2 = pinnedHarmonic n [1,2] 0 :=
      (zz04 n [1] 2).symm
    rw [h₁, h₂, coeff_endpoint_pinned n hn, coeff_endpoint_pinned n hn]

end AperyConvolutionRows

/-! ### Gamma witnesses and endpoint contributions -/

section AperyGamma

open PowerSeries Finset

private def UniformGamma (L : ℕ) (g : ℤ) (F : ℕ → ℚ) : Prop :=
  ∃ T : SignedWitness, (∀ t ∈ T, t.2 ≠ []) ∧ witnessGamma T = g ∧
    ∀ n ≤ L, Odd n → F n = evalHarmonicWitness n T

private theorem witnessGamma_append (T U : SignedWitness) :
    witnessGamma (T ++ U) = witnessGamma T + witnessGamma U := by
  simp only [witnessGamma, List.map_append, List.sum_append]

private theorem witnessGamma_scale (c : ℤ) (T : SignedWitness) :
    witnessGamma (T.map fun (d,w) => (c*d,w)) = c * witnessGamma T := by
  induction T with
  | nil => simp [witnessGamma]
  | cons a T ih =>
    obtain ⟨d,w⟩ := a
    change (c*d)*Gamma w + witnessGamma (T.map _) = c*(d*Gamma w + witnessGamma T)
    rw [ih]
    ring

private theorem UniformGamma.congr {L : ℕ} {g : ℤ} {F G : ℕ → ℚ}
    (hF : UniformGamma L g F) (he : ∀ n ≤ L, Odd n → G n = F n) : UniformGamma L g G := by
  obtain ⟨T,hT,hγ,hE⟩ := hF
  exact ⟨T,hT,hγ,fun n hn ho => (he n hn ho).trans (hE n hn ho)⟩

private theorem UniformGamma.add {L : ℕ} {g j : ℤ} {F G : ℕ → ℚ}
    (hF : UniformGamma L g F) (hG : UniformGamma L j G) :
    UniformGamma L (g+j) (fun n => F n + G n) := by
  obtain ⟨T,hT,hγ,hE⟩ := hF
  obtain ⟨U,hU,hδ,hD⟩ := hG
  refine ⟨T ++ U, fun t ht => (List.mem_append.mp ht).elim (hT t) (hU t),
    by rw [witnessGamma_append, hγ, hδ], ?_⟩
  intro n hn ho
  change F n + G n = _
  rw [evalHarmonicWitness_append, hE n hn ho, hD n hn ho]

private theorem UniformGamma.scale {L : ℕ} {g : ℤ} {F : ℕ → ℚ}
    (hF : UniformGamma L g F) (c : ℤ) : UniformGamma L (c*g) (fun n => (c : ℚ)*F n) := by
  obtain ⟨T,hT,hγ,hE⟩ := hF
  refine ⟨T.map fun (d,w) => (c*d,w), ?_, by rw [witnessGamma_scale, hγ], ?_⟩
  · intro t ht
    obtain ⟨⟨d,w⟩,h,rfl⟩ := List.mem_map.mp ht
    exact hT (d,w) h
  · intro n hn ho
    change (c : ℚ) * F n = _
    rw [evalHarmonicWitness_scale, hE n hn ho]

private theorem UniformHarmonic.gamma_zero {L : ℕ} {F : ℕ → ℚ}
    (hF : UniformHarmonic L 4 F) : UniformGamma L 0 F := by
  obtain ⟨T,hT,hE⟩ := hF
  refine ⟨T, ?_, ?_, hE⟩
  · intro t ht he
    have hh := hT t ht
    rw [he] at hh
    contradiction
  · clear hE
    induction T with
    | nil => rfl
    | cons a T ih =>
      change a.1 * Gamma a.2 + witnessGamma T = 0
      rw [Gamma_zero_of_weight_ge_four (hT a (by simp)), mul_zero, zero_add]
      exact ih (fun t ht => hT t (List.mem_cons_of_mem _ ht))

private noncomputable def aperyBase (s : ℤ) (n : ℕ) : PowerSeries ℚ :=
  pinnedHarmonic n [] 1 + C (s : ℚ) * pinnedHarmonic n [] 2

private noncomputable def aperyCorrection (s : ℤ) (n : ℕ) : PowerSeries ℚ :=
  -(pinnedHarmonic n [2] 1 + C (s : ℚ) * pinnedHarmonic n [2] 2)

private theorem aperyBase_bounds (s : ℤ) : UniformPinned 0 1 (aperyBase s) := by
  exact (UniformPinned.term [] 1).add (((UniformPinned.term [] 2).mono (by decide) (by decide)).scale s)

private theorem aperyPinnedTail_zero_split {L : ℕ} (hL : 1 ≤ L) (s : ℤ) (n : ℕ) :
    aperyPinnedTail L 0 s n = aperyBase s n + aperyPinnedTail L 1 s n := by
  unfold aperyPinnedTail
  rw [← sum_Ico_consecutive _ (by decide : 0 ≤ 1) hL]
  simp [aperyPinnedTerm, aperyBase]

private theorem aperyPinnedTail_one_split {L : ℕ} (hL : 2 ≤ L) (s : ℤ) (n : ℕ) :
    aperyPinnedTail L 1 s n = aperyCorrection s n + aperyPinnedTail L 2 s n := by
  unfold aperyPinnedTail
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 2) hL]
  simp [aperyPinnedTerm, aperyCorrection]

private theorem aperyBase_plus_sq (n : ℕ) :
    aperyBase 1 n ^ 2 = C (2 : ℚ) * pinnedHarmonic n [1] 1 +
      C (4 : ℚ) * pinnedHarmonic n [1] 2 + C (4 : ℚ) * pinnedHarmonic n [1] 3 +
      C (2 : ℚ) * pinnedHarmonic n [2] 1 + C (2 : ℚ) * pinnedHarmonic n [2] 2 := by
  simp only [aperyBase, Int.cast_one, map_one, one_mul, map_ofNat]
  have h11 := apery_pinned_C11 n
  have h21 := apery_pinned_C21 n
  have h22 := apery_pinned_C22 n
  simp only [map_ofNat] at h11 h21 h22
  linear_combination h11 + 2 * h21 + h22

private theorem apery_U2_endpoint_low (n : ℕ) (hn : 0 < n) :
    -3 * coeff n (aperyBase 1 n ^ 2 + 2 * (aperyBase 1 n * aperyCorrection 1 n)) =
      -30*h n [1]-12*h n [2]+60*h n [1,2]+60*h n [2,1]+36*h n [2,2]+48*h n [1,3] := by
  rcases apery_endpoint_A_rows n hn with ⟨h11,h21,h12,h22⟩
  have hmain : coeff n (aperyBase 1 n * aperyCorrection 1 n) =
      -(singletonEndpoint n 2 1 1 + singletonEndpoint n 2 1 2 +
        singletonEndpoint n 2 2 1 + singletonEndpoint n 2 2 2) := by
    have he : aperyBase 1 n * aperyCorrection 1 n =
      -(pinnedHarmonic n [2] 1 * pinnedHarmonic n [] 1 + pinnedHarmonic n [2] 1 * pinnedHarmonic n [] 2 +
        pinnedHarmonic n [2] 2 * pinnedHarmonic n [] 1 + pinnedHarmonic n [2] 2 * pinnedHarmonic n [] 2) := by
      simp only [aperyBase, aperyCorrection, Int.cast_one, map_one, one_mul]
      ring
    rw [he]
    simp only [map_neg,map_add,singletonEndpoint]
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) by rw [map_ofNat], map_add, coeff_C_mul, hmain,
    aperyBase_plus_sq n]
  simp only [map_add, coeff_C_mul, coeff_endpoint_pinned n hn, h22, h21, h12, h11]
  ring

private theorem apery_U3_endpoint_low (n : ℕ) (hn : 0 < n) :
    coeff n (aperyBase 1 n ^ 3) =
      96*h n [1,1]+60*h n [1,2]+30*h n [2,1]+24*h n [1,3]+12*h n [2,2] := by
  rcases apery_endpoint_A_rows n hn with ⟨ha11,ha21,ha12,ha22⟩
  rcases apery_endpoint_B_rows n hn with ⟨hb11,hb21,hb31,hb12,hb22,hb32⟩
  have step (w : List ℕ+) (e : ℕ) :
      coeff n (pinnedHarmonic n w e * aperyBase 1 n) =
        coeff n (pinnedHarmonic n w e * pinnedHarmonic n [] 1) +
        coeff n (pinnedHarmonic n w e * pinnedHarmonic n [] 2) := by
    simp only [aperyBase, Int.cast_one, map_one, one_mul, mul_add, map_add]
  rw [pow_succ, aperyBase_plus_sq]
  simp only [add_mul, mul_assoc, map_add, coeff_C_mul, step]
  change 2*(singletonEndpoint n 1 1 1 + singletonEndpoint n 1 1 2) +
    4*(singletonEndpoint n 1 2 1 + singletonEndpoint n 1 2 2) +
    4*(singletonEndpoint n 1 3 1 + singletonEndpoint n 1 3 2) +
    2*(singletonEndpoint n 2 1 1 + singletonEndpoint n 2 1 2) +
    2*(singletonEndpoint n 2 2 1 + singletonEndpoint n 2 2 2) = _
  rw [ha22,ha21,ha12,ha11,hb32,hb31,hb22,hb21,hb12,hb11]
  ring

private theorem U2_endpoint_remainder (L : ℕ) (hL : 2 ≤ L) :
    UniformPinned 4 0 (fun n => aperyPinnedTail L 0 1 n ^ 2 -
      (aperyBase 1 n ^ 2 + 2 * (aperyBase 1 n * aperyCorrection 1 n))) := by
  have hB := aperyBase_bounds 1
  have hR := zz03 L 1 1
  have hR2 := zz03 L 2 1
  have h₁ := ((hB.mul hR2).mono (by decide : 4 ≤ 0 + 2 * 2 + 1) (Nat.zero_le _)).scale 2
  have h₂ := (hR.mul hR).mono (by decide : 4 ≤ 2 * 1 + 2 * 1 + 1) (Nat.zero_le _)
  apply (h₁.add h₂).congr
  intro n
  rw [aperyPinnedTail_zero_split (by omega : 1 ≤ L)]
  have h := aperyPinnedTail_one_split hL 1 n
  simp only [Int.cast_ofNat, map_ofNat]
  linear_combination 2 * aperyBase 1 n * h

private theorem U3_endpoint_remainder (L : ℕ) (hL : 1 ≤ L) :
    UniformPinned 4 0 (fun n => aperyPinnedTail L 0 1 n ^ 3 - aperyBase 1 n ^ 3) := by
  have hB := aperyBase_bounds 1
  have hR := zz03 L 1 1
  have h₁ := (((hB.mul hB).mul hR).mono (by decide : 4 ≤ (0+0+1)+2*1+1) (Nat.zero_le _)).scale 3
  have h₂ := ((hB.mul (hR.mul hR)).mono (by decide : 4 ≤ 0+(2*1+2*1+1)+1) (Nat.zero_le _)).scale 3
  have h₃ := ((hR.mul hR).mul hR).mono (by decide : 4 ≤ (2*1+2*1+1)+2*1+1) (Nat.zero_le _)
  apply ((h₁.add h₂).add h₃).congr
  intro n
  rw [aperyPinnedTail_zero_split hL]
  simp only [Int.cast_ofNat, map_ofNat]
  ring

private theorem gamma_U2_endpoint (L : ℕ) (hL : 2 ≤ L) :
    UniformGamma L 6 (fun n => -3 * coeff n (aperyPhi n 1 ^ 2)) := by
  have hm : UniformGamma L 6 (fun n =>
      -30*h n [1]-12*h n [2]+60*h n [1,2]+60*h n [2,1]+36*h n [2,2]+48*h n [1,3]) := by
    refine ⟨[(-30,[1]),(-12,[2]),(60,[1,2]),(60,[2,1]),(36,[2,2]),(48,[1,3])], by simp,
      by decide, ?_⟩
    intro n _ _
    norm_num [evalHarmonicWitness]
    ring
  have hr := ((U2_endpoint_remainder L hL).endpoint L).gamma_zero.scale (-3)
  apply (hm.add hr).congr
  intro n hn ho
  have he := (aperyPhi_eqThrough n L 1).pow 2 n hn
  rw [Int.cast_one] at he
  rw [he, ← apery_U2_endpoint_low n ho.pos]
  simp only [map_sub, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem gamma_U3_endpoint (L : ℕ) (hL : 1 ≤ L) :
    UniformGamma L (-6) (fun n => coeff n (aperyPhi n 1 ^ 3)) := by
  have hm : UniformGamma L (-6) (fun n =>
      96*h n [1,1]+60*h n [1,2]+30*h n [2,1]+24*h n [1,3]+12*h n [2,2]) := by
    refine ⟨[(96,[1,1]),(60,[1,2]),(30,[2,1]),(24,[1,3]),(12,[2,2])], by simp,
      by decide, ?_⟩
    intro n _ _
    norm_num [evalHarmonicWitness]
    ring
  have hr := ((U3_endpoint_remainder L hL).endpoint L).gamma_zero
  apply (hm.add hr).congr
  intro n hn ho
  have he := (aperyPhi_eqThrough n L 1).pow 3 n hn
  rw [Int.cast_one] at he
  rw [he, ← apery_U3_endpoint_low n ho.pos]
  simp only [map_sub]
  ring

/-! ### Interior precision and the low-degree terms -/

private def aperyQLow (b n k : ℕ) : ℚ := ∑ i ∈ range b, (-1 : ℚ)^i * H n k (List.replicate i 1)

private theorem aperyQLow_one : aperyQLow 1 = fun n k => H n k [] := by
  funext n k
  simp [aperyQLow]

private theorem aperyQLow_two : aperyQLow 2 = fun n k => H n k [] - H n k [1] := by
  funext n k
  norm_num [aperyQLow, sum_range_succ, sub_eq_add_neg]

private theorem aperyQLow_three : aperyQLow 3 = fun n k => H n k [] - H n k [1] + H n k [1,1] := by
  funext n k
  norm_num [aperyQLow, sum_range_succ, sub_eq_add_neg, List.replicate_succ]

private theorem aperyQTail_split {L b : ℕ} (hb : b ≤ L) (n k : ℕ) :
    aperyQTail L 0 n k = aperyQLow b n k + aperyQTail L b n k := by
  unfold aperyQTail aperyQLow
  rw [← sum_Ico_consecutive _ (Nat.zero_le b) hb, Nat.Ico_zero_eq_range]

private theorem interiorTerm_add_F (Q : ℕ → ℕ → ℚ) (j : ℕ)
    (F G : ℕ → PowerSeries ℚ) (n : ℕ) :
    aperyInteriorTerm Q j (fun n => F n + G n) n =
      aperyInteriorTerm Q j F n + aperyInteriorTerm Q j G n := by
  simp only [aperyInteriorTerm, map_add, mul_add, sum_add_distrib]

private theorem interiorTerm_sub_F (Q : ℕ → ℕ → ℚ) (j : ℕ)
    (F G : ℕ → PowerSeries ℚ) (n : ℕ) :
    aperyInteriorTerm Q j (fun n => F n - G n) n =
      aperyInteriorTerm Q j F n - aperyInteriorTerm Q j G n := by
  simp only [aperyInteriorTerm, map_sub, mul_sub, sum_sub_distrib]

private theorem interiorTerm_scale_F (Q : ℕ → ℕ → ℚ) (j : ℕ)
    (F : ℕ → PowerSeries ℚ) (c : ℚ) (n : ℕ) :
    aperyInteriorTerm Q j (fun n => C c * F n) n = c * aperyInteriorTerm Q j F n := by
  unfold aperyInteriorTerm
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [coeff_C_mul]
  ring

private theorem interiorTerm_add_Q (Q R : ℕ → ℕ → ℚ) (j : ℕ)
    (F : ℕ → PowerSeries ℚ) (n : ℕ) :
    aperyInteriorTerm (fun n k => Q n k + R n k) j F n =
      aperyInteriorTerm Q j F n + aperyInteriorTerm R j F n := by
  simp only [aperyInteriorTerm, mul_add, add_mul, sum_add_distrib]

private theorem interiorTerm_sub_Q (Q R : ℕ → ℕ → ℚ) (j : ℕ)
    (F : ℕ → PowerSeries ℚ) (n : ℕ) :
    aperyInteriorTerm (fun n k => Q n k - R n k) j F n =
      aperyInteriorTerm Q j F n - aperyInteriorTerm R j F n := by
  simp only [aperyInteriorTerm, mul_sub, sub_mul, sum_sub_distrib]

private theorem interiorTerm_eq_word (n j : ℕ) (u v w : List ℕ+) (e : ℕ+)
    (he : ∀ k, H n k v * H n k u = H n k w) :
    aperyInteriorTerm (fun n k => H n k v) j (fun n => pinnedHarmonic n u (e : ℕ)) n =
      h n (w ++ [⟨(e : ℕ) + j, by have := e.pos; omega⟩]) := by
  let a : ℕ+ := ⟨(e : ℕ) + j, by have := e.pos; omega⟩
  rw [aperyInteriorTerm, h, H_snoc_sum n n w a]
  apply sum_congr rfl
  intro k hk
  rw [zz00 _ _ _ (mem_Ico.mp hk).1]
  change _ = pinWeight n k ^ ((e : ℕ) + j) * _
  rw [pow_add, ← he k]
  ring

private theorem interiorTerm_empty_left (n j : ℕ) (u : List ℕ+) (e : ℕ+) :
    aperyInteriorTerm (fun n k => H n k []) j (fun n => pinnedHarmonic n u (e : ℕ)) n =
      h n (u ++ [⟨(e : ℕ) + j, by have := e.pos; omega⟩]) :=
  interiorTerm_eq_word n j u [] u e (by simp [H_nil])

private theorem zz01 (n j : ℕ) (v : List ℕ+) (e : ℕ+) :
    aperyInteriorTerm (fun n k => H n k v) j (fun n => pinnedHarmonic n [] (e : ℕ)) n =
      h n (v ++ [⟨(e : ℕ) + j, by have := e.pos; omega⟩]) :=
  interiorTerm_eq_word n j [] v v e (by simp [H_nil])

private theorem aperyInterior_reduce {L b j a t a' t' : ℕ} (hb : b ≤ L)
    {F G : ℕ → PowerSeries ℚ}
    (hG : UniformPinned a t G) (hDiff : UniformPinned a' t' (fun n => F n - G n))
    (h₁ : 4 ≤ t + b + j) (h₂ : 4 ≤ t' + j) :
    UniformHarmonic L 4 (fun n => aperyInteriorTerm (aperyQTail L 0) j F n -
      aperyInteriorTerm (aperyQLow b) j G n) := by
  have hA := (uniform_aperyInteriorTerm hG L b j).mono h₁
  have hB := (uniform_aperyInteriorTerm hDiff L 0 j).mono (show 4 ≤ t' + 0 + j by omega)
  apply (hA.add hB).congr
  intro n _ _
  rw [interiorTerm_sub_F]
  have he : aperyInteriorTerm (aperyQTail L 0) j G n =
      aperyInteriorTerm (aperyQLow b) j G n + aperyInteriorTerm (aperyQTail L b) j G n := by
    unfold aperyInteriorTerm
    simp_rw [aperyQTail_split hb n, mul_add, add_mul, sum_add_distrib]
  rw [he]
  ring

private theorem UInterior_truncated (L n j : ℕ) (hn : n ≤ L) :
    aperyUInterior n j =
      aperyInteriorTerm (aperyQTail L 0) 1 (fun n => aperyPinnedTail L 0 1 n ^ j) n := by
  unfold aperyUInterior aperyInteriorTerm
  apply sum_congr rfl
  intro k hk
  have hkl := (mem_Ico.mp hk).2
  have h := (aperyPhi_eqThrough n L 1).pow j k (by omega)
  rw [Int.cast_one] at h
  rw [aperyQ_eq_tail n k L (by omega), h, pow_one]

private theorem VInterior_truncated (L n j : ℕ) (hn : n ≤ L) :
    aperyVInterior n j =
      aperyInteriorTerm (aperyQTail L 0) 0 (fun n => aperyPinnedTail L 0 (-1) n ^ j) n -
      aperyInteriorTerm (aperyQTail L 0) 1 (fun n => aperyPinnedTail L 0 (-1) n ^ j) n := by
  unfold aperyVInterior aperyInteriorTerm
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hkl := (mem_Ico.mp hk).2
  have h := (aperyPhi_eqThrough n L (-1)).pow j k (by omega)
  rw [Int.cast_neg, Int.cast_one] at h
  rw [aperyQ_eq_tail n k L (by omega), h]
  ring

private noncomputable def aperyLeading (n : ℕ) : PowerSeries ℚ := pinnedHarmonic n [] 1

private theorem aperyLeading_bounds : UniformPinned 0 1 aperyLeading := UniformPinned.term [] 1

private theorem aperyTail_sub_base (L : ℕ) (hL : 1 ≤ L) (s : ℤ) :
    UniformPinned 2 3 (fun n => aperyPinnedTail L 0 s n - aperyBase s n) := by
  apply (zz03 L 1 s).congr
  intro n
  rw [aperyPinnedTail_zero_split hL]
  ring

private theorem aperyTail_sq_sub_base (L : ℕ) (hL : 1 ≤ L) (s : ℤ) :
    UniformPinned 0 4 (fun n => aperyPinnedTail L 0 s n ^ 2 - aperyBase s n ^ 2) := by
  have hT := zz03 L 0 s
  have hB := aperyBase_bounds s
  have hR := aperyTail_sub_base L hL s
  apply (((hR.mul hT).mono (by decide : 0 ≤ 2+0+1) (by decide : 4 ≤ 3+1)).add
    ((hR.mul hB).mono (by decide : 0 ≤ 2+0+1) (by decide : 4 ≤ 3+1))).congr
  intro n
  ring

private theorem aperyTail_sub_leading (L : ℕ) (hL : 1 ≤ L) (s : ℤ) :
    UniformPinned 0 2 (fun n => aperyPinnedTail L 0 s n - aperyLeading n) := by
  have h₂ := (UniformPinned.term [] 2).scale s
  have hR := (zz03 L 1 s).mono (by decide : 0 ≤ 2*1) (by decide : 2 ≤ 2*1+1)
  apply (h₂.add hR).congr
  intro n
  rw [aperyPinnedTail_zero_split hL]
  unfold aperyBase aperyLeading
  change _ = C (s : ℚ) * pinnedHarmonic n [] 2 + aperyPinnedTail L 1 s n
  ring

private theorem aperyTail_sq_sub_leading (L : ℕ) (hL : 1 ≤ L) (s : ℤ) :
    UniformPinned 0 3 (fun n => aperyPinnedTail L 0 s n ^ 2 - aperyLeading n ^ 2) := by
  have hR := aperyTail_sub_leading L hL s
  have hT := zz03 L 0 s
  apply (((hR.mul hT).mono (by decide : 0 ≤ 0+0+1) (by decide : 3 ≤ 2+(2*0+1))).add
    ((hR.mul aperyLeading_bounds).mono (by decide : 0 ≤ 0+0+1) (by decide : 3 ≤ 2+1))).congr
  intro n
  ring

private theorem aperyTail_cube_sub_leading (L : ℕ) (hL : 1 ≤ L) (s : ℤ) :
    UniformPinned 0 4 (fun n => aperyPinnedTail L 0 s n ^ 3 - aperyLeading n ^ 3) := by
  have hR := aperyTail_sq_sub_leading L hL s
  have hT := zz03 L 0 s
  have hR₁ := aperyTail_sub_leading L hL s
  have hB := aperyLeading_bounds
  apply (((hR.mul hT).mono (by decide : 0 ≤ 0+0+1) (by decide : 4 ≤ 3+(2*0+1))).add
    (((hB.mul hB).mul hR₁).mono (by decide : 0 ≤ (0+0+1)+0+1) (by decide : 4 ≤ (1+1)+2))).congr
  intro n
  ring

private theorem aperyP_low_remainder (L : ℕ) (hL : 2 ≤ L) :
    UniformHarmonic L 4 (fun n => aperyP n n - 1 + h n [2]) := by
  have hh : UniformHarmonic L 4 (fun n =>
      ∑ i ∈ Ico 2 L, (-1 : ℚ) ^ i * h n (List.replicate i 2)) := by
    apply UniformHarmonic.sum
    intro i hi
    have hw : 4 ≤ weight (List.replicate i (2 : ℕ+)) := by
      rw [weight_replicate_letter]
      change 4 ≤ i * 2
      have := (mem_Ico.mp hi).1
      omega
    apply (((UniformHarmonic.word L _).mono hw).scale ((-1 : ℤ) ^ i)).congr
    intro n _ _
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply hh.congr
  intro n hn ho
  rw [aperyP_eq_sum n n L (by have := ho.pos; omega), ← Nat.Ico_zero_eq_range,
    ← sum_Ico_consecutive _ (by decide : 0 ≤ 2) hL, Nat.Ico_zero_eq_range]
  norm_num [sum_range_succ, H_nil, List.replicate_succ]
  change 1 + -h n [2] + _ - 1 + h n [2] = _
  unfold h
  ring

private theorem U1_interior_low (n : ℕ) :
    aperyInteriorTerm (aperyQLow 2) 1 (aperyBase 1) n =
      h n [2] + h n [3] - h n [1,2] - h n [1,3] := by
  have hB : aperyBase 1 = fun n => pinnedHarmonic n [] 1 + pinnedHarmonic n [] 2 := by
    funext n
    simp [aperyBase]
  rw [hB, aperyQLow_two, interiorTerm_sub_Q, interiorTerm_add_F, interiorTerm_add_F]
  have h₁ : aperyInteriorTerm (fun n k => H n k []) 1 (fun n => pinnedHarmonic n [] 1) n =
      h n [2] := zz01 n 1 [] 1
  have h₂ : aperyInteriorTerm (fun n k => H n k []) 1 (fun n => pinnedHarmonic n [] 2) n =
      h n [3] := zz01 n 1 [] 2
  have h₃ : aperyInteriorTerm (fun n k => H n k [1]) 1 (fun n => pinnedHarmonic n [] 1) n =
      h n [1,2] := zz01 n 1 [1] 1
  have h₄ : aperyInteriorTerm (fun n k => H n k [1]) 1 (fun n => pinnedHarmonic n [] 2) n =
      h n [1,3] := zz01 n 1 [1] 2
  rw [h₁,h₂,h₃,h₄]
  ring

private theorem gamma_U1 (L : ℕ) (hL : 2 ≤ L) :
    UniformGamma L (-15) (fun n => 3 * (2*aperyP n n + aperyUInterior n 1) - 6) := by
  have hm : UniformGamma L (-15) (fun n => -3*h n [2]+3*h n [3]-3*h n [1,2]-3*h n [1,3]) := by
    refine ⟨[(-3,[2]),(3,[3]),(-3,[1,2]),(-3,[1,3])], by simp, by decide, ?_⟩
    intro n _ _
    norm_num [evalHarmonicWitness]
    ring
  have hp := (aperyP_low_remainder L hL).gamma_zero.scale 6
  have hi := (aperyInterior_reduce (L := L) (j := 1) hL (aperyBase_bounds 1)
    (aperyTail_sub_base L (by omega) 1) (by decide) (by decide)).gamma_zero.scale 3
  apply ((hm.add hp).add hi).congr
  intro n hn _
  have ht : aperyUInterior n 1 = aperyInteriorTerm (aperyQTail L 0) 1 (aperyPinnedTail L 0 1) n := by
    simpa only [pow_one] using UInterior_truncated L n 1 hn
  rw [← ht, U1_interior_low]
  norm_num
  ring

private theorem leading_sq (n : ℕ) :
    aperyLeading n ^ 2 = C (2 : ℚ) * pinnedHarmonic n [1] 1 := by
  rw [aperyLeading, pow_two, apery_pinned_C11]

private theorem leading_cube (n : ℕ) :
    aperyLeading n ^ 3 = C (6 : ℚ) * pinnedHarmonic n [1,1] 1 := by
  rw [pow_succ, leading_sq, mul_assoc, aperyLeading, apery_pinned_B11, ← mul_assoc, ← map_mul]
  norm_num

private theorem gamma_U2_interior (L : ℕ) (hL : 1 ≤ L) :
    UniformGamma L (-18) (fun n => -3 * aperyUInterior n 2) := by
  have hm : UniformGamma L (-18) (fun n => -6*h n [1,2]) :=
    ⟨[(-6,[1,2])], by simp, by decide, fun n _ _ => by norm_num [evalHarmonicWitness]⟩
  have hb : UniformPinned 1 2 (fun n => aperyLeading n ^ 2) := by
    simpa only [pow_two] using aperyLeading_bounds.mul aperyLeading_bounds
  have hi := (aperyInterior_reduce (L := L) (j := 1) hL hb
    (aperyTail_sq_sub_leading L hL 1) (by decide) (by decide)).gamma_zero.scale (-3)
  apply (hm.add hi).congr
  intro n hn _
  rw [← UInterior_truncated L n 2 hn, aperyQLow_one]
  have h₁ : aperyInteriorTerm (fun n k => H n k []) 1 (fun n => aperyLeading n ^ 2) n =
      2*h n [1,2] := by
    simp_rw [leading_sq]
    rw [interiorTerm_scale_F]
    exact congrArg (2 * ·) (interiorTerm_empty_left n 1 [1] 1)
  rw [h₁]
  norm_num
  ring

private theorem gamma_U3_interior (L : ℕ) :
    UniformGamma L 0 (fun n => aperyUInterior n 3) := by
  have h := zz03 L 0 1
  exact (uniform_aperyUInterior L 3 2 3
    (by simpa only [pow_succ, pow_zero, one_mul] using (h.mul h).mul h)).gamma_zero

private theorem gamma_V3 (L : ℕ) (hL : 1 ≤ L) :
    UniformGamma L 0 (fun n => aperyVInterior n 3) := by
  have hm : UniformGamma L 0 (fun n => 6*h n [1,1,1]) :=
    ⟨[(6,[1,1,1])], by simp, by decide, fun n _ _ => by norm_num [evalHarmonicWitness]⟩
  have ha : UniformPinned 2 3 (fun n => aperyLeading n ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      (aperyLeading_bounds.mul aperyLeading_bounds).mul aperyLeading_bounds
  have hi := (aperyInterior_reduce (L := L) (j := 0) hL ha
    (aperyTail_cube_sub_leading L hL (-1)) (by decide) (by decide)).gamma_zero
  have htail := zz03 L 0 (-1)
  have hb : UniformPinned 2 3 (fun n => aperyPinnedTail L 0 (-1) n ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using (htail.mul htail).mul htail
  have hj := (uniform_aperyInteriorTerm hb L 0 1).gamma_zero.scale (-1)
  apply ((hm.add hi).add hj).congr
  intro n hn _
  rw [VInterior_truncated L n 3 hn, aperyQLow_one]
  have h₁ : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => aperyLeading n ^ 3) n =
      6*h n [1,1,1] := by
    simp_rw [leading_cube]
    rw [interiorTerm_scale_F]
    exact congrArg (6 * ·) (interiorTerm_empty_left n 0 [1,1] 1)
  rw [h₁]
  norm_num
  ring

private theorem uniformInteriorAtom (L : ℕ) (u v : List ℕ+) (e : ℕ+) (j : ℕ) :
    UniformHarmonic L (weight u + weight v + (e : ℕ) + j)
      (aperyInteriorTerm (fun n k => H n k v) j (fun n => pinnedHarmonic n u (e : ℕ))) := by
  apply (uniform_pinned_interior_word L u v e j).congr
  intro n _ _
  unfold aperyInteriorTerm
  apply sum_congr rfl
  intro k hk
  rw [zz00 _ _ _ (mem_Ico.mp hk).1]

private noncomputable def V1Low (n : ℕ) : PowerSeries ℚ :=
  aperyBase (-1) n - pinnedHarmonic n [2] 1

private theorem V1Low_bounds : UniformPinned 0 1 V1Low := by
  have h := ((UniformPinned.term [2] 1).mono (by decide : 0 ≤ weight [2])
    (by decide : 1 ≤ weight [2] + ((1 : ℕ+) : ℕ))).scale (-1)
  apply ((aperyBase_bounds (-1)).add h).congr
  intro n
  simp [V1Low, sub_eq_add_neg]

private theorem V1Low_remainder (L : ℕ) (hL : 2 ≤ L) :
    UniformPinned 0 4 (fun n => aperyPinnedTail L 0 (-1) n - V1Low n) := by
  have h₁ := (UniformPinned.term [2] 2).mono (by decide : 0 ≤ weight [2])
    (by decide : 4 ≤ weight [2] + ((2 : ℕ+) : ℕ))
  have h₂ := (zz03 L 2 (-1)).mono (by decide : 0 ≤ 2*2) (by decide : 4 ≤ 2*2+1)
  apply (h₁.add h₂).congr
  intro n
  rw [aperyPinnedTail_zero_split (by omega : 1 ≤ L), aperyPinnedTail_one_split hL]
  change _ = pinnedHarmonic n [2] 2 + _
  simp [V1Low, aperyCorrection]
  ring

private theorem aperyBase_minus_eq :
    aperyBase (-1) = fun n => pinnedHarmonic n [] 1 - pinnedHarmonic n [] 2 := by
  funext n
  simp [aperyBase, sub_eq_add_neg]

private theorem V1_base_one (n : ℕ) :
    aperyInteriorTerm (aperyQLow 2) 1 (aperyBase (-1)) n =
      h n [2] - h n [3] - h n [1,2] + h n [1,3] := by
  rw [aperyBase_minus_eq, aperyQLow_two, interiorTerm_sub_Q, interiorTerm_sub_F, interiorTerm_sub_F]
  have h₁ : aperyInteriorTerm (fun n k => H n k []) 1 (fun n => pinnedHarmonic n [] 1) n = h n [2] :=
    zz01 n 1 [] 1
  have h₂ : aperyInteriorTerm (fun n k => H n k []) 1 (fun n => pinnedHarmonic n [] 2) n = h n [3] :=
    zz01 n 1 [] 2
  have h₃ : aperyInteriorTerm (fun n k => H n k [1]) 1 (fun n => pinnedHarmonic n [] 1) n = h n [1,2] :=
    zz01 n 1 [1] 1
  have h₄ : aperyInteriorTerm (fun n k => H n k [1]) 1 (fun n => pinnedHarmonic n [] 2) n = h n [1,3] :=
    zz01 n 1 [1] 2
  rw [h₁,h₂,h₃,h₄]
  ring

private noncomputable def V1Cross (n : ℕ) : ℚ :=
  aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [2] 1) n -
    aperyInteriorTerm (fun n k => H n k [1,1]) 0 (fun n => pinnedHarmonic n [2] 1) n

private theorem V1Cross_bound (L : ℕ) : UniformHarmonic L 4 V1Cross := by
  have h₁ : UniformHarmonic L 4 (aperyInteriorTerm (fun n k => H n k [1]) 0
      (fun n => pinnedHarmonic n [2] 1)) := uniformInteriorAtom L [2] [1] 1 0
  have h₂ := ((uniformInteriorAtom L [2] [1,1] 1 0).mono (by decide :
    4 ≤ weight [2] + weight [1,1] + ((1 : ℕ+) : ℕ) + 0)).scale (-1)
  apply (h₁.add h₂).congr
  intro n _ _
  simp [V1Cross, sub_eq_add_neg]

private theorem V1_base_zero (n : ℕ) :
    aperyInteriorTerm (aperyQLow 3) 0 V1Low n =
      h n [1]-h n [2]-h n [1,1]+h n [1,2]+h n [1,1,1]-h n [1,1,2]-h n [2,1]+V1Cross n := by
  have hV : V1Low = fun n => (pinnedHarmonic n [] 1 - pinnedHarmonic n [] 2) - pinnedHarmonic n [2] 1 := by
    funext n
    rw [V1Low, aperyBase_minus_eq]
  rw [hV, aperyQLow_three]
  simp only [interiorTerm_sub_F, interiorTerm_add_Q, interiorTerm_sub_Q]
  have h₁ : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [] 1) n = h n [1] :=
    zz01 n 0 [] 1
  have h₂ : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [] 2) n = h n [2] :=
    zz01 n 0 [] 2
  have h₃ : aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [] 1) n = h n [1,1] :=
    zz01 n 0 [1] 1
  have h₄ : aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [] 2) n = h n [1,2] :=
    zz01 n 0 [1] 2
  have h₅ : aperyInteriorTerm (fun n k => H n k [1,1]) 0 (fun n => pinnedHarmonic n [] 1) n =
      h n [1,1,1] := zz01 n 0 [1,1] 1
  have h₆ : aperyInteriorTerm (fun n k => H n k [1,1]) 0 (fun n => pinnedHarmonic n [] 2) n =
      h n [1,1,2] := zz01 n 0 [1,1] 2
  have h₇ : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [2] 1) n =
      h n [2,1] := interiorTerm_empty_left n 0 [2] 1
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,V1Cross]
  ring

private theorem gamma_V1 (L : ℕ) (hL : 3 ≤ L) :
    UniformGamma L 15 (fun n => 3 * aperyVInterior n 1) := by
  have hm : UniformGamma L 15 (fun n => 3*(h n [1]-2*h n [2]+h n [3]-h n [1,1]+
      2*h n [1,2]+h n [1,1,1]-h n [1,1,2]-h n [2,1]-h n [1,3])) := by
    refine ⟨[(3,[1]),(-6,[2]),(3,[3]),(-3,[1,1]),(6,[1,2]),(3,[1,1,1]),(-3,[1,1,2]),
      (-3,[2,1]),(-3,[1,3])], by simp, by decide, ?_⟩
    intro n _ _
    norm_num [evalHarmonicWitness]
    ring
  have h₀ := (aperyInterior_reduce (L:=L) (j:=0) hL V1Low_bounds
    (V1Low_remainder L (by omega)) (by decide) (by decide)).gamma_zero.scale 3
  have h₁ := (aperyInterior_reduce (L:=L) (b:=2) (j:=1) (by omega) (aperyBase_bounds (-1))
    (aperyTail_sub_base L (by omega) (-1)) (by decide) (by decide)).gamma_zero.scale (-3)
  have hc := (V1Cross_bound L).gamma_zero.scale 3
  apply (((hm.add h₀).add h₁).add hc).congr
  intro n hn _
  rw [VInterior_truncated L n 1 hn]
  simp only [pow_one]
  rw [V1_base_zero, V1_base_one]
  norm_num
  ring

private noncomputable def V2Low (n : ℕ) : PowerSeries ℚ :=
  aperyLeading n ^ 2 - C (2 : ℚ) * (pinnedHarmonic n [] 2 * aperyLeading n)

private theorem V2Low_bounds : UniformPinned 0 2 V2Low := by
  have hB := aperyLeading_bounds
  have h₂ := UniformPinned.term [] 2
  have hA : UniformPinned 0 2 (fun n => aperyLeading n ^ 2) := by
    exact ((hB.mul hB).mono (by decide : 0 ≤ 0+0+1) le_rfl).congr (fun n => pow_two _)
  have hC := ((h₂.mul hB).mono (by decide : 0 ≤ weight []+0+1)
      (by decide : 2 ≤ weight [] + ((2 : ℕ+) : ℕ) + 1)).scale (-2)
  apply (hA.add hC).congr
  intro n
  change V2Low n = aperyLeading n ^ 2 + C ((-2 : ℤ) : ℚ) * (pinnedHarmonic n [] 2 * aperyLeading n)
  simp [V2Low, sub_eq_add_neg, neg_mul]

private theorem V2Low_remainder (L : ℕ) (hL : 1 ≤ L) :
    UniformPinned 0 4 (fun n => aperyPinnedTail L 0 (-1) n ^ 2 - V2Low n) := by
  have h0 := aperyTail_sq_sub_base L hL (-1)
  have h₂ := UniformPinned.term [] 2
  have hR := (h₂.mul h₂).mono (by decide : 0 ≤ weight []+weight []+1)
    (by decide : 4 ≤ weight [] + ((2 : ℕ+) : ℕ) + (weight [] + ((2 : ℕ+) : ℕ)))
  apply (h0.add hR).congr
  intro n
  change _ = aperyPinnedTail L 0 (-1) n ^ 2 - aperyBase (-1) n ^ 2 +
    pinnedHarmonic n [] 2 * pinnedHarmonic n [] 2
  rw [V2Low, aperyBase_minus_eq]
  unfold aperyLeading
  simp only [map_ofNat]
  ring

private theorem V2Low_explicit :
    V2Low = fun n => C (2 : ℚ) * pinnedHarmonic n [1] 1 -
      C (2 : ℚ) * pinnedHarmonic n [2] 1 - C (4 : ℚ) * pinnedHarmonic n [1] 2 := by
  funext n
  rw [V2Low, leading_sq, aperyLeading, apery_pinned_C21]
  simp only [map_ofNat]
  ring

private noncomputable def V2Cross (n : ℕ) : ℚ :=
  2 * aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [2] 1) n +
    4 * aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [1] 2) n

private theorem V2Cross_bound (L : ℕ) : UniformHarmonic L 4 V2Cross := by
  have h₁ : UniformHarmonic L 4 (aperyInteriorTerm (fun n k => H n k [1]) 0
      (fun n => pinnedHarmonic n [2] 1)) := uniformInteriorAtom L [2] [1] 1 0
  have h₂ : UniformHarmonic L 4 (aperyInteriorTerm (fun n k => H n k [1]) 0
      (fun n => pinnedHarmonic n [1] 2)) := uniformInteriorAtom L [1] [1] 2 0
  exact ((h₁.scale 2).add (h₂.scale 4)).congr (by intros; simp [V2Cross])

private theorem interior_H_one_square (n : ℕ) :
    aperyInteriorTerm (fun n k => H n k [1]) 0 (fun n => pinnedHarmonic n [1] 1) n =
      2*h n [1,1,1] + h n [2,1] := by
  have h1 : h n [1,1,1] = ∑ k ∈ Ico 1 n, pinWeight n k * H n k [1,1] := by
    simpa only [h, pinWeight, PNat.one_coe, pow_one, List.cons_append, List.nil_append] using H_snoc_sum n n [1,1] 1
  have h2 : h n [2,1] = ∑ k ∈ Ico 1 n, pinWeight n k * H n k [2] := by
    simpa only [h, pinWeight, PNat.one_coe, pow_one, List.cons_append, List.nil_append] using H_snoc_sum n n [2] 1
  rw [aperyInteriorTerm, h1, h2, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [zz00 _ _ _ (mem_Ico.mp hk).1, pow_zero, one_mul, pow_one]
  have he : H n k [1] ^ 2 = 2 * H n k [1,1] + H n k [2] := Z_one_sq _
  linear_combination pinWeight n k * he

private theorem V2_base_zero (n : ℕ) :
    aperyInteriorTerm (aperyQLow 2) 0 V2Low n =
      2*h n [1,1]-4*h n [1,1,1]-4*h n [2,1]-4*h n [1,2]+V2Cross n := by
  rw [V2Low_explicit, aperyQLow_two, interiorTerm_sub_Q]
  simp only [interiorTerm_sub_F, interiorTerm_scale_F]
  have h1 : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [1] 1) n =
      h n [1,1] := interiorTerm_empty_left n 0 [1] 1
  have h2 : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [2] 1) n =
      h n [2,1] := interiorTerm_empty_left n 0 [2] 1
  have h3 : aperyInteriorTerm (fun n k => H n k []) 0 (fun n => pinnedHarmonic n [1] 2) n =
      h n [1,2] := interiorTerm_empty_left n 0 [1] 2
  rw [h1,h2,h3,interior_H_one_square,V2Cross]
  ring

private theorem V2_base_one (n : ℕ) :
    aperyInteriorTerm (aperyQLow 1) 1 (fun n => aperyLeading n ^ 2) n = 2*h n [1,2] := by
  rw [aperyQLow_one]
  simp_rw [leading_sq]
  rw [interiorTerm_scale_F]
  exact congrArg (2 * ·) (interiorTerm_empty_left n 1 [1] 1)

private theorem gamma_V2 (L : ℕ) (hL : 2 ≤ L) :
    UniformGamma L (-24) (fun n => 3 * aperyVInterior n 2) := by
  have hm : UniformGamma L (-24) (fun n => 6*h n [1,1]-12*h n [1,1,1]-12*h n [2,1]-18*h n [1,2]) := by
    refine ⟨[(6,[1,1]),(-12,[1,1,1]),(-12,[2,1]),(-18,[1,2])], by simp, by decide, ?_⟩
    intro n _ _
    norm_num [evalHarmonicWitness]
    ring
  have hlead : UniformPinned 1 2 (fun n => aperyLeading n ^ 2) := by
    simpa only [pow_two] using aperyLeading_bounds.mul aperyLeading_bounds
  have h₀ := (aperyInterior_reduce (L:=L) (j:=0) hL V2Low_bounds
    (V2Low_remainder L (by omega)) (by decide) (by decide)).gamma_zero.scale 3
  have h₁ := (aperyInterior_reduce (L:=L) (j:=1) (b:=1) (by omega) hlead
    (aperyTail_sq_sub_leading L (by omega) (-1)) (by decide) (by decide)).gamma_zero.scale (-3)
  have hc := (V2Cross_bound L).gamma_zero.scale 3
  apply (((hm.add h₀).add h₁).add hc).congr
  intro n hn _
  rw [VInterior_truncated L n 2 hn, V2_base_zero, V2_base_one]
  norm_num
  ring

private theorem gamma_u_sub_seven (L : ℕ) (hL : 2 ≤ L) :
    UniformGamma L (-33) (fun n => OMA.S_oeis_a364118.u n - 7) := by
  have h1 := gamma_U1 L hL
  have h2 := gamma_U2_interior L (by omega)
  have h3 := gamma_U2_endpoint L hL
  have h4 := gamma_U3_interior L
  have h5 := gamma_U3_endpoint L (by omega)
  apply (((h1.add h2).add h3).add (h4.add h5)).congr
  intro n _ ho
  rw [registered_u_apery_support n ho]
  ring

private theorem gamma_u_pred_sub_one (L : ℕ) (hL : 3 ≤ L) :
    UniformGamma L (-9) (fun n => OMA.S_oeis_a364118.u (n - 1) - 1) := by
  have h1 := gamma_V1 L hL
  have h2 := gamma_V2 L (by omega)
  have h3 := gamma_V3 L (by omega)
  apply ((h1.add h2).add h3).congr
  intro n _ ho
  rw [registered_u_pred_apery_support n ho.pos]
  ring

theorem registered_a_sub_ten_zero_gamma_witness (L : ℕ) :
    ∃ T : SignedWitness, (∀ t ∈ T, t.2 ≠ []) ∧ witnessGamma T = 0 ∧
      ∀ n ≤ L, Odd n → OMA.S_oeis_a364118.a n - 10 = evalHarmonicWitness n T := by
  have hU := (gamma_u_sub_seven (L + 3) (by omega)).scale 3
  have hV := (gamma_u_pred_sub_one (L + 3) (by omega)).scale (-11)
  have hA : UniformGamma (L + 3) 0 (fun n => OMA.S_oeis_a364118.a n - 10) := by
    apply (hU.add hV).congr
    intro n _ _
    unfold OMA.S_oeis_a364118.a
    push_cast
    ring
  obtain ⟨T,hT,hγ,hE⟩ := hA
  exact ⟨T,hT,hγ,fun n hn ho => hE n (by omega) ho⟩

end AperyGamma

/-! ### Final arithmetic assembly -/

section FinalAssembly

variable {p : ℕ} [Fact p.Prime]

private theorem prime_pow_odd (hp : 7 ≤ p) (r : ℕ) : Odd (p ^ r) :=
  ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow

theorem registered_u_prime_pow_residues (hp : 7 ≤ p) (r : ℕ) :
    Div p 3 (OMA.S_oeis_a364118.u (p ^ r) - 7) ∧
      Div p 3 (OMA.S_oeis_a364118.u (p ^ r - 1) - 1) := by
  let N := p ^ r
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨T, hT, hE⟩ := registered_u_sub_seven_witness N hN
  obtain ⟨S, hS, hF⟩ := registered_u_pred_sub_one_witness N
  constructor
  · rw [hE N le_rfl (prime_pow_odd hp r)]
    exact harmonic_witness_div_three hp r T hT
  · rw [hF N le_rfl (prime_pow_odd hp r)]
    exact harmonic_witness_div_three hp r S hS

private theorem prime_pow_prev_le (r : ℕ) : p ^ (r - 1) ≤ p ^ r :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.sub_le _ _)

theorem registered_u_prime_pow_increments (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) :
    Div p (3 * r) (OMA.S_oeis_a364118.u (p ^ r) - OMA.S_oeis_a364118.u (p ^ (r - 1))) ∧
      Div p (3 * r) (OMA.S_oeis_a364118.u (p ^ r - 1) - OMA.S_oeis_a364118.u (p ^ (r - 1) - 1)) := by
  let N := p ^ r
  let M := p ^ (r - 1)
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  have hM : M ≤ N := prime_pow_prev_le r
  obtain ⟨T, _, hE⟩ := registered_u_sub_seven_witness N hN
  obtain ⟨S, _, hF⟩ := registered_u_pred_sub_one_witness N
  have h₁ := harmonic_witness_increment_div hp hr T
  have h₂ := harmonic_witness_increment_div hp hr S
  change Div p _ (evalHarmonicWitness N T - evalHarmonicWitness M T) at h₁
  change Div p _ (evalHarmonicWitness N S - evalHarmonicWitness M S) at h₂
  rw [← hE N le_rfl (prime_pow_odd hp r), ← hE M hM (prime_pow_odd hp (r - 1)),
    sub_sub_sub_cancel_right] at h₁
  rw [← hF N le_rfl (prime_pow_odd hp r), ← hF M hM (prime_pow_odd hp (r - 1)),
    sub_sub_sub_cancel_right] at h₂
  exact ⟨h₁, h₂⟩

theorem registered_a_prime_pow_div (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) :
    Div p (transferPrecision r)
      (OMA.S_oeis_a364118.a (p ^ r) - OMA.S_oeis_a364118.a (p ^ (r - 1))) := by
  let N := p ^ r
  let M := p ^ (r - 1)
  obtain ⟨T, _, hΓ, hE⟩ := registered_a_sub_ten_zero_gamma_witness N
  have h := harmonic_witness_increment_of_Gamma_zero hp hr hΓ
  change Div p _ (evalHarmonicWitness N T - evalHarmonicWitness M T) at h
  rw [← hE N le_rfl (prime_pow_odd hp r), ← hE M (prime_pow_prev_le (p := p) r)
    (prime_pow_odd hp (r - 1)), sub_sub_sub_cancel_right] at h
  exact h

theorem registered_a_prime_pow_witness (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) :
    ∃ z : ℤ, OMA.S_oeis_a364118.a (p ^ r) - OMA.S_oeis_a364118.a (p ^ (r - 1)) =
      (p : ℚ) ^ transferPrecision r * z := by
  let A (n : ℕ) : ℤ := 3 * (uNat n : ℤ) - 11 * (uNat (n - 1) : ℤ)
  rw [registered_a_eq_intCast, registered_a_eq_intCast, ← Int.cast_sub]
  apply Div.int_witness (A (p ^ r) - A (p ^ (r - 1)))
  rw [Int.cast_sub, ← registered_a_eq_intCast, ← registered_a_eq_intCast]
  exact registered_a_prime_pow_div hp hr

theorem shifted_uNat_prime_pow_unit (hp : 7 ≤ p) (r : ℕ) :
    ¬ p ∣ uNat (p ^ r - 1) := by
  intro hd
  have hr := ((registered_u_prime_pow_residues hp r).2).mono (by decide : 1 ≤ 3)
  rw [registered_u_eq_natCast] at hr
  have hnat := div_one_natCast_of_dvd hd
  have h : Div p 1 (1 : ℚ) := by
    simpa only [sub_sub_cancel] using hnat.sub hr
  have hi := (Div.int_iff (1 : ℤ)).1 (by simpa only [Int.cast_one] using h)
  rw [pow_one] at hi
  have hj : p ∣ (1 : ℕ) := by exact_mod_cast hi
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hj)

private theorem div_integral_power {u : ℚ} (hu : Div p 0 u) (k : ℕ) : Div p 0 (u ^ k) := by
  simpa only [zero_mul] using hu.pow k

/-- Binomial linearisation with its quadratic error, by induction on a positive exponent. -/
private theorem div_power_linearisation {e : ℕ} {u d : ℚ}
    (hu : Div p 0 u) (hd : Div p e d) (k : ℕ) :
    Div p (e + e) ((u + d) ^ (k + 1) - u ^ (k + 1) - ((k + 1 : ℕ) : ℚ) * u ^ k * d) := by
  have hud : Div p 0 (u + d) := hu.add (hd.mono (Nat.zero_le e))
  have hd2 : Div p (e + e) (d ^ 2) := by
    simpa only [pow_two] using hd.mul hd
  induction k with
  | zero =>
    convert (Div.zero (p := p) (e := e + e)) using 1
    norm_num
  | succ k ih =>
    have h₁ := ih.mul hud
    have h₂ := ((Div.of_nat (p := p) (k + 1)).mul (div_integral_power hu k)).mul hd2
    rw [Nat.add_zero] at h₁
    rw [Nat.zero_add] at h₂
    have h := h₁.add h₂
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one,
      show (u + d) ^ (k + 1 + 1) = (u + d) ^ (k + 1) * (u + d) by rw [pow_succ],
      show u ^ (k + 1 + 1) = u ^ (k + 1) * u by rw [pow_succ],
      show u ^ (k + 1) = u ^ k * u by rw [pow_succ]]
    ring

private theorem registered_b_cleared_div (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) :
    Div p (transferPrecision r)
      (OMA.S_oeis_a364118.u (p ^ r) ^ 21 * OMA.S_oeis_a364118.u (p ^ (r - 1) - 1) ^ 11 -
        OMA.S_oeis_a364118.u (p ^ (r - 1)) ^ 21 * OMA.S_oeis_a364118.u (p ^ r - 1) ^ 11) := by
  let N := p ^ r
  let M := p ^ (r - 1)
  let U := OMA.S_oeis_a364118.u M
  let V := OMA.S_oeis_a364118.u (M - 1)
  let d := OMA.S_oeis_a364118.u N - U
  let t := OMA.S_oeis_a364118.u (N - 1) - V
  let q := transferPrecision r
  have hq := transferPrecision_bounds hr
  have hqr : q ≤ 3 * r + 3 := hq.2.1
  have hq₂ : q ≤ 3 * r + 3 * r := by
    have h := hq.2.2
    change transferPrecision r ≤ 3 * r + 3 * r
    omega
  have hd : Div p (3 * r) d := (registered_u_prime_pow_increments hp hr).1
  have ht : Div p (3 * r) t := (registered_u_prime_pow_increments hp hr).2
  have hu : Div p 0 U := registered_u_div_zero M
  have hv : Div p 0 V := registered_u_div_zero (M - 1)
  have hUr : Div p 3 (U - 7) := (registered_u_prime_pow_residues hp (r - 1)).1
  have hVr : Div p 3 (V - 1) := (registered_u_prime_pow_residues hp (r - 1)).2
  have ha : Div p q (3 * d - 11 * t) := by
    have h := registered_a_prime_pow_div hp hr
    unfold OMA.S_oeis_a364118.a at h
    change Div p q ((3 * OMA.S_oeis_a364118.u N - 11 * OMA.S_oeis_a364118.u (N - 1)) -
      (3 * U - 11 * V)) at h
    convert h using 1
    dsimp only [d, t]
    ring
  have h21 : Div p 0 (21 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 21
  have h11 : Div p 0 (11 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 11
  have h7 : Div p 0 (7 : ℚ) := by simpa only [Nat.cast_ofNat] using Div.of_nat (p := p) 7
  have hvd : Div p q (21 * ((V - 1) * d)) := by
    have h := (h21.mul (hVr.mul hd)).mono (show q ≤ 0 + (3 + 3 * r) by omega)
    exact h
  have hut : Div p q (11 * ((U - 7) * t)) := by
    exact (h11.mul (hUr.mul ht)).mono (show q ≤ 0 + (3 + 3 * r) by omega)
  have hlin : Div p q (21 * V * d - 11 * U * t) := by
    have h := ((h7.mul ha).sub (by simpa only [zero_add] using hut : Div p (0 + q) _)).add
      (by simpa only [zero_add] using hvd : Div p (0 + q) _)
    rw [zero_add] at h
    convert h using 1
    ring
  have hU : Div p q ((U + d) ^ 21 - U ^ 21 - 21 * U ^ 20 * d) := by
    have h := (div_power_linearisation hu hd 20).mono hq₂
    change Div p q ((U + d) ^ 21 - U ^ 21 - ((21 : ℕ) : ℚ) * U ^ 20 * d) at h
    simpa only [Nat.cast_ofNat] using h
  have hV : Div p q ((V + t) ^ 11 - V ^ 11 - 11 * V ^ 10 * t) := by
    have h := (div_power_linearisation hv ht 10).mono hq₂
    change Div p q ((V + t) ^ 11 - V ^ 11 - ((11 : ℕ) : ℚ) * V ^ 10 * t) at h
    simpa only [Nat.cast_ofNat] using h
  have hE₁ : Div p q (((U + d) ^ 21 - U ^ 21 - 21 * U ^ 20 * d) * V ^ 11) := by
    simpa only [add_zero] using hU.mul (div_integral_power hv 11)
  have hE₂ : Div p q (U ^ 21 * ((V + t) ^ 11 - V ^ 11 - 11 * V ^ 10 * t)) := by
    simpa only [zero_add] using (div_integral_power hu 21).mul hV
  have hmain : Div p q ((U ^ 20 * V ^ 10) * (21 * V * d - 11 * U * t)) := by
    simpa only [zero_add] using ((div_integral_power hu 20).mul (div_integral_power hv 10)).mul hlin
  have h := (hE₁.sub hE₂).add hmain
  have hh : Div p q ((U + d) ^ 21 * V ^ 11 - U ^ 21 * (V + t) ^ 11) := by
    convert h using 1
    ring
  have hdEq : U + d = OMA.S_oeis_a364118.u N := by dsimp only [d]; ring
  have htEq : V + t = OMA.S_oeis_a364118.u (N - 1) := by dsimp only [t]; ring
  rw [hdEq, htEq] at hh
  exact hh

theorem registered_b_prime_pow_div (hp : 7 ≤ p) {r : ℕ} (hr : 0 < r) :
    Div p (transferPrecision r)
      (OMA.S_oeis_a364118.b (p ^ r) - OMA.S_oeis_a364118.b (p ^ (r - 1))) := by
  let N := p ^ r
  let M := p ^ (r - 1)
  let U := OMA.S_oeis_a364118.u M
  let V := OMA.S_oeis_a364118.u (M - 1)
  let A := OMA.S_oeis_a364118.u N
  let B := OMA.S_oeis_a364118.u (N - 1)
  let v := uNat (M - 1)
  let b := uNat (N - 1)
  have hv : ¬ p ∣ v := shifted_uNat_prime_pow_unit hp (r - 1)
  have hb : ¬ p ∣ b := shifted_uNat_prime_pow_unit hp r
  have hv0 : V ≠ 0 := by
    change OMA.S_oeis_a364118.u (M - 1) ≠ 0
    rw [registered_u_eq_natCast]
    exact_mod_cast (show v ≠ 0 from fun h => hv (h ▸ dvd_zero _))
  have hb0 : B ≠ 0 := by
    change OMA.S_oeis_a364118.u (N - 1) ≠ 0
    rw [registered_u_eq_natCast]
    exact_mod_cast (show b ≠ 0 from fun h => hb (h ▸ dvd_zero _))
  have hden : ¬ p ∣ b ^ 11 * v ^ 11 :=
    (Fact.out : p.Prime).not_dvd_mul (fun h => hb ((Fact.out : p.Prime).dvd_of_dvd_pow h))
      (fun h => hv ((Fact.out : p.Prime).dvd_of_dvd_pow h))
  have hnum : Div p (transferPrecision r) (A ^ 21 * V ^ 11 - U ^ 21 * B ^ 11) :=
    registered_b_cleared_div hp hr
  have hquot := div_div_nat_unit hden hnum
  have hcast : ((b ^ 11 * v ^ 11 : ℕ) : ℚ) = B ^ 11 * V ^ 11 := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [show B = (b : ℚ) from registered_u_eq_natCast _, show V = (v : ℚ) from registered_u_eq_natCast _]
  rw [hcast] at hquot
  change Div p (transferPrecision r) (A ^ 21 / B ^ 11 - U ^ 21 / V ^ 11)
  convert hquot using 1
  field_simp

end FinalAssembly

end A364118

theorem OMA.solution : type_of% @OMA.S_oeis_a364118.main := by
  intro p hp hp7
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [A364118.transferPrecision, if_true, pow_one, Nat.sub_self, pow_zero] using
      A364118.registered_a_prime_pow_witness (p := p) hp7 (r := 1) (by decide)
  · intro r hr
    simpa only [A364118.transferPrecision, if_neg (show r ≠ 1 by omega)] using
      A364118.registered_a_prime_pow_witness (p := p) hp7 (show 0 < r by omega)
  · simpa only [A364118.transferPrecision, if_true, pow_one, Nat.sub_self, pow_zero] using
      A364118.Div.witness_iff.1 (A364118.registered_b_prime_pow_div (p := p) hp7 (r := 1) (by decide))
  · intro r hr
    simpa only [A364118.transferPrecision, if_neg (show r ≠ 1 by omega)] using
      A364118.Div.witness_iff.1 (A364118.registered_b_prime_pow_div (p := p) hp7 (show 0 < r by omega))
