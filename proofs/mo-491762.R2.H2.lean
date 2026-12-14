import OMAReductions.R_mo_491762_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Sun491762

open Finset Polynomial OMA.S_mo_491762

def weight (n i j : ℕ) : ℤ :=
  (n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ)

theorem coeff_a (n m : ℕ) :
    (a n).coeff m = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, weight n ij.1 ij.2 := by
  let box := range (n + 1) ×ˢ range (n + 1)
  let d := Finset.HasAntidiagonal.antidiagonal m
  have hfilter : box.filter (fun ij => m = ij.1 + ij.2) = d ∩ box := by
    ext ij
    simp [d, eq_comm, and_comm]
  calc
    (a n).coeff m = ∑ ij ∈ box, if m = ij.1 + ij.2 then weight n ij.1 ij.2 else 0 := by
      simp only [box, Finset.sum_product, a, finsetSum_coeff, coeff_C_mul_X_pow, weight]
    _ = ∑ ij ∈ d ∩ box, weight n ij.1 ij.2 := by rw [← sum_filter, hfilter]
    _ = ∑ ij ∈ d, weight n ij.1 ij.2 := by
      refine sum_subset inter_subset_left ?_
      intro ij hd hnot
      have hb : ij ∉ box := fun h => hnot (mem_inter.mpr ⟨hd, h⟩)
      simp only [box, mem_product, mem_range, not_and_or] at hb
      rcases hb with hi | hj
      · simp [weight, Nat.choose_eq_zero_of_lt (show n < ij.1 by omega)]
      · simp [weight, Nat.choose_eq_zero_of_lt (show n < ij.2 by omega)]

theorem coeff_a_eq_zero_of_lt {n m : ℕ} (h : 2 * n < m) : (a n).coeff m = 0 := by
  rw [coeff_a]
  apply sum_eq_zero
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases (show n < ij.1 ∨ n < ij.2 by omega) with hi | hj
  · simp [weight, Nat.choose_eq_zero_of_lt hi]
  · simp [weight, Nat.choose_eq_zero_of_lt hj]

noncomputable def gap (n : ℕ) : Polynomial ℤ :=
  a n * a (n + 2) - a (n + 1) ^ 2

def central (n : ℕ) : ℤ := (n.centralBinom : ℤ)

abbrev sumRange (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range k).map f).sum

private theorem sumRange_eq (k : ℕ) (f : ℕ → ℤ) :
    sumRange k f = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange, List.range_succ, sum_range_succ, ← ih]

namespace Coverage

inductive Side where
  | forward
  | reverse
  deriving DecidableEq

def degreeAt (side : Side) (T e : ℕ) : ℕ :=
  match side with
  | .forward => e
  | .reverse => 4 * T - e

noncomputable def rowGap (T m : ℕ) : ℤ := (gap (T - 1)).coeff m

noncomputable def sideGap (side : Side) (T e : ℕ) : ℤ := rowGap T (degreeAt side T e)

def edgeCutoff (side : Side) (e : ℕ) : ℕ :=
  match side with
  | .forward => 2 * e * (4 * e - 1)
  | .reverse => 25 * e ^ 2

def UniformEdge : Prop :=
  ∀ side T e, 512 < e → e ≤ 2 * T → edgeCutoff side e ≤ T → 0 ≤ sideGap side T e

theorem weight_lower_left (n i j : ℕ) :
    ((i + 1 : ℕ) : ℤ) ^ 3 * weight n (i + 1) j =
      ((i + j + 1 : ℕ) : ℤ) * ((n - i : ℕ) : ℤ) ^ 2 * weight n i j := by
  have hc := Nat.choose_succ_right_eq n i
  have hs := Nat.add_one_mul_choose_eq (i + j) i
  unfold weight
  exact_mod_cast (show (i + 1) ^ 3 *
      (n.choose (i + 1) ^ 2 * n.choose j ^ 2 * (i + 1 + j).choose (i + 1)) =
      (i + j + 1) * (n - i) ^ 2 * (n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i) by
    rw [show i + 1 + j = i + j + 1 by omega]
    calc
      _ = (n.choose (i + 1) * (i + 1)) ^ 2 * n.choose j ^ 2 *
          ((i + j + 1).choose (i + 1) * (i + 1)) := by ring
      _ = _ := by rw [hc, ← hs]; ring)

def rowInt (n e : ℕ) : ℤ :=
  sumRange (e + 1) fun i => weight n i (e - i)

theorem rowInt_eq (n e : ℕ) : rowInt n e = (a n).coeff e := by
  rw [rowInt, sumRange_eq, coeff_a, Finset.Nat.antidiagonal_eq_map, sum_map]
  rfl

def gapInt (r : ℕ → ℕ → ℤ) (T e : ℕ) : ℤ :=
  sumRange (e + 1) fun i => r (T - 1) i * r (T + 1) (e - i) - r T i * r T (e - i)

def reversedRowInt (n e : ℕ) : ℤ :=
  if e ≤ 2 * n then rowInt n (2 * n - e) else 0

theorem reversedRowInt_eq (n e : ℕ) :
    reversedRowInt n e = ((a n).reflect (2 * n)).coeff e := by
  rw [reversedRowInt, coeff_reflect]
  split
  · next he => rw [revAt_le he, rowInt_eq]
  · next he =>
      change 0 = (a n).coeff (if e ≤ 2 * n then 2 * n - e else e)
      rw [if_neg he]
      exact (coeff_a_eq_zero_of_lt (by omega)).symm

theorem reverseInt_eq {T e : ℕ} (hT : 0 < T) (he : e ≤ 4 * T) :
    gapInt reversedRowInt T e = sideGap .reverse T e := by
  have ha (n : ℕ) : (a n).natDegree ≤ 2 * n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ h => coeff_a_eq_zero_of_lt h
  have hr : 2 * (T - 1) + 2 * (T + 1) = 4 * T := by omega
  have ht : 2 * T + 2 * T = 4 * T := by omega
  have h₁ : T - 1 + 1 = T := by omega
  have h₂ : T - 1 + 2 = T + 1 := by omega
  change gapInt reversedRowInt T e = (gap (T - 1)).coeff (4 * T - e)
  rw [← revAt_le he, ← coeff_reflect, gap, h₁, h₂, pow_two, reflect_sub]
  conv_rhs =>
    rw [← hr, reflect_mul _ _ (ha _) (ha _), hr, ← ht, reflect_mul _ _ (ha _) (ha _)]
  simp only [gapInt, sumRange_eq, reversedRowInt_eq, coeff_sub, coeff_mul,
    Finset.Nat.antidiagonal_eq_map, sum_map, sum_sub_distrib]
  rfl

end Coverage
end Sun491762


/-! Finite-sum bounds for the uniform edges of the official mo-491762 gap. -/

namespace Sun491762.Coverage.Uniform

open Finset Polynomial
open OMA.S_mo_491762 (a)

section WeightedSums

variable {ι : Type*}

/-- An unnormalized weighted sum, including the case of zero total weight. -/
def weighted {K : Type*} [Semiring K] (S : Finset ι) (w f : ι → K) : K := ∑ i ∈ S, w i * f i

theorem weighted_const (S : Finset ι) (w : ι → ℚ) (c : ℚ) :
    weighted S w (fun _ => c) = (∑ i ∈ S, w i) * c :=
  (Finset.sum_mul ..).symm

theorem weighted_mono {S : Finset ι} {w f g : ι → ℚ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i ∈ S, f i ≤ g i) :
    weighted S w f ≤ weighted S w g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem weighted_sub_const (S : Finset ι) (w f : ι → ℚ) (c : ℚ) :
    weighted S w (fun i => f i - c) = weighted S w f - (∑ i ∈ S, w i) * c := by
  simp only [weighted, mul_sub, sum_sub_distrib, sum_mul]

/-- A weighted covariance identity with both masses cleared. -/
theorem weighted_covariance {K : Type*} [CommRing K] (S : Finset ι) (w f g : ι → K) :
    (∑ i ∈ S, ∑ j ∈ S, (w i * w j) * ((f i - f j) * (g i - g j))) =
      2 * ((∑ i ∈ S, w i) * weighted S w (fun i => f i * g i) -
        weighted S w f * weighted S w g) := by
  unfold weighted
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S,
        (w i * (f i * g i) * w j - w i * f i * (w j * g j) -
          w i * g i * (w j * f j) + w i * (w j * (f j * g j))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]; ring

/-- Comonotone tilting raises the expectation after the two masses are cleared. -/
theorem weighted_tilt_ge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : Finset ι} {w r f : ι → K}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (r i - r j) * (f i - f j)) :
    weighted S w r * weighted S w f ≤
      (∑ i ∈ S, w i) * weighted S (fun i => w i * r i) f := by
  have hh : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (w i * w j) * ((r i - r j) * (f i - f j)) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (h i hi j hj)
  rw [weighted_covariance] at hh
  have he : weighted S w (fun i => r i * f i) =
      weighted S (fun i => w i * r i) f := sum_congr rfl fun i _ => by ring
  rw [he] at hh
  linarith

/-- A bounded tilt can be handled before normalizing its mass. -/
theorem weighted_reweight_ge {S : Finset ι} {w r f loss : ι → ℚ} {c : ℚ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hr : ∀ i ∈ S, 1 - loss i ≤ r i) (hr' : ∀ i ∈ S, r i ≤ 1)
    (hc : 0 ≤ c) (href : (∑ i ∈ S, w i) * c ≤
      weighted S w (fun i => (1 - loss i) * f i)) :
    (∑ i ∈ S, w i * r i) * c ≤ weighted S (fun i => w i * r i) f := by
  calc
    _ ≤ (∑ i ∈ S, w i) * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) (hr' i hi)
    _ ≤ _ := href
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hr i hi) (hf i hi)) (hw i hi)

/-- Jensen's inequality for a square, in unnormalized form. -/
theorem weighted_sq_ge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : Finset ι} {w f : ι → K}
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    weighted S w f ^ 2 ≤ (∑ i ∈ S, w i) * weighted S w (fun i => f i ^ 2) := by
  have h := weighted_tilt_ge (r := f) (f := f) hw
    (fun i _ j _ => mul_self_nonneg (f i - f j))
  convert h using 1
  · ring
  · congr 1
    exact sum_congr rfl fun i _ => by ring

theorem one_sub_sum_le_prod (S : Finset ι) (z : ι → ℚ)
    (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1) :
    1 - ∑ i ∈ S, z i ≤ ∏ i ∈ S, (1 - z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have h0 := (hz i (mem_insert_self ..)).1
      have h1 := (hz i (mem_insert_self ..)).2
      have hS : ∀ j ∈ S, 0 ≤ z j ∧ z j ≤ 1 := fun j hj => hz j (mem_insert_of_mem hj)
      rw [sum_insert hi, prod_insert hi]
      have hp := mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr h1)
      have hn : 0 ≤ (z i) * (∑ j ∈ S, z j) :=
        mul_nonneg h0 (sum_nonneg fun j hj => (hS j hj).1)
      linarith only [hp, hn]

end WeightedSums

abbrev Split := ℕ × ℕ

def splits (m : ℕ) : Finset Split := HasAntidiagonal.antidiagonal m

theorem mem_splits {m : ℕ} {p : Split} : p ∈ splits m ↔ p.1 + p.2 = m :=
  Finset.HasAntidiagonal.mem_antidiagonal

theorem sum_splits_swap (m : ℕ) (f : Split → ℚ) :
    (∑ p ∈ splits m, f p.swap) = ∑ p ∈ splits m, f p := by
  apply sum_bij (fun p _ => p.swap)
  · intro p hp
    simpa [mem_splits, add_comm] using hp
  · intro p _ q _ hpq
    exact Prod.swap_injective hpq
  · intro p hp
    exact ⟨p.swap, by simpa [mem_splits, add_comm] using hp, by simp⟩
  · intros
    rfl

def fiberSum (m : ℕ) (f : Split → Split → ℚ) : ℚ :=
  ∑ st ∈ splits m, ∑ p ∈ splits st.1, ∑ q ∈ splits st.2, f p q

theorem fiberSum_swap (m : ℕ) (f : Split → Split → ℚ) :
    fiberSum m (fun p q => f q p) = fiberSum m f := by
  rw [fiberSum, fiberSum, ← sum_splits_swap m]
  apply sum_congr rfl
  intro st _
  exact sum_comm

theorem fiberSum_mono {m : ℕ} {f g : Split → Split → ℚ}
    (h : ∀ st ∈ splits m, ∀ p ∈ splits st.1, ∀ q ∈ splits st.2, f p q ≤ g p q) :
    fiberSum m f ≤ fiberSum m g :=
  sum_le_sum fun st hst => sum_le_sum fun p hp => sum_le_sum fun q hq => h st hst p hp q hq

theorem fiberSum_add (m : ℕ) (f g : Split → Split → ℚ) :
    fiberSum m (fun p q => f p q + g p q) = fiberSum m f + fiberSum m g := by
  simp only [fiberSum, sum_add_distrib]

theorem fiberSum_mul_left (m : ℕ) (c : ℚ) (f : Split → Split → ℚ) :
    fiberSum m (fun p q => c * f p q) = c * fiberSum m f := by
  simp only [fiberSum, mul_sum]

def blockWeight (T : ℕ) (p : Split) : ℚ := weight T p.1 p.2

def middleWeight (T : ℕ) (p q : Split) : ℚ := blockWeight T p * blockWeight T q

theorem blockWeight_nonneg (T : ℕ) (p : Split) : 0 ≤ blockWeight T p := by
  simp only [blockWeight, weight]
  positivity

theorem blockWeight_pos {T s : ℕ} {p : Split} (hp : p ∈ splits s) (hs : s ≤ T) :
    0 < blockWeight T p := by
  have h := mem_splits.mp hp
  have hp₁ := Nat.choose_pos (n := T) (k := p.1) (by omega)
  have hp₂ := Nat.choose_pos (n := T) (k := p.2) (by omega)
  have hchoose := Nat.choose_pos (n := p.1 + p.2) (k := p.1) (by omega)
  simp only [blockWeight, weight]
  positivity

theorem fiberSum_blockWeight (T U m : ℕ) :
    fiberSum m (fun p q => blockWeight T p * blockWeight U q) =
      (((a T * a U).coeff m : ℤ) : ℚ) := by
  simp only [fiberSum, splits, coeff_mul, Int.cast_sum, Int.cast_mul, coeff_a, blockWeight,
    sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

def lowerFactor (T : ℕ) (p : Split) : ℚ :=
  (1 - (p.1 : ℚ) / T) * (1 - (p.2 : ℚ) / T)

def upperFactor (T : ℕ) (p : Split) : ℚ :=
  (1 - (p.1 : ℚ) / ((T : ℚ) + 1))⁻¹ * (1 - (p.2 : ℚ) / ((T : ℚ) + 1))⁻¹

def score (T : ℕ) (p : Split) : ℚ := upperFactor T p / lowerFactor T p

theorem choose_lower {T i : ℕ} (hi : i ≤ T) (hT : 0 < T) :
    ((T - 1).choose i : ℚ) = (T.choose i : ℚ) * (1 - (i : ℚ) / T) := by
  have h := Nat.choose_mul_succ_eq (T - 1) i
  rw [show T - 1 + 1 = T by omega] at h
  have hc : ((T - 1).choose i : ℚ) * T = (T.choose i : ℚ) * ((T : ℚ) - i) := by
    exact_mod_cast h
  have ht : (T : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

theorem choose_upper {T i : ℕ} (hi : i ≤ T) :
    ((T + 1).choose i : ℚ) = (T.choose i : ℚ) * (1 - (i : ℚ) / ((T : ℚ) + 1))⁻¹ := by
  have h := Nat.choose_mul_succ_eq T i
  have hc := congrArg (fun x : ℕ => (x : ℚ)) h
  push_cast [Nat.cast_sub (show i ≤ T + 1 by omega)] at hc
  have ht : (T : ℚ) + 1 ≠ 0 := by positivity
  have hi' : (i : ℚ) ≤ (T : ℚ) := by exact_mod_cast hi
  have hz : 1 - (i : ℚ) / ((T : ℚ) + 1) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  rw [show (1 - (i : ℚ) / ((T : ℚ) + 1))⁻¹ =
      ((T : ℚ) + 1) / ((T : ℚ) + 1 - i) by field_simp [ht, hz], ← mul_div_assoc]
  apply (eq_div_iff (show (T : ℚ) + 1 - i ≠ 0 by linarith)).mpr
  linarith only [hc]

theorem blockWeight_lower {T : ℕ} {p : Split} (h₁ : p.1 < T) (h₂ : p.2 < T) :
    blockWeight (T - 1) p = blockWeight T p * lowerFactor T p ^ 2 := by
  simp only [blockWeight, weight, Int.cast_natCast, lowerFactor]
  push_cast
  rw [choose_lower h₁.le (by omega), choose_lower h₂.le (by omega)]
  ring

theorem blockWeight_upper {T : ℕ} {p : Split} (h₁ : p.1 ≤ T) (h₂ : p.2 ≤ T) :
    blockWeight (T + 1) p = blockWeight T p * upperFactor T p ^ 2 := by
  simp only [blockWeight, weight, Int.cast_natCast, upperFactor]
  push_cast
  rw [choose_upper h₁, choose_upper h₂]
  ring

theorem lowerFactor_pos {T : ℕ} {p : Split} (h₁ : p.1 < T) (h₂ : p.2 < T) :
    0 < lowerFactor T p := by
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  unfold lowerFactor
  apply mul_pos <;> rw [sub_pos, div_lt_one ht] <;> exact_mod_cast ‹_›

theorem upperFactor_eq_lower_mul_score {T : ℕ} {p : Split}
    (h₁ : p.1 < T) (h₂ : p.2 < T) :
    upperFactor T p = lowerFactor T p * score T p := by
  unfold score
  field_simp [(lowerFactor_pos h₁ h₂).ne']

def geometricTerm (T : ℕ) (p q : Split) : ℚ :=
  lowerFactor T p * upperFactor T p * (lowerFactor T q * upperFactor T q)

def squareTerm (T : ℕ) (p q : Split) : ℚ :=
  (lowerFactor T p * lowerFactor T q) ^ 2 * (score T p - score T q) ^ 2 / 2

/-- Equation (3) of normalized-exchange, before dividing by the mass. -/
theorem forward_gap_eq {T m : ℕ} (hm : m < T) :
    (sideGap .forward T m : ℚ) =
      fiberSum m (fun p q => middleWeight T p q * (geometricTerm T p q - 1 + squareTerm T p q)) := by
  have hT : 0 < T := by omega
  have h₁ : T - 1 + 1 = T := by omega
  have h₂ : T - 1 + 2 = T + 1 := by omega
  let mixed (p q : Split) := blockWeight (T - 1) p * blockWeight (T + 1) q
  have hsym : fiberSum m (fun p q => (mixed p q + mixed q p) / 2) = fiberSum m mixed := by
    calc
      _ = (1 / 2 : ℚ) * (fiberSum m mixed + fiberSum m (fun p q => mixed q p)) := by
        simp only [← fiberSum_add, ← fiberSum_mul_left]
        congr 1
        funext p q
        ring
      _ = _ := by rw [fiberSum_swap]; ring
  have hdiff :
      fiberSum m (fun p q => (mixed p q + mixed q p) / 2 - middleWeight T p q) =
        fiberSum m mixed - fiberSum m (middleWeight T) := by
    simp only [fiberSum, sum_sub_distrib]
    exact congrArg (fun x => x - fiberSum m (middleWeight T)) hsym
  rw [show (sideGap .forward T m : ℚ) =
      (((a (T - 1) * a (T + 1)).coeff m : ℤ) : ℚ) -
        (((a T * a T).coeff m : ℤ) : ℚ) by
      simp [sideGap, degreeAt, rowGap, gap, h₁, h₂, pow_two]]
  rw [← fiberSum_blockWeight, ← fiberSum_blockWeight]
  change fiberSum m mixed - fiberSum m (middleWeight T) = _
  rw [← hdiff]
  apply le_antisymm <;> apply fiberSum_mono <;> intro st hst p hp q hq
  all_goals
    have hs := mem_splits.mp hst
    have hps := mem_splits.mp hp
    have hqs := mem_splits.mp hq
    have hp₁ : p.1 < T := by omega
    have hp₂ : p.2 < T := by omega
    have hq₁ : q.1 < T := by omega
    have hq₂ : q.2 < T := by omega
    simp only [mixed, blockWeight_lower hp₁ hp₂, blockWeight_lower hq₁ hq₂,
      blockWeight_upper hp₁.le hp₂.le, blockWeight_upper hq₁.le hq₂.le,
      middleWeight, geometricTerm, squareTerm]
    rw [upperFactor_eq_lower_mul_score hp₁ hp₂, upperFactor_eq_lower_mul_score hq₁ hq₂]
    exact le_of_eq (by ring)


private theorem prod_pair_lower {a b c d : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb' : b ≤ 1) (hd' : d ≤ 1) :
    1 - (a + b + c + d) ≤ ((1 - a) * (1 - b)) * ((1 - c) * (1 - d)) := by
  have hp : (1 - a) * (1 - b) ≤ 1 :=
    mul_le_one₀ (by linarith) (sub_nonneg.mpr hb') (by linarith)
  have hq : (1 - c) * (1 - d) ≤ 1 :=
    mul_le_one₀ (by linarith) (sub_nonneg.mpr hd') (by linarith)
  nlinarith only [mul_nonneg ha hb, mul_nonneg hc hd,
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

theorem lower_product_ge {T m : ℕ} {p q : Split} (hm : m < T)
    (htotal : p.1 + p.2 + (q.1 + q.2) = m) :
    1 - (m : ℚ) / T ≤ lowerFactor T p * lowerFactor T q := by
  have hx (i : ℕ) (hi : i ≤ m) : 0 ≤ (i : ℚ) / T ∧ (i : ℚ) / T ≤ 1 := by
    have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
    exact ⟨by positivity, (div_le_one ht).mpr (by exact_mod_cast (show i ≤ T by omega))⟩
  obtain ⟨ha, _⟩ := hx p.1 (by omega)
  obtain ⟨hb, hb'⟩ := hx p.2 (by omega)
  obtain ⟨hc, _⟩ := hx q.1 (by omega)
  obtain ⟨hd, hd'⟩ := hx q.2 (by omega)
  have he : (p.1 : ℚ) / T + (p.2 : ℚ) / T + (q.1 : ℚ) / T + (q.2 : ℚ) / T =
      (m : ℚ) / T := by
    have hcst : (p.1 : ℚ) + p.2 + (q.1 + q.2) = (m : ℚ) := by exact_mod_cast htotal
    rw [← add_div, ← add_div, ← add_div, add_assoc (_ + _) (q.1 : ℚ), hcst]
  rw [lowerFactor, lowerFactor, ← he]
  exact prod_pair_lower ha hb hc hd hb' hd'

def coordinateLoss (T i : ℕ) : ℚ := (i : ℚ) / ((T : ℚ) * (T + 1 - (i : ℚ)))

theorem coordinateLoss_bounds {T m i : ℕ} (hm : m < T) (hi : i ≤ m) :
    0 ≤ coordinateLoss T i ∧ coordinateLoss T i ≤ (i : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ))) ∧
      coordinateLoss T i ≤ 1 := by
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hmt : (m : ℚ) < T := by exact_mod_cast hm
  have him : (i : ℚ) ≤ m := by exact_mod_cast hi
  have hb : (0 : ℚ) < T + 1 - (m : ℚ) := by linarith
  have hc : (0 : ℚ) < T + 1 - (i : ℚ) := by linarith
  have hd : (T : ℚ) ≤ T * (T + 1 - (i : ℚ)) := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (T : ℚ) + 1 - i by linarith) ht.le
  unfold coordinateLoss
  exact ⟨div_nonneg (by positivity) (mul_pos ht hc).le,
    div_le_div_of_nonneg_left (by positivity) (mul_pos ht hb)
      (mul_le_mul_of_nonneg_left (by linarith) ht.le),
    (div_le_one (mul_pos ht hc)).mpr (by linarith)⟩

private theorem coordinate_geom {T i : ℕ} (hi : i < T) :
    (1 - (i : ℚ) / T) * (1 - (i : ℚ) / ((T : ℚ) + 1))⁻¹ =
      1 - coordinateLoss T i := by
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hit : (i : ℚ) < T := by exact_mod_cast hi
  have hd : (0 : ℚ) < T + 1 - (i : ℚ) := by linarith
  have hv : 1 - (i : ℚ) / ((T : ℚ) + 1) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have ht' : (T : ℚ) + 1 ≠ 0 := by positivity
  unfold coordinateLoss
  field_simp [ht.ne', ht', hd.ne', hv]
  ring

theorem geometricTerm_ge {T m : ℕ} {p q : Split} (hm : m < T)
    (htotal : p.1 + p.2 + (q.1 + q.2) = m) :
    1 - (m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ))) ≤ geometricTerm T p q := by
  obtain ⟨ha, hA, _⟩ := coordinateLoss_bounds hm (i := p.1) (by omega)
  obtain ⟨hb, hB, hb'⟩ := coordinateLoss_bounds hm (i := p.2) (by omega)
  obtain ⟨hc, hC, _⟩ := coordinateLoss_bounds hm (i := q.1) (by omega)
  obtain ⟨hd, hD, hd'⟩ := coordinateLoss_bounds hm (i := q.2) (by omega)
  let den : ℚ := (T : ℚ) * (T + 1 - (m : ℚ))
  have he : (p.1 : ℚ) / den + (p.2 : ℚ) / den + (q.1 : ℚ) / den + (q.2 : ℚ) / den =
      (m : ℚ) / den := by
    have hcst : (p.1 : ℚ) + p.2 + (q.1 + q.2) = (m : ℚ) := by exact_mod_cast htotal
    rw [← add_div, ← add_div, ← add_div, add_assoc (_ + _) (q.1 : ℚ), hcst]
  have hgeom : geometricTerm T p q =
      ((1 - coordinateLoss T p.1) * (1 - coordinateLoss T p.2)) *
      ((1 - coordinateLoss T q.1) * (1 - coordinateLoss T q.2)) := by
    rw [← coordinate_geom (show p.1 < T by omega), ← coordinate_geom (show p.2 < T by omega),
      ← coordinate_geom (show q.1 < T by omega), ← coordinate_geom (show q.2 < T by omega)]
    unfold geometricTerm lowerFactor upperFactor
    ring
  rw [hgeom]
  change 1 - (m : ℚ) / den ≤ _
  rw [← he]
  exact (by linarith only [hA, hB, hC, hD] :
    1 - ((p.1 : ℚ) / den + (p.2 : ℚ) / den + (q.1 : ℚ) / den + (q.2 : ℚ) / den) ≤
    1 - (coordinateLoss T p.1 + coordinateLoss T p.2 + coordinateLoss T q.1 +
      coordinateLoss T q.2)).trans (prod_pair_lower ha hb hc hd hb' hd')

def mass (T m : ℕ) : ℚ := fiberSum m (middleWeight T)

def scoreContrast (T m : ℕ) : ℚ :=
  fiberSum m (fun p q => middleWeight T p q * (score T p - score T q) ^ 2)

def splitContrast (p q : Split) : ℚ := ((p.1 : ℚ) + p.2 - (q.1 + q.2)) ^ 2

def splitMoment (T m : ℕ) : ℚ :=
  fiberSum m (fun p q => middleWeight T p q * splitContrast p q)

theorem mass_pos {T m : ℕ} (hm : m < T) : 0 < mass T m := by
  unfold mass fiberSum
  have h (p q : Split) : 0 ≤ middleWeight T p q :=
    mul_nonneg (blockWeight_nonneg ..) (blockWeight_nonneg ..)
  apply sum_pos' (fun st _ => sum_nonneg fun p _ => sum_nonneg fun q _ => h p q)
  refine ⟨(m, 0), mem_splits.mpr (Nat.add_zero _), ?_⟩
  apply sum_pos' (fun p _ => sum_nonneg fun q _ => h p q)
  refine ⟨(m, 0), mem_splits.mpr (Nat.add_zero _), ?_⟩
  apply sum_pos' (fun q _ => h (m, 0) q)
  refine ⟨(0, 0), mem_splits.mpr rfl, ?_⟩
  exact mul_pos
    (blockWeight_pos (s := m) (p := (m, 0)) (mem_splits.mpr (Nat.add_zero _)) hm.le)
    (blockWeight_pos (s := 0) (p := (0, 0)) (mem_splits.mpr rfl) (Nat.zero_le _))

/-- Bound the official gap by the square of the score difference in (3). -/
theorem forward_gap_ge_score {T m : ℕ} (hm : m < T) :
    -((m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ)))) * mass T m +
        ((1 - (m : ℚ) / T) ^ 2 / 2) * scoreContrast T m ≤ (sideGap .forward T m : ℚ) := by
  rw [forward_gap_eq hm, mass, scoreContrast, ← fiberSum_mul_left, ← fiberSum_mul_left,
    ← fiberSum_add]
  apply fiberSum_mono
  intro st hst p hp q hq
  have htotal : p.1 + p.2 + (q.1 + q.2) = m := by
    rw [mem_splits.mp hp, mem_splits.mp hq, mem_splits.mp hst]
  have hw : 0 ≤ middleWeight T p q :=
    mul_nonneg (blockWeight_nonneg ..) (blockWeight_nonneg ..)
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hm' : (m : ℚ) < T := by exact_mod_cast hm
  have hl : 0 ≤ 1 - (m : ℚ) / T := sub_nonneg.mpr ((div_le_one ht).mpr hm'.le)
  have hs := pow_le_pow_left₀ hl (lower_product_ge hm htotal) 2
  have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg (score T p - score T q))
  have hg := geometricTerm_ge hm htotal
  have h := mul_le_mul_of_nonneg_left
    (show -((m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ)))) +
        ((1 - (m : ℚ) / T) ^ 2 / 2) * (score T p - score T q) ^ 2 ≤
        geometricTerm T p q - 1 + squareTerm T p q by
      unfold squareTerm
      linarith only [hs', hg]) hw
  calc
    _ = middleWeight T p q * (-((m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ)))) +
        ((1 - (m : ℚ) / T) ^ 2 / 2) * (score T p - score T q) ^ 2) := by ring
    _ ≤ _ := h


def blockMass (T s : ℕ) : ℚ := ∑ p ∈ splits s, blockWeight T p

def meanScore (T s : ℕ) : ℚ := weighted (splits s) (blockWeight T) (score T) / blockMass T s

theorem blockMass_pos {T s : ℕ} (hs : s ≤ T) : 0 < blockMass T s := by
  apply sum_pos' (fun p _ => blockWeight_nonneg T p)
  exact ⟨(s, 0), mem_splits.mpr (Nat.add_zero _),
    blockWeight_pos (mem_splits.mpr (Nat.add_zero s)) hs⟩

/-- Jensen on the product of two block laws. -/
theorem block_score_square {T s t : ℕ} (hs : s ≤ T) (ht : t ≤ T) :
    (blockMass T s * blockMass T t) * (meanScore T s - meanScore T t) ^ 2 ≤
      ∑ p ∈ splits s, ∑ q ∈ splits t, middleWeight T p q * (score T p - score T q) ^ 2 := by
  let S := splits s ×ˢ splits t
  let w (pq : Split × Split) := middleWeight T pq.1 pq.2
  let f (pq : Split × Split) := score T pq.1 - score T pq.2
  have hmass : (∑ i ∈ S, w i) = blockMass T s * blockMass T t := by
    simp [S, w, middleWeight, blockMass, sum_product, ← mul_sum, ← sum_mul]
  have hmean : weighted S w f = (blockMass T s * blockMass T t) *
        (meanScore T s - meanScore T t) := by
    have h₀ : blockMass T s ≠ 0 := (blockMass_pos hs).ne'
    have h₁ : blockMass T t ≠ 0 := (blockMass_pos ht).ne'
    unfold meanScore
    field_simp [h₀, h₁]
    simp only [weighted, S, w, f, sum_product, middleWeight, mul_sub, sum_sub_distrib]
    have ha :
        (∑ p ∈ splits s, ∑ q ∈ splits t, blockWeight T p * blockWeight T q * score T p) =
        weighted (splits s) (blockWeight T) (score T) * blockMass T t := by
      unfold weighted blockMass
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    have hb :
        (∑ p ∈ splits s, ∑ q ∈ splits t, blockWeight T p * blockWeight T q * score T q) =
        blockMass T s * weighted (splits t) (blockWeight T) (score T) := by
      unfold weighted blockMass
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [ha, hb]
    unfold weighted
    ring
  have h := weighted_sq_ge (S := S) (w := w) (f := f) fun i _ =>
    mul_nonneg (blockWeight_nonneg ..) (blockWeight_nonneg ..)
  rw [hmean, hmass] at h
  have hp := mul_pos (blockMass_pos hs) (blockMass_pos ht)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((blockMass T s * blockMass T t) * (meanScore T s - meanScore T t)) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by simp only [weighted, S, w, f, sum_product]

/-- The conditional score slope needed by the normalized-exchange proof. -/
def ForwardScoreSlope : Prop :=
  ∀ T s : ℕ, s + 1 < T → meanScore T s + 2 / (T : ℚ) ≤ meanScore T (s + 1)

theorem meanScore_slope (h : ForwardScoreSlope) {T s t : ℕ} (hst : s ≤ t) (ht : t < T) :
    meanScore T s + (2 / (T : ℚ)) * ((t : ℚ) - s) ≤ meanScore T t := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
      have hstep := h T t ht
      have hprev := ih (by omega)
      push_cast
      linarith only [hstep, hprev]

theorem scoreContrast_ge_splitMoment (h : ForwardScoreSlope) {T m : ℕ} (hm : m < T) :
    (2 / (T : ℚ)) ^ 2 * splitMoment T m ≤ scoreContrast T m := by
  unfold splitMoment scoreContrast
  rw [← fiberSum_mul_left]
  unfold fiberSum
  apply sum_le_sum
  intro st hst
  obtain ⟨s,t⟩ := st
  have hst' := mem_splits.mp hst
  change s + t = m at hst'
  have ht₀ : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hsq :
      (2 / (T : ℚ)) ^ 2 * ((s : ℚ) - t) ^ 2 ≤ (meanScore T s - meanScore T t) ^ 2 := by
    rcases le_total s t with hs | ht
    · have hle : (s : ℚ) ≤ t := by exact_mod_cast hs
      have hmean := meanScore_slope h hs (show t < T by omega)
      have hpos : 0 ≤ 2 / (T : ℚ) * ((t : ℚ) - s) := by positivity
      have hh := pow_le_pow_left₀ hpos
        (show 2 / (T : ℚ) * ((t : ℚ) - s) ≤ meanScore T t - meanScore T s by linarith) 2
      calc
        _ = (2 / (T : ℚ) * ((t : ℚ) - s)) ^ 2 := by ring
        _ ≤ _ := hh
        _ = _ := by ring
    · have hle : (t : ℚ) ≤ s := by exact_mod_cast ht
      have hmean := meanScore_slope h ht (show s < T by omega)
      have hpos : 0 ≤ 2 / (T : ℚ) * ((s : ℚ) - t) := by positivity
      have hh := pow_le_pow_left₀ hpos
        (show 2 / (T : ℚ) * ((s : ℚ) - t) ≤ meanScore T s - meanScore T t by linarith) 2
      rw [mul_pow] at hh
      exact hh
  have hmass : 0 ≤ blockMass T s * blockMass T t :=
    (mul_pos (blockMass_pos (show s ≤ T by omega)) (blockMass_pos (show t ≤ T by omega))).le
  have hsplits :
      (∑ p ∈ splits s, ∑ q ∈ splits t,
        (2 / (T : ℚ)) ^ 2 * (middleWeight T p q * splitContrast p q)) =
        (blockMass T s * blockMass T t) * ((2 / (T : ℚ)) ^ 2 * ((s : ℚ) - t) ^ 2) := by
    unfold blockMass
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro q hq
    have hp' : (p.1 : ℚ) + p.2 = s := by exact_mod_cast mem_splits.mp hp
    have hq' : (q.1 : ℚ) + q.2 = t := by exact_mod_cast mem_splits.mp hq
    rw [splitContrast, hp', hq']
    unfold middleWeight
    ring
  change (∑ p ∈ splits s, ∑ q ∈ splits t,
    (2 / (T : ℚ)) ^ 2 * (middleWeight T p q * splitContrast p q)) ≤ _
  rw [hsplits]
  exact (mul_le_mul_of_nonneg_left hsq hmass).trans
    (block_score_square (show s ≤ T by omega) (show t ≤ T by omega))

/-- Unnormalized form of the forward variance estimate (6). -/
def ForwardVariance : Prop :=
  ∀ T m : ℕ, 2 ≤ m → edgeCutoff .forward m ≤ T →
    mass T m * ((m : ℚ) ^ 2 / (2 * (m : ℚ) - 1) *
      (1 - (m : ℚ) / (T + 1 - (m : ℚ)))) ≤ splitMoment T m

theorem forward_cutoff_lt {T m : ℕ} (hm : 2 ≤ m) (hT : edgeCutoff .forward m ≤ T) :
    m + 1 < T := by
  change 2 * m * (4 * m - 1) ≤ T at hT
  have h₁ : 1 ≤ 4 * m - 1 := by omega
  have h₂ := Nat.mul_le_mul_left (2 * m) h₁
  omega

/-- The rational margin furnished by the cutoff in the forward direction. -/
theorem forward_margin {T m : ℕ} (hm : 2 ≤ m) (hT : edgeCutoff .forward m ≤ T) :
    0 < -((m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ)))) +
      (((1 - (m : ℚ) / T) ^ 2 / 2) * (2 / (T : ℚ)) ^ 2) *
        ((m : ℚ) ^ 2 / (2 * (m : ℚ) - 1) * (1 - (m : ℚ) / (T + 1 - (m : ℚ)))) := by
  have hsmall := forward_cutoff_lt hm hT
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hsmall' : (m : ℚ) + 1 < T := by exact_mod_cast hsmall
  have hd : 0 < 2 * (m : ℚ) - 1 := by linarith
  have hb : 0 < (T : ℚ) + 1 - m := by linarith
  have hc := hT
  change 2 * m * (4 * m - 1) ≤ T at hc
  have hc' : 2 * (m : ℚ) * (4 * (m : ℚ) - 1) ≤ T := by
    have hc'' := Nat.cast_le (α := ℚ).mpr hc
    push_cast [Nat.cast_sub (show 1 ≤ 4 * m by omega)] at hc''
    exact hc''
  let z : ℚ := (m : ℚ) / T
  let w : ℚ := (2 * (m : ℚ) - 1) / T
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one ht).mpr (by linarith)
  have hw : 0 < w := div_pos hd ht
  have hzw : 2 * z + w ≤ 1 / (2 * (m : ℚ)) := by
    dsimp [z, w]
    rw [← mul_div_assoc, ← add_div]
    apply (div_le_div_iff₀ ht (by positivity)).mpr
    nlinarith only [hc']
  have hw' : w < 1 := by
    have hh : 1 / (2 * (m : ℚ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hprod : 1 - (2 * z + w) < (1 - z) ^ 2 * (1 - w) := by
    have h := mul_pos (sq_pos_of_pos hz) (sub_pos.mpr hw')
    have hh := mul_nonneg (by linarith : 0 ≤ 2 * z) hw.le
    nlinarith only [h, hh]
  have hkey : 0 < (2 * (m : ℚ)) * ((1 - z) ^ 2 * (1 - w)) -
        (2 * (m : ℚ) - 1) := by
    have hp := (sub_le_sub_left hzw 1).trans_lt hprod
    have hm0 : (0 : ℚ) < 2 * (m : ℚ) := by positivity
    have h := mul_lt_mul_of_pos_left hp hm0
    have he : 2 * (m : ℚ) * (1 - 1 / (2 * (m : ℚ))) = 2 * (m : ℚ) - 1 := by
      field_simp [hm0.ne']
    rwa [he, ← sub_pos] at h
  have hc₀ : 0 < (m : ℚ) / ((T : ℚ) * (T + 1 - (m : ℚ)) * (2 * (m : ℚ) - 1)) :=
    div_pos (by linarith) (mul_pos (mul_pos ht hb) hd)
  calc
    0 < _ := mul_pos hc₀ hkey
    _ = _ := by
      dsimp [z, w]
      field_simp [ht.ne', hb.ne', hd.ne']
      ring_nf
      field_simp [show (-1 : ℚ) + (m : ℚ) * 2 ≠ 0 by linarith]
      ring

theorem forward_edge_pos (hscore : ForwardScoreSlope) (hvariance : ForwardVariance)
    {T m : ℕ} (hm : 2 ≤ m) (hT : edgeCutoff .forward m ≤ T) :
    0 < sideGap .forward T m := by
  have hsupport : m < T := by have := forward_cutoff_lt hm hT; omega
  have h₀ := forward_gap_ge_score hsupport
  have h₁ := scoreContrast_ge_splitMoment hscore hsupport
  have h₂ := hvariance T m hm hT
  have h₃ := forward_margin hm hT
  have h₄ := mass_pos hsupport
  let C : ℚ := ((1 - (m : ℚ) / T) ^ 2 / 2)
  let D : ℚ := (2 / (T : ℚ)) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs := (mul_le_mul_of_nonneg_left h₂ hD).trans h₁
  have hh := mul_le_mul_of_nonneg_left hs hC
  have hp := mul_pos h₄ h₃
  have hg : 0 < (sideGap .forward T m : ℚ) := by
    dsimp [C, D] at hh
    linarith only [hp, hh, h₀]
  exact_mod_cast hg

def ReverseUniformEdge : Prop :=
  ∀ T e, 512 < e → e ≤ 2 * T → edgeCutoff .reverse e ≤ T → 0 ≤ sideGap .reverse T e

theorem uniformEdge_of_estimates (hscore : ForwardScoreSlope) (hvariance : ForwardVariance)
    (hreverse : ReverseUniformEdge) : UniformEdge := by
  intro side T e he hhalf hcut
  cases side
  · exact (forward_edge_pos hscore hvariance (by omega) hcut).le
  · exact hreverse T e he hhalf hcut


section ReferenceMoments

/-- Summing a birth–death generator against detailed-balance weights gives zero. -/
theorem birth_death_weighted_zero (m : ℕ) (w up down f : ℕ → ℚ)
    (hu : up m = 0) (hd : down 0 = 0)
    (hbal : ∀ i < m, w i * up i = w (i + 1) * down (i + 1)) :
    weighted (range (m + 1)) w
      (fun i => up i * (f (i + 1) - f i) + down i * (f (i - 1) - f i)) = 0 := by
  unfold weighted
  simp only [mul_add, sum_add_distrib]
  rw [sum_range_succ (fun i => w i * (up i * (f (i + 1) - f i))),
    sum_range_succ' (fun i => w i * (down i * (f (i - 1) - f i))),
    hu, hd]
  simp only [zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  rw [← mul_assoc, ← mul_assoc, hbal i (mem_range.mp hi)]
  ring

def referenceWeight (m i : ℕ) : ℚ := (m.choose i : ℚ) ^ 2

def referenceD (m i : ℕ) : ℚ := 2 * (i : ℚ) - m

def referenceMass (m : ℕ) : ℚ := ∑ i ∈ range (m + 1), referenceWeight m i

def referenceMoment (m k : ℕ) : ℚ :=
  weighted (range (m + 1)) (referenceWeight m) (fun i => referenceD m i ^ k)

private theorem reference_balance (m i : ℕ) (hi : i < m) :
    referenceWeight m i * ((m : ℚ) - i) ^ 2 =
      referenceWeight m (i + 1) * ((i : ℚ) + 1) ^ 2 := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_succ_right_eq m i)
  push_cast [Nat.cast_sub hi.le] at h
  unfold referenceWeight
  rw [← mul_pow, ← mul_pow, h]

private theorem reference_stationary (m k : ℕ) :
    weighted (range (m + 1)) (referenceWeight m) (fun i =>
        ((m : ℚ) - i) ^ 2 * ((referenceD m i + 2) ^ k - referenceD m i ^ k) +
          (i : ℚ) ^ 2 * ((referenceD m i - 2) ^ k - referenceD m i ^ k)) = 0 := by
  have h := birth_death_weighted_zero m (referenceWeight m)
    (fun i => ((m : ℚ) - i) ^ 2) (fun i => (i : ℚ) ^ 2)
    (fun i => referenceD m i ^ k) (by simp) (by simp)
    (fun i hi => by simpa using reference_balance m i hi)
  rw [← h]
  apply sum_congr rfl
  intro i _
  have hup : referenceD m (i + 1) = referenceD m i + 2 := by
    unfold referenceD
    push_cast
    ring
  dsimp only
  rw [hup]
  by_cases hi : i = 0
  · subst i
    simp
  · have hdown : referenceD m (i - 1) = referenceD m i - 2 := by
      unfold referenceD
      push_cast [Nat.cast_sub (show 1 ≤ i by omega)]
      ring
    rw [hdown]

/-- The second hypergeometric moment in (2), cleared of its mass and denominator. -/
theorem reference_second (m : ℕ) :
    (2 * (m : ℚ) - 1) * referenceMoment m 2 = (m : ℚ) ^ 2 * referenceMass m := by
  have h := reference_stationary m 2
  have hh : ∀ i : ℕ, ((m : ℚ) - i) ^ 2 * ((referenceD m i + 2) ^ 2 - referenceD m i ^ 2) +
          (i : ℚ) ^ 2 * ((referenceD m i - 2) ^ 2 - referenceD m i ^ 2) =
        2 * (m : ℚ) ^ 2 - (4 * (m : ℚ) - 2) * referenceD m i ^ 2 := by
    intro i
    unfold referenceD
    ring
  simp only [hh] at h
  simp only [weighted, mul_sub, sum_sub_distrib] at h
  unfold referenceMoment referenceMass weighted
  have ha : (∑ i ∈ range (m + 1), referenceWeight m i * (2 * (m : ℚ) ^ 2)) =
      (∑ i ∈ range (m + 1), referenceWeight m i) * (2 * (m : ℚ) ^ 2) := by rw [sum_mul]
  have hb :
      (∑ i ∈ range (m + 1), referenceWeight m i * ((4 * (m : ℚ) - 2) * referenceD m i ^ 2)) =
        (4 * (m : ℚ) - 2) * (∑ i ∈ range (m + 1), referenceWeight m i * referenceD m i ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [ha, hb] at h
  linarith only [h]

/-- The fourth hypergeometric moment in (2), cleared of its denominator. -/
theorem reference_fourth (m : ℕ) :
    (2 * (m : ℚ) - 3) * referenceMoment m 4 =
      (m : ℚ) * (3 * (m : ℚ) - 4) * referenceMoment m 2 := by
  have h := reference_stationary m 4
  have hh : ∀ i : ℕ, ((m : ℚ) - i) ^ 2 * ((referenceD m i + 2) ^ 4 - referenceD m i ^ 4) +
          (i : ℚ) ^ 2 * ((referenceD m i - 2) ^ 4 - referenceD m i ^ 4) =
        -(8 * (m : ℚ) - 12) * referenceD m i ^ 4 +
          (12 * (m : ℚ) ^ 2 - 32 * (m : ℚ) + 8) * referenceD m i ^ 2 + 8 * (m : ℚ) ^ 2 := by
    intro i
    unfold referenceD
    ring
  have hsum (c : ℚ) (k : ℕ) :
      weighted (range (m + 1)) (referenceWeight m) (fun i => c * referenceD m i ^ k) =
        c * referenceMoment m k := by
    rw [referenceMoment, weighted, weighted, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have he :
      -(8 * (m : ℚ) - 12) * referenceMoment m 4 +
        (12 * (m : ℚ) ^ 2 - 32 * (m : ℚ) + 8) * referenceMoment m 2 +
        referenceMass m * (8 * (m : ℚ) ^ 2) = 0 := by
    rw [← hsum, ← hsum, referenceMass, ← weighted_const]
    simpa only [hh, weighted, mul_add, sum_add_distrib] using h
  have hs := reference_second m
  linarith only [he, hs]

theorem reference_fourth_le {m : ℕ} (hm : 2 ≤ m) :
    referenceMoment m 4 ≤ 2 * (m : ℚ) * referenceMoment m 2 := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (2 * (m : ℚ) - 3) := by linarith
  have hn : 0 ≤ referenceMoment m 2 := by
    unfold referenceMoment weighted referenceWeight
    exact sum_nonneg fun i _ => by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [reference_fourth, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  nlinarith only [hm', mul_nonneg (show (0 : ℚ) ≤ m by positivity)
    (show 0 ≤ (m : ℚ) - 2 by linarith)]

end ReferenceMoments


section ConditionalScore

section PrefixTransport

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def prefixMass (p : ℕ → K) (k : ℕ) : K := ∑ i ∈ range k, p i

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem prefix_succ (p : ℕ → K) (k : ℕ) :
    prefixMass p (k + 1) = prefixMass p k + p k := sum_range_succ p k

/-- Prefix comparison from a cross-product likelihood ratio inequality. -/
theorem prefix_le_of_cross {p q : ℕ → K} {N k : ℕ} (hk : k ≤ N)
    (hp : prefixMass p N = 1) (hq : prefixMass q N = 1)
    (hcross : ∀ i < k, ∀ j, k ≤ j → j < N → q i * p j ≤ p i * q j) :
    prefixMass q k ≤ prefixMass p k := by
  have htail (r : ℕ → K) :
      (∑ j ∈ range (N - k), r (k + j)) = prefixMass r N - prefixMass r k := by
    have h : prefixMass r N = prefixMass r k + ∑ j ∈ range (N - k), r (k + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hk]
      exact sum_range_add _ _ _
    linarith
  have h :
      (prefixMass q k) * (prefixMass p N - prefixMass p k) ≤
        (prefixMass p k) * (prefixMass q N - prefixMass q k) := by
    rw [← htail, ← htail]
    unfold prefixMass
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun j hj => hcross i (mem_range.mp hi) (k + j) (by omega)
      (by have := mem_range.mp hj; omega)
  rw [hp, hq] at h
  linarith only [h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prefix_reflect {p : ℕ → K} {N k : ℕ} (hk : k ≤ N)
    (hsym : ∀ i < N, p (N - 1 - i) = p i) :
    prefixMass p k + prefixMass p (N - k) = prefixMass p N := by
  have htail :
      prefixMass p (N - k) = ∑ j ∈ range (N - k), p (k + j) := by
    unfold prefixMass
    rw [← sum_range_reflect (fun j => p (k + j))]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show k + (N - k - 1 - j) = N - 1 - j by omega, hsym j (by omega)]
  rw [htail, prefixMass, ← sum_range_add, Nat.add_sub_of_le hk]
  rfl

/-- Adjacent transport written using two prefix differences. -/
theorem adjacent_expectation_ge {p q f g : ℕ → K} {s : ℕ} {c : K}
    (hp : prefixMass p (s + 1) = 1) (hq : prefixMass q (s + 2) = 1)
    (hA : ∀ i ≤ s, prefixMass q (i + 1) ≤ prefixMass p (i + 1))
    (hB : ∀ i ≤ s, prefixMass p i ≤ prefixMass q (i + 1))
    (hstay : ∀ i ≤ s, f i + c ≤ g i)
    (hstep : ∀ i ≤ s, f i + c ≤ g (i + 1)) :
    weighted (range (s + 1)) p f + c ≤ weighted (range (s + 2)) q g := by
  let A (i : ℕ) := prefixMass p (i + 1) - prefixMass q (i + 1)
  let B (i : ℕ) := prefixMass q (i + 1) - prefixMass p i
  have hlow (i : ℕ) : A i + B i = p i := by
    dsimp [A, B]
    rw [prefix_succ p]
    ring
  have hq₀ : q 0 = B 0 := by simp [B, prefixMass]
  have hqi (i : ℕ) : q (i + 1) = A i + B (i + 1) := by
    dsimp [A, B]
    rw [prefix_succ q (i + 1)]
    ring
  have hqs : q (s + 1) = A s := by
    have hh : prefixMass q ((s + 1) + 1) = 1 := hq
    rw [prefix_succ q] at hh
    dsimp [A]
    rw [hp]
    linarith
  have hupper : weighted (range (s + 2)) q g =
      (∑ i ∈ range (s + 1), B i * g i) + ∑ i ∈ range (s + 1), A i * g (i + 1) := by
    unfold weighted
    rw [sum_range_succ (fun i => q i * g i) (s + 1), hqs,
      sum_range_succ' (fun i => q i * g i) s,
      sum_range_succ' (fun i => B i * g i) s,
      sum_range_succ (fun i => A i * g (i + 1)) s, hq₀]
    simp only [hqi, add_mul, sum_add_distrib]
    ring
  have hlower : weighted (range (s + 1)) p f + c =
      (∑ i ∈ range (s + 1), B i * (f i + c)) + ∑ i ∈ range (s + 1), A i * (f i + c) := by
    have he :
        weighted (range (s + 1)) p (fun i => f i + c) =
          weighted (range (s + 1)) p f + c := by
      unfold weighted
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      change _ + prefixMass p (s + 1) * c = _
      rw [hp, one_mul]
    rw [← he, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [← add_mul, add_comm (B i), hlow])
  rw [hlower, hupper]
  apply add_le_add <;> apply sum_le_sum <;> intro i hi
  · exact mul_le_mul_of_nonneg_left (hstay i (by simpa using hi))
      (sub_nonneg.mpr (hB i (by simpa using hi)))
  · exact mul_le_mul_of_nonneg_left (hstep i (by simpa using hi))
      (sub_nonneg.mpr (hA i (by simpa using hi)))

end PrefixTransport

def indexBlockWeight (T s i : ℕ) : ℚ :=
  if i ≤ s then blockWeight T (i, s - i) else 0

def indexBlockLaw (T s i : ℕ) : ℚ := indexBlockWeight T s i / blockMass T s

theorem blockMass_range (T s : ℕ) :
    prefixMass (indexBlockWeight T s) (s + 1) = blockMass T s := by
  unfold prefixMass blockMass splits
  rw [Finset.Nat.antidiagonal_eq_map, sum_map]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ s := by simpa using hi
  rw [indexBlockWeight, if_pos hi']
  rfl

theorem indexBlockLaw_mass {T s : ℕ} (hs : s ≤ T) :
    prefixMass (indexBlockLaw T s) (s + 1) = 1 := by
  unfold indexBlockLaw prefixMass
  rw [← sum_div]
  change prefixMass (indexBlockWeight T s) (s + 1) / blockMass T s = _
  rw [blockMass_range, div_self (blockMass_pos hs).ne']

theorem indexBlockLaw_nonneg (T s i : ℕ) : 0 ≤ indexBlockLaw T s i := by
  have h : 0 ≤ blockMass T s := sum_nonneg fun p _ => blockWeight_nonneg T p
  apply div_nonneg _ h
  unfold indexBlockWeight
  split
  · exact blockWeight_nonneg ..
  · rfl

theorem blockWeight_symm (T i j : ℕ) : blockWeight T (i, j) = blockWeight T (j, i) := by
  have hs : (i + j).choose i = (j + i).choose j := by
    rw [Nat.add_comm j i]
    simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (n := i + j) (k := i) (by omega)).symm
  simp only [blockWeight, weight, hs]
  rw [mul_comm (T.choose i ^ 2)]

theorem indexBlockLaw_reflect {T s i : ℕ} (hi : i ≤ s) :
    indexBlockLaw T s (s - i) = indexBlockLaw T s i := by
  unfold indexBlockLaw indexBlockWeight
  rw [if_pos (by omega), if_pos hi, show s - (s - i) = i by omega, blockWeight_symm]

private theorem blockWeight_raise_right {T i j : ℕ} (hj : j ≤ T) :
    ((j : ℚ) + 1) ^ 3 * blockWeight T (i, j + 1) =
      ((i : ℚ) + j + 1) * ((T : ℚ) - j) ^ 2 * blockWeight T (i, j) := by
  have h := congrArg (fun x : ℤ => (x : ℚ)) (weight_lower_left T j i)
  push_cast [Nat.cast_sub hj] at h
  rw [blockWeight_symm T i (j + 1), blockWeight_symm T i j, add_comm (i : ℚ)]
  exact h

private theorem indexBlockWeight_next {T s i : ℕ} (hi : i ≤ s) (hs : s ≤ T) :
    indexBlockWeight T (s + 1) i =
      indexBlockWeight T s i * (((s : ℚ) + 1) * ((T : ℚ) - (s : ℚ) + i) ^ 2 /
        ((s : ℚ) + 1 - i) ^ 3) := by
  have h := blockWeight_raise_right (i := i) (T := T) (j := s - i) (by omega)
  rw [Nat.cast_sub hi] at h
  unfold indexBlockWeight
  rw [if_pos (by omega), if_pos hi, show s + 1 - i = s - i + 1 by omega, ← mul_div_assoc]
  have hi' : (i : ℚ) ≤ s := by exact_mod_cast hi
  apply (eq_div_iff (show ((s : ℚ) + 1 - i) ^ 3 ≠ 0 by
    exact pow_ne_zero _ (by linarith))).mpr
  linear_combination h

theorem indexBlockLaw_cross {T s i j : ℕ} (hs : s + 1 ≤ T) (hij : i < j) (_hj : j ≤ s + 1) :
    indexBlockLaw T (s + 1) i * indexBlockLaw T s j ≤
      indexBlockLaw T s i * indexBlockLaw T (s + 1) j := by
  by_cases hjs : j ≤ s
  · have his : i ≤ s := by omega
    have hij' : (i : ℚ) ≤ j := by exact_mod_cast hij.le
    have hjs' : (j : ℚ) ≤ s := by exact_mod_cast hjs
    have hs' : (s : ℚ) ≤ T := by exact_mod_cast (show s ≤ T by omega)
    have hi₀ : 0 ≤ (T : ℚ) - s + i := add_nonneg (sub_nonneg.mpr hs') (by positivity)
    have hd : 0 < (s : ℚ) + 1 - j := by linarith
    have hdi : 0 < (s : ℚ) + 1 - i := by linarith
    have hmono :
        ((s : ℚ) + 1) * ((T : ℚ) - (s : ℚ) + i) ^ 2 / ((s : ℚ) + 1 - i) ^ 3 ≤
          ((s : ℚ) + 1) * ((T : ℚ) - (s : ℚ) + j) ^ 2 / ((s : ℚ) + 1 - j) ^ 3 := by
      calc
        _ ≤ ((s : ℚ) + 1) * ((T : ℚ) - (s : ℚ) + j) ^ 2 / ((s : ℚ) + 1 - i) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hi₀ (by linarith) 2) (by positivity)) (pow_nonneg hdi.le _)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hd _)
          (pow_le_pow_left₀ hd.le (by linarith) 3)
    have hiw : 0 ≤ indexBlockWeight T s i := by
      rw [indexBlockWeight, if_pos his]
      exact blockWeight_nonneg ..
    have hjw : 0 ≤ indexBlockWeight T s j := by
      rw [indexBlockWeight, if_pos hjs]
      exact blockWeight_nonneg ..
    unfold indexBlockLaw
    rw [indexBlockWeight_next his (by omega), indexBlockWeight_next hjs (by omega),
      div_mul_div_comm, div_mul_div_comm, mul_comm (blockMass T (s + 1))]
    apply div_le_div_of_nonneg_right _ (mul_pos (blockMass_pos (show s ≤ T by omega))
      (blockMass_pos hs)).le
    rw [mul_right_comm, ← mul_assoc (indexBlockWeight T s i)]
    exact mul_le_mul_of_nonneg_left hmono (mul_nonneg hiw hjw)
  · have he : indexBlockLaw T s j = 0 := by simp [indexBlockLaw, indexBlockWeight, hjs]
    rw [he, mul_zero]
    exact mul_nonneg (indexBlockLaw_nonneg ..) (indexBlockLaw_nonneg ..)

theorem indexBlockLaw_prefix {T s k : ℕ} (hs : s + 1 ≤ T) (hk : k ≤ s + 2) :
    prefixMass (indexBlockLaw T (s + 1)) k ≤ prefixMass (indexBlockLaw T s) k := by
  have hp : prefixMass (indexBlockLaw T s) (s + 2) = 1 := by
    rw [prefix_succ, indexBlockLaw_mass (show s ≤ T by omega)]
    simp [indexBlockLaw, indexBlockWeight]
  exact prefix_le_of_cross hk hp (indexBlockLaw_mass hs)
    (fun i hi j hj hj' => indexBlockLaw_cross hs (by omega) (by omega))

def coordinateScore (T i : ℕ) : ℚ :=
  (1 - (i : ℚ) / ((T : ℚ) + 1))⁻¹ / (1 - (i : ℚ) / T)

private theorem score_eq_product (T i j : ℕ) :
    score T (i, j) = coordinateScore T i * coordinateScore T j :=
  (div_mul_div_comm ..).symm

private theorem coordinateScore_eq {T i : ℕ} (hi : i < T) :
    coordinateScore T i = ((T : ℚ) + 1) * T /
      (((T : ℚ) + 1 - i) * ((T : ℚ) - i)) := by
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hi' : (i : ℚ) < T := by exact_mod_cast hi
  have h₁ : (T : ℚ) + 1 - i ≠ 0 := by linarith
  have h₂ : (T : ℚ) - i ≠ 0 := by linarith
  have h₃ : (T : ℚ) + 1 ≠ 0 := by positivity
  unfold coordinateScore
  field_simp [ht.ne', h₁, h₂, h₃]

private theorem coordinateScore_ge_one {T i : ℕ} (hi : i < T) :
    1 ≤ coordinateScore T i := by
  have hi' : (i : ℚ) < T := by exact_mod_cast hi
  rw [coordinateScore_eq hi, le_div_iff₀ (mul_pos (by linarith) (by linarith)), one_mul]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

private theorem coordinateScore_step {T i : ℕ} (hi : i + 1 < T) :
    coordinateScore T i + 2 / (T : ℚ) ≤ coordinateScore T (i + 1) := by
  have ht : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hi' : (i : ℚ) + 1 < T := by exact_mod_cast hi
  have hd : (0 : ℚ) < T - 1 - (i : ℚ) := by linarith
  have he : coordinateScore T (i + 1) =
      coordinateScore T i * (1 + 2 / ((T : ℚ) - 1 - (i : ℚ))) := by
    rw [coordinateScore_eq hi, coordinateScore_eq (show i < T by omega)]
    push_cast
    have h₁ : (T : ℚ) + 1 - i ≠ 0 := by linarith
    have h₂ : (T : ℚ) - i ≠ 0 := by linarith
    have h₃ : (T : ℚ) - ((i : ℚ) + 1) ≠ 0 := by linarith
    field_simp [hd.ne', h₁, h₂, h₃]
    ring
  have hdiv := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 2 by norm_num) hd
    (show (T : ℚ) - 1 - i ≤ T by linarith [show 0 ≤ (i : ℚ) by positivity])
  have hle := mul_le_mul_of_nonneg_right (coordinateScore_ge_one (show i < T by omega))
    (show 0 ≤ 2 / ((T : ℚ) - 1 - (i : ℚ)) by positivity)
  rw [he]
  linarith only [hdiv, hle]

theorem score_step_left {T i j : ℕ} (hi : i + 1 < T) (hj : j < T) :
    score T (i, j) + 2 / (T : ℚ) ≤ score T (i + 1, j) := by
  rw [score_eq_product, score_eq_product]
  have h₁ := mul_le_mul_of_nonneg_right (coordinateScore_step hi)
    ((zero_le_one : (0 : ℚ) ≤ 1).trans (coordinateScore_ge_one hj))
  have h₂ := mul_le_mul_of_nonneg_left (coordinateScore_ge_one hj)
    (show 0 ≤ (2 : ℚ) / T by positivity)
  linarith only [h₁, h₂]

theorem score_step_right {T i j : ℕ} (hi : i < T) (hj : j + 1 < T) :
    score T (i, j) + 2 / (T : ℚ) ≤ score T (i, j + 1) := by
  simpa only [score_eq_product, mul_comm (coordinateScore T i)] using
    (score_step_left (i := j) (j := i) hj hi)

theorem meanScore_index (T s : ℕ) :
    meanScore T s = weighted (range (s + 1)) (indexBlockLaw T s)
      (fun i => score T (i, s - i)) := by
  unfold meanScore weighted splits indexBlockLaw
  rw [Finset.Nat.antidiagonal_eq_map, sum_map, sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ s := by simpa using hi
  change (blockWeight T (i, s - i) * score T (i, s - i)) / blockMass T s =
    indexBlockWeight T s i / blockMass T s * score T (i, s - i)
  rw [indexBlockWeight, if_pos hi']
  ring

theorem forwardScoreSlope : ForwardScoreSlope := by
  intro T s hs
  rw [meanScore_index, meanScore_index]
  apply adjacent_expectation_ge (indexBlockLaw_mass (show s ≤ T by omega))
    (indexBlockLaw_mass (show s + 1 ≤ T by omega))
  · intro i hi
    exact indexBlockLaw_prefix (by omega) (by omega)
  · intro i hi
    have hP := prefix_reflect (p := indexBlockLaw T s) (N := s + 1) (k := i)
      (by omega) (fun a ha => by
        simpa only [Nat.add_sub_cancel] using
          indexBlockLaw_reflect (T := T) (s := s) (i := a) (by omega))
    have hQ := prefix_reflect (p := indexBlockLaw T (s + 1)) (N := s + 2) (k := i + 1)
      (by omega) (fun a ha => by
        rw [show s + 2 - 1 = s + 1 by omega]
        exact indexBlockLaw_reflect (by omega))
    rw [indexBlockLaw_mass (show s ≤ T by omega)] at hP
    rw [show s + 2 = (s + 1) + 1 by omega,
      indexBlockLaw_mass (show s + 1 ≤ T by omega)] at hQ
    have h := indexBlockLaw_prefix (T := T) (s := s) (k := s + 1 - i) (by omega) (by omega)
    rw [show s + 1 + 1 - (i + 1) = s + 1 - i by omega] at hQ
    linarith
  · intro i hi
    rw [show s + 1 - i = s - i + 1 by omega]
    exact score_step_right (by omega) (by omega)
  · intro i hi
    rw [show s + 1 - (i + 1) = s - i by omega]
    exact score_step_left (by omega) (by omega)

end ConditionalScore


section Franel

def franel (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), (n.choose k : ℚ) ^ 3

theorem franel_pos (n : ℕ) : 0 < franel n := by
  unfold franel
  exact sum_pos' (fun k _ => by positivity) ⟨0, by simp, by simp⟩

private theorem choose_prev_mul {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((n - 1).choose k : ℚ) * n = (n.choose k : ℚ) * ((n : ℚ) - k) := by
  have h := Nat.choose_mul_succ_eq (n - 1) k
  rw [show n - 1 + 1 = n by omega] at h
  have hh := congrArg (fun x : ℕ => (x : ℚ)) h
  push_cast [Nat.cast_sub hk] at hh
  exact hh

private theorem choose_prev_twice_mul {n k : ℕ} (hn : 0 < n) (hk : k ≤ n + 1) :
    ((n - 1).choose k : ℚ) * (((n : ℚ) + 1) * n) =
      ((n + 1).choose k : ℚ) * (((n : ℚ) + 1 - k) * ((n : ℚ) - k)) := by
  by_cases hkn : k ≤ n
  · have h₁ := choose_prev_mul (n := n + 1) (k := k) (by omega) hk
    rw [Nat.add_sub_cancel] at h₁
    push_cast at h₁
    have h₂ := choose_prev_mul hn hkn
    calc
      _ = ((n - 1).choose k : ℚ) * n * ((n : ℚ) + 1) := by ring
      _ = _ := by rw [h₂, mul_right_comm, h₁]; ring
  · have he : k = n + 1 := by omega
    subst k
    simp [Nat.choose_eq_zero_of_lt (show n - 1 < n + 1 by omega)]

private def franelCertificate (n k : ℚ) : ℚ :=
  4 * k ^ 3 - (18 * n + 12) * k ^ 2 + (27 * n ^ 2 + 39 * n + 12) * k -
    (14 * n + 4) * (n + 1) ^ 2

/-- The Franel three-term recurrence, by a polynomial telescoping certificate. -/
theorem franel_recurrence {n : ℕ} (hn : 0 < n) :
    ((n : ℚ) + 1) ^ 2 * franel (n + 1) =
      (7 * (n : ℚ) * (n + 1) + 2) * franel n + 8 * (n : ℚ) ^ 2 * franel (n - 1) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  let g (k : ℕ) := (k : ℚ) ^ 3 * ((n + 1).choose k : ℚ) ^ 3 *
    franelCertificate (n : ℚ) k
  have hg₀ : g 0 = 0 := by simp [g]
  have hgN : g (n + 2) = 0 := by
    simp [g]
  have htel := sum_range_sub g (n + 2)
  rw [hg₀, hgN, sub_self] at htel
  have hpoint : ∀ k ∈ range (n + 2), g (k + 1) - g k =
      ((n : ℚ) + 1) ^ 5 * n * ((n + 1).choose k : ℚ) ^ 3 -
      ((n : ℚ) * (7 * (n : ℚ) * (n + 1) + 2) * ((n : ℚ) + 1) ^ 3) * (n.choose k : ℚ) ^ 3 -
      (8 * (((n : ℚ) + 1) * n) ^ 3) * ((n - 1).choose k : ℚ) ^ 3 := by
    intro k hk
    have hk' : k ≤ n + 1 := by have := mem_range.mp hk; omega
    have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq (n + 1) k)
    push_cast [Nat.cast_sub hk'] at h
    have h₁ := choose_prev_mul (n := n + 1) (k := k) (by omega) hk'
    rw [Nat.add_sub_cancel] at h₁
    push_cast at h₁
    have h₂ := choose_prev_twice_mul hn hk'
    have hx : g (k + 1) =
        (((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k)) ^ 3 *
          franelCertificate (n : ℚ) ((k : ℚ) + 1) := by
      dsimp [g]
      push_cast
      rw [← h, mul_pow, mul_comm (((n + 1).choose (k + 1) : ℚ) ^ 3)]
    have hz : (8 * (((n : ℚ) + 1) * n) ^ 3) * ((n - 1).choose k : ℚ) ^ 3 =
        8 * ((((n + 1).choose k : ℚ) * (((n : ℚ) + 1 - k) * ((n : ℚ) - k))) ^ 3) := by
      rw [mul_assoc, ← mul_pow, ← mul_comm (((n - 1).choose k : ℚ)), h₂]
    rw [hx, hz]
    have hy : ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 3 =
        (((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k)) ^ 3 := by
      rw [← h₁, mul_pow]
      ring
    rw [show (n : ℚ) * (7 * (n : ℚ) * (n + 1) + 2) * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 3 =
        (n : ℚ) * (7 * (n : ℚ) * (n + 1) + 2) * (((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 3) by ring,
      hy]
    dsimp [g, franelCertificate]
    ring
  have hf (r : ℕ) (hr : r ≤ n + 1) :
      (∑ k ∈ range (n + 2), (r.choose k : ℚ) ^ 3) = franel r := by
    unfold franel
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    have hk' : r < k := by
      simp only [mem_range, not_lt] at hk
      omega
    simp [Nat.choose_eq_zero_of_lt hk']
  rw [sum_congr rfl hpoint] at htel
  simp only [sum_sub_distrib, ← mul_sum] at htel
  rw [hf (n + 1) (by omega), hf n (by omega), hf (n - 1) (by omega)] at htel
  have hscale : 0 < ((n : ℚ) + 1) ^ 3 * n := by positivity
  apply eq_of_sub_eq_zero
  apply (mul_eq_zero.mp (show ((n : ℚ) + 1) ^ 3 * n *
    (((n : ℚ) + 1) ^ 2 * franel (n + 1) -
      ((7 * (n : ℚ) * (n + 1) + 2) * franel n + 8 * (n : ℚ) ^ 2 * franel (n - 1))) = 0 by
    linear_combination htel)).resolve_left hscale.ne'

def franelRatio (n : ℕ) : ℚ := franel n / franel (n - 1)

private def ratioLower (x : ℚ) : ℚ := (8 * x ^ 2 - 8 * x + 2) / x ^ 2

private def ratioUpper (x : ℚ) : ℚ := (8 * x ^ 2 - 8 * x + 3) / x ^ 2

private def ratioStep (x r : ℚ) : ℚ := (7 * x * (x + 1) + 2 + 8 * x ^ 2 / r) / (x + 1) ^ 2

private theorem franelRatio_step {n : ℕ} (hn : 0 < n) :
    franelRatio (n + 1) = ratioStep n (franelRatio n) := by
  have hx : (0 : ℚ) < n := by exact_mod_cast hn
  have h₁ := franel_pos n
  have h₂ := franel_pos (n - 1)
  unfold franelRatio ratioStep
  rw [Nat.add_sub_cancel]
  have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [h₁.ne', h₂.ne', hn']
  linear_combination franel_recurrence hn

private theorem ratioLower_pos {x : ℚ} (hx : 3 ≤ x) : 0 < ratioLower x := by
  apply div_pos _ (by positivity)
  nlinarith only [hx, mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith)]

private theorem ratioUpper_pos {x : ℚ} (hx : 3 ≤ x) : 0 < ratioUpper x := by
  apply div_pos _ (by positivity)
  nlinarith only [hx, mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith)]

private theorem ratioStep_antitone {x r R : ℚ} (hr : 0 < r) (h : r ≤ R) :
    ratioStep x R ≤ ratioStep x r := by
  unfold ratioStep
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ 8 * x ^ 2 by positivity) hr h) _

private theorem ratio_bounds {x : ℚ} (hx : 3 ≤ x) :
    ratioLower (x + 1) ≤ ratioStep x (ratioUpper x) ∧
      ratioStep x (ratioLower x) ≤ ratioUpper (x + 1) ∧
      ratioUpper x ≤ ratioLower (x + 1) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x + 1 := by linarith
  have hL : 0 < 8 * x ^ 2 - 8 * x + 2 :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hx₀)).mp (ratioLower_pos hx)
  have hU : 0 < 8 * x ^ 2 - 8 * x + 3 :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hx₀)).mp (ratioUpper_pos hx)
  constructor
  · unfold ratioLower ratioStep ratioUpper
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hx₁), div_div_eq_mul_div]
    have h : (8 * (x + 1) ^ 2 - 8 * (x + 1) + 2) - (7 * x * (x + 1) + 2) ≤
        8 * x ^ 2 * x ^ 2 / (8 * x ^ 2 - 8 * x + 3) := by
      apply (le_div_iff₀ hU).mpr
      nlinarith only [mul_nonneg hx₀.le (show 0 ≤ 5 * x - 3 by linarith)]
    linarith only [h]
  constructor
  · unfold ratioLower ratioStep ratioUpper
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hx₁), div_div_eq_mul_div]
    have h : 8 * x ^ 2 * x ^ 2 / (8 * x ^ 2 - 8 * x + 2) ≤
        (8 * (x + 1) ^ 2 - 8 * (x + 1) + 3) - (7 * x * (x + 1) + 2) := by
      apply (div_le_iff₀ hL).mpr
      nlinarith only [mul_nonneg hx₀.le (show 0 ≤ x - 3 by linarith)]
    linarith only [h]
  · unfold ratioLower ratioUpper
    apply (div_le_div_iff₀ (sq_pos_of_pos hx₀) (sq_pos_of_pos hx₁)).mpr
    nlinarith only [hx, sq_nonneg x]

private theorem franelRatio_bounds {n : ℕ} (hn : 3 ≤ n) :
    ratioLower n ≤ franelRatio n ∧ franelRatio n ≤ ratioUpper n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ratioLower, ratioUpper, franelRatio, franel, sum_range_succ, Nat.choose]
  | succ n hn ih =>
      have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
      obtain ⟨hL, hU, _⟩ := ratio_bounds hnq
      rw [franelRatio_step (by omega)]
      push_cast
      exact ⟨hL.trans (ratioStep_antitone (lt_of_lt_of_le (ratioLower_pos hnq) ih.1) ih.2),
        (ratioStep_antitone (ratioLower_pos hnq) ih.1).trans hU⟩

theorem franelRatio_monotone_step (n : ℕ) :
    franelRatio n ≤ franelRatio (n + 1) := by
  by_cases hn : 3 ≤ n
  · have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
    have h := (franelRatio_bounds hn).2.trans (ratio_bounds hnq).2.2
    have h' := (franelRatio_bounds (show 3 ≤ n + 1 by omega)).1
    exact h.trans (by exact_mod_cast h')
  · interval_cases n <;> norm_num [franelRatio, franel, sum_range_succ, Nat.choose]

end Franel


section BalancedReweight

def scaledFactor (T r i : ℕ) : ℚ :=
  ((T.choose i : ℚ) * (i.factorial : ℚ) / ((T : ℚ) - r) ^ i) ^ 2

def balancedFactor (T r i : ℕ) : ℚ := scaledFactor T r i / scaledFactor T r r

def centeredLoss (r i : ℕ) : ℚ := ((i : ℚ) - r) * ((i : ℚ) - r - 1)

private theorem scaledFactor_pos {T r i : ℕ} (hr : r < T) (hi : i ≤ T) :
    0 < scaledFactor T r i := by
  have hr' : (r : ℚ) < T := by exact_mod_cast hr
  have hc : (0 : ℚ) < T.choose i := by exact_mod_cast Nat.choose_pos hi
  have hf : (0 : ℚ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  unfold scaledFactor
  positivity

theorem balancedFactor_pos {T r i : ℕ} (hr : r < T) (hi : i ≤ T) :
    0 < balancedFactor T r i := div_pos (scaledFactor_pos hr hi) (scaledFactor_pos hr hr.le)

private theorem balancedFactor_step {T r i : ℕ} (hr : r < T) (hi : i < T) :
    balancedFactor T r (i + 1) = balancedFactor T r i *
      (((T : ℚ) - i) / ((T : ℚ) - r)) ^ 2 := by
  have hr' : (r : ℚ) < T := by exact_mod_cast hr
  have hchoose := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq T i)
  push_cast [Nat.cast_sub hi.le] at hchoose
  unfold balancedFactor scaledFactor
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    hchoose, pow_succ ((T : ℚ) - r) i]
  field_simp [show (T : ℚ) - r ≠ 0 by linarith]

private theorem balancedFactor_step_back {T r i : ℕ} (hr : r < T) (hi : i < T) :
    balancedFactor T r i = balancedFactor T r (i + 1) *
      (((T : ℚ) - r) / ((T : ℚ) - i)) ^ 2 := by
  have hr' : (r : ℚ) < T := by exact_mod_cast hr
  have hi' : (i : ℚ) < T := by exact_mod_cast hi
  rw [balancedFactor_step hr hi]
  field_simp [show (T : ℚ) - r ≠ 0 by linarith, show (T : ℚ) - i ≠ 0 by linarith]

private theorem sq_ratio_loss {u v B : ℚ} (hB : 0 < B) (hBu : B ≤ u)
    (hV : 0 ≤ v) (hVu : v ≤ u) :
    1 - 2 * (u - v) / B ≤ (v / u) ^ 2 ∧ (v / u) ^ 2 ≤ 1 := by
  have hu := hB.trans_le hBu
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2 * (u - v) by linarith) hB hBu
  rw [mul_div_assoc, sub_div, div_self hu.ne'] at h₁
  exact ⟨by nlinarith only [h₁, sq_nonneg (1 - v / u)],
    (pow_le_pow_left₀ (div_nonneg hV hu.le) ((div_le_one hu).mpr hVu) 2).trans_eq (one_pow _)⟩

private theorem mul_loss {a b u v : ℚ} (hu : u ≤ 1) (hv : v ≤ 1)
    (ha : 1 - a ≤ u) (hb : 1 - b ≤ v) : 1 - (a + b) ≤ u * v := by
  nlinarith only [ha, hb, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

/-- Normalize at a common coordinate r. A geometric rescaling makes r and
r+1 maxima, so no choice of a balancing path on four-tuples is needed. -/
theorem balancedFactor_bounds {T m r i : ℕ} (hm : m < T) (hr : r ≤ m) (hi : i ≤ m) :
    1 - centeredLoss r i / ((T : ℚ) + 1 - m) ≤ balancedFactor T r i ∧
      balancedFactor T r i ≤ 1 := by
  let B : ℚ := (T : ℚ) + 1 - m
  have hm' : (m : ℚ) < T := by exact_mod_cast hm
  have hrT : r < T := hr.trans_lt hm
  have hB : 0 < B := by dsimp [B]; linarith
  have hbase :
      1 - centeredLoss r r / B ≤ balancedFactor T r r ∧ balancedFactor T r r ≤ 1 := by
    have h := (scaledFactor_pos hrT hrT.le).ne'
    simp [centeredLoss, balancedFactor, div_self h]
  rcases le_total r i with hri | hir
  · suffices h : ∀ j, r ≤ j → j ≤ m → 1 - centeredLoss r j / B ≤ balancedFactor T r j ∧
        balancedFactor T r j ≤ 1 from h i hri hi
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hrj ih =>
        intro hjm
        have hjT : j < T := by omega
        have hq : (j : ℚ) < m := by exact_mod_cast (show j < m by omega)
        have hrq : (r : ℚ) ≤ j := by exact_mod_cast hrj
        obtain ⟨hl, hu⟩ := ih (by omega)
        have hbnd := sq_ratio_loss (u := (T : ℚ) - r) (v := (T : ℚ) - j) hB
          (by dsimp [B]; linarith [show (j : ℚ) + 1 ≤ m by exact_mod_cast hjm])
          (by linarith) (by linarith)
        rw [balancedFactor_step hrT hjT]
        refine ⟨?_, mul_le_one₀ hu (sq_nonneg _) hbnd.2⟩
        have h := mul_loss hu hbnd.2 hl hbnd.1
        have he : centeredLoss r (j + 1) =
            centeredLoss r j + 2 * (((T : ℚ) - r) - ((T : ℚ) - j)) := by
          unfold centeredLoss
          push_cast
          ring
        change 1 - centeredLoss r (j + 1) / B ≤ _
        rw [he, add_div]
        exact h
  · induction hir using Nat.decreasingInduction with
    | self => exact hbase
    | of_succ j hj ih =>
        have hjT : j < T := by omega
        have hjm : (j : ℚ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m by omega)
        have hjr : (j : ℚ) ≤ r := by exact_mod_cast (show j ≤ r by omega)
        have hrq : (r : ℚ) < T := by exact_mod_cast hrT
        have hbnd := sq_ratio_loss (u := (T : ℚ) - j) (v := (T : ℚ) - r) hB
          (by dsimp [B]; linarith) (by linarith) (by linarith)
        rw [balancedFactor_step_back hrT hjT]
        have hh := ih (show j + 1 ≤ m by omega)
        refine ⟨?_, mul_le_one₀ hh.2 (sq_nonneg _) hbnd.2⟩
        have h := mul_loss hh.2 hbnd.2 hh.1 hbnd.1
        have he : centeredLoss r j =
            centeredLoss r (j + 1) + 2 * (((T : ℚ) - j) - ((T : ℚ) - r)) := by
          unfold centeredLoss
          push_cast
          ring
        change 1 - centeredLoss r j / B ≤ _
        rw [he, add_div]
        exact h

def balancedTilt (T r : ℕ) (p q : Split) : ℚ :=
  (balancedFactor T r p.1 * balancedFactor T r p.2) *
    (balancedFactor T r q.1 * balancedFactor T r q.2)

def innerContrast (p : Split) : ℚ := ((p.1 : ℚ) - p.2) ^ 2

theorem balancedTilt_bounds {T m : ℕ} {p q : Split} (hm : m < T)
    (htotal : p.1 + p.2 + (q.1 + q.2) = m) :
    1 - (splitContrast p q / 4 + (innerContrast p + innerContrast q) / 2) /
          ((T : ℚ) + 1 - m) ≤ balancedTilt T (m / 4) p q ∧
      balancedTilt T (m / 4) p q ≤ 1 := by
  let r := m / 4
  let B : ℚ := (T : ℚ) + 1 - m
  have hr : r ≤ m := by dsimp [r]; omega
  have hrT : r < T := hr.trans_lt hm
  have hm' : (m : ℚ) < T := by exact_mod_cast hm
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨ha, ha'⟩ := balancedFactor_bounds hm hr (i := p.1) (by omega)
  obtain ⟨hb, hb'⟩ := balancedFactor_bounds hm hr (i := p.2) (by omega)
  obtain ⟨hc, hc'⟩ := balancedFactor_bounds hm hr (i := q.1) (by omega)
  obtain ⟨hd, hd'⟩ := balancedFactor_bounds hm hr (i := q.2) (by omega)
  have hup := mul_le_one₀ ha' (balancedFactor_pos hrT (show p.2 ≤ T by omega)).le hb'
  have huq := mul_le_one₀ hc' (balancedFactor_pos hrT (show q.2 ≤ T by omega)).le hd'
  refine ⟨?_, mul_le_one₀ hup (mul_nonneg
    (balancedFactor_pos hrT (show q.1 ≤ T by omega)).le
    (balancedFactor_pos hrT (show q.2 ≤ T by omega)).le) huq⟩
  have hl := mul_loss hup huq (mul_loss ha' hb' ha hb) (mul_loss hc' hd' hc hd)
  have ht : (p.1 : ℚ) + p.2 + (q.1 + q.2) = m := by exact_mod_cast htotal
  have hrem₀ : 0 ≤ (m : ℚ) - 4 * r :=
    sub_nonneg.mpr (by exact_mod_cast (show 4 * r ≤ m by dsimp [r]; omega))
  have hrem₁ : (m : ℚ) - 4 * r ≤ 4 := by
    have h : m ≤ 4 * r + 4 := by dsimp [r]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show m ≤ 4 + 4 * r by omega))
  have hsum :
      centeredLoss r p.1 + centeredLoss r p.2 + (centeredLoss r q.1 + centeredLoss r q.2) ≤
        splitContrast p q / 4 + (innerContrast p + innerContrast q) / 2 := by
    unfold centeredLoss splitContrast innerContrast
    nlinarith only [mul_nonneg hrem₀ (sub_nonneg.mpr hrem₁),
      congrArg (fun x : ℚ => x ^ 2) ht, congrArg (fun x : ℚ => x * (r : ℚ)) ht, ht]
  have h := div_le_div_of_nonneg_right hsum hB.le
  rw [← add_div, ← add_div, ← add_div] at hl
  exact (sub_le_sub_left h 1).trans hl

end BalancedReweight


section Variance

private theorem choose_fold {m i : ℕ} (hi : i ≤ m) :
    m.choose (min i (m - i)) = m.choose i := by
  rcases le_total i (m - i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.choose_symm hi]

theorem fold_sq {m i : ℕ} (hi : i ≤ m) :
    referenceD m i ^ 2 = ((m : ℚ) - 2 * (min i (m - i) : ℕ)) ^ 2 := by
  unfold referenceD
  rcases le_total i (m - i) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h, Nat.cast_sub hi]
    ring

private theorem choose_anti_sq {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h : referenceD m i ^ 2 ≤ referenceD m j ^ 2) : m.choose j ≤ m.choose i := by
  have hf (k : ℕ) (hk : k ≤ m) : min k (m - k) ≤ m / 2 := by omega
  have hf₁ := hf i hi
  have hf₂ := hf j hj
  rw [fold_sq hi, fold_sq hj] at h
  have hA : 2 * ((min i (m - i) : ℕ) : ℚ) ≤ m :=
    by exact_mod_cast (show 2 * min i (m - i) ≤ m by omega)
  have hB : 2 * ((min j (m - j) : ℕ) : ℚ) ≤ m :=
    by exact_mod_cast (show 2 * min j (m - j) ≤ m by omega)
  have h' := (pow_le_pow_iff_left₀ (sub_nonneg.mpr hA) (sub_nonneg.mpr hB) (by decide : 2 ≠ 0)).mp h
  have hfold : min j (m - j) ≤ min i (m - i) := by
    exact_mod_cast (show ((min j (m - j) : ℕ) : ℚ) ≤ ((min i (m - i) : ℕ) : ℚ) by linarith)
  rw [← choose_fold hi, ← choose_fold hj]
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) : m.choose a ≤ m.choose b := by
    induction hab using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le hb)).trans ih
  exact hmono hfold hf₁

private theorem binomial_second (m : ℕ) :
    weighted (range (m + 1)) (fun i => (m.choose i : ℚ)) (fun i => referenceD m i ^ 2) =
      (∑ i ∈ range (m + 1), (m.choose i : ℚ)) * m := by
  let w (i : ℕ) := (m.choose i : ℚ)
  have h := birth_death_weighted_zero m w (fun i => (m : ℚ) - i) (fun i => i)
    (fun i => referenceD m i ^ 2) (by simp) (by simp) (fun i hi => by
      have h₀ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq m i)
      push_cast [Nat.cast_sub hi.le] at h₀
      simpa only [w, Nat.cast_add, Nat.cast_one] using h₀.symm)
  have hp : ∀ i : ℕ,
      ((m : ℚ) - i) * (referenceD m (i + 1) ^ 2 - referenceD m i ^ 2) +
        (i : ℚ) * (referenceD m (i - 1) ^ 2 - referenceD m i ^ 2) =
          4 * ((m : ℚ) - referenceD m i ^ 2) := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp [referenceD]
      ring
    · unfold referenceD
      push_cast [Nat.cast_sub (show 1 ≤ i by omega)]
      ring
  have he :
      (weighted (range (m + 1)) w (fun i => 4 * ((m : ℚ) - referenceD m i ^ 2))) = 0 := by
    simpa only [hp] using h
  have hh : weighted (range (m + 1)) w (fun i => 4 * ((m : ℚ) - referenceD m i ^ 2)) =
      4 * ((∑ i ∈ range (m + 1), w i) * m -
        weighted (range (m + 1)) w (fun i => referenceD m i ^ 2)) := by
    unfold weighted
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hh] at he
  exact (by linarith only [he] :
      weighted (range (m + 1)) w (fun i => referenceD m i ^ 2) =
        (∑ i ∈ range (m + 1), w i) * m)

theorem franel_inner_variance (s : ℕ) :
    weighted (range (s + 1)) (fun i => (s.choose i : ℚ) ^ 3) (fun i => referenceD s i ^ 2) ≤
      franel s * s := by
  let S := range (s + 1)
  let w (i : ℕ) := (s.choose i : ℚ)
  let f (i : ℕ) := referenceD s i ^ 2
  let r (i : ℕ) := - w i ^ 2
  have h := weighted_tilt_ge (S := S) (w := w) (f := f) (r := r)
    (fun _ _ => by dsimp [w]; positivity) (by
      intro i hi j hj
      have hi' : i ≤ s := by have := mem_range.mp hi; omega
      have hj' : j ≤ s := by have := mem_range.mp hj; omega
      rcases le_total (f i) (f j) with h | h
      · have h₀ : w j ≤ w i := Nat.cast_le.mpr (choose_anti_sq hi' hj' h)
        have hh := pow_le_pow_left₀ (show 0 ≤ w j by dsimp [w]; positivity) h₀ 2
        exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [r]; linarith) (sub_nonpos.mpr h)
      · have h₀ : w i ≤ w j := Nat.cast_le.mpr (choose_anti_sq hj' hi' h)
        have hh := pow_le_pow_left₀ (show 0 ≤ w i by dsimp [w]; positivity) h₀ 2
        exact mul_nonneg (by dsimp [r]; linarith) (sub_nonneg.mpr h))
  have hmass : 0 < ∑ i ∈ S, w i :=
    sum_pos' (fun _ _ => by dsimp [w]; positivity) ⟨0, by simp [S], by simp [w]⟩
  have h₁ : weighted S w r = -franel s := by
    rw [franel, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by dsimp [w, r]; ring
  have h₂ : weighted S (fun i => w i * r i) f =
      - weighted S (fun i => w i ^ 3) f := by
    unfold weighted
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by dsimp [r]; ring
  rw [h₁, h₂, show weighted S w f = (∑ i ∈ S, w i) * s from binomial_second s] at h
  apply le_of_mul_le_mul_left _ hmass
  change (∑ i ∈ S, w i) * weighted S (fun i => w i ^ 3) f ≤ _
  linarith only [h]

def leadingBlock (s : ℕ) (p : Split) : ℚ := (s.choose p.1 : ℚ) ^ 3

theorem leadingBlock_mass (s : ℕ) : (∑ p ∈ splits s, leadingBlock s p) = franel s := by
  rw [franel, splits, Finset.Nat.antidiagonal_eq_map, sum_map]
  rfl

theorem leadingBlock_variance (s : ℕ) :
    weighted (splits s) (leadingBlock s) innerContrast ≤ franel s * s := by
  unfold weighted
  rw [splits, Finset.Nat.antidiagonal_eq_map, sum_map]
  convert franel_inner_variance s using 1
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ s := by have := mem_range.mp hi; omega
  change (s.choose i : ℚ) ^ 3 * ((i : ℚ) - ((s - i : ℕ) : ℚ)) ^ 2 =
    (s.choose i : ℚ) ^ 3 * referenceD s i ^ 2
  rw [Nat.cast_sub hi']
  unfold referenceD
  ring

private theorem franelTilt_mono {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h : referenceD m i ^ 2 ≤ referenceD m j ^ 2) :
    franel i * franel (m - i) ≤ franel j * franel (m - j) := by
  let F (k : ℕ) := franel k * franel (m - k)
  have hreflect (k : ℕ) (hk : k ≤ m) : F (m - k) = F k := by
    simp only [F, Nat.sub_sub_self hk, mul_comm]
  have hfold (k : ℕ) (hk : k ≤ m) : F (min k (m - k)) = F k := by
    rcases le_total k (m - k) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hreflect k hk]
  have hf (k : ℕ) (hk : k ≤ m) : min k (m - k) ≤ m / 2 := by omega
  have hf₁ := hf i hi
  have hf₂ := hf j hj
  rw [fold_sq hi, fold_sq hj] at h
  have hA : 2 * ((min i (m - i) : ℕ) : ℚ) ≤ m :=
    by exact_mod_cast (show 2 * min i (m - i) ≤ m by omega)
  have hB : 2 * ((min j (m - j) : ℕ) : ℚ) ≤ m :=
    by exact_mod_cast (show 2 * min j (m - j) ≤ m by omega)
  have h' := (pow_le_pow_iff_left₀ (sub_nonneg.mpr hA) (sub_nonneg.mpr hB) (by decide : 2 ≠ 0)).mp h
  have hle : min j (m - j) ≤ min i (m - i) :=
    by exact_mod_cast (show ((min j (m - j) : ℕ) : ℚ) ≤ ((min i (m - i) : ℕ) : ℚ) by linarith)
  have hstep (k : ℕ) (hk : k < m / 2) : F (k + 1) ≤ F k := by
    have hr : Monotone franelRatio := monotone_nat_of_le_succ franelRatio_monotone_step
    have hcmp := hr (show k + 1 ≤ m - k by omega)
    have hidx : m - k - 1 = m - (k + 1) := by omega
    unfold franelRatio at hcmp
    rw [Nat.add_sub_cancel, hidx] at hcmp
    have hh := (div_le_div_iff₀ (franel_pos k) (franel_pos (m - (k + 1)))).mp hcmp
    simpa only [F, mul_comm (franel (m - k))] using hh
  change F i ≤ F j
  rw [← hfold i hi, ← hfold j hj]
  have hanti {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) : F b ≤ F a := by
    induction hab using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact ih.trans (hstep k (hk.trans_le hb))
  exact hanti hle hf₁

end Variance


section ForwardVarianceProof

def varianceTest (m : ℕ) (B x : ℚ) : ℚ := x * (1 - (x / 4 + (m : ℚ) / 2) / B)

def varianceTarget (m : ℕ) (B : ℚ) : ℚ := (m : ℚ) ^ 2 / (2 * (m : ℚ) - 1) * (1 - m / B)

theorem varianceTest_mono {m : ℕ} {B x y : ℚ} (hB : ((m : ℚ) ^ 2 + m) / 2 ≤ B)
    (hp : 0 < B) (hxy : x ≤ y) (hy : y ≤ (m : ℚ) ^ 2) :
    varianceTest m B x ≤ varianceTest m B y := by
  have h₁ : 0 ≤ B - (x + y) / 4 - (m : ℚ) / 2 := by linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hxy) h₁
  have he : B * (varianceTest m B y - varianceTest m B x) =
      (y - x) * (B - (x + y) / 4 - (m : ℚ) / 2) := by
    unfold varianceTest
    field_simp [hp.ne']
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he ▸ hmul) hp)

theorem referenceD_sq_le {m i : ℕ} (hi : i ≤ m) :
    referenceD m i ^ 2 ≤ (m : ℚ) ^ 2 := by
  have hi' : (i : ℚ) ≤ m := by exact_mod_cast hi
  have h₀ : (0 : ℚ) ≤ i := by positivity
  unfold referenceD
  nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr hi')]

theorem reference_variance_test {m : ℕ} {B : ℚ} (hm : 2 ≤ m) (hB : 0 < B) :
    referenceMass m * varianceTarget m B ≤
      weighted (range (m + 1)) (referenceWeight m) (fun i => varianceTest m B (referenceD m i ^ 2)) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hD : 0 < 2 * (m : ℚ) - 1 := by linarith
  have hs : referenceMoment m 2 = referenceMass m * ((m : ℚ) ^ 2 / (2 * (m : ℚ) - 1)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hD.ne').mpr
    rw [mul_comm (referenceMoment m 2), reference_second, mul_comm]
  have hf := reference_fourth_le hm
  have h₄ := mul_le_mul_of_nonneg_right hf (show 0 ≤ (4 * B)⁻¹ by positivity)
  have he :
      weighted (range (m + 1)) (referenceWeight m) (fun i => varianceTest m B (referenceD m i ^ 2)) =
        referenceMoment m 2 * (1 - (m : ℚ) / (2 * B)) -
          referenceMoment m 4 * (4 * B)⁻¹ := by
    unfold referenceMoment weighted
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold varianceTest
    field_simp [hB.ne']
    ring
  rw [he, varianceTarget, ← mul_assoc, ← hs]
  have he' : referenceMoment m 2 * (1 - (m : ℚ) / B) =
      referenceMoment m 2 * (1 - (m : ℚ) / (2 * B)) -
        (2 * (m : ℚ) * referenceMoment m 2) * (4 * B)⁻¹ := by
    field_simp [hB.ne']
    ring
  linarith only [he', h₄]

def leadingSplit (m i : ℕ) : ℚ := referenceWeight m i * (franel i * franel (m - i))

theorem leading_split_variance_test {m : ℕ} {B : ℚ} (hm : 2 ≤ m) (hB : 0 < B)
    (hB' : ((m : ℚ) ^ 2 + m) / 2 ≤ B) :
    (∑ i ∈ range (m + 1), leadingSplit m i) * varianceTarget m B ≤
      weighted (range (m + 1)) (leadingSplit m) (fun i => varianceTest m B (referenceD m i ^ 2)) := by
  let S := range (m + 1)
  let r (i : ℕ) := franel i * franel (m - i)
  let f (i : ℕ) := varianceTest m B (referenceD m i ^ 2)
  have hp : 0 < referenceMass m :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨0, by simp, by simp [referenceWeight]⟩
  have h := weighted_tilt_ge (S := S) (w := referenceWeight m) (r := r) (f := f)
    (fun _ _ => sq_nonneg _) (by
      intro i hi j hj
      have hi' : i ≤ m := by have := mem_range.mp hi; omega
      have hj' : j ≤ m := by have := mem_range.mp hj; omega
      rcases le_total (referenceD m i ^ 2) (referenceD m j ^ 2) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (franelTilt_mono hi' hj' h))
          (sub_nonpos.mpr (varianceTest_mono hB' hB h (referenceD_sq_le hj')))
      · exact mul_nonneg (sub_nonneg.mpr (franelTilt_mono hj' hi' h))
          (sub_nonneg.mpr (varianceTest_mono hB' hB h (referenceD_sq_le hi'))))
  have hnn : 0 ≤ weighted S (referenceWeight m) r :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (mul_pos (franel_pos _) (franel_pos _)).le
  have he := (mul_le_mul_of_nonneg_left (reference_variance_test hm hB) hnn).trans h
  apply le_of_mul_le_mul_left _ hp
  change referenceMass m * (weighted S (referenceWeight m) r * varianceTarget m B) ≤ _
  rw [mul_left_comm (referenceMass m)]
  exact he

def leadingWeight (m : ℕ) (p q : Split) : ℚ :=
  referenceWeight m (p.1 + p.2) * (leadingBlock (p.1 + p.2) p * leadingBlock (q.1 + q.2) q)

private theorem leadingWeight_nonneg (m : ℕ) (p q : Split) : 0 ≤ leadingWeight m p q := by
  unfold leadingWeight referenceWeight leadingBlock
  positivity

theorem splitContrast_eq {m : ℕ} {st p q : Split}
    (hst : st ∈ splits m) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    splitContrast p q = referenceD m st.1 ^ 2 := by
  have ha : (p.1 : ℚ) + p.2 = st.1 := by exact_mod_cast mem_splits.mp hp
  have hb : (q.1 : ℚ) + q.2 = st.2 := by exact_mod_cast mem_splits.mp hq
  have hc : (st.1 : ℚ) + st.2 = m := by exact_mod_cast mem_splits.mp hst
  rw [splitContrast, ha, hb, referenceD]
  rw [show (st.1 : ℚ) - st.2 = 2 * (st.1 : ℚ) - m by linarith]

private theorem leading_on_split {m : ℕ} {st : Split} (F : ℚ) :
    (∑ p ∈ splits st.1, ∑ q ∈ splits st.2, leadingWeight m p q * F) =
      referenceWeight m st.1 * (franel st.1 * franel st.2) * F := by
  calc
    _ = ∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        (referenceWeight m st.1 * F) * (leadingBlock st.1 p * leadingBlock st.2 q) := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      rw [leadingWeight, mem_splits.mp hp, mem_splits.mp hq]
      ring
    _ = _ := by
      simp only [← mul_sum, ← sum_mul, leadingBlock_mass]
      ring

private theorem leading_split_mass (m : ℕ) :
    fiberSum m (leadingWeight m) = ∑ i ∈ range (m + 1), leadingSplit m i := by
  unfold fiberSum
  have hs (st : Split) :
      (∑ p ∈ splits st.1, ∑ q ∈ splits st.2, leadingWeight m p q) =
        referenceWeight m st.1 * (franel st.1 * franel st.2) := by
    simpa only [mul_one] using leading_on_split (m := m) (st := st) 1
  simp_rw [hs]
  rw [splits, Finset.Nat.antidiagonal_eq_map, sum_map]
  rfl

private theorem leading_split_test (m : ℕ) (B : ℚ) :
    fiberSum m (fun p q => leadingWeight m p q * varianceTest m B (splitContrast p q)) =
      weighted (range (m + 1)) (leadingSplit m) (fun i => varianceTest m B (referenceD m i ^ 2)) := by
  unfold fiberSum weighted
  calc
    _ = ∑ st ∈ splits m,
        referenceWeight m st.1 * (franel st.1 * franel st.2) *
          varianceTest m B (referenceD m st.1 ^ 2) := by
      apply sum_congr rfl
      intro st hst
      rw [← leading_on_split]
      apply sum_congr rfl
      intro p hp
      exact sum_congr rfl fun q hq => by dsimp only; rw [splitContrast_eq hst hp hq]
    _ = _ := by rw [splits, Finset.Nat.antidiagonal_eq_map, sum_map]; rfl

end ForwardVarianceProof


section ForwardVarianceConclusion

private theorem leading_pair_inner (s t : ℕ) :
    (∑ p ∈ splits s, ∑ q ∈ splits t,
      (leadingBlock s p * leadingBlock t q) * (innerContrast p + innerContrast q)) ≤
        (franel s * franel t) * ((s : ℚ) + t) := by
  have he :
      (∑ p ∈ splits s, ∑ q ∈ splits t,
        (leadingBlock s p * leadingBlock t q) * (innerContrast p + innerContrast q)) =
      weighted (splits s) (leadingBlock s) innerContrast * franel t +
        franel s * weighted (splits t) (leadingBlock t) innerContrast := by
    unfold weighted
    rw [← leadingBlock_mass s, ← leadingBlock_mass t, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (leadingBlock_variance s) (franel_pos t).le
  have h₂ := mul_le_mul_of_nonneg_left (leadingBlock_variance t) (franel_pos s).le
  linarith only [h₁, h₂]

private theorem leading_tilt_variance_test {T m : ℕ} (hm : m < T) :
    fiberSum m (fun p q => leadingWeight m p q *
        varianceTest m ((T : ℚ) + 1 - m) (splitContrast p q)) ≤
      fiberSum m (fun p q => leadingWeight m p q *
        (balancedTilt T (m / 4) p q * splitContrast p q)) := by
  let B : ℚ := (T : ℚ) + 1 - m
  have hB : 0 < B := by
    have h : (m : ℚ) < T := by exact_mod_cast hm
    dsimp [B]
    linarith
  unfold fiberSum
  apply sum_le_sum
  intro st hst
  let d : ℚ := referenceD m st.1 ^ 2
  let A : ℚ := referenceWeight m st.1 * d / (2 * B)
  let C : ℚ := referenceWeight m st.1 * (d * (1 - (d / 4) / B))
  have hA : 0 ≤ A := by unfold A d referenceWeight; positivity
  have hstq : (st.1 : ℚ) + st.2 = m := by exact_mod_cast mem_splits.mp hst
  have hF :
      (∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        leadingWeight m p q * varianceTest m B (splitContrast p q)) =
        C * (franel st.1 * franel st.2) - A * ((franel st.1 * franel st.2) * m) := by
    calc
      _ = ∑ p ∈ splits st.1, ∑ q ∈ splits st.2, leadingWeight m p q * varianceTest m B d := by
        apply sum_congr rfl
        intro p hp
        exact sum_congr rfl fun q hq => by rw [splitContrast_eq hst hp hq]
      _ = _ := by
        rw [leading_on_split]
        dsimp only [varianceTest, A, C]
        field_simp [hB.ne']
        ring
  have hT :
      (∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        leadingWeight m p q * ((1 - (splitContrast p q / 4 +
          (innerContrast p + innerContrast q) / 2) / B) * splitContrast p q)) =
        C * (franel st.1 * franel st.2) -
          A * (∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
            (leadingBlock st.1 p * leadingBlock st.2 q) * (innerContrast p + innerContrast q)) := by
    have hCsum : C * (franel st.1 * franel st.2) =
        ∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
          C * (leadingBlock st.1 p * leadingBlock st.2 q) := by
      simp only [← mul_sum, ← sum_mul, leadingBlock_mass]
    rw [hCsum]
    simp only [mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q hq
    dsimp only [C, A]
    rw [leadingWeight, mem_splits.mp hp, mem_splits.mp hq, splitContrast_eq hst hp hq]
    field_simp [hB.ne']
    ring
  have hI := mul_le_mul_of_nonneg_left (leading_pair_inner st.1 st.2) hA
  rw [hstq] at hI
  rw [hF]
  calc
    _ ≤ (∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        leadingWeight m p q * ((1 - (splitContrast p q / 4 +
          (innerContrast p + innerContrast q) / 2) / B) * splitContrast p q)) := by
      rw [hT]
      exact sub_le_sub_left hI _
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      have hsum : p.1 + p.2 + (q.1 + q.2) = m := by
        rw [mem_splits.mp hp, mem_splits.mp hq, mem_splits.mp hst]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (balancedTilt_bounds hm hsum).1 (sq_nonneg _)) (leadingWeight_nonneg ..)

def leadingScale (T m : ℕ) : ℚ :=
  ((T : ℚ) - (m / 4 : ℕ)) ^ (2 * m) * scaledFactor T (m / 4) (m / 4) ^ 4 /
    (m.factorial : ℚ) ^ 2

private theorem blockWeight_scaled {T r s : ℕ} {p : Split} (hr : r < T)
    (hp : p ∈ splits s) :
    blockWeight T p = leadingBlock s p *
      (scaledFactor T r p.1 * scaledFactor T r p.2) *
      (((T : ℚ) - r) ^ (2 * s) / (s.factorial : ℚ) ^ 2) := by
  have hp' := mem_splits.mp hp
  have hr' : (r : ℚ) < T := by exact_mod_cast hr
  have hf : ((s.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hf₁ := Nat.choose_mul_factorial_mul_factorial (n := p.1 + p.2) (k := p.1) (by omega)
  rw [Nat.add_sub_cancel_left] at hf₁
  have hf₀ := congrArg (fun x : ℕ => (x : ℚ)) hf₁
  push_cast at hf₀
  rw [hp'] at hf₀
  simp only [blockWeight, weight, Int.cast_natCast]
  push_cast
  rw [hp']
  unfold leadingBlock scaledFactor
  rw [← hp', mul_add, pow_add, mul_comm (2 : ℕ) p.1, mul_comm (2 : ℕ) p.2, pow_mul, pow_mul,
    hp']
  field_simp [show (T : ℚ) - r ≠ 0 by linarith, hf]
  rw [← hf₀]
  ring

theorem middleWeight_eq_leading {T m : ℕ} {p q : Split} (hm : m < T)
    (htotal : p.1 + p.2 + (q.1 + q.2) = m) :
    middleWeight T p q = leadingScale T m * (leadingWeight m p q * balancedTilt T (m / 4) p q) := by
  let r := m / 4
  let s := p.1 + p.2
  let t := q.1 + q.2
  have hst : s + t = m := htotal
  have hr : r < T := by dsimp [r]; omega
  have hS : 0 < scaledFactor T r r := scaledFactor_pos hr hr.le
  have hfS : ((s.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hfT : ((t.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hfM : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hf := Nat.choose_mul_factorial_mul_factorial (n := s + t) (k := s) (by omega)
  rw [Nat.add_sub_cancel_left] at hf
  have hc := congrArg (fun x : ℕ => (x : ℚ)) hf
  push_cast at hc
  rw [hst] at hc
  unfold middleWeight
  rw [blockWeight_scaled hr (s := s) (mem_splits.mpr rfl),
    blockWeight_scaled hr (s := t) (mem_splits.mpr rfl)]
  change (leadingBlock s p * (scaledFactor T r p.1 * scaledFactor T r p.2) *
      (((T : ℚ) - r) ^ (2 * s) / (s.factorial : ℚ) ^ 2)) *
    (leadingBlock t q * (scaledFactor T r q.1 * scaledFactor T r q.2) *
      (((T : ℚ) - r) ^ (2 * t) / (t.factorial : ℚ) ^ 2)) =
    (((T : ℚ) - r) ^ (2 * m) * scaledFactor T r r ^ 4 / (m.factorial : ℚ) ^ 2) *
      ((referenceWeight m s * (leadingBlock s p * leadingBlock t q)) * balancedTilt T r p q)
  rw [show ((T : ℚ) - r) ^ (2 * m) = ((T : ℚ) - r) ^ (2 * s) *
      ((T : ℚ) - r) ^ (2 * t) by rw [← pow_add, ← mul_add, hst]]
  unfold balancedTilt balancedFactor referenceWeight
  field_simp [hS.ne', hfS, hfT, hfM]
  rw [← hc]
  ring

theorem forwardVariance : ForwardVariance := by
  intro T m hm hT
  have hsmall := forward_cutoff_lt hm hT
  have hsupport : m < T := by omega
  let B : ℚ := (T : ℚ) + 1 - m
  have hcut := hT
  change 2 * m * (4 * m - 1) ≤ T at hcut
  have hcut' := Nat.cast_le (α := ℚ).mpr hcut
  push_cast [Nat.cast_sub (show 1 ≤ 4 * m by omega)] at hcut'
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hB : ((m : ℚ) ^ 2 + m) / 2 ≤ B := by
    dsimp [B]
    nlinarith only [hcut', mul_nonneg (show 0 ≤ (m : ℚ) by positivity)
      (show 0 ≤ (m : ℚ) - 2 by linarith)]
  have hB₀ : 0 < B := by
    dsimp [B]
    have h : (m : ℚ) < T := by exact_mod_cast hsupport
    linarith
  have hB₁ : (m : ℚ) ≤ B := by
    have h := mul_nonneg (show 0 ≤ (m : ℚ) by positivity) (show 0 ≤ (m : ℚ) - 1 by linarith)
    nlinarith only [hB, h]
  let c := varianceTarget m B
  have hc : 0 ≤ c := by
    unfold c varianceTarget
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith))
      (sub_nonneg.mpr ((div_le_one hB₀).mpr hB₁))
  let K := leadingScale T m
  have hK : 0 ≤ K := by
    have hr : ((m / 4 : ℕ) : ℚ) ≤ T := by exact_mod_cast (show m / 4 ≤ T by omega)
    unfold K leadingScale
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr) _) (by positivity)) (sq_nonneg _)
  have h₀ : fiberSum m (fun p q => leadingWeight m p q * balancedTilt T (m / 4) p q) ≤
      fiberSum m (leadingWeight m) := by
    apply fiberSum_mono
    intro st hst p hp q hq
    have hsum : p.1 + p.2 + (q.1 + q.2) = m := by
      rw [mem_splits.mp hp, mem_splits.mp hq, mem_splits.mp hst]
    exact mul_le_of_le_one_right (leadingWeight_nonneg ..) (balancedTilt_bounds hsupport hsum).2
  have h₁ : fiberSum m (leadingWeight m) * c ≤
      fiberSum m (fun p q => leadingWeight m p q * varianceTest m B (splitContrast p q)) := by
    rw [leading_split_mass, leading_split_test]
    exact leading_split_variance_test hm hB₀ hB
  have he :
      ∀ f : Split → Split → ℚ, fiberSum m (fun p q => middleWeight T p q * f p q) =
        K * fiberSum m (fun p q => leadingWeight m p q * (balancedTilt T (m / 4) p q * f p q)) := by
    intro f
    rw [← fiberSum_mul_left]
    unfold fiberSum
    apply sum_congr rfl
    intro st hst
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    have hsum : p.1 + p.2 + (q.1 + q.2) = m := by
      rw [mem_splits.mp hp, mem_splits.mp hq, mem_splits.mp hst]
    dsimp only [K]
    rw [middleWeight_eq_leading hsupport hsum]
    ring
  have hmass := he (fun _ _ => 1)
  simp only [mul_one] at hmass
  change mass T m * c ≤ splitMoment T m
  rw [mass, hmass, splitMoment, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((mul_le_mul_of_nonneg_right h₀ hc).trans h₁).trans (leading_tilt_variance_test hsupport)) hK

/-- The forward branch, for every degree at least two and at the exact cutoff. -/
theorem uniform_forward_pos {T m : ℕ} (hm : 2 ≤ m) (hT : edgeCutoff .forward m ≤ T) :
    0 < sideGap .forward T m :=
  forward_edge_pos forwardScoreSlope forwardVariance hm hT

theorem uniformEdge_of_reverse (hreverse : ReverseUniformEdge) : UniformEdge :=
  uniformEdge_of_estimates forwardScoreSlope forwardVariance hreverse

theorem uniformEdge_iff_reverse : UniformEdge ↔ ReverseUniformEdge :=
  ⟨fun h => h .reverse, uniformEdge_of_reverse⟩

end ForwardVarianceConclusion


section ReverseEdge

def reverseBlockWeight (T : ℕ) (p : Split) : ℚ :=
  blockWeight T (T - p.1, T - p.2)

def reverseMiddleWeight (T : ℕ) (p q : Split) : ℚ :=
  reverseBlockWeight T p * reverseBlockWeight T q

def reverseMass (T e : ℕ) : ℚ := fiberSum e (reverseMiddleWeight T)

def reverseSplitMoment (T e : ℕ) : ℚ :=
  fiberSum e (fun p q => reverseMiddleWeight T p q * splitContrast p q)

theorem reverseBlockWeight_pos {T : ℕ} {p : Split} :
    0 < reverseBlockWeight T p := by
  unfold reverseBlockWeight blockWeight weight
  have h₁ := Nat.choose_pos (n := T) (k := T - p.1) (Nat.sub_le ..)
  have h₂ := Nat.choose_pos (n := T) (k := T - p.2) (Nat.sub_le ..)
  have hc := Nat.choose_pos (n := (T - p.1) + (T - p.2)) (k := T - p.1) (by omega)
  positivity

theorem reverseMass_pos (T e : ℕ) : 0 < reverseMass T e := by
  unfold reverseMass fiberSum
  have h (p q : Split) : 0 < reverseMiddleWeight T p q :=
    mul_pos reverseBlockWeight_pos reverseBlockWeight_pos
  apply sum_pos' (fun st _ => sum_nonneg fun p _ => sum_nonneg fun q _ => (h p q).le)
  refine ⟨(e, 0), mem_splits.mpr (Nat.add_zero _), ?_⟩
  apply sum_pos' (fun p _ => sum_nonneg fun q _ => (h p q).le)
  refine ⟨(e, 0), mem_splits.mpr (Nat.add_zero _), ?_⟩
  apply sum_pos' (fun q _ => (h (e, 0) q).le)
  exact ⟨(0, 0), mem_splits.mpr rfl, h _ _⟩

private theorem reverseBlock_sum {T e : ℕ} (he : e ≤ T) :
    (∑ p ∈ splits e, reverseBlockWeight T p) = (reversedRowInt T e : ℚ) := by
  rw [reversedRowInt, if_pos (show e ≤ 2 * T by omega), rowInt_eq, coeff_a, Int.cast_sum]
  let S := (splits (2 * T - e)).filter (fun p => p.1 ≤ T ∧ p.2 ≤ T)
  have hS (p : Split) : p ∈ S ↔ p.1 + p.2 = 2 * T - e ∧ p.1 ≤ T ∧ p.2 ≤ T := by
    simp [S, mem_splits]
  have hzero :
      (∑ p ∈ S, blockWeight T p) =
        ∑ p ∈ splits (2 * T - e), blockWeight T p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hnp
    have hn : ¬(p.1 ≤ T ∧ p.2 ≤ T) := fun h => hnp (mem_filter.mpr ⟨hp, h⟩)
    rcases (show T < p.1 ∨ T < p.2 by omega) with h | h <;>
      simp [blockWeight, weight, Nat.choose_eq_zero_of_lt h]
  change _ = ∑ p ∈ splits (2 * T - e), blockWeight T p
  rw [← hzero]
  apply sum_bij (fun p _ => (T - p.1, T - p.2))
  · intro p hp
    have h := mem_splits.mp hp
    exact (hS _).mpr ⟨by dsimp; omega, Nat.sub_le .., Nat.sub_le ..⟩
  · intro p hp q hq h
    have hp' := mem_splits.mp hp
    have hq' := mem_splits.mp hq
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  · intro q hq
    obtain ⟨h, h₁, h₂⟩ := (hS q).mp hq
    refine ⟨(T - q.1, T - q.2), mem_splits.mpr ?_, Prod.ext ?_ ?_⟩ <;> dsimp <;> omega
  · intro p _
    rfl

private theorem sum_range_list (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.sum_append, sum_range_succ, ih]

/-- On the reverse cutoff support all reflected index pairs can be written on
the full deficit fiber. The coefficient on the right is the official gap. -/
theorem reverse_gap_fiber {T e : ℕ} (he : e + 1 ≤ T) :
    fiberSum e (fun p q => reverseBlockWeight (T - 1) p * reverseBlockWeight (T + 1) q -
      reverseMiddleWeight T p q) = (sideGap .reverse T e : ℚ) := by
  have hT : 0 < T := by omega
  rw [← reverseInt_eq hT (show e ≤ 4 * T by omega), gapInt, sumRange_eq, Int.cast_sum]
  unfold fiberSum
  rw [splits, Finset.Nat.antidiagonal_eq_map, sum_map]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  change (∑ p ∈ splits i, ∑ q ∈ splits (e - i),
      (reverseBlockWeight (T - 1) p * reverseBlockWeight (T + 1) q -
        reverseBlockWeight T p * reverseBlockWeight T q)) =
    ((reversedRowInt (T - 1) i * reversedRowInt (T + 1) (e - i) -
      reversedRowInt T i * reversedRowInt T (e - i) : ℤ) : ℚ)
  push_cast
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, reverseBlock_sum (show i ≤ T - 1 by omega),
    reverseBlock_sum (show i ≤ T by omega), reverseBlock_sum (show e - i ≤ T + 1 by omega),
    reverseBlock_sum (show e - i ≤ T by omega)]

def reverseRatio (n T : ℕ) (p : Split) : ℚ :=
  reverseBlockWeight n p / reverseBlockWeight T p

/-- Symmetrized reverse product, with the middle-row mass still unnormalized. -/
theorem reverse_gap_ratios {T e : ℕ} (he : e + 1 ≤ T) :
    (sideGap .reverse T e : ℚ) =
      fiberSum e (fun p q => reverseMiddleWeight T p q *
        ((reverseRatio (T - 1) T p * reverseRatio (T + 1) T q +
          reverseRatio (T - 1) T q * reverseRatio (T + 1) T p) / 2 - 1)) := by
  let U (p q : Split) := reverseBlockWeight (T - 1) p * reverseBlockWeight (T + 1) q
  have hs : fiberSum e (fun p q => (U p q + U q p) / 2) = fiberSum e U := by
    calc
      _ = (1 / 2 : ℚ) * (fiberSum e U + fiberSum e (fun p q => U q p)) := by
        simp only [← fiberSum_add, ← fiberSum_mul_left]
        congr 1
        funext p q
        ring
      _ = _ := by rw [fiberSum_swap]; ring
  have hbase := reverse_gap_fiber he
  change fiberSum e (fun p q => U p q - reverseMiddleWeight T p q) = _ at hbase
  rw [← hbase]
  calc
    _ = fiberSum e (fun p q => (U p q + U q p) / 2 - reverseMiddleWeight T p q) := by
      simp only [fiberSum, sum_sub_distrib]
      exact congrArg (fun x => x - fiberSum e (reverseMiddleWeight T)) hs.symm
    _ = _ := by
      unfold fiberSum
      apply sum_congr rfl
      intro st _
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      dsimp only [reverseRatio, reverseMiddleWeight, U]
      field_simp [(reverseBlockWeight_pos (T := T) (p := p)).ne',
        (reverseBlockWeight_pos (T := T) (p := q)).ne']

def reverseZ (T e : ℕ) : ℚ := (e : ℚ) / T

def reverseMu (e : ℕ) : ℚ := (e : ℚ) ^ 2 / (2 * (e : ℚ) - 1)

/-- The local square/gap comparison from (10), using η ≤ z. -/
def ReverseGapEstimate : Prop :=
  ∀ T e : ℕ, 2 ≤ e → edgeCutoff .reverse e ≤ T →
    2 * (1 - reverseZ T e) * (1 - 2 * reverseZ T e) * reverseSplitMoment T e -
        (e : ℚ) * (1 + 6 * reverseZ T e) * reverseMass T e ≤
      (T : ℚ) ^ 2 * (sideGap .reverse T e : ℚ)

/-- The reweighted variance estimate in (12), with the exponential replaced
by its rational lower bound. -/
def ReverseVarianceEstimate : Prop :=
  ∀ T e : ℕ, 2 ≤ e → edgeCutoff .reverse e ≤ T →
    (reverseMu e * (1 - 2 * reverseZ T e) * (1 - 5 * reverseZ T e / 4)) * reverseMass T e ≤
      reverseSplitMoment T e

theorem reverse_z_bounds {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T) :
    0 ≤ reverseZ T e ∧ reverseZ T e ≤ 1 / (25 * (e : ℚ)) ∧ reverseZ T e ≤ 1 / 50 := by
  change 25 * e ^ 2 ≤ T at hT
  have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
  have hT' : 25 * (e : ℚ) ^ 2 ≤ T := by exact_mod_cast hT
  have ht : (0 : ℚ) < T := by nlinarith only [hT', sq_nonneg ((e : ℚ) - 2), he']
  have h : reverseZ T e ≤ 1 / (25 * (e : ℚ)) :=
    (div_le_div_iff₀ ht (by positivity)).mpr (by nlinarith only [hT'])
  exact ⟨by unfold reverseZ; positivity, h,
    h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))⟩

/-- Exact rational final margin in the upper-deficit argument. -/
theorem reverse_margin {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T) :
    0 < 2 * (1 - reverseZ T e) * (1 - 2 * reverseZ T e) *
      (reverseMu e * (1 - 2 * reverseZ T e) * (1 - 5 * reverseZ T e / 4)) -
        (e : ℚ) * (1 + 6 * reverseZ T e) := by
  let z := reverseZ T e
  obtain ⟨hz, hz', hz''⟩ := reverse_z_bounds he hT
  have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
  have hD : 0 < 2 * (e : ℚ) - 1 := by linarith
  have hprod := prod_pair_lower (a := z) (b := 2 * z) (c := 2 * z) (d := 5 * z / 4)
    hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hprod' : 1 - 25 * z / 4 ≤ ((1 - z) * (1 - 2 * z)) * ((1 - 2 * z) * (1 - 5 * z / 4)) :=
    le_trans (by ring_nf; rfl) hprod
  have hmul := mul_le_mul_of_nonneg_left hprod' (show 0 ≤ 2 * reverseMu e by
    unfold reverseMu
    positivity)
  have hzmul : (e : ℚ) * z ≤ 1 / 25 := by
    have h := mul_le_mul_of_nonneg_left hz' (show 0 ≤ (e : ℚ) by positivity)
    have hh : (e : ℚ) * (1 / (25 * (e : ℚ))) = 1 / 25 := by
      field_simp [show (e : ℚ) ≠ 0 by linarith]
    rwa [hh] at h
  have hl : 0 < 2 * (e : ℚ) * (1 - 25 * z / 4) - (2 * (e : ℚ) - 1) * (1 + 6 * z) := by
    nlinarith only [hzmul, hz]
  have he₁ : 0 < 2 * reverseMu e * (1 - 25 * z / 4) - (e : ℚ) * (1 + 6 * z) := by
    have h := mul_pos (div_pos (show (0 : ℚ) < e by linarith) hD) hl
    calc
      0 < _ := h
      _ = _ := by
        unfold reverseMu
        field_simp [hD.ne']
        ring_nf
        field_simp [show (-1 : ℚ) + (e : ℚ) * 2 ≠ 0 by linarith]
        ring
  change 0 < 2 * (1 - z) * (1 - 2 * z) * (reverseMu e * (1 - 2 * z) * (1 - 5 * z / 4)) - _
  linarith only [he₁, hmul]

theorem uniform_reverse_of_estimates (hgap : ReverseGapEstimate) (hvar : ReverseVarianceEstimate) :
    ReverseUniformEdge := by
  intro T e he _ hT
  have he' : 2 ≤ e := by omega
  have hn := reverse_margin he' hT
  obtain ⟨hz, _, hz'⟩ := reverse_z_bounds he' hT
  have hmul : 0 ≤ 2 * (1 - reverseZ T e) * (1 - 2 * reverseZ T e) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h := mul_le_mul_of_nonneg_left (hvar T e he' hT) hmul
  have hpos := mul_pos hn (reverseMass_pos T e)
  have hh := hgap T e he' hT
  have hstrict : 0 < (T : ℚ) ^ 2 * (sideGap .reverse T e : ℚ) :=
    by linarith only [h, hpos, hh]
  have hh' : 0 ≤ (sideGap .reverse T e : ℚ) := by
    by_contra! hneg
    exact hstrict.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)
  exact_mod_cast hh'

theorem uniformEdge_of_reverse_estimates (hgap : ReverseGapEstimate) (hvar : ReverseVarianceEstimate) :
    UniformEdge :=
  uniformEdge_of_reverse (uniform_reverse_of_estimates hgap hvar)

end ReverseEdge

end Sun491762.Coverage.Uniform

/-! The upper-deficit estimates for the official mo-491762 coefficient gap. -/

namespace Sun491762.Coverage.Uniform.Reverse

open Finset
open scoped Nat

noncomputable section

/-! ### Reflected row weights -/

private def central (T : ℕ) : ℚ := T.centralBinom

private theorem central_pos (T : ℕ) : 0 < central T := by
  unfold central
  exact_mod_cast Nat.centralBinom_pos T

private theorem central_step (T : ℕ) :
    central (T + 1) = (2 * (2 * (T : ℚ) + 1) / (T + 1)) * central T := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.succ_mul_centralBinom_succ T)
  push_cast at h
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity : (T : ℚ) + 1 ≠ 0)).mpr
  simpa only [central, mul_comm ((T : ℚ) + 1)] using h

private theorem central_log_convex {T : ℕ} (hT : 0 < T) :
    central T ^ 2 ≤ central (T - 1) * central (T + 1) := by
  have hn : T - 1 + 1 = T := by omega
  have hl := central_step (T - 1)
  have hu := central_step T
  rw [hn, Nat.cast_sub (show 1 ≤ T by omega), Nat.cast_one] at hl
  have ht : (0 : ℚ) < T := by exact_mod_cast hT
  have hratio : 2 * (2 * ((T : ℚ) - 1) + 1) / ((T : ℚ) - 1 + 1) ≤
      2 * (2 * (T : ℚ) + 1) / ((T : ℚ) + 1) := by
    rw [sub_add_cancel]
    apply (div_le_div_iff₀ ht (by positivity)).mpr
    linarith
  rw [hu, pow_two]
  have h := mul_le_mul_of_nonneg_right hratio
    (mul_nonneg (central_pos (T - 1)).le (central_pos T).le)
  rw [← mul_assoc, ← hl] at h
  linarith only [h]

private theorem reverseBlock_symm (T i j : ℕ) :
    reverseBlockWeight T (i, j) = reverseBlockWeight T (j, i) :=
  blockWeight_symm T _ _

private theorem reverseBlock_zero (T : ℕ) :
    reverseBlockWeight T (0, 0) = central T := by
  simp [reverseBlockWeight, blockWeight, Sun491762.weight, central, Nat.centralBinom, two_mul]

private theorem descFactorial_pos {n k : ℕ} (h : k ≤ n) :
    0 < (n.descFactorial k : ℚ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos h)

/-- Factorial cancellation in the reflected block, equation (7). -/
private theorem reverseBlock_formula {T i j : ℕ} (hi : i ≤ T) (hj : j ≤ T) :
    reverseBlockWeight T (i, j) =
      central T * (T.descFactorial i : ℚ) ^ 3 * (T.descFactorial j : ℚ) ^ 3 /
        (((2 * T).descFactorial (i + j) : ℚ) * (i ! : ℚ) ^ 2 * (j ! : ℚ) ^ 2) := by
  have hs : i + j ≤ 2 * T := by omega
  have hc (n k : ℕ) (hk : k ≤ n) :
      (n.choose k : ℚ) = (n ! : ℚ) / ((k ! : ℚ) * ((n - k)! : ℚ)) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast (mul_assoc (n.choose k) (k !) ((n - k)!)).symm.trans
      (Nat.choose_mul_factorial_mul_factorial hk)
  have hd (n k : ℕ) (hk : k ≤ n) :
      (n.descFactorial k : ℚ) = (n ! : ℚ) / ((n - k)! : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast (mul_comm (n.descFactorial k) ((n - k)!)).trans
      (Nat.factorial_mul_descFactorial hk)
  unfold reverseBlockWeight blockWeight Sun491762.weight central Nat.centralBinom
  push_cast
  rw [Nat.choose_symm (n := T) (k := i) hi, Nat.choose_symm (n := T) (k := j) hj,
    hc ((T - i) + (T - j)) (T - i) (by omega),
    hc T i hi, hc T j hj, hc (2 * T) T (by omega), hd T i hi, hd T j hj, hd (2 * T) (i + j) hs,
    show (T - i + (T - j) - (T - i)) = T - j by omega,
    show T - i + (T - j) = 2 * T - (i + j) by omega,
    show 2 * T - T = T by omega]
  field_simp

private theorem descFactorial_step {T i : ℕ} (hi : i ≤ T) :
    (T.descFactorial (i + 1) : ℚ) = (T.descFactorial i : ℚ) * ((T : ℚ) - i) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hi, mul_comm]

private theorem reverseBlock_step {T i j : ℕ} (hi : i ≤ T) (hj : j < T) :
    reverseBlockWeight T (i, j + 1) =
      reverseBlockWeight T (i, j) * (((T : ℚ) - j) ^ 3 /
        ((2 * (T : ℚ) - i - j) * ((j : ℚ) + 1) ^ 2)) := by
  rw [reverseBlock_formula hi (show j + 1 ≤ T by omega), reverseBlock_formula hi hj.le,
    show i + (j + 1) = (i + j) + 1 by omega,
    descFactorial_step (show i + j ≤ 2 * T by omega), descFactorial_step hj.le, Nat.factorial_succ]
  push_cast
  have h₁ : (0 : ℚ) < 2 * (T : ℚ) - i - j := by
    have hi' : (i : ℚ) ≤ T := by exact_mod_cast hi
    have hj' : (j : ℚ) < T := by exact_mod_cast hj
    linarith
  have h₂ : (0 : ℚ) < ((2 * T).descFactorial (i + j) : ℚ) :=
    descFactorial_pos (by omega)
  field_simp [h₁.ne', h₂.ne', show (2 * (T : ℚ) - ((i : ℚ) + j)) ≠ 0 by linarith]
  ring

/-! ### Local gap and transport -/

private def logWeight (T : ℕ) (p : Split) : ℝ :=
  Real.log (reverseBlockWeight T p : ℝ)

private theorem logWeight_step {T i j : ℕ} (hi : i ≤ T) (hj : j < T) :
    logWeight T (i, j + 1) - logWeight T (i, j) =
      3 * Real.log ((T : ℝ) - j) - Real.log (2 * (T : ℝ) - i - j) -
        2 * Real.log ((j : ℝ) + 1) := by
  have ht : (j : ℝ) < T := by exact_mod_cast hj
  have hi' : (i : ℝ) ≤ T := by exact_mod_cast hi
  have hB : 0 < 2 * (T : ℝ) - i - j := by linarith
  have hw : (0 : ℝ) < (reverseBlockWeight T (i, j) : ℝ) := by
    exact_mod_cast (reverseBlockWeight_pos (T := T) (p := (i, j)))
  unfold logWeight
  rw [reverseBlock_step hi hj]
  push_cast
  rw [Real.log_mul hw.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hB.ne' (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem log_sub_bounds {u : ℝ} (_hu : 0 ≤ u) (hu' : u < 1) :
    -u / (1 - u) ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have hp : 0 < 1 - u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  constructor
  · have he : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
    rw [he] at h
    simpa only [neg_div, neg_neg] using neg_le_neg h
  · linarith [Real.log_le_sub_one_of_pos hp]

private theorem log_spread {x : ℝ} (hx : 1 < x) :
    2 / x ≤ Real.log (x + 1) - Real.log (x - 1) ∧
      Real.log (x + 1) - Real.log (x - 1) ≤ 2 / (x - 1) := by
  have h₀ : 0 < x - 1 := by linarith
  have h₁ : 0 < 2 / (x - 1) := by positivity
  have he : 1 + 2 / (x - 1) = (x + 1) / (x - 1) := by
    field_simp
    ring
  have hl := Real.le_log_one_add_of_nonneg h₁.le
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (x - 1) by positivity)
  rw [he, Real.log_div (by linarith : x + 1 ≠ 0) h₀.ne'] at hl
  have hl' : 2 * (2 / (x - 1)) / (2 / (x - 1) + 2) = 2 / x := by
    rw [show 2 / (x - 1) + 2 = 2 * x / (x - 1) by field_simp; ring]
    field_simp
  rw [hl'] at hl
  rw [he, Real.log_div (by linarith : x + 1 ≠ 0) h₀.ne'] at hu
  rw [← he, add_sub_cancel_left] at hu
  exact ⟨hl, hu⟩

private theorem log_curvature {x : ℝ} (hx : 1 < x) :
    -1 / (x ^ 2 - 1) ≤ Real.log (x - 1) + Real.log (x + 1) - 2 * Real.log x ∧
      Real.log (x - 1) + Real.log (x + 1) - 2 * Real.log x ≤ -1 / x ^ 2 := by
  have hp : 0 < x - 1 := by linarith
  have hs : 1 < x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hu : 1 / x ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs
  have he : 1 - 1 / x ^ 2 = ((x - 1) * (x + 1)) / x ^ 2 := by
    field_simp
    ring
  have h := log_sub_bounds (show 0 ≤ 1 / x ^ 2 by positivity) hu
  rw [he, Real.log_div (by positivity) (by positivity),
    Real.log_mul hp.ne' (by linarith : x + 1 ≠ 0), Real.log_pow] at h
  have hr : -(1 / x ^ 2) / (1 - 1 / x ^ 2) = -1 / (x ^ 2 - 1) := by
    rw [show 1 - 1 / x ^ 2 = (x ^ 2 - 1) / x ^ 2 by field_simp]
    field_simp [show x ^ 2 - 1 ≠ 0 by linarith]
  rw [← he, hr] at h
  push_cast at h
  simpa only [neg_div, Nat.cast_ofNat] using h

private def phi (T : ℕ) (p : Split) : ℝ :=
  (logWeight (T + 1) p - logWeight (T - 1) p) / 2

private def curvature (T : ℕ) (p : Split) : ℝ :=
  (logWeight (T - 1) p + logWeight (T + 1) p) / 2 - logWeight T p

private theorem phi_symm (T i j : ℕ) : phi T (i, j) = phi T (j, i) := by
  simp only [phi, logWeight, reverseBlock_symm (T + 1) i j,
    reverseBlock_symm (T - 1) i j]

private theorem curvature_symm (T i j : ℕ) :
    curvature T (i, j) = curvature T (j, i) := by
  simp only [curvature, logWeight, reverseBlock_symm T i j, reverseBlock_symm (T + 1) i j,
    reverseBlock_symm (T - 1) i j]

private theorem phi_step {T e i j : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hs : i + j < e) :
    2 / (T : ℝ) * (1 - (e : ℝ) / T) ≤ phi T (i, j + 1) - phi T (i, j) := by
  have hi : (i : ℝ) + j + 1 ≤ e := by exact_mod_cast (show i + j + 1 ≤ e by omega)
  have ht : 4 * (e : ℝ) ≤ T := by exact_mod_cast hT
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have h₁ := log_spread (x := (T : ℝ) - j) (by linarith)
  have h₂ := log_spread (x := (2 * (T : ℝ) - i - j) / 2) (by linarith)
  have hs' : 0 < 2 * (T : ℝ) - i - j - 2 := by linarith
  have hlog (x : ℝ) (hx : 0 < x) : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx.ne'
  have h₂' : Real.log (2 * (T : ℝ) - i - j + 2) -
      Real.log (2 * (T : ℝ) - i - j - 2) ≤ 4 / (2 * (T : ℝ) - i - j - 2) := by
    have h := h₂.2
    rw [show 2 * (T : ℝ) - i - j + 2 = 2 * ((2 * (T : ℝ) - i - j) / 2 + 1) by ring,
      show 2 * (T : ℝ) - i - j - 2 = 2 * ((2 * (T : ℝ) - i - j) / 2 - 1) by ring,
      hlog _ (by linarith), hlog _ (by linarith)]
    linarith only [h, show 4 / (2 * ((2 * (T : ℝ) - i - j) / 2 - 1)) =
      2 / ((2 * (T : ℝ) - i - j) / 2 - 1) by rw [div_mul_eq_div_div]; norm_num]
  have hstep₁ := logWeight_step (T := T + 1) (i := i) (j := j) (by omega) (by omega)
  have hstep₂ := logWeight_step (T := T - 1) (i := i) (j := j) (by omega) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ T by omega)] at hstep₁ hstep₂
  have hdiff : phi T (i, j + 1) - phi T (i, j) =
      (3 * (Real.log ((T : ℝ) - j + 1) - Real.log ((T : ℝ) - j - 1)) -
        (Real.log (2 * (T : ℝ) - i - j + 2) -
          Real.log (2 * (T : ℝ) - i - j - 2))) / 2 := by
    unfold phi
    rw [show (T : ℝ) + 1 - j = (T : ℝ) - j + 1 by ring,
      show 2 * ((T : ℝ) + 1) - i - j = 2 * (T : ℝ) - i - j + 2 by ring] at hstep₁
    rw [show (T : ℝ) - 1 - j = (T : ℝ) - j - 1 by ring,
      show 2 * ((T : ℝ) - 1) - i - j = 2 * (T : ℝ) - i - j - 2 by ring] at hstep₂
    linarith only [hstep₁, hstep₂]
  have hA : 2 / (T : ℝ) ≤ 2 / ((T : ℝ) - j) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [show 0 ≤ (j : ℝ) by positivity])
  have hp : 0 < (T : ℝ) - e := by linarith
  have ht' : 0 < (T : ℝ) := by linarith
  have hB : 4 / (2 * (T : ℝ) - i - j - 2) ≤ 2 / ((T : ℝ) - e) := by
    apply (div_le_div_iff₀ hs' hp).mpr
    linarith
  have hC : 2 / ((T : ℝ) - e) ≤ 2 / (T : ℝ) * (1 + 2 * (e : ℝ) / T) := by
    apply (div_le_iff₀ hp).mpr
    field_simp
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ e by positivity) (show 0 ≤ (T : ℝ) - 2 * e by linarith)]
  rw [hdiff]
  linarith only [hA, hB, hC, h₁.1, h₂',
    show 2 / (T : ℝ) * (1 - (e : ℝ) / T) =
      (3 * (2 / (T : ℝ)) - 2 / (T : ℝ) * (1 + 2 * (e : ℝ) / T)) / 2 by ring]

private def etaStep (T e : ℕ) : ℝ := (1 + 6 * ((e : ℝ) / T)) / (T : ℝ) ^ 2

private theorem curvature_step {T e i j : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hs : i + j < e) :
    -(etaStep T e) ≤ curvature T (i, j + 1) - curvature T (i, j) := by
  let x : ℝ := (T : ℝ) - j
  let y : ℝ := (T : ℝ) - ((i : ℝ) + j) / 2
  let z : ℝ := (e : ℝ) / T
  have hi : (i : ℝ) + j + 1 ≤ e := by exact_mod_cast (show i + j + 1 ≤ e by omega)
  have ht : 4 * (e : ℝ) ≤ T := by exact_mod_cast hT
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have ht' : (0 : ℝ) < T := by linarith
  have hx : (T : ℝ) - e + 1 ≤ x := by dsimp [x]; linarith
  have hx' : 1 < x := by linarith
  have hy : 1 < y := by dsimp [y]; linarith
  have hy' : y ≤ T := by dsimp [y]; linarith [show 0 ≤ (i : ℝ) + j by positivity]
  have h₁ := (log_curvature hx').1
  have h₂ := (log_curvature hy).2
  have hB : 0 < (T : ℝ) - e := by linarith
  have hdown : (T : ℝ) ^ 2 * (1 - z) ^ 2 ≤ x ^ 2 - 1 := by
    have hz : (T : ℝ) * (1 - z) = (T : ℝ) - e := by
      dsimp [z]
      field_simp
    rw [← mul_pow, hz]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ (T : ℝ) - e + 1 by linarith) hx 2]
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 / 4 := by dsimp [z]; exact (div_le_iff₀ ht').mpr (by linarith)
  have hprod : 1 ≤ (1 + 4 * z) * (1 - z) ^ 2 := by
    nlinarith only [mul_nonneg hz (show 0 ≤ 2 - 7 * z by linarith),
      mul_nonneg hz (sq_nonneg z)]
  have hdown' : 1 / (x ^ 2 - 1) ≤ (1 + 4 * z) / (T : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (by nlinarith [sq_nonneg (x - 1)]) (by positivity)).mpr
    calc
      _ ≤ (T : ℝ) ^ 2 * ((1 + 4 * z) * (1 - z) ^ 2) := by
        simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hprod (sq_nonneg (T : ℝ))
      _ = (1 + 4 * z) * ((T : ℝ) ^ 2 * (1 - z) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdown (by linarith)
  have hup : 1 / (T : ℝ) ^ 2 ≤ 1 / y ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by linarith) hy' 2)
  have hylog (u : ℝ) (hu : 0 < u) : Real.log (2 * u) = Real.log 2 + Real.log u :=
    Real.log_mul (by norm_num) hu.ne'
  have hstep₀ := logWeight_step (T := T) (i := i) (j := j) (by omega) (by omega)
  have hstep₁ := logWeight_step (T := T + 1) (i := i) (j := j) (by omega) (by omega)
  have hstep₂ := logWeight_step (T := T - 1) (i := i) (j := j) (by omega) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ T by omega)] at hstep₁ hstep₂
  have heq : curvature T (i, j + 1) - curvature T (i, j) =
      3 / 2 * (Real.log (x - 1) + Real.log (x + 1) - 2 * Real.log x) -
        (Real.log (y - 1) + Real.log (y + 1) - 2 * Real.log y) / 2 := by
    rw [show (T : ℝ) + 1 - j = x + 1 by dsimp [x]; ring,
      show 2 * ((T : ℝ) + 1) - i - j = 2 * (y + 1) by dsimp [y]; ring] at hstep₁
    rw [show (T : ℝ) - 1 - j = x - 1 by dsimp [x]; ring,
      show 2 * ((T : ℝ) - 1) - i - j = 2 * (y - 1) by dsimp [y]; ring] at hstep₂
    rw [show 2 * (T : ℝ) - i - j = 2 * y by dsimp [y]; ring] at hstep₀
    rw [hylog _ (by linarith)] at hstep₀ hstep₁ hstep₂
    change logWeight T (i, j + 1) - logWeight T (i, j) =
      3 * Real.log x - (Real.log 2 + Real.log y) - 2 * Real.log ((j : ℝ) + 1) at hstep₀
    unfold curvature
    linarith only [hstep₀, hstep₁, hstep₂]
  rw [heq]
  change -((1 + 6 * z) / (T : ℝ) ^ 2) ≤ _
  simp only [neg_div] at h₁ h₂
  linarith only [h₁, h₂, hdown', hup,
    show (1 + 6 * z) / (T : ℝ) ^ 2 =
      (3 / 2) * ((1 + 4 * z) / (T : ℝ) ^ 2) - 1 / (T : ℝ) ^ 2 / 2 by ring]

private theorem curvature_zero {T : ℕ} (hT : 0 < T) :
    0 ≤ curvature T (0, 0) := by
  have hp (n : ℕ) : 0 < (central n : ℝ) := by exact_mod_cast central_pos n
  have h : (central T : ℝ) ^ 2 ≤ (central (T - 1) : ℝ) * (central (T + 1) : ℝ) := by
    exact_mod_cast central_log_convex hT
  have hl := Real.strictMonoOn_log.monotoneOn (show (0 : ℝ) < (central T : ℝ) ^ 2 from pow_pos (hp _) _)
    (show (central (T - 1) : ℝ) * (central (T + 1) : ℝ) ∈ Set.Ioi 0 by
      exact mul_pos (hp _) (hp _)) h
  rw [Real.log_pow, Real.log_mul (hp _).ne' (hp _).ne'] at hl
  unfold curvature logWeight
  simp only [reverseBlock_zero]
  norm_num at hl
  linarith only [hl]

private theorem curvature_bound {T e i j : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hs : i + j ≤ e) : -((i : ℝ) + j) * etaStep T e ≤ curvature T (i, j) := by
  induction j with
  | zero =>
    have hz := curvature_zero (T := T) (by omega)
    rw [curvature_symm T i 0]
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      have h := curvature_step (i := 0) (j := i) he hT (by omega)
      have hh := ih (by omega)
      push_cast at hh ⊢
      linarith only [h, hh]
  | succ j ih =>
    have h := curvature_step (i := i) (j := j) he hT (by omega)
    have hh := ih (by omega)
    push_cast
    linarith only [h, hh]

private def indexWeight (T s i : ℕ) : ℝ :=
  if i ≤ s then (reverseBlockWeight T (i, s - i) : ℝ) else 0

private def blockTotal (T s : ℕ) : ℝ := ∑ i ∈ range (s + 1), indexWeight T s i

private theorem indexWeight_nonneg (T s i : ℕ) : 0 ≤ indexWeight T s i := by
  unfold indexWeight
  split
  · exact_mod_cast (reverseBlockWeight_pos (T := T) (p := (i, s - i))).le
  · rfl

private theorem blockTotal_pos (T s : ℕ) : 0 < blockTotal T s := by
  apply sum_pos' (fun i _ => indexWeight_nonneg T s i)
  refine ⟨0, by simp, ?_⟩
  simp only [indexWeight, Nat.zero_le, if_true]
  exact_mod_cast (reverseBlockWeight_pos (T := T) (p := (0, s - 0)))

private def law (T s i : ℕ) : ℝ := indexWeight T s i / blockTotal T s

private theorem law_mass (T s : ℕ) : prefixMass (law T s) (s + 1) = 1 := by
  unfold prefixMass law
  rw [← sum_div, ← blockTotal, div_self (blockTotal_pos T s).ne']

private theorem law_reflect {T s i : ℕ} (hi : i ≤ s) : law T s (s - i) = law T s i := by
  unfold law indexWeight
  rw [if_pos (by omega), if_pos hi, Nat.sub_sub_self hi, reverseBlock_symm]

private theorem indexWeight_next {T s i : ℕ} (hs : s < T) (hi : i ≤ s) :
    indexWeight T (s + 1) i =
      indexWeight T s i * (((T : ℝ) - s + i) ^ 3 /
        ((2 * (T : ℝ) - s) * ((s : ℝ) + 1 - i) ^ 2)) := by
  unfold indexWeight
  rw [if_pos (by omega), if_pos hi, show s + 1 - i = s - i + 1 by omega,
    reverseBlock_step (show i ≤ T by omega) (show s - i < T by omega)]
  push_cast [Nat.cast_sub hi]
  ring

private theorem law_cross {T s i j : ℕ} (hs : s < T) (hij : i < j) :
    law T (s + 1) i * law T s j ≤ law T s i * law T (s + 1) j := by
  by_cases hj : j ≤ s
  · have hi : i ≤ s := by omega
    have hs' : (s : ℝ) < T := by exact_mod_cast hs
    have hj' : (j : ℝ) ≤ s := by exact_mod_cast hj
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij.le
    let R (i : ℕ) := ((T : ℝ) - s + i) ^ 3 /
      ((2 * (T : ℝ) - s) * ((s : ℝ) + 1 - i) ^ 2)
    have hR : R i ≤ R j := by
      dsimp [R]
      have hTi : (0 : ℝ) ≤ T - s + i := by linarith [show (0 : ℝ) ≤ i by positivity]
      have hsj : 0 < (s : ℝ) + 1 - j := by linarith
      have hst : 0 < 2 * (T : ℝ) - s := by linarith [show (0 : ℝ) ≤ T by positivity]
      exact div_le_div₀ (pow_nonneg (show (0 : ℝ) ≤ T - s + j by linarith) _) (pow_le_pow_left₀ hTi (by linarith) 3)
        (mul_pos hst (pow_pos hsj _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsj.le (by linarith) 2) hst.le)
    unfold law
    rw [indexWeight_next hs hi, indexWeight_next hs hj, div_mul_div_comm, div_mul_div_comm,
      mul_comm (blockTotal T (s + 1))]
    apply div_le_div_of_nonneg_right _ (mul_pos (blockTotal_pos T s) (blockTotal_pos T (s + 1))).le
    calc
      _ = (indexWeight T s i * indexWeight T s j) * R i := by dsimp [R]; ring
      _ ≤ (indexWeight T s i * indexWeight T s j) * R j :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg (indexWeight_nonneg ..) (indexWeight_nonneg ..))
      _ = _ := by dsimp [R]; ring
  · have hz : law T s j = 0 := by simp [law, indexWeight, hj]
    rw [hz, mul_zero]
    exact mul_nonneg (div_nonneg (indexWeight_nonneg ..) (blockTotal_pos ..).le)
      (div_nonneg (indexWeight_nonneg ..) (blockTotal_pos ..).le)

private theorem law_prefix {T s k : ℕ} (hs : s < T) (hk : k ≤ s + 2) :
    prefixMass (law T (s + 1)) k ≤ prefixMass (law T s) k := by
  have hp : prefixMass (law T s) (s + 2) = 1 := by
    unfold prefixMass
    rw [sum_range_succ]
    change prefixMass (law T s) (s + 1) + law T s (s + 1) = _
    simp [law_mass, law, indexWeight]
  exact prefix_le_of_cross hk hp (law_mass T (s + 1))
    (fun i hi j hj _ => law_cross hs (hi.trans_le hj))

private def mean (T s : ℕ) : ℝ :=
  weighted (range (s + 1)) (law T s) (fun i => phi T (i, s - i))

private def slope (T e : ℕ) : ℝ := 2 / (T : ℝ) * (1 - (e : ℝ) / T)

private theorem mean_step {T e s : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T) (hs : s < e) :
    mean T s + slope T e ≤ mean T (s + 1) := by
  apply adjacent_expectation_ge (law_mass T s) (law_mass T (s + 1))
  · intro i hi
    exact law_prefix (by omega) (by omega)
  · intro i hi
    have h₁ := prefix_reflect (p := law T s) (k := i) (N := s + 1) (by omega)
      (fun j hj => by
        rw [show s + 1 - 1 - j = s - j by omega]
        exact law_reflect (by omega))
    have h₂ := prefix_reflect (p := law T (s + 1)) (k := i + 1) (N := s + 2) (by omega)
      (fun j hj => by
        rw [show s + 2 - 1 - j = s + 1 - j by omega]
        exact law_reflect (by omega))
    rw [law_mass] at h₁ h₂
    rw [show s + 2 - (i + 1) = s + 1 - i by omega] at h₂
    have hh := law_prefix (T := T) (s := s) (k := s + 1 - i) (by omega) (by omega)
    linarith only [h₁, h₂, hh]
  · intro i hi
    rw [show s + 1 - i = s - i + 1 by omega]
    have h := phi_step (i := i) (j := s - i) he hT (by omega)
    unfold slope
    linarith only [h]
  · intro i hi
    rw [show s + 1 - (i + 1) = s - i by omega, phi_symm T i (s - i),
      phi_symm T (i + 1) (s - i)]
    have h := phi_step (i := s - i) (j := i) he hT (by omega)
    unfold slope
    linarith only [h]

private theorem mean_slope {T e s t : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hst : s ≤ t) (ht : t ≤ e) : slope T e * ((t : ℝ) - s) ≤ mean T t - mean T s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have h₁ := ih (by omega)
    have h₂ := mean_step (T := T) he hT (show t < e by omega)
    push_cast
    linarith only [h₁, h₂, show slope T e * ((t : ℝ) + 1 - s) =
      slope T e * ((t : ℝ) - s) + slope T e by ring]

private theorem mean_square {T e s t : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hs : s ≤ e) (ht : t ≤ e) :
    slope T e ^ 2 * ((s : ℝ) - t) ^ 2 ≤ (mean T s - mean T t) ^ 2 := by
  have hpos : 0 ≤ slope T e := by
    have ht' : 4 * (e : ℝ) ≤ T := by exact_mod_cast hT
    have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
    unfold slope
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  rcases le_total s t with h | h
  · have h₀ : (s : ℝ) ≤ t := by exact_mod_cast h
    have h₁ := pow_le_pow_left₀ (mul_nonneg hpos (sub_nonneg.mpr h₀)) (mean_slope he hT h ht) 2
    rw [mul_pow, show (t : ℝ) - s = -((s : ℝ) - t) by ring, neg_sq,
      show mean T t - mean T s = -(mean T s - mean T t) by ring, neg_sq] at h₁
    exact h₁
  · have h₀ : (t : ℝ) ≤ s := by exact_mod_cast h
    have h₁ := pow_le_pow_left₀ (mul_nonneg hpos (sub_nonneg.mpr h₀)) (mean_slope he hT h hs) 2
    simpa only [mul_pow] using h₁

private theorem block_as_range {K : Type*} [AddCommMonoid K] (s : ℕ) (f : Split → K) :
    ∑ p ∈ splits s, f p = ∑ i ∈ range (s + 1), f (i, s - i) := by
  rw [splits, Finset.Nat.antidiagonal_eq_map, sum_map]
  rfl

private theorem blockTotal_eq (T s : ℕ) :
    blockTotal T s = ∑ p ∈ splits s, (reverseBlockWeight T p : ℝ) := by
  rw [block_as_range]
  exact sum_congr rfl fun i hi => if_pos (by simpa using hi)

private theorem mean_eq (T s : ℕ) :
    weighted (splits s) (fun p => (reverseBlockWeight T p : ℝ)) (phi T) =
      blockTotal T s * mean T s := by
  rw [mean, weighted, weighted, block_as_range, mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold law indexWeight
  rw [if_pos (show i ≤ s by simpa using hi)]
  field_simp [(blockTotal_pos T s).ne']

private theorem block_phi_square {T e s t : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T)
    (hs : s ≤ e) (ht : t ≤ e) :
    (blockTotal T s * blockTotal T t) * (slope T e ^ 2 * ((s : ℝ) - t) ^ 2) ≤
      ∑ p ∈ splits s, ∑ q ∈ splits t, (reverseMiddleWeight T p q : ℝ) *
        (phi T p - phi T q) ^ 2 := by
  let S := (splits s) ×ˢ (splits t)
  let w (pq : Split × Split) : ℝ := reverseMiddleWeight T pq.1 pq.2
  let f (pq : Split × Split) := phi T pq.1 - phi T pq.2
  have hw (pq : Split × Split) : 0 ≤ w pq := by
    dsimp [w, reverseMiddleWeight]
    exact_mod_cast (mul_pos (reverseBlockWeight_pos (T := T) (p := pq.1))
      (reverseBlockWeight_pos (T := T) (p := pq.2))).le
  have hj := weighted_sq_ge (S := S) (w := w) (f := f) (fun pq _ => hw pq)
  have hmass : (∑ pq ∈ S, w pq) = blockTotal T s * blockTotal T t := by
    simp only [S, sum_product, w, reverseMiddleWeight, Rat.cast_mul, ← mul_sum, ← sum_mul,
      ← blockTotal_eq]
  have hmean : weighted S w f = (blockTotal T s * blockTotal T t) * (mean T s - mean T t) := by
    simp only [weighted, S, sum_product, w, reverseMiddleWeight, Rat.cast_mul, f]
    calc
      _ = weighted (splits s) (fun p => (reverseBlockWeight T p : ℝ)) (phi T) * blockTotal T t -
          blockTotal T s * weighted (splits t) (fun p => (reverseBlockWeight T p : ℝ)) (phi T) := by
        simp only [weighted, blockTotal_eq, sum_mul, mul_sum, ← sum_sub_distrib]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro q _
        ring
      _ = _ := by rw [mean_eq, mean_eq]; ring
  rw [hmass, hmean, mul_pow, pow_two (blockTotal T s * blockTotal T t), mul_assoc] at hj
  have hJ := le_of_mul_le_mul_left hj (mul_pos (blockTotal_pos T s) (blockTotal_pos T t))
  exact (mul_le_mul_of_nonneg_left (mean_square he hT hs ht)
    (mul_pos (blockTotal_pos T s) (blockTotal_pos T t)).le).trans
    (by simpa only [weighted, S, sum_product, w, f] using hJ)

private theorem cosh_bound (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq_tsum]
  have h := (Real.hasSum_cosh u).summable.sum_le_tsum (range 2)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [show (∑ i ∈ range 2, u ^ (2 * i) / ↑(2 * i)!) = 1 + u ^ 2 / 2 by
    norm_num [sum_range_succ, Nat.factorial]] at h
  exact h

private theorem symmetrized_exp (T : ℕ) (p q : Split) :
    ((reverseRatio (T - 1) T p * reverseRatio (T + 1) T q +
      reverseRatio (T - 1) T q * reverseRatio (T + 1) T p) / 2 : ℚ) =
      Real.exp (curvature T p + curvature T q) * Real.cosh (phi T p - phi T q) := by
  have hpos (n : ℕ) (r : Split) : (0 : ℝ) < (reverseBlockWeight n r : ℝ) :=
    by exact_mod_cast (reverseBlockWeight_pos (T := n) (p := r))
  have hratio (n : ℕ) (r : Split) :
      (reverseRatio n T r : ℝ) = Real.exp (logWeight n r - logWeight T r) := by
    simp only [reverseRatio, Rat.cast_div, Real.exp_sub, logWeight, Real.exp_log (hpos _ _)]
  push_cast
  rw [hratio, hratio, hratio, hratio, Real.cosh_eq, ← mul_div_assoc, mul_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  rw [add_comm (Real.exp (logWeight (T - 1) p - logWeight T p +
    (logWeight (T + 1) q - logWeight T q)))]
  congr 2 <;> apply congrArg Real.exp <;> unfold curvature phi <;> ring

private theorem cutoff_bounds {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T) :
    4 * e ≤ T ∧ e + 1 ≤ T ∧ 0 < T := by
  change 25 * e ^ 2 ≤ T at hT
  have h : e ≤ e ^ 2 := by nlinarith [Nat.mul_le_mul_left e (show 1 ≤ e by omega)]
  omega

private theorem local_gap {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T)
    {st p q : Split} (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    (1 - (reverseZ T e : ℝ)) * (phi T p - phi T q) ^ 2 / 2 - (e : ℝ) * etaStep T e ≤
      ((reverseRatio (T - 1) T p * reverseRatio (T + 1) T q +
        reverseRatio (T - 1) T q * reverseRatio (T + 1) T p) / 2 : ℚ) - 1 := by
  obtain ⟨h4, _, ht⟩ := cutoff_bounds he hT
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  have hz' : (reverseZ T e : ℝ) ≤ 1 / 50 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (reverse_z_bounds he hT).2.2
  have hz : (reverseZ T e : ℝ) = (e : ℝ) / T := by simp [reverseZ]
  have hTmin : 8 ≤ (T : ℝ) := by exact_mod_cast (show 8 ≤ T by omega)
  have hη : (e : ℝ) * etaStep T e ≤ (reverseZ T e : ℝ) := by
    rw [hz] at hz' ⊢
    have hh : 1 + 6 * ((e : ℝ) / T) ≤ T := by linarith
    unfold etaStep
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) ht').mpr
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ (e : ℝ) * T by positivity)
    nlinarith only [hm]
  have hs := mem_splits.mp hst
  have hp' := mem_splits.mp hp
  have hq' := mem_splits.mp hq
  have ha := curvature_bound (i := p.1) (j := p.2) he h4 (by omega)
  have hb := curvature_bound (i := q.1) (j := q.2) he h4 (by omega)
  have hf : (p.1 : ℝ) + p.2 + q.1 + q.2 = e := by
    exact_mod_cast (show p.1 + p.2 + q.1 + q.2 = e by omega)
  have hcurv : -(e : ℝ) * etaStep T e ≤ curvature T p + curvature T q := by
    rw [← hf]
    cases p
    cases q
    dsimp at ha hb ⊢
    linarith only [ha, hb]
  have hbase : 1 - (e : ℝ) * etaStep T e ≤ Real.exp (curvature T p + curvature T q) := by
    linarith only [hcurv, Real.add_one_le_exp (curvature T p + curvature T q)]
  rw [symmetrized_exp]
  have hmul := mul_le_mul_of_nonneg_left (cosh_bound (phi T p - phi T q))
    (Real.exp_pos (curvature T p + curvature T q)).le
  have hsq := mul_le_mul_of_nonneg_right (show 1 - (reverseZ T e : ℝ) ≤
    Real.exp (curvature T p + curvature T q) by linarith) (sq_nonneg (phi T p - phi T q))
  linarith only [hbase, hmul, hsq]

private def realFiber (e : ℕ) (f : Split → Split → ℝ) : ℝ :=
  ∑ st ∈ splits e, ∑ p ∈ splits st.1, ∑ q ∈ splits st.2, f p q

private theorem realFiber_cast (e : ℕ) (f : Split → Split → ℚ) :
    (fiberSum e f : ℝ) = realFiber e (fun p q => f p q) := by
  simp [fiberSum, realFiber, Rat.cast_sum]

private theorem realFiber_affine (e : ℕ) (a b : ℝ) (w f : Split → Split → ℝ) :
    realFiber e (fun p q => w p q * (a * f p q - b)) =
      a * realFiber e (fun p q => w p q * f p q) - b * realFiber e w := by
  unfold realFiber
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro st _
  apply sum_congr rfl
  intro p _
  exact sum_congr rfl fun q _ => by ring

private theorem fiber_phi_square {T e : ℕ} (he : 2 ≤ e) (hT : 4 * e ≤ T) :
    slope T e ^ 2 * (reverseSplitMoment T e : ℝ) ≤
      realFiber e (fun p q => (reverseMiddleWeight T p q : ℝ) * (phi T p - phi T q) ^ 2) := by
  rw [reverseSplitMoment, realFiber_cast]
  unfold realFiber
  simp only [Rat.cast_mul, mul_sum]
  apply sum_le_sum
  intro st hst
  have hst' := mem_splits.mp hst
  have h := block_phi_square (T := T) he hT (show st.1 ≤ e by omega) (show st.2 ≤ e by omega)
  refine le_trans (le_of_eq ?_) h
  rw [blockTotal_eq, blockTotal_eq, sum_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro q hq
  have hp' : (p.1 : ℝ) + p.2 = st.1 := by exact_mod_cast mem_splits.mp hp
  have hq' : (q.1 : ℝ) + q.2 = st.2 := by exact_mod_cast mem_splits.mp hq
  simp only [reverseMiddleWeight, Rat.cast_mul, splitContrast, Rat.cast_pow, Rat.cast_sub,
    Rat.cast_add, Rat.cast_natCast, hp', hq']
  ring

/-- The rational gap estimate on the full upper-deficit cutoff fiber. -/
theorem reverseGapEstimate : ReverseGapEstimate := by
  intro T e he hT
  obtain ⟨h4, hs, ht⟩ := cutoff_bounds he hT
  let z : ℝ := reverseZ T e
  let W (p q : Split) : ℝ := reverseMiddleWeight T p q
  let gap (p q : Split) : ℝ := (reverseRatio (T - 1) T p * reverseRatio (T + 1) T q +
    reverseRatio (T - 1) T q * reverseRatio (T + 1) T p) / 2 - 1
  let F (p q : Split) : ℝ := (phi T p - phi T q) ^ 2
  have hmass : realFiber e W = (reverseMass T e : ℝ) := (realFiber_cast ..).symm
  have hgap : (sideGap .reverse T e : ℝ) = realFiber e (fun p q => W p q * gap p q) := by
    have hh := congrArg (fun u : ℚ => (u : ℝ)) (reverse_gap_ratios hs)
    rw [realFiber_cast] at hh
    simpa [W, gap] using hh
  have hlocal : realFiber e (fun p q => W p q * ((1 - z) / 2 * F p q - (e : ℝ) * etaStep T e)) ≤
      realFiber e (fun p q => W p q * gap p q) := by
    unfold realFiber
    refine sum_le_sum fun st hst => sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ W p q by
      dsimp [W, reverseMiddleWeight]
      exact_mod_cast (mul_pos (reverseBlockWeight_pos (T := T) (p := p))
        (reverseBlockWeight_pos (T := T) (p := q))).le)
    have h := local_gap he hT hst hp hq
    push_cast at h
    dsimp [F, z, gap]
    linarith only [h, show (1 - (reverseZ T e : ℝ)) / 2 * (phi T p - phi T q) ^ 2 =
      (1 - (reverseZ T e : ℝ)) * (phi T p - phi T q) ^ 2 / 2 by ring]
  rw [realFiber_affine, hmass, ← hgap] at hlocal
  have hz : z ≤ 1 / 50 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (reverse_z_bounds he hT).2.2
  have hm := mul_le_mul_of_nonneg_left (fiber_phi_square he h4) (show 0 ≤ (1 - z) / 2 by linarith)
  have hh := mul_le_mul_of_nonneg_left (show
    (1 - z) / 2 * (slope T e ^ 2 * (reverseSplitMoment T e : ℝ)) -
        (e : ℝ) * etaStep T e * (reverseMass T e : ℝ) ≤ (sideGap .reverse T e : ℝ) by
    linarith only [hlocal, hm]) (sq_nonneg (T : ℝ))
  have ht' : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have hz' : z = (e : ℝ) / T := by simp [z, reverseZ]
  have hh' : 2 * (1 - z) * (1 - z) ^ 2 * (reverseSplitMoment T e : ℝ) -
      (e : ℝ) * (1 + 6 * z) * (reverseMass T e : ℝ) ≤
        (T : ℝ) ^ 2 * (sideGap .reverse T e : ℝ) := by
    have hEq : 2 * (1 - z) * (1 - z) ^ 2 * (reverseSplitMoment T e : ℝ) -
        (e : ℝ) * (1 + 6 * z) * (reverseMass T e : ℝ) =
        (T : ℝ) ^ 2 * ((1 - z) / 2 * (slope T e ^ 2 * (reverseSplitMoment T e : ℝ)) -
          (e : ℝ) * etaStep T e * (reverseMass T e : ℝ)) := by
      rw [hz']
      unfold etaStep slope
      field_simp [ht']
    rwa [hEq]
  have hMoment : (0 : ℝ) ≤ (reverseSplitMoment T e : ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold reverseSplitMoment fiberSum
    apply sum_nonneg
    intro st _
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro q _
    exact mul_nonneg (mul_pos reverseBlockWeight_pos reverseBlockWeight_pos).le (sq_nonneg _)
  have hsq : 1 - 2 * z ≤ (1 - z) ^ 2 := by nlinarith only [sq_nonneg z]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2 * (1 - z) by linarith)) hMoment
  have hfinal : 2 * (1 - z) * (1 - 2 * z) * (reverseSplitMoment T e : ℝ) -
      (e : ℝ) * (1 + 6 * z) * (reverseMass T e : ℝ) ≤
        (T : ℝ) ^ 2 * (sideGap .reverse T e : ℝ) := by linarith only [h, hh']
  apply (Rat.cast_le (K := ℝ)).mp
  simpa [z] using hfinal


/-! ### Reference split variance -/

private theorem central_tilt_mono {e i j : ℕ} (hi : i ≤ e) (hj : j ≤ e)
    (h : referenceD e i ^ 2 ≤ referenceD e j ^ 2) :
    central i * central (e - i) ≤ central j * central (e - j) := by
  let F (k : ℕ) := central k * central (e - k)
  have hfold (k : ℕ) (hk : k ≤ e) : F (min k (e - k)) = F k := by
    rcases le_total k (e - k) with h | h
    · rw [min_eq_left h]
    · simp [F, min_eq_right h, Nat.sub_sub_self hk, mul_comm]
  have hhalf (k : ℕ) : 2 * min k (e - k) ≤ e := by omega
  rw [fold_sq hi, fold_sq hj] at h
  have hA : 2 * ((min i (e - i) : ℕ) : ℚ) ≤ e := by exact_mod_cast hhalf i
  have hB : 2 * ((min j (e - j) : ℕ) : ℚ) ≤ e := by exact_mod_cast hhalf j
  have h' := (pow_le_pow_iff_left₀ (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
    (by decide : 2 ≠ 0)).mp h
  have hle : min j (e - j) ≤ min i (e - i) :=
    by exact_mod_cast (show ((min j (e - j) : ℕ) : ℚ) ≤ min i (e - i) by linarith)
  have hstep (k : ℕ) (hk : 2 * k + 2 ≤ e) : F (k + 1) ≤ F k := by
    let t := e - (k + 1)
    have ht : k ≤ t := by dsimp [t]; omega
    have hh : (k : ℚ) ≤ t := by exact_mod_cast ht
    have heq : e - k = t + 1 := by dsimp [t]; omega
    have hr : 2 * (2 * (k : ℚ) + 1) / (k + 1) ≤ 2 * (2 * (t : ℚ) + 1) / (t + 1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hh]
    dsimp only [F]
    rw [heq, central_step k, central_step t]
    nlinarith only [mul_le_mul_of_nonneg_right hr
      (mul_pos (central_pos k) (central_pos t)).le]
  change F i ≤ F j
  rw [← hfold i hi, ← hfold j hj]
  have hanti {a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ e) : F b ≤ F a := by
    induction hab using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact ih.trans (hstep k (by omega))
  exact hanti hle (hhalf i)

private def limitBlock (s : ℕ) (p : Split) : ℚ := referenceWeight s p.1

private theorem limitBlock_mass (s : ℕ) : ∑ p ∈ splits s, limitBlock s p = central s := by
  rw [block_as_range]
  unfold limitBlock referenceWeight central Nat.centralBinom
  exact_mod_cast Nat.sum_range_choose_sq s

private theorem limitBlock_inner (s : ℕ) :
    weighted (splits s) (limitBlock s) innerContrast ≤ central s * s := by
  have he : weighted (splits s) (limitBlock s) innerContrast = referenceMoment s 2 := by
    rw [weighted, block_as_range, referenceMoment]
    apply sum_congr rfl
    intro i hi
    simp only [limitBlock, innerContrast, referenceD,
      Nat.cast_sub (show i ≤ s by simpa using hi)]
    ring
  rw [he]
  cases s with
  | zero => simp [referenceMoment, referenceD, weighted]
  | succ s =>
    have hm : referenceMass (s + 1) = central (s + 1) := by
      rw [← limitBlock_mass, block_as_range]
      rfl
    have h := reference_second (s + 1)
    rw [hm] at h
    have hD : (0 : ℚ) < 2 * ((s + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith
    apply le_of_mul_le_mul_left _ hD
    rw [h]
    push_cast
    nlinarith only [mul_nonneg (central_pos (s + 1)).le
      (mul_nonneg (show (0 : ℚ) ≤ (s : ℚ) + 1 by positivity) (show (0 : ℚ) ≤ s by positivity))]

private theorem limit_pair_inner (s t : ℕ) :
    (∑ p ∈ splits s, ∑ q ∈ splits t,
      (limitBlock s p * limitBlock t q) * (innerContrast p + innerContrast q)) ≤
        (central s * central t) * ((s : ℚ) + t) := by
  have he :
      (∑ p ∈ splits s, ∑ q ∈ splits t,
        (limitBlock s p * limitBlock t q) * (innerContrast p + innerContrast q)) =
      weighted (splits s) (limitBlock s) innerContrast * central t +
        central s * weighted (splits t) (limitBlock t) innerContrast := by
    unfold weighted
    rw [← limitBlock_mass s, ← limitBlock_mass t, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (limitBlock_inner s) (central_pos t).le
  have h₂ := mul_le_mul_of_nonneg_left (limitBlock_inner t) (central_pos s).le
  linarith only [h₁, h₂]

private def test (T e : ℕ) (x : ℚ) : ℚ := x * (1 - (x + 3 * (e : ℚ)) / (4 * T))

private theorem test_mono {T e : ℕ} (hT : 0 < (T : ℚ))
    (hsize : (2 * (e : ℚ) ^ 2 + 3 * (e : ℚ)) ≤ 4 * T)
    {x y : ℚ} (hxy : x ≤ y) (hy : y ≤ (e : ℚ) ^ 2) :
    test T e x ≤ test T e y := by
  have h := mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ 4 * (T : ℚ) - x - y - 3 * e by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (T : ℚ) by positivity)
  rw [← sub_nonneg]
  convert h using 1
  unfold test
  field_simp [hT.ne']
  ring

private def target (T e : ℕ) : ℚ := reverseMu e * (1 - 5 * reverseZ T e / 4)

private theorem reference_test {T e : ℕ} (he : 2 ≤ e) (hT : 0 < (T : ℚ)) :
    referenceMass e * target T e ≤
      weighted (range (e + 1)) (referenceWeight e) (fun i => test T e (referenceD e i ^ 2)) := by
  have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
  have hs : referenceMoment e 2 = referenceMass e * reverseMu e := by
    unfold reverseMu
    rw [← mul_div_assoc]
    apply (eq_div_iff (show 2 * (e : ℚ) - 1 ≠ 0 by linarith)).mpr
    rw [mul_comm (referenceMoment e 2), reference_second, mul_comm]
  have h₄ := mul_le_mul_of_nonneg_right (reference_fourth_le he) (show 0 ≤ (4 * (T : ℚ))⁻¹ by positivity)
  have htest :
      weighted (range (e + 1)) (referenceWeight e) (fun i => test T e (referenceD e i ^ 2)) =
        referenceMoment e 2 * (1 - 3 * (e : ℚ) / (4 * T)) -
          referenceMoment e 4 * (4 * (T : ℚ))⁻¹ := by
    unfold referenceMoment weighted
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold test
    ring
  rw [htest, target, ← mul_assoc, ← hs]
  unfold reverseZ
  linarith only [h₄, show referenceMoment e 2 * (1 - 5 * ((e : ℚ) / T) / 4) =
    referenceMoment e 2 * (1 - 3 * (e : ℚ) / (4 * T)) -
      (2 * (e : ℚ) * referenceMoment e 2) * (4 * (T : ℚ))⁻¹ by ring]

private def limitSplit (e i : ℕ) : ℚ := referenceWeight e i * (central i * central (e - i))

private theorem limit_split_test {T e : ℕ} (he : 2 ≤ e) (ht : 0 < (T : ℚ))
    (hsize : (2 * (e : ℚ) ^ 2 + 3 * (e : ℚ)) ≤ 4 * T) :
    (∑ i ∈ range (e + 1), limitSplit e i) * target T e ≤
      weighted (range (e + 1)) (limitSplit e) (fun i => test T e (referenceD e i ^ 2)) := by
  let S := range (e + 1)
  let r (i : ℕ) := central i * central (e - i)
  let f (i : ℕ) := test T e (referenceD e i ^ 2)
  have hp : 0 < referenceMass e :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨0, by simp, by simp [referenceWeight]⟩
  have h := weighted_tilt_ge (S := S) (w := referenceWeight e) (r := r) (f := f)
    (fun _ _ => sq_nonneg _) (by
      intro i hi j hj
      have hi' : i ≤ e := by simpa [S] using hi
      have hj' : j ≤ e := by simpa [S] using hj
      rcases le_total (referenceD e i ^ 2) (referenceD e j ^ 2) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (central_tilt_mono hi' hj' h))
          (sub_nonpos.mpr (test_mono ht hsize h (referenceD_sq_le hj')))
      · exact mul_nonneg (sub_nonneg.mpr (central_tilt_mono hj' hi' h))
          (sub_nonneg.mpr (test_mono ht hsize h (referenceD_sq_le hi'))))
  have hnn : 0 ≤ weighted S (referenceWeight e) r :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (mul_pos (central_pos _) (central_pos _)).le
  have hh := (mul_le_mul_of_nonneg_left (reference_test he ht) hnn).trans h
  apply le_of_mul_le_mul_left _ hp
  change referenceMass e * (weighted S (referenceWeight e) r * target T e) ≤ _
  rwa [mul_left_comm (referenceMass e)]

private def limitWeight (e : ℕ) (p q : Split) : ℚ :=
  referenceWeight e (p.1 + p.2) * (limitBlock (p.1 + p.2) p * limitBlock (q.1 + q.2) q)

private theorem limitWeight_nonneg (e : ℕ) (p q : Split) : 0 ≤ limitWeight e p q := by
  unfold limitWeight limitBlock referenceWeight
  positivity

private theorem limit_on_split {e : ℕ} {st : Split} (F : ℚ) :
    (∑ p ∈ splits st.1, ∑ q ∈ splits st.2, limitWeight e p q * F) =
      referenceWeight e st.1 * (central st.1 * central st.2) * F := by
  calc
    _ = ∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        (referenceWeight e st.1 * F) * (limitBlock st.1 p * limitBlock st.2 q) := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      rw [limitWeight, mem_splits.mp hp, mem_splits.mp hq]
      ring
    _ = _ := by
      simp only [← mul_sum, ← sum_mul, limitBlock_mass]
      ring

private theorem limit_fiber_test {T e : ℕ} (he : 2 ≤ e) (ht : 0 < (T : ℚ))
    (hsize : (2 * (e : ℚ) ^ 2 + 3 * (e : ℚ)) ≤ 4 * T) :
    fiberSum e (limitWeight e) * target T e ≤
      fiberSum e (fun p q => limitWeight e p q * test T e (splitContrast p q)) := by
  have hm : fiberSum e (limitWeight e) = ∑ i ∈ range (e + 1), limitSplit e i := by
    unfold fiberSum
    rw [block_as_range]
    exact sum_congr rfl fun i _ => by simpa only [mul_one, limitSplit] using
      (limit_on_split (e := e) (st := (i, e - i)) 1)
  rw [hm]
  refine (limit_split_test he ht hsize).trans (le_of_eq ?_)
  unfold fiberSum weighted
  rw [block_as_range]
  apply sum_congr rfl
  intro i hi
  let st : Split := (i, e - i)
  have hst : st ∈ splits e := mem_splits.mpr (by dsimp [st]; have := mem_range.mp hi; omega)
  change limitSplit e i * test T e (referenceD e i ^ 2) = _
  change referenceWeight e st.1 * (central st.1 * central st.2) * test T e (referenceD e i ^ 2) = _
  rw [← limit_on_split (e := e) (st := st) (test T e (referenceD e i ^ 2))]
  apply sum_congr rfl
  intro p hp
  exact sum_congr rfl fun q hq => by
    dsimp only
    rw [splitContrast_eq hst hp hq]

private def imbalance (T : ℕ) (p q : Split) : ℚ :=
  (splitContrast p q + 3 * (innerContrast p + innerContrast q)) / (4 * T)

private theorem limit_inner_test {T e : ℕ} (ht : 0 < (T : ℚ)) :
    fiberSum e (fun p q => limitWeight e p q * test T e (splitContrast p q)) ≤
      fiberSum e (fun p q => limitWeight e p q * ((1 - imbalance T p q) * splitContrast p q)) := by
  unfold fiberSum
  apply sum_le_sum
  intro st hst
  let d : ℚ := referenceD e st.1 ^ 2
  let A : ℚ := referenceWeight e st.1 * d * 3 / (4 * T)
  let C : ℚ := referenceWeight e st.1 * (d * (1 - d / (4 * T)))
  have hA : 0 ≤ A := by unfold A d referenceWeight; positivity
  have hstq : (st.1 : ℚ) + st.2 = e := by exact_mod_cast mem_splits.mp hst
  have hF :
      (∑ p ∈ splits st.1, ∑ q ∈ splits st.2, limitWeight e p q * test T e (splitContrast p q)) =
        C * (central st.1 * central st.2) - A * ((central st.1 * central st.2) * e) := by
    calc
      _ = ∑ p ∈ splits st.1, ∑ q ∈ splits st.2, limitWeight e p q * test T e d := by
        apply sum_congr rfl
        intro p hp
        exact sum_congr rfl fun q hq => by rw [splitContrast_eq hst hp hq]
      _ = _ := by
        rw [limit_on_split]
        unfold test A C
        ring
  have hI := mul_le_mul_of_nonneg_left (limit_pair_inner st.1 st.2) hA
  rw [hstq] at hI
  rw [hF]
  refine (sub_le_sub_left hI _).trans (le_of_eq ?_)
  have hCsum : C * (central st.1 * central st.2) =
      ∑ p ∈ splits st.1, ∑ q ∈ splits st.2,
        C * (limitBlock st.1 p * limitBlock st.2 q) := by
    simp only [← mul_sum, ← sum_mul, limitBlock_mass]
  rw [hCsum]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  unfold A C imbalance
  rw [limitWeight, mem_splits.mp hp, mem_splits.mp hq, splitContrast_eq hst hp hq]
  ring

/-! ### Finite-row variance transfer -/

private def rowFactor (X : ℚ) (k : ℕ) : ℚ :=
  ∏ r ∈ range k, (1 - (r : ℚ) / X)

private theorem rowFactor_pos {X : ℚ} {k : ℕ} (hX : 0 < X) (hk : (k : ℚ) ≤ X) :
    0 < rowFactor X k := by
  apply prod_pos
  intro r hr
  have hr' : (r : ℚ) < k := by exact_mod_cast mem_range.mp hr
  exact sub_pos.mpr ((div_lt_one hX).mpr (hr'.trans_le hk))

private theorem descFactorial_eq_factor {T k : ℕ} (hT : 0 < T) (hk : k ≤ T) :
    (T.descFactorial k : ℚ) = (T : ℚ) ^ k * rowFactor T k := by
  have hT' : (T : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  induction k with
  | zero => simp [rowFactor]
  | succ k ih =>
    have hr : rowFactor T (k + 1) = rowFactor T k * (1 - (k : ℚ) / T) :=
      prod_range_succ _ _
    rw [descFactorial_step (show k ≤ T by omega), ih (by omega), hr, pow_succ]
    field_simp [hT']

private def blockTilt (T : ℕ) (p : Split) : ℚ :=
  rowFactor T p.1 ^ 3 * rowFactor T p.2 ^ 3 / rowFactor (2 * (T : ℚ)) (p.1 + p.2)

private def rowScale (T : ℕ) : ℚ := (T : ℚ) ^ 2 / 2

private theorem reverseBlock_eq_tilt {T i j : ℕ} (hT : 0 < T) (hij : i + j ≤ T) :
    reverseBlockWeight T (i, j) =
      central T * rowScale T ^ (i + j) / ((i ! : ℚ) ^ 2 * (j ! : ℚ) ^ 2) * blockTilt T (i, j) := by
  have hh : (i : ℚ) + j ≤ 2 * (T : ℚ) := by
    exact_mod_cast (show i + j ≤ 2 * T by omega)
  have hT' : (0 : ℚ) < T := by exact_mod_cast hT
  have hF := rowFactor_pos (X := 2 * (T : ℚ)) (k := i + j) (by positivity)
    (by push_cast; exact hh)
  rw [reverseBlock_formula (show i ≤ T by omega) (show j ≤ T by omega),
    descFactorial_eq_factor hT (show i ≤ T by omega),
    descFactorial_eq_factor hT (show j ≤ T by omega),
    descFactorial_eq_factor (T := 2 * T) (by omega) (show i + j ≤ 2 * T by omega)]
  push_cast
  unfold rowScale blockTilt
  dsimp only
  rw [div_pow, mul_pow (2 : ℚ), mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hpow : (T : ℚ) ^ (i * 3) * (T : ℚ) ^ (j * 3) =
      (T : ℚ) ^ ((i + j) * 2) * (T : ℚ) ^ (i + j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  field_simp [hF.ne', hT'.ne']
  linear_combination (central T * rowFactor (↑T) i ^ 3 * rowFactor (↑T) j ^ 3) * hpow

private theorem limitWeight_factorial {e : ℕ} {st p q : Split}
    (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    limitWeight e p q = (e ! : ℚ) ^ 2 /
      (((p.1)! : ℚ) ^ 2 * ((p.2)! : ℚ) ^ 2 * (((q.1)! : ℚ) ^ 2 * ((q.2)! : ℚ) ^ 2)) := by
  have h := mem_splits.mp hst
  have h₁ := mem_splits.mp hp
  have h₂ := mem_splits.mp hq
  have hc (n k : ℕ) (hk : k ≤ n) :
      (n.choose k : ℚ) = (n ! : ℚ) / ((k ! : ℚ) * ((n - k)! : ℚ)) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast (mul_assoc (n.choose k) (k !) ((n - k)!)).symm.trans
      (Nat.choose_mul_factorial_mul_factorial hk)
  unfold limitWeight limitBlock referenceWeight
  rw [h₁, h₂, hc e st.1 (by omega), hc st.1 p.1 (by omega), hc st.2 q.1 (by omega),
    show e - st.1 = st.2 by omega, show st.1 - p.1 = p.2 by omega, show st.2 - q.1 = q.2 by omega]
  field_simp

private def fiberScale (T e : ℕ) : ℚ := central T ^ 2 * rowScale T ^ e / (e ! : ℚ) ^ 2

private theorem fiberScale_pos {T e : ℕ} (hT : 0 < T) : 0 < fiberScale T e := by
  have h : (0 : ℚ) < T := by exact_mod_cast hT
  unfold fiberScale rowScale
  exact div_pos (mul_pos (pow_pos (central_pos _) _) (by positivity)) (by positivity)

private theorem middle_eq_tilt {T e : ℕ} (ht : 0 < T) (he : e ≤ T) {st p q : Split}
    (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    reverseMiddleWeight T p q = fiberScale T e * limitWeight e p q * (blockTilt T p * blockTilt T q) := by
  have h := mem_splits.mp hst
  have h₁ := mem_splits.mp hp
  have h₂ := mem_splits.mp hq
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  dsimp at h₁ h₂
  rw [reverseMiddleWeight, reverseBlock_eq_tilt ht (by omega), reverseBlock_eq_tilt ht (by omega),
    limitWeight_factorial hst hp hq, fiberScale, h₁, h₂, ← h, pow_add (rowScale T) st.1 st.2]
  dsimp only
  field_simp

private def logFactors (X : ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ range k, Real.log (1 - (r : ℝ) / X)

private theorem log_rowFactor {X : ℚ} {k : ℕ} (hX : 0 < X) (hk : (k : ℚ) ≤ X) :
    Real.log (rowFactor X k : ℝ) = logFactors X k := by
  unfold rowFactor logFactors
  push_cast
  apply Real.log_prod
  intro r hr
  have hr' : (r : ℚ) < k := by exact_mod_cast mem_range.mp hr
  have h : (r : ℝ) < (X : ℝ) := by exact_mod_cast hr'.trans_le hk
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  exact (sub_pos.mpr ((div_lt_one hX').mpr h)).ne'

private theorem sum_indices (k : ℕ) : (∑ r ∈ range k, (r : ℝ)) = (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem logFactors_error {X : ℝ} {e k : ℕ}
    (hX : 0 < X) (hsize : 4 * (e : ℝ) ≤ X) (hk : k ≤ e) :
    |logFactors X k + (k : ℝ) * (k - 1) / (2 * X)| ≤
      (k : ℝ) * (2 * ((e : ℝ) / X) ^ 2) := by
  have hK : (k : ℝ) ≤ e := by exact_mod_cast hk
  have he : 0 ≤ (e : ℝ) / X := by positivity
  have he' : (e : ℝ) / X ≤ 1 / 4 := (div_le_iff₀ hX).mpr (by linarith)
  have hsum : logFactors X k + (k : ℝ) * (k - 1) / (2 * X) =
      ∑ r ∈ range k, (Real.log (1 - (r : ℝ) / X) + (r : ℝ) / X) := by
    unfold logFactors
    rw [sum_add_distrib, ← sum_div, sum_indices, div_div]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range k, 2 * ((e : ℝ) / X) ^ 2 := by
      apply sum_le_sum
      intro r hr
      have hr' : (r : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hr).le
      let u := (r : ℝ) / X
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hu' : u ≤ (e : ℝ) / X := div_le_div_of_nonneg_right (hr'.trans hK) hX.le
      have hu₁ : u < 1 := by linarith
      obtain ⟨hl, hu₀⟩ := log_sub_bounds hu hu₁
      have hsq := pow_le_pow_left₀ hu hu' 2
      have hrec : u / (1 - u) - u ≤ 2 * u ^ 2 := by
        have hh : 0 < 1 - u := by linarith
        rw [show u / (1 - u) - u = u ^ 2 / (1 - u) by field_simp; ring]
        apply (div_le_iff₀ hh).mpr
        nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - 2 * u by linarith)]
      change |Real.log (1 - u) + u| ≤ _
      rw [abs_of_nonpos (by linarith only [hu₀])]
      simp only [neg_div] at hl
      linarith only [hl, hrec, hsq]
    _ = _ := by simp

private def eps (T e : ℕ) : ℝ := 8 * (e : ℝ) * ((e : ℝ) / T) ^ 2

private def center (T e : ℕ) : ℝ := (-(e : ℝ) ^ 2 + 5 * e) / (4 * T)

private def linearTerm (T : ℕ) (i j : ℕ) : ℝ :=
  -3 * ((i : ℝ) * (i - 1) + (j : ℝ) * (j - 1)) / (2 * T) +
    ((i : ℝ) + j) * ((i : ℝ) + j - 1) / (4 * T)

private theorem blockTilt_pos {T i j : ℕ} (ht : 0 < T) (hs : i + j ≤ T) :
    0 < blockTilt T (i, j) := by
  have ht' : (0 : ℚ) < T := by exact_mod_cast ht
  unfold blockTilt
  exact div_pos (mul_pos
    (pow_pos (rowFactor_pos ht' (by exact_mod_cast (show i ≤ T by omega))) _)
    (pow_pos (rowFactor_pos ht' (by exact_mod_cast (show j ≤ T by omega))) _))
    (rowFactor_pos (by positivity) (by exact_mod_cast (show i + j ≤ 2 * T by omega)))

private theorem log_block_error {T e i j : ℕ} (ht : 0 < T) (hsize : 4 * e ≤ T) (hs : i + j ≤ e) :
    |Real.log (blockTilt T (i, j) : ℝ) - linearTerm T i j| ≤
      8 * ((i : ℝ) + j) * ((e : ℝ) / T) ^ 2 := by
  have ht' : (0 : ℚ) < T := by exact_mod_cast ht
  have htR : (0 : ℝ) < T := by exact_mod_cast ht
  have hsize' : 4 * (e : ℝ) ≤ T := by exact_mod_cast hsize
  have hi : (i : ℚ) ≤ T := by exact_mod_cast (show i ≤ T by omega)
  have hj : (j : ℚ) ≤ T := by exact_mod_cast (show j ≤ T by omega)
  have hs' : ((i + j : ℕ) : ℚ) ≤ 2 * (T : ℚ) := by exact_mod_cast (show i + j ≤ 2 * T by omega)
  have hp {Y : ℚ} {k : ℕ} (hY : 0 < Y) (hk : (k : ℚ) ≤ Y) : (0 : ℝ) < (rowFactor Y k : ℝ) :=
    by exact_mod_cast rowFactor_pos hY hk
  unfold blockTilt
  push_cast
  rw [Real.log_div (mul_pos (pow_pos (hp ht' hi) _) (pow_pos (hp ht' hj) _)).ne'
    (hp (by positivity) hs').ne',
    Real.log_mul (pow_pos (hp ht' hi) _).ne' (pow_pos (hp ht' hj) _).ne',
    Real.log_pow, Real.log_pow, log_rowFactor ht' hi, log_rowFactor ht' hj,
    log_rowFactor (show 0 < 2 * (T : ℚ) by positivity) hs']
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_ofNat]
  have ha := abs_le.mp (logFactors_error htR hsize' (show i ≤ e by omega))
  have hb := abs_le.mp (logFactors_error htR hsize' (show j ≤ e by omega))
  have hc := abs_le.mp (logFactors_error (show 0 < 2 * (T : ℝ) by positivity)
    (show 4 * (e : ℝ) ≤ 2 * (T : ℝ) by linarith) hs)
  push_cast at hc
  have hD : ((e : ℝ) / (2 * (T : ℝ))) ^ 2 = ((e : ℝ) / T) ^ 2 / 4 := by ring
  rw [hD] at hc
  have hC : 0 ≤ ((i : ℝ) + j) * ((e : ℝ) / T) ^ 2 := by positivity
  have hEq : 3 * logFactors (T : ℝ) i + 3 * logFactors (T : ℝ) j -
      logFactors (2 * (T : ℝ)) (i + j) - linearTerm T i j =
      3 * (logFactors (T : ℝ) i + (i : ℝ) * (i - 1) / (2 * T)) +
      3 * (logFactors (T : ℝ) j + (j : ℝ) * (j - 1) / (2 * T)) -
      (logFactors (2 * (T : ℝ)) (i + j) +
        ((i : ℝ) + j) * ((i : ℝ) + j - 1) / (2 * (2 * (T : ℝ)))) := by
    unfold linearTerm
    ring
  rw [hEq]
  apply abs_le.mpr
  constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hC]

private theorem log_tilt_error {T e : ℕ} (ht : 0 < T) (hsize : 4 * e ≤ T)
    {st p q : Split} (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    |Real.log ((blockTilt T p : ℝ) * (blockTilt T q : ℝ)) +
      (imbalance T p q : ℝ) - center T e| ≤ eps T e := by
  have h := mem_splits.mp hst
  have h₁ := mem_splits.mp hp
  have h₂ := mem_splits.mp hq
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  dsimp at h₁ h₂
  have hp' : (0 : ℝ) < (blockTilt T (i, j) : ℝ) :=
    by exact_mod_cast blockTilt_pos ht (show i + j ≤ T by omega)
  have hq' : (0 : ℝ) < (blockTilt T (k, l) : ℝ) :=
    by exact_mod_cast blockTilt_pos ht (show k + l ≤ T by omega)
  have htot : (i : ℝ) + j + k + l = e :=
    by exact_mod_cast (show i + j + k + l = e by omega)
  have hlinear : linearTerm T i j + linearTerm T k l =
      center T e - (imbalance T (i, j) (k, l) : ℝ) := by
    unfold linearTerm center imbalance splitContrast innerContrast
    push_cast
    rw [← htot]
    ring
  rw [Real.log_mul hp'.ne' hq'.ne', show Real.log (blockTilt T (i, j) : ℝ) +
      Real.log (blockTilt T (k, l) : ℝ) + (imbalance T (i, j) (k, l) : ℝ) - center T e =
      (Real.log (blockTilt T (i, j) : ℝ) - linearTerm T i j) +
        (Real.log (blockTilt T (k, l) : ℝ) - linearTerm T k l) by linarith only [hlinear]]
  refine (abs_add_le ..).trans ?_
  have ha := log_block_error (i := i) (j := j) ht hsize (by omega)
  have hb := log_block_error (i := k) (j := l) ht hsize (by omega)
  refine (add_le_add ha hb).trans (le_of_eq ?_)
  unfold eps
  linear_combination 8 * ((e : ℝ) / T) ^ 2 * htot

private def normScale (T e : ℕ) : ℝ := Real.exp (center T e + eps T e)

private theorem tilt_bounds {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T)
    {st p q : Split} (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
    normScale T e * (1 - 2 * (reverseZ T e : ℝ)) * (1 - (imbalance T p q : ℝ)) ≤
      (blockTilt T p : ℝ) * (blockTilt T q : ℝ) ∧
      (blockTilt T p : ℝ) * (blockTilt T q : ℝ) ≤ normScale T e := by
  obtain ⟨h4, hs, ht⟩ := cutoff_bounds he hT
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hcut : 25 * (e : ℝ) ^ 2 ≤ T := by
    exact_mod_cast (show 25 * e ^ 2 ≤ T from hT)
  have herr := abs_le.mp (log_tilt_error ht h4 hst hp hq)
  have hst' := mem_splits.mp hst
  have hp' := mem_splits.mp hp
  have hq' := mem_splits.mp hq
  have hpos : 0 < (blockTilt T p : ℝ) * (blockTilt T q : ℝ) := by
    apply mul_pos
    · exact_mod_cast (blockTilt_pos ht (show p.1 + p.2 ≤ T by omega))
    · exact_mod_cast (blockTilt_pos ht (show q.1 + q.2 ≤ T by omega))
  have hI : (0 : ℝ) ≤ (imbalance T p q : ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold imbalance splitContrast innerContrast
    positivity
  have hz : (reverseZ T e : ℝ) = (e : ℝ) / T := by simp [reverseZ]
  have hZ : (reverseZ T e : ℝ) ≤ 1 / 50 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (reverse_z_bounds he hT).2.2
  have heps : eps T e ≤ (reverseZ T e : ℝ) := by
    rw [hz]
    have ha : 8 * (e : ℝ) ^ 2 / T ≤ 1 :=
      (div_le_one ht').mpr (by nlinarith only [hcut, sq_nonneg (e : ℝ)])
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (e : ℝ) / T by positivity)
    unfold eps
    linarith only [hb, show 8 * (e : ℝ) * ((e : ℝ) / T) ^ 2 =
      (8 * (e : ℝ) ^ 2 / T) * ((e : ℝ) / T) by ring]
  constructor
  · have hL : center T e - eps T e - (imbalance T p q : ℝ) ≤
        Real.log ((blockTilt T p : ℝ) * (blockTilt T q : ℝ)) := by linarith only [herr.1]
    have hE := Real.exp_le_exp.mpr hL
    rw [Real.exp_log hpos,
      show center T e - eps T e - (imbalance T p q : ℝ) =
        (center T e + eps T e) + (-2 * eps T e + -(imbalance T p q : ℝ)) by ring,
      Real.exp_add (center T e + eps T e), Real.exp_add (-2 * eps T e)] at hE
    have ha : 1 - 2 * (reverseZ T e : ℝ) ≤ Real.exp (-2 * eps T e) := by
      linarith only [heps, Real.add_one_le_exp (-2 * eps T e)]
    have hb : 1 - (imbalance T p q : ℝ) ≤ Real.exp (-(imbalance T p q : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(imbalance T p q : ℝ))]
    have hA : 0 ≤ 1 - 2 * (reverseZ T e : ℝ) := by linarith
    unfold normScale
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hb hA).trans
        (mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(imbalance T p q : ℝ))).le))
      (Real.exp_pos (center T e + eps T e)).le).trans hE
  · unfold normScale
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith only [herr.2, hI])

private theorem realFiber_mono {e : ℕ} {f g : Split → Split → ℝ}
    (h : ∀ st ∈ splits e, ∀ p ∈ splits st.1, ∀ q ∈ splits st.2, f p q ≤ g p q) :
    realFiber e f ≤ realFiber e g :=
  sum_le_sum fun st hst => sum_le_sum fun p hp => sum_le_sum fun q hq => h st hst p hp q hq

private theorem realFiber_mul (e : ℕ) (a : ℝ) (f : Split → Split → ℝ) :
    realFiber e (fun p q => a * f p q) = a * realFiber e f := by
  simp only [realFiber, mul_sum]

/-- The upper-deficit variance bound after finite-row reweighting. -/
theorem reverseVarianceEstimate : ReverseVarianceEstimate := by
  intro T e he hT
  obtain ⟨_, hs, ht⟩ := cutoff_bounds he hT
  have htQ : (0 : ℚ) < T := by exact_mod_cast ht
  have hsize : (2 * (e : ℚ) ^ 2 + 3 * (e : ℚ)) ≤ 4 * T := by
    have hcut : 25 * (e : ℚ) ^ 2 ≤ T := by
      exact_mod_cast (show 25 * e ^ 2 ≤ T from hT)
    have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
    nlinarith only [hcut, mul_nonneg (show (0 : ℚ) ≤ e by positivity) (show 0 ≤ (e : ℚ) - 1 by linarith)]
  let A : ℝ := (fiberScale T e : ℝ) * normScale T e
  let B : ℝ := 1 - 2 * (reverseZ T e : ℝ)
  let L (p q : Split) : ℝ := limitWeight e p q
  let M (p q : Split) : ℝ := reverseMiddleWeight T p q
  let F (p q : Split) : ℝ := splitContrast p q
  let I (p q : Split) : ℝ := 1 - (imbalance T p q : ℝ)
  have hA : 0 ≤ A := mul_nonneg (by exact_mod_cast (fiberScale_pos (e := e) ht).le)
    (Real.exp_pos (center T e + eps T e)).le
  have hz : (reverseZ T e : ℝ) ≤ 1 / 50 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (reverse_z_bounds he hT).2.2
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hTarget : (0 : ℝ) ≤ (target T e : ℝ) := by
    have hZ := (reverse_z_bounds he hT).2.2
    have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
    apply Rat.cast_nonneg.mpr
    unfold target reverseMu
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hL (p q : Split) : 0 ≤ L p q := Rat.cast_nonneg.mpr (limitWeight_nonneg e p q)
  have hF (p q : Split) : 0 ≤ F p q := Rat.cast_nonneg.mpr (sq_nonneg _)
  have hw {st p q : Split} (hst : st ∈ splits e) (hp : p ∈ splits st.1) (hq : q ∈ splits st.2) :
      M p q = (fiberScale T e : ℝ) * L p q * ((blockTilt T p : ℝ) * (blockTilt T q : ℝ)) := by
    dsimp [M, L]
    exact_mod_cast middle_eq_tilt ht (show e ≤ T by omega) hst hp hq
  have hScale : (0 : ℝ) ≤ (fiberScale T e : ℝ) :=
    by exact_mod_cast (fiberScale_pos (e := e) ht).le
  have hMass : realFiber e M ≤ A * realFiber e L := by
    rw [← realFiber_mul]
    apply realFiber_mono
    intro st hst p hp q hq
    rw [hw hst hp hq]
    have h := mul_le_mul_of_nonneg_left (tilt_bounds he hT hst hp hq).2 (mul_nonneg hScale (hL p q))
    dsimp [A]
    linarith only [h, show (fiberScale T e : ℝ) * L p q * normScale T e =
      (fiberScale T e : ℝ) * normScale T e * L p q by ring]
  have hMom : (A * B) * realFiber e (fun p q => L p q * (I p q * F p q)) ≤
      realFiber e (fun p q => M p q * F p q) := by
    rw [← realFiber_mul]
    apply realFiber_mono
    intro st hst p hp q hq
    rw [hw hst hp hq]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tilt_bounds he hT hst hp hq).1 (mul_nonneg hScale (hL p q))) (hF p q)
    convert h using 1 <;> first | rfl | dsimp [A, B, I]; ring
  have hRef := (limit_fiber_test he htQ hsize).trans (limit_inner_test (e := e) htQ)
  have hRef' : realFiber e L * (target T e : ℝ) ≤
      realFiber e (fun p q => L p q * (I p q * F p q)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hRef
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, realFiber_cast, L, I, F] using h
  have hFinal : B * (target T e : ℝ) * realFiber e M ≤
      realFiber e (fun p q => M p q * F p q) := calc
    _ ≤ (B * (target T e : ℝ)) * (A * realFiber e L) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hB hTarget)
    _ = (A * B) * (realFiber e L * (target T e : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRef' (mul_nonneg hA hB)).trans hMom
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
    reverseMass, reverseSplitMoment, realFiber_cast]
  dsimp [B, target, M, F] at hFinal
  push_cast at hFinal
  linarith only [hFinal, show (1 - 2 * (reverseZ T e : ℝ)) *
    ((reverseMu e : ℝ) * (1 - 5 * (reverseZ T e : ℝ) / 4)) =
    (reverseMu e : ℝ) * (1 - 2 * (reverseZ T e : ℝ)) *
      (1 - 5 * (reverseZ T e : ℝ) / 4) by ring]

/-- Strict positivity at every supported upper deficit in the reverse cutoff. -/
theorem uniform_reverse_pos {T e : ℕ} (he : 2 ≤ e) (hT : edgeCutoff .reverse e ≤ T) :
    0 < sideGap .reverse T e := by
  have hgap := reverseGapEstimate T e he hT
  have hvar := reverseVarianceEstimate T e he hT
  have hz := (reverse_z_bounds he hT).2.2
  have hmult : 0 ≤ 2 * (1 - reverseZ T e) * (1 - 2 * reverseZ T e) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hvar' := mul_le_mul_of_nonneg_left hvar hmult
  have hm := mul_pos (reverse_margin he hT) (reverseMass_pos T e)
  have hpos : 0 < (T : ℚ) ^ 2 * (sideGap .reverse T e : ℚ) :=
    by linarith only [hgap, hvar', hm]
  have hg : (0 : ℚ) < (sideGap .reverse T e : ℚ) := by
    by_contra! hn
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)
  exact_mod_cast hg

theorem reverseUniformEdge : ReverseUniformEdge :=
  fun _ _ he _ hT => (uniform_reverse_pos (by omega) hT).le

theorem uniformEdge : UniformEdge :=
  uniformEdge_of_reverse reverseUniformEdge


end

end Sun491762.Coverage.Uniform.Reverse

theorem OMA.solution : OMA.R_mo_491762_R2.H2 := by
  intro T m hT hm2 hmhi hcut
  rcases hcut with hfwd | hrev
  · have h := (Sun491762.Coverage.Uniform.uniform_forward_pos hm2 hfwd).le
    simpa [Sun491762.Coverage.sideGap, Sun491762.Coverage.rowGap,
      Sun491762.Coverage.degreeAt, Sun491762.gap,
      show T - 1 + 1 = T by omega, show T - 1 + 2 = T + 1 by omega] using h
  · let e : ℕ := 4 * T - m
    have he2 : 2 ≤ e := by dsimp [e]; omega
    have h := (Sun491762.Coverage.Uniform.Reverse.uniform_reverse_pos he2 hrev).le
    have hdeg : 4 * T - e = m := by dsimp [e]; omega
    simpa [Sun491762.Coverage.sideGap, Sun491762.Coverage.rowGap,
      Sun491762.Coverage.degreeAt, Sun491762.gap, hdeg,
      show T - 1 + 1 = T by omega, show T - 1 + 2 = T + 1 by omega] using h
