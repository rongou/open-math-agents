import OMAStatements.S_mo_370511
/- References:
user160903, Combinatorial interpretation for Möbius-poly-Bernoulli numbers, 2020, https://mathoverflow.net/questions/370511
-/

open Finset PowerSeries OMA.S_mo_370511
namespace MobiusLabels

lemma product (a b : Series) (k : ℕ) :
    labels (a*b) k = split (labels a) (labels b) k := by
  unfold labels split
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b), mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : (k.choose i : ℚ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← h]
  ring

lemma powers (a : Series) (j k : ℕ) : labels (a^j) k = lists (labels a) j k := by
  induction j generalizing k with
  | zero => cases k <;> simp [labels, lists, coeff_one]
  | succ j ih => simp only [pow_succ, product, lists]; simp only [funext ih]

lemma gap_labels (e : ℚ) : labels (gap e) = firstBlock e := by
  funext k
  cases k <;> simp [labels, gap, firstBlock, coeff_one]
  field_simp

lemma removed (e : ℚ) : labels (removeT (gap e)) = distinguished e := by
  funext k
  simp [labels, removeT, gap, distinguished, coeff_one, Nat.factorial_succ, pow_succ]
  field_simp

lemma split_local {f f' g g' : ℕ → ℚ} {k : ℕ}
    (hf : ∀ i ≤ k, f i = f' i) (hg : ∀ i ≤ k, g i = g' i) :
    split f g k = split f' g' k := by
  apply sum_congr rfl
  intro i hi
  rw [hf i (Nat.le_of_lt_succ (mem_range.mp hi)), hg _ (Nat.sub_le ..)]


lemma high_zero (a : Series) (ha : constantCoeff a = 0) {i j : ℕ} (h : i < j) :
    coeff i (a^j) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) j) i h

lemma poly_labels (m : ℤ) (e : ℚ) {r k : ℕ} (hr : r ≤ k) :
    labels (polylogFactor m (gap e)) r =
    ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m := by
  simp only [← gap_labels, ← powers]
  unfold labels polylogFactor
  rw [coeff_mk, mul_sum]
  simp only [mul_div_assoc']
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have h : r < j := by simp at hj; omega
  rw [high_zero _ (by simp [gap]) h]
  simp

noncomputable def correction (d : ℚ) : Series := 1 - C d⁻¹ * removeT (gap d)

lemma const_removed (d : ℚ) : constantCoeff (removeT (gap d)) = d := by
  simp [removeT, gap, coeff_one]

lemma const_corr {d : ℚ} (hd : d ≠ 0) : constantCoeff (correction d) = 0 := by
  simp [correction, const_removed, hd]

lemma corr_labels {d : ℚ} (hd : d ≠ 0) : labels (correction d) = correctionBlock d := by
  funext r
  cases r with
  | zero => simp [labels, coeff_zero_eq_constantCoeff, const_corr hd, correctionBlock]
  | succ r =>
    have h := congrFun (removed d) (r+1)
    unfold labels distinguished at h
    simp [labels, correction, correctionBlock, coeff_one, coeff_C_mul]
    push_cast at h
    field_simp [hd] at h ⊢
    linear_combination -h

lemma inv_labels {d : ℚ} (hd : d ≠ 0) {r k : ℕ} (hr : r ≤ k) :
    labels (removeT (gap d))⁻¹ r =
    (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d := by
  let a := removeT (gap d)
  let q := correction d
  let s := ∑ h ∈ range (k+1), q^h
  have ha : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simpa [a, const_removed] using hd)
  have hg : s * (1-q) = 1-q^(k+1) := geom_sum_mul_neg q (k+1)
  have hq : 1-q = C d⁻¹ * a := by simp [q, correction, a]
  rw [hq] at hg
  have he : a⁻¹ - C d⁻¹ * s = q^(k+1) * a⁻¹ := by
    calc
      _ = (1 - s * (C d⁻¹ * a)) * a⁻¹ := by
        rw [sub_mul, one_mul]
        congr 1
        calc
          _ = C d⁻¹ * s * (a * a⁻¹) := by rw [ha, mul_one]
          _ = _ := by ring
      _ = _ := by rw [hg]; ring
  have hdvd : (X : Series)^(k+1) ∣ q^(k+1) * a⁻¹ :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (const_corr hd)) _) _
  have hz := X_pow_dvd_iff.mp hdvd r (by omega)
  rw [← he, map_sub, coeff_C_mul, sub_eq_zero] at hz
  simp only [← corr_labels hd, ← powers]
  change (r.factorial : ℚ) * coeff r a⁻¹ = _ 
  rw [hz]
  simp only [s, map_sum, labels, ← mul_sum]
  change _ = (r.factorial * ∑ i ∈ range (k+1), coeff r (q^i)) / d
  ring

end MobiusLabels

open MobiusLabels

theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k _
  unfold generatingSeries labels
  rw [map_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  change labels (_ * _ * _) k = _
  rw [product]
  apply split_local
  · intro i hi
    rw [product, removed]
    apply split_local (fun _ _ => rfl)
    intro r hr
    exact poly_labels _ _ (hr.trans hi)
  · intro r hr
    exact inv_labels hp hr
