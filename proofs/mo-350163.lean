import OMAStatements.S_mo_350163

namespace OMA.S_mo_350163

private theorem between {L U x : ℝ} (h : 0 < L) (hx : x ∈ Set.Icc L U)
    (a k : Fin 4 → ℝ) (i : Fin 4) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧
    term a k i x ≤ max (term a k i L) (term a k i U) := by
  have H (b p : ℝ) :
      min (b*L^p) (b*U^p) ≤ b*x^p ∧ b*x^p ≤ max (b*L^p) (b*U^p) := by
    rcases le_total 0 p with hp | hp
    · have h₁ := Real.rpow_le_rpow h.le hx.1 hp
      have h₂ := Real.rpow_le_rpow (h.le.trans hx.1) hx.2 hp
      rcases le_total 0 b with hb | hb
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h₁ hb),
          le_trans (mul_le_mul_of_nonneg_left h₂ hb) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h₂ hb),
          le_trans (mul_le_mul_of_nonpos_left h₁ hb) (le_max_left _ _)⟩
    · have h₁ := Real.rpow_le_rpow_of_nonpos h hx.1 hp
      have h₂ := Real.rpow_le_rpow_of_nonpos (h.trans_le hx.1) hx.2 hp
      rcases le_total 0 b with hb | hb
      · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left h₂ hb),
          le_trans (mul_le_mul_of_nonneg_left h₁ hb) (le_max_left _ _)⟩
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonpos_left h₁ hb),
          le_trans (mul_le_mul_of_nonpos_left h₂ hb) (le_max_right _ _)⟩
  exact H (a i * k i) (k i - 1)

private theorem derivValue (a k : Fin 4 → ℝ) (e x : ℝ) (hx : 0 < x) :
    HasDerivAt (value a k e) (∑ i, term a k i x) x := by
  have h (i : Fin 4) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun y : ℝ => a i * y ^ k i) (term a k i x) x := by
    simpa [term, mul_assoc] using!
      (((hasDerivAt_id' x).rpow_const (p := k i) (Or.inl hx.ne')).const_mul (a i))
  exact (HasDerivAt.fun_sum h).add_const e

private theorem clip {L U r : ℝ} (hr : r ∈ Set.Icc L U) (x : ℝ) :
    |max L (min U x) - r| ≤ |x-r| := by
  by_cases hu : U ≤ x
  · rw [min_eq_left hu, max_eq_right (hr.1.trans hr.2),
      abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (sub_nonneg.mpr (hr.2.trans hu))]
    linarith
  rw [min_eq_right (le_of_not_ge hu)]
  rcases le_total L x with h | h
  · rw [max_eq_right h]
  rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr hr.1),
      abs_of_nonpos (sub_nonpos.mpr (h.trans hr.1))]
  linarith

end OMA.S_mo_350163

open OMA.S_mo_350163 Finset

theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  intro a k e L U q hL hLU hq hq1 fl fu lo hi
  let F := value a k e
  let D := fun x => ∑ i, term a k i x
  have df : ∀ x ∈ Set.Icc L U, HasDerivAt F (D x) x :=
    fun x hx => derivValue a k e x (hL.trans_le hx.1)
  have cf : ContinuousOn F (Set.Icc L U) :=
    fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨r, hr, fr⟩ := intermediate_value_Icc hLU cf (show (0:ℝ) ∈ Set.Icc (F L) (F U) from ⟨fl,fu⟩)
  have hd (x : ℝ) (hx : x ∈ Set.Icc L U) : ‖1 - D x‖ ≤ q := by
    have low : 1 - q ≤ D x := lo.trans (Finset.sum_le_sum fun i _ => (between hL hx a k i).1)
    have high : D x ≤ 1 + q := le_trans (Finset.sum_le_sum fun i _ => (between hL hx a k i).2) hi
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have bound (x : ℝ) (hx : x ∈ Set.Icc L U) : |x - F x - r| ≤ q * |x-r| := by
    have dg (t : ℝ) (ht : t ∈ Set.Icc L U) :
        HasDerivWithinAt (fun y => y - F y) (1-D t) (Set.Icc L U) t :=
      ((hasDerivAt_id' t).sub (df t ht)).hasDerivWithinAt
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le dg hd
      (convex_Icc L U) hr hx
    simpa only [Real.norm_eq_abs, fr, sub_zero] using hb
  refine ⟨r, hr, fr, ?_, ?_⟩
  · intro y hy fy
    have hb := bound y hy
    change F y = 0 at fy
    rw [fy, sub_zero] at hb
    by_contra hne
    exact (not_lt_of_ge hb) (by simpa using mul_lt_mul_of_pos_right hq1 (abs_pos.mpr (sub_ne_zero.mpr hne)))
  intro x hx n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine ⟨⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩, ?_⟩
    exact (clip hr _).trans ((bound _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hq))
