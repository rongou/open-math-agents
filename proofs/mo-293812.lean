import OMAStatements.S_mo_293812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293812.main := by
  intro F _ _ _ hF
  have hm1 : (-1 : F) ≠ 1 := by
    intro h
    exact hF (neg_one_eq_one_iff.1 h)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  constructor
  · let f : F × Fˣ → F × F × F := fun p =>
      if p.1 = 1 then (0, (p.2 : F), 0)
      else ((p.2 : F) * (p.1 ^ 2 - 1), (p.2 : F) * (p.1 ^ 3 - p.1), (p.2 : F))
    let g : F × F × F → F × Fˣ := fun v =>
      if h : v.2.2 = 0 then (1, if h' : v.2.1 = 0 then 1 else Units.mk0 v.2.1 h')
      else (if v.1 = 0 then -1 else v.2.1 / v.1, Units.mk0 v.2.2 h)
    have hcard : (Finset.univ : Finset (F × Fˣ)).card = Fintype.card F * (Fintype.card F - 1) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units]
    rw [← hcard]
    symm
    refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
    · rintro ⟨t, l⟩ -
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f]
      split_ifs with ht
      · refine ⟨?_, ?_⟩
        · simp
        · simp
      · refine ⟨?_, ?_⟩
        · simp
        · ring
    · intro v _; simp
    · rintro ⟨t, l⟩ -
      by_cases ht : t = 1
      · simp [f, g, ht]
      · have hl : (l : F) ≠ 0 := l.ne_zero
        by_cases ht' : t = -1
        · subst ht'
          have e : ((-1 : F)) ^ 3 + 1 = 0 := by ring
          simp [f, g, hm1, e]
        · have h2 : (l : F) * (t ^ 2 - 1) ≠ 0 := by
            refine mul_ne_zero hl ?_
            intro h
            have : (t - 1) * (t + 1) = 0 := by ring_nf; linear_combination h
            rcases mul_eq_zero.1 this with h | h
            · exact ht (by linear_combination h)
            · exact ht' (by linear_combination h)
          have h3 : t ^ 2 - 1 ≠ 0 := right_ne_zero_of_mul h2
          simp only [f, g, ht, if_false, hl, dif_neg, not_false_eq_true, h2]
          refine Prod.ext ?_ ?_
          · simp only
            field_simp
          · ext; simp
    · rintro ⟨x, y, z⟩ hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      obtain ⟨hne, heq⟩ := hv
      by_cases hz : z = 0
      · subst hz
        have hx : x = 0 := by
          have h3 : x ^ 3 = 0 := by linear_combination -heq
          exact pow_eq_zero_iff (by norm_num) |>.1 h3
        subst hx
        have hy : y ≠ 0 := by intro h; exact hne (by simp [h])
        simp [f, g, hy]
      · by_cases hx : x = 0
        · subst hx
          have hy : y = 0 := by
            have : y ^ 2 * z = 0 := by simpa using heq
            simpa [hz] using this
          subst hy
          have e : ((-1 : F)) ^ 3 + 1 = 0 := by ring
          simp [f, g, hz, hm1, e]
        · have hyx : y / x ≠ 1 := by
            intro h
            have hyx' : y = x := by field_simp at h; exact h
            apply hx
            have : x ^ 3 = 0 := by linear_combination -heq + (y + x) * z * hyx'
            exact pow_eq_zero_iff (by norm_num) |>.1 this
          simp only [f, g, hz, hx, dif_neg, if_false, not_false_eq_true, hyx, Units.val_mk0]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only; field_simp; linear_combination heq
          · simp only; field_simp; linear_combination y * heq
          · rfl
  · rintro ⟨c, χ, H⟩
    have hq' : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
    set q : ℝ := (Fintype.card F : ℝ) with hqdef
    have h2 := H 2 (by norm_num) (by norm_num) (by nlinarith)
    have h3 := H (-2) (by norm_num) (by norm_num) (by nlinarith)
    have hq0 : q ≠ 0 := by positivity
    have e2 : 1 / (1 - q * (1 / (q * 2))) = (2 : ℝ) := by field_simp; ring
    have e3 : 1 / (1 - q * (1 / (q * -2))) = (2 / 3 : ℝ) := by field_simp; ring
    have d2 : (1 - q * 2) ≠ 0 := by nlinarith
    have d3 : (1 - q * -2) ≠ 0 := by nlinarith
    rw [e2] at h2
    rw [e3] at h3
    set w := c * (2 : ℝ) ^ χ with hw
    have hw2 : w = 2 * (1 - q * 2) := by
      rw [mul_one_div, eq_div_iff d2] at h2; linarith
    rcases Int.even_or_odd χ with he | ho
    · rw [he.neg_zpow, mul_one_div, eq_div_iff d3] at h3
      rw [← hw] at h3
      nlinarith
    · rw [ho.neg_zpow, mul_neg, mul_one_div, eq_div_iff d3] at h3
      rw [← hw] at h3
      nlinarith
