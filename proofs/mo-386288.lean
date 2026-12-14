import OMAStatements.S_mo_386288

open scoped BigOperators

private theorem norm_product_sub_one {ι : Type} (s : Finset ι) (u : ι → ℂ)
    (e : ℝ) (he : 0 ≤ e) (h : ∀ i, ‖u i - 1‖ ≤ e) :
    ‖(∏ i ∈ s, u i) - 1‖ ≤ (1 + e) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hu : ‖u i‖ ≤ 1 + e := by
      have hh := norm_add_le (u i - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at hh
      linarith [h i]
    calc
      _ = ‖u i * ((∏ k ∈ s, u k) - 1) + (u i - 1)‖ := by congr 1; ring
      _ ≤ ‖u i‖ * ‖(∏ k ∈ s, u k) - 1‖ + ‖u i - 1‖ := by
        simpa only [norm_mul] using norm_add_le (u i * ((∏ k ∈ s, u k) - 1)) (u i - 1)
      _ ≤ (1 + e) * ((1 + e) ^ s.card - 1) + e :=
        add_le_add (mul_le_mul hu ih (norm_nonneg _) (by linarith)) (h i)
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_386288.main := by
  intro n c d a b δ γ hd hdc ha hb hδ hγ
  have hc : 0 < c := hd.trans hdc
  have ha0 (j : Fin n) : a j ≠ 0 := norm_pos_iff.mp (hc.trans_le (ha j))
  have hb0 (j : Fin n) : b j ≠ 0 := norm_pos_iff.mp (hc.trans_le (hb j))
  have hδj (j : Fin n) : ‖δ j‖ ≤ ‖δ‖ := PiLp.norm_apply_le δ j
  have hγj (j : Fin n) : ‖γ j‖ ≤ ‖γ‖ := PiLp.norm_apply_le γ j
  have hbγ (j : Fin n) : b j + γ j ≠ 0 := by
    intro hz
    have h := norm_sub_le (b j + γ j) (γ j)
    rw [add_sub_cancel_right, hz, norm_zero, zero_add] at h
    exact (not_le_of_gt hdc) ((hb j).trans (h.trans ((hγj j).trans hγ)))
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun j _ => hbγ j), ?_⟩
  let e := (‖δ‖ + ‖γ‖) / (c - d)
  have he : 0 ≤ e := by dsimp [e]; positivity
  let v (j : Fin n) := 1 + γ j / b j
  let u (j : Fin n) := (1 + δ j / a j) / v j
  have hδa (j : Fin n) : ‖δ j / a j‖ ≤ ‖δ‖ / c := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hδj j) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hc (ha j))
  have hγb (j : Fin n) : ‖γ j / b j‖ ≤ ‖γ‖ / c := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hγj j) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hc (hb j))
  have hv (j : Fin n) : (c - d) / c ≤ ‖v j‖ := by
    have h := norm_sub_le (1 + γ j / b j) (γ j / b j)
    rw [add_sub_cancel_right, norm_one] at h
    change _ ≤ ‖1 + γ j / b j‖
    linarith [hγb j, div_le_div_of_nonneg_right hγ hc.le,
      sub_div c d c, div_self hc.ne']
  have hv0 (j : Fin n) : 0 < ‖v j‖ := (div_pos (sub_pos.mpr hdc) hc).trans_le (hv j)
  have hvne (j : Fin n) : v j ≠ 0 := norm_pos_iff.mp (hv0 j)
  have hu (j : Fin n) : ‖u j - 1‖ ≤ e := by
    have hnum : ‖δ j / a j - γ j / b j‖ ≤ (‖δ‖ + ‖γ‖) / c := by
      rw [add_div]
      exact (norm_sub_le _ _).trans (add_le_add (hδa j) (hγb j))
    have hform : u j - 1 = (δ j / a j - γ j / b j) / v j := by
      dsimp [u]
      rw [div_sub_one (hvne j)]
      dsimp [v]
      ring
    rw [hform, norm_div]
    calc
      _ ≤ ((‖δ‖ + ‖γ‖) / c) / ‖v j‖ :=
        div_le_div_of_nonneg_right hnum (hv0 j).le
      _ ≤ ((‖δ‖ + ‖γ‖) / c) / ((c - d) / c) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos (sub_pos.mpr hdc) hc) (hv j)
      _ = e := by dsimp [e]; field_simp
  have hfactor (j : Fin n) : (a j / b j) * u j = (a j + δ j) / (b j + γ j) := by
    have hv' : v j = (b j + γ j) / b j := by
      dsimp [v]
      field_simp [hb0 j]
    rw [show u j = (1 + δ j / a j) / v j from rfl, hv']
    field_simp [ha0 j, hb0 j, hbγ j]
  have hprod : (∏ j, a j / b j) * (∏ j, u j) = ∏ j, (a j + δ j) / (b j + γ j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => hfactor j)
  have h := norm_product_sub_one Finset.univ u e he hu
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [← Finset.prod_div_distrib]
  rw [← hprod, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
