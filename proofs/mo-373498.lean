import OMAStatements.S_mo_373498

open Filter Topology OMA.S_mo_373498

private lemma mobius_scale {a b c d t : ℂ} (ht : t ≠ 0) :
    mobius (t * a) (t * b) (t * c) (t * d) = mobius a b c d := by
  ext x
  cases x with
  | infty =>
    simp only [mobius, mul_eq_zero, ht, false_or]
    split_ifs with hc
    · rfl
    · congr 1
      exact mul_div_mul_left a c ht
  | coe z =>
    simp only [mobius]
    have hmul : t * c * z + t * d = t * (c * z + d) := by ring
    have hnum : t * a * z + t * b = t * (a * z + b) := by ring
    rw [hmul, hnum]
    simp only [mul_eq_zero, ht, false_or]
    split_ifs with hcd
    · rfl
    · congr 1
      exact mul_div_mul_left (a * z + b) (c * z + d) ht

private lemma mobius_comp {a b c d a' b' c' d' : ℂ}
    (hdet : a * d - b * c ≠ 0) (hdet' : a' * d' - b' * c' ≠ 0) (x : OnePoint ℂ) :
    mobius a b c d (mobius a' b' c' d' x) =
      mobius (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') x := by
  cases x with
  | infty =>
    simp only [mobius]
    by_cases hc' : c' = 0
    · subst hc'
      simp only [↓reduceIte, mul_zero, add_zero]
      have ha' : a' ≠ 0 := by intro h; apply hdet'; simp [h]
      simp only [mobius, mul_eq_zero, ha', or_false]
      split_ifs with hc
      · rfl
      · congr 1; field_simp
    · simp only [hc', ↓reduceIte, mobius]
      have hden : c * (a' / c') + d = (c * a' + d * c') / c' := by field_simp
      rw [hden]
      simp only [div_eq_zero_iff, hc', or_false]
      split_ifs with hca
      · rfl
      · congr 1; field_simp
  | coe z =>
    simp only [mobius]
    by_cases hcz : c' * z + d' = 0
    · simp only [hcz, ↓reduceIte, mobius]
      have h1 : (c * a' + d * c') * z + (c * b' + d * d') = c * (a' * z + b') + d * (c' * z + d') := by ring
      have h2 : (a * a' + b * c') * z + (a * b' + b * d') = a * (a' * z + b') + b * (c' * z + d') := by ring
      rw [h1, h2, hcz, mul_zero, add_zero, mul_zero, add_zero]
      have haz : a' * z + b' ≠ 0 := by
        intro h
        apply hdet'
        have : (a' * d' - b' * c') * z = d' * (a' * z + b') - b' * (c' * z + d') := by ring
        by_cases hz : z = 0
        · subst hz; simp at h hcz; simp [h, hcz]
        · apply mul_right_cancel₀ hz
          rw [this, h, hcz]; ring
      simp only [mul_eq_zero, haz, or_false]
      split_ifs with hc
      · rfl
      · congr 1; field_simp
    · simp only [hcz, ↓reduceIte, mobius]
      have h1 : (c * a' + d * c') * z + (c * b' + d * d') = c * (a' * z + b') + d * (c' * z + d') := by ring
      have h2 : (a * a' + b * c') * z + (a * b' + b * d') = a * (a' * z + b') + b * (c' * z + d') := by ring
      have hcz' : z * c' + d' ≠ 0 := by rwa [mul_comm]
      have hden : c * ((a' * z + b') / (c' * z + d')) + d =
          ((c * a' + d * c') * z + (c * b' + d * d')) / (c' * z + d') := by
        rw [h1]; field_simp [hcz, hcz']
      rw [hden]
      simp only [div_eq_zero_iff, hcz, or_false]
      split_ifs with hden0
      · rfl
      · congr 1; rw [h2]; field_simp [hcz, hcz', hden0]

private lemma mobius_id (x : OnePoint ℂ) : mobius 1 0 0 1 x = x := by
  cases x with
  | infty => simp [mobius]
  | coe z => simp [mobius]

private lemma mobius_inv_left {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (x : OnePoint ℂ) :
    mobius d (-b) (-c) a (mobius a b c d x) = x := by
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by
    convert hdet using 1; ring
  rw [mobius_comp hdet' hdet]
  have h1 : d * a + -b * c = a * d - b * c := by ring
  have h2 : d * b + -b * d = 0 := by ring
  have h3 : -c * a + a * c = 0 := by ring
  have h4 : -c * b + a * d = a * d - b * c := by ring
  rw [h1, h2, h3, h4]
  have hsc := mobius_scale (a := 1) (b := 0) (c := 0) (d := 1) hdet
  simp only [mul_one, mul_zero] at hsc
  rw [hsc, mobius_id]

private lemma mobius_inv_right {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (x : OnePoint ℂ) :
    mobius a b c d (mobius d (-b) (-c) a x) = x := by
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by
    convert hdet using 1; ring
  have h := mobius_inv_left hdet' x
  simpa using h

private lemma tendsto_some_infty {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto (fun x => ‖g x‖) l atTop) :
    Tendsto (fun x => (OnePoint.some (g x) : OnePoint ℂ)) l (nhds OnePoint.infty) := by
  rw [tendsto_nhds]
  intro s hs hinf
  rw [OnePoint.isOpen_iff_of_mem hinf] at hs
  obtain ⟨R, hR⟩ := hs.2.isBounded.subset_closedBall (0 : ℂ)
  filter_upwards [hg.eventually_gt_atTop R] with x hx
  by_contra hnot
  have hmem : g x ∈ Metric.closedBall (0 : ℂ) R := hR hnot
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

private lemma tendsto_norm_cocompact : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop := by
  rw [tendsto_atTop]
  intro M
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, ?_⟩
  intro w hw
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
  exact hw.le

private lemma mobius_continuous {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    Continuous (mobius a b c d) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | coe z =>
    rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
    by_cases hcz : c * z + d = 0
    · have hc : c ≠ 0 := by
        intro hc0; subst hc0; simp at hcz; apply hdet; simp [hcz]
      have haz : a * z + b ≠ 0 := by
        intro h
        apply hdet
        by_cases hz : z = 0
        · subst hz; simp at h hcz; simp [h, hcz]
        · apply mul_right_cancel₀ hz
          calc (a * d - b * c) * z = d * (a * z + b) - b * (c * z + d) := by ring
            _ = 0 * z := by rw [h, hcz]; ring
      simp only [Function.comp_def, mobius, if_pos hcz]
      have hsup : nhds z = nhdsWithin z {z}ᶜ ⊔ pure z := by
        rw [← nhdsWithin_univ, ← Set.compl_union_self ({z} : Set ℂ), nhdsWithin_union, nhdsWithin_singleton]
      rw [hsup, tendsto_sup]
      constructor
      · have hne : ∀ᶠ w in nhdsWithin z {z}ᶜ, c * w + d ≠ 0 := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          intro h
          have : c * (w - z) = 0 := by linear_combination h - hcz
          rcases mul_eq_zero.mp this with hc0 | hwz
          · exact hc hc0
          · exact hw (sub_eq_zero.mp hwz)
        have hnorm : Tendsto (fun w : ℂ => ‖(a * w + b) / (c * w + d)‖) (nhdsWithin z {z}ᶜ) atTop := by
          have hnum : Tendsto (fun w : ℂ => ‖a * w + b‖) (nhdsWithin z {z}ᶜ) (nhds ‖a * z + b‖) := by
            have : Continuous (fun w : ℂ => ‖a * w + b‖) := by fun_prop
            exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hden : Tendsto (fun w : ℂ => ‖c * w + d‖) (nhdsWithin z {z}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have : Continuous (fun w : ℂ => ‖c * w + d‖) := by fun_prop
              simpa [hcz] using (this.continuousAt (x := z)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [hne] with w hw
              exact norm_pos_iff.mpr hw
          have hpos : 0 < ‖a * z + b‖ := norm_pos_iff.mpr haz
          have htop := Filter.Tendsto.pos_mul_atTop hpos hnum (tendsto_inv_nhdsGT_zero.comp hden)
          simpa [norm_div, div_eq_mul_inv] using htop
        exact (tendsto_some_infty hnorm).congr' (by filter_upwards [hne] with w hw; simp [if_neg hw])
      · simp only [tendsto_pure_left, hcz, ↓reduceIte]
        exact fun s hs => mem_of_mem_nhds hs
    · simp only [Function.comp_def, mobius, if_neg hcz]
      have hne : ∀ᶠ w in nhds z, c * w + d ≠ 0 := by
        have hcont : Continuous (fun w : ℂ => c * w + d) := by fun_prop
        exact hcont.continuousAt.eventually_ne hcz
      have htend : Tendsto (fun w : ℂ => (a * w + b) / (c * w + d)) (nhds z) (nhds ((a * z + b) / (c * z + d))) := by
        have h1 : ContinuousAt (fun w : ℂ => a * w + b) z := by fun_prop
        have h2 : ContinuousAt (fun w : ℂ => c * w + d) z := by fun_prop
        exact h1.div h2 hcz
      exact (OnePoint.continuous_coe.continuousAt.tendsto.comp htend).congr'
        (by filter_upwards [hne] with w hw; simp [if_neg hw])
  | infty =>
    rw [ContinuousAt, OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, tendsto_sup]
    refine ⟨?_, by simp only [tendsto_pure_left]; exact fun s hs => mem_of_mem_nhds hs⟩
    rw [tendsto_map'_iff]
    by_cases hc : c = 0
    · subst hc
      have ha : a ≠ 0 := by intro h; apply hdet; simp [h]
      have hd : d ≠ 0 := by intro h; apply hdet; simp [h]
      simp only [Function.comp_def, mobius, ↓reduceIte, zero_mul, zero_add, if_neg hd]
      have hnorm : Tendsto (fun w : ℂ => ‖(a * w + b) / d‖) (cocompact ℂ) atTop := by
        have htop := tendsto_norm_cocompact
        rw [tendsto_atTop] at htop ⊢
        intro M
        filter_upwards [htop ((M * ‖d‖ + ‖b‖) / ‖a‖)] with w hw
        have h1 : ‖a‖ * ‖w‖ - ‖b‖ ≤ ‖a * w + b‖ := by
          have := norm_sub_norm_le (a * w) (-b)
          simpa [norm_mul, sub_neg_eq_add] using this
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
        rw [norm_div, le_div_iff₀ hd_pos]
        have h2 : M * ‖d‖ + ‖b‖ ≤ ‖a‖ * ‖w‖ := by
          rw [div_le_iff₀ ha_pos] at hw
          linarith
        linarith
      exact tendsto_some_infty hnorm
    · simp only [Function.comp_def, mobius, if_neg hc]
      have htop := tendsto_norm_cocompact
      have hinv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h := tendsto_inv_atTop_zero.comp htop
        simpa [Function.comp_def, norm_inv] using h
      have hne : ∀ᶠ w : ℂ in cocompact ℂ, c * w + d ≠ 0 := by
        filter_upwards [htop.eventually_gt_atTop (‖d‖ / ‖c‖)] with w hw
        intro h
        have hcw : ‖c * w‖ = ‖-d‖ := by rw [← eq_neg_of_add_eq_zero_left h]
        rw [norm_mul, norm_neg] at hcw
        have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have : ‖d‖ < ‖c‖ * ‖w‖ := by rwa [div_lt_iff₀ hc_pos, mul_comm] at hw
        linarith
      have hne0 : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 := by
        filter_upwards [htop.eventually_gt_atTop 0] with w hw
        exact norm_pos_iff.mp hw
      have htend : Tendsto (fun w : ℂ => (a + b * w⁻¹) / (c + d * w⁻¹)) (cocompact ℂ) (nhds (a / c)) := by
        have h1 : Tendsto (fun w : ℂ => a + b * w⁻¹) (cocompact ℂ) (nhds (a + b * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        have h2 : Tendsto (fun w : ℂ => c + d * w⁻¹) (cocompact ℂ) (nhds (c + d * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        have h3 := h1.div h2 (by simpa using hc)
        simpa [Pi.div_def] using h3
      refine (OnePoint.continuous_coe.continuousAt.tendsto.comp htend).congr' ?_
      filter_upwards [hne, hne0] with w hw hw0
      simp only [Function.comp_def, if_neg hw]
      congr 1
      field_simp

private lemma mobius_exists_triple (p0 p1 pinf : OnePoint ℂ)
    (h01 : p0 ≠ p1) (h0i : p0 ≠ pinf) (h1i : p1 ≠ pinf) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      mobius a b c d (OnePoint.some 0) = p0 ∧
      mobius a b c d (OnePoint.some 1) = p1 ∧
      mobius a b c d OnePoint.infty = pinf := by
  cases p0 with
  | infty =>
    cases p1 with
    | infty => exact absurd rfl h01
    | coe z1 =>
      cases pinf with
      | infty => exact absurd rfl h0i
      | coe zi =>
        have hne : zi - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h1i (congrArg OnePoint.some h.symm))
        refine ⟨zi, z1 - zi, 1, 0, ?_, ?_, ?_, ?_⟩
        · have : zi * 0 - (z1 - zi) * 1 = zi - z1 := by ring
          rw [this]; exact hne
        · simp [mobius]
        · simp [mobius]
        · simp [mobius]
  | coe z0 =>
    cases p1 with
    | infty =>
      cases pinf with
      | infty => exact absurd rfl h1i
      | coe zi =>
        have hne : z0 - zi ≠ 0 := sub_ne_zero.mpr (fun h => h0i (congrArg OnePoint.some h))
        refine ⟨zi, -z0, 1, -1, ?_, ?_, ?_, ?_⟩
        · have : zi * (-1) - -z0 * 1 = z0 - zi := by ring
          rw [this]; exact hne
        · simp [mobius]
        · simp [mobius]
        · simp [mobius]
    | coe z1 =>
      cases pinf with
      | infty =>
        have hne : z1 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg OnePoint.some h.symm))
        refine ⟨z1 - z0, z0, 0, 1, ?_, ?_, ?_, ?_⟩
        · simp [hne]
        · simp [mobius]
        · simp [mobius]
        · simp [mobius]
      | coe zi =>
        have h10 : z1 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg OnePoint.some h.symm))
        have hi1 : zi - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h1i (congrArg OnePoint.some h.symm))
        have hi0 : zi - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h0i (congrArg OnePoint.some h.symm))
        refine ⟨zi * (z1 - z0), z0 * (zi - z1), z1 - z0, zi - z1, ?_, ?_, ?_, ?_⟩
        · have : zi * (z1 - z0) * (zi - z1) - z0 * (zi - z1) * (z1 - z0) =
              (zi - z0) * (z1 - z0) * (zi - z1) := by ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero hi0 h10) hi1
        · simp only [mobius, mul_zero, zero_add, if_neg hi1]
          congr 1; field_simp
        · simp only [mobius, mul_one]
          have hden : z1 - z0 + (zi - z1) = zi - z0 := by ring
          rw [hden, if_neg hi0]
          congr 1
          have hnum : zi * (z1 - z0) + z0 * (zi - z1) = z1 * (zi - z0) := by ring
          rw [hnum]; field_simp
        · simp only [mobius, if_neg h10]
          congr 1; field_simp

private lemma mobius_limit_id (hn : ℕ → OnePoint ℂ → OnePoint ℂ)
    (hmob : ∀ n, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ hn n = mobius a b c d)
    (h0 : Tendsto (fun n => hn n (OnePoint.some 0)) atTop (nhds (OnePoint.some 0)))
    (h1 : Tendsto (fun n => hn n (OnePoint.some 1)) atTop (nhds (OnePoint.some 1)))
    (hi : Tendsto (fun n => hn n OnePoint.infty) atTop (nhds OnePoint.infty)) :
    ∀ z : ℂ, Tendsto (fun n => hn n (OnePoint.some z)) atTop (nhds (OnePoint.some z)) := by
  choose a b c d hdet heq using hmob
  have hd_ne : ∀ᶠ n in atTop, d n ≠ 0 := by
    have hmem : ∀ᶠ n in atTop, hn n (OnePoint.some 0) ≠ OnePoint.infty :=
      h0.eventually (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty 0))
    filter_upwards [hmem] with n hn0 hd0
    apply hn0
    simp only [heq n, mobius, mul_zero, zero_add, hd0, ↓reduceIte]
  let bn : ℕ → ℂ := fun n => b n / d n
  let an : ℕ → ℂ := fun n => a n / d n
  let cn : ℕ → ℂ := fun n => c n / d n
  have hbn : Tendsto bn atTop (nhds 0) := by
    have h0' : Tendsto (fun n => OnePoint.some (bn n)) atTop (nhds (OnePoint.some 0)) := by
      refine h0.congr' ?_
      filter_upwards [hd_ne] with n hdn
      simp only [heq n, mobius, mul_zero, zero_add, if_neg hdn, bn]
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr h0'
  have hcd_ne : ∀ᶠ n in atTop, cn n + 1 ≠ 0 := by
    have hmem : ∀ᶠ n in atTop, hn n (OnePoint.some 1) ≠ OnePoint.infty :=
      h1.eventually (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty 1))
    filter_upwards [hmem, hd_ne] with n hn1 hdn hcn1
    apply hn1
    have hcd0 : c n * 1 + d n = 0 := by
      have : (c n + d n) / d n = cn n + 1 := by simp [cn, add_div, div_self hdn]
      rw [hcn1] at this
      simpa using (div_eq_zero_iff.mp this).resolve_right hdn
    simp only [heq n, mobius, hcd0, ↓reduceIte]
  let vn : ℕ → ℂ := fun n => (an n + bn n) / (cn n + 1)
  have hvn : Tendsto vn atTop (nhds 1) := by
    have h1' : Tendsto (fun n => OnePoint.some (vn n)) atTop (nhds (OnePoint.some 1)) := by
      refine h1.congr' ?_
      filter_upwards [hd_ne, hcd_ne] with n hdn hcn1
      have hcd0 : c n + d n ≠ 0 := by
        intro h
        apply hcn1
        have : cn n + 1 = (c n + d n) / d n := by simp [cn, add_div, div_self hdn]
        rw [this, h, zero_div]
      simp only [heq n, mobius, mul_one, if_neg hcd0]
      congr 1
      simp only [vn, an, bn, cn]
      field_simp
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr h1'
  have hca : Tendsto (fun n => cn n / an n) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball : (OnePoint.some '' Metric.closedBall (0 : ℂ) ε⁻¹)ᶜ ∈ nhds (OnePoint.infty : OnePoint ℂ) := by
      have hmem_inf : (OnePoint.infty : OnePoint ℂ) ∈ (OnePoint.some '' Metric.closedBall (0 : ℂ) ε⁻¹)ᶜ := by
        rintro ⟨w, _, hw⟩
        exact OnePoint.coe_ne_infty w hw
      refine IsOpen.mem_nhds ?_ hmem_inf
      rw [OnePoint.isOpen_iff_of_mem hmem_inf]
      have hpre : ((OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' (OnePoint.some '' Metric.closedBall (0 : ℂ) ε⁻¹)ᶜ)ᶜ =
          Metric.closedBall (0 : ℂ) ε⁻¹ := by
        ext w
        simp [OnePoint.coe_eq_coe]
      rw [hpre]
      exact ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 ε⁻¹⟩
    filter_upwards [hi.eventually hball, hd_ne] with n hni hdn
    simp only [heq n, mobius] at hni
    by_cases hcn : c n = 0
    · simp [cn, hcn, hε]
    · rw [if_neg hcn] at hni
      have hnot : a n / c n ∉ Metric.closedBall (0 : ℂ) ε⁻¹ := by
        intro hmem
        exact hni ⟨a n / c n, hmem, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have ha_ne : a n ≠ 0 := by
        intro ha0
        rw [ha0, zero_div, norm_zero] at hnot
        linarith [inv_pos.mpr hε]
      have hca_eq : cn n / an n = (a n / c n)⁻¹ := by
        simp only [cn, an]
        field_simp
      rw [dist_zero_right, hca_eq, norm_inv]
      exact (inv_lt_comm₀ hε (norm_pos_iff.mpr (div_ne_zero ha_ne hcn))).mp hnot
  have han : Tendsto an atTop (nhds 1) := by
    have hnum : Tendsto (fun n => vn n - bn n) atTop (nhds (1 - 0)) := hvn.sub hbn
    have hden : Tendsto (fun n => 1 - vn n * (cn n / an n)) atTop (nhds (1 - 1 * 0)) :=
      tendsto_const_nhds.sub (hvn.mul hca)
    have hquot : Tendsto (fun n => (vn n - bn n) / (1 - vn n * (cn n / an n))) atTop (nhds 1) := by
      have h := hnum.div hden (by norm_num)
      simpa [Pi.div_def] using h
    have hden_ne : ∀ᶠ n in atTop, 1 - vn n * (cn n / an n) ≠ 0 :=
      hden.eventually_ne (by norm_num)
    have ha_ne : ∀ᶠ n in atTop, a n ≠ 0 := by
      have hne0 : ∀ᶠ n in atTop, hn n OnePoint.infty ≠ OnePoint.some 0 :=
        hi.eventually (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty 0).symm)
      filter_upwards [hne0] with n hni ha0
      apply hni
      have hcn : c n ≠ 0 := by
        intro hc0; apply hdet n; simp [ha0, hc0]
      simp only [heq n, mobius, if_neg hcn, ha0, zero_div]
    refine hquot.congr' ?_
    filter_upwards [hd_ne, ha_ne, hcd_ne, hden_ne] with n hdn han0 hcn1 h1ne
    have hv_eq : vn n * (cn n + 1) = an n + bn n := div_mul_cancel₀ (an n + bn n) hcn1
    have han_ne : an n ≠ 0 := div_ne_zero han0 hdn
    have hmul : an n * (1 - vn n * (cn n / an n)) = vn n - bn n := by
      field_simp
      linear_combination -hv_eq
    exact ((eq_div_iff h1ne).mpr hmul).symm
  have hcn : Tendsto cn atTop (nhds 0) := by
    have hmul : Tendsto (fun n => an n * (cn n / an n)) atTop (nhds (1 * 0)) := han.mul hca
    have han_ne : ∀ᶠ n in atTop, an n ≠ 0 := han.eventually_ne one_ne_zero
    simpa using hmul.congr' (by filter_upwards [han_ne] with n h; exact mul_div_cancel₀ _ h)
  intro z
  have hden : Tendsto (fun n => cn n * z + 1) atTop (nhds (0 * z + 1)) :=
    (hcn.mul tendsto_const_nhds).add tendsto_const_nhds
  have hnum : Tendsto (fun n => an n * z + bn n) atTop (nhds (1 * z + 0)) :=
    (han.mul tendsto_const_nhds).add hbn
  have hquot : Tendsto (fun n => (an n * z + bn n) / (cn n * z + 1)) atTop (nhds z) := by
    have h := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using h
  have hden_ne : ∀ᶠ n in atTop, cn n * z + 1 ≠ 0 := hden.eventually_ne (by norm_num)
  refine (OnePoint.continuous_coe.continuousAt.tendsto.comp hquot).congr' ?_
  filter_upwards [hd_ne, hden_ne] with n hdn hcz1
  have hcz : c n * z + d n ≠ 0 := by
    intro h
    apply hcz1
    have : cn n * z + 1 = (c n * z + d n) / d n := by simp [cn]; field_simp
    rw [this, h, zero_div]
  simp only [Function.comp_def, heq n, mobius, if_neg hcz]
  congr 1
  simp only [an, bn, cn]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_373498.main := by
  intro f fn hmob hlim
  have h01 : f (OnePoint.some 0) ≠ f (OnePoint.some 1) := fun h => by
    have := f.injective h
    exact zero_ne_one (OnePoint.coe_eq_coe.mp this)
  have h0i : f (OnePoint.some 0) ≠ f OnePoint.infty := fun h =>
    OnePoint.coe_ne_infty 0 (f.injective h)
  have h1i : f (OnePoint.some 1) ≠ f OnePoint.infty := fun h =>
    OnePoint.coe_ne_infty 1 (f.injective h)
  obtain ⟨a, b, c, d, hdet, hg0, hg1, hgi⟩ :=
    mobius_exists_triple (f (OnePoint.some 0)) (f (OnePoint.some 1)) (f OnePoint.infty) h01 h0i h1i
  refine ⟨a, b, c, d, hdet, ?_⟩
  have hdet_inv : d * a - (-b) * (-c) ≠ 0 := by
    convert hdet using 1; ring
  have hcont_inv : Continuous (mobius d (-b) (-c) a) := mobius_continuous hdet_inv
  let hn : ℕ → OnePoint ℂ → OnePoint ℂ := fun n x => mobius d (-b) (-c) a (fn n x)
  have hmob_hn : ∀ n, ∃ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 ∧ hn n = mobius a' b' c' d' := by
    intro n
    obtain ⟨a', b', c', d', hdet', heq'⟩ := hmob n
    refine ⟨d * a' + (-b) * c', d * b' + (-b) * d', (-c) * a' + a * c', (-c) * b' + a * d', ?_, ?_⟩
    · have : (d * a' + -b * c') * (-c * b' + a * d') - (d * b' + -b * d') * (-c * a' + a * c') =
          (d * a - (-b) * (-c)) * (a' * d' - b' * c') := by ring
      rw [this]
      exact mul_ne_zero hdet_inv hdet'
    · ext x
      simp only [hn, heq']
      exact mobius_comp hdet_inv hdet' x
  have hlim_hn : ∀ x, Tendsto (fun n => hn n x) atTop (nhds (mobius d (-b) (-c) a (f x))) := by
    intro x
    exact (hcont_inv.continuousAt.tendsto).comp (hlim x)
  have h0 : Tendsto (fun n => hn n (OnePoint.some 0)) atTop (nhds (OnePoint.some 0)) := by
    have := hlim_hn (OnePoint.some 0)
    rwa [← hg0, mobius_inv_left hdet] at this
  have h1 : Tendsto (fun n => hn n (OnePoint.some 1)) atTop (nhds (OnePoint.some 1)) := by
    have := hlim_hn (OnePoint.some 1)
    rwa [← hg1, mobius_inv_left hdet] at this
  have hi : Tendsto (fun n => hn n OnePoint.infty) atTop (nhds OnePoint.infty) := by
    have := hlim_hn OnePoint.infty
    rwa [← hgi, mobius_inv_left hdet] at this
  have hid := mobius_limit_id hn hmob_hn h0 h1 hi
  ext x
  cases x with
  | infty => exact hgi.symm
  | coe z =>
    have heq_inv : mobius d (-b) (-c) a (f (OnePoint.some z)) = OnePoint.some z :=
      tendsto_nhds_unique (hlim_hn (OnePoint.some z)) (hid z)
    calc f (OnePoint.some z) = mobius a b c d (mobius d (-b) (-c) a (f (OnePoint.some z))) :=
          (mobius_inv_right hdet _).symm
      _ = mobius a b c d (OnePoint.some z) := by rw [heq_inv]
