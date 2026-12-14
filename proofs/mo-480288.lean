import OMAStatements.S_mo_480288

open Filter Finset

namespace OMA.S480288Aux

noncomputable def fσ (σ : ℝ) : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

lemma rankin (σ : ℝ) (hσ : 0 < σ) (N K : ℕ) :
    (((Finset.Icc 1 K).filter (· ∈ N.smoothNumbers)).card : ℝ) ≤
      (K : ℝ) ^ σ * ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have key := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := fσ σ) (fun {p} hp => by
      show ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)) N).2
  rw [show (fun m : N.smoothNumbers => fσ σ m) = (fσ σ) ∘ Subtype.val from rfl, hasSum_subtype_iff_indicator] at key
  have h1 := sum_le_hasSum (Finset.Icc 1 K) (fun i _ => Set.indicator_nonneg
    (fun m _ => by show (0:ℝ) ≤ (m : ℝ) ^ (-σ); positivity) i) key
  have h2 : (((Finset.Icc 1 K).filter (· ∈ N.smoothNumbers)).card : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 K, (K : ℝ) ^ σ * (N.smoothNumbers.indicator (⇑(fσ σ)) i) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hs : i ∈ N.smoothNumbers
    · rw [if_pos hs, Set.indicator_of_mem hs]
      show (1:ℝ) ≤ (K:ℝ)^σ * (i:ℝ)^(-σ)
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by
        apply Real.rpow_pos_of_pos; exact_mod_cast hi.1)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi.2) hσ.le
    · rw [if_neg hs, Set.indicator_of_notMem hs]; simp
  rw [← Finset.mul_sum] at h2
  calc _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rfl

lemma sum_succ_rpow_le (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n:ℝ) + 1) ^ (-σ) ≤ (N:ℝ) ^ (1 - σ) / (1 - σ) := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((N:ℝ)+1))
      (by rw [neg_div, neg_le_neg_iff, div_le_one hpos]; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
      (p := 1 - σ) (by linarith) (by linarith)
    have he : (N:ℝ) = ((N:ℝ)+1) * (1 + -1 / ((N:ℝ)+1)) := by field_simp; ring
    have hN : (N:ℝ) ^ (1 - σ) = ((N:ℝ)+1) ^ (1-σ) * (1 + -1 / ((N:ℝ)+1)) ^ (1 - σ) := by
      conv_lhs => rw [he]
      exact Real.mul_rpow hpos.le (by
        rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hpos]; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
    have hq : ((N:ℝ)+1) ^ (-σ) = ((N:ℝ)+1) ^ (1-σ) / ((N:ℝ)+1) := by
      rw [show (1 - σ) = 1 + (-σ) by ring, Real.rpow_add hpos, Real.rpow_one]; field_simp
    push_cast
    have hP : 0 < ((N:ℝ)+1) ^ (1-σ) := Real.rpow_pos_of_pos hpos _
    have hσ' : 0 < 1 - σ := by linarith
    rw [hq]
    calc _ ≤ (N:ℝ) ^ (1 - σ) / (1 - σ) + ((N:ℝ)+1) ^ (1-σ) / ((N:ℝ)+1) := by linarith
      _ ≤ ((N:ℝ)+1) ^ (1-σ) / (1-σ) := by
        rw [hN, div_add_div _ _ hσ'.ne' hpos.ne', div_le_div_iff₀ (by positivity) hσ']
        have := mul_le_mul_of_nonneg_left hb hP.le
        have e : ((N:ℝ)+1) ^ (1-σ) * (1 + (1-σ) * (-1 / ((N:ℝ)+1))) * ((N:ℝ)+1)
            = ((N:ℝ)+1) ^ (1-σ) * ((N:ℝ)+1) - (1-σ) * ((N:ℝ)+1) ^ (1-σ) := by
          field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ ((N:ℝ)+1) * (1-σ))]

lemma sum_rpow_le (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n:ℝ) ^ (-σ) ≤ (N:ℝ) ^ (1 - σ) / (1 - σ) := by
  rcases N with _ | N
  · simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0),
    add_zero]
  refine (sum_succ_rpow_le σ h0 h1 N).trans ?_
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

lemma euler_bound (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((1 - (2:ℝ) ^ (-σ))⁻¹ * ((N:ℝ) ^ (1 - σ) / (1 - σ))) := by
  set c := 1 - (2:ℝ) ^ (-σ)
  have hc : 0 < c := by
    have : (2:ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    simp only [c]; linarith
  have hterm : ∀ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + c⁻¹ * (p:ℝ) ^ (-σ) := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    have h2 : (p:ℝ) ^ (-σ) ≤ (2:ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hpp.two_le) (by linarith)
    have ht0 : 0 ≤ (p:ℝ) ^ (-σ) := by positivity
    have hpos : 0 < 1 - (p:ℝ) ^ (-σ) := by simp only [c] at hc; linarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    have : c ≤ 1 - (p:ℝ) ^ (-σ) := by simp only [c]; linarith
    have hci : c⁻¹ * (p:ℝ) ^ (-σ) * c = (p:ℝ) ^ (-σ) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c⁻¹ * (p:ℝ) ^ (-σ))]
  calc _ ≤ ∏ p ∈ N.primesBelow, (1 + c⁻¹ * (p:ℝ) ^ (-σ)) :=
        Finset.prod_le_prod (fun p hp => by
          have hpp := (Nat.mem_primesBelow.mp hp).2
          have : (p:ℝ) ^ (-σ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
          exact inv_nonneg.mpr (by linarith)) hterm
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, c⁻¹ * (p:ℝ) ^ (-σ)) :=
        Real.prod_one_add_le_exp_sum _ (fun p => by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (sum_rpow_le σ h0 h1 N)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp; exact Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp).1
      · intro _ _ _; positivity

lemma natsub_le_floor {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : (a:ℝ) - b ≤ r) : a - b ≤ ⌊r⌋₊ := by
  apply Nat.le_floor
  rcases le_total b a with hab | hab
  · rw [Nat.cast_sub hab]; exact h
  · rw [Nat.sub_eq_zero_of_le hab]; simpa using hr

lemma cover_card (x : ℕ) (hx : 1 ≤ x) (y : ℝ) :
    OMA.S_mo_480288.coveredProportion x y
      ≤ (((Finset.Icc 1 (3 * x)).filter (· ∈ (⌊y⌋₊ + 1).smoothNumbers)).card : ℝ) *
        (2 * (x : ℝ) ^ (99 / 100 : ℝ) + 1) / x := by
  classical
  unfold OMA.S_mo_480288.coveredProportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  set r := (x : ℝ) ^ (99 / 100 : ℝ) with hr
  set R := ⌊r⌋₊
  have hr0 : 0 ≤ r := by positivity
  have hrx : r ≤ x := by
    calc r ≤ (x:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
      _ = x := Real.rpow_one _
  set S := (Finset.Icc 1 (3 * x)).filter (· ∈ (⌊y⌋₊ + 1).smoothNumbers)
  have hsub : ((Finset.Ioc x (2 * x)).filter fun n : ℕ =>
      ∃ m : ℕ, OMA.S_mo_480288.IsSmooth y m ∧ |(m : ℝ) - n| ≤ r) ⊆
      S.biUnion (fun m => Finset.Icc (m - R) (m + R)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, hn2⟩, m, ⟨hm0, hmp⟩, hmn⟩ := hn
    rw [abs_le] at hmn
    have h1 : m - n ≤ R := natsub_le_floor hr0 (by linarith)
    have h2 : n - m ≤ R := natsub_le_floor hr0 (by linarith)
    have h3 : m ≤ 3 * x := by
      have : (m:ℝ) ≤ 3 * x := by
        have : (n:ℝ) ≤ 2 * x := by exact_mod_cast hn2
        linarith
      exact_mod_cast this
    rw [Finset.mem_biUnion]
    refine ⟨m, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm0, h3⟩, ?_⟩
      rw [Nat.mem_smoothNumbers']
      intro p hp hpm
      have := hmp p hp hpm
      have : p ≤ ⌊y⌋₊ := Nat.le_floor this
      omega
    · rw [Finset.mem_Icc]; omega
  have hc := (Finset.card_image_le (f := (Nat.cast : ℕ → ℝ))).trans
    ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul S _ (2 * R + 1)
    (fun m _ => by simp; omega)))
  have hR : (R:ℝ) ≤ r := Nat.floor_le hr0
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card ?_).trans hc)) ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hn', hm⟩ := hn
    simp only [Finset.mem_image, Finset.mem_filter]
    simp at hn'
    obtain ⟨a, ha, rfl⟩ := hn'
    exact ⟨a, ⟨Finset.mem_Ioc.mpr ha, hm⟩, rfl⟩
  · push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith

lemma pointwise (x : ℕ) (hx : 1 ≤ x) (y : ℝ) (hy : 1 ≤ y) (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    OMA.S_mo_480288.coveredProportion x y ≤
      9 * Real.exp ((σ - 1 / 100) * Real.log x +
        (1 - (2:ℝ) ^ (-σ))⁻¹ / (1 - σ) * 2 ^ (1 - σ) * y ^ (1 - σ)) := by
  have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  set N := ⌊y⌋₊ + 1
  have hcov := cover_card x hx y
  have hrk := rankin σ h0 N (3 * x)
  have heu := euler_bound σ h0 h1 N
  set C := (1 - (2:ℝ) ^ (-σ))⁻¹
  have hC : 0 ≤ C := by
    have : (2:ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    simp only [C]; exact inv_nonneg.mpr (by linarith)
  have hN : (N:ℝ) ≤ 2 * y := by
    simp only [N]; push_cast
    linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ y)]
  have hNpow : (N:ℝ) ^ (1 - σ) ≤ 2 ^ (1 - σ) * y ^ (1 - σ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hN (by linarith)
  have hexp : Real.exp (C * ((N:ℝ) ^ (1 - σ) / (1 - σ))) ≤
      Real.exp (C / (1 - σ) * 2 ^ (1 - σ) * y ^ (1 - σ)) := by
    apply Real.exp_le_exp.mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hNpow hC
  set E := Real.exp (C / (1 - σ) * 2 ^ (1 - σ) * y ^ (1 - σ))
  have hcard : (((Finset.Icc 1 (3 * x)).filter (· ∈ N.smoothNumbers)).card : ℝ) ≤
      3 * (x:ℝ) ^ σ * E := by
    refine hrk.trans ?_
    push_cast
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have h3 : (3:ℝ) ^ σ ≤ 3 := by
      calc (3:ℝ) ^ σ ≤ 3 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
        _ = 3 := Real.rpow_one 3
    have := heu.trans hexp
    have hP : 0 ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg (fun p hp => by
          have hpp := (Nat.mem_primesBelow.mp hp).2
          have : (p:ℝ) ^ (-σ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
          exact inv_nonneg.mpr (by linarith))
    have hxs : 0 ≤ (x:ℝ) ^ σ := by positivity
    calc 3 ^ σ * (x:ℝ) ^ σ * _ ≤ 3 * (x:ℝ) ^ σ * ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
          gcongr
      _ ≤ _ := by gcongr
  have hr1 : (1:ℝ) ≤ (x:ℝ) ^ (99/100:ℝ) := Real.one_le_rpow hxr (by norm_num)
  have hkey : (x:ℝ) ^ σ * (x:ℝ) ^ (99/100:ℝ) / x = Real.exp ((σ - 1 / 100) * Real.log x) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_sub_one hx0.ne', Real.rpow_def_of_pos hx0]
    congr 1; ring
  refine hcov.trans ?_
  have hE : 0 ≤ E := by positivity
  calc _ ≤ 3 * (x:ℝ) ^ σ * E * (3 * (x:ℝ) ^ (99/100:ℝ)) / x := by
        apply div_le_div_of_nonneg_right _ hx0.le
        apply mul_le_mul hcard (by linarith) (by positivity) (by positivity)
    _ = 9 * ((x:ℝ) ^ σ * (x:ℝ) ^ (99/100:ℝ) / x) * E := by ring
    _ = _ := by rw [hkey, mul_assoc, ← Real.exp_add]

lemma phi_tendsto (δ K β : ℝ) (hδ : 0 < δ) (hβ : β < 1) :
    Tendsto (fun L : ℝ => -δ * L + K * L ^ β) atTop atBot := by
  have h1 : Tendsto (fun L : ℝ => L ^ (-(1 - β))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 : Tendsto (fun L : ℝ => K * L ^ (-(1 - β))) atTop (nhds 0) := by
    simpa using h1.const_mul K
  have h3 : ∀ᶠ L : ℝ in atTop, K * L ^ (-(1 - β)) ≤ δ / 2 :=
    (h2.eventually (gt_mem_nhds (by linarith : (0:ℝ) < δ / 2))).mono fun _ h => h.le
  have h4 : Tendsto (fun L : ℝ => -(δ / 2) * L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  refine tendsto_atBot_mono' atTop ?_ h4
  filter_upwards [h3, eventually_gt_atTop (0:ℝ)] with L hL hL0
  have : L ^ β = L ^ (-(1 - β)) * L := by
    rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hL hL0.le]

lemma tendsto_main (a : ℝ) (ha1 : 1 < a) (ha2 : a < 100 / 99) :
    Tendsto (fun x : ℕ => OMA.S_mo_480288.coveredProportion x (Real.log x ^ a))
      atTop (nhds 0) := by
  set σ := ((1 - 1 / a) + 1 / 100) / 2 with hσ
  have ha0 : 0 < a := by linarith
  have hia : 1 - 1 / a < 1 / 100 := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ ha0]; linarith
  have hia0 : 0 < 1 - 1 / a := by
    rw [sub_pos, div_lt_one ha0]; exact ha1
  have h0 : 0 < σ := by rw [hσ]; linarith
  have h1 : σ < 1 := by rw [hσ]; linarith
  have hβ : a * (1 - σ) < 1 := by
    have : 1 - 1 / a < σ := by rw [hσ]; linarith
    have h' : 1 / a > 1 - σ := by linarith
    rw [gt_iff_lt, lt_div_iff₀ ha0] at h'
    linarith
  set K := (1 - (2:ℝ) ^ (-σ))⁻¹ / (1 - σ) * 2 ^ (1 - σ)
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hφ := (phi_tendsto (1 / 100 - σ) K (a * (1 - σ)) (by rw [hσ]; linarith) hβ).comp hlog
  have hg : Tendsto (fun x : ℕ => 9 * Real.exp (-(1 / 100 - σ) * Real.log x +
      K * Real.log x ^ (a * (1 - σ)))) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hφ).const_mul 9
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards with x
    unfold OMA.S_mo_480288.coveredProportion
    positivity
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with x hx hx1
    have hy : 1 ≤ Real.log x ^ a := Real.one_le_rpow hx ha0.le
    refine (pointwise x hx1 _ hy σ h0 h1).trans (le_of_eq ?_)
    congr 2
    rw [← Real.rpow_mul (by linarith)]
    simp only [K]; ring

end OMA.S480288Aux

theorem OMA.solution : type_of% @OMA.S_mo_480288.main := by
  refine ⟨fun a ha1 ha2 => OMA.S480288Aux.tendsto_main a ha1 ha2, fun ε hε hε2 => ?_⟩
  set a := (1 + ε + 100 / 99) / 2 with ha
  refine ⟨fun x : ℕ => Real.log x ^ a, ?_,
    OMA.S480288Aux.tendsto_main a (by rw [ha]; linarith) (by rw [ha]; linarith)⟩
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha0 : 0 < a := by rw [ha]; linarith
  have hbd := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 2 / 3)).bound
    (by positivity : (0:ℝ) < 1 / (2 * a))
  have hL : ∀ᶠ L : ℝ in atTop, 1 < L ∧ L ^ a < Real.exp (L ^ (2 / 3 : ℝ)) := by
    filter_upwards [hbd, eventually_gt_atTop (1:ℝ)] with L hb hL1
    refine ⟨hL1, ?_⟩
    have hL0 : 0 < L := by linarith
    rw [Real.rpow_def_of_pos hL0, Real.exp_lt_exp]
    have hlogpos : 0 < Real.log L := Real.log_pos hL1
    have hp : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogpos, abs_of_pos hp] at hb
    have : a * Real.log L ≤ L ^ (2 / 3 : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hb ha0.le
      rw [← mul_assoc, mul_one_div, div_mul_eq_div_div] at this
      calc a * Real.log L ≤ _ := this
        _ = L ^ (2 / 3 : ℝ) / 2 := by field_simp
    linarith
  filter_upwards [hlog.eventually hL] with x ⟨h1, h2⟩
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt h1 (by rw [ha]; linarith), h2⟩
