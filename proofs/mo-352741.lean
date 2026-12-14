/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit a3eb5eccf338a3bf39fa580675046123969a06e7).
Proof from @CoyStan (PR #187291, commit b3e1fb5402f726ae58eb0a23b2effd1c9baf1269).
Source: https://github.com/lefttosolve2/open-math-agents/blob/b3e1fb5402f726ae58eb0a23b2effd1c9baf1269/proofs/mo-352741.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_352741

-- Problem: Small angular defect and bi-Lipschitz convex position of a vertex
-- Upstream: formal-conjectures statements/mo-352741.lean:0 (declaration OMA.S_mo_352741.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P352741

open MeasureTheory OMA.S_mo_352741
open scoped Classical BigOperators

/-- If `convexHull ℝ V` has nonempty interior in `ℝ³`, then `V` cannot be contained in `{0, u}`. -/
lemma exists_mem_ne_zero_ne (V : Finset Point)
    (h_int : (interior (convexHull ℝ (V : Set Point))).Nonempty) (u : Point) :
    ∃ w ∈ V, w ≠ 0 ∧ w ≠ u := by
  by_contra h
  push Not at h
  have hsub : (V : Set Point) ⊆ (Submodule.span ℝ ({u} : Set Point) : Set Point) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    · have hwu : w = u := h w hw hw0
      rw [hwu]; exact Submodule.subset_span (Set.mem_singleton u)
  have hconv : convexHull ℝ (V : Set Point) ⊆ (Submodule.span ℝ ({u} : Set Point) : Set Point) :=
    convexHull_min hsub (Submodule.span ℝ ({u} : Set Point)).convex
  obtain ⟨x, hx⟩ := h_int
  have hx_mem : x ∈ Submodule.span ℝ ({u} : Set Point) := hconv (interior_subset hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let e0 : Point := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : Point := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hmem0 : x + (r / 2) • e0 ∈ Submodule.span ℝ ({u} : Set Point) := by
    apply hconv
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), he0_norm, mul_one]
    linarith
  have hmem1 : x + (r / 2) • e1 ∈ Submodule.span ℝ ({u} : Set Point) := by
    apply hconv
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), he1_norm, mul_one]
    linarith
  have hr2 : (r / 2) ≠ 0 := by linarith
  have he0_span : e0 ∈ Submodule.span ℝ ({u} : Set Point) := by
    have h1 : (r / 2) • e0 ∈ Submodule.span ℝ ({u} : Set Point) := by
      simpa using Submodule.sub_mem _ hmem0 hx_mem
    have h2 := Submodule.smul_mem _ (r / 2)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ hr2, one_smul] at h2
    exact h2
  have he1_span : e1 ∈ Submodule.span ℝ ({u} : Set Point) := by
    have h1 : (r / 2) • e1 ∈ Submodule.span ℝ ({u} : Set Point) := by
      simpa using Submodule.sub_mem _ hmem1 hx_mem
    have h2 := Submodule.smul_mem _ (r / 2)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ hr2, one_smul] at h2
    exact h2
  rw [Submodule.mem_span_singleton] at he0_span he1_span
  obtain ⟨a, ha⟩ := he0_span
  obtain ⟨b, hb⟩ := he1_span
  have ha0 : a * u 0 = 1 := by
    have := congr_arg (fun z : Point => z 0) ha
    simpa [e0] using this
  have ha1 : a * u 1 = 0 := by
    have := congr_arg (fun z : Point => z 1) ha
    simpa [e0] using this
  have hb1 : b * u 1 = 1 := by
    have := congr_arg (fun z : Point => z 1) hb
    simpa [e1] using this
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha0; norm_num at ha0
  have hu1 : u 1 = 0 := (mul_eq_zero.mp ha1).resolve_left ha_ne
  rw [hu1, mul_zero] at hb1
  norm_num at hb1

/-- Strict separation of a point from a closed convex set in `Point` using inner product. -/
lemma exists_strict_sep (K : Set Point) (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    (p : Point) (hp : p ∉ K) :
    ∃ b : Point, ∀ q ∈ K, inner ℝ b q < inner ℝ b p := by
  obtain ⟨f, t, hfp, hfK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hp
  refine ⟨-((InnerProductSpace.toDual ℝ Point).symm f), fun q hq => ?_⟩
  rw [inner_neg_left, inner_neg_left, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]
  linarith [hfK q hq]

/-- Two distinct nonzero vertices in convex position cannot lie on the same open ray from 0. -/
lemma ray_injective (V : Finset Point) (h0V : (0 : Point) ∈ V)
    (h_ext : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset Point) : Set Point))
    {w₁ w₂ : Point} (hw₁ : w₁ ∈ V.erase 0) (hw₂ : w₂ ∈ V.erase 0)
    {t : ℝ} (ht : 0 < t) (h : w₁ = t • w₂) : w₁ = w₂ := by
  by_contra hne
  have hw₁V : w₁ ∈ V := Finset.mem_of_mem_erase hw₁
  have hw₂V : w₂ ∈ V := Finset.mem_of_mem_erase hw₂
  have hw₁0 : w₁ ≠ 0 := (Finset.mem_erase.mp hw₁).1
  have hw₂0 : w₂ ≠ 0 := (Finset.mem_erase.mp hw₂).1
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · apply h_ext w₁ hw₁V
    have hmem : w₁ ∈ segment ℝ (0 : Point) w₂ := by
      rw [segment_eq_image]
      exact ⟨t, ⟨le_of_lt ht, le_of_lt ht1⟩, by simp [h]⟩
    have hsub : ({(0 : Point), w₂} : Set Point) ⊆ ((V.erase w₁ : Finset Point) : Set Point) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw₁0.symm, h0V⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hne, hw₂V⟩)
    exact convexHull_mono hsub (by simpa [convexHull_pair] using hmem)
  · exact hne (by simpa using h)
  · apply h_ext w₂ hw₂V
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
    have hmem : w₂ ∈ segment ℝ (0 : Point) w₁ := by
      rw [segment_eq_image]
      refine ⟨t⁻¹, ⟨le_of_lt ht_inv_pos, le_of_lt ht_inv_lt⟩, ?_⟩
      simp [h, smul_smul, inv_mul_cancel₀ (ne_of_gt ht)]
    have hsub : ({(0 : Point), w₁} : Set Point) ⊆ ((V.erase w₂ : Finset Point) : Set Point) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw₂0.symm, h0V⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hw₁V⟩)
    exact convexHull_mono hsub (by simpa [convexHull_pair] using hmem)

/-- Every finite set `S` has a subset `E` with the same convex hull such that every `p ∈ E` is
strictly outside `convexHull ℝ (S.erase p)`. -/
lemma exists_min_hull_subset (S : Finset Point) :
    ∃ E : Finset Point, E ⊆ S ∧ convexHull ℝ (E : Set Point) = convexHull ℝ (S : Set Point) ∧
      ∀ p ∈ E, p ∉ convexHull ℝ ((S.erase p : Finset Point) : Set Point) := by
  let C : Finset (Finset Point) := S.powerset.filter (fun T : Finset Point => convexHull ℝ (T : Set Point) = convexHull ℝ (S : Set Point))
  have hC_ne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), rfl⟩⟩
  obtain ⟨E, hEC, hEmin⟩ := Finset.exists_min_image C Finset.card hC_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hEC
  refine ⟨E, hEC.1, hEC.2, fun p hp hp_in => ?_⟩
  rw [Finset.convexHull_eq] at hp_in
  obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hp_in
  have hβ_exists : ∀ q ∈ S.erase p, ∃ β : Point → ℝ,
      (∀ e ∈ E, 0 ≤ β e) ∧ ∑ e ∈ E, β e = 1 ∧ E.centerMass β id = q := by
    intro q hq
    have hq_in : q ∈ convexHull ℝ (E : Set Point) := by
      rw [hEC.2]
      exact subset_convexHull ℝ (S : Set Point) (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hq))
    rw [Finset.convexHull_eq] at hq_in
    exact hq_in
  choose β hβ_nn hβ_sum hβ_cm using hβ_exists
  let B : Point → Point → ℝ := fun q e => if hq : q ∈ S.erase p then β q hq e else 0
  have hB_nn : ∀ q ∈ S.erase p, ∀ e ∈ E, 0 ≤ B q e := by
    intro q hq e he
    dsimp only [B]
    rw [dif_pos hq]
    exact hβ_nn q hq e he
  have hB_sum : ∀ q ∈ S.erase p, ∑ e ∈ E, B q e = 1 := by
    intro q hq
    dsimp only [B]
    simp_rw [dif_pos hq]
    exact hβ_sum q hq
  have hB_cm : ∀ q ∈ S.erase p, ∑ e ∈ E, B q e • e = q := by
    intro q hq
    have hcm := hβ_cm q hq
    rw [Finset.centerMass_eq_of_sum_1 _ _ (hβ_sum q hq)] at hcm
    dsimp only [B]
    simp_rw [dif_pos hq]
    simpa using hcm
  have hBp_lt : ∀ q ∈ S.erase p, B q p < 1 := by
    intro q hq
    have hle : B q p ≤ 1 := by
      calc B q p ≤ ∑ e ∈ E, B q e := Finset.single_le_sum (fun e he => hB_nn q hq e he) hp
      _ = 1 := hB_sum q hq
    by_contra hge
    have hEq : B q p = 1 := le_antisymm hle (not_lt.mp hge)
    have hrest : ∑ e ∈ E.erase p, B q e = 0 := by
      have := Finset.add_sum_erase E (B q) hp
      linarith [hB_sum q hq]
    have hzero : ∀ e ∈ E.erase p, B q e = 0 := by
      intro e he
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => hB_nn q hq x (Finset.mem_of_mem_erase hx))).mp hrest e he
    have hq_eq_p : q = p := by
      rw [← hB_cm q hq, ← Finset.add_sum_erase _ _ hp]
      have hsum0 : ∑ e ∈ E.erase p, B q e • e = 0 :=
        Finset.sum_eq_zero (fun e he => by rw [hzero e he, zero_smul])
      rw [hsum0, add_zero, hEq, one_smul]
    exact (Finset.mem_erase.mp hq).1 hq_eq_p
  let coeff : Point → ℝ := fun e => ∑ q ∈ S.erase p, α q * B q e
  have hcoeff_nn : ∀ e ∈ E.erase p, 0 ≤ coeff e := by
    intro e he
    exact Finset.sum_nonneg (fun q hq => mul_nonneg (hα_nn q hq) (hB_nn q hq e (Finset.mem_of_mem_erase he)))
  have hcoeff_sum : ∑ e ∈ E.erase p, coeff e = 1 - coeff p := by
    have htot : ∑ e ∈ E, coeff e = 1 := by
      calc ∑ e ∈ E, coeff e = ∑ q ∈ S.erase p, ∑ e ∈ E, α q * B q e := Finset.sum_comm
      _ = ∑ q ∈ S.erase p, α q * ∑ e ∈ E, B q e := by
            refine Finset.sum_congr rfl (fun q _ => by rw [← Finset.mul_sum])
      _ = ∑ q ∈ S.erase p, α q := by
            refine Finset.sum_congr rfl (fun q hq => by rw [hB_sum q hq, mul_one])
      _ = 1 := hα_sum
    have := Finset.add_sum_erase E coeff hp
    linarith
  have hcoeff_p_lt : coeff p < 1 := by
    have hpos : 0 < ∑ q ∈ S.erase p, α q * (1 - B q p) := by
      have hex : ∃ q ∈ S.erase p, 0 < α q := by
        by_contra hall
        push Not at hall
        have h0 : ∑ q ∈ S.erase p, α q = 0 :=
          Finset.sum_eq_zero (fun q hq => le_antisymm (hall q hq) (hα_nn q hq))
        linarith
      obtain ⟨q₀, hq₀, hαq₀⟩ := hex
      exact Finset.sum_pos' (fun q hq => mul_nonneg (hα_nn q hq) (by linarith [hBp_lt q hq]))
        ⟨q₀, hq₀, mul_pos hαq₀ (by linarith [hBp_lt q₀ hq₀])⟩
    have hcalc : ∑ q ∈ S.erase p, α q * (1 - B q p) = 1 - coeff p := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hα_sum, coeff]
    linarith
  have hsum_pos : 0 < ∑ e ∈ E.erase p, coeff e := by linarith
  have hp_eq : ∑ e ∈ E, coeff e • e = p := by
    have hcm := hα_cm
    rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hcm
    calc ∑ e ∈ E, coeff e • e
        = ∑ e ∈ E, ∑ q ∈ S.erase p, (α q * B q e) • e := by
            refine Finset.sum_congr rfl (fun e _ => by rw [Finset.sum_smul])
      _ = ∑ q ∈ S.erase p, ∑ e ∈ E, α q • (B q e • e) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun e _ => by rw [mul_smul]))
      _ = ∑ q ∈ S.erase p, α q • ∑ e ∈ E, B q e • e := by
            refine Finset.sum_congr rfl (fun q _ => by rw [← Finset.smul_sum])
      _ = ∑ q ∈ S.erase p, α q • q := by
            refine Finset.sum_congr rfl (fun q hq => by rw [hB_cm q hq])
      _ = p := by simpa using hcm
  have hp_erase_eq : ∑ e ∈ E.erase p, coeff e • e = (1 - coeff p) • p := by
    have := Finset.add_sum_erase E (fun e => coeff e • e) hp
    rw [hp_eq] at this
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' this
  have hp_in_erase : p ∈ convexHull ℝ ((E.erase p : Finset Point) : Set Point) := by
    have hcm_mem := Finset.centerMass_mem_convexHull (E.erase p) hcoeff_nn hsum_pos
      (z := id) (fun e he => Finset.mem_coe.mpr he)
    have hcm_eq : (E.erase p).centerMass coeff id = p := by
      rw [Finset.centerMass, hcoeff_sum]
      simp only [id_eq]
      rw [hp_erase_eq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    rwa [hcm_eq] at hcm_mem
  have hE_eq : convexHull ℝ ((E.erase p : Finset Point) : Set Point) = convexHull ℝ (S : Set Point) := by
    apply le_antisymm
    · rw [← hEC.2]
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset p E))
    · rw [← hEC.2]
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro e he
      by_cases hep : e = p
      · rwa [hep]
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hep, he⟩))
  have hmemC : E.erase p ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset p E) hEC.1), hE_eq⟩
  have hcard_le := hEmin (E.erase p) hmemC
  have hcard_lt : (E.erase p).card < E.card := Finset.card_erase_lt_of_mem hp
  omega

/-- Every vertex in `V` lies in the nonnegative cone generated by `neighbors V 0`, and
`neighbors V 0` is nonempty. -/
lemma normal_cone_eq_neighbors (V : Finset Point)
    (h_int : (interior (convexHull ℝ (V : Set Point))).Nonempty)
    (h_ext : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset Point) : Set Point))
    (h0V : (0 : Point) ∈ V) :
    (neighbors V 0).Nonempty ∧
      ∀ a : Point, (∀ u ∈ neighbors V 0, inner ℝ a u ≤ 0) → ∀ w ∈ V, inner ℝ a w ≤ 0 := by
  have h0_not : (0 : Point) ∉ convexHull ℝ ((V.erase 0 : Finset Point) : Set Point) := h_ext 0 h0V
  have hclosed : IsClosed (convexHull ℝ ((V.erase 0 : Finset Point) : Set Point)) :=
    (Finset.finite_toSet _).isCompact_convexHull ℝ |>.isClosed
  obtain ⟨c, hc⟩ := exists_strict_sep _ (convex_convexHull ℝ _) hclosed 0 h0_not
  have hc' : ∀ w ∈ V.erase 0, inner ℝ c w < 0 := by
    intro w hw
    have := hc w (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
    simpa using this
  let π : Point → Point := fun w => (-(inner ℝ c w))⁻¹ • w
  have hπ_c : ∀ w ∈ V.erase 0, inner ℝ c (π w) = -1 := by
    intro w hw
    have hpos : 0 < -(inner ℝ c w) := neg_pos.mpr (hc' w hw)
    simp only [π, inner_smul_right]
    field_simp [ne_of_lt (hc' w hw)]
  have hπ_mul : ∀ w ∈ V.erase 0, (-(inner ℝ c w)) • π w = w := by
    intro w hw
    have hpos : 0 < -(inner ℝ c w) := neg_pos.mpr (hc' w hw)
    simp [π, smul_smul, mul_inv_cancel₀ (ne_of_lt (hc' w hw))]
  have hπ_inj : ∀ w₁ ∈ V.erase 0, ∀ w₂ ∈ V.erase 0, π w₁ = π w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : 0 < -(inner ℝ c w₁) := neg_pos.mpr (hc' w₁ hw₁)
    have h2 : 0 < -(inner ℝ c w₂) := neg_pos.mpr (hc' w₂ hw₂)
    have hrel : w₁ = ((-(inner ℝ c w₁)) * (-(inner ℝ c w₂))⁻¹) • w₂ := by
      calc w₁ = (-(inner ℝ c w₁)) • π w₁ := (hπ_mul w₁ hw₁).symm
      _ = (-(inner ℝ c w₁)) • π w₂ := by rw [heq]
      _ = ((-(inner ℝ c w₁)) * (-(inner ℝ c w₂))⁻¹) • w₂ := by simp [π, smul_smul]
    exact ray_injective V h0V h_ext hw₁ hw₂ (mul_pos h1 (inv_pos.mpr h2)) hrel
  let S : Finset Point := (V.erase 0).image π
  obtain ⟨E, hES, hE_hull, hE_sep⟩ := exists_min_hull_subset S
  have hE_nb : ∀ p ∈ E, ∃ u ∈ neighbors V 0, π u = p ∧ u ∈ V.erase 0 := by
    intro p hp
    have hpS : p ∈ S := hES hp
    obtain ⟨u, hu, hπu⟩ := Finset.mem_image.mp hpS
    refine ⟨u, ?_, hπu, hu⟩
    have hclosed_Sp : IsClosed (convexHull ℝ ((S.erase p : Finset Point) : Set Point)) :=
      (Finset.finite_toSet _).isCompact_convexHull ℝ |>.isClosed
    obtain ⟨b, hb⟩ := exists_strict_sep _ (convex_convexHull ℝ _) hclosed_Sp p (hE_sep p hp)
    let a : Point := b + (inner ℝ b p) • c
    have ha_val : ∀ w ∈ V.erase 0, inner ℝ a w = (-(inner ℝ c w)) * (inner ℝ b (π w) - inner ℝ b p) := by
      intro w hw
      calc inner ℝ a w
          = inner ℝ a ((-(inner ℝ c w)) • π w) := by rw [hπ_mul w hw]
        _ = (-(inner ℝ c w)) * inner ℝ a (π w) := inner_smul_right _ _ _
        _ = (-(inner ℝ c w)) * (inner ℝ b (π w) + inner ℝ b p * inner ℝ c (π w)) := by
              simp [a, inner_add_left, inner_smul_left]
        _ = (-(inner ℝ c w)) * (inner ℝ b (π w) - inner ℝ b p) := by
              rw [hπ_c w hw]; ring
    have ha_neg : ∀ w ∈ V, w ≠ 0 → w ≠ u → inner ℝ a w < 0 := by
      intro w hw hw0 hwu
      have hw' : w ∈ V.erase 0 := Finset.mem_erase.mpr ⟨hw0, hw⟩
      have hπ_ne : π w ≠ p := by
        intro heq
        exact hwu (hπ_inj w hw' u hu (heq.trans hπu.symm))
      have hπ_in : π w ∈ S.erase p :=
        Finset.mem_erase.mpr ⟨hπ_ne, Finset.mem_image.mpr ⟨w, hw', rfl⟩⟩
      have hlt : inner ℝ b (π w) < inner ℝ b p :=
        hb (π w) (subset_convexHull ℝ _ (Finset.mem_coe.mpr hπ_in))
      rw [ha_val w hw']
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (hc' w hw')) (sub_neg.mpr hlt)
    have ha_u : inner ℝ a u = 0 := by
      rw [ha_val u hu, hπu, sub_self, mul_zero]
    have ha_ne : a ≠ 0 := by
      obtain ⟨w₀, hw₀V, hw₀0, hw₀u⟩ := exists_mem_ne_zero_ne V h_int u
      intro ha0
      have hlt := ha_neg w₀ hw₀V hw₀0 hw₀u
      rw [ha0, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    refine ⟨Finset.mem_of_mem_erase hu, (Finset.mem_erase.mp hu).1, a, ha_ne, ?_, ?_⟩
    · intro w hw
      rw [inner_zero_right]
      by_cases hw0 : w = 0
      · simp [hw0]
      · by_cases hwu : w = u
        · rw [hwu, ha_u]
        · exact le_of_lt (ha_neg w hw hw0 hwu)
    · intro w hw
      rw [inner_zero_right]
      constructor
      · intro heq
        by_contra hnor
        push Not at hnor
        linarith [ha_neg w hw hnor.1 hnor.2]
      · rintro (rfl | rfl)
        · simp
        · exact ha_u
  have hS_ne : S.Nonempty := by
    obtain ⟨w, hwV, hw0, _⟩ := exists_mem_ne_zero_ne V h_int 0
    exact ⟨π w, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw0, hwV⟩, rfl⟩⟩
  have hE_ne : E.Nonempty := by
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    obtain ⟨q, hqS⟩ := hS_ne
    have hq_in : q ∈ convexHull ℝ (S : Set Point) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hqS)
    rw [← hE_hull, hE_empty] at hq_in
    simp at hq_in
  constructor
  · obtain ⟨p, hpE⟩ := hE_ne
    obtain ⟨u, hu_nb, _⟩ := hE_nb p hpE
    exact ⟨u, hu_nb⟩
  · intro a ha w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw' : w ∈ V.erase 0 := Finset.mem_erase.mpr ⟨hw0, hw⟩
      have hπ_in : π w ∈ convexHull ℝ (E : Set Point) := by
        rw [hE_hull]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hw', rfl⟩))
      rw [Finset.convexHull_eq] at hπ_in
      obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hπ_in
      rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hα_cm
      have hπ_le : inner ℝ a (π w) ≤ 0 := by
        rw [← hα_cm]
        simp only [id_eq, inner_sum, inner_smul_right]
        apply Finset.sum_nonpos
        intro p hpE
        obtain ⟨u, hu_nb, hπu, hu'⟩ := hE_nb p hpE
        have hp_le : inner ℝ a p ≤ 0 := by
          rw [← hπu]
          simp only [π, inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos
            (inv_nonneg.mpr (le_of_lt (neg_pos.mpr (hc' u hu')))) (ha u hu_nb)
        exact mul_nonpos_of_nonneg_of_nonpos (hα_nn p hpE) hp_le
      rw [← hπ_mul w hw', inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (neg_pos.mpr (hc' w hw'))) hπ_le

/-- Volume of a closed ball of radius `r ≥ 0` in `ℝ³`. -/
lemma volume_closedBall_fin3 (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal = (4 / 3 : ℝ) * Real.pi * r ^ 3 := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 : ℝ) * Real.sqrt Real.pi / 4 := by
    have h1 : ((3 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [h1, Real.Gamma_nat_add_half 2]
    norm_num [Nat.doubleFactorial]
  have hconst : Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [hGamma]
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
    have h3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
      _ = Real.pi * Real.sqrt Real.pi := by rw [hsq]
    rw [h3]
    field_simp [ne_of_gt hsqrt_pos]
  rw [hconst, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Existence of a point `w` in the convex hull of normalized neighbors with `(π / 2) * ‖w‖^3 ≤ δ`. -/
lemma exists_small_unit_hull_point (V : Finset Point)
    (h_int : (interior (convexHull ℝ (V : Set Point))).Nonempty)
    (h_ext : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset Point) : Set Point))
    (h0V : (0 : Point) ∈ V) {δ : ℝ} (h_def : angularDefect V 0 ≤ δ) :
    let N := V.filter (· ∈ neighbors V 0)
    let U := N.image (fun u => ‖u‖⁻¹ • u)
    ∃ w ∈ convexHull ℝ (U : Set Point), (Real.pi / 2) * ‖w‖ ^ 3 ≤ δ := by
  intro N U
  obtain ⟨hnb_ne, hcone⟩ := normal_cone_eq_neighbors V h_int h_ext h0V
  have hN_ne : N.Nonempty := by
    obtain ⟨u, hu⟩ := hnb_ne
    exact ⟨u, Finset.mem_filter.mpr ⟨hu.1, hu⟩⟩
  have hU_ne : U.Nonempty := hN_ne.image _
  have hU_unit : ∀ p ∈ U, ‖p‖ = 1 := by
    intro p hp
    obtain ⟨u, huN, rfl⟩ := Finset.mem_image.mp hp
    have hu_nb : u ∈ neighbors V 0 := (Finset.mem_filter.mp huN).2
    have hu0 : u ≠ 0 := hu_nb.2.1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  have hK_compact : IsCompact (convexHull ℝ (U : Set Point)) :=
    (Finset.finite_toSet U).isCompact_convexHull ℝ
  have hK_ne : (convexHull ℝ (U : Set Point)).Nonempty := by
    obtain ⟨p, hp⟩ := hU_ne
    exact ⟨p, subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)⟩
  obtain ⟨w, hwK, hw_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨w, hwK, ?_⟩
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have hdef_nn : 0 ≤ angularDefect V 0 := by
      unfold angularDefect
      positivity
    linarith
  · have hh_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hh_le_one : ‖w‖ ≤ 1 := by
      have hwK' := hwK
      rw [Finset.convexHull_eq] at hwK'
      obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hwK'
      rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hα_cm
      rw [← hα_cm]
      calc ‖∑ p ∈ U, α p • id p‖
          ≤ ∑ p ∈ U, ‖α p • p‖ := norm_sum_le _ _
        _ = ∑ p ∈ U, α p := by
            refine Finset.sum_congr rfl (fun p hp => ?_)
            rw [norm_smul, Real.norm_of_nonneg (hα_nn p hp), hU_unit p hp, mul_one]
        _ = 1 := hα_sum
    have hvar : ∀ p ∈ U, ‖w‖ ^ 2 ≤ inner ℝ w p := by
      intro p hp
      by_contra hlt
      push Not at hlt
      have hd : inner ℝ w (p - w) < 0 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have hpw_ne : p - w ≠ 0 := by
        intro h0; rw [h0, inner_zero_right] at hd; exact lt_irrefl 0 hd
      have hpw_pos : 0 < ‖p - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpw_ne)
      let t : ℝ := min 1 (-(inner ℝ w (p - w)) / ‖p - w‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hd) hpw_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ -(inner ℝ w (p - w)) / ‖p - w‖ ^ 2 := min_le_right _ _
      have hy_mem : w + t • (p - w) ∈ convexHull ℝ (U : Set Point) := by
        have h1 : w + t • (p - w) = (1 - t) • w + t • p := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [h1]
        exact (convex_convexHull ℝ (U : Set Point)) hwK
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)) (by linarith) (le_of_lt ht_pos) (by ring)
      have hnorm_sq : ‖w + t • (p - w)‖ ^ 2 < ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), inner_smul_right]
        have hstep : t * ‖p - w‖ ^ 2 ≤ -(inner ℝ w (p - w)) := (le_div_iff₀ hpw_pos).mp ht_le2
        have hquad : 2 * (t * inner ℝ w (p - w)) + (t * ‖p - w‖) ^ 2 =
            t * (2 * inner ℝ w (p - w) + t * ‖p - w‖ ^ 2) := by ring
        nlinarith
      have hnorm_lt : ‖w + t • (p - w)‖ < ‖w‖ := by
        nlinarith [norm_nonneg (w + t • (p - w)), norm_nonneg w]
      exact not_lt.mpr (hw_min hy_mem) hnorm_lt
    let e : Point := (-(‖w‖⁻¹)) • w
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
    have he_dot : ∀ p ∈ U, inner ℝ e p ≤ -‖w‖ := by
      intro p hp
      simp only [e, inner_smul_left, RCLike.conj_to_real]
      have h1 := hvar p hp
      have h2 : ‖w‖⁻¹ * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ * inner ℝ w p :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hh_pos))
      have h3 : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp [hw0]
      linarith
    let Ccone : Set Point := {a : Point | ‖a‖ ≤ 1 ∧ ∀ w' ∈ V, inner ℝ a (w' - 0) ≤ 0}
    have hball_sub : Metric.closedBall ((1 / 2 : ℝ) • e) (‖w‖ / 2) ⊆ Ccone := by
      intro a ha
      rw [Metric.mem_closedBall, dist_eq_norm] at ha
      refine ⟨?_, ?_⟩
      · calc ‖a‖ = ‖(a - (1 / 2 : ℝ) • e) + (1 / 2 : ℝ) • e‖ := by abel_nf
        _ ≤ ‖a - (1 / 2 : ℝ) • e‖ + ‖(1 / 2 : ℝ) • e‖ := norm_add_le _ _
        _ ≤ ‖w‖ / 2 + (1 / 2 : ℝ) * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm]; linarith
        _ ≤ 1 := by linarith
      · intro w' hw'
        rw [sub_zero]
        apply hcone a _ w' hw'
        intro u hu
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu.1, hu⟩
        have hpU : ‖u‖⁻¹ • u ∈ U := Finset.mem_image.mpr ⟨u, huN, rfl⟩
        have hu0 : u ≠ 0 := hu.2.1
        have hdot_p : inner ℝ a (‖u‖⁻¹ • u) ≤ 0 := by
          have hdecomp : a = (a - (1 / 2 : ℝ) • e) + (1 / 2 : ℝ) • e := by abel
          rw [hdecomp, inner_add_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          have hcs : inner ℝ (a - (1 / 2 : ℝ) • e) (‖u‖⁻¹ • u) ≤ ‖a - (1 / 2 : ℝ) • e‖ * ‖‖u‖⁻¹ • u‖ :=
            real_inner_le_norm _ _
          rw [hU_unit _ hpU, mul_one] at hcs
          linarith [he_dot _ hpU]
        have hu_eq : u = ‖u‖ • (‖u‖⁻¹ • u) := by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0), one_smul]
        rw [hu_eq, inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u) hdot_p
    have hCcone_fin : volume Ccone ≠ ⊤ := by
      have hsub1 : Ccone ⊆ Metric.closedBall (0 : Point) 1 := by
        intro a ha; simp [Metric.mem_closedBall, dist_eq_norm, ha.1]
      exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub1) measure_closedBall_lt_top)
    have hvol_le : (volume (Metric.closedBall ((1 / 2 : ℝ) • e) (‖w‖ / 2))).toReal ≤ (volume Ccone).toReal :=
      ENNReal.toReal_mono hCcone_fin (measure_mono hball_sub)
    rw [volume_closedBall_fin3 _ (by linarith)] at hvol_le
    have hdef_ge : (Real.pi / 2) * ‖w‖ ^ 3 ≤ angularDefect V 0 := by
      unfold angularDefect
      change (Real.pi / 2) * ‖w‖ ^ 3 ≤ 3 * (volume Ccone).toReal
      nlinarith
    linarith

/-- Radial decomposition of squared distance between `r • u` and `q • v` for unit vectors `u, v`. -/
lemma norm_sub_sq_polar {r q : ℝ} {u v : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖r • u - q • v‖ ^ 2 = (r - q) ^ 2 + r * q * ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, Real.norm_eq_abs, hu, hv, mul_one, sq_abs]
  ring

/-- Bi-Lipschitz estimate on the unit sphere for `Φ(s) = (s - w) / ‖s - w‖`. -/
lemma sphere_biLipschitz {w : Point} {ε : ℝ} (hε : 0 < ε)
    (hw1 : ‖w‖ ≤ 1 / 4) (hw2 : 3 * ‖w‖ * (1 + ε) ≤ ε)
    {s t : Point} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    let Φ : Point → Point := fun z => ‖z - w‖⁻¹ • (z - w)
    ‖s - t‖ ≤ (1 + ε) * ‖Φ s - Φ t‖ ∧ ‖Φ s - Φ t‖ ≤ (1 + ε) * ‖s - t‖ := by
  intro Φ
  set h := ‖w‖
  have hh_nn : 0 ≤ h := norm_nonneg w
  set a := ‖s - w‖
  set b := ‖t - w‖
  have ha_lo : 1 - h ≤ a := by
    have := abs_norm_sub_norm_le s w
    rw [hs] at this
    linarith [(abs_le.mp this).1, (abs_le.mp this).2]
  have ha_hi : a ≤ 1 + h := by
    have h1 := norm_sub_le s w
    rw [hs] at h1
    exact h1
  have hb_lo : 1 - h ≤ b := by
    have := abs_norm_sub_norm_le t w
    rw [ht] at this
    linarith [(abs_le.mp this).1, (abs_le.mp this).2]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hdiff_sq : b ^ 2 - a ^ 2 = 2 * inner ℝ (s - t) w := by
    change ‖t - w‖ ^ 2 - ‖s - w‖ ^ 2 = 2 * inner ℝ (s - t) w
    rw [norm_sub_sq_real, norm_sub_sq_real, hs, ht, inner_sub_left]
    ring
  have habs_ba : |b - a| ≤ (h / (1 - h)) * ‖s - t‖ := by
    have hprod : |b - a| * (a + b) = |b ^ 2 - a ^ 2| := by
      have : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
      rw [this, abs_mul, abs_of_pos (show 0 < a + b by linarith)]
    have hcs : |b ^ 2 - a ^ 2| ≤ 2 * h * ‖s - t‖ := by
      rw [hdiff_sq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_real_inner_le_norm (s - t) w
      nlinarith
    have hden : 2 * (1 - h) ≤ a + b := by linarith
    have h1 : |b - a| * (2 * (1 - h)) ≤ 2 * h * ‖s - t‖ := by
      nlinarith [abs_nonneg (b - a)]
    have h1mh : 0 < 1 - h := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mh]
    linarith
  have hΦ_t_norm : ‖Φ t‖ = 1 := by
    simp only [Φ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hb_pos)
  have hΦ_decomp : Φ s - Φ t = a⁻¹ • (s - t) + ((b - a) / a) • Φ t := by
    change a⁻¹ • (s - w) - b⁻¹ • (t - w) = a⁻¹ • (s - t) + ((b - a) / a) • (b⁻¹ • (t - w))
    have hcoef : (b - a) / a * b⁻¹ = a⁻¹ - b⁻¹ := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    rw [smul_smul, hcoef]
    module
  have hterm2_norm : ‖((b - a) / a) • Φ t‖ = |b - a| / a := by
    rw [norm_smul, hΦ_t_norm, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos ha_pos]
  have hterm1_norm : ‖a⁻¹ • (s - t)‖ = ‖s - t‖ / a := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos, div_eq_inv_mul]
  have h1mh : 0 < 1 - h := by linarith
  have h1ph : 0 < 1 + h := by linarith
  have hdiv_ba : |b - a| / a ≤ h / (1 - h) ^ 2 * ‖s - t‖ := by
    calc |b - a| / a ≤ ((h / (1 - h)) * ‖s - t‖) / a :=
          div_le_div_of_nonneg_right habs_ba (le_of_lt ha_pos)
      _ ≤ ((h / (1 - h)) * ‖s - t‖) / (1 - h) :=
          div_le_div_of_nonneg_left (by positivity) h1mh ha_lo
      _ = h / (1 - h) ^ 2 * ‖s - t‖ := by field_simp [ne_of_gt h1mh]
  constructor
  · have htri : ‖a⁻¹ • (s - t)‖ - ‖((b - a) / a) • Φ t‖ ≤ ‖Φ s - Φ t‖ := by
      have := norm_add_le (Φ s - Φ t) (-(((b - a) / a) • Φ t))
      have hrew : (Φ s - Φ t) + -(((b - a) / a) • Φ t) = a⁻¹ • (s - t) := by
        rw [hΦ_decomp]; abel
      rw [hrew, norm_neg] at this
      linarith
    rw [hterm1_norm, hterm2_norm] at htri
    have hdiv1 : ‖s - t‖ / (1 + h) ≤ ‖s - t‖ / a :=
      div_le_div_of_nonneg_left (norm_nonneg _) ha_pos ha_hi
    have hlb : (1 / (1 + h) - h / (1 - h) ^ 2) * ‖s - t‖ ≤ ‖Φ s - Φ t‖ := by
      have : (1 / (1 + h) - h / (1 - h) ^ 2) * ‖s - t‖ = ‖s - t‖ / (1 + h) - h / (1 - h) ^ 2 * ‖s - t‖ := by ring
      linarith
    have hcoef_ge : 1 ≤ (1 + ε) * (1 / (1 + h) - h / (1 - h) ^ 2) := by
      have hden : 0 < (1 + h) * (1 - h) ^ 2 := by positivity
      have hident : 1 / (1 + h) - h / (1 - h) ^ 2 = (1 - 3 * h) / ((1 + h) * (1 - h) ^ 2) := by
        field_simp [ne_of_gt h1ph, ne_of_gt h1mh]
        ring
      rw [hident, ← mul_div_assoc, one_le_div hden]
      have hnum : 1 ≤ (1 + ε) * (1 - 3 * h) := by nlinarith
      have hden_le : (1 + h) * (1 - h) ^ 2 ≤ 1 := by
        have : 1 - (1 + h) * (1 - h) ^ 2 = h + h ^ 2 * (1 - h) := by ring
        nlinarith
      linarith
    calc ‖s - t‖ = 1 * ‖s - t‖ := (one_mul _).symm
      _ ≤ (1 + ε) * (1 / (1 + h) - h / (1 - h) ^ 2) * ‖s - t‖ :=
          mul_le_mul_of_nonneg_right hcoef_ge (norm_nonneg _)
      _ = (1 + ε) * ((1 / (1 + h) - h / (1 - h) ^ 2) * ‖s - t‖) := by ring
      _ ≤ (1 + ε) * ‖Φ s - Φ t‖ := mul_le_mul_of_nonneg_left hlb (by linarith)
  · have htri : ‖Φ s - Φ t‖ ≤ ‖a⁻¹ • (s - t)‖ + ‖((b - a) / a) • Φ t‖ := by
      rw [hΦ_decomp]; exact norm_add_le _ _
    rw [hterm1_norm, hterm2_norm] at htri
    have hdiv1 : ‖s - t‖ / a ≤ ‖s - t‖ / (1 - h) :=
      div_le_div_of_nonneg_left (norm_nonneg _) h1mh ha_lo
    have hub : ‖Φ s - Φ t‖ ≤ (1 / (1 - h) ^ 2) * ‖s - t‖ := by
      have : ‖s - t‖ / (1 - h) + h / (1 - h) ^ 2 * ‖s - t‖ = (1 / (1 - h) ^ 2) * ‖s - t‖ := by
        field_simp [ne_of_gt h1mh]; ring
      linarith
    have hcoef_le : 1 / (1 - h) ^ 2 ≤ 1 + ε := by
      rw [div_le_iff₀ (sq_pos_of_pos h1mh)]
      nlinarith
    calc ‖Φ s - Φ t‖ ≤ (1 / (1 - h) ^ 2) * ‖s - t‖ := hub
      _ ≤ (1 + ε) * ‖s - t‖ := mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)

/-- Full ℝ³ bi-Lipschitz bound for the radially extended deformation `ρ`. -/
lemma deform_biLipschitz {w : Point} {ε : ℝ} (hε : 0 < ε)
    (hw1 : ‖w‖ ≤ 1 / 4) (hw2 : 3 * ‖w‖ * (1 + ε) ≤ ε) :
    let Φ : Point → Point := fun s => ‖s - w‖⁻¹ • (s - w)
    let ρ : Point → Point := fun x => if x = 0 then 0 else ‖x‖ • Φ (‖x‖⁻¹ • x)
    ∀ x y : Point, dist x y ≤ (1 + ε) * dist (ρ x) (ρ y) ∧
      dist (ρ x) (ρ y) ≤ (1 + ε) * dist x y := by
  intro Φ ρ x y
  have hΦ_unit : ∀ s : Point, ‖s‖ = 1 → ‖Φ s‖ = 1 := by
    intro s hs
    have hne : ‖s - w‖ ≠ 0 := by
      have := abs_norm_sub_norm_le s w
      rw [hs] at this
      linarith [(abs_le.mp this).1, (abs_le.mp this).2]
    simp only [Φ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hne
  have hρ_norm : ∀ z : Point, ‖ρ z‖ = ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [ρ, hz]
    · simp only [ρ, hz, ↓reduceIte]
      have hs : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), hΦ_unit _ hs, mul_one]
  by_cases hx : x = 0
  · subst hx
    simp only [ρ, ↓reduceIte, dist_zero_left]
    rw [hρ_norm y]
    constructor <;> nlinarith [norm_nonneg y]
  · by_cases hy : y = 0
    · subst hy
      simp only [ρ, ↓reduceIte, dist_zero_right]
      rw [hρ_norm x]
      constructor <;> nlinarith [norm_nonneg x]
    · set r := ‖x‖
      set q := ‖y‖
      set s := r⁻¹ • x
      set t := q⁻¹ • y
      have hr : 0 < r := norm_pos_iff.mpr hx
      have hq : 0 < q := norm_pos_iff.mpr hy
      have hs : ‖s‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hr)]
      have ht : ‖t‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hq)]
      have hx_eq : x = r • s := by
        simp [s, smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]
      have hy_eq : y = q • t := by
        simp [t, smul_smul, mul_inv_cancel₀ (ne_of_gt hq)]
      have hρx : ρ x = r • Φ s := by simp [ρ, hx, r, s]
      have hρy : ρ y = q • Φ t := by simp [ρ, hy, q, t]
      obtain ⟨hlo, hhi⟩ := sphere_biLipschitz hε hw1 hw2 hs ht
      rw [dist_eq_norm, dist_eq_norm]
      have hsq_xy : ‖x - y‖ ^ 2 = (r - q) ^ 2 + r * q * ‖s - t‖ ^ 2 := by
        conv_lhs => rw [hx_eq, hy_eq]
        exact norm_sub_sq_polar hs ht
      have hsq_ρ : ‖ρ x - ρ y‖ ^ 2 = (r - q) ^ 2 + r * q * ‖Φ s - Φ t‖ ^ 2 := by
        rw [hρx, hρy]
        exact norm_sub_sq_polar (hΦ_unit s hs) (hΦ_unit t ht)
      have h1e_ge : (1 : ℝ) ≤ (1 + ε) ^ 2 := by nlinarith
      constructor
      · have hsq_le : ‖x - y‖ ^ 2 ≤ ((1 + ε) * ‖ρ x - ρ y‖) ^ 2 := by
          rw [mul_pow, hsq_xy, hsq_ρ]
          have hst_sq : ‖s - t‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖Φ s - Φ t‖ ^ 2 := by
            nlinarith [norm_nonneg (s - t), norm_nonneg (Φ s - Φ t)]
          nlinarith [sq_nonneg (r - q), mul_pos hr hq]
        have hnn1 : 0 ≤ (1 + ε) * ‖ρ x - ρ y‖ := by positivity
        have hnn2 : 0 ≤ (1 + ε) * ‖x - y‖ := by positivity
        nlinarith [norm_nonneg (x - y), norm_nonneg (ρ x - ρ y)]
      · have hsq_le : ‖ρ x - ρ y‖ ^ 2 ≤ ((1 + ε) * ‖x - y‖) ^ 2 := by
          rw [mul_pow, hsq_xy, hsq_ρ]
          have hst_sq : ‖Φ s - Φ t‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖s - t‖ ^ 2 := by
            nlinarith [norm_nonneg (s - t), norm_nonneg (Φ s - Φ t)]
          nlinarith [sq_nonneg (r - q), mul_pos hr hq]
        have hnn1 : 0 ≤ (1 + ε) * ‖ρ x - ρ y‖ := by positivity
        have hnn2 : 0 ≤ (1 + ε) * ‖x - y‖ := by positivity
        nlinarith [norm_nonneg (x - y), norm_nonneg (ρ x - ρ y)]

/-- `ρ 0` lies in the convex hull of `ρ '' neighbors V 0`. -/
lemma deform_mem_convexHull (V : Finset Point) (w : Point) (hw : ‖w‖ < 1)
    (hwK : w ∈ convexHull ℝ (((V.filter (· ∈ neighbors V 0)).image (fun u => ‖u‖⁻¹ • u) : Finset Point) : Set Point)) :
    let Φ : Point → Point := fun s => ‖s - w‖⁻¹ • (s - w)
    let ρ : Point → Point := fun x => if x = 0 then 0 else ‖x‖ • Φ (‖x‖⁻¹ • x)
    ρ 0 ∈ convexHull ℝ (ρ '' neighbors V 0) := by
  intro Φ ρ
  let N := V.filter (· ∈ neighbors V 0)
  let U := N.image (fun u => ‖u‖⁻¹ • u)
  rw [Finset.convexHull_eq] at hwK
  obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hwK
  rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hα_cm
  have hpre : ∀ p ∈ U, ∃ u ∈ N, ‖u‖⁻¹ • u = p := by
    intro p hp; exact Finset.mem_image.mp hp
  choose g hgN hgu using hpre
  let G : Point → Point := fun p => if hp : p ∈ U then g p hp else 0
  have hGN : ∀ p ∈ U, G p ∈ N := fun p hp => by simp [G, hp, hgN p hp]
  have hGu : ∀ p ∈ U, ‖G p‖⁻¹ • G p = p := fun p hp => by simp [G, hp, hgu p hp]
  have hG_nb : ∀ p ∈ U, G p ∈ neighbors V 0 := fun p hp => (Finset.mem_filter.mp (hGN p hp)).2
  have hG_ne0 : ∀ p ∈ U, G p ≠ 0 := fun p hp => (hG_nb p hp).2.1
  have hU_unit : ∀ p ∈ U, ‖p‖ = 1 := by
    intro p hp
    rw [← hGu p hp, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hG_ne0 p hp))]
  have hpw_pos : ∀ p ∈ U, 0 < ‖p - w‖ := by
    intro p hp
    have := abs_norm_sub_norm_le p w
    rw [hU_unit p hp] at this
    linarith [(abs_le.mp this).1, (abs_le.mp this).2]
  let β : Point → ℝ := fun p => α p * ‖p - w‖ / ‖G p‖
  have hβ_nn : ∀ p ∈ U, 0 ≤ β p := by
    intro p hp
    exact div_nonneg (mul_nonneg (hα_nn p hp) (norm_nonneg _)) (norm_nonneg _)
  have hβ_sum_pos : 0 < ∑ p ∈ U, β p := by
    have hex : ∃ p ∈ U, 0 < α p := by
      by_contra hall
      push Not at hall
      have h0 : ∑ p ∈ U, α p = 0 :=
        Finset.sum_eq_zero (fun p hp => le_antisymm (hall p hp) (hα_nn p hp))
      linarith
    obtain ⟨p₀, hp₀, hα₀⟩ := hex
    exact Finset.sum_pos' hβ_nn ⟨p₀, hp₀,
      div_pos (mul_pos hα₀ (hpw_pos p₀ hp₀)) (norm_pos_iff.mpr (hG_ne0 p₀ hp₀))⟩
  have hterm : ∀ p ∈ U, β p • ρ (G p) = α p • (p - w) := by
    intro p hp
    have hG0 := hG_ne0 p hp
    have hGn : ‖G p‖ ≠ 0 := norm_ne_zero_iff.mpr hG0
    have hpw : ‖p - w‖ ≠ 0 := ne_of_gt (hpw_pos p hp)
    simp only [ρ, hG0, ↓reduceIte, Φ, hGu p hp, β]
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hGn, hpw]
  have hsum_zero : ∑ p ∈ U, β p • ρ (G p) = 0 := by
    calc ∑ p ∈ U, β p • ρ (G p)
        = ∑ p ∈ U, α p • (p - w) := Finset.sum_congr rfl hterm
      _ = ∑ p ∈ U, (α p • p - α p • w) := Finset.sum_congr rfl (fun p _ => smul_sub _ _ _)
      _ = (∑ p ∈ U, α p • p) - (∑ p ∈ U, α p • w) := Finset.sum_sub_distrib _ _
      _ = w - (∑ p ∈ U, α p) • w := by
            rw [← Finset.sum_smul]
            have h1 : ∑ p ∈ U, α p • p = w := by simpa using hα_cm
            rw [h1]
      _ = 0 := by rw [hα_sum, one_smul, sub_self]
  have hcm_mem := Finset.centerMass_mem_convexHull (s := ρ '' neighbors V 0) U hβ_nn hβ_sum_pos
    (z := fun p => ρ (G p)) (fun p hp => ⟨G p, hG_nb p hp, rfl⟩)
  have hcm_eq : U.centerMass β (fun p => ρ (G p)) = ρ 0 := by
    rw [Finset.centerMass, hsum_zero, smul_zero]
    simp [ρ]
  rwa [hcm_eq] at hcm_mem

/-- The theorem specialized to `v = 0`. -/
lemma main_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Finset Point), (interior (convexHull ℝ (V : Set Point))).Nonempty →
        (∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset Point) : Set Point)) →
        (0 : Point) ∈ V → angularDefect V 0 ≤ δ →
          ∃ ρ : Point → Point,
            (∀ x y, dist x y ≤ (1 + ε) * dist (ρ x) (ρ y) ∧
              dist (ρ x) (ρ y) ≤ (1 + ε) * dist x y) ∧
            ρ 0 ∈ convexHull ℝ (ρ '' neighbors V 0) := by
  let c : ℝ := min (ε / (3 * (1 + ε))) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let δ : ℝ := (Real.pi / 2) * c ^ 3
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun V h_int h_ext h0V h_def => ?_⟩
  obtain ⟨w, hwK, hw_vol⟩ := exists_small_unit_hull_point V h_int h_ext h0V h_def
  have hwn_le_c : ‖w‖ ≤ c := by
    have hcube : ‖w‖ ^ 3 ≤ c ^ 3 := by
      have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
      exact le_of_mul_le_mul_left hw_vol hpi2
    by_contra hlt
    push Not at hlt
    have : c ^ 3 < ‖w‖ ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hc_pos) (by norm_num)
    linarith
  have hw1 : ‖w‖ ≤ 1 / 4 := le_trans hwn_le_c (min_le_right _ _)
  have hw2 : 3 * ‖w‖ * (1 + ε) ≤ ε := by
    have hle : ‖w‖ ≤ ε / (3 * (1 + ε)) := le_trans hwn_le_c (min_le_left _ _)
    have hden : 0 < 3 * (1 + ε) := by linarith
    have := (le_div_iff₀ hden).mp hle
    linarith
  let Φ : Point → Point := fun s => ‖s - w‖⁻¹ • (s - w)
  let ρ : Point → Point := fun x => if x = 0 then 0 else ‖x‖ • Φ (‖x‖⁻¹ • x)
  exact ⟨ρ, deform_biLipschitz hε hw1 hw2, deform_mem_convexHull V w (by linarith) hwK⟩

/-- Translation helper: shifting `V` by `-v` commutes with `convexHull`. -/
lemma convexHull_image_sub (S : Set Point) (v : Point) :
    convexHull ℝ ((fun x : Point => x - v) '' S) = (fun x : Point => x - v) '' convexHull ℝ S := by
  let f : Point →ᵃ[ℝ] Point := AffineEquiv.constVAdd ℝ Point (-v)
  have hf : ∀ x : Point, f x = x - v := fun x => by
    simp [f, AffineEquiv.constVAdd_apply, vadd_eq_add, sub_eq_add_neg, add_comm]
  have h := AffineMap.image_convexHull f S
  have hfun : (f : Point → Point) = fun x => x - v := funext hf
  simpa [hfun] using h.symm

end OMA.P352741

theorem OMA.solution : type_of% @OMA.S_mo_352741.main := by
  open OMA.S_mo_352741 OMA.P352741 in
  intro ε hε
  obtain ⟨δ, hδ, hmain0⟩ := main_zero ε hε
  refine ⟨δ, hδ, fun V h_int h_ext v hv h_def => ?_⟩
  let T : Point → Point := fun x => x - v
  have hT_inj : Function.Injective T := fun x y h => sub_left_inj.mp h
  let V' : Finset Point := V.image T
  have h0V' : (0 : Point) ∈ V' := Finset.mem_image.mpr ⟨v, hv, sub_self v⟩
  have hV'_coe : (V' : Set Point) = T '' (V : Set Point) := by simp [V']
  have h_int' : (interior (convexHull ℝ (V' : Set Point))).Nonempty := by
    rw [hV'_coe, convexHull_image_sub]
    let e : Point ≃ₜ Point := Homeomorph.addRight (-v)
    have he : (e : Point → Point) = (fun x => x - v) := funext fun x => by simp [e, sub_eq_add_neg]
    rw [← he, ← e.image_interior]
    exact h_int.image e
  have h_ext' : ∀ w' ∈ V', w' ∉ convexHull ℝ ((V'.erase w' : Finset Point) : Set Point) := by
    intro w' hw' hmem
    obtain ⟨w, hwV, rfl⟩ := Finset.mem_image.mp hw'
    have herase : V'.erase (T w) = (V.erase w).image T := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_image, V']
      constructor
      · rintro ⟨hne, u, huV, rfl⟩
        exact ⟨u, ⟨fun h => hne (by rw [h]), huV⟩, rfl⟩
      · rintro ⟨u, ⟨hne, huV⟩, rfl⟩
        exact ⟨fun h => hne (hT_inj h), u, huV, rfl⟩
    rw [herase, Finset.coe_image, convexHull_image_sub] at hmem
    obtain ⟨z, hz, hTz⟩ := hmem
    rw [hT_inj hTz] at hz
    exact h_ext w hwV hz
  have h_def' : angularDefect V' 0 ≤ δ := by
    have heq : angularDefect V' 0 = angularDefect V v := by
      unfold angularDefect
      congr 3
      ext a
      simp only [Set.mem_ofPred_eq, sub_zero, V', Finset.mem_image]
      constructor
      · intro ⟨ha, h⟩
        refine ⟨ha, fun w hw => h (T w) ⟨w, hw, rfl⟩⟩
      · rintro ⟨ha, h⟩
        refine ⟨ha, ?_⟩
        rintro w' ⟨w, hw, rfl⟩
        exact h w hw
    rwa [heq]
  obtain ⟨ρ₀, hρ₀_dist, hρ₀_hull⟩ := hmain0 V' h_int' h_ext' h0V' h_def'
  refine ⟨fun x => ρ₀ (T x), ?_, ?_⟩
  · intro x y
    have hd : dist (T x) (T y) = dist x y := by simp [T, dist_eq_norm]
    simpa [hd] using hρ₀_dist (T x) (T y)
  · have hnb_sub : neighbors V' 0 ⊆ T '' neighbors V v := by
      intro u' hu'
      obtain ⟨hu'V', hu'0, a, ha0, hle, hiff⟩ := hu'
      obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hu'V'
      refine ⟨u, ⟨huV, fun huv => hu'0 (by simp [T, huv]), a, ha0, ?_, ?_⟩, rfl⟩
      · intro w hw
        have := hle (T w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        rw [inner_zero_right, inner_sub_right] at this
        linarith
      · intro w hw
        have := hiff (T w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        rw [inner_zero_right, inner_sub_right, sub_eq_zero] at this
        rw [this]
        simp [T, sub_eq_zero]
    have himg : ρ₀ '' neighbors V' 0 ⊆ (fun x => ρ₀ (T x)) '' neighbors V v := by
      rintro y ⟨u', hu', rfl⟩
      obtain ⟨u, hu, rfl⟩ := hnb_sub hu'
      exact ⟨u, hu, rfl⟩
    have h0_eq : T v = 0 := sub_self v
    dsimp only
    rw [h0_eq]
    exact convexHull_mono himg hρ₀_hull
