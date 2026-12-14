import OMAStatements.S_mo_513706
import Mathlib

open Metric Set Filter Topology

theorem mo513706_key {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [IsUltrametricDist 𝕜] [CharZero 𝕜] (f : 𝕜 → 𝕜)
    (hf : AnalyticAt 𝕜 f 0) (h0 : f 0 = 0) (ha : deriv f 0 ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ c : 𝕜, c ≠ 0 ∧ ‖c‖ < r ∧ ∃ g : 𝕜 → 𝕜,
      Set.BijOn f (closedBall 0 ‖c‖) (closedBall 0 ‖deriv f 0 * c‖) ∧
      AnalyticOnNhd 𝕜 f (closedBall 0 ‖c‖) ∧
      AnalyticOnNhd 𝕜 g (closedBall 0 ‖deriv f 0 * c‖) ∧
      Set.InvOn g f (closedBall 0 ‖c‖) (closedBall 0 ‖deriv f 0 * c‖) := by
  set a := deriv f 0 with ha_def
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hs : HasStrictDerivAt f a 0 := hf.hasStrictDerivAt
  have hlo := hs.isLittleO.def (c := ‖a‖ / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.eventually_nhds_iff.1 hlo
  have hev : ∀ᶠ x in 𝓝 (0:𝕜), AnalyticAt 𝕜 f x ∧ deriv f x ≠ 0 :=
    hf.eventually_analyticAt.and (hf.deriv.continuousAt.eventually_ne ha)
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨c, hc0, hcr⟩ := NormedField.exists_norm_lt 𝕜
    (show 0 < min r (min δ₁ δ₂) by positivity)
  have hcne : c ≠ 0 := norm_pos_iff.1 hc0
  set ε := ‖c‖ with hε
  have hεr : ε < r := lt_of_lt_of_le hcr (min_le_left _ _)
  have hε1 : ε < δ₁ := lt_of_lt_of_le hcr ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε < δ₂ := lt_of_lt_of_le hcr ((min_le_right _ _).trans (min_le_right _ _))
  have K : ∀ z ∈ closedBall (0:𝕜) ε, ∀ w ∈ closedBall (0:𝕜) ε,
      ‖f z - f w - a * (z - w)‖ ≤ ‖a‖ / 2 * ‖z - w‖ := by
    intro z hz w hw
    have := H₁ (y := (z, w)) (by
      rw [Prod.dist_eq]; simp only [mem_closedBall, dist_zero_right] at hz hw ⊢
      exact max_lt (by simpa using hz.trans_lt hε1) (by simpa using hw.trans_lt hε1))
    simpa [mul_comm] using this
  have E : ∀ z ∈ closedBall (0:𝕜) ε, ∀ w ∈ closedBall (0:𝕜) ε,
      ‖f z - f w‖ = ‖a‖ * ‖z - w‖ := by
    intro z hz w hw
    rcases eq_or_ne z w with rfl | hzw
    · simp
    have hlt : ‖f z - f w - a * (z - w)‖ < ‖a * (z - w)‖ := by
      rw [norm_mul]
      have : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
      nlinarith [K z hz w hw]
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le, norm_mul] at this
    exact this
  have hB' : closedBall (0:𝕜) ‖a * c‖ = closedBall 0 (‖a‖ * ε) := by rw [norm_mul]
  have hmaps : MapsTo f (closedBall 0 ε) (closedBall 0 ‖a * c‖) := by
    intro z hz
    have := E z hz 0 (by simp [hε])
    rw [hB']
    simp only [h0, sub_zero, mem_closedBall, dist_zero_right] at this hz ⊢
    rw [this]; exact mul_le_mul_of_nonneg_left hz hapos.le
  have hinj : InjOn f (closedBall 0 ε) := by
    intro z hz w hw hzw
    have := E z hz w hw
    rw [hzw, sub_self, norm_zero] at this
    have : ‖z - w‖ = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h hapos.ne'
      · exact h
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hsurj : SurjOn f (closedBall 0 ε) (closedBall 0 ‖a * c‖) := by
    intro y hy
    rw [hB', mem_closedBall, dist_zero_right] at hy
    set T : 𝕜 → 𝕜 := fun z => z - a⁻¹ * (f z - y) with hT
    have hTeq : ∀ z, T z = a⁻¹ * ((a * z - f z) + y) := by
      intro z; simp only [hT]; field_simp; ring
    have hTmaps : MapsTo T (closedBall 0 ε) (closedBall 0 ε) := by
      intro z hz
      have hz' := hz
      simp only [mem_closedBall, dist_zero_right] at hz ⊢
      have k := K z hz' 0 (by simp [hε])
      simp only [h0, sub_zero] at k
      have k2 : ‖a * z - f z‖ ≤ ‖a‖ * ε := by
        rw [← norm_neg, neg_sub]
        nlinarith [norm_nonneg z]
      have k3 : ‖(a * z - f z) + y‖ ≤ ‖a‖ * ε :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le k2 hy)
      rw [hTeq, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ hapos]; exact k3
    have hlip : ∀ z ∈ closedBall (0:𝕜) ε, ∀ w ∈ closedBall (0:𝕜) ε,
        ‖T z - T w‖ ≤ 1 / 2 * ‖z - w‖ := by
      intro z hz w hw
      have : T z - T w = a⁻¹ * -(f z - f w - a * (z - w)) := by
        simp only [hT]; field_simp; ring
      rw [this, norm_mul, norm_neg, norm_inv, inv_mul_le_iff₀ hapos]
      have := K z hz w hw
      linarith
    have hcon : ContractingWith (1 / 2) (hTmaps.restrict T _ _) := by
      refine ⟨by norm_num, ?_⟩
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
      simpa using hlip x x.2 y y.2
    obtain ⟨x, hx, hfx, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      hTmaps hcon (x := 0) (by simp [hε]) (edist_ne_top _ _)
    refine ⟨x, hx, ?_⟩
    have : a⁻¹ * (f x - y) = 0 := by
      have := hfx.eq; simp only [hT] at this; linear_combination -this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (inv_eq_zero.1 h) ha
    · exact sub_eq_zero.1 h
  have hbij : BijOn f (closedBall 0 ε) (closedBall 0 ‖a * c‖) := ⟨hmaps, hinj, hsurj⟩
  have hinv := hbij.invOn_invFunOn
  have hAf : AnalyticOnNhd 𝕜 f (closedBall 0 ε) := fun x hx =>
    (H₂ (lt_of_le_of_lt (mem_closedBall.1 hx) hε2)).1
  refine ⟨c, hcne, hεr, Function.invFunOn f (closedBall 0 ε), hbij, hAf, ?_, hinv⟩
  intro y hy
  have hxB : Function.invFunOn f (closedBall 0 ε) y ∈ closedBall (0:𝕜) ε :=
    hsurj.mapsTo_invFunOn hy
  set x := Function.invFunOn f (closedBall 0 ε) y with hxdef
  have hfx : f x = y := hinv.2 hy
  obtain ⟨hAx, hdx⟩ := H₂ (lt_of_le_of_lt (mem_closedBall.1 hxB) hε2)
  have hL := hAx.analyticAt_localInverse hdx
  have hopen : IsOpen (closedBall (0:𝕜) ε) := IsUltrametricDist.isOpen_closedBall _ hc0.ne'
  have hleft : ∀ᶠ z in 𝓝 x, Function.invFunOn f (closedBall 0 ε) (f z) = z :=
    Filter.mem_of_superset (hopen.mem_nhds hxB) fun z hz => hinv.1 hz
  have hu := (hAx.hasStrictDerivAt.hasStrictFDerivAt_equiv hdx).localInverse_unique hleft
  rw [← hfx]
  exact hL.congr (Filter.EventuallyEq.symm hu)

theorem OMA.solution : type_of% @OMA.S_mo_513706.main :=
  fun _ _ f hf h0 ha r hr => mo513706_key f hf h0 ha r hr
