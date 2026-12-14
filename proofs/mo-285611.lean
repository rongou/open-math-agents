import OMAStatements.S_mo_285611
import Mathlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : ∀ (x y : E) (r s : ℝ), 0 < r → 0 < s → (Metric.ball x r ∩ Metric.ball y s = ∅ ∨
    ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball x r ∩ Metric.ball y s = Metric.ball z t))

include P in
lemma fin (a q : E) (ha : ‖a‖ = 1) (hq : ‖q‖ = 1) (h1 : ‖a + q‖ < 2) (h2 : ‖a - q‖ < 2) : False := by
  have m : ∀ w, w ∈ Metric.ball 0 2 ∩ Metric.ball (a + a) 2 ↔ ‖w‖ < 2 ∧ ‖w - (a + a)‖ < 2 := by
    simp [dist_eq_norm]
  have p1 := (m (a + q)).2 ⟨h1, by rwa [show a + q - (a + a) = -(a - q) by abel, norm_neg]⟩
  have p2 := (m (a - q)).2 ⟨h2, by rwa [show a - q - (a + a) = -(a + q) by abel, norm_neg]⟩
  rcases P 0 (a + a) 2 2 two_pos two_pos with h | ⟨z, t, -, h⟩
  · simp [h] at p1
  rw [h, Metric.mem_ball, dist_eq_norm] at p1 p2
  have := norm_sub_le (a + q - z) (a - q - z)
  rw [show a + q - z - (a - q - z) = (2 : ℝ) • q by module, norm_smul, hq] at this
  have r1 := ((m (z + a)).1 (by rw [h]; simp [ha]; norm_num at this; linarith)).1
  have r2 := ((m (z - a)).1 (by rw [h]; simp [ha]; norm_num at this; linarith)).2
  have := norm_sub_le (z + a) (z - a - (a + a))
  rw [show z + a - (z - a - (a + a)) = (4 : ℝ) • a by module, norm_smul, ha] at this
  norm_num at this; linarith

include P in
lemma aux (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : u ≠ w) (h : 2 ≤ ‖u + w‖) : False := by
  have k : ∀ c : ℝ, ‖c • (u - w)‖ = 1 → ‖(2 : ℝ)⁻¹ • (u + w) + c • (u - w)‖ < 2 := fun c hc => by
    by_contra! h'
    obtain ⟨g, hg, e⟩ := exists_dual_vector'' ℝ ((2 : ℝ)⁻¹ • (u + w) + c • (u - w))
    have b := fun z => (le_abs_self (g z)).trans (g.le_of_opNorm_le hg z)
    have := b u; have := b w; have := b (c • (u - w))
    simp [hu, hw, hc] at *
    simp [show g u = g w by linarith] at e
    linarith
  have := norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 huw)
  exact fin P _ _ (by rw [norm_smul]; norm_num; linarith [norm_add_le u w]) this (k _ this)
    (by simpa [← sub_eq_add_neg] using k (-‖u - w‖⁻¹) (by rwa [neg_smul, norm_neg]))

theorem OMA.solution : type_of% @OMA.S_mo_285611.main := by
  intro E _ _
  constructor
  · intro P
    refine rank_le_one_iff.2 (by_contra fun H => ?_)
    push Not at H
    obtain ⟨u, hu⟩ := H 0
    have hu0 : u ≠ 0 := by simpa [eq_comm] using hu 0
    obtain ⟨v, hv⟩ := H (‖u‖⁻¹ • u)
    have hv0 : v ≠ 0 := by simpa [eq_comm] using hv 0
    have hne : ∀ r : ℝ, r • (‖u‖⁻¹ • u) ≠ ‖v‖⁻¹ • v := fun r h =>
      hv (‖v‖ * r) (by rw [mul_smul, h, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)])
    have U : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, hu0]
    have V : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, hv0]
    by_cases c1 : 2 ≤ ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖
    · exact aux P _ _ U V (by simpa using hne 1) c1
    by_cases c2 : 2 ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
    · exact aux P _ (-(‖v‖⁻¹ • v)) U (by rwa [norm_neg]) (fun h => hne (-1) (by simp [h]))
        (by rwa [← sub_eq_add_neg])
    exact fin P _ _ U V (by linarith) (by linarith)
  · intro h x y r s hr hs
    obtain ⟨v, hv⟩ := rank_le_one_iff.1 h
    rcases eq_or_ne v 0 with rfl | h0
    · have : Subsingleton E := ⟨fun a b => by
        obtain ⟨_, rfl⟩ := hv a; obtain ⟨_, rfl⟩ := hv b; simp⟩
      exact .inr ⟨x, r, hr, by ext w; simp [Subsingleton.elim w x, Subsingleton.elim y x, hr, hs]⟩
    let φ := LinearIsometryEquiv.ofSurjective (⟨LinearMap.toSpanSingleton ℝ E (‖v‖⁻¹ • v),
      fun c => by simp [norm_smul, h0]⟩ : ℝ →ₗᵢ[ℝ] E) fun w => by
        obtain ⟨c, rfl⟩ := hv w; exact ⟨c * ‖v‖, by simp [smul_smul, h0]⟩
    obtain ⟨a, rfl⟩ := φ.surjective x
    obtain ⟨b, rfl⟩ := φ.surjective y
    rw [← φ.image_ball, ← φ.image_ball, ← Set.image_inter φ.injective, Real.ball_eq_Ioo,
      Real.ball_eq_Ioo, Set.Ioo_inter_Ioo]
    by_cases H : (a - r) ⊔ (b - s) < (a + r) ⊓ (b + s)
    · refine .inr ⟨_, _, ?_, by rw [Real.Ioo_eq_ball, φ.image_ball]⟩; linarith
    · simp [H]
