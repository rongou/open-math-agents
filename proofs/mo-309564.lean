import OMAStatements.S_mo_309564
import Mathlib

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace OMA.Aux309564

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

section
variable (μ : Measure G) [μ.IsHaarMeasure]

noncomputable def lam (k : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun g : G => k⁻¹ * g)
    (measurePreserving_mul_left μ k⁻¹)).toContinuousLinearMap

theorem lam_apply (k : G) (f : Lp ℂ 2 μ) : lam μ k f =
    Lp.compMeasurePreserving (fun g : G => k⁻¹ * g) (measurePreserving_mul_left μ k⁻¹) f := rfl

theorem lam_coeFn (k : G) (f : Lp ℂ 2 μ) :
    (lam μ k f : G → ℂ) =ᵐ[μ] fun g => f (k⁻¹ * g) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem lam_mul (a b : G) (f : Lp ℂ 2 μ) : lam μ a (lam μ b f) = lam μ (a * b) f := by
  apply Lp.ext
  have h1 := lam_coeFn μ a (lam μ b f)
  have h2 := (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp (lam_coeFn μ b f)
  have h3 := lam_coeFn μ (a * b) f
  filter_upwards [h1, h2, h3] with g e1 e2 e3
  simp only [Function.comp] at e2
  rw [e1, e2, e3, mul_inv_rev, mul_assoc]

theorem lam_one (f : Lp ℂ 2 μ) : lam μ 1 f = f := by
  apply Lp.ext
  filter_upwards [lam_coeFn μ 1 f] with g e
  simp [e]

theorem lam_inner (k : G) (a b : Lp ℂ 2 μ) : ⟪lam μ k a, lam μ k b⟫_ℂ = ⟪a, b⟫_ℂ := by
  exact LinearIsometry.inner_map_map _ a b

theorem lam_norm (k : G) (a : Lp ℂ 2 μ) : ‖lam μ k a‖ = ‖a‖ := by
  exact LinearIsometry.norm_map _ a

noncomputable def mulL (k : G) : C(G, G) := ⟨fun g => k * g, by fun_prop⟩

theorem lam_cont (f : Lp ℂ 2 μ) : Continuous fun k => lam μ k f := by
  have hg : Continuous (fun k : G => (mulL k⁻¹ : C(G, G))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [mulL, ContinuousMap.coe_mk]
    fun_prop
  exact continuous_const.compMeasurePreservingLp hg (fun k => measurePreserving_mul_left μ k⁻¹)
    (by simp : (2 : ENNReal) ≠ ⊤)

theorem lam_toLp (k : G) (u : C(G, ℂ)) :
    lam μ k (ContinuousMap.toLp 2 μ ℂ u) = ContinuousMap.toLp 2 μ ℂ (u.comp (mulL k⁻¹)) := by
  apply Lp.ext
  have h1 := lam_coeFn μ k (ContinuousMap.toLp 2 μ ℂ u)
  have h2 := (measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u)
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (u.comp (mulL k⁻¹))
  filter_upwards [h1, h2, h3] with g e1 e2 e3
  simp only [Function.comp] at e2
  rw [e1, e2, e3]
  rfl

theorem toLp_inner_left (u : C(G, ℂ)) (f : Lp ℂ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℂ u, f⟫_ℂ = ∫ g, conj (u g) * f g ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u] with g e
  rw [e, RCLike.inner_apply, mul_comm]

theorem toLp_inner_right (u : C(G, ℂ)) (f : Lp ℂ 2 μ) :
    ⟪f, ContinuousMap.toLp 2 μ ℂ u⟫_ℂ = ∫ g, conj (f g) * u g ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u] with g e
  rw [e, RCLike.inner_apply, mul_comm]

theorem Lp_integrable (f : Lp ℂ 2 μ) : Integrable (fun g => f g) μ := by
  exact (Lp.memLp f).integrable (by norm_num)

theorem toLp_eq_zero {u : C(G, ℂ)} (h : ContinuousMap.toLp 2 μ ℂ u = 0) (x : G) : u x = 0 := by
  have := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ (h.trans (map_zero _).symm)
  simp [this]

theorem exists_dense : ∃ ψ : ℕ → Lp ℂ 2 μ, DenseRange ψ := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq C(G, ℂ)
  exact ⟨fun n => ContinuousMap.toLp 2 μ ℂ (u n),
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)).comp hu
      (ContinuousLinearMap.continuous _)⟩

/-- interchange of a geometrically dominated series and the integral -/
theorem tsum_int {F : ℕ → G → ℂ} (B : G → ℝ) (hB : Integrable B μ) (hF : ∀ n, Integrable (F n) μ)
    (hb : ∀ n g, ‖F n g‖ ≤ (1 / 2 : ℝ) ^ n * B g) :
    ∫ g, ∑' n, F n g ∂μ = ∑' n, ∫ g, F n g ∂μ := by
  have hsum : Summable fun n => ∫ g, ‖F n g‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun g => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_right (∫ g, B g ∂μ))
    calc ∫ g, ‖F n g‖ ∂μ ≤ ∫ g, (1 / 2 : ℝ) ^ n * B g ∂μ :=
          integral_mono (hF n).norm (hB.const_mul _) (fun g => hb n g)
      _ = (1 / 2 : ℝ) ^ n * ∫ g, B g ∂μ := integral_const_mul _ _
  exact (integral_tsum_of_summable_integral_norm hF hsum).symm

theorem Fop_integrable (f ψ : Lp ℂ 2 μ) : Integrable (fun g => f g • lam μ g ψ) μ := by
  refine Integrable.mono' ((Lp_integrable μ f).norm.mul_const ‖ψ‖) ?_ ?_
  · exact (Lp.aestronglyMeasurable f).smul (lam_cont μ ψ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun g => by rw [norm_smul, lam_norm]

/-- the operator `ψ ↦ ∫ f(g) λ(g) ψ dg` -/
noncomputable def Fop (f : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ g, f g • lam μ g ψ ∂μ
      map_add' := fun a b => by
        simp only [map_add, smul_add]
        exact integral_add (Fop_integrable μ f a) (Fop_integrable μ f b)
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply]
        rw [← integral_smul]
        congr 1
        ext1 g
        rw [smul_comm] }
    (∫ g, ‖f g‖ ∂μ) (fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ g, f g • lam μ g ψ ∂μ‖ ≤ ∫ g, ‖f g‖ * ‖ψ‖ ∂μ :=
            norm_integral_le_of_norm_le ((Lp_integrable μ f).norm.mul_const _)
              (Filter.Eventually.of_forall fun g => by rw [norm_smul, lam_norm])
        _ = (∫ g, ‖f g‖ ∂μ) * ‖ψ‖ := integral_mul_const _ _)

theorem Fop_apply (f ψ : Lp ℂ 2 μ) : Fop μ f ψ = ∫ g, f g • lam μ g ψ ∂μ := by
  rfl

theorem Fop_norm (f ψ : Lp ℂ 2 μ) : ‖Fop μ f ψ‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖ψ‖ := by
  exact (Fop μ f).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (integral_nonneg fun g => norm_nonneg _) _) ψ

theorem Fop_inner (f ψ b : Lp ℂ 2 μ) :
    ⟪Fop μ f ψ, b⟫_ℂ = ∫ h, conj (f h) * ⟪lam μ h ψ, b⟫_ℂ ∂μ := by
  rw [Fop_apply, ← inner_conj_symm, ← integral_inner (Fop_integrable μ f ψ) b, ← integral_conj]
  congr 1
  ext1 h
  rw [inner_smul_right, map_mul, inner_conj_symm]

/-- Fubini step -/
theorem Fop_zero_inner {f : Lp ℂ 2 μ} (hF : Fop μ f = 0) (χ : C(G, ℂ)) :
    ⟪ContinuousMap.toLp 2 μ ℂ χ, f⟫_ℂ = 0 := by
  let χ' : C(G, ℂ) := ⟨fun u => conj (χ u⁻¹),
    Complex.continuous_conj.comp (χ.continuous.comp continuous_inv)⟩
  let Φ : C(G, ℂ) := ⟨fun t => ⟪lam μ t (ContinuousMap.toLp 2 μ ℂ χ), f⟫_ℂ,
    (lam_cont μ _).inner continuous_const⟩
  have hΦ : ∀ t, Φ t = ∫ g, conj (χ (t⁻¹ * g)) * f g ∂μ := by
    intro t
    change ⟪lam μ t (ContinuousMap.toLp 2 μ ℂ χ), f⟫_ℂ = _
    rw [lam_toLp, toLp_inner_left]
    rfl
  have key : ∀ a : Lp ℂ 2 μ, ⟪a, ContinuousMap.toLp 2 μ ℂ Φ⟫_ℂ = 0 := by
    intro a
    have h0 : ⟪a, Fop μ f (ContinuousMap.toLp 2 μ ℂ χ')⟫_ℂ = 0 := by
      rw [hF]; simp
    rw [Fop_apply, ← integral_inner (Fop_integrable μ f _)] at h0
    have e1 : ∀ g, ⟪a, f g • lam μ g (ContinuousMap.toLp 2 μ ℂ χ')⟫_ℂ =
        ∫ t, f g * (conj (a t) * conj (χ (t⁻¹ * g))) ∂μ := by
      intro g
      rw [inner_smul_right, lam_toLp, toLp_inner_right, ← integral_const_mul]
      congr 1
      ext1 t
      simp [χ', mulL, mul_inv_rev]
    simp_rw [e1] at h0
    have hint : Integrable (Function.uncurry fun g t =>
        f g * (conj (a t) * conj (χ (t⁻¹ * g)))) (μ.prod μ) := by
      have hac : Integrable (fun t => conj (a t)) μ := by
        have := (Complex.conjCLE.toContinuousLinearMap).integrable_comp (Lp_integrable μ a)
        simpa using this
      have h1 : Integrable (fun z : G × G => f z.1 * conj (a z.2)) (μ.prod μ) :=
        (Lp_integrable μ f).mul_prod hac
      have hc : Continuous (fun z : G × G => conj (χ (z.2⁻¹ * z.1))) :=
        Complex.continuous_conj.comp (χ.continuous.comp (by fun_prop))
      have h2 := h1.bdd_mul (c := ‖χ‖) hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Complex.norm_conj]; exact χ.norm_coe_le_norm _)
      refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry]
      ring
    rw [integral_integral_swap hint] at h0
    rw [toLp_inner_right, ← h0]
    congr 1
    ext1 t
    rw [hΦ, ← integral_const_mul]
    congr 1
    ext1 g
    ring
  have hz : ContinuousMap.toLp 2 μ ℂ Φ = 0 := inner_self_eq_zero.mp (key _)
  have h1 := toLp_eq_zero μ hz 1
  change ⟪lam μ 1 (ContinuousMap.toLp 2 μ ℂ χ), f⟫_ℂ = 0 at h1
  rwa [lam_one] at h1

theorem eq_zero_of_inner_toLp {f : Lp ℂ 2 μ}
    (h : ∀ χ : C(G, ℂ), ⟪ContinuousMap.toLp 2 μ ℂ χ, f⟫_ℂ = 0) : f = 0 := by
  have hd := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp : (2 : ENNReal) ≠ ⊤)
  have h2 : (fun x : Lp ℂ 2 μ => ⟪x, f⟫_ℂ) = fun _ => 0 :=
    hd.equalizer (by fun_prop) continuous_const (funext h)
  exact inner_self_eq_zero.mp (congrFun h2 f)


variable (ψ : ℕ → Lp ℂ 2 μ)

noncomputable def wt (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / (1 + ‖ψ n‖ ^ 2)

theorem wt_pos (n : ℕ) : 0 < wt μ ψ n := by
  unfold wt; positivity

theorem wt_le1 (n : ℕ) : wt μ ψ n * ‖ψ n‖ ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
  unfold wt
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

theorem wt_le2 (n : ℕ) : wt μ ψ n * ‖ψ n‖ ≤ (1 / 2 : ℝ) ^ n := by
  unfold wt
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h2 : ‖ψ n‖ ≤ 1 + ‖ψ n‖ ^ 2 := by nlinarith [sq_nonneg (‖ψ n‖ - 1)]
  nlinarith

noncomputable def vfun (y : G) : ℂ := ∑' n, (wt μ ψ n : ℂ) * ⟪lam μ y (ψ n), ψ n⟫_ℂ

theorem vfun_cont : Continuous (vfun μ ψ) := by
  refine continuous_tsum (fun n => continuous_const.mul ((lam_cont μ (ψ n)).inner continuous_const))
    summable_geometric_two (fun n y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos μ ψ n).le]
  calc wt μ ψ n * ‖⟪lam μ y (ψ n), ψ n⟫_ℂ‖ ≤ wt μ ψ n * (‖ψ n‖ * ‖ψ n‖) := by
        gcongr
        · exact (wt_pos μ ψ n).le
        · calc _ ≤ ‖lam μ y (ψ n)‖ * ‖ψ n‖ := norm_inner_le_norm _ _
            _ = _ := by rw [lam_norm]
    _ = wt μ ψ n * ‖ψ n‖ ^ 2 := by ring
    _ ≤ _ := by simpa using wt_le1 μ ψ n

noncomputable def vC : C(G, ℂ) := ⟨vfun μ ψ, vfun_cont μ ψ⟩

noncomputable def V : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (vC μ ψ)

theorem summ_inner (a : G) (b : ℕ → Lp ℂ 2 μ) (C : ℝ) (hb : ∀ n, ‖b n‖ ≤ C * ‖ψ n‖) :
    Summable fun n => (wt μ ψ n : ℂ) * ⟪lam μ a (ψ n), b n⟫_ℂ := by
  refine Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n * |C|)
    (summable_geometric_two.mul_right _) (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos μ ψ n).le]
  have hw := (wt_pos μ ψ n).le
  have h1 : ‖⟪lam μ a (ψ n), b n⟫_ℂ‖ ≤ ‖ψ n‖ * (|C| * ‖ψ n‖) := by
    calc ‖⟪lam μ a (ψ n), b n⟫_ℂ‖ ≤ ‖lam μ a (ψ n)‖ * ‖b n‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ n‖ * (|C| * ‖ψ n‖) := by
          rw [lam_norm]
          gcongr
          exact (hb n).trans (by gcongr; exact le_abs_self C)
  calc wt μ ψ n * ‖⟪lam μ a (ψ n), b n⟫_ℂ‖ ≤ wt μ ψ n * (‖ψ n‖ * (|C| * ‖ψ n‖)) :=
        mul_le_mul_of_nonneg_left h1 hw
    _ = (wt μ ψ n * ‖ψ n‖ ^ 2) * |C| := by ring
    _ ≤ (1 / 2 : ℝ) ^ n * |C| := by gcongr; exact wt_le1 μ ψ n

theorem zero_of_tsum (b : ℕ → Lp ℂ 2 μ) (C : ℝ) (hb : ∀ n, ‖b n‖ ≤ C * ‖ψ n‖)
    (h : ∑' n, (wt μ ψ n : ℂ) * ⟪b n, b n⟫_ℂ = 0) (n : ℕ) : b n = 0 := by
  have hnn : ∀ n, 0 ≤ wt μ ψ n * ‖b n‖ ^ 2 := fun n => mul_nonneg (wt_pos μ ψ n).le (sq_nonneg _)
  have hs : Summable fun n => wt μ ψ n * ‖b n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le hnn (fun n => ?_) (summable_geometric_two.mul_right (C ^ 2))
    have hw := (wt_pos μ ψ n).le
    calc wt μ ψ n * ‖b n‖ ^ 2 ≤ wt μ ψ n * (C * ‖ψ n‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) hw
      _ = (wt μ ψ n * ‖ψ n‖ ^ 2) * C ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * C ^ 2 := by gcongr; exact wt_le1 μ ψ n
  have h2 : ∑' n, wt μ ψ n * ‖b n‖ ^ 2 = 0 := by
    have : ((∑' n, wt μ ψ n * ‖b n‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_tsum, ← h]
      congr 1
      ext1 n
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
      first | exact Complex.ofReal_mul _ _ | simp
    exact_mod_cast this
  have h3 := (hasSum_zero_iff_of_nonneg hnn).mp (h2 ▸ hs.hasSum)
  have h4 : wt μ ψ n * ‖b n‖ ^ 2 = 0 := congrFun h3 n
  have h5 := (mul_eq_zero.mp h4).resolve_left (wt_pos μ ψ n).ne'
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h5)

theorem vfun_shift (j x : G) :
    vfun μ ψ (j⁻¹ * x) = ∑' n, (wt μ ψ n : ℂ) * ⟪lam μ x (ψ n), lam μ j (ψ n)⟫_ℂ := by
  unfold vfun
  congr 1
  ext1 n
  rw [← lam_inner μ j, lam_mul, mul_inv_cancel_left]

theorem linIndep (hψ : DenseRange ψ) : LinearIndependent ℂ (fun k : G => lam μ k (V μ ψ)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hcomb : ∀ u : C(G, ℂ), ∑ j ∈ s, c j • lam μ j (ContinuousMap.toLp 2 μ ℂ u) =
      ContinuousMap.toLp 2 μ ℂ (∑ j ∈ s, c j • u.comp (mulL j⁻¹)) := by
    intro u
    simp [lam_toLp, map_sum, map_smul]
  have hpt : ∀ (u : C(G, ℂ)) (x : G), ∑ j ∈ s, c j • lam μ j (ContinuousMap.toLp 2 μ ℂ u) = 0 →
      ∑ j ∈ s, c j * u (j⁻¹ * x) = 0 := by
    intro u x h
    rw [hcomb] at h
    have := toLp_eq_zero μ h x
    simpa [ContinuousMap.coe_sum, Finset.sum_apply, mulL] using this
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ∑ j ∈ s, c j • lam μ j
  have hT : ∀ φ, T φ = ∑ j ∈ s, c j • lam μ j φ := by
    intro φ
    simp [T]
  have hTb : ∀ n, ‖T (ψ n)‖ ≤ ‖T‖ * ‖ψ n‖ := fun n => T.le_opNorm _
  -- Q x = 0
  have hQ : ∀ x, ∑' n, (wt μ ψ n : ℂ) * ⟪lam μ x (ψ n), T (ψ n)⟫_ℂ = 0 := by
    intro x
    have h0 := hpt (vC μ ψ) x hsum
    rw [← h0]
    have hs : ∀ j ∈ s, HasSum (fun n => c j * ((wt μ ψ n : ℂ) * ⟪lam μ x (ψ n), lam μ j (ψ n)⟫_ℂ))
        (c j * vC μ ψ (j⁻¹ * x)) := by
      intro j _
      change HasSum _ (c j * vfun μ ψ (j⁻¹ * x))
      rw [vfun_shift]
      exact (summ_inner μ ψ x (fun n => lam μ j (ψ n)) 1
        (fun n => by rw [lam_norm, one_mul])).hasSum.mul_left (c j)
    rw [← (hasSum_sum hs).tsum_eq]
    congr 1
    ext1 n
    rw [hT, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]
    ring
  have hTT : ∑' n, (wt μ ψ n : ℂ) * ⟪T (ψ n), T (ψ n)⟫_ℂ = 0 := by
    have hs : ∀ j ∈ s, HasSum (fun n => conj (c j) * ((wt μ ψ n : ℂ) * ⟪lam μ j (ψ n), T (ψ n)⟫_ℂ))
        (conj (c j) * 0) := by
      intro j _
      rw [← hQ j]
      exact (summ_inner μ ψ j (fun n => T (ψ n)) ‖T‖ hTb).hasSum.mul_left _
    have := (hasSum_sum hs).tsum_eq
    simp only [mul_zero, Finset.sum_const_zero] at this
    rw [← this]
    congr 1
    ext1 n
    nth_rw 1 [hT (ψ n)]
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left]
    ring
  have hT0 : ∀ n, T (ψ n) = 0 := zero_of_tsum μ ψ (fun n => T (ψ n)) ‖T‖ hTb hTT
  have hTz : (T : Lp ℂ 2 μ → Lp ℂ 2 μ) = fun _ => 0 :=
    hψ.equalizer T.continuous continuous_const (funext hT0)
  -- Urysohn
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed
    (s := (((s.erase i).image fun j => j⁻¹ * i : Finset G) : Set G)) (t := {1})
    (Finset.isClosed _) isClosed_singleton
    (by
      rw [Set.disjoint_singleton_right]
      intro hm
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase] at hm
      obtain ⟨j, ⟨hji, -⟩, hj⟩ := hm
      exact hji (inv_mul_eq_one.mp hj))
  let uc : C(G, ℂ) := ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hz : ∑ j ∈ s, c j • lam μ j (ContinuousMap.toLp 2 μ ℂ uc) = 0 := by
    rw [← hT]
    exact congrFun hTz _
  have h1 := hpt uc i hz
  rw [Finset.sum_eq_single i] at h1
  · have : uc (i⁻¹ * i) = 1 := by
      simp only [uc, ContinuousMap.coe_mk, inv_mul_cancel]
      rw [hu1 rfl]
      simp
    rw [this, mul_one] at h1
    exact h1
  · intro j hj hji
    have : uc (j⁻¹ * i) = 0 := by
      simp only [uc, ContinuousMap.coe_mk]
      rw [hu0 (by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase]
        exact ⟨j, ⟨hji, hj⟩, rfl⟩)]
      simp
    rw [this, mul_zero]
  · intro h
    exact absurd hi h

theorem inner_V (f : Lp ℂ 2 μ) (h : G) :
    ⟪lam μ h (V μ ψ), f⟫_ℂ = ∑' n, (wt μ ψ n : ℂ) * ⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ := by
  rw [V, lam_toLp, toLp_inner_left]
  have e : ∀ g, conj ((vC μ ψ).comp (mulL h⁻¹) g) * f g =
      ∑' n, (wt μ ψ n : ℂ) * ⟪lam μ h (ψ n), f g • lam μ g (ψ n)⟫_ℂ := by
    intro g
    change conj (vfun μ ψ (h⁻¹ * g)) * f g = _
    rw [vfun, Complex.conj_tsum, ← tsum_mul_right]
    congr 1
    ext1 n
    rw [inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm, ← lam_inner μ h,
      lam_mul, mul_inv_cancel_left]
    ring
  simp_rw [e]
  rw [tsum_int μ (fun g => ‖f g‖) (Lp_integrable μ f).norm]
  · congr 1
    ext1 n
    rw [integral_const_mul, integral_inner (Fop_integrable μ f (ψ n)), Fop_apply]
  · intro n
    exact ((Fop_integrable μ f (ψ n)).const_inner (lam μ h (ψ n))).const_mul _
  · intro n g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos μ ψ n).le, inner_smul_right,
      norm_mul]
    have h1 : ‖⟪lam μ h (ψ n), lam μ g (ψ n)⟫_ℂ‖ ≤ ‖ψ n‖ ^ 2 := by
      calc _ ≤ ‖lam μ h (ψ n)‖ * ‖lam μ g (ψ n)‖ := norm_inner_le_norm _ _
        _ = ‖ψ n‖ ^ 2 := by rw [lam_norm, lam_norm]; ring
    have hw := (wt_pos μ ψ n).le
    calc wt μ ψ n * (‖f g‖ * ‖⟪lam μ h (ψ n), lam μ g (ψ n)⟫_ℂ‖)
        ≤ wt μ ψ n * (‖f g‖ * ‖ψ n‖ ^ 2) := by gcongr
      _ = (wt μ ψ n * ‖ψ n‖ ^ 2) * ‖f g‖ := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * ‖f g‖ := by gcongr; exact wt_le1 μ ψ n

theorem dense_span (hψ : DenseRange ψ) :
    Dense (Submodule.span ℂ (Set.range (fun k : G => lam μ k (V μ ψ))) : Set (Lp ℂ 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have hperp : ∀ h : G, ⟪lam μ h (V μ ψ), f⟫_ℂ = 0 := fun h =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self h)) hf
  set A : ℝ := ∫ g, ‖f g‖ ∂μ
  have hFb : ∀ n, ‖Fop μ f (ψ n)‖ ≤ A * ‖ψ n‖ := fun n => Fop_norm μ f (ψ n)
  have hS : ∑' n, (wt μ ψ n : ℂ) * ⟪Fop μ f (ψ n), Fop μ f (ψ n)⟫_ℂ = 0 := by
    have hac : Integrable (fun h => conj (f h)) μ := by
      have := (Complex.conjCLE.toContinuousLinearMap).integrable_comp (Lp_integrable μ f)
      simpa using this
    have e1 : ∀ n, (wt μ ψ n : ℂ) * ⟪Fop μ f (ψ n), Fop μ f (ψ n)⟫_ℂ =
        ∫ h, conj (f h) * ((wt μ ψ n : ℂ) * ⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ) ∂μ := by
      intro n
      rw [Fop_inner, ← integral_const_mul]
      congr 1
      ext1 h
      ring
    simp_rw [e1]
    rw [← tsum_int μ (fun h => ‖f h‖ * A) ((Lp_integrable μ f).norm.mul_const A)]
    · have e2 : ∀ h, ∑' n, conj (f h) * ((wt μ ψ n : ℂ) * ⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ) = 0 := by
        intro h
        rw [tsum_mul_left, ← inner_V, hperp, mul_zero]
      simp_rw [e2]
      simp
    · intro n
      have hc : Continuous fun h => (wt μ ψ n : ℂ) * ⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ :=
        continuous_const.mul ((lam_cont μ (ψ n)).inner continuous_const)
      have := hac.bdd_mul (c := wt μ ψ n * (‖ψ n‖ * ‖Fop μ f (ψ n)‖)) hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos μ ψ n).le]
          gcongr
          · exact (wt_pos μ ψ n).le
          · calc _ ≤ ‖lam μ h (ψ n)‖ * ‖Fop μ f (ψ n)‖ := norm_inner_le_norm _ _
              _ = _ := by rw [lam_norm])
      refine this.congr (Filter.Eventually.of_forall fun h => ?_)
      simp only
      ring
    · intro n h
      rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (wt_pos μ ψ n).le]
      have hw := (wt_pos μ ψ n).le
      have h1 : ‖⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ‖ ≤ ‖ψ n‖ * (A * ‖ψ n‖) := by
        calc _ ≤ ‖lam μ h (ψ n)‖ * ‖Fop μ f (ψ n)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ψ n‖ * (A * ‖ψ n‖) := by rw [lam_norm]; gcongr; exact hFb n
      calc ‖f h‖ * (wt μ ψ n * ‖⟪lam μ h (ψ n), Fop μ f (ψ n)⟫_ℂ‖)
          ≤ ‖f h‖ * (wt μ ψ n * (‖ψ n‖ * (A * ‖ψ n‖))) := by gcongr
        _ = (wt μ ψ n * ‖ψ n‖ ^ 2) * (‖f h‖ * A) := by ring
        _ ≤ (1 / 2 : ℝ) ^ n * (‖f h‖ * A) :=
            mul_le_mul_of_nonneg_right (wt_le1 μ ψ n)
              (mul_nonneg (norm_nonneg _) (integral_nonneg fun g => norm_nonneg _))
  have hF0 : ∀ n, Fop μ f (ψ n) = 0 := zero_of_tsum μ ψ (fun n => Fop μ f (ψ n)) A hFb hS
  have hFz : Fop μ f = 0 := by
    ext1 x
    have := hψ.equalizer (Fop μ f).continuous continuous_const (funext hF0)
    exact congrFun this x
  exact eq_zero_of_inner_toLp μ (Fop_zero_inner μ hFz)

end

end OMA.Aux309564

theorem OMA.solution : type_of% @OMA.S_mo_309564.main := by
  intro G _ _ _ _ _ _ _ _ μ _
  obtain ⟨ψ, hψ⟩ := OMA.Aux309564.exists_dense μ
  exact ⟨OMA.Aux309564.V μ ψ, OMA.Aux309564.linIndep μ ψ hψ, OMA.Aux309564.dense_span μ ψ hψ⟩
