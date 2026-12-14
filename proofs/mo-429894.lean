import OMAStatements.S_mo_429894
import Mathlib

namespace OMA.MO429894

open Filter Topology OMA.S_mo_429894

/-- the glue function -/
noncomputable abbrev g : ℝ → ℝ := expNegInvGlue

lemma g_diff : Differentiable ℝ g :=
  (expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)

lemma key (s : ℝ) : deriv g s * s ^ 2 = g s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have h1 : g =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [h1.deriv_eq]
    simp [g, expNegInvGlue.zero_of_nonpos hs.le]
  · subst hs; simp
  · have h1 : g =ᶠ[𝓝 s] fun y => Real.exp (-y⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      simp [g, expNegInvGlue, not_le.mpr (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => Real.exp (-y⁻¹)) (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s := by
      have := ((hasDerivAt_inv hs.ne').neg).exp
      simpa using this
    rw [(hd.congr_of_eventuallyEq h1).deriv]
    have : g s = Real.exp (-s⁻¹) := by simp [g, expNegInvGlue, not_le.mpr hs]
    rw [this]
    field_simp

/-- the vector field -/
noncomputable def F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![x 0 ^ 2, -x 1]

lemma F0 (x : Fin 2 → ℝ) : F x 0 = x 0 ^ 2 := by simp [F]
lemma F1 (x : Fin 2 → ℝ) : F x 1 = -x 1 := by simp [F]

lemma F_contDiff (r : ℕ) : ContDiff ℝ r F := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [F]
    simpa using (contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2
  · simp only [F]
    simpa using (contDiff_apply ℝ ℝ (1 : Fin 2)).neg

lemma F_diff : Differentiable ℝ F := (F_contDiff 1).differentiable (by norm_num)

lemma dF (v : Fin 2 → ℝ) : fderiv ℝ F 0 v 0 = 0 ∧ fderiv ℝ F 0 v 1 = -v 1 := by
  have h := (hasFDerivAt_pi'.1 (F_diff 0).hasFDerivAt)
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => F x 0) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have : (fun x : Fin 2 → ℝ => F x 0) = fun x => x 0 ^ 2 := by funext x; exact F0 x
    rw [this]
    have := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Fin 2 → ℝ)).pow 2
    simpa using this
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => F x 1)
      (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) 0 := by
    have : (fun x : Fin 2 → ℝ => F x 1) = fun x => -x 1 := by funext x; exact F1 x
    rw [this]
    exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Fin 2 → ℝ)).neg
  have e0 := (h 0).unique h0
  have e1 := (h 1).unique h1
  constructor
  · have := congrArg (fun L => L v) e0
    simpa using this
  · have := congrArg (fun L => L v) e1
    simpa using this

lemma center_eq : centerSubspace 2 (fderiv ℝ F 0) = {v | v 1 = 0} := by
  ext v
  simp only [centerSubspace, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, hz0, hzd, hgr⟩
    by_contra hv
    -- the second component solves z' = -z
    have hc : ∀ t, HasDerivAt (fun t => z t 1) (-(z t 1)) t := by
      intro t
      have := hasDerivAt_pi.1 (hzd t) 1
      rw [(dF (z t)).2] at this
      exact this
    have hE : ∀ t, Real.exp t * z t 1 = v 1 := by
      have hd : ∀ t, HasDerivAt (fun t => Real.exp t * z t 1) 0 t := by
        intro t
        have := (Real.hasDerivAt_exp t).mul (hc t)
        exact this.congr_deriv (by ring)
      have hconst := is_const_of_deriv_eq_zero (f := fun t => Real.exp t * z t 1)
        (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      intro t
      rw [hconst t 0]
      simp [hz0]
    have ht := (hgr (1/2) (by norm_num)).mono_left (atBot_le_cocompact)
    have hpos : 0 < |v 1| := abs_pos.mpr hv
    have hev := ht.eventually (Iio_mem_nhds hpos)
    rcases (hev.and (eventually_le_atBot (0:ℝ))).exists with ⟨t, ht1, ht2⟩
    have hz1 : z t 1 = Real.exp (-t) * v 1 := by
      have := hE t
      rw [← this, ← mul_assoc, ← Real.exp_add]
      simp
    have hnorm : |z t 1| ≤ ‖z t‖ := by
      have := norm_le_pi_norm (z t) 1
      simpa [Real.norm_eq_abs] using this
    have habs : |t| = -t := abs_of_nonpos ht2
    have hlow : |v 1| ≤ Real.exp (-(1 / 2 * |t|)) * ‖z t‖ := by
      calc |v 1| ≤ Real.exp (-(1 / 2 * |t|)) * |z t 1| := by
            rw [hz1, abs_mul, abs_of_pos (Real.exp_pos _), habs, ← mul_assoc, ← Real.exp_add]
            have : (0:ℝ) ≤ -(1 / 2 * -t) + -t := by linarith
            calc |v 1| = 1 * |v 1| := by ring
              _ ≤ Real.exp (-(1 / 2 * -t) + -t) * |v 1| := by
                  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                  exact Real.one_le_exp this
        _ ≤ Real.exp (-(1 / 2 * |t|)) * ‖z t‖ :=
            mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    linarith
  · intro hv
    refine ⟨fun _ => v, rfl, ?_, ?_⟩
    · intro t
      have hAv : fderiv ℝ F 0 v = 0 := by
        funext i
        fin_cases i
        · simpa using (dF v).1
        · simpa [hv] using (dF v).2
      rw [hAv]
      exact hasDerivAt_const t v
    · intro ε hε
      have h1 : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := by
        exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr (fun t => Real.norm_eq_abs t)
      have h2 : Tendsto (fun t : ℝ => Real.exp (-(ε * |t|))) (cocompact ℝ) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hε))
      simpa using h2.mul_const ‖v‖

/-- the parametrisations of the center manifolds -/
noncomputable def phi (c : ℝ) : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun y => ![y 0, c * g (-(y 0))]

lemma phi0 (c : ℝ) (y : Fin 1 → ℝ) : phi c y 0 = y 0 := by simp [phi]
lemma phi1 (c : ℝ) (y : Fin 1 → ℝ) : phi c y 1 = c * g (-(y 0)) := by simp [phi]

lemma phi_contDiff (c : ℝ) (r : ℕ) : ContDiff ℝ r (phi c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [phi]
    simpa using (contDiff_apply ℝ ℝ (0 : Fin 1))
  · simp only [phi]
    have hg : ContDiff ℝ r g := expNegInvGlue.contDiff (n := r)
    simpa using contDiff_const.mul (hg.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).neg)

lemma phi_diff (c : ℝ) : Differentiable ℝ (phi c) := (phi_contDiff c 1).differentiable (by norm_num)

lemma dphi0 (c : ℝ) (y w : Fin 1 → ℝ) : fderiv ℝ (phi c) y w 0 = w 0 := by
  have h := (hasFDerivAt_pi'.1 ((phi_diff c) y).hasFDerivAt) 0
  have h0 : HasFDerivAt (fun x : Fin 1 → ℝ => phi c x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) y := by
    have : (fun x : Fin 1 → ℝ => phi c x 0) = fun x => x 0 := by funext x; exact phi0 c x
    rw [this]
    exact hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) y
  have := congrArg (fun L => L w) (h.unique h0)
  simpa using this

lemma g_deriv0 : deriv g 0 = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with y
  simp only [g, expNegInvGlue.zero]
  exact expNegInvGlue.nonneg y

lemma dphi1 (c : ℝ) (w : Fin 1 → ℝ) : fderiv ℝ (phi c) 0 w 1 = 0 := by
  have h := (hasFDerivAt_pi'.1 ((phi_diff c) 0).hasFDerivAt) 1
  have hg0 : HasDerivAt g 0 (-((0 : Fin 1 → ℝ) 0)) := by
    have := (g_diff (-((0 : Fin 1 → ℝ) 0))).hasDerivAt
    simpa [g_deriv0] using this
  have hin : HasFDerivAt (fun x : Fin 1 → ℝ => -(x 0))
      (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) 0 :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (0 : Fin 1 → ℝ)).neg
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => phi c x 1) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
    have : (fun x : Fin 1 → ℝ => phi c x 1) = fun x => c * g (-(x 0)) := by
      funext x; exact phi1 c x
    rw [this]
    have := (hg0.comp_hasFDerivAt (0 : Fin 1 → ℝ) hin).const_mul c
    simpa using this
  have := congrArg (fun L => L w) (h.unique h1)
  simpa using this

lemma isCM (c : ℝ) : IsCenterManifold 2 1 F 0 (phi c '' Set.univ) := by
  refine ⟨1, phi c, Set.univ, isOpen_univ, Set.mem_univ _, rfl, (phi_contDiff c 1).contDiffOn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [phi]
    · simp [phi, g, expNegInvGlue.zero]
  · intro y₁ _ y₂ _ h
    have := congrFun h 0
    rw [phi0, phi0] at this
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact this
  · intro y _ w₁ w₂ h
    have := congrFun h 0
    have e1 := dphi0 c y w₁
    have e2 := dphi0 c y w₂
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [← e1, ← e2]
    exact this
  · refine ⟨fun x => fun _ => x 0, ?_, ?_⟩
    · exact (continuous_pi fun _ => continuous_apply 0).continuousOn
    · intro y _
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact phi0 c y
  · rw [center_eq]
    ext v
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, rfl⟩
      exact dphi1 c w
    · intro hv
      refine ⟨fun _ => v 0, ?_⟩
      funext i
      fin_cases i
      · simpa using dphi0 c 0 (fun _ => v 0)
      · simpa [hv] using dphi1 c (fun _ => v 0)
  · refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rintro a b x ha hb hx ⟨y, -, hy⟩
    -- G t = x t 1 - c * g (-(x t 0)) satisfies G' = -G
    set G : ℝ → ℝ := fun t => x t 1 - c * g (-(x t 0)) with hGdef
    have hGd : ∀ t ∈ Set.Ioo a b, HasDerivAt G (-(G t)) t := by
      intro t ht
      have hxt := (hx t ht).1
      have h0 := hasDerivAt_pi.1 hxt 0
      have h1 := hasDerivAt_pi.1 hxt 1
      rw [F0] at h0
      rw [F1] at h1
      have hgc := ((g_diff (-(x t 0))).hasDerivAt).comp t h0.neg
      have := h1.sub (hgc.const_mul c)
      refine this.congr_deriv ?_
      have hk := key (-(x t 0))
      simp only [hGdef]
      have : (-(x t 0)) ^ 2 = x t 0 ^ 2 := by ring
      rw [this] at hk
      linear_combination c * hk
    have hE : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t => Real.exp t * G t) 0 t := by
      intro t ht
      exact ((Real.hasDerivAt_exp t).mul (hGd t ht)).congr_deriv (by ring)
    have h0mem : (0:ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
    have hG0 : G 0 = 0 := by
      simp only [hGdef]
      rw [← hy, phi0, phi1]
      ring
    intro t ht
    have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun t => Real.exp t * G t)
      isOpen_Ioo isPreconnected_Ioo (fun s hs => (hE s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hE s hs).deriv) ht h0mem
    simp only [hG0, mul_zero] at hconst
    have hGt : G t = 0 := by
      rcases mul_eq_zero.1 hconst with h | h
      · exact absurd h (Real.exp_pos t).ne'
      · exact h
    refine ⟨fun _ => x t 0, Set.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · simp [phi]
    · simp only [hGdef] at hGt
      simp [phi]
      linarith

end OMA.MO429894

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429894.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 2 1 OMA.MO429894.F 0 le_rfl (OMA.MO429894.F_contDiff 1)
    (by funext i; fin_cases i <;> simp [OMA.MO429894.F])
  obtain ⟨V, hV, hEq⟩ := h2 _ _ (OMA.MO429894.isCM 1) (OMA.MO429894.isCM 0)
  -- points of the second manifold close to 0
  have hcont : Continuous (fun s : ℝ => OMA.MO429894.phi 1 (fun _ => s)) :=
    (OMA.MO429894.phi_contDiff 1 1).continuous.comp (continuous_pi fun _ => continuous_id)
  have h00 : OMA.MO429894.phi 1 (fun _ => (0:ℝ)) = 0 := by
    funext i; fin_cases i <;> simp [OMA.MO429894.phi, OMA.MO429894.g, expNegInvGlue.zero]
  have hpre : (fun s : ℝ => OMA.MO429894.phi 1 (fun _ => s)) ⁻¹' V ∈ nhds (0:ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    rw [h00]; exact hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set s : ℝ := -(δ / 2) with hs
  have hsball : s ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, hs]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hpV := hball hsball
  have hpW : OMA.MO429894.phi 1 (fun _ => s) ∈ OMA.MO429894.phi 1 '' Set.univ ∩ V :=
    ⟨⟨_, Set.mem_univ _, rfl⟩, hpV⟩
  rw [hEq] at hpW
  obtain ⟨⟨y, -, hy⟩, -⟩ := hpW
  have := congrFun hy 1
  rw [OMA.MO429894.phi1, OMA.MO429894.phi1] at this
  have hpos : 0 < OMA.MO429894.g (-s) := by
    apply expNegInvGlue.pos_of_pos
    rw [hs]; linarith
  simp at this
  linarith
