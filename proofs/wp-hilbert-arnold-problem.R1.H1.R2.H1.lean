import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R2

-- Credit: Recovered from the earlier Antigravity Hilbert-Arnold formalization (proofs/wp-hilbert-arnold-problem.R1.H1.R1.H1.lean).
-- Credit: @mrcoven94, @perturbedmuffin (reductions/wp-hilbert-arnold-problem.R1.H1.R2.lean).

namespace WP_HA_R1_H1_R2_H1

open Set Filter Topology Metric
open OMA.S_wp_hilbert_arnold_problem
open scoped ContDiff RealInnerProductSpace BigOperators NNReal

noncomputable section

/- ### 1. Smooth Topology Basis and Neighborhoods -/

lemma isOpen_parameterRegion {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U) :
    IsOpen (parameterRegion U) :=
  hU.preimage continuous_fst

/- ### 4. Global Smooth Flow of Compactly Supported Vector Fields -/

def IsNiceVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) : Prop :=
  ContDiff ℝ ∞ V ∧ HasCompactSupport V

lemma isNiceVF_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) : IsNiceVF (-V) :=
  ⟨hV.1.neg, hV.2.neg⟩

lemma isNiceVF_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) :
    ∃ (M L : ℝ≥0), (∀ x, ‖V x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ V x‖ ≤ L) ∧ LipschitzWith L V := by
  obtain ⟨M₀, hM₀⟩ := hV.2.exists_bound_of_continuous hV.1.continuous
  have hf_supp : HasCompactSupport (fderiv ℝ V) := hV.2.fderiv ℝ
  have hf_cont : Continuous (fderiv ℝ V) :=
    (hV.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hM : ∀ x, ‖V x‖ ≤ M := fun x => le_trans (hM₀ x) (le_max_left _ _)
  have hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L := fun x => le_trans (hL₀ x) (le_max_left _ _)
  have hLip : LipschitzWith L V :=
    lipschitzWith_of_nnnorm_fderiv_le (hV.1.differentiable (by simp)) fun x => hL x
  exact ⟨M, L, hM, hL, hLip⟩

lemma lipschitzWith_neg_vf {E : Type} [NormedAddCommGroup E] {L : ℝ≥0} {V : E → E}
    (hLip : LipschitzWith L V) : LipschitzWith L (-V) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Pi.neg_apply, dist_neg_neg] using hLip.dist_le_mul x y

def globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (p : E × ℝ) : E :=
  by
    classical
    exact if h : ∃ γ : ℝ → E, γ 0 = p.1 ∧ ∀ t, HasDerivAt γ (V (γ t)) t
      then Classical.choose h p.2 else p.1

lemma exists_global_integral_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  have hlocal : ∀ N : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ), HasDerivAt α (V (α t)) t := by
    intro N
    let T : ℝ := N + 2
    have hT_pos : 0 < T := by positivity
    let t₀ : Icc (-T) T := ⟨0, by linarith, by linarith⟩
    let TN : ℝ≥0 := ⟨T, hT_pos.le⟩
    let a : ℝ≥0 := M * TN + 1
    have hpl : IsPicardLindelof (fun _ : ℝ => V) t₀ x₀ a 0 M L :=
      { lipschitzOnWith := fun _ _ => hLip.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          change (M : ℝ) * max (T - 0) (0 - -T) ≤ (a : ℝ) - 0
          have hmax : max (T - 0) (0 - -T) = T := by
            simp only [sub_zero, zero_sub, neg_neg, max_self]
          rw [hmax]
          change (M : ℝ) * T ≤ (M : ℝ) * T + 1 - 0
          linarith }
    obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hα0, fun t ht => ?_⟩
    exact (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose α hα0 hαd using hlocal
  have h_agree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ →
      EqOn (α N₁) (α N₂) (Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ)) := by
    intro N₁ N₂ hle
    have hpos1 : (0 : ℝ) < (N₁ : ℝ) + 2 := by positivity
    have h0_mem : (0 : ℝ) ∈ Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) := ⟨by linarith, hpos1⟩
    have hsub : Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) ⊆ Ioo (-(N₂ + 2 : ℝ)) (N₂ + 2 : ℝ) := by
      intro s hs
      have hleR : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => hLip.lipschitzOnWith) h0_mem
      (fun s hs => ⟨hαd N₁ s hs, trivial⟩)
      (fun s hs => ⟨hαd N₂ s (hsub hs), trivial⟩)
      ((hα0 N₁).trans (hα0 N₂).symm)
  let γ : ℝ → E := fun t => α ⌊|t|⌋₊ t
  refine ⟨γ, ?_, fun t => ?_⟩
  · simp [γ, hα0 0]
  · let N : ℕ := ⌊|t|⌋₊ + 1
    have ht_lt : |t| < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one |t|
    have ht_Ioo : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp ht_lt
    have hIoo_sub : Ioo (-(N : ℝ)) (N : ℝ) ⊆ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hev : γ =ᶠ[𝓝 t] α N := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hs_abs : |s| < (N : ℝ) := abs_lt.mpr hs
      have hs_floor : ⌊|s|⌋₊ ≤ N := Nat.floor_le_of_le hs_abs.le
      have hs_mem_floor : s ∈ Ioo (-(⌊|s|⌋₊ + 2 : ℝ)) (⌊|s|⌋₊ + 2 : ℝ) := by
        have hlt_s : |s| < (⌊|s|⌋₊ : ℝ) + 2 := by
          linarith [Nat.lt_floor_add_one |s|]
        exact abs_lt.mp hlt_s
      exact h_agree ⌊|s|⌋₊ N hs_floor hs_mem_floor
    have hdN : HasDerivAt (α N) (V (α N t)) t := hαd N t (hIoo_sub ht_Ioo)
    have hγt : γ t = α N t := hev.eq_of_nhds
    rw [hγt]
    exact hdN.congr_of_eventuallyEq hev

lemma globalFlow_spec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ ∧
    ∀ t, HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t := by
  classical
  have hex := exists_global_integral_curve hV x₀
  have hfun : ∀ s, globalFlow V (x₀, s) = Classical.choose hex s := by
    intro s
    simp [globalFlow, hex]
  have hfun_eq : (fun s => globalFlow V (x₀, s)) = Classical.choose hex := funext hfun
  refine ⟨(hfun 0).trans (Classical.choose_spec hex).1, fun t => ?_⟩
  rw [hfun t, hfun_eq]
  exact (Classical.choose_spec hex).2 t

lemma globalFlow_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ :=
  (globalFlow_spec hV x₀).1

lemma hasDerivAt_globalFlow_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t :=
  (globalFlow_spec hV x₀).2 t

lemma globalFlow_eq_of_sol_Icc_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc t₀ T))
    (hderiv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt γ (V (γ t)) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique (fun _ => hLip) hcont hderiv hg_cont
    (fun t _ => (hg_deriv t).hasDerivWithinAt) heq0

lemma globalFlow_eq_of_sol_Icc_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc T t₀))
    (hderiv : ∀ t ∈ Ioc T t₀, HasDerivWithinAt γ (V (γ t)) (Iic t) t) :
    ∀ t ∈ Icc T t₀, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc T t₀) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
    (fun _ _ => hLip.lipschitzOnWith) hcont hderiv (fun _ _ => trivial)
    hg_cont (fun t _ => (hg_deriv t).hasDerivWithinAt) (fun _ _ => trivial) heq0

lemma globalFlow_eq_of_sol_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E}
    (hderiv : ∀ t, HasDerivAt γ (V (γ t)) t) (t : ℝ) :
    γ t = globalFlow V (γ 0, t) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0)
    (fun _ => hLip.lipschitzOnWith)
    (fun s => ⟨hderiv s, trivial⟩)
    (fun s => ⟨hasDerivAt_globalFlow_time hV (γ 0) s, trivial⟩)
    (globalFlow_zero hV (γ 0)).symm
  exact congr_fun heq t

lemma globalFlow_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (s t : ℝ) :
    globalFlow V (globalFlow V (x, s), t) = globalFlow V (x, s + t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, s + r)
  have hderiv : ∀ r, HasDerivAt γ (V (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (s + r)
    have h2 : HasDerivAt (fun u => s + u) 1 r := (hasDerivAt_id r).const_add s
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = globalFlow V (x, s) := by simp [γ]
  have := globalFlow_eq_of_sol_univ hV hderiv t
  simpa [γ, h0] using this.symm

lemma globalFlow_neg_vf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (t : ℝ) :
    globalFlow (-V) (x, t) = globalFlow V (x, -t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, -r)
  have hderiv : ∀ r, HasDerivAt γ ((-V) (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (-r)
    have h2 : HasDerivAt (fun u : ℝ => -u) (-1) r := hasDerivAt_neg r
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = x := by simp [γ, globalFlow_zero hV]
  have := globalFlow_eq_of_sol_univ (isNiceVF_neg hV) hderiv t
  simpa [γ, h0] using this.symm

/- ### 5. `C^0` Continuity and Uniform Convergence of `globalFlow` -/

lemma globalFlow_dist_le_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V W : E → E} (hV : IsNiceVF V) (hW : IsNiceVF W)
    {L : ℝ≥0} (hLipV : LipschitzWith L V) (ε : ℝ)
    (hdiff : ∀ z, ‖W z - V z‖ ≤ ε) (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (globalFlow W (y, t)) (globalFlow V (x, t)) ≤
      gronwallBound (dist y x) L ε t := by
  let f : ℝ → E := fun s => globalFlow W (y, s)
  let g : ℝ → E := fun s => globalFlow V (x, s)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hW y s).continuousAt).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hV x s).continuousAt).continuousOn
  have hbound := dist_le_of_approx_trajectories_ODE (v := fun _ => V) (K := L)
    (f := f) (g := g) (f' := fun s => W (f s)) (g' := fun s => V (g s))
    (εf := ε) (εg := 0) (δ := dist y x) (a := 0) (b := t)
    (fun _ => hLipV) hf_cont
    (fun s _ => (hasDerivAt_globalFlow_time hW y s).hasDerivWithinAt)
    (fun s _ => by simpa [dist_eq_norm] using hdiff (f s))
    hg_cont
    (fun s _ => (hasDerivAt_globalFlow_time hV x s).hasDerivWithinAt)
    (fun s _ => by simp)
    (by simp [f, g, globalFlow_zero hW, globalFlow_zero hV])
    t ⟨ht, le_rfl⟩
  simpa using hbound

lemma continuous_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) :
    Continuous (globalFlow V) := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ := |t₀| + 2
  let C_exp : ℝ := Real.exp ((L : ℝ) * T)
  have hC_pos : 0 < C_exp := Real.exp_pos _
  let δ_x : ℝ := ε / (2 * C_exp)
  let δ_t : ℝ := min 1 (ε / (2 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < min δ_x δ_t := lt_min (div_pos hε (by positivity))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨min δ_x δ_t, hδ_pos, ?_⟩
  rintro ⟨x, t⟩ hdist
  have hdx : dist x x₀ < δ_x := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdt : |t - t₀| < δ_t := by
    have : dist t t₀ < δ_t := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hdist (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have ht_abs : |t| ≤ T := by
    have : δ_t ≤ 1 := min_le_left _ _
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have hstep1 : dist (globalFlow V (x, t)) (globalFlow V (x₀, t)) < ε / 2 := by
    rcases le_or_gt 0 t with ht_nonneg | ht_neg
    · have hb := globalFlow_dist_le_nonneg hV hV hLip (0 : ℝ)
        (fun z => by rw [sub_self, norm_zero]) x₀ x ht_nonneg
      rw [gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * t) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
    · have ht_pos : 0 ≤ -t := by linarith
      have hLip_neg : LipschitzWith L (-V) := lipschitzWith_neg_vf hLip
      have hb := globalFlow_dist_le_nonneg (isNiceVF_neg hV) (isNiceVF_neg hV)
        hLip_neg (0 : ℝ) (fun z => by rw [sub_self, norm_zero]) x₀ x ht_pos
      rw [globalFlow_neg_vf hV, globalFlow_neg_vf hV, neg_neg, gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * (-t)) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (neg_le_abs t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * (-t)) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
  have hstep2 : dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀)) < ε / 2 := by
    have hLip_t : LipschitzWith M (fun s => globalFlow V (x₀, s)) := by
      refine lipschitzWith_of_nnnorm_deriv_le
        (fun s => (hasDerivAt_globalFlow_time hV x₀ s).differentiableAt) fun s => ?_
      rw [(hasDerivAt_globalFlow_time hV x₀ s).deriv]
      exact hM _
    calc dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))
      _ ≤ (M : ℝ) * dist t t₀ := hLip_t.dist_le_mul t t₀
      _ ≤ ((M : ℝ) + 1) * |t - t₀| := by
        rw [Real.dist_eq]
        gcongr
        linarith
      _ < ((M : ℝ) + 1) * δ_t := mul_lt_mul_of_pos_left hdt (by positivity)
      _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by
        gcongr
        exact min_le_right _ _
      _ = ε / 2 := by field_simp
  linarith [dist_triangle (globalFlow V (x, t)) (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))]

/- ### 6. Variational Equation and `C^∞` / `TendstoJet` Induction -/

def tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R_x R_Y : ℝ) (hRx : 0 < R_x) (hRY : 0 < R_Y) (W : E → E) :
    E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  fun p => (χ_x p.1 * χ_Y p.2) • (W p.1, (fderiv ℝ W p.1).comp p.2)

lemma isNiceVF_tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {R_x R_Y : ℝ} (hRx : 0 < R_x) (hRY : 0 < R_Y) {W : E → E} (hW : IsNiceVF W) :
    IsNiceVF (tangentCutoffVF R_x R_Y hRx hRY W) ∧
    tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hcd_fderiv : ContDiff ℝ ∞ (fderiv ℝ W) :=
    hW.1.fderiv_right (m := ∞) (by simp)
  have hcd_comp : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => (fderiv ℝ W p.1).comp p.2) :=
    (hcd_fderiv.comp contDiff_fst).clm_comp contDiff_snd
  have hcd_scalar : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => χ_x p.1 * χ_Y p.2) :=
    (χ_x.contDiff.comp contDiff_fst).mul (χ_Y.contDiff.comp contDiff_snd)
  have hcd : ContDiff ℝ ∞ (tangentCutoffVF R_x R_Y hRx hRY W) :=
    hcd_scalar.smul ((hW.1.comp contDiff_fst).prodMk hcd_comp)
  have htsupp : tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
    intro p hp
    have hne : χ_x p.1 * χ_Y p.2 ≠ 0 := by
      intro hz
      apply hp
      simp [tangentCutoffVF, χ_x, χ_Y, hz]
    have hx : p.1 ∈ closedBall 0 (2 * R_x) := by
      by_contra hnx
      have : 2 * R_x ≤ dist p.1 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnx))
      exact hne (by simp [χ_x.zero_of_le_dist this])
    have hY : p.2 ∈ closedBall 0 (2 * R_Y) := by
      by_contra hnY
      have : 2 * R_Y ≤ dist p.2 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnY))
      exact hne (by simp [χ_Y.zero_of_le_dist this])
    exact ⟨hx, hY⟩
  have hcomp : IsCompact (closedBall (0 : E) (2 * R_x) ×ˢ closedBall (0 : E →L[ℝ] E) (2 * R_Y)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact ⟨⟨hcd, hcomp.of_isClosed_subset (isClosed_tsupport _) htsupp⟩, htsupp⟩

lemma tangentCutoffVF_traj_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 ≤ T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y)
    {x : E} (hx : ‖x‖ ≤ r₀) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    let Z : ℝ → E × (E →L[ℝ] E) := fun t =>
      globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)
    (∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t)) ∧
    (∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y) ∧
    (∀ t ∈ Icc (-T) T,
      HasDerivAt (fun s => (Z s).2) ((fderiv ℝ W (globalFlow W (x, t))).comp (Z t).2) t) := by
  intro TW Z
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hχ_le : ∀ p : E × (E →L[ℝ] E), ‖χ_x p.1 * χ_Y p.2‖ ≤ 1 := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg χ_x.nonneg χ_Y.nonneg)]
    exact mul_le_one₀ χ_x.le_one χ_Y.nonneg χ_Y.le_one
  have hZ0 : Z 0 = (x, ContinuousLinearMap.id ℝ E) := globalFlow_zero hTW _
  have hZd : ∀ t, HasDerivAt Z (TW (Z t)) t :=
    fun t => hasDerivAt_globalFlow_time hTW (x, ContinuousLinearMap.id ℝ E) t
  have hZ1d : ∀ t, HasDerivAt (fun s => (Z s).1) ((χ_x (Z t).1 * χ_Y (Z t).2) • W (Z t).1) t :=
    fun t => (hZd t).fst
  have hZ2d : ∀ t, HasDerivAt (fun s => (Z s).2)
      ((χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2) t :=
    fun t => (hZd t).snd
  have hZ1_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).1‖ ≤ R_x := by
    have hLip1 : LipschitzWith ⟨M₁, hM₁_pos⟩ (fun s => (Z s).1) := by
      refine lipschitzWith_of_nnnorm_deriv_le (fun s => (hZ1d s).differentiableAt) fun s => ?_
      rw [(hZ1d s).deriv]
      change ‖(χ_x (Z s).1 * χ_Y (Z s).2) • W (Z s).1‖ ≤ M₁
      rw [norm_smul]
      calc ‖χ_x (Z s).1 * χ_Y (Z s).2‖ * ‖W (Z s).1‖
        _ ≤ 1 * M₁ := mul_le_mul (hχ_le (Z s)) (hM₁ _) (norm_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    intro t ht
    have hdist : dist ((Z t).1) ((Z 0).1) ≤ M₁ * dist t 0 := hLip1.dist_le_mul t 0
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    rw [h01, dist_eq_norm, Real.dist_eq, sub_zero] at hdist
    have habs : |t| ≤ T := abs_le.mpr ht
    have hnorm : ‖(Z t).1‖ ≤ ‖x‖ + ‖(Z t).1 - x‖ := norm_le_insert' _ _
    have hmt : M₁ * |t| ≤ M₁ * T := mul_le_mul_of_nonneg_left habs hM₁_pos
    linarith
  have hZ2_deriv_norm : ∀ t, ‖(χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2‖ ≤
      L₁ * ‖(Z t).2‖ + 0 := by
    intro t
    rw [add_zero, norm_smul]
    calc ‖χ_x (Z t).1 * χ_Y (Z t).2‖ * ‖(fderiv ℝ W (Z t).1).comp (Z t).2‖
      _ ≤ 1 * (‖fderiv ℝ W (Z t).1‖ * ‖(Z t).2‖) :=
        mul_le_mul (hχ_le (Z t)) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ L₁ * ‖(Z t).2‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hL₁ _) (norm_nonneg _)
  have hZ2_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y := by
    intro t ht
    have h02 : (Z 0).2 = ContinuousLinearMap.id ℝ E := congr_arg Prod.snd hZ0
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont2 : ContinuousOn (fun s => (Z s).2) (Icc 0 t) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ2d s).continuousAt).continuousOn
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hZ2d s).hasDerivWithinAt)
        (by rw [h02])
        (fun s _ => hZ2_deriv_norm s)
        t ⟨ht_pos, le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hexp : Real.exp (L₁ * t) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_rev : ℝ → E →L[ℝ] E := fun s => (Z (-s)).2
      have hY_rev_d : ∀ s, HasDerivAt Y_rev
          (-((χ_x (Z (-s)).1 * χ_Y (Z (-s)).2) • (fderiv ℝ W (Z (-s)).1).comp (Z (-s)).2)) s := by
        intro s
        exact ((hZ2d (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have hcont2 : ContinuousOn Y_rev (Icc 0 (-t)) :=
        (continuous_iff_continuousAt.mpr fun s => (hY_rev_d s).continuousAt).continuousOn
      have hY0_eq : Y_rev 0 = ContinuousLinearMap.id ℝ E := by
        change (Z (-0)).2 = _
        rw [neg_zero, h02]
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hY_rev_d s).hasDerivWithinAt)
        (by rw [hY0_eq])
        (fun s _ => by
          rw [norm_neg]
          exact hZ2_deriv_norm (-s))
        (-t) ⟨ht_pos', le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hZt_eq : (Z t).2 = Y_rev (-t) := by simp [Y_rev]
      rw [hZt_eq]
      have hexp : Real.exp (L₁ * (-t)) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
  have hχ_one : ∀ t ∈ Icc (-T) T, χ_x (Z t).1 * χ_Y (Z t).2 = 1 := by
    intro t ht
    have hx1 : χ_x (Z t).1 = 1 :=
      χ_x.one_of_mem_closedBall (by simpa using hZ1_bound t ht)
    have hY1 : χ_Y (Z t).2 = 1 :=
      χ_Y.one_of_mem_closedBall (by simpa using hZ2_bound t ht)
    rw [hx1, hY1, mul_one]
  have hZ1_eq : ∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t) := by
    have hZ1_d_on : ∀ t ∈ Icc (-T) T, HasDerivAt (fun s => (Z s).1) (W (Z t).1) t := by
      intro t ht
      have := hZ1d t
      rwa [hχ_one t ht, one_smul] at this
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    intro t ht
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc 0 T) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_right hW hcont
        (fun s hs => (hZ1_d_on s ⟨by linarith [hs.1], hs.2.le⟩).hasDerivWithinAt)
        t ⟨ht_pos, ht.2⟩
      simpa [h01] using this
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc (-T) 0) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_left hW hcont
        (fun s hs => (hZ1_d_on s ⟨hs.1.le, by linarith [hs.2]⟩).hasDerivWithinAt)
        t ⟨ht.1, ht_neg.le⟩
      simpa [h01] using this
  refine ⟨hZ1_eq, hZ2_bound, fun t ht => ?_⟩
  have hd2 := hZ2d t
  rw [hχ_one t ht, one_smul, hZ1_eq t ht] at hd2
  exact hd2

lemma hasFDerivAt_globalFlow_space_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) {Y : ℝ → E →L[ℝ] E} {x : E} {T : ℝ}
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    (hYd : ∀ s ∈ Icc 0 T, HasDerivAt Y ((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) s) :
    ∀ t ∈ Icc 0 T, HasFDerivAt (fun y => globalFlow W (y, t)) (Y t) x := by
  obtain ⟨_, L, _, hL, hLip⟩ := isNiceVF_bounds hW
  let L₁ : ℝ := (L : ℝ) + 1
  have hL₁_pos : 0 < L₁ := by positivity
  let C_lip : ℝ := Real.exp ((L : ℝ) * max T 0)
  have hC_pos : 0 < C_lip := Real.exp_pos _
  have hf_uc : UniformContinuous (fderiv ℝ W) :=
    (hW.2.fderiv ℝ).uniformContinuous_of_continuous
      ((hW.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero)
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  let C_gr : ℝ := (Real.exp (L₁ * max T 0) + 1) / L₁
  have hCgr_pos : 0 < C_gr := by positivity
  let η : ℝ := c / (2 * C_lip * C_gr)
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη_pos
  let δ_h : ℝ := δ_uc / (2 * C_lip)
  have hδ_h_pos : 0 < δ_h := div_pos hδ_uc_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_h_pos] with h hh_ball
  have hh_norm : ‖h‖ < δ_h := by simpa using hh_ball
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    let Δ : ℝ → E := fun s => globalFlow W (x + h, s) - globalFlow W (x, s) - Y s h
    have hΔ0 : Δ 0 = 0 := by
      simp [Δ, globalFlow_zero hW, hY0]
    have hΔ_deriv : ∀ s ∈ Icc 0 t, HasDerivAt Δ
        (W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (Y s h)) s := by
      intro s hs
      have hd1 := hasDerivAt_globalFlow_time hW (x + h) s
      have hd2 := hasDerivAt_globalFlow_time hW x s
      have hd3 : HasDerivAt (fun r => Y r h) (((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) h) s := by
        let evCLM : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E h
        exact evCLM.hasFDerivAt.comp_hasDerivAt s (hYd s ⟨hs.1, le_trans hs.2 ht.2⟩)
      exact (hd1.sub hd2).sub hd3
    have hΔ_cont : ContinuousOn Δ (Icc 0 t) :=
      fun s hs => (hΔ_deriv s hs).continuousAt.continuousWithinAt
    have hsep : ∀ s ∈ Icc 0 t,
        ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖ ≤ C_lip * ‖h‖ := by
      intro s hs
      have hb := globalFlow_dist_le_nonneg hW hW hLip 0
        (fun z => by rw [sub_self, norm_zero]) x (x + h) hs.1
      rw [gronwallBound_ε0, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hb
      have hexp : Real.exp ((L : ℝ) * s) ≤ C_lip :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans (le_trans hs.2 ht.2) (le_max_left T 0)) L.coe_nonneg)
      calc ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖
        _ ≤ ‖h‖ * Real.exp ((L : ℝ) * s) := hb
        _ ≤ ‖h‖ * C_lip := mul_le_mul_of_nonneg_left hexp (norm_nonneg h)
        _ = C_lip * ‖h‖ := mul_comm _ _
    have hrem : ∀ s ∈ Icc 0 t,
        ‖W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (globalFlow W (x + h, s) - globalFlow W (x, s))‖ ≤
        η * (C_lip * ‖h‖) := by
      intro s hs
      let y₀ := globalFlow W (x, s)
      let y₁ := globalFlow W (x + h, s)
      have hy_dist : ‖y₁ - y₀‖ < δ_uc := by
        calc ‖y₁ - y₀‖
          _ ≤ C_lip * ‖h‖ := hsep s hs
          _ < C_lip * δ_h := mul_lt_mul_of_pos_left hh_norm hC_pos
          _ = δ_uc / 2 := by simp only [δ_h]; field_simp
          _ < δ_uc := half_lt_self hδ_uc_pos
      let g_lin : E → E := fun z => W z - fderiv ℝ W y₀ z
      have hg_diff : Differentiable ℝ g_lin :=
        (hW.1.differentiable (by simp)).sub (fderiv ℝ W y₀).differentiable
      have hconv_ball : Convex ℝ (ball y₀ δ_uc) := convex_ball y₀ δ_uc
      have hy₀_mem : y₀ ∈ ball y₀ δ_uc := mem_ball_self hδ_uc_pos
      have hy₁_mem : y₁ ∈ ball y₀ δ_uc := by simpa [dist_eq_norm] using hy_dist
      have hfd_le : ∀ z ∈ ball y₀ δ_uc, ‖fderivWithin ℝ g_lin (ball y₀ δ_uc) z‖ ≤ η := by
        intro z hz
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz) (hg_diff z)]
        have hfg : fderiv ℝ g_lin z = fderiv ℝ W z - fderiv ℝ W y₀ := by
          have hdW : HasFDerivAt W (fderiv ℝ W z) z :=
            (hW.1.differentiable (by simp) z).hasFDerivAt
          exact (hdW.sub (fderiv ℝ W y₀).hasFDerivAt).fderiv
        rw [hfg]
        exact le_of_lt (by simpa [dist_eq_norm] using huc hz)
      have hmvt := hconv_ball.norm_image_sub_le_of_norm_fderivWithin_le
        hg_diff.differentiableOn hfd_le hy₀_mem hy₁_mem
      have hsimp : g_lin y₁ - g_lin y₀ = W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀) := by
        simp [g_lin, map_sub]
        abel
      rw [hsimp] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left (hsep s hs) hη_pos.le)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 0) (K := L₁) (ε := η * (C_lip * ‖h‖)) hΔ_cont
      (fun s hs => (hΔ_deriv s ⟨hs.1, le_of_lt hs.2⟩).hasDerivWithinAt)
      (by simp [hΔ0])
      (fun s hs => by
        let y₀ := globalFlow W (x, s)
        let y₁ := globalFlow W (x + h, s)
        have hsplit : W y₁ - W y₀ - fderiv ℝ W y₀ (Y s h) =
            fderiv ℝ W y₀ (Δ s) + (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)) := by
          simp [Δ, y₀, y₁, map_sub]
        rw [hsplit]
        have h1 : ‖fderiv ℝ W y₀ (Δ s)‖ ≤ L₁ * ‖Δ s‖ := by
          calc ‖fderiv ℝ W y₀ (Δ s)‖
            _ ≤ ‖fderiv ℝ W y₀‖ * ‖Δ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (L : ℝ) * ‖Δ s‖ := mul_le_mul_of_nonneg_right (hL y₀) (norm_nonneg _)
            _ ≤ L₁ * ‖Δ s‖ := by gcongr; linarith
        have h2 : ‖W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)‖ ≤ η * (C_lip * ‖h‖) :=
          hrem s ⟨hs.1, le_of_lt hs.2⟩
        linarith [norm_add_le (fderiv ℝ W y₀ (Δ s)) (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀))])
      t ⟨ht.1, le_rfl⟩
    rw [sub_zero, gronwallBound_of_K_ne_0 hL₁_pos.ne'] at hgr
    simp only [zero_mul, zero_add] at hgr
    have hexp_le : (Real.exp (L₁ * t) - 1) / L₁ ≤ C_gr := by
      have : Real.exp (L₁ * t) ≤ Real.exp (L₁ * max T 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans ht.2 (le_max_left T 0)) hL₁_pos.le)
      have : Real.exp (L₁ * t) - 1 ≤ Real.exp (L₁ * max T 0) + 1 := by linarith
      exact div_le_div_of_nonneg_right this hL₁_pos.le
    calc ‖Δ t‖
      _ ≤ η * (C_lip * ‖h‖) / L₁ * (Real.exp (L₁ * t) - 1) := hgr
      _ = η * C_lip * ‖h‖ * ((Real.exp (L₁ * t) - 1) / L₁) := by ring
      _ ≤ η * C_lip * ‖h‖ * C_gr :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (c / 2) * ‖h‖ := by
        simp only [η]
        field_simp
      _ ≤ c * ‖h‖ := by
        gcongr
        linarith

lemma hasStrictFDerivAt_globalFlow_via_tangent {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 < T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    ∀ p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T) T,
      HasStrictFDerivAt (globalFlow W)
        (((globalFlow TW ((p.1, ContinuousLinearMap.id ℝ E), p.2)).2).comp
            (ContinuousLinearMap.fst ℝ E ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W p))).comp
            (ContinuousLinearMap.snd ℝ E ℝ)) p := by
  intro TW p hp
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let f₁ : E → ℝ → E →L[ℝ] E := fun x t =>
    (globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)).2
  let f₂ : E → ℝ → ℝ →L[ℝ] E := fun x t =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W (x, t)))
  have hdf₁ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x => globalFlow W (x, q.2)) (f₁ q.1 q.2) q.1 := by
    have hopen : IsOpen (ball (0 : E) r₀ ×ˢ Ioo (-T) T) := isOpen_ball.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds hp] with ⟨x, t⟩ ⟨hx_ball, ht_Ioo⟩
    have hx_le : ‖x‖ ≤ r₀ := le_of_lt (by simpa using hx_ball)
    obtain ⟨_, _, hYd⟩ := tangentCutoffVF_traj_eq hW M₁ L₁ hM₁ hL₁ hM₁_pos hL₁_pos r₀ T R_x R_Y
      hT.le hRx hRY hRx_big hRY_big hx_le
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · exact hasFDerivAt_globalFlow_space_nonneg hW
        (congr_arg Prod.snd (globalFlow_zero hTW _))
        (fun s hs => hYd s ⟨by linarith [hs.1], hs.2⟩) t ⟨ht_pos, ht_Ioo.2.le⟩
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_neg : ℝ → E →L[ℝ] E := fun s => f₁ x (-s)
      have hY_neg0 : Y_neg 0 = ContinuousLinearMap.id ℝ E := by
        simp [Y_neg, f₁, globalFlow_zero hTW]
      have hY_negd : ∀ s ∈ Icc 0 T,
          HasDerivAt Y_neg ((fderiv ℝ (-W) (globalFlow (-W) (x, s))).comp (Y_neg s)) s := by
        intro s hs
        have hd_orig := hYd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hd_comp := hd_orig.scomp s (hasDerivAt_neg s)
        have hfn : fderiv ℝ (-W) (globalFlow (-W) (x, s)) = - fderiv ℝ W (globalFlow W (x, -s)) := by
          rw [globalFlow_neg_vf hW]
          exact fderiv_neg
        exact hd_comp.congr_deriv (by ext w; simp [Y_neg, f₁, hfn, TW])
      have hd_space := hasFDerivAt_globalFlow_space_nonneg (isNiceVF_neg hW)
        hY_neg0 hY_negd (-t) ⟨ht_pos', by linarith [ht_Ioo.1]⟩
      have heq_flow : (fun y => globalFlow (-W) (y, -t)) = (fun y => globalFlow W (y, t)) := by
        funext y
        rw [globalFlow_neg_vf hW, neg_neg]
      have heq_Y : Y_neg (-t) = f₁ x t := by simp [Y_neg]
      rwa [heq_flow, heq_Y] at hd_space
  have hdf₂ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun t => globalFlow W (q.1, t)) (f₂ q.1 q.2) q.2 := by
    refine Eventually.of_forall fun ⟨x, t⟩ => ?_
    have hd := (hasDerivAt_globalFlow_time hW x t).hasFDerivAt
    have heq_clm : ContinuousLinearMap.toSpanSingleton ℝ (W (globalFlow W (x, t))) = f₂ x t :=
      ContinuousLinearMap.ext fun _ => by simp [f₂]
    rwa [← heq_clm]
  have hcf₁ : ContinuousAt (Function.uncurry f₁) p := by
    have hcont : Continuous (Function.uncurry f₁) := by
      have hc := continuous_globalFlow hTW
      exact continuous_snd.comp (hc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    exact hcont.continuousAt
  have hcf₂ : ContinuousAt (Function.uncurry f₂) p := by
    let smulCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
    have hcont : Continuous (Function.uncurry f₂) :=
      smulCLM.continuous.comp (hW.1.continuous.comp (continuous_globalFlow hW))
    exact hcont.continuousAt
  have hstrict := hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun x t => globalFlow W (x, t)) (f₁ := f₁) (f₂ := f₂) hdf₁ hdf₂ hcf₁ hcf₂
  have hcoprod_eq : (f₁ p.1 p.2).coprod (f₂ p.1 p.2) =
      (f₁ p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (f₂ p.1 p.2).comp (ContinuousLinearMap.snd ℝ E ℝ) :=
    ContinuousLinearMap.ext fun ⟨dx, dt⟩ => by simp
  change HasStrictFDerivAt (globalFlow W) ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p at hstrict
  rwa [hcoprod_eq] at hstrict

theorem contDiff_nat_globalFlow {m : ℕ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {V : E → E}, IsNiceVF V → ContDiff ℝ m (globalFlow V) := by
  induction m with
  | zero =>
    intro E _ _ _ V hV
    exact contDiff_zero.mpr (continuous_globalFlow hV)
  | succ m ih =>
    intro E _ _ _ V hV
    obtain ⟨M₀, L₀, hM₀, hL₀, _⟩ := isNiceVF_bounds hV
    have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hdiff_V : Differentiable ℝ (globalFlow V) := by
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
        (fun z => le_trans (hM₀ z) (by linarith))
        (fun z => le_trans (hL₀ z) (by linarith))
        (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
        (by linarith) (by linarith) p hp_mem).differentiableAt
    have hfderiv_cd : ContDiff ℝ m (fderiv ℝ (globalFlow V)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      let TW := tangentCutoffVF R_x R_Y hRx hRY V
      have hTW_nice : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hV).1
      have hTW_flow_cd : ContDiff ℝ m (globalFlow TW) := ih hTW_nice
      have hV_flow_cd : ContDiff ℝ m (globalFlow V) := ih hV
      let spanCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
      let compFst : (E →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip (ContinuousLinearMap.fst ℝ E ℝ)
      let compSnd : (ℝ →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip (ContinuousLinearMap.snd ℝ E ℝ)
      let F_expr : E × ℝ → (E × ℝ →L[ℝ] E) := fun q =>
        compFst ((globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) +
        compSnd (spanCLM (V (globalFlow V q)))
      have hF_cd : ContDiff ℝ m F_expr := by
        have h1 : ContDiff ℝ m (fun q : E × ℝ =>
            (globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) :=
          contDiff_snd.comp (hTW_flow_cd.comp
            ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
        have h2 : ContDiff ℝ m (fun q : E × ℝ => spanCLM (V (globalFlow V q))) :=
          spanCLM.contDiff.comp ((hV.1.of_le hle_m_top).comp hV_flow_cd)
        exact (compFst.contDiff.comp h1).add (compSnd.contDiff.comp h2)
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      have hev : fderiv ℝ (globalFlow V) =ᶠ[𝓝 p] F_expr := by
        filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp_mem] with q hq
        exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
          (fun z => le_trans (hM₀ z) (by linarith))
          (fun z => le_trans (hL₀ z) (by linarith))
          (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
          (by linarith) (by linarith) q hq).hasFDerivAt.fderiv
      exact hF_cd.contDiffAt.congr_of_eventuallyEq hev
    have hV_cd_succ : ContDiff ℝ (m + 1 : ℕ) (globalFlow V) := by
      change ContDiff ℝ ((m : WithTop ℕ∞) + 1) (globalFlow V)
      rw [contDiff_succ_iff_fderiv]
      exact ⟨hdiff_V, fun h => by simp at h, hfderiv_cd⟩
    exact hV_cd_succ

lemma contDiff_infty_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : IsNiceVF V) :
    ContDiff ℝ ∞ (globalFlow V) :=
  contDiff_infty.mpr fun _ => contDiff_nat_globalFlow hV

/- ### 7. Spherical Shell Auxiliary Extension `shellField` and `shellFlow` -/

def shellBumpPar {n : ℕ} (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) : ContDiffBump a₀ :=
  ⟨3 * r₀ / 2, 7 * r₀ / 4, by positivity, by linarith⟩

def shellBumpRad : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def shellField {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) : Ambient n → Point :=
  fun z =>
    by
      classical
      exact if z.1 ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖z.2‖ ^ 2 then
        (shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) •
          (F.field z - (⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) • z.2)
      else 0

def augShellField {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) : Ambient n → Ambient n :=
  fun z => (0, shellField a₀ r₀ hr₀ F z)

def shellFlow {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U)
    (p : Parameters n × Point × ℝ) : Point :=
  (globalFlow (augShellField a₀ r₀ hr₀ F) ((p.1, p.2.1), p.2.2)).2

lemma shellField_orthog {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) (b : Parameters n) (x : Point) :
    ⟪x, shellField a₀ r₀ hr₀ F (b, x)⟫ = 0 := by
  classical
  dsimp [shellField]
  split_ifs with h
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by linarith [h.2]), sub_self, mul_zero]
  · simp

lemma shellField_eq_on_sphere {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {x : Point} (hx : ‖x‖ = 1) :
    shellField a₀ r₀ hr₀ F (b, x) = F.field (b, x) := by
  classical
  dsimp [shellField]
  have hb_ball : b ∈ ball a₀ (15 * r₀ / 8) :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by linarith))
  have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  have hcond : b ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖x‖ ^ 2 := ⟨hb_ball, by linarith⟩
  rw [if_pos hcond]
  have hβ : shellBumpPar a₀ r₀ hr₀ b = 1 :=
    (shellBumpPar a₀ r₀ hr₀).one_of_mem_closedBall hb
  have hχ : shellBumpRad (‖x‖ ^ 2) = 1 := by
    rw [hx_sq]
    exact shellBumpRad.one_of_mem_closedBall (mem_closedBall_self shellBumpRad.rIn_pos.le)
  have hbU : b ∈ U := hballU (closedBall_subset_closedBall (by linarith) hb)
  have htan : ⟪x, F.field (b, x)⟫ = 0 := F.tangent b hbU x hx
  rw [hβ, hχ, htan]
  simp

lemma shellBump_zero_outside {n : ℕ} {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {y : Ambient n}
    (hy : y ∉ closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)}) :
    shellBumpPar a₀ r₀ hr₀ y.1 * shellBumpRad (‖y.2‖ ^ 2) = 0 := by
  by_cases hb_le : dist y.1 a₀ ≤ 7 * r₀ / 4
  · have hx_not : ‖y.2‖ ^ 2 ∉ Icc ((1 : ℝ) / 2) (3 / 2) := fun hx_in =>
      hy ⟨Metric.mem_closedBall.mpr hb_le, hx_in⟩
    have hχ0 : shellBumpRad (‖y.2‖ ^ 2) = 0 := by
      apply shellBumpRad.zero_of_le_dist
      change (1 : ℝ) / 2 ≤ dist (‖y.2‖ ^ 2) 1
      rw [Real.dist_eq]
      by_contra hlt
      have habs := abs_lt.mp (not_le.mp hlt)
      exact hx_not ⟨by linarith, by linarith⟩
    rw [hχ0, mul_zero]
  · have hβ0 : shellBumpPar a₀ r₀ hr₀ y.1 = 0 :=
      (shellBumpPar a₀ r₀ hr₀).zero_of_le_dist (le_of_lt (not_le.mp hb_le))
    rw [hβ0, zero_mul]

lemma isNiceVF_augShellField {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) :
    IsNiceVF (augShellField a₀ r₀ hr₀ F) ∧
    tsupport (augShellField a₀ r₀ hr₀ F) ⊆
      closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2 := by
  let U_in : Set (Ambient n) := ball a₀ (15 * r₀ / 8) ×ˢ {x : Point | (1 : ℝ) / 3 < ‖x‖ ^ 2}
  have hU_in_open : IsOpen U_in :=
    isOpen_ball.prod (isOpen_lt continuous_const (continuous_norm.pow 2))
  have hU_in_sub : U_in ⊆ parameterRegion U := by
    rintro ⟨b, x⟩ ⟨hb, _⟩
    exact hballU (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hb) (by linarith))))
  let core : Ambient n → Point := fun z =>
    (shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) •
      (F.field z - (⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) • z.2)
  have hcore_cd : ContDiffOn ℝ ∞ core U_in := by
    have hnorm_sq : ContDiff ℝ ∞ (fun x : Point => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have hF_on : ContDiffOn ℝ ∞ F.field U_in := F.smooth.mono hU_in_sub
    have hbump : ContDiffOn ℝ ∞
        (fun z : Ambient n => shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) U_in :=
      (((shellBumpPar a₀ r₀ hr₀).contDiff.comp contDiff_fst).mul
        (shellBumpRad.contDiff.comp (hnorm_sq.comp contDiff_snd))).contDiffOn
    have hinner : ContDiffOn ℝ ∞ (fun z : Ambient n => ⟪z.2, F.field z⟫) U_in :=
      contDiff_snd.contDiffOn.inner ℝ hF_on
    have hdiv : ContDiffOn ℝ ∞ (fun z : Ambient n => ⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) U_in :=
      hinner.div ((hnorm_sq.comp contDiff_snd).contDiffOn) fun z hz =>
        ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hz.2)
    exact hbump.smul (hF_on.sub (hdiv.smul contDiff_snd.contDiffOn))
  have hshell_cd : ContDiff ℝ ∞ (shellField a₀ r₀ hr₀ F) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz_in : z.1 ∈ ball a₀ (29 * r₀ / 16) ∧ ‖z.2‖ ^ 2 ∈ Ioo ((5 : ℝ) / 12) (7 / 4)
    · have hz_U : z ∈ U_in :=
        ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz_in.1) (by linarith)),
         lt_trans (by norm_num) hz_in.2.1⟩
      have hev : shellField a₀ r₀ hr₀ F =ᶠ[𝓝 z] core := by
        filter_upwards [hU_in_open.mem_nhds hz_U] with y hy
        classical
        change (if y.1 ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖y.2‖ ^ 2 then core y else 0) = core y
        exact if_pos hy
      exact (hcore_cd.contDiffAt (hU_in_open.mem_nhds hz_U)).congr_of_eventuallyEq hev
    · have hK_mid : IsClosed (closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)}) :=
        isClosed_closedBall.prod (isClosed_Icc.preimage (continuous_norm.pow 2))
      have hz_out : z ∉ closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)} := by
        rintro ⟨hz1, hz2⟩
        apply hz_in
        refine ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz1) (by linarith)), ?_⟩
        exact ⟨lt_of_lt_of_le (by norm_num) hz2.1, lt_of_le_of_lt hz2.2 (by norm_num)⟩
      have hev0 : shellField a₀ r₀ hr₀ F =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_mid.isOpen_compl.mem_nhds hz_out] with y hy
        classical
        dsimp [shellField]
        split_ifs with hy_if
        · rw [shellBump_zero_outside hr₀ hy, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have haug_cd : ContDiff ℝ ∞ (augShellField a₀ r₀ hr₀ F) :=
    contDiff_const.prodMk hshell_cd
  have htsupp : tsupport (augShellField a₀ r₀ hr₀ F) ⊆
      closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2 := by
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
    rintro ⟨b, x⟩ hne
    have hsh_ne : shellField a₀ r₀ hr₀ F (b, x) ≠ 0 := by
      intro hz; apply hne; simp [augShellField, hz]
    have hmem_mid : ((b, x) : Ambient n) ∈
        closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)} := by
      by_contra hnot
      apply hsh_ne
      classical
      dsimp [shellField]
      split_ifs
      · rw [shellBump_zero_outside hr₀ hnot, zero_smul]
      · rfl
    refine ⟨closedBall_subset_closedBall (by linarith) hmem_mid.1, ?_⟩
    have hx2 : ‖x‖ ≤ 2 := by nlinarith [hmem_mid.2.2, norm_nonneg x]
    simpa using hx2
  have hcomp : IsCompact (closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact ⟨⟨haug_cd, hcomp.of_isClosed_subset (isClosed_tsupport _) htsupp⟩, htsupp⟩

lemma augShellField_fst_flow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), t)).1 = b := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  let f : ℝ → Parameters n := fun s => (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s)).1
  have hfd : ∀ s, HasDerivAt f 0 s :=
    fun s => (hasDerivAt_globalFlow_time hnice (b, x) s).fst
  have hconst : ∀ s, f s = f 0 := fun s =>
    is_const_of_deriv_eq_zero (fun r => (hfd r).differentiableAt) (fun r => (hfd r).deriv) s 0
  have h0 : f 0 = b := congr_arg Prod.fst (globalFlow_zero hnice (b, x))
  exact (hconst t).trans h0

lemma shellFlow_zero {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) :
    shellFlow a₀ r₀ hr₀ F (b, x, 0) = x := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  exact congr_arg Prod.snd (globalFlow_zero hnice (b, x))

lemma hasDerivAt_shellFlow_time {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => shellFlow a₀ r₀ hr₀ F (b, x, s))
      (shellField a₀ r₀ hr₀ F (b, shellFlow a₀ r₀ hr₀ F (b, x, t))) t := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hd := (hasDerivAt_globalFlow_time hnice (b, x) t).snd
  have hfst := augShellField_fst_flow hr₀ hballU F b x t
  have hpair : globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), t) =
      (b, shellFlow a₀ r₀ hr₀ F (b, x, t)) :=
    Prod.ext hfst rfl
  rw [hpair] at hd
  exact hd

lemma shellFlow_add {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (s t : ℝ) :
    shellFlow a₀ r₀ hr₀ F (b, shellFlow a₀ r₀ hr₀ F (b, x, s), t) =
      shellFlow a₀ r₀ hr₀ F (b, x, s + t) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hfst := augShellField_fst_flow hr₀ hballU F b x s
  have hp : (b, (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s)).2) =
      globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s) :=
    Prod.ext hfst.symm rfl
  dsimp [shellFlow]
  rw [hp, globalFlow_add hnice]

lemma shellFlow_norm_eq {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    ‖shellFlow a₀ r₀ hr₀ F (b, x, t)‖ = ‖x‖ := by
  let γ : ℝ → Point := fun s => shellFlow a₀ r₀ hr₀ F (b, x, s)
  let g : ℝ → ℝ := fun s => ‖γ s‖ ^ 2
  have hgd : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hdγ := hasDerivAt_shellFlow_time hr₀ hballU F b x s
    have hd_sq : HasDerivAt (fun r => ⟪γ r, γ r⟫)
        (⟪γ s, shellField a₀ r₀ hr₀ F (b, γ s)⟫ + ⟪shellField a₀ r₀ hr₀ F (b, γ s), γ s⟫) s :=
      hdγ.inner ℝ hdγ
    have hz1 : ⟪γ s, shellField a₀ r₀ hr₀ F (b, γ s)⟫ = 0 :=
      shellField_orthog a₀ r₀ hr₀ F b (γ s)
    have hz2 : ⟪shellField a₀ r₀ hr₀ F (b, γ s), γ s⟫ = 0 := by
      rw [real_inner_comm, hz1]
    rw [hz1, hz2, add_zero] at hd_sq
    have heq : g = fun r => ⟪γ r, γ r⟫ := by
      funext r; exact (real_inner_self_eq_norm_sq (γ r)).symm
    rwa [heq]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) t 0
  have h0 : γ 0 = x := shellFlow_zero hr₀ hballU F b x
  have hsq : ‖γ t‖ ^ 2 = ‖x‖ ^ 2 := by simpa [g, h0] using hconst
  nlinarith [norm_nonneg (γ t), norm_nonneg x]

lemma contDiff_shellFlow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) :
    ContDiff ℝ ∞ (shellFlow a₀ r₀ hr₀ F) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hreassoc : ContDiff ℝ ∞ (fun p : Parameters n × Point × ℝ => ((p.1, p.2.1), p.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  exact contDiff_snd.comp ((contDiff_infty_globalFlow hnice).comp hreassoc)

end
end WP_HA_R1_H1_R2_H1


namespace WP_HA_R1_H1_R2_H1

open Set Filter Topology Metric MeasureTheory intervalIntegral
open OMA.S_wp_hilbert_arnold_problem
open scoped ContDiff RealInnerProductSpace BigOperators NNReal

noncomputable section

/- ### 8. 3D Orthonormal Frames, Cross Product, and Great-Circle Sections -/

def cross3 (x y : Point) : Point :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma point_inner_eq (x y : Point) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

lemma point_norm_sq_eq (x : Point) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, point_inner_eq]
  ring

lemma inner_cross3_left (x y : Point) : ⟪x, cross3 x y⟫ = 0 := by
  rw [point_inner_eq]
  simp [cross3]
  ring

lemma inner_cross3_right (x y : Point) : ⟪y, cross3 x y⟫ = 0 := by
  rw [point_inner_eq]
  simp [cross3]
  ring

lemma norm_sq_cross3 (x y : Point) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [point_norm_sq_eq, point_norm_sq_eq, point_norm_sq_eq, point_inner_eq]
  simp [cross3]
  ring

structure IsONFrame (e₀ e₁ e₂ : Point) : Prop where
  norm₀ : ‖e₀‖ = 1
  norm₁ : ‖e₁‖ = 1
  norm₂ : ‖e₂‖ = 1
  orth₀₁ : ⟪e₀, e₁⟫ = 0
  orth₀₂ : ⟪e₀, e₂⟫ = 0
  orth₁₂ : ⟪e₁, e₂⟫ = 0

lemma isONFrame_cross3 {q₀ e_v : Point} (hq₀ : ‖q₀‖ = 1) (hev : ‖e_v‖ = 1) (horth : ⟪q₀, e_v⟫ = 0) :
    IsONFrame q₀ e_v (cross3 q₀ e_v) := by
  have hsq : ‖cross3 q₀ e_v‖ ^ 2 = 1 := by
    rw [norm_sq_cross3, hq₀, hev, horth]
    norm_num
  have hn : ‖cross3 q₀ e_v‖ = 1 := by nlinarith [norm_nonneg (cross3 q₀ e_v)]
  exact ⟨hq₀, hev, hn, horth, inner_cross3_left q₀ e_v, inner_cross3_right q₀ e_v⟩

lemma isONFrame_neg_third {e₀ e₁ e₂ : Point} (h : IsONFrame e₀ e₁ e₂) :
    IsONFrame e₀ e₁ (-e₂) :=
  ⟨h.norm₀, h.norm₁, by simp [h.norm₂], h.orth₀₁, by simp [h.orth₀₂], by simp [h.orth₁₂]⟩

lemma isONFrame_swap_last {e₀ e₁ e₂ : Point} (h : IsONFrame e₀ e₁ e₂) :
    IsONFrame e₀ e₂ e₁ :=
  ⟨h.norm₀, h.norm₂, h.norm₁, h.orth₀₂, h.orth₀₁, by rw [real_inner_comm]; exact h.orth₁₂⟩

lemma isONFrame_repr {e₀ e₁ e₂ : Point} (h : IsONFrame e₀ e₁ e₂) (x : Point) :
    x = ⟪e₀, x⟫ • e₀ + ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ := by
  let v : Fin 3 → Point := ![e₀, e₁, e₂]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h.norm₀, h.norm₁, h.norm₂, h.orth₀₁, h.orth₀₂, h.orth₁₂, real_inner_comm]
  let B : Module.Basis (Fin 3) ℝ Point :=
    basisOfOrthonormalOfCardEqFinrank horth (by simp)
  let y : Point := x - (⟪e₀, x⟫ • e₀ + ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂)
  have hy_orth : ∀ i : Fin 3, ⟪v i, y⟫ = 0 := by
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact h.orth₀₁
    have h20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm]; exact h.orth₀₂
    have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.orth₁₂
    intro i
    fin_cases i <;>
      simp [v, y, inner_sub_right, inner_add_right, inner_smul_right,
        h.norm₀, h.norm₁, h.norm₂, h.orth₀₁, h.orth₀₂, h.orth₁₂, h10, h20, h21]
  have hBy : ∑ i : Fin 3, B.repr y i • v i = y := by
    have hsum := B.sum_repr y
    have hBi : ∀ i, B i = v i := fun i => congr_fun (coe_basisOfOrthonormalOfCardEqFinrank horth _) i
    simpa [hBi] using hsum
  have hy_orth' : ∀ i : Fin 3, ⟪y, v i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hy_orth i
  have hy_self : ⟪y, y⟫ = 0 := by
    nth_rw 2 [← hBy]
    rw [Fin.sum_univ_three]
    simp [inner_add_right, inner_smul_right, hy_orth']
  have hy0 : y = 0 := inner_self_eq_zero.mp hy_self
  exact sub_eq_zero.mp hy0

lemma exists_isONFrame_of_unit (p : Point) (hp : ‖p‖ = 1) :
    ∃ f₁ f₂ : Point, IsONFrame p f₁ f₂ := by
  let u₀ : Point := EuclideanSpace.single 0 1
  let c₀ : Point := cross3 p u₀
  by_cases hc₀ : c₀ = 0
  · let f₁ : Point := EuclideanSpace.single 1 1
    have hf₁_norm : ‖f₁‖ = 1 := by simp [f₁]
    have hsq : ‖c₀‖ ^ 2 = 0 := by simp [hc₀]
    rw [norm_sq_cross3, hp, show ‖u₀‖ = 1 by simp [u₀]] at hsq
    have hp0_sq : ⟪p, u₀⟫ ^ 2 = 1 := by linarith
    have hp0_eq : ⟪p, u₀⟫ = p 0 := by
      rw [point_inner_eq]
      simp [u₀]
    rw [hp0_eq] at hp0_sq
    have hp_norm := point_norm_sq_eq p
    rw [hp, one_pow, hp0_sq] at hp_norm
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have horth : ⟪p, f₁⟫ = 0 := by
      rw [point_inner_eq]
      simp [f₁, hp1]
    exact ⟨f₁, cross3 p f₁, isONFrame_cross3 hp hf₁_norm horth⟩
  · have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
    let f₁ : Point := ‖c₀‖⁻¹ • c₀
    have hf₁_norm : ‖f₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc₀_pos, inv_mul_cancel₀ hc₀_pos.ne']
    have horth : ⟪p, f₁⟫ = 0 := by
      simp [f₁, c₀, inner_smul_right, inner_cross3_left]
    exact ⟨f₁, cross3 p f₁, isONFrame_cross3 hp hf₁_norm horth⟩

def gcSection (q₀ e_u : Point) (u : ℝ) : Point :=
  Real.cos u • q₀ + Real.sin u • e_u

def gcSectionDeriv (q₀ e_u : Point) (u : ℝ) : Point :=
  -Real.sin u • q₀ + Real.cos u • e_u

def gcCollar (q₀ e_v e_u : Point) (u s : ℝ) : Point :=
  Real.cos s • gcSection q₀ e_u u + Real.sin s • e_v

lemma contDiff_gcSection (q₀ e_u : Point) : ContDiff ℝ ∞ (gcSection q₀ e_u) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma hasDerivAt_gcSection (q₀ e_u : Point) (u : ℝ) :
    HasDerivAt (gcSection q₀ e_u) (gcSectionDeriv q₀ e_u u) u := by
  have h1 := (Real.hasDerivAt_cos u).smul_const q₀
  have h2 := (Real.hasDerivAt_sin u).smul_const e_u
  exact (h1.add h2).congr_deriv (by simp [gcSectionDeriv, neg_smul])

lemma gcSection_props {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) (u : ℝ) :
    ‖gcSection q₀ e_u u‖ = 1 ∧
    ‖gcSectionDeriv q₀ e_u u‖ = 1 ∧
    ⟪e_v, gcSection q₀ e_u u⟫ = 0 ∧
    ⟪e_v, gcSectionDeriv q₀ e_u u⟫ = 0 ∧
    ⟪gcSection q₀ e_u u, gcSectionDeriv q₀ e_u u⟫ = 0 ∧
    ⟪q₀, gcSection q₀ e_u u⟫ = Real.cos u ∧
    ⟪e_u, gcSection q₀ e_u u⟫ = Real.sin u := by
  have hq_eu : ⟪e_u, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
  have hev_q : ⟪e_v, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₁
  have hnorm1_sq : ‖gcSection q₀ e_u u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gcSection, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    linarith [Real.cos_sq_add_sin_sq u]
  have hnorm2_sq : ‖gcSectionDeriv q₀ e_u u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gcSectionDeriv, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    linarith [Real.cos_sq_add_sin_sq u]
  refine ⟨by nlinarith [norm_nonneg (gcSection q₀ e_u u)],
    by nlinarith [norm_nonneg (gcSectionDeriv q₀ e_u u)], ?_, ?_, ?_, ?_, ?_⟩
  · simp [gcSection, inner_add_right, inner_smul_right, hev_q, hf.orth₁₂]
  · simp [gcSectionDeriv, inner_add_right, inner_smul_right, hev_q, hf.orth₁₂]
  · simp only [gcSection, gcSectionDeriv, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    ring
  · simp [gcSection, inner_add_right, inner_smul_right, hf.norm₀, hf.orth₀₂]
  · simp [gcSection, inner_add_right, inner_smul_right, hf.norm₂, hq_eu]

lemma gcSection_injOn {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) :
    InjOn (gcSection q₀ e_u) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hsin : Real.sin u₁ = Real.sin u₂ := by
    have h1 := (gcSection_props hf u₁).2.2.2.2.2.2
    have h2 := (gcSection_props hf u₂).2.2.2.2.2.2
    rw [← h1, ← h2, heq]
  have ha1 := Real.arcsin_sin hu₁.1 hu₁.2
  have ha2 := Real.arcsin_sin hu₂.1 hu₂.2
  rw [← ha1, ← ha2, hsin]

lemma gcSection_of_orthog {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    {x : Point} (hx : ‖x‖ = 1) (hev : ⟪e_v, x⟫ = 0) (hq : 0 < ⟪q₀, x⟫) :
    x = gcSection q₀ e_u (Real.arcsin ⟪e_u, x⟫) := by
  have hrepr := isONFrame_repr hf x
  rw [hev, zero_smul, add_zero] at hrepr
  have hnorm_sq : ⟪q₀, x⟫ ^ 2 + ⟪e_u, x⟫ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [← real_inner_self_eq_norm_sq] at h1
    nth_rw 1 [hrepr] at h1
    nth_rw 1 [hrepr] at h1
    have hq_eu : ⟪e_u, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.orth₀₂, hq_eu] at *
    nlinarith
  have heu_le : |⟪e_u, x⟫| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ⟪q₀, x⟫]
  have hsin : Real.sin (Real.arcsin ⟪e_u, x⟫) = ⟪e_u, x⟫ :=
    Real.sin_arcsin (abs_le.mp heu_le).1 (abs_le.mp heu_le).2
  have hcos : Real.cos (Real.arcsin ⟪e_u, x⟫) = ⟪q₀, x⟫ := by
    rw [Real.cos_arcsin]
    have hsq_eq : 1 - ⟪e_u, x⟫ ^ 2 = ⟪q₀, x⟫ ^ 2 := by linarith
    rw [hsq_eq, Real.sqrt_sq hq.le]
  rw [gcSection, hcos, hsin]
  exact hrepr

lemma gcCollar_props {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) (u s : ℝ) :
    ‖gcCollar q₀ e_v e_u u s‖ = 1 ∧
    ⟪e_v, gcCollar q₀ e_v e_u u s⟫ = Real.sin s ∧
    ⟪q₀, gcCollar q₀ e_v e_u u s⟫ = Real.cos s * Real.cos u := by
  have hp := gcSection_props hf u
  have hnorm_sq : ‖gcCollar q₀ e_v e_u u s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have h_sec_ev : ⟪gcSection q₀ e_u u, e_v⟫ = 0 := by rw [real_inner_comm]; exact hp.2.2.1
    simp only [gcCollar, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp.1, hf.norm₁, hp.2.2.1, h_sec_ev]
    linarith [Real.cos_sq_add_sin_sq s]
  refine ⟨by nlinarith [norm_nonneg (gcCollar q₀ e_v e_u u s)], ?_, ?_⟩
  · simp [gcCollar, inner_add_right, inner_smul_right, hp.2.2.1, hf.norm₁]
  · simp [gcCollar, inner_add_right, inner_smul_right, hp.2.2.2.2.2.1, hf.orth₀₁]

/- ### 9. Stereographic Projection and Inverse -/

def stereoProj (p_inf f₁ f₂ x : Point) : ℂ :=
  ((⟪f₁, x⟫ : ℂ) + (⟪f₂, x⟫ : ℂ) * Complex.I) / (1 - (⟪p_inf, x⟫ : ℂ))

def stereoInv (p_inf f₁ f₂ : Point) (z : ℂ) : Point :=
  ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) • p_inf +
  (2 * z.re / (‖z‖ ^ 2 + 1)) • f₁ +
  (2 * z.im / (‖z‖ ^ 2 + 1)) • f₂

lemma inner_lt_one_of_unit_ne {p_inf x : Point} (hp : ‖p_inf‖ = 1) (hx : ‖x‖ = 1) (hne : x ≠ p_inf) :
    ⟪p_inf, x⟫ < 1 := by
  have hpos : 0 < ‖x - p_inf‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [← real_inner_self_eq_norm_sq] at hpos
  have hxp : ⟪x, p_inf⟫ = ⟪p_inf, x⟫ := real_inner_comm p_inf x
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hp, hx, hxp] at hpos
  norm_num at hpos
  linarith

lemma contDiffOn_stereoProj (p_inf f₁ f₂ : Point) :
    ContDiffOn ℝ ∞ (stereoProj p_inf f₁ f₂) {x : Point | ⟪p_inf, x⟫ < 1} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : Point => (⟪f₁, x⟫ : ℂ) + (⟪f₂, x⟫ : ℂ) * Complex.I)
      {x : Point | ⟪p_inf, x⟫ < 1} := by
    have hc : ContDiff ℝ ∞ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := Complex.ofRealCLM.contDiff
    have hi1 : ContDiff ℝ ∞ (fun x : Point => ⟪f₁, x⟫) := contDiff_const.inner ℝ contDiff_id
    have hi2 : ContDiff ℝ ∞ (fun x : Point => ⟪f₂, x⟫) := contDiff_const.inner ℝ contDiff_id
    exact ((hc.comp hi1).add ((hc.comp hi2).mul contDiff_const)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun x : Point => ((1 - ⟪p_inf, x⟫ : ℝ) : ℂ))
      {x : Point | ⟪p_inf, x⟫ < 1} := by
    have hc : ContDiff ℝ ∞ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := Complex.ofRealCLM.contDiff
    exact (hc.comp (contDiff_const.sub (contDiff_const.inner ℝ contDiff_id))).contDiffOn
  have h_inv : ContDiffOn ℝ ∞ (fun x : Point => (((1 - ⟪p_inf, x⟫ : ℝ) : ℂ))⁻¹)
      {x : Point | ⟪p_inf, x⟫ < 1} := by
    -- 1 / real = ofReal (1 / real)!
    have hc : ContDiff ℝ ∞ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := Complex.ofRealCLM.contDiff
    have hreal_inv : ContDiffOn ℝ ∞ (fun x : Point => (1 - ⟪p_inf, x⟫)⁻¹)
        {x : Point | ⟪p_inf, x⟫ < 1} :=
      (contDiff_const.sub (contDiff_const.inner ℝ contDiff_id)).contDiffOn.inv
        fun x hx => by
          dsimp at *
          linarith
    exact (hc.contDiffOn.comp hreal_inv (mapsTo_univ _ _)).congr fun x _ => by
      simp
  exact (h1.mul h_inv).congr fun x _ => by
    dsimp [stereoProj]
    push_cast
    ring

lemma contDiff_stereoInv (p_inf f₁ f₂ : Point) :
    ContDiff ℝ ∞ (stereoInv p_inf f₁ f₂) := by
  have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hden : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2 + 1) := hnsq.add contDiff_const
  have hden_ne : ∀ z : ℂ, ‖z‖ ^ 2 + 1 ≠ 0 := fun z => by positivity
  have hc1 : ContDiff ℝ ∞ (fun z : ℂ => (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) :=
    (hnsq.sub contDiff_const).div hden hden_ne
  have hc2 : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.re / (‖z‖ ^ 2 + 1)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).div hden hden_ne
  have hc3 : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.im / (‖z‖ ^ 2 + 1)) :=
    (contDiff_const.mul Complex.imCLM.contDiff).div hden hden_ne
  exact ((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).add (hc3.smul contDiff_const)

lemma stereoInv_stereoProj {p_inf f₁ f₂ : Point} (hf : IsONFrame p_inf f₁ f₂)
    {x : Point} (hx : ‖x‖ = 1) (hne : x ≠ p_inf) :
    stereoInv p_inf f₁ f₂ (stereoProj p_inf f₁ f₂ x) = x := by
  let t : ℝ := ⟪p_inf, x⟫
  let a : ℝ := ⟪f₁, x⟫
  let b : ℝ := ⟪f₂, x⟫
  have ht_lt : t < 1 := inner_lt_one_of_unit_ne hf.norm₀ hx hne
  have h1mt : 1 - t ≠ 0 := by linarith
  have hrepr : x = t • p_inf + a • f₁ + b • f₂ := isONFrame_repr hf x
  have hsq_sum : t ^ 2 + a ^ 2 + b ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [← real_inner_self_eq_norm_sq] at h1
    nth_rw 1 [hrepr] at h1
    nth_rw 1 [hrepr] at h1
    have hf10 : ⟪f₁, p_inf⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₁
    have hf20 : ⟪f₂, p_inf⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
    have hf21 : ⟪f₂, f₁⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₁₂
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₁, hf.norm₂,
      hf.orth₀₁, hf.orth₀₂, hf.orth₁₂, hf10, hf20, hf21] at h1
    nlinarith
  let z := stereoProj p_inf f₁ f₂ x
  let u_re : ℝ := a / (1 - t)
  let u_im : ℝ := b / (1 - t)
  have hz_eq : z = (u_re : ℂ) + (u_im : ℂ) * Complex.I := by
    have hden_c : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    change ((a : ℂ) + (b : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ)) = _
    rw [hden_c]
    dsimp [u_re, u_im]
    push_cast
    field_simp [show ((1 : ℂ) - (t : ℂ)) ≠ 0 by rw [hden_c]; exact Complex.ofReal_ne_zero.mpr h1mt]
  have hz_re : z.re = a / (1 - t) := by
    have := congr_arg Complex.re hz_eq
    simp at this
    exact this
  have hz_im : z.im = b / (1 - t) := by
    have := congr_arg Complex.im hz_eq
    simp at this
    exact this
  have hz_nsq : ‖z‖ ^ 2 = (a ^ 2 + b ^ 2) / (1 - t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    field_simp
  have hab_eq : a ^ 2 + b ^ 2 = 1 - t ^ 2 := by linarith
  have hz_nsq2 : ‖z‖ ^ 2 = (1 + t) / (1 - t) := by
    rw [hz_nsq, hab_eq]
    field_simp
    ring
  have hc1 : (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) = t := by
    rw [hz_nsq2]
    field_simp
    ring
  have hc2 : 2 * z.re / (‖z‖ ^ 2 + 1) = a := by
    rw [hz_re, hz_nsq2]
    field_simp
    ring
  have hc3 : 2 * z.im / (‖z‖ ^ 2 + 1) = b := by
    rw [hz_im, hz_nsq2]
    field_simp
    ring
  change ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) • p_inf +
    (2 * z.re / (‖z‖ ^ 2 + 1)) • f₁ + (2 * z.im / (‖z‖ ^ 2 + 1)) • f₂ = x
  rw [hc1, hc2, hc3, ← hrepr]

lemma stereoProj_injOn {p_inf f₁ f₂ : Point} (hf : IsONFrame p_inf f₁ f₂) :
    InjOn (stereoProj p_inf f₁ f₂) {x : Point | ‖x‖ = 1 ∧ x ≠ p_inf} := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [← stereoInv_stereoProj hf hx₁.1 hx₁.2, ← stereoInv_stereoProj hf hx₂.1 hx₂.2, heq]

lemma stereoProj_fderiv_im_ne_zero {p_inf f₁ f₂ : Point} (hf : IsONFrame p_inf f₁ f₂)
    {x w₁ w₂ : Point} (hx : ‖x‖ = 1) (hne : x ≠ p_inf)
    (hw₁ : ⟪x, w₁⟫ = 0) (hw₂ : ⟪x, w₂⟫ = 0)
    (hw₁_norm : ‖w₁‖ = 1) (hw₂_norm : ‖w₂‖ = 1) (horth : ⟪w₁, w₂⟫ = 0) :
    let dπ := fderiv ℝ (stereoProj p_inf f₁ f₂) x
    dπ w₁ ≠ 0 ∧ (dπ w₂ / dπ w₁).im ≠ 0 := by
  intro dπ
  have hopen : IsOpen {y : Point | ⟪p_inf, y⟫ < 1} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hx_mem : x ∈ {y : Point | ⟪p_inf, y⟫ < 1} := inner_lt_one_of_unit_ne hf.norm₀ hx hne
  have hdπ_at : HasFDerivAt (stereoProj p_inf f₁ f₂) dπ x :=
    (((contDiffOn_stereoProj p_inf f₁ f₂).contDiffAt
      (hopen.mem_nhds hx_mem)).differentiableAt (by simp)).hasFDerivAt
  have hdπ_inj : ∀ v : Point, ⟪x, v⟫ = 0 → dπ v = 0 → v = 0 := by
    intro v hxv hd0
    by_contra hv_ne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : Point := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hxu : ⟪x, u⟫ = 0 := by simp [u, inner_smul_right, hxv]
    let c : ℝ → Point := fun t => Real.cos t • x + Real.sin t • u
    have hc0 : c 0 = x := by simp [c]
    have hcd0 : HasDerivAt c u 0 := by
      have h1 := (Real.hasDerivAt_cos 0).smul_const x
      have h2 := (Real.hasDerivAt_sin 0).smul_const u
      exact (h1.add h2).congr_deriv (by simp)
    have hc_unit : ∀ t, ‖c t‖ = 1 := by
      intro t
      have hux : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact hxu
      have hsq : ‖c t‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hu_norm, hxu, hux]
        linarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (c t)]
    have hc_cont : ContinuousAt c 0 := hcd0.continuousAt
    have hev_ne : ∀ᶠ t in 𝓝 (0 : ℝ), c t ≠ p_inf :=
      hc_cont.eventually (isOpen_ne.mem_nhds (by simpa [hc0] using hne))
    have hev_id : (fun t => stereoInv p_inf f₁ f₂ (stereoProj p_inf f₁ f₂ (c t))) =ᶠ[𝓝 0] c := by
      filter_upwards [hev_ne] with t ht
      exact stereoInv_stereoProj hf (hc_unit t) ht
    have hdπ_c0 : HasFDerivAt (stereoProj p_inf f₁ f₂) dπ (c 0) := by rwa [hc0]
    have hd_comp1 : HasDerivAt (fun t => stereoProj p_inf f₁ f₂ (c t)) (dπ u) 0 :=
      hdπ_c0.comp_hasDerivAt 0 hcd0
    have hdπu : dπ u = 0 := by simp [u, hd0]
    rw [hdπu] at hd_comp1
    have hd_inv : HasFDerivAt (stereoInv p_inf f₁ f₂)
        (fderiv ℝ (stereoInv p_inf f₁ f₂) (stereoProj p_inf f₁ f₂ (c 0)))
        (stereoProj p_inf f₁ f₂ (c 0)) :=
      ((contDiff_stereoInv p_inf f₁ f₂).differentiable (by simp) _).hasFDerivAt
    have hd_comp2 : HasDerivAt
        (stereoInv p_inf f₁ f₂ ∘ fun t => stereoProj p_inf f₁ f₂ (c t)) 0 0 := by
      have hraw := hd_inv.comp_hasDerivAt 0 hd_comp1
      exact hraw.congr_deriv (map_zero _)
    have hd_eq : u = 0 := hcd0.unique (hd_comp2.congr_of_eventuallyEq hev_id.symm)
    rw [hd_eq, norm_zero] at hu_norm
    norm_num at hu_norm
  have hw1_ne0 : w₁ ≠ 0 := by intro hz; rw [hz, norm_zero] at hw₁_norm; norm_num at hw₁_norm
  have hd1_ne0 : dπ w₁ ≠ 0 := fun hz => hw1_ne0 (hdπ_inj w₁ hw₁ hz)
  refine ⟨hd1_ne0, ?_⟩
  intro him0
  let r : ℝ := (dπ w₂ / dπ w₁).re
  have hratio : dπ w₂ / dπ w₁ = (r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simp [him0]
  have hlin : dπ (w₂ - r • w₁) = 0 := by
    rw [map_sub, dπ.map_smul]
    have hw2_eq : dπ w₂ = (r : ℂ) * dπ w₁ := (div_eq_iff hd1_ne0).mp hratio
    rw [hw2_eq]
    change (r : ℂ) * dπ w₁ - r • dπ w₁ = 0
    rw [Complex.real_smul, sub_self]
  have htan : ⟪x, w₂ - r • w₁⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hw₁, hw₂]
    ring
  have hzero := hdπ_inj (w₂ - r • w₁) htan hlin
  have hw2_inner : ⟪w₂, w₂ - r • w₁⟫ = 0 := by simp [hzero]
  have horth' : ⟪w₂, w₁⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw₂_norm, horth'] at hw2_inner
  norm_num at hw2_inner

lemma stereoProj_swap_conj (p_inf f₁ f₂ x : Point) :
    stereoProj p_inf f₂ f₁ x = Complex.I * starRingEnd ℂ (stereoProj p_inf f₁ f₂ x) := by
  let d : ℝ := 1 - ⟪p_inf, x⟫
  have hd : (1 : ℂ) - (⟪p_inf, x⟫ : ℂ) = (d : ℂ) := by dsimp [d]; push_cast; ring
  dsimp [stereoProj]
  rw [hd]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext
  · simp
  · simp

/- ### 10. Planar Complex Winding Number and Crossing Jump Lemma -/

def loopIntegral (γ₁ : ℝ → ℂ) (t₁ : ℝ) (γ₂ : ℝ → ℂ) (u₁ u₂ : ℝ) (z : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..t₁, deriv γ₁ t / (γ₁ t - z)) -
  (∫ u in u₁..u₂, deriv γ₂ u / (γ₂ u - z))

def windingInt (γ₁ : ℝ → ℂ) (t₁ : ℝ) (γ₂ : ℝ → ℂ) (u₁ u₂ : ℝ) (z : ℂ) : ℤ :=
  ⌊(loopIntegral γ₁ t₁ γ₂ u₁ u₂ z / (2 * Real.pi * Complex.I)).re + 1 / 2⌋

lemma exp_integral_logDeriv_eq {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t, HasDerivAt γ (deriv γ t) t)
    (hd_cont : Continuous (deriv γ))
    {z : ℂ} (hz : ∀ t ∈ Icc a b, γ t ≠ z) :
    Complex.exp (∫ t in a..b, deriv γ t / (γ t - z)) = (γ b - z) / (γ a - z) := by
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt).continuousOn
  have hsub_ne : ∀ t ∈ Icc a b, γ t - z ≠ 0 := fun t ht => sub_ne_zero.mpr (hz t ht)
  let g : ℝ → ℂ := fun s => deriv γ s / (γ s - z)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hd_cont.continuousOn.div (hγ_cont.sub continuousOn_const) hsub_ne
  let g_ext : ℝ → ℂ := fun s => g (projIcc a b hab s)
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc a b hab s).2
  let F : ℝ → ℂ := fun t => ∫ s in a..t, g_ext s
  have hF_deriv : ∀ t, HasDerivAt F (g_ext t) t := fun t =>
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_ext_cont.intervalIntegrable a t)
      (hg_ext_cont.stronglyMeasurableAtFilter _ _)
      hg_ext_cont.continuousAt).hasDerivAt
  let H : ℝ → ℂ := fun t => (γ t - z) * Complex.exp (-F t)
  have hH_deriv : ∀ t, HasDerivAt H
      (deriv γ t * Complex.exp (-F t) + (γ t - z) * (-g_ext t * Complex.exp (-F t))) t := by
    intro t
    have h1 := (hγ t).sub_const z
    have h2 : HasDerivAt (fun s => Complex.exp (-F s)) (Complex.exp (-F t) * (-g_ext t)) t :=
      ((Complex.hasDerivAt_exp (-F t)).scomp t (hF_deriv t).neg).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    exact (h1.mul h2).congr_deriv (by ring)
  have hH_zero_on : ∀ t ∈ Icc a b, deriv H t = 0 := by
    intro t ht
    rw [(hH_deriv t).deriv]
    have hgt : g_ext t = deriv γ t / (γ t - z) := by simp [g_ext, g, projIcc_of_mem hab ht]
    rw [hgt]
    have hne := hsub_ne t ht
    field_simp
    ring
  have hH_eq : H b = H a := by
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (C := 0) (fun t _ => (hH_deriv t).differentiableAt)
      (fun t ht => by simp [hH_zero_on t ht])
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    exact hmvt
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = ∫ s in a..b, g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    simp [g_ext, projIcc_of_mem hab hs]
  have hHa : H a = γ a - z := by simp [H, hFa]
  have hHb : H b = (γ b - z) * Complex.exp (-(∫ s in a..b, g s)) := by simp [H, hFb]
  rw [hHa, hHb] at hH_eq
  have hmul : (γ b - z) = (γ a - z) * Complex.exp (∫ s in a..b, g s) := by
    calc γ b - z
      _ = (γ b - z) * Complex.exp (-(∫ s in a..b, g s)) * Complex.exp (∫ s in a..b, g s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (γ a - z) * Complex.exp (∫ s in a..b, g s) := by rw [hH_eq]
  exact ((div_eq_iff (hsub_ne a ⟨le_rfl, hab⟩)).mpr (by rw [mul_comm]; exact hmul)).symm

lemma windingInt_spec {γ₁ : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    {γ₂ : ℝ → ℂ} {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    (hγ₁ : ∀ t, HasDerivAt γ₁ (deriv γ₁ t) t) (hd₁ : Continuous (deriv γ₁))
    (hγ₂ : ∀ u, HasDerivAt γ₂ (deriv γ₂ u) u) (hd₂ : Continuous (deriv γ₂))
    (hend0 : γ₁ 0 = γ₂ u₁) (hend1 : γ₁ t₁ = γ₂ u₂)
    {z : ℂ} (hz₁ : ∀ t ∈ Icc 0 t₁, γ₁ t ≠ z) (hz₂ : ∀ u ∈ Icc u₁ u₂, γ₂ u ≠ z) :
    loopIntegral γ₁ t₁ γ₂ u₁ u₂ z =
      (windingInt γ₁ t₁ γ₂ u₁ u₂ z : ℂ) * (2 * Real.pi * Complex.I) := by
  have he1 := exp_integral_logDeriv_eq ht₁ hγ₁ hd₁ hz₁
  have he2 := exp_integral_logDeriv_eq hu hγ₂ hd₂ hz₂
  rw [hend0, hend1] at he1
  have hexp : Complex.exp (loopIntegral γ₁ t₁ γ₂ u₁ u₂ z) = 1 := by
    dsimp [loopIntegral]
    rw [Complex.exp_sub, he1, he2, div_self]
    exact div_ne_zero (sub_ne_zero.mpr (hz₂ u₂ ⟨hu, le_rfl⟩))
      (sub_ne_zero.mpr (hz₂ u₁ ⟨le_rfl, hu⟩))
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : loopIntegral γ₁ t₁ γ₂ u₁ u₂ z / (2 * Real.pi * Complex.I) = (k : ℂ) := by
    rw [hk, mul_div_cancel_right₀ _ h2pi_ne]
  have hw : windingInt γ₁ t₁ γ₂ u₁ u₂ z = k := by
    dsimp [windingInt]
    rw [hdiv]
    simp only [Complex.intCast_re]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hw, hk]

lemma continuousAt_param_logDeriv_integral {γ : ℝ → ℂ} {a b : ℝ}
    (hγ_cont : Continuous γ) (hd_cont : Continuous (deriv γ))
    {z₀ : ℂ} (hz₀ : ∀ t ∈ uIcc a b, γ t ≠ z₀) :
    ContinuousAt (fun z => ∫ t in a..b, deriv γ t / (γ t - z)) z₀ := by
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := a) (b := b))
    (hγ_cont.dist continuous_const).continuousOn
  have hd_pos : 0 < dist (γ t_min) z₀ := dist_pos.mpr (hz₀ t_min ht_min)
  let r : ℝ := dist (γ t_min) z₀ / 2
  have hr_pos : 0 < r := half_pos hd_pos
  obtain ⟨M_d, hMd⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hd_cont.continuousOn
  let C_b : ℝ := (max M_d 0 + 1) / r
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C_b) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
    have hcont_z : ContinuousOn (fun t => deriv γ t / (γ t - z)) (uIoc a b) := by
      refine (hd_cont.continuousOn.mono uIoc_subset_uIcc).div
        ((hγ_cont.continuousOn.mono uIoc_subset_uIcc).sub continuousOn_const) fun t ht => ?_
      have h1 : dist (γ t_min) z₀ ≤ dist (γ t) z₀ := hmin (uIoc_subset_uIcc ht)
      have h2 : dist z z₀ < r := hz
      have h3 : dist (γ t) z₀ ≤ dist (γ t) z + dist z z₀ := dist_triangle _ _ _
      have hgt : 0 < dist (γ t) z := by dsimp [r] at h2; linarith
      exact sub_ne_zero.mpr (dist_pos.mp hgt)
    exact hcont_z.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht_Icc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have h1 : dist (γ t_min) z₀ ≤ dist (γ t) z₀ := hmin ht_Icc
    have h2 : dist z z₀ < r := hz
    have h3 : dist (γ t) z₀ ≤ dist (γ t) z + dist z z₀ := dist_triangle _ _ _
    have hgt : r ≤ ‖γ t - z‖ := by
      rw [← dist_eq_norm]
      dsimp [r] at h2 ⊢
      linarith
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ hr_pos hgt
    have hm := hMd t ht_Icc
    linarith [le_max_left M_d 0]
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have ht_Icc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr (hz₀ t ht_Icc))

lemma windingInt_const_along_path {γ₁ : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    {γ₂ : ℝ → ℂ} {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    (hγ₁ : ∀ t, HasDerivAt γ₁ (deriv γ₁ t) t) (hd₁ : Continuous (deriv γ₁))
    (hγ₂ : ∀ u, HasDerivAt γ₂ (deriv γ₂ u) u) (hd₂ : Continuous (deriv γ₂))
    (hend0 : γ₁ 0 = γ₂ u₁) (hend1 : γ₁ t₁ = γ₂ u₂)
    {p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hp_cont : ContinuousOn p (Icc a b))
    (hp₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 t₁, γ₁ t ≠ p s)
    (hp₂ : ∀ s ∈ Icc a b, ∀ u ∈ Icc u₁ u₂, γ₂ u ≠ p s) :
    windingInt γ₁ t₁ γ₂ u₁ u₂ (p b) = windingInt γ₁ t₁ γ₂ u₁ u₂ (p a) := by
  have hγ₁_cont : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t => (hγ₁ t).continuousAt
  have hγ₂_cont : Continuous γ₂ := continuous_iff_continuousAt.mpr fun u => (hγ₂ u).continuousAt
  let q : ℝ → ℝ := fun s =>
    (loopIntegral γ₁ t₁ γ₂ u₁ u₂ (p s) / (2 * Real.pi * Complex.I)).re
  have hq_cont : ContinuousOn q (Icc a b) := by
    intro s hs
    have hc1 := continuousAt_param_logDeriv_integral (a := 0) (b := t₁) hγ₁_cont hd₁
      (by rw [uIcc_of_le ht₁]; exact hp₁ s hs)
    have hc2 := continuousAt_param_logDeriv_integral (a := u₁) (b := u₂) hγ₂_cont hd₂
      (by rw [uIcc_of_le hu]; exact hp₂ s hs)
    have hc_loop : ContinuousAt (loopIntegral γ₁ t₁ γ₂ u₁ u₂) (p s) := hc1.sub hc2
    have hc_real : ContinuousAt (fun z => (loopIntegral γ₁ t₁ γ₂ u₁ u₂ z /
        (2 * Real.pi * Complex.I)).re) (p s) :=
      Complex.reCLM.continuous.continuousAt.comp (hc_loop.div_const _)
    exact hc_real.comp_continuousWithinAt (hp_cont s hs)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq_int : ∀ s ∈ Icc a b, q s = (windingInt γ₁ t₁ γ₂ u₁ u₂ (p s) : ℝ) := by
    intro s hs
    have hspec := windingInt_spec ht₁ hu hγ₁ hd₁ hγ₂ hd₂ hend0 hend1 (hp₁ s hs) (hp₂ s hs)
    dsimp [q]
    rw [hspec, mul_div_cancel_right₀ _ h2pi_ne, Complex.intCast_re]
  by_contra hne
  let k_a := windingInt γ₁ t₁ γ₂ u₁ u₂ (p a)
  let k_b := windingInt γ₁ t₁ γ₂ u₁ u₂ (p b)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let mid : ℝ := (k_b : ℝ) + 1 / 2
    have hqa : q a = (k_a : ℝ) := hq_int a ⟨le_rfl, hab⟩
    have hqb : q b = (k_b : ℝ) := hq_int b ⟨hab, le_rfl⟩
    have hle_kb : (k_b : ℝ) + 1 ≤ (k_a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmid_mem : mid ∈ Icc (q b) (q a) := by
      rw [hqa, hqb]
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc' hab hq_cont hmid_mem
    rw [hq_int s hs] at hqs
    let m_s := windingInt γ₁ t₁ γ₂ u₁ u₂ (p s)
    have h2 : (2 * m_s : ℝ) = (2 * k_b + 1 : ℝ) := by dsimp [m_s, mid] at hqs; linarith
    have h2_int : 2 * m_s = 2 * k_b + 1 := by exact_mod_cast h2
    omega
  · let mid : ℝ := (k_a : ℝ) + 1 / 2
    have hqa : q a = (k_a : ℝ) := hq_int a ⟨le_rfl, hab⟩
    have hqb : q b = (k_b : ℝ) := hq_int b ⟨hab, le_rfl⟩
    have hle_ka : (k_a : ℝ) + 1 ≤ (k_b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hmid_mem : mid ∈ Icc (q a) (q b) := by
      rw [hqa, hqb]
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc hab hq_cont hmid_mem
    rw [hq_int s hs] at hqs
    let m_s := windingInt γ₁ t₁ γ₂ u₁ u₂ (p s)
    have h2 : (2 * m_s : ℝ) = (2 * k_a + 1 : ℝ) := by dsimp [m_s, mid] at hqs; linarith
    have h2_int : 2 * m_s = 2 * k_a + 1 := by exact_mod_cast h2
    omega

lemma clog_sub_clog_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

lemma clog_sub_clog_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(Real.pi * Complex.I) := by
  have hw' : 0 < (-w).im := by simp; linarith
  have h := clog_sub_clog_neg_of_im_pos hw'
  rw [neg_neg] at h
  linear_combination -h

lemma slitPlane_short_arc_integral {γ₂ : ℝ → ℂ} {u_star δ : ℝ} (hδ : 0 < δ)
    (hγ₂ : ∀ u, HasDerivAt γ₂ (deriv γ₂ u) u) (hd₂ : Continuous (deriv γ₂))
    {n_vec : ℂ} (hn : n_vec ≠ 0) {z : ℂ}
    (hslit : ∀ u ∈ Icc (u_star - δ) (u_star + δ), (γ₂ u - z) / n_vec ∈ Complex.slitPlane) :
    ∫ u in (u_star - δ)..(u_star + δ), deriv γ₂ u / (γ₂ u - z) =
      Complex.log ((γ₂ (u_star + δ) - z) / n_vec) -
      Complex.log ((γ₂ (u_star - δ) - z) / n_vec) := by
  have hle : u_star - δ ≤ u_star + δ := by linarith
  have hderiv : ∀ u ∈ uIcc (u_star - δ) (u_star + δ),
      HasDerivAt (fun s => Complex.log ((γ₂ s - z) / n_vec)) (deriv γ₂ u / (γ₂ u - z)) u := by
    rw [uIcc_of_le hle]
    intro u hu
    have hw_slit := hslit u hu
    have hw_ne : (γ₂ u - z) / n_vec ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hgz_ne : γ₂ u - z ≠ 0 := fun hz0 => hw_ne (by simp [hz0])
    have hd_inner : HasDerivAt (fun s => (γ₂ s - z) / n_vec) (deriv γ₂ u / n_vec) u :=
      ((hγ₂ u).sub_const z).div_const n_vec
    have hd_log := (Complex.hasDerivAt_log hw_slit).scomp u hd_inner
    refine hd_log.congr_deriv ?_
    change (deriv γ₂ u / n_vec) • (((γ₂ u - z) / n_vec)⁻¹) = deriv γ₂ u / (γ₂ u - z)
    rw [smul_eq_mul]
    field_simp
  have hint : IntervalIntegrable (fun u => deriv γ₂ u / (γ₂ u - z)) volume (u_star - δ) (u_star + δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    refine hd₂.continuousOn.div ((continuous_iff_continuousAt.mpr fun u =>
      (hγ₂ u).continuousAt).continuousOn.sub continuousOn_const) fun u hu => ?_
    have hw_ne := Complex.slitPlane_ne_zero (hslit u hu)
    exact fun hz0 => hw_ne (by simp [hz0])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma windingInt_crossing_jump {γ₁ : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    {γ₂ : ℝ → ℂ} {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    (hγ₁ : ∀ t, HasDerivAt γ₁ (deriv γ₁ t) t) (hd₁ : Continuous (deriv γ₁))
    (hγ₂_cd : ContDiff ℝ 2 γ₂)
    (hγ₂_inj : InjOn γ₂ (Icc u₁ u₂))
    (hend0 : γ₁ 0 = γ₂ u₁) (hend1 : γ₁ t₁ = γ₂ u₂)
    {u_star : ℝ} (hu_star : u_star ∈ Ioo u₁ u₂)
    (hnot_γ₁ : ∀ t ∈ Icc 0 t₁, γ₁ t ≠ γ₂ u_star)
    (hv_ne : deriv γ₂ u_star ≠ 0)
    {c : ℝ → ℂ} {c' : ℂ} (hc0 : c 0 = γ₂ u_star) (hcd : HasDerivAt c c' 0)
    (him_pos : 0 < (c' / deriv γ₂ u_star).im) :
    ∃ ε₀ > 0, ∀ h ∈ Ioo 0 ε₀,
      (∀ t ∈ Icc 0 t₁, γ₁ t ≠ c h) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ c h) ∧
      (∀ t ∈ Icc 0 t₁, γ₁ t ≠ c (-h)) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ c (-h)) ∧
      windingInt γ₁ t₁ γ₂ u₁ u₂ (c h) - windingInt γ₁ t₁ γ₂ u₁ u₂ (c (-h)) = -1 := by
  have hγ₂ : ∀ u, HasDerivAt γ₂ (deriv γ₂ u) u := fun u =>
    ((hγ₂_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt
  have hd₂_cd : ContDiff ℝ 1 (deriv γ₂) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hγ₂_cd).deriv_of_isOpen isOpen_univ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hd₂ : Continuous (deriv γ₂) := hd₂_cd.continuous
  have hdd₂_cont : Continuous (deriv (deriv γ₂)) :=
    (contDiffOn_univ.mp (hd₂_cd.contDiffOn.deriv_of_isOpen isOpen_univ
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuous
  let v_star : ℂ := deriv γ₂ u_star
  have hv_star_ne : v_star ≠ 0 := hv_ne
  have hv_pos : 0 < ‖v_star‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨L₂, hL₂⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn
    hdd₂_cont.continuousOn
  let C₂ : ℝ := max L₂ 0 + 1
  have hC₂_pos : 0 < C₂ := by positivity
  have hR₂ : ∀ u ∈ Icc u₁ u₂, ‖γ₂ u - γ₂ u_star - ((u - u_star : ℝ) : ℂ) * v_star‖ ≤
      C₂ * |u - u_star| ^ 2 := by
    intro u hu_mem
    let g₂ : ℝ → ℂ := fun s => γ₂ s - ((s - u_star : ℝ) : ℂ) * v_star
    have hg₂_has : ∀ s, HasDerivAt g₂ (deriv γ₂ s - v_star) s := by
      intro s
      have hd_lin : HasDerivAt (fun r : ℝ => ((r - u_star : ℝ) : ℂ) * v_star) v_star s := by
        have h1 : HasDerivAt (fun r : ℝ => ((r - u_star : ℝ) : ℂ)) (Complex.ofRealCLM 1) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).sub_const u_star)
        simpa using h1.mul_const v_star
      exact (hγ₂ s).sub hd_lin
    have hd₂_diff : Differentiable ℝ (deriv γ₂) := hd₂_cd.differentiable one_ne_zero
    have hd₂_step : ∀ s ∈ uIcc u_star u, ‖deriv g₂ s‖ ≤ C₂ * |u - u_star| := by
      intro s hs
      have hs_Icc : s ∈ Icc u₁ u₂ := by
        rcases le_total u_star u with hle | hge
        · rw [uIcc_of_le hle] at hs; exact ⟨le_trans hu_star.1.le hs.1, le_trans hs.2 hu_mem.2⟩
        · rw [uIcc_of_ge hge] at hs; exact ⟨le_trans hu_mem.1 hs.1, le_trans hs.2 hu_star.2.le⟩
      have hsu : |s - u_star| ≤ |u - u_star| := by
        rcases le_total u_star u with hle | hge
        · rw [uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs.2]
        · rw [uIcc_of_ge hge] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [hs.1]
      rw [(hg₂_has s).deriv]
      have hmvt_d := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_deriv_le
        (C := C₂) (fun r _ => hd₂_diff r)
        (fun r hr => by linarith [hL₂ r hr, le_max_left L₂ 0])
        ⟨hu_star.1.le, hu_star.2.le⟩ hs_Icc
      rw [Real.norm_eq_abs] at hmvt_d
      exact le_trans hmvt_d (mul_le_mul_of_nonneg_left hsu hC₂_pos.le)
    have hmvt_g := (convex_uIcc u_star u).norm_image_sub_le_of_norm_deriv_le
      (C := C₂ * |u - u_star|) (fun s _ => (hg₂_has s).differentiableAt)
      hd₂_step left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at hmvt_g
    have hg_diff_val : g₂ u - g₂ u_star = γ₂ u - γ₂ u_star - ((u - u_star : ℝ) : ℂ) * v_star := by
      dsimp [g₂]
      push_cast
      ring
    rw [hg_diff_val] at hmvt_g
    calc ‖γ₂ u - γ₂ u_star - ((u - u_star : ℝ) : ℂ) * v_star‖
      _ ≤ C₂ * |u - u_star| * |u - u_star| := hmvt_g
      _ = C₂ * |u - u_star| ^ 2 := by ring
  let δ : ℝ := min (min ((u_star - u₁) / 2) ((u₂ - u_star) / 2)) (‖v_star‖ / (8 * C₂))
  have hδ_pos : 0 < δ := lt_min
    (lt_min (by linarith [hu_star.1]) (by linarith [hu_star.2]))
    (div_pos hv_pos (by positivity))
  have hδ_u₁ : u₁ < u_star - δ := by
    have : δ ≤ (u_star - u₁) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hu_star.1]
  have hδ_u₂ : u_star + δ < u₂ := by
    have : δ ≤ (u₂ - u_star) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hu_star.2]
  have hδ_C₂ : C₂ * δ / ‖v_star‖ ≤ 1 / 8 := by
    have hle : δ ≤ ‖v_star‖ / (8 * C₂) := min_le_right _ _
    calc C₂ * δ / ‖v_star‖
      _ ≤ C₂ * (‖v_star‖ / (8 * C₂)) / ‖v_star‖ := by gcongr
      _ = 1 / 8 := by field_simp [hv_pos.ne', hC₂_pos.ne']
  have hγ₁_cont : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t => (hγ₁ t).continuousAt
  have hγ₂_cont : Continuous γ₂ := hγ₂_cd.continuous
  let K_far : Set ℂ := (γ₁ '' Icc 0 t₁) ∪ (γ₂ '' Icc u₁ (u_star - δ)) ∪ (γ₂ '' Icc (u_star + δ) u₂)
  have hK_far_comp : IsCompact K_far :=
    ((isCompact_Icc.image hγ₁_cont).union (isCompact_Icc.image hγ₂_cont)).union
      (isCompact_Icc.image hγ₂_cont)
  have hnot_far : γ₂ u_star ∉ K_far := by
    rintro ((⟨t, ht, heq⟩ | ⟨u, hu_l, heq⟩) | ⟨u, hu_r, heq⟩)
    · exact hnot_γ₁ t ht heq
    · have heq_u := hγ₂_inj ⟨hu_l.1, le_trans hu_l.2 (by linarith)⟩ ⟨hu_star.1.le, hu_star.2.le⟩ heq
      linarith [hu_l.2]
    · have heq_u := hγ₂_inj ⟨le_trans (by linarith) hu_r.1, hu_r.2⟩ ⟨hu_star.1.le, hu_star.2.le⟩ heq
      linarith [hu_r.1]
  let I_far : ℂ → ℂ := fun z =>
    (∫ t in (0 : ℝ)..t₁, deriv γ₁ t / (γ₁ t - z)) -
    (∫ u in u₁..(u_star - δ), deriv γ₂ u / (γ₂ u - z)) -
    (∫ u in (u_star + δ)..u₂, deriv γ₂ u / (γ₂ u - z))
  have hIfar_cont : ContinuousAt I_far (γ₂ u_star) := by
    have hc1 := continuousAt_param_logDeriv_integral (a := 0) (b := t₁) hγ₁_cont hd₁
      (by rw [uIcc_of_le ht₁.le]; exact hnot_γ₁)
    have hc2 := continuousAt_param_logDeriv_integral (a := u₁) (b := u_star - δ) hγ₂_cont hd₂
      (by rw [uIcc_of_le hδ_u₁.le]; intro u hu_m heq; exact hnot_far (Or.inl (Or.inr ⟨u, hu_m, heq⟩)))
    have hc3 := continuousAt_param_logDeriv_integral (a := u_star + δ) (b := u₂) hγ₂_cont hd₂
      (by rw [uIcc_of_le hδ_u₂.le]; intro u hu_m heq; exact hnot_far (Or.inr ⟨u, hu_m, heq⟩))
    exact (hc1.sub hc2).sub hc3
  let n_pos : ℂ := -Complex.I * v_star
  have hn_pos_ne : n_pos ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hv_ne
  let a_star : ℝ := (c' / v_star).re
  let b_star : ℝ := (c' / v_star).im
  have hb_pos : 0 < b_star := him_pos
  let M_a : ℝ := 2 * (|a_star| + 1)
  have hMa_pos : 0 < M_a := by positivity
  let η_c : ℝ := min (b_star / 4) (1 / 8) * ‖v_star‖
  have hηc_pos : 0 < η_c := mul_pos (lt_min (by positivity) (by norm_num)) hv_pos
  have hc_littleO : (fun s : ℝ => c s - γ₂ u_star - (s : ℂ) * c') =o[𝓝 0] (fun s : ℝ => s) := by
    have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp hcd
    simpa [hc0, add_zero, smul_eq_mul] using hd
  obtain ⟨δ_c1, hδ_c1_pos, hc_err⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hc_littleO hηc_pos)
  let δ_h_slit : ℝ := min δ_c1 (min (δ / (2 * M_a)) (b_star * ‖v_star‖ / (4 * C₂ * M_a ^ 2)))
  have hδ_h_slit_pos : 0 < δ_h_slit := lt_min hδ_c1_pos
    (lt_min (div_pos hδ_pos (by positivity)) (div_pos (mul_pos hb_pos hv_pos) (by positivity)))
  have hslit_both : ∀ h ∈ Ioo 0 δ_h_slit, ∀ u ∈ Icc (u_star - δ) (u_star + δ),
      (γ₂ u - c h) / n_pos ∈ Complex.slitPlane ∧
      (γ₂ u - c (-h)) / (-n_pos) ∈ Complex.slitPlane := by
    intro h hh u hu_in
    have hu_big : u ∈ Icc u₁ u₂ := ⟨le_trans hδ_u₁.le hu_in.1, le_trans hu_in.2 hδ_u₂.le⟩
    have hdu_le : |u - u_star| ≤ δ := abs_le.mpr ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
    let R₂ : ℂ := (γ₂ u - γ₂ u_star - ((u - u_star : ℝ) : ℂ) * v_star) / v_star
    have hR₂_norm : ‖R₂‖ ≤ C₂ * |u - u_star| ^ 2 / ‖v_star‖ := by
      dsimp [R₂]
      rw [norm_div]
      exact div_le_div_of_nonneg_right (hR₂ u hu_big) hv_pos.le
    have hdiv_npos : ∀ w : ℂ, w / n_pos = Complex.I * (w / v_star) := by
      intro w
      dsimp [n_pos]
      have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have h1I : (1 : ℂ) / (-Complex.I) = Complex.I := by rw [div_eq_iff hI_ne]; simp
      calc w / (-Complex.I * v_star)
        _ = (1 / (-Complex.I)) * (w / v_star) := by ring
        _ = Complex.I * (w / v_star) := by rw [h1I]
    -- Helper bound on R₂ in both cases
    have hR₂_case1 : |u - u_star| ≤ M_a * h → |R₂.im| ≤ b_star * h / 4 := by
      intro hcase
      have h1 : |R₂.im| ≤ ‖R₂‖ := Complex.abs_im_le_norm R₂
      have h2 : |u - u_star| ^ 2 ≤ (M_a * h) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (u - u_star)]) hcase
      have h3 : h ≤ b_star * ‖v_star‖ / (4 * C₂ * M_a ^ 2) :=
        le_trans hh.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hpos_coef : 0 ≤ C₂ * M_a ^ 2 / ‖v_star‖ := by positivity
      calc |R₂.im|
        _ ≤ C₂ * |u - u_star| ^ 2 / ‖v_star‖ := le_trans h1 hR₂_norm
        _ ≤ C₂ * (M_a * h) ^ 2 / ‖v_star‖ := by gcongr
        _ = (C₂ * M_a ^ 2 / ‖v_star‖) * h * h := by ring
        _ ≤ (C₂ * M_a ^ 2 / ‖v_star‖) * (b_star * ‖v_star‖ / (4 * C₂ * M_a ^ 2)) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hpos_coef) hh.1.le
        _ = b_star * h / 4 := by field_simp [hv_pos.ne', hC₂_pos.ne', hMa_pos.ne']
    have hR₂_case2 : |R₂.re| ≤ |u - u_star| / 8 := by
      calc |R₂.re|
        _ ≤ ‖R₂‖ := Complex.abs_re_le_norm R₂
        _ ≤ C₂ * |u - u_star| ^ 2 / ‖v_star‖ := hR₂_norm
        _ = (C₂ * |u - u_star| / ‖v_star‖) * |u - u_star| := by ring
        _ ≤ (C₂ * δ / ‖v_star‖) * |u - u_star| := by gcongr
        _ ≤ (1 / 8) * |u - u_star| := mul_le_mul_of_nonneg_right hδ_C₂ (abs_nonneg _)
        _ = |u - u_star| / 8 := by ring
    have hplus : (γ₂ u - c h) / n_pos ∈ Complex.slitPlane := by
      let E_h : ℂ := (c h - γ₂ u_star - (h : ℂ) * c') / v_star
      have hh_c1 : h ∈ ball (0 : ℝ) δ_c1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
        exact lt_of_lt_of_le hh.2 (min_le_left _ _)
      have hEh_norm : ‖E_h‖ ≤ min (b_star / 4) (1 / 8) * h := by
        dsimp [E_h]
        rw [norm_div]
        have h1 := hc_err h hh_c1
        rw [Real.norm_eq_abs, abs_of_pos hh.1] at h1
        calc ‖c h - γ₂ u_star - (h : ℂ) * c'‖ / ‖v_star‖
          _ ≤ (η_c * h) / ‖v_star‖ := div_le_div_of_nonneg_right h1 hv_pos.le
          _ = min (b_star / 4) (1 / 8) * h := by dsimp [η_c]; field_simp [hv_pos.ne']
      have hdecomp : (γ₂ u - c h) / n_pos =
          Complex.I * (((u - u_star : ℝ) : ℂ) - (h : ℂ) * (c' / v_star) + R₂ - E_h) := by
        rw [hdiv_npos]
        dsimp [R₂, E_h]
        congr 1
        field_simp [hv_star_ne]
        ring
      have hre_eq : ((γ₂ u - c h) / n_pos).re = h * b_star - R₂.im + E_h.im := by
        rw [hdecomp]; simp [b_star]; ring
      have him_eq : ((γ₂ u - c h) / n_pos).im = (u - u_star) - h * a_star + R₂.re - E_h.re := by
        rw [hdecomp]; simp [a_star]
      rw [Complex.mem_slitPlane_iff]
      by_cases hcase : |u - u_star| ≤ M_a * h
      · left
        have hRs := hR₂_case1 hcase
        have hEs : |E_h.im| ≤ b_star * h / 4 := by
          calc |E_h.im|
            _ ≤ ‖E_h‖ := Complex.abs_im_le_norm E_h
            _ ≤ min (b_star / 4) (1 / 8) * h := hEh_norm
            _ ≤ (b_star / 4) * h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.1.le
            _ = b_star * h / 4 := by ring
        rw [hre_eq]
        have := (abs_le.mp hRs).2
        have := (abs_le.mp hEs).1
        have : 0 < h * b_star := mul_pos hh.1 hb_pos
        linarith
      · right
        have hgt_u : 2 * (|a_star| + 1) * h < |u - u_star| := not_le.mp hcase
        have h1 : |a_star| * h + h ≤ |u - u_star| / 2 := by linarith
        have hEs : |E_h.re| ≤ h / 8 := by
          calc |E_h.re|
            _ ≤ ‖E_h‖ := Complex.abs_re_le_norm E_h
            _ ≤ min (b_star / 4) (1 / 8) * h := hEh_norm
            _ ≤ (1 / 8) * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.1.le
            _ = h / 8 := by ring
        intro him0
        rw [him_eq] at him0
        have heq_u : u - u_star = h * a_star - R₂.re + E_h.re := by linarith
        have habs_tri : |u - u_star| ≤ |a_star| * h + |R₂.re| + |E_h.re| := by
          have ht1 := abs_add_le (h * a_star - R₂.re) E_h.re
          have ht2 := abs_sub (h * a_star) R₂.re
          have ht3 : |h * a_star| = |a_star| * h := by
            rw [abs_mul, abs_of_pos hh.1, mul_comm]
          rw [← heq_u] at ht1
          linarith
        linarith [hh.1, abs_nonneg (u - u_star)]
    refine ⟨hplus, ?_⟩
    let E_nh : ℂ := (c (-h) - γ₂ u_star - ((-h : ℝ) : ℂ) * c') / v_star
    have hnh_c1 : -h ∈ ball (0 : ℝ) δ_c1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh.1]
      exact lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hEnh_norm : ‖E_nh‖ ≤ min (b_star / 4) (1 / 8) * h := by
      dsimp [E_nh]
      rw [norm_div]
      have h1 := hc_err (-h) hnh_c1
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hh.1] at h1
      calc ‖c (-h) - γ₂ u_star - ((-h : ℝ) : ℂ) * c'‖ / ‖v_star‖
        _ ≤ (η_c * h) / ‖v_star‖ := div_le_div_of_nonneg_right h1 hv_pos.le
        _ = min (b_star / 4) (1 / 8) * h := by dsimp [η_c]; field_simp [hv_pos.ne']
    have hdecomp : (γ₂ u - c (-h)) / (-n_pos) =
        -Complex.I * (((u - u_star : ℝ) : ℂ) + (h : ℂ) * (c' / v_star) + R₂ - E_nh) := by
      rw [div_neg, hdiv_npos]
      dsimp [R₂, E_nh]
      rw [← neg_mul]
      congr 1
      push_cast
      field_simp [hv_star_ne]
      ring
    have hre_eq : ((γ₂ u - c (-h)) / (-n_pos)).re = h * b_star + R₂.im - E_nh.im := by
      rw [hdecomp]; simp [b_star]
    have him_eq : ((γ₂ u - c (-h)) / (-n_pos)).im =
        -((u - u_star) + h * a_star + R₂.re - E_nh.re) := by
      rw [hdecomp]; simp [a_star]
    rw [Complex.mem_slitPlane_iff]
    by_cases hcase : |u - u_star| ≤ M_a * h
    · left
      have hRs := hR₂_case1 hcase
      have hEs : |E_nh.im| ≤ b_star * h / 4 := by
        calc |E_nh.im|
          _ ≤ ‖E_nh‖ := Complex.abs_im_le_norm E_nh
          _ ≤ min (b_star / 4) (1 / 8) * h := hEnh_norm
          _ ≤ (b_star / 4) * h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.1.le
          _ = b_star * h / 4 := by ring
      rw [hre_eq]
      have := (abs_le.mp hRs).1
      have := (abs_le.mp hEs).2
      have : 0 < h * b_star := mul_pos hh.1 hb_pos
      linarith
    · right
      have hgt_u : 2 * (|a_star| + 1) * h < |u - u_star| := not_le.mp hcase
      have h1 : |a_star| * h + h ≤ |u - u_star| / 2 := by linarith
      have hEs : |E_nh.re| ≤ h / 8 := by
        calc |E_nh.re|
          _ ≤ ‖E_nh‖ := Complex.abs_re_le_norm E_nh
          _ ≤ min (b_star / 4) (1 / 8) * h := hEnh_norm
          _ ≤ (1 / 8) * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.1.le
          _ = h / 8 := by ring
      intro him0
      rw [him_eq] at him0
      have heq_u : u - u_star = -(h * a_star) - R₂.re + E_nh.re := by linarith
      have habs_tri : |u - u_star| ≤ |a_star| * h + |R₂.re| + |E_nh.re| := by
        have ht1 := abs_add_le (-(h * a_star) - R₂.re) E_nh.re
        have ht2 := abs_sub (-(h * a_star)) R₂.re
        have ht3 : |-(h * a_star)| = |a_star| * h := by
          rw [abs_neg, abs_mul, abs_of_pos hh.1, mul_comm]
        rw [← heq_u] at ht1
        linarith
      linarith [hh.1, abs_nonneg (u - u_star)]
  let A : ℂ := (γ₂ (u_star + δ) - γ₂ u_star) / n_pos
  let B : ℂ := (γ₂ (u_star - δ) - γ₂ u_star) / n_pos
  have hA_im : 0 < A.im := by
    have hdiv_npos : A = Complex.I * ((γ₂ (u_star + δ) - γ₂ u_star) / v_star) := by
      dsimp [A, n_pos]
      have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have h1I : (1 : ℂ) / (-Complex.I) = Complex.I := by rw [div_eq_iff hI_ne]; simp
      calc (γ₂ (u_star + δ) - γ₂ u_star) / (-Complex.I * v_star)
        _ = (1 / (-Complex.I)) * ((γ₂ (u_star + δ) - γ₂ u_star) / v_star) := by ring
        _ = Complex.I * ((γ₂ (u_star + δ) - γ₂ u_star) / v_star) := by rw [h1I]
    let R_A : ℂ := (γ₂ (u_star + δ) - γ₂ u_star - (δ : ℂ) * v_star) / v_star
    have hRA_eq : (γ₂ (u_star + δ) - γ₂ u_star) / v_star = (δ : ℂ) + R_A := by
      dsimp [R_A]; field_simp [hv_star_ne]; ring
    have hRA_norm : |R_A.re| ≤ δ / 8 := by
      have hu_in : u_star + δ ∈ Icc u₁ u₂ := ⟨by linarith [hδ_u₁], hδ_u₂.le⟩
      have h1 := hR₂ (u_star + δ) hu_in
      have hsub : (u_star + δ - u_star : ℝ) = δ := by ring
      rw [hsub, abs_of_pos hδ_pos] at h1
      calc |R_A.re|
        _ ≤ ‖R_A‖ := Complex.abs_re_le_norm R_A
        _ = ‖γ₂ (u_star + δ) - γ₂ u_star - (δ : ℂ) * v_star‖ / ‖v_star‖ := by
          dsimp [R_A]; rw [norm_div]
        _ ≤ (C₂ * δ ^ 2) / ‖v_star‖ := div_le_div_of_nonneg_right h1 hv_pos.le
        _ = (C₂ * δ / ‖v_star‖) * δ := by ring
        _ ≤ (1 / 8) * δ := mul_le_mul_of_nonneg_right hδ_C₂ hδ_pos.le
        _ = δ / 8 := by ring
    rw [hdiv_npos, hRA_eq]
    have himA : (Complex.I * ((δ : ℂ) + R_A)).im = δ + R_A.re := by simp
    rw [himA]
    linarith [(abs_le.mp hRA_norm).1]
  have hB_im : B.im < 0 := by
    have hdiv_npos : B = Complex.I * ((γ₂ (u_star - δ) - γ₂ u_star) / v_star) := by
      dsimp [B, n_pos]
      have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have h1I : (1 : ℂ) / (-Complex.I) = Complex.I := by rw [div_eq_iff hI_ne]; simp
      calc (γ₂ (u_star - δ) - γ₂ u_star) / (-Complex.I * v_star)
        _ = (1 / (-Complex.I)) * ((γ₂ (u_star - δ) - γ₂ u_star) / v_star) := by ring
        _ = Complex.I * ((γ₂ (u_star - δ) - γ₂ u_star) / v_star) := by rw [h1I]
    let R_B : ℂ := (γ₂ (u_star - δ) - γ₂ u_star - ((-δ : ℝ) : ℂ) * v_star) / v_star
    have hRB_eq : (γ₂ (u_star - δ) - γ₂ u_star) / v_star = ((-δ : ℝ) : ℂ) + R_B := by
      dsimp [R_B]; field_simp [hv_star_ne]; ring
    have hRB_norm : |R_B.re| ≤ δ / 8 := by
      have hu_in : u_star - δ ∈ Icc u₁ u₂ := ⟨hδ_u₁.le, by linarith [hδ_u₂]⟩
      have h1 := hR₂ (u_star - δ) hu_in
      have hsub : (u_star - δ - u_star : ℝ) = -δ := by ring
      rw [hsub, abs_neg, abs_of_pos hδ_pos] at h1
      calc |R_B.re|
        _ ≤ ‖R_B‖ := Complex.abs_re_le_norm R_B
        _ = ‖γ₂ (u_star - δ) - γ₂ u_star - ((-δ : ℝ) : ℂ) * v_star‖ / ‖v_star‖ := by
          dsimp [R_B]; rw [norm_div]
        _ ≤ (C₂ * δ ^ 2) / ‖v_star‖ := div_le_div_of_nonneg_right h1 hv_pos.le
        _ = (C₂ * δ / ‖v_star‖) * δ := by ring
        _ ≤ (1 / 8) * δ := mul_le_mul_of_nonneg_right hδ_C₂ hδ_pos.le
        _ = δ / 8 := by ring
    rw [hdiv_npos, hRB_eq]
    have himB : (Complex.I * (((-δ : ℝ) : ℂ) + R_B)).im = -δ + R_B.re := by simp
    rw [himB]
    linarith [(abs_le.mp hRB_norm).2]
  have hA_slit : A ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hA_im.ne')
  have hnA_slit : -A ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hA_im.ne']))
  have hB_slit : B ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hB_im.ne)
  have hnB_slit : -B ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hB_im.ne]))
  have hc_cont0 : ContinuousAt c 0 := hcd.continuousAt
  have hc_neg_cont0 : ContinuousAt (fun s : ℝ => c (-s)) 0 := by
    have hc0' : ContinuousAt c (- (0 : ℝ)) := by simpa using hc_cont0
    exact hc0'.comp (continuous_neg.continuousAt)
  have hev_not_far : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∉ K_far ∧ c (-s) ∉ K_far := by
    have hopen_far : IsOpen K_farᶜ := hK_far_comp.isClosed.isOpen_compl
    exact (hc_cont0.eventually (hopen_far.mem_nhds (by simpa [hc0] using hnot_far))).and
      (hc_neg_cont0.eventually (hopen_far.mem_nhds (by simpa [hc0] using hnot_far)))
  let L_diff : ℝ → ℂ := fun s =>
    (I_far (c s) - I_far (c (-s))) -
    ((Complex.log ((γ₂ (u_star + δ) - c s) / n_pos) -
      Complex.log ((γ₂ (u_star - δ) - c s) / n_pos)) -
     (Complex.log ((γ₂ (u_star + δ) - c (-s)) / (-n_pos)) -
      Complex.log ((γ₂ (u_star - δ) - c (-s)) / (-n_pos))))
  have hL_tendsto : Tendsto L_diff (𝓝 0) (𝓝 (-(2 * Real.pi * Complex.I))) := by
    have hIf1 : ContinuousAt (fun s => I_far (c s)) 0 :=
      ContinuousAt.comp (by simpa [hc0] using hIfar_cont) hc_cont0
    have hIf2 : ContinuousAt (fun s => I_far (c (-s))) 0 :=
      ContinuousAt.comp (by simpa [neg_zero, hc0] using hIfar_cont) hc_neg_cont0
    have hlog1 : ContinuousAt (fun s => Complex.log ((γ₂ (u_star + δ) - c s) / n_pos)) 0 :=
      (Complex.hasDerivAt_log (by simpa [hc0] using hA_slit)).continuousAt.comp
        ((continuousAt_const.sub hc_cont0).div_const _)
    have hlog2 : ContinuousAt (fun s => Complex.log ((γ₂ (u_star - δ) - c s) / n_pos)) 0 :=
      (Complex.hasDerivAt_log (by simpa [hc0] using hB_slit)).continuousAt.comp
        ((continuousAt_const.sub hc_cont0).div_const _)
    have hlog3 : ContinuousAt (fun s => Complex.log ((γ₂ (u_star + δ) - c (-s)) / (-n_pos))) 0 :=
      (Complex.hasDerivAt_log (by simpa [neg_zero, hc0, div_neg] using hnA_slit)).continuousAt.comp
        ((continuousAt_const.sub hc_neg_cont0).div_const _)
    have hlog4 : ContinuousAt (fun s => Complex.log ((γ₂ (u_star - δ) - c (-s)) / (-n_pos))) 0 :=
      (Complex.hasDerivAt_log (by simpa [neg_zero, hc0, div_neg] using hnB_slit)).continuousAt.comp
        ((continuousAt_const.sub hc_neg_cont0).div_const _)
    have hL_cont : ContinuousAt L_diff 0 :=
      (hIf1.sub hIf2).sub ((hlog1.sub hlog2).sub (hlog3.sub hlog4))
    have hL0 : L_diff 0 = -(2 * Real.pi * Complex.I) := by
      dsimp [L_diff]
      simp only [neg_zero, hc0, sub_self, div_neg]
      have h1 : (Complex.log A - Complex.log B) - (Complex.log (-A) - Complex.log (-B)) =
          (Complex.log A - Complex.log (-A)) - (Complex.log B - Complex.log (-B)) := by ring
      change 0 - ((Complex.log A - Complex.log B) - (Complex.log (-A) - Complex.log (-B))) = _
      rw [h1, clog_sub_clog_neg_of_im_pos hA_im, clog_sub_clog_neg_of_im_neg hB_im]
      ring
    rw [← hL0]
    exact hL_cont.tendsto
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm_2pi : 0 < ‖(2 * (Real.pi : ℂ) * Complex.I)‖ / 3 :=
    div_pos (norm_pos_iff.mpr h2pi_ne) (by norm_num)
  obtain ⟨δ_lim, hδ_lim_pos, hlim_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hL_tendsto.eventually (Metric.ball_mem_nhds _ hnorm_2pi)).and hev_not_far)
  refine ⟨min δ_h_slit δ_lim, lt_min hδ_h_slit_pos hδ_lim_pos, ?_⟩
  intro h ⟨hh_pos, hh_lt⟩
  have hh_slit : h ∈ Ioo 0 δ_h_slit := ⟨hh_pos, lt_of_lt_of_le hh_lt (min_le_left _ _)⟩
  have hh_lim : h ∈ ball (0 : ℝ) δ_lim := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_lt_of_le hh_lt (min_le_right _ _)
  obtain ⟨hL_close, hch_far, hcnh_far⟩ := hlim_ball h hh_lim
  have hch_γ₁ : ∀ t ∈ Icc 0 t₁, γ₁ t ≠ c h := fun t ht heq =>
    hch_far (Or.inl (Or.inl ⟨t, ht, heq⟩))
  have hcnh_γ₁ : ∀ t ∈ Icc 0 t₁, γ₁ t ≠ c (-h) := fun t ht heq =>
    hcnh_far (Or.inl (Or.inl ⟨t, ht, heq⟩))
  have hch_γ₂ : ∀ u ∈ Icc u₁ u₂, γ₂ u ≠ c h := by
    intro u hu_m heq
    by_cases hmid : u ∈ Icc (u_star - δ) (u_star + δ)
    · have hsl := (hslit_both h hh_slit u hmid).1
      exact Complex.slitPlane_ne_zero hsl (by simp [heq])
    · by_cases hle_l : u ≤ u_star - δ
      · exact hch_far (Or.inl (Or.inr ⟨u, ⟨hu_m.1, hle_l⟩, heq⟩))
      · have hge_r : u_star + δ ≤ u := by
          by_contra hlt_r
          exact hmid ⟨le_of_lt (not_le.mp hle_l), le_of_lt (not_le.mp hlt_r)⟩
        exact hch_far (Or.inr ⟨u, ⟨hge_r, hu_m.2⟩, heq⟩)
  have hcnh_γ₂ : ∀ u ∈ Icc u₁ u₂, γ₂ u ≠ c (-h) := by
    intro u hu_m heq
    by_cases hmid : u ∈ Icc (u_star - δ) (u_star + δ)
    · have hsl := (hslit_both h hh_slit u hmid).2
      exact Complex.slitPlane_ne_zero hsl (by simp [heq])
    · by_cases hle_l : u ≤ u_star - δ
      · exact hcnh_far (Or.inl (Or.inr ⟨u, ⟨hu_m.1, hle_l⟩, heq⟩))
      · have hge_r : u_star + δ ≤ u := by
          by_contra hlt_r
          exact hmid ⟨le_of_lt (not_le.mp hle_l), le_of_lt (not_le.mp hlt_r)⟩
        exact hcnh_far (Or.inr ⟨u, ⟨hge_r, hu_m.2⟩, heq⟩)
  refine ⟨hch_γ₁, hch_γ₂, hcnh_γ₁, hcnh_γ₂, ?_⟩
  -- Split loopIntegral at u_star - δ and u_star + δ for any z ∉ γ₂([u₁, u₂])!
  have hsplit_loop : ∀ z : ℂ, (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ z) →
      loopIntegral γ₁ t₁ γ₂ u₁ u₂ z =
        I_far z - ∫ u in (u_star - δ)..(u_star + δ), deriv γ₂ u / (γ₂ u - z) := by
    intro z hz_ne
    have hint_on : ∀ a b : ℝ, Icc (min a b) (max a b) ⊆ Icc u₁ u₂ →
        IntervalIntegrable (fun u => deriv γ₂ u / (γ₂ u - z)) volume a b := by
      intro a b hsub
      refine ContinuousOn.intervalIntegrable ?_
      exact (hd₂.continuousOn.div (hγ₂_cont.continuousOn.sub continuousOn_const)
        fun u hu_u => sub_ne_zero.mpr (hz_ne u (hsub hu_u)))
    have hi1 : IntervalIntegrable (fun u => deriv γ₂ u / (γ₂ u - z)) volume u₁ (u_star - δ) :=
      hint_on _ _ (by rw [min_eq_left hδ_u₁.le, max_eq_right hδ_u₁.le]; exact fun u hu_u =>
        ⟨hu_u.1, le_trans hu_u.2 (by linarith [hδ_u₂, hδ_pos])⟩)
    have hi2 : IntervalIntegrable (fun u => deriv γ₂ u / (γ₂ u - z)) volume (u_star - δ) (u_star + δ) :=
      hint_on _ _ (by rw [min_eq_left (by linarith), max_eq_right (by linarith)]; exact fun u hu_u =>
        ⟨le_trans hδ_u₁.le hu_u.1, le_trans hu_u.2 hδ_u₂.le⟩)
    have hi3 : IntervalIntegrable (fun u => deriv γ₂ u / (γ₂ u - z)) volume (u_star + δ) u₂ :=
      hint_on _ _ (by rw [min_eq_left hδ_u₂.le, max_eq_right hδ_u₂.le]; exact fun u hu_u =>
        ⟨le_trans (by linarith [hδ_u₁, hδ_pos]) hu_u.1, hu_u.2⟩)
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    rw [← h12] at h123
    dsimp [loopIntegral, I_far]
    rw [← h123]
    ring
  have hloop_diff : loopIntegral γ₁ t₁ γ₂ u₁ u₂ (c h) - loopIntegral γ₁ t₁ γ₂ u₁ u₂ (c (-h)) =
      L_diff h := by
    rw [hsplit_loop (c h) hch_γ₂, hsplit_loop (c (-h)) hcnh_γ₂,
      slitPlane_short_arc_integral hδ_pos hγ₂ hd₂ hn_pos_ne (fun u hu_m => (hslit_both h hh_slit u hu_m).1),
      slitPlane_short_arc_integral hδ_pos hγ₂ hd₂ (neg_ne_zero.mpr hn_pos_ne)
        (fun u hu_m => (hslit_both h hh_slit u hu_m).2)]
    dsimp [L_diff]
    ring
  have hspec_pos := windingInt_spec ht₁.le hu.le hγ₁ hd₁ hγ₂ hd₂ hend0 hend1 hch_γ₁ hch_γ₂
  have hspec_neg := windingInt_spec ht₁.le hu.le hγ₁ hd₁ hγ₂ hd₂ hend0 hend1 hcnh_γ₁ hcnh_γ₂
  let d_int : ℤ := windingInt γ₁ t₁ γ₂ u₁ u₂ (c h) - windingInt γ₁ t₁ γ₂ u₁ u₂ (c (-h))
  have hL_eq : L_diff h - (-(2 * Real.pi * Complex.I)) =
      ((d_int + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hloop_diff, hspec_pos, hspec_neg]
    dsimp [d_int]
    push_cast
    ring
  have hdist_lt : ‖((d_int + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)‖ <
      ‖2 * (Real.pi : ℂ) * Complex.I‖ / 3 := by
    rw [← hL_eq]
    simpa [dist_eq_norm] using hL_close
  rw [norm_mul, Complex.norm_intCast] at hdist_lt
  have hpos_norm : 0 < ‖2 * (Real.pi : ℂ) * Complex.I‖ := norm_pos_iff.mpr h2pi_ne
  have habs_lt : |(d_int + 1 : ℝ)| < 1 / 3 := by
    push_cast at hdist_lt
    nlinarith
  have hd_zero : d_int + 1 = 0 := by
    by_contra hne0
    have hge1 : (1 : ℝ) ≤ |(d_int + 1 : ℝ)| := by
      have : 1 ≤ |d_int + 1| := Int.one_le_abs hne0
      exact_mod_cast this
    linarith
  dsimp [d_int] at hd_zero
  omega

/- ### 11. Periodic Orbits on `S^2`, Minimal Period, and Pole Selection -/

lemma periodicOrbit_eq_shellFlow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {γ : ℝ → Point} (hunit : ∀ t, ‖γ t‖ = 1)
    (hderiv : ∀ t, HasDerivAt γ (F.field (b, γ t)) t) (t : ℝ) :
    γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  let Γ : ℝ → Ambient n := fun s => (b, γ s)
  have hΓd : ∀ s, HasDerivAt Γ (augShellField a₀ r₀ hr₀ F (Γ s)) s := by
    intro s
    have hsh := shellField_eq_on_sphere hr₀ hballU F hb (hunit s)
    dsimp [augShellField, Γ]
    rw [hsh]
    exact (hasDerivAt_const s b).prodMk (hderiv s)
  have heq := globalFlow_eq_of_sol_univ hnice hΓd t
  exact congr_arg Prod.snd heq

lemma periodicOrbit_field_ne_zero {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b, x)) C) :
    ∀ x ∈ C, F.field (b, x) ≠ 0 := by
  obtain ⟨γ, _, _, _, ⟨s₁, s₂, hne⟩, rfl, hγ⟩ := hC
  rintro _ ⟨t₀, rfl⟩ hz0
  let γ_sh : ℝ → Point := fun t => γ (t₀ + t)
  have hsh_unit : ∀ t, ‖γ_sh t‖ = 1 := fun t => (hγ (t₀ + t)).1
  have hsh_d : ∀ t, HasDerivAt γ_sh (F.field (b, γ_sh t)) t := fun t =>
    ((hγ (t₀ + t)).2.scomp t ((hasDerivAt_id t).const_add t₀)).congr_deriv (one_smul ℝ _)
  let c_const : ℝ → Point := fun _ => γ t₀
  have hc_unit : ∀ t, ‖c_const t‖ = 1 := fun _ => (hγ t₀).1
  have hc_d : ∀ t, HasDerivAt c_const (F.field (b, c_const t)) t := by
    intro t
    dsimp [c_const]
    rw [hz0]
    exact hasDerivAt_const t (γ t₀)
  have h_all : ∀ t, γ (t₀ + t) = γ t₀ := by
    intro t
    have h1 := periodicOrbit_eq_shellFlow hr₀ hballU F hb hsh_unit hsh_d t
    have h2 := periodicOrbit_eq_shellFlow hr₀ hballU F hb hc_unit hc_d t
    dsimp [γ_sh, c_const] at h1 h2
    rw [add_zero] at h1
    exact h1.trans h2.symm
  have hs1 : γ s₁ = γ t₀ := by simpa using h_all (s₁ - t₀)
  have hs2 : γ s₂ = γ t₀ := by simpa using h_all (s₂ - t₀)
  exact hne (hs1.trans hs2.symm)

lemma exists_minimal_period {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b, x)) C) :
    ∃ (γ : ℝ → Point) (T_min : ℝ),
      0 < T_min ∧ Function.Periodic γ T_min ∧ InjOn γ (Ico 0 T_min) ∧
      C = range γ ∧ ContDiff ℝ ∞ γ ∧
      (∀ t, γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t)) ∧
      (∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) := by
  have hne0_all := periodicOrbit_field_ne_zero hr₀ hballU F hb hC
  obtain ⟨γ, T, hT, hper, _, hC_eq, hγ⟩ := hC
  have hflow : ∀ t, γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t) :=
    periodicOrbit_eq_shellFlow hr₀ hballU F hb (fun t => (hγ t).1) (fun t => (hγ t).2)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hfun : γ = fun t : ℝ => shellFlow a₀ r₀ hr₀ F (b, γ 0, t) := funext hflow
    rw [hfun]
    exact (contDiff_shellFlow hr₀ hballU F).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  let v₀ : Point := F.field (b, γ 0)
  have hv₀_ne : v₀ ≠ 0 := hne0_all (γ 0) (hC_eq.symm ▸ mem_range_self 0)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hlo : (fun p : ℝ => γ p - γ 0 - p • v₀) =o[𝓝 0] (fun p : ℝ => p) := by
    have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hγ 0).2
    simpa [zero_add] using hd
  obtain ⟨δ₀, hδ₀_pos, hδ₀_err⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hlo (half_pos hv₀_pos))
  let P : Set ℝ := {p : ℝ | 0 < p ∧ Function.Periodic γ p}
  have hT_mem : T ∈ P := ⟨hT, hper⟩
  have hP_ne : P.Nonempty := ⟨T, hT_mem⟩
  have hP_lb : ∀ p ∈ P, δ₀ ≤ p := by
    intro p ⟨hp_pos, hp_per⟩
    by_contra hlt
    have hp_ball : p ∈ ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp_pos]
      exact not_le.mp hlt
    have herr := hδ₀_err p hp_ball
    rw [Real.norm_eq_abs, abs_of_pos hp_pos] at herr
    have hp_eq : γ p = γ 0 := by simpa using hp_per 0
    rw [hp_eq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos] at herr
    nlinarith
  have hP_bdd : BddBelow P := ⟨δ₀, hP_lb⟩
  let T_min : ℝ := sInf P
  have hT_min_ge : δ₀ ≤ T_min := le_csInf hP_ne hP_lb
  have hT_min_pos : 0 < T_min := lt_of_lt_of_le hδ₀_pos hT_min_ge
  have hper_min : Function.Periodic γ T_min := by
    intro x
    apply eq_of_forall_dist_le
    intro ε hε
    have hcont : ContinuousAt γ (x + T_min) := (hγ (x + T_min)).2.continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨p, hpP, hp_lt⟩ := exists_lt_of_csInf_lt hP_ne (lt_add_of_pos_right T_min hη_pos)
    have hp_ge : T_min ≤ p := csInf_le hP_bdd hpP
    have hdist_p : dist (x + p) (x + T_min) < η := by
      rw [Real.dist_eq]
      have hsub : x + p - (x + T_min) = p - T_min := by ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hp_ge)]
      linarith
    have hγ_xp : γ (x + p) = γ x := hpP.2 x
    rw [dist_comm, ← hγ_xp]
    exact le_of_lt (hη hdist_p)
  have h_eq_period : ∀ s₁ s₂ : ℝ, γ s₁ = γ s₂ → s₁ < s₂ → s₂ - s₁ ∈ P := by
    intro s₁ s₂ heq_s hlt_s
    refine ⟨sub_pos.mpr hlt_s, fun t => ?_⟩
    have h1 : γ (t + (s₂ - s₁)) = shellFlow a₀ r₀ hr₀ F (b, γ s₂, t - s₁) := by
      rw [hflow (t + (s₂ - s₁)), hflow s₂, shellFlow_add hr₀ hballU F]
      congr 1; congr 1; congr 1; ring
    have h2 : γ t = shellFlow a₀ r₀ hr₀ F (b, γ s₁, t - s₁) := by
      rw [hflow t, hflow s₁, shellFlow_add hr₀ hballU F]
      congr 1; congr 1; congr 1; ring
    rw [h1, ← heq_s, ← h2]
  have hinj : InjOn γ (Ico 0 T_min) := by
    intro s₁ hs₁ s₂ hs₂ heq_s
    by_contra hne_s
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · have hpP := h_eq_period s₁ s₂ heq_s hlt
      have hge := csInf_le hP_bdd hpP
      dsimp [T_min] at hs₂
      linarith [hs₁.1, hs₂.2]
    · have hpP := h_eq_period s₂ s₁ heq_s.symm hgt
      have hge := csInf_le hP_bdd hpP
      dsimp [T_min] at hs₁
      linarith [hs₂.1, hs₁.2]
  exact ⟨γ, T_min, hT_min_pos, hper_min, hinj, hC_eq, hγ_cd, hflow, hγ⟩

lemma exists_pole_off_orbit {q₀ : Point} (hq₀ : ‖q₀‖ = 1)
    {γ : ℝ → Point} (hγ : Differentiable ℝ γ) :
    ∃ p_inf : Point, ‖p_inf‖ = 1 ∧ ⟪q₀, p_inf⟫ < -1 / 2 ∧ p_inf ∉ range γ := by
  obtain ⟨e₁, e₂, hf⟩ := exists_isONFrame_of_unit q₀ hq₀
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (⟪e₁, γ p.1⟫, ⟪e₂, γ p.1⟫)
  have hφ_diff : Differentiable ℝ φ :=
    ((differentiable_const e₁).inner ℝ (hγ.comp differentiable_fst)).prodMk
      ((differentiable_const e₂).inner ℝ (hγ.comp differentiable_fst))
  let S₀ : Set (ℝ × ℝ) := univ ×ˢ ({0} : Set ℝ)
  have hS₀_zero : (volume : Measure (ℝ × ℝ)) S₀ = 0 := by
    change (volume.prod volume) (univ ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  have himg_zero : (volume : Measure (ℝ × ℝ)) (φ '' S₀) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hφ_diff.differentiableOn hS₀_zero
  let B_box : Set (ℝ × ℝ) := Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
  have hB_pos : 0 < (volume : Measure (ℝ × ℝ)) B_box :=
    (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ⟨(0, 0), by norm_num, by norm_num⟩
  have hnot_sub : ¬ (B_box ⊆ φ '' S₀) := by
    intro hsub
    have hle := measure_mono (μ := (volume : Measure (ℝ × ℝ))) hsub
    rw [himg_zero] at hle
    exact (not_le_of_gt hB_pos) hle
  obtain ⟨y, hy_box, hy_not⟩ := Set.not_subset.mp hnot_sub
  have hy1_sq : y.1 ^ 2 < 1 / 16 := by
    nlinarith [hy_box.1.1, hy_box.1.2]
  have hy2_sq : y.2 ^ 2 < 1 / 16 := by
    nlinarith [hy_box.2.1, hy_box.2.2]
  let r_sq : ℝ := 1 - y.1 ^ 2 - y.2 ^ 2
  have hrsq_gt : 1 / 4 < r_sq := by dsimp [r_sq]; linarith
  have hrsq_nonneg : 0 ≤ r_sq := by linarith
  let p_inf : Point := (-Real.sqrt r_sq) • q₀ + y.1 • e₁ + y.2 • e₂
  have he10 : ⟪e₁, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₁
  have he20 : ⟪e₂, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₁₂
  have hp_norm_sq : ‖p_inf‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [p_inf, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₁, hf.norm₂,
      hf.orth₀₁, hf.orth₀₂, hf.orth₁₂, he10, he20, he21]
    have hsq_rt : (-Real.sqrt r_sq) * (-Real.sqrt r_sq) = r_sq := by
      rw [neg_mul_neg, ← sq, Real.sq_sqrt hrsq_nonneg]
    dsimp [r_sq] at hsq_rt ⊢
    nlinarith
  have hp_norm : ‖p_inf‖ = 1 := by nlinarith [norm_nonneg p_inf]
  have hp_q : ⟪q₀, p_inf⟫ < -1 / 2 := by
    have hinner : ⟪q₀, p_inf⟫ = -Real.sqrt r_sq := by
      simp [p_inf, inner_add_right, inner_smul_right, hf.norm₀, hf.orth₀₁, hf.orth₀₂]
    have hgt_half : (1 : ℝ) / 2 < Real.sqrt r_sq := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  refine ⟨p_inf, hp_norm, hp_q, ?_⟩
  rintro ⟨t, hγt⟩
  apply hy_not
  refine ⟨(t, 0), ⟨trivial, rfl⟩, Prod.ext ?_ ?_⟩
  · have : ⟪e₁, p_inf⟫ = y.1 := by
      simp [p_inf, inner_add_right, inner_smul_right, hf.norm₁, he10, hf.orth₁₂]
    dsimp [φ]
    rw [hγt, this]
  · have : ⟪e₂, p_inf⟫ = y.2 := by
      simp [p_inf, inner_add_right, inner_smul_right, hf.norm₂, he20, he21]
    dsimp [φ]
    rw [hγt, this]

/- ### 12. Single-Hit Lemma on `S^2` -/

lemma finite_isolated_zeros {S : Set ℝ} (hS : IsCompact S) {g : ℝ → ℝ}
    (hzero : ∀ t ∈ S, g t = 0)
    (hderiv : ∀ t ∈ S, ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt g c t) :
    S.Finite := by
  have hiso : ∀ t ∈ S, ∃ δ > 0, ∀ y ∈ S, y ∈ ball t δ → y = t := by
    intro t ht
    obtain ⟨c, hc_ne, hgd⟩ := hderiv t ht
    have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
    have hlo : (fun h : ℝ => g (t + h) - g t - h * c) =o[𝓝 0] (fun h : ℝ => h) := by
      have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp hgd
      simpa [smul_eq_mul] using hd
    obtain ⟨δ, hδ_pos, herr⟩ := Metric.eventually_nhds_iff_ball.mp
      (Asymptotics.isLittleO_iff.mp hlo (half_pos hc_pos))
    refine ⟨δ, hδ_pos, fun y hy hy_ball => ?_⟩
    by_contra hne
    have hh_ne : y - t ≠ 0 := sub_ne_zero.mpr hne
    have hh_pos : 0 < |y - t| := abs_pos.mpr hh_ne
    have hh_ball : y - t ∈ ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hy_ball
    have h1 := herr (y - t) hh_ball
    have hadd : t + (y - t) = y := by ring
    rw [hadd, hzero y hy, hzero t ht, sub_zero, zero_sub, Real.norm_eq_abs, abs_neg,
      abs_mul, Real.norm_eq_abs] at h1
    nlinarith
  choose δ hδ_pos hδ_iso using fun p : S => hiso p.1 p.2
  obtain ⟨J, hJ⟩ := hS.elim_finite_subcover (fun p : S => ball (p : ℝ) (δ p))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hsub : S ⊆ ⋃ p ∈ J, ({(p : ℝ)} : Set ℝ) := by
    intro y hy
    obtain ⟨p, hpJ, hyp⟩ := mem_iUnion₂.mp (hJ hy)
    exact mem_iUnion₂.mpr ⟨p, hpJ, mem_singleton_iff.mpr (hδ_iso p y hy hyp)⟩
  exact (J.finite_toSet.biUnion fun p _ => finite_singleton (p : ℝ)).subset hsub

lemma gcCollar_dist_gcSection_le {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    (u s : ℝ) :
    dist (gcCollar q₀ e_v e_u u s) (gcSection q₀ e_u u) ≤ 2 * |s| := by
  have hp := gcSection_props hf u
  have hsub : gcCollar q₀ e_v e_u u s - gcSection q₀ e_u u =
      (Real.cos s - 1) • gcSection q₀ e_u u + Real.sin s • e_v := by
    dsimp [gcCollar]
    rw [sub_smul, one_smul]
    abel
  have hcos_lip : |Real.cos s - 1| ≤ |s| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
      (fun r _ => (Real.hasDerivAt_cos r).differentiableAt)
      (fun r _ => by rw [(Real.hasDerivAt_cos r).deriv, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one r)
      (mem_univ (0 : ℝ)) (mem_univ s)
    simpa [Real.cos_zero, Real.norm_eq_abs] using hmvt
  have hsin_le : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
  rw [dist_eq_norm, hsub]
  calc ‖(Real.cos s - 1) • gcSection q₀ e_u u + Real.sin s • e_v‖
    _ ≤ ‖(Real.cos s - 1) • gcSection q₀ e_u u‖ + ‖Real.sin s • e_v‖ := norm_add_le _ _
    _ = |Real.cos s - 1| * ‖gcSection q₀ e_u u‖ + |Real.sin s| * ‖e_v‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ = |Real.cos s - 1| + |Real.sin s| := by rw [hp.1, hf.norm₁, mul_one, mul_one]
    _ ≤ |s| + |s| := add_le_add hcos_lip hsin_le
    _ = 2 * |s| := by ring

def normedSeg (y₁ y₂ : Point) (s : ℝ) : Point :=
  ‖(1 - s) • y₁ + s • y₂‖⁻¹ • ((1 - s) • y₁ + s • y₂)

lemma normedSeg_props {x₀ y₁ y₂ : Point} (hx₀ : ‖x₀‖ = 1) {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 4)
    (hy₁_norm : ‖y₁‖ = 1) (hy₂_norm : ‖y₂‖ = 1)
    (hy₁_dist : dist y₁ x₀ < r / 2) (hy₂_dist : dist y₂ x₀ < r / 2) :
    normedSeg y₁ y₂ 0 = y₁ ∧
    normedSeg y₁ y₂ 1 = y₂ ∧
    ContinuousOn (normedSeg y₁ y₂) (Icc 0 1) ∧
    (∀ s ∈ Icc 0 1, ‖normedSeg y₁ y₂ s‖ = 1) ∧
    (∀ s ∈ Icc 0 1, dist (normedSeg y₁ y₂ s) x₀ < r) ∧
    (∀ (e_v : Point) (s : ℝ), s ∈ Icc 0 1 → 0 < ⟪e_v, y₁⟫ → 0 < ⟪e_v, y₂⟫ →
      0 < ⟪e_v, normedSeg y₁ y₂ s⟫) ∧
    (∀ (e_v : Point) (s : ℝ), s ∈ Icc 0 1 → ⟪e_v, y₁⟫ < 0 → ⟪e_v, y₂⟫ < 0 →
      ⟪e_v, normedSeg y₁ y₂ s⟫ < 0) := by
  let z : ℝ → Point := fun s => (1 - s) • y₁ + s • y₂
  have hz_dist : ∀ s ∈ Icc (0 : ℝ) 1, ‖z s - x₀‖ < r / 2 := by
    intro s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hd1 : ‖y₁ - x₀‖ < r / 2 := by simpa [dist_eq_norm] using hy₁_dist
    have hd2 : ‖y₂ - x₀‖ < r / 2 := by simpa [dist_eq_norm] using hy₂_dist
    have h_tri : ‖z s - x₀‖ ≤ (1 - s) * ‖y₁ - x₀‖ + s * ‖y₂ - x₀‖ := by
      have heq : z s - x₀ = (1 - s) • (y₁ - x₀) + s • (y₂ - x₀) := by
        dsimp [z]
        have hx : x₀ = (1 - s) • x₀ + s • x₀ := by rw [← add_smul]; simp
        nth_rw 1 [hx]
        simp [smul_sub]
        abel
      rw [heq]
      calc ‖(1 - s) • (y₁ - x₀) + s • (y₂ - x₀)‖
        _ ≤ ‖(1 - s) • (y₁ - x₀)‖ + ‖s • (y₂ - x₀)‖ := norm_add_le _ _
        _ = (1 - s) * ‖y₁ - x₀‖ + s * ‖y₂ - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1s, abs_of_nonneg hs.1]
    by_cases hs0 : s = 0
    · subst hs0; simpa [z] using hd1
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have h1 : (1 - s) * ‖y₁ - x₀‖ ≤ (1 - s) * (r / 2) := mul_le_mul_of_nonneg_left hd1.le h1s
      have h2 : s * ‖y₂ - x₀‖ < s * (r / 2) := mul_lt_mul_of_pos_left hd2 hs_pos
      linarith
  have hz_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ‖z s‖ := by
    intro s hs
    have hd := hz_dist s hs
    have htri : ‖x₀‖ ≤ ‖z s‖ + ‖x₀ - z s‖ := norm_le_insert' x₀ (z s)
    rw [hx₀, norm_sub_rev] at htri
    linarith
  have h0 : normedSeg y₁ y₂ 0 = y₁ := by simp [normedSeg, hy₁_norm]
  have h1 : normedSeg y₁ y₂ 1 = y₂ := by simp [normedSeg, hy₂_norm]
  have hz_cont : Continuous z :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (normedSeg y₁ y₂) (Icc 0 1) :=
    ((hz_cont.norm.continuousOn.inv₀ fun s hs => (hz_pos s hs).ne').smul hz_cont.continuousOn)
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ‖normedSeg y₁ y₂ s‖ = 1 := by
    intro s hs
    dsimp [normedSeg]
    change ‖‖z s‖⁻¹ • z s‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hz_pos s hs),
      inv_mul_cancel₀ (hz_pos s hs).ne']
  have hdist_seg : ∀ s ∈ Icc (0 : ℝ) 1, dist (normedSeg y₁ y₂ s) x₀ < r := by
    intro s hs
    have hd := hz_dist s hs
    have hp := hz_pos s hs
    have hdiff_z : ‖normedSeg y₁ y₂ s - z s‖ = |1 - ‖z s‖| := by
      have heq : normedSeg y₁ y₂ s - z s = (‖z s‖⁻¹ - 1) • z s := by
        dsimp [normedSeg]
        change ‖z s‖⁻¹ • z s - z s = _
        rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs]
      have hmul : |‖z s‖⁻¹ - 1| * ‖z s‖ = |(‖z s‖⁻¹ - 1) * ‖z s‖| := by
        rw [abs_mul, abs_of_pos hp]
      rw [hmul, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    have habs_le : |1 - ‖z s‖| ≤ ‖z s - x₀‖ := by
      rw [← hx₀, abs_sub_comm]
      exact abs_norm_sub_norm_le (z s) x₀
    rw [dist_eq_norm]
    have htri : ‖normedSeg y₁ y₂ s - x₀‖ ≤ ‖normedSeg y₁ y₂ s - z s‖ + ‖z s - x₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  refine ⟨h0, h1, hcont, hunit, hdist_seg, ?_, ?_⟩
  · intro e_v s hs hy1_p hy2_p
    have hp := hz_pos s hs
    have hinner : ⟪e_v, normedSeg y₁ y₂ s⟫ = ‖z s‖⁻¹ * ((1 - s) * ⟪e_v, y₁⟫ + s * ⟪e_v, y₂⟫) := by
      dsimp [normedSeg]
      change ⟪e_v, ‖z s‖⁻¹ • ((1 - s) • y₁ + s • y₂)⟫ = _
      simp [inner_smul_right, inner_add_right]
      ring
    rw [hinner]
    refine mul_pos (inv_pos.mpr hp) ?_
    by_cases hs0 : s = 0
    · subst hs0; simpa using hy1_p
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have h1 : 0 ≤ (1 - s) * ⟪e_v, y₁⟫ := mul_nonneg (sub_nonneg.mpr hs.2) hy1_p.le
      have h2 : 0 < s * ⟪e_v, y₂⟫ := mul_pos hs_pos hy2_p
      linarith
  · intro e_v s hs hy1_n hy2_n
    have hp := hz_pos s hs
    have hinner : ⟪e_v, normedSeg y₁ y₂ s⟫ = ‖z s‖⁻¹ * ((1 - s) * ⟪e_v, y₁⟫ + s * ⟪e_v, y₂⟫) := by
      dsimp [normedSeg]
      change ⟪e_v, ‖z s‖⁻¹ • ((1 - s) • y₁ + s • y₂)⟫ = _
      simp [inner_smul_right, inner_add_right]
      ring
    rw [hinner]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr hp) ?_
    by_cases hs0 : s = 0
    · subst hs0; simpa using hy1_n
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have h1 : (1 - s) * ⟪e_v, y₁⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hy1_n.le
      have h2 : s * ⟪e_v, y₂⟫ < 0 := mul_neg_of_pos_of_neg hs_pos hy2_n
      linarith

lemma continuous_gcCollar_u (q₀ e_v e_u : Point) (s : ℝ) :
    Continuous (fun u => gcCollar q₀ e_v e_u u s) :=
  ((contDiff_gcSection q₀ e_u).continuous.const_smul (Real.cos s)).add
    (continuous_const (y := Real.sin s • e_v))

lemma continuousOn_stereoProj_comp {p_inf f₁ f₂ : Point} (hf : IsONFrame p_inf f₁ f₂)
    {S : Set ℝ} {g : ℝ → Point} (hg : ContinuousOn g S)
    (hunit : ∀ s ∈ S, ‖g s‖ = 1) (hne : ∀ s ∈ S, g s ≠ p_inf) :
    ContinuousOn (fun s => stereoProj p_inf f₁ f₂ (g s)) S :=
  (contDiffOn_stereoProj p_inf f₁ f₂).continuousOn.comp hg fun s hs =>
    inner_lt_one_of_unit_ne hf.norm₀ (hunit s hs) (hne s hs)

lemma single_hit_contradiction_of_arc {n : ℕ} {U : Set (Parameters n)}
    (F : Family n U) {b : Parameters n}
    {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    {r_u : ℝ} (hru_le : r_u ≤ 1 / 4)
    (htrans : ∀ u ∈ Icc (-2 * r_u) (2 * r_u), 0 < ⟪e_v, F.field (b, gcSection q₀ e_u u)⟫)
    {γ : ℝ → Point} {T_min t₁ u₁ u₂ : ℝ}
    (hT_min : 0 < T_min) (hper : Function.Periodic γ T_min)
    (hinj : InjOn γ (Ico 0 T_min)) (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_spec : ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t)
    (hu₁_mem : -r_u ≤ u₁ ∧ u₁ ≤ r_u) (hu₂_mem : -r_u ≤ u₂ ∧ u₂ ≤ r_u)
    (hu₁_lt_u₂ : u₁ < u₂) (ht₁_Ioo : t₁ ∈ Ioo 0 T_min)
    (hγ0 : γ 0 = gcSection q₀ e_u u₁) (hγt₁ : γ t₁ = gcSection q₀ e_u u₂)
    (hno_mid : ∀ u ∈ Ioo u₁ u₂, gcSection q₀ e_u u ∉ range γ) : False := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  let C : Set Point := range γ
  have hC_γ : C = range γ := rfl
  have hpath1_disj1 : ∀ s ∈ Ioo t₁ T_min, ∀ t ∈ Icc 0 t₁, γ t ≠ γ s := by
    intro s hs t ht heq
    have hts := hinj ⟨ht.1, lt_of_le_of_lt ht.2 (lt_trans hs.1 hs.2)⟩
      ⟨le_trans ht.1 (le_trans ht.2 hs.1.le), hs.2⟩ heq
    linarith [ht.2, hs.1]
  have hpath1_disj2 : ∀ s ∈ Ioo t₁ T_min, ∀ u ∈ Icc u₁ u₂, gcSection q₀ e_u u ≠ γ s := by
    intro s hs u hu_m heq
    by_cases hu1 : u = u₁
    · rw [hu1, ← hγ0] at heq
      have h0s := hinj ⟨le_rfl, hT_min⟩ ⟨le_trans ht₁_Ioo.1.le hs.1.le, hs.2⟩ heq
      linarith [ht₁_Ioo.1, hs.1]
    · by_cases hu2 : u = u₂
      · rw [hu2, ← hγt₁] at heq
        have ht1s := hinj ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩ ⟨le_trans ht₁_Ioo.1.le hs.1.le, hs.2⟩ heq
        linarith [hs.1]
      · have hu_ioo : u ∈ Ioo u₁ u₂ :=
          ⟨lt_of_le_of_ne hu_m.1 (Ne.symm hu1), lt_of_le_of_ne hu_m.2 hu2⟩
        exact hno_mid u hu_ioo ⟨s, heq.symm⟩
  -- Choose pole p_inf off C with ⟪q₀, p_inf⟫ < -1/2
  obtain ⟨p_inf, hp_inf_norm, hp_inf_q, hp_inf_not⟩ :=
    exists_pole_off_orbit hf.norm₀ (hγ_cd.differentiable (by simp))
  have hγ_ne_pole : ∀ t : ℝ, γ t ≠ p_inf := fun t hp => hp_inf_not ⟨t, hp⟩
  let u_mid : ℝ := (u₁ + u₂) / 2
  have hu_mid_Ioo : u_mid ∈ Ioo u₁ u₂ := ⟨by dsimp [u_mid]; linarith, by dsimp [u_mid]; linarith⟩
  have hu_mid_abs : |u_mid| ≤ r_u :=
    abs_le.mpr ⟨by dsimp [u_mid]; linarith [hu₁_mem.1, hu₂_mem.1],
      by dsimp [u_mid]; linarith [hu₁_mem.2, hu₂_mem.2]⟩
  let x_mid : Point := gcSection q₀ e_u u_mid
  have hx_mid_ne_pole : x_mid ≠ p_inf := by
    intro heq
    have hq_x : ⟪q₀, x_mid⟫ = Real.cos u_mid := (gcSection_props hf u_mid).2.2.2.2.2.1
    have hcos_pos : 0 < Real.cos u_mid :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hu_mid_abs).1],
        by linarith [(abs_le.mp hu_mid_abs).2]⟩
    rw [heq] at hq_x
    linarith
  -- Choose stereographic frame (f₁, f₂) so crossing ratio at x_mid has positive imaginary part
  obtain ⟨f₁, f₂, hf_st, him_pos⟩ : ∃ f₁ f₂ : Point, IsONFrame p_inf f₁ f₂ ∧
      0 < (fderiv ℝ (stereoProj p_inf f₁ f₂) x_mid e_v /
           fderiv ℝ (stereoProj p_inf f₁ f₂) x_mid (gcSectionDeriv q₀ e_u u_mid)).im := by
    obtain ⟨f₁_r, f₂_r, hf_r⟩ := exists_isONFrame_of_unit p_inf hp_inf_norm
    have hmp := gcSection_props hf u_mid
    have hev_orth : ⟪x_mid, e_v⟫ = 0 := by rw [real_inner_comm]; exact hmp.2.2.1
    have horth_d_ev : ⟪gcSectionDeriv q₀ e_u u_mid, e_v⟫ = 0 := by
      rw [real_inner_comm]; exact hmp.2.2.2.1
    obtain ⟨hd1_ne, him_ne⟩ := stereoProj_fderiv_im_ne_zero hf_r hmp.1 hx_mid_ne_pole
      hmp.2.2.2.2.1 hev_orth hmp.2.1 hf.norm₁ horth_d_ev
    rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
    · refine ⟨f₂_r, f₁_r, isONFrame_swap_last hf_r, ?_⟩
      let L_sw : ℂ →L[ℝ] ℂ :=
        (ContinuousLinearMap.mulLeftRight ℝ ℂ Complex.I 1).comp Complex.conjCLE.toContinuousLinearMap
      have hfun_eq : stereoProj p_inf f₂_r f₁_r = L_sw ∘ stereoProj p_inf f₁_r f₂_r := by
        funext x
        simpa [L_sw] using stereoProj_swap_conj p_inf f₁_r f₂_r x
      have hopen : IsOpen {y : Point | ⟪p_inf, y⟫ < 1} :=
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
      have hx_mem : x_mid ∈ {y : Point | ⟪p_inf, y⟫ < 1} :=
        inner_lt_one_of_unit_ne hf_r.norm₀ hmp.1 hx_mid_ne_pole
      have hdiff_r : DifferentiableAt ℝ (stereoProj p_inf f₁_r f₂_r) x_mid :=
        ((contDiffOn_stereoProj p_inf f₁_r f₂_r).contDiffAt (hopen.mem_nhds hx_mem)).differentiableAt
          (by simp)
      have hfd_sw : fderiv ℝ (stereoProj p_inf f₂_r f₁_r) x_mid =
          L_sw.comp (fderiv ℝ (stereoProj p_inf f₁_r f₂_r) x_mid) := by
        rw [hfun_eq, fderiv_comp x_mid L_sw.differentiableAt hdiff_r, L_sw.fderiv]
      rw [hfd_sw]
      let z₁ : ℂ := fderiv ℝ (stereoProj p_inf f₁_r f₂_r) x_mid (gcSectionDeriv q₀ e_u u_mid)
      let z₂ : ℂ := fderiv ℝ (stereoProj p_inf f₁_r f₂_r) x_mid e_v
      have hL1 : L_sw z₁ = Complex.I * starRingEnd ℂ z₁ := by simp [L_sw]
      have hL2 : L_sw z₂ = Complex.I * starRingEnd ℂ z₂ := by simp [L_sw]
      change 0 < (L_sw z₂ / L_sw z₁).im
      rw [hL2, hL1, mul_div_mul_left _ _ Complex.I_ne_zero, ← map_div₀, Complex.conj_im]
      dsimp [z₁, z₂]
      linarith
    · exact ⟨f₁_r, f₂_r, hf_r, him_pos⟩
  -- Define global smooth planar curves γ₁ and γ₂
  let π : Point → ℂ := stereoProj p_inf f₁ f₂
  have hopen_π : IsOpen {y : Point | ⟪p_inf, y⟫ < 1} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hπ_cd : ContDiffOn ℝ ∞ π {y : Point | ⟪p_inf, y⟫ < 1} := contDiffOn_stereoProj p_inf f₁ f₂
  let γ₁ : ℝ → ℂ := fun t => π (γ t)
  have hγ_maps : ∀ t : ℝ, γ t ∈ {y : Point | ⟪p_inf, y⟫ < 1} := fun t =>
    inner_lt_one_of_unit_ne hf_st.norm₀ (hγ_spec t).1 (hγ_ne_pole t)
  have hγ₁_cd : ContDiff ℝ ∞ γ₁ :=
    hπ_cd.comp_contDiff hγ_cd hγ_maps
  have hγ₁_deriv : ∀ t, HasDerivAt γ₁ (deriv γ₁ t) t := fun t =>
    (hγ₁_cd.differentiable (by simp) t).hasDerivAt
  have hd₁_cont : Continuous (deriv γ₁) :=
    (contDiffOn_univ.mp ((contDiffOn_univ.mpr hγ₁_cd).deriv_of_isOpen (m := 0) isOpen_univ
      (by norm_num))).continuous
  let β_u : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let w_cut : ℝ → ℝ := fun u => β_u u * u
  have hw_abs : ∀ u : ℝ, |w_cut u| ≤ 1 := by
    intro u
    by_cases hu1 : |u| ≤ 1
    · dsimp [w_cut]
      rw [abs_mul, abs_of_nonneg β_u.nonneg]
      exact mul_le_one₀ β_u.le_one (abs_nonneg u) hu1
    · have h0 : β_u u = 0 := β_u.zero_of_le_dist (by simpa [Real.dist_eq] using le_of_lt (not_le.mp hu1))
      simp [w_cut, h0]
  let γ₂ : ℝ → ℂ := fun u => π (gcSection q₀ e_u (w_cut u))
  have hsec_maps : ∀ u : ℝ, gcSection q₀ e_u (w_cut u) ∈ {y : Point | ⟪p_inf, y⟫ < 1} := by
    intro u
    refine inner_lt_one_of_unit_ne hf_st.norm₀ (gcSection_props hf (w_cut u)).1 ?_
    intro heq
    have hq_x : ⟪q₀, gcSection q₀ e_u (w_cut u)⟫ = Real.cos (w_cut u) :=
      (gcSection_props hf (w_cut u)).2.2.2.2.2.1
    have hcos_pos : 0 < Real.cos (w_cut u) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp (hw_abs u)).1],
        by linarith [(abs_le.mp (hw_abs u)).2]⟩
    rw [heq] at hq_x
    linarith
  have hγ₂_cd_inf : ContDiff ℝ ∞ γ₂ :=
    hπ_cd.comp_contDiff ((contDiff_gcSection q₀ e_u).comp (β_u.contDiff.mul contDiff_id)) hsec_maps
  have hγ₂_cd : ContDiff ℝ 2 γ₂ := contDiff_infty.mp hγ₂_cd_inf 2
  have hγ₂_deriv : ∀ u, HasDerivAt γ₂ (deriv γ₂ u) u := fun u =>
    (hγ₂_cd_inf.differentiable (by simp) u).hasDerivAt
  have hd₂_cont : Continuous (deriv γ₂) :=
    (contDiffOn_univ.mp ((contDiffOn_univ.mpr hγ₂_cd_inf).deriv_of_isOpen (m := 0) isOpen_univ
      (by norm_num))).continuous
  have hγ₂_eq_on : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), γ₂ u = π (gcSection q₀ e_u u) := by
    intro u hu_m
    have hβ1 : β_u u = 1 := β_u.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |u| ≤ 1 / 2
      exact abs_le.mpr ⟨by linarith [hu_m.1], by linarith [hu_m.2]⟩)
    simp [γ₂, w_cut, hβ1]
  have hIcc_sub_half : Icc u₁ u₂ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := fun u hu_m =>
    ⟨by linarith [hu₁_mem.1, hu_m.1], by linarith [hu₂_mem.2, hu_m.2]⟩
  have hγ₂_inj : InjOn γ₂ (Icc u₁ u₂) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hγ₂_eq_on w₁ (hIcc_sub_half hw₁), hγ₂_eq_on w₂ (hIcc_sub_half hw₂)] at heq
    have hne1 : gcSection q₀ e_u w₁ ≠ p_inf := by
      intro hp
      have hq_x := (gcSection_props hf w₁).2.2.2.2.2.1
      have hc := Real.cos_pos_of_mem_Ioo (x := w₁)
        ⟨by linarith [(hIcc_sub_half hw₁).1], by linarith [(hIcc_sub_half hw₁).2]⟩
      rw [hp] at hq_x; linarith
    have hne2 : gcSection q₀ e_u w₂ ≠ p_inf := by
      intro hp
      have hq_x := (gcSection_props hf w₂).2.2.2.2.2.1
      have hc := Real.cos_pos_of_mem_Ioo (x := w₂)
        ⟨by linarith [(hIcc_sub_half hw₂).1], by linarith [(hIcc_sub_half hw₂).2]⟩
      rw [hp] at hq_x; linarith
    have hsec_eq := stereoProj_injOn hf_st ⟨(gcSection_props hf w₁).1, hne1⟩
      ⟨(gcSection_props hf w₂).1, hne2⟩ heq
    exact gcSection_injOn hf
      ⟨by linarith [(hIcc_sub_half hw₁).1], by linarith [(hIcc_sub_half hw₁).2]⟩
      ⟨by linarith [(hIcc_sub_half hw₂).1], by linarith [(hIcc_sub_half hw₂).2]⟩ hsec_eq
  have hend0 : γ₁ 0 = γ₂ u₁ := by
    rw [hγ₂_eq_on u₁ (hIcc_sub_half ⟨le_rfl, hu₁_lt_u₂.le⟩)]
    simp [γ₁, hγ0]
  have hend1 : γ₁ t₁ = γ₂ u₂ := by
    rw [hγ₂_eq_on u₂ (hIcc_sub_half ⟨hu₁_lt_u₂.le, le_rfl⟩)]
    simp [γ₁, hγt₁]
  -- Derivative of γ₂ at u_mid and crossing curve c_cross(s) = π(gcCollar u_mid s)
  have hdγ₂_mid : deriv γ₂ u_mid = fderiv ℝ π x_mid (gcSectionDeriv q₀ e_u u_mid) := by
    have hev : γ₂ =ᶠ[𝓝 u_mid] fun u => π (gcSection q₀ e_u u) := by
      have hmem : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 u_mid :=
        Ioo_mem_nhds (by linarith [(abs_le.mp hu_mid_abs).1]) (by linarith [(abs_le.mp hu_mid_abs).2])
      filter_upwards [hmem] with u hu_ioo
      exact hγ₂_eq_on u ⟨hu_ioo.1.le, hu_ioo.2.le⟩
    have hd_π : HasFDerivAt π (fderiv ℝ π x_mid) x_mid :=
      ((hπ_cd.contDiffAt (hopen_π.mem_nhds
        (inner_lt_one_of_unit_ne hf_st.norm₀ (gcSection_props hf u_mid).1 hx_mid_ne_pole))).differentiableAt
        (by simp)).hasFDerivAt
    have hd_comp : HasDerivAt (π ∘ gcSection q₀ e_u)
        (fderiv ℝ π x_mid (gcSectionDeriv q₀ e_u u_mid)) u_mid :=
      hd_π.comp_hasDerivAt u_mid (hasDerivAt_gcSection q₀ e_u u_mid)
    exact (hd_comp.congr_of_eventuallyEq hev).deriv
  have hv_mid_ne : deriv γ₂ u_mid ≠ 0 := by
    rw [hdγ₂_mid]
    have hmp := gcSection_props hf u_mid
    have hev_orth : ⟪x_mid, e_v⟫ = 0 := by rw [real_inner_comm]; exact hmp.2.2.1
    have horth_d_ev : ⟪gcSectionDeriv q₀ e_u u_mid, e_v⟫ = 0 := by
      rw [real_inner_comm]; exact hmp.2.2.2.1
    exact (stereoProj_fderiv_im_ne_zero hf_st hmp.1 hx_mid_ne_pole
      hmp.2.2.2.2.1 hev_orth hmp.2.1 hf.norm₁ horth_d_ev).1
  let c_cross : ℝ → ℂ := fun s => π (gcCollar q₀ e_v e_u u_mid s)
  have hc_cross0 : c_cross 0 = γ₂ u_mid := by
    rw [hγ₂_eq_on u_mid (hIcc_sub_half ⟨hu_mid_Ioo.1.le, hu_mid_Ioo.2.le⟩)]
    simp [c_cross, gcCollar]
  have hc_cross_d : HasDerivAt c_cross (fderiv ℝ π x_mid e_v) 0 := by
    have hd_col : HasDerivAt (gcCollar q₀ e_v e_u u_mid) e_v 0 := by
      have h1 := (Real.hasDerivAt_cos 0).smul_const x_mid
      have h2 := (Real.hasDerivAt_sin 0).smul_const e_v
      exact (h1.add h2).congr_deriv (by simp)
    have hcol0 : gcCollar q₀ e_v e_u u_mid 0 = x_mid := by simp [gcCollar, x_mid]
    have hd_π : HasFDerivAt π (fderiv ℝ π x_mid) (gcCollar q₀ e_v e_u u_mid 0) := by
      rw [hcol0]
      exact ((hπ_cd.contDiffAt (hopen_π.mem_nhds
        (inner_lt_one_of_unit_ne hf_st.norm₀ (gcSection_props hf u_mid).1 hx_mid_ne_pole))).differentiableAt
        (by simp)).hasFDerivAt
    change HasDerivAt (π ∘ gcCollar q₀ e_v e_u u_mid) (fderiv ℝ π x_mid e_v) 0
    exact hd_π.comp_hasDerivAt 0 hd_col
  have hnot_γ₁_mid : ∀ t ∈ Icc 0 t₁, γ₁ t ≠ γ₂ u_mid := by
    intro t ht heq
    rw [hγ₂_eq_on u_mid (hIcc_sub_half ⟨hu_mid_Ioo.1.le, hu_mid_Ioo.2.le⟩)] at heq
    have hpt_eq := stereoProj_injOn hf_st ⟨(hγ_spec t).1, hγ_ne_pole t⟩
      ⟨(gcSection_props hf u_mid).1, hx_mid_ne_pole⟩ heq
    exact hno_mid u_mid hu_mid_Ioo (hC_γ.symm ▸ ⟨t, hpt_eq⟩)
  obtain ⟨ε_jump, hε_jump_pos, hjump⟩ := windingInt_crossing_jump ht₁_Ioo.1 hu₁_lt_u₂
    hγ₁_deriv hd₁_cont hγ₂_cd hγ₂_inj hend0 hend1 hu_mid_Ioo hnot_γ₁_mid hv_mid_ne
    hc_cross0 hc_cross_d (by rwa [hdγ₂_mid])
  -- Construct upper and lower safe neighborhoods U_+ and U_- avoiding γ(Icc 0 t₁)
  -- At t = 0: g_ev(t) = ⟪e_v, γ t⟫ has g_ev 0 = 0, g_ev'(0) > 0; at t = t₁: g_ev t₁ = 0, g_ev'(t₁) > 0
  let g_ev : ℝ → ℝ := fun t => ⟪e_v, γ t⟫
  have hgev_d : ∀ t, HasDerivAt g_ev ⟪e_v, F.field (b, γ t)⟫ t :=
    fun t => ((hasDerivAt_const t e_v).inner ℝ (hγ_spec t).2).congr_deriv (by simp)
  have hpos_0 : 0 < ⟪e_v, F.field (b, γ 0)⟫ := by
    rw [hγ0]; exact htrans u₁ ⟨by linarith [hu₁_mem.1], by linarith [hu₁_mem.2]⟩
  have hpos_t1 : 0 < ⟪e_v, F.field (b, γ t₁)⟫ := by
    rw [hγt₁]; exact htrans u₂ ⟨by linarith [hu₂_mem.1], by linarith [hu₂_mem.2]⟩
  have hpos_T : 0 < ⟪e_v, F.field (b, γ T_min)⟫ := by
    rw [show γ T_min = γ 0 from by simpa using hper 0]
    exact hpos_0
  -- Helper: positive derivative at t₀ with g_ev t₀ = 0 gives sign on (t₀ - δ, t₀) and (t₀, t₀ + δ)
  have hsign_near : ∀ t₀ : ℝ, g_ev t₀ = 0 → 0 < ⟪e_v, F.field (b, γ t₀)⟫ →
      ∃ δ > 0, (∀ s ∈ Ioo 0 δ, 0 < g_ev (t₀ + s)) ∧ (∀ s ∈ Ioo 0 δ, g_ev (t₀ - s) < 0) := by
    intro t₀ hz₀ hc_pos
    let c₀ := ⟪e_v, F.field (b, γ t₀)⟫
    have hlo : (fun h : ℝ => g_ev (t₀ + h) - g_ev t₀ - h * c₀) =o[𝓝 0] (fun h : ℝ => h) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO_nhds_zero.mp (hgev_d t₀)
    obtain ⟨δ_s, hδ_s_pos, herr⟩ := Metric.eventually_nhds_iff_ball.mp
      (Asymptotics.isLittleO_iff.mp hlo (half_pos hc_pos))
    refine ⟨δ_s, hδ_s_pos, fun s hs => ?_, fun s hs => ?_⟩
    · have hb_s : s ∈ ball (0 : ℝ) δ_s := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
      have h1 := herr s hb_s
      rw [hz₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1] at h1
      have := (abs_le.mp h1).1
      have : 0 < s * c₀ := mul_pos hs.1 hc_pos
      linarith
    · have hb_ns : -s ∈ ball (0 : ℝ) δ_s := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs.1]; exact hs.2
      have h1 := herr (-s) hb_ns
      have heq_sub : t₀ + -s = t₀ - s := by ring
      rw [heq_sub, hz₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hs.1] at h1
      have := (abs_le.mp h1).2
      have : 0 < s * c₀ := mul_pos hs.1 hc_pos
      linarith
  obtain ⟨δ_s0, hδ_s0_pos, hgev_0_pos, _⟩ :=
    hsign_near 0 (by dsimp [g_ev]; rw [hγ0]; exact (gcSection_props hf u₁).2.2.1) hpos_0
  obtain ⟨δ_st1, hδ_st1_pos, hgev_t1_pos, hgev_t1_neg⟩ :=
    hsign_near t₁ (by dsimp [g_ev]; rw [hγt₁]; exact (gcSection_props hf u₂).2.2.1) hpos_t1
  obtain ⟨δ_sT, hδ_sT_pos, _, hgev_T_neg⟩ :=
    hsign_near T_min (by
      dsimp [g_ev]
      rw [show γ T_min = γ 0 from by simpa using hper 0, hγ0]
      exact (gcSection_props hf u₁).2.2.1) hpos_T
  let δ_end : ℝ := min (t₁ / 2) (min δ_s0 δ_st1)
  have hδ_end_pos : 0 < δ_end := lt_min (half_pos ht₁_Ioo.1) (lt_min hδ_s0_pos hδ_st1_pos)
  -- Separation distance d_+ between compact γ(Icc 0 (t₁ - δ_end)) and gcSection(Icc u_mid u₂)
  have hdisj_plus : Disjoint (γ '' Icc 0 (t₁ - δ_end)) (gcSection q₀ e_u '' Icc u_mid u₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht_m, rfl⟩ ⟨u, hu_m, hsec_eq⟩
    by_cases hu2 : u = u₂
    · rw [hu2, ← hγt₁] at hsec_eq
      have ht_eq := hinj ⟨ht_m.1, lt_of_le_of_lt ht_m.2 (by linarith [ht₁_Ioo.2])⟩
        ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩ hsec_eq.symm
      linarith [ht_m.2]
    · have hu_ioo : u ∈ Ioo u₁ u₂ :=
        ⟨lt_of_lt_of_le hu_mid_Ioo.1 hu_m.1, lt_of_le_of_ne hu_m.2 hu2⟩
      exact hno_mid u hu_ioo (hC_γ.symm ▸ ⟨t, hsec_eq.symm⟩)
  obtain ⟨d_plus, hd_plus_pos, hth_plus⟩ :=
    (isCompact_Icc.image (contDiff_gcSection q₀ e_u).continuous).exists_thickening_subset_open
      (isCompact_Icc.image hγ_cd.continuous).isClosed.isOpen_compl hdisj_plus.symm.subset_compl_right
  -- Separation distance d_- between compact γ(Icc δ_end t₁) and gcSection(Icc u₁ u_mid)
  have hdisj_minus : Disjoint (γ '' Icc δ_end t₁) (gcSection q₀ e_u '' Icc u₁ u_mid) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht_m, rfl⟩ ⟨u, hu_m, hsec_eq⟩
    by_cases hu1 : u = u₁
    · rw [hu1, ← hγ0] at hsec_eq
      have ht_eq := hinj ⟨le_trans hδ_end_pos.le ht_m.1, lt_of_le_of_lt ht_m.2 ht₁_Ioo.2⟩
        ⟨le_rfl, hT_min⟩ hsec_eq.symm
      linarith [ht_m.1]
    · have hu_ioo : u ∈ Ioo u₁ u₂ :=
        ⟨lt_of_le_of_ne hu_m.1 (Ne.symm hu1), lt_of_le_of_lt hu_m.2 hu_mid_Ioo.2⟩
      exact hno_mid u hu_ioo (hC_γ.symm ▸ ⟨t, hsec_eq.symm⟩)
  obtain ⟨d_minus, hd_minus_pos, hth_minus⟩ :=
    (isCompact_Icc.image (contDiff_gcSection q₀ e_u).continuous).exists_thickening_subset_open
      (isCompact_Icc.image hγ_cd.continuous).isClosed.isOpen_compl hdisj_minus.symm.subset_compl_right
  let r_safe : ℝ := min (1 / 4) (min d_plus d_minus)
  have hrsafe_pos : 0 < r_safe := lt_min (by norm_num) (lt_min hd_plus_pos hd_minus_pos)
  have hrsafe_le : r_safe ≤ 1 / 4 := min_le_left _ _
  -- Verify U_+ and U_- avoid p_inf, γ(Icc 0 t₁), and gcSection(Icc u₁ u₂)
  have hsafe_plus : ∀ x : Point, ‖x‖ = 1 → 0 < ⟪e_v, x⟫ →
      (∃ u ∈ Icc u_mid u₂, dist x (gcSection q₀ e_u u) < r_safe) →
      x ≠ p_inf ∧ (∀ t ∈ Icc 0 t₁, γ₁ t ≠ π x) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ π x) := by
    intro x hx_u hx_pos ⟨u₀, hu₀_m, hx_dist⟩
    have hx_ne_pole : x ≠ p_inf := by
      intro hp
      have hu₀_half : u₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        hIcc_sub_half ⟨le_trans hu_mid_Ioo.1.le hu₀_m.1, hu₀_m.2⟩
      have hcos : 1 / 2 ≤ Real.cos u₀ := by
        have h1 : |Real.cos u₀ - 1| ≤ |u₀| := by
          have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
            (fun r _ => (Real.hasDerivAt_cos r).differentiableAt)
            (fun r _ => by rw [(Real.hasDerivAt_cos r).deriv, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one r)
            (mem_univ (0 : ℝ)) (mem_univ u₀)
          simpa [Real.cos_zero, Real.norm_eq_abs] using hmvt
        have hu_abs : |u₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu₀_half.1], by linarith [hu₀_half.2]⟩
        linarith [(abs_le.mp h1).1]
      have hq_diff : |⟪q₀, x - gcSection q₀ e_u u₀⟫| ≤ dist x (gcSection q₀ e_u u₀) := by
        calc |⟪q₀, x - gcSection q₀ e_u u₀⟫|
          _ ≤ ‖q₀‖ * ‖x - gcSection q₀ e_u u₀‖ := abs_real_inner_le_norm _ _
          _ = dist x (gcSection q₀ e_u u₀) := by rw [hf.norm₀, one_mul, dist_eq_norm]
      have hq_sec := (gcSection_props hf u₀).2.2.2.2.2.1
      have hq_sub : ⟪q₀, x - gcSection q₀ e_u u₀⟫ = ⟪q₀, x⟫ - Real.cos u₀ := by
        rw [inner_sub_right, hq_sec]
      rw [hq_sub] at hq_diff
      have hqx_pos : 0 < ⟪q₀, x⟫ := by linarith [(abs_le.mp hq_diff).1, hx_dist, hrsafe_le]
      rw [hp] at hqx_pos
      linarith
    refine ⟨hx_ne_pole, ?_, ?_⟩
    · intro t ht heq_π
      have hγt_eq := stereoProj_injOn hf_st ⟨(hγ_spec t).1, hγ_ne_pole t⟩
        ⟨hx_u, hx_ne_pole⟩ heq_π
      by_cases hle_end : t ≤ t₁ - δ_end
      · have hth : x ∈ Metric.thickening d_plus (gcSection q₀ e_u '' Icc u_mid u₂) :=
          Metric.mem_thickening_iff.mpr ⟨gcSection q₀ e_u u₀, mem_image_of_mem _ hu₀_m,
            lt_of_lt_of_le hx_dist (le_trans (min_le_right _ _) (min_le_left _ _))⟩
        exact hth_plus hth ⟨t, ⟨ht.1, hle_end⟩, hγt_eq⟩
      · have hs_gt : 0 < t₁ - t ∨ t = t₁ := lt_or_eq_of_le (sub_nonneg.mpr ht.2) |> fun h =>
          h.elim Or.inl (fun h0 => Or.inr (by linarith))
        rcases hs_gt with hs_pos | ht_eq_t1
        · have hs_lt : t₁ - t < δ_st1 := by
            have : δ_end ≤ δ_st1 := le_trans (min_le_right _ _) (min_le_right _ _)
            linarith [not_le.mp hle_end]
          have hneg := hgev_t1_neg (t₁ - t) ⟨hs_pos, hs_lt⟩
          have hsub_t : t₁ - (t₁ - t) = t := by ring
          rw [hsub_t] at hneg
          dsimp [g_ev] at hneg
          rw [hγt_eq] at hneg
          linarith
        · have hz0 : ⟪e_v, γ t₁⟫ = 0 := by rw [hγt₁]; exact (gcSection_props hf u₂).2.2.1
          rw [ht_eq_t1] at hγt_eq
          rw [hγt_eq] at hz0
          linarith
    · intro u hu_m heq_π
      rw [hγ₂_eq_on u (hIcc_sub_half hu_m)] at heq_π
      have hsec_ne_pole : gcSection q₀ e_u u ≠ p_inf := by
        intro hp
        have hq_x := (gcSection_props hf u).2.2.2.2.2.1
        have hc := Real.cos_pos_of_mem_Ioo (x := u)
          ⟨by linarith [(hIcc_sub_half hu_m).1], by linarith [(hIcc_sub_half hu_m).2]⟩
        rw [hp] at hq_x; linarith
      have hsec_eq := stereoProj_injOn hf_st ⟨(gcSection_props hf u).1, hsec_ne_pole⟩
        ⟨hx_u, hx_ne_pole⟩ heq_π
      have hz0 := (gcSection_props hf u).2.2.1
      rw [hsec_eq] at hz0
      linarith
  have hsafe_minus : ∀ x : Point, ‖x‖ = 1 → ⟪e_v, x⟫ < 0 →
      (∃ u ∈ Icc u₁ u_mid, dist x (gcSection q₀ e_u u) < r_safe) →
      x ≠ p_inf ∧ (∀ t ∈ Icc 0 t₁, γ₁ t ≠ π x) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ π x) := by
    intro x hx_u hx_neg ⟨u₀, hu₀_m, hx_dist⟩
    have hx_ne_pole : x ≠ p_inf := by
      intro hp
      have hu₀_half : u₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        hIcc_sub_half ⟨hu₀_m.1, le_trans hu₀_m.2 hu_mid_Ioo.2.le⟩
      have hcos : 1 / 2 ≤ Real.cos u₀ := by
        have h1 : |Real.cos u₀ - 1| ≤ |u₀| := by
          have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
            (fun r _ => (Real.hasDerivAt_cos r).differentiableAt)
            (fun r _ => by rw [(Real.hasDerivAt_cos r).deriv, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one r)
            (mem_univ (0 : ℝ)) (mem_univ u₀)
          simpa [Real.cos_zero, Real.norm_eq_abs] using hmvt
        have hu_abs : |u₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu₀_half.1], by linarith [hu₀_half.2]⟩
        linarith [(abs_le.mp h1).1]
      have hq_diff : |⟪q₀, x - gcSection q₀ e_u u₀⟫| ≤ dist x (gcSection q₀ e_u u₀) := by
        calc |⟪q₀, x - gcSection q₀ e_u u₀⟫|
          _ ≤ ‖q₀‖ * ‖x - gcSection q₀ e_u u₀‖ := abs_real_inner_le_norm _ _
          _ = dist x (gcSection q₀ e_u u₀) := by rw [hf.norm₀, one_mul, dist_eq_norm]
      have hq_sec := (gcSection_props hf u₀).2.2.2.2.2.1
      have hq_sub : ⟪q₀, x - gcSection q₀ e_u u₀⟫ = ⟪q₀, x⟫ - Real.cos u₀ := by
        rw [inner_sub_right, hq_sec]
      rw [hq_sub] at hq_diff
      have hqx_pos : 0 < ⟪q₀, x⟫ := by linarith [(abs_le.mp hq_diff).1, hx_dist, hrsafe_le]
      rw [hp] at hqx_pos
      linarith
    refine ⟨hx_ne_pole, ?_, ?_⟩
    · intro t ht heq_π
      have hγt_eq := stereoProj_injOn hf_st ⟨(hγ_spec t).1, hγ_ne_pole t⟩
        ⟨hx_u, hx_ne_pole⟩ heq_π
      by_cases hge_end : δ_end ≤ t
      · have hth : x ∈ Metric.thickening d_minus (gcSection q₀ e_u '' Icc u₁ u_mid) :=
          Metric.mem_thickening_iff.mpr ⟨gcSection q₀ e_u u₀, mem_image_of_mem _ hu₀_m,
            lt_of_lt_of_le hx_dist (le_trans (min_le_right _ _) (min_le_right _ _))⟩
        exact hth_minus hth ⟨t, ⟨hge_end, ht.2⟩, hγt_eq⟩
      · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · have hz0 : ⟪e_v, γ 0⟫ = 0 := by rw [hγ0]; exact (gcSection_props hf u₁).2.2.1
          rw [hγt_eq] at hz0
          linarith
        · have ht_lt : t < δ_s0 := lt_of_lt_of_le (not_le.mp hge_end)
            (le_trans (min_le_right _ _) (min_le_left _ _))
          have hpos := hgev_0_pos t ⟨ht_pos, ht_lt⟩
          rw [zero_add] at hpos
          dsimp [g_ev] at hpos
          rw [hγt_eq] at hpos
          linarith
    · intro u hu_m heq_π
      rw [hγ₂_eq_on u (hIcc_sub_half hu_m)] at heq_π
      have hsec_ne_pole : gcSection q₀ e_u u ≠ p_inf := by
        intro hp
        have hq_x := (gcSection_props hf u).2.2.2.2.2.1
        have hc := Real.cos_pos_of_mem_Ioo (x := u)
          ⟨by linarith [(hIcc_sub_half hu_m).1], by linarith [(hIcc_sub_half hu_m).2]⟩
        rw [hp] at hq_x; linarith
      have hsec_eq := stereoProj_injOn hf_st ⟨(gcSection_props hf u).1, hsec_ne_pole⟩
        ⟨hx_u, hx_ne_pole⟩ heq_π
      have hz0 := (gcSection_props hf u).2.2.1
      rw [hsec_eq] at hz0
      linarith
  -- Pick h > 0 and ε > 0 and connect the 5 segments!
  let h : ℝ := min (ε_jump / 2) (min (1 / 8) (r_safe / 8))
  have hh_pos : 0 < h := lt_min (half_pos hε_jump_pos) (lt_min (by norm_num) (by positivity))
  have hh_jump : h ∈ Ioo 0 ε_jump :=
    ⟨hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_jump_pos)⟩
  have hh_lt_pi : h < Real.pi := by
    have : h ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hsin_h_pos : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hh_lt_pi
  have h2h_lt : 2 * h < r_safe / 2 := by
    have : h ≤ r_safe / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  -- Choose ε > 0 so γ(t₁ + ε) is within r_safe/2 of σ(u₂) with ⟪e_v, ·⟫ > 0
  -- and γ(T_min - ε) is within r_safe/2 of σ(u₁) with ⟪e_v, ·⟫ < 0
  obtain ⟨δ_c_t1, hδ_c_t1_pos, hc_t1_ball⟩ :=
    Metric.continuousAt_iff.mp (hγ_cd.continuous.continuousAt (x := t₁)) (r_safe / 2) (half_pos hrsafe_pos)
  obtain ⟨δ_c_T, hδ_c_T_pos, hc_T_ball⟩ :=
    Metric.continuousAt_iff.mp (hγ_cd.continuous.continuousAt (x := T_min)) (r_safe / 2) (half_pos hrsafe_pos)
  let ε : ℝ := min ((T_min - t₁) / 4) (min (min (δ_st1 / 2) (δ_sT / 2)) (min (δ_c_t1 / 2) (δ_c_T / 2)))
  have hε_pos : 0 < ε := lt_min (by linarith [ht₁_Ioo.2])
    (lt_min (lt_min (half_pos hδ_st1_pos) (half_pos hδ_sT_pos))
      (lt_min (half_pos hδ_c_t1_pos) (half_pos hδ_c_T_pos)))
  have ht1_lt_T_eps : t₁ + ε < T_min - ε := by
    have : ε ≤ (T_min - t₁) / 4 := min_le_left _ _
    linarith [ht₁_Ioo.2]
  -- Segment 1: Path 1 along γ on [t₁ + ε, T_min - ε]
  have hW_seg1 : windingInt γ₁ t₁ γ₂ u₁ u₂ (γ₁ (T_min - ε)) =
      windingInt γ₁ t₁ γ₂ u₁ u₂ (γ₁ (t₁ + ε)) := by
    refine windingInt_const_along_path ht₁_Ioo.1.le hu₁_lt_u₂.le hγ₁_deriv hd₁_cont
      hγ₂_deriv hd₂_cont hend0 hend1 ht1_lt_T_eps.le hγ₁_cd.continuous.continuousOn ?_ ?_
    · intro s hs t ht heq
      have hs_ioo : s ∈ Ioo t₁ T_min := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hpt_eq := stereoProj_injOn hf_st ⟨(hγ_spec t).1, hγ_ne_pole t⟩
        ⟨(hγ_spec s).1, hγ_ne_pole s⟩ heq
      exact hpath1_disj1 s hs_ioo t ht hpt_eq
    · intro s hs u hu_m heq
      rw [hγ₂_eq_on u (hIcc_sub_half hu_m)] at heq
      have hs_ioo : s ∈ Ioo t₁ T_min := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsec_ne_pole : gcSection q₀ e_u u ≠ p_inf := by
        intro hp
        have hq_x := (gcSection_props hf u).2.2.2.2.2.1
        have hc := Real.cos_pos_of_mem_Ioo (x := u)
          ⟨by linarith [(hIcc_sub_half hu_m).1], by linarith [(hIcc_sub_half hu_m).2]⟩
        rw [hp] at hq_x; linarith
      have hpt_eq := stereoProj_injOn hf_st ⟨(gcSection_props hf u).1, hsec_ne_pole⟩
        ⟨(hγ_spec s).1, hγ_ne_pole s⟩ heq
      exact hpath1_disj2 s hs_ioo u hu_m hpt_eq
  -- Segment 2: normedSeg from γ(T_min - ε) to y_neg = gcCollar q₀ e_v e_u u₁ (-h)
  let y_neg : Point := gcCollar q₀ e_v e_u u₁ (-h)
  let x_neg : Point := gcCollar q₀ e_v e_u u_mid (-h)
  let x_pos : Point := gcCollar q₀ e_v e_u u_mid h
  let y_pos : Point := gcCollar q₀ e_v e_u u₂ h
  have hγ_Teps_dist : dist (γ (T_min - ε)) (gcSection q₀ e_u u₁) < r_safe / 2 := by
    have hγT : γ T_min = gcSection q₀ e_u u₁ := by rw [show γ T_min = γ 0 from by simpa using hper 0, hγ0]
    rw [← hγT]
    refine hc_T_ball ?_
    rw [Real.dist_eq]
    have hsub : T_min - ε - T_min = -ε := by ring
    rw [hsub, abs_neg, abs_of_pos hε_pos]
    have : ε ≤ δ_c_T / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hγ_Teps_neg : ⟪e_v, γ (T_min - ε)⟫ < 0 := by
    have : ε ≤ δ_sT / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    exact hgev_T_neg ε ⟨hε_pos, by linarith⟩
  have hy_neg_dist : dist y_neg (gcSection q₀ e_u u₁) < r_safe / 2 := by
    have hle := gcCollar_dist_gcSection_le hf u₁ (-h)
    rw [abs_neg, abs_of_pos hh_pos] at hle
    linarith
  have hy_neg_ev : ⟪e_v, y_neg⟫ < 0 := by
    rw [(gcCollar_props hf u₁ (-h)).2.1, Real.sin_neg]
    linarith
  have hns_neg := normedSeg_props (gcSection_props hf u₁).1 hrsafe_pos hrsafe_le
    (hγ_spec (T_min - ε)).1 (gcCollar_props hf u₁ (-h)).1 hγ_Teps_dist hy_neg_dist
  have hW_seg2 : windingInt γ₁ t₁ γ₂ u₁ u₂ (π y_neg) =
      windingInt γ₁ t₁ γ₂ u₁ u₂ (γ₁ (T_min - ε)) := by
    let p₂ : ℝ → ℂ := fun s => π (normedSeg (γ (T_min - ε)) y_neg s)
    have hp₂_safe : ∀ s ∈ Icc (0 : ℝ) 1,
        normedSeg (γ (T_min - ε)) y_neg s ≠ p_inf ∧
        (∀ t ∈ Icc 0 t₁, γ₁ t ≠ p₂ s) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ p₂ s) := by
      intro s hs
      exact hsafe_minus _ (hns_neg.2.2.2.1 s hs) (hns_neg.2.2.2.2.2.2 e_v s hs hγ_Teps_neg hy_neg_ev)
        ⟨u₁, ⟨le_rfl, hu_mid_Ioo.1.le⟩, hns_neg.2.2.2.2.1 s hs⟩
    have hp₂_cont : ContinuousOn p₂ (Icc 0 1) :=
      continuousOn_stereoProj_comp hf_st hns_neg.2.2.1 hns_neg.2.2.2.1 fun s hs => (hp₂_safe s hs).1
    have hw := windingInt_const_along_path ht₁_Ioo.1.le hu₁_lt_u₂.le hγ₁_deriv hd₁_cont
      hγ₂_deriv hd₂_cont hend0 hend1 zero_le_one hp₂_cont
      (fun s hs => (hp₂_safe s hs).2.1) (fun s hs => (hp₂_safe s hs).2.2)
    dsimp [p₂] at hw
    rw [hns_neg.1, hns_neg.2.1] at hw
    exact hw
  -- Segment 3: collar u ∈ [u₁, u_mid] at -h from y_neg to x_neg
  have hW_seg3 : windingInt γ₁ t₁ γ₂ u₁ u₂ (π x_neg) =
      windingInt γ₁ t₁ γ₂ u₁ u₂ (π y_neg) := by
    let p₃ : ℝ → ℂ := fun u => π (gcCollar q₀ e_v e_u u (-h))
    have hp₃_safe : ∀ u ∈ Icc u₁ u_mid,
        gcCollar q₀ e_v e_u u (-h) ≠ p_inf ∧
        (∀ t ∈ Icc 0 t₁, γ₁ t ≠ p₃ u) ∧ (∀ w ∈ Icc u₁ u₂, γ₂ w ≠ p₃ u) := by
      intro u hu_m
      have hd_col : dist (gcCollar q₀ e_v e_u u (-h)) (gcSection q₀ e_u u) < r_safe := by
        have hle := gcCollar_dist_gcSection_le hf u (-h)
        rw [abs_neg, abs_of_pos hh_pos] at hle
        linarith
      have hev_col : ⟪e_v, gcCollar q₀ e_v e_u u (-h)⟫ < 0 := by
        rw [(gcCollar_props hf u (-h)).2.1, Real.sin_neg]; linarith
      exact hsafe_minus _ (gcCollar_props hf u (-h)).1 hev_col ⟨u, hu_m, hd_col⟩
    have hp₃_cont : ContinuousOn p₃ (Icc u₁ u_mid) :=
      continuousOn_stereoProj_comp hf_st (continuous_gcCollar_u q₀ e_v e_u (-h)).continuousOn
        (fun u _ => (gcCollar_props hf u (-h)).1) (fun u hu_m => (hp₃_safe u hu_m).1)
    have hw := windingInt_const_along_path ht₁_Ioo.1.le hu₁_lt_u₂.le hγ₁_deriv hd₁_cont
      hγ₂_deriv hd₂_cont hend0 hend1 hu_mid_Ioo.1.le hp₃_cont
      (fun u hu_m => (hp₃_safe u hu_m).2.1) (fun u hu_m => (hp₃_safe u hu_m).2.2)
    dsimp [p₃, x_neg, y_neg] at hw ⊢
    exact hw
  -- Segment 4: jump from x_neg = c_cross (-h) to x_pos = c_cross h
  have hW_seg4 : windingInt γ₁ t₁ γ₂ u₁ u₂ (π x_pos) -
      windingInt γ₁ t₁ γ₂ u₁ u₂ (π x_neg) = -1 :=
    (hjump h hh_jump).2.2.2.2
  -- Segment 5a: collar u ∈ [u_mid, u₂] at +h from x_pos to y_pos
  have hW_seg5a : windingInt γ₁ t₁ γ₂ u₁ u₂ (π y_pos) =
      windingInt γ₁ t₁ γ₂ u₁ u₂ (π x_pos) := by
    let p₄ : ℝ → ℂ := fun u => π (gcCollar q₀ e_v e_u u h)
    have hp₄_safe : ∀ u ∈ Icc u_mid u₂,
        gcCollar q₀ e_v e_u u h ≠ p_inf ∧
        (∀ t ∈ Icc 0 t₁, γ₁ t ≠ p₄ u) ∧ (∀ w ∈ Icc u₁ u₂, γ₂ w ≠ p₄ u) := by
      intro u hu_m
      have hd_col : dist (gcCollar q₀ e_v e_u u h) (gcSection q₀ e_u u) < r_safe := by
        have hle := gcCollar_dist_gcSection_le hf u h
        rw [abs_of_pos hh_pos] at hle
        linarith
      have hev_col : 0 < ⟪e_v, gcCollar q₀ e_v e_u u h⟫ := by
        rw [(gcCollar_props hf u h).2.1]; exact hsin_h_pos
      exact hsafe_plus _ (gcCollar_props hf u h).1 hev_col ⟨u, hu_m, hd_col⟩
    have hp₄_cont : ContinuousOn p₄ (Icc u_mid u₂) :=
      continuousOn_stereoProj_comp hf_st (continuous_gcCollar_u q₀ e_v e_u h).continuousOn
        (fun u _ => (gcCollar_props hf u h).1) (fun u hu_m => (hp₄_safe u hu_m).1)
    have hw := windingInt_const_along_path ht₁_Ioo.1.le hu₁_lt_u₂.le hγ₁_deriv hd₁_cont
      hγ₂_deriv hd₂_cont hend0 hend1 hu_mid_Ioo.2.le hp₄_cont
      (fun u hu_m => (hp₄_safe u hu_m).2.1) (fun u hu_m => (hp₄_safe u hu_m).2.2)
    dsimp [p₄, x_pos, y_pos] at hw ⊢
    exact hw
  -- Segment 5b: normedSeg from y_pos to γ(t₁ + ε)
  have hγ_t1eps_dist : dist (γ (t₁ + ε)) (gcSection q₀ e_u u₂) < r_safe / 2 := by
    rw [← hγt₁]
    refine hc_t1_ball ?_
    rw [Real.dist_eq]
    have hsub : t₁ + ε - t₁ = ε := by ring
    rw [hsub, abs_of_pos hε_pos]
    have : ε ≤ δ_c_t1 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hγ_t1eps_pos : 0 < ⟪e_v, γ (t₁ + ε)⟫ := by
    have : ε ≤ δ_st1 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    exact hgev_t1_pos ε ⟨hε_pos, by linarith⟩
  have hy_pos_dist : dist y_pos (gcSection q₀ e_u u₂) < r_safe / 2 := by
    have hle := gcCollar_dist_gcSection_le hf u₂ h
    rw [abs_of_pos hh_pos] at hle
    linarith
  have hy_pos_ev : 0 < ⟪e_v, y_pos⟫ := by
    rw [(gcCollar_props hf u₂ h).2.1]; exact hsin_h_pos
  have hns_pos := normedSeg_props (gcSection_props hf u₂).1 hrsafe_pos hrsafe_le
    (gcCollar_props hf u₂ h).1 (hγ_spec (t₁ + ε)).1 hy_pos_dist hγ_t1eps_dist
  have hW_seg5b : windingInt γ₁ t₁ γ₂ u₁ u₂ (γ₁ (t₁ + ε)) =
      windingInt γ₁ t₁ γ₂ u₁ u₂ (π y_pos) := by
    let p₅ : ℝ → ℂ := fun s => π (normedSeg y_pos (γ (t₁ + ε)) s)
    have hp₅_safe : ∀ s ∈ Icc (0 : ℝ) 1,
        normedSeg y_pos (γ (t₁ + ε)) s ≠ p_inf ∧
        (∀ t ∈ Icc 0 t₁, γ₁ t ≠ p₅ s) ∧ (∀ u ∈ Icc u₁ u₂, γ₂ u ≠ p₅ s) := by
      intro s hs
      exact hsafe_plus _ (hns_pos.2.2.2.1 s hs) (hns_pos.2.2.2.2.2.1 e_v s hs hy_pos_ev hγ_t1eps_pos)
        ⟨u₂, ⟨hu_mid_Ioo.2.le, le_rfl⟩, hns_pos.2.2.2.2.1 s hs⟩
    have hp₅_cont : ContinuousOn p₅ (Icc 0 1) :=
      continuousOn_stereoProj_comp hf_st hns_pos.2.2.1 hns_pos.2.2.2.1 fun s hs => (hp₅_safe s hs).1
    have hw := windingInt_const_along_path ht₁_Ioo.1.le hu₁_lt_u₂.le hγ₁_deriv hd₁_cont
      hγ₂_deriv hd₂_cont hend0 hend1 zero_le_one hp₅_cont
      (fun s hs => (hp₅_safe s hs).2.1) (fun s hs => (hp₅_safe s hs).2.2)
    dsimp [p₅] at hw
    rw [hns_pos.1, hns_pos.2.1] at hw
    exact hw
  omega

theorem single_hit_section {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    {r_u : ℝ} (hru_pos : 0 < r_u) (hru_le : r_u ≤ 1 / 4)
    (htrans : ∀ u ∈ Icc (-2 * r_u) (2 * r_u), 0 < ⟪e_v, F.field (b, gcSection q₀ e_u u)⟫)
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b, x)) C) :
    ∀ u_a ∈ Icc (-r_u) r_u, ∀ u_b ∈ Icc (-r_u) r_u,
      gcSection q₀ e_u u_a ∈ C → gcSection q₀ e_u u_b ∈ C → u_a = u_b := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  obtain ⟨γ_raw, T_min, hT_min, hper_raw, hinj_raw, hC_range, hγ_raw_cd, _, hγ_raw_spec⟩ :=
    exists_minimal_period hr₀ hballU F hb hC
  have hC_Icc : C = γ_raw '' Icc 0 T_min := by
    rw [hC_range, ← hper_raw.image_Icc hT_min 0]
    simp only [zero_add]
  let H_u : Set ℝ := {u ∈ Icc (-r_u) r_u | gcSection q₀ e_u u ∈ C}
  have hHu_fin : H_u.Finite := by
    let S_t : Set ℝ := {t ∈ Icc 0 T_min | γ_raw t ∈ gcSection q₀ e_u '' Icc (-r_u) r_u}
    have hSt_comp : IsCompact S_t :=
      isCompact_Icc.inter_right
        ((isCompact_Icc.image (contDiff_gcSection q₀ e_u).continuous).isClosed.preimage
          hγ_raw_cd.continuous)
    have hSt_fin : S_t.Finite := by
      refine finite_isolated_zeros (g := fun t => ⟪e_v, γ_raw t⟫) hSt_comp ?_ ?_
      · rintro t ⟨_, u, _, hgu⟩
        rw [← hgu]
        exact (gcSection_props hf u).2.2.1
      · rintro t ⟨_, u, hu_m, hgu⟩
        refine ⟨⟪e_v, F.field (b, γ_raw t)⟫, ?_,
          ((hasDerivAt_const t e_v).inner ℝ (hγ_raw_spec t).2).congr_deriv (by simp)⟩
        rw [← hgu]
        exact (htrans u ⟨by linarith [hu_m.1], by linarith [hu_m.2]⟩).ne'
    have hHu_sub : H_u ⊆ (fun t => Real.arcsin ⟪e_u, γ_raw t⟫) '' S_t := by
      rintro u ⟨hu_m, hu_C⟩
      rw [hC_Icc] at hu_C
      rcases hu_C with ⟨t, ht_Icc, hγt⟩
      refine ⟨t, ⟨ht_Icc, u, hu_m, hγt.symm⟩, ?_⟩
      dsimp
      rw [hγt, (gcSection_props hf u).2.2.2.2.2.2,
        Real.arcsin_sin (by linarith [hu_m.1]) (by linarith [hu_m.2])]
    exact (hSt_fin.image _).subset hHu_sub
  intro u_a hu_a u_b hu_b hua_C hub_C
  by_contra hne_ab
  classical
  let F_u : Finset ℝ := hHu_fin.toFinset
  have hua_F : u_a ∈ F_u := hHu_fin.mem_toFinset.mpr ⟨hu_a, hua_C⟩
  have hub_F : u_b ∈ F_u := hHu_fin.mem_toFinset.mpr ⟨hu_b, hub_C⟩
  let u₁ : ℝ := F_u.min' ⟨u_a, hua_F⟩
  have hu₁_F : u₁ ∈ F_u := F_u.min'_mem ⟨u_a, hua_F⟩
  have hu₁_H : u₁ ∈ H_u := hHu_fin.mem_toFinset.mp hu₁_F
  have herase_ne : (F_u.erase u₁).Nonempty := by
    by_cases ha1 : u_a = u₁
    · exact ⟨u_b, Finset.mem_erase.mpr ⟨fun hb1 => hne_ab (ha1.trans hb1.symm), hub_F⟩⟩
    · exact ⟨u_a, Finset.mem_erase.mpr ⟨ha1, hua_F⟩⟩
  let u₂ : ℝ := (F_u.erase u₁).min' herase_ne
  have hu₂_er : u₂ ∈ F_u.erase u₁ := (F_u.erase u₁).min'_mem herase_ne
  have hu₂_F : u₂ ∈ F_u := Finset.mem_of_mem_erase hu₂_er
  have hu₂_H : u₂ ∈ H_u := hHu_fin.mem_toFinset.mp hu₂_F
  have hu₁_mem : -r_u ≤ u₁ ∧ u₁ ≤ r_u := hu₁_H.1
  have hu₂_mem : -r_u ≤ u₂ ∧ u₂ ≤ r_u := hu₂_H.1
  have hu₁_lt_u₂ : u₁ < u₂ := lt_of_le_of_ne (F_u.min'_le u₂ hu₂_F) (Finset.ne_of_mem_erase hu₂_er).symm
  have hno_mid : ∀ u ∈ Ioo u₁ u₂, gcSection q₀ e_u u ∉ C := by
    intro u hu_ioo hu_C
    have hu_in : u ∈ Icc (-r_u) r_u := ⟨le_trans hu₁_mem.1 hu_ioo.1.le, le_trans hu_ioo.2.le hu₂_mem.2⟩
    have hu_er : u ∈ F_u.erase u₁ :=
      Finset.mem_erase.mpr ⟨hu_ioo.1.ne', hHu_fin.mem_toFinset.mpr ⟨hu_in, hu_C⟩⟩
    exact not_le_of_gt hu_ioo.2 ((F_u.erase u₁).min'_le u hu_er)
  obtain ⟨t_sh, ht_sh⟩ : ∃ t_sh, γ_raw t_sh = gcSection q₀ e_u u₁ := by
    change gcSection q₀ e_u u₁ ∈ range γ_raw
    rw [← hC_range]
    exact hu₁_H.2
  let γ : ℝ → Point := fun t => γ_raw (t_sh + t)
  have hγ0 : γ 0 = gcSection q₀ e_u u₁ := by simp [γ, ht_sh]
  have hper : Function.Periodic γ T_min := fun t => by
    dsimp [γ]
    rw [← add_assoc, hper_raw (t_sh + t)]
  have hγ_cd : ContDiff ℝ ∞ γ := hγ_raw_cd.comp (contDiff_const.add contDiff_id)
  have hγ_spec : ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t := fun t =>
    ⟨(hγ_raw_spec (t_sh + t)).1,
     ((hγ_raw_spec (t_sh + t)).2.scomp t ((hasDerivAt_id t).const_add t_sh)).congr_deriv (one_smul ℝ _)⟩
  have hγ_flow : ∀ t, γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t) :=
    periodicOrbit_eq_shellFlow hr₀ hballU F hb (fun t => (hγ_spec t).1) (fun t => (hγ_spec t).2)
  have hC_γ : C = range γ := by
    rw [hC_range]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - t_sh, by simp [γ]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t_sh + t, rfl⟩
  have hinj : InjOn γ (Ico 0 T_min) := by
    intro s₁ hs₁ s₂ hs₂ heq_s
    by_contra hne_s
    have hperiod_sub : ∀ a_s b_s : ℝ, γ a_s = γ b_s → a_s < b_s →
        Function.Periodic γ_raw (b_s - a_s) := by
      intro a_s b_s hab_eq hab_lt x
      have h1 : γ ((x - t_sh) + (b_s - a_s)) = shellFlow a₀ r₀ hr₀ F (b, γ b_s, (x - t_sh) - a_s) := by
        rw [hγ_flow _, hγ_flow b_s, shellFlow_add hr₀ hballU F]
        congr 1; congr 1; congr 1; ring
      have h2 : γ (x - t_sh) = shellFlow a₀ r₀ hr₀ F (b, γ a_s, (x - t_sh) - a_s) := by
        rw [hγ_flow (x - t_sh), hγ_flow a_s, shellFlow_add hr₀ hballU F]
        congr 1; congr 1; congr 1; ring
      have h3 : γ ((x - t_sh) + (b_s - a_s)) = γ (x - t_sh) := by rw [h1, ← hab_eq, ← h2]
      dsimp [γ] at h3
      have hl : t_sh + (x - t_sh + (b_s - a_s)) = x + (b_s - a_s) := by ring
      have hr : t_sh + (x - t_sh) = x := by ring
      rwa [hl, hr] at h3
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · have hp := hperiod_sub s₁ s₂ heq_s hlt
      have heq0 : γ_raw (s₂ - s₁) = γ_raw 0 := by simpa using hp 0
      have hmem : s₂ - s₁ ∈ Ico 0 T_min := ⟨sub_nonneg.mpr hlt.le, by linarith [hs₁.1, hs₂.2]⟩
      have hz := hinj_raw hmem ⟨le_rfl, hT_min⟩ heq0
      linarith
    · have hp := hperiod_sub s₂ s₁ heq_s.symm hgt
      have heq0 : γ_raw (s₁ - s₂) = γ_raw 0 := by simpa using hp 0
      have hmem : s₁ - s₂ ∈ Ico 0 T_min := ⟨sub_nonneg.mpr hgt.le, by linarith [hs₂.1, hs₁.2]⟩
      have hz := hinj_raw hmem ⟨le_rfl, hT_min⟩ heq0
      linarith
  obtain ⟨t₁, ht₁_Ioo, hγt₁⟩ : ∃ t₁ ∈ Ioo 0 T_min, γ t₁ = gcSection q₀ e_u u₂ := by
    obtain ⟨t_any, ht_any⟩ : ∃ t_any, γ t_any = gcSection q₀ e_u u₂ := by
      change gcSection q₀ e_u u₂ ∈ range γ
      rw [← hC_γ]; exact hu₂_H.2
    let k : ℤ := ⌊t_any / T_min⌋
    let t₁ : ℝ := t_any - k * T_min
    have ht₁_ge : 0 ≤ t₁ := by
      dsimp [t₁, k]
      have := Int.floor_le (t_any / T_min)
      have := (le_div_iff₀ hT_min).mp this
      linarith
    have ht₁_lt : t₁ < T_min := by
      dsimp [t₁, k]
      have := Int.lt_floor_add_one (t_any / T_min)
      have := (div_lt_iff₀ hT_min).mp this
      linarith
    have hγ_t1 : γ t₁ = gcSection q₀ e_u u₂ := by
      have hper_z : γ (t₁ + k • T_min) = γ t₁ := hper.zsmul k t₁
      have hsum : t₁ + k • T_min = t_any := by
        rw [zsmul_eq_mul]
        dsimp [t₁]
        ring
      rw [hsum] at hper_z
      exact hper_z.symm.trans ht_any
    have ht₁_ne0 : t₁ ≠ 0 := by
      intro hz
      rw [hz, hγ0] at hγ_t1
      have hinj_sec := gcSection_injOn hf
        ⟨by linarith [hu₁_mem.1], by linarith [hu₁_mem.2]⟩
        ⟨by linarith [hu₂_mem.1], by linarith [hu₂_mem.2]⟩ hγ_t1.symm
      exact hu₁_lt_u₂.ne' hinj_sec
    exact ⟨t₁, ⟨lt_of_le_of_ne ht₁_ge ht₁_ne0.symm, ht₁_lt⟩, hγ_t1⟩
  exact single_hit_contradiction_of_arc F hf hru_le htrans hT_min hper hinj hγ_cd hγ_spec
    hu₁_mem hu₂_mem hu₁_lt_u₂ ht₁_Ioo hγ0 hγt₁ (fun u hu_ioo => by rw [← hC_γ]; exact hno_mid u hu_ioo)

/- ### 13. Vietoris Distance Helpers, Uniform Period Bounds, and Non-Periodic Cyclicity `0` -/

lemma nonemptyCompacts_dist_lt_imp {D K : TopologicalSpace.NonemptyCompacts Point} {δ : ℝ}
    (hdist : dist D K < δ) :
    ((D : Set Point) ⊆ Metric.thickening δ (K : Set Point)) ∧
    (∀ x ∈ (K : Set Point), ∃ y ∈ (D : Set Point), dist y x < δ) := by
  have hsub : ∀ (A B : TopologicalSpace.NonemptyCompacts Point), dist A B < δ →
      (A : Set Point) ⊆ Metric.thickening δ (B : Set Point) := by
    intro A B hab z hz
    have hlip := (Metric.lipschitz_infDist_set z).dist_le_mul B A
    have hz0 : infDist z (A : Set Point) = 0 := infDist_zero_of_mem hz
    rw [Real.dist_eq, hz0, sub_zero, NNReal.coe_one, one_mul, dist_comm,
      abs_of_nonneg infDist_nonneg] at hlip
    obtain ⟨w, hw, hzw⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty z
    exact Metric.mem_thickening_iff.mpr ⟨w, hw, lt_of_eq_of_lt hzw.symm (lt_of_le_of_lt hlip hab)⟩
  refine ⟨hsub D K hdist, fun x hx => ?_⟩
  have hx_th := hsub K D (by rwa [dist_comm]) hx
  rcases Metric.mem_thickening_iff.mp hx_th with ⟨y, hy, hxy⟩
  exact ⟨y, hy, by rwa [dist_comm]⟩

theorem exists_period_le_index_of_tendsto {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    (F : Family n U) {a : Parameters n} (ha : a ∈ U)
    (K : TopologicalSpace.NonemptyCompacts Point)
    (hK_sph : (K : Set Point) ⊆ sphere 0 1)
    (hK_neq : ∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0)
    {p : ℕ → Parameters n × TopologicalSpace.NonemptyCompacts Point}
    (hp_lim : Tendsto p atTop (𝓝 (a, K)))
    (hp_cyc : ∀ i, IsLimitCycle (fun x => F.field ((p i).1, x)) ((p i).2 : Set Point)) :
    ∃ i : ℕ, ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (i : ℝ) ∧ Function.Periodic γ T ∧
      (∃ s t, γ s ≠ γ t) ∧ ((p i).2 : Set Point) = range γ ∧
      ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field ((p i).1, γ t)) t := by
  obtain ⟨R_U, hRU_pos, hRU_sub⟩ := Metric.isOpen_iff.mp hU a ha
  let r₀ : ℝ := R_U / 3
  have hr₀ : 0 < r₀ := by positivity
  have hballU : closedBall a (2 * r₀) ⊆ U := fun b hb =>
    hRU_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by dsimp [r₀]; linarith)))
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  obtain ⟨M_raw, _, hM_raw, _, _⟩ := isNiceVF_bounds hnice
  let M_glob : ℝ := (M_raw : ℝ) + 1
  have hM_glob_pos : 0 < M_glob := by positivity
  have hsh_le : ∀ (b : Parameters n) (x : Point), ‖shellField a r₀ hr₀ F (b, x)‖ ≤ M_glob := by
    intro b x
    have h1 : ‖augShellField a r₀ hr₀ F (b, x)‖ ≤ (M_raw : ℝ) := hM_raw (b, x)
    have h2 : ‖shellField a r₀ hr₀ F (b, x)‖ ≤ ‖augShellField a r₀ hr₀ F (b, x)‖ :=
      norm_snd_le (augShellField a r₀ hr₀ F (b, x))
    dsimp [M_glob]
    linarith
  have hflow_lip : ∀ (b : Parameters n) (x₀ : Point) (t₁ t₂ : ℝ),
      dist (shellFlow a r₀ hr₀ F (b, x₀, t₁)) (shellFlow a r₀ hr₀ F (b, x₀, t₂)) ≤
        M_glob * |t₁ - t₂| := by
    intro b x₀ t₁ t₂
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := M_glob)
      (fun s _ => (hasDerivAt_shellFlow_time hr₀ hballU F b x₀ s).differentiableAt)
      (fun s _ => by rw [(hasDerivAt_shellFlow_time hr₀ hballU F b x₀ s).deriv]; exact hsh_le b _)
      (mem_univ t₂) (mem_univ t₁)
    simpa [dist_eq_norm, Real.norm_eq_abs] using hmvt
  -- Local transverse flowbox data around each q ∈ K
  have hlocal_q : ∀ q : (K : Set Point),
      ∃ (e_v e_u : Point) (r_b r_u r_q τ_q τ_lo : ℝ),
        IsONFrame (q : Point) e_v e_u ∧
        0 < r_b ∧ r_b ≤ r₀ ∧
        0 < r_u ∧ r_u ≤ 1 / 4 ∧
        0 < r_q ∧ 0 < τ_q ∧ 0 < τ_lo ∧
        (∀ b ∈ ball a r_b, ∀ z ∈ ball (q : Point) (4 * r_u),
          0 < ⟪e_v, F.field (b, z)⟫) ∧
        (∀ b ∈ ball a r_b, ∀ γ : ℝ → Point,
          (∀ t, γ t = shellFlow a r₀ hr₀ F (b, γ 0, t)) →
          (∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) →
          (∀ t₀, γ t₀ ∈ ball (q : Point) r_q →
            ∃ s ∈ Icc (-τ_q) τ_q, ∃ u ∈ Icc (-r_u) r_u,
              γ (t₀ + s) = gcSection (q : Point) e_u u) ∧
          (γ 0 ∈ ball (q : Point) r_q → ∀ t ∈ Ioo 0 τ_lo, γ t ≠ γ 0)) := by
    intro ⟨q, hqK⟩
    have hq_norm : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hK_sph hqK
    let v_q : Point := F.field (a, q)
    have hvq_ne : v_q ≠ 0 := hK_neq q hqK
    have hvq_pos : 0 < ‖v_q‖ := norm_pos_iff.mpr hvq_ne
    let c_q : ℝ := ‖v_q‖ / 2
    have hcq_pos : 0 < c_q := half_pos hvq_pos
    let e_v : Point := ‖v_q‖⁻¹ • v_q
    have hev_norm : ‖e_v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvq_pos, inv_mul_cancel₀ hvq_pos.ne']
    have hq_ev : ⟪q, e_v⟫ = 0 := by
      dsimp [e_v, v_q]
      rw [inner_smul_right, F.tangent a ha q hq_norm, mul_zero]
    let e_u : Point := cross3 q e_v
    have hf_q : IsONFrame q e_v e_u := isONFrame_cross3 hq_norm hev_norm hq_ev
    have haq_in : ((a, q) : Ambient n) ∈ parameterRegion U := ha
    have hF_cont : ContinuousAt F.field (a, q) :=
      F.smooth.continuousOn.continuousAt ((isOpen_parameterRegion hU).mem_nhds haq_in)
    have hinner_aq : ⟪e_v, F.field (a, q)⟫ = 2 * c_q := by
      dsimp [e_v, v_q, c_q]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hvq_pos.ne']
      ring
    have hev_cont : ContinuousAt (fun z : Ambient n => ⟪e_v, F.field z⟫) (a, q) :=
      continuousAt_const.inner hF_cont
    obtain ⟨δ_prod, hδ_prod_pos, hδ_prod⟩ := Metric.continuousAt_iff.mp hev_cont c_q hcq_pos
    let r_b : ℝ := min r₀ (δ_prod / 2)
    have hrb_pos : 0 < r_b := lt_min hr₀ (half_pos hδ_prod_pos)
    let r_u : ℝ := min (1 / 4) (δ_prod / 8)
    have hru_pos : 0 < r_u := lt_min (by norm_num) (by positivity)
    have hru_le : r_u ≤ 1 / 4 := min_le_left _ _
    have hgt_cq : ∀ b ∈ ball a r_b, ∀ z ∈ ball q (4 * r_u), c_q < ⟪e_v, F.field (b, z)⟫ := by
      intro b hb_m z hz_m
      have hdist_bz : dist ((b, z) : Ambient n) (a, q) < δ_prod := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact lt_of_lt_of_le hb_m (le_trans (min_le_right _ _) (by linarith))
        · have : 4 * r_u ≤ δ_prod / 2 := by
            have := min_le_right (1 / 4) (δ_prod / 8)
            dsimp [r_u]; linarith
          exact lt_of_lt_of_le hz_m (by linarith)
      have hd := hδ_prod hdist_bz
      rw [Real.dist_eq, hinner_aq] at hd
      linarith [(abs_lt.mp hd).1]
    have hsin_ru_pos : 0 < Real.sin r_u :=
      Real.sin_pos_of_pos_of_lt_pi hru_pos (by linarith [Real.pi_gt_three])
    let r_q : ℝ := min (r_u / 4) (Real.sin r_u / (2 * (2 * M_glob / c_q + 1)))
    have hrq_pos : 0 < r_q := lt_min (by positivity) (div_pos hsin_ru_pos (by positivity))
    let τ_q : ℝ := 2 * r_q / c_q
    have hτq_pos : 0 < τ_q := div_pos (by positivity) hcq_pos
    have hexcur : M_glob * τ_q + r_q < Real.sin r_u := by
      have h1 : M_glob * τ_q + r_q = (2 * M_glob / c_q + 1) * r_q := by dsimp [τ_q]; field_simp
      have h2 : r_q ≤ Real.sin r_u / (2 * (2 * M_glob / c_q + 1)) := min_le_right _ _
      have hpos_den : 0 < 2 * M_glob / c_q + 1 := by positivity
      calc M_glob * τ_q + r_q
        _ = (2 * M_glob / c_q + 1) * r_q := h1
        _ ≤ (2 * M_glob / c_q + 1) * (Real.sin r_u / (2 * (2 * M_glob / c_q + 1))) :=
          mul_le_mul_of_nonneg_left h2 hpos_den.le
        _ = Real.sin r_u / 2 := by field_simp [hpos_den.ne']
        _ < Real.sin r_u := half_lt_self hsin_ru_pos
    let τ_lo : ℝ := r_u / M_glob
    have hτlo_pos : 0 < τ_lo := div_pos hru_pos hM_glob_pos
    refine ⟨e_v, e_u, r_b, r_u, r_q, τ_q, τ_lo, hf_q, hrb_pos, min_le_left _ _,
      hru_pos, hru_le, hrq_pos, hτq_pos, hτlo_pos,
      fun b hb_m z hz_m => lt_trans hcq_pos (hgt_cq b hb_m z hz_m), ?_⟩
    intro b hb_m γ hγ_fl hγ_sp
    have hγ_lip : ∀ t₁ t₂ : ℝ, dist (γ t₁) (γ t₂) ≤ M_glob * |t₁ - t₂| := by
      intro t₁ t₂; rw [hγ_fl t₁, hγ_fl t₂]; exact hflow_lip b (γ 0) t₁ t₂
    refine ⟨?_, ?_⟩
    · intro t₀ ht₀_b
      let g : ℝ → ℝ := fun s => ⟪e_v, γ (t₀ + s)⟫
      have hgd : ∀ s, HasDerivAt g ⟪e_v, F.field (b, γ (t₀ + s))⟫ s := fun s =>
        ((hasDerivAt_const s e_v).inner ℝ
          (((hγ_sp (t₀ + s)).2.scomp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (one_smul ℝ _))).congr_deriv
          (by simp)
      have hball_on : ∀ s ∈ Icc (-τ_q) τ_q, γ (t₀ + s) ∈ ball q (4 * r_u) := by
        intro s hs
        have hd1 : dist (γ (t₀ + s)) (γ t₀) ≤ M_glob * τ_q := by
          have := hγ_lip (t₀ + s) t₀
          have hsub : t₀ + s - t₀ = s := by ring
          rw [hsub] at this
          exact le_trans this (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hM_glob_pos.le)
        have hsin_le : Real.sin r_u ≤ r_u := by
          simpa [abs_of_pos hru_pos, abs_of_pos hsin_ru_pos] using @Real.abs_sin_le_abs r_u
        have hd_tot : dist (γ (t₀ + s)) q < Real.sin r_u :=
          lt_trans (lt_of_le_of_lt (dist_triangle _ (γ t₀) _) (add_lt_add_of_le_of_lt hd1 ht₀_b)) hexcur
        exact Metric.mem_ball.mpr (lt_of_lt_of_le hd_tot (by linarith))
      have hg0_abs : |g 0| < r_q := by
        have hq0 : ⟪e_v, q⟫ = 0 := by rw [real_inner_comm]; exact hq_ev
        have heq : g 0 = ⟪e_v, γ t₀ - q⟫ := by simp [g, inner_sub_right, hq0]
        rw [heq]
        calc |⟪e_v, γ t₀ - q⟫|
          _ ≤ ‖e_v‖ * ‖γ t₀ - q‖ := abs_real_inner_le_norm _ _
          _ = dist (γ t₀) q := by rw [hev_norm, one_mul, dist_eq_norm]
          _ < r_q := ht₀_b
      -- Lower bound on g(τ_q) - g(0) and g(0) - g(-τ_q) via MVT on s ↦ c_q * s - g s
      have hmvt_pos : c_q * τ_q ≤ g τ_q - g 0 := by
        let h_aux : ℝ → ℝ := fun s => c_q * s - g s
        have hd_aux : ∀ s, HasDerivAt h_aux (c_q - ⟪e_v, F.field (b, γ (t₀ + s))⟫) s :=
          fun s => (((hasDerivAt_id s).const_mul c_q).congr_deriv (mul_one c_q)).sub (hgd s)
        have hmono : AntitoneOn h_aux (Icc 0 τ_q) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 τ_q)
            (fun s _ => (hd_aux s).continuousAt.continuousWithinAt)
            (fun s _ => (hd_aux s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hd_aux s).deriv]
              have := hgt_cq b hb_m _ (hball_on s ⟨by linarith [hs.1], hs.2.le⟩)
              linarith)
        have hle := hmono ⟨le_rfl, hτq_pos.le⟩ ⟨hτq_pos.le, le_rfl⟩ hτq_pos.le
        dsimp [h_aux] at hle
        linarith
      have hmvt_neg : c_q * τ_q ≤ g 0 - g (-τ_q) := by
        let h_aux : ℝ → ℝ := fun s => c_q * s - g s
        have hd_aux : ∀ s, HasDerivAt h_aux (c_q - ⟪e_v, F.field (b, γ (t₀ + s))⟫) s :=
          fun s => (((hasDerivAt_id s).const_mul c_q).congr_deriv (mul_one c_q)).sub (hgd s)
        have hmono : AntitoneOn h_aux (Icc (-τ_q) 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc (-τ_q) 0)
            (fun s _ => (hd_aux s).continuousAt.continuousWithinAt)
            (fun s _ => (hd_aux s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hd_aux s).deriv]
              have := hgt_cq b hb_m _ (hball_on s ⟨hs.1.le, by linarith [hs.2]⟩)
              linarith)
        have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        dsimp [h_aux] at hle
        linarith
      have hcq_tau : c_q * τ_q = 2 * r_q := by dsimp [τ_q]; field_simp [hcq_pos.ne']
      have hg_neg : g (-τ_q) ≤ 0 := by linarith [(abs_lt.mp hg0_abs).2]
      have hg_pos : 0 ≤ g τ_q := by linarith [(abs_lt.mp hg0_abs).1]
      have hg_cont : ContinuousOn g (Icc (-τ_q) τ_q) :=
        fun s _ => (hgd s).continuousAt.continuousWithinAt
      obtain ⟨s_star, hs_star, hgs0⟩ :=
        intermediate_value_Icc (by linarith : -τ_q ≤ τ_q) hg_cont ⟨hg_neg, hg_pos⟩
      let x_star : Point := γ (t₀ + s_star)
      have hx_dist_sin : dist x_star q < Real.sin r_u := by
        have hd1 : dist x_star (γ t₀) ≤ M_glob * τ_q := by
          have := hγ_lip (t₀ + s_star) t₀
          have hsub : t₀ + s_star - t₀ = s_star := by ring
          rw [hsub] at this
          exact le_trans this (mul_le_mul_of_nonneg_left (abs_le.mpr hs_star) hM_glob_pos.le)
        exact lt_trans (lt_of_le_of_lt (dist_triangle _ (γ t₀) _) (add_lt_add_of_le_of_lt hd1 ht₀_b)) hexcur
      have hsin_le_q : Real.sin r_u ≤ 1 / 4 := by
        have := @Real.abs_sin_le_abs r_u
        rw [abs_of_pos hsin_ru_pos, abs_of_pos hru_pos] at this
        linarith
      have hqx_pos : 0 < ⟪q, x_star⟫ := by
        have hdiff_q : |⟪q, x_star - q⟫| ≤ dist x_star q := by
          calc |⟪q, x_star - q⟫|
            _ ≤ ‖q‖ * ‖x_star - q‖ := abs_real_inner_le_norm _ _
            _ = dist x_star q := by rw [hq_norm, one_mul, dist_eq_norm]
        have hsub : ⟪q, x_star - q⟫ = ⟪q, x_star⟫ - 1 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, hq_norm, one_pow]
        rw [hsub] at hdiff_q
        linarith [(abs_le.mp hdiff_q).1]
      have heu_lt : |⟪e_u, x_star⟫| < Real.sin r_u := by
        have hqu : ⟪e_u, q⟫ = 0 := by rw [real_inner_comm]; exact hf_q.orth₀₂
        have heq : ⟪e_u, x_star⟫ = ⟪e_u, x_star - q⟫ := by simp [inner_sub_right, hqu]
        rw [heq]
        calc |⟪e_u, x_star - q⟫|
          _ ≤ ‖e_u‖ * ‖x_star - q‖ := abs_real_inner_le_norm _ _
          _ = dist x_star q := by rw [hf_q.norm₂, one_mul, dist_eq_norm]
          _ < Real.sin r_u := hx_dist_sin
      let u_star : ℝ := Real.arcsin ⟪e_u, x_star⟫
      have hu_star_mem : u_star ∈ Icc (-r_u) r_u := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have heu_le1 : ⟪e_u, x_star⟫ ≤ 1 :=
          le_of_lt (lt_of_lt_of_le (abs_lt.mp heu_lt).2 (Real.sin_le_one r_u))
        have heu_ge1 : -1 ≤ ⟪e_u, x_star⟫ :=
          le_of_lt (lt_of_le_of_lt (by linarith [Real.sin_le_one r_u]) (abs_lt.mp heu_lt).1)
        have hl : -r_u < u_star := by
          rw [← Real.arcsin_sin (x := -r_u) (by linarith) (by linarith), Real.sin_neg]
          exact Real.arcsin_lt_arcsin (by linarith [Real.sin_le_one r_u]) (abs_lt.mp heu_lt).1 heu_le1
        have hr : u_star < r_u := by
          rw [← Real.arcsin_sin (x := r_u) (by linarith) (by linarith)]
          exact Real.arcsin_lt_arcsin heu_ge1 (abs_lt.mp heu_lt).2 (Real.sin_le_one r_u)
        exact ⟨hl.le, hr.le⟩
      exact ⟨s_star, hs_star, u_star, hu_star_mem,
        gcSection_of_orthog hf_q (hγ_sp (t₀ + s_star)).1 hgs0 hqx_pos⟩
    · intro h0_b t ht_ioo heq_t0
      let g : ℝ → ℝ := fun s => ⟪e_v, γ s - γ 0⟫
      have hgd : ∀ s, HasDerivAt g ⟪e_v, F.field (b, γ s)⟫ s := fun s =>
        (((hasDerivAt_const s e_v).inner ℝ ((hγ_sp s).2.sub_const (γ 0)))).congr_deriv (by simp)
      have h_anti : StrictMonoOn g (Icc 0 t) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s _ => (hgd s).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hgd s).deriv]
        have hd_s : dist (γ s) q < 4 * r_u := by
          have hd1 : dist (γ s) (γ 0) ≤ M_glob * s := by
            simpa [abs_of_pos hs.1] using hγ_lip s 0
          have hs_le : M_glob * s < r_u := by
            have : s < r_u / M_glob := lt_trans hs.2 ht_ioo.2
            rw [mul_comm]
            exact (lt_div_iff₀ hM_glob_pos).mp this
          have hrq_lt : r_q ≤ r_u / 4 := min_le_left _ _
          have h0_dist : dist (γ 0) q < r_q := h0_b
          exact lt_of_le_of_lt (dist_triangle (γ s) (γ 0) q) (by linarith)
        exact lt_trans hcq_pos (hgt_cq b hb_m (γ s) hd_s)
      have hlt_g : g 0 < g t := h_anti ⟨le_rfl, ht_ioo.1.le⟩ ⟨ht_ioo.1.le, le_rfl⟩ ht_ioo.1
      simp [g, heq_t0] at hlt_g
  classical
  choose e_v_fn e_u_fn r_b_fn r_u_fn r_q_fn τ_q_fn τ_lo_fn hframe_fn
    hrb_pos_fn hrb_le_fn hru_pos_fn hru_le_fn hrq_pos_fn hτq_pos_fn hτlo_pos_fn
    htrans_fn hbox_fn using hlocal_q
  obtain ⟨J_raw, hJ_raw⟩ := K.isCompact.elim_finite_subcover
    (fun q : (K : Set Point) => ball (q : Point) (r_q_fn q))
    (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrq_pos_fn ⟨x, hx⟩)⟩)
  obtain ⟨q_def, hq_def⟩ := K.nonempty
  let J : Finset (K : Set Point) := insert ⟨q_def, hq_def⟩ J_raw
  have hJ_ne : J.Nonempty := ⟨⟨q_def, hq_def⟩, Finset.mem_insert_self _ _⟩
  have hK_cover : (K : Set Point) ⊆ ⋃ q ∈ J, ball (q : Point) (r_q_fn q) := fun x hx => by
    obtain ⟨q, hqJ, hxq⟩ := mem_iUnion₂.mp (hJ_raw hx)
    exact mem_iUnion₂.mpr ⟨q, Finset.mem_insert_of_mem hqJ, hxq⟩
  have hopen_cover : IsOpen (⋃ q ∈ J, ball (q : Point) (r_q_fn q)) :=
    isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨δ_K, hδ_K_pos, hth_K⟩ := K.isCompact.exists_thickening_subset_open hopen_cover hK_cover
  let δ_b : ℝ := J.inf' hJ_ne r_b_fn
  have hδ_b_pos : 0 < δ_b := (Finset.lt_inf'_iff hJ_ne).mpr fun q _ => hrb_pos_fn q
  have hδ_b_le : δ_b ≤ r₀ := le_trans (J.inf'_le r_b_fn (Finset.mem_insert_self _ _)) (hrb_le_fn _)
  let T_lo : ℝ := J.inf' hJ_ne τ_lo_fn
  let τ_max : ℝ := J.sup' hJ_ne τ_q_fn + 1
  have hτ_max_pos : 0 < τ_max := by
    have := J.le_sup' τ_q_fn (Finset.mem_insert_self _ _)
    dsimp [τ_max]; linarith [hτq_pos_fn ⟨q_def, hq_def⟩]
  let Δ_step : ℝ := 2 * τ_max + 1
  let T_hi : ℝ := ((J.card + 1 : ℕ) : ℝ) * Δ_step
  -- Uniform minimal period bounds T_lo ≤ T_min ≤ T_hi
  have hperiod_bounds : ∀ (b : Parameters n) (D : Set Point),
      b ∈ ball a δ_b → D ⊆ Metric.thickening δ_K (K : Set Point) →
      ∀ (γ : ℝ → Point) (T_min : ℝ),
        0 < T_min → Function.Periodic γ T_min → InjOn γ (Ico 0 T_min) →
        D = range γ →
        (∀ t, γ t = shellFlow a r₀ hr₀ F (b, γ 0, t)) →
        (∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) →
        IsPeriodicOrbit (fun x => F.field (b, x)) D →
        T_lo ≤ T_min ∧ T_min ≤ T_hi := by
    intro b D hb_ball hD_sub γ T_min hT_min hper hinj hD_eq hγ_fl hγ_sp hD_per
    have hb_cl : b ∈ closedBall a (3 * r₀ / 2) :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hb_ball (by linarith)))
    refine ⟨?_, ?_⟩
    · have h0_D : γ 0 ∈ D := hD_eq.symm ▸ mem_range_self 0
      obtain ⟨q, hqJ, h0_q⟩ := mem_iUnion₂.mp (hth_K (hD_sub h0_D))
      have hb_q : b ∈ ball a (r_b_fn q) := lt_of_lt_of_le hb_ball (J.inf'_le r_b_fn hqJ)
      by_contra hlt_lo
      have ht_lt : T_min < τ_lo_fn q := lt_of_lt_of_le (not_le.mp hlt_lo) (J.inf'_le τ_lo_fn hqJ)
      have hne := (hbox_fn q b hb_q γ hγ_fl hγ_sp).2 h0_q T_min ⟨hT_min, ht_lt⟩
      exact hne (by simpa using hper 0)
    · by_contra hgt_hi
      have hT_gt : T_hi < T_min := not_le.mp hgt_hi
      let t_pt : Fin (J.card + 1) → ℝ := fun m => (m : ℝ) * Δ_step + τ_max
      have hmem_cover : ∀ m : Fin (J.card + 1), ∃ q : J, γ (t_pt m) ∈ ball (q.1 : Point) (r_q_fn q.1) := by
        intro m
        have hD_m : γ (t_pt m) ∈ D := hD_eq.symm ▸ mem_range_self _
        obtain ⟨q, hqJ, hmq⟩ := mem_iUnion₂.mp (hth_K (hD_sub hD_m))
        exact ⟨⟨q, hqJ⟩, hmq⟩
      choose idx hidx using hmem_cover
      have hcard_lt : Fintype.card J < Fintype.card (Fin (J.card + 1)) := by simp
      obtain ⟨m₁, m₂, hne_m, heq_idx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard_lt
      have hwlog : ∀ a_m b_m : Fin (J.card + 1), a_m < b_m → idx a_m = idx b_m → False := by
        intro a_m b_m hab_m hidx_eq
        let q := (idx a_m).1
        have hqJ : q ∈ J := (idx a_m).2
        have hb_q : b ∈ ball a (r_b_fn q) := lt_of_lt_of_le hb_ball (J.inf'_le r_b_fn hqJ)
        have h1_ball : γ (t_pt a_m) ∈ ball (q : Point) (r_q_fn q) := hidx a_m
        have h2_ball : γ (t_pt b_m) ∈ ball (q : Point) (r_q_fn q) := by
          have := hidx b_m
          rwa [← hidx_eq] at this
        obtain ⟨s₁, hs₁, u₁, hu₁, hsec₁⟩ := (hbox_fn q b hb_q γ hγ_fl hγ_sp).1 (t_pt a_m) h1_ball
        obtain ⟨s₂, hs₂, u₂, hu₂, hsec₂⟩ := (hbox_fn q b hb_q γ hγ_fl hγ_sp).1 (t_pt b_m) h2_ball
        have hτ_le : τ_q_fn q < τ_max := by
          have := J.le_sup' τ_q_fn hqJ
          dsimp [τ_max]; linarith
        have ht1_ge : 0 ≤ t_pt a_m + s₁ := by
          dsimp [t_pt]
          have : 0 ≤ (a_m : ℝ) * Δ_step := by positivity
          linarith [hs₁.1]
        have ht1_lt_t2 : t_pt a_m + s₁ < t_pt b_m + s₂ := by
          have hm_le : (a_m : ℝ) + 1 ≤ (b_m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab_m
          have hstep : Δ_step ≤ ((b_m : ℝ) - (a_m : ℝ)) * Δ_step := by
            have hd_pos : 0 < Δ_step := by dsimp [Δ_step]; positivity
            nlinarith
          dsimp [t_pt, Δ_step] at hstep ⊢
          linarith [hs₁.2, hs₂.1]
        have ht2_lt_T : t_pt b_m + s₂ < T_min := by
          have hbm_le : ((b_m : ℕ) : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp b_m.isLt
          have hmul_le : ((b_m : ℕ) : ℝ) * Δ_step ≤ (J.card : ℝ) * Δ_step :=
            mul_le_mul_of_nonneg_right hbm_le (by dsimp [Δ_step]; positivity)
          dsimp [t_pt, T_hi, Δ_step] at hT_gt hmul_le ⊢
          push_cast at hT_gt
          linarith [hs₂.2]
        have htrans_sec : ∀ u ∈ Icc (-2 * r_u_fn q) (2 * r_u_fn q),
            0 < ⟪e_v_fn q, F.field (b, gcSection (q : Point) (e_u_fn q) u)⟫ := by
          intro u hu_m
          refine htrans_fn q b hb_q _ ?_
          rw [Metric.mem_ball, dist_eq_norm]
          have hu_abs : |u| ≤ 2 * r_u_fn q := abs_le.mpr ⟨by linarith [hu_m.1], by linarith [hu_m.2]⟩
          have hnorm_sq : ‖gcSection (q : Point) (e_u_fn q) u - (q : Point)‖ ^ 2 ≤ u ^ 2 := by
            have hsec_p := gcSection_props (hframe_fn q) u
            rw [← real_inner_self_eq_norm_sq]
            have hcomm : ⟪gcSection (q : Point) (e_u_fn q) u, (q : Point)⟫ = Real.cos u := by
              rw [real_inner_comm]; exact hsec_p.2.2.2.2.2.1
            simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
              hsec_p.1, (hframe_fn q).norm₀, hsec_p.2.2.2.2.2.1, hcomm]
            have hhalf : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
              have := Real.cos_two_mul (u / 2)
              have h2 : 2 * (u / 2) = u := by ring
              rw [h2] at this
              linarith [Real.cos_sq_add_sin_sq (u / 2)]
            have hs_half : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
            have hs_sq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
              rw [← sq_abs, ← sq_abs (u / 2)]
              exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (u / 2))]) hs_half
            nlinarith
          have hle_u : ‖gcSection (q : Point) (e_u_fn q) u - (q : Point)‖ ≤ |u| := by
            rw [← sq_abs u] at hnorm_sq
            nlinarith [norm_nonneg (gcSection (q : Point) (e_u_fn q) u - (q : Point)), abs_nonneg u]
          linarith [hru_pos_fn q]
        have hu_eq := single_hit_section hr₀ hballU F hb_cl (hframe_fn q)
          (hru_pos_fn q) (hru_le_fn q) htrans_sec hD_per u₁ hu₁ u₂ hu₂
          (hD_eq.symm ▸ ⟨t_pt a_m + s₁, hsec₁⟩) (hD_eq.symm ▸ ⟨t_pt b_m + s₂, hsec₂⟩)
        have hγ_eq : γ (t_pt a_m + s₁) = γ (t_pt b_m + s₂) := by rw [hsec₁, hsec₂, hu_eq]
        have hinj_eq := hinj ⟨ht1_ge, lt_trans ht1_lt_t2 ht2_lt_T⟩
          ⟨le_trans ht1_ge ht1_lt_t2.le, ht2_lt_T⟩ hγ_eq
        linarith
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact hwlog m₁ m₂ hlt heq_idx
      · exact hwlog m₂ m₁ hgt heq_idx.symm
  -- Choose i sufficiently large so p i falls in the flow-box neighborhood and T_hi ≤ i
  let δ : ℝ := min δ_b δ_K
  have hδ_pos : 0 < δ := lt_min hδ_b_pos hδ_K_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hp_lim.eventually (Metric.ball_mem_nhds (a, K) hδ_pos))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge T_hi
  let i : ℕ := max N₀ N₁
  have hi_ball : p i ∈ ball (a, K) δ := hN₀ i (le_max_left N₀ N₁)
  have hT_hi_le : T_hi ≤ (i : ℝ) :=
    le_trans hN₁ (Nat.cast_le.mpr (le_max_right N₀ N₁))
  have hb_ball : (p i).1 ∈ ball a δ_b := by
    have hd : dist (p i).1 a < δ :=
      lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hi_ball)
    exact Metric.mem_ball.mpr (lt_of_lt_of_le hd (min_le_left _ _))
  have hb_cl : (p i).1 ∈ closedBall a (3 * r₀ / 2) :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hb_ball) (by linarith)))
  have hD_dist : dist (p i).2 K < δ_K := by
    have hd : dist (p i).2 K < δ :=
      lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hi_ball)
    exact lt_of_lt_of_le hd (min_le_right _ _)
  have hD_sub : ((p i).2 : Set Point) ⊆ Metric.thickening δ_K (K : Set Point) :=
    (nonemptyCompacts_dist_lt_imp hD_dist).1
  obtain ⟨γ, T_min, hT_min_pos, hper, hinj, hrange, _, hfl, hsp⟩ :=
    exists_minimal_period hr₀ hballU F hb_cl (hp_cyc i).1
  have hbds := hperiod_bounds (p i).1 ((p i).2 : Set Point) hb_ball hD_sub
    γ T_min hT_min_pos hper hinj hrange hfl hsp (hp_cyc i).1
  have hnonconst : ∃ s t, γ s ≠ γ t := by
    refine ⟨0, T_min / 2, fun heq => ?_⟩
    have h0_mem : (0 : ℝ) ∈ Ico 0 T_min := ⟨le_rfl, hT_min_pos⟩
    have hhalf_mem : T_min / 2 ∈ Ico 0 T_min := ⟨(half_pos hT_min_pos).le, half_lt_self hT_min_pos⟩
    have heq_t := hinj h0_mem hhalf_mem heq
    linarith
  exact ⟨i, γ, T_min, hT_min_pos, le_trans hbds.2 hT_hi_le, hper, hnonconst, hrange, hsp⟩

end
end WP_HA_R1_H1_R2_H1

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R2.H1 := by
  intro n U hU F a ha K hK hreg p hlim _ hpcyc
  exact WP_HA_R1_H1_R2_H1.exists_period_le_index_of_tendsto hU F ha K hK hreg hlim hpcyc
