import OMAStatements.S_mo_348543

namespace OMA.P_mo_348543

open OMA.S_mo_348543 BoundedContinuousFunction Filter

/-!
# Proof of mo-348543: Onto-Resolvent vs. Dense-Range Resolvent

We prove all five parts of `OMA.S_mo_348543.main` with zero extra imports.
-/

private lemma shiftOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) (x : T.dom) :
    shiftOp T lam x = T.toFun x - lam • (x : X) := rfl

private lemma shiftOp_zero_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (x : T.dom) :
    shiftOp T 0 x = T.toFun x := by
  simp [shiftOp]

/-! ## Part 1: Inclusion rho(T) <= rho_d(T) -/

private lemma part1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) (h : InResolventSet T lam) :
    InDResolventSet T lam := by
  rcases h with ⟨hinj, hsurj, hbd⟩
  refine ⟨hinj, ?_, hbd⟩
  rw [hsurj.range_eq]
  exact dense_univ

/-! ## Part 2: Non-empty onto-resolvent implies closed graph -/

private lemma part2 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (h : ∃ lam : ℂ, InResolventSet T lam) :
    IsClosedOp T := by
  rcases h with ⟨lam, _, hsurj, C, hC0, hC⟩
  apply IsSeqClosed.isClosed
  intro u p hu hlim
  have h1 : Tendsto (fun n => (u n).1) atTop (nhds p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hlim
  rcases hsurj (p.2 - lam • p.1) with ⟨w, hw⟩
  have hdiff : Tendsto (fun n => ((u n).2 - lam • (u n).1) - (p.2 - lam • p.1))
      atTop (nhds 0) := by
    have hsub : Tendsto (fun n => ((u n).2 - lam • (u n).1) - (p.2 - lam • p.1))
        atTop (nhds ((p.2 - lam • p.1) - (p.2 - lam • p.1))) :=
      (h2.sub (h1.const_smul lam)).sub tendsto_const_nhds
    simpa only [sub_self] using hsub
  have hnorm_zero : Tendsto (fun n => ‖((u n).2 - lam • (u n).1) - (p.2 - lam • p.1)‖)
      atTop (nhds 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hbound : ∀ n, ‖(u n).1 - (w : X)‖ ≤
      C * ‖((u n).2 - lam • (u n).1) - (p.2 - lam • p.1)‖ := by
    intro n
    rcases hu n with ⟨hn, hTn⟩
    let xn : T.dom := ⟨(u n).1, hn⟩
    have hle := hC (xn - w)
    have hshift : shiftOp T lam (xn - w) = ((u n).2 - lam • (u n).1) - (p.2 - lam • p.1) := by
      rw [map_sub, shiftOp_apply, hw]
      simp [xn, hTn]
    rw [hshift] at hle
    exact hle
  have hto_w : Tendsto (fun n => (u n).1) atTop (nhds (w : X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
    have hmul : Tendsto (fun n => C * ‖((u n).2 - lam • (u n).1) - (p.2 - lam • p.1)‖)
        atTop (nhds (C * 0)) := hnorm_zero.const_mul C
    simpa only [mul_zero] using hmul
  have hp1 : p.1 = (w : X) := tendsto_nhds_unique h1 hto_w
  refine ⟨hp1 ▸ w.2, ?_⟩
  have hEq : (⟨p.1, hp1 ▸ w.2⟩ : T.dom) = w := Subtype.ext hp1
  rw [hEq]
  have hw' : T.toFun w - lam • (w : X) = p.2 - lam • p.1 := hw
  rw [← hp1] at hw'
  exact sub_left_inj.mp hw'

/-! ## Part 3: Equivalence for closed (and bounded globally-defined) operators on Banach spaces -/

private lemma part3a {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : LinearOp X) (hclosed : IsClosedOp T) (lam : ℂ) :
    InResolventSet T lam ↔ InDResolventSet T lam := by
  constructor
  · exact part1 T lam
  · rintro ⟨hinj, hdense, C, hC0, hC⟩
    refine ⟨hinj, ?_, C, hC0, hC⟩
    intro y
    have hex : ∀ n : ℕ, ∃ x : T.dom, dist (shiftOp T lam x) y < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases Metric.mem_closure_iff.mp (hdense y) (1 / ((n : ℝ) + 1)) hpos with
        ⟨z, ⟨x, rfl⟩, hdist⟩
      rw [dist_comm] at hdist
      exact ⟨x, hdist⟩
    choose xn hxn using hex
    have hshift_lim : Tendsto (fun n => shiftOp T lam (xn n)) atTop (nhds y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => lt_trans (hxn n) (lt_of_le_of_lt ?_ hN)⟩
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact one_div_le_one_div_of_le (by positivity) hle
    have hshift_cauchy : CauchySeq (fun n => shiftOp T lam (xn n)) := hshift_lim.cauchySeq
    have hx_cauchy : CauchySeq (fun n => (xn n : X)) := by
      rw [Metric.cauchySeq_iff] at hshift_cauchy ⊢
      intro ε hε
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      obtain ⟨N, hN⟩ := hshift_cauchy (ε / (C + 1)) (div_pos hε hC1)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist : dist (shiftOp T lam (xn m)) (shiftOp T lam (xn n)) < ε / (C + 1) :=
        hN m hm n hn
      have hle : dist (xn m : X) (xn n : X) ≤
          C * dist (shiftOp T lam (xn m)) (shiftOp T lam (xn n)) := by
        rw [dist_eq_norm, dist_eq_norm]
        have := hC (xn m - xn n)
        simpa [map_sub] using this
      have hlt : C * dist (shiftOp T lam (xn m)) (shiftOp T lam (xn n)) < ε := by
        calc
          C * dist (shiftOp T lam (xn m)) (shiftOp T lam (xn n))
              ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) hC0
          _ < (C + 1) * (ε / (C + 1)) := by
              have hdiv_pos : 0 < ε / (C + 1) := div_pos hε hC1
              nlinarith
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hC1)
      exact lt_of_le_of_lt hle hlt
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hT_lim : Tendsto (fun n => T.toFun (xn n)) atTop (nhds (y + lam • x)) := by
      have hsum : Tendsto (fun n => shiftOp T lam (xn n) + lam • (xn n : X))
          atTop (nhds (y + lam • x)) :=
        hshift_lim.add (hx_lim.const_smul lam)
      refine hsum.congr fun n => ?_
      rw [shiftOp_apply, sub_add_cancel]
    have hpair_lim : Tendsto (fun n => ((xn n : X), T.toFun (xn n)))
        atTop (nhds (x, y + lam • x)) :=
      hx_lim.prodMk_nhds hT_lim
    have hmem : (x, y + lam • x) ∈ opGraph T :=
      hclosed.mem_of_tendsto hpair_lim (Eventually.of_forall fun n => ⟨(xn n).2, rfl⟩)
    rcases hmem with ⟨hx_dom, hTx⟩
    refine ⟨⟨x, hx_dom⟩, ?_⟩
    rw [shiftOp_apply, hTx, add_sub_cancel_right]

private lemma isClosedOp_of_dom_top_bounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (hdom : T.dom = ⊤)
    (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) :
    IsClosedOp T := by
  rcases hbd with ⟨M, hM0, hM⟩
  apply IsSeqClosed.isClosed
  intro u p hu hlim
  have h1 : Tendsto (fun n => (u n).1) atTop (nhds p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have hp1_dom : p.1 ∈ T.dom := by rw [hdom]; exact Submodule.mem_top
  have hbound : ∀ n, ‖(u n).2 - T.toFun ⟨p.1, hp1_dom⟩‖ ≤ M * ‖(u n).1 - p.1‖ := by
    intro n
    rcases hu n with ⟨hn, hTn⟩
    rw [← hTn, ← map_sub]
    exact hM (⟨(u n).1, hn⟩ - ⟨p.1, hp1_dom⟩)
  have h2_to_Tp : Tendsto (fun n => (u n).2) atTop (nhds (T.toFun ⟨p.1, hp1_dom⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
    have h1_zero : Tendsto (fun n => ‖(u n).1 - p.1‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h1
    have hmul := h1_zero.const_mul M
    simpa only [mul_zero] using hmul
  exact ⟨hp1_dom, tendsto_nhds_unique h2_to_Tp h2⟩

private lemma part3b {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : LinearOp X) (hdom : T.dom = ⊤)
    (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) :
    IsClosedOp T ∧ ∀ lam : ℂ, InResolventSet T lam ↔ InDResolventSet T lam := by
  have hcl := isClosedOp_of_dom_top_bounded T hdom hbd
  exact ⟨hcl, part3a T hcl⟩

/-! ## Part 4: Separation on the Banach space c_0(N, C) (Examples 1 and 2) -/

private lemma isClosed_c0Space : IsClosed (c0Space : Set (ℕ →ᵇ ℂ)) := by
  apply IsSeqClosed.isClosed
  intro u f hu hlim
  change Tendsto f atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) hε2
  have huk : Tendsto (u k) atTop (nhds 0) := hu k
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp huk) (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have h1 : ‖f n - u k n‖ ≤ ‖f - u k‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (f - u k) n
  have h2 : ‖f - u k‖ < ε / 2 := by
    have := hk k (le_refl k)
    rwa [dist_comm, dist_eq_norm] at this
  have h3 : ‖u k n‖ < ε / 2 := by
    have := hN n hn
    rwa [dist_zero_right] at this
  calc
    ‖f n‖ = ‖(f n - u k n) + u k n‖ := by ring_nf
    _ ≤ ‖f n - u k n‖ + ‖u k n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) h3
    _ = ε := add_halves ε

private lemma completeSpace_c0Space : CompleteSpace c0Space :=
  isClosed_c0Space.completeSpace_coe

private noncomputable def truncC0 (f : c0Space) (N : ℕ) : c0Space :=
  ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun n : ℕ => if n < N then (f : ℕ →ᵇ ℂ) n else 0, continuous_of_discreteTopology⟩
      (2 * ‖(f : ℕ →ᵇ ℂ)‖)
      (fun m n => by
        have hbd : ∀ k : ℕ, ‖(if k < N then (f : ℕ →ᵇ ℂ) k else 0)‖ ≤ ‖(f : ℕ →ᵇ ℂ)‖ := by
          intro k
          split_ifs
          · exact BoundedContinuousFunction.norm_coe_le_norm (f : ℕ →ᵇ ℂ) k
          · simp
        calc
          dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖(f : ℕ →ᵇ ℂ)‖ + ‖(f : ℕ →ᵇ ℂ)‖ := add_le_add (hbd m) (hbd n)
          _ = 2 * ‖(f : ℕ →ᵇ ℂ)‖ := by ring),
   by
     refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
     change (if n < N then (f : ℕ →ᵇ ℂ) n else 0) = 0
     rw [if_neg (Nat.not_lt.mpr hn)]⟩

private lemma truncC0_mem_c00 (f : c0Space) (N : ℕ) : truncC0 f N ∈ c00Submodule := by
  refine ⟨N, fun n hn => ?_⟩
  change (if n < N then (f : ℕ →ᵇ ℂ) n else 0) = 0
  rw [if_neg (Nat.not_lt.mpr hn)]

private lemma tendsto_truncC0 (f : c0Space) :
    Tendsto (fun N => truncC0 f N) atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf : Tendsto (f : ℕ →ᵇ ℂ) atTop (nhds 0) := f.2
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hf) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(truncC0 f N : ℕ →ᵇ ℂ) - (f : ℕ →ᵇ ℂ)‖ ≤ ε / 2 := by
    rw [BoundedContinuousFunction.norm_le (le_of_lt (half_pos hε))]
    intro n
    change ‖(if n < N then (f : ℕ →ᵇ ℂ) n else 0) - (f : ℕ →ᵇ ℂ) n‖ ≤ ε / 2
    by_cases hlt : n < N
    · rw [if_pos hlt, sub_self, norm_zero]
      exact le_of_lt (half_pos hε)
    · rw [if_neg hlt, zero_sub, norm_neg]
      have hn : N₀ ≤ n := le_trans hN (Nat.not_lt.mp hlt)
      have := hN₀ n hn
      rw [dist_zero_right] at this
      exact le_of_lt this
  have hnorm : ‖truncC0 f N - f‖ = ‖(truncC0 f N : ℕ →ᵇ ℂ) - (f : ℕ →ᵇ ℂ)‖ := rfl
  rw [hnorm]
  linarith

private lemma dense_c00Submodule : Dense (c00Submodule : Set c0Space) := by
  intro f
  exact mem_closure_of_tendsto (tendsto_truncC0 f)
    (Eventually.of_forall fun N => truncC0_mem_c00 f N)

private lemma ex2Vec_not_mem_c00 : ex2Vec ∉ c00Submodule := by
  rintro ⟨N, hN⟩
  have h0 : (ex2Vec : ℕ →ᵇ ℂ) N = 0 := hN N (le_refl N)
  change Complex.ofReal ((1 / 2 : ℝ) ^ N) = 0 at h0
  rw [Complex.ofReal_eq_zero] at h0
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma ex1Op_props :
    InDResolventSet ex1Op 0 ∧ ¬ InResolventSet ex1Op 0 ∧
    ¬ IsClosedOp ex1Op ∧ IsClosableOp ex1Op := by
  have hd : InDResolventSet ex1Op 0 := by
    refine ⟨?_, ?_, 1, zero_le_one, ?_⟩
    · intro x y hxy
      rw [shiftOp_zero_apply, shiftOp_zero_apply] at hxy
      exact Subtype.ext hxy
    · have hrange : Set.range (shiftOp ex1Op 0) = (c00Submodule : Set c0Space) := by
        ext f
        constructor
        · rintro ⟨x, rfl⟩
          rw [shiftOp_zero_apply]
          exact x.2
        · intro hf
          exact ⟨⟨f, hf⟩, by rw [shiftOp_zero_apply]; rfl⟩
      rw [hrange]
      exact dense_c00Submodule
    · intro x
      rw [shiftOp_zero_apply, one_mul]
      exact le_refl _
  have hnot_res : ¬ InResolventSet ex1Op 0 := by
    rintro ⟨_, hsurj, _⟩
    rcases hsurj ex2Vec with ⟨x, hx⟩
    rw [shiftOp_zero_apply] at hx
    exact ex2Vec_not_mem_c00 (hx ▸ x.2)
  have hnot_closed : ¬ IsClosedOp ex1Op := by
    intro hcl
    have : CompleteSpace c0Space := completeSpace_c0Space
    exact hnot_res ((part3a ex1Op hcl 0).mpr hd)
  have hclosable : IsClosableOp ex1Op := by
    intro y hy
    have hsub : opGraph ex1Op ⊆ {p : c0Space × c0Space | p.1 = p.2} := by
      rintro ⟨a, b⟩ ⟨ha, hab⟩
      exact hab
    have hcl_eq : IsClosed {p : c0Space × c0Space | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd
    have hmem : ((0 : c0Space), y) ∈ {p : c0Space × c0Space | p.1 = p.2} :=
      closure_minimal hsub hcl_eq hy
    exact hmem.symm
  exact ⟨hd, hnot_res, hnot_closed, hclosable⟩

private lemma norm_ex2Vec_le_one : ‖(ex2Vec : ℕ →ᵇ ℂ)‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro n
  change ‖Complex.ofReal ((1 / 2 : ℝ) ^ n)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma norm_ex2R_le (g : c0Space) : ‖ex2R g‖ ≤ 2 * ‖g‖ := by
  have h1 : ‖((g : ℕ →ᵇ ℂ) 0)‖ ≤ ‖g‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (g : ℕ →ᵇ ℂ) 0
  have h2 : ‖ex2Vec‖ ≤ 1 := norm_ex2Vec_le_one
  have hsub : ex2R g = g - ((g : ℕ →ᵇ ℂ) 0) • ex2Vec := rfl
  rw [hsub]
  calc
    ‖g - ((g : ℕ →ᵇ ℂ) 0) • ex2Vec‖
        ≤ ‖g‖ + ‖((g : ℕ →ᵇ ℂ) 0) • ex2Vec‖ := norm_sub_le _ _
    _ = ‖g‖ + ‖((g : ℕ →ᵇ ℂ) 0)‖ * ‖ex2Vec‖ := by rw [norm_smul]
    _ ≤ ‖g‖ + ‖g‖ * 1 := by
        have hnn : 0 ≤ ‖((g : ℕ →ᵇ ℂ) 0)‖ := norm_nonneg _
        have hgnn : 0 ≤ ‖g‖ := norm_nonneg _
        nlinarith
    _ = 2 * ‖g‖ := by ring

private lemma ex2R_inj_on_c00 {g : c0Space} (hg : g ∈ c00Submodule) (hker : ex2R g = 0) :
    g = 0 := by
  rcases hg with ⟨N, hN⟩
  have hg0 : (g : ℕ →ᵇ ℂ) 0 = 0 := by
    have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) N) hker
    change (g : ℕ →ᵇ ℂ) N - (g : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ N) = 0 at hval
    rw [hN N (le_refl N), zero_sub, neg_eq_zero] at hval
    have hpow : Complex.ofReal ((1 / 2 : ℝ) ^ N) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    exact (mul_eq_zero.mp hval).resolve_right hpow
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro n
  have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) n) hker
  change (g : ℕ →ᵇ ℂ) n - (g : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ n) = 0 at hval
  rw [hg0, zero_mul, sub_zero] at hval
  exact hval

private lemma ex2Op_apply_ex2R {g : c0Space} (hg : g ∈ c00Submodule) :
    ex2Op.toFun ⟨ex2R g, ⟨g, hg, rfl⟩⟩ = g := by
  have hspec := Classical.choose_spec (⟨g, hg, rfl⟩ : ex2R g ∈ Submodule.map ex2R c00Submodule)
  have hmem : Classical.choose (⟨g, hg, rfl⟩ : ex2R g ∈ Submodule.map ex2R c00Submodule) - g ∈
      c00Submodule :=
    c00Submodule.sub_mem hspec.1 hg
  have hker : ex2R (Classical.choose (⟨g, hg, rfl⟩ : ex2R g ∈ Submodule.map ex2R c00Submodule) - g) = 0 := by
    rw [map_sub, hspec.2, sub_self]
  exact sub_eq_zero.mp (ex2R_inj_on_c00 hmem hker)

private lemma ex2R_ex2Vec : ex2R ex2Vec = 0 := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro n
  change Complex.ofReal ((1 / 2 : ℝ) ^ n) -
    Complex.ofReal ((1 / 2 : ℝ) ^ 0) * Complex.ofReal ((1 / 2 : ℝ) ^ n) = 0
  simp

private lemma ex2Vec_ne_zero : ex2Vec ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) 0) h
  change Complex.ofReal ((1 / 2 : ℝ) ^ 0) = 0 at h0
  simp at h0

private lemma ex2Op_props :
    InDResolventSet ex2Op 0 ∧ (∀ lam : ℂ, ¬ InResolventSet ex2Op lam) ∧
    ¬ IsClosedOp ex2Op ∧ ¬ IsClosableOp ex2Op := by
  have hd : InDResolventSet ex2Op 0 := by
    refine ⟨?_, ?_, 2, by norm_num, ?_⟩
    · intro x y hxy
      rw [shiftOp_zero_apply, shiftOp_zero_apply] at hxy
      have hx := (Classical.choose_spec x.2).2
      have hy := (Classical.choose_spec y.2).2
      apply Subtype.ext
      rw [← hx, ← hy]
      exact congrArg ex2R hxy
    · have hsub : (c00Submodule : Set c0Space) ⊆ Set.range (shiftOp ex2Op 0) := by
        intro g hg
        refine ⟨⟨ex2R g, ⟨g, hg, rfl⟩⟩, ?_⟩
        rw [shiftOp_zero_apply]
        exact ex2Op_apply_ex2R hg
      exact dense_c00Submodule.mono hsub
    · intro x
      rw [shiftOp_zero_apply]
      have hx := (Classical.choose_spec x.2).2
      have hle := norm_ex2R_le (Classical.choose x.2)
      rw [hx] at hle
      exact hle
  have hmem_cl : ((0 : c0Space), ex2Vec) ∈ closure (opGraph ex2Op) := by
    have htr_lim : Tendsto (fun N => truncC0 ex2Vec N) atTop (nhds ex2Vec) :=
      tendsto_truncC0 ex2Vec
    have hR_lim : Tendsto (fun N => ex2R (truncC0 ex2Vec N)) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun N => 2 * ‖truncC0 ex2Vec N - ex2Vec‖)
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [sub_zero, ← sub_zero (ex2R (truncC0 ex2Vec N)), ← ex2R_ex2Vec, ← map_sub]
        exact norm_ex2R_le (truncC0 ex2Vec N - ex2Vec)
      · have h0 := tendsto_iff_norm_sub_tendsto_zero.mp htr_lim
        simpa only [mul_zero] using h0.const_mul (2 : ℝ)
    have hpair : Tendsto (fun N => (ex2R (truncC0 ex2Vec N), truncC0 ex2Vec N))
        atTop (nhds (0, ex2Vec)) :=
      hR_lim.prodMk_nhds htr_lim
    refine mem_closure_of_tendsto hpair (Eventually.of_forall fun N => ?_)
    have hmemN : truncC0 ex2Vec N ∈ c00Submodule := truncC0_mem_c00 ex2Vec N
    refine ⟨⟨truncC0 ex2Vec N, hmemN, rfl⟩, ex2Op_apply_ex2R hmemN⟩
  have hnot_closable : ¬ IsClosableOp ex2Op := by
    intro hcl
    exact ex2Vec_ne_zero (hcl ex2Vec hmem_cl)
  have hnot_closed : ¬ IsClosedOp ex2Op := by
    intro hcl
    rw [IsClosedOp] at hcl
    have hmem : ((0 : c0Space), ex2Vec) ∈ opGraph ex2Op := by
      rwa [hcl.closure_eq] at hmem_cl
    rcases hmem with ⟨h0, hT0⟩
    have hz : (⟨(0 : c0Space), h0⟩ : ex2Op.dom) = 0 := rfl
    rw [hz, map_zero] at hT0
    exact ex2Vec_ne_zero hT0.symm
  have hno_res : ∀ lam : ℂ, ¬ InResolventSet ex2Op lam := by
    intro lam hlam
    exact hnot_closed (part2 ex2Op ⟨lam, hlam⟩)
  exact ⟨hd, hno_res, hnot_closed, hnot_closable⟩

/-! ## Part 5: Sharpness of completeness (Example 3 on incomplete c_00) -/

private lemma ex3Op_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖ := by
  refine ⟨3 / 2, by norm_num, fun x => ?_⟩
  have hnn : 0 ≤ (3 / 2 : ℝ) * ‖((x : c00Submodule) : c0Space).1‖ := by positivity
  change ‖((ex3Op.toFun x : c00Submodule) : c0Space).1‖ ≤ (3 / 2 : ℝ) * ‖((x : c00Submodule) : c0Space).1‖
  rw [BoundedContinuousFunction.norm_le hnn]
  intro k
  cases k with
  | zero =>
    have h0 := BoundedContinuousFunction.norm_coe_le_norm ((x : c00Submodule) : c0Space).1 0
    have hxnn : 0 ≤ ‖((x : c00Submodule) : c0Space).1‖ := norm_nonneg _
    change ‖((x : c00Submodule) : c0Space).1 0‖ ≤ _
    linarith
  | succ j =>
    have h1 := BoundedContinuousFunction.norm_coe_le_norm ((x : c00Submodule) : c0Space).1 (j + 1)
    have h2 := BoundedContinuousFunction.norm_coe_le_norm ((x : c00Submodule) : c0Space).1 j
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    change ‖((x : c00Submodule) : c0Space).1 (j + 1) -
        (1 / 2 : ℂ) * ((x : c00Submodule) : c0Space).1 j‖ ≤ _
    calc
      ‖((x : c00Submodule) : c0Space).1 (j + 1) -
          (1 / 2 : ℂ) * ((x : c00Submodule) : c0Space).1 j‖
          ≤ ‖((x : c00Submodule) : c0Space).1 (j + 1)‖ +
            ‖(1 / 2 : ℂ) * ((x : c00Submodule) : c0Space).1 j‖ := norm_sub_le _ _
      _ = ‖((x : c00Submodule) : c0Space).1 (j + 1)‖ +
          (1 / 2 : ℝ) * ‖((x : c00Submodule) : c0Space).1 j‖ := by rw [norm_mul, hhalf]
      _ ≤ (3 / 2 : ℝ) * ‖((x : c00Submodule) : c0Space).1‖ := by linarith

private lemma ex3Op_lower_bound (x : ex3Op.dom) :
    ‖(x : c00Submodule)‖ ≤ 2 * ‖shiftOp ex3Op 0 x‖ := by
  rw [shiftOp_zero_apply]
  let f : ℕ →ᵇ ℂ := ((x : c00Submodule) : c0Space).1
  let g : ℕ →ᵇ ℂ := ((ex3Op.toFun x : c00Submodule) : c0Space).1
  change ‖f‖ ≤ 2 * ‖g‖
  have hpt : ∀ n : ℕ, ‖f n‖ ≤ 2 * ‖g‖ := by
    intro n
    induction n with
    | zero =>
      have h0 : g 0 = f 0 := rfl
      have hle := BoundedContinuousFunction.norm_coe_le_norm g 0
      rw [h0] at hle
      have hgnn : 0 ≤ ‖g‖ := norm_nonneg _
      linarith
    | succ k ih =>
      have hrec : g (k + 1) = f (k + 1) - (1 / 2 : ℂ) * f k := rfl
      have hf_eq : f (k + 1) = g (k + 1) + (1 / 2 : ℂ) * f k := by
        rw [hrec]; ring
      have hg_le := BoundedContinuousFunction.norm_coe_le_norm g (k + 1)
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc
        ‖f (k + 1)‖ = ‖g (k + 1) + (1 / 2 : ℂ) * f k‖ := by rw [hf_eq]
        _ ≤ ‖g (k + 1)‖ + ‖(1 / 2 : ℂ) * f k‖ := norm_add_le _ _
        _ = ‖g (k + 1)‖ + (1 / 2 : ℝ) * ‖f k‖ := by rw [norm_mul, hhalf]
        _ ≤ ‖g‖ + (1 / 2 : ℝ) * (2 * ‖g‖) := by linarith
        _ = 2 * ‖g‖ := by ring
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  exact hpt

private noncomputable def basisVec (k : ℕ) : c00Submodule :=
  ⟨⟨BoundedContinuousFunction.mkOfBound
      ⟨fun n : ℕ => if n = k then (1 : ℂ) else 0, continuous_of_discreteTopology⟩ 2
      (fun m n => by
        have hbd : ∀ j : ℕ, ‖(if j = k then (1 : ℂ) else 0)‖ ≤ 1 := by
          intro j; split_ifs <;> simp
        calc
          dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
          _ ≤ 1 + 1 := add_le_add (hbd m) (hbd n)
          _ = 2 := by norm_num),
    by
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_
      change (if n = k then (1 : ℂ) else 0) = 0
      rw [if_neg (by omega)]⟩,
   ⟨k + 1, fun n hn => by
     change (if n = k then (1 : ℂ) else 0) = 0
     rw [if_neg (by omega)]⟩⟩

private noncomputable def approxPre (k N : ℕ) : c00Submodule :=
  ⟨⟨BoundedContinuousFunction.mkOfBound
      ⟨fun n : ℕ => if k ≤ n ∧ n < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (n - k)) else 0,
       continuous_of_discreteTopology⟩ 2
      (fun m n => by
        have hbd : ∀ j : ℕ,
            ‖(if k ≤ j ∧ j < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (j - k)) else 0)‖ ≤ 1 := by
          intro j
          split_ifs
          · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact pow_le_one₀ (by norm_num) (by norm_num)
          · simp
        calc
          dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
          _ ≤ 1 + 1 := add_le_add (hbd m) (hbd n)
          _ = 2 := by norm_num),
    by
      refine tendsto_atTop_of_eventually_const (i₀ := k + N) fun n hn => ?_
      change (if k ≤ n ∧ n < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (n - k)) else 0) = 0
      rw [if_neg (by omega)]⟩,
   ⟨k + N, fun n hn => by
     change (if k ≤ n ∧ n < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (n - k)) else 0) = 0
     rw [if_neg (by omega)]⟩⟩

private lemma norm_ex3Op_approxPre_sub_basisVec (k N : ℕ) (hN : 1 ≤ N) :
    ‖ex3Op.toFun ⟨approxPre k N, Submodule.mem_top⟩ - basisVec k‖ ≤ (1 / 2 : ℝ) ^ N := by
  change ‖((ex3Op.toFun ⟨approxPre k N, Submodule.mem_top⟩ - basisVec k : c00Submodule) : c0Space).1‖ ≤
    (1 / 2 : ℝ) ^ N
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  cases n with
  | zero =>
    change ‖(if k ≤ 0 ∧ 0 < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (0 - k)) else 0) -
      (if 0 = k then (1 : ℂ) else 0)‖ ≤ (1 / 2 : ℝ) ^ N
    by_cases hk : k = 0
    · subst hk
      rw [if_pos (by omega), if_pos rfl]
      simp
    · rw [if_neg (by omega), if_neg (by omega), sub_self, norm_zero]
      positivity
  | succ j =>
    change ‖((if k ≤ j + 1 ∧ j + 1 < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (j + 1 - k)) else 0) -
        (1 / 2 : ℂ) * (if k ≤ j ∧ j < k + N then Complex.ofReal ((1 / 2 : ℝ) ^ (j - k)) else 0)) -
      (if j + 1 = k then (1 : ℂ) else 0)‖ ≤ (1 / 2 : ℝ) ^ N
    by_cases h1 : j + 1 < k
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    · by_cases h2 : j + 1 = k
      · rw [if_pos (by omega), if_neg (by omega), if_pos h2]
        have hsub : j + 1 - k = 0 := by omega
        rw [hsub]
        simp
      · by_cases h3 : j + 1 < k + N
        · rw [if_pos (by omega), if_pos (by omega), if_neg h2]
          have hsub : j + 1 - k = (j - k) + 1 := by omega
          rw [hsub, pow_succ', Complex.ofReal_mul]
          have hhalf : Complex.ofReal (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
          rw [hhalf]
          simp
        · by_cases h4 : j + 1 = k + N
          · rw [if_neg (by omega), if_pos (by omega), if_neg h2]
            have hsub : j - k = N - 1 := by omega
            rw [hsub, zero_sub, sub_zero, norm_neg, norm_mul]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - 1) = (1 / 2 : ℝ) ^ N := by
              rw [← pow_succ', Nat.sub_add_cancel hN]
            exact le_of_eq hpow
          · rw [if_neg (by omega), if_neg (by omega), if_neg h2]
            simp

private lemma c00_eq_sum_basisVec (y : c00Submodule) {M : ℕ}
    (hM : ∀ n : ℕ, M ≤ n → (y : c0Space).1 n = 0) :
    y = ∑ k ∈ Finset.range M, ((y : c0Space).1 k) • basisVec k := by
  apply Subtype.ext
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro n
  have hsum : ∀ K : ℕ, (((∑ k ∈ Finset.range K, ((y : c0Space).1 k) • basisVec k : c00Submodule) :
      c0Space).1 n) =
      ∑ k ∈ Finset.range K, ((y : c0Space).1 k) * (if n = k then (1 : ℂ) else 0) := by
    intro K
    induction K with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (((∑ k ∈ Finset.range m, ((y : c0Space).1 k) • basisVec k : c00Submodule) :
          c0Space).1 n) +
        ((y : c0Space).1 m) * (if n = m then (1 : ℂ) else 0) = _
      rw [ih]
  rw [hsum M]
  by_cases hn : n < M
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      rw [if_neg (Ne.symm hkn), mul_zero]
    · intro hn'
      exact False.elim (hn' (Finset.mem_range.mpr hn))
  · rw [hM n (Nat.not_lt.mp hn)]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k < M := Finset.mem_range.mp hk
    rw [if_neg (by omega), mul_zero]

private lemma norm_sum_c00_le {ι : Type*} (s : Finset ι) (f : ι → c00Submodule) :
    ‖(∑ i ∈ s, f i : c00Submodule)‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  have hval : ((∑ i ∈ s, f i : c00Submodule) : c0Space).1 = ∑ i ∈ s, ((f i : c0Space).1) := by
    classical
    refine Finset.induction_on s ?_ ?_
    · rfl
    · intro a t ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((f a : c0Space).1) + ((∑ i ∈ t, f i : c00Submodule) : c0Space).1 = _
      rw [ih]
  change ‖((∑ i ∈ s, f i : c00Submodule) : c0Space).1‖ ≤ ∑ i ∈ s, ‖((f i : c0Space).1)‖
  rw [hval]
  exact norm_sum_le s (fun i => ((f i : c0Space).1))

private lemma ex3Op_dense_range : Dense (Set.range (shiftOp ex3Op 0)) := by
  intro y
  rcases y.2 with ⟨M, hM⟩
  let seq : ℕ → ex3Op.dom := fun N =>
    ⟨∑ k ∈ Finset.range M, ((y : c0Space).1 k) • approxPre k (N + 1), Submodule.mem_top⟩
  have hbound : ∀ N : ℕ, ‖((shiftOp ex3Op 0 (seq N) - y : c00Submodule) : c0Space).1‖ ≤
      (∑ k ∈ Finset.range M, ‖(y : c0Space).1 k‖) * (1 / 2 : ℝ) ^ (N + 1) := by
    intro N
    rw [shiftOp_zero_apply]
    have hy_sum := c00_eq_sum_basisVec y hM
    have hlin : ex3Op.toFun (seq N) =
        ∑ k ∈ Finset.range M,
          ((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ := by
      have hseq_eq : seq N = ∑ k ∈ Finset.range M,
          ((y : c0Space).1 k) • (⟨approxPre k (N + 1), Submodule.mem_top⟩ : ex3Op.dom) := by
        apply Subtype.ext
        change ∑ k ∈ Finset.range M, ((y : c0Space).1 k) • approxPre k (N + 1) =
          ((∑ k ∈ Finset.range M, ((y : c0Space).1 k) •
            (⟨approxPre k (N + 1), Submodule.mem_top⟩ : ex3Op.dom) : ex3Op.dom) : c00Submodule)
        simp
      rw [hseq_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
    have hdiff : ex3Op.toFun (seq N) - y =
        ∑ k ∈ Finset.range M,
          ((y : c0Space).1 k) • (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
            basisVec k) := by
      have hsub := congrArg₂ (fun a b : c00Submodule => a - b) hlin hy_sum
      refine hsub.trans ?_
      have hdist :
          ∑ k ∈ Finset.range M,
            ((y : c0Space).1 k) • (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ - basisVec k) =
          (∑ k ∈ Finset.range M,
            ((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩) -
          (∑ k ∈ Finset.range M, ((y : c0Space).1 k) • basisVec k) := by
        have h1 : ∀ k, ((y : c0Space).1 k) •
              (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ - basisVec k) =
            ((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
            ((y : c0Space).1 k) • basisVec k := fun k => Subtype.ext (Subtype.ext (smul_sub _ _ _))
        calc
          ∑ k ∈ Finset.range M,
              ((y : c0Space).1 k) • (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ - basisVec k)
              = ∑ k ∈ Finset.range M,
                  (((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
                   ((y : c0Space).1 k) • basisVec k) := Finset.sum_congr rfl fun k _ => h1 k
          _ = _ := by
              have hcoe : ∀ (s : Finset ℕ) (f : ℕ → c00Submodule),
                  ((∑ k ∈ s, f k : c00Submodule) : c0Space).1 = ∑ k ∈ s, ((f k : c0Space).1) := by
                intro s f
                refine Finset.induction_on s rfl fun a t ha ih => ?_
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                change ((f a : c0Space).1) + ((∑ k ∈ t, f k : c00Submodule) : c0Space).1 = _
                rw [ih]
              apply Subtype.ext
              apply Subtype.ext
              change ((∑ k ∈ Finset.range M,
                  (((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
                   ((y : c0Space).1 k) • basisVec k) : c00Submodule) : c0Space).1 =
                ((∑ k ∈ Finset.range M,
                  ((y : c0Space).1 k) • ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ :
                    c00Submodule) : c0Space).1 -
                ((∑ k ∈ Finset.range M, ((y : c0Space).1 k) • basisVec k : c00Submodule) : c0Space).1
              rw [hcoe, hcoe, hcoe]
              exact Finset.sum_sub_distrib _ _
      exact hdist.symm
    change ‖(ex3Op.toFun (seq N) - y : c00Submodule)‖ ≤ _
    rw [hdiff]
    calc
      ‖(∑ k ∈ Finset.range M,
          ((y : c0Space).1 k) • (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
            basisVec k) : c00Submodule)‖
          ≤ ∑ k ∈ Finset.range M,
              ‖(((y : c0Space).1 k) • (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
                basisVec k) : c00Submodule)‖ := norm_sum_c00_le _ _
      _ ≤ ∑ k ∈ Finset.range M, ‖(y : c0Space).1 k‖ * (1 / 2 : ℝ) ^ (N + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsmul : ‖(((y : c0Space).1 k) •
                (ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
                  basisVec k) : c00Submodule)‖ =
                ‖(y : c0Space).1 k‖ *
                  ‖ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ - basisVec k‖ := by
              change ‖((y : c0Space).1 k) •
                ((ex3Op.toFun ⟨approxPre k (N + 1), Submodule.mem_top⟩ -
                  basisVec k : c00Submodule) : c0Space).1‖ = _
              exact norm_smul _ _
            rw [hsmul]
            exact mul_le_mul_of_nonneg_left
              (norm_ex3Op_approxPre_sub_basisVec k (N + 1) (Nat.succ_pos N)) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range M, ‖(y : c0Space).1 k‖) * (1 / 2 : ℝ) ^ (N + 1) := by
            rw [← Finset.sum_mul]
  have hnorm_lim : Tendsto (fun N => ‖((shiftOp ex3Op 0 (seq N) - y : c00Submodule) : c0Space).1‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun N => norm_nonneg (((shiftOp ex3Op 0 (seq N) - y : c00Submodule) : c0Space).1))
      hbound ?_
    have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using hpow.const_mul (∑ k ∈ Finset.range M, ‖(y : c0Space).1 k‖)
  have hlim_b : Tendsto (fun N => ((shiftOp ex3Op 0 (seq N) : c00Submodule) : c0Space).1)
      atTop (nhds ((y : c0Space).1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  have hlim : Tendsto (fun N => shiftOp ex3Op 0 (seq N)) atTop (nhds y) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hlim_b)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun N => ⟨seq N, rfl⟩)

private lemma ex3Op_not_surjective : ¬ Function.Surjective (shiftOp ex3Op 0) := by
  intro hsurj
  rcases hsurj (basisVec 0) with ⟨x, hx⟩
  rw [shiftOp_zero_apply] at hx
  let f : ℕ →ᵇ ℂ := ((x : c00Submodule) : c0Space).1
  have hval : ∀ n : ℕ, f n = Complex.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun z : c00Submodule => (z : c0Space).1 0) hx
      change f 0 = (if 0 = 0 then (1 : ℂ) else 0) at h0
      simpa using h0
    | succ k ih =>
      have hk := congrArg (fun z : c00Submodule => (z : c0Space).1 (k + 1)) hx
      change f (k + 1) - (1 / 2 : ℂ) * f k = (if k + 1 = 0 then (1 : ℂ) else 0) at hk
      rw [if_neg (Nat.succ_ne_zero k), sub_eq_zero, ih] at hk
      rw [hk, pow_succ', Complex.ofReal_mul]
      have hhalf : Complex.ofReal (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf]
  rcases x.1.2 with ⟨N, hN⟩
  have h0 : f N = 0 := hN N (le_refl N)
  rw [hval N, Complex.ofReal_eq_zero] at h0
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma ex3Op_props :
    ex3Op.dom = ⊤ ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖) ∧
    IsClosedOp ex3Op ∧ InDResolventSet ex3Op 0 ∧ ¬ InResolventSet ex3Op 0 := by
  have hcl : IsClosedOp ex3Op := isClosedOp_of_dom_top_bounded ex3Op rfl ex3Op_bounded
  have hinj : Function.Injective (shiftOp ex3Op 0) := by
    intro x y hxy
    have h0 : shiftOp ex3Op 0 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := ex3Op_lower_bound (x - y)
    have hzero : ‖(0 : c00Submodule)‖ = 0 := by change ‖(0 : ℕ →ᵇ ℂ)‖ = 0; exact norm_zero
    rw [h0, hzero, mul_zero] at hle
    have hnorm0 : ‖((x - y : ex3Op.dom) : c00Submodule)‖ = 0 :=
      le_antisymm hle (norm_nonneg (((x - y : ex3Op.dom) : c00Submodule) : c0Space).1)
    have hsub0 : ((x - y : ex3Op.dom) : c00Submodule) = 0 :=
      Subtype.ext (Subtype.ext (norm_eq_zero.mp hnorm0))
    exact sub_eq_zero.mp (Subtype.ext hsub0)
  have hd : InDResolventSet ex3Op 0 :=
    ⟨hinj, ex3Op_dense_range, 2, by norm_num, ex3Op_lower_bound⟩
  have hnot_res : ¬ InResolventSet ex3Op 0 := by
    rintro ⟨_, hsurj, _⟩
    exact ex3Op_not_surjective hsurj
  exact ⟨rfl, ex3Op_bounded, hcl, hd, hnot_res⟩

private theorem proof_main : type_of% @OMA.S_mo_348543.main :=
  ⟨fun _ _ _ T lam h => part1 T lam h,
   fun _ _ _ T h => part2 T h,
   fun _ _ _ _ T hcl lam => part3a T hcl lam,
   fun _ _ _ _ T hdom hbd => part3b T hdom hbd,
   ⟨completeSpace_c0Space, ex1Op_props, ex2Op_props⟩,
   ex3Op_props⟩

end OMA.P_mo_348543

theorem OMA.solution : type_of% @OMA.S_mo_348543.main :=
  OMA.P_mo_348543.proof_main
