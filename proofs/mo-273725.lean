import OMAStatements.S_mo_273725

namespace Mathoverflow273725

open Filter Topology Complex
open scoped ComplexConjugate

universe u

/-! ### Part I: General dissipativity, stability of surjectivity, and universe lifting -/

/-- A densely defined dissipative `LinearPMap` on a complex Hilbert space is closable, and its
closure remains dissipative. -/
private lemma closable_and_dissipative_of_dissipative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →ₗ.[ℂ] H) (hS_dense : Dense (S.domain : Set H))
    (hS_diss : ∀ x : S.domain, RCLike.re (inner ℂ (x : H) (S x)) ≤ 0) :
    S.IsClosable ∧
      ∀ x : S.closure.domain, RCLike.re (inner ℂ (x : H) (S.closure x)) ≤ 0 := by
  have hclos : S.IsClosable := by
    suffices h0 : ∀ w : H, ((0 : H), w) ∈ S.graph.topologicalClosure → w = 0 from
      ⟨S.graph.topologicalClosure.toLinearPMap,
        (S.graph.topologicalClosure.toLinearPMap_graph_eq fun ⟨a, w⟩ hw ha =>
          h0 w (by change a = 0 at ha; rwa [ha] at hw)).symm⟩
    intro w hw
    have hre_le : ∀ u : S.domain, RCLike.re (inner ℂ (u : H) w) ≤ 0 := fun u => by
      have ht_le : ∀ t : ℝ, 0 < t →
          RCLike.re (inner ℂ (u : H) w) + t * RCLike.re (inner ℂ (u : H) (S u)) ≤ 0 := by
        intro t ht
        have hmem : ((t : ℂ) • (u : H), w + (t : ℂ) • S u) ∈ S.graph.topologicalClosure := by
          have h1 := S.graph.topologicalClosure.add_mem hw
            (subset_closure (S.graph.smul_mem (t : ℂ) (S.mem_graph u)))
          simpa using h1
        have hclosed : IsClosed {p : H × H | RCLike.re (inner ℂ p.1 p.2) ≤ 0} :=
          isClosed_le (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd))
            continuous_const
        have hle : RCLike.re (inner ℂ ((t : ℂ) • (u : H)) (w + (t : ℂ) • S u)) ≤ 0 :=
          closure_minimal (by
            rintro ⟨_, _⟩ hab
            obtain ⟨u', rfl, rfl⟩ := (S.mem_graph_iff).mp hab
            exact hS_diss u') hclosed hmem
        have hexp : RCLike.re (inner ℂ ((t : ℂ) • (u : H)) (w + (t : ℂ) • S u)) =
            t * (RCLike.re (inner ℂ (u : H) w) + t * RCLike.re (inner ℂ (u : H) (S u))) := by
          simp only [inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            map_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            RCLike.re_to_complex]
          ring
        rw [hexp] at hle
        exact nonpos_of_mul_nonpos_right hle ht
      have hlim : Tendsto
          (fun t : ℝ => RCLike.re (inner ℂ (u : H) w) + t * RCLike.re (inner ℂ (u : H) (S u)))
          (𝓝[>] 0) (𝓝 (RCLike.re (inner ℂ (u : H) w))) := by
        have hc : Continuous (fun t : ℝ =>
            RCLike.re (inner ℂ (u : H) w) + t * RCLike.re (inner ℂ (u : H) (S u))) :=
          continuous_const.add (continuous_id.mul continuous_const)
        exact (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      exact le_of_tendsto hlim
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (ht : 0 < t) => ht_le t ht))
    have hperp : ∀ x ∈ (S.domain : Set H), inner ℂ x w = 0 := fun x hx => by
      have h1 := hre_le ⟨x, hx⟩
      have h2 : -(RCLike.re (inner ℂ x w)) ≤ 0 := by
        simpa [inner_neg_left] using hre_le (-⟨x, hx⟩)
      have hre : (inner ℂ x w).re = 0 := le_antisymm h1 (neg_nonpos.mp h2)
      have h3 : (inner ℂ x w).im ≤ 0 := by
        simpa [inner_smul_left, Complex.conj_I, Complex.mul_re] using hre_le (Complex.I • ⟨x, hx⟩)
      have h4 : -((inner ℂ x w).im) ≤ 0 := by
        simpa [inner_smul_left, Complex.conj_I, Complex.mul_re] using
          hre_le ((-Complex.I) • ⟨x, hx⟩)
      have him : (inner ℂ x w).im = 0 := le_antisymm h3 (neg_nonpos.mp h4)
      exact Complex.ext hre him
    have hcont : Continuous (fun x : H => inner ℂ x w) := continuous_id.inner continuous_const
    have hww : inner ℂ w w = 0 := by
      have hcl : (S.domain : Set H) ⊆ {x : H | inner ℂ x w = 0} := hperp
      exact (closure_minimal hcl (isClosed_eq hcont continuous_const)) (hS_dense w)
    exact inner_self_eq_zero.mp hww
  refine ⟨hclos, fun x => ?_⟩
  have hmem : ((x : H), S.closure x) ∈ S.graph.topologicalClosure := by
    have hx : ((x : H), S.closure x) ∈ S.closure.graph := S.closure.mem_graph x
    rwa [← hclos.graph_closure_eq_closure_graph] at hx
  have hclosed : IsClosed {p : H × H | RCLike.re (inner ℂ p.1 p.2) ≤ 0} :=
    isClosed_le (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)) continuous_const
  exact closure_minimal (by
    rintro ⟨_, _⟩ hab
    obtain ⟨u', rfl, rfl⟩ := S.mem_graph_iff.mp hab
    exact hS_diss u') hclosed hmem

/-- Lower bound `μ.re * ‖x‖ ≤ ‖μ • x - T x‖` for any dissipative operator `T` and `0 < μ.re`. -/
private lemma re_mul_norm_le_of_dissipative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ.[ℂ] H} (hT : ∀ x : T.domain, RCLike.re (inner ℂ (x : H) (T x)) ≤ 0)
    (μ : ℂ) (x : T.domain) :
    μ.re * ‖(x : H)‖ ≤ ‖μ • (x : H) - T x‖ := by
  by_cases hx : (x : H) = 0
  · simp [hx]
  · have hnx : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx
    have h1 : μ.re * ‖(x : H)‖ ^ 2 ≤ RCLike.re (inner ℂ (x : H) (μ • (x : H) - T x)) := by
      have hd := hT x
      have hid : RCLike.re (inner ℂ (x : H) (μ • (x : H) - T x)) =
          μ.re * ‖(x : H)‖ ^ 2 - RCLike.re (inner ℂ (x : H) (T x)) := by
        simp only [inner_sub_right, inner_smul_right, map_sub, RCLike.re_to_complex,
          inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have h2 : RCLike.re (inner ℂ (x : H) (μ • (x : H) - T x)) ≤
        ‖(x : H)‖ * ‖μ • (x : H) - T x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

/-- For a closed dissipative operator `T` on a complete complex Hilbert space, if `μ₀ • I - T` is
surjective at some `μ₀` with `0 < μ₀.re`, then `μ • I - T` is surjective for every `μ` with
`‖μ - μ₀‖ < μ₀.re` (Neumann-series contraction). -/
private lemma surjective_ball_of_surjective_dissipative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (_hTc : T.IsClosed)
    (hTd : ∀ x : T.domain, RCLike.re (inner ℂ (x : H) (T x)) ≤ 0)
    {μ₀ μ : ℂ} (hμ₀ : 0 < μ₀.re)
    (hsurj : ∀ y : H, ∃ x : T.domain, μ₀ • (x : H) - T x = y)
    (hdist : ‖μ - μ₀‖ < μ₀.re) (y : H) :
    ∃ x : T.domain, μ • (x : H) - T x = y := by
  let R : H → T.domain := fun z => Classical.choose (hsurj z)
  have hR_spec : ∀ z : H, μ₀ • (R z : H) - T (R z) = z :=
    fun z => Classical.choose_spec (hsurj z)
  have hR_sub : ∀ z₁ z₂ : H,
      μ₀.re * ‖(R z₁ : H) - (R z₂ : H)‖ ≤ ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have h := re_mul_norm_le_of_dissipative hTd μ₀ (R z₁ - R z₂)
    have heq : μ₀ • ((R z₁ - R z₂ : T.domain) : H) - T (R z₁ - R z₂) = z₁ - z₂ := by
      rw [Submodule.coe_sub, smul_sub, LinearPMap.map_sub]
      calc μ₀ • (R z₁ : H) - μ₀ • (R z₂ : H) - (T (R z₁) - T (R z₂))
          = (μ₀ • (R z₁ : H) - T (R z₁)) - (μ₀ • (R z₂ : H) - T (R z₂)) := by abel
        _ = z₁ - z₂ := by rw [hR_spec, hR_spec]
    rw [heq] at h; rwa [Submodule.coe_sub] at h
  let q : ℝ := ‖μ - μ₀‖ / μ₀.re
  have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg _) hμ₀.le
  have hq_lt : q < 1 := (div_lt_one hμ₀).mpr hdist
  let F : H → H := fun z => y - (μ - μ₀) • (R z : H)
  have hF_lip : ∀ z₁ z₂ : H, ‖F z₁ - F z₂‖ ≤ q * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have heq : F z₁ - F z₂ = -((μ - μ₀) • ((R z₁ : H) - (R z₂ : H))) := by
      simp only [F, smul_sub]; abel
    rw [heq, norm_neg, norm_smul]
    calc ‖μ - μ₀‖ * ‖(R z₁ : H) - (R z₂ : H)‖
        ≤ ‖μ - μ₀‖ * (‖z₁ - z₂‖ / μ₀.re) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀' hμ₀).mpr (hR_sub z₁ z₂)) (norm_nonneg _)
      _ = q * ‖z₁ - z₂‖ := by dsimp [q]; ring
  let z : ℕ → H := fun n => F^[n] 0
  have hstep : ∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ q ^ n * ‖z 1 - z 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc ‖z (n + 2) - z (n + 1)‖
          = ‖F (z (n + 1)) - F (z n)‖ := by simp only [z, Function.iterate_succ_apply']
        _ ≤ q * ‖z (n + 1) - z n‖ := hF_lip _ _
        _ ≤ q * (q ^ n * ‖z 1 - z 0‖) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (n + 1) * ‖z 1 - z 0‖ := by ring
  have hcauchy : CauchySeq z :=
    cauchySeq_of_le_geometric q ‖z 1 - z 0‖ hq_lt fun n => by
      rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hstep n
  obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hFz : F z_lim = z_lim := by
    have h1 : Tendsto (fun n => F (z n)) atTop (𝓝 (F z_lim)) := by
      rw [Metric.tendsto_atTop] at hz_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hz_lim ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact (hF_lip (z n) z_lim).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) hq_lt.le).trans_lt
          (by simpa [dist_eq_norm] using hN n hn))
    have h2 : Tendsto (fun n => z (n + 1)) atTop (𝓝 z_lim) :=
      (tendsto_add_atTop_iff_nat 1).mpr hz_lim
    exact tendsto_nhds_unique h1 (by simpa only [z, Function.iterate_succ_apply'] using h2)
  refine ⟨R z_lim, ?_⟩
  have hspec := hR_spec z_lim
  have hy : y = z_lim + (μ - μ₀) • (R z_lim : H) := eq_add_of_sub_eq hFz
  calc μ • (R z_lim : H) - T (R z_lim)
      = (μ₀ • (R z_lim : H) - T (R z_lim)) + (μ - μ₀) • (R z_lim : H) := by
          rw [sub_smul]; abel
    _ = z_lim + (μ - μ₀) • (R z_lim : H) := by rw [hspec]
    _ = y := hy.symm

/-- For a closed dissipative operator `T` on a complete complex Hilbert space, surjectivity of
`μ • I - T` is equivalent for all `μ : ℂ` with `0 < μ.re`. -/
private lemma surjective_right_half_plane_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hTc : T.IsClosed)
    (hTd : ∀ x : T.domain, RCLike.re (inner ℂ (x : H) (T x)) ≤ 0)
    {μ₁ μ₂ : ℂ} (hμ₁ : 0 < μ₁.re) (hμ₂ : 0 < μ₂.re) :
    (∀ y : H, ∃ x : T.domain, μ₁ • (x : H) - T x = y) ↔
      (∀ y : H, ∃ x : T.domain, μ₂ • (x : H) - T x = y) := by
  suffices hdir : ∀ {α β : ℂ}, 0 < α.re → 0 < β.re →
      (∀ y : H, ∃ x : T.domain, α • (x : H) - T x = y) →
      (∀ y : H, ∃ x : T.domain, β • (x : H) - T x = y) from
    ⟨hdir hμ₁ hμ₂, hdir hμ₂ hμ₁⟩
  intro α β hα hβ hsurj
  -- First shift the imaginary part from `α` to `α.re + β.im * I` in equal steps `< α.re`,
  -- then scale the real part along `(0, ∞)` by steps of factor `< 2`.
  have him_shift : ∀ (r s₁ s₂ : ℝ), 0 < r →
      (∀ y : H, ∃ x : T.domain, ((r : ℂ) + (s₁ : ℂ) * I) • (x : H) - T x = y) →
      (∀ y : H, ∃ x : T.domain, ((r : ℂ) + (s₂ : ℂ) * I) • (x : H) - T x = y) := by
    intro r s₁ s₂ hr hs
    obtain ⟨N, hN⟩ := exists_nat_gt (|s₂ - s₁| / (r / 2))
    have hstep_lt : |s₂ - s₁| / ((N : ℝ) + 1) < r := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN1]
      have h1 : |s₂ - s₁| < (N : ℝ) * (r / 2) := (div_lt_iff₀ (half_pos hr)).mp hN
      nlinarith
    let γ : ℕ → ℂ :=
      fun k => (r : ℂ) + ((s₁ + (k : ℝ) / ((N : ℝ) + 1) * (s₂ - s₁) : ℝ) : ℂ) * I
    have hγre : ∀ k : ℕ, (γ k).re = r := fun k => by
      simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]
      ring
    have hγ : ∀ k : ℕ, ∀ y : H, ∃ x : T.domain, γ k • (x : H) - T x = y := by
      intro k
      induction k with
      | zero => simpa [γ] using hs
      | succ k ih =>
        refine surjective_ball_of_surjective_dissipative hTc hTd
          (by rw [hγre]; exact hr) ih ?_
        have hdiff : γ (k + 1) - γ k = (((s₂ - s₁) / ((N : ℝ) + 1) : ℝ) : ℂ) * I := by
          dsimp only [γ]; push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), hγre]
        exact hstep_lt
    have hlast : γ (N + 1) = (r : ℂ) + (s₂ : ℂ) * I := by
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      simp only [γ, Nat.cast_add, Nat.cast_one, div_self hN1, one_mul, add_sub_cancel]
    simpa [hlast] using hγ (N + 1)
  have hre_up : ∀ (r : ℝ) (k : ℕ), 0 < r →
      (∀ y : H, ∃ x : T.domain, (r : ℂ) • (x : H) - T x = y) →
      (∀ y : H, ∃ x : T.domain, (((3 / 2 : ℝ) ^ k * r : ℝ) : ℂ) • (x : H) - T x = y) := by
    intro r k hr hs
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have hrk : 0 < (3 / 2 : ℝ) ^ k * r := by positivity
      refine surjective_ball_of_surjective_dissipative hTc hTd (by rwa [Complex.ofReal_re]) ih ?_
      have hsub : (((3 / 2 : ℝ) ^ (k + 1) * r : ℝ) : ℂ) - (((3 / 2 : ℝ) ^ k * r : ℝ) : ℂ) =
          (((1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * r) : ℝ) : ℂ) := by push_cast; ring
      have hpos' : 0 < (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * r) := by positivity
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos']
      simp only [Complex.ofReal_re]
      linarith
  have hre_dn : ∀ (r : ℝ) (k : ℕ), 0 < r →
      (∀ y : H, ∃ x : T.domain, (r : ℂ) • (x : H) - T x = y) →
      (∀ y : H, ∃ x : T.domain, (((2 / 3 : ℝ) ^ k * r : ℝ) : ℂ) • (x : H) - T x = y) := by
    intro r k hr hs
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have hrk : 0 < (2 / 3 : ℝ) ^ k * r := by positivity
      refine surjective_ball_of_surjective_dissipative hTc hTd (by rwa [Complex.ofReal_re]) ih ?_
      have hsub : (((2 / 3 : ℝ) ^ (k + 1) * r : ℝ) : ℂ) - (((2 / 3 : ℝ) ^ k * r : ℝ) : ℂ) =
          -(((1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * r) : ℝ) : ℂ) := by push_cast; ring
      have hpos' : 0 < (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * r) := by positivity
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos']
      simp only [Complex.ofReal_re]
      linarith
  have h1 : ∀ y : H, ∃ x : T.domain, (α.re : ℂ) • (x : H) - T x = y := by
    simpa using him_shift α.re α.im 0 hα (by simpa [Complex.re_add_im] using hsurj)
  have h2 : ∀ y : H, ∃ x : T.domain, (β.re : ℂ) • (x : H) - T x = y := by
    by_cases hle : α.re ≤ β.re
    · have hpow : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      obtain ⟨k, hk⟩ := (hpow.eventually_gt_atTop (β.re / α.re)).exists
      classical
      have hexM : ∃ m : ℕ, β.re < (3 / 2 : ℝ) ^ m * α.re := ⟨k, (div_lt_iff₀ hα).mp hk⟩
      have hm : β.re < (3 / 2 : ℝ) ^ Nat.find hexM * α.re := Nat.find_spec hexM
      cases hfm : Nat.find hexM with
      | zero => rw [hfm, pow_zero, one_mul] at hm; linarith
      | succ n =>
        rw [hfm] at hm
        have hnot : ¬ β.re < (3 / 2 : ℝ) ^ n * α.re :=
          Nat.find_min hexM (hfm ▸ Nat.lt_succ_self n)
        have hlo : (3 / 2 : ℝ) ^ n * α.re ≤ β.re := not_lt.mp hnot
        have hhi : β.re < (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ n * α.re) := by
          rw [pow_succ] at hm; linarith
        have hrn : 0 < (3 / 2 : ℝ) ^ n * α.re := by positivity
        refine surjective_ball_of_surjective_dissipative hTc hTd (by rwa [Complex.ofReal_re])
          (hre_up α.re n hα h1) ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hlo)]
        simp only [Complex.ofReal_re]
        linarith
    · have hlt : β.re < α.re := not_le.mp hle
      have hpow : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (div_pos hβ hα))).exists
      classical
      have hexM : ∃ m : ℕ, (2 / 3 : ℝ) ^ m * α.re < β.re := ⟨k, (lt_div_iff₀ hα).mp hk⟩
      have hm : (2 / 3 : ℝ) ^ Nat.find hexM * α.re < β.re := Nat.find_spec hexM
      cases hfm : Nat.find hexM with
      | zero => rw [hfm, pow_zero, one_mul] at hm; linarith
      | succ n =>
        rw [hfm] at hm
        have hnot : ¬ (2 / 3 : ℝ) ^ n * α.re < β.re :=
          Nat.find_min hexM (hfm ▸ Nat.lt_succ_self n)
        have hhi : β.re ≤ (2 / 3 : ℝ) ^ n * α.re := not_lt.mp hnot
        have hlo : (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ n * α.re) < β.re := by
          rw [pow_succ] at hm; linarith
        have hrn : 0 < (2 / 3 : ℝ) ^ n * α.re := by positivity
        refine surjective_ball_of_surjective_dissipative hTc hTd (by rwa [Complex.ofReal_re])
          (hre_dn α.re n hα h1) ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hhi)]
        simp only [Complex.ofReal_re]
        linarith
  simpa [Complex.re_add_im] using him_shift β.re 0 β.im hβ (by simpa using h2)

/-- Transport a `LinearPMap` across a unitary linear isometry equivalence `e : H ≃ₗᵢ[ℂ] K`. -/
private def conjPMap {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) : K →ₗ.[ℂ] K where
  domain := T.domain.map (e : H →ₗ[ℂ] K)
  toFun :=
    { toFun := fun y => e (T ⟨e.symm (y : K), by
        obtain ⟨x, hx, hxy⟩ := y.2
        have : e.symm (y : K) = x := by rw [← hxy]; exact e.symm_apply_apply x
        rwa [this]⟩)
      map_add' := fun y₁ y₂ => by
        rw [← map_add e, ← T.map_add]
        exact congr_arg e (congr_arg T (Subtype.ext (by simp)))
      map_smul' := fun c y => by
        simp only [RingHom.id_apply]
        rw [← map_smul e, ← T.map_smul]
        exact congr_arg e (congr_arg T (Subtype.ext (by simp))) }

private lemma conjPMap_apply {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) (x : T.domain) :
    conjPMap e T ⟨e (x : H), ⟨(x : H), x.2, rfl⟩⟩ = e (T x) :=
  congr_arg e (congr_arg T (Subtype.ext (e.symm_apply_apply _)))

private lemma linearPMap_eq_of_le_of_domain_le {H : Type*} [AddCommGroup H] [Module ℂ H]
    {S T : H →ₗ.[ℂ] H} (hle : S ≤ T) (hdom : T.domain ≤ S.domain) : S = T :=
  le_antisymm hle ⟨hdom, fun {_ _} hxy => (hle.2 hxy.symm).symm⟩

private lemma conjPMap_neg {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) :
    conjPMap e (-T) = -conjPMap e T := by
  refine linearPMap_eq_of_le_of_domain_le ⟨le_rfl, fun {x y} hxy => ?_⟩ le_rfl
  have hxy' : (x : K) = (y : K) := hxy
  change e ((-T) ⟨e.symm (x : K), _⟩) = -(e (T ⟨e.symm (y : K), _⟩))
  rw [LinearPMap.neg_apply, map_neg]
  exact congr_arg (fun z => -(e (T z))) (Subtype.ext (congr_arg e.symm hxy'))

private lemma conjPMap_sub {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (A P : H →ₗ.[ℂ] H) :
    conjPMap e (A - P) = conjPMap e A - conjPMap e P := by
  have hdom : (A.domain ⊓ P.domain).map (e : H →ₗ[ℂ] K) =
      A.domain.map (e : H →ₗ[ℂ] K) ⊓ P.domain.map (e : H →ₗ[ℂ] K) := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_inf]
    refine ⟨fun ⟨x, ⟨hxA, hxP⟩, hxy⟩ => ⟨⟨x, hxA, hxy⟩, ⟨x, hxP, hxy⟩⟩, ?_⟩
    rintro ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
    exact ⟨x₁, ⟨hx₁, e.injective (h₁.trans h₂.symm) ▸ hx₂⟩, h₁⟩
  refine linearPMap_eq_of_le_of_domain_le ⟨hdom.le, fun {x y} hxy => ?_⟩ hdom.ge
  have hxy' : (x : K) = (y : K) := hxy
  change e ((A - P) ⟨e.symm (x : K), _⟩) =
    e (A ⟨e.symm (y : K), _⟩) - e (P ⟨e.symm (y : K), _⟩)
  rw [LinearPMap.sub_apply, map_sub]
  exact congr_arg₂ (· - ·)
    (congr_arg (fun z => e (A z)) (Subtype.ext (congr_arg e.symm hxy')))
    (congr_arg (fun z => e (P z)) (Subtype.ext (congr_arg e.symm hxy')))

private lemma conjPMap_domRestrict {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) (D : Submodule ℂ H) :
    conjPMap e (T.domRestrict D) = (conjPMap e T).domRestrict (D.map (e : H →ₗ[ℂ] K)) := by
  have hdom : (conjPMap e (T.domRestrict D)).domain =
      ((conjPMap e T).domRestrict (D.map (e : H →ₗ[ℂ] K))).domain := by
    ext y
    simp only [conjPMap, LinearPMap.domRestrict_domain, Submodule.mem_map, Submodule.mem_inf]
    refine ⟨fun ⟨x, ⟨hxT, hxD⟩, hxy⟩ => ⟨⟨x, hxT, hxy⟩, ⟨x, hxD, hxy⟩⟩, ?_⟩
    rintro ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
    exact ⟨x₁, ⟨hx₁, e.injective (h₁.trans h₂.symm) ▸ hx₂⟩, h₁⟩
  refine linearPMap_eq_of_le_of_domain_le ⟨hdom.le, fun {x y} hxy => ?_⟩ hdom.ge
  have hxy' : (x : K) = (y : K) := hxy
  change e (T ⟨e.symm (x : K), _⟩) = e (T ⟨e.symm (y : K), _⟩)
  exact congr_arg (fun z => e (T z)) (Subtype.ext (congr_arg e.symm hxy'))

private lemma conjPMap_adjoint {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) (hT : Dense (T.domain : Set H)) :
    (conjPMap e T).adjoint = conjPMap e T.adjoint := by
  have hTK : Dense ((conjPMap e T).domain : Set K) := by
    change Dense (e '' (T.domain : Set H))
    exact e.surjective.denseRange.dense_image e.continuous hT
  have hsym : (conjPMap e T).IsFormalAdjoint (conjPMap e T.adjoint) := by
    intro x y
    obtain ⟨v, hv, hvx⟩ : ∃ v ∈ T.domain, e v = (x : K) := x.2
    obtain ⟨u, hu, huy⟩ : ∃ u ∈ T.adjoint.domain, e u = (y : K) := y.2
    have hx1 : conjPMap e T x = e (T ⟨v, hv⟩) := by
      rw [show x = ⟨e v, ⟨v, hv, rfl⟩⟩ from Subtype.ext hvx.symm]
      exact conjPMap_apply e T ⟨v, hv⟩
    have hy1 : conjPMap e T.adjoint y = e (T.adjoint ⟨u, hu⟩) := by
      rw [show y = ⟨e u, ⟨u, hu, rfl⟩⟩ from Subtype.ext huy.symm]
      exact conjPMap_apply e T.adjoint ⟨u, hu⟩
    rw [hx1, hy1, ← hvx, ← huy, e.inner_map_map, e.inner_map_map]
    exact (T.adjoint_isFormalAdjoint hT).symm ⟨v, hv⟩ ⟨u, hu⟩
  have hle : conjPMap e T.adjoint ≤ (conjPMap e T).adjoint := hsym.le_adjoint hTK
  refine (linearPMap_eq_of_le_of_domain_le hle ?_).symm
  intro y hy
  refine ⟨e.symm y, LinearPMap.mem_adjoint_domain_of_exists _
    ⟨e.symm ((conjPMap e T).adjoint ⟨y, hy⟩), fun x => ?_⟩, e.apply_symm_apply y⟩
  rw [← e.inner_map_map, e.apply_symm_apply, ← e.inner_map_map, e.apply_symm_apply]
  have hxK : e (x : H) ∈ (conjPMap e T).domain := ⟨(x : H), x.2, rfl⟩
  have h := (conjPMap e T).adjoint_isFormalAdjoint hTK ⟨y, hy⟩ ⟨e (x : H), hxK⟩
  simpa only [conjPMap_apply] using h

private lemma conjPMap_closure {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H) (hT : T.IsClosable) :
    (conjPMap e T).closure = conjPMap e T.closure := by
  let pe : H × H ≃ₜ K × K := e.toHomeomorph.prodCongr e.toHomeomorph
  have hgraph : ∀ S : H →ₗ.[ℂ] H,
      ((conjPMap e S).graph : Set (K × K)) = pe '' (S.graph : Set _) := by
    intro S; ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_image, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl, rfl⟩
      obtain ⟨u, hu, huy⟩ : ∃ u ∈ S.domain, e u = (y : K) := y.2
      have hy' : y = ⟨e u, ⟨u, hu, rfl⟩⟩ := Subtype.ext huy.symm
      refine ⟨u, S ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl, rfl⟩, ?_⟩
      exact Prod.ext huy (by rw [hy']; exact (conjPMap_apply e S ⟨u, hu⟩).symm)
    · rintro ⟨_, _, ⟨u, rfl, rfl⟩, hab⟩
      obtain ⟨rfl, rfl⟩ : e (u : H) = a ∧ e (S u) = b := Prod.mk.inj hab
      exact ⟨⟨e (u : H), ⟨(u : H), u.2, rfl⟩⟩, rfl, conjPMap_apply e S u⟩
  have hcl_eq : ((conjPMap e T).graph.topologicalClosure : Set (K × K)) =
      ((conjPMap e T.closure).graph : Set (K × K)) := by
    change closure ((conjPMap e T).graph : Set (K × K)) = _
    rw [hgraph T, hgraph T.closure, ← pe.image_closure]
    exact congr_arg (pe '' ·) (congr_arg SetLike.coe hT.graph_closure_eq_closure_graph)
  have hcl_sub : (conjPMap e T).graph.topologicalClosure = (conjPMap e T.closure).graph :=
    SetLike.ext' hcl_eq
  have hTK : (conjPMap e T).IsClosable := ⟨conjPMap e T.closure, hcl_sub⟩
  exact LinearPMap.eq_of_eq_graph (hTK.graph_closure_eq_closure_graph.symm.trans hcl_sub)

/-- Unitary `ULift.{u}` copy of any complex Hilbert space `H : Type`. -/
private lemma uliftHilbert (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    ∃ (K : Type u) (inst1 : NormedAddCommGroup K)
      (inst2 : @InnerProductSpace ℂ K _ inst1.toSeminormedAddCommGroup),
      @CompleteSpace K inst1.toUniformSpace ∧
        Nonempty (@LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ H K
          _ inst1.toSeminormedAddCommGroup _ inst2.toModule) := by
  let instN : NormedAddCommGroup (ULift.{u} H) := inferInstance
  let instI : @InnerProductSpace ℂ (ULift.{u} H) _ instN.toSeminormedAddCommGroup :=
    { smul := fun c a => ULift.up (c • a.down)
      one_smul := fun a => congr_arg ULift.up (one_smul ℂ a.down)
      mul_smul := fun c d a => congr_arg ULift.up (mul_smul c d a.down)
      smul_zero := fun c => congr_arg ULift.up (smul_zero c)
      smul_add := fun c a b => congr_arg ULift.up (smul_add c a.down b.down)
      add_smul := fun c d a => congr_arg ULift.up (add_smul c d a.down)
      zero_smul := fun a => congr_arg ULift.up (zero_smul ℂ a.down)
      norm_smul_le := fun c a => (norm_smul c a.down).le
      inner := fun a b => inner ℂ a.down b.down
      norm_sq_eq_re_inner := fun a => @norm_sq_eq_re_inner ℂ H _ _ _ a.down
      conj_inner_symm := fun a b => inner_conj_symm a.down b.down
      add_left := fun a b c => inner_add_left a.down b.down c.down
      smul_left := fun a b c => inner_smul_left a.down b.down c }
  let e : @LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ H (ULift.{u} H)
      _ instN.toSeminormedAddCommGroup _ instI.toModule :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  exact ⟨ULift.{u} H, instN, instI, inferInstance, ⟨e⟩⟩

/-! ### Part II: The closed-form staggered `2 × 2` block counterexample on `ℓ²(ℕ, ℂ)` -/

private abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2

private def aCoeff (k : ℕ) : ℝ := (4 : ℝ) ^ (k + 1) - 3

private def dCoeff (k : ℕ) : ℝ := (4 : ℝ) ^ (k + 1) - 2

private def bCoeff (k : ℕ) : ℝ := 2 * ((4 : ℝ) ^ (k + 1) - 1)

private lemma coeff_identities :
    1 + aCoeff 0 ^ 2 - aCoeff 0 * dCoeff 0 = 0 ∧
      (∀ k : ℕ, 2 * (1 + dCoeff k ^ 2 - aCoeff k * dCoeff k) = bCoeff k) ∧
      (∀ k : ℕ, 2 * bCoeff k + 1 + aCoeff (k + 1) ^ 2 - aCoeff (k + 1) * dCoeff (k + 1) = 0) ∧
      (∀ k : ℕ, 0 < aCoeff k ∧ 0 < dCoeff k ∧ 0 < bCoeff k) := by
  refine ⟨by norm_num [aCoeff, dCoeff], fun k => by unfold aCoeff dCoeff bCoeff; ring,
    fun k => by unfold aCoeff dCoeff bCoeff; ring, fun k => ?_⟩
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  unfold aCoeff dCoeff bCoeff
  exact ⟨by linarith, by linarith, by linarith⟩

private def zBlock (k : ℕ) (x : ℕ → ℂ) : ℂ :=
  (aCoeff k : ℂ) * x (2 * k) + I * (dCoeff k : ℂ) * x (2 * k + 1)

private def rawP (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then (aCoeff (n / 2) : ℂ) * zBlock (n / 2) x
  else -I * (dCoeff (n / 2) : ℂ) * zBlock (n / 2) x

private def rawA (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => -I * (bCoeff (n / 2) : ℂ) * x (if n % 2 = 0 then n + 2 else n)

private lemma rawP_even (x : ℕ → ℂ) (k : ℕ) :
    rawP x (2 * k) = (aCoeff k : ℂ) * zBlock k x := by
  simp [rawP]

private lemma rawP_odd (x : ℕ → ℂ) (k : ℕ) :
    rawP x (2 * k + 1) = -I * (dCoeff k : ℂ) * zBlock k x := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [rawP, hmod, hdiv]

private lemma rawA_zero (x : ℕ → ℂ) : rawA x 0 = 0 := rfl

private lemma rawA_odd (x : ℕ → ℂ) (k : ℕ) :
    rawA x (2 * k + 1) = -I * (bCoeff k : ℂ) * x (2 * k + 2) := by
  simp [rawA]

private lemma rawA_even_succ (x : ℕ → ℂ) (k : ℕ) :
    rawA x (2 * k + 2) = -I * (bCoeff k : ℂ) * x (2 * k + 1) := by
  change rawA x ((2 * k + 1) + 1) = _
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [rawA, hmod, hdiv]

private lemma rawP_add (x y : ℕ → ℂ) : rawP (x + y) = rawP x + rawP y := by
  ext n; dsimp [rawP, zBlock]; split_ifs <;> ring

private lemma rawP_smul (c : ℂ) (x : ℕ → ℂ) : rawP (c • x) = c • rawP x := by
  ext n; dsimp [rawP, zBlock]; split_ifs <;> ring

private lemma rawA_add (x y : ℕ → ℂ) : rawA (x + y) = rawA x + rawA y := by
  ext (_ | n)
  · simp [rawA]
  · simp only [rawA, Pi.add_apply, mul_add]

private lemma rawA_smul (c : ℂ) (x : ℕ → ℂ) : rawA (c • x) = c • rawA x := by
  ext (_ | n)
  · simp [rawA]
  · simp only [rawA, Pi.smul_apply, smul_eq_mul]; ring

/-- Block symmetry and positivity of `rawP` on `{2k, 2k + 1}`. -/
private lemma rawP_block_inner (x y : ℕ → ℂ) (k : ℕ) :
    conj (x (2 * k)) * rawP y (2 * k) + conj (x (2 * k + 1)) * rawP y (2 * k + 1) =
      conj (zBlock k x) * zBlock k y ∧
    conj (x (2 * k)) * rawP y (2 * k) + conj (x (2 * k + 1)) * rawP y (2 * k + 1) =
      conj (rawP x (2 * k)) * y (2 * k) + conj (rawP x (2 * k + 1)) * y (2 * k + 1) := by
  have h1 : conj (x (2 * k)) * rawP y (2 * k) + conj (x (2 * k + 1)) * rawP y (2 * k + 1) =
      conj (zBlock k x) * zBlock k y := by
    simp only [rawP_even, rawP_odd, zBlock, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h2 : conj (rawP x (2 * k)) * y (2 * k) + conj (rawP x (2 * k + 1)) * y (2 * k + 1) =
      conj (zBlock k x) * zBlock k y := by
    simp only [rawP_even, rawP_odd, zBlock, map_add, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  exact ⟨h1, h1.trans h2.symm⟩

/-- Block skew-symmetry of `rawA` on `{2k + 1, 2k + 2}`. -/
private lemma rawA_block_inner (x y : ℕ → ℂ) (k : ℕ) :
    conj (x (2 * k + 1)) * rawA y (2 * k + 1) + conj (x (2 * k + 2)) * rawA y (2 * k + 2) =
      -(conj (rawA x (2 * k + 1)) * y (2 * k + 1) +
        conj (rawA x (2 * k + 2)) * y (2 * k + 2)) := by
  simp only [rawA_odd, rawA_even_succ, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    neg_neg]
  ring

private lemma memℓp_of_eventually_zero {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n ≥ N, f n = 0) :
    Memℓp f 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_)
  have h0 : f n = 0 := hf n (not_lt.mp (Finset.mem_range.not.mp hn))
  simp [h0]

/-- Prefix truncation `truncSeq M x n = if n < M then x n else 0`. -/
private def truncSeq (M : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < M then x n else 0

private noncomputable def truncLp (M : ℕ) (x : H2) : H2 :=
  ⟨truncSeq M x, memℓp_of_eventually_zero fun _ hn => if_neg (not_lt.mpr hn)⟩

private lemma tendsto_truncLp (x : H2) : Tendsto (fun M => truncLp M x) atTop (𝓝 x) := by
  have hsum : HasSum (fun n : ℕ => lp.single 2 n (x n)) x :=
    lp.hasSum_single ENNReal.ofNat_ne_top x
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, lp.single (E := fun _ : ℕ => ℂ) 2 n (x n) =
      truncLp M x := fun M => by
    ext k
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.single_apply, Pi.single_apply, truncLp, truncSeq]
    by_cases hk : k < M
    · rw [Finset.sum_eq_single k
        (fun b _ hb => if_neg (Ne.symm hb))
        (fun h => (h (Finset.mem_range.mpr hk)).elim), if_pos rfl, if_pos hk]
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)
  simpa only [hpart] using hsum.tendsto_sum_nat

private lemma rawP_trunc_even (x : ℕ → ℂ) (N : ℕ) :
    rawP (truncSeq (2 * N) x) = truncSeq (2 * N) (rawP x) := by
  ext n
  have h0 : n / 2 < N ↔ n < 2 * N := by omega
  have h1 : 2 * (n / 2) < 2 * N ↔ n < 2 * N := by omega
  have h2 : 2 * (n / 2) + 1 < 2 * N ↔ n < 2 * N := by omega
  by_cases hn : n < 2 * N
  · simp only [rawP, zBlock, truncSeq, if_pos hn, if_pos (h1.mpr hn), if_pos (h2.mpr hn)]
  · simp only [rawP, zBlock, truncSeq, if_neg hn, if_neg (h1.not.mpr hn), if_neg (h2.not.mpr hn),
      mul_zero, add_zero, ite_self]

private lemma rawA_trunc_odd (x : ℕ → ℂ) (N : ℕ) :
    rawA (truncSeq (2 * N + 1) x) = truncSeq (2 * N + 1) (rawA x) := by
  ext (_ | n)
  · simp [rawA, truncSeq]
  · by_cases he : n % 2 = 0
    · have hiff : n + 2 < 2 * N + 1 ↔ n + 1 < 2 * N + 1 := by omega
      by_cases hn : n + 1 < 2 * N + 1
      · simp [rawA, truncSeq, he, hn, hiff.mpr hn]
      · simp [rawA, truncSeq, he, hn, hiff.not.mpr hn]
    · have hiff : n < 2 * N + 1 ↔ n + 1 < 2 * N + 1 := by omega
      by_cases hn : n + 1 < 2 * N + 1
      · simp [rawA, truncSeq, he, hn, hiff.mpr hn]
      · simp [rawA, truncSeq, he, hn, hiff.not.mpr hn]

/-- The unbounded positive self-adjoint operator `P` on `H2 = ℓ²(ℕ, ℂ)`. -/
private noncomputable def opP : H2 →ₗ.[ℂ] H2 where
  domain :=
    { carrier := {x : H2 | Memℓp (rawP x) 2}
      zero_mem' := by
        refine memℓp_of_eventually_zero (N := 0) fun n _ => ?_
        simp [rawP, zBlock]
      add_mem' := fun {x y} hx hy => by
        change Memℓp (rawP ((x + y : H2) : ℕ → ℂ)) 2
        rw [show rawP ((x + y : H2) : ℕ → ℂ) = rawP x + rawP y from rawP_add x y]
        exact hx.add hy
      smul_mem' := fun c {x} hx => by
        change Memℓp (rawP ((c • x : H2) : ℕ → ℂ)) 2
        rw [show rawP ((c • x : H2) : ℕ → ℂ) = c • rawP x from rawP_smul c x]
        exact hx.const_smul c }
  toFun :=
    { toFun := fun x => ⟨rawP (x : H2), x.2⟩
      map_add' := fun x y => by ext n; exact congr_fun (rawP_add _ _) n
      map_smul' := fun c x => by ext n; exact congr_fun (rawP_smul c _) n }

/-- The unbounded skew-adjoint operator `A` on `H2 = ℓ²(ℕ, ℂ)`. -/
private noncomputable def opA : H2 →ₗ.[ℂ] H2 where
  domain :=
    { carrier := {x : H2 | Memℓp (rawA x) 2}
      zero_mem' := by
        refine memℓp_of_eventually_zero (N := 0) fun n _ => ?_
        cases n <;> simp [rawA]
      add_mem' := fun {x y} hx hy => by
        change Memℓp (rawA ((x + y : H2) : ℕ → ℂ)) 2
        rw [show rawA ((x + y : H2) : ℕ → ℂ) = rawA x + rawA y from rawA_add x y]
        exact hx.add hy
      smul_mem' := fun c {x} hx => by
        change Memℓp (rawA ((c • x : H2) : ℕ → ℂ)) 2
        rw [show rawA ((c • x : H2) : ℕ → ℂ) = c • rawA x from rawA_smul c x]
        exact hx.const_smul c }
  toFun :=
    { toFun := fun x => ⟨rawA (x : H2), x.2⟩
      map_add' := fun x y => by ext n; exact congr_fun (rawA_add _ _) n
      map_smul' := fun c x => by ext n; exact congr_fun (rawA_smul c _) n }

private lemma truncLp_mem_core (M : ℕ) (x : H2) :
    truncLp M x ∈ (opA.domain ⊓ opP.domain : Submodule ℂ H2) := by
  refine ⟨?_, ?_⟩
  · refine memℓp_of_eventually_zero (N := M + 2) fun n hn => ?_
    cases n with
    | zero => rfl
    | succ m =>
      change -I * (bCoeff (m / 2) : ℂ) * truncSeq M x (if m % 2 = 0 then m + 2 else m) = 0
      have hge : M ≤ (if m % 2 = 0 then m + 2 else m) := by split_ifs <;> omega
      simp [truncSeq, not_lt.mpr hge]
  · refine memℓp_of_eventually_zero (N := 2 * M + 2) fun n hn => ?_
    change rawP (truncSeq M x) n = 0
    have h1 : ¬ (2 * (n / 2) < M) := by omega
    have h2 : ¬ (2 * (n / 2) + 1 < M) := by omega
    simp [rawP, zBlock, truncSeq, h1, h2]

private lemma single_mem_core (n : ℕ) (c : ℂ) :
    lp.single (E := fun _ : ℕ => ℂ) 2 n c ∈ (opA.domain ⊓ opP.domain : Submodule ℂ H2) := by
  have heq : lp.single (E := fun _ : ℕ => ℂ) 2 n c =
      truncLp (n + 1) (lp.single (E := fun _ : ℕ => ℂ) 2 n c) := by
    ext k
    simp only [truncLp, truncSeq, lp.single_apply, Pi.single_apply]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
  rw [heq]
  exact truncLp_mem_core (n + 1) _

private lemma dense_core : Dense (((opA.domain ⊓ opP.domain : Submodule ℂ H2) : Set H2)) :=
  fun x => mem_closure_of_tendsto (tendsto_truncLp x)
    (Eventually.of_forall fun M => truncLp_mem_core M x)

private lemma dense_opA : Dense (opA.domain : Set H2) :=
  dense_core.mono fun _ hx => hx.1

private lemma dense_opP : Dense (opP.domain : Set H2) :=
  dense_core.mono fun _ hx => hx.2

private lemma inner_H2_tendsto_range (x y : H2) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, conj (x n) * y n) atTop (𝓝 (inner ℂ x y)) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) x y).tendsto_sum_nat
  refine h.congr fun N => Finset.sum_congr rfl fun n _ => ?_
  simp only [RCLike.inner_apply, mul_comm]

private lemma inner_single_left (n : ℕ) (y : H2) :
    inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n 1) y = y n := by
  let e1 : H2 := lp.single 2 n 1
  have h := (lp.hasSum_inner (𝕜 := ℂ) e1 y).tsum_eq.symm
  rw [h, tsum_eq_single n]
  · simp [e1]
  · intro k hk; simp [e1, lp.single_apply, hk]

private lemma inner_single_right (x : H2) (n : ℕ) :
    inner ℂ x (lp.single (E := fun _ : ℕ => ℂ) 2 n 1) = conj (x n) := by
  rw [← inner_conj_symm, inner_single_left]

private lemma sum_range_two_mul (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), f n =
      ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma sum_range_two_mul_succ (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N + 1), f n =
      f 0 + ∑ k ∈ Finset.range N, (f (2 * k + 1) + f (2 * k + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `opP` is positive: `0 ≤ Re ⟪x, opP x⟫_ℂ` for all `x ∈ opP.domain`. -/
private lemma opP_nonneg (x : opP.domain) :
    0 ≤ RCLike.re (inner ℂ (x : H2) (opP x)) := by
  have ht : Tendsto
      (fun N : ℕ => RCLike.re (∑ n ∈ Finset.range (2 * N), conj ((x : H2) n) * (opP x) n))
      atTop (𝓝 (RCLike.re (inner ℂ (x : H2) (opP x)))) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((inner_H2_tendsto_range (x : H2) (opP x)).comp
        (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
  refine ge_of_tendsto ht (Eventually.of_forall fun N => ?_)
  rw [sum_range_two_mul]
  have hsum : ∀ k : ℕ,
      RCLike.re (conj ((x : H2) (2 * k)) * (opP x) (2 * k) +
        conj ((x : H2) (2 * k + 1)) * (opP x) (2 * k + 1)) = ‖zBlock k (x : H2)‖ ^ 2 := by
    intro k
    change RCLike.re (conj ((x : H2) (2 * k)) * rawP (x : H2) (2 * k) +
      conj ((x : H2) (2 * k + 1)) * rawP (x : H2) (2 * k + 1)) = _
    rw [(rawP_block_inner (x : H2) (x : H2) k).1, Complex.conj_mul', ← Complex.ofReal_pow,
      RCLike.re_to_complex, Complex.ofReal_re]
  rw [map_sum]
  exact Finset.sum_nonneg fun k _ => by rw [hsum k]; positivity

/-- `opP` is self-adjoint: `opP.adjoint = opP`. -/
private lemma opP_selfAdjoint : opP.adjoint = opP := by
  have hsym : opP.IsFormalAdjoint opP := fun x y => by
    have hL := (inner_H2_tendsto_range (opP x) (y : H2)).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have hR := (inner_H2_tendsto_range (x : H2) (opP y)).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    refine tendsto_nhds_unique hL (hR.congr fun N => ?_)
    dsimp only [Function.comp_def]
    rw [sum_range_two_mul, sum_range_two_mul]
    exact Finset.sum_congr rfl fun k _ => (rawP_block_inner (x : H2) (y : H2) k).2
  refine (linearPMap_eq_of_le_of_domain_le (hsym.le_adjoint dense_opP) ?_).symm
  intro y hy
  let w : H2 := opP.adjoint ⟨y, hy⟩
  have hcoord : ∀ n : ℕ, w n = rawP y n := fun n => by
    let en : opP.domain := ⟨lp.single 2 n 1, (single_mem_core n 1).2⟩
    have hpair : inner ℂ w (en : H2) = inner ℂ y (opP en) :=
      opP.adjoint_isFormalAdjoint dense_opP ⟨y, hy⟩ en
    rw [inner_single_right] at hpair
    have hval : inner ℂ y (opP en) = conj (rawP y n) := by
      let k := n / 2
      have hsup : ∀ m : ℕ, m ∉ ({2 * k, 2 * k + 1} : Finset ℕ) → (opP en) m = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hmk : m / 2 ≠ k := by omega
        have h1 : 2 * (m / 2) ≠ n := by omega
        have h2 : 2 * (m / 2) + 1 ≠ n := by omega
        change rawP (en : H2) m = 0
        have hz : zBlock (m / 2) (en : H2) = 0 := by
          simp [zBlock, en, lp.single_apply, h1, h2]
        simp [rawP, hz]
      rw [← (lp.hasSum_inner (𝕜 := ℂ) y (opP en)).tsum_eq,
        tsum_eq_sum fun m hm => by simp [hsup m hm],
        Finset.sum_pair (by omega : 2 * k ≠ 2 * k + 1)]
      have hpr : inner ℂ (y (2 * k)) ((opP en) (2 * k)) +
          inner ℂ (y (2 * k + 1)) ((opP en) (2 * k + 1)) =
          conj (rawP y (2 * k)) * (en : H2) (2 * k) +
            conj (rawP y (2 * k + 1)) * (en : H2) (2 * k + 1) := by
        rw [← (rawP_block_inner y (en : H2) k).2]
        simp only [RCLike.inner_apply]
        change rawP (en : H2) (2 * k) * conj (y (2 * k)) +
          rawP (en : H2) (2 * k + 1) * conj (y (2 * k + 1)) = _
        ring
      rw [hpr]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have hkj : k = j := by omega
        simp [en, hkj, lp.single_apply]
      · have hkj : k = j := by omega
        simp [en, hkj, lp.single_apply]
    exact star_injective (hpair.trans hval)
  change Memℓp (rawP y) 2
  have heq : rawP y = (w : ℕ → ℂ) := funext fun n => (hcoord n).symm
  rw [heq]
  exact w.2

/-- `opA` is skew-adjoint: `opA.adjoint = -opA`. -/
private lemma opA_skewAdjoint : opA.adjoint = -opA := by
  have hskew : opA.IsFormalAdjoint (-opA) := fun x y => by
    have hodd : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
    have hL := (inner_H2_tendsto_range (opA x) (y : H2)).comp hodd
    have hR := (inner_H2_tendsto_range (x : H2) ((-opA) y)).comp hodd
    refine tendsto_nhds_unique hL (hR.congr fun N => ?_)
    dsimp only [Function.comp_def]
    rw [sum_range_two_mul_succ, sum_range_two_mul_succ]
    have h0L : conj ((opA x) 0) * (y : H2) 0 = 0 := by
      change conj (rawA (x : H2) 0) * (y : H2) 0 = 0; simp [rawA]
    have h0R : conj ((x : H2) 0) * ((-opA) y) 0 = 0 := by
      change conj ((x : H2) 0) * (-(rawA (y : H2) 0)) = 0; simp [rawA]
    rw [h0L, h0R, zero_add, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    change conj (x.1 (2 * k + 1)) * (-rawA y.1 (2 * k + 1)) +
        conj (x.1 (2 * k + 2)) * (-rawA y.1 (2 * k + 2)) =
      conj (rawA x.1 (2 * k + 1)) * y.1 (2 * k + 1) +
        conj (rawA x.1 (2 * k + 2)) * y.1 (2 * k + 2)
    have hb := rawA_block_inner x.1 y.1 k
    linear_combination -hb
  refine (linearPMap_eq_of_le_of_domain_le (hskew.le_adjoint dense_opA) ?_).symm
  intro y hy
  let w : H2 := opA.adjoint ⟨y, hy⟩
  have hcoord : ∀ n : ℕ, w n = -rawA y n := fun n => by
    let en : opA.domain := ⟨lp.single 2 n 1, (single_mem_core n 1).1⟩
    have hpair : inner ℂ w (en : H2) = inner ℂ y (opA en) :=
      opA.adjoint_isFormalAdjoint dense_opA ⟨y, hy⟩ en
    rw [inner_single_right] at hpair
    have hval : inner ℂ y (opA en) = conj (-rawA y n) := by
      cases n with
      | zero =>
        have hzero : opA en = 0 := by
          ext (_ | m)
          · rfl
          · change -I * (bCoeff (m / 2) : ℂ) *
              (en : H2) (if m % 2 = 0 then m + 2 else m) = 0
            have hne : (if m % 2 = 0 then m + 2 else m) ≠ 0 := by split_ifs <;> omega
            simp [en, lp.single_apply, hne]
        rw [hzero, inner_zero_right]; simp [rawA]
      | succ m =>
        let p : ℕ := if m % 2 = 0 then m + 2 else m
        have hop : opA en = lp.single 2 p (-I * (bCoeff (m / 2) : ℂ)) := by
          ext (_ | j)
          · have hp0 : (0 : ℕ) ≠ p := by
              by_cases hm2 : m % 2 = 0
              · simp [p, hm2]
              · simp [p, hm2]; omega
            simp [lp.single_apply, hp0]; rfl
          · change -I * (bCoeff (j / 2) : ℂ) *
                (en : H2) (if j % 2 = 0 then j + 2 else j) =
              (lp.single (E := fun _ : ℕ => ℂ) 2 p (-I * (bCoeff (m / 2) : ℂ))) (j + 1)
            by_cases hjp : j + 1 = p
            · have hq : (if j % 2 = 0 then j + 2 else j) = m + 1 := by
                dsimp [p] at hjp; split_ifs at hjp ⊢ <;> omega
              have hd : j / 2 = m / 2 := by dsimp [p] at hjp; split_ifs at hjp <;> omega
              simp [en, hjp, hq, hd, lp.single_apply]
            · have hq : (if j % 2 = 0 then j + 2 else j) ≠ m + 1 := by
                dsimp [p] at hjp; split_ifs at hjp ⊢ <;> omega
              simp [en, hjp, hq, lp.single_apply]
        have hsingle_smul : lp.single (E := fun _ : ℕ => ℂ) 2 p (-I * (bCoeff (m / 2) : ℂ)) =
            (-I * (bCoeff (m / 2) : ℂ)) • lp.single (E := fun _ : ℕ => ℂ) 2 p 1 := by
          ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
            Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [hop, hsingle_smul, inner_smul_right, inner_single_right]
        simp only [rawA, p, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        ring
    exact star_injective (hpair.trans hval)
  change Memℓp (rawA y) 2
  have heq : rawA y = -(w : ℕ → ℂ) := funext fun n => by simp [hcoord n]
  rw [heq]
  exact w.2.neg

/-- Both `opA` and `opP` are unbounded operators on `H2`. -/
private lemma opA_unbounded : ¬ ∃ C : ℝ, ∀ x : opA.domain, ‖opA x‖ ≤ C * ‖(x : H2)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let x : opA.domain := ⟨lp.single 2 (2 * k + 1) 1, (single_mem_core (2 * k + 1) 1).1⟩
  have hx_norm : ‖(x : H2)‖ = 1 := by simp [x, lp.norm_single]
  have hle := hC x
  rw [hx_norm, mul_one] at hle
  have hcoord : bCoeff k ≤ ‖opA x‖ := by
    have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (opA x) (2 * k + 2)
    have h2 : ‖(opA x) (2 * k + 2)‖ = bCoeff k := by
      change ‖rawA (x : H2) (2 * k + 2)‖ = bCoeff k
      rw [rawA_even_succ]
      simp [x, abs_of_pos (coeff_identities.2.2.2 k).2.2]
    rwa [h2] at h1
  have hbk : (k : ℝ) ≤ bCoeff k := by
    have h4 : ∀ m : ℕ, (m : ℝ) + 2 ≤ (4 : ℝ) ^ (m + 1) := fun m => by
      induction m with
      | zero => norm_num
      | succ n ih => push_cast; rw [pow_succ]; linarith
    have := h4 k
    unfold bCoeff; linarith
  linarith

private lemma opP_unbounded : ¬ ∃ C : ℝ, ∀ x : opP.domain, ‖opP x‖ ≤ C * ‖(x : H2)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let x : opP.domain := ⟨lp.single 2 (2 * k) 1, (single_mem_core (2 * k) 1).2⟩
  have hx_norm : ‖(x : H2)‖ = 1 := by simp [x, lp.norm_single]
  have hle := hC x
  rw [hx_norm, mul_one] at hle
  have hcoord : aCoeff k ^ 2 ≤ ‖opP x‖ := by
    have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (opP x) (2 * k)
    have h2 : ‖(opP x) (2 * k)‖ = aCoeff k ^ 2 := by
      change ‖rawP (x : H2) (2 * k)‖ = aCoeff k ^ 2
      simp [rawP_even, zBlock, x, lp.single_apply,
        abs_of_pos (coeff_identities.2.2.2 k).1, sq]
    rwa [h2] at h1
  have hak : (k : ℝ) + 1 ≤ aCoeff k := by
    have h4 : ∀ m : ℕ, (m : ℝ) + 4 ≤ (4 : ℝ) ^ (m + 1) := fun m => by
      induction m with
      | zero => norm_num
      | succ n ih => push_cast; rw [pow_succ]; linarith
    have := h4 k
    unfold aCoeff; linarith
  nlinarith

/-- `opA.domain ⊓ opP.domain` is a core for `opP`. -/
private lemma opP_core : (opP.domRestrict (opA.domain ⊓ opP.domain)).closure = opP := by
  have hPc : opP.IsClosed := by
    rw [← opP_selfAdjoint]; exact opP.adjoint_isClosed dense_opP
  let P0 := opP.domRestrict (opA.domain ⊓ opP.domain)
  have hle : P0 ≤ opP := LinearPMap.domRestrict_le
  have hP0c : P0.IsClosable := hPc.isClosable.leIsClosable hle
  have hcl_le : P0.closure ≤ opP := by
    rw [← LinearPMap.le_graph_iff, ← hP0c.graph_closure_eq_closure_graph]
    exact hPc.submodule_topologicalClosure_eq ▸
      Submodule.topologicalClosure_mono (LinearPMap.le_graph_of_le hle)
  refine le_antisymm hcl_le ?_
  rw [← LinearPMap.le_graph_iff, ← hP0c.graph_closure_eq_closure_graph]
  rintro ⟨_, _⟩ hxy
  obtain ⟨u, rfl, rfl⟩ := opP.mem_graph_iff.mp hxy
  have hseq : ∀ N : ℕ,
      (truncLp (2 * N) (u : H2), truncLp (2 * N) (opP u)) ∈ (P0.graph : Set _) := by
    intro N
    have hmem : truncLp (2 * N) (u : H2) ∈ P0.domain := by
      rw [LinearPMap.domRestrict_domain]
      exact ⟨truncLp_mem_core (2 * N) (u : H2), (truncLp_mem_core (2 * N) (u : H2)).2⟩
    refine P0.mem_graph_iff.mpr ⟨⟨truncLp (2 * N) (u : H2), hmem⟩, rfl, ?_⟩
    ext n
    exact congr_fun (rawP_trunc_even (u : H2) N) n
  have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  exact mem_closure_of_tendsto
    (((tendsto_truncLp (u : H2)).comp h2).prodMk_nhds ((tendsto_truncLp (opP u)).comp h2))
    (Eventually.of_forall hseq)

/-- `opA.domain ⊓ opP.domain` is a core for `opA`. -/
private lemma opA_core : (opA.domRestrict (opA.domain ⊓ opP.domain)).closure = opA := by
  have hAc : opA.IsClosed := by
    have hneg : (-opA).IsClosed := by
      rw [← opA_skewAdjoint]; exact opA.adjoint_isClosed dense_opA
    have hpre : (opA.graph : Set (H2 × H2)) = (fun p : H2 × H2 => (p.1, -p.2)) ⁻¹'
        ((-opA).graph : Set (H2 × H2)) := by
      ext ⟨a, b⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage]
      exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, neg_inj.mpr (by simpa using h2)⟩,
        fun ⟨u, h1, h2⟩ => ⟨u, h1, neg_inj.mp h2⟩⟩
    change IsClosed (opA.graph : Set (H2 × H2))
    rw [hpre]
    exact hneg.preimage (continuous_fst.prodMk continuous_snd.neg)
  let A0 := opA.domRestrict (opA.domain ⊓ opP.domain)
  have hle : A0 ≤ opA := LinearPMap.domRestrict_le
  have hA0c : A0.IsClosable := hAc.isClosable.leIsClosable hle
  have hcl_le : A0.closure ≤ opA := by
    rw [← LinearPMap.le_graph_iff, ← hA0c.graph_closure_eq_closure_graph]
    exact hAc.submodule_topologicalClosure_eq ▸
      Submodule.topologicalClosure_mono (LinearPMap.le_graph_of_le hle)
  refine le_antisymm hcl_le ?_
  rw [← LinearPMap.le_graph_iff, ← hA0c.graph_closure_eq_closure_graph]
  rintro ⟨_, _⟩ hxy
  obtain ⟨u, rfl, rfl⟩ := opA.mem_graph_iff.mp hxy
  have hseq : ∀ N : ℕ,
      (truncLp (2 * N + 1) (u : H2), truncLp (2 * N + 1) (opA u)) ∈ (A0.graph : Set _) := by
    intro N
    have hmem : truncLp (2 * N + 1) (u : H2) ∈ A0.domain := by
      rw [LinearPMap.domRestrict_domain]
      exact ⟨truncLp_mem_core (2 * N + 1) (u : H2), (truncLp_mem_core (2 * N + 1) (u : H2)).1⟩
    refine A0.mem_graph_iff.mpr ⟨⟨truncLp (2 * N + 1) (u : H2), hmem⟩, rfl, ?_⟩
    ext n
    exact congr_fun (rawA_trunc_odd (u : H2) N) n
  have hodd : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
  exact mem_closure_of_tendsto
    (((tendsto_truncLp (u : H2)).comp hodd).prodMk_nhds ((tendsto_truncLp (opA u)).comp hodd))
    (Eventually.of_forall hseq)

/-- For skew-adjoint `A` and positive `P`, `Re ⟪x, (A - P) x⟫_ℂ ≤ 0` on `A.domain ⊓ P.domain`. -/
private lemma diff_dissipative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A P : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H))
    (hA : A.adjoint = -A) (hP : ∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x)))
    (x : (A - P).domain) :
    RCLike.re (inner ℂ (x : H) ((A - P) x)) ≤ 0 := by
  let xA : A.domain := ⟨(x : H), x.2.1⟩
  let xP : P.domain := ⟨(x : H), x.2.2⟩
  have hAre : RCLike.re (inner ℂ (x : H) (A xA)) = 0 := by
    have h1 : inner ℂ (A.adjoint ⟨(x : H), by rw [hA]; exact x.2.1⟩) (x : H) =
        inner ℂ (x : H) (A xA) :=
      A.adjoint_isFormalAdjoint hAd ⟨(x : H), by rw [hA]; exact x.2.1⟩ xA
    have h2 : A.adjoint ⟨(x : H), by rw [hA]; exact x.2.1⟩ = -A xA :=
      (le_of_eq hA).2 rfl
    rw [h2, inner_neg_left, ← inner_conj_symm] at h1
    have hre := congr_arg RCLike.re h1
    simp only [map_neg, RCLike.conj_re] at hre
    linarith
  have hsub : (A - P) x = A xA - P xP := rfl
  rw [hsub, inner_sub_right, map_sub, hAre, zero_sub, neg_nonpos]
  exact hP xP

/-! ### Part III: The closed-form deficiency vector `v ∈ ker(1 - T*)` -/

private noncomputable def defSeq (n : ℕ) : ℂ :=
  if n % 2 = 0 then ((2 : ℂ) ^ (n / 2))⁻¹ else I * ((2 : ℂ) ^ (n / 2))⁻¹

private lemma defSeq_even (k : ℕ) : defSeq (2 * k) = ((2 : ℂ) ^ k)⁻¹ := by simp [defSeq]

private lemma defSeq_odd (k : ℕ) : defSeq (2 * k + 1) = I * ((2 : ℂ) ^ k)⁻¹ := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [defSeq, hmod, hdiv]

private lemma memℓp_defSeq : Memℓp defSeq 2 := by
  refine memℓp_gen ?_
  have hle : ∀ n : ℕ, ‖defSeq n‖ ^ (2 : ℝ) ≤ ((1 / 2 : ℝ)) ^ (n / 2) := fun n => by
    rw [Real.rpow_two]
    have hnorm : ‖defSeq n‖ = ((2 : ℝ) ^ (n / 2))⁻¹ := by
      dsimp only [defSeq]; split_ifs <;> simp
    rw [hnorm, inv_pow, ← pow_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by norm_num)))
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpair : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n / 2)) := by
    refine summable_of_sum_range_le (fun _ => by positivity) (c := 2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ k)
      fun N => ?_
    calc ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n / 2)
        ≤ ∑ n ∈ Finset.range (2 * N), (1 / 2 : ℝ) ^ (n / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      _ = 2 * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
              Finset.sum_range_succ]
            have hd : (2 * m + 1) / 2 = m := by omega
            simp only [Nat.mul_div_cancel_left m (by norm_num : 0 < 2), hd]
            ring
      _ ≤ 2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (hgeom.sum_le_tsum (Finset.range N) fun _ _ => by positivity) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hle hpair

private noncomputable def defVec : H2 := ⟨defSeq, memℓp_defSeq⟩

private lemma defVec_ne_zero : defVec ≠ 0 := fun h => by
  have h0 : defVec 0 = 0 := by rw [h]; rfl
  simp [defVec, defSeq] at h0

/-- Exact squared norm `‖defVec‖ ^ 2 = 8 / 3`. -/
private lemma defVec_norm_sq : ‖defVec‖ ^ 2 = 8 / 3 := by
  have h1 : ‖defVec‖ ^ 2 = RCLike.re (inner ℂ defVec defVec) :=
    @norm_sq_eq_re_inner ℂ H2 _ _ _ defVec
  rw [h1]
  have ht := RCLike.continuous_re.continuousAt.tendsto.comp
    ((inner_H2_tendsto_range defVec defVec).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
  have hterm : ∀ N : ℕ,
      RCLike.re (∑ n ∈ Finset.range (2 * N), conj (defVec n) * defVec n) =
        2 * ∑ k ∈ Finset.range N, ((1 / 4 : ℝ)) ^ k := fun N => by
    rw [sum_range_two_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change RCLike.re (conj (defSeq (2 * k)) * defSeq (2 * k) +
      conj (defSeq (2 * k + 1)) * defSeq (2 * k + 1)) = 2 * (1 / 4 : ℝ) ^ k
    rw [defSeq_even, defSeq_odd]
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_I, Complex.conj_ofNat, RCLike.re_to_complex]
    have hmul : (I * ((2 : ℂ) ^ k)⁻¹) = I * ((2 : ℂ) ^ k)⁻¹ := rfl
    have heq : (((2 : ℂ) ^ k)⁻¹ * ((2 : ℂ) ^ k)⁻¹ +
        (-I * ((2 : ℂ) ^ k)⁻¹) * (I * ((2 : ℂ) ^ k)⁻¹)) =
        (((2 * (1 / 4 : ℝ) ^ k : ℝ) : ℂ)) := by
      have hI : (-I) * I = (1 : ℂ) := by simp
      push_cast
      rw [show (-I * ((2 : ℂ) ^ k)⁻¹) * (I * ((2 : ℂ) ^ k)⁻¹) =
        ((-I) * I) * (((2 : ℂ) ^ k)⁻¹ * ((2 : ℂ) ^ k)⁻¹) by ring, hI, one_mul, ← two_mul,
        ← mul_inv, ← mul_pow, one_div, inv_pow]
      norm_num
    rw [heq, Complex.ofReal_re]
  have hgeom : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) ((1 - 1 / 4 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim :
      Tendsto (fun N : ℕ => 2 * ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k) atTop (𝓝 (8 / 3)) := by
    have : 2 * (1 - 1 / 4 : ℝ)⁻¹ = 8 / 3 := by norm_num
    rw [← this]
    exact hgeom.tendsto_sum_nat.const_mul 2
  exact tendsto_nhds_unique (ht.congr fun N => hterm N) hlim

/-- Formal adjoint equation `defSeq n + rawA defSeq n + rawP defSeq n = 0` for all `n : ℕ`. -/
private lemma defSeq_formal_kernel (n : ℕ) :
    defSeq n + rawA defSeq n + rawP defSeq n = 0 := by
  obtain ⟨h0, hodd, heven, -⟩ := coeff_identities
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero =>
      rw [defSeq_even, rawP_even, zBlock, defSeq_even, defSeq_odd]
      simp only [Nat.mul_zero, rawA_zero, pow_zero, inv_one, mul_one, add_zero]
      have hII : (I : ℂ) * I = -1 := Complex.I_mul_I
      calc (1 : ℂ) + (aCoeff 0 : ℂ) * ((aCoeff 0 : ℂ) + I * (dCoeff 0 : ℂ) * I)
          = (1 : ℂ) + (aCoeff 0 : ℂ) ^ 2 + (aCoeff 0 : ℂ) * (dCoeff 0 : ℂ) * (I * I) := by ring
        _ = ((1 + aCoeff 0 ^ 2 - aCoeff 0 * dCoeff 0 : ℝ) : ℂ) := by rw [hII]; push_cast; ring
        _ = 0 := by rw [h0, Complex.ofReal_zero]
    | succ m =>
      have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2m1 : 2 * (m + 1) + 1 = 2 * (m + 1) + 1 := rfl
      rw [h2m, rawA_even_succ, ← h2m, defSeq_even, rawP_even, zBlock, defSeq_even, defSeq_odd,
        defSeq_odd]
      have hpow : ((2 : ℂ) ^ m)⁻¹ = 2 * ((2 : ℂ) ^ (m + 1))⁻¹ := by
        rw [pow_succ, mul_inv]; ring
      rw [hpow]
      have hII : (I : ℂ) * I = -1 := Complex.I_mul_I
      have hlin := heven m
      calc ((2 : ℂ) ^ (m + 1))⁻¹ +
            -I * (bCoeff m : ℂ) * (I * (2 * ((2 : ℂ) ^ (m + 1))⁻¹)) +
            (aCoeff (m + 1) : ℂ) *
              ((aCoeff (m + 1) : ℂ) * ((2 : ℂ) ^ (m + 1))⁻¹ +
                I * (dCoeff (m + 1) : ℂ) * (I * ((2 : ℂ) ^ (m + 1))⁻¹))
          = ((2 : ℂ) ^ (m + 1))⁻¹ * (1 - 2 * (bCoeff m : ℂ) * (I * I) +
              (aCoeff (m + 1) : ℂ) ^ 2 +
              (aCoeff (m + 1) : ℂ) * (dCoeff (m + 1) : ℂ) * (I * I)) := by ring
        _ = ((2 : ℂ) ^ (m + 1))⁻¹ *
              ((2 * bCoeff m + 1 + aCoeff (m + 1) ^ 2 -
                aCoeff (m + 1) * dCoeff (m + 1) : ℝ) : ℂ) := by rw [hII]; push_cast; ring
        _ = 0 := by rw [hlin, Complex.ofReal_zero, mul_zero]
  · rw [defSeq_odd, rawA_odd, rawP_odd, zBlock, defSeq_even, defSeq_odd,
      show 2 * k + 2 = 2 * (k + 1) by omega, defSeq_even]
    have hpow : ((2 : ℂ) ^ (k + 1))⁻¹ = ((2 : ℂ) ^ k)⁻¹ * (2 : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hpow]
    have hII : (I : ℂ) * I = -1 := Complex.I_mul_I
    have hlin := hodd k
    calc I * ((2 : ℂ) ^ k)⁻¹ +
          -I * (bCoeff k : ℂ) * (((2 : ℂ) ^ k)⁻¹ * (2 : ℂ)⁻¹) +
          -I * (dCoeff k : ℂ) *
            ((aCoeff k : ℂ) * ((2 : ℂ) ^ k)⁻¹ + I * (dCoeff k : ℂ) * (I * ((2 : ℂ) ^ k)⁻¹))
        = I * ((2 : ℂ) ^ k)⁻¹ * (2 : ℂ)⁻¹ *
            (2 - (bCoeff k : ℂ) - 2 * (aCoeff k : ℂ) * (dCoeff k : ℂ) -
              2 * (dCoeff k : ℂ) ^ 2 * (I * I)) := by ring
      _ = I * ((2 : ℂ) ^ k)⁻¹ * (2 : ℂ)⁻¹ *
            ((2 * (1 + dCoeff k ^ 2 - aCoeff k * dCoeff k) - bCoeff k : ℝ) : ℂ) := by
          rw [hII]; push_cast; ring
      _ = 0 := by rw [hlin, sub_self, Complex.ofReal_zero, mul_zero]

/-- Conversely, every formal solution of `w n + rawA w n + rawP w n = 0` is a scalar multiple of
`defSeq`. -/
private lemma eq_smul_defSeq_of_formal_kernel (w : ℕ → ℂ)
    (hw : ∀ n : ℕ, w n + rawA w n + rawP w n = 0) :
    ∀ n : ℕ, w n = w 0 * defSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [defSeq]
    | succ m =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · -- `n = 2k + 1`: determined by the equation at `2k`.
        have heq_w := hw (2 * k)
        have heq_v := congr_arg (w 0 * ·) (defSeq_formal_kernel (2 * k))
        rw [mul_zero] at heq_v
        have hdiff : rawP w (2 * k) - w 0 * rawP defSeq (2 * k) = 0 := by
          cases k with
          | zero =>
            rw [defSeq_even] at heq_v
            simp only [Nat.mul_zero, rawA_zero, add_zero, pow_zero, inv_one] at heq_w heq_v
            linear_combination heq_w - heq_v
          | succ j =>
            have hw0 := ih (2 * (j + 1)) (by omega)
            have hw1 := ih (2 * j + 1) (by omega)
            have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
            rw [h2j, rawA_even_succ, ← h2j, hw0, hw1] at heq_w
            rw [h2j, rawA_even_succ, ← h2j] at heq_v
            linear_combination heq_w - heq_v
        rw [rawP_even, rawP_even, zBlock, zBlock, ih (2 * k) (by omega)] at hdiff
        have hfac : I * (aCoeff k : ℂ) * (dCoeff k : ℂ) *
            (w (2 * k + 1) - w 0 * defSeq (2 * k + 1)) = 0 := by
          linear_combination hdiff
        obtain ⟨hak, hdk, -⟩ := coeff_identities.2.2.2 k
        have hcoef : I * (aCoeff k : ℂ) * (dCoeff k : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hak.ne'))
            (Complex.ofReal_ne_zero.mpr hdk.ne')
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)
      · -- `n = 2k + 2`: determined by the equation at `2k + 1`.
        have heq_w := hw (2 * k + 1)
        have heq_v := congr_arg (w 0 * ·) (defSeq_formal_kernel (2 * k + 1))
        rw [mul_zero] at heq_v
        have hw0 := ih (2 * k) (by omega)
        have hw1 := ih (2 * k + 1) (by omega)
        rw [rawA_odd, rawP_odd, zBlock, hw0, hw1] at heq_w
        rw [rawA_odd, rawP_odd, zBlock] at heq_v
        have hfac : (-I * (bCoeff k : ℂ)) * (w (2 * k + 2) - w 0 * defSeq (2 * k + 2)) = 0 := by
          linear_combination heq_w - heq_v
        have hbk := (coeff_identities.2.2.2 k).2.2
        have hcoef : -I * (bCoeff k : ℂ) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hbk.ne')
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)

/-- Exact finite-sum boundary telescoping identity on `[0, 2(M + 1))`:
`∑_{n < 2(M+1)} conj(v_n) (u_n - rawA u n + rawP u n) =
  -conj(v_{2M+1}) rawA u (2M+1) + conj(v_{2M+2}) rawA u (2M+2)`. -/
private lemma partial_sum_boundary (u : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * (u n - rawA u n + rawP u n) =
      -conj (defSeq (2 * M + 1)) * rawA u (2 * M + 1) +
        conj (defSeq (2 * M + 2)) * rawA u (2 * M + 2) := by
  have hP_sum : ∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * rawP u n =
      ∑ n ∈ Finset.range (2 * (M + 1)), conj (rawP defSeq n) * u n := by
    rw [sum_range_two_mul, sum_range_two_mul]
    exact Finset.sum_congr rfl fun k _ => (rawP_block_inner defSeq u k).2
  have hA_sum : ∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * rawA u n =
      -(∑ n ∈ Finset.range (2 * (M + 1)), conj (rawA defSeq n) * u n) +
        conj (defSeq (2 * M + 1)) * rawA u (2 * M + 1) -
        conj (defSeq (2 * M + 2)) * rawA u (2 * M + 2) := by
    have hsplit : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ (n := 2 * M + 1),
      Finset.sum_range_succ (n := 2 * M + 1), sum_range_two_mul_succ, sum_range_two_mul_succ]
    have h0a : conj (defSeq 0) * rawA u 0 = 0 := by simp [rawA]
    have h0b : conj (rawA defSeq 0) * u 0 = 0 := by simp [rawA]
    have hmid : ∑ k ∈ Finset.range M,
        (conj (defSeq (2 * k + 1)) * rawA u (2 * k + 1) +
          conj (defSeq (2 * k + 2)) * rawA u (2 * k + 2)) =
      -(∑ k ∈ Finset.range M,
        (conj (rawA defSeq (2 * k + 1)) * u (2 * k + 1) +
          conj (rawA defSeq (2 * k + 2)) * u (2 * k + 2))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => rawA_block_inner defSeq u k
    have htail : conj (rawA defSeq (2 * M + 1)) * u (2 * M + 1) =
        -conj (defSeq (2 * M + 2)) * rawA u (2 * M + 2) := by
      simp only [rawA_odd, rawA_even_succ, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        neg_neg]
      ring
    rw [h0a, h0b, zero_add, zero_add, hmid, htail]
    ring
  have htot : ∑ n ∈ Finset.range (2 * (M + 1)),
      conj (defSeq n) * (u n - rawA u n + rawP u n) =
      (∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * u n) -
        (∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * rawA u n) +
        (∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * rawP u n) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hker : ∑ n ∈ Finset.range (2 * (M + 1)),
      conj (defSeq n + rawA defSeq n + rawP defSeq n) * u n = 0 :=
    Finset.sum_eq_zero fun n _ => by rw [defSeq_formal_kernel, map_zero, zero_mul]
  have hker' : (∑ n ∈ Finset.range (2 * (M + 1)), conj (defSeq n) * u n) +
      (∑ n ∈ Finset.range (2 * (M + 1)), conj (rawA defSeq n) * u n) +
      (∑ n ∈ Finset.range (2 * (M + 1)), conj (rawP defSeq n) * u n) = 0 := by
    rw [← hker, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [map_add]; ring
  rw [htot, hP_sum, hA_sum]
  linear_combination hker'

/-- Exact orthogonality `⟪defVec, (x : H2) - (opA - opP).closure x⟫_ℂ = 0` on the entire strong-sum
domain, and exact 1-dimensional characterization of `(range (1 - (opA - opP).closure))ᗮ`. -/
private lemma defVec_orth_range :
    (∀ x : (opA - opP).closure.domain,
      inner ℂ defVec ((x : H2) - (opA - opP).closure x) = 0) ∧
    (∀ w : H2,
      (∀ x : (opA - opP).closure.domain, inner ℂ w ((x : H2) - (opA - opP).closure x) = 0) ↔
        ∃ c : ℂ, w = c • defVec) := by
  have horth_core : ∀ u : (opA - opP).domain, inner ℂ defVec ((u : H2) - (opA - opP) u) = 0 := by
    intro u
    let uA : opA.domain := ⟨(u : H2), u.2.1⟩
    let idx : ℕ → ℕ := fun M => 2 * (M + 1)
    have hidx : Tendsto idx atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by dsimp [idx]; omega⟩
    have ht := (inner_H2_tendsto_range defVec ((u : H2) - (opA - opP) u)).comp hidx
    have hlim0 : Tendsto
        (fun M : ℕ => ∑ n ∈ Finset.range (2 * (M + 1)),
          conj (defVec n) * (((u : H2) - (opA - opP) u) n))
        atTop (𝓝 0) := by
      have hnorm : ∀ M : ℕ,
          ‖∑ n ∈ Finset.range (2 * (M + 1)),
              conj (defVec n) * (((u : H2) - (opA - opP) u) n)‖ ≤
            (2 * ‖opA uA‖) * (1 / 2 : ℝ) ^ M := fun M => by
        have heq : (∑ n ∈ Finset.range (2 * (M + 1)),
            conj (defVec n) * (((u : H2) - (opA - opP) u) n)) =
            -conj (defSeq (2 * M + 1)) * (opA uA) (2 * M + 1) +
              conj (defSeq (2 * M + 2)) * (opA uA) (2 * M + 2) := by
          have hsub : ∀ n : ℕ, ((u : H2) - (opA - opP) u) n =
              (u : H2) n - rawA (u : H2) n + rawP (u : H2) n := fun n => by
            change (u : H2) n - (rawA (u : H2) n - rawP (u : H2) n) = _; ring
          simp_rw [hsub]
          exact partial_sum_boundary (u : H2) M
        rw [heq]
        have hn1 : ‖defSeq (2 * M + 1)‖ = (1 / 2 : ℝ) ^ M := by simp [defSeq_odd]
        have hn2 : ‖defSeq (2 * M + 2)‖ ≤ (1 / 2 : ℝ) ^ M := by
          rw [show 2 * M + 2 = 2 * (M + 1) by omega, defSeq_even]
          simp only [norm_inv, norm_pow, Complex.norm_ofNat, one_div, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ M))
        have hb1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (opA uA) (2 * M + 1)
        have hb2 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (opA uA) (2 * M + 2)
        calc ‖-conj (defSeq (2 * M + 1)) * (opA uA) (2 * M + 1) +
              conj (defSeq (2 * M + 2)) * (opA uA) (2 * M + 2)‖
            ≤ ‖-conj (defSeq (2 * M + 1)) * (opA uA) (2 * M + 1)‖ +
              ‖conj (defSeq (2 * M + 2)) * (opA uA) (2 * M + 2)‖ := norm_add_le _ _
          _ = ‖defSeq (2 * M + 1)‖ * ‖(opA uA) (2 * M + 1)‖ +
              ‖defSeq (2 * M + 2)‖ * ‖(opA uA) (2 * M + 2)‖ := by
              simp only [norm_mul, norm_neg, RCLike.norm_conj]
          _ ≤ (1 / 2 : ℝ) ^ M * ‖opA uA‖ + (1 / 2 : ℝ) ^ M * ‖opA uA‖ :=
              add_le_add
                (by rw [hn1]; exact mul_le_mul_of_nonneg_left hb1 (by positivity))
                (mul_le_mul hn2 hb2 (norm_nonneg _) (by positivity))
          _ = (2 * ‖opA uA‖) * (1 / 2 : ℝ) ^ M := by ring
      refine squeeze_zero_norm hnorm ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * ‖opA uA‖)
    exact tendsto_nhds_unique ht hlim0
  have hclos : (opA - opP).IsClosable :=
    (closable_and_dissipative_of_dissipative (opA - opP) dense_core
      (diff_dissipative dense_opA opA_skewAdjoint opP_nonneg)).1
  have horth_cl : ∀ x : (opA - opP).closure.domain,
      inner ℂ defVec ((x : H2) - (opA - opP).closure x) = 0 := fun x => by
    have hmem : ((x : H2), (opA - opP).closure x) ∈ (opA - opP).graph.topologicalClosure := by
      have hx := (opA - opP).closure.mem_graph x
      rwa [← hclos.graph_closure_eq_closure_graph] at hx
    have hclosed : IsClosed {p : H2 × H2 | inner ℂ defVec (p.1 - p.2) = 0} :=
      isClosed_eq (continuous_const.inner (continuous_fst.sub continuous_snd)) continuous_const
    exact closure_minimal (by
      rintro ⟨_, _⟩ hab
      obtain ⟨u, rfl, rfl⟩ := (opA - opP).mem_graph_iff.mp hab
      exact horth_core u) hclosed hmem
  refine ⟨horth_cl, fun w => ⟨fun hw => ⟨w 0, ?_⟩, ?_⟩⟩
  · have hker : ∀ n : ℕ, w n + rawA w n + rawP w n = 0 := fun n => by
      let en : (opA - opP).domain := ⟨lp.single 2 n 1, single_mem_core n 1⟩
      have hle : opA - opP ≤ (opA - opP).closure := LinearPMap.le_closure _
      let enC : (opA - opP).closure.domain := ⟨(en : H2), hle.1 en.2⟩
      have heqC : (opA - opP).closure enC = (opA - opP) en := (hle.2 rfl).symm
      have h0 := hw enC
      rw [heqC] at h0
      have hsub : (en : H2) - (opA - opP) en =
          (en : H2) - opA ⟨(en : H2), en.2.1⟩ + opP ⟨(en : H2), en.2.2⟩ := by
        change (en : H2) - (opA ⟨(en : H2), en.2.1⟩ - opP ⟨(en : H2), en.2.2⟩) = _; abel
      rw [hsub, inner_add_right, inner_sub_right] at h0
      have h1 : inner ℂ w (en : H2) = conj (w n) := inner_single_right w n
      have h2 : inner ℂ w (opA ⟨(en : H2), en.2.1⟩) = -conj (rawA w n) := by
        cases n with
        | zero =>
          have hz : opA ⟨(en : H2), en.2.1⟩ = 0 := by
            ext (_ | m)
            · rfl
            · change -I * (bCoeff (m / 2) : ℂ) *
                (en : H2) (if m % 2 = 0 then m + 2 else m) = 0
              have hne : (if m % 2 = 0 then m + 2 else m) ≠ 0 := by split_ifs <;> omega
              simp [en, lp.single_apply, hne]
          rw [hz, inner_zero_right]; simp [rawA]
        | succ m =>
          let p : ℕ := if m % 2 = 0 then m + 2 else m
          have hop : opA ⟨(en : H2), en.2.1⟩ =
              (-I * (bCoeff (m / 2) : ℂ)) • lp.single (E := fun _ : ℕ => ℂ) 2 p 1 := by
            ext (_ | j)
            · have hp0 : (0 : ℕ) ≠ p := by
                by_cases hm2 : m % 2 = 0
                · simp [p, hm2]
                · simp [p, hm2]; omega
              change (0 : ℂ) = (-I * (bCoeff (m / 2) : ℂ)) *
                (lp.single (E := fun _ : ℕ => ℂ) 2 p (1 : ℂ)) 0
              simp [lp.single_apply, hp0]
            · change -I * (bCoeff (j / 2) : ℂ) *
                  (en : H2) (if j % 2 = 0 then j + 2 else j) =
                (-I * (bCoeff (m / 2) : ℂ)) *
                  (lp.single (E := fun _ : ℕ => ℂ) 2 p (1 : ℂ)) (j + 1)
              by_cases hjp : j + 1 = p
              · have hq : (if j % 2 = 0 then j + 2 else j) = m + 1 := by
                  dsimp [p] at hjp; split_ifs at hjp ⊢ <;> omega
                have hd : j / 2 = m / 2 := by dsimp [p] at hjp; split_ifs at hjp <;> omega
                simp [en, hjp, hq, hd, lp.single_apply]
              · have hq : (if j % 2 = 0 then j + 2 else j) ≠ m + 1 := by
                  dsimp [p] at hjp; split_ifs at hjp ⊢ <;> omega
                simp [en, hjp, hq, lp.single_apply]
          rw [hop, inner_smul_right, inner_single_right]
          simp only [rawA, p, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
          ring
      have h3 : inner ℂ w (opP ⟨(en : H2), en.2.2⟩) = conj (rawP w n) := by
        let k := n / 2
        have hsup : ∀ m : ℕ, m ∉ ({2 * k, 2 * k + 1} : Finset ℕ) →
            (opP ⟨(en : H2), en.2.2⟩) m = 0 := fun m hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have hne1 : 2 * (m / 2) ≠ n := by omega
          have hne2 : 2 * (m / 2) + 1 ≠ n := by omega
          have hz : zBlock (m / 2) (en : H2) = 0 := by
            simp [zBlock, en, lp.single_apply, hne1, hne2]
          change rawP (en : H2) m = 0
          simp [rawP, hz]
        rw [← (lp.hasSum_inner (𝕜 := ℂ) w (opP ⟨(en : H2), en.2.2⟩)).tsum_eq,
          tsum_eq_sum fun m hm => by simp [hsup m hm],
          Finset.sum_pair (by omega : 2 * k ≠ 2 * k + 1)]
        have hpr : inner ℂ (w (2 * k)) ((opP ⟨(en : H2), en.2.2⟩) (2 * k)) +
            inner ℂ (w (2 * k + 1)) ((opP ⟨(en : H2), en.2.2⟩) (2 * k + 1)) =
            conj (rawP w (2 * k)) * (en : H2) (2 * k) +
              conj (rawP w (2 * k + 1)) * (en : H2) (2 * k + 1) := by
          rw [← (rawP_block_inner w (en : H2) k).2]
          simp only [RCLike.inner_apply]
          change rawP (en : H2) (2 * k) * conj (w (2 * k)) +
            rawP (en : H2) (2 * k + 1) * conj (w (2 * k + 1)) = _
          ring
        rw [hpr]
        rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
        · have hkj : k = j := by omega
          simp [en, hkj, lp.single_apply]
        · have hkj : k = j := by omega
          simp [en, hkj, lp.single_apply]
      rw [h1, h2, h3] at h0
      apply star_injective
      simp only [map_add, star_zero, RCLike.star_def]
      linear_combination h0
    ext n
    exact eq_smul_defSeq_of_formal_kernel w hker n
  · rintro ⟨c, rfl⟩ x
    rw [inner_smul_left, horth_cl x, mul_zero]

/-! ### Part IV: Positive Kato-Gustafson-Lumer-Phillips relative-bound companion -/

/-- Classical relative-bound criterion for maximal dissipativity of the strong sum `(A - P).closure`
(after Lumer-Phillips, Kato, and Gustafson, addressing the second question of MO #273725): if
`A.adjoint = -A`, `P.adjoint = P ≥ 0`, `D = A.domain ⊓ P.domain` is a common dense core for `A`
and `P`, and either `P` is `A`-bounded on `D` with relative bound `< 1` or `A` is `P`-bounded on
`D` with relative bound `< 1`, then `(A - P).closure` is maximally dissipative (and `μ • I - T` is
surjective for every `μ : ℂ` with `0 < μ.re`). -/
theorem strong_sum_max_dissipative_of_rel_bounded
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A P : H →ₗ.[ℂ] H)
    (hAd : Dense (A.domain : Set H)) (hPd : Dense (P.domain : Set H))
    (hA : A.adjoint = -A) (hP : P.adjoint = P)
    (hPpos : ∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x)))
    (hDd : Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H))
    (hAc : (A.domRestrict (A.domain ⊓ P.domain)).closure = A)
    (hPc : (P.domRestrict (A.domain ⊓ P.domain)).closure = P)
    (hrel :
      (∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧
        ∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
          ‖P ⟨(x : H), x.2.2⟩‖ ≤ a * ‖A ⟨(x : H), x.2.1⟩‖ + b * ‖(x : H)‖) ∨
      (∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧
        ∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
          ‖A ⟨(x : H), x.2.1⟩‖ ≤ a * ‖P ⟨(x : H), x.2.2⟩‖ + b * ‖(x : H)‖)) :
    (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
      ∀ μ : ℂ, 0 < μ.re →
        ∀ y : H, ∃ x : (A - P).closure.domain, μ • (x : H) - (A - P).closure x = y := by
  obtain ⟨hclos, hdiss⟩ :=
    closable_and_dissipative_of_dissipative (A - P) hDd (diff_dissipative hAd hA hPpos)
  refine ⟨hdiss, ?_⟩
  -- For any dissipative core-restricted generator `G` with `(λ • I - G)` surjective for all
  -- `λ > 0` and any dissipative perturbation `B` with `‖B x‖ ≤ a ‖G x‖ + b ‖x‖` (`a < 1`) on `D`,
  -- choose `λ > b / (1 - a)` so `‖B (λ - G)⁻¹ z‖ ≤ q ‖z‖` with `q < 1`, giving dense (hence full)
  -- range of `λ • I - (A - P).closure`.
  have hsurj_of_gen : ∀ (G B : H →ₗ.[ℂ] H) (a b : ℝ),
      0 ≤ a → a < 1 → 0 ≤ b →
      G.IsClosed →
      (∀ x : G.domain, RCLike.re (inner ℂ (x : H) (G x)) ≤ 0) →
      (∀ lam : ℝ, 0 < lam → ∀ z : H, ∃ x : G.domain, (lam : ℂ) • (x : H) - G x = z) →
      (G.domRestrict (A.domain ⊓ P.domain)).closure = G →
      ∀ (hDG : A.domain ⊓ P.domain ≤ G.domain) (hDB : A.domain ⊓ P.domain ≤ B.domain),
      (∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
        (A - P) x = G ⟨(x : H), hDG x.2⟩ + B ⟨(x : H), hDB x.2⟩) →
      (∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
        ‖B ⟨(x : H), hDB x.2⟩‖ ≤ a * ‖G ⟨(x : H), hDG x.2⟩‖ + b * ‖(x : H)‖) →
      ∃ lam : ℝ, 0 < lam ∧
        ∀ y : H, ∃ x : (A - P).closure.domain, (lam : ℂ) • (x : H) - (A - P).closure x = y := by
    intro G B a b ha ha1 hb hGcl hGdiss hGsurj hGcore hDG hDB hsum hBbound
    let lam : ℝ := (b + 1) / (1 - a) + 1
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have hlam : 0 < lam := by positivity
    let q : ℝ := a + b / lam
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < 1 := by
      dsimp only [q]
      have hbl : b < (1 - a) * lam := by
        have : (b + 1) / (1 - a) < lam := by dsimp [lam]; linarith
        have := (div_lt_iff₀ h1a).mp this
        linarith
      linarith [(div_lt_iff₀ hlam).mpr hbl]
    -- Key norm estimate `‖B x‖ ≤ q * ‖lam • x - G x‖` for all `x ∈ D` (using dissipativity of `G`).
    have hBq : ∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
        ‖B ⟨(x : H), hDB x.2⟩‖ ≤ q * ‖(lam : ℂ) • (x : H) - G ⟨(x : H), hDG x.2⟩‖ := fun x => by
      let xG : G.domain := ⟨(x : H), hDG x.2⟩
      let w : H := (lam : ℂ) • (x : H) - G xG
      have hxn : lam * ‖(x : H)‖ ≤ ‖w‖ := by
        simpa [w] using
          re_mul_norm_le_of_dissipative hGdiss (lam : ℂ) xG
      have hGn : ‖G xG‖ ≤ ‖w‖ := by
        have hsq : ‖w‖ ^ 2 = lam ^ 2 * ‖(x : H)‖ ^ 2 + ‖G xG‖ ^ 2 -
            2 * lam * RCLike.re (inner ℂ (x : H) (G xG)) := by
          have := @norm_sub_sq ℂ H _ _ _ ((lam : ℂ) • (x : H)) (G xG)
          simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
            inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, RCLike.re_to_complex] at this ⊢
          change ‖(lam : ℂ) • (x : H) - G xG‖ ^ 2 = _
          rw [this]; ring
        have hd := hGdiss xG
        have hnn : 0 ≤ -2 * lam * RCLike.re (inner ℂ (x : H) (G xG)) := by nlinarith
        have hle2 : ‖G xG‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (lam * ‖(x : H)‖)]
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by simpa [sq] using hle2)
      calc ‖B ⟨(x : H), hDB x.2⟩‖
          ≤ a * ‖G xG‖ + b * ‖(x : H)‖ := hBbound x
        _ ≤ a * ‖w‖ + b * (‖w‖ / lam) :=
            add_le_add (mul_le_mul_of_nonneg_left hGn ha)
              (mul_le_mul_of_nonneg_left ((le_div_iff₀' hlam).mpr hxn) hb)
        _ = q * ‖w‖ := by dsimp [q]; ring
    -- `(lam • I - G)(D)` is dense in `H` because `D` is a core for `G` and `lam • I - G` is onto.
    let V : Submodule ℂ H :=
      { carrier := {z : H | ∃ x : (A.domain ⊓ P.domain : Submodule ℂ H),
          (lam : ℂ) • (x : H) - G ⟨(x : H), hDG x.2⟩ = z}
        zero_mem' := ⟨0, by
          change (lam : ℂ) • (0 : H) - G (0 : G.domain) = 0
          rw [smul_zero, G.map_zero, sub_self]⟩
        add_mem' := by
          rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
          exact ⟨x₁ + x₂, by simp only [Submodule.coe_add, smul_add]; rw [show
            (⟨(x₁ : H) + (x₂ : H), hDG (x₁ + x₂).2⟩ : G.domain) =
              ⟨(x₁ : H), hDG x₁.2⟩ + ⟨(x₂ : H), hDG x₂.2⟩ from rfl, G.map_add]; abel⟩
        smul_mem' := by
          rintro c _ ⟨x, rfl⟩
          exact ⟨c • x, by simp only [SetLike.val_smul, smul_sub]; rw [show
            (⟨c • (x : H), hDG (c • x).2⟩ : G.domain) = c • ⟨(x : H), hDG x.2⟩ from rfl,
            G.map_smul, smul_comm (lam : ℂ) c]⟩ }
    have hV_dense : Dense (V : Set H) := fun z => by
      obtain ⟨xG, rfl⟩ := hGsurj lam hlam z
      let G0 := G.domRestrict (A.domain ⊓ P.domain)
      have hG0c : G0.IsClosable := hGcl.isClosable.leIsClosable (LinearPMap.domRestrict_le)
      have hmem : ((xG : H), G xG) ∈ closure (G0.graph : Set (H × H)) := by
        change _ ∈ (G0.graph.topologicalClosure : Set (H × H))
        rw [hG0c.graph_closure_eq_closure_graph, hGcore]
        exact G.mem_graph xG
      rw [Metric.mem_closure_iff] at hmem ⊢
      intro ε hε
      have hδ : 0 < ε / (lam + 1) := div_pos hε (by positivity)
      obtain ⟨⟨_, _⟩, huv, hdist⟩ := hmem (ε / (lam + 1)) hδ
      obtain ⟨u0, rfl, rfl⟩ := G0.mem_graph_iff.mp huv
      have huD : (u0 : H) ∈ A.domain ⊓ P.domain := u0.2.1
      have huG : (u0 : H) ∈ G.domain := u0.2.2
      have hGu0 : G0 u0 = G ⟨(u0 : H), huG⟩ := rfl
      rw [hGu0] at hdist
      let u : H := (u0 : H)
      refine ⟨(lam : ℂ) • u - G ⟨u, huG⟩, ⟨⟨u, huD⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
      rw [dist_eq_norm]
      have hsub : (lam : ℂ) • (xG : H) - G xG - ((lam : ℂ) • u - G ⟨u, huG⟩) =
          (lam : ℂ) • ((xG : H) - u) - (G xG - G ⟨u, huG⟩) := by rw [smul_sub]; abel
      rw [hsub]
      calc ‖(lam : ℂ) • ((xG : H) - u) - (G xG - G ⟨u, huG⟩)‖
          ≤ ‖(lam : ℂ) • ((xG : H) - u)‖ + ‖G xG - G ⟨u, huG⟩‖ := norm_sub_le _ _
        _ = lam * ‖(xG : H) - u‖ + ‖G xG - G ⟨u, huG⟩‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
        _ < lam * (ε / (lam + 1)) + ε / (lam + 1) :=
            add_lt_add (mul_lt_mul_of_pos_left hdist.1 hlam) hdist.2
        _ = ε := by field_simp
    -- Closed range of `lam • I - T`: since `T = (A - P).closure` is closed and dissipative, it
    -- suffices to approximate every `y : H` arbitrarily closely by `lam • x - (A - P) x` (`x ∈ D`).
    have hrange_dense : ∀ y : H, ∀ ε : ℝ, 0 < ε →
        ∃ x : (A.domain ⊓ P.domain : Submodule ℂ H),
          ‖((lam : ℂ) • (x : H) - (A - P) x) - y‖ < ε := by
      intro y ε hε
      -- Approximate Neumann iteration on `V` with geometric step tolerances `δ_k = (ε / 8) 2^(-k)`.
      let δs : ℕ → ℝ := fun k => ε / 8 * (1 / 2 : ℝ) ^ k
      have hδs : ∀ k : ℕ, 0 < δs k := fun k => by dsimp [δs]; positivity
      let stepK : ℕ → H → (A.domain ⊓ P.domain : Submodule ℂ H) := fun k target =>
        Classical.choose (by
          obtain ⟨z, ⟨x, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (hV_dense target) (δs k) (hδs k)
          exact ⟨x, by simpa only [dist_eq_norm, norm_sub_rev] using hz⟩ :
            ∃ x : (A.domain ⊓ P.domain : Submodule ℂ H),
              ‖((lam : ℂ) • (x : H) - G ⟨(x : H), hDG x.2⟩) - target‖ < δs k)
      have hstepK : ∀ k target,
          ‖((lam : ℂ) • (stepK k target : H) -
              G ⟨(stepK k target : H), hDG (stepK k target).2⟩) - target‖ < δs k :=
        fun k target => Classical.choose_spec (by
          obtain ⟨z, ⟨x, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (hV_dense target) (δs k) (hδs k)
          exact ⟨x, by simpa only [dist_eq_norm, norm_sub_rev] using hz⟩ :
            ∃ x : (A.domain ⊓ P.domain : Submodule ℂ H),
              ‖((lam : ℂ) • (x : H) - G ⟨(x : H), hDG x.2⟩) - target‖ < δs k)
      let Dsub : Submodule ℂ H := A.domain ⊓ P.domain
      let uSeq : ℕ → Dsub :=
        fun k => Nat.rec (motive := fun _ => Dsub)
          (stepK 0 y) (fun j uprev => stepK (j + 1) (B ⟨uprev.1, hDB uprev.2⟩)) k
      have hsum_δ : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), δs k ≤ ε / 4 := fun N => by
        have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) ((1 - 1 / 2 : ℝ)⁻¹) :=
          hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
        have hle := hg.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ => by positivity
        rw [hg.tsum_eq] at hle
        have hmul : ∑ k ∈ Finset.range (N + 1), δs k =
            ε / 8 * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
          dsimp [δs]; rw [Finset.mul_sum]
        rw [hmul]; nlinarith
      let r : ℝ := max q (1 / 2)
      have hr_nn : 0 ≤ r := le_max_of_le_right (by norm_num)
      have hr_lt : r < 1 := max_lt hq_lt (by norm_num)
      have hBu : ∀ k : ℕ,
          ‖B ⟨(uSeq k).1, hDB (uSeq k).2⟩‖ ≤
            r ^ (k + 1) * (‖y‖ + (k + 1 : ℝ) * (ε / 4)) := by
        intro k
        induction k with
        | zero =>
          have hw : ‖(lam : ℂ) • (uSeq 0 : H) - G ⟨(uSeq 0 : H), hDG (uSeq 0).2⟩‖ ≤
              ‖y‖ + ε / 8 := by
            have h : ‖((lam : ℂ) • (uSeq 0 : H) -
                G ⟨(uSeq 0 : H), hDG (uSeq 0).2⟩) - y‖ ≤ ε / 8 := by
              simpa [uSeq, δs] using (hstepK 0 y).le
            have htri := norm_add_le
              (((lam : ℂ) • (uSeq 0 : H) - G ⟨(uSeq 0 : H), hDG (uSeq 0).2⟩) - y) y
            simp only [sub_add_cancel] at htri
            linarith
          calc ‖B ⟨(uSeq 0 : H), hDB (uSeq 0).2⟩‖
              ≤ q * (‖y‖ + ε / 8) := (hBq (uSeq 0)).trans (mul_le_mul_of_nonneg_left hw hq_nn)
            _ ≤ r * (‖y‖ + ε / 4) :=
                mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hr_nn
            _ = r ^ (0 + 1) * (‖y‖ + ((0 : ℕ) + 1 : ℝ) * (ε / 4)) := by push_cast; ring
        | succ j ih =>
          let bj := B ⟨(uSeq j : H), hDB (uSeq j).2⟩
          have hw : ‖(lam : ℂ) • (uSeq (j + 1) : H) -
              G ⟨(uSeq (j + 1) : H), hDG (uSeq (j + 1)).2⟩‖ ≤ ‖bj‖ + δs (j + 1) := by
            have h := (hstepK (j + 1) bj).le
            have := norm_add_le
              (((lam : ℂ) • (uSeq (j + 1) : H) -
                G ⟨(uSeq (j + 1) : H), hDG (uSeq (j + 1)).2⟩) - bj) bj
            simp only [sub_add_cancel] at this
            exact this.trans (by linarith)
          have hδr : δs (j + 1) ≤ r ^ (j + 1) * (ε / 4) := by
            dsimp only [δs]
            have hp : (1 / 2 : ℝ) ^ (j + 1) ≤ r ^ (j + 1) :=
              pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
            nlinarith [pow_nonneg hr_nn (j + 1)]
          calc ‖B ⟨(uSeq (j + 1) : H), hDB (uSeq (j + 1)).2⟩‖
              ≤ r * (‖bj‖ + δs (j + 1)) :=
                (hBq (uSeq (j + 1))).trans
                  (mul_le_mul (le_max_left _ _) hw (by positivity) hr_nn)
            _ ≤ r * (r ^ (j + 1) * (‖y‖ + (j + 1 : ℝ) * (ε / 4)) + r ^ (j + 1) * (ε / 4)) :=
                mul_le_mul_of_nonneg_left (add_le_add ih hδr) hr_nn
            _ = r ^ (j + 2) * (‖y‖ + ((j + 1 : ℕ) + 1 : ℝ) * (ε / 4)) := by push_cast; ring
      have htel : ∀ N : ℕ,
          let sN := ∑ k ∈ Finset.range (N + 1), uSeq k
          ‖((lam : ℂ) • (sN : H) - (A - P) sN) - y‖ ≤
            (∑ k ∈ Finset.range (N + 1), δs k) +
              ‖B ⟨(uSeq N : H), hDB (uSeq N).2⟩‖ := by
        intro N
        have hdecomp : ∀ x : (A.domain ⊓ P.domain : Submodule ℂ H),
            (lam : ℂ) • (x : H) - (A - P) x =
              ((lam : ℂ) • (x : H) - G ⟨(x : H), hDG x.2⟩) - B ⟨(x : H), hDB x.2⟩ := fun x => by
          rw [hsum x]; abel
        let e : ℕ → H := fun k =>
          ((lam : ℂ) • (uSeq k : H) - G ⟨(uSeq k : H), hDG (uSeq k).2⟩) -
            (if k = 0 then y else B ⟨(uSeq (k - 1) : H), hDB (uSeq (k - 1)).2⟩)
        have hid : ∀ m : ℕ,
            let sm := ∑ k ∈ Finset.range (m + 1), uSeq k
            ((lam : ℂ) • (sm : H) - (A - P) sm) - y =
              (∑ k ∈ Finset.range (m + 1), e k) - B ⟨(uSeq m : H), hDB (uSeq m).2⟩ := by
          intro m
          induction m with
          | zero =>
            simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, e, ↓reduceIte,
              hdecomp (uSeq 0)]
            abel
          | succ j ihj =>
            let sj := ∑ k ∈ Finset.range (j + 1), uSeq k
            have hlin : (lam : ℂ) • ((sj + uSeq (j + 1) : Dsub) : H) -
                (A - P) (sj + uSeq (j + 1)) =
                ((lam : ℂ) • (sj : H) - (A - P) sj) +
                  ((lam : ℂ) • (uSeq (j + 1) : H) - (A - P) (uSeq (j + 1))) := by
              rw [(A - P).map_add]; simp only [Submodule.coe_add, smul_add]; abel
            dsimp only
            rw [Finset.sum_range_succ (n := j + 1), Finset.sum_range_succ (n := j + 1)]
            change ((lam : ℂ) • ((sj + uSeq (j + 1) : Dsub) : H) -
              (A - P) (sj + uSeq (j + 1))) - y = _
            rw [hlin, show ((lam : ℂ) • (sj : H) - (A - P) sj) +
                ((lam : ℂ) • (uSeq (j + 1) : H) - (A - P) (uSeq (j + 1))) - y =
                (((lam : ℂ) • (sj : H) - (A - P) sj) - y) +
                  ((lam : ℂ) • (uSeq (j + 1) : H) - (A - P) (uSeq (j + 1))) by abel,
              ihj, hdecomp (uSeq (j + 1))]
            simp only [e, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            abel
        dsimp only
        rw [hid N]
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        cases k with
        | zero => exact (hstepK 0 y).le
        | succ j =>
          simpa only [e, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using
            (hstepK (j + 1) (B ⟨(uSeq j).1, hDB (uSeq j).2⟩)).le
      have hrt : Tendsto (fun N : ℕ => r ^ (N + 1) * (‖y‖ + (N + 1 : ℝ) * (ε / 4)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => r ^ m * ‖y‖) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const ‖y‖
        have h2 : Tendsto (fun m : ℕ => (m : ℝ) * r ^ m) atTop (𝓝 0) := by
          have hs := summable_pow_mul_geometric_of_norm_lt_one 1
            (by rwa [Real.norm_of_nonneg hr_nn] : ‖r‖ < 1)
          simpa only [pow_one] using hs.tendsto_atTop_zero
        have h3 : Tendsto (fun m : ℕ => r ^ m * (‖y‖ + (m : ℝ) * (ε / 4))) atTop (𝓝 0) := by
          have : (fun m : ℕ => r ^ m * (‖y‖ + (m : ℝ) * (ε / 4))) =
              fun m : ℕ => r ^ m * ‖y‖ + ((m : ℝ) * r ^ m) * (ε / 4) := by ext m; ring
          rw [this]; simpa using h1.add (h2.mul_const (ε / 4))
        simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr h3
      obtain ⟨N, hN⟩ := (hrt.eventually (gt_mem_nhds (half_pos hε))).exists
      refine ⟨∑ k ∈ Finset.range (N + 1), uSeq k, ?_⟩
      have h1 := htel N
      have h2 := hsum_δ N
      have h3 := (hBu N).trans_lt hN
      linarith
    refine ⟨lam, hlam, fun y => ?_⟩
    choose xSeq hxSeq using fun n : ℕ => hrange_dense y ((1 / 2 : ℝ) ^ n) (by positivity)
    let ySeq : ℕ → H := fun n => (lam : ℂ) • (xSeq n : H) - (A - P) (xSeq n)
    have hy_lim : Tendsto ySeq atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).eventually (gt_mem_nhds hε)).exists
      exact ⟨N, fun n hn => by
        rw [dist_eq_norm]
        exact (hxSeq n).trans
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN)⟩
    have hx_cauchy : CauchySeq (fun n => (xSeq n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy_lim.cauchySeq (lam * ε) (mul_pos hlam hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hle := re_mul_norm_le_of_dissipative (diff_dissipative hAd hA hPpos)
        (lam : ℂ) (xSeq m - xSeq n)
      have hsub : (lam : ℂ) • ((xSeq m - xSeq n : _) : H) - (A - P) (xSeq m - xSeq n) =
          ySeq m - ySeq n := by
        rw [(A - P).map_sub]; simp only [ySeq, Submodule.coe_sub, smul_sub]; abel
      rw [hsub] at hle
      simp only [Submodule.coe_sub, Complex.ofReal_re] at hle
      rw [dist_eq_norm]
      have hlt : ‖ySeq m - ySeq n‖ < lam * ε := by simpa [dist_eq_norm] using hN m hm n hn
      exact lt_of_mul_lt_mul_left (hle.trans_lt hlt) hlam.le
    obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hTx_lim : Tendsto (fun n => (A - P) (xSeq n)) atTop (𝓝 ((lam : ℂ) • x_lim - y)) := by
      have : (fun n => (A - P) (xSeq n)) = fun n => (lam : ℂ) • (xSeq n : H) - ySeq n := by
        ext n; simp [ySeq]
      rw [this]
      exact (hx_lim.const_smul (lam : ℂ)).sub hy_lim
    have hmem : (x_lim, (lam : ℂ) • x_lim - y) ∈ (A - P).closure.graph := by
      rw [← hclos.graph_closure_eq_closure_graph]
      exact mem_closure_of_tendsto (hx_lim.prodMk_nhds hTx_lim)
        (Eventually.of_forall fun n => (A - P).mem_graph (xSeq n))
    obtain ⟨x, hx1, hxeq⟩ := (A - P).closure.mem_graph_iff.mp hmem
    exact ⟨x, by dsimp only at hx1 hxeq; rw [hxeq, hx1]; abel⟩
  -- Self-adjoint/skew-adjoint resolvent surjectivity: for any densely defined closed `G` with
  -- `G` and `G.adjoint` both dissipative, `(lam • I - G)` is surjective for all `lam > 0`.
  have hsurj_of_adj : ∀ (G : H →ₗ.[ℂ] H) (lam : ℝ),
      0 < lam → Dense (G.domain : Set H) → G.IsClosed →
      (∀ x : G.domain, RCLike.re (inner ℂ (x : H) (G x)) ≤ 0) →
      (∀ y : G.adjoint.domain, RCLike.re (inner ℂ (y : H) (G.adjoint y)) ≤ 0) →
      ∀ z : H, ∃ x : G.domain, (lam : ℂ) • (x : H) - G x = z := by
    intro G lam hlam hGd hGcl hGdiss hGadiss
    let W : Submodule ℂ H :=
      { carrier := {z : H | ∃ x : G.domain, (lam : ℂ) • (x : H) - G x = z}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
          exact ⟨x₁ + x₂, by simp only [Submodule.coe_add, G.map_add, smul_add]; abel⟩
        smul_mem' := by
          rintro c _ ⟨x, rfl⟩
          exact ⟨c • x, by
            simp only [SetLike.val_smul, G.map_smul, smul_sub, smul_comm (lam : ℂ) c]⟩ }
    have hWc : IsClosed (W : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u z hu huz
      choose x hx using hu
      have hxc : CauchySeq (fun n => (x n : H)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp huz.cauchySeq (lam * ε) (mul_pos hlam hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        have hle := re_mul_norm_le_of_dissipative hGdiss (lam : ℂ)
          (x m - x n)
        have hsub : (lam : ℂ) • ((x m - x n : G.domain) : H) - G (x m - x n) = u m - u n := by
          rw [← hx m, ← hx n]; simp only [Submodule.coe_sub, G.map_sub, smul_sub]; abel
        rw [hsub] at hle
        simp only [Submodule.coe_sub, Complex.ofReal_re] at hle
        rw [dist_eq_norm]
        have hlt : ‖u m - u n‖ < lam * ε := by simpa [dist_eq_norm] using hN m hm n hn
        exact lt_of_mul_lt_mul_left (hle.trans_lt hlt) hlam.le
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxc
      have hGx : Tendsto (fun n => G (x n)) atTop (𝓝 ((lam : ℂ) • x₀ - z)) := by
        have : (fun n => G (x n)) = fun n => (lam : ℂ) • (x n : H) - u n := by
          ext n; rw [← hx n]; abel
        rw [this]; exact (hx₀.const_smul (lam : ℂ)).sub huz
      have hmem : (x₀, (lam : ℂ) • x₀ - z) ∈ (G.graph : Set (H × H)) :=
        hGcl.mem_of_tendsto (hx₀.prodMk_nhds hGx)
          (Eventually.of_forall fun n => G.mem_graph (x n))
      obtain ⟨x, hx1, hxeq⟩ := G.mem_graph_iff.mp hmem
      exact ⟨x, by dsimp only at hx1 hxeq; rw [hxeq, hx1]; abel⟩
    have : CompleteSpace W := hWc.completeSpace_coe
    have hWperp : Wᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have horth : ∀ x : G.domain,
          inner ℂ ((lam : ℂ) • v) (x : H) = inner ℂ v (G x) := fun x => by
        have h0 : inner ℂ v ((lam : ℂ) • (x : H) - G x) = 0 :=
          (Submodule.mem_orthogonal' W v).mp hv _ ⟨x, rfl⟩
        rw [inner_sub_right, sub_eq_zero] at h0
        rw [inner_smul_left, Complex.conj_ofReal, ← inner_smul_right, h0]
      have hv_dom : v ∈ G.adjoint.domain :=
        LinearPMap.mem_adjoint_domain_of_exists v ⟨(lam : ℂ) • v, horth⟩
      have hv_eq : G.adjoint ⟨v, hv_dom⟩ = (lam : ℂ) • v :=
        G.adjoint_apply_eq hGd ⟨v, hv_dom⟩ horth
      have hle := re_mul_norm_le_of_dissipative hGadiss (lam : ℂ) ⟨v, hv_dom⟩
      rw [hv_eq, sub_self, norm_zero] at hle
      simp only [Complex.ofReal_re] at hle
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hlam)
    have hWtop : W = ⊤ := by
      have hbot : (⊥ : Submodule ℂ H)ᗮ = ⊤ := by ext z; simp
      have hor := Submodule.orthogonal_orthogonal W
      rw [hWperp, hbot] at hor
      exact hor.symm
    intro z
    have hz : z ∈ W := by rw [hWtop]; trivial
    exact hz
  have hneg_closed : ∀ Q : H →ₗ.[ℂ] H, Q.IsClosed → (-Q).IsClosed := fun Q hQ => by
    have hpre : ((-Q).graph : Set (H × H)) =
        (fun p : H × H => (p.1, -p.2)) ⁻¹' (Q.graph : Set (H × H)) := by
      ext ⟨a, b⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage]
      exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h1, by rw [← h2, LinearPMap.neg_apply, neg_neg]⟩,
        fun ⟨x, h1, h2⟩ => ⟨x, h1, by rw [LinearPMap.neg_apply, h2, neg_neg]⟩⟩
    change IsClosed ((-Q).graph : Set (H × H))
    rw [hpre]; exact hQ.preimage (continuous_fst.prodMk continuous_snd.neg)
  have hAcl : A.IsClosed := by
    have : (-A).IsClosed := by rw [← hA]; exact A.adjoint_isClosed hAd
    simpa only [neg_neg] using hneg_closed (-A) this
  have hPcl : P.IsClosed := by rw [← hP]; exact P.adjoint_isClosed hPd
  have hAdiss : ∀ x : A.domain, RCLike.re (inner ℂ (x : H) (A x)) ≤ 0 := fun x => by
    have h1 := A.adjoint_isFormalAdjoint hAd ⟨(x : H), by rw [hA]; exact x.2⟩ x
    have h2 : A.adjoint ⟨(x : H), by rw [hA]; exact x.2⟩ = -A x := (le_of_eq hA).2 rfl
    rw [h2, inner_neg_left, ← inner_conj_symm] at h1
    have hre := congr_arg RCLike.re h1
    simp only [map_neg, RCLike.conj_re] at hre
    linarith
  have hex_lam : ∃ lam : ℝ, 0 < lam ∧
      ∀ y : H, ∃ x : (A - P).closure.domain, (lam : ℂ) • (x : H) - (A - P).closure x = y := by
    rcases hrel with ⟨a, b, ha, ha1, hb, hPA⟩ | ⟨a, b, ha, ha1, hb, hAP⟩
    · refine hsurj_of_gen A (-P) a b ha ha1 hb hAcl hAdiss
        (fun lam hlam => hsurj_of_adj A lam hlam hAd hAcl hAdiss fun y => ?_)
        hAc inf_le_left inf_le_right (fun x => sub_eq_add_neg _ _)
        (fun x => by simpa [LinearPMap.neg_apply] using hPA x)
      have hy : (y : H) ∈ A.domain := (congr_arg LinearPMap.domain hA ▸ y.2)
      have heq : A.adjoint y = -A ⟨(y : H), hy⟩ := (le_of_eq hA).2 rfl
      have h1 := hAdiss ⟨(y : H), hy⟩
      have h2 : RCLike.re (inner ℂ (y : H) (A ⟨(y : H), hy⟩)) = 0 := by
        have hp := A.adjoint_isFormalAdjoint hAd y ⟨(y : H), hy⟩
        rw [heq, inner_neg_left, ← inner_conj_symm] at hp
        have hre := congr_arg RCLike.re hp
        simp only [map_neg, RCLike.conj_re] at hre; linarith
      rw [heq, inner_neg_right, map_neg, h2, neg_zero]
    · have hnPcl : (-P).IsClosed := hneg_closed P hPcl
      have hnPdiss : ∀ x : (-P).domain, RCLike.re (inner ℂ (x : H) ((-P) x)) ≤ 0 := fun x => by
        simp only [LinearPMap.neg_apply, inner_neg_right, map_neg, neg_nonpos]
        exact hPpos x
      have hnPadj : (-P).adjoint = -P := by
        have hsym : (-P).IsFormalAdjoint (-P) := fun x y => by
          simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, neg_inj]
          have hx : P.adjoint ⟨(x : H), by rw [hP]; exact x.2⟩ = P x := (le_of_eq hP).2 rfl
          have hpair := P.adjoint_isFormalAdjoint hPd ⟨(x : H), by rw [hP]; exact x.2⟩ y
          rwa [hx] at hpair
        have hPd' : Dense ((-P).domain : Set H) := hPd
        refine (linearPMap_eq_of_le_of_domain_le (hsym.le_adjoint hPd') ?_).symm
        intro y hy
        have hmemP : y ∈ P.adjoint.domain :=
          LinearPMap.mem_adjoint_domain_of_exists y ⟨-((-P).adjoint ⟨y, hy⟩), fun x => by
            rw [inner_neg_left, neg_eq_iff_eq_neg, ← inner_neg_right]
            exact (-P).adjoint_isFormalAdjoint hPd' ⟨y, hy⟩ x⟩
        rwa [hP] at hmemP
      have hnPcore : ((-P).domRestrict (A.domain ⊓ P.domain)).closure = -P := by
        let nh : H × H ≃ₜ H × H :=
          { toFun := fun p => (p.1, -p.2)
            invFun := fun p => (p.1, -p.2)
            left_inv := fun ⟨_, b⟩ => Prod.ext rfl (neg_neg b)
            right_inv := fun ⟨_, b⟩ => Prod.ext rfl (neg_neg b)
            continuous_toFun := continuous_fst.prodMk continuous_snd.neg
            continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
        let P0 := P.domRestrict (A.domain ⊓ P.domain)
        let N0 := (-P).domRestrict (A.domain ⊓ P.domain)
        have hP0c : P0.IsClosable := hPcl.isClosable.leIsClosable LinearPMap.domRestrict_le
        have hN0c : N0.IsClosable := hnPcl.isClosable.leIsClosable LinearPMap.domRestrict_le
        have hgr : ∀ Q : H →ₗ.[ℂ] H,
            ((-Q).graph : Set (H × H)) = nh '' (Q.graph : Set (H × H)) := by
          intro Q; ext ⟨u, v⟩
          simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_image, Prod.exists]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, rfl, rfl⟩
            exact ⟨(x : H), Q x, ⟨x, rfl, rfl⟩, rfl⟩
          · rintro ⟨_, _, ⟨x, rfl, rfl⟩, h⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨x, rfl, rfl⟩
        have hN0_eq : N0 = -P0 := by
          refine linearPMap_eq_of_le_of_domain_le ⟨le_rfl, fun {u v} huv => ?_⟩ le_rfl
          change -(P ⟨(u : H), u.2.2⟩) = -(P ⟨(v : H), v.2.2⟩)
          exact congr_arg (fun z => -(P z)) (Subtype.ext huv)
        apply LinearPMap.eq_of_eq_graph; apply SetLike.ext'
        rw [← hN0c.graph_closure_eq_closure_graph]
        change closure (N0.graph : Set (H × H)) = ((-P).graph : Set (H × H))
        rw [hN0_eq, hgr P0, ← nh.image_closure, hgr P]
        exact congr_arg (nh '' ·) (congr_arg SetLike.coe
          (hP0c.graph_closure_eq_closure_graph.trans (congr_arg LinearPMap.graph hPc)))
      refine hsurj_of_gen (-P) A a b ha ha1 hb hnPcl hnPdiss
        (fun lam hlam => hsurj_of_adj (-P) lam hlam hPd hnPcl hnPdiss fun y => ?_)
        hnPcore inf_le_right inf_le_left (fun x => by
          change A ⟨(x : H), x.2.1⟩ - P ⟨(x : H), x.2.2⟩ =
            -P ⟨(x : H), x.2.2⟩ + A ⟨(x : H), x.2.1⟩; abel)
        (fun x => by simpa [LinearPMap.neg_apply] using hAP x)
      have hy : (y : H) ∈ (-P).domain := (congr_arg LinearPMap.domain hnPadj ▸ y.2)
      have heq : (-P).adjoint y = (-P) ⟨(y : H), hy⟩ := (le_of_eq hnPadj).2 rfl
      rw [heq]; exact hnPdiss ⟨(y : H), hy⟩
  obtain ⟨lam, hlam, hsurj_lam⟩ := hex_lam
  intro μ hμ
  exact (surjective_right_half_plane_iff hclos.closure_isClosed hdiss
    (by simpa only [Complex.ofReal_re] using hlam) hμ).mp hsurj_lam

/-! ### Part V: Main negative resolution of MathOverflow #273725 in every universe -/

/-- Strengthened counterexample to MathOverflow #273725 in every universe `u`: there exists a
complex Hilbert space `H : Type u` with genuinely unbounded operators `A` (skew-adjoint) and `P`
(positive self-adjoint) sharing `D = A.domain ⊓ P.domain` as a common dense core such that the
strong sum `T = (A - P).closure` is closable and dissipative, the orthogonal complement of
`range (I - T)` is an explicit one-dimensional line `ℂ · v` (`‖v‖ ^ 2 = 8 / 3`), and `μ • I - T`
fails to be surjective for every `μ : ℂ` with `0 < μ.re`. -/
theorem exists_unbounded_strong_sum_not_max_dissipative :
    ∃ (H : Type u) (instN : NormedAddCommGroup H)
      (instI : @InnerProductSpace ℂ H _ instN.toSeminormedAddCommGroup)
      (instC : @CompleteSpace H instN.toUniformSpace),
      letI : NormedAddCommGroup H := instN
      letI : InnerProductSpace ℂ H := instI
      haveI : CompleteSpace H := instC
      ∃ A P : H →ₗ.[ℂ] H,
        Dense (A.domain : Set H) ∧ Dense (P.domain : Set H) ∧
        (¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) ∧
        (¬ ∃ C : ℝ, ∀ x : P.domain, ‖P x‖ ≤ C * ‖(x : H)‖) ∧
        A.adjoint = -A ∧ P.adjoint = P ∧
        (∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x))) ∧
        Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) ∧
        (A.domRestrict (A.domain ⊓ P.domain)).closure = A ∧
        (P.domRestrict (A.domain ⊓ P.domain)).closure = P ∧
        (A - P).IsClosable ∧
        (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
        (∃ v : H, v ≠ 0 ∧ ‖v‖ ^ 2 = 8 / 3 ∧
          ∀ w : H,
            (∀ x : (A - P).closure.domain,
              inner ℂ w ((x : H) - (A - P).closure x) = 0) ↔ ∃ c : ℂ, w = c • v) ∧
        (∀ μ : ℂ, 0 < μ.re →
          ¬ ∀ y : H, ∃ x : (A - P).closure.domain, μ • (x : H) - (A - P).closure x = y) := by
  obtain ⟨H, instN, instI, hcomp, ⟨e⟩⟩ := uliftHilbert.{u} H2
  let _ : NormedAddCommGroup H := instN
  let _ : InnerProductSpace ℂ H := instI
  have : CompleteSpace H := hcomp
  let A : H →ₗ.[ℂ] H := conjPMap e opA
  let P : H →ₗ.[ℂ] H := conjPMap e opP
  have hclos0 := closable_and_dissipative_of_dissipative (opA - opP) dense_core
    (diff_dissipative dense_opA opA_skewAdjoint opP_nonneg)
  have hAd : Dense (A.domain : Set H) :=
    e.surjective.denseRange.dense_image e.continuous dense_opA
  have hPd : Dense (P.domain : Set H) :=
    e.surjective.denseRange.dense_image e.continuous dense_opP
  have hdom_inf : (A.domain ⊓ P.domain : Submodule ℂ H) =
      (opA.domain ⊓ opP.domain).map (e : H2 →ₗ[ℂ] H) := by
    ext y; simp only [A, P, conjPMap, Submodule.mem_inf, Submodule.mem_map]
    refine ⟨?_, fun ⟨x, ⟨h1, h2⟩, hxy⟩ => ⟨⟨x, h1, hxy⟩, ⟨x, h2, hxy⟩⟩⟩
    rintro ⟨⟨x₁, h₁, rfl⟩, ⟨x₂, h₂, h₂₁⟩⟩
    exact ⟨x₁, ⟨h₁, e.injective h₂₁.symm ▸ h₂⟩, rfl⟩
  have hDd : Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) := by
    rw [hdom_inf]
    exact e.surjective.denseRange.dense_image e.continuous dense_core
  have hAadj : A.adjoint = -A := by
    rw [conjPMap_adjoint e opA dense_opA, opA_skewAdjoint, conjPMap_neg]
  have hPadj : P.adjoint = P := by
    rw [conjPMap_adjoint e opP dense_opP, opP_selfAdjoint]
  have hPpos : ∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x)) := fun x => by
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ opP.domain, e u = (x : H) := x.2
    have hPx : P x = e (opP ⟨u, hu⟩) := by
      rw [show x = ⟨e u, ⟨u, hu, rfl⟩⟩ from Subtype.ext hux.symm]
      exact conjPMap_apply e opP ⟨u, hu⟩
    rw [hPx, ← hux, e.inner_map_map]
    exact opP_nonneg ⟨u, hu⟩
  have hAunb : ¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖ := by
    rintro ⟨C, hC⟩
    exact opA_unbounded ⟨C, fun u => by
      have h := hC ⟨e (u : H2), ⟨(u : H2), u.2, rfl⟩⟩
      rwa [conjPMap_apply, e.norm_map, e.norm_map] at h⟩
  have hPunb : ¬ ∃ C : ℝ, ∀ x : P.domain, ‖P x‖ ≤ C * ‖(x : H)‖ := by
    rintro ⟨C, hC⟩
    exact opP_unbounded ⟨C, fun u => by
      have h := hC ⟨e (u : H2), ⟨(u : H2), u.2, rfl⟩⟩
      rwa [conjPMap_apply, e.norm_map, e.norm_map] at h⟩
  have hAc : (A.domRestrict (A.domain ⊓ P.domain)).closure = A := by
    have h0c : (opA.domRestrict (opA.domain ⊓ opP.domain)).IsClosable := by
      have hcl : opA.IsClosed := by
        have hneg : (-opA).IsClosed := by
          rw [← opA_skewAdjoint]; exact opA.adjoint_isClosed dense_opA
        have hp : (opA.graph : Set (H2 × H2)) =
            (fun p : H2 × H2 => (p.1, -p.2)) ⁻¹' ((-opA).graph : Set (H2 × H2)) := by
          ext ⟨a, b⟩
          simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage]
          exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h1, by rw [LinearPMap.neg_apply, h2]⟩,
            fun ⟨x, h1, h2⟩ => ⟨x, h1, neg_inj.mp h2⟩⟩
        change IsClosed (opA.graph : Set (H2 × H2))
        rw [hp]; exact hneg.preimage (continuous_fst.prodMk continuous_snd.neg)
      exact hcl.isClosable.leIsClosable (LinearPMap.domRestrict_le)
    rw [hdom_inf, ← conjPMap_domRestrict, conjPMap_closure e _ h0c, opA_core]
  have hPc : (P.domRestrict (A.domain ⊓ P.domain)).closure = P := by
    have h0c : (opP.domRestrict (opA.domain ⊓ opP.domain)).IsClosable := by
      have hcl : opP.IsClosed := by rw [← opP_selfAdjoint]; exact opP.adjoint_isClosed dense_opP
      exact hcl.isClosable.leIsClosable (LinearPMap.domRestrict_le)
    rw [hdom_inf, ← conjPMap_domRestrict, conjPMap_closure e _ h0c, opP_core]
  obtain ⟨hclos, hdiss⟩ :=
    closable_and_dissipative_of_dissipative (A - P) hDd (diff_dissipative hAd hAadj hPpos)
  have hTcl : (A - P).closure = conjPMap e (opA - opP).closure := by
    rw [← conjPMap_sub, conjPMap_closure e (opA - opP) hclos0.1]
  have hdef : ∃ v : H, v ≠ 0 ∧ ‖v‖ ^ 2 = 8 / 3 ∧
      ∀ w : H,
        (∀ x : (A - P).closure.domain, inner ℂ w ((x : H) - (A - P).closure x) = 0) ↔
          ∃ c : ℂ, w = c • v := by
    refine ⟨e defVec, fun h => defVec_ne_zero (e.injective (h.trans (map_zero e).symm)),
      by rw [e.norm_map, defVec_norm_sq], fun w => ?_⟩
    have hiff : (∀ x : (A - P).closure.domain, inner ℂ w ((x : H) - (A - P).closure x) = 0) ↔
        (∀ u : (opA - opP).closure.domain,
          inner ℂ (e.symm w) ((u : H2) - (opA - opP).closure u) = 0) := by
      have h2 : (∀ x : (conjPMap e (opA - opP).closure).domain,
          inner ℂ w ((x : H) - conjPMap e (opA - opP).closure x) = 0) ↔
        (∀ u : (opA - opP).closure.domain,
          inner ℂ (e.symm w) ((u : H2) - (opA - opP).closure u) = 0) := by
        refine ⟨fun h u => ?_, fun h x => ?_⟩
        · have hx := h ⟨e (u : H2), ⟨(u : H2), u.2, rfl⟩⟩
          rw [conjPMap_apply, ← map_sub e, ← e.apply_symm_apply w, e.inner_map_map] at hx
          exact hx
        · obtain ⟨u, hu, hux⟩ : ∃ u ∈ (opA - opP).closure.domain, e u = (x : H) := x.2
          have hTx : conjPMap e (opA - opP).closure x = e ((opA - opP).closure ⟨u, hu⟩) := by
            rw [show x = ⟨e u, ⟨u, hu, rfl⟩⟩ from Subtype.ext hux.symm]
            exact conjPMap_apply e (opA - opP).closure ⟨u, hu⟩
          rw [hTx, ← hux, ← map_sub e, ← e.apply_symm_apply w, e.inner_map_map]
          exact h ⟨u, hu⟩
      exact (by rw [hTcl] : _ ↔ _).trans h2
    rw [hiff, defVec_orth_range.2 (e.symm w)]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← e.apply_symm_apply w, hc, map_smul]⟩,
      fun ⟨c, hc⟩ => ⟨c, by rw [hc, map_smul, e.symm_apply_apply]⟩⟩
  have hnot_onto_1 : ¬ ∀ y : H, ∃ x : (A - P).closure.domain,
      (1 : ℂ) • (x : H) - (A - P).closure x = y := by
    obtain ⟨v, hv_ne, -, hv_iff⟩ := hdef
    have hv_orth : ∀ x : (A - P).closure.domain, inner ℂ v ((x : H) - (A - P).closure x) = 0 :=
      (hv_iff v).mpr ⟨1, (one_smul ℂ v).symm⟩
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj v
    rw [one_smul] at hx
    have h0 := hv_orth x
    rw [hx, inner_self_eq_zero] at h0
    exact hv_ne h0
  have hnot_onto : ∀ μ : ℂ, 0 < μ.re →
      ¬ ∀ y : H, ∃ x : (A - P).closure.domain, μ • (x : H) - (A - P).closure x = y :=
    fun μ hμ hsurj => hnot_onto_1
      ((surjective_right_half_plane_iff hclos.closure_isClosed hdiss hμ
        (by norm_num : 0 < (1 : ℂ).re)).mp hsurj)
  exact ⟨H, instN, instI, hcomp, A, P, hAd, hPd, hAunb, hPunb, hAadj, hPadj, hPpos, hDd,
    hAc, hPc, hclos, hdiss, hdef, hnot_onto⟩

/-- Negative resolution of MathOverflow #273725 (Andre Henriques, July 2017): the strong sum
`(A - P).closure` of a skew-adjoint operator `A` and a positive self-adjoint operator `P` sharing
`A.domain ⊓ P.domain` as a common dense core need not be maximally dissipative. -/
theorem mathoverflow_273725 :
    ¬ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A P : H →ₗ.[ℂ] H),
      Dense (A.domain : Set H) → Dense (P.domain : Set H) →
      A.adjoint = -A → P.adjoint = P →
      (∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x))) →
      Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) →
      (A.domRestrict (A.domain ⊓ P.domain)).closure = A →
      (P.domRestrict (A.domain ⊓ P.domain)).closure = P →
      (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
        ∀ y : H, ∃ x : (A - P).closure.domain, (x : H) - (A - P).closure x = y := by
  intro hall
  obtain ⟨H, instN, instI, hcomp, A, P, hAd, hPd, -, -, hA, hP, hPpos, hDd, hAc, hPc,
    -, -, -, hnot⟩ := exists_unbounded_strong_sum_not_max_dissipative.{u}
  let _ : NormedAddCommGroup H := instN
  let _ : InnerProductSpace ℂ H := instI
  have honto := (@hall H instN instI hcomp A P hAd hPd hA hP hPpos hDd hAc hPc).2
  exact hnot 1 (by norm_num) fun y => by simpa only [one_smul] using honto y

end Mathoverflow273725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273725.main) :=
  Mathoverflow273725.mathoverflow_273725
