import OMAStatements.S_arxiv_1909_04872
import Mathlib

-- Credit: @Ethant35
/-!
# A normalized source and two truncations for the critical parameter

The route below would give arbitrarily small positive parameters. It does
not assume the asserted strict positivity of the infimum in Proposition 5.
The pointwise comparisons (9) and (22) present a difficulty near the
boundary. A function bounded above by C times distance, raised to the power
q−1 > 1, cannot dominate a positive multiple of distance there.

Write d for distance to the boundary. In the auxiliary problem the singular
term is cut off at d, the reaction argument is confined to [0,K], and the
positive forcing has prescribed d-weighted mass R. The unknown multiplier
is normalized by this mass. The remaining hypotheses are explicit below.

The proof separates a linear Dirichlet estimate, solvability with bounded
cutoffs, and an estimate ruling out concentration along large cutoffs.
It also treats the last estimate directly in the subcritical growth regime
specified in H3. No compactness of a family of original solutions is assumed.
-/

namespace OMA.R_arxiv_1909_04872_R1

open OMA.S_arxiv_1909_04872 MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

/-- Linear estimates for a signed forcing. Its negative part is controlled
by d^(-γ). The upper estimate has the scaling of interpolation between the
weighted mass and the supremum of the positive source. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ℓ : ℝ), 0 < ℓ → ∀ (u g h : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
    (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
    Integrable (fun z => d z * h z) μ →
    (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
    let R := ℓ * (∫ z in Ω, d z * h z)
    (∀ᵐ z ∂μ, (c * R - C) * d z ≤ u z) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, (ℓ * h z) ^ (n - 1) ≤ M) →
      ∀ᵐ z ∂μ, (max (u z) 0) ^ (n + 1) ≤ C * R ^ 2 * M

/-- Fixed point problem with a bounded reaction and a prescribed source
mass. No positivity, Hopf bound or uniform norm bound is required of u. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ f : Space n → ℝ → ℝ, ReactionHypotheses Ω f →
    ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, 1 ≤ K →
    ∃ (ℓ : ℝ) (u : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    let g := fun z => (max (u z) (d z)) ^ (-γ)
    let h := fun z => f z (min K (max (u z) (d z)))
    0 < ℓ ∧ HasZeroTraceGradient Ω u Du ∧ MemLp u ⊤ μ ∧ MemLp h ⊤ μ ∧ Integrable g μ ∧
    Integrable (fun z => d z * h z) μ ∧ ℓ * (∫ z in Ω, d z * h z) = R ∧
    ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)

/-- The open concentration estimate is only needed outside the class
f(x)^(n−1) = o(x^(n+1)) uniformly. At fixed mass it asks for arbitrarily
large caps along which the normalized source stays below the critical scale.
It does not require compactness, regularity or a bound on u itself. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ f : Space n → ℝ → ℝ, ReactionHypotheses Ω f →
    (¬ ∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → f z x ^ (n - 1) ≤ B + b * x ^ (n + 1)) →
    ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 1 ≤ L → ∃ K : ℝ, L ≤ K ∧
    ∀ ℓ ∈ Ioc (0 : ℝ) 1, ∀ (u : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    let g := fun z => (max (u z) (d z)) ^ (-γ)
    let h := fun z => f z (min K (max (u z) (d z)))
    HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
    (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
    Integrable (fun z => d z * h z) μ → ℓ * (∫ z in Ω, d z * h z) = R →
    (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
    ∀ᵐ z ∂μ, (ℓ * h z) ^ (n - 1) ≤ ε * K ^ (n + 1)

variable {n : ℕ} {Ω : Set (Space n)} {γ : ℝ} {f : Space n → ℝ → ℝ}

/-- The scalar obstruction to (9) and (22). At sufficiently small distances
t, a superlinear power of any u bounded above by C t fails to dominate v
whenever v is bounded below by c t. -/
theorem boundary_power_gap (q A C c : ℝ) (hq : 2 < q) (ha : 0 < A) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u v : ℝ, 0 ≤ u → u ≤ C * t → c * t ≤ v →
      A * u ^ (q - 1) < v := by
  have hq' : 0 < q - 2 := by linarith
  have ht : Tendsto (fun t : ℝ => t ^ (q - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (q - 2) (.inr hq'.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hq'.ne'] using h
  have he : Tendsto (fun t : ℝ => A * C ^ (q - 1) * t ^ (q - 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (A * C ^ (q - 1))
  filter_upwards [he.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with t htt htpos
  change 0 < t at htpos
  intro u v hu hu' hv
  calc
    _ ≤ A * (C * t) ^ (q - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hu' (by linarith)) ha.le
    _ = A * C ^ (q - 1) * t ^ (q - 2) * t := by
      rw [Real.mul_rpow hC.le htpos.le, show t ^ (q - 1) = t ^ (q - 2) * t by
        rw [show q - 1 = q - 2 + 1 by ring, Real.rpow_add htpos, Real.rpow_one]]
      ring
    _ < c * t := mul_lt_mul_of_pos_right htt htpos
    _ ≤ v := hv

theorem distance_control (hn : 2 ≤ n) (hΩ : IsC2Domain Ω) :
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    (∀ᵐ z ∂μ, 0 < d z) ∧ Integrable d μ ∧ Integrable (fun z => d z ^ 2) μ ∧
    0 < (∫ z in Ω, d z ^ 2) ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ᵐ z ∂μ, d z ≤ D := by
  intro μ d
  obtain ⟨ho, hcon, hb, _⟩ := hΩ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfr : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr
    ⟨hcon.nonempty, fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ hb)⟩
  have hpos : ∀ z ∈ Ω, 0 < d z := by
    intro z hz
    apply (isClosed_frontier.notMem_iff_infDist_pos hfr).mp
    intro h
    exact h.2 (ho.interior_eq.symm ▸ hz)
  have hK : IsCompact (closure Ω) :=
    hb.isCompact_closure
  have hd : Continuous d := Metric.continuous_infDist_pt _
  have h1 : IntegrableOn d Ω volume :=
    (hd.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have h2 : IntegrableOn (fun z => d z ^ 2) Ω volume :=
    ((hd.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hae : ∀ᵐ z ∂μ, z ∈ Ω := ae_restrict_mem ho.measurableSet
  refine ⟨hae.mono hpos, h1, h2, ?_, ?_⟩
  · apply (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg (d z)) h2).mpr
    have hsub : Ω ⊆ Function.support (fun z => d z ^ 2) :=
      fun z hz => pow_ne_zero 2 (hpos z hz).ne'
    have ht : 0 < volume.restrict Ω Ω := by
      rw [Measure.restrict_apply_self]
      exact ho.measure_pos volume hcon.nonempty
    exact ht.trans_le (measure_mono hsub)
  · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
    refine ⟨max 1 D, le_max_left _ _, hae.mono ?_⟩
    intro z hz
    exact (le_abs_self (d z)).trans ((show |d z| ≤ D by
      simpa only [Real.norm_eq_abs] using hD z (subset_closure hz)).trans (le_max_right _ _))

/-- A uniform bound on the original solution forces a positive lower
bound on the parameter, without H1, H2 or H3. This explains why a uniform
majorant as in (26) would need a separate proof. -/
theorem bounded_family (hΩ : IsC2Domain Ω) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ReactionHypotheses Ω f) {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0, ∀ ℓ : ℝ, 0 < ℓ → ∀ (u : Space n → ℝ) (Du : Space n → Space n),
      IsPositiveSolution Ω f γ ℓ u Du → (∀ᵐ z ∂volume.restrict Ω, u z ≤ M) → δ ≤ ℓ := by
  let μ := volume.restrict Ω
  obtain ⟨_, _, r, a, hr, _, ha, hub, _⟩ := hf
  let A := max 1 (lpNorm a ⊤ μ) * (1 + M ^ (r - 1))
  have hA : 0 < A := by unfold A; positivity
  have hmg := Real.rpow_pos_of_pos hM (-γ)
  refine ⟨M ^ (-γ) / A, div_pos hmg hA, ?_⟩
  intro ℓ hℓ u Du hu huM
  obtain ⟨htrace, _, hp, _, _, hw⟩ := hu
  obtain ⟨hg, hh, he⟩ := hw u Du htrace
  let G := fun z => u z ^ (-γ) * u z
  let H := fun z => f z (u z) * u z
  have hgp : ∀ᵐ z ∂μ, 0 < G z := hp.mono fun z hz =>
    mul_pos (Real.rpow_pos_of_pos hz _) hz
  have hG : 0 < ∫ z, G z ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hgp.mono fun _ h => h.le) hg).mpr
    have hs : Function.support G =ᵐ[μ] univ := hgp.mono fun z hz =>
      propext ⟨fun _ => mem_univ z, fun _ => hz.ne'⟩
    rw [measure_congr hs, Measure.restrict_apply_univ]
    exact hΩ.1.measure_pos volume hΩ.2.1.nonempty
  have hge : (∫ z, G z ∂μ) ≤ ℓ * (∫ z, H z ∂μ) := by
    rw [← he]
    exact le_add_of_nonneg_left (integral_nonneg fun z => real_inner_self_nonneg)
  have hpt : (fun z => M ^ (-γ) * H z) ≤ᵐ[μ] fun z => A * G z := by
    filter_upwards [hp, huM, hub, ae_le_lpNorm_exponent_top ha] with z hz hm hu' ha'
    have ha0 : a z ≤ max 1 (lpNorm a ⊤ μ) :=
      (le_abs_self _).trans ((show |a z| ≤ lpNorm a ⊤ μ from ha').trans (le_max_right _ _))
    have hfu : f z (u z) ≤ A := by
      refine (hu' _ hz.le).trans ?_
      exact mul_le_mul ha0 (add_le_add le_rfl (Real.rpow_le_rpow hz.le hm (by linarith)))
        (by positivity) (by positivity)
    have hlo := Real.rpow_le_rpow_of_nonpos hz hm (neg_nonpos.mpr hγ.1.le)
    have hcomp := (mul_le_mul_of_nonneg_left hfu hmg.le).trans
      (mul_le_mul_of_nonneg_right hlo hA.le)
    change M ^ (-γ) * (f z (u z) * u z) ≤ A * (u z ^ (-γ) * u z)
    linarith only [mul_le_mul_of_nonneg_right hcomp hz.le]
  have hi := integral_mono_ae (hh.const_mul (M ^ (-γ))) (hg.const_mul A) hpt
  change (∫ z, M ^ (-γ) * H z ∂μ) ≤ ∫ z, A * G z ∂μ at hi
  rw [integral_const_mul, integral_const_mul] at hi
  apply (div_le_iff₀ hA).mpr
  apply le_of_mul_le_mul_right _ hG
  calc
    _ ≤ M ^ (-γ) * (ℓ * (∫ z, H z ∂μ)) := mul_le_mul_of_nonneg_left hge hmg.le
    _ = ℓ * (M ^ (-γ) * (∫ z, H z ∂μ)) := by ring
    _ ≤ ℓ * (A * (∫ z, G z ∂μ)) := mul_le_mul_of_nonneg_left hi hℓ.le
    _ = _ := by ring

/-- The positivity clause of H(f) gives a single full-measure set on
which all nonnegative arguments work. Use countably many rational cutoffs. -/
theorem nonnegative_reaction (hf : ReactionHypotheses Ω f) :
    ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → 0 ≤ f z x := by
  obtain ⟨_, hzero, r, a, _, _, _, _, _, _, _, hglb, _⟩ := hf
  have hq : ∀ᵐ z ∂volume.restrict Ω, ∀ t : ℚ, (0 : ℝ) < t →
      ∀ x : ℝ, (t : ℝ) ≤ x → 0 ≤ f z x := by
    rw [ae_all_iff]
    intro t
    by_cases ht : (0 : ℝ) < t
    · obtain ⟨m, hm, he⟩ := hglb t ht
      filter_upwards [he] with z hz
      exact fun _ x hx => hm.le.trans (hz.1 ⟨x, hx, rfl⟩)
    · exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hzero, hq] with z hz hqz
  intro x hx
  rcases hx.eq_or_lt with he | hp
  · rw [← he, hz.2]
  obtain ⟨t, ht, htx⟩ := exists_rat_btwn hp
  exact hqz t ht x htx.le

/-- A sufficient exponent condition for eliminating the concentration
hypothesis. The growth coefficient need only be essentially bounded. -/
theorem subcritical_envelope (hf : ReactionHypotheses Ω f) {a : Space n → ℝ}
    (ha : MemLp a ⊤ (volume.restrict Ω)) {p : ℝ} (hp : 0 < p)
    (hexp : p * ((n - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ))
    (hfA : ∀ᵐ z ∂volume.restrict Ω, ∀ x ≥ (0 : ℝ), f z x ≤ a z * (1 + x ^ p)) :
    ∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → f z x ^ (n - 1) ≤ B + b * x ^ (n + 1) := by
  intro b hb
  let A := max 1 (lpNorm a ⊤ (volume.restrict Ω))
  have hA : 0 < A := by unfold A; positivity
  let e := p * ((n - 1 : ℕ) : ℝ)
  have hd : 0 < ((n + 1 : ℕ) : ℝ) - e := sub_pos.mpr hexp
  obtain ⟨T, hT, hT'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((2 * A) ^ (n - 1) / b)))).exists
  let B := (A * (1 + T ^ p)) ^ (n - 1)
  have hT0 : 0 < T := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [nonnegative_reaction hf, hfA, ae_le_lpNorm_exponent_top ha] with z hz hz' hbnd
  intro x hx
  have haz : a z ≤ A :=
    (le_abs_self _).trans ((show |a z| ≤ lpNorm a ⊤ (volume.restrict Ω) from hbnd).trans
      (le_max_right _ _))
  have hf' := (hz' x hx).trans (mul_le_mul_of_nonneg_right haz (by positivity))
  rcases le_total x T with hsmall | hlarge
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact pow_le_pow_left₀ (hz x hx) (hf'.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow hx hsmall hp.le)) hA.le)) _
  have hx0 := hT0.trans_le hlarge
  have hx1 := Real.one_le_rpow (hT.trans hlarge) hp.le
  have htop : f z x ≤ 2 * A * x ^ p := hf'.trans (by nlinarith)
  have he : (2 * A) ^ (n - 1) ≤ b * x ^ (((n + 1 : ℕ) : ℝ) - e) :=
    (div_le_iff₀' hb).mp (hT'.trans (Real.rpow_le_rpow hT0.le hlarge hd.le))
  apply le_add_of_nonneg_of_le hB
  calc
    _ ≤ (2 * A * x ^ p) ^ (n - 1) := pow_le_pow_left₀ (hz x hx) htop _
    _ = (2 * A) ^ (n - 1) * x ^ e := by rw [mul_pow, Real.rpow_mul_natCast hx]
    _ ≤ b * x ^ (((n + 1 : ℕ) : ℝ) - e) * x ^ e :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_natCast]

/-- The cutoffs automatically give the sign conditions for the linear estimate. -/
theorem cutoff_signs (hf : ReactionHypotheses Ω f) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {K : ℝ} (hK : 0 ≤ K) {d u : Space n → ℝ} (hd : ∀ᵐ z ∂volume.restrict Ω, 0 < d z) :
    ∀ᵐ z ∂volume.restrict Ω, 0 ≤ f z (min K (max (u z) (d z))) ∧
      0 ≤ (max (u z) (d z)) ^ (-γ) ∧ (max (u z) (d z)) ^ (-γ) ≤ d z ^ (-γ) := by
  filter_upwards [nonnegative_reaction hf, hd] with z hz hd'
  have hm := hd'.le.trans (le_max_right (u z) (d z))
  exact ⟨hz _ (le_min hK hm), Real.rpow_nonneg hm _,
    Real.rpow_le_rpow_of_nonpos hd' (le_max_right _ _) (neg_nonpos.mpr hγ.1.le)⟩

/-- Uniform superlinearity follows from the primitive growth and the
positive lower limit in H(f). The argument does not differentiate f. -/
theorem eventual_linear (hf : ReactionHypotheses Ω f) (B : ℝ) :
    ∃ M > 0, ∀ᵐ z ∂volume.restrict Ω, ∀ x ≥ M, B * x ≤ f z x := by
  obtain ⟨_, _, r, a, _, _, _, _, hprim, ⟨τ, β, _, _, hβ, hlim⟩, _⟩ := hf
  obtain ⟨M, hM, hF⟩ := hprim (B / 2)
  obtain ⟨L, hL, hfF⟩ := hlim (β / 2) (by linarith)
  refine ⟨max M L, lt_max_of_lt_left hM, ?_⟩
  filter_upwards [hF, hfF] with z hz hzz
  intro x hx
  have hxM := (le_max_left _ _).trans hx
  have hxL := (le_max_right _ _).trans hx
  have hx0 := hM.trans_le hxM
  have h1 := (le_div_iff₀ (sq_pos_of_pos hx0)).mp (hz x hxM)
  have h2 : 0 ≤ f z x * x - 2 * primitive f z x := by
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hx0 τ)).mp (hzz x hxL)
    exact (mul_nonneg (by linarith : 0 ≤ β - β / 2) (Real.rpow_nonneg hx0.le τ)).trans h
  apply le_of_mul_le_mul_right _ hx0
  linarith only [h1, h2]

/-- Choose the slope before its threshold is known. The mass can then
absorb the constant loss, even if this threshold is very large. -/
theorem choose_mass (c C I J t : ℝ) (hc : 0 < c) (hi : 0 < I) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, ∃ R : ℝ, 1 ≤ R ∧ 1 ≤ c * R - C ∧
      R < t * (B * ((c * R - C) * I - M * J)) := by
  refine ⟨2 / (t * c * I), by positivity, ?_⟩
  intro M
  obtain ⟨R, hR⟩ := exists_gt (max 1 (max ((C + 1) / c) (2 * (C * I + M * J) / (c * I))))
  obtain ⟨h1, h2, h3⟩ := (show 1 < R ∧ (C + 1) / c < R ∧ 2 * (C * I + M * J) / (c * I) < R
    by simpa only [max_lt_iff] using hR)
  have ha := (div_lt_iff₀ hc).mp h2
  have hb := (div_lt_iff₀ (mul_pos hc hi)).mp h3
  refine ⟨R, h1.le, by linarith, ?_⟩
  field_simp
  linarith only [hb]

/-- Integrate the affine lower bound on a clipped reaction. The losses
near the boundary cost M times the first moment of the distance. -/
theorem mass_lower {μ : Measure (Space n)} {d u h : Space n → ℝ} {a D K M B : ℝ}
    (ha : 0 ≤ a) (hB : 0 < B) (hM : 0 < M) (hK : a * D ≤ K)
    (hd : Integrable d μ) (hd2 : Integrable (fun z => d z ^ 2) μ)
    (hi : Integrable (fun z => d z * h z) μ)
    (hlo : ∀ᵐ z ∂μ, a * d z ≤ u z) (hD : ∀ᵐ z ∂μ, d z ≤ D)
    (hpos : ∀ᵐ z ∂μ, 0 < d z) (hh : ∀ᵐ z ∂μ, 0 ≤ h z)
    (hdef : ∀ z, h z = f z (min K (max (u z) (d z))))
    (hs : ∀ᵐ z ∂μ, ∀ x ≥ M, B * x ≤ f z x) :
    B * (a * (∫ z, d z ^ 2 ∂μ) - M * (∫ z, d z ∂μ)) ≤ ∫ z, d z * h z ∂μ := by
  have hi1 := hd2.const_mul a
  have hi2 := hd.const_mul M
  calc
    _ = ∫ z, B * (a * d z ^ 2 - M * d z) ∂μ := by
      rw [integral_const_mul, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      refine integral_mono_ae ((hi1.sub hi2).const_mul B) hi ?_
      filter_upwards [hlo, hD, hpos, hh, hs] with z hlu hdz hdz' hhz hsz
      have hclip : a * d z ≤ min K (max (u z) (d z)) :=
        le_min ((mul_le_mul_of_nonneg_left hdz ha).trans hK) (hlu.trans (le_max_left _ _))
      have hpt : B * (a * d z - M) ≤ h z := by
        by_cases hcut : M ≤ a * d z
        · rw [hdef]
          exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hM.le).trans hclip) hB.le).trans
            (hsz _ (hcut.trans hclip))
        · exact (mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)).trans hhz
      change B * (a * d z ^ 2 - M * d z) ≤ d z * h z
      linarith only [mul_le_mul_of_nonneg_left hpt hdz'.le]

/-- Below the growth threshold, an arbitrarily large cap with the desired
bound is obtained by elementary inequalities, uniformly in the solution. -/
theorem choose_cap (h3 : H3 ∨ (∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → f z x ^ (n - 1) ≤ B + b * x ^ (n + 1))) (hn : 2 ≤ n) (hΩ : IsC2Domain Ω)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hf : ReactionHypotheses Ω f) :
    ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 1 ≤ L → ∃ K : ℝ, L ≤ K ∧
    ∀ ℓ ∈ Ioc (0 : ℝ) 1, ∀ (u : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    let g := fun z => (max (u z) (d z)) ^ (-γ)
    let h := fun z => f z (min K (max (u z) (d z)))
    HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
    (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
    Integrable (fun z => d z * h z) μ → ℓ * (∫ z in Ω, d z * h z) = R →
    (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
    ∀ᵐ z ∂μ, (ℓ * h z) ^ (n - 1) ≤ ε * K ^ (n + 1) := by
  by_cases hsmall : ∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → f z x ^ (n - 1) ≤ B + b * x ^ (n + 1)
  · intro R _ ε hε L hL
    obtain ⟨B, _, hB⟩ := hsmall (ε / 2) (by linarith)
    let K := max L (B / (ε / 2))
    have hK : L ≤ K := le_max_left _ _
    have hK1 := hL.trans hK
    have hK0 : 0 ≤ K := by linarith
    have hKB : B ≤ ε / 2 * K ^ (n + 1) := by
      have he : B / (ε / 2) ≤ K := le_max_right _ _
      have hpow : K ≤ K ^ (n + 1) := by
        simpa using pow_le_pow_right₀ hK1 (show 1 ≤ n + 1 by omega)
      exact (div_le_iff₀' (by linarith : 0 < ε / 2)).mp (he.trans hpow)
    refine ⟨K, hK, ?_⟩
    intro ℓ hℓ u Du μ d g h _ _ _ _ hpos _ _ _
    filter_upwards [hB, hpos] with z hz hz'
    have h0 : 0 ≤ min K (max (u z) (d z)) :=
      le_min hK0 ((show 0 ≤ d z from Metric.infDist_nonneg).trans (le_max_right _ _))
    have hx : h z ^ (n - 1) ≤ B + ε / 2 * K ^ (n + 1) := by
      refine (hz _ h0).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 (min_le_left _ _) _) (by linarith)
    have hℓh : ℓ * h z ≤ h z := mul_le_of_le_one_left hz'.1 hℓ.2
    exact (pow_le_pow_left₀ (mul_nonneg hℓ.1.le hz'.1) hℓh _).trans (by linarith only [hx, hKB])
  · exact (h3.resolve_right hsmall) n hn Ω hΩ γ hγ f hf hsmall

/-- Once the interval [d,K] contains the solution almost everywhere, the
auxiliary weak equation is the original one for every Sobolev test pair. -/
theorem remove_cutoffs {u g h d : Space n → ℝ} {Du : Space n → Space n} {K ℓ : ℝ}
    (htrace : HasZeroTraceGradient Ω u Du) (hu : MemLp u ⊤ (volume.restrict Ω))
    (hg : Integrable g (volume.restrict Ω))
    (hweak : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) (volume.restrict Ω) ∧
      Integrable (fun z => h z * v z) (volume.restrict Ω) ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z))
    (hd : ∀ z, d z = Metric.infDist z (frontier Ω))
    (hpos : ∀ᵐ z ∂volume.restrict Ω, 0 < d z)
    (hlo : ∀ᵐ z ∂volume.restrict Ω, d z ≤ u z)
    (hhi : ∀ᵐ z ∂volume.restrict Ω, u z ≤ K)
    (hgdef : ∀ z, g z = (max (u z) (d z)) ^ (-γ))
    (hhdef : ∀ z, h z = f z (min K (max (u z) (d z)))) :
    IsPositiveSolution Ω f γ ℓ u Du := by
  have he : g =ᵐ[volume.restrict Ω] fun z => u z ^ (-γ) := by
    filter_upwards [hlo] with z hz
    rw [hgdef, max_eq_left hz]
  have he' : h =ᵐ[volume.restrict Ω] fun z => f z (u z) := by
    filter_upwards [hlo, hhi] with z hz hz'
    rw [hhdef, max_eq_left hz, min_eq_right hz']
  refine ⟨htrace, hu, ?_, hg.congr he, ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · filter_upwards [hpos, hlo] with z h1 h2 using h1.trans_le h2
  · filter_upwards [hlo] with z hz
    rwa [one_mul, ← hd z]
  · intro v Dv hv
    obtain ⟨hi, hj, hw⟩ := hweak v Dv hv
    have hgv := he.mul (Filter.EventuallyEq.refl (ae (volume.restrict Ω)) v)
    have hhv := he'.mul (Filter.EventuallyEq.refl (ae (volume.restrict Ω)) v)
    refine ⟨hi.congr hgv, hj.congr hhv, ?_⟩
    exact (congrArg (fun a => (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + a)
      (integral_congr_ae hgv).symm).trans (hw.trans
        (congrArg (fun a => ℓ * a) (integral_congr_ae hhv)))

/-- The normalization parameter can be made arbitrarily small. The order
of choices is slope, threshold, mass, cap, and finally the capped solution.
In particular the slope is uniform before the unknown multiplier is chosen. -/
theorem small_parameter (h1 : H1) (h2 : H2) (h3 : H3 ∨ (∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → f z x ^ (n - 1) ≤ B + b * x ^ (n + 1))) (hn : 2 ≤ n)
    (hΩ : IsC2Domain Ω) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hf : ReactionHypotheses Ω f)
    (b : ℝ) (hb : 0 < b) : ∃ ℓ ∈ admissible Ω f γ, ℓ < b := by
  let μ := volume.restrict Ω
  let d := fun z => Metric.infDist z (frontier Ω)
  obtain ⟨hp, hd, hd2, hi, D, hD, hdD⟩ := distance_control hn hΩ
  obtain ⟨c, C, hc, hC, hlin⟩ := h1 n hn Ω hΩ γ hγ
  let t := min 1 b
  have ht : 0 < t := lt_min zero_lt_one hb
  obtain ⟨B, hB, hchoice⟩ := choose_mass c C (∫ z in Ω, d z ^ 2) (∫ z in Ω, d z) t hc hi ht
  obtain ⟨M, hM, hs⟩ := eventual_linear hf B
  obtain ⟨R, hR, ha, hr⟩ := hchoice M
  have hR0 : 0 < R := by linarith
  let ε := 1 / (C * R ^ 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hL : 1 ≤ (c * R - C) * D := one_le_mul_of_one_le_of_one_le ha hD
  obtain ⟨K, hK, hk⟩ := choose_cap h3 hn hΩ hγ hf R hR ε hε _ hL
  obtain ⟨ℓ, u, Du, hℓ, hu, hub, hhb, hg, hdhi, heq, hw⟩ :=
    h2 n hn Ω hΩ γ hγ f hf R hR K (hL.trans hK)
  let g := fun z => (max (u z) (d z)) ^ (-γ)
  let h := fun z => f z (min K (max (u z) (d z)))
  have hsign : ∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ) :=
    cutoff_signs (u := u) hf hγ (zero_le_one.trans (hL.trans hK)) hp
  have hmass : ℓ * (∫ z in Ω, d z * h z) = R := heq
  have hbounds := hlin ℓ hℓ u g h Du hu hub hhb hg hsign hdhi hw
  dsimp only at hbounds
  rw [hmass] at hbounds
  obtain ⟨hlo, hhi⟩ := hbounds
  have hh0 : ∀ᵐ z ∂μ, 0 ≤ h z := hsign.mono fun _ h0 => h0.1
  have hforce := mass_lower (f := f) (u := u) (h := h) (d := d)
    (zero_le_one.trans ha) hB hM hK hd hd2 hdhi hlo hdD hp hh0 (fun _ => rfl) hs
  have hsmall : ℓ < t := by
    have hpos : 0 < ∫ z in Ω, d z * h z :=
      pos_of_mul_pos_right (hmass.symm ▸ hR0) hℓ.le
    by_contra! hle
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hforce ht.le).trans
      ((mul_le_mul_of_nonneg_right hle hpos.le).trans_eq hmass))) hr
  have hs1 : ℓ ∈ Ioc (0 : ℝ) 1 := ⟨hℓ, (hsmall.trans_le (min_le_left _ _)).le⟩
  have hsrc := hk ℓ hs1 u Du hu hub hhb hg hsign hdhi heq hw
  have hK0 : 0 < K := zero_lt_one.trans_le (hL.trans hK)
  have hup := hhi (ε * K ^ (n + 1)) (by positivity) hsrc
  have he : C * R ^ 2 * (ε * K ^ (n + 1)) = K ^ (n + 1) := by
    unfold ε
    field_simp
  rw [he] at hup
  have hmax : ∀ᵐ z ∂μ, u z ≤ K := by
    filter_upwards [hup] with z hzu
    exact (le_max_left _ (0 : ℝ)).trans
      ((pow_le_pow_iff_left₀ (le_max_right _ _) hK0.le (Nat.succ_ne_zero n)).mp hzu)
  have hmin : ∀ᵐ z ∂μ, d z ≤ u z := by
    filter_upwards [hlo, hp] with z hz hpz
    exact (le_mul_of_one_le_left hpz.le ha).trans hz
  refine ⟨ℓ, ⟨hℓ, u, Du, ?_⟩, hsmall.trans_le (min_le_right _ _)⟩
  exact remove_cutoffs (d := d) (h := h) (g := g) hu hub hg hw (fun _ => rfl)
    hp hmin hmax (fun _ => rfl) (fun _ => rfl)

/-- In particular, a growth bound with exponent p < (n+1)/(n−1) only
requires the first two inputs. The separate concentration problem is absent. -/
theorem small_parameter_of_growth (h1 : H1) (h2 : H2) (hn : 2 ≤ n)
    (hΩ : IsC2Domain Ω) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hf : ReactionHypotheses Ω f)
    {a : Space n → ℝ} (ha : MemLp a ⊤ (volume.restrict Ω)) {p : ℝ} (hp : 0 < p)
    (hexp : p * ((n - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ))
    (hfA : ∀ᵐ z ∂volume.restrict Ω, ∀ x ≥ (0 : ℝ), f z x ≤ a z * (1 + x ^ p))
    (b : ℝ) (hb : 0 < b) : ∃ ℓ ∈ admissible Ω f γ, ℓ < b :=
  small_parameter h1 h2 (Or.inr (subcritical_envelope hf ha hp hexp hfA)) hn hΩ hγ hf b hb

/-- A zero infimum is a consequence of the three estimates. The original
question only requires nonattainment. -/
theorem critical_zero (h1 : H1) (h2 : H2) (h3 : H3) (hn : 2 ≤ n)
    (hΩ : IsC2Domain Ω) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hf : ReactionHypotheses Ω f) :
    sInf (admissible Ω f γ) = 0 := by
  have hsmall := small_parameter h1 h2 (Or.inl h3) hn hΩ hγ hf
  obtain ⟨ℓ, hℓ, _⟩ := hsmall 1 zero_lt_one
  apply le_antisymm
  · by_contra! hpos
    obtain ⟨t, ht, hlt⟩ := hsmall _ hpos
    exact (not_lt_of_ge (csInf_le ⟨0, fun _ h => h.1.le⟩ ht)) hlt
  · exact le_csInf ⟨ℓ, hℓ⟩ (fun _ h => h.1.le)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1909_04872.main := by
  intro h1 h2 h3 n hn Ω hΩ γ hγ f hf hcrit
  exact (critical_zero h1 h2 h3 hn hΩ hγ hf).not_gt hcrit.1

end

end OMA.R_arxiv_1909_04872_R1
