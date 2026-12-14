import OMAStatements.S_mo_315890

/-
Crux (controlled_linearization). Let 𝕜 be any RCLike field and let X and Y
be any Hausdorff polynormable 𝕜-vector spaces with additive uniformities
and compatible real scalar actions. In each space suppose that every
subset S has compact closure whenever, for every continuous seminorm p,
there exists C : ℝ such that p x ≤ C for every x ∈ S. Let ι be any
countable type and let ℓ : ι → Y →L[𝕜] 𝕜 be any family such that for each
i there is a continuous seminorm p with ‖ℓ i y‖ ≤ p y for every y : Y,
and such that every y annihilated by all ℓ i is zero.
For every bijection F : X ≃ Y satisfying the following two estimates,
there exists a continuous real-linear equivalence X ≃L[ℝ] Y.
For every continuous seminorm p on Y there is a continuous seminorm q on X
such that p (F x - F x') ≤ q (x - x') for all x x' : X.
For every continuous seminorm p on X there is a continuous seminorm q on Y
such that p (F.symm y - F.symm y') ≤ q (y - y') for all y y' : Y.
-/

open Filter Set Topology
open OMA.S_mo_315890

universe u v w

namespace OMA
namespace NuclearUniform

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [AddCommGroup X] [Module 𝕜 X]
variable {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y]

private def SeminormBounded [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ p : Seminorm 𝕜 X, Continuous p → ∃ C : ℝ, ∀ x ∈ s, p x ≤ C

private def CompactBounds [TopologicalSpace X] : Prop :=
  ∀ s : Set X, SeminormBounded (𝕜 := 𝕜) s → IsCompact (closure s)

private lemma seminorm_nhds_zero [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    {s : Set X} (hs : s ∈ 𝓝 (0 : X)) :
    ∃ q : Seminorm 𝕜 X, Continuous q ∧ ∃ r > 0, {x | q x < r} ⊆ s := by
  classical
  let P : SeminormFamily 𝕜 X {p : Seminorm 𝕜 X // Continuous p} := fun p => p.val
  have hP : WithSeminorms P := PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨U, hU, hUs⟩ := hP.hasBasis.mem_iff.mp hs
  obtain ⟨F, r, hr, hF⟩ := (SeminormFamily.basisSets_iff P).mp hU
  refine ⟨F.sup P, ?_, r, hr, ?_⟩
  · change Continuous (fun x => (F.sup P) x)
    simp only [Seminorm.finset_sup_apply]
    exact NNReal.continuous_coe.comp (Continuous.finset_sup_apply
      (s := F) (fun p _ => p.property.subtype_mk _))
  · simpa [hF, Seminorm.ball, sub_zero] using hUs

section Uniform

variable [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
variable [UniformSpace Y] [IsUniformAddGroup Y]

omit [PolynormableSpace 𝕜 X] in
private lemma seminorm_entourage (p : Seminorm 𝕜 X) (hp : Continuous p)
    {r : ℝ} (hr : 0 < r) :
    {z : X × X | p (z.2 - z.1) < r} ∈ uniformity X := by
  rw [uniformity_eq_comap_nhds_zero]
  exact Filter.mem_comap.2 ⟨{x | p x < r},
    hp.continuousAt (gt_mem_nhds (by simpa using hr)), subset_rfl⟩

private lemma seminorm_uniform_basis {s : Set (X × X)} (hs : s ∈ uniformity X) :
    ∃ q : Seminorm 𝕜 X, Continuous q ∧
      ∃ r > 0, {z : X × X | q (z.2 - z.1) < r} ⊆ s := by
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hs
  obtain ⟨U, hU, hUs⟩ := hs
  obtain ⟨q, hq, r, hr, hqr⟩ := seminorm_nhds_zero (𝕜 := 𝕜) hU
  exact ⟨q, hq, r, hr, fun _ hz => hUs (hqr hz)⟩

private lemma affine_seminorm_bound {f : X → Y} (hf : UniformContinuous f)
    (p : Seminorm 𝕜 Y) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 X, Continuous q ∧
      ∀ x y, p (f x - f y) ≤ q (x - y) + 1 := by
  have hs : {z : X × X | p (f z.2 - f z.1) < 1} ∈ uniformity X :=
    uniformContinuous_iff_eventually.mp hf _
      (seminorm_entourage (X := Y) p hp zero_lt_one)
  obtain ⟨q, hq, r, hr, hsmall⟩ := seminorm_uniform_basis (𝕜 := 𝕜) hs
  let c : NNReal := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  refine ⟨c • q, hq.const_smul c, fun x y => ?_⟩
  let n : ℕ := ⌊(c • q) (x - y)⌋₊ + 1
  have hn : 0 < (n : ℝ) := by positivity
  have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let d : X := (n : 𝕜)⁻¹ • (x - y)
  have hqd : q d < r := by
    have hlarge : (c • q) (x - y) < (n : ℝ) := by
      simpa [n, Nat.cast_add] using Nat.lt_floor_add_one ((c • q) (x - y))
    change r⁻¹ * q (x - y) < (n : ℝ) at hlarge
    have hnum : q (x - y) < (n : ℝ) * r := by
      rwa [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hr] at hlarge
    change q ((n : 𝕜)⁻¹ • (x - y)) < r
    rw [show q ((n : 𝕜)⁻¹ • (x - y)) = _ from q.smul' _ _,
      norm_inv, RCLike.norm_natCast, inv_mul_eq_div, div_lt_iff₀ hn]
    change q (x - y) < r * (n : ℝ)
    rwa [mul_comm r]
  have hsteps (k : ℕ) : p (f (y + k • d) - f y) ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff : (y + (k + 1) • d) - (y + k • d) = d := by
        rw [succ_nsmul]
        abel
      have hstep := hsmall (a := (y + k • d, y + (k + 1) • d))
        (show q ((y + (k + 1) • d) - (y + k • d)) < r by rwa [hdiff])
      have htri : p (f (y + (k + 1) • d) - f y) ≤
          p (f (y + (k + 1) • d) - f (y + k • d)) +
            p (f (y + k • d) - f y) := by
        rw [← sub_add_sub_cancel (f (y + (k + 1) • d)) (f (y + k • d)) (f y)]
        exact map_add_le_add p _ _
      change p (f (y + (k + 1) • d) - f (y + k • d)) < 1 at hstep
      push_cast
      linarith
  have hxn : y + n • d = x := by
    dsimp [d]
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, mul_inv_cancel₀ hn', one_smul]
    abel
  have hbound := hsteps n
  rw [hxn] at hbound
  exact hbound.trans (by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (apply_nonneg (c • q) _)) _)

private lemma uniform_image_seminormBounded {f : X → Y} (hf : UniformContinuous f)
    {s : Set X} (hs : SeminormBounded (𝕜 := 𝕜) s) :
    SeminormBounded (𝕜 := 𝕜) (f '' s) := by
  intro p hp
  obtain ⟨q, hq, h⟩ := affine_seminorm_bound hf p hp
  obtain ⟨C, hC⟩ := hs q hq
  refine ⟨C + 1 + p (f 0), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc
    p (f x) = p ((f x - f 0) + f 0) := by rw [sub_add_cancel]
    _ ≤ p (f x - f 0) + p (f 0) := map_add_le_add p _ _
    _ ≤ C + 1 + p (f 0) := by
      have hh := h x 0
      rw [sub_zero] at hh
      linarith [hC x hx]

end Uniform

private lemma expansion_finite_net
    (p q : Seminorm 𝕜 X) (h : HasNuclearExpansion p q) (s : Set X)
    {C : ℝ} (hC : ∀ x ∈ s, q x ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set X, t ⊆ s ∧ t.Finite ∧ ∀ x ∈ s, ∃ y ∈ t, p (x - y) < ε := by
  letI : SeminormedAddCommGroup X := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 X := { norm_smul_le := fun a x => le_of_eq (p.smul' a x) }
  change ∃ (a : ℕ → 𝕜) (f : ℕ → X →ₗ[𝕜] 𝕜)
    (y : ℕ → UniformSpace.Completion X), _ at h
  obtain ⟨a, f, y, ha, hf, hy, hsum⟩ := h
  let K := ℕ → Metric.closedBall (0 : 𝕜) (max C 0)
  letI : CompactSpace (Metric.closedBall (0 : 𝕜) (max C 0)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : K → UniformSpace.Completion X := fun z => ∑' n, (a n * (z n : 𝕜)) • y n
  have hG : Continuous G := by
    refine continuous_tsum (u := fun n => ‖a n‖ * max C 0)
      (fun n => by fun_prop) (ha.mul_right _) ?_
    intro n z
    rw [norm_smul, norm_mul]
    have hz : ‖(z n : 𝕜)‖ ≤ max C 0 := by
      have hz' : dist (z n : 𝕜) 0 ≤ max C 0 := (z n).property
      rwa [dist_zero_right] at hz'
    calc
      ‖a n‖ * ‖(z n : 𝕜)‖ * ‖y n‖ ≤ ‖a n‖ * ‖(z n : 𝕜)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hy n) (by positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hz (norm_nonneg (a n))
  have hsub : (fun x : X => (x : UniformSpace.Completion X)) '' s ⊆ range G := by
    rintro _ ⟨x, hx, rfl⟩
    let z : K := fun n => ⟨f n x, by
      change dist (f n x) 0 ≤ max C 0
      rw [dist_zero_right]
      exact (hf n x).trans ((hC x hx).trans (le_max_left C 0))⟩
    exact ⟨z, (hsum x).tsum_eq⟩
  have htot : TotallyBounded s :=
    (totallyBounded_image_iff (UniformSpace.Completion.isUniformInducing_coe X)).mp
      ((isCompact_range hG).totallyBounded.subset hsub)
  obtain ⟨t, hts, ht, hc⟩ := totallyBounded_iff_subset.mp htot _
    (Metric.dist_mem_uniformity (α := X) hε)
  refine ⟨t, hts, ht, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  refine ⟨y, hy, ?_⟩
  change dist x y < ε at hxy
  rw [dist_eq_norm] at hxy
  exact hxy

private lemma nuclear_compact [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace 𝕜 X] [CompleteSpace X]
    (hN : IsNuclear (𝕜 := 𝕜) (E := X)) : CompactBounds (𝕜 := 𝕜) (X := X) := by
  intro s hs
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  rw [totallyBounded_iff_subset]
  intro U hU
  obtain ⟨p, hp, ε, hε, hsub⟩ := seminorm_uniform_basis (𝕜 := 𝕜) hU
  obtain ⟨q, hq, _, hexp⟩ := hN p hp
  obtain ⟨C, hC⟩ := hs q hq
  obtain ⟨t, hts, ht, hnet⟩ := expansion_finite_net p q hexp s hC hε
  refine ⟨t, hts, ht, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hnet x hx
  exact mem_iUnion₂.mpr ⟨y, hy, hsub (show p (y - x) < ε by
    rw [← neg_sub x y, map_neg_eq_map]
    exact hxy)⟩


private def Controls [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ p : Seminorm 𝕜 Y, Continuous p →
    ∃ q : Seminorm 𝕜 X, Continuous q ∧ ∀ x y, p (f x - f y) ≤ q (x - y)

private lemma seminorm_tendsto [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
    {ι : Type*} {l : Filter ι} {f : ι → X} {x : X}
    (h : ∀ p : Seminorm 𝕜 X, Continuous p →
      Tendsto (fun i => p (f i - x)) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  have hzero : Tendsto (fun i => f i - x) l (𝓝 0) := by
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨p, hp, r, hr, hsub⟩ := seminorm_nhds_zero (𝕜 := 𝕜) hs
    have he : ∀ᶠ i in l, p (f i - x) < r := h p hp (gt_mem_nhds hr)
    exact he.mono (fun _ hi => hsub hi)
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := x))

private lemma compact_bound_limit [TopologicalSpace X] (hX : CompactBounds (𝕜 := 𝕜) (X := X))
    {ι : Type*} (U : Ultrafilter ι) (f : ι → X)
    (hf : SeminormBounded (𝕜 := 𝕜) (range f)) :
    ∃ x, Tendsto f (U : Filter ι) (𝓝 x) := by
  have hm : ((U.map f : Ultrafilter X) : Filter X) ≤ 𝓟 (closure (range f)) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    change ∀ᶠ i in (U : Filter ι), f i ∈ closure (range f)
    exact Eventually.of_forall (fun i => subset_closure (mem_range_self i))
  obtain ⟨x, _, hx⟩ := (hX (range f) hf).ultrafilter_le_nhds (U.map f) hm
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x, hx⟩

private def scale (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) : 𝕜 := ↑(n + 1)
private noncomputable def error (n : ℕ) : ℝ := (↑(n + 1) : ℝ)⁻¹

private lemma scale_ne_zero (n : ℕ) : scale 𝕜 n ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

private lemma error_pos (n : ℕ) : 0 < error n := by
  unfold error
  positivity

private lemma error_tendsto : Tendsto error atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private def dilation (f : X → Y) (a : X) (b : Y) (n : ℕ) (x : X) : Y :=
  (scale 𝕜 n)⁻¹ • (f (scale 𝕜 n • x + a) - b)

private lemma dilation_control [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
    [UniformSpace Y] [IsUniformAddGroup Y] {f : X → Y} (hf : UniformContinuous f)
    (a : X) (b : Y) (p : Seminorm 𝕜 Y) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 X, Continuous q ∧
      ∀ n x y, p (dilation (𝕜 := 𝕜) f a b n x - dilation (𝕜 := 𝕜) f a b n y) ≤
        q (x - y) + error n := by
  obtain ⟨q, hq, h⟩ := affine_seminorm_bound hf p hp
  refine ⟨q, hq, fun n x y => ?_⟩
  let c := scale 𝕜 n
  have hnorm : ‖c‖ = ↑(n + 1) := RCLike.norm_natCast _
  have hni : ‖c⁻¹‖ = error n := by rw [norm_inv, hnorm]; rfl
  have hmul : error n * ‖c‖ = 1 := by
    rw [← hni, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (scale_ne_zero n))]
  have hmain := h (c • x + a) (c • y + a)
  rw [add_sub_add_right_eq_sub, ← smul_sub] at hmain
  change p (c⁻¹ • (f (c • x + a) - b) - c⁻¹ • (f (c • y + a) - b)) ≤ _
  rw [← smul_sub, sub_sub_sub_cancel_right]
  calc
    _ = error n * p (f (c • x + a) - f (c • y + a)) := by
      rw [← hni]
      exact p.smul' _ _
    _ ≤ error n * (q (c • (x - y)) + 1) :=
      mul_le_mul_of_nonneg_left hmain (error_pos n).le
    _ = _ := by
      rw [show q (c • (x - y)) = _ from q.smul' _ _, mul_add, ← mul_assoc, hmul,
        one_mul, mul_one]
      rfl

private lemma dilation_limit [TopologicalSpace X] [UniformSpace Y] [IsUniformAddGroup Y]
    {Fs : ℕ → X → Y} {F : X → Y} {l : Filter ℕ} [l.NeBot]
    (hF : ∀ x, Tendsto (fun n => Fs n x) l (𝓝 (F x))) (he : Tendsto error l (𝓝 0))
    (h : ∀ p : Seminorm 𝕜 Y, Continuous p →
      ∃ q : Seminorm 𝕜 X, Continuous q ∧
        ∀ n x y, p (Fs n x - Fs n y) ≤ q (x - y) + error n) :
    Controls (𝕜 := 𝕜) F := by
  intro p hp
  obtain ⟨q, hq, hb⟩ := h p hp
  refine ⟨q, hq, fun x y => ?_⟩
  have hl := hp.continuousAt.tendsto.comp ((hF x).sub (hF y))
  have hr := (tendsto_const_nhds (x := q (x - y))).add he
  simpa only [add_zero] using le_of_tendsto_of_tendsto' hl hr (fun n => hb n x y)

private lemma dilation_limit_apply [UniformSpace X] [IsUniformAddGroup X]
    [UniformSpace Y] [IsUniformAddGroup Y] [PolynormableSpace 𝕜 Y]
    {Fs : ℕ → X → Y} {F : X → Y} {l : Filter ℕ}
    (hF : ∀ x, Tendsto (fun n => Fs n x) l (𝓝 (F x))) (he : Tendsto error l (𝓝 0))
    (h : ∀ p : Seminorm 𝕜 Y, Continuous p →
      ∃ q : Seminorm 𝕜 X, Continuous q ∧
        ∀ n x y, p (Fs n x - Fs n y) ≤ q (x - y) + error n)
    {z : ℕ → X} {x : X} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun n => Fs n (z n)) l (𝓝 (F x)) := by
  apply seminorm_tendsto (𝕜 := 𝕜)
  intro p hp
  obtain ⟨q, hq, hb⟩ := h p hp
  have hl := hq.continuousAt.tendsto.comp (hz.sub (tendsto_const_nhds (x := x)))
  have hr := hp.continuousAt.tendsto.comp ((hF x).sub (tendsto_const_nhds (x := F x)))
  rw [sub_self, map_zero] at hl hr
  refine squeeze_zero (fun _ => apply_nonneg p _) (fun n => ?_) (by simpa using (hl.add he).add hr)
  calc
    p (Fs n (z n) - F x) =
        p ((Fs n (z n) - Fs n x) + (Fs n x - F x)) := by rw [sub_add_sub_cancel]
    _ ≤ p (Fs n (z n) - Fs n x) + p (Fs n x - F x) := map_add_le_add p _ _
    _ ≤ _ := add_le_add_left (hb n (z n) x) _

private lemma dilation_bounded [TopologicalSpace X] [TopologicalSpace Y]
    {Fs : ℕ → X → Y} (h0 : ∀ n, Fs n 0 = 0)
    (h : ∀ p : Seminorm 𝕜 Y, Continuous p →
      ∃ q : Seminorm 𝕜 X, Continuous q ∧
        ∀ n x y, p (Fs n x - Fs n y) ≤ q (x - y) + error n) (x : X) :
    SeminormBounded (𝕜 := 𝕜) (range (fun n => Fs n x)) := by
  intro p hp
  obtain ⟨q, _, hq⟩ := h p hp
  refine ⟨q x + 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hb := hq n x 0
  rw [h0, sub_zero, sub_zero] at hb
  have h1 : error n ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simp
  linarith

private lemma rescaled_equivalence [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
    [T2Space X] [UniformSpace Y] [IsUniformAddGroup Y] [PolynormableSpace 𝕜 Y] [T2Space Y]
    (e : X ≃ᵤ Y) (hX : CompactBounds (𝕜 := 𝕜) (X := X))
    (hY : CompactBounds (𝕜 := 𝕜) (X := Y)) :
    ∃ F : X ≃ Y, Controls (𝕜 := 𝕜) F ∧ Controls (𝕜 := 𝕜) F.symm := by
  classical
  let Fs := dilation (𝕜 := 𝕜) e 0 (e 0)
  let Gs := dilation (𝕜 := 𝕜) e.symm (e 0) 0
  have hFs0 (n : ℕ) : Fs n 0 = 0 := by simp [Fs, dilation]
  have hGs0 (n : ℕ) : Gs n 0 = 0 := by simp [Gs, dilation]
  have hGF (n : ℕ) (x : X) : Gs n (Fs n x) = x := by
    simp [Fs, Gs, dilation, smul_smul, scale_ne_zero]
  have hFG (n : ℕ) (y : Y) : Fs n (Gs n y) = y := by
    simp [Fs, Gs, dilation, smul_smul, scale_ne_zero]
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have he : Tendsto error (U : Filter ℕ) (𝓝 0) := error_tendsto.mono_left (Ultrafilter.of_le _)
  have hFs := dilation_control (𝕜 := 𝕜) e.uniformContinuous_toFun 0 (e 0)
  have hGs := dilation_control (𝕜 := 𝕜) e.uniformContinuous_invFun (e 0) 0
  choose F hF using fun x =>
    compact_bound_limit hY U (fun n => Fs n x) (dilation_bounded hFs0 hFs x)
  choose G hG using fun y =>
    compact_bound_limit hX U (fun n => Gs n y) (dilation_bounded hGs0 hGs y)
  have hleft (x : X) : G (F x) = x := by
    have ht := dilation_limit_apply hG he hGs (hF x)
    have ht' : Tendsto (fun _ : ℕ => x) (U : Filter ℕ) (𝓝 (G (F x))) :=
      ht.congr (fun n => hGF n x)
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  have hright (y : Y) : F (G y) = y := by
    have ht := dilation_limit_apply hF he hFs (hG y)
    have ht' : Tendsto (fun _ : ℕ => y) (U : Filter ℕ) (𝓝 (F (G y))) :=
      ht.congr (fun n => hFG n y)
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  exact ⟨⟨F, G, hleft, hright⟩, dilation_limit hF he hFs, dilation_limit hG he hGs⟩



private lemma expansion_separates (p q : Seminorm 𝕜 X) (h : HasNuclearExpansion p q) :
    ∃ f : ℕ → X →ₗ[𝕜] 𝕜, (∀ n x, ‖f n x‖ ≤ q x) ∧
      ∀ x, (∀ n, f n x = 0) → p x = 0 := by
  letI : SeminormedAddCommGroup X := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 X := { norm_smul_le := fun a x => le_of_eq (p.smul' a x) }
  change ∃ (a : ℕ → 𝕜) (f : ℕ → X →ₗ[𝕜] 𝕜)
    (y : ℕ → UniformSpace.Completion X), _ at h
  obtain ⟨a, f, y, _, hf, _, hs⟩ := h
  refine ⟨f, hf, fun x hx => ?_⟩
  have hz : HasSum (fun _ : ℕ => (0 : UniformSpace.Completion X)) ↑x := by
    simpa only [hx, mul_zero, zero_smul] using hs x
  have hzero : HasSum (fun _ : ℕ => (0 : UniformSpace.Completion X)) 0 := hasSum_zero
  have hnorm := congrArg norm (hz.unique hzero)
  change ‖x‖ = 0
  simpa only [UniformSpace.Completion.norm_coe, norm_zero] using hnorm

private lemma nuclear_coordinates [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace 𝕜 X] [TopologicalSpace.MetrizableSpace X]
    (hN : IsNuclear (𝕜 := 𝕜) (E := X)) :
    ∃ ℓ : (ℕ × ℕ) → X →L[𝕜] 𝕜,
      (∀ i, ∃ q : Seminorm 𝕜 X, Continuous q ∧ ∀ x, ‖ℓ i x‖ ≤ q x) ∧
      ∀ x, (∀ i, ℓ i x = 0) → x = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_antitone_basis (𝓝 (0 : X))
  have hSn (n : ℕ) : S n ∈ 𝓝 (0 : X) :=
    hS.toHasBasis.mem_iff.mpr ⟨n, trivial, subset_rfl⟩
  choose p hp r hr hsub using fun n => seminorm_nhds_zero (𝕜 := 𝕜) (hSn n)
  choose q hq _ he using fun n => hN (p n) (hp n)
  choose f hf hsep using fun n => expansion_separates (p n) (q n) (he n)
  have hc (i j : ℕ) : Continuous (f i j) := by
    apply (PolynormableSpace.withSeminorms 𝕜 X).continuous_normedSpace_rng 𝕜
    refine ⟨{⟨q i, hq i⟩}, 1, ?_⟩
    intro x
    rw [Finset.sup_singleton, one_smul]
    exact hf i j x
  refine ⟨fun i => ⟨f i.1 i.2, hc _ _⟩, fun i => ⟨q i.1, hq _, hf _ _⟩, ?_⟩
  intro x hx
  have hpx (n : ℕ) : p n x = 0 := hsep n x (fun j => hx (n,j))
  have hmem (V : Set X) (hV : V ∈ 𝓝 (0 : X)) : x ∈ V := by
    obtain ⟨n, _, hn⟩ := hS.toHasBasis.mem_iff.mp hV
    exact hn (hsub n (show p n x < r n by rw [hpx]; exact hr n))
  have ht : Tendsto (fun _ : Unit => x) (pure ()) (𝓝 0) := by
    exact tendsto_def.mpr (fun V hV => by simpa using hmem V hV)
  exact tendsto_nhds_unique tendsto_const_nhds ht

private lemma seminorm_smul_real [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (p : Seminorm 𝕜 X) (a : ℝ) (x : X) : p (a • x) = ‖a‖ * p x := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 a x]
  calc
    _ = ‖(algebraMap ℝ 𝕜) a‖ * p x := p.smul' _ _
    _ = _ := by rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs]

private lemma line_quotient_bound [TopologicalSpace X] [TopologicalSpace Y]
    [Module ℝ X] [Module ℝ Y] [IsScalarTower ℝ 𝕜 X] [IsScalarTower ℝ 𝕜 Y]
    {F : X → Y} (hF : Controls (𝕜 := 𝕜) F) (p : Seminorm 𝕜 Y) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 X, Continuous q ∧ ∀ (b x : X) (a : ℝ), a ≠ 0 →
      p (a⁻¹ • (F (b + a • x) - F b)) ≤ q x := by
  obtain ⟨q, hq, hb⟩ := hF p hp
  refine ⟨q, hq, fun b x a ha => ?_⟩
  rw [seminorm_smul_real, norm_inv]
  calc
    ‖a‖⁻¹ * p (F (b + a • x) - F b) ≤ ‖a‖⁻¹ * q ((b + a • x) - b) :=
      mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
    _ = _ := by
      rw [add_sub_cancel_left, seminorm_smul_real, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]

open MeasureTheory in
private lemma finite_direction_derivative [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [UniformSpace Y] [IsUniformAddGroup Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [ContinuousSMul ℝ X]
    {ι : Type*} [Countable ι] {ℓ : ι → Y →L[𝕜] 𝕜}
    (hℓ : ∀ i, ∃ p : Seminorm 𝕜 Y, Continuous p ∧ ∀ y, ‖ℓ i y‖ ≤ p y)
    (hsep : ∀ y, (∀ i, ℓ i y = 0) → y = 0)
    (hY : CompactBounds (𝕜 := 𝕜) (X := Y)) {F : X → Y} (hF : Controls (𝕜 := 𝕜) F)
    {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] X) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ b : Fin d → ℝ, ∃ D : (Fin d → ℝ) →ₗ[ℝ] Y,
      ∀ v, Tendsto (fun n => (error n)⁻¹ •
        (F (L b + error n • L v) - F (L b))) (U : Filter ℕ) (𝓝 (D v)) := by
  classical
  let μ : Measure (Fin d → ℝ) := Measure.addHaar
  have hae : ∀ᵐ b ∂μ, ∀ i, DifferentiableAt ℝ (fun v => ℓ i (F (L v))) b := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    obtain ⟨p, hp, hb⟩ := hℓ i
    obtain ⟨q, hq, hc⟩ := hF p hp
    let q' := (q.restrictScalars ℝ).comp L
    have hq' : Continuous q' := hq.comp L.continuous_of_finiteDimensional
    obtain ⟨C, hC, hb'⟩ := q'.bound_of_continuous_normedSpace hq'
    have hlip : LipschitzWith ⟨C, hC.le⟩ (fun v => ℓ i (F (L v))) := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      apply (hb _).trans ((hc _ _).trans ?_)
      rw [← L.map_sub]
      exact hb' (v - w)
    exact hlip.ae_differentiableAt
  obtain ⟨b, hb⟩ := hae.exists
  let H (v : Fin d → ℝ) (n : ℕ) :=
    (error n)⁻¹ • (F (L b + error n • L v) - F (L b))
  have hbound (v : Fin d → ℝ) : SeminormBounded (𝕜 := 𝕜) (range (H v)) := by
    intro p hp
    obtain ⟨q, _, hq⟩ := line_quotient_bound hF p hp
    refine ⟨q (L v), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hq _ _ _ (error_pos n).ne'
  choose D hD using fun v => compact_bound_limit hY U (H v) (hbound v)
  let J (i : ι) := fderiv ℝ (fun v => ℓ i (F (L v))) b
  have hDℓ (i : ι) (v : Fin d → ℝ) : ℓ i (D v) = J i v := by
    have ht : Tendsto error (U : Filter ℕ) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨error_tendsto.mono_left hU,
        Eventually.of_forall (fun n => (error_pos n).ne')⟩
    have hd : HasDerivAt (fun a : ℝ => ℓ i (F (L (b + a • v)))) (J i v) 0 :=
      (hb i).hasFDerivAt.hasLineDerivAt v
    have hdiff := hd.tendsto_slope.comp ht
    have hin : Tendsto (fun n => ℓ i (H v n)) (U : Filter ℕ) (𝓝 (J i v)) := by
      apply hdiff.congr
      intro n
      let l := (ℓ i).restrictScalars ℝ
      change slope (fun a : ℝ => l (F (L (b + a • v)))) 0 (error n) = l (H v n)
      rw [slope_def_module, sub_zero]
      dsimp only [H]
      rw [map_smul, map_sub, zero_smul, add_zero, L.map_add, L.map_smul]
    exact tendsto_nhds_unique ((ℓ i).continuous.continuousAt.tendsto.comp (hD v)) hin
  have hj (y z : Y) (h : ∀ i, ℓ i y = ℓ i z) : y = z := by
    apply sub_eq_zero.mp
    apply hsep
    intro i
    simp [map_sub, h i]
  let D' : (Fin d → ℝ) →ₗ[ℝ] Y :=
    { toFun := D
      map_add' := fun x y => hj _ _ (fun i => by simp [hDℓ, map_add])
      map_smul' := fun c x => hj _ _ (fun i => by
        let l := (ℓ i).restrictScalars ℝ
        change l (D (c • x)) = l (c • D x)
        rw [map_smul]
        change ℓ i (D (c • x)) = c • ℓ i (D x)
        rw [hDℓ, hDℓ, map_smul]) }
  exact ⟨b, D', hD⟩



private lemma controls_uniformContinuous [UniformSpace X] [IsUniformAddGroup X]
    [UniformSpace Y] [IsUniformAddGroup Y] [PolynormableSpace 𝕜 Y]
    {f : X → Y} (h : Controls (𝕜 := 𝕜) f) : UniformContinuous f := by
  rw [uniformContinuous_iff_eventually]
  intro U hU
  obtain ⟨p, hp, r, hr, hpr⟩ := seminorm_uniform_basis (𝕜 := 𝕜) hU
  obtain ⟨q, hq, hb⟩ := h p hp
  exact Filter.mem_of_superset (seminorm_entourage q hq hr)
    (fun z hz => hpr ((hb z.2 z.1).trans_lt hz))

private lemma quotient_bounds_both [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [UniformSpace Y] [IsUniformAddGroup Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (F : X ≃ Y) (hG : Controls (𝕜 := 𝕜) F.symm)
    (p : Seminorm 𝕜 X) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 Y, Continuous q ∧ ∀ (b x : X) (a : ℝ), a ≠ 0 →
      p x ≤ q (a⁻¹ • (F (b + a • x) - F b)) := by
  obtain ⟨q, hq, hb⟩ := hG p hp
  refine ⟨q, hq, fun b x a ha => ?_⟩
  have h := hb (F (b + a • x)) (F b)
  simp only [Equiv.symm_apply_apply, add_sub_cancel_left, seminorm_smul_real] at h
  rw [seminorm_smul_real, norm_inv]
  calc
    p x = ‖a‖⁻¹ * (‖a‖ * p x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma controlled_linearization [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace 𝕜 X] [T2Space X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [UniformSpace Y] [IsUniformAddGroup Y] [PolynormableSpace 𝕜 Y] [T2Space Y]
    [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : Type*} [Countable ι] {ℓ : ι → Y →L[𝕜] 𝕜}
    (hℓ : ∀ i, ∃ p : Seminorm 𝕜 Y, Continuous p ∧ ∀ y, ‖ℓ i y‖ ≤ p y)
    (hsep : ∀ y, (∀ i, ℓ i y = 0) → y = 0)
    (hX : CompactBounds (𝕜 := 𝕜) (X := X)) (hY : CompactBounds (𝕜 := 𝕜) (X := Y))
    (F : X ≃ Y) (hF : Controls (𝕜 := 𝕜) F) (hG : Controls (𝕜 := 𝕜) F.symm) :
    Nonempty (X ≃L[ℝ] Y) := by
  classical
  letI : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  letI : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  let U₀ := Ultrafilter.of (atTop : Filter ℕ)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let V (s : Finset X) := Submodule.span ℝ (s : Set X)
  let H (b x : X) (n : ℕ) : Y := (error n)⁻¹ • (F (b + error n • x) - F b)
  have hfinite (s : Finset X) :
      ∃ b : X, ∃ D : V s →ₗ[ℝ] Y,
        ∀ v : V s, Tendsto (H b v) (U₀ : Filter ℕ) (𝓝 (D v)) := by
    letI : FiniteDimensional ℝ (V s) := FiniteDimensional.span_of_finite ℝ s.finite_toSet
    let E := (Module.finBasis ℝ (V s)).equivFun
    let L := (V s).subtype.comp E.symm.toLinearMap
    obtain ⟨b, D, hD⟩ := finite_direction_derivative hℓ hsep hY hF L U₀ (Ultrafilter.of_le _)
    refine ⟨L b, D.comp E.toLinearMap, fun v => ?_⟩
    have hv : L (E v) = v := by simp [L]
    simpa only [H, hv, LinearMap.comp_apply, LinearEquiv.coe_coe] using hD (E v)
  choose b D hD using hfinite
  let A (s : Finset X) (x : X) : Y := if hx : x ∈ V s then D s ⟨x, hx⟩ else 0
  have hA (s : Finset X) {x : X} (hx : x ∈ V s) :
      Tendsto (H (b s) x) (U₀ : Filter ℕ) (𝓝 (A s x)) := by
    simpa only [A, dif_pos hx] using hD s ⟨x, hx⟩
  have hv (s : Finset X) {x : X} (hx : x ∈ s) : x ∈ V s :=
    Submodule.subset_span hx
  have hmem (x : X) : ∀ᶠ s in (U : Filter (Finset X)), x ∈ V s :=
    ((eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      (fun s hs => hv s (hs (Finset.mem_singleton_self x)))
  have hupper (p : Seminorm 𝕜 Y) (hp : Continuous p) :
      ∃ q : Seminorm 𝕜 X, Continuous q ∧ ∀ s x, p (A s x) ≤ q x := by
    obtain ⟨q, hq, hh⟩ := line_quotient_bound hF p hp
    refine ⟨q, hq, fun s x => ?_⟩
    by_cases hx : x ∈ V s
    · exact le_of_tendsto' (hp.continuousAt.tendsto.comp (hA s hx))
        (fun n => hh _ _ _ (error_pos n).ne')
    · simp [A, hx, apply_nonneg]
  have hlower (p : Seminorm 𝕜 X) (hp : Continuous p) :
      ∃ q : Seminorm 𝕜 Y, Continuous q ∧ ∀ s x, x ∈ V s → p x ≤ q (A s x) := by
    obtain ⟨q, hq, hh⟩ := quotient_bounds_both F hG p hp
    exact ⟨q, hq, fun s x hx => ge_of_tendsto' (hq.continuousAt.tendsto.comp (hA s hx))
      (fun n => hh _ _ _ (error_pos n).ne')⟩
  have hb (x : X) : SeminormBounded (𝕜 := 𝕜) (range (fun s => A s x)) := by
    intro p hp
    obtain ⟨q, _, hq⟩ := hupper p hp
    exact ⟨q x, by rintro _ ⟨s, rfl⟩; exact hq _ _⟩
  choose T hT using fun x => compact_bound_limit hY U (fun s => A s x) (hb x)
  have hTadd (x y : X) : T (x + y) = T x + T y := by
    apply tendsto_nhds_unique (hT (x + y))
    apply ((hT x).add (hT y)).congr'
    filter_upwards [hmem x, hmem y] with s hx hy
    simp only [A, dif_pos hx, dif_pos hy, dif_pos ((V s).add_mem hx hy)]
    exact (D s).map_add ⟨x, hx⟩ ⟨y, hy⟩ |>.symm
  have hTsmul (c : ℝ) (x : X) : T (c • x) = c • T x := by
    letI : ContinuousSMul 𝕜 Y := (PolynormableSpace.withSeminorms 𝕜 Y).continuousSMul
    letI : ContinuousSMul ℝ Y := IsScalarTower.continuousSMul 𝕜
    apply tendsto_nhds_unique (hT (c • x))
    apply ((tendsto_const_nhds (x := c)).smul (hT x)).congr'
    filter_upwards [hmem x] with s hx
    simp only [A, dif_pos hx, dif_pos ((V s).smul_mem c hx)]
    exact (D s).map_smul c ⟨x, hx⟩ |>.symm
  let M : X →ₗ[ℝ] Y := ⟨⟨T, hTadd⟩, hTsmul⟩
  have hc : Controls (𝕜 := 𝕜) M := by
    intro p hp
    obtain ⟨q, hq, hh⟩ := hupper p hp
    refine ⟨q, hq, fun x y => ?_⟩
    rw [← M.map_sub]
    exact le_of_tendsto' (hp.continuousAt.tendsto.comp (hT (x - y))) (fun s => hh s _)
  have hl (p : Seminorm 𝕜 X) (hp : Continuous p) :
      ∃ q : Seminorm 𝕜 Y, Continuous q ∧ ∀ x, p x ≤ q (M x) := by
    obtain ⟨q, hq, hh⟩ := hlower p hp
    exact ⟨q, hq, fun x => ge_of_tendsto (hq.continuousAt.tendsto.comp (hT x))
      ((hmem x).mono (fun s hs => hh s x hs))⟩
  have hmc := (controls_uniformContinuous hc).continuous
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    have ht : Tendsto (fun _ : Unit => x) (pure ()) (𝓝 0) := by
      apply seminorm_tendsto (𝕜 := 𝕜)
      intro p hp
      obtain ⟨q, _, hq⟩ := hl p hp
      have hx' : p x = 0 := le_antisymm (by simpa [hx] using hq x) (apply_nonneg p _)
      simpa only [sub_zero, hx'] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hsurj : Function.Surjective M := by
    intro y
    let W (a : ℝ) (z : X) := a⁻¹ • (F.symm (F z + a • y) - z)
    let S := {x | ∃ (a : ℝ) (z : X), a ≠ 0 ∧ x = W a z}
    have hS : SeminormBounded (𝕜 := 𝕜) S := by
      intro p hp
      obtain ⟨q, _, hq⟩ := line_quotient_bound hG p hp
      refine ⟨q y, ?_⟩
      rintro _ ⟨a, z, ha, rfl⟩
      simpa only [W, Equiv.symm_apply_apply] using hq (F z) y a ha
    let K := closure S
    have hK : IsCompact K := hX S hS
    have hclosed : IsClosed (M '' K) := (hK.image hmc).isClosed
    suffices hy : y ∈ closure (M '' K) by
      rw [hclosed.closure_eq] at hy
      obtain ⟨x, _, hx⟩ := hy
      exact ⟨x, hx⟩
    apply mem_closure_iff_nhds.mpr
    intro O hO
    have hO' : (fun z : Y => z + y) ⁻¹' O ∈ 𝓝 0 :=
      (continuous_id.add continuous_const).continuousAt (by simpa using hO)
    obtain ⟨p, hp, r, hr, hOsub⟩ := seminorm_nhds_zero (𝕜 := 𝕜) hO'
    obtain ⟨q, hq, hqp⟩ := hF p hp
    obtain ⟨s, hsK, hs, hnet⟩ := totallyBounded_iff_subset.mp hK.totallyBounded _
      (seminorm_entourage q hq (half_pos hr))
    have hsV : ∀ᶠ t in (U : Filter (Finset X)), ∀ x ∈ s, x ∈ V t :=
      ((eventually_ge_atTop hs.toFinset).filter_mono (Ultrafilter.of_le _)).mono
        (fun t ht x hx => hv t (ht (hs.mem_toFinset.mpr hx)))
    have hsT : ∀ᶠ t in (U : Filter (Finset X)), ∀ x ∈ s, p (M x - A t x) < r / 2 := by
      apply hs.eventually_all.mpr
      intro x _
      have ht := hp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := M x)).sub (hT x))
      rw [show T x = M x from rfl, sub_self, map_zero] at ht
      exact ht (gt_mem_nhds (half_pos hr))
    obtain ⟨t, htV, htT⟩ := (hsV.and hsT).exists
    let w (n : ℕ) := W (error n) (b t)
    have hw (n : ℕ) : w n ∈ K :=
      subset_closure ⟨error n, b t, (error_pos n).ne', rfl⟩
    have hf : ∃ x ∈ s, ∃ᶠ n in (U₀ : Filter ℕ), q (x - w n) < r / 2 := by
      by_contra! hn
      have hn' : ∀ᶠ n in (U₀ : Filter ℕ), ∀ x ∈ s, r / 2 ≤ q (x - w n) := by
        apply hs.eventually_all.mpr
        intro x hx
        exact hn x hx
      obtain ⟨n, hbad⟩ := hn'.exists
      obtain ⟨x, hx, hgood⟩ := mem_iUnion₂.mp (hnet (hw n))
      exact (not_lt_of_ge (hbad x hx)) hgood
    obtain ⟨x, hx, hfreq⟩ := hf
    have hclose : p (A t x - y) ≤ r / 2 := by
      refine le_of_tendsto_of_frequently
        (hp.continuousAt.tendsto.comp ((hA t (htV x hx)).sub tendsto_const_nhds)) ?_
      apply hfreq.mono
      intro n hn
      have hinv : F (b t + error n • w n) = F (b t) + error n • y := by
        simp only [w, W, smul_smul, mul_inv_cancel₀ (error_pos n).ne', one_smul]
        rw [add_sub_left_comm, sub_self, add_zero, Equiv.apply_symm_apply]
      have hprod : ‖error n‖⁻¹ * ‖error n‖ = 1 :=
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (error_pos n).ne')
      have heq : H (b t) x n - y =
          (error n)⁻¹ • (F (b t + error n • x) - F (b t + error n • w n)) := by
        change (error n)⁻¹ • (F (b t + error n • x) - F (b t)) - y = _
        rw [hinv]
        rw [sub_add_eq_sub_sub, smul_sub (error n)⁻¹ (_ - _) (error n • y),
          smul_smul, inv_mul_cancel₀ (error_pos n).ne', one_smul]
      change p (H (b t) x n - y) ≤ r / 2
      rw [heq, seminorm_smul_real, norm_inv]
      apply le_of_lt
      calc
        _ ≤ ‖error n‖⁻¹ * q ((b t + error n • x) - (b t + error n • w n)) :=
          mul_le_mul_of_nonneg_left (hqp _ _) (by positivity)
        _ = q (x - w n) := by
          rw [add_sub_add_left_eq_sub, ← smul_sub, seminorm_smul_real, ← mul_assoc, hprod, one_mul]
        _ < _ := hn
    have hpclose : p (M x - y) < r := calc
      p (M x - y) = p ((M x - A t x) + (A t x - y)) := by rw [sub_add_sub_cancel]
      _ ≤ _ := map_add_le_add p _ _
      _ < _ := by linarith [htT x hx]
    have hOx : M x ∈ O := by
      have := hOsub hpclose
      simpa only [mem_preimage, sub_add_cancel] using this
    exact ⟨M x, hOx, x, hsK hx, rfl⟩
  let e := LinearEquiv.ofBijective M ⟨hinj, hsurj⟩
  have hcinv : Controls (𝕜 := 𝕜) e.symm := by
    intro p hp
    obtain ⟨q, hq, hh⟩ := hl p hp
    refine ⟨q, hq, fun x y => ?_⟩
    have hm (a b : Y) : e.symm (a - b) = e.symm a - e.symm b := e.symm.map_sub a b
    rw [← hm]
    have he (z : Y) : M (e.symm z) = z := e.apply_symm_apply z
    simpa only [he] using hh (e.symm (x - y))
  exact ⟨⟨e, hmc, (controls_uniformContinuous hcinv).continuous⟩⟩



private lemma real_linear_control [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
    [UniformSpace Y] [IsUniformAddGroup Y] [Module ℝ X] [Module ℝ Y]
    [IsScalarTower ℝ 𝕜 X] [IsScalarTower ℝ 𝕜 Y] (T : X →L[ℝ] Y) :
    Controls (𝕜 := 𝕜) T := by
  intro p hp
  obtain ⟨q, hq, h⟩ := affine_seminorm_bound T.uniformContinuous p hp
  refine ⟨q, hq, fun x y => ?_⟩
  have ht := (tendsto_const_nhds (x := q (x - y))).add error_tendsto
  rw [add_zero] at ht
  apply ge_of_tendsto' ht
  intro n
  let a : ℝ := ↑(n + 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb := h (a • x) (a • y)
  simp only [map_smul, ← smul_sub, seminorm_smul_real, Real.norm_of_nonneg ha.le] at hb
  change p (T x - T y) ≤ q (x - y) + a⁻¹
  calc
    _ ≤ (a * q (x - y) + 1) / a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using hb)
    _ = _ := by rw [add_div, mul_comm a, mul_div_cancel_right₀ _ ha.ne', one_div]

private def HasRealExpansion [Module ℝ X] (p q : Seminorm 𝕜 X) : Prop :=
  letI : SeminormedAddCommGroup X := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 X := { norm_smul_le := fun a x => le_of_eq (p.smul' a x) }
  ∃ (a : ℕ → ℝ) (f : ℕ → X →ₗ[ℝ] ℝ) (y : ℕ → UniformSpace.Completion X),
    Summable (fun n => ‖a n‖) ∧
    (∀ n x, ‖f n x‖ ≤ q x) ∧
    (∀ n, ‖y n‖ ≤ 1) ∧
    ∀ x, HasSum (fun n => (RCLike.ofReal (a n * f n x) : 𝕜) • y n)
      (x : UniformSpace.Completion X)

private lemma norm_I_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split <;> norm_num

private lemma complexify_expansion [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {p q Q : Seminorm 𝕜 X} (hQ : ∀ x, q x + q x ≤ Q x)
    (h : HasRealExpansion p q) :
    HasNuclearExpansion p Q := by
  letI : SeminormedAddCommGroup X := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 X := { norm_smul_le := fun a x => le_of_eq (p.smul' a x) }
  change ∃ (a : ℕ → ℝ) (f : ℕ → X →ₗ[ℝ] ℝ) (y : ℕ → UniformSpace.Completion X), _ at h
  obtain ⟨a, f, y, ha, hf, hy, hs⟩ := h
  let I : 𝕜 := RCLike.I
  let c : 𝕜 := 1 - I * I
  have hc : c ≠ 0 := by
    rcases (RCLike.I_mul_I (K := 𝕜)) with hI | hI
    · simp [c, I, hI]
    · change 1 - I * I ≠ 0
      rw [show I * I = -1 from hI, sub_neg_eq_add]
      norm_num
  let A (n : ℕ) : 𝕜 := c⁻¹ * RCLike.ofReal (a n)
  let F (n : ℕ) : X →ₗ[𝕜] 𝕜 := Module.Dual.extendRCLike (f n)
  change ∃ (a : ℕ → 𝕜) (f : ℕ → X →ₗ[𝕜] 𝕜) (y : ℕ → UniformSpace.Completion X), _
  refine ⟨A, F, y, ?_, ?_, hy, ?_⟩
  · simpa only [A, norm_mul, RCLike.norm_ofReal, ← Real.norm_eq_abs] using ha.mul_left ‖c⁻¹‖
  · intro n x
    have hI : q (I • x) ≤ q x := calc
      q (I • x) = ‖I‖ * q x := q.smul' _ _
      _ ≤ 1 * q x := mul_le_mul_of_nonneg_right norm_I_le (apply_nonneg q _)
      _ = _ := one_mul _
    change ‖F n x‖ ≤ Q x
    dsimp only [F]
    rw [Module.Dual.extendRCLike_apply]
    calc
      _ ≤ ‖(RCLike.ofReal (f n x) : 𝕜)‖ +
           ‖I * (RCLike.ofReal (f n (I • x)) : 𝕜)‖ := norm_sub_le _ _
      _ ≤ q x + q x := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        refine add_le_add (hf n x) ?_
        calc
          _ ≤ 1 * ‖f n (I • x)‖ := mul_le_mul_of_nonneg_right norm_I_le (norm_nonneg _)
          _ ≤ q x := by rw [one_mul]; exact (hf n _).trans hI
      _ ≤ _ := hQ x
  · intro x
    have hsum := ((hs x).sub ((hs (I • x)).const_smul I)).const_smul c⁻¹
    have htarget : c⁻¹ • ((x : UniformSpace.Completion X) - I • ((I • x : X) :
        UniformSpace.Completion X)) = (x : UniformSpace.Completion X) := by
      rw [UniformSpace.Completion.coe_smul, smul_smul]
      have he : (x : UniformSpace.Completion X) - (I * I) • (x : UniformSpace.Completion X) =
          c • (x : UniformSpace.Completion X) := by
        change _ = (1 - I * I) • _
        rw [sub_smul, one_smul]
      rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [htarget] at hsum
    have he (n : ℕ) : (A n * F n x) • y n =
        c⁻¹ • ((RCLike.ofReal (a n * f n x) : 𝕜) • y n -
          I • ((RCLike.ofReal (a n * f n (I • x)) : 𝕜) • y n)) := by
      rw [smul_smul I, ← sub_smul, smul_smul]
      congr 1
      simp only [A, F, Module.Dual.extendRCLike_apply, RCLike.ofReal_mul, I]
      ring
    exact (funext he).symm ▸ hsum


section Main

variable [UniformSpace X] [IsUniformAddGroup X] [TopologicalSpace.MetrizableSpace X]
  [CompleteSpace X] [PolynormableSpace 𝕜 X]
variable [UniformSpace Y] [IsUniformAddGroup Y] [TopologicalSpace.MetrizableSpace Y]
  [CompleteSpace Y] [PolynormableSpace 𝕜 Y]

private lemma uniform_compact (e : X ≃ᵤ Y) (hY : CompactBounds (𝕜 := 𝕜) (X := Y)) :
    CompactBounds (𝕜 := 𝕜) (X := X) := by
  intro s hs
  have hc := hY (e '' s) (uniform_image_seminormBounded e.uniformContinuous_toFun hs)
  have hpre : IsCompact (e.symm '' closure (e '' s)) :=
    hc.image e.uniformContinuous_invFun.continuous
  have hcl : closure s ⊆ e.symm '' closure (e '' s) :=
    closure_minimal (fun x hx => ⟨e x, subset_closure ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
      hpre.isClosed
  exact hpre.of_isClosed_subset isClosed_closure hcl

private lemma uniform_linearization [Module ℝ X] [Module ℝ Y]
    [IsScalarTower ℝ 𝕜 X] [IsScalarTower ℝ 𝕜 Y]
    (e : X ≃ᵤ Y) (hX : CompactBounds (𝕜 := 𝕜) (X := X))
    (hY : CompactBounds (𝕜 := 𝕜) (X := Y)) (hN : IsNuclear (𝕜 := 𝕜) (E := Y)) :
    Nonempty (X ≃L[ℝ] Y) := by
  obtain ⟨F, hF, hG⟩ := rescaled_equivalence e hX hY
  obtain ⟨ℓ, hℓ, hsep⟩ := nuclear_coordinates hN
  exact controlled_linearization hℓ hsep hX hY F hF hG

end Main

set_option maxHeartbeats 600000 in
private lemma transfer_real_expansion [Module ℝ X] [Module ℝ Y]
    [IsScalarTower ℝ 𝕜 X] [IsScalarTower ℝ 𝕜 Y] (T₀ : X ≃ₗ[ℝ] Y)
    {p q : Seminorm 𝕜 X} {r s : Seminorm 𝕜 Y}
    (hTinv : ∀ y, p (T₀.symm y) ≤ r y) (hT : ∀ x, s (T₀ x) ≤ q x)
    (hE : HasNuclearExpansion r s) : HasRealExpansion p q := by
  letI : SeminormedAddCommGroup X := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 X := { norm_smul_le := fun a x => le_of_eq (p.smul' a x) }
  letI : SeminormedAddCommGroup Y := r.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 Y := { norm_smul_le := fun a y => le_of_eq (r.smul' a y) }
  letI : NormedSpace ℝ X := { norm_smul_le := fun a x => le_of_eq (seminorm_smul_real p a x) }
  letI : NormedSpace ℝ Y := { norm_smul_le := fun a y => le_of_eq (seminorm_smul_real r a y) }
  let U : Y →L[ℝ] X := T₀.symm.toLinearMap.mkContinuous 1 (fun y => by
    rw [one_mul]
    exact hTinv y)
  let L := U.completion
  have hcoe (x : X) : L ((T₀ x : Y) : UniformSpace.Completion Y) = (x : UniformSpace.Completion X) := by
    rw [show ⇑L = UniformSpace.Completion.map U from U.coe_completion,
      UniformSpace.Completion.map_coe U.uniformContinuous]
    change ((T₀.symm (T₀ x) : X) : UniformSpace.Completion X) = _
    rw [T₀.symm_apply_apply]
  have hL (z : UniformSpace.Completion Y) : ‖L z‖ ≤ ‖z‖ := by
    refine UniformSpace.Completion.induction_on
      (p := fun z => ‖L z‖ ≤ ‖z‖) z (isClosed_le L.continuous.norm continuous_norm) ?_
    intro y
    rw [show ⇑L = UniformSpace.Completion.map U from U.coe_completion,
      UniformSpace.Completion.map_coe U.uniformContinuous,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hTinv y
  have hLs (c : ℝ) (z : UniformSpace.Completion Y) :
      L ((RCLike.ofReal c : 𝕜) • z) = (RCLike.ofReal c : 𝕜) • L z := by
    simpa only [RCLike.algebraMap_eq_ofReal, IsScalarTower.algebraMap_smul] using L.map_smul c z
  change ∃ (a : ℕ → 𝕜) (f : ℕ → Y →ₗ[𝕜] 𝕜) (y : ℕ → UniformSpace.Completion Y), _ at hE
  obtain ⟨a, f, y, ha, hf, hy, hsum⟩ := hE
  let I : 𝕜 := RCLike.I
  let c (n : ℕ) : ℝ := ‖a n‖
  let δ (n : ℕ) : 𝕜 := a n / RCLike.ofReal (c n)
  have hδ (n : ℕ) : ‖δ n‖ ≤ 1 := by
    by_cases hn : a n = 0
    · simp [δ, c, hn]
    · change ‖a n / (RCLike.ofReal ‖a n‖ : 𝕜)‖ ≤ 1
      rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hn)]
  have hcδ (n : ℕ) : (RCLike.ofReal (c n) : 𝕜) * δ n = a n := by
    by_cases hn : a n = 0
    · simp [c, δ, hn]
    · change (RCLike.ofReal ‖a n‖ : 𝕜) * (a n / RCLike.ofReal ‖a n‖) = a n
      rw [mul_comm, div_mul_cancel₀]
      exact fun h => (norm_ne_zero_iff.mpr hn) (RCLike.ofReal_eq_zero.mp h)
  let f₀ (n : ℕ) : X →ₗ[ℝ] 𝕜 := δ n • (((f n).restrictScalars ℝ).comp T₀.toLinearMap)
  let g₁ (n : ℕ) : X →ₗ[ℝ] ℝ := RCLike.reLm.comp (f₀ n)
  let g₂ (n : ℕ) : X →ₗ[ℝ] ℝ := RCLike.imLm.comp (f₀ n)
  let v₁ (n : ℕ) := L (y n)
  let v₂ (n : ℕ) := L (I • y n)
  have hf₀ (n : ℕ) (x : X) : ‖f₀ n x‖ ≤ q x := calc
    ‖f₀ n x‖ = ‖δ n‖ * ‖f n (T₀ x)‖ := norm_mul _ _
    _ ≤ 1 * ‖f n (T₀ x)‖ := mul_le_mul_of_nonneg_right (hδ n) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (hf n _).trans (hT x)
  have hg₁ (n : ℕ) (x : X) : ‖g₁ n x‖ ≤ q x := (RCLike.abs_re_le_norm _).trans (hf₀ n x)
  have hg₂ (n : ℕ) (x : X) : ‖g₂ n x‖ ≤ q x := (RCLike.abs_im_le_norm _).trans (hf₀ n x)
  have hv₁ (n : ℕ) : ‖v₁ n‖ ≤ 1 := (hL _).trans (hy n)
  have hv₂ (n : ℕ) : ‖v₂ n‖ ≤ 1 := calc
    ‖v₂ n‖ ≤ ‖I • y n‖ := hL _
    _ = ‖I‖ * ‖y n‖ := norm_smul _ _
    _ ≤ 1 * 1 := mul_le_mul norm_I_le (hy n) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
  let C : ℕ ⊕ ℕ → ℝ := Sum.elim c c
  let g : ℕ ⊕ ℕ → X →ₗ[ℝ] ℝ := Sum.elim g₁ g₂
  let v := Sum.elim v₁ v₂
  let e := Equiv.natSumNatEquivNat.symm
  change ∃ (a : ℕ → ℝ) (f : ℕ → X →ₗ[ℝ] ℝ) (y : ℕ → UniformSpace.Completion X), _
  refine ⟨C ∘ e, g ∘ e, v ∘ e, ?_, ?_, ?_, ?_⟩
  · have h : HasSum (fun n => ‖c n‖) (∑' n, c n) := by
      simpa [c, Real.norm_of_nonneg (norm_nonneg _)] using ha.hasSum
    let d (k : ℕ ⊕ ℕ) := ‖C k‖
    change Summable (d ∘ e)
    rw [e.summable_iff]
    have h' : HasSum d ((∑' n, c n) + ∑' n, c n) := HasSum.sum (f := d) h h
    exact h'.summable
  · intro n x
    change ‖g (e n) x‖ ≤ q x
    cases e n with
    | inl i => exact hg₁ i x
    | inr i => exact hg₂ i x
  · intro n
    change ‖v (e n)‖ ≤ 1
    cases e n with
    | inl i => exact hv₁ i
    | inr i => exact hv₂ i
  · intro x
    let B (k : ℕ ⊕ ℕ) := (RCLike.ofReal (C k * g k x) : 𝕜) • v k
    have hb (g' : ℕ → X →ₗ[ℝ] ℝ) (v' : ℕ → UniformSpace.Completion X)
        (hg' : ∀ n x, ‖g' n x‖ ≤ q x) (hv' : ∀ n, ‖v' n‖ ≤ 1) :
        Summable (fun n => (RCLike.ofReal (c n * g' n x) : 𝕜) • v' n) := by
      apply (ha.mul_right (q x)).of_norm_bounded
      intro n
      rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_nonneg (norm_nonneg (a n))]
      calc
        _ ≤ c n * ‖g' n x‖ * 1 := mul_le_mul_of_nonneg_left (hv' n) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hg' n x) (norm_nonneg _)
    have h₁ := (hb g₁ v₁ hg₁ hv₁).hasSum
    have h₂ := (hb g₂ v₂ hg₂ hv₂).hasSum
    have hterms (n : ℕ) : (L ∘ fun n => (a n * f n (T₀ x)) • y n) n =
        B (Sum.inl n) + B (Sum.inr n) := by
      have hn : (RCLike.ofReal (c n * g₁ n x) : 𝕜) +
          (RCLike.ofReal (c n * g₂ n x) : 𝕜) * I = a n * f n (T₀ x) := calc
        _ = (RCLike.ofReal (c n) : 𝕜) *
            (RCLike.ofReal (g₁ n x) + RCLike.ofReal (g₂ n x) * I) := by
          rw [RCLike.ofReal_mul, RCLike.ofReal_mul]; ring
        _ = (RCLike.ofReal (c n) : 𝕜) * f₀ n x := by
          congr 1
          exact RCLike.re_add_im _
        _ = _ := by
          change (RCLike.ofReal (c n) : 𝕜) * (δ n * f n (T₀ x)) = _
          rw [← mul_assoc, hcδ]
      change L ((a n * f n (T₀ x)) • y n) =
        (RCLike.ofReal (c n * g₁ n x) : 𝕜) • L (y n) +
        (RCLike.ofReal (c n * g₂ n x) : 𝕜) • L (I • y n)
      rw [← hLs, ← hLs, ← map_add, smul_smul, ← add_smul, hn]
    have h := (hsum (T₀ x)).map L L.continuous
    rw [hcoe x] at h
    have hsum' : HasSum (fun n => B (Sum.inl n) + B (Sum.inr n))
        (x : UniformSpace.Completion X) := by
      exact (funext hterms) ▸ h
    have heq := (h₁.add h₂).unique hsum'
    change HasSum (B ∘ e) (x : UniformSpace.Completion X)
    rw [e.hasSum_iff, ← heq]
    exact HasSum.sum (f := B) h₁ h₂

private lemma nuclear_of_real_linear_equiv [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace 𝕜 X] [UniformSpace Y] [IsUniformAddGroup Y] [PolynormableSpace 𝕜 Y]
    [Module ℝ X] [Module ℝ Y] [IsScalarTower ℝ 𝕜 X] [IsScalarTower ℝ 𝕜 Y] (T : X ≃L[ℝ] Y)
    (hY : IsNuclear (𝕜 := 𝕜) (E := Y)) : IsNuclear (𝕜 := 𝕜) (E := X) := by
  intro p hp
  obtain ⟨r, hr, hpr⟩ := real_linear_control (𝕜 := 𝕜) T.symm.toContinuousLinearMap p hp
  obtain ⟨s, hs, _, hE⟩ := hY r hr
  obtain ⟨q, hq, hsq⟩ := real_linear_control (𝕜 := 𝕜) T.toContinuousLinearMap s hs
  have hTinv (y : Y) : p (T.symm y) ≤ r y := by simpa using hpr y 0
  have hT (x : X) : s (T x) ≤ q x := by simpa using hsq x 0
  let Q := p ⊔ (q + q)
  have hQ : Continuous Q := by
    change Continuous (fun x => Q x)
    simpa only [Q, Seminorm.sup_apply, Seminorm.add_apply, Pi.add_apply] using hp.max (hq.add hq)
  have hQ' (x : X) : q x + q x ≤ Q x := le_max_right _ _
  exact ⟨Q, hQ, le_sup_left, complexify_expansion hQ'
    (transfer_real_expansion T.toLinearEquiv hTinv hT hE)⟩

end NuclearUniform
end OMA

open OMA.NuclearUniform in
theorem OMA.solution : type_of% @OMA.S_mo_315890.main := by
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hY
  letI : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  letI : Module ℝ Y := Module.compHom Y (algebraMap ℝ 𝕜)
  letI : IsScalarTower ℝ 𝕜 X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower ℝ 𝕜 Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hCY := nuclear_compact hY
  obtain ⟨T⟩ := uniform_linearization (𝕜 := 𝕜) e (uniform_compact e hCY) hCY hY
  exact nuclear_of_real_linear_equiv T hY

