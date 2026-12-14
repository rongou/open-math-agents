import OMAStatements.S_mo_331652
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

namespace OMA.S_mo_331652
open Filter
open scoped ENNReal NNReal Topology BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {τ : BoundedOp H → ℝ≥0∞}

noncomputable abbrev pr (U : ClosedSubmodule ℂ H) : BoundedOp H := U.toSubmodule.starProjection
def kr (a : BoundedOp H) : ClosedSubmodule ℂ H := ⟨a.toLinearMap.ker, a.isClosed_ker⟩
def inv (M : VonNeumannAlgebra H) (U : ClosedSubmodule ℂ H) : Prop := ∀ c ∈ M.commutant, ∀ w ∈ U, c w ∈ U
lemma pr_mono {U V : ClosedSubmodule ℂ H} (h : U ≤ V) : pr U ≤ pr V := Submodule.starProjection_le_starProjection_iff.mpr h
lemma pr_fix {U : ClosedSubmodule ℂ H} {w : H} (h : w ∈ U) : pr U w = w := Submodule.starProjection_eq_self_iff.mpr h
lemma pr_has (U : ClosedSubmodule ℂ H) (w : H) : pr U w ∈ U := U.toSubmodule.starProjection_apply_mem w
lemma pr_star (U : ClosedSubmodule ℂ H) : IsSelfAdjoint (pr U) := (show IsStarProjection (pr U) from isStarProjection_starProjection).isSelfAdjoint
lemma pr_pos (U : ClosedSubmodule ℂ H) : 0 ≤ pr U := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection)
lemma pr_contr (U : ClosedSubmodule ℂ H) (w : H) : ‖pr U w‖ ≤ ‖w‖ := U.toSubmodule.norm_starProjection_apply_le w
lemma pr_orth (U : ClosedSubmodule ℂ H) : pr Uᗮ = 1 - pr U := Submodule.starProjection_orthogonal' _
lemma pr_nested {U V : ClosedSubmodule ℂ H} (h : U ≤ V) (w : H) : pr U (pr V w) = pr U w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_starProjection]
  apply Submodule.orthogonal_le h
  simpa only [neg_sub] using Submodule.neg_mem _ (V.toSubmodule.sub_starProjection_mem_orthogonal w)

lemma pr_mem (U : ClosedSubmodule ℂ H) (h : inv M U) : pr U ∈ M.toStarSubalgebra := by
  change pr U ∈ M
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).2
  intro c hc
  rw [Submodule.range_starProjection]
  exact h c hc

lemma inv_kr {a : BoundedOp H} (ha : a ∈ M.toStarSubalgebra) : inv M (kr a) := by
  intro c hc w hw
  have eq := congrArg (fun T : BoundedOp H => T w) (VonNeumannAlgebra.mem_commutant_iff.mp hc a ha)
  change a w = 0 at hw
  change a (c w) = 0
  change a (c w) = c (a w) at eq
  rw [eq, hw, map_zero]

lemma inv_orth {U : ClosedSubmodule ℂ H} (h : inv M U) : inv M Uᗮ := by
  intro c hc v hv
  change c v ∈ U.toSubmoduleᗮ
  apply ContinuousLinearMap.orthogonal_mem_invtSubmodule (T := c) (U := U.toSubmodule) _ hv
  exact h (star c) (star_mem hc)

lemma mem_closed (M : VonNeumannAlgebra H) : IsClosed (M.toStarSubalgebra : Set (BoundedOp H)) := by
  have E : (M.toStarSubalgebra : Set (BoundedOp H)) = ⋂ c : M.commutant, {a : BoundedOp H | (c : BoundedOp H) * a = a * (c : BoundedOp H)} := by
    ext a
    change a ∈ M ↔ _
    have hh : a ∈ M ↔ a ∈ M.commutant.commutant := by rw [M.commutant_commutant]
    rw [hh, VonNeumannAlgebra.mem_commutant_iff, Set.mem_iInter]
    exact ⟨fun h c => h c c.property, fun h c hc => h ⟨c, hc⟩⟩
  rw [E]
  exact isClosed_iInter fun c => isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma mono_trace (ht : IsNormalFaithfulSemifiniteTrace M τ) {a b : BoundedOp H}
    (ha : a ∈ M.toStarSubalgebra) (hb : b ∈ M.toStarSubalgebra) (h0 : 0 ≤ a) (hle : a ≤ b) : τ a ≤ τ b := by
  have hh := ht.2.1 a ⟨ha, h0⟩ (b - a) ⟨sub_mem hb ha, sub_nonneg.mpr hle⟩
  rw [add_sub_cancel] at hh
  rw [hh]
  exact le_self_add

lemma re_self (w : H) : (inner ℂ w w).re = ‖w‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖w‖ : ℂ) ^ 2).re = _
  simp [pow_two, Complex.mul_re]

lemma re_star (z : ℂ) : (star z).re = z.re := Complex.conj_re z
lemma le_of_inner {a b : BoundedOp H} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : ∀ w, (inner ℂ w (a w)).re ≤ (inner ℂ w (b w)).re) : a ≤ b := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hb.sub ha, fun w => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm]
  change 0 ≤ (star (inner ℂ w ((b-a) w))).re
  simp only [re_star, sub_apply, inner_sub_right, Complex.sub_re]
  exact sub_nonneg.mpr (h w)

lemma sqinner (a : BoundedOp H) (w : H) : (inner ℂ w ((star a * a) w)).re = ‖a w‖ ^ 2 := by
  change (inner ℂ w (a.adjoint (a w))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, re_self]

lemma gram_le (a b : BoundedOp H) (h : ∀ w, ‖a w‖ ≤ ‖b w‖) : star a * a ≤ star b * b := by
  apply le_of_inner (by show star (star a * a) = _; simp [star_mul]) (by show star (star b * b) = _; simp [star_mul])
  intro w
  rw [sqinner, sqinner]
  exact pow_le_pow_left₀ (norm_nonneg _) (h w) 2

lemma sqrt_mem {a : BoundedOp H} (ha : a ∈ M.toStarSubalgebra) (h0 : 0 ≤ a) : CFC.sqrt a ∈ M.toStarSubalgebra := by
  let S := M.toStarSubalgebra.toNonUnitalStarSubalgebra
  letI : IsClosed (S : Set (BoundedOp H)) := mem_closed M
  unfold CFC.sqrt
  rw [cfcₙ_nnreal_eq_real _ _ h0]
  exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ ha

lemma range_orth {a : BoundedOp H} (ha : IsSelfAdjoint a) : a.toLinearMap.range.closure = (kr a)ᗮ := by
  have h : (kr a).toSubmoduleᗮ = a.toLinearMap.range.topologicalClosure := by
    change a.toLinearMap.kerᗮ = _
    rw [ContinuousLinearMap.orthogonal_ker]
    change (star a : BoundedOp H).toLinearMap.range.topologicalClosure = _
    rw [ha.star_eq]
  apply ClosedSubmodule.ext
  exact congrArg (fun U : Submodule ℂ H => (U : Set H)) h.symm

set_option maxHeartbeats 2000000 in
lemma polar_bound (ht : IsNormalFaithfulSemifiniteTrace M τ) {a : BoundedOp H}
    (ha : a ∈ M.toStarSubalgebra) {B : ClosedSubmodule ℂ H} (hB : inv M B)
    (hab : ∀ w, a w ∈ B) : τ (1 - pr (kr a)) ≤ τ (pr B) := by
  let z := CFC.sqrt (star a * a)
  have zs : IsSelfAdjoint z := ((ContinuousLinearMap.nonneg_iff_isPositive z).mp (CFC.sqrt_nonneg _)).isSelfAdjoint
  have hz : z * z = star a * a := by
    simpa only [pow_two] using CFC.sq_sqrt (star a * a) (star_mul_self_nonneg a)
  have zm : z ∈ M.toStarSubalgebra := sqrt_mem (mul_mem (star_mem ha) ha) (star_mul_self_nonneg a)
  have hn (w : H) : ‖a w‖ = ‖z w‖ := by
    have e := sqinner z w
    rw [zs.star_eq, hz, sqinner] at e
    nlinarith [norm_nonneg (a w), norm_nonneg (z w)]
  let U : ClosedSubmodule ℂ H := z.toLinearMap.range.closure
  let g : H →ₗ[ℂ] ↥U.toSubmodule := z.toLinearMap.codRestrict U.toSubmodule fun w =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self z.toLinearMap w)
  have gd : DenseRange g := by
    intro w
    rw [closure_subtype]
    change (w : H) ∈ closure ((Subtype.val : ↥U.toSubmodule → H) '' Set.range g)
    have eq : (Subtype.val : ↥U.toSubmodule → H) '' Set.range g = Set.range z := by
      ext v
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨g w, ⟨w, rfl⟩, rfl⟩
    rw [eq]
    exact w.property
  let f : ↥U.toSubmodule →L[ℂ] H := a.toLinearMap.extendOfNorm g
  have hb (w : H) : ‖a.toLinearMap w‖ ≤ 1 * ‖g w‖ := by
    change ‖a w‖ ≤ 1 * ‖z w‖
    rw [one_mul, hn]
  have fe (w : H) : f (g w) = a w := LinearMap.extendOfNorm_eq gd ⟨1, hb⟩ w
  have fnorm : ∀ u : ↥U.toSubmodule, ‖f u‖ = ‖u‖ := by
    have e : (fun u : ↥U.toSubmodule => ‖f u‖) = (fun u => ‖u‖) := gd.equalizer (by fun_prop) (by fun_prop) (by
      funext w
      change ‖f (g w)‖ = ‖z w‖
      rw [fe, hn])
    exact congrFun e
  let v : BoundedOp H := f.comp U.toSubmodule.orthogonalProjectionOnto
  have vpr (w : ↥U.toSubmodule) : v (w : H) = f w := by
    change f (U.toSubmodule.orthogonalProjectionOnto (w : H)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have vg (w : H) : v (z w) = a w := (vpr (g w)).trans (fe w)
  have vn (w : H) : ‖v w‖ = ‖pr U w‖ := fnorm _
  have vi : star v * v = pr U := by
    have eq := le_antisymm (gram_le v (pr U) fun w => (vn w).le) (gram_le (pr U) v fun w => (vn w).ge)
    have hp : IsStarProjection (pr U) := isStarProjection_starProjection
    simpa only [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] using eq
  have hU : pr U = 1 - pr (kr a) := by
    have hk : kr z = kr a := by
      apply ClosedSubmodule.ext
      ext w
      change z w = 0 ↔ a w = 0
      rw [← norm_eq_zero, ← hn, norm_eq_zero]
    change pr z.toLinearMap.range.closure = _
    rw [range_orth zs, hk, pr_orth]
  have vm : v ∈ M.toStarSubalgebra := by
    change v ∈ M
    have hh : v ∈ M ↔ v ∈ M.commutant.commutant := by rw [M.commutant_commutant]
    rw [hh, VonNeumannAlgebra.mem_commutant_iff]
    intro c hc
    have cu := VonNeumannAlgebra.mem_commutant_iff.mp hc (pr U) (by
      rw [hU]
      exact sub_mem (one_mem _) (pr_mem _ (inv_kr ha)))
    have cz := VonNeumannAlgebra.mem_commutant_iff.mp hc z zm
    have ca := VonNeumannAlgebra.mem_commutant_iff.mp hc a ha
    have eq : (fun u : ↥U.toSubmodule => c (v (u : H))) = (fun u : ↥U.toSubmodule => v (c (u : H))) := by
      refine gd.equalizer (by fun_prop) (by fun_prop) ?_
      funext l
      change c (v (z l)) = v (c (z l))
      have h1 := congrArg (fun T : BoundedOp H => T l) cz
      have h2 := congrArg (fun T : BoundedOp H => T l) ca
      change z (c l) = c (z l) at h1
      change a (c l) = c (a l) at h2
      rw [← h1, vg, vg, h2]
    have vv (w : H) : v (pr U w) = v w := vpr (U.toSubmodule.orthogonalProjectionOnto w)
    ext w
    change c (v w) = v (c w)
    rw [← vv w, ← vv (c w)]
    have e := congrArg (fun T : BoundedOp H => T w) cu
    change pr U (c w) = c (pr U w) at e
    rw [e]
    exact congrFun eq (U.toSubmodule.orthogonalProjectionOnto w)
  have hvB (w : H) : pr B (v w) = v w := by
    have eq : (fun u : ↥U.toSubmodule => pr B (f u)) = (fun u => f u) := by
      refine gd.equalizer (by fun_prop) f.continuous ?_
      funext l
      change pr B (f (g l)) = f (g l)
      rw [fe]
      exact pr_fix (hab l)
    exact congrFun eq (U.toSubmodule.orthogonalProjectionOnto w)
  have hmul : pr B * v = v := ContinuousLinearMap.ext hvB
  have hp : IsStarProjection (pr B) := isStarProjection_starProjection
  have hadd : star v * pr B = star v := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hmul
  have hnv : ‖v‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [vn, one_mul]
    exact pr_contr U w
  have hnvs : ‖star v‖ ≤ 1 := by simpa using hnv
  have hh := gram_le (star v) (pr B) (fun w => calc
    ‖(star v) w‖ = ‖(star v) (pr B w)‖ := by rw [← ContinuousLinearMap.mul_apply, hadd]
    _ ≤ ‖star v‖ * ‖pr B w‖ := (star v).le_opNorm _
    _ ≤ ‖pr B w‖ := by simpa using mul_le_mul_of_nonneg_right hnvs (norm_nonneg (pr B w)))
  have hvle : v * star v ≤ pr B := by
    simpa only [star_star, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] using hh
  rw [← hU, ← vi, ht.2.2.2.1 v vm]
  exact mono_trace ht (mul_mem vm (star_mem vm)) (pr_mem B hB) (mul_star_self_nonneg v) hvle

lemma inv_closure {U : Submodule ℂ H} (h : ∀ c ∈ M.commutant, ∀ w ∈ U, c w ∈ U) : inv M U.closure := by
  intro c hc w hw
  have E : (U : Set H) ⊆ c ⁻¹' (U.closure : Set H) := fun v hv => Submodule.le_topologicalClosure _ (h c hc v hv)
  exact closure_minimal E (U.isClosed_topologicalClosure.preimage c.continuous) hw

lemma inv_iSup {f : ℕ → ClosedSubmodule ℂ H} (hf : ∀ i, inv M (f i)) : inv M (⨆ i, f i) := by
  intro c hc w hw
  change w ∈ (⨆ i, f i : ClosedSubmodule ℂ H).toSubmodule at hw
  change c w ∈ (⨆ i, f i : ClosedSubmodule ℂ H).toSubmodule
  rw [ClosedSubmodule.toSubmodule_iSup] at hw ⊢
  refine inv_closure (M := M) (U := ⨆ i, (f i).toSubmodule) ?_ c hc w hw
  intro d hd v hv
  have h : (⨆ i, (f i).toSubmodule) ≤ Submodule.comap d.toLinearMap (⨆ i, (f i).toSubmodule) := by
    refine iSup_le fun i u hu => ?_
    exact (le_iSup (fun i => (f i).toSubmodule) i) (hf i d hd u hu)
  exact h hv

lemma inv_sup {U V : ClosedSubmodule ℂ H} (hu : inv M U) (hv : inv M V) : inv M (U ⊔ V) := by
  intro c hc w hw
  change w ∈ (U ⊔ V).toSubmodule at hw
  change c w ∈ (U ⊔ V).toSubmodule
  rw [ClosedSubmodule.toSubmodule_sup] at hw ⊢
  refine inv_closure (M := M) (U := U.toSubmodule ⊔ V.toSubmodule) ?_ c hc w hw
  intro d hd v hv'
  rcases Submodule.mem_sup.mp hv' with ⟨u, h₁, v, h₂, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ ((le_sup_left : U.toSubmodule ≤ _ ) (hu d hd u h₁)) ((le_sup_right : V.toSubmodule ≤ _ ) (hv d hd v h₂))

lemma inv_range {a : BoundedOp H} (ha : a ∈ M.toStarSubalgebra) : inv M a.toLinearMap.range.closure := by
  apply inv_closure
  intro c hc w hw
  rcases hw with ⟨v, rfl⟩
  exact ⟨c v, congrArg (fun T : BoundedOp H => T v) (VonNeumannAlgebra.mem_commutant_iff.mp hc a ha)⟩

set_option maxHeartbeats 1000000 in
lemma trace_sup (ht : IsNormalFaithfulSemifiniteTrace M τ) {U V : ClosedSubmodule ℂ H}
    (hU : inv M U) (hV : inv M V) : τ (pr (U ⊔ V)) ≤ τ (pr U) + τ (pr V) := by
  let a : BoundedOp H := (1 - pr U) * pr V
  let L := a.toLinearMap.range.closure
  have am : a ∈ M.toStarSubalgebra := mul_mem (sub_mem (one_mem _) (pr_mem U hU)) (pr_mem V hV)
  have lorth : L.toSubmodule ≤ U.toSubmoduleᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ U.toSubmodule.isClosed_orthogonal
    rintro _ ⟨w, rfl⟩
    exact U.toSubmodule.sub_starProjection_mem_orthogonal (pr V w)
  have lW : L ≤ U ⊔ V := by
    apply Submodule.topologicalClosure_minimal _ _ (U ⊔ V).isClosed
    rintro _ ⟨w, rfl⟩
    change pr V w - pr U (pr V w) ∈ (U ⊔ V).toSubmodule
    exact (U ⊔ V).toSubmodule.sub_mem ((le_sup_right : V ≤ U ⊔ V) (pr_has V w)) ((le_sup_left : U ≤ U ⊔ V) (pr_has U _))
  have Lt : τ (pr L) ≤ τ (pr V) := by
    have Eq : pr L = 1 - pr (kr (star a)) := by
      rw [← pr_orth]
      apply Submodule.starProjection_inj.mpr
      change a.toLinearMap.range.topologicalClosure = (star a : BoundedOp H).toLinearMap.kerᗮ
      rw [ContinuousLinearMap.orthogonal_ker]
      change _ = (star (star a) : BoundedOp H).toLinearMap.range.topologicalClosure
      rw [star_star]
    rw [Eq]
    apply polar_bound ht (star_mem am) hV
    intro w
    dsimp only [a]
    rw [star_mul, (pr_star V).star_eq]
    exact pr_has V _
  let P := pr U + pr L
  have pw (w : H) : P w ∈ U ⊔ V := (U ⊔ V).toSubmodule.add_mem ((le_sup_left : U ≤ U ⊔ V) (pr_has U w)) (lW (pr_has L w))
  have pfix (w : H) (hw : w ∈ U ⊔ V) : P w = w := by
    have eq : U.toSubmodule ⊔ V.toSubmodule ≤ (kr (P - 1)).toSubmodule := by
      rw [sup_le_iff]
      constructor
      · intro u hu
        change pr U u + pr L u - u = 0
        have hol : u ∈ L.toSubmoduleᗮ := Submodule.le_orthogonal_iff_le_orthogonal.mp lorth hu
        have hz : pr L u = 0 := LinearMap.mem_ker.mp ((L.toSubmodule.ker_starProjection).symm ▸ hol)
        rw [pr_fix hu, hz, add_zero, sub_self]
      · intro v hv
        have hmem : v - pr U v ∈ L := Submodule.le_topologicalClosure _ ⟨v, by change pr V v - pr U (pr V v) = _; rw [pr_fix hv]⟩
        have horth : pr U v ∈ L.toSubmoduleᗮ := Submodule.le_orthogonal_iff_le_orthogonal.mp lorth (pr_has U v)
        have hz : pr L (pr U v) = 0 := LinearMap.mem_ker.mp ((L.toSubmodule.ker_starProjection).symm ▸ horth)
        have hf := pr_fix hmem
        rw [map_sub, hz, sub_zero] at hf
        change pr U v + pr L v - v = 0
        rw [hf]
        abel
    have hle := Submodule.topologicalClosure_minimal _ eq (P - 1 : BoundedOp H).isClosed_ker
    change w ∈ (U ⊔ V).toSubmodule at hw
    rw [ClosedSubmodule.toSubmodule_sup] at hw
    have hh := hle hw
    change P w - w = 0 at hh
    exact sub_eq_zero.mp hh
  have hP : IsStarProjection P := by
    constructor
    · show P * P = P
      exact ContinuousLinearMap.ext fun w => pfix (P w) (pw w)
    · show star (pr U + pr L) = _
      rw [star_add, (pr_star U).star_eq, (pr_star L).star_eq]
  have ep : pr (U ⊔ V) = P := by
    apply ContinuousLinearMap.IsStarProjection.ext (T := P) isStarProjection_starProjection hP
    rw [Submodule.range_starProjection]
    exact le_antisymm (fun w hw => ⟨w, pfix w hw⟩) (by rintro _ ⟨w, rfl⟩; exact pw w)
  rw [ep]
  change τ (pr U + pr L) ≤ _
  rw [ht.2.1 _ ⟨pr_mem U hU, pr_pos U⟩ _ ⟨pr_mem L (inv_range am), pr_pos L⟩]
  exact add_le_add_right Lt _

lemma pr_limit (f : ℕ → ClosedSubmodule ℂ H) (hf : Monotone f) (w : H) :
    Tendsto (fun i => pr (f i) w) atTop (𝓝 (pr (⨆ i, f i) w)) := by
  have h := Submodule.starProjection_tendsto_closure_iSup (fun i => (f i).toSubmodule) hf w
  have eq : pr (⨆ i, f i) = (⨆ i, (f i).toSubmodule).topologicalClosure.starProjection := by
    apply Submodule.starProjection_inj.mpr
    exact ClosedSubmodule.toSubmodule_iSup f
  rw [eq]
  exact h

lemma pr_lub (f : ℕ → ClosedSubmodule ℂ H) (hf : Monotone f) :
    IsLUB (Set.range (fun i => pr (f i))) (pr (⨆ i, f i)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact pr_mono (le_iSup f i)
  · intro b hb
    have hs : IsSelfAdjoint b := by
      have h := (ContinuousLinearMap.le_def _ _).mp (hb ⟨0, rfl⟩)
      have e := h.isSelfAdjoint.add (pr_star (f 0))
      simpa only [sub_add_cancel] using e
    apply le_of_inner (pr_star _) hs
    intro w
    have hl : Tendsto (fun i => (inner ℂ w (pr (f i) w)).re) atTop (𝓝 ((inner ℂ w (pr (⨆ i, f i) w)).re)) :=
      ((show Continuous fun v : H => (inner ℂ w v).re by fun_prop).continuousAt.tendsto).comp (pr_limit f hf w)
    apply le_of_tendsto hl
    exact Eventually.of_forall fun i => by
      have hp := (ContinuousLinearMap.le_def _ _).mp (hb ⟨i, rfl⟩)
      have e := hp.re_inner_nonneg_right w
      change 0 ≤ (inner ℂ w ((b - pr (f i)) w)).re at e
      simp only [sub_apply, inner_sub_right, Complex.sub_re] at e
      exact sub_nonneg.mp e

lemma sup_trace_bound (ht : IsNormalFaithfulSemifiniteTrace M τ) (f : ℕ → ClosedSubmodule ℂ H) (hf : ∀ i, inv M (f i)) :
    τ (pr (⨆ i, f i)) ≤ ∑' i, τ (pr (f i)) := by
  let F : ℕ → ClosedSubmodule ℂ H := Nat.rec ⊥ (fun n U => U ⊔ f n)
  have fmono : Monotone F := monotone_nat_of_le_succ fun n => le_sup_left
  have fInv (n : ℕ) : inv M (F n) := by
    induction n with
    | zero =>
      intro c hc w hw
      have h : w = 0 := ClosedSubmodule.mem_bot.mp hw
      rw [h, map_zero]
      exact ClosedSubmodule.mem_bot.mpr rfl
    | succ n hn => exact inv_sup hn (hf n)
  have fτ (n : ℕ) : τ (pr (F n)) ≤ ∑ i ∈ Finset.range n, τ (pr (f i)) := by
    induction n with
    | zero =>
      change τ (pr (⊥ : ClosedSubmodule ℂ H)) ≤ _
      have h : pr (⊥ : ClosedSubmodule ℂ H) = 0 := Submodule.starProjection_bot
      simp [h, ht.1]
    | succ n hn =>
      rw [Finset.sum_range_succ]
      exact (trace_sup ht (fInv n) (hf n)).trans (add_le_add_left hn _)
  have eq : (⨆ i, F i) = ⨆ i, f i := by
    apply le_antisymm
    · apply iSup_le
      intro i
      induction i with
      | zero => exact bot_le
      | succ n hn => exact sup_le hn (le_iSup f n)
    · apply iSup_le
      intro i
      exact (le_sup_right : f i ≤ F (i + 1)).trans (le_iSup F (i + 1))
  rw [← eq, ht.2.2.2.2.2.1 _ (Set.range_nonempty _) ?_ ?_ _ ⟨pr_mem _ (inv_iSup fInv), pr_pos _⟩ (pr_lub F fmono)]
  · apply sSup_le
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (fτ i).trans (ENNReal.sum_le_tsum _)
  · rintro _ ⟨i, rfl⟩
    exact ⟨pr_mem _ (fInv i), pr_pos _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨pr (F (max i j)), ⟨_, rfl⟩, pr_mono (fmono (le_max_left _ _)), pr_mono (fmono (le_max_right _ _))⟩

set_option maxHeartbeats 1000000 in
lemma trace_small (ht : IsNormalFaithfulSemifiniteTrace M τ) (w : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ClosedSubmodule ℂ H, inv M U → τ (pr U) ≤ ENNReal.ofReal δ → ‖pr U w‖ < ε := by
  classical
  by_contra! h
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have r0 : r ≠ 0 := by norm_num [r]
  have r1 : r < 1 := by norm_num [r]
  have hh (n : ℕ) : ∃ U : ClosedSubmodule ℂ H, inv M U ∧ τ (pr U) ≤ r ^ n ∧ ε ≤ ‖pr U w‖ := by
    have hf : r ^ n ≠ ⊤ := (pow_le_one₀ (by simp) r1.le).trans_lt ENNReal.one_lt_top |>.ne
    obtain ⟨U, hU, hτ, hn⟩ := h (r ^ n).toReal (ENNReal.toReal_pos (pow_ne_zero _ r0) hf)
    rw [ENNReal.ofReal_toReal hf] at hτ
    exact ⟨U, hU, hτ, hn⟩
  choose U hU hτ hn using hh
  let T (n : ℕ) := ⨆ i : ℕ, U (n + i)
  have hT (n : ℕ) : inv M (T n) := inv_iSup (fun i => hU _)
  have tmono : Antitone T := by
    intro n m hnm
    refine iSup_le fun i => ?_
    have e : n + (m - n + i) = m + i := by omega
    simpa only [e] using (le_iSup (fun j => U (n + j)) (m - n + i))
  have tτ (n : ℕ) : τ (pr (T n)) ≤ r ^ n * (1 - r)⁻¹ := by
    refine (sup_trace_bound ht _ (fun i => hU (n + i))).trans ?_
    simp only [← ENNReal.tsum_geometric r, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => by rw [← pow_add]; exact hτ _
  let B : ClosedSubmodule ℂ H := ⨅ n, T n
  have hB : inv M B := by
    intro c hc v hv
    change v ∈ B.toSubmodule at hv
    change c v ∈ B.toSubmodule
    rw [ClosedSubmodule.toSubmodule_iInf, Submodule.mem_iInf] at hv ⊢
    exact fun i => hT i c hc v (hv i)
  have zeroτ : τ (pr B) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have lt := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one r1
    have fin : (1 - r)⁻¹ ≠ (⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt r1).ne'
    have e := ENNReal.Tendsto.mul_const lt (b := (1 - r)⁻¹) (Or.inr fin)
    simp only [zero_mul] at e
    exact ge_of_tendsto e (Eventually.of_forall fun n =>
      (mono_trace ht (pr_mem B hB) (pr_mem _ (hT n)) (pr_pos B) (pr_mono (iInf_le T n))).trans (tτ n))
  have zeroB := ht.2.2.2.2.1 _ ⟨pr_mem B hB, pr_pos B⟩ zeroτ
  let G (n : ℕ) : ClosedSubmodule ℂ H := (T n)ᗮ
  have gmono : Monotone G := fun _ _ h => Submodule.orthogonal_le (tmono h)
  have gtop : (⨆ n, G n : ClosedSubmodule ℂ H).toSubmoduleᗮ = B.toSubmodule := by
    rw [ClosedSubmodule.toSubmodule_iSup, ClosedSubmodule.toSubmodule_iInf]
    change (⨆ n, (G n).toSubmodule).topologicalClosureᗮ = _
    rw [Submodule.orthogonal_closure]
    ext v
    rw [Submodule.mem_iInf]
    have eq (i : ℕ) : (G i).toSubmoduleᗮ = (T i).toSubmodule := Submodule.orthogonal_orthogonal _
    constructor
    · intro h i
      rw [← eq i]
      exact Submodule.orthogonal_le (le_iSup (fun n => (G n).toSubmodule) i) h
    · intro h
      rw [Submodule.mem_orthogonal']
      have hh : (⨆ n, (G n).toSubmodule) ≤ (Submodule.span ℂ {v})ᗮ := by
        refine iSup_le fun i => ?_
        apply Submodule.le_orthogonal_iff_le_orthogonal.mpr
        rw [eq i, Submodule.span_le, Set.singleton_subset_iff]
        exact h i
      intro u hu
      have he := (Submodule.mem_orthogonal' _ _).mp (hh hu) v (Submodule.subset_span (by simp))
      rw [← inner_conj_symm, he, map_zero]
  have g1 : pr (⨆ n, G n) = 1 := by
    have e : 1 - pr (⨆ n, G n) = (0 : BoundedOp H) := by
      rw [← pr_orth]
      exact (Submodule.starProjection_inj.mpr gtop).trans zeroB
    exact (sub_eq_zero.mp e).symm
  have gl := pr_limit G gmono w
  rw [g1] at gl
  have lz : Tendsto (fun n => pr (T n) w) atTop (𝓝 (0 : H)) := by
    have eq (n : ℕ) : pr (G n) = 1 - pr (T n) := pr_orth _
    have hh := (tendsto_const_nhds (x := w)).sub gl
    simpa only [eq, sub_apply, ContinuousLinearMap.one_apply, sub_sub_cancel, sub_self] using hh
  obtain ⟨n, hn'⟩ := ((Metric.tendsto_nhds.mp lz) ε hε).exists
  have hp : U n ≤ T n := by simpa using (le_iSup (fun i => U (n + i)) 0)
  have hnorm : ‖pr (U n) w‖ ≤ ‖pr (T n) w‖ := by
    rw [← pr_nested hp w]
    exact pr_contr _ _
  rw [dist_zero_right] at hn'
  exact (not_lt_of_ge ((hn n).trans hnorm)) hn'

lemma one_sub_kr {e : BoundedOp H} (he : IsStarProjection e) : pr (kr e) = 1 - e := by
  apply ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection he.one_sub
  rw [Submodule.range_starProjection]
  ext w
  change e w = 0 ↔ _
  constructor
  · intro h
    exact ⟨w, by change w - e w = w; rw [h, sub_zero]⟩
  · rintro ⟨w, rfl⟩
    change e (w - e w) = 0
    have h : e (e w) = e w := congrArg (fun T : BoundedOp H => T w) he.isIdempotentElem.eq
    rw [map_sub, h, sub_self]

lemma pull (ht : IsNormalFaithfulSemifiniteTrace M τ) {a e : BoundedOp H}
    (am : a ∈ M.toStarSubalgebra) (em : e ∈ M.toStarSubalgebra) (he : IsStarProjection e) :
    inv M (kr ((1-e)*a))ᗮ ∧ τ (pr (kr ((1-e)*a))ᗮ) ≤ τ (1-e) := by
  have mm := mul_mem (sub_mem (one_mem _) em) am
  have er (w : H) : ((1-e)*a) w ∈ kr e := by
    change e ((1-e) (a w)) = 0
    have eq : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.isIdempotentElem.eq, sub_self]
    exact congrArg (fun T : BoundedOp H => T (a w)) eq
  have h := polar_bound ht mm (inv_kr em) er
  rw [one_sub_kr he] at h
  refine ⟨inv_orth (inv_kr mm), ?_⟩
  rw [pr_orth]
  exact h

lemma partial_symm {x : PartialOp H} (hx : IsPositiveMeasurable M τ x)
    (u v : x.domain) : inner ℂ (x.toFun u) (v : H) = inner ℂ (u : H) (x.toFun v) := by
  have h : LinearPMap.IsFormalAdjoint x.adjoint x := LinearPMap.adjoint_isFormalAdjoint hx.1
  rw [hx.2.1] at h
  exact h u v

lemma inject_sum {x : PartialOp H} (hx : IsPositiveMeasurable M τ x)
    {u v : x.domain} (h : x.toFun u + (u : H) = x.toFun v + (v : H)) : u = v := by
  have h0 : x.toFun (u - v) = -(↑(u - v) : H) := by
    change x.toFun (u - v) = -((u : H) - (v : H))
    rw [map_sub]
    calc
      _ = (x.toFun u + (u : H)) - (x.toFun v + (v : H)) - ((u : H) - (v : H)) := by abel
      _ = _ := by rw [h, sub_self, zero_sub]
  have hp := hx.2.2.1 (u - v)
  rw [h0, inner_neg_right, Complex.neg_re, re_self] at hp
  have he : (↑(u - v) : H) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (↑(u - v) : H)]
  apply Subtype.ext
  exact sub_eq_zero.mp he

lemma res_left {x : PartialOp H} {r : BoundedOp H} (hx : IsPositiveMeasurable M τ x)
    (hr : IsOneResolvent x r) (u : x.domain) : r (x.toFun u + (u : H)) = u := by
  obtain ⟨h, eq⟩ := hr (x.toFun u + (u : H))
  exact congrArg Subtype.val (inject_sum hx (u := ⟨_, h⟩) (v := u) eq)

lemma res_contr {x : PartialOp H} {r : BoundedOp H} (hx : IsPositiveMeasurable M τ x)
    (hr : IsOneResolvent x r) (w : H) : ‖r w‖ ≤ ‖w‖ := by
  obtain ⟨h, eq⟩ := hr w
  have hq := hx.2.2.1 ⟨r w, h⟩
  have h' : ‖r w‖ ^ 2 ≤ (inner ℂ (r w) w).re := by
    rw [← congrArg (inner ℂ (r w)) eq, inner_add_right, Complex.add_re, re_self]
    change 0 ≤ (inner ℂ (r w) (x.toFun ⟨r w, h⟩)).re at hq
    linarith
  have hh := (Complex.re_le_norm (inner ℂ (r w) w)).trans (norm_inner_le_norm _ _)
  by_contra! hn
  nlinarith [norm_nonneg w, mul_pos (lt_of_le_of_lt (norm_nonneg w) hn) (sub_pos.mpr hn)]

lemma res_self {x : PartialOp H} {r : BoundedOp H} (hx : IsPositiveMeasurable M τ x)
    (hr : IsOneResolvent x r) : IsSelfAdjoint r := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  obtain ⟨hu, eu⟩ := hr u
  obtain ⟨hv, ev⟩ := hr v
  change inner ℂ (r u) v = inner ℂ u (r v)
  conv_lhs => rw [← ev, inner_add_right]
  conv_rhs => rw [← eu, inner_add_left]
  rw [partial_symm hx ⟨r u, hu⟩ ⟨r v, hv⟩]

lemma range_res {x : PartialOp H} {r : BoundedOp H} (hx : IsPositiveMeasurable M τ x)
    (hr : IsOneResolvent x r) : (1 - r : BoundedOp H).toLinearMap.range = LinearMap.range x.toFun := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨h, eq⟩ := hr u
    exact ⟨⟨r u, h⟩, by change x.toFun ⟨r u, h⟩ = u - r u; exact eq_sub_of_add_eq eq⟩
  · rintro ⟨u, rfl⟩
    refine ⟨x.toFun u + (u : H), ?_⟩
    change x.toFun u + (u : H) - r (x.toFun u + (u : H)) = _
    rw [res_left hx hr, add_sub_cancel_right]

lemma pos_quadratic_zero {x : PartialOp H} {r : BoundedOp H} (hx : IsPositiveMeasurable M τ x)
    (hr : IsOneResolvent x r) (u : x.domain) (hu : (inner ℂ (u : H) (x.toFun u)).re = 0) : x.toFun u = 0 := by
  let a : BoundedOp H := r * (1 - r)
  have ari (w : H) : (inner ℂ w (a w)).re = (inner ℂ (r w) ((1 - r : BoundedOp H) w)).re := by
    have eq := ContinuousLinearMap.adjoint_inner_right r w ((1 - r : BoundedOp H) w)
    change inner ℂ w ((star r : BoundedOp H) ((1-r : BoundedOp H) w)) = _ at eq
    rw [(res_self hx hr).star_eq] at eq
    exact congrArg Complex.re eq
  have rs := (res_self hx hr).star_eq
  have as : IsSelfAdjoint a := by
    show star (r * (1-r)) = r * (1-r)
    rw [star_mul, star_sub, star_one, rs, sub_mul, mul_sub, mul_one, one_mul]
  have ap : 0 ≤ a := by
    apply le_of_inner (by simp) as
    intro w
    rw [ari, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re]
    obtain ⟨h, e⟩ := hr w
    change 0 ≤ (inner ℂ (r w) (w - r w)).re
    rw [← eq_sub_of_add_eq e]
    exact hx.2.2.1 ⟨r w, h⟩
  let v := x.toFun u + (u : H)
  have rv : r v = u := res_left hx hr u
  have rb : (1 - r : BoundedOp H) v = x.toFun u := by
    change x.toFun u + (u : H) - r v = _
    rw [rv, add_sub_cancel_right]
  have ar : (inner ℂ v (a v)).re = 0 := by rw [ari, rv, rb, hu]
  let s := CFC.sqrt a
  have sa : star s * s = a := by
    rw [((ContinuousLinearMap.nonneg_iff_isPositive s).mp (CFC.sqrt_nonneg _)).isSelfAdjoint.star_eq]
    simpa only [pow_two] using CFC.sq_sqrt a ap
  have hs : s v = 0 := by
    rw [← sa, sqinner] at ar
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (s v)])
  have av : a v = 0 := by
    rw [← sa]
    change (star s : BoundedOp H) (s v) = 0
    rw [hs, map_zero]
  change r ((1 - r : BoundedOp H) v) = 0 at av
  rw [rb] at av
  obtain ⟨h, e⟩ := hr (x.toFun u)
  have he : (⟨r (x.toFun u), h⟩ : x.domain) = 0 := Subtype.ext av
  rw [he, map_zero, av, add_zero] at e
  exact e.symm

set_option maxHeartbeats 1000000 in
lemma dom_ker (ht : IsNormalFaithfulSemifiniteTrace M τ) {x y : PartialOp H} {r s : BoundedOp H}
    (hy : IsPositiveMeasurable M τ y) (hr : IsOneResolvent x r) (hs : IsOneResolvent y s)
    (hd : DominatedBy y x) (rm : r ∈ M.toStarSubalgebra) : kr (1-r) ≤ kr (1-s) := by
  intro w hw
  change (1 - s : BoundedOp H) w = 0
  by_contra hne
  let η := ‖(1 - s : BoundedOp H) w‖ / 2
  have hη : 0 < η := by have := norm_pos_iff.mpr hne; positivity
  obtain ⟨δ, hδ, hsma⟩ := trace_small ht w hη
  obtain ⟨e, em, he, et, edom⟩ := hy.2.2.2.2 δ hδ
  let K := kr (1-r)
  let k := pr K
  have km := pr_mem K (inv_kr (sub_mem (one_mem _) rm))
  let U := kr ((1-e)*k)
  obtain ⟨ui, ut⟩ := pull ht km em he
  have hh := hsma Uᗮ ui (ut.trans et)
  let v := k (pr U w)
  have ev : e v = v := by
    have m := pr_has U w
    change v - e v = 0 at m
    exact (sub_eq_zero.mp m).symm
  have yv : v ∈ y.domain := ev ▸ edom v
  have rv : r v = v := by
    have e := pr_has K (pr U w)
    change v - r v = 0 at e
    exact (sub_eq_zero.mp e).symm
  obtain ⟨h, hres⟩ := hr v
  have xv : v ∈ x.domain := rv ▸ h
  have xz : x.toFun ⟨v, xv⟩ = 0 := by
    have e : (⟨r v, h⟩ : x.domain) = ⟨v, xv⟩ := Subtype.ext rv
    rw [e, rv] at hres
    exact add_right_cancel (hres.trans (zero_add v).symm)
  have yd := hd v yv xv
  rw [xz, zero_sub, inner_neg_right, Complex.neg_re] at yd
  have yp := hy.2.2.1 ⟨v, yv⟩
  change 0 ≤ (inner ℂ v (y.toFun ⟨v, yv⟩)).re at yp
  have yz := pos_quadratic_zero hy hs ⟨v, yv⟩ (by linarith)
  have sv : s v = v := by
    have eq := res_left hy hs ⟨v, yv⟩
    simpa only [yz, zero_add] using eq
  have zv : (1-s : BoundedOp H) v = 0 := sub_eq_zero.mpr sv.symm
  have z : (1-s : BoundedOp H) w = (1-s : BoundedOp H) (k (pr Uᗮ w)) := by
    have e : w = v + k (pr Uᗮ w) := by
      change w = k (pr U w) + k (pr Uᗮ w)
      rw [← map_add, pr_orth]
      change w = k (pr U w + (w - pr U w))
      rw [add_sub_cancel, pr_fix hw]
    conv_lhs => rw [e]
    rw [map_add, zv, zero_add]
  have hbd : ‖(1-s : BoundedOp H) w‖ ≤ 2 * ‖pr Uᗮ w‖ := by
    rw [z]
    change ‖k (pr Uᗮ w) - s (k (pr Uᗮ w))‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith [res_contr hy hs (k (pr Uᗮ w)), pr_contr K (pr Uᗮ w)])
  dsimp [η] at hh
  linarith

lemma res_diff {x y : PartialOp H} {r s : BoundedOp H}
    (res_left_y : ∀ u : y.domain, s (y.toFun u + (u : H)) = u)
    (hr : IsOneResolvent x r) (w : H) (hy : r w ∈ y.domain) :
    ∃ hx : r w ∈ x.domain, (s - r) w = s (x.toFun ⟨r w,hx⟩ - y.toFun ⟨r w,hy⟩) := by
  obtain ⟨hx, e⟩ := hr w
  refine ⟨hx, ?_⟩
  have e' : w - (y.toFun ⟨r w, hy⟩ + r w) = x.toFun ⟨r w, hx⟩ - y.toFun ⟨r w, hy⟩ := by
    conv_lhs => arg 1; rw [← e]
    abel
  rw [← e', map_sub, res_left_y]
  rfl

set_option maxHeartbeats 1000000 in
lemma res_limit (ht : IsNormalFaithfulSemifiniteTrace M τ) {x : PartialOp H} {xn : ℕ → PartialOp H}
    {r : BoundedOp H} {rn : ℕ → BoundedOp H}
    (hmem : r ∈ M.toStarSubalgebra) (hr : IsOneResolvent x r)
    (hc : TendstoInTraceMeasure M τ xn x)
    (contr : ∀ w, ‖r w‖ ≤ ‖w‖) (contrn : ∀ n w, ‖rn n w‖ ≤ ‖w‖)
    (ln : ∀ n (u : (xn n).domain), rn n ((xn n).toFun u + (u : H)) = u)
    (w : H) : Tendsto (fun n => rn n w) atTop (𝓝 (r w)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η / (2 * (‖w‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hd⟩ := trace_small ht w (show 0 < η / 4 by positivity)
  filter_upwards [hc ε δ hε hδ] with n hn
  obtain ⟨e, em, he, et, he'⟩ := hn
  let U := kr ((1-e)*r)
  obtain ⟨ui, ut⟩ := pull ht hmem em he
  have er : e (r (pr U w)) = r (pr U w) := by
    have z := pr_has U w
    change r (pr U w) - e (r (pr U w)) = 0 at z
    exact (sub_eq_zero.mp z).symm
  obtain ⟨hy, hx, hdif⟩ := he' (r (pr U w))
  revert hy hx hdif
  generalize e (r (pr U w)) = b at er ⊢
  subst b
  intro hy hx hdif
  obtain ⟨h, eq⟩ := res_diff (ln n) hr (pr U w) hy
  have hn1 : ‖(rn n - r) (pr U w)‖ ≤ ε * ‖w‖ := by
    rw [eq]
    exact (contrn n _).trans (by
      rw [norm_sub_rev]
      exact hdif.trans (mul_le_mul_of_nonneg_left ((contr _).trans (pr_contr U _)) hε.le))
  have hn2 : ‖pr Uᗮ w‖ < η / 4 := hd _ ui (ut.trans et)
  have hsplit : pr U w + pr Uᗮ w = w := by rw [pr_orth]; change pr U w + (w - pr U w) = w; abel
  rw [dist_eq_norm]
  change ‖(rn n - r) w‖ < η
  calc
    _ = ‖(rn n - r) (pr U w) + (rn n - r) (pr Uᗮ w)‖ := by rw [← map_add, hsplit]
    _ ≤ ‖(rn n - r) (pr U w)‖ + ‖(rn n - r) (pr Uᗮ w)‖ := norm_add_le _ _
    _ ≤ ε * ‖w‖ + (‖pr Uᗮ w‖ + ‖pr Uᗮ w‖) := add_le_add hn1 ((norm_sub_le _ _).trans (add_le_add (contrn n _) (contr _)))
    _ < η := by
      have heq : ε * (2 * (‖w‖ + 1)) = η := div_mul_cancel₀ _ (by positivity)
      nlinarith

lemma support_lim (a : BoundedOp H) (an : ℕ → BoundedOp H)
    (hc : ∀ v, Tendsto (fun n => an n v) atTop (𝓝 (a v)))
    (hd : ∀ n, (an n).toLinearMap.range.closure ≤ a.toLinearMap.range.closure)
    (w : H) : Tendsto (fun n => pr (an n).toLinearMap.range.closure w) atTop (𝓝 (pr a.toLinearMap.range.closure w)) := by
  let U := a.toLinearMap.range.closure
  let V (n : ℕ) := (an n).toLinearMap.range.closure
  have hdist (n : ℕ) (v : H) (hv : v ∈ V n) (x : H) : ‖x - pr (V n) x‖ ≤ ‖x - v‖ := by
    have hh := pr_contr (V n)ᗮ (x - v)
    rw [map_sub, pr_orth] at hh
    change ‖(x - pr (V n) x) - (v - pr (V n) v)‖ ≤ _ at hh
    rwa [pr_fix hv, sub_self, sub_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hw : pr U w ∈ closure (Set.range a) := pr_has U w
  obtain ⟨v, ⟨u, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (hc u)) (ε / 2) (by positivity)] with n hn
  change dist (pr (V n) w) (pr U w) < ε
  rw [← pr_nested (hd n) w, dist_comm, dist_eq_norm]
  refine (hdist n (an n u) (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)) _).trans_lt ?_
  rw [← dist_eq_norm]
  have hh := dist_triangle (pr U w) (a u) (an n u)
  rw [dist_comm (a u) (an n u)] at hh
  linarith

lemma support_eq {x : PartialOp H} {r : BoundedOp H}
    (h : (1-r : BoundedOp H).toLinearMap.range = LinearMap.range x.toFun) :
    supportProjection x = pr ((1-r : BoundedOp H).toLinearMap.range.closure) := by
  unfold supportProjection
  apply Submodule.starProjection_inj.mpr
  exact congrArg Submodule.topologicalClosure h.symm

lemma finish_top (p : BoundedOp H) (pn : ℕ → BoundedOp H)
    (hs : ∀ w, Tendsto (fun n => pn n w) atTop (𝓝 (p w)))
    (hp : ∀ w, ‖p w‖ ≤ ‖w‖) (hpn : ∀ n w, ‖pn n w‖ ≤ ‖w‖) :
    let toSOT := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
    Tendsto (fun n => toSOT (pn n)) atTop (𝓝 (toSOT p)) ∧
    Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (pn n)) atTop (𝓝 (ContinuousLinearMapWOT.ofCLM p)) ∧
    TendstoSigmaStrong pn p := by
  dsimp only
  refine ⟨PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hs, ?_, ?_⟩
  · apply ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.mpr
    intro x y
    exact y.continuous.continuousAt.tendsto.comp (hs x)
  · intro ξ hξ
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n j => ‖(pn n - p) (ξ j)‖ ^ 2)
      (g := fun _ => (0 : ℝ)) (bound := fun j => 4 * ‖ξ j‖ ^ 2) (hξ.mul_left 4)
    simp only [tsum_zero] at ht
    apply ht
    · intro j
      change Tendsto (fun n => ‖pn n (ξ j) - p (ξ j)‖ ^ 2) atTop (𝓝 (0 : ℝ))
      have hj := ((hs (ξ j)).sub (tendsto_const_nhds (x := p (ξ j)))).norm.pow 2
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hj
    · apply Eventually.of_forall
      intro n j
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change ‖pn n (ξ j) - p (ξ j)‖ ^ 2 ≤ _
      have hn : ‖pn n (ξ j) - p (ξ j)‖ ≤ 2 * ‖ξ j‖ := (norm_sub_le _ _).trans (by linarith [hpn n (ξ j), hp (ξ j)])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]

end OMA.S_mo_331652
open OMA.S_mo_331652
open Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_331652.main := by
  intro H _ _ _ M τ p x xn ht hp hx hxn hc
  classical
  obtain ⟨r, rm, hr⟩ := hx.1.2.2.2.1
  choose rn rnm hrn using fun n => (hxn n).1.2.2.2.1
  let a : BoundedOp H := 1 - r
  let an (n : ℕ) : BoundedOp H := 1 - rn n
  have hl := res_limit ht rm hr hc (res_contr hx.1 hr)
    (fun n => res_contr (hxn n).1 (hrn n)) (fun n => res_left (hxn n).1 (hrn n))
  have hlim (w : H) : Tendsto (fun n => an n w) atTop (𝓝 (a w)) :=
    (tendsto_const_nhds (x := w)).sub (hl w)
  have hle (n : ℕ) : (an n).toLinearMap.range.closure ≤ a.toLinearMap.range.closure := by
    rw [range_orth (show IsSelfAdjoint (an n) from (show IsSelfAdjoint (1 : BoundedOp H) by simp).sub (res_self (hxn n).1 (hrn n))),
        range_orth (show IsSelfAdjoint a from (show IsSelfAdjoint (1 : BoundedOp H) by simp).sub (res_self hx.1 hr))]
    exact Submodule.orthogonal_le (dom_ker ht (hxn n).1 hr (hrn n) (hxn n).2 rm)
  have eq : supportProjection x = pr a.toLinearMap.range.closure := support_eq (range_res hx.1 hr)
  have eqn (n : ℕ) : supportProjection (xn n) = pr (an n).toLinearMap.range.closure := support_eq (range_res (hxn n).1 (hrn n))
  dsimp only
  simp only [eq, eqn]
  exact finish_top _ _ (support_lim a an hlim hle) (pr_contr _) (fun n => pr_contr _)
