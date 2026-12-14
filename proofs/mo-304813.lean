import OMAStatements.S_mo_304813

open OMA.S_mo_304813
open scoped Quotient
open Function Set Filter Metric
open scoped Topology

noncomputable section

namespace OMA.S_mo_304813

universe u
variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem j_isometry (V : Type u) [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    Isometry (NormedSpace.inclusionInDoubleDual 𝕜 V) :=
  (NormedSpace.inclusionInDoubleDualLi (E := V) 𝕜).isometry

private theorem j_norm (x : E) : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x

private theorem adjoint_boundedBelow [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hT : Surjective T) : BoundedBelow (adjoint T) := by
  obtain ⟨C, hC, h⟩ := T.exists_preimage_norm_le hT
  refine ⟨C, hC, fun g => g.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := h y
  calc
    ‖g (T x)‖ ≤ ‖adjoint T g‖ * ‖x‖ := (adjoint T g).le_opNorm x
    _ ≤ ‖adjoint T g‖ * (C * ‖T x‖) := by gcongr
    _ = (C * ‖adjoint T g‖) * ‖T x‖ := by ring

private theorem boundedBelow_injective (T : E →L[𝕜] F)
    (hT : BoundedBelow T) : Injective T := by
  obtain ⟨C, _, h⟩ := hT
  apply T.toLinearMap.ker_eq_bot.mp
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    have hzero := h x
    change T x = 0 at hx
    simpa [hx] using hzero
  · rintro rfl
    simp

private theorem dual_infinite (h : ¬ FiniteDimensional 𝕜 E) :
    ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 E) := by
  intro hfin
  let := hfin
  let f : StrongDual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) :=
    { toFun := fun g => g.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Injective f := fun _ _ hfg => ContinuousLinearMap.ext fun x =>
    DFunLike.congr_fun hfg x
  let j : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap
  have hj : Injective j := (j_isometry (𝕜 := 𝕜) E).injective
  exact h (FiniteDimensional.of_injective (f.comp j) (hf.comp hj))

set_option maxHeartbeats 1000000 in
private theorem singular_imp_adjoint_cosingular [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hE : QuasiReflexive 𝕜 E) (hT : StrictlySingular T) :
    StrictlyCosingular (adjoint T) := by
  intro Z _ _ _ hZ S hS hR
  obtain ⟨C, hC, hCbound⟩ := adjoint_boundedBelow (S.comp (adjoint T)) hR
  let j := NormedSpace.inclusionInDoubleDual 𝕜 E
  let L := adjoint S
  have hL : Injective L := boundedBelow_injective L (adjoint_boundedBelow S hS)
  let q := j.range.mkQ.comp L.toLinearMap
  let A := q.ker
  let M := L.range.comap j.toLinearMap
  have hMclosed : IsClosed (M : Set E) := by
    have hclosed : IsClosed (Set.range L) := by
      obtain ⟨K, hK, hbound⟩ := adjoint_boundedBelow S hS
      exact (L.antilipschitz_of_bound (K := ⟨K, hK.le⟩) hbound).isClosed_range L.uniformContinuous
    exact hclosed.preimage j.continuous
  have hM_infinite : ¬ FiniteDimensional 𝕜 M := by
    intro hM
    let := hM
    have : @Submodule.CoFG 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _ j.range := hE
    have hAfin : @Submodule.CoFG 𝕜 _ (StrongDual 𝕜 Z) _ _ A := Submodule.CoFG.ker q
    let e := LinearEquiv.ofInjective j.toLinearMap (j_isometry (𝕜 := 𝕜) E).injective
    have hAj (a : A) : L a ∈ j.range := by
      have h : j.range.mkQ (L a) = 0 := a.property
      simpa using h
    let v₀ : A →ₗ[𝕜] E :=
      e.symm.toLinearMap.comp ((L.toLinearMap.comp A.subtype).codRestrict j.range hAj)
    have hv (a : A) : j (v₀ a) = L a := by
      exact congrArg Subtype.val (e.apply_symm_apply ⟨L a, hAj a⟩)
    let v : A →ₗ[𝕜] M := v₀.codRestrict M fun a => by
      change j (v₀ a) ∈ L.range
      rw [hv]
      exact ⟨a, rfl⟩
    have hvi : Injective v := by
      intro a b hab
      apply Subtype.ext
      apply hL
      rw [← hv a, ← hv b]
      exact congrArg (fun z : M => j z) hab
    let : FiniteDimensional 𝕜 A := FiniteDimensional.of_injective v hvi
    obtain ⟨B, hB⟩ := Submodule.exists_isCompl A
    have : FiniteDimensional 𝕜 B := Module.Finite.iff_fg.mpr (hAfin.fg_of_isCompl hB)
    exact (dual_infinite hZ) (Module.Finite.equiv (A.prodEquivOfIsCompl B hB))
  apply hT M hMclosed hM_infinite
  refine ⟨max 1 (‖L‖ * C), by positivity, fun x => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, L g = j x := x.property
  have hTg : adjoint (S.comp (adjoint T)) g = NormedSpace.inclusionInDoubleDual 𝕜 F (T x) := by
    ext f
    exact congrArg (fun h : StrongDual 𝕜 (StrongDual 𝕜 E) => h (adjoint T f)) hg
  change ‖(x : E)‖ ≤ max 1 (‖L‖ * C) * ‖T x‖
  calc
    ‖(x : E)‖ = ‖L g‖ := by rw [hg, j_norm]
    _ ≤ ‖L‖ * ‖g‖ := L.le_opNorm g
    _ ≤ ‖L‖ * (C * ‖T x‖) := by
      gcongr
      simpa [hTg, j_norm] using hCbound g
    _ ≤ max 1 (‖L‖ * C) * ‖T x‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem approximate_preimage_surjective [CompleteSpace E] (T : E →L[𝕜] F)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - T x‖ ≤ (1 / 2) * ‖y‖) :
    Surjective T := by
  choose g hg using h
  let r (y : F) := y - T (g y)
  intro y
  let u (n : ℕ) := g (r^[n] y)
  have hr : ∀ n : ℕ, ‖r^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact ((hg _).2).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hs : Summable u := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_right (C * ‖y‖))
    calc
      ‖u n‖ ≤ C * ‖r^[n] y‖ := (hg _).1
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hr n) hC
      _ = (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by ring
  have ht : ∀ n, T (∑ i ∈ Finset.range n, u i) = y - r^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, T.map_add, ih, iterate_succ_apply']
      dsimp [u, r]
      abel
  have hlim : Tendsto (fun n : ℕ => r^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hr ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul
      tendsto_const_nhds
  have h₁ : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T (∑' i, u i))) :=
    (T.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simp only [ht] at h₁
  refine ⟨∑' i, u i, tendsto_nhds_unique h₁ ?_⟩
  simpa using tendsto_const_nhds.sub hlim

private theorem surjective_of_adjoint_boundedBelow [CompleteSpace E] (T : E →L[𝕜] F)
    (hT : BoundedBelow (adjoint T)) : Surjective T := by
  obtain ⟨C, hC, h⟩ := hT
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hball (y : F) : y ∈ closure (T '' closedBall 0 (C * ‖y‖ + 1)) := by
    let R := C * ‖y‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let B : Set F := T '' closedBall 0 R
    have hB : Convex ℝ B := (convex_closedBall (0 : E) R).linear_image
      (T.restrictScalars ℝ).toLinearMap
    change y ∈ closure B
    by_contra hy
    obtain ⟨f, d, hd, hdy⟩ := RCLike.geometric_hahn_banach_closed_point
      (𝕜 := 𝕜) hB.closure isClosed_closure hy
    have hdpos : 0 < d := by
      have hzero : (0 : F) ∈ B := ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hR.le),
        T.map_zero⟩
      simpa using hd 0 (subset_closure hzero)
    have hnorm : ‖adjoint T f‖ ≤ d / R := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      change ‖f (T x)‖ ≤ d / R * ‖x‖
      by_cases hx : f (T x) = 0
      · simp [hx, (show 0 ≤ d / R * ‖x‖ by positivity)]
      have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 => hx (by simp [hx0])
      let s : 𝕜 := ((R / ‖x‖ : ℝ) : 𝕜) * (‖f (T x)‖ : 𝕜) / f (T x)
      have hs : ‖s‖ = R / ‖x‖ := by
        simp only [s, norm_div, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ R / ‖x‖),
          abs_of_nonneg (norm_nonneg (f (T x)))]
        exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)
      have hw : s • x ∈ closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff, norm_smul, hs, div_mul_cancel₀ _ hxnorm.ne']
      have hval : f (T (s • x)) = (((R / ‖x‖) * ‖f (T x)‖ : ℝ) : 𝕜) := by
        simp only [map_smul, smul_eq_mul, s, RCLike.ofReal_mul, div_mul_cancel₀ _ hx]
      have hout := hd (T (s • x)) (subset_closure (show T (s • x) ∈ B from ⟨_, hw, rfl⟩))
      rw [hval, RCLike.ofReal_re] at hout
      have hm := (div_mul_eq_mul_div R ‖x‖ ‖f (T x)‖)
      rw [hm] at hout
      have hmul := (div_lt_iff₀ hxnorm).mp hout
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by dsimp [R] at *; positivity)).mpr (by nlinarith)
    have hb := h f
    have hfy : RCLike.re (f y) ≤ ‖f‖ * ‖y‖ :=
      (RCLike.re_le_norm _).trans (f.le_opNorm y)
    have hdR : d * (C * ‖y‖) < d * R := by
      dsimp [R]
      nlinarith
    have hfinal : C * (d / R) * ‖y‖ < d := by
      have heq : C * (d / R) * ‖y‖ = (d * (C * ‖y‖)) / R := by ring
      rw [heq]
      exact (div_lt_iff₀ hR).mpr hdR
    exact (hdy.trans_le (hfy.trans (mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_left hnorm hC.le)) (norm_nonneg y)))).not_ge hfinal.le
  apply approximate_preimage_surjective T (C + 1) (by positivity)
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hunit (z : F) (hz : ‖z‖ = 1) :
      ∃ x, ‖x‖ ≤ C + 1 ∧ ‖z - T x‖ ≤ 1 / 2 := by
    have hz' := hball z
    rw [hz, mul_one] at hz'
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz' (1 / 2) (by norm_num)
    rw [dist_eq_norm] at hdist
    exact ⟨x, mem_closedBall_zero_iff.mp hx,
      (by simpa only [norm_sub_rev z (T x)] using hdist.le)⟩
  let c : 𝕜 := ‖y‖
  have hc : c ≠ 0 := by simpa [c] using hy
  obtain ⟨x, hx, hx'⟩ := hunit (c⁻¹ • y) (by
    rw [norm_smul, norm_inv]
    have : ‖c‖ = ‖y‖ := by simp [c]
    rw [this, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
  refine ⟨c • x, ?_, ?_⟩
  · rw [norm_smul, show ‖c‖ = ‖y‖ by simp [c], mul_comm (C + 1)]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · have hscale : c • (c⁻¹ • y - T x) = y - T (c • x) := by
      simp [smul_sub, smul_smul, hc]
    rw [← hscale, norm_smul, show ‖c‖ = ‖y‖ by simp [c], mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)

private theorem reflexive_dual (hE : Reflexive 𝕜 E) : Reflexive 𝕜 (StrongDual 𝕜 E) := by
  intro ψ
  refine ⟨adjoint (NormedSpace.inclusionInDoubleDual 𝕜 E) ψ, ?_⟩
  ext φ
  obtain ⟨x, rfl⟩ := hE φ
  rfl

private theorem reflexive_closedSubmodule (M : Submodule 𝕜 E)
    (hM : IsClosed (M : Set E)) (hE : Reflexive 𝕜 E) : Reflexive 𝕜 M := by
  intro ψ
  let i : M →L[𝕜] E := M.subtypeL
  obtain ⟨x, hx⟩ := hE (adjoint (adjoint i) ψ)
  have hxM : x ∈ M := by
    let : IsClosed (M : Set E) := hM
    let q := M.mkQL
    by_contra h
    have hq : q x ≠ 0 := by
      intro hz
      exact h (by simpa [q] using hz)
    obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 (q x) (norm_ne_zero_iff.mpr hq)
    have hvanish : (f.comp q).comp i = 0 := by
      ext z
      change f (q z) = 0
      have hz : q z = 0 := by
        change Submodule.Quotient.mk (p := M) (z : E) = 0
        simp
      rw [hz, map_zero]
    have heq := congrArg (fun g : StrongDual 𝕜 (StrongDual 𝕜 E) => g (f.comp q)) hx
    change f (q x) = ψ ((f.comp q).comp i) at heq
    rw [hvanish, map_zero, hf] at heq
    exact (norm_ne_zero_iff.mpr hq) (by exact_mod_cast heq)
  refine ⟨⟨x, hxM⟩, ?_⟩
  ext f
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq M f
  have heq := congrArg (fun φ : StrongDual 𝕜 (StrongDual 𝕜 E) => φ g) hx
  change g x = ψ (g.comp i) at heq
  have hgi : g.comp i = f := ContinuousLinearMap.ext hg
  change f ⟨x, hxM⟩ = ψ f
  rwa [hgi, hg ⟨x, hxM⟩] at heq

private theorem cosingular_imp_adjoint_singular [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hF : Reflexive 𝕜 F) (hT : StrictlyCosingular T) :
    StrictlySingular (adjoint T) := by
  intro M hM hMinf h
  obtain ⟨C, hC, hbound⟩ := h
  let i : M →L[𝕜] StrongDual 𝕜 F := M.subtypeL
  let S : F →L[𝕜] StrongDual 𝕜 M := (adjoint i).comp (NormedSpace.inclusionInDoubleDual 𝕜 F)
  have hS : Surjective S := by
    intro f
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq M f
    obtain ⟨y, hy⟩ := hF g
    exact ⟨y, by
      ext m
      change (NormedSpace.inclusionInDoubleDual 𝕜 F y) (i m) = f m
      rw [hy]
      exact hg m⟩
  have hMref := reflexive_closedSubmodule M hM (reflexive_dual hF)
  apply hT (StrongDual 𝕜 M) (dual_infinite hMinf) S hS
  apply surjective_of_adjoint_boundedBelow
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨m, rfl⟩ := hMref f
  rw [j_norm]
  exact hbound m

end OMA.S_mo_304813

theorem OMA.solution : type_of% @OMA.S_mo_304813.main := by
  intro 𝕜 _ E F _ _ _ _ _ _ T
  exact ⟨singular_imp_adjoint_cosingular T, cosingular_imp_adjoint_singular T⟩
