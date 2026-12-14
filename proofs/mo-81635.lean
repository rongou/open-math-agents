import OMAStatements.S_mo_81635
import Mathlib

-- Problem: mo-81635
-- Upstream: https://mathoverflow.net/questions/81635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_81635

open scoped TensorProduct BigOperators
open Filter Topology UniformSpace
open OMA.S_mo_81635

theorem finite_coordinates {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : (ℕ → ℝ) →L[ℝ] B) :
    ∃ s : Finset ℕ, ∀ x : ℕ → ℝ, (∀ i ∈ s, x i = 0) → T x = 0 := by
  have h := T.continuous.continuousAt (x := (0 : ℕ → ℝ))
  have hb : T ⁻¹' Metric.ball (0 : B) 1 ∈ 𝓝 (0 : ℕ → ℝ) := by
    apply h.preimage_mem_nhds
    rw [map_zero]
    exact Metric.ball_mem_nhds _ zero_lt_one
  rw [nhds_pi, Filter.mem_pi'] at hb
  obtain ⟨s, U, hU, hs⟩ := hb
  refine ⟨s, fun x hx => ?_⟩
  by_contra hn
  have hp : 0 < ‖T x‖ := norm_pos_iff.mpr hn
  have hm : ‖T (‖T x‖⁻¹ • x)‖ < 1 := by
    have hh : ‖T x‖⁻¹ • x ∈ (s : Set ℕ).pi U := by
      intro i hi
      change ‖T x‖⁻¹ * x i ∈ U i
      rw [hx i hi, mul_zero]
      exact mem_of_mem_nhds (hU i)
    simpa [Metric.mem_ball, dist_zero_right] using hs hh
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_cancel₀ hp.ne'] at hm
  exact (lt_irrefl 1) hm

theorem nuclear_prod_map (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : (ℕ → ℝ) →L[ℝ] B) :
    ∃ (a : ℕ → ℝ) (f : ℕ → ((ℕ → ℝ) →L[ℝ] ℝ)) (y : ℕ → B) (p : Seminorm ℝ (ℕ → ℝ)),
      Summable (fun n => ‖a n‖) ∧ Continuous p ∧
      (∀ n x, ‖f n x‖ ≤ p x) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
      ∀ x, HasSum (fun n => (a n * f n x) • y n) (T x) := by
  classical
  obtain ⟨s, hs⟩ := finite_coordinates T
  let z : ℕ → B := fun n => T (Pi.single n 1)
  let c : ℕ → ℝ := fun n => max 1 ‖z n‖
  have hc (n : ℕ) : 0 < c n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℕ → ℝ := fun n => if n ∈ s then c n else 0
  let f : ℕ → ((ℕ → ℝ) →L[ℝ] ℝ) := fun n =>
    if n ∈ s then ContinuousLinearMap.proj n else 0
  let y : ℕ → B := fun n => (c n)⁻¹ • z n
  let q : ℕ → Seminorm ℝ (ℕ → ℝ) :=
    fun n => (normSeminorm ℝ ℝ).comp (ContinuousLinearMap.proj n).toLinearMap
  refine ⟨a, f, y, s.sup q, ?_, ?_, ?_, ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := s)
    intro n hn
    simp [a, hn]
  · apply Seminorm.continuous_finsetSup
    intro n _
    change Continuous (fun x : ℕ → ℝ => ‖x n‖)
    exact (continuous_apply n).norm
  · intro n x
    by_cases hn : n ∈ s
    · rw [show f n = ContinuousLinearMap.proj n from if_pos hn]
      exact Seminorm.le_finset_sup_apply (p := q) (x := x) hn
    · simp [f, hn, apply_nonneg]
  · intro n
    rw [show y n = (c n)⁻¹ • z n from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc n).le)]
    calc
      (c n)⁻¹ * ‖z n‖ ≤ (c n)⁻¹ * c n :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr (hc n).le)
      _ = 1 := inv_mul_cancel₀ (hc n).ne'
  · intro x
    have hsum := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := s)
      (f := fun n => (a n * f n x) • y n) (by
        intro n hn
        simp [a, hn])
    convert hsum using 1
    have he (n : ℕ) (hn : n ∈ s) : (a n * f n x) • y n = x n • z n := by
      simp only [a, f, hn, if_true, ContinuousLinearMap.proj_apply, y, smul_smul]
      congr 1
      field_simp [(hc n).ne']
    rw [Finset.sum_congr rfl he]
    have hz : T (x - ∑ n ∈ s, x n • Pi.single n (1 : ℝ)) = 0 := by
      apply hs
      intro i hi
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b hb hbi
        simp [Ne.symm hbi]
      · exact fun h => (h hi).elim
    rw [map_sub, sub_eq_zero, map_sum] at hz
    simpa [z] using hz

theorem nuclear_real_map (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : ℝ →L[ℝ] B) :
    ∃ (a : ℕ → ℝ) (f : ℕ → (ℝ →L[ℝ] ℝ)) (y : ℕ → B) (p : Seminorm ℝ ℝ),
      Summable (fun n => ‖a n‖) ∧ Continuous p ∧
      (∀ n x, ‖f n x‖ ≤ p x) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
      ∀ x, HasSum (fun n => (a n * f n x) • y n) (T x) := by
  let c : ℝ := max 1 ‖T 1‖
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℕ → ℝ := fun n => if n = 0 then c else 0
  let y : ℕ → B := fun _ => c⁻¹ • T 1
  refine ⟨a, fun _ => ContinuousLinearMap.id ℝ ℝ, y, normSeminorm ℝ ℝ, ?_, continuous_norm, ?_, ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [a, hn']
  · intro n x
    rfl
  · intro n
    change ‖c⁻¹ • T 1‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      c⁻¹ * ‖T 1‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hc.le)
      _ = 1 := inv_mul_cancel₀ hc.ne'
  · intro x
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := {0})
      (f := fun n => (a n * (ContinuousLinearMap.id ℝ ℝ) x) • y n) (by
        intro n hn
        have hn' : n ≠ 0 := by simpa using hn
        simp [a, hn'])
    have he : (∑ n ∈ ({0} : Finset ℕ), (a n * (ContinuousLinearMap.id ℝ ℝ) x) • y n) = T x := by
      simp only [Finset.sum_singleton, a, if_true, ContinuousLinearMap.id_apply, y, smul_smul]
      have hh : c * x * c⁻¹ = x := by field_simp [hc.ne']
      rw [hh, ← map_smul, smul_eq_mul, mul_one]
    rwa [he] at h


universe u

theorem nuclear_transport {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F)
    (h : ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
      (T : F →L[ℝ] B), ∃ (a : ℕ → ℝ) (f : ℕ → (F →L[ℝ] ℝ)) (y : ℕ → B) (p : Seminorm ℝ F),
      Summable (fun n => ‖a n‖) ∧ Continuous p ∧
      (∀ n x, ‖f n x‖ ≤ p x) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
      ∀ x, HasSum (fun n => (a n * f n x) • y n) (T x)) :
    IsNuclear ℝ E := by
  intro B _ _ _ T
  obtain ⟨a, f, y, p, ha, hp, hf, hy, hsum⟩ := h B (T.comp e.symm.toContinuousLinearMap)
  refine ⟨a, fun n => (f n).comp e.toContinuousLinearMap, y,
    p.comp e.toLinearEquiv.toLinearMap, ha, hp.comp e.continuous, ?_, hy, ?_⟩
  · exact fun n x => hf n (e x)
  · intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hsum (e x)


end OMA.Aux_mo_81635

namespace OMA.Aux_mo_81635

open scoped TensorProduct BigOperators
open Filter Topology UniformSpace
open OMA.S_mo_81635

theorem discontinuous_functional :
    ∃ g : (ℕ → ℝ) →ₗ[ℝ] ℝ, ¬ Continuous g := by
  classical
  let S := Submodule.span ℝ (Set.range (fun n : ℕ => Pi.single n (1 : ℝ)))
  have hfin (x : ℕ → ℝ) (hx : x ∈ S) :
      ∃ s : Finset ℕ, ∀ i ∉ s, x i = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨{n}, fun i hi => by simpa [Pi.single_apply] using hi⟩
    | zero => exact ⟨∅, fun _ _ => rfl⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨s, hs⟩ := ihx
      obtain ⟨t, ht⟩ := ihy
      refine ⟨s ∪ t, fun i hi => ?_⟩
      have hn : i ∉ s ∧ i ∉ t := by simpa using hi
      simp [hs i hn.1, ht i hn.2]
    | smul a x hx ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s, fun i hi => by simp [hs i hi]⟩
  have hnot : (fun _ : ℕ => (1 : ℝ)) ∉ S := by
    intro h
    obtain ⟨s, hs⟩ := hfin _ h
    obtain ⟨n, hn⟩ := s.exists_notMem
    exact one_ne_zero (hs n hn)
  obtain ⟨g, hg, hg1⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℝ] ℝ) hnot 1
  refine ⟨g, fun hgc => ?_⟩
  let T : (ℕ → ℝ) →L[ℝ] ℝ := ⟨g, hgc⟩
  obtain ⟨s, hs⟩ := finite_coordinates T
  have hzero : ∀ n : ℕ, g (Pi.single n 1) = 0 := by
    intro n
    have hn : Pi.single n (1 : ℝ) ∈ S := Submodule.subset_span (Set.mem_range_self n)
    have he := LinearMap.congr_fun hg ⟨Pi.single n 1, hn⟩
    exact he
  have hz : T ((fun _ : ℕ => (1 : ℝ)) - ∑ n ∈ s, Pi.single n 1) = 0 := by
    apply hs
    intro i hi
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      simp [Ne.symm hbi]
    · exact fun h => (h hi).elim
  change g ((fun _ : ℕ => (1 : ℝ)) - ∑ n ∈ s, Pi.single n 1) = 0 at hz
  simp [map_sum, hzero, hg1] at hz

theorem finite_agreement {V : Type*} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PolynormableSpace ℝ V]
    (g : V →ₗ[ℝ] ℝ) (s : Finset V) :
    ∃ f : WeakDual ℝ V, ∀ x ∈ s, f x = g x := by
  let S := Submodule.span ℝ (s : Set V)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let L := g.comp S.subtype
  let f : StrongDual ℝ S := ⟨L, L.continuous_of_finiteDimensional⟩
  obtain ⟨h, hh⟩ := StrongDual.exists_extension S f
  refine ⟨h.toWeakDual, fun x hx => ?_⟩
  exact hh ⟨x, Submodule.subset_span hx⟩

section

variable (𝕜 : Type) [RCLike 𝕜]
variable (V : Type*) [AddCommGroup V] [Module 𝕜 V] [UniformSpace V]
variable (W : Type*) [AddCommGroup W] [Module 𝕜 W] [UniformSpace W]
variable [ContinuousSMul 𝕜 W] [PolynormableSpace 𝕜 W]
variable [IsUniformAddGroup W] [T2Space W] [CompleteSpace W]

theorem completionEvaluation_tmul (x : V) (f : WeakDual 𝕜 V) (w : W) :
    completedEvaluation 𝕜 V W x (↑(f ⊗ₜ[𝕜] w)) = f x • w := by
  unfold completedEvaluation
  exact (AddMonoidHom.extension_coe _ _ _).trans rfl

theorem completionEvaluation_continuous (x : V) :
    Continuous (completedEvaluation 𝕜 V W x) := by
  unfold completedEvaluation
  exact AddMonoidHom.continuous_extension _ _

end

section

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [UniformSpace V]
variable [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PolynormableSpace ℝ V]
variable (W : Type*) [AddCommGroup W] [Module ℝ W] [UniformSpace W]
variable [IsUniformAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
variable [PolynormableSpace ℝ W] [CompleteSpace W]

noncomputable local instance weakUniform : UniformSpace (WeakDual ℝ V) :=
  IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ V)

local instance weakUniformAdd : IsUniformAddGroup (WeakDual ℝ V) :=
  isUniformAddGroup_of_addCommGroup

noncomputable def pointEvaluation : WeakDual ℝ V →+ (V → ℝ) :=
  { toFun := fun h x => h x
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PolynormableSpace ℝ V] in
theorem weakCauchy (f : Finset V → WeakDual ℝ V) (g : V →ₗ[ℝ] ℝ)
    (hf : ∀ s x, x ∈ s → f s x = g x) :
    Cauchy (map f atTop) := by
  classical
  have hi : IsInducing (pointEvaluation V) := ⟨rfl⟩
  have hui : IsUniformInducing (pointEvaluation V) :=
    AddMonoidHom.isUniformInducing_of_isInducing hi
  have hlim : Tendsto (fun s => pointEvaluation V (f s)) atTop (𝓝 (fun x => g x)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply Tendsto.congr' (f₁ := fun _ : Finset V => g x)
    · filter_upwards [eventually_ge_atTop ({x} : Finset V)] with s hs
      exact (hf s x (hs (Finset.mem_singleton_self x))).symm
    · exact tendsto_const_nhds
  apply hui.cauchy_map_iff.mp
  rw [Filter.map_map]
  exact hlim.cauchy_map

noncomputable def pureTensor (w : W) : WeakDual ℝ V →ₗ[ℝ] (WeakDual ℝ V ⊗[ℝ] W) :=
  (TensorProduct.mk ℝ (WeakDual ℝ V) W).flip w

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PolynormableSpace ℝ V]
    [IsUniformAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [PolynormableSpace ℝ W]
    [CompleteSpace W] in
theorem pureTensorContinuous (w : W) : Continuous (pureTensor V W w) := by
  apply WithSeminorms.continuous_of_continuous_comp
    (q := projectiveSeminorms ℝ V W) ⟨rfl⟩
  intro p
  exact p.property.comp (continuous_id.prodMk continuous_const)

theorem completion_contains (g : V →ₗ[ℝ] ℝ) (w : W) :
    ∃ t : Completion (WeakDual ℝ V ⊗[ℝ] W),
      ∀ x, completedEvaluation ℝ V W x t = g x • w := by
  classical
  choose f hf using finite_agreement g
  have hc := weakCauchy V f g hf
  have hu : UniformContinuous (pureTensor V W w) :=
    uniformContinuous_addMonoidHom_of_continuous (pureTensorContinuous V W w)
  have htc : Cauchy (map (fun s => (pureTensor V W w (f s) : Completion (WeakDual ℝ V ⊗[ℝ] W))) atTop) := by
    have hcc := hc.map ((Completion.uniformContinuous_coe (WeakDual ℝ V ⊗[ℝ] W)).comp hu)
    simpa only [Filter.map_map, Function.comp_def] using hcc
  obtain ⟨t, ht⟩ := CompleteSpace.complete htc
  refine ⟨t, fun x => ?_⟩
  have ht' := (completionEvaluation_continuous ℝ V W x).continuousAt.tendsto.comp
    (show Tendsto _ atTop (𝓝 t) from ht)
  have hxlim : Tendsto (fun s => f s x • w) atTop (𝓝 (g x • w)) := by
    apply Tendsto.congr' (f₁ := fun _ : Finset V => g x • w)
    · filter_upwards [eventually_ge_atTop ({x} : Finset V)] with s hs
      rw [hf s x (hs (Finset.mem_singleton_self x))]
    · exact tendsto_const_nhds
  apply tendsto_nhds_unique _ hxlim
  exact ht'.congr (fun s => completionEvaluation_tmul ℝ V W x (f s) w)

end

end OMA.Aux_mo_81635

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81635.main) := by
  intro h
  let V := ℕ → ULift ℝ
  let W := ULift ℝ
  let eV : V ≃L[ℝ] (ℕ → ℝ) := ContinuousLinearEquiv.piCongrRight
    (fun _ => ContinuousLinearEquiv.ulift)
  let eW : W ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
  obtain ⟨e, he⟩ := h ℝ V W
    (OMA.Aux_mo_81635.nuclear_transport eV OMA.Aux_mo_81635.nuclear_prod_map)
    (OMA.Aux_mo_81635.nuclear_transport eW OMA.Aux_mo_81635.nuclear_real_map)
  obtain ⟨g, hg⟩ := OMA.Aux_mo_81635.discontinuous_functional
  let g' := g.comp eV.toLinearEquiv.toLinearMap
  obtain ⟨t, ht⟩ := OMA.Aux_mo_81635.completion_contains V W g' (eW.symm 1)
  apply hg
  have heq (x : ℕ → ℝ) : eW (e t (eV.symm x)) = g x := by
    rw [he, ht, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    change g (eV (eV.symm x)) = g x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← funext heq]
  exact eW.continuous.comp ((e t).continuous.comp eV.symm.continuous)
