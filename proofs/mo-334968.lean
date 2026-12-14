import OMAStatements.S_mo_334968
import Mathlib

-- Problem: mo-334968
-- Upstream: https://mathoverflow.net/questions/334968
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_334968

open BoundedContinuousFunction

noncomputable def distanceEmbedding {X : Type*} [MetricSpace X] (o x : X) : X →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => dist x z - dist o z) (by fun_prop) (dist x o)
    (fun z => by simpa only [Real.norm_eq_abs] using abs_dist_sub_le x o z)

theorem isometry_distanceEmbedding {X : Type*} [MetricSpace X] (o : X) :
    Isometry (distanceEmbedding o) := by
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).2
    intro z
    change dist (dist x z - dist o z) (dist y z - dist o z) ≤ dist x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using abs_dist_sub_le x y z
  · have h := dist_coe_le_dist (f := distanceEmbedding o x) (g := distanceEmbedding o y) y
    change dist (dist x y - dist o y) (dist y y - dist o y) ≤ _ at h
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, dist_self, sub_zero,
      abs_of_nonneg dist_nonneg] using h

end OMA.Aux_mo_334968

open OMA.Aux_mo_334968 BoundedContinuousFunction Topology in
theorem OMA.solution : type_of% @OMA.S_mo_334968.main := by
  intro X t _ γ hγ
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hclosed : IsClosedEmbedding γ := γ.continuous.isClosedEmbedding hγ
  obtain ⟨f, hf⟩ := (ContinuousMap.id unitInterval).exists_extension' hclosed
  have hfγ (s : unitInterval) : f (γ s) = s := congrFun hf s
  let k := distanceEmbedding (γ 0)
  have hk : Isometry k := isometry_distanceEmbedding _
  let F : X → unitInterval × (X →ᵇ ℝ) := fun x => (f x, k x - k (γ (f x)))
  let G : unitInterval × (X →ᵇ ℝ) → (X →ᵇ ℝ) := fun p => p.2 + k (γ p.1)
  have hF : Continuous F :=
    f.continuous.prodMk (hk.continuous.sub (hk.continuous.comp (γ.continuous.comp f.continuous)))
  have hG : Continuous G :=
    continuous_snd.add (hk.continuous.comp (γ.continuous.comp continuous_fst))
  have hGF : G ∘ F = k := by
    funext x
    exact sub_add_cancel (k x) (k (γ (f x)))
  have he : IsEmbedding F := by
    refine ⟨IsInducing.of_comp hF hG (hGF ▸ ?_), ?_⟩
    · exact hk.isEmbedding.isInducing
    · intro x y h
      apply hk.injective
      rw [← hGF]
      exact congrArg G h
  refine ⟨he.comapMetricSpace F, rfl, ?_⟩
  have hpath (s : unitInterval) : F (γ s) = (s, 0) := by simp [F, hfγ]
  intro s r
  change dist (F (γ s)) (F (γ r)) = _
  rw [hpath, hpath, dist_prod_same_right]
  rfl
