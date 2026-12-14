import OMAStatements.S_mo_507092
import Mathlib
-- Credit: @pankajarm

namespace X199w6C

theorem countable_index {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι ℝ E) : Countable ι := by
  have hb := b.orthonormal
  have key : ∀ i j, i ≠ j → 1 < dist (b i) (b j) := by
    intro i j hij
    rw [dist_eq_norm]
    have h := norm_sub_sq_real (b i) (b j)
    rw [hb.1 i, hb.1 j, hb.2 hij] at h
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by rw [h]; norm_num
    nlinarith [norm_nonneg (b i - b j)]
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2))
    ?_ (fun _ => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/2)⟩)
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro z hz1 hz2
  rw [Metric.mem_ball] at hz1 hz2
  have := dist_triangle_left (b i) (b j) z
  have := key i j hij
  linarith

end X199w6C

theorem OMA.solution : type_of% @OMA.S_mo_507092.main := by
  intro H _ _ _ _ V hV hfin
  haveI : CompleteSpace V := hV.completeSpace_coe
  haveI hsep : TopologicalSpace.SeparableSpace V := by
    have : TopologicalSpace.IsSeparable (V : Set H) := TopologicalSpace.IsSeparable.of_separableSpace _
    exact this.separableSpace
  refine ⟨hsep, ?_⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ V
  haveI : Countable w := X199w6C.countable_index b
  haveI : Infinite w := by
    by_contra hinf
    rw [not_infinite_iff_finite] at hinf
    haveI := Fintype.ofFinite w
    exact hfin (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨hd⟩ := nonempty_denumerable w
  let e : ℕ ≃ w := (Denumerable.eqv w).symm
  have hon : Orthonormal ℝ (b ∘ e) := b.orthonormal.comp e e.injective
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (b ∘ e))).topologicalClosure := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, b.dense_span]
  exact ⟨(HilbertBasis.mk hon hsp).repr⟩
