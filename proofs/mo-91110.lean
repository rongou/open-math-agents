import OMAStatements.S_mo_91110
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.NormNum
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.DiscreteSubset

open Metric Set TopologicalSpace Topology
open scoped ComplexConjugate

namespace OMA.S_mo_91110

private abbrev Disk := closedBall (0 : ℂ) 1

private abbrev Polydisc := ℝ → Disk

private def coord (i : ℝ) : C(Polydisc, ℂ) :=
  ⟨fun x => (x i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩

private noncomputable def polynomials : Subalgebra ℂ C(Polydisc, ℂ) :=
  Algebra.adjoin ℂ (range coord)

private noncomputable def polydiscAlgebra : Subalgebra ℂ C(Polydisc, ℂ) :=
  polynomials.topologicalClosure

private lemma coord_mem (i : ℝ) : coord i ∈ polydiscAlgebra :=
  polynomials.le_topologicalClosure (Algebra.subset_adjoin (mem_range_self i))

private lemma separates : polydiscAlgebra.SeparatesPoints := by
  intro x y hxy
  by_contra h
  apply hxy
  funext i
  apply Subtype.ext
  by_contra hne
  exact h ⟨coord i, ⟨coord i, coord_mem i, rfl⟩, hne⟩

/-- A polynomial in the coordinates restricts to an entire function on the diagonal disc. -/
private lemma entire_on_diagonal {g : C(Polydisc, ℂ)} (hg : g ∈ polynomials) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z : Disk, p z = g (fun _ => z) := by
  refine Algebra.adjoin_induction (p := fun f _ =>
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z : Disk, p z = f (fun _ => z)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩
    exact ⟨id, differentiable_id, fun _ => rfl⟩
  · intro c
    exact ⟨fun _ => c, differentiable_const c, fun _ => rfl⟩
  · rintro f g _ _ ⟨p, hp, hpf⟩ ⟨q, hq, hqg⟩
    exact ⟨fun z => p z + q z, hp.add hq, fun z => by simp [hpf z, hqg z]⟩
  · rintro f g _ _ ⟨p, hp, hpf⟩ ⟨q, hq, hqg⟩
    exact ⟨fun z => p z * q z, hp.mul hq, fun z => by simp [hpf z, hqg z]⟩

private lemma proper : polydiscAlgebra ≠ ⊤ := by
  let c : C(Polydisc, ℂ) := ⟨fun x => conj (coord 0 x),
    Complex.continuous_conj.comp (coord 0).continuous⟩
  intro hall
  have hc : c ∈ closure (polynomials : Set C(Polydisc, ℂ)) := by
    change c ∈ polydiscAlgebra
    simp [hall]
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hc (1 / 2) (by norm_num)
  obtain ⟨p, hp, hdiag⟩ := entire_on_diagonal hg
  have hmax : ‖(fun z : ℂ => z * p z - 1) 0‖ ≤ 1 / 2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((differentiable_id.mul hp).sub_const 1).diffContOnCl
      (U := ball (0 : ℂ) 1)
    · intro z hz
      have hnorm : ‖z‖ = 1 := by
        simpa [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
      let w : Disk := ⟨z, by simp [hnorm]⟩
      have heval : ‖g (fun _ => w) - c (fun _ => w)‖ ≤ ‖g - c‖ :=
        (g - c).norm_coe_le_norm _
      have hdist : ‖g - c‖ < 1 / 2 := by
        simpa [dist_comm c g, dist_eq_norm] using hd
      have hzconj : z * conj z = 1 := by
        simpa [hnorm] using Complex.mul_conj' z
      calc
        ‖z * p z - 1‖ = ‖z * (p z - conj z)‖ := by rw [mul_sub, hzconj]
        _ = ‖p z - conj z‖ := by rw [norm_mul, hnorm, one_mul]
        _ ≤ ‖g - c‖ := by
          change ‖g (fun _ => w) - conj z‖ ≤ ‖g - c‖ at heval
          rw [← hdiag w] at heval
          exact heval
        _ ≤ 1 / 2 := hdist.le
    · exact subset_closure (mem_ball_self (by norm_num))
  norm_num at hmax

private lemma polydisc_not_metrizable : ¬ MetrizableSpace Polydisc := by
  classical
  intro h
  have : MetrizableSpace Polydisc := h
  let point (i : ℝ) : Polydisc := fun j =>
    if j = i then ⟨1, by simp⟩ else ⟨0, by simp⟩
  have hdiag (i : ℝ) : coord i (point i) = 1 := by simp [coord, point]
  have hoff {i j : ℝ} (hij : i ≠ j) : coord i (point j) = 0 := by
    simp [coord, point, hij]
  have hinj : Function.Injective point := by
    intro i j heq
    by_contra hne
    exact one_ne_zero ((hdiag i).symm.trans ((congrArg (coord i) heq).trans (hoff hne)))
  have hdiscrete : IsDiscrete (range point) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨coord i ⁻¹' {z | z ≠ 0}, isOpen_ne.preimage (coord i).continuous, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨j, rfl⟩⟩
      by_cases hij : i = j
      · simp [hij]
      · exact False.elim (hx (hoff hij))
    · rintro rfl
      refine ⟨?_, mem_range_self i⟩
      change coord i (point i) ≠ 0
      rw [hdiag]
      exact one_ne_zero
  have : DiscreteTopology (range point) := hdiscrete.to_subtype
  have : Countable (range point) := countable_of_Lindelof_of_discrete
  have : Countable ℝ :=
    Function.Injective.countable (f := fun i => (⟨point i, mem_range_self i⟩ : range point))
      (fun _ _ heq => hinj (congrArg Subtype.val heq))
  exact Cardinal.not_countable_real (Set.to_countable univ)

private noncomputable def pointCharacter (x : Polydisc) :
    WeakDual.characterSpace ℂ polydiscAlgebra :=
  ⟨{ toFun := fun f => (f : C(Polydisc, ℂ)) x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨rfl, fun _ _ => rfl⟩⟩

private lemma spectrum_not_metrizable :
    ¬ MetrizableSpace (WeakDual.characterSpace ℂ polydiscAlgebra) := by
  have hc : Continuous pointCharacter := by
    apply Continuous.subtype_mk
    exact WeakDual.continuous_of_continuous_eval fun f => f.val.continuous
  have hi : Function.Injective pointCharacter := by
    intro x y hxy
    funext i
    apply Subtype.ext
    exact congrArg (fun φ : WeakDual.characterSpace ℂ polydiscAlgebra =>
      φ ⟨coord i, coord_mem i⟩) hxy
  intro h
  exact polydisc_not_metrizable (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace

end OMA.S_mo_91110

theorem OMA.solution : type_of% @OMA.S_mo_91110.main := by
  refine ⟨OMA.S_mo_91110.Polydisc, inferInstance, inferInstance, inferInstance,
    OMA.S_mo_91110.polydiscAlgebra, Subalgebra.isClosed_topologicalClosure _,
    OMA.S_mo_91110.separates, OMA.S_mo_91110.proper, OMA.S_mo_91110.spectrum_not_metrizable⟩
