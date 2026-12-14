import OMAStatements.S_mo_101412

open OMA.S_mo_101412
open Set Metric TopologicalSpace

lemma oma101412_dim {X : Type*} [MetricSpace X] [IsUltrametricDist X] :
    UniformCoveringDimLE X 0 := by
  intro U hU
  obtain ⟨r, hr, h⟩ := hU.2.2
  refine ⟨Set.range (fun x : X => ball x r), ⟨?_, ?_, r, hr, ?_⟩, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion_of_mem (mem_ball_self hr) ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact isOpen_ball
  · intro x
    exact ⟨ball x r, ⟨x, rfl⟩, Subset.rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact h x
  · intro F hF hc
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have hcard : F.card ≤ 1 := Finset.card_le_one.mpr (by
      intro A hA B hB
      obtain ⟨a, rfl⟩ := hF (show A ∈ (F : Set (Set X)) from hA)
      obtain ⟨b, rfl⟩ := hF (show B ∈ (F : Set (Set X)) from hB)
      exact (IsUltrametricDist.ball_eq_of_mem (Set.mem_sInter.mp hx _ hA)).trans
        (IsUltrametricDist.ball_eq_of_mem (Set.mem_sInter.mp hx _ hB)).symm)
    omega

namespace OMA101412

universe u

structure Points : Type u where
  i : ℕ
  j : ℕ

instance : Countable Points.{u} :=
  Function.Injective.countable (f := fun x : Points => (x.i, x.j)) (by
    rintro ⟨a, b⟩ ⟨c, e⟩ h
    cases h
    rfl)

noncomputable def scale (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

lemma scale_pos (i : ℕ) : 0 < scale i := by
  unfold scale
  positivity

lemma scale_le (i : ℕ) : scale i ≤ 1 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [scale, div_le_iff₀ hp, one_mul]
  linarith

lemma scale_small {δ : ℝ} (hδ : 0 < δ) : ∃ i, scale i < δ := by
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / δ)
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine ⟨i, ?_⟩
  rw [scale, div_lt_iff₀ hp, mul_comm, ← div_lt_iff₀ hδ]
  linarith

open scoped Classical in
noncomputable def d (x y : Points) : ℝ :=
  if x = y then 0 else if x.i = y.i then scale x.i else 1

lemma d_comm (x y : Points) : d x y = d y x := by
  by_cases hxy : x = y
  · subst y
    rfl
  simp only [d, if_neg hxy, if_neg (Ne.symm hxy)]
  by_cases h : x.i = y.i
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma d_pos {x y : Points} (h : x ≠ y) : 0 < d x y := by
  simp only [d, if_neg h]
  split_ifs
  · exact scale_pos _
  · norm_num

lemma d_nonneg (x y : Points) : 0 ≤ d x y := by
  by_cases h : x = y
  · simp [d, h]
  · exact (d_pos h).le

lemma d_le (x y : Points) : d x y ≤ 1 := by
  unfold d
  split_ifs <;> first | exact scale_le _ | norm_num

lemma d_ultra (x y z : Points) : d x z ≤ max (d x y) (d y z) := by
  by_cases hxy : x = y
  · subst y
    exact le_max_right _ _
  by_cases hyz : y = z
  · subst z
    exact le_max_left _ _
  by_cases h₁ : x.i = y.i
  · by_cases h₂ : y.i = z.i
    · apply le_max_of_le_left
      have h₃ := h₁.trans h₂
      by_cases hxz : x = z
      · simpa only [d, if_pos hxz, if_neg hxy, if_pos h₁] using (scale_pos x.i).le
      · simp only [d, if_neg hxz, if_neg hxy, if_pos h₁, if_pos h₃, le_refl]
    · exact (d_le x z).trans (le_max_of_le_right (by simp [d, hyz, h₂]))
  · exact (d_le x z).trans (le_max_of_le_left (by simp [d, hxy, h₁]))

noncomputable instance : MetricSpace Points.{u} where
  dist := d
  dist_self x := by simp [d]
  dist_comm := d_comm
  dist_triangle x y z := (d_ultra x y z).trans
    (max_le (le_add_of_nonneg_right (d_nonneg _ _)) (le_add_of_nonneg_left (d_nonneg _ _)))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    exact (d_pos hxy).ne' h

instance : IsUltrametricDist Points.{u} := ⟨d_ultra⟩

instance : DiscreteTopology Points.{u} := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have hx : ball x (scale x.i) = {x} := by
    ext y
    change d y x < scale x.i ↔ y = x
    constructor
    · intro hy
      by_contra hn
      rw [d_comm y x, d, if_neg (Ne.symm hn)] at hy
      split_ifs at hy
      · exact (lt_irrefl _) hy
      · exact (not_lt_of_ge (scale_le _)) hy
    · intro h
      subst y
      simpa [d] using scale_pos x.i
  rw [← hx]
  exact isOpen_ball

instance : LocallyCompactSpace Points.{u} := by
  constructor
  intro x s hs
  refine ⟨{x}, ?_, singleton_subset_iff.mpr (mem_of_mem_nhds hs), isCompact_singleton⟩
  exact (isOpen_discrete _).mem_nhds (mem_singleton x)

instance : SeparableSpace Points.{u} := separableSpace_iff_countable.mpr inferInstance

lemma cluster_dist (i j : ℕ) : dist (⟨i, j⟩ : Points.{u}) ⟨i, 0⟩ ≤ scale i := by
  change d ⟨i, j⟩ ⟨i, 0⟩ ≤ scale i
  have heq : (Points.mk.{u} i j).i = (Points.mk.{u} i 0).i := rfl
  simp only [d, if_pos heq]
  split_ifs
  · exact (scale_pos i).le
  · exact le_rfl

end OMA101412

open OMA101412

theorem OMA.solution : type_of% @OMA.S_mo_101412.main := by
  intro h
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := h Points ⟨0, oma101412_dim⟩
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous 1 zero_lt_one
  obtain ⟨i, hi⟩ := scale_small hδ
  let c : Points := ⟨i, 0⟩
  have : ProperSpace Y := ProperSpace.of_isClosed hY
  have hc := e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (e c) 1)
  have hfin := hc.finite_of_discrete
  have hf : Function.Injective (fun j : ℕ => (⟨i, j⟩ : Points)) := by
    intro a b hab
    exact congrArg Points.j hab
  apply (Set.infinite_range_of_injective hf) (hfin.subset ?_)
  rintro x ⟨j, rfl⟩
  exact (he ((cluster_dist i j).trans_lt hi)).le
