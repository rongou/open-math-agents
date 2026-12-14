import OMAStatements.S_mo_88503

open OMA.S_mo_88503
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_88503

theorem measurable_graph_property {ι : Type} [Finite ι] (D : ℝ)
    (P : SimpleGraph ι → Prop) : MeasurableSet {x | P (geometricGraph D x)} := by
  classical
  have hAdj (i j : ι) : MeasurableSet {x : ι → Plane | (geometricGraph D x).Adj i j} := by
    by_cases h : i = j
    · simp [geometricGraph, h]
    · simpa [geometricGraph, h] using
        (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j))
          (measurable_const (a := D)))
  have hf (G : SimpleGraph ι) : MeasurableSet {x : ι → Plane | geometricGraph D x = G} := by
    have he : {x : ι → Plane | geometricGraph D x = G} =
        ⋂ i, ⋂ j, {x | (geometricGraph D x).Adj i j ↔ G.Adj i j} := by
      ext x
      simp [← SimpleGraph.adj_inj, funext_iff]
    rw [he]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : G.Adj i j
    · simpa [h] using hAdj i j
    · simp only [h, iff_false]
      exact (hAdj i j).compl
  have he : {x | P (geometricGraph D x)} =
      ⋃ G : {G : SimpleGraph ι // P G}, {x : ι → Plane | geometricGraph D x = G.val} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨G, h, e⟩ => e ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun G => hf G.val

theorem measurable_component {ι : Type} [Finite ι] (D : ℝ) (S : Finset ι) :
    MeasurableSet {x : ι → Plane | isComponent D x S} :=
  measurable_graph_property D fun G => ∃ C : G.ConnectedComponent, C.supp = (S : Set ι)

theorem component_iff {ι : Type} (D : ℝ) (x : ι → Plane) (S : Finset ι) :
    isComponent D x S ↔
      (geometricGraph D (fun i : S => x i)).Connected ∧
        ∀ (i : S) (j : {j : ι // j ∉ S}), D < dist (x i) (x j) := by
  classical
  let G := geometricGraph D x
  have hG : geometricGraph D (fun i : S => x i) = G.induce (S : Set ι) := by
    ext i j
    change (i ≠ j ∧ dist (x i) (x j) ≤ D) ↔
      (i.val ≠ j.val ∧ dist (x i) (x j) ≤ D)
    exact and_congr (not_congr ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩) Iff.rfl
  rw [hG]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun s : Set ι => (G.induce s).Connected) hC).mp C.connected_toSimpleGraph
    · intro i j
      apply lt_of_not_ge
      intro h
      have ha : G.Adj i.val j.val := ⟨fun e => j.property (e ▸ i.property), h⟩
      have hi : i.val ∈ C.supp := hC.symm ▸ i.property
      have hj := C.mem_supp_of_adj_mem_supp hi ha
      apply j.property
      change j.val ∈ (S : Set ι)
      rw [← hC]
      exact hj
  · rintro ⟨hc, ha⟩
    obtain ⟨u⟩ := hc.nonempty
    have hclosed {a b : ι} (hab : G.Adj a b) (hs : a ∈ S) : b ∈ S := by
      by_contra hn
      exact (not_lt_of_ge hab.2) (ha ⟨a, hs⟩ ⟨b, hn⟩)
    refine ⟨G.connectedComponentMk u.val, ?_⟩
    ext v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hv
      have hr := (G.reachable_iff_reflTransGen u.val v).mp hv.symm
      clear hv
      induction hr with
      | refl => exact u.property
      | tail _ h ih => exact hclosed h ih
    · intro hv
      exact (hc.preconnected ⟨v, hv⟩ u).map (SimpleGraph.Embedding.induce (S : Set ι)).toHom

theorem finite_uniform (R : ℝ) (hR : 0 < R) : IsFiniteMeasure (uniformDisk R) := by
  refine ⟨?_⟩
  rw [uniformDisk, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Metric.measure_closedBall_pos _ _ hR))
    measure_closedBall_lt_top

theorem component_integral (N : ℕ) (R D : ℝ) (hR : 0 < R) (S : Finset (Fin N)) :
    (∫⁻ x, Set.indicator {x | isComponent D x S} 1 x
        ∂Measure.pi (fun _ : Fin N => uniformDisk R)) =
      ∫⁻ y, Set.indicator {y : S → Plane | (geometricGraph D y).Connected}
        (fun y => uniformDisk R (avoidance D y) ^ (N - S.card)) y
          ∂Measure.pi (fun _ : S => uniformDisk R) := by
  classical
  letI := finite_uniform R hR
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) (fun i => i ∈ S)
  let T : Set ((S → Plane) × ({j : Fin N // j ∉ S} → Plane)) :=
    {p | (geometricGraph D p.1).Connected ∧ ∀ j, p.2 j ∈ avoidance D p.1}
  have hE : {x | isComponent D x S} = e ⁻¹' T := by
    ext x
    change isComponent D x S ↔
      (geometricGraph D (fun i : S => x i)).Connected ∧
        ∀ (j : {j : Fin N // j ∉ S}) (i : S), D < dist (x i) (x j)
    rw [component_iff]
    tauto
  have hT : MeasurableSet T := by
    have h := e.symm.measurable (measurable_component D S)
    rw [hE, Set.preimage_preimage] at h
    simpa only [Function.comp_def, e.apply_symm_apply, Set.preimage_id'] using h
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin N => uniformDisk R))
      ((Measure.pi (fun _ : S => uniformDisk R)).prod
        (Measure.pi (fun _ : {j : Fin N // j ∉ S} => uniformDisk R))) := by
    convert (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N => uniformDisk R) (fun i => i ∈ S)) using 4 <;> apply Subsingleton.elim
  rw [lintegral_indicator_one (measurable_component D S), hE]
  rw [hp.measure_preimage_equiv T, Measure.prod_apply hT]
  apply lintegral_congr
  intro y
  by_cases hy : (geometricGraph D y).Connected
  · have he : Prod.mk y ⁻¹' T = Set.pi Set.univ (fun _ => avoidance D y) := by
      ext z
      simp [T, hy, Set.mem_pi]
    rw [he, Measure.pi_pi]
    simp [hy, Fintype.card_subtype_compl, Fintype.card_coe]
  · have he : Prod.mk y ⁻¹' T = ∅ := by
      ext z
      simp [T, hy]
    simp [he, hy]

end OMA.P_mo_88503

open OMA.P_mo_88503

theorem OMA.solution : type_of% @OMA.S_mo_88503.main := by
  classical
  intro N k R D hR hD
  unfold smallVertexCount
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [lintegral_const_mul _ (measurable_one.indicator (measurable_component D S)),
      component_integral N R D hR S]
  · intro S hS
    exact measurable_const.mul (measurable_one.indicator (measurable_component D S))
