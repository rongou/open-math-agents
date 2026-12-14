import OMAStatements.S_mo_281345
import Mathlib

open OMA.S_mo_281345 Set
open scoped ContDiff

private theorem convexCell {n} (c : Cell n) : Convex ℝ c.region := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, su, rfl⟩ := hx
  obtain ⟨v, hv, sv, rfl⟩ := hy
  refine ⟨fun i => a * u i + b * v i, ?_, ?_, ?_⟩
  · intro i
    rcases eq_or_lt_of_le ha with h|h
    · subst a
      simp_all
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hu i)) (mul_nonneg hb (hv i).le)
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, su, sv, hab]
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private abbrev Q := EuclideanQuadrant 4
private def coord (x : Q) : ℝ := x.val 0
private theorem coordCont : Continuous coord := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val
private def strips : TopologicalSpace.Opens Q :=
  ⟨⋃ j : ℕ, coord ⁻¹' Ioo (2 * (j : ℝ)) (2 * j + 1), isOpen_iUnion (fun _ => isOpen_Ioo.preimage coordCont)⟩
private noncomputable def middle (j : ℕ) : strips := by
  let x : Q := ⟨EuclideanSpace.single 0 (2 * (j : ℝ) + 1/2), by intro i; simp; split <;> positivity⟩
  refine ⟨x, mem_iUnion.mpr ⟨j, ?_⟩⟩
  change 2 * (j : ℝ) < x.val 0 ∧ x.val 0 < 2 * j + 1
  simp [x] <;> norm_num

private theorem gap (j : ℕ) (x : strips) : coord x.val ≠ 2 * (j : ℝ) + 1 := by
  obtain ⟨m, h⟩ := mem_iUnion.mp x.property
  change 2 * (m : ℝ) < coord x.val ∧ coord x.val < 2 * m + 1 at h
  intro he
  rcases le_or_gt m j with hm|hm
  · have := (Nat.cast_le (α := ℝ)).mpr hm
    linarith [h.2]
  · have := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hm)
    push_cast at this
    linarith [h.1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281345.main) := by
  classical
  intro H
  letI : T2Space Q := by unfold Q EuclideanQuadrant; infer_instance
  letI : SecondCountableTopology Q := by unfold Q EuclideanQuadrant; infer_instance
  letI : Nonempty strips := ⟨middle 0⟩
  obtain ⟨n,k,c,_,⟨e⟩⟩ := H 4 (by decide) strips
  let f (i : Fin k) (x : (c i).region) : ℝ := coord (e.symm ⟨x.val, mem_iUnion.mpr ⟨i,x.property⟩⟩).val
  have hf (i : Fin k) : Continuous (f i) := coordCont.comp (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))
  have bound (i : Fin k) : BddAbove (range (f i)) := by
    letI : PreconnectedSpace (c i).region := isPreconnected_iff_preconnectedSpace.mp (convexCell _).isPreconnected
    have hc := (isPreconnected_range (hf i)).ordConnected
    by_cases h : Nonempty (c i).region
    · obtain ⟨x⟩ := h
      obtain ⟨j,hj⟩ := mem_iUnion.mp (e.symm ⟨x.val, mem_iUnion.mpr ⟨i,x.property⟩⟩).property
      change 2 * (j : ℝ) < f i x ∧ f i x < 2 * j + 1 at hj
      refine ⟨2 * (j : ℝ) + 1, ?_⟩
      rintro z ⟨y,rfl⟩
      by_contra! hy
      obtain ⟨w,hw⟩ := hc.out (mem_range_self x) (mem_range_self y) ⟨hj.2.le,hy.le⟩
      exact gap j _ hw
    · refine ⟨0, ?_⟩
      rintro z ⟨x,rfl⟩
      exact (h ⟨x⟩).elim
  have hb := (Set.finite_univ (α := Fin k)).bddAbove_biUnion.mpr (fun i _ => bound i)
  obtain ⟨B,hB⟩ := hb
  obtain ⟨j,hj⟩ := exists_nat_gt (|B| + 1)
  let x := middle j
  obtain ⟨i,hi⟩ := mem_iUnion.mp (e x).property
  let y : (c i).region := ⟨(e x).val,hi⟩
  have hh : f i y ≤ B := hB (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_univ i,mem_range_self y⟩⟩)
  change coord (e.symm (e x)).val ≤ B at hh
  rw [e.symm_apply_apply] at hh
  simp [x, middle, coord] at hh
  linarith [le_abs_self B]
