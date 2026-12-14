import OMAStatements.S_mo_209824

open OMA.S_mo_209824

namespace OMA.P_mo_209824

open MeasureTheory

def S0 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

def T0 : Set (Fin 2 → ℝ) := convexHull ℝ (latticePt '' (S0 : Set (ℤ × ℤ)))

lemma mem_T0 (z : ℤ × ℤ) (hz : z ∈ S0) : latticePt z ∈ T0 :=
  subset_convexHull ℝ _ ⟨z, hz, rfl⟩

lemma vol_img (w : Fin 2 → ℝ) (p q r s : ℝ) (A : Set (Fin 2 → ℝ)) :
    volume ((fun x => w + x) '' (Matrix.toLin' !![p, q; r, s] '' A)) =
      ENNReal.ofReal |p * s - q * r| * volume A := by
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', Matrix.det_fin_two_of]

lemma T0_poly : IsConvexLatticePolygon T0 := by
  refine ⟨S0, rfl, ?_⟩
  let U : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hU : IsOpen U := by
    simp only [U, Set.setOf_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hUT : U ⊆ T0 := by
    rintro p ⟨h0, h1, h2⟩
    have key := (convex_convexHull ℝ (latticePt '' (S0 : Set (ℤ × ℤ)))).sum_mem
      (t := Finset.univ) (w := ![1 - p 0 - p 1, p 0, p 1])
      (z := ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)]) ?_ ?_ ?_
    · have hp : p = ∑ i, ![1 - p 0 - p 1, p 0, p 1] i •
          ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)] i := by
        funext i
        fin_cases i <;> simp [Fin.sum_univ_three, latticePt]
      show p ∈ convexHull ℝ (latticePt '' (S0 : Set (ℤ × ℤ)))
      rw [hp]
      exact key
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three] <;> ring
    · intro i _
      fin_cases i
      · exact mem_T0 _ (by simp [S0])
      · exact mem_T0 _ (by simp [S0])
      · exact mem_T0 _ (by simp [S0])
  refine ⟨![1/4, 1/4], interior_mono hUT ?_⟩
  rw [hU.interior_eq]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

lemma area_T0 : area T0 ≤ 1 / 2 := by
  unfold area
  let D : Set (Fin 2 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  let D' : Set (Fin 2 → ℝ) := {p | p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ 1 ≤ p 0 + p 1}
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx0, hx1, hx2⟩ := hx
    obtain ⟨hy0, hy1, hy2⟩ := hy
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · nlinarith
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  have hTD : T0 ⊆ D := by
    apply convexHull_min _ hDc
    rintro _ ⟨z, hz, rfl⟩
    simp only [S0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [latticePt]
  have hD'm : MeasurableSet D' := by
    simp only [D', Set.setOf_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))
  have hU : D ∪ D' ⊆ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    intro p hp
    rcases hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  have hIcc : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  let e : Fin 2 → ℝ := ![1, 0]
  have hK : LinearMap.ker f ≠ ⊤ := by
    intro h
    have := (Submodule.eq_top_iff'.mp h) e
    simp [f, e] at this
  have hI : volume (D ∩ D') = 0 := by
    apply measure_mono_null (t := (fun p => -e + p) ⁻¹' (LinearMap.ker f))
    · rintro p ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩
      rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
      show (-e + p) 0 + (-e + p) 1 = 0
      simp [e, Matrix.vecHead, Matrix.vecTail]
      linarith
    · rw [measure_preimage_add]
      exact Measure.addHaar_submodule volume _ hK
  have hR : volume D ≤ volume D' := by
    have hsub : (fun x => (![1, 1] : Fin 2 → ℝ) + x) ''
        (Matrix.toLin' !![(-1 : ℝ), 0; 0, -1] '' D) ⊆ D' := by
      rintro _ ⟨_, ⟨z, ⟨h0, h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
    have := measure_mono (μ := volume) hsub
    rw [vol_img] at this
    simpa using this
  have hsum : volume D + volume D ≤ 1 := by
    calc volume D + volume D ≤ volume D + volume D' := by gcongr
      _ = volume (D ∪ D') + volume (D ∩ D') := (measure_union_add_inter D hD'm).symm
      _ ≤ 1 := by
        rw [hI, add_zero, ← hIcc]
        exact measure_mono hU
  have hfin : volume D ≠ ⊤ := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h2
  have h3 := ENNReal.toReal_mono hfin (measure_mono (μ := volume) hTD)
  linarith

lemma area_P (v a b : ℤ × ℤ) (hsub : T0 ⊆ latticeParallelogram v a b) :
    1 ≤ area (latticeParallelogram v a b) := by
  unfold area
  obtain ⟨s0, -, t0, -, e0⟩ := hsub (mem_T0 (0, 0) (by simp [S0]))
  obtain ⟨s1, -, t1, -, e1⟩ := hsub (mem_T0 (1, 0) (by simp [S0]))
  obtain ⟨s2, -, t2, -, e2⟩ := hsub (mem_T0 (0, 1) (by simp [S0]))
  have q0x : (0 : ℝ) = v.1 + s0 * a.1 + t0 * b.1 := by
    have := congrFun e0 0; simp [latticePt] at this; linarith
  have q0y : (0 : ℝ) = v.2 + s0 * a.2 + t0 * b.2 := by
    have := congrFun e0 1; simp [latticePt] at this; linarith
  have q1x : (1 : ℝ) = v.1 + s1 * a.1 + t1 * b.1 := by
    have := congrFun e1 0; simp [latticePt] at this; linarith
  have q1y : (0 : ℝ) = v.2 + s1 * a.2 + t1 * b.2 := by
    have := congrFun e1 1; simp [latticePt] at this; linarith
  have q2x : (0 : ℝ) = v.1 + s2 * a.1 + t2 * b.1 := by
    have := congrFun e2 0; simp [latticePt] at this; linarith
  have q2y : (1 : ℝ) = v.2 + s2 * a.2 + t2 * b.2 := by
    have := congrFun e2 1; simp [latticePt] at this; linarith
  have hX1 : (s1 - s0) * (a.1 : ℝ) + (t1 - t0) * b.1 = 1 := by linarith
  have hY1 : (s1 - s0) * (a.2 : ℝ) + (t1 - t0) * b.2 = 0 := by linarith
  have hX2 : (s2 - s0) * (a.1 : ℝ) + (t2 - t0) * b.1 = 0 := by linarith
  have hY2 : (s2 - s0) * (a.2 : ℝ) + (t2 - t0) * b.2 = 1 := by linarith
  have hk : (1 : ℝ) = ((s1 - s0) * (t2 - t0) - (t1 - t0) * (s2 - s0)) *
      ((a.1 : ℝ) * b.2 - b.1 * a.2) := by
    linear_combination (-((s2 - s0) * (a.2 : ℝ) + (t2 - t0) * b.2)) * hX1 - hY2 +
      ((s2 - s0) * (a.1 : ℝ) + (t2 - t0) * b.1) * hY1
  have hDz : ((a.1 * b.2 - b.1 * a.2 : ℤ) : ℝ) = (a.1 : ℝ) * b.2 - b.1 * a.2 := by
    push_cast; ring
  have hDz0 : (a.1 * b.2 - b.1 * a.2 : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hDz
    rw [← hDz, mul_zero] at hk
    exact one_ne_zero hk
  have hD1 : (1 : ℝ) ≤ |(a.1 : ℝ) * b.2 - b.1 * a.2| := by
    rw [← hDz]
    have := Int.one_le_abs hDz0
    exact_mod_cast this
  have hPc : IsCompact (latticeParallelogram v a b) := by
    have : latticeParallelogram v a b =
        (fun st : ℝ × ℝ => latticePt v + st.1 • latticePt a + st.2 • latticePt b) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext p
      constructor
      · rintro ⟨s, hs, t, ht, rfl⟩
        exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        exact ⟨s, hs, t, ht, rfl⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hsubP : (fun x => latticePt v + x) ''
      (Matrix.toLin' !![(a.1 : ℝ), b.1; a.2, b.2] '' Set.Icc 0 1) ⊆
        latticeParallelogram v a b := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z 0, ⟨by simpa using hz.1 0, by simpa using hz.2 0⟩, z 1,
      ⟨by simpa using hz.1 1, by simpa using hz.2 1⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [latticePt, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hm := ENNReal.toReal_mono hPc.measure_lt_top.ne (measure_mono (μ := volume) hsubP)
  rw [vol_img] at hm
  have hIcc : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  rw [hIcc, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)] at hm
  linarith

end OMA.P_mo_209824

theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α hα
  obtain ⟨v, a, b, hsub, hle⟩ := hα OMA.P_mo_209824.T0 OMA.P_mo_209824.T0_poly
  have h1 := OMA.P_mo_209824.area_P v a b hsub
  have h2 := OMA.P_mo_209824.area_T0
  have h3 : 0 ≤ area OMA.P_mo_209824.T0 := ENNReal.toReal_nonneg
  have hpos : 0 < α := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 hpos.le
  linarith
