import OMAStatements.S_mo_86876
import Mathlib

namespace OMA.P219

open OMA.S_mo_86876

def D (p q r : Plane) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem combo3 {s : Set Plane} (hs : Convex ℝ s) {x y z : Plane} (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • x + b • y + c • z ∈ s := by
  have := hs.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![x, y, z])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc]) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simp [hx, hy, hz])
  simpa [Fin.sum_univ_three] using this

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext k; fin_cases k
  · exact h0
  · exact h1

theorem mem_big (A B C P : Plane) (hD : D A B C ≠ 0) (h1 : |D P B C| ≤ |D A B C|)
    (h2 : |D A P C| ≤ |D A B C|) (h3 : |D A B P| ≤ |D A B C|) {s : Set Plane}
    (hs : Convex ℝ s) (hA : B + C - A ∈ s) (hB : A + C - B ∈ s) (hC : A + B - C ∈ s) :
    P ∈ s := by
  have hα : D P B C / D A B C ≤ 1 := by
    have := (abs_div (D P B C) (D A B C)) ▸ (div_le_one (abs_pos.mpr hD)).mpr h1
    exact le_trans (le_abs_self _) this
  have hβ : D A P C / D A B C ≤ 1 := by
    have := (abs_div (D A P C) (D A B C)) ▸ (div_le_one (abs_pos.mpr hD)).mpr h2
    exact le_trans (le_abs_self _) this
  have hγ : D A B P / D A B C ≤ 1 := by
    have := (abs_div (D A B P) (D A B C)) ▸ (div_le_one (abs_pos.mpr hD)).mpr h3
    exact le_trans (le_abs_self _) this
  have key := combo3 hs hA hB hC (a := (1 - D P B C / D A B C) / 2) (b := (1 - D A P C / D A B C) / 2)
    (c := (1 - D A B P / D A B C) / 2) (by linarith) (by linarith) (by linarith) (by
      unfold D; unfold D at hD; field_simp; ring)
  convert key using 1
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    unfold D; unfold D at hD; field_simp; ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    unfold D; unfold D at hD; field_simp; ring


theorem line_param (p0 p1 p2 : Plane) (h01 : p0 ≠ p1) (hD : D p0 p1 p2 = 0) :
    ∃ t : ℝ, p2 = p0 + t • (p1 - p0) := by
  unfold D at hD
  by_cases hd0 : p1 0 - p0 0 = 0
  · have hd1 : p1 1 - p0 1 ≠ 0 := by
      intro hd1
      exact h01 (plane_ext (by linarith) (by linarith))
    have he0 : p2 0 - p0 0 = 0 := by
      rw [hd0] at hD
      have : (p1 1 - p0 1) * (p2 0 - p0 0) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hd1
    refine ⟨(p2 1 - p0 1) / (p1 1 - p0 1), plane_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hd0]; linarith
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
  · refine ⟨(p2 0 - p0 0) / (p1 0 - p0 0), plane_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; linear_combination hD

theorem nondeg {n : ℕ} (v : Fin n → Plane) (hv : IsConvexPolygon v) (i0 i1 i2 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) : D (v i0) (v i1) (v i2) ≠ 0 := by
  intro hD
  have hne : v i0 ≠ v i1 := fun h => h01 (hv.1 h)
  obtain ⟨t, ht⟩ := line_param _ _ _ hne hD
  have hm : ∀ i a b : Fin n, a ≠ i → b ≠ i → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y = 1 →
      x • v a + y • v b ∈ convexHull ℝ (v '' {j | j ≠ i}) := by
    intro i a b ha hb x y hx hy hxy
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_image_of_mem v (show a ∈ {j | j ≠ i} from ha)))
      (subset_convexHull ℝ _ (Set.mem_image_of_mem v (show b ∈ {j | j ≠ i} from hb))) hx hy hxy
  have ht0 : t ≠ 0 := by
    intro h; rw [h, zero_smul, add_zero] at ht; exact h02 (hv.1 ht.symm)
  have ht1 : t ≠ 1 := by
    intro h; rw [h, one_smul, add_sub_cancel] at ht; exact h12 (hv.1 ht.symm)
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · apply hv.2 i0
    have := hm i0 i2 i1 (Ne.symm h02) (Ne.symm h01) (1 / (1 - t)) (-t / (1 - t))
      (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith)
      (by field_simp; ring)
    convert this using 1
    rw [ht]
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have : (1 - t) ≠ 0 := by intro h; apply ht1; linarith
      field_simp; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have : (1 - t) ≠ 0 := by intro h; apply ht1; linarith
      field_simp; ring
  · rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · apply hv.2 i2
      have := hm i2 i0 i1 h02 h12 (1 - t) t (by linarith) (by linarith) (by ring)
      convert this using 1
      rw [ht]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · apply hv.2 i1
      have := hm i1 i0 i2 h01 (Ne.symm h12) (1 - 1 / t) (1 / t)
        (by rw [sub_nonneg, div_le_one hpos]; linarith) (by positivity) (by ring)
      convert this using 1
      rw [ht]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring

end OMA.P219

open OMA.S_mo_86876 OMA.P219 in
theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  intro n hn v hv
  have : Nonempty (Fin n × Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨⟨i, j, k⟩, hmax⟩ :=
    Finite.exists_max (fun t : Fin n × Fin n × Fin n => |D (v t.1) (v t.2.1) (v t.2.2)|)
  have hD : D (v i) (v j) (v k) ≠ 0 := by
    intro h0
    have := hmax (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
    simp only [h0, abs_zero] at this
    exact nondeg v hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (abs_nonpos_iff.mp this)
  set A := v i
  set B := v j
  set C := v k
  let c : Plane := (1 / 3 : ℝ) • (A + B + C)
  let h := AffineMap.homothety c (-2 : ℝ)
  have hhA : ∀ X : Plane, h X = A + B + C - 2 • X := by
    intro X
    simp only [h, c, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
  let w : Fin (n - 1) → Plane := fun t => if t.val = 0 then A else if t.val = 1 then B else C
  let u : Fin (n - 1) → Plane := fun t => h (w t)
  have hu0 : B + C - A ∈ Set.range u := ⟨⟨0, by omega⟩, by
    rw [show u ⟨0, by omega⟩ = h A by simp [u, w], hhA]
    apply plane_ext <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring⟩
  have hu1 : A + C - B ∈ Set.range u := ⟨⟨1, by omega⟩, by
    rw [show u ⟨1, by omega⟩ = h B by simp [u, w], hhA]
    apply plane_ext <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring⟩
  have hu2 : A + B - C ∈ Set.range u := ⟨⟨2, by omega⟩, by
    rw [show u ⟨2, by omega⟩ = h C by simp [u, w], hhA]
    apply plane_ext <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring⟩
  refine ⟨u, w, ?_, ?_, ?_⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨l, rfl⟩
    exact mem_big A B C (v l) hD (hmax (l, j, k)) (hmax (i, l, k)) (hmax (i, j, l))
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu0) (subset_convexHull ℝ _ hu1)
      (subset_convexHull ℝ _ hu2)
  · rintro _ ⟨t, rfl⟩
    simp only [w]
    split_ifs
    · exact subset_convexHull ℝ _ ⟨i, rfl⟩
    · exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · exact subset_convexHull ℝ _ ⟨k, rfl⟩
  · apply le_of_eq
    have hr : Set.range u = h '' Set.range w := Set.range_comp h w
    rw [hr, ← AffineMap.image_convexHull]
    unfold area
    rw [MeasureTheory.Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num

