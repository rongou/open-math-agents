import OMAStatements.S_mo_475231

open OMA.S_mo_475231

private noncomputable def projFirst (k l m : ℕ) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun v r := if h : r.val + (m - l) < k then v ⟨r.val + (m - l), h⟩ else 0
  map_add' u v := by
    ext r
    by_cases h : r.val + (m - l) < k <;> simp [h]
  map_smul' c v := by
    ext r
    by_cases h : r.val + (m - l) < k <;> simp [h]

private noncomputable def projSecond (k l : ℕ) (hkl : k ≤ l) : (Fin l → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun v r := v ⟨r.val + (l - k), by omega⟩
  map_add' u v := by
    ext r
    simp
  map_smul' c v := by
    ext r
    simp

private lemma projFirst_single (k l m : ℕ) (i : Fin k) :
    projFirst k l m (Pi.single i (1 : ℚ)) =
      if h : m - l ≤ i.val then
        Pi.single (⟨i.val - (m - l), by omega⟩ : Fin k) (1 : ℚ)
      else 0 := by
  ext r
  simp only [projFirst, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hm : m - l ≤ i.val
  · rw [dif_pos hm]
    by_cases hr : r.val + (m - l) < k
    · rw [dif_pos hr]
      by_cases heq : (⟨r.val + (m - l), hr⟩ : Fin k) = i
      · have hval : r.val + (m - l) = i.val := by simpa using congrArg Fin.val heq
        have hreq : r = ⟨i.val - (m - l), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hreq]
        simp
      · have hval : r.val + (m - l) ≠ i.val := fun h => heq (Fin.ext h)
        have hrne : r ≠ ⟨i.val - (m - l), by omega⟩ := fun h => hval (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hrne]
    · rw [dif_neg hr]
      have hrne : r ≠ ⟨i.val - (m - l), by omega⟩ := by
        intro hcon
        have := congrArg Fin.val hcon
        dsimp at this
        omega
      simp [Pi.single_eq_of_ne hrne]
  · rw [dif_neg hm]
    simp only [Pi.zero_apply]
    by_cases hr : r.val + (m - l) < k
    · rw [dif_pos hr]
      have hne : (⟨r.val + (m - l), hr⟩ : Fin k) ≠ i := by
        intro hcon
        have := congrArg Fin.val hcon
        dsimp at this
        omega
      exact Pi.single_eq_of_ne hne 1
    · rw [dif_neg hr]

private lemma projSecond_single (k l : ℕ) (hkl : k ≤ l) (j : Fin l) :
    projSecond k l hkl (Pi.single j (1 : ℚ)) =
      if h : l - k ≤ j.val then
        Pi.single (⟨j.val - (l - k), by omega⟩ : Fin k) (1 : ℚ)
      else 0 := by
  ext r
  simp only [projSecond, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : l - k ≤ j.val
  · rw [dif_pos hj]
    by_cases heq : (⟨r.val + (l - k), by omega⟩ : Fin l) = j
    · have hval : r.val + (l - k) = j.val := by simpa using congrArg Fin.val heq
      have hreq : r = ⟨j.val - (l - k), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hreq]
      simp
    · have hval : r.val + (l - k) ≠ j.val := fun h => heq (Fin.ext h)
      have hrne : r ≠ ⟨j.val - (l - k), by omega⟩ := fun h => hval (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hrne]
  · rw [dif_neg hj]
    simp only [Pi.zero_apply]
    have hne : (⟨r.val + (l - k), by omega⟩ : Fin l) ≠ j := by
      intro hcon
      have := congrArg Fin.val hcon
      dsimp at this
      omega
    exact Pi.single_eq_of_ne hne 1

theorem OMA.solution : type_of% @OMA.S_mo_475231.main := by
  intro k l m hkl hlm
  let f₁ : IsometryModel k →ₐ[ℚ] IsometryModel k :=
    ExteriorAlgebra.map (projFirst k l m)
  let f₂ : IsometryModel l →ₐ[ℚ] IsometryModel k :=
    ExteriorAlgebra.map (projSecond k l hkl)
  let B : IsometryModel k →ₗ[ℚ] IsometryModel l →ₗ[ℚ] IsometryModel k :=
    LinearMap.mk₂ ℚ (fun x y => f₁ x * f₂ y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [Algebra.smul_mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [Algebra.mul_smul_comm])
  refine ⟨TensorProduct.lift B, ?_, ?_, ?_⟩
  · simp [B, f₁, f₂]
  · intro j
    simp only [TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, map_one, one_mul, f₁, f₂, gen]
    have hmap : ExteriorAlgebra.map (projSecond k l hkl) (ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) =
        ExteriorAlgebra.ι ℚ (projSecond k l hkl (Pi.single j (1 : ℚ))) :=
      LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι (projSecond k l hkl)) (Pi.single j (1 : ℚ))
    rw [hmap, projSecond_single k l hkl j]
    split_ifs <;> simp
  · intro i
    simp only [TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, map_one, mul_one, f₁, f₂, gen]
    have hmap : ExteriorAlgebra.map (projFirst k l m) (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ))) =
        ExteriorAlgebra.ι ℚ (projFirst k l m (Pi.single i (1 : ℚ))) :=
      LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι (projFirst k l m)) (Pi.single i (1 : ℚ))
    rw [hmap, projFirst_single k l m i]
    split_ifs <;> simp
