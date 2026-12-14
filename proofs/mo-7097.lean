import OMAStatements.S_mo_7097
import Mathlib

open OMA.S_mo_7097 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro hmain
  classical
  letI : TopologicalSpace (DihedralGroup 4) := ⊥
  haveI : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  haveI : IsTopologicalGroup (DihedralGroup 4) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hcc : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide
  have hc1 : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
  have hcomm : (DihedralGroup.r 2 : DihedralGroup 4)
      = DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ * (DihedralGroup.r 1)⁻¹ := by
    decide
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (DihedralGroup 4), ∀ x, x ∈ H ↔ x = 1 ∨ x = DihedralGroup.r 2 :=
    ⟨{ carrier := {x | x = 1 ∨ x = DihedralGroup.r 2}
       mul_mem' := by
         rintro a b (rfl | rfl) (rfl | rfl)
         · exact Or.inl (mul_one _)
         · exact Or.inr (one_mul _)
         · exact Or.inr (mul_one _)
         · exact Or.inl hcc
       one_mem' := Or.inl rfl
       inv_mem' := by
         rintro a (rfl | rfl)
         · exact Or.inl inv_one
         · exact Or.inr (inv_eq_of_mul_eq_one_left hcc) }, fun x => Iff.rfl⟩
  have hneg : (LinearIsometryEquiv.neg ℂ : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1))
      * LinearIsometryEquiv.neg ℂ = 1 := by
    ext v
    simp
  have hf : ∀ a b : H,
      (if ((a * b : H) : DihedralGroup 4) = 1
        then (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) else LinearIsometryEquiv.neg ℂ)
        = (if (a : DihedralGroup 4) = 1 then 1 else LinearIsometryEquiv.neg ℂ)
          * (if (b : DihedralGroup 4) = 1 then 1 else LinearIsometryEquiv.neg ℂ) := by
    intro a b
    have hab : ((a * b : H) : DihedralGroup 4) = (a : DihedralGroup 4) * (b : DihedralGroup 4) := rfl
    rw [hab]
    rcases (hH a).mp a.2 with ha | ha <;> rcases (hH b).mp b.2 with hb | hb <;> rw [ha, hb]
    · rw [mul_one, if_pos rfl, mul_one]
    · rw [one_mul, if_pos rfl, if_neg hc1, one_mul]
    · rw [mul_one, if_neg hc1, if_pos rfl, mul_one]
    · rw [hcc, if_pos rfl, if_neg hc1, hneg]
  obtain ⟨π, -, U, hU⟩ := hmain (DihedralGroup 4) H 1
    (MonoidHom.mk' (fun x : H => if (x : DihedralGroup 4) = 1
      then (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) else LinearIsometryEquiv.neg ℂ) hf)
  have hr2H : (DihedralGroup.r 2 : DihedralGroup 4) ∈ H := (hH _).mpr (Or.inr rfl)
  have hpi : ∀ v : EuclideanSpace ℂ (Fin 1), π (DihedralGroup.r 2) v = -v := by
    intro v
    have h1 := hU ⟨DihedralGroup.r 2, hr2H⟩ v
    have h2 : U (π (DihedralGroup.r 2) v)
        = (if (DihedralGroup.r 2 : DihedralGroup 4) = 1
            then (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1))
            else LinearIsometryEquiv.neg ℂ) (U v) := h1
    rw [if_neg hc1] at h2
    apply U.injective
    rw [h2]
    simp
  obtain ⟨e, he0⟩ : ∃ e : EuclideanSpace ℂ (Fin 1), e 0 = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsm : ∀ w : EuclideanSpace ℂ (Fin 1), w = (w 0) • e := by
    intro w
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [he0]
  have hlam : ∀ g1 g2 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1),
      (g1 * g2) e 0 = g1 e 0 * g2 e 0 := by
    intro g1 g2
    have h1 : (g1 * g2) e = g1 (g2 e) := rfl
    have h2 : g1 (g2 e) = (g2 e 0) • g1 e := by
      conv_lhs => rw [hsm (g2 e)]
      exact map_smul g1 _ _
    rw [h1, h2]
    simp [mul_comm]
  have h1e : (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) e 0 = 1 := he0
  have hinv : ∀ g : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1), g e 0 * g⁻¹ e 0 = 1 := by
    intro g
    rw [← hlam, mul_inv_cancel]
    exact h1e
  have hA := hinv (π (DihedralGroup.sr 0))
  have hB := hinv (π (DihedralGroup.r 1))
  have h3 : π (DihedralGroup.r 2) e 0 = 1 := by
    rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, hlam, hlam, hlam]
    calc π (DihedralGroup.sr 0) e 0 * π (DihedralGroup.r 1) e 0 * (π (DihedralGroup.sr 0))⁻¹ e 0
          * (π (DihedralGroup.r 1))⁻¹ e 0
        = (π (DihedralGroup.sr 0) e 0 * (π (DihedralGroup.sr 0))⁻¹ e 0)
          * (π (DihedralGroup.r 1) e 0 * (π (DihedralGroup.r 1))⁻¹ e 0) := by ring
      _ = 1 := by rw [hA, hB, one_mul]
  have h4 : π (DihedralGroup.r 2) e 0 = -1 := by
    rw [hpi e]
    simp [he0]
  rw [h3] at h4
  norm_num at h4
