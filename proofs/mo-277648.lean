import OMAStatements.S_mo_277648
import Mathlib
open Matrix OMA.S_mo_277648

private lemma cs (a : ℝ) (v : Triple) : crosses (a • v) = (a*a) • crosses v := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [crosses, crossProduct, Pi.smul_apply] <;> ring

private lemma cc (v : Triple) : crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [crosses, crossProduct, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> ring

private lemma rp (v : Triple) (h : v 0 ≠ 0) : 0 < radius v := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  apply norm_pos_iff.mpr
  simpa using h

private lemma sets (v : Triple) (z : Vec) : (∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z) ↔ z ∈ signed (crosses v) := by
  simp [signed, crosses, Fin.exists_fin_succ, cross_self, Set.mem_range] <;> grind [cross_anticomm]

private lemma ns (v : Triple) (a : ℝ) (h : 0 < a) : normalize (a • v) = normalize v := by
  have e : radius (a • v) = a * radius v := by
    simp [radius, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h, mul_max_of_nonneg _ _ h.le]
  rw [OMA.S_mo_277648.normalize, e, _root_.mul_inv_rev, smul_smul]
  simp [mul_assoc, h.ne', OMA.S_mo_277648.normalize]

private lemma negmem (v : Triple) (z : Vec) : -z ∈ signed v ↔ z ∈ signed v := by
  simp [signed, neg_eq_iff_eq_neg, or_comm]
 theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  constructor
  · intro v
    refine ⟨Set.ext (sets v), ?_⟩
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      rcases ha with rfl | ⟨i,rfl | rfl⟩ <;> rcases hb with rfl | ⟨j,rfl | rfl⟩ <;> try simp only [map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, neg_neg] <;> first | exact Or.inl rfl | apply (negmem _ _).2; exact (sets _ _).1 ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩ | exact (sets _ _).1 ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
      · rw [map_zero, LinearMap.zero_apply]; exact Or.inl rfl
      · exact (sets v _).1 ⟨v i,⟨i,rfl⟩,v j,⟨j,rfl⟩,rfl⟩
    · intro h
      obtain ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,rfl⟩ := (sets _ _).2 h
      exact ⟨_,Or.inr ⟨i,Or.inl rfl⟩,_,Or.inr ⟨j,Or.inl rfl⟩,rfl⟩
  · intro v h
    have hv : v 0 ≠ 0 := by intro e; simp [e] at h
    have hw : crosses v 0 ≠ 0 := by intro e; change v 1 ⨯₃ v 2 = 0 at e; simp [e] at h
    let a := (radius (crosses v))⁻¹
    let b := (a*a)*(v 0 ⬝ᵥ (v 1 ⨯₃ v 2))
    have ha : 0 < a := inv_pos.mpr (rp _ hw)
    have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' ha.ne') h
    have e : crosses (step v) = b • v := by change crosses (a • crosses v) = _; rw [cs, cc, smul_smul]
    let c := (radius (b • v))⁻¹ * b
    have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (rp _ (by simpa [Pi.smul_apply, hb] using hv : (b • v) 0 ≠ 0)).ne') hb
    have f : step (step v) = c • v := by rw [step, e, OMA.S_mo_277648.normalize, smul_smul]
    rw [f, step, cs, ns _ _ (mul_self_pos.mpr hc)]
    rfl
