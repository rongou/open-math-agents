import OMAStatements.S_mo_447003

namespace OMA
open Matrix

private lemma reconstruction_bilin_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < M.toBilin' x x := by
  rw [Matrix.toBilin'_apply']
  simpa using hM.dotProduct_mulVec_pos hx

private lemma reconstruction_proportional {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ x y, A.toBilin' x y = 0 ↔ B.toBilin' x y = 0) :
    ∃ c : ℝ, 0 < c ∧ B = c • A := by
  let a := A.toBilin'
  let b := B.toBilin'
  have ha : a.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  have hb : b.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
  have hrow (x : Fin d → ℝ) (hx : x ≠ 0) (y : Fin d → ℝ) :
      b x y = (b x x / a x x) * a x y := by
    have haxx : a x x ≠ 0 := (reconstruction_bilin_pos hA hx).ne'
    let t := a x y / a x x
    have hz : a x (y - t • x) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      change a x y - (a x y / a x x) * a x x = 0
      rw [div_mul_cancel₀ _ haxx, sub_self]
    have hw : b x (y - t • x) = 0 := (h x _).mp hz
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hw
    dsimp [t] at hw
    rw [hw]
    ring
  let e : Fin d → ℝ := fun _ => 1
  have he : e ≠ 0 := by
    intro hzero
    have hv := congrFun hzero (⟨0, hd⟩ : Fin d)
    change (1 : ℝ) = 0 at hv
    exact one_ne_zero hv
  let c := b e e / a e e
  have heq (x : Fin d → ℝ) : b x e = c * a x e := by
    rw [← hb.eq e x, ← ha.eq e x]
    exact hrow e he x
  have hnonorth (x : Fin d → ℝ) (hx : a x e ≠ 0) (y : Fin d → ℝ) :
      b x y = c * a x y := by
    have hx0 : x ≠ 0 := by
      intro hzero
      apply hx
      simp [hzero]
    have hc : b x x / a x x = c :=
      mul_right_cancel₀ hx ((hrow x hx0 e).symm.trans (heq x))
    rw [hrow x hx0, hc]
  have hall (x y : Fin d → ℝ) : b x y = c * a x y := by
    by_cases hx : a x e = 0
    · have hxe : a (x + e) e ≠ 0 := by
        simpa [hx] using (reconstruction_bilin_pos hA he).ne'
      have hsum := hnonorth (x + e) hxe y
      simp only [map_add, LinearMap.add_apply] at hsum
      rw [hrow e he y] at hsum
      change b x y + c * a e y = c * (a x y + a e y) at hsum
      linarith
    · exact hnonorth x hx y
  refine ⟨c, div_pos (reconstruction_bilin_pos hB he) (reconstruction_bilin_pos hA he), ?_⟩
  apply Matrix.toBilin'.injective
  rw [map_smul]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact hall x y

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_447003.main := by
  intro d hd orthogonal horth volumeDensity hv
  obtain ⟨A, hA, hAorth⟩ := horth
  have hAdet : 0 < A.det := hA.det_pos
  have hratio : 0 < volumeDensity ^ 2 / A.det := div_pos (by positivity) hAdet
  let c : ℝ := (volumeDensity ^ 2 / A.det) ^ (d : ℝ)⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hratio _
  have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcpow : c ^ d = volumeDensity ^ 2 / A.det := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hratio.le hdreal
  have hG : (c • A).PosDef := hA.smul hc
  have hGdet : (c • A).det = volumeDensity ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, hcpow, div_mul_cancel₀ _ hAdet.ne']
  have hGorth (x y : Fin d → ℝ) : orthogonal x y ↔ (c • A).toBilin' x y = 0 := by
    rw [map_smul]
    change orthogonal x y ↔ c * A.toBilin' x y = 0
    rw [hAorth, mul_eq_zero, or_iff_right hc.ne']
  refine ⟨c • A, ⟨hG, hGdet, hGorth⟩, ?_⟩
  rintro B ⟨hB, hBdet, hBorth⟩
  obtain ⟨k, hk, rfl⟩ := reconstruction_proportional hd hA hB
    (fun x y => (hAorth x y).symm.trans (hBorth x y))
  rw [Matrix.det_smul, Fintype.card_fin] at hBdet
  have hkp : k ^ d = c ^ d := by
    rw [hcpow, eq_div_iff hAdet.ne']
    exact hBdet
  rw [(pow_left_inj₀ hk.le hc.le hd.ne').mp hkp]
