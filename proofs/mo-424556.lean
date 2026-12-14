import OMAStatements.S_mo_424556
import Mathlib
open OMA.S_mo_424556
open scoped ContDiff
private lemma alg {n : ℕ} (a b : Form n) (sa : ∀ v w, a v w = a w v) (sb : ∀ v w, b v w = b w v) (pa : ∀ v ≠ 0, 0 < a v v) (pb : ∀ v ≠ 0, 0 < b v v) (orth : ∀ v w, a v w = 0 → b v w = 0) (e : E n) (he : e ≠ 0) : ∀ v w, a v w = (a e e / b e e) * b v w := by
  have diag (v : E n) : a v v = (a e e / b e e) * b v v := by
    by_cases hv : v = 0
    · simp [hv]
    let t := Real.sqrt (a v v / a e e)
    have ht : t ^ 2 * a e e = a v v := by
      rw [Real.sq_sqrt (div_nonneg (pa v hv).le (pa e he).le), div_mul_cancel₀ _ (pa e he).ne']
    have h := orth (v + t • e) (v - t • e)
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
    rw [sa e v, sb e v] at h
    have hb := h (by nlinarith)
    field_simp [(pb e he).ne']
    linear_combination -(b e e) * ht - a e e * hb
  intro v w
  have h := diag (v+w)
  simp only [map_add, ContinuousLinearMap.add_apply] at h
  rw [sa w v, sb w v] at h
  linarith [diag v, diag w]
theorem OMA.solution : type_of% @OMA.S_mo_424556.main := by
  intro n hn U V hU hV A B F G hF hG hGF hFG sF sG
  let D := fderiv ℝ F
  let e : E n := EuclideanSpace.single (0 : Fin n) 1
  have he : e ≠ 0 := by simp [e]
  have sD : ContDiffOn ℝ ∞ D U := sF.fderiv_of_isOpen hU (by simp)
  have inj (p) (hp : p ∈ U) : Function.Injective (D p) := by
    have eqd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (Filter.mem_of_superset (hU.mem_nhds hp) (fun x hx => hGF hx) : (G ∘ F) =ᶠ[nhds p] id)
    rw [fderiv_comp p ((sG.differentiableOn (by simp) _ (hF hp)).differentiableAt (hV.mem_nhds (hF hp))) ((sF.differentiableOn (by simp) _ hp).differentiableAt (hU.mem_nhds hp)), fderiv_id] at eqd
    intro x y h
    simpa using (congrArg (fun L : E n →L[ℝ] E n => L x) eqd).symm.trans (by simpa [D] using (congrArg (fderiv ℝ G (F p)) h).trans (congrArg (fun L : E n →L[ℝ] E n => L y) eqd))
  have nz (p) (hp : p ∈ U) (v : E n) (hv : v ≠ 0) : D p v ≠ 0 := fun h => hv (inj p hp (h.trans (map_zero _).symm))
  constructor
  · intro h
    refine ⟨fun p => A.g p e e / B.g (F p) (D p e) (D p e), ?_, ?_⟩
    · apply ContDiffOn.div
      · exact (A.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
      · exact (((B.smooth.comp sF hF).clm_apply (sD.clm_apply contDiffOn_const)).clm_apply (sD.clm_apply contDiffOn_const))
      · intro p hp; exact (B.pos _ (hF hp) _ (nz p hp e he)).ne'
    intro p hp
    refine ⟨div_pos (A.pos _ hp _ he) (B.pos _ (hF hp) _ (nz p hp e he)), ?_⟩
    let b : Form n := ((((B.g (F p)).comp (D p)).precompR (E n)).flip (D p))
    apply alg (A.g p) b (A.symm p hp) (fun v w => B.symm _ (hF hp) _ _) (A.pos _ hp) (fun v hv => B.pos _ (hF hp) _ (nz p hp v hv)) _ e he
    intro v w hab
    by_cases hv : v = 0
    · simp [hv]
    by_cases hw : w = 0
    · simp [hw]
    have hh := h p hp v hv w hw
    simp only [cosine, hab, zero_div, eq_comm (a := (0 : ℝ)), div_eq_zero_iff] at hh
    exact hh.resolve_right (mul_ne_zero (Real.sqrt_pos.2 (B.pos _ (hF hp) _ (nz p hp v hv))).ne' (Real.sqrt_pos.2 (B.pos _ (hF hp) _ (nz p hp w hw))).ne')
  · rintro ⟨f, sf, hf⟩ p hp v hv w hw
    obtain ⟨pos, eqn⟩ := hf p hp
    simp only [cosine, eqn, Real.sqrt_mul pos.le]
    rw [show Real.sqrt (f p) * Real.sqrt (B.g (F p) (D p v) (D p v)) * (Real.sqrt (f p) * Real.sqrt (B.g (F p) (D p w) (D p w))) = f p * (Real.sqrt (B.g (F p) (D p v) (D p v)) * Real.sqrt (B.g (F p) (D p w) (D p w))) by linear_combination (Real.sqrt (B.g (F p) (D p v) (D p v)) * Real.sqrt (B.g (F p) (D p w) (D p w))) * Real.mul_self_sqrt pos.le]
    exact mul_div_mul_left _ _ pos.ne'
