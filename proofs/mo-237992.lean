import OMAStatements.S_mo_237992
import Mathlib
open OMA.S_mo_237992 Filter Topology
private noncomputable def rot (t : ℝ) (p : P) : P := (⟨p.1.re, Real.cos t*p.1.im - Real.sin t*p.2.im⟩, ⟨p.2.re, Real.sin t*p.1.im + Real.cos t*p.2.im⟩)
private lemma compRot (t : ℝ) (p : P) : rot (-t) (rot t p) = p := by
  rcases p with ⟨x,y⟩
  apply Prod.ext <;> apply Complex.ext <;> simp [rot] <;> first | linear_combination x.im * Real.sin_sq_add_cos_sq t | linear_combination y.im * Real.sin_sq_add_cos_sq t
theorem OMA.solution : type_of% @OMA.S_mo_237992.main := by
  constructor
  · intro r hr
    refine ⟨fun t => rot (t*Real.pi), ?_, ?_, ?_, ?_⟩
    · unfold Function.uncurry rot
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    · funext p; ext <;> simp [rot]
    · intro t
      constructor
      · apply Function.bijective_iff_has_inverse.mpr
        exact ⟨rot (-(t*Real.pi)), compRot _, fun p => by simpa using compRot (-(t*Real.pi)) p⟩
      · intro p
        change _ + _ = _ ↔ _ + _ = _
        convert Iff.rfl using 2
        simp [rot, Complex.normSq_apply]
        nlinarith [congrArg (· * p.1.im^2) (Real.sin_sq_add_cos_sq (t*Real.pi)), congrArg (· * p.2.im^2) (Real.sin_sq_add_cos_sq (t*Real.pi))]
    · intro p
      have e : rot (1*Real.pi) p = (star p.1, star p.2) := by
        ext <;> simp [rot, Complex.ext_iff]
      change f (star a) (rot (1 * Real.pi) p) = 0 ↔ f a p = 0
      rw [e]
      simpa [f] using (star_eq_zero : star (f a p) = 0 ↔ _)
  · intro ⟨F,G,hF,hG,hA,hB,hGF,_,hmap⟩
    let D := fderiv ℂ F 0
    have hd : HasFDerivAt F D 0 := hA.differentiableAt.hasFDerivAt
    have hi : Function.Injective D := by
      have hg : HasFDerivAt G (fderiv ℂ G 0) (F 0) := by rw [hF]; exact hB.differentiableAt.hasFDerivAt
      have hh := (hg.comp 0 hd).congr_of_eventuallyEq (show id =ᶠ[𝓝 0] G ∘ F from hGF.mono fun _ h => h.symm)
      have eq := hh.unique (hasFDerivAt_id (𝕜 := ℂ) (0:P))
      intro x y h
      have hx := DFunLike.congr_fun eq x
      have hy := DFunLike.congr_fun eq y
      simpa using hx.symm.trans ((congrArg (fderiv ℂ G 0) h).trans hy)
    have tangent (v : P) (hv : f a v = 0) : f (star a) (D v) = 0 := by
      have line : HasDerivAt (fun z : ℂ => z • v) v 0 := by simpa using (hasDerivAt_id (0:ℂ)).smul_const v
      have hd' : HasFDerivAt F D ((fun z : ℂ => z • v) 0) := by simpa using hd
      have hl := hd'.comp_hasDerivAt 0 line
      have lim := hl.tendsto_slope_zero
      have closed : IsClosed {p : P | f (star a) p = 0} := isClosed_eq (by unfold f; fun_prop) continuous_const
      apply closed.mem_of_tendsto lim
      have tt : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by simpa using line.continuousAt.tendsto
      have ev := tt.eventually hmap
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with z hz
      simp [slope, hF, f, mul_eq_zero, sub_eq_zero] at hv hz ⊢
      by_cases hz0 : z = 0
      · simp [hz0]
      simp only [hz0, false_or, or_false] at hz ⊢
      have hh := hz.mp (by rcases hv with ((h|h)|h)|h <;> simp [h, mul_left_comm])
      rcases hh with ((h|h)|h)|h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · right; rw [h]; ring
    let x := D (1,0); let y := D (0,1)
    have combo (k : ℂ) : D (1,k) = x + k • y := by rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    have hx := tangent (1,0) (by simp [f]); have hy := tangent (0,1) (by simp [f]); have hu := tangent (1,1) (by simp [f]); have hv := tangent (1,a) (by simp [f])
    rw [combo, one_smul] at hu; rw [combo] at hv
    change f _ x = 0 at hx; change f _ y = 0 at hy
    have det : x.1*y.2-x.2*y.1 ≠ 0 := by
      intro he
      have aux (i j : ℂ) (h : i • x + j • y = 0) : i = 0 ∧ j = 0 := by
        change i • D _ + j • D _ = 0 at h
        rw [← map_smul, ← map_smul, ← map_add, ← map_zero D] at h
        simpa [Prod.ext_iff] using hi h
      have h1 := aux y.1 (-x.1) (by apply Prod.ext <;> simp <;> first | linear_combination -he | ring)
      have h2 := aux y.2 (-x.2) (by apply Prod.ext <;> simp <;> first | linear_combination he | ring)
      have hh : x = 0 := Prod.ext (neg_eq_zero.mp h1.2) (neg_eq_zero.mp h2.2)
      exact one_ne_zero (aux 1 0 (by simp [hh])).1
    simp only [f, mul_eq_zero, sub_eq_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, star_add, star_mul, Complex.star_def, Complex.conj_I, map_ofNat] at hx hy hu hv
    grind +ring -linarith [Complex.I_mul_I]
