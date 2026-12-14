import OMAStatements.S_mo_387105

namespace OMA.S_mo_387105_Proof

private lemma real_ringHom_mono (f : ℝ →+* ℝ) {x y : ℝ} (h : x ≤ y) : f x ≤ f y := by
  have hsub : 0 ≤ y - x := sub_nonneg.mpr h
  have hsq : y - x = Real.sqrt (y - x) * Real.sqrt (y - x) := (Real.mul_self_sqrt hsub).symm
  have h0 : 0 ≤ f y - f x := by
    rw [← map_sub, hsq, map_mul]
    exact mul_self_nonneg (f (Real.sqrt (y - x)))
  exact sub_nonneg.mp h0

private lemma real_ringHom_eq_id (f : ℝ →+* ℝ) : f = RingHom.id ℝ := by
  ext x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hle : f (q : ℝ) ≤ f x := real_ringHom_mono f hq2.le
    rw [map_ratCast] at hle
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    have hle : f x ≤ f (q : ℝ) := real_ringHom_mono f hq1.le
    rw [map_ratCast] at hle
    linarith

private lemma aut_I_eq_pm (σ : ℂ ≃+* ℂ) : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
  have hsq : σ Complex.I * σ Complex.I = Complex.I * Complex.I := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private lemma aut_fixing_real (τ : ℂ ≃+* ℂ) (h : ∀ x : ℝ, τ x = x) :
    τ = RingEquiv.refl ℂ ∨ τ = Complex.conjAe.toRingEquiv := by
  rcases aut_I_eq_pm τ with hI | hI
  · left
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, h z.re, h z.im, hI, Complex.re_add_im]
    rfl
  · right
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, h z.re, h z.im, hI]
    change (z.re : ℂ) + (z.im : ℂ) * -Complex.I = starRingEnd ℂ z
    conv_rhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]

private lemma realImage_isAlgRealCopy (σ : ℂ ≃+* ℂ) :
    OMA.S_mo_387105.IsAlgRealCopy (OMA.S_mo_387105.realImage σ) := by
  constructor
  · let φ : ℝ →+* ℂ := σ.toRingHom.comp (algebraMap ℝ ℂ)
    have hinj : Function.Injective φ := φ.injective
    refine ⟨RingEquiv.ofBijective φ.rangeRestrict ⟨?_, ?_⟩⟩
    · intro a b hab
      exact hinj (congrArg Subtype.val hab)
    · rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
  · intro z
    let w := σ.symm z
    have hz : z = σ (w.re : ℂ) + σ (w.im : ℂ) * σ Complex.I := by
      have hw : σ w = z := σ.apply_symm_apply z
      rw [← hw]
      conv_lhs => rw [← Complex.re_add_im w]
      rw [map_add, map_mul]
    rcases aut_I_eq_pm σ with hI | hI
    · refine ⟨⟨σ (w.re : ℂ), w.re, rfl⟩, ⟨σ (w.im : ℂ), w.im, rfl⟩, ?_⟩
      simpa [hI] using hz
    · refine ⟨⟨σ (w.re : ℂ), w.re, rfl⟩, ⟨σ ((-w.im : ℝ) : ℂ), -w.im, rfl⟩, ?_⟩
      rw [hz, hI]
      simp [Complex.ofReal_neg, map_neg]

private lemma extend_real_equiv (K : Subfield ℂ) (e : ℝ ≃+* K)
    (hgen : ∀ z : ℂ, ∃ a b : K, z = (a : ℂ) + (b : ℂ) * Complex.I) :
    ∃ σ : ℂ ≃+* ℂ, OMA.S_mo_387105.realImage σ = K := by
  let f : ℂ →+* ℂ :=
    { toFun := fun z => (e z.re : ℂ) + (e z.im : ℂ) * Complex.I
      map_one' := by simp
      map_mul' := fun w z => by
        simp only [Complex.mul_re, Complex.mul_im, map_sub, map_add, map_mul,
          Subfield.coe_sub, Subfield.coe_add, Subfield.coe_mul]
        ring_nf
        rw [Complex.I_sq]
        ring
      map_zero' := by simp
      map_add' := fun w z => by
        simp only [Complex.add_re, Complex.add_im, map_add, Subfield.coe_add]
        ring }
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, b, rfl⟩ := hgen z
    refine ⟨(e.symm a : ℂ) + (e.symm b : ℂ) * Complex.I, ?_⟩
    simp [f]
  let σ : ℂ ≃+* ℂ := RingEquiv.ofBijective f ⟨f.injective, hsurj⟩
  refine ⟨σ, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change f (x : ℂ) ∈ K
    have : f (x : ℂ) = (e x : ℂ) := by simp [f]
    rw [this]
    exact (e x).2
  · intro hy
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    change f ((e.symm ⟨y, hy⟩ : ℝ) : ℂ) = y
    simp [f]

private lemma realImage_eq_iff (σ₁ σ₂ : ℂ ≃+* ℂ) :
    OMA.S_mo_387105.realImage σ₁ = OMA.S_mo_387105.realImage σ₂ ↔
      σ₂ = σ₁ ∨ σ₂ = Complex.conjAe.toRingEquiv.trans σ₁ := by
  constructor
  · intro h
    let τ : ℂ ≃+* ℂ := σ₂.trans σ₁.symm
    have hτR : ∀ x : ℝ, ∃ y : ℝ, τ (x : ℂ) = (y : ℂ) := by
      intro x
      have hx : σ₂ (x : ℂ) ∈ OMA.S_mo_387105.realImage σ₁ := by
        rw [h]
        exact ⟨x, rfl⟩
      rcases hx with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change σ₁.symm (σ₂ (x : ℂ)) = (y : ℂ)
      rw [← hy]
      exact σ₁.symm_apply_apply (y : ℂ)
    choose g hg using hτR
    let gHom : ℝ →+* ℝ :=
      { toFun := g
        map_one' := by
          apply Complex.ofReal_injective
          rw [← hg 1, Complex.ofReal_one, map_one]
        map_mul' := fun a b => by
          apply Complex.ofReal_injective
          rw [← hg (a * b), Complex.ofReal_mul, map_mul, hg a, hg b, Complex.ofReal_mul]
        map_zero' := by
          apply Complex.ofReal_injective
          rw [← hg 0, Complex.ofReal_zero, map_zero]
        map_add' := fun a b => by
          apply Complex.ofReal_injective
          rw [← hg (a + b), Complex.ofReal_add, map_add, hg a, hg b, Complex.ofReal_add] }
    have hgid : gHom = RingHom.id ℝ := real_ringHom_eq_id gHom
    have hfix : ∀ x : ℝ, τ (x : ℂ) = (x : ℂ) := by
      intro x
      rw [hg x]
      have : g x = x := congrArg (fun φ => φ x) hgid
      rw [this]
    rcases aut_fixing_real τ hfix with hτ | hτ
    · left
      ext z
      have := congrArg (fun φ => σ₁ (φ z)) hτ
      simpa [τ] using this
    · right
      ext z
      have := congrArg (fun φ => σ₁ (φ z)) hτ
      simpa [τ] using this
  · rintro (rfl | rfl)
    · rfl
    · ext y
      simp only [OMA.S_mo_387105.realImage, RingHom.mem_fieldRange, RingHom.coe_comp,
        RingEquiv.coe_toRingHom, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, by simp⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, by simp⟩

end OMA.S_mo_387105_Proof

theorem OMA.solution : type_of% @OMA.S_mo_387105.main := by
  refine ⟨?_, OMA.S_mo_387105_Proof.realImage_eq_iff, ?_⟩
  · intro K
    constructor
    · rintro ⟨⟨e⟩, hgen⟩
      exact OMA.S_mo_387105_Proof.extend_real_equiv K e hgen
    · rintro ⟨σ, rfl⟩
      exact OMA.S_mo_387105_Proof.realImage_isAlgRealCopy σ
  · intro haut K hK
    obtain ⟨⟨e⟩, hgen⟩ := hK
    obtain ⟨σ, rfl⟩ := OMA.S_mo_387105_Proof.extend_real_equiv K e hgen
    rcases haut σ with rfl | rfl
    · ext y
      simp [OMA.S_mo_387105.realImage]
    · ext y
      simp [OMA.S_mo_387105.realImage]
