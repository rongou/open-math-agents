import OMAStatements.S_mo_311640

open OMA.S_mo_311640

namespace OMA.P_mo_311640
end OMA.P_mo_311640

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_311640.main := by
  intro E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hfc hgc hfcl hgcl hgf
  intro H₀ H₁ H₂ h0 h1 h2
  let K : Submodule ℝ F := ker g
  let R : Submodule ℝ K := (range f).comap K.subtype
  have hRc : IsClosed (R : Set K) := hfcl.preimage continuous_subtype_val
  have hgc' : IsClosed ((range g : Submodule ℝ G) : Set G) := hgcl
  have : FiniteDimensional ℝ (ker f) := h0
  have : FiniteDimensional ℝ (K ⧸ R) := h1
  have : FiniteDimensional ℝ (G ⧸ range g) := h2
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (ker f)
  obtain ⟨σ, hσ⟩ := R.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ R)
  obtain ⟨τ, hτ⟩ := (range g).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ (range g))
  have hσ' : ∀ h, R.mkQ (σ h) = h := fun h => LinearMap.congr_fun hσ h
  have hτ' : ∀ b, (range g).mkQ (τ b) = b := fun b => LinearMap.congr_fun hτ b
  have hσc : Continuous σ := LinearMap.continuous_of_finiteDimensional σ
  have hτc : Continuous τ := LinearMap.continuous_of_finiteDimensional τ
  have hpx : ∀ x : E, f (p x : E) = 0 := fun x => (p x).2
  have hpp : ∀ x : E, p (p x : E) = p x := fun x => hp (p x)
  let d₁ : E × (K ⧸ R) →ₗ[ℝ] F × ((ker f) × (G ⧸ range g)) :=
    LinearMap.prod (f.comp (LinearMap.fst ℝ E (K ⧸ R)) +
        (K.subtype.comp σ).comp (LinearMap.snd ℝ E (K ⧸ R)))
      (LinearMap.prod ((p : E →ₗ[ℝ] ker f).comp (LinearMap.fst ℝ E (K ⧸ R))) 0)
  let d₂ : F × ((ker f) × (G ⧸ range g)) →ₗ[ℝ] G :=
    g.comp (LinearMap.fst ℝ F _) +
      τ.comp ((LinearMap.snd ℝ (ker f) (G ⧸ range g)).comp (LinearMap.snd ℝ F _))
  have hd₁ : ∀ x h, d₁ (x, h) = (f x + (σ h : F), (p x, 0)) := fun x h => rfl
  have hd₂ : ∀ y a b, d₂ (y, (a, b)) = g y + τ b := fun y a b => rfl
  refine ⟨d₁, d₂, fun x => ?_, fun y => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd₁]; simp
  · show d₂ (y, (0, 0)) = g y
    rw [hd₂]; simp
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, h⟩ hxh
    rw [hd₁] at hxh
    simp only [Prod.mk_eq_zero] at hxh
    obtain ⟨h1', h2', -⟩ := hxh
    have hmem : σ h ∈ R := by
      show (σ h : F) ∈ range f
      exact ⟨-x, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h1'⟩
    have hh : h = 0 := by
      rw [← hσ' h]; exact (Submodule.Quotient.mk_eq_zero R).mpr hmem
    subst hh
    simp only [map_zero, ZeroMemClass.coe_zero, add_zero] at h1'
    have : (⟨x, h1'⟩ : ker f) = 0 := by rw [← hp ⟨x, h1'⟩]; exact h2'
    simp only [Prod.mk_eq_zero]
    exact ⟨congrArg Subtype.val this, trivial⟩
  · rintro ⟨y, a, b⟩
    rw [hd₂]
    constructor
    · intro hz
      have hb : b = 0 := by
        rw [← hτ' b]
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact ⟨-y, by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right hz)⟩
      subst hb
      simp only [map_zero, add_zero] at hz
      have hyK : y ∈ K := hz
      set h : K ⧸ R := R.mkQ ⟨y, hyK⟩ with hh
      have hdiff : σ h - ⟨y, hyK⟩ ∈ R := by
        apply (Submodule.Quotient.eq R).mp
        exact (hσ' h).trans hh
      obtain ⟨x', hx'⟩ := hdiff
      refine ⟨((a : E) - x' + (p x' : E), h), ?_⟩
      rw [hd₁]
      have ha : f (a : E) = 0 := a.2
      have hx'' : f x' = (σ h : F) - y := by
        rw [hx']; rfl
      ext
      · simp only [map_add, map_sub, ha, hpx, hx'']; abel
      · simp only [map_add, map_sub, hpp, hp, sub_add_cancel]
      · rfl
    · rintro ⟨⟨x, h⟩, hxh⟩
      rw [hd₁] at hxh
      simp only [Prod.mk.injEq] at hxh
      obtain ⟨rfl, -, rfl⟩ := hxh
      have hk : g (σ h : F) = 0 := (σ h).2
      simp [hgf, hk]
  · intro z
    have hdiff : τ ((range g).mkQ z) - z ∈ range g := by
      apply (Submodule.Quotient.eq _).mp
      exact hτ' _
    obtain ⟨y, hy⟩ := hdiff
    refine ⟨(-y, (0, (range g).mkQ z)), ?_⟩
    rw [hd₂, map_neg, hy]; abel
  · show Continuous fun z : E × (K ⧸ R) => (f z.1 + (σ z.2 : F), (p z.1, (0 : G ⧸ range g)))
    have : Continuous fun z : E × (K ⧸ R) => (σ z.2 : F) :=
      continuous_subtype_val.comp (hσc.comp continuous_snd)
    exact ((hfc.comp continuous_fst).add this).prodMk
      ((p.continuous.comp continuous_fst).prodMk continuous_const)
  · show Continuous fun z : F × ((ker f) × (G ⧸ range g)) => g z.1 + τ z.2.2
    exact (hgc.comp continuous_fst).add (hτc.comp (continuous_snd.comp continuous_snd))
