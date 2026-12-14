import OMAStatements.S_mo_11161

open OMA.S_mo_11161

private lemma star_mul_root {ℓ : ℕ} [NeZero ℓ] (ζ : rootsOfUnity ℓ ℂ) :
    star ((ζ : ℂˣ) : ℂ) * ((ζ : ℂˣ) : ℂ) = 1 := by
  have hnorm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.2
  have h := Complex.conj_mul' ((ζ : ℂˣ) : ℂ)
  rw [hnorm] at h
  simpa using h

private lemma monomialMat_mul {ℓ n : ℕ}
    (d₁ d₂ : Fin n → rootsOfUnity ℓ ℂ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    monomialMat d₁ σ₁ * monomialMat d₂ σ₂ =
      monomialMat (fun i => d₁ i * d₂ (σ₁ i)) (σ₂ * σ₁) := by
  ext i k
  simp only [Matrix.mul_apply, monomialMat, Subgroup.coe_mul, Units.val_mul]
  rw [Finset.sum_eq_single (σ₁ i)]
  · simp only [↓reduceIte]
    by_cases h : k = σ₂ (σ₁ i)
    · have h' : k = (σ₂ * σ₁) i := h
      rw [if_pos h, if_pos h']
    · have h' : k ≠ (σ₂ * σ₁) i := h
      rw [if_neg h, if_neg h', mul_zero]
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma monomialMat_conjTranspose {ℓ n : ℕ} [NeZero ℓ]
    (d : Fin n → rootsOfUnity ℓ ℂ) (σ : Equiv.Perm (Fin n)) :
    (monomialMat d σ).conjTranspose =
      monomialMat (fun i => (d (σ⁻¹ i))⁻¹) σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, monomialMat, Subgroup.coe_inv]
  have hinv : ∀ ζ : rootsOfUnity ℓ ℂ, star ((ζ : ℂˣ) : ℂ) = (((ζ : ℂˣ)⁻¹ : ℂˣ) : ℂ) := by
    intro ζ
    have hmul := star_mul_root ζ
    have hinv_mul : (((ζ : ℂˣ)⁻¹ : ℂˣ) : ℂ) * ((ζ : ℂˣ) : ℂ) = 1 := by
      exact_mod_cast Units.inv_mul (ζ : ℂˣ)
    exact mul_right_cancel₀ (Units.ne_zero (ζ : ℂˣ)) (hmul.trans hinv_mul.symm)
  by_cases h : j = σ⁻¹ i
  · subst h
    simp [hinv]
  · have h' : ¬ i = σ j := by
      intro hi
      exact h (by rw [hi]; exact (Equiv.symm_apply_apply σ j).symm)
    rw [if_neg h', if_neg h, star_zero]

private lemma monomialMat_one {ℓ n : ℕ} :
    monomialMat (ℓ := ℓ) (n := n) (fun _ => 1) 1 = 1 := by
  ext i j
  simp only [monomialMat, Equiv.Perm.one_apply, OneMemClass.coe_one, Units.val_one,
    Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma monomialMat_inj {ℓ n : ℕ}
    {d₁ d₂ : Fin n → rootsOfUnity ℓ ℂ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : monomialMat d₁ σ₁ = monomialMat d₂ σ₂) : d₁ = d₂ ∧ σ₁ = σ₂ := by
  have hσ : σ₁ = σ₂ := by
    refine Equiv.ext fun i => ?_
    have hi := congrFun (congrFun h i) (σ₁ i)
    simp only [monomialMat, ↓reduceIte] at hi
    by_contra hne
    rw [if_neg hne] at hi
    exact Units.ne_zero (d₁ i : ℂˣ) hi
  subst hσ
  refine ⟨?_, rfl⟩
  funext i
  have hi := congrFun (congrFun h i) (σ₁ i)
  simp only [monomialMat, ↓reduceIte] at hi
  exact Subtype.ext (Units.ext hi)

theorem OMA.solution : type_of% @OMA.S_mo_11161.main := by
  intro ℓ n _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨d, σ, rfl⟩
    constructor
    · rw [monomialMat_conjTranspose, monomialMat_mul]
      have h1 : (fun i => (d (σ⁻¹ i))⁻¹ * d (σ⁻¹ i)) = fun _ => 1 := by
        funext i; exact inv_mul_cancel _
      rw [h1, mul_inv_cancel, monomialMat_one]
    · rw [monomialMat_conjTranspose, monomialMat_mul]
      have h1 : (fun i => d i * (d (σ⁻¹ (σ i)))⁻¹) = fun _ => 1 := by
        funext i; simp
      rw [h1, inv_mul_cancel, monomialMat_one]
  · exact ⟨fun _ => 1, 1, monomialMat_one.symm⟩
  · rintro A ⟨d₁, σ₁, rfl⟩ B ⟨d₂, σ₂, rfl⟩
    exact ⟨fun i => d₁ i * d₂ (σ₁ i), σ₂ * σ₁, monomialMat_mul d₁ d₂ σ₁ σ₂⟩
  · rintro A ⟨d, σ, rfl⟩
    exact ⟨fun i => (d (σ⁻¹ i))⁻¹, σ⁻¹, monomialMat_conjTranspose d σ⟩
  · let e : (Fin n → rootsOfUnity ℓ ℂ) × Equiv.Perm (Fin n) ≃ monomialGroup ℓ n :=
      Equiv.ofBijective
        (fun p => ⟨monomialMat p.1 p.2, p.1, p.2, rfl⟩)
        ⟨fun p q hpq => by
            have := monomialMat_inj (congrArg Subtype.val hpq)
            exact Prod.ext this.1 this.2,
         fun ⟨A, d, σ, hA⟩ => ⟨(d, σ), Subtype.ext hA.symm⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun, Complex.card_rootsOfUnity ℓ,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]
