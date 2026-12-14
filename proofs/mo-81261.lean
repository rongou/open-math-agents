import OMAStatements.S_mo_81261

open MvPolynomial

namespace OMA.S_mo_81261_Proof

abbrev R := MvPolynomial (Fin 2) ℂ
noncomputable abbrev I : Ideal R := Ideal.span ({X (0 : Fin 2) * X (1 : Fin 2)} : Set R)
abbrev A := OMA.S_mo_81261.NodalRing

noncomputable def mkA : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I

noncomputable def xA : A := mkA (X 0)
noncomputable def yA : A := mkA (X 1)

lemma xA_mul_yA : xA * yA = 0 := by
  change Ideal.Quotient.mk I (X 0) * Ideal.Quotient.mk I (X 1) = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The evaluation character at (0, 0). -/
noncomputable def eval0 : R →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℂ))

lemma eval0_ker : I ≤ RingHom.ker eval0.toRingHom := by
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst hp
  simp [eval0]

noncomputable def χ : A →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I eval0 (fun a ha => eval0_ker ha)

lemma χ_mkA (p : R) : χ (mkA p) = eval0 p := rfl

lemma χ_xA : χ xA = 0 := by
  simp [xA, χ_mkA, eval0]

lemma χ_yA : χ yA = 0 := by
  simp [yA, χ_mkA, eval0]

/-- The pointwise derivation sending `p(x, y) ↦ (∂p/∂x)(0, 0)`. -/
noncomputable def δR : R →ₗ[ℂ] ℂ :=
  eval0.toLinearMap.comp (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap

lemma δR_mul (p q : R) : δR (p * q) = δR p * eval0 q + eval0 p * δR q := by
  simp [δR, Derivation.leibniz, map_add, map_mul]
  ring

lemma δR_ker (p : R) (hp : p ∈ I) : δR p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  rw [δR_mul]
  have h1 : eval0 (X (0 : Fin 2) * X (1 : Fin 2)) = 0 := by simp [eval0]
  have h2 : δR (X (0 : Fin 2) * X (1 : Fin 2)) = 0 := by
    rw [δR_mul]
    simp [eval0]
  rw [h1, h2]
  ring

noncomputable def δ : A →ₗ[ℂ] ℂ :=
  Submodule.liftQ (I.restrictScalars ℂ) δR (fun p hp => δR_ker p hp)

lemma δ_mkA (p : R) : δ (mkA p) = δR p := rfl

lemma δ_xA : δ xA = 1 := by
  simp [xA, δ_mkA, δR, eval0]

lemma δ_mul (a b : A) : δ (a * b) = δ a * χ b + χ a * δ b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  change δ (mkA (p * q)) = δ (mkA p) * χ (mkA q) + χ (mkA p) * δ (mkA q)
  rw [δ_mkA, δ_mkA, δ_mkA, χ_mkA, χ_mkA, δR_mul]

/-- The algebra homomorphism `A → ℂ[t]` sending `x ↦ 0, y ↦ t`. -/
noncomputable def toPolyY : R →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial ℂ) else Polynomial.X)

lemma toPolyY_ker : I ≤ RingHom.ker toPolyY.toRingHom := by
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst hp
  simp [toPolyY]

noncomputable def φY : A →ₐ[ℂ] Polynomial ℂ :=
  Ideal.Quotient.liftₐ I toPolyY (fun a ha => toPolyY_ker ha)

lemma φY_xA : φY xA = 0 := by
  change toPolyY (X 0) = 0
  simp [toPolyY]

lemma φY_yA : φY yA = Polynomial.X := by
  change toPolyY (X 1) = Polynomial.X
  simp [toPolyY]

lemma eval_zero_φY (a : A) : Polynomial.eval 0 (φY a) = χ a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Polynomial.eval 0 (toPolyY p) = eval0 p
  induction p using MvPolynomial.induction_on with
  | C c => simp [toPolyY, eval0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [toPolyY, eval0, map_mul, hp]

/-- Key lemma: if `a * yA = b * xA` in `A`, then `χ a = 0`. -/
lemma χ_eq_zero_of_mul_yA_eq_mul_xA {a b : A} (h : a * yA = b * xA) : χ a = 0 := by
  have h1 := congrArg φY h
  simp only [map_mul, φY_yA, φY_xA, mul_zero] at h1
  have h2 : φY a = 0 := by
    rcases mul_eq_zero.mp h1 with ha | hx
    · exact ha
    · exact absurd hx Polynomial.X_ne_zero
  rw [← eval_zero_φY, h2, Polynomial.eval_zero]

end OMA.S_mo_81261_Proof

theorem OMA.solution : type_of% @OMA.S_mo_81261.main := by
  refine ⟨OMA.S_mo_81261_Proof.χ, OMA.S_mo_81261_Proof.δ, OMA.S_mo_81261_Proof.δ_mul, ?_⟩
  intro f hf D χ_loc hχ_loc hD
  let ι := algebraMap OMA.S_mo_81261.NodalRing (Localization.Away f)
  have hxy : ι OMA.S_mo_81261_Proof.xA * ι OMA.S_mo_81261_Proof.yA = 0 := by
    rw [← map_mul, OMA.S_mo_81261_Proof.xA_mul_yA, map_zero]
  have hleib : D (ι OMA.S_mo_81261_Proof.xA) * ι OMA.S_mo_81261_Proof.yA +
      ι OMA.S_mo_81261_Proof.xA * D (ι OMA.S_mo_81261_Proof.yA) = 0 := by
    have := congrArg D hxy
    rw [Derivation.leibniz, map_zero, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) (D (ι OMA.S_mo_81261_Proof.xA))
  obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f) (D (ι OMA.S_mo_81261_Proof.yA))
  -- Multiply `hleib` by `ι (f^n * f^m)`
  have hmul : ι (a * f ^ m * OMA.S_mo_81261_Proof.yA + b * f ^ n * OMA.S_mo_81261_Proof.xA) = 0 := by
    simp only [map_add, map_mul]
    have ha' : D (ι OMA.S_mo_81261_Proof.xA) * ι (f ^ n) = ι a := ha
    have hb' : D (ι OMA.S_mo_81261_Proof.yA) * ι (f ^ m) = ι b := hb
    calc
      ι a * ι (f ^ m) * ι OMA.S_mo_81261_Proof.yA + ι b * ι (f ^ n) * ι OMA.S_mo_81261_Proof.xA
        = (D (ι OMA.S_mo_81261_Proof.xA) * ι OMA.S_mo_81261_Proof.yA +
            ι OMA.S_mo_81261_Proof.xA * D (ι OMA.S_mo_81261_Proof.yA)) * (ι (f ^ n) * ι (f ^ m)) := by
          rw [← ha', ← hb']
          ring
      _ = 0 := by rw [hleib, zero_mul]
  rw [← map_zero ι] at hmul
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) (Localization.Away f)).mp hmul
  simp only [mul_zero, mul_add] at hk
  have hrel : (f ^ k * (a * f ^ m)) * OMA.S_mo_81261_Proof.yA =
      (-(f ^ k * (b * f ^ n))) * OMA.S_mo_81261_Proof.xA := by
    linear_combination hk
  have hχ0 : OMA.S_mo_81261_Proof.χ (f ^ k * (a * f ^ m)) = 0 :=
    OMA.S_mo_81261_Proof.χ_eq_zero_of_mul_yA_eq_mul_xA hrel
  simp only [map_mul, map_pow] at hχ0
  have hχa : OMA.S_mo_81261_Proof.χ a = 0 := by
    rcases mul_eq_zero.mp hχ0 with hfk | ham
    · exact absurd hfk (pow_ne_zero k hf)
    · rcases mul_eq_zero.mp ham with ha0 | hfm
      · exact ha0
      · exact absurd hfm (pow_ne_zero m hf)
  have hval := congrArg χ_loc ha
  simp only [map_mul, hχ_loc, map_pow, hχa] at hval
  rw [hD OMA.S_mo_81261_Proof.xA, OMA.S_mo_81261_Proof.δ_xA, one_mul] at hval
  exact pow_ne_zero n hf hval
