import OMAStatements.S_mo_187729

open TensorProduct

section Helpers

variable {R : Type} [CommRing R] [IsDomain R]

private lemma associated_pow_eq {π : R} (hπ : Irreducible π) {m n : ℕ}
    (h : Associated (π ^ m) (π ^ n)) : m = n := by
  rcases h with ⟨u, hu⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : π ^ m * (u : R) = π ^ m * π ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hu
    have h2 : (u : R) = π ^ (n - m) := mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) h1
    have hunit : IsUnit (π ^ (n - m)) := h2 ▸ u.isUnit
    have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
    have hπu : IsUnit π := by
      rw [← Nat.sub_add_cancel hpos, pow_succ] at hunit
      exact isUnit_of_mul_isUnit_right hunit
    exact hπ.not_isUnit hπu
  · have h1 : π ^ n * (u⁻¹ : Rˣ) = π ^ n * π ^ (m - n) := by
      have hu' : π ^ n * (u⁻¹ : Rˣ) = π ^ m := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      exact hu'
    have h2 : ((u⁻¹ : Rˣ) : R) = π ^ (m - n) := mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero) h1
    have hunit : IsUnit (π ^ (m - n)) := h2 ▸ (u⁻¹ : Rˣ).isUnit
    have hpos : 0 < m - n := Nat.sub_pos_of_lt hgt
    have hπu : IsUnit π := by
      rw [← Nat.sub_add_cancel hpos, pow_succ] at hunit
      exact isUnit_of_mul_isUnit_right hunit
    exact hπ.not_isUnit hπu

variable [IsDiscreteValuationRing R]

private noncomputable def valNat {π : R} (hπ : Irreducible π) (a : R) (ha : a ≠ 0) : ℕ :=
  Classical.choose (IsDiscreteValuationRing.associated_pow_irreducible ha hπ)

private lemma valNat_spec {π : R} (hπ : Irreducible π) {a : R} (ha : a ≠ 0) :
    Associated (π ^ valNat hπ a ha) a :=
  (Classical.choose_spec (IsDiscreteValuationRing.associated_pow_irreducible ha hπ)).symm

private lemma valNat_eq_of_associated {π : R} (hπ : Irreducible π) {a : R} (ha : a ≠ 0) {n : ℕ}
    (h : Associated (π ^ n) a) : valNat hπ a ha = n :=
  associated_pow_eq hπ ((valNat_spec hπ ha).trans h.symm)

private lemma valNat_mul {π : R} (hπ : Irreducible π) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    valNat hπ (a * b) (mul_ne_zero ha hb) = valNat hπ a ha + valNat hπ b hb := by
  apply valNat_eq_of_associated hπ (mul_ne_zero ha hb)
  rw [pow_add]
  exact (valNat_spec hπ ha).mul_mul (valNat_spec hπ hb)

private lemma valNat_one {π : R} (hπ : Irreducible π) :
    valNat hπ 1 one_ne_zero = 0 := by
  apply valNat_eq_of_associated hπ one_ne_zero
  simp

private lemma valNat_self {π : R} (hπ : Irreducible π) :
    valNat hπ π hπ.ne_zero = 1 := by
  apply valNat_eq_of_associated hπ hπ.ne_zero
  simp

private noncomputable def valInt {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) (x : Kˣ) : ℤ :=
  let a := Classical.choose (IsFractionRing.div_surjective (A := R) (x : K))
  let h1 := Classical.choose_spec (IsFractionRing.div_surjective (A := R) (x : K))
  let b := Classical.choose h1
  let h2 := Classical.choose_spec h1
  have ha : a ≠ 0 := by
    intro h0
    have hzero : algebraMap R K a = 0 := by rw [h0, map_zero]
    have hx0 : (x : K) = 0 := by rw [← h2.2]; exact div_eq_zero_iff.mpr (Or.inl hzero)
    exact x.ne_zero hx0
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero h2.1
  (valNat hπ a ha : ℤ) - (valNat hπ b hb : ℤ)

private lemma valInt_eq_sub {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) (x : Kˣ) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : algebraMap R K a / algebraMap R K b = (x : K)) :
    valInt hπ x = (valNat hπ a ha : ℤ) - (valNat hπ b hb : ℤ) := by
  unfold valInt
  set a0 := Classical.choose (IsFractionRing.div_surjective (A := R) (x : K))
  have h1 := Classical.choose_spec (IsFractionRing.div_surjective (A := R) (x : K))
  set b0 := Classical.choose h1
  have h2 := Classical.choose_spec h1
  have ha0 : a0 ≠ 0 := by
    intro h0
    have hzero : algebraMap R K a0 = 0 := by rw [h0, map_zero]
    have hx0 : (x : K) = 0 := by rw [← h2.2]; exact div_eq_zero_iff.mpr (Or.inl hzero)
    exact x.ne_zero hx0
  have hb0 : b0 ≠ 0 := nonZeroDivisors.ne_zero h2.1
  have hdiv : algebraMap R K a0 / algebraMap R K b0 = algebraMap R K a / algebraMap R K b := by
    rw [h2.2, h]
  have hbb0 : algebraMap R K b0 ≠ 0 :=
    fun hz => hb0 (IsFractionRing.injective R K (by simpa using hz))
  have hbb : algebraMap R K b ≠ 0 :=
    fun hz => hb (IsFractionRing.injective R K (by simpa using hz))
  have hmulK : algebraMap R K (a0 * b) = algebraMap R K (a * b0) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hbb0 hbb).mp hdiv
  have hmul : a0 * b = a * b0 := IsFractionRing.injective R K hmulK
  have hval := valNat_mul hπ ha0 hb
  have hval2 := valNat_mul hπ ha hb0
  have hveq : valNat hπ (a0 * b) (mul_ne_zero ha0 hb) =
      valNat hπ (a * b0) (mul_ne_zero ha hb0) := by
    congr 1
  change (valNat hπ a0 ha0 : ℤ) - (valNat hπ b0 hb0 : ℤ) =
    (valNat hπ a ha : ℤ) - (valNat hπ b hb : ℤ)
  omega

private lemma valInt_algebraMap {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) {a : R} (ha : algebraMap R K a ≠ 0) :
    valInt hπ (Units.mk0 (algebraMap R K a) ha) =
      (valNat hπ a (fun h0 => ha (by simp [h0])) : ℤ) := by
  have ha' : a ≠ 0 := fun h0 => ha (by simp [h0])
  rw [valInt_eq_sub hπ (Units.mk0 (algebraMap R K a) ha) ha' one_ne_zero (by simp)]
  rw [valNat_one hπ]
  simp

private noncomputable def valHom {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) : Additive Kˣ →+ ℤ where
  toFun x := valInt hπ (Additive.toMul x)
  map_zero' := by
    change valInt hπ 1 = 0
    rw [valInt_eq_sub hπ 1 one_ne_zero one_ne_zero (by simp)]
    simp
  map_add' x y := by
    change valInt hπ (Additive.toMul x * Additive.toMul y) =
      valInt hπ (Additive.toMul x) + valInt hπ (Additive.toMul y)
    rcases IsFractionRing.div_surjective (A := R) ((Additive.toMul x : Kˣ) : K) with ⟨a, b, hb, h1⟩
    rcases IsFractionRing.div_surjective (A := R) ((Additive.toMul y : Kˣ) : K) with ⟨c, d, hd, h2⟩
    have ha : a ≠ 0 := fun h0 => (Additive.toMul x).ne_zero (by rw [← h1, h0, map_zero, zero_div])
    have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hc : c ≠ 0 := fun h0 => (Additive.toMul y).ne_zero (by rw [← h2, h0, map_zero, zero_div])
    have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
    rw [valInt_eq_sub hπ (Additive.toMul x) ha hb' h1]
    rw [valInt_eq_sub hπ (Additive.toMul y) hc hd' h2]
    have hprod : algebraMap R K (a * c) / algebraMap R K (b * d) =
        ((Additive.toMul x * Additive.toMul y : Kˣ) : K) := by
      rw [map_mul, map_mul, mul_div_mul_comm, h1, h2, Units.val_mul]
    rw [valInt_eq_sub hπ (Additive.toMul x * Additive.toMul y)
      (mul_ne_zero ha hc) (mul_ne_zero hb' hd') hprod]
    rw [valNat_mul hπ ha hc, valNat_mul hπ hb' hd']
    push_cast
    ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_187729.main := by
  intro B _ R _ _ _ _ K _ _ _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπK : algebraMap R K π ≠ 0 :=
    fun hz => hπ.ne_zero (IsFractionRing.injective R K (by simpa using hz))
  set uπ : Kˣ := Units.mk0 (algebraMap R K π) hπK
  set M := (KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) ⧸ OMA.S_mo_187729.logRel B R K
  set C := M ⧸ LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K)
  let mkM : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ) →ₗ[R] M :=
    Submodule.mkQ (OMA.S_mo_187729.logRel B R K)
  let mkC : M →ₗ[R] C := Submodule.mkQ (LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K))
  let q : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ) →ₗ[R] C := mkC.comp mkM
  have hq_inl : ∀ ω : KaehlerDifferential B R, q (ω, 0) = 0 := by
    intro ω
    change mkC (mkM (ω, 0)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨ω, rfl⟩
  have hq_rel : ∀ (a : R) (ha : algebraMap R K a ≠ 0),
      q (0, a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha)) = 0 := by
    intro a ha
    have hmem : (KaehlerDifferential.D B R a,
        -(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) ∈
        OMA.S_mo_187729.logRel B R K :=
      Submodule.subset_span ⟨a, ha, rfl⟩
    have h0 : q (KaehlerDifferential.D B R a,
        -(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) = 0 := by
      change mkC (mkM _) = 0
      rw [show mkM (KaehlerDifferential.D B R a,
        -(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    have hsplit : (KaehlerDifferential.D B R a,
        -(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) =
        (KaehlerDifferential.D B R a, 0) -
        (0, a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha)) := by
      ext <;> simp
    rw [hsplit, map_sub, hq_inl, zero_sub, neg_eq_zero] at h0
    exact h0
  -- Forward map: C →ₗ[R] IsLocalRing.ResidueField R
  let bil : R →ₗ[ℤ] Additive Kˣ →ₗ[ℤ] IsLocalRing.ResidueField R :=
    { toFun := fun r =>
        { toFun := fun x => IsLocalRing.residue R (r * (valHom hπ x : R))
          map_add' := fun x y => by simp [map_add, mul_add]
          map_smul' := fun n x => by simp [map_zsmul, mul_left_comm] }
      map_add' := fun r₁ r₂ => by
        ext x
        simp [add_mul, map_add]
      map_smul' := fun n r => by
        ext x
        simp [mul_assoc] }
  let ψZ : R ⊗[ℤ] Additive Kˣ →ₗ[ℤ] IsLocalRing.ResidueField R := TensorProduct.lift bil
  let ψ : R ⊗[ℤ] Additive Kˣ →ₗ[R] IsLocalRing.ResidueField R :=
    { toFun := ψZ
      map_add' := ψZ.map_add
      map_smul' := fun s t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul r x =>
          change ψZ ((s * r) ⊗ₜ[ℤ] x) = s • ψZ (r ⊗ₜ[ℤ] x)
          change IsLocalRing.residue R ((s * r) * (valHom hπ x : R)) =
            s • IsLocalRing.residue R (r * (valHom hπ x : R))
          rw [mul_assoc, map_mul]
          rfl
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, map_add, h₁, h₂, smul_add] }
  let φ0 : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ) →ₗ[R] IsLocalRing.ResidueField R :=
    ψ.comp (LinearMap.snd R (KaehlerDifferential B R) (R ⊗[ℤ] Additive Kˣ))
  have hφ0_rel : OMA.S_mo_187729.logRel B R K ≤ LinearMap.ker φ0 := by
    rw [OMA.S_mo_187729.logRel, Submodule.span_le]
    rintro p ⟨a, ha, rfl⟩
    change ψ (-(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) = 0
    rw [map_neg, neg_eq_zero]
    change IsLocalRing.residue R (a * (valInt hπ (Units.mk0 (algebraMap R K a) ha) : R)) = 0
    rw [valInt_algebraMap hπ ha]
    have ha' : a ≠ 0 := fun h0 => ha (by simp [h0])
    cases hn : valNat hπ a ha' with
    | zero => simp
    | succ k =>
      have hassoc := valNat_spec hπ ha'
      rw [hn] at hassoc
      rcases hassoc with ⟨u, hu⟩
      have hmem : a ∈ IsLocalRing.maximalIdeal R := by
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
        refine ⟨π ^ k * (u : R), ?_⟩
        rw [← hu, pow_succ', mul_assoc]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (Ideal.mul_mem_right _ _ hmem)
  let φM : M →ₗ[R] IsLocalRing.ResidueField R :=
    Submodule.liftQ (OMA.S_mo_187729.logRel B R K) φ0 hφ0_rel
  have hφM_range : LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K) ≤ LinearMap.ker φM := by
    rintro _ ⟨ω, rfl⟩
    change φ0 (ω, 0) = 0
    simp [φ0]
  let Φ : C →ₗ[R] IsLocalRing.ResidueField R :=
    Submodule.liftQ (LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K)) φM hφM_range
  -- Backward map: IsLocalRing.ResidueField R →ₗ[R] C
  let back0 : R →ₗ[R] C :=
    { toFun := fun r => q (0, r ⊗ₜ[ℤ] Additive.ofMul uπ)
      map_add' := fun r₁ r₂ => by
        have hsplit : ((0, (r₁ + r₂) ⊗ₜ[ℤ] Additive.ofMul uπ) :
            KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) =
            (0, r₁ ⊗ₜ[ℤ] Additive.ofMul uπ) + (0, r₂ ⊗ₜ[ℤ] Additive.ofMul uπ) := by
          ext <;> simp [add_tmul]
        rw [hsplit, map_add]
      map_smul' := fun s r => by
        simp only [RingHom.id_apply]
        rw [← map_smul, Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', smul_eq_mul] }
  have hback0_ker : IsLocalRing.maximalIdeal R ≤ LinearMap.ker back0 := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
    change q (0, π ⊗ₜ[ℤ] Additive.ofMul uπ) = 0
    exact hq_rel π hπK
  let Ψ : IsLocalRing.ResidueField R →ₗ[R] C :=
    Submodule.liftQ (IsLocalRing.maximalIdeal R) back0 hback0_ker
  -- Verify Φ ∘ Ψ = id and Ψ ∘ Φ = id
  refine ⟨LinearEquiv.ofLinear Φ Ψ ?_ ?_⟩
  · apply Submodule.linearMap_qext (IsLocalRing.maximalIdeal R)
    ext
    change Φ (q (0, (1 : R) ⊗ₜ[ℤ] Additive.ofMul uπ)) = IsLocalRing.residue R 1
    change IsLocalRing.residue R (1 * (valInt hπ uπ : R)) = IsLocalRing.residue R 1
    rw [valInt_algebraMap hπ hπK, valNat_self hπ]
    simp
  · apply Submodule.linearMap_qext (LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K))
    apply Submodule.linearMap_qext (OMA.S_mo_187729.logRel B R K)
    apply LinearMap.ext
    rintro ⟨ω, p⟩
    have hsplit0 : (ω, p) = ((ω, 0) : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) + (0, p) := by
      ext <;> simp
    change Ψ (Φ (q (ω, p))) = q (ω, p)
    rw [hsplit0, map_add, map_add, map_add, hq_inl ω, map_zero, map_zero, zero_add, zero_add]
    clear hsplit0
    induction p using TensorProduct.induction_on with
    | zero =>
      rw [show ((0, 0) : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) = 0 from rfl,
        map_zero, map_zero, map_zero]
    | add t₁ t₂ h₁ h₂ =>
      have hsplit : (0, t₁ + t₂) = ((0, t₁) : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) + (0, t₂) := by
        ext <;> simp
      rw [hsplit, map_add, map_add, map_add, h₁, h₂]
    | tmul r x =>
      have hgen : ∀ (a : R) (ha : algebraMap R K a ≠ 0),
          q (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha)) =
          q (0, (r * (valNat hπ a (fun h0 => ha (by simp [h0])) : R)) ⊗ₜ[ℤ] Additive.ofMul uπ) := by
        intro a ha
        have ha' : a ≠ 0 := fun h0 => ha (by simp [h0])
        obtain ⟨u, hu⟩ := valNat_spec hπ ha'
        set n := valNat hπ a ha'
        have huK : algebraMap R K (u : R) ≠ 0 :=
          fun hz => u.ne_zero (IsFractionRing.injective R K (by simpa using hz))
        have hunit_zero : q (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K (u : R)) huK)) = 0 := by
          have h0 := hq_rel (u : R) huK
          have hsmul := congrArg (fun z => (r * (u⁻¹ : Rˣ)) • z) h0
          rw [smul_zero, ← map_smul] at hsmul
          have heq : (r * (u⁻¹ : Rˣ)) • ((0, (u : R) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K (u : R)) huK)) :
              KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) =
              (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K (u : R)) huK)) := by
            rw [Prod.smul_mk, smul_zero]
            congr 1
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
          rw [heq] at hsmul
          exact hsmul
        have heq_unit : Units.mk0 (algebraMap R K a) ha = uπ ^ n * Units.mk0 (algebraMap R K (u : R)) huK := by
          apply Units.ext
          simp [uπ, ← hu, map_mul, map_pow]
        rw [heq_unit, ofMul_mul, tmul_add]
        have hsplit2 : (0, r ⊗ₜ[ℤ] Additive.ofMul (uπ ^ n) +
            r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K (u : R)) huK)) =
            ((0, r ⊗ₜ[ℤ] Additive.ofMul (uπ ^ n)) : KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) +
            (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K (u : R)) huK)) := by
          ext <;> simp
        rw [hsplit2, map_add, hunit_zero, add_zero]
        rw [ofMul_pow]
        have hsmul2 : ((0, r ⊗ₜ[ℤ] (n • Additive.ofMul uπ)) :
            KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) =
            (0, (r * (n : R)) ⊗ₜ[ℤ] Additive.ofMul uπ) := by
          congr 1
          rw [← Nat.cast_smul_eq_nsmul ℤ, ← TensorProduct.smul_tmul, zsmul_eq_mul,
            Int.cast_natCast, mul_comm]
        rw [hsmul2]
      rcases IsFractionRing.div_surjective (A := R) ((Additive.toMul x : Kˣ) : K) with ⟨a, b, hb, hab⟩
      have ha' : a ≠ 0 := fun h0 => (Additive.toMul x).ne_zero (by rw [← hab, h0, map_zero, zero_div])
      have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have haK : algebraMap R K a ≠ 0 := fun hz => ha' (IsFractionRing.injective R K (by simpa using hz))
      have hbK : algebraMap R K b ≠ 0 := fun hz => hb' (IsFractionRing.injective R K (by simpa using hz))
      have hx_eq : x = Additive.ofMul (Units.mk0 (algebraMap R K a) haK) -
          Additive.ofMul (Units.mk0 (algebraMap R K b) hbK) := by
        apply Additive.toMul.injective
        apply Units.ext
        simp [← hab, div_eq_mul_inv]
      change Ψ (IsLocalRing.residue R (r * (valInt hπ (Additive.toMul x) : R))) = q (0, r ⊗ₜ[ℤ] x)
      rw [valInt_eq_sub hπ (Additive.toMul x) ha' hb' hab]
      change q (0, (r * (((valNat hπ a ha' : ℤ) - (valNat hπ b hb' : ℤ) : ℤ) : R)) ⊗ₜ[ℤ] Additive.ofMul uπ) =
        q (0, r ⊗ₜ[ℤ] x)
      rw [hx_eq, tmul_sub]
      have hsplit3 : (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) haK) -
          r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K b) hbK)) =
          ((0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) haK)) :
            KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) -
          (0, r ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K b) hbK)) := by
        ext <;> simp
      rw [hsplit3, map_sub, hgen a haK, hgen b hbK]
      rw [← map_sub]
      congr 1
      ext
      · simp
      · simp only [Prod.snd_sub, ← sub_tmul, ← mul_sub, Int.cast_sub, Int.cast_natCast]
