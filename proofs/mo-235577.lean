import OMAStatements.S_mo_235577
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_235577

section DVR

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem ass_finite (M : Type) [AddCommGroup M] [Module R M] :
    (associatedPrimes R M).Finite := by
  apply Set.Finite.subset (Set.toFinite ({⊥, IsLocalRing.maximalIdeal R} : Set (Ideal R)))
  intro p hp
  have hpr : p.IsPrime := (show IsAssociatedPrime p M from hp).isPrime
  by_cases h : p = ⊥
  · simp [h]
  · right
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal h)

theorem ev_inj (M : Type) [AddCommGroup M] [Module R M]
    (φ : IsLocalRing.ResidueField R →ₗ[R] M) (h : φ 1 = 0) : φ = 0 := by
  ext y
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  have : IsLocalRing.residue R r = r • (1 : IsLocalRing.ResidueField R) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [this, map_smul, h, smul_zero]; rfl

/-- evaluation at 1 -/
noncomputable def ev (M : Type) [AddCommGroup M] [Module R M] :
    (IsLocalRing.ResidueField R →ₗ[R] M) →ₗ[R] M :=
  LinearMap.applyₗ (1 : IsLocalRing.ResidueField R)

theorem ev_injective (M : Type) [AddCommGroup M] [Module R M] :
    Function.Injective (ev (R := R) M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ h
  exact ev_inj M φ h

theorem hom_finite (M : Type) [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M) :=
  Module.Finite.of_injective (ev M) (ev_injective M)

theorem pow_dvd_of_mem {t s : R} (ht : t ≠ 0) (hs : s ∈ IsLocalRing.maximalIdeal R)
    (hs0 : s ≠ 0) : ∃ a : ℕ, t ∣ s ^ a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hϖ
  obtain ⟨b, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  have hb : b ≠ 0 := by
    rintro rfl
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs (by simp)
  refine ⟨a, ?_⟩
  rw [mul_pow, ← pow_mul]
  refine (Units.mul_left_dvd).2 (Dvd.dvd.mul_left (pow_dvd_pow ϖ ?_) _)
  nlinarith [Nat.one_le_iff_ne_zero.mpr hb]

theorem not_unit_of_mem {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit r := by
  rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr

/-- the class for R -/
def S1 (R : Type) [CommRing R] : Set (RMod R) :=
  {M | Nonempty (M.carrier ≃ₗ[R] R) ∨
    (Module.Finite R M.carrier ∧ ∃ t : R, t ≠ 0 ∧ ∀ x : M.carrier, t • x = 0)}

theorem krull_univ : Order.krullDim (Module.support R R) = 1 := by
  have hnf : ¬ IsField R := IsDiscreteValuationRing.not_isField R
  rw [Module.support_of_noZeroSMulDivisors,
    Order.krullDim_eq_of_orderIso (OrderIso.Set.univ (α := PrimeSpectrum R))]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one R hnf

theorem krull_tors (Q : Type) [AddCommGroup Q] [Module R Q] [Nontrivial Q] (t : R)
    (ht : t ≠ 0) (hQ : ∀ x : Q, t • x = 0) : Order.krullDim (Module.support R Q) = 0 := by
  have hne : (Module.support R Q).Nonempty := Module.nonempty_support_of_nontrivial
  have hsub : ∀ p ∈ Module.support R Q, p = IsLocalRing.closedPoint R := by
    intro p hp
    have h1 := Module.annihilator_le_of_mem_support hp
    have htmem : t ∈ Module.annihilator R Q := Module.mem_annihilator.2 hQ
    have hpne : p.asIdeal ≠ ⊥ := by
      intro h; apply ht
      have := h1 htmem
      rw [h] at this
      simpa using this
    ext1
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hpne)
  haveI : Nonempty (Module.support R Q) := hne.to_subtype
  haveI : Subsingleton (Module.support R Q) := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact Subtype.ext ((hsub a ha).trans (hsub b hb).symm)
  exact Order.krullDim_eq_zero

theorem S1_class : WeaklyFiniteClass R (S1 R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro M (he | ⟨hf, -⟩)
    · obtain ⟨e⟩ := he
      haveI : IsNoetherian R M.carrier := isNoetherian_of_linearEquiv e.symm
      exact hom_finite _
    · haveI : IsNoetherian R M.carrier := inferInstance
      exact hom_finite _
  · rintro M (he | ⟨hf, t, ht, htx⟩) hnt r hr hreg
    · obtain ⟨e⟩ := he
      intro rM
      have hr0 : r ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
        exact hx (hreg x (zero_smul _ _))
      have hkill : ∀ q : M.carrier ⧸ rM, r • q = 0 := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, rfl⟩
      have hlt : rM < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have : e.symm 1 ∈ rM := htop ▸ Submodule.mem_top
        obtain ⟨y, hy⟩ := this
        have h2 : e (r • y) = 1 := by
          change e ((LinearMap.lsmul R M.carrier r) y) = 1
          rw [hy]; simp
        rw [map_smul, smul_eq_mul] at h2
        exact not_unit_of_mem hr (IsUnit.of_mul_eq_one _ h2)
      haveI : Nontrivial (M.carrier ⧸ rM) := Submodule.Quotient.nontrivial_iff.2 hlt.ne
      haveI : Module.Finite R M.carrier := Module.Finite.equiv e.symm
      refine ⟨Or.inr ⟨inferInstance, r, hr0, hkill⟩, inferInstance, ?_⟩
      unfold krullDimMod
      rw [krull_tors _ r hr0 hkill, e.support_eq, krull_univ]
      rfl
    · exfalso
      have hr0 : r ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
        exact hx (hreg x (zero_smul _ _))
      obtain ⟨a, c, hc⟩ := pow_dvd_of_mem ht hr hr0
      obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
      have hpow : ∀ n : ℕ, ∀ y : M.carrier, r ^ n • y = 0 → y = 0 := by
        intro n
        induction n with
        | zero => intro y hy; simpa using hy
        | succ n ih =>
          intro y hy
          rw [pow_succ, mul_smul] at hy
          exact hreg y (ih _ hy)
      apply hx
      apply hpow a
      rw [hc, mul_comm, mul_smul, htx, smul_zero]
  · intro M _
    exact ass_finite _
  · rintro M (he | ⟨hf, t, ht, htx⟩)
    · obtain ⟨e⟩ := he
      left
      have hbot : mTorsion R M.carrier = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨n, hn⟩
        obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
        have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hϖ.not_isUnit
        have h0 := hn (ϖ ^ n) (Ideal.pow_mem_pow hϖm n)
        have h1 : e (ϖ ^ n • x) = 0 := by rw [h0, map_zero]
        rw [map_smul, smul_eq_mul, mul_eq_zero] at h1
        rcases h1 with h1 | h1
        · exact absurd (pow_eq_zero_iff'.1 h1).1 hϖ.ne_zero
        · rw [Submodule.mem_bot]
          exact e.injective (by rw [h1, map_zero])
      exact ⟨(Submodule.quotEquivOfEqBot _ hbot).trans e⟩
    · right
      refine ⟨inferInstance, t, ht, ?_⟩
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, htx, Submodule.Quotient.mk_zero]

theorem R_mem : RMod.mk R ∈ WeaklyFinite R :=
  ⟨S1 R, S1_class, Or.inl ⟨LinearEquiv.refl R R⟩⟩


variable (R) in
/-- the image of R in its fraction field -/
noncomputable abbrev NN : Submodule R (FractionRing R) := LinearMap.range (Algebra.linearMap R (FractionRing R))

theorem K_not_mem : RMod.mk (FractionRing R) ∉ WeaklyFinite R := by
  rintro ⟨S, hS, hK⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hϖ.not_isUnit
  have hϖ0 : algebraMap R (FractionRing R) ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  have hreg : ∀ x : (RMod.mk (FractionRing R) : RMod R).carrier, ϖ • x = 0 → x = 0 := by
    intro x hx
    change ϖ • (x : FractionRing R) = 0 at hx
    rw [Algebra.smul_def, mul_eq_zero] at hx
    exact hx.resolve_left hϖ0
  obtain ⟨-, hnt, -⟩ := hS.2.1 _ hK (inferInstanceAs (Nontrivial (FractionRing R))) ϖ hϖm hreg
  obtain ⟨q, hq⟩ := exists_ne (0 : (RMod.mk (FractionRing R) : RMod R).carrier ⧸
    LinearMap.range (LinearMap.lsmul R (RMod.mk (FractionRing R) : RMod R).carrier ϖ))
  apply hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨(algebraMap R (FractionRing R) ϖ)⁻¹ * (x : FractionRing R), ?_⟩
  change ϖ • ((algebraMap R (FractionRing R) ϖ)⁻¹ * (x : FractionRing R)) = x
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul]

/-- class for K/R -/
def S2 (R : Type) [CommRing R] [IsDomain R] : Set (RMod R) :=
  {M | Subsingleton M.carrier ∨ M = RMod.mk (FractionRing R ⧸ NN R)}

theorem quot_mk_nonmem {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (hr0 : r ≠ 0) :
    Submodule.Quotient.mk (p := NN R) (algebraMap R (FractionRing R) r)⁻¹ ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  rintro ⟨c, hc⟩
  have h0 : algebraMap R (FractionRing R) r ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr0)
  change algebraMap R (FractionRing R) c = _ at hc
  have : algebraMap R (FractionRing R) (c * r) = algebraMap R (FractionRing R) 1 := by
    rw [map_mul, hc, inv_mul_cancel₀ h0, map_one]
  have := IsFractionRing.injective R (FractionRing R) this
  exact not_unit_of_mem hr (isUnit_iff_exists_inv'.2 ⟨c, this⟩)

theorem S2_class : WeaklyFiniteClass R (S2 R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro M (hs | rfl)
    · haveI := hs
      haveI : Subsingleton (IsLocalRing.ResidueField R →ₗ[R] M.carrier) :=
        ⟨fun a b => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
      exact Module.Finite.of_injective (0 : (IsLocalRing.ResidueField R →ₗ[R] M.carrier) →ₗ[R] R)
        (fun a b _ => Subsingleton.elim a b)
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      set w : FractionRing R ⧸ NN R :=
        Submodule.Quotient.mk (algebraMap R (FractionRing R) ϖ)⁻¹
      have hrange : ∀ φ : IsLocalRing.ResidueField R →ₗ[R] (FractionRing R ⧸ NN R),
          ev _ φ ∈ Submodule.span R {w} := by
        intro φ
        have hϖ1 : ϖ • (1 : IsLocalRing.ResidueField R) = 0 := by
          rw [Algebra.smul_def, mul_one]
          change IsLocalRing.residue R ϖ = 0
          rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact hϖ.not_isUnit
        have hk : ϖ • φ 1 = 0 := by rw [← map_smul, hϖ1, map_zero]
        change φ 1 ∈ _
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (φ 1)
        rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hk
        obtain ⟨c, hc⟩ := hk
        change algebraMap R (FractionRing R) c = ϖ • z at hc
        rw [← hz, Submodule.mem_span_singleton]
        refine ⟨c, ?_⟩
        have h0 : algebraMap R (FractionRing R) ϖ ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        rw [Algebra.smul_def, hc, Algebra.smul_def, mul_comm, ← mul_assoc, inv_mul_cancel₀ h0,
          one_mul]
      haveI : IsNoetherian R (Submodule.span R {w}) :=
        isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton w)
      exact Module.Finite.of_injective ((ev _).codRestrict _ hrange)
        (fun a b h => ev_injective _ (congrArg Subtype.val h))
  · rintro M (hs | rfl) hnt r hr hreg
    · exact absurd hs (not_subsingleton _)
    · exfalso
      have hr0 : r ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx⟩ := exists_ne (0 : FractionRing R ⧸ NN R)
        exact hx (hreg x (zero_smul _ _))
      apply quot_mk_nonmem hr hr0
      apply hreg
      change r • Submodule.Quotient.mk (p := NN R) (algebraMap R (FractionRing R) r)⁻¹ = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨1, ?_⟩
      have h0 : algebraMap R (FractionRing R) r ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr0)
      change algebraMap R (FractionRing R) 1 = r • (algebraMap R (FractionRing R) r)⁻¹
      rw [Algebra.smul_def, mul_inv_cancel₀ h0, map_one]
  · intro M _
    exact ass_finite _
  · rintro M (hs | rfl)
    · left
      haveI := hs
      constructor
      intro a b
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [Subsingleton.elim x y]
    · left
      constructor
      intro a b
      suffices h : ∀ q : (FractionRing R ⧸ NN R) ⧸ mTorsion R (FractionRing R ⧸ NN R), q = 0 by
        rw [h a, h b]
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨n, fun c hc => ?_⟩
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
      obtain ⟨e, rfl⟩ := hc
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨(↑u⁻¹ : R) * e * a, ?_⟩
      have h0 : algebraMap R (FractionRing R) b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      change algebraMap R (FractionRing R) _ = (ϖ ^ n * e) • (algebraMap R _ a / algebraMap R _ b)
      have hb' : ϖ ^ n = ↑u⁻¹ * b := by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [Algebra.smul_def, hb']
      field_simp
      change algebraMap R (FractionRing R) ((↑u⁻¹ * e) * a) * _ = _
      simp only [map_mul]
      ring

theorem KR_mem : RMod.mk (FractionRing R ⧸ NN R) ∈ WeaklyFinite R :=
  ⟨S2 R, S2_class, Or.inr rfl⟩

theorem not_serre : ¬ IsSerreSubcategory R (WeaklyFinite R) := by
  intro h
  have := (h (RMod.mk R) (RMod.mk (FractionRing R)) (RMod.mk (FractionRing R ⧸ NN R))
    (Algebra.linearMap R (FractionRing R)) (NN R).mkQ (IsFractionRing.injective R _)
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)).2 ⟨R_mem, KR_mem⟩
  exact K_not_mem this

end DVR

end OMA.S_mo_235577

theorem OMA.solution : type_of% @OMA.S_mo_235577.main :=
  ⟨PowerSeries ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.S_mo_235577.not_serre⟩
