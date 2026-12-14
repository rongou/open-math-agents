import OMAStatements.S_mo_495165

open OMA.S_mo_495165
open NumberField Module
open scoped NumberField


private abbrev E := CyclotomicField 13 ℚ
private abbrev U := (ZMod 13)ˣ

private def H : Subgroup U := (powMonoidHom 6 : U →* U).ker

local instance (u : U) : Decidable (u ∈ H) :=
  inferInstanceAs (Decidable (u ^ 6 = 1))

private theorem cardH : Nat.card H = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

private def residue (u : H) : Multiplicative (ZMod 3) :=
  Multiplicative.ofAdd (if (u.1 : ZMod 13) ^ 2 = 3 then 1
    else if (u.1 : ZMod 13) ^ 2 = 9 then 2 else 0)

private def residueHom : H →* Multiplicative (ZMod 3) where
  toFun := residue
  map_one' := by decide
  map_mul' := by decide

private theorem residue_surj : Function.Surjective residueHom := by
  unfold Function.Surjective
  decide

local instance : IsCyclotomicExtension {13} ℚ E :=
  CyclotomicField.isCyclotomicExtension (n := 13) (K := ℚ)

private noncomputable abbrev e : (E ≃ₐ[ℚ] E) ≃* U :=
  IsCyclotomicExtension.Rat.galEquivZMod 13 E

private noncomputable abbrev G : Subgroup (E ≃ₐ[ℚ] E) :=
  H.map e.symm.toMonoidHom

private noncomputable abbrev F : IntermediateField ℚ E :=
  IntermediateField.fixedField G

local instance : NumberField E := IsCyclotomicExtension.numberField {13} ℚ E
local instance : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {13}) ⟨13, Set.mem_singleton _, by decide⟩
local instance : IsGalois ℚ E := IsCyclotomicExtension.isGalois {13} ℚ E

private theorem degreeF : finrank ℚ F = 2 := by
  have h := finrank_mul_finrank ℚ F E
  have hg : Nat.card G = 6 := (Nat.card_congr (e.symm.subgroupMap H).toEquiv).symm.trans cardH
  rw [IntermediateField.finrank_fixedField_eq_card, hg,
    IsCyclotomicExtension.Rat.finrank (k := 13) E] at h
  have ht : Nat.totient 13 = 12 := by decide
  omega

private theorem realF : IsTotallyReal F := by
  apply (isTotallyReal_iff_le_maximalRealSubfield (E := F.toSubfield)).2
  intro x hx
  rw [← IsCMField.complexConj_eq_self_iff]
  let c := (IsCMField.complexConj E).restrictScalars ℚ
  have hc : c ^ 2 = 1 := by
    ext x
    change IsCMField.complexConj E (IsCMField.complexConj E x) = x
    exact IsCMField.complexConj_apply_apply E x
  have he : e c ∈ H := by
    change (e c) ^ 6 = 1
    rw [← map_pow, show c ^ 6 = 1 by rw [show 6 = 2 * 3 by decide, pow_mul, hc, one_pow],
      map_one]
  have hm : c ∈ G := ⟨e c, he, e.symm_apply_apply c⟩
  exact (IntermediateField.mem_fixedField_iff G x).mp hx c hm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495165.main) := by
  intro claim
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Module (PadicInt 3) (ZMod 3) := Module.compHom (ZMod 3) PadicInt.toZMod
  letI : TopologicalSpace (ZMod 3) := ⊥
  letI : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  let i : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := i.fieldRange
  let j : E ≃ₐ[F] L := i.equivFieldRange
  letI : FiniteDimensional F L := Module.Finite.equiv j.toLinearEquiv
  letI : IsGalois F L := IsGalois.of_algEquiv j
  let a := (IntermediateField.subgroupEquivAlgEquiv G).symm.trans
    (e.symm.subgroupMap H).symm
  let b : (L ≃ₐ[F] L) →* Multiplicative (ZMod 3) :=
    residueHom.comp (j.symm.autCongr.trans a).toMonoidHom
  let q := b.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure F) L)
  let J : Ideal (RingOfIntegers F) := Ideal.span {3}
  let Jz : Ideal ℤ := Ideal.span {3}
  have hz : Jz.IsPrime := (Ideal.span_singleton_prime (by decide)).2
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))
  letI : Jz.IsMaximal := hz.isMaximal (by simp [Jz])
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := RingOfIntegers F) Jz
  letI := hOver
  have hPJ : P ∣ J := by
    apply Ideal.dvd_iff_le.mpr
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact (Ideal.mem_of_liesOver P Jz 3).mp (Ideal.mem_span_singleton_self 3)
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd J (by simp [J])
  let S := ((Finset.univ : Finset {Q // Q ∣ J}).image Subtype.val).filter Ideal.IsPrime
  letI := realF
  let D : SRamifiedData F 3 (ZMod 3) :=
    { hpodd := ⟨1, by decide⟩
      totallyReal := fun σ =>
        let h := IsTotallyReal.complexEmbedding_isReal σ
        ⟨h.embedding, fun x => (h.coe_embedding_apply x).symm⟩
      evenDegree := by rw [degreeF]; exact ⟨1, by decide⟩
      level := 1
      primeAbove := P
      primeAbove_prime := hP.isPrime
      primeAbove_above := hPJ
      S := S
      S_prime_dvd := by
        simp [S, and_comm]
        intro P hp hd
        exact ⟨hp, Ideal.dvd_iff_le.mp hd (Ideal.mem_span_singleton_self (3 : RingOfIntegers F))⟩
      S_maximal := by
        simp [S]
        exact fun _ hp hm => ⟨Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)), hp⟩
      toXS := q
      toXS_surjective := (residue_surj.comp (j.symm.autCongr.trans a).surjective).comp
        (AlgEquiv.restrictNormalHom_surjective (K₁ := L) (SeparableClosure F))
      toXS_continuous := (continuous_of_discreteTopology (f := b)).comp
        (InfiniteGalois.restrictNormalHom_continuous L)
      rho := 1
      rho_continuous := continuous_const
      det_through_XS := ⟨1, by simp⟩ }
  obtain ⟨f, hf⟩ := claim 3 D
  have hmem : (1 : ZMod 3) ∈ torsionSubmodule 3 D := by
    apply le_iSup (fun k : ℕ => LinearMap.ker
      (((3 : PadicInt 3) ^ k) • (LinearMap.id : ZMod 3 →ₗ[PadicInt 3] ZMod 3))) 1
    change (3 : PadicInt 3) ^ 1 • (1 : ZMod 3) = 0
    change PadicInt.toZMod ((3 : PadicInt 3) ^ 1) * 1 = 0
    simpa only [pow_one, map_ofNat, mul_one] using (show (3 : ZMod 3) = 0 by decide)
  haveI : Subsingleton (Additive (MonoidHom.range D.rho)) := by
    apply Subsingleton.intro
    rintro ⟨x, ⟨u, rfl⟩⟩ ⟨y, ⟨v, rfl⟩⟩
    rfl
  have heq := hf (Subsingleton.elim (f ⟨1, hmem⟩) (f 0))
  have := congrArg Subtype.val heq
  exact (by decide : (1 : ZMod 3) ≠ 0) this

