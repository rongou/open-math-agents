import OMAStatements.S_mo_478004

/-
Crux: For every natural prime p, every prime ideal P of integralClosure ℤ Qbar
lying over Ideal.span {(p : ℤ)}, every finite group H with the discrete topology
such that p does not divide Nat.card H, and every continuous surjective monoid
homomorphism f : absoluteInertia P →* H, every a b : H satisfy a * b = b * a.
-/

open scoped Pointwise
open IsLocalRing

namespace OMA.MO478004

section Local

variable {R G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Group G] [MulSemiringAction G R]

private theorem inertia_order_aux {p n : ℕ} [CharP (ResidueField R) p]
    {g : G} (hg : g ∈ (maximalIdeal R).inertia G)
    {π : R} (hπ : Irreducible π) (u : Rˣ) (hu : g • π = (u : R) * π)
    (hu1 : residue R (u : R) = 1) (hn : g ^ n = 1) (hp : ¬ p ∣ n)
    (x : R) : g • x = x := by
  by_contra h
  obtain ⟨k, d, hd⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (sub_ne_zero.mpr h) hπ
  change g • x - x = (d : R) * π ^ k at hd
  have fixed_residue (a : R) : residue R (g • a) = residue R a :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hg a)
  have expansion (j : ℕ) : ∃ c : R, g ^ j • x - x = c * π ^ k ∧
      residue R c = (j : ResidueField R) * residue R (d : R) := by
    induction j with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc, hc'⟩ := ih
      refine ⟨(g • c) * (u : R) ^ k + (d : R), ?_, ?_⟩
      · calc
          g ^ (j + 1) • x - x = g • (g ^ j • x - x) + (g • x - x) := by
            rw [pow_succ', mul_smul, smul_sub]
            abel
          _ = _ := by rw [hc, hd, smul_mul', smul_pow', hu, mul_pow]; ring
      · rw [map_add, map_mul, map_pow, hu1, one_pow, mul_one, fixed_residue, hc',
            Nat.cast_succ, add_mul, one_mul]
  obtain ⟨c, hc, hc'⟩ := expansion n
  rw [hn, one_smul, sub_self] at hc
  have hc0 : c = 0 := (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero _ hπ.ne_zero)
  have hd0 : residue R (d : R) ≠ 0 := (d.isUnit.map (residue R)).ne_zero
  rw [hc0, map_zero] at hc'
  exact hp ((CharP.cast_eq_zero_iff (ResidueField R) p n).mp
    ((mul_eq_zero.mp hc'.symm).resolve_right hd0))

private theorem exists_inertiaCharacter {p : ℕ} [CharP (ResidueField R) p] :
    ∃ χ : (maximalIdeal R).inertia G →* (ResidueField R)ˣ,
      ∀ (g : (maximalIdeal R).inertia G) (n : ℕ), (g : G) ^ n = 1 →
        (¬ p ∣ n) → χ g = 1 → ∀ x : R, (g : G) • x = x := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let I := (maximalIdeal R).inertia G
  have ex (g : I) : ∃ u : Rˣ, (g : G) • π = (u : R) * π := by
    have hirr : Irreducible ((g : G) • π) := by
      exact (MulEquiv.irreducible_iff (f := (MulSemiringAction.toRingAut G R (g : G)).toMulEquiv)).mpr hπ
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hπ hirr
    exact ⟨u, hu.symm.trans (mul_comm _ _)⟩
  let u (g : I) : Rˣ := (ex g).choose
  have hu (g : I) : (g : G) • π = (u g : R) * π := (ex g).choose_spec
  have fixed_residue (g : I) (a : R) : residue R ((g : G) • a) = residue R a :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (g.property a)
  let χ : I →* (ResidueField R)ˣ :=
    { toFun := fun g => Units.map (residue R).toMonoidHom (u g)
      map_one' := by
        apply Units.ext
        change residue R (u 1 : R) = 1
        have h := hu 1
        change (1 : G) • π = _ at h
        rw [one_smul] at h
        have eq : (1 : R) * π = (u 1 : R) * π := (one_mul π).trans h
        rw [← mul_right_cancel₀ hπ.ne_zero eq, map_one]
      map_mul' := by
        intro g h
        apply Units.ext
        change residue R (u (g * h) : R) = residue R (u g : R) * residue R (u h : R)
        have heq : (u (g * h) : R) * π = ((g : G) • (u h : R) * (u g : R)) * π := by
          rw [← hu (g * h)]
          change ((g : G) * (h : G)) • π = _
          rw [mul_smul, hu h, smul_mul', hu g, mul_assoc]
        rw [mul_right_cancel₀ hπ.ne_zero heq, map_mul, fixed_residue, mul_comm] }
  refine ⟨χ, fun g n hn hp hχ x => inertia_order_aux g.property hπ (u g) (hu g) ?_ hn hp x⟩
  exact congrArg (fun v : (ResidueField R)ˣ => (v : ResidueField R)) hχ

private theorem local_inertia_quotient_commutes [Finite G] [FaithfulSMul G R]
    {p : ℕ} (hp : p.Prime) [CharP (ResidueField R) p]
    {H : Type*} [Group H] [Finite H] (hcop : ¬ p ∣ Nat.card H)
    (f : (maximalIdeal R).inertia G →* H) (hf : Function.Surjective f) :
    ∀ a b : H, a * b = b * a := by
  classical
  obtain ⟨χ, hχ⟩ := exists_inertiaCharacter (R := R) (G := G) (p := p)
  have hpgroup : IsPGroup p χ.ker := by
    apply (isPGroup_iff_primeFactors_card_subset hp.ne_zero).mpr
    intro l hl
    obtain ⟨hlp, hld, -⟩ := Nat.mem_primeFactors.mp hl
    haveI : Fact l.Prime := ⟨hlp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' l hld
    by_cases heq : l = p
    · simpa [heq, hp.ne_zero] using hp
    have hpow : g ^ l = 1 := by simpa [hg] using pow_orderOf_eq_one g
    have hpow' : ((g : (maximalIdeal R).inertia G) : G) ^ l = 1 :=
      congrArg (fun g : χ.ker => ((g : (maximalIdeal R).inertia G) : G)) hpow
    have hg1 : ((g : (maximalIdeal R).inertia G) : G) = 1 := by
      apply eq_of_smul_eq_smul (α := R)
      intro x
      rw [one_smul]
      exact hχ g.val l hpow' (fun h => heq ((Nat.prime_dvd_prime_iff_eq hp hlp).mp h).symm)
        g.property x
    have : g = 1 := Subtype.ext (Subtype.ext hg1)
    exact (hlp.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr this))).elim
  have ker_le : χ.ker ≤ f.ker := by
    intro g hg
    obtain ⟨k, hk⟩ := hpgroup.exists_orderOf_dvd_pow ⟨g, hg⟩
    have hd : orderOf (f g) ∣ p ^ k :=
      (orderOf_map_dvd (f.comp χ.ker.subtype) ⟨g, hg⟩).trans hk
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hd
    apply orderOf_eq_one_iff.mp
    by_cases hm0 : m = 0
    · simpa [hm0] using hm
    · exact (hcop ((hm ▸ dvd_pow_self p hm0).trans (orderOf_dvd_natCard (f g)))).elim
  intro a b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  rw [← map_mul, ← map_mul]
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply ker_le
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (χ a) (χ b), mul_inv_cancel]


end Local


section Localization

variable {A G : Type*} [CommRing A] [IsDomain A] [IsDedekindDomain A]
  [Group G] [MulSemiringAction G A] [FaithfulSMul G A] [Finite G]

private theorem dedekind_inertia_quotient_commutes
    (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hpP : (p : A) ∈ P)
    (I : Subgroup G) (hI : I ≤ P.inertia G)
    {H : Type*} [Group H] [Finite H] (hcop : ¬ p ∣ Nat.card H)
    (f : I →* H) (hf : Function.Surjective f) :
    ∀ a b : H, a * b = b * a := by
  classical
  let R := Localization.AtPrime P
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP R
  have hp0 : (p : ResidueField R) = 0 := by
    rw [← map_natCast (residue R), residue_eq_zero_iff, ← map_natCast (algebraMap A R)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr hpP
  letI : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  let σ (g : I) : RingAut A := MulSemiringAction.toRingAut G A g.val
  have preserve (g : I) : P = P.comap (σ g).toRingHom := by
    ext x
    change x ∈ P ↔ (g : G) • x ∈ P
    rw [← P.add_mem_iff_left (hI g.property x)]
    congr 1
    abel
  let τ (g : I) : RingAut R := Localization.localRingEquiv P P (σ g) (preserve g)
  have τ_apply (g : I) (x : A) :
      τ g (algebraMap A R x) = algebraMap A R ((g : G) • x) :=
    Localization.localRingHom_to_map P P (σ g).toRingHom (preserve g) x
  let ρ : I →* RingAut R :=
    { toFun := τ
      map_one' := by
        apply RingEquiv.toRingHom_injective
        apply IsLocalization.ringHom_ext P.primeCompl
        apply RingHom.ext
        intro x
        change τ 1 (algebraMap A R x) = algebraMap A R x
        rw [τ_apply]
        simp only [Subgroup.coe_one, one_smul]
      map_mul' := by
        intro g h
        apply RingEquiv.toRingHom_injective
        apply IsLocalization.ringHom_ext P.primeCompl
        apply RingHom.ext
        intro x
        change τ (g * h) (algebraMap A R x) = τ g (τ h (algebraMap A R x))
        simp only [τ_apply, Subgroup.coe_mul, mul_smul] }
  letI : MulSemiringAction I R := MulSemiringAction.compHom R ρ
  haveI : FaithfulSMul I R := by
    constructor
    intro g h hgh
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := A)
    intro x
    apply FaithfulSMul.algebraMap_injective A R
    specialize hgh (algebraMap A R x)
    change τ g (algebraMap A R x) = τ h (algebraMap A R x) at hgh
    simpa only [τ_apply] using hgh
  have hinertia (g : I) : g ∈ (maximalIdeal R).inertia I := by
    have heq : (residue R).comp (τ g).toRingHom = residue R := by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply RingHom.ext
      intro x
      change residue R (τ g (algebraMap A R x)) = residue R (algebraMap A R x)
      rw [τ_apply]
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      rw [← map_sub]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr (hI g.property x)
    intro x
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (DFunLike.congr_fun heq x)
  apply local_inertia_quotient_commutes hp hcop
    (f.comp ((maximalIdeal R).inertia I).subtype)
  intro h
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨⟨g, hinertia g⟩, rfl⟩

end Localization

open OMA.S_mo_478004
open scoped Topology

private theorem absolute_inertia_quotient_commutes
    (p : ℕ) (hp : p.Prime) (P : Ideal (integralClosure ℤ Qbar)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] {H : Type*} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] (hcop : ¬ p ∣ Nat.card H)
    (f : absoluteInertia P →* H) (hc : Continuous f) (hf : Function.Surjective f) :
    ∀ a b : H, a * b = b * a := by
  classical
  let I := absoluteInertia P
  have hn : (f.ker : Set I) ∈ 𝓝 (1 : I) := by
    change f ⁻¹' ({1} : Set H) ∈ 𝓝 (1 : I)
    exact ((isOpen_discrete ({1} : Set H)).preimage hc).mem_nhds (by simp)
  obtain ⟨U, hU, hUI⟩ := (mem_nhds_subtype (I : Set (Qbar ≃ₐ[ℚ] Qbar)) (1 : I)
    (f.ker : Set I)).mp hn
  letI : Normal ℚ Qbar :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun _ => IsAlgClosed.splits _ }
  obtain ⟨E, hE, hEn, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qbar U).mp hU
  letI : Normal ℚ E := hEn
  letI : FiniteDimensional ℚ E := hE
  let A := integralClosure ℤ E
  let B := integralClosure ℤ Qbar
  let j : A →+* B := (galRestrict' ℤ A B E.val).toRingHom
  let Q := P.comap j
  letI : Q.IsPrime := Ideal.IsPrime.comap j
  have hpP : (p : B) ∈ P := by
    change (p : ℤ) ∈ P.under ℤ
    rw [← P.over_def (Ideal.span {(p : ℤ)})]
    exact Ideal.subset_span (by simp)
  have hpQ : (p : A) ∈ Q := by
    change j (p : A) ∈ P
    rwa [map_natCast]
  have hQ : Q ≠ ⊥ := by
    intro he
    have h : (p : A) = 0 := Ideal.mem_bot.mp (he ▸ hpQ)
    exact hp.ne_zero (Nat.cast_eq_zero.mp h)
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qbar) E
  let J := I.map r
  let s : I →* J := r.subgroupMap I
  have hs : Function.Surjective s := MonoidHom.subgroupMap_surjective r I
  have hker : s.ker ≤ f.ker := by
    intro g hg
    apply hUI
    apply hEU
    rw [← E.restrictNormalHom_ker]
    apply MonoidHom.mem_ker.mpr
    exact congrArg (fun x : J => x.val) (MonoidHom.mem_ker.mp hg)
  let f' : J →* H := s.liftOfSurjective hs ⟨f, hker⟩
  have hf' : Function.Surjective f' := by
    intro h
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨s g, s.liftOfRightInverse_comp_apply _ _ _ _⟩
  have hJ : J ≤ Q.inertia (E ≃ₐ[ℚ] E) := by
    rintro _ ⟨g, hg, rfl⟩ x
    change j ((r g) • x - x) ∈ P
    have heq : j ((r g) • x) = g • j x := by
      apply Subtype.ext
      change algebraMap B Qbar (galRestrict' ℤ A B E.val ((r g) • x)) =
        g (algebraMap B Qbar (galRestrict' ℤ A B E.val x))
      rw [algebraMap_galRestrict'_apply, algebraMap_galRestrict'_apply]
      exact AlgEquiv.restrictNormal_commutes g E (x : E)
    rw [map_sub, heq]
    exact hg (j x)
  haveI : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain ℤ ℚ E A
  haveI : IsGalois ℚ E := {}
  letI : IsFractionRing A E := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ E A
  have hgf : IsGaloisGroup (E ≃ₐ[ℚ] E) ℤ A :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[ℚ] E) ℤ A ℚ E
  letI : FaithfulSMul (E ≃ₐ[ℚ] E) A := hgf.faithful
  exact dedekind_inertia_quotient_commutes Q hQ hp hpQ J hJ hcop f' hf'


open Polynomial


noncomputable section

private def cubic (R : Type*) [CommRing R] : R[X] := X ^ 3 - (X + C 1)

private theorem cubic_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    (cubic R).map f = cubic T := by simp [cubic]

private theorem cubic_degree (R : Type*) [CommRing R] [IsDomain R] :
    (cubic R).natDegree = 3 := by
  rw [cubic, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_X_add_C, natDegree_X_pow]; decide

private theorem cubic_monic (R : Type*) [CommRing R] [IsDomain R] :
    (cubic R).Monic := by
  apply monic_X_pow_sub
  rw [degree_X_add_C]
  decide

private theorem cubic_eval {R : Type*} [CommRing R] (a : R) :
    (cubic R).eval a = a ^ 3 - (a + 1) := by
  rw [cubic, eval_sub, eval_add, eval_X_pow, eval_X, eval_C]

private theorem cubic_irreducible : Irreducible (cubic ℚ) := by
  rw [← cubic_map (algebraMap ℤ ℚ)]
  apply (Monic.irreducible_iff_irreducible_map_fraction_map (cubic_monic ℤ)).mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (cubic_monic ℤ)
  rw [cubic_map]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [cubic_degree]
  · intro a
    change (cubic (ZMod 2)).eval a ≠ 0
    erw [cubic_eval]
    fin_cases a <;> decide

private noncomputable def cubicField : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ ((cubic ℚ).rootSet Qbar)

private instance cubicSplits : IsSplittingField ℚ cubicField (cubic ℚ) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

private instance cubicFinite : FiniteDimensional ℚ cubicField :=
  IsSplittingField.finiteDimensional cubicField (cubic ℚ)

private instance cubicGalois : IsGalois ℚ cubicField :=
  IsGalois.of_separable_splitting_field cubic_irreducible.separable

private abbrev CubicRoots := (cubic ℚ).rootSet cubicField
private abbrev CubicInt := integralClosure ℤ cubicField

private theorem cubicRoots_card : Fintype.card CubicRoots = 3 := by
  rw [Polynomial.card_rootSet_eq_natDegree cubic_irreducible.separable (IsSplittingField.splits cubicField _),
    cubic_degree]

private theorem cubic_equation (x : CubicRoots) :
    (x : cubicField) ^ 3 - (x : cubicField) - 1 = 0 := by
  have hx := aeval_eq_zero_of_mem_rootSet x.property
  simpa [cubic, sub_sub] using hx

private def cubicInteger (x : CubicRoots) : CubicInt :=
  ⟨x, ⟨cubic ℤ, cubic_monic ℤ, by simpa [cubic, sub_sub] using cubic_equation x⟩⟩

private theorem cubicInteger_equation (x : CubicRoots) :
    cubicInteger x ^ 3 - cubicInteger x - 1 = 0 :=
  Subtype.ext (cubic_equation x)

private theorem cubicInteger_injective : Function.Injective cubicInteger :=
  fun _ _ h => Subtype.ext (congrArg (fun a : CubicInt => (a : cubicField)) h)

private theorem cubic_pair {R : Type*} [CommRing R] [IsDomain R] {x y : R}
    (hxy : x ≠ y) (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0) :
    x ^ 2 + x * y + y ^ 2 = 1 := by
  have hh : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by
    linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hxy))

private theorem cubic_collision {R T : Type*} [CommRing R] [IsDomain R] [CommRing T]
    (f : R →+* T) {x y : R} (hxy : x ≠ y)
    (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0) (heq : f x = f y) :
    (23 : T) = 0 := by
  have ha : f x ^ 3 - f x - 1 = 0 := by simpa using congrArg f hx
  have hab : f x ^ 2 + f x * f x + f x ^ 2 = 1 := by
    simpa [← heq] using congrArg f (cubic_pair hxy hx hy)
  have hc : 3 * f x ^ 2 = 1 := by linear_combination hab
  have hd : 2 * f x = -3 := by linear_combination f x * hc - 3 * ha
  linear_combination 4 * hc - 3 * (2 * f x - 3) * hd

private theorem cubic_no_triple_collision {R T : Type*} [CommRing R] [IsDomain R]
    [CommRing T] [Nontrivial T] (f : R →+* T) {x y z : R}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0) (hz : z ^ 3 - z - 1 = 0)
    (h₁ : f x = f y) (h₂ : f x = f z) : False := by
  have hxy' := cubic_pair hxy hx hy
  have hxz' := cubic_pair hxz hx hz
  have hprod : (y - z) * (x + y + z) = 0 := by
    linear_combination hxy' - hxz'
  have hsum : x + y + z = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hyz)
  have hsum' : f x + f x + f x = 0 := by
    simpa [← h₁, ← h₂] using congrArg f hsum
  have hab : f x ^ 2 + f x * f x + f x ^ 2 = 1 := by
    simpa [← h₁] using congrArg f hxy'
  have h : (1 : T) = 0 := by
    linear_combination f x * hsum' - hab
  exact one_ne_zero h


private abbrev CubicGal := cubicField ≃ₐ[ℚ] cubicField

private instance cubicNumberField : NumberField cubicField := {}

private instance cubicIntegralFinite : Module.Finite ℤ CubicInt :=
  IsIntegralClosure.finite ℤ ℚ cubicField CubicInt

private instance cubicIntegralDedekind : IsDedekindDomain CubicInt :=
  IsIntegralClosure.isDedekindDomain ℤ ℚ cubicField CubicInt

private instance cubicIntegralFraction : IsFractionRing CubicInt cubicField :=
  IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ cubicField CubicInt

private instance cubicIntegralGalois : IsGaloisGroup CubicGal ℤ CubicInt :=
  IsGaloisGroup.of_isFractionRing CubicGal ℤ CubicInt ℚ cubicField

private theorem cubic_inertia_card (p : ℕ) (hp : p.Prime) (P : Ideal CubicInt)
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (P.inertia CubicGal) = P.ramificationIdx ℤ := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := CubicGal) (Ideal.span {(p : ℤ)}) P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P CubicGal)

private noncomputable def cubicIndex : CubicRoots ≃ Fin 3 :=
  Fintype.equivFinOfCardEq cubicRoots_card

private noncomputable def cubicPerm : CubicGal →* Equiv.Perm (Fin 3) :=
  cubicIndex.permCongrHom.toMonoidHom.comp (MulAction.toPermHom CubicGal CubicRoots)

private theorem cubicPerm_apply (g : CubicGal) (i : Fin 3) :
    cubicIndex.symm (cubicPerm g i) = g • cubicIndex.symm i := by
  change cubicIndex.symm (cubicIndex ((MulAction.toPermHom CubicGal CubicRoots g)
    (cubicIndex.symm i))) = _
  exact cubicIndex.symm_apply_apply _

private theorem cubicPerm_injective : Function.Injective cubicPerm := by
  intro g h hgh
  apply AlgEquiv.ext
  change ∀ x, g.toAlgHom x = h.toAlgHom x
  suffices g.toAlgHom = h.toAlgHom by rw [this]; simp
  apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet cubicField (cubic ℚ))
  intro x hx
  have hh := congrArg (fun f : Equiv.Perm (Fin 3) => cubicIndex.symm (f (cubicIndex ⟨x, hx⟩))) hgh
  simp only [cubicPerm_apply, Equiv.symm_apply_apply] at hh
  exact congrArg (fun a : CubicRoots => (a : cubicField)) hh

private theorem cubicInteger_smul (g : CubicGal) (x : CubicRoots) :
    cubicInteger (g • x) = g • cubicInteger x := rfl

private theorem cubic_unramified : unramifiedOutside cubicField {23} := by
  intro p hp hp23
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpne : p ≠ 23 := by simpa using hp23
  intro P hP hlie
  let ρ := Ideal.Quotient.mk P
  have h23 : (23 : CubicInt ⧸ P) ≠ 0 := by
    intro h
    have hmem : (23 : ℤ) ∈ P.under ℤ := by
      change (23 : CubicInt) ∈ P
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rwa [show (23 : CubicInt) = (23 : ℕ) by rfl, map_natCast]
    rw [← P.over_def pI] at hmem
    have hd : p ∣ 23 :=
      Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hmem)
    exact hpne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have hini : P.inertia CubicGal = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    apply cubicPerm_injective
    rw [map_one]
    apply Equiv.ext
    intro i
    apply cubicIndex.symm.injective
    rw [cubicPerm_apply]
    change g • cubicIndex.symm i = cubicIndex.symm i
    by_contra h
    have heq : ρ (cubicInteger (g • cubicIndex.symm i)) = ρ (cubicInteger (cubicIndex.symm i)) := by
      rw [cubicInteger_smul]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hg _)
    exact h23 (cubic_collision ρ (cubicInteger_injective.ne h)
      (cubicInteger_equation _) (cubicInteger_equation _) heq)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← cubic_inertia_card p hp P, hini, Subgroup.card_bot]

private theorem perm3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

private theorem cubicPerm_surjective : Function.Surjective cubicPerm := by
  have hd3 : 3 ∣ Nat.card CubicGal := by
    have h := Gal.prime_degree_dvd_card cubic_irreducible (by rw [cubic_degree]; decide)
    rw [cubic_degree] at h
    rwa [Nat.card_congr (IsSplittingField.algEquiv cubicField (cubic ℚ)).autCongr.toEquiv]
  have hr : Module.finrank ℚ cubicField ≠ 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    intro heq
    rw [heq] at hd3
    norm_num at hd3
  obtain ⟨p, hp, hpRam⟩ :=
    NumberField.exists_not_isUnramifiedIn (K := cubicField) (𝒪 := CubicInt) hr
  simp only [Algebra.IsUnramifiedIn, not_forall] at hpRam
  obtain ⟨P, hP, hlo, hram⟩ := hpRam
  letI : P.IsPrime := hP
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hlo
  have hini : P.inertia CubicGal ≠ ⊥ := by
    intro heq
    apply hram
    apply Ideal.ramificationIdx_eq_one_iff.mp
    change P.ramificationIdx ℤ = 1
    exact (cubic_inertia_card p hp P).symm.trans (by rw [heq, Subgroup.card_bot])
  simp only [ne_eq, Subgroup.eq_bot_iff_forall, not_forall, Classical.not_imp] at hini
  obtain ⟨g, hg⟩ := hini
  obtain ⟨hgP, hg1⟩ := hg
  have hfin : ∀ e : Equiv.Perm (Fin 3), e ^ 2 ≠ 1 →
      (e 0 = 1 ∧ e 1 = 2) ∨ (e 0 = 2 ∧ e 2 = 1) := by decide
  let res (i : Fin 3) := Ideal.Quotient.mk P (cubicInteger (cubicIndex.symm i))
  have hres (i : Fin 3) : res (cubicPerm g i) = res i := by
    dsimp only [res]
    rw [cubicPerm_apply, cubicInteger_smul]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hgP _)
  have hsquare : (cubicPerm g) ^ 2 = 1 := by
    by_contra h
    have hc : res 0 = res 1 ∧ res 0 = res 2 := by
      rcases hfin (cubicPerm g) h with ⟨h01, h12⟩ | ⟨h02, h21⟩
      · have a := hres 0
        have b := hres 1
        rw [h01] at a
        rw [h12] at b
        exact ⟨a.symm, (b.trans a).symm⟩
      · have a := hres 0
        have b := hres 2
        rw [h02] at a
        rw [h21] at b
        exact ⟨(b.trans a).symm, a.symm⟩
    have hne (a b : Fin 3) (hab : a ≠ b) :
        cubicInteger (cubicIndex.symm a) ≠ cubicInteger (cubicIndex.symm b) :=
      (cubicInteger_injective.comp cubicIndex.symm.injective).ne hab
    exact cubic_no_triple_collision (Ideal.Quotient.mk P)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
      (cubicInteger_equation _) (cubicInteger_equation _) (cubicInteger_equation _) hc.1 hc.2
  have hg2 : g ^ 2 = 1 := cubicPerm_injective (by simpa only [map_pow, map_one] using hsquare)
  have horder : orderOf g = 2 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hg2)).resolve_left
      (fun h => hg1 (orderOf_eq_one_iff.mp h))
  have hd2 : 2 ∣ Nat.card CubicGal := horder ▸ orderOf_dvd_natCard g
  have hd6 : 6 ∣ Nat.card CubicGal :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3
  have hcard := Nat.card_le_card_of_injective cubicPerm cubicPerm_injective
  rw [perm3_card] at hcard
  have hcard' : Nat.card CubicGal = 6 :=
    le_antisymm hcard (Nat.le_of_dvd Nat.card_pos hd6)
  exact ((Nat.bijective_iff_injective_and_card cubicPerm).mpr
    ⟨cubicPerm_injective, hcard'.trans perm3_card.symm⟩).2

end


private theorem maximalUnramifiedExtension_empty :
    maximalUnramifiedExtension ∅ = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  rintro ⟨E, hfinite, _, hu⟩
  letI : FiniteDimensional ℚ E := hfinite
  letI : NumberField E := {}
  have hr : Module.finrank ℚ E = 1 := by
    by_contra h
    obtain ⟨p, hp, hram⟩ :=
      @NumberField.exists_not_isUnramifiedIn E (integralClosure ℤ E) _ _ _ _
        (integralClosure.isIntegralClosure ℤ E) h
    exact hram (hu p hp (by simp))
  exact le_of_eq (IntermediateField.finrank_eq_one_iff.mp hr)

private theorem maximalUnramifiedExtension_normal (T : Finset ℕ) :
    Normal ℚ (maximalUnramifiedExtension T) := by
  unfold maximalUnramifiedExtension
  exact IntermediateField.normal_iSup ℚ Qbar _ (h := fun i => i.property.2.1.to_normal)

private theorem restrictionKernel_empty_top (q : ℕ) : restrictionKernel ∅ q = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  unfold restrictionKernel
  apply (IntermediateField.mem_fixingSubgroup_iff _ g).mpr
  intro x hx
  have hbase : (x : Qbar) ∈ maximalUnramifiedExtension ∅ :=
    (IntermediateField.mem_restrict _ x).mp hx
  rw [maximalUnramifiedExtension_empty, IntermediateField.mem_bot] at hbase
  obtain ⟨a, ha⟩ := hbase
  have heq : x = algebraMap ℚ _ a := Subtype.ext ha.symm
  rw [heq, AlgEquiv.commutes]

private theorem cubic_le_maximal :
    cubicField ≤ maximalUnramifiedExtension {23} :=
  le_iSup_of_le ⟨cubicField, cubicFinite, cubicGalois, cubic_unramified⟩ le_rfl

private theorem kernel_has_perm_quotient [TopologicalSpace (Equiv.Perm (Fin 3))] :
    ∃ f : restrictionKernel ∅ 23 →* Equiv.Perm (Fin 3),
      Continuous f ∧ Function.Surjective f := by
  let K := maximalUnramifiedExtension (insert 23 (∅ : Finset ℕ))
  have hnK : Normal ℚ K := maximalUnramifiedExtension_normal _
  letI : Normal ℚ K := hnK
  have hle : cubicField ≤ K := cubic_le_maximal
  let E := IntermediateField.restrict hle
  let e : cubicField ≃ₐ[ℚ] E := IntermediateField.restrictAlgEquiv hle
  have hnE : Normal ℚ E := Normal.of_algEquiv e
  letI : Normal ℚ E := hnE
  letI : FiniteDimensional ℚ E := Module.Finite.equiv e.toLinearEquiv
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E
  let k := restrictionKernel ∅ 23
  let f := (cubicPerm.comp e.symm.autCongr.toMonoidHom).comp (r.comp k.subtype)
  refine ⟨f, ?_, ?_⟩
  · have h₁ : Continuous (cubicPerm.comp e.symm.autCongr.toMonoidHom) :=
      continuous_of_discreteTopology
    exact h₁.comp ((@InfiniteGalois.restrictNormalHom_continuous ℚ K _ _ _ E hnE).comp
      continuous_subtype_val)
  · have hk : Function.Surjective k.subtype := fun g =>
      ⟨⟨g, by change g ∈ restrictionKernel ∅ 23; rw [restrictionKernel_empty_top]; trivial⟩, rfl⟩
    exact cubicPerm_surjective.comp (e.symm.autCongr.surjective.comp
      ((@AlgEquiv.restrictNormalHom_surjective ℚ _ E _ _ K _ _ _ _ hnE hnK).comp hk))

end OMA.MO478004

open OMA.MO478004 OMA.S_mo_478004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478004.main) := by
  intro h
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  letI : (Ideal.span {(23 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  obtain ⟨P, hP, hlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure ℤ Qbar)
      (Ideal.span {(23 : ℤ)})
  letI : P.IsPrime := hP.isPrime
  letI : P.LiesOver (Ideal.span {(23 : ℤ)}) := hlie
  obtain ⟨e⟩ := h ∅ (by simp) 23 (by decide) (by simp) P ‹P.IsPrime› hlie
  letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  obtain ⟨f, hc, hf⟩ := kernel_has_perm_quotient
  have hcop : ¬ 23 ∣ Nat.card (Equiv.Perm (Fin 3)) := by rw [perm3_card]; decide
  have hab := absolute_inertia_quotient_commutes 23 (by decide) P hcop
    (f.comp e.symm.toMulEquiv.toMonoidHom) (hc.comp e.symm.toHomeomorph.continuous) (hf.comp e.symm.surjective)
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) hab
