import OMAStatements.S_mo_449226
import Mathlib

-- Problem: mo-449226
-- Upstream: https://mathoverflow.net/questions/449226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449226

open OMA.S_mo_449226
open IsLocalRing

theorem witt (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    (Ideal.span {(p : WittVector p k)} =
        RingHom.ker (WittVector.constantCoeff (p := p) (R := k))) ↔
      (∀ y : k, ∃ x : k, x ^ p = y) := by
  classical
  constructor
  · intro h y
    let w := WittVector.mk p (fun n => if n = 1 then y else 0)
    have hw : w ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := k)) := by
      change w.coeff 0 = 0
      simp [w, WittVector.coeff_mk]
    rw [← h, Ideal.mem_span_singleton] at hw
    obtain ⟨z,hz⟩ := hw
    refine ⟨z.coeff 0, ?_⟩
    have e := congrArg (fun v : WittVector p k => v.coeff 1) hz
    rw [mul_comm, WittVector.mul_charP_coeff_succ] at e
    simpa [w, WittVector.coeff_mk] using e.symm
  · intro h
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      change (p : WittVector p k).coeff 0 = 0
      simpa only [one_mul] using WittVector.mul_charP_coeff_zero (1 : WittVector p k)
    · intro w hw
      change w.coeff 0 = 0 at hw
      rw [Ideal.mem_span_singleton]
      choose a ha using h
      refine ⟨WittVector.mk p (fun n => a (w.coeff (n+1))), ?_⟩
      ext n
      cases n with
      | zero => rw [mul_comm, WittVector.mul_charP_coeff_zero, hw]
      | succ n => rw [mul_comm, WittVector.mul_charP_coeff_succ, WittVector.coeff_mk, ha]

theorem prime_span (p : ℕ) [Fact p.Prime] (I : Type*) :
    primeIdealP p I = Ideal.span {(p : MvPolynomial I ℤ)} := by
  rw [primeIdealP, MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span]
  simp

theorem loc_max (p : ℕ) [Fact p.Prime] (I : Type*) :
    maximalIdeal (localizedPoly p I) = Ideal.span {(p : localizedPoly p I)} := by
  let f := algebraMap (MvPolynomial I ℤ) (localizedPoly p I)
  calc
    _ = (primeIdealP p I).map f := (IsLocalization.AtPrime.map_eq_maximalIdeal _ _).symm
    _ = (Ideal.span {(p : MvPolynomial I ℤ)}).map f := congrArg (Ideal.map f) (prime_span p I)
    _ = _ := by rw [Ideal.map_span]; simp [f]

theorem loc_dvr (p : ℕ) [Fact p.Prime] (I : Type*) :
    IsDiscreteValuationRing (localizedPoly p I) := by
  let R := MvPolynomial I ℤ
  let S := localizedPoly p I
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpS : (p : S) ≠ 0 := by
    have hi : Function.Injective (algebraMap R S) :=
      IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors (primeIdealP p I))
    simpa using hi.ne hp
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨(p : S), IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hpS (loc_max p I), ?_⟩
  intro x hx
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (primeIdealP p I).primeCompl x
  have ha : a ≠ 0 := by
    intro e
    apply hx
    simp [e]
  have hprime : Prime (p : R) := (Ideal.span_singleton_prime hp).mp
    (prime_span p I ▸ primeIdealP_isPrime p I)
  obtain ⟨n, c, hc, rfl⟩ := WfDvdMonoid.max_power_factor ha hprime.irreducible
  have hc' : c ∉ primeIdealP p I := by
    rw [prime_span, Ideal.mem_span_singleton]
    exact hc
  have hu : IsUnit (IsLocalization.mk' S c b) := by
    have h1 := IsLocalization.map_units S (⟨c, hc'⟩ : (primeIdealP p I).primeCompl)
    have h2 := IsLocalization.map_units S b
    have h3 := IsLocalization.mk'_spec S c b
    exact isUnit_of_mul_isUnit_left (h3 ▸ h1)
  obtain ⟨u, hu⟩ := hu
  refine ⟨n, u, ?_⟩
  rw [hu]
  rw [IsLocalization.mk'_eq_mul_mk'_one (S := S) ((p : R) ^ n * c) b,
    IsLocalization.mk'_eq_mul_mk'_one (S := S) c b]
  simp only [map_mul, map_pow, map_natCast, mul_assoc]
  rfl

theorem factor_of_hausdorff {R : Type*} [CommRing R] [IsLocalRing R] (q : R)
    (hm : maximalIdeal R = Ideal.span {q}) [IsHausdorff (Ideal.span {q}) R]
    (x : R) (hx : x ≠ 0) : ∃ n : ℕ, ∃ u : Rˣ, x = q ^ n * u := by
  classical
  have h : ∃ n : ℕ, ¬ q ^ n ∣ x := by
    by_contra! hn
    apply hx
    apply IsHausdorff.haus (I := Ideal.span {q}) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hn n
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n+1 := by
    cases e : Nat.find h with
    | zero => have := Nat.find_spec h; simp [e] at this
    | succ n => exact ⟨n, rfl⟩
  have hnd : q ^ n ∣ x := by
    by_contra hh
    have := Nat.find_min' h hh
    omega
  obtain ⟨a, ha⟩ := hnd
  have hua : IsUnit a := by
    rw [← IsLocalRing.notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
    rintro ⟨b, rfl⟩
    have hbad := Nat.find_spec h
    rw [hn] at hbad
    exact hbad ⟨b, by rw [ha, pow_succ, mul_assoc]⟩
  obtain ⟨u, hu⟩ := hua
  exact ⟨n, u, by rw [hu, ha]⟩

theorem imperfect (p : ℕ) [Fact p.Prime] (I : Type*) [Nonempty I] :
    ∃ t : FractionRing (MvPolynomial I (ZMod p)),
        ∀ x : FractionRing (MvPolynomial I (ZMod p)), x ^ p ≠ t := by
  classical
  let i : I := Classical.choice inferInstance
  let R := MvPolynomial I (ZMod p)
  let K := FractionRing R
  let f := algebraMap R K
  refine ⟨f (MvPolynomial.X i), ?_⟩
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hfb : f b ≠ 0 := by simpa [f] using (IsFractionRing.injective R K).ne hb0
  have e : a ^ p = MvPolynomial.X i * b ^ p := by
    apply IsFractionRing.injective R K
    change f (a ^ p) = f (MvPolynomial.X i * b ^ p)
    simp only [map_mul, map_pow]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hfb)] at hx
    exact hx
  have hX : (MvPolynomial.X i : R) ≠ 0 := MvPolynomial.X_ne_zero _
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero] at e
    exact (mul_ne_zero hX (pow_ne_zero _ hb0)) e.symm
  have ed := congrArg (MvPolynomial.degreeOf i) e
  rw [MvPolynomial.degreeOf_pow_eq _ _ _ ha, MvPolynomial.degreeOf_mul_eq hX (pow_ne_zero _ hb0),
    MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_pow_eq _ _ _ hb0] at ed
  have hd : p ∣ 1 + p * b.degreeOf i := ed ▸ dvd_mul_right _ _
  have hd1 : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right p (b.degreeOf i))).mpr hd
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hd1)

end OMA.Aux_mo_449226

namespace OMA.Aux_mo_449226

open OMA.S_mo_449226
open IsLocalRing

theorem completion_part (p : ℕ) [Fact p.Prime] (I : Type*) :
      ∃ (_ : IsDomain (CohenRing p I)) (_ : IsDiscreteValuationRing (CohenRing p I)),
        IsLocalRing.maximalIdeal (CohenRing p I) = Ideal.span {(p : CohenRing p I)} ∧
        IsAdicComplete (Ideal.span {(p : CohenRing p I)}) (CohenRing p I) ∧
        Nonempty ((CohenRing p I ⧸ Ideal.span {(p : CohenRing p I)}) ≃+*
          FractionRing (MvPolynomial I (ZMod p))) := by
  classical
  let R := localizedPoly p I
  let J : Ideal R := Ideal.span {(p : R)}
  let A := CohenRing p I
  let Q : Ideal A := Ideal.span {(p : A)}
  let : IsDiscreteValuationRing R := loc_dvr p I
  have hm : maximalIdeal R = J := loc_max p I
  have : J.IsMaximal := hm ▸ maximalIdeal.isMaximal R
  have hfg : J.FG := Submodule.fg_span_singleton _
  have hmap : J.map (algebraMap R A) = Q := by
    simp [J, Q, Ideal.map_span]
  have hcomplete : IsAdicComplete Q A := hmap ▸ AdicCompletion.isAdicComplete_self J hfg
  have : Q.IsMaximal := hmap ▸ AdicCompletion.isMaximal_map_of_le J J le_rfl hfg
  have : IsLocalRing A := isLocalRing_of_isAdicComplete_maximal Q
  have hmA : maximalIdeal A = Q := (IsLocalRing.eq_maximalIdeal inferInstance).symm
  have hqR : (p : R) ≠ 0 := by
    intro e
    apply IsDiscreteValuationRing.not_a_field R
    rw [hm]
    exact Ideal.span_singleton_eq_bot.mpr e
  have : Module.Flat R A := AdicCompletion.flat_of_isNoetherian J
  have hreg (a : A) (ha : (p : A) * a = 0) : a = 0 := by
    have hs : (p : R) • a = 0 := by
      change algebraMap R A (p : R) * a = 0
      rw [map_natCast]
      exact ha
    exact (smul_eq_zero.mp hs).resolve_left hqR
  have : Nontrivial A := (AdicCompletion.evalOneₐ_surjective J).nontrivial
  have hqA : (p : A) ≠ 0 := by
    intro e
    exact one_ne_zero (hreg 1 (by rw [e, zero_mul]))
  have hf (x : A) (hx : x ≠ 0) : ∃ n : ℕ, ∃ u : Aˣ, x = (p : A) ^ n * u :=
    factor_of_hausdorff (p : A) hmA x hx
  have hregpow (n : ℕ) (a : A) (ha : (p : A) ^ n * a = 0) : a = 0 := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      apply ih
      apply hreg
      simpa only [pow_succ', mul_assoc] using ha
  have : NoZeroDivisors A := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    obtain ⟨n, u, rfl⟩ := hf x hx
    have h := hregpow n ((u : A) * y) (by simpa only [mul_assoc] using hxy)
    have e := congrArg (fun a : A => (↑u⁻¹ : A) * a) h
    simpa [← mul_assoc] using e⟩
  let : IsDomain A := NoZeroDivisors.to_isDomain A
  let : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨(p : A), IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hqA hmA,
        fun hx => by obtain ⟨n, u, hu⟩ := hf _ hx; exact ⟨n, u, hu.symm⟩⟩
  refine ⟨inferInstance, inferInstance, hmA, hcomplete, ?_⟩
  have hker : RingHom.ker (AdicCompletion.evalOneₐ J).toRingHom = Q :=
    (AdicCompletion.ker_evalOneₐ_eq_map J hfg).trans hmap
  let e1 : (A ⧸ Q) ≃+* (R ⧸ J) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective J))
  let e2 : (R ⧸ J) ≃+* (primeIdealP p I).ResidueField :=
    Ideal.quotEquivOfEq hm.symm
  let e3 : (MvPolynomial I ℤ ⧸ primeIdealP p I) ≃+* MvPolynomial I (ZMod p) :=
    RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective)
  exact ⟨e1.trans (e2.trans (IsFractionRing.ringEquivOfRingEquiv e3))⟩

end OMA.Aux_mo_449226

theorem OMA.solution : type_of% @OMA.S_mo_449226.main := by
  open OMA.Aux_mo_449226 in
  refine ⟨witt, completion_part, ?_⟩
  intro p hp I hI
  obtain ⟨t, ht⟩ := OMA.Aux_mo_449226.imperfect p I
  refine ⟨⟨t, ht⟩, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := (OMA.Aux_mo_449226.witt p _).mp h t
  exact ht x hx
