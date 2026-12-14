import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Uniform bound on the `q`-adic valuation of the absolute discriminant of a number field
of degree at most `d`, proved via the norm-different formula, CRT idempotent trace witness
(handling both tame and wild ramification), and the ramification-inertia degree identity. -/

namespace BSDDiscriminantBound

open NumberField Module
open scoped TensorProduct

private theorem freeSummand {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {U V : Submodule R M} (hc : IsCompl U V) : Module.Free R U := by
  let f := U.projectionOnto V hc
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp (U.range_projectionOnto hc)
  have : Module.Finite R U := Module.Finite.of_surjective f hf
  have : Module.Projective R U :=
    Module.Projective.of_split U.subtype f (LinearMap.ext (U.projectionOnto_apply_left hc))
  exact Module.free_of_flat_of_isLocalRing

private theorem projectionTrace {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) (hf : IsIdempotentElem f) (hn : f ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ finrank R M ∧ LinearMap.trace R M f = j := by
  have hc := ((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf).isCompl
  have : Module.Free R f.range := freeSummand hc
  have : Module.Free R f.ker := freeSummand hc.symm
  have : Module.Finite R f.range := Module.Finite.of_surjective f.rangeRestrict (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
  have : Module.Finite R f.ker := Module.Finite.of_surjective _ <|
    LinearMap.range_eq_top.mp (f.ker.range_projectionOnto hc.symm)
  have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hn (LinearMap.range_eq_bot.mp h))
  exact ⟨_, (Module.finrank_pos_iff_of_free ..).mpr inferInstance,
    f.range.subtype.finrank_le_finrank_of_injective f.range.subtype_injective, ((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf).trace⟩

private theorem traceWitness (R B : Type*) [CommRing R] [Nontrivial R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] (J : Ideal R) [IsLocalRing (R ⧸ J)]
    (hchar : ∀ j : ℕ, 0 < j → j ≤ finrank R B → (j : R ⧸ J) ≠ 0)
    (U V : Ideal B) (hU : U ≠ ⊤) (hc : IsCoprime U V)
    (hm : U * V = J.map (algebraMap R B)) :
    ∃ x ∈ V, Algebra.trace R B x ∉ J := by
  classical
  let e := (Ideal.quotEquivOfEq hm.symm).trans (Ideal.quotientMulEquivQuotientProd U V hc)
  let : Nontrivial (B ⧸ U) := Ideal.Quotient.nontrivial_iff.mpr hU
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm (1, 0))
  have hx' : e (Ideal.Quotient.mk _ x) = (1, 0) := by rw [hx, e.apply_symm_apply]
  refine ⟨x, ?_, ?_⟩
  · simpa [e, Ideal.Quotient.eq_zero_iff_mem] using congrArg Prod.snd hx'
  · let t := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B J
    let z := t (Ideal.Quotient.mk _ x)
    have hz : IsIdempotentElem z := by
      change t (Ideal.Quotient.mk _ x) * t (Ideal.Quotient.mk _ x) = _
      rw [← map_mul]
      apply congrArg t
      apply e.injective
      rw [map_mul, hx']; exact Prod.ext (mul_one _) (mul_zero _)
    have hn : z ≠ 0 := by
      intro h
      have hy : Ideal.Quotient.mk _ x = 0 := t.injective ((show t _ = 0 from h).trans (map_zero t).symm)
      rw [hy, map_zero] at hx'
      exact zero_ne_one (congrArg Prod.fst hx')
    let f := Algebra.lmul (R ⧸ J) ((R ⧸ J) ⊗[R] B) z
    have hf : IsIdempotentElem f := by
      change Algebra.lmul (R ⧸ J) ((R ⧸ J) ⊗[R] B) z * Algebra.lmul (R ⧸ J) ((R ⧸ J) ⊗[R] B) z = _
      rw [← map_mul, hz.eq]
    have hf0 : f ≠ 0 := by
      intro h
      exact hn (by simpa [f] using LinearMap.congr_fun h 1)
    obtain ⟨j, hj, hj', htr⟩ := projectionTrace f hf hf0
    have bound : j ≤ finrank R B := by simpa only [Module.finrank_baseChange] using hj'
    apply mt (Ideal.Quotient.eq_zero_iff_mem.mpr ·)
    change algebraMap R (R ⧸ J) (LinearMap.trace R B (Algebra.lmul R B x)) ≠ 0
    rw [← LinearMap.trace_baseChange, Algebra.baseChange_lmul]
    exact htr.trans_ne (hchar j hj bound)

/-- Local exponent bound for the different ideal via CRT idempotent traces. -/
private theorem differentBound :
    ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
      let I : Ideal ℤ := Ideal.span {(q : ℤ)}
      let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
      ∀ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) ≤
        (1 + finrank ℚ K) * I.ramificationIdx' P := by
  classical
  intro K _ _ q hq I S P hP
  let : Fact q.Prime := ⟨hq⟩
  have hI : I ≠ ⊥ := by simpa [I] using hq.ne_zero
  obtain ⟨hp, hl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K)).mp hP
  have : P.IsPrime := hp
  have : P.LiesOver I := hl
  have primeP : Prime P := UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.mp hP)
  let e := I.ramificationIdx' P
  have he : e ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P hI
  let M := I.map (algebraMap ℤ (𝓞 K))
  have hM : M ≠ 0 := Ideal.map_ne_bot_of_ne_bot hI
  obtain ⟨Q, hfac, hnd⟩ := (FiniteMultiplicity.of_prime_left primeP hM).exists_eq_pow_mul_and_not_dvd
  have hfac' : M = P ^ e * Q := by
    rwa [show e = multiplicity P M from Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hM hp]
  have hcop : IsCoprime P Q := Ideal.isCoprime_iff_sup_eq.mpr <|
    (hp.isMaximal primeP.ne_zero).1.2 (P ⊔ Q) (lt_of_le_of_ne le_sup_left (fun h ↦
      hnd (Ideal.dvd_iff_le.mpr (le_sup_right.trans h.ge))))
  let k := 1 + finrank ℚ K
  let N := q ^ k
  let J : Ideal ℤ := Ideal.span {(N : ℤ)}
  have hj : J = I ^ k := by simp [J, I, N, Ideal.span_singleton_pow]
  have hk : k ≠ 0 := by simp [k]
  have hn : finrank ℚ K < N := by
    exact lt_of_lt_of_le Nat.lt_two_pow_self (by
      dsimp [N, k]
      calc 2 ^ finrank ℚ K ≤ q ^ finrank ℚ K := Nat.pow_le_pow_left hq.two_le _
           _ ≤ q ^ (1 + finrank ℚ K) := Nat.pow_le_pow_right hq.pos (by omega))
  have hn1 : 1 < N := by exact one_lt_pow₀ hq.one_lt hk
  let : Fact (1 < N) := ⟨hn1⟩
  let eqv := Int.quotientSpanNatEquivZMod N
  let : Nontrivial (ℤ ⧸ J) := eqv.surjective.nontrivial
  let g : ℤ_[q] →+* ℤ ⧸ J := eqv.symm.toRingHom.comp (PadicInt.toZModPow k)
  have : IsLocalRing (ℤ ⧸ J) := IsLocalRing.of_surjective' g
    (eqv.symm.surjective.comp (ZMod.ringHom_surjective _))
  have hchar (j : ℕ) (hj0 : 0 < j) (hj' : j ≤ finrank ℤ (𝓞 K)) : (j : ℤ ⧸ J) ≠ 0 := by
    intro hz
    have hzero := congrArg eqv hz
    rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at hzero
    have hd := Nat.le_of_dvd hj0 hzero
    rw [RingOfIntegers.rank] at hj'
    omega
  let a := e * k
  have ha : a ≠ 0 := Nat.mul_ne_zero he hk
  have hprod : P ^ a * Q ^ k = J.map (algebraMap ℤ (𝓞 K)) := by
    rw [hj, Ideal.map_pow]
    change _ = M ^ k
    rw [hfac', mul_pow, ← pow_mul]
  have hu : P ^ a ≠ ⊤ := fun ht ↦ hp.ne_top (top_unique
    (ht ▸ (Ideal.pow_le_self ha : P ^ a ≤ P)))
  obtain ⟨x, hx, htr⟩ := traceWitness ℤ (𝓞 K) J hchar _ _ hu hcop.pow hprod
  have hnod := not_dvd_differentIdeal_of_intTrace_not_mem ℤ _ _ hprod x hx
    (by rwa [Algebra.intTrace_eq_trace])
  have hf := FiniteMultiplicity.of_prime_left primeP
    (show differentIdeal ℤ (𝓞 K) ≠ 0 from differentIdeal_ne_bot)
  have hh := mt hf.pow_dvd_iff_le_multiplicity.mpr hnod
  exact (Nat.le_of_lt (Nat.lt_of_not_ge hh)).trans_eq (Nat.mul_comm e k)

private theorem normExponent (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : q.Prime) (D : Ideal (𝓞 K)) (hD : D ≠ 0) :
    let I : Ideal ℤ := Ideal.span {(q : ℤ)}
    D.absNorm.factorization q = ∑ P ∈ IsDedekindDomain.primesOverFinset I (𝓞 K),
      multiplicity P D * I.inertiaDeg' P := by
  classical
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  change D.absNorm.factorization q = ∑ P ∈ S, multiplicity P D * I.inertiaDeg' P
  let : Fact q.Prime := ⟨hq⟩
  have hI : I ≠ ⊥ := by simpa [I] using hq.ne_zero
  have memS (P : Ideal (𝓞 K)) : P ∈ S ↔ P.IsPrime ∧ P.LiesOver I :=
    IsDedekindDomain.mem_primesOverFinset_iff hI _
  have primeS {P : Ideal (𝓞 K)} (hP : P ∈ S) : Prime P :=
    UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.mp hP)
  have primeCase (P : Ideal (𝓞 K)) (hp : Prime P) :
      P.absNorm.factorization q = ∑ Q ∈ S, multiplicity Q P * I.inertiaDeg' Q := by
    have off (Q : Ideal (𝓞 K)) (hQ : Q ∈ S) (hne : Q ≠ P) :
        multiplicity Q P * I.inertiaDeg' Q = 0 := by
      have hnd : ¬ Q ∣ P := fun hd ↦ hne
        (associated_iff_eq.mp (((primeS hQ).irreducible.dvd_irreducible_iff_associated
          hp.irreducible).mp hd))
      simp [multiplicity_eq_zero.mpr hnd]
    by_cases hP : P ∈ S
    · have : P.LiesOver I := ((memS P).mp hP).2
      rw [Finset.sum_eq_single_of_mem P hP off, Ideal.absNorm_eq_pow_inertiaDeg' P hq]
      rw [Nat.factorization_pow_self hq, multiplicity_self, one_mul]
    · rw [Finset.sum_eq_zero (fun Q hQ ↦ off Q hQ (fun he ↦ hP (he ▸ hQ)))]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨Q, hQ, hbase, hdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq P hd
      have heq : P = Q := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp hdvd)
      subst Q
      exact hP ((memS P).mpr ⟨hQ.isPrime, ⟨hbase.symm⟩⟩)
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hD rfl).elim
  | h₂ D hunit =>
    have heq : D = 1 := (Ideal.isUnit_iff.mp hunit).trans Ideal.one_eq_top.symm
    subst D
    simp only [map_one, Nat.factorization_one, Finsupp.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro P hP
    have hz : multiplicity P (1 : Ideal (𝓞 K)) = 0 :=
      multiplicity_eq_zero.mpr (fun hd ↦ (primeS hP).not_isUnit (isUnit_iff_dvd_one.mpr hd))
    rw [hz, zero_mul]
  | h₃ D P hd hp ih =>
    rw [map_mul, Nat.factorization_mul (by simpa [Ideal.absNorm_eq_zero_iff] using hp.ne_zero) (by simpa [Ideal.absNorm_eq_zero_iff] using hd),
      Finsupp.add_apply, primeCase P hp, ih hd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Q hQ
    rw [multiplicity_mul (primeS hQ) (.of_prime_left (primeS hQ) hD), add_mul]

/-- The `q`-adic valuation of `|discr K|` expressed via local different exponents and inertia degrees. -/
private theorem discriminantExponent :
    ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
      let I : Ideal ℤ := Ideal.span {(q : ℤ)}
      let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
      (discr K).natAbs.factorization q =
        ∑ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) * I.inertiaDeg' P := by
  intro K _ _ q hq
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  exact normExponent K q hq _ differentIdeal_ne_bot

/-- Sum of `ramificationIdx' * inertiaDeg'` over primes above `q` equals `[K : ℚ]`. -/
private theorem ramificationDegree :
    ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
      let I : Ideal ℤ := Ideal.span {(q : ℤ)}
      let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
      ∑ P ∈ S, I.ramificationIdx' P * I.inertiaDeg' P = Module.finrank ℚ K := by
  classical
  intro K _ _ q hq
  let : Fact q.Prime := ⟨hq⟩
  exact Ideal.sum_ramification_inertia (S := 𝓞 K) ℚ K
    (p := Ideal.span {(q : ℤ)}) (by simpa using hq.ne_zero)

/-- Uniform bound on `v_q(|discr K|)` in terms of `d = [K : ℚ]`. -/
private theorem discriminant_exponent_bound : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro d q hq
  refine ⟨(1 + d) * d, fun K _ _ hd ↦ ?_⟩
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  calc (NumberField.discr K).natAbs.factorization q
      = ∑ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) * I.inertiaDeg' P :=
          discriminantExponent K q hq
    _ ≤ ∑ P ∈ S, ((1 + Module.finrank ℚ K) * I.ramificationIdx' P) * I.inertiaDeg' P :=
          Finset.sum_le_sum fun P hP ↦ Nat.mul_le_mul_right _ (differentBound K q hq P hP)
    _ = (1 + Module.finrank ℚ K) * ∑ P ∈ S, I.ramificationIdx' P * I.inertiaDeg' P := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (1 + Module.finrank ℚ K) * Module.finrank ℚ K := by
          rw [ramificationDegree K q hq]
    _ ≤ (1 + d) * d :=
          Nat.mul_le_mul (Nat.add_le_add_left hd 1) hd

end BSDDiscriminantBound

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 :=
  BSDDiscriminantBound.discriminant_exponent_bound
