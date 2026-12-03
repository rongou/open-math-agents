import OMAStatements.S_mo_145084

/-!
# One norm equation at each small non-inert prime

In degree two, an element of absolute norm p divides p, and the cofactor
also has absolute norm p. This accounts for every prime ideal above p,
including in the ramified case. Apply Minkowski's theorem and the
finite-exception consequence of Narkiewicz's theorem.
-/

-- Credit: @Katsurado
namespace OMA.R_mo_145084_R2

open OMA.S_mo_145084 NumberField NumberField.InfinitePlace Module Ideal
open Polynomial
open scoped Real

theorem numberField (d : ℕ) : NumberField (K d) := by
  have hi : IsIntegral ℚ (Real.sqrt (d : ℝ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [Real.sq_sqrt (Nat.cast_nonneg d)]
  let : FiniteDimensional ℚ (K d) := IntermediateField.adjoin.finiteDimensional hi
  exact NumberField.of_module_finite ℚ (K d)

theorem quadratic_degree {d : ℕ} (hd : 1 < d) (hsf : Squarefree d) :
    finrank ℚ (K d) = 2 := by
  let f : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hz : Polynomial.aeval (Real.sqrt (d : ℝ)) f = 0 := by
    simp [f,Real.sq_sqrt (Nat.cast_nonneg d)]
  have hi : IsIntegral ℚ (Real.sqrt (d : ℝ)) := ⟨f,hm,hz⟩
  letI : FiniteDimensional ℚ (K d) := IntermediateField.adjoin.finiteDimensional hi
  have hu : finrank ℚ (K d) ≤ 2 := by
    rw [K,IntermediateField.adjoin.finrank hi]
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hz) hm.ne_zero
    simpa only [f,Polynomial.natDegree_X_pow_sub_C] using h
  have hp : 0 < finrank ℚ (K d) := finrank_pos
  have hn : finrank ℚ (K d) ≠ 1 := by
    intro he
    have hir : Irrational (Real.sqrt (d : ℝ)) := irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨x,hx⟩
      have u : IsUnit x := hsf x (by rw [hx])
      have e : x = 1 := Nat.isUnit_iff.mp u
      simp [e] at hx
      omega)
    exact hir (IntermediateField.mem_bot.mp (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp he))
  omega

/-- The remaining infinitude is expressed using single element norm equations. -/
def H1 : Prop := Set.Infinite {d : ℕ | 1 < d ∧ Squarefree d ∧
  letI := numberField d
  let n := finrank ℚ (K d)
  let M : ℝ := (4 / π) ^ nrComplexPlaces (K d) * (n.factorial / n ^ n * √|discr (K d)|)
  ∀ p ∈ Finset.Icc 1 ⌊M⌋₊, Nat.Prime p → ¬ Prime (p : 𝓞 (K d)) →
    ∃ a : 𝓞 (K d), (Algebra.norm ℤ a).natAbs = p}

/-- Narkiewicz's finite-exception theorem suffices for the transfer. -/
def H2 : Prop := Set.Finite {d : ℕ | 1 < d ∧ Squarefree d ∧
  IsPrincipalIdealRing (𝓞 (K d)) ∧ ¬ IsEuclidean (𝓞 (K d))}

theorem prime_generator {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {a : 𝓞 F} (ha : (Algebra.norm ℤ a).natAbs = p) : Prime a := by
  have hnorm : (Ideal.span {a}).absNorm = p := (Ideal.absNorm_span_singleton a).trans ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hp.ne_zero
    simpa using ha.symm
  apply (Ideal.span_singleton_prime ha0).mp
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [hnorm]
  exact (Nat.irreducible_iff_nat_prime _).mpr hp

theorem prime_factors_of_norm {F : Type*} [Field F] [NumberField F]
    (degree : finrank ℚ F = 2) {p : ℕ} (hp : p.Prime)
    {a : 𝓞 F} (ha : (Algebra.norm ℤ a).natAbs = p) :
    ∃ b : 𝓞 F, (p : 𝓞 F) = a*b ∧ Prime a ∧ Prime b := by
  have hnorm : (Ideal.span {a}).absNorm = p := (Ideal.absNorm_span_singleton a).trans ha
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hnorm ▸ Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨b,hb,prime_generator hp ha,prime_generator hp ?_⟩
  have eq := congrArg (fun x : 𝓞 F => (Algebra.norm ℤ x).natAbs) hb
  simp only [Algebra.norm_natCast,RingOfIntegers.rank,degree,map_mul,
    Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,ha] at eq
  rw [pow_two] at eq
  exact (Nat.eq_of_mul_eq_mul_left hp.pos eq).symm

theorem principal_of_prime_mem {F : Type*} [Field F] [NumberField F]
    {P : Ideal (𝓞 F)} (hP : P.IsPrime) {a : 𝓞 F} (ha : Prime a) (hm : a ∈ P) :
    Submodule.IsPrincipal P := by
  have hmax := ((Ideal.span_singleton_prime ha.ne_zero).2 ha).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp ha.ne_zero)
  exact ⟨a,(hmax.eq_of_le hP.ne_top ((P.span_singleton_le_iff_mem).2 hm)).symm⟩

theorem proper_factor_of_prime_square {p x y : ℕ} (hp : p.Prime) (h : p^2 = x*y)
    (hx : x ≠ 1) (hy : y ≠ 1) : x = p := by
  obtain ⟨k,hk,hxk⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ p^2 from ⟨y,h⟩)
  subst x
  interval_cases k
  · simp at hx
  · simp
  · exfalso
    apply hy
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    simpa using h.symm

/-- Conversely a quadratic principal ideal domain supplies the norm witnesses,
even for primes beyond the Minkowski bound. -/
theorem norm_of_noninert_in_pid {F : Type*} [Field F] [NumberField F]
    [IsPrincipalIdealRing (𝓞 F)] (degree : finrank ℚ F = 2) {p : ℕ}
    (hp : p.Prime) (hn : ¬ Prime (p : 𝓞 F)) :
    ∃ a : 𝓞 F, (Algebra.norm ℤ a).natAbs = p := by
  have unit (a : 𝓞 F) : (Algebra.norm ℤ a).natAbs = 1 ↔ IsUnit a := by
    rw [← Ideal.absNorm_span_singleton,Ideal.absNorm_eq_one_iff,Ideal.span_singleton_eq_top]
  have normp : (Algebra.norm ℤ (p : 𝓞 F)).natAbs = p^2 := by
    simp only [Algebra.norm_natCast,RingOfIntegers.rank,degree,Int.natAbs_pow,Int.natAbs_natCast]
  by_contra noWitness
  apply hn
  apply irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro hu
    have h := (unit _).mpr hu
    rw [normp] at h
    have hlarge := hp.two_le
    nlinarith
  · intro a b he
    by_contra hnunits
    push_neg at hnunits
    have eq := congrArg (fun x : 𝓞 F => (Algebra.norm ℤ x).natAbs) he
    change (Algebra.norm ℤ (p : 𝓞 F)).natAbs = (Algebra.norm ℤ (a*b)).natAbs at eq
    rw [normp,map_mul,Int.natAbs_mul] at eq
    exact noWitness ⟨a,proper_factor_of_prime_square hp eq
      (fun h => hnunits.1 ((unit _).mp h)) (fun h => hnunits.2 ((unit _).mp h))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_145084.main := by
  intro norms exceptions
  apply Set.Infinite.mono _ (norms.sdiff exceptions)
  rintro d ⟨⟨hd,hsf,hn⟩,hout⟩
  letI := numberField d
  refine ⟨hd,hsf,by_contra fun hne => hout ⟨hd,hsf,?_,hne⟩⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hbound hp P hP _
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hm : (p : 𝓞 (K d)) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).1
      (Ideal.mem_span_singleton_self (p : ℤ))
  by_cases hinert : Prime (p : 𝓞 (K d))
  · exact principal_of_prime_mem hP.1 hinert hm
  obtain ⟨a,ha⟩ := hn p hbound hp hinert
  obtain ⟨b,hb,hpa,hpb⟩ := prime_factors_of_norm (quadratic_degree hd hsf) hp ha
  rw [hb] at hm
  rcases hP.1.mem_or_mem hm with h | h
  · exact principal_of_prime_mem hP.1 hpa h
  · exact principal_of_prime_mem hP.1 hpb h

end OMA.R_mo_145084_R2
