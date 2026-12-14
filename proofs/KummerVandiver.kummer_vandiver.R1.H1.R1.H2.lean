import OMAReductions.R_KummerVandiver_kummer_vandiver_R1_H1_R1
import Mathlib

-- Step KummerVandiver.kummer_vandiver.R1.H1.R1.H2 (proverK1q).
-- Everything below up to the final theorem is the merged parent proof
-- proofs/KummerVandiver.kummer_vandiver.R1.H1.lean copied verbatim (credit to its authors and the
-- sources it names), with its final theorem renamed from OMA.solution to
-- OMA.rootSolution_KummerVandiver_R1H1.
/-!
The cyclotomic-unit index and Bernoulli moment lemmas are adapted from the merged
proof proofs/RegularPrimes.isRegularPrime_iff_Bernoulli.lean on main, Apache-2.0.
Sources include Hanan Beer, Riccardo Brasca and the KummerCriterion and flt-regular
contributors, including Ruben Van de Velde, Chris Birkbeck, Andrew Yang and Kim Morrison.
The split-residue calculation also follows reductions/KummerVandiver.kummer_vandiver.R1.lean
on main, Apache-2.0.

A class-number divisor gives a nontrivial unit relation. Its nonzero Fourier moment
selects an irregular index. Projecting the conjugate relations onto that character
makes the corrected product a global pth power. Reduction at a split prime then
gives the required local identity.
-/
noncomputable abbrev oMR (K:Type*) [Field K] : Subfield K :=NumberField.maximalRealSubfield K
-- Source: KummerCriterion.PrimitiveRootUnits
section Module0
noncomputable section
open NumberField
open scoped NumberField
namespace IsPrimitiveRoot
noncomputable def unit' {K:Type*} [Field K] [CharZero K] {ζ:K} {k:ℕ}
    [NeZero k] (hζ:IsPrimitiveRoot ζ k) : (𝓞 K)ˣ:=
  (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne k)).unit
lemma unit'_coe {K:Type*} [Field K] [CharZero K] {ζ:K} {k:ℕ}
    [NeZero k] (hζ:IsPrimitiveRoot ζ k) : IsPrimitiveRoot (hζ.unit':𝓞 K) k :=
  hζ.toInteger_isPrimitiveRoot
lemma x5 {K:Type*} [Field K] [CharZero K] {ζ:K} {k:ℕ}
    [NeZero k] (hζ:IsPrimitiveRoot ζ k) : hζ.unit'^k=1:=
  Units.ext hζ.toInteger_isPrimitiveRoot.pow_eq_one
lemma yN {A:Type*} [CommRing A] [IsDomain A] {ζ μ :A} {k:ℕ}
    [NeZero k] (hζ:IsPrimitiveRoot ζ k) (hμ:μ^k=1) :
    algebraMap A (A ⧸ Ideal.span ({ζ-1} : Set A)) μ =1:=by
  obtain ⟨i,-,hi⟩ :=hζ.eq_pow_of_pow_eq_one hμ
  rw [← hi,map_pow]
  have hζ_mod:algebraMap A (A ⧸ Ideal.span ({ζ-1} : Set A)) ζ =1:=by
    rw [← map_one (algebraMap A (A ⧸ Ideal.span ({ζ-1} : Set A))),← sub_eq_zero,
      ← map_sub,Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hζ_mod,one_pow]
end IsPrimitiveRoot
end
end Module0
-- Source: KummerCriterion.TotallyRealSubfield.ZetaPrime
section Module2
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
theorem vZ:
    ((zeta_spec p ℚ K).toInteger:𝓞 K) ^ p=1:=
  (zeta_spec p ℚ K).toInteger_isPrimitiveRoot.pow_eq_one
theorem rQ:
    ((zeta_spec p ℚ K).toInteger:𝓞 K) ^ (p-1) *
      ((zeta_spec p ℚ K).toInteger:𝓞 K) = 1:=by
  rw [← pow_succ,Nat.sub_one_add_one hp.1.ne_zero]
  exact vZ p K
noncomputable def qt:Ideal (𝓞 K) :=
  Ideal.span {((zeta_spec p ℚ K).toInteger-1:𝓞 K)}
instance zetaPrime_isPrime: (qt p K).IsPrime:=
  (Ideal.span_singleton_prime
    (zeta_spec p ℚ K).zeta_sub_one_prime'.ne_zero).mpr
    (zeta_spec p ℚ K).zeta_sub_one_prime'
theorem v3:qt p K ≠ ⊥ :=by
  rw [qt,Ne,Ideal.span_singleton_eq_bot]
  exact (zeta_spec p ℚ K).zeta_sub_one_prime'.ne_zero
noncomputable def qX [IsCMField K] : Ideal (𝓞 ((oMR K))) :=
  (qt p K).under (𝓞 ((oMR K)))
instance [IsCMField K] : (qX p K).IsPrime:=
  Ideal.IsPrime.under _ _
instance [IsCMField K] : (qt p K).LiesOver (qX p K) :=
  Ideal.over_under _
lemma rT [IsCMField K] :
    (ringOfIntegersComplexConj K (zeta_spec p ℚ K).toInteger:𝓞 K) =
      ((zeta_spec p ℚ K).toInteger:𝓞 K) ^ (p-1) :=by
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  have hzeta_torsion:hζ.unit' ∈ NumberField.Units.torsion K :=
    (CommGroup.mem_torsion _).2
      (isOfFinOrder_iff_pow_eq_one.2 ⟨p,hp.1.pos,hζ.x5⟩)
  have hconj:=unitsComplexConj_torsion (K:=K) ⟨hζ.unit',hzeta_torsion⟩
  have h1: (unitsComplexConj K hζ.unit':𝓞 K) = (hζ.unit'⁻¹: (𝓞 K)ˣ) :=
    congrArg ((↑·) : (𝓞 K)ˣ → 𝓞 K) hconj
  have h2: (hζ.unit'⁻¹: (𝓞 K)ˣ) = hζ.unit'^ (p-1) :=by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_one_add_one hp.1.ne_zero]
    ext;push_cast;exact hζ.pow_eq_one
  rw [show (ringOfIntegersComplexConj K hζ.toInteger:𝓞 K) =
    (unitsComplexConj K hζ.unit':𝓞 K) from rfl,h1,h2,Units.val_pow_eq_pow_val]
  rfl
theorem vd [IsCMField K] (x:𝓞 K) :
    (ringOfIntegersComplexConj K x:𝓞 K) - x ∈ qt p K:=by
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  have htop:Algebra.adjoin ℤ {hζ.toInteger} = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hx:x ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) :=htop ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy=>
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    have hp_pow:hζ.toInteger^p=1:=vZ p K
    have hc_pow: (ringOfIntegersComplexConj K hζ.toInteger) ^ p=1:=by
      rw [← map_pow,hp_pow,map_one]
    have hmem_of_pow: ∀ μ:𝓞 K,μ^p=1 → μ-1 ∈ qt p K:=by
      intro μ hμ
      have h1:=hζ.unit'_coe.yN hμ
      have h2: (algebraMap (𝓞 K)
          (𝓞 K ⧸ Ideal.span ({(hζ.unit':𝓞 K) - 1} : Set (𝓞 K)))) (μ-1) = 0:=by
        rw [map_sub,h1,map_one,sub_self]
      rw [Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem] at h2
      exact h2
    have h1: (hζ.toInteger:𝓞 K) - 1 ∈ qt p K:=hmem_of_pow _ hp_pow
    have h2: (ringOfIntegersComplexConj K hζ.toInteger:𝓞 K) - 1 ∈ qt p K:=
      hmem_of_pow _ hc_pow
    have: (ringOfIntegersComplexConj K hζ.toInteger:𝓞 K) - hζ.toInteger=
        ((ringOfIntegersComplexConj K hζ.toInteger:𝓞 K) - 1) -
          (hζ.toInteger-1) :=by ring
    rw [this]
    exact Ideal.sub_mem _ h2 h1
  | algebraMap r =>
    have:ringOfIntegersComplexConj K ((algebraMap ℤ (𝓞 K)) r) =
        (algebraMap ℤ (𝓞 K)) r :=by
      rw [IsScalarTower.algebraMap_apply ℤ (𝓞 ((oMR K))) (𝓞 K),AlgEquiv.commutes]
    rw [this,sub_self]
    exact Ideal.zero_mem _
  | add x y _ _ hpx hpy=>
    have: (ringOfIntegersComplexConj K (x+y) : 𝓞 K) - (x+y) =
        ((ringOfIntegersComplexConj K x:𝓞 K) - x) +
          ((ringOfIntegersComplexConj K y:𝓞 K) - y) :=by
      push_cast [map_add];ring
    rw [this]
    exact Ideal.add_mem _ hpx hpy
  | mul x y _ _ hpx hpy=>
    have: (ringOfIntegersComplexConj K (x*y) : 𝓞 K) - (x*y) =
        ((ringOfIntegersComplexConj K x:𝓞 K) - x) *
            (ringOfIntegersComplexConj K y:𝓞 K) +
          x* ((ringOfIntegersComplexConj K y:𝓞 K) - y) :=by
      push_cast [map_mul];ring
    rw [this]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ hpx)
      (Ideal.mul_mem_left _ _ hpy)
lemma yn [IsCMField K] :
    ((zeta_spec p ℚ K).toInteger-1:𝓞 K) *
      ringOfIntegersComplexConj K ((zeta_spec p ℚ K).toInteger-1) =
      -((zeta_spec p ℚ K).toInteger^ (p-1)) *
        ((zeta_spec p ℚ K).toInteger-1) ^ 2:=by
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  have hc_pi: (ringOfIntegersComplexConj K (hζ.toInteger-1) : 𝓞 K) =
      hζ.toInteger^ (p-1) - 1:=by
    rw [map_sub,map_one,rT]
  have hpow_succ:hζ.toInteger^ (p-1) * hζ.toInteger=1:=
    rQ p K
  rw [hc_pi]
  linear_combination (hζ.toInteger-1) * hpow_succ
lemma uu [IsCMField K] :
    ringOfIntegersComplexConj K
        (((zeta_spec p ℚ K).toInteger-1) *
          ringOfIntegersComplexConj K ((zeta_spec p ℚ K).toInteger-1)) =
      ((zeta_spec p ℚ K).toInteger-1) *
        ringOfIntegersComplexConj K ((zeta_spec p ℚ K).toInteger-1) :=by
  rw [map_mul,mul_comm]
  congr 1
  ext
  exact complexConj_apply_apply K _
noncomputable def piPlus [IsCMField K] : 𝓞 ((oMR K)) :=by
  have hfix:=uu p K
  rw [RingOfIntegers.ext_iff,coe_ringOfIntegersComplexConj,
    RingOfIntegers.complexConj_eq_self_iff] at hfix
  exact hfix.choose
lemma ww [IsCMField K] :
    (algebraMap (𝓞 ((oMR K))) (𝓞 K)) (piPlus p K) =
      ((zeta_spec p ℚ K).toInteger-1:𝓞 K) *
        ringOfIntegersComplexConj K ((zeta_spec p ℚ K).toInteger-1) :=by
  have hfix:=uu p K
  rw [RingOfIntegers.ext_iff,coe_ringOfIntegersComplexConj,
    RingOfIntegers.complexConj_eq_self_iff] at hfix
  ext
  rw [← hfix.choose_spec];rfl
theorem zH [IsCMField K] :
    (Ideal.span {piPlus p K}).map (algebraMap (𝓞 ((oMR K))) (𝓞 K)) =
      qt p K^2:=by
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  have hζ_unit:IsUnit ((hζ.unit':𝓞 K) ^ (p-1)) := (hζ.unit'.isUnit.pow _)
  have hneg_unit:IsUnit (-(hζ.toInteger:𝓞 K) ^ (p-1)) :=by
    rw [show (hζ.toInteger:𝓞 K) = (hζ.unit':𝓞 K) from rfl]
    exact hζ_unit.neg
  rw [Ideal.map_span,Set.image_singleton,ww,
    yn,qt,Ideal.span_singleton_pow,
    show-(hζ.toInteger:𝓞 K) ^ (p-1) * ((hζ.toInteger-1) ^ 2) =
        ((hζ.toInteger-1) ^ 2) * -(hζ.toInteger) ^ (p-1) from by ring,
    Ideal.span_singleton_mul_right_unit hneg_unit]
include hp_odd in
theorem xk [IsCMField K]
    (x:𝓞 ((oMR K))) (hx:x ≠ 0) :
    Even (multiplicity ((zeta_spec p ℚ K).toInteger-1:𝓞 K)
                      (algebraMap (𝓞 ((oMR K))) (𝓞 K) x)) :=by
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  set α :=algebraMap (𝓞 ((oMR K))) (𝓞 K) x with hα_def
  have hα:α ≠ 0:= (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hx
  have hπ_prime:Prime (hζ.toInteger-1:𝓞 K) :=hζ.zeta_sub_one_prime'
  have hfin:FiniteMultiplicity (hζ.toInteger-1:𝓞 K) α :=
    FiniteMultiplicity.of_prime_left hπ_prime hα
  obtain ⟨u,hαu,hπ_nd_u⟩ :=hfin.exists_eq_pow_mul_and_not_dvd
  set e :=multiplicity (hζ.toInteger-1:𝓞 K) α with he_def
  have hcα:ringOfIntegersComplexConj K α=α:=
    (ringOfIntegersComplexConj K).commutes x
  have hc_pi:ringOfIntegersComplexConj K (hζ.toInteger-1) =
      -hζ.toInteger^ (p-1) * (hζ.toInteger-1) :=by
    rw [map_sub,map_one,rT]
    linear_combination rQ p K
  have hcα_expand: (-hζ.toInteger^ (p-1) * (hζ.toInteger-1) : 𝓞 K) ^ e*
      ringOfIntegersComplexConj K u= (hζ.toInteger-1) ^ e*u:=by
    have:=hcα
    rw [hαu,map_mul,map_pow,hc_pi] at this
    exact this
  have hπ_ne: (hζ.toInteger-1:𝓞 K) ≠ 0:=hπ_prime.ne_zero
  have hcu_eq: ((-hζ.toInteger^ (p-1)) ^ e:𝓞 K) * ringOfIntegersComplexConj K u=u:=by
    have hreord: ((hζ.toInteger-1) ^ e:𝓞 K) *
        (((-hζ.toInteger^ (p-1)) ^ e) * ringOfIntegersComplexConj K u) =
        ((hζ.toInteger-1) ^ e:𝓞 K) * u:=by
      have hsplit: ((-hζ.toInteger^ (p-1) * (hζ.toInteger-1)) ^ e:𝓞 K) =
          ((hζ.toInteger-1) ^ e) * (((-hζ.toInteger^ (p-1)) ^ e)) :=by
        rw [mul_pow];ring
      rw [← hcα_expand,hsplit,mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero _ hπ_ne) hreord
  have hres: (ringOfIntegersComplexConj K u:𝓞 K) - u ∈ qt p K:=
    vd p K u
  have hpow_sub: ∀ n:ℕ,(hζ.toInteger^n-1:𝓞 K) ∈ qt p K:=by
    intro n
    rw [qt,Ideal.mem_span_singleton]
    have:=sub_dvd_pow_sub_pow hζ.toInteger (1:𝓞 K) n
    rwa [one_pow] at this
  have hneg_pow_sub: ((-hζ.toInteger^ (p-1)) ^ e- (-1) ^ e:𝓞 K) ∈ qt p K:=by
    have key: ((-hζ.toInteger^ (p-1)) ^ e- (-1) ^ e:𝓞 K) =
        (-1) ^ e* (hζ.toInteger^ ((p-1) * e) - 1) :=by
      rw [neg_pow,← pow_mul];ring
    rw [key]
    exact Ideal.mul_mem_left _ _ (hpow_sub _)
  have hkey: ((1- (-1) ^ e) * u:𝓞 K) ∈ qt p K:=by
    have h1: ((-hζ.toInteger^ (p-1)) ^ e:𝓞 K) * ringOfIntegersComplexConj K u-
        (-1) ^ e*u ∈ qt p K:=by
      have h1a: ((-hζ.toInteger^ (p-1)) ^ e:𝓞 K) * ringOfIntegersComplexConj K u-
          (-1) ^ e*u=
          (((-hζ.toInteger^ (p-1)) ^ e- (-1) ^ e) * ringOfIntegersComplexConj K u) +
          ((-1) ^ e) * (ringOfIntegersComplexConj K u-u) :=by ring
      rw [h1a]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ hneg_pow_sub)
        (Ideal.mul_mem_left _ _ hres)
    rw [hcu_eq] at h1
    convert h1 using 1
    ring
  rcases Nat.even_or_odd e with he | he
  · exact he
  · exfalso
    have hp2:2 < p:=lt_of_le_of_ne hp.1.two_le (Ne.symm hp_odd)
    have h_two_u: (2*u:𝓞 K) ∈ qt p K:=by
      convert hkey using 2
      rw [Odd.neg_one_pow he];ring
    have h_prime:=zetaPrime_isPrime p K
    rcases h_prime.mem_or_mem h_two_u with h | h
    · exact IsCyclotomicExtension.Rat.two_not_mem_span_zeta_sub_one' p (zeta_spec p ℚ K) hp2 h
    · rw [qt,Ideal.mem_span_singleton] at h
      exact hπ_nd_u h
include hp_odd in
theorem sf [IsCMField K] :
    (qX p K).map (algebraMap (𝓞 ((oMR K))) (𝓞 K)) = (qt p K) ^ 2:=by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [qX] at hy
    rw [Ideal.mem_comap,qt,Ideal.mem_span_singleton] at hy
    by_cases hy0:y=0
    · simp [hy0]
    have heven:=xk p hp_odd K y hy0
    have hfin:FiniteMultiplicity
        ((zeta_spec p ℚ K).toInteger-1:𝓞 K)
        (algebraMap (𝓞 ((oMR K))) (𝓞 K) y) :=
      FiniteMultiplicity.of_prime_left (zeta_spec p ℚ K).zeta_sub_one_prime'
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hy0)
    have hge:1 ≤ multiplicity ((zeta_spec p ℚ K).toInteger-1:𝓞 K)
        (algebraMap (𝓞 ((oMR K))) (𝓞 K) y) :=
      hfin.pow_dvd_iff_le_multiplicity.mp (by rwa [pow_one])
    have h2le:2 ≤ multiplicity ((zeta_spec p ℚ K).toInteger-1:𝓞 K)
        (algebraMap (𝓞 ((oMR K))) (𝓞 K) y) :=by
      rcases heven with ⟨k,hk⟩
      omega
    rw [Ideal.mem_comap,show (qt p K) ^ 2=
        Ideal.span {((zeta_spec p ℚ K).toInteger-1:𝓞 K) ^ 2} from
      by rw [qt,Ideal.span_singleton_pow],Ideal.mem_span_singleton]
    exact hfin.pow_dvd_iff_le_multiplicity.mpr h2le
  · rw [← zH p K]
    refine Ideal.map_mono ?_
    rw [Ideal.span_singleton_le_iff_mem]
    rw [qX,Ideal.mem_comap,qt,ww,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
end CyclotomicSetup
end KummerCriterion
end
end Module2

-- Source: KummerCriterion.TotallyRealSubfield.ClassGroup
section Module6
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
include hp_odd in
theorem r0:IsCMField K :=
  Rat.isCMField (S:= {p}) _ ⟨p,by grind [hp.1.two_le]⟩
theorem sg [IsCMField K] :
    Module.finrank ((oMR K)) K =2:=
  IsQuadraticExtension.finrank_eq_two _ _
theorem uz [IsCMField K] :
    Module.finrank ℚ ((oMR K)) = (p-1) / 2:=by
  have h1:Module.finrank ((oMR K)) K =2:=sg K
  have h2:Module.finrank ℚ K=p-1:=by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.1.pos),
        Nat.totient_prime hp.1]
  have htow:=Module.finrank_mul_finrank ℚ ((oMR K)) K
  rw [h1,h2] at htow
  exact (Nat.div_eq_of_eq_mul_left (by omega) htow.symm).symm
noncomputable def h :ℕ:=Fintype.card (ClassGroup (𝓞 K))
noncomputable def hPlus [IsCMField K] : ℕ:=Fintype.card (ClassGroup (𝓞 ((oMR K))))
end CyclotomicSetup
end KummerCriterion
end
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
end CyclotomicSetup
end KummerCriterion
end
end Module6
-- Source: KummerCriterion.KummerCongruence.Characters
section Module7
noncomputable section
open Perfection PadicInt IsLocalRing
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
noncomputable def rc:ℤ_[p] ⧸ maximalIdeal ℤ_[p] ≃+*ZMod p :=
  PadicInt.residueField
instance maximalIdealQuotient_charP:CharP (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) p :=
  charP_of_injective_ringHom (f:= (rc p).symm.toRingHom)
    (rc p).symm.injective p
instance maximalIdealQuotient_finite:Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
  Finite.of_equiv _ (rc p).symm.toEquiv
variable {p}

end KummerCriterion
end
end Module7
-- Source: KummerCriterion.KummerCongruence.BernoulliGeneralized
section Module8
noncomputable section
open Polynomial
namespace KummerCriterion
variable {N:ℕ} {R:Type*} [CommRing R] [Algebra ℚ R]
variable (p:ℕ) [Fact p.Prime]
theorem u1 {p:ℕ} [hp:Fact p.Prime]
    (hp_odd:p ≠ 2) (k:ℕ) (hk:k < p-1) :
    ∃ z :ℤ_[p],(bernoulli k :ℚ_[p]) = (z:ℚ_[p]) :=by
  have hp:p.Prime:=hp.out
  have hp_gt:2 < p:=lt_of_le_of_ne hp.two_le (Ne.symm hp_odd)
  revert hk
  induction k using Nat.strong_induction_on with
  | _ k ih=>
  intro hk
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨1,by simp [_root_.bernoulli_zero]⟩
  have hkp1_lt:k+1 < p:=by omega
  have h_sum:=_root_.sum_bernoulli (k+1)
  rw [if_neg (by omega:k+1 ≠ 1),Finset.sum_range_succ] at h_sum
  have h_choose_k: (Nat.choose (k+1) k :ℚ) = (k+1:ℚ) :=by
    rw [Nat.choose_succ_self_right];push_cast;rfl
  rw [h_choose_k] at h_sum
  have h_bern_rat: ((k+1:ℕ) : ℚ) * _root_.bernoulli k =
      -∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℚ) * _root_.bernoulli j :=by
    push_cast;linarith [h_sum]
  have hj_wit: ∀ j,j < k-> ∃ z:ℤ_[p],(bernoulli j :ℚ_[p]) = (z:ℚ_[p]) :=
    fun j hj=> ih j hj (Nat.lt_of_lt_of_le hj (Nat.le_of_lt hk))
  let z_of:ℕ-> ℤ_[p] :=fun j =>
    if h :j < k then (hj_wit j h).choose else 0
  have hz_of: ∀ j,j < k-> (bernoulli j :ℚ_[p]) = ((z_of j :ℤ_[p]) : ℚ_[p]) :=by
    intro j hj;simp only [z_of,dif_pos hj];exact (hj_wit j hj).choose_spec
  let S :ℤ_[p] := ∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℤ_[p]) * z_of j
  have hS_coe: (S:ℚ_[p]) =
      ∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℚ_[p]) * (bernoulli j :ℚ_[p]) :=by
    simp only [S,PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun j hj=> ?_
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,hz_of j (Finset.mem_range.mp hj)]
  have h_kp1_unit:IsUnit ((k+1:ℕ) : ℤ_[p]) :=by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp1_lt)
  refine ⟨-(h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val*S,?_⟩
  have h_bern_Qp: ((k+1:ℕ) : ℚ_[p]) * ((_root_.bernoulli k :ℚ) : ℚ_[p]) =
      -∑ j ∈ Finset.range k,
        (Nat.choose (k+1) j :ℚ_[p]) * ((_root_.bernoulli j :ℚ) : ℚ_[p]) :=by
    have h_cast:=congrArg (fun q :ℚ=> (q:ℚ_[p])) h_bern_rat
    push_cast at h_cast ⊢
    exact h_cast
  rw [← hS_coe] at h_bern_Qp
  have h_coe_unit: ((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) = ((k+1:ℕ) : ℚ_[p]) :=rfl
  have h_unit_mul_inv: ((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) *
      ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) = 1:=by
    rw [← PadicInt.coe_mul,← Units.val_mul,mul_inv_cancel];rfl
  calc (bernoulli k :ℚ_[p])
      = (1:ℚ_[p]) * (bernoulli k :ℚ_[p]) :=by ring
    _= (((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) *
          ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p])) * (bernoulli k :ℚ_[p]) :=by
        rw [h_unit_mul_inv]
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) *
          (((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) * (bernoulli k :ℚ_[p])) :=by ring
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) *
          (((k+1:ℕ) : ℚ_[p]) * (bernoulli k :ℚ_[p])) :=by rw [h_coe_unit]
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) * (- (S:ℚ_[p])) :=by
        rw [h_bern_Qp]
    _= ((-(h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val*S:ℤ_[p]) : ℚ_[p]) :=by
        rw [PadicInt.coe_mul,PadicInt.coe_neg];ring
end KummerCriterion
end
end Module8
-- Source: KummerCriterion.GaussSum.Basic
section Module9
noncomputable section
namespace KummerCriterion
open scoped BigOperators ComplexConjugate
section GaussSum
variable (p:ℕ) [hp:Fact p.Prime]
theorem xE
    {χ:DirichletCharacter ℂ p} (hχ:χ ≠ 1) :
    gaussSum χ (ZMod.stdAddChar (N:=p)) *
        gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) =
      χ (-1) * p:=by
  have h_prim: (ZMod.stdAddChar:AddChar (ZMod p) ℂ).IsPrimitive:=
    ZMod.isPrimitive_stdAddChar p
  have h_card: (Fintype.card (ZMod p) : ℂ) = p:=by
    rw [ZMod.card]
  have h1:gaussSum χ (ZMod.stdAddChar (N:=p)) *
      gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹= (p:ℂ) :=by
    rw [← h_card];exact gaussSum_mul_gaussSum_eq_card hχ h_prim
  have h2:=mul_gaussSum_inv_eq_gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p))
  have h_neg_unit:IsUnit (-1:ZMod p) :=isUnit_one.neg
  have h_sq:χ (-1) * χ (-1) = 1:=by
    rw [← map_mul,show (-1:ZMod p) * -1=1 from by ring,MulChar.map_one]
  have h_ne:χ (-1) ≠ 0:=fun h => by
    rw [h,mul_zero] at h_sq;exact zero_ne_one h_sq
  have h_inv_neg_one:χ⁻¹ (-1) = χ (-1) :=by
    have h_inv_mul:χ⁻¹ (-1) * χ (-1) = 1:=by
      rw [← MulChar.mul_apply,MulChar.inv_mul,MulChar.one_apply h_neg_unit]
    exact mul_right_cancel₀ h_ne (h_inv_mul.trans h_sq.symm)
  rw [h_inv_neg_one] at h2
  have h3:χ (-1) * (gaussSum χ (ZMod.stdAddChar (N:=p)) *
      gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹) = χ (-1) * p:=by rw [h1]
  rw [show χ (-1) * (gaussSum χ (ZMod.stdAddChar (N:=p)) *
        gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹) =
      gaussSum χ (ZMod.stdAddChar (N:=p)) *
        (χ (-1) * gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹) from by ring,h2] at h3
  exact h3
theorem DirichletCharacter.isPrimitive_of_ne_one
    {χ:DirichletCharacter ℂ p} (hχ:χ ≠ 1) : χ.IsPrimitive:=by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level with h | h
  · exact absurd ((DirichletCharacter.factorsThrough_one_iff χ).mp
      (h ▸ χ.factorsThrough_conductor)) hχ
  · exact h

end GaussSum
end KummerCriterion
end
end Module9

-- Source: KummerCriterion.GaussSum.SignInvariant.BlockDeterminant
section Module12
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]

@[simp] theorem dirichletCharacter_apply_zero (χ:DirichletCharacter ℂ p) :
    χ (0:ZMod p) = 0:=
  MulChar.map_zero χ

end SignInvariant
end KummerCriterion
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]

end SignInvariant
end KummerCriterion
end
end
end Module12
-- Source: KummerCriterion.ZetaFactorisation.Basic
section Module13
noncomputable section
open NumberField
open Polynomial
open scoped Topology nonZeroDivisors
namespace KummerCriterion
section ZetaFactorisation

variable (p:ℕ) [hp:Fact p.Prime]
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
lemma qH:Nat.card (DirichletCharacter ℂ p) = p-1:=by
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_prime hp.1]
noncomputable def q0 (ℓ:ℕ) : Ideal ℤ :=
  Ideal.span ({(ℓ:ℤ)} : Set ℤ)
noncomputable def qb (ℓ:ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (q0 ℓ) (𝓞 K)
noncomputable def qi:Finset (DirichletCharacter ℂ p) :=by
  classical
  exact Finset.univ.filter fun χ => χ.Even ∧ χ ≠ 1
noncomputable def qI (ℓ:ℕ) (s:ℂ) : ℂ:=
  Finset.prod (qi (p:=p)) fun χ =>
    (1-χ (ℓ:ZMod p) * (ℓ:ℂ) ^ (-s))
noncomputable def qm (ℓ:ℕ) (s:ℂ) : ℂ:=
  Finset.prod (qb K ℓ) fun P => (1- (Ideal.absNorm P :ℂ) ^ (-s))
noncomputable def r1 (s:ℂ) : ℂ:=
  Finset.prod (qi (p:=p)) fun χ => DirichletCharacter.LFunction χ s
noncomputable def rR:𝓞 K:=
  (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
lemma sz {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : p.Coprime ℓ :=
  (Nat.coprime_primes hp.out (Fact.out:ℓ.Prime)).mpr (Ne.symm hℓp)
noncomputable def qx (ℓ:ℕ) [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : (ZMod p)ˣ:=
  ZMod.unitOfCoprime ℓ (sz (p:=p) hℓp).symm
noncomputable def q4 (ℓ:ℕ) [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : ℕ:=
  orderOf (qx (p:=p) ℓ hℓp)
noncomputable def rd (ℓ:ℕ) [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : ℕ:=
  Nat.card (DirichletCharacter ℂ p) / q4 (p:=p) ℓ hℓp
lemma xl {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    q4 (p:=p) ℓ hℓp ∣ Nat.card (DirichletCharacter ℂ p) :=by
  rw [qH (p:=p)]
  simpa [q4,ZMod.card_units p] using
    (orderOf_dvd_card (x:=qx (p:=p) ℓ hℓp))
lemma xm {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    rd (p:=p) ℓ hℓp*q4 (p:=p) ℓ hℓp=
      Nat.card (DirichletCharacter ℂ p) :=
  Nat.div_mul_cancel (xl (p:=p) hℓp)
lemma zG (d:ℕ) (hd:0 < d) (T:ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d (1:ℂ),(1-ζ*T) = 1-T^d:=by
  by_cases hT:T=0
  · subst hT
    simp [zero_pow hd.ne']
  · have hζ:IsPrimitiveRoot (Complex.exp (2*Real.pi*Complex.I/d)) d :=
      Complex.isPrimitiveRoot_exp d hd.ne'
    have hcard: (Polynomial.nthRootsFinset d (1:ℂ)).card=d:=hζ.card_nthRootsFinset
    have hpoly:Polynomial.X^d-1= ∏ ζ ∈ Polynomial.nthRootsFinset d (1:ℂ),
        (Polynomial.X-Polynomial.C ζ) :=Polynomial.X_pow_sub_one_eq_prod hd hζ
    have heval:=congrArg (Polynomial.eval T⁻¹) hpoly
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_prod,Polynomial.eval_C] at heval
    have key: ∀ ζ:ℂ,(1-ζ*T) = T* (T⁻¹-ζ) :=fun ζ => by field_simp
    rw [Finset.prod_congr rfl (fun ζ _=> key ζ),Finset.prod_mul_distrib,
      Finset.prod_const,hcard,← heval]
    have hTT:T^d*T⁻¹^d=1:=by rw [← mul_pow,mul_inv_cancel₀ hT,one_pow]
    linear_combination hTT
lemma _root_.IsPrimitiveRoot.pow_isPrimitiveRoot_div_gcd
    {M:Type*} [CommMonoid M] {n:ℕ} (hn:0 < n) (a:ℕ)
    {ω:M} (hω:IsPrimitiveRoot ω n) :
    IsPrimitiveRoot (ω^a) (n/n.gcd a) :=by
  set d :=n/n.gcd a with hd_def
  set c :=n.gcd a with hc_def
  have hc_dvd_n:c ∣ n:=Nat.gcd_dvd_left n a
  have hc_dvd_a:c ∣ a:=Nat.gcd_dvd_right n a
  have hc_mul_d:c*d=n:=Nat.mul_div_cancel' hc_dvd_n
  have hc_pos:0 < c:=Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨a',ha'⟩ :=hc_dvd_a
  have ha'_cop:a'.Coprime d :=by
    have key:c*Nat.gcd a' d =c*1:=by
      rw [mul_one]
      calc c *Nat.gcd a' d
          = (c*a').gcd (c*d) := (Nat.gcd_mul_left c a' d).symm
        _=a.gcd n :=by rw [← ha',hc_mul_d]
        _=c:=by rw [Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_left hc_pos key
  have hω_c:IsPrimitiveRoot (ω^c) d :=hω.pow hn hc_mul_d.symm
  rw [ha',pow_mul]
  exact hω_c.pow_of_coprime _ ha'_cop
lemma wm {n:ℕ} (hn:0 < n) (a:ℕ)
    {ω:ℂ} (hω:IsPrimitiveRoot ω n) (T:ℂ) :
    ∏ k ∈ Finset.range n,(1-ω^ (k*a) * T) =
      (1-T^ (n/n.gcd a)) ^ n.gcd a :=by
  classical
  set d :=n/n.gcd a with hd_def
  set c :=n.gcd a with hc_def
  have hc_dvd_n:c ∣ n:=Nat.gcd_dvd_left n a
  have hc_dvd_a:c ∣ a:=Nat.gcd_dvd_right n a
  have hc_mul_d:c*d=n:=Nat.mul_div_cancel' hc_dvd_n
  have hc_pos:0 < c:=Nat.gcd_pos_of_pos_left _ hn
  have hd_pos:0 < d:=Nat.div_pos (Nat.le_of_dvd hn hc_dvd_n) hc_pos
  have hd_dvd_n:d ∣ n:= ⟨c,by rw [mul_comm];exact hc_mul_d.symm⟩
  have hω_a_prim:IsPrimitiveRoot (ω^a) d :=
    IsPrimitiveRoot.pow_isPrimitiveRoot_div_gcd hn a hω
  have h_period: ∀ k:ℕ,ω^ (k*a) = ω^ ((k%d) * a) :=by
    intro k
    have hkd:k=d* (k/d) + k%d:= (Nat.div_add_mod k d).symm
    have h_da:ω^ ((k/d) * (d*a)) = 1:=by
      obtain ⟨a',ha'⟩ :=hc_dvd_a
      rw [ha',show (k/d) * (d* (c*a')) = (k/d) * a'* (c*d) from by ring,hc_mul_d]
      exact (hω.pow_eq_one_iff_dvd _).mpr ⟨(k/d) * a',mul_comm _ _⟩
    conv_lhs=> rw [hkd]
    rw [show (d* (k/d) + k%d) * a= (k%d) * a+ (k/d) * (d*a) from by ring,pow_add,
      h_da,mul_one]
  rw [show (∏ k ∈ Finset.range n,(1-ω^ (k*a) * T)) =
      ∏ k ∈ Finset.range n,(1-ω^ ((k%d) * a) * T) from
    Finset.prod_congr rfl (fun k _=> by rw [← h_period k])]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g:=fun k :ℕ=> k %d) (t:=Finset.range d)
    (fun k _=> Finset.mem_range.mpr (Nat.mod_lt _ hd_pos))]
  have h_inner: ∀ j ∈ Finset.range d,
      (∏ k ∈ (Finset.range n).filter (fun k => k %d=j),(1-ω^ ((k%d) * a) * T)) =
      (1-ω^ (j*a) * T) ^ c:=by
    intro j hj
    have h_rewrite: ∀ k ∈ (Finset.range n).filter (fun k => k %d=j),
        (1-ω^ ((k%d) * a) * T) = (1-ω^ (j*a) * T) :=fun k hk=> by
      rw [Finset.mem_filter] at hk;rw [hk.2]
    rw [Finset.prod_congr rfl h_rewrite,Finset.prod_const]
    congr 1
    rw [Finset.mem_range] at hj
    obtain ⟨c',hcd'⟩ :=hd_dvd_n
    have hc_eq:c=c':=by
      have hd_mul:d*c=n:=by rw [mul_comm,hc_mul_d]
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hd_mul,hcd'])
    rw [hc_eq]
    have hset: (Finset.range n).filter (fun k => k %d=j) =
        (Finset.range c').image (fun m => j +m*d) :=by
      ext k
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
      refine ⟨fun ⟨hk_lt,hk_mod⟩ => ?_,?_⟩
      · have hk_dec:k=j+ (k/d) * d:=by
          have h1:k=d* (k/d) + k%d:= (Nat.div_add_mod k d).symm
          rw [hk_mod,mul_comm d (k/d)] at h1
          omega
        refine ⟨k/d,?_,hk_dec.symm⟩
        have h_lt_cd: (k/d) * d < c'*d:=by
          have h_le: (k/d) * d ≤ k:=Nat.div_mul_le_self k d
          rw [mul_comm c' d,← hcd'];omega
        exact Nat.lt_of_mul_lt_mul_right h_lt_cd
      · rintro ⟨m,hm_lt,rfl⟩
        refine ⟨?_,?_⟩
        · rw [hcd',mul_comm];nlinarith
        · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
    rw [hset,Finset.card_image_of_injective _ (fun x y hxy=> by simp at hxy;omega),
      Finset.card_range]
  rw [Finset.prod_congr rfl h_inner,Finset.prod_pow]
  congr 1
  have h_inj:Set.InjOn (fun j :ℕ=> (ω^a) ^ j) ↑(Finset.range d) :=by
    intro x hx y hy hxy
    simp only [Finset.coe_range,Set.mem_Iio] at hx hy
    exact hω_a_prim.pow_inj hx hy hxy
  have h_image:Finset.image (fun j :ℕ=> (ω^a) ^ j) (Finset.range d) =
      Polynomial.nthRootsFinset d (1:ℂ) :=by
    apply Finset.eq_of_subset_of_card_le
    · intro ζ hζ
      simp only [Finset.mem_image,Finset.mem_range] at hζ
      obtain ⟨j,_,rfl⟩ :=hζ
      rw [Polynomial.mem_nthRootsFinset hd_pos,← pow_mul,mul_comm j d,pow_mul,
        hω_a_prim.pow_eq_one,one_pow]
    · rw [hω_a_prim.card_nthRootsFinset,Finset.card_image_of_injOn h_inj,Finset.card_range]
  calc ∏ j ∈ Finset.range d,(1-ω^ (j*a) * T)
      = ∏ j ∈ Finset.range d,(1- (ω^a) ^ j*T) :=by
        refine Finset.prod_congr rfl (fun j _=> ?_)
        rw [← pow_mul,mul_comm a j]
    _= ∏ ζ ∈ Finset.image (fun j :ℕ=> (ω^a) ^ j) (Finset.range d),(1-ζ*T) :=by
        rw [Finset.prod_image h_inj]
    _= ∏ ζ ∈ Polynomial.nthRootsFinset d (1:ℂ),(1-ζ*T) :=by rw [h_image]
    _=1-T^d:=zG d hd_pos T
lemma qs {ℓ:ℕ} [Fact ℓ.Prime] {P:Ideal (𝓞 K)} :
    P ∈ qb K ℓ ↔ P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=by
  have: (q0 ℓ).IsMaximal:=Int.ideal_span_isMaximal_of_prime ℓ
  have hne: (q0 ℓ) ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  exact IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 K)
lemma zC:
    Algebra.adjoin ℤ ({rR (p:=p) (K:=K)} : Set (𝓞 K)) = ⊤ :=by
  exact IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (IsCyclotomicExtension.zeta_spec p ℚ K)
lemma y6:
    RingOfIntegers.exponent (rR (p:=p) (K:=K)) = 1:=
  RingOfIntegers.exponent_eq_one_iff.mpr (zC (p:=p) (K:=K))
lemma z4 {ℓ:ℕ} [Fact ℓ.Prime] :
    ¬ ℓ ∣ RingOfIntegers.exponent (rR (p:=p) (K:=K)) :=by
  rw [y6]
  exact Nat.Prime.not_dvd_one (Fact.out:ℓ.Prime)
noncomputable def uQ (ℓ:ℕ) [Fact ℓ.Prime] :
  Ideal.primesOver (q0 ℓ) (𝓞 K) ≃
      RingOfIntegers.monicFactorsMod (θ:=rR (p:=p) (K:=K)) (p:=ℓ) :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    (K:=K) (θ:=rR (p:=p) (K:=K))
    (p:=ℓ) (z4 (p:=p) (K:=K) (ℓ:=ℓ))
lemma zt:
    map (Int.castRingHom (ZMod p))
        (minpoly ℤ (rR (p:=p) (K:=K))) =
      (X-1) ^ (p-1) :=by
  have hmin:minpoly ℤ (rR (p:=p) (K:=K)) = cyclotomic p ℤ:=by
    rw [rR,← NumberField.RingOfIntegers.minpoly_coe]
    exact (Polynomial.cyclotomic_eq_minpoly (IsCyclotomicExtension.zeta_spec p ℚ K)
      hp.out.pos).symm
  rw [hmin,Polynomial.map_cyclotomic_int]
  have h1: (cyclotomic p (ZMod p)) * (X-1) = X^p-1:=
    cyclotomic_prime_mul_X_sub_one (ZMod p) p
  have h2: (X-1: (ZMod p)[X]) ^ p=X^p-1:=by
    rw [sub_pow_char_of_commute p (Commute.one_right X)]
    ring
  have hne: (X-1: (ZMod p)[X]) ≠ 0:=X_sub_C_ne_zero 1
  have hpow: (X-1: (ZMod p)[X]) ^ p= (X-1) ^ (p-1) * (X-1) :=by
    have hpos:0 < p:=hp.out.pos
    rw [← pow_succ]
    congr 1
    omega
  refine mul_right_cancel₀ hne ?_
  rw [← hpow,h2,← h1]
lemma zK:
    (RingOfIntegers.monicFactorsMod (θ:=rR (p:=p) (K:=K)) (p:=p)).card=1:=by
  classical
  unfold RingOfIntegers.monicFactorsMod
  rw [zt (p:=p) (K:=K)]
  have hirr:Irreducible (X-1: (ZMod p)[X]) :=
    irreducible_X_sub_C 1
  rw [hirr.normalizedFactors_pow,Multiset.toFinset_replicate]
  have hp_pos:p-1 ≠ 0:=Nat.sub_ne_zero_of_lt hp.out.one_lt
  simp [hp_pos]
lemma sE:
    (Ideal.primesOver (q0 p) (𝓞 K)).ncard=1:=by
  classical
  rw [← zK (p:=p) (K:=K),
    ← Nat.card_coe_set_eq,Nat.card_congr (uQ (p:=p) (K:=K) p),
    Nat.card_eq_finsetCard]
lemma s3 (P:Ideal (𝓞 K))
    (hP:P ∈ Ideal.primesOver (q0 p) (𝓞 K)) :
    P.inertiaDeg ℤ =1:=by
  have:P.IsPrime:=hP.1
  have:P.LiesOver (Ideal.span {(p:ℤ)}) :=by
    simpa [q0] using hP.2
  simpa [q0] using IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime p K P
lemma rv {ℓ:ℕ} [Fact ℓ.Prime]
    (hℓp:ℓ ≠ p) (P:Ideal (𝓞 K))
    (hP:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K)) :
    P.inertiaDeg ℤ =q4 (p:=p) ℓ hℓp:=by
  have:P.IsPrime:=hP.1
  have:P.LiesOver (Ideal.span {(ℓ:ℤ)}) :=hP.2
  have hcop: ¬ ℓ ∣ p:=fun h => hℓp ((Nat.prime_dvd_prime_iff_eq
    (Fact.out:ℓ.Prime) hp.out).mp h)
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd ℓ K P hcop]
  unfold q4 qx
  rw [← orderOf_units]
  rfl
lemma un {ℓ:ℕ} [Fact ℓ.Prime]
    (hℓp:ℓ ≠ p) (P:Ideal (𝓞 K))
    (hP:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K)) :
    P.ramificationIdx ℤ =1:=by
  have:P.IsPrime:=hP.1
  have:P.LiesOver (Ideal.span {(ℓ:ℤ)}) :=hP.2
  have hcop: ¬ ℓ ∣ p:=fun h => hℓp ((Nat.prime_dvd_prime_iff_eq
    (Fact.out:ℓ.Prime) hp.out).mp h)
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ K P hcop
end ZetaFactorisation
end KummerCriterion
end
end Module13
-- Source: KummerCriterion.HMinus.ClassNumberFormula
section Module14
noncomputable section
open NumberField
open scoped BigOperators
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
theorem hPlus_formula:
    (hPlus K :ℝ) =
      NumberField.dedekindZeta_residue (oMR K) *
        (((Units.torsionOrder (oMR K) : ℝ) *
            Real.sqrt |discr (oMR K)|) /
          (2^InfinitePlace.nrRealPlaces (oMR K) *
            (2*Real.pi) ^ InfinitePlace.nrComplexPlaces (oMR K) *
              Units.regulator (oMR K))) :=by
  let L :=oMR K
  let A :ℝ:=
    2^InfinitePlace.nrRealPlaces L *
      (2*Real.pi) ^ InfinitePlace.nrComplexPlaces L *Units.regulator L
  let B :ℝ:= (Units.torsionOrder L :ℝ) * Real.sqrt |discr L|
  have hA_pos:0 < A:=by
    dsimp [A]
    refine mul_pos ?_ (Units.regulator_pos L)
    exact mul_pos (pow_pos (by positivity) _) (pow_pos (by positivity) _)
  have hA:A ≠ 0:=hA_pos.ne'
  have hB_pos:0 < B:=by
    dsimp [B]
    refine mul_pos ?_ ?_
    · exact_mod_cast Units.torsionOrder_pos L
    · exact Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero L)))
  calc
    (hPlus K :ℝ) = ((A* (hPlus K :ℝ)) / B) * (B/A) :=by
      field_simp [hA,hB_pos.ne']
    _=NumberField.dedekindZeta_residue L * (B/A) :=by
          dsimp [A,B,L]
          rw [NumberField.dedekindZeta_residue_def,KummerCriterion.hPlus,NumberField.classNumber]
    _=NumberField.dedekindZeta_residue L *
          (((Units.torsionOrder L :ℝ) * Real.sqrt |discr L|) /
            (2^InfinitePlace.nrRealPlaces L *
              (2*Real.pi) ^ InfinitePlace.nrComplexPlaces L *Units.regulator L)) :=by
          simp [A,B]
omit [IsCMField K] in
lemma wF:
    NumberField.InfinitePlace.nrComplexPlaces (oMR K) = 0:=
  NumberField.IsTotallyReal.nrComplexPlaces_eq_zero
      (K:=oMR K)
lemma uR:
    NumberField.InfinitePlace.nrRealPlaces (oMR K) = (p-1) / 2:=by
  let L :=oMR K
  calc
    NumberField.InfinitePlace.nrRealPlaces L =Module.finrank ℚ L:=by
      rw [← NumberField.IsTotallyReal.finrank (K:=L)]
    _= (p-1) / 2:=by
      rw [uz (p:=p) (K:=K)]
lemma wz:
    2^NumberField.InfinitePlace.nrRealPlaces (oMR K) *
        (2*Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces
          (oMR K) =
      2^ ((p-1) / 2:ℕ) :=by
  rw [wF (K:=K),pow_zero,mul_one,
    uR (p:=p) (K:=K)]
omit [IsCMField K] in
lemma wq
    (x:NumberField.Units.torsion (oMR K)) :
    (x: (𝓞 (oMR K))ˣ) = 1 ∨
      (x: (𝓞 (oMR K))ˣ) = -1:=by
  let L :=oMR K
  let φ :L →+*ℂ:=Classical.choice inferInstance
  let hφ:ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  let u : (𝓞 L)ˣ:=x
  let r :ℝ:=hφ.embedding (u:L)
  have hur: ((r:ℂ)) = φ (u:L) :=
    hφ.coe_embedding_apply (u:L)
  have hu_fin:IsOfFinOrder u := (CommGroup.mem_torsion u).1 x.prop
  obtain ⟨n,hn,hu_pow⟩ :=isOfFinOrder_iff_pow_eq_one.mp hu_fin
  have hnorm: ‖φ (u:L)‖ = 1:=
    Complex.norm_eq_one_of_pow_eq_one
      (by simpa [map_pow] using congrArg (fun z : (𝓞 L)ˣ=> φ (z:L)) hu_pow)
      (Nat.ne_of_gt hn)
  have hr_norm: ‖(r:ℂ)‖ = 1:=by
    rwa [← hur] at hnorm
  have hr_abs: |r| = 1:=by
    simpa [Complex.norm_real] using hr_norm
  have hr_sq:r^2=1:=by
    have hsquare:=congrArg (fun t :ℝ=> t ^2) hr_abs
    simpa [sq_abs] using hsquare
  rcases sq_eq_one_iff.mp hr_sq with hr | hr
  · left
    apply NumberField.Units.coe_injective (K:=L)
    apply φ.injective
    simpa [hr] using hur.symm
  · right
    apply NumberField.Units.coe_injective (K:=L)
    apply φ.injective
    simpa [hr] using hur.symm
omit [IsCMField K] in
lemma xc:
    Units.torsionOrder (oMR K) = 2:=by
  let L :=oMR K
  classical
  let:=Fintype.ofFinite (Units.torsion L)
  rw [Units.torsionOrder,Nat.card_eq_fintype_card]
  refine Finset.card_eq_two.2
    ⟨1,⟨-1,neg_one_mem_torsion⟩,by simp [← Subtype.coe_ne_coe],
      Finset.ext fun x ↦ ⟨fun _ ↦ ?_,fun _ ↦ Finset.mem_univ _⟩⟩
  rw [Finset.mem_insert,Finset.mem_singleton,← Subtype.val_inj,← Subtype.val_inj]
  exact wq (K:=K) x
lemma xp:
    Units.rank K = (p-3) / 2:=by
  let L :=oMR K
  rw [← NumberField.IsCMField.units_rank_eq_units_rank (K:=K),Units.rank]
  calc
    Fintype.card (NumberField.InfinitePlace L) - 1
        =NumberField.InfinitePlace.nrRealPlaces L -1:=by
            rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
              NumberField.IsTotallyReal.nrComplexPlaces_eq_zero,add_zero]
    _=Module.finrank ℚ L-1:=by
          rw [← NumberField.IsTotallyReal.finrank (K:=L)]
    _= (p-1) / 2-1:=by
          rw [uz (p:=p) (K:=K)]
    _= (p-3) / 2:=by omega
omit [IsCMField K] in
lemma zu (hp_odd':p ≠ 2) :
    IsCyclotomicExtension.zeta p ℚ K ∉ oMR K :=by
  classical
  let ζ :K:=IsCyclotomicExtension.zeta p ℚ K
  have hζ:IsPrimitiveRoot ζ p:=IsCyclotomicExtension.zeta_spec p ℚ K
  intro hmem
  have hfix:= (NumberField.mem_maximalRealSubfield_iff (K:=K) ζ).mp hmem
  let φ :K →+*ℂ:=Classical.choice inferInstance
  have hstar:star (φ ζ) = φ ζ :=hfix φ
  have hpow: (φ ζ) ^ p=1:=by
    simpa [map_pow] using congrArg φ hζ.pow_eq_one
  have hnorm: ‖φ ζ‖ = 1:=
    Complex.norm_eq_one_of_pow_eq_one hpow hp.out.ne_zero
  have him: (φ ζ).im=0:=by
    simpa [RCLike.star_def] using (Complex.conj_eq_iff_im.mp hstar)
  let r :ℝ:= (φ ζ).re
  have hreal:φ ζ= (r:ℂ) :=by
    apply Complex.ext <;> simp [r,him]
  rw [hreal] at hnorm
  have hr_abs: |r| = 1:=by
    simpa [Complex.norm_real] using hnorm
  have hr_sq:r^2=1:=by
    have hsquare:=congrArg (fun t :ℝ=> t ^2) hr_abs
    simpa [sq_abs] using hsquare
  rcases sq_eq_one_iff.mp hr_sq with hr | hr
  · have hφζ:φ ζ=1:=by
      calc
        φ ζ = (r:ℂ) :=hreal
        _= (1:ℂ) :=by simp [hr]
    have hζeq:ζ=1:=φ.injective <| by simpa using hφζ
    exact (hζ.ne_one hp.out.one_lt) hζeq
  · have hφζ:φ ζ= -1:=by
      calc
        φ ζ = (r:ℂ) :=hreal
        _= (-1:ℂ) :=by simp [hr]
    have hpo:Odd p :=hp.out.odd_of_ne_two hp_odd'
    have: ((-1:ℂ) ^ p) = 1:=by simpa [hφζ] using hpow
    have hneg: (-1:ℂ) = 1:=by simpa [Odd.neg_one_pow hpo] using this
    have hneq: (-1:ℂ) ≠ 1:=by norm_num
    exact hneq hneg
omit [IsCMField K] in
lemma uA (hp_odd':p ≠ 2) :
    (((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K) ∉
      Set.range (algebraMap (oMR K) K) :=by
  rintro ⟨x,hx⟩
  have hxmem: (algebraMap (oMR K) K x) ∈
      oMR K :=x.2
  have hzmem: (((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K) ∈
      oMR K :=by
    simpa [hx] using hxmem
  exact zu (p:=p) (K:=K) hp_odd' hzmem
omit [IsCMField K] in
lemma zJ (hp_odd':p ≠ 2) :
    (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ∉
      Set.range (algebraMap (𝓞 (oMR K)) (𝓞 K)) :=by
  rintro ⟨x,hx⟩
  apply uA (p:=p) (K:=K) hp_odd'
  refine ⟨(x:oMR K),?_⟩
  exact congrArg (fun y :𝓞 K=> (y:K)) hx
lemma we (hp_odd':p ≠ 2) :
    Algebra.adjoin (oMR K)
      ({(((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K)} : Set K) = ⊤ :=by
  let L :IntermediateField (oMR K) K :=
    IntermediateField.adjoin (oMR K)
      ({(((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K)} : Set K)
  have hL:L= ⊤ :=by
    have hprime:Nat.Prime (Module.finrank (oMR K) K) :=by
      simpa [sg (K:=K)] using Nat.prime_two
    have hsimple:=
      ((IntermediateField.isSimpleOrder_of_finrank_prime (oMR K) K
          hprime).eq_bot_or_eq_top L)
    refine hsimple.resolve_left ?_
    intro hbot
    have hzeta_mem: (((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K) ∈ L:=
      IntermediateField.subset_adjoin _ _ (by simp)
    rw [hbot,IntermediateField.mem_bot] at hzeta_mem
    exact uA (p:=p) (K:=K) hp_odd' hzeta_mem
  have hzeta_alg:IsAlgebraic (oMR K)
      ((((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) : K)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact Algebra.adjoin_eq_top_of_primitive_element hzeta_alg hL
omit [IsCMField K] in
lemma yb (hp_odd':p ≠ 2) :
    IsUnit (1+ ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K)) :=by
  have h :=
    (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger_isPrimitiveRoot.geom_sum_isUnit
      hp.out.two_le (Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two hp_odd'))
  simpa [Finset.sum_range_succ] using h
omit [IsCMField K] in
lemma si:
    (((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) ^ (p-1) *
        (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) = 1:=
  rQ p K
omit [IsCMField K] in
lemma uB:
    (((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) *
        (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger^ (p-1) : 𝓞 K) = 1:=by
  simpa [mul_comm] using si (p:=p) (K:=K)
omit [IsCMField K] in
lemma xS (hp_odd':p ≠ 2) :
    IsUnit (1+ ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) ^ (p-1)) :=by
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  have hzeta_unit:IsUnit (ζi^ (p-1) : 𝓞 K) :=by
    simpa using! (IsCyclotomicExtension.zeta_spec p ℚ K).unit'.isUnit.pow (p-1)
  have hmul: (ζi^ (p-1) : 𝓞 K) * (1+ζi) = 1+ζi^ (p-1) :=by
    rw [mul_add,mul_one,si (p:=p) (K:=K)]
    ring
  rw [← hmul]
  exact hzeta_unit.mul (yb (p:=p) (K:=K) hp_odd')
lemma s2:
    (algebraMap (𝓞 (oMR K)) (𝓞 K)) (piPlus p K) =
      (2:𝓞 K) - (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger-
        (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger^ (p-1) :=by
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  rw [ww]
  have hconj:NumberField.IsCMField.ringOfIntegersComplexConj K (ζi-1) =
      ζi^ (p-1) - 1:=by
    rw [map_sub,map_one,rT]
  calc
    (ζi-1) * NumberField.IsCMField.ringOfIntegersComplexConj K (ζi-1)
        = (ζi-1) * (ζi^ (p-1) - 1) :=by rw [hconj]
    _=ζi*ζi^ (p-1) - ζi-ζi^ (p-1) + 1:=by
          ring
    _= (2:𝓞 K) - ζi-ζi^ (p-1) :=by
          rw [uB (p:=p) (K:=K)]
          ring_nf
lemma z0:
    Polynomial.aeval (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
      (Polynomial.X^2+Polynomial.C (piPlus p K-2) * Polynomial.X+1:
        Polynomial (𝓞 (oMR K))) = 0:=by
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  have hcalc:
      ζi^2+ (((2:𝓞 K) - ζi-ζi^ (p-1)) - 2) * ζi+1=0:=by
    calc
      ζi^2+ (((2:𝓞 K) - ζi-ζi^ (p-1)) - 2) * ζi+1
          = -(ζi^ (p-1) * ζi) + 1:=by ring
      _=0:=by
            rw [si (p:=p) (K:=K)]
            norm_num
  simpa [Polynomial.aeval_def,s2,
    pow_two,map_sub,add_assoc,add_left_comm,add_comm,mul_assoc,mul_left_comm,mul_comm]
    using! hcalc
lemma vv (hp_odd':p ≠ 2) :
    minpoly (𝓞 (oMR K))
        ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) =
      (Polynomial.X^2+Polynomial.C (piPlus p K-2) * Polynomial.X+1:
        Polynomial (𝓞 (oMR K))) :=by
  let A :=𝓞 (oMR K)
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  have hint:IsIntegral A ζi:=IsIntegralClosure.isIntegral A K ζi
  have hdeg:
      (Polynomial.X^2+Polynomial.C (piPlus p K-2) * Polynomial.X+1:
          Polynomial A).degree ≤
        (minpoly A ζi).degree:=by
    have hnatdeg:2 ≤ (minpoly A ζi).natDegree:=
      (minpoly.two_le_natDegree_iff hint).2
        (zJ (p:=p) (K:=K) hp_odd')
    have hpoly_deg:
        (Polynomial.X^2+Polynomial.C (piPlus p K-2) * Polynomial.X+1:
          Polynomial A).degree=2:=by
      simpa [one_mul,Polynomial.C_1] using
        (Polynomial.degree_quadratic
          (R:=A)
          (a:= (1:A))
          (b:=piPlus p K-2)
          (c:= (1:A))
          one_ne_zero)
    rw [hpoly_deg,Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact_mod_cast hnatdeg
  symm
  refine IsIntegrallyClosed.minpoly.unique (R:=A) (S:=𝓞 K) (s:=ζi) ?_ ?_ ?_
  · simpa [Polynomial.C_1] using
      (Polynomial.isMonicOfDegree_add_add_two (a:=piPlus p K-2) (b:= (1:A))).monic
  · exact z0 (p:=p) (K:=K)
  · intro Q hQ hQroot
    exact hdeg.trans (minpoly.min (A:=A) (x:=ζi) hQ hQroot)
lemma ud (hp_odd':p ≠ 2) :
    Polynomial.aeval (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
      (Polynomial.derivative
        (minpoly (𝓞 (oMR K))
          ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K))) =
      ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) -
        (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger^ (p-1) :=by
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  have htwo:
      (algebraMap (𝓞 (oMR K)) (𝓞 K)) 2 = (2:𝓞 K) :=by
    simpa using map_natCast (algebraMap (𝓞 (oMR K)) (𝓞 K)) 2
  rw [vv (p:=p) (K:=K) hp_odd']
  simpa [Polynomial.aeval_def,s2,
    map_sub,htwo,add_assoc,add_left_comm,add_comm,mul_assoc,mul_left_comm,
    mul_comm] using
    (show ((1+1:𝓞 K) * ζi) + (((2:𝓞 K) - ζi-ζi^ (p-1)) - 2) =
        ζi-ζi^ (p-1) by ring)
omit [IsCMField K] in
lemma wh (hp_odd':p ≠ 2) :
    Ideal.span
        ({((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:𝓞 K) -
            (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger^ (p-1)} :
          Set (𝓞 K)) =
      qt p K:=by
  let ζi:𝓞 K:= (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  rw [qt]
  have hcalc:
      (ζi-1) * (1+ζi^ (p-1)) = ζi-ζi^ (p-1) :=by
    have hmul:ζi*ζi^ (p-1) = 1:=uB (p:=p) (K:=K)
    calc
      (ζi-1) * (1+ζi^ (p-1)) = ζi-1+ (ζi*ζi^ (p-1) - ζi^ (p-1)) :=by
        ring
      _=ζi-ζi^ (p-1) :=by
        rw [hmul]
        ring
  rw [← hcalc,Ideal.span_singleton_mul_right_unit]
  exact xS (p:=p) (K:=K) hp_odd'
lemma w4 (hp_odd':p ≠ 2) :
    differentIdeal (𝓞 (oMR K)) (𝓞 K) = qt p K:=by
  let A :=𝓞 (oMR K)
  let B :=𝓞 K
  let PPlus:Ideal A :=qX p K
  let P :Ideal B :=qt p K
  have hPPlus0:PPlus ≠ ⊥ :=by
    intro hbot
    have hmap:Ideal.map (algebraMap A B) PPlus=P^2:=by
      simpa [A,B,PPlus,P] using sf (p:=p) (hp_odd:=hp_odd') (K:=K)
    rw [hbot,Ideal.map_bot] at hmap
    exact (pow_ne_zero 2 (v3 p K)) hmap.symm
  have hle:differentIdeal A B ≤ P:=by
    have:PPlus.IsMaximal:=Ideal.IsPrime.isMaximal inferInstance hPPlus0
    have hdiv:P ∣ differentIdeal A B:=by
      have hpow:P^2 ∣ Ideal.map (algebraMap A B) PPlus:=by
        rw [sf (p:=p) (hp_odd:=hp_odd') (K:=K)]
      simpa [A,B,P,PPlus] using
        (pow_sub_one_dvd_differentIdeal (A:=A) (B:=B) (p:=PPlus) P 2 hPPlus0 hpow)
    exact Ideal.dvd_iff_le.mp hdiv
  have hmem:
      Polynomial.aeval (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
          (Polynomial.derivative
            (minpoly A ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger:B))) ∈
        differentIdeal A B:=
    aeval_derivative_mem_differentIdeal (A:=A)
      (K:=oMR K) (L:=K) (B:=B)
      ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger)
      (we (p:=p) (K:=K) hp_odd')
  have hP_le:P ≤ differentIdeal A B:=by
    change qt p K ≤ differentIdeal A B
    rw [← wh (p:=p) (K:=K) hp_odd']
    rw [Ideal.span_singleton_le_iff_mem]
    convert hmem using 1
    symm
    exact ud
      (p:=p) (K:=K) hp_odd'
  exact le_antisymm hle hP_le
lemma vE (hp_odd':p ≠ 2) :
    Ideal.absNorm (differentIdeal (𝓞 (oMR K)) (𝓞 K)) = p:=by
  rw [w4 (p:=p) (K:=K) hp_odd',
    qt]
  rw [Ideal.absNorm_span_singleton,
    (IsCyclotomicExtension.zeta_spec p ℚ K).norm_toInteger_sub_one_of_prime_ne_two' hp_odd']
  simp [Int.natAbs_natCast]
lemma xa (hp_odd':p ≠ 2) :
    (NumberField.discr (oMR K)).natAbs=p^ ((p-3) / 2) :=by
  let L :=oMR K
  have hmain:=NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    (K:=L) (𝒪:=𝓞 L) (L:=K) (𝒪':=𝓞 K)
  have hdiscrK: (NumberField.discr K).natAbs=p^ (p-2) :=by
    rw [IsCyclotomicExtension.Rat.discr_prime (p:=p) (K:=K)]
    simp [Int.natAbs_mul]
  have hfin:Module.finrank L K=2:=by
    simpa [L] using (sg (K:=K))
  have hp3:3 ≤ p:=by
    have hp2:2 ≤ p:=hp.out.two_le
    omega
  rw [hdiscrK,vE (p:=p)
      (K:=K) hp_odd'] at hmain
  have hmain2:p^ (p-2) = p* (NumberField.discr L).natAbs^2:=by
    conv_rhs=> rw [← hfin]
    exact hmain
  have hsq: (NumberField.discr L).natAbs^2=p^ (p-3) :=by
    have hmain':p*p^ (p-3) = p* (NumberField.discr L).natAbs^2:=by
      calc
        p*p^ (p-3) = p^ (p-2) :=by
          rw [show p -2= (p-3) + 1 by omega,pow_succ',mul_comm]
        _=p* (NumberField.discr L).natAbs^2:=hmain2
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmain'.symm
  have hpow: (p^ ((p-3) / 2)) ^ 2=p^ (p-3) :=by
    rcases hp.out.odd_of_ne_two hp_odd' with ⟨n,hn⟩
    have hdiv: (p-3) / 2=n-1:=by
      rw [hn,show 2 *n+1-3=2* (n-1) by omega,
        Nat.mul_div_right _ (by decide:0 < 2)]
    calc
      (p^ ((p-3) / 2)) ^ 2= (p^ (n-1)) ^ 2:=by rw [hdiv]
      _=p^ ((n-1) * 2) :=by rw [← pow_mul]
      _=p^ (p-3) :=by
            congr
            rw [hn]
            omega
  have hsq': (NumberField.discr L).natAbs^2= (p^ ((p-3) / 2)) ^ 2:=by
    rw [hpow,hsq]
  have:=congrArg Nat.sqrt hsq'
  simpa [Nat.sqrt_eq'] using this
lemma xK (hp_odd':p ≠ 2) :
    |((NumberField.discr (oMR K) : ℤ) : ℝ)| =
      (p:ℝ) ^ ((p-3) / 2) :=by
  have habs: (((NumberField.discr (oMR K)).natAbs:ℕ) : ℝ) =
      |((NumberField.discr (oMR K) : ℤ) : ℝ)| :=by
    convert
      (Nat.cast_natAbs (α:=ℝ) (NumberField.discr (oMR K))) using 1
    simp
  rw [← habs,xa (p:=p) (K:=K) hp_odd',Nat.cast_pow]
end KummerCriterion
end
end Module14
-- Source: KummerCriterion.HMinus.LValueReduction.Factors
section Module15
noncomputable section
open NumberField
namespace KummerCriterion
section Factors
variable (p:ℕ) [hp:Fact p.Prime]
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
def ql:ℂ:=
  (((((Units.torsionOrder (oMR K) : ℝ) *
      Real.sqrt |discr (oMR K)|) /
    (2^InfinitePlace.nrRealPlaces (oMR K) *
      (2*Real.pi) ^ InfinitePlace.nrComplexPlaces (oMR K) *
        Units.regulator (oMR K)) : ℝ) : ℂ))
lemma yL:
    ((hPlus K :ℕ) : ℂ) =
      ((NumberField.dedekindZeta_residue (oMR K) : ℝ) : ℂ) *
        ql (K:=K) :=by
  simpa [ql] using congrArg (fun x :ℝ=> (x:ℂ))
    (hPlus_formula (K:=K))
theorem vX (hp_odd':p ≠ 2) :
    ql (K:=K) =
      (((((2:ℝ) * Real.sqrt ((p:ℝ) ^ ((p-3) / 2))) /
        (2^ ((p-1) / 2:ℕ) * Units.regulator (oMR K)) : ℝ) :
        ℂ)) :=by
  rw [ql]
  congr 1
  rw [xc (K:=K),
    wz (p:=p) (K:=K),
    xK (p:=p) (K:=K) hp_odd']
  norm_num
end Factors
end KummerCriterion
end
end Module15
-- Source: KummerCriterion.LValueAtOne.ComplexBounds
section Module16
noncomputable section
open scoped BigOperators Topology
namespace KummerCriterion
section LValueAtOne
variable (p:ℕ) [hp:Fact p.Prime]
lemma sP {a:ZMod p} (ha:a ≠ 0) :
    (a.val/p:ℝ) ∈ Set.Ioo 0 1:=by
  have hp_pos:0 < p:=hp.out.pos
  have hval_pos:0 < a.val:=by
    by_contra h
    have hval_zero:a.val=0:=Nat.eq_zero_of_not_pos h
    exact ha <| (ZMod.val_eq_zero a).mp hval_zero
  refine Set.mem_Ioo.mpr ⟨?_,?_⟩
  · exact div_pos (Nat.cast_pos.mpr hval_pos) (Nat.cast_pos.mpr hp_pos)
  · exact (div_lt_one (Nat.cast_pos.mpr hp_pos)).2 <| Nat.cast_lt.mpr (ZMod.val_lt a)
lemma sj (t:ℝ) :
    (1:ℂ) - Complex.exp (t*Complex.I) =
      (2*Real.sin (t/2) : ℝ) *
        (Real.cos (t/2-Real.pi/2) + Real.sin (t/2-Real.pi/2) * Complex.I) :=by
  calc
    (1:ℂ) - Complex.exp (t*Complex.I)
        = ((1-Real.cos t :ℝ) : ℂ) + (-Real.sin t :ℝ) * Complex.I:=by
            rw [Complex.exp_ofReal_mul_I]
            simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    _= ((2*Real.sin (t/2) ^ 2:ℝ) : ℂ) +
          (-(2*Real.sin (t/2) * Real.cos (t/2)) : ℝ) * Complex.I:=by
            rw [show t =2* (t/2) by ring,Real.cos_two_mul,Real.sin_two_mul]
            have hsq:1- (2*Real.cos (t/2) ^ 2-1) = 2*Real.sin (t/2) ^ 2:=by
              nlinarith [Real.sin_sq_add_cos_sq (t/2)]
            rw [hsq]
            ring_nf
    _= (2*Real.sin (t/2) : ℝ) *
          (Real.cos (t/2-Real.pi/2) + Real.sin (t/2-Real.pi/2) * Complex.I) :=by
            simp [Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,sq]
            ring
lemma t0 (x r :ℝ) (hr₀:0 ≤ r) (hr₁:r < 1) :
    HasSum (fun n :ℕ=> (r^n/n) * Real.cos (2*Real.pi*x*n))
      (-Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖) :=by
  let z :ℂ:= (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)
  have hz: ‖z‖ < 1:=by
    have hexp: ‖Complex.exp (2*Real.pi*x*Complex.I)‖ = 1:=by
      simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)
    have hz': ‖z‖ = r:=by
      calc
        ‖z‖ = ‖(r:ℂ)‖ * ‖Complex.exp (2*Real.pi*x*Complex.I)‖ :=by
          simp [z]
        _=r*1:=by rw [Complex.norm_real,Real.norm_of_nonneg hr₀,hexp]
        _=r:=by ring
    rw [hz']
    exact hr₁
  have hsum:
      HasSum (fun n :ℕ=> (z^n/n).re) (-Complex.log ((1:ℂ) - z)).re:=
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz))
  have hsum':
      HasSum (fun n :ℕ=> (r^n/n) * Real.cos (2*Real.pi*x*n))
        (-Complex.log ((1:ℂ) - z)).re:=by
    refine hsum.congr_fun ?_
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [z]
    · rw [show z = (r:ℂ) * Complex.exp ((2*Real.pi*x:ℝ) * Complex.I) by simp [z]]
      rw [Complex.div_natCast_re,mul_pow,Complex.mul_re,← Complex.ofReal_pow,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,← Complex.exp_nat_mul]
      rw [show (n:ℂ) * ((2*Real.pi*x:ℝ) * Complex.I) =
          ((2*Real.pi*x*n:ℝ) : ℂ) * Complex.I by
            norm_num
            ring]
      rw [Complex.exp_ofReal_mul_I_re]
      ring
  have hvalue: (-Complex.log ((1:ℂ) - z)).re= -Real.log ‖(1:ℂ) - z‖ :=by
    simpa using congrArg Neg.neg (Complex.log_re ((1:ℂ) - z))
  simpa [hvalue,z] using hsum'
lemma rN {t:ℝ} (ht₀:0 < t) (ht₂π:t < 2*Real.pi) :
    ‖(1:ℂ) - Complex.exp (t*Complex.I)‖ = 2*Real.sin (t/2) :=by
  have hs:0 < 2*Real.sin (t/2) :=by
    have hhalf:0 < t/2 ∧ t/2 < Real.pi:=by
      constructor <;> nlinarith [ht₀,ht₂π,Real.pi_pos]
    have hsin:0 < Real.sin (t/2) :=Real.sin_pos_of_mem_Ioo hhalf
    positivity
  calc
    ‖(1:ℂ) - Complex.exp (t*Complex.I)‖
        = ‖((2*Real.sin (t/2) : ℝ) : ℂ)‖ *
            ‖Real.cos (t/2-Real.pi/2) + Real.sin (t/2-Real.pi/2) * Complex.I‖ :=by
              rw [sj,Complex.norm_mul]
    _= |2*Real.sin (t/2)| * 1:=by
          rw [Complex.norm_real,Real.norm_eq_abs]
          have hunit:
              ‖Real.cos (t/2-Real.pi/2) +
                  Real.sin (t/2-Real.pi/2) * Complex.I‖ = 1:=by
            simpa using Complex.norm_cos_add_sin_mul_I (t/2-Real.pi/2)
          rw [hunit]
    _=2*Real.sin (t/2) :=by rw [abs_of_pos hs,mul_one]
end LValueAtOne
end KummerCriterion
end
end Module16
-- Source: KummerCriterion.LValueAtOne.DirichletBounds
section Module17
noncomputable section
open scoped BigOperators Topology
namespace KummerCriterion
lemma v9
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a:ℕ → ℝ} {z:ℕ → E} {B:ℝ}
    (ha:Antitone a) (ha_nonneg: ∀ n,0 ≤ a n)
    (hbound: ∀ n,‖∑ i ∈ Finset.range n,z i‖ ≤ B) (n:ℕ) :
    ‖∑ i ∈ Finset.range n,a i • z i‖ ≤ B*a 0:=by
  have hB:0 ≤ B:=by
    simpa using hbound 0
  rcases n.eq_zero_or_pos with rfl | hn
  · have:0 ≤ B*a 0:=mul_nonneg hB (ha_nonneg 0)
    simpa using this
  · rw [Finset.sum_range_by_parts (f:=a) (g:=z) (n:=n)]
    have hsum_le:
        ‖∑ i ∈ Finset.range (n-1),
            (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖ ≤
          B* (a 0 -a (n-1)) :=by
      calc
        ‖∑ i ∈ Finset.range (n-1),
            (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖
            ≤ ∑ i ∈ Finset.range (n-1),
                ‖(a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖ :=by
              simpa using norm_sum_le (Finset.range (n-1))
                (fun i => (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j)
        _ ≤ ∑ i ∈ Finset.range (n-1),B* (a i -a (i+1)) :=by
              refine Finset.sum_le_sum fun i hi=> ?_
              have hdiff_nonpos:a (i+1) - a i ≤ 0 :=sub_nonpos.mpr (ha (Nat.le_succ i))
              calc
                ‖(a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖
                    = |a (i+1) - a i| * ‖∑ j ∈ Finset.range (i+1),z j‖ :=by
                        rw [norm_smul,Real.norm_eq_abs]
                _= (a i -a (i+1)) * ‖∑ j ∈ Finset.range (i+1),z j‖ :=by
                      rw [abs_of_nonpos hdiff_nonpos]
                      ring
                _ ≤ (a i -a (i+1)) * B:=by
                      gcongr
                      · exact sub_nonneg.mpr (ha (Nat.le_succ i))
                      · exact hbound (i+1)
                _=B* (a i -a (i+1)) :=by ring
        _=B* (a 0 -a (n-1)) :=by
              rw [← Finset.mul_sum]
              have htel':=Finset.sum_range_sub (f:=a) (n:=n-1)
              have htel: ∑ i ∈ Finset.range (n-1),(a i -a (i+1)) = a 0 -a (n-1) :=by
                calc
                  ∑ i ∈ Finset.range (n-1),(a i -a (i+1))
                      = ∑ i ∈ Finset.range (n-1),-((a (i+1) - a i)) :=by
                          refine Finset.sum_congr rfl fun i hi=> by ring
                  _= -∑ i ∈ Finset.range (n-1),(a (i+1) - a i) :=by
                        rw [Finset.sum_neg_distrib]
                  _=a 0-a (n-1) :=by linarith
              rw [htel]
    have hfirst: ‖a (n-1) • ∑ i ∈ Finset.range n,z i‖ ≤ B*a (n-1) :=by
      calc
        ‖a (n-1) • ∑ i ∈ Finset.range n,z i‖ =
            |a (n-1)| * ‖∑ i ∈ Finset.range n,z i‖ :=by
          rw [norm_smul,Real.norm_eq_abs]
        _=a (n-1) * ‖∑ i ∈ Finset.range n,z i‖ :=by
          rw [abs_of_nonneg (ha_nonneg _)]
        _ ≤ a (n-1) * B:=by
          gcongr
          · exact ha_nonneg _
          · exact hbound n
        _=B*a (n-1) :=by ring
    calc
      ‖a (n-1) • ∑ i ∈ Finset.range n,z i-
          ∑ i ∈ Finset.range (n-1),
            (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖
          ≤ ‖a (n-1) • ∑ i ∈ Finset.range n,z i‖ +
              ‖∑ i ∈ Finset.range (n-1),
                  (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j‖ :=by
              simpa [sub_eq_add_neg] using
                (norm_sub_le (a (n-1) • ∑ i ∈ Finset.range n,z i)
                  (∑ i ∈ Finset.range (n-1),
                    (a (i+1) - a i) • ∑ j ∈ Finset.range (i+1),z j))
      _ ≤ B*a (n-1) + B* (a 0 -a (n-1)) :=add_le_add hfirst hsum_le
      _=B*a 0:=by ring
lemma z8
    {E:Type*} [NormedAddCommGroup E]
    {z:ℕ → E} {B:ℝ}
    (hbound: ∀ n,‖∑ i ∈ Finset.range n,z i‖ ≤ B) (m n :ℕ) :
    ‖∑ i ∈ Finset.range n,z (m+i)‖ ≤ 2*B:=by
  have hshift:
      ∑ i ∈ Finset.range n,z (m+i) =
        ∑ i ∈ Finset.range (m+n),z i- ∑ i ∈ Finset.range m,z i:=by
    apply eq_sub_iff_add_eq.mpr
    simpa [add_comm,add_left_comm,add_assoc] using (Finset.sum_range_add z m n).symm
  rw [hshift]
  calc
    ‖∑ i ∈ Finset.range (m+n),z i- ∑ i ∈ Finset.range m,z i‖
        ≤ ‖∑ i ∈ Finset.range (m+n),z i‖ + ‖∑ i ∈ Finset.range m,z i‖ :=by
            simpa [sub_eq_add_neg] using
              (norm_sub_le (∑ i ∈ Finset.range (m+n),z i) (∑ i ∈ Finset.range m,z i))
    _ ≤ B+B:=add_le_add (hbound _) (hbound _)
    _=2*B:=by ring
lemma rA
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a:ℕ → ℝ} {z:ℕ → E} {B:ℝ}
    (ha:Antitone a) (ha_nonneg: ∀ n,0 ≤ a n)
    (hbound: ∀ n,‖∑ i ∈ Finset.range n,z i‖ ≤ B) (m n :ℕ) :
    ‖∑ i ∈ Finset.range n,a (m+i) • z (m+i)‖ ≤ (2*B) * a m :=by
  simpa [two_mul,add_comm,add_left_comm,add_assoc,mul_add,add_mul,mul_comm,mul_left_comm,
    mul_assoc] using
    (v9
      (a:=fun k => a (m+k)) (z:=fun k => z (m+k)) (B:=2*B)
      (ha:=fun i j hij=> ha (Nat.add_le_add_left hij m))
      (ha_nonneg:=fun k => ha_nonneg (m+k))
      (hbound:=fun k => z8 (z:=z) (B:=B) hbound m k) n)
end KummerCriterion
end
end Module17

-- Source: KummerCriterion.LValueAtOne.Odd
section Module19
noncomputable section
open scoped BigOperators Topology
namespace KummerCriterion
section LValueAtOne
variable (p:ℕ) [hp:Fact p.Prime]
noncomputable def u4 (χ:DirichletCharacter ℂ p) : ℂ:=
  ∑ a :ZMod p,χ⁻¹ a * ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℝ) : ℂ)
noncomputable def ra (χ:DirichletCharacter ℂ p) : ℂ:=
  -(gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)))⁻¹*u4 p χ
end LValueAtOne
end KummerCriterion
noncomputable section
open scoped BigOperators Topology
namespace KummerCriterion
section LValueAtOne
variable (p:ℕ) [hp:Fact p.Prime]
end LValueAtOne
end KummerCriterion
end
end
end Module19

-- Source: KummerCriterion.GaussSum.SignInvariant.BranchChoice
section Module23
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]
local instance (α:Sort*) : DecidableEq α :=Classical.decEq α

theorem vl (hp₂:p ≠ 2) :
    (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).card= (p-1) / 2:=by
  classical
  let E :Finset (DirichletCharacter ℂ p) :=Finset.univ.filter fun χ => χ.Even
  let O :Finset (DirichletCharacter ℂ p) :=Finset.univ.filter fun χ => χ.Odd
  have hdisj:Disjoint E O:=by
    refine Finset.disjoint_left.mpr ?_
    intro χ hχE hχO
    have hχ_even:χ.Even:=by simpa [E] using hχE
    have hχ_odd:χ.Odd:=by simpa [O] using hχO
    exact DirichletCharacter.Odd.not_even χ hχ_odd hχ_even
  have hunion:E ∪ O= (Finset.univ:Finset (DirichletCharacter ℂ p)) :=by
    ext χ
    simp only [E,O,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact DirichletCharacter.even_or_odd χ
  have hneg_ne_one: (-1:ZMod p) ≠ 1:=by
    have:Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le (Ne.symm hp₂)⟩
    exact ZMod.neg_one_ne_one
  have hsum_zero:
      ∑ χ :DirichletCharacter ℂ p,χ (-1:ZMod p) = 0:=
    DirichletCharacter.sum_characters_eq_zero (R:=ℂ) (n:=p) hneg_ne_one
  have hsum_split:
      (∑ χ :DirichletCharacter ℂ p,χ (-1:ZMod p)) = (E.card:ℂ) - O.card:=by
    have hsum_union:
        (∑ χ :DirichletCharacter ℂ p,χ (-1:ZMod p)) =
          (E ∪ O).sum (fun χ => χ (-1:ZMod p)) :=by
      rw [hunion]
    have hsum_E:E.sum (fun χ => χ (-1:ZMod p)) = E.card:=by
      calc
        E.sum (fun χ => χ (-1:ZMod p)) = E.sum (fun _ => (1:ℂ)) :=by
          refine Finset.sum_congr rfl ?_
          intro χ hχ
          have hχ_even:χ.Even:=by simpa [E] using hχ
          simpa [DirichletCharacter.Even] using hχ_even
        _=E.card:=by simp
    have hsum_O:O.sum (fun χ => χ (-1:ZMod p)) = -(O.card:ℂ) :=by
      calc
        O.sum (fun χ => χ (-1:ZMod p)) = O.sum (fun _ => (-1:ℂ)) :=by
          refine Finset.sum_congr rfl ?_
          intro χ hχ
          have hχ_odd:χ.Odd:=by simpa [O] using hχ
          simpa [DirichletCharacter.Odd] using hχ_odd
        _= -(O.card:ℂ) :=by simp
    calc
      (∑ χ :DirichletCharacter ℂ p,χ (-1:ZMod p)) =
          E.sum (fun χ => χ (-1:ZMod p)) + O.sum (fun χ => χ (-1:ZMod p)) :=by
            rw [hsum_union,Finset.sum_union hdisj]
      _= (E.card:ℂ) - O.card:=by
            rw [hsum_E,hsum_O]
            simp [sub_eq_add_neg]
  have hbalance: (E.card:ℂ) - O.card=0:=by
    rw [← hsum_split]
    exact hsum_zero
  have hsame:E.card=O.card:=by
    have hsame_real: (E.card:ℝ) = O.card:=by
      have hdiff_real: (E.card:ℝ) - O.card=0:=by
        simpa using congrArg Complex.re hbalance
      nlinarith
    exact_mod_cast hsame_real
  have hcard_total:E.card+O.card=p-1:=by
    calc
      E.card+O.card= (E ∪ O).card:=by
        rw [← Finset.card_union_of_disjoint hdisj]
      _=Fintype.card (DirichletCharacter ℂ p) :=by
        rw [hunion,Finset.card_univ]
      _=p-1:=by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity (R:=ℂ) (n:=p),
          Nat.totient_prime hp.out]
  have hcardE:E.card= (p-1) / 2:=by
    omega
  simpa [E] using hcardE

end SignInvariant
end KummerCriterion
end
end Module23
-- Source: KummerCriterion.HMinus.KplusLocalCharacters
section Module24
noncomputable section
open NumberField
open scoped BigOperators Pointwise
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
noncomputable def q5 (ℓ:ℕ) [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : ℕ:=
  let d :=q4 (p:=p) ℓ hℓp
  if Even d then d /2 else d
noncomputable def qo (ℓ:ℕ) [Fact ℓ.Prime] (hℓp:ℓ ≠ p) : ℕ:=
  let d :=q4 (p:=p) ℓ hℓp
  let c :=rd (p:=p) ℓ hℓp
  if Even d then c else c /2
lemma r9 {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    (hd_even:Even (q4 (p:=p) ℓ hℓp)) :
    q5 (p:=p) ℓ hℓp=q4 (p:=p) ℓ hℓp/2:=by
  simp [q5,hd_even]
lemma r8 {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    (hd_odd: ¬ Even (q4 (p:=p) ℓ hℓp)) :
    q5 (p:=p) ℓ hℓp=q4 (p:=p) ℓ hℓp:=by
  simp [q5,hd_odd]
lemma uJ
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    (((qx (p:=p) ℓ hℓp: (ZMod p)ˣ) : ZMod p) ^
        q5 (p:=p) ℓ hℓp=1) ∨
      (((qx (p:=p) ℓ hℓp: (ZMod p)ˣ) : ZMod p) ^
        q5 (p:=p) ℓ hℓp= -1) :=by
  let u : (ZMod p)ˣ:=qx (p:=p) ℓ hℓp
  let d :ℕ:=q4 (p:=p) ℓ hℓp
  by_cases hd_even:Even d
  · rcases hd_even with ⟨k,hk⟩
    have hsq: (((u:ZMod p) ^ (d/2)) ^ 2) = 1:=by
      rw [← pow_mul]
      have: (d/2) * 2=d:=by omega
      rw [this]
      dsimp [d,q4]
      change (((u^orderOf u : (ZMod p)ˣ) : ZMod p)) = 1
      exact congrArg (fun x : (ZMod p)ˣ=> ((x:ZMod p))) (pow_orderOf_eq_one u)
    have hcases: ((u:ZMod p) ^ (d/2)) = 1 ∨ ((u:ZMod p) ^ (d/2)) = -1:=
      sq_eq_one_iff.mp hsq
    have hnot_one: ((u:ZMod p) ^ (d/2)) ≠ 1:=by
      intro hpow
      have hpow_units:u^ (d/2) = 1:=by
        apply Units.ext
        simpa using hpow
      have hdvd:d ∣ d/2:=by
        simpa [d,q4,u] using
          (orderOf_dvd_iff_pow_eq_one (x:=u)).2 hpow_units
      have hk_pos:0 < k:=by
        have hd_pos:0 < d:=by
          dsimp [d,q4]
          exact orderOf_pos u
        omega
      have hle:2*k ≤ k:=by
        have hdvd':2*k ∣ k:=by
          rw [hk] at hdvd
          rw [show k +k=2*k by omega] at hdvd
          simpa using hdvd
        exact Nat.le_of_dvd hk_pos hdvd'
      omega
    rcases hcases with hpow | hpow
    · exact False.elim (hnot_one hpow)
    · right
      simpa [q5,d,hk] using hpow
  · left
    have hpow: (u:ZMod p) ^ d=1:=by
      dsimp [d,q4]
      change (((u^orderOf u : (ZMod p)ˣ) : ZMod p)) = 1
      exact congrArg (fun x : (ZMod p)ˣ=> ((x:ZMod p))) (pow_orderOf_eq_one u)
    simpa [q5,d,hd_even] using hpow
lemma rU
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    orderOf ((qx (p:=p) ℓ hℓp) ^ 2) =
      q5 (p:=p) ℓ hℓp:=by
  let u : (ZMod p)ˣ:=qx (p:=p) ℓ hℓp
  let d :ℕ:=q4 (p:=p) ℓ hℓp
  have hfin:IsOfFinOrder u :=isOfFinOrder_iff_pow_eq_one.mpr
    ⟨d,by
      dsimp [d,q4]
      exact orderOf_pos u,
      by
        dsimp [d,q4]
        exact pow_orderOf_eq_one u⟩
  by_cases hd_even:Even d
  · rcases hd_even with ⟨k,hk⟩
    have hd_even':Even (q4 (p:=p) ℓ hℓp) :=
      ⟨k,by simpa [d] using hk⟩
    have hgcd:d.gcd 2 =2:=by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_right d 2
      · exact Nat.dvd_gcd ⟨k,by omega⟩ dvd_rfl
    rw [show orderOf (u^2) = d/d.gcd 2 by
        dsimp [d,q4]
        rw [hfin.orderOf_pow],hgcd,
      r9 (p:=p) hℓp hd_even']
  · have hd_odd:Odd d :=Nat.not_even_iff_odd.mp hd_even
    have hgcd:d.gcd 2 =1:=
      Nat.coprime_iff_gcd_eq_one.mp hd_odd.coprime_two_right
    rw [show orderOf (u^2) = d/d.gcd 2 by
        dsimp [d,q4]
        rw [hfin.orderOf_pow],hgcd,
      r8 (p:=p) hℓp (by simpa [d] using hd_even)]
    simp [d]
local instance (α:Sort*) : DecidableEq α :=Classical.decEq α

lemma s1 (hp_odd':p ≠ 2) :
    (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).card= (p-1) / 2:=
  vl p hp_odd'
lemma card_evenNontrivialCharacters (hp_odd':p ≠ 2) :
    (qi (p:=p)).card= (p-3) / 2:=by
  classical
  have htriv_even: (1:DirichletCharacter ℂ p).Even:=by
    change (1:DirichletCharacter ℂ p) (-1:ZMod p) = 1
    rw [MulChar.one_apply (show IsUnit (-1:ZMod p) from isUnit_one.neg)]
  have hrewrite:
      qi (p:=p) =
        (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).erase 1 :=by
    ext χ
    simp [qi,and_comm]
  rw [hrewrite,Finset.card_erase_of_mem]
  · have hcard_even:
        (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).card= (p-1) / 2:=
      s1 (p:=p) hp_odd'
    omega
  · simp [htriv_even]
lemma sd
    (hp_odd':p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    qo (p:=p) ℓ hℓp*q5 (p:=p) ℓ hℓp=
      (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).card:=by
  classical
  set d :=q4 (p:=p) ℓ hℓp with hd
  set c :=rd (p:=p) ℓ hℓp with hc
  have hprod_card:c*d=Nat.card (DirichletCharacter ℂ p) :=by
    simpa [c,d] using (xm (p:=p) hℓp)
  have hprod:c*d=p-1:=by
    rw [hprod_card,qH (p:=p)]
  have hp_odd_nat:Odd p :=hp.out.odd_of_ne_two hp_odd'
  rw [s1 (p:=p) hp_odd']
  rcases hp_odd_nat with ⟨m,hm⟩
  have hhalf: (p-1) / 2=m:=by
    omega
  by_cases hd_even:Even d
  · rcases hd_even with ⟨k,hk⟩
    have hkdiv: (k+k) / 2=k:=by
      omega
    have hlhs:
        qo (p:=p) ℓ hℓp*
            q5 (p:=p) ℓ hℓp=
          c*k:=by
      simp [qo,q5,d,hk,hkdiv,← hc]
    have hck:c*k=m:=by
      have hdouble:c*k+c*k=m+m:=by
        calc
          c*k+c*k=c* (k+k) :=by rw [Nat.mul_add]
          _=p-1:=by simpa [hk] using hprod
          _=m+m:=by rw [hm];omega
      have hdouble':2* (c*k) = 2*m:=by
        simpa [two_mul] using hdouble
      exact Nat.eq_of_mul_eq_mul_left (by decide:0 < 2) hdouble'
    rw [hlhs,hhalf,hck]
  · have hd_odd:Odd d :=Nat.not_even_iff_odd.mp hd_even
    rcases hd_odd with ⟨k,hk⟩
    have hc_even:Even c :=by
      have hprod':c* (2*k+1) = p-1:=by
        simpa [hk] using hprod
      have h_rhs_even:Even (p-1) :=by
        refine ⟨m,?_⟩
        rw [hm]
        omega
      by_contra hc_not_even
      have hc_odd:Odd c :=Nat.not_even_iff_odd.mp hc_not_even
      have hlhs_odd:Odd (c* (2*k+1)) :=
        hc_odd.mul ⟨k,rfl⟩
      have h_lhs_even:Even (c* (2*k+1)) :=by
        simpa [hprod'] using h_rhs_even
      exact (Nat.not_even_iff_odd.mpr hlhs_odd) h_lhs_even
    rcases hc_even with ⟨j,hj⟩
    have hc_half:rd (p:=p) ℓ hℓp/2=j:=by
      rw [← hc,hj]
      simpa [two_mul,Nat.mul_comm] using (Nat.mul_div_right j (by decide:0 < 2))
    have hlhs:
        qo (p:=p) ℓ hℓp*q5 (p:=p) ℓ hℓp=
          j* (2*k+1) :=by
      simp [qo,q5,d,hk,hc_half]
    have hjk:j* (2*k+1) = m:=by
      have hdouble:j* (2*k+1) + j* (2*k+1) = m+m:=by
        calc
          j* (2*k+1) + j* (2*k+1) = (j+j) * (2*k+1) :=by
            rw [Nat.add_mul]
          _=p-1:=by simpa [hj,hk] using hprod
          _=m+m:=by rw [hm];omega
      have hdouble':2* (j* (2*k+1)) = 2*m:=by
        simpa [two_mul] using hdouble
      exact Nat.eq_of_mul_eq_mul_left (by decide:0 < 2) hdouble'
    rw [hlhs,hhalf,hjk]
lemma v7
    (hp_odd':p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) (T:ℂ) :
    Finset.prod (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even)
      (fun χ => (1-χ (ℓ:ZMod p) * T)) =
      (1-T^q5 (p:=p) ℓ hℓp) ^
        qo (p:=p) ℓ hℓp:=by
  classical
  let E :Finset (DirichletCharacter ℂ p) :=
    Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even
  set n :=Nat.card (DirichletCharacter ℂ p) with hn_def
  have hn_units:Fintype.card (ZMod p)ˣ=n:=by
    rw [hn_def,qH (p:=p),ZMod.card_units]
  have hn_units':Nat.card (ZMod p)ˣ=n:=by
    rw [Nat.card_eq_fintype_card,hn_units]
  have hn_pos:0 < n:=by
    rw [← hn_units]
    exact Fintype.card_pos
  have hp_odd_nat:Odd p :=hp.out.odd_of_ne_two hp_odd'
  have hn_even:Even n :=by
    rcases hp_odd_nat with ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [hn_def,qH (p:=p),hm]
    omega
  rcases hn_even with ⟨n2,hn2⟩
  have hn2':n=2*n2:=by
    omega
  have hn2_pos:0 < n2:=by
    omega
  have hnp1:n=p-1:=by
    rw [hn_def,qH (p:=p)]
  obtain ⟨g,hg_mon⟩ : ∃ g : (ZMod p)ˣ,∀ x: (ZMod p)ˣ,x ∈ Submonoid.powers g :=
    IsCyclic.exists_monoid_generator
  have hg_mon': ∀ x: (ZMod p)ˣ,∃ m:ℕ,g^m=x:=fun x => hg_mon x
  obtain ⟨a,ha⟩ :=hg_mon' (qx (p:=p) ℓ hℓp)
  have hg_zpow: ∀ x: (ZMod p)ˣ,x ∈ Subgroup.zpowers g :=fun x => by
    obtain ⟨m,hm⟩ :=hg_mon' x
    refine ⟨(m:ℤ),?_⟩
    change g ^ (m:ℤ) = x
    rw [zpow_natCast]
    exact hm
  have hg_order:orderOf g =n:=by
    rw [← hn_units']
    exact orderOf_eq_card_of_forall_mem_zpowers hg_zpow
  have hfin_g:IsOfFinOrder g :=isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn_pos,by rw [← hg_order];exact pow_orderOf_eq_one g⟩
  have hgcd2:n.gcd 2 =2:=
    Nat.dvd_antisymm (Nat.gcd_dvd_right n 2) (Nat.dvd_gcd ⟨n2,hn2'⟩ dvd_rfl)
  have hω:IsPrimitiveRoot (Complex.exp (2*Real.pi*Complex.I/n)) n :=
    Complex.isPrimitiveRoot_exp n hn_pos.ne'
  set ω :ℂ:=Complex.exp (2*Real.pi*Complex.I/n)
  have hω_unit:IsUnit ω :=hω.isUnit hn_pos.ne'
  set ωu:ℂˣ:=hω_unit.unit with hωu_def
  have hωu_val: (ωu:ℂ) = ω:=by simp [hωu_def]
  have hωu_roots: ∀ k:ℕ,(ωu^k:ℂˣ) ∈ rootsOfUnity n ℂ:=by
    intro k
    rw [mem_rootsOfUnity,← pow_mul,mul_comm]
    have h1: (ωu^n:ℂˣ) = 1:=by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val,Units.val_one,hωu_val]
      exact hω.pow_eq_one
    rw [pow_mul,h1,one_pow]
  let χAt:ℕ → DirichletCharacter ℂ p:=fun k =>
    MulChar.ofRootOfUnity (M:=ZMod p) (R:=ℂ) (ζ:=ωu^k)
      (by rw [hn_units];exact hωu_roots k) hg_zpow
  have hχAt_g: ∀ k:ℕ,χAt k ((g: (ZMod p)ˣ) : ZMod p) = ω^k:=fun k => by
    simp only [χAt]
    rw [MulChar.ofRootOfUnity_spec]
    simp [Units.val_pow_eq_pow_val,hωu_val]
  have hℓ_eq: (ℓ:ZMod p) = (((g: (ZMod p)ˣ) : ZMod p)) ^ a:=by
    have h1: (((qx (p:=p) ℓ hℓp: (ZMod p)ˣ) : ZMod p)) = (ℓ:ZMod p) :=by
      simp [qx]
    rw [← h1,← ha,Units.val_pow_eq_pow_val]
  have hχAt_ℓ: ∀ k:ℕ,χAt k (ℓ:ZMod p) = ω^ (k*a) :=fun k => by
    rw [hℓ_eq,map_pow,hχAt_g,← pow_mul]
  have hg_half_sq: ((((g: (ZMod p)ˣ) : ZMod p) ^ n2) ^ 2) = 1:=by
    rw [← pow_mul]
    have:n2*2=n:=by
      omega
    rw [this]
    simpa [Units.val_pow_eq_pow_val,hg_order] using
      congrArg (fun x : (ZMod p)ˣ=> ((x:ZMod p))) (pow_orderOf_eq_one g)
  have hg_half_ne_one: (((g: (ZMod p)ˣ) : ZMod p) ^ n2) ≠ 1:=by
    intro hpow
    have hpow_units:g^n2=1:=by
      apply Units.ext
      simpa using hpow
    have hdvd:n ∣ n2:=by
      rw [← hg_order]
      exact (orderOf_dvd_iff_pow_eq_one (x:=g)).2 hpow_units
    have hle:n ≤ n2:=Nat.le_of_dvd hn2_pos hdvd
    rw [hn2] at hle
    omega
  have hg_half_eq_neg_one: (((g: (ZMod p)ˣ) : ZMod p) ^ n2) = -1:=by
    rcases sq_eq_one_iff.mp hg_half_sq with h1 | h1
    · exact False.elim (hg_half_ne_one h1)
    · exact h1
  let χEvenAt:ℕ → DirichletCharacter ℂ p:=fun k => χAt (2*k)
  have hχEven_mem: ∀ k ∈ Finset.range n2,χEvenAt k ∈ E :=by
    intro k hk
    have h_even:χAt (2*k) (-1:ZMod p) = 1:=by
      rw [← hg_half_eq_neg_one,map_pow,hχAt_g,← pow_mul]
      have: (2*k) * n2=k*n:=by
        rw [hn2']
        simp [Nat.mul_left_comm,Nat.mul_comm]
      rw [this,mul_comm,pow_mul,hω.pow_eq_one,one_pow]
    change χAt (2*k) ∈ E
    rw [show E =Finset.univ.filter (fun χ :DirichletCharacter ℂ p=> χ.Even) from rfl,
      Finset.mem_filter]
    simp [DirichletCharacter.Even,h_even]
  have hχEven_inj:Set.InjOn χEvenAt ↑(Finset.range n2) :=by
    intro j hj k hk hjk
    simp only [Finset.coe_range,Set.mem_Iio] at hj hk
    have hval:χEvenAt j ((g: (ZMod p)ˣ) : ZMod p) = χEvenAt k ((g: (ZMod p)ˣ) : ZMod p) :=
      congrArg (fun χ :DirichletCharacter ℂ p=> χ ((g: (ZMod p)ˣ) : ZMod p)) hjk
    rw [hχAt_g,hχAt_g] at hval
    have hj2:2*j < n:=by
      omega
    have hk2:2*k < n:=by
      omega
    have h_eq:2*j=2*k:=by
      simpa [χEvenAt] using hω.pow_inj hj2 hk2 hval
    omega
  have hE_card:E.card=n2:=by
    rw [s1 (p:=p) hp_odd']
    omega
  have himage_eq:Finset.image χEvenAt (Finset.range n2) = E:=by
    apply Finset.eq_of_subset_of_card_le
    · intro χ hχ
      rcases Finset.mem_image.mp hχ with ⟨k,hk,rfl⟩
      exact hχEven_mem k hk
    · rw [hE_card,Finset.card_image_of_injOn hχEven_inj,Finset.card_range]
  have hprod_transfer:
      ∏ χ ∈ E,(1-χ (ℓ:ZMod p) * T) =
        ∏ k ∈ Finset.range n2,(1-ω^ ((2*k) * a) * T) :=by
    calc
      ∏ χ ∈ E,(1-χ (ℓ:ZMod p) * T)
          = ∏ χ ∈ Finset.image χEvenAt (Finset.range n2),(1-χ (ℓ:ZMod p) * T) :=by
              rw [← himage_eq]
      _= ∏ k ∈ Finset.range n2,(1-χEvenAt k (ℓ:ZMod p) * T) :=by
            rw [Finset.prod_image hχEven_inj]
      _= ∏ k ∈ Finset.range n2,(1-ω^ ((2*k) * a) * T) :=by
            refine Finset.prod_congr rfl (fun k _=> ?_)
            simpa [χEvenAt] using congrArg (fun z :ℂ=> 1 -z*T) (hχAt_ℓ (2*k))
  have hω_sq_prim':IsPrimitiveRoot (ω^2) (n/n.gcd 2) :=
    IsPrimitiveRoot.pow_isPrimitiveRoot_div_gcd hn_pos 2 hω
  have hω_sq_prim:IsPrimitiveRoot (ω^2) n2:=by
    simpa [hgcd2,hn2'] using hω_sq_prim'
  have hcollapse:
      ∏ k ∈ Finset.range n2,(1-ω^ ((2*k) * a) * T) =
        (1-T^ (n2/n2.gcd a)) ^ n2.gcd a :=by
    calc
      ∏ k ∈ Finset.range n2,(1-ω^ ((2*k) * a) * T)
          = ∏ k ∈ Finset.range n2,(1- (ω^2) ^ (k*a) * T) :=by
              refine Finset.prod_congr rfl (fun k _=> ?_)
              congr 1
              have hexp: (2*k) * a=2* (k*a) :=by
                simp [Nat.mul_assoc,Nat.mul_comm]
              rw [hexp,pow_mul]
      _= (1-T^ (n2/n2.gcd a)) ^ n2.gcd a :=
            wm hn2_pos a hω_sq_prim T
  have hfin_g2:IsOfFinOrder (g^2) :=isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n2,hn2_pos,by
      rw [← pow_mul]
      have:2*n2=n:=by
        omega
      rw [this,← hg_order]
      exact pow_orderOf_eq_one g⟩
  have hg_sq_order:orderOf (g^2) = n2:=by
    rw [hfin_g.orderOf_pow,hg_order,hgcd2,hn2']
    simp
  have hu_sq: (qx (p:=p) ℓ hℓp) ^ 2= (g^2) ^ a:=by
    rw [← ha,← pow_mul]
    have:a*2=2*a:=by
      omega
    rw [this,pow_mul]
  have horder_u_sq:orderOf ((qx (p:=p) ℓ hℓp) ^ 2) = n2/n2.gcd a :=by
    rw [hu_sq,hfin_g2.orderOf_pow,hg_sq_order]
  have hlocalResidue:
      q5 (p:=p) ℓ hℓp=n2/n2.gcd a :=by
    rw [← rU (p:=p) hℓp,horder_u_sq]
  have hlocalResiduePlus_pos:0 < q5 (p:=p) ℓ hℓp:=by
    rw [← rU (p:=p) hℓp]
    exact orderOf_pos _
  have hlocalResidue_pos:0 < n2/n2.gcd a :=by
    simpa [hlocalResidue] using hlocalResiduePlus_pos
  have hcount_mul:qo (p:=p) ℓ hℓp* (n2/n2.gcd a) = n2:=by
    have hbase:=sd (p:=p) hp_odd' hℓp
    rw [hlocalResidue] at hbase
    simpa [E,hE_card] using hbase
  have hgcd_mul:n2.gcd a * (n2/n2.gcd a) = n2:=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left n2 a)
  have hlocalPrimeCount:
      qo (p:=p) ℓ hℓp=n2.gcd a :=by
    have hmul:
        (n2/n2.gcd a) * qo (p:=p) ℓ hℓp=
          (n2/n2.gcd a) * (n2.gcd a) :=by
      rw [Nat.mul_comm (n2/n2.gcd a) (qo (p:=p) ℓ hℓp),
        Nat.mul_comm (n2/n2.gcd a) (n2.gcd a),hcount_mul,hgcd_mul]
    exact Nat.eq_of_mul_eq_mul_left hlocalResidue_pos hmul
  simpa [E] using
    (Eq.trans hprod_transfer (Eq.trans hcollapse (by rw [← hlocalResidue,← hlocalPrimeCount])))
lemma uv
    (hp_odd':p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) {s:ℂ} :
    (1- (ℓ:ℂ) ^ (-s)) * qI p ℓ s =
      (1- (ℓ:ℂ) ^ (-((q5 (p:=p) ℓ hℓp:ℂ) * s))) ^
        qo (p:=p) ℓ hℓp:=by
  classical
  have htriv_even: (1:DirichletCharacter ℂ p).Even:=by
    change (1:DirichletCharacter ℂ p) (-1:ZMod p) = 1
    rw [MulChar.one_apply (show IsUnit (-1:ZMod p) from isUnit_one.neg)]
  have hrewrite:
      qi (p:=p) =
        (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even).erase 1 :=by
    ext χ
    simp [qi,and_comm]
  have htrivial_mul:
      (1- (ℓ:ℂ) ^ (-s)) * qI p ℓ s =
        Finset.prod (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even)
          (fun χ => (1-χ (ℓ:ZMod p) * (ℓ:ℂ) ^ (-s))) :=by
    unfold qI
    rw [hrewrite,← Finset.mul_prod_erase
      (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even)
      (fun χ :DirichletCharacter ℂ p=> (1-χ (ℓ:ZMod p) * (ℓ:ℂ) ^ (-s)))]
    · have hℓ_unit:IsUnit ((ℓ:ZMod p)) :=by
        rw [ZMod.isUnit_iff_coprime]
        exact (sz (p:=p) hℓp).symm
      rw [MulChar.one_apply hℓ_unit,one_mul]
    · simp [htriv_even]
  calc
    (1- (ℓ:ℂ) ^ (-s)) * qI p ℓ s
        =Finset.prod (Finset.univ.filter fun χ :DirichletCharacter ℂ p=> χ.Even)
            (fun χ => (1-χ (ℓ:ZMod p) * (ℓ:ℂ) ^ (-s))) :=htrivial_mul
    _=
        (1- (((ℓ:ℂ) ^ (-s)) ^ q5 (p:=p) ℓ hℓp)) ^
          qo (p:=p) ℓ hℓp:=by
            simpa using
              v7 (p:=p) hp_odd' hℓp
                ((ℓ:ℂ) ^ (-s))
    _=
        (1- (ℓ:ℂ) ^ (-((q5 (p:=p) ℓ hℓp:ℂ) * s))) ^
          qo (p:=p) ℓ hℓp:=by
            congr 1
            congr 1
            rw [show ((ℓ:ℂ) ^ (-s)) ^ q5 (p:=p) ℓ hℓp=
                (ℓ:ℂ) ^ ((-s) * ((q5 (p:=p) ℓ hℓp:ℕ) : ℂ)) by
                  rw [Complex.cpow_mul_nat]]
            congr 1
            ring
end KummerCriterion
end
end Module24
-- Source: KummerCriterion.HMinus.KplusPrimeArithmetic
section Module25
noncomputable section
open NumberField
open NumberField.IsCMField
open scoped BigOperators Pointwise
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
variable {K:Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
noncomputable def q9 (ℓ:ℕ) : Finset (Ideal (𝓞 ((oMR K)))) :=
  IsDedekindDomain.primesOverFinset (q0 ℓ) (𝓞 ((oMR K)))
lemma rt (ℓ:ℕ) [Fact ℓ.Prime] :
    (q9 (K:=K) ℓ).card=
      (Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K)))).ncard:=by
  classical
  have: (q0 ℓ).IsMaximal:=Int.ideal_span_isMaximal_of_prime ℓ
  have hne: (q0 ℓ) ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  unfold q9
  rw [← Set.ncard_coe_finset,IsDedekindDomain.coe_primesOverFinset hne]
lemma qz {ℓ:ℕ} [Fact ℓ.Prime] {P:Ideal (𝓞 ((oMR K)))} :
    P ∈ q9 (K:=K) ℓ ↔
      P ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=by
  have: (q0 ℓ).IsMaximal:=Int.ideal_span_isMaximal_of_prime ℓ
  have hne: (q0 ℓ) ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  exact IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 ((oMR K)))
lemma uO {ℓ:ℕ} [Fact ℓ.Prime] {P:Ideal (𝓞 K)}
    (hP:P ∈ qb K ℓ) :
    P.under (𝓞 ((oMR K))) ∈ q9 (K:=K) ℓ :=by
  have hP_over:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=
    (qs (K:=K) (ℓ:=ℓ)).1 hP
  have:P.IsPrime:=hP_over.1
  rw [qz]
  refine ⟨Ideal.IsPrime.under (𝓞 ((oMR K))) P,?_⟩
  rw [Ideal.liesOver_iff,Ideal.under_under]
  exact (Ideal.liesOver_iff _ _).1 hP_over.2
variable [IsCMField K]
lemma zQ (σ:K ≃ₐ[(oMR K)] K) :
    σ=1 ∨ σ=complexConj K :=by
  by_cases hσ:σ=1
  · exact Or.inl hσ
  · right
    have hcard:Nat.card (K ≃ₐ[(oMR K)] K) = 2:=
      (IsGalois.card_aut_eq_finrank (oMR K) K).trans (sg (K:=K))
    rw [Nat.card_eq_two_iff' (1:K ≃ₐ[(oMR K)] K)] at hcard
    exact ExistsUnique.unique hcard hσ (complexConj_ne_one K)
lemma vF:
    MulSemiringAction.toRingHom (K ≃ₐ[(oMR K)] K) (𝓞 K) (complexConj K) =
      (ringOfIntegersComplexConj K).toRingEquiv.toRingHom:=by
  ext x
  change (((complexConj K) • x:𝓞 K) : K) = ((ringOfIntegersComplexConj K x:𝓞 K) : K)
  rfl
lemma zm (P:Ideal (𝓞 K)) :
    complexConj K • P =P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom:=by
  rw [Ideal.pointwise_smul_def,vF (K:=K)]
lemma vH {ℓ:ℕ} [Fact ℓ.Prime]
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) :
    P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom ∈ qb K ℓ:=by
  let PPlus:Ideal (𝓞 ((oMR K))) :=P.under (𝓞 ((oMR K)))
  have hP_over:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=
    (qs (K:=K) (ℓ:=ℓ)).1 hP
  have hPPlus_mem:PPlus ∈ q9 (K:=K) ℓ :=by
    simpa [PPlus] using uO (K:=K) hP
  have hPPlus_over:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=
    (qz (K:=K) (ℓ:=ℓ)).1 hPPlus_mem
  have:P.IsPrime:=hP_over.1
  have hmap_liesOver_PPlus:
      (P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom).LiesOver PPlus:=
    Ideal.LiesOver.of_eq_map_equiv PPlus (ringOfIntegersComplexConj K) rfl
  have:PPlus.LiesOver (q0 ℓ) :=hPPlus_over.2
  have hmap_liesOver:
      (P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom).LiesOver
        (q0 ℓ) :=
    Ideal.LiesOver.trans (A:=ℤ) (B:=𝓞 ((oMR K))) (C:=𝓞 K)
      (𝔓:=P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom)
      (P:=PPlus) (p:=q0 ℓ)
  have: (P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom).IsPrime:=
    Ideal.map_isPrime_of_equiv (ringOfIntegersComplexConj K).toRingEquiv
  rw [qs (K:=K) (ℓ:=ℓ)]
  exact ⟨inferInstance,hmap_liesOver⟩
lemma wx (P:Ideal (𝓞 K)) :
    (P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom).under (𝓞 ((oMR K))) =
      P.under (𝓞 ((oMR K))) :=by
  let PPlus:Ideal (𝓞 ((oMR K))) :=P.under (𝓞 ((oMR K)))
  have hmap_liesOver_PPlus:
      (P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom).LiesOver PPlus:=
    Ideal.LiesOver.of_eq_map_equiv PPlus (ringOfIntegersComplexConj K) rfl
  simpa [PPlus] using
    (Ideal.over_def
      (P:=P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom)
      (A:=𝓞 ((oMR K))) (p:=PPlus)).symm
lemma vL {ℓ:ℕ} [Fact ℓ.Prime]
    {P Q :Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) (hQ:Q ∈ qb K ℓ)
    (hunder:P.under (𝓞 ((oMR K))) = Q.under (𝓞 ((oMR K)))) :
    Q=P ∨ Q=P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom:=by
  let PPlus:Ideal (𝓞 ((oMR K))) :=P.under (𝓞 ((oMR K)))
  have hP_over:P ∈ Ideal.primesOver PPlus (𝓞 K) :=by
    refine ⟨((qs (K:=K) (ℓ:=ℓ)).1 hP).1,
      by simp [Ideal.liesOver_iff,PPlus]⟩
  have hQ_over:Q ∈ Ideal.primesOver PPlus (𝓞 K) :=by
    refine ⟨((qs (K:=K) (ℓ:=ℓ)).1 hQ).1,
      by simpa [Ideal.liesOver_iff,PPlus] using hunder⟩
  have:P.IsPrime:=hP_over.1
  have:Q.IsPrime:=hQ_over.1
  have:Q.LiesOver PPlus:=hQ_over.2
  let _ :MulSemiringAction Gal(K/(oMR K)) (𝓞 K) :=inferInstance
  have _ :IsGaloisGroup Gal(K/(oMR K)) (𝓞 ((oMR K))) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (Gal(K/(oMR K))) (𝓞 ((oMR K))) (𝓞 K) ((oMR K)) K
  obtain ⟨σ,hσ⟩ :=Ideal.exists_smul_eq_of_isGaloisGroup
    (A:=𝓞 ((oMR K))) (B:=𝓞 K) (p:=PPlus) (P:=P) (Q:=Q) (G:=Gal(K/(oMR K)))
  rcases zQ (K:=K) σ with rfl | rfl
  · left
    simpa using hσ.symm
  · right
    rw [zm (K:=K) P] at hσ
    exact hσ.symm
lemma rD {ℓ:ℕ} [Fact ℓ.Prime]
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) :
    let Pconj:=P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom
    let fiber:= (qb K ℓ).filter
      (fun Q => Q.under (𝓞 ((oMR K))) = P.under (𝓞 ((oMR K))))
    (Pconj=P ∧ fiber= ({P} : Finset (Ideal (𝓞 K)))) ∨
      (Pconj ≠ P ∧ fiber= {P,Pconj}) :=by
  classical
  let Pconj:Ideal (𝓞 K) :=P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom
  let fiber:Finset (Ideal (𝓞 K)) := (qb K ℓ).filter
    (fun Q => Q.under (𝓞 ((oMR K))) = P.under (𝓞 ((oMR K))))
  have hPconj:Pconj ∈ qb K ℓ:=by
    simpa [Pconj] using vH (K:=K) hP
  have hunder_conj:Pconj.under (𝓞 ((oMR K))) = P.under (𝓞 ((oMR K))) :=by
    simpa [Pconj] using wx (K:=K) P
  have hP_fiber:P ∈ fiber:=by
    simp [fiber,hP]
  have hPconj_fiber:Pconj ∈ fiber:=by
    simp [fiber,hPconj,hunder_conj]
  have hfiber_subset {Q:Ideal (𝓞 K)} (hQ:Q ∈ fiber) : Q=P ∨ Q=Pconj:=by
    have hQ_mem:Q ∈ qb K ℓ:= (Finset.mem_filter.1 hQ).1
    have hQ_under:Q.under (𝓞 ((oMR K))) = P.under (𝓞 ((oMR K))) := (Finset.mem_filter.1 hQ).2
    rcases vL (K:=K) hP hQ_mem hQ_under.symm with
      hQP | hQconj
    · exact Or.inl hQP
    · exact Or.inr (by simpa [Pconj] using hQconj)
  by_cases hfix:Pconj=P
  · left
    refine ⟨hfix,Finset.ext fun Q => ?_⟩
    constructor
    · intro hQ
      rcases hfiber_subset hQ with hQP | hQconj
      · rw [hQP]
        simp
      · rw [hQconj,hfix]
        simp
    · intro hQ
      have hQP:Q=P:=by simpa using hQ
      subst hQP
      exact hP_fiber
  · right
    refine ⟨hfix,Finset.ext fun Q => ?_⟩
    constructor
    · intro hQ
      rcases hfiber_subset hQ with hQP | hQconj
      · rw [hQP]
        simp
      · rw [hQconj]
        simp [Pconj]
    · intro hQ
      have hQ':Q=P ∨ Q=Pconj:=by
        simpa [hfix] using! hQ
      rcases hQ' with hQP | hQconj
      · rw [hQP]
        exact hP_fiber
      · rw [hQconj]
        exact hPconj_fiber
noncomputable def rP (hp_odd:p ≠ 2) : Gal(K/ℚ) :=by
  letI:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  exact
    { (complexConj K).toRingEquiv with
      commutes':=fun q => by
        exact map_ratCast ((complexConj K).toRingEquiv.toRingHom) q }
@[simp] private lemma complexConjRat_apply (hp_odd:p ≠ 2) (x:K) :
    rP (p:=p) (K:=K) hp_odd x =complexConj K x:=by
  rfl
lemma vn (hp_odd:p ≠ 2) :
    MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K)
        (rP (p:=p) (K:=K) hp_odd) =
      (ringOfIntegersComplexConj K).toRingEquiv.toRingHom:=by
  ext x
  change rP (p:=p) (K:=K) hp_odd x =
      ((ringOfIntegersComplexConj K x:𝓞 K) : K)
  simp [complexConjRat_apply,coe_ringOfIntegersComplexConj]
lemma sY (hp_odd:p ≠ 2) (P:Ideal (𝓞 K)) :
    (rP (p:=p) (K:=K) hp_odd • P) =
      P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom:=by
  rw [Ideal.pointwise_smul_def,vn
    (p:=p) (K:=K) hp_odd]
omit [IsCMField K] in
lemma u7 (hp_odd:p ≠ 2) :
    IsCyclotomicExtension.Rat.galEquivZMod p K
        (rP (p:=p) (K:=K) hp_odd) = -1:=by
  have:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  let c :Gal(K/ℚ) :=rP (p:=p) (K:=K) hp_odd
  have hζ:=IsCyclotomicExtension.zeta_spec p ℚ K
  have hc:
      c (IsCyclotomicExtension.zeta p ℚ K) =
        (IsCyclotomicExtension.zeta p ℚ K) ^ (p-1) :=by
    have hc':=congrArg (fun x :𝓞 K=> (x:K)) (rT (p:=p) (K:=K))
    rw [coe_ringOfIntegersComplexConj] at hc'
    change (complexConj K) hζ.toInteger.1=
      hζ.toInteger.1^ (p-1) at hc'
    simpa [c,complexConjRat_apply,hζ.coe_toInteger] using hc'
  have hpow:
      (IsCyclotomicExtension.zeta p ℚ K) ^
          (IsCyclotomicExtension.Rat.galEquivZMod p K c).val.val=
        (IsCyclotomicExtension.zeta p ℚ K) ^ (p-1) :=by
    calc
      (IsCyclotomicExtension.zeta p ℚ K) ^ (IsCyclotomicExtension.Rat.galEquivZMod p K c).val.val
          =c (IsCyclotomicExtension.zeta p ℚ K) :=by
              symm
              exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
                (n:=p) (K:=K) c hζ.pow_eq_one
      _= (IsCyclotomicExtension.zeta p ℚ K) ^ (p-1) :=hc
  apply Units.ext
  have hpow':=hpow
  rw [(hζ.isOfFinOrder (NeZero.ne p)).pow_inj_mod,← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff',ZMod.natCast_val,Nat.cast_sub hp.out.one_le,
    ZMod.natCast_self,zero_sub,Nat.cast_one] at hpow'
  simpa [c] using hpow'
lemma uC
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    (hd_even:Even (q4 (p:=p) ℓ hℓp)) :
    qx (p:=p) ℓ hℓp^q5 (p:=p) ℓ hℓp=
      (-1: (ZMod p)ˣ) :=by
  let u : (ZMod p)ˣ:=qx (p:=p) ℓ hℓp
  let d :ℕ:=q4 (p:=p) ℓ hℓp
  rcases uJ (p:=p) hℓp with hpow | hpow
  · have hpow_units:u^q5 (p:=p) ℓ hℓp=1:=by
      apply Units.ext
      simpa [u,Units.val_pow_eq_pow_val] using hpow
    have hdvd:d ∣ q5 (p:=p) ℓ hℓp:=by
      simpa [d,q4,u] using (orderOf_dvd_iff_pow_eq_one (x:=u)).2 hpow_units
    have hd_pos:0 < d:=by
      dsimp [d,q4,u]
      exact orderOf_pos u
    have hhalf:q5 (p:=p) ℓ hℓp=d/2:=by
      simpa [d] using r9 (p:=p) hℓp hd_even
    have hhalf_pos:0 < d/2:=by
      rcases hd_even with ⟨k,hk⟩
      rw [show d =2*k by omega]
      omega
    have hle:d ≤ d/2:=by
      rw [hhalf] at hdvd
      exact Nat.le_of_dvd hhalf_pos hdvd
    omega
  · apply Units.ext
    simpa [u,Units.val_pow_eq_pow_val] using hpow
lemma rB
    (hp_odd:p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    (-1: (ZMod p)ˣ) ∈ Subgroup.zpowers (qx (p:=p) ℓ hℓp) ↔
      Even (q4 (p:=p) ℓ hℓp) :=by
  let u : (ZMod p)ˣ:=qx (p:=p) ℓ hℓp
  constructor
  · intro hneg
    have htwo:2 ∣ orderOf u :=by
      have horder_neg:orderOf (-1: (ZMod p)ˣ) = 2:=by
        rw [← orderOf_units,Units.coe_neg_one,orderOf_neg_one,ringChar.eq (ZMod p) p,
          if_neg hp_odd]
      exact horder_neg ▸ orderOf_dvd_of_mem_zpowers hneg
    simpa [u,q4,even_iff_two_dvd] using htwo
  · intro hd_even
    refine Subgroup.mem_zpowers_iff.mpr ⟨q5 (p:=p) ℓ hℓp,?_⟩
    rw [zpow_natCast]
    exact uC (p:=p) hℓp hd_even
omit [IsCMField K] in
lemma rJ
    (hp_odd:p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) :
    (rP (p:=p) (K:=K) hp_odd ∈ MulAction.stabilizer Gal(K/ℚ) P) ↔
      Even (q4 (p:=p) ℓ hℓp) :=by
  let c :Gal(K/ℚ) :=rP (p:=p) (K:=K) hp_odd
  have hP_over:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=
    (qs (K:=K) (ℓ:=ℓ)).1 hP
  have:P.LiesOver (Ideal.span {(ℓ:ℤ)}) :=by
    simpa [q0] using hP_over.2
  have: (q0 ℓ).IsMaximal:=by
    simpa [q0] using Int.ideal_span_isMaximal_of_prime ℓ
  have:P.IsMaximal:=Ideal.isMaximal_of_mem_primesOver hP_over
  constructor
  · intro hc
    have hmem_map:IsCyclotomicExtension.Rat.galEquivZMod p K c ∈
        (IsCyclotomicExtension.Rat.galEquivZMod p K).mapSubgroup
          (MulAction.stabilizer Gal(K/ℚ) P) := ⟨c,hc,rfl⟩
    rw [IsCyclotomicExtension.Rat.galEquivZMod_stabilizer (n:=p) (K:=K) (p:=ℓ) (P:=P)
      ((sz (p:=p) hℓp).symm),u7
      (p:=p) (K:=K) hp_odd] at hmem_map
    simpa [qx] using
      (rB
        (p:=p) hp_odd hℓp).1 hmem_map
  · intro h_even
    have hneg_mem: (-1: (ZMod p)ˣ) ∈ Subgroup.zpowers (qx (p:=p) ℓ hℓp) :=
      (rB (p:=p) hp_odd hℓp).2 h_even
    have hmem_map:IsCyclotomicExtension.Rat.galEquivZMod p K c ∈
        (IsCyclotomicExtension.Rat.galEquivZMod p K).mapSubgroup
          (MulAction.stabilizer Gal(K/ℚ) P) :=by
      rw [IsCyclotomicExtension.Rat.galEquivZMod_stabilizer (n:=p) (K:=K) (p:=ℓ) (P:=P)
        ((sz (p:=p) hℓp).symm),u7
        (p:=p) (K:=K) hp_odd]
      simpa [qx] using hneg_mem
    rcases hmem_map with ⟨σ,hσ,hσeq⟩
    have hc_eq:σ=c:= (IsCyclotomicExtension.Rat.galEquivZMod p K).injective hσeq
    subst hc_eq
    exact hσ
lemma ru
    (hp_odd:p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) :
    P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom=P ↔
      Even (q4 (p:=p) ℓ hℓp) :=by
  let c :Gal(K/ℚ) :=rP (p:=p) (K:=K) hp_odd
  constructor
  · intro hmap
    have hsmul:c • P=P:=by
      rw [sY (p:=p) (K:=K) hp_odd]
      exact hmap
    have hc:c ∈ MulAction.stabilizer Gal(K/ℚ) P :=by simpa [c] using hsmul
    exact (rJ
      (p:=p) (K:=K) hp_odd hℓp hP).1 hc
  · intro h_even
    have hc:c ∈ MulAction.stabilizer Gal(K/ℚ) P :=
      (rJ
        (p:=p) (K:=K) hp_odd hℓp hP).2 h_even
    have hsmul:c • P=P:=by simpa [c] using hc
    rw [sY (p:=p) (K:=K) hp_odd] at hsmul
    exact hsmul
lemma sU
    (hp_odd:p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ) :
    P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom=P ↔
      q5 (p:=p) ℓ hℓp=q4 (p:=p) ℓ hℓp/2:=by
  rw [ru
    (p:=p) (K:=K) hp_odd hℓp hP]
  constructor
  · exact r9 (p:=p) hℓp
  · intro hhalf
    by_contra hodd
    have hself:=r8 (p:=p) hℓp hodd
    have hpos:0 < q4 (p:=p) ℓ hℓp:=by
      unfold q4 qx
      exact orderOf_pos _
    rw [hself] at hhalf
    omega
omit [IsCMField K] in
lemma uf {ℓ:ℕ} [Fact ℓ.Prime]
    {P:Ideal (𝓞 K)} (hP:P ∈ qb K ℓ)
    {PPlus:Ideal (𝓞 ((oMR K)))} (hPPlus:P.under (𝓞 ((oMR K))) = PPlus) :
    let fiber:= (qb K ℓ).filter
      (fun Q => Q.under (𝓞 ((oMR K))) = PPlus)
    fiber.card= (Ideal.primesOver PPlus (𝓞 K)).ncard:=by
  classical
  let fiber:Finset (Ideal (𝓞 K)) := (qb K ℓ).filter
    (fun Q => Q.under (𝓞 ((oMR K))) = PPlus)
  have hPPlus_mem:PPlus ∈ q9 (K:=K) ℓ :=by
    simpa [hPPlus] using uO (K:=K) hP
  have hPPlus_over:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=
    (qz (K:=K) (ℓ:=ℓ)).1 hPPlus_mem
  have:PPlus.LiesOver (q0 ℓ) :=hPPlus_over.2
  have hfiber: (↑fiber:Set (Ideal (𝓞 K))) = Ideal.primesOver PPlus (𝓞 K) :=by
    ext Q
    constructor
    · intro hQ
      rw [Finset.mem_coe,Finset.mem_filter] at hQ
      rcases hQ with ⟨hQ_fin,hQ_under⟩
      have hQ_over:Q ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=
        (qs (K:=K) (ℓ:=ℓ)).1 hQ_fin
      have:Q.IsPrime:=hQ_over.1
      exact ⟨inferInstance,(Ideal.liesOver_iff _ _).2 hQ_under.symm⟩
    · intro hQ
      have:Q.IsPrime:=hQ.1
      have:Q.LiesOver PPlus:=hQ.2
      have hQ_over:Q.LiesOver (q0 ℓ) :=
        Ideal.LiesOver.trans (A:=ℤ) (B:=𝓞 ((oMR K))) (C:=𝓞 K)
          (𝔓:=Q) (P:=PPlus) (p:=q0 ℓ)
      have hQ_fin:Q ∈ qb K ℓ:=by
        rw [qs (K:=K) (ℓ:=ℓ)]
        exact ⟨inferInstance,hQ_over⟩
      have hQ_under:Q.under (𝓞 ((oMR K))) = PPlus:=
        ((Ideal.liesOver_iff _ _).1 (show Q.LiesOver PPlus from inferInstance)).symm
      rw [Finset.mem_coe,Finset.mem_filter]
      exact ⟨hQ_fin,hQ_under⟩
  simpa [fiber] using (show fiber.card= (Ideal.primesOver PPlus (𝓞 K)).ncard from by
    rw [← Set.ncard_coe_finset,hfiber])
omit [IsCMField K] in
lemma rq
    (hp_odd:p ≠ 2) {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    (PPlus:Ideal (𝓞 ((oMR K))))
    (hPPlus:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K)))) :
    PPlus.inertiaDeg ℤ =q5 (p:=p) ℓ hℓp:=by
  classical
  have:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  have:PPlus.IsPrime:=hPPlus.1
  have:PPlus.LiesOver (q0 ℓ) :=hPPlus.2
  obtain ⟨⟨P,hP_prime,hP_over_PPlus⟩⟩ :=PPlus.nonempty_primesOver (S:=𝓞 K)
  have hP_over:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=by
    refine ⟨hP_prime,?_⟩
    exact Ideal.LiesOver.trans (A:=ℤ) (B:=𝓞 ((oMR K))) (C:=𝓞 K)
      (𝔓:=P) (P:=PPlus) (p:=q0 ℓ)
  have hP_fin:P ∈ qb K ℓ:=
    (qs (K:=K) (ℓ:=ℓ)).2 hP_over
  have hℓ_ne:q0 ℓ ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  have hPPlus_eq:P.under (𝓞 ((oMR K))) = PPlus:=
    ((Ideal.liesOver_iff _ _).1 (show P.LiesOver PPlus from inferInstance)).symm
  let fiber:Finset (Ideal (𝓞 K)) := (qb K ℓ).filter
    (fun Q => Q.under (𝓞 ((oMR K))) = PPlus)
  have hfiber_ncard:fiber.card= (Ideal.primesOver PPlus (𝓞 K)).ncard:=by
    simpa [fiber] using uf
      (K:=K) hP_fin hPPlus_eq
  have hram_tower:
      P.ramificationIdx ℤ =
        PPlus.ramificationIdx ℤ *P.ramificationIdx (𝓞 ((oMR K))) :=by
    simpa using Ideal.ramificationIdx_tower
      (R:=ℤ) (S:=𝓞 ((oMR K))) (T:=𝓞 K) (q:=PPlus) (r:=P)
  have hram_rel:P.ramificationIdx (𝓞 ((oMR K))) = 1:=by
    apply Nat.eq_one_of_dvd_one
    refine ⟨PPlus.ramificationIdx ℤ,?_⟩
    rw [mul_comm,← hram_tower,
      un (p:=p) (K:=K) hℓp P hP_over]
  have hPPlus_ne_bot:PPlus ≠ ⊥ :=by
    intro hbot
    have hlie:PPlus.LiesOver (q0 ℓ) :=inferInstance
    have hover:= (Ideal.liesOver_iff _ _).1 hlie
    have hcomap_bot:
        Ideal.comap (algebraMap ℤ (𝓞 ((oMR K)))) (⊥ : Ideal (𝓞 ((oMR K)))) = ⊥ :=by
      ext x
      simp
    have hneq:q0 ℓ ≠ ⊥ :=by
      rw [q0,Ne,Ideal.span_singleton_eq_bot]
      exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
    exact hneq (by simpa [Ideal.under_def,hbot,hcomap_bot] using hover)
  have _ :IsGaloisGroup Gal(K/(oMR K)) (𝓞 ((oMR K))) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (Gal(K/(oMR K))) (𝓞 ((oMR K))) (𝓞 K) ((oMR K)) K
  have hquad: (Ideal.primesOver PPlus (𝓞 K)).ncard*P.inertiaDeg (𝓞 ((oMR K))) = 2:=by
    have hfund:=Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p:=PPlus)
      (B:=𝓞 K) (G:=Gal(K/(oMR K)))
    have hcard_gal:Nat.card Gal(K/(oMR K)) = 2:=
      (IsGalois.card_aut_eq_finrank (oMR K) K).trans (sg (K:=K))
    rw [hcard_gal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (p:=PPlus) (P:=P) (G:=Gal(K/(oMR K))),
      Ideal.inertiaDegIn_eq_inertiaDeg (p:=PPlus) (P:=P) (G:=Gal(K/(oMR K))),
      hram_rel] at hfund
    simpa using hfund
  have hinertia_tower:
      P.inertiaDeg ℤ =
        PPlus.inertiaDeg ℤ *P.inertiaDeg (𝓞 ((oMR K))) :=by
    simpa using Ideal.inertiaDeg_tower
      (R:=ℤ) (S:=𝓞 ((oMR K))) (T:=𝓞 K) (q:=PPlus) (r:=P)
  have hP_inertia:
      P.inertiaDeg ℤ =q4 (p:=p) ℓ hℓp:=by
    exact rv (p:=p) (K:=K) hℓp P hP_over
  by_cases hfix:P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom=P
  · have hfiber_card:fiber.card=1:=by
      rcases rD (K:=K) hP_fin with
        hsingle | hpair
      · have hsingle_fiber:fiber= ({P} : Finset (Ideal (𝓞 K))) :=by
          simpa [fiber,hPPlus_eq] using hsingle.2
        rw [hsingle_fiber]
        simp
      · exact (hpair.1 hfix).elim
    have hcard_primes: (Ideal.primesOver PPlus (𝓞 K)).ncard=1:=by
      rw [← hfiber_ncard]
      exact hfiber_card
    have hrel_inertia:P.inertiaDeg (𝓞 ((oMR K))) = 2:=by
      rw [hcard_primes] at hquad
      simpa using hquad
    have hhalf:q5 (p:=p) ℓ hℓp=
        q4 (p:=p) ℓ hℓp/2:=
      (sU
        (p:=p) (K:=K) hp_odd hℓp hP_fin).1 hfix
    rw [hhalf]
    rw [hP_inertia,hrel_inertia] at hinertia_tower
    omega
  · have hfiber_card:fiber.card=2:=by
      rcases rD (K:=K) hP_fin with
        hsingle | hpair
      · exact (hfix hsingle.1).elim
      · have hpair_fiber:
            fiber=
              ({P,P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom} :
                Finset (Ideal (𝓞 K))) :=by
          simpa [fiber,hPPlus_eq] using hpair.2
        rw [hpair_fiber]
        rw [Finset.card_eq_two]
        exact ⟨P,P.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom,
          by simpa [eq_comm] using hpair.1,rfl⟩
    have hcard_primes: (Ideal.primesOver PPlus (𝓞 K)).ncard=2:=by
      rw [← hfiber_ncard]
      exact hfiber_card
    have hrel_inertia:P.inertiaDeg (𝓞 ((oMR K))) = 1:=by
      rw [hcard_primes] at hquad
      omega
    have hnot_even: ¬ Even (q4 (p:=p) ℓ hℓp) :=fun h_even=>
      hfix
        ((ru
          (p:=p) (K:=K) hp_odd hℓp hP_fin).2 h_even)
    have hself:q5 (p:=p) ℓ hℓp=
        q4 (p:=p) ℓ hℓp:=
      r8 (p:=p) hℓp hnot_even
    rw [hself]
    rw [hP_inertia,hrel_inertia] at hinertia_tower
    omega
omit [IsCMField K] in
lemma xs {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p)
    (PPlus:Ideal (𝓞 ((oMR K))))
    (hPPlus:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K)))) :
    PPlus.ramificationIdx ℤ =1:=by
  have:PPlus.IsPrime:=hPPlus.1
  have:PPlus.LiesOver (q0 ℓ) :=hPPlus.2
  obtain ⟨⟨P,hP_prime,hP_over_PPlus⟩⟩ :=PPlus.nonempty_primesOver (S:=𝓞 K)
  have hP_over:P ∈ Ideal.primesOver (q0 ℓ) (𝓞 K) :=by
    refine ⟨hP_prime,?_⟩
    exact Ideal.LiesOver.trans (A:=ℤ) (B:=𝓞 ((oMR K))) (C:=𝓞 K)
      (𝔓:=P) (P:=PPlus) (p:=q0 ℓ)
  have hram_tower:
      P.ramificationIdx ℤ =
        PPlus.ramificationIdx ℤ *P.ramificationIdx (𝓞 ((oMR K))) :=by
    simpa using Ideal.ramificationIdx_tower
      (R:=ℤ) (S:=𝓞 ((oMR K))) (T:=𝓞 K) (q:=PPlus) (r:=P)
  have hℓ_ne:q0 ℓ ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  have hram_abs:P.ramificationIdx ℤ =1:=by
    exact KummerCriterion.un (p:=p) (K:=K) hℓp P hP_over
  apply Nat.eq_one_of_dvd_one
  refine ⟨P.ramificationIdx (𝓞 ((oMR K))),?_⟩
  rw [← hram_tower,hram_abs]
lemma sx (hp_odd:p ≠ 2)
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) :
    (Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K)))).ncard=
      qo (p:=p) ℓ hℓp:=by
  have: (q0 ℓ).IsMaximal:=by
    simpa [q0] using Int.ideal_span_isMaximal_of_prime ℓ
  have hne: (q0 ℓ) ≠ ⊥ :=by
    rw [q0,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out:ℓ.Prime).ne_zero
  have hcoe: ((q9 (K:=K) ℓ :Finset (Ideal (𝓞 ((oMR K))))) :
      Set (Ideal (𝓞 ((oMR K))))) = Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=
    IsDedekindDomain.coe_primesOverFinset hne (𝓞 ((oMR K)))
  have hsum:
      ∑ PPlus ∈ q9 (K:=K) ℓ,
          PPlus.ramificationIdx ℤ *PPlus.inertiaDeg ℤ =Module.finrank ℚ ((oMR K)) :=by
    rw [← NumberField.RingOfIntegers.rank ((oMR K)),
      ← Ideal.sum_ramification_inertia_eq_finrank (q0 ℓ) (𝓞 ((oMR K))),
      ← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Equiv.setCongr hcoe) _ _ fun _ => rfl
  have hsum_const:
      (q9 (K:=K) ℓ).card*q5 (p:=p) ℓ hℓp=
        Module.finrank ℚ ((oMR K)) :=by
    calc
      (q9 (K:=K) ℓ).card*q5 (p:=p) ℓ hℓp
          = ∑ PPlus ∈ q9 (K:=K) ℓ,
              q5 (p:=p) ℓ hℓp:=by
              simp
      _= ∑ PPlus ∈ q9 (K:=K) ℓ,
              PPlus.ramificationIdx ℤ *PPlus.inertiaDeg ℤ :=by
              refine Finset.sum_congr rfl ?_
              intro PPlus hPPlus_fin
              have hPPlus:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=
                (qz (K:=K) (ℓ:=ℓ)).1 hPPlus_fin
              rw [xs (p:=p) (K:=K) hℓp PPlus hPPlus,
                rq (p:=p) (K:=K)
                  hp_odd hℓp PPlus hPPlus]
              simp
      _=Module.finrank ℚ ((oMR K)) :=hsum
  rw [rt (K:=K) (ℓ:=ℓ),
    uz (p:=p) (K:=K)] at hsum_const
  have hlocal:=sd (p:=p) hp_odd hℓp
  rw [s1 (p:=p) hp_odd] at hlocal
  have hd_pos:0 < q4 (p:=p) ℓ hℓp:=by
    dsimp [q4]
    exact orderOf_pos (qx (p:=p) ℓ hℓp)
  have hfd_pos:0 < q5 (p:=p) ℓ hℓp:=by
    by_cases hde:Even (q4 (p:=p) ℓ hℓp)
    · rcases hde with ⟨k,hk⟩
      rw [r9 (p:=p) hℓp ⟨k,hk⟩]
      omega
    · rw [r8 (p:=p) hℓp hde]
      exact hd_pos
  have hmul:
      (Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K)))).ncard*
        q5 (p:=p) ℓ hℓp=
          qo (p:=p) ℓ hℓp*q5 (p:=p) ℓ hℓp:=by
    omega
  exact Nat.eq_of_mul_eq_mul_right hfd_pos (by simpa [Nat.mul_comm] using hmul)
lemma s0 (hp_odd:p ≠ 2)
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓp:ℓ ≠ p) {s:ℂ} :
    qm (oMR K) ℓ s=
      (1- (ℓ:ℂ) ^ (-(q5 (p:=p) ℓ hℓp:ℂ) * s)) ^
        qo (p:=p) ℓ hℓp:=by
  classical
  have hcard_eq:
      (q9 (K:=K) ℓ).card=
        qo (p:=p) ℓ hℓp:=by
    rw [rt (K:=K) (ℓ:=ℓ)]
    exact sx (p:=p) (K:=K) hp_odd hℓp
  unfold qm
  change Finset.prod (q9 (K:=K) ℓ) (fun PPlus=>
      (1- (Ideal.absNorm PPlus:ℂ) ^ (-s))) =
        (1- (ℓ:ℂ) ^ (-(q5 (p:=p) ℓ hℓp:ℂ) * s)) ^
          qo (p:=p) ℓ hℓp
  have hprod_eq: ∀ PPlus ∈ q9 (K:=K) ℓ,
      (1- (Ideal.absNorm PPlus:ℂ) ^ (-s)) =
        1- (ℓ:ℂ) ^ (-(q5 (p:=p) ℓ hℓp:ℂ) * s) :=by
    intro PPlus hP
    have hPmem:PPlus ∈ Ideal.primesOver (q0 ℓ) (𝓞 ((oMR K))) :=
      (qz (K:=K) (ℓ:=ℓ)).1 hP
    have:PPlus.LiesOver (q0 ℓ) :=hPmem.2
    have:PPlus.LiesOver (Ideal.span {(ℓ:ℤ)}) :=hPmem.2
    have: (q0 ℓ).IsMaximal:=by
      simpa [q0] using Int.ideal_span_isMaximal_of_prime ℓ
    have:PPlus.IsMaximal:=Ideal.isMaximal_of_mem_primesOver hPmem
    have habsNorm:Ideal.absNorm PPlus=ℓ^ (q5 (p:=p) ℓ hℓp) :=by
      rw [← rq (p:=p) (K:=K)
        hp_odd hℓp PPlus hPmem,
        ← Ideal.inertiaDeg'_eq_inertiaDeg (p:=q0 ℓ) (q:=PPlus)]
      simpa [q0] using Ideal.absNorm_eq_pow_inertiaDeg' PPlus (Fact.out:ℓ.Prime)
    rw [habsNorm]
    push_cast
    have:=Complex.natCast_cpow_natCast_mul ℓ (q5 (p:=p) ℓ hℓp) (-s)
    rw [show-((q5 (p:=p) ℓ hℓp:ℂ)) * s=
        ((q5 (p:=p) ℓ hℓp:ℕ) : ℂ) * (-s) by ring,
      this]
  rw [Finset.prod_congr rfl hprod_eq,Finset.prod_const,hcard_eq]
omit [IsCMField K] in
lemma v4:
    qt p K ∈ Ideal.primesOver (q0 p) (𝓞 K) :=by
  refine ⟨zetaPrime_isPrime p K,?_⟩
  have:IsCyclotomicExtension {p^ (0+1)} ℚ K:=by
    simpa using (inferInstance:IsCyclotomicExtension {p} ℚ K)
  simpa [qt,q0] using
    (IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one (p:=p) (k:=0)
      (K:=K) (hζ:=IsCyclotomicExtension.zeta_spec (p^ (0+1)) ℚ K))
omit [IsCMField K] in
lemma xj:
    Ideal.primesOver (q0 p) (𝓞 K) = {qt p K} :=by
  classical
  obtain ⟨P,hP⟩ :=
    Set.ncard_eq_one.mp (sE (p:=p) (K:=K))
  have hzeta:qt p K=P:=by
    have hzeta_mem:=v4 (p:=p) (K:=K)
    rw [hP] at hzeta_mem
    simpa using hzeta_mem
  simpa [hzeta] using hP
lemma zg:
    qX p K ∈ Ideal.primesOver (q0 p) (𝓞 ((oMR K))) :=by
  refine ⟨inferInstance,?_⟩
  have:IsCyclotomicExtension {p^ (0+1)} ℚ K:=by
    simpa using (inferInstance:IsCyclotomicExtension {p} ℚ K)
  have hzeta_over: (qt p K).LiesOver (q0 p) :=by
    simpa [qt,q0] using
      (IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one (p:=p) (k:=0)
        (K:=K) (hζ:=IsCyclotomicExtension.zeta_spec (p^ (0+1)) ℚ K))
  rw [Ideal.liesOver_iff,qX,Ideal.under_under]
  exact Ideal.over_def (P:=qt p K) (A:=ℤ) (p:=q0 p)
lemma sb:
    Ideal.primesOver (q0 p) (𝓞 ((oMR K))) = {qX p K} :=by
  classical
  ext PPlus
  constructor
  · intro hPPlus
    have:PPlus.IsPrime:=hPPlus.1
    have:PPlus.LiesOver (q0 p) :=hPPlus.2
    obtain ⟨⟨P,hP_prime,hP_over_PPlus⟩⟩ :=PPlus.nonempty_primesOver (S:=𝓞 K)
    have hP:P ∈ Ideal.primesOver (q0 p) (𝓞 K) :=by
      refine ⟨hP_prime,?_⟩
      exact Ideal.LiesOver.trans (A:=ℤ) (B:=𝓞 ((oMR K))) (C:=𝓞 K)
        (𝔓:=P) (P:=PPlus) (p:=q0 p)
    have hP_eq:P=qt p K:=by
      rw [xj (p:=p) (K:=K)] at hP
      simpa using hP
    have hPPlus_eq:PPlus=qX p K:=by
      simpa [qX,hP_eq] using
        (Ideal.liesOver_iff _ _).1 (show P.LiesOver PPlus from inferInstance)
    simp [hPPlus_eq]
  · intro hPPlus
    rw [Set.mem_singleton_iff] at hPPlus
    simpa [hPPlus] using zg (p:=p) (K:=K)
lemma uw:
    (Ideal.primesOver (q0 p) (𝓞 ((oMR K)))).ncard=1:=by
  rw [sb (p:=p) (K:=K)]
  simp
lemma xw:
    (qX p K).inertiaDeg ℤ =1:=by
  have hinertia_tower:
      (qt p K).inertiaDeg ℤ =
        (qX p K).inertiaDeg ℤ *
          (qt p K).inertiaDeg (𝓞 ((oMR K))) :=by
    simpa using Ideal.inertiaDeg_tower
      (R:=ℤ) (S:=𝓞 ((oMR K))) (T:=𝓞 K) (q:=qX p K) (r:=qt p K)
  have hzeta_inertia:
      (qt p K).inertiaDeg ℤ =1:=by
    exact s3 (p:=p) (K:=K) (qt p K)
      (v4 (p:=p) (K:=K))
  rw [hzeta_inertia] at hinertia_tower
  exact Nat.eq_one_of_dvd_one <|
    ⟨(qt p K).inertiaDeg (𝓞 ((oMR K))),hinertia_tower⟩
lemma sW (PPlus:Ideal (𝓞 ((oMR K))))
    (hPPlus:PPlus ∈ Ideal.primesOver (q0 p) (𝓞 ((oMR K)))) :
    PPlus.inertiaDeg ℤ =1:=by
  have hPPlus_eq:PPlus=qX p K:=by
    rw [sb (p:=p) (K:=K)] at hPPlus
    simpa using hPPlus
  simpa [hPPlus_eq] using xw (p:=p) (K:=K)
lemma vs {s:ℂ} :
    qm (oMR K) p s=1- (p:ℂ) ^ (-s) :=by
  classical
  unfold qm qb q0
  have hne: (Ideal.span {(p:ℤ)} : Ideal ℤ) ≠ ⊥ :=by
    rw [Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have hcoe:=
    IsDedekindDomain.coe_primesOverFinset (p:= (Ideal.span {(p:ℤ)} : Ideal ℤ)) hne
      (𝓞 ((oMR K)))
  have hcard: (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)} : Ideal ℤ)
      (𝓞 ((oMR K)))).card=1:=by
    have hncard: ((Ideal.span {(p:ℤ)}).primesOver (𝓞 ((oMR K)))).ncard=1:=by
      simpa [q0] using uw (p:=p) (K:=K)
    rw [← hcoe] at hncard
    simpa using hncard
  obtain ⟨PPlus,hPPlus⟩ :=Finset.card_eq_one.mp hcard
  rw [hPPlus,Finset.prod_singleton]
  have hPPlus_mem:PPlus ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 ((oMR K))) :=by
    rw [← hcoe]
    rw [hPPlus]
    exact Finset.mem_singleton_self PPlus
  have:PPlus.LiesOver (Ideal.span {(p:ℤ)}) :=by
    simpa [q0] using hPPlus_mem.2
  have:PPlus.IsMaximal:=Ideal.isMaximal_of_mem_primesOver (by
    simpa [q0] using hPPlus_mem)
  have habsNorm:Ideal.absNorm PPlus=p^ (1:ℕ) :=by
    rw [← sW (p:=p) (K:=K) PPlus]
    · rw [← Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {(p:ℤ)}) PPlus]
      exact Ideal.absNorm_eq_pow_inertiaDeg' PPlus hp.out
    · simpa [q0] using hPPlus_mem
  rw [habsNorm]
  push_cast
  rw [pow_one]
end KummerCriterion
end
end Module25

/- The coefficient-count argument follows Mathlib's DedekindZeta.lean by Xavier Roblot (Apache 2.0). -/
noncomputable section
open Filter Ideal NumberField Topology Asymptotics
open scoped nonZeroDivisors

namespace OMA.KummerEuler
variable (K : Type*) [Field K] [NumberField K]

abbrev idealCount (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem summable_dedekind_coeffs {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealCount K n : ℂ)) s := by
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, idealCount, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (idealCount K n : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa using h

private theorem fiber_sum (s : ℂ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, LSeries.term (fun _ ↦ 1) s (absNorm I.1)) =
      LSeries.term (fun n ↦ (idealCount K n : ℂ)) s n := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (finite_setOfPred_absNorm_eq n).fintype
  have he (I : {I : Ideal (𝓞 K) // absNorm I = n}) : absNorm I.1 = n := I.2
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · simp [LSeries.term_of_ne_zero hn, idealCount, div_eq_mul_inv]

theorem hasSum_dedekind_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ LSeries.term (fun _ ↦ 1) s (absNorm I)) (dedekindZeta K s) := by
  classical
  let f := fun I : Ideal (𝓞 K) ↦ LSeries.term (fun _ ↦ 1) s (absNorm I)
  let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ absNorm I)
  have hsum : Summable (fun I ↦ ‖f I‖) := by
    apply e.summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    constructor
    · intro n
      let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).fintype
      exact Summable.of_finite
    · apply (summable_dedekind_coeffs K hs).norm.congr
      intro n
      let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).fintype
      have he (I : {I : Ideal (𝓞 K) // absNorm I = n}) : absNorm I.1 = n := I.2
      rw [← fiber_sum K s n]
      simp [e, f, Equiv.sigmaFiberEquiv, he, tsum_fintype]
  have h := (e.summable_iff.mpr hsum.of_norm).hasSum
  apply e.hasSum_iff.mp
  change HasSum _ (LSeries _ s)
  apply h.summable.hasSum_iff.mpr
  rw [h.summable.tsum_sigma]
  change (∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
    LSeries.term (fun _ ↦ 1) s (absNorm I.1)) = _
  simp only [fiber_sum]
  rfl

end OMA.KummerEuler

noncomputable section
open Filter NumberField IsDedekindDomain Topology
namespace OMA.KummerEuler
variable {K : Type*} [Field K] [NumberField K]
private abbrev PSpec (K : Type*) [Field K] := HeightOneSpectrum (𝓞 K)
private def clean (S : Finset (PSpec K)) (I : Ideal (𝓞 K)) :=
  ∀ Q ∈ S, ¬Q.asIdeal ∣ I

private theorem clean_mul {S : Finset (PSpec K)} {P : PSpec K}
    (hP : P ∉ S) (I : Ideal (𝓞 K)) : clean S (P.asIdeal * I) ↔ clean S I := by
  constructor
  · intro h Q hQ hd
    exact h Q hQ (dvd_mul_of_dvd_right hd _)
  · intro h Q hQ hd
    rcases Q.prime.dvd_mul.mp hd with hd | hd
    · have hass := (Q.prime.irreducible.dvd_irreducible_iff_associated P.prime.irreducible).mp hd
      exact hP ((HeightOneSpectrum.ext (associated_iff_eq.mp hass)) ▸ hQ)
    · exact h Q hQ hd

omit [NumberField K] in
private theorem clean_insert (S : Finset (PSpec K)) (P : PSpec K) (I : Ideal (𝓞 K))
    [DecidableEq (PSpec K)] : clean (insert P S) I ↔ ¬P.asIdeal ∣ I ∧ clean S I := by
  simp [clean]

open Classical in
private theorem sift_sum (w : Ideal (𝓞 K) →*₀ ℂ) {z : ℂ} (hz : HasSum w z)
    (S : Finset (PSpec K)) :
    HasSum (fun I ↦ if clean S I then w I else 0) ((∏ P ∈ S, (1 - w P.asIdeal)) * z) := by
  induction S using Finset.induction_on with
  | empty => simpa [clean] using hz
  | @insert P S hP ih =>
    let take := fun I : Ideal (𝓞 K) ↦ if P.asIdeal ∣ I then
      (if clean S I then w I else 0) else 0
    have hd : HasSum take ((w P.asIdeal) * ((∏ Q ∈ S, (1 - w Q.asIdeal)) * z)) := by
      have hinj : Function.Injective (P.asIdeal * ·) := mul_right_injective₀ P.ne_bot
      apply (hinj.hasSum_iff (f := take) ?_).mp
      · refine (ih.mul_left (w P.asIdeal)).congr_fun fun I ↦ ?_
        simp [take, Function.comp_apply, clean_mul hP, mul_ite]
      · intro I hi
        have hn : ¬ P.asIdeal ∣ I := by
          rintro ⟨J, rfl⟩
          exact hi ⟨J, rfl⟩
        simp [take, hn]
    rw [Finset.prod_insert hP, mul_assoc, sub_mul, one_mul]
    refine (ih.sub hd).congr_fun fun I ↦ ?_
    by_cases h : P.asIdeal ∣ I <;> simp [take, clean_insert, h]

theorem hasProd_ideal_sieve (w : Ideal (𝓞 K) →*₀ ℂ) {z : ℂ} (hz : HasSum w z) :
    HasProd (fun P : PSpec K ↦ (1 - w P.asIdeal)⁻¹) z := by
  classical
  let val := fun (S : Finset (PSpec K)) (I : Ideal (𝓞 K)) ↦ if clean S I then w I else 0
  have hlim (I : Ideal (𝓞 K)) :
      Tendsto (fun S ↦ val S I) atTop (𝓝 (if I = 1 then 1 else 0)) := by
    by_cases hI : I = 1
    · subst I
      have hone (S : Finset (PSpec K)) : clean S 1 := fun P _ hd ↦ P.prime.not_isUnit (isUnit_iff_dvd_one.mpr hd)
      simp only [val, if_pos (hone _), map_one]
      exact tendsto_const_nhds
    · by_cases h0 : I = 0
      · subst I
        simp only [val, map_zero, ite_self, if_neg hI]
        exact tendsto_const_nhds
      obtain ⟨J, hJ, hd⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ hI (by simpa only [Ideal.one_eq_top] using (Ideal.isUnit_iff.mp hu))) h0
      let P : PSpec K := ⟨J, (Ideal.prime_iff_isPrime hJ.ne_zero).mp hJ.prime, hJ.ne_zero⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({P} : Finset (PSpec K))] with S hS
      have hn : ¬ clean S I := fun h ↦ h P (hS (Finset.mem_singleton_self _)) hd
      simp only [val, if_neg hn, if_neg hI]
  have hdom : ∀ᶠ S in atTop, ∀ I, ‖val S I‖ ≤ ‖w I‖ :=
    .of_forall (fun S I ↦ by by_cases h : clean S I <;> simp [val, h])
  have hlimit := tendsto_tsum_of_dominated_convergence hz.summable.norm hlim hdom
  have h1 : Tendsto (fun S : Finset (PSpec K) ↦ (∏ P ∈ S, (1 - w P.asIdeal)) * z) atTop (𝓝 1) := by
    simpa only [val, (sift_sum w hz _).tsum_eq, tsum_ite_eq] using hlimit
  have hz0 : z ≠ 0 := by
    intro hz0
    simp [hz0] at h1
  have hinv := (tendsto_const_nhds (x := z)).div h1 (by norm_num : (1 : ℂ) ≠ 0)
  change Tendsto (fun S : Finset (PSpec K) ↦ ∏ P ∈ S, (1 - w P.asIdeal)⁻¹) atTop (𝓝 z)
  simpa [Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, hz0] using
    (show Tendsto (fun S : Finset (PSpec K) ↦ z / ((∏ P ∈ S, (1 - w P.asIdeal)) * z)) atTop (𝓝 (z / 1)) from hinv)

end OMA.KummerEuler

/- Adapted from KummerCriterion (Riccardo Brasca) and Tau Ceti contributors, Apache 2.0. -/
noncomputable section
open IsDedekindDomain NumberField
open scoped Topology nonZeroDivisors
namespace OMA.KummerEuler
variable {K : Type*} [Field K] [NumberField K]
noncomputable def rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ 𝔭.asIdeal)

omit [NumberField K] in
/-- The defining formula for `TauCeti.rationalPrimeBelow`. -/
theorem rationalPrimeBelow_def (𝔭 : HeightOneSpectrum (𝓞 K)) :
    rationalPrimeBelow 𝔭 = Ideal.absNorm (Ideal.under ℤ 𝔭.asIdeal) := by
  rw [rationalPrimeBelow]

omit [NumberField K] in
/-- The prime of `ℤ` below a height-one prime `𝔭` of `𝓞 K` is the ideal generated by
`TauCeti.rationalPrimeBelow 𝔭`.  This is the bridge that lets a fibre of the map
`rationalPrimeBelow` be recognised as a set of primes over one ideal of `ℤ`. -/
theorem under_eq_span_rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Ideal.under ℤ 𝔭.asIdeal = Ideal.span {(rationalPrimeBelow 𝔭 : ℤ)} := by
  rw [rationalPrimeBelow_def, Int.ideal_span_absNorm_eq_self]

omit [NumberField K] in
/-- The rational prime below a height-one prime really is a prime number. -/
theorem prime_rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (rationalPrimeBelow 𝔭).Prime := by
  have : NeZero 𝔭.asIdeal := ⟨𝔭.ne_bot⟩
  exact Nat.absNorm_under_prime 𝔭.asIdeal

end OMA.KummerEuler
namespace KummerCriterion
variable (K : Type*) [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L]
theorem regroupIdealEulerProduct {s : ℂ} (hprodIdeal : HasProd
    (fun P : HeightOneSpectrum (𝓞 L) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
    (NumberField.dedekindZeta L s)) :
    HasProd (fun q : Nat.Primes ↦ (qm L (q : ℕ) s)⁻¹)
      (NumberField.dedekindZeta L s) := by
  classical
  let below : IsDedekindDomain.HeightOneSpectrum (𝓞 L) → Nat.Primes :=
    fun P ↦ ⟨OMA.KummerEuler.rationalPrimeBelow P, OMA.KummerEuler.prime_rationalPrimeBelow P⟩
  have hprod := (Equiv.sigmaFiberEquiv below).hasProd_iff.mpr
    hprodIdeal
  refine hprod.sigma fun q ↦ ?_
  have : Fact (q : ℕ).Prime := ⟨q.property⟩
  have hq : q0 (q : ℕ) ≠ ⊥ := by
    simpa [q0, Ideal.span_singleton_eq_bot] using q.property.ne_zero
  have : (q0 (q : ℕ)).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime (q : ℕ)
  have hmem (P : Ideal (𝓞 L)) :
      P ∈ qb L (q : ℕ) ↔
        P ∈ Ideal.primesOver (q0 (q : ℕ)) (𝓞 L) :=
    IsDedekindDomain.mem_primesOverFinset_iff hq (𝓞 L)
  let e : {P // below P = q} ≃ ↥(qb L (q : ℕ)) :=
    { toFun := fun P ↦ ⟨P.val.asIdeal, (hmem _).mpr ⟨P.val.isPrime, ⟨by
        have hbelow := congr($(P.property).val)
        change OMA.KummerEuler.rationalPrimeBelow P.val = (q : ℕ) at hbelow
        rw [OMA.KummerEuler.under_eq_span_rationalPrimeBelow, hbelow]
        rfl⟩⟩⟩
      invFun := fun P ↦
        let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
          ⟨P.val, ((hmem _).mp P.property).1,
            Ideal.ne_bot_of_mem_primesOver hq ((hmem _).mp P.property)⟩
        ⟨Q, Subtype.ext (by
          change OMA.KummerEuler.rationalPrimeBelow Q = (q : ℕ)
          rw [OMA.KummerEuler.rationalPrimeBelow_def, ← ((hmem _).mp P.property).2.over]
          simp [q0])⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfinite := hasProd_fintype (fun P : ↥(qb L (q : ℕ)) ↦
    (1 - (Ideal.absNorm P.val : ℂ) ^ (-s))⁻¹)
  rw [Finset.prod_coe_sort (qb L (q : ℕ))
    (fun P ↦ (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹), Finset.prod_inv_distrib] at hfinite
  exact e.hasProd_iff.mpr hfinite

end KummerCriterion

open NumberField IsDedekindDomain
namespace OMA.KummerEuler

theorem dedekindZeta_eulerProduct_hasProd {K : Type*} [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let w : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I ↦ (Ideal.absNorm I : ℂ) ^ (-s)
      map_zero' := by simp only [map_zero, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      map_one' := by simp only [map_one, Nat.cast_one, Complex.one_cpow]
      map_mul' := fun I J ↦ by
        rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow] }
  apply hasProd_ideal_sieve w
  refine (hasSum_dedekind_ideals K hs).congr_fun fun I ↦ ?_
  symm
  change LSeries.term (fun _ ↦ 1) s (Ideal.absNorm I) = (Ideal.absNorm I : ℂ) ^ (-s)
  by_cases h : Ideal.absNorm I = 0
  · simp [h, hs0]
  · rw [LSeries.term_of_ne_zero h, Complex.cpow_neg, one_div]

end OMA.KummerEuler

namespace KummerCriterion
theorem dedekindZeta_hasProd (L : Type*) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun q : Nat.Primes ↦ (qm L (q : ℕ) s)⁻¹) (dedekindZeta L s) :=
  regroupIdealEulerProduct L (OMA.KummerEuler.dedekindZeta_eulerProduct_hasProd hs)
end KummerCriterion

end

-- Source: KummerCriterion.ZetaFactorisation.EulerProduct
section Module27
noncomputable section
open NumberField
open scoped Topology nonZeroDivisors
namespace KummerCriterion
section ZetaFactorisation
variable (p:ℕ) [hp:Fact p.Prime]
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma sH (χ:DirichletCharacter ℂ p) {s:ℂ}
    (hs:1 < s.re) :
    DirichletCharacter.LFunction χ s=
      ∏' q :Nat.Primes,(1-χ ((q:ℕ) : ZMod p) * ((q:ℕ) : ℂ) ^ (-s))⁻¹:=by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_tprod χ hs]

end ZetaFactorisation
end KummerCriterion
end
end Module27
-- Source: KummerCriterion.HMinus.KplusEulerProduct
section Module28
noncomputable section
open NumberField
open scoped BigOperators Topology nonZeroDivisors
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma zB (hp_odd:p ≠ 2) {s:ℂ} (hs:1 < s.re) :
    NumberField.dedekindZeta (oMR K) s =
      ∏' q :Nat.Primes,(qm (oMR K) (q:ℕ) s)⁻¹:=by
  exact (KummerCriterion.dedekindZeta_hasProd _ hs).tprod_eq.symm

lemma ze {s:ℂ} (hs:1 < s.re) :
    r1 p s=
      ∏' q :Nat.Primes,
        ∏ χ ∈ qi (p:=p),
          (1-χ ((q:ℕ) : ZMod p) * ((q:ℕ) : ℂ) ^ (-s))⁻¹:=by
  classical
  unfold r1
  rw [Finset.prod_congr rfl (fun χ _=> sH p χ hs)]
  exact (Multipliable.tprod_finsetProd
    (s:=qi (p:=p))
    (fun χ _=> (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).multipliable)).symm
lemma y3 {s:ℂ} (hs:1 < s.re) :
    r1 p s=
      ∏' q :Nat.Primes,(qI (p:=p) (q:ℕ) s)⁻¹:=by
  classical
  rw [ze (p:=p) hs]
  refine tprod_congr fun q => ?_
  unfold qI
  rw [Finset.prod_inv_distrib]
lemma yo {s:ℂ} :
    qI (p:=p) p s=1:=by
  classical
  exact Finset.prod_eq_one fun χ _=> by
    rw [ZMod.natCast_self,MulChar.map_nonunit _ not_isUnit_zero,zero_mul,sub_zero]
lemma zp (hp_odd:p ≠ 2)
    {q:Nat.Primes} (hq: (q:ℕ) ≠ p) {s:ℂ} :
    qm (oMR K) (q:ℕ) s =
      (1- ((q:ℕ) : ℂ) ^ (-s)) * qI (p:=p) (q:ℕ) s :=by
  have:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  have:Fact (q:ℕ).Prime:= ⟨q.2⟩
  rw [s0 (p:=p) (K:=K) hp_odd hq]
  symm
  simpa [neg_mul] using
    (uv
      (p:=p) hp_odd hq (s:=s))
lemma y8 (hp_odd:p ≠ 2) {s:ℂ} :
    qm (oMR K) p s=
      (1- (p:ℂ) ^ (-s)) * qI (p:=p) p s:=by
  have:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  rw [yo (p:=p),mul_one,vs (p:=p) (K:=K)]
lemma yE (hp_odd:p ≠ 2) {q:Nat.Primes} {s:ℂ} :
    qm (oMR K) (q:ℕ) s =
      (1- ((q:ℕ) : ℂ) ^ (-s)) * qI (p:=p) (q:ℕ) s :=by
  by_cases hq: (q:ℕ) = p
  · have hq':q= ⟨p,Fact.out⟩ :=by
      apply Subtype.ext
      simpa using hq
    subst hq'
    exact y8 (p:=p) (K:=K) hp_odd
  · exact zp (p:=p) (K:=K) hp_odd hq
theorem uW
    (hp_odd:p ≠ 2) {s:ℂ} (hs:1 < s.re) :
    NumberField.dedekindZeta (oMR K) s =riemannZeta s *r1 p s:=by
  have hmul_riem:
      Multipliable (fun q :Nat.Primes=> (1- ((q:ℕ) : ℂ) ^ (-s))⁻¹) :=
    (riemannZeta_eulerProduct_hasProd hs).multipliable
  have hmul_even:
      Multipliable (fun q :Nat.Primes=> (qI (p:=p) (q:ℕ) s)⁻¹) :=by
    classical
    have h1:
        (fun q :Nat.Primes=> (qI (p:=p) (q:ℕ) s)⁻¹) =
          (fun q :Nat.Primes=>
            ∏ χ ∈ qi (p:=p),
              (1-χ ((q:ℕ) : ZMod p) * ((q:ℕ) : ℂ) ^ (-s))⁻¹) :=by
      funext q
      unfold qI
      rw [Finset.prod_inv_distrib]
    rw [h1]
    exact multipliable_prod (s:=qi (p:=p)) fun χ _=>
      (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).multipliable
  calc
    NumberField.dedekindZeta (oMR K) s
        = ∏' q :Nat.Primes,(qm (oMR K) (q:ℕ) s)⁻¹:=
            zB (p:=p) (K:=K) hp_odd hs
    _= ∏' q :Nat.Primes,
          ((1- ((q:ℕ) : ℂ) ^ (-s))⁻¹*
            (qI (p:=p) (q:ℕ) s)⁻¹) :=by
            refine tprod_congr fun q => ?_
            rw [yE (p:=p) (K:=K) hp_odd,mul_inv_rev,mul_comm]
    _= (∏' q :Nat.Primes,(1- ((q:ℕ) : ℂ) ^ (-s))⁻¹) *
          (∏' q :Nat.Primes,(qI (p:=p) (q:ℕ) s)⁻¹) :=by
            rw [Multipliable.tprod_mul hmul_riem hmul_even]
    _=riemannZeta s *r1 p s:=by
            rw [riemannZeta_eulerProduct_tprod hs,y3 (p:=p) hs]
theorem vV:
    Filter.Tendsto
      (fun s :ℝ ↦ (s-1) * (riemannZeta (s:ℂ) * r1 p (s:ℂ)))
      (𝓝[>] 1)
      (𝓝 (r1 p (1:ℂ))) :=by
  classical
  have h_cont:Continuous (r1 p) :=
    continuous_finsetProd _ fun χ hχ=>
      (DirichletCharacter.differentiable_LFunction (Finset.mem_filter.mp hχ).2.2).continuous
  have h_embed:
      Filter.Tendsto (fun s :ℝ=> (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
        by
          filter_upwards [self_mem_nhdsWithin] with s hs h
          exact absurd (Complex.ofReal_injective h) (ne_of_gt hs)⟩
  have h_zeta:Filter.Tendsto (fun s :ℝ=> ((s:ℂ) - 1) * riemannZeta (s:ℂ))
      (𝓝[>] (1:ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp h_embed
  have h_lprod:Filter.Tendsto (fun s :ℝ=> r1 p (s:ℂ))
      (𝓝[>] (1:ℝ)) (𝓝 (r1 p 1)) :=
    (h_cont.tendsto 1).comp (h_embed.mono_right nhdsWithin_le_nhds)
  have h_prod:=h_zeta.mul h_lprod
  rw [one_mul] at h_prod
  refine (Filter.tendsto_congr' ?_).mp h_prod
  filter_upwards [self_mem_nhdsWithin] with s _
  ring
theorem vg (hp_odd:p ≠ 2) :
    Filter.Tendsto
      (fun s :ℝ ↦ (s-1) * NumberField.dedekindZeta (oMR K) (s:ℂ))
      (𝓝[>] 1)
      (𝓝 (r1 p (1:ℂ))) :=by
  refine (Filter.tendsto_congr' ?_).mp
    (vV (p:=p))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [uW
    (p:=p) (K:=K) hp_odd (by exact_mod_cast hs)]
theorem vc (hp_odd:p ≠ 2) :
    ((NumberField.dedekindZeta_residue (oMR K) : ℝ) : ℂ) = r1 p (1:ℂ) :=
  tendsto_nhds_unique (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (oMR K))
    (vg (p:=p) (K:=K) hp_odd)
end KummerCriterion
end
end Module28
-- Source: KummerCriterion.LValueAtOne.Cosine
section Module29
noncomputable section
open Filter
open scoped BigOperators Topology
namespace KummerCriterion
section LValueAtOne
variable (p:ℕ) [hp:Fact p.Prime]
lemma x9 {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) (n:ℕ) :
    ‖∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i)‖ ≤
      2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
  let z :ℂ:=Complex.exp ((2*Real.pi*x) * Complex.I)
  have hz_ne_one:z ≠ 1:=by
    intro hz
    have hexp:Complex.exp ((2*Real.pi*x) * Complex.I) = 1:=by simpa [z] using hz
    obtain ⟨m,hm⟩ :=Complex.exp_eq_one_iff.mp hexp
    have him:2*Real.pi*x= (m:ℝ) * (2*Real.pi) :=by
      simpa using congrArg Complex.im hm
    have hm_pos: (0:ℝ) < m:=by nlinarith [Real.pi_pos,hx₀,him]
    have hm_lt_one: (m:ℝ) < 1:=by nlinarith [Real.pi_pos,hx₁,him]
    have hm_pos_int:0 < m:=by exact_mod_cast hm_pos
    have hm_lt_one_int:m < 1:=by exact_mod_cast hm_lt_one
    lia
  have hre:
      ((∑ i ∈ Finset.range n,z^i).re:ℝ) =
        ∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i) :=by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _=> ?_
    rw [show z ^i=Complex.exp (((2*Real.pi*x*i:ℝ) : ℂ) * Complex.I) by
      rw [← Complex.exp_nat_mul]
      congr 1
      norm_num
      ring,Complex.exp_ofReal_mul_I_re]
  have hgeom: ‖∑ i ∈ Finset.range n,z^i‖ ≤ 2/ ‖z-1‖ :=by
    calc
      ‖∑ i ∈ Finset.range n,z^i‖ = ‖(z^n-1) / (z-1)‖ :=by
        rw [geom_sum_eq hz_ne_one]
      _= ‖z^n-1‖ / ‖z-1‖ :=by rw [Complex.norm_div]
      _ ≤ 2/ ‖z-1‖ :=by
        have hden:0 < ‖z-1‖ :=norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
        have hnum: ‖z^n-1‖ ≤ 2:=by
          calc
            ‖z^n-1‖ ≤ ‖z^n‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
            _=1+1:=by
              rw [norm_pow]
              have hz_norm: ‖z‖ = 1:=by
                simpa [z] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)
              rw [hz_norm]
              simp
            _=2:=by norm_num
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)
  calc
    ‖∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i)‖
      = ‖((∑ i ∈ Finset.range n,z^i).re:ℝ)‖ :=by rw [hre]
    _ ≤ ‖∑ i ∈ Finset.range n,z^i‖ :=by
      simpa using (RCLike.norm_re_le_norm (∑ i ∈ Finset.range n,z^i))
    _ ≤ 2/ ‖z-1‖ :=hgeom
    _=2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
      simp [z,norm_sub_rev]
lemma yj (x:ℝ) (i:ℕ) :
    Continuous fun s :ℝ=>
      Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (s:ℂ)) :=by
  refine Continuous.div continuous_const ?_ ?_
  · exact Continuous.const_cpow Complex.continuous_ofReal (Or.inl (Nat.cast_add_one_ne_zero i))
  · intro s h
    exact (Nat.cast_add_one_ne_zero i) ((Complex.cpow_eq_zero_iff _ _).mp h).1
lemma yG (x s :ℝ) (hs:1 < s) :
    HasSum (fun n :ℕ=> Real.cos (2*Real.pi*x* (n+1)) / ((n+1:ℂ) ^ (s:ℂ)))
      (HurwitzZeta.cosZeta x s) :=by
  let f :ℕ → ℂ:=fun n => Real.cos (2*Real.pi*x*n) / ((n:ℂ) ^ (s:ℂ))
  have hfull:HasSum f (HurwitzZeta.cosZeta x s) :=by
    simpa [f] using HurwitzZeta.hasSum_nat_cosZeta x (show 1 < ((s:ℂ)).re by simpa)
  have hshift:HasSum (fun n :ℕ=> f (n+1)) (∑' n :ℕ,f (n+1)) :=
    ((summable_nat_add_iff 1).2 hfull.summable).hasSum
  have hfull':HasSum f (f 0 + ∑' n :ℕ,f (n+1)) :=hshift.zero_add
  have hvalue: (∑' n :ℕ,f (n+1)) = HurwitzZeta.cosZeta x s:=by
    have hs0: ((s:ℂ)) ≠ 0:=by
      exact_mod_cast (show s ≠ 0 by linarith)
    have hf0:f 0=0:=by
      simp [f,hs0]
    have:=tendsto_nhds_unique hfull'.tendsto_sum_nat hfull.tendsto_sum_nat
    simpa [hf0] using this
  exact hvalue ▸ hshift.congr_fun (fun n => by simp [f])
lemma z7 {x s :ℝ} (hx₀:0 < x) (hx₁:x < 1) (hs:1 ≤ s)
    (m n :ℕ) :
    ‖∑ i ∈ Finset.range n,
        Real.cos (2*Real.pi*x* (m+i+1)) / (((m+i+1:ℕ) : ℂ) ^ (s:ℂ))‖ ≤
      (8/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖) *
        (1/ (m+1:ℝ) ^ s) :=by
  let a :ℕ → ℝ:=fun k => 1 / (k+1:ℝ) ^ s
  let z :ℕ → ℂ:=fun k => Real.cos (2*Real.pi*x* (k+1))
  have ha:Antitone a :=by
    intro i j hij
    have hij': (i+1:ℝ) ≤ j+1:=by exact_mod_cast Nat.succ_le_succ hij
    have hi_pos:0 < (i+1:ℝ) :=by positivity
    have hs_nonneg:0 ≤ s:=le_trans zero_lt_one.le hs
    have hpow: (i+1:ℝ) ^ s ≤ (j+1:ℝ) ^ s:=
      Real.rpow_le_rpow hi_pos.le hij' hs_nonneg
    simpa [a,one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hi_pos _) hpow
  have ha_nonneg: ∀ k,0 ≤ a k:=by
    intro k
    positivity
  have hzbound:
      ∀ k,‖∑ i ∈ Finset.range k,z i‖ ≤
        4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
    intro k
    let f :ℕ → ℝ:=fun i => Real.cos (2*Real.pi*x*i)
    have hsum0:=Finset.sum_range_add f 1 k
    have hsum:
        ∑ i ∈ Finset.range k,Real.cos (2*Real.pi*x* (i+1)) =
          ∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i) - 1:=by
      rw [Finset.sum_range_one] at hsum0
      calc
        ∑ i ∈ Finset.range k,Real.cos (2*Real.pi*x* (i+1))
            = ∑ i ∈ Finset.range k,f (1+i) :=by simp [f,add_comm]
        _= ∑ i ∈ Finset.range (k+1),f i-f 0:=
              eq_sub_iff_add_eq.mpr (by
                simpa [add_comm,add_left_comm,add_assoc,Nat.add_comm] using hsum0.symm)
        _= ∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i) - 1:=by simp [f]
    rw [show (∑ i ∈ Finset.range k,z i) =
        ((∑ i ∈ Finset.range k,Real.cos (2*Real.pi*x* (i+1)) : ℝ) : ℂ) by
          simp [z,Complex.ofReal_sum]]
    rw [Complex.norm_real,hsum]
    calc
      |∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i) - 1|
          ≤ |∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i) - 0| +
              |0- (1:ℝ)| :=by
              simpa using
                abs_sub_le
                  (∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i)) 0 1
      _ ≤ |∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i)| + 1:=by simp
      _ ≤ (2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖) + 1:=by
            have hcos:
                |∑ i ∈ Finset.range (k+1),Real.cos (2*Real.pi*x*i)| ≤
                  2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
              simpa using x9 hx₀ hx₁ (k+1)
            exact add_le_add hcos le_rfl
      _ ≤ 2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ +
            2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
            have hdenom:
                1 ≤ 2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
              have hnorm: ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ ≤ 2:=by
                calc
                  ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖
                      ≤ ‖(1:ℂ)‖ + ‖Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=
                        norm_sub_le _ _
                  _=1+1:=by
                        rw [norm_one]
                        simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)
                  _=2:=by norm_num
              have hzero: (1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I) ≠ 0:=by
                intro hzero
                have hexp:Complex.exp ((2*Real.pi*x) * Complex.I) = 1:=by
                  simpa [eq_comm] using sub_eq_zero.mp hzero
                obtain ⟨m,hm⟩ :=Complex.exp_eq_one_iff.mp hexp
                have him:2*Real.pi*x= (m:ℝ) * (2*Real.pi) :=by
                  simpa using congrArg Complex.im hm
                have hm_pos: (0:ℝ) < m:=by nlinarith [Real.pi_pos,hx₀,him]
                have hm_lt_one: (m:ℝ) < 1:=by nlinarith [Real.pi_pos,hx₁,him]
                have hm_pos_int:0 < m:=by exact_mod_cast hm_pos
                have hm_lt_one_int:m < 1:=by exact_mod_cast hm_lt_one
                lia
              have hden_pos:0 < ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=
                norm_pos_iff.mpr hzero
              simpa using (one_le_div hden_pos).2 hnorm
            linarith
      _=4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by ring
  calc
    ‖∑ i ∈ Finset.range n,
        Real.cos (2*Real.pi*x* (m+i+1)) / (((m+i+1:ℕ) : ℂ) ^ (s:ℂ))‖
        = ‖∑ i ∈ Finset.range n,a (m+i) • z (m+i)‖ :=by
            congr 1
            refine Finset.sum_congr rfl fun i hi=> ?_
            have hcpow:
                (((m+i+1:ℕ) : ℂ) ^ (s:ℂ)) =
                  ((((m+i+1:ℕ) : ℝ) ^ s:ℝ) : ℂ) :=by
              simpa using
                (Complex.ofReal_cpow (x:= (m+i+1:ℝ)) (by positivity) (y:=s)).symm
            rw [hcpow]
            simp [a,z,div_eq_mul_inv,mul_comm,mul_left_comm]
    _ ≤ (2* (4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖)) * a m :=
          rA ha ha_nonneg hzbound m n
    _= (8/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖) *
          (1/ (m+1:ℝ) ^ s) :=by
          have hcoef:
              (2* (4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖)) =
                8/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
            ring
          rw [hcoef]
lemma xG {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) :
    ∃ l :ℝ,
      Tendsto
        (fun n ↦
          ∑ i ∈ Finset.range n,if i =0 then 0 else Real.cos (2*Real.pi*x*i) / i)
        atTop (𝓝 l) :=by
  let f :ℕ → ℝ:=fun n => if n =0 then 1 else 1 /n
  let z :ℕ → ℝ:=fun n => if n =0 then 0 else Real.cos (2*Real.pi*x*n)
  have hf:Antitone f :=by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [f]
      · simp [f,hb.ne']
        have hb1: (1:ℝ) ≤ b:=by exact_mod_cast Nat.succ_le_of_lt hb
        simpa [one_div] using one_div_le_one_div_of_le zero_lt_one hb1
    · have hb:0 < b:=lt_of_lt_of_le ha hab
      simp [f,ha.ne',(Nat.ne_of_gt hb)]
      have ha': (0:ℝ) < a:=by exact_mod_cast ha
      have hab': (a:ℝ) ≤ b:=by exact_mod_cast hab
      simpa [one_div] using one_div_le_one_div_of_le ha' hab'
  have hf0:Tendsto f atTop (𝓝 0) :=by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa [f]
      using
        (tendsto_one_div_add_atTop_nhds_zero_nat:
          Tendsto (fun n :ℕ=> 1 / (n+1:ℝ)) atTop (𝓝 0))
  have hbound:
      ∀ n,‖∑ i ∈ Finset.range n,z i‖ ≤
        4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · have:0 ≤ 4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
        positivity
      simpa [z] using this
    · let g :ℕ → ℝ:=fun i => Real.cos (2*Real.pi*x*i)
      have hz0:=Finset.sum_range_add z 1 (n-1)
      have hg0:=Finset.sum_range_add g 1 (n-1)
      have hsum:
          ∑ i ∈ Finset.range n,z i=
            ∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i) - 1:=by
        have hn':1+ (n-1) = n:=by
          simpa [Nat.add_comm] using Nat.succ_pred_eq_of_pos hn
        have hz0':
            ∑ x ∈ Finset.range n,z x=
              ∑ x ∈ Finset.range 1,z x+ ∑ x ∈ Finset.range (n-1),z (1+x) :=by
          simpa [hn',add_comm] using hz0
        have hg0':
            ∑ x ∈ Finset.range n,g x=
              ∑ x ∈ Finset.range 1,g x+ ∑ x ∈ Finset.range (n-1),g (1+x) :=by
          simpa [hn',add_comm] using hg0
        rw [Finset.sum_range_one] at hz0' hg0'
        calc
          ∑ i ∈ Finset.range n,z i=z 0+ ∑ i ∈ Finset.range (n-1),z (1+i) :=by
            simpa [add_comm,add_left_comm,add_assoc,Nat.add_comm] using hz0'
          _= ∑ i ∈ Finset.range (n-1),g (1+i) :=by simp [z,g]
          _= ∑ i ∈ Finset.range n,g i-g 0:=
                eq_sub_iff_add_eq.mpr (by
                  simpa [add_comm,add_left_comm,add_assoc,Nat.add_comm] using hg0'.symm)
          _= ∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i) - 1:=by simp [g]
      rw [hsum]
      calc
        |∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i) - 1|
            ≤ |∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i) - 0| +
                |0- (1:ℝ)| :=by
                simpa using
                  abs_sub_le
                    (∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i)) 0 1
        _ ≤ |∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i)| + 1:=by simp
        _ ≤ (2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖) + 1:=by
              have hcos:
                  |∑ i ∈ Finset.range n,Real.cos (2*Real.pi*x*i)| ≤
                    2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
                simpa using x9 hx₀ hx₁ n
              exact add_le_add hcos le_rfl
        _ ≤ 2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ +
              2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
              have hnorm: ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ ≤ 2:=by
                calc
                  ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖
                      ≤ ‖(1:ℂ)‖ + ‖Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=
                        norm_sub_le _ _
                  _=1+1:=by
                        rw [norm_one]
                        simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)
                  _=2:=by norm_num
              have hzero: (1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I) ≠ 0:=by
                intro hzero
                have hexp:Complex.exp ((2*Real.pi*x) * Complex.I) = 1:=by
                  simpa [eq_comm] using sub_eq_zero.mp hzero
                obtain ⟨m,hm⟩ :=Complex.exp_eq_one_iff.mp hexp
                have him:2*Real.pi*x= (m:ℝ) * (2*Real.pi) :=by
                  simpa using congrArg Complex.im hm
                have hm_pos: (0:ℝ) < m:=by nlinarith [Real.pi_pos,hx₀,him]
                have hm_lt_one: (m:ℝ) < 1:=by nlinarith [Real.pi_pos,hx₁,him]
                have hm_pos_int:0 < m:=by exact_mod_cast hm_pos
                have hm_lt_one_int:m < 1:=by exact_mod_cast hm_lt_one
                lia
              have hden_pos:0 < ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=
                norm_pos_iff.mpr hzero
              have hdenom:
                  1 ≤ 2/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
                simpa using (one_le_div hden_pos).2 hnorm
              linarith
        _=4/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by ring
  have hcauchy:=hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 hbound
  obtain ⟨l,hl⟩ :=cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l,?_⟩
  have hseries:
      (fun n ↦ ∑ i ∈ Finset.range n,f i • z i) =
        fun n ↦
          ∑ i ∈ Finset.range n,if i =0 then 0 else Real.cos (2*Real.pi*x*i) / i:=by
    funext n
    refine Finset.sum_congr rfl fun i _=> ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [f,z]
    · simp [f,z,hi.ne',smul_eq_mul,div_eq_mul_inv,mul_comm]
  exact hseries ▸ hl
lemma zU {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) :
    Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n,if i =0 then 0 else Real.cos (2*Real.pi*x*i) / i)
      atTop (𝓝 (-Real.log (2*Real.sin (Real.pi*x)))) :=by
  obtain ⟨l,hl⟩ :=xG hx₀ hx₁
  let coeff:ℕ → ℝ:=fun n =>
    if n =0 then 0 else Real.cos (2*Real.pi*x*n) / n
  have habel:
      Tendsto (fun r :ℝ=> ∑' n,coeff n *r^n) (𝓝[<] 1) (𝓝 l) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have hcoeff:
      Set.EqOn
        (fun r :ℝ=> ∑' n,coeff n *r^n)
        (fun r :ℝ=>
          -Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖)
        (Set.Ioo 0 1) :=by
    intro r hr
    have hr₀:0 ≤ r:=hr.1.le
    have hr₁:r < 1:=hr.2
    calc
      ∑' n :ℕ,coeff n *r^n
          = ∑' n :ℕ,(r^n/n) * Real.cos (2*Real.pi*x*n) :=by
              refine tsum_congr fun n :ℕ=> ?_
              rcases n.eq_zero_or_pos with rfl | hn
              · simp [coeff]
              · simp [coeff,hn.ne',div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
      _= -Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=
            (t0 x r hr₀ hr₁).tsum_eq
  have habel':
      Tendsto
        (fun r :ℝ=>
          -Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖)
        (𝓝[<] 1) (𝓝 l) :=
    Tendsto.congr' (hcoeff.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one)) habel
  have hzero:
      (1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I) ≠ 0:=by
    intro hzero
    have hexp:Complex.exp ((2*Real.pi*x) * Complex.I) = 1:=by
      simpa [eq_comm] using sub_eq_zero.mp hzero
    obtain ⟨m,hm⟩ :=Complex.exp_eq_one_iff.mp hexp
    have him:2*Real.pi*x= (m:ℝ) * (2*Real.pi) :=by
      simpa using congrArg Complex.im hm
    have hm_pos: (0:ℝ) < m:=by nlinarith [Real.pi_pos,hx₀,him]
    have hm_lt_one: (m:ℝ) < 1:=by nlinarith [Real.pi_pos,hx₁,him]
    have hm_pos_int:0 < m:=by exact_mod_cast hm_pos
    have hm_lt_one_int:m < 1:=by exact_mod_cast hm_lt_one
    lia
  have hcont:
      Tendsto
        (fun r :ℝ=>
          -Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖)
        (𝓝[<] 1)
        (𝓝 (-Real.log ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖)) :=by
    have hinner:
        ContinuousAt
          (fun r :ℝ=> (1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)) 1 :=
      continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hnorm:
        ContinuousAt
          (fun r :ℝ=>
            ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖) 1 :=
      continuous_norm.continuousAt.comp hinner
    have hnorm_ne:
        ‖(1:ℂ) - ((1:ℝ) : ℂ) *
            Complex.exp ((2*Real.pi*x) * Complex.I)‖ ≠ 0:=by
      simpa using (norm_ne_zero_iff.mpr hzero)
    have hlog:
        ContinuousAt
          (fun r :ℝ=>
            Real.log ‖(1:ℂ) - (r:ℂ) * Complex.exp ((2*Real.pi*x) * Complex.I)‖) 1 :=
      hnorm.log hnorm_ne
    convert! tendsto_nhdsWithin_of_tendsto_nhds hlog.neg.tendsto using 2
    simp
  have ht₀:0 < 2*Real.pi*x:=by nlinarith [hx₀,Real.pi_pos]
  have ht₂π:2*Real.pi*x < 2*Real.pi:=by nlinarith [hx₁,Real.pi_pos]
  have hnorm_value:
      ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ =
        2*Real.sin (Real.pi*x) :=by
    simpa [show (2*Real.pi*x) / 2=Real.pi*x by ring] using
      rN ht₀ ht₂π
  have hl_eq:l= -Real.log (2*Real.sin (Real.pi*x)) :=
    tendsto_nhds_unique habel' (by simpa [hnorm_value] using hcont)
  simpa [hl_eq] using hl
lemma zk {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) :
    Tendsto
      (fun n :ℕ=> ∑ i ∈ Finset.range n,
        Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (1:ℂ)))
      atTop (nhds ((-Real.log (2*Real.sin (Real.pi*x)) : ℝ) : ℂ)) :=by
  let F :ℕ → ℂ:=fun n =>
    ((∑ i ∈ Finset.range n,
        if i =0 then 0 else Real.cos (2*Real.pi*x*i) / i:ℝ) : ℂ)
  have hbase:Tendsto F atTop (nhds (((-Real.log (2*Real.sin (Real.pi*x)) : ℝ) : ℂ))) :=by
    simpa [F] using (zU hx₀ hx₁).ofReal
  have hshifted:Tendsto (fun n :ℕ=> F (n+1)) atTop
      (nhds (((-Real.log (2*Real.sin (Real.pi*x)) : ℝ) : ℂ))) :=
    (tendsto_add_atTop_iff_nat 1).2 hbase
  refine hshifted.congr' <| Filter.Eventually.of_forall fun n => ?_
  have hsum:=
    Finset.sum_range_add
      (fun i :ℕ=> (((if i =0 then 0 else Real.cos (2*Real.pi*x*i) / i:ℝ)) : ℂ)) 1 n
  simpa [F,add_comm,add_left_comm,add_assoc] using hsum
lemma wY {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) :
    UniformCauchySeqOn
      (fun n (s:ℝ) => ∑ i ∈ Finset.range n,
        Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (s:ℂ)))
      atTop (Set.Ici 1) :=by
  rw [Metric.uniformCauchySeqOn_iff]
  let B :ℝ:=
    8/ ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖
  have hdenom:0 < ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ :=by
    have ht₀:0 < 2*Real.pi*x:=by nlinarith [hx₀,Real.pi_pos]
    have ht₂π:2*Real.pi*x < 2*Real.pi:=by nlinarith [hx₁,Real.pi_pos]
    have hnorm_eq:
        ‖(1:ℂ) - Complex.exp ((2*Real.pi*x) * Complex.I)‖ =
          2*Real.sin (Real.pi*x) :=by
      simpa [show (2*Real.pi*x) / 2=Real.pi*x by ring] using
        rN ht₀ ht₂π
    rw [hnorm_eq]
    have hxπ:Real.pi*x ∈ Set.Ioo 0 Real.pi:=by
      constructor <;> nlinarith [hx₀,hx₁,Real.pi_pos]
    have hsin:0 < Real.sin (Real.pi*x) :=Real.sin_pos_of_mem_Ioo hxπ
    positivity
  have hB_pos:0 < B:=by
    positivity
  intro ε hε
  obtain ⟨N,hN⟩ :=exists_nat_one_div_lt (div_pos hε hB_pos)
  refine ⟨N,?_⟩
  have htail_bound:
      ∀ ⦃m n :ℕ⦄,N ≤ m → m ≤ n → ∀ s ∈ Set.Ici (1:ℝ),
        dist
            (∑ i ∈ Finset.range m,
              Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (s:ℂ)))
            (∑ i ∈ Finset.range n,
              Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (s:ℂ)))
          < ε :=by
    intro m n hm hmn s hs
    let term:ℕ → ℂ:=fun k =>
      Real.cos (2*Real.pi*x* (k+1)) / ((k+1:ℂ) ^ (s:ℂ))
    have hsplit:
        ∑ i ∈ Finset.range n,term i =
          ∑ i ∈ Finset.range m,term i + ∑ i ∈ Finset.range (n-m),term (m+i) :=by
      simpa [term,Nat.add_sub_of_le hmn] using Finset.sum_range_add term m (n-m)
    have hs':1 ≤ s:=hs
    rw [dist_eq_norm,norm_sub_rev]
    calc
      ‖∑ i ∈ Finset.range n,term i - ∑ i ∈ Finset.range m,term i‖
          = ‖∑ i ∈ Finset.range (n-m),term (m+i)‖ :=by
              rw [hsplit]
              ring_nf
      _ ≤ B* (1/ (m+1:ℝ) ^ s) :=by
            simpa [B,term,add_assoc,add_comm,add_left_comm] using
              z7 (x:=x) hx₀ hx₁ hs' m (n-m)
      _ ≤ B* (1/ (m+1:ℝ)) :=by
            have hm1:1 ≤ (m+1:ℝ) :=by
              exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
            have hpow: (m+1:ℝ) ^ (1:ℝ) ≤ (m+1:ℝ) ^ s:=by
              simpa using Real.rpow_le_rpow_of_exponent_le hm1 hs'
            have hpow_inv:1/ (m+1:ℝ) ^ s ≤ 1/ (m+1:ℝ) :=by
              simpa [Real.rpow_one] using
                (one_div_le_one_div_of_le (show 0 < (m+1:ℝ) ^ (1:ℝ) by positivity) hpow)
            exact mul_le_mul_of_nonneg_left hpow_inv hB_pos.le
      _ ≤ B* (1/ (N+1:ℝ)) :=by
            have hm_inv:1/ (m+1:ℝ) ≤ 1/ (N+1:ℝ) :=
              one_div_le_one_div_of_le (show 0 < (N+1:ℝ) by positivity)
                (by exact_mod_cast Nat.succ_le_succ hm)
            exact mul_le_mul_of_nonneg_left hm_inv hB_pos.le
      _ < B* (ε/B) :=
            mul_lt_mul_of_pos_left hN hB_pos
      _=ε:=by
            field_simp [hB_pos.ne']
  intro m hm n hn s hs
  rcases le_total m n with hmn | hnm
  · exact htail_bound hm hmn s hs
  · simpa [dist_comm] using htail_bound hn hnm s hs
theorem yx {x:ℝ} (hx₀:0 < x) (hx₁:x < 1) :
    HurwitzZeta.cosZeta x 1= (((-Real.log (2*Real.sin (Real.pi*x)) : ℝ) : ℂ)) :=by
  let boundary:ℂ:= (((-Real.log (2*Real.sin (Real.pi*x)) : ℝ) : ℂ))
  let S :ℕ → ℝ → ℂ:=fun n s=>
    ∑ i ∈ Finset.range n,
      Real.cos (2*Real.pi*x* (i+1)) / ((i+1:ℂ) ^ (s:ℂ))
  let G :ℝ → ℂ:=fun s => if hs:s=1 then boundary else HurwitzZeta.cosZeta x s
  have hCauchy:UniformCauchySeqOn S atTop (Set.Ici 1) :=by
    simpa [S] using wY (x:=x) hx₀ hx₁
  have hpoint: ∀ s ∈ Set.Ici (1:ℝ),Tendsto (fun n => S n s) atTop (𝓝 (G s)) :=by
    intro s hs
    by_cases hs1:s=1
    · simpa [S,G,hs1,boundary] using zk (x:=x) hx₀ hx₁
    · have hslt:1 < s:=lt_of_le_of_ne hs (by simpa [eq_comm] using hs1)
      simpa [S,G,hs1] using (yG (x:=x) s hslt).tendsto_sum_nat
  have hunif:TendstoUniformlyOn S G atTop (Set.Ici 1) :=
    hCauchy.tendstoUniformlyOn_of_tendsto hpoint
  have hcont:ContinuousOn G (Set.Ici (1:ℝ)) :=by
    apply hunif.continuousOn
    refine Frequently.of_forall fun n => ?_
    classical
    dsimp [S]
    exact Continuous.continuousOn <|
      continuous_finsetSum _ fun i _=> yj x i
  have hG_right:Tendsto G (𝓝[Set.Ioi 1] 1) (𝓝 boundary) :=by
    have hG_Ici:Tendsto G (𝓝[Set.Ici 1] 1) (𝓝 boundary) :=by
      simpa [G,boundary] using (hcont 1 (by simp)).tendsto
    exact hG_Ici.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hG_eq:G=ᶠ[𝓝[Set.Ioi 1] 1] fun s :ℝ=> HurwitzZeta.cosZeta x s:=by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hslt:1 < s:=by simpa using hs
    simp [G,ne_of_gt hslt]
  have hcos_right:Tendsto (fun s :ℝ=> HurwitzZeta.cosZeta x s) (𝓝[Set.Ioi 1] 1)
      (𝓝 boundary) :=
    Tendsto.congr' hG_eq hG_right
  have hcos_cont:Tendsto (fun s :ℝ=> HurwitzZeta.cosZeta x s) (𝓝[Set.Ioi 1] 1)
      (𝓝 (HurwitzZeta.cosZeta x 1)) :=by
    have hxadd: (x:UnitAddCircle) ≠ 0:=by
      intro hxzero
      rw [AddCircle.coe_eq_zero_iff] at hxzero
      rcases hxzero with ⟨n,hn⟩
      have hn': (n:ℝ) = x:=by simpa using hn
      have hn_pos: (0:ℝ) < n:=by nlinarith [hx₀,hn']
      have hn_lt_one: (n:ℝ) < 1:=by nlinarith [hx₁,hn']
      have hn_pos_int:0 < n:=by exact_mod_cast hn_pos
      have hn_lt_one_int:n < 1:=by exact_mod_cast hn_lt_one
      lia
    have hcomplex:Tendsto (fun z :ℂ=> HurwitzZeta.cosZeta x z) (𝓝 (1:ℂ))
        (𝓝 (HurwitzZeta.cosZeta x 1)) :=
      (HurwitzZeta.differentiableAt_cosZeta (a:= (x:UnitAddCircle)) (s:= (1:ℂ))
        (Or.inr hxadd)).continuousAt.tendsto
    have hreal:Tendsto (fun s :ℝ=> (s:ℂ)) (𝓝 (1:ℝ)) (𝓝 (1:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto
    have hcomp:Tendsto (fun s :ℝ=> HurwitzZeta.cosZeta x (s:ℂ)) (𝓝 (1:ℝ))
        (𝓝 (HurwitzZeta.cosZeta x 1)) :=by
      simpa [Function.comp] using! hcomplex.comp hreal
    exact hcomp.mono_left nhdsWithin_le_nhds
  simpa [boundary] using (tendsto_nhds_unique hcos_right hcos_cont).symm
theorem xY {a:ZMod p} (ha:a ≠ 0) :
    HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 =
      (((-Real.log (2*Real.sin (Real.pi* (a.val/p:ℝ))) : ℝ) : ℂ)) :=by
  have hx:=sP (p:=p) ha
  rw [ZMod.toAddCircle_apply]
  exact yx (x:= (a.val/p:ℝ)) hx.1 hx.2
lemma yv {a:ZMod p} (ha:a ≠ 0) :
    ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ =
      2*Real.sin (Real.pi* (a.val/p:ℝ)) :=by
  have hx:=sP (p:=p) ha
  have ht₀:0 < 2*Real.pi* (a.val/p:ℝ) :=by
    nlinarith [hx.1,Real.pi_pos]
  have ht₂π:2*Real.pi* (a.val/p:ℝ) < 2*Real.pi:=by
    nlinarith [hx.2,Real.pi_pos]
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  have hexp:
      Complex.exp (2* (Real.pi:ℂ) * Complex.I* (a.val:ℂ) / (p:ℂ)) =
        Complex.exp ((((2*Real.pi* (a.val/p:ℝ)) : ℝ) : ℂ) * Complex.I) :=by
    congr 1
    push_cast
    ring
  rw [hexp]
  convert rN ht₀ ht₂π using 1
  ring_nf
end LValueAtOne
end KummerCriterion
end
end Module29
-- Source: KummerCriterion.LValueAtOne.Even
section Module30
noncomputable section
open scoped BigOperators Topology
namespace KummerCriterion
section LValueAtOne
variable (p:ℕ) [hp:Fact p.Prime]
theorem xX
    {χ:DirichletCharacter ℂ p} (hχ_prim:χ.IsPrimitive) (hχ_even:χ.Even)
    (hχ_ne_one:χ ≠ 1) :
    DirichletCharacter.LFunction χ 1=ra p χ:=by
  let _ :=hχ_prim
  change ZMod.LFunction (fun a :ZMod p => χ a) 1 =ra p χ
  have hp_ne_one:p ≠ 1:=hp.out.ne_one
  have hχinv_ne_one:χ⁻¹ ≠ 1:=by
    intro h
    apply hχ_ne_one
    calc
      χ=χ⁻¹⁻¹:= (inv_inv χ).symm
      _=1:=by simp [h]
  have hχinv_even: (χ⁻¹).Even:=by
    rw [DirichletCharacter.Even] at hχ_even ⊢
    rw [MulChar.inv_apply_eq_inv',hχ_even]
    simp
  have hχinv_prim: (χ⁻¹).IsPrimitive:=by
    rw [DirichletCharacter.isPrimitive_def]
    have hdiv: (χ⁻¹).conductor ∣ p:=DirichletCharacter.conductor_dvd_level (χ⁻¹)
    rcases (Nat.dvd_prime hp.out).mp hdiv with hcond | hcond
    · exact (hχinv_ne_one <| (DirichletCharacter.eq_one_iff_conductor_eq_one).2 hcond).elim
    · exact hcond
  have hχinv_zero:χ⁻¹ 0 =0:= (χ⁻¹).map_zero' hp_ne_one
  let χinv:ZMod p → ℂ :=fun a => χ⁻¹ a
  have hdft:
      ZMod.LFunction (ZMod.dft χinv) 1 =
        ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.expZeta (ZMod.toAddCircle (-a)) 1 :=by
    simpa using
      (ZMod.LFunction_dft (Φ:=χinv) (s:= (1:ℂ))
        (hs:=Or.inl hχinv_zero))
  have hft:
      ZMod.dft χinv=fun a :ZMod p =>
        gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * χ a :=by
    funext a
    simpa [χinv,hχ_even.to_fun a,mul_comm] using
      (DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum
        (χ:=χ⁻¹) hχinv_prim a)
  have hleft:
      ZMod.LFunction (ZMod.dft χinv) 1 =
        gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * ZMod.LFunction χ 1:=by
    rw [hft,ZMod.LFunction,ZMod.LFunction]
    calc
      (p:ℂ) ^ (-1:ℂ) *
          ∑ a :ZMod p,
            (gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * χ a) *
              HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 1
          = (p:ℂ) ^ (-1:ℂ) *
              (gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) *
                ∑ a :ZMod p,χ a*HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 1) :=by
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _=> by ring
      _=gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * ZMod.LFunction χ 1:=by
            rw [ZMod.LFunction]
            ring
  have hsum_sin_zero:
      ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1 =0:=by
    refine (hχinv_even.to_fun.mul_odd fun a => ?_).sum_eq_zero
    simpa using HurwitzZeta.sinZeta_neg (ZMod.toAddCircle a) (1:ℂ)
  have hsum_isin_zero:
      ∑ a :ZMod p,χ⁻¹ a *
          (Complex.I*HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1) = 0:=by
    calc
      ∑ a :ZMod p,χ⁻¹ a * (Complex.I*HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1)
          =Complex.I*
              ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1 :=by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _=> by ring
      _=0:=by rw [hsum_sin_zero,mul_zero]
  have hsum_exp:
      ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.expZeta (ZMod.toAddCircle (-a)) 1 =
        ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 :=by
    calc
      ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.expZeta (ZMod.toAddCircle (-a)) 1
          = ∑ a:ZMod p,
              (χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 -
                χ⁻¹ a * (Complex.I*HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1)) :=by
                  refine Finset.sum_congr rfl fun a _=> ?_
                  have hneg:ZMod.toAddCircle (-a) = -ZMod.toAddCircle a :=
                    map_neg ZMod.toAddCircle a
                  rw [hneg,HurwitzZeta.expZeta,HurwitzZeta.cosZeta_neg,
                    HurwitzZeta.sinZeta_neg]
                  ring
      _= ∑ a:ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 -
            ∑ a :ZMod p,
              χ⁻¹ a * (Complex.I*HurwitzZeta.sinZeta (ZMod.toAddCircle a) 1) :=by
            rw [Finset.sum_sub_distrib]
      _= ∑ a:ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 :=by
            rw [hsum_isin_zero,sub_zero]
  have hboundary:
      ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 =
        -u4 p χ:=by
    unfold u4
    calc
      ∑ a :ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1
          = ∑ a:ZMod p,
              -(χ⁻¹ a *
                ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℝ) : ℂ)) :=by
                  refine Finset.sum_congr rfl fun a _=> ?_
                  rcases eq_or_ne a 0 with rfl | ha
                  · simp [hχinv_zero]
                  · rw [xY (p:=p) ha]
                    have hlog:
                        ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℝ) : ℂ) =
                          ((Real.log
                            (2*Real.sin (Real.pi* (a.val/p:ℝ))) : ℝ) : ℂ) :=by
                      congr 1
                      rw [yv (p:=p) ha]
                    rw [hlog]
                    rw [show
                      (((-Real.log (2*Real.sin (Real.pi* (a.val/p:ℝ))) : ℝ) : ℂ)) =
                        -(((Real.log
                          (2*Real.sin (Real.pi* (a.val/p:ℝ))) : ℝ) : ℂ)) by simp]
                    exact mul_neg (χ⁻¹ a)
                      (((Real.log (2*Real.sin (Real.pi* (a.val/p:ℝ))) : ℝ) : ℂ))
      _= -∑ a :ZMod p,
            χ⁻¹ a * ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℝ) : ℂ) :=
              Finset.sum_neg_distrib
                (s:=Finset.univ)
                (f:=fun a :ZMod p =>
                  χ⁻¹ a * ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℝ) : ℂ))
      _= -u4 p χ:=rfl
  have hcard_ne: (Fintype.card (ZMod p) : ℂ) ≠ 0:=by
    simpa [ZMod.card] using (show (p:ℂ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  have hgauss_ne:gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) ≠ 0:=
    gaussSum_ne_zero_of_nontrivial hcard_ne hχinv_ne_one (ZMod.isPrimitive_stdAddChar p)
  apply (mul_left_cancel₀ hgauss_ne)
  calc
    gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * ZMod.LFunction χ 1
        =ZMod.LFunction (ZMod.dft χinv) 1 :=hleft.symm
    _= ∑ a:ZMod p,χ⁻¹ a *HurwitzZeta.expZeta (ZMod.toAddCircle (-a)) 1 :=hdft
    _= ∑ a:ZMod p,χ⁻¹ a *HurwitzZeta.cosZeta (ZMod.toAddCircle a) 1 :=hsum_exp
    _= -u4 p χ:=hboundary
    _=gaussSum χ⁻¹ (ZMod.stdAddChar (N:=p)) * ra p χ:=by
          simp [ra,hgauss_ne,mul_left_comm,mul_comm]
end LValueAtOne
end KummerCriterion
end
end Module30
-- Source: KummerCriterion.HMinus.LValueReduction.LValues
section Module31
noncomputable section
open NumberField
open scoped BigOperators
namespace KummerCriterion
section LValues
variable (p:ℕ) [hp:Fact p.Prime]
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
theorem sN:
    r1 p (1:ℂ) =
      Finset.prod (qi (p:=p)) fun χ => ra p χ:=by
  classical
  unfold r1
  refine Finset.prod_congr rfl fun χ hχ=> ?_
  have hχ_mem:=Finset.mem_filter.mp hχ
  have hχ_even:χ.Even:=hχ_mem.2.1
  have hχ_ne_one:χ ≠ 1:=hχ_mem.2.2
  simpa using xX (p:=p)
    (hχ_prim:=DirichletCharacter.isPrimitive_of_ne_one (p:=p) hχ_ne_one)
    (hχ_even:=hχ_even) (hχ_ne_one:=hχ_ne_one)

end LValues
end KummerCriterion
end
end Module31

-- Source: KummerCriterion.HMinus.HMinusCriterion

open NumberField
open scoped NumberField

namespace OMAKummerR2H3

end OMAKummerR2H3

namespace OMA.RealIndex
open NumberField KummerCriterion
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]

theorem inv_even_gauss_factor_sq (hp2 : p ≠ 2) :
    (∏ χ ∈ qi p, -(gaussSum χ⁻¹ (ZMod.stdAddChar (N := p)))⁻¹) ^ 2 =
      ((p : ℂ) ^ ((p-3)/2))⁻¹ := by
  classical
  let τ := fun χ : DirichletCharacter ℂ p => gaussSum χ (ZMod.stdAddChar (N := p))
  let f := fun χ : DirichletCharacter ℂ p => -(τ χ⁻¹)⁻¹
  have mem (χ : DirichletCharacter ℂ p) (hχ : χ ∈ qi p) : χ.Even ∧ χ ≠ 1 :=
    (Finset.mem_filter.mp hχ).2
  have closed (χ : DirichletCharacter ℂ p) (hχ : χ ∈ qi p) : χ⁻¹ ∈ qi p := by
    obtain ⟨he,hn⟩ := mem χ hχ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by change χ⁻¹ (-1) = 1; rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from he, inv_one]), inv_ne_one.mpr hn⟩
  have invprod : (∏ χ ∈ qi p, f χ⁻¹) = ∏ χ ∈ qi p, f χ :=
    Finset.prod_bij (fun χ _ => χ⁻¹) closed (fun _ _ _ _ eq => inv_injective eq)
      (fun χ hχ => ⟨χ⁻¹, closed χ hχ, inv_inv χ⟩) (fun _ _ => rfl)
  have pair (χ : DirichletCharacter ℂ p) (hχ : χ ∈ qi p) : f χ * f χ⁻¹ = (p : ℂ)⁻¹ := by
    obtain ⟨he,hn⟩ := mem χ hχ
    have h := xE p hn
    rw [show χ (-1) = 1 from he, one_mul] at h
    simp [f, τ, ← h, mul_comm]
  change (∏ χ ∈ qi p, f χ) ^ 2 = _
  calc
    _ = (∏ χ ∈ qi p, f χ) * (∏ χ ∈ qi p, f χ⁻¹) := by rw [invprod, pow_two]
    _ = ∏ χ ∈ qi p, f χ * f χ⁻¹ := (Finset.prod_mul_distrib ..).symm
    _ = _ := by rw [Finset.prod_congr rfl pair, Finset.prod_const, card_evenNontrivialCharacters p hp2, inv_pow]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

/-- 实类数乘调节子的平方，正好消去偶特征高斯和，只剩实际的有限对数和乘积。 -/
theorem real_class_regulator_sq_eq_log_product (hp2 : p ≠ 2) :
    ((2 : ℂ)^((p-3)/2) * (hPlus K : ℂ) * (Units.regulator (oMR K) : ℂ))^2 =
      (∏ χ ∈ qi p, u4 p χ)^2 := by
  classical
  let b := (p-3)/2
  have h3 := hp.out.two_le
  have half : (p-1)/2 = b+1 := by dsimp [b]; omega
  have hr := yL (K := K)
  rw [vc p K hp2, sN p, vX p K hp2, half] at hr
  simp only [ra, Finset.prod_mul_distrib] at hr
  push_cast at hr
  have hn : (Units.regulator (oMR K) : ℂ) ≠ 0 := by exact_mod_cast (Units.regulator_pos (oMR K)).ne'
  have sq : ((Real.sqrt ((p : ℝ)^b) : ℂ))^2 = (p : ℂ)^b := by exact_mod_cast Real.sq_sqrt (show 0 ≤ (p : ℝ)^b by positivity)
  have hfactor : (2 : ℂ)^b * (hPlus K : ℂ) * (Units.regulator (oMR K) : ℂ) =
      (Real.sqrt ((p : ℝ)^b) : ℂ) * (∏ χ ∈ qi p, -(gaussSum χ⁻¹ (ZMod.stdAddChar (N := p)))⁻¹) *
        ∏ χ ∈ qi p, u4 p χ := by
    rw [hr, pow_succ]

    field_simp
    ring
  change ((2 : ℂ)^b * (hPlus K : ℂ) * (Units.regulator (oMR K) : ℂ))^2 = _
  rw [hfactor, mul_pow, mul_pow, sq, inv_even_gauss_factor_sq p hp2]
  have hnp : (p : ℂ)^b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  change ((p : ℂ)^b * ((p : ℂ)^b)⁻¹) * _ = _
  rw [mul_inv_cancel₀ hnp, one_mul]

end OMA.RealIndex

/-
Weak reflection through the real cyclotomic-unit index and independence modulo p.
Reduction and interface adaptation: Hanan Beer (@hananzlt).
The route and adapted algebraic lemmas are due to Riccardo Brasca
(@riccardobrasca) and the KummerCriterion contributors, Apache-2.0,
at 470de714f3de5a1ec8c0f6209502c1c5272c2c43. The factorization and
relative Bernoulli inputs reuse the campaign's already checked integration
of that source and flt-regular at bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b.
Original reduction: @Noctluxis. Degree-one boundary integration reuses
Hanan Beer campaign PR6699; the approach was informed by @chris01-dev (PR2526).
The reused flt-regular history includes Ruben Van de Velde, Chris Birkbeck,
Andrew Yang, and Kim Morrison. All original Apache-2.0 attribution is retained.
-/

namespace OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1

open NumberField
open scoped NumberField BigOperators

/-- The squared real cyclotomic units generate a subgroup with the classical index. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let K := CyclotomicField p ℚ
  let L := maximalRealSubfield K
  let _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let z := IsCyclotomicExtension.zeta p ℚ K
  let m := (p - 3) / 2
  ∃ g : Fin m → (𝓞 L)ˣ,
    (∀ a, algebraMap (𝓞 L) K (g a : 𝓞 L) =
      (∑ i ∈ Finset.range (a.val + 2), z ^ i) *
        (∑ i ∈ Finset.range (a.val + 2), (z⁻¹) ^ i)) ∧
    (Subgroup.closure ({(-1 : (𝓞 L)ˣ)} ∪ Set.range g)).index =
      2 ^ m * classNumber L

open scoped BigOperators NumberField
open NumberField

lemma generator_expression {G : Type*} [CommGroup G] {n : ℕ}
    (ε : G) (g : Fin n → G) {x : G}
    (hx : x ∈ Subgroup.closure ({ε} ∪ Set.range g)) :
    ∃ (s : ℤ) (e : Fin n → ℤ), ε ^ s * ∏ a, g a ^ e a = x := by
  classical
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with hx | hx
      · rcases hx with rfl
        exact ⟨1, 0, by simp⟩
      · rcases hx with ⟨i, rfl⟩
        exact ⟨0, (fun j => if j = i then 1 else 0), by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul x y _ _ hx hy =>
      rcases hx with ⟨s, e, rfl⟩
      rcases hy with ⟨t, f, rfl⟩
      exact ⟨s + t, e + f, by
        simp [zpow_add, Finset.prod_mul_distrib, mul_assoc, mul_left_comm]⟩
  | inv x _ hx =>
      rcases hx with ⟨s, e, rfl⟩
      exact ⟨-s, -e, by simp [Finset.prod_inv_distrib, mul_comm]⟩

lemma generator_expression_mem {G : Type*} [CommGroup G] {n : ℕ}
    (ε : G) (g : Fin n → G) (s : ℤ) (e : Fin n → ℤ) :
    ε ^ s * ∏ a, g a ^ e a ∈ Subgroup.closure ({ε} ∪ Set.range g) := by
  let C := Subgroup.closure ({ε} ∪ Set.range g)
  exact C.mul_mem
    (C.zpow_mem (Subgroup.subset_closure (Or.inl rfl)) s)
    (C.prod_mem fun a _ => C.zpow_mem
      (Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)) (e a))

lemma sign_zpow_pow {G : Type*} [CommGroup G] {ε : G}
    (hε : ε ^ 2 = 1) {p : ℕ} (hp : Odd p) (s : ℤ) :
    (ε ^ s) ^ p = ε ^ s := by
  have hsq : (ε ^ s) ^ 2 = 1 := by
    calc
      (ε ^ s) ^ 2 = (ε ^ s) ^ (2 : ℤ) := (zpow_natCast (ε ^ s) 2).symm
      _ = ε ^ (s * (2 : ℤ)) := by rw [zpow_mul]
      _ = (ε ^ (2 : ℤ)) ^ s := by rw [mul_comm, zpow_mul]
      _ = 1 := by simpa using congrArg (fun y : G => y ^ s) hε
  obtain ⟨k, hk⟩ := hp
  rw [hk, pow_add, pow_mul, hsq]
  simp

lemma index_prime_to_of_independent_generators {G : Type*} [CommGroup G]
    {n p : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    (ε : G) (hε : ε ^ 2 = 1) (g : Fin n → G)
    (hfinite : (Subgroup.closure ({ε} ∪ Set.range g)).index ≠ 0)
    (htors : ∀ x : G, x ^ p = 1 → x ∈ Subgroup.closure ({ε} ∪ Set.range g))
    (hind : ∀ (s : ℤ) (e : Fin n → ℤ) (u : G),
      u ^ p = ε ^ s * ∏ a, g a ^ e a → ∀ a, (p : ℤ) ∣ e a) :
    ¬ p ∣ (Subgroup.closure ({ε} ∪ Set.range g)).index := by
  classical
  let C := Subgroup.closure ({ε} ∪ Set.range g)
  let : C.FiniteIndex := ⟨hfinite⟩
  intro hdiv
  have hcard : p ∣ Nat.card (G ⧸ C) := by
    simpa [C, Subgroup.index_eq_card] using hdiv
  obtain ⟨q, hq_order⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ C) p hcard
  have hq_pow : q ^ p = 1 := by
    rw [← hq_order]
    exact pow_orderOf_eq_one q
  revert hq_order hq_pow
  refine QuotientGroup.induction_on q ?_
  intro u hq_order hq_pow
  have hup : u ^ p ∈ C :=
    (QuotientGroup.eq_one_iff (N := C) (u ^ p)).mp (by simpa using hq_pow)
  obtain ⟨s, e, he⟩ := generator_expression ε g hup
  have hd := hind s e u he.symm
  choose k hk using hd
  let v := ε ^ s * ∏ a, g a ^ k a
  have hvC : v ∈ C := generator_expression_mem ε g s k
  have hvp : v ^ p = u ^ p := by
    dsimp [v]
    rw [mul_pow, sign_zpow_pow hε hodd s, ← he]
    congr 1
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro a _
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hk a]
  have huv : (u * v⁻¹) ^ p = 1 := by
    simp [mul_pow, hvp]
  have huC : u ∈ C := by
    simpa [mul_assoc] using C.mul_mem (htors (u * v⁻¹) huv) hvC
  have hq_one : ((u : G) : G ⧸ C) = 1 :=
    (QuotientGroup.eq_one_iff (N := C) u).mpr huC
  have hp_one : p = 1 := by
    rw [← hq_order, hq_one]
    simp
  exact hp.out.ne_one hp_one

lemma real_unit_torsion_sign (K : Type*) [Field K] [NumberField K]
    (u : (𝓞 (maximalRealSubfield K))ˣ) {n : ℕ}
    (hn : n ≠ 0) (hu : u ^ n = 1) : u = 1 ∨ u = -1 := by
  let L := maximalRealSubfield K
  let φ : L →+* ℂ := Classical.choice inferInstance
  let hφ : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  let r : ℝ := hφ.embedding (u : L)
  have hur : (r : ℂ) = φ (u : L) := hφ.coe_embedding_apply (u : L)
  have hnorm : ‖φ (u : L)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (by simpa [map_pow] using congrArg (fun z : (𝓞 L)ˣ => φ (z : L)) hu) hn
  have hr_abs : |r| = 1 := by
    rw [← hur] at hnorm
    simpa [Complex.norm_real] using hnorm
  have hr_sq : r ^ 2 = 1 := by
    have hsquare := congrArg (fun t : ℝ => t ^ 2) hr_abs
    simpa [sq_abs] using hsquare
  rcases sq_eq_one_iff.mp hr_sq with hr | hr
  · left
    apply NumberField.Units.coe_injective (K := L)
    apply φ.injective
    simpa [hr] using hur.symm
  · right
    apply NumberField.Units.coe_injective (K := L)
    apply φ.injective
    simpa [hr] using hur.symm

end OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1

/- # Finite Fourier determinant for real cyclotomic units -/
-- Adapted from KummerCriterion CyclotomicUnits/DeletedFourier, d6f2d56, Apache-2.0.
noncomputable section

open scoped BigOperators

namespace KummerCriterion
namespace CyclotomicUnits

/-- The non-identity elements of a group. -/
abbrev Nonidentity (G : Type*) [One G] := {g : G // g ≠ 1}

/-- The nontrivial multiplicative characters of a group. -/
abbrev NontrivChar (G : Type*) [CommMonoid G] :=
  {χ : MulChar G ℂ // χ ≠ 1}

/-- A subtype sum over `x ≠ a₀` as an erased finite-set sum. -/
theorem sum_subtype_ne_eq_sum_erase {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (f : α → ℂ) [Fintype {x : α // x ≠ a₀}] :
    ∑ x : {x : α // x ≠ a₀}, f x.val =
      ∑ x ∈ (Finset.univ : Finset α).erase a₀, f x :=
  (Finset.sum_subtype _ (fun x => by simp) f).symm

section FiniteGroup

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The deleted set has one fewer element than the group. -/
theorem card_nonidentity_add_one [DecidableEq G] :
    Fintype.card (Nonidentity G) + 1 = Fintype.card G := by
  have hnon :
      Fintype.card (Nonidentity G) = Fintype.card G - 1 := by
    simp [Nonidentity]
  rw [hnon]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(1 : G)⟩))

/-- The cardinality of a finite group is nonzero as a complex number. -/
theorem card_group_ne_zero_complex :
    ((Fintype.card G : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : G)⟩).ne'

/-- The restricted sum of a nontrivial character over `G \ {1}` is `-1`. -/
theorem sum_nonidentity_mulChar_eq_neg_one
    [DecidableEq G]
    (χ : MulChar G ℂ) (hχ : χ ≠ 1) :
    ∑ h : Nonidentity G, χ h.val = -1 := by
  classical
  have hfull : ∑ g : G, χ g = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))] at hfull
  rw [← sum_subtype_ne_eq_sum_erase (α := G) (a₀ := 1) (f := fun g => χ g)] at hfull
  have hsplit : (1 : ℂ) + ∑ h : Nonidentity G, χ h.val = 0 := by
    simpa using hfull
  linear_combination hsplit

/-- Orthogonality after deleting the identity row. -/
theorem sum_nonidentity_inv_mulChar_mul
    [DecidableEq G]
    [DecidableEq (MulChar G ℂ)]
    (χ ψ : MulChar G ℂ) :
    ∑ h : Nonidentity G, (χ h.val)⁻¹ * ψ h.val =
      if χ = ψ then (Fintype.card (Nonidentity G) : ℂ) else -1 := by
  classical
  by_cases hχψ : χ = ψ
  · subst hχψ
    rw [if_pos rfl]
    rw [show (∑ h : Nonidentity G, (χ h.val)⁻¹ * χ h.val) =
        ∑ _h : Nonidentity G, (1 : ℂ) from by
      refine Finset.sum_congr rfl ?_
      intro h _
      have h_unit : IsUnit (χ h.val) := IsUnit.map χ.toMonoidHom (Group.isUnit h.val)
      exact inv_mul_cancel₀ h_unit.ne_zero]
    simp
  · rw [if_neg hχψ]
    have hchar : χ⁻¹ * ψ ≠ 1 := by rwa [Ne, inv_mul_eq_one]
    rw [← sum_nonidentity_mulChar_eq_neg_one (G := G) (χ⁻¹ * ψ) hchar]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv']

/-- Fourier coefficient with the inverse-character convention. -/
def deletedFourierCoeff (q : G → ℂ) (χ : MulChar G ℂ) : ℂ :=
  ∑ h : G, q h * (χ h)⁻¹

/-- The deleted character matrix, with rows reindexed by an equivalence
between nontrivial characters and non-identity elements. -/
def deletedCharacterMatrix
    (ρ : NontrivChar G ≃ Nonidentity G) :
    Matrix (NontrivChar G) (NontrivChar G) ℂ :=
  Matrix.of fun h χ => χ.val (ρ h).val

/-- The corrected left inverse of the deleted character matrix. The `-1`
term is the rank-one correction that appears after deleting the trivial row
and the trivial character. -/
def deletedCharacterMatrixLeftInverse
    (ρ : NontrivChar G ≃ Nonidentity G) :
    Matrix (NontrivChar G) (NontrivChar G) ℂ :=
  Matrix.of fun χ h =>
    ((Fintype.card G : ℕ) : ℂ)⁻¹ * ((χ.val (ρ h).val)⁻¹ - 1)

/-- The corrected deleted character matrix inverse is a left inverse. -/
theorem deletedCharacterMatrix_leftInverse
    [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) :
    deletedCharacterMatrixLeftInverse (G := G) ρ *
        deletedCharacterMatrix (G := G) ρ = 1 := by
  classical
  ext χ ψ
  simp only [deletedCharacterMatrixLeftInverse, deletedCharacterMatrix, Matrix.mul_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Equiv.sum_comp ρ (fun h : Nonidentity G =>
    (((Fintype.card G : ℕ) : ℂ)⁻¹ * ((χ.val h.val)⁻¹ - 1)) * ψ.val h.val)]
  rw [show (∑ h : Nonidentity G,
      ((Fintype.card G : ℕ) : ℂ)⁻¹ * ((χ.val h.val)⁻¹ - 1) * ψ.val h.val) =
      ∑ h : Nonidentity G,
        ((Fintype.card G : ℕ) : ℂ)⁻¹ *
          (((χ.val h.val)⁻¹ - 1) * ψ.val h.val) from by
    refine Finset.sum_congr rfl ?_
    intro h _
    ring]
  rw [← Finset.mul_sum]
  have hsplit :
      (∑ h : Nonidentity G, ((χ.val h.val)⁻¹ - 1) * ψ.val h.val) =
        (∑ h : Nonidentity G, (χ.val h.val)⁻¹ * ψ.val h.val) -
          ∑ h : Nonidentity G, ψ.val h.val := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib]
  rw [hsplit]
  rw [sum_nonidentity_inv_mulChar_mul (G := G) χ.val ψ.val]
  rw [sum_nonidentity_mulChar_eq_neg_one (G := G) ψ.val ψ.property]
  by_cases hχψ : χ = ψ
  · subst hχψ
    simp only [ite_true]
    have hcard : ((Fintype.card (Nonidentity G) : ℕ) : ℂ) + 1 =
        ((Fintype.card G : ℕ) : ℂ) := by
      exact_mod_cast card_nonidentity_add_one (G := G)
    have hnz : ((Fintype.card G : ℕ) : ℂ) ≠ 0 :=
      card_group_ne_zero_complex (G := G)
    rw [sub_neg_eq_add, hcard, inv_mul_cancel₀ hnz]
  · have hval : χ.val ≠ ψ.val := fun h =>
      hχψ (Subtype.ext h)
    simp [hval, hχψ]

/-- Full Fourier reindexing for the inverse-character convention. -/
theorem sum_translate_inv_mulChar
    (q : G → ℂ) (χ : MulChar G ℂ) (h : G) :
    ∑ k : G, q (h * k⁻¹) * χ k =
      χ h * deletedFourierCoeff (G := G) q χ := by
  classical
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft h)
  have he_apply : ∀ k : G, e k = h * k⁻¹ := by
    intro k
    rfl
  have hsum := Equiv.sum_comp e (fun t : G => q t * χ (t⁻¹ * h))
  have hleft :
      (∑ k : G, q (e k) * χ ((e k)⁻¹ * h)) =
        ∑ k : G, q (h * k⁻¹) * χ k := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [he_apply]
    have hk : (h * k⁻¹)⁻¹ * h = k := by group
    rw [hk]
  rw [hleft] at hsum
  rw [hsum]
  unfold deletedFourierCoeff
  have hterm : ∀ t : G, q t * χ (t⁻¹ * h) =
      χ h * (q t * (χ t)⁻¹) := by
    intro t
    rw [map_mul, map_inv]
    ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  rw [← Finset.mul_sum]

/-- The first summand of the deleted convolution-character product. -/
theorem sum_nonidentity_translate_inv_mulChar
    [DecidableEq G]
    (q : G → ℂ) (χ : MulChar G ℂ) (h : G) :
    ∑ k : Nonidentity G, q (h * k.val⁻¹) * χ k.val =
      χ h * deletedFourierCoeff (G := G) q χ - q h := by
  classical
  have hfull := sum_translate_inv_mulChar (G := G) q χ h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))] at hfull
  rw [← sum_subtype_ne_eq_sum_erase (α := G) (a₀ := 1)
    (f := fun k : G => q (h * k⁻¹) * χ k)] at hfull
  have hsplit :
      q h + ∑ k : Nonidentity G, q (h * k.val⁻¹) * χ k.val =
        χ h * deletedFourierCoeff (G := G) q χ := by
    simpa using hfull
  linear_combination hsplit

/-- Deleted convolution against a nontrivial character gives the Fourier
coefficient eigenvalue. -/
theorem sum_nonidentity_deletedConvolution_mulChar
    [DecidableEq G]
    (q : G → ℂ) (χ : MulChar G ℂ) (hχ : χ ≠ 1) (h : G) :
    ∑ k : Nonidentity G, (q (h * k.val⁻¹) - q h) * χ k.val =
      χ h * deletedFourierCoeff (G := G) q χ := by
  classical
  have hfirst := sum_nonidentity_translate_inv_mulChar (G := G) q χ h
  have hchar := sum_nonidentity_mulChar_eq_neg_one (G := G) χ hχ
  have hsplit :
      (∑ k : Nonidentity G, (q (h * k.val⁻¹) - q h) * χ k.val) =
        (∑ k : Nonidentity G, q (h * k.val⁻¹) * χ k.val) -
          q h * ∑ k : Nonidentity G, χ k.val := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit, hfirst, hchar]
  ring

/-- The deleted convolution matrix on `G \ {1}`. -/
def deletedConvolutionMatrix
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    Matrix (NontrivChar G) (NontrivChar G) ℂ :=
  Matrix.of fun h k => q ((ρ h).val * (ρ k).val⁻¹) - q (ρ h).val

/-- The same deleted convolution matrix with the literal `G \ {1}` indices. -/
def deletedConvolutionMatrixOnNonidentity (q : G → ℂ) :
    Matrix (Nonidentity G) (Nonidentity G) ℂ :=
  Matrix.of fun h k => q (h.val * k.val⁻¹) - q h.val

omit [Fintype G] in
/-- Reindexing the literal deleted convolution matrix by `ρ` gives the
character-indexed matrix used in the diagonalization proof. -/
theorem deletedConvolutionMatrix_eq_submatrix
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    deletedConvolutionMatrix (G := G) ρ q =
      (deletedConvolutionMatrixOnNonidentity (G := G) q).submatrix ρ ρ := by
  ext h k
  rfl

/-- Deleted convolution diagonalizes against the deleted character matrix. -/
theorem deletedConvolution_mul_deletedCharacter
    [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    deletedConvolutionMatrix (G := G) ρ q *
        deletedCharacterMatrix (G := G) ρ =
      deletedCharacterMatrix (G := G) ρ *
        Matrix.diagonal (fun χ : NontrivChar G =>
          deletedFourierCoeff (G := G) q χ.val) := by
  classical
  ext h χ
  simp only [deletedConvolutionMatrix, deletedCharacterMatrix, Matrix.mul_apply,
    Matrix.of_apply, Matrix.diagonal_apply]
  rw [Equiv.sum_comp ρ (fun k : Nonidentity G =>
    (q ((ρ h).val * k.val⁻¹) - q (ρ h).val) * χ.val k.val)]
  rw [sum_nonidentity_deletedConvolution_mulChar
    (G := G) q χ.val χ.property (ρ h).val]
  rw [Finset.sum_eq_single χ]
  · simp
  · intro ψ _ hψ
    rw [if_neg hψ, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ χ) hmem

/-- Deleted Fourier determinant identity, in the `hk⁻¹` convention. -/
theorem det_deletedConvolutionMatrix_eq_prod_deletedFourierCoeff
    [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    (deletedConvolutionMatrix (G := G) ρ q).det =
      ∏ χ : NontrivChar G, deletedFourierCoeff (G := G) q χ.val := by
  classical
  have hmul := deletedConvolution_mul_deletedCharacter (G := G) ρ q
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hP : (deletedCharacterMatrix (G := G) ρ).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse
      (deletedCharacterMatrix_leftInverse (G := G) ρ)
  exact mul_right_cancel₀ hP (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdet)

/-- The deleted Fourier determinant identity in literal `G \ {1}` indices. -/
theorem det_deletedConvolutionMatrixOnNonidentity_eq_prod_deletedFourierCoeff
    [DecidableEq G] [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    (deletedConvolutionMatrixOnNonidentity (G := G) q).det =
      ∏ χ : NontrivChar G, deletedFourierCoeff (G := G) q χ.val := by
  have h := det_deletedConvolutionMatrix_eq_prod_deletedFourierCoeff
    (G := G) ρ q
  rw [deletedConvolutionMatrix_eq_submatrix] at h
  rwa [Matrix.det_submatrix_equiv_self] at h

/-- Inversion preserves the deleted index set. -/
def nonidentityInvEquiv : Nonidentity G ≃ Nonidentity G where
  toFun h := ⟨h.val⁻¹, inv_ne_one.mpr h.property⟩
  invFun h := ⟨h.val⁻¹, inv_ne_one.mpr h.property⟩
  left_inv h := by
    ext
    simp
  right_inv h := by
    ext
    simp

/-- The deleted convolution matrix in the `hk` convention used by the real
cyclotomic-unit logarithm matrix. -/
def deletedConvolutionMulMatrixOnNonidentity (q : G → ℂ) :
    Matrix (Nonidentity G) (Nonidentity G) ℂ :=
  Matrix.of fun h k => q (h.val * k.val) - q h.val

/-- The arbitrary-row deleted matrix in the `hk` convention, with rows ordered
as `h = h₀ * r`, `r ∈ G \ {1}`. -/
def deletedConvolutionMulMatrixAtReindexed (h₀ : G) (q : G → ℂ) :
    Matrix (Nonidentity G) (Nonidentity G) ℂ :=
  Matrix.of fun h k => q (h₀ * h.val * k.val) - q (h₀ * h.val)

omit [Fintype G] in
/-- Reindexing rows by `h = h₀ * r` in the `hk` convention translates `q`. -/
theorem deletedConvolutionMulMatrixAtReindexed_eq_translated
    (h₀ : G) (q : G → ℂ) :
    deletedConvolutionMulMatrixAtReindexed (G := G) h₀ q =
      deletedConvolutionMulMatrixOnNonidentity (G := G) (fun h => q (h₀ * h)) := by
  ext h k
  simp [deletedConvolutionMulMatrixAtReindexed, deletedConvolutionMulMatrixOnNonidentity,
    mul_assoc]

omit [Fintype G] in
/-- The `hk` matrix is a row-inversion permutation of the `hk⁻¹` matrix
`x ↦ q(x⁻¹)`. -/
theorem deletedConvolutionMulMatrix_eq_invRow_submatrix (q : G → ℂ) :
    deletedConvolutionMulMatrixOnNonidentity (G := G) q =
      (deletedConvolutionMatrixOnNonidentity (G := G) (fun x => q x⁻¹)).submatrix
        (nonidentityInvEquiv (G := G)) id := by
  ext h k
  simp [deletedConvolutionMulMatrixOnNonidentity, deletedConvolutionMatrixOnNonidentity,
    nonidentityInvEquiv, mul_comm]

/-- Fourier coefficient for the non-inverse character convention. -/
def deletedFourierCoeffMul (q : G → ℂ) (χ : MulChar G ℂ) : ℂ :=
  ∑ h : G, χ h * q h

omit [Fintype G] in
/-- The product of all character values at a fixed group element has square
one. -/
theorem prod_mulChar_apply_sq_eq_one
    [Fintype (MulChar G ℂ)] (h₀ : G) :
    (∏ χ : MulChar G ℂ, χ h₀) ^ 2 = 1 := by
  classical
  set P : ℂ := ∏ χ : MulChar G ℂ, χ h₀
  have hP_inv : P = P⁻¹ := by
    calc
      P = ∏ χ : MulChar G ℂ, χ h₀ := rfl
      _ = ∏ χ : MulChar G ℂ, (χ⁻¹) h₀ := by
        rw [← Equiv.prod_comp (Equiv.inv (MulChar G ℂ)) (fun χ => χ h₀)]
        rfl
      _ = ∏ χ : MulChar G ℂ, (χ h₀)⁻¹ := by
        refine Finset.prod_congr rfl ?_
        intro χ _
        rw [MulChar.inv_apply_eq_inv']
      _ = P⁻¹ := by
        rw [Finset.prod_inv_distrib]
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro χ _
    exact (IsUnit.map χ.toMonoidHom (Group.isUnit h₀)).ne_zero
  calc
    P ^ 2 = P * P := pow_two P
    _ = P * P⁻¹ := congrArg (fun z => P * z) hP_inv
    _ = 1 := mul_inv_cancel₀ hP_ne

omit [Fintype G] in
/-- The product of the nontrivial character values at a fixed group element
has square one. -/
theorem prod_nontriv_mulChar_apply_sq_eq_one
    [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)] (h₀ : G) :
    (∏ χ : NontrivChar G, χ.val h₀) ^ 2 = 1 := by
  classical
  have herase :
      (∏ χ : NontrivChar G, χ.val h₀) =
        ∏ χ ∈ (Finset.univ : Finset (MulChar G ℂ)).erase 1, χ h₀ := by
    rw [Finset.prod_subtype
      (p := fun χ : MulChar G ℂ => χ ≠ 1)
      (s := (Finset.univ : Finset (MulChar G ℂ)).erase 1)
      (f := fun χ => χ h₀)]
    intro χ
    simp [Finset.mem_erase]
  rw [herase]
  have hfull := prod_mulChar_apply_sq_eq_one (G := G) h₀
  have htriv : (1 : MulChar G ℂ) h₀ = 1 :=
    MulChar.one_apply (Group.isUnit h₀)
  have herase_full :
      (∏ χ ∈ (Finset.univ : Finset (MulChar G ℂ)).erase 1, χ h₀) =
        ∏ χ : MulChar G ℂ, χ h₀ :=
    Finset.prod_erase (s := (Finset.univ : Finset (MulChar G ℂ)))
      (f := fun χ => χ h₀) (a := 1) htriv
  rw [herase_full]
  exact hfull

omit [Fintype G] in
/-- The product of inverse nontrivial character values at a fixed group
element also has square one. -/
theorem prod_nontriv_mulChar_apply_inv_sq_eq_one
    [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)] (h₀ : G) :
    (∏ χ : NontrivChar G, (χ.val h₀)⁻¹) ^ 2 = 1 := by
  classical
  rw [show (∏ χ : NontrivChar G, (χ.val h₀)⁻¹) =
      (∏ χ : NontrivChar G, χ.val h₀)⁻¹ from by
    rw [Finset.prod_inv_distrib]]
  rw [inv_pow, prod_nontriv_mulChar_apply_sq_eq_one (G := G) h₀, inv_one]

/-- Translating the input of `q` by `h₀` multiplies the non-inverse-character
Fourier coefficient by `(χ h₀)⁻¹`. -/
theorem deletedFourierCoeffMul_mulLeft
    (q : G → ℂ) (χ : MulChar G ℂ) (h₀ : G) :
    deletedFourierCoeffMul (G := G) (fun h => q (h₀ * h)) χ =
      (χ h₀)⁻¹ * deletedFourierCoeffMul (G := G) q χ := by
  classical
  unfold deletedFourierCoeffMul
  have hsum := Equiv.sum_comp (Equiv.mulLeft h₀)
    (fun h : G => χ (h₀⁻¹ * h) * q h)
  have hleft :
      (∑ x : G, χ (h₀⁻¹ * (Equiv.mulLeft h₀) x) *
          q ((Equiv.mulLeft h₀) x)) =
        ∑ x : G, χ x * q (h₀ * x) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    simp
  rw [hleft] at hsum
  rw [hsum]
  have hterm : ∀ h : G, χ (h₀⁻¹ * h) * q h =
      (χ h₀)⁻¹ * (χ h * q h) := by
    intro h
    rw [map_mul, map_inv]
    ring
  rw [Finset.sum_congr rfl (fun h _ => hterm h)]
  rw [← Finset.mul_sum]

/-- Inverting the argument changes the inverse-character coefficient into the
non-inverse-character coefficient. -/
theorem deletedFourierCoeff_invArg_eq_mul
    (q : G → ℂ) (χ : MulChar G ℂ) :
    deletedFourierCoeff (G := G) (fun x => q x⁻¹) χ =
      deletedFourierCoeffMul (G := G) q χ := by
  classical
  unfold deletedFourierCoeff deletedFourierCoeffMul
  have hsum := Equiv.sum_comp (Equiv.inv G)
    (fun h : G => q h * (χ h⁻¹)⁻¹)
  have hleft :
      (∑ x : G, q ((Equiv.inv G) x) * (χ ((Equiv.inv G) x)⁻¹)⁻¹) =
        ∑ x : G, q x⁻¹ * (χ x)⁻¹ := by
    refine Finset.sum_congr rfl ?_
    intro x _
    simp
  rw [hleft] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [map_inv]
  rw [inv_inv]
  rw [mul_comm]

/-- Squared determinant identity in the `hk` convention. The square removes
the sign of the row-inversion permutation. -/
theorem det_deletedConvolutionMulMatrixOnNonidentity_sq_eq_prod_deletedFourierCoeffMul_sq
    [DecidableEq G] [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (q : G → ℂ) :
    (deletedConvolutionMulMatrixOnNonidentity (G := G) q).det ^ 2 =
      (∏ χ : NontrivChar G, deletedFourierCoeffMul (G := G) q χ.val) ^ 2 := by
  classical
  rw [deletedConvolutionMulMatrix_eq_invRow_submatrix]
  rw [Matrix.det_permute]
  rw [mul_pow]
  rw [show ((↑↑(Equiv.Perm.sign (nonidentityInvEquiv (G := G))) : ℂ)) ^ 2 = 1 from ?_]
  · rw [one_mul]
    rw [det_deletedConvolutionMatrixOnNonidentity_eq_prod_deletedFourierCoeff
      (G := G) ρ (fun x => q x⁻¹)]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro χ _
    exact deletedFourierCoeff_invArg_eq_mul (G := G) q χ.val
  · have h_sign : (Equiv.Perm.sign (nonidentityInvEquiv (G := G))) ^ 2 = 1 :=
      Int.units_pow_two _
    have h_cast : (((Equiv.Perm.sign (nonidentityInvEquiv (G := G))) ^ 2 : ℤˣ) : ℂ) =
        ((1 : ℤˣ) : ℂ) := by
      rw [h_sign]
    push_cast at h_cast ⊢
    exact_mod_cast h_cast

/-- Arbitrary omitted-row determinant identity in the `hk` convention, squared.
The explicit character factor is kept; in applications it is a sign. -/
theorem det_deletedConvolutionMulMatrixAtReindexed_sq_eq_charFactor_mul_prod_sq
    [DecidableEq G] [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (h₀ : G) (q : G → ℂ) :
    (deletedConvolutionMulMatrixAtReindexed (G := G) h₀ q).det ^ 2 =
      ((∏ χ : NontrivChar G, (χ.val h₀)⁻¹) *
        ∏ χ : NontrivChar G, deletedFourierCoeffMul (G := G) q χ.val) ^ 2 := by
  classical
  rw [deletedConvolutionMulMatrixAtReindexed_eq_translated]
  rw [det_deletedConvolutionMulMatrixOnNonidentity_sq_eq_prod_deletedFourierCoeffMul_sq
    (G := G) ρ (fun h => q (h₀ * h))]
  congr 1
  simp_rw [deletedFourierCoeffMul_mulLeft (G := G) q]
  rw [Finset.prod_mul_distrib]

/-- Arbitrary omitted-row determinant identity in the `hk` convention, squared,
with the harmless character factor removed. -/
theorem det_deletedConvolutionMulMatrixAtReindexed_sq_eq_prod_deletedFourierCoeffMul_sq
    [DecidableEq G] [Fintype (MulChar G ℂ)] [DecidableEq (MulChar G ℂ)]
    (ρ : NontrivChar G ≃ Nonidentity G) (h₀ : G) (q : G → ℂ) :
    (deletedConvolutionMulMatrixAtReindexed (G := G) h₀ q).det ^ 2 =
      (∏ χ : NontrivChar G, deletedFourierCoeffMul (G := G) q χ.val) ^ 2 := by
  classical
  rw [det_deletedConvolutionMulMatrixAtReindexed_sq_eq_charFactor_mul_prod_sq
    (G := G) ρ h₀ q]
  rw [mul_pow, prod_nontriv_mulChar_apply_inv_sq_eq_one (G := G) h₀, one_mul]

end FiniteGroup

end CyclotomicUnits
end KummerCriterion

-- Adapted from KummerCriterion d6f2d56 (Apache-2.0), restricted to the finite quotient.
namespace KummerCriterion
noncomputable section
open scoped BigOperators
open Classical
abbrev CyclotomicUnitDelta (p : ℕ) := (ZMod p)ˣ
variable (p : ℕ) [hp : Fact p.Prime]
abbrev CyclotomicEvenDeltaSubgroup : Subgroup (CyclotomicUnitDelta p) :=
  Subgroup.zpowers (-1 : CyclotomicUnitDelta p)
abbrev CyclotomicEvenDelta : Type :=
  CyclotomicUnitDelta p ⧸ CyclotomicEvenDeltaSubgroup p
def cyclotomicEvenDeltaQuotient : CyclotomicUnitDelta p →* CyclotomicEvenDelta p :=
  QuotientGroup.mk' (CyclotomicEvenDeltaSubgroup p)
theorem cyclotomicEvenDeltaQuotient_apply (a : CyclotomicUnitDelta p) :
    cyclotomicEvenDeltaQuotient p a = QuotientGroup.mk a :=
  rfl
theorem cyclotomicEvenDeltaQuotient_neg_one :
    cyclotomicEvenDeltaQuotient p (-1 : CyclotomicUnitDelta p) = 1 :=
  (QuotientGroup.eq_one_iff (-1 : CyclotomicUnitDelta p)).2 (Subgroup.mem_zpowers _)
theorem cyclotomicEvenDeltaQuotient_neg (a : CyclotomicUnitDelta p) :
    cyclotomicEvenDeltaQuotient p (-a) = cyclotomicEvenDeltaQuotient p a := by
  have h : -a = (-1 : CyclotomicUnitDelta p) * a := (neg_one_mul a).symm
  rw [h, map_mul, cyclotomicEvenDeltaQuotient_neg_one, one_mul]
def evenFunctionDescend {R : Type*} (f : CyclotomicUnitDelta p → R)
    (hf_even : ∀ a : CyclotomicUnitDelta p, f (-a) = f a) :
    CyclotomicEvenDelta p → R :=
  fun q => q.liftOn f (fun a b hab => by
    have hab' : a⁻¹ * b ∈ CyclotomicEvenDeltaSubgroup p :=
      QuotientGroup.leftRel_apply.mp hab
    rw [CyclotomicEvenDeltaSubgroup, Subgroup.mem_zpowers_iff] at hab'
    obtain ⟨k, hk⟩ := hab'
    have h_b : b = a * ((-1 : CyclotomicUnitDelta p) ^ k) := by
      rw [hk]; group
    have h_sq : ((-1 : CyclotomicUnitDelta p) ^ (2 : ℕ)) = 1 := by
      rw [sq, neg_one_mul, neg_neg]
    rw [zpow_eq_zpow_emod' k h_sq] at h_b
    have h_mod : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by omega
    rcases h_mod with h0 | h1
    · rw [h0, zpow_zero, mul_one] at h_b
      rw [h_b]
    · rw [h1, zpow_one] at h_b
      rw [h_b, mul_neg_one, hf_even])
theorem evenFunctionDescend_apply_mk {R : Type*} (f : CyclotomicUnitDelta p → R)
    (hf_even : ∀ a : CyclotomicUnitDelta p, f (-a) = f a)
    (a : CyclotomicUnitDelta p) :
    evenFunctionDescend (p := p) f hf_even
        ((QuotientGroup.mk a) : CyclotomicEvenDelta p) = f a := by
  rfl
def evenDeltaCharacterPullback {R : Type*} [CommMonoidWithZero R]
    (χ : MulChar (CyclotomicEvenDelta p) R) :
    MulChar (CyclotomicUnitDelta p) R where
  toFun a := χ (cyclotomicEvenDeltaQuotient p a)
  map_one' := by simp [cyclotomicEvenDeltaQuotient]
  map_mul' a b := by simp [cyclotomicEvenDeltaQuotient, map_mul]
  map_nonunit' a ha := (ha (Group.isUnit a)).elim
local instance (priority := low) {A : Type*} [Finite A] : Fintype A := Fintype.ofFinite A
theorem cyclotomicEvenDeltaSubgroup_card (hp_gt_two : 2 < p) :
    Fintype.card (CyclotomicEvenDeltaSubgroup p) = 2 := by
  change Fintype.card (Subgroup.zpowers (-1 : CyclotomicUnitDelta p)) = 2
  rw [Fintype.card_zpowers]
  have hp_ne_two : p ≠ 2 := by omega
  rw [← orderOf_units, Units.coe_neg_one, orderOf_neg_one, ringChar.eq (ZMod p) p,
    if_neg hp_ne_two]
theorem cyclotomicEvenDelta_card (hp_gt_two : 2 < p) :
    Fintype.card (CyclotomicEvenDelta p) = (p - 1) / 2 := by
  have hcard :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (CyclotomicEvenDeltaSubgroup p)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    show Fintype.card (CyclotomicUnitDelta p) = p - 1 by rw [ZMod.card_units],
    cyclotomicEvenDeltaSubgroup_card (p := p) hp_gt_two] at hcard
  exact Nat.eq_div_of_mul_eq_right (by decide)
    (by linarith : 2 * Fintype.card (CyclotomicEvenDelta p) = p - 1)
end
end KummerCriterion
namespace OMA.RealIndex
noncomputable section
open Classical KummerCriterion
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]
theorem norm_one_sub_stdAddChar_neg (a : ZMod p) :
    ‖(1 : ℂ) - ZMod.stdAddChar (N := p) (-a)‖ =
      ‖(1 : ℂ) - ZMod.stdAddChar (N := p) a‖ := by
  rw [AddChar.map_neg_eq_conj]
  rw [show (1 : ℂ) - (starRingEnd ℂ) (ZMod.stdAddChar (N := p) a) =
        (starRingEnd ℂ) (1 - ZMod.stdAddChar (N := p) a) from by
    rw [map_sub]; simp]
  exact Complex.norm_conj _
theorem log_norm_one_sub_stdAddChar_unit_neg (a : (ZMod p)ˣ) :
    Real.log ‖(1 : ℂ) - ZMod.stdAddChar (N := p) ((↑(-a) : ZMod p))‖ =
      Real.log ‖(1 : ℂ) - ZMod.stdAddChar (N := p) ((↑a : ZMod p))‖ := by
  have h_cast : ((-a : (ZMod p)ˣ) : ZMod p) = -((a : (ZMod p)ˣ) : ZMod p) := by
    push_cast; rfl
  rw [h_cast, norm_one_sub_stdAddChar_neg]
noncomputable def convolutionLogNormDescended :
    KummerCriterion.CyclotomicEvenDelta p → ℂ :=
  KummerCriterion.evenFunctionDescend (p := p)
    (fun a : KummerCriterion.CyclotomicUnitDelta p =>
      ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (N := p) ((a : ZMod p))‖ : ℝ) : ℂ))
    (fun a => by
      have h := log_norm_one_sub_stdAddChar_unit_neg (p := p) a
      exact_mod_cast h)
theorem nat_card_mulChar_cyclotomicEvenDelta_eq :
    Nat.card (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) =
      Nat.card (KummerCriterion.CyclotomicEvenDelta p) := by
  rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
  exact Nat.card_congr toUnits.symm.toEquiv
noncomputable def quotientEigenvalue
    (ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) : ℂ :=
  ∑ ā : KummerCriterion.CyclotomicEvenDelta p,
    ξ ā * convolutionLogNormDescended p ā
theorem sum_full_eq_two_mul_sum_descended (f : KummerCriterion.CyclotomicUnitDelta p → ℂ)
    (hf_even : ∀ a, f (-a) = f a) (hp_two : 2 < p) :
    ∑ a : KummerCriterion.CyclotomicUnitDelta p, f a =
      2 * ∑ b : KummerCriterion.CyclotomicEvenDelta p,
            KummerCriterion.evenFunctionDescend (p := p) f hf_even b := by
  classical
  have h_step1 : ∀ a, f a =
      KummerCriterion.evenFunctionDescend (p := p) f hf_even
        (KummerCriterion.cyclotomicEvenDeltaQuotient p a) := by
    intro a
    rw [KummerCriterion.cyclotomicEvenDeltaQuotient_apply,
        KummerCriterion.evenFunctionDescend_apply_mk]
  simp_rw [h_step1]
  rw [Finset.sum_comp _ (KummerCriterion.cyclotomicEvenDeltaQuotient p)]
  have h_image : Finset.image (KummerCriterion.cyclotomicEvenDeltaQuotient p)
        (Finset.univ : Finset (KummerCriterion.CyclotomicUnitDelta p)) =
      Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro b
    rw [Finset.mem_image]
    refine ⟨Quotient.out b, Finset.mem_univ _, ?_⟩
    rw [KummerCriterion.cyclotomicEvenDeltaQuotient_apply]
    exact Quotient.out_eq b
  rw [h_image]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have h_card : ({a ∈ (Finset.univ : Finset (KummerCriterion.CyclotomicUnitDelta p)) |
      KummerCriterion.cyclotomicEvenDeltaQuotient p a = b}).card = 2 := by
    have h_equiv := QuotientGroup.preimageMkEquivSubgroupProdSet
      (KummerCriterion.CyclotomicEvenDeltaSubgroup p) ({b} : Set _)
    have h_card_eq :
        Fintype.card (QuotientGroup.mk ⁻¹' ({b} : Set _) :
            Set (KummerCriterion.CyclotomicUnitDelta p)) =
        Fintype.card (KummerCriterion.CyclotomicEvenDeltaSubgroup p) * 1 := by
      rw [Fintype.card_congr h_equiv, Fintype.card_prod]
      simp
    rw [KummerCriterion.cyclotomicEvenDeltaSubgroup_card (p := p) hp_two] at h_card_eq
    rw [show ({a ∈ Finset.univ | KummerCriterion.cyclotomicEvenDeltaQuotient p a = b} :
        Finset _).card =
        Fintype.card (QuotientGroup.mk ⁻¹' ({b} : Set _) :
            Set (KummerCriterion.CyclotomicUnitDelta p)) from ?_]
    · omega
    · rw [Fintype.card_ofFinset]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff]
      rfl
  rw [h_card]
  ring
theorem two_mul_quotientEigenvalue_eq_sum_full
    (ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) (hp_two : 2 < p) :
    2 * quotientEigenvalue p ξ =
      ∑ a : KummerCriterion.CyclotomicUnitDelta p,
        KummerCriterion.evenDeltaCharacterPullback (p := p) ξ a *
          ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (N := p) ((a : ZMod p))‖ : ℝ) : ℂ) := by
  set f : KummerCriterion.CyclotomicUnitDelta p → ℂ := fun a =>
    KummerCriterion.evenDeltaCharacterPullback (p := p) ξ a *
      ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (N := p) ((a : ZMod p))‖ : ℝ) : ℂ) with hf_def
  have hf_even : ∀ a : KummerCriterion.CyclotomicUnitDelta p, f (-a) = f a := by
    intro a
    simp only [hf_def]
    rw [log_norm_one_sub_stdAddChar_unit_neg (p := p) a]
    congr 1
    change ξ (KummerCriterion.cyclotomicEvenDeltaQuotient p (-a)) =
        ξ (KummerCriterion.cyclotomicEvenDeltaQuotient p a)
    rw [KummerCriterion.cyclotomicEvenDeltaQuotient_neg]
  have h_half := sum_full_eq_two_mul_sum_descended (p := p) f hf_even hp_two
  have h_quot_eq : quotientEigenvalue p ξ =
      ∑ b : KummerCriterion.CyclotomicEvenDelta p,
        KummerCriterion.evenFunctionDescend (p := p) f hf_even b := by
    unfold quotientEigenvalue
    refine Finset.sum_congr rfl (fun b _ => ?_)
    obtain ⟨a, rfl⟩ : ∃ a : KummerCriterion.CyclotomicUnitDelta p,
        KummerCriterion.cyclotomicEvenDeltaQuotient p a = b :=
      ⟨Quotient.out b,
        by rw [KummerCriterion.cyclotomicEvenDeltaQuotient_apply]; exact Quotient.out_eq b⟩
    rw [KummerCriterion.cyclotomicEvenDeltaQuotient_apply]
    rw [KummerCriterion.evenFunctionDescend_apply_mk]
    simp only [hf_def]
    unfold convolutionLogNormDescended
    rw [KummerCriterion.evenFunctionDescend_apply_mk]
    rfl
  rw [h_quot_eq, ← h_half]
noncomputable def dirichletOfQuotientChar
    (ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) :
    DirichletCharacter ℂ p :=
  MulChar.ofUnitHom
    ((KummerCriterion.evenDeltaCharacterPullback (p := p) ξ).toUnitHom.comp
      toUnits.toMonoidHom)
theorem dirichletOfQuotientChar_apply_unit
    (ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ)
    (a : KummerCriterion.CyclotomicUnitDelta p) :
    dirichletOfQuotientChar p ξ ((a : ZMod p)) =
      ξ (KummerCriterion.cyclotomicEvenDeltaQuotient p a) := by
  unfold dirichletOfQuotientChar
  rw [MulChar.ofUnitHom_coe]
  rw [MonoidHom.comp_apply]
  rw [MulChar.coe_toUnitHom]
  change (KummerCriterion.evenDeltaCharacterPullback (p := p) ξ)
      ((toUnits a).val) = _
  change (KummerCriterion.evenDeltaCharacterPullback (p := p) ξ) a = _
  rfl
theorem dirichletOfQuotientChar_even
    (ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) :
    (dirichletOfQuotientChar p ξ).Even := by
  change (dirichletOfQuotientChar p ξ) (-1 : ZMod p) = 1
  have h_cast : (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) := by
    rw [Units.val_neg, Units.val_one]
  rw [h_cast]
  rw [dirichletOfQuotientChar_apply_unit p ξ (-1 : (ZMod p)ˣ)]
  rw [KummerCriterion.cyclotomicEvenDeltaQuotient_neg_one]
  exact MulChar.map_one ξ
theorem dirichletOfQuotientChar_injective :
    Function.Injective (dirichletOfQuotientChar p) := by
  intro ξ₁ ξ₂ h
  apply MulChar.ext
  intro ā
  have h_repr : ∃ a : KummerCriterion.CyclotomicUnitDelta p,
      KummerCriterion.cyclotomicEvenDeltaQuotient p a =
        ((ā : KummerCriterion.CyclotomicEvenDelta p)) := by
    refine ⟨Quotient.out ((ā : KummerCriterion.CyclotomicEvenDelta p)), ?_⟩
    rw [KummerCriterion.cyclotomicEvenDeltaQuotient_apply]
    exact Quotient.out_eq _
  obtain ⟨a, ha⟩ := h_repr
  rw [← ha]
  have h_at_a : dirichletOfQuotientChar p ξ₁ ((a : ZMod p)) =
      dirichletOfQuotientChar p ξ₂ ((a : ZMod p)) := by
    rw [h]
  rw [dirichletOfQuotientChar_apply_unit p ξ₁ a,
      dirichletOfQuotientChar_apply_unit p ξ₂ a] at h_at_a
  exact h_at_a
theorem dirichletOfQuotientChar_one :
    dirichletOfQuotientChar p
        (1 : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) =
      (1 : DirichletCharacter ℂ p) := by
  apply MulChar.ext
  intro u
  rw [dirichletOfQuotientChar_apply_unit]
  rw [MulChar.one_apply u.isUnit]
  rw [MulChar.one_apply (Group.isUnit _)]
open Classical in
theorem prod_quotient_eq_even (hp_two : 2 < p) (F : DirichletCharacter ℂ p → ℂ) :
    letI : Fintype (MulChar (CyclotomicEvenDelta p) ℂ) := Fintype.ofFinite _
    ∏ ξ ∈ (Finset.univ : Finset (MulChar (CyclotomicEvenDelta p) ℂ)).erase 1, F (dirichletOfQuotientChar p ξ) = ∏ χ ∈ qi p, F χ := by
  classical
  let : Fintype (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) := Fintype.ofFinite _
  change (∏ ξ ∈ (Finset.univ : Finset
        (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ)).erase 1,
      F (dirichletOfQuotientChar p ξ)) =
    ∏ χ ∈ KummerCriterion.qi p, F χ
  have h_card_mc : Fintype.card (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) =
      (p - 1) / 2 := by
    have h1 : Fintype.card (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) =
        Nat.card (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ) :=
      Nat.card_eq_fintype_card.symm
    rw [h1, nat_card_mulChar_cyclotomicEvenDelta_eq p]
    rw [Nat.card_eq_fintype_card]
    exact KummerCriterion.cyclotomicEvenDelta_card (p := p) hp_two
  have h_p_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  refine Finset.prod_bij (fun ξ _ => dirichletOfQuotientChar p ξ) ?_ ?_ ?_ ?_
  · intro ξ hξ
    rw [Finset.mem_erase] at hξ
    obtain ⟨hξ_ne, _⟩ := hξ
    rw [KummerCriterion.qi, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact dirichletOfQuotientChar_even p ξ
    · intro h_one
      apply hξ_ne
      have h_eq : dirichletOfQuotientChar p ξ = dirichletOfQuotientChar p 1 := by
        rw [dirichletOfQuotientChar_one]
        exact h_one
      exact dirichletOfQuotientChar_injective p h_eq
  · intro ξ₁ _ ξ₂ _ h
    exact dirichletOfQuotientChar_injective p h
  · intro χ hχ
    have h_card_eq : (KummerCriterion.qi p).card =
        ((Finset.univ : Finset
            (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ)).erase 1).card := by
      rw [KummerCriterion.card_evenNontrivialCharacters (p := p) (by omega)]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [Finset.card_univ, h_card_mc]
      rcases h_p_odd with ⟨k, hk⟩
      omega
    have h_in : ∀ ξ : MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ,
        ξ ∈ (Finset.univ : Finset
              (MulChar (KummerCriterion.CyclotomicEvenDelta p) ℂ)).erase 1 →
        dirichletOfQuotientChar p ξ ∈ KummerCriterion.qi p := by
      intro ξ hξ
      rw [Finset.mem_erase] at hξ
      obtain ⟨hξ_ne, _⟩ := hξ
      rw [KummerCriterion.qi, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact dirichletOfQuotientChar_even p ξ
      · intro h_one
        apply hξ_ne
        have h_eq : dirichletOfQuotientChar p ξ = dirichletOfQuotientChar p 1 := by
          rw [dirichletOfQuotientChar_one]
          exact h_one
        exact dirichletOfQuotientChar_injective p h_eq
    have h_surj := Finset.surj_on_of_inj_on_of_card_le
      (fun ξ (_ : ξ ∈ _) => dirichletOfQuotientChar p ξ)
      (fun ξ hξ => h_in ξ hξ)
      (fun ξ₁ ξ₂ _ _ h => dirichletOfQuotientChar_injective p h)
      h_card_eq.le χ hχ
    obtain ⟨a, ha_mem, ha_eq⟩ := h_surj
    exact ⟨a, ha_mem, ha_eq.symm⟩
  · intro ξ _
    rfl

end
end OMA.RealIndex

namespace OMA.RealIndex
noncomputable section
open Classical KummerCriterion KummerCriterion.CyclotomicUnits
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]

theorem sum_units_eq_univ (F : ZMod p → ℂ) (hz : F 0 = 0) :
    (∑ u : (ZMod p)ˣ, F u.val) = ∑ a : ZMod p, F a := by
  classical
  calc
    _ = ∑ a : {a : ZMod p // a ≠ 0}, F a.val := by
      exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
    _ = ∑ a ∈ Finset.univ.erase 0, F a := (Finset.sum_subtype _ (fun _ => by simp) F).symm
    _ = _ := by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hz, zero_add]

theorem doubled_log_coeff_eq (hp2 : 2 < p) (ξ : MulChar (CyclotomicEvenDelta p) ℂ) :
    deletedFourierCoeffMul (fun x => 2 * convolutionLogNormDescended p x) ξ =
      u4 p (dirichletOfQuotientChar p ξ)⁻¹ := by
  classical
  change (∑ x, ξ x * (2 * convolutionLogNormDescended p x)) = _
  calc
    _ = 2 * quotientEigenvalue p ξ := by
      rw [quotientEigenvalue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [two_mul_quotientEigenvalue_eq_sum_full p ξ hp2, u4, inv_inv]
      let F : ZMod p → ℂ := fun a => dirichletOfQuotientChar p ξ a *
        (Real.log ‖(1:ℂ) - ZMod.stdAddChar (N:=p) a‖ : ℂ)
      change _ = ∑ a, F a
      rw [← sum_units_eq_univ p F (by simp [F])]
      apply Finset.sum_congr rfl
      intro a _
      simp only [F, dirichletOfQuotientChar_apply_unit]
      rfl

theorem real_deleted_det_sq_eq_log_product (hp2 : 2 < p) (h₀ : CyclotomicEvenDelta p) :
    (deletedConvolutionMulMatrixAtReindexed h₀
      (fun x => 2 * convolutionLogNormDescended p x)).det ^ 2 =
      (∏ χ ∈ qi p, u4 p χ)^2 := by
  classical
  let G := CyclotomicEvenDelta p
  letI : Fintype (MulChar G ℂ) := Fintype.ofFinite _
  have card : Fintype.card (MulChar G ℂ) = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using nat_card_mulChar_cyclotomicEvenDelta_eq p
  let ρ : NontrivChar G ≃ Nonidentity G := Fintype.equivOfCardEq (by
    simpa [NontrivChar, Nonidentity] using congrArg (fun n : ℕ => n-1) card)
  rw [det_deletedConvolutionMulMatrixAtReindexed_sq_eq_prod_deletedFourierCoeffMul_sq ρ]
  simp_rw [doubled_log_coeff_eq p hp2]
  congr 1
  calc
    _ = ∏ ξ ∈ (Finset.univ : Finset (MulChar G ℂ)).erase 1, u4 p (dirichletOfQuotientChar p ξ)⁻¹ :=
      (Finset.prod_subtype _ (fun _ => by simp) _).symm
    _ = ∏ χ ∈ qi p, u4 p χ⁻¹ := prod_quotient_eq_even p hp2 (fun χ => u4 p χ⁻¹)
    _ = _ := by
      have closed (χ : DirichletCharacter ℂ p) (hχ : χ ∈ qi p) : χ⁻¹ ∈ qi p := by
        obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hχ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by
          change χ⁻¹ (-1) = 1
          rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from he, inv_one]), inv_ne_one.mpr hn⟩
      exact Finset.prod_bij (fun χ _ => χ⁻¹) closed (fun _ _ _ _ eq => inv_injective eq)
        (fun χ hχ => ⟨χ⁻¹, closed χ hχ, inv_inv χ⟩) (fun _ _ => rfl)
end
end OMA.RealIndex

namespace OMA.RealIndex
open NumberField KummerCriterion KummerCriterion.CyclotomicUnits
open scoped BigOperators
open Classical

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField BigOperators

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

def normGeneratorImages (g : Fin ((p - 3) / 2) → (𝓞 (oMR K))ˣ) : Prop :=
  ∀ a, algebraMap (𝓞 (oMR K)) K (g a : 𝓞 (oMR K)) =
    (∑ i ∈ Finset.range (a.val + 2), IsCyclotomicExtension.zeta p ℚ K ^ i) *
      (∑ i ∈ Finset.range (a.val + 2), (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ i)

noncomputable def realRankFamily (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ)
    (i : Fin (Units.rank (oMR K))) : (𝓞 (oMR K))ˣ :=
  g (i.cast ((IsCMField.units_rank_eq_units_rank (K := K)).trans (KummerCriterion.xp (p := p) (K := K))))

theorem exists_norm_generators :
    ∃ g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ, normGeneratorImages p K g := by
  classical
  let z := IsCyclotomicExtension.zeta p ℚ K
  let prim : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hc : ringOfIntegersComplexConj K prim.toInteger = prim.toInteger ^ (p-1) :=
    KummerCriterion.rT (p := p) (K := K)
  have hz : z^(p-1) = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, prim.pow_eq_one]
  apply Classical.axiomOfChoice (r := fun (a : Fin ((p-3)/2)) (v : (𝓞 (oMR K))ˣ) =>
    algebraMap (𝓞 (oMR K)) K (v : 𝓞 (oMR K)) =
      (∑ i ∈ Finset.range (a.val + 2), z ^ i) * ∑ i ∈ Finset.range (a.val + 2), z⁻¹ ^ i)
  intro a
  have ha := a.isLt
  have hcop : (a.val + 2).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  let F := (prim.toInteger_isPrimitiveRoot.geom_sum_isUnit hp.out.two_le hcop).unit
  let U := F * unitsComplexConj K F
  have fixed : unitsComplexConj K U = U := by
    apply Units.ext
    apply RingOfIntegers.ext
    simp [U, mul_comm, unitsComplexConj]
  obtain ⟨v,hv⟩ := (mem_realUnits_iff K U).mp ((unitsComplexConj_eq_self_iff K U).mp fixed)
  refine ⟨v, ?_⟩
  rw [IsScalarTower.algebraMap_apply (𝓞 (oMR K)) (𝓞 K) K]
  change algebraMap (𝓞 K) K (algebraMap (𝓞 (oMR K)) (𝓞 K) (v : 𝓞 _)) = _
  rw [hv]
  change algebraMap (𝓞 K) K ((∑ i ∈ Finset.range (a.val + 2), prim.toInteger ^ i) *
    ringOfIntegersComplexConj K (∑ i ∈ Finset.range (a.val + 2), prim.toInteger ^ i)) = _
  simp only [map_mul, map_sum, map_pow, hc]
  change _ * (∑ i ∈ Finset.range (a.val + 2), (z ^ (p - 1)) ^ i) = _
  rw [hz]
  rfl

theorem signed_generator_index (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ) :
    ((Subgroup.closure ({(-1 : (𝓞 (oMR K))ˣ)} ∪ Set.range g)).index : ℝ) =
      Units.regOfFamily (realRankFamily p K g) / Units.regulator (oMR K) := by
  have hr : Set.range (realRankFamily p K g) = Set.range g := by
    let e : Units.rank (oMR K) = (p-3)/2 :=
      (IsCMField.units_rank_eq_units_rank (K := K)).trans (KummerCriterion.xp (p := p) (K := K))
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.cast e,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.cast e.symm, by simp [realRankFamily]⟩
  have htor : Units.torsion (oMR K) = Subgroup.closure {(-1 : (𝓞 (oMR K))ˣ)} := by
    apply le_antisymm
    · intro x hx
      rcases KummerCriterion.wq (K := K) ⟨x,hx⟩ with he | he
      · rw [show x = 1 from he]
        exact Subgroup.one_mem _
      · rw [show x = -1 from he]
        exact Subgroup.subset_closure (Set.mem_singleton _)
    · exact (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr neg_one_mem_torsion)
  rw [Units.regOfFamily_div_regulator, hr, htor, Subgroup.closure_union, sup_comm]

theorem norm_generator_index_of_square (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ) (n : ℕ)
    (hsq : (Units.regOfFamily (realRankFamily p K g) : ℂ)^2 =
      ((n:ℂ) * (Units.regulator (oMR K) : ℂ))^2) :
    (Subgroup.closure ({(-1 : (𝓞 (oMR K))ˣ)} ∪ Set.range g)).index = n := by
  let I := (Subgroup.closure ({(-1 : (𝓞 (oMR K))ˣ)} ∪ Set.range g)).index
  have he : (I : ℝ) * Units.regulator (oMR K) = Units.regOfFamily (realRankFamily p K g) :=
    (eq_div_iff (Units.regulator_pos (oMR K)).ne').mp (signed_generator_index p K g)
  have hs : (Units.regOfFamily (realRankFamily p K g))^2 =
      ((n:ℝ) * Units.regulator (oMR K))^2 := by exact_mod_cast hsq
  rw [← he] at hs
  have hI : 0 ≤ (I : ℝ) * Units.regulator (oMR K) :=
    mul_nonneg (Nat.cast_nonneg _) (Units.regulator_pos _).le
  have hn : 0 ≤ (n : ℝ) * Units.regulator (oMR K) :=
    mul_nonneg (Nat.cast_nonneg _) (Units.regulator_pos _).le
  have heq : (I : ℝ) * Units.regulator (oMR K) = (n : ℝ) * Units.regulator (oMR K) :=
    (sq_eq_sq₀ hI hn).mp hs
  exact_mod_cast mul_right_cancel₀ (Units.regulator_pos (oMR K)).ne' heq

end OMA.RealIndex

namespace OMA.RealIndex

open KummerCriterion
variable (p : ℕ) [hp : Fact p.Prime]

def generatorResidue (a : Fin ((p-3)/2)) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime (a.val + 2) (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by have := a.isLt; omega))).symm

theorem generatorResidue_val (a : Fin ((p-3)/2)) :
    ((generatorResidue p a : (ZMod p)ˣ) : ZMod p) = ((a.val + 2 : ℕ) : ZMod p) :=
  ZMod.coe_unitOfCoprime _ _

private theorem half_unique {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (la : a ≤ (p-1)/2) (lb : b ≤ (p-1)/2)
    (eq : (a : ZMod p)^2 = (b : ZMod p)^2) : a = b := by
  have prime := hp.out.two_le
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
  · have H := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show a < p by omega),
      Nat.mod_eq_of_lt (show b < p by omega)] using H
  · have hz : ((a+b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < a+b) (by omega : a+b < p)
      ((ZMod.natCast_eq_zero_iff ..).mp hz)).elim

private def squareOnQuotient : CyclotomicEvenDelta p → ZMod p :=
  evenFunctionDescend (p := p) (fun u => (u : ZMod p)^2)
    (fun u => by simp)

private theorem generatorClass_ne_one (a : Fin ((p-3)/2)) :
    cyclotomicEvenDeltaQuotient p (generatorResidue p a) ≠ 1 := by
  intro eq
  have h := congrArg (squareOnQuotient p) eq
  change ((generatorResidue p a : (ZMod p)ˣ) : ZMod p)^2 = (1 : ZMod p)^2 at h
  rw [generatorResidue_val] at h
  have hau := a.isLt
  have h' := half_unique p (a := a.val+2) (b := 1) (by omega) (by decide)
    (by omega) (by omega) (by simpa only [Nat.cast_one] using h)
  omega

noncomputable def generatorClassEquiv (hp2 : p ≠ 2) :
    Fin ((p-3)/2) ≃ {t : CyclotomicEvenDelta p // t ≠ 1} := by
  classical
  let f (a : Fin ((p-3)/2)) : {t : CyclotomicEvenDelta p // t ≠ 1} :=
    ⟨cyclotomicEvenDeltaQuotient p (generatorResidue p a), generatorClass_ne_one p a⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro a b eq
    have h := congrArg (fun t => squareOnQuotient p t.val) eq
    change ((generatorResidue p a : (ZMod p)ˣ) : ZMod p)^2 =
      ((generatorResidue p b : (ZMod p)ˣ) : ZMod p)^2 at h
    simp only [generatorResidue_val] at h
    have ha := a.isLt
    have hb := b.isLt
    have e := half_unique p (by omega : 0 < a.val+2) (by omega : 0 < b.val+2)
      (by omega) (by omega) h
    exact Fin.ext (by omega)
  · have odd := hp.out.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := odd
    have hc := cyclotomicEvenDelta_card p (by have := hp.out.two_le; omega)
    rw [Fintype.card_fin, Fintype.card_subtype_compl]
    simpa using (show (p-3)/2 = Fintype.card (CyclotomicEvenDelta p) - 1 by rw [hc]; omega)

theorem generatorClassEquiv_apply (hp2 : p ≠ 2) (a : Fin ((p-3)/2)) :
    (generatorClassEquiv p hp2 a).val = cyclotomicEvenDeltaQuotient p (generatorResidue p a) := rfl

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField KummerCriterion NumberField.IsCMField
open scoped NumberField
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

private theorem placeIndex_exists (v : InfinitePlace (oMR K)) : ∃ a : (ZMod p)ˣ,
    ((equivInfinitePlace K).symm v).embedding (IsCyclotomicExtension.zeta p ℚ K) =
      ZMod.stdAddChar (a : ZMod p) := by
  let w := (equivInfinitePlace K).symm v
  have h := (IsCyclotomicExtension.zeta_spec p ℚ K).map_of_injective w.embedding.injective
  obtain ⟨a, _, hcop, he⟩ := (Complex.isPrimitiveRoot_iff _ p hp.out.ne_zero).mp h
  refine ⟨ZMod.unitOfCoprime a hcop, ?_⟩
  change w.embedding _ = _
  rw [← he, ZMod.coe_unitOfCoprime,
    show (a : ZMod p) = ((a : ℤ) : ZMod p) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  push_cast
  ring_nf

def placeIndex (v : InfinitePlace (oMR K)) : (ZMod p)ˣ := Classical.choose (placeIndex_exists p K v)

theorem placeIndex_spec (v : InfinitePlace (oMR K)) :
    ((equivInfinitePlace K).symm v).embedding (IsCyclotomicExtension.zeta p ℚ K) =
      ZMod.stdAddChar ((placeIndex p K v : (ZMod p)ˣ) : ZMod p) :=
  Classical.choose_spec (placeIndex_exists p K v)

omit [IsCMField K] in
private theorem embedding_ext_zeta {φ ψ : K →+* ℂ}
    (h : φ (IsCyclotomicExtension.zeta p ℚ K) = ψ (IsCyclotomicExtension.zeta p ℚ K)) : φ = ψ := by
  have eq : φ.toRatAlgHom = ψ.toRatAlgHom := by
    apply ((IsCyclotomicExtension.zeta_spec p ℚ K).powerBasis ℚ).algHom_ext
    simpa only [IsPrimitiveRoot.powerBasis_gen, RingHom.toRatAlgHom_apply] using h
  exact congrArg AlgHom.toRingHom eq

private theorem quotient_eq_cases {a b : CyclotomicUnitDelta p}
    (h : cyclotomicEvenDeltaQuotient p a = cyclotomicEvenDeltaQuotient p b) :
    b = a ∨ b = -a := by
  change QuotientGroup.mk a = (QuotientGroup.mk b : CyclotomicEvenDelta p) at h
  obtain ⟨n, hn⟩ := QuotientGroup.eq.mp h
  change (-1 : CyclotomicUnitDelta p)^n = a⁻¹*b at hn
  have hb : b = a * ((-1 : CyclotomicUnitDelta p)^n) := by rw [hn]; group
  have hsq : (-1 : CyclotomicUnitDelta p)^(2:ℕ) = 1 := by simp
  rw [zpow_eq_zpow_emod' n hsq] at hb
  rcases (show n % (2:ℤ) = 0 ∨ n % (2:ℤ) = 1 by omega) with he | he
  · exact Or.inl (by simpa [he] using hb)
  · exact Or.inr (by simpa [he] using hb)

def realPlaceEquivQuotient (hp2 : p ≠ 2) : InfinitePlace (oMR K) ≃ CyclotomicEvenDelta p :=
  Equiv.ofBijective (fun v ↦ cyclotomicEvenDeltaQuotient p (placeIndex p K v)) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro v v' h
      let w := (equivInfinitePlace K).symm v
      let w' := (equivInfinitePlace K).symm v'
      apply (equivInfinitePlace K).symm.injective
      change w = w'
      rcases quotient_eq_cases p h with hsame | hneg
      · have eq : w'.embedding = w.embedding := by
          apply embedding_ext_zeta p K
          rw [placeIndex_spec, placeIndex_spec, hsame]
        rw [← InfinitePlace.mk_embedding w, ← InfinitePlace.mk_embedding w', eq]
      · have eq : w'.embedding = ComplexEmbedding.conjugate w.embedding := by
          apply embedding_ext_zeta p K
          change w'.embedding _ = (starRingEnd ℂ) (w.embedding _)
          rw [placeIndex_spec, placeIndex_spec, hneg, Units.val_neg]
          exact AddChar.map_neg_eq_conj _ _
        rw [← InfinitePlace.mk_embedding w, ← InfinitePlace.mk_embedding w', eq, InfinitePlace.mk_conjugate_eq]
    · have hc := IsCMField.units_rank_eq_units_rank (K := K)
      rw [KummerCriterion.xp (p := p) (K := K), Units.rank] at hc
      have hpos : 0 < Fintype.card (InfinitePlace (oMR K)) := Fintype.card_pos
      have hgt : 2 < p := by have := hp.out.two_le; omega
      change Fintype.card (InfinitePlace (oMR K)) - 1 = (p-3)/2 at hc
      have hq := cyclotomicEvenDelta_card (p := p) hgt
      rw [← Nat.card_eq_fintype_card] at hq
      calc
        _ = (p-1)/2 := by omega
        _ = Nat.card (CyclotomicEvenDelta p) := hq.symm
        _ = _ := Nat.card_eq_fintype_card)

end
end OMA.RealIndex

namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField ComplexConjugate
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

theorem real_generator_log_entry (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ)
    (hg : normGeneratorImages p K g) (a : Fin ((p-3)/2)) (v : InfinitePlace (oMR K))
    (t : (ZMod p)ˣ)
    (ht : ((equivInfinitePlace K).symm v).embedding (IsCyclotomicExtension.zeta p ℚ K) =
      ZMod.stdAddChar (t : ZMod p)) :
    Real.log (v (g a : oMR K)) =
      2 * Real.log ‖(1 : ℂ) - ZMod.stdAddChar ((t : ZMod p) * ((a.val+2 : ℕ) : ZMod p))‖ -
      2 * Real.log ‖(1 : ℂ) - ZMod.stdAddChar (t : ZMod p)‖ := by
  let w := (equivInfinitePlace K).symm v
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  let u := w.embedding ζ
  let k := a.val + 2
  let F := ∑ j ∈ Finset.range k, u ^ j
  have hprim : IsPrimitiveRoot u p :=
    (IsCyclotomicExtension.zeta_spec p ℚ K).map_of_injective w.embedding.injective
  have hnorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one hp.out.ne_zero
  have hval : v (g a : oMR K) = ‖F‖ ^ 2 := by
    rw [← equivInfinitePlace_symm_apply K v (g a : oMR K)]
    change w (algebraMap (𝓞 (oMR K)) K (g a : 𝓞 _)) = _
    rw [hg a, ← InfinitePlace.norm_embedding_eq]
    simp only [map_mul, map_sum, map_pow, map_inv₀]
    change ‖F * (∑ j ∈ Finset.range k, u⁻¹ ^ j)‖ = _
    rw [Complex.inv_eq_conj hnorm]
    simp only [← map_pow, ← map_sum]
    change ‖F * conj F‖ = _
    rw [norm_mul, Complex.norm_conj, pow_two]
  have hne : u - 1 ≠ 0 := hprim.sub_one_ne_zero (by have := hp.out.two_le; omega)
  have hF : F ≠ 0 := by
    intro h
    have hv : 0 < v (g a : oMR K) := InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)
    rw [hval, h] at hv
    simp at hv
  have hlog : Real.log ‖F‖ = Real.log ‖1 - u ^ k‖ - Real.log ‖1-u‖ := by
    have hm := congrArg norm (geom_sum_mul u k)
    change ‖F * (u-1)‖ = ‖u^k-1‖ at hm
    rw [norm_mul] at hm
    have he := congrArg Real.log hm
    rw [Real.log_mul (norm_ne_zero_iff.mpr hF) (norm_ne_zero_iff.mpr hne),
      norm_sub_rev (u^k) 1, norm_sub_rev u 1] at he
    linarith
  have hup : u^k = ZMod.stdAddChar (N := p) ((t : ZMod p) * k) := by
    change (w.embedding ζ)^k = _
    rw [ht, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hval, Real.log_pow, hlog, hup]
  change _ * (_ - Real.log ‖1 - w.embedding ζ‖) = _
  rw [ht]
  dsimp only [k]
  ring

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField KummerCriterion
open scoped NumberField
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

/-- Sine-log differences for the actual generators and every real place of the maximal real subfield. -/
theorem real_generator_quotient_entries (hp2 : p ≠ 2)
    (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ) (hg : normGeneratorImages p K g)
    (a : Fin ((p-3)/2)) (v : InfinitePlace (oMR K)) :
    (v.mult : ℂ) * (Real.log (v (g a : oMR K)) : ℂ) =
      2 * convolutionLogNormDescended p (realPlaceEquivQuotient p K hp2 v *
        cyclotomicEvenDeltaQuotient p (generatorResidue p a)) -
      2 * convolutionLogNormDescended p (realPlaceEquivQuotient p K hp2 v) := by
  let t := placeIndex p K v
  change _ = 2 * convolutionLogNormDescended p
      (cyclotomicEvenDeltaQuotient p t * cyclotomicEvenDeltaQuotient p (generatorResidue p a)) -
    2 * convolutionLogNormDescended p (cyclotomicEvenDeltaQuotient p t)
  rw [← map_mul, (IsTotallyReal.isReal v).mult_eq_one, Nat.cast_one, one_mul]
  change _ = 2 * ((Real.log ‖(1:ℂ) - ZMod.stdAddChar
      (((t * generatorResidue p a : (ZMod p)ˣ) : ZMod p))‖ : ℝ) : ℂ) -
    2 * ((Real.log ‖(1:ℂ) - ZMod.stdAddChar (t : ZMod p)‖ : ℝ) : ℂ)
  rw [Units.val_mul, generatorResidue_val]
  exact_mod_cast real_generator_log_entry p K g hg a v t (placeIndex_spec p K v)

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion KummerCriterion.CyclotomicUnits Matrix
open scoped NumberField BigOperators
open Classical

theorem squared_regulator_of_place_entries (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
    (hp2 : p ≠ 2) (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ)
    (e : InfinitePlace (oMR K) ≃ CyclotomicEvenDelta p)
    (hentry : ∀ (a : Fin ((p-3)/2)) (v : InfinitePlace (oMR K)),
      (v.mult : ℂ) * (Real.log (v (g a : oMR K)) : ℂ) =
        2 * convolutionLogNormDescended p (e v * cyclotomicEvenDeltaQuotient p (generatorResidue p a)) -
          2 * convolutionLogNormDescended p (e v)) :
    (Units.regOfFamily (realRankFamily p K g) : ℂ)^2 =
      (∏ χ ∈ qi p, u4 p χ)^2 := by
  let w := e.symm 1
  let c : {v : InfinitePlace (oMR K) // v ≠ w} ≃ Nonidentity (CyclotomicEvenDelta p) :=
    e.subtypeEquiv (fun _ => not_congr e.eq_symm_apply)
  let hr : Units.rank (oMR K) = (p-3)/2 :=
    (IsCMField.units_rank_eq_units_rank (K := K)).trans (KummerCriterion.xp (p := p) (K := K))
  let r := generatorClassEquiv p hp2
  let toRank := c.trans (r.symm.trans (finCongr hr.symm))
  let A : Matrix {v : InfinitePlace (oMR K) // v ≠ w} {v : InfinitePlace (oMR K) // v ≠ w} ℝ :=
    Matrix.of fun i v => (v.val.mult : ℝ) *
      Real.log (v.val (realRankFamily p K g (toRank i) : oMR K))
  let D := deletedConvolutionMulMatrixAtReindexed (1 : CyclotomicEvenDelta p)
    (fun x => 2 * convolutionLogNormDescended p x)
  have hA : Complex.ofRealHom.mapMatrix A = D.transpose.submatrix c c := by
    ext i v
    have hg : realRankFamily p K g (toRank i) = g (r.symm (c i)) := by
      simp [realRankFamily, toRank]
    change ((v.val.mult : ℝ) * Real.log (v.val (realRankFamily p K g (toRank i) : oMR K)) : ℝ) =
      (2 * convolutionLogNormDescended p (1 * (c v).val * (c i).val) -
      2 * convolutionLogNormDescended p (1 * (c v).val)) 
    rw [hg]
    push_cast
    have hi : cyclotomicEvenDeltaQuotient p (generatorResidue p (r.symm (c i))) = (c i).val := by
      rw [← generatorClassEquiv_apply p hp2]
      exact congrArg Subtype.val (r.apply_symm_apply (c i))
    have hv : (c v).val = e v.val := rfl
    simpa only [hi, one_mul, hv] using hentry (r.symm (c i)) v.val
  have hreg : Units.regOfFamily (realRankFamily p K g) = |A.det| :=
    Units.regOfFamily_eq_det _ w toRank
  have hdet : (A.det : ℂ) = D.det := by
    change Complex.ofRealHom A.det = D.det
    rw [Complex.ofRealHom.map_det, hA, det_submatrix_equiv_self, det_transpose]
  calc
    _ = (A.det : ℂ)^2 := by rw [hreg, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    _ = D.det^2 := by rw [hdet]
    _ = _ := real_deleted_det_sq_eq_log_product p (by have := hp.out.two_le; omega) 1

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField BigOperators

theorem sinnott_of_regulator_log_product
    (hdet : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
        (g : Fin ((p-3)/2) → (𝓞 (oMR K))ˣ), normGeneratorImages p K g →
          (Units.regOfFamily (realRankFamily p K g) : ℂ)^2 =
            (∏ χ ∈ qi p, u4 p χ)^2) :
    OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.H1 := by
  intro p hp hp2 K L inst z m
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K
    ⟨p,rfl, by have := hp.out.two_le; omega⟩
  obtain ⟨g,hg⟩ := exists_norm_generators p K
  refine ⟨g,hg,?_⟩
  apply norm_generator_index_of_square p K g
  have hs := (hdet p hp2 K g hg).trans (real_class_regulator_sq_eq_log_product p K hp2).symm
  simpa [Nat.cast_mul, Nat.cast_pow, hPlus, classNumber, L, oMR, m] using hs

end OMA.RealIndex

theorem OMA.RealIndex.sinnott : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.H1 := by
  apply OMA.RealIndex.sinnott_of_regulator_log_product
  intro p hp hp2 K fld nf cycl cm g hg
  exact OMA.RealIndex.squared_regulator_of_place_entries p K hp2 g
    (OMA.RealIndex.realPlaceEquivQuotient p K hp2) (OMA.RealIndex.real_generator_quotient_entries p K hp2 g hg)

open NumberField
open scoped NumberField BigOperators
namespace OMA.KummerPort

-- 将节点 1 的系数补为其余系数之和的相反数，再使用普通的范德蒙德矩阵。
theorem exponents_zero_of_nonzero_rows {F : Type*} [Field F] {r : ℕ}
    (node : Fin (r + 1) → F) (inj : Function.Injective node) (first : node 0 = 1)
    (row e : Fin r → F) (nonzero : ∀ i, row i ≠ 0)
    (relations : ∀ i : Fin r, row i *
      (∑ j : Fin r, e j * (node j.succ ^ (i.val + 1) - 1)) = 0) :
    e = 0 := by
  let weights : Fin (r + 1) → F := Fin.cons (-(∑ j, e j)) e
  have moments : ∀ i : Fin (r + 1),
      (∑ j, weights j * node j ^ i.val) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [weights, Fin.sum_univ_succ]
    · have hz := (mul_eq_zero.mp (relations k)).resolve_left (nonzero k)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_eq_zero] at hz
      simp [weights, Fin.sum_univ_succ, first, hz]
  have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj moments
  funext j
  exact congrFun zero j.succ

-- 1², 2², …, ((p-1)/2)² 在素域中互异。
theorem half_square_nodes_injective (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective (fun i : Fin ((p - 1) / 2) =>
      ((i.val + 1 : ℕ) : ZMod p) ^ 2) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp2 := hp.out.two_le
  have small (a b : ℕ) (ha : a < p) (hb : b < p)
      (eq : (a : ZMod p) = (b : ZMod p)) : a = b := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg ZMod.val eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with heq | hneg
  · apply Fin.ext
    have := small _ _ (by omega) (by omega) heq
    omega
  · have hz : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hneg, neg_add_cancel]
    have := small _ 0 (by omega) (by omega) (hz.trans (Nat.cast_zero.symm))
    omega

end OMA.KummerPort
section
namespace OMA.CyclotomicResidue

open Polynomial
open scoped NumberField

variable (p : ℕ) [hp : Fact p.Prime]

theorem cyclotomic_mod_prime :
    cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
  apply mul_right_cancel₀ (show (X - 1 : (ZMod p)[X]) ≠ 0 from X_sub_C_ne_zero 1)
  have hpos := hp.out.pos
  rw [cyclotomic_prime_mul_X_sub_one, ← pow_succ, show p - 1 + 1 = p by omega,
    sub_pow_char, one_pow]

abbrev Residue := AdjoinRoot ((X : (ZMod p)[X]) ^ (p - 1))

noncomputable def epsilon : Residue p := AdjoinRoot.root _

theorem epsilon_nilpotent : epsilon p ^ (p - 1) = 0 := by
  simpa only [epsilon, ← AdjoinRoot.mk_X, ← map_pow] using
    (AdjoinRoot.mk_self (f := (X : (ZMod p)[X]) ^ (p - 1)))

theorem eval_at_one_add :
    aeval (1 + epsilon p) (cyclotomic p ℤ) = 0 := by
  rw [← aeval_map_algebraMap (A := ZMod p), map_cyclotomic, cyclotomic_mod_prime]
  simpa using epsilon_nilpotent p

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {ζ : K} (prim : IsPrimitiveRoot ζ p)

noncomputable def integerResidueMap : 𝓞 K →ₐ[ℤ] Residue p :=
  prim.integralPowerBasis.lift (1 + epsilon p) (by
    rw [prim.integralPowerBasis_gen, ← NumberField.RingOfIntegers.minpoly_coe]
    change aeval (1 + epsilon p) (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly prim hp.out.pos]
    exact eval_at_one_add p)

theorem integerResidueMap_generator :
    integerResidueMap p prim prim.toInteger = 1 + epsilon p := by
  unfold integerResidueMap
  conv_lhs => arg 2; rw [← prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ _

end OMA.CyclotomicResidue
end

section
open Polynomial
open scoped Polynomial

namespace OMA.KummerReflection

-- 同余以多项式整除表述。取导将截断的次数降低一，而 p 次幂的导数为零。
theorem derivative_dvd_of_pow_congruence {p : ℕ} [Fact p.Prime]
    (f g : (ZMod p)[X]) {n : ℕ} (h : X ^ (n+1) ∣ f - g ^ p) :
    X ^ n ∣ derivative f := by
  have hd : derivative (g ^ p) = 0 := by simp [derivative_pow]
  have heq : derivative f = derivative (f - g ^ p) := by simp [hd]
  rw [heq, X_pow_dvd_iff]
  intro k hk
  rw [coeff_derivative, X_pow_dvd_iff.mp h (k+1) (by omega), zero_mul]

-- 先清除有限和中的各个分母。这条恒等式也允许某个指数为零。
theorem cleared_log_derivative {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (F : ι → R[X]) (e : ι → ℕ) :
    derivative (∏ i ∈ s, F i ^ e i) * (∏ i ∈ s, F i) =
      (∏ i ∈ s, F i ^ e i) *
        ∑ i ∈ s, C (e i : R) * derivative (F i) * ∏ j ∈ s.erase i, F j := by
  rw [derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s F hi, ← Finset.mul_prod_erase s (fun j => F j ^ e j) hi]
  cases he : e i with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

theorem truncated_log_derivative {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → (ZMod p)[X]) (e : ι → ℕ) (g : (ZMod p)[X])
    (unit : ∀ i ∈ s, (F i).coeff 0 ≠ 0)
    (congrPower : X ^ (p-1) ∣ (∏ i ∈ s, F i ^ e i) - g ^ p) :
    X ^ (p-2) ∣ ∑ i ∈ s, C (e i : ZMod p) * derivative (F i) * ∏ j ∈ s.erase i, F j := by
  have hdeg : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := derivative_dvd_of_pow_congruence _ g ((hdeg ▸ congrPower) : X ^ (p-2+1) ∣ _)
  have hm := dvd_mul_of_dvd_left hd (∏ i ∈ s, F i)
  rw [cleared_log_derivative] at hm
  have hcop : IsCoprime (X : (ZMod p)[X]) (∏ i ∈ s, F i ^ e i) := by
    apply IsCoprime.prod_right
    intro i hi
    exact ((prime_X.coprime_iff_not_dvd).mpr (fun h => unit i hi (X_dvd_iff.mp h))).pow_right
  exact hcop.pow_left.dvd_of_dvd_mul_left hm

-- 分圆单位 (ζ^a-1)/(ζ-1) 在 ζ=1+X 的局部坐标中的整系数多项式表示。
noncomputable def cyclotomicUnitPolynomial (p a : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range a, (1 + X) ^ j

theorem cyclotomicUnitPolynomial_coeff_zero (p a : ℕ) :
    (cyclotomicUnitPolynomial p a).coeff 0 = (a : ZMod p) := by
  rw [coeff_zero_eq_eval_zero]
  simp [cyclotomicUnitPolynomial, Polynomial.eval_finsetSum]

end OMA.KummerReflection
end

section
namespace OMA.CyclotomicLog

open PowerSeries

variable {F : Type*} [Field F]

theorem substitution_preserves_order {N : ℕ} {D : Polynomial F} (t : PowerSeries F)
    (ht : constantCoeff t = 0) (hD : Polynomial.X ^ N ∣ D) :
    (X : PowerSeries F) ^ N ∣ Polynomial.aeval t D := by
  have ht' := pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) N
  obtain ⟨q, rfl⟩ := hD
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact ht'.trans (dvd_mul_right ..)

theorem derivative_aeval_series (t : PowerSeries F) (P : Polynomial F) :
    (@PowerSeries.derivative _ _) (Polynomial.aeval t P) =
      Polynomial.aeval t (Polynomial.derivative P) * (@PowerSeries.derivative _ _) t := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    set Q := Polynomial.C a * Polynomial.X ^ n
    change (@PowerSeries.derivative _ _) (Polynomial.aeval t Q) = _ at ih
    simp only [map_mul (Polynomial.aeval t), Derivation.leibniz, Polynomial.derivative_mul,
      map_add, Polynomial.aeval_X, Polynomial.derivative_X, mul_one, ih, smul_eq_mul]
    ring

theorem order_cleared_log_after_substitution {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Polynomial F) (e : ι → F) (t : PowerSeries F)
    (ht : constantCoeff t = 0) {N : ℕ}
    (units : ∀ i ∈ s, constantCoeff (Polynomial.aeval t (P i)) ≠ 0)
    (hD : Polynomial.X ^ N ∣
      ∑ i ∈ s, Polynomial.C (e i) * Polynomial.derivative (P i) *
        ∏ j ∈ s.erase i, P j) :
    (X : PowerSeries F) ^ (N+1) ∣
      ∑ i ∈ s, C (e i) * (X * (@PowerSeries.derivative _ _) (Polynomial.aeval t (P i)) *
        (Polynomial.aeval t (P i))⁻¹) := by
  let f := fun i => Polynomial.aeval t (P i)
  have hU : IsUnit (∏ i ∈ s, f i) :=
    IsUnit.prod_iff.mpr fun i hi => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (units i hi))
  apply hU.dvd_mul_right.mp
  have hd := substitution_preserves_order t ht hD
  simp only [map_sum, map_mul, map_prod, Polynomial.aeval_C, PowerSeries.algebraMap_apply] at hd
  have hg := dvd_mul_of_dvd_left hd ((@PowerSeries.derivative _ _) t)
  have hx := mul_dvd_mul_left X hg
  rw [← pow_succ'] at hx
  convert hx using 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s f hi, derivative_aeval_series]
  have hcancel := PowerSeries.inv_mul_cancel _ (units i hi)
  dsimp only [f] at *
  linear_combination (C (e i) * X * Polynomial.aeval t (Polynomial.derivative (P i)) *
    (@PowerSeries.derivative _ _) t * (∏ j ∈ s.erase i, Polynomial.aeval t (P j))) * hcancel

theorem coeff_sum_log_after_substitution {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Polynomial F) (e : ι → F) (t : PowerSeries F)
    (ht : constantCoeff t = 0) {N : ℕ}
    (units : ∀ i ∈ s, constantCoeff (Polynomial.aeval t (P i)) ≠ 0)
    (hD : Polynomial.X ^ N ∣
      ∑ i ∈ s, Polynomial.C (e i) * Polynomial.derivative (P i) *
        ∏ j ∈ s.erase i, P j) {n : ℕ} (hn : n ≤ N) :
    (∑ i ∈ s, e i * coeff n (X * (@PowerSeries.derivative _ _) (Polynomial.aeval t (P i)) *
      (Polynomial.aeval t (P i))⁻¹)) = 0 := by
  have h := X_pow_dvd_iff.mp (order_cleared_log_after_substitution s P e t ht units hD)
    n (Nat.lt_succ_of_le hn)
  simpa only [map_sum, coeff_C_mul] using h

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open PowerSeries

noncomputable def geometricExp (a : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range a, exp ℚ ^ i

theorem bernoulli_log_derivative (a : ℕ) :
    (rescale (a : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ) * geometricExp a =
      X * (@PowerSeries.derivative _ _) (geometricExp a) := by
  let E := exp ℚ
  let B := bernoulli'PowerSeries ℚ
  let S := geometricExp a
  have hgeom : S * (E - 1) = E ^ a - 1 := geom_sum_mul E a
  have hb : B * (E - 1) = X * E := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have hres : rescale (a : ℚ) B * (E ^ a - 1) = (a : ℚ⟦X⟧) * X * E ^ a := by
    have eq := congrArg (rescale (a : ℚ)) hb
    simpa only [map_mul, map_sub, map_one, rescale_X, ← exp_pow_eq_rescale_exp, map_natCast,
      E] using eq
  have dE : (@PowerSeries.derivative _ _) E = E := derivative_exp ℚ
  have dpow : (@PowerSeries.derivative _ _) (E ^ a) = (a : ℚ⟦X⟧) * E ^ a := by
    rw [derivative_pow, dE]
    cases a <;> simp [pow_succ, mul_assoc]
  have dh := congrArg (fun f : ℚ⟦X⟧ => (@PowerSeries.derivative _ _) f) hgeom
  simp only [Derivation.leibniz, map_sub, derivative_one, sub_zero, dE, dpow,
    smul_eq_mul] at dh
  have nonzero : E - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (coeff (R := ℚ) 1) (sub_eq_zero.mp h)
    simp [E, coeff_exp] at h1
  change (rescale (a : ℚ) B - B) * S = X * (@PowerSeries.derivative _ _) S
  apply mul_right_cancel₀ nonzero
  linear_combination (rescale (a : ℚ) B) * hgeom + hres - S * hb - X * dh

variable {p : ℕ} [hp : Fact p.Prime]

theorem factorial_unit_below {n : ℕ} (hn : n < p) :
    IsUnit (n.factorial : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hp.out.coprime_factorial_of_lt hn

noncomputable def integralExp (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  mk fun n => if h : n < p then ((factorial_unit_below h).unit⁻¹ : (ℤ_[p])ˣ).val else 0

theorem factorial_times_coeff_integralExp {n : ℕ} (hn : n < p) :
    (n.factorial : ℤ_[p]) * coeff n (integralExp p) = 1 := by
  simp only [integralExp, coeff_mk, dif_pos hn]
  change ((factorial_unit_below hn).unit : ℤ_[p]) *
    (((factorial_unit_below hn).unit⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) = 1
  simp

theorem coeff_integralExp_cast {n : ℕ} (hn : n < p) :
    ((coeff n (integralExp p) : ℤ_[p]) : ℚ_[p]) = coeff n (exp ℚ_[p]) := by
  have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) (factorial_times_coeff_integralExp hn)
  rw [map_mul, map_natCast, map_one] at h
  simpa [coeff_exp, one_div] using (eq_inv_of_mul_eq_one_right h)

theorem coeff_integralExp_reduced {n : ℕ} (hn : n < p) :
    coeff n (map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)) =
      (n.factorial : ZMod p)⁻¹ := by
  have h := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (factorial_times_coeff_integralExp hn)
  rw [map_mul, map_natCast, map_one] at h
  simpa using (eq_inv_of_mul_eq_one_right h)

theorem map_formal_derivative {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (g : PowerSeries R) :
    map f ((@PowerSeries.derivative _ _) g) = (@PowerSeries.derivative _ _) (map f g) := by
  ext n
  simp [coeff_derivative]

theorem reduce_truncated_log_relation (b s : PowerSeries ℤ_[p]) (N : ℕ)
    (h : (b * s).trunc N = (X * (@PowerSeries.derivative _ _) s).trunc N) :
    ((map PadicInt.toZMod b) * (map PadicInt.toZMod s)).trunc N =
      (X * (@PowerSeries.derivative _ _) (map PadicInt.toZMod s : PowerSeries (ZMod p))).trunc N := by
  have eq := congrArg (Polynomial.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) h
  simpa only [← trunc_map, map_mul, map_X, map_formal_derivative] using eq

theorem trunc_euler_derivative {R : Type*} [CommRing R] (g : PowerSeries R) (N : ℕ) :
    (X * (@PowerSeries.derivative _ _) g).trunc N = Polynomial.X * (g.trunc N).derivative := by
  ext n
  cases n with
  | zero => simp [coeff_trunc]
  | succ n =>
    simp [coeff_trunc, coeff_derivative, Polynomial.coeff_derivative]

-- 在同一截断精度内比较两个整系数提升，利用嵌入到 ℚ_p 的单射性下降等式。
theorem reduce_truncated_log_of_lifts (b s : PowerSeries ℤ_[p]) (B S : PowerSeries ℚ)
    (N : ℕ) (identity : B * S = X * (@PowerSeries.derivative _ _) S)
    (hb : (map (algebraMap ℤ_[p] ℚ_[p]) b).trunc N =
      (map (algebraMap ℚ ℚ_[p]) B).trunc N)
    (hs : (map (algebraMap ℤ_[p] ℚ_[p]) s).trunc N =
      (map (algebraMap ℚ ℚ_[p]) S).trunc N) :
    (map PadicInt.toZMod b * map PadicInt.toZMod s).trunc N =
      (X * (@PowerSeries.derivative _ _) (map PadicInt.toZMod s : PowerSeries (ZMod p))).trunc N := by
  apply reduce_truncated_log_relation
  apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.coe_injective
  simp only [← trunc_map, map_mul, map_X, map_formal_derivative]
  rw [← trunc_trunc_mul_trunc, hb, hs, trunc_trunc_mul_trunc,
    ← map_mul, identity, map_mul, map_X, map_formal_derivative, trunc_euler_derivative,
    trunc_euler_derivative, hs]

noncomputable def integralGeometricExp (p a : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  ∑ i ∈ Finset.range a, (integralExp p) ^ i

theorem trunc_geometric_lift (a N : ℕ) (hN : N ≤ p) :
    (map (algebraMap ℤ_[p] ℚ_[p]) (integralGeometricExp p a)).trunc N =
      (map (algebraMap ℚ ℚ_[p]) (geometricExp a)).trunc N := by
  have hx : (map (algebraMap ℤ_[p] ℚ_[p]) (integralExp p)).trunc N =
      (exp ℚ_[p]).trunc N := by
    ext n
    simp only [coeff_trunc]
    split_ifs with hn
    · exact coeff_integralExp_cast (p := p) (lt_of_lt_of_le hn hN)
    · rfl
  simp only [integralGeometricExp, geometricExp, map_sum, map_pow, map_exp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← trunc_trunc_pow, hx, trunc_trunc_pow]

theorem reduced_geometric_log_coeff {a n N : ℕ} (ha : 0 < a) (hap : a < p)
    (hn : n < N) (hN : N ≤ p) (β : PowerSeries ℤ_[p])
    (hlift : ∀ j < N, ((coeff j β : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p])) :
    let S := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralGeometricExp p a)
    coeff n (X * (@PowerSeries.derivative _ _) S * S⁻¹) =
      ((a : ZMod p) ^ n - 1) * PadicInt.toZMod (coeff n β) := by
  let b := rescale (a : ℤ_[p]) β - β
  let s := integralGeometricExp p a
  let S := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) s
  let B := rescale (a : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ
  have hb : (map (algebraMap ℤ_[p] ℚ_[p]) b).trunc N =
      (map (algebraMap ℚ ℚ_[p]) B).trunc N := by
    ext j
    simp only [coeff_trunc]
    split_ifs with hj
    · simp [b, B, coeff_rescale, bernoulli'PowerSeries]
      rw [hlift j hj]
      push_cast
      rfl
    · rfl
  have h := reduce_truncated_log_of_lifts b s B (geometricExp a) N
    (bernoulli_log_derivative a) hb (trunc_geometric_lift a N hN)
  change (map PadicInt.toZMod b * S).trunc N = (X * (@PowerSeries.derivative _ _) S).trunc N at h
  have hc : constantCoeff S ≠ 0 := by
    have hzero : coeff 0 (integralExp p) = 1 := by
      simpa using factorial_times_coeff_integralExp (p := p) (n := 0) hp.out.pos
    rw [coeff_zero_eq_constantCoeff_apply] at hzero
    have hm : constantCoeff (map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hzero, map_one]
    simp [S, s, integralGeometricExp, hm,
      ZMod.natCast_eq_zero_iff, Nat.not_dvd_of_pos_of_lt ha hap]
  have hh : (X * (@PowerSeries.derivative _ _) S * S⁻¹).trunc N = (map PadicInt.toZMod b).trunc N := by
    rw [← trunc_trunc_mul, ← h, trunc_trunc_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hc,
      mul_one]
  have eq := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) hh
  simpa [coeff_trunc, hn, b, S, s, coeff_rescale, sub_mul] using eq

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_bernoulli'_lift (hp2 : p ≠ 2) {j : ℕ} (hj : j < p - 1) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = (bernoulli' j : ℚ_[p]) := by
  obtain ⟨z, hz⟩ := KummerCriterion.u1 hp2 j hj
  by_cases h : j = 1
  · subst j
    refine ⟨-z, ?_⟩
    rw [PadicInt.coe_neg, ← hz]
    norm_num
  · exact ⟨z, hz.symm.trans (congrArg (fun q : ℚ => (q : ℚ_[p]))
        (bernoulli_eq_bernoulli'_of_ne_one h))⟩

noncomputable def integralBernoulli (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries ℤ_[p] :=
  mk fun j => if hj : j < p - 1 then
    (exists_bernoulli'_lift hp2 hj).choose * coeff j (integralExp p) else 0

theorem coeff_integralBernoulli_cast (hp2 : p ≠ 2) {j : ℕ} (hj : j < p - 1) :
    ((coeff j (integralBernoulli p hp2) : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p]) := by
  simp only [integralBernoulli, coeff_mk, dif_pos hj, PadicInt.coe_mul,
    (exists_bernoulli'_lift hp2 hj).choose_spec,
    coeff_integralExp_cast (p := p) (show j < p by omega), coeff_exp,
    div_eq_mul_inv, one_mul]
  exact (Rat.cast_mul ..).symm

theorem coeff_integralBernoulli_reduced_ne_zero (hp2 : p ≠ 2) {j : ℕ}
    (hj : j < p - 1) (hnum : ¬ (p : ℤ) ∣ (bernoulli' j).num) :
    PadicInt.toZMod (coeff j (integralBernoulli p hp2)) ≠ 0 := by
  let b := coeff j (integralBernoulli p hp2)
  let q := bernoulli' j
  have clearQ : q / (j.factorial : ℚ) * j.factorial * q.den = q.num := by
    rw [div_mul_cancel₀ _ (by positivity)]
    simp
  have clear : b * (j.factorial : ℤ_[p]) * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast, b,
      coeff_integralBernoulli_cast hp2 hj]
    exact_mod_cast clearQ
  have red := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) clear
  simp only [map_mul, map_natCast, map_intCast] at red
  intro hz
  change PadicInt.toZMod b = 0 at hz
  rw [hz, zero_mul, zero_mul] at red
  exact hnum ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp red.symm)

end OMA.CyclotomicLog
end

section
namespace OMA.KummerPort

-- 指数只取 2,…,(p−1)/2。第一个节点 1 用于消去每行的常数项。

end OMA.KummerPort
end

section
namespace OMA.CyclotomicLog

open PowerSeries OMA.KummerReflection OMA.CyclotomicResidue
open scoped NumberField

theorem coeff_exp_log_vanishes {p n : ℕ} [hp : Fact p.Prime]
    (hn : 2 ≤ n) (hnp : n < p - 1) :
    let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
    coeff n (X * (@PowerSeries.derivative _ _) E * E⁻¹) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  have hc : ∀ j < p, coeff j E = (j.factorial : ZMod p)⁻¹ :=
    fun _ hj => coeff_integralExp_reduced hj
  have hE : constantCoeff E ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc 0 hp.out.pos]
    simp
  have hd : (X : PowerSeries (ZMod p)) ^ (p - 2) ∣ (@PowerSeries.derivative _ _) E - E := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hp2 := hp.out.two_le
    have hsucc : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [map_sub, coeff_derivative, hc (j+1) (by omega), hc j (by omega),
      Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, sub_eq_zero]
    push_cast at hsucc ⊢
    field_simp
  have hm := mul_dvd_mul_left X (dvd_mul_of_dvd_left hd E⁻¹)
  have h2 := hp.out.two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega] at hm
  have hsub : X * (((@PowerSeries.derivative _ _) E - E) * E⁻¹) = X * (@PowerSeries.derivative _ _) E * E⁻¹ - X := by
    rw [sub_mul, PowerSeries.mul_inv_cancel _ hE, mul_sub, mul_one, mul_assoc]
  rw [hsub] at hm
  have eq := X_pow_dvd_iff.mp hm n hnp
  simpa only [map_sub, coeff_X, if_neg (show n ≠ 1 by omega), sub_zero] using eq

theorem twisted_global_unit_moments {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (s : Finset ℕ) (e : ℕ → ℕ) (m : ℕ) (u : 𝓞 K)
    (indices : ∀ i ∈ s, 0 < i ∧ i < p)
    (global : prim.toInteger ^ m *
      (∏ i ∈ s, (∑ j ∈ Finset.range i, prim.toInteger ^ j) ^ e i) = u ^ p)
    {n : ℕ} (hn : 2 ≤ n) (hnp : n < p - 1) :
    let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
    ∑ i ∈ s, (e i : ZMod p) * coeff n
      (X * (@PowerSeries.derivative _ _) (∑ j ∈ Finset.range i, E ^ j) * (∑ j ∈ Finset.range i, E ^ j)⁻¹) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  have hE : constantCoeff E = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [E] using (coeff_integralExp_reduced (p := p) (n := 0) hp.out.pos)
  let P : Option ℕ → Polynomial (ZMod p) :=
    fun i => i.elim (1 + Polynomial.X) (cyclotomicUnitPolynomial p)
  let expn : Option ℕ → ℕ := fun i => i.elim m e
  let t := E - 1
  have ev0 : Polynomial.aeval t (P none) = E := by simp [P, t]
  have ev (i : ℕ) : Polynomial.aeval t (P (some i)) = ∑ j ∈ Finset.range i, E ^ j := by
    simp [P, t, cyclotomicUnitPolynomial, map_sum]
  have units : ∀ i ∈ s.insertNone, (P i).coeff 0 ≠ 0 := by
    rw [Finset.forall_mem_insertNone]
    refine ⟨by simp [P], ?_⟩
    intro i hi
    simpa [P, cyclotomicUnitPolynomial_coeff_zero, ZMod.natCast_eq_zero_iff] using
      (Nat.not_dvd_of_pos_of_lt (indices i hi).1 (indices i hi).2)
  let M := (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)
  obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective (g := M) (integerResidueMap p prim u)
  have hd := truncated_log_derivative s.insertNone P expn g units (by
    apply (AdjoinRoot.mk_eq_zero (f := M)).mp
    rw [Finset.prod_insertNone, map_sub, sub_eq_zero, map_mul, map_prod, map_pow, map_pow, hg]
    simpa only [P, expn, Option.elim_none, Option.elim_some, map_mul, map_prod, map_pow,
      map_sum, integerResidueMap_generator, cyclotomicUnitPolynomial, map_add, map_one,
      AdjoinRoot.mk_X, epsilon] using congrArg (integerResidueMap p prim) global)
  have hu : ∀ i ∈ s.insertNone, constantCoeff (Polynomial.aeval t (P i)) ≠ 0 := by
    rw [Finset.forall_mem_insertNone]
    refine ⟨by simp [ev0,hE], ?_⟩
    intro i hi
    rw [ev]
    simpa [hE, map_sum, ZMod.natCast_eq_zero_iff] using
      (Nat.not_dvd_of_pos_of_lt (indices i hi).1 (indices i hi).2)
  have hc := coeff_sum_log_after_substitution s.insertNone P (fun i => (expn i : ZMod p)) t
    (by simp [t,hE]) hu hd (show n ≤ p - 2 by omega)
  rw [Finset.sum_insertNone] at hc
  simpa only [ev0, ev, expn, Option.elim_none, Option.elim_some,
    coeff_exp_log_vanishes hn hnp, mul_zero, zero_add, E] using hc

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog
open PowerSeries
open scoped NumberField

theorem twisted_global_bernoulli_moments {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (s : Finset ℕ) (e : ℕ → ℕ) (twist : ℕ) (u : 𝓞 K)
    (indices : ∀ i ∈ s, 0 < i ∧ i < p)
    (global : prim.toInteger ^ twist * (∏ i ∈ s, (∑ j ∈ Finset.range i, prim.toInteger ^ j) ^ e i) = u ^ p)
    (β : PowerSeries ℤ_[p])
    (hlift : ∀ j < p - 1, ((coeff j β : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p])) {n : ℕ} (hlo : 2 ≤ n) (hn : n < p - 1) :
    ∑ i ∈ s, (e i : ZMod p) * ((i : ZMod p) ^ n - 1) * PadicInt.toZMod (coeff n β) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
    (twisted_global_unit_moments prim s e twist u indices global hlo hn)
  have h := reduced_geometric_log_coeff (indices i hi).1 (indices i hi).2 hn
    (Nat.sub_le p 1) β hlift
  simpa only [integralGeometricExp, map_sum, map_pow, mul_assoc, E] using
    congrArg (fun x : ZMod p => (e i : ZMod p) * x) h.symm

end OMA.CyclotomicLog
end
section
namespace OMA.CyclotomicLog

variable {ι G : Type*} [CommGroup G]

theorem reduce_integer_exponents {p : ℕ} (hp : 0 < p)
    (s : Finset ι) (F : ι → G) (e : ι → ℤ) (u : G)
    (h : (∏ i ∈ s, F i ^ e i) = u ^ p) :
    ∃ v : G, (∏ i ∈ s, F i ^ ((e i % (p : ℤ)).toNat)) = v ^ p := by
  let q := fun i => e i / (p : ℤ)
  let r := fun i => (e i % (p : ℤ)).toNat
  have split (i : ι) : F i ^ e i = F i ^ r i * (F i ^ q i) ^ p := by
    have rem : (r i : ℤ) = e i % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
    have eq : e i = (r i : ℤ) + q i * (p : ℤ) := by
      rw [rem, mul_comm]
      exact (Int.emod_add_mul_ediv (e i) p).symm
    calc
      F i ^ e i = F i ^ ((r i : ℤ) + q i * (p : ℤ)) := congrArg _ eq
      _ = _ := by rw [zpow_add, zpow_mul]; simp
  let vq := ∏ i ∈ s, F i ^ q i
  have heq : (∏ i ∈ s, F i ^ r i) * vq ^ p = u ^ p := by
    simpa only [split, Finset.prod_mul_distrib, Finset.prod_pow, vq] using h
  exact ⟨u / vq, by simpa only [div_pow] using (eq_div_iff_mul_eq'.mpr heq)⟩

end OMA.CyclotomicLog
end

open NumberField Algebra

open Polynomial
open scoped NumberField

private def rawProduct {R : Type*} [CommRing R] (p r : ℕ) (z : R) : R :=
  (Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
    let d := (c * ((p + 1) / 2)) % p
    (z ^ d - z ^ (p - d)) ^ (c ^ (p - 1 - r))

private theorem splitReduction {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) {z : ZMod q} (hz : IsPrimitiveRoot z p) :
    ∃ φ : 𝓞 K →ₐ[ℤ] ZMod q, φ prim.toInteger = z := by
  have hmin : aeval z (minpoly ℤ prim.integralPowerBasis.gen) = 0 := by
    rw [prim.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change aeval z (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly prim hp.out.pos, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic hp.out.pos
  refine ⟨prim.integralPowerBasis.lift z hmin, ?_⟩
  rw [← prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ _

private theorem residueOfPower {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hsplit : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {u : ZMod q} (hu : rawProduct p r z = u ^ p) :
    ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
      let d := (c * ((p + 1) / 2)) % p
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - r))) ^ ((q - 1) / p) = 1 := by
  have hz0 := (hz.isUnit hp.out.ne_zero).ne_zero
  have invPow (d : ℕ) (hd : d < p) : (z ^ d)⁻¹ = z ^ (p - d) := by
    rw [← one_div, div_eq_iff (pow_ne_zero _ hz0), ← pow_add, Nat.sub_add_cancel hd.le]
    exact hz.pow_eq_one.symm
  have rewriteProduct :
      ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
        let d := (c * ((p + 1) / 2)) % p
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - r))) = rawProduct p r z := by
    unfold rawProduct
    simp_rw [invPow _ (Nat.mod_lt _ hp.out.pos)]
  have hraw : rawProduct p r z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro c hc
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
    let d := (c * ((p + 1) / 2)) % p
    have hd : d < p := Nat.mod_lt _ hp.out.pos
    have hp3 : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
    have hd0 : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro h
      have hdiv := Nat.dvd_of_mod_eq_zero h
      rcases hp.out.dvd_mul.mp hdiv with h | h
      · have := Nat.le_of_dvd (by omega : 0 < c) h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) h
        omega
    intro h
    change z ^ d = z ^ (p - d) at h
    have hs : z ^ (d * 2) = 1 := by
      rw [Nat.mul_two, pow_add] 
      calc z ^ d * z ^ d = z ^ d * z ^ (p - d) := congrArg (_ * ·) h
           _ = 1 := by rw [← pow_add, Nat.add_sub_of_le hd.le, hz.pow_eq_one]
    rcases hp.out.dvd_mul.mp (hz.dvd_of_pow_eq_one _ hs) with h | h
    · exact (Nat.not_le_of_lt hd) (Nat.le_of_dvd hd0 h)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  have hu0 : u ≠ 0 := fun h => hraw (by simp [hu, h, hp.out.ne_zero])
  rw [rewriteProduct, hu, ← pow_mul, Nat.mul_div_cancel' hsplit]
  exact ZMod.pow_card_sub_one_eq_one hu0

private theorem globalToResidue {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) {v : K} (hv : rawProduct p r ζ = v ^ p)
    (q : ℕ) (hq : q.Prime) (hsplit : p ∣ q - 1) (z : ZMod q) (hz : IsPrimitiveRoot z p) :
    ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
      let d := (c * ((p + 1) / 2)) % p
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - r))) ^ ((q - 1) / p) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨φ, hφ⟩ := splitReduction prim hz
  have hint : ((rawProduct p r prim.toInteger : 𝓞 K) : K) = v ^ p := by
    have hh : algebraMap (𝓞 K) K prim.toInteger = ζ := rfl
    simpa [rawProduct, hh] using hv
  have hvInt : IsIntegral ℤ (v ^ p) := by
    rw [← hint]
    exact (rawProduct p r prim.toInteger).property
  let u : 𝓞 K := ⟨v, hvInt.of_pow hp.out.pos⟩
  have heq : rawProduct p r prim.toInteger = u ^ p := Subtype.ext hint
  apply residueOfPower hp2 hsplit hz (u := φ u)
  simpa [rawProduct, hφ] using congrArg φ heq

-- Multiplying the conjugate relations by a character and summing isolates one component.
private theorem translatedSum {G F M : Type*} [CommGroup G] [Fintype G] [Field F]
    [AddCommGroup M] [Module F M] (χ : G →* F) (f : G → M) (a : G) :
    (∑ t : G, χ t • f (a * t)) = χ a⁻¹ • ∑ t : G, χ t • f t := by
  calc
    _ = ∑ t : G, χ a⁻¹ • (χ (a * t) • f (a * t)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [smul_smul, ← map_mul, inv_mul_cancel_left]
    _ = χ a⁻¹ • ∑ t : G, χ (a * t) • f (a * t) := (Finset.smul_sum ..).symm
    _ = _ := congrArg (χ a⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft a) (fun t => χ t • f t))

private theorem characterRelation {G F M ι : Type*} [CommGroup G] [Fintype G] [Field F]
    [AddCommGroup M] [Module F M] (χ : G →* F) (f : G → M) (s : Finset ι)
    (a : ι → G) (e : ι → F) (h : ∀ t, (∑ i ∈ s, e i • (f (a i * t) - f t)) = 0)
    (hne : (∑ i ∈ s, e i * (χ (a i)⁻¹ - 1)) ≠ 0) : (∑ t : G, χ t • f t) = 0 := by
  let v := ∑ t : G, χ t • f t
  have heach (i : ι) : (∑ t : G, χ t • (f (a i * t) - f t)) = (χ (a i)⁻¹ - 1) • v := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, translatedSum, sub_smul, one_smul]
  have hz : (∑ t : G, χ t • ∑ i ∈ s, e i • (f (a i * t) - f t)) = 0 := by simp [h]
  simp_rw [Finset.smul_sum] at hz
  rw [Finset.sum_comm] at hz
  have inner (i : ι) : (∑ t : G, χ t • e i • (f (a i * t) - f t)) =
      (e i * (χ (a i)⁻¹ - 1)) • v := by
    simp_rw [smul_comm (χ _) (e i)]
    rw [← Finset.smul_sum, heach, smul_smul]
  simp_rw [inner] at hz
  rw [← Finset.sum_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hne

private theorem classRelation (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ))) :
    let K := CyclotomicField p ℚ
    let L := maximalRealSubfield K
    let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    let z := IsCyclotomicExtension.zeta p ℚ K
    let m := (p - 3) / 2
    ∃ (g : Fin m → (𝓞 L)ˣ) (e : Fin m → ℕ) (u : (𝓞 L)ˣ),
      (∀ a, algebraMap (𝓞 L) K (g a : 𝓞 L) =
        (∑ i ∈ Finset.range (a.val + 2), z ^ i) *
        (∑ i ∈ Finset.range (a.val + 2), z⁻¹ ^ i)) ∧
      (∏ a, g a ^ e a) = u ^ p ∧ ∃ a, ¬ p ∣ e a := by
  classical
  intro K L inst z m
  obtain ⟨g, hg, hidx⟩ := OMA.RealIndex.sinnott p hp2
  let C := Subgroup.closure ({(-1 : (𝓞 L)ˣ)} ∪ Set.range g)
  have hidx' : C.index = 2 ^ m * classNumber L := hidx
  have hfinite : C.index ≠ 0 := by rw [hidx']; exact mul_ne_zero (pow_ne_zero _ (by decide)) Fintype.card_ne_zero
  have htors (x : (𝓞 L)ˣ) (hx : x ^ p = 1) : x ∈ C := by
    rcases OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.real_unit_torsion_sign K x
      hp.out.ne_zero hx with h | h
    · exact h ▸ C.one_mem
    · exact h ▸ Subgroup.subset_closure (Or.inl rfl)
  have hbad : ¬ ∀ (s : ℤ) (e : Fin m → ℤ) (u : (𝓞 L)ˣ),
      u ^ p = (-1) ^ s * ∏ a, g a ^ e a → ∀ a, (p : ℤ) ∣ e a := by
    intro hi
    apply OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.index_prime_to_of_independent_generators
      (hp.out.odd_of_ne_two hp2) (-1 : (𝓞 L)ˣ) (by ext; simp) g hfinite htors hi
    rw [hidx']
    exact dvd_mul_of_dvd_right hd _
  push Not at hbad
  obtain ⟨s, e, u, hu, i, hi⟩ := hbad
  have hsign := OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.sign_zpow_pow
    (G := (𝓞 L)ˣ) (ε := -1) (by ext; simp) (hp.out.odd_of_ne_two hp2) s
  have he : (∏ a, g a ^ e a) = (u / (-1) ^ s) ^ p := by
    rw [div_pow, hsign, hu, mul_div_cancel_left]
  obtain ⟨v, hv⟩ := OMA.CyclotomicLog.reduce_integer_exponents hp.out.pos Finset.univ g e _ he
  refine ⟨g, fun a => (e a % (p : ℤ)).toNat, v, hg, hv, i, ?_⟩
  intro h
  have hlt : (e i % (p : ℤ)).toNat < p := by
    have := Int.emod_nonneg (e i) (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (e i) (by exact_mod_cast hp.out.pos : 0 < (p : ℤ))
    omega
  obtain hz | hpos := Nat.eq_zero_or_pos ((e i % (p : ℤ)).toNat)
  · exact hi (Int.dvd_of_emod_eq_zero (by have := Int.emod_nonneg (e i) (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0); omega))
  · exact hlt.not_ge (Nat.le_of_dvd hpos h)

open OMA.CyclotomicLog

private theorem geometricNormalization {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℕ) :
    z ^ (n - 1) * ((∑ j ∈ Finset.range n, z ^ j) * ∑ j ∈ Finset.range n, z⁻¹ ^ j) =
      (∑ j ∈ Finset.range n, z ^ j) ^ 2 := by
  have rev : z ^ (n - 1) * (∑ j ∈ Finset.range n, z⁻¹ ^ j) = ∑ j ∈ Finset.range n, z ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => z ^ j)]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    have h : n - 1 = (n - 1 - j) + j := by omega
    calc
      _ = z ^ ((n - 1 - j) + j) * z⁻¹ ^ j := congrArg (fun a => z ^ a * z⁻¹ ^ j) h
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  linear_combination (∑ j ∈ Finset.range n, z ^ j) * rev

private theorem irregularMoment {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (e : Fin ((p - 3) / 2) → ℕ)
    (bad : ∃ i, ¬ p ∣ e i) (G : Fin ((p - 3) / 2) → 𝓞 K) (u : 𝓞 K)
    (images : ∀ i, (G i : K) =
      (∑ j ∈ Finset.range (i.val + 2), ζ ^ j) * ∑ j ∈ Finset.range (i.val + 2), ζ⁻¹ ^ j)
    (relation : (∏ i, G i ^ e i) = u ^ p) :
    ∃ r, 2 ≤ r ∧ r ≤ p - 3 ∧ Even r ∧ (p : ℤ) ∣ (_root_.bernoulli r).num ∧
      (∑ i, (e i : ZMod p) * (((i.val + 2 : ℕ) : ZMod p) ^ r - 1)) ≠ 0 := by
  classical
  let m := (p - 3) / 2
  let a := fun i : Fin m => i.val + 2
  let idx := Finset.univ.image a
  let E := fun n : ℕ => if h : n - 2 < m then e ⟨n-2,h⟩ else 0
  have get (i : Fin m) : E (a i) = e i := by simp [E, a, i.isLt]
  have inj : Function.Injective a := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have odd := hp.out.odd_of_ne_two hp2
  obtain ⟨l, hl⟩ := odd
  have pmin := hp.out.two_le
  have count : m + 1 = (p-1)/2 := by dsimp [m]; omega
  let node := fun i : Fin (m+1) => ((i.val+1 : ℕ) : ZMod p)^2
  have hj : Function.Injective node := (OMA.KummerPort.half_square_nodes_injective p).comp
    (Fin.cast_injective count)
  have someRow : ∃ k : Fin m, (∑ i : Fin m, (e i : ZMod p) *
      (node i.succ ^ (k.val+1) - 1)) ≠ 0 := by
    by_contra! h
    have hz := OMA.KummerPort.exponents_zero_of_nonzero_rows node hj (by simp [node])
      (fun _ => 1) (fun i => (e i : ZMod p)) (fun _ => one_ne_zero) (by simpa using h)
    obtain ⟨i, hi⟩ := bad
    exact hi ((ZMod.natCast_eq_zero_iff ..).mp (congrFun hz i))
  obtain ⟨k, hk⟩ := someRow
  let r := 2*(k.val+1)
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hrp : r ≤ p-3 := by have := k.isLt; dsimp [m] at this; dsimp [r]; omega
  have row : (∑ i : Fin m, (e i : ZMod p) * (((a i : ℕ) : ZMod p)^r-1)) ≠ 0 := by
    simpa only [node, a, r, Fin.val_succ, Nat.succ_eq_add_one, ← pow_mul, Nat.add_assoc] using hk
  refine ⟨r, hr, hrp, ⟨k.val+1, two_mul _⟩, ?_, row⟩
  let T (i : Fin m) := ∑ j ∈ Finset.range (a i), prim.toInteger ^ j
  have hnorm (i : Fin m) : prim.toInteger ^ (a i - 1) * G i = T i ^ 2 := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
    have hg : algebraMap (𝓞 K) K (G i) = _ := images i
    have hz : algebraMap (𝓞 K) K prim.toInteger = ζ := rfl
    simpa only [T, map_mul, map_pow, map_sum, hg, hz] using
      (geometricNormalization ζ (prim.isUnit hp.out.ne_zero).ne_zero (a i))
  let M := ∑ i : Fin m, (a i - 1) * e i
  have prod : (∏ i : Fin m, T i ^ (2 * e i)) = prim.toInteger ^ M * u ^ p := by
    dsimp only [M]
    rw [← relation, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_mul, ← hnorm, mul_pow, ← pow_mul]
  have twist : prim.toInteger ^ ((p-1)*M) * (prim.toInteger ^ M * u ^ p) = u ^ p := by
    rw [← mul_assoc, ← pow_add, show (p-1)*M + M = p*M by
      simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * M) (Nat.sub_add_cancel hp.out.one_le),
      pow_mul, prim.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, one_mul]
  have ht : prim.toInteger ^ ((p-1)*M) *
      (∏ n ∈ idx, (∑ j ∈ Finset.range n, prim.toInteger ^ j) ^ (2 * E n)) = u ^ p := by
    dsimp only [idx]
    rw [Finset.prod_image (fun _ _ _ _ h => inj h)]
    simp only [get]
    change prim.toInteger ^ ((p-1)*M) * (∏ i, T i ^ (2 * e i)) = _
    rw [prod]
    exact twist
  let β := integralBernoulli p hp2
  have H := twisted_global_bernoulli_moments prim idx (fun n => 2 * E n) _ u
    (by
      intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      have hi := i.isLt
      dsimp only [m] at hi
      dsimp [a]
      omega) ht β (fun _ h => coeff_integralBernoulli_cast hp2 h) hr (by omega)
  dsimp only [idx] at H
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at H
  simp only [get, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at H
  rw [← Finset.mul_sum] at H
  have H' := (mul_eq_zero.mp H).resolve_left (by
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)))
  simp_rw [← mul_assoc] at H'
  rw [← Finset.sum_mul] at H'
  have van := (mul_eq_zero.mp H').resolve_left row
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  exact Classical.byContradiction fun h => coeff_integralBernoulli_reduced_ne_zero hp2 (by omega) h van

private abbrev PowerClass (p : ℕ) (K : Type*) [Field K] :=
  Additive (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)

private noncomputable instance classModule (p : ℕ) (K : Type*) [Field K] :
    Module (ZMod p) (PowerClass p K) :=
  AddCommGroup.zmodModule (n := p) (G := PowerClass p K) fun x => by
    change x.toMul ^ p = 1
    induction x.toMul using QuotientGroup.induction_on with
    | _ w =>
      change ((QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range) w)^p = 1
      rw [← map_pow (QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range)]
      exact (QuotientGroup.eq_one_iff (N := (powMonoidHom p : Kˣ →* Kˣ).range) _).mpr ⟨w,rfl⟩

private noncomputable def pclass {K : Type*} [Field K] (p : ℕ) (x : K) : PowerClass p K :=
  letI := Classical.propDecidable
  if hx : x = 0 then 0 else Additive.ofMul (QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range (Units.mk0 x hx))

private theorem pclass_mul {K : Type*} [Field K] (p : ℕ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pclass p (x*y) = pclass p x + pclass p y := by
  simp only [pclass, dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy]
  rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl]
  exact congrArg Additive.ofMul ((QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range).map_mul (Units.mk0 x hx) (Units.mk0 y hy))

private theorem pclass_pow {K : Type*} [Field K] (p : ℕ) (n : ℕ) {x : K} (hx : x ≠ 0) :
    pclass p (x^n) = (n : ZMod p) • pclass p x := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [pclass, dif_neg (pow_ne_zero n hx), dif_neg hx]
  rw [show Units.mk0 (x^n) (pow_ne_zero n hx) = (Units.mk0 x hx)^n from Units.ext rfl]
  exact congrArg Additive.ofMul ((QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range).map_pow (Units.mk0 x hx) n)

private theorem pclass_prod {K ι : Type*} [Field K] (p : ℕ) (s : Finset ι) (f : ι → K)
    (hne : ∀ i ∈ s, f i ≠ 0) :
    pclass p (∏ i ∈ s, f i) = ∑ i ∈ s, pclass p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pclass]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pclass_mul p (hne _ (by simp))
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hne i (by simp [hi]))), ih]
    exact fun i hi => hne i (by simp [hi])

private theorem pclass_neg {K : Type*} [Field K] {p : ℕ} (hodd : Odd p) {x : K} (hx : x ≠ 0) :
    pclass p (-x) = pclass p x := by
  have h : pclass p (-1 : K) = 0 := by
    calc
      _ = pclass p ((-1 : K)^p) := by rw [hodd.neg_one_pow]
      _ = 0 := by rw [pclass_pow p p (by simp), ZMod.natCast_self, zero_smul]
  rw [← neg_one_mul x, pclass_mul p (by simp) hx, h]
  exact zero_add (pclass p x)

private theorem hasRootOfClass {K : Type*} [Field K] {p : ℕ} {x : K} (hx : x ≠ 0)
    (hc : pclass p x = 0) : ∃ v : K, x = v ^ p := by
  rw [pclass, dif_neg hx] at hc
  change QuotientGroup.mk' (powMonoidHom p : Kˣ →* Kˣ).range (Units.mk0 x hx) = 1 at hc
  obtain ⟨v, hv⟩ := ((QuotientGroup.eq_one_iff _).mp hc : Units.mk0 x hx ∈
    (powMonoidHom p : Kˣ →* Kˣ).range)
  exact ⟨v, congrArg Units.val hv.symm⟩

private abbrev Half (p : ℕ) := ↥(Finset.Icc 1 ((p - 1) / 2))
private def positiveUnit {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (lo : 0 < n) (hi : n < p) :
    (ZMod p)ˣ := Units.mk0 n (by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hi.not_ge (Nat.le_of_dvd lo h))
private def representative {p : ℕ} [hp : Fact p.Prime] (c : Half p) : (ZMod p)ˣ :=
  positiveUnit c (Finset.mem_Icc.mp c.property).1 (by
    have := (Finset.mem_Icc.mp c.property).2
    have := hp.out.two_le
    omega)

private theorem halfSum {p : ℕ} [hp : Fact p.Prime] (ho : Odd p)
    {M : Type*} [AddCommGroup M] (f : (ZMod p)ˣ → M) (hf : ∀ t, f (-t) = f t) :
    ∑ t, f t = (∑ c : Half p, f (representative c)) + ∑ c : Half p, f (representative c) := by
  classical
  let S := Finset.univ.image (representative (p := p))
  let N := Finset.univ.image (fun c : Half p => -representative c)
  have repVal (c : Half p) : (representative c).val.val = c := by
    apply ZMod.val_cast_of_lt
    have := (Finset.mem_Icc.mp c.property).2
    have := hp.out.two_le
    omega
  have negVal (t : (ZMod p)ˣ) : (-t).val.val = p-t.val.val := by
    let : NeZero t.val := ⟨t.ne_zero⟩
    exact ZMod.val_neg_of_ne_zero t.val
  have repInj : Function.Injective (representative (p := p)) := by
    intro i j h
    apply Subtype.ext
    simpa only [repVal] using congrArg (fun t : (ZMod p)ˣ => t.val.val) h
  obtain ⟨m, hm⟩ := ho
  have dis : Disjoint S N := by
    apply Finset.disjoint_left.mpr
    intro t ht hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hn
    have hv := congrArg (fun t : (ZMod p)ˣ => t.val.val) h
    simp only [negVal, repVal] at hv
    have := (Finset.mem_Icc.mp i.property).2
    have := (Finset.mem_Icc.mp j.property).2
    omega
  have cover : Finset.univ = S ∪ N := by
    symm
    apply Finset.eq_univ_iff_forall.mpr
    intro t
    have hi := t.val.val_lt
    have lo : 0 < t.val.val := Nat.pos_of_ne_zero (fun h => t.ne_zero ((ZMod.val_eq_zero _).mp h))
    have mk (v : (ZMod p)ˣ) (hv : v.val.val ∈ Finset.Icc 1 ((p-1)/2)) :
        representative (p := p) ⟨_,hv⟩ = v := Units.ext (ZMod.natCast_zmod_val v.val)
    apply Finset.mem_union.mpr
    by_cases h : t.val.val ≤ (p-1)/2
    · exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, mk t (Finset.mem_Icc.mpr ⟨lo,h⟩)⟩)
    · right
      have hc : (-t).val.val ∈ Finset.Icc 1 ((p-1)/2) := by rw [negVal, Finset.mem_Icc]; omega
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, by rw [mk (-t) hc, neg_neg]⟩
  rw [cover, Finset.sum_union dis, Finset.sum_image (fun _ _ _ _ h => repInj h)]
  rw [Finset.sum_image (fun _ _ _ _ h => repInj (neg_injective h))]
  simp only [hf]

private theorem geometricDifference {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (n : ℕ) :
    ((∑ j ∈ Finset.range n, (x^2)^j) * ∑ j ∈ Finset.range n, (x^2)⁻¹^j) *
      (x - x⁻¹)^2 = (x^n - (x^n)⁻¹)^2 := by
  have sq (y : K) (hy : y ≠ 0) : (y - y⁻¹)^2 = -((y^2 - 1) * ((y^2)⁻¹ - 1)) := by
    field_simp
    ring
  rw [sq x hx, sq _ (pow_ne_zero n hx), mul_neg, neg_inj]
  rw [mul_mul_mul_comm, geom_sum_mul, geom_sum_mul]
  simp only [inv_pow]
  rw [pow_right_comm]

private theorem subtractScalar {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {a b c : M} {s : F} (h : a + s • b = s • c) : a = s • (c-b) := by
  rw [smul_sub]
  exact eq_sub_of_add_eq h

private theorem projectedRoot {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≤ p-3)
    (heven : Even r) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (e : Fin ((p-3)/2) → ℕ)
    (G : Fin ((p-3)/2) → K) (v : K) (hv : v ≠ 0)
    (images : ∀ i, G i =
      (∑ j ∈ Finset.range (i.val+2), ζ^j) * (∑ j ∈ Finset.range (i.val+2), ζ⁻¹^j))
    (relation : ∏ i, G i ^ e i = v ^ p)
    (row : (∑ i, (e i : ZMod p) * (((i.val+2 : ℕ) : ZMod p)^r - 1)) ≠ 0) :
    ∃ y : K, rawProduct p r ζ = y ^ p := by
  classical
  letI : Module (ZMod p) (PowerClass p K) := classModule p K
  let m := (p-3)/2
  let a (i : Fin m) := i.val+2
  have hp3 : p > 2 := lt_of_le_of_ne hp.out.two_le hp2.symm
  have ho := hp.out.odd_of_ne_two hp2
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  let A (i : Fin m) := positiveUnit (p := p) (a i) (by dsimp [a]; omega) (by
    have hi := i.isLt
    dsimp [a, m] at *
    omega)
  let E := AddChar.zmodChar p prim.pow_eq_one
  let h : ZMod p := (((p+1)/2 : ℕ) : ZMod p)
  have hh : (2 : ZMod p)*h = 1 := by
    have hnat : 2*((p+1)/2) = p+1 := by obtain ⟨l,hl⟩ := ho; omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self,
      Nat.cast_one, zero_add, h] using congrArg (fun j : ℕ => (j : ZMod p)) hnat
  let Y (t : ZMod p) := E (t*h)
  have ypow (n : ℕ) (t : ZMod p) : Y ((n : ZMod p)*t) = (Y t)^n := by
    dsimp only [Y]
    rw [mul_assoc, ← nsmul_eq_mul, E.map_nsmul_eq_pow]
  have ysq (t : ZMod p) : (Y t)^2 = ζ^t.val := by
    rw [← ypow]
    change E ((2*t)*h) = E t
    rw [mul_right_comm, hh, one_mul]
  have yneg (t : ZMod p) : Y (-t) = (Y t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    change E ((-t)*h) * E (t*h) = 1
    rw [← E.map_add_eq_mul, neg_mul, neg_add_cancel, E.map_zero_eq_one]
  let b (t : (ZMod p)ˣ) := Y t.val - (Y t.val)⁻¹
  have y0 (t : ZMod p) : Y t ≠ 0 := pow_ne_zero _ (prim.isUnit hp.out.ne_zero).ne_zero
  have b0 (t : (ZMod p)ˣ) : b t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eqn
    have heq : (Y t.val)^2 = 1 := by
      rw [sq]
      calc Y t.val * Y t.val = Y t.val * (Y t.val)⁻¹ := congrArg (Y t.val * ·) eqn
           _ = 1 := mul_inv_cancel₀ (y0 _)
    rw [ysq] at heq
    exact prim.pow_ne_one_of_pos_of_lt (fun h => t.ne_zero ((ZMod.val_eq_zero _).mp h))
      t.val.val_lt heq
  let f (t : (ZMod p)ˣ) := pclass p (b t)
  have feven (t : (ZMod p)ˣ) : f (-t) = f t := by
    have hb : b (-t) = -b t := by simp [b, yneg, neg_sub]
    dsimp only [f]
    rw [hb]
    exact pclass_neg ho (b0 t)
  let χ : (ZMod p)ˣ →* ZMod p := (powMonoidHom (p-1-r)).comp (Units.coeHom _)
  have invWeight (t : (ZMod p)ˣ) : χ t⁻¹ = t.val ^ r := by
    change (t⁻¹).val ^ (p-1-r) = t.val ^ r
    rw [Units.val_inv_eq_inv_val]
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.sub_add_cancel (by omega), ZMod.pow_card_sub_one_eq_one t.ne_zero]
  have neMoment : (∑ i : Fin m, (e i : ZMod p) * (χ (A i)⁻¹ - 1)) ≠ 0 := by
    simpa only [invWeight, A, positiveUnit, Units.val_mk0, a] using row
  have conjRel (t : (ZMod p)ˣ) :
      (∑ i : Fin m, (e i : ZMod p) • (f (A i*t)-f t)) = 0 := by
    let σ := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm t
    have hσ : σ ζ = (Y t.val)^2 := by
      rw [ysq, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K σ prim.pow_eq_one]
      exact congrArg (fun j : (ZMod p)ˣ => ζ ^ j.val.val)
        ((IsCyclotomicExtension.Rat.galEquivZMod p K).apply_symm_apply t)
    have fact (i : Fin m) : σ (G i) * b t ^ 2 = b (A i*t) ^ 2 := by
      rw [images, map_mul, map_sum, map_sum]
      simp only [map_inv₀, map_pow, hσ]
      have hy : Y (A i*t).val = (Y t.val)^(a i) := ypow _ _
      simpa only [b, hy, a] using geometricDifference (Y t.val) (y0 _) (a i)
    have g0 (i : Fin m) : σ (G i) ≠ 0 := by
      intro hz
      exact pow_ne_zero 2 (b0 (A i*t)) ((fact i).symm.trans (by rw [hz, zero_mul]))
    have ii (i : Fin m) : pclass p (σ (G i)) = (2 : ZMod p) • (f (A i*t)-f t) := by
      have eqn := congrArg (pclass p) (fact i)
      rw [pclass_mul p (g0 i) (pow_ne_zero 2 (b0 t)), pclass_pow p 2 (b0 t),
        pclass_pow p 2 (b0 (A i*t))] at eqn
      exact subtractScalar (M := PowerClass p K) (s := (2 : ZMod p)) eqn
    have gr := congrArg σ relation
    simp only [map_prod, map_pow] at gr
    have eqn := congrArg (pclass p) gr
    rw [pclass_prod p _ _ (fun i _ => pow_ne_zero _ (g0 i)), pclass_pow p p ((_root_.map_ne_zero σ).mpr hv),
      ZMod.natCast_self, zero_smul] at eqn
    simp_rw [pclass_pow p _ (g0 _), ii, smul_comm _ (2 : ZMod p)] at eqn
    rw [← Finset.smul_sum] at eqn
    exact (smul_eq_zero.mp eqn).resolve_left htwo
  have vanish := characterRelation χ f Finset.univ A (fun i => (e i : ZMod p)) conjRel neMoment
  let W (t : (ZMod p)ˣ) := χ t • f t
  have wneg (t : (ZMod p)ˣ) : W (-t) = W t := by
    obtain ⟨k,hk⟩ := heven
    obtain ⟨l,hl⟩ := ho
    have hev : Even (p-1-r) := ⟨l-k, by omega⟩
    dsimp only [W]
    rw [feven]
    change (-t.val)^(p-1-r) • f t = _
    rw [hev.neg_pow]
    rfl
  have sumHalf : (∑ c : Half p, W (representative c)) = 0 := by
    change (∑ t, W t) = 0 at vanish
    rw [halfSum ho W wneg, ← two_smul (R := ℕ)] at vanish
    apply (smul_eq_zero.mp (show (2 : ZMod p) • (∑ c : Half p, W (representative c)) = 0 from
      by simpa only [two_smul] using vanish)).resolve_left htwo
  let raw (c : ℕ) :=
    let d := (c * ((p+1)/2)) % p
    ζ ^ d - ζ ^ (p-d)
  have rawEq (c : Half p) : raw c = b (representative c) := by
    let d := (c.val * ((p+1)/2)) % p
    have hy : Y (representative c).val = ζ ^ d := by
      dsimp only [Y, E, h, d, representative, positiveUnit, Units.val_mk0, AddChar.zmodChar_apply]
      rw [← Nat.cast_mul, ZMod.val_natCast]
    have hcomp : (ζ^d)⁻¹ = ζ^(p-d) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, Nat.add_sub_of_le (Nat.mod_lt _ hp.out.pos).le, prim.pow_eq_one]
    change ζ^d - ζ^(p-d) = Y _ - (Y _)⁻¹
    rw [hy, hcomp]
  have hnon (i) (hi : i ∈ Finset.Icc 1 ((p-1)/2)) : raw i ≠ 0 :=
    (rawEq ⟨i, hi⟩).symm ▸ b0 (representative ⟨i,hi⟩)
  apply hasRootOfClass (x := rawProduct p r ζ)
  · exact Finset.prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (hnon i hi))
  change pclass p (∏ c ∈ Finset.Icc 1 ((p-1)/2), raw c ^ (c^(p-1-r))) = 0
  rw [pclass_prod p _ _ (fun i hi => pow_ne_zero _ (hnon i hi)), ← Finset.sum_coe_sort]
  convert sumHalf using 1
  apply Finset.sum_congr rfl
  intro c _
  rw [pclass_pow p _ (hnon c c.property), rawEq c, Nat.cast_pow]
  rfl

private def hasGlobalRoot (p r : ℕ) [NeZero p] : Prop :=
  let K := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  ∃ v : K, rawProduct p r (IsCyclotomicExtension.zeta p ℚ K) = v ^ p

theorem OMA.rootSolution_KummerVandiver_R1H1 : OMA.R_KummerVandiver_kummer_vandiver_R1.H1 := by
  intro p hp htwo hd
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  have hp2 : (p : ℕ) ≠ 2 := fun h => htwo (Subtype.ext h)
  let K := CyclotomicField (p : ℕ) ℚ
  let : IsCyclotomicExtension {(p : ℕ)} ℚ K := CyclotomicField.isCyclotomicExtension (p : ℕ) ℚ
  suffices hglobal : ∃ r : ℕ, 2 ≤ r ∧ r ≤ (p : ℕ) - 3 ∧ Even r ∧
      ((p : ℕ) : ℤ) ∣ (_root_.bernoulli r).num ∧ hasGlobalRoot p r by
    obtain ⟨r, hl, hu, he, hb, v, hv⟩ := hglobal
    exact ⟨r, hl, hu, he, hb, globalToResidue hp2 (IsCyclotomicExtension.zeta_spec (p : ℕ) ℚ K) hv⟩
  obtain ⟨g, e, u, hg, he, i, hi⟩ := classRelation (p : ℕ) hp2 hd
  let L := maximalRealSubfield K
  let φ := algebraMap (𝓞 L) (𝓞 K)
  let g' := fun a => φ (g a : 𝓞 L)
  let ζ := IsCyclotomicExtension.zeta (p : ℕ) ℚ K
  have hg' (a) : (g' a : K) =
      (∑ j ∈ Finset.range (a.val + 2), ζ ^ j) * ∑ j ∈ Finset.range (a.val + 2), ζ⁻¹ ^ j := by
    change algebraMap (𝓞 K) K (φ _) = _
    dsimp only [φ]
    rw [← IsScalarTower.algebraMap_apply]
    exact hg a
  have he' : (∏ a, g' a ^ e a) = φ (u : 𝓞 L) ^ (p : ℕ) := by
    simpa [g'] using congrArg (fun w : (𝓞 L)ˣ => φ (w : 𝓞 L)) he
  obtain ⟨r, hl, hu, heven, hb, hm⟩ :=
    irregularMoment hp2 (IsCyclotomicExtension.zeta_spec (p : ℕ) ℚ K) e ⟨i, hi⟩ g' _ hg' he'
  refine ⟨r, hl, hu, heven, hb, ?_⟩
  let gK (a) : K := g' a
  let v : K := φ (u : 𝓞 L)
  have hv : v ≠ 0 := ((u.isUnit.map φ).map (algebraMap (𝓞 K) K)).ne_zero
  have gg : (∏ a, gK a ^ e a) = v ^ (p : ℕ) := by
    simpa [gK,v] using congrArg (algebraMap (𝓞 K) K) he'
  exact projectedRoot hp2 hu heven (IsCyclotomicExtension.zeta_spec (p : ℕ) ℚ K) e gK v hv hg' gg hm

-- Step R1.H1.R1.H2 (proverK1q): the merged parent R1.H1 gives the identity for every primitive
-- n-th root of unity z in ZMod q, and ZMod q has one because n divides q - 1.
theorem OMA.solution : OMA.R_KummerVandiver_kummer_vandiver_R1_H1_R1.H2 := by
  intro p hp hp2 hdiv
  have h := OMA.rootSolution_KummerVandiver_R1H1 p hp hp2 hdiv
  dsimp only at h ⊢
  obtain ⟨r, hr2, hru, hre, hbern, hall⟩ := h
  refine ⟨r, hr2, hru, hre, hbern, fun q hq hnd => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero (q - 1) := ⟨by have := hq.two_le; omega⟩
  haveI : HasEnoughRootsOfUnity (ZMod q) (p : ℕ) := HasEnoughRootsOfUnity.of_dvd (ZMod q) hnd
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod q) (p : ℕ)
  exact ⟨z, hz, hall q hq hnd z hz⟩
