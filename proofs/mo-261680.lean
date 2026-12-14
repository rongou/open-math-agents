import OMAStatements.S_mo_261680
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/- Crux.
For all (p : ℕ) [Fact p.Prime] and (R K E : Type*),
with [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
[IsAdicComplete (IsLocalRing.maximalIdeal R) R]
[IsAlgClosed (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
[Field K] [Algebra R K] [IsFractionRing R K]
[Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E],
if Module.finrank K E = p, then ∀ x : K, ∃ y : E, Algebra.norm K y = x.
-/

open scoped Padic Topology
open OMA.S_mo_261680 Polynomial IntermediateField Filter InfiniteGalois

namespace OMA.Mo261680

section

open IsLocalRing Ideal UniqueFactorizationMonoid
open scoped Pointwise

private theorem complete_of_finite_free
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S]
    (π : R) [IsAdicComplete (Ideal.span {π}) R] :
    IsAdicComplete ((Ideal.span {π}).map (algebraMap R S)) S := by
  classical
  let ι := Module.Free.ChooseBasisIndex R S
  let b : S ≃ₗ[R] (ι → R) := (Module.Free.chooseBasis R S).equivFun
  let I : Ideal R := Ideal.span {π}
  apply (IsAdicComplete.map_algebraMap_iff I S).mpr
  have hb (x y : S) (n : ℕ) :
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule R S)] ↔
      ∀ i, b x i ≡ b y i [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    simp only [SModEq.sub_mem, I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨z, hz⟩ i
      exact ⟨b z i, by
        simpa only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply] using congrArg (fun t => b t i) hz⟩
    · intro h
      choose z hz using h
      refine ⟨b.symm z, b.injective ?_⟩
      ext i
      simpa only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, LinearEquiv.apply_symm_apply] using hz i
  rw [isAdicComplete_iff]
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro x hx
    apply b.injective
    ext i
    simpa only [map_zero, Pi.zero_apply] using
      (IsHausdorff.haus' (I := I) (b x i) (fun n => by
        simpa only [map_zero, Pi.zero_apply] using (hb x 0 n).mp (hx n) i))
  · intro f hf
    have he (i : ι) := IsPrecomplete.prec' (I := I) (fun n => b (f n) i)
      (fun {m n} hmn => (hb (f m) (f n) m).mp (hf hmn) i)
    choose l hl using he
    refine ⟨b.symm l, fun n => (hb _ _ _).mpr (fun i => ?_)⟩
    simpa only [LinearEquiv.apply_symm_apply] using hl i n

private theorem trivial_idempotent_quotient
    {S : Type*} [CommRing S] [IsDomain S] (J : Ideal S) [IsAdicComplete J S]
    (x : S ⧸ J) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : S[X] := X ^ 2 - X
  have hm : f.Monic := monic_X_pow_sub (by simp : (X : S[X]).degree < (2 : ℕ))
  have hf : f.eval r ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [f, pow_two, map_mul, map_sub, hx]
  have hd : IsUnit (Ideal.Quotient.mk J (f.derivative.eval r)) := by
    have hh : (2 * Ideal.Quotient.mk J r - 1) * (2 * Ideal.Quotient.mk J r - 1) = 1 := by
      linear_combination 4 * hx
    have hu : IsUnit (2 * Ideal.Quotient.mk J r - 1) :=
      IsUnit.of_mul_eq_one _ hh
    simpa [f, derivative_X_pow, ← one_add_one_eq_two] using hu
  obtain ⟨s, hs, hsr⟩ := HenselianRing.is_henselian f hm r hf hd
  have hqs : Ideal.Quotient.mk J s = Ideal.Quotient.mk J r :=
    Ideal.Quotient.eq.mpr hsr
  have hzero : s * (s - 1) = 0 := by
    simpa [f, Polynomial.IsRoot, pow_two, mul_sub] using hs
  rcases mul_eq_zero.mp hzero with h | h
  · left
    rw [← hqs, h, map_zero]
  · right
    rw [← hqs, sub_eq_zero.mp h, map_one]

private theorem local_of_complete_dedekind
    {S : Type*} [CommRing S] [IsDomain S] [IsDedekindDomain S]
    (J : Ideal S) [IsAdicComplete J S] (hJ : J ≠ ⊥) : IsLocalRing S := by
  classical
  have hle (P : Ideal S) (hP : P.IsMaximal) : J ≤ P :=
    (IsAdicComplete.le_jacobson_bot J).trans (sInf_le ⟨bot_le, hP⟩)
  have hfac (P : Ideal S) (hP : P.IsMaximal) : P ∈ factors J := by
    rw [factors_eq_normalizedFactors]
    refine (UniqueFactorizationMonoid.mem_normalizedFactors_iff hJ).mpr ⟨?_, ?_⟩
    · exact Ideal.prime_of_isPrime (ne_bot_of_le_ne_bot hJ (hle P hP)) hP.isPrime
    · exact Ideal.dvd_iff_le.mpr (hle P hP)
  let b := IsDedekindDomain.quotientEquivPiFactors hJ
  have hu (P Q : Ideal S) (hP : P.IsMaximal) (hQ : Q.IsMaximal) : Q = P := by
    by_contra h
    let i : (factors J).toFinset := ⟨P, Multiset.mem_toFinset.mpr (hfac P hP)⟩
    let j : (factors J).toFinset := ⟨Q, Multiset.mem_toFinset.mpr (hfac Q hQ)⟩
    have hij : j ≠ i := fun he => h (congrArg Subtype.val he)
    let a : ∀ t : (factors J).toFinset, S ⧸ (t : Ideal S) ^ (factors J).count ↑t :=
      fun t => if t = i then 1 else 0
    have ha : a * a = a := by
      ext t
      change a t * a t = a t
      by_cases ht : t = i <;> simp [a, ht]
    have hx : b.symm a * b.symm a = b.symm a := by rw [← map_mul, ha]
    have hn (t : (factors J).toFinset) (ht : (t : Ideal S) ≠ ⊤) :
        (1 : S ⧸ (t : Ideal S) ^ (factors J).count ↑t) ≠ 0 := by
      have hc := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp t.prop)
      have hp : (t : Ideal S) ^ (factors J).count ↑t ≤ (t : Ideal S) :=
        Ideal.pow_le_self hc.ne'
      have htop := ne_top_of_le_ne_top ht hp
      exact by
        letI := Ideal.Quotient.nontrivial_iff.mpr htop
        exact one_ne_zero
    rcases trivial_idempotent_quotient J _ hx with he | he
    · exact hn i hP.ne_top (by
        have e := congrArg (fun z => b z i) he
        simpa [a] using e)
    · exact hn j hQ.ne_top (by
        have e := congrArg (fun z => b z j) he
        simpa [a, hij, eq_comm] using e)
  obtain ⟨P, hP, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal S) bot_ne_top
  exact IsLocalRing.of_unique_max_ideal ⟨P, hP, fun Q hQ => hu P Q hP hQ⟩


private theorem complete_of_ideal_pow
    {S : Type*} [CommRing S] (I : Ideal S) (d : ℕ) (hd : 0 < d)
    [IsAdicComplete (I ^ d) S] : IsAdicComplete I S := by
  have hl (n : ℕ) : (I ^ d) ^ n • (⊤ : Submodule S S) ≤ I ^ n • ⊤ := by
    rw [← pow_mul]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ hd))
  rw [isAdicComplete_iff]
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro a ha
    apply IsHausdorff.haus' (I := I ^ d) a
    intro n
    rw [← pow_mul]
    exact ha (d * n)
  · intro f hf
    obtain ⟨l, hl'⟩ := IsPrecomplete.prec' (I := I ^ d) (fun n => f (d * n)) (by
      intro a b hab
      rw [← pow_mul]
      exact hf (Nat.mul_le_mul_left d hab))
    refine ⟨l, fun n => ?_⟩
    exact (hf (Nat.le_mul_of_pos_left _ hd)).trans ((hl' n).mono (hl n))

private theorem integral_extension_dvr
    (R K E S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra S E] [IsScalarTower R S E]
    [IsIntegralClosure S R E] :
    IsDiscreteValuationRing S := by
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K E S
  have hRE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  letI : Module.IsTorsionFree R E :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hRE (by simpa using hr)) id)
  letI : Module.Free R S := IsIntegralClosure.module_free R K E S
  letI : Module.Finite R S := IsIntegralClosure.finite R K E S
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let I := (maximalIdeal R).map (algebraMap R S)
  haveI : IsAdicComplete I S := by
    have h := hπ.maximalIdeal_eq
    haveI : IsAdicComplete (Ideal.span {π}) R := h ▸ inferInstance
    simpa [I, h] using complete_of_finite_free (S := S) π
  have hI : I ≠ ⊥ := by
    change (maximalIdeal R).map (algebraMap R S) ≠ ⊥
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, (RingHom.injective_iff_ker_eq_bot _).mp]
    · exact fun h => (IsDiscreteValuationRing.not_a_field R) (le_antisymm h bot_le)
    · intro a b h
      apply hRE
      simpa only [IsScalarTower.algebraMap_apply R S E] using congrArg (algebraMap S E) h
  letI : IsLocalRing S := local_of_complete_dedekind I hI
  have hn : ¬IsField S := by
    intro h
    have hLe : I ≤ maximalIdeal S :=
      (IsAdicComplete.le_jacobson_bot I).trans
        (sInf_le ⟨bot_le, maximalIdeal.isMaximal S⟩)
    exact hI (le_antisymm (hLe.trans (IsLocalRing.isField_iff_maximalIdeal_eq.mp h).le) bot_le)
  exact ((IsDiscreteValuationRing.TFAE S hn).out 2 0).mp (show IsDedekindDomain S from inferInstance)

private theorem integral_extension_complete
    {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R S] [FaithfulSMul R S] [Module.Free R S] [Module.Finite R S] :
    IsAdicComplete (maximalIdeal S) S := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  let J := (maximalIdeal R).map (algebraMap R S)
  haveI : IsAdicComplete J S := by
    have h := hπ.maximalIdeal_eq
    haveI : IsAdicComplete (Ideal.span {π}) R := h ▸ inferInstance
    simpa [J, h] using complete_of_finite_free (S := S) π
  have hJ : J ≠ ⊥ := by
    change (maximalIdeal R).map (algebraMap R S) ≠ ⊥
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
    exact fun h => (IsDiscreteValuationRing.not_a_field R) (le_antisymm h bot_le)
  obtain ⟨d, hd⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hϖ
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] at hd
  have hd0 : 0 < d := by
    by_contra! H
    have hJtop : J = ⊤ := by simpa [Nat.eq_zero_of_le_zero H] using hd
    have hJle : J ≤ maximalIdeal S :=
      (IsAdicComplete.le_jacobson_bot J).trans
        (sInf_le ⟨bot_le, maximalIdeal.isMaximal S⟩)
    exact (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (hJtop ▸ hJle))
  letI : IsAdicComplete ((maximalIdeal S) ^ d) S := hd ▸ inferInstance
  exact complete_of_ideal_pow _ d hd0

private theorem residue_bijective_of_finite
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.IsIntegral R S] :
    Function.Bijective (algebraMap (ResidueField R) (ResidueField S)) := by
  letI : Algebra.IsIntegral S (ResidueField S) :=
    Algebra.isIntegral_of_surjective (IsLocalRing.residue_surjective (R := S))
  letI : Algebra.IsIntegral R (ResidueField S) := Algebra.IsIntegral.trans (R := R) S
  letI : Algebra.IsIntegral (ResidueField R) (ResidueField S) :=
    Algebra.IsIntegral.tower_top (R := R)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral


private theorem principal_digit
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    {π : R} (hπ : (maximalIdeal R) = Ideal.span {π}) (n : ℕ)
    (P : R[X]) (hP : ∀ i, P.coeff i ∈ maximalIdeal R ^ n)
    (hP' : ∃ i > 0, P.coeff i ∉ maximalIdeal R ^ (n + 1))
    (x : R) (hx : x ∈ maximalIdeal R ^ n) :
    ∃ t : R, P.eval t - x ∈ maximalIdeal R ^ (n + 1) := by
  let q := residue R
  have hD : C (π ^ n) ∣ P := by
    rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span]
    apply (Ideal.mem_map_C_iff).mpr
    simpa only [hπ, Ideal.span_singleton_pow] using hP
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨a, ha⟩ : π ^ n ∣ x := by
    simpa only [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hx
  have hp : (Q.map q).natDegree ≠ 0 := by
    obtain ⟨i, hi, hbad⟩ := hP'
    intro hz
    apply hbad
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      (p := Q.map q) (show (Q.map q).natDegree < i by omega)
    rw [Polynomial.coeff_map] at hzero
    have hm := (Ideal.Quotient.eq_zero_iff_mem).mp hzero
    rw [hQ, Polynomial.coeff_C_mul, pow_succ]
    exact Ideal.mul_mem_mul (by simpa [hπ, Ideal.span_singleton_pow] using dvd_refl (π ^ n)) hm
  obtain ⟨r, hr⟩ := IsAlgClosed.eval_surjective hp (q a)
  obtain ⟨t, rfl⟩ := residue_surjective (R := R) r
  refine ⟨t, ?_⟩
  rw [hQ, eval_mul, eval_C, ha, ← mul_sub, pow_succ]
  apply Ideal.mul_mem_mul
  · rw [hπ, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  · apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, sub_eq_zero]
    change (Q.map q).eval (q t) = q a at hr
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
    exact hr

private theorem lift_norm_units
    {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    [IsHausdorff I R] [IsPrecomplete J S]
    (N : S →* R) (d : ℕ)
    (hmod : ∀ n a b, a - b ∈ J ^ (d * n) → N a - N b ∈ I ^ n)
    (x : R) (u₁ : Sˣ) (h₁ : N u₁ - x ∈ I)
    (hstep : ∀ n : ℕ, ∀ u : Sˣ, N u - x ∈ I ^ (n + 1) →
      ∃ v : Sˣ, (v : S) - u ∈ J ^ (n + 1) ∧ N v - x ∈ I ^ (n + 2)) :
    ∃ u : S, N u = x := by
  classical
  let f (n : ℕ) : {u : Sˣ // N u - x ∈ I ^ (n + 1)} :=
    Nat.rec (motive := fun n => {u : Sˣ // N u - x ∈ I ^ (n + 1)})
      ⟨u₁, by simpa using h₁⟩
      (fun n u => ⟨(hstep n u.1 u.2).choose, (hstep n u.1 u.2).choose_spec.2⟩) n
  let a (n : ℕ) : S := (f n).1
  have ha (n : ℕ) : N (a n) - x ∈ I ^ (n + 1) := (f n).2
  have hs (n : ℕ) : a (n + 1) - a n ∈ J ^ (n + 1) := by
    exact (hstep n (f n).1 (f n).2).choose_spec.1
  have hc : ∀ {m n}, m ≤ n → a m ≡ a n [SMOD (J ^ m • ⊤ : Submodule S S)] := by
    intro m n hm
    induction n, hm using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
      exact (Ideal.pow_le_pow_right (by omega : m ≤ n + 1)) (by
        simpa only [neg_sub] using (J ^ (n + 1)).neg_mem (hs n))
  obtain ⟨u, hu⟩ := IsPrecomplete.prec' (I := J) a hc
  refine ⟨u, (IsHausdorff.eq_iff_smodEq (I := I)).mpr (fun n => ?_)⟩
  let m := d * n + n
  have hmem : a m - u ∈ J ^ (d * n) := by
    have h := hu m
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at h
    exact (Ideal.pow_le_pow_right (Nat.le_add_right _ _)) h
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  have h := (I ^ n).sub_mem
    ((Ideal.pow_le_pow_right (by dsimp [m]; omega : n ≤ m + 1)) (ha m))
    (hmod n _ _ hmem)
  rw [show (N (a m) - x) - (N (a m) - N u) = N u - x by ring] at h
  exact h


private theorem map_maximalIdeal_eq
    (R K E S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed (ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R S] [Algebra S E] [IsScalarTower R S E] [IsFractionRing S E]
    [IsIntegralClosure S R E] [Module.Finite R S] [FaithfulSMul R S]
    [IsLocalHom (algebraMap R S)] :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ^ Module.finrank K E := by
  classical
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R E
  have hb := residue_bijective_of_finite (R := R) (S := S)
  have hR := IsDiscreteValuationRing.not_a_field R
  have hS := IsDiscreteValuationRing.not_a_field S
  have hJ : (maximalIdeal R).map (algebraMap R S) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
    exact fun h => hR (le_antisymm h bot_le)
  have hI : (maximalIdeal R).inertiaDeg' (maximalIdeal S) = 1 := by
    rw [Ideal.inertiaDeg'_algebraMap]
    exact (LinearEquiv.ofBijective (Algebra.linearMap (ResidueField R) (ResidueField S))
      hb).finrank_eq.symm.trans (Module.finrank_self _)
  have he := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing S K E hR
  rw [hI, mul_one] at he
  obtain ⟨J, hcop, hfac⟩ := Ideal.eq_prime_pow_mul_coprime hJ (maximalIdeal S)
  have htop : J = ⊤ := by
    by_contra h
    exact (maximalIdeal.isMaximal S).ne_top
      (le_antisymm le_top (hcop ▸ sup_le le_rfl (IsLocalRing.le_maximalIdeal h)))
  simpa [htop, ← IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hJ
    (Ideal.IsMaximal.isPrime (maximalIdeal.isMaximal S)) hS, he] using hfac


private theorem norm_units_of_digits
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsHausdorff (maximalIdeal R) R] [IsPrecomplete (maximalIdeal S) S]
    (N : S →* R) (d : ℕ)
    (hmod : ∀ n a b, a - b ∈ maximalIdeal S ^ (d * n) →
      N a - N b ∈ maximalIdeal R ^ n)
    (x : R) (u₁ : Sˣ) (h₁ : N u₁ - x ∈ maximalIdeal R)
    (hdigit : ∀ n > 0, ∀ z ∈ maximalIdeal R ^ n,
      ∃ a : S, a ∈ maximalIdeal S ^ n ∧ N (1 + a) - 1 - z ∈ maximalIdeal R ^ (n + 1)) :
    ∃ u : S, N u = x := by
  apply lift_norm_units _ _ N d hmod x u₁ h₁
  intro n u hu
  let J := maximalIdeal R
  let U := Units.map N u
  let z := (x - N u) * ↑U⁻¹
  have hz : z ∈ J ^ (n + 1) := by
    refine (J ^ (n + 1)).mul_mem_right _ ?_
    simpa only [neg_sub] using (J ^ (n + 1)).neg_mem hu
  obtain ⟨a, ha, ha'⟩ := hdigit (n + 1) (by omega) z hz
  have ha₀ : a ∈ maximalIdeal S :=
    Ideal.pow_le_self (by omega : n + 1 ≠ 0) ha
  have ha₁ : IsUnit (1 + a) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro h
    exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal S).ne_top (by
      simpa using (maximalIdeal S).sub_mem h ha₀)
  obtain ⟨v, hv⟩ := ha₁
  refine ⟨u * v, ?_, ?_⟩
  · simp only [Units.val_mul, hv, mul_add, mul_one, add_sub_cancel_left]
    exact (maximalIdeal S ^ (n + 1)).mul_mem_left _ ha
  · simp only [Units.val_mul, _root_.map_mul, hv]
    have h := (J ^ (n + 2)).mul_mem_left (N u) ha'
    have huh : N u * ↑U⁻¹ = 1 := U.mul_inv
    dsimp [z] at h
    rw [mul_sub, mul_sub, mul_one, mul_left_comm (N u), huh, mul_one] at h
    simpa only [sub_sub_sub_cancel_right] using h

end

section

open IsLocalRing Ideal

private theorem norm_poly_coeff
    {G S : Type*} [Fintype G] [CommRing S] (b : G → S) (i : ℕ) :
    (∏ g, (1 + C (b g) * (X : S[X]))).coeff i =
      MvPolynomial.aeval b (MvPolynomial.esymm G S i) := by
  classical
  rw [Finset.prod_one_add]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_const, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.powersetCard_eq_filter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t.card = i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem trace_controls_coeff
    {G R S : Type*} [Fintype G] [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (a : G → S) (T : ℕ → R)
    (hT : ∀ j, algebraMap R S (T j) = ∑ g, a g ^ j)
    (P : R[X]) (hP : P.map (algebraMap R S) = ∏ g, (1 + C (a g) * X))
    (hinj : Function.Injective (algebraMap R S))
    (i : ℕ) (hi : IsUnit (i : R))
    (hTi : ∀ j, 0 < j → j ≤ i → T j ∈ I) : P.coeff i ∈ I := by
  classical
  have hc (j : ℕ) : algebraMap R S (P.coeff j) =
      MvPolynomial.aeval a (MvPolynomial.esymm G S j) := by
    rw [← Polynomial.coeff_map, hP, norm_poly_coeff]
  have hE :
      (i : R) * P.coeff i = (-1 : R) ^ (i + 1) *
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal i with t.1 < i,
          (-1 : R) ^ t.1 * P.coeff t.1 * T t.2 := by
    apply hinj
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hc, hT]
    have h := congrArg (MvPolynomial.aeval a) (MvPolynomial.mul_esymm_eq_sum G S i)
    simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, MvPolynomial.psum,
      MvPolynomial.aeval_X] using h
  have hm : (i : R) * P.coeff i ∈ I := by
    rw [hE]
    apply I.mul_mem_left
    apply I.sum_mem
    intro t ht
    obtain ⟨he, hl⟩ := Finset.mem_filter.mp ht
    have he' := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    exact I.mul_mem_left _ (hTi _ (by omega) (by omega))
  exact (Ideal.unit_mul_mem_iff_mem _ hi).mp hm


private theorem lift_orbit_polynomial
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Fintype G] [MulSemiringAction G S] [Algebra.IsInvariant R S G]
    (a : S) :
    ∃ P : R[X], P.map (algebraMap R S) = ∏ g : G, (1 + C (g • a) * X) := by
  classical
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro n
  apply Algebra.IsInvariant.isInvariant (G := G)
  intro g
  rw [← Polynomial.coeff_smul]
  have h (j : G) :
      j • (1 + C a * X : S[X]) = 1 + C (j • a) * X := by
    simp [smul_add, smul_mul']
  simp_rw [← h]
  rw [Finset.smul_prod_perm]

private theorem orbit_coeff_specs
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype G]
    (b : G → S) (q : R[X])
    (hq : q.map (algebraMap R S) = ∏ g, (1 + C (b g) * X))
    (h : Function.Injective (algebraMap R S)) :
    (q - 1).coeff 0 = 0 ∧
    algebraMap R S ((q - 1).coeff 1) = ∑ g, b g ∧
    (∀ d > Fintype.card G, (q - 1).coeff d = 0) ∧
    (0 < Fintype.card G → algebraMap R S ((q - 1).coeff (Fintype.card G)) = ∏ g, b g) := by
  classical
  have hc (d : ℕ) : algebraMap R S (q.coeff d) =
      MvPolynomial.aeval b (MvPolynomial.esymm G S d) := by
    rw [← Polynomial.coeff_map, hq, norm_poly_coeff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply h
    simp [hc, MvPolynomial.esymm_zero]
  · simp [hc, Polynomial.coeff_one, MvPolynomial.esymm_one]
  · intro d hd
    apply h
    have he : Finset.powersetCard d (Finset.univ : Finset G) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hd)
    simp [hc, Polynomial.coeff_one, (show d ≠ 0 by omega), MvPolynomial.esymm, he]
  · intro hd
    have he : Finset.powersetCard (Fintype.card G) (Finset.univ : Finset G) = {Finset.univ} := by
      convert Finset.powersetCard_self (Finset.univ : Finset G) using 1
      simp
    simp [hc, Polynomial.coeff_one, (show Fintype.card G ≠ 0 by omega),
      MvPolynomial.esymm, he]


section
variable {R S G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Fintype G]
    (f : G → S ≃ₐ[R] S) (N : S →* R)
    (hN : ∀ x, algebraMap R S (N x) = ∏ g, f g x)
    (d : ℕ)
    (hram : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ^ d)

include hram in
private theorem mem_down (k : ℕ) (x : R) :
    algebraMap R S x ∈ maximalIdeal S ^ (d * k) ↔ x ∈ maximalIdeal R ^ k := by
  rw [pow_mul, ← hram, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

private theorem map_preserves (g : G) (k : ℕ) {x : S} (hx : x ∈ maximalIdeal S ^ k) :
    f g x ∈ maximalIdeal S ^ k := by
  have h := Ideal.mem_map_of_mem (f g).toRingHom hx
  rw [Ideal.map_pow] at h
  have hmap := IsLocalRing.map_ringEquiv_maximalIdeal (f g).toRingEquiv
  change map (f g).toRingEquiv.toRingHom (maximalIdeal S) = maximalIdeal S at hmap
  rwa [hmap] at h

include hN hram in
private theorem norm_congr (k : ℕ) (x y : S) (h : x - y ∈ maximalIdeal S ^ (d * k)) :
    N x - N y ∈ maximalIdeal R ^ k := by
  apply (mem_down d hram k _).mp
  rw [map_sub, hN, hN, ← Ideal.Quotient.eq]
  simp only [map_prod]
  refine Finset.prod_congr rfl (fun g _ => Ideal.Quotient.eq.mpr ?_)
  rw [← map_sub]
  exact map_preserves f g _ h

include hN hram in
private theorem norm_uniformizer (hd : Fintype.card G = d)
    {ϖ : S} (hϖ : Irreducible ϖ) : Irreducible (N ϖ) := by
  have hspan : Ideal.span ({algebraMap R S (N ϖ)} : Set S) = maximalIdeal S ^ d := by
    rw [hN, ← Ideal.prod_span_singleton, ← hd]
    calc
      (∏ g, Ideal.span {f g ϖ}) = ∏ _g : G, maximalIdeal S := by
        apply Finset.prod_congr rfl
        intro g _
        rw [← Set.image_singleton, ← Ideal.map_span, ← hϖ.maximalIdeal_eq]
        exact IsLocalRing.map_ringEquiv_maximalIdeal (f g).toRingEquiv
      _ = _ := by simp
  have heq : Ideal.span ({N ϖ} : Set R) = maximalIdeal R := by
    apply Ideal.map_injective_of_faithfullyFlat (B := S)
    rw [Ideal.map_span, Set.image_singleton, hspan, hram]
  have hn : N ϖ ≠ 0 := by
    intro hz
    have h := hN ϖ
    rw [hz, map_zero] at h
    refine (Finset.prod_ne_zero_iff.mpr fun g _ hg => hϖ.ne_zero ?_) h.symm
    exact (f g).injective (hg.trans (map_zero (f g)).symm)
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hn heq.symm

private theorem norm_pow_mem {ϖ : S} (hϖ : Irreducible ϖ) (hπ : Irreducible (N ϖ))
    (k : ℕ) (a : S) (ha : a ∈ maximalIdeal S ^ k) : N a ∈ maximalIdeal R ^ k := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private theorem norm_pow_exact {ϖ : S} (hϖ : Irreducible ϖ) (hπ : Irreducible (N ϖ))
    (k : ℕ) : ∃ a ∈ maximalIdeal S ^ k, N a ∉ maximalIdeal R ^ (k + 1) := by
  refine ⟨ϖ ^ k, Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) k, ?_⟩
  rw [map_pow, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow, hπ.addVal_pow]
  push_cast
  exact_mod_cast Nat.not_succ_le_self k

end

set_option maxHeartbeats 1200000 in
private theorem prime_norm_surjective
    (p : ℕ) [Fact p.Prime]
    (R K E : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (hd : Module.finrank K E = p) :
    Function.Surjective (Algebra.norm K (S := E)) := by
  classical
  letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq' rfl
  let S := integralClosure R E
  letI : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R K E S
  letI : IsDiscreteValuationRing S := integral_extension_dvr R K E S
  have hRE : Function.Injective (algebraMap R E) :=
    (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  letI : Module.IsTorsionFree R E :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hRE (by simpa using hr)) id)
  letI : Module.Free R S := IsIntegralClosure.module_free R K E S
  letI : Module.Finite R S := IsIntegralClosure.finite R K E S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K E
  letI : IsAdicComplete (maximalIdeal S) S := integral_extension_complete (R := R)
  letI : IsLocalHom (algebraMap R S) := Algebra.IsIntegral.isLocalHom R S
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hram : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ^ p := by
    rw [map_maximalIdeal_eq R K E S, hd]
  let N := Algebra.intNorm R S
  let T := Algebra.intTrace R S
  let G := E ≃ₐ[K] E
  let f := galRestrict R K E S
  have hcard : Fintype.card G = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
  have hK (x : S) : Algebra.norm K (algebraMap S E x) = algebraMap R K (N x) :=
    (Algebra.algebraMap_intNorm (K := K) (L := E) x).symm
  have hKT (x : S) : Algebra.trace K E (algebraMap S E x) = algebraMap R K (T x) :=
    (Algebra.algebraMap_intTrace (K := K) (L := E) x).symm
  have hN (x : S) : algebraMap R S (N x) = ∏ g : G, f g x := by
    apply IsFractionRing.injective S E
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K E,
      ← hK, Algebra.norm_eq_prod_automorphisms, map_prod]
    apply Finset.prod_congr
    · ext g
      simp only [Finset.mem_univ]
    · intro g _
      exact (algebraMap_galRestrict_apply R g x).symm
  have hT (x : S) : algebraMap R S (T x) = ∑ g : G, f g x := by
    apply IsFractionRing.injective S E
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K E,
      ← hKT, trace_eq_sum_automorphisms, map_sum]
    apply Finset.sum_congr
    · ext g
      simp only [Finset.mem_univ]
    · intro g _
      exact (algebraMap_galRestrict_apply R g x).symm
  have hbase (r : R) : N (algebraMap R S r) = r ^ p := by
    apply FaithfulSMul.algebraMap_injective R S
    rw [hN, map_pow, ← hcard]
    simp only [AlgEquiv.commutes, Finset.prod_const, Finset.card_univ]
  letI : MulSemiringAction G S := IsIntegralClosure.MulSemiringAction R K E S
  letI : Algebra.IsInvariant R S G := Algebra.isInvariant_of_isGalois R K E S
  have hq (a : S) : ∃ q : R[X], q.map (algebraMap R S) =
      ∏ g : G, (1 + C (f g a) * X) := lift_orbit_polynomial (G := G) a
  let q (a : S) : R[X] := (hq a).choose
  have hq' (a : S) := (hq a).choose_spec
  let P (a : S) := q a - 1
  have hinj := FaithfulSMul.algebraMap_injective R S
  have hspec (a : S) := orbit_coeff_specs (fun g : G => f g a) (q a) (hq' a) hinj
  have hconst (a : S) : (P a).coeff 0 = 0 := (hspec a).1
  have hlin (a : S) : (P a).coeff 1 = T a :=
    hinj ((hspec a).2.1.trans (hT a).symm)
  have htop (a : S) : (P a).coeff p = N a := by
    apply hinj
    rw [← hcard]
    exact ((hspec a).2.2.2 (by rw [hcard]; exact (Fact.out : p.Prime).pos)).trans (hN a).symm
  have hdeg (a : S) (i : ℕ) (hi : p < i) : (P a).coeff i = 0 :=
    (hspec a).2.2.1 i (by rw [hcard]; exact hi)
  have heval (a : S) (t : R) : (P a).eval t = N (1 + a * algebraMap R S t) - 1 := by
    apply hinj
    rw [show P a = q a - 1 from rfl, eval_sub, eval_one, map_sub, map_one, map_sub,
      map_one, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hq', hN]
    simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_add, map_one,
      map_mul, AlgEquiv.commutes]
  have hcoeff (k n : ℕ) (hk : ∀ b ∈ maximalIdeal S ^ k, T b ∈ maximalIdeal R ^ n)
      (a : S) (ha : a ∈ maximalIdeal S ^ k) (i : ℕ) (hi : 0 < i) (hip : i < p) :
      (P a).coeff i ∈ maximalIdeal R ^ n := by
    change ((q a - 1).coeff i) ∈ _
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg hi.ne', sub_zero]
    have hu : IsUnit (i : R) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
      change residue R (i : R) ≠ 0
      intro h
      have hzero : (i : ResidueField R) = 0 := by
        simpa only [map_natCast] using h
      exact (Nat.not_le_of_lt hip)
        (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff (ResidueField R) p i).mp hzero))
    refine trace_controls_coeff (maximalIdeal R ^ n) (fun g : G => f g a)
      (fun j => T (a ^ j)) (fun j => ?_) (q a) (hq' a) hinj i hu ?_
    · simpa only [map_pow] using hT (a ^ j)
    · intro j hj _
      apply hk
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ]
      exact (maximalIdeal S ^ k).mul_mem_left _ ha
  have hmod : ∀ n a b, a - b ∈ maximalIdeal S ^ (p * n) →
      N a - N b ∈ maximalIdeal R ^ n := norm_congr f N hN p hram
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hπ : Irreducible (N ϖ) := norm_uniformizer f N hN p hram hcard hϖ
  have hstep : ∀ n > 0, ∀ z ∈ maximalIdeal R ^ n,
      ∃ a : S, a ∈ maximalIdeal S ^ n ∧
        N (1 + a) - 1 - z ∈ maximalIdeal R ^ (n + 1) := by
    intro n hn z hz
    -- Choose the first depth at which every trace contributes at order at least n.
    let good (k : ℕ) : Prop :=
      n ≤ k ∧ ∀ b ∈ maximalIdeal S ^ k, T b ∈ maximalIdeal R ^ n
    have hex : ∃ k, good k := by
      refine ⟨p * n, ?_, fun b hb => ?_⟩
      · simpa only [one_mul] using Nat.mul_le_mul_right n (Fact.out : p.Prime).one_lt.le
      · apply (mem_down p hram n _).mp
        rw [hT]
        exact (maximalIdeal S ^ (p * n)).sum_mem (fun g _ => map_preserves f g _ hb)
    let k := Nat.find hex
    have hk : good k := Nat.find_spec hex
    have ha : ∃ a ∈ maximalIdeal S ^ k,
        ∃ i > 0, (P a).coeff i ∉ maximalIdeal R ^ (n + 1) := by
      by_cases hkn : k = n
      · obtain ⟨a, ha, ha'⟩ := norm_pow_exact N hϖ hπ k
        exact ⟨a, ha, p, (Fact.out : p.Prime).pos, by simpa only [htop, hkn] using ha'⟩
      · -- Multiply a witness at the preceding depth by the base uniformizer.
        have hk₁ : n ≤ k - 1 := by have := hk.1; omega
        have hfail : ¬good (k - 1) :=
          Nat.find_min hex (show k - 1 < k by omega)
        have hb : ∃ b ∈ maximalIdeal S ^ (k - 1), T b ∉ maximalIdeal R ^ n := by
          have hh : ¬∀ b ∈ maximalIdeal S ^ (k - 1), T b ∈ maximalIdeal R ^ n :=
            fun h => hfail ⟨hk₁, h⟩
          push Not at hh
          exact hh
        obtain ⟨b, hb, hb'⟩ := hb
        let a := algebraMap R S (N ϖ) * b
        have ha : a ∈ maximalIdeal S ^ k := by
          have hm : algebraMap R S (N ϖ) ∈ maximalIdeal S ^ p := by
            rw [← hram]
            exact Ideal.mem_map_of_mem _ (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self _)
          apply Ideal.pow_le_pow_right (show k ≤ p + (k - 1) by
            have := (Fact.out : p.Prime).pos
            omega)
          rw [pow_add]
          exact Ideal.mul_mem_mul hm hb
        refine ⟨a, ha, 1, Nat.one_pos, ?_⟩
        rw [hlin]
        change T ((N ϖ) • b) ∉ _
        rw [map_smul, smul_eq_mul, hπ.maximalIdeal_eq,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ', mul_dvd_mul_iff_left hπ.ne_zero]
        simpa only [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hb'
    obtain ⟨a, ha, hpos⟩ := ha
    have hP (i : ℕ) : (P a).coeff i ∈ maximalIdeal R ^ n := by
      rcases Nat.lt_trichotomy i p with hip | rfl | hpi
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [hconst]
          exact Ideal.zero_mem _
        · exact hcoeff k n hk.2 a ha i hi hip
      · rw [htop]
        exact Ideal.pow_le_pow_right hk.1 (norm_pow_mem N hϖ hπ k a ha)
      · rw [hdeg a i hpi]
        exact Ideal.zero_mem _
    obtain ⟨t, ht⟩ := principal_digit hπ.maximalIdeal_eq n (P a) hP hpos z hz
    exact ⟨a * algebraMap R S t, (maximalIdeal S ^ n).mul_mem_right _
      (Ideal.pow_le_pow_right hk.1 ha), by simpa only [heval] using ht⟩
  have hunit (x : R) (hx : IsUnit x) : ∃ a : S, N a = x := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (residue R x) (Fact.out : p.Prime).pos
    have hr0 : r ≠ 0 := by
      intro h
      apply isUnit_iff_ne_zero.mp (hx.map (residue R))
      rw [← hr, h, zero_pow (Fact.out : p.Prime).ne_zero]
    obtain ⟨b, hb⟩ := residue_surjective (R := R) r
    have hbU : IsUnit b := IsLocalRing.notMem_maximalIdeal.mp
      (fun hm => hr0 (hb.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)))
    obtain ⟨v, rfl⟩ := hbU
    let u := Units.map (algebraMap R S).toMonoidHom v
    apply norm_units_of_digits N p hmod x u ?_ hstep
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change residue R (N (algebraMap R S v) - x) = 0
    rw [hbase, map_sub, map_pow, hb, hr, sub_self]
  have hRing (x : R) : ∃ a : S, N a = x := by
    by_cases hx : x = 0
    · use 0
      apply FaithfulSMul.algebraMap_injective R S
      rw [hx, hN, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
      obtain ⟨a, ha⟩ := hunit _ u.isUnit
      exact ⟨a * ϖ ^ n, by rw [map_mul, map_pow, ha]⟩
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  obtain ⟨aa, haa⟩ := hRing a
  obtain ⟨bb, hbb⟩ := hRing b
  refine ⟨algebraMap S E aa / algebraMap S E bb, ?_⟩
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, hK, hK, haa, hbb, ← div_eq_mul_inv]

end

private theorem tower_galois (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] :
    IsGalois K (cyclotomicTower p K) := by
  have hp : ∀ n : ℕ, (X ^ (p ^ n) - 1 : K[X]) ≠ 0 := by
    intro n
    have hn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    intro h
    have hc := congrArg (fun q : K[X] => q.coeff (p ^ n)) h
    simp [coeff_X_pow, coeff_one, (Fact.out : p.Prime).ne_zero] at hc
  have hr (n : ℕ) : (X ^ (p ^ n) - 1 : K[X]).rootSet (AlgebraicClosure K) =
      {z | z ^ (p ^ n) = 1} := by
    ext z
    simp [mem_rootSet_of_ne (hp n), sub_eq_zero]
  have he : cyclotomicTower p K =
      ⨆ n : ℕ, adjoin K ((X ^ (p ^ n) - 1 : K[X]).rootSet (AlgebraicClosure K)) := by
    rw [← adjoin_iUnion, cyclotomicTower]
    congr 1
    ext z
    simp [hr]
  rw [he]
  letI : ∀ n : ℕ, Normal K (adjoin K
      ((X ^ (p ^ n) - 1 : K[X]).rootSet (AlgebraicClosure K))) := fun n => by
    let q : K[X] := X ^ (p ^ n) - 1
    letI := IntermediateField.adjoin_rootSet_isSplittingField (p := q)
      (IsAlgClosed.splits (q.map (algebraMap K (AlgebraicClosure K))))
    exact Normal.of_isSplittingField q
  constructor <;> infer_instance

section Layers

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (e : (L ≃ₐ[K] L) ≃ₜ* Multiplicative ℤ_[p])

private noncomputable def levelMap (n : ℕ) : (L ≃ₐ[K] L) →* Multiplicative (ZMod (p ^ n)) :=
  (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp e.toMulEquiv.toMonoidHom

private theorem levelMap_ker (n : ℕ) (g : L ≃ₐ[K] L) :
    g ∈ (levelMap e n).ker ↔ ‖(e g).toAdd‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  change PadicInt.toZModPow n (e g).toAdd = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]

private theorem levelMap_surjective (n : ℕ) : Function.Surjective (levelMap e n) := by
  intro a
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective a.toAdd
  refine ⟨e.symm (Multiplicative.ofAdd (j : ℤ_[p])), ?_⟩
  apply Multiplicative.toAdd.injective
  change PadicInt.toZModPow n (e (e.symm (Multiplicative.ofAdd (j : ℤ_[p])))).toAdd = a.toAdd
  rw [e.apply_symm_apply]
  exact (map_intCast (PadicInt.toZModPow n) j).trans hj

private theorem exists_level_mem_nhds (U : Set (L ≃ₐ[K] L)) (hU : U ∈ 𝓝 1) :
    ∃ n : ℕ, ((levelMap e n).ker : Set (L ≃ₐ[K] L)) ⊆ U := by
  have hE : (fun z : ℤ_[p] => e.symm (Multiplicative.ofAdd z)) ⁻¹' U ∈ 𝓝 0 := by
    have hc : Continuous (fun z : ℤ_[p] => e.symm (Multiplicative.ofAdd z)) :=
      e.symm.toHomeomorph.continuous
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hE
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt (p := p) hr
  refine ⟨n, fun g hg => ?_⟩
  have hx : (e g).toAdd ∈ Metric.ball (0 : ℤ_[p]) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((levelMap_ker e n g).mp hg).trans_lt hn
  simpa using hb hx

private theorem level_open (n : ℕ) : IsOpen ((levelMap e n).ker : Set (L ≃ₐ[K] L)) := by
  apply (levelMap e n).ker.isOpen_of_mem_nhds (g := 1)
  let f : (L ≃ₐ[K] L) → ℤ_[p] := fun g => (e g).toAdd
  have hc : Continuous f := e.toHomeomorph.continuous
  have hb : Metric.ball (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) ∈ 𝓝 (f 1) := by
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    simpa [f, map_one] using Metric.ball_mem_nhds (0 : ℤ_[p]) (zpow_pos hp (-(n : ℤ)))
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds hb) (fun g hg => ?_)
  apply (levelMap_ker e n g).mpr
  change dist (f g) 0 < _ at hg
  rw [dist_zero_right] at hg
  exact hg.le

private noncomputable def levelGroup (n : ℕ) : ClosedSubgroup (L ≃ₐ[K] L) :=
  ⟨(levelMap e n).ker, (levelMap e n).ker.isClosed_of_isOpen (level_open e n)⟩

private noncomputable def layer (n : ℕ) : IntermediateField K L := fixedField (levelMap e n).ker

private theorem layer_fixingSubgroup (n : ℕ) :
    (layer e n).fixingSubgroup = (levelMap e n).ker :=
  InfiniteGalois.fixingSubgroup_fixedField (levelGroup e n)

private theorem layer_fin (n : ℕ) : FiniteDimensional K (layer e n) := by
  apply (InfiniteGalois.isOpen_iff_finite (layer e n)).mp
  rw [layer_fixingSubgroup]
  exact level_open e n

private theorem layer_galois (n : ℕ) : IsGalois K (layer e n) := by
  apply (InfiniteGalois.normal_iff_isGalois (layer e n)).mp
  rw [layer_fixingSubgroup]
  infer_instance

private theorem layer_degree (n : ℕ) : Module.finrank K (layer e n) = p ^ n := by
  letI := layer_fin e n
  letI := layer_galois e n
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  letI : (levelGroup e n).Normal := inferInstanceAs (levelMap e n).ker.Normal
  let b := InfiniteGalois.normalAutEquivQuotient (levelGroup e n)
  let a := QuotientGroup.quotientKerEquivOfSurjective (levelMap e n) (levelMap_surjective e n)
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (b.symm.trans a).toEquiv).trans
    (show Nat.card (ZMod (p ^ n)) = p ^ n from Nat.card_zmod _)

private theorem layer_le (n : ℕ) : layer e n ≤ layer e (n + 1) := by
  change layer e n ≤ fixedField (levelMap e (n + 1)).ker
  rw [le_iff_le, layer_fixingSubgroup]
  intro g hg
  apply (levelMap_ker e n g).mpr
  refine ((levelMap_ker e (n + 1) g).mp hg).trans ?_
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact zpow_le_zpow_right₀ hp (by omega)

private theorem mem_some_layer (x : L) : ∃ n : ℕ, x ∈ layer e n := by
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  obtain ⟨n, hn⟩ := exists_level_mem_nhds e _ (ho.mem_nhds (by simp))
  refine ⟨n, (IntermediateField.mem_fixedField_iff _ _).mpr ?_⟩
  intro g hg
  exact hn hg

private theorem dense_generator :
    DenseRange (fun n : ℕ => (e.symm (Multiplicative.ofAdd 1)) ^ n) := by
  have hd : DenseRange (fun n : ℕ => Multiplicative.ofAdd (n : ℤ_[p])) :=
    PadicInt.denseRange_natCast
  convert e.symm.surjective.denseRange.comp hd e.symm.toHomeomorph.continuous using 1
  funext n
  rw [Function.comp_apply, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ_[p]) = (n : ℤ_[p])
  exact nsmul_one _

private theorem layer_generator (n : ℕ) [IsGalois K (layer e n)] :
    ∀ g : (layer e n ≃ₐ[K] layer e n),
      g ∈ Subgroup.zpowers (AlgEquiv.restrictNormalHom (layer e n)
        (e.symm (Multiplicative.ofAdd 1))) := by
  letI := layer_fin e n
  let f : (L ≃ₐ[K] L) →* (layer e n ≃ₐ[K] layer e n) :=
    AlgEquiv.restrictNormalHom (layer e n)
  have hf : Function.Surjective f :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := layer e n) (E := L)
  have hd := hf.denseRange.comp
    (dense_generator e) (InfiniteGalois.restrictNormalHom_continuous (layer e n))
  intro g
  obtain ⟨j, hj⟩ := hd.mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton g))
  rw [Set.mem_singleton_iff] at hj
  rw [← hj, Function.comp_apply, map_pow]
  exact ⟨j, zpow_natCast _ j⟩

private theorem kummer_on_unit (p : ℕ) {K L : Type*} [Field K] [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) (x : Lˣ) :
    kummerMap p g (QuotientGroup.mk' (powMonoidHom p : Lˣ →* Lˣ).range x) =
      QuotientGroup.mk' (powMonoidHom p : Lˣ →* Lˣ).range
        (Units.map g.toRingEquiv.toMonoidHom x) := rfl

private theorem kummer_mul (p : ℕ) {K L : Type*} [Field K] [Field L] [Algebra K L]
    (g h : L ≃ₐ[K] L) (a : KummerQuotient p L) :
    kummerMap p (g * h) a = kummerMap p g (kummerMap p h a) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  simp only [kummer_on_unit]
  congr 1

private theorem kummer_one (p : ℕ) {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a : KummerQuotient p L) :
    kummerMap p (1 : L ≃ₐ[K] L) a = a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  rw [kummer_on_unit]
  congr 1

private theorem hilbert90 {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (g : E ≃ₐ[F] E)
    (hg : ∀ u, u ∈ Subgroup.zpowers g) {z : E} (hz : Algebra.norm F z = 1) :
    ∃ w : Eˣ, (w : E) / g w = z := by
  classical
  let d := orderOf g
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hd : 0 < d := hfin.orderOf_pos
  let b : Fin d ≃ (E ≃ₐ[F] E) :=
    (finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hg)
  have hb (i : Fin d) : b i = g ^ (i : ℕ) := rfl
  let a (i : ℕ) := ∏ j ∈ Finset.range i, (g ^ j) z
  have ha0 : a 0 = 1 := by simp [a]
  have ha (i : ℕ) : a (i + 1) = z * g (a i) := by
    dsimp [a]
    rw [Finset.prod_range_succ', map_prod, mul_comm]
    simp only [pow_succ', AlgEquiv.mul_apply, pow_zero, AlgEquiv.one_apply]
  have had : a d = 1 := by
    calc
      a d = ∏ i : Fin d, (g ^ (i : ℕ)) z := (Fin.prod_univ_eq_prod_range _ _).symm
      _ = ∏ σ : E ≃ₐ[F] E, σ z :=
        Fintype.prod_equiv b _ _ (fun i => congrArg (fun σ : E ≃ₐ[F] E => σ z) (hb i).symm)
      _ = 1 := by rw [← Algebra.norm_eq_prod_automorphisms F z, hz, map_one]
  let w (v : E) := ∑ i ∈ Finset.range d, a i * (g ^ i) v
  have hli : LinearIndependent E (fun i : Fin d => (b i : E → E)) :=
    (linearIndependent_monoidHom E E).comp
      (fun i => (b i).toRingEquiv.toMonoidHom) (fun i j h =>
        b.injective (AlgEquiv.ext (fun x => DFunLike.congr_fun h x)))
  obtain ⟨v, hv⟩ : ∃ v, w v ≠ 0 := by
    by_contra! h
    let i : Fin d := ⟨0, hd⟩
    have hh : ∑ j : Fin d, a j • (b j : E → E) = 0 := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Pi.zero_apply]
      exact (Fin.sum_univ_eq_sum_range (fun i => a i * (g ^ i) v) d).trans (h v)
    exact one_ne_zero (ha0.symm.trans (Fintype.linearIndependent_iffₛ.mp hli (fun j => a j) 0 (by simpa using hh) i))
  have hgv : g (w v) ≠ 0 := by
    intro hq
    exact hv (g.injective (hq.trans g.map_zero.symm))
  refine ⟨Units.mk0 (w v) hv, (div_eq_iff hgv).mpr ?_⟩
  change w v = z * g (w v)
  let f (i : ℕ) := a i * (g ^ i) v
  have hf0 : f 0 = v := by simp [f, ha0]
  have hfd : f d = v := by
    change a d * (g ^ orderOf g) v = v
    rw [had, pow_orderOf_eq_one, AlgEquiv.one_apply, one_mul]
  have hf (i : ℕ) : f (i + 1) = z * g (f i) := by
    change a (i + 1) * (g ^ (i + 1)) v = z * g (a i * (g ^ i) v)
    rw [ha, pow_succ', AlgEquiv.mul_apply, map_mul, mul_assoc]
  change (∑ i ∈ Finset.range d, f i) = z * g (∑ i ∈ Finset.range d, f i)
  rw [map_sum, Finset.mul_sum]
  simp_rw [← hf]
  calc
    (∑ i ∈ Finset.range d, f i) = (∑ i ∈ Finset.range d, f i) + f d - f 0 := by
      rw [hfd, hf0, add_sub_cancel_right]
    _ = ∑ i ∈ Finset.range d, f (i + 1) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_sub_cancel_right]


set_option maxHeartbeats 800000 in
private theorem solve_at_generator
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (b : KummerQuotient p L) :
    ∃ a : KummerQuotient p L,
      b = kummerMap p (e.symm (Multiplicative.ofAdd 1)) a / a := by
  let q := QuotientGroup.mk' (powMonoidHom p : Lˣ →* Lˣ).range
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ b
  obtain ⟨n, hx⟩ := mem_some_layer e (x : L)
  let A := layer e n
  let B := layer e (n + 1)
  have hAB : A ≤ B := layer_le e n
  let i := IntermediateField.inclusion hAB
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun t => (i.commutes t).symm
  letI : FiniteDimensional K A := layer_fin e n
  letI : FiniteDimensional K B := layer_fin e (n + 1)
  letI : IsGalois K B := layer_galois e (n + 1)
  let g := e.symm (Multiplicative.ofAdd 1)
  let gb := AlgEquiv.restrictNormalHom B g
  have hgen : ∀ t, t ∈ Subgroup.zpowers gb := layer_generator e (n + 1)
  letI : IsCyclic (B ≃ₐ[K] B) := ⟨⟨gb, hgen⟩⟩
  have hd : Module.finrank A B = p := by
    have hm := Module.finrank_mul_finrank K A B
    change Module.finrank K (layer e n) * Module.finrank A B =
      Module.finrank K (layer e (n + 1)) at hm
    rw [layer_degree, layer_degree, pow_succ] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) hm
  let x₀ : A := ⟨x, hx⟩
  letI : IsGalois K A := layer_galois e n
  letI : IsGalois A B := IsGalois.tower_top_of_isGalois K A B
  letI : FiniteDimensional A B := FiniteDimensional.right K A B
  letI : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' rfl
  let S := integralClosure R A
  letI : IsFractionRing S A := IsIntegralClosure.isFractionRing_of_finite_extension R K A S
  letI : IsDiscreteValuationRing S := integral_extension_dvr R K A S
  have hRA : Function.Injective (algebraMap R A) :=
    (algebraMap K A).injective.comp (IsFractionRing.injective R K)
  letI : Module.IsTorsionFree R A :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hRA (by simpa using hr)) id)
  letI : Module.Free R S := IsIntegralClosure.module_free R K A S
  letI : Module.Finite R S := IsIntegralClosure.finite R K A S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K A
  letI : IsAdicComplete (IsLocalRing.maximalIdeal S) S := integral_extension_complete (R := R)
  letI : IsLocalHom (algebraMap R S) := Algebra.IsIntegral.isLocalHom R S
  letI : IsAlgClosed (IsLocalRing.ResidueField S) :=
    by
      apply IsAlgClosed.of_exists_root
      intro f hf hf'
      let q := algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)
      have hq : Function.Bijective q := residue_bijective_of_finite
      obtain ⟨g, hg⟩ := Polynomial.map_surjective q hq.2 f
      have h₀ : g.degree ≠ 0 := by
        intro h
        apply (Polynomial.degree_pos_of_irreducible hf').ne'
        rw [← hg, Polynomial.degree_map_eq_of_injective hq.1, h]
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g h₀
      exact ⟨q t, by
        change g.eval t = 0 at ht
        rw [← hg, Polynomial.eval_map, Polynomial.eval₂_at_apply, ht, map_zero]⟩
  letI : CharP (IsLocalRing.ResidueField S) p :=
    (Algebra.charP_iff (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) p).mp inferInstance
  obtain ⟨y, hyA⟩ := prime_norm_surjective p S A B hd x₀
  have hy : Algebra.norm K y = Algebra.norm K x₀ := by
    rw [← Algebra.norm_norm (S := A), hyA]
  have hx₀ : x₀ ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
  have hy₀ : y ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr hx₀) (hy.symm.trans (by rw [h, Algebra.norm_zero]))
  let z : B := i x₀ / y ^ p
  have hz : Algebra.norm K z = 1 := by
    have hnx : Algebra.norm K (i x₀) = Algebra.norm K x₀ ^ p := by
      change Algebra.norm K (algebraMap A B x₀) = _
      rw [← Algebra.norm_norm (S := A), Algebra.norm_algebraMap, hd, map_pow]
    rw [show z = i x₀ / y ^ p from rfl, div_eq_mul_inv, map_mul, Algebra.norm_inv,
      map_pow, hy, hnx, ← div_eq_mul_inv]
    exact div_self (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hx₀))
  obtain ⟨w, hw⟩ := hilbert90 gb hgen hz
  let m : Bˣ →* Lˣ := Units.map B.val.toRingHom.toMonoidHom
  let v : Lˣ := m (Units.mk0 y hy₀)
  have he : x = m w / Units.map g.toRingEquiv.toMonoidHom (m w) * v ^ p := by
    apply Units.ext
    have hh := congrArg (algebraMap B L) hw
    change algebraMap B L ((w : B) / gb w) = algebraMap B L (i x₀ / y ^ p) at hh
    have comm := AlgEquiv.restrictNormal_commutes g B (w : B)
    change algebraMap B L (gb w) = g (algebraMap B L (w : B)) at comm
    rw [map_div₀, map_div₀, map_pow, comm] at hh
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_map]
    change (x : L) = (algebraMap B L (w : B) /
      g (algebraMap B L (w : B))) * algebraMap B L y ^ p
    rw [hh]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ ((algebraMap B L).injective.ne hy₀))).symm
  have hv : q (v ^ p) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨v, rfl⟩
  refine ⟨q ((m w)⁻¹), ?_⟩
  rw [kummer_on_unit]
  change q x = _
  letI : CommGroup (KummerQuotient p L) := QuotientGroup.Quotient.commGroup _
  rw [he, map_mul, hv]
  change q (m w / Units.map g.toRingEquiv.toMonoidHom (m w)) * 1 =
    q (Units.map g.toRingEquiv.toMonoidHom ((m w)⁻¹)) / q ((m w)⁻¹)
  simp [_root_.map_div, div_eq_mul_inv, mul_comm]

private theorem kummer_continuous (p : ℕ) {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [TopologicalSpace (KummerQuotient p L)]
    (a : KummerQuotient p L) :
    Continuous (fun g : L ≃ₐ[K] L => kummerMap p g a) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
  rw [continuous_iff_continuousAt]
  intro g
  apply (continuousAt_const (y := kummerMap p g
    (QuotientGroup.mk' (powMonoidHom p : Lˣ →* Lˣ).range u))).congr
  have hs := stabilizer_isOpen_of_isIntegral (K := K) (u : L)
  have hc : Continuous (fun h : L ≃ₐ[K] L => g⁻¹ * h) := continuous_const.mul continuous_id
  have h_nhds : (fun h : L ≃ₐ[K] L => g⁻¹ * h) ⁻¹'
      (MulAction.stabilizer (L ≃ₐ[K] L) (u : L) : Set (L ≃ₐ[K] L)) ∈ 𝓝 g :=
    hc.continuousAt.preimage_mem_nhds (hs.mem_nhds (by simp))
  filter_upwards [h_nhds] with h hh
  have hfix : g⁻¹ (h (u : L)) = u := hh
  have he : g (u : L) = h (u : L) := by
    calc
      g (u : L) = g (g.symm (h (u : L))) := congrArg g hfix.symm
      _ = _ := g.apply_symm_apply _
  simp only [kummer_on_unit]
  congr 1
  exact Units.ext he

end Layers

end OMA.Mo261680

open OMA.Mo261680 in
theorem OMA.solution : type_of% @OMA.S_mo_261680.main := by
  intro p hp R K _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro he c hc hmul
  let L := cyclotomicTower p K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  letI : IsGalois K L := tower_galois p K
  letI : TopologicalSpace (KummerQuotient p L) := ⊥
  letI : CommGroup (KummerQuotient p L) := QuotientGroup.Quotient.commGroup _
  letI : DiscreteTopology (KummerQuotient p L) := ⟨rfl⟩
  obtain ⟨e⟩ := he
  let g := e.symm (Multiplicative.ofAdd 1)
  obtain ⟨a, ha⟩ := solve_at_generator e R (c g)
  change c g = kummerMap p g a / a at ha
  refine ⟨a, ?_⟩
  have hc1 : c 1 = 1 := by
    have h := hmul 1 1
    rw [one_mul, kummer_one] at h
    have hm : c 1 * c 1 = c 1 * (1 : KummerQuotient p L) :=
      h.symm.trans (mul_one (c 1)).symm
    exact mul_left_cancel hm
  have hpower : ∀ n : ℕ, c (g ^ n) = kummerMap p (g ^ n) a / a := by
    intro n
    induction n with
    | zero => simp [hc1, kummer_one]
    | succ n ih =>
      rw [pow_succ, hmul, ih, ha, _root_.map_div, kummer_mul]
      generalize kummerMap p (g ^ n) a = x
      generalize kummerMap p (g ^ n) (kummerMap p g a) = y
      exact div_mul_div_cancel' x a y
  have hc' : Continuous c := hc
  have hd : Continuous (fun h : L ≃ₐ[K] L => kummerMap p h a / a) :=
    (continuous_of_discreteTopology (f := fun b : KummerQuotient p L => b / a)).comp
      (kummer_continuous p a)
  exact congrFun ((dense_generator e).equalizer hc' hd (funext hpower))
