import OMAStatements.S_mo_244099
import Mathlib

/-!
# Quotients of Dedekind domains

Proof of the intrinsic characterization of quotients of Dedekind domains:
a commutative ring `R` is isomorphic to `D ⧸ I` for a Dedekind domain `D` and an ideal `I`
if and only if either `R` is itself a Dedekind domain, or `R` is an Artinian principal ideal
ring whose residue fields have identical countable powers `|R ⧸ m|^ℵ₀ = |R ⧸ n|^ℵ₀`.
-/

namespace MO244099

open OMA.S_mo_244099
open scoped Cardinal

universe u

/-! ## Section 1: Forward direction -/

section Forward

/-- Cardinality of a DVR is bounded by the countable power of its residue field cardinality. -/
lemma card_le_residue_pow_aleph0 (V : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] :
    Cardinal.mk V ≤
      Cardinal.mk (V ⧸ IsLocalRing.maximalIdeal V) ^ Cardinal.aleph0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hmax : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  let mkQ := Ideal.Quotient.mk (IsLocalRing.maximalIdeal V)
  let sec : (V ⧸ IsLocalRing.maximalIdeal V) → V :=
    fun r => Classical.choose (Ideal.Quotient.mk_surjective r)
  have hsec : ∀ r, mkQ (sec r) = r :=
    fun r => Classical.choose_spec (Ideal.Quotient.mk_surjective r)
  have hdvd_sub : ∀ x : V, ϖ ∣ (x - sec (mkQ x)) := by
    intro x
    have hmem : x - sec (mkQ x) ∈ IsLocalRing.maximalIdeal V := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hsec, sub_self]
    have hmem' : x - sec (mkQ x) ∈ Ideal.span {ϖ} := hmax ▸ hmem
    exact Ideal.mem_span_singleton.mp hmem'
  let next : V → V := fun x => Classical.choose (hdvd_sub x)
  have hnext : ∀ x : V, x - sec (mkQ x) = ϖ * next x :=
    fun x => Classical.choose_spec (hdvd_sub x)
  let digits : V → ℕ → (V ⧸ IsLocalRing.maximalIdeal V) :=
    fun x k => mkQ (next^[k] x)
  have hdigits_inj : Function.Injective digits := by
    intro x y hxy
    have hpow : ∀ n : ℕ, ϖ ^ n ∣ (x - y) := by
      intro n
      induction n generalizing x y with
      | zero => simp
      | succ n ih =>
        have h0 : mkQ x = mkQ y := congr_fun hxy 0
        have hxy' : digits (next x) = digits (next y) := by
          funext k
          have hk := congr_fun hxy (k + 1)
          simpa [digits, Function.iterate_succ_apply] using hk
        have hsub : x - y = ϖ * (next x - next y) := by
          have hx := hnext x
          have hy := hnext y
          rw [h0] at hx
          linear_combination hx - hy
        rw [hsub, pow_succ']
        exact mul_dvd_mul_left ϖ (ih hxy')
    by_contra hne
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hsub_ne hϖ
    have hdvd : ϖ ^ (m + 1) ∣ ϖ ^ m := (hpow (m + 1)).trans hm.dvd
    obtain ⟨c, hc⟩ := hdvd
    have h1 : ϖ ^ m * 1 = ϖ ^ m * (ϖ * c) := by
      calc ϖ ^ m * 1 = ϖ ^ m := mul_one _
        _ = ϖ ^ (m + 1) * c := hc
        _ = ϖ ^ m * (ϖ * c) := by rw [pow_succ, mul_assoc]
    have hpm_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
    have hunit : IsUnit ϖ := isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel₀ hpm_ne h1).symm⟩
    exact hϖ.not_isUnit hunit
  calc Cardinal.mk V
      ≤ Cardinal.mk (ℕ → (V ⧸ IsLocalRing.maximalIdeal V)) :=
        Cardinal.mk_le_of_injective hdigits_inj
    _ = Cardinal.mk (V ⧸ IsLocalRing.maximalIdeal V) ^ Cardinal.aleph0 := by
        simp

/-- In a Dedekind domain, all nonzero maximal ideals have compatible residue cardinals. -/
lemma dedekind_compatible_residue_cardinals (D : Type u) [CommRing D] [IsDedekindDomain D]
    {P Q : Ideal D} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hP0 : P ≠ ⊥) (hQ0 : Q ≠ ⊥) :
    Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0 = Cardinal.mk (D ⧸ Q) ^ Cardinal.aleph0 := by
  have hle : ∀ {M N : Ideal D}, M.IsMaximal → N.IsMaximal → M ≠ ⊥ →
      Cardinal.mk (D ⧸ N) ^ Cardinal.aleph0 ≤ Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0 := by
    intro M N hM hN hM0
    have : M.IsPrime := hM.isPrime
    have : IsDiscreteValuationRing (Localization.AtPrime M) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hM0 _
    have hinj : Function.Injective (algebraMap D (Localization.AtPrime M)) :=
      IsLocalization.injective (Localization.AtPrime M) M.primeCompl_le_nonZeroDivisors
    have hD_le : Cardinal.mk D ≤ Cardinal.mk (Localization.AtPrime M) :=
      Cardinal.mk_le_of_injective hinj
    have hres_equiv :
        (D ⧸ M) ≃+* (Localization.AtPrime M ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime M)) :=
      IsLocalization.AtPrime.equivQuotMaximalIdeal M (Localization.AtPrime M)
    have hV_le : Cardinal.mk (Localization.AtPrime M) ≤
        Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0 := by
      calc Cardinal.mk (Localization.AtPrime M)
          ≤ Cardinal.mk
              (Localization.AtPrime M ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^
              Cardinal.aleph0 :=
            card_le_residue_pow_aleph0 (Localization.AtPrime M)
        _ = Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0 := by
            rw [Cardinal.mk_congr hres_equiv.toEquiv.symm]
    have hN_le : Cardinal.mk (D ⧸ N) ≤ Cardinal.mk D :=
      Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective
    have h1 : Cardinal.mk (D ⧸ N) ≤ Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0 :=
      (hN_le.trans hD_le).trans hV_le
    calc Cardinal.mk (D ⧸ N) ^ Cardinal.aleph0
        ≤ (Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right h1
      _ = Cardinal.mk (D ⧸ M) ^ (Cardinal.aleph0 * Cardinal.aleph0) := by
          rw [← Cardinal.power_mul]
      _ = Cardinal.mk (D ⧸ M) ^ Cardinal.aleph0 := by
          rw [Cardinal.mul_eq_self (le_refl _)]
  exact le_antisymm (hle hQ hP hQ0) (hle hP hQ hP0)

/-- Any quotient of a ring by a principal ideal ring quotient inherits PIR. -/
lemma isPrincipalIdealRing_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsPrincipalIdealRing A] (f : A →+* B) (hf : Function.Surjective f) :
    IsPrincipalIdealRing B := by
  refine ⟨fun J => ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (J.comap f)
  refine ⟨⟨f a, ?_⟩⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ Ideal.span {a} := by
      change x ∈ Submodule.span A {a}
      rw [← ha]
      exact hy
    rw [Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    exact ⟨f c, map_mul f a c⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have ha_mem : a ∈ J.comap f := by
      rw [ha]
      exact Ideal.subset_span (Set.mem_singleton a)
    exact ha_mem

/-- A finite product of principal ideal rings is a principal ideal ring. -/
lemma isPrincipalIdealRing_pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, IsPrincipalIdealRing (A i)] :
    IsPrincipalIdealRing (∀ i, A i) := by
  classical
  refine ⟨fun J => ?_⟩
  let Ji : ∀ i, Ideal (A i) := fun i => J.map (Pi.evalRingHom A i)
  have hgen : ∀ i, ∃ a : A i, Ji i = Ideal.span {a} := fun i =>
    (IsPrincipalIdealRing.principal (Ji i)).principal
  let g : ∀ i, A i := fun i => Classical.choose (hgen i)
  have hg : ∀ i, Ji i = Ideal.span {g i} := fun i => Classical.choose_spec (hgen i)
  refine ⟨⟨g, ?_⟩⟩
  apply le_antisymm
  · intro x hx
    have hcoeff : ∀ i, ∃ c : A i, x i = g i * c := by
      intro i
      have hmem : x i ∈ Ideal.span {g i} := by
        rw [← hg i]
        exact Ideal.mem_map_of_mem _ hx
      exact Ideal.mem_span_singleton.mp hmem
    rw [Ideal.mem_span_singleton]
    refine ⟨fun i => Classical.choose (hcoeff i), ?_⟩
    funext i
    exact Classical.choose_spec (hcoeff i)
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsingle : ∀ i, Pi.single i (g i) ∈ J := by
      intro i
      have hgi : g i ∈ Ji i := by
        rw [hg i]
        exact Ideal.subset_span (Set.mem_singleton (g i))
      rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval i)] at hgi
      obtain ⟨y, hyJ, hyi⟩ := hgi
      have heq : Pi.single i (g i) = Pi.single i (1 : A i) * y := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same]
          exact hyi.symm
        · simp [Pi.single_eq_of_ne hji]
      rw [heq]
      exact J.mul_mem_left _ hyJ
    have hg_sum : g = ∑ i : ι, Pi.single i (g i) := by
      funext j
      simp [Finset.sum_apply]
    rw [hg_sum]
    exact J.sum_mem fun i _ => hsingle i

/-- For a nonzero prime `P` of a Dedekind domain `D`, `D ⧸ P^k` is a PIR. -/
lemma dedekind_quot_prime_pow_pir (D : Type u) [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (k : ℕ) :
    IsPrincipalIdealRing (D ⧸ P ^ k) := by
  have : P.IsPrime := hP
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hP0 _
  let φ : D →+* Localization.AtPrime P ⧸
      (Ideal.map (algebraMap D (Localization.AtPrime P)) (P ^ k)) :=
    (Ideal.Quotient.mk _).comp (algebraMap D (Localization.AtPrime P))
  have hker : RingHom.ker φ = P ^ k := by
    ext x
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hPmax : P.IsMaximal := hP.isMaximal hP0
    constructor
    · intro hx
      rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)] at hx
      obtain ⟨⟨⟨y, hy⟩, s⟩, hs⟩ := hx
      have hmul : (s : D) * x ∈ P ^ k := by
        have h' : algebraMap D (Localization.AtPrime P) ((s : D) * x - y) = 0 := by
          rw [map_sub, map_mul, sub_eq_zero]
          simpa [mul_comm] using hs
        have hzero : (s : D) * x - y = 0 :=
          IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
            (by rw [h', map_zero])
        rw [sub_eq_zero.mp hzero]
        exact hy
      have hcop1 : IsCoprime (Ideal.span {(s : D)}) P := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have hle : Ideal.span {(s : D)} ⊔ P = P := (hPmax.eq_of_le hne le_sup_right).symm
        have hmem : (s : D) ∈ Ideal.span {(s : D)} ⊔ P :=
          Ideal.mem_sup_left (Ideal.subset_span rfl)
        rw [hle] at hmem
        exact s.prop hmem
      have hcop : IsCoprime (Ideal.span {(s : D)}) (P ^ k) := hcop1.pow_right
      rw [Ideal.isCoprime_iff_exists] at hcop
      obtain ⟨u, hu, v, hv, huv⟩ := hcop
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨w, rfl⟩ := hu
      have hx_eq : x = w * ((s : D) * x) + v * x := by
        calc x = 1 * x := (one_mul x).symm
          _ = ((s : D) * w + v) * x := by rw [huv]
          _ = w * ((s : D) * x) + v * x := by ring
      rw [hx_eq]
      exact (P ^ k).add_mem ((P ^ k).mul_mem_left w hmul) ((P ^ k).mul_mem_right x hv)
    · intro hx
      exact Ideal.mem_map_of_mem _ hx
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective P.primeCompl z
    rw [← hxs]
    have hPmax : P.IsMaximal := hP.isMaximal hP0
    have hcop1 : IsCoprime (Ideal.span {(s : D)}) P := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have hle : Ideal.span {(s : D)} ⊔ P = P := (hPmax.eq_of_le hne le_sup_right).symm
      have hmem : (s : D) ∈ Ideal.span {(s : D)} ⊔ P :=
        Ideal.mem_sup_left (Ideal.subset_span rfl)
      rw [hle] at hmem
      exact s.prop hmem
    have hcop : IsCoprime (Ideal.span {(s : D)}) (P ^ k) := hcop1.pow_right
    rw [Ideal.isCoprime_iff_exists] at hcop
    obtain ⟨u, hu, v, hv, huv⟩ := hcop
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨w, rfl⟩ := hu
    refine ⟨w * x, ?_⟩
    simp only [φ, RingHom.comp_apply, Ideal.Quotient.eq]
    have hdiff : algebraMap D (Localization.AtPrime P) (w * x) -
        IsLocalization.mk' (Localization.AtPrime P) x s =
        algebraMap D (Localization.AtPrime P) (-v) *
          IsLocalization.mk' (Localization.AtPrime P) x s := by
      apply (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_cancel
      rw [mul_sub, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
      have h1 : algebraMap D (Localization.AtPrime P) (s : D) *
          (algebraMap D (Localization.AtPrime P) (-v) *
            IsLocalization.mk' (Localization.AtPrime P) x s) =
          algebraMap D (Localization.AtPrime P) (-v) *
            (algebraMap D (Localization.AtPrime P) (s : D) *
              IsLocalization.mk' (Localization.AtPrime P) x s) := by ring
      rw [h1, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
        ← map_mul, ← map_mul, ← map_sub]
      congr 1
      have : (s : D) * w = 1 - v := eq_sub_of_add_eq huv
      linear_combination x * this
    rw [hdiff]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((P ^ k).neg_mem hv))
  let e : (D ⧸ P ^ k) ≃+* (Localization.AtPrime P ⧸
      (Ideal.map (algebraMap D (Localization.AtPrime P)) (P ^ k))) :=
    (Ideal.quotientEquivAlgOfEq D hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  have : IsPrincipalIdealRing (Localization.AtPrime P ⧸
      (Ideal.map (algebraMap D (Localization.AtPrime P)) (P ^ k))) :=
    isPrincipalIdealRing_of_surjective _ Ideal.Quotient.mk_surjective
  exact isPrincipalIdealRing_of_surjective e.symm.toRingHom e.symm.surjective

/-- Transfer `IsDedekindDomain` along a ring equivalence. -/
lemma isDedekindDomain_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] (e : A ≃+* B) : IsDedekindDomain B := by
  have : IsDomain B := e.symm.toMulEquiv.isDomain A
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e
  have : Ring.DimensionLEOne B := by
    refine ⟨fun {p} hp0 hp => ?_⟩
    have hpc : (p.comap e.toRingHom).IsPrime := hp.comap e.toRingHom
    have hpc0 : p.comap e.toRingHom ≠ ⊥ := by
      intro hbot
      apply hp0
      ext y
      constructor
      · intro hy
        have : e.symm y ∈ p.comap e.toRingHom := by
          change e (e.symm y) ∈ p
          simpa using hy
        rw [hbot, Ideal.mem_bot] at this
        have hy0 : y = 0 := by simpa using congr_arg e this
        simp [hy0]
      · intro hy
        simp [Ideal.mem_bot.mp hy]
    have hmax := Ring.DimensionLEOne.maximalOfPrime hpc0 hpc
    have hmap : Ideal.map e.toRingHom (p.comap e.toRingHom) = p :=
      Ideal.map_comap_of_surjective _ e.surjective p
    rw [← hmap]
    exact Ideal.map_isMaximal_of_equiv e
  have : IsDedekindRing B := ⟨⟩
  exact ⟨⟩

/-- Transfer `CompatibleResidueCardinals` along a ring equivalence. -/
lemma compatibleResidueCardinals_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : CompatibleResidueCardinals A) : CompatibleResidueCardinals B := by
  intro m n hm hn
  let m' : Ideal A := m.comap e.toRingHom
  let n' : Ideal A := n.comap e.toRingHom
  have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  have hn' : n'.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  have em : (A ⧸ m') ≃+* (B ⧸ m) :=
    Ideal.quotientEquiv m' m e (Ideal.map_comap_of_surjective _ e.surjective m).symm
  have en : (A ⧸ n') ≃+* (B ⧸ n) :=
    Ideal.quotientEquiv n' n e (Ideal.map_comap_of_surjective _ e.surjective n).symm
  rw [← Cardinal.mk_congr em.toEquiv, ← Cardinal.mk_congr en.toEquiv]
  exact h m' n' hm' hn'

/-- Forward direction of MO 244099. -/
theorem forward_dir (R : Type u) [CommRing R] (h : IsQuotientOfDedekindDomain R) :
    IsDedekindDomain R ∨
      (IsArtinianRing R ∧ IsPrincipalIdealRing R ∧ CompatibleResidueCardinals R) := by
  obtain ⟨D, _, _, I, ⟨e⟩⟩ := h
  by_cases hI : I = ⊥
  · left
    subst hI
    exact isDedekindDomain_of_ringEquiv ((RingEquiv.quotientBot D).symm.trans e)
  · right
    have : IsNoetherianRing (D ⧸ I) := inferInstance
    have hArtD : IsArtinianRing (D ⧸ I) := by
      rw [isArtinianRing_iff_krullDimLE_zero]
      rw [Ring.krullDimLE_zero_iff]
      intro P hP
      let Q : Ideal D := P.comap (Ideal.Quotient.mk I)
      have hQp : Q.IsPrime := hP.comap _
      have hIQ : I ≤ Q := fun x hx => by
        change Ideal.Quotient.mk I x ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact P.zero_mem
      have hQ0 : Q ≠ ⊥ := fun hb => hI (le_antisymm (hb ▸ hIQ) bot_le)
      have hQmax : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 hQp
      have hmap : Ideal.map (Ideal.Quotient.mk I) Q = P :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
      rw [← hmap]
      exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr <| by
        have eQ : ((D ⧸ I) ⧸ Ideal.map (Ideal.Quotient.mk I) Q) ≃+* (D ⧸ Q) :=
          DoubleQuot.quotQuotEquivQuotOfLE hIQ
        exact eQ.toMulEquiv.isField (Ideal.Quotient.field Q).toIsField
    have hArtR : IsArtinianRing R := e.surjective.isArtinianRing
    have hPirD : IsPrincipalIdealRing (D ⧸ I) := by
      let eCRT := IsDedekindDomain.quotientEquivPiFactors hI
      have : ∀ P : (UniqueFactorizationMonoid.factors I).toFinset,
          IsPrincipalIdealRing (D ⧸ (P : Ideal D) ^
            (UniqueFactorizationMonoid.factors I).count (P : Ideal D)) := fun P => by
        have hprime := UniqueFactorizationMonoid.prime_of_factor (P : Ideal D)
          (Multiset.mem_toFinset.mp P.prop)
        exact dedekind_quot_prime_pow_pir D (Ideal.isPrime_of_prime hprime) hprime.ne_zero _
      have : IsPrincipalIdealRing (∀ P : (UniqueFactorizationMonoid.factors I).toFinset,
          D ⧸ (P : Ideal D) ^ (UniqueFactorizationMonoid.factors I).count (P : Ideal D)) :=
        isPrincipalIdealRing_pi
      exact isPrincipalIdealRing_of_surjective eCRT.symm.toRingHom eCRT.symm.surjective
    have hPirR : IsPrincipalIdealRing R :=
      isPrincipalIdealRing_of_surjective e.toRingHom e.surjective
    have hCompD : CompatibleResidueCardinals (D ⧸ I) := by
      intro m n hm hn
      let P : Ideal D := m.comap (Ideal.Quotient.mk I)
      let Q : Ideal D := n.comap (Ideal.Quotient.mk I)
      have hPm : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      have hQm : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      have hIP : I ≤ P := fun x hx => by
        change Ideal.Quotient.mk I x ∈ m
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact m.zero_mem
      have hIQ : I ≤ Q := fun x hx => by
        change Ideal.Quotient.mk I x ∈ n
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact n.zero_mem
      have hP0 : P ≠ ⊥ := fun hb => hI (le_antisymm (hb ▸ hIP) bot_le)
      have hQ0 : Q ≠ ⊥ := fun hb => hI (le_antisymm (hb ▸ hIQ) bot_le)
      have em : ((D ⧸ I) ⧸ m) ≃+* (D ⧸ P) := by
        have hmap : Ideal.map (Ideal.Quotient.mk I) P = m :=
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m
        rw [← hmap]
        exact DoubleQuot.quotQuotEquivQuotOfLE hIP
      have en : ((D ⧸ I) ⧸ n) ≃+* (D ⧸ Q) := by
        have hmap : Ideal.map (Ideal.Quotient.mk I) Q = n :=
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective n
        rw [← hmap]
        exact DoubleQuot.quotQuotEquivQuotOfLE hIQ
      rw [Cardinal.mk_congr em.toEquiv, Cardinal.mk_congr en.toEquiv]
      exact dedekind_compatible_residue_cardinals D hPm hQm hP0 hQ0
    have hCompR : CompatibleResidueCardinals R :=
      compatibleResidueCardinals_of_ringEquiv e hCompD
    exact ⟨hArtR, hPirR, hCompR⟩

end Forward

/-! ## Section 2: Transfinite field embedding and PID intersection of DVRs -/

section PIDIntersection

/-- Cardinality of the set of elements of `K` algebraic over a subfield `F` is at most
`max ℵ₀ (#F)`. -/
lemma card_algebraic_le {F K : Type u} [Field F] [Field K] [Algebra F K] :
    Cardinal.mk {x : K | IsAlgebraic F x} ≤ max Cardinal.aleph0 (Cardinal.mk F) := by
  classical
  let Pset := {p : Polynomial F | p ≠ 0}
  let ePoly : Polynomial F ≃ (ℕ →₀ F) :=
    { toFun := fun p => p.toFinsupp.coeff
      invFun := fun f => Polynomial.ofFinsupp ⟨f⟩
      left_inv := fun p => by cases p; rfl
      right_inv := fun _ => rfl }
  have hPcard : Cardinal.mk Pset ≤ max Cardinal.aleph0 (Cardinal.mk F) := by
    calc Cardinal.mk Pset
        ≤ Cardinal.mk (Polynomial F) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk (ℕ →₀ F) := Cardinal.mk_congr ePoly
      _ = max Cardinal.aleph0 (Cardinal.mk F) := by
          have := Cardinal.mk_finsupp_lift_of_infinite ℕ F
          simp [this]
  let rootSet : Pset → Set K := fun p => {x : K | Polynomial.aeval x p.1 = 0}
  have hsub : {x : K | IsAlgebraic F x} ⊆ ⋃ p : Pset, rootSet p := by
    intro x ⟨p, hp0, hpx⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpx⟩
  have hfin : ∀ p : Pset, (rootSet p).Finite := fun p => by
    have hmaps : (Polynomial.map (algebraMap F K) p.1) ≠ 0 :=
      Polynomial.map_ne_zero p.2
    have hset : rootSet p = {x : K | (Polynomial.map (algebraMap F K) p.1).IsRoot x} := by
      ext x
      change Polynomial.aeval x p.1 = 0 ↔ (Polynomial.map (algebraMap F K) p.1).IsRoot x
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    rw [hset]
    exact (Polynomial.roots (Polynomial.map (algebraMap F K) p.1)).toFinset.finite_toSet.subset
      fun x hx => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmaps]
        exact hx
  calc Cardinal.mk {x : K | IsAlgebraic F x}
      ≤ Cardinal.mk (⋃ p : Pset, rootSet p) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.sum (fun p : Pset => Cardinal.mk (rootSet p)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.mk Pset * Cardinal.aleph0 := by
        have h1 : ∀ p : Pset, Cardinal.mk (rootSet p) ≤ Cardinal.aleph0 := fun p => by
          have : Finite (rootSet p) := (hfin p).to_subtype
          exact le_of_lt (Cardinal.lt_aleph0_of_finite (rootSet p))
        calc Cardinal.sum (fun p : Pset => Cardinal.mk (rootSet p))
            ≤ Cardinal.sum (fun _ : Pset => Cardinal.aleph0) := Cardinal.sum_le_sum _ _ h1
          _ = Cardinal.mk Pset * Cardinal.aleph0 := by rw [Cardinal.sum_const']
    _ ≤ max Cardinal.aleph0 (Cardinal.mk F) * Cardinal.aleph0 :=
        mul_le_mul_of_nonneg_right hPcard zero_le
    _ = max Cardinal.aleph0 (Cardinal.mk F) :=
        Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero

/-- Cardinality of the subfield of `K` generated by a subset `S` is at most `max ℵ₀ (#S)`. -/
lemma card_subfield_closure_le {K : Type u} [Field K] [CharZero K] (S : Set K) :
    Cardinal.mk (Subfield.closure S) ≤ max Cardinal.aleph0 (Cardinal.mk S) := by
  let f : MvPolynomial S ℚ →+* K :=
    (MvPolynomial.aeval (fun s : S => (s : K))).toRingHom
  let R : Subring K := f.range
  have hS_sub : S ⊆ (R : Set K) := fun s hs =>
    ⟨MvPolynomial.X ⟨s, hs⟩, by simp [f]⟩
  let Q : Set K := {x : K | ∃ a b : R, (b : K) ≠ 0 ∧ x = (a : K) / (b : K)}
  have hcl_sub : (Subfield.closure S : Set K) ⊆ Q := by
    let Fsub : Subfield K := {
      carrier := Q
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * c, b * d, mul_ne_zero hb hd, by push_cast; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * d + c * b, b * d, mul_ne_zero hb hd, by
          push_cast; field_simp [hb, hd]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by push_cast; ring⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : (a : K) = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [ha]
        · exact ⟨b, a, ha, by simp [inv_div]⟩
    }
    have hSF : S ⊆ (Fsub : Set K) := fun s hs =>
      ⟨⟨s, hS_sub hs⟩, 1, one_ne_zero, by simp⟩
    exact Subfield.closure_le.mpr hSF
  have hR_card : Cardinal.mk R ≤ max Cardinal.aleph0 (Cardinal.mk S) := by
    have hsurj : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
    let eMv : MvPolynomial S ℚ ≃ ((S →₀ ℕ) →₀ ℚ) :=
      { toFun := fun p => AddMonoidAlgebra.coeff p
        invFun := fun f => ⟨f⟩
        left_inv := fun p => by cases p; rfl
        right_inv := fun _ => rfl }
    calc Cardinal.mk R
        ≤ Cardinal.mk (MvPolynomial S ℚ) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.mk ((S →₀ ℕ) →₀ ℚ) := Cardinal.mk_congr eMv
      _ ≤ max Cardinal.aleph0 (Cardinal.mk S) := by
          by_cases hSne : Nonempty S
          · have h1 : Cardinal.mk (S →₀ ℕ) = max (Cardinal.mk S) Cardinal.aleph0 :=
              Cardinal.mk_finsupp_nat S
            have : Infinite (S →₀ ℕ) :=
              Cardinal.aleph0_le_mk_iff.mp (by rw [h1]; exact le_max_right _ _)
            have h2 := Cardinal.mk_finsupp_lift_of_infinite (S →₀ ℕ) ℚ
            have hQ : Cardinal.lift.{u, 0} (Cardinal.mk ℚ) = Cardinal.aleph0 := by simp
            rw [Cardinal.lift_id', hQ, h1] at h2
            rw [h2, max_comm (Cardinal.mk S) Cardinal.aleph0]
            exact max_le le_rfl (le_max_left _ _)
          · rw [not_nonempty_iff] at hSne
            have : Unique (S →₀ ℕ) := inferInstance
            have h2 := Cardinal.mk_finsupp_lift_of_fintype (S →₀ ℕ) ℚ
            have hQ : Cardinal.lift.{u, 0} (Cardinal.mk ℚ) = Cardinal.aleph0 := by simp
            rw [hQ, Fintype.card_unique, pow_one] at h2
            rw [h2]
            exact le_max_left _ _
  let g : R × R → K := fun p => (p.1 : K) / (p.2 : K)
  have hQ_sub : Q ⊆ Set.range g := by
    rintro x ⟨a, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  calc Cardinal.mk (Subfield.closure S)
      ≤ Cardinal.mk Q := Cardinal.mk_le_mk_of_subset hcl_sub
    _ ≤ Cardinal.mk (Set.range g) := Cardinal.mk_le_mk_of_subset hQ_sub
    _ ≤ Cardinal.mk (R × R) := Cardinal.mk_range_le
    _ = Cardinal.mk R * Cardinal.mk R := by simp [Cardinal.mk_prod]
    _ ≤ max Cardinal.aleph0 (Cardinal.mk S) * max Cardinal.aleph0 (Cardinal.mk S) :=
        mul_le_mul' hR_card hR_card
    _ = max Cardinal.aleph0 (Cardinal.mk S) :=
        Cardinal.mul_eq_self (le_max_left _ _)

/-- Given a DVR `V` of char 0 with `ℵ₀ < #T ≤ #V` and a coset choice at every `t : T`,
there is an algebraically independent family `b : T → V` hitting each chosen coset. -/
lemma exists_transcendence_in_cosets {T V : Type u} [CommRing V] [IsDomain V] [CharZero V]
    (hT_unc : Cardinal.aleph0 < Cardinal.mk T) (hTV : Cardinal.mk T ≤ Cardinal.mk V)
    (u m : T → V) (hm : ∀ t, m t ≠ 0) :
    ∃ b : T → V,
      (∀ t, ∃ y : V, b t = u t + m t * y) ∧
      Function.Injective
        ((MvPolynomial.aeval (fun t : T => algebraMap V (FractionRing V) (b t)) :
          MvPolynomial T ℚ →ₐ[ℚ] FractionRing V).toRingHom) := by
  classical
  let K := FractionRing V
  have : CharZero K := IsFractionRing.charZero V
  obtain ⟨r, hr_wo, hr_ord⟩ := Cardinal.exists_ord_eq T
  let : IsWellOrder T r := hr_wo
  have hpred_lt : ∀ t : T, Cardinal.mk {s : T | r s t} < Cardinal.mk T := by
    intro t
    have hlt : Ordinal.typein r t < (Cardinal.mk T).ord := by
      rw [hr_ord]
      exact Ordinal.typein_lt_type r t
    have hcard : Cardinal.mk {s : T | r s t} = (Ordinal.typein r t).card :=
      (Ordinal.card_typein t).symm
    rw [hcard]
    exact Cardinal.lt_ord.mp hlt
  have hstep : ∀ (t : T) (prev : ∀ s : T, r s t → V),
      ∃ x : V, (∃ y : V, x = u t + m t * y) ∧
        ¬ IsAlgebraic
            (Subfield.closure (Set.range fun p : {s : T // r s t} =>
              algebraMap V K (prev p.1 p.2)))
            (algebraMap V K x) := by
    intro t prev
    let S : Set K := Set.range fun p : {s : T // r s t} => algebraMap V K (prev p.1 p.2)
    let F := Subfield.closure S
    have hS_lt : Cardinal.mk S < Cardinal.mk T :=
      (Cardinal.mk_range_le).trans_lt (hpred_lt t)
    have hF_lt : Cardinal.mk F < Cardinal.mk T :=
      (card_subfield_closure_le S).trans_lt (max_lt hT_unc hS_lt)
    have halg_lt : Cardinal.mk {z : K | IsAlgebraic F z} < Cardinal.mk T :=
      (card_algebraic_le (F := F) (K := K)).trans_lt (max_lt hT_unc hF_lt)
    let coset : Set V := {x : V | ∃ y : V, x = u t + m t * y}
    have hcoset_card : Cardinal.mk V ≤ Cardinal.mk coset := by
      let f : V → coset := fun y => ⟨u t + m t * y, y, rfl⟩
      refine Cardinal.mk_le_of_injective (f := f) fun y₁ y₂ hy => ?_
      have h1 : u t + m t * y₁ = u t + m t * y₂ := congr_arg Subtype.val hy
      exact mul_left_cancel₀ (hm t) (add_left_cancel h1)
    let bad : Set V := {x : V | IsAlgebraic F (algebraMap V K x)}
    have hbad_lt : Cardinal.mk bad < Cardinal.mk coset := by
      have hinj : Function.Injective (fun x : bad =>
          (⟨algebraMap V K x.1, x.2⟩ : {z : K | IsAlgebraic F z})) := by
        intro x₁ x₂ hx
        exact Subtype.ext (IsFractionRing.injective V K (congr_arg Subtype.val hx))
      calc Cardinal.mk bad
          ≤ Cardinal.mk {z : K | IsAlgebraic F z} := Cardinal.mk_le_of_injective hinj
        _ < Cardinal.mk T := halg_lt
        _ ≤ Cardinal.mk V := hTV
        _ ≤ Cardinal.mk coset := hcoset_card
    have hne : (coset \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact not_le_of_gt hbad_lt (Cardinal.mk_le_mk_of_subset hempty)
    obtain ⟨x, hx_coset, hx_nbad⟩ := hne
    exact ⟨x, hx_coset, hx_nbad⟩
  let b : T → V :=
    WellFounded.fix (IsWellFounded.wf (r := r)) fun t prev =>
      Classical.choose (hstep t prev)
  have hb_spec : ∀ t : T,
      (∃ y : V, b t = u t + m t * y) ∧
      ¬ IsAlgebraic
          (Subfield.closure (Set.range fun p : {s : T // r s t} =>
            algebraMap V K (b p.1)))
          (algebraMap V K (b t)) := by
    intro t
    have hfix : b t = Classical.choose (hstep t fun s _ => b s) :=
      WellFounded.fix_eq (IsWellFounded.wf (r := r)) _ t
    rw [hfix]
    exact Classical.choose_spec (hstep t fun s _ => b s)
  refine ⟨b, fun t => (hb_spec t).1, ?_⟩
  let ev : MvPolynomial T ℚ →ₐ[ℚ] K :=
    MvPolynomial.aeval (fun t : T => algebraMap V K (b t))
  rw [injective_iff_map_eq_zero]
  intro P hP
  change ev P = 0 at hP
  -- Prove `ev P = 0 → P = 0` by strong induction on `P.vars.card`
  revert P
  suffices ∀ n : ℕ, ∀ P : MvPolynomial T ℚ, P.vars.card = n → ev P = 0 → P = 0 by
    intro P hP
    exact this P.vars.card P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro P hcard hP
      have hv : P.vars = ∅ := Finset.card_eq_zero.mp hcard
      have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
        ext d
        by_cases hd : d = 0
        · subst hd
          rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.constantCoeff_eq]
        · have hcoeff0 : MvPolynomial.coeff d P = 0 := by
            by_contra hc
            obtain ⟨t, ht⟩ : ∃ t, d t ≠ 0 := by
              by_contra hall; push Not at hall; exact hd (Finsupp.ext hall)
            have htvar : t ∈ P.vars := by
              rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
              exact ⟨d, hc, Finsupp.mem_support_iff.mpr ht⟩
            rw [hv] at htvar
            exact Finset.notMem_empty t htvar
          rw [hcoeff0, MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
      rw [hconst] at hP ⊢
      have h0 : algebraMap ℚ K (MvPolynomial.constantCoeff P) = 0 := by
        simpa [ev] using hP
      have hc0 : MvPolynomial.constantCoeff P = 0 :=
        (algebraMap ℚ K).injective (by rw [h0, map_zero])
      rw [hc0, map_zero]
    | succ n =>
      intro P hcard hP
      have hvars_ne : P.vars.Nonempty := Finset.card_pos.mp (by omega)
      have hmax_ex : ∃ tmax ∈ P.vars, ∀ s ∈ P.vars, s ≠ tmax → r s tmax := by
        have aux : ∀ S : Finset T, S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, s ≠ m → r s m := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; exact absurd h (by simp)
          | @insert a S ha ihS =>
            intro _
            by_cases hS : S.Nonempty
            · obtain ⟨m, hmS, hm⟩ := ihS hS
              rcases trichotomous_of r a m with hlt | heq | hgt
              · refine ⟨m, Finset.mem_insert_of_mem hmS, fun s hs hsm => ?_⟩
                rcases Finset.mem_insert.mp hs with rfl | hsS
                · exact hlt
                · exact hm s hsS hsm
              · exact absurd heq (fun h => ha (h ▸ hmS))
              · refine ⟨a, Finset.mem_insert_self a S, fun s hs hsa => ?_⟩
                rcases Finset.mem_insert.mp hs with rfl | hsS
                · exact absurd rfl hsa
                · by_cases hsm : s = m
                  · subst hsm; exact hgt
                  · exact trans_of r (hm s hsS hsm) hgt
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              subst hS
              exact ⟨a, Finset.mem_singleton_self a, fun s hs hsa =>
                absurd (Finset.mem_singleton.mp hs) hsa⟩
        exact aux P.vars hvars_ne
      obtain ⟨tmax, htmax_mem, htmax⟩ := hmax_ex
      -- View `P` as a univariate polynomial in `tmax` over `MvPolynomial {s // s ≠ tmax} ℚ`
      let eVar : T ≃ Option {s : T // s ≠ tmax} :=
        { toFun := fun s => if h : s = tmax then none else some ⟨s, h⟩
          invFun := fun o => Option.casesOn o tmax Subtype.val
          left_inv := fun s => by by_cases h : s = tmax <;> simp [h]
          right_inv := fun o => by cases o with
            | none => simp
            | some x => simp [x.2] }
      let Qpoly : Polynomial (MvPolynomial {s : T // s ≠ tmax} ℚ) :=
        MvPolynomial.optionEquivLeft ℚ {s : T // s ≠ tmax} (MvPolynomial.rename eVar P)
      let emb : MvPolynomial {s : T // s ≠ tmax} ℚ →ₐ[ℚ] MvPolynomial T ℚ :=
        MvPolynomial.rename Subtype.val
      let F := Subfield.closure (Set.range fun p : {s : T // r s tmax} =>
        algebraMap V K (b p.1))
      -- Every coefficient of Qpoly only uses variables `s ∈ P.vars \ {tmax}`, hence `r s tmax`
      have hcoeff_vars : ∀ k : ℕ, (emb (Qpoly.coeff k)).vars ⊆ P.vars.erase tmax := by
        intro k t ht
        rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at ht
        obtain ⟨d, hd_supp, hdt⟩ := ht
        have hdt' : d t ≠ 0 := Finsupp.mem_support_iff.mp hdt
        have hdtmax_zero : d tmax = 0 := by
          by_contra hdtmax
          have hzero : MvPolynomial.coeff d (emb (Qpoly.coeff k)) = 0 := by
            rw [MvPolynomial.coeff_rename_eq_zero]
            intro u hu
            have : d tmax = 0 := by
              rw [← hu, Finsupp.mapDomain_of_notMem_range]
              rintro ⟨⟨v, hne⟩, hv⟩
              exact hne hv
            exact False.elim (hdtmax this)
          exact hd_supp hzero
        have ht_ne : t ≠ tmax := fun hteq => hdt' (hteq ▸ hdtmax_zero)
        have hcoeff_eq : MvPolynomial.coeff (d + Finsupp.single tmax k) P =
            MvPolynomial.coeff d (emb (Qpoly.coeff k)) := by
          let d' : {s : T // s ≠ tmax} →₀ ℕ :=
            Finsupp.comapDomain Subtype.val d (Subtype.val_injective.injOn)
          have hd_map : Finsupp.mapDomain Subtype.val d' = d := by
            ext s
            by_cases hs : s = tmax
            · rw [hs, Finsupp.mapDomain_of_notMem_range]
              · exact hdtmax_zero.symm
              · rintro ⟨⟨v, hne⟩, hv⟩; exact hne hv
            · exact Finsupp.mapDomain_apply Subtype.val_injective d' ⟨s, hs⟩
          have h1 : MvPolynomial.coeff d (emb (Qpoly.coeff k)) =
              MvPolynomial.coeff d' (Qpoly.coeff k) := by
            rw [← hd_map]
            exact MvPolynomial.coeff_rename_mapDomain Subtype.val Subtype.val_injective _ d'
          rw [h1]
          have h2 : MvPolynomial.coeff d' (Qpoly.coeff k) =
              MvPolynomial.coeff (d'.optionElim k) (MvPolynomial.rename eVar P) := by
            have hnsome : (d'.optionElim k).some = d' := by
              ext x; exact Finsupp.optionElim_apply_some k d' x
            have hnnone : (d'.optionElim k) none = k := Finsupp.optionElim_apply_none k d'
            have hopt := MvPolynomial.optionEquivLeft_coeff_some_coeff_none ℚ
              {s : T // s ≠ tmax} (d'.optionElim k) (MvPolynomial.rename eVar P)
            simpa only [hnsome, hnnone] using hopt
          rw [h2]
          have hdom : Finsupp.mapDomain eVar (d + Finsupp.single tmax k) = d'.optionElim k := by
            ext o
            cases o with
            | none =>
              have hnone : eVar tmax = none := by simp [eVar]
              rw [← hnone, Finsupp.mapDomain_apply eVar.injective, Finsupp.add_apply,
                hdtmax_zero, zero_add, Finsupp.single_eq_same, hnone, Finsupp.optionElim_apply_none]
            | some x =>
              have hsome : eVar x.1 = some x := by simp [eVar, x.2]
              rw [← hsome, Finsupp.mapDomain_apply eVar.injective, Finsupp.add_apply,
                Finsupp.single_eq_of_ne x.2, add_zero, hsome, Finsupp.optionElim_apply_some]
              rfl
          rw [← hdom, MvPolynomial.coeff_rename_mapDomain eVar eVar.injective]
        rw [Finset.mem_erase]
        refine ⟨ht_ne, ?_⟩
        rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
        refine ⟨d + Finsupp.single tmax k, ?_, ?_⟩
        · rw [hcoeff_eq]
          exact hd_supp
        · rw [Finsupp.mem_support_iff, Finsupp.add_apply,
            Finsupp.single_eq_of_ne ht_ne, add_zero]
          exact hdt'
      -- Therefore `ev (emb (Qpoly.coeff k)) ∈ F` for all `k`
      have hcoeff_mem : ∀ k : ℕ, ev (emb (Qpoly.coeff k)) ∈ F := by
        intro k
        have hvars_sub : ∀ t ∈ (emb (Qpoly.coeff k)).vars, r t tmax := by
          intro t ht
          have hmem := hcoeff_vars k ht
          exact htmax t (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem)
        let p0 := emb (Qpoly.coeff k)
        change ev p0 ∈ F
        rw [MvPolynomial.as_sum p0, map_sum]
        refine F.sum_mem fun d hd => ?_
        rw [MvPolynomial.aeval_monomial]
        have hrat : (algebraMap ℚ K (MvPolynomial.coeff d p0)) ∈ F := by
          rw [eq_ratCast]
          exact SubfieldClass.ratCast_mem F _
        refine F.mul_mem hrat (F.prod_mem fun t ht => F.pow_mem ?_ _)
        have ht_var : t ∈ p0.vars := by
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨d, MvPolynomial.mem_support_iff.mp hd, ht⟩
        exact Subfield.subset_closure ⟨⟨t, hvars_sub t ht_var⟩, rfl⟩
      -- Build polynomial `qF : Polynomial F` evaluating to `ev P = 0` at `b tmax`
      let qF : Polynomial F :=
        ∑ k ∈ Qpoly.support, Polynomial.monomial k ⟨ev (emb (Qpoly.coeff k)), hcoeff_mem k⟩
      have hqF_coeff : ∀ k : ℕ, (qF.coeff k : K) = ev (emb (Qpoly.coeff k)) := by
        intro k
        simp only [qF, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ∈ Qpoly.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hk'; exact absurd hk hk'
        · rw [Finset.sum_eq_zero]
          · have hk0 : Qpoly.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
            simp [hk0]
          · intro j hj; simp [ne_of_mem_of_not_mem hj hk]
      have hqF_eval : Polynomial.aeval (algebraMap V K (b tmax)) qF = ev P := by
        have hP_eval : ev P =
            Polynomial.eval₂ (ev.comp emb).toRingHom
              (algebraMap V K (b tmax)) Qpoly := by
          have hcomp : ev =
              ((Polynomial.aeval (R := K) (algebraMap V K (b tmax))).restrictScalars ℚ).comp
              ((Polynomial.mapAlgHom (ev.comp emb)).comp
                ((MvPolynomial.optionEquivLeft ℚ {s : T // s ≠ tmax}).toAlgHom.comp
                  (MvPolynomial.rename eVar))) := by
            apply MvPolynomial.algHom_ext
            intro s
            by_cases hs : s = tmax
            · subst hs
              simp [ev, eVar]
            · simp [ev, eVar, hs, emb]
          have hval := AlgHom.congr_fun hcomp P
          simpa [Qpoly, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map] using hval
        rw [hP_eval, Polynomial.eval₂_eq_sum]
        simp only [qF, map_sum, Polynomial.aeval_monomial]
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl
      have hqF_zero : qF = 0 := by
        by_contra hq0
        exact (hb_spec tmax).2 ⟨qF, hq0, by rw [hqF_eval, hP]⟩
      -- Therefore every coefficient `ev (emb (Qpoly.coeff k)) = 0`
      have hQcoeff_zero : ∀ k, Qpoly.coeff k = 0 := by
        intro k
        have hk_ev : ev (emb (Qpoly.coeff k)) = 0 := by
          rw [← hqF_coeff k, hqF_zero, Polynomial.coeff_zero, ZeroMemClass.coe_zero]
        have hcard_lt : (emb (Qpoly.coeff k)).vars.card < n + 1 := by
          have h1 := Finset.card_le_card (hcoeff_vars k)
          rw [Finset.card_erase_of_mem htmax_mem, hcard] at h1
          omega
        have hemb0 : emb (Qpoly.coeff k) = 0 :=
          ih (emb (Qpoly.coeff k)).vars.card hcard_lt (emb (Qpoly.coeff k)) rfl hk_ev
        exact MvPolynomial.rename_injective Subtype.val Subtype.val_injective
          (by simpa [emb] using hemb0)
      have hQzero : Qpoly = 0 := Polynomial.ext fun k => by simp [hQcoeff_zero k]
      have hren : MvPolynomial.rename eVar P = 0 :=
        (MvPolynomial.optionEquivLeft ℚ {s : T // s ≠ tmax}).injective
          (by simpa [Qpoly] using hQzero)
      exact (MvPolynomial.rename_injective eVar eVar.injective) (by simpa using hren)

/-- Given finitely many DVRs `V i` (`ι` finite nonempty) of char 0 with `ℵ₀ < #T ≤ #V i`
and surjective maps `q i : V i →+* A i` onto nontrivial Artinian rings, construct a
PID `D : Type u` and an ideal `I : Ideal D` with `(D ⧸ I) ≃+* ∀ i, A i`. -/
theorem exists_pid_quotient_of_dvrs {ι : Type u} [Fintype ι] [Nonempty ι]
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Nontrivial (A i)] [∀ i, IsArtinianRing (A i)]
    (V : ι → Type u) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    [∀ i, IsDiscreteValuationRing (V i)] [∀ i, CharZero (V i)]
    (q : ∀ i, V i →+* A i) (hq : ∀ i, Function.Surjective (q i))
    (T : Type u) (hT_unc : Cardinal.aleph0 < Cardinal.mk T)
    (hTV : ∀ i, Cardinal.mk T ≤ Cardinal.mk (V i))
    (hAT : ∀ i, Cardinal.mk (A i) ≤ Cardinal.mk T) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDedekindDomain D) (I : Ideal D),
      Nonempty ((D ⧸ I) ≃+* ∀ i, A i) := by
  classical
  have hϖ_ex : ∀ i, ∃ ϖ : V i, Irreducible ϖ :=
    fun i => IsDiscreteValuationRing.exists_irreducible (V i)
  let ϖ : ∀ i, V i := fun i => Classical.choose (hϖ_ex i)
  have hϖ : ∀ i, Irreducible (ϖ i) := fun i => Classical.choose_spec (hϖ_ex i)
  -- Each `ker (q i)` is nonzero (since `A i` is Artinian while `V i` is a DVR)
  have hker_ne : ∀ i, RingHom.ker (q i) ≠ ⊥ := by
    intro i hbot
    have hinj : Function.Injective (q i) := (RingHom.injective_iff_ker_eq_bot (q i)).mpr hbot
    let eVA : V i ≃+* A i := RingEquiv.ofBijective (q i) ⟨hinj, hq i⟩
    have : IsArtinianRing (V i) := eVA.symm.surjective.isArtinianRing
    have hfield : IsField (V i) := IsArtinianRing.isField_of_isReduced_of_isLocalRing (V i)
    exact IsDiscreteValuationRing.not_isField (V i) hfield
  have he_ex : ∀ i, ∃ e : ℕ, 1 ≤ e ∧ RingHom.ker (q i) = Ideal.span {ϖ i ^ e} := by
    intro i
    obtain ⟨e, he⟩ :=
      IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (hker_ne i) (hϖ i)
    refine ⟨e, ?_, he⟩
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0
    rw [pow_zero, Ideal.span_singleton_one] at he
    have h1 : q i 1 = 0 := RingHom.mem_ker.mp (he ▸ Submodule.mem_top)
    rw [map_one] at h1
    exact one_ne_zero h1
  let e : ι → ℕ := fun i => Classical.choose (he_ex i)
  have he_pos : ∀ i, 1 ≤ e i := fun i => (Classical.choose_spec (he_ex i)).1
  have hker_eq : ∀ i, RingHom.ker (q i) = Ideal.span {ϖ i ^ e i} :=
    fun i => (Classical.choose_spec (he_ex i)).2
  -- Choose an injection `t_spec : ι ↪ T`
  have hT_inf : Infinite T := Cardinal.aleph0_le_mk_iff.mp (le_of_lt hT_unc)
  let t_spec : ι ↪ T :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding T))
  -- Show `(Set.range t_spec)ᶜ` still has cardinality `= #T`
  have hrest_card : Cardinal.mk ((Set.range t_spec)ᶜ : Set T) = Cardinal.mk T := by
    have hfin : (Set.range t_spec).Finite := Set.finite_range t_spec
    have : Finite (Set.range t_spec) := hfin.to_subtype
    have hlt : Cardinal.mk (Set.range t_spec) < Cardinal.mk T :=
      (Cardinal.lt_aleph0_of_finite (Set.range t_spec)).trans hT_unc
    have hsum : Cardinal.mk ((Set.range t_spec)ᶜ : Set T) + Cardinal.mk (Set.range t_spec) =
        Cardinal.mk T := by
      have h1 := Cardinal.mk_congr (Equiv.Set.sumCompl (Set.range t_spec))
      simpa [Cardinal.mk_sum, add_comm] using h1
    by_contra hne
    have hle : Cardinal.mk ((Set.range t_spec)ᶜ : Set T) < Cardinal.mk T :=
      lt_of_le_of_ne (Cardinal.mk_subtype_le _) hne
    have hsum_lt : Cardinal.mk ((Set.range t_spec)ᶜ : Set T) + Cardinal.mk (Set.range t_spec) <
        Cardinal.mk T :=
      Cardinal.add_lt_of_lt (le_of_lt hT_unc) hle hlt
    exact ne_of_lt hsum_lt hsum
  -- For each `i`, pick a map `target i : T → A i` surjective on `(Set.range t_spec)ᶜ`
  have htarget_ex : ∀ i, ∃ f : T → A i,
      ∀ a : A i, ∃ t : T, t ∉ Set.range t_spec ∧ f t = a := by
    intro i
    have hle : Cardinal.mk (A i) ≤ Cardinal.mk ((Set.range t_spec)ᶜ : Set T) := by
      rw [hrest_card]; exact hAT i
    have hle' : Cardinal.lift.{u, u} (Cardinal.mk (A i)) ≤
        Cardinal.lift.{u, u} (Cardinal.mk ((Set.range t_spec)ᶜ : Set T)) := by
      simpa using hle
    obtain ⟨embAT⟩ := Cardinal.lift_mk_le.mp hle'
    let g : ((Set.range t_spec)ᶜ : Set T) → A i := Function.invFun embAT
    have hg : Function.Surjective g := Function.invFun_surjective embAT.injective
    refine ⟨fun t => if h : t ∉ Set.range t_spec then g ⟨t, h⟩ else 0, fun a => ?_⟩
    obtain ⟨⟨t, ht⟩, rfl⟩ := hg a
    have ht' : t ∉ Set.range t_spec := ht
    exact ⟨t, ht', dif_pos ht'⟩
  let target : ∀ i, T → A i := fun i => Classical.choose (htarget_ex i)
  have htarget_surj : ∀ i (a : A i), ∃ t : T, t ∉ Set.range t_spec ∧ target i t = a :=
    fun i => Classical.choose_spec (htarget_ex i)
  -- For each `i`, define coset centers `u i t` and moduli `m i t`
  let sec : ∀ i, A i → V i := fun i a => Classical.choose (hq i a)
  have hsec : ∀ i a, q i (sec i a) = a := fun i a => Classical.choose_spec (hq i a)
  let u : ∀ i, T → V i := fun i t =>
    if t = t_spec i then ϖ i
    else if t ∈ Set.range t_spec then 1
    else sec i (target i t)
  let m : ∀ i, T → V i := fun i t =>
    if t = t_spec i then ϖ i ^ 2
    else if t ∈ Set.range t_spec then ϖ i
    else ϖ i ^ e i
  have hm : ∀ i t, m i t ≠ 0 := by
    intro i t
    simp only [m]
    split_ifs
    · exact pow_ne_zero 2 (hϖ i).ne_zero
    · exact (hϖ i).ne_zero
    · exact pow_ne_zero (e i) (hϖ i).ne_zero
  -- Build algebraically independent `b i : T → V i` for each `i`
  have hb_ex : ∀ i, ∃ b : T → V i,
      (∀ t, ∃ y : V i, b t = u i t + m i t * y) ∧
      Function.Injective
        ((MvPolynomial.aeval (fun t : T => algebraMap (V i) (FractionRing (V i)) (b t)) :
          MvPolynomial T ℚ →ₐ[ℚ] FractionRing (V i)).toRingHom) :=
    fun i => exists_transcendence_in_cosets hT_unc (hTV i) (u i) (m i) (hm i)
  let b : ∀ i, T → V i := fun i => Classical.choose (hb_ex i)
  have hb_coset : ∀ i t, ∃ y : V i, b i t = u i t + m i t * y :=
    fun i => (Classical.choose_spec (hb_ex i)).1
  have hb_inj : ∀ i, Function.Injective
      ((MvPolynomial.aeval (fun t : T => algebraMap (V i) (FractionRing (V i)) (b i t)) :
        MvPolynomial T ℚ →ₐ[ℚ] FractionRing (V i)).toRingHom) :=
    fun i => (Classical.choose_spec (hb_ex i)).2
  -- Common field `L = FractionRing (MvPolynomial T ℚ)` in `Type u`
  let L : Type u := FractionRing (MvPolynomial T ℚ)
  let emb : ∀ i, L →+* FractionRing (V i) := fun i =>
    IsFractionRing.lift (hb_inj i)
  have hemb_X : ∀ i t, emb i (algebraMap (MvPolynomial T ℚ) L (MvPolynomial.X t)) =
      algebraMap (V i) (FractionRing (V i)) (b i t) := by
    intro i t
    change IsFractionRing.lift (hb_inj i)
      (algebraMap (MvPolynomial T ℚ) L (MvPolynomial.X t)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp
  -- Subring `D = {z ∈ L | ∀ i, emb i z ∈ range (algebraMap (V i) (FractionRing (V i)))}`
  let inV : ∀ i, Subring (FractionRing (V i)) := fun i =>
    (algebraMap (V i) (FractionRing (V i))).range
  let D : Subring L := ⨅ i : ι, (inV i).comap (emb i)
  -- For each `d : D` and `i : ι`, extract the unique element `valV i d : V i`
  have hD_mem : ∀ (d : D) (i : ι),
      ∃ v : V i, algebraMap (V i) (FractionRing (V i)) v = emb i d.1 := by
    intro d i
    have hmem := (Subring.mem_iInf.mp d.2) i
    exact hmem
  let valV : ∀ i, D →+* V i := fun i =>
    { toFun := fun d => Classical.choose (hD_mem d i)
      map_one' := by
        apply IsFractionRing.injective (V i) (FractionRing (V i))
        rw [Classical.choose_spec (hD_mem 1 i), map_one, Subring.coe_one, map_one]
      map_mul' := fun d₁ d₂ => by
        apply IsFractionRing.injective (V i) (FractionRing (V i))
        rw [Classical.choose_spec (hD_mem (d₁ * d₂) i), map_mul,
          Classical.choose_spec (hD_mem d₁ i), Classical.choose_spec (hD_mem d₂ i),
          Subring.coe_mul, map_mul]
      map_zero' := by
        apply IsFractionRing.injective (V i) (FractionRing (V i))
        rw [Classical.choose_spec (hD_mem 0 i), map_zero, Subring.coe_zero, map_zero]
      map_add' := fun d₁ d₂ => by
        apply IsFractionRing.injective (V i) (FractionRing (V i))
        rw [Classical.choose_spec (hD_mem (d₁ + d₂) i), map_add,
          Classical.choose_spec (hD_mem d₁ i), Classical.choose_spec (hD_mem d₂ i),
          Subring.coe_add, map_add] }
  have hvalV : ∀ i (d : D),
      algebraMap (V i) (FractionRing (V i)) (valV i d) = emb i d.1 :=
    fun i d => Classical.choose_spec (hD_mem d i)
  have hvalV_inj : ∀ i, Function.Injective (valV i) := by
    intro i d₁ d₂ h
    apply Subtype.ext
    apply (emb i).injective
    rw [← hvalV i d₁, ← hvalV i d₂, h]
  -- Every generator `X t` lies in `D` with `valV i (X_D t) = b i t`
  let XD : T → D := fun t =>
    ⟨algebraMap (MvPolynomial T ℚ) L (MvPolynomial.X t),
      Subring.mem_iInf.mpr fun i => ⟨b i t, (hemb_X i t).symm⟩⟩
  have hvalV_XD : ∀ i t, valV i (XD t) = b i t := by
    intro i t
    apply IsFractionRing.injective (V i) (FractionRing (V i))
    rw [hvalV i (XD t)]
    exact hemb_X i t
  -- Special uniformizers `x i := XD (t_spec i) ∈ D`
  let xD : ι → D := fun i => XD (t_spec i)
  -- Compute valuations of `valV i (xD j)`
  have hval_xD_same : ∀ i, IsDiscreteValuationRing.addVal (V i) (valV i (xD i)) = 1 := by
    intro i
    rw [hvalV_XD i (t_spec i)]
    obtain ⟨y, hy⟩ := hb_coset i (t_spec i)
    simp only [u, m, ite_true] at hy
    have hfact : b i (t_spec i) = (1 + ϖ i * y) * ϖ i ^ 1 := by
      rw [hy]; ring
    have hunit : IsUnit (1 + ϖ i * y) := by
      by_contra hnu
      have hmem : 1 + ϖ i * y ∈ IsLocalRing.maximalIdeal (V i) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hϖ_mem : ϖ i * y ∈ IsLocalRing.maximalIdeal (V i) := by
        rw [(hϖ i).maximalIdeal_eq, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      have h1 : (1 : V i) ∈ IsLocalRing.maximalIdeal (V i) := by
        have := (IsLocalRing.maximalIdeal (V i)).sub_mem hmem hϖ_mem
        simp at this
      exact (IsLocalRing.maximalIdeal.isMaximal (V i)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact IsDiscreteValuationRing.addVal_def _ hunit.unit (hϖ i) 1 hfact
  have hval_xD_ne : ∀ i j, j ≠ i → IsDiscreteValuationRing.addVal (V i) (valV i (xD j)) = 0 := by
    intro i j hji
    rw [hvalV_XD i (t_spec j)]
    obtain ⟨y, hy⟩ := hb_coset i (t_spec j)
    have hne : t_spec j ≠ t_spec i := fun h => hji (t_spec.injective h)
    have hmem_range : t_spec j ∈ Set.range t_spec := ⟨j, rfl⟩
    simp only [u, m, hne, ite_false, hmem_range, ite_true] at hy
    have hunit : IsUnit (b i (t_spec j)) := by
      rw [hy]
      by_contra hnu
      have hmem : 1 + ϖ i * y ∈ IsLocalRing.maximalIdeal (V i) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hϖ_mem : ϖ i * y ∈ IsLocalRing.maximalIdeal (V i) := by
        rw [(hϖ i).maximalIdeal_eq, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      have h1 : (1 : V i) ∈ IsLocalRing.maximalIdeal (V i) := by
        have := (IsLocalRing.maximalIdeal (V i)).sub_mem hmem hϖ_mem
        simp at this
      exact (IsLocalRing.maximalIdeal.isMaximal (V i)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit hunit.unit
  -- Divisibility in `D`: `a ∣ c` in `D` iff `∀ i, addVal (valV i a) ≤ addVal (valV i c)`
  have hdvd_D : ∀ {a c : D}, a ≠ 0 →
      (∀ i, IsDiscreteValuationRing.addVal (V i) (valV i a) ≤
        IsDiscreteValuationRing.addVal (V i) (valV i c)) → a ∣ c := by
    intro a c ha hle
    have haL : (a : L) ≠ 0 := fun h => ha (Subtype.ext h)
    have hmemD : (c : L) / (a : L) ∈ D := by
      refine Subring.mem_iInf.mpr fun i => ?_
      have hdvd_i : valV i a ∣ valV i c :=
        (IsDiscreteValuationRing.addVal_le_iff_dvd).mp (hle i)
      obtain ⟨w, hw⟩ := hdvd_i
      refine ⟨w, ?_⟩
      have ha_ne : algebraMap (V i) (FractionRing (V i)) (valV i a) ≠ 0 := by
        intro hz
        have : valV i a = 0 := IsFractionRing.injective (V i) (FractionRing (V i))
          (by rw [hz, map_zero])
        exact ha (hvalV_inj i (by rw [this, map_zero]))
      rw [map_div₀, ← hvalV i c, ← hvalV i a, hw, map_mul]
      exact (mul_div_cancel_left₀ _ ha_ne).symm
    refine ⟨⟨(c : L) / (a : L), hmemD⟩, ?_⟩
    apply Subtype.ext
    change (c : L) = (a : L) * ((c : L) / (a : L))
    exact (mul_div_cancel₀ _ haL).symm
  -- Unit criterion in `D`: `w ∈ D` is a unit iff `∀ i, addVal (valV i w) = 0`
  have hisUnit_D : ∀ {w : D},
      (∀ i, IsDiscreteValuationRing.addVal (V i) (valV i w) = 0) → IsUnit w := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have := hw i₀
      rw [h0, map_zero, IsDiscreteValuationRing.addVal_zero] at this
      exact absurd this (by decide)
    have hdvd1 : w ∣ 1 := hdvd_D hw0 fun i => by
      rw [hw i, map_one, IsDiscreteValuationRing.addVal_one]
    exact isUnit_of_dvd_one hdvd1
  -- Helper: `addVal` turns a finite product into a finite sum
  have addVal_finset_prod : ∀ (i : ι) (s : Finset ι) (f : ι → V i),
      IsDiscreteValuationRing.addVal (V i) (∏ j ∈ s, f j) =
      ∑ j ∈ s, IsDiscreteValuationRing.addVal (V i) (f j) := by
    intro i s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]
  -- Helper: ultrametric strict-minimum lemma for `addVal`
  have addVal_add_eq_of_lt : ∀ (i : ι) {x y : V i},
      IsDiscreteValuationRing.addVal (V i) x < IsDiscreteValuationRing.addVal (V i) y →
      IsDiscreteValuationRing.addVal (V i) (x + y) = IsDiscreteValuationRing.addVal (V i) x := by
    intro i x y hlt
    have hge : IsDiscreteValuationRing.addVal (V i) x ≤
        IsDiscreteValuationRing.addVal (V i) (x + y) := by
      have := IsDiscreteValuationRing.addVal_add (R := V i) (a := x) (b := y)
      rwa [min_eq_left (le_of_lt hlt)] at this
    have hle : IsDiscreteValuationRing.addVal (V i) (x + y) ≤
        IsDiscreteValuationRing.addVal (V i) x := by
      by_contra hgt
      push Not at hgt
      have hneg : IsDiscreteValuationRing.addVal (V i) (-y) =
          IsDiscreteValuationRing.addVal (V i) y := by
        have h1 : (-y : V i) = (-1 : (V i)ˣ) * y := by simp
        rw [h1, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add]
      have hmin : min (IsDiscreteValuationRing.addVal (V i) (x + y))
          (IsDiscreteValuationRing.addVal (V i) (-y)) ≤
          IsDiscreteValuationRing.addVal (V i) ((x + y) + (-y)) :=
        IsDiscreteValuationRing.addVal_add
      rw [add_neg_cancel_right, hneg] at hmin
      have hstrict : IsDiscreteValuationRing.addVal (V i) x <
          min (IsDiscreteValuationRing.addVal (V i) (x + y))
            (IsDiscreteValuationRing.addVal (V i) y) := lt_min hgt hlt
      exact not_lt_of_ge hmin hstrict
    exact le_antisymm hle hge
  -- Helper: `yD i = ∏_{j ≠ i} xD j` satisfies `v_i(yD i) = 0` and `v_k(yD i) = 1` for `k ≠ i`
  let yD : ι → D := fun i => ∏ j ∈ Finset.univ.erase i, xD j
  have hval_yD_same : ∀ i, IsDiscreteValuationRing.addVal (V i) (valV i (yD i)) = 0 := by
    intro i
    have hmap : valV i (yD i) = ∏ j ∈ Finset.univ.erase i, valV i (xD j) := by
      simp [yD, map_prod]
    rw [hmap, addVal_finset_prod]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact hval_xD_ne i j (Finset.ne_of_mem_erase hj)
  have hval_yD_ne : ∀ i k, k ≠ i →
      IsDiscreteValuationRing.addVal (V k) (valV k (yD i)) = 1 := by
    intro i k hki
    have hmap : valV k (yD i) = ∏ j ∈ Finset.univ.erase i, valV k (xD j) := by
      simp [yD, map_prod]
    rw [hmap, addVal_finset_prod]
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    rw [Finset.sum_eq_single k]
    · exact hval_xD_same k
    · intro j _ hjk
      exact hval_xD_ne k j hjk
    · intro hk'; exact absurd hk_mem hk'
  -- Prove `D` is a PID
  have : IsPrincipalIdealRing D := by
    refine ⟨fun J => ?_⟩
    by_cases hJ : J = ⊥
    · subst hJ
      exact ⟨⟨0, by simp⟩⟩
    have hJne : ∃ a ∈ J, a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hJ
      ext x
      exact ⟨fun hx => by simp [hall x hx], fun hx => by simp [Ideal.mem_bot.mp hx]⟩
    have hmin_ex : ∀ i, ∃ a ∈ J, a ≠ 0 ∧ ∀ c ∈ J,
        IsDiscreteValuationRing.addVal (V i) (valV i a) ≤
        IsDiscreteValuationRing.addVal (V i) (valV i c) := by
      intro i
      let S : Set ℕ := {k : ℕ | ∃ a ∈ J, a ≠ 0 ∧
        IsDiscreteValuationRing.addVal (V i) (valV i a) = (k : ℕ∞)}
      have hSne : S.Nonempty := by
        obtain ⟨a, haJ, ha0⟩ := hJne
        have hva0 : valV i a ≠ 0 := fun h => ha0 (hvalV_inj i (by rw [h, map_zero]))
        have htop : IsDiscreteValuationRing.addVal (V i) (valV i a) ≠ ⊤ :=
          fun ht => hva0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp htop
        exact ⟨k, a, haJ, ha0, hk⟩
      obtain ⟨a, haJ, ha0, ha_val⟩ := Nat.find_spec hSne
      refine ⟨a, haJ, ha0, fun c hcJ => ?_⟩
      by_cases hc0 : c = 0
      · subst hc0; rw [map_zero, IsDiscreteValuationRing.addVal_zero]; exact le_top
      · have hvc0 : valV i c ≠ 0 := fun h => hc0 (hvalV_inj i (by rw [h, map_zero]))
        have hctop : IsDiscreteValuationRing.addVal (V i) (valV i c) ≠ ⊤ :=
          fun ht => hvc0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
        obtain ⟨kc, hkc⟩ := Option.ne_none_iff_exists'.mp hctop
        rw [ha_val, hkc]
        exact Nat.cast_le.mpr (Nat.find_min' hSne ⟨c, hcJ, hc0, hkc⟩)
    let aMin : ι → D := fun i => Classical.choose (hmin_ex i)
    have haMin_J : ∀ i, aMin i ∈ J := fun i => (Classical.choose_spec (hmin_ex i)).1
    have haMin_ne : ∀ i, aMin i ≠ 0 := fun i => (Classical.choose_spec (hmin_ex i)).2.1
    have haMin_le : ∀ i c, c ∈ J →
        IsDiscreteValuationRing.addVal (V i) (valV i (aMin i)) ≤
        IsDiscreteValuationRing.addVal (V i) (valV i c) :=
      fun i c hc => (Classical.choose_spec (hmin_ex i)).2.2 c hc
    have hmi_ex : ∀ i, ∃ k : ℕ,
        IsDiscreteValuationRing.addVal (V i) (valV i (aMin i)) = (k : ℕ∞) := by
      intro i
      have hva0 : valV i (aMin i) ≠ 0 := fun h => haMin_ne i (hvalV_inj i (by rw [h, map_zero]))
      have htop : IsDiscreteValuationRing.addVal (V i) (valV i (aMin i)) ≠ ⊤ :=
        fun ht => hva0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
      exact Option.ne_none_iff_exists'.mp htop
    let mMin : ι → ℕ := fun i => Classical.choose (hmi_ex i)
    have hmMin : ∀ i, IsDiscreteValuationRing.addVal (V i) (valV i (aMin i)) = (mMin i : ℕ∞) :=
      fun i => Classical.choose_spec (hmi_ex i)
    let g : D := ∏ i : ι, xD i ^ mMin i
    have hval_g : ∀ k, IsDiscreteValuationRing.addVal (V k) (valV k g) = (mMin k : ℕ∞) := by
      intro k
      have hmap : valV k g = ∏ i : ι, valV k (xD i) ^ mMin i := by
        simp [g, map_prod, map_pow]
      rw [hmap, addVal_finset_prod]
      have hsingle : ∀ i : ι, IsDiscreteValuationRing.addVal (V k) (valV k (xD i) ^ mMin i) =
          if i = k then (mMin k : ℕ∞) else 0 := by
        intro i
        rw [IsDiscreteValuationRing.addVal_pow]
        by_cases hik : i = k
        · subst hik; rw [hval_xD_same, nsmul_eq_mul, mul_one, if_pos rfl]
        · rw [hval_xD_ne k i hik, smul_zero, if_neg hik]
      simp [hsingle]
    have hg_ne : g ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have := hval_g i₀
      rw [h0, map_zero, IsDiscreteValuationRing.addVal_zero] at this
      exact absurd this (by simp)
    refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
    · intro c hcJ
      rw [Ideal.mem_span_singleton]
      exact hdvd_D hg_ne fun i => by
        rw [hval_g i, ← hmMin i]
        exact haMin_le i c hcJ
    · rw [Ideal.span_singleton_le_iff_mem]
      -- Each `aMin i = g * c_i` with `v_i(c_i) = 0`
      have hci_ex : ∀ i, ∃ c : D, aMin i = g * c := fun i =>
        hdvd_D hg_ne fun k => by
          rw [hval_g k, ← hmMin k]
          exact haMin_le k (aMin i) (haMin_J i)
      let cMin : ι → D := fun i => Classical.choose (hci_ex i)
      have hcMin : ∀ i, aMin i = g * cMin i := fun i => Classical.choose_spec (hci_ex i)
      have hval_cMin : ∀ i, IsDiscreteValuationRing.addVal (V i) (valV i (cMin i)) = 0 := by
        intro i
        have h1 : IsDiscreteValuationRing.addVal (V i) (valV i (aMin i)) =
            IsDiscreteValuationRing.addVal (V i) (valV i g) +
            IsDiscreteValuationRing.addVal (V i) (valV i (cMin i)) := by
          rw [hcMin i, map_mul, IsDiscreteValuationRing.addVal_mul]
        rw [hmMin i, hval_g i] at h1
        -- `(mMin i : ℕ∞) = (mMin i : ℕ∞) + v` implies `v = 0`
        cases hv : IsDiscreteValuationRing.addVal (V i) (valV i (cMin i)) with
        | top => rw [hv, add_top] at h1; exact absurd h1 (by simp)
        | coe n =>
          rw [hv, ← Nat.cast_add] at h1
          have hn0 : n = 0 := by
            have := Nat.cast_injective (R := ℕ∞) h1
            omega
          simp [hn0]
      let w : D := ∑ i : ι, yD i * cMin i
      have hw_unit : IsUnit w := by
        apply hisUnit_D
        intro k
        have hsum_split : valV k w = valV k (yD k * cMin k) +
            ∑ i ∈ Finset.univ.erase k, valV k (yD i * cMin i) := by
          simp only [w, map_sum]
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        rw [hsum_split]
        have hterm_k : IsDiscreteValuationRing.addVal (V k) (valV k (yD k * cMin k)) = 0 := by
          rw [map_mul, IsDiscreteValuationRing.addVal_mul, hval_yD_same k, hval_cMin k, add_zero]
        have hrest_pos : (1 : ℕ∞) ≤
            IsDiscreteValuationRing.addVal (V k)
              (∑ i ∈ Finset.univ.erase k, valV k (yD i * cMin i)) := by
          have haux : ∀ s : Finset ι, (∀ i ∈ s, i ≠ k) →
              (1 : ℕ∞) ≤
                IsDiscreteValuationRing.addVal (V k) (∑ i ∈ s, valV k (yD i * cMin i)) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              intro _; rw [Finset.sum_empty, IsDiscreteValuationRing.addVal_zero]; exact le_top
            | @insert a s ha ih =>
              intro hs
              rw [Finset.sum_insert ha]
              have h1 : (1 : ℕ∞) ≤
                  IsDiscreteValuationRing.addVal (V k) (valV k (yD a * cMin a)) := by
                rw [map_mul, IsDiscreteValuationRing.addVal_mul,
                  hval_yD_ne a k (Ne.symm (hs a (Finset.mem_insert_self a s)))]
                exact le_self_add
              have h2 := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
              exact (le_min h1 h2).trans IsDiscreteValuationRing.addVal_add
          exact haux (Finset.univ.erase k) fun i hi => Finset.ne_of_mem_erase hi
        rw [addVal_add_eq_of_lt k (by rw [hterm_k]; exact lt_of_lt_of_le (by decide) hrest_pos),
          hterm_k]
      have hgw_mem : g * w ∈ J := by
        have hgw_eq : g * w = ∑ i : ι, yD i * aMin i := by
          simp only [w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcMin i]; ring
        rw [hgw_eq]
        exact J.sum_mem fun i _ => J.mul_mem_left _ (haMin_J i)
      obtain ⟨winv, hwinv⟩ := hw_unit.exists_right_inv
      have hg_eq : g = (g * w) * winv := by rw [mul_assoc, hwinv, mul_one]
      rw [hg_eq]
      exact J.mul_mem_right _ hgw_mem
  have : IsDedekindDomain D := IsPrincipalIdealRing.isDedekindDomain D
  -- Build surjective ring hom `Φ : D →+* ∀ i, A i`
  let Φ : D →+* ∀ i, A i := RingHom.pi fun i => (q i).comp (valV i)
  have hΦ_surj : Function.Surjective Φ := by
    intro r
    let E : ℕ := Finset.univ.sup e
    have hunit_yD : ∀ i, IsUnit (q i (valV i (yD i ^ E))) := by
      intro i
      have hv0 : IsDiscreteValuationRing.addVal (V i) (valV i (yD i ^ E)) = 0 := by
        rw [map_pow, IsDiscreteValuationRing.addVal_pow, hval_yD_same i, smul_zero]
      have hdvd1 : valV i (yD i ^ E) ∣ 1 := by
        rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hv0, IsDiscreteValuationRing.addVal_one]
      exact (isUnit_of_dvd_one hdvd1).map (q i)
    have hzero_yD : ∀ i k, k ≠ i → q k (valV k (yD i ^ E)) = 0 := by
      intro i k hki
      rw [← RingHom.mem_ker, hker_eq k, Ideal.mem_span_singleton,
        ← IsDiscreteValuationRing.addVal_le_iff_dvd]
      rw [(hϖ k).addVal_pow, map_pow, IsDiscreteValuationRing.addVal_pow, hval_yD_ne i k hki,
        nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Finset.le_sup (f := e) (Finset.mem_univ k))
    have hpick : ∀ i, ∃ t : T, q i (valV i (XD t)) = r i * ↑((hunit_yD i).unit⁻¹) := by
      intro i
      obtain ⟨t, ht_not, ht_eq⟩ := htarget_surj i (r i * ↑((hunit_yD i).unit⁻¹))
      refine ⟨t, ?_⟩
      rw [hvalV_XD i t]
      obtain ⟨y, hy⟩ := hb_coset i t
      have ht_ne : t ≠ t_spec i := fun h => ht_not ⟨i, h.symm⟩
      simp only [u, m, ht_ne, ite_false, ht_not] at hy
      rw [hy, map_add, map_mul, hsec i, ht_eq]
      have hker_pow : q i (ϖ i ^ e i) = 0 :=
        RingHom.mem_ker.mp (by rw [hker_eq i]; exact Ideal.subset_span rfl)
      rw [hker_pow, zero_mul, add_zero]
    let tPick : ι → T := fun i => Classical.choose (hpick i)
    have htPick : ∀ i, q i (valV i (XD (tPick i))) = r i * ↑((hunit_yD i).unit⁻¹) :=
      fun i => Classical.choose_spec (hpick i)
    refine ⟨∑ i : ι, yD i ^ E * XD (tPick i), ?_⟩
    funext k
    simp only [Φ, map_sum, map_mul, RingHom.pi_apply, RingHom.comp_apply]
    rw [Finset.sum_eq_single k]
    · rw [htPick k, ← mul_assoc, mul_comm (q k (valV k (yD k ^ E))) (r k), mul_assoc]
      have hinv : q k (valV k (yD k ^ E)) * ↑((hunit_yD k).unit⁻¹) = 1 :=
        (hunit_yD k).unit.mul_inv
      rw [hinv, mul_one]
    · intro i _ hik
      rw [hzero_yD i k (Ne.symm hik), zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  exact ⟨D, inferInstance, inferInstance, RingHom.ker Φ,
    ⟨RingHom.quotientKerEquivOfSurjective hΦ_surj⟩⟩

end PIDIntersection

end MO244099

namespace MO244099Lift

open scoped Cardinal

universe u

/-! ## Section 3A: Characteristic 0 local Artinian PIR lift via PowerSeries -/

section CharZeroLift

/-- Polynomial Taylor expansion to first order: for any `f : Polynomial S`,
`eval₂ φ (u + h) f - (eval₂ φ u f + h * eval₂ φ u f.derivative)` is divisible by `h ^ 2`. -/
lemma eval₂_add_taylor {S A : Type*} [CommRing S] [CommRing A]
    (φ : S →+* A) (u h : A) (f : Polynomial S) :
    ∃ q : A, Polynomial.eval₂ φ (u + h) f =
      Polynomial.eval₂ φ u f + h * Polynomial.eval₂ φ u f.derivative + h ^ 2 * q := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.derivative_add]
    linear_combination hq₁ + hq₂
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      have hder : (Polynomial.monomial (n + 1) a).derivative =
          ((n + 1 : ℕ) : S) • Polynomial.monomial n a := by
        rw [Polynomial.derivative_monomial]
        ext k
        simp [Polynomial.coeff_monomial, mul_comm]
      have h1 : Polynomial.eval₂ φ (u + h) (Polynomial.monomial (n + 1) a) =
          (u + h) * Polynomial.eval₂ φ (u + h) (Polynomial.monomial n a) := by
        simp only [Polynomial.eval₂_monomial, pow_succ]
        ring
      have h2 : Polynomial.eval₂ φ u (Polynomial.monomial (n + 1) a) =
          u * Polynomial.eval₂ φ u (Polynomial.monomial n a) := by
        simp only [Polynomial.eval₂_monomial, pow_succ]
        ring
      have h3 : Polynomial.eval₂ φ u (Polynomial.monomial (n + 1) a).derivative =
          Polynomial.eval₂ φ u (Polynomial.monomial n a) +
            u * Polynomial.eval₂ φ u (Polynomial.monomial n a).derivative := by
        simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, map_mul, map_natCast, pow_succ]
          push_cast
          ring
      refine ⟨(u + h) * q + Polynomial.eval₂ φ u (Polynomial.monomial n a).derivative, ?_⟩
      rw [h1, hq, h2, h3]
      ring

/-- Every local Artinian ring `(A, m)` whose residue field `k = A ⧸ m` has characteristic 0
admits a coefficient field `σ : k →+* A` lifting `Ideal.Quotient.mk m`. -/
lemma exists_coeff_field_charZero (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CharZero (A ⧸ IsLocalRing.maximalIdeal A)] :
    ∃ σ : (A ⧸ IsLocalRing.maximalIdeal A) →+* A,
      ∀ r, Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (σ r) = r := by
  classical
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let : Field k := Ideal.Quotient.field m
  let mk : A →+* k := Ideal.Quotient.mk m
  have hm_nilp : ∃ N : ℕ, m ^ N = ⊥ := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
    refine ⟨N, ?_⟩
    have hm_le : m ≤ nilradical A := by
      intro x hx
      rw [nilradical, Ideal.mem_radical_iff]
      have hjac : m = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
      have hnil := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
      obtain ⟨M, hM⟩ := hnil
      refine ⟨M, ?_⟩
      have : x ^ M ∈ m ^ M := Ideal.pow_mem_pow hx M
      rw [hjac, hM] at this
      exact Ideal.mem_bot.mp this
    exact le_antisymm ((pow_le_pow_left' hm_le N).trans (le_of_eq hN)) bot_le
  obtain ⟨N, hN⟩ := hm_nilp
  have hisUnit_of_mk_ne : ∀ x : A, mk x ≠ 0 → IsUnit x := by
    intro x hx
    by_contra hnu
    have hxm : x ∈ m := (IsLocalRing.mem_maximalIdeal x).mpr hnu
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr hxm)
  -- Partial lifts `(S, φ)` where `S : Subfield k` and `φ : S →+* A` lifts `Subtype.val`
  let Lift := { p : Σ S : Subfield k, S →+* A // ∀ x : p.1, mk (p.2 x) = x.1 }
  let leLift : Lift → Lift → Prop := fun p q =>
    ∃ h : p.1.1 ≤ q.1.1, ∀ x : p.1.1, q.1.2 ⟨x.1, h x.2⟩ = p.1.2 x
  have hle_refl : ∀ p : Lift, leLift p p := fun _ => ⟨le_rfl, fun _ => rfl⟩
  have hle_trans : ∀ p q r : Lift, leLift p q → leLift q r → leLift p r := by
    rintro p q r ⟨h1, hpq⟩ ⟨h2, hqr⟩
    exact ⟨h1.trans h2, fun x => (hqr ⟨x.1, h1 x.2⟩).trans (hpq x)⟩
  -- Base element: prime subfield `⊥ : Subfield k`
  have hrat_base : ∃ p₀ : Lift, True := by
    have hZ_unit : ∀ z : nonZeroDivisors ℤ, IsUnit (Int.castRingHom A z.1) := by
      intro z
      apply hisUnit_of_mk_ne
      have hz0 : (z.1 : ℤ) ≠ 0 := nonZeroDivisors.ne_zero z.2
      change mk (z.1 : A) ≠ 0
      rw [map_intCast]
      exact Int.cast_ne_zero.mpr hz0
    let ratToA : ℚ →+* A := IsLocalization.lift hZ_unit
    have hrat_mk : ∀ q : ℚ, mk (ratToA q) = (q : k) := by
      intro q
      have hcomp : mk.comp ratToA = Rat.castHom k := by
        apply RingHom.ext
        intro r
        have h1 : (mk.comp ratToA).comp (Int.castRingHom ℚ) =
            (Rat.castHom k).comp (Int.castRingHom ℚ) := by
          ext z
          change mk (ratToA (z : ℚ)) = ((z : ℚ) : k)
          have hlift : ratToA (z : ℚ) = (z : A) := IsLocalization.lift_eq hZ_unit z
          rw [hlift, map_intCast, Rat.cast_intCast]
        exact RingHom.congr_fun
          (IsLocalization.ringHom_ext (nonZeroDivisors ℤ) h1) r
      exact RingHom.congr_fun hcomp q
    have hrange : (Rat.castHom k).fieldRange = ⊥ := by
      apply le_antisymm
      · rintro _ ⟨q, rfl⟩
        exact SubfieldClass.ratCast_mem (⊥ : Subfield k) q
      · exact bot_le
    let eRat : ℚ ≃+* (⊥ : Subfield k) := RingEquiv.ofBijective
      ({ toFun := fun q => ⟨(q : k), SubfieldClass.ratCast_mem (⊥ : Subfield k) q⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun a b => Subtype.ext (by simp)
         map_zero' := Subtype.ext (by simp)
         map_add' := fun a b => Subtype.ext (by simp) } : ℚ →+* (⊥ : Subfield k))
      ⟨fun a b hab => Rat.cast_injective (congr_arg Subtype.val hab), fun x => by
        have hx : x.1 ∈ (Rat.castHom k).fieldRange := by rw [hrange]; exact x.2
        obtain ⟨q, hq⟩ := hx
        exact ⟨q, Subtype.ext hq⟩⟩
    let botToRat : (⊥ : Subfield k) →+* ℚ := eRat.symm.toRingHom
    have hbotToRat_eq : ∀ x : (⊥ : Subfield k), ((botToRat x : ℚ) : k) = x.1 := fun x =>
      congr_arg Subtype.val (eRat.apply_symm_apply x)
    refine ⟨⟨⟨⊥, ratToA.comp botToRat⟩, fun x => ?_⟩, trivial⟩
    change mk (ratToA (botToRat x)) = x.1
    rw [hrat_mk, hbotToRat_eq]
  obtain ⟨p₀, _⟩ := hrat_base
  -- Apply Zorn's Lemma on `(Lift, leLift)`
  have hzorn : ∀ c : Set Lift, IsChain leLift c → ∃ ub : Lift, ∀ p ∈ c, leLift p ub := by
    intro c hc
    by_cases hce : c.Nonempty
    · have htot : ∀ {p q : Lift}, p ∈ c → q ∈ c → leLift p q ∨ leLift q p := fun {p q} hp hq =>
        if h : p = q then Or.inl (h ▸ hle_refl p) else hc hp hq h
      let S_union : Set k := ⋃ p : c, (p.1.1.1 : Set k)
      have hdir : ∀ x ∈ S_union, ∀ y ∈ S_union,
          ∃ p ∈ c, x ∈ p.1.1 ∧ y ∈ p.1.1 := by
        intro x hx y hy
        obtain ⟨_, ⟨⟨p, hp⟩, rfl⟩, hxp⟩ := hx
        obtain ⟨_, ⟨⟨q, hq⟩, rfl⟩, hyq⟩ := hy
        rcases htot hp hq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨q, hq, h1 hxp, hyq⟩
        · exact ⟨p, hp, hxp, h2 hyq⟩
      obtain ⟨p_ne, hp_ne⟩ := hce
      let S_ub : Subfield k := {
        carrier := S_union
        mul_mem' := fun hx hy => by
          obtain ⟨p, hp, hxp, hyp⟩ := hdir _ hx _ hy
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.1.1.mul_mem hxp hyp⟩
        one_mem' := Set.mem_iUnion.mpr ⟨⟨p_ne, hp_ne⟩, p_ne.1.1.one_mem⟩
        add_mem' := fun hx hy => by
          obtain ⟨p, hp, hxp, hyp⟩ := hdir _ hx _ hy
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.1.1.add_mem hxp hyp⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨⟨p_ne, hp_ne⟩, p_ne.1.1.zero_mem⟩
        neg_mem' := fun hx => by
          obtain ⟨_, ⟨⟨p, hp⟩, rfl⟩, hxp⟩ := hx
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.1.1.neg_mem hxp⟩
        inv_mem' := by
          rintro x hx
          obtain ⟨_, ⟨⟨p, hp⟩, rfl⟩, hxp⟩ := hx
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.1.1.inv_mem hxp⟩
      }
      have hcompat : ∀ (p q : Lift), p ∈ c → q ∈ c → ∀ (x : k) (hp : x ∈ p.1.1) (hq : x ∈ q.1.1),
          p.1.2 ⟨x, hp⟩ = q.1.2 ⟨x, hq⟩ := by
        intro p q hp hq x hxp hxq
        rcases htot hp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (h2 ⟨x, hxp⟩).symm
        · exact h2 ⟨x, hxq⟩
      let pick : ∀ x : S_ub, { p : Lift // p ∈ c ∧ x.1 ∈ p.1.1 } := fun x =>
        ⟨Classical.choose (Set.mem_iUnion.mp x.2) |>.1,
          (Classical.choose (Set.mem_iUnion.mp x.2)).2,
          Classical.choose_spec (Set.mem_iUnion.mp x.2)⟩
      let φ_ub : S_ub →+* A := {
        toFun := fun x => (pick x).1.1.2 ⟨x.1, (pick x).2.2⟩
        map_one' := by
          have := hcompat (pick 1).1 p_ne (pick 1).2.1 hp_ne 1 (pick 1).2.2 p_ne.1.1.one_mem
          change (pick 1).1.1.2 ⟨1, (pick 1).2.2⟩ = 1
          rw [this]; exact map_one p_ne.1.2
        map_mul' := fun x y => by
          obtain ⟨p, hp, hxp, hyp⟩ := hdir x.1 x.2 y.1 y.2
          rw [hcompat (pick (x * y)).1 p (pick _).2.1 hp _ (pick _).2.2 (p.1.1.mul_mem hxp hyp),
            hcompat (pick x).1 p (pick x).2.1 hp _ (pick x).2.2 hxp,
            hcompat (pick y).1 p (pick y).2.1 hp _ (pick y).2.2 hyp]
          exact map_mul p.1.2 ⟨x.1, hxp⟩ ⟨y.1, hyp⟩
        map_zero' := by
          have := hcompat (pick 0).1 p_ne (pick 0).2.1 hp_ne 0 (pick 0).2.2 p_ne.1.1.zero_mem
          change (pick 0).1.1.2 ⟨0, (pick 0).2.2⟩ = 0
          rw [this]; exact map_zero p_ne.1.2
        map_add' := fun x y => by
          obtain ⟨p, hp, hxp, hyp⟩ := hdir x.1 x.2 y.1 y.2
          rw [hcompat (pick (x + y)).1 p (pick _).2.1 hp _ (pick _).2.2 (p.1.1.add_mem hxp hyp),
            hcompat (pick x).1 p (pick x).2.1 hp _ (pick x).2.2 hxp,
            hcompat (pick y).1 p (pick y).2.1 hp _ (pick y).2.2 hyp]
          exact map_add p.1.2 ⟨x.1, hxp⟩ ⟨y.1, hyp⟩
      }
      refine ⟨⟨⟨S_ub, φ_ub⟩, fun x => (pick x).1.2 ⟨x.1, (pick x).2.2⟩⟩, fun p hp => ?_⟩
      refine ⟨fun x hx => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hx⟩, fun x => ?_⟩
      exact hcompat (pick ⟨x.1, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, x.2⟩⟩).1 p
        (pick _).2.1 hp x.1 (pick _).2.2 x.2
    · exact ⟨p₀, fun p hp => absurd ⟨p, hp⟩ hce⟩
  obtain ⟨pmax, hpmax⟩ :=
    exists_maximal_of_chains_bounded hzorn (fun h1 h2 => hle_trans _ _ _ h1 h2)
  -- Show `pmax.1.1 = ⊤`
  have htop : pmax.1.1 = ⊤ := by
    by_contra hntop
    have hex : ∃ a : k, a ∉ pmax.1.1 := by
      by_contra hall
      push Not at hall
      apply hntop
      ext x
      exact ⟨fun _ => trivial, fun _ => hall x⟩
    obtain ⟨a, ha⟩ := hex
    let S := pmax.1.1
    let φ := pmax.1.2
    have hφ_mk : ∀ x : S, mk (φ x) = x.1 := pmax.2
    -- Helper: `mk (eval₂ φ u f) = eval₂ S.subtype a f`
    have hmk_eval₂ : ∀ (u : A) (hu : mk u = a) (f : Polynomial S),
        mk (Polynomial.eval₂ φ u f) = Polynomial.eval₂ S.subtype a f := by
      intro u hu f
      rw [Polynomial.hom_eval₂, hu]
      congr 1
      ext x; exact hφ_mk x
    -- Case split: `a` transcendental vs algebraic over `S`
    by_cases halg : ∃ f : Polynomial S, f ≠ 0 ∧ Polynomial.eval₂ S.subtype a f = 0
    · -- Algebraic case: lift root of `minpoly` via Newton's method
      have hmin_ex : ∃ f : Polynomial S, f ≠ 0 ∧ Polynomial.eval₂ S.subtype a f = 0 ∧
          ∀ g : Polynomial S, g ≠ 0 → Polynomial.eval₂ S.subtype a g = 0 →
            f.natDegree ≤ g.natDegree := by
        let Dset : Set ℕ := {d | ∃ f : Polynomial S, f ≠ 0 ∧
          Polynomial.eval₂ S.subtype a f = 0 ∧ f.natDegree = d}
        obtain ⟨f₀, hf₀, hf₀a⟩ := halg
        have hne : Dset.Nonempty := ⟨f₀.natDegree, f₀, hf₀, hf₀a, rfl⟩
        obtain ⟨f, hf0, hfa, hfd⟩ := Nat.find_spec hne
        exact ⟨f, hf0, hfa, fun g hg0 hga => hfd ▸ Nat.find_min' hne ⟨g, hg0, hga, rfl⟩⟩
      obtain ⟨P, hP0, hPa, hPmin⟩ := hmin_ex
      have hPdeg_pos : 0 < P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : P.coeff 0 ≠ 0 := fun hc => hP0 (by rw [hconst, hc, map_zero])
        rw [hconst, Polynomial.eval₂_C] at hPa
        exact hc0 (Subtype.ext hPa)
      have hPder_ne : P.derivative ≠ 0 := by
        intro hdz
        have hlc : P.derivative.coeff (P.natDegree - 1) =
            (P.natDegree : S) * P.leadingCoeff := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hPdeg_pos, Polynomial.leadingCoeff,
            mul_comm]
          congr 1
          exact_mod_cast (Nat.sub_add_cancel hPdeg_pos)
        rw [hdz, Polynomial.coeff_zero] at hlc
        have hdeg_ne : (P.natDegree : S) ≠ 0 := by
          intro h
          have : (P.natDegree : k) = 0 := congr_arg Subtype.val h
          exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hPdeg_pos) this
        exact Polynomial.leadingCoeff_ne_zero.mpr hP0
          ((mul_eq_zero.mp hlc.symm).resolve_left hdeg_ne)
      have hPder_a : Polynomial.eval₂ S.subtype a P.derivative ≠ 0 := by
        intro hz
        have hle := hPmin P.derivative hPder_ne hz
        have hlt : P.derivative.natDegree < P.natDegree :=
          Polynomial.natDegree_derivative_lt hPdeg_pos.ne'
        omega
      -- Newton iteration: `∃ u : A, mk u = a ∧ eval₂ φ u P ∈ m ^ (2 ^ n)`
      have hnewton : ∀ n : ℕ, ∃ u : A, mk u = a ∧ Polynomial.eval₂ φ u P ∈ m ^ (2 ^ n) := by
        intro n
        induction n with
        | zero =>
          obtain ⟨u₀, hu₀⟩ := Ideal.Quotient.mk_surjective a
          refine ⟨u₀, hu₀, ?_⟩
          rw [pow_zero, pow_one, ← Ideal.Quotient.eq_zero_iff_mem, hmk_eval₂ u₀ hu₀ P, hPa]
        | succ n ih =>
          obtain ⟨u, hu, hru⟩ := ih
          let r := Polynomial.eval₂ φ u P
          let d := Polynomial.eval₂ φ u P.derivative
          have hd_unit : IsUnit d := hisUnit_of_mk_ne d (by rw [hmk_eval₂ u hu]; exact hPder_a)
          let h := -(r * ↑(hd_unit.unit⁻¹))
          have hh_mem : h ∈ m ^ (2 ^ n) :=
            (m ^ (2 ^ n)).neg_mem ((m ^ (2 ^ n)).mul_mem_right _ hru)
          refine ⟨u + h, ?_, ?_⟩
          · rw [map_add, hu]
            have hm_le : m ^ (2 ^ n) ≤ m := Ideal.pow_le_self (by positivity)
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le hh_mem), add_zero]
          · obtain ⟨q, hq⟩ := eval₂_add_taylor φ u h P
            rw [hq]
            have hcancel : r + h * d = 0 := by
              change r + -(r * ↑(hd_unit.unit⁻¹)) * d = 0
              rw [neg_mul, mul_assoc, hd_unit.val_inv_mul, mul_one, add_neg_cancel]
            change (r + h * d) + h ^ 2 * q ∈ m ^ (2 ^ (n + 1))
            rw [hcancel, zero_add]
            have hh2 : h ^ 2 ∈ m ^ (2 ^ (n + 1)) := by
              have hpow_eq : (m ^ (2 ^ n)) ^ 2 = m ^ (2 ^ (n + 1)) := by
                rw [← pow_mul, pow_succ]
              rw [← hpow_eq]
              exact Ideal.pow_mem_pow hh_mem 2
            exact (m ^ (2 ^ (n + 1))).mul_mem_right q hh2
      obtain ⟨u, hu, huN⟩ := hnewton N
      have hN_le : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
      have huP : Polynomial.eval₂ φ u P = 0 := by
        have hmem : Polynomial.eval₂ φ u P ∈ m ^ N := Ideal.pow_le_pow_right hN_le huN
        rw [hN, Ideal.mem_bot] at hmem
        exact hmem
      -- Show `P` divides any `g` vanishing at `a`
      have hPdvd : ∀ g : Polynomial S, Polynomial.eval₂ S.subtype a g = 0 → P ∣ g := by
        intro g hg
        let rem := g % P
        have hrem_a : Polynomial.eval₂ S.subtype a rem = 0 := by
          have hdiv : P * (g / P) + rem = g := EuclideanDomain.div_add_mod g P
          have hev := congr_arg (Polynomial.eval₂ S.subtype a) hdiv
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hPa, zero_mul, zero_add, hg] at hev
          exact hev
        have hrem0 : rem = 0 := by
          by_contra hr0
          have hlt : rem.natDegree < P.natDegree := Polynomial.natDegree_mod_lt g hPdeg_pos.ne'
          have hle := hPmin rem hr0 hrem_a
          omega
        exact ⟨g / P, by
          have hdiv := EuclideanDomain.div_add_mod g P
          rw [show g % P = 0 from hrem0, add_zero] at hdiv
          exact hdiv.symm⟩
      -- Show `S' = {eval₂ S.subtype a f | f : Polynomial S}` is a subfield of `k`
      let S'set : Set k := {x : k | ∃ f : Polynomial S, x = Polynomial.eval₂ S.subtype a f}
      let S' : Subfield k := {
        carrier := S'set
        mul_mem' := by
          rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
          exact ⟨f₁ * f₂, by simp [Polynomial.eval₂_mul]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
          exact ⟨f₁ + f₂, by simp [Polynomial.eval₂_add]⟩
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := by
          rintro _ ⟨f, rfl⟩
          exact ⟨-f, by simp [Polynomial.eval₂_neg]⟩
        inv_mem' := by
          rintro _ ⟨f, rfl⟩
          by_cases hf : Polynomial.eval₂ S.subtype a f = 0
          · rw [hf, inv_zero]; exact ⟨0, by simp⟩
          · have hndvd : ¬ (P ∣ f) := fun hd => by
              obtain ⟨c, rfl⟩ := hd
              exact hf (by rw [Polynomial.eval₂_mul, hPa, zero_mul])
            have hgcd_dvd : EuclideanDomain.gcd P f ∣ P := EuclideanDomain.gcd_dvd_left P f
            have hgcd_deg : (EuclideanDomain.gcd P f).natDegree = 0 := by
              by_contra hpos
              have hgcd_ne : EuclideanDomain.gcd P f ≠ 0 := fun hz =>
                hP0 (zero_dvd_iff.mp (hz ▸ hgcd_dvd))
              obtain ⟨q, hq⟩ := hgcd_dvd
              have hq_ne : q ≠ 0 := fun hqz => hP0 (by rw [hq, hqz, mul_zero])
              have hprod : Polynomial.eval₂ S.subtype a (EuclideanDomain.gcd P f) *
                  Polynomial.eval₂ S.subtype a q = 0 := by
                rw [← Polynomial.eval₂_mul, ← hq, hPa]
              rcases mul_eq_zero.mp hprod with hga | hqa
              · have hle := hPmin _ hgcd_ne hga
                have hP_dvd_gcd : P ∣ EuclideanDomain.gcd P f := hPdvd _ hga
                exact hndvd (hP_dvd_gcd.trans (EuclideanDomain.gcd_dvd_right P f))
              · have hle := hPmin q hq_ne hqa
                have hdeg_add : P.natDegree =
                    (EuclideanDomain.gcd P f).natDegree + q.natDegree := by
                  calc P.natDegree = (EuclideanDomain.gcd P f * q).natDegree :=
                        congr_arg Polynomial.natDegree hq
                    _ = (EuclideanDomain.gcd P f).natDegree + q.natDegree :=
                        Polynomial.natDegree_mul hgcd_ne hq_ne
                omega
            have hgcd_eq : EuclideanDomain.gcd P f =
                Polynomial.C ((EuclideanDomain.gcd P f).coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero hgcd_deg
            have hgcd_ne : EuclideanDomain.gcd P f ≠ 0 := fun hz =>
              hP0 (zero_dvd_iff.mp (hz ▸ hgcd_dvd))
            have hc0 : (EuclideanDomain.gcd P f).coeff 0 ≠ 0 := fun h =>
              hgcd_ne (by rw [hgcd_eq, h, map_zero])
            have hbez := EuclideanDomain.gcd_eq_gcd_ab P f
            let inv_c : S := ((EuclideanDomain.gcd P f).coeff 0)⁻¹
            refine ⟨Polynomial.C inv_c * EuclideanDomain.gcdB P f, ?_⟩
            have hev := congr_arg (Polynomial.eval₂ S.subtype a) hbez
            rw [hgcd_eq, Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              Polynomial.eval₂_mul, hPa, zero_mul, zero_add] at hev
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
            symm
            apply eq_inv_of_mul_eq_one_left
            calc (inv_c : k) * Polynomial.eval₂ S.subtype a (EuclideanDomain.gcdB P f) *
                  Polynomial.eval₂ S.subtype a f
                = (inv_c : k) * (Polynomial.eval₂ S.subtype a f *
                    Polynomial.eval₂ S.subtype a (EuclideanDomain.gcdB P f)) := by ring
              _ = (inv_c : k) * ((EuclideanDomain.gcd P f).coeff 0 : k) := by rw [← hev]; rfl
              _ = 1 := by
                  change (((inv_c * (EuclideanDomain.gcd P f).coeff 0 : S) : k)) = 1
                  rw [inv_mul_cancel₀ hc0, OneMemClass.coe_one]
      }
      have hwd_alg : ∀ f₁ f₂ : Polynomial S,
          Polynomial.eval₂ S.subtype a f₁ = Polynomial.eval₂ S.subtype a f₂ →
          Polynomial.eval₂ φ u f₁ = Polynomial.eval₂ φ u f₂ := by
        intro f₁ f₂ heq
        have hd : P ∣ (f₁ - f₂) := hPdvd (f₁ - f₂) (by rw [Polynomial.eval₂_sub, heq, sub_self])
        obtain ⟨c, hc⟩ := hd
        have hsub : Polynomial.eval₂ φ u (f₁ - f₂) = 0 := by
          rw [hc, Polynomial.eval₂_mul, huP, zero_mul]
        exact sub_eq_zero.mp (by rwa [← Polynomial.eval₂_sub])
      let φ' : S' →+* A := {
        toFun := fun x => Polynomial.eval₂ φ u (Classical.choose x.2)
        map_one' := by
          have := hwd_alg (Classical.choose (1 : S').2) 1
            ((Classical.choose_spec (1 : S').2).symm.trans (by simp))
          simpa using this
        map_mul' := fun x y => by
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          have := hwd_alg (Classical.choose (x * y).2)
            (Classical.choose x.2 * Classical.choose y.2)
            ((Classical.choose_spec (x * y).2).symm.trans (by
              change x.1 * y.1 = _
              rw [Polynomial.eval₂_mul, ← hx, ← hy]))
          simpa [Polynomial.eval₂_mul] using this
        map_zero' := by
          have := hwd_alg (Classical.choose (0 : S').2) 0
            ((Classical.choose_spec (0 : S').2).symm.trans (by simp))
          simpa using this
        map_add' := fun x y => by
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          have := hwd_alg (Classical.choose (x + y).2)
            (Classical.choose x.2 + Classical.choose y.2)
            ((Classical.choose_spec (x + y).2).symm.trans (by
              change x.1 + y.1 = _
              rw [Polynomial.eval₂_add, ← hx, ← hy]))
          simpa [Polynomial.eval₂_add] using this
      }
      have hφ'_mk : ∀ x : S', mk (φ' x) = x.1 := fun x => by
        change mk (Polynomial.eval₂ φ u (Classical.choose x.2)) = x.1
        rw [hmk_eval₂ u hu, ← Classical.choose_spec x.2]
      let p' : Lift := ⟨⟨S', φ'⟩, hφ'_mk⟩
      have hle : leLift pmax p' := by
        refine ⟨fun s hs => ⟨Polynomial.C ⟨s, hs⟩, by simp⟩, fun x => ?_⟩
        have h1 := hwd_alg (Classical.choose (⟨x.1, ⟨Polynomial.C x, by simp⟩⟩ : S').2)
          (Polynomial.C x)
          ((Classical.choose_spec (⟨x.1, ⟨Polynomial.C x, by simp⟩⟩ : S').2).symm.trans (by simp))
        simpa [p', φ'] using h1
      obtain ⟨hback, _⟩ := hpmax p' hle
      have haS' : a ∈ S' := ⟨Polynomial.X, by simp⟩
      exact ha (hback haS')
    · -- Transcendental case
      push Not at halg
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective a
      let S'set : Set k := {x : k | ∃ f g : Polynomial S, g ≠ 0 ∧
        x = Polynomial.eval₂ S.subtype a f / Polynomial.eval₂ S.subtype a g}
      let S' : Subfield k := {
        carrier := S'set
        mul_mem' := by
          rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
          exact ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, by
            simp [Polynomial.eval₂_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
          exact ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, by
            have h1 := halg g₁ hg₁
            have h2 := halg g₂ hg₂
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul]
            field_simp [h1, h2]⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro _ ⟨f, g, hg, rfl⟩
          exact ⟨-f, g, hg, by simp [Polynomial.eval₂_neg, neg_div]⟩
        inv_mem' := by
          rintro _ ⟨f, g, hg, rfl⟩
          by_cases hf : f = 0
          · subst hf; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨g, f, hf, by simp [inv_div]⟩
      }
      have hunit_eval : ∀ g : Polynomial S, g ≠ 0 → IsUnit (Polynomial.eval₂ φ u g) :=
        fun g hg => hisUnit_of_mk_ne _ (by rw [hmk_eval₂ u hu g]; exact halg g hg)
      have hmul_cancel : ∀ {w x y : A}, IsUnit w → x * w = y * w → x = y := by
        intro w x y hw hxy
        calc x = x * (w * ↑(hw.unit⁻¹)) := by rw [hw.mul_val_inv, mul_one]
          _ = (x * w) * ↑(hw.unit⁻¹) := by rw [mul_assoc]
          _ = (y * w) * ↑(hw.unit⁻¹) := by rw [hxy]
          _ = y := by rw [mul_assoc, hw.mul_val_inv, mul_one]
      have hwd : ∀ (f₁ g₁ f₂ g₂ : Polynomial S) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0),
          Polynomial.eval₂ S.subtype a f₁ / Polynomial.eval₂ S.subtype a g₁ =
          Polynomial.eval₂ S.subtype a f₂ / Polynomial.eval₂ S.subtype a g₂ →
          Polynomial.eval₂ φ u f₁ * ↑((hunit_eval g₁ hg₁).unit⁻¹) =
          Polynomial.eval₂ φ u f₂ * ↑((hunit_eval g₂ hg₂).unit⁻¹) := by
        intro f₁ g₁ f₂ g₂ hg₁ hg₂ heq
        have hcross_k : Polynomial.eval₂ S.subtype a (f₁ * g₂ - f₂ * g₁) = 0 := by
          have h1 := halg g₁ hg₁
          have h2 := halg g₂ hg₂
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, sub_eq_zero]
          exact (div_eq_div_iff h1 h2).mp heq
        have hcross : f₁ * g₂ = f₂ * g₁ := by
          by_contra hne
          exact halg _ (sub_ne_zero.mpr hne) hcross_k
        have hcross_A : Polynomial.eval₂ φ u f₁ * Polynomial.eval₂ φ u g₂ =
            Polynomial.eval₂ φ u f₂ * Polynomial.eval₂ φ u g₁ := by
          simpa [Polynomial.eval₂_mul] using congr_arg (Polynomial.eval₂ φ u) hcross
        apply hmul_cancel (hunit_eval g₁ hg₁)
        apply hmul_cancel (hunit_eval g₂ hg₂)
        calc Polynomial.eval₂ φ u f₁ * ↑((hunit_eval g₁ hg₁).unit⁻¹) *
              Polynomial.eval₂ φ u g₁ * Polynomial.eval₂ φ u g₂
            = Polynomial.eval₂ φ u f₁ * Polynomial.eval₂ φ u g₂ := by
              rw [mul_assoc (Polynomial.eval₂ φ u f₁), (hunit_eval g₁ hg₁).val_inv_mul, mul_one]
          _ = Polynomial.eval₂ φ u f₂ * Polynomial.eval₂ φ u g₁ := hcross_A
          _ = Polynomial.eval₂ φ u f₂ * ↑((hunit_eval g₂ hg₂).unit⁻¹) *
              Polynomial.eval₂ φ u g₁ * Polynomial.eval₂ φ u g₂ := by
              have h2 : ↑((hunit_eval g₂ hg₂).unit⁻¹) * (Polynomial.eval₂ φ u g₁ *
                  Polynomial.eval₂ φ u g₂) = Polynomial.eval₂ φ u g₁ := by
                rw [mul_comm (Polynomial.eval₂ φ u g₁), ← mul_assoc,
                  (hunit_eval g₂ hg₂).val_inv_mul, one_mul]
              rw [mul_assoc _ _ (Polynomial.eval₂ φ u g₂),
                mul_assoc (Polynomial.eval₂ φ u f₂), h2]
      let φ' : S' →+* A := {
        toFun := fun x =>
          let f := Classical.choose x.2
          let g := Classical.choose (Classical.choose_spec x.2)
          let hg := (Classical.choose_spec (Classical.choose_spec x.2)).1
          Polynomial.eval₂ φ u f * ↑((hunit_eval g hg).unit⁻¹)
        map_one' := by
          have h1 := hwd _ _ 1 1
            (Classical.choose_spec (Classical.choose_spec (1 : S').2)).1 one_ne_zero
            ((Classical.choose_spec (Classical.choose_spec (1 : S').2)).2.symm.trans (by simp))
          dsimp
          rw [h1]
          exact (hunit_eval 1 one_ne_zero).mul_val_inv
        map_mul' := fun x y => by
          let fx := Classical.choose x.2
          let gx := Classical.choose (Classical.choose_spec x.2)
          let hgx := (Classical.choose_spec (Classical.choose_spec x.2)).1
          let hx := (Classical.choose_spec (Classical.choose_spec x.2)).2
          let fy := Classical.choose y.2
          let gy := Classical.choose (Classical.choose_spec y.2)
          let hgy := (Classical.choose_spec (Classical.choose_spec y.2)).1
          let hy := (Classical.choose_spec (Classical.choose_spec y.2)).2
          have hxy := hwd _ _ (fx * fy) (gx * gy)
            (Classical.choose_spec (Classical.choose_spec (x * y).2)).1 (mul_ne_zero hgx hgy)
            ((Classical.choose_spec (Classical.choose_spec (x * y).2)).2.symm.trans (by
              change x.1 * y.1 = _
              rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, ← div_mul_div_comm, ← hx, ← hy]))
          dsimp
          rw [hxy]
          apply hmul_cancel (hunit_eval (gx * gy) (mul_ne_zero hgx hgy))
          rw [mul_assoc, (hunit_eval (gx * gy) (mul_ne_zero hgx hgy)).val_inv_mul, mul_one]
          change Polynomial.eval₂ φ u (fx * fy) =
            (Polynomial.eval₂ φ u fx * ↑((hunit_eval gx hgx).unit⁻¹)) *
            (Polynomial.eval₂ φ u fy * ↑((hunit_eval gy hgy).unit⁻¹)) *
            (Polynomial.eval₂ φ u (gx * gy))
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul]
          have h1 : (Polynomial.eval₂ φ u fx * ↑((hunit_eval gx hgx).unit⁻¹)) *
              (Polynomial.eval₂ φ u fy * ↑((hunit_eval gy hgy).unit⁻¹)) *
              (Polynomial.eval₂ φ u gx * Polynomial.eval₂ φ u gy) =
              Polynomial.eval₂ φ u fx * Polynomial.eval₂ φ u fy *
              (↑((hunit_eval gx hgx).unit⁻¹) * Polynomial.eval₂ φ u gx) *
              (↑((hunit_eval gy hgy).unit⁻¹) * Polynomial.eval₂ φ u gy) := by ring
          rw [h1, (hunit_eval gx hgx).val_inv_mul, (hunit_eval gy hgy).val_inv_mul,
            mul_one, mul_one]
        map_zero' := by
          have h0 := hwd _ _ 0 1
            (Classical.choose_spec (Classical.choose_spec (0 : S').2)).1 one_ne_zero
            ((Classical.choose_spec (Classical.choose_spec (0 : S').2)).2.symm.trans (by simp))
          dsimp
          rw [h0, Polynomial.eval₂_zero, zero_mul]
        map_add' := fun x y => by
          let fx := Classical.choose x.2
          let gx := Classical.choose (Classical.choose_spec x.2)
          let hgx := (Classical.choose_spec (Classical.choose_spec x.2)).1
          let hx := (Classical.choose_spec (Classical.choose_spec x.2)).2
          let fy := Classical.choose y.2
          let gy := Classical.choose (Classical.choose_spec y.2)
          let hgy := (Classical.choose_spec (Classical.choose_spec y.2)).1
          let hy := (Classical.choose_spec (Classical.choose_spec y.2)).2
          have hxy := hwd _ _ (fx * gy + fy * gx) (gx * gy)
            (Classical.choose_spec (Classical.choose_spec (x + y).2)).1 (mul_ne_zero hgx hgy)
            ((Classical.choose_spec (Classical.choose_spec (x + y).2)).2.symm.trans (by
              change x.1 + y.1 = _
              rw [hx, hy, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
                Polynomial.eval₂_mul]
              change Polynomial.eval₂ S.subtype a fx / Polynomial.eval₂ S.subtype a gx +
                Polynomial.eval₂ S.subtype a fy / Polynomial.eval₂ S.subtype a gy = _
              have h1 := halg gx hgx
              have h2 := halg gy hgy
              field_simp [h1, h2]))
          dsimp
          rw [hxy]
          apply hmul_cancel (hunit_eval (gx * gy) (mul_ne_zero hgx hgy))
          rw [mul_assoc, (hunit_eval (gx * gy) (mul_ne_zero hgx hgy)).val_inv_mul, mul_one]
          change Polynomial.eval₂ φ u (fx * gy + fy * gx) =
            (Polynomial.eval₂ φ u fx * ↑((hunit_eval gx hgx).unit⁻¹) +
             Polynomial.eval₂ φ u fy * ↑((hunit_eval gy hgy).unit⁻¹)) *
            (Polynomial.eval₂ φ u (gx * gy))
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
            Polynomial.eval₂_mul]
          have hinvx := (hunit_eval gx hgx).val_inv_mul
          have hinvy := (hunit_eval gy hgy).val_inv_mul
          calc Polynomial.eval₂ φ u fx * Polynomial.eval₂ φ u gy +
                Polynomial.eval₂ φ u fy * Polynomial.eval₂ φ u gx
              = Polynomial.eval₂ φ u fx * Polynomial.eval₂ φ u gy * 1 +
                Polynomial.eval₂ φ u fy * Polynomial.eval₂ φ u gx * 1 := by ring
            _ = Polynomial.eval₂ φ u fx * Polynomial.eval₂ φ u gy *
                  (↑((hunit_eval gx hgx).unit⁻¹) * Polynomial.eval₂ φ u gx) +
                Polynomial.eval₂ φ u fy * Polynomial.eval₂ φ u gx *
                  (↑((hunit_eval gy hgy).unit⁻¹) * Polynomial.eval₂ φ u gy) := by
                rw [hinvx, hinvy]
            _ = (Polynomial.eval₂ φ u fx * ↑((hunit_eval gx hgx).unit⁻¹) +
                 Polynomial.eval₂ φ u fy * ↑((hunit_eval gy hgy).unit⁻¹)) *
                (Polynomial.eval₂ φ u gx * Polynomial.eval₂ φ u gy) := by ring
      }
      have hφ'_mk : ∀ x : S', mk (φ' x) = x.1 := by
        intro x
        let f := Classical.choose x.2
        let g := Classical.choose (Classical.choose_spec x.2)
        let hg := (Classical.choose_spec (Classical.choose_spec x.2)).1
        let hx := (Classical.choose_spec (Classical.choose_spec x.2)).2
        change mk (Polynomial.eval₂ φ u f * ↑((hunit_eval g hg).unit⁻¹)) = x.1
        rw [map_mul, hmk_eval₂ u hu f, hx]
        have hinv : mk (↑((hunit_eval g hg).unit⁻¹)) =
            (Polynomial.eval₂ S.subtype a g)⁻¹ := by
          have h1 : mk (↑((hunit_eval g hg).unit⁻¹)) * mk (Polynomial.eval₂ φ u g) = 1 := by
            rw [← map_mul, (hunit_eval g hg).val_inv_mul, map_one]
          rw [hmk_eval₂ u hu g] at h1
          exact eq_inv_of_mul_eq_one_left h1
        rw [hinv, div_eq_mul_inv]
      let p' : Lift := ⟨⟨S', φ'⟩, hφ'_mk⟩
      have hle : leLift pmax p' := by
        refine ⟨fun s hs => ⟨Polynomial.C ⟨s, hs⟩, 1, one_ne_zero, by simp⟩, fun x => ?_⟩
        have h1 := hwd _ _ (Polynomial.C x) 1
          (Classical.choose_spec (Classical.choose_spec
            (⟨x.1, ⟨Polynomial.C x, 1, one_ne_zero, by simp⟩⟩ : S').2)).1 one_ne_zero
          ((Classical.choose_spec (Classical.choose_spec
            (⟨x.1, ⟨Polynomial.C x, 1, one_ne_zero, by simp⟩⟩ : S').2)).2.symm.trans (by simp))
        dsimp [p', φ']
        rw [h1, Polynomial.eval₂_C]
        apply hmul_cancel (hunit_eval 1 one_ne_zero)
        rw [mul_assoc, (hunit_eval 1 one_ne_zero).val_inv_mul, Polynomial.eval₂_one, mul_one]
      obtain ⟨hback, _⟩ := hpmax p' hle
      have haS' : a ∈ S' := ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
      exact ha (hback haS')
  let eTop : k ≃+* pmax.1.1 := {
    toFun := fun r => ⟨r, by rw [htop]; trivial⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
  }
  exact ⟨pmax.1.2.comp eTop.toRingHom, fun r => pmax.2 (eTop r)⟩

/-- Any local Artinian PIR whose residue field has characteristic 0 is a quotient of
`PowerSeries (A ⧸ m)`, a DVR of char 0 with cardinality `#(A ⧸ m) ^ ℵ₀`. -/
theorem exists_dvr_lift_of_charZero (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [IsPrincipalIdealRing A] [CharZero (A ⧸ IsLocalRing.maximalIdeal A)] :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (q : V →+* A), Function.Surjective q ∧
      Cardinal.mk (A ⧸ IsLocalRing.maximalIdeal A) ^ Cardinal.aleph0 ≤ Cardinal.mk V := by
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let : Field k := Ideal.Quotient.field m
  obtain ⟨σ, hσ⟩ := exists_coeff_field_charZero A
  obtain ⟨ϖA, hϖA⟩ := (IsPrincipalIdealRing.principal m).principal
  have hnil : ∃ N : ℕ, ϖA ^ N = 0 := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hjac : m = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    have hmem : ϖA ∈ m := by
      rw [hϖA]; exact Ideal.subset_span (Set.mem_singleton ϖA)
    have hpow : ϖA ^ N ∈ m ^ N := Ideal.pow_mem_pow hmem N
    rw [hjac, hN] at hpow
    exact ⟨N, Ideal.mem_bot.mp hpow⟩
  obtain ⟨N, hN⟩ := hnil
  let q : PowerSeries k →+* A := {
    toFun := fun f => ∑ j ∈ Finset.range N, σ (PowerSeries.coeff j f) * ϖA ^ j
    map_one' := by
      cases N with
      | zero =>
        rw [pow_zero] at hN
        have : Subsingleton A := subsingleton_of_zero_eq_one hN.symm
        exact Subsingleton.elim _ _
      | succ M =>
        rw [Finset.sum_eq_single 0]
        · simp [PowerSeries.coeff_one]
        · intro j _ hj0
          simp [PowerSeries.coeff_one, hj0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0
    map_mul' := fun f g => by
      have hmul_sum :
          (∑ j ∈ Finset.range N, σ (PowerSeries.coeff j (f * g)) * ϖA ^ j) =
          ∑ j ∈ Finset.range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
            (σ (PowerSeries.coeff p.1 f) * ϖA ^ p.1) *
            (σ (PowerSeries.coeff p.2 g) * ϖA ^ p.2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
        ring
      rw [hmul_sum, Finset.sum_mul_sum]
      -- Both sides equal the sum over `(a, b) ∈ range N ×ˢ range N` since `ϖA ^ (a + b) = 0`
      -- for `a + b ≥ N`
      symm
      rw [← Finset.sum_product']
      have hfilter :
          (∑ x ∈ Finset.range N ×ˢ Finset.range N,
            σ (PowerSeries.coeff x.1 f) * ϖA ^ x.1 * (σ (PowerSeries.coeff x.2 g) * ϖA ^ x.2)) =
          ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun x => x.1 + x.2 < N),
            σ (PowerSeries.coeff x.1 f) * ϖA ^ x.1 * (σ (PowerSeries.coeff x.2 g) * ϖA ^ x.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hlt
        · rfl
        · have hge : N ≤ x.1 + x.2 := by omega
          have hpow0 : ϖA ^ x.1 * ϖA ^ x.2 = 0 := by
            rw [← pow_add, ← Nat.add_sub_of_le hge, pow_add, hN, zero_mul]
          calc σ (PowerSeries.coeff x.1 f) * ϖA ^ x.1 *
                (σ (PowerSeries.coeff x.2 g) * ϖA ^ x.2)
              = σ (PowerSeries.coeff x.1 f) * σ (PowerSeries.coeff x.2 g) *
                (ϖA ^ x.1 * ϖA ^ x.2) := by ring
            _ = 0 := by rw [hpow0, mul_zero]
      rw [hfilter, Finset.sum_sigma']
      refine Finset.sum_nbij (fun x => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        simp [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, hx.2]
      · intro x₁ _ x₂ _ h
        exact (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal] at hs
        refine ⟨s.2, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · cases s; dsimp at hs ⊢; congr; exact hs.2
      · intro x _; rfl
    map_zero' := by simp
    map_add' := fun f g => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_add, add_mul]
  }
  have hq_surj : Function.Surjective q := by
    intro a
    -- Every `a : A` is a finite sum `∑_{j < N} σ (c j) * ϖA ^ j` by induction on `n`
    have hrep : ∀ n : ℕ, ∀ x : A, ∃ (c : ℕ → k) (r : A),
        x = (∑ j ∈ Finset.range n, σ (c j) * ϖA ^ j) + ϖA ^ n * r := by
      intro n
      induction n with
      | zero =>
        intro x; exact ⟨fun _ => 0, x, by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨c, r, hr⟩ := ih x
        let c' : ℕ → k := fun j => if j = n then Ideal.Quotient.mk m r else c j
        have hmem : r - σ (Ideal.Quotient.mk m r) ∈ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hσ, sub_self]
        have hdvd : ϖA ∣ (r - σ (Ideal.Quotient.mk m r)) := by
          have : r - σ (Ideal.Quotient.mk m r) ∈ Ideal.span {ϖA} := by
            change r - σ (Ideal.Quotient.mk m r) ∈ Submodule.span A {ϖA}
            rw [← hϖA]; exact hmem
          exact Ideal.mem_span_singleton.mp this
        obtain ⟨r', hr'⟩ := hdvd
        refine ⟨c', r', ?_⟩
        rw [Finset.sum_range_succ]
        have hsum_eq : (∑ j ∈ Finset.range n, σ (c' j) * ϖA ^ j) =
            ∑ j ∈ Finset.range n, σ (c j) * ϖA ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≠ n := ne_of_lt (Finset.mem_range.mp hj)
          simp [c', hjn]
        rw [hsum_eq, show c' n = Ideal.Quotient.mk m r by simp [c']]
        have hr_eq : r = σ (Ideal.Quotient.mk m r) + ϖA * r' := eq_add_of_sub_eq' hr'
        generalize Ideal.Quotient.mk m r = r0 at hr_eq ⊢
        calc x = (∑ j ∈ Finset.range n, σ (c j) * ϖA ^ j) + ϖA ^ n * r := hr
          _ = (∑ j ∈ Finset.range n, σ (c j) * ϖA ^ j) +
                ϖA ^ n * (σ r0 + ϖA * r') := by rw [hr_eq]
          _ = (∑ j ∈ Finset.range n, σ (c j) * ϖA ^ j) + σ r0 * ϖA ^ n +
                ϖA ^ (n + 1) * r' := by rw [pow_succ]; ring
    obtain ⟨c, r, hr⟩ := hrep N a
    refine ⟨PowerSeries.mk c, ?_⟩
    change (∑ j ∈ Finset.range N, σ (PowerSeries.coeff j (PowerSeries.mk c)) * ϖA ^ j) = a
    simp only [PowerSeries.coeff_mk]
    rw [hr, hN, zero_mul, add_zero]
  have hcard : Cardinal.mk k ^ Cardinal.aleph0 ≤ Cardinal.mk (PowerSeries k) := by
    have hinj : Function.Injective (PowerSeries.mk : (ℕ → k) → PowerSeries k) := by
      intro c₁ c₂ h
      funext j
      have := congr_arg (PowerSeries.coeff j) h
      simpa using this
    calc Cardinal.mk k ^ Cardinal.aleph0
        = Cardinal.mk (ℕ → k) := by simp
      _ ≤ Cardinal.mk (PowerSeries k) := Cardinal.mk_le_of_injective hinj
  have hchar0 : CharZero (PowerSeries k) :=
    charZero_of_injective_ringHom (f := PowerSeries.C (R := k))
      (fun a b h => by simpa using congr_arg (PowerSeries.coeff 0) h)
  exact ⟨PowerSeries k, inferInstance, inferInstance, inferInstance, hchar0,
    q, hq_surj, hcard⟩

end CharZeroLift

end MO244099Lift

namespace MO244099Part3

universe u

open scoped Classical

/-! ## Section 3B.1: `p`-Basis of a Field of Characteristic `p` -/

/-- Monomial `∏ b, b ^ (ν b)` over a subset `B : Set k`. -/
noncomputable def pMonom {k : Type u} [CommSemiring k] (B : Set k) (ν : B →₀ ℕ) : k :=
  ν.prod (fun b e => b.1 ^ e)

lemma pMonom_zero {k : Type u} [CommSemiring k] (B : Set k) : pMonom B 0 = 1 := by
  simp [pMonom]

lemma pMonom_single {k : Type u} [CommSemiring k] (B : Set k) (b : B) (n : ℕ) :
    pMonom B (Finsupp.single b n) = b.1 ^ n := by
  simp [pMonom]

lemma pMonom_add {k : Type u} [CommSemiring k] (B : Set k) (ν₁ ν₂ : B →₀ ℕ) :
    pMonom B (ν₁ + ν₂) = pMonom B ν₁ * pMonom B ν₂ := by
  simpa [pMonom] using
    Finsupp.prod_add_index' (f := ν₁) (g := ν₂) (h := fun (b : B) e => b.1 ^ e)
      (fun _ => pow_zero _) (fun _ => pow_add _)

lemma pMonom_nsmul {k : Type u} [CommSemiring k] (B : Set k) (n : ℕ) (ν : B →₀ ℕ) :
    pMonom B (n • ν) = (pMonom B ν) ^ n := by
  induction n with
  | zero => simp [pMonom_zero]
  | succ n ih =>
    rw [succ_nsmul, pMonom_add, ih, pow_succ]

lemma monic_dvd_X_sub_C_pow {k : Type u} [Field k] (a : k) :
    ∀ (n : ℕ) (q : Polynomial k), q.Monic → q ∣ (Polynomial.X - Polynomial.C a) ^ n →
      q = (Polynomial.X - Polynomial.C a) ^ q.natDegree := by
  intro n
  induction n with
  | zero =>
    intro q hq hdvd
    rw [pow_zero] at hdvd
    have hunit : IsUnit q := isUnit_of_dvd_one hdvd
    have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [hdeg0, pow_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero hq hdeg0
  | succ n ih =>
    intro q hq hdvd
    obtain ⟨r, hr⟩ := hdvd
    have hprime : Prime (Polynomial.X - Polynomial.C a) :=
      (Polynomial.irreducible_X_sub_C a).prime
    have hlin_dvd : (Polynomial.X - Polynomial.C a) ∣ q * r := by
      rw [← hr, pow_succ']
      exact dvd_mul_right _ _
    rcases hprime.dvd_or_dvd hlin_dvd with ⟨q', hq'⟩ | ⟨r', hr'⟩
    · have hlin_mon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
      have hq'_mon : q'.Monic := hlin_mon.of_mul_monic_left (hq' ▸ hq)
      have hq'_dvd : q' ∣ (Polynomial.X - Polynomial.C a) ^ n := by
        refine ⟨r, ?_⟩
        apply mul_left_cancel₀ hlin_mon.ne_zero
        calc (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ n
            = (Polynomial.X - Polynomial.C a) ^ (n + 1) := (pow_succ' _ n).symm
          _ = q * r := hr
          _ = (Polynomial.X - Polynomial.C a) * (q' * r) := by rw [hq', mul_assoc]
      have hi := ih q' hq'_mon hq'_dvd
      have hdeg : q.natDegree = q'.natDegree + 1 := by
        rw [hq', Polynomial.natDegree_mul hlin_mon.ne_zero hq'_mon.ne_zero,
          Polynomial.natDegree_X_sub_C, add_comm]
      rw [hdeg, pow_succ']
      conv_lhs => rw [hq', hi]
    · have hlin_ne : (Polynomial.X - Polynomial.C a) ≠ 0 := (Polynomial.monic_X_sub_C a).ne_zero
      have hq_dvd : q ∣ (Polynomial.X - Polynomial.C a) ^ n := by
        refine ⟨r', ?_⟩
        apply mul_left_cancel₀ hlin_ne
        calc (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ n
            = (Polynomial.X - Polynomial.C a) ^ (n + 1) := (pow_succ' _ n).symm
          _ = q * ((Polynomial.X - Polynomial.C a) * r') := by rw [hr, hr']
          _ = (Polynomial.X - Polynomial.C a) * (q * r') := by ring
      exact ih q hq hq_dvd

lemma coeff_X_sub_C_pow_pred {k : Type u} [Field k] (a : k) :
    ∀ m : ℕ, 0 < m → ((Polynomial.X - Polynomial.C a) ^ m).coeff (m - 1) = -((m : k) * a) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hstep := ih hpos
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Nat.add_sub_cancel,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      have hdeg : ((Polynomial.X - Polynomial.C a) ^ (m + 1)).natDegree = m + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hlc : ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff (m + 1) = 1 := by
        have hm1 : ((Polynomial.X - Polynomial.C a) ^ (m + 1)).Monic :=
          (Polynomial.monic_X_sub_C a).pow (m + 1)
        have hlead : ((Polynomial.X - Polynomial.C a) ^ (m + 1)).leadingCoeff = 1 :=
          hm1.leadingCoeff
        rw [Polynomial.leadingCoeff, hdeg] at hlead
        exact hlead
      simp only [Nat.add_sub_cancel] at hstep
      rw [hstep, hlc]
      push_cast
      ring

/-- `p`-independence of a subset `B : Set k` over `k ^ p`. -/
def IsPIndep (p : ℕ) (k : Type u) [CommSemiring k] (B : Set k) : Prop :=
  ∀ c : (B →₀ ℕ) →₀ k,
    (∀ ν ∈ c.support, ∀ b : B, ν b < p) →
    (∑ ν ∈ c.support, c ν ^ p * pMonom B ν) = 0 → c = 0

/-- Every field `k` of prime characteristic `p` has a `p`-basis `B : Set k`. -/
lemma exists_pBasis (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ∃ B : Set k, IsPIndep p k B ∧
      ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
        (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧
        x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_gt1 : 1 < p := hp.out.one_lt
  have hneg_pow : ∀ a : k, (-a) ^ p = -(a ^ p) := fun a => by
    have h0 : a ^ p + (-a) ^ p = 0 := by
      rw [← add_pow_char, add_neg_cancel, zero_pow hp_pos.ne']
    exact eq_neg_of_add_eq_zero_right h0
  -- Zorn's Lemma on `{B : Set k // IsPIndep p k B}`
  let PInd := { B : Set k // IsPIndep p k B }
  have hempty : IsPIndep p k (∅ : Set k) := by
    intro c _ hsum
    apply Finsupp.ext
    intro ν
    have hν0 : ν = 0 := by apply Finsupp.ext; intro ⟨x, hx⟩; exact False.elim hx
    subst hν0
    by_cases h0 : (0 : (∅ : Set k) →₀ ℕ) ∈ c.support
    · have hsupp : c.support = {0} := by
        ext μ
        simp only [Finset.mem_singleton]
        constructor
        · intro _; apply Finsupp.ext; intro ⟨x, hx⟩; exact False.elim hx
        · rintro rfl; exact h0
      rw [hsupp, Finset.sum_singleton, pMonom_zero, mul_one] at hsum
      exact eq_zero_of_pow_eq_zero hsum
    · exact Finsupp.notMem_support_iff.mp h0
  have hzorn : ∀ C : Set PInd, IsChain (fun A B : PInd => A.1 ⊆ B.1) C →
      ∃ ub : PInd, ∀ A ∈ C, A.1 ⊆ ub.1 := by
    intro C hC
    by_cases hne : C.Nonempty
    · let U : Set k := ⋃ A : C, A.1.1
      have htot : ∀ {A B : PInd}, A ∈ C → B ∈ C → A.1 ⊆ B.1 ∨ B.1 ⊆ A.1 := fun {A B} hA hB =>
        if h : A = B then Or.inl (h ▸ Set.Subset.rfl) else hC hA hB h
      have hfin_sub : ∀ (F : Finset k), (↑F : Set k) ⊆ U → ∃ A ∈ C, (↑F : Set k) ⊆ A.1 := by
        intro F
        refine Finset.induction_on F ?_ ?_
        · intro _; obtain ⟨A, hA⟩ := hne; exact ⟨A, hA, by simp⟩
        · intro x s _ ih hsub
          have hs_sub : (↑s : Set k) ⊆ U :=
            (Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hsub
          obtain ⟨A, hA, hsA⟩ := ih hs_sub
          have hxU : x ∈ U := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
          obtain ⟨_, ⟨⟨B, hB⟩, rfl⟩, hxB⟩ := hxU
          rcases htot hA hB with hAB | hBA
          · refine ⟨B, hB, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hxB, hsA.trans hAB⟩
          · refine ⟨A, hA, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hBA hxB, hsA⟩
      have hU_indep : IsPIndep p k U := by
        intro c hlt hsum
        let F : Finset k := c.support.biUnion (fun ν => ν.support.image Subtype.val)
        have hFU : (↑F : Set k) ⊆ U := by
          intro x hx
          simp only [F, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at hx
          obtain ⟨_, _, b, _, rfl⟩ := hx
          exact b.2
        obtain ⟨A, hA, hFA⟩ := hfin_sub F hFU
        let embA : A.1 → U := fun b => ⟨b.1, Set.mem_iUnion.mpr ⟨⟨A, hA⟩, b.2⟩⟩
        have hembA_inj : Function.Injective embA := fun b₁ b₂ h =>
          Subtype.ext (congr_arg (fun u : U => u.1) h)
        let mapDom : (A.1 →₀ ℕ) → (U →₀ ℕ) := Finsupp.mapDomain embA
        have hmapDom_inj : Function.Injective mapDom := Finsupp.mapDomain_injective hembA_inj
        have hmem_range : ∀ ν ∈ c.support, ∃ μ : A.1 →₀ ℕ, mapDom μ = ν := by
          intro ν hν
          let μ : A.1 →₀ ℕ := Finsupp.comapDomain embA ν hembA_inj.injOn
          refine ⟨μ, ?_⟩
          ext u
          by_cases hu : u.1 ∈ A.1
          · exact Finsupp.mapDomain_apply hembA_inj μ ⟨u.1, hu⟩
          · rw [Finsupp.mapDomain_of_notMem_range]
            · symm
              by_contra hnu
              have huF : u.1 ∈ F := by
                simp only [F, Finset.mem_biUnion, Finset.mem_image]
                exact ⟨ν, hν, u, Finsupp.mem_support_iff.mpr hnu, rfl⟩
              exact hu (hFA (Finset.mem_coe.mpr huF))
            · rintro ⟨a, ha⟩
              exact hu (congr_arg Subtype.val ha ▸ a.2)
        let cA : (A.1 →₀ ℕ) →₀ k := Finsupp.comapDomain mapDom c hmapDom_inj.injOn
        have hcA_lt : ∀ μ ∈ cA.support, ∀ a : A.1, μ a < p := by
          intro μ hμ a
          have hmem : mapDom μ ∈ c.support := by
            rw [Finsupp.mem_support_iff] at hμ ⊢
            simpa [cA, Finsupp.comapDomain_apply] using hμ
          have := hlt (mapDom μ) hmem (embA a)
          rwa [Finsupp.mapDomain_apply hembA_inj] at this
        have hcA_sum : (∑ μ ∈ cA.support, cA μ ^ p * pMonom A.1 μ) = 0 := by
          rw [← hsum]
          refine Finset.sum_nbij mapDom ?_ ?_ ?_ ?_
          · intro μ hμ
            rw [Finsupp.mem_support_iff] at hμ ⊢
            simpa [cA, Finsupp.comapDomain_apply] using hμ
          · intro μ₁ _ μ₂ _ h; exact hmapDom_inj h
          · intro ν hν
            obtain ⟨μ, rfl⟩ := hmem_range ν (Finset.mem_coe.mp hν)
            refine ⟨μ, ?_, rfl⟩
            rw [Finset.mem_coe, Finsupp.mem_support_iff] at hν ⊢
            simpa [cA, Finsupp.comapDomain_apply] using hν
          · intro μ _
            simp only [cA, Finsupp.comapDomain_apply]
            congr 1
            simp only [pMonom, mapDom]
            exact (Finsupp.prod_mapDomain_index (f := embA) (h := fun (u : U) e => u.1 ^ e)
              (fun _ => pow_zero _) (fun _ => pow_add _)).symm
        have hcA0 : cA = 0 := A.2 cA hcA_lt hcA_sum
        ext ν
        by_cases hν : ν ∈ c.support
        · obtain ⟨μ, rfl⟩ := hmem_range ν hν
          have := Finsupp.ext_iff.mp hcA0 μ
          simpa [cA, Finsupp.comapDomain_apply] using this
        · exact Finsupp.notMem_support_iff.mp hν
      exact ⟨⟨U, hU_indep⟩, fun A hA x hx => Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hx⟩⟩
    · exact ⟨⟨∅, hempty⟩, fun A hA => absurd ⟨A, hA⟩ hne⟩
  obtain ⟨⟨B, hB_indep⟩, hB_max⟩ :=
    exists_maximal_of_chains_bounded hzorn (fun h1 h2 => h1.trans h2)
  refine ⟨B, hB_indep, ?_⟩
  -- Build the subfield `R_sub` of `k ^ p`-linear combinations of `B`-monomials `< p`
  let Rset : Set k := { x | ∃ c : (B →₀ ℕ) →₀ k,
    (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν }
  have hR_zero : (0 : k) ∈ Rset := ⟨0, by simp, by simp⟩
  have hR_one : (1 : k) ∈ Rset :=
    ⟨Finsupp.single 0 1, fun ν hν b => by
      have : ν = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
      rw [this, Finsupp.zero_apply]; exact hp_pos,
      by simp [pMonom_zero]⟩
  have hR_add : ∀ {x y : k}, x ∈ Rset → y ∈ Rset → x + y ∈ Rset := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, ?_, ?_⟩
    · intro ν hν b
      rcases Finset.mem_union.mp (Finsupp.support_add hν) with h1 | h2
      · exact hc₁ ν h1 b
      · exact hc₂ ν h2 b
    · let S := c₁.support ∪ c₂.support
      have hs1 : (∑ ν ∈ c₁.support, c₁ ν ^ p * pMonom B ν) =
          ∑ ν ∈ S, c₁ ν ^ p * pMonom B ν :=
        Finset.sum_subset Finset.subset_union_left fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, zero_pow hp_pos.ne', zero_mul]
      have hs2 : (∑ ν ∈ c₂.support, c₂ ν ^ p * pMonom B ν) =
          ∑ ν ∈ S, c₂ ν ^ p * pMonom B ν :=
        Finset.sum_subset Finset.subset_union_right fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, zero_pow hp_pos.ne', zero_mul]
      have hs12 : (∑ ν ∈ (c₁ + c₂).support, (c₁ + c₂) ν ^ p * pMonom B ν) =
          ∑ ν ∈ S, (c₁ + c₂) ν ^ p * pMonom B ν :=
        Finset.sum_subset Finsupp.support_add fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, zero_pow hp_pos.ne', zero_mul]
      rw [hs1, hs2, hs12, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.add_apply, add_pow_char, add_mul]
  have hR_neg : ∀ {x : k}, x ∈ Rset → -x ∈ Rset := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨-c, ?_, ?_⟩
    · intro ν hν b; rw [Finsupp.support_neg] at hν; exact hc ν hν b
    · rw [Finsupp.support_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.neg_apply, hneg_pow, neg_mul]
  have hR_sum : ∀ {ι : Type u} (s : Finset ι) (f : ι → k), (∀ i ∈ s, f i ∈ Rset) →
      (∑ i ∈ s, f i) ∈ Rset := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hR_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hR_add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hR_pow_mul : ∀ (a : k) {x : k}, x ∈ Rset → a ^ p * x ∈ Rset := by
    rintro a _ ⟨c, hc, rfl⟩
    refine ⟨a • c, ?_, ?_⟩
    · intro ν hν b
      exact hc ν (Finsupp.support_smul hν) b
    · rw [Finset.mul_sum]
      have hsub : (∑ ν ∈ (a • c).support, (a • c) ν ^ p * pMonom B ν) =
          ∑ ν ∈ c.support, (a • c) ν ^ p * pMonom B ν :=
        Finset.sum_subset Finsupp.support_smul fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, zero_pow hp_pos.ne', zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
  have hR_mul : ∀ {x y : k}, x ∈ Rset → y ∈ Rset → x * y ∈ Rset := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    rw [Finset.sum_mul]
    refine hR_sum _ _ fun ν₁ _ => ?_
    rw [Finset.mul_sum]
    refine hR_sum _ _ fun ν₂ _ => ?_
    let q : B →₀ ℕ := (ν₁ + ν₂).mapRange (fun n => n / p) (Nat.zero_div p)
    let r : B →₀ ℕ := (ν₁ + ν₂).mapRange (fun n => n % p) (Nat.zero_mod p)
    have hqr : ν₁ + ν₂ = p • q + r := by
      ext b
      simp only [q, r, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply]
      exact (Nat.div_add_mod (ν₁ b + ν₂ b) p).symm
    have hr_lt : ∀ b : B, r b < p := fun b => by
      simp only [r, Finsupp.mapRange_apply]
      exact Nat.mod_lt _ hp_pos
    have hmon_mul : pMonom B ν₁ * pMonom B ν₂ = (pMonom B q) ^ p * pMonom B r := by
      rw [← pMonom_add, hqr, pMonom_add, pMonom_nsmul]
    have heq : (c₁ ν₁ ^ p * pMonom B ν₁) * (c₂ ν₂ ^ p * pMonom B ν₂) =
        (c₁ ν₁ * c₂ ν₂ * pMonom B q) ^ p * pMonom B r := by
      calc (c₁ ν₁ ^ p * pMonom B ν₁) * (c₂ ν₂ ^ p * pMonom B ν₂)
          = c₁ ν₁ ^ p * c₂ ν₂ ^ p * (pMonom B ν₁ * pMonom B ν₂) := by ring
        _ = c₁ ν₁ ^ p * c₂ ν₂ ^ p * ((pMonom B q) ^ p * pMonom B r) := by rw [hmon_mul]
        _ = (c₁ ν₁ * c₂ ν₂ * pMonom B q) ^ p * pMonom B r := by
            rw [mul_pow, mul_pow]; ring
    rw [heq]
    by_cases hz : c₁ ν₁ * c₂ ν₂ * pMonom B q = 0
    · rw [hz, zero_pow hp_pos.ne', zero_mul]; exact hR_zero
    · refine ⟨Finsupp.single r (c₁ ν₁ * c₂ ν₂ * pMonom B q), ?_, ?_⟩
      · intro ν hν b
        have : ν = r := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
        rw [this]; exact hr_lt b
      · rw [Finsupp.support_single r hz, Finset.sum_singleton, Finsupp.single_eq_same]
  have hR_pow : ∀ {x : k} (n : ℕ), x ∈ Rset → x ^ n ∈ Rset := by
    intro x n hx
    induction n with
    | zero => simpa using hR_one
    | succ n ih => rw [pow_succ]; exact hR_mul ih hx
  have hR_inv : ∀ {x : k}, x ∈ Rset → x⁻¹ ∈ Rset := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact hR_zero
    · have heq : x⁻¹ = (x⁻¹) ^ p * x ^ (p - 1) := by
        symm
        rw [inv_pow]
        apply eq_inv_of_mul_eq_one_left
        rw [mul_assoc, mul_comm (x ^ (p - 1)) x, ← pow_succ', Nat.sub_add_cancel hp_pos,
          inv_mul_cancel₀ (pow_ne_zero p hx0)]
      rw [heq]
      exact hR_pow_mul x⁻¹ (hR_pow (p - 1) hx)
  let Rsub : Subfield k := {
    carrier := Rset
    mul_mem' := hR_mul
    one_mem' := hR_one
    add_mem' := hR_add
    zero_mem' := hR_zero
    neg_mem' := hR_neg
    inv_mem' := fun _ hx => hR_inv hx
  }
  -- Show `∀ a : k, a ∈ Rset` by contradiction with maximality of `B`
  intro a
  by_contra ha_not
  have ha_notB : a ∉ B := by
    intro haB
    apply ha_not
    refine ⟨Finsupp.single (Finsupp.single ⟨a, haB⟩ 1) 1, ?_, ?_⟩
    · intro ν hν b
      have hνeq : ν = Finsupp.single ⟨a, haB⟩ 1 :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
      rw [hνeq]
      by_cases hb : b = ⟨a, haB⟩
      · subst hb; rw [Finsupp.single_eq_same]; exact hp_gt1
      · rw [Finsupp.single_eq_of_ne hb]; exact hp_pos
    · rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
        Finsupp.single_eq_same, one_pow, one_mul, pMonom_single, pow_one]
  -- Prove `insert a B` is `p`-independent, contradicting maximality of `B`
  let B' : Set k := insert a B
  have hB'_indep : IsPIndep p k B' := by
    intro c' hc'_lt hc'_sum
    by_contra hc'_ne
    let aB' : B' := ⟨a, Set.mem_insert a B⟩
    let embB : B → B' := fun b => ⟨b.1, Set.mem_insert_of_mem a b.2⟩
    have hembB_inj : Function.Injective embB := fun b₁ b₂ h =>
      Subtype.ext (congr_arg (fun y : B' => y.1) h)
    have hembB_ne : ∀ b : B, embB b ≠ aB' := fun b h => by
      have hv : b.1 = a := congr_arg (fun y : B' => y.1) h
      exact ha_notB (hv ▸ b.2)
    have haB'_not_range : aB' ∉ Set.range embB := by
      rintro ⟨b, hb⟩; exact hembB_ne b hb
    let split : (B' →₀ ℕ) → ℕ × (B →₀ ℕ) :=
      fun ν' => (ν' aB', Finsupp.comapDomain embB ν' hembB_inj.injOn)
    have hdecomp_eq : ∀ ν' : B' →₀ ℕ,
        Finsupp.mapDomain embB (split ν').2 + Finsupp.single aB' (ν' aB') = ν' := by
      intro ν'
      ext ⟨x, hx⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxB
      · change (Finsupp.mapDomain embB (split ν').2 + Finsupp.single aB' (ν' aB')) aB' = ν' aB'
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ haB'_not_range,
          Finsupp.single_eq_same, zero_add]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hembB_ne ⟨x, hxB⟩), add_zero]
        exact Finsupp.mapDomain_apply hembB_inj (split ν').2 ⟨x, hxB⟩
    have hmon_split : ∀ ν' : B' →₀ ℕ,
        pMonom B' ν' = pMonom B (split ν').2 * a ^ (split ν').1 := by
      intro ν'
      conv_lhs => rw [← hdecomp_eq ν']
      rw [pMonom_add, pMonom_single]
      congr 1
      simp only [pMonom]
      exact Finsupp.prod_mapDomain_index (f := embB) (h := fun (y : B') e => y.1 ^ e)
        (fun _ => pow_zero _) (fun _ => pow_add _)
    -- Group `hc'_sum` by `j = ν' aB' < p`
    let slice : ℕ → (B →₀ ℕ) →₀ k := fun j =>
      Finsupp.comapDomain (fun μ => Finsupp.mapDomain embB μ + Finsupp.single aB' j) c'
        (by
          intro μ₁ _ μ₂ _ h
          have := congr_arg (fun ν' => (split ν').2) h
          have hsec : ∀ μ : B →₀ ℕ,
              (split (Finsupp.mapDomain embB μ + Finsupp.single aB' j)).2 = μ := by
            intro μ; ext b
            simp [split, Finsupp.comapDomain_apply, Finsupp.add_apply,
              Finsupp.mapDomain_apply hembB_inj, Finsupp.single_eq_of_ne (hembB_ne b)]
          simpa [hsec] using this)
    have hslice_apply : ∀ j μ,
        (slice j) μ = c' (Finsupp.mapDomain embB μ + Finsupp.single aB' j) := fun _ _ => rfl
    have hslice_mem : ∀ j : ℕ, (∑ μ ∈ (slice j).support, (slice j) μ ^ p * pMonom B μ) ∈ Rsub := by
      intro j
      refine ⟨slice j, fun μ hμ b => ?_, rfl⟩
      have hmem : Finsupp.mapDomain embB μ + Finsupp.single aB' j ∈ c'.support :=
        Finsupp.mem_support_iff.mpr
          (by rw [← hslice_apply j μ]; exact Finsupp.mem_support_iff.mp hμ)
      have hlt := hc'_lt _ hmem (embB b)
      simpa [Finsupp.add_apply, Finsupp.mapDomain_apply hembB_inj,
        Finsupp.single_eq_of_ne (hembB_ne b)] using hlt
    let rcoeff : ℕ → Rsub := fun j =>
      ⟨∑ μ ∈ (slice j).support, (slice j) μ ^ p * pMonom B μ, hslice_mem j⟩
    let g : Polynomial Rsub := ∑ j ∈ Finset.range p, Polynomial.monomial j (rcoeff j)
    have hg_coeff : ∀ j < p, g.coeff j = rcoeff j := by
      intro j hj
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hc'_ne
      ext ν'
      by_cases hν' : ν' ∈ c'.support
      · have hj : ν' aB' < p := hc'_lt ν' hν' aB'
        have hrc0 : (rcoeff (ν' aB') : k) = 0 := by
          have := congr_arg (fun q : Polynomial Rsub => (q.coeff (ν' aB') : k)) hg0
          simpa [hg_coeff (ν' aB') hj] using this
        have hslice_lt : ∀ μ ∈ (slice (ν' aB')).support, ∀ b : B, μ b < p := by
          intro μ hμ b
          have hmem : Finsupp.mapDomain embB μ + Finsupp.single aB' (ν' aB') ∈ c'.support :=
            Finsupp.mem_support_iff.mpr
              (by rw [← hslice_apply (ν' aB') μ]; exact Finsupp.mem_support_iff.mp hμ)
          have hlt := hc'_lt _ hmem (embB b)
          simpa [Finsupp.add_apply, Finsupp.mapDomain_apply hembB_inj,
            Finsupp.single_eq_of_ne (hembB_ne b)] using hlt
        have hs0 : slice (ν' aB') = 0 := hB_indep (slice (ν' aB')) hslice_lt hrc0
        have hval : c' (Finsupp.mapDomain embB (split ν').2 + Finsupp.single aB' (ν' aB')) = 0 :=
          Finsupp.ext_iff.mp hs0 (split ν').2
        rwa [hdecomp_eq ν'] at hval
      · exact Finsupp.notMem_support_iff.mp hν'
    have hg_deg : g.natDegree < p := by
      have hle : g.natDegree ≤ p - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
          le_trans (Polynomial.natDegree_monomial_le (rcoeff j))
            (by have := Finset.mem_range.mp hj; omega)
      omega
    have hg_eval : Polynomial.eval₂ Rsub.subtype a g = 0 := by
      rw [← hc'_sum]
      simp only [g, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      have hrewrite :
          (∑ j ∈ Finset.range p, (rcoeff j : k) * a ^ j) =
          ∑ x ∈ (Finset.range p).sigma (fun j => (slice j).support),
            (slice x.1) x.2 ^ p * pMonom B x.2 * a ^ x.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (∑ μ ∈ (slice j).support, (slice j) μ ^ p * pMonom B μ) * a ^ j = _
        rw [Finset.sum_mul]
      change (∑ j ∈ Finset.range p, (rcoeff j : k) * a ^ j) = _
      rw [hrewrite]
      refine Finset.sum_nbij (fun x => Finsupp.mapDomain embB x.2 + Finsupp.single aB' x.1)
        ?_ ?_ ?_ ?_
      · intro x hx
        exact Finsupp.mem_support_iff.mpr (by
          rw [← hslice_apply x.1 x.2]
          exact Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hx).2)
      · intro x₁ _ x₂ _ heq
        have hfst : x₁.1 = x₂.1 := by
          have := Finsupp.ext_iff.mp heq aB'
          simpa [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ haB'_not_range,
            Finsupp.single_eq_same] using this
        have hsnd : x₁.2 = x₂.2 := by
          ext b
          have := Finsupp.ext_iff.mp heq (embB b)
          simpa [Finsupp.add_apply, Finsupp.mapDomain_apply hembB_inj,
            Finsupp.single_eq_of_ne (hembB_ne b)] using this
        cases x₁; cases x₂; dsimp at hfst hsnd; subst hfst; subst hsnd; rfl
      · intro ν' hν'
        have hν'mem : ν' ∈ c'.support := Finset.mem_coe.mp hν'
        have hj : ν' aB' < p := hc'_lt ν' hν'mem aB'
        refine ⟨⟨ν' aB', (split ν').2⟩, ?_, hdecomp_eq ν'⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finsupp.mem_support_iff]
        refine ⟨hj, ?_⟩
        change c' (Finsupp.mapDomain embB (split ν').2 + Finsupp.single aB' (ν' aB')) ≠ 0
        rw [hdecomp_eq ν']
        exact Finsupp.mem_support_iff.mp hν'mem
      · intro x _
        have hsp1 : (split (Finsupp.mapDomain embB x.2 + Finsupp.single aB' x.1)).1 = x.1 := by
          simp [split, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ haB'_not_range,
            Finsupp.single_eq_same]
        have hsp2 : (split (Finsupp.mapDomain embB x.2 + Finsupp.single aB' x.1)).2 = x.2 := by
          ext b
          simp [split, Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_apply hembB_inj, Finsupp.single_eq_of_ne (hembB_ne b)]
        rw [hmon_split, hsp1, hsp2, mul_assoc]
        rfl
    -- Take `h = gcd(X^p - a^p, g)` in `Polynomial Rsub`; its monic image in `k[X]` is `(X - a)^m`
    have hap_mem : a ^ p ∈ Rsub := by
      change a ^ p ∈ Rset
      simpa using hR_pow_mul a hR_one
    let f : Polynomial Rsub := Polynomial.X ^ p - Polynomial.C ⟨a ^ p, hap_mem⟩
    have hf_eval : Polynomial.eval₂ Rsub.subtype a f = 0 := by
      simp [f]
    let h : Polynomial Rsub := EuclideanDomain.gcd f g
    have hh_ne : h ≠ 0 := fun hh0 =>
      hg_ne (zero_dvd_iff.mp (hh0 ▸ EuclideanDomain.gcd_dvd_right f g))
    have hh_eval : Polynomial.eval₂ Rsub.subtype a h = 0 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
      have hev := congr_arg (Polynomial.eval₂ Rsub.subtype a) hbez
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hf_eval, hg_eval,
        zero_mul, zero_mul, add_zero] at hev
      exact hev
    have hh_deg_pos : 0 < h.natDegree := by
      by_contra h0
      have hd0 : h.natDegree = 0 := by omega
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : h.coeff 0 ≠ 0 := fun hc => hh_ne (by rw [hconst, hc, map_zero])
      rw [hconst, Polynomial.eval₂_C] at hh_eval
      exact hc0 (Subtype.ext hh_eval)
    have hh_deg_lt : h.natDegree < p := by
      have hle : h.natDegree ≤ g.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg_ne
      exact lt_of_le_of_lt hle hg_deg
    let hMon : Polynomial Rsub := Polynomial.C (h.leadingCoeff⁻¹) * h
    have hhMon_mon : hMon.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hh_ne)]
    have hhMon_deg : hMon.natDegree = h.natDegree := by
      have hinv_ne : h.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh_ne)
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hinv_ne) hh_ne,
        Polynomial.natDegree_C, zero_add]
    have hhMon_dvd_f : hMon ∣ f := by
      have h1 : h ∣ f := EuclideanDomain.gcd_dvd_left f g
      obtain ⟨q, hq⟩ := h1
      refine ⟨Polynomial.C h.leadingCoeff * q, ?_⟩
      calc f = h * q := hq
        _ = (Polynomial.C h.leadingCoeff⁻¹ * h) * (Polynomial.C h.leadingCoeff * q) := by
            have hcc : Polynomial.C h.leadingCoeff * Polynomial.C h.leadingCoeff⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hh_ne), map_one]
            calc h * q = 1 * h * q := by ring
              _ = (Polynomial.C h.leadingCoeff * Polynomial.C h.leadingCoeff⁻¹) * h * q := by
                  rw [hcc]
              _ = (Polynomial.C h.leadingCoeff⁻¹ * h) * (Polynomial.C h.leadingCoeff * q) := by ring
    have hmap_f : Polynomial.map Rsub.subtype f = (Polynomial.X - Polynomial.C a) ^ p := by
      have hsub : (Polynomial.X - Polynomial.C a) ^ p =
          Polynomial.X ^ p - Polynomial.C (a ^ p) := by
        rw [sub_eq_add_neg, add_pow_char]
        have : (-Polynomial.C a) ^ p = -Polynomial.C (a ^ p) := by
          rw [← map_neg, ← map_pow, hneg_pow, map_neg]
        rw [this, ← sub_eq_add_neg]
      rw [hsub]
      simp [f]
    have hmap_mon : (Polynomial.map Rsub.subtype hMon).Monic := hhMon_mon.map Rsub.subtype
    have hmap_dvd : Polynomial.map Rsub.subtype hMon ∣ (Polynomial.X - Polynomial.C a) ^ p := by
      rw [← hmap_f]
      exact Polynomial.map_dvd Rsub.subtype hhMon_dvd_f
    have hmap_eq := monic_dvd_X_sub_C_pow a p (Polynomial.map Rsub.subtype hMon) hmap_mon hmap_dvd
    have hmap_deg : (Polynomial.map Rsub.subtype hMon).natDegree = h.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Rsub.subtype_injective, hhMon_deg]
    rw [hmap_deg] at hmap_eq
    have hcoeff_mem : -((h.natDegree : k) * a) ∈ Rsub := by
      have hc := congr_arg (fun q : Polynomial k => q.coeff (h.natDegree - 1)) hmap_eq
      rw [Polynomial.coeff_map, coeff_X_sub_C_pow_pred a h.natDegree hh_deg_pos] at hc
      rw [← hc]
      exact (hMon.coeff (h.natDegree - 1)).2
    have hdeg_ne : (h.natDegree : k) ≠ 0 := by
      intro hz
      have hdvd : p ∣ h.natDegree := (CharP.cast_eq_zero_iff k p h.natDegree).mp hz
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hh_deg_pos hdvd) hh_deg_lt
    have ha_in_R : a ∈ Rsub := by
      have h1 : (h.natDegree : k) ∈ Rsub := natCast_mem Rsub h.natDegree
      have h2 : (-((h.natDegree : k)))⁻¹ * (-((h.natDegree : k) * a)) ∈ Rsub :=
        Rsub.mul_mem (Rsub.inv_mem (Rsub.neg_mem h1)) hcoeff_mem
      have h3 : (-((h.natDegree : k)))⁻¹ * (-((h.natDegree : k) * a)) = a := by
        rw [inv_neg, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul]
      rwa [h3] at h2
    exact ha_not ha_in_R
  have hsub_back := hB_max ⟨B', hB'_indep⟩ (Set.subset_insert a B)
  exact ha_notB (hsub_back (Set.mem_insert a B))

/-- Spanning of `k` over `k ^ (p ^ r)` by `B`-monomials with exponents `< p ^ r`. -/
lemma pBasis_span_pow {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (B : Set k)
    (hB_span : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν) :
    ∀ (r : ℕ) (x : k), ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p ^ r) ∧
      x = ∑ ν ∈ c.support, c ν ^ (p ^ r) * pMonom B ν := by
  intro r
  induction r with
  | zero =>
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · refine ⟨Finsupp.single 0 x, ?_, ?_⟩
      · intro ν hν b
        have : ν = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
        simp [this]
      · simp [Finsupp.support_single _ hx, pMonom_zero]
  | succ r ih =>
    intro x
    obtain ⟨c, hc_lt, hx_eq⟩ := ih x
    have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
    -- Expand each `c ν` via `hB_span`
    let d : (B →₀ ℕ) → (B →₀ ℕ) →₀ k := fun ν => Classical.choose (hB_span (c ν))
    have hd_lt : ∀ ν μ, μ ∈ (d ν).support → ∀ b : B, μ b < p := fun ν μ hμ b =>
      (Classical.choose_spec (hB_span (c ν))).1 μ hμ b
    have hd_eq : ∀ ν, c ν = ∑ μ ∈ (d ν).support, (d ν) μ ^ p * pMonom B μ := fun ν =>
      (Classical.choose_spec (hB_span (c ν))).2
    -- Combine `(ν, μ) ↦ ν + p ^ r • μ` into a single `Finsupp`
    let c' : (B →₀ ℕ) →₀ k :=
      ∑ ν ∈ c.support, ∑ μ ∈ (d ν).support, Finsupp.single (ν + p ^ r • μ) ((d ν) μ)
    have hpair_inj : ∀ ν₁ ∈ c.support, ∀ μ₁ ∈ (d ν₁).support,
        ∀ ν₂ ∈ c.support, ∀ μ₂ ∈ (d ν₂).support,
        ν₁ + p ^ r • μ₁ = ν₂ + p ^ r • μ₂ → ν₁ = ν₂ ∧ μ₁ = μ₂ := by
      intro ν₁ hν₁ μ₁ hμ₁ ν₂ hν₂ μ₂ hμ₂ heq
      have hν_eq : ν₁ = ν₂ := by
        ext b
        have hb := congr_arg (fun f : B →₀ ℕ => f b % p ^ r) heq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Nat.add_mul_mod_self_left] at hb
        rw [Nat.mod_eq_of_lt (hc_lt ν₁ hν₁ b), Nat.mod_eq_of_lt (hc_lt ν₂ hν₂ b)] at hb
        exact hb
      subst hν_eq
      refine ⟨rfl, ?_⟩
      ext b
      have hb := congr_arg (fun f : B →₀ ℕ => f b / p ^ r) heq
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.add_mul_div_left _ _ hpr_pos, Nat.div_eq_of_lt (hc_lt ν₁ hν₁ b), zero_add] at hb
      exact hb
    have hc'_apply : ∀ ν ∈ c.support, ∀ μ ∈ (d ν).support,
        c' (ν + p ^ r • μ) = (d ν) μ := by
      intro ν hν μ hμ
      simp only [c', Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single ν]
      · rw [Finset.sum_eq_single μ]
        · exact Finsupp.single_eq_same
        · intro μ' hμ' hne
          refine Finsupp.single_eq_of_ne fun heq => hne ?_
          exact (hpair_inj ν hν μ' hμ' ν hν μ hμ heq.symm).2
        · intro h; exact absurd hμ h
      · intro ν' hν' hne
        refine Finset.sum_eq_zero fun μ' hμ' => ?_
        refine Finsupp.single_eq_of_ne fun heq => hne ?_
        exact (hpair_inj ν' hν' μ' hμ' ν hν μ hμ heq.symm).1
      · intro h; exact absurd hν h
    have hc'_supp : ∀ τ ∈ c'.support, ∃ ν ∈ c.support, ∃ μ ∈ (d ν).support,
        τ = ν + p ^ r • μ := by
      intro τ hτ
      have hne : c' τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
      simp only [c', Finsupp.finsetSum_apply] at hne
      obtain ⟨ν, hν, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨μ, hμ, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      refine ⟨ν, hν, μ, hμ, ?_⟩
      by_contra hneq
      exact hne2 (Finsupp.single_eq_of_ne hneq)
    refine ⟨c', ?_, ?_⟩
    · intro τ hτ b
      obtain ⟨ν, hν, μ, hμ, rfl⟩ := hc'_supp τ hτ
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 : ν b < p ^ r := hc_lt ν hν b
      have h2 : μ b + 1 ≤ p := hd_lt ν μ hμ b
      calc ν b + p ^ r * μ b < p ^ r + p ^ r * μ b := by omega
        _ = p ^ r * (μ b + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ h2
        _ = p ^ (r + 1) := (pow_succ p r).symm
    · rw [hx_eq]
      have hlhs :
          (∑ ν ∈ c.support, c ν ^ p ^ r * pMonom B ν) =
          ∑ x ∈ c.support.sigma (fun ν => (d ν).support),
            (d x.1 x.2) ^ p ^ (r + 1) * pMonom B (x.1 + p ^ r • x.2) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hd_eq ν, sum_pow_char_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ', pMonom_add, pMonom_nsmul]
        ring
      rw [hlhs]
      refine Finset.sum_nbij (fun x => x.1 + p ^ r • x.2) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma] at hx
        rw [Finsupp.mem_support_iff, hc'_apply x.1 hx.1 x.2 hx.2]
        exact Finsupp.mem_support_iff.mp hx.2
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
        obtain ⟨h1, h2⟩ := hpair_inj x₁.1 hx₁.1 x₁.2 hx₁.2 x₂.1 hx₂.1 x₂.2 hx₂.2 heq
        cases x₁; cases x₂; dsimp at h1 h2; subst h1; subst h2; rfl
      · intro τ hτ
        obtain ⟨ν, hν, μ, hμ, rfl⟩ := hc'_supp τ (Finset.mem_coe.mp hτ)
        exact ⟨⟨ν, μ⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hν, hμ⟩), rfl⟩
      · intro x hx
        simp only [Finset.mem_sigma] at hx
        rw [hc'_apply x.1 hx.1 x.2 hx.2]

/-- Linear independence over `k ^ (p ^ r)` of `B`-monomials with exponents `< p ^ r`. -/
lemma pBasis_indep_pow {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (B : Set k) (hB_indep : IsPIndep p k B) :
    ∀ (r : ℕ) (c : (B →₀ ℕ) →₀ k),
      (∀ ν ∈ c.support, ∀ b : B, ν b < p ^ r) →
      (∑ ν ∈ c.support, c ν ^ (p ^ r) * pMonom B ν) = 0 → c = 0 := by
  intro r
  induction r with
  | zero =>
    intro c hc_lt hsum
    ext ν
    by_cases hν : ν ∈ c.support
    · have hν0 : ν = 0 := by
        ext b
        have := hc_lt ν hν b
        simp only [pow_zero] at this
        exact Nat.lt_one_iff.mp this
      subst hν0
      have hsupp : c.support = {0} := by
        ext μ
        simp only [Finset.mem_singleton]
        constructor
        · intro hμ; ext b; have := hc_lt μ hμ b; simp only [pow_zero] at this
          exact Nat.lt_one_iff.mp this
        · rintro rfl; exact hν
      rw [hsupp, Finset.sum_singleton, pow_zero, pow_one, pMonom_zero, mul_one] at hsum
      exact hsum
    · exact Finsupp.notMem_support_iff.mp hν
  | succ r ih =>
    intro c hc_lt hsum
    have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
    let modR : (B →₀ ℕ) → (B →₀ ℕ) := fun τ => τ.mapRange (fun n => n % p ^ r) (Nat.zero_mod _)
    let divR : (B →₀ ℕ) → (B →₀ ℕ) := fun τ => τ.mapRange (fun n => n / p ^ r) (Nat.zero_div _)
    have hdecomp : ∀ τ : B →₀ ℕ, modR τ + p ^ r • divR τ = τ := fun τ => by
      ext b
      simp only [modR, divR, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply]
      rw [add_comm]
      exact Nat.div_add_mod (τ b) (p ^ r)
    have hmod_lt : ∀ τ : B →₀ ℕ, ∀ b : B, modR τ b < p ^ r := fun τ b => by
      simp only [modR, Finsupp.mapRange_apply]
      exact Nat.mod_lt _ hpr_pos
    have hdiv_lt : ∀ τ ∈ c.support, ∀ b : B, divR τ b < p := fun τ hτ b => by
      simp only [divR, Finsupp.mapRange_apply]
      rw [Nat.div_lt_iff_lt_mul hpr_pos, mul_comm, ← pow_succ]
      exact hc_lt τ hτ b
    let slice : (B →₀ ℕ) → (B →₀ ℕ) →₀ k := fun ν =>
      Finsupp.comapDomain (fun μ => ν + p ^ r • μ) c
        (fun μ₁ _ μ₂ _ h => by
          ext b
          have hb := Finsupp.ext_iff.mp h b
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hb
          exact Nat.eq_of_mul_eq_mul_left hpr_pos (Nat.add_left_cancel hb))
    let outer : (B →₀ ℕ) →₀ k :=
      ∑ ν ∈ c.support.image modR,
        Finsupp.single ν (∑ μ ∈ (slice ν).support, (slice ν) μ ^ p * pMonom B μ)
    have houter_apply : ∀ ν ∈ c.support.image modR,
        outer ν = ∑ μ ∈ (slice ν).support, (slice ν) μ ^ p * pMonom B μ := by
      intro ν hν
      simp only [outer, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single ν]
      · exact Finsupp.single_eq_same
      · intro ν' _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro h; exact absurd hν h
    have houter_supp : outer.support ⊆ c.support.image modR := by
      intro ν hν
      have hne := Finsupp.mem_support_iff.mp hν
      simp only [outer, Finsupp.finsetSum_apply] at hne
      obtain ⟨ν', hν', hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases heq : ν = ν'
      · rwa [heq]
      · exact absurd (Finsupp.single_eq_of_ne heq) hne'
    have houter_lt : ∀ ν ∈ outer.support, ∀ b : B, ν b < p ^ r := by
      intro ν hν b
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (houter_supp hν)
      exact hmod_lt τ b
    have houter_sum : (∑ ν ∈ outer.support, outer ν ^ (p ^ r) * pMonom B ν) = 0 := by
      have hsub : (∑ ν ∈ outer.support, outer ν ^ (p ^ r) * pMonom B ν) =
          ∑ ν ∈ c.support.image modR, outer ν ^ (p ^ r) * pMonom B ν :=
        Finset.sum_subset houter_supp fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, zero_pow hpr_pos.ne', zero_mul]
      rw [hsub, ← hsum]
      have hlhs :
          (∑ ν ∈ c.support.image modR, outer ν ^ (p ^ r) * pMonom B ν) =
          ∑ x ∈ (c.support.image modR).sigma (fun ν => (slice ν).support),
            (slice x.1 x.2) ^ (p ^ (r + 1)) * pMonom B (x.1 + p ^ r • x.2) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun ν hν => ?_
        rw [houter_apply ν hν, sum_pow_char_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ', pMonom_add, pMonom_nsmul]
        ring
      rw [hlhs]
      have hslice_apply : ∀ ν μ, (slice ν) μ = c (ν + p ^ r • μ) := fun _ _ => rfl
      refine Finset.sum_nbij (fun x => x.1 + p ^ r • x.2) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finsupp.mem_support_iff.mpr (by
          rw [← hslice_apply x.1 x.2]
          exact Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hx).2)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
        obtain ⟨τ₁, _, hτ₁⟩ := Finset.mem_image.mp hx₁.1
        obtain ⟨τ₂, _, hτ₂⟩ := Finset.mem_image.mp hx₂.1
        have h1 : x₁.1 = x₂.1 := by
          ext b
          have hb := congr_arg (fun f : B →₀ ℕ => f b % p ^ r) heq
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            Nat.add_mul_mod_self_left] at hb
          rw [← hτ₁, ← hτ₂, Nat.mod_eq_of_lt (hmod_lt τ₁ b), Nat.mod_eq_of_lt (hmod_lt τ₂ b),
            hτ₁, hτ₂] at hb
          exact hb
        have h2 : x₁.2 = x₂.2 := by
          ext b
          have hb := Finsupp.ext_iff.mp heq b
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h1] at hb
          exact Nat.eq_of_mul_eq_mul_left hpr_pos (Nat.add_left_cancel hb)
        cases x₁; cases x₂; dsimp at h1 h2; subst h1; subst h2; rfl
      · intro τ hτ
        have hτmem : τ ∈ c.support := Finset.mem_coe.mp hτ
        refine ⟨⟨modR τ, divR τ⟩, ?_, hdecomp τ⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finsupp.mem_support_iff]
        refine ⟨Finset.mem_image_of_mem modR hτmem, ?_⟩
        change c (modR τ + p ^ r • divR τ) ≠ 0
        rw [hdecomp τ]
        exact Finsupp.mem_support_iff.mp hτmem
      · intro x _
        rfl
    have houter0 : outer = 0 := ih outer houter_lt houter_sum
    ext τ
    by_cases hτ : τ ∈ c.support
    · let ν := modR τ
      have hν_mem : ν ∈ c.support.image modR := Finset.mem_image_of_mem modR hτ
      have hslice_sum : (∑ μ ∈ (slice ν).support, (slice ν) μ ^ p * pMonom B μ) = 0 := by
        rw [← houter_apply ν hν_mem, houter0, Finsupp.zero_apply]
      have hslice_lt : ∀ μ ∈ (slice ν).support, ∀ b : B, μ b < p := by
        intro μ hμ b
        have hslice_apply : ∀ ν μ, (slice ν) μ = c (ν + p ^ r • μ) := fun _ _ => rfl
        have hmem : ν + p ^ r • μ ∈ c.support :=
          Finsupp.mem_support_iff.mpr
            (by rw [← hslice_apply ν μ]; exact Finsupp.mem_support_iff.mp hμ)
        have hlt := hc_lt _ hmem b
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hlt
        have hmul : p ^ r * μ b < p ^ r * p := by
          rw [← pow_succ]; omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hs0 : slice ν = 0 := hB_indep (slice ν) hslice_lt hslice_sum
      have hval : c (modR τ + p ^ r • divR τ) = 0 := Finsupp.ext_iff.mp hs0 (divR τ)
      rwa [hdecomp τ] at hval
    · exact Finsupp.notMem_support_iff.mp hτ

/-! ## Section 3B.2: Cohen Ring `Λ ⊆ WittVector p k` -/

lemma frobenius_teichmuller {k : Type u} [CommRing k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (r : k) : WittVector.frobenius (WittVector.teichmuller p r) =
      (WittVector.teichmuller p r) ^ p := by
  rw [← map_pow (WittVector.teichmuller p)]
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n),
      WittVector.teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n), zero_pow hp.out.ne_zero]

lemma iterate_frobenius_teichmuller {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) (r : k) : WittVector.frobenius^[m] (WittVector.teichmuller p r) =
      (WittVector.teichmuller p r) ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, frobenius_teichmuller, ← pow_mul, ← pow_succ']

lemma iterate_frobenius_map_add {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x y : WittVector p k) :
    WittVector.frobenius^[m] (x + y) = WittVector.frobenius^[m] x + WittVector.frobenius^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add,
      ← Function.iterate_succ_apply' (f := WittVector.frobenius),
      ← Function.iterate_succ_apply' (f := WittVector.frobenius)]

lemma iterate_frobenius_map_mul {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x y : WittVector p k) :
    WittVector.frobenius^[m] (x * y) = WittVector.frobenius^[m] x * WittVector.frobenius^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_mul,
      ← Function.iterate_succ_apply' (f := WittVector.frobenius),
      ← Function.iterate_succ_apply' (f := WittVector.frobenius)]

lemma iterate_frobenius_map_neg {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x : WittVector p k) :
    WittVector.frobenius^[m] (-x) = -WittVector.frobenius^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_neg,
      ← Function.iterate_succ_apply' (f := WittVector.frobenius)]

lemma iterate_frobenius_map_zero {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WittVector.frobenius^[m] (0 : WittVector p k) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma iterate_frobenius_map_one {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WittVector.frobenius^[m] (1 : WittVector p k) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_one]

lemma iterate_frobenius_map_natCast {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    WittVector.frobenius^[m] (n : WittVector p k) = n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_natCast]

lemma iterate_verschiebung_map_zero {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WittVector.verschiebung^[m] (0 : WittVector p k) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma iterate_verschiebung_map_add {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x y : WittVector p k) :
    WittVector.verschiebung^[m] (x + y) =
      WittVector.verschiebung^[m] x + WittVector.verschiebung^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add,
      ← Function.iterate_succ_apply' (f := WittVector.verschiebung),
      ← Function.iterate_succ_apply' (f := WittVector.verschiebung)]

lemma iterate_verschiebung_map_neg {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x : WittVector p k) :
    WittVector.verschiebung^[m] (-x) = -WittVector.verschiebung^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_neg,
      ← Function.iterate_succ_apply' (f := WittVector.verschiebung)]

lemma iterate_verschiebung_map_sum {k : Type u} [CommRing k] (p : ℕ) [Fact p.Prime] {ι : Type*}
    (m : ℕ) (s : Finset ι) (f : ι → WittVector p k) :
    WittVector.verschiebung^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, WittVector.verschiebung^[m] (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_verschiebung_map_add, ih]

/-- Approximating subring `S₀(m)` of `WittVector p k` generated by `F^m(W(k))` and `[B]`. -/
noncomputable def cohenS0 (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (B : Set k) (m : ℕ) :
    Subring (WittVector p k) :=
  Subring.closure
    (Set.range (WittVector.frobenius^[m]) ∪ Set.range (fun b : B => WittVector.teichmuller p b.1))

/-- The Cohen ring `Λ ⊆ WittVector p k` associated to a `p`-basis `B` of `k`. -/
noncomputable def cohenRing (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (B : Set k) :
    Subring (WittVector p k) :=
  ⨅ n : ℕ,
    ((cohenS0 p k B n).map (WittVector.truncate (n + 1))).comap (WittVector.truncate (n + 1))

lemma mem_cohenRing_iff {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {B : Set k}
    {x : WittVector p k} :
    x ∈ cohenRing p k B ↔
      ∀ n : ℕ, ∃ s ∈ cohenS0 p k B n,
        WittVector.truncate (n + 1) x = WittVector.truncate (n + 1) s := by
  simp only [cohenRing, Subring.mem_iInf, Subring.mem_comap, Subring.mem_map]
  constructor
  · intro h n; obtain ⟨s, hs, heq⟩ := h n; exact ⟨s, hs, heq.symm⟩
  · intro h n; obtain ⟨s, hs, heq⟩ := h n; exact ⟨s, hs, heq.symm⟩

lemma truncate_eq_iff_coeff {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}
    {x y : WittVector p k} :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ j < n, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congr_arg (fun t : TruncatedWittVector p n k => t.coeff ⟨j, hj⟩) h
    exact this
  · intro h
    ext ⟨j, hj⟩
    exact h j hj

lemma cohenS0_antitone (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (B : Set k) (n : ℕ) :
    cohenS0 p k B (n + 1) ≤ cohenS0 p k B n := by
  rw [cohenS0, Subring.closure_le]
  rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
  · apply Subring.subset_closure
    left
    exact ⟨WittVector.frobenius x, by rw [Function.iterate_succ_apply]⟩
  · apply Subring.subset_closure
    right
    exact ⟨b, rfl⟩

lemma cohenS0_form {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} {m : ℕ} {s : WittVector p k} (hs : s ∈ cohenS0 p k B m) :
    ∃ f : (B →₀ ℕ) →₀ WittVector p k,
      (∀ ν ∈ f.support, ∀ b : B, ν b < p ^ m) ∧
      s = ∑ ν ∈ f.support,
        (WittVector.frobenius^[m] (f ν)) * WittVector.teichmuller p (pMonom B ν) := by
  have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
  let Fset : Set (WittVector p k) := { t | ∃ f : (B →₀ ℕ) →₀ WittVector p k,
    (∀ ν ∈ f.support, ∀ b : B, ν b < p ^ m) ∧
    t = ∑ ν ∈ f.support,
      (WittVector.frobenius^[m] (f ν)) * WittVector.teichmuller p (pMonom B ν) }
  have hF_zero : (0 : WittVector p k) ∈ Fset := ⟨0, by simp, by simp⟩
  have hF_one : (1 : WittVector p k) ∈ Fset :=
    ⟨Finsupp.single 0 1, fun ν hν b => by
      have : ν = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
      rw [this, Finsupp.zero_apply]; exact hpm_pos,
      by simp [pMonom_zero]⟩
  have hF_add : ∀ {x y : WittVector p k}, x ∈ Fset → y ∈ Fset → x + y ∈ Fset := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    refine ⟨f₁ + f₂, ?_, ?_⟩
    · intro ν hν b
      rcases Finset.mem_union.mp (Finsupp.support_add hν) with h1 | h2
      · exact hf₁ ν h1 b
      · exact hf₂ ν h2 b
    · let S := f₁.support ∪ f₂.support
      have hs1 : (∑ ν ∈ f₁.support,
          WittVector.frobenius^[m] (f₁ ν) * WittVector.teichmuller p (pMonom B ν)) =
          ∑ ν ∈ S, WittVector.frobenius^[m] (f₁ ν) * WittVector.teichmuller p (pMonom B ν) :=
        Finset.sum_subset Finset.subset_union_left fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, iterate_frobenius_map_zero, zero_mul]
      have hs2 : (∑ ν ∈ f₂.support,
          WittVector.frobenius^[m] (f₂ ν) * WittVector.teichmuller p (pMonom B ν)) =
          ∑ ν ∈ S, WittVector.frobenius^[m] (f₂ ν) * WittVector.teichmuller p (pMonom B ν) :=
        Finset.sum_subset Finset.subset_union_right fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, iterate_frobenius_map_zero, zero_mul]
      have hs12 : (∑ ν ∈ (f₁ + f₂).support,
          WittVector.frobenius^[m] ((f₁ + f₂) ν) * WittVector.teichmuller p (pMonom B ν)) =
          ∑ ν ∈ S, WittVector.frobenius^[m] ((f₁ + f₂) ν) *
            WittVector.teichmuller p (pMonom B ν) :=
        Finset.sum_subset Finsupp.support_add fun ν _ hν => by
          rw [Finsupp.notMem_support_iff.mp hν, iterate_frobenius_map_zero, zero_mul]
      rw [hs1, hs2, hs12, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.add_apply, iterate_frobenius_map_add, add_mul]
  have hF_neg : ∀ {x : WittVector p k}, x ∈ Fset → -x ∈ Fset := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, ?_, ?_⟩
    · intro ν hν b; rw [Finsupp.support_neg] at hν; exact hf ν hν b
    · rw [Finsupp.support_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.neg_apply, iterate_frobenius_map_neg, neg_mul]
  have hF_sum : ∀ {ι : Type u} (S : Finset ι) (g : ι → WittVector p k), (∀ i ∈ S, g i ∈ Fset) →
      (∑ i ∈ S, g i) ∈ Fset := by
    intro ι S g hg
    induction S using Finset.induction_on with
    | empty => simpa using hF_zero
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact hF_add (hg i (Finset.mem_insert_self i S))
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  have hF_mul : ∀ {x y : WittVector p k}, x ∈ Fset → y ∈ Fset → x * y ∈ Fset := by
    rintro _ _ ⟨f₁, _, rfl⟩ ⟨f₂, _, rfl⟩
    rw [Finset.sum_mul]
    refine hF_sum _ _ fun ν₁ _ => ?_
    rw [Finset.mul_sum]
    refine hF_sum _ _ fun ν₂ _ => ?_
    let q : B →₀ ℕ := (ν₁ + ν₂).mapRange (fun n => n / p ^ m) (Nat.zero_div _)
    let r : B →₀ ℕ := (ν₁ + ν₂).mapRange (fun n => n % p ^ m) (Nat.zero_mod _)
    have hqr : ν₁ + ν₂ = p ^ m • q + r := by
      ext b
      simp only [q, r, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply]
      exact (Nat.div_add_mod (ν₁ b + ν₂ b) (p ^ m)).symm
    have hr_lt : ∀ b : B, r b < p ^ m := fun b => by
      simp only [r, Finsupp.mapRange_apply]
      exact Nat.mod_lt _ hpm_pos
    have hteich :
        WittVector.teichmuller p (pMonom B ν₁) * WittVector.teichmuller p (pMonom B ν₂) =
        WittVector.frobenius^[m] (WittVector.teichmuller p (pMonom B q)) *
          WittVector.teichmuller p (pMonom B r) := by
      rw [← map_mul, ← pMonom_add, hqr, pMonom_add, pMonom_nsmul, map_mul, map_pow,
        iterate_frobenius_teichmuller]
    let z := f₁ ν₁ * f₂ ν₂ * WittVector.teichmuller p (pMonom B q)
    have hterm :
        (WittVector.frobenius^[m] (f₁ ν₁) * WittVector.teichmuller p (pMonom B ν₁)) *
        (WittVector.frobenius^[m] (f₂ ν₂) * WittVector.teichmuller p (pMonom B ν₂)) =
        WittVector.frobenius^[m] z * WittVector.teichmuller p (pMonom B r) := by
      calc (WittVector.frobenius^[m] (f₁ ν₁) * WittVector.teichmuller p (pMonom B ν₁)) *
            (WittVector.frobenius^[m] (f₂ ν₂) * WittVector.teichmuller p (pMonom B ν₂))
          = (WittVector.frobenius^[m] (f₁ ν₁) * WittVector.frobenius^[m] (f₂ ν₂)) *
            (WittVector.teichmuller p (pMonom B ν₁) * WittVector.teichmuller p (pMonom B ν₂)) := by
              ring
        _ = (WittVector.frobenius^[m] (f₁ ν₁) * WittVector.frobenius^[m] (f₂ ν₂)) *
            (WittVector.frobenius^[m] (WittVector.teichmuller p (pMonom B q)) *
              WittVector.teichmuller p (pMonom B r)) := by rw [hteich]
        _ = WittVector.frobenius^[m] z * WittVector.teichmuller p (pMonom B r) := by
            simp only [z, iterate_frobenius_map_mul]; ring
    rw [hterm]
    by_cases hz : z = 0
    · rw [hz, iterate_frobenius_map_zero, zero_mul]; exact hF_zero
    · refine ⟨Finsupp.single r z, ?_, ?_⟩
      · intro ν hν b
        have : ν = r := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
        rw [this]; exact hr_lt b
      · rw [Finsupp.support_single r hz, Finset.sum_singleton, Finsupp.single_eq_same]
  let Fsub : Subring (WittVector p k) := {
    carrier := Fset
    mul_mem' := hF_mul
    one_mem' := hF_one
    add_mem' := hF_add
    zero_mem' := hF_zero
    neg_mem' := hF_neg
  }
  have hle : cohenS0 p k B m ≤ Fsub := by
    rw [cohenS0, Subring.closure_le]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · by_cases hy : y = 0
      · rw [hy, iterate_frobenius_map_zero]; exact hF_zero
      · refine ⟨Finsupp.single 0 y, ?_, ?_⟩
        · intro ν hν b
          have : ν = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
          rw [this, Finsupp.zero_apply]; exact hpm_pos
        · rw [Finsupp.support_single 0 hy, Finset.sum_singleton, Finsupp.single_eq_same,
            pMonom_zero, map_one, mul_one]
    · cases m with
      | zero =>
        by_cases hb : WittVector.teichmuller p b.1 = 0
        · change WittVector.teichmuller p b.1 ∈ Fset; rw [hb]; exact hF_zero
        · refine ⟨Finsupp.single 0 (WittVector.teichmuller p b.1), ?_, ?_⟩
          · intro ν hν b'
            have : ν = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
            rw [this, Finsupp.zero_apply]; simp
          · rw [Finsupp.support_single 0 hb, Finset.sum_singleton, Finsupp.single_eq_same,
              pMonom_zero, map_one, mul_one]; rfl
      | succ m =>
        have h1lt : 1 < p ^ (m + 1) :=
          lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (Nat.succ_ne_zero m) p)
        refine ⟨Finsupp.single (Finsupp.single b 1) 1, ?_, ?_⟩
        · intro ν hν b'
          have hνeq : ν = Finsupp.single b 1 :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
          rw [hνeq]
          by_cases hb' : b' = b
          · subst hb'; rw [Finsupp.single_eq_same]; exact h1lt
          · rw [Finsupp.single_eq_of_ne hb']; exact pow_pos hp.out.pos (m + 1)
        · rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
            Finsupp.single_eq_same, iterate_frobenius_map_one, one_mul, pMonom_single, pow_one]
  exact hle hs

lemma cohenS0_mul_p_mem {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} {n : ℕ} {s : WittVector p k} (hs : s ∈ cohenS0 p k B n) :
    s * (p : WittVector p k) ∈ cohenS0 p k B (n + 1) := by
  obtain ⟨f, _, rfl⟩ := cohenS0_form hs
  rw [Finset.sum_mul]
  refine Subring.sum_mem _ fun ν _ => ?_
  have h1 : WittVector.frobenius^[n] (f ν) * WittVector.teichmuller p (pMonom B ν) *
      (p : WittVector p k) =
      WittVector.frobenius^[n + 1] (WittVector.verschiebung (f ν)) *
        WittVector.teichmuller p (pMonom B ν) := by
    rw [Function.iterate_succ_apply, WittVector.frobenius_verschiebung,
      iterate_frobenius_map_mul, iterate_frobenius_map_natCast]
    ring
  rw [h1]
  refine Subring.mul_mem _ ?_ ?_
  · apply Subring.subset_closure
    left
    exact ⟨WittVector.verschiebung (f ν), rfl⟩
  · have hmon : WittVector.teichmuller p (pMonom B ν) ∈ cohenS0 p k B (n + 1) := by
      simp only [pMonom, map_finsuppProd]
      refine Subring.prod_mem _ fun b _ => ?_
      dsimp only
      rw [map_pow]
      refine Subring.pow_mem _ ?_ _
      apply Subring.subset_closure
      right
      exact ⟨b, rfl⟩
    exact hmon

lemma cohenS0_dvd_p {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B) {n : ℕ} {s : WittVector p k}
    (hs : s ∈ cohenS0 p k B (n + 1)) (hs0 : s.coeff 0 = 0) :
    ∃ t ∈ cohenS0 p k B n, s = t * (p : WittVector p k) := by
  obtain ⟨f, hf_lt, rfl⟩ := cohenS0_form hs
  let c : (B →₀ ℕ) →₀ k := f.mapRange (fun y => y.coeff 0) (by simp)
  have hc_lt : ∀ ν ∈ c.support, ∀ b : B, ν b < p ^ (n + 1) := fun ν hν b =>
    hf_lt ν (Finsupp.support_mapRange hν) b
  have hc_sum : (∑ ν ∈ c.support, c ν ^ (p ^ (n + 1)) * pMonom B ν) = 0 := by
    have hsub : (∑ ν ∈ c.support, c ν ^ (p ^ (n + 1)) * pMonom B ν) =
        ∑ ν ∈ f.support, (f ν).coeff 0 ^ (p ^ (n + 1)) * pMonom B ν := by
      refine (Finset.sum_subset Finsupp.support_mapRange fun ν _ hν => ?_).trans
        (Finset.sum_congr rfl fun ν _ => by simp [c])
      have hc0 : c ν = 0 := Finsupp.notMem_support_iff.mp hν
      simp [hc0, zero_pow (pow_pos (Fact.out : p.Prime).pos (n + 1)).ne']
    rw [hsub]
    have hcoeff0 :
        (∑ ν ∈ f.support,
          WittVector.frobenius^[n + 1] (f ν) * WittVector.teichmuller p (pMonom B ν)).coeff 0 =
        ∑ ν ∈ f.support, (f ν).coeff 0 ^ (p ^ (n + 1)) * pMonom B ν := by
      change WittVector.constantCoeff _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul]
      change (WittVector.frobenius^[n + 1] (f ν)).coeff 0 *
        (WittVector.teichmuller p (pMonom B ν)).coeff 0 = _
      rw [WittVector.iterate_frobenius_coeff, WittVector.teichmuller_coeff_zero]
    rw [← hcoeff0]
    exact hs0
  have hc0 : c = 0 := pBasis_indep_pow p B hB_indep (n + 1) c hc_lt hc_sum
  -- Every `f ν` has `(f ν).coeff 0 = 0`, so `f ν = verschiebung (z ν)`
  let z : (B →₀ ℕ) → WittVector p k := fun ν => WittVector.mk p (fun j => (f ν).coeff (j + 1))
  have hfz : ∀ ν : B →₀ ℕ, f ν = WittVector.verschiebung (z ν) := fun ν => by
    ext j
    cases j with
    | zero =>
      rw [WittVector.verschiebung_coeff_zero]
      exact Finsupp.ext_iff.mp hc0 ν
    | succ j =>
      rw [WittVector.verschiebung_coeff_succ]
      rfl
  let t : WittVector p k :=
    ∑ ν ∈ f.support, WittVector.frobenius^[n] (z ν) * WittVector.teichmuller p (pMonom B ν)
  have ht_mem : t ∈ cohenS0 p k B n := by
    refine Subring.sum_mem _ fun ν _ => Subring.mul_mem _ ?_ ?_
    · apply Subring.subset_closure; left; exact ⟨z ν, rfl⟩
    · simp only [pMonom, map_finsuppProd]
      refine Subring.prod_mem _ fun b _ => ?_
      dsimp only
      rw [map_pow]
      refine Subring.pow_mem _ ?_ _
      apply Subring.subset_closure; right; exact ⟨b, rfl⟩
  refine ⟨t, ht_mem, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hfz ν, Function.iterate_succ_apply, WittVector.frobenius_verschiebung,
    iterate_frobenius_map_mul, iterate_frobenius_map_natCast]
  ring

lemma cohenS0_lift_step {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B)
    (hB_span : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν) :
    ∀ (n : ℕ) (s : WittVector p k), s ∈ cohenS0 p k B n →
      ∃ s' ∈ cohenS0 p k B (n + 1),
        WittVector.truncate (n + 1) s' = WittVector.truncate (n + 1) s := by
  have hsurj0 : ∀ (m : ℕ) (a : k), ∃ u ∈ cohenS0 p k B m, u.coeff 0 = a := by
    intro m a
    obtain ⟨c, _, ha⟩ := pBasis_span_pow p B hB_span m a
    let u : WittVector p k :=
      ∑ ν ∈ c.support,
        WittVector.frobenius^[m] (WittVector.teichmuller p (c ν)) *
          WittVector.teichmuller p (pMonom B ν)
    refine ⟨u, ?_, ?_⟩
    · refine Subring.sum_mem _ fun ν _ => Subring.mul_mem _ ?_ ?_
      · apply Subring.subset_closure; left; exact ⟨WittVector.teichmuller p (c ν), rfl⟩
      · simp only [pMonom, map_finsuppProd]
        refine Subring.prod_mem _ fun b _ => ?_
        dsimp only
        rw [map_pow]
        refine Subring.pow_mem _ ?_ _
        apply Subring.subset_closure; right; exact ⟨b, rfl⟩
    · change WittVector.constantCoeff u = a
      rw [ha, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul]
      change (WittVector.frobenius^[m] (WittVector.teichmuller p (c ν))).coeff 0 *
        (WittVector.teichmuller p (pMonom B ν)).coeff 0 = _
      rw [WittVector.iterate_frobenius_coeff, WittVector.teichmuller_coeff_zero,
        WittVector.teichmuller_coeff_zero]
  intro n
  induction n with
  | zero =>
    intro s _
    obtain ⟨u, hu, hu0⟩ := hsurj0 1 (s.coeff 0)
    refine ⟨u, hu, ?_⟩
    rw [truncate_eq_iff_coeff]
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; exact hu0
  | succ m ih =>
    intro s hs
    obtain ⟨u, hu, hu0⟩ := hsurj0 (m + 2) (s.coeff 0)
    have hu_in : u ∈ cohenS0 p k B (m + 1) := cohenS0_antitone p k B (m + 1) hu
    have hdiff_in : s - u ∈ cohenS0 p k B (m + 1) := Subring.sub_mem _ hs hu_in
    have hdiff0 : (s - u).coeff 0 = 0 := by
      change WittVector.constantCoeff (s - u) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hu0.symm
    obtain ⟨t, ht, hst⟩ := cohenS0_dvd_p hB_indep hdiff_in hdiff0
    obtain ⟨t', ht', htt'⟩ := ih t ht
    refine ⟨u + t' * (p : WittVector p k),
      Subring.add_mem _ hu (cohenS0_mul_p_mem ht'), ?_⟩
    have hs_eq : s = u + t * (p : WittVector p k) := eq_add_of_sub_eq' hst
    rw [hs_eq, map_add, map_add]
    congr 1
    rw [truncate_eq_iff_coeff] at htt' ⊢
    intro j hj
    cases j with
    | zero => rw [WittVector.mul_charP_coeff_zero, WittVector.mul_charP_coeff_zero]
    | succ j =>
      rw [WittVector.mul_charP_coeff_succ, WittVector.mul_charP_coeff_succ, htt' j (by omega)]

lemma cohenRing_surj_k {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B)
    (hB_span : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν)
    (a : k) :
    ∃ x : cohenRing p k B, x.1.coeff 0 = a := by
  let step : ∀ n : ℕ, { s : WittVector p k // s ∈ cohenS0 p k B n } →
      { s : WittVector p k // s ∈ cohenS0 p k B (n + 1) } := fun n x =>
    ⟨Classical.choose (cohenS0_lift_step hB_indep hB_span n x.1 x.2),
      (Classical.choose_spec (cohenS0_lift_step hB_indep hB_span n x.1 x.2)).1⟩
  have hstep_eq : ∀ n (x : { s : WittVector p k // s ∈ cohenS0 p k B n }),
      WittVector.truncate (n + 1) (step n x).1 = WittVector.truncate (n + 1) x.1 := fun n x =>
    (Classical.choose_spec (cohenS0_lift_step hB_indep hB_span n x.1 x.2)).2
  have h0 : WittVector.teichmuller p a ∈ cohenS0 p k B 0 := by
    apply Subring.subset_closure; left; exact ⟨WittVector.teichmuller p a, rfl⟩
  let s : ∀ n : ℕ, { w : WittVector p k // w ∈ cohenS0 p k B n } :=
    Nat.rec ⟨WittVector.teichmuller p a, h0⟩ step
  have hs_compat : ∀ m n : ℕ, m ≤ n →
      WittVector.truncate (m + 1) (s n).1 = WittVector.truncate (m + 1) (s m).1 := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih =>
      have hmn' : m ≤ n := hmn
      rw [truncate_eq_iff_coeff] at ih ⊢
      intro j hj
      have h1 := truncate_eq_iff_coeff.mp (hstep_eq n (s n)) j (by omega)
      exact h1.trans (ih j hj)
  let x : WittVector p k := WittVector.mk p (fun j => (s j).1.coeff j)
  have hx_mem : x ∈ cohenRing p k B := by
    rw [mem_cohenRing_iff]
    intro n
    refine ⟨(s n).1, (s n).2, ?_⟩
    rw [truncate_eq_iff_coeff]
    intro j hj
    exact (truncate_eq_iff_coeff.mp (hs_compat j n (by omega)) j (Nat.lt_succ_self j)).symm
  exact ⟨⟨x, hx_mem⟩, WittVector.teichmuller_coeff_zero p a⟩

lemma cohenRing_dvd_p {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B)
    (x : cohenRing p k B) (hx0 : x.1.coeff 0 = 0) :
    ∃ y : cohenRing p k B, x = y * (p : cohenRing p k B) := by
  have hpow_inj : Function.Injective (fun a : k => a ^ p) := by
    intro a b hab
    dsimp only at hab
    have h0 : (a - b) ^ p = 0 := by
      rw [sub_eq_add_neg, add_pow_char]
      have hneg : (-b) ^ p = -(b ^ p) := by
        have := add_pow_char b (-b) p
        rw [add_neg_cancel, zero_pow hp.out.pos.ne'] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      rw [hneg, hab, add_neg_cancel]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  have hsn : ∀ n : ℕ, ∃ t ∈ cohenS0 p k B n,
      WittVector.truncate (n + 2) x.1 = WittVector.truncate (n + 2) (t * (p : WittVector p k)) := by
    intro n
    obtain ⟨s, hs, htr⟩ := mem_cohenRing_iff.mp x.2 (n + 1)
    have hs0 : s.coeff 0 = 0 := by
      have := truncate_eq_iff_coeff.mp htr 0 (Nat.zero_lt_succ (n + 1))
      rw [← this, hx0]
    obtain ⟨t, ht, rfl⟩ := cohenS0_dvd_p hB_indep hs hs0
    exact ⟨t, ht, htr⟩
  let t : ℕ → WittVector p k := fun n => Classical.choose (hsn n)
  have ht_mem : ∀ n, t n ∈ cohenS0 p k B n := fun n => (Classical.choose_spec (hsn n)).1
  have ht_eq : ∀ n j, j ≤ n → (t n).coeff j ^ p = x.1.coeff (j + 1) := fun n j hjn => by
    have h1 := truncate_eq_iff_coeff.mp (Classical.choose_spec (hsn n)).2 (j + 1) (by omega)
    rw [WittVector.mul_charP_coeff_succ] at h1
    exact h1.symm
  let y : WittVector p k := WittVector.mk p (fun j => (t j).coeff j)
  have hy_mem : y ∈ cohenRing p k B := by
    rw [mem_cohenRing_iff]
    intro n
    refine ⟨t n, ht_mem n, ?_⟩
    rw [truncate_eq_iff_coeff]
    intro j hj
    apply hpow_inj
    exact (ht_eq j j le_rfl).trans (ht_eq n j (by omega)).symm
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
  ext j
  cases j with
  | zero => rw [show ((⟨y, hy_mem⟩ * (p : cohenRing p k B) : cohenRing p k B).1) =
      y * (p : WittVector p k) from rfl, WittVector.mul_charP_coeff_zero, hx0]
  | succ j =>
    rw [show ((⟨y, hy_mem⟩ * (p : cohenRing p k B) : cohenRing p k B).1) =
      y * (p : WittVector p k) from rfl, WittVector.mul_charP_coeff_succ]
    exact (ht_eq j j le_rfl).symm

lemma cohenRing_dvd_p_pow {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B) :
    ∀ (n : ℕ) (x : cohenRing p k B), (∀ j < n, x.1.coeff j = 0) →
      ∃ y : cohenRing p k B, x = y * (p : cohenRing p k B) ^ n := by
  intro n
  induction n with
  | zero => intro x _; exact ⟨x, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨x', hx'⟩ := cohenRing_dvd_p hB_indep x (hx 0 (Nat.zero_lt_succ n))
    have hx'_zero : ∀ j < n, x'.1.coeff j = 0 := by
      intro j hj
      have h1 : x.1.coeff (j + 1) = (x'.1.coeff j) ^ p := by
        rw [hx']
        exact WittVector.mul_charP_coeff_succ x'.1 j
      rw [hx (j + 1) (by omega)] at h1
      exact eq_zero_of_pow_eq_zero h1.symm
    obtain ⟨y, hy⟩ := ih x' hx'_zero
    refine ⟨y, ?_⟩
    rw [hx', hy, pow_succ, mul_assoc]

lemma cohenRing_isUnit_of_coeff_zero_ne {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B)
    (hB_span : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν)
    (x : cohenRing p k B) (hx0 : x.1.coeff 0 ≠ 0) :
    IsUnit x := by
  have hstep : ∀ n : ℕ, ∀ y : cohenRing p k B,
      (∀ j ≤ n, (1 - x * y).1.coeff j = 0) →
      ∃ y' : cohenRing p k B,
        (∀ j ≤ n, y'.1.coeff j = y.1.coeff j) ∧
        (∀ j ≤ n + 1, (1 - x * y').1.coeff j = 0) := by
    intro n y hy
    obtain ⟨r, hr⟩ := cohenRing_dvd_p_pow hB_indep (n + 1) (1 - x * y) (fun j hj => hy j (by omega))
    obtain ⟨z, hz⟩ := cohenRing_surj_k hB_indep hB_span ((x.1.coeff 0)⁻¹ * r.1.coeff 0)
    let y' : cohenRing p k B := y + z * (p : cohenRing p k B) ^ (n + 1)
    refine ⟨y', ?_, ?_⟩
    · intro j hj
      have htr : WittVector.truncate (n + 1) (z * (p : cohenRing p k B) ^ (n + 1)).1 = 0 := by
        rw [← map_zero (WittVector.truncate (n + 1)), truncate_eq_iff_coeff]
        intro i hi
        change (z.1 * (p : WittVector p k) ^ (n + 1)).coeff i = (0 : WittVector p k).coeff i
        rw [WittVector.zero_coeff]
        exact WittVector.mul_pow_charP_coeff_zero z.1 hi
      have htr' : WittVector.truncate (n + 1) y'.1 = WittVector.truncate (n + 1) y.1 := by
        change WittVector.truncate (n + 1) (y.1 + (z * (p : cohenRing p k B) ^ (n + 1)).1) = _
        rw [map_add, htr, add_zero]
      exact truncate_eq_iff_coeff.mp htr' j (by omega)
    · have hdiff : 1 - x * y' = (r - x * z) * (p : cohenRing p k B) ^ (n + 1) := by
        calc 1 - x * y' = (1 - x * y) - x * z * (p : cohenRing p k B) ^ (n + 1) := by
              simp only [y']; ring
          _ = (r - x * z) * (p : cohenRing p k B) ^ (n + 1) := by rw [hr]; ring
      have hrxz0 : (r - x * z).1.coeff 0 = 0 := by
        change WittVector.constantCoeff (r.1 - x.1 * z.1) = 0
        rw [map_sub, map_mul]
        change r.1.coeff 0 - x.1.coeff 0 * z.1.coeff 0 = 0
        rw [hz, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, sub_self]
      obtain ⟨r', hr'⟩ := cohenRing_dvd_p hB_indep (r - x * z) hrxz0
      have hdiff2 : 1 - x * y' = r' * (p : cohenRing p k B) ^ (n + 2) := by
        rw [hdiff, hr', pow_succ]
        ring
      intro j hj
      rw [hdiff2]
      exact WittVector.mul_pow_charP_coeff_zero r'.1 (by omega)
  obtain ⟨y0, hy0⟩ := cohenRing_surj_k hB_indep hB_span (x.1.coeff 0)⁻¹
  have hbase : ∀ j ≤ 0, (1 - x * y0).1.coeff j = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change WittVector.constantCoeff (1 - x.1 * y0.1) = 0
    rw [map_sub, map_one, map_mul]
    change 1 - x.1.coeff 0 * y0.1.coeff 0 = 0
    rw [hy0, mul_inv_cancel₀ hx0, sub_self]
  let Y : ∀ n : ℕ, { y : cohenRing p k B // ∀ j ≤ n, (1 - x * y).1.coeff j = 0 } :=
    Nat.rec ⟨y0, hbase⟩ fun n yn =>
      ⟨Classical.choose (hstep n yn.1 yn.2), (Classical.choose_spec (hstep n yn.1 yn.2)).2⟩
  have hY_compat : ∀ m n : ℕ, m ≤ n → ∀ j ≤ m, (Y n).1.1.coeff j = (Y m).1.1.coeff j := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step n hmn ih =>
      have hmn' : m ≤ n := hmn
      intro j hj
      have h1 := (Classical.choose_spec (hstep n (Y n).1 (Y n).2)).1 j (by omega)
      exact h1.trans (ih j hj)
  let y : WittVector p k := WittVector.mk p (fun j => (Y j).1.1.coeff j)
  have hy_tr : ∀ n : ℕ, WittVector.truncate (n + 1) y = WittVector.truncate (n + 1) (Y n).1.1 := by
    intro n
    rw [truncate_eq_iff_coeff]
    intro j hj
    exact (hY_compat j n (by omega) j le_rfl).symm
  have hy_mem : y ∈ cohenRing p k B := by
    rw [mem_cohenRing_iff]
    intro n
    obtain ⟨s, hs, htr⟩ := mem_cohenRing_iff.mp (Y n).1.2 n
    exact ⟨s, hs, (hy_tr n).trans htr⟩
  have hxy : x * ⟨y, hy_mem⟩ = 1 := by
    apply Subtype.ext
    ext n
    have htr : WittVector.truncate (n + 1) (1 - x.1 * y) = 0 := by
      rw [map_sub, map_mul, hy_tr n, ← map_mul, ← map_sub,
        ← map_zero (WittVector.truncate (n + 1)), truncate_eq_iff_coeff]
      intro j hj
      rw [WittVector.zero_coeff]
      exact (Y n).2 j (by omega)
    have h1 : WittVector.truncate (n + 1) (x.1 * y) = WittVector.truncate (n + 1) 1 := by
      rw [map_sub] at htr
      exact (sub_eq_zero.mp htr).symm
    exact truncate_eq_iff_coeff.mp h1 n (Nat.lt_succ_self n)
  exact isUnit_iff_exists_inv.mpr ⟨⟨y, hy_mem⟩, hxy⟩

/-- The Cohen ring `Λ = cohenRing p k B` is a char-0 DVR with uniformizer `p` and `#Λ ≥ #k ^ ℵ₀`. -/
lemma cohenRing_properties {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {B : Set k} (hB_indep : IsPIndep p k B)
    (hB_span : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ ν ∈ c.support, ∀ b : B, ν b < p) ∧ x = ∑ ν ∈ c.support, c ν ^ p * pMonom B ν) :
    let Λ := cohenRing p k B
    IsDomain Λ ∧
    IsDiscreteValuationRing Λ ∧
    CharZero Λ ∧
    Irreducible (p : Λ) ∧
    (∀ x : Λ, IsUnit x ↔ x.1.coeff 0 ≠ 0) ∧
    Cardinal.mk k ^ Cardinal.aleph0 ≤ Cardinal.mk Λ := by
  intro Λ
  have hunit_iff : ∀ x : Λ, IsUnit x ↔ x.1.coeff 0 ≠ 0 := by
    intro x
    refine ⟨fun hu h0 => ?_, cohenRing_isUnit_of_coeff_zero_ne hB_indep hB_span x⟩
    obtain ⟨u, rfl⟩ := hu
    have h1 : ((u : Λ) * ↑(u⁻¹)).1.coeff 0 = 1 := by
      rw [Units.mul_inv]; exact WittVector.one_coeff_zero p k
    change WittVector.constantCoeff ((u : Λ).1 * (↑(u⁻¹) : Λ).1) = 1 at h1
    rw [map_mul] at h1
    change (u : Λ).1.coeff 0 * (↑(u⁻¹) : Λ).1.coeff 0 = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hfact : ∀ x : Λ, x ≠ 0 → ∃ (u : Λ) (n : ℕ), IsUnit u ∧ x = u * (p : Λ) ^ n := by
    intro x hx
    have hex : ∃ j : ℕ, x.1.coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (Subtype.ext (WittVector.ext fun j =>
        (hall j).trans (WittVector.zero_coeff p k j).symm))
    let n := Nat.find hex
    have hmin : ∀ j < n, x.1.coeff j = 0 := fun j hj => by
      have := Nat.find_min hex hj
      push Not at this; exact this
    have hn_ne : x.1.coeff n ≠ 0 := Nat.find_spec hex
    obtain ⟨u, hu⟩ := cohenRing_dvd_p_pow hB_indep n x hmin
    have hu0 : u.1.coeff 0 ≠ 0 := by
      intro h0
      have hxn : x.1.coeff n = (u.1.coeff 0) ^ (p ^ n) := by
        rw [hu]
        have := WittVector.mul_pow_charP_coeff_succ u.1 (m := 0) (n := n)
        simpa using this
      rw [h0, zero_pow (pow_pos hp.out.pos n).ne'] at hxn
      exact hn_ne hxn
    exact ⟨u, n, (hunit_iff u).mpr hu0, hu⟩
  have hdom : IsDomain Λ := by
    have hnt : Nontrivial Λ := ⟨⟨0, 1, fun h => by
      have h0 := congr_arg (fun z : Λ => z.1.coeff 0) h
      rw [show (0 : Λ).1.coeff 0 = 0 from WittVector.zero_coeff p k 0,
        show (1 : Λ).1.coeff 0 = 1 from WittVector.one_coeff_zero p k] at h0
      exact zero_ne_one h0⟩⟩
    let : NoZeroDivisors Λ := ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨u, m, hu, rfl⟩ := hfact a h.1
      obtain ⟨v, n, hv, rfl⟩ := hfact b h.2
      have hprod : u * (p : Λ) ^ m * (v * (p : Λ) ^ n) = (u * v) * (p : Λ) ^ (m + n) := by
        rw [pow_add]; ring
      rw [hprod] at hab
      have hcoeff : ((u * v) * (p : Λ) ^ (m + n)).1.coeff (m + n) =
          ((u * v).1.coeff 0) ^ (p ^ (m + n)) := by
        simpa using WittVector.mul_pow_charP_coeff_succ (u * v).1 (m := 0) (n := m + n)
      rw [hab, show (0 : Λ).1.coeff (m + n) = 0 from WittVector.zero_coeff p k (m + n)] at hcoeff
      have h0 : (u * v).1.coeff 0 = 0 := eq_zero_of_pow_eq_zero hcoeff.symm
      exact ((hunit_iff (u * v)).mp (hu.mul hv)) h0⟩
    exact NoZeroDivisors.to_isDomain Λ
  have hp_not_unit : ¬ IsUnit (p : Λ) := by
    rw [hunit_iff]
    push Not
    have : ((p : Λ).1) = (1 : WittVector p k) * (p : WittVector p k) := by rw [one_mul]; rfl
    rw [this, WittVector.mul_charP_coeff_zero]
  have hp_coeff1 : (p : Λ).1.coeff 1 = 1 := by
    have : ((p : Λ).1) = (1 : WittVector p k) * (p : WittVector p k) := by rw [one_mul]; rfl
    rw [this, WittVector.mul_charP_coeff_succ]
    simp
  have hp_irred : Irreducible (p : Λ) := by
    refine ⟨hp_not_unit, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_mul] at hab
      have := congr_arg (fun z : Λ => z.1.coeff 1) hab
      rw [hp_coeff1, show (0 : Λ).1.coeff 1 = 0 from WittVector.zero_coeff p k 1] at this
      exact one_ne_zero this
    have hb0 : b ≠ 0 := fun h => by
      rw [h, mul_zero] at hab
      have := congr_arg (fun z : Λ => z.1.coeff 1) hab
      rw [hp_coeff1, show (0 : Λ).1.coeff 1 = 0 from WittVector.zero_coeff p k 1] at this
      exact one_ne_zero this
    obtain ⟨u, m, hu, rfl⟩ := hfact a ha0
    obtain ⟨v, n, hv, rfl⟩ := hfact b hb0
    have heq : (p : Λ) = (u * v) * (p : Λ) ^ (m + n) := by
      calc (p : Λ) = u * (p : Λ) ^ m * (v * (p : Λ) ^ n) := hab
        _ = (u * v) * (p : Λ) ^ (m + n) := by rw [pow_add]; ring
    by_cases hmn0 : m + n = 0
    · rw [hmn0, pow_zero, mul_one] at heq
      exact absurd (heq ▸ hu.mul hv) hp_not_unit
    · by_cases hmn2 : 2 ≤ m + n
      · have h1 := congr_arg (fun z : Λ => z.1.coeff 1) heq
        rw [hp_coeff1] at h1
        have h0 : ((u * v) * (p : Λ) ^ (m + n)).1.coeff 1 = 0 :=
          WittVector.mul_pow_charP_coeff_zero (u * v).1 (by omega)
        rw [h0] at h1
        exact absurd h1 one_ne_zero
      · have hmn1 : m + n = 1 := by omega
        rcases (show m = 0 ∨ n = 0 by omega) with rfl | rfl
        · left; simpa using hu
        · right; simpa using hv
  have hdvr : IsDiscreteValuationRing Λ :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨(p : Λ), hp_irred, fun {x} hx => by
        obtain ⟨u, n, hu, rfl⟩ := hfact x hx
        exact ⟨n, hu.unit, by rw [mul_comm]; rfl⟩⟩
  have hchar0 : CharZero Λ := by
    refine ⟨fun a b hab => ?_⟩
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by omega)
    let d := b - a
    have hd_pos : 0 < d := by omega
    have hd0 : (d : Λ) = 0 := by
      have : ((a + d : ℕ) : Λ) = (b : Λ) := by congr 1; omega
      rw [Nat.cast_add, hab] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    -- Factor out largest power of `p` dividing `d`
    let r := padicValNat p d
    have hpr_dvd : p ^ r ∣ d := pow_padicValNat_dvd
    obtain ⟨m, hm⟩ := hpr_dvd
    have hm_ndvd : ¬ (p ∣ m) := by
      intro hpm
      have h1 : p ^ (r + 1) ∣ d := by
        obtain ⟨q, rfl⟩ := hpm
        exact ⟨q, by rw [hm, pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le hd_pos.ne').mp h1
      omega
    have hm0 : (m : Λ).1.coeff 0 ≠ 0 := by
      have hcast : (m : Λ).1.coeff 0 = (m : k) := by
        change WittVector.constantCoeff (m : WittVector p k) = (m : k)
        exact map_natCast _ m
      rw [hcast]
      intro hz
      exact hm_ndvd ((CharP.cast_eq_zero_iff k p m).mp hz)
    have hd_eq : (d : Λ) = (m : Λ) * (p : Λ) ^ r := by
      rw [hm, Nat.cast_mul, Nat.cast_pow, mul_comm]
    rw [hd_eq] at hd0
    have hcoeff : ((m : Λ) * (p : Λ) ^ r).1.coeff r = ((m : Λ).1.coeff 0) ^ (p ^ r) := by
      simpa using WittVector.mul_pow_charP_coeff_succ (m : Λ).1 (m := 0) (n := r)
    rw [hd0, show (0 : Λ).1.coeff r = 0 from WittVector.zero_coeff p k r] at hcoeff
    exact hm0 (eq_zero_of_pow_eq_zero hcoeff.symm)
  have hcard : Cardinal.mk k ^ Cardinal.aleph0 ≤ Cardinal.mk Λ := by
    let sec : k → Λ := fun a => Classical.choose (cohenRing_surj_k hB_indep hB_span a)
    have hsec : ∀ a : k, (sec a).1.coeff 0 = a := fun a =>
      Classical.choose_spec (cohenRing_surj_k hB_indep hB_span a)
    let psum : (ℕ → k) → ℕ → Λ := fun c n =>
      ∑ j ∈ Finset.range (n + 1), sec (c j) * (p : Λ) ^ j
    have hpsum_compat : ∀ (c : ℕ → k) (m n : ℕ), m ≤ n →
        WittVector.truncate (m + 1) (psum c n).1 = WittVector.truncate (m + 1) (psum c m).1 := by
      intro c m n hmn
      induction hmn with
      | refl => rfl
      | @step n hmn ih =>
        have hmn' : m ≤ n := hmn
        have hstep : psum c (n + 1) = psum c n + sec (c (n + 1)) * (p : Λ) ^ (n + 1) := by
          simp only [psum, Finset.sum_range_succ]
        have hzero : WittVector.truncate (m + 1) (sec (c (n + 1)) * (p : Λ) ^ (n + 1)).1 = 0 := by
          rw [← map_zero (WittVector.truncate (m + 1)), truncate_eq_iff_coeff]
          intro j hj
          rw [WittVector.zero_coeff]
          exact WittVector.mul_pow_charP_coeff_zero (sec (c (n + 1))).1 (by omega)
        calc WittVector.truncate (m + 1) (psum c (n + 1)).1
            = WittVector.truncate (m + 1) (psum c n).1 +
              WittVector.truncate (m + 1) (sec (c (n + 1)) * (p : Λ) ^ (n + 1)).1 := by
              rw [hstep]; exact map_add _ _ _
          _ = WittVector.truncate (m + 1) (psum c m).1 := by rw [hzero, add_zero, ih]
    let emb : (ℕ → k) → Λ := fun c =>
      ⟨WittVector.mk p (fun j => (psum c j).1.coeff j), by
        rw [mem_cohenRing_iff]
        intro n
        obtain ⟨s, hs, htr⟩ := mem_cohenRing_iff.mp (psum c n).2 n
        refine ⟨s, hs, ?_⟩
        have h1 : WittVector.truncate (n + 1) (WittVector.mk p (fun j => (psum c j).1.coeff j)) =
            WittVector.truncate (n + 1) (psum c n).1 := by
          rw [truncate_eq_iff_coeff]
          intro j hj
          exact (truncate_eq_iff_coeff.mp
            (hpsum_compat c j n (by omega)) j (Nat.lt_succ_self j)).symm
        exact h1.trans htr⟩
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ heq
      by_contra hne
      have hex : ∃ j : ℕ, c₁ j ≠ c₂ j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let n := Nat.find hex
      have hmin : ∀ j < n, c₁ j = c₂ j := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hn_ne : c₁ n ≠ c₂ n := Nat.find_spec hex
      have htr1 : WittVector.truncate (n + 1) (emb c₁).1 =
          WittVector.truncate (n + 1) (psum c₁ n).1 := by
        rw [truncate_eq_iff_coeff]
        intro j hj
        exact (truncate_eq_iff_coeff.mp
          (hpsum_compat c₁ j n (by omega)) j (Nat.lt_succ_self j)).symm
      have htr2 : WittVector.truncate (n + 1) (emb c₂).1 =
          WittVector.truncate (n + 1) (psum c₂ n).1 := by
        rw [truncate_eq_iff_coeff]
        intro j hj
        exact (truncate_eq_iff_coeff.mp
          (hpsum_compat c₂ j n (by omega)) j (Nat.lt_succ_self j)).symm
      have hdiff_tr : WittVector.truncate (n + 1) (psum c₁ n - psum c₂ n).1 = 0 := by
        change WittVector.truncate (n + 1) ((psum c₁ n).1 - (psum c₂ n).1) = 0
        rw [map_sub, ← htr1, ← htr2, heq, sub_self]
      have hdiff_eq : psum c₁ n - psum c₂ n = (sec (c₁ n) - sec (c₂ n)) * (p : Λ) ^ n := by
        simp only [psum, Finset.sum_range_succ]
        have hpre : (∑ j ∈ Finset.range n, sec (c₁ j) * (p : Λ) ^ j) =
            ∑ j ∈ Finset.range n, sec (c₂ j) * (p : Λ) ^ j :=
          Finset.sum_congr rfl fun j hj => by rw [hmin j (Finset.mem_range.mp hj)]
        rw [hpre]; ring
      have hcoeff_n : (psum c₁ n - psum c₂ n).1.coeff n = 0 := by
        have := truncate_eq_iff_coeff.mp (hdiff_tr.trans (map_zero _).symm) n (Nat.lt_succ_self n)
        rwa [WittVector.zero_coeff] at this
      rw [hdiff_eq] at hcoeff_n
      have hcalc : ((sec (c₁ n) - sec (c₂ n)) * (p : Λ) ^ n).1.coeff n =
          (c₁ n - c₂ n) ^ (p ^ n) := by
        change ((sec (c₁ n) - sec (c₂ n)).1 * (p : WittVector p k) ^ n).coeff n = _
        have h1 := WittVector.mul_pow_charP_coeff_succ (sec (c₁ n) - sec (c₂ n)).1 (m := 0) (n := n)
        simp only [zero_add] at h1
        have h2 : (sec (c₁ n) - sec (c₂ n)).1.coeff 0 = c₁ n - c₂ n := by
          change WittVector.constantCoeff ((sec (c₁ n)).1 - (sec (c₂ n)).1) = _
          rw [map_sub]; exact congr_arg₂ (· - ·) (hsec _) (hsec _)
        rw [h1, h2]
      rw [hcalc] at hcoeff_n
      exact hn_ne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcoeff_n))
    calc Cardinal.mk k ^ Cardinal.aleph0
        = Cardinal.mk (ℕ → k) := by simp
      _ ≤ Cardinal.mk Λ := Cardinal.mk_le_of_injective hemb_inj
  exact ⟨hdom, hdvr, hchar0, hp_irred, hunit_iff, hcard⟩

/-! ## Section 3B.3: Lifting `φ : Λ →+* A` to Any Local Artinian Ring `(A, m)` -/

lemma pow_prime_pow_sub_mem {A : Type u} [CommRing A] {m : Ideal A} {p : ℕ}
    (hp : Nat.Prime p) (hp_mem : (p : A) ∈ m) :
    ∀ (r : ℕ) {x y : A}, x - y ∈ m → x ^ (p ^ r) - y ^ (p ^ r) ∈ m ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro x y hxy
    simpa using hxy
  | succ r ih =>
    intro x y hxy
    let u := x ^ (p ^ r)
    let v := y ^ (p ^ r)
    let d := u - v
    have hd : d ∈ m ^ (r + 1) := ih hxy
    have hu : u = v + d := by simp only [d]; ring
    have hpow : x ^ (p ^ (r + 1)) - y ^ (p ^ (r + 1)) = (v + d) ^ p - v ^ p := by
      rw [← hu]; simp only [u, v, pow_succ, pow_mul]
    have hgoal : (v + d) ^ p - v ^ p =
        d ^ p + ∑ k ∈ Finset.range (p - 1),
          v ^ (k + 1) * d ^ (p - (k + 1)) * (p.choose (k + 1) : A) := by
      let F : ℕ → A := fun i => v ^ i * d ^ (p - i) * (p.choose i : A)
      have h1 : (v + d) ^ p = (∑ i ∈ Finset.range p, F i) + v ^ p := by
        rw [add_pow, Finset.sum_range_succ]
        simp only [F, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      have h2 : (∑ i ∈ Finset.range p, F i) =
          (∑ k ∈ Finset.range (p - 1), F (k + 1)) + F 0 := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.pos]
        exact Finset.sum_range_succ' F (p - 1)
      rw [h1, h2]
      have hF0 : F 0 = d ^ p := by
        simp [F]
      rw [hF0]
      simp only [F]
      ring
    rw [hpow, hgoal]
    have hdp : d ^ p ∈ m ^ (r + 2) := by
      have h1 : d ^ p ∈ (m ^ (r + 1)) ^ p := Ideal.pow_mem_pow hd p
      rw [← pow_mul] at h1
      have hle : r + 2 ≤ (r + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        calc r + 2 ≤ (r + 1) * 2 := by omega
          _ ≤ (r + 1) * p := Nat.mul_le_mul_left _ hp2
      exact Ideal.pow_le_pow_right hle h1
    have hmid : ∀ i ∈ Finset.range (p - 1),
        v ^ (i + 1) * d ^ (p - (i + 1)) * (p.choose (i + 1) : A) ∈ m ^ (r + 2) := by
      intro i hi
      have hilt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hpdvd : p ∣ p.choose (i + 1) := hp.dvd_choose_self (Nat.succ_ne_zero i) hilt
      obtain ⟨c, hc⟩ := hpdvd
      have hch_mem : (p.choose (i + 1) : A) ∈ m := by
        rw [hc, Nat.cast_mul]; exact m.mul_mem_right _ hp_mem
      have hdi_mem : d ^ (p - (i + 1)) ∈ m ^ (r + 1) := by
        have hpos : 1 ≤ p - (i + 1) := by omega
        have h1 : d ^ (p - (i + 1)) ∈ (m ^ (r + 1)) ^ (p - (i + 1)) :=
          Ideal.pow_mem_pow hd _
        rw [← pow_mul] at h1
        exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right _ (by omega)) h1
      have hprod : d ^ (p - (i + 1)) * (p.choose (i + 1) : A) ∈ m ^ (r + 2) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hdi_mem hch_mem
      rw [mul_assoc]
      exact (m ^ (r + 2)).mul_mem_left _ hprod
    exact (m ^ (r + 2)).add_mem hdp ((m ^ (r + 2)).sum_mem hmid)

lemma witt_V_repr {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    (j : ℕ) (y : WittVector p k) (hy : ∀ i < j, y.coeff i = 0) :
    ∃ u : WittVector p k, y = WittVector.verschiebung^[j] u ∧ u.coeff 0 = y.coeff j := by
  let u : WittVector p k := WittVector.mk p (fun i => y.coeff (i + j))
  refine ⟨u, ?_, by simp [u]⟩
  ext i
  by_cases hi : i < j
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero u hi, hy i hi]
  · have heq : (i - j) + j = i := Nat.sub_add_cancel (by omega)
    rw [← heq, WittVector.iterate_verschiebung_coeff]
    rfl

lemma witt_van_add {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    {j : ℕ} {u v : WittVector p k}
    (hu : ∀ i < j, u.coeff i = 0) (hv : ∀ i < j, v.coeff i = 0) :
    (∀ i < j, (u + v).coeff i = 0) ∧ (u + v).coeff j = u.coeff j + v.coeff j := by
  obtain ⟨u', rfl, hu'⟩ := witt_V_repr j u hu
  obtain ⟨v', rfl, hv'⟩ := witt_V_repr j v hv
  rw [← iterate_verschiebung_map_add]
  refine ⟨fun i hi => WittVector.iterate_verschiebung_coeff_eq_zero _ hi, ?_⟩
  have h0 := WittVector.iterate_verschiebung_coeff (u' + v') j 0
  rw [zero_add, WittVector.add_coeff_zero, hu', hv'] at h0
  exact h0

lemma witt_van_sub {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    {j : ℕ} {u v : WittVector p k}
    (hu : ∀ i < j, u.coeff i = 0) (hv : ∀ i < j, v.coeff i = 0) :
    (∀ i < j, (u - v).coeff i = 0) ∧ (u - v).coeff j = u.coeff j - v.coeff j := by
  have hsub : ∀ i < j, (u - v).coeff i = 0 :=
    WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mp fun i hi => (hu i hi).trans (hv i hi).symm
  refine ⟨hsub, ?_⟩
  have hadd := (witt_van_add hsub hv).2
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

lemma witt_van_sum {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {ι : Type u}
    (j : ℕ) (S : Finset ι) (f : ι → WittVector p k)
    (hf : ∀ x ∈ S, ∀ i < j, (f x).coeff i = 0) :
    (∀ i < j, (∑ x ∈ S, f x).coeff i = 0) ∧
    (∑ x ∈ S, f x).coeff j = ∑ x ∈ S, (f x).coeff j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    obtain ⟨h1, h2⟩ := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    obtain ⟨ha, hb⟩ := witt_van_add (hf x (Finset.mem_insert_self x S)) h1
    exact ⟨ha, hb.trans (congr_arg _ h2)⟩

/-- Every local Artinian ring `(A, m)` whose residue field `k = A ⧸ m` has char `p` admits a
ring homomorphism `φ : cohenRing p k B →+* A` lifting `x ↦ x.1.coeff 0`. -/
lemma exists_cohenRing_lift (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (p : ℕ) [hp : Fact p.Prime] [CharP (A ⧸ IsLocalRing.maximalIdeal A) p]
    (B : Set (A ⧸ IsLocalRing.maximalIdeal A))
    (hB_indep : IsPIndep p (A ⧸ IsLocalRing.maximalIdeal A) B) :
    ∃ φ : cohenRing p (A ⧸ IsLocalRing.maximalIdeal A) B →+* A,
      ∀ x, Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (φ x) = x.1.coeff 0 := by
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let : Field k := Ideal.Quotient.field m
  let mk : A →+* k := Ideal.Quotient.mk m
  have hp_mem : (p : A) ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  -- Pick `e : ℕ` with `m ^ (e + 1) = ⊥`
  have hm_nilp : ∃ e : ℕ, m ^ (e + 1) = ⊥ := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hjac : m = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    refine ⟨N, ?_⟩
    rw [pow_succ, hjac, hN, ← Ideal.zero_eq_bot, zero_mul]
  obtain ⟨e, he⟩ := hm_nilp
  -- Well-defined ghost map `wA : WittVector p k →+* A` from `ghostComponent e`
  have hw_eq : ∀ x y : WittVector p A,
      (∀ i ≤ e, mk (x.coeff i) = mk (y.coeff i)) →
      WittVector.ghostComponent (p := p) e x = WittVector.ghostComponent (p := p) e y := by
    intro x y hxy
    simp only [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow,
      map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiff : x.coeff i - y.coeff i ∈ m :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy i hile, sub_self])
    have hpow : x.coeff i ^ (p ^ (e - i)) - y.coeff i ^ (p ^ (e - i)) ∈ m ^ (e - i + 1) :=
      pow_prime_pow_sub_mem hp.out hp_mem (e - i) hdiff
    have hpi : (p : A) ^ i ∈ m ^ i := Ideal.pow_mem_pow hp_mem i
    have hmul : (p : A) ^ i * (x.coeff i ^ (p ^ (e - i)) - y.coeff i ^ (p ^ (e - i))) ∈
        m ^ (e + 1) := by
      have hidx : i + (e - i + 1) = e + 1 := by omega
      rw [← hidx, pow_add]
      exact Ideal.mul_mem_mul hpi hpow
    rw [he, Ideal.mem_bot] at hmul
    rw [mul_sub, sub_eq_zero] at hmul
    simpa only [eq_intCast, Int.cast_natCast] using hmul
  let secA : k → A := fun a => Classical.choose (Ideal.Quotient.mk_surjective a)
  have hsecA : ∀ a : k, mk (secA a) = a := fun a =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective a)
  let liftW : WittVector p k → WittVector p A := fun x =>
    WittVector.mk p (fun i => secA (x.coeff i))
  have hliftW_map : ∀ x : WittVector p k, WittVector.map mk (liftW x) = x := fun x => by
    ext i
    rw [WittVector.map_coeff]
    exact hsecA (x.coeff i)
  let wA : WittVector p k →+* A := {
    toFun := fun x => WittVector.ghostComponent (p := p) e (liftW x)
    map_one' := by
      have h1 : ∀ i ≤ e, mk ((liftW 1).coeff i) = mk ((1 : WittVector p A).coeff i) := fun i _ => by
        rw [← WittVector.map_coeff, ← WittVector.map_coeff, hliftW_map, map_one]
      rw [hw_eq _ _ h1, map_one]
    map_mul' := fun x y => by
      have h1 : ∀ i ≤ e, mk ((liftW (x * y)).coeff i) =
          mk ((liftW x * liftW y).coeff i) := fun i _ => by
        rw [← WittVector.map_coeff, ← WittVector.map_coeff, hliftW_map, map_mul, hliftW_map,
          hliftW_map]
      rw [hw_eq _ _ h1, map_mul]
    map_zero' := by
      have h1 : ∀ i ≤ e, mk ((liftW 0).coeff i) = mk ((0 : WittVector p A).coeff i) := fun i _ => by
        rw [← WittVector.map_coeff, ← WittVector.map_coeff, hliftW_map, map_zero]
      rw [hw_eq _ _ h1, map_zero]
    map_add' := fun x y => by
      have h1 : ∀ i ≤ e, mk ((liftW (x + y)).coeff i) =
          mk ((liftW x + liftW y).coeff i) := fun i _ => by
        rw [← WittVector.map_coeff, ← WittVector.map_coeff, hliftW_map, map_add, hliftW_map,
          hliftW_map]
      rw [hw_eq _ _ h1, map_add]
  }
  have hwA_mk : ∀ x : WittVector p k, mk (wA x) = (x.coeff 0) ^ (p ^ e) := by
    intro x
    change mk (WittVector.ghostComponent (p := p) e (liftW x)) = _
    simp only [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow,
      map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.sub_zero, one_mul]
      have h0 : mk ((liftW x).coeff 0) = x.coeff 0 := hsecA (x.coeff 0)
      rw [h0]
    · intro i _ hi0
      have hpi0 : mk (algebraMap ℤ A (p : ℤ)) ^ i = 0 := by
        rw [eq_intCast, Int.cast_natCast, map_natCast, CharP.cast_eq_zero, zero_pow hi0]
      rw [hpi0, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ e)) h0
  have hwA_zero_of_trunc : ∀ x : WittVector p k, (∀ i ≤ e, x.coeff i = 0) → wA x = 0 := by
    intro x hx
    have h1 : ∀ i ≤ e, mk ((liftW x).coeff i) = mk ((0 : WittVector p A).coeff i) := fun i hi => by
      rw [← WittVector.map_coeff, hliftW_map, hx i hi, WittVector.zero_coeff, map_zero]
    change WittVector.ghostComponent (p := p) e (liftW x) = 0
    rw [hw_eq _ _ h1, map_zero]
  have hwA_V_teich : ∀ (j : ℕ), j ≤ e → ∀ a : k,
      wA (WittVector.verschiebung^[j] (WittVector.teichmuller p a)) =
        (p : A) ^ j * (secA a) ^ (p ^ (e - j)) := by
    intro j hje a
    let y : WittVector p A := WittVector.verschiebung^[j] (WittVector.teichmuller p (secA a))
    have hy_map : WittVector.map mk y =
        WittVector.verschiebung^[j] (WittVector.teichmuller p a) := by
      have hcomm : ∀ n (z : WittVector p A),
          WittVector.map mk (WittVector.verschiebung^[n] z) =
            WittVector.verschiebung^[n] (WittVector.map mk z) := by
        intro n z
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            WittVector.map_verschiebung, ih]
      rw [hcomm, WittVector.map_teichmuller, hsecA]
    have h1 : ∀ i ≤ e,
        mk ((liftW (WittVector.verschiebung^[j] (WittVector.teichmuller p a))).coeff i) =
          mk (y.coeff i) := fun i _ => by
      rw [← WittVector.map_coeff, ← WittVector.map_coeff, hliftW_map, hy_map]
    change WittVector.ghostComponent (p := p) e _ = _
    rw [hw_eq _ _ h1]
    -- Compute `ghostComponent e (verschiebung^[j] (teichmuller p (secA a)))`
    have hghost : ∀ n m (z : WittVector p A),
        WittVector.ghostComponent (p := p) (m + n) (WittVector.verschiebung^[n] z) =
          (p : A) ^ n * WittVector.ghostComponent (p := p) m z := by
      intro n
      induction n with
      | zero => intro m z; simp
      | succ n ih =>
        intro m z
        rw [Function.iterate_succ_apply', ← Nat.add_assoc,
          WittVector.ghostComponent_verschiebung, ih, pow_succ]
        ring
    have heq_e : (e - j) + j = e := Nat.sub_add_cancel hje
    conv_lhs => rw [← heq_e]
    rw [hghost j (e - j), WittVector.ghostComponent_teichmuller]
  -- Define `g` and `h` on `MvPolynomial B (WittVector p k)`
  let bLift : B → A := fun b => secA b.1
  let Fhom : WittVector p k →+* WittVector p k := {
    toFun := WittVector.frobenius^[e]
    map_one' := iterate_frobenius_map_one p e
    map_mul' := iterate_frobenius_map_mul p e
    map_zero' := iterate_frobenius_map_zero p e
    map_add' := iterate_frobenius_map_add p e
  }
  let g : MvPolynomial B (WittVector p k) →+* WittVector p k :=
    MvPolynomial.eval₂Hom Fhom (fun b : B => WittVector.teichmuller p b.1)
  let h : MvPolynomial B (WittVector p k) →+* A :=
    MvPolynomial.eval₂Hom wA bLift
  have hmk_h : ∀ P : MvPolynomial B (WittVector p k), mk (h P) = (g P).coeff 0 := by
    intro P
    have hcomp : mk.comp h = WittVector.constantCoeff.comp g := by
      apply MvPolynomial.ringHom_ext
      · intro y
        simp only [RingHom.comp_apply, h, g, MvPolynomial.eval₂Hom_C, Fhom, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, hwA_mk]
        exact (WittVector.iterate_frobenius_coeff y e 0).symm
      · intro b
        simp only [RingHom.comp_apply, h, g, MvPolynomial.eval₂Hom_X', bLift]
        rw [hsecA, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact RingHom.congr_fun hcomp P
  -- Elementary relations `R(a, σ, j)` annihilated by BOTH `g` and `h`
  let monX : (B →₀ ℕ) → MvPolynomial B (WittVector p k) := fun σ => MvPolynomial.monomial σ 1
  have hg_monX : ∀ σ : B →₀ ℕ, g (monX σ) = WittVector.teichmuller p (pMonom B σ) := fun σ => by
    simp only [g, monX, MvPolynomial.eval₂Hom_monomial, map_one, one_mul, pMonom,
      map_finsuppProd, map_pow]
  have hh_monX : ∀ σ : B →₀ ℕ, h (monX σ) = σ.prod (fun b n => (bLift b) ^ n) := fun σ => by
    simp only [h, monX, MvPolynomial.eval₂Hom_monomial, map_one, one_mul]
  have hmk_monX : ∀ σ : B →₀ ℕ, mk (h (monX σ)) = pMonom B σ := fun σ => by
    rw [hmk_h, hg_monX, WittVector.teichmuller_coeff_zero]
  let rel : k → (B →₀ ℕ) → ℕ → MvPolynomial B (WittVector p k) := fun a σ j =>
    MvPolynomial.C (WittVector.verschiebung^[j] (WittVector.teichmuller p a)) *
      monX (p ^ (e - j) • σ) -
    MvPolynomial.C (WittVector.verschiebung^[j] (WittVector.teichmuller p (a * pMonom B σ)))
  have hg_rel : ∀ (a : k) (σ : B →₀ ℕ) (j : ℕ), j ≤ e → g (rel a σ j) = 0 := by
    intro a σ j hje
    simp only [rel, map_sub, map_mul, g, MvPolynomial.eval₂Hom_C, Fhom, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [sub_eq_zero]
    have hmon : (MvPolynomial.eval₂Hom Fhom (fun b : B => WittVector.teichmuller p b.1))
        (monX (p ^ (e - j) • σ)) =
        WittVector.frobenius^[e - j] (WittVector.teichmuller p (pMonom B σ)) := by
      change g (monX (p ^ (e - j) • σ)) = _
      rw [hg_monX, pMonom_nsmul, map_pow, iterate_frobenius_teichmuller]
    rw [hmon]
    have hcomm := Function.Commute.iterate_iterate
      (WittVector.verschiebung_frobenius_comm (p := p) (R := k)) j e
    have hcomm_apply : ∀ z : WittVector p k,
        WittVector.frobenius^[e] (WittVector.verschiebung^[j] z) =
          WittVector.verschiebung^[j] (WittVector.frobenius^[e] z) := fun z =>
      (hcomm z).symm
    rw [hcomm_apply, hcomm_apply, WittVector.iterate_verschiebung_mul_left]
    congr 1
    have hcomp : WittVector.frobenius^[j] (WittVector.frobenius^[e - j]
        (WittVector.teichmuller p (pMonom B σ))) =
        WittVector.frobenius^[e] (WittVector.teichmuller p (pMonom B σ)) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hje]
    rw [hcomp, ← iterate_frobenius_map_mul, ← map_mul]
  have hh_rel : ∀ (a : k) (σ : B →₀ ℕ) (j : ℕ), j ≤ e → h (rel a σ j) = 0 := by
    intro a σ j hje
    simp only [rel]
    rw [map_sub, map_mul]
    simp only [h, MvPolynomial.eval₂Hom_C]
    rw [hwA_V_teich j hje a, hwA_V_teich j hje (a * pMonom B σ)]
    have hmon_pow : h (monX (p ^ (e - j) • σ)) = (h (monX σ)) ^ (p ^ (e - j)) := by
      rw [hh_monX, hh_monX]
      clear hg_rel hmk_h hmk_monX
      induction (p ^ (e - j)) with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, pow_succ, ← ih]
        exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
    change (p : A) ^ j * secA a ^ p ^ (e - j) * h (monX (p ^ (e - j) • σ)) -
      (p : A) ^ j * secA (a * pMonom B σ) ^ p ^ (e - j) = 0
    rw [hmon_pow, mul_assoc, ← mul_pow, ← mul_sub]
    have hdiff : secA a * h (monX σ) - secA (a * pMonom B σ) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hsecA, hmk_monX, hsecA, sub_self]
    have hpow := pow_prime_pow_sub_mem hp.out hp_mem (e - j) hdiff
    have hpi : (p : A) ^ j ∈ m ^ j := Ideal.pow_mem_pow hp_mem j
    have hmem : (p : A) ^ j *
        ((secA a * h (monX σ)) ^ p ^ (e - j) - secA (a * pMonom B σ) ^ p ^ (e - j)) ∈
        m ^ (e + 1) := by
      have hidx : j + (e - j + 1) = e + 1 := by omega
      rw [← hidx, pow_add]
      exact Ideal.mul_mem_mul hpi hpow
    rw [he, Ideal.mem_bot] at hmem
    exact hmem
  -- Main induction: for `j ≤ e + 1`, if `∀ i < j, (g P).coeff i = 0`, we can push all coeffs of `P`
  -- to vanish below `j` without changing `g P` or `h P`
  have hpush : ∀ j : ℕ, j ≤ e + 1 → ∀ P : MvPolynomial B (WittVector p k),
      (∀ i < j, (g P).coeff i = 0) →
      ∃ Q : MvPolynomial B (WittVector p k),
        g Q = g P ∧ h Q = h P ∧
          ∀ (τ : B →₀ ℕ) (i : ℕ), i < j → (MvPolynomial.coeff τ Q).coeff i = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ P _
      exact ⟨P, rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hjle P hP
      have hje : j ≤ e := by omega
      obtain ⟨Q, hQg, hQh, hQ_van⟩ := ih (by omega) P (fun i hi => hP i (by omega))
      -- Reduce exponents of `Q` modulo `p ^ (e - j)` at Witt index `j`
      let qExp : (B →₀ ℕ) → (B →₀ ℕ) := fun τ =>
        τ.mapRange (fun n => n / p ^ (e - j)) (Nat.zero_div _)
      let rExp : (B →₀ ℕ) → (B →₀ ℕ) := fun τ =>
        τ.mapRange (fun n => n % p ^ (e - j)) (Nat.zero_mod _)
      have hqr : ∀ τ : B →₀ ℕ, p ^ (e - j) • qExp τ + rExp τ = τ := fun τ => by
        ext b
        simp only [qExp, rExp, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.mapRange_apply]
        exact Nat.div_add_mod (τ b) (p ^ (e - j))
      have hr_lt : ∀ (τ : B →₀ ℕ) (b : B), rExp τ b < p ^ (e - j) := fun τ b => by
        simp only [rExp, Finsupp.mapRange_apply]
        exact Nat.mod_lt _ (pow_pos hp.out.pos (e - j))
      let corr : MvPolynomial B (WittVector p k) :=
        ∑ τ ∈ Q.support, rel ((MvPolynomial.coeff τ Q).coeff j) (qExp τ) j * monX (rExp τ)
      let Q₁ : MvPolynomial B (WittVector p k) := Q - corr
      have hQ₁g : g Q₁ = g P := by
        rw [← hQg]
        simp only [Q₁, corr, map_sub, map_sum, map_mul]
        rw [Finset.sum_eq_zero (fun τ _ => by rw [hg_rel _ _ j hje, zero_mul]), sub_zero]
      have hQ₁h : h Q₁ = h P := by
        rw [← hQh]
        simp only [Q₁, corr, map_sub, map_sum, map_mul]
        rw [Finset.sum_eq_zero (fun τ _ => by rw [hh_rel _ _ j hje, zero_mul]), sub_zero]
      -- Compute `MvPolynomial.coeff ν corr` and verify `(coeff ν Q₁).coeff i = 0` for `i < j`
      -- and `(coeff ν Q₁).coeff j = 0` whenever `¬ (∀ b, ν b < p ^ (e - j))`
      have hrel_coeff : ∀ (a : k) (τ : B →₀ ℕ) (ν : B →₀ ℕ),
          MvPolynomial.coeff ν (rel a (qExp τ) j * monX (rExp τ)) =
            (if τ = ν then WittVector.verschiebung^[j] (WittVector.teichmuller p a) else 0) -
            (if rExp τ = ν then
              WittVector.verschiebung^[j] (WittVector.teichmuller p (a * pMonom B (qExp τ)))
              else 0) := by
        intro a τ ν
        simp only [rel, sub_mul, MvPolynomial.coeff_sub, monX, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul, hqr τ, MvPolynomial.coeff_monomial]
      have hterm_van : ∀ (τ ν : B →₀ ℕ) (i : ℕ), i < j →
          (MvPolynomial.coeff ν
            (rel ((MvPolynomial.coeff τ Q).coeff j) (qExp τ) j * monX (rExp τ))).coeff i = 0 := by
        intro τ ν i hi
        rw [hrel_coeff]
        refine (witt_van_sub ?_ ?_).1 i hi
        · split_ifs
          · exact fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl
          · simp
        · split_ifs
          · exact fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl
          · simp
      have hcorr_van : ∀ (ν : B →₀ ℕ) (i : ℕ), i < j →
          (MvPolynomial.coeff ν corr).coeff i = 0 := by
        intro ν i hi
        simp only [corr, MvPolynomial.coeff_sum]
        exact (witt_van_sum j Q.support _ fun τ _ l hl => hterm_van τ ν l hl).1 i hi
      have hQ₁_van : ∀ (ν : B →₀ ℕ) (i : ℕ), i < j →
          (MvPolynomial.coeff ν Q₁).coeff i = 0 := fun ν i hi => by
        simp only [Q₁, MvPolynomial.coeff_sub]
        exact (witt_van_sub (hQ_van ν) (hcorr_van ν)).1 i hi
      have hQ₁_outside : ∀ ν : B →₀ ℕ, ¬ (∀ b : B, ν b < p ^ (e - j)) →
          (MvPolynomial.coeff ν Q₁).coeff j = 0 := by
        intro ν hnot
        simp only [Q₁, MvPolynomial.coeff_sub]
        rw [(witt_van_sub (hQ_van ν) (hcorr_van ν)).2]
        simp only [corr, MvPolynomial.coeff_sum]
        rw [(witt_van_sum j Q.support _ fun τ _ l hl => hterm_van τ ν l hl).2]
        have hsum_corr :
            (∑ τ ∈ Q.support,
              (MvPolynomial.coeff ν
                (rel ((MvPolynomial.coeff τ Q).coeff j) (qExp τ) j * monX (rExp τ))).coeff j) =
            (MvPolynomial.coeff ν Q).coeff j := by
          have hterm_j : ∀ τ ∈ Q.support,
              (MvPolynomial.coeff ν
                (rel ((MvPolynomial.coeff τ Q).coeff j) (qExp τ) j * monX (rExp τ))).coeff j =
              if τ = ν then (MvPolynomial.coeff τ Q).coeff j else 0 := by
            intro τ _
            rw [hrel_coeff]
            have hrne : rExp τ ≠ ν := fun h => hnot (h ▸ hr_lt τ)
            rw [if_neg hrne, sub_zero]
            split_ifs
            · have := WittVector.iterate_verschiebung_coeff
                (WittVector.teichmuller p ((MvPolynomial.coeff τ Q).coeff j)) j 0
              simpa [WittVector.teichmuller_coeff_zero] using this
            · simp
          rw [Finset.sum_congr rfl hterm_j]
          by_cases hνQ : ν ∈ Q.support
          · rw [Finset.sum_eq_single ν]
            · simp
            · intro τ _ hne; exact if_neg hne
            · intro h; exact absurd hνQ h
          · rw [Finset.sum_eq_zero]
            · rw [MvPolynomial.notMem_support_iff.mp hνQ, WittVector.zero_coeff]
            · intro τ hτ; exact if_neg (fun heq : τ = ν => hνQ (heq ▸ hτ))
        rw [hsum_corr, sub_self]
      -- Compute `(g Q₁).coeff j = 0` and apply `pBasis_indep_pow (e - j)`
      have hgQ₁_j : (g Q₁).coeff j = 0 := by
        rw [hQ₁g]; exact hP j (Nat.lt_succ_self j)
      let uQ : (B →₀ ℕ) → WittVector p k := fun ν =>
        Classical.choose (witt_V_repr j (MvPolynomial.coeff ν Q₁) (hQ₁_van ν))
      have huQ_eq : ∀ ν, MvPolynomial.coeff ν Q₁ = WittVector.verschiebung^[j] (uQ ν) := fun ν =>
        (Classical.choose_spec (witt_V_repr j (MvPolynomial.coeff ν Q₁) (hQ₁_van ν))).1
      have huQ_c0 : ∀ ν, (uQ ν).coeff 0 = (MvPolynomial.coeff ν Q₁).coeff j := fun ν =>
        (Classical.choose_spec (witt_V_repr j (MvPolynomial.coeff ν Q₁) (hQ₁_van ν))).2
      have hgQ₁_formula :
          g Q₁ = WittVector.verschiebung^[j] (∑ ν ∈ Q₁.support,
            WittVector.frobenius^[e] (uQ ν) *
              WittVector.frobenius^[j] (WittVector.teichmuller p (pMonom B ν))) := by
        rw [iterate_verschiebung_map_sum]
        conv_lhs => rw [MvPolynomial.as_sum Q₁]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hmon : g (MvPolynomial.monomial ν (MvPolynomial.coeff ν Q₁)) =
            WittVector.frobenius^[e] (MvPolynomial.coeff ν Q₁) *
              WittVector.teichmuller p (pMonom B ν) := by
          simp only [g, MvPolynomial.eval₂Hom_monomial, Fhom, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, pMonom, map_finsuppProd, map_pow]
        rw [hmon, huQ_eq ν]
        have hcomm := Function.Commute.iterate_iterate
          (WittVector.verschiebung_frobenius_comm (p := p) (R := k)) j e
        rw [(hcomm (uQ ν)).symm, WittVector.iterate_verschiebung_mul_left]
      have hcoeff_j_eq :
          (g Q₁).coeff j =
          (∑ ν ∈ Q₁.support,
            ((MvPolynomial.coeff ν Q₁).coeff j) ^ (p ^ (e - j)) * pMonom B ν) ^ (p ^ j) := by
        rw [hgQ₁_formula]
        have h0 := WittVector.iterate_verschiebung_coeff (∑ ν ∈ Q₁.support,
          WittVector.frobenius^[e] (uQ ν) *
            WittVector.frobenius^[j] (WittVector.teichmuller p (pMonom B ν))) j 0
        rw [zero_add] at h0
        rw [h0, sum_pow_char_pow]
        change WittVector.constantCoeff _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_mul]
        change (WittVector.frobenius^[e] (uQ ν)).coeff 0 *
          (WittVector.frobenius^[j] (WittVector.teichmuller p (pMonom B ν))).coeff 0 = _
        rw [WittVector.iterate_frobenius_coeff, WittVector.iterate_frobenius_coeff,
          WittVector.teichmuller_coeff_zero, huQ_c0 ν, mul_pow, ← pow_mul, ← pow_add,
          Nat.sub_add_cancel hje]
      rw [hcoeff_j_eq] at hgQ₁_j
      have hinner0 : (∑ ν ∈ Q₁.support,
          ((MvPolynomial.coeff ν Q₁).coeff j) ^ (p ^ (e - j)) * pMonom B ν) = 0 :=
        eq_zero_of_pow_eq_zero hgQ₁_j
      let cJ : (B →₀ ℕ) →₀ k :=
        (AddMonoidAlgebra.coeff Q₁).mapRange (fun y => y.coeff j) (WittVector.zero_coeff p k j)
      have hcJ_apply : ∀ ν : B →₀ ℕ, cJ ν = (MvPolynomial.coeff ν Q₁).coeff j := fun ν => rfl
      have hcJ_lt : ∀ ν ∈ cJ.support, ∀ b : B, ν b < p ^ (e - j) := by
        intro ν hν
        by_contra hnot
        have h0 := hQ₁_outside ν hnot
        have hne : cJ ν ≠ 0 := Finsupp.mem_support_iff.mp hν
        exact hne ((hcJ_apply ν).trans h0)
      have hcJ_sum : (∑ ν ∈ cJ.support, cJ ν ^ (p ^ (e - j)) * pMonom B ν) = 0 := by
        have hsub : cJ.support ⊆ Q₁.support := by
          intro ν hν
          exact MvPolynomial.mem_support_iff.mpr fun h0 =>
            (Finsupp.mem_support_iff.mp hν)
              ((hcJ_apply ν).trans (by rw [h0, WittVector.zero_coeff]))
        rw [← hinner0]
        refine (Finset.sum_subset hsub fun ν _ hν => ?_).trans
          (Finset.sum_congr rfl fun ν _ => by rw [hcJ_apply ν])
        have h0 : cJ ν = 0 := Finsupp.notMem_support_iff.mp hν
        rw [h0, zero_pow (pow_pos hp.out.pos (e - j)).ne', zero_mul]
      have hcJ0 : cJ = 0 := pBasis_indep_pow p B hB_indep (e - j) cJ hcJ_lt hcJ_sum
      refine ⟨Q₁, hQ₁g, hQ₁h, fun τ i hi => ?_⟩
      by_cases hij : i < j
      · exact hQ₁_van τ i hij
      · have hieq : i = j := by omega
        subst hieq
        exact (hcJ_apply τ).symm.trans (Finsupp.ext_iff.mp hcJ0 τ)
  -- Conclude `truncate (e + 1) (g P) = 0 → h P = 0`
  have hker : ∀ P : MvPolynomial B (WittVector p k),
      WittVector.truncate (e + 1) (g P) = 0 → h P = 0 := by
    intro P hP
    obtain ⟨Q, _, hQh, hQ_van⟩ := hpush (e + 1) le_rfl P (fun i hi => by
      have := truncate_eq_iff_coeff.mp (hP.trans (map_zero _).symm) i hi
      rwa [WittVector.zero_coeff] at this)
    rw [← hQh, MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp only [h, MvPolynomial.eval₂Hom_monomial]
    rw [hwA_zero_of_trunc (MvPolynomial.coeff τ Q) (fun i hi => hQ_van τ i (by omega)), zero_mul]
  -- Show `cohenS0 p k B e ≤ g.range`
  have hS0_sub : cohenS0 p k B e ≤ g.range := by
    rw [cohenS0, Subring.closure_le]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨MvPolynomial.C y, by simp [g, Fhom]⟩
    · exact ⟨MvPolynomial.X b, by simp [g]⟩
  -- Define `φ : cohenRing p k B →+* A`
  have hpre : ∀ x : cohenRing p k B, ∃ P : MvPolynomial B (WittVector p k),
      WittVector.truncate (e + 1) (g P) = WittVector.truncate (e + 1) x.1 := fun x => by
    obtain ⟨s, hs, htr⟩ := mem_cohenRing_iff.mp x.2 e
    obtain ⟨P, rfl⟩ := hS0_sub hs
    exact ⟨P, htr.symm⟩
  have hwd : ∀ P₁ P₂ : MvPolynomial B (WittVector p k),
      WittVector.truncate (e + 1) (g P₁) = WittVector.truncate (e + 1) (g P₂) →
      h P₁ = h P₂ := fun P₁ P₂ heq => by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hker
    rw [map_sub, map_sub, heq, sub_self]
  let φ : cohenRing p k B →+* A := {
    toFun := fun x => h (Classical.choose (hpre x))
    map_one' := by
      have h1 := hwd (Classical.choose (hpre 1)) 1
        ((Classical.choose_spec (hpre 1)).trans (by simp))
      simpa using h1
    map_mul' := fun x y => by
      have hxy := hwd (Classical.choose (hpre (x * y)))
        (Classical.choose (hpre x) * Classical.choose (hpre y))
        ((Classical.choose_spec (hpre (x * y))).trans (by
          change WittVector.truncate (e + 1) (x.1 * y.1) = _
          rw [map_mul, map_mul, map_mul, Classical.choose_spec (hpre x),
            Classical.choose_spec (hpre y)]))
      simpa [map_mul] using hxy
    map_zero' := by
      have h0 := hwd (Classical.choose (hpre 0)) 0
        ((Classical.choose_spec (hpre 0)).trans (by simp))
      simpa using h0
    map_add' := fun x y => by
      have hxy := hwd (Classical.choose (hpre (x + y)))
        (Classical.choose (hpre x) + Classical.choose (hpre y))
        ((Classical.choose_spec (hpre (x + y))).trans (by
          change WittVector.truncate (e + 1) (x.1 + y.1) = _
          rw [map_add, map_add, map_add, Classical.choose_spec (hpre x),
            Classical.choose_spec (hpre y)]))
      simpa [map_add] using hxy
  }
  refine ⟨φ, fun x => ?_⟩
  change mk (h (Classical.choose (hpre x))) = x.1.coeff 0
  rw [hmk_h]
  exact truncate_eq_iff_coeff.mp (Classical.choose_spec (hpre x)) 0 (Nat.zero_lt_succ e)

/-! ## Section 3B.4: Hungerford Eisenstein DVR `AdjoinRoot f` & Full Char-`p` Lift -/

/-- Adjoining a root of a monic Eisenstein polynomial over a DVR `Λ` (with uniformizer `p₀` and
residue map `q : Λ →+* k` satisfying `q x ≠ 0 ↔ IsUnit x` and `q p₀ = 0`) yields a char-0 DVR
`V = AdjoinRoot f` with `#Λ ≤ #V`. -/
lemma eisenstein_adjoinRoot_isDVR {Λ k : Type u} [CommRing Λ] [IsDomain Λ]
    [IsDiscreteValuationRing Λ] [CharZero Λ] [Field k]
    (p₀ : Λ) (hp₀ : Irreducible p₀) (q : Λ →+* k)
    (hq_unit : ∀ a : Λ, IsUnit a ↔ q a ≠ 0) (hq_p₀ : q p₀ = 0)
    (hfact_Λ : ∀ a : Λ, a ≠ 0 → ∃ (u : Λ) (n : ℕ), IsUnit u ∧ a = u * p₀ ^ n)
    (f : Polynomial Λ) (hf_mon : f.Monic) (hd_pos : 0 < f.natDegree)
    (hf_eis : ∀ j < f.natDegree, p₀ ∣ f.coeff j)
    (hf_c0 : ∃ u₀ : Λ, IsUnit u₀ ∧ f.coeff 0 = u₀ * p₀) :
    ∃ (_ : IsDomain (AdjoinRoot f)),
      IsDiscreteValuationRing (AdjoinRoot f) ∧
      CharZero (AdjoinRoot f) ∧
      Cardinal.mk Λ ≤ Cardinal.mk (AdjoinRoot f) := by
  let V := AdjoinRoot f
  let d := f.natDegree
  have hd_pos' : 0 < d := hd_pos
  let : NeZero d := ⟨hd_pos'.ne'⟩
  let ϖ : V := AdjoinRoot.root f
  let B : Module.Basis (Fin d) Λ V := AdjoinRoot.powerBasisAux' hf_mon
  have hB_apply : ∀ j : Fin d, B j = ϖ ^ j.1 := fun j => by
    change (AdjoinRoot.powerBasisAux' hf_mon).repr.symm (Finsupp.single j 1) = ϖ ^ j.1
    rw [AdjoinRoot.powerBasisAux'_repr_symm_apply, Finset.sum_eq_single j]
    · simp only [Finsupp.single_eq_same, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
        map_pow, AdjoinRoot.mk_X, ϖ]
    · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hϖ_pow_d : ϖ ^ d = - ∑ j : Fin d, AdjoinRoot.of f (f.coeff j.1) * ϖ ^ j.1 := by
    have hev : Polynomial.eval₂ (AdjoinRoot.of f) ϖ f = 0 := AdjoinRoot.eval₂_root f
    have hsum : Polynomial.eval₂ (AdjoinRoot.of f) ϖ f =
        ϖ ^ d + ∑ j : Fin d, AdjoinRoot.of f (f.coeff j.1) * ϖ ^ j.1 := by
      rw [Polynomial.eval₂_eq_sum_range' (AdjoinRoot.of f) (Nat.lt_succ_self f.natDegree) ϖ,
        Finset.sum_range_succ, hf_mon.coeff_natDegree, map_one, one_mul, add_comm,
        Finset.sum_fin_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dif_pos (Finset.mem_range.mp hj)]
    rw [hsum] at hev
    exact eq_neg_of_add_eq_zero_left hev
  have hof_mul : ∀ (a : Λ) (x : V), AdjoinRoot.of f a * x = a • x := fun a x =>
    (Algebra.smul_def a x).symm
  have hrepr_of_mul : ∀ (a : Λ) (x : V) (i : Fin d),
      B.repr (AdjoinRoot.of f a * x) i = a * B.repr x i := fun a x i => by
    rw [hof_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrepr_pow_lt : ∀ (n : ℕ) (hn : n < d) (i : Fin d),
      B.repr (ϖ ^ n) i = if i.1 = n then 1 else 0 := by
    intro n hn i
    have h1 : ϖ ^ n = B ⟨n, hn⟩ := (hB_apply ⟨n, hn⟩).symm
    rw [h1, B.repr_self]
    by_cases h : i = ⟨n, hn⟩
    · subst h; simp
    · have hne : i.1 ≠ n := fun heq => h (Fin.ext heq)
      rw [Finsupp.single_eq_of_ne h, if_neg hne]
  have hrepr_pow_ge : ∀ n : ℕ, d ≤ n → ∀ i : Fin d, q (B.repr (ϖ ^ n) i) = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      rw [hϖ_pow_d, map_neg, map_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply, map_neg,
        map_sum]
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hrepr_of_mul, map_mul]
      obtain ⟨c, hc⟩ := hf_eis j.1 j.2
      rw [hc, map_mul, hq_p₀, zero_mul, zero_mul]
    | succ n hdn ih =>
      intro i
      have hdecomp : ϖ ^ n = ∑ j : Fin d, AdjoinRoot.of f (B.repr (ϖ ^ n) j) * ϖ ^ j.1 := by
        conv_lhs => rw [← B.sum_repr (ϖ ^ n)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB_apply j, hof_mul]
      rw [pow_succ, hdecomp, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, hrepr_of_mul, map_mul, ih j, zero_mul]
  -- Unit criterion via `det(mulLeft x)`
  have hisUnit_of_q : ∀ x : V, q (B.repr x 0) ≠ 0 → IsUnit x := by
    intro x hx0
    let M : Matrix (Fin d) (Fin d) Λ := LinearMap.toMatrix B B (LinearMap.mulLeft Λ x)
    have hM_entry : ∀ i j : Fin d, M i j = B.repr (x * ϖ ^ j.1) i := by
      intro i j
      rw [show M i j = B.repr (LinearMap.mulLeft Λ x (B j)) i from
        LinearMap.toMatrix_apply B B (LinearMap.mulLeft Λ x) i j, hB_apply j]
      rfl
    have hMq_entry : ∀ i j : Fin d,
        q (M i j) = ∑ l : Fin d, q (B.repr x l) * q (B.repr (ϖ ^ (l.1 + j.1)) i) := by
      intro i j
      rw [hM_entry]
      have hx_dec : x = ∑ l : Fin d, AdjoinRoot.of f (B.repr x l) * ϖ ^ l.1 := by
        conv_lhs => rw [← B.sum_repr x]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hB_apply l, hof_mul]
      conv_lhs => rw [hx_dec, Finset.sum_mul]
      rw [map_sum, Finsupp.finsetSum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, ← pow_add, hrepr_of_mul, map_mul]
    have htri : (M.map q).IsLowerTriangular := by
      intro i j hij
      change q (M i j) = 0
      rw [hMq_entry]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlt : l.1 + j.1 < d
      · rw [hrepr_pow_lt _ hlt, if_neg (by show i.1 ≠ l.1 + j.1; have : i.1 < j.1 := hij; omega),
          map_zero, mul_zero]
      · rw [hrepr_pow_ge _ (by omega), mul_zero]
    have hdiag : ∀ j : Fin d, (M.map q) j j = q (B.repr x ⟨0, hd_pos⟩) := by
      intro j
      change q (M j j) = _
      rw [hMq_entry, Finset.sum_eq_single ⟨0, hd_pos⟩]
      · simp only [zero_add, hrepr_pow_lt j.1 j.2, if_true, map_one, mul_one]
      · intro l _ hl0
        have hlpos : 0 < l.1 := Nat.pos_of_ne_zero (fun h => hl0 (Fin.ext h))
        by_cases hlt : l.1 + j.1 < d
        · rw [hrepr_pow_lt _ hlt, if_neg (by omega), map_zero, mul_zero]
        · rw [hrepr_pow_ge _ (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq_det : q M.det ≠ 0 := by
      rw [RingHom.map_det]
      change (M.map q).det ≠ 0
      rw [Matrix.det_of_isLowerTriangular (M.map q) htri]
      have hprod : (∏ j : Fin d, (M.map q) j j) = q (B.repr x ⟨0, hd_pos⟩) ^ d := by
        rw [Finset.prod_congr rfl fun j _ => hdiag j, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod]
      exact pow_ne_zero d (by simpa [Fin.zero_eta] using hx0)
    have hdet_unit : IsUnit M.det := (hq_unit M.det).mpr hq_det
    let udet := hdet_unit.unit
    let v : Fin d → Λ := (↑(udet⁻¹) : Λ) • (Matrix.mulVec M.adjugate (B.repr 1))
    let y : V := B.repr.symm (Finsupp.equivFunOnFinite.symm v)
    have hxy : x * y = 1 := by
      apply B.repr.injective
      ext i
      have hmulvec : Matrix.mulVec M (B.repr y) i = B.repr (x * y) i := by
        simpa [M] using congr_fun (LinearMap.toMatrix_mulVec_repr B B (LinearMap.mulLeft Λ x) y) i
      rw [← hmulvec]
      have hBy : (B.repr y : Fin d → Λ) = v := by
        ext j
        change (B.repr (B.repr.symm (Finsupp.equivFunOnFinite.symm v))) j = v j
        rw [LinearEquiv.apply_symm_apply]
        rfl
      have hcalc : Matrix.mulVec M (B.repr y) = B.repr 1 := by
        rw [hBy]
        simp only [v, udet, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hdet_unit.val_inv_mul, one_smul]
      exact congr_fun hcalc i
    exact isUnit_iff_exists_inv.mpr ⟨y, hxy⟩
  -- Show `of f p₀` is a unit multiple of `ϖ ^ d`
  obtain ⟨u₀, hu₀, hc0⟩ := hf_c0
  have hof_p0_dvd : ∃ w : V, IsUnit w ∧ ϖ ^ d = AdjoinRoot.of f p₀ * w := by
    let a : Fin d → Λ := fun j => Classical.choose (hf_eis j.1 j.2)
    have ha : ∀ j : Fin d, f.coeff j.1 = p₀ * a j := fun j =>
      Classical.choose_spec (hf_eis j.1 j.2)
    let w : V := - ∑ j : Fin d, AdjoinRoot.of f (a j) * ϖ ^ j.1
    have hwd : ϖ ^ d = AdjoinRoot.of f p₀ * w := by
      rw [hϖ_pow_d]
      simp only [w, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha j, map_mul, mul_assoc]
    have hw_c0 : B.repr w 0 = -(a ⟨0, hd_pos⟩) := by
      simp only [w, map_neg, map_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply]
      congr 1
      rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
      · rw [hrepr_of_mul, hrepr_pow_lt 0 hd_pos, Fin.val_zero, if_pos rfl, mul_one]
      · intro j _ hj0
        rw [hrepr_of_mul, hrepr_pow_lt j.1 j.2,
          if_neg (fun h => hj0 (Fin.ext (by simpa using h.symm))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ha0_eq : a ⟨0, hd_pos⟩ = u₀ := by
      apply mul_left_cancel₀ hp₀.ne_zero
      rw [← ha ⟨0, hd_pos⟩, hc0, mul_comm]
    have hqw : q (B.repr w 0) ≠ 0 := by
      rw [hw_c0, ha0_eq, map_neg, neg_ne_zero]
      exact (hq_unit u₀).mp hu₀
    exact ⟨w, hisUnit_of_q w hqw, hwd⟩
  obtain ⟨w_unit, hw_unit, hϖd_eq⟩ := hof_p0_dvd
  -- `q (B.repr x 0) = 0 → ∃ y, x = y * ϖ`
  have hdvd_ϖ : ∀ x : V, q (B.repr x 0) = 0 → ∃ y : V, x = y * ϖ := by
    intro x hx0
    have hc0_dvd : p₀ ∣ B.repr x ⟨0, hd_pos⟩ := by
      by_cases h0 : B.repr x ⟨0, hd_pos⟩ = 0
      · exact h0 ▸ dvd_zero p₀
      · obtain ⟨u, n, hu, heq⟩ := hfact_Λ (B.repr x ⟨0, hd_pos⟩) h0
        cases n with
        | zero =>
          rw [pow_zero, mul_one] at heq
          have hne := (hq_unit u).mp hu
          rw [← heq] at hne
          exact absurd (by simpa [Fin.zero_eta] using hx0) hne
        | succ n =>
          exact ⟨u * p₀ ^ n, by rw [heq, pow_succ]; ring⟩
    obtain ⟨c0', hc0'⟩ := hc0_dvd
    have hx_dec : x = AdjoinRoot.of f (B.repr x ⟨0, hd_pos⟩) +
        ∑ j ∈ Finset.univ.erase ⟨0, hd_pos⟩, AdjoinRoot.of f (B.repr x j) * ϖ ^ j.1 := by
      conv_lhs => rw [← B.sum_repr x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd_pos⟩)]
      simp only [hB_apply, pow_zero, ← hof_mul, mul_one]
    have hof_p0 : AdjoinRoot.of f p₀ = (ϖ ^ (d - 1) * ↑(hw_unit.unit⁻¹)) * ϖ := by
      have h1 : AdjoinRoot.of f p₀ = ϖ ^ d * ↑(hw_unit.unit⁻¹) := by
        rw [hϖd_eq, mul_assoc, hw_unit.mul_val_inv, mul_one]
      calc AdjoinRoot.of f p₀ = ϖ ^ d * ↑(hw_unit.unit⁻¹) := h1
        _ = (ϖ ^ (d - 1) * ϖ) * ↑(hw_unit.unit⁻¹) := by
            rw [← pow_succ, Nat.sub_add_cancel hd_pos']
        _ = (ϖ ^ (d - 1) * ↑(hw_unit.unit⁻¹)) * ϖ := by ring
    refine ⟨AdjoinRoot.of f c0' * (ϖ ^ (d - 1) * ↑(hw_unit.unit⁻¹)) +
        ∑ j ∈ Finset.univ.erase ⟨0, hd_pos⟩, AdjoinRoot.of f (B.repr x j) * ϖ ^ (j.1 - 1), ?_⟩
    rw [add_mul, Finset.sum_mul]
    conv_lhs => rw [hx_dec]
    congr 1
    · rw [mul_assoc, ← hof_p0, hc0', map_mul, mul_comm]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h))
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hjpos]
  -- Formula for `B.repr (y * ϖ)` in terms of `B.repr y`
  have hrepr_mul_ϖ : ∀ (y : V) (i : Fin d),
      B.repr (y * ϖ) i =
        (if hi : 0 < i.1 then B.repr y ⟨i.1 - 1, by omega⟩ else 0) -
          B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * f.coeff i.1 := by
    intro y i
    have hy_dec : y = ∑ j : Fin d, AdjoinRoot.of f (B.repr y j) * ϖ ^ j.1 := by
      conv_lhs => rw [← B.sum_repr y]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB_apply j, hof_mul]
    have hyϖ : y * ϖ =
        (∑ j ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩,
          AdjoinRoot.of f (B.repr y j) * ϖ ^ (j.1 + 1)) -
        ∑ j : Fin d,
          AdjoinRoot.of f (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * f.coeff j.1) *
            ϖ ^ j.1 := by
      conv_lhs => rw [hy_dec, Finset.sum_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩)]
      have hlast : AdjoinRoot.of f (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩) *
            ϖ ^ (d - 1) * ϖ =
          - ∑ j : Fin d,
            AdjoinRoot.of f (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * f.coeff j.1) *
              ϖ ^ j.1 := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos, hϖ_pow_d, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_assoc]
      rw [hlast, add_comm, ← sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← pow_succ]
    rw [hyϖ, map_sub, Finsupp.sub_apply, map_sum, Finsupp.finsetSum_apply, map_sum,
      Finsupp.finsetSum_apply]
    congr 1
    · by_cases hi : 0 < i.1
      · rw [dif_pos hi]
        have hmem : (⟨i.1 - 1, by omega⟩ : Fin d) ∈
            Finset.univ.erase ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ := by
          rw [Finset.mem_erase]
          refine ⟨fun heq => ?_, Finset.mem_univ _⟩
          have : i.1 - 1 = d - 1 := congr_arg Fin.val heq
          have := i.2; omega
        have hi2 : i.1 < d := i.2
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · dsimp only
          rw [hrepr_of_mul, hrepr_pow_lt _ (by omega), if_pos (by omega), mul_one]
        · intro j hj hne
          have hjlt : j.1 + 1 < d := by
            have hne' := Finset.ne_of_mem_erase hj
            have : j.1 ≠ d - 1 := fun h => hne' (Fin.ext h)
            have := j.2; omega
          rw [hrepr_of_mul, hrepr_pow_lt _ hjlt, if_neg, mul_zero]
          intro heq
          exact hne (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd hmem h
      · rw [dif_neg hi]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j.1 + 1 < d := by
          have hne' := Finset.ne_of_mem_erase hj
          have : j.1 ≠ d - 1 := fun h => hne' (Fin.ext h)
          have := j.2; omega
        rw [hrepr_of_mul, hrepr_pow_lt _ hjlt, if_neg (by omega), mul_zero]
    · rw [Finset.sum_eq_single i]
      · rw [hrepr_of_mul, hrepr_pow_lt i.1 i.2, if_pos rfl, mul_one]
      · intro j _ hne
        rw [hrepr_of_mul, hrepr_pow_lt j.1 j.2, if_neg (fun h => hne (Fin.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
  -- `ϖ` is a non-zero-divisor
  have hϖ_nzd : ∀ y : V, y * ϖ = 0 → y = 0 := by
    intro y hy
    have hc0_zero : B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ = 0 := by
      have h0 := hrepr_mul_ϖ y ⟨0, hd_pos⟩
      rw [hy, map_zero, Finsupp.zero_apply, dif_neg (Nat.not_lt_zero 0), zero_sub] at h0
      have hmul0 : B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * f.coeff 0 = 0 :=
        neg_eq_zero.mp h0.symm
      have hfc0_ne : f.coeff 0 ≠ 0 := by
        rw [hc0]; exact mul_ne_zero hu₀.ne_zero hp₀.ne_zero
      exact (mul_eq_zero.mp hmul0).resolve_right hfc0_ne
    apply B.repr.injective
    ext j
    by_cases hjd : j.1 = d - 1
    · have : j = ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ := Fin.ext hjd
      rw [this, hc0_zero, map_zero, Finsupp.zero_apply]
    · have hjlt : j.1 + 1 < d := by have := j.2; omega
      have hi := hrepr_mul_ϖ y ⟨j.1 + 1, hjlt⟩
      rw [hy, map_zero, Finsupp.zero_apply, dif_pos (Nat.succ_pos j.1), hc0_zero, zero_mul,
        sub_zero] at hi
      simpa using hi.symm
  -- `v_p` on nonzero elements of `Λ`
  have hvp_ex : ∀ a : Λ, a ≠ 0 → ∃ n : ℕ, p₀ ^ n ∣ a ∧ ¬ (p₀ ^ (n + 1) ∣ a) := by
    intro a ha
    obtain ⟨u, n, hu, rfl⟩ := hfact_Λ a ha
    refine ⟨n, ⟨u, mul_comm u _⟩, fun hdvd => ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    have h1 : u = p₀ * c := by
      apply mul_left_cancel₀ (pow_ne_zero n hp₀.ne_zero)
      calc p₀ ^ n * u = u * p₀ ^ n := mul_comm _ _
        _ = p₀ ^ (n + 1) * c := hc
        _ = p₀ ^ n * (p₀ * c) := by rw [pow_succ, mul_assoc]
    exact hp₀.not_isUnit (isUnit_of_dvd_unit ⟨c, h1⟩ hu)
  let vp : Λ → ℕ := fun a => if h : a ≠ 0 then Classical.choose (hvp_ex a h) else 0
  have hvp_dvd : ∀ a : Λ, a ≠ 0 → p₀ ^ vp a ∣ a := fun a ha => by
    simp only [vp, dif_pos ha]; exact (Classical.choose_spec (hvp_ex a ha)).1
  have hvp_ndvd : ∀ a : Λ, a ≠ 0 → ¬ (p₀ ^ (vp a + 1) ∣ a) := fun a ha => by
    simp only [vp, dif_pos ha]; exact (Classical.choose_spec (hvp_ex a ha)).2
  have hvp_le : ∀ {a : Λ} (k : ℕ), a ≠ 0 → ¬ (p₀ ^ (k + 1) ∣ a) → vp a ≤ k := by
    intro a k ha hnd
    by_contra hgt
    exact hnd ((pow_dvd_pow p₀ (by omega)).trans (hvp_dvd a ha))
  have hvp_mul_p0 : ∀ a : Λ, a ≠ 0 → ∀ c : Λ, p₀ ∣ c → a * c ≠ 0 → vp a + 1 ≤ vp (a * c) := by
    intro a ha c hc hac
    obtain ⟨c', rfl⟩ := hc
    have h1 : p₀ ^ (vp a + 1) ∣ a * (p₀ * c') := by
      obtain ⟨w, hw⟩ := hvp_dvd a ha
      refine ⟨w * c', ?_⟩
      calc a * (p₀ * c') = (p₀ ^ vp a * w) * (p₀ * c') := by conv_lhs => rw [hw]
        _ = p₀ ^ (vp a + 1) * (w * c') := by rw [pow_succ]; ring
    by_contra hlt
    exact hvp_ndvd (a * (p₀ * c')) hac ((pow_dvd_pow p₀ (by omega)).trans h1)
  have hvp_mul_u0_p0 : ∀ a : Λ, a ≠ 0 → vp (a * (u₀ * p₀)) = vp a + 1 := by
    intro a ha
    have hne : a * (u₀ * p₀) ≠ 0 := mul_ne_zero ha (mul_ne_zero hu₀.ne_zero hp₀.ne_zero)
    apply le_antisymm
    · apply hvp_le _ hne
      intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      apply hvp_ndvd a ha
      refine ⟨↑(hu₀.unit⁻¹) * c, ?_⟩
      apply mul_left_cancel₀ hp₀.ne_zero
      calc p₀ * a = a * (u₀ * p₀) * ↑(hu₀.unit⁻¹) := by
            rw [mul_assoc a, mul_comm u₀ p₀, mul_assoc p₀, hu₀.mul_val_inv, mul_one, mul_comm]
        _ = (p₀ ^ (vp a + 2) * c) * ↑(hu₀.unit⁻¹) := by rw [hc]
        _ = p₀ * (p₀ ^ (vp a + 1) * (↑(hu₀.unit⁻¹) * c)) := by rw [pow_succ']; ring
    · exact hvp_mul_p0 a ha (u₀ * p₀) ⟨u₀, mul_comm _ _⟩ hne
  -- Factorization of every nonzero `x : V` by strong induction on `m`
  have hfact_bound : ∀ m : ℕ, ∀ x : V,
      (∃ j : Fin d, B.repr x j ≠ 0 ∧ d * vp (B.repr x j) + j.1 ≤ m) →
      ∃ (u : V) (n : ℕ), IsUnit u ∧ x = u * ϖ ^ n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x ⟨j, hjne, hjm⟩
      by_cases hx0 : q (B.repr x 0) ≠ 0
      · exact ⟨x, 0, hisUnit_of_q x hx0, by simp⟩
      · push Not at hx0
        obtain ⟨y, rfl⟩ := hdvd_ϖ x hx0
        have hy_bound : ∃ i : Fin d, B.repr y i ≠ 0 ∧ d * vp (B.repr y i) + i.1 < m := by
          have hj_eq := hrepr_mul_ϖ y j
          by_cases hj0 : j.1 = 0
          · rw [dif_neg (by omega), zero_sub, hj0, hc0] at hj_eq
            have hne_last : B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ ≠ 0 := by
              intro hz; rw [hz, zero_mul, neg_zero] at hj_eq; exact hjne hj_eq
            have hvp_eq : vp (B.repr (y * ϖ) j) =
                vp (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩) + 1 := by
              rw [hj_eq]
              have hneg_vp : ∀ z : Λ, z ≠ 0 → vp (-z) = vp z := fun z hz => by
                apply le_antisymm
                · exact hvp_le _ (neg_ne_zero.mpr hz) (fun hd => hvp_ndvd z hz (dvd_neg.mp hd))
                · exact hvp_le _ hz (fun hd => hvp_ndvd (-z) (neg_ne_zero.mpr hz) (dvd_neg.mpr hd))
              rw [hneg_vp _ (mul_ne_zero hne_last (mul_ne_zero hu₀.ne_zero hp₀.ne_zero)),
                hvp_mul_u0_p0 _ hne_last]
            refine ⟨⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩, hne_last, ?_⟩
            rw [hvp_eq, hj0, add_zero, mul_add, mul_one] at hjm
            dsimp; omega
          · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
            rw [dif_pos hjpos] at hj_eq
            let a := B.repr y ⟨j.1 - 1, by omega⟩
            let b := B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * f.coeff j.1
            have hab : B.repr (y * ϖ) j = a - b := hj_eq
            have hnd : ¬ (p₀ ^ (vp (B.repr (y * ϖ) j) + 1) ∣ a - b) := by
              rw [← hab]; exact hvp_ndvd _ hjne
            by_cases ha_dvd : p₀ ^ (vp (B.repr (y * ϖ) j) + 1) ∣ a
            · have hb_ndvd : ¬ (p₀ ^ (vp (B.repr (y * ϖ) j) + 1) ∣ b) := fun hb =>
                hnd (dvd_sub ha_dvd hb)
              have hb_ne : b ≠ 0 := fun hb0 => hb_ndvd (hb0 ▸ dvd_zero _)
              have hlast_ne : B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ ≠ 0 :=
                fun hz => hb_ne (by simp [b, hz])
              have hvpb_le : vp b ≤ vp (B.repr (y * ϖ) j) := hvp_le _ hb_ne hb_ndvd
              have hlast_vp : vp (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩) + 1 ≤
                  vp b := hvp_mul_p0 _ hlast_ne (f.coeff j.1) (hf_eis j.1 j.2) hb_ne
              refine ⟨⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩, hlast_ne, ?_⟩
              dsimp
              have hmul_le : d * (vp (B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩) + 1) ≤
                  d * vp (B.repr (y * ϖ) j) :=
                Nat.mul_le_mul_left d (hlast_vp.trans hvpb_le)
              rw [mul_add, mul_one] at hmul_le
              omega
            · have ha_ne : a ≠ 0 := fun ha0 => ha_dvd (ha0 ▸ dvd_zero _)
              have hvpa_le : vp a ≤ vp (B.repr (y * ϖ) j) := hvp_le _ ha_ne ha_dvd
              refine ⟨⟨j.1 - 1, by omega⟩, ha_ne, ?_⟩
              change d * vp a + (j.1 - 1) < m
              have hmul_le : d * vp a ≤ d * vp (B.repr (y * ϖ) j) :=
                Nat.mul_le_mul_left d hvpa_le
              omega
        obtain ⟨i, hine, him⟩ := hy_bound
        obtain ⟨u, n, hu, rfl⟩ := ih (d * vp (B.repr y i) + i.1) him y ⟨i, hine, le_rfl⟩
        exact ⟨u, n + 1, hu, by rw [pow_succ, mul_assoc]⟩
  have hfact_V : ∀ x : V, x ≠ 0 → ∃ (u : V) (n : ℕ), IsUnit u ∧ x = u * ϖ ^ n := by
    intro x hx
    have hex : ∃ j : Fin d, B.repr x j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (B.repr.injective (Finsupp.ext fun j => (hall j).trans (by simp)))
    obtain ⟨j, hj⟩ := hex
    exact hfact_bound (d * vp (B.repr x j) + j.1) x ⟨j, hj, le_rfl⟩
  have hof_inj : Function.Injective (AdjoinRoot.of f) := by
    intro a b hab
    have h0 := congr_arg (fun z : V => B.repr z ⟨0, hd_pos⟩) hab
    have hof_r : ∀ r : Λ, B.repr (AdjoinRoot.of f r) ⟨0, hd_pos⟩ = r := fun r => by
      have : AdjoinRoot.of f r = AdjoinRoot.of f r * ϖ ^ 0 := by simp
      rw [this, hrepr_of_mul, hrepr_pow_lt 0 hd_pos, if_pos rfl, mul_one]
    rwa [hof_r, hof_r] at h0
  have hnt_V : Nontrivial V :=
    ⟨⟨AdjoinRoot.of f 0, AdjoinRoot.of f 1, fun h => zero_ne_one (hof_inj h)⟩⟩
  have hϖ_pow_ne : ∀ n : ℕ, ϖ ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ n ih => rw [pow_succ]; exact fun h => ih (hϖ_nzd _ h)
  have hdom_V : IsDomain V := by
    let : NoZeroDivisors V := ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨u, m, hu, rfl⟩ := hfact_V a h.1
      obtain ⟨v, n, hv, rfl⟩ := hfact_V b h.2
      have h1 : (u * v) * ϖ ^ (m + n) = 0 := by
        rw [pow_add]; calc (u * v) * (ϖ ^ m * ϖ ^ n) = u * ϖ ^ m * (v * ϖ ^ n) := by ring
          _ = 0 := hab
      have huv := hu.mul hv
      have h2 : ϖ ^ (m + n) = 0 := by
        calc ϖ ^ (m + n) = ↑(huv.unit⁻¹) * ((u * v) * ϖ ^ (m + n)) := by
              rw [← mul_assoc, huv.val_inv_mul, one_mul]
          _ = 0 := by rw [h1, mul_zero]
      exact hϖ_pow_ne (m + n) h2⟩
    exact NoZeroDivisors.to_isDomain V
  have hϖ_not_unit : ¬ IsUnit ϖ := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_left_inv
    have h0 := hrepr_mul_ϖ y ⟨0, hd_pos⟩
    rw [hy, dif_neg (Nat.not_lt_zero 0), zero_sub] at h0
    have h1 : B.repr (1 : V) ⟨0, hd_pos⟩ = 1 := by
      have : (1 : V) = ϖ ^ 0 := (pow_zero ϖ).symm
      rw [this, hrepr_pow_lt 0 hd_pos, if_pos rfl]
    rw [h1, hc0] at h0
    have hdvd : p₀ ∣ (1 : Λ) := ⟨-(B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * u₀), by
      calc (1 : Λ) = -(B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * (u₀ * p₀)) := h0
        _ = p₀ * -(B.repr y ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩ * u₀) := by ring⟩
    exact hp₀.not_isUnit (isUnit_of_dvd_one hdvd)
  have hϖ_irred : Irreducible ϖ := by
    refine ⟨hϖ_not_unit, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h => hϖ_pow_ne 1 (by rw [pow_one, hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hϖ_pow_ne 1 (by rw [pow_one, hab, h, mul_zero])
    obtain ⟨u, m, hu, rfl⟩ := hfact_V a ha0
    obtain ⟨v, n, hv, rfl⟩ := hfact_V b hb0
    have heq : ϖ = (u * v) * ϖ ^ (m + n) := by
      calc ϖ = u * ϖ ^ m * (v * ϖ ^ n) := hab
        _ = (u * v) * ϖ ^ (m + n) := by rw [pow_add]; ring
    by_cases hmn0 : m + n = 0
    · rw [hmn0, pow_zero, mul_one] at heq
      exact absurd (heq ▸ hu.mul hv) hϖ_not_unit
    · by_cases hmn2 : 2 ≤ m + n
      · have h1 : ϖ * 1 = ϖ * ((u * v) * ϖ ^ (m + n - 1)) := by
          calc ϖ * 1 = ϖ := mul_one ϖ
            _ = (u * v) * ϖ ^ (m + n) := heq
            _ = ϖ * ((u * v) * ϖ ^ (m + n - 1)) := by
                have hpow : ϖ ^ (m + n) = ϖ * ϖ ^ (m + n - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                rw [hpow]; ring
        have h2 : 1 = (u * v) * ϖ ^ (m + n - 1) := mul_left_cancel₀ (by simpa using hϖ_pow_ne 1) h1
        have hunit_pow : IsUnit (ϖ ^ (m + n - 1)) :=
          isUnit_iff_exists_inv'.mpr ⟨u * v, h2.symm⟩
        have hpos : 0 < m + n - 1 := by omega
        have hϖ_u : IsUnit ϖ := by
          rw [← Nat.sub_add_cancel hpos, pow_succ] at hunit_pow
          exact isUnit_of_mul_isUnit_right hunit_pow
        exact absurd hϖ_u hϖ_not_unit
      · have hmn1 : m + n = 1 := by omega
        rcases (show m = 0 ∨ n = 0 by omega) with rfl | rfl
        · left; simpa using hu
        · right; simpa using hv
  have hdvr_V : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨ϖ, hϖ_irred, fun {x} hx => by
        obtain ⟨u, n, hu, rfl⟩ := hfact_V x hx
        exact ⟨n, hu.unit, by rw [mul_comm]; rfl⟩⟩
  have hchar0_V : CharZero V := charZero_of_injective_ringHom hof_inj
  have hcard_V : Cardinal.mk Λ ≤ Cardinal.mk V := Cardinal.mk_le_of_injective hof_inj
  exact ⟨hdom_V, hdvr_V, hchar0_V, hcard_V⟩

/-- Any local Artinian PIR whose residue field has prime characteristic `p` is a quotient of a
characteristic-0 DVR `V : Type u` with `#(A ⧸ m) ^ ℵ₀ ≤ #V`. -/
theorem exists_dvr_lift_of_charP (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [IsPrincipalIdealRing A] (p : ℕ) [hp : Fact p.Prime]
    [CharP (A ⧸ IsLocalRing.maximalIdeal A) p] :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (q : V →+* A), Function.Surjective q ∧
      Cardinal.mk (A ⧸ IsLocalRing.maximalIdeal A) ^ Cardinal.aleph0 ≤ Cardinal.mk V := by
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let : Field k := Ideal.Quotient.field m
  let mk : A →+* k := Ideal.Quotient.mk m
  obtain ⟨B, hB_indep, hB_span⟩ := exists_pBasis k p
  let Λ := cohenRing p k B
  obtain ⟨hdom_Λ, hdvr_Λ, hchar0_Λ, hp_irred, hunit_Λ, hcard_Λ⟩ :=
    cohenRing_properties hB_indep hB_span
  obtain ⟨φ, hφ⟩ := exists_cohenRing_lift A p B hB_indep
  have hmkφ_surj : Function.Surjective (mk.comp φ) := by
    intro a
    obtain ⟨x, hx⟩ := cohenRing_surj_k hB_indep hB_span a
    exact ⟨x, (hφ x).trans hx⟩
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal m).principal
  have hπ_mem : π ∈ m := by rw [hπ]; exact Ideal.subset_span (Set.mem_singleton π)
  have hπ_nilp : ∃ n : ℕ, π ^ n = 0 := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hjac : m = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    have hpow : π ^ N ∈ m ^ N := Ideal.pow_mem_pow hπ_mem N
    rw [hjac, hN] at hpow
    exact ⟨N, Ideal.mem_bot.mp hpow⟩
  let e := Nat.find hπ_nilp
  have he_eq : π ^ e = 0 := Nat.find_spec hπ_nilp
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he_eq
    exact one_ne_zero he_eq
  -- Helper: expand any `x : A` in powers of `π` up to `n`
  have hrep_n : ∀ (n : ℕ) (x : A), ∃ (c : ℕ → Λ) (r : A),
      x = (∑ j ∈ Finset.range n, φ (c j) * π ^ j) + π ^ n * r := by
    intro n
    induction n with
    | zero => intro x; exact ⟨fun _ => 0, x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨c, r, hr⟩ := ih x
      obtain ⟨cn, hcn⟩ := hmkφ_surj (mk r)
      have hmem : r - φ cn ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, show mk (φ cn) = mk r from hcn, sub_self]
      have hdvd : π ∣ r - φ cn := by
        have : r - φ cn ∈ Ideal.span {π} := by
          change r - φ cn ∈ Submodule.span A {π}
          rw [← hπ]; exact hmem
        exact Ideal.mem_span_singleton.mp this
      obtain ⟨r', hr'⟩ := hdvd
      let c' : ℕ → Λ := fun j => if j = n then cn else c j
      refine ⟨c', r', ?_⟩
      rw [Finset.sum_range_succ]
      have hpre : (∑ j ∈ Finset.range n, φ (c' j) * π ^ j) =
          ∑ j ∈ Finset.range n, φ (c j) * π ^ j :=
        Finset.sum_congr rfl fun j hj => by simp [c', ne_of_lt (Finset.mem_range.mp hj)]
      rw [hpre, show c' n = cn by simp [c']]
      have hr_eq : r = φ cn + π * r' := eq_add_of_sub_eq' hr'
      calc x = (∑ j ∈ Finset.range n, φ (c j) * π ^ j) + π ^ n * r := hr
        _ = (∑ j ∈ Finset.range n, φ (c j) * π ^ j) + π ^ n * (φ cn + π * r') := by rw [hr_eq]
        _ = (∑ j ∈ Finset.range n, φ (c j) * π ^ j) + φ cn * π ^ n + π ^ (n + 1) * r' := by
            rw [pow_succ]; ring
  -- Case `e = 1`: `π = 0`, so `φ : Λ →+* A` is already surjective!
  by_cases he1 : e = 1
  · have hπ0 : π = 0 := by simpa [he1] using he_eq
    have hφ_surj : Function.Surjective φ := by
      intro x
      obtain ⟨c, r, hr⟩ := hrep_n 1 x
      refine ⟨c 0, ?_⟩
      simpa [hπ0] using hr.symm
    exact ⟨Λ, inferInstance, hdom_Λ, hdvr_Λ, hchar0_Λ, φ, hφ_surj, hcard_Λ⟩
  -- Case `e ≥ 2`: build monic Eisenstein `f : Polynomial Λ`
  have he2 : 2 ≤ e := by omega
  let qΛ : Λ →+* k := WittVector.constantCoeff.comp Λ.subtype
  have hqΛ_unit : ∀ a : Λ, IsUnit a ↔ qΛ a ≠ 0 := hunit_Λ
  have hqΛ_p : qΛ (p : Λ) = 0 := by
    change ((p : Λ).1).coeff 0 = 0
    have : ((p : Λ).1) = (1 : WittVector p k) * (p : WittVector p k) := by rw [one_mul]; rfl
    rw [this, WittVector.mul_charP_coeff_zero]
  have hfact_Λ : ∀ a : Λ, a ≠ 0 → ∃ (u : Λ) (n : ℕ), IsUnit u ∧ a = u * (p : Λ) ^ n := by
    intro a ha
    have hex : ∃ j, a.1.coeff j ≠ 0 := by
      by_contra hall; push Not at hall
      exact ha (Subtype.ext (WittVector.ext fun j =>
        (hall j).trans (WittVector.zero_coeff p k j).symm))
    let n := Nat.find hex
    have hmin : ∀ j < n, a.1.coeff j = 0 := fun j hj => by
      have := Nat.find_min hex hj; push Not at this; exact this
    obtain ⟨u, hu⟩ := cohenRing_dvd_p_pow hB_indep n a hmin
    have hu0 : u.1.coeff 0 ≠ 0 := fun h0 => by
      have h1 : a.1.coeff n = (u.1.coeff 0) ^ (p ^ n) := by
        rw [hu]; simpa using WittVector.mul_pow_charP_coeff_succ u.1 (m := 0) (n := n)
      rw [h0, zero_pow (pow_pos hp.out.pos n).ne'] at h1
      exact Nat.find_spec hex h1
    exact ⟨u, n, (hunit_Λ u).mpr hu0, hu⟩
  by_cases hpA : (p : A) = 0
  · -- Subcase `(p : A) = 0`: `f = X ^ e - C p`
    let f : Polynomial Λ := Polynomial.X ^ e - Polynomial.C (p : Λ)
    have hf_mon : f.Monic := by
      have hlt : (Polynomial.C (p : Λ)).degree < (Polynomial.X ^ e : Polynomial Λ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr he_pos)
      exact (Polynomial.monic_X_pow e).sub_of_left hlt
    have hf_deg : f.natDegree = e := by
      have hlt :
          (Polynomial.C (p : Λ)).natDegree < (Polynomial.X ^ e : Polynomial Λ).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact he_pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hf_eis : ∀ j < f.natDegree, (p : Λ) ∣ f.coeff j := by
      intro j hj
      rw [hf_deg] at hj
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        if_neg (ne_of_lt hj), zero_sub]
      split_ifs
      · exact ⟨-1, by ring⟩
      · rw [neg_zero]; exact dvd_zero _
    have hf_c0 : ∃ u₀ : Λ, IsUnit u₀ ∧ f.coeff 0 = u₀ * (p : Λ) :=
      ⟨-1, isUnit_one.neg, by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg he_pos.ne'.symm,
          Polynomial.coeff_C, if_pos rfl]; ring⟩
    obtain ⟨hdom_V, hdvr_V, hchar0_V, hcard_V⟩ :=
      eisenstein_adjoinRoot_isDVR (p : Λ) hp_irred qΛ hqΛ_unit hqΛ_p hfact_Λ f hf_mon
        (hf_deg ▸ he_pos) hf_eis hf_c0
    have hf_eval : Polynomial.eval₂ φ π f = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, he_eq, map_natCast,
        hpA, sub_self]
    let Ψ : AdjoinRoot f →+* A := AdjoinRoot.lift φ π hf_eval
    have hΨ_surj : Function.Surjective Ψ := by
      intro x
      obtain ⟨c, r, hr⟩ := hrep_n e x
      refine ⟨∑ j ∈ Finset.range e, AdjoinRoot.of f (c j) * (AdjoinRoot.root f) ^ j, ?_⟩
      simp only [Ψ, map_sum, map_mul, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
      rw [hr, he_eq, zero_mul, add_zero]
    exact ⟨AdjoinRoot f, inferInstance, hdom_V, hdvr_V, hchar0_V, Ψ, hΨ_surj,
      hcard_Λ.trans hcard_V⟩
  · -- Subcase `(p : A) ≠ 0`: write `(p : A) = u * π ^ d` with `1 ≤ d < e`, `IsUnit u`
    have hndvd_e : ¬ (π ^ e ∣ (p : A)) := fun ⟨c, hc⟩ => hpA (by rw [hc, he_eq, zero_mul])
    let k0 := Nat.find (⟨e, hndvd_e⟩ : ∃ k, ¬ (π ^ k ∣ (p : A)))
    have hk0_ndvd : ¬ (π ^ k0 ∣ (p : A)) := Nat.find_spec (⟨e, hndvd_e⟩ : ∃ k, ¬ (π ^ k ∣ (p : A)))
    have hk0_le : k0 ≤ e := Nat.find_min' _ hndvd_e
    have hp_memA : (p : A) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
    have hπ_dvd_p : π ∣ (p : A) := by
      have : (p : A) ∈ Ideal.span {π} := by
        change (p : A) ∈ Submodule.span A {π}; rw [← hπ]; exact hp_memA
      exact Ideal.mem_span_singleton.mp this
    have hk0_ge2 : 2 ≤ k0 := by
      by_contra hlt
      rcases (show k0 = 0 ∨ k0 = 1 by omega) with h0 | h1
      · exact hk0_ndvd (by rw [h0, pow_zero]; exact one_dvd _)
      · exact hk0_ndvd (by rw [h1, pow_one]; exact hπ_dvd_p)
    let d := k0 - 1
    have hd_pos : 0 < d := by omega
    have hd_lt_e : d < e := by omega
    have hd_dvd : π ^ d ∣ (p : A) := by
      have := Nat.find_min (⟨e, hndvd_e⟩ : ∃ k, ¬ (π ^ k ∣ (p : A))) (show d < k0 by omega)
      push Not at this; exact this
    obtain ⟨u, hu_eq⟩ := hd_dvd
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hum : u ∈ m := (IsLocalRing.mem_maximalIdeal u).mpr hnu
      have hπu : π ∣ u := by
        have : u ∈ Ideal.span {π} := by
          change u ∈ Submodule.span A {π}; rw [← hπ]; exact hum
        exact Ideal.mem_span_singleton.mp this
      obtain ⟨u', rfl⟩ := hπu
      apply hk0_ndvd
      refine ⟨u', ?_⟩
      rw [hu_eq, show k0 = d + 1 by omega, pow_succ, mul_assoc]
    let v : A := ↑(hu_unit.unit⁻¹)
    have hπd_eq : π ^ d = φ (p : Λ) * v := by
      rw [map_natCast, hu_eq, mul_assoc, hu_unit.mul_val_inv, mul_one]
    -- Every `x : A` can be written `x = ∑_{j < d} φ (c j) * π ^ j`
    have hrep_d_pow : ∀ (n : ℕ) (x : A), ∃ (c : Fin d → Λ) (r : A),
        x = (∑ j : Fin d, φ (c j) * π ^ j.1) + φ ((p : Λ) ^ n) * r := by
      intro n
      induction n with
      | zero => intro x; exact ⟨fun _ => 0, x, by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨c, r, hr⟩ := ih x
        obtain ⟨μ, r', hr'⟩ := hrep_n d r
        refine ⟨fun j => c j + (p : Λ) ^ n * μ j.1, v * r', ?_⟩
        have hsum_fin : (∑ j ∈ Finset.range d, φ (μ j) * π ^ j) =
            ∑ j : Fin d, φ (μ j.1) * π ^ j.1 := by
          rw [Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [dif_pos (Finset.mem_range.mp hj)]
        rw [hsum_fin, hπd_eq] at hr'
        calc x = (∑ j : Fin d, φ (c j) * π ^ j.1) + φ ((p : Λ) ^ n) * r := hr
          _ = (∑ j : Fin d, φ (c j) * π ^ j.1) +
              φ ((p : Λ) ^ n) * ((∑ j : Fin d, φ (μ j.1) * π ^ j.1) + φ (p : Λ) * v * r') := by
              rw [hr']
          _ = (∑ j : Fin d, φ (c j + (p : Λ) ^ n * μ j.1) * π ^ j.1) +
              φ ((p : Λ) ^ (n + 1)) * (v * r') := by
              rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib, pow_succ,
                map_mul]
              congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_add, map_mul]; ring
              · ring
    have hrep_d : ∀ x : A, ∃ c : Fin d → Λ, x = ∑ j : Fin d, φ (c j) * π ^ j.1 := fun x => by
      obtain ⟨c, r, hr⟩ := hrep_d_pow e x
      have hpe0 : φ ((p : Λ) ^ e) = 0 := by
        rw [map_pow, map_natCast, hu_eq, mul_pow, ← pow_mul]
        have hle : e ≤ d * e := Nat.le_mul_of_pos_left e hd_pos
        rw [← Nat.add_sub_of_le hle, pow_add, he_eq, zero_mul, zero_mul]
      rw [hpe0, zero_mul, add_zero] at hr
      exact ⟨c, hr⟩
    obtain ⟨lam, hlam⟩ := hrep_d v
    have hlam0_unit : IsUnit (lam ⟨0, hd_pos⟩) := by
      rw [hunit_Λ, ← hφ]
      have hmk_v : mk v = mk (φ (lam ⟨0, hd_pos⟩)) := by
        rw [hlam, map_sum, Finset.sum_eq_single ⟨0, hd_pos⟩]
        · simp
        · intro j _ hj0
          have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          rw [map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem,
            zero_pow hjpos.ne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hmk_v]
      intro hz
      have hvm : v ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hz
      have h1m : (1 : A) ∈ m := by
        have : (1 : A) = u * v := hu_unit.mul_val_inv.symm
        rw [this]; exact m.mul_mem_left u hvm
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
    let gtail : Polynomial Λ :=
      ∑ j : Fin d, Polynomial.monomial j.1 ((p : Λ) * lam j)
    have hgtail_coeff : ∀ j : ℕ, gtail.coeff j =
        if h : j < d then (p : Λ) * lam ⟨j, h⟩ else 0 := by
      intro j
      simp only [gtail, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases h : j < d
      · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
        · simp
        · intro i _ hne; exact if_neg (fun heq => hne (Fin.ext heq))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun i _ => if_neg (fun heq : i.1 = j => h (heq ▸ i.2))
    have hgtail_deg_lt : gtail.degree < (Polynomial.X ^ d : Polynomial Λ).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ => ?_
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le j.1 _) (WithBot.coe_lt_coe.mpr j.2)
    let f : Polynomial Λ := Polynomial.X ^ d - gtail
    have hf_mon : f.Monic := (Polynomial.monic_X_pow d).sub_of_left hgtail_deg_lt
    have hf_deg : f.natDegree = d := by
      have hlt : gtail.natDegree < (Polynomial.X ^ d : Polynomial Λ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hle : gtail.natDegree ≤ d - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
            le_trans (Polynomial.natDegree_monomial_le _) (by have := j.2; omega)
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hf_eis : ∀ j < f.natDegree, (p : Λ) ∣ f.coeff j := by
      intro j hj
      rw [hf_deg] at hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (ne_of_lt hj), zero_sub,
        hgtail_coeff, dif_pos hj]
      exact ⟨-(lam ⟨j, hj⟩), by ring⟩
    have hf_c0 : ∃ u₀ : Λ, IsUnit u₀ ∧ f.coeff 0 = u₀ * (p : Λ) :=
      ⟨-(lam ⟨0, hd_pos⟩), hlam0_unit.neg, by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hd_pos.ne'.symm, zero_sub,
          hgtail_coeff, dif_pos hd_pos]; ring⟩
    obtain ⟨hdom_V, hdvr_V, hchar0_V, hcard_V⟩ :=
      eisenstein_adjoinRoot_isDVR (p : Λ) hp_irred qΛ hqΛ_unit hqΛ_p hfact_Λ f hf_mon
        (hf_deg ▸ hd_pos) hf_eis hf_c0
    have hf_eval : Polynomial.eval₂ φ π f = 0 := by
      simp only [f, gtail, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      rw [hπd_eq, hlam, Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_assoc]
    let Ψ : AdjoinRoot f →+* A := AdjoinRoot.lift φ π hf_eval
    have hΨ_surj : Function.Surjective Ψ := by
      intro x
      obtain ⟨c, hc⟩ := hrep_d x
      refine ⟨∑ j : Fin d, AdjoinRoot.of f (c j) * (AdjoinRoot.root f) ^ j.1, ?_⟩
      simp only [Ψ, map_sum, map_mul, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
      exact hc.symm
    exact ⟨AdjoinRoot f, inferInstance, hdom_V, hdvr_V, hchar0_V, Ψ, hΨ_surj,
      hcard_Λ.trans hcard_V⟩

end MO244099Part3

namespace MO244099Assembly

open OMA.S_mo_244099
open scoped Cardinal

universe u

/-- Every local Artinian principal ideal ring `(A, m)` is a quotient of a characteristic-0 DVR
`V : Type u` with `#(A ⧸ m) ^ ℵ₀ ≤ #V`. -/
lemma exists_dvr_lift_of_local_artinian_pir (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [IsPrincipalIdealRing A] :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (q : V →+* A), Function.Surjective q ∧
      Cardinal.mk (A ⧸ IsLocalRing.maximalIdeal A) ^ Cardinal.aleph0 ≤ Cardinal.mk V := by
  let m := IsLocalRing.maximalIdeal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have hch : CharP (A ⧸ m) (ringChar (A ⧸ m)) := ringChar.charP (A ⧸ m)
  rcases CharP.char_is_prime_or_zero (A ⧸ m) (ringChar (A ⧸ m)) with hp | h0
  · let : Fact (ringChar (A ⧸ m)).Prime := ⟨hp⟩
    exact MO244099Part3.exists_dvr_lift_of_charP A (ringChar (A ⧸ m))
  · have : CharP (A ⧸ m) 0 := h0 ▸ hch
    let : CharZero (A ⧸ m) := CharP.charP_to_charZero (A ⧸ m)
    exact MO244099Lift.exists_dvr_lift_of_charZero A

/-- Cardinality of a local Artinian principal ideal ring is at most `#(A ⧸ m) ^ ℵ₀`. -/
lemma local_artinian_pir_card_le (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [IsPrincipalIdealRing A] :
    Cardinal.mk A ≤ Cardinal.mk (A ⧸ IsLocalRing.maximalIdeal A) ^ Cardinal.aleph0 := by
  let m := IsLocalRing.maximalIdeal A
  let k := A ⧸ m
  let : Field k := Ideal.Quotient.field m
  obtain ⟨ϖ, hϖ⟩ := (IsPrincipalIdealRing.principal m).principal
  have hϖ_mem : ϖ ∈ m := by rw [hϖ]; exact Ideal.subset_span (Set.mem_singleton ϖ)
  have hϖ_nilp : ∃ N : ℕ, ϖ ^ N = 0 := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hjac : m = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    have hpow : ϖ ^ N ∈ m ^ N := Ideal.pow_mem_pow hϖ_mem N
    rw [hjac, hN] at hpow
    exact ⟨N, Ideal.mem_bot.mp hpow⟩
  obtain ⟨N, hN⟩ := hϖ_nilp
  let sec : k → A := fun a => Classical.choose (Ideal.Quotient.mk_surjective a)
  have hsec : ∀ a : k, Ideal.Quotient.mk m (sec a) = a := fun a =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective a)
  have hexp : ∀ (n : ℕ) (x : A),
      ∃ (c : ℕ → k) (y : A), x = (∑ j ∈ Finset.range n, sec (c j) * ϖ ^ j) + y * ϖ ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      exact ⟨fun _ => 0, x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨c, y, hxy⟩ := ih x
      let a : k := Ideal.Quotient.mk m y
      have hsub : y - sec a ∈ m :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hsec, sub_self])
      rw [hϖ, Ideal.mem_span_singleton] at hsub
      obtain ⟨y', hy'⟩ := hsub
      refine ⟨fun j => if j = n then a else c j, y', ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [if_pos rfl]
      have hsum : (∑ j ∈ Finset.range n, sec (if j = n then a else c j) * ϖ ^ j) =
          ∑ j ∈ Finset.range n, sec (c j) * ϖ ^ j :=
        Finset.sum_congr rfl fun j hj => by
          rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      rw [hsum, hxy, sub_eq_iff_eq_add.mp hy', pow_succ]
      ring
  let F : (Fin N → k) → A := fun f => ∑ j : Fin N, sec (f j) * ϖ ^ j.1
  have hF_surj : Function.Surjective F := by
    intro x
    obtain ⟨c, y, hxy⟩ := hexp N x
    refine ⟨fun j => c j.1, ?_⟩
    simp only [F]
    rw [hxy, hN, mul_zero, add_zero, Fin.sum_univ_eq_sum_range (fun j => sec (c j) * ϖ ^ j) N]
  have hle1 : Cardinal.mk A ≤ Cardinal.mk (Fin N → k) := Cardinal.mk_le_of_surjective hF_surj
  have hk_ne : Cardinal.mk k ≠ 0 := Cardinal.mk_ne_zero k
  calc Cardinal.mk A ≤ Cardinal.mk (Fin N → k) := hle1
    _ = Cardinal.mk k ^ (N : Cardinal) := by
        simp only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_fintype,
          Fintype.card_fin, Cardinal.lift_natCast]
    _ ≤ Cardinal.mk k ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left hk_ne (Cardinal.natCast_lt_aleph0 (n := N)).le

/-- Sufficiency direction for Artinian principal ideal rings with compatible residue cardinals. -/
theorem backward_artinian_pir (R : Type u) [CommRing R] [IsArtinianRing R]
    [IsPrincipalIdealRing R] (hCard : CompatibleResidueCardinals R) :
    IsQuotientOfDedekindDomain R := by
  by_cases hnt : Nontrivial R
  · let ι := MaximalSpectrum R
    have : Finite ι := inferInstance
    let : Fintype ι := Fintype.ofFinite ι
    have hne_ι : Nonempty ι := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal R
      exact ⟨⟨m, hm⟩⟩
    obtain ⟨N0, hN0⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
    let N : ℕ := N0 + 1
    have hN_ne : N ≠ 0 := Nat.succ_ne_zero N0
    have hN_bot : nilradical R ^ N = ⊥ := by
      rw [pow_succ, hN0, zero_mul, Ideal.zero_eq_bot]
    let e1 : R ≃+* ∀ i : ι, R ⧸ i.asIdeal ^ N :=
      (RingEquiv.quotientBot R).symm.trans
        ((Ideal.quotEquivOfEq hN_bot.symm).trans
          (IsArtinianRing.quotNilradicalPowEquivPi R N).toRingEquiv)
    let A : ι → Type u := fun i => R ⧸ i.asIdeal ^ N
    have hA_nt : ∀ i : ι, Nontrivial (A i) := fun i =>
      Ideal.Quotient.nontrivial_iff.mpr fun htop =>
        i.isMaximal.ne_top (eq_top_iff.mpr (htop.symm.trans_le (Ideal.pow_le_self hN_ne)))
    have hA_art : ∀ i : ι, IsArtinianRing (A i) := fun _ => inferInstance
    have hA_pir : ∀ i : ι, IsPrincipalIdealRing (A i) := fun i =>
      MO244099.isPrincipalIdealRing_of_surjective (Ideal.Quotient.mk _)
        Ideal.Quotient.mk_surjective
    let πi : ∀ i : ι, A i →+* R ⧸ i.asIdeal := fun i =>
      Ideal.Quotient.factor (Ideal.pow_le_self hN_ne)
    have hπi_surj : ∀ i : ι, Function.Surjective (πi i) := fun i y => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (i.asIdeal ^ N) r, rfl⟩
    have hπi_unit : ∀ (i : ι) (x : A i), IsUnit x ↔ πi i x ≠ 0 := by
      intro i x
      let : Field (R ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
      constructor
      · intro hx h0
        have hu : IsUnit (πi i x) := hx.map (πi i)
        rw [h0] at hu
        exact not_isUnit_zero hu
      · intro hne
        obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_ne_zero.mpr hne)
        obtain ⟨y, hy⟩ := hπi_surj i z
        let t : A i := 1 - x * y
        have hπt : πi i t = 0 := by
          simp only [t, map_sub, map_one, map_mul, hy, hz, sub_self]
        have htN : t ^ N = 0 := by
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective t
          rw [← hr] at hπt ⊢
          have hrm : r ∈ i.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hπt
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow hrm N
        have hgeom : ∀ k : ℕ, (1 - t) * (∑ j ∈ Finset.range k, t ^ j) = 1 - t ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ t k]; ring
        have hinv : x * (y * ∑ j ∈ Finset.range N, t ^ j) = 1 := by
          calc x * (y * ∑ j ∈ Finset.range N, t ^ j)
              = (1 - t) * (∑ j ∈ Finset.range N, t ^ j) := by simp only [t]; ring
            _ = 1 - t ^ N := hgeom N
            _ = 1 := by rw [htN, sub_zero]
        exact isUnit_iff_exists_inv.mpr ⟨_, hinv⟩
    let instLoc : ∀ i : ι, IsLocalRing (A i) := fun i => by
      have : Nontrivial (A i) := hA_nt i
      exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
        by_cases hx : πi i x = 0
        · right
          rw [hπi_unit i]
          have : Field (R ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
          simp [map_sub, map_one, hx]
        · left
          exact (hπi_unit i x).mpr hx
    have hker_eq : ∀ i : ι, RingHom.ker (πi i) = IsLocalRing.maximalIdeal (A i) := fun i => by
      ext x
      rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hπi_unit i x, not_not]
    let eRes : ∀ i : ι, (A i ⧸ IsLocalRing.maximalIdeal (A i)) ≃+* (R ⧸ i.asIdeal) := fun i =>
      (Ideal.quotEquivOfEq (hker_eq i).symm).trans
        ((πi i).quotientKerEquivOfSurjective (hπi_surj i))
    have hLift : ∀ i : ι,
        ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
          (_ : CharZero V) (q : V →+* A i), Function.Surjective q ∧
          Cardinal.mk (A i ⧸ IsLocalRing.maximalIdeal (A i)) ^ Cardinal.aleph0 ≤
            Cardinal.mk V := fun i => exists_dvr_lift_of_local_artinian_pir (A i)
    let V : ι → Type u := fun i => Classical.choose (hLift i)
    let h1 := fun i => Classical.choose_spec (hLift i)
    let instCR : ∀ i, CommRing (V i) := fun i => Classical.choose (h1 i)
    let h2 := fun i => Classical.choose_spec (h1 i)
    let instDom : ∀ i, IsDomain (V i) := fun i => Classical.choose (h2 i)
    let h3 := fun i => Classical.choose_spec (h2 i)
    let instDVR : ∀ i, IsDiscreteValuationRing (V i) := fun i => Classical.choose (h3 i)
    let h4 := fun i => Classical.choose_spec (h3 i)
    let instC0 : ∀ i, CharZero (V i) := fun i => Classical.choose (h4 i)
    let h5 := fun i => Classical.choose_spec (h4 i)
    let q : ∀ i, V i →+* A i := fun i => Classical.choose (h5 i)
    have hq : ∀ i, Function.Surjective (q i) := fun i => (Classical.choose_spec (h5 i)).1
    have hVcard : ∀ i,
        Cardinal.mk (A i ⧸ IsLocalRing.maximalIdeal (A i)) ^ Cardinal.aleph0 ≤
          Cardinal.mk (V i) := fun i => (Classical.choose_spec (h5 i)).2
    let i₀ : ι := Classical.arbitrary ι
    let T : Type u := ℕ → (R ⧸ i₀.asIdeal)
    have hT_card : Cardinal.mk T = Cardinal.mk (R ⧸ i₀.asIdeal) ^ Cardinal.aleph0 := by
      simp only [T, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
    have hT_unc : Cardinal.aleph0 < Cardinal.mk T := by
      rw [hT_card]
      let : Field (R ⧸ i₀.asIdeal) := Ideal.Quotient.field i₀.asIdeal
      have h2le : (2 : Cardinal.{u}) ≤ Cardinal.mk (R ⧸ i₀.asIdeal) := by
        have hinj : Function.Injective
            (fun b : Bool => if b then (1 : R ⧸ i₀.asIdeal) else 0) := by
          intro b₁ b₂ h
          cases b₁ <;> cases b₂ <;> simp_all
        have hle := Cardinal.mk_le_of_injective (f := fun b : ULift.{u} Bool =>
          if b.down then (1 : R ⧸ i₀.asIdeal) else 0) (fun a b h =>
            ULift.ext _ _ (hinj h))
        simpa [Cardinal.mk_uLift] using hle
      exact (Cardinal.cantor Cardinal.aleph0).trans_le (Cardinal.power_le_power_right h2le)
    have hTV : ∀ i : ι, Cardinal.mk T ≤ Cardinal.mk (V i) := by
      intro i
      calc Cardinal.mk T = Cardinal.mk (R ⧸ i₀.asIdeal) ^ Cardinal.aleph0 := hT_card
        _ = Cardinal.mk (R ⧸ i.asIdeal) ^ Cardinal.aleph0 :=
            hCard i₀.asIdeal i.asIdeal i₀.isMaximal i.isMaximal
        _ = Cardinal.mk (A i ⧸ IsLocalRing.maximalIdeal (A i)) ^ Cardinal.aleph0 := by
            rw [Cardinal.mk_congr (eRes i).toEquiv]
        _ ≤ Cardinal.mk (V i) := hVcard i
    have hAT : ∀ i : ι, Cardinal.mk (A i) ≤ Cardinal.mk T := by
      intro i
      calc Cardinal.mk (A i)
          ≤ Cardinal.mk (A i ⧸ IsLocalRing.maximalIdeal (A i)) ^ Cardinal.aleph0 :=
            local_artinian_pir_card_le (A i)
        _ = Cardinal.mk (R ⧸ i.asIdeal) ^ Cardinal.aleph0 := by
            rw [Cardinal.mk_congr (eRes i).toEquiv]
        _ = Cardinal.mk (R ⧸ i₀.asIdeal) ^ Cardinal.aleph0 :=
            hCard i.asIdeal i₀.asIdeal i.isMaximal i₀.isMaximal
        _ = Cardinal.mk T := hT_card.symm
    obtain ⟨D, hCR, hDD, I, ⟨e2⟩⟩ :=
      MO244099.exists_pid_quotient_of_dvrs A V q hq T hT_unc hTV hAT
    exact ⟨D, hCR, hDD, I, ⟨e2.trans e1.symm⟩⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    let D : Type u := ULift.{u} ℤ
    have hDD : IsDedekindDomain D :=
      MO244099.isDedekindDomain_of_ringEquiv (ULift.ringEquiv (R := ℤ)).symm
    have hsubQ : Subsingleton (D ⧸ (⊤ : Ideal D)) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr trivial⟩
    let eQ : (D ⧸ (⊤ : Ideal D)) ≃+* R := {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
    }
    exact ⟨D, inferInstance, hDD, ⊤, ⟨eQ⟩⟩

end MO244099Assembly

theorem OMA.solution : type_of% @OMA.S_mo_244099.main := fun R _ =>
  ⟨MO244099.forward_dir R, fun h => h.elim
    (fun hD => ⟨R, inferInstance, hD, ⊥, ⟨RingEquiv.quotientBot R⟩⟩)
    (fun ⟨hArt, hPIR, hCard⟩ => @MO244099Assembly.backward_artinian_pir R _ hArt hPIR hCard)⟩
