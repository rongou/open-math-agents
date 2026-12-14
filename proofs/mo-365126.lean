import OMAStatements.S_mo_365126
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.Algebra.CharP.Algebra

namespace OMA_mo_365126_Helpers

open OMA.S_mo_365126

private lemma exists_algHom_ne_zero_field
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [IsReduced A]
    {a : A} (ha : a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (x : A →ₐ[k] L), x a ≠ 0 := by
  have hnot : a ∉ nilradical A := by
    rw [mem_nilradical]
    intro hnil
    exact ha (IsReduced.eq_zero a hnil)
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot
  push Not at hnot
  rcases hnot with ⟨P, hP, haP⟩
  have : P.IsPrime := hP
  refine ⟨FractionRing (A ⧸ P), inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mkₐ k P), ?_⟩
  simp only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom',
    Ideal.Quotient.mkₐ_eq_mk]
  intro hzero
  have hzero' : (Ideal.Quotient.mk P) a = 0 :=
    (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))) (by simpa using hzero)
  exact haP (Ideal.Quotient.eq_zero_iff_mem.mp hzero')

private lemma exists_algHom_ne_zero_of_finiteType
    {k K A : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
    {a : A} (ha : a ≠ 0) :
    ∃ x : A →ₐ[k] K, x a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hnot : a ∉ (⊥ : Ideal A).radical := by
    change a ∉ nilradical A
    rw [mem_nilradical]
    exact fun h => ha (IsReduced.eq_zero a h)
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal,
    Ideal.mem_sInf] at hnot
  push Not at hnot
  obtain ⟨m, hm, ham⟩ := hnot
  have : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (A ⧸ m) := Module.finite_of_isArtinianRing k (A ⧸ m)
  let y : (A ⧸ m) →ₐ[k] K := IsAlgClosed.lift
  refine ⟨y.comp (Ideal.Quotient.mkₐ k m), fun hy => ham ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply y.injective
  exact hy.trans (map_zero y).symm

private lemma truncPolyMk_X_ne_zero (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    truncPolyMk k n Polynomial.X ≠ 0 := by
  intro h0
  rw [truncPolyMk, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hdeg : (Polynomial.X ^ n : Polynomial k).natDegree ≤ (Polynomial.X : Polynomial k).natDegree :=
    Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
  omega

private lemma truncPolyMk_X_pow (k : Type*) [Field k] (n : ℕ) :
    (truncPolyMk k n Polynomial.X) ^ n = 0 := by
  rw [← map_pow, truncPolyMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma truncPoly_algHom_map_X_eq_zero (k L : Type*) [Field k] [CommRing L] [Algebra k L]
    [IsReduced L] (n : ℕ) (x : TruncPoly k n →ₐ[k] L) :
    x (truncPolyMk k n Polynomial.X) = 0 := by
  apply IsReduced.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow, truncPolyMk_X_pow, map_zero]

private lemma truncPoly_algHom_ext {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    {f g : TruncPoly k n →ₐ[k] R}
    (h : f (truncPolyMk k n Polynomial.X) = g (truncPolyMk k n Polynomial.X)) :
    f = g := by
  have hcomp : f.comp (truncPolyMk k n) = g.comp (truncPolyMk k n) :=
    Polynomial.algHom_ext h
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simpa only [AlgHom.comp_apply, truncPolyMk, Ideal.Quotient.mkₐ_eq_mk] using
    AlgHom.congr_fun hcomp p

private lemma truncPolyTrivial_X (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    truncPolyTrivial k hn (truncPolyMk k n Polynomial.X) = 0 := by
  change (Algebra.ofId k (TruncPoly k n)) ((Polynomial.aeval (0 : k)) Polynomial.X) = 0
  rw [Polynomial.aeval_X, map_zero]

end OMA_mo_365126_Helpers

open OMA.S_mo_365126 OMA_mo_365126_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_365126.main := by
  refine ⟨?part1, ?part2, ?part3, ?part4a, ?part4b, ?part4c, ?part5⟩
  case part1 =>
    intro k _ A B _ _ _ _ _ φ ψ
    constructor
    · intro h L _ _ x
      rw [h]
    · intro h
      ext b
      apply sub_eq_zero.mp
      by_contra hb
      obtain ⟨L, _, _, x, hx⟩ := exists_algHom_ne_zero_field (k := k) hb
      apply hx
      have heq := AlgHom.congr_fun (h L x) b
      simp only [AlgHom.comp_apply] at heq
      rw [map_sub, heq, sub_self]
  case part2 =>
    intro k K _ _ _ _ A B _ _ _ _ _ _ φ ψ
    constructor
    · intro h x
      rw [h]
    · intro h
      ext b
      apply sub_eq_zero.mp
      by_contra hb
      obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (K := K) hb
      apply hx
      have heq := AlgHom.congr_fun (h x) b
      simp only [AlgHom.comp_apply] at heq
      rw [map_sub, heq, sub_self]
  case part3 =>
    intro k K _ _ _ _ A B _ _ _ _ _ _ φ
    have hvan : ∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ b ∈ RingHom.ker φ.toRingHom := by
      intro b
      change (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ φ b = 0
      constructor
      · intro h
        by_contra hne
        obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (K := K) hne
        exact hx (h x)
      · intro h x
        rw [h, map_zero]
    refine ⟨hvan, ?_⟩
    intro y
    constructor
    · intro hle b hb
      exact hle ((hvan b).mp hb)
    · intro h b hb
      exact h b ((hvan b).mpr hb)
  case part4a =>
    intro k _ p hp_prime _
    dsimp only
    constructor
    · intro heq
      have happ := AlgHom.congr_fun heq (truncPolyMk k p Polynomial.X)
      simp only [AlgHom.id_apply, truncPolyTrivial_X] at happ
      exact truncPolyMk_X_ne_zero k hp_prime.out.two_le happ
    · intro L _ _ x
      apply truncPoly_algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, truncPolyTrivial_X, map_zero]
      exact truncPoly_algHom_map_X_eq_zero k L p x
  case part4b =>
    intro k _
    dsimp only
    constructor
    · intro heq
      have happ := AlgHom.congr_fun heq Polynomial.X
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at happ
      exact truncPolyMk_X_ne_zero k (by omega) happ.symm
    · intro L _ _ x
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero]
      exact (truncPoly_algHom_map_X_eq_zero k L 2 x).symm
  case part4c =>
    intro k _ _
    have hempty : IsEmpty (FractionRing (Polynomial k) →ₐ[k] k) := by
      refine ⟨fun x => ?_⟩
      let z := x.comp (IsScalarTower.toAlgHom k (Polynomial k) (FractionRing (Polynomial k)))
      let a : k := z Polynomial.X
      have hz : z (Polynomial.X - Polynomial.C a) = 0 := by
        rw [map_sub, Polynomial.C_eq_algebraMap, z.commutes]
        exact sub_self a
      have hinj : Function.Injective z :=
        x.injective.comp (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))
      exact Polynomial.X_sub_C_ne_zero a (hinj (hz.trans (map_zero z).symm))
    refine ⟨hempty, ?_⟩
    let φ : Polynomial k →ₐ[k] FractionRing (Polynomial k) :=
      (Algebra.ofId k (FractionRing (Polynomial k))).comp (Polynomial.aeval (0 : k))
    let ψ : Polynomial k →ₐ[k] FractionRing (Polynomial k) :=
      IsScalarTower.toAlgHom k (Polynomial k) (FractionRing (Polynomial k))
    refine ⟨φ, ψ, ?_, fun x => hempty.elim x⟩
    intro heq
    have happ := AlgHom.congr_fun heq Polynomial.X
    simp only [φ, ψ, AlgHom.comp_apply, Polynomial.aeval_X, map_zero,
      IsScalarTower.coe_toAlgHom'] at happ
    exact Polynomial.X_ne_zero
      ((IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))
        (happ.symm.trans (map_zero _).symm))
  case part5 =>
    intro k _ _ p hp_prime _
    refine ⟨?law, ?bij, ?nsurj, ?ninj⟩
    case law =>
      intro R _ _ x y
      simp only [gaPointVal, AlgHom.comp_apply, frobGaComorphism, Polynomial.aeval_X, map_pow]
      rcases subsingleton_or_nontrivial R with hsub | hnontriv
      · exact Subsingleton.elim _ _
      · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
        exact (add_pow_char (x Polynomial.X) (y Polynomial.X) p).symm
    case bij =>
      have hbij : Function.Bijective (fun a : k => a ^ p) :=
        PerfectRing.bijective_frobenius (R := k) (p := p)
      constructor
      · intro x y heq
        apply Polynomial.algHom_ext
        apply hbij.1
        have happ := AlgHom.congr_fun heq Polynomial.X
        simpa only [AlgHom.comp_apply, frobGaComorphism, Polynomial.aeval_X, map_pow] using happ
      · intro y
        obtain ⟨a, ha⟩ := hbij.2 (y Polynomial.X)
        refine ⟨Polynomial.aeval a, ?_⟩
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, frobGaComorphism, Polynomial.aeval_X, map_pow, ha]
    case nsurj =>
      intro hsurj
      obtain ⟨q, hq⟩ := hsurj Polynomial.X
      have hcoeff : (frobGaComorphism k p q).coeff 1 = (Polynomial.X : Polynomial k).coeff 1 :=
        congr_arg (fun f => Polynomial.coeff f 1) hq
      rw [Polynomial.coeff_X_one] at hcoeff
      have hzero : (frobGaComorphism k p q).coeff 1 = 0 := by
        rw [frobGaComorphism]
        conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
          ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        apply Finset.sum_eq_zero
        intro i _
        have hpi : p * i ≠ 1 := by
          have hp2 : 2 ≤ p := hp_prime.out.two_le
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · simp
          · nlinarith
        simp [Ne.symm hpi]
      rw [hzero] at hcoeff
      exact zero_ne_one hcoeff
    case ninj =>
      intro hinj
      let x₀ : Polynomial k →ₐ[k] TruncPoly k p :=
        (Algebra.ofId k (TruncPoly k p)).comp (Polynomial.aeval (0 : k))
      let x₁ : Polynomial k →ₐ[k] TruncPoly k p := truncPolyMk k p
      have heq : x₀.comp (frobGaComorphism k p) = x₁.comp (frobGaComorphism k p) := by
        apply Polynomial.algHom_ext
        simp only [x₀, x₁, AlgHom.comp_apply, frobGaComorphism, Polynomial.aeval_X, map_pow, map_zero]
        rw [zero_pow hp_prime.out.ne_zero, truncPolyMk_X_pow]
      have hx : x₀ = x₁ := hinj heq
      have happ := AlgHom.congr_fun hx Polynomial.X
      simp only [x₀, x₁, AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at happ
      exact truncPolyMk_X_ne_zero k hp_prime.out.two_le happ.symm
