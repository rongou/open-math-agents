import OMAStatements.S_mo_331271
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.ZariskisMainTheorem

open AlgebraicGeometry CategoryTheory Order Set
open scoped nonZeroDivisors

universe u

namespace OMA.Mo331271

/-- A nonzero element killed by specialization can be added to a family whose
specialization is algebraically independent. -/
private theorem independent_cons {R B C : Type u} [CommRing R] [CommRing B] [IsDomain B]
    [CommRing C] [Algebra R B] [Algebra R C] (f : B →ₐ[R] C)
    {n : ℕ} {y : Fin n → B} {x : B} (hx : x ≠ 0) (hf : f x = 0)
    (hy : AlgebraicIndependent R (f ∘ y)) :
    AlgebraicIndependent R (Fin.cons x y) := by
  classical
  let e := MvPolynomial.finSuccEquiv R n
  let ev : Polynomial (MvPolynomial (Fin n) R) →+* B :=
    Polynomial.eval₂RingHom (MvPolynomial.aeval y).toRingHom x
  have he : ev.comp e.toRingEquiv.toRingHom = (MvPolynomial.aeval (Fin.cons x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev, e, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [ev, e, MvPolynomial.finSuccEquiv_X_zero]
      · simp [ev, e, MvPolynomial.finSuccEquiv_X_succ]
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  have hne : e p ≠ 0 := fun h ↦ hn (e.injective (h.trans (map_zero e).symm))
  obtain ⟨q, hq⟩ : Polynomial.X ^ (e p).natTrailingDegree ∣ e p :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  have hq0 : q.coeff 0 ≠ 0 := by
    intro hz
    have h := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
    apply h
    change (e p).coeff (e p).natTrailingDegree = 0
    calc
      (e p).coeff (e p).natTrailingDegree = (q * Polynomial.X ^ (e p).natTrailingDegree).coeff (e p).natTrailingDegree :=
        congrArg (Polynomial.coeff · (e p).natTrailingDegree) (hq.trans (mul_comm _ _))
      _ = 0 := by simpa only [Polynomial.coeff_mul_X_pow', le_refl, if_true, Nat.sub_self] using hz
  have hv : ev (e p) = 0 := by
    simpa using (DFunLike.congr_fun he p).trans hp
  have hvq : ev q = 0 := by
    rw [hq, map_mul, map_pow] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by simpa [ev] using hx))
  have hr : f ((MvPolynomial.aeval y) (q.coeff 0)) = 0 := by
    have hh := congrArg f hvq
    change f.toRingHom (Polynomial.eval₂ (MvPolynomial.aeval y).toRingHom x q) = f.toRingHom 0 at hh
    rw [Polynomial.hom_eval₂ q _ f.toRingHom, show f.toRingHom x = 0 from hf, Polynomial.eval₂_at_zero, RingHom.comp_apply, map_zero] at hh
    exact hh
  exact hq0 ((algebraicIndependent_iff.mp hy) _ (by
    change MvPolynomial.aeval (fun i ↦ f (y i)) (q.coeff 0) = 0
    rwa [← MvPolynomial.comp_aeval, AlgHom.comp_apply]))

/-- Over a PID, divide a relation by a generator of its coefficient ideal
before reducing it modulo a proper ideal. -/
private theorem independent_of_reduction {R B C : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing B] [IsDomain B] [CommRing C] [Algebra R B]
    (hRB : Function.Injective (algebraMap R B)) (I : Ideal R) (hI : I ≠ ⊤)
    [Algebra (R ⧸ I) C] (f : B →+* C)
    (hf : (algebraMap (R ⧸ I) C).comp (Ideal.Quotient.mk I) = f.comp (algebraMap R B))
    {ι : Type} {y : ι → B} (hy : AlgebraicIndependent (R ⧸ I) (f ∘ y)) :
    AlgebraicIndependent R y := by
  classical
  rw [algebraicIndependent_iff] at hy ⊢
  intro p hp
  by_contra hne
  let J : Ideal R := Ideal.span (range fun m ↦ p.coeff m)
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  change J = Ideal.span {a} at ha
  have hdiv (m) : a ∣ p.coeff m := by
    apply Ideal.mem_span_singleton.mp
    rw [← ha]
    exact Ideal.subset_span (mem_range_self m)
  obtain ⟨q, hq⟩ := (MvPolynomial.C_dvd_iff_dvd_coeff a p).mpr hdiv
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    simp [hq, h]
  have hq0 : MvPolynomial.aeval y q = 0 := by
    rw [hq, map_mul, MvPolynomial.aeval_C] at hp
    exact (mul_eq_zero.mp hp).resolve_left (fun h ↦ ha0 (hRB (h.trans (map_zero _).symm)))
  have hred : MvPolynomial.map (Ideal.Quotient.mk I) q = 0 := by
    apply hy
    have h := congrArg f hq0
    rwa [map_zero, MvPolynomial.map_aeval, ← hf, ← MvPolynomial.eval₂Hom_map_hom,
      ← MvPolynomial.aeval_eq_eval₂Hom] at h
  have hle : J ≤ Ideal.span {a} * I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change p.coeff m ∈ Ideal.span {a} * I
    rw [hq, MvPolynomial.coeff_C_mul]
    apply Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← MvPolynomial.coeff_map, hred, MvPolynomial.coeff_zero]
  have haJ : a ∈ J := by rw [ha]; exact Ideal.mem_span_singleton_self a
  obtain ⟨b, hb, hab⟩ := Ideal.mem_span_singleton_mul.mp (hle haJ)
  have : b = 1 := mul_left_cancel₀ ha0 (by simpa using hab)
  exact hI (Ideal.eq_top_of_isUnit_mem I (this ▸ hb) isUnit_one)

/-- Passing to the quotient by the first prime preserves all the steps of a chain. -/
private noncomputable def quotientSeries {B : Type u} [CommRing B]
    (s : LTSeries (PrimeSpectrum B)) : LTSeries (PrimeSpectrum (B ⧸ s.head.asIdeal)) where
  length := s.length
  toFun i := s.head.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus.symm ⟨s i, s.head_le i⟩
  step i := s.head.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus.symm.strictMono (s.step i)

private theorem quotientSeries_last_comap {B : Type u} [CommRing B]
    (s : LTSeries (PrimeSpectrum B)) :
    (quotientSeries s).last.asIdeal.comap (Ideal.Quotient.mk s.head.asIdeal) =
      s.last.asIdeal := by
  exact congrArg (fun p : PrimeSpectrum.zeroLocus (R := B) s.head.asIdeal ↦ p.1.asIdeal)
    (s.head.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus.apply_symm_apply
      ⟨s.last, s.head_le_last⟩)

private theorem lift_family {B C : Type u} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : Function.Surjective f) {n : ℕ} (y : Fin n → C) :
    ∃ z : Fin n → B, f ∘ z = y := by
  choose z hz using fun i ↦ hf (y i)
  exact ⟨z, funext hz⟩

/-- Each strict inclusion gives an independent element, except for the possible
transition from a prime over zero to a prime over a nonzero ideal of the PID. -/
private theorem independent_of_chain (n : ℕ) :
    ∀ {R B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      [CommRing B] [IsDomain B] [Algebra R B],
      Function.Injective (algebraMap R B) →
      ∀ (s : LTSeries (PrimeSpectrum B)), s.length = n →
      ∃ m : ℕ, (if s.last.asIdeal.comap (algebraMap R B) = ⊥ then n else n - 1) ≤ m ∧
        ∃ y : Fin m → B, AlgebraicIndependent R y := by
  classical
  induction n with
  | zero =>
    intro R B _ _ _ _ _ _ hRB s hs
    exact ⟨0, by split <;> simp, Fin.elim0, algebraicIndependent_empty_type_iff.mpr hRB⟩
  | succ n ih =>
    intro R B _ _ _ _ _ _ hRB s hs
    have hpos : s.length ≠ 0 := by simp [hs]
    let t : LTSeries (PrimeSpectrum B) := s.tail hpos
    let P := t.head.asIdeal
    let Q := P.comap (algebraMap R B)
    let T := quotientSeries t
    have hT : T.length = n := by simp [T, quotientSeries, t, hs]
    have hlast : T.last.asIdeal.comap (Ideal.Quotient.mk P) = s.last.asIdeal := by
      simpa [T, P, t] using quotientSeries_last_comap t
    have hP : P.IsPrime := t.head.isPrime
    have hQ : Q.IsPrime := hP.comap _
    have hPne : P ≠ ⊥ := by
      have hlt : s.head < t.head := by
        rw [RelSeries.head_tail]
        change s 0 < s 1
        apply s.strictMono
        have hone : 1 < s.length + 1 := by omega
        rw [Fin.one_eq_mk_of_lt hone]
        exact Nat.zero_lt_succ 0
      apply ne_of_gt
      exact bot_le.trans_lt (show s.head.asIdeal < P from hlt)
    by_cases hQ0 : Q = ⊥
    · let g : B →ₐ[R] (B ⧸ P) := Ideal.Quotient.mkₐ R P
      have hR' : Function.Injective (algebraMap R (B ⧸ P)) := by
        apply (RingHom.injective_iff_ker_eq_bot _).mpr
        change RingHom.ker ((Ideal.Quotient.mk P).comp (algebraMap R B)) = ⊥
        rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker]
        exact hQ0
      obtain ⟨m, hm, y, hy⟩ := ih hR' T hT
      obtain ⟨z, hz⟩ := lift_family g.toRingHom Ideal.Quotient.mk_surjective y
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
      refine ⟨m + 1, ?_, Fin.cons x z, independent_cons g hx0
        (Ideal.Quotient.eq_zero_iff_mem.mpr hxP) (hz.symm ▸ hy)⟩
      have hc : T.last.asIdeal.comap (algebraMap R (B ⧸ P)) =
          s.last.asIdeal.comap (algebraMap R B) := by
        change T.last.asIdeal.comap ((Ideal.Quotient.mk P).comp (algebraMap R B)) = _
        rw [← Ideal.comap_comap, hlast]
      rw [hc] at hm
      by_cases hb : s.last.asIdeal.comap (algebraMap R B) = ⊥ <;>
        simp [hb] at hm ⊢ <;> omega
    · have hQmax : Q.IsMaximal := hQ.isMaximal_of_ne_bot hQ0
      let : Field (R ⧸ Q) := Ideal.Quotient.field Q
      let : Algebra (R ⧸ Q) (B ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap le_rfl
      have hR' : Function.Injective (algebraMap (R ⧸ Q) (B ⧸ P)) :=
        (algebraMap (R ⧸ Q) (B ⧸ P)).injective
      obtain ⟨m, hm, y, hy⟩ := ih hR' T hT
      obtain ⟨z, hz⟩ := lift_family (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective y
      have hlast0 : s.last.asIdeal.comap (algebraMap R B) ≠ ⊥ := by
        intro h
        have ht : P ≤ s.last.asIdeal := by simpa [P, t] using t.head_le_last
        exact hQ0 (le_bot_iff.mp (h ▸ Ideal.comap_mono ht))
      have hc : T.last.asIdeal.comap (algebraMap (R ⧸ Q) (B ⧸ P)) = ⊥ :=
        Ideal.eq_bot_of_prime _
      refine ⟨m, by simpa [hlast0, hc] using hm, z, ?_⟩
      exact independent_of_reduction hRB Q hQmax.ne_top (Ideal.Quotient.mk P) rfl (hz.symm ▸ hy)

private theorem dim_le_of_integral {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (hinj : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro s
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  let P : s.head.asIdeal.primesOver A := Classical.choice inferInstance
  have := P.property.1
  have := P.property.2
  obtain ⟨t, ht, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp s P.val
  exact le_iSup_of_le t (by rw [ht])

private theorem family_size_le {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] {n r : ℕ} {x : Fin n → A} (hx : AlgebraicIndependent R x)
    (y : Fin r → A) [Algebra.IsAlgebraic (Algebra.adjoin R (range y)) A] : n ≤ r := by
  have hr : Cardinal.mk (range y) ≤ (r : Cardinal.{u}) := by
    simpa using (Cardinal.mk_range_le_lift (f := y))
  have h := hx.lift_cardinalMk_le_trdeg.trans <| Cardinal.lift_le.mpr
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk R (range y)).trans hr)
  simpa using h

private theorem field_family_le_dim {k A : Type u} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {n : ℕ} {x : Fin n → A}
    (hx : AlgebraicIndependent k x) : (n : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨r, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k A
  let y : Fin r → A := fun i ↦ g (MvPolynomial.X i)
  let : Algebra (MvPolynomial (Fin r) k) A := g.toRingHom.toAlgebra
  have hgalg : Algebra.IsIntegral (MvPolynomial (Fin r) k) A :=
    algebraMap_isIntegral_iff.mp hgint
  let B := Algebra.adjoin k (range y)
  let g' : MvPolynomial (Fin r) k →+* B :=
    (MvPolynomial.aeval fun i ↦ ⟨y i, Algebra.subset_adjoin (mem_range_self i)⟩).toRingHom
  have hg' : (algebraMap B A).comp g' = g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap B A (MvPolynomial.aeval _ (MvPolynomial.C a)) = g (MvPolynomial.C a)
      simp [← IsScalarTower.algebraMap_apply]
    · intro i
      change algebraMap B A (MvPolynomial.aeval _ (MvPolynomial.X i)) = g (MvPolynomial.X i)
      simp [y]
  have : Algebra.IsIntegral B A :=
    algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.tower_top _ _ (hg'.symm ▸ hgint))
  have : Algebra.IsAlgebraic B A := Algebra.IsIntegral.isAlgebraic
  have hnr := family_size_le hx y
  have hdim := dim_le_of_integral (R := MvPolynomial (Fin r) k) (A := A) hginj
  refine le_trans ?_ hdim
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simpa using hnr

private theorem dim_le_field_of_injective {k B A : Type u} [Field k] [CommRing B] [IsDomain B]
    [CommRing A] [IsDomain A] [Algebra k B] [Algebra k A] [Algebra.FiniteType k A]
    (g : B →ₐ[k] A) (hg : Function.Injective g) : ringKrullDim B ≤ ringKrullDim A := by
  unfold ringKrullDim at ⊢
  rw [Order.krullDim]
  apply iSup_le
  intro s
  obtain ⟨m, hm, y, hy⟩ := independent_of_chain s.length (algebraMap k B).injective s rfl
  have hlast : s.last.asIdeal.comap (algebraMap k B) = ⊥ := Ideal.eq_bot_of_prime _
  rw [if_pos hlast] at hm
  exact (Nat.cast_le.mpr hm).trans (field_family_le_dim (hy.map' hg))

private theorem quasiFinite_at_of_finite {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (P : Ideal A) [P.IsPrime] :
    Algebra.QuasiFiniteAt R P :=
  Algebra.QuasiFinite.of_isLocalization P.primeCompl

/-- A finite type domain with a nonempty fiber over a nonzero prime of the PID
has dimension at least one more than the size of any independent family over the PID. -/
private theorem family_succ_le_dim {R A : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A]
    (hRA : Function.Injective (algebraMap R A)) (P : Ideal A) [P.IsPrime]
    (hp : P.under R ≠ ⊥) {n : ℕ} {x : Fin n → A} (hx : AlgebraicIndependent R x) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
  let p := P.under R
  have hpmax : p.IsMaximal := (show p.IsPrime from inferInstance).isMaximal_of_ne_bot hp
  let J := p.map (algebraMap R A)
  have hJP : J ≤ P := Ideal.map_comap_le
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hJP
  let Q := A ⧸ J
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hJ
  let k := R ⧸ p
  let : Field k := Ideal.Quotient.field p
  let : Algebra k Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R k Q := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType R Q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R J) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k Q := Algebra.FiniteType.of_restrictScalars_finiteType R k Q
  obtain ⟨r, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k Q
  obtain ⟨y, hy⟩ := lift_family (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (fun i ↦ g (MvPolynomial.X i))
  let B := Algebra.adjoin R (range y)
  let g' : MvPolynomial (Fin r) R →+* B :=
    (MvPolynomial.aeval fun i ↦ ⟨y i, Algebra.subset_adjoin (mem_range_self i)⟩).toRingHom
  let f := MvPolynomial.map (Ideal.Quotient.mk p) (σ := Fin r)
  have hfint : f.IsIntegral :=
    RingHom.isIntegral_of_surjective _ (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  have hcomp : (algebraMap B Q).comp g' = g.toRingHom.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap B Q (MvPolynomial.aeval _ (MvPolynomial.C a)) =
        g (f (MvPolynomial.C a))
      rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
      rw [MvPolynomial.map_C]
      exact (g.commutes ((Ideal.Quotient.mk p) a)).symm
    · intro i
      change algebraMap B Q (MvPolynomial.aeval _ (MvPolynomial.X i)) =
        g (f (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact congrFun hy i
  have hBint : Algebra.IsIntegral B Q := by
    apply algebraMap_isIntegral_iff.mp
    exact RingHom.IsIntegral.tower_top _ _ (hcomp.symm ▸ hfint.trans _ _ hgint)
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType R B A
  have : Algebra.FiniteType B Q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B J) Ideal.Quotient.mk_surjective
  have : Module.Finite B Q := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hBint, inferInstance⟩
  have hJmap : J ≤ (P.under B).map (algebraMap B A) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change algebraMap R B a ∈ Ideal.comap (algebraMap B A) (Ideal.map (algebraMap B A) (P.under B))
    exact Ideal.le_comap_map (show algebraMap R A a ∈ P from ha)
  let L := (P.under B).map (algebraMap B A)
  have : Module.Finite B (A ⧸ L) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ B hJmap).toLinearMap
      (Ideal.Quotient.factor_surjective hJmap)
  have : (P.map (Ideal.Quotient.mk L)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime Ideal.map_comap_le
  have : Algebra.WeaklyQuasiFiniteAt B P :=
    quasiFinite_at_of_finite (R := B) (P.map (Ideal.Quotient.mk L))
  obtain ⟨s, hs, hsint, hsa⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := B) P)
  have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ P.zero_mem)
  have : Algebra.IsAlgebraic B A := by
    constructor
    intro a
    obtain ⟨e, he⟩ := hsa a
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e hs0))
      (hsint.isAlgebraic.pow e) he.isAlgebraic
  have hnr := family_size_le hx y
  let : Algebra (MvPolynomial (Fin r) k) Q := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin r) k) Q :=
    algebraMap_isIntegral_iff.mp hgint
  have hrdim : (r : WithBot ℕ∞) ≤ ringKrullDim Q := by
    refine le_trans ?_ (dim_le_of_integral (R := MvPolynomial (Fin r) k) (A := Q) hginj)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal p
  change p = Ideal.span {a} at ha
  have ha0 : a ≠ 0 := fun h ↦ hp (by simpa [h] using ha)
  have hspan : J = Ideal.span {algebraMap R A a} := by
    change p.map (algebraMap R A) = _
    rw [ha, Ideal.map_span, Set.image_singleton]
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans (add_le_add_left ((Nat.cast_le.mpr hnr).trans hrdim) 1) ?_
  change ringKrullDim (A ⧸ J) + 1 ≤ ringKrullDim A
  rw [hspan]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (fun h ↦ ha0 (hRA (h.trans (map_zero _).symm))))

private noncomputable def baseSections {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

private def restrictSections (X : Scheme.{u}) (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

private theorem chart_finiteType {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    ((restrictSections X U).comp (baseSections f)).FiniteType := by
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.FiniteType
  rw [Category.assoc]
  exact (LocallyOfFiniteType.finiteType_appLE (f := f) (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of R)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)

private theorem chart_dim_le {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem sections_dim_le_of_field_factor {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]
    (φ : R →+* k) (ψ : k →+* Γ(X, ⊤)) (hφψ : ψ.comp φ = baseSections f) :
    ringKrullDim Γ(X, ⊤) ≤ topologicalKrullDim X := by
  let x : X := Classical.choice inferInstance
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let g := restrictSections X U
  let : Algebra k Γ(X, ⊤) := ψ.toAlgebra
  let : Algebra k Γ(X, U) := (g.comp ψ).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := by
    apply RingHom.FiniteType.of_comp_finiteType (f := φ)
    rw [RingHom.comp_assoc, hφψ]
    exact chart_finiteType f hU
  let g' : Γ(X, ⊤) →ₐ[k] Γ(X, U) := ⟨g, fun _ ↦ rfl⟩
  exact (dim_le_field_of_injective g'
    (map_injective_of_isIntegral X (homOfLE le_top))).trans (chart_dim_le hU)

private theorem sections_dim_le {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] :
    ringKrullDim Γ(X, ⊤) ≤ topologicalKrullDim X := by
  classical
  let B := Γ(X, ⊤)
  let b := baseSections f
  by_cases hb : Function.Injective b
  · by_cases hu : ∀ r : R, r ≠ 0 → IsUnit (b r)
    · let ψ : FractionRing R →+* B := IsLocalization.lift (M := R⁰) (g := b)
        (fun r ↦ hu r (nonZeroDivisors.coe_ne_zero r))
      exact sections_dim_le_of_field_factor f (algebraMap R (FractionRing R)) ψ
        (IsLocalization.lift_comp _)
    · push Not at hu
      obtain ⟨r, hr0, hr⟩ := hu
      have hgerm : ¬ ∀ (x : X) (hx : x ∈ (⊤ : X.Opens)),
          IsUnit (X.presheaf.germ ⊤ x hx (b r)) :=
        fun h ↦ hr (X.toRingedSpace.isUnit_of_isUnit_germ ⊤ (b r) h)
      push Not at hgerm
      obtain ⟨x, hx, hnx⟩ := hgerm
      obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset hx
      have : Nonempty U := ⟨⟨x, hxU⟩⟩
      let A := Γ(X, U)
      let g := restrictSections X U
      have hg : Function.Injective g := map_injective_of_isIntegral X (homOfLE le_top)
      let : Algebra R B := b.toAlgebra
      let : Algebra R A := (g.comp b).toAlgebra
      have : Algebra.FiniteType R A := chart_finiteType f hU
      let g' : B →ₐ[R] A := ⟨g, fun _ ↦ rfl⟩
      have hrA : ¬ IsUnit (algebraMap R A r) := by
        intro h
        apply hnx
        have hh := h.map (X.presheaf.germ U x hxU).hom
        change IsUnit (X.presheaf.germ U x hxU
          (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (b r))) at hh
        rwa [TopCat.Presheaf.germ_res_apply] at hh
      obtain ⟨P, hmax, hP⟩ := Ideal.exists_le_maximal
        (Ideal.span {algebraMap R A r}) (fun h ↦ hrA (Ideal.span_singleton_eq_top.mp h))
      have : P.IsPrime := hmax.isPrime
      have hp : P.under R ≠ ⊥ := by
        intro h
        have hrP : r ∈ P.under R := hP (Ideal.mem_span_singleton_self _)
        rw [h, Ideal.mem_bot] at hrP
        exact hr0 hrP
      refine le_trans ?_ (chart_dim_le hU)
      unfold ringKrullDim at ⊢
      rw [Order.krullDim]
      apply iSup_le
      intro s
      obtain ⟨m, hm, y, hy⟩ := independent_of_chain s.length hb s rfl
      have hsm : s.length ≤ m + 1 := by split at hm <;> omega
      exact (Nat.cast_le.mpr hsm).trans (family_succ_le_dim (hg.comp hb) P hp (hy.map' (f := g') hg))
  · let I := RingHom.ker b
    have hI : I.IsMaximal :=
      (RingHom.ker_isPrime b).isMaximal_of_ne_bot (fun h ↦
        hb ((RingHom.injective_iff_ker_eq_bot b).mpr h))
    let : Field (R ⧸ I) := Ideal.Quotient.field I
    exact sections_dim_le_of_field_factor f (Ideal.Quotient.mk I) b.kerLift rfl

end OMA.Mo331271

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331271.main) := by
  rintro ⟨R, hR, hD, hPID, -, X, hX, f, hf, hdim⟩
  exact (not_lt_of_ge (OMA.Mo331271.sections_dim_le f)) hdim
