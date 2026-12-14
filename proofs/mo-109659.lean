import OMAStatements.S_mo_109659
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Submodule

/- Crux. For every characteristic-zero discrete valuation ring A, every irreducible
t : A, and every x in the maximal-ideal completion of A that is algebraic over A,
there are a,c,d : A, n : ℕ, q : A[X], and y in the completion such that n > 0,
x = a + t ^ n * y in the completion, d is a unit in A, and
(C c + C d * X + C t * q)(y) = 0 in the completion. -/

open OMA.S_mo_109659 Polynomial IsLocalRing
open scoped Ring

noncomputable section

private theorem algebraic_inv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {x : B} (hx : IsAlgebraic A x) (hu : IsUnit x) :
    IsAlgebraic A x⁻¹ʳ := by
  obtain ⟨f, hf, he⟩ := hx
  letI := hu.invertible
  refine ⟨f.reverse, mt reverse_eq_zero.mp hf, ?_⟩
  rw [Ring.inverse_invertible, aeval_def, eval₂_reverse_eq_zero_iff]
  exact he

private theorem integral_over_algebraic {A B S : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [CommRing S] [Algebra A B] [Algebra B S] [Algebra A S]
    [IsScalarTower A B S] [Algebra.IsAlgebraic A B] {x : S} (hx : IsIntegral B x) :
    IsAlgebraic A x := by
  classical
  obtain ⟨f, hf, he⟩ := hx
  obtain ⟨r, hr, hcoeff⟩ := Algebra.IsAlgebraic.exists_integral_multiples A
    (f.support.image f.coeff)
  let g := f.scaleRoots (algebraMap A B r)
  have hg : ∀ i, IsIntegral A (g.coeff i) := by
    intro i
    by_cases hi : i < f.natDegree
    · by_cases hc : f.coeff i = 0
      · simpa [g, hc] using (isIntegral_zero : IsIntegral A (0 : B))
      have hv := hcoeff (f.coeff i) (Finset.mem_image.mpr
        ⟨i, mem_support_iff.mpr hc, rfl⟩)
      have hp : f.natDegree - i = (f.natDegree - i - 1) + 1 := by omega
      rw [show g.coeff i = f.coeff i * algebraMap A B r ^ (f.natDegree - i) from
        coeff_scaleRoots _ _ _, hp, pow_succ]
      simpa only [Algebra.smul_def, map_pow, mul_assoc, mul_comm, mul_left_comm] using
        hv.smul (r ^ (f.natDegree - i - 1))
    · rcases eq_or_lt_of_le (Nat.le_of_not_gt hi) with hi' | hi'
      · subst i
        simpa [g, coeff_scaleRoots_natDegree, hf] using (isIntegral_one : IsIntegral A (1 : B))
      · simpa [g, coeff_eq_zero_of_natDegree_lt hi'] using
          (isIntegral_zero : IsIntegral A (0 : B))
  let D := integralClosure A B
  let q : D[X] := g.toSubring D.toSubring (fun b hb => by
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hb
    exact hg i)
  have hq : q.map D.toSubring.subtype = g := Polynomial.map_toSubring g D.toSubring _
  apply IsAlgebraic.iff_exists_smul_integral.mpr
  refine ⟨r, hr, isIntegral_trans (A := D) _ ⟨q, ?_, ?_⟩⟩
  · apply ((show Function.Injective D.toSubring.subtype from Subtype.val_injective).monic_map_iff).mpr
    rw [hq, monic_scaleRoots_iff]
    exact hf
  · change aeval (r • x) q = 0
    rw [← aeval_map_algebraMap B]
    change aeval (r • x) (q.map D.toSubring.subtype) = 0
    rw [hq]
    simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply A B S] using
      (scaleRoots_aeval_eq_zero (r := algebraMap A B r) he)

private theorem complete_henselian {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] : HenselianLocalRing A := by
  refine ⟨fun f hf a ha hd => ?_⟩
  exact HenselianRing.is_henselian f hf a ha (hd.map (Ideal.Quotient.mk _))

private theorem sub_local {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] :
    IsLocalHom (algebraMap (algebraicPart A) (completionOfLocal A)) := by
  constructor
  intro x hx
  let z : algebraicPart A := ⟨(x.1)⁻¹ʳ, algebraic_inv x.2 hx⟩
  exact isUnit_iff_exists_inv.mpr ⟨z, Subtype.ext (Ring.mul_inverse_cancel _ hx)⟩

private theorem part_henselian {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    (fg : (maximalIdeal A).FG) :
    Nonempty (HenselianLocalRing (algebraicPart A)) := by
  letI : IsLocalRing (completionOfLocal A) := AdicCompletion.isLocalRing_of_fg fg
  letI : IsAdicComplete (maximalIdeal (completionOfLocal A)) (completionOfLocal A) :=
    AdicCompletion.isAdicComplete_of_fg fg
  letI : HenselianLocalRing (completionOfLocal A) := complete_henselian
  let ι := algebraMap (algebraicPart A) (completionOfLocal A)
  letI : IsLocalHom ι := sub_local
  letI : IsLocalRing (algebraicPart A) := ι.domain_isLocalRing
  refine ⟨⟨fun f hf a ha hd => ?_⟩⟩
  have hm : ∀ z, ι z ∈ maximalIdeal (completionOfLocal A) ↔ z ∈ maximalIdeal (algebraicPart A) := by
    intro z
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  obtain ⟨x, hx, hxa⟩ := HenselianLocalRing.is_henselian (f.map ι) (hf.map _) (ι a)
    (by simpa only [eval_map, eval₂_at_apply] using (hm _).2 ha)
    (by simpa only [derivative_map, eval_map, eval₂_at_apply] using hd.map ι)
  have hi : IsIntegral (algebraicPart A) x := ⟨f, hf, by
    simpa only [IsRoot.def, eval_map, aeval_def] using hx⟩
  let y : algebraicPart A := ⟨x, integral_over_algebraic hi⟩
  refine ⟨y, ?_, (hm _).1 (by rw [map_sub]; exact hxa)⟩
  apply Subtype.ext
  change ι (f.eval y) = ι 0
  rw [← eval₂_at_apply, ← eval_map, map_zero]
  exact hx

private theorem part_local_map {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    (fg : (maximalIdeal A).FG) : IsLocalHom (algebraMap A (algebraicPart A)) := by
  letI : IsLocalHom (algebraMap A (completionOfLocal A)) :=
    AdicCompletion.algebraMap_isLocalHom_of_fg fg
  let ι := algebraMap (algebraicPart A) (completionOfLocal A)
  haveI : IsLocalHom (ι.comp (algebraMap A (algebraicPart A))) := by
    rw [← IsScalarTower.algebraMap_eq A (algebraicPart A) (completionOfLocal A)]
    infer_instance
  exact isLocalHom_of_comp _ ι

private theorem first_part {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    (fg : (maximalIdeal A).FG) :
    ∃ (_ : HenselianLocalRing (algebraicPart A)),
        IsLocalHom (algebraMap A (algebraicPart A)) ∧
        Nonempty (ResidueField A ≃+* ResidueField (algebraicPart A)) := by
  obtain ⟨h⟩ := part_henselian fg
  letI := h
  letI := part_local_map fg
  letI : IsLocalRing (completionOfLocal A) := AdicCompletion.isLocalRing_of_fg fg
  letI : IsLocalHom (algebraMap A (completionOfLocal A)) :=
    AdicCompletion.algebraMap_isLocalHom_of_fg fg
  letI : IsLocalHom (algebraMap (algebraicPart A) (completionOfLocal A)) := sub_local
  refine ⟨h, inferInstance, ⟨RingEquiv.ofBijective (ResidueField.map (algebraMap A _))
    ⟨RingHom.injective _, ?_⟩⟩⟩
  intro y
  obtain ⟨a, ha⟩ := (AdicCompletion.residueField_map_bijective_of_fg fg).2
    (ResidueField.map (algebraMap (algebraicPart A) (completionOfLocal A)) y)
  refine ⟨a, (ResidueField.map (algebraMap (algebraicPart A) (completionOfLocal A))).injective ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective a
  simpa only [ResidueField.map_residue, ← IsScalarTower.algebraMap_apply] using ha

section DVR

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

private abbrev inc (A : Type*) [CommRing A] [IsLocalRing A] :=
  algebraMap A (completionOfLocal A)

private theorem completion_dvd_iff {t : A} (ht : Irreducible t) (n : ℕ)
    (x : completionOfLocal A) :
    inc A t ^ n ∣ x ↔ AdicCompletion.evalₐ (maximalIdeal A) n x = 0 := by
  rw [← Ideal.mem_span_singleton, ← map_pow, ← Set.image_singleton, ← Ideal.map_span,
    ← Ideal.span_singleton_pow, ← ht.maximalIdeal_eq, ← Submodule.restrictScalars_mem A,
    ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    LinearMap.mem_ker]
  change _ ↔ Ideal.quotientEquivAlgOfEq A (by simp)
    (AdicCompletion.eval (maximalIdeal A) A n x) = 0
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).symm

private theorem eval_inc (n : ℕ) (a : A) :
    AdicCompletion.evalₐ (maximalIdeal A) n (inc A a) =
      Ideal.Quotient.mk (maximalIdeal A ^ n) a :=
  AdicCompletion.evalₐ_of _ _ _

private theorem completion_approx {t : A} (ht : Irreducible t) (n : ℕ)
    (x : completionOfLocal A) :
    ∃ a : A, inc A t ^ n ∣ x - inc A a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
  exact ⟨a, (completion_dvd_iff ht n _).2 (by
    rw [map_sub, eval_inc, ha, sub_self])⟩

private theorem completion_dvd_inc {t a : A} (ht : Irreducible t) (n : ℕ) :
    inc A t ^ n ∣ inc A a ↔ t ^ n ∣ a := by
  rw [completion_dvd_iff ht, eval_inc, Ideal.Quotient.eq_zero_iff_mem,
    ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem completion_factor {t : A} (ht : Irreducible t) {x : completionOfLocal A}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : (completionOfLocal A)ˣ, x = inc A t ^ n * u := by
  classical
  have h : ∃ n, ¬ inc A t ^ n ∣ x := by
    by_contra! hn
    apply hx
    exact AdicCompletion.ext_evalₐ (fun n => by
      rw [map_zero]
      exact (completion_dvd_iff ht n x).1 (hn n))
  let n := Nat.find h
  have hn : ¬ inc A t ^ n ∣ x := Nat.find_spec h
  have h0 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hn
    exact hn (one_dvd _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hd : inc A t ^ k ∣ x := by
    by_contra h'
    have := Nat.find_min' h h'
    omega
  obtain ⟨u, hu⟩ := hd
  have hu' : IsUnit u := by
    by_contra h'
    have hmem : u ∈ maximalIdeal (completionOfLocal A) := h'
    have hmax : maximalIdeal (completionOfLocal A) = Ideal.span {inc A t} := by
      calc
        _ = Ideal.map (inc A) (maximalIdeal A) := AdicCompletion.maximalIdeal_eq_map
        _ = Ideal.map (inc A) (Ideal.span {t}) :=
          congrArg (Ideal.map (inc A)) ht.maximalIdeal_eq
        _ = _ := by rw [Ideal.map_span, Set.image_singleton]
    rw [hmax, Ideal.mem_span_singleton] at hmem
    obtain ⟨v, hv⟩ := hmem
    exact hn ⟨v, by rw [hk, pow_succ, hu, hv, mul_assoc]⟩
  obtain ⟨v, rfl⟩ := hu'
  exact ⟨k, v, hu⟩

private theorem completion_domain : IsDomain (completionOfLocal A) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hinj : Function.Injective (inc A) := AdicCompletion.of_injective _ _
  letI : NoZeroDivisors (completionOfLocal A) := ⟨by
    intro a b hab
    by_contra! h
    obtain ⟨i, u, hu⟩ := completion_factor ht h.1
    obtain ⟨j, v, hv⟩ := completion_factor ht h.2
    rw [hu, hv, mul_mul_mul_comm, ← pow_add, ← Units.val_mul] at hab
    have he := (u * v).isUnit.mul_left_cancel (show
      (u * v : (completionOfLocal A)ˣ).val * inc A t ^ (i + j) =
        (u * v : (completionOfLocal A)ˣ).val * 0 by simpa [mul_comm] using hab)
    exact (pow_ne_zero _ ht.ne_zero) (hinj (by simpa using he))⟩
  exact NoZeroDivisors.to_isDomain _

private theorem nonzero_derivative [CharZero A] {x : completionOfLocal A}
    (hx : IsAlgebraic A x) :
    ∃ f : A[X], eval₂ (inc A) x f = 0 ∧ eval₂ (inc A) x f.derivative ≠ 0 := by
  classical
  have H : ∃ n, ∃ f : A[X], f ≠ 0 ∧ f.natDegree = n ∧ eval₂ (inc A) x f = 0 := by
    obtain ⟨f, hf, he⟩ := hx
    exact ⟨f.natDegree, f, hf, rfl, he⟩
  obtain ⟨f, hf, hn, he⟩ := Nat.find_spec H
  refine ⟨f, he, fun hd => ?_⟩
  have hp : f.natDegree ≠ 0 := by
    intro h0
    have hC := eq_C_of_natDegree_eq_zero h0
    rw [hC, eval₂_C] at he
    have hinj : Function.Injective (inc A) := AdicCompletion.of_injective _ _
    have h0' : f.coeff 0 = 0 := hinj (he.trans (map_zero _).symm)
    exact hf (hC.trans (by rw [h0', C_0]))
  exact Nat.find_min H (hn ▸ natDegree_derivative_lt hp)
    ⟨f.derivative, derivative_ne_zero.mpr hp, rfl, hd⟩

private theorem taylor_split (f : A[X]) (a : A) :
    f.taylor a = C (f.eval a) + C (f.derivative.eval a) * X +
      X ^ 2 * (f.taylor a).divX.divX := by
  calc
    f.taylor a = X * (f.taylor a).divX + C ((f.taylor a).coeff 0) :=
      (X_mul_divX_add _).symm
    _ = X * (X * (f.taylor a).divX.divX + C ((f.taylor a).divX.coeff 0)) +
        C ((f.taylor a).coeff 0) := by
      congr 1
      exact congrArg (X * ·) (X_mul_divX_add (f.taylor a).divX).symm
    _ = _ := by
      rw [coeff_divX, zero_add, taylor_coeff_zero, taylor_coeff_one]
      ring

private theorem simple_presentation [CharZero A] {t : A} (ht : Irreducible t)
    {x : completionOfLocal A} (hx : IsAlgebraic A x) :
    ∃ (a : A) (n : ℕ) (c d : A) (q : A[X]) (y : completionOfLocal A),
      0 < n ∧ x = inc A a + inc A t ^ n * y ∧ IsUnit d ∧
      eval₂ (inc A) y (C c + C d * X + C t * q) = 0 := by
  letI : IsDomain (completionOfLocal A) := completion_domain
  have hinj : Function.Injective (inc A) := AdicCompletion.of_injective _ _
  have ht0 : inc A t ≠ 0 := (map_ne_zero_iff (inc A) hinj).2 ht.ne_zero
  obtain ⟨f, hfx, hdx⟩ := nonzero_derivative hx
  obtain ⟨k, u, hu⟩ := completion_factor ht hdx
  let n := k + 1
  obtain ⟨a, y, hy⟩ := completion_approx ht n x
  have hxy : x = inc A a + inc A t ^ n * y := by
    linear_combination hy
  have hder : inc A t ^ n ∣ inc A (f.derivative.eval a) - eval₂ (inc A) x f.derivative := by
    have he := sub_dvd_eval_sub (inc A a) x (f.derivative.map (inc A))
    rw [eval_map, eval_map, eval₂_at_apply] at he
    exact (dvd_sub_comm.mp (show inc A t ^ n ∣ x - inc A a from ⟨y, hy⟩)).trans he
  have hdk : inc A t ^ k ∣ inc A (f.derivative.eval a) := by
    refine (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.le_succ k)).trans hder)).mpr ?_
    exact ⟨u, hu⟩
  obtain ⟨d, hd⟩ := (completion_dvd_inc ht k).mp hdk
  have hdu : IsUnit d := by
    by_contra hn
    have hm : d ∈ maximalIdeal A := hn
    rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨v, hv⟩ := hm
    have h1 : inc A t ^ n ∣ inc A (f.derivative.eval a) :=
      ⟨inc A v, by rw [hd, hv, map_mul, map_mul, map_pow, pow_succ, mul_assoc]⟩
    obtain ⟨w, hw⟩ := (dvd_iff_dvd_of_dvd_sub hder).mp h1
    have hum : (u : completionOfLocal A) = inc A t * w := by
      apply mul_left_cancel₀ (pow_ne_zero k ht0)
      rw [← hu, hw, show n = k + 1 from rfl, pow_succ, mul_assoc]
    have hut : IsUnit (inc A t) := isUnit_of_mul_isUnit_left (hum ▸ u.isUnit)
    exact ht.not_isUnit ((isUnit_map_iff (inc A) t).mp hut)
  let Q := (f.taylor a).divX.divX
  have hTaylor : inc A (f.eval a) + inc A (f.derivative.eval a) * (inc A t ^ n * y) +
      (inc A t ^ n * y) ^ 2 * eval₂ (inc A) (inc A t ^ n * y) Q = 0 := by
    have hT : eval₂ (inc A) (inc A t ^ n * y) (f.taylor a) = 0 := by
      rw [eval₂_eq_eval_map, map_taylor, taylor_eval, add_comm, ← hxy, ← eval₂_eq_eval_map]
      exact hfx
    rw [taylor_split] at hT
    simpa only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Q] using hT
  have hde : inc A (f.derivative.eval a) = inc A t ^ k * inc A d := by
    rw [hd, map_mul, map_pow]
  have hF : inc A (f.eval a) = inc A t ^ (n + k) *
      (-(inc A d * y + inc A t * y ^ 2 * eval₂ (inc A) (inc A t ^ n * y) Q)) := by
    rw [hde] at hTaylor
    rw [pow_add, show n = k + 1 from rfl, pow_succ]
    rw [show inc A t ^ n = inc A t ^ k * inc A t by exact pow_succ _ _] at hTaylor
    linear_combination hTaylor
  obtain ⟨c, hc⟩ := (completion_dvd_inc ht (n + k)).mp ⟨_, hF⟩
  have hce : inc A (f.eval a) = inc A t ^ (n + k) * inc A c := by
    rw [hc, map_mul, map_pow]
  refine ⟨a, n, c, d, X ^ 2 * Q.comp (C (t ^ n) * X), y, Nat.succ_pos k, hxy, hdu, ?_⟩
  have hte : inc A t ^ (n + k) ≠ 0 :=
    pow_ne_zero _ ht0
  suffices hm : inc A t ^ (n + k) *
      eval₂ (inc A) y (C c + C d * X + C t * (X ^ 2 * Q.comp (C (t ^ n) * X))) = 0 from
    (mul_eq_zero.mp hm).resolve_left hte
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_comp, map_pow]
  rw [hce, hde] at hTaylor
  rw [pow_add, show n = k + 1 from rfl, pow_succ] at hTaylor ⊢
  linear_combination hTaylor

end DVR

private theorem linear_factor {R : Type*} [CommRing R]
    (t c d : R) (q : R[X]) (x y : R) :
    ∃ e : R, (C c + C d * X + C t * q).eval x - (C c + C d * X + C t * q).eval y =
      (x - y) * (d + t * e) := by
  obtain ⟨e, he⟩ := sub_dvd_eval_sub x y q
  use e
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linear_combination t * he

private theorem linear_unique {R : Type*} [CommRing R] {t c d x y : R}
    {q : R[X]} (hu : ∀ e, IsUnit (d + t * e))
    (hx : (C c + C d * X + C t * q).eval x = 0)
    (hy : (C c + C d * X + C t * q).eval y = 0) : x = y := by
  obtain ⟨e, he⟩ := linear_factor t c d q x y
  rw [hx, hy, sub_self] at he
  exact sub_eq_zero.mp ((hu e).mul_right_cancel (he.symm.trans (zero_mul _).symm))

private theorem henselian_linear {R : Type*} [CommRing R] [HenselianLocalRing R]
    {t c d : R} (ht : t ∈ maximalIdeal R) (hd : IsUnit d) (q : R[X]) :
    ∃ x : R, (C c + C d * X + C t * q).eval x = 0 := by
  let f := C c + C d * X + C t * q
  let r := residue R
  have hrt : r t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  obtain ⟨u, rfl⟩ := hd
  let a := -((↑(u⁻¹) : R) * c) - 1
  let g := f.taylor a
  let m := g.natDegree
  let G := g.reflect (m + 1)
  have hgm : g.map r = C (-(r (u : R))) + C (r (u : R)) * X := by
    have ha : c + (u : R) * a = -(u : R) := by
      simp only [a, mul_sub, mul_neg, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      ring
    rw [show g = f.taylor a from rfl, map_taylor]
    simp only [f, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, hrt, C_0,
      zero_mul, add_zero, taylor_apply, add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, add_left_comm, ← C_mul, ← C_add, ← map_mul, ← map_add, ha, map_neg]
    ring
  have hGm : G.map r = C (r (u : R)) * X ^ m * (1 - X) := by
    rw [show G = g.reflect (m + 1) from rfl, ← reflect_map, hgm, reflect_add, reflect_C,
      reflect_C_mul]
    have hX : ((X : (ResidueField R)[X]).reflect (m + 1)) = X ^ m := by
      calc
        _ = ((X : (ResidueField R)[X]) ^ 1).reflect (m + 1) := by rw [pow_one]
        _ = _ := by rw [reflect_monomial, revAt_le (Nat.succ_pos m)]; simp
    rw [hX, C_neg, pow_succ]
    ring
  have hgc : IsUnit (g.coeff 0) := by
    apply (isUnit_map_iff r _).mp
    have h := congrArg (fun p : (ResidueField R)[X] => p.coeff 0) hgm
    rw [coeff_map, coeff_add, coeff_C_zero, coeff_mul_X_zero, add_zero] at h
    rw [h]
    exact (u.isUnit.map r).neg
  have hGd : G.natDegree ≤ m + 1 := (natDegree_reflect_le.trans (max_le (by rfl) (by
    exact Nat.le_succ m)))
  have hGc : G.coeff (m + 1) = g.coeff 0 := by
    rw [show G = g.reflect (m + 1) from rfl, coeff_reflect, revAt_le le_rfl, tsub_self]
  obtain ⟨v, hv⟩ := hgc
  let P := C (↑(v⁻¹) : R) * G
  have hPm : P.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one (n := m + 1)
    · exact (natDegree_C_mul_le _ _).trans hGd
    · rw [show P = _ from rfl, coeff_C_mul, hGc, ← hv, Units.inv_mul]
  have hPr : P.map r = C (r ((↑(v⁻¹) : R) * u)) * X ^ m * (1 - X) := by
    simp only [P, Polynomial.map_mul, map_C, hGm, map_mul, C_mul]
    ring
  have hp1 : P.eval 1 ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r (P.eval 1) = 0
    rw [← eval₂_at_apply, eval₂_eq_eval_map, map_one, hPr]
    simp
  have hpd : IsUnit (P.derivative.eval 1) := by
    apply (isUnit_map_iff r _).mp
    rw [← eval₂_at_apply, eval₂_eq_eval_map, map_one, ← derivative_map, hPr,
      derivative_mul]
    simpa using (((v⁻¹).isUnit.mul u.isUnit).map r).neg
  obtain ⟨z, hz, hz1⟩ := HenselianLocalRing.is_henselian P hPm 1 hp1 hpd
  have hzu : IsUnit z := by
    apply (isUnit_map_iff r _).mp
    have he : r (z - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz1
    rw [map_sub, map_one, sub_eq_zero] at he
    rw [he]
    exact isUnit_one
  letI := hzu.invertible
  have hGz : G.eval z = 0 := by
    change P.eval z = 0 at hz
    rw [show P = _ from rfl, eval_mul, eval_C] at hz
    exact (v⁻¹).isUnit.mul_left_cancel (hz.trans (mul_zero _).symm)
  have hg : g.eval (⅟z) = 0 := by
    have := eval₂_reflect_mul_pow (RingHom.id R) z (m + 1) (g.reflect (m + 1)) hGd
    rw [reflect_reflect] at this
    change g.eval (⅟z) * z ^ (m + 1) = G.eval z at this
    rw [hGz] at this
    exact (hzu.pow _).mul_right_cancel (this.trans (zero_mul _).symm)
  exact ⟨⅟z + a, (taylor_eval a f (⅟z)).symm ▸ hg⟩

private theorem relation_transfer {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] (φ : A →+* R) [IsLocalHom φ] {t : A} (ht : Irreducible t)
    {ι : Type*} [Finite ι] (x : ι → completionOfLocal A) (z : ι → R)
    (c d : ι → A) (q : ι → A[X]) (hd : ∀ i, IsUnit (d i))
    (hx : ∀ i, (C (c i) + C (d i) * X + C t * q i).eval₂ (inc A) (x i) = 0)
    (hz : ∀ i, (C (c i) + C (d i) * X + C t * q i).eval₂ φ (z i) = 0)
    (P : MvPolynomial ι A) (hP : P.eval₂ (inc A) x = 0) : P.eval₂ φ z = 0 := by
  classical
  letI : Algebra A R := φ.toAlgebra
  let D := Algebra.adjoin A (Set.range z)
  let j : D →+* R := D.val.toRingHom
  let σ := algebraMap A D
  have hcomp : j.comp σ = φ := rfl
  let Z : ι → D := fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hZ : ∀ i, j (Z i) = z i := fun _ => rfl
  haveI : Algebra.FiniteType A D := D.fg_iff_finiteType.mp (by
    change (Algebra.adjoin A (Set.range z)).FG
    rw [← (Set.finite_range z).coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _)
  letI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing A D
  let I : Ideal D := Ideal.span {σ t}
  have hI : I ≠ ⊤ := fun h => ht.not_isUnit ((isUnit_map_iff φ t).mp
    ((Ideal.span_singleton_eq_top.mp h).map j))
  have hroot : ∀ i, (C (c i) + C (d i) * X + C t * q i).eval₂ σ (Z i) = 0 := by
    intro i
    apply (show Function.Injective j from Subtype.val_injective)
    rw [Polynomial.hom_eval₂, hcomp, hZ, map_zero]
    exact hz i
  suffices h : P.eval₂ σ Z = 0 by
    have he := congrArg j h
    simpa only [MvPolynomial.hom_eval₂, hcomp, hZ, map_zero] using he
  apply Ideal.mem_bot.mp
  rw [← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro n
  let e := (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom
  choose b hb using fun i => completion_approx ht n (x i)
  have hb' : (fun i => e (x i)) = fun i => e (inc A (b i)) := by
    funext i
    have H := (completion_dvd_iff ht n _).mp (hb i)
    change e (x i - inc A (b i)) = 0 at H
    rw [map_sub] at H
    exact sub_eq_zero.mp H
  have ev (F : MvPolynomial ι A) (hF : F.eval₂ (inc A) x = 0) :
      t ^ n ∣ F.eval b := by
    apply (completion_dvd_inc ht n).mp
    apply (completion_dvd_iff ht n _).mpr
    change e (inc A (F.eval b)) = 0
    rw [MvPolynomial.eval₂_comp, MvPolynomial.hom_eval₂]
    change F.eval₂ (e.comp (inc A)) (fun i => e (inc A (b i))) = 0
    rw [← hb', ← MvPolynomial.hom_eval₂, hF, map_zero]
  let k := Ideal.Quotient.mk (I ^ n)
  have hk : k (σ t) ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _
  have mod_zero {a : A} (ha : t ^ n ∣ a) : k (σ a) = 0 := by
    obtain ⟨v, rfl⟩ := ha
    rw [σ.map_mul, σ.map_pow, k.map_mul, k.map_pow, hk, zero_mul]
  have hz' : (fun i => k (Z i)) = fun i => k (σ (b i)) := by
    funext i
    let f := C (c i) + C (d i) * X + C t * q i
    have hfi : t ^ n ∣ f.eval (b i) := by
      apply (completion_dvd_inc ht n).mp
      apply (completion_dvd_iff ht n _).mpr
      change e (inc A (f.eval (b i))) = 0
      rw [← eval₂_at_apply, Polynomial.hom_eval₂, ← congrFun hb' i,
        ← Polynomial.hom_eval₂, hx i, map_zero]
    have hleft : f.eval₂ (k.comp σ) (k (Z i)) = 0 := by
      rw [← Polynomial.hom_eval₂, hroot i, map_zero]
    have hright : f.eval₂ (k.comp σ) (k (σ (b i))) = 0 := by
      rw [← Polynomial.hom_eval₂, eval₂_at_apply]
      exact mod_zero hfi
    simp only [eval₂_eq_eval_map, f, Polynomial.map_add, Polynomial.map_mul, map_C,
      map_X, RingHom.comp_apply] at hleft hright
    apply linear_unique ?_ hleft hright
    intro a
    have ha : IsNilpotent (k (σ t) * a) := ⟨n, by rw [mul_pow, hk, zero_mul]⟩
    simpa only [add_comm, RingHom.comp_apply] using
      ha.isUnit_add_right_of_commute ((hd i).map (k.comp σ)) (Commute.all _ _)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change k (P.eval₂ σ Z) = 0
  rw [MvPolynomial.hom_eval₂, hz', ← MvPolynomial.hom_eval₂]
  change k (P.eval₂ σ (σ ∘ b)) = 0
  rw [← MvPolynomial.eval₂_comp]
  exact mod_zero (ev P hP)

private theorem unit_shift {S : Type*} [CommRing S] [IsLocalRing S]
    {t a y : S} {n : ℕ} (ht : t ∈ maximalIdeal S) (hn : 0 < n) :
    IsUnit (a + t ^ n * y) ↔ IsUnit a := by
  have he : residue S t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  rw [← isUnit_map_iff (residue S) (a + t ^ n * y), ← isUnit_map_iff (residue S) a]
  simp only [map_add, map_mul, map_pow, he, zero_pow hn.ne', zero_mul, add_zero]

private theorem dvr_extend {A : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CharZero A] {R : Type} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] (φ : A →+* R) [IsLocalHom φ] :
    ∃! (ψ : algebraicPart A →+* R),
      IsLocalHom ψ ∧ ψ.comp (algebraMap A (algebraicPart A)) = φ := by
  classical
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  have htA : t ∈ maximalIdeal A := ht.not_isUnit
  have htR : φ t ∈ maximalIdeal R := fun h => ht.not_isUnit ((isUnit_map_iff φ t).mp h)
  have htB : inc A t ∈ maximalIdeal (completionOfLocal A) :=
    fun h => ht.not_isUnit ((isUnit_map_iff (inc A) t).mp h)
  choose a n c d q y hn hxy hd hy using
    fun x : algebraicPart A => simple_presentation ht x.2
  choose z hz using fun x : algebraicPart A =>
    henselian_linear htR ((hd x).map φ) ((q x).map φ) (c := φ (c x))
  have hz' (x : algebraicPart A) :
      (C (c x) + C (d x) * X + C t * q x).eval₂ φ (z x) = 0 := by
    rw [eval₂_eq_eval_map]
    simpa only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X] using hz x
  let F : algebraicPart A → R := fun x => φ (a x) + φ t ^ n x * z x
  have compat {ι : Type} [Finite ι] (w : ι → algebraicPart A) (P : MvPolynomial ι A)
      (hP : P.eval₂ (inc A) (fun i => (w i).1) = 0) :
      P.eval₂ φ (fun i => F (w i)) = 0 := by
    let s : ι → MvPolynomial ι A := fun i =>
      MvPolynomial.C (a (w i)) + MvPolynomial.C t ^ n (w i) * MvPolynomial.X i
    have hs (i : ι) : (s i).eval₂ (inc A) (fun j => y (w j)) = (w i).1 := by
      simpa only [s, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow] using (hxy (w i)).symm
    have hs' (i : ι) : (s i).eval₂ φ (fun j => z (w j)) = F (w i) := by
      simp only [s, F, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow]
    have hQ : (P.eval₂ MvPolynomial.C s).eval₂ (inc A) (fun i => y (w i)) = 0 := by
      rw [← MvPolynomial.eval₂_assoc]
      simpa only [hs] using hP
    have h := relation_transfer φ ht (fun i => y (w i)) (fun i => z (w i))
      (fun i => c (w i)) (fun i => d (w i)) (fun i => q (w i))
      (fun i => hd (w i)) (fun i => hy (w i)) (fun i => hz' (w i)) _ hQ
    rw [← MvPolynomial.eval₂_assoc] at h
    simpa only [hs'] using h
  have hmap (b : A) : F (algebraMap A (algebraicPart A) b) = φ b := by
    have h := compat (fun _ : Fin 1 => algebraMap A (algebraicPart A) b)
      (MvPolynomial.X 0 - MvPolynomial.C b) (by simp [MvPolynomial.eval₂_sub])
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hadd (x u : algebraicPart A) : F (x + u) = F x + F u := by
    have h := compat ![x + u, x, u]
      (MvPolynomial.X 0 - (MvPolynomial.X 1 + MvPolynomial.X 2)) (by
        simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add])
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at h
    exact sub_eq_zero.mp h
  have hmul (x u : algebraicPart A) : F (x * u) = F x * F u := by
    have h := compat ![x * u, x, u]
      (MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2) (by
        simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul])
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at h
    exact sub_eq_zero.mp h
  let ψ : algebraicPart A →+* R :=
    { toFun := F
      map_zero' := by simpa only [map_zero] using hmap 0
      map_one' := by simpa only [map_one] using hmap 1
      map_add' := hadd
      map_mul' := hmul }
  letI : IsLocalHom (algebraMap (algebraicPart A) (completionOfLocal A)) := sub_local
  have hψ : IsLocalHom ψ := by
    constructor
    intro x hx
    change IsUnit (F x) at hx
    have h := (isUnit_map_iff φ _).mp ((unit_shift htR (hn x)).mp hx)
    have hb := (unit_shift (y := y x) htB (hn x)).mpr (h.map (inc A))
    rw [← hxy x] at hb
    exact IsUnit.of_map (algebraMap (algebraicPart A) (completionOfLocal A)) x hb
  refine ⟨ψ, ⟨hψ, RingHom.ext hmap⟩, ?_⟩
  intro χ hχ
  ext x
  let g := C (c x) + C (d x) * X + C t * q x
  have htg : residue A t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr htA
  have hg : g ≠ 0 := by
    intro h
    have he := congrArg (fun f : A[X] => (f.map (residue A)).coeff 1) h
    have hdu := (hd x).map (residue A)
    apply hdu.ne_zero
    simpa [g, htg, coeff_mul_X] using he
  let Y : algebraicPart A := ⟨y x, g, hg, hy x⟩
  have hY : g.eval₂ (algebraMap A (algebraicPart A)) Y = 0 := by
    apply (show Function.Injective (algebraMap (algebraicPart A) (completionOfLocal A))
      from Subtype.val_injective)
    rw [Polynomial.hom_eval₂, map_zero]
    exact hy x
  have hχY : g.eval₂ φ (χ Y) = 0 := by
    rw [← hχ.2, ← Polynomial.hom_eval₂, hY, map_zero]
  have htr : residue R (φ t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr htR
  have huniq (e : R) : IsUnit (φ (d x) + φ t * e) := by
    apply (isUnit_map_iff (residue R) _).mp
    simpa only [map_add, map_mul, htr, zero_mul, add_zero] using
      ((hd x).map φ).map (residue R)
  have he : χ Y = z x := by
    simp only [eval₂_eq_eval_map, g, Polynomial.map_add, Polynomial.map_mul, map_C, map_X] at hχY
    exact linear_unique huniq hχY (hz x)
  have hX : x = algebraMap A (algebraicPart A) (a x) +
      (algebraMap A (algebraicPart A) t) ^ n x * Y := Subtype.ext (hxy x)
  change χ x = F x
  calc
    _ = χ _ := congrArg χ hX
    _ = _ := by
      simp only [F, map_add, map_mul, map_pow, ← RingHom.comp_apply, hχ.2, he]

private theorem zloc_linear_independent {p : ℕ} [Fact p.Prime]
    {x : completionOfLocal (ZLoc p)}
    (hx : x ^ 2 - x + inc (ZLoc p) (p : ZLoc p) = 0) (a b : ZLoc p)
    (hab : inc (ZLoc p) a * x + inc (ZLoc p) b = 0) : a = 0 ∧ b = 0 := by
  let R := ZLoc p
  have hinj : Function.Injective (inc R) :=
    AdicCompletion.of_injective (maximalIdeal R) R
  let cast := Int.castRingHom ℚ
  have hunit (y : (primeIdealInt p).primeCompl) : IsUnit (cast y) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have he : (y : ℤ) = 0 := Int.cast_injective (α := ℚ)
      (h.trans (map_zero cast).symm)
    apply y.2
    rw [he]
    exact (primeIdealInt p).zero_mem
  let j : R →+* ℚ := IsLocalization.lift hunit
  have hj : Function.Injective j :=
    (IsLocalization.lift_injective_iff (S := R) hunit).mpr fun m n =>
      ⟨fun h => by simpa only [j, IsLocalization.lift_eq] using congrArg j h,
       fun h => congrArg (algebraMap ℤ R) (Int.cast_injective h)⟩
  have hab' : inc R a * x = -inc R b := eq_neg_of_add_eq_zero_left hab
  have hq : b ^ 2 + a * b + (p : R) * a ^ 2 = 0 := by
    apply hinj
    simp only [map_add, map_mul, map_pow, map_zero]
    calc
      _ = (inc R a * x) ^ 2 - inc R a * (inc R a * x) + inc R (p : R) * inc R a ^ 2 := by
        rw [hab']
        ring
      _ = inc R a ^ 2 * (x ^ 2 - x + inc R (p : R)) := by ring
      _ = 0 := by rw [hx, mul_zero]
  have he := congrArg j hq
  have hjp : j (p : R) = (p : ℚ) := map_natCast j p
  simp only [map_add, map_mul, hjp, map_pow, map_zero] at he
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ha : j a = 0 := by
    by_contra hn
    have hpos : 0 < (4 * (p : ℚ) - 1) * (j a) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero hn)
    have he' : (2 * j b + j a) ^ 2 + (4 * (p : ℚ) - 1) * (j a) ^ 2 = 0 := by
      linear_combination 4 * he
    linarith [sq_nonneg (2 * j b + j a)]
  have ha' : a = 0 := hj (ha.trans (map_zero j).symm)
  refine ⟨ha', hinj ?_⟩
  simpa only [ha', map_zero, zero_mul, zero_add] using hab

private theorem zloc_example (p : ℕ) [Fact p.Prime] :
    (∃ x : algebraicPart (ZLoc p),
      ∀ a : ZLoc p, algebraMap (ZLoc p) (algebraicPart (ZLoc p)) a ≠ x) ∧
    ¬ IsLocalRing (integralClosure (ZLoc p) (completionOfLocal (ZLoc p))) := by
  let R := ZLoc p
  let S := completionOfLocal R
  let f : R[X] := X ^ 2 - X + C (p : R)
  letI : HenselianLocalRing S := complete_henselian
  have hp : (p : R) ∈ maximalIdeal R := by
    rw [← map_natCast (algebraMap ℤ R)]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R (primeIdealInt p) (p : ℤ)).mpr
    simp [primeIdealInt]
  have hp' : inc R (p : R) ∈ maximalIdeal S :=
    fun h => hp ((isUnit_map_iff (inc R) _).mp h)
  have hfdegree : f.natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_sub_le _ _).trans
      simp
    · simp
  have hfc : f.coeff 2 = 1 := by
    simp [f, coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  have hf : f.Monic := monic_of_natDegree_le_of_coeff_eq_one 2 hfdegree hfc
  have hfd : f.degree = (↑(2 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hf.ne_zero,
      natDegree_eq_of_le_of_coeff_ne_zero hfdegree (hfc.trans_ne one_ne_zero)]
  obtain ⟨x, hx, hxm⟩ := HenselianLocalRing.is_henselian (f.map (inc R)) (hf.map _) 0
    (by
      have hpn : ¬ IsUnit (inc R (p : R)) := hp'
      simpa [f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow] using hpn)
    (by simp [f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, derivative_sub])
  have hx' : f.eval₂ (inc R) x = 0 := by
    simpa only [IsRoot.def, eval_map] using hx
  have hxm' : x ∈ maximalIdeal S := by simpa only [sub_zero] using hxm
  have hq : x ^ 2 - x + inc R (p : R) = 0 := by
    simpa [f, eval₂_sub] using hx'
  have hi : IsIntegral R x := ⟨f, hf, by simpa only [aeval_def] using hx'⟩
  constructor
  · refine ⟨⟨x, hi.isAlgebraic⟩, fun a he => ?_⟩
    have ha : inc R a = x := congrArg Subtype.val he
    have h : inc R (1 : R) * x + inc R (-a) = 0 := by simp [← ha]
    exact one_ne_zero (zloc_linear_independent hq 1 (-a) h).1
  let D := integralClosure R S
  let X₀ : D := ⟨x, hi⟩
  have hX : ¬ IsUnit X₀ := fun h => hxm' (h.map (algebraMap D S))
  have hdvd (g : R[X]) (hg : g.eval₂ (inc R) x = 0) : f ∣ g := by
    rw [← modByMonic_eq_zero_iff_dvd hf]
    let r := g %ₘ f
    have hrd : r.degree < (↑(2 : ℕ) : WithBot ℕ) :=
      (degree_modByMonic_lt g hf).trans_eq hfd
    have hr : r.eval₂ (inc R) x = 0 := by
      have he := congrArg (eval₂ (inc R) x) (modByMonic_add_div g f)
      simpa only [eval₂_add, eval₂_mul, hx', zero_mul, add_zero, hg] using he
    have hrl : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [coeff_mul_X]
      · have hd : r.degree < (↑(n + 2) : WithBot ℕ) :=
          hrd.trans_le (WithBot.coe_le_coe.mpr (show 2 ≤ n + 2 by omega))
        rw [coeff_eq_zero_of_degree_lt hd]
        simp [coeff_mul_X, coeff_C]
    have hl : inc R (r.coeff 1) * x + inc R (r.coeff 0) = 0 := by
      conv at hr => lhs; rw [hrl]
      simpa [add_comm] using hr
    obtain ⟨h1, h0⟩ := zloc_linear_independent hq _ _ hl
    rw [show g %ₘ f = r from rfl, hrl, h1, h0, C_0, zero_mul, zero_add]
  have hY : ¬ IsUnit (1 - X₀) := by
    intro hu
    obtain ⟨u, hu⟩ := hu
    let k := algebraMap D S
    let z : S := k (↑(u⁻¹) : D)
    have hz : z * (1 - x) = 1 := by
      have he := congrArg k (Units.inv_mul u)
      rw [map_mul, hu, map_sub, map_one] at he
      exact he
    letI := invertibleOfRightInverse z (1 - x) hz
    obtain ⟨g, hg, hgz⟩ := (show IsIntegral R z from (↑(u⁻¹) : D).2)
    let G := g.reverse.comp (1 - X)
    have hGx : G.eval₂ (inc R) x = 0 := by
      rw [show G = _ from rfl, eval₂_comp, eval₂_sub, eval₂_one, eval₂_X]
      change g.reverse.eval₂ (inc R) (⅟z) = 0
      exact (eval₂_reverse_eq_zero_iff _ _ _).mpr (by simpa only [aeval_def] using hgz)
    have hG1 : G.eval 1 = 1 := by
      rw [show G = _ from rfl, eval_comp, eval_sub, eval_one, eval_X, sub_self,
        ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
      exact hg
    have h := eval_dvd (x := (1 : R)) (hdvd G hGx)
    rw [hG1, show f.eval 1 = (p : R) by simp [f]] at h
    exact hp (isUnit_iff_dvd_one.mpr h)
  intro h
  letI := h
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (a := X₀) (b := 1 - X₀)
    (by ring)).elim hX hY

theorem OMA.solution : type_of% @OMA.S_mo_109659.main := by
  refine ⟨fun A _ _ _ fg _ => first_part fg, ?_, ?_⟩
  · intro A _ _ _ _
    have fg := (maximalIdeal A).fg_of_isNoetherianRing
    obtain ⟨h⟩ := part_henselian fg
    refine ⟨h, part_local_map fg, ?_⟩
    intro C _ _ _ φ hφ
    letI := hφ
    exact dvr_extend φ
  · exact zloc_example
