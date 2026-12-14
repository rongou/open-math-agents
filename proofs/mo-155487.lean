import OMAStatements.S_mo_155487
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.LaurentSeries

/- Crux. Fix a universe and let A be the power series ring in t over the
   copy of ℚ in that universe. Put R = A[ε]/(ε²) and B = R[t⁻¹]. Glue
   two copies of Spec R along Spec B to obtain S. Put P = x²(1-x²)
   and Q = x². For V = P and V = Q, glue two copies of Spec R[x]
   along Spec B[x] by localization on the first chart and localization
   followed by x ↦ x + (ε/t)V on rings on the second chart. Write X and Y
   for these schemes, pX and pY for the projections to S, and sX and sY
   for the zero sections.

   For every scheme U in the same universe and every pU : U ⟶ S,
   sU : S ⟶ U, f : U ⟶ X, and g : U ⟶ Y, assume sU is a closed
   immersion, sU ≫ pU = 𝟙 S, f and g are étale, f ≫ pX = pU,
   g ≫ pY = pU, sU ≫ f = sX, and sU ≫ g = sY. Then there exists
   h ∈ ℚ⟦x⟧ with h ≠ 0, integral over ℚ(x) in Frac(ℚ⟦x⟧), satisfying
   x²(1-x²)h′ = h². The finite étale lifts agree on the overlap after
   the two changes of variable. Clear t and specialize the ε coefficient
   at t = 0 to obtain the differential equation. -/

section

open PowerSeries

private noncomputable def oddPrimitive : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then (n : ℚ)⁻¹ else 0

private theorem oddPrimitive_derivative :
    (1 - (X : PowerSeries ℚ)^2) * PowerSeries.derivative ℚ oddPrimitive = 1 := by
  have hc (n : ℕ) : coeff n (PowerSeries.derivative ℚ oddPrimitive) =
      if n % 2 = 0 then 1 else 0 := by
    rw [coeff_derivative]
    simp only [oddPrimitive, coeff_mk]
    split_ifs with h h'
    · have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hn]
    · omega
    · omega
    · simp
  ext n
  rw [sub_mul, one_mul, map_sub, hc]
  rcases n with _ | _ | n
  · simp
  · simp [pow_two, mul_assoc, coeff_succ_X_mul]
  · rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, hc]
    simp [show (n+2) % 2 = n % 2 by omega]

private theorem formal_coordinate :
    ∃ h : PowerSeries ℚ, constantCoeff h = 0 ∧ coeff 1 h = 1 ∧
      X^2 * (1 - X^2) * PowerSeries.derivative ℚ h = h^2 := by
  let F : PowerSeries ℚ := 1 - X * oddPrimitive
  have hF : constantCoeff F = 1 := by simp [F]
  have hunit : IsUnit F := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hF]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  let h : PowerSeries ℚ := X * (↑(u⁻¹) : PowerSeries ℚ)
  have hmul : F * h = X := by
    calc
      F * h = X * (F * (↑(u⁻¹) : PowerSeries ℚ)) := by dsimp [h]; ring
      _ = X := by rw [← hu, Units.mul_inv, mul_one]
  have hinv : constantCoeff (↑(u⁻¹) : PowerSeries ℚ) = 1 := by
    have he := congrArg (constantCoeff : PowerSeries ℚ →+* ℚ) u.val_inv
    simpa [hu, hF] using he
  refine ⟨h, by simp [h], by simpa [h, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] using hinv, ?_⟩
  have hd := congrArg (PowerSeries.derivative ℚ) hmul
  rw [Derivation.leibniz, PowerSeries.derivative_X] at hd
  simp only [smul_eq_mul] at hd
  have hdF : F ^ 2 * PowerSeries.derivative ℚ h =
      F - X * PowerSeries.derivative ℚ F := by
    linear_combination F * hd - PowerSeries.derivative ℚ F * hmul
  have hx : (1 - (X : PowerSeries ℚ)^2) * (F - X * PowerSeries.derivative ℚ F) = 1 := by
    simp only [F, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_X, smul_eq_mul, one_mul]
    linear_combination (X : PowerSeries ℚ)^2 * oddPrimitive_derivative
  have hnz : F ≠ 0 := by
    intro he
    simp [he] at hF
  apply (mul_left_cancel₀ (pow_ne_zero 2 hnz))
  calc
    F^2 * (X^2 * (1 - X^2) * PowerSeries.derivative ℚ h) =
        X^2 * ((1-X^2) * (F - X * PowerSeries.derivative ℚ F)) := by
      rw [← hdF]
      ring
    _ = F^2 * h^2 := by rw [hx, mul_one, ← mul_pow, hmul]

end

section

open PowerSeries


private theorem map_powerSeries_derivative {R T : Type*} [CommRing R] [CommRing T]
    (m : R →+* T) (f : PowerSeries R) :
    map m (PowerSeries.derivative R f) = PowerSeries.derivative T (map m f) := by
  ext n
  simp [coeff_derivative]

private theorem specialize_overlap {A K : Type*} [CommRing A] [IsDomain A] [CommRing K]
    (φ : A →+* K) (t : A) (ht : t ≠ 0) (htφ : φ t = 0)
    (f g : PowerSeries (TrivSqZeroExt A A))
    (he : C (TrivSqZeroExt.inl t) * (g - f) =
      C (TrivSqZeroExt.inr (1 : A)) *
        (f ^ 2 - X ^ 2 * (1 - X ^ 2) * PowerSeries.derivative (TrivSqZeroExt A A) g)) :
    let toK := φ.comp (TrivSqZeroExt.fstHom A A A).toRingHom
    map toK f = map toK g ∧
      X ^ 2 * (1 - X ^ 2) * PowerSeries.derivative K (map toK f) = (map toK f) ^ 2 := by
  let R := TrivSqZeroExt A A
  let π : R →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
  let w := f ^ 2 - X ^ 2 * (1 - X ^ 2) * PowerSeries.derivative R g
  have hπ := congrArg (map π) (show C (TrivSqZeroExt.inl t) * (g - f) =
    C (TrivSqZeroExt.inr (1 : A)) * w from he)
  rw [map_mul, map_sub, map_C, map_mul, map_C] at hπ
  change C t * (map π g - map π f) = C (0 : A) * map π w at hπ
  have hπ' : map π g = map π f := by
    rw [map_zero, zero_mul, mul_eq_zero,
      or_iff_right (fun h => ht (C_injective (h.trans (map_zero C).symm))),
      sub_eq_zero] at hπ
    exact hπ
  have hfw : map (φ.comp π) w = 0 := by
    ext n
    have hn := congrArg (fun p : PowerSeries R => (coeff n p).snd) he
    simp only [coeff_C_mul] at hn
    change (TrivSqZeroExt.inl t * coeff n (g - f)).snd =
      (TrivSqZeroExt.inr (1 : A) * coeff n w).snd at hn
    have hn' := congrArg φ hn
    change φ (π (coeff n w)) = 0
    change φ (coeff n w).fst = 0
    simpa [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, smul_eq_mul, htφ] using hn'.symm
  change map (φ.comp π) f = map (φ.comp π) g ∧ _
  have heq : map (φ.comp π) f = map (φ.comp π) g := by
    ext n
    have hn := congrArg (fun p : PowerSeries A => φ (coeff n p)) hπ'.symm
    simpa using hn
  refine ⟨heq, ?_⟩
  rw [show w = _ from rfl, map_sub, map_pow, map_mul, map_mul, map_sub, map_one,
    map_pow, map_X, map_powerSeries_derivative, ← heq, sub_eq_zero] at hfw
  exact hfw.symm

end

open Polynomial Differential

private theorem integral_derivative_one_descends
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {x : L} (hx : IsIntegral K x) (hd : x′ = 1) :
    ∃ c : K, c′ = 1 := by
  let p : K[X] := minpoly K x
  let d := p.natDegree
  have hp : p.Monic := minpoly.monic hx
  have hdpos : 0 < d := minpoly.natDegree_pos hx
  let q := mapCoeffs p + p.derivative
  have hq : aeval x q = 0 := by
    have he : aeval x p = 0 := minpoly.aeval K x
    simpa only [he, map_zero, hd, mul_one, q, map_add, eq_comm] using deriv_aeval_eq x p
  have hqd : q.degree < p.degree := by
    rw [degree_eq_natDegree hp.ne_zero]
    refine (degree_lt_iff_coeff_zero q d).mpr fun m hm => ?_
    rw [show q = mapCoeffs p + p.derivative from rfl, coeff_add, coeff_mapCoeffs,
      coeff_derivative, coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 1 by omega)]
    rcases eq_or_lt_of_le hm with he | hl
    · subst m
      simp [d, hp.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < m from hl)]
  have hqzero : q = 0 := by
    by_contra hn
    exact (not_lt_of_ge (minpoly.degree_le_of_ne_zero K x hn hq)) hqd
  have hc := congrArg (fun r : K[X] => r.coeff (d - 1)) hqzero
  have hds : d - 1 + 1 = d := by omega
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  change (mapCoeffs p + p.derivative).coeff (d - 1) = 0 at hc
  have hcast : ((d - 1 : ℕ) : K) + 1 = (d : K) := by exact_mod_cast hds
  rw [coeff_add, coeff_mapCoeffs, coeff_derivative, hds, hcast,
    show p.coeff d = 1 from hp.coeff_natDegree, one_mul] at hc
  have hdn : ∀ j : ℕ, Differential.deriv (j : K) = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, map_add, ih, Derivation.map_one_eq_zero, add_zero]
  refine ⟨-(p.coeff (d - 1)) / d, ?_⟩
  change Differential.deriv (-(p.coeff (d - 1)) / d) = 1
  rw [Derivation.leibniz_div]
  simp only [map_neg, hdn, smul_eq_mul, mul_zero, sub_zero]
  have hc' : (p.coeff (d - 1))′ = -(d : K) := eq_neg_of_add_eq_zero_left hc
  rw [hc', neg_neg]
  field_simp [hd0]

set_option maxHeartbeats 600000 in
private theorem simpleRoot_obstructs_rational_primitive
    {K : Type*} [Field K] [CharZero K] (c : K) (W p q : K[X])
    (hW : W.eval c ≠ 0) (hq : q ≠ 0) :
    (X - C c) * W * (p.derivative * q - p * q.derivative) ≠ q ^ 2 := by
  intro he
  have hp : p ≠ 0 := by
    intro hp
    exact pow_ne_zero 2 hq (by simpa [hp] using he.symm)
  set T : K[X] := X - C c with hT
  have hT0 : T ≠ 0 := X_sub_C_ne_zero c
  have hTc : T.eval c = 0 := by simp [hT]
  have hTd : T.derivative = 1 := by simp [hT]
  obtain ⟨a, ha, ha'⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp c
  obtain ⟨b, hb, hb'⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq c
  let m := p.rootMultiplicity c
  let n := q.rootMultiplicity c
  change p = T ^ m * a at ha
  change q = T ^ n * b at hb
  have hA : a.eval c ≠ 0 := by
    intro he
    exact ha' (dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr he))
  have hB : b.eval c ≠ 0 := by
    intro he
    exact hb' (dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr he))
  have hder (k : ℕ) (v : K[X]) :
      T * (T ^ k * v).derivative = T ^ k * (C (k : K) * v + T * v.derivative) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_mul, derivative_pow, hTd, mul_one, Nat.succ_sub_one, pow_succ T k]
      ring
  let V := W * ((C (m : K) - C (n : K)) * a * b +
    T * (a.derivative * b - a * b.derivative))
  have hv : V.eval c = W.eval c * (((m : K) - (n : K)) * a.eval c * b.eval c) := by
    simp [V, hTc]
  change T * W * (p.derivative * q - p * q.derivative) = q ^ 2 at he
  have hs : T ^ (m + n) * V = T ^ (n + n) * b ^ 2 := by
    calc
      T ^ (m + n) * V = W * ((T * p.derivative) * q - p * (T * q.derivative)) := by
        rw [ha, hb, hder, hder, pow_add]
        dsimp [V]
        ring
      _ = q ^ 2 := by convert he using 1 <;> ring
      _ = T ^ (n + n) * b ^ 2 := by rw [hb, pow_add]; ring
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hmn)
    have hpow : n + n = m + n + (i+1) := by omega
    rw [hpow, pow_add T (m+n), mul_assoc] at hs
    have hc := mul_left_cancel₀ (pow_ne_zero (m+n) hT0) hs
    have hc' := congrArg (eval c) hc
    rw [hv, eval_mul, eval_pow, hTc, pow_succ, mul_zero, zero_mul] at hc'
    have hcast : (m : K) ≠ (n : K) := by exact_mod_cast hmn.ne
    exact (mul_ne_zero hW (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hcast) hA) hB)) hc'
  · have hs' : T ^ (m+m) * V = T ^ (m+m) * b ^ 2 := by simpa only [← hmn] using hs
    have hc := mul_left_cancel₀ (pow_ne_zero (m+m) hT0) hs'
    have hc' := congrArg (eval c) hc
    rw [hv, hmn, sub_self, zero_mul, zero_mul, mul_zero, eval_pow] at hc'
    exact pow_ne_zero 2 hB hc'.symm
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hnm)
    have hpow : m + n = n + n + (i+1) := by omega
    rw [hpow, pow_add T (n+n), mul_assoc] at hs
    have hc := mul_left_cancel₀ (pow_ne_zero (n+n) hT0) hs
    have hc' := congrArg (eval c) hc
    rw [eval_mul, eval_pow, hTc, pow_succ, mul_zero, zero_mul, eval_pow] at hc'
    exact pow_ne_zero 2 hB hc'.symm

private theorem cannot_have_rational_primitive
    (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (hD : D RatFunc.X = RatFunc.X ^ 2 * (1 - RatFunc.X ^ 2)) (r : RatFunc ℚ) :
    D r ≠ 1 := by
  let a := algebraMap ℚ[X] (RatFunc ℚ)
  let P : ℚ[X] := X ^ 2 * (1 - X ^ 2)
  have hP : P = (X - C 1) * (-(X ^ 2 * (X + 1))) := by simp [P]; ring
  have haX : a X = RatFunc.X := RatFunc.algebraMap_X
  have hDP : D RatFunc.X = a P := by
    simpa only [P, map_mul, map_pow, map_sub, map_one, haX] using hD
  have ha (p : ℚ[X]) : a p = aeval (RatFunc.X : RatFunc ℚ) p := by
    have he : (IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ)) =
        aeval (RatFunc.X : RatFunc ℚ) := by
      apply Polynomial.algHom_ext
      simpa using haX
    exact DFunLike.congr_fun he p
  have hDa (p : ℚ[X]) : D (a p) = a p.derivative * a P := by
    rw [ha p, Derivation.map_aeval, hDP, ← ha, smul_eq_mul]
  have hai : Function.Injective a := RatFunc.algebraMap_injective ℚ
  intro h
  have hd := RatFunc.num_div_denom r
  change a r.num / a r.denom = r at hd
  rw [← hd, Derivation.leibniz_div, hDa, hDa] at h
  simp only [smul_eq_mul] at h
  have hq : a r.denom ≠ 0 := fun he => r.denom_ne_zero (hai (he.trans (map_zero a).symm))
  field_simp [hq] at h
  have he : a (P * (r.num.derivative * r.denom - r.num * r.denom.derivative)) =
      a (r.denom ^ 2) := by
    simp only [map_mul, map_pow, map_sub]
    linear_combination h
  apply simpleRoot_obstructs_rational_primitive 1 (-(X ^ 2 * (X + 1))) r.num r.denom
    (by norm_num) r.denom_ne_zero
  exact hP ▸ hai he

private def differentialOfRatDerivation {K : Type*} [Field K] [Algebra ℚ K]
    (D : Derivation ℚ K K) : Differential K :=
  ⟨Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => D.leibniz a b)⟩

private theorem no_algebraic_coordinate
    {L : Type*} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (E : Derivation ℚ L L)
    (hD : D RatFunc.X = RatFunc.X ^ 2 * (1 - RatFunc.X ^ 2))
    (hE : ∀ a, E (algebraMap (RatFunc ℚ) L a) = algebraMap (RatFunc ℚ) L (D a))
    (h : L) (h0 : h ≠ 0) (hi : IsIntegral (RatFunc ℚ) h) :
    E h ≠ h ^ 2 := by
  intro hh
  letI : Differential (RatFunc ℚ) := differentialOfRatDerivation D
  letI : Differential L := differentialOfRatDerivation E
  letI : DifferentialAlgebra (RatFunc ℚ) L := ⟨hE⟩
  have hv : (-h⁻¹)′ = 1 := by
    change E (-h⁻¹) = 1
    rw [map_neg, Derivation.leibniz_inv, hh, smul_eq_mul, neg_mul, neg_neg, ← mul_pow,
      inv_mul_cancel₀ h0, one_pow]
  have hvi : IsIntegral (RatFunc ℚ) (-h⁻¹) := hi.inv.neg
  obtain ⟨r, hr⟩ := integral_derivative_one_descends hvi hv
  exact cannot_have_rational_primitive D hD r hr

private noncomputable def fractionDerivationHom
    {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
    (D : Derivation R A A) : A →ₐ[R] TrivSqZeroExt K K where
  toFun a := ⟨algebraMap A K a, algebraMap A K (D a)⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · change algebraMap A K (a * b) = algebraMap A K a * algebraMap A K b
      rw [map_mul]
    · change algebraMap A K (D (a * b)) =
        algebraMap A K a * algebraMap A K (D b) + algebraMap A K (D a) * algebraMap A K b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change algebraMap A K (a + b) = algebraMap A K a + algebraMap A K b
      rw [map_add]
    · change algebraMap A K (D (a + b)) = algebraMap A K (D a) + algebraMap A K (D b)
      rw [map_add, map_add]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R K (TrivSqZeroExt K K)]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, IsScalarTower.algebraMap_apply R A K]

private noncomputable def fractionDerivationLift
    {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
    (D : Derivation R A A) : K →ₐ[R] TrivSqZeroExt K K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors A) (f := fractionDerivationHom D)
    (fun a => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      (IsLocalization.map_units K a))

private theorem fractionDerivationLift_fst
    {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
    (D : Derivation R A A) (x : K) : (fractionDerivationLift D x).fst = x := by
  have h : (TrivSqZeroExt.fstHom K K K).toRingHom.comp
      (fractionDerivationLift D (K := K)).toRingHom = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change (fractionDerivationLift D (algebraMap A K a)).fst = algebraMap A K a
    rw [fractionDerivationLift, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  exact DFunLike.congr_fun h x

private noncomputable def fractionDerivation
    {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
    (D : Derivation R A A) : Derivation R K K := by
  let f : K →ₐ[R] TrivSqZeroExt K K := fractionDerivationLift D
  refine Derivation.mk'
    { toFun := fun a => (f a).snd
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a b => by
        rw [Algebra.smul_def, map_mul, f.commutes]
        rw [TrivSqZeroExt.algebraMap_eq_inl']
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul] } ?_
  intro a b
  change (f (a * b)).snd = a • (f b).snd + b • (f a).snd
  rw [map_mul, TrivSqZeroExt.snd_mul]
  simp [f, fractionDerivationLift_fst, MulOpposite.smul_eq_mul_unop, mul_comm]

private theorem fractionDerivation_apply
    {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
    (D : Derivation R A A) (a : A) :
    fractionDerivation D (algebraMap A K a) = algebraMap A K (D a) := by
  change (fractionDerivationLift D (algebraMap A K a)).snd = _
  rw [fractionDerivationLift, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

section SeriesFieldObstruction

open Polynomial
private abbrev SeriesField := FractionRing (PowerSeries ℚ)

local instance : FaithfulSMul ℚ[X] SeriesField := by
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  rw [IsScalarTower.algebraMap_eq ℚ[X] (PowerSeries ℚ) SeriesField]
  apply (IsFractionRing.injective (PowerSeries ℚ) SeriesField).comp
  intro p q h
  change PowerSeries.map (algebraMap ℚ ℚ) (p : PowerSeries ℚ) =
    PowerSeries.map (algebraMap ℚ ℚ) (q : PowerSeries ℚ) at h
  simpa using h

private noncomputable local instance seriesFieldRatAlgebra : Algebra (RatFunc ℚ) SeriesField :=
  (IsFractionRing.lift
    (FaithfulSMul.algebraMap_injective ℚ[X] SeriesField) : RatFunc ℚ →+* SeriesField).toAlgebra

private local instance seriesFieldRatTower : IsScalarTower ℚ[X] (RatFunc ℚ) SeriesField := by
  apply IsScalarTower.of_algebraMap_eq
  intro p
  exact (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective ℚ[X] SeriesField) p).symm

private noncomputable def polynomialDerivation : Derivation ℚ ℚ[X] ℚ[X] :=
  Derivation.mk' Polynomial.derivative (by
    intro a b
    simpa [smul_eq_mul, mul_comm, add_comm] using Polynomial.derivative_mul a b)

private noncomputable def polynomialVectorField : Derivation ℚ ℚ[X] ℚ[X] :=
  (X ^ 2 * (1 - X ^ 2) : ℚ[X]) • polynomialDerivation

private noncomputable def seriesVectorField : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) : PowerSeries ℚ) • PowerSeries.derivative ℚ

private theorem rationalVectorField_X :
    fractionDerivation (K := RatFunc ℚ) polynomialVectorField RatFunc.X =
      RatFunc.X ^ 2 * (1 - RatFunc.X ^ 2) := by
  rw [← RatFunc.algebraMap_X, fractionDerivation_apply]
  change algebraMap ℚ[X] (RatFunc ℚ)
    ((X ^ 2 * (1 - X ^ 2)) * Polynomial.derivative X) = _
  simp

private theorem vectorFields_compatible (r : RatFunc ℚ) :
    fractionDerivation (K := SeriesField) seriesVectorField (algebraMap (RatFunc ℚ) SeriesField r) =
      algebraMap (RatFunc ℚ) SeriesField (fractionDerivation polynomialVectorField r) := by
  let b := algebraMap (RatFunc ℚ) SeriesField
  have hmap (p : ℚ[X]) : b (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap (PowerSeries ℚ) SeriesField p := by
    rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) SeriesField]
    exact IsScalarTower.algebraMap_apply ℚ[X] (PowerSeries ℚ) SeriesField p
  have hp (p : ℚ[X]) :
      fractionDerivation seriesVectorField (b (algebraMap ℚ[X] (RatFunc ℚ) p)) =
        b (fractionDerivation polynomialVectorField (algebraMap ℚ[X] (RatFunc ℚ) p)) := by
    rw [hmap, fractionDerivation_apply, fractionDerivation_apply, hmap]
    congr 1
    change (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) * PowerSeries.derivative ℚ p =
      (((X ^ 2 * (1 - X ^ 2)) * Polynomial.derivative p : ℚ[X]) : PowerSeries ℚ)
    simp [PowerSeries.derivative_coe]
  have hr := RatFunc.num_div_denom r
  change algebraMap ℚ[X] (RatFunc ℚ) r.num / algebraMap ℚ[X] (RatFunc ℚ) r.denom = r at hr
  change fractionDerivation seriesVectorField (b r) =
    b (fractionDerivation polynomialVectorField r)
  rw [← hr, map_div₀ b, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul, map_sub, map_inv₀, map_mul, map_pow, hp]


private theorem no_integral_series_coordinate (h : PowerSeries ℚ)
    (h0 : h ≠ 0) (hi : IsIntegral (RatFunc ℚ) (algebraMap (PowerSeries ℚ) SeriesField h))
    (he : (PowerSeries.X : PowerSeries ℚ)^2 * (1 - PowerSeries.X^2) *
      PowerSeries.derivative ℚ h = h^2) : False := by
  have hF : algebraMap (PowerSeries ℚ) SeriesField h ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective (PowerSeries ℚ) SeriesField).ne h0
  apply no_algebraic_coordinate
    (fractionDerivation (K := RatFunc ℚ) polynomialVectorField)
    (fractionDerivation (K := SeriesField) seriesVectorField)
    rationalVectorField_X vectorFields_compatible _ hF hi
  rw [fractionDerivation_apply, ← map_pow]
  congr 1

end SeriesFieldObstruction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private theorem squareZero_polynomial_eval {R : Type*} [CommRing R]
    (e : R) (he : e ^ 2 = 0) (v h : R[X]) :
    aeval (X + C e * v) h = h + C e * v * h.derivative := by
  have hh : ((C e : R[X]) * v) ^ 2 = 0 := by
    rw [mul_pow, ← map_pow, he, map_zero, zero_mul]
  rw [← eval_map_algebraMap, Polynomial.eval_add_of_sq_eq_zero _ _ _ hh,
    derivative_map]
  simp [Polynomial.eval_map, mul_comm]

private noncomputable def squareZero_polynomial_equiv {R : Type*}
    [CommRing R] (e : R) (he : e ^ 2 = 0) (v : R[X]) :
    R[X] ≃ₐ[R] R[X] := by
  let f : R[X] →ₐ[R] R[X] := aeval (X + C e * v)
  let g : R[X] →ₐ[R] R[X] := aeval (X + C (-e) * v)
  have hg : (-e) ^ 2 = 0 := by simpa using he
  have hh : (C e : R[X]) * C e = 0 := by rw [← pow_two, ← map_pow, he, map_zero]
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Polynomial.algHom_ext
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C, AlgHom.id_apply]
    change X + C e * v + C (-e) * aeval (X + C e * v) v = X
    rw [squareZero_polynomial_eval e he v v, C_neg]
    linear_combination -v.derivative * v * hh
  · apply Polynomial.algHom_ext
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C, AlgHom.id_apply]
    change X + C (-e) * v + C e * aeval (X + C (-e) * v) v = X
    rw [squareZero_polynomial_eval (-e) hg v v, C_neg]
    linear_combination -v.derivative * v * hh

universe u

private noncomputable def affineSpecMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom f)

private theorem affineSpecMap_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    affineSpecMap (g.comp f) = affineSpecMap g ≫ affineSpecMap f := by
  exact Spec.map_comp _ _

section

variable (R : Type u) [CommRing R] (t : R)

private noncomputable def baseOverlap :
    Spec (CommRingCat.of (Localization.Away t)) ⟶ Spec (CommRingCat.of R) :=
  affineSpecMap (algebraMap R (Localization.Away t))

private instance : IsOpenImmersion (baseOverlap R t) := IsOpenImmersion.of_isLocalization t

private noncomputable def lineOverlap :
    Spec (CommRingCat.of (Localization.Away t)[X]) ⟶ Spec (CommRingCat.of R[X]) :=
  affineSpecMap (Polynomial.mapRingHom (algebraMap R (Localization.Away t)))

private instance : IsOpenImmersion (lineOverlap R t) := by
  letI := Polynomial.algebra R (Localization.Away t)
  letI : IsLocalization.Away (C t) (Localization.Away t)[X] := by
    simpa only [Submonoid.map_powers] using
      Polynomial.isLocalization (Submonoid.powers t) (Localization.Away t)
  exact IsOpenImmersion.of_isLocalization (C t)

private noncomputable def affineLineProjection (T : Type u) [CommRing T] :
    Spec (CommRingCat.of T[X]) ⟶ Spec (CommRingCat.of T) :=
  affineSpecMap C

private noncomputable def affineLineZero (T : Type u) [CommRing T] :
    Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T[X]) :=
  affineSpecMap constantCoeff

private theorem affineLineZero_projection (T : Type u) [CommRing T] :
    affineLineZero T ≫ affineLineProjection T = 𝟙 _ := by
  rw [affineLineZero, affineLineProjection, ← affineSpecMap_comp]
  have he : (constantCoeff : T[X] →+* T).comp C = RingHom.id T := by ext; simp
  rw [he]
  exact Spec.map_id _

variable (e : Localization.Away t) (he : e ^ 2 = 0)
  (v : (Localization.Away t)[X]) (hv : constantCoeff v = 0)

private noncomputable def twistedOverlap :
    Spec (CommRingCat.of (Localization.Away t)[X]) ⟶ Spec (CommRingCat.of R[X]) :=
  affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom ≫ lineOverlap R t

private instance : IsOpenImmersion (twistedOverlap R t e he v) := by
  haveI : IsIso (affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom) := by
    change IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (squareZero_polynomial_equiv e he v).toRingEquiv).hom)
    infer_instance
  unfold twistedOverlap
  infer_instance

private theorem lineOverlap_projection :
    lineOverlap R t ≫ affineLineProjection R =
      affineLineProjection (Localization.Away t) ≫ baseOverlap R t := by
  rw [lineOverlap, affineLineProjection, affineLineProjection, baseOverlap,
    ← affineSpecMap_comp, ← affineSpecMap_comp]
  congr 1
  ext
  simp

private theorem twistedOverlap_projection :
    twistedOverlap R t e he v ≫ affineLineProjection R =
      affineLineProjection (Localization.Away t) ≫ baseOverlap R t := by
  rw [twistedOverlap, Category.assoc, lineOverlap_projection, ← Category.assoc,
    affineLineProjection, ← affineSpecMap_comp]
  congr 2
  apply RingHom.ext
  intro a
  change aeval (X + C e * v) (C a) = C a
  simp

private theorem lineOverlap_zero :
    affineLineZero (Localization.Away t) ≫ lineOverlap R t = baseOverlap R t ≫ affineLineZero R := by
  rw [lineOverlap, affineLineZero, affineLineZero, baseOverlap,
    ← affineSpecMap_comp, ← affineSpecMap_comp]
  congr 1
  ext <;> simp

private theorem twistedOverlap_zero (hv : constantCoeff v = 0) :
    affineLineZero (Localization.Away t) ≫ twistedOverlap R t e he v =
      baseOverlap R t ≫ affineLineZero R := by
  have hv' : v.coeff 0 = 0 := hv
  rw [twistedOverlap, ← Category.assoc, ← lineOverlap_zero, affineLineZero, ← affineSpecMap_comp]
  congr 2
  apply Polynomial.ringHom_ext
  · intro a
    change constantCoeff (aeval (X + C e * v) (C a)) = constantCoeff (C a)
    simp
  · change constantCoeff (aeval (X + C e * v) X) = constantCoeff X
    simp [hv']

private noncomputable abbrev doubledBase :=
  pushout (baseOverlap R t) (baseOverlap R t)

private noncomputable abbrev doubledLine :=
  pushout (lineOverlap R t) (twistedOverlap R t e he v)

private noncomputable def doubledProjection :
    doubledLine R t e he v ⟶ doubledBase R t :=
  pushout.desc (affineLineProjection R ≫ pushout.inl _ _)
    (affineLineProjection R ≫ pushout.inr _ _) (by
      simp only [← Category.assoc, lineOverlap_projection, twistedOverlap_projection]
      simp only [Category.assoc, pushout.condition])

private noncomputable def doubledZero (hv : constantCoeff v = 0) :
    doubledBase R t ⟶ doubledLine R t e he v :=
  pushout.desc (affineLineZero R ≫ pushout.inl _ _)
    (affineLineZero R ≫ pushout.inr _ _) (by
      rw [← Category.assoc, ← Category.assoc]
      conv_lhs => rw [← lineOverlap_zero]
      conv_rhs => rw [← twistedOverlap_zero R t e he v hv]
      simp only [Category.assoc, pushout.condition])

private theorem doubledZero_projection :
    doubledZero R t e he v hv ≫ doubledProjection R t e he v = 𝟙 (doubledBase R t) := by
  apply pushout.hom_ext
  · simp only [doubledZero, doubledProjection, Category.comp_id, pushout.inl_desc_assoc]
    rw [Category.assoc, pushout.inl_desc, ← Category.assoc, affineLineZero_projection,
      Category.id_comp]
  · simp only [doubledZero, doubledProjection, Category.comp_id, pushout.inr_desc_assoc]
    rw [Category.assoc, pushout.inr_desc, ← Category.assoc, affineLineZero_projection,
      Category.id_comp]

end

private theorem polynomial_standardSmooth (T : Type u) [CommRing T] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 T T[X] := by
  let G := Algebra.Generators.mvPolynomial T Unit
  let P : Algebra.PreSubmersivePresentation T (MvPolynomial Unit T) Unit Empty :=
    { toPresentation :=
        { toGenerators := G
          relation := Empty.elim
          span_range_relation_eq_ker := by
            have he : Set.range (Empty.elim : Empty → G.Ring) = ∅ := by
              ext z
              exact ⟨fun ⟨i, _⟩ => i.elim, fun h => h.elim⟩
            rw [he, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val]
            change ⊥ = RingHom.ker (MvPolynomial.aeval (MvPolynomial.X : Unit → MvPolynomial Unit T))
            rw [MvPolynomial.aeval_X_left, eq_comm, ← RingHom.injective_iff_ker_eq_bot]
            exact Function.injective_id }
      map := Empty.elim
      map_inj := fun i => i.elim }
  let P' : Algebra.SubmersivePresentation T (MvPolynomial Unit T) Unit Empty :=
    { toPreSubmersivePresentation := P
      jacobian_isUnit := by
        rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
        exact isUnit_one }
  apply (P'.ofAlgEquiv (MvPolynomial.uniqueAlgEquiv T Unit)).isStandardSmoothOfRelativeDimension
  simp [Algebra.Presentation.dimension]

private theorem affineLineProjection_smooth (T : Type u) [CommRing T] :
    SmoothOfRelativeDimension 1 (affineLineProjection T) := by
  rw [affineLineProjection, affineSpecMap,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr (polynomial_standardSmooth T))

private theorem doubledProjection_smooth
    (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X]) :
    SmoothOfRelativeDimension 1 (doubledProjection R t e he v) := by
  let F := span (lineOverlap R t) (twistedOverlap R t e he v)
  let P : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 1
  haveI : HasRingHomProperty P (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)) :=
    inferInstanceAs (HasRingHomProperty (@SmoothOfRelativeDimension 1) _)
  haveI : IsZariskiLocalAtSource P :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := P)
  exact IsZariskiLocalAtSource.of_openCover (P := P)
    (Scheme.IsLocallyDirected.openCover F) (by
  rintro (_ | (_ | _))
  · change SmoothOfRelativeDimension 1
      (colimit.ι F WalkingSpan.zero ≫ doubledProjection R t e he v)
    rw [← colimit.w F WalkingSpan.Hom.fst, Category.assoc]
    change SmoothOfRelativeDimension 1
      (lineOverlap R t ≫ pushout.inl _ _ ≫ doubledProjection R t e he v)
    rw [doubledProjection, pushout.inl_desc]
    letI := affineLineProjection_smooth R
    haveI : IsOpenImmersion (pushout.inl (baseOverlap R t) (baseOverlap R t)) := by
      change IsOpenImmersion (colimit.ι (span (baseOverlap R t) (baseOverlap R t)) WalkingSpan.left)
      infer_instance
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + (1 + 0)) _)
  · change SmoothOfRelativeDimension 1
      (pushout.inl _ _ ≫ doubledProjection R t e he v)
    rw [doubledProjection, pushout.inl_desc]
    letI := affineLineProjection_smooth R
    haveI : IsOpenImmersion (pushout.inl (baseOverlap R t) (baseOverlap R t)) := by
      change IsOpenImmersion (colimit.ι (span (baseOverlap R t) (baseOverlap R t)) WalkingSpan.left)
      infer_instance
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)
  · change SmoothOfRelativeDimension 1
      (pushout.inr _ _ ≫ doubledProjection R t e he v)
    rw [doubledProjection, pushout.inr_desc]
    letI := affineLineProjection_smooth R
    haveI : IsOpenImmersion (pushout.inr (baseOverlap R t) (baseOverlap R t)) := by
      change IsOpenImmersion (colimit.ι (span (baseOverlap R t) (baseOverlap R t)) WalkingSpan.right)
      infer_instance
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _))

private theorem pushout_inl_eq_inr_iff {V X Y : Scheme.{u}}
    (f : V ⟶ X) (g : V ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    {x : X} {y : Y} :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ v : V, f v = x ∧ g v = y := by
  change colimit.ι (span f g) WalkingSpan.left x = colimit.ι (span f g) WalkingSpan.right y ↔ _
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).trans ?_
  constructor
  · rintro ⟨k, l, r, v, hl, hr⟩
    cases k with
    | none =>
      have el : l = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have er : r = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst l
      subst r
      exact ⟨v, hl, hr⟩
    | some k =>
      cases k with
      | left =>
        change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at r
        cases r
      | right =>
        change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at l
        cases l
  · rintro ⟨v, hl, hr⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, v, hl, hr⟩

private instance pushoutLeftOpen {V X Y : Scheme.{u}} (f : V ⟶ X) (g : V ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] : IsOpenImmersion (pushout.inl f g) := by
  change IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left)
  infer_instance

private instance pushoutRightOpen {V X Y : Scheme.{u}} (f : V ⟶ X) (g : V ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] : IsOpenImmersion (pushout.inr f g) := by
  change IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right)
  infer_instance

private theorem pushout_point {V X Y : Scheme.{u}} (f : V ⟶ X) (g : V ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] (z : (pushout f g : Scheme.{u})) :
    (∃ x, pushout.inl f g x = z) ∨ (∃ y, pushout.inr f g y = z) := by
  obtain ⟨i, x, hx⟩ := (Scheme.IsLocallyDirected.openCover (span f g)).exists_eq z
  rcases i with (_ | (_ | _))
  · left
    refine ⟨f x, ?_⟩
    change (f ≫ pushout.inl f g) (show V from x) = z
    exact (congrArg (fun m : V ⟶ pushout f g => m x)
      (colimit.w (span f g) WalkingSpan.Hom.fst)).trans hx
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

private noncomputable def pushoutCover {V X Y : Scheme.{u}} (f : V ⟶ X) (g : V ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] : (pushout f g).OpenCover where
  I₀ := Bool
  X := fun b => if b then Y else X
  f := fun b => match b with
    | false => pushout.inl f g
    | true => pushout.inr f g
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_, fun b => ?_⟩
    · rcases pushout_point f g z with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨false, x, hx⟩
      · exact ⟨true, y, hy⟩
    · cases b <;> infer_instance

private theorem pushout_left_pullback
    {V X Y V' X' Y' : Scheme.{u}}
    {f : V ⟶ X} {g : V ⟶ Y} {f' : V' ⟶ X'} {g' : V' ⟶ Y'}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion f'] [IsOpenImmersion g']
    {a : X ⟶ X'} {b : Y ⟶ Y'} {m : pushout f g ⟶ pushout f' g'}
    (ha : pushout.inl f g ≫ m = a ≫ pushout.inl f' g')
    (hb : pushout.inr f g ≫ m = b ≫ pushout.inr f' g')
    (hg : ∀ y, b y ∈ Set.range g' → y ∈ Set.range g) :
    IsPullback (pushout.inl f g) a m (pushout.inl f' g') := by
  refine (IsOpenImmersion.isPullback a _ _ m ha ?_).flip
  ext z
  change (∃ x', pushout.inl f' g' x' = m z) ↔ ∃ x, pushout.inl f g x = z
  constructor
  · rintro ⟨x', hx'⟩
    rcases pushout_point f g z with hx | ⟨y, rfl⟩
    · exact hx
    rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply] at hx'
    obtain ⟨v', _, hv'⟩ := (pushout_inl_eq_inr_iff f' g').mp hx'
    obtain ⟨v, rfl⟩ := hg y ⟨v', hv'⟩
    exact ⟨f v, congrArg (fun k : V ⟶ pushout f g => k v) pushout.condition⟩
  · rintro ⟨x, rfl⟩
    refine ⟨a x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← ha, Scheme.Hom.comp_apply]

private theorem pushout_right_pullback
    {V X Y V' X' Y' : Scheme.{u}}
    {f : V ⟶ X} {g : V ⟶ Y} {f' : V' ⟶ X'} {g' : V' ⟶ Y'}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion f'] [IsOpenImmersion g']
    {a : X ⟶ X'} {b : Y ⟶ Y'} {m : pushout f g ⟶ pushout f' g'}
    (ha : pushout.inl f g ≫ m = a ≫ pushout.inl f' g')
    (hb : pushout.inr f g ≫ m = b ≫ pushout.inr f' g')
    (hf : ∀ x, a x ∈ Set.range f' → x ∈ Set.range f) :
    IsPullback (pushout.inr f g) b m (pushout.inr f' g') := by
  refine (IsOpenImmersion.isPullback b _ _ m hb ?_).flip
  ext z
  change (∃ y', pushout.inr f' g' y' = m z) ↔ ∃ y, pushout.inr f g y = z
  constructor
  · rintro ⟨y', hy'⟩
    rcases pushout_point f g z with (⟨x, rfl⟩ | hy)
    · rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply] at hy'
      obtain ⟨v', hv', _⟩ := (pushout_inl_eq_inr_iff f' g').mp hy'.symm
      obtain ⟨v, rfl⟩ := hf x ⟨v', hv'⟩
      exact ⟨g v, congrArg (fun k : V ⟶ pushout f g => k v) pushout.condition.symm⟩
    · exact hy
  · rintro ⟨y, rfl⟩
    refine ⟨b y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hb, Scheme.Hom.comp_apply]

private theorem baseOverlap_range (R : Type u) [CommRing R] (t : R) :
    Set.range (baseOverlap R t) = (↑(PrimeSpectrum.basicOpen t) : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range _ t

private theorem lineOverlap_range (R : Type u) [CommRing R] (t : R) :
    Set.range (lineOverlap R t) = (↑(PrimeSpectrum.basicOpen (C t)) : Set (PrimeSpectrum R[X])) := by
  letI := Polynomial.algebra R (Localization.Away t)
  letI : IsLocalization.Away (C t) (Localization.Away t)[X] := by
    simpa only [Submonoid.map_powers] using
      Polynomial.isLocalization (Submonoid.powers t) (Localization.Away t)
  exact PrimeSpectrum.localization_away_comap_range _ (C t)

private theorem twistedOverlap_range (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X]) :
    Set.range (twistedOverlap R t e he v) = Set.range (lineOverlap R t) := by
  change Set.range ((lineOverlap R t) ∘
    affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom) = _
  rw [Set.range_comp]
  have hs : IsIso (affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom) := by
    change IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (squareZero_polynomial_equiv e he v).toRingEquiv).hom)
    infer_instance
  have hsurj : Function.Surjective (affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom) := by
    intro x
    refine ⟨(inv (affineSpecMap (squareZero_polynomial_equiv e he v).toRingHom)) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]

private theorem doubledZero_left
    (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X])
    (hv : constantCoeff v = 0) :
    IsPullback (pushout.inl _ _) (affineLineZero R) (doubledZero R t e he v hv)
      (pushout.inl (lineOverlap R t) (twistedOverlap R t e he v)) := by
  apply pushout_left_pullback (b := affineLineZero R)
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _
  · intro x hx
    rw [twistedOverlap_range, lineOverlap_range] at hx
    rw [baseOverlap_range]
    change constantCoeff (C t) ∉ (show PrimeSpectrum R from x).asIdeal at hx
    change t ∉ (show PrimeSpectrum R from x).asIdeal
    simpa using hx

private theorem doubledZero_right
    (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X])
    (hv : constantCoeff v = 0) :
    IsPullback (pushout.inr _ _) (affineLineZero R) (doubledZero R t e he v hv)
      (pushout.inr (lineOverlap R t) (twistedOverlap R t e he v)) := by
  apply pushout_right_pullback (a := affineLineZero R)
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _
  · intro x hx
    rw [lineOverlap_range] at hx
    rw [baseOverlap_range]
    change constantCoeff (C t) ∉ (show PrimeSpectrum R from x).asIdeal at hx
    change t ∉ (show PrimeSpectrum R from x).asIdeal
    simpa using hx

private theorem doubledZero_closed
    (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X])
    (hv : constantCoeff v = 0) :
    IsClosedImmersion (doubledZero R t e he v hv) := by
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have hzero : P (affineLineZero R) := IsClosedImmersion.spec_of_surjective _ fun a =>
    ⟨C a, by simp⟩
  apply IsZariskiLocalAtTarget.of_openCover (P := P)
    (pushoutCover (lineOverlap R t) (twistedOverlap R t e he v))
  intro b
  cases b
  · change P (pullback.snd (doubledZero R t e he v hv) (pushout.inl _ _))
    rw [← (doubledZero_left R t e he v hv).isoPullback_inv_snd,
      P.cancel_left_of_respectsIso]
    exact hzero
  · change P (pullback.snd (doubledZero R t e he v hv) (pushout.inr _ _))
    rw [← (doubledZero_right R t e he v hv).isoPullback_inv_snd,
      P.cancel_left_of_respectsIso]
    exact hzero

noncomputable section Jets

open scoped PowerSeries

private def jetIdeal (R : Type*) [CommRing R] (n : ℕ) : Ideal (PowerSeries R) :=
  Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}

private abbrev Jet (R : Type*) [CommRing R] (n : ℕ) := PowerSeries R ⧸ jetIdeal R n

private abbrev jetMk (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R →+* Jet R n :=
  Ideal.Quotient.mk _

private def jetPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] →+* Jet R n :=
  (jetMk R n).comp Polynomial.coeToPowerSeries.ringHom

private theorem jetMk_X_pow (R : Type*) [CommRing R] (n : ℕ) :
    jetMk R n ((PowerSeries.X : PowerSeries R) ^ n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem jetPoly_surjective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Surjective (jetPoly R n) := by
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨PowerSeries.trunc n f, ?_⟩
  change jetMk R n (↑(PowerSeries.trunc n f)) = jetMk R n f
  have h := PowerSeries.eq_X_pow_mul_shift_add_trunc n f
  conv_rhs => rw [h]
  rw [map_add, map_mul, jetMk_X_pow, zero_mul, zero_add]

private theorem jetPoly_ker (R : Type*) [CommRing R] (n : ℕ) :
    RingHom.ker (jetPoly R n) = Ideal.span {(X : R[X])} ^ n := by
  rw [Ideal.span_singleton_pow]
  ext p
  change jetMk R n (p : PowerSeries R) = 0 ↔ p ∈ Ideal.span {(X : R[X]) ^ n}
  rw [Ideal.Quotient.eq_zero_iff_mem, jetIdeal, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp

private def jetLift {R T : Type*} [CommRing R] [CommRing T] (n : ℕ)
    (f : PowerSeries R →+* PowerSeries T) (hf : PowerSeries.X ∣ f PowerSeries.X) :
    Jet R n →+* Jet T n :=
  Ideal.Quotient.lift _ ((jetMk T n).comp f) (by
    intro p hp
    rw [jetIdeal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rcases hf with ⟨a, ha⟩
    change jetMk T n (f ((PowerSeries.X : PowerSeries R) ^ n * q)) = 0
    rw [map_mul, map_pow, ha, mul_pow, map_mul, map_mul, jetMk_X_pow, zero_mul, zero_mul])

private theorem jetLift_mk {R T : Type*} [CommRing R] [CommRing T] (n : ℕ)
    (f : PowerSeries R →+* PowerSeries T) (hf : PowerSeries.X ∣ f PowerSeries.X)
    (p : PowerSeries R) :
    jetLift n f hf (jetMk R n p) = jetMk T n (f p) :=
  rfl

private def jetStep (R : Type*) [CommRing R] (n : ℕ) : Jet R (n + 1) →+* Jet R n :=
  Ideal.Quotient.factor (by
    rw [jetIdeal, jetIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ _)))

private theorem jetStep_mk (R : Type*) [CommRing R] (n : ℕ) (p : PowerSeries R) :
    jetStep R n (jetMk R (n + 1) p) = jetMk R n p :=
  rfl

private def jetMap {R T : Type*} [CommRing R] [CommRing T] (n : ℕ) (f : R →+* T) :
    Jet R n →+* Jet T n :=
  jetLift n (PowerSeries.map f) (by rw [PowerSeries.map_X])

private def jetSubst {R : Type*} [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) : Jet R n →+* Jet R n :=
  have hs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  jetLift n (PowerSeries.substAlgHom hs).toRingHom (by
    change (PowerSeries.X : PowerSeries R) ∣ PowerSeries.substAlgHom hs PowerSeries.X
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, PowerSeries.X_dvd_iff]
    exact h0)

private theorem jetSubst_mk {R : Type*} [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) (p : PowerSeries R) :
    jetSubst n h h0 (jetMk R n p) = jetMk R n (PowerSeries.subst h p) := by
  rw [jetSubst, jetLift_mk]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, PowerSeries.coe_substAlgHom]

private noncomputable def jetSubstEquiv {R : Type*} [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) (h1 : IsUnit (PowerSeries.coeff 1 h)) :
    Jet R n ≃+* Jet R n := by
  let g := PowerSeries.substInvOfIsUnit h h1
  have g0 : PowerSeries.constantCoeff g = 0 := PowerSeries.constantCoeff_substInvOfIsUnit h h1
  have hs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have gs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' g0
  refine RingEquiv.ofRingHom (jetSubst n h h0) (jetSubst n g g0) ?_ ?_
  all_goals
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [RingHom.comp_apply, RingHom.id_apply, jetSubst_mk]
    rw [PowerSeries.subst_comp_subst_apply (by assumption) (by assumption)]
    first | rw [show PowerSeries.subst h g = PowerSeries.X from PowerSeries.subst_substInvOfIsUnit_left h h0 h1] |
      rw [show PowerSeries.subst g h = PowerSeries.X from PowerSeries.subst_substInvOfIsUnit_right h h0 h1]
    rw [PowerSeries.X_subst]

end Jets

noncomputable section JetTwists

private def seriesTwist {R : Type*} [CommRing R] (e : R) (he : e ^ 2 = 0)
    (v : PowerSeries R) : PowerSeries R →+* PowerSeries R where
  toFun p := p + PowerSeries.C e * v * PowerSeries.derivative R p
  map_zero' := by simp
  map_one' := by simp
  map_add' p q := by simp only [map_add]; ring
  map_mul' p q := by
    have h : (PowerSeries.C e : PowerSeries R) ^ 2 = 0 := by rw [← map_pow, he, map_zero]
    simp only [Derivation.leibniz, smul_eq_mul]
    linear_combination -(v ^ 2 * PowerSeries.derivative R p * PowerSeries.derivative R q) * h

private theorem seriesTwist_apply {R : Type*} [CommRing R] (e : R) (he : e ^ 2 = 0)
    (v p : PowerSeries R) :
    seriesTwist e he v p = p + PowerSeries.C e * v * PowerSeries.derivative R p :=
  rfl

private def jetTwist {R : Type*} [CommRing R] (n : ℕ) (e : R) (he : e ^ 2 = 0)
    (v : R[X]) (hv : constantCoeff v = 0) : Jet R n →+* Jet R n :=
  jetLift n (seriesTwist e he v) (by
    rw [seriesTwist_apply, PowerSeries.derivative_X, mul_one, PowerSeries.X_dvd_iff]
    simp [show v.coeff 0 = 0 from hv])

private theorem jetTwist_mk {R : Type*} [CommRing R] (n : ℕ) (e : R) (he : e ^ 2 = 0)
    (v : R[X]) (hv : constantCoeff v = 0) (p : PowerSeries R) :
    jetTwist n e he v hv (jetMk R n p) =
      jetMk R n (p + PowerSeries.C e * v * PowerSeries.derivative R p) :=
  rfl

private theorem jetMap_mk {R T : Type*} [CommRing R] [CommRing T] (n : ℕ) (f : R →+* T)
    (p : PowerSeries R) : jetMap n f (jetMk R n p) = jetMk T n (PowerSeries.map f p) :=
  rfl

private theorem jetMap_jetPoly {R T : Type*} [CommRing R] [CommRing T] (n : ℕ) (f : R →+* T) :
    (jetMap n f).comp (jetPoly R n) = (jetPoly T n).comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    change jetMap n f (jetMk R n ((C a : R[X]) : PowerSeries R)) =
      jetMk T n ((C (f a) : T[X]) : PowerSeries T)
    rw [Polynomial.coe_C, Polynomial.coe_C, jetMap_mk, PowerSeries.map_C]
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    change jetMap n f (jetMk R n ((X : R[X]) : PowerSeries R)) =
      jetMk T n ((X : T[X]) : PowerSeries T)
    rw [Polynomial.coe_X, Polynomial.coe_X, jetMap_mk, PowerSeries.map_X]

private theorem jetTwist_jetPoly {R : Type*} [CommRing R] (n : ℕ) (e : R) (he : e ^ 2 = 0)
    (v : R[X]) (hv : constantCoeff v = 0) :
    (jetTwist n e he v hv).comp (jetPoly R n) =
      (jetPoly R n).comp (squareZero_polynomial_equiv e he v).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    change jetTwist n e he v hv (jetMk R n ((C a : R[X]) : PowerSeries R)) =
      jetMk R n ((aeval (X + C e * v) (C a) : R[X]) : PowerSeries R)
    simp [jetTwist_mk]
  · change jetTwist n e he v hv (jetMk R n ((X : R[X]) : PowerSeries R)) =
      jetMk R n ((aeval (X + C e * v) X : R[X]) : PowerSeries R)
    simp [jetTwist_mk, Polynomial.coe_add, Polynomial.coe_mul]

private theorem jetExt {R T : Type*} [CommRing R] [CommRing T] {n : ℕ} {a b : Jet R n →+* T}
    (hC : ∀ r, a (jetMk R n (PowerSeries.C r)) = b (jetMk R n (PowerSeries.C r)))
    (hX : a (jetMk R n PowerSeries.X) = b (jetMk R n PowerSeries.X)) : a = b := by
  have he : a.comp (jetPoly R n) = b.comp (jetPoly R n) := by
    apply Polynomial.ringHom_ext
    · intro c
      change a (jetMk R n ((C c : R[X]) : PowerSeries R)) =
        b (jetMk R n ((C c : R[X]) : PowerSeries R))
      simpa using hC c
    · change a (jetMk R n ((X : R[X]) : PowerSeries R)) =
        b (jetMk R n ((X : R[X]) : PowerSeries R))
      simpa using hX
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := jetPoly_surjective R n z
  exact DFunLike.congr_fun he p

private theorem jetTwist_conj {R T : Type*} [CommRing R] [CommRing T]
    (n : ℕ) (f : R →+* T) (e : T) (he : e ^ 2 = 0)
    (h : PowerSeries R) (h0 : PowerSeries.constantCoeff h = 0)
    (hh : (PowerSeries.X : PowerSeries R) ^ 2 * (1 - PowerSeries.X ^ 2) *
      PowerSeries.derivative R h = h ^ 2) :
    let P : T[X] := X ^ 2 * (1 - X ^ 2)
    let Q : T[X] := X ^ 2
    let k := PowerSeries.map f h
    let k0 : PowerSeries.constantCoeff k = 0 := by
      dsimp only [k]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
    (jetTwist n e he P (by simp [P])).comp ((jetMap n f).comp (jetSubst n h h0)) =
      (jetSubst n k k0).comp ((jetTwist n e he Q (by simp [Q])).comp (jetMap n f)) := by
  intro P Q k k0
  have hs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have ks : PowerSeries.HasSubst k := PowerSeries.HasSubst.of_constantCoeff_zero' k0
  have hk : (P : PowerSeries T) * PowerSeries.derivative T k = k ^ 2 := by
    have hm := congrArg (PowerSeries.map f) hh
    simpa only [P, k, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, map_sub, map_one,
      PowerSeries.map_X, map_powerSeries_derivative] using hm
  apply jetExt
  · intro a
    have hCs (r : R) : PowerSeries.subst h (PowerSeries.C r) = PowerSeries.C r := by
      simpa only [PowerSeries.C_apply] using (PowerSeries.subst_C (a := h) r)
    have hCk (r : T) : PowerSeries.subst k (PowerSeries.C r) = PowerSeries.C r := by
      simpa only [PowerSeries.C_apply] using (PowerSeries.subst_C (a := k) r)
    simp only [RingHom.comp_apply, jetSubst_mk, jetMap_mk, jetTwist_mk, hCs, hCk,
      PowerSeries.map_C, PowerSeries.derivative_C, mul_zero, add_zero]
  · simp only [RingHom.comp_apply, jetSubst_mk, jetMap_mk, jetTwist_mk,
      PowerSeries.subst_X hs, PowerSeries.map_X, PowerSeries.derivative_X, mul_one]
    rw [mul_assoc, hk]
    congr 1
    rw [← PowerSeries.coe_substAlgHom ks]
    change k + PowerSeries.C e * k ^ 2 =
      PowerSeries.substAlgHom ks (PowerSeries.X + PowerSeries.C e * (Q : PowerSeries T))
    simp only [Q, map_add, map_mul, map_pow, Polynomial.coe_pow, Polynomial.coe_X]
    simp [PowerSeries.coe_substAlgHom, PowerSeries.subst_X ks, PowerSeries.subst_C]
    try rfl

end JetTwists

noncomputable section JetSchemes

private theorem specMap_ker_top {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) :
    (affineSpecMap f).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
      (RingHom.ker f).comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom := by
  have : QuasiCompact (affineSpecMap f) := by
    unfold affineSpecMap
    infer_instance
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (affineSpecMap f).appTop.hom =
    (RingHom.ker f).comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  let F := CommRingCat.ofHom f
  have hn := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality F)
  rw [RingHom.comap_ker, ← RingHom.ker_equiv_comp _
    (Scheme.ΓSpecIso (CommRingCat.of T)).commRingCatIsoToRingEquiv]
  exact congrArg RingHom.ker hn

private theorem ideal_comap_equiv_pow {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (I : Ideal T) (n : ℕ) :
    (I ^ n).comap e.toRingHom = I.comap e.toRingHom ^ n := by
  change (I ^ n).comap e = I.comap e ^ n
  simp only [← Ideal.map_symm e, Ideal.map_pow]

private theorem ker_constantCoeff (R : Type*) [CommRing R] :
    RingHom.ker (constantCoeff : R[X] →+* R) = Ideal.span {X} := by
  ext p
  change p.coeff 0 = 0 ↔ p ∈ Ideal.span {(X : R[X])}
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]

private abbrev jetSpec (R : Type u) [CommRing R] (n : ℕ) := Spec (CommRingCat.of (Jet R n))

private def jetInclusion (R : Type u) [CommRing R] (n : ℕ) :
    jetSpec R n ⟶ Spec (CommRingCat.of R[X]) := affineSpecMap (jetPoly R n)

private instance (R : Type u) [CommRing R] (n : ℕ) :
    IsClosedImmersion (jetInclusion R n) :=
  IsClosedImmersion.spec_of_surjective _ (jetPoly_surjective R n)

private instance (R : Type u) [CommRing R] : IsClosedImmersion (affineLineZero R) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨C a, by simp⟩

private theorem jetInclusion_ker (R : Type u) [CommRing R] (n : ℕ) :
    (jetInclusion R n).ker = (affineLineZero R).ker ^ n := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (affineSpecMap (jetPoly R n)).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
    ((affineSpecMap (constantCoeff : R[X] →+* R)).ker ^ n).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, specMap_ker_top, specMap_ker_top,
    jetPoly_ker, ker_constantCoeff]
  let e := (Scheme.ΓSpecIso (CommRingCat.of R[X])).commRingCatIsoToRingEquiv
  change (Ideal.span {(X : R[X])} ^ n).comap e.toRingHom =
    (Ideal.span {(X : R[X])}).comap e.toRingHom ^ n
  exact ideal_comap_equiv_pow e _ n

private theorem comap_pow_open {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (I : Y.IdealSheafData) (n : ℕ) : (I ^ n).comap j = I.comap j ^ n := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact ideal_comap_equiv_pow ((j.appIso W).symm).commRingCatIsoToRingEquiv
    (I.ideal ⟨j ''ᵁ W, W.2.image_of_isOpenImmersion j⟩) n

private theorem ker_of_pullback {X Y W V : Scheme.{u}} {i : X ⟶ Y}
    {j : V ⟶ W} {i' : V ⟶ X} {j' : W ⟶ Y} [IsClosedImmersion i]
    (sq : IsPullback j i' j' i) : j.ker = i.ker.comap j' := by
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i j'

private theorem pullback_range {X Y W V : Scheme.{u}} {i : X ⟶ Y}
    {j : V ⟶ W} {i' : V ⟶ X} {j' : W ⟶ Y}
    (sq : IsPullback j i' j' i) : Set.range j = j' ⁻¹' Set.range i := by
  rw [← Scheme.Pullback.range_fst]
  calc
    Set.range j = Set.range ((pullback.fst j' i) ∘ sq.isoPullback.hom) := by
      congr 1
      funext x
      exact congrArg (fun m : V ⟶ W => m x) sq.isoPullback_hom_fst.symm
    _ = _ := by
      have hs : Set.range sq.isoPullback.hom = Set.univ := Set.range_eq_univ.mpr fun x => by
        refine ⟨sq.isoPullback.inv x, ?_⟩
        change (sq.isoPullback.inv ≫ sq.isoPullback.hom) x = x
        rw [Iso.inv_hom_id]
        rfl
      rw [Set.range_comp, hs, Set.image_univ]

private theorem lineOverlap_zero_pullback (R : Type u) [CommRing R] (t : R) :
    IsPullback (affineLineZero (Localization.Away t)) (baseOverlap R t)
      (lineOverlap R t) (affineLineZero R) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (lineOverlap_zero R t).symm
  ext x
  change (affineLineZero R x ∈ Set.range (lineOverlap R t)) ↔ x ∈ Set.range (baseOverlap R t)
  rw [lineOverlap_range, baseOverlap_range]
  change constantCoeff (C t) ∉ (show PrimeSpectrum R from x).asIdeal ↔ _
  change _ ↔ t ∉ (show PrimeSpectrum R from x).asIdeal
  simp

private theorem twistedOverlap_zero_pullback (R : Type u) [CommRing R] (t : R)
    (e : Localization.Away t) (he : e ^ 2 = 0) (v : (Localization.Away t)[X])
    (hv : constantCoeff v = 0) :
    IsPullback (affineLineZero (Localization.Away t)) (baseOverlap R t)
      (twistedOverlap R t e he v) (affineLineZero R) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (twistedOverlap_zero R t e he v hv).symm
  ext x
  change (affineLineZero R x ∈ Set.range (twistedOverlap R t e he v)) ↔
    x ∈ Set.range (baseOverlap R t)
  rw [twistedOverlap_range, lineOverlap_range, baseOverlap_range]
  change constantCoeff (C t) ∉ (show PrimeSpectrum R from x).asIdeal ↔ _
  change _ ↔ t ∉ (show PrimeSpectrum R from x).asIdeal
  simp

variable (R : Type u) [CommRing R] (t : R) (e : Localization.Away t) (he : e ^ 2 = 0)
  (v : (Localization.Away t)[X]) (hv : constantCoeff v = 0) (n : ℕ)

private def jetLineOverlap : jetSpec (Localization.Away t) n ⟶ jetSpec R n :=
  affineSpecMap (jetMap n (algebraMap R (Localization.Away t)))

private def jetTwistedOverlap : jetSpec (Localization.Away t) n ⟶ jetSpec R n :=
  affineSpecMap ((jetTwist n e he v hv).comp (jetMap n (algebraMap R (Localization.Away t))))

private theorem jetLine_condition :
    jetInclusion (Localization.Away t) n ≫ lineOverlap R t =
      jetLineOverlap R t n ≫ jetInclusion R n := by
  simp only [jetLineOverlap, jetInclusion, lineOverlap, ← affineSpecMap_comp, jetMap_jetPoly]

private theorem jetTwisted_condition :
    jetInclusion (Localization.Away t) n ≫ twistedOverlap R t e he v =
      jetTwistedOverlap R t e he v hv n ≫ jetInclusion R n := by
  rw [twistedOverlap, jetTwistedOverlap, jetInclusion, jetInclusion, lineOverlap]
  simp only [← Category.assoc, ← affineSpecMap_comp]
  rw [RingHom.comp_assoc _ (jetMap n _) _, jetMap_jetPoly,
    ← RingHom.comp_assoc _ (jetPoly (Localization.Away t) n) _, jetTwist_jetPoly]
  rfl

private theorem jetLine_pullback :
    IsPullback (jetInclusion (Localization.Away t) n) (jetLineOverlap R t n)
      (lineOverlap R t) (jetInclusion R n) := by
  apply isPullback_of_isClosedImmersion _ _ _ _ (jetLine_condition R t n)
  rw [jetInclusion_ker, jetInclusion_ker, comap_pow_open,
    ← ker_of_pullback (lineOverlap_zero_pullback R t)]

private theorem jetTwisted_pullback :
    IsPullback (jetInclusion (Localization.Away t) n) (jetTwistedOverlap R t e he v hv n)
      (twistedOverlap R t e he v) (jetInclusion R n) := by
  apply isPullback_of_isClosedImmersion _ _ _ _ (jetTwisted_condition R t e he v hv n)
  rw [jetInclusion_ker, jetInclusion_ker, comap_pow_open,
    ← ker_of_pullback (twistedOverlap_zero_pullback R t e he v hv)]

private instance : IsOpenImmersion (jetLineOverlap R t n) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (jetLine_pullback R t n) inferInstance

private instance : IsOpenImmersion (jetTwistedOverlap R t e he v hv n) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (jetTwisted_pullback R t e he v hv n) inferInstance

end JetSchemes

noncomputable section DoubledJets

variable (R : Type u) [CommRing R] (t : R) (e : Localization.Away t) (he : e ^ 2 = 0)
  (v : (Localization.Away t)[X]) (hv : constantCoeff v = 0) (n : ℕ)

private abbrev doubledJet :=
  pushout (jetLineOverlap R t n) (jetTwistedOverlap R t e he v hv n)

private def doubledJetInclusion : doubledJet R t e he v hv n ⟶ doubledLine R t e he v :=
  pushout.map _ _ _ _ (jetInclusion R n) (jetInclusion R n)
    (jetInclusion (Localization.Away t) n)
    (jetLine_condition R t n).symm (jetTwisted_condition R t e he v hv n).symm

private theorem doubledJet_left :
    IsPullback (pushout.inl _ _) (jetInclusion R n) (doubledJetInclusion R t e he v hv n)
      (pushout.inl (lineOverlap R t) (twistedOverlap R t e he v)) := by
  apply pushout_left_pullback (b := jetInclusion R n)
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _
  · rw [pullback_range (jetTwisted_pullback R t e he v hv n).flip]
    exact fun _ h => h

private theorem doubledJet_right :
    IsPullback (pushout.inr _ _) (jetInclusion R n) (doubledJetInclusion R t e he v hv n)
      (pushout.inr (lineOverlap R t) (twistedOverlap R t e he v)) := by
  apply pushout_right_pullback (a := jetInclusion R n)
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _
  · rw [pullback_range (jetLine_pullback R t n).flip]
    exact fun _ h => h

private instance doubledJet_closed : IsClosedImmersion (doubledJetInclusion R t e he v hv n) := by
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have hjet : P (jetInclusion R n) := inferInstanceAs (IsClosedImmersion _)
  apply IsZariskiLocalAtTarget.of_openCover (P := P)
    (pushoutCover (lineOverlap R t) (twistedOverlap R t e he v))
  intro b
  cases b
  · change P (pullback.snd (doubledJetInclusion R t e he v hv n) (pushout.inl _ _))
    rw [← (doubledJet_left R t e he v hv n).isoPullback_inv_snd,
      P.cancel_left_of_respectsIso]
    exact hjet
  · change P (pullback.snd (doubledJetInclusion R t e he v hv n) (pushout.inr _ _))
    rw [← (doubledJet_right R t e he v hv n).isoPullback_inv_snd,
      P.cancel_left_of_respectsIso]
    exact hjet

private theorem ideal_eq_of_openCover_comap {Z : Scheme.{u}} (C : Z.OpenCover)
    [∀ b, IsAffine (C.X b)] {I J : Z.IdealSheafData}
    (h : ∀ b, I.comap (C.f b) = J.comap (C.f b)) : I = J := by
  let W (b : C.I₀) : (C.X b).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun b => ⟨(C.f b) ''ᵁ W b, (W b).2.image_of_isOpenImmersion _⟩) ?_ ?_
  · simpa only [W, Scheme.Hom.image_top_eq_opensRange] using C.iSup_opensRange
  · intro b
    have hb := congrArg (fun K : (C.X b).IdealSheafData => K.ideal (W b)) (h b)
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hb
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((C.f b).appIso (W b)).inv).2 hb

private theorem doubledJet_ker :
    (doubledJetInclusion R t e he v hv n).ker = (doubledZero R t e he v hv).ker ^ n := by
  letI := doubledZero_closed R t e he v hv
  let C := pushoutCover (lineOverlap R t) (twistedOverlap R t e he v)
  letI (b : C.I₀) : IsAffine (C.X b) := by cases b <;> change IsAffine (Spec (CommRingCat.of R[X])) <;> infer_instance
  apply ideal_eq_of_openCover_comap C
  intro b
  cases b
  · change (doubledJetInclusion R t e he v hv n).ker.comap (pushout.inl _ _) =
      ((doubledZero R t e he v hv).ker ^ n).comap (pushout.inl _ _)
    rw [comap_pow_open, ← ker_of_pullback (doubledJet_left R t e he v hv n).flip,
      ← ker_of_pullback (doubledZero_left R t e he v hv).flip, jetInclusion_ker]
  · change (doubledJetInclusion R t e he v hv n).ker.comap (pushout.inr _ _) =
      ((doubledZero R t e he v hv).ker ^ n).comap (pushout.inr _ _)
    rw [comap_pow_open, ← ker_of_pullback (doubledJet_right R t e he v hv n).flip,
      ← ker_of_pullback (doubledZero_right R t e he v hv).flip, jetInclusion_ker]

private def doubledJetIsoThickening (k : ℕ) :
    doubledJet R t e he v hv (k + 1) ≅ OMA.S_mo_155487.thickening (doubledZero R t e he v hv) k := by
  let I := (doubledZero R t e he v hv).ker ^ (k + 1)
  have h : I.subschemeι.ker = (doubledJetInclusion R t e he v hv (k + 1)).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, doubledJet_ker]
  letI : IsClosedImmersion I.subschemeι := inferInstance
  change _ ≅ I.subscheme
  let a : doubledJet R t e he v hv (k + 1) ⟶ I.subscheme :=
    IsClosedImmersion.lift I.subschemeι _ h.le
  letI : IsIso a := IsClosedImmersion.isIso_lift I.subschemeι _ h
  exact asIso a

private theorem doubledJetIsoThickening_fac (k : ℕ) :
    (doubledJetIsoThickening R t e he v hv k).hom ≫
      ((doubledZero R t e he v hv).ker ^ (k + 1)).subschemeι =
      doubledJetInclusion R t e he v hv (k + 1) := by
  let I := (doubledZero R t e he v hv).ker ^ (k + 1)
  letI : IsClosedImmersion I.subschemeι := inferInstance
  change (IsClosedImmersion.lift I.subschemeι
    (doubledJetInclusion R t e he v hv (k + 1)) _) ≫ I.subschemeι = _
  exact IsClosedImmersion.lift_fac _ _ _

end DoubledJets

noncomputable section JetCompatibility

private theorem jetLift_step {R T : Type*} [CommRing R] [CommRing T]
    (n : ℕ) (f : PowerSeries R →+* PowerSeries T) (hf : PowerSeries.X ∣ f PowerSeries.X) :
    (jetLift n f hf).comp (jetStep R n) = (jetStep T n).comp (jetLift (n + 1) f hf) := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

private theorem jetStep_jetPoly (R : Type*) [CommRing R] (n : ℕ) :
    (jetStep R n).comp (jetPoly R (n + 1)) = jetPoly R n := rfl

private theorem affineJetStepInclusion (R : Type u) [CommRing R] (n : ℕ) :
    affineSpecMap (jetStep R n) ≫ jetInclusion R (n + 1) = jetInclusion R n := by
  rw [jetInclusion, ← affineSpecMap_comp, jetStep_jetPoly, jetInclusion]

private theorem jetMap_natural {R T : Type*} [CommRing R] [CommRing T]
    (n : ℕ) (f : R →+* T) :
    (jetMap n f).comp (jetStep R n) = (jetStep T n).comp (jetMap (n + 1) f) :=
  jetLift_step n _ _

private theorem jetTwist_natural {R : Type*} [CommRing R] (n : ℕ)
    (e : R) (he : e ^ 2 = 0) (v : R[X]) (hv : constantCoeff v = 0) :
    (jetTwist n e he v hv).comp (jetStep R n) = (jetStep R n).comp (jetTwist (n + 1) e he v hv) :=
  jetLift_step n _ _

private theorem jetSubst_natural {R : Type*} [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) :
    (jetSubst n h h0).comp (jetStep R n) = (jetStep R n).comp (jetSubst (n + 1) h h0) := by
  unfold jetSubst
  apply jetLift_step

variable (R : Type u) [CommRing R] (t : R) (e : Localization.Away t) (he : e ^ 2 = 0)
  (v : (Localization.Away t)[X]) (hv : constantCoeff v = 0)

private def doubledJetTransition (n : ℕ) :
    doubledJet R t e he v hv n ⟶ doubledJet R t e he v hv (n + 1) :=
  pushout.map _ _ _ _ (affineSpecMap (jetStep R n)) (affineSpecMap (jetStep R n))
    (affineSpecMap (jetStep (Localization.Away t) n))
    (by simp only [jetLineOverlap, ← affineSpecMap_comp, jetMap_natural])
    (by
      simp only [jetTwistedOverlap, ← affineSpecMap_comp]
      rw [RingHom.comp_assoc, jetMap_natural, ← RingHom.comp_assoc,
        jetTwist_natural, RingHom.comp_assoc])

private theorem doubledJetTransition_fac (n : ℕ) :
    doubledJetTransition R t e he v hv n ≫ doubledJetInclusion R t e he v hv (n + 1) =
      doubledJetInclusion R t e he v hv n := by
  apply pushout.hom_ext
  · simp only [doubledJetTransition, doubledJetInclusion, pushout.map, pushout.inl_desc_assoc,
      pushout.inl_desc, Category.assoc]
    rw [← Category.assoc, affineJetStepInclusion]
  · simp only [doubledJetTransition, doubledJetInclusion, pushout.map, pushout.inr_desc_assoc,
      pushout.inr_desc, Category.assoc]
    rw [← Category.assoc, affineJetStepInclusion]

set_option maxHeartbeats 600000 in
private theorem doubledJetIsoThickening_natural (k : ℕ) :
    doubledJetTransition R t e he v hv (k + 1) ≫ (doubledJetIsoThickening R t e he v hv (k + 1)).hom =
      (doubledJetIsoThickening R t e he v hv k).hom ≫
        OMA.S_mo_155487.nextThickening (doubledZero R t e he v hv) k := by
  let I := (doubledZero R t e he v hv).ker ^ ((k + 1) + 1)
  let J := (doubledZero R t e he v hv).ker ^ (k + 1)
  let a := doubledJetIsoThickening R t e he v hv k
  let b := doubledJetIsoThickening R t e he v hv (k + 1)
  let d := OMA.S_mo_155487.nextThickening (doubledZero R t e he v hv) k
  let j := doubledJetTransition R t e he v hv (k + 1)
  have hd : d ≫ I.subschemeι = J.subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have ha : a.hom ≫ J.subschemeι = doubledJetInclusion R t e he v hv (k + 1) :=
    doubledJetIsoThickening_fac R t e he v hv k
  have hb : b.hom ≫ I.subschemeι = doubledJetInclusion R t e he v hv (k + 1 + 1) :=
    doubledJetIsoThickening_fac R t e he v hv (k + 1)
  change j ≫ b.hom = a.hom ≫ d
  apply (cancel_mono I.subschemeι).mp
  exact (Category.assoc j b.hom I.subschemeι).trans
    ((congrArg (fun m => j ≫ m) hb).trans
    ((doubledJetTransition_fac R t e he v hv (k + 1)).trans
    (ha.symm.trans ((congrArg (fun m => a.hom ≫ m) hd.symm).trans
      (Category.assoc a.hom d I.subschemeι).symm))))

end JetCompatibility

noncomputable section CompletionIso

private theorem map_series_constant {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (h : PowerSeries R) (h0 : PowerSeries.constantCoeff h = 0) :
    PowerSeries.constantCoeff (PowerSeries.map f h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]

private theorem map_series_equation {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (h : PowerSeries R)
    (hh : (PowerSeries.X : PowerSeries R) ^ 2 * (1 - PowerSeries.X ^ 2) *
      PowerSeries.derivative R h = h ^ 2) :
    (PowerSeries.X : PowerSeries T) ^ 2 * (1 - PowerSeries.X ^ 2) *
      PowerSeries.derivative T (PowerSeries.map f h) = (PowerSeries.map f h) ^ 2 := by
  simpa only [map_pow, map_mul, map_sub, map_one, PowerSeries.map_X, map_powerSeries_derivative]
    using congrArg (PowerSeries.map f) hh

private theorem jetSubst_const {R : Type*} [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) (a : R) :
    jetSubst n h h0 (jetMk R n (PowerSeries.C a)) = jetMk R n (PowerSeries.C a) := by
  rw [jetSubst_mk, PowerSeries.subst_C, ← PowerSeries.C_apply]

private theorem jetSubst_map {R T : Type*} [CommRing R] [CommRing T]
    (n : ℕ) (f : R →+* T) (h : PowerSeries R) (h0 : PowerSeries.constantCoeff h = 0) :
    (jetMap n f).comp (jetSubst n h h0) =
      (jetSubst n (PowerSeries.map f h) (map_series_constant f h h0)).comp (jetMap n f) := by
  apply jetExt
  · intro a
    simp only [RingHom.comp_apply, jetSubst_const, jetMap_mk, PowerSeries.map_C]
  · have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
    have ks := PowerSeries.HasSubst.of_constantCoeff_zero' (map_series_constant f h h0)
    simp only [RingHom.comp_apply, jetSubst_mk, jetMap_mk, PowerSeries.map_X,
      PowerSeries.subst_X hs, PowerSeries.subst_X ks]

private theorem jetSubst_projection (R : Type u) [CommRing R] (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) :
    affineSpecMap (jetSubst n h h0) ≫ jetInclusion R n ≫ affineLineProjection R =
      jetInclusion R n ≫ affineLineProjection R := by
  rw [jetInclusion, affineLineProjection, ← affineSpecMap_comp,
    ← affineSpecMap_comp]
  congr 1
  apply RingHom.ext
  intro a
  change jetSubst n h h0 (jetMk R n ((C a : R[X]) : PowerSeries R)) =
    jetMk R n ((C a : R[X]) : PowerSeries R)
  rw [Polynomial.coe_C, jetSubst_const]

variable (R : Type u) [CommRing R] (t : R) (e : Localization.Away t) (he : e ^ 2 = 0)

private abbrev overlapP : (Localization.Away t)[X] := X ^ 2 * (1 - X ^ 2)
private abbrev overlapQ : (Localization.Away t)[X] := X ^ 2

private theorem overlapP_zero : constantCoeff (overlapP R t) = 0 := by simp [overlapP]
private theorem overlapQ_zero : constantCoeff (overlapQ R t) = 0 := by simp [overlapQ]

variable (h : PowerSeries R) (h0 : PowerSeries.constantCoeff h = 0)
  (h1 : IsUnit (PowerSeries.coeff 1 h))
  (hh : (PowerSeries.X : PowerSeries R) ^ 2 * (1 - PowerSeries.X ^ 2) *
    PowerSeries.derivative R h = h ^ 2)

private def doubledJetCoord (n : ℕ) :
    doubledJet R t e he (overlapP R t) (overlapP_zero R t) n ⟶
      doubledJet R t e he (overlapQ R t) (overlapQ_zero R t) n :=
  let a := affineSpecMap (jetSubst n h h0)
  let k := PowerSeries.map (algebraMap R (Localization.Away t)) h
  let k0 := map_series_constant (algebraMap R (Localization.Away t)) h h0
  let b := affineSpecMap (jetSubst n k k0)
  pushout.map _ _ _ _ a a b
    (by
      simp only [a, b, jetLineOverlap, ← affineSpecMap_comp]
      rw [jetSubst_map])
    (by
      simp only [a, b, jetTwistedOverlap, ← affineSpecMap_comp]
      rw [RingHom.comp_assoc,
        jetTwist_conj n (algebraMap R (Localization.Away t)) e he h h0 hh])

private theorem affineJetCoord_isIso (n : ℕ) (h : PowerSeries R)
    (h0 : PowerSeries.constantCoeff h = 0) (h1 : IsUnit (PowerSeries.coeff 1 h)) :
    IsIso (affineSpecMap (jetSubst n h h0)) := by
  change IsIso (Spec.map (RingEquiv.toCommRingCatIso (jetSubstEquiv n h h0 h1)).hom)
  infer_instance

include h1 in
private theorem doubledJetCoord_isIso (n : ℕ) :
    IsIso (doubledJetCoord R t e he h h0 hh n) := by
  let f := algebraMap R (Localization.Away t)
  let k := PowerSeries.map f h
  let k0 := map_series_constant f h h0
  have k1 : IsUnit (PowerSeries.coeff 1 k) := by
    rw [show k = PowerSeries.map f h from rfl, PowerSeries.coeff_map]
    exact h1.map f
  letI := affineJetCoord_isIso R n h h0 h1
  letI := affineJetCoord_isIso (Localization.Away t) n k k0 k1
  unfold doubledJetCoord
  dsimp only
  infer_instance

private theorem doubledJetCoord_projection (n : ℕ) :
    doubledJetCoord R t e he h h0 hh n ≫
      doubledJetInclusion R t e he (overlapQ R t) (overlapQ_zero R t) n ≫
      doubledProjection R t e he (overlapQ R t) =
    doubledJetInclusion R t e he (overlapP R t) (overlapP_zero R t) n ≫
      doubledProjection R t e he (overlapP R t) := by
  apply pushout.hom_ext
  · simp only [doubledJetCoord, doubledJetInclusion, doubledProjection, pushout.map,
      pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc]
    rw [← Category.assoc (jetInclusion R n), ← Category.assoc (affineSpecMap (jetSubst n h h0)),
      jetSubst_projection]
  · simp only [doubledJetCoord, doubledJetInclusion, doubledProjection, pushout.map,
      pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc]
    rw [← Category.assoc (jetInclusion R n), ← Category.assoc (affineSpecMap (jetSubst n h h0)),
      jetSubst_projection]

private theorem doubledJetCoord_natural (n : ℕ) :
    doubledJetTransition R t e he (overlapP R t) (overlapP_zero R t) n ≫
      doubledJetCoord R t e he h h0 hh (n + 1) =
    doubledJetCoord R t e he h h0 hh n ≫
      doubledJetTransition R t e he (overlapQ R t) (overlapQ_zero R t) n := by
  apply pushout.hom_ext
  · simp only [doubledJetTransition, doubledJetCoord, pushout.map, pushout.inl_desc_assoc,
      pushout.inl_desc, Category.assoc]
    rw [← Category.assoc, ← Category.assoc, ← affineSpecMap_comp, ← affineSpecMap_comp,
      jetSubst_natural]
  · simp only [doubledJetTransition, doubledJetCoord, pushout.map, pushout.inr_desc_assoc,
      pushout.inr_desc, Category.assoc]
    rw [← Category.assoc, ← Category.assoc, ← affineSpecMap_comp, ← affineSpecMap_comp,
      jetSubst_natural]

include h h0 h1 hh in
private theorem doubledLine_completions :
    OMA.S_mo_155487.IsomorphicCompletions
      (doubledProjection R t e he (overlapP R t))
      (doubledProjection R t e he (overlapQ R t))
      (doubledZero R t e he (overlapP R t) (overlapP_zero R t))
      (doubledZero R t e he (overlapQ R t) (overlapQ_zero R t)) := by
  let a := doubledJetIsoThickening R t e he (overlapP R t) (overlapP_zero R t)
  let b := doubledJetIsoThickening R t e he (overlapQ R t) (overlapQ_zero R t)
  let c (k : ℕ) := by
    letI := doubledJetCoord_isIso R t e he h h0 h1 hh (k + 1)
    exact asIso (doubledJetCoord R t e he h h0 hh (k + 1))
  refine ⟨fun k => (a k).symm ≪≫ c k ≪≫ b k, ?_, ?_⟩
  · intro k
    apply (cancel_epi (a k).hom).mp
    simp only [a, b, c, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.hom_inv_id_assoc,
      Category.assoc, OMA.S_mo_155487.thickeningToBase]
    have ha := doubledJetIsoThickening_fac R t e he (overlapP R t) (overlapP_zero R t) k
    have hb := doubledJetIsoThickening_fac R t e he (overlapQ R t) (overlapQ_zero R t) k
    rw [show _ ≫ _ ≫ _ = _ from (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ doubledProjection R t e he (overlapQ R t)) hb),
      doubledJetCoord_projection]
    exact (congrArg (fun f => f ≫ doubledProjection R t e he (overlapP R t)) ha).symm.trans
      (Category.assoc _ _ _)
  · intro k
    apply (cancel_epi (a k).hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have ha := doubledJetIsoThickening_natural R t e he (overlapP R t) (overlapP_zero R t) k
    have hb := doubledJetIsoThickening_natural R t e he (overlapQ R t) (overlapQ_zero R t) k
    change _ ≫ _ ≫ (a (k + 1)).inv ≫ (c (k + 1)).hom ≫ (b (k + 1)).hom =
      (c k).hom ≫ (b k).hom ≫ _
    rw [← Category.assoc (a k).hom, ← show _ = (a k).hom ≫ _ from ha,
      Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
    dsimp only [c, asIso_hom]
    rw [doubledJetCoord_natural, Category.assoc,
      show _ ≫ (b (k + 1)).hom = (b k).hom ≫ _ from hb]

end CompletionIso

noncomputable section JetLimit

private theorem jetMk_eq_iff {R : Type*} [CommRing R] (n : ℕ) (p q : PowerSeries R) :
    jetMk R n p = jetMk R n q ↔ ∀ i < n, PowerSeries.coeff i p = PowerSeries.coeff i q := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, jetIdeal,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private def jetCoeff {R : Type*} [CommRing R] {n : ℕ} (i : ℕ) (z : Jet R n) : R :=
  PowerSeries.coeff i (Quotient.out z)

private theorem jetCoeff_mk {R : Type*} [CommRing R] {n i : ℕ} (hi : i < n) (p : PowerSeries R) :
    jetCoeff i (jetMk R n p) = PowerSeries.coeff i p :=
  (jetMk_eq_iff n _ _).mp (Quotient.out_eq (jetMk R n p)) i hi

private theorem jetCoeff_step {R : Type*} [CommRing R] {n i : ℕ} (hi : i < n) (z : Jet R (n + 1)) :
    jetCoeff i (jetStep R n z) = jetCoeff i z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [jetStep_mk, jetCoeff_mk hi, jetCoeff_mk (by omega : i < n + 1)]

private theorem jetCoeff_coherent {R : Type*} [CommRing R] {n i : ℕ} (hi : i < n)
    (z : ∀ n : ℕ, Jet R (n + 1)) (hz : ∀ n, jetStep R (n + 1) (z (n + 1)) = z n) :
    jetCoeff i (z i) = jetCoeff i (z (n - 1)) := by
  have H : ∀ j, i ≤ j → jetCoeff i (z i) = jetCoeff i (z j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [ih, ← hz j, jetCoeff_step (by omega)]
  exact H _ (by omega)

private def jetSeries {R : Type*} [CommRing R] (z : ∀ n : ℕ, Jet R (n + 1)) : PowerSeries R :=
  PowerSeries.mk fun n => jetCoeff n (z n)

private theorem jetSeries_mk {R : Type*} [CommRing R] (z : ∀ n : ℕ, Jet R (n + 1))
    (hz : ∀ n, jetStep R (n + 1) (z (n + 1)) = z n) (n : ℕ) :
    jetMk R (n + 1) (jetSeries z) = z n := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (z n)
  rw [← hp, jetMk_eq_iff]
  intro i hi
  rw [jetSeries, PowerSeries.coeff_mk, jetCoeff_coherent hi z hz,
    show n + 1 - 1 = n from Nat.add_sub_cancel .., ← hp, jetCoeff_mk hi]

private theorem jetMk_joint_injective {R : Type*} [CommRing R] {p q : PowerSeries R}
    (h : ∀ n, jetMk R (n + 1) p = jetMk R (n + 1) q) : p = q :=
  PowerSeries.ext fun n => (jetMk_eq_iff (n + 1) p q).mp (h n) n (Nat.lt_succ_self n)

private def jetSeriesHom {R C : Type*} [CommRing R] [CommRing C]
    (z : ∀ n : ℕ, C →+* Jet R (n + 1)) (hz : ∀ n c, jetStep R (n + 1) (z (n + 1) c) = z n c) :
    C →+* PowerSeries R where
  toFun c := jetSeries fun n => z n c
  map_one' := by apply jetMk_joint_injective; intro n; rw [jetSeries_mk _ (fun j => hz j 1), map_one, map_one]
  map_zero' := by apply jetMk_joint_injective; intro n; rw [jetSeries_mk _ (fun j => hz j 0), map_zero, map_zero]
  map_mul' a b := by
    apply jetMk_joint_injective
    intro n
    rw [map_mul, jetSeries_mk _ (fun j => hz j (a * b)), jetSeries_mk _ (fun j => hz j a),
      jetSeries_mk _ (fun j => hz j b), map_mul]
  map_add' a b := by
    apply jetMk_joint_injective
    intro n
    rw [map_add, jetSeries_mk _ (fun j => hz j (a + b)), jetSeries_mk _ (fun j => hz j a),
      jetSeries_mk _ (fun j => hz j b), map_add]

private theorem jetSeriesHom_mk {R C : Type*} [CommRing R] [CommRing C]
    (z : ∀ n : ℕ, C →+* Jet R (n + 1)) (hz : ∀ n c, jetStep R (n + 1) (z (n + 1) c) = z n c)
    (n : ℕ) (c : C) :
    jetMk R (n + 1) (jetSeriesHom z hz c) = z n c :=
  jetSeries_mk (fun j => z j c) (fun j => hz j c) n

private def jetZero (R : Type*) [CommRing R] (n : ℕ) (hn : n ≠ 0) : Jet R n →+* R :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff (by
    intro p hp
    rw [jetIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [zero_pow hn])

private theorem jetZero_mk (R : Type*) [CommRing R] (n : ℕ) (hn : n ≠ 0) (p : PowerSeries R) :
    jetZero R n hn (jetMk R n p) = PowerSeries.constantCoeff p := rfl

private theorem jetZero_surjective (R : Type*) [CommRing R] (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (jetZero R n hn) := by
  intro r
  exact ⟨jetMk R n (PowerSeries.C r), by simp [jetZero_mk]⟩

private theorem jetZero_ker_nilpotent (R : Type*) [CommRing R] (n : ℕ) (hn : n ≠ 0) :
    IsNilpotent (RingHom.ker (jetZero R n hn)) := by
  have he : RingHom.ker (jetZero R n hn) = Ideal.span {jetMk R n PowerSeries.X} := by
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change PowerSeries.constantCoeff p = 0 ↔ _
    rw [← PowerSeries.X_dvd_iff, Ideal.mem_span_singleton]
    constructor
    · exact fun h => map_dvd _ h
    · rintro ⟨z, hz⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hc := (jetMk_eq_iff n p (PowerSeries.X * q)).mp (hz.trans (map_mul _ _ _).symm)
        0 (Nat.pos_of_ne_zero hn)
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul] at hc
      exact PowerSeries.X_dvd_iff.mpr hc
  refine ⟨n, ?_⟩
  rw [he, Ideal.span_singleton_pow, ← map_pow, jetMk_X_pow, Ideal.span_singleton_zero]
  rfl

private theorem jetStep_surjective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Surjective (jetStep R n) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨jetMk R (n + 1) p, rfl⟩

end JetLimit

noncomputable section EtaleJetLift

private def jetZeroAlg (R : Type*) [CommRing R] (n : ℕ) :
    letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
    letI : Algebra R[X] R := (constantCoeff : R[X] →+* R).toAlgebra
    Jet R (n + 1) →ₐ[R[X]] R := by
  letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
  letI : Algebra R[X] R := (constantCoeff : R[X] →+* R).toAlgebra
  exact { jetZero R (n + 1) (Nat.succ_ne_zero _) with
    commutes' := fun p => by
      change PowerSeries.constantCoeff (p : PowerSeries R) = _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      rfl }

private theorem etale_ringHom_ext {R C J K : Type*}
    [CommRing R] [CommRing C] [CommRing J] [CommRing K]
    (a : R →+* C) (ha : a.Etale) (z : J →+* K) (hz : IsNilpotent (RingHom.ker z))
    (f g : C →+* J) (hs : f.comp a = g.comp a) (he : z.comp f = z.comp g) : f = g := by
  letI : Algebra R C := a.toAlgebra
  letI : Algebra R J := (g.comp a).toAlgebra
  letI : Algebra.Etale R C := ha
  let f' : C →ₐ[R] J := { f with commutes' := RingHom.congr_fun hs }
  let g' : C →ₐ[R] J := { g with commutes' := fun _ => rfl }
  have hfg : f' = g' := by
    apply Algebra.FormallyUnramified.ext_of_iInf (I := RingHom.ker z)
    · obtain ⟨k, hk⟩ := hz
      exact le_antisymm ((iInf_le _ k).trans hk.le) bot_le
    · intro x
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      change z (f x - g x) = 0
      rw [map_sub, sub_eq_zero]
      exact RingHom.congr_fun he x
  exact congrArg AlgHom.toRingHom hfg

private def etaleJetLift {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) :
    letI : Algebra R[X] C := a.toAlgebra
    letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
    C →ₐ[R[X]] Jet R (n + 1) := by
  letI : Algebra R[X] C := a.toAlgebra
  letI : Algebra R[X] R := (constantCoeff : R[X] →+* R).toAlgebra
  letI : Algebra.Etale R[X] C := ha
  let cA : C →ₐ[R[X]] R := { c with commutes' := RingHom.congr_fun hc }
  letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
  exact Algebra.FormallySmooth.liftOfSurjective cA (jetZeroAlg R n)
    (show Function.Surjective (jetZero R (n + 1) (Nat.succ_ne_zero _)) from jetZero_surjective R _ _)
    (show IsNilpotent (RingHom.ker (jetZero R (n + 1) (Nat.succ_ne_zero _))) from
      jetZero_ker_nilpotent R _ _)

private def etaleJetRing {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) :
    C →+* Jet R (n + 1) :=
  letI : Algebra R[X] C := a.toAlgebra
  letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
  (etaleJetLift a ha c hc n).toRingHom

private theorem etaleJetRing_a {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) :
    (etaleJetRing a ha c hc n).comp a = jetPoly R (n + 1) := by
  letI : Algebra R[X] C := a.toAlgebra
  letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
  exact RingHom.ext fun p => (etaleJetLift a ha c hc n).commutes p

private theorem etaleJetRing_zero {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) :
    (jetZero R (n + 1) (Nat.succ_ne_zero _)).comp (etaleJetRing a ha c hc n) = c := by
  letI : Algebra R[X] C := a.toAlgebra
  letI : Algebra R[X] R := (constantCoeff : R[X] →+* R).toAlgebra
  letI : Algebra.Etale R[X] C := ha
  letI : Algebra R[X] (Jet R (n + 1)) := (jetPoly R (n + 1)).toAlgebra
  apply RingHom.ext
  intro x
  change jetZeroAlg R n (etaleJetLift a ha c hc n x) = _
  unfold etaleJetLift
  exact Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ x

private theorem jetZero_step (R : Type*) [CommRing R] (n : ℕ) :
    (jetZero R (n + 1) (Nat.succ_ne_zero _)).comp (jetStep R (n + 1)) =
      jetZero R (n + 2) (Nat.succ_ne_zero _) := by
  apply RingHom.ext
  intro y
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective y
  change jetMk R (n + 2) p = y at hp
  rw [← hp, RingHom.comp_apply, jetStep_mk, jetZero_mk, jetZero_mk]

private theorem etaleJetRing_step {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) (x : C) :
    jetStep R (n + 1) (etaleJetRing a ha c hc (n + 1) x) = etaleJetRing a ha c hc n x := by
  have h := etale_ringHom_ext a ha (jetZero R (n + 1) (Nat.succ_ne_zero _))
    (jetZero_ker_nilpotent R (n + 1) (Nat.succ_ne_zero _))
    ((jetStep R (n + 1)).comp (etaleJetRing a ha c hc (n + 1))) (etaleJetRing a ha c hc n)
    (by rw [RingHom.comp_assoc, etaleJetRing_a, etaleJetRing_a, jetStep_jetPoly])
    (by rw [← RingHom.comp_assoc, jetZero_step, etaleJetRing_zero, etaleJetRing_zero])
  exact RingHom.congr_fun h x

private def etaleSeries {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) :
    C →+* PowerSeries R :=
  jetSeriesHom (etaleJetRing a ha c hc) (etaleJetRing_step a ha c hc)

private theorem etaleSeries_mk {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) (n : ℕ) :
    (jetMk R (n + 1)).comp (etaleSeries a ha c hc) = etaleJetRing a ha c hc n :=
  RingHom.ext fun x => jetSeriesHom_mk _ _ n x

private theorem etaleSeries_a {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) :
    (etaleSeries a ha c hc).comp a = Polynomial.coeToPowerSeries.ringHom := by
  apply RingHom.ext
  intro p
  apply jetMk_joint_injective
  intro n
  exact (DFunLike.congr_fun (etaleSeries_mk a ha c hc n) (a p)).trans
    (DFunLike.congr_fun (etaleJetRing_a a ha c hc n) p)

private theorem etaleSeries_zero {R C : Type*} [CommRing R] [CommRing C]
    (a : R[X] →+* C) (ha : a.Etale) (c : C →+* R) (hc : c.comp a = constantCoeff) :
    PowerSeries.constantCoeff.comp (etaleSeries a ha c hc) = c := by
  apply RingHom.ext
  intro p
  change jetZero R 1 (Nat.succ_ne_zero _) (jetMk R 1 (etaleSeries a ha c hc p)) = _
  exact (congrArg (jetZero R 1 (Nat.succ_ne_zero _))
    (DFunLike.congr_fun (etaleSeries_mk a ha c hc 0) p)).trans
    (DFunLike.congr_fun (etaleJetRing_zero a ha c hc 0) p)

end EtaleJetLift

noncomputable section CommonChart

private theorem squareZero_local (A : Type*) [CommRing A] [IsLocalRing A] :
    IsLocalRing (TrivSqZeroExt A A) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one] using IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

private theorem affineSpecMap_injective {R T : Type u} [CommRing R] [CommRing T] :
    Function.Injective (affineSpecMap : (R →+* T) → _) := by
  intro a b h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private def ringOfSpecMap {R T : CommRingCat.{u}} (e : Spec T ⟶ Spec R) : R →+* T :=
  (Spec.preimage e).hom

private theorem affineSpecMap_ringOfSpecMap {R T : CommRingCat.{u}} (e : Spec T ⟶ Spec R) :
    affineSpecMap (ringOfSpecMap e) = e := Spec.map_preimage e

private structure CommonChart (R : Type u) [CommRing R] {U X Y : Scheme.{u}}
    (s : Spec (CommRingCat.of R) ⟶ U) (f : U ⟶ X) (g : U ⟶ Y)
    (iX : Spec (CommRingCat.of R[X]) ⟶ X) (iY : Spec (CommRingCat.of R[X]) ⟶ Y) where
  C : CommRingCat.{u}
  emb : Spec C ⟶ U
  a : R[X] →+* C
  b : R[X] →+* C
  c : C →+* R
  a_etale : a.Etale
  b_etale : b.Etale
  a_fac : affineSpecMap a ≫ iX = emb ≫ f
  b_fac : affineSpecMap b ≫ iY = emb ≫ g
  c_fac : affineSpecMap c ≫ emb = s
  ca : c.comp a = constantCoeff
  cb : c.comp b = constantCoeff

set_option maxHeartbeats 500000 in
private theorem commonChart_exists (R : Type u) [CommRing R] [IsLocalRing R]
    {U X Y : Scheme.{u}} (s : Spec (CommRingCat.of R) ⟶ U)
    (f : U ⟶ X) (g : U ⟶ Y) [Etale f] [Etale g]
    (iX : Spec (CommRingCat.of R[X]) ⟶ X) (iY : Spec (CommRingCat.of R[X]) ⟶ Y)
    [IsOpenImmersion iX] [IsOpenImmersion iY]
    (hsX : s ≫ f = affineLineZero R ≫ iX) (hsY : s ≫ g = affineLineZero R ≫ iY) :
    Nonempty (CommonChart R s f g iX iY) := by
  let z := s (IsLocalRing.closedPoint R)
  let W := f ⁻¹ᵁ iX.opensRange ⊓ g ⁻¹ᵁ iY.opensRange
  have hz : z ∈ W := by
    change f z ∈ Set.range iX ∧ g z ∈ Set.range iY
    constructor
    · exact ⟨affineLineZero R (IsLocalRing.closedPoint R),
        (congrArg (fun m : Spec (CommRingCat.of R) ⟶ X => m (IsLocalRing.closedPoint R)) hsX).symm⟩
    · exact ⟨affineLineZero R (IsLocalRing.closedPoint R),
        (congrArg (fun m : Spec (CommRingCat.of R) ⟶ Y => m (IsLocalRing.closedPoint R)) hsY).symm⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVW⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open hz W.2
  let emb := hV.fromSpec
  letI : IsOpenImmersion emb := hV.isOpenImmersion_fromSpec
  have himage : Set.range emb = V := hV.range_fromSpec
  let A := IsOpenImmersion.lift iX (emb ≫ f) (by
    rintro _ ⟨x, rfl⟩
    have hx : emb x ∈ W := hVW (himage ▸ ⟨x, rfl⟩)
    exact hx.1)
  let B := IsOpenImmersion.lift iY (emb ≫ g) (by
    rintro _ ⟨x, rfl⟩
    have hx : emb x ∈ W := hVW (himage ▸ ⟨x, rfl⟩)
    exact hx.2)
  let C := IsOpenImmersion.lift emb s (by
    rintro _ ⟨x, rfl⟩
    rw [himage]
    have hs := IsLocalRing.closedPoint_mem_iff (s ⁻¹ᵁ V) |>.mp hzV
    change x ∈ s ⁻¹ᵁ V
    rw [hs]
    trivial)
  have hA : A ≫ iX = emb ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hB : B ≫ iY = emb ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hC : C ≫ emb = s := IsOpenImmersion.lift_fac emb s _
  haveI : Etale (A ≫ iX) := hA.symm ▸ (inferInstanceAs (Etale (emb ≫ f)))
  haveI : Etale (B ≫ iY) := hB.symm ▸ (inferInstanceAs (Etale (emb ≫ g)))
  haveI : Etale A := Etale.of_comp A iX
  haveI : Etale B := Etale.of_comp B iY
  let a := ringOfSpecMap A
  let b := ringOfSpecMap B
  let c := ringOfSpecMap C
  have ha : affineSpecMap a = A := affineSpecMap_ringOfSpecMap A
  have hb : affineSpecMap b = B := affineSpecMap_ringOfSpecMap B
  have hc : affineSpecMap c = C := affineSpecMap_ringOfSpecMap C
  refine ⟨⟨_, emb, a, b, c, ?_, ?_, ha.symm ▸ hA, hb.symm ▸ hB, hc.symm ▸ hC, ?_, ?_⟩⟩
  · apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom a)).mp
    change Etale (affineSpecMap a)
    rw [ha]
    infer_instance
  · apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom b)).mp
    change Etale (affineSpecMap b)
    rw [hb]
    infer_instance
  · apply affineSpecMap_injective
    rw [affineSpecMap_comp, ha, hc]
    apply (cancel_mono iX).mp
    rw [Category.assoc, hA, ← Category.assoc, hC, hsX, affineLineZero]
  · apply affineSpecMap_injective
    rw [affineSpecMap_comp, hb, hc]
    apply (cancel_mono iY).mp
    rw [Category.assoc, hB, ← Category.assoc, hC, hsY, affineLineZero]

end CommonChart

private theorem CommonChart.base_eq {R : Type u} [CommRing R] {U X Y S : Scheme.{u}}
    {s : Spec (CommRingCat.of R) ⟶ U} {f : U ⟶ X} {g : U ⟶ Y}
    {iX : Spec (CommRingCat.of R[X]) ⟶ X} {iY : Spec (CommRingCat.of R[X]) ⟶ Y}
    {pX : X ⟶ S} {pY : Y ⟶ S} {iS : Spec (CommRingCat.of R) ⟶ S}
    [Mono iS] (L : CommonChart R s f g iX iY)
    (hf : f ≫ pX = g ≫ pY) (hX : iX ≫ pX = affineLineProjection R ≫ iS)
    (hY : iY ≫ pY = affineLineProjection R ≫ iS) :
    L.a.comp Polynomial.C = L.b.comp Polynomial.C := by
  apply affineSpecMap_injective
  rw [affineSpecMap_comp, affineSpecMap_comp]
  apply (cancel_mono iS).mp
  change (affineSpecMap L.a ≫ affineLineProjection R) ≫ iS =
    (affineSpecMap L.b ≫ affineLineProjection R) ≫ iS
  calc
    _ = (L.emb ≫ f) ≫ pX :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => affineSpecMap L.a ≫ m) hX.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ pX) L.a_fac)))
    _ = (L.emb ≫ g) ≫ pY :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => L.emb ≫ m) hf).trans
        (Category.assoc _ _ _).symm)
    _ = _ :=
      ((Category.assoc _ _ _).trans ((congrArg (fun m => affineSpecMap L.b ≫ m) hY.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ pY) L.b_fac)))).symm

open scoped TensorProduct

private theorem integral_of_etale_chart
    {R C K L : Type*} [CommRing R] [CommRing C] [Field K] [Field L] [Algebra K L]
    (a : R →+* C) (ha : a.Etale) (j : R →+* K) (b : C →+* L)
    (hb : b.comp a = (algebraMap K L).comp j) (x : C) :
    IsIntegral K (b x) := by
  letI : Algebra R C := a.toAlgebra
  letI : Algebra R K := j.toAlgebra
  letI : Algebra R L := ((algebraMap K L).comp j).toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.Etale R C := ha
  let ψ : C →ₐ[R] L := { b with commutes' := RingHom.congr_fun hb }
  let T := K ⊗[R] C
  letI : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  let θ : T →ₐ[K] L :=
    Algebra.TensorProduct.lift (Algebra.ofId K L) ψ (fun _ _ => Commute.all _ _)
  have hi : IsIntegral K ((1 : K) ⊗ₜ[R] x) :=
    Algebra.IsIntegral.isIntegral (R := K) _
  have hm := IsIntegral.map θ hi
  change IsIntegral K (Algebra.TensorProduct.lift (Algebra.ofId K L) ψ _ (1 ⊗ₜ[R] x)) at hm
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at hm
  exact hm

section OverlapDescent

open PowerSeries

private theorem squareZero_inl_mul_injective {A : Type*} [CommRing A] [IsDomain A]
    {t : A} (ht : t ≠ 0) :
    Function.Injective (fun r : TrivSqZeroExt A A => TrivSqZeroExt.inl t * r) := by
  intro a b h
  apply TrivSqZeroExt.ext
  · have h₁ := congrArg TrivSqZeroExt.fst h
    change t * a.fst = t * b.fst at h₁
    exact mul_left_cancel₀ ht h₁
  · have h₂ := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      smul_zero, add_zero, smul_eq_mul] at h₂
    exact mul_left_cancel₀ ht h₂

private theorem squareZero_localization_injective {A : Type*} [CommRing A] [IsDomain A]
    {t : A} (ht : t ≠ 0) :
    Function.Injective (algebraMap (TrivSqZeroExt A A)
      (Localization.Away (TrivSqZeroExt.inl t : TrivSqZeroExt A A))) := by
  refine IsLocalization.injective (M := Submonoid.powers (TrivSqZeroExt.inl t : TrivSqZeroExt A A))
    (Localization.Away (TrivSqZeroExt.inl t : TrivSqZeroExt A A)) ?_
  rintro a ⟨n, rfl⟩
  apply pow_mem
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z hz
  rw [mul_comm] at hz
  exact squareZero_inl_mul_injective ht (hz.trans (mul_zero _).symm)

private theorem series_overlap_clear {R : Type*} [CommRing R] (t ε : R)
    (hinj : Function.Injective (algebraMap R (Localization.Away t)))
    (f g : PowerSeries R)
    (h : let l := algebraMap R (Localization.Away t)
         let e := l ε * IsLocalization.Away.invSelf t
         let F := PowerSeries.map l f
         let G := PowerSeries.map l g
         F + PowerSeries.C e * F ^ 2 =
           G + PowerSeries.C e * (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) * PowerSeries.derivative (Localization.Away t) G) :
    PowerSeries.C t * (g - f) = PowerSeries.C ε *
      (f ^ 2 -
        PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) * PowerSeries.derivative R g) := by
  let l := algebraMap R (Localization.Away t)
  have hmul : l t * (l ε * IsLocalization.Away.invSelf t) = l ε := by
    rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  apply PowerSeries.map_injective _ hinj
  simp only [map_mul, map_sub, PowerSeries.map_C, map_pow, PowerSeries.map_X, map_one, map_powerSeries_derivative]
  have h₁ := congrArg (fun p : PowerSeries (Localization.Away t) => PowerSeries.C (l t) * p) h
  try dsimp only at h₁
  have h₂ : PowerSeries.C (l t) * PowerSeries.C (l ε * IsLocalization.Away.invSelf t) = PowerSeries.C (l ε) := by
    rw [← map_mul, hmul]
  change PowerSeries.C (l t) * (_ + PowerSeries.C (l ε * IsLocalization.Away.invSelf t) * _) =
    PowerSeries.C (l t) * (_ + PowerSeries.C (l ε * IsLocalization.Away.invSelf t) * _ * _) at h₁
  simp only [mul_add, ← mul_assoc, h₂] at h₁
  linear_combination -h₁

end OverlapDescent

noncomputable section EtaleOverlap

private theorem etale_eq_of_precomp_surjective {V T U X : Scheme.{u}}
    (q : V ⟶ T) (hq : Function.Surjective q) (f : U ⟶ X) [Etale f]
    (a b : T ⟶ U) (hab : a ≫ f = b ≫ f) (he : q ≫ a = q ≫ b) : a = b := by
  let d := pullback.diagonal f
  let k := pullback.lift a b hab
  haveI : IsOpenImmersion d := inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  have hka : k ≫ pullback.fst f f = a := pullback.lift_fst a b hab
  have hkb : k ≫ pullback.snd f f = b := pullback.lift_snd a b hab
  have hda : d ≫ pullback.fst f f = 𝟙 U := pullback.diagonal_fst f
  have hdb : d ≫ pullback.snd f f = 𝟙 U := pullback.diagonal_snd f
  have hqk : q ≫ k = (q ≫ a) ≫ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hka, hda, Category.comp_id]
    · simpa only [Category.assoc, hkb, hdb, Category.comp_id] using he.symm
  have hr : Set.range k ⊆ Set.range d := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hq x
    refine ⟨a (q y), ?_⟩
    exact (congrArg (fun m : V ⟶ pullback f f => m y) hqk).symm
  have h := IsOpenImmersion.lift_fac d k hr
  calc
    a = k ≫ pullback.fst f f := hka.symm
    _ = k ≫ pullback.snd f f := by rw [← h, Category.assoc, Category.assoc, hda, hdb]
    _ = b := hkb

private theorem jetZero_spec_surjective (R : Type u) [CommRing R] (n : ℕ) :
    Function.Surjective (affineSpecMap (jetZero R (n + 1) (Nat.succ_ne_zero _))) := by
  let z := jetZero R (n + 1) (Nat.succ_ne_zero _)
  change Function.Surjective (PrimeSpectrum.comap z)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _
    (jetZero_surjective R (n + 1) (Nat.succ_ne_zero _))]
  apply Set.eq_univ_of_forall
  intro x
  rw [PrimeSpectrum.mem_zeroLocus]
  intro y hy
  obtain ⟨k, hk⟩ := jetZero_ker_nilpotent R (n + 1) (Nat.succ_ne_zero _)
  have hyk : y ^ k ∈ (RingHom.ker z) ^ k := Ideal.pow_mem_pow hy k
  rw [hk] at hyk
  change y ^ k ∈ (⊥ : Ideal (Jet R (n + 1))) at hyk
  rw [Ideal.mem_bot] at hyk
  apply x.isPrime.mem_of_pow_mem k
  rw [hyk]
  exact x.asIdeal.zero_mem

private theorem powerSeries_constantCoeff_map {R T : Type*} [CommRing R] [CommRing T]
    (l : R →+* T) (p : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map l p) = l (PowerSeries.constantCoeff p) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem etaleChart_transition
    {R : Type u} [CommRing R] (t : R) (e : Localization.Away t) (he : e ^ 2 = 0)
    (P Q : (Localization.Away t)[X]) (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0)
    {U : Scheme.{u}} (s : doubledBase R t ⟶ U)
    (f : U ⟶ doubledLine R t e he P) (g : U ⟶ doubledLine R t e he Q) [Etale f]
    (L : CommonChart R (pushout.inl _ _ ≫ s) f g (pushout.inl _ _) (pushout.inl _ _))
    (M : CommonChart R (pushout.inr _ _ ≫ s) f g (pushout.inr _ _) (pushout.inr _ _))
    (hL : L.a.comp C = L.b.comp C) :
    let B := Localization.Away t
    let l := algebraMap R B
    let F := PowerSeries.map l (etaleSeries L.a L.a_etale L.c L.ca (L.b X))
    let G := PowerSeries.map l (etaleSeries M.a M.a_etale M.c M.ca (M.b X))
    (Polynomial.eval₂RingHom PowerSeries.C F) ((squareZero_polynomial_equiv e he Q).toRingHom X) =
      seriesTwist e he (P : PowerSeries B) G := by
  let B := Localization.Away t
  let l := algebraMap R B
  let η := etaleSeries L.a L.a_etale L.c L.ca
  let θ := etaleSeries M.a M.a_etale M.c M.ca
  let F := PowerSeries.map l (η (L.b X))
  let G := PowerSeries.map l (θ (M.b X))
  let β : B[X] →+* PowerSeries B := Polynomial.eval₂RingHom PowerSeries.C F
  let jLX : Spec (CommRingCat.of R[X]) ⟶ doubledLine R t e he P := pushout.inl _ _
  let jRX : Spec (CommRingCat.of R[X]) ⟶ doubledLine R t e he P := pushout.inr _ _
  let jLY : Spec (CommRingCat.of R[X]) ⟶ doubledLine R t e he Q := pushout.inl _ _
  let jRY : Spec (CommRingCat.of R[X]) ⟶ doubledLine R t e he Q := pushout.inr _ _
  have hβ : β.comp (Polynomial.mapRingHom l) = (PowerSeries.map l).comp (η.comp L.b) := by
    apply Polynomial.ringHom_ext
    · intro r
      have hr := DFunLike.congr_fun hL r
      change L.a (C r) = L.b (C r) at hr
      have ha := DFunLike.congr_fun (etaleSeries_a L.a L.a_etale L.c L.ca) (C r)
      change η (L.a (C r)) = ((C r : R[X]) : PowerSeries R) at ha
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← hr, ha, Polynomial.coe_C, PowerSeries.map_C]
      simp [β]
    · simp [β, F]
  change β ((squareZero_polynomial_equiv e he Q).toRingHom X) =
    seriesTwist e he (P : PowerSeries B) G
  apply jetMk_joint_injective
  intro k
  let n := k + 1
  let LA := etaleJetRing L.a L.a_etale L.c L.ca k
  let MA := etaleJetRing M.a M.a_etale M.c M.ca k
  let a := jetLineOverlap R t n ≫ affineSpecMap LA ≫ L.emb
  let b := jetTwistedOverlap R t e he P hP n ≫ affineSpecMap MA ≫ M.emb
  have ha : a ≫ f = jetInclusion B n ≫ lineOverlap R t ≫ jLX := by
    simp only [a, Category.assoc, ← L.a_fac]
    rw [← Category.assoc (affineSpecMap LA), ← affineSpecMap_comp,
      show LA.comp L.a = jetPoly R n from etaleJetRing_a L.a L.a_etale L.c L.ca k]
    change jetLineOverlap R t n ≫ jetInclusion R n ≫ jLX =
      jetInclusion B n ≫ lineOverlap R t ≫ jLX
    rw [← Category.assoc, ← jetLine_condition, Category.assoc]
  have hb : b ≫ f = jetInclusion B n ≫ twistedOverlap R t e he P ≫ jRX := by
    simp only [b, Category.assoc, ← M.a_fac]
    rw [← Category.assoc (affineSpecMap MA), ← affineSpecMap_comp,
      show MA.comp M.a = jetPoly R n from etaleJetRing_a M.a M.a_etale M.c M.ca k]
    change jetTwistedOverlap R t e he P hP n ≫ jetInclusion R n ≫ jRX =
      jetInclusion B n ≫ twistedOverlap R t e he P ≫ jRX
    rw [← Category.assoc, ← jetTwisted_condition, Category.assoc]
  have hab : a ≫ f = b ≫ f := by rw [ha, hb, pushout.condition]
  let z := affineSpecMap (jetZero B n (Nat.succ_ne_zero _))
  have hzL :
      z ≫ jetLineOverlap R t n =
        baseOverlap R t ≫ affineSpecMap (jetZero R n (Nat.succ_ne_zero _)) := by
    simp only [z, jetLineOverlap, baseOverlap, ← affineSpecMap_comp]
    congr 1
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change PowerSeries.constantCoeff (PowerSeries.map l p) = l (PowerSeries.constantCoeff p)
    exact powerSeries_constantCoeff_map _ _
  have hzM :
      z ≫ jetTwistedOverlap R t e he P hP n =
        baseOverlap R t ≫ affineSpecMap (jetZero R n (Nat.succ_ne_zero _)) := by
    simp only [z, jetTwistedOverlap, baseOverlap, ← affineSpecMap_comp]
    congr 1
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change PowerSeries.constantCoeff (seriesTwist e he (P : PowerSeries B) (PowerSeries.map l p)) =
      l (PowerSeries.constantCoeff p)
    simp [seriesTwist_apply, show P.coeff 0 = 0 from hP, powerSeries_constantCoeff_map]
  have hza : z ≫ a = (baseOverlap R t ≫ pushout.inl _ _) ≫ s := by
    rw [show z ≫ a = (z ≫ jetLineOverlap R t n) ≫ affineSpecMap LA ≫ L.emb by
      simp [a, Category.assoc], hzL, Category.assoc, ← Category.assoc (affineSpecMap (jetZero R n _)),
      ← affineSpecMap_comp, etaleJetRing_zero, L.c_fac, Category.assoc]
  have hzb : z ≫ b = (baseOverlap R t ≫ pushout.inr _ _) ≫ s := by
    rw [show z ≫ b = (z ≫ jetTwistedOverlap R t e he P hP n) ≫ affineSpecMap MA ≫ M.emb by
      simp [b, Category.assoc], hzM, Category.assoc, ← Category.assoc (affineSpecMap (jetZero R n _)),
      ← affineSpecMap_comp, etaleJetRing_zero, M.c_fac, Category.assoc]
  have heq : a = b := etale_eq_of_precomp_surjective z (jetZero_spec_surjective B k) f a b hab
    (by rw [hza, hzb, pushout.condition])
  let δ := affineSpecMap ((jetMk B n).comp β)
  have hleft : (jetMap n l).comp (LA.comp L.b) =
      ((jetMk B n).comp β).comp (Polynomial.mapRingHom l) := by
    apply RingHom.ext
    intro p
    have hp := RingHom.congr_fun hβ p
    change β ((Polynomial.mapRingHom l) p) = PowerSeries.map l (η (L.b p)) at hp
    change jetMap n l (LA (L.b p)) = jetMk B n (β ((Polynomial.mapRingHom l) p))
    rw [hp]
    change jetMap n l (LA (L.b p)) = jetMk B n (PowerSeries.map l (η (L.b p)))
    rw [show LA (L.b p) = jetMk R n (η (L.b p)) from
      (RingHom.congr_fun (etaleSeries_mk L.a L.a_etale L.c L.ca k) (L.b p)).symm,
      jetMap_mk]
  have hag : a ≫ g = δ ≫ lineOverlap R t ≫ jLY := by
    simp only [a, Category.assoc, ← L.b_fac]
    change jetLineOverlap R t n ≫ affineSpecMap LA ≫ affineSpecMap L.b ≫ jLY =
      δ ≫ lineOverlap R t ≫ jLY
    rw [← Category.assoc δ, ← Category.assoc (affineSpecMap LA),
      ← Category.assoc (jetLineOverlap R t n)]
    simp only [δ, jetLineOverlap, lineOverlap, ← affineSpecMap_comp]
    exact congrArg (fun h => affineSpecMap h ≫ jLY) hleft
  have hbg : b ≫ g =
      affineSpecMap ((jetMk B n).comp
        ((seriesTwist e he (P : PowerSeries B)).comp
          ((PowerSeries.map l).comp (θ.comp M.b)))) ≫ jRY := by
    simp only [b, Category.assoc, ← M.b_fac]
    rw [← Category.assoc (affineSpecMap MA), ← Category.assoc (jetTwistedOverlap R t e he P hP n)]
    congr 1
    simp only [jetTwistedOverlap, ← affineSpecMap_comp]
    congr 1
    apply RingHom.ext
    intro p
    change jetTwist n e he P hP (jetMap n l (MA (M.b p))) =
      jetMk B n (seriesTwist e he (P : PowerSeries B) (PowerSeries.map l (θ (M.b p))))
    rw [show MA (M.b p) = jetMk R n (θ (M.b p)) from
      (RingHom.congr_fun (etaleSeries_mk M.a M.a_etale M.c M.ca k) (M.b p)).symm,
      jetMap_mk, jetTwist_mk, seriesTwist_apply]
  have hy : δ ≫ twistedOverlap R t e he Q ≫ jRY = b ≫ g := by
    rw [← pushout.condition, ← hag, heq]
  rw [hbg, ← Category.assoc] at hy
  have hy' := (cancel_mono jRY).mp hy
  simp only [δ, twistedOverlap, lineOverlap, ← affineSpecMap_comp] at hy'
  have hp := DFunLike.congr_fun (affineSpecMap_injective hy') (X : R[X])
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X] at hp
  exact hp

end EtaleOverlap

noncomputable section SpecializedCoordinate

private theorem etaleSeries_coordinate_nonzero {R D K : Type*}
    [CommRing R] [CommRing D] [CommRing K] [Nontrivial K]
    (a b : R[X] →+* D) (ha : a.Etale) (hb : b.Etale) (c : D →+* R)
    (hca : c.comp a = constantCoeff) (hcb : c.comp b = constantCoeff)
    (hbase : a.comp C = b.comp C) (φ : R →+* K) :
    PowerSeries.map φ (etaleSeries a ha c hca (b X)) ≠ 0 := by
  intro hzero
  let η := etaleSeries a ha c hca
  let z := jetZero K 2 (by decide)
  let v := (jetMk K 2).comp ((PowerSeries.map φ).comp η)
  let w := (jetMk K 2).comp (PowerSeries.C.comp (φ.comp c))
  have haC (r : R) : η (a (C r)) = PowerSeries.C r := by
    simpa using RingHom.congr_fun (etaleSeries_a a ha c hca) (C r)
  have haX : η (a X) = PowerSeries.X := by
    simpa using RingHom.congr_fun (etaleSeries_a a ha c hca) X
  have hcaC (r : R) : c (a (C r)) = r := by
    simpa using RingHom.congr_fun hca (C r)
  have hcaX : c (a X) = 0 := by simpa using RingHom.congr_fun hca X
  have hcbX : c (b X) = 0 := by simpa using RingHom.congr_fun hcb X
  have hv : v.comp b = w.comp b := by
    apply Polynomial.ringHom_ext
    · intro r
      have hr : a (C r) = b (C r) := RingHom.congr_fun hbase r
      change jetMk K 2 (PowerSeries.map φ (η (b (C r)))) =
        jetMk K 2 (PowerSeries.C (φ (c (b (C r)))))
      rw [← hr, haC, PowerSeries.map_C, hcaC]
    · change jetMk K 2 (PowerSeries.map φ (η (b X))) =
        jetMk K 2 (PowerSeries.C (φ (c (b X))))
      simp [show PowerSeries.map φ (η (b X)) = 0 from hzero, hcbX]
  have he : z.comp v = z.comp w := by
    apply RingHom.ext
    intro p
    change PowerSeries.constantCoeff (PowerSeries.map φ (η p)) =
      PowerSeries.constantCoeff (PowerSeries.C (φ (c p)))
    rw [powerSeries_constantCoeff_map, PowerSeries.constantCoeff_C]
    exact congrArg φ (RingHom.congr_fun (etaleSeries_zero a ha c hca) p)
  have h := RingHom.congr_fun
    (etale_ringHom_ext b hb z (jetZero_ker_nilpotent K 2 (by decide)) v w hv he) (a X)
  change jetMk K 2 (PowerSeries.map φ (η (a X))) =
    jetMk K 2 (PowerSeries.C (φ (c (a X)))) at h
  rw [haX, PowerSeries.map_X, hcaX, map_zero, map_zero, map_zero] at h
  have ht := (jetMk_eq_iff 2 _ _).mp h 1 (by decide)
  simpa using ht

local instance : Algebra (RatFunc ℚ) SeriesField := seriesFieldRatAlgebra
local instance : IsScalarTower ℚ[X] (RatFunc ℚ) SeriesField := seriesFieldRatTower

private theorem integral_of_etale_series {R D : Type*} [CommRing R] [CommRing D]
    (a : R[X] →+* D) (ha : a.Etale) (c : D →+* R) (hc : c.comp a = constantCoeff)
    (φ : R →+* ℚ) (d : D) :
    IsIntegral (RatFunc ℚ)
      (algebraMap (PowerSeries ℚ) SeriesField (PowerSeries.map φ (etaleSeries a ha c hc d))) := by
  let j := (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom φ)
  let η := etaleSeries a ha c hc
  let b := (algebraMap (PowerSeries ℚ) SeriesField).comp ((PowerSeries.map φ).comp η)
  refine integral_of_etale_chart a ha j b ?_ d
  apply RingHom.ext
  intro p
  change algebraMap (PowerSeries ℚ) SeriesField (PowerSeries.map φ (η (a p))) =
    algebraMap (RatFunc ℚ) SeriesField (algebraMap ℚ[X] (RatFunc ℚ) (p.map φ))
  rw [show η (a p) = (p : PowerSeries R) from RingHom.congr_fun (etaleSeries_a a ha c hc) p,
    ← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) SeriesField,
    IsScalarTower.algebraMap_apply ℚ[X] (PowerSeries ℚ) SeriesField]
  congr 1
  apply PowerSeries.ext
  intro i
  change PowerSeries.coeff i (PowerSeries.map φ (p : PowerSeries R)) =
    PowerSeries.coeff i ((p.map φ : ℚ[X]) : PowerSeries ℚ)
  simp

end SpecializedCoordinate

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155487.main) := by
  intro h
  let A := PowerSeries (ULift ℚ)
  let R := TrivSqZeroExt A A
  let t : R := TrivSqZeroExt.inl PowerSeries.X
  let ε : R := TrivSqZeroExt.inr 1
  let e : Localization.Away t :=
    algebraMap R (Localization.Away t) ε * IsLocalization.Away.invSelf t
  have he : e ^ 2 = 0 := by
    have hε : ε ^ 2 = 0 := by
      rw [pow_two]
      exact TrivSqZeroExt.inr_mul_inr (R := A) (1 : A) (1 : A)
    rw [show e = _ from rfl, mul_pow, ← map_pow, hε, map_zero, zero_mul]
  let P : (Localization.Away t)[X] := X ^ 2 * (1 - X ^ 2)
  let Q : (Localization.Away t)[X] := X ^ 2
  have hP : constantCoeff P = 0 := by simp [P]
  have hQ : constantCoeff Q = 0 := by simp [Q]
  let S := doubledBase R t
  let X₁ := doubledLine R t e he P
  let Y₁ := doubledLine R t e he Q
  let pX := doubledProjection R t e he P
  let pY := doubledProjection R t e he Q
  let sX := doubledZero R t e he P hP
  let sY := doubledZero R t e he Q hQ
  have hX : SmoothOfRelativeDimension 1 pX := doubledProjection_smooth R t e he P
  have hY : SmoothOfRelativeDimension 1 pY := doubledProjection_smooth R t e he Q
  have hsX : sX ≫ pX = 𝟙 S := doubledZero_projection R t e he P hP
  have hsY : sY ≫ pY = 𝟙 S := doubledZero_projection R t e he Q hQ
  have hclosedX : IsClosedImmersion sX := doubledZero_closed R t e he P hP
  have hclosedY : IsClosedImmersion sY := doubledZero_closed R t e he Q hQ
  specialize h S X₁ Y₁ 1 pX pY sX sY hX hY hclosedX hclosedY hsX hsY
  obtain ⟨hQseries, hQ0, hQ1, hQeq⟩ := formal_coordinate
  let hR := PowerSeries.map (algebraMap ℚ R) hQseries
  have hR0 := map_series_constant (algebraMap ℚ R) hQseries hQ0
  have hR1 : IsUnit (PowerSeries.coeff 1 hR) := by
    rw [show hR = PowerSeries.map (algebraMap ℚ R) hQseries from rfl,
      PowerSeries.coeff_map, hQ1, map_one]
    exact isUnit_one
  have hReq := map_series_equation (algebraMap ℚ R) hQseries hQeq
  have hc : OMA.S_mo_155487.IsomorphicCompletions pX pY sX sY :=
    doubledLine_completions R t e he hR hR0 hR1 hReq
  obtain ⟨U, pU, sU, f, g, hsU, hspU, hf, hg, hfp, hgp, hsf, hsg⟩ := h hc
  letI : IsLocalRing A := inferInstance
  letI : IsLocalRing R := squareZero_local A
  let iL : Spec (CommRingCat.of R) ⟶ S := pushout.inl _ _
  let iR : Spec (CommRingCat.of R) ⟶ S := pushout.inr _ _
  let jLX : Spec (CommRingCat.of R[X]) ⟶ X₁ := pushout.inl _ _
  let jRX : Spec (CommRingCat.of R[X]) ⟶ X₁ := pushout.inr _ _
  let jLY : Spec (CommRingCat.of R[X]) ⟶ Y₁ := pushout.inl _ _
  let jRY : Spec (CommRingCat.of R[X]) ⟶ Y₁ := pushout.inr _ _
  letI : IsOpenImmersion jLX := inferInstanceAs
    (IsOpenImmersion (pushout.inl (lineOverlap R t) (twistedOverlap R t e he P)))
  letI : IsOpenImmersion jRX := inferInstanceAs
    (IsOpenImmersion (pushout.inr (lineOverlap R t) (twistedOverlap R t e he P)))
  letI : IsOpenImmersion jLY := inferInstanceAs
    (IsOpenImmersion (pushout.inl (lineOverlap R t) (twistedOverlap R t e he Q)))
  letI : IsOpenImmersion jRY := inferInstanceAs
    (IsOpenImmersion (pushout.inr (lineOverlap R t) (twistedOverlap R t e he Q)))
  letI : Etale f := hf
  letI : Etale g := hg
  have hLX : (iL ≫ sU) ≫ f = affineLineZero R ≫ jLX := by
    rw [Category.assoc, hsf]
    exact pushout.inl_desc _ _ _
  have hLY : (iL ≫ sU) ≫ g = affineLineZero R ≫ jLY := by
    rw [Category.assoc, hsg]
    exact pushout.inl_desc _ _ _
  have hRX : (iR ≫ sU) ≫ f = affineLineZero R ≫ jRX := by
    rw [Category.assoc, hsf]
    exact pushout.inr_desc _ _ _
  have hRY : (iR ≫ sU) ≫ g = affineLineZero R ≫ jRY := by
    rw [Category.assoc, hsg]
    exact pushout.inr_desc _ _ _
  obtain ⟨L⟩ := commonChart_exists R (iL ≫ sU) f g jLX jLY hLX hLY
  obtain ⟨M⟩ := commonChart_exists R (iR ≫ sU) f g jRX jRY hRX hRY
  letI : IsOpenImmersion iL := inferInstanceAs
    (IsOpenImmersion (pushout.inl (baseOverlap R t) (baseOverlap R t)))
  have hL : L.a.comp C = L.b.comp C :=
    L.base_eq (hfp.trans hgp.symm) (pushout.inl_desc _ _ _) (pushout.inl_desc _ _ _)
  let F := etaleSeries L.a L.a_etale L.c L.ca (L.b X)
  let G := etaleSeries M.a M.a_etale M.c M.ca (M.b X)
  have ht : (PowerSeries.X : A) ≠ 0 := PowerSeries.X_ne_zero
  have hi := squareZero_localization_injective ht
  have htransition := etaleChart_transition t e he P Q hP hQ sU f g L M hL
  let l := algebraMap R (Localization.Away t)
  let F' := PowerSeries.map l F
  let G' := PowerSeries.map l G
  let β : (Localization.Away t)[X] →+* PowerSeries (Localization.Away t) :=
    Polynomial.eval₂RingHom PowerSeries.C F'
  change β ((squareZero_polynomial_equiv e he Q).toRingHom X) =
    seriesTwist e he (P : PowerSeries (Localization.Away t)) G' at htransition
  have hchange : (squareZero_polynomial_equiv e he Q).toRingHom X = X + C e * Q :=
    Polynomial.aeval_X _
  have hβX : β X = F' := Polynomial.eval₂_X _ _
  have hβC : β (C e) = PowerSeries.C e := Polynomial.eval₂_C _ _
  have hβQ : β Q = F' ^ 2 := by
    change β (X ^ 2) = F' ^ 2
    rw [map_pow, hβX]
  have hPcoe : (P : PowerSeries (Localization.Away t)) =
      PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) := by
    let ι : (Localization.Away t)[X] →+* PowerSeries (Localization.Away t) :=
      Polynomial.coeToPowerSeries.ringHom
    have hιX : ι X = PowerSeries.X := Polynomial.coe_X
    have hιsub : ι (1 - X ^ 2) = 1 - PowerSeries.X ^ 2 :=
      (map_sub ι 1 (X ^ 2)).trans (by rw [map_one, map_pow, hιX])
    change ι (X ^ 2 * (1 - X ^ 2)) = PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)
    rw [map_mul, map_pow, hιX, hιsub]
  rw [hchange, seriesTwist_apply, map_add, map_mul, hβX, hβC, hβQ, hPcoe] at htransition
  have hclear := series_overlap_clear t ε hi F G htransition
  let φ : A →+* ℚ := (ULift.ringEquiv : ULift ℚ ≃+* ℚ).toRingHom.comp PowerSeries.constantCoeff
  have hφ : φ (PowerSeries.X : A) = 0 := by
    rw [show φ (PowerSeries.X : A) =
      ULift.ringEquiv.toRingHom (PowerSeries.constantCoeff (PowerSeries.X : A)) from rfl,
      PowerSeries.constantCoeff_X, map_zero]
  let toQ := φ.comp (TrivSqZeroExt.fstHom A A A).toRingHom
  obtain ⟨_, hder⟩ := specialize_overlap φ (PowerSeries.X : A) ht hφ F G hclear
  exact no_integral_series_coordinate (PowerSeries.map toQ F)
    (etaleSeries_coordinate_nonzero L.a L.b L.a_etale L.b_etale L.c L.ca L.cb hL toQ)
    (integral_of_etale_series L.a L.a_etale L.c L.ca toQ (L.b X)) hder
