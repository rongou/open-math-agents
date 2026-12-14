import OMAStatements.S_mo_511466

namespace OMA.Proof_mo_511466

open OMA.S_mo_511466
open PowerSeries

variable (k : Type) [Field k]

private theorem toOverlap_injective : Function.Injective (toOverlap k) :=
  PowerSeries.map_injective _ Polynomial.toLaurent_injective

private theorem toOverlap_algebraMap (a : k) :
    toOverlap k (algebraMap k (Chart k) a) = algebraMap k (Overlap k) a := by
  simp [toOverlap, PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent]

private theorem compatible_of_constant (φ : Overlap k ≃ₐ[k] Overlap k)
    {f g : Chart k} (h : IsConstant k f g) : Compatible k φ f g := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨algebraMap k (Chart k) a, 1, one_ne_zero, ?_⟩
  simp only [map_mul, toOverlap_algebraMap, φ.commutes, map_one, mul_one]

private theorem sparse_const (d : ℕ) : constantCoeff (sparseSeries k d) = 0 := by
  rw [sparseSeries, constantCoeff_mk]
  have hr : (Finset.range 1).filter (fun j => 0 < j ∧ j ^ d = 0) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    omega
  rw [hr, Finset.sum_empty]

private theorem sparse_first (d : ℕ) : coeff 1 (sparseSeries k d) = LaurentPolynomial.T (-1) := by
  have hr : (Finset.range 2).filter (fun j => 0 < j ∧ j ^ d = 1) = {1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · omega
    · rintro rfl
      simp
  rw [sparseSeries, coeff_mk, hr, Finset.sum_singleton]
  norm_num

private noncomputable def linearMap : Overlap k →+* Overlap k :=
  (rescale (LaurentPolynomial.T (-1))).comp
    (PowerSeries.map (LaurentPolynomial.invert (R := k)).toRingHom)

private theorem linearMap_coeff (f : Overlap k) (n : ℕ) :
    coeff n (linearMap k f) = LaurentPolynomial.T (-1) ^ n *
      LaurentPolynomial.invert (coeff n f) := by
  simp [linearMap, coeff_rescale, coeff_map]

private theorem linearMap_involutive : Function.Involutive (linearMap k) := by
  intro f
  ext1 n
  rw [linearMap_coeff, linearMap_coeff, map_mul, map_pow, LaurentPolynomial.invert_T,
    LaurentPolynomial.involutive_invert, ← mul_assoc, ← mul_pow, ← LaurentPolynomial.T_add]
  norm_num

private noncomputable def linearEquiv : Overlap k ≃ₐ[k] Overlap k :=
  { RingEquiv.ofBijective (linearMap k) (linearMap_involutive k).bijective with
    commutes' := by
      intro a
      change linearMap k (algebraMap k (Overlap k) a) = _
      ext1 n
      rw [linearMap_coeff]
      cases n <;> simp [PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_apply] }

private theorem linearEquiv_x : linearEquiv k (coordinateX k) = inverseX k := by
  change linearMap k (coordinateX k) = _
  ext1 n
  rw [linearMap_coeff]
  cases n <;> simp [coordinateX, inverseX]

private theorem linearEquiv_t : linearEquiv k X = X * inverseX k := by
  change linearMap k X = _
  simp [linearMap, rescale_X, inverseX, mul_comm]

private theorem polynomialInChart_coe (p : Polynomial (Polynomial k)) :
    polynomialInChart k p = (p : Chart k) := by
  change polynomialInChart k p = Polynomial.coeToPowerSeries.ringHom p
  have h : polynomialInChart k = Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polynomialInChart]
    · simp [polynomialInChart]
  rw [h]

private theorem toOverlap_const (a : Polynomial k) :
    toOverlap k (C a) = C (Polynomial.toLaurent a) := by
  simp [toOverlap, LaurentPolynomial.algebraMap_eq_toLaurent]

private theorem toOverlap_xpow (n : ℕ) :
    toOverlap k (C (Polynomial.X ^ n)) = coordinateX k ^ n := by
  rw [toOverlap_const, coordinateX, map_pow, Polynomial.toLaurent_X, map_pow]

private def clearable (z : Overlap k) : Prop :=
  ∃ (n : ℕ) (a : Chart k), coordinateX k ^ n * z = toOverlap k a

private theorem clearable_of_chart (a : Chart k) : clearable k (toOverlap k a) :=
  ⟨0, a, by simp⟩

private theorem clearable_of_const (b : LaurentPolynomial k) : clearable k (C b) := by
  obtain ⟨n, a, ha⟩ := b.exists_T_pow
  refine ⟨n, C a, ?_⟩
  rw [toOverlap_const, ha, coordinateX, map_mul, ← map_pow, ← Polynomial.toLaurent_X,
    ← map_pow, Polynomial.toLaurent_X_pow, mul_comm]

private theorem clearable_add {u v : Overlap k} (hu : clearable k u) (hv : clearable k v) :
    clearable k (u + v) := by
  obtain ⟨m, a, ha⟩ := hu
  obtain ⟨n, b, hb⟩ := hv
  refine ⟨m + n, C (Polynomial.X ^ n) * a + C (Polynomial.X ^ m) * b, ?_⟩
  simp only [map_add, map_mul, toOverlap_xpow, ← ha, ← hb]
  rw [mul_add, pow_add]
  ring

private theorem clearable_mul {u v : Overlap k} (hu : clearable k u) (hv : clearable k v) :
    clearable k (u * v) := by
  obtain ⟨m, a, ha⟩ := hu
  obtain ⟨n, b, hb⟩ := hv
  refine ⟨m + n, a * b, ?_⟩
  rw [map_mul, ← ha, ← hb, pow_add]
  ring

private theorem clearable_pow {u : Overlap k} (hu : clearable k u) (n : ℕ) :
    clearable k (u ^ n) := by
  induction n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ n ih => rw [pow_succ]; exact clearable_mul k ih hu

private theorem linearEquiv_C (b : LaurentPolynomial k) :
    linearEquiv k (C b) = C (LaurentPolynomial.invert b) := by
  change linearMap k (C b) = _
  ext1 n
  rw [linearMap_coeff]
  cases n <;> simp

private theorem clear_linear_polynomial (p : Polynomial (Polynomial k)) :
    clearable k (linearEquiv k (toOverlap k (polynomialInChart k p))) := by
  rw [polynomialInChart_coe]
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.coe_add, map_add, map_add]
    exact clearable_add k ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_mul, map_pow, map_pow,
      toOverlap_const, linearEquiv_C]
    have ht : toOverlap k X = X := by simp [toOverlap]
    rw [ht, linearEquiv_t]
    exact clearable_mul k (clearable_of_const k _) (clearable_pow k
      (clearable_mul k ⟨0, X, by simp [ht]⟩ (clearable_of_const k _)) n)

private theorem linear_compatible_of_rational {f g : Chart k} (h : IsRational k f g) :
    Compatible k (linearEquiv k) f g := by
  obtain ⟨p, q, hq, hpq⟩ := h
  obtain ⟨m, a, ha⟩ := clear_linear_polynomial k p
  obtain ⟨n, b, hb⟩ := clear_linear_polynomial k q
  have hb₀ : b ≠ 0 := by
    have hunit : IsUnit (coordinateX k) := (LaurentPolynomial.isUnit_T 1).map C
    intro hz
    rw [hz, map_zero] at hb
    have he : linearEquiv k (toOverlap k (polynomialInChart k q)) = 0 :=
      (hunit.pow n).mul_left_cancel (hb.trans (mul_zero _).symm)
    apply hq
    have hzero : polynomialInChart k q = 0 := by
      apply toOverlap_injective k
      apply (linearEquiv k).injective
      simpa only [map_zero] using he
    rwa [polynomialInChart_coe, Polynomial.coe_eq_zero_iff] at hzero
  refine ⟨C (Polynomial.X ^ n) * a, C (Polynomial.X ^ m) * b,
    mul_ne_zero ?_ hb₀, ?_⟩
  · intro he
    have hp : (Polynomial.X : Polynomial k) ^ m = 0 := by
      simpa only [map_zero, constantCoeff_C] using congrArg constantCoeff he
    exact (pow_ne_zero m Polynomial.X_ne_zero) hp
  · have h := congrArg (fun r => linearEquiv k (toOverlap k r)) hpq
    simp only [map_mul] at h
    simp only [map_mul, toOverlap_xpow, ← ha, ← hb]
    calc
      _ = coordinateX k ^ m * coordinateX k ^ n *
          (linearEquiv k (toOverlap k f) * linearEquiv k (toOverlap k (polynomialInChart k q))) := by ring
      _ = _ := by rw [h]; ring

private theorem laurent_coeff_nat (p : Polynomial k) (i : ℕ) :
    (Polynomial.toLaurent p).coeff (i : ℤ) = p.coeff i := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ i

private theorem laurent_coeff_neg (p : Polynomial k) {i : ℤ} (hi : i < 0) :
    (Polynomial.toLaurent p).coeff i = 0 := by
  by_contra! hn
  have hm := Finsupp.mem_support_iff.mpr hn
  rw [LaurentPolynomial.support_coeff_toLaurent] at hm
  obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hm
  have hj₀ : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  change (j : ℤ) = i at hji
  omega

private theorem coeff_mul_monomial_diagonal {R : Type} [CommRing R]
    (b : PowerSeries R) (n : ℕ) (r : R) :
    coeff n (b * monomial n r) = constantCoeff b * r := by
  have hm : monomial n r = C r * (X : PowerSeries R) ^ n := by
    ext1 i
    simp [coeff_monomial]
  rw [hm, ← mul_assoc]
  simpa [coeff_zero_eq_constantCoeff_apply] using coeff_mul_X_pow (b * C r) n 0

private theorem coeff_mul_monomial_below {R : Type} [CommRing R]
    (b : PowerSeries R) {i n : ℕ} (r : R) (hi : i < n) :
    coeff i (b * monomial n r) = 0 := by
  apply X_pow_dvd_iff.mp _ i hi
  refine dvd_mul_of_dvd_right ?_ b
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp [coeff_monomial, ne_of_lt hj]

private theorem prepare_denominator (g : Chart k) (hg : constantCoeff g ≠ 0) :
    ∃ u : Chart k, IsUnit u ∧ ∀ n, ((coeff n) (g * u)).degree ≤ (constantCoeff g).degree := by
  let step (n : ℕ) (a : Chart k) : Chart k :=
    a - monomial (n + 1) (coeff (n + 1) (g * a) / constantCoeff g)
  let A : ℕ → Chart k := Nat.rec 1 step
  have hstep (n : ℕ) : A (n + 1) = step n (A n) := rfl
  have hstable (n i : ℕ) (hi : i ≤ n) : coeff i (A (n + 1)) = coeff i (A n) := by
    simp [hstep, step, coeff_monomial, show i ≠ n + 1 by omega]
  let u : Chart k := mk fun i => coeff i (A i)
  have hu (n i : ℕ) (hi : i ≤ n) : coeff i (A n) = coeff i u := by
    induction n with
    | zero =>
      have h : i = 0 := by omega
      subst i
      simp [u]
    | succ n ih =>
      by_cases h : i = n + 1
      · subst i
        simp [u]
      · have h' : i ≤ n := by omega
        rw [hstable n i h', ih h']
  have hmul (n i : ℕ) (hi : i ≤ n) :
      (coeff i (g * A n)).degree ≤ (constantCoeff g).degree := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      change (coeff 0 (g * 1)).degree ≤ _
      simp [coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      rw [hstep]
      unfold step
      rw [mul_sub, map_sub]
      by_cases h : i = n + 1
      · subst i
        rw [coeff_mul_monomial_diagonal, mul_comm (constantCoeff g)]
        have hmod := EuclideanDomain.div_add_mod (coeff (n + 1) (g * A n)) (constantCoeff g)
        have hrem : coeff (n + 1) (g * A n) -
            coeff (n + 1) (g * A n) / constantCoeff g * constantCoeff g =
            coeff (n + 1) (g * A n) % constantCoeff g := by
          linear_combination -hmod
        rw [hrem]
        exact (Polynomial.degree_mod_lt _ hg).le
      · have h' : i ≤ n := by omega
        rw [coeff_mul_monomial_below g _ (by omega), sub_zero]
        exact ih h'
  refine ⟨u, PowerSeries.isUnit_iff_constantCoeff.mpr ?_, fun n => ?_⟩
  · have hc : constantCoeff u = 1 := by
      simp [← coeff_zero_eq_constantCoeff_apply, u, A]
    exact hc ▸ isUnit_one
  · have he : coeff n (g * A n) = coeff n (g * u) := by
      have hd : (X : Chart k) ^ (n + 1) ∣ A n - u := by
        apply X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, hu n i (by omega), sub_self]
      have hz := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd g) n (Nat.lt_succ_self n)
      simpa [mul_sub, sub_eq_zero] using hz
    rw [← he]
    exact hmul n n le_rfl

private theorem rational_series_descends {K L : Type} [Field K] [Field L] [Algebra K L]
    (f g : PowerSeries K) (p q : Polynomial L) (hq : q ≠ 0)
    (h : PowerSeries.map (algebraMap K L) f * (q : PowerSeries L) =
      PowerSeries.map (algebraMap K L) g * (p : PowerSeries L)) :
    ∃ a b : Polynomial K, b ≠ 0 ∧ f * (b : PowerSeries K) = g * (a : PowerSeries K) := by
  classical
  have hex : ∃ i, q.coeff i ≠ 0 := by
    by_contra! hzero
    apply hq
    ext i
    simp [hzero i]
  obtain ⟨i, hi⟩ := hex
  let incl := Algebra.linearMap K L
  have hincl : LinearMap.ker incl = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap K L).injective
  obtain ⟨π, hπ⟩ := incl.exists_leftInverse_of_injective hincl
  have hπ₁ : π 1 = 1 := by
    have ht := LinearMap.congr_fun hπ 1
    simpa [incl] using ht
  let ρ := π.comp (LinearMap.mulRight K (q.coeff i)⁻¹)
  have hρ : ρ (q.coeff i) = 1 := by
    change π (q.coeff i * (q.coeff i)⁻¹) = 1
    rwa [mul_inv_cancel₀ hi]
  let project (r : Polynomial L) : Polynomial K :=
    Polynomial.ofFinsupp ⟨r.toFinsupp.coeff.mapRange ρ (map_zero ρ)⟩
  have hproject (r : Polynomial L) (n : ℕ) : (project r).coeff n = ρ (r.coeff n) := rfl
  have hl (a : PowerSeries K) (r : Polynomial L) (n : ℕ) :
      coeff n (a * (project r : PowerSeries K)) =
        ρ (coeff n (PowerSeries.map (algebraMap K L) a * (r : PowerSeries L))) := by
    simp only [coeff_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [coeff_map, Polynomial.coeff_coe, hproject, Polynomial.coeff_coe, ← Algebra.smul_def,
      map_smul, smul_eq_mul]
  refine ⟨project p, project q, ?_, ?_⟩
  · intro hzero
    have hz : (project q).coeff i = 0 := by simp [hzero]
    rw [hproject, hρ] at hz
    exact one_ne_zero hz
  · ext1 n
    rw [hl, hl, h]

private theorem rational_series_descends_integral {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (ι : R →+* S) (hι : Function.Injective ι)
    (f g : PowerSeries R) (p q : Polynomial S) (hq : q ≠ 0)
    (h : PowerSeries.map ι f * (q : PowerSeries S) = PowerSeries.map ι g * (p : PowerSeries S)) :
    ∃ a b : Polynomial R, b ≠ 0 ∧ f * (b : PowerSeries R) = g * (a : PowerSeries R) := by
  let K := FractionRing R
  let L := FractionRing S
  let iR : R →+* K := algebraMap R K
  let iS : S →+* L := algebraMap S L
  have hR : Function.Injective iR := IsFractionRing.injective R K
  have hS : Function.Injective iS := IsFractionRing.injective S L
  have hinj : Function.Injective (iS.comp ι) := hS.comp hι
  let iK : K →+* L := IsFractionRing.lift hinj
  let : Algebra K L := iK.toAlgebra
  have hmap (v : PowerSeries R) :
      PowerSeries.map iK (PowerSeries.map iR v) = PowerSeries.map iS (PowerSeries.map ι v) := by
    ext1 n
    simp only [coeff_map]
    exact IsFractionRing.lift_algebraMap hinj (coeff n v)
  have hpq := congrArg (PowerSeries.map iS) h
  simp only [map_mul, ← Polynomial.polynomial_map_coe, ← hmap] at hpq
  obtain ⟨a, b, hb, hab⟩ := rational_series_descends (K := K) (L := L)
    (PowerSeries.map iR f) (PowerSeries.map iR g) (p.map iS) (q.map iS)
    (by exact fun he => hq ((Polynomial.map_injective iS hS) (he.trans (Polynomial.map_zero _).symm))) hpq
  let a₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) a
  let b₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) b
  obtain ⟨r, hr, ha₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨s, hs, hb₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  change a₀.map iR = r • a at ha₀
  change b₀.map iR = s • b at hb₀
  have hscaled (d e : R) (c₀ : Polynomial R) (c : Polynomial K) (hc : c₀.map iR = e • c) :
      PowerSeries.map iR ((Polynomial.C d * c₀ : Polynomial R) : PowerSeries R) =
        C (iR (d * e)) * (c : PowerSeries K) := by
    rw [← Polynomial.polynomial_map_coe, Polynomial.map_mul, Polynomial.map_C, hc,
      Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_C, ← mul_assoc, ← map_mul, ← map_mul]
  have hmA := hscaled s r a₀ a ha₀
  have hmB := hscaled r s b₀ b hb₀
  refine ⟨Polynomial.C s * a₀, Polynomial.C r * b₀, ?_, ?_⟩
  · intro hz
    rw [hz, Polynomial.coe_zero, map_zero] at hmB
    have hC : C (iR (r * s)) ≠ 0 := by
      intro he
      have hzero : iR (r * s) = 0 := by simpa only [map_zero, constantCoeff_C] using congrArg constantCoeff he
      exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hr) (mem_nonZeroDivisors_iff_ne_zero.mp hs)
        (hR (hzero.trans (map_zero _).symm))
    exact mul_ne_zero hC (Polynomial.coe_eq_zero_iff.not.mpr hb) hmB.symm
  · apply PowerSeries.map_injective iR hR
    rw [map_mul, map_mul, hmA, hmB, mul_comm s r]
    linear_combination C (iR (r * s)) * hab

private def degreeBounded (f : Chart k) (d : ℕ) : Prop :=
  ∀ n i : ℕ, d < i → (coeff n f).coeff i = 0

private theorem prepare_denominator_nonzero (g : Chart k) (hg : g ≠ 0) :
    ∃ u : Chart k, IsUnit u ∧ ∃ d, degreeBounded k (g * u) d := by
  let a := divXPowOrder g
  obtain ⟨u, hu, h⟩ := prepare_denominator k a (fun he => hg (constantCoeff_divXPowOrder_eq_zero_iff.mp he))
  refine ⟨u, hu, (constantCoeff a).natDegree, ?_⟩
  intro n i hi
  have he : g = X ^ g.order.toNat * a := X_pow_order_mul_divXPowOrder.symm
  have hmul : g * u = X ^ g.order.toNat * (a * u) := by
    conv_lhs => rw [he]
    rw [mul_assoc]
  rw [hmul, coeff_X_pow_mul']
  split_ifs
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (Polynomial.natDegree_le_natDegree (h _)).trans_lt hi
  · simp

private noncomputable def flipCoefficients : Overlap k →+* Overlap k :=
  PowerSeries.map (LaurentPolynomial.invert (R := k)).toRingHom

private theorem flip_coeff (f : Overlap k) (n : ℕ) (i : ℤ) :
    (coeff n (flipCoefficients k f)).coeff i = (coeff n f).coeff (-i) := by
  simp [flipCoefficients, coeff_map]

private def upperSupport (f : Overlap k) (d : ℤ) : Prop :=
  ∀ n : ℕ, ∀ i : ℤ, d < i → (coeff n f).coeff i = 0

private def lowerSupport (f : Overlap k) (d : ℤ) : Prop :=
  ∀ n : ℕ, ∀ i : ℤ, i < d → (coeff n f).coeff i = 0

private theorem upper_toOverlap {f : Chart k} {d : ℕ} (h : degreeBounded k f d) :
    upperSupport k (toOverlap k f) d := by
  intro n i hi
  have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  rw [← he, toOverlap, coeff_map, LaurentPolynomial.algebraMap_eq_toLaurent, laurent_coeff_nat]
  exact h n i.toNat (by omega)

private theorem lower_toOverlap (f : Chart k) : lowerSupport k (toOverlap k f) 0 := by
  intro n i hi
  simpa only [toOverlap, coeff_map, LaurentPolynomial.algebraMap_eq_toLaurent] using
    laurent_coeff_neg k (coeff n f) hi

private theorem upper_flip {f : Overlap k} {d : ℤ} (h : lowerSupport k f d) :
    upperSupport k (flipCoefficients k f) (-d) := by
  intro n i hi
  rw [flip_coeff]
  exact h n _ (by omega)

private theorem lower_flip {f : Overlap k} {d : ℤ} (h : upperSupport k f d) :
    lowerSupport k (flipCoefficients k f) (-d) := by
  intro n i hi
  rw [flip_coeff]
  exact h n _ (by omega)

private theorem overlap_coeff_mul (f g : Overlap k) (n : ℕ) (i : ℤ) :
    (coeff n (f * g)).coeff i =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal n, ((coeff j.1 f) * (coeff j.2 g)).coeff i := by
  simp only [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private theorem upper_mul {f g : Overlap k} {d e : ℤ}
    (hf : upperSupport k f d) (hg : upperSupport k g e) : upperSupport k (f * g) (d + e) := by
  classical
  intro n i hi
  rw [overlap_coeff_mul]
  apply Finset.sum_eq_zero
  intro j hj
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases he : d < r
  · rw [hf _ _ he, zero_mul]
  · rw [hg j.2 _ (by omega), mul_zero]

private theorem lower_mul {f g : Overlap k} {d e : ℤ}
    (hf : lowerSupport k f d) (hg : lowerSupport k g e) : lowerSupport k (f * g) (d + e) := by
  classical
  intro n i hi
  rw [overlap_coeff_mul]
  apply Finset.sum_eq_zero
  intro j hj
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases he : r < d
  · rw [hf _ _ he, zero_mul]
  · rw [hg j.2 _ (by omega), mul_zero]

private theorem shiftToChart {f : Overlap k} {d m : ℕ}
    (hl : lowerSupport k f (-(d : ℤ))) (hu : upperSupport k f m) :
    ∃ a : Chart k, degreeBounded k a (d + m) ∧ coordinateX k ^ d * f = toOverlap k a := by
  let a : Chart k := mk fun n => LaurentPolynomial.trunc (coeff n (coordinateX k ^ d * f))
  have hc (n : ℕ) (i : ℤ) :
      (coeff n (coordinateX k ^ d * f)).coeff i = (coeff n f).coeff (-(d : ℤ) + i) := by
    rw [coordinateX, ← map_pow, LaurentPolynomial.T_pow, mul_one, coeff_C_mul,
      LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have ha (n i : ℕ) : (coeff n a).coeff i = (coeff n (coordinateX k ^ d * f)).coeff (i : ℤ) := by
    rw [show coeff n a = LaurentPolynomial.trunc (coeff n (coordinateX k ^ d * f)) by simp [a]]
    rfl
  refine ⟨a, ?_, ?_⟩
  · intro n i hi
    rw [ha, hc]
    exact hu n _ (by omega)
  · ext1 n
    apply LaurentPolynomial.ext
    intro i
    rw [toOverlap, coeff_map, LaurentPolynomial.algebraMap_eq_toLaurent]
    by_cases hi : i < 0
    · rw [hc, hl n _ (by omega), laurent_coeff_neg k _ hi]
    · have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      rw [← he, laurent_coeff_nat, ha]

private theorem flipCoefficients_involutive : Function.Involutive (flipCoefficients k) := by
  intro f
  ext1 n
  apply LaurentPolynomial.ext
  intro i
  rw [flip_coeff, flip_coeff, neg_neg]

private theorem without_rescaling {f g f' g' : Chart k} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : toOverlap k f * flipCoefficients k (toOverlap k g') =
      flipCoefficients k (toOverlap k f') * toOverlap k g) :
    ∃ p q : Chart k, q ≠ 0 ∧ (∃ d, degreeBounded k p d) ∧
      (∃ d, degreeBounded k q d) ∧ f * q = p * g := by
  obtain ⟨u, hu, m, hm⟩ := prepare_denominator_nonzero k g hg
  obtain ⟨v, hv, n, hn⟩ := prepare_denominator_nonzero k g' hg'
  let A := toOverlap k (f * u)
  let B := flipCoefficients k (toOverlap k (g' * v))
  let C' := flipCoefficients k (toOverlap k (f' * v))
  let D := toOverlap k (g * u)
  have hAD : A * B = C' * D := by
    simp only [A, B, C', D, map_mul]
    linear_combination (toOverlap k u * flipCoefficients k (toOverlap k v)) * h
  have hA : lowerSupport k A 0 := lower_toOverlap k _
  have hB : lowerSupport k B (-(n : ℤ)) := lower_flip k (upper_toOverlap k hn)
  have hB' : upperSupport k B 0 := by simpa [B] using upper_flip k (lower_toOverlap k (g' * v))
  have hC : upperSupport k C' 0 := by simpa [C'] using upper_flip k (lower_toOverlap k (f' * v))
  have hD : lowerSupport k D 0 := lower_toOverlap k _
  have hD' : upperSupport k D m := upper_toOverlap k hm
  have hnum₁ : lowerSupport k (A * B) (-(n : ℤ)) := by simpa using lower_mul k hA hB
  have hnum₂ : upperSupport k (A * B) m := by rw [hAD]; simpa using upper_mul k hC hD'
  have hden₁ : lowerSupport k (D * B) (-(n : ℤ)) := by simpa using lower_mul k hD hB
  have hden₂ : upperSupport k (D * B) m := by simpa using upper_mul k hD' hB'
  obtain ⟨p, hp, hp'⟩ := shiftToChart k hnum₁ hnum₂
  obtain ⟨q, hq, hq'⟩ := shiftToChart k hden₁ hden₂
  have hq₀ : q ≠ 0 := by
    have hD₀ : D ≠ 0 := by
      have hg₀ : g * u ≠ 0 := mul_ne_zero hg hu.ne_zero
      intro he
      exact hg₀ ((toOverlap_injective k) (he.trans (map_zero _).symm))
    have hB₀ : B ≠ 0 := by
      have hg₀ : g' * v ≠ 0 := mul_ne_zero hg' hv.ne_zero
      intro he
      have he' : toOverlap k (g' * v) = 0 := by
        apply (flipCoefficients_involutive k).injective
        simpa only [map_zero] using he
      apply hg₀
      apply toOverlap_injective k
      simpa only [map_zero] using he'
    have hunit : IsUnit (coordinateX k) := (LaurentPolynomial.isUnit_T 1).map C
    intro he
    rw [he, map_zero] at hq'
    exact (mul_ne_zero (hunit.pow n).ne_zero (mul_ne_zero hD₀ hB₀)) hq'
  refine ⟨p, q, hq₀, ⟨_, hp⟩, ⟨_, hq⟩, ?_⟩
  apply toOverlap_injective k
  rw [map_mul, map_mul, ← hp', ← hq']
  simp only [A, D, map_mul]
  ring

private theorem linear_is_flip_rescale (f : Chart k) :
    linearEquiv k (toOverlap k f) =
      flipCoefficients k (toOverlap k (rescale Polynomial.X f)) := by
  change linearMap k (toOverlap k f) = _
  ext1 n
  simp [linearMap_coeff, flipCoefficients, toOverlap, coeff_map, coeff_rescale,
    LaurentPolynomial.algebraMap_eq_toLaurent]

private theorem linear_bounded_representatives {f g : Chart k} (hg : g ≠ 0)
    (h : Compatible k (linearEquiv k) f g) :
    ∃ p q p' q' : Chart k, q ≠ 0 ∧ q' ≠ 0 ∧
      (∃ d, degreeBounded k p d) ∧ (∃ d, degreeBounded k q d) ∧
      (∃ d, degreeBounded k p' d) ∧ (∃ d, degreeBounded k q' d) ∧
      f * q = p * g ∧ linearEquiv k (toOverlap k p) * toOverlap k q' =
        toOverlap k p' * linearEquiv k (toOverlap k q) := by
  obtain ⟨f', g', hg', h⟩ := h
  have hr {r : Chart k} (hn : r ≠ 0) : rescale Polynomial.X r ≠ 0 := by
    intro hz
    apply hn
    ext1 i
    have hi := congrArg (coeff i) hz
    rw [coeff_rescale, map_zero, mul_eq_zero] at hi
    exact hi.resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have h₁ : toOverlap k f' * flipCoefficients k (toOverlap k (rescale Polynomial.X g)) =
      flipCoefficients k (toOverlap k (rescale Polynomial.X f)) * toOverlap k g' := by
    simpa only [linear_is_flip_rescale] using h.symm
  have h₂ : toOverlap k f * flipCoefficients k (toOverlap k (rescale Polynomial.X g')) =
      flipCoefficients k (toOverlap k (rescale Polynomial.X f')) * toOverlap k g := by
    have he := congrArg (linearEquiv k) h
    change linearMap k (linearEquiv k (toOverlap k f) * toOverlap k g') =
      linearMap k (toOverlap k f' * linearEquiv k (toOverlap k g)) at he
    simp only [map_mul] at he
    change linearMap k (linearMap k (toOverlap k f)) * linearEquiv k (toOverlap k g') =
      linearEquiv k (toOverlap k f') * linearMap k (linearMap k (toOverlap k g)) at he
    simpa only [linearMap_involutive k _, linear_is_flip_rescale] using he
  obtain ⟨p, q, hq, hp, hqB, hpq⟩ := without_rescaling k hg (hr hg') h₂
  obtain ⟨p', q', hq', hp', hq'B, hp'q'⟩ := without_rescaling k hg' (hr hg) h₁
  refine ⟨p, q, p', q', hq, hq', hp, hqB, hp', hq'B, hpq, ?_⟩
  have h₃ := congrArg (fun r => linearEquiv k (toOverlap k r)) hpq
  have h₄ := congrArg (toOverlap k) hp'q'
  simp only [map_mul] at h₃ h₄
  apply mul_left_cancel₀ (a := linearEquiv k (toOverlap k g) * toOverlap k g')
  · exact mul_ne_zero ((linearEquiv k).map_ne_zero_iff.mpr (fun he => hg
      ((toOverlap_injective k) (he.trans (map_zero _).symm)))) (fun he => hg'
        ((toOverlap_injective k) (he.trans (map_zero _).symm)))
  · linear_combination -(toOverlap k q' * toOverlap k g') * h₃ +
      (linearEquiv k (toOverlap k q) * toOverlap k q') * h +
      (linearEquiv k (toOverlap k q) * linearEquiv k (toOverlap k g)) * h₄

section Homogeneous

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

local instance : UniformSpace k := ⊥
local instance : DiscreteUniformity k := ⟨rfl⟩
local instance : UniformSpace (LaurentPolynomial k) := ⊥
local instance : DiscreteUniformity (LaurentPolynomial k) := ⟨rfl⟩

private noncomputable def aMap : PowerSeries k →+* Overlap k := PowerSeries.map LaurentPolynomial.C

private theorem aMap_continuous : Continuous (aMap k) := by
  apply continuous_pi
  intro d
  have h := ((continuous_of_discreteTopology : Continuous (LaurentPolynomial.C (R := k)))).comp
    (MvPowerSeries.WithPiTopology.continuous_coeff (R := k) d)
  change Continuous (fun f : PowerSeries k => MvPowerSeries.coeff d
    (MvPowerSeries.map (LaurentPolynomial.C (R := k)) f))
  simp only [MvPowerSeries.coeff_map]
  exact h

private theorem eval_at_b : PowerSeries.HasEval (X * inverseX k) := by
  apply PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
  simp

private noncomputable def homogeneousMap : PowerSeries (PowerSeries k) →+* Overlap k :=
  PowerSeries.eval₂Hom (aMap_continuous k) (eval_at_b k)

private theorem homogeneous_coeff (f : PowerSeries (PowerSeries k)) (n : ℕ) (i : ℤ) :
    (coeff n (homogeneousMap k f)).coeff i =
      ∑ j ∈ Finset.range (n + 1), if -(j : ℤ) = i then coeff (n - j) (coeff j f) else 0 := by
  classical
  have hs := PowerSeries.hasSum_eval₂ (aMap_continuous k) (eval_at_b k) f
  have hc := hs.map (coeff n).toAddMonoidHom (PowerSeries.WithPiTopology.continuous_coeff _ n)
  have he (j : ℕ) : coeff n (aMap k (coeff j f) * (X * inverseX k) ^ j) =
      if j ≤ n then LaurentPolynomial.C (coeff (n - j) (coeff j f)) * LaurentPolynomial.T (-(j : ℤ)) else 0 := by
    rw [mul_pow, mul_left_comm, coeff_X_pow_mul', inverseX, ← map_pow]
    split_ifs
    · simp [aMap, coeff_mul_C, coeff_map, LaurentPolynomial.T_pow]
    · rfl
  have hfinite : HasSum (fun j : ℕ => coeff n (aMap k (coeff j f) * (X * inverseX k) ^ j))
      (∑ j ∈ Finset.range (n + 1), coeff n (aMap k (coeff j f) * (X * inverseX k) ^ j)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [he, if_neg]
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
  have hcoeff := hc.unique hfinite
  change coeff n (PowerSeries.eval₂ (aMap k) (X * inverseX k) f) = _ at hcoeff
  change (coeff n (homogeneousMap k f)).coeff i = _
  change (coeff n (PowerSeries.eval₂Hom (aMap_continuous k) (eval_at_b k) f)).coeff i = _
  rw [PowerSeries.coe_eval₂Hom, hcoeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [he, if_pos hle, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private theorem homogeneous_injective : Function.Injective (homogeneousMap k) := by
  intro a b hab
  ext1 j
  ext1 m
  have hc (f : PowerSeries (PowerSeries k)) :
      (coeff (m + j) (homogeneousMap k f)).coeff (-(j : ℤ)) = coeff m (coeff j f) := by
    rw [homogeneous_coeff, Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      rw [if_neg (by exact fun h => hij (by omega))]
    · intro hj
      exact (hj (Finset.mem_range.mpr (by omega))).elim
  rw [← hc a, hab, hc]

private noncomputable def coordinateSeries (f : Chart k) (i : ℕ) : PowerSeries k :=
  mk fun n => (coeff n f).coeff i

private theorem chart_sum_coordinates (f : Chart k) (d : ℕ) (hf : degreeBounded k f d) :
    f = ∑ i ∈ Finset.range (d + 1),
      C (Polynomial.X ^ i) * PowerSeries.map Polynomial.C (coordinateSeries k f i) := by
  ext1 n
  apply Polynomial.ext
  intro j
  simp only [map_sum, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_map,
    coordinateSeries, coeff_mk, mul_comm (Polynomial.X ^ _) (Polynomial.C _),
    Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ d
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      rw [if_neg (by exact fun h => hij h.symm)]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [hf n j (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]

private noncomputable def packChart (f : Chart k) (d : ℕ) : Polynomial (PowerSeries k) :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (X ^ i * coordinateSeries k f i)

private theorem aMap_chart (s : PowerSeries k) :
    aMap k s = toOverlap k (PowerSeries.map Polynomial.C s) := by
  ext1 n
  simp [aMap, toOverlap, coeff_map, LaurentPolynomial.algebraMap_eq_toLaurent]

private theorem coordinateX_mul_b : coordinateX k * (X * inverseX k) = (X : Overlap k) := by
  calc
    _ = X * (C (LaurentPolynomial.T 1) * C (LaurentPolynomial.T (-1))) := by rw [coordinateX, inverseX]; ring
    _ = X := by rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num

private theorem homogeneous_packChart (f : Chart k) (d : ℕ) (hf : degreeBounded k f d) :
    homogeneousMap k (packChart k f d : PowerSeries (PowerSeries k)) =
      (X * inverseX k) ^ d * toOverlap k f := by
  change homogeneousMap k (Polynomial.coeToPowerSeries.ringHom (packChart k f d)) = _
  rw [show toOverlap k f = toOverlap k (∑ i ∈ Finset.range (d + 1),
    C (Polynomial.X ^ i) * PowerSeries.map Polynomial.C (coordinateSeries k f i)) from
    congrArg (toOverlap k) (chart_sum_coordinates k f d hf)]
  simp only [packChart, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, homogeneousMap, PowerSeries.coe_eval₂Hom,
    PowerSeries.eval₂_coe, Polynomial.eval₂_monomial, map_mul, map_pow, aMap, PowerSeries.map_X]
  change X ^ i * aMap k (coordinateSeries k f i) * (X * inverseX k) ^ (d - i) = _
  rw [aMap_chart, show toOverlap k (C Polynomial.X) = coordinateX k from by
    rw [toOverlap_const, Polynomial.toLaurent_X, coordinateX]]
  let b : Overlap k := X * inverseX k
  let s := toOverlap k (PowerSeries.map Polynomial.C (coordinateSeries k f i))
  change X ^ i * s * b ^ (d - i) = b ^ d * (coordinateX k ^ i * s)
  calc
    _ = (coordinateX k * b) ^ i * s * b ^ (d - i) :=
      congrArg (fun r : Overlap k => r ^ i * s * b ^ (d - i)) (coordinateX_mul_b k).symm
    _ = b ^ i * b ^ (d - i) * (coordinateX k ^ i * s) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

private noncomputable def swapPolynomial : Polynomial (PowerSeries k) →+* PowerSeries (PowerSeries k) :=
  Polynomial.eval₂RingHom (PowerSeries.map (C (R := k))) (C (X : PowerSeries k))

private theorem homogeneous_C (s : PowerSeries k) : homogeneousMap k (C s) = aMap k s := by
  simp only [homogeneousMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

private theorem homogeneous_outerX : homogeneousMap k X = X * inverseX k := by
  simp only [homogeneousMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

private theorem homogeneous_innerX : homogeneousMap k (C (X : PowerSeries k)) = X := by
  rw [homogeneous_C]
  simp [aMap]

private theorem homogeneous_swap_constants (s : PowerSeries k) :
    homogeneousMap k (PowerSeries.map C s) = linearEquiv k (aMap k s) := by
  ext1 n
  apply LaurentPolynomial.ext
  intro i
  rw [homogeneous_coeff, Finset.sum_eq_single n]
  · change _ = (coeff n (linearMap k (aMap k s))).coeff _
    rw [linearMap_coeff]
    simp only [aMap, coeff_map, LaurentPolynomial.invert_C, LaurentPolynomial.T_pow, mul_neg,
      mul_one, mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
    exact Finsupp.single_apply.symm
  · intro j hj hne
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [coeff_map, coeff_C, show n - j ≠ 0 by omega]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private theorem homogeneous_swap (p : Polynomial (PowerSeries k)) :
    homogeneousMap k (swapPolynomial k p) = linearEquiv k (homogeneousMap k (p : PowerSeries (PowerSeries k))) := by
  change (homogeneousMap k).comp (swapPolynomial k) p =
    ((linearEquiv k).toRingHom.comp ((homogeneousMap k).comp Polynomial.coeToPowerSeries.ringHom)) p
  congr 1
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, swapPolynomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      homogeneous_C, homogeneous_swap_constants]
    rfl
  · have h : linearEquiv k (X * inverseX k) = X := by
      rw [← linearEquiv_t]
      exact linearMap_involutive k (X : Overlap k)
    simp only [RingHom.comp_apply, swapPolynomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
      homogeneous_innerX, homogeneous_outerX]
    exact h.symm

private noncomputable def swapToChart : Polynomial (PowerSeries k) →+* Chart k :=
  Polynomial.eval₂RingHom (PowerSeries.map Polynomial.C) (C (Polynomial.X : Polynomial k))

private theorem swapToChart_map (p : Polynomial (PowerSeries k)) :
    PowerSeries.map Polynomial.coeToPowerSeries.ringHom (swapToChart k p) = swapPolynomial k p := by
  change ((PowerSeries.map Polynomial.coeToPowerSeries.ringHom).comp (swapToChart k)) p = _
  congr 1
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, swapToChart, swapPolynomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    ext1 n
    simp [coeff_map]
  · simp only [RingHom.comp_apply, swapToChart, swapPolynomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    ext1 n
    cases n <;> simp [Polynomial.coeToPowerSeries.ringHom_apply]

private theorem swapPolynomial_injective : Function.Injective (swapPolynomial k) := by
  intro p q h
  apply Polynomial.coe_injective (R := PowerSeries k)
  apply homogeneous_injective k
  apply (linearEquiv k).injective
  rw [← homogeneous_swap, ← homogeneous_swap, h]

private noncomputable def embedIntegral : Polynomial (Polynomial k) →+* PowerSeries (PowerSeries k) :=
  (PowerSeries.map Polynomial.coeToPowerSeries.ringHom).comp Polynomial.coeToPowerSeries.ringHom

private theorem two_axis_rational (p q r s : Polynomial (PowerSeries k)) (hq : q ≠ 0) (hs : s ≠ 0)
    (h : (p : PowerSeries (PowerSeries k)) * swapPolynomial k s =
      swapPolynomial k r * (q : PowerSeries (PowerSeries k))) :
    ∃ a b : Polynomial (Polynomial k), b ≠ 0 ∧
      (p : PowerSeries (PowerSeries k)) * embedIntegral k b =
        (q : PowerSeries (PowerSeries k)) * embedIntegral k a := by
  have hs₀ : swapPolynomial k s ≠ 0 := by
    intro he
    apply hs
    apply swapPolynomial_injective k
    simpa only [map_zero] using he
  have he : PowerSeries.map Polynomial.coeToPowerSeries.ringHom (swapToChart k r) *
      (q : PowerSeries (PowerSeries k)) =
      PowerSeries.map Polynomial.coeToPowerSeries.ringHom (swapToChart k s) *
        (p : PowerSeries (PowerSeries k)) := by
    rw [swapToChart_map, swapToChart_map, ← h, mul_comm]
  obtain ⟨a, b, hb, hab⟩ := rational_series_descends_integral
    Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective (R := k))
    (swapToChart k r) (swapToChart k s) p q hq he
  have hab' := congrArg (PowerSeries.map Polynomial.coeToPowerSeries.ringHom) hab
  change _ = _ at hab'
  rw [map_mul, map_mul, swapToChart_map, swapToChart_map] at hab'
  change swapPolynomial k r * embedIntegral k b = swapPolynomial k s * embedIntegral k a at hab'
  refine ⟨a, b, hb, mul_left_cancel₀ hs₀ ?_⟩
  linear_combination embedIntegral k b * h + (q : PowerSeries (PowerSeries k)) * hab'

private noncomputable def integralToChart (p : Polynomial (Polynomial k)) (d : ℕ) :
    Polynomial (Polynomial k) :=
  ∑ j ∈ Finset.range (d + 1), (p.coeff j).map Polynomial.C * Polynomial.X ^ j *
    Polynomial.C (Polynomial.X ^ (d - j))

private theorem integralToChart_eval (p : Polynomial (Polynomial k)) (d : ℕ) (hd : p.natDegree ≤ d) :
    toOverlap k (polynomialInChart k (integralToChart k p d)) =
      coordinateX k ^ d * homogeneousMap k (embedIntegral k p) := by
  have hp := p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)
  have he := congrArg (fun z => coordinateX k ^ d * homogeneousMap k (embedIntegral k z)) hp
  rw [he]
  simp only [integralToChart, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ : toOverlap k (polynomialInChart k ((p.coeff j).map Polynomial.C)) =
      aMap k (p.coeff j : PowerSeries k) := by
    rw [aMap_chart, polynomialInChart_coe, Polynomial.polynomial_map_coe]
  have h₂ : toOverlap k (polynomialInChart k (Polynomial.X : Polynomial (Polynomial k))) = X := by
    rw [polynomialInChart_coe, Polynomial.coe_X]
    simp [toOverlap]
  have h₃ : toOverlap k (polynomialInChart k (Polynomial.C Polynomial.X)) = coordinateX k := by
    rw [polynomialInChart_coe, Polynomial.coe_C, toOverlap_const, Polynomial.toLaurent_X, coordinateX]
  have h₄ : embedIntegral k (Polynomial.monomial j (p.coeff j)) =
      C (p.coeff j : PowerSeries k) * X ^ j := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [embedIntegral, Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_mul, map_pow, h₁, h₂, h₃, h₄, homogeneous_C, homogeneous_outerX]
  let x := coordinateX k
  let b : Overlap k := X * inverseX k
  let a := aMap k (p.coeff j : PowerSeries k)
  change a * X ^ j * x ^ (d - j) = x ^ d * (a * b ^ j)
  calc
    _ = a * (x * b) ^ j * x ^ (d - j) :=
      congrArg (fun r : Overlap k => a * r ^ j * x ^ (d - j)) (coordinateX_mul_b k).symm
    _ = x ^ j * x ^ (d - j) * (a * b ^ j) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']

end Homogeneous

private theorem linear_rational_of_compatible (f g : Chart k) (hg : g ≠ 0) :
    Compatible k (linearEquiv k) f g → IsRational k f g := by
  intro h
  obtain ⟨p, q, p', q', hq, hq', ⟨dp, hp⟩, ⟨dq, hqb⟩, ⟨ep, hp'⟩, ⟨eq, hq'b⟩, h₁, h₂⟩ :=
    linear_bounded_representatives k hg h
  let d := max dp dq
  let e := max ep eq
  let P := packChart k p d
  let Q := packChart k q d
  let P' := packChart k p' e
  let Q' := packChart k q' e
  let t' : Overlap k := X * inverseX k
  have hP : homogeneousMap k (P : PowerSeries (PowerSeries k)) = t' ^ d * toOverlap k p :=
    homogeneous_packChart k p d (fun n i hi => hp n i (lt_of_le_of_lt (le_max_left _ _) hi))
  have hQ : homogeneousMap k (Q : PowerSeries (PowerSeries k)) = t' ^ d * toOverlap k q :=
    homogeneous_packChart k q d (fun n i hi => hqb n i (lt_of_le_of_lt (le_max_right _ _) hi))
  have hP' : homogeneousMap k (P' : PowerSeries (PowerSeries k)) = t' ^ e * toOverlap k p' :=
    homogeneous_packChart k p' e (fun n i hi => hp' n i (lt_of_le_of_lt (le_max_left _ _) hi))
  have hQ' : homogeneousMap k (Q' : PowerSeries (PowerSeries k)) = t' ^ e * toOverlap k q' :=
    homogeneous_packChart k q' e (fun n i hi => hq'b n i (lt_of_le_of_lt (le_max_right _ _) hi))
  have ht' : t' ≠ 0 := by
    rw [← show linearEquiv k X = t' from linearEquiv_t k]
    exact (linearEquiv k).map_ne_zero_iff.mpr PowerSeries.X_ne_zero
  have hNZ (v : Chart k) (hv : v ≠ 0) (n : ℕ) (w : Polynomial (PowerSeries k))
      (hw : homogeneousMap k (w : PowerSeries (PowerSeries k)) = t' ^ n * toOverlap k v) : w ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coe_zero, map_zero] at hw
    exact mul_ne_zero (pow_ne_zero _ ht') (fun he => hv
      ((toOverlap_injective k) (he.trans (map_zero _).symm))) hw.symm
  have hcross : (P : PowerSeries (PowerSeries k)) * swapPolynomial k Q' =
      swapPolynomial k P' * (Q : PowerSeries (PowerSeries k)) := by
    apply homogeneous_injective k
    simp only [map_mul, homogeneous_swap, hP, hQ, hP', hQ', map_pow]
    have hh := congrArg (linearEquiv k) h₂
    simp only [map_mul] at hh
    have hi (v : Overlap k) : linearEquiv k (linearEquiv k v) = v := linearMap_involutive k v
    rw [hi, hi] at hh
    linear_combination (t' ^ d * (linearEquiv k t') ^ e) * hh
  obtain ⟨a, b, hb, hab⟩ := two_axis_rational k P Q P' Q'
    (hNZ q hq d Q hQ) (hNZ q' hq' e Q' hQ') hcross
  let m := max a.natDegree b.natDegree
  let a' := integralToChart k a m
  let b' := integralToChart k b m
  have ha' : toOverlap k (polynomialInChart k a') =
      coordinateX k ^ m * homogeneousMap k (embedIntegral k a) :=
    integralToChart_eval k a m (le_max_left _ _)
  have hb' : toOverlap k (polynomialInChart k b') =
      coordinateX k ^ m * homogeneousMap k (embedIntegral k b) :=
    integralToChart_eval k b m (le_max_right _ _)
  have hx : IsUnit (coordinateX k) := (LaurentPolynomial.isUnit_T 1).map C
  have hb₀ : b' ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hb'
    have hzero := (hx.pow m).mul_left_cancel (hb'.symm.trans (mul_zero _).symm)
    have he : embedIntegral k b = 0 := by
      apply homogeneous_injective k
      simpa only [map_zero] using hzero
    apply hb
    apply Polynomial.coe_injective
    apply PowerSeries.map_injective Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective (R := k))
    simpa [embedIntegral] using he
  have hpq : p * polynomialInChart k b' = polynomialInChart k a' * q := by
    apply toOverlap_injective k
    rw [map_mul, map_mul, ha', hb']
    have h' := congrArg (homogeneousMap k) hab
    rw [map_mul, map_mul, hP, hQ] at h'
    apply mul_left_cancel₀ (pow_ne_zero d ht')
    linear_combination (coordinateX k ^ m) * h'
  refine ⟨a', b', hb₀, ?_⟩
  apply mul_left_cancel₀ hq
  linear_combination (polynomialInChart k b') * h₁ + g * hpq

private theorem linear_classification (f g : Chart k) (hg : g ≠ 0) :
    Compatible k (linearEquiv k) f g ↔ IsRational k f g :=
  ⟨linear_rational_of_compatible k f g hg, linear_compatible_of_rational k⟩

section Sparse

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

local instance : UniformSpace (LaurentPolynomial k) := ⊥
local instance : DiscreteUniformity (LaurentPolynomial k) := ⟨rfl⟩

private theorem sparseX_isUnit : IsUnit (inverseX k + sparseSeries k 2) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [map_add, sparse_const, add_zero]
  exact LaurentPolynomial.isUnit_T (-1)

private noncomputable def sparseXUnit : (Overlap k)ˣ := (sparseX_isUnit k).unit

private theorem sparseXUnit_val : (sparseXUnit k : Overlap k) = inverseX k + sparseSeries k 2 :=
  IsUnit.unit_spec _

private noncomputable def sparseCoefficients : LaurentPolynomial k →+* Overlap k :=
  LaurentPolynomial.eval₂ (algebraMap k (Overlap k)) (sparseXUnit k)

private theorem sparseTEval : PowerSeries.HasEval (sparseSeries k 3) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (sparse_const k 3)

private noncomputable def sparseMap : Overlap k →+* Overlap k :=
  PowerSeries.eval₂Hom (φ := sparseCoefficients k) continuous_of_discreteTopology (sparseTEval k)

private theorem sparseMap_C (r : LaurentPolynomial k) : sparseMap k (C r) = sparseCoefficients k r := by
  simp only [sparseMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

private theorem sparseMap_x : sparseMap k (coordinateX k) = inverseX k + sparseSeries k 2 := by
  rw [coordinateX, sparseMap_C, sparseCoefficients, LaurentPolynomial.eval₂_T]
  simpa using sparseXUnit_val k

private theorem sparseMap_t : sparseMap k X = sparseSeries k 3 := by
  simp only [sparseMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

private theorem sparseCoefficients_const (r : LaurentPolynomial k) :
    constantCoeff (sparseCoefficients k r) = LaurentPolynomial.invert r := by
  have h : (constantCoeff (R := LaurentPolynomial k)).comp (sparseCoefficients k) =
      (LaurentPolynomial.invert (R := k)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp [LaurentPolynomial.algebraMap_eq_toLaurent, sparseCoefficients,
        PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_X]
      rw [← sparseMap_C, ← coordinateX, sparseMap_x, map_add, sparse_const, add_zero]
      simp [inverseX]
  exact DFunLike.congr_fun h r

private theorem seriesMap_bijective {R : Type} [CommRing R]
    (F : PowerSeries R →+* PowerSeries R) (σ : R ≃+* R) (u : PowerSeries R)
    (hu : IsUnit (constantCoeff u)) (hX : F X = X * u)
    (hC : ∀ r, constantCoeff (F (C r)) = σ r) : Function.Bijective F := by
  classical
  have hcut {f : PowerSeries R} {n : ℕ} (hf : X ^ n ∣ f) : X ^ n ∣ F f := by
    obtain ⟨a, rfl⟩ := hf
    refine ⟨u ^ n * F a, ?_⟩
    rw [map_mul, map_pow, hX, mul_pow, mul_assoc]
  have hconst (f : PowerSeries R) : constantCoeff (F f) = σ (constantCoeff f) := by
    conv_lhs => rw [f.eq_X_mul_shift_add_const]
    simp [hX, hC]
  have hlead (n : ℕ) (a : PowerSeries R) :
      coeff n (F (X ^ n * a)) = constantCoeff u ^ n * σ (constantCoeff a) := by
    rw [map_mul, map_pow, hX, mul_pow, mul_assoc]
    simpa [coeff_zero_eq_constantCoeff_apply, hconst] using
      (coeff_X_pow_mul (u ^ n * F a) n 0)
  have hdiag (n : ℕ) (r : R) :
      coeff n (F (monomial n r)) = constantCoeff u ^ n * σ r := by
    have hm : monomial n r = (X : PowerSeries R) ^ n * C r := by
      ext1 j
      simp [mul_comm, coeff_monomial]
    rw [hm, hlead, constantCoeff_C]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hz : F (a - b) = 0 := by rw [map_sub, hab, sub_self]
    apply sub_eq_zero.mp
    ext1 n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hd : (X : PowerSeries R) ^ n ∣ a - b := X_pow_dvd_iff.mpr ih
      obtain ⟨v, hv⟩ := hd
      have he := hlead n v
      rw [← hv, hz, map_zero] at he
      have hv₀ : constantCoeff v = 0 := by
        have hσ : σ (constantCoeff v) = 0 :=
          (hu.pow n).mul_left_cancel (he.symm.trans (mul_zero _).symm)
        exact σ.injective (hσ.trans (map_zero σ).symm)
      rw [hv]
      simpa [coeff_zero_eq_constantCoeff_apply, hv₀] using coeff_X_pow_mul v n 0
  · intro g
    let diag (n : ℕ) (r : R) : R := σ.symm (((↑(hu.unit⁻¹) : R) ^ n) * r)
    have hsolve (n : ℕ) (r : R) : coeff n (F (monomial n (diag n r))) = r := by
      rw [hdiag]
      unfold diag
      have hprod : constantCoeff u * (↑(hu.unit⁻¹) : R) = 1 := by
        calc
          _ = (↑hu.unit : R) * ↑(hu.unit⁻¹) := congrArg (· * (↑(hu.unit⁻¹) : R)) hu.unit_spec.symm
          _ = 1 := hu.unit.mul_inv
      rw [σ.apply_symm_apply, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]
    let step (n : ℕ) (a : PowerSeries R) :=
      a + monomial n (diag n (coeff n g - coeff n (F a)))
    let A : ℕ → PowerSeries R := Nat.rec 0 step
    have hstep (n : ℕ) : A (n + 1) = step n (A n) := rfl
    have hstable (n i : ℕ) (hi : i < n) : coeff i (A (n + 1)) = coeff i (A n) := by
      simp [hstep, step, coeff_monomial, ne_of_lt hi]
    have hA (n i : ℕ) (hi : i < n) : coeff i (F (A n)) = coeff i g := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [hstep]
        unfold step
        rw [map_add, map_add]
        by_cases hn : i = n
        · subst i
          rw [hsolve]
          abel
        · have hin : i < n := by omega
          have hd (r : R) : (X : PowerSeries R) ^ n ∣ monomial n r := by
            apply X_pow_dvd_iff.mpr
            intro j hj
            simp [coeff_monomial, ne_of_lt hj]
          rw [X_pow_dvd_iff.mp (hcut (hd _)) i hin, add_zero, ih hin]
    let a : PowerSeries R := mk fun i => coeff i (A (i + 1))
    refine ⟨a, ?_⟩
    ext1 n
    have ha (m i : ℕ) (hi : i < m) : coeff i (A m) = coeff i a := by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases he : i = m
        · subst i
          simp [a]
        · have him : i < m := by omega
          rw [hstable m i him, ih him]
    have hdiff : (X : PowerSeries R) ^ (n + 1) ∣ a - A (n + 1) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, ha _ _ hi, sub_self]
    have hh := X_pow_dvd_iff.mp (hcut hdiff) n (Nat.lt_succ_self n)
    rw [map_sub, map_sub, sub_eq_zero] at hh
    exact hh.trans (hA _ _ (Nat.lt_succ_self n))

private noncomputable def sparseEquiv : Overlap k ≃ₐ[k] Overlap k := by
  let u : Overlap k := mk fun i => coeff (i + 1) (sparseSeries k 3)
  have hu : constantCoeff u = LaurentPolynomial.T (-1) := by
    rw [show constantCoeff u = coeff 1 (sparseSeries k 3) from rfl, sparse_first]
  have hX : sparseMap k X = X * u := by
    rw [sparseMap_t]
    conv_lhs => rw [(sparseSeries k 3).eq_X_mul_shift_add_const]
    rw [sparse_const, map_zero, add_zero]
  have hb := seriesMap_bijective (sparseMap k) LaurentPolynomial.invert.toRingEquiv u
    (hu ▸ LaurentPolynomial.isUnit_T (-1)) hX (fun r => by
      rw [sparseMap_C, sparseCoefficients_const]
      rfl)
  refine { RingEquiv.ofBijective (sparseMap k) hb with commutes' := fun r => ?_ }
  change sparseMap k (algebraMap k (Overlap k) r) = _
  rw [PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_apply, sparseMap_C,
    sparseCoefficients, LaurentPolynomial.eval₂_C]
  simp [PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_apply]

private theorem seriesHom_eq_of_X_dvd {R S : Type} [CommRing R] [CommRing S]
    (F G : PowerSeries R →+* PowerSeries S) (hX : F X = G X)
    (hX₀ : (X : PowerSeries S) ∣ F X) (hC : ∀ a, F (C a) = G (C a)) : F = G := by
  have hpoly : F.comp Polynomial.coeToPowerSeries.ringHom = G.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] using hC
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using hX
  have he (H : PowerSeries R →+* PowerSeries S) (hH : X ∣ H X)
      (f : PowerSeries R) (n : ℕ) : coeff n (H f) = coeff n (H (trunc (n + 1) f : Polynomial R)) := by
    have hf : X ^ (n + 1) ∣ f - ((trunc (n + 1) f : Polynomial R) : PowerSeries R) := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      simp [coeff_trunc, hj]
    have hh : X ^ (n + 1) ∣ H (f - ((trunc (n + 1) f : Polynomial R) : PowerSeries R)) := by
      obtain ⟨v, hv⟩ := hf
      rw [hv, map_mul, map_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hH _) _
    have hc := X_pow_dvd_iff.mp hh n (Nat.lt_succ_self n)
    rwa [map_sub, map_sub, sub_eq_zero] at hc
  ext f : 1
  ext1 n
  rw [he F hX₀, he G (hX ▸ hX₀)]
  exact congrArg (coeff n) (DFunLike.congr_fun hpoly (trunc (n + 1) f))

private noncomputable def chartSparse (d : ℕ) : Chart k :=
  mk fun n => ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 0 < j ∧ j ^ d = n),
    (Polynomial.X : Polynomial k) ^ j

private noncomputable def oppositeChart : Chart k →+* Overlap k :=
  (flipCoefficients k).comp (toOverlap k)

private theorem oppositeChart_sparse (d : ℕ) : oppositeChart k (chartSparse k d) = sparseSeries k d := by
  ext1 n
  simp only [oppositeChart, flipCoefficients, toOverlap, chartSparse, sparseSeries, RingHom.comp_apply,
    coeff_map, coeff_mk, LaurentPolynomial.algebraMap_eq_toLaurent, map_sum, Polynomial.toLaurent_X_pow]
  exact Finset.sum_congr rfl (fun j _ => LaurentPolynomial.invert_T (j : ℤ))

private theorem chartSparse_const (d : ℕ) : constantCoeff (chartSparse k d) = 0 := by
  rw [chartSparse, constantCoeff_mk]
  have hr : (Finset.range 1).filter (fun j => 0 < j ∧ j ^ d = 0) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    omega
  rw [hr, Finset.sum_empty]

local instance : UniformSpace (Polynomial k) := ⊥
local instance : DiscreteUniformity (Polynomial k) := ⟨rfl⟩

private noncomputable def sparseChartCoefficients : Polynomial k →+* Chart k :=
  Polynomial.eval₂RingHom (algebraMap k (Chart k)) (C Polynomial.X + chartSparse k 2)

private theorem chartSparseTEval : PowerSeries.HasEval (chartSparse k 3) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (chartSparse_const k 3)

private noncomputable def sparseChartMap : Chart k →+* Chart k :=
  PowerSeries.eval₂Hom (φ := sparseChartCoefficients k) continuous_of_discreteTopology
    (chartSparseTEval k)

private theorem sparseChart_C (p : Polynomial k) : sparseChartMap k (C p) = sparseChartCoefficients k p := by
  unfold sparseChartMap
  rw [PowerSeries.coe_eval₂Hom]
  exact PowerSeries.eval₂_C _ _ p

private theorem sparseChart_X : sparseChartMap k X = chartSparse k 3 := by
  unfold sparseChartMap
  rw [PowerSeries.coe_eval₂Hom]
  exact PowerSeries.eval₂_X _ _

private theorem oppositeChart_X : oppositeChart k X = X := by
  simp [oppositeChart, flipCoefficients, toOverlap]

private theorem oppositeChart_CX : oppositeChart k (C Polynomial.X) = inverseX k := by
  simp [oppositeChart, flipCoefficients, toOverlap_const, Polynomial.toLaurent_X, inverseX]

private theorem sparse_chart_intertwines (f : Chart k) :
    sparseEquiv k (toOverlap k f) = oppositeChart k (sparseChartMap k f) := by
  have ht : (sparseMap k).comp (toOverlap k) X = ((oppositeChart k).comp (sparseChartMap k)) X := by
    have hx : toOverlap k (X : Chart k) = X := by simp [toOverlap]
    simp only [RingHom.comp_apply, hx, sparseMap_t, sparseChart_X, oppositeChart_sparse]
  have hd : X ∣ (sparseMap k).comp (toOverlap k) X := by
    rw [RingHom.comp_apply, show toOverlap k (X : Chart k) = X by simp [toOverlap], sparseMap_t, X_dvd_iff]
    exact sparse_const k 3
  have hc : (sparseCoefficients k).comp Polynomial.toLaurent =
      (oppositeChart k).comp (sparseChartCoefficients k) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, sparseCoefficients, Polynomial.toLaurent_C,
        LaurentPolynomial.eval₂_C, sparseChartCoefficients, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [oppositeChart, RingHom.comp_apply, toOverlap_algebraMap]
      ext1 n
      cases n <;> simp [flipCoefficients, PowerSeries.algebraMap_apply,
        LaurentPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, Polynomial.toLaurent_X, ← sparseMap_C,
        sparseChartCoefficients, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        map_add, oppositeChart_CX, oppositeChart_sparse]
      exact sparseMap_x k
  have he := seriesHom_eq_of_X_dvd ((sparseMap k).comp (toOverlap k))
    ((oppositeChart k).comp (sparseChartMap k)) ht hd (fun p => by
      simp only [RingHom.comp_apply, toOverlap_const, sparseMap_C, sparseChart_C]
      exact DFunLike.congr_fun hc p)
  exact DFunLike.congr_fun he f

private theorem sparse_right_bounded (f g f' g' : Chart k) (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : sparseEquiv k (toOverlap k f) * toOverlap k g' =
      toOverlap k f' * sparseEquiv k (toOverlap k g)) :
    ∃ p q : Chart k, q ≠ 0 ∧ (∃ d, degreeBounded k p d) ∧
      (∃ d, degreeBounded k q d) ∧ f' * q = p * g' := by
  have hg₁ : sparseChartMap k g ≠ 0 := by
    intro hz
    have he := sparse_chart_intertwines k g
    rw [hz, map_zero] at he
    apply hg
    apply toOverlap_injective k
    apply (sparseEquiv k).injective
    simpa only [map_zero] using he
  apply without_rescaling k hg' hg₁ (f' := sparseChartMap k f)
  simpa only [sparse_chart_intertwines, oppositeChart, RingHom.comp_apply] using h.symm

private noncomputable def swapSeries : PowerSeries (PowerSeries k) ≃ₐ[k] PowerSeries (PowerSeries k) :=
  (MvPowerSeries.optionEquivLeft Unit k).symm.trans
    ((MvPowerSeries.renameEquiv k (Equiv.swap (none : Option Unit) (some ()))).trans
      (MvPowerSeries.optionEquivLeft Unit k))

private theorem swapSeries_coeff (f : PowerSeries (PowerSeries k)) (i j : ℕ) :
    coeff i (coeff j (swapSeries k f)) = coeff j (coeff i f) := by
  classical
  let e := Equiv.swap (none : Option Unit) (some ())
  let a := (Finsupp.single () j).optionElim i
  have he : Finsupp.embDomain e.toEmbedding a = (Finsupp.single () i).optionElim j := by
    apply Finsupp.ext
    rintro (_ | u)
    · have h : e (some ()) = none := by simp [e]
      have hh := Finsupp.embDomain_apply_self e.toEmbedding a (some ())
      change (Finsupp.embDomain e.toEmbedding a) (e (some ())) = a (some ()) at hh
      simpa [h, a] using hh
    · cases u
      have h : e none = some () := by simp [e]
      have hh := Finsupp.embDomain_apply_self e.toEmbedding a none
      change (Finsupp.embDomain e.toEmbedding a) (e none) = a none at hh
      simpa [h, a] using hh
  change MvPowerSeries.coeff (Finsupp.single () i) (coeff j (swapSeries k f)) = _
  simp only [swapSeries, AlgEquiv.trans_apply, MvPowerSeries.coeff_coeff_optionEquivLeft,
    MvPowerSeries.renameEquiv_apply]
  change MvPowerSeries.coeff _ (MvPowerSeries.rename e ((MvPowerSeries.optionEquivLeft Unit k).symm f)) = _
  rw [← he]
  have hh := MvPowerSeries.coeff_embDomain_rename e.toEmbedding
    ((MvPowerSeries.optionEquivLeft Unit k).symm f) a
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding a)
    (MvPowerSeries.rename e ((MvPowerSeries.optionEquivLeft Unit k).symm f)) = _ at hh
  rw [hh]
  have h := MvPowerSeries.coeff_coeff_optionEquivLeft ((MvPowerSeries.optionEquivLeft Unit k).symm f)
    i (Finsupp.single () j)
  simpa [a, PowerSeries.coeff] using h.symm

private noncomputable def transposeChart : Chart k →+* PowerSeries (PowerSeries k) :=
  (swapSeries k).toRingHom.comp (PowerSeries.map Polynomial.coeToPowerSeries.ringHom)

private theorem transposeChart_coeff (f : Chart k) (i j : ℕ) :
    coeff i (coeff j (transposeChart k f)) = (coeff i f).coeff j := by
  change coeff i (coeff j (swapSeries k (PowerSeries.map Polynomial.coeToPowerSeries.ringHom f))) = _
  rw [swapSeries_coeff, coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

private noncomputable def sparseByCoordinate (d : ℕ) : Chart k :=
  mk fun j => if 0 < j then Polynomial.X ^ (j ^ d) else 0

private theorem transposeChart_sparse (d : ℕ) (hd : 0 < d) :
    transposeChart k (chartSparse k d) = PowerSeries.map Polynomial.coeToPowerSeries.ringHom (sparseByCoordinate k d) := by
  classical
  ext1 j
  ext1 i
  rw [transposeChart_coeff, chartSparse, sparseByCoordinate, coeff_map, coeff_mk, coeff_mk]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  by_cases hj : 0 < j ∧ j ^ d = i
  · rw [Finset.sum_eq_single j, if_pos hj.1, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      if_pos rfl, if_pos hj.2.symm]
    · intro j' hj' hne
      simp [Polynomial.coeff_X_pow, hne.symm]
    · intro hn
      have hjle : j ≤ j ^ d := by
        cases d with
        | zero => omega
        | succ d =>
          rw [pow_succ']
          exact Nat.le_mul_of_pos_right _ (pow_pos hj.1 _)
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)).elim
  · have hz : ∑ j' ∈ (Finset.range (i + 1)).filter (fun j' => 0 < j' ∧ j' ^ d = i),
        ((Polynomial.X : Polynomial k) ^ j').coeff j = 0 := by
      apply Finset.sum_eq_zero
      intro j' hj'
      have hne : j ≠ j' := by
        intro he
        subst j'
        exact hj (Finset.mem_filter.mp hj').2
      simp [Polynomial.coeff_X_pow, hne]
    rw [hz]
    by_cases hj₀ : 0 < j
    · rw [if_pos hj₀, Polynomial.coeff_X_pow, if_neg (fun he => hj ⟨hj₀, he.symm⟩)]
    · rw [if_neg hj₀, Polynomial.coeff_zero]

private theorem transposeChart_series (s : PowerSeries k) :
    transposeChart k (PowerSeries.map Polynomial.C s) = C s := by
  ext1 j
  ext1 i
  rw [transposeChart_coeff, coeff_map, Polynomial.coeff_C, coeff_C]
  split <;> simp_all

private theorem transposeChart_coordinate : transposeChart k (C Polynomial.X) = X := by
  ext1 j
  ext1 i
  rw [transposeChart_coeff, coeff_C, coeff_X]
  by_cases h : i = 0 <;> by_cases h' : j = 1 <;> simp [h, h', Ne.symm, Polynomial.coeff_X]

private theorem transposeChart_scalar (c : k) :
    transposeChart k (algebraMap k (Chart k) c) = algebraMap k (PowerSeries (PowerSeries k)) c := by
  simp only [PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply]
  simpa only [PowerSeries.map_C] using (transposeChart_series k (C ((algebraMap k k) c)))

private theorem sparseByCoordinate_eval : PowerSeries.HasEval (sparseByCoordinate k 3) := by
  apply PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
  simp [sparseByCoordinate]

private noncomputable def coordinateCoefficients : Polynomial k →+* Chart k :=
  Polynomial.eval₂RingHom (algebraMap k (Chart k)) (X + sparseByCoordinate k 2)

private noncomputable def sparseCoordinateMap : Chart k →+* Chart k :=
  PowerSeries.eval₂Hom (φ := coordinateCoefficients k) continuous_of_discreteTopology
    (sparseByCoordinate_eval k)

private theorem sparseCoordinate_C (p : Polynomial k) :
    sparseCoordinateMap k (C p) = coordinateCoefficients k p := by
  simp only [sparseCoordinateMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

private theorem sparseCoordinate_X : sparseCoordinateMap k X = sparseByCoordinate k 3 := by
  simp only [sparseCoordinateMap, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

private theorem transpose_sparseChart (f : Chart k) :
    transposeChart k (sparseChartMap k f) = PowerSeries.map Polynomial.coeToPowerSeries.ringHom
      (sparseCoordinateMap k f) := by
  let F := (transposeChart k).comp (sparseChartMap k)
  let G := (PowerSeries.map Polynomial.coeToPowerSeries.ringHom).comp (sparseCoordinateMap k)
  have hx : F X = G X := by
    simp [F, G, sparseChart_X, sparseCoordinate_X, transposeChart_sparse]
  have hdiv : X ∣ F X := by
    apply X_dvd_iff.mpr
    simp [F, sparseChart_X, transposeChart_sparse, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map, sparseByCoordinate]
  have hc : (transposeChart k).comp (sparseChartCoefficients k) =
      (PowerSeries.map Polynomial.coeToPowerSeries.ringHom).comp (coordinateCoefficients k) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, sparseChartCoefficients, coordinateCoefficients,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, transposeChart_scalar]
      simp [PowerSeries.algebraMap_apply]
    · simp [sparseChartCoefficients, coordinateCoefficients, transposeChart_coordinate, transposeChart_sparse]
  have he := seriesHom_eq_of_X_dvd F G hx hdiv (fun p => by
    simp only [F, G, RingHom.comp_apply, sparseChart_C, sparseCoordinate_C]
    exact DFunLike.congr_fun hc p)
  exact DFunLike.congr_fun he f

private noncomputable def reflectChart (f : Chart k) (d : ℕ) : Chart k :=
  ∑ j ∈ Finset.range (d + 1), C (Polynomial.X ^ (d - j)) *
    PowerSeries.map Polynomial.C (coordinateSeries k f j)

private theorem reflectChart_overlap (f : Chart k) (d : ℕ) (hf : degreeBounded k f d) :
    toOverlap k (reflectChart k f d) = coordinateX k ^ d * oppositeChart k f := by
  conv_rhs => rw [chart_sum_coordinates k f d hf]
  simp only [reflectChart, map_sum, map_mul, Finset.mul_sum, toOverlap_xpow, ← aMap_chart]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ : oppositeChart k (C (Polynomial.X ^ j)) = (inverseX k) ^ j := by
    simpa only [map_pow] using congrArg (· ^ j) (oppositeChart_CX k)
  have h₂ : oppositeChart k (map Polynomial.C (coordinateSeries k f j)) =
      aMap k (coordinateSeries k f j) := by
    change flipCoefficients k (toOverlap k _) = _
    rw [← aMap_chart]
    ext1 n
    simp [flipCoefficients, aMap, coeff_map]
  rw [h₁, h₂]
  have he (n : ℕ) : coordinateX k ^ n * inverseX k ^ n = 1 := by
    rw [← mul_pow]
    have hx : coordinateX k * inverseX k = 1 := by
      rw [coordinateX, inverseX, ← map_mul, ← LaurentPolynomial.T_add]
      norm_num
    rw [hx, one_pow]
  calc
    _ = (coordinateX k ^ (d - j) * (coordinateX k ^ j * inverseX k ^ j)) *
        aMap k (coordinateSeries k f j) := by rw [he, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjd, mul_assoc]

private noncomputable def reflectPolynomial (f : Chart k) (d : ℕ) : Polynomial (PowerSeries k) :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial (d - j) (coordinateSeries k f j)

private theorem transpose_reflect (f : Chart k) (d : ℕ) :
    transposeChart k (reflectChart k f d) = (reflectPolynomial k f d : PowerSeries (PowerSeries k)) := by
  change transposeChart k (reflectChart k f d) = Polynomial.coeToPowerSeries.ringHom (reflectPolynomial k f d)
  simp only [reflectChart, reflectPolynomial, map_sum, map_mul, transposeChart_series,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial]
  apply Finset.sum_congr rfl
  intro j hj
  have h : transposeChart k (C (Polynomial.X ^ (d - j))) = X ^ (d - j) := by
    simpa only [map_pow] using congrArg (· ^ (d - j)) (transposeChart_coordinate k)
  rw [h]
  ext1 n
  simp [coeff_monomial]

private theorem sparse_coordinate_rational {f g : Chart k} (hg : g ≠ 0)
    (h : Compatible k (sparseEquiv k) f g) :
    IsRational k (sparseCoordinateMap k f) (sparseCoordinateMap k g) := by
  obtain ⟨f', g', hg', h⟩ := h
  obtain ⟨p, q, hq, ⟨dp, hp⟩, ⟨dq, hq'⟩, hpq⟩ := sparse_right_bounded k f g f' g' hg hg' h
  have hpq' := congrArg (toOverlap k) hpq
  simp only [map_mul] at hpq'
  have he : sparseEquiv k (toOverlap k f) * toOverlap k q =
      toOverlap k p * sparseEquiv k (toOverlap k g) := by
    apply mul_left_cancel₀ (a := toOverlap k g')
    · exact fun he => hg' ((toOverlap_injective k) (he.trans (map_zero _).symm))
    · linear_combination (toOverlap k q) * h + (sparseEquiv k (toOverlap k g)) * hpq'
  have hF := congrArg (flipCoefficients k) he
  simp only [map_mul, sparse_chart_intertwines, oppositeChart, RingHom.comp_apply,
    flipCoefficients_involutive k _] at hF
  change toOverlap k (sparseChartMap k f) * oppositeChart k q =
    oppositeChart k p * toOverlap k (sparseChartMap k g) at hF
  let d := max dp dq
  have hP := reflectChart_overlap k p d (fun n i hi => hp n i (lt_of_le_of_lt (le_max_left _ _) hi))
  have hQ := reflectChart_overlap k q d (fun n i hi => hq' n i (lt_of_le_of_lt (le_max_right _ _) hi))
  have hR : sparseChartMap k f * reflectChart k q d = sparseChartMap k g * reflectChart k p d := by
    apply toOverlap_injective k
    rw [map_mul, map_mul, hP, hQ]
    linear_combination (coordinateX k ^ d) * hF
  have hR' := congrArg (transposeChart k) hR
  simp only [map_mul, transpose_sparseChart, transpose_reflect] at hR'
  have hq₀ : reflectPolynomial k q d ≠ 0 := by
    intro hz
    have hh := transpose_reflect k q d
    rw [hz, Polynomial.coe_zero] at hh
    have hinj : Function.Injective (transposeChart k) :=
      (swapSeries k).injective.comp (PowerSeries.map_injective Polynomial.coeToPowerSeries.ringHom
        (Polynomial.coe_injective (R := k)))
    have hzero : reflectChart k q d = 0 := hinj (hh.trans (map_zero _).symm)
    rw [hzero, map_zero] at hQ
    have hx : IsUnit (coordinateX k) := (LaurentPolynomial.isUnit_T 1).map C
    have ho : oppositeChart k q = 0 := (hx.pow d).mul_left_cancel (hQ.symm.trans (mul_zero _).symm)
    have hq1 : toOverlap k q = 0 := by
      apply (flipCoefficients_involutive k).injective
      simpa only [oppositeChart, RingHom.comp_apply, map_zero] using ho
    exact hq ((toOverlap_injective k) (hq1.trans (map_zero _).symm))
  obtain ⟨a, b, hb, hab⟩ := rational_series_descends_integral
    Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective (R := k))
    (sparseCoordinateMap k f) (sparseCoordinateMap k g)
    (reflectPolynomial k p d) (reflectPolynomial k q d) hq₀ hR'
  refine ⟨a, b, hb, ?_⟩
  simpa only [polynomialInChart_coe, mul_comm (polynomialInChart k a), mul_comm (a : Chart k)] using hab

end Sparse

private theorem power_remainders_add {a b d : ℕ} (hd : d = 2 ∨ d = 3) :
    a ^ d + b ^ d ≤ (a + b) ^ d := by
  rcases hd with rfl | rfl
  · have h : 0 ≤ (a : ℤ) * b := by positivity
    exact_mod_cast (show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ≤ ((a : ℤ) + b) ^ 2 by nlinarith)
  · have h : 0 ≤ (a : ℤ) * b * ((a : ℤ) + b) := by positivity
    exact_mod_cast (show (a : ℤ) ^ 3 + (b : ℤ) ^ 3 ≤ ((a : ℤ) + b) ^ 3 by nlinarith)

private theorem power_remainders_carry {a b cap d : ℕ} (ha : a ≤ cap) (hb : b ≤ cap)
    (hc : cap ≤ a + b) (hd : d = 2 ∨ d = 3) :
    a ^ d + b ^ d ≤ cap ^ d + (a + b - cap) ^ d := by
  have ha' : (a : ℤ) ≤ cap := by exact_mod_cast ha
  have hb' : (b : ℤ) ≤ cap := by exact_mod_cast hb
  have h : 0 ≤ ((cap : ℤ) - a) * ((cap : ℤ) - b) :=
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  rcases hd with rfl | rfl
  · have hh : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ≤ (cap : ℤ) ^ 2 + ((a : ℤ) + b - cap) ^ 2 := by
      nlinarith
    rw [← Nat.cast_add, ← Nat.cast_sub hc] at hh
    exact_mod_cast hh
  · have h' : 0 ≤ ((cap : ℤ) - a) * ((cap : ℤ) - b) * ((a : ℤ) + b) :=
      mul_nonneg h (by positivity)
    have hh : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 ≤ (cap : ℤ) ^ 3 + ((a : ℤ) + b - cap) ^ 3 := by
      nlinarith
    rw [← Nat.cast_add, ← Nat.cast_sub hc] at hh
    exact_mod_cast hh

private def packingWeight (cap d n : ℕ) : ℕ := (n / cap) * cap ^ d + (n % cap) ^ d

private theorem packingWeight_add {cap d : ℕ} (hcap : 0 < cap) (hd : d = 2 ∨ d = 3)
    (a b : ℕ) : packingWeight cap d a + packingWeight cap d b ≤ packingWeight cap d (a + b) := by
  have ha := Nat.mod_lt a hcap
  have hb := Nat.mod_lt b hcap
  by_cases hc : cap ≤ a % cap + b % cap
  · unfold packingWeight
    rw [Nat.add_div_eq_of_le_mod_add_mod hc hcap]
    have hmod : a % cap + b % cap - cap = (a + b) % cap := by
      have hh := Nat.add_mod_add_of_le_add_mod hc
      omega
    have he := power_remainders_carry ha.le hb.le hc hd
    rw [hmod] at he
    rw [add_mul, add_mul, one_mul]
    omega
  · unfold packingWeight
    rw [Nat.add_div_eq_of_add_mod_lt (not_le.mp hc), Nat.add_mod_of_add_mod_lt (not_le.mp hc), add_mul]
    have he := power_remainders_add (a := a % cap) (b := b % cap) hd
    omega

private theorem packingWeight_of_le {cap d n : ℕ} (hcap : 0 < cap) (hd : 0 < d) (hn : n ≤ cap) :
    packingWeight cap d n = n ^ d := by
  rcases lt_or_eq_of_le hn with hlt | h
  · simp [packingWeight, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · subst n
    simp [packingWeight, Nat.div_self hcap, hd.ne']

private theorem packingWeight_mono {cap d a b : ℕ} (hcap : 0 < cap)
    (hd : d = 2 ∨ d = 3) (hab : a ≤ b) : packingWeight cap d a ≤ packingWeight cap d b := by
  have h := packingWeight_add hcap hd a (b - a)
  rw [Nat.add_sub_of_le hab] at h
  omega

private theorem packingWeight_multiple_add {cap d r : ℕ} (m : ℕ) (hcap : 0 < cap)
    (hr : r < cap) : packingWeight cap d (m * cap + r) = m * cap ^ d + r ^ d := by
  unfold packingWeight
  have hdiv : (m * cap + r) / cap = m := by
    rw [Nat.add_div_eq_of_add_mod_lt (by simp [Nat.mod_eq_of_lt hr, hr]),
      Nat.div_eq_of_lt hr, Nat.mul_div_cancel _ hcap, add_zero]
  rw [hdiv]
  simp [Nat.mod_eq_of_lt hr]

private theorem packingWeight_le_scaled {cap d : ℕ} (hcap : 0 < cap) (hd : 0 < d) (n : ℕ) :
    packingWeight cap d n ≤ n * cap ^ (d - 1) := by
  have hpow : cap ^ d = cap * cap ^ (d - 1) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp [pow_succ']
  have hmod : (n % cap) ^ d ≤ (n % cap) * cap ^ (d - 1) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mod_lt n hcap).le _)
  unfold packingWeight
  rw [hpow, ← mul_assoc]
  calc
    _ ≤ n / cap * cap * cap ^ (d - 1) + (n % cap) * cap ^ (d - 1) := Nat.add_le_add_left hmod _
    _ = n * cap ^ (d - 1) := by rw [← add_mul, mul_comm (n / cap) cap, add_comm, Nat.mod_add_div]

private theorem packing_growth_bound {m s C cap d i : ℕ} (hm : 0 < m) (hd : d = 2 ∨ d = 3)
    (hcap : m + s < cap) (hC : C * (m + 2 * (m + s)) ≤ cap) (hi : i ≤ m * (cap + 1) + s) :
    C * (i ^ (d - 1) + 1) + packingWeight cap d (m * (cap + 1) + s - i) ≤
      m * cap ^ d + (C * ((m + s) ^ (d - 1) + 1) + (m + s) ^ d) := by
  let b := m + s
  have hhcap : 0 < cap := by omega
  have hdp : 0 < d := by omega
  have hb : b < cap := hcap
  have he : m * (cap + 1) + s = m * cap + b := by simp [b, mul_add, add_assoc]
  by_cases h : i ≤ b
  · have hw := packingWeight_mono hhcap hd (Nat.sub_le (m * (cap + 1) + s) i)
    rw [he, packingWeight_multiple_add m hhcap hb] at hw
    have hc := Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.pow_le_pow_left h (d - 1)) 1)
    rw [he]
    change _ ≤ m * cap ^ d + (C * (b ^ (d - 1) + 1) + b ^ d)
    exact (Nat.add_le_add hc hw).trans_eq (by ac_rfl)
  · let u := i - b
    let rem := m * (cap + 1) + s - i
    have hi' : i = b + u := by dsimp [u]; omega
    have hr : rem + u = m * cap := by dsimp [rem, u]; omega
    have hsum : rem * cap ^ (d - 1) + u * cap ^ (d - 1) = m * cap ^ d := by
      rw [← add_mul, hr, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hc : C * (i ^ (d - 1) + 1) ≤ C * (b ^ (d - 1) + 1) + u * cap ^ (d - 1) := by
      rcases hd with rfl | rfl
      · norm_num
        have hCle : C ≤ cap := (Nat.le_mul_of_pos_right C (by omega : 0 < m + 2 * (m + s))).trans hC
        calc
          _ = C * (b + 1) + u * C := by rw [hi']; ring
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left u hCle) _
      · norm_num
        have hl : i + b ≤ (m + 2 * b) * cap := by
          calc
            _ ≤ m * cap + 2 * b := by omega
            _ ≤ _ := by
              rw [add_mul]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hhcap) _
        have hCle : C * (i + b) ≤ cap ^ 2 := by
          calc
            _ ≤ C * ((m + 2 * b) * cap) := Nat.mul_le_mul_left _ hl
            _ = (C * (m + 2 * b)) * cap := by ring
            _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hC
        calc
          _ = C * (b ^ 2 + 1) + u * (C * (i + b)) := by rw [hi']; ring
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left u hCle) _
    have hw := packingWeight_le_scaled hhcap hdp rem
    change C * (i ^ (d - 1) + 1) + packingWeight cap d rem ≤
      m * cap ^ d + (C * (b ^ (d - 1) + 1) + b ^ d)
    exact (Nat.add_le_add hc hw).trans (by omega)

private theorem packed_power_coeff (w : Chart k) {cap d : ℕ} (hcap : 0 < cap) (hd : d = 2 ∨ d = 3)
    (hw : ∀ j, (coeff j w).natDegree ≤ j ^ d) (hzero : ∀ j, cap < j → coeff j w = 0)
    (m n : ℕ) : (coeff n (w ^ m)).natDegree ≤ packingWeight cap d n := by
  induction m generalizing n with
  | zero =>
    cases n <;> simp [packingWeight, show d ≠ 0 by omega]
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have he : j.1 + j.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    by_cases hh : j.2 ≤ cap
    · calc
        _ ≤ packingWeight cap d j.1 + j.2 ^ d :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ih _) (hw _))
        _ ≤ packingWeight cap d (j.1 + j.2) := by
          rw [← packingWeight_of_le hcap (by omega : 0 < d) hh]
          exact packingWeight_add hcap hd _ _
        _ = _ := by rw [he]
    · rw [hzero _ (by omega), mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _

private theorem truncated_evaluation_degree (p : Polynomial (Chart k)) (w : Chart k)
    {m s C cap d : ℕ} (hm : 0 < m) (hd : d = 2 ∨ d = 3) (hcap : m + s < cap)
    (hC : C * (m + 2 * (m + s)) ≤ cap) (hw : ∀ j, (coeff j w).natDegree ≤ j ^ d)
    (hzero : ∀ j, cap < j → coeff j w = 0)
    (hp : ∀ i j, (coeff i (p.coeff j)).natDegree ≤ C * (i ^ (d - 1) + 1)) :
    (coeff (m * (cap + 1) + s) (p.eval w)).natDegree ≤
      m * cap ^ d + (C * ((m + s) ^ (d - 1) + 1) + (m + s) ^ d) := by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  have hs : u.1 + u.2 = m * (cap + 1) + s := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  have hu' : u.2 = m * (cap + 1) + s - u.1 := by omega
  calc
    _ ≤ C * (u.1 ^ (d - 1) + 1) + packingWeight cap d u.2 := Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (hp _ _) (packed_power_coeff k w (by omega) hd hw hzero _ _))
    _ ≤ _ := by rw [hu']; exact packing_growth_bound hm hd hcap hC (by omega)

private theorem first_tail_coefficient (q : Polynomial (Chart k)) (u v : Chart k) (m n s : ℕ)
    (hm : m ≤ q.natDegree) (hs : s < n)
    (hq : q.coeff m = X ^ s * v)
    (hbelow : ∀ j < m, (X : Chart k) ^ (m * n + s + 1) ∣ q.coeff j) :
    coeff (m * n + s) (q.eval (X ^ n * u)) = constantCoeff v * constantCoeff u ^ m := by
  classical
  rw [Polynomial.eval_eq_sum_range, map_sum, Finset.sum_eq_single m]
  · rw [hq, mul_pow, ← pow_mul, mul_comm n m]
    have he : X ^ s * v * (X ^ (m * n) * u ^ m) =
        (X : Chart k) ^ (m * n + s) * (v * u ^ m) := by rw [pow_add]; ring
    rw [he]
    simpa [coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul (v * u ^ m) (m * n + s) 0
  · intro j hj hjm
    by_cases h : j < m
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hbelow j h) _) _ (Nat.lt_succ_self _)
    · have hnj : m * n + s < n * j := by
        calc
          _ < (m + 1) * n := by rw [add_mul, one_mul]; omega
          _ ≤ j * n := Nat.mul_le_mul_right _ (by omega)
          _ = _ := Nat.mul_comm ..
      rw [mul_pow, ← pow_mul]
      apply X_pow_dvd_iff.mp _ _ hnj
      refine ⟨q.coeff j * u ^ j, ?_⟩
      ring
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

private theorem sparse_growth_polynomial_eval (p : Polynomial (Chart k)) (w : Chart k)
    {C d : ℕ} (hd : d = 2 ∨ d = 3) (hw : ∀ j, (coeff j w).natDegree ≤ j ^ d)
    (hlead : ∀ j, 2 ≤ j → coeff j w = Polynomial.X ^ (j ^ d))
    (hp : ∀ i j, (coeff i (p.coeff j)).natDegree ≤ C * (i ^ (d - 1) + 1)) :
    p.eval w = 0 → p = 0 := by
  intro h
  by_contra hp₀
  let q := Polynomial.taylor w p
  have hq₀ : q ≠ 0 := fun he => hp₀ ((Polynomial.taylor_eq_zero w p).mp he)
  let m := q.natTrailingDegree
  have hqm : q.coeff m ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq₀
  have hm : 0 < m := by
    by_contra! he
    have hx : m = 0 := by omega
    have hw₀ : q.coeff 0 = 0 := by
      change (Polynomial.taylor w p).coeff 0 = 0
      rw [Polynomial.taylor_coeff_zero, h]
    exact hqm (hx.symm ▸ hw₀)
  let s := (q.coeff m).order.toNat
  let v := divXPowOrder (q.coeff m)
  have hv : constantCoeff v ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hqm
  let E := C * ((m + s) ^ (d - 1) + 1) + (m + s) ^ d
  let cap := m + s + C * (m + 2 * (m + s)) + E + 1
  let n := cap + 1
  have hhcap : m + s < cap := by dsimp [cap]; omega
  have hhC : C * (m + 2 * (m + s)) ≤ cap := by dsimp [cap]; omega
  have hs : s < n := by dsimp [n]; omega
  have hn : 2 ≤ n := by dsimp [n, cap]; omega
  let w₀ : Chart k := (trunc n w : Polynomial (Polynomial k))
  let u : Chart k := -mk fun i => coeff (i + n) w
  have htail : w₀ - w = X ^ n * u := by
    have he := eq_shift_mul_X_pow_add_trunc n w
    change w = (mk fun i => coeff (i + n) w) * X ^ n + w₀ at he
    have hx := congrArg Neg.neg he
    simp only [neg_add, u] at hx ⊢
    linear_combination hx
  have hu : constantCoeff u = -(Polynomial.X ^ (n ^ d)) := by
    simpa [u] using congrArg Neg.neg (hlead n hn)
  have ht := first_tail_coefficient k q u v m n s (Polynomial.natTrailingDegree_le_natDegree q) hs
    X_pow_order_mul_divXPowOrder.symm (fun j hj => by rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj]; exact dvd_zero _)
  rw [← htail, Polynomial.taylor_eval_sub] at ht
  have hbound := truncated_evaluation_degree k p w₀ hm hd hhcap hhC (fun j => by
    simp only [w₀, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hj
    · exact hw j
    · simp) (fun j hj => by simp [w₀, coeff_trunc, show ¬ j < n by dsimp [n]; omega]) hp
  change (coeff (m * n + s) (p.eval w₀)).natDegree ≤ m * cap ^ d + E at hbound
  rw [ht, hu, Polynomial.natDegree_mul hv (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero))),
    Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_pow,
    Polynomial.natDegree_X, mul_one] at hbound
  have hgap : cap ^ d + n ≤ n ^ d := by
    rcases hd with rfl | rfl <;> dsimp [n] <;> nlinarith
  have he := Nat.mul_le_mul_left m hgap
  rw [mul_add] at he
  have hEn : E < m * n := by
    have hh : E < n := by dsimp [n, cap]; omega
    exact hh.trans_le (Nat.le_mul_of_pos_left _ hm)
  omega

private def quadraticBound (f : Chart k) : Prop := ∀ n, (coeff n f).natDegree ≤ n ^ 2

private theorem quadraticBound_mul {f g : Chart k} (hf : quadraticBound k f) (hg : quadraticBound k g) :
    quadraticBound k (f * g) := by
  intro n
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have he : j.1 + j.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  calc
    _ ≤ (coeff j.1 f).natDegree + (coeff j.2 g).natDegree := Polynomial.natDegree_mul_le
    _ ≤ j.1 ^ 2 + j.2 ^ 2 := Nat.add_le_add (hf _) (hg _)
    _ ≤ (j.1 + j.2) ^ 2 := power_remainders_add (Or.inl rfl)
    _ = n ^ 2 := by rw [he]

private theorem quadraticBound_pow {f : Chart k} (hf : quadraticBound k f) (m : ℕ) :
    quadraticBound k (f ^ m) := by
  induction m with
  | zero => intro n; cases n <;> simp
  | succ m ih => rw [pow_succ]; exact quadraticBound_mul k ih hf

private theorem coordinateCoefficients_degree (p : Polynomial k) :
    quadraticBound k (coordinateCoefficients k p) := by
  have hX : quadraticBound k (X : Chart k) := by
    intro n
    rw [coeff_X]
    split <;> simp
  have hS : quadraticBound k (sparseByCoordinate k 2) := by
    intro n
    rw [sparseByCoordinate, coeff_mk]
    split <;> simp
  have hU : quadraticBound k ((X : Chart k) + sparseByCoordinate k 2) := by
    intro n
    rw [map_add]
    exact Polynomial.natDegree_add_le_of_degree_le (hX n) (hS n)
  have hc (r : k) : quadraticBound k (algebraMap k (Chart k) r) := by
    intro n
    cases n <;> simp [PowerSeries.algebraMap_apply]
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    intro n
    rw [map_add, map_add]
    exact Polynomial.natDegree_add_le_of_degree_le (ha n) (hb n)
  | monomial n a =>
    simp only [coordinateCoefficients, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    exact quadraticBound_mul k (hc a) (quadraticBound_pow k hU n)

private noncomputable def coefficientDegreeBound (p : Polynomial (Polynomial k)) : ℕ :=
  p.support.sup fun i => (p.coeff i).natDegree

private theorem coefficient_below_degreeBound (p : Polynomial (Polynomial k)) (i : ℕ) :
    (p.coeff i).natDegree ≤ coefficientDegreeBound k p := by
  by_cases h : p.coeff i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun i => (p.coeff i).natDegree) (Polynomial.mem_support_iff.mpr h)

private theorem quadraticBound_mul_polynomial {f : Chart k} (hf : quadraticBound k f)
    (p : Polynomial (Polynomial k)) (n : ℕ) :
    (coeff n (f * (p : Chart k))).natDegree ≤ n ^ 2 + coefficientDegreeBound k p := by
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have he : j.1 + j.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [Polynomial.coeff_coe]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((hf _).trans (Nat.pow_le_pow_left (by omega) _)) (coefficient_below_degreeBound k p _))

private theorem sparse_relation_coefficient_bound
    (f g : Chart k) (a b : Polynomial (Polynomial k)) (j n : ℕ) :
    (coeff n (coordinateCoefficients k (coeff j f) * (b : Chart k) -
      coordinateCoefficients k (coeff j g) * (a : Chart k))).natDegree ≤
      n ^ 2 + max (coefficientDegreeBound k a) (coefficientDegreeBound k b) := by
  rw [map_sub]
  refine (Polynomial.natDegree_sub_le_of_le ?_ ?_).trans (max_self _).le
  · exact (quadraticBound_mul_polynomial k (coordinateCoefficients_degree k _) b n).trans
      (Nat.add_le_add_left (le_max_right _ _) _)
  · exact (quadraticBound_mul_polynomial k (coordinateCoefficients_degree k _) a n).trans
      (Nat.add_le_add_left (le_max_left _ _) _)

private theorem taylor_preserves_triangle (p : Polynomial (Chart k)) (w : Chart k)
    (hw : X ∣ w) (N : ℕ) (hp : ∀ j, (X : Chart k) ^ (N - j) ∣ p.coeff j) :
    ∀ j, (X : Chart k) ^ (N - j) ∣ (Polynomial.taylor w p).coeff j := by
  intro j
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  apply Finset.dvd_sum
  intro r hr
  rw [Polynomial.hasseDeriv_coeff]
  have hd := mul_dvd_mul (dvd_mul_of_dvd_right (hp (r + j)) ((r + j).choose j : Chart k))
    (pow_dvd_pow_of_dvd hw r)
  rw [← pow_add] at hd
  exact (pow_dvd_pow X (by omega : N - j ≤ N - (r + j) + r)).trans hd

private theorem sparse_eval_trunc (f : Chart k) (N : ℕ) :
    (X : Chart k) ^ N ∣ sparseCoordinateMap k f -
      ((trunc N f).map (coordinateCoefficients k)).eval (sparseByCoordinate k 3) := by
  let F := sparseCoordinateMap k
  have he (p : Polynomial (Polynomial k)) :
      F (p : Chart k) = (p.map (coordinateCoefficients k)).eval (sparseByCoordinate k 3) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.coe_add, map_add, Polynomial.map_add, Polynomial.eval_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [F, sparseCoordinate_C, sparseCoordinate_X]
  rw [← he, ← map_sub]
  have hf : (X : Chart k) ^ N ∣ f - (trunc N f : Polynomial (Polynomial k)) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simp [coeff_trunc, hj]
  obtain ⟨v, hv⟩ := hf
  rw [hv, map_mul, map_pow]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  rw [show F X = sparseByCoordinate k 3 from sparseCoordinate_X k]
  exact X_dvd_iff.mpr (by simp [sparseByCoordinate])

private theorem translated_cutoff_stable (A : ℕ → Chart k) (P : ℕ → Polynomial (Chart k))
    (hP : ∀ N j, (P N).coeff j = if j < N then A j else 0)
    (w : Chart k) (hw : X ∣ w) {N M j s : ℕ} (hN : j + s < N) (hM : j + s < M) :
    coeff s ((Polynomial.taylor w (P N)).coeff j) =
      coeff s ((Polynomial.taylor w (P M)).coeff j) := by
  let D := j + s + 1
  have hd (r : ℕ) : (X : Chart k) ^ (D - r) ∣ (P N - P M).coeff r := by
    by_cases hr : r < D
    · simp [Polynomial.coeff_sub, hP, show r < N by dsimp [D] at hr; omega,
        show r < M by dsimp [D] at hr; omega]
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hr)]
  have hh := X_pow_dvd_iff.mp (taylor_preserves_triangle k _ w hw D hd j) s
    (by dsimp [D]; omega)
  simpa only [map_sub, Polynomial.coeff_sub, sub_eq_zero] using hh

private theorem translated_cutoff_detects (A : ℕ → Chart k) (P : ℕ → Polynomial (Chart k))
    (hP : ∀ N j, (P N).coeff j = if j < N then A j else 0)
    (w : Chart k) (hw : X ∣ w) {i : ℕ} (hi : A i ≠ 0) :
    ∃ j s N, j + s < N ∧ coeff s ((Polynomial.taylor w (P N)).coeff j) ≠ 0 := by
  by_contra! hh
  apply hi
  ext1 r
  let N := i + r + 1
  let q := Polynomial.taylor w (P N)
  have hq (j : ℕ) : (X : Chart k) ^ (N - j) ∣ q.coeff j := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    exact hh j l N (by omega)
  have hd := taylor_preserves_triangle k q (-w) (dvd_neg.mpr hw) N hq i
  have he : Polynomial.taylor (-w) q = P N := by
    simp only [q, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [he, hP, if_pos (by dsimp [N]; omega)] at hd
  simpa only [map_zero] using X_pow_dvd_iff.mp hd r (by dsimp [N]; omega)

private theorem cubic_growth_series (A : ℕ → Chart k) (P : ℕ → Polynomial (Chart k))
    (hP : ∀ N j, (P N).coeff j = if j < N then A j else 0)
    (C₀ : ℕ) (hdeg : ∀ N i j, (coeff i ((P N).coeff j)).natDegree ≤ C₀ * (i ^ 2 + 1))
    (heval : ∀ N, (X : Chart k) ^ N ∣ (P N).eval (sparseByCoordinate k 3)) :
    ∀ i, A i = 0 := by
  classical
  intro i
  by_contra hi
  let w := sparseByCoordinate k 3
  have hw : (X : Chart k) ∣ w := X_dvd_iff.mpr (by simp [w, sparseByCoordinate])
  let q (N : ℕ) := Polynomial.taylor w (P N)
  -- Below total degree N the translated coefficients are independent of the cutoff.
  let B (j s : ℕ) := ∃ N, j + s < N ∧ coeff s ((q N).coeff j) ≠ 0
  have hex : ∃ j, ∃ s, B j s := translated_cutoff_detects k A P hP w hw hi
  let m := Nat.find hex
  have hmex : ∃ s, B m s := Nat.find_spec hex
  let s := Nat.find hmex
  obtain ⟨M, hM, hlead⟩ := Nat.find_spec hmex
  have hm : 0 < m := by
    by_contra! hz
    have hm₀ : m = 0 := by omega
    apply hlead
    calc
      coeff s ((q M).coeff m) = coeff s ((q M).coeff 0) :=
        congrArg (fun j => coeff s ((q M).coeff j)) hm₀
      _ = 0 := by
        change coeff s ((Polynomial.taylor w (P M)).coeff 0) = 0
        rw [Polynomial.taylor_coeff_zero]
        exact X_pow_dvd_iff.mp (heval M) s (by change m + s < M at hM; omega)
  -- Choose a truncation whose missing leading monomial exceeds the finite degree bound.
  let E := C₀ * ((m + s) ^ 2 + 1) + (m + s) ^ 3
  let cap := m + s + C₀ * (m + 2 * (m + s)) + E + 1
  let n := cap + 1
  let L := m * n + s
  let N := m + L + s + 1
  have hN : m + s < N := by dsimp [N]; omega
  have hhcap : m + s < cap := by dsimp [cap]; omega
  have hhC : C₀ * (m + 2 * (m + s)) ≤ cap := by dsimp [cap]; omega
  have hs : s < n := by dsimp [n]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hqm : coeff s ((q N).coeff m) ≠ 0 :=
    (translated_cutoff_stable k A P hP w hw hN hM).trans_ne hlead
  have hqm₀ : (q N).coeff m ≠ 0 := fun hz => hqm (by rw [hz, map_zero])
  have hd : (X : Chart k) ^ s ∣ (q N).coeff m := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    by_contra hz
    exact Nat.find_min hmex hl ⟨N, by omega, hz⟩
  obtain ⟨v, hv⟩ := hd
  have hv₀ : constantCoeff v ≠ 0 := by
    rw [hv] at hqm
    have he := coeff_X_pow_mul v s 0
    simpa [coeff_zero_eq_constantCoeff_apply] using (he.symm.trans_ne (by simpa using hqm))
  have hbelow (j : ℕ) (hj : j < m) : (X : Chart k) ^ (L + 1) ∣ (q N).coeff j := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    by_contra hz
    exact Nat.find_min hex hj ⟨l, N, by dsimp [N]; omega, hz⟩
  let w₀ : Chart k := (trunc n w : Polynomial (Polynomial k))
  let u : Chart k := -mk fun l => coeff (l + n) w
  have htail : w₀ - w = X ^ n * u := by
    have he := eq_shift_mul_X_pow_add_trunc n w
    change w = (mk fun l => coeff (l + n) w) * X ^ n + w₀ at he
    have hx := congrArg Neg.neg he
    simp only [neg_add, u] at hx ⊢
    linear_combination hx
  have hu : constantCoeff u = -(Polynomial.X ^ (n ^ 3)) := by simp [u, w, sparseByCoordinate, hn]
  have ht := first_tail_coefficient k (q N) u v m n s (Polynomial.le_natDegree_of_ne_zero hqm₀)
    hs hv hbelow
  change coeff L ((Polynomial.taylor w (P N)).eval (X ^ n * u)) = _ at ht
  rw [← htail, Polynomial.taylor_eval_sub] at ht
  have hbound := truncated_evaluation_degree k (P N) w₀ hm (Or.inr rfl) hhcap hhC (fun j => by
    simp only [w₀, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hj
    · by_cases h : 0 < j <;> simp [w, sparseByCoordinate, h]
    · simp) (fun j hj => by simp [w₀, coeff_trunc, show ¬ j < n by dsimp [n]; omega])
      (hdeg N)
  change (coeff L ((P N).eval w₀)).natDegree ≤ m * cap ^ 3 + E at hbound
  rw [ht, hu, Polynomial.natDegree_mul hv₀ (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero))),
    Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_pow,
    Polynomial.natDegree_X, mul_one] at hbound
  have hgap : cap ^ 3 + n ≤ n ^ 3 := by dsimp [n]; nlinarith
  have he := Nat.mul_le_mul_left m hgap
  rw [mul_add] at he
  have hEn : E < m * n := by
    have hh : E < n := by dsimp [n, cap]; omega
    exact hh.trans_le (Nat.le_mul_of_pos_left _ hm)
  omega

private theorem sparse_outer_series_separation (f g : Chart k) (a b : Polynomial (Polynomial k))
    (hab : sparseCoordinateMap k f * (b : Chart k) = (a : Chart k) * sparseCoordinateMap k g) :
    ∀ i, coordinateCoefficients k (coeff i f) * (b : Chart k) =
      (a : Chart k) * coordinateCoefficients k (coeff i g) := by
  classical
  let F (f : Chart k) (N : ℕ) := (trunc N f).map (coordinateCoefficients k)
  let A (i : ℕ) := coordinateCoefficients k (coeff i f) * (b : Chart k) -
    (a : Chart k) * coordinateCoefficients k (coeff i g)
  let P (N : ℕ) := F f N * Polynomial.C (b : Chart k) - Polynomial.C (a : Chart k) * F g N
  let D := max (coefficientDegreeBound k a) (coefficientDegreeBound k b)
  have hP (N j : ℕ) : (P N).coeff j = if j < N then A j else 0 := by
    by_cases h : j < N <;> simp [P, A, F, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, coeff_trunc, h]
  have hdeg (N i j : ℕ) : (coeff i ((P N).coeff j)).natDegree ≤ (D + 1) * (i ^ 2 + 1) := by
    rw [hP]
    split_ifs
    · have he : (coeff i (A j)).natDegree ≤ i ^ 2 + D := by
        simpa only [A, mul_comm (a : Chart k), D] using sparse_relation_coefficient_bound k f g a b j i
      exact he.trans (by nlinarith)
    · simp
  have heval (N : ℕ) : (X : Chart k) ^ N ∣ (P N).eval (sparseByCoordinate k 3) := by
    let w := sparseByCoordinate k 3
    have hf := dvd_mul_of_dvd_left (sparse_eval_trunc k f N) (b : Chart k)
    have hg := dvd_mul_of_dvd_right (sparse_eval_trunc k g N) (a : Chart k)
    have he := dvd_sub hg hf
    change X ^ N ∣ (a : Chart k) * (sparseCoordinateMap k g - (F g N).eval w) -
      (sparseCoordinateMap k f - (F f N).eval w) * (b : Chart k) at he
    convert he using 1
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    change (F f N).eval w * (b : Chart k) - (a : Chart k) * (F g N).eval w = _
    linear_combination hab
  intro i
  exact sub_eq_zero.mp (cubic_growth_series k A P hP (D + 1) hdeg heval i)

private theorem sparse_relation_coefficients (f g : Chart k) (a b : Polynomial (Polynomial k))
    (hab : sparseCoordinateMap k f * (b : Chart k) = (a : Chart k) * sparseCoordinateMap k g) :
    ∀ i j, Polynomial.C (Polynomial.C ((coeff i f).coeff j)) * b =
      a * Polynomial.C (Polynomial.C ((coeff i g).coeff j)) := by
  intro i j
  let A : Chart k := a
  let B : Chart k := b
  let M : k →+* Chart k := algebraMap k (Chart k)
  let P : Polynomial (Chart k) := (coeff i f).map M * Polynomial.C B - Polynomial.C A * (coeff i g).map M
  let U : Chart k := X + sparseByCoordinate k 2
  let D := max (coefficientDegreeBound k a) (coefficientDegreeBound k b)
  have heval (r : Polynomial k) : (r.map M).eval U = coordinateCoefficients k r := by
    change (r.map M).eval U = r.eval₂ M U
    rw [Polynomial.eval₂_eq_eval_map]
  have hP : P.eval U = 0 := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, heval]
    exact sub_eq_zero.mpr (sparse_outer_series_separation k f g a b hab i)
  have hU : ∀ n, (coeff n U).natDegree ≤ n ^ 2 := by
    have he : coordinateCoefficients k (Polynomial.X : Polynomial k) = U := by
      simp [coordinateCoefficients, U]
    simpa only [quadraticBound, he] using coordinateCoefficients_degree k (Polynomial.X : Polynomial k)
  have hlead (n : ℕ) (hn : 2 ≤ n) : coeff n U = Polynomial.X ^ (n ^ 2) := by
    simp [U, coeff_X, show n ≠ 1 by omega, sparseByCoordinate, show 0 < n by omega]
  have hconst (c : k) : M c = C (Polynomial.C c) := by
    simp [M, PowerSeries.algebraMap_apply]
  have hPdeg (n r : ℕ) : (coeff n (P.coeff r)).natDegree ≤ D * (n ^ (2 - 1) + 1) := by
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, map_sub]
    rw [hconst, hconst, coeff_C_mul, coeff_mul_C]
    refine (Polynomial.natDegree_sub_le_of_le (m := coefficientDegreeBound k b)
      (n := coefficientDegreeBound k a) ?_ ?_).trans ?_
    · apply Polynomial.natDegree_mul_le.trans
      simpa [B] using coefficient_below_degreeBound k b n
    · apply Polynomial.natDegree_mul_le.trans
      simpa [A] using coefficient_below_degreeBound k a n
    · rw [max_comm]
      exact Nat.le_mul_of_pos_right _ (by omega)
  have hzero := sparse_growth_polynomial_eval k P U (Or.inl rfl) hU hlead hPdeg hP
  have hh : P.coeff j = 0 := by simp [hzero]
  apply Polynomial.coe_injective (R := Polynomial k)
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, ← hconst, ← hconst]
  change M ((coeff i f).coeff j) * B = A * M ((coeff i g).coeff j)
  apply sub_eq_zero.mp
  simpa only [P, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_map] using hh

private theorem sparse_rational_implies_constant (f g : Chart k) (hg : g ≠ 0) :
    IsRational k (sparseCoordinateMap k f) (sparseCoordinateMap k g) → IsConstant k f g := by
  rintro ⟨a, b, hb, hab⟩
  simp only [polynomialInChart_coe] at hab
  have hcoeff := sparse_relation_coefficients k f g a b hab
  have hex : ∃ i j, (coeff i g).coeff j ≠ 0 := by
    by_contra! h
    apply hg
    ext1 i
    apply Polynomial.ext
    intro j
    simpa using h i j
  obtain ⟨i₀, j₀, hg₀⟩ := hex
  let c := (coeff i₀ f).coeff j₀ / (coeff i₀ g).coeff j₀
  let D : k →+* Polynomial (Polynomial k) := Polynomial.C.comp Polynomial.C
  have hD : Function.Injective D := Polynomial.C_injective.comp Polynomial.C_injective
  have ha : a = D c * b := by
    have hq := hcoeff i₀ j₀
    change D ((coeff i₀ f).coeff j₀) * b = a * D ((coeff i₀ g).coeff j₀) at hq
    have hc : D c * D ((coeff i₀ g).coeff j₀) = D ((coeff i₀ f).coeff j₀) := by
      rw [← map_mul, div_mul_cancel₀ _ hg₀]
    apply mul_right_cancel₀ (b := D ((coeff i₀ g).coeff j₀))
    · exact fun he => hg₀ (hD (he.trans (map_zero _).symm))
    · linear_combination -hq - b * hc
  refine ⟨c, ?_⟩
  ext1 i
  apply Polynomial.ext
  intro j
  have he := hcoeff i j
  change D ((coeff i f).coeff j) * b = a * D ((coeff i g).coeff j) at he
  rw [ha] at he
  have hh : D ((coeff i f).coeff j) = D (c * (coeff i g).coeff j) := by
    rw [map_mul]
    apply mul_right_cancel₀ hb
    linear_combination he
  have hh' := hD hh
  simpa [PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply, coeff_C_mul] using hh'

private theorem sparse_classification (f g : Chart k) (hg : g ≠ 0) :
    Compatible k (sparseEquiv k) f g → IsConstant k f g := by
  intro h
  exact sparse_rational_implies_constant k f g hg (sparse_coordinate_rational k hg h)

end OMA.Proof_mo_511466

open OMA.S_mo_511466 OMA.Proof_mo_511466

theorem OMA.solution : type_of% @OMA.S_mo_511466.main := by
  intro k hk
  let φ := sparseEquiv k
  have hx : φ (coordinateX k) = inverseX k + sparseSeries k 2 := sparseMap_x k
  have ht : φ PowerSeries.X = sparseSeries k 3 := sparseMap_t k
  have hcompat (f g : Chart k) (hg : g ≠ 0) :
      Compatible k φ f g ↔ IsConstant k f g :=
    ⟨sparse_classification k f g hg, compatible_of_constant k φ⟩
  have hline : GluesLine k φ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hx, map_add, sparse_const, add_zero]
      simp [inverseX]
    · rw [ht, sparse_const]
    · rw [ht, sparse_first]
  exact ⟨⟨linearEquiv k, linearEquiv_x k, linearEquiv_t k, linear_classification k⟩,
    ⟨φ, hx, ht, hcompat⟩, ⟨φ, hline, hcompat⟩⟩
