import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H1.R1.H2: projection of the merged root proof proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H1.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1.
/-!
# Absolute convergence of the elliptic L-series at 3

A quadratic has at most two roots, so the absolute value of a local trace is at
most the residue-field size q. The inverse Euler polynomial has coefficients
bounded by (2q)^n by the two-term recurrence. At 3 every local weighted total is
therefore at most 1 + 4/q². These corrections are summable over the prime ideals,
and the coefficients of the finite Euler products eventually stabilize.

The residue-field comparison is from Michael Stoll and the EllipticCurves contributors,
https://github.com/MichaelStollBayreuth/EllipticCurves at c4c72f486112, Apache-2.0.
The norm summability and finite convolution arguments are adapted from the existing
Apache-2.0 formalization at https://github.com/lefttosolve2/open-math-agents/pull/134869.
Only the residue-field, norm and convolution arguments are reused; the elementary
local bound and the specialization to s = 3 replace the Hasse-bound argument.
-/

open WeierstrassCurve

namespace OMA.EllipticAtThree

-- The rational points inject into the point at infinity and the roots of
-- the monic quadratic in y for each x. No ellipticity hypothesis is needed.
private theorem trace_bound {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    |((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))| ≤ Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  let p (x : F) := W.toAffine.polynomial.map (Polynomial.evalRingHom x)
  have hp (x : F) : (p x).Monic := W.toAffine.monic_polynomial.map _
  have deg (x : F) : (p x).natDegree = 2 := by
    rw [W.toAffine.monic_polynomial.natDegree_map, W.toAffine.natDegree_polynomial]
  let roots (x : F) := (p x).roots.toFinset
  have mem (x y : F) (h : W.toAffine.Nonsingular x y) : y ∈ roots x := by
    simpa only [roots, Multiset.mem_toFinset, Polynomial.mem_roots (hp x).ne_zero,
      Polynomial.IsRoot, p, Polynomial.map_evalRingHom_eval, WeierstrassCurve.Affine.Equation] using h.1
  let f (a : {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2}) : Σ x : F, ↥(roots x) :=
    ⟨a.val.1, ⟨a.val.2, mem _ _ a.property⟩⟩
  have hf : Function.Injective f := fun a b eq ↦
    Subtype.ext (congrArg (fun z : Σ x : F, ↥(roots x) ↦ (z.1, z.2.val)) eq)
  have hcard (x : F) : (roots x).card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((p x).card_roots'.trans_eq (deg x))
  have he : Nat.card W.toAffine.Point = Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} + 1 := by
    rw [Nat.card_congr W.toAffine.nonsingularPointEquiv]
    exact Finite.card_option
  have hle : Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} ≤ 2 * Nat.card F := by
    simp only [Nat.card_eq_fintype_card]
    calc
      _ ≤ Fintype.card (Σ x : F, ↥(roots x)) := Fintype.card_le_of_injective f hf
      _ = ∑ x : F, (roots x).card := by simp [Fintype.card_sigma]
      _ ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ ↦ hcard x
      _ = _ := by simp [mul_comm]
  rw [abs_le]
  omega

private theorem inv_quadratic_bound (q : ℕ) (hq : 1 ≤ q) (a b : ℤ)
    (ha : |(a : ℝ)| ≤ q) (hb : |(b : ℝ)| ≤ q) (n : ℕ) :
    |(((PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 2) 1).coeff n : ℤ) : ℝ)| ≤ (2 * (q : ℝ)) ^ n := by
  let P : PowerSeries ℤ := 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2
  let G := P.invOfUnit 1
  have hzero : G.coeff 0 = 1 := by simp [G, PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul : G * P = 1 := PowerSeries.invOfUnit_mul _ _ (by simp [P])
  have hm : G - (PowerSeries.C a * G) * PowerSeries.X +
      ((PowerSeries.C b * G) * PowerSeries.X) * PowerSeries.X = 1 := by
    convert hmul using 1
    dsimp [P]
    ring
  have hone : G.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hm
    simp only [map_add, map_sub, PowerSeries.coeff_succ_mul_X (n := 0),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X, hzero, mul_one, add_zero,
      PowerSeries.coeff_one, one_ne_zero, if_false] at h
    exact sub_eq_zero.mp h
  have hrec (k : ℕ) : G.coeff (k + 2) = a * G.coeff (k + 1) - b * G.coeff k := by
    have h := congrArg (PowerSeries.coeff ((k + 1) + 1)) hm
    simp only [map_add, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, Nat.add_one_ne_zero, if_false] at h
    change G.coeff (k + 2) - a * G.coeff (k + 1) + b * G.coeff k = 0 at h
    linarith only [h]
  change |((G.coeff n : ℤ) : ℝ)| ≤ _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [hzero]
    · rw [hone, pow_one]; linarith
    · rw [hrec, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      apply (show |(a : ℝ) * ↑(G.coeff (n + 1)) - (b : ℝ) * ↑(G.coeff n)| ≤
        |(a : ℝ) * ↑(G.coeff (n + 1))| + |(b : ℝ) * ↑(G.coeff n)| by
          simpa using abs_sub_le ((a : ℝ) * ↑(G.coeff (n + 1))) 0 ((b : ℝ) * ↑(G.coeff n))).trans
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (q : ℝ) * (2 * (q : ℝ)) ^ (n + 1) + (q : ℝ) * (2 * (q : ℝ)) ^ n :=
          add_le_add (mul_le_mul ha (ih _ (by omega)) (abs_nonneg _) (by positivity))
            (mul_le_mul hb (ih _ (by omega)) (abs_nonneg _) (by positivity))
        _ = ((q : ℝ) * (2 * q) + q) * (2 * (q : ℝ)) ^ n := by rw [pow_succ]; ring
        _ ≤ (2 * (q : ℝ)) ^ 2 * (2 * (q : ℝ)) ^ n := by
          gcongr
          nlinarith [mul_nonneg (sub_nonneg.mpr hq') (show (0 : ℝ) ≤ q by positivity)]
        _ = _ := by rw [← pow_add, add_comm]

private theorem local_coefficient_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (n : ℕ) :
    |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ n := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := Nat.card_pos
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  suffices h : ∃ a b : ℤ, |(a : ℝ)| ≤ q ∧ |(b : ℝ)| ≤ q ∧
      W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X +
        Polynomial.C b * Polynomial.X ^ 2 by
    obtain ⟨a, b, ha, hb, h⟩ := h
    rw [localPowerSeries, h]
    push_cast
    exact inv_quadratic_bound q hq a b ha hb n
  unfold localPolynomial
  split_ifs
  · exact ⟨q + 1 - Nat.card ((W.minimal R).reduction R).toAffine.Point, q,
      by exact_mod_cast trace_bound ((W.minimal R).reduction R), by simp, rfl⟩
  · exact ⟨1, 0, by simpa using hq', by simp, by simp⟩
  · exact ⟨-1, 0, by simpa using hq', by simp, by simp [sub_eq_add_neg]⟩
  · exact ⟨0, 0, by simp, by simp, by simp⟩

end OMA.EllipticAtThree

section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end
/- ===== end EllipticCurves/Mathlib ===== -/

/- ===== begin BSD/IdealNorms.lean (local library) ===== -/
section

/- # Prime norms and absolute convergence of norm weights -/

namespace BSDResearch

open Filter NumberField IsDedekindDomain
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The cardinality in Mathlib's local Euler factors is the absolute ideal norm. -/
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩

/-- The Dedekind zeta residue implies convergence of the defining ideal series
at every real exponent greater than one. -/
theorem ideal_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A t := hxS.of_re_le_re hxt.le
  have hnorm := (summable_norm_iff.mpr htS)
  let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ) ^ t)⁻¹
  apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
    (fun I ↦ by dsimp [F]; positivity)
    (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  constructor
  · intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
    exact (hasSum_fintype _).summable
  · apply hnorm.congr
    intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
    rw [LSeries.norm_term_eq]
    have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
      congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
    simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
    · simp [h, A, div_eq_mul_inv]

theorem prime_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) :=
  (ideal_norm_summable (K := K) t ht).comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

end BSDResearch

end
/- ===== end BSD/IdealNorms.lean ===== -/

section

/- # Finite Dirichlet convolution estimates -/

namespace BSDResearch

open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology

private noncomputable def weight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

private theorem weight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight t f n := by
  unfold weight
  positivity

private def boundedSums (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight t f n ≤ B

private theorem boundedSums_one (t : ℝ) : boundedSums t 1 1 := by
  intro S
  have he (n : ℕ) : weight t 1 n = if n = 1 then 1 else 0 := by
    by_cases h : n = 1 <;> simp [weight, h]
  simp_rw [he]
  simp
  split <;> norm_num

private theorem boundedSums_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : boundedSums t f B) (hg : boundedSums t g D) : boundedSums t (f*g) (B*D) := by
  classical
  intro S
  let H (p : ℕ × ℕ) := weight t f p.1 * weight t g p.2
  have h0 (p) : 0 ≤ H p := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hterm (n : ℕ) : weight t (f*g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    unfold weight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ)^t :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]
        unfold H weight
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ h0 p
    _ = (∑ i ∈ pairs.image Prod.fst, weight t f i) * ∑ j ∈ pairs.image Prod.snd, weight t g j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ weight_nonneg ..)
      (by simpa using hf ∅)

private theorem boundedSums_local (G : PowerSeries ℤ) (t : ℝ) (q : ℕ) (hq₂ : 1 < q)
    (A : ℝ) (hA : 0 ≤ A) (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ A^m)
    (hr : A / (q : ℝ)^t < 1) :
    boundedSums t (ofPowerSeries q G) (1 - A / (q : ℝ)^t)⁻¹ := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := A / (q : ℝ)^t
  have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr
  have hcoeff (m : ℕ) : w (q ^ m) ≤ r ^ m := by
    simp only [w, weight, ofPowerSeries_apply_pow hq₂, Nat.cast_pow, r, div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ) t, Real.rpow_mul_natCast (by positivity)]
    exact div_le_div_of_nonneg_right (hG m) (by positivity)
  have hoff (n : ℕ) (hn : n ∉ Set.range (q ^ ·)) : w n = 0 := by
    simp [w, weight, ofPowerSeries_apply hq₂, Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq₂
  have hsub : Function.support w ⊆ Set.range (q ^ ·) := fun n hn ↦ by
    by_contra he
    exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q ^ ·)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ weight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc
    _ ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ weight_nonneg ..)
    _ = ∑' m : ℕ, w (q ^ m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
    _ = _ := hgeom.tsum_eq

variable {K : Type*} [Field K] [NumberField K]

private theorem summable_of_boundedSums (f : ArithmeticFunction ℤ) (s : ℂ) (B : ℝ)
    (hf : boundedSums s.re f B) : LSeriesSummable ((↑) ∘ f) s := by
  have hw := summable_of_sum_le (weight_nonneg s.re f) hf
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply hw.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

private theorem euler_bound_of_stable {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (f : ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hs : ∀ n, ∀ᶠ T : Finset ι in atTop, (∏ v ∈ T, F v) n = f n)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, boundedSums t (F v) (1 + b v)) :
    boundedSums t f (Real.exp (∑' v, b v)) := by
  classical
  have hprod (T : Finset ι) : boundedSums t (∏ v ∈ T, F v) (∏ v ∈ T, (1+b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using boundedSums_one t
    | insert v T hv h => simpa [prod_insert hv] using boundedSums_mul (hbound v) h
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hs n).exists
  calc
    _ = ∑ n ∈ S, weight t (∏ v ∈ T, F v) n :=
      sum_congr rfl fun n hn ↦ by simp only [weight, hT n hn]
    _ ≤ _ := hprod T S
    _ ≤ _ := Real.prod_one_add_le_exp_sum T hb
    _ ≤ _ := Real.exp_le_exp.mpr (hsu.sum_le_tsum T (fun v _ ↦ hb v))


-- At s = 3 the local comparison ratio is 2 q^(-2), where q is the
-- size of the residue field. Since q ≥ 2, the geometric total is ≤ 1 + 4 q^(-2).
private theorem weighted_euler_at_three {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq₂ : ∀ v, 1 < q v) (G : ι → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (q v : ℝ)) ^ m)
    (hprimes : Summable (fun v ↦ ((q v : ℝ) ^ (2 : ℕ))⁻¹)) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v ↦ ofPowerSeries (q v) (G v))) 3 := by
  classical
  let F (v : ι) := ofPowerSeries (q v) (G v)
  let u (v : ι) : ℝ := ((q v : ℝ)^2)⁻¹
  have hnonneg (v : ι) : 0 ≤ u v := by dsimp [u]; positivity
  have hbound (v : ι) : boundedSums 3 (F v) (1 + 4 * u v) := by
    have hq : (2 : ℝ) ≤ q v := by exact_mod_cast (hq₂ v : 2 ≤ q v)
    have hp : 0 < (q v : ℝ) := by linarith
    have hu : u v ≤ 1/4 := by
      unfold u
      rw [← one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (q v : ℝ) ^ 2 := by gcongr
    have hr : 2 * (q v : ℝ) / (q v : ℝ) ^ (3 : ℝ) = 2 * u v := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp [u]
      field_simp
    have ht : 2 * (q v : ℝ) / (q v : ℝ) ^ (3 : ℝ) < 1 := by rw [hr]; linarith
    have hl := boundedSums_local (G v) 3 (q v) (hq₂ v) (2 * (q v : ℝ))
      (by positivity) (hG v) ht
    intro S
    apply (hl S).trans
    rw [hr, ← one_div, div_le_iff₀ (show 0 < 1 - 2 * u v by linarith)]
    nlinarith [mul_nonneg (hnonneg v) (show 0 ≤ 1 - 4 * u v by linarith)]
  have hb : ∀ v, 0 ≤ 4 * u v := fun v ↦ mul_nonneg (by norm_num) (hnonneg v)
  have hsu : Summable (fun v ↦ 4 * u v) := hprimes.mul_left 4
  apply summable_of_boundedSums (eulerProduct F) 3 (Real.exp (∑' v, 4 * u v))
  have hthree : (3 : ℂ).re = 3 := by norm_num
  rw [hthree]
  exact euler_bound_of_stable F (eulerProduct F) 3 _
    (tendsTo_eulerProduct_ofPowerSeries q G h₀) hb hsu hbound

private theorem elliptic_at_three {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : LSeriesSummable ((↑) ∘ W.LFunction) 3 := by
  let q (v : HeightOneSpectrum (𝓞 K)) := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  let G (v : HeightOneSpectrum (𝓞 K)) :=
    (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let _ : Northcott q := local_card_northcott
  have hf (v : HeightOneSpectrum (𝓞 K)) : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  have hq (v : HeightOneSpectrum (𝓞 K)) : 1 < q v := by
    have := hf v
    exact Finite.one_lt_card
  have hprimes : Summable (fun v ↦ ((q v : ℝ) ^ (2 : ℕ))⁻¹) := by
    simpa only [q, local_card_eq_norm, Real.rpow_two] using
      (prime_norm_summable (K := K) 2 (by norm_num))
  apply weighted_euler_at_three q hq G (fun v ↦ by simp [G, localPowerSeries]) _ hprimes
  intro v m
  have := hf v
  exact OMA.EllipticAtThree.local_coefficient_bound _ m

end BSDResearch

end

theorem OMA.rootSolution_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1 : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H1 := by
  intro K _ _ _ E _ _ _
  exact BSDResearch.elliptic_at_three E

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1.H2 :=
  fun K _ _ _ E _ _ _ h1 h2 => OMA.rootSolution_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1 K E h1 h2
