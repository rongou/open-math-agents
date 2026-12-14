import OMAReductions.R_oeis_a366417_R1

-- Step oeis-a366417.R1.H1: projection of the merged root proof proofs/oeis-a366417.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_oeis_a366417.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a366417.lean (author @Ogannesson)
-- Problem: A366417: a(n) = A006571(A005117(n)).
-- Upstream: formal-conjectures statements/oeis-a366417.lean:0 (declaration OMA.S_oeis_a366417.main)
-- Credit: @Ogannesson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# The squarefree coefficients of the conductor-eleven eta product

For squarefree `m` the coefficient `c(m)` of `q^m` in `q ∏ (1 - q^k)² (1 - q^(11k))²` equals
`A366450(m) = ∏_{p ∣ m} (p - N_p)`, where `N_p` counts the affine points of
`y² + y = x³ - x²` modulo `p`.

* Part 1 (prime case, `prime_trace`): `c(p) = p - N_p` for every prime `p`. This part is the
  merged proof of oeis-a002070 (lefttosolve2/open-math-agents#113852), reproduced
  here without its statement-specific gcd-sum wrapper: Hasse invariant modulo `p`, the
  rational 5-torsion point modulo 5, two identities of modular functions on `Γ₀(11)` and a
  Cauchy estimate for the eta product.
* Part 2 (new, `hecke_relation`): the eta product is an eigenform of the Hecke operator `T_p`
  for every prime `p ≠ 11`. The sum of the eta product over the `p + 1` sublattices of index
  `p` is written as a sum over the vectors of `𝔽_p²`, which makes its invariance under
  `Γ₀(11)` and under the Fricke involution a reindexing by a linear bijection; the quotient
  by the eta product is then a holomorphic modular function vanishing at the cusp, hence zero
  (`cusp_identity` of Part 1). Comparing Fourier coefficients gives
  `c(pn) + p c(n/p) = c(p) c(n)`, so `c` is multiplicative on squarefree numbers
  (`c(11) = 1` is checked directly).
* Part 3 (new, `boxSum_squarefree`): the Chinese remainder theorem factors the weighted
  count defining A366450 over the primes dividing a squarefree `m` (the argument described
  in a note on this problem), giving `A366450(m) = ∏_{p ∣ m} (p - N_p)`.
-/

namespace OMA.A366417
open Polynomial

/-- Coefficient of `x^p` in `x ∏_{k ≥ 1} (1 - x^k)²(1 - x^(11k))²` (truncated product). -/
noncomputable def coeffAt (p : ℕ) : ℤ :=
  (X * ∏ k ∈ Finset.range p, ((1 - X ^ (k + 1)) ^ 2 * (1 - X ^ (11 * (k + 1))) ^ 2 : ℤ[X])).coeff p

/-- Multiplication by a single factor 1 - X^k on coefficient sequences. -/
def multiplyFactor (k : ℕ) (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  a d - if k ≤ d then a (d - k) else 0

theorem coeff_multiplyFactor (P : ℤ[X]) (k : ℕ) :
    (P * (1 - X ^ k)).coeff = multiplyFactor k P.coeff := by
  funext d
  simp [mul_sub, coeff_mul_X_pow', multiplyFactor]

/-- Coefficient sequence after the first n pairs of squared factors. -/
def etaCoefficients : ℕ → ℕ → ℤ
  | 0 => fun d => if d = 1 then 1 else 0
  | n + 1 =>
    let k := n + 1
    multiplyFactor (11 * k) (multiplyFactor (11 * k)
      (multiplyFactor k (multiplyFactor k (etaCoefficients n))))

theorem etaCoefficients_correct (n : ℕ) :
    ((X : ℤ[X]) * ∏ k ∈ Finset.range n,
      ((1 - X ^ (k + 1)) ^ 2 * (1 - X ^ (11 * (k + 1))) ^ 2)).coeff =
      etaCoefficients n := by
  induction n with
  | zero =>
    funext d
    simp [etaCoefficients, coeff_X, eq_comm]
  | succ n ih =>
    simp only [Finset.prod_range_succ, pow_two, ← mul_assoc] at ih ⊢
    simp only [coeff_multiplyFactor, ih, etaCoefficients]

theorem coeffAt_eleven : coeffAt 11 = 1 := by
  change ((X : ℤ[X]) * _).coeff 11 = 1
  rw [etaCoefficients_correct]
  decide

open scoped PowerSeries.WithPiTopology Topology
open Filter

/-- The degree-d coefficient stabilizes after the first d pairs of factors. -/
theorem etaCoefficients_stable (d n : ℕ) (h : d ≤ n) :
    etaCoefficients n d = etaCoefficients d d := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hsmall : ¬ n + 1 ≤ d := by omega
    have hlarge : ¬ 11 * (n + 1) ≤ d := by omega
    simpa [etaCoefficients, multiplyFactor, hsmall, hlarge] using ih

noncomputable def etaFactor (k : ℕ) : PowerSeries ℤ :=
  (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2

noncomputable def etaSeries : PowerSeries ℤ :=
  PowerSeries.X * ∏' k : ℕ, etaFactor k

theorem etaFactor_multipliable : Multipliable etaFactor := by
  have h₁ := PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ
  have h₁₁ : Multipliable (fun i : ℕ => (1 : PowerSeries ℤ) - PowerSeries.X ^ (11 * (i+1))) := by
    simp_rw [sub_eq_add_neg]
    apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with i hi
    rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
    exact_mod_cast (show n < 11 * (i+1) by omega)
  exact (h₁.pow 2).mul (h₁₁.pow 2)

theorem coeff_partial_eta (n d : ℕ) :
    PowerSeries.coeff d (PowerSeries.X * ∏ k ∈ Finset.range n, etaFactor k) =
      etaCoefficients n d := by
  let P (k : ℕ) : ℤ[X] := (1 - X^(k+1))^2 * (1 - X^(11*(k+1)))^2
  let ι : ℤ[X] →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  have hX : ι X = PowerSeries.X := Polynomial.coe_X
  have hP (k : ℕ) : ι (P k) = etaFactor k := by simp [ι, P, etaFactor]
  have h := congrFun (etaCoefficients_correct n) d
  change (X * ∏ k ∈ Finset.range n, P k).coeff d = _ at h
  rw [← Polynomial.coeff_coe] at h
  change PowerSeries.coeff d (ι (X * ∏ k ∈ Finset.range n, P k)) = _ at h
  simpa only [map_mul, map_prod, hX, hP] using h

/-- The coefficient in the statement equals the coefficient of the infinite eta product. -/
theorem etaSeries_coeff (p : ℕ) : PowerSeries.coeff p etaSeries = coeffAt p := by
  let a (n : ℕ) := PowerSeries.coeff p (PowerSeries.X * ∏ k ∈ Finset.range n, etaFactor k)
  have ha : Tendsto a atTop (𝓝 (PowerSeries.coeff p etaSeries)) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℤ p).tendsto _).comp
      (tendsto_const_nhds.mul etaFactor_multipliable.tendsto_prod_tprod_nat)
  apply tendsto_nhds_unique ha
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop p] with n hn
  change coeffAt p = PowerSeries.coeff p _
  rw [coeff_partial_eta, etaCoefficients_stable p n hn]
  exact congrFun (etaCoefficients_correct p) p

/-- Affine point count on the reduction of y² + y = x³ - x². -/
def affineCount (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun z : ZMod p × ZMod p => z.2^2 + z.2 = z.1^3 - z.1^2)).card

theorem affineCount_eleven : affineCount 11 = 10 := by decide

/-- It suffices to establish the trace identity over the finite field at good primes. -/
theorem of_good_prime_trace (htrace : ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 11 →
      PowerSeries.coeff p etaSeries = (p : ℤ) - (affineCount p : ℤ)) :
    ∀ (p : ℕ) [NeZero p], p.Prime → coeffAt p = (p : ℤ) - (affineCount p : ℤ) := by
  intro p _ hp
  by_cases h : p = 11
  · subst p
    rw [coeffAt_eleven, affineCount_eleven]
    norm_num
  · rw [← etaSeries_coeff p, htrace p hp h]

end OMA.A366417

namespace OMA.A366417
open PowerSeries
section Pullback
variable {p : ℕ} [Fact p.Prime]

/-- In characteristic p, extracting degree p−1 of a differential is invariant
under a change of parameter with linear coefficient one. -/
theorem coeff_pullback_monomial (u : PowerSeries (ZMod p)) (h₀ : constantCoeff u = 0)
    (h₁ : coeff 1 u = 1) (n : ℕ) :
    coeff (p-1) (u^n * (PowerSeries.derivative (ZMod p)) u) = if n = p-1 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr h₀
  have hv₀ : constantCoeff v = 1 := by simpa [hv, coeff_one_mul] using h₁
  have hD : constantCoeff ((PowerSeries.derivative (ZMod p)) u) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using h₁
  rcases lt_trichotomy n (p-1) with h | rfl | h
  · rw [if_neg (ne_of_lt h)]
    have hnat : p-1+1 = p := by omega
    have hzero : coeff (p-1) ((PowerSeries.derivative (ZMod p)) (u^(n+1))) = 0 := by
      rw [coeff_derivative, ← Nat.cast_add_one, hnat]
      simp
    have hne : ((n+1 : ℕ) : (ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
      ← map_natCast (C (R := (ZMod p))) (n+1), coeff_C_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hne
  · rw [if_pos rfl, hv, mul_pow, mul_assoc, coeff_X_pow_mul']
    simp [coeff_zero_eq_constantCoeff_apply, hv₀, ← hv, hD]
  · rw [if_neg h.ne', hv, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_pullback_polynomial (u : PowerSeries (ZMod p)) (h₀ : constantCoeff u = 0)
    (h₁ : coeff 1 u = 1) (P : Polynomial (ZMod p)) :
    coeff (p-1) (P.eval₂ C u * (PowerSeries.derivative (ZMod p)) u) = P.coeff (p-1) := by
  classical
  let m := P.natDegree + p + 1
  have hm : P.natDegree < m := by dsimp [m]; omega
  rw [Polynomial.eval₂_eq_sum_range' _ hm, Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, coeff_C_mul, coeff_pullback_monomial u h₀ h₁]
  simp [show p-1 < m by dsimp [m]; omega]

/-- If v² is the defining polynomial of the curve at u and F v = u',
then the coefficient of F at p−1 equals its Hasse invariant. -/
theorem coeff_of_parametrized_differential (h₂ : p ≠ 2) (P : Polynomial (ZMod p))
    (u v F : PowerSeries (ZMod p)) (h₀ : constantCoeff u = 0) (h₁ : coeff 1 u = 1)
    (hv : constantCoeff v = 1) (hcurve : v^2 = P.eval₂ C u) (hdiff : F*v = (PowerSeries.derivative (ZMod p)) u) :
    coeff (p-1) F = (P^(p/2)).coeff (p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two h₂
  have hd : 2*(p/2)+1 = p := by omega
  obtain ⟨w, hw⟩ := X_dvd_iff.mpr (show constantCoeff (v-1) = 0 by simp [hv])
  have hvw : v = X*w+1 := by rw [← hw]; ring
  let : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom C_injective p
  have hcong : coeff (p-1) (F*v^p) = coeff (p-1) F := by
    rw [hvw, add_pow_char, mul_pow, one_pow, mul_add, mul_one, map_add,
        mul_left_comm F (X^p) (w^p), coeff_X_pow_mul', if_neg (by omega), zero_add]
  rw [← hcong, ← coeff_pullback_polynomial u h₀ h₁, Polynomial.eval₂_pow, ← hcurve,
      ← pow_mul, ← hdiff, ← mul_assoc]
  congr 1
  calc
    F*v^p = F*(v^(2*(p/2))*v) := by rw [← pow_succ, hd]
    _ = v^(2*(p/2))*F*v := by ring
end Pullback
end OMA.A366417

namespace OMA.A366417
open Polynomial

section OddPrimes

variable {p : ℕ} [Fact p.Prime]

def cubicValue (x : ZMod p) : ZMod p := 4 * (x^3 - x^2) + 1

theorem fiber_card (hp₂ : p ≠ 2) (x : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y^2 + y = x^3 - x^2)).card : ℤ) =
      quadraticChar (ZMod p) (cubicValue x) + 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp₂
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  rw [← quadraticChar_card_sqrts hchar, Set.toFinset_ofPred]
  congr 1
  refine Finset.card_bij' (fun y _ => 2*y+1) (fun z _ => (z-1)/2) ?_ ?_ ?_ ?_
  · intro y hy
    have e := Finset.mem_filter.mp hy |>.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [cubicValue] at *
    linear_combination 4*e
  · intro z hz
    have e := Finset.mem_filter.mp hz |>.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [cubicValue] at *
    field_simp
    linear_combination e
  · intro y hy
    field_simp
    ring
  · intro z hz
    field_simp
    ring

theorem trace_eq_character_sum (h₂ : p ≠ 2) :
    (p : ℤ) - affineCount p = -∑ x : ZMod p, quadraticChar (ZMod p) (cubicValue x) := by
  have hcount : affineCount p = ∑ x : ZMod p,
      (Finset.univ.filter (fun y : ZMod p => y^2 + y = x^3 - x^2)).card := by
    simp only [affineCount, Finset.card_filter, Fintype.sum_prod_type]
  rw [hcount, Nat.cast_sum]
  simp_rw [fiber_card h₂]
  simp [Finset.sum_add_distrib, ZMod.card]
  
/-- For this degree range only the (p-1)-st power has a nonzero field sum. -/
theorem power_sum_below_twice (i : ℕ) (hi : i < 2*(p-1)) :
    (∑ x : ZMod p, x^i) = if i = p-1 then -1 else 0 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  by_cases h0 : i = 0
  · subst i
    simp [show 0 ≠ p-1 by omega, ZMod.card]
  let incl : (ZMod p)ˣ ↪ ZMod p := ⟨(↑), Units.val_injective⟩
  have hmap : Finset.univ.map incl = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, incl] using! isUnit_iff_ne_zero
  have hd : (p-1) ∣ i ↔ i = p-1 := by
    constructor
    · rintro ⟨k, hk⟩
      have hk' : k < 2 := by
        by_contra! hn
        have := Nat.mul_le_mul_left (p-1) hn
        omega
      have hkn : k ≠ 0 := by rintro rfl; simp_all
      have hk1 : k = 1 := by omega
      simpa [hk1] using hk
    · rintro rfl
      exact dvd_refl _
  calc
    (∑ x : ZMod p, x^i) = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x^i := by
      rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
        zero_pow h0, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p)^i) := by simp [← hmap, incl]
    _ = _ := by simpa [ZMod.card, hd] using FiniteField.sum_pow_units (ZMod p) i

theorem sum_eval_low_degree (P : (ZMod p)[X]) (hd : P.natDegree < 2*(p-1)) :
    (∑ x : ZMod p, P.eval x) = -P.coeff (p-1) := by
  simp_rw [Polynomial.eval_eq_sum_range' hd]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hp := (Fact.out : Nat.Prime p).two_le
  rw [Finset.sum_eq_single (p-1)]
  · rw [power_sum_below_twice (p-1) (by omega)]
    simp
  · intro i hi hne
    rw [power_sum_below_twice i (Finset.mem_range.mp hi), if_neg hne, mul_zero]
  · simp [show p-1 < 2*(p-1) by omega]

noncomputable def cubicPolynomial (p : ℕ) : (ZMod p)[X] := 4*(X^3-X^2)+1

/-- The coefficient of X^(p-1) of the half-power computes the trace modulo p. -/
theorem trace_mod_prime (h₂ : p ≠ 2) :
    (((p : ℤ) - affineCount p : ℤ) : ZMod p) =
      ((cubicPolynomial p)^(p/2)).coeff (p-1) := by
  rw [trace_eq_character_sum h₂, Int.cast_neg, Int.cast_sum]
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using h₂
  have hdeg : (cubicPolynomial p).natDegree ≤ 3 := by
    unfold cubicPolynomial
    compute_degree
  have hbound : ((cubicPolynomial p)^(p/2)).natDegree < 2*(p-1) := by
    have hp := (Fact.out : Nat.Prime p).two_le
    calc
      _ ≤ (cubicPolynomial p).natDegree * (p/2) := by simpa only [Nat.mul_comm] using Polynomial.natDegree_pow_le (p := cubicPolynomial p) (n := p/2)
      _ ≤ 3*(p/2) := Nat.mul_le_mul_right _ hdeg
      _ < _ := by
        obtain ⟨j, hj⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two h₂
        omega
  have heval (x : ZMod p) : ((cubicPolynomial p)^(p/2)).eval x = cubicValue x ^ (p/2) := by
    simp [cubicPolynomial, cubicValue]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card, ← heval]
  rw [sum_eval_low_degree _ hbound, neg_neg]

end OddPrimes


section FiveTorsion
open WeierstrassCurve

abbrev conductorEleven (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0,-1,1,0,0⟩

theorem discriminant_curve (F : Type*) [Field F] : (conductorEleven F).Δ = -11 := by
  norm_num [conductorEleven, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

variable {F : Type*} [Field F]

def originPoint : (conductorEleven F).Point := .some 0 0 (by
  simp [Affine.nonsingular_iff', conductorEleven])

def doubleOriginPoint : (conductorEleven F).Point := .some 1 (-1) (by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  norm_num [conductorEleven])

variable [DecidableEq F]

theorem twice_origin : originPoint (F := F) + originPoint = doubleOriginPoint := by
  unfold originPoint doubleOriginPoint
  rw [Affine.Point.add_self_of_Y_ne (W := conductorEleven F) (x₁ := 0) (y₁ := 0) (by simp [Affine.negY])]
  simp [Affine.slope, Affine.negY, Affine.addY, Affine.negAddY, Affine.addX, conductorEleven]

theorem thrice_origin : originPoint (F := F) + doubleOriginPoint = -doubleOriginPoint := by
  unfold originPoint doubleOriginPoint
  rw [Affine.Point.add_of_X_ne (W := conductorEleven F) (y₁ := 0) (y₂ := -1) zero_ne_one, Affine.Point.neg_some]
  simp [Affine.slope, Affine.negY, Affine.addY, Affine.negAddY, Affine.addX, conductorEleven]

theorem order_origin : addOrderOf (originPoint (F := F)) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply addOrderOf_eq_prime
  · have h₂ : 2 • originPoint (F := F) = doubleOriginPoint := by rw [two_nsmul, twice_origin]
    calc
      5 • originPoint (F := F) = (1+2+2 : ℕ) • originPoint := rfl
      _ = (originPoint + doubleOriginPoint) + doubleOriginPoint := by simp only [add_nsmul, one_nsmul, h₂]
      _ = 0 := by rw [thrice_origin, neg_add_cancel]
  · exact Affine.Point.some_ne_zero _

theorem five_dvd_affineCount_succ (p : ℕ) [Fact p.Prime] (h₁₁ : p ≠ 11) :
    5 ∣ affineCount p + 1 := by
  classical
  let W := conductorEleven (ZMod p)
  have hd : W.Δ ≠ 0 := by
    rw [discriminant_curve, neg_ne_zero]
    change ((11 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h₁₁ ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h)
  have he (z : ZMod p × ZMod p) : W.Nonsingular z.1 z.2 ↔ z.2^2+z.2=z.1^3-z.1^2 := by
    rw [← W.equation_iff_nonsingular_of_Δ_ne_zero hd, Affine.equation_iff]
    simp [W, sub_eq_add_neg]
  let e := W.nonsingularPointEquiv.trans (Equiv.subtypeEquivRight he).optionCongr
  have card : Nat.card W.Point = affineCount p + 1 := by
    rw [Nat.card_congr e]
    change Nat.card (Option {z : ZMod p × ZMod p // z.2^2+z.2=z.1^3-z.1^2}) = _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, affineCount]
  rw [← card, ← order_origin (F := ZMod p)]
  exact addOrderOf_dvd_natCard _
end FiveTorsion


section TraceRecovery
variable {p : ℕ} [Fact p.Prime]

theorem abs_trace_le (h₂ : p ≠ 2) : |(p : ℤ) - affineCount p| ≤ p := by
  rw [trace_eq_character_sum h₂, abs_neg]
  calc
    _ ≤ ∑ x : ZMod p, |quadraticChar (ZMod p) (cubicValue x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ZMod p, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : cubicValue x = 0
      · simp [h]
      · rcases quadraticChar_dichotomy h with h | h <;> simp [h]
    _ = _ := by simp [ZMod.card]

/-- The trace is determined over the integers by a short interval and its residues at p and 5. -/
theorem eq_trace_of_congruences (h₂ : p ≠ 2) (h₅ : p ≠ 5) (h₁₁ : p ≠ 11) (c : ℤ)
    (hc : |c| < 4*(p : ℤ))
    (hc₅ : (5 : ℤ) ∣ (p : ℤ)+1-c)
    (hcp : (c : ZMod p) = ((cubicPolynomial p)^(p/2)).coeff (p-1)) :
    c = (p : ℤ) - affineCount p := by
  let t : ℤ := (p : ℤ) - affineCount p
  change c = t
  have htp : (p : ℤ) ∣ c-t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hcp.trans (trace_mod_prime h₂).symm
  have ht₅ : (5 : ℤ) ∣ c-t := by
    have hcard : (5 : ℤ) ∣ (affineCount p : ℤ)+1 := by
      exact_mod_cast five_dvd_affineCount_succ p h₁₁
    convert! dvd_sub hcard hc₅ using 1
    dsimp [t]
    ring
  have hcop : IsCoprime (p : ℤ) 5 :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Fact.out (by decide)).mpr h₅)
  have hmul : (p : ℤ)*5 ∣ c-t := hcop.mul_dvd htp ht₅
  by_contra hn
  have hlow := Int.le_abs_of_dvd (sub_ne_zero.mpr hn) hmul
  have ht : |t| ≤ p := abs_trace_le h₂
  have htri := abs_sub (c) t
  omega
end TraceRecovery

theorem coeffAt_two : coeffAt 2 = -2 := by
  change ((X : ℤ[X]) * _).coeff 2 = -2
  rw [etaCoefficients_correct]
  decide

theorem coeffAt_five : coeffAt 5 = 1 := by
  change ((X : ℤ[X]) * _).coeff 5 = 1
  rw [etaCoefficients_correct]
  decide

theorem affineCount_two : affineCount 2 = 4 := by decide
theorem affineCount_five : affineCount 5 = 4 := by decide

/-- Three statements about the eta product suffice for the original all-prime equality. -/
theorem of_eta_congruences
    (hbound : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → p ≠ 11 → |coeffAt p| < 4*(p : ℤ))
    (hfive : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → p ≠ 11 → (5 : ℤ) ∣ (p : ℤ)+1-coeffAt p)
    (hhasse : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → p ≠ 11 →
      (coeffAt p : ZMod p) = ((cubicPolynomial p)^(p/2)).coeff (p-1)) :
    ∀ (p : ℕ) [NeZero p], p.Prime → coeffAt p = (p : ℤ) - (affineCount p : ℤ) := by
  apply of_good_prime_trace
  intro p _ hp h₁₁
  rw [etaSeries_coeff]
  by_cases h₂ : p = 2
  · subst p
    rw [coeffAt_two, affineCount_two]
    norm_num
  by_cases h₅ : p = 5
  · subst p
    rw [coeffAt_five, affineCount_five]
    norm_num
  let : Fact p.Prime := ⟨hp⟩
  exact eq_trace_of_congruences h₂ h₅ h₁₁ _ (hbound p h₂ h₅ h₁₁)
    (hfive p h₂ h₅ h₁₁) (hhasse p h₂ h₅ h₁₁)

/-- A single integral parametrization proves the eta congruence at every odd prime. -/
theorem eta_mod_p_of_parametrization {u v F : PowerSeries ℤ}
    (hF : etaSeries = PowerSeries.X * F)
    (h₀ : PowerSeries.constantCoeff u = 0) (h₁ : PowerSeries.coeff 1 u = 1)
    (hv : PowerSeries.constantCoeff v = 1)
    (hcurve : v^2 = 4*(u^3-u^2)+1) (hdiff : F*v = PowerSeries.derivative ℤ u)
    (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2) :
    (coeffAt p : ZMod p) = ((cubicPolynomial p)^(p/2)).coeff (p-1) := by
  let ρ : ℤ →+* ZMod p := Int.castRingHom _
  let φ := PowerSeries.map ρ
  have hconstant (a : PowerSeries ℤ) :
      PowerSeries.constantCoeff (φ a) = ρ (PowerSeries.constantCoeff a) := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, φ, PowerSeries.coeff_map]
  have deriv_map : φ (PowerSeries.derivative ℤ u) = PowerSeries.derivative (ZMod p) (φ u) := by
    ext n
    simp [φ, PowerSeries.coeff_map, PowerSeries.coeff_derivative]
  have hp := (Fact.out : p.Prime).two_le
  have hc : coeffAt p = PowerSeries.coeff (p-1) F := by
    rw [← etaSeries_coeff, hF]
    simpa [PowerSeries.coeff_X_pow_mul', show 1 ≤ p by omega] using
      (PowerSeries.coeff_X_pow_mul' F 1 p)
  rw [hc]
  change ρ (PowerSeries.coeff (p-1) F) = _
  rw [← PowerSeries.coeff_map]
  apply coeff_of_parametrized_differential h₂ (cubicPolynomial p) (φ u) (φ v)
  · simp [hconstant, h₀]
  · simp [φ, PowerSeries.coeff_map, h₁]
  · simp [hconstant, hv]
  · simpa [cubicPolynomial, show φ 4 = 4 from map_natCast φ 4] using congrArg φ hcurve
  · simpa [deriv_map] using congrArg φ hdiff

end OMA.A366417

namespace OMA.A366417

namespace QuarticMap
variable {R : Type*} [CommRing R]

def d (x : R) := x*(x-1)
def l (x : R) := x*d x^2 + (x-1)^2 + 2*x^2*(x-1) + x^2
def m (x : R) := d x^3 - 2*(x-1)^3 - 2*x^3*(x-1) - 2*x^3
def a (x : R) := l x - 16*d x^2
def n (x : R) := 2*d x*a x
def h (x w : R) := 121*d x^3 - w*m x - n x
def k (x w : R) := 4*(2*l x + 15*d x^2)*(a x)^2 - (h x w+n x)^2

/-- The quotient by the five rational points has equation
W² = 4X³ − 4X² − 40X − 79, with X = l/d² and W = w m/d³. -/
theorem quotient_curve {x w : R} (hw : w^2 = 4*(x^3-x^2)+1) :
    (w*m x)^2 = 4*l x^3 - 4*l x^2*d x^2 - 40*l x*d x^4 - 79*d x^6 := by
  rw [mul_pow, hw]
  unfold l m d
  ring

/-- In the local coordinate s = n/h the second coordinate v = k/h² satisfies
v² = 1 + 4s − 88s² − 668s³ − 1272s⁴. -/
theorem quartic_curve {x w : R} (hw : w^2 = 4*(x^3-x^2)+1) :
    k x w^2 = h x w^4 + 4*n x*h x w^3 - 88*n x^2*h x w^2
      - 668*n x^3*h x w - 1272*n x^4 := by
  have hc := quotient_curve hw
  simp only [k, h, n, a]
  linear_combination (-16*(l x-16*d x^2)^3)*hc

/-- Polynomial form of ds/v = dx/w in the chart at (x,w) = (0,1). -/
theorem quartic_differential {S : Type*} [CommRing S] [Algebra S R]
    (δ : Derivation S R R) (x w : R)
    (hc : w^2 = 4*(x^3-x^2)+1) (hx : δ x = w) (hw : δ w = 6*x^2-4*x) :
    δ (n x)*h x w - n x*δ (h x w) = k x w := by
  simp only [k, h, n, a, l, m, d, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hx, hw,
    show δ 2 = 0 from δ.map_natCast 2, show δ 16 = 0 from δ.map_natCast 16,
    show δ 121 = 0 from δ.map_natCast 121, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul]
  ring_nf
  simp only [hc]
  ring

end QuarticMap
end OMA.A366417

namespace OMA.A366417
open PowerSeries

/-- The two completed branches at x=0 include an integral branch with w(0)=1. -/
theorem exists_cubic_branch (K : Type*) [Field K] :
    ∃ w : PowerSeries K, constantCoeff w = 1 ∧ w^2 = 4*(X^3-X^2)+1 := by
  let g : PowerSeries K := X^3-X^2
  have hg : constantCoeff g = 0 := by simp [g]
  let hsub := HasSubst.of_constantCoeff_zero' (a := -g) (by simp [hg])
  let φ := (substAlgHom (R := K) hsub).toRingHom.comp (PowerSeries.map (Nat.castRingHom K))
  let c := φ catalanSeries
  have he : c^2*(-g)+1 = c := by
    simpa [c, φ, substAlgHom_X] using congrArg φ catalanSeries_sq_mul_X_add_one
  refine ⟨2*(g*c)+1, by simp [hg], ?_⟩
  change _ = 4*g+1
  linear_combination (-4*g)*he

noncomputable def reciprocalQuartic (K : Type*) [CommRing K] : Polynomial K :=
  1 + 4*Polynomial.X - 88*Polynomial.X^2 - 668*Polynomial.X^3 - 1272*Polynomial.X^4

open QuarticMap
theorem hasse_quartic_eq_cubic {p : ℕ} [Fact p.Prime] (h₂ : p ≠ 2) :
    ((reciprocalQuartic (ZMod p))^(p/2)).coeff (p-1) =
      (((4*(Polynomial.X^3-Polynomial.X^2)+1 : Polynomial (ZMod p)))^(p/2)).coeff (p-1) := by
  let K := ZMod p
  let x : PowerSeries K := X
  obtain ⟨w, hw₀, hw⟩ := exists_cubic_branch K
  change w^2 = 4*(x^3-x^2)+1 at hw
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (by simpa [K, ZMod.ringChar_zmod_n] using h₂)
  have hwne : constantCoeff w ≠ 0 := by rw [hw₀]; exact one_ne_zero
  have hH₀ : constantCoeff (h x w) = -2 := by simp [x,h,n,a,l,d,m,hw₀,map_ofNat]; ring
  have hH : constantCoeff (h x w) ≠ 0 := hH₀ ▸ neg_ne_zero.mpr h2
  have hHne : h x w ≠ 0 := fun hz => hH (by rw [hz,map_zero])
  let s := n x * (h x w)⁻¹
  let v := k x w * ((h x w)⁻¹)^2
  have hsH : s*h x w = n x := by simp [s, mul_assoc, PowerSeries.inv_mul_cancel _ hH]
  have hvH : v*(h x w)^2 = k x w := by
    simp [v, mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ hH]
  have hs₀ : constantCoeff s = 0 := by simp [s,n,d,a,l,x,map_ofNat]
  have hs₁ : coeff 1 s = 1 := by
    have hn₁ : coeff 1 (n x) = -2 := by
      simp [coeff_one_mul, n, d, a, l, x, map_ofNat] <;> ring
    have hc := congrArg (coeff 1) hsH
    rw [coeff_one_mul, hs₀, hH₀, mul_zero, add_zero, hn₁] at hc
    exact mul_right_cancel₀ (neg_ne_zero.mpr h2) (hc.trans (one_mul _).symm)
  have hv₀ : constantCoeff v = 1 := by
    have hk₀ : constantCoeff (k x w) = (-2)^2 := by
      simp [k, n, a, d, l, hH₀, x, map_ofNat] <;> ring
    have hc := congrArg constantCoeff hvH
    rw [map_mul,map_pow,hH₀,hk₀] at hc
    exact mul_right_cancel₀ (pow_ne_zero 2 (neg_ne_zero.mpr h2)) (hc.trans (one_mul _).symm)
  have hquart : v^2 = (reciprocalQuartic K).eval₂ C s := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hHne)
    calc
      _ = (v*(h x w)^2)^2 := by ring
      _ = _ := by
        rw [hvH, quartic_curve hw, ← hsH]
        simp [reciprocalQuartic]
        ring
  let D := PowerSeries.derivative K
  let δ : Derivation K (PowerSeries K) (PowerSeries K) := w • D
  have hx : δ x = w := by simp [δ,x,D,smul_eq_mul,Derivation.smul_apply]
  have hδw : δ w = 6*x^2-4*x := by
    have he := congrArg D hw
    have hx' : D x = 1 := derivative_X
    simp only [map_add, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow,
      hx', smul_eq_mul, nsmul_eq_mul, show D 4 = 0 from D.map_natCast 4] at he
    have h2s : (2 : PowerSeries K) ≠ 0 := by
      intro hz
      exact h2 (by simpa [map_ofNat] using congrArg constantCoeff hz)
    apply mul_left_cancel₀ h2s
    change 2*(w*D w) = _
    linear_combination he
  have he := quartic_differential δ x w hw hx hδw
  have hd := congrArg δ hsH
  simp only [Derivation.leibniz, smul_eq_mul] at hd
  have hv' : δ s = v := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hHne)
    rw [hvH, ← he, ← hd, ← hsH]
    ring
  have hds : w⁻¹*v = D s := by
    rw [← hv']
    change w⁻¹*(w*D s) = D s
    rw [← mul_assoc, PowerSeries.inv_mul_cancel w hwne, one_mul]
  rw [← coeff_of_parametrized_differential h₂ (reciprocalQuartic K) s v w⁻¹ hs₀ hs₁ hv₀ hquart hds]
  apply coeff_of_parametrized_differential h₂ _ x w w⁻¹ (by simp [x]) (by simp [x]) hw₀
  · simpa [x] using hw
  · simp [x, PowerSeries.inv_mul_cancel w hwne]

end OMA.A366417

namespace OMA.A366417
open Filter Function Complex ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm Modular MatrixGroups Real Topology

theorem product_bound {q : ℂ} (hq : ‖q‖ ≤ 1/16) :
    ‖∏' i : ℕ, (1-q^(i+1))‖ ≤ Real.exp (1/15) := by
  have hql : ‖q‖ < 1 := by linarith
  have hsum : HasSum (fun i : ℕ => (1/16 : ℝ)^(i+1)) (1/15) := by
    convert! (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/16 by norm_num)
      (show (1/16 : ℝ) < 1 by norm_num)).mul_right (1/16) using 1
    norm_num
  apply le_of_tendsto (multipliable_one_sub_pow hql).hasProd.norm
  filter_upwards with s
  calc
    ∏ i ∈ s, ‖1-q^(i+1)‖ ≤ ∏ i ∈ s, (1+(1/16 : ℝ)^(i+1)) := by
      gcongr with i hi
      calc
        ‖1-q^(i+1)‖ ≤ ‖(1 : ℂ)‖ + ‖q^(i+1)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_one, norm_pow]; gcongr
    _ ≤ Real.exp (∑ i ∈ s, (1/16 : ℝ)^(i+1)) :=
      Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
    _ ≤ _ := Real.exp_le_exp.mpr (sum_le_hasSum s (fun _ _ => by positivity) hsum)

theorem eta_bound_on_fundamental_domain (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    z.im * ‖ModularForm.eta z‖^4 ≤ 3/5 := by
  have hπ := Real.pi_gt_three
  have hy : 2/3 ≤ z.im := by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  have h4 : (4 : ℝ) ≤ 2*Real.pi*z.im := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ.le) z.im_pos.le]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc
      (16 : ℝ) = 2^4 := by norm_num
      _ ≤ Real.exp 1^4 := by gcongr; exact Real.exp_one_gt_two.le
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hq : ‖Periodic.qParam 1 z‖ ≤ 1/16 := by
    rw [Periodic.norm_qParam, div_one]
    change Real.exp (-2 * Real.pi * z.im) ≤ _
    rw [show -2 * Real.pi * z.im = -(2*Real.pi*z.im) by ring, Real.exp_neg]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) (h16.trans (Real.exp_le_exp.mpr h4)))
  have he : ‖ModularForm.eta z‖^4 ≤ Real.exp (-Real.pi*z.im/3 + 4/15) := by
    rw [ModularForm.eta, norm_mul, mul_pow, Periodic.norm_qParam]
    calc
      _ ≤ Real.exp (-2*Real.pi*z.im/24)^4 * Real.exp (1/15)^4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (product_bound hq) _
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring
  have hzexp : z.im ≤ Real.exp (z.im-1) := by simpa using Real.add_one_le_exp (z.im-1)
  calc
    _ ≤ Real.exp (z.im-1) * Real.exp (-Real.pi*z.im/3 + 4/15) :=
      mul_le_mul hzexp he (by positivity) (by positivity)
    _ ≤ Real.exp (-(11/15)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hπ.le) z.im_pos.le]
    _ ≤ 3/5 := by
      rw [Real.exp_neg]
      have hexp := Real.add_one_le_exp (11/15 : ℝ)
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith

/-- Transport the bound across the upper half-plane using the modular discriminant. -/
theorem eta_global_bound (z : ℍ) : z.im * ‖ModularForm.eta z‖^4 ≤ 3/5 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h := SlashInvariantFormClass.norm_petersson_smul (k := 12) (τ := z)
    (f := CuspForm.discriminant) (f' := CuspForm.discriminant) (Γ := 𝒮ℒ)
    (g := (g : GL (Fin 2) ℝ)) ⟨g, rfl⟩
  have hnorm (a : ℍ) :
      ‖petersson 12 CuspForm.discriminant CuspForm.discriminant a‖ =
        (a.im * ‖ModularForm.eta a‖^4)^12 := by
    simp [petersson, CuspForm.coe_discriminant, ModularForm.discriminant,
      Complex.norm_real, Real.norm_of_nonneg a.im_pos.le]
    ring
  rw [hnorm, hnorm] at h
  apply le_trans _ (eta_bound_on_fundamental_domain (g • z) hg)
  apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
  exact h.ge

end OMA.A366417

namespace OMA.A366417
open Filter Polynomial ModularForm
open scoped Topology

noncomputable def partialEtaPolynomial (N : ℕ) : Polynomial ℤ :=
  X * ∏ k ∈ Finset.range N, ((1-X^(k+1))^2 * (1-X^(11*(k+1)))^2)

noncomputable def eulerFunction (q : ℂ) : ℂ := ∏' k : ℕ, (1-q^(k+1))
noncomputable def complexEtaSeries (q : ℂ) : ℂ :=
  q * (eulerFunction q)^2 * (eulerFunction (q^11))^2

abbrev disc := Metric.ball (0 : ℂ) 1

theorem etaPolynomial_converges :
    TendstoLocallyUniformlyOn (fun N q => ((partialEtaPolynomial N).map (Int.castRingHom ℂ)).eval q)
      complexEtaSeries atTop disc := by
  let A (n : ℕ) (q : ℂ) := ∏ k ∈ Finset.range n, (1-q^(k+1))
  have hA : TendstoLocallyUniformlyOn A eulerFunction atTop disc :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hC : ContinuousOn eulerFunction disc := differentiableOn_tprod_one_sub_pow.continuousOn
  have hM : Set.MapsTo (fun z : ℂ => z^11) disc disc := by
    intro z hz
    simp only [disc, Metric.mem_ball, dist_zero_right, norm_pow] at *
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hB := hA.comp (fun z : ℂ => z^11) hM (by fun_prop)
  have hD := hC.comp (f := fun z : ℂ => z^11) (by fun_prop) hM
  have hQ : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) id atTop disc := by
    intro T hT x hx
    exact ⟨Set.univ, Filter.univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hT⟩
  have hA₂ := hA.mul₀ hA hC hC
  have hB₂ := hB.mul₀ hB hD hD
  have h := (hQ.mul₀ hA₂ continuousOn_id (hC.mul hC)).mul₀ hB₂
    (continuousOn_id.mul (hC.mul hC)) (hD.mul hD)
  convert! h using 1
  · ext n z
    simp [A, partialEtaPolynomial, Finset.prod_mul_distrib, Polynomial.map_prod, Polynomial.eval_prod,
      Pi.mul_apply, pow_two, Function.comp_apply, pow_mul, mul_assoc]
  · ext z
    simp [complexEtaSeries, pow_two, Function.comp_apply]

theorem deriv_eta_of_stable_coeff (n : ℕ) (a : ℤ)
    (h : ∀ᶠ N in atTop, (partialEtaPolynomial N).coeff n = a) :
    iteratedDeriv n complexEtaSeries 0 = n.factorial * (a : ℂ) := by
  let P (N : ℕ) := (partialEtaPolynomial N).map (Int.castRingHom ℂ)
  have hc (k : ℕ) : TendstoLocallyUniformlyOn (fun N q => (Polynomial.derivative^[k] (P N)).eval q)
      (iteratedDeriv k complexEtaSeries) atTop disc := by
    induction k with
    | zero => simpa using etaPolynomial_converges
    | succ k ih =>
      have hd := ih.deriv (.of_forall fun N => (Polynomial.derivative^[k] (P N)).differentiable.differentiableOn)
        Metric.isOpen_ball
      have heq : (deriv ∘ fun N q => (Polynomial.derivative^[k] (P N)).eval q) =
          (fun N q => (Polynomial.derivative^[k+1] (P N)).eval q) := by
        funext N q
        exact (Polynomial.deriv ..).trans (by rw [Function.iterate_succ_apply'])
      rwa [heq, ← iteratedDeriv_succ] at hd
  apply tendsto_nhds_unique ((hc n).tendsto_at (show (0 : ℂ) ∈ disc by simp [disc]))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with N hN
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [P, Nat.descFactorial_self, nsmul_eq_mul, hN]

theorem complexEtaSeries_differentiable : DifferentiableOn ℂ complexEtaSeries disc :=
  etaPolynomial_converges.differentiableOn (.of_forall fun N =>
    ((partialEtaPolynomial N).map (Int.castRingHom ℂ)).differentiable.differentiableOn) Metric.isOpen_ball
end OMA.A366417

namespace OMA.A366417
open Filter Function ModularForm
open UpperHalfPlane hiding I
open scoped Real

theorem eta_norm_product (t : ℍ) (G : ℂ → ℂ)
    (hG : ∀ q, G q = q * (∏' k : ℕ, (1-q^(k+1)))^2 * (∏' k : ℕ, (1-(q^11)^(k+1)))^2) :
    ‖G (Periodic.qParam 1 t)‖ =
      ‖ModularForm.eta t‖^2 * ‖ModularForm.eta (11*(t : ℂ))‖^2 := by
  have hq : Periodic.qParam 1 (11*(t : ℂ)) = (Periodic.qParam 1 t)^11 := by
    unfold Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hlead : ‖Periodic.qParam 1 t‖ =
      ‖Periodic.qParam 24 t‖^2 * ‖Periodic.qParam 24 (11*(t : ℂ))‖^2 := by
    simp only [Periodic.norm_qParam, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp [Complex.mul_im]
    ring
  rw [hG]
  simp only [ModularForm.eta, ModularForm.eta_q, hq, norm_mul, norm_pow]
  rw [hlead]
  ring

theorem abs_lt_four_mul_of_eta_bound
    (hη : ∀ t : ℍ, t.im * ‖ModularForm.eta t‖^4 ≤ 3/5)
    (G : ℂ → ℂ)
    (hG : ∀ q, G q = q * (∏' k : ℕ, (1-q^(k+1)))^2 * (∏' k : ℕ, (1-(q^11)^(k+1)))^2)
    (hdiff : DifferentiableOn ℂ G (Metric.ball 0 1))
    (n : ℕ) (hn : 0 < n) (a : ℤ) (hcoeff : iteratedDeriv n G 0 = n.factorial * (a : ℂ)) :
    |a| < 4*(n : ℤ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := Real.exp (-1/(n : ℝ))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hn')
  have hzbd (z : ℂ) (hz : z ∈ Metric.sphere 0 r) : ‖G z‖ ≤ (2*Real.pi*(n:ℝ))/5 := by
    have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hzne : z ≠ 0 := by intro he; simp [he] at hz'; linarith
    have him : (Periodic.invQParam 1 z).im = 1/(2*Real.pi*n) := by
      rw [Periodic.im_invQParam, hz', Real.log_exp]
      ring
    let t : ℍ := ⟨Periodic.invQParam 1 z, by rw [him]; positivity⟩
    let s : ℍ := ⟨11*(t : ℂ), by simpa [Complex.mul_im] using (show 0 < 11*t.im by positivity)⟩
    have hs : s.im = 11*t.im := by simp [s, ← UpperHalfPlane.coe_im, Complex.mul_im]
    have hq : Periodic.qParam 1 t = z := Periodic.qParam_right_inv one_ne_zero hzne
    have hm : (t.im * ‖ModularForm.eta t‖^4) * (s.im * ‖ModularForm.eta s‖^4) ≤ (3/5 : ℝ)^2 :=
      (mul_le_mul (hη t) (hη s) (by positivity) (by norm_num)).trans_eq (sq _).symm
    rw [hs] at hm
    have haux : (‖ModularForm.eta t‖^2 * ‖ModularForm.eta s‖^2 * t.im)^2 ≤ (1/5 : ℝ)^2 := by
      nlinarith [sq_nonneg (‖ModularForm.eta t‖^2 * ‖ModularForm.eta s‖^2 * t.im)]
    have hl := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num : 0 ≤ (1/5 : ℝ)) haux
    rw [show t.im = 1/(2*Real.pi*n) from him] at hl
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
    rw [← hq, eta_norm_product t G hG]
    change ‖ModularForm.eta t‖^2 * ‖ModularForm.eta s‖^2 * 5 ≤ _
    field_simp at hl
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hdiff.diffContOnCl_ball (Metric.closedBall_subset_ball hr')) hzbd
  have hrpow : r^n = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hcoeff, norm_mul, hrpow] at hC
  have he : |(a : ℝ)| ≤ (2*Real.pi*n/5)*Real.exp 1 := by
    rw [Complex.norm_natCast, Complex.norm_intCast, div_inv_eq_mul, mul_assoc] at hC
    exact (le_of_mul_le_mul_left hC (Nat.cast_pos.mpr n.factorial_pos))
  have hnum : (2*Real.pi/5)*Real.exp 1 < 4 := by
    have h := mul_lt_mul_of_pos_right Real.pi_lt_d4 (Real.exp_pos 1)
    nlinarith [Real.exp_one_lt_three]
  have := mul_lt_mul_of_pos_right hnum hn'
  exact_mod_cast (show |(a : ℝ)| < 4*(n : ℝ) by nlinarith)
end OMA.A366417

namespace OMA.A366417
open Filter

/-- An explicit Hecke bound for every positive coefficient of the level-eleven eta product. -/
theorem abs_coeffAt_lt_four_mul (n : ℕ) (hn : 0 < n) :
    |coeffAt n| < 4*(n : ℤ) := by
  apply abs_lt_four_mul_of_eta_bound eta_global_bound complexEtaSeries (fun _ => rfl)
    complexEtaSeries_differentiable n hn
  apply deriv_eta_of_stable_coeff
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (congrFun (etaCoefficients_correct N) n).trans
    ((etaCoefficients_stable n N hN).trans (congrFun (etaCoefficients_correct n) n).symm)

end OMA.A366417

namespace OMA.A366417
open PowerSeries

/-- Numerator of the coordinate T=H/(5f); L is the Eisenstein divisor sum series. -/
noncomputable def eisensteinNumerator (L L₁₁ f : PowerSeries ℤ) : PowerSeries ℤ :=
  5 + 12*(L-11*L₁₁)-22*f

theorem mod_five_of_weight_four {H f E : PowerSeries ℤ}
    (he : 122*H^2 + 3640*H*f + 17000*f^2 = 25*E) (i : ℕ) :
    (5 : ℤ) ∣ coeff i H := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ := PowerSeries.map (Int.castRingHom (ZMod 5))
  have hz : (2 : PowerSeries (ZMod 5)) * (φ H)^2 = 0 := by
    have e := congrArg φ he
    have cast (n : ℕ) : φ n = PowerSeries.C (n : ZMod 5) := by simp [φ]
    simpa only [map_add, map_mul, map_pow, show φ 122 = 2 from (cast 122).trans (by change C ((122:ℕ) : ZMod 5) = 2; rw [show ((122:ℕ) : ZMod 5) = 2 by decide]; exact map_ofNat _ _),
      show φ 3640 = 0 from (cast 3640).trans (by simp [show (3640 : ZMod 5)=0 by decide]),
      show φ 17000 = 0 from (cast 17000).trans (by simp [show (17000 : ZMod 5)=0 by decide]),
      show φ 25 = 0 from (cast 25).trans (by simp [show (25 : ZMod 5)=0 by decide]),
      zero_mul, add_zero] using e
  have h2 : (2 : PowerSeries (ZMod 5)) ≠ 0 := fun e =>
    (show (2 : ZMod 5) ≠ 0 by decide) (by simpa [map_ofNat] using congrArg constantCoeff e)
  have hH : φ H = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hz).resolve_left h2)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simpa [φ, PowerSeries.coeff_map] using congrArg (coeff i) hH

/-- The reciprocal quartic differential deduced from its cleared polynomial identity. -/
theorem fricke_chart_over_field {K : Type*} [Field K] (h5 : (5 : K) ≠ 0)
    {H F f : PowerSeries K} (hf : f = X*F)
    (hH : constantCoeff H = 5) (hF : constantCoeff F = 1)
    (he : 25*(H*derivative K f-f*derivative K H)^2 =
      F^2*(H^4+20*f*H^3-2200*f^2*H^2-83500*f^3*H-795000*f^4)) :
    ∃ s v : PowerSeries K, constantCoeff s = 0 ∧ coeff 1 s = 1 ∧
      constantCoeff v = 1 ∧
      v^2 = 1+4*s-88*s^2-668*s^3-1272*s^4 ∧ F*v = derivative K s := by
  have hHn : constantCoeff H ≠ 0 := hH ▸ h5
  have hFn : constantCoeff F ≠ 0 := hF ▸ one_ne_zero
  let s := 5*f*H⁻¹
  let v := (derivative K s)*F⁻¹
  have hs : s*H = 5*f := by simp [s, mul_assoc, PowerSeries.inv_mul_cancel _ hHn]
  have hv : F*v = derivative K s := by
    calc F*v = (derivative K s)*(F*F⁻¹) := by dsimp [v]; ring
         _ = _ := by rw [PowerSeries.mul_inv_cancel _ hFn, mul_one]
  have hs₀ : constantCoeff s = 0 := by simp [s, hf]
  have hs₁ : coeff 1 s = 1 := by
    simp [s, hf, coeff_one_mul, constantCoeff_inv, hH, hF, h5, map_ofNat]
  have hv₀ : constantCoeff v = 1 := by
    have hc : constantCoeff (derivative K s) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
      simpa using hs₁
    simp [v, hc, constantCoeff_inv, hF]
  refine ⟨s,v,hs₀,hs₁,hv₀,?_,hv⟩
  have hd := congrArg (derivative K) hs
  simp only [Derivation.leibniz, smul_eq_mul,
    show derivative K 5 = 0 from (derivative K).map_natCast 5, mul_zero, add_zero, zero_mul, zero_add] at hd
  have hB : F*v*H^2 = 5*(H*derivative K f - f*derivative K H) := by
    rw [hv]
    linear_combination H * hd - derivative K H * hs
  have hN : F^2*H^4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (fun e => hFn (by rw [e,map_zero])))
      (pow_ne_zero 4 (fun e => hHn (by rw [e,map_zero])))
  apply mul_right_cancel₀ hN
  calc
    _ = (F*v*H^2)^2 := by ring
    _ = 25*(H*derivative K f-f*derivative K H)^2 := by rw [hB]; ring
    _ = _ := by
      rw [he]
      linear_combination (4*F^2*H^3 - 88*F^2*H^2*(s*H+5*f) -
        668*F^2*H*((s*H)^2+(s*H)*(5*f)+(5*f)^2) -
        1272*F^2*((s*H)^3+(s*H)^2*(5*f)+(s*H)*(5*f)^2+(5*f)^3)) * (-hs)
end OMA.A366417

namespace OMA.A366417
open PowerSeries

def divisorCoeff (k n : ℕ) : ℤ := ArithmeticFunction.sigma k n
def inflatedDivisorCoeff (k n : ℕ) : ℤ := if 11 ∣ n then divisorCoeff k (n/11) else 0

def numeratorCoeff (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  (if n = 0 then 5 else 0) + 12*(divisorCoeff 1 n - 11*inflatedDivisorCoeff 1 n) - 22*a n
def eisensteinCoeff (n : ℕ) : ℤ :=
  (if n = 0 then 122 else 0) + 240*(divisorCoeff 3 n + 121*inflatedDivisorCoeff 3 n)

def weightFourResidual {R : Type*} [CommRing R] (f H E : R) : R :=
  122*H^2 + 3640*H*f + 17000*f^2 - 25*E

def quarticResidual {R : Type*} [CommRing R] (q f H df dH : R) : R :=
  25*(q*(H*df-f*dH))^2 - f^2*(H^4+20*f*H^3-2200*f^2*H^2-83500*f^3*H-795000*f^4)
end OMA.A366417

namespace OMA.A366417
open PowerSeries
noncomputable def levelNumerator : PowerSeries ℤ := .mk (numeratorCoeff coeffAt)
noncomputable def levelEisenstein : PowerSeries ℤ := .mk eisensteinCoeff

theorem eta_first_coeff : coeffAt 1 = 1 := by
  change (Polynomial.X * _ : Polynomial ℤ).coeff 1 = 1
  rw [etaCoefficients_correct]
  decide

theorem eta_zero_coeff : coeffAt 0 = 0 := by
  change (Polynomial.X * _ : Polynomial ℤ).coeff 0 = 0
  rw [etaCoefficients_correct]
  decide

theorem original_of_level_identities
    (he : weightFourResidual etaSeries levelNumerator levelEisenstein = 0)
    (hq : quarticResidual X etaSeries levelNumerator (derivative ℤ etaSeries)
      (derivative ℤ levelNumerator) = 0) :
    ∀ (p : ℕ) [NeZero p], p.Prime → coeffAt p = (p : ℤ) - (affineCount p : ℤ) := by
  apply of_eta_congruences
  · intro p _ _ _ _
    exact abs_coeffAt_lt_four_mul p (Fact.out : p.Prime).pos
  · intro p hp _ _ h₁₁
    have h := mod_five_of_weight_four (sub_eq_zero.mp he) p
    rw [levelNumerator,coeff_mk] at h
    have hdiv : ¬ 11 ∣ p := fun hd => h₁₁ ((Nat.prime_dvd_prime_iff_eq (by decide) hp.out).mp hd).symm
    have hσ : divisorCoeff 1 p = (p:ℤ)+1 := by
      have eq := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp.out
      change ((ArithmeticFunction.sigma 1 p : ℕ) : ℤ) = _
      exact_mod_cast (show ArithmeticFunction.sigma 1 p = p+1 by
        simpa [Finset.sum_range_succ,add_comm] using eq)
    simp [numeratorCoeff, hp.out.ne_zero, inflatedDivisorCoeff, hdiv, hσ] at h
    omega
  · intro p hp h₂ h₅ _
    let F : PowerSeries ℤ := .mk (fun n => coeffAt (n+1))
    have hf : etaSeries = X*F := by
      ext n
      cases n with
      | zero => simp [etaSeries_coeff, eta_zero_coeff]
      | succ n => rw [etaSeries_coeff, coeff_succ_X_mul, coeff_mk]
    have hF : constantCoeff F = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk]; exact eta_first_coeff
    have hH : constantCoeff levelNumerator = 5 := by
      rw [← coeff_zero_eq_constantCoeff_apply,levelNumerator,coeff_mk]
      simp [numeratorCoeff,divisorCoeff,inflatedDivisorCoeff,eta_zero_coeff]
    let φ := PowerSeries.map (Int.castRingHom (ZMod p))
    have deriv_map (g : PowerSeries ℤ) : φ (derivative ℤ g) = derivative (ZMod p) (φ g) := by
      ext n
      simp [φ,coeff_map,coeff_derivative]
    have hcc (g : PowerSeries ℤ) : constantCoeff (φ g) = ((constantCoeff g : ℤ) : ZMod p) := by
      simp only [φ, ← coeff_zero_eq_constantCoeff_apply, coeff_map, Int.coe_castRingHom]
    have h5 : (5 : ZMod p) ≠ 0 := by
      change ((5:ℕ) : ZMod p) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => h₅ ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    have normQuartic : 25*(levelNumerator*derivative ℤ etaSeries-etaSeries*derivative ℤ levelNumerator)^2 =
        F^2*(levelNumerator^4+20*etaSeries*levelNumerator^3-2200*etaSeries^2*levelNumerator^2-
        83500*etaSeries^3*levelNumerator-795000*etaSeries^4) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℤ)))
      have eq := sub_eq_zero.mp hq
      rw [hf] at eq ⊢
      linear_combination eq
    obtain ⟨s,v,hs₀,hs₁,hv₀,hcurve,hdiff⟩ :=
      fricke_chart_over_field h5 (H := φ levelNumerator) (F := φ F) (f := φ etaSeries)
        (by simp [hf,φ]) (by rw [hcc,hH]; norm_num) (by rw [hcc,hF]; norm_num)
        (by simpa only [map_mul,map_sub,map_add,map_pow,map_ofNat,deriv_map] using congrArg φ normQuartic)
    have hc := coeff_of_parametrized_differential h₂ (reciprocalQuartic (ZMod p)) s v (φ F)
      hs₀ hs₁ hv₀ (by simpa [reciprocalQuartic] using hcurve) hdiff
    have hn : p-1+1 = p := by have := hp.out.two_le; omega
    simpa [φ, F, coeff_map,hn,cubicPolynomial] using hc.trans (hasse_quartic_eq_cubic h₂)

end OMA.A366417

namespace OMA.A366417
namespace EtaCharacter
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

def symbol {n : ℕ} [NeZero n] (a b c d : ZMod n) : ZMod n :=
  if c = 1 then a+d-3 else if c = -1 then -a-d-9 else if a = 1 then b-c else c-b-6

def IsAdditive (n : ℕ) [NeZero n] : Prop :=
  ∀ a b c d : ZMod n, a*d-b*c = 1 → ∀ e f g h : ZMod n, e*h-f*g = 1 →
    symbol (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) = symbol a b c d + symbol e f g h

def IsOdd (n : ℕ) [NeZero n] : Prop :=
  ∀ a b c d : ZMod n, a*d-b*c = 1 → symbol a (-b) (-c) d = -symbol a b c d

theorem additive_three : IsAdditive 3 := by unfold IsAdditive; decide
theorem additive_four : IsAdditive 4 := by unfold IsAdditive; decide
theorem odd_three : IsOdd 3 := by unfold IsOdd; decide
theorem odd_four : IsOdd 4 := by unfold IsOdd; decide

abbrev residue (n : ℕ) [NeZero n] (g : SL(2,ℤ)) : ZMod n :=
  symbol (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ)

lemma det_residue (n : ℕ) (g : SL(2,ℤ)) :
    (g 0 0 : ZMod n)*(g 1 1 : ZMod n)-(g 0 1 : ZMod n)*(g 1 0 : ZMod n) = 1 := by
  have hc := g.det_coe
  rw [Matrix.det_fin_two] at hc
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using congrArg (fun z : ℤ => (z : ZMod n)) hc

lemma residue_mul {n : ℕ} [NeZero n] (hn : IsAdditive n) (g h : SL(2,ℤ)) :
    residue n (g*h) = residue n g + residue n h := by
  simpa [residue, Matrix.mul_apply, Fin.sum_univ_two] using
    hn _ _ _ _ (det_residue n g) _ _ _ _ (det_residue n h)

abbrev crt : ZMod 12 ≃+* ZMod 3 × ZMod 4 :=
  ZMod.chineseRemainder (show Nat.Coprime 3 4 by decide)

/-- The exponent of the weight-one multiplier of η². -/
def exponent (g : SL(2,ℤ)) : ZMod 12 := crt.symm (residue 3 g,residue 4 g)

theorem exponent_one : exponent 1 = 0 := by
  apply crt.injective
  simp only [exponent, RingEquiv.apply_symm_apply, map_zero]
  decide
theorem exponent_T : exponent ModularGroup.T = 1 := by
  apply crt.injective
  simp only [exponent, RingEquiv.apply_symm_apply, map_one]
  decide
theorem exponent_S : exponent ModularGroup.S = -3 := by
  apply crt.injective
  simp only [exponent, RingEquiv.apply_symm_apply, map_neg, map_ofNat]
  decide

theorem exponent_mul (g h : SL(2,ℤ)) : exponent (g*h) = exponent g + exponent h := by
  apply crt.injective
  simp [exponent, residue_mul additive_three, residue_mul additive_four, Prod.mk_add_mk]

lemma residue_conjugate {n : ℕ} [NeZero n] (hn : IsOdd n)
    (g g' : SL(2,ℤ)) (ha : (g' 0 0 : ZMod n) = g 0 0)
    (hb : (g' 0 1 : ZMod n) = -g 0 1) (hc : (g' 1 0 : ZMod n) = -g 1 0)
    (hd : (g' 1 1 : ZMod n) = g 1 1) : residue n g' = -residue n g := by
  simpa only [residue, ha, hb, hc, hd] using hn _ _ _ _ (det_residue n g)

/-- Scaling the upper right entry by 11 and the lower left entry by 1/11
negates the multiplier exponent. -/
theorem exponent_scale_eleven (g g' : SL(2,ℤ))
    (ha : g' 0 0 = g 0 0) (hb : g' 0 1 = 11*g 0 1)
    (hc : g 1 0 = 11*g' 1 0) (hd : g' 1 1 = g 1 1) :
    exponent g' = -exponent g := by
  have H {n : ℕ} [NeZero n] (hn : IsOdd n) (h11 : (11 : ZMod n) = -1) :
      residue n g' = -residue n g := by
    apply residue_conjugate hn
    · rw [ha]
    · rw [hb]; push_cast; rw [h11, neg_one_mul]
    · rw [hc]; push_cast; rw [h11, neg_one_mul, neg_neg]
    · rw [hd]
  apply crt.injective
  simp only [exponent, map_neg, RingEquiv.apply_symm_apply]
  exact Prod.ext (H odd_three (by decide)) (H odd_four (by decide))

end EtaCharacter
end OMA.A366417

namespace OMA.A366417
open Function Complex Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real

noncomputable def etaSquare (t : ℍ) : ℂ := (ModularForm.eta t)^2

theorem char_S : ZMod.stdAddChar (-3 : ZMod 12) = -I := by
  rw [show (-3 : ZMod 12) = ((-3 : ℤ) : ZMod 12) by norm_num, ZMod.stdAddChar_coe]
  norm_num
  rw [show -(2*(Real.pi:ℂ)*I*3)/12 = -(Real.pi/2*I) by ring, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem char_T : ZMod.stdAddChar (1 : ZMod 12) = Complex.exp (2*Real.pi*I/12) := by
  simpa using (ZMod.stdAddChar_coe (N := 12) 1)

theorem sqrt_sq_of_ne {z : ℂ} (hn : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hn, ← Complex.exp_nat_mul]
  convert! Complex.exp_log hn using 2
  ring

theorem etaSquare_slash_S : etaSquare ∣[(1 : ℤ)] ModularGroup.S =
    ZMod.stdAddChar (-3 : ZMod 12) • etaSquare := by
  ext z
  rw [char_S, SlashInvariantForm.slash_S_apply]
  have he : ModularForm.eta (-(↑z)⁻¹) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  change ModularForm.eta ((-(z : ℂ))⁻¹)^2 * (z : ℂ)^(-(1 : ℤ)) = -I * ModularForm.eta z^2
  simp only [inv_neg, he, mul_pow, inv_pow, sqrt_sq_of_ne I_ne_zero,
    sqrt_sq_of_ne z.ne_zero, Complex.inv_I, _root_.zpow_neg, zpow_one]
  field_simp [z.ne_zero]

theorem etaSquare_slash_T : etaSquare ∣[(1 : ℤ)] ModularGroup.T =
    ZMod.stdAddChar (1 : ZMod 12) • etaSquare := by
  ext z
  rw [char_T, SL_slash_apply, show denom ModularGroup.T z = 1 by rw [ModularGroup.denom_apply]; norm_num [ModularGroup.T], modular_T_smul]
  simp only [_root_.one_zpow, mul_one, Pi.smul_apply, smul_eq_mul]
  change ModularForm.eta (1+(z : ℂ))^2 = _ * ModularForm.eta z^2
  rw [add_comm (1 : ℂ)]
  have h (n : ℕ) : eta_q n ((z : ℂ)+1) = eta_q n z := by
    simp [eta_q, Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have h24 : Periodic.qParam 24 ((z : ℂ)+1) =
      Complex.exp (2*Real.pi*I/24) * Periodic.qParam 24 z := by
    unfold Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h24, h, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [show (2:ℂ)*(2*Real.pi*I/24)=2*Real.pi*I/12 by ring]
  ring

/-- Propagate the two multipliers through a presentation of the modular group. -/
theorem etaSquare_slash_of_character (χ : SL(2,ℤ) → ZMod 12)
    (hm : ∀ g h, χ (g*h) = χ g + χ h) (h1 : χ 1 = 0)
    (hs : χ ModularGroup.S = -3) (ht : χ ModularGroup.T = 1) (γ : SL(2,ℤ)) :
    etaSquare ∣[(1 : ℤ)] γ = ZMod.stdAddChar (χ γ) • etaSquare := by
  have H : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction H using Subgroup.closure_induction with
  | mem g hg =>
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · rw [hs, etaSquare_slash_S]
    · obtain rfl := Set.mem_singleton_iff.mp hg
      rw [ht, etaSquare_slash_T]
  | one => simp [h1]
  | mul g h _ _ hg hh =>
    rw [SlashAction.slash_mul, hg, SL_smul_slash, hh, hm, AddChar.map_add_eq_mul, mul_smul]
  | inv g _ hg =>
    have hi : ZMod.stdAddChar (χ g⁻¹) * ZMod.stdAddChar (χ g) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← hm, inv_mul_cancel, h1, AddChar.map_zero_eq_one]
    calc
      etaSquare ∣[(1:ℤ)] g⁻¹ =
          ((ZMod.stdAddChar (χ g⁻¹)*ZMod.stdAddChar (χ g)) • etaSquare) ∣[(1:ℤ)] g⁻¹ := by rw [hi, one_smul]
      _ = _ := by rw [mul_smul, ← hg, SL_smul_slash, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup Filter
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable def scaleEleven (z : ℍ) : ℍ := ⟨11*(z : ℂ), by simp [Complex.mul_im]; positivity⟩
noncomputable def divideEleven (z : ℍ) : ℍ := ⟨(z : ℂ)/11, by simp; positivity⟩

@[simp] theorem scale_divide_eleven (z : ℍ) : scaleEleven (divideEleven z) = z := by
  ext1
  change 11*((z : ℂ)/11) = _
  ring

theorem scaled_matrix (g : SL(2,ℤ)) (hg : g ∈ Gamma0 11) :
    ∃ g' : SL(2,ℤ), g' 0 0 = g 0 0 ∧ g' 0 1 = 11*g 0 1 ∧
      g 1 0 = 11*g' 1 0 ∧ g' 1 1 = g 1 1 := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)
  have hd := g.det_coe
  rw [Matrix.det_fin_two, hc] at hd
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![g 0 0, 11*g 0 1; c, g 1 1]
  have hA : A.det = 1 := by simpa [A, Matrix.det_fin_two, mul_assoc, mul_left_comm, mul_comm] using hd
  exact ⟨⟨A,hA⟩,rfl,rfl,hc,rfl⟩

/-- Every other cusp is represented by S T^j. -/
theorem other_cusp (g : SL(2,ℤ)) (hg : g ∉ Gamma0 11) :
    ∃ (δ : SL(2,ℤ)) (j : ℤ), δ ∈ Gamma0 11 ∧ g = δ*(ModularGroup.S*ModularGroup.T^j) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc : (g 1 0 : ZMod 11) ≠ 0 := fun h => hg (Gamma0_mem.mpr h)
  let r := (g 1 1 : ZMod 11)/(g 1 0 : ZMod 11)
  let j : ℤ := r.val
  have hj : (j : ZMod 11) = r := by simp [j]
  let M := ModularGroup.S*ModularGroup.T^j
  refine ⟨g*M⁻¹,j, Gamma0_mem.mpr ?_, by change g = g*M⁻¹*M; rw [mul_assoc,inv_mul_cancel,mul_one]⟩
  have he : (g*M⁻¹) 1 0 = g 1 0*j-g 1 1 := by
    change (g*M⁻¹).1 1 0 = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2_inv_expl]
    change g 1 0 * M.1 1 1 + g 1 1 * (-M.1 1 0) = _
    simp [M, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [he]
  push_cast
  rw [hj]
  dsimp [r]
  field_simp <;> ring

/-- Holomorphic Γ₀(11)- and Fricke-invariant functions are determined by their
limit at the cusp at infinity if that limit is finite. -/
theorem zero_of_fricke_invariant (G : ℍ → ℂ) (hhol : MDiff G)
    (hΓ : ∀ (g : SL(2,ℤ)), g ∈ Gamma0 11 → ∀ z, G (g • z) = G z)
    (hW : ∀ z, G (ModularGroup.S • scaleEleven z) = G z)
    (hlim : Tendsto G atImInfty (𝓝 0)) : G = 0 := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 11 : Subgroup (GL (Fin 2) ℝ))
  let H : ModularForm Γ 0 := {
    toFun := G
    slash_action_eq' := by
      rintro _ ⟨g,hg,rfl⟩
      ext z : 1
      change (G ∣[(0:ℤ)] g) z = _
      simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one] using hΓ g hg z
    holo' := hhol
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro g _
      apply UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty
      change Tendsto _ atImInfty (𝓝 0)
      by_cases hg : g ∈ Gamma0 11
      · apply hlim.congr'
        filter_upwards with z
        simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using (hΓ g hg z).symm
      obtain ⟨δ,j,hδ,rfl⟩ := other_cusp g hg
      have ht : Tendsto (fun z : ℍ => divideEleven (ModularGroup.T^j • z)) atImInfty atImInfty := by
        rw [atImInfty, tendsto_comap_iff, tendsto_atTop]
        intro b
        apply (atImInfty_mem _).mpr
        refine ⟨11*b, fun z hz => ?_⟩
        change b ≤ (divideEleven (ModularGroup.T^j • z)).im
        have hh (t : ℍ) : (divideEleven t).im = t.im/11 := by simp [divideEleven, ← UpperHalfPlane.coe_im]
        rw [hh, ModularGroup.im_T_zpow_smul]
        linarith
      apply (hlim.comp ht).congr'
      filter_upwards with z
      simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one, mul_smul, hΓ δ hδ,
        Function.comp_apply]
      simpa using (hW (divideEleven (ModularGroup.T^j • z))).symm
  }
  obtain ⟨c,hc⟩ := H.eq_const_of_weight_zero
  change G = Function.const _ c at hc
  rw [hc] at hlim ⊢
  have : c = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  simp [this, Function.const_def]
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Matrix Matrix.SpecialLinearGroup ModularForm EisensteinSeries Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Real

noncomputable def fricke (z : ℍ) := ModularGroup.S • scaleEleven z
noncomputable def newform (z : ℍ) := etaSquare z * etaSquare (scaleEleven z)
noncomputable def linearEisenstein (z : ℍ) := 11*E2 (scaleEleven z)-E2 z
noncomputable def quarticEisenstein (z : ℍ) := E₄ z + 121*E₄ (scaleEleven z)
noncomputable def frickeT (z : ℍ) := (linearEisenstein z/newform z-44)/10
noncomputable def frickeV (z : ℍ) := -Derivative.normalizedDerivOfComplex frickeT z/newform z

noncomputable def numeratorForm (z : ℍ) := (linearEisenstein z - 44*newform z)/2
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Matrix Matrix.SpecialLinearGroup ModularForm EisensteinSeries Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Real

lemma square_transform (g : SL(2,ℤ)) (z : ℍ) :
    etaSquare (g • z) = ZMod.stdAddChar (EtaCharacter.exponent g) * denom g z * etaSquare z := by
  have hh := congrFun (etaSquare_slash_of_character _ EtaCharacter.exponent_mul
    EtaCharacter.exponent_one EtaCharacter.exponent_S EtaCharacter.exponent_T g) z
  rw [SL_slash_apply] at hh
  simp only [_root_.zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul] at hh
  field_simp [denom_ne_zero _ z] at hh
  linear_combination hh

noncomputable def anomaly : ℂ := -(1/(2*riemannZeta 2))*(2*Real.pi*I)

lemma E2_transform (g : SL(2,ℤ)) (z : ℍ) :
    E2 (g • z) = denom g z^2*E2 z+anomaly*(g 1 0 : ℂ)*denom g z := by
  have hh := congrFun (E2_slash_action g) z
  simp only [SL_slash_apply, _root_.zpow_neg, zpow_ofNat, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D2] at hh
  dsimp [anomaly]
  field_simp [denom_ne_zero _ z] at hh ⊢
  rw [ModularGroup.sl_moeb g z] at hh
  linear_combination hh

lemma E4_transform (g : SL(2,ℤ)) (z : ℍ) : E₄ (g • z) = denom g z^4*E₄ z := by
  have hh := congrFun (SlashInvariantFormClass.slash_action_eq E₄ (g : GL (Fin 2) ℝ) ⟨g,rfl⟩) z
  change ((E₄ : ℍ → ℂ) ∣[(4:ℤ)] g) z = E₄ z at hh
  rw [SL_slash_apply] at hh
  simp only [_root_.zpow_neg, zpow_ofNat] at hh
  field_simp [denom_ne_zero _ z] at hh
  linear_combination hh

theorem form_transformations (g : SL(2,ℤ)) (hg : g ∈ Gamma0 11) (z : ℍ) :
    newform (g • z) = denom g z^2 * newform z ∧
    linearEisenstein (g • z) = denom g z^2 * linearEisenstein z ∧
    quarticEisenstein (g • z) = denom g z^4 * quarticEisenstein z := by
  obtain ⟨g',ha,hb,hc,hd⟩ := scaled_matrix g hg
  have he : scaleEleven (g • z) = g' • scaleEleven z := by
    ext1
    simp only [scaleEleven, coe_mk, coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, ha,hb,hc,hd, Int.cast_mul,Int.cast_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hden : denom g' (scaleEleven z) = denom g z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hd, hc]
    change _* (11*(z:ℂ))+_ = _
    push_cast
    ring
  have hchar : ZMod.stdAddChar (EtaCharacter.exponent g) * ZMod.stdAddChar (EtaCharacter.exponent g') = 1 := by
    rw [← AddChar.map_add_eq_mul, EtaCharacter.exponent_scale_eleven g g' ha hb hc hd, add_neg_cancel, AddChar.map_zero_eq_one]
  refine ⟨?_,?_,?_⟩
  · unfold newform
    rw [he,square_transform g, square_transform g',hden]
    linear_combination (denom g z)^2 * etaSquare z * etaSquare (scaleEleven z) * hchar
  · unfold linearEisenstein
    rw [he,E2_transform g',E2_transform g,hden,hc]
    push_cast
    ring
  · unfold quarticEisenstein
    rw [he,E4_transform g,E4_transform g',hden]
    ring

theorem scale_fricke (z : ℍ) : scaleEleven (fricke z) = ModularGroup.S • z := by
  ext1
  simp only [fricke, modular_S_smul, scaleEleven, coe_mk,inv_neg, _root_.mul_inv_rev]
  ring

theorem fricke_transformations (z : ℍ) :
    newform (fricke z) = -(11*(z:ℂ)^2)*newform z ∧
    linearEisenstein (fricke z) = -(11*(z:ℂ)^2)*linearEisenstein z ∧
    quarticEisenstein (fricke z) = 121*(z:ℂ)^4*quarticEisenstein z := by
  have hh : ZMod.stdAddChar (EtaCharacter.exponent ModularGroup.S)^2 = -1 := by
    have h := ZMod.stdAddChar_coe (N := 12) (-3)
    norm_num at h
    rw [EtaCharacter.exponent_S, h, show -(2*(Real.pi:ℂ)*I*3)/12 = -(Real.pi/2*I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp
  refine ⟨?_,?_,?_⟩
  · unfold newform
    rw [scale_fricke]
    unfold fricke
    rw [square_transform, square_transform, ModularGroup.denom_S, ModularGroup.denom_S]
    change _ * (11*(z:ℂ)) * etaSquare (scaleEleven z) * (_ * (z:ℂ) * etaSquare z) = _
    linear_combination (11*(z:ℂ)^2*etaSquare z*etaSquare (scaleEleven z))*hh
  · unfold linearEisenstein
    rw [scale_fricke]
    unfold fricke
    rw [E2_transform,E2_transform,ModularGroup.denom_S,ModularGroup.denom_S]
    simp only [scaleEleven,coe_mk]
    ring
  · unfold quarticEisenstein
    rw [scale_fricke]
    unfold fricke
    rw [E4_transform,E4_transform,ModularGroup.denom_S,ModularGroup.denom_S]
    change (11*(z:ℂ))^4*_+121*((z:ℂ)^4*_) = _
    ring

theorem newform_ne_zero (z : ℍ) : newform z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (eta_ne_zero z.2)) (pow_ne_zero _ (eta_ne_zero (scaleEleven z).2))

end OMA.A366417

namespace OMA.A366417
open Filter PowerSeries
open scoped Topology

noncomputable def diskTaylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  .mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

@[simp] theorem coeff_diskTaylor (f : ℂ → ℂ) (n : ℕ) :
    coeff n (diskTaylor f) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := coeff_mk _ _

theorem diskTaylor_congr {f g : ℂ → ℂ} (he : f =ᶠ[𝓝 0] g) : diskTaylor f = diskTaylor g := by
  ext n
  rw [coeff_diskTaylor, coeff_diskTaylor, he.iteratedDeriv_eq n]

@[simp] theorem diskTaylor_const (c : ℂ) : diskTaylor (fun _ => c) = C c := by
  ext n
  by_cases hn : n=0 <;> simp [iteratedDeriv_const, coeff_C, hn]

@[simp] theorem diskTaylor_id : diskTaylor id = X := by
  ext n
  by_cases hn : n=1 <;> by_cases h₀ : n=0 <;> simp_all [iteratedDeriv_id, coeff_X]

theorem diskTaylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    diskTaylor (f+g) = diskTaylor f + diskTaylor g := by
  ext n
  simp [iteratedDeriv_add hf.contDiffAt hg.contDiffAt, mul_add]

theorem diskTaylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    diskTaylor (f-g) = diskTaylor f - diskTaylor g := by
  ext n
  simp [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, mul_sub]

theorem diskTaylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    diskTaylor (f*g) = diskTaylor f * diskTaylor g := by
  ext n
  simp only [coeff_diskTaylor, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem diskTaylor_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    diskTaylor (f^n) = diskTaylor f^n := by
  induction n with
  | zero => simp only [pow_zero]; exact (diskTaylor_const 1).trans (map_one _)
  | succ n ih => rw [pow_succ, diskTaylor_mul (hf.pow n) hf, ih, pow_succ]

theorem diskTaylor_deriv (f : ℂ → ℂ) :
    diskTaylor (deriv f) = PowerSeries.derivative ℂ (diskTaylor f) := by
  ext n
  rw [coeff_derivative, coeff_diskTaylor, coeff_diskTaylor, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero]

/-- Vanishing of the first m Taylor coefficients yields the needed analytic factor at zero. -/
theorem analytic_factor_of_coeff_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (m : ℕ) (hm : ∀ i < m, coeff i (diskTaylor f) = 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ z in 𝓝 0, f z = z^m * u z := by
  obtain ⟨u, hu, he⟩ := hf.exists_eventuallyEq_sum_add_pow_mul m
  have hd (i) (hi : i < m) : iteratedDeriv i f 0 = 0 := by
    simpa [Nat.factorial_ne_zero] using hm i hi
  refine ⟨u,hu,?_⟩
  filter_upwards [he] with z hz
  rw [hz, Finset.sum_eq_zero (fun i hi => by rw [hd i (Finset.mem_range.mp hi), smul_zero]), zero_add, smul_eq_mul]
end OMA.A366417

namespace OMA.A366417
open Filter Function PowerSeries Complex UpperHalfPlane
open scoped Topology Manifold Real


/-- A convergent integral expansion supplies its holomorphic disk function,
including its value and every Taylor coefficient at the cusp. -/
theorem disk_model_of_q_expansion (G : ℍ → ℂ) (c : ℕ → ℤ)
    (hs : ∀ z : ℍ, HasSum (fun n => (c n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (G z)) :
    ∃ g : ℂ → ℂ, (∀ q : ℂ, ‖q‖ < 1 → AnalyticAt ℂ g q) ∧
      (∀ z : ℍ, g ((Function.Periodic.qParam 1) z) = G z) ∧ diskTaylor g = PowerSeries.map (Int.castRingHom ℂ) (.mk c) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))
  have hrad : 1 ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · exact bot_le
    lift r to NNReal using hr.ne_top
    let q : ℂ := r
    have hq : ‖q‖ < 1 := by simpa [q] using hr
    have hq' : q ≠ 0 := by dsimp [q]; exact_mod_cast hr'
    let z : ℍ := ⟨Periodic.invQParam 1 q, Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq'⟩
    have hz : (Function.Periodic.qParam 1) z = q := Periodic.qParam_right_inv one_ne_zero hq'
    have hh := (hs z).summable.norm
    rw [hz] at hh
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [p, q, FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul] using hh
  have hm := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  refine ⟨p.sum,?_,?_,?_⟩
  · intro q hq
    apply hm.analyticAt_of_mem
    apply Metric.eball_subset_eball hrad
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hq
  · intro z
    simpa [FormalMultilinearSeries.sum,p,FormalMultilinearSeries.ofScalars_apply_eq,mul_comm] using (hs z).tsum_eq
  · ext n
    have eq := hm.hasFPowerSeriesAt.eq_formalMultilinearSeries hm.hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt
    have e := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n) eq
    simpa [p,coeff_diskTaylor,coeff_map,FormalMultilinearSeries.coeff_ofScalars,div_eq_mul_inv,mul_comm] using e.symm

/-- Inflation of Fourier expansions from q to q^11. -/
theorem hasSum_scaled_eleven {a : ℕ → ℂ} {q g : ℂ}
    (h : HasSum (fun n => a n • (q^11)^n) g) :
    HasSum (fun n => (if 11 ∣ n then a (n/11) else 0) • q^n) g := by
  let ι (n : ℕ) := 11*n
  have hi : Injective ι := fun m n h => by dsimp [ι] at h; omega
  apply (hi.hasSum_iff (fun x hx => ?_)).mp
  · simpa [ι,comp_def,pow_mul] using h
  · have hn : ¬ 11 ∣ x := fun ⟨k,hk⟩ => hx ⟨k,hk.symm⟩
    simp [hn]

theorem qparam_chain (g : ℂ → ℂ) (G : ℍ → ℂ) (z : ℍ)
    (h : DifferentiableAt ℂ g ((Function.Periodic.qParam 1) z)) (he : ∀ t : ℍ, G t = g ((Function.Periodic.qParam 1) t)) :
    Derivative.normalizedDerivOfComplex G z = ((Function.Periodic.qParam 1) z) * deriv g ((Function.Periodic.qParam 1) z) := by
  have hq : HasDerivAt ((Function.Periodic.qParam 1)) ((2*(Real.pi:ℂ)*Complex.I)*((Function.Periodic.qParam 1) z)) (z:ℂ) := by
    change HasDerivAt (fun w : ℂ => cexp (2*(Real.pi:ℂ)*Complex.I*w/(1:ℝ))) _ _
    simpa [Periodic.qParam,mul_comm,mul_left_comm,mul_assoc] using
      (((hasDerivAt_id (z:ℂ)).const_mul (2*(Real.pi:ℂ)*Complex.I)).cexp)
  have eq : G ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] g ∘ (Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa only [comp_apply,ofComplex_apply_of_im_pos hw] using he ⟨w,hw⟩
  rw [Derivative.normalizedDerivOfComplex, eq.deriv_eq, (h.hasDerivAt.comp (z:ℂ) hq).deriv]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero] <;> ring

theorem mdiff_of_disk_model {G : ℍ → ℂ} {g : ℂ → ℂ}
    (h : ∀ q : ℂ, ‖q‖ < 1 → AnalyticAt ℂ g q) (he : ∀ z : ℍ, g ((Function.Periodic.qParam 1) z) = G z) : MDiff G := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have eq : G ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] g ∘ (Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa only [comp_apply,ofComplex_apply_of_im_pos hw] using (he ⟨w,hw⟩).symm
  apply DifferentiableAt.congr_of_eventuallyEq _ eq
  exact (h _ (Periodic.norm_qParam_lt_one one_pos z.im_pos)).differentiableAt.comp _
    (by unfold Periodic.qParam; fun_prop)

end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Complex EisensteinSeries ModularForm PowerSeries
open scoped Topology Real


theorem qparam_eleven (t : ℍ) : (Function.Periodic.qParam 1) (scaleEleven t) = ((Function.Periodic.qParam 1) t)^11 := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  change 2*↑Real.pi*I*(11*(t:ℂ))/(1:ℝ) = _
  push_cast
  ring

theorem etaSeries_value (t : ℍ) : complexEtaSeries ((Function.Periodic.qParam 1) t) = newform t := by
  have lead : (Function.Periodic.qParam 1) t = (Periodic.qParam 24 t)^2 * (Periodic.qParam 24 (scaleEleven t))^2 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    change _ = _+_*(2*↑Real.pi*I*(11*(t:ℂ))/(24:ℝ))
    push_cast
    ring
  simp only [newform,etaSquare,ModularForm.eta,eta_q,qparam_eleven,complexEtaSeries,eulerFunction,mul_pow]
  nth_rw 1 [lead]
  ring

theorem newform_expansion (a : ℕ → ℤ)
    (h : ∀ n, iteratedDeriv n complexEtaSeries 0 = n.factorial * (a n : ℂ)) (z : ℍ) :
    HasSum (fun n => (a n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (newform z) := by
  rw [← etaSeries_value]
  have hq : (Function.Periodic.qParam 1) z ∈ Metric.ball (0:ℂ) 1 := by simpa using Periodic.norm_qParam_lt_one one_pos z.im_pos
  apply (Complex.hasSum_taylorSeries_on_ball complexEtaSeries_differentiable hq).congr_fun
  intro n
  simp [h,smul_eq_mul,Nat.factorial_ne_zero,mul_comm,mul_left_comm,mul_assoc]

def e2c (n : ℕ) : ℤ := (if n=0 then 1 else 0) - 24*divisorCoeff 1 n
def e4c (n : ℕ) : ℤ := (if n=0 then 1 else 0) + 240*divisorCoeff 3 n

lemma E2_expansion (z : ℍ) :
    HasSum (fun n => (e2c n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (E2 z) := by
  apply (hasSum_qExpansion_E2 (z := z)).congr_fun
  intro n
  by_cases hn : n=0 <;> simp [e2c,divisorCoeff,hn,Periodic.qParam]

lemma E4_expansion (z : ℍ) :
    HasSum (fun n => (e4c n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (E₄ z) := by
  apply (ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z).congr_fun
  intro n
  rw [E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2,rfl⟩ n]
  by_cases hn : n=0 <;>
    norm_num [e4c,divisorCoeff,hn, show bernoulli 4 = -1/30 by decide +kernel,smul_eq_mul]

theorem level_expansions (a : ℕ → ℤ) (z : ℍ)
    (hf : HasSum (fun n => (a n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (newform z)) :
    HasSum (fun n => (numeratorCoeff a n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (numeratorForm z) ∧
    HasSum (fun n => (eisensteinCoeff n : ℂ) • ((Function.Periodic.qParam 1) z)^n) (quarticEisenstein z) := by
  have s2 := E2_expansion (scaleEleven z)
  have s4 := E4_expansion (scaleEleven z)
  rw [qparam_eleven] at s2 s4
  have t2 := hasSum_scaled_eleven s2
  have t4 := hasSum_scaled_eleven s4
  constructor
  · change HasSum _ ((11*E2 (scaleEleven z)-E2 z-44*newform z)/2)
    apply ((((t2.mul_left 11).sub (E2_expansion z)).sub (hf.mul_left 44)).mul_right (2:ℂ)⁻¹).congr_fun
    intro n
    by_cases hn : n=0
    · subst n; simp [numeratorCoeff,divisorCoeff,inflatedDivisorCoeff,e2c,smul_eq_mul]; ring
    by_cases hd : 11 ∣ n
    · have hz : n/11 ≠ 0 := fun hh => hn (by omega)
      simp [numeratorCoeff,divisorCoeff,inflatedDivisorCoeff,e2c,hn,hz,hd,smul_eq_mul]
      ring
    · simp [numeratorCoeff,divisorCoeff,inflatedDivisorCoeff,e2c,hn,hd,smul_eq_mul]
      ring
  · apply ((E4_expansion z).add (t4.mul_left 121)).congr_fun
    intro n
    by_cases hn : n=0
    · subst n; norm_num [eisensteinCoeff,divisorCoeff,inflatedDivisorCoeff,e4c]
    by_cases hd : 11 ∣ n
    · have hz : n/11 ≠ 0 := fun hh => hn (by omega)
      simp [eisensteinCoeff,divisorCoeff,inflatedDivisorCoeff,e4c,hn,hz,hd,smul_eq_mul]
      ring
    · simp [eisensteinCoeff,divisorCoeff,inflatedDivisorCoeff,e4c,hn,hd,smul_eq_mul] <;> ring
end OMA.A366417

namespace OMA.A366417
open PowerSeries

/-- Polynomial differential expressions in f, H and the weight-four numerator. -/
inductive JetFormula where
  | f | H | E | q
  | c (r : ℤ)
  | add (u v : JetFormula)
  | sub (u v : JetFormula)
  | mul (u v : JetFormula)
  | deriv (u : JetFormula)
  deriving Inhabited

namespace JetFormula
instance : Add JetFormula := ⟨.add⟩
instance : Sub JetFormula := ⟨.sub⟩
instance : Mul JetFormula := ⟨.mul⟩
instance (n : ℕ) : OfNat JetFormula n := ⟨.c n⟩
def pow : JetFormula → ℕ → JetFormula
  | _,0 => .c 1
  | u,n+1 => (pow u n)*u
instance : HPow JetFormula ℕ JetFormula := ⟨pow⟩

def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), a i*b (n-i)

def jet (f₀ H₀ E₀ : ℕ → ℤ) : JetFormula → ℕ → ℤ
  | .f => f₀
  | .H => H₀
  | .E => E₀
  | .q => fun n => if n=1 then 1 else 0
  | .c b => fun n => if n=0 then b else 0
  | .add u v => fun n => jet f₀ H₀ E₀ u n + jet f₀ H₀ E₀ v n
  | .sub u v => fun n => jet f₀ H₀ E₀ u n - jet f₀ H₀ E₀ v n
  | .mul u v => conv (jet f₀ H₀ E₀ u) (jet f₀ H₀ E₀ v)
  | .deriv u => fun n => jet f₀ H₀ E₀ u (n+1)*(n+1)

noncomputable def eval (F A B : PowerSeries ℤ) : JetFormula → PowerSeries ℤ
  | .f => F
  | .H => A
  | .E => B
  | .q => X
  | .c b => C b
  | .add u v => eval F A B u + eval F A B v
  | .sub u v => eval F A B u - eval F A B v
  | .mul u v => eval F A B u * eval F A B v
  | .deriv u => derivative ℤ (eval F A B u)

theorem coeff_eval (F A B : PowerSeries ℤ) (u : JetFormula) (n : ℕ) :
    coeff n (eval F A B u) =
      jet (fun i => coeff i F) (fun i => coeff i A) (fun i => coeff i B) u n := by
  induction u generalizing n with
  | f | H | E => rfl
  | q => simp [eval,jet,coeff_X]
  | c b => exact coeff_C n b
  | add x y hx hy => simp [eval,jet,hx,hy]
  | sub x y hx hy => simp [eval,jet,hx,hy]
  | mul x y hx hy =>
    simp [eval, jet, conv, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hx, hy]
  | deriv x hx => simp [eval,jet,coeff_derivative,hx]

theorem eval_pow (F A B : PowerSeries ℤ) (u : JetFormula) (n : ℕ) :
    eval F A B (u^n) = (eval F A B u)^n := by
  induction n with
  | zero => exact map_one _
  | succ k ih => change eval F A B (u^k) * eval F A B u = _; rw [ih,pow_succ]

def weightFour := 122*H^2 + 3640*H*f + 17000*f^2 - 25*E
def differential := H * deriv f - f * deriv H
def quartic := 25*(q*differential)^2 - f^2 * (H^4+20*f*H^3-2200*f^2*H^2-83500*f^3*H-795000*f^4)
end JetFormula
end OMA.A366417

namespace OMA.A366417.JetFormula
open PowerSeries

def derivativeDepth : JetFormula → ℕ
  | f | H | E | q | c _ => 0
  | add x y | sub x y | mul x y => max x.derivativeDepth y.derivativeDepth
  | deriv x => x.derivativeDepth+1

theorem jet_agrees {a b c a' b' c' : ℕ → ℤ} (u : JetFormula) (n : ℕ)
    (h : ∀ i ≤ n + u.derivativeDepth, a i = a' i ∧ b i = b' i ∧ c i = c' i) :
    jet a b c u n = jet a' b' c' u n := by
  induction u generalizing n with
  | f => exact (h n (by simp [derivativeDepth])).1
  | H => exact (h n (by simp [derivativeDepth])).2.1
  | E => exact (h n (by simp [derivativeDepth])).2.2
  | q | c _ => rfl
  | add x y hx hy | sub x y hx hy =>
    simp only [jet]
    congr 1
    · exact hx n (fun i hi => h i (by simp only [derivativeDepth]; omega))
    · exact hy n (fun i hi => h i (by simp only [derivativeDepth]; omega))
  | mul x y hx hy =>
    simp only [jet,conv]
    apply Finset.sum_congr rfl
    intro i hi
    have hii := Finset.mem_range.mp hi
    congr 1
    · exact hx i (fun j hj => h j (by simp only [derivativeDepth]; omega))
    · exact hy (n-i) (fun j hj => h j (by simp only [derivativeDepth]; omega))
  | deriv x hx =>
    simp only [jet]
    rw [hx (n+1) (fun i hi => h i (by simp only [derivativeDepth]; omega))]

def firstEta (n : ℕ) : ℤ := [0,1,-2,-1,2,1,2,-2][n]?.getD 0
def firstH (n : ℕ) : ℤ := [5,-10,80,70,40,50,100,140][n]?.getD 0
def firstE (n : ℕ) : ℤ := [122,240,2160,6720,17520,30240,60480,82560][n]?.getD 0

set_option maxRecDepth 10000 in
theorem finite_weightFour (n : Fin 3) : jet firstEta firstH firstE weightFour n = 0 := by
  revert n; decide +kernel

set_option maxRecDepth 10000 in
theorem finite_quartic (n : Fin 7) : jet firstEta firstH firstE quartic n = 0 := by
  revert n; decide +kernel

theorem first_eisenstein_data (n : Fin 8) :
    numeratorCoeff firstEta n = firstH n ∧ eisensteinCoeff n = firstE n := by
  revert n; decide +kernel

theorem finite_vanishing {F A B : PowerSeries ℤ}
    (h : ∀ i < 8, coeff i F = firstEta i ∧ coeff i A = firstH i ∧ coeff i B = firstE i) :
    (∀ i < 3, coeff i (eval F A B weightFour) = 0) ∧
    (∀ i < 7, coeff i (eval F A B quartic) = 0) := by
  constructor
  · intro i hi
    rw [coeff_eval, jet_agrees weightFour i (fun j hj => h j (by change j ≤ i+0 at hj; omega))]
    exact finite_weightFour ⟨i,hi⟩
  · intro i hi
    rw [coeff_eval, jet_agrees quartic i (fun j hj => h j (by change j ≤ i+1 at hj; omega))]
    exact finite_quartic ⟨i,hi⟩
end OMA.A366417.JetFormula

namespace OMA.A366417.JetFormula
open PowerSeries

noncomputable def analyticEval (f h e : ℂ → ℂ) : JetFormula → ℂ → ℂ
  | .f => f
  | .H => h
  | .E => e
  | .q => id
  | .c n => fun _ => n
  | .add x y => analyticEval f h e x + analyticEval f h e y
  | .sub x y => analyticEval f h e x - analyticEval f h e y
  | .mul x y => analyticEval f h e x * analyticEval f h e y
  | .deriv x => _root_.deriv (analyticEval f h e x)

theorem analyticEval_analytic {f h e : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q)
    (hh : AnalyticAt ℂ h q) (he : AnalyticAt ℂ e q) (u : JetFormula) :
    AnalyticAt ℂ (analyticEval f h e u) q := by
  induction u with
  | f => exact hf
  | H => exact hh
  | E => exact he
  | q => exact analyticAt_id
  | c _ => exact analyticAt_const
  | add _ _ hx hy => exact hx.add hy
  | sub _ _ hx hy => exact hx.sub hy
  | mul _ _ hx hy => exact hx.mul hy
  | deriv x hx => exact hx.deriv

theorem diskTaylor_eval {f h e : ℂ → ℂ} {F A B : PowerSeries ℤ}
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) (he : AnalyticAt ℂ e 0)
    (tf : diskTaylor f = PowerSeries.map (Int.castRingHom ℂ) F)
    (th : diskTaylor h = PowerSeries.map (Int.castRingHom ℂ) A)
    (te : diskTaylor e = PowerSeries.map (Int.castRingHom ℂ) B) (u : JetFormula) :
    diskTaylor (analyticEval f h e u) = PowerSeries.map (Int.castRingHom ℂ) (eval F A B u) := by
  have ha := analyticEval_analytic hf hh he
  induction u with
  | f => exact tf
  | H => exact th
  | E => exact te
  | q => simp [analyticEval,eval]
  | c b => simp [analyticEval,eval]
  | add x y hx hy => simp only [analyticEval,eval,diskTaylor_add (ha x) (ha y),hx,hy,map_add]
  | sub x y hx hy => simp only [analyticEval,eval,diskTaylor_sub (ha x) (ha y),hx,hy,map_sub]
  | mul x y hx hy => simp only [analyticEval,eval,diskTaylor_mul (ha x) (ha y),hx,hy,map_mul]
  | deriv x hx =>
    simp only [analyticEval,eval,diskTaylor_deriv,hx]
    ext n
    simp [coeff_derivative,coeff_map]

@[simp] theorem analyticEval_pow (f h e : ℂ → ℂ) (u : JetFormula) (n : ℕ) :
    analyticEval f h e (u^n) = (analyticEval f h e u)^n := by
  induction n with
  | zero => rw [pow_zero]; funext z; change ((1:ℤ):ℂ) = 1; norm_num
  | succ n ih => change analyticEval f h e (u^n) * _ = _; rw [ih,pow_succ]

end OMA.A366417.JetFormula

namespace OMA.A366417.JetFormula
open PowerSeries

theorem eval_number (f h e : PowerSeries ℤ) (n : ℕ) :
    eval f h e (OfNat.ofNat n) = (n : PowerSeries ℤ) := by
  change C ((n:ℤ)) = _
  simp

theorem analyticEval_number (f h e : ℂ → ℂ) (n : ℕ) :
    analyticEval f h e (OfNat.ofNat n) = (n : ℂ → ℂ) := by
  funext q
  change ((n:ℤ):ℂ) = _
  simp

@[simp] theorem eval_add (f h e : PowerSeries ℤ) (x y : JetFormula) :
    eval f h e (x+y) = eval f h e x+eval f h e y := rfl
@[simp] theorem eval_sub (f h e : PowerSeries ℤ) (x y : JetFormula) :
    eval f h e (x-y) = eval f h e x-eval f h e y := rfl
@[simp] theorem eval_mul (f h e : PowerSeries ℤ) (x y : JetFormula) :
    eval f h e (x*y) = eval f h e x*eval f h e y := rfl
@[simp] theorem analyticEval_add (f h e : ℂ → ℂ) (x y : JetFormula) :
    analyticEval f h e (x+y) = analyticEval f h e x+analyticEval f h e y := rfl
@[simp] theorem analyticEval_sub (f h e : ℂ → ℂ) (x y : JetFormula) :
    analyticEval f h e (x-y) = analyticEval f h e x-analyticEval f h e y := rfl
@[simp] theorem analyticEval_mul (f h e : ℂ → ℂ) (x y : JetFormula) :
    analyticEval f h e (x*y) = analyticEval f h e x*analyticEval f h e y := rfl

theorem eval_weightFour (f h e : PowerSeries ℤ) :
    eval f h e weightFour = weightFourResidual f h e := by
  simp only [weightFour,eval_add,eval_sub,eval_mul,eval_pow,eval_number,eval,weightFourResidual]
  norm_num [map_ofNat]
theorem eval_quartic (f h e : PowerSeries ℤ) :
    eval f h e quartic = quarticResidual X f h (derivative ℤ f) (derivative ℤ h) := by
  simp only [quartic,differential,eval_add,eval_sub,eval_mul,eval_pow,eval_number,eval,quarticResidual]
  norm_num [map_ofNat]

theorem analyticEval_weightFour (f h e : ℂ → ℂ) (q : ℂ) :
    analyticEval f h e weightFour q = weightFourResidual (f q) (h q) (e q) := by
  simp only [weightFour,analyticEval_add,analyticEval_sub,analyticEval_mul,analyticEval_pow,
    analyticEval_number,analyticEval,weightFourResidual,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.natCast_apply,Nat.cast_ofNat]
  norm_num
theorem analyticEval_quartic (f h e : ℂ → ℂ) (q : ℂ) :
    analyticEval f h e quartic q = quarticResidual q (f q) (h q) (_root_.deriv f q) (_root_.deriv h q) := by
  simp only [quartic,differential,analyticEval_add,analyticEval_sub,analyticEval_mul,analyticEval_pow,
    analyticEval_number,analyticEval,quarticResidual,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.natCast_apply,Nat.cast_ofNat,id_eq]
  norm_num

end OMA.A366417.JetFormula

namespace OMA.A366417
open UpperHalfPlane Function Filter PowerSeries
open scoped Topology Manifold MatrixGroups

/-- An invariant holomorphic ratio vanishes if its integral numerator has one
more zero at the cusp than its denominator. -/
theorem cusp_identity (G : ℍ → ℂ) (r U : ℂ → ℂ) (k : ℕ) (c : ℂ) (hc : c ≠ 0)
    (hhol : MDiff G)
    (hΓ : ∀ (g : SL(2,ℤ)), g ∈ CongruenceSubgroup.Gamma0 11 → ∀ z, G (g • z) = G z)
    (hW : ∀ z, G (ModularGroup.S • scaleEleven z) = G z)
    (hU : ContinuousAt U 0) (hU₀ : U 0 = 1) (hr : AnalyticAt ℂ r 0)
    (hvan : ∀ n < k+1, coeff n (diskTaylor r) = 0)
    (he : ∀ z : ℍ, let q := Periodic.qParam 1 z; G z = c*r q/(q*U q)^k) :
    diskTaylor r = 0 := by
  obtain ⟨u,hu,hfac⟩ := analytic_factor_of_coeff_vanish hr (k+1) hvan
  let q (z : ℍ) := Periodic.qParam 1 z
  have ht : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hU' : U 0 ≠ 0 := hU₀ ▸ one_ne_zero
  have hu' : Tendsto (fun w : ℂ => c*w*u w/(U w)^k) (𝓝 0) (𝓝 0) := by
    have H : ContinuousAt (fun w : ℂ => c*w*u w/(U w)^k) 0 :=
      ((continuousAt_const.mul continuousAt_id).mul hu.continuousAt).div (hU.pow k) (pow_ne_zero _ hU')
    simpa using H.tendsto
  have hlim : Tendsto G atImInfty (𝓝 0) := by
    apply (hu'.comp ht).congr'
    filter_upwards [ht.eventually hfac] with z hz
    have hn : q z ≠ 0 := Periodic.qParam_ne_zero _
    rw [he]; change c*q z*u (q z)/U (q z)^k = c*r (q z)/(q z*U (q z))^k
    rw [hz, pow_succ,mul_pow,div_mul_eq_div_div]
    field_simp [hn]
    <;> ring
  have hzero := zero_of_fricke_invariant G hhol hΓ hW hlim
  have heq : r =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one, hU.eventually_ne hU',
      hfac] with w hw hUw hfw
    rcases eq_or_ne w 0 with rfl | hwn
    · simp [hfw]
    have hnorm : ‖w‖ < 1 := by simpa using hw
    let z : ℍ := ⟨Periodic.invQParam 1 w,Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hwn⟩
    have hz : Periodic.qParam 1 z = w := Periodic.qParam_right_inv one_ne_zero hwn
    have h := he z
    rw [hzero,Pi.zero_apply,hz] at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right
        (pow_ne_zero _ (mul_ne_zero hwn hUw)))).resolve_left hc
  rw [diskTaylor_congr heq,diskTaylor_const,map_zero]
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Complex ModularForm Function Filter CongruenceSubgroup Derivative
open scoped MatrixGroups Real Topology Manifold

/-- Differentiate a weight-zero functional equation directly in the complex coordinate. -/
theorem invariant_derivative {T : ℍ → ℂ} (ht : MDiff T) {m : ℍ → ℍ} (z : ℍ) {b : ℂ}
    (he : ∀ t, T (m t) = T t) (hm : HasDerivAt (fun w : ℂ => (m (ofComplex w) : ℂ)) b (z:ℂ)) :
    normalizedDerivOfComplex T (m z) * b = normalizedDerivOfComplex T z := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (ht (m z))).hasDerivAt
  have h' : HasDerivAt (T ∘ ofComplex) (deriv (T ∘ ofComplex) (m z))
      ((fun w : ℂ => (m (ofComplex w) : ℂ)) (z:ℂ)) := by simpa only [ofComplex_apply] using h
  have F := h'.comp (z:ℂ) hm
  have eq : ((T ∘ ofComplex) ∘ (fun w : ℂ => (m (ofComplex w) : ℂ))) = T ∘ ofComplex := by
    funext w
    simp [comp_apply,he]
  rw [eq] at F
  unfold normalizedDerivOfComplex
  rw [F.deriv]
  ring

theorem fricke_hasDerivAt (z : ℍ) : HasDerivAt (fun w : ℂ => (fricke (ofComplex w):ℂ))
    (1/(11*(z:ℂ)^2)) (z:ℂ) := by
  have hn : (11*(z:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) z.ne_zero
  have h := (((hasDerivAt_id (z:ℂ)).const_mul 11).inv hn).neg
  convert! h.congr_of_eventuallyEq _ using 1
  · simp only [id_eq]
    field_simp [z.ne_zero] <;> ring
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [fricke,modular_S_smul,ofComplex_apply_of_im_pos hw]
    change (-(11*w))⁻¹ = -(11*w)⁻¹
    exact inv_neg

theorem T_ratio (z : ℍ) : frickeT z = numeratorForm z/(5*newform z) := by
  unfold frickeT numeratorForm
  field_simp [newform_ne_zero]
  ring

noncomputable def weightFourDifference (z : ℍ) : ℂ :=
  122*(frickeT z)^2+728*frickeT z+680-quarticEisenstein z/(newform z)^2
noncomputable def quarticDifference (z : ℍ) : ℂ :=
  (frickeV z)^2-((frickeT z)^4+4*(frickeT z)^3-88*(frickeT z)^2-668*frickeT z-1272)

theorem differences_holomorphic (hf : MDiff newform) (hh : MDiff numeratorForm)
    (he : MDiff quarticEisenstein) :
    MDiff weightFourDifference ∧ MDiff quarticDifference := by
  have ht : MDiff frickeT := by
    rw [funext T_ratio]
    exact hh.div (mdifferentiable_const.mul hf) (fun z => mul_ne_zero (by norm_num) (newform_ne_zero z))
  have hv : MDiff frickeV := (normalizedDerivOfComplex_mdifferentiable ht).neg.div hf newform_ne_zero
  constructor
  · unfold weightFourDifference
    exact (((mdifferentiable_const.mul (ht.pow 2)).add (mdifferentiable_const.mul ht)).add
      mdifferentiable_const).sub (he.div (hf.pow 2) (fun z => pow_ne_zero _ (newform_ne_zero z)))
  · unfold quarticDifference
    exact (hv.pow 2).sub (((((ht.pow 4).add (mdifferentiable_const.mul (ht.pow 3))).sub
      (mdifferentiable_const.mul (ht.pow 2))).sub (mdifferentiable_const.mul ht)).sub mdifferentiable_const)

theorem differences_invariant (ht : MDiff frickeT) :
    (∀ (g : SL(2,ℤ)), g ∈ Gamma0 11 → ∀ z, weightFourDifference (g • z) = weightFourDifference z ∧
      quarticDifference (g • z) = quarticDifference z) ∧
    (∀ z, weightFourDifference (fricke z) = weightFourDifference z ∧ quarticDifference (fricke z) = quarticDifference z) := by
  constructor
  · intro g hg z
    have hT (t : ℍ) : frickeT (g • t) = frickeT t := by
      obtain ⟨hf,ha,_⟩ := form_transformations g hg t
      simp only [frickeT,hf,ha]
      rw [mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ t))]
    have hslash : frickeT ∣[(0:ℤ)] g = frickeT := by
      funext t
      simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using hT t
    have hd := congrFun (normalizedDerivOfComplex_SL_slash (k := 0) ht (γ := g)) z
    rw [hslash] at hd
    have hD : normalizedDerivOfComplex frickeT (g • z) * (1/(denom g z)^2) =
        normalizedDerivOfComplex frickeT z := by
      simpa only [Pi.sub_apply, SL_slash_apply, Int.cast_zero, zero_mul,sub_zero,zero_add,
        _root_.zpow_neg,zpow_ofNat,one_div] using hd.symm
    obtain ⟨hf,_,he⟩ := form_transformations g hg z
    have hV : frickeV (g • z) = frickeV z := by
      simp only [frickeV,hf]
      rw [← hD]
      field_simp [denom_ne_zero _ z,newform_ne_zero z] <;> ring
    simp only [weightFourDifference,quarticDifference,hV,hT,he,hf]
    constructor
    · field_simp [denom_ne_zero _ z,newform_ne_zero z] <;> ring
    · trivial
  · intro z
    have hT (t : ℍ) : frickeT (fricke t) = frickeT t := by
      obtain ⟨hf,ha,_⟩ := fricke_transformations t
      simp only [frickeT,hf,ha]
      rw [mul_div_mul_left _ _ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ t.ne_zero)))]
    have hD := invariant_derivative ht z hT (fricke_hasDerivAt z)
    obtain ⟨hf,_,he⟩ := fricke_transformations z
    have hV : frickeV (fricke z) = -frickeV z := by
      simp only [frickeV,hf]
      rw [← hD]
      field_simp [z.ne_zero,newform_ne_zero z] <;> ring
    simp only [weightFourDifference,quarticDifference,hV,hT,he,hf]
    constructor
    · field_simp [z.ne_zero,newform_ne_zero z] <;> ring
    · ring

end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Filter PowerSeries JetFormula Derivative
open scoped Topology Manifold

noncomputable def etaUnit (q : ℂ) := (eulerFunction q)^2*(eulerFunction (q^11))^2
theorem eta_factorization (q : ℂ) : complexEtaSeries q = q*etaUnit q := by
  unfold complexEtaSeries etaUnit; ring

theorem etaUnit_cont : ContinuousAt etaUnit 0 := by
  have h : ContinuousAt eulerFunction 0 := ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
    (Metric.ball_mem_nhds _ zero_lt_one)
  exact (h.pow 2).mul ((h.comp_of_eq (continuousAt_id.pow 11) (by simp)).pow 2)

theorem etaUnit_zero : etaUnit 0 = 1 := by simp [etaUnit,eulerFunction]

theorem integral_level_identities {F A B : PowerSeries ℤ} (a : ℕ → ℤ)
    (ha : ∀ n, iteratedDeriv n complexEtaSeries 0 = n.factorial*(a n : ℂ))
    (hF : F = .mk a) (hA : A = .mk (numeratorCoeff a)) (hB : B = .mk eisensteinCoeff)
    (hsmall : ∀ i < 8, coeff i F = firstEta i ∧ coeff i A = firstH i ∧ coeff i B = firstE i) :
    weightFourResidual F A B = 0 ∧ quarticResidual X F A (derivative ℤ F) (derivative ℤ A) = 0 := by
  let q (z : ℍ) := Periodic.qParam 1 z
  let f := complexEtaSeries
  have hf (x : ℂ) (hx : ‖x‖ < 1) : AnalyticAt ℂ f x :=
    complexEtaSeries_differentiable.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hx))
  have hvf (z : ℍ) : f (q z) = newform z := etaSeries_value z
  have ft : diskTaylor f = PowerSeries.map (Int.castRingHom ℂ) F := by
    ext n
    simp [hF, f, coeff_diskTaylor, coeff_map, ha, Nat.factorial_ne_zero]
  have hs (z : ℍ) := level_expansions a z (newform_expansion a ha z)
  obtain ⟨h,hh,hvh,ht⟩ := disk_model_of_q_expansion numeratorForm (numeratorCoeff a) (fun z => (hs z).1)
  obtain ⟨e,he,hve,et⟩ := disk_model_of_q_expansion quarticEisenstein eisensteinCoeff (fun z => (hs z).2)
  rw [← hA] at ht
  rw [← hB] at et
  have hn := newform_ne_zero
  have hf' := mdiff_of_disk_model hf hvf
  have hh' := mdiff_of_disk_model hh hvh
  have he' := mdiff_of_disk_model he hve
  have hT : MDiff frickeT := by
    rw [funext T_ratio]
    exact hh'.div (mdifferentiable_const.mul hf') (fun z => mul_ne_zero (by norm_num) (hn z))
  have hol := differences_holomorphic hf' hh' he'
  have hinv := differences_invariant hT
  have hq (z : ℍ) : ‖q z‖ < 1 := Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hfn (z : ℍ) : f (q z) ≠ 0 := hvf z ▸ hn z
  have vT (z : ℍ) : frickeT z = h (q z)/(5*f (q z)) := by
    rw [T_ratio, hvf, hvh]
  have vV (z : ℍ) : frickeV z = q z*(h (q z)*_root_.deriv f (q z)-f (q z)*_root_.deriv h (q z))/(5*f (q z)^3) := by
    let g := fun w : ℂ => h w/(5*f w)
    have hhD := (hh _ (hq z)).differentiableAt.hasDerivAt
    have hfD := (hf _ (hq z)).differentiableAt.hasDerivAt
    have hg := hhD.div (hfD.const_mul 5) (mul_ne_zero (by norm_num) (hfn z))
    have hc := qparam_chain g frickeT z hg.differentiableAt vT
    change normalizedDerivOfComplex frickeT z = q z * _root_.deriv _ _ at hc
    rw [frickeV,hc,← hvf]
    change -(q z * _root_.deriv (h / (fun w => 5*f w)) (q z)) / f (q z) = _
    rw [hg.deriv]
    field_simp [hfn z]; ring
  have htaylor := diskTaylor_eval (hf 0 (by simp)) (hh 0 (by simp)) (he 0 (by simp)) ft ht et
  have ha0 := analyticEval_analytic (hf 0 (by simp)) (hh 0 (by simp)) (he 0 (by simp))
  have van := finite_vanishing hsmall
  have hvn (u : JetFormula) (k : ℕ) (hv : ∀ i < k, coeff i (eval F A B u) = 0) :
      ∀ i < k, coeff i (diskTaylor (analyticEval f h e u)) = 0 := by
    intro i hi
    simp [htaylor,coeff_map,hv i hi]
  have intzero (u : JetFormula) (hz : diskTaylor (analyticEval f h e u) = 0) : eval F A B u = 0 := by
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa [← htaylor] using hz
  constructor
  · rw [← eval_weightFour]
    apply intzero
    apply cusp_identity weightFourDifference _ etaUnit 2 (1/25) (by norm_num) hol.1
      (fun g hg z => (hinv.1 g hg z).1) (fun z => (hinv.2 z).1) etaUnit_cont etaUnit_zero
      (ha0 weightFour) (hvn weightFour 3 van.1)
    intro z
    change weightFourDifference z = _*analyticEval f h e weightFour (q z)/(_)^2
    rw [analyticEval_weightFour,← eta_factorization,weightFourDifference,vT,← hve,← hvf]
    change 122*(h (q z)/(5*f (q z)))^2+728*(h (q z)/(5*f (q z)))+680-e (q z)/f (q z)^2 =
      (1/25)*weightFourResidual (f (q z)) (h (q z)) (e (q z))/f (q z)^2
    unfold weightFourResidual
    field_simp [hfn z]; ring
  · rw [← eval_quartic]
    apply intzero
    apply cusp_identity quarticDifference _ etaUnit 6 (1/625) (by norm_num) hol.2
      (fun g hg z => (hinv.1 g hg z).2) (fun z => (hinv.2 z).2) etaUnit_cont etaUnit_zero
      (ha0 quartic) (hvn quartic 7 van.2)
    intro z
    change quarticDifference z = _*analyticEval f h e quartic (q z)/(_)^6
    rw [analyticEval_quartic,← eta_factorization,quarticDifference,vT,vV]
    unfold quarticResidual
    change _ = _/f (q z)^6
    field_simp [hfn z]; ring
end OMA.A366417

namespace OMA.A366417
open PowerSeries JetFormula Filter

theorem eta_initial_data (n : Fin 8) : coeffAt n = firstEta n := by
  change (Polynomial.X * _ : Polynomial ℤ).coeff n = _
  rw [etaCoefficients_correct]
  revert n
  decide +kernel

/-- At every prime the eta coefficient equals the trace on y²+y=x³−x². -/
theorem prime_trace : ∀ (p : ℕ) [NeZero p], p.Prime → coeffAt p = (p : ℤ) - (affineCount p : ℤ) := by
  have hid := integral_level_identities (F := etaSeries) (A := levelNumerator) (B := levelEisenstein)
      coeffAt (fun n => deriv_eta_of_stable_coeff n _ (by
        filter_upwards [eventually_ge_atTop n] with N hN
        exact (congrFun (etaCoefficients_correct N) n).trans
          ((etaCoefficients_stable n N hN).trans (congrFun (etaCoefficients_correct n) n).symm)))
      (by ext n; rw [etaSeries_coeff,coeff_mk]) rfl rfl (by
        intro i hi
        have hf := eta_initial_data ⟨i,hi⟩
        have hs := first_eisenstein_data ⟨i,hi⟩
        refine ⟨(etaSeries_coeff i).trans hf,?_,?_⟩
        · rw [levelNumerator,coeff_mk]
          simpa only [numeratorCoeff, hf] using hs.1
        · rw [levelEisenstein,coeff_mk]
          exact hs.2)
  exact original_of_level_identities hid.1 hid.2
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Complex ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups ModularForm Manifold Real Topology

/-- The eta product is holomorphic on the upper half-plane. -/
theorem newform_mdiff : MDiff newform :=
  mdiff_of_disk_model
    (fun x hx => complexEtaSeries_differentiable.analyticAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hx)))
    etaSeries_value

theorem iteratedDeriv_complexEtaSeries (n : ℕ) :
    iteratedDeriv n complexEtaSeries 0 = n.factorial * (coeffAt n : ℂ) :=
  deriv_eta_of_stable_coeff n _ (by
    filter_upwards [eventually_ge_atTop n] with N hN
    exact (congrFun (etaCoefficients_correct N) n).trans
      ((etaCoefficients_stable n N hN).trans (congrFun (etaCoefficients_correct n) n).symm))

theorem newform_hasSum (z : ℍ) :
    HasSum (fun n => (coeffAt n : ℂ) • (Periodic.qParam 1 z)^n) (newform z) :=
  newform_expansion coeffAt iteratedDeriv_complexEtaSeries z

section HeckePoints
variable (p : ℕ) [hp : Fact p.Prime]

theorem prime_cast_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
theorem prime_cast_ne_zero : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- The point `p z`. -/
noncomputable def stretch (z : ℍ) : ℍ :=
  ⟨(p : ℂ) * z, by
    have h := mul_pos (prime_cast_pos p) z.im_pos
    simpa [Complex.mul_im] using h⟩

/-- The point `(z + j) / p`. -/
noncomputable def shrink (j : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / p, by
    have h := div_pos z.im_pos (prime_cast_pos p)
    simpa [Complex.div_natCast_im] using h⟩

theorem stretch_coe (z : ℍ) : ((stretch p z : ℍ) : ℂ) = (p : ℂ) * z := rfl

theorem shrink_mul (j : ℕ) (z : ℍ) : ((shrink p j z : ℍ) : ℂ) * p = (z : ℂ) + j := by
  change ((z : ℂ) + j) / p * p = _
  field_simp [prime_cast_ne_zero p]

end HeckePoints

/-- Cross-multiplied form of the Moebius action. -/
theorem smul_cross (g : SL(2,ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) * ((g 1 0 : ℂ) * z + g 1 1) = (g 0 0 : ℂ) * z + g 0 1 := by
  have hd : ((g 1 0 : ℂ) * z + g 1 1) ≠ 0 := by
    have h := denom_ne_zero g z
    rwa [ModularGroup.denom_apply] at h
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
  exact div_mul_cancel₀ _ hd

/-- Transformation of the eta product under an explicit integer matrix of `Γ₀(11)`. -/
theorem newform_moebius (a b c d : ℤ) (hdet : a*d - b*c = 1) (hc : (11:ℤ) ∣ c) (w w' : ℍ)
    (φ : ℂ) (hφ : (c : ℂ) * w + d = φ) (h : (w' : ℂ) * φ = (a : ℂ) * w + b) :
    newform w' = φ^2 * newform w := by
  let γ : SL(2,ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have hγ : γ ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 11).mpr hc
  have hden : denom γ w = φ := by
    rw [ModularGroup.denom_apply, ← hφ]
    rfl
  have hd : φ ≠ 0 := hden ▸ denom_ne_zero γ w
  have hw : w' = γ • w := by
    ext1
    have h2 := smul_cross γ w
    have h3 : ((γ 1 0 : ℂ) * w + γ 1 1) = φ := hφ
    rw [h3] at h2
    have h4 : ((γ 0 0 : ℂ) * w + γ 0 1) = (a : ℂ) * w + b := rfl
    rw [h4, ← h] at h2
    exact (mul_right_cancel₀ hd h2).symm
  rw [hw, (form_transformations γ hγ w).1, hden]

theorem fricke_mul (z : ℍ) : ((fricke z : ℍ) : ℂ) * (11 * (z : ℂ)) = -1 := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [fricke, modular_S_smul, scaleEleven, coe_mk]
  field_simp

end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Complex ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups ModularForm Manifold Real Topology

section HeckeTerms
variable (p : ℕ) [hp : Fact p.Prime]

/-- A term of the Hecke sum, indexed by a vector of `𝔽_p²`. -/
noncomputable def heckeTerm (v : ZMod p × ZMod p) (z : ℍ) : ℂ :=
  if v.1 ≠ 0 then (p : ℂ)⁻¹ * newform (shrink p (v.2 / v.1).val z)
  else if v.2 ≠ 0 then (p : ℂ) * newform (stretch p z) else 0

theorem heckeTerm_of_ne (x y : ZMod p) (hx : x ≠ 0) (z : ℍ) :
    heckeTerm p (x, y) z = (p : ℂ)⁻¹ * newform (shrink p (y / x).val z) := by
  simp [heckeTerm, hx]

theorem heckeTerm_zero_ne (y : ZMod p) (hy : y ≠ 0) (z : ℍ) :
    heckeTerm p (0, y) z = (p : ℂ) * newform (stretch p z) := by
  simp [heckeTerm, hy]

theorem heckeTerm_zero_zero (z : ℍ) : heckeTerm p (0, 0) z = 0 := by
  simp [heckeTerm]

theorem eleven_dvd_of_mul (hp11 : p ≠ 11) {k : ℤ} (h : (11 : ℤ) ∣ (p : ℤ) * k) : (11 : ℤ) ∣ k := by
  have h11p : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rcases h11p.dvd_or_dvd h with h2 | h2
  · exfalso
    have h3 : (11 : ℕ) ∣ p := by exact_mod_cast h2
    exact hp11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).mp h3).symm
  · exact h2

theorem heckeTerm_smul (hp11 : p ≠ 11) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 11)
    (v : ZMod p × ZMod p) (z : ℍ) :
    heckeTerm p v (g • z) = denom g z ^ 2 *
      heckeTerm p (v.1 * ((g 0 0 : ℤ) : ZMod p) + v.2 * ((g 1 0 : ℤ) : ZMod p),
        v.1 * ((g 0 1 : ℤ) : ZMod p) + v.2 * ((g 1 1 : ℤ) : ZMod p)) z := by
  obtain ⟨x, y⟩ := v
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = g 0 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = g 0 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = g 1 0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = g 1 1 := ⟨_, rfl⟩
  have hdet : A * D - B * C = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    rw [hA, hB, hC, hD]
    exact h
  have h11 : (11 : ℤ) ∣ C := by
    rw [hC]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (Gamma0_mem.mp hg)
  have hdetp : (A : ZMod p) * D - B * C = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hdet
  have hgz : ((g • z : ℍ) : ℂ) * ((C : ℂ) * z + D) = (A : ℂ) * z + B := by
    rw [hA, hB, hC, hD]
    exact smul_cross g z
  have hden : denom g z = (C : ℂ) * z + D := by
    rw [hC, hD]
    exact ModularGroup.denom_apply g z
  have hp0 : (p : ℂ) ≠ 0 := prime_cast_ne_zero p
  rw [hden]
  change heckeTerm p (x, y) (g • z) = _ * heckeTerm p (x * ((g 0 0 : ℤ) : ZMod p) +
    y * ((g 1 0 : ℤ) : ZMod p), x * ((g 0 1 : ℤ) : ZMod p) + y * ((g 1 1 : ℤ) : ZMod p)) z
  rw [← hA, ← hB, ← hC, ← hD]
  obtain ⟨x', hx'⟩ : ∃ x' : ZMod p, x' = x * (A : ZMod p) + y * (C : ZMod p) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ZMod p, y' = x * (B : ZMod p) + y * (D : ZMod p) := ⟨_, rfl⟩
  rw [← hx', ← hy']
  have hxinv : x = x' * D - y' * C := by
    rw [hx', hy']
    linear_combination (-x) * hdetp
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      have h1 : x' = 0 := by rw [hx']; ring
      have h2 : y' = 0 := by rw [hy']; ring
      rw [h1, h2, heckeTerm_zero_zero, heckeTerm_zero_zero, mul_zero]
    · rw [heckeTerm_zero_ne p y hy]
      by_cases hc : (C : ZMod p) = 0
      · have hx0 : x' = 0 := by rw [hx', hc]; ring
        have hDne : (D : ZMod p) ≠ 0 := by
          intro h0
          rw [hc, h0] at hdetp
          simp at hdetp
        have hy0 : y' ≠ 0 := by
          rw [hy', zero_mul, zero_add]
          exact mul_ne_zero hy hDne
        rw [hx0, heckeTerm_zero_ne p y' hy0]
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hc
        have hk11 : (11 : ℤ) ∣ k := eleven_dvd_of_mul p hp11 (hk ▸ h11)
        have key := newform_moebius A (p * B) k D (by rw [← hdet, hk]; ring) hk11
          (stretch p z) (stretch p (g • z)) ((C : ℂ) * z + D)
          (by rw [stretch_coe, hk]; push_cast; ring)
          (by rw [stretch_coe, stretch_coe]; push_cast; linear_combination (p : ℂ) * hgz)
        rw [key]
        ring
      · have hx0 : x' ≠ 0 := by
          rw [hx', zero_mul, zero_add]
          exact mul_ne_zero hy hc
        rw [heckeTerm_of_ne p x' y' hx0]
        obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = (y' / x').val := ⟨_, rfl⟩
        have hJ'c : ((J' : ℕ) : ZMod p) = y' / x' := by rw [hJ']; exact ZMod.natCast_zmod_val _
        rw [← hJ']
        have hV : (p : ℤ) ∣ D - J' * C := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hJ'c, hx', hy', zero_mul, zero_mul, zero_add, zero_add]
          field_simp
          ring
        obtain ⟨k, hk⟩ := hV
        have hkC : (D : ℂ) - (J' : ℂ) * C = (p : ℂ) * k := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
        have hw := shrink_mul p J' z
        have key := newform_moebius (p * A) (B - J' * A) C k (by linear_combination hdet - A * hk) h11
          (shrink p J' z) (stretch p (g • z)) (((C : ℂ) * z + D) / p)
          (by rw [eq_div_iff hp0]; linear_combination (C : ℂ) * hw - hkC)
          (by
            rw [stretch_coe]
            have h1 : (p : ℂ) * ((g • z : ℍ) : ℂ) * (((C : ℂ) * z + D) / p) =
                ((g • z : ℍ) : ℂ) * ((C : ℂ) * z + D) := by field_simp
            rw [h1]
            push_cast
            linear_combination hgz - (A : ℂ) * hw)
        rw [key]
        field_simp
  · rw [heckeTerm_of_ne p x y hx]
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = (y / x).val := ⟨_, rfl⟩
    have hJc : ((J : ℕ) : ZMod p) = y / x := by rw [hJ]; exact ZMod.natCast_zmod_val _
    rw [← hJ]
    have hw' := shrink_mul p J (g • z)
    by_cases hx0 : x' = 0
    · have hy0 : y' ≠ 0 := by
        intro h0
        apply hx
        rw [hxinv, hx0, h0]
        ring
      rw [hx0, heckeTerm_zero_ne p y' hy0]
      have hx'' : x * (A : ZMod p) + y * C = 0 := by rw [← hx', hx0]
      have hU : (p : ℤ) ∣ A + J * C := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hJc]
        field_simp
        linear_combination hx''
      obtain ⟨k, hk⟩ := hU
      have hkC : (A : ℂ) + (J : ℂ) * C = (p : ℂ) * k := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
      have key := newform_moebius k (B + J * D) C (p * D) (by linear_combination hdet - D * hk) h11
        (stretch p z) (shrink p J (g • z)) ((p : ℂ) * ((C : ℂ) * z + D))
        (by rw [stretch_coe]; push_cast; ring)
        (by
          rw [stretch_coe]
          push_cast
          linear_combination ((C : ℂ) * z + D) * hw' + hgz + (z : ℂ) * hkC)
      rw [key]
      field_simp
    · rw [heckeTerm_of_ne p x' y' hx0]
      obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = (y' / x').val := ⟨_, rfl⟩
      have hJ'c : ((J' : ℕ) : ZMod p) = y' / x' := by rw [hJ']; exact ZMod.natCast_zmod_val _
      rw [← hJ']
      have hx0' : x * (A : ZMod p) + y * C ≠ 0 := hx' ▸ hx0
      have hV : (p : ℤ) ∣ (B + J * D) - J' * (A + J * C) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hJc, hJ'c, hx', hy']
        field_simp
        ring
      obtain ⟨k, hk⟩ := hV
      have hkC : (B : ℂ) + (J : ℂ) * D - (J' : ℂ) * ((A : ℂ) + (J : ℂ) * C) = (p : ℂ) * k := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
      have hw := shrink_mul p J' z
      have key := newform_moebius (A + J * C) k (p * C) (D - J' * C)
        (by linear_combination hdet + C * hk) (Dvd.dvd.mul_left h11 _)
        (shrink p J' z) (shrink p J (g • z)) ((C : ℂ) * z + D)
        (by push_cast; linear_combination (C : ℂ) * hw)
        (by
          apply mul_right_cancel₀ hp0
          push_cast
          linear_combination ((C : ℂ) * z + D) * hw' + hgz - ((A : ℂ) + J * C) * hw + hkC)
      rw [key]
      ring

end HeckeTerms
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Complex ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups ModularForm Manifold Real Topology

section HeckeFricke
variable (p : ℕ) [hp : Fact p.Prime]

theorem eleven_ne_zero_mod (hp11 : p ≠ 11) : (11 : ZMod p) ≠ 0 := by
  have h : ((11 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp11 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp h)
  exact_mod_cast h

theorem heckeTerm_fricke (hp11 : p ≠ 11) (v : ZMod p × ZMod p) (z : ℍ) :
    heckeTerm p v (fricke z) = -(11 * (z : ℂ)^2) * heckeTerm p (11 * v.2, -v.1) z := by
  obtain ⟨x, y⟩ := v
  change heckeTerm p (x, y) (fricke z) = _ * heckeTerm p (11 * y, -x) z
  have hp0 : (p : ℂ) ≠ 0 := prime_cast_ne_zero p
  have h11 : (11 : ZMod p) ≠ 0 := eleven_ne_zero_mod p hp11
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hF := fricke_mul z
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      rw [mul_zero, neg_zero, heckeTerm_zero_zero, heckeTerm_zero_zero, mul_zero]
    · have h11y : (11 : ZMod p) * y ≠ 0 := mul_ne_zero h11 hy
      rw [heckeTerm_zero_ne p y hy, neg_zero, heckeTerm_of_ne p _ _ h11y, zero_div, ZMod.val_zero]
      have hs := shrink_mul p 0 z
      rw [Nat.cast_zero, add_zero] at hs
      have hF' := fricke_mul (shrink p 0 z)
      have hs0 : (11 : ℂ) * (shrink p 0 z : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (shrink p 0 z).ne_zero
      have hpt : stretch p (fricke z) = fricke (shrink p 0 z) := by
        ext1
        apply mul_right_cancel₀ hs0
        rw [hF', stretch_coe]
        linear_combination hF + (11 * ((fricke z : ℍ) : ℂ)) * hs
      rw [hpt, (fricke_transformations (shrink p 0 z)).1]
      have hsv : ((shrink p 0 z : ℍ) : ℂ) = (z : ℂ) / p := by
        rw [eq_div_iff hp0]
        exact hs
      rw [hsv]
      field_simp
  · rw [heckeTerm_of_ne p x y hx]
    by_cases hy : y = 0
    · subst hy
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      rw [mul_zero, heckeTerm_zero_ne p _ hnx, zero_div, ZMod.val_zero]
      have hw' := shrink_mul p 0 (fricke z)
      rw [Nat.cast_zero, add_zero] at hw'
      have hF'' := fricke_mul (stretch p z)
      rw [stretch_coe] at hF''
      have hs0 : (11 : ℂ) * ((p : ℂ) * (z : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero hp0 hz)
      have hpt : shrink p 0 (fricke z) = fricke (stretch p z) := by
        ext1
        apply mul_right_cancel₀ hs0
        rw [hF'']
        linear_combination hF + (11 * (z : ℂ)) * hw'
      rw [hpt, (fricke_transformations (stretch p z)).1, stretch_coe]
      field_simp
    · have h11y : (11 : ZMod p) * y ≠ 0 := mul_ne_zero h11 hy
      rw [heckeTerm_of_ne p _ _ h11y]
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = (y / x).val := ⟨_, rfl⟩
      have hJc : ((J : ℕ) : ZMod p) = y / x := by rw [hJ]; exact ZMod.natCast_zmod_val _
      obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = (-x / (11 * y)).val := ⟨_, rfl⟩
      have hJ'c : ((J' : ℕ) : ZMod p) = -x / (11 * y) := by rw [hJ']; exact ZMod.natCast_zmod_val _
      rw [← hJ, ← hJ']
      have hU : (p : ℤ) ∣ 11 * (J : ℤ) * (J' : ℤ) + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hJc, hJ'c]
        field_simp
        ring
      obtain ⟨k, hk⟩ := hU
      have hkC : (11 : ℂ) * (J : ℂ) * (J' : ℂ) + 1 = (p : ℂ) * k := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
      have hs := shrink_mul p J' z
      have hw := fricke_mul (shrink p J' z)
      have hw' := shrink_mul p J (fricke z)
      have hs0 : ((shrink p J' z : ℍ) : ℂ) ≠ 0 := (shrink p J' z).ne_zero
      have key := newform_moebius k (J : ℤ) (11 * (J' : ℤ)) (p : ℤ) (by linear_combination -hk)
        (dvd_mul_right _ _) (fricke (shrink p J' z)) (shrink p J (fricke z))
        ((z : ℂ) / (shrink p J' z : ℂ))
        (by
          rw [eq_div_iff hs0]
          push_cast
          linear_combination (J' : ℂ) * hw + hs)
        (by
          rw [mul_div_assoc', div_eq_iff hs0]
          apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0) hp0)
          push_cast
          linear_combination (11 * (z : ℂ)) * hw' + hF - ((p : ℂ) * k) * hw - hkC
            - (11 * (J : ℂ)) * hs)
      rw [key, (fricke_transformations (shrink p J' z)).1]
      field_simp

/-- The Hecke operator `T_p` applied to the eta product. -/
noncomputable def heckeOp (z : ℍ) : ℂ :=
  (p : ℂ) * newform (stretch p z) + (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, newform (shrink p j z)

theorem sum_zmod_val (F : ℕ → ℂ) : ∑ y : ZMod p, F y.val = ∑ j ∈ Finset.range p, F j := by
  refine Finset.sum_nbij' (fun y => y.val) (fun j => (j : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro j _
    exact Finset.mem_univ _
  · intro y _
    exact ZMod.natCast_zmod_val y
  · intro j hj
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro y _
    rfl

theorem sum_heckeTerm (z : ℍ) :
    ∑ v : ZMod p × ZMod p, heckeTerm p v z = ((p : ℂ) - 1) * heckeOp p z := by
  have hcard : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have h0 : ∑ y : ZMod p, heckeTerm p (0, y) z =
      ((p : ℂ) - 1) * ((p : ℂ) * newform (stretch p z)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), heckeTerm_zero_zero, add_zero,
      Finset.sum_congr rfl (fun y hy => heckeTerm_zero_ne p y (Finset.ne_of_mem_erase hy) z),
      Finset.sum_const, hcard, nsmul_eq_mul, hcast]
  have h1 : ∀ x : ZMod p, x ≠ 0 → ∑ y : ZMod p, heckeTerm p (x, y) z =
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, newform (shrink p j z) := by
    intro x hx
    simp only [heckeTerm_of_ne p x _ hx]
    rw [← Finset.mul_sum, ← sum_zmod_val p (fun j => newform (shrink p j z))]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight₀ x⁻¹ (inv_ne_zero hx)) _ _
      (fun y => by simp [div_eq_mul_inv])
  rw [Fintype.sum_prod_type, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), h0,
    Finset.sum_congr rfl (fun x hx => h1 x (Finset.ne_of_mem_erase hx)),
    Finset.sum_const, hcard, nsmul_eq_mul, hcast]
  unfold heckeOp
  ring

theorem prime_sub_one_ne_zero : (p : ℂ) - 1 ≠ 0 := by
  have h : (p : ℂ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  exact sub_ne_zero.mpr h

theorem heckeOp_smul (hp11 : p ≠ 11) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 11) (z : ℍ) :
    heckeOp p (g • z) = denom g z ^ 2 * heckeOp p z := by
  apply mul_left_cancel₀ (prime_sub_one_ne_zero p)
  rw [← sum_heckeTerm, mul_left_comm, ← sum_heckeTerm]
  simp_rw [heckeTerm_smul p hp11 g hg]
  rw [← Finset.mul_sum]
  congr 1
  have hdetp : ((g 0 0 : ℤ) : ZMod p) * ((g 1 1 : ℤ) : ZMod p) -
      ((g 0 1 : ℤ) : ZMod p) * ((g 1 0 : ℤ) : ZMod p) = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun v => (v.1 * ((g 0 0 : ℤ) : ZMod p) + v.2 * ((g 1 0 : ℤ) : ZMod p),
        v.1 * ((g 0 1 : ℤ) : ZMod p) + v.2 * ((g 1 1 : ℤ) : ZMod p))
      invFun := fun v => (v.1 * ((g 1 1 : ℤ) : ZMod p) - v.2 * ((g 1 0 : ℤ) : ZMod p),
        -v.1 * ((g 0 1 : ℤ) : ZMod p) + v.2 * ((g 0 0 : ℤ) : ZMod p))
      left_inv := by
        rintro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · change (x * _ + y * _) * _ - (x * _ + y * _) * _ = x
          linear_combination x * hdetp
        · change -(x * _ + y * _) * _ + (x * _ + y * _) * _ = y
          linear_combination y * hdetp
      right_inv := by
        rintro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · change (x * _ - y * _) * _ + (-x * _ + y * _) * _ = x
          linear_combination x * hdetp
        · change (x * _ - y * _) * _ + (-x * _ + y * _) * _ = y
          linear_combination y * hdetp }
  exact e.sum_comp (fun v => heckeTerm p v z)

theorem heckeOp_fricke (hp11 : p ≠ 11) (z : ℍ) :
    heckeOp p (fricke z) = -(11 * (z : ℂ)^2) * heckeOp p z := by
  apply mul_left_cancel₀ (prime_sub_one_ne_zero p)
  rw [← sum_heckeTerm, mul_left_comm, ← sum_heckeTerm]
  simp_rw [heckeTerm_fricke p hp11]
  rw [← Finset.mul_sum]
  congr 1
  have h11 : (11 : ZMod p) ≠ 0 := eleven_ne_zero_mod p hp11
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun v => (11 * v.2, -v.1)
      invFun := fun v => (-v.2, 11⁻¹ * v.1)
      left_inv := by
        rintro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · change - -x = x
          ring
        · change 11⁻¹ * (11 * y) = y
          field_simp
      right_inv := by
        rintro ⟨x, y⟩
        refine Prod.ext ?_ ?_
        · change 11 * (11⁻¹ * x) = x
          field_simp
        · change - -y = y
          ring }
  exact e.sum_comp (fun v => heckeTerm p v z)

end HeckeFricke
end OMA.A366417

namespace OMA.A366417
open UpperHalfPlane hiding I
open Function Complex ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups ModularForm Manifold Real Topology

/-- Holomorphy of the eta product after a holomorphic change of the variable. -/
theorem newform_comp_mdiff (m : ℍ → ℍ) (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ)
    (hm : ∀ z : ℍ, ((m z : ℍ) : ℂ) = φ z) : MDiff (fun z => newform (m z)) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have h1 : DifferentiableAt ℂ (newform ∘ ofComplex) (φ z) := by
    have h := UpperHalfPlane.mdifferentiableAt_iff.mp (newform_mdiff (m z))
    rwa [hm] at h
  have eq : (fun z => newform (m z)) ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] (newform ∘ ofComplex) ∘ φ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rw [← hm ⟨w, hw⟩, ofComplex_apply]
  exact (h1.comp (z:ℂ) hφ.differentiableAt).congr_of_eventuallyEq eq

section HeckeExpansion
variable (p : ℕ) [hp : Fact p.Prime]

theorem heckeOp_mdiff : MDiff (heckeOp p) := by
  have h1 : MDiff (fun z => newform (stretch p z)) :=
    newform_comp_mdiff (stretch p) (fun w => (p : ℂ) * w) (by fun_prop) (fun z => rfl)
  have h2 : ∀ s : Finset ℕ, MDiff (fun z => ∑ j ∈ s, newform (shrink p j z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (mdifferentiable_const : MDiff (fun _ : ℍ => (0 : ℂ)))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (newform_comp_mdiff (shrink p a) (fun w => (w + a) / p) (by fun_prop) (fun z => rfl)).add ih
  exact (mdifferentiable_const.mul h1).add (mdifferentiable_const.mul (h2 _))

theorem qParam_stretch (z : ℍ) :
    Periodic.qParam 1 (stretch p z) = (Periodic.qParam 1 z)^p := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [stretch_coe]
  push_cast
  ring

theorem qParam_shrink (j : ℕ) (z : ℍ) :
    Periodic.qParam 1 (shrink p j z) =
      Periodic.qParam p z * (Complex.exp (2 * π * I / p))^j := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  change 2*↑Real.pi*I*(((z:ℂ) + j)/p)/(1:ℝ) = _
  push_cast
  ring

theorem qParam_prime_pow (z : ℍ) : (Periodic.qParam p z)^p = Periodic.qParam 1 z := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := prime_cast_ne_zero p
  push_cast
  field_simp

/-- Inflation of Fourier expansions from q to q^p. -/
theorem hasSum_scaled {a : ℕ → ℂ} {q g : ℂ}
    (h : HasSum (fun n => a n • (q^p)^n) g) :
    HasSum (fun n => (if p ∣ n then a (n/p) else 0) • q^n) g := by
  let ι (n : ℕ) := p*n
  have hi : Injective ι := fun m n h => Nat.eq_of_mul_eq_mul_left hp.out.pos h
  apply (hi.hasSum_iff (fun x hx => ?_)).mp
  · simpa [ι, comp_def, pow_mul, Nat.mul_div_cancel_left _ hp.out.pos] using h
  · have hn : ¬ p ∣ x := fun ⟨k,hk⟩ => hx ⟨k,hk.symm⟩
    simp [hn]

theorem sum_root_pow (n : ℕ) :
    ∑ j ∈ Finset.range p, ((Complex.exp (2 * π * I / p))^j)^n = if p ∣ n then (p : ℂ) else 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * π * I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * π * I / p) := ⟨_, rfl⟩
  rw [← hζd] at hζ ⊢
  have hsw : ∀ j : ℕ, (ζ^j)^n = (ζ^n)^j := fun j => by rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [hsw]
  split_ifs with h
  · have h1 : ζ^n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr h
    simp [h1]
  · have h1 : ζ^n ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem shrink_sum_hasSum (z : ℍ) :
    HasSum (fun m => ((p : ℂ) * (coeffAt (p * m) : ℂ)) • (Periodic.qParam 1 z)^m)
      (∑ j ∈ Finset.range p, newform (shrink p j z)) := by
  have h1 : HasSum (fun n => ∑ j ∈ Finset.range p,
      (coeffAt n : ℂ) • (Periodic.qParam p z * (Complex.exp (2 * π * I / p))^j)^n)
      (∑ j ∈ Finset.range p, newform (shrink p j z)) := by
    apply hasSum_sum
    intro j _
    have h := newform_hasSum (shrink p j z)
    rwa [qParam_shrink] at h
  have h2 : ∀ n, ∑ j ∈ Finset.range p,
      (coeffAt n : ℂ) • (Periodic.qParam p z * (Complex.exp (2 * π * I / p))^j)^n =
      if p ∣ n then ((p : ℂ) * (coeffAt n : ℂ)) • (Periodic.qParam p z)^n else 0 := by
    intro n
    simp_rw [mul_pow, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_root_pow]
    split_ifs <;> ring
  simp_rw [h2] at h1
  let ι (m : ℕ) := p * m
  have hi : Injective ι := fun m n h => Nat.eq_of_mul_eq_mul_left hp.out.pos h
  have hsupp : ∀ x, x ∉ Set.range ι →
      (if p ∣ x then ((p : ℂ) * (coeffAt x : ℂ)) • (Periodic.qParam p z)^x else 0) = 0 := by
    intro x hx
    have hn : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
    simp [hn]
  have h3 := (hi.hasSum_iff hsupp).mpr h1
  refine h3.congr_fun ?_
  intro m
  simp [ι, pow_mul, qParam_prime_pow]

/-- The Fourier coefficients of `T_p` applied to the eta product. -/
noncomputable def heckeCoeff (n : ℕ) : ℤ :=
  (p : ℤ) * (if p ∣ n then coeffAt (n / p) else 0) + coeffAt (p * n)

theorem heckeOp_hasSum (z : ℍ) :
    HasSum (fun n => (heckeCoeff p n : ℂ) • (Periodic.qParam 1 z)^n) (heckeOp p z) := by
  have hp0 : (p : ℂ) ≠ 0 := prime_cast_ne_zero p
  have h1 := newform_hasSum (stretch p z)
  rw [qParam_stretch] at h1
  have h2 := hasSum_scaled p h1
  have h3 := shrink_sum_hasSum p z
  have h4 := (h2.mul_left (p:ℂ)).add (h3.mul_left (p:ℂ)⁻¹)
  unfold heckeOp
  refine h4.congr_fun ?_
  intro n
  simp only [heckeCoeff, smul_eq_mul]
  split_ifs with h
  · push_cast
    field_simp
  · push_cast
    field_simp

/-- The eta product is an eigenform of the Hecke operator `T_p` for every prime `p ≠ 11`. -/
theorem hecke_relation (hp11 : p ≠ 11) (n : ℕ) :
    heckeCoeff p n = coeffAt p * coeffAt n := by
  let c : ℕ → ℤ := fun n => heckeCoeff p n - coeffAt p * coeffAt n
  let H : ℍ → ℂ := fun z => heckeOp p z - (coeffAt p : ℂ) * newform z
  have hs : ∀ z : ℍ, HasSum (fun n => (c n : ℂ) • (Periodic.qParam 1 z)^n) (H z) := by
    intro z
    refine ((heckeOp_hasSum p z).sub ((newform_hasSum z).mul_left (coeffAt p : ℂ))).congr_fun ?_
    intro n
    simp only [c, smul_eq_mul]
    push_cast
    ring
  obtain ⟨r, hr, hrv, hrt⟩ := disk_model_of_q_expansion H c hs
  let G : ℍ → ℂ := fun z => H z / newform z
  have hHmd : MDiff H := (heckeOp_mdiff p).sub (mdifferentiable_const.mul newform_mdiff)
  have hG : MDiff G := hHmd.div newform_mdiff newform_ne_zero
  have hΓ : ∀ (g : SL(2,ℤ)), g ∈ Gamma0 11 → ∀ z, G (g • z) = G z := by
    intro g hg z
    simp only [G, H]
    rw [heckeOp_smul p hp11 g hg z, (form_transformations g hg z).1]
    have hd := denom_ne_zero g z
    have hn := newform_ne_zero z
    field_simp
  have hW : ∀ z, G (ModularGroup.S • scaleEleven z) = G z := by
    intro z
    change G (fricke z) = G z
    simp only [G, H]
    rw [heckeOp_fricke p hp11 z, (fricke_transformations z).1]
    have hz : (z:ℂ) ≠ 0 := z.ne_zero
    have hn := newform_ne_zero z
    field_simp
    ring
  have hvan : ∀ n < 1 + 1, PowerSeries.coeff n (diskTaylor r) = 0 := by
    intro n hn
    rw [hrt, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    have h1 : ¬ p ∣ 1 := hp.out.not_dvd_one
    interval_cases n
    · simp [c, heckeCoeff, eta_zero_coeff]
    · simp [c, heckeCoeff, eta_first_coeff, h1]
  have hzero := cusp_identity G r etaUnit 1 1 one_ne_zero hG hΓ hW etaUnit_cont etaUnit_zero
    (hr 0 (by simp)) hvan (by
      intro z
      change G z = 1 * r (Periodic.qParam 1 z) /
        (Periodic.qParam 1 z * etaUnit (Periodic.qParam 1 z))^1
      rw [hrv z, pow_one, ← eta_factorization, etaSeries_value, one_mul])
  have hc : c n = 0 := by
    have h := congrArg (PowerSeries.coeff n) hzero
    rw [hrt, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_zero] at h
    have h' : ((c n : ℤ) : ℂ) = 0 := h
    exact_mod_cast h'
  exact sub_eq_zero.mp hc

theorem coeffAt_prime_mul (hp11 : p ≠ 11) (n : ℕ) (hn : ¬ p ∣ n) :
    coeffAt (p * n) = coeffAt p * coeffAt n := by
  have h := hecke_relation p hp11 n
  simpa [heckeCoeff, hn] using h

end HeckeExpansion
end OMA.A366417

namespace OMA.A366417

/-- Reduction modulo p sends 1,...,p bijectively to all residues. -/
def positiveRep {p : ℕ} (z : ZMod p) : ℕ := (z - 1).val + 1

theorem positiveRep_mem {p : ℕ} [NeZero p] (z : ZMod p) :
    positiveRep z ∈ Finset.Icc 1 p := by
  have := (z - 1).val_lt
  simp only [positiveRep, Finset.mem_Icc]
  omega

theorem cast_positiveRep {p : ℕ} [NeZero p] (z : ZMod p) :
    (positiveRep z : ZMod p) = z := by
  simp [positiveRep]

theorem positiveRep_cast {p x : ℕ} (hx : x ∈ Finset.Icc 1 p) :
    positiveRep (x : ZMod p) = x := by
  obtain ⟨hx₁, hxp⟩ := Finset.mem_Icc.mp hx
  rw [positiveRep, ← Nat.cast_one, ← Nat.cast_sub hx₁, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem divides_curve_iff (p x y : ℕ) :
    (p : ℤ) ∣ S_oeis_a366417.f x y ↔ (y : ZMod p)^2 + y = (x : ZMod p)^3 - x^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [S_oeis_a366417.f]
  constructor <;> intro h <;> linear_combination -h

/-- Number of points of the box `[1,q]²` on the curve modulo `q`. -/
def boxCount (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter
    (fun xy : ℕ × ℕ => (q : ℤ) ∣ S_oeis_a366417.f xy.1 xy.2)).card

theorem count_in_residue_box (p : ℕ) [NeZero p] : boxCount p = affineCount p := by
  unfold affineCount boxCount
  apply Finset.card_bij' (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun z _ => (positiveRep z.1, positiveRep z.2))
  · rintro ⟨x, y⟩ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (divides_curve_iff p x y).mp
      (Finset.mem_filter.mp h).2⟩
  · rintro ⟨x, y⟩ h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨positiveRep_mem x, positiveRep_mem y⟩,
      (divides_curve_iff _ _ _).mpr ?_⟩
    simpa only [cast_positiveRep] using (Finset.mem_filter.mp h).2
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    exact Prod.ext (positiveRep_cast hx) (positiveRep_cast hy)
  · rintro ⟨x, y⟩ _
    exact Prod.ext (cast_positiveRep x) (cast_positiveRep y)

/-- At every prime the eta coefficient is the trace of the curve, counted on the box. -/
theorem coeffAt_prime (q : ℕ) (hq : q.Prime) : coeffAt q = (q : ℤ) - boxCount q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [prime_trace q hq, count_in_residue_box]

/-! ### The gcd sum at squarefree arguments -/

/-- Local weight attached to the primes dividing `n`. -/
def weight (n x y : ℕ) : ℤ :=
  ∏ q ∈ n.primeFactors, (if (q : ℤ) ∣ S_oeis_a366417.f x y then 1 - (q : ℤ) else 1)

theorem A023900_gcd (n : ℕ) (hn : n ≠ 0) (x y : ℕ) :
    S_oeis_a366417.A023900 (Int.gcd (S_oeis_a366417.f x y) n) = weight n x y := by
  unfold S_oeis_a366417.A023900 weight
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_filter]
  have hg : Int.gcd (S_oeis_a366417.f x y) n ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    exact hn (by exact_mod_cast h.2)
  constructor
  · rintro ⟨hq, hd, -⟩
    have h1 : (q : ℤ) ∣ (Int.gcd (S_oeis_a366417.f x y) n : ℤ) := by exact_mod_cast hd
    refine ⟨⟨hq, ?_, hn⟩, h1.trans (Int.gcd_dvd_left _ _)⟩
    exact_mod_cast h1.trans (Int.gcd_dvd_right _ _)
  · rintro ⟨⟨hq, hd, -⟩, hf⟩
    refine ⟨hq, ?_, hg⟩
    have h1 : (q : ℤ) ∣ (Int.gcd (S_oeis_a366417.f x y) n : ℤ) :=
      Int.dvd_coe_gcd hf (by exact_mod_cast hd)
    exact_mod_cast h1

theorem weight_mul {a b : ℕ} (hab : a.Coprime b) (x y : ℕ) :
    weight (a * b) x y = weight a x y * weight b x y := by
  unfold weight
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]

theorem weight_mod (n x y : ℕ) : weight n (x % n) (y % n) = weight n x y := by
  unfold weight
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hx : ((x % n : ℕ) : ZMod q) = (x : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd x hqn
  have hy : ((y % n : ℕ) : ZMod q) = (y : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd y hqn
  have key : ((q : ℤ) ∣ S_oeis_a366417.f ((x % n : ℕ) : ℤ) ((y % n : ℕ) : ℤ)) ↔
      ((q : ℤ) ∣ S_oeis_a366417.f x y) := by
    rw [divides_curve_iff, divides_curve_iff, hx, hy]
  simp only [key]

theorem sum_Icc_periodic {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M)
    (hF : ∀ x, F (x % n) = F x) :
    ∑ x ∈ Finset.Icc 1 n, F x = ∑ x ∈ Finset.range n, F x := by
  refine Finset.sum_nbij' (fun x => x % n) (fun x => if x = 0 then n else x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro x hx
    have h := Finset.mem_range.mp hx
    simp only [Finset.mem_Icc]
    split_ifs <;> omega
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    rcases Nat.lt_or_ge x n with h | h
    · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
    · have hxn : x = n := le_antisymm h2 h
      rw [hxn, Nat.mod_self, if_pos rfl]
  · intro x hx
    have h := Finset.mem_range.mp hx
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt h
  · intro x _
    exact (hF x).symm

theorem sum_range_crt {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a.Coprime b)
    (ha : 0 < a) (hb : 0 < b) (H : ℕ → ℕ → M) :
    ∑ x ∈ Finset.range (a * b), H (x % a) (x % b) =
      ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, H i k := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun x => (x % a, x % b)) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ ha), Finset.mem_range.mpr (Nat.mod_lt _ hb)⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hxy.1, hxy.2⟩
    exact h1.eq_of_lt_of_lt (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  · rintro ⟨i, k⟩ hik
    obtain ⟨hi, hk⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hik)
    refine ⟨(Nat.chineseRemainder hab i k : ℕ), Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul hab i k ha.ne' hb.ne')), ?_⟩
    have h1 := (Nat.chineseRemainder hab i k).2.1
    have h2 := (Nat.chineseRemainder hab i k).2.2
    refine Prod.ext ?_ ?_
    · exact Eq.trans h1 (Nat.mod_eq_of_lt (Finset.mem_range.mp hi))
    · exact Eq.trans h2 (Nat.mod_eq_of_lt (Finset.mem_range.mp hk))
  · intro x _
    rfl

theorem sum_Icc_crt {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a.Coprime b)
    (ha : 0 < a) (hb : 0 < b) (H : ℕ → ℕ → M) :
    ∑ x ∈ Finset.Icc 1 (a * b), H (x % a) (x % b) =
      ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, H i k := by
  rw [sum_Icc_periodic (a * b) (fun x => H (x % a) (x % b))
    (fun x => by rw [Nat.mod_mul_right_mod, Nat.mod_mul_left_mod]), sum_range_crt hab ha hb]

theorem box_sum_crt {a b : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (φ ψ : ℕ → ℕ → ℤ)
    (hφ : ∀ x y, φ (x % a) (y % a) = φ x y) (hψ : ∀ x y, ψ (x % b) (y % b) = ψ x y) :
    ∑ x ∈ Finset.Icc 1 (a * b), ∑ y ∈ Finset.Icc 1 (a * b), φ x y * ψ x y =
      (∑ x ∈ Finset.Icc 1 a, ∑ y ∈ Finset.Icc 1 a, φ x y) *
        (∑ x ∈ Finset.Icc 1 b, ∑ y ∈ Finset.Icc 1 b, ψ x y) := by
  have hL : ∑ x ∈ Finset.Icc 1 (a * b), ∑ y ∈ Finset.Icc 1 (a * b), φ x y * ψ x y =
      ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, ∑ j ∈ Finset.range a, ∑ l ∈ Finset.range b,
        φ i j * ψ k l := by
    rw [← sum_Icc_crt hab ha hb (fun i k => ∑ j ∈ Finset.range a, ∑ l ∈ Finset.range b,
      φ i j * ψ k l)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_Icc_crt hab ha hb (fun j l => φ (x % a) j * ψ (x % b) l)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hφ, hψ]
  have hA : ∑ x ∈ Finset.Icc 1 a, ∑ y ∈ Finset.Icc 1 a, φ x y =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, φ i j := by
    rw [← sum_Icc_periodic a (fun i => ∑ j ∈ Finset.range a, φ i j)
      (fun x => Finset.sum_congr rfl fun j hj => by
        rw [← hφ (x % a) j, Nat.mod_mod, hφ x j])]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_Icc_periodic a (fun y => φ x y)
      (fun y => by rw [← hφ x (y % a), Nat.mod_mod, hφ x y])
  have hB : ∑ x ∈ Finset.Icc 1 b, ∑ y ∈ Finset.Icc 1 b, ψ x y =
      ∑ k ∈ Finset.range b, ∑ l ∈ Finset.range b, ψ k l := by
    rw [← sum_Icc_periodic b (fun i => ∑ j ∈ Finset.range b, ψ i j)
      (fun x => Finset.sum_congr rfl fun j hj => by
        rw [← hψ (x % b) j, Nat.mod_mod, hψ x j])]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_Icc_periodic b (fun y => ψ x y)
      (fun y => by rw [← hψ x (y % b), Nat.mod_mod, hψ x y])
  rw [hL, hA, hB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul_sum]

/-- The weighted count over the box `[1,n]²`. -/
def boxSum (n : ℕ) : ℤ := ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n, weight n x y

theorem boxSum_mul {a b : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    boxSum (a * b) = boxSum a * boxSum b := by
  unfold boxSum
  rw [← box_sum_crt hab ha hb (weight a) (weight b) (weight_mod a) (weight_mod b)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact weight_mul hab x y

theorem boxSum_prime (q : ℕ) (hq : q.Prime) : boxSum q = (q : ℤ) * ((q : ℤ) - boxCount q) := by
  unfold boxSum boxCount weight
  rw [← Finset.sum_product']
  simp only [hq.primeFactors, Finset.prod_singleton]
  have h1 : ∀ xy : ℕ × ℕ, (if (q : ℤ) ∣ S_oeis_a366417.f xy.1 xy.2 then 1 - (q : ℤ) else 1) =
      1 - (q : ℤ) * (if (q : ℤ) ∣ S_oeis_a366417.f xy.1 xy.2 then 1 else 0) := by
    intro xy
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_product, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  push_cast
  ring

end OMA.A366417

namespace OMA.A366417

theorem squarefree_peel {m q : ℕ} (hm : Squarefree m) (hq : q.Prime) (hqm : q ∣ m) :
    ∃ m', m = q * m' ∧ q.Coprime m' ∧ Squarefree m' ∧ m' < m ∧ 0 < m' ∧
      m.primeFactors = insert q m'.primeFactors ∧ q ∉ m'.primeFactors := by
  obtain ⟨m', rfl⟩ := hqm
  have h := Nat.squarefree_mul_iff.mp hm
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | h0
    · rw [h0, mul_zero] at hm
      exact absurd hm not_squarefree_zero
    · exact h0
  have hnd : ¬ q ∣ m' := by
    intro hd
    have h1 := Nat.gcd_eq_left hd
    rw [h.1.gcd_eq_one] at h1
    exact hq.ne_one h1.symm
  refine ⟨m', rfl, h.1, h.2.2, ?_, hm'pos, ?_, ?_⟩
  · calc m' = 1 * m' := (one_mul _).symm
      _ < q * m' := Nat.mul_lt_mul_of_pos_right hq.one_lt hm'pos
  · rw [Nat.Coprime.primeFactors_mul h.1, hq.primeFactors, Finset.insert_eq]
  · intro hmem
    exact hnd (Nat.dvd_of_mem_primeFactors hmem)

theorem boxSum_squarefree : ∀ m : ℕ, Squarefree m →
    boxSum m = ∏ q ∈ m.primeFactors, boxSum q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h1 : m = 1
    · subst h1
      simp [boxSum, weight]
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m', rfl, hcop, hm', hlt, hpos, hpf, hnot⟩ := squarefree_peel hm hq hqm
      rw [boxSum_mul hcop hq.pos hpos, ih m' hlt hm', hpf, Finset.prod_insert hnot]

theorem coeffAt_squarefree : ∀ m : ℕ, Squarefree m →
    coeffAt m = ∏ q ∈ m.primeFactors, coeffAt q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hex : ∃ q, q.Prime ∧ q ∣ m ∧ q ≠ 11
    · obtain ⟨q, hq, hqm, hq11⟩ := hex
      obtain ⟨m', rfl, hcop, hm', hlt, hpos, hpf, hnot⟩ := squarefree_peel hm hq hqm
      have hfact : Fact q.Prime := ⟨hq⟩
      have hnd : ¬ q ∣ m' := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hq, hd, hpos.ne'⟩)
      rw [coeffAt_prime_mul q hq11 m' hnd, ih m' hlt hm', hpf, Finset.prod_insert hnot]
    · have hsub : m.primeFactors ⊆ {11} := by
        intro q hq
        by_contra hne
        exact hex ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq,
          fun h => hne (Finset.mem_singleton.mpr h)⟩
      have hprod := Nat.prod_primeFactors_of_squarefree hm
      rcases Finset.subset_singleton_iff.mp hsub with h0 | h0
      · rw [h0] at hprod ⊢
        rw [Finset.prod_empty] at hprod
        rw [← hprod, Finset.prod_empty]
        exact eta_first_coeff
      · rw [h0] at hprod ⊢
        rw [Finset.prod_singleton] at hprod
        rw [← hprod, Finset.prod_singleton]

theorem A366450_eq (m : ℕ) (hm : 0 < m) :
    S_oeis_a366417.A366450 m = (boxSum m : ℚ) / m := by
  unfold S_oeis_a366417.A366450
  congr 1
  have hmem : ∀ xy : ℕ × ℕ, Int.gcd (S_oeis_a366417.f xy.1 xy.2) m ∈ Finset.Icc 1 m := by
    intro xy
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.le_of_dvd hm ?_⟩
    · intro h
      rw [Int.gcd_eq_zero_iff] at h
      exact hm.ne' (by exact_mod_cast h.2)
    · exact_mod_cast Int.gcd_dvd_right (S_oeis_a366417.f xy.1 xy.2) (m : ℤ)
  calc ∑ k ∈ Finset.Icc 1 m, (S_oeis_a366417.T m k : ℚ) * (S_oeis_a366417.A023900 k : ℚ)
      = ∑ k ∈ Finset.Icc 1 m, ∑ xy ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m,
          (if Int.gcd (S_oeis_a366417.f xy.1 xy.2) m = k
            then ((S_oeis_a366417.A023900 k : ℤ) : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold S_oeis_a366417.T
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xy _ => ?_
        split_ifs <;> simp
    _ = ∑ xy ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m,
          ((S_oeis_a366417.A023900 (Int.gcd (S_oeis_a366417.f xy.1 xy.2) m) : ℤ) : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [Finset.sum_ite_eq, if_pos (hmem xy)]
    _ = (boxSum m : ℚ) := by
        unfold boxSum
        rw [← Finset.sum_product']
        push_cast
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [A023900_gcd m hm.ne']

theorem A006571_eq (m : ℕ) : S_oeis_a366417.A006571 m = coeffAt m := by
  unfold S_oeis_a366417.A006571
  split_ifs with h
  · subst h
    exact eta_zero_coeff.symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 := coeff_partial_eta (k+1) (k+1)
    rw [PowerSeries.coeff_succ_X_mul] at h1
    have h2 : coeffAt (k+1) = etaCoefficients (k+1) (k+1) :=
      congrFun (etaCoefficients_correct (k+1)) (k+1)
    rw [h2, ← h1]
    rfl

/-- The squarefree identity. -/
theorem main_squarefree (m : ℕ) (hm : Squarefree m) :
    ((S_oeis_a366417.A006571 m : ℤ) : ℚ) = S_oeis_a366417.A366450 m := by
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm
      exact absurd hm not_squarefree_zero
    · exact h0
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [A006571_eq, A366450_eq m hpos, coeffAt_squarefree m hm, boxSum_squarefree m hm,
    eq_div_iff hm0]
  have hprod : (m : ℚ) = ∏ q ∈ m.primeFactors, (q : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  rw [hprod]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp := Nat.prime_of_mem_primeFactors hq
  rw [coeffAt_prime q hqp, boxSum_prime q hqp]
  push_cast
  ring

theorem squarefree_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => (Nat.Prime.prime hp).squarefree)

end OMA.A366417

theorem OMA.rootSolution_oeis_a366417 : type_of% @OMA.S_oeis_a366417.main := by
  intro n _
  exact OMA.A366417.main_squarefree _
    (Nat.nth_mem_of_infinite OMA.A366417.squarefree_infinite _)

theorem OMA.solution : OMA.R_oeis_a366417_R1.H1 :=
  by
  intro p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc : (Finset.univ.filter (fun z : ZMod p × ZMod p => z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2)).card =
      (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0)).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linear_combination -h
  rw [OMA.A366417.A006571_eq, OMA.A366417.prime_trace p hp]
  unfold OMA.A366417.affineCount
  rw [hc]
