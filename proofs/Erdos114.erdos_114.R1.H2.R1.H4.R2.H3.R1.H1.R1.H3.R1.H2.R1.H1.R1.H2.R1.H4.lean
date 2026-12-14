import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
noncomputable section
namespace Jet114
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem continuousAt_eventuallyEq_of_punctured (f g : ℂ → ℂ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  have h0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using h0
  · exact ht (by simpa using ht0)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem iteratedDeriv_power_mul_zero (n m : ℕ) (hnm : n < m)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t ^ m * f t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, if_neg him, Nat.cast_zero, mul_zero, zero_mul]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem analyticTaylorSeries_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    analyticTaylorSeries (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, analyticTaylorSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : AnalyticAt ℂ (fun t => ∑ j ∈ s, f j t) 0 := by
      convert Finset.analyticAt_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext t; simp
    rw [analyticTaylorSeries_add _ _ (hf i (Finset.mem_insert_self _ _)) hsum]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem series_eq (n : ℕ) (q : ℂ[X]) (hd : q.natDegree = n)
  (r : ℝ) (hr : 0 < r) (φ g : ℂ → ℂ)
  (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0 = 1)
  (hrel : ∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1)
  (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : g 0 = 1)
  (hsq : ∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u) :
  let S := analyticTaylorSeries φ
  let G := analyticTaylorSeries g
  PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 0 G = 1 ∧
  (∑ j ∈ Finset.range (n+1), PowerSeries.C (q.coeff j) * (PowerSeries.X^(n-j)*S^j)) = 1 ∧
  (∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) := by
  dsimp only
  have h0 : (0:ℂ) ∈ ball 0 r := mem_ball_self hr
  have ha := hφ.analyticOnNhd isOpen_ball 0 h0
  have hb := hg.analyticOnNhd isOpen_ball 0 h0
  let f : ℕ → ℂ → ℂ := fun j u => q.coeff j * (u^(n-j)*φ u^j)
  have hf : ∀ j ∈ Finset.range (n+1), AnalyticAt ℂ (f j) 0 := by
    intro j hj
    exact analyticAt_const.mul ((analyticAt_id.pow _).mul (ha.pow _))
  have he : (fun u => ∑ j ∈ Finset.range (n+1), f j u) =ᶠ[𝓝 (0:ℂ)] fun _ => 1 := by
    apply continuousAt_eventuallyEq_of_punctured
    · have hsum : AnalyticAt ℂ (fun u => ∑ j ∈ Finset.range (n+1), f j u) 0 := by
        convert Finset.analyticAt_sum _ hf using 1
        ext t; simp
      exact hsum.continuousAt
    · exact continuousAt_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0), self_mem_nhdsWithin] with u hu hu0
    have h := hrel u hu (by simpa using hu0)
    rw [Polynomial.eval_eq_sum_range, hd, Finset.mul_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using Finset.mem_range.mp hj
    dsimp [f]
    rw [div_pow]
    have hp : u^n = u^(n-j)*u^j := by rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hp]
    field_simp [show u ≠ 0 by simpa using hu0]
  refine ⟨by simp [hφ0], by simp [hg0], ?_, ?_⟩
  · have hh := analyticTaylorSeries_congr _ _ he
    rw [analyticTaylorSeries_sum _ f hf, analyticTaylorSeries_const] at hh
    rw [map_one] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    symm
    have hpow : AnalyticAt ℂ (fun u : ℂ => u^(n-j)*φ u^j) 0 := (analyticAt_id.pow _).mul (ha.pow _)
    rw [analyticTaylorSeries_mul _ _ analyticAt_const hpow,
      analyticTaylorSeries_const, analyticTaylorSeries_mul _ _ (show AnalyticAt ℂ (fun u : ℂ => u^(n-j)) 0 from analyticAt_id.pow _) (show AnalyticAt ℂ (fun u => φ u^j) 0 from ha.pow _),
      analyticTaylorSeries_pow (fun u : ℂ => u) analyticAt_id, analyticTaylorSeries_id, analyticTaylorSeries_pow _ ha]
  · intro k
    have heq : (fun u => g u^2) =ᶠ[𝓝 (0:ℂ)] (fun u => φ u-u*deriv φ u) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hsq
    have hc := congrArg (PowerSeries.coeff k) (analyticTaylorSeries_congr _ _ heq)
    rw [analyticTaylorSeries_pow _ hb, analyticTaylorSeries_sub _ _ ha (show AnalyticAt ℂ (fun u : ℂ => u * deriv φ u) 0 from analyticAt_id.mul ha.deriv),
      map_sub, analyticTaylorSeries_coeff, analyticTaylorSeries_coeff, iteratedDeriv_id_mul_deriv_zero k φ ha] at hc
    rw [hc, analyticTaylorSeries_coeff]
    ring
noncomputable def Apoly (n : ℕ) (a : ℕ → ℂ) : ℂ :=
  if n = 5 then 2*(a 0)/5 - (a 2)*(a 3)/10
  else if n = 6 then 5*(a 0)/12 - 13*(a 2)*(a 4)/144 - 7*(a 3)^2/144 + 197*(a 4)^3/10368
  else 3*(a 0)/7 - 4*(a 2)*(a 5)/49 - 9*(a 3)*(a 4)/98 + 3*(a 4)*(a 5)^2/56

/-- `h_{2n}` of a centered monic polynomial of degree `n ∈ {5,6,7}` with coefficients `a`. -/
noncomputable def Bpoly (n : ℕ) (a : ℕ → ℂ) : ℂ :=
  if n = 5 then 7*(a 0)^2/25 - 7*(a 0)*(a 2)*(a 3)/50 - 29*(a 1)^2*(a 3)/400 -
    39*(a 1)*(a 2)^2/500 + 621*(a 1)*(a 3)^3/20000 + 481*(a 2)^2*(a 3)^2/10000 -
    14357*(a 3)^5/4000000
  else if n = 6 then 85*(a 0)^2/288 - 221*(a 0)*(a 2)*(a 4)/1728 - 119*(a 0)*(a 3)^2/1728 +
    3349*(a 0)*(a 4)^3/124416 - 113*(a 1)^2*(a 4)/1728 - 127*(a 1)*(a 2)*(a 3)/864 +
    1799*(a 1)*(a 3)*(a 4)^2/20736 - 265*(a 2)^3/10368 + 409*(a 2)^2*(a 4)^2/9216 +
    1891*(a 2)*(a 3)^2*(a 4)/20736 - 98645*(a 2)*(a 4)^4/5971968 + 967*(a 3)^4/124416 -
    50255*(a 3)^2*(a 4)^3/1492992 + 772193*(a 4)^6/429981696
  else 15*(a 0)^2/49 - 40*(a 0)*(a 2)*(a 5)/343 - 45*(a 0)*(a 3)*(a 4)/343 +
    15*(a 0)*(a 4)*(a 5)^2/196 - 325*(a 1)^2*(a 5)/5488 - 47*(a 1)*(a 2)*(a 4)/343 -
    393*(a 1)*(a 3)^2/5488 + 885*(a 1)*(a 3)*(a 5)^2/10976 + 795*(a 1)*(a 4)^2*(a 5)/9604 -
    63825*(a 1)*(a 5)^4/4302592 - 101*(a 2)^2*(a 3)/1372 + 225*(a 2)^2*(a 5)^2/5488 +
    825*(a 2)*(a 3)*(a 4)*(a 5)/4802 + 10*(a 2)*(a 4)^3/343 - 8355*(a 2)*(a 4)*(a 5)^3/134456 +
    2245*(a 3)^3*(a 5)/76832 + 855*(a 3)^2*(a 4)^2/19208 - 67845*(a 3)^2*(a 5)^3/2151296 -
    25815*(a 3)*(a 4)^2*(a 5)^2/268912 + 607911*(a 3)*(a 5)^5/60236288 -
    545*(a 4)^4*(a 5)/33614 + 384555*(a 4)^2*(a 5)^4/15059072 - 11984425*(a 5)^7/11806312448

/-- Directional derivative of `Apoly n` at `a` in the direction `s`. -/
noncomputable def dApoly (n : ℕ) (a s : ℕ → ℂ) : ℂ :=
  if n = 5 then -(a 2)*(s 3)/10 - (a 3)*(s 2)/10 + 2*(s 0)/5
  else if n = 6 then -13*(a 2)*(s 4)/144 - 7*(a 3)*(s 3)/72 + 197*(a 4)^2*(s 4)/3456 -
    13*(a 4)*(s 2)/144 + 5*(s 0)/12
  else -4*(a 2)*(s 5)/49 - 9*(a 3)*(s 4)/98 + 3*(a 4)*(a 5)*(s 5)/28 - 9*(a 4)*(s 3)/98 +
    3*(a 5)^2*(s 4)/56 - 4*(a 5)*(s 2)/49 + 3*(s 0)/7


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem hasDerivAt_Apoly (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7) (a : ℂ → ℕ → ℂ) (s : ℕ → ℂ)
    (β₀ : ℂ) (h : ∀ j, HasDerivAt (fun β => a β j) (s j) β₀) :
    HasDerivAt (fun β => Apoly n (a β)) (dApoly n (a β₀) s) β₀ := by
  interval_cases n
  · simp only [Apoly, dApoly, reduceIte]
    have := (((h 0).const_mul 2).div_const 5).sub (((h 2).mul (h 3)).div_const 10)
    exact this.congr_deriv (by ring)
  · simp only [Apoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    have := ((((h 0).const_mul 5).div_const 12).sub ((((h 2).const_mul 13).mul (h 4)).div_const 144)).sub
      ((((h 3).pow 2).const_mul 7).div_const 144) |>.add ((((h 4).pow 3).const_mul 197).div_const 10368)
    exact this.congr_deriv (by push_cast; ring)
  · simp only [Apoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    have := ((((h 0).const_mul 3).div_const 7).sub ((((h 2).const_mul 4).mul (h 5)).div_const 49)).sub
      ((((h 3).const_mul 9).mul (h 4)).div_const 98) |>.add
      ((((h 4).const_mul 3).mul ((h 5).pow 2)).div_const 56)
    exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)


end Jet114

open Polynomial Finset Metric Set Filter
open scoped Topology BigOperators
noncomputable section
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformationQuotient_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (deformationQuotient p).natDegree = p.natDegree + 1 := by
  have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
  rw [deformationQuotient, Polynomial.div_def, natDegree_C_mul (inv_ne_zero hl),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
    natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
  omega
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem polynomialFamilyDeriv_coeff (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) (j : ℕ) :
    (polynomialFamilyDeriv N P t).coeff j =
      if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
  classical
  simp [polynomialFamilyDeriv, coeff_sum, coeff_monomial, Nat.lt_succ_iff]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem polynomialFamilyDeriv_natDegree (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) :
    (polynomialFamilyDeriv N P t).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hj)
def sourceSqrtTransport (Q P : ℂ[X]) : ℂ[X] :=
  Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtTransport_natDegree (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).natDegree ≤ n + m := by
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  apply natDegree_add_le_of_degree_le
  · by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
      omega
    · have H := natDegree_mul_le (p := Q) (q := P.derivative)
      have H' := natDegree_derivative_le P
      omega
  · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
      (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        Nat.add_le_add hQ' hP)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtTransport_coeff (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).coeff (n + m) =
      Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
  have hfirst : (Q * P.derivative).coeff (n + m) =
      Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
    by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C]
      simp
    · have hPd : P.derivative.natDegree ≤ m - 1 :=
        (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
      rw [show n + m = (n + 1) + (m - 1) by omega,
        coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative,
        Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hmcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [hmcast]
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  rw [sourceSqrtTransport, coeff_add, hfirst, mul_assoc, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
  push_cast
  ring
def sourceSqrtJet (n : ℕ) (Q : ℂ → ℂ[X]) : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | k + 1, t => polynomialFamilyDeriv (n * k) (sourceSqrtJet n Q k) t +
      sourceSqrtTransport (Q t) (sourceSqrtJet n Q k t)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtJet_natDegree (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).natDegree ≤ n * k := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    apply natDegree_add_le_of_degree_le
    · exact (polynomialFamilyDeriv_natDegree (n * k) _ t).trans
        (by simp only [Nat.mul_succ]; omega)
    · simpa only [Nat.mul_succ, Nat.add_comm] using
        sourceSqrtTransport_natDegree (Q t) (sourceSqrtJet n Q k t) n (n * k) (hQ t ht) ih
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtJet_top_coeff (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).coeff (n * k) =
      (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have hd : (sourceSqrtJet n Q k t).natDegree ≤ n * k :=
      sourceSqrtJet_natDegree n Q U hQ k t ht
    rw [sourceSqrtJet, coeff_add,
      coeff_eq_zero_of_natDegree_lt
        ((polynomialFamilyDeriv_natDegree (n * k) _ t).trans_lt
          (by nlinarith : n * k < n * (k + 1))), zero_add,
      show n * (k + 1) = n + n * k by ring,
      sourceSqrtTransport_coeff _ _ n (n * k) (hQ t ht) hd,
      hlead t ht, ih, ascPochhammer_succ_eval]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp
    <;> ring
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C ((k.factorial : ℂ)⁻¹) * sourceSqrtJet n Q k 0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem ascPochhammer_complex_ofReal (k : ℕ) (a : ℝ) :
    (ascPochhammer ℂ k).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ k).eval a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl
def modelSourceCoefficient (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem modelSourceCoefficient_pos (n k : ℕ) (hn : 0 < n) :
    0 < modelSourceCoefficient n k := by
  unfold modelSourceCoefficient
  exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtCoefficient_top_coeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).coeff (n * k) = (modelSourceCoefficient n k : ℂ) := by
  rw [sourceSqrtCoefficient, coeff_C_mul, sourceSqrtJet_top_coeff n hn Q U hdeg hlead k 0 h0]
  have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [ha, ascPochhammer_complex_ofReal]
  unfold modelSourceCoefficient
  push_cast
  ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).natDegree = n * k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_C_mul_le _ _).trans (sourceSqrtJet_natDegree n Q U hdeg k 0 h0)
  · rw [sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k]
    exact Complex.ofReal_ne_zero.mpr (modelSourceCoefficient_pos n k hn).ne'
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).leadingCoeff = (modelSourceCoefficient n k : ℂ) := by
  rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 hdeg hlead k]
  exact sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformationQuotient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
  have hd : p.derivative.degree ≤ (p ^ 2).degree := by
    apply (degree_lt_degree ?_).le
    rw [natDegree_derivative, natDegree_pow]
    omega
  rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
    leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).natDegree = n + 1 := by
  rw [deformationQuotient_natDegree _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
  rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
    deformationQuotient_leadingCoeff _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
    (hF t ht).2]

def secondSourceWeight (n : ℕ) (q v : ℕ → ℂ) (j : ℕ) : ℂ :=
  (1/2) * ((if j≤n then (1/2)*(v (j+1)*((j:ℂ)+1)) else 0) +
    ((∑ i∈range (j+1), q i *
      (((1/2)*(q (j-i+2)*(((j-i:ℕ):ℂ)+2))) * (((j-i:ℕ):ℂ)+1))) +
     (∑ i∈range (j+1), ((1/2)*(q (i+1)*((i:ℂ)+1))) *
      ((1/2)*(q (j-i+1)*(((j-i:ℕ):ℂ)+1))))))

/- Differentiate the transport equation a second time at the parameter origin. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sourceSqrtCoefficient_two_coeff (n : ℕ) (Q : ℂ → ℂ[X]) (v : ℕ → ℂ)
    (h : ∀ k≤n+1, HasDerivAt (fun t => (Q t).coeff k) (v k) 0) (j : ℕ) :
    (sourceSqrtCoefficient n Q 2).coeff j = secondSourceWeight n (Q 0).coeff v j := by
  let B (t : ℂ) := C (1/2 : ℂ) * (Q t).derivative
  have eB : sourceSqrtJet n Q 1 = B := by
    funext t
    simp [sourceSqrtJet,polynomialFamilyDeriv,sourceSqrtTransport,B]
  have hB (t : ℂ) (i : ℕ) :
      (B t).coeff i = (1/2)*((Q t).coeff (i+1)*((i:ℂ)+1)) := by
    dsimp only [B]
    rw [coeff_C_mul,coeff_derivative]
  have hb : (polynomialFamilyDeriv n B 0).coeff j =
      if j≤n then (1/2)*(v (j+1)*((j:ℂ)+1)) else 0 := by
    rw [polynomialFamilyDeriv_coeff]
    split_ifs with hj
    · simp only [hB]
      exact (((h (j+1) (by omega)).mul_const ((j:ℂ)+1)).const_mul (1/2:ℂ)).deriv
    · rfl
  change (C ((2:ℕ).factorial:ℂ)⁻¹ *
    (polynomialFamilyDeriv (n*1) (sourceSqrtJet n Q 1) 0 +
      sourceSqrtTransport (Q 0) (sourceSqrtJet n Q 1 0))).coeff j = _
  rw [eB,Nat.mul_one,coeff_C_mul,coeff_add,hb,sourceSqrtTransport,coeff_add,
    coeff_mul (Q 0) _,coeff_mul (C (1/2:ℂ) * (Q 0).derivative) _]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_C_mul,coeff_derivative,hB]
  simp only [secondSourceWeight,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,
    Nat.cast_add,Nat.cast_ofNat,Nat.reduceAdd,one_mul,mul_one,Nat.succ_eq_add_one,
    show ∀ x : ℂ, x+1+1=x+2 from fun x => by ring]
  norm_num

end EHP
namespace Jet114
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem weighted_middle (B : ℂ[X]) (m : ℕ) (hd : B.natDegree=m)
    (φ g : ℂ→ℂ) (hφ : AnalyticAt ℂ φ 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv m (fun t => (B.scaleRoots t).eval (φ t)*g t) 0/(m.factorial:ℂ) =
    ∑ j ∈ range (m+1), B.coeff j * PowerSeries.coeff j ((analyticTaylorSeries φ)^j * analyticTaylorSeries g) := by
  let f (j : ℕ) (t : ℂ) := B.coeff j * (t^(m-j) * (φ t^j * g t))
  have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
    analyticAt_const.mul ((analyticAt_id.pow _).mul ((hφ.pow j).mul hg))
  have he : (fun t => (B.scaleRoots t).eval (φ t)*g t) = fun t => ∑ j ∈ range (m+1), f j t := by
    funext t
    rw [Polynomial.eval_eq_sum_range, natDegree_scaleRoots,hd,sum_mul]
    apply sum_congr rfl
    intro j hj
    simp only [f,coeff_scaleRoots,hd]
    ring
  have hs (j : ℕ) : analyticTaylorSeries (f j) =
      PowerSeries.C (B.coeff j) * (PowerSeries.X^(m-j) *
        ((analyticTaylorSeries φ)^j * analyticTaylorSeries g)) := by
    dsimp only [f]
    rw [analyticTaylorSeries_mul (fun _ : ℂ => B.coeff j)
        (fun t : ℂ => t^(m-j) * (φ t^j * g t)) analyticAt_const
        ((analyticAt_id.pow (m-j)).mul ((hφ.pow j).mul hg)), analyticTaylorSeries_const,
      analyticTaylorSeries_mul (fun t : ℂ => t^(m-j)) (fun t : ℂ => φ t^j * g t)
        (analyticAt_id.pow (m-j)) ((hφ.pow j).mul hg),
      analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id,analyticTaylorSeries_id,
      analyticTaylorSeries_mul (fun t : ℂ => φ t^j) g (hφ.pow j) hg, analyticTaylorSeries_pow φ hφ]
  rw [← analyticTaylorSeries_coeff,he,analyticTaylorSeries_sum _ f (fun j _ => hf j),map_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hs,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (Nat.sub_le _ _)]
  rw [show m-(m-j)=j by omega]
end Jet114
namespace Jet114
def powerCoeff (s : ℂ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => s*(g 2)
  | 3 => s*(g 3)
  | 4 => s*(s-1)*(g 2)^2/2 + s*(g 4)
  | 5 => s*(s-1)*(g 2)*(g 3) + s*(g 5)
  | 6 => s*(s-1)*(s-2)*(g 2)^3/6 + s*(s-1)*(g 2)*(g 4) + s*(s-1)*(g 3)^2/2 + s*(g 6)
  | 7 => s*(s-1)*(s-2)*(g 2)^2*(g 3)/2 + s*(s-1)*(g 2)*(g 5) + s*(s-1)*(g 3)*(g 4) + s*(g 7)
  | 8 => s*(s-1)*(s-2)*(s-3)*(g 2)^4/24 + s*(s-1)*(s-2)*(g 2)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)^2/2 + s*(s-1)*(g 2)*(g 6) + s*(s-1)*(g 3)*(g 5) + s*(s-1)*(g 4)^2/2 + s*(g 8)
  | 9 => s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 3)/6 + s*(s-1)*(s-2)*(g 2)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 4) + s*(s-1)*(g 2)*(g 7) + s*(s-1)*(s-2)*(g 3)^3/6 + s*(s-1)*(g 3)*(g 6) + s*(s-1)*(g 4)*(g 5) + s*(g 9)
  | 10 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^5/120 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 4)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 5) + s*(s-1)*(s-2)*(g 2)*(g 4)^2/2 + s*(s-1)*(g 2)*(g 8) + s*(s-1)*(s-2)*(g 3)^2*(g 4)/2 + s*(s-1)*(g 3)*(g 7) + s*(s-1)*(g 4)*(g 6) + s*(s-1)*(g 5)^2/2 + s*(g 10)
  | 11 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 3)/24 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 5)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 4)/2 + s*(s-1)*(s-2)*(g 2)^2*(g 7)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^3/6 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 5) + s*(s-1)*(g 2)*(g 9) + s*(s-1)*(s-2)*(g 3)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)^2/2 + s*(s-1)*(g 3)*(g 8) + s*(s-1)*(g 4)*(g 7) + s*(s-1)*(g 5)*(g 6) + s*(g 11)
  | 12 => s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^6/720 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 4)/24 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 3)^2/12 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 6)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 5)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 4)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 8)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 7) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 5)^2/2 + s*(s-1)*(g 2)*(g 10) + s*(s-1)*(s-2)*(s-3)*(g 3)^4/24 + s*(s-1)*(s-2)*(g 3)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)*(g 5) + s*(s-1)*(g 3)*(g 9) + s*(s-1)*(s-2)*(g 4)^3/6 + s*(s-1)*(g 4)*(g 8) + s*(s-1)*(g 5)*(g 7) + s*(s-1)*(g 6)^2/2 + s*(g 12)
  | 13 => s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^5*(g 3)/120 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 5)/24 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 3)*(g 4)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 7)/6 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^2*(g 3)^3/12 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 6)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 4)*(g 5)/2 + s*(s-1)*(s-2)*(g 2)^2*(g 9)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^2*(g 5)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)*(g 4)^2/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 8) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 7) + s*(s-1)*(s-2)*(g 2)*(g 5)*(g 6) + s*(s-1)*(g 2)*(g 11) + s*(s-1)*(s-2)*(s-3)*(g 3)^3*(g 4)/6 + s*(s-1)*(s-2)*(g 3)^2*(g 7)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)*(g 6) + s*(s-1)*(s-2)*(g 3)*(g 5)^2/2 + s*(s-1)*(g 3)*(g 10) + s*(s-1)*(s-2)*(g 4)^2*(g 5)/2 + s*(s-1)*(g 4)*(g 9) + s*(s-1)*(g 5)*(g 8) + s*(s-1)*(g 6)*(g 7) + s*(g 13)
  | 14 => s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(s-6)*(g 2)^7/5040 + s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^5*(g 4)/120 + s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^4*(g 3)^2/48 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 6)/24 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 3)*(g 5)/6 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 4)^2/12 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 8)/6 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^2*(g 3)^2*(g 4)/4 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 7)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 4)*(g 6)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 5)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 10)/2 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)*(g 3)^4/24 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^2*(g 6)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)*(g 4)*(g 5) + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 9) + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 4)^3/6 + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 8) + s*(s-1)*(s-2)*(g 2)*(g 5)*(g 7) + s*(s-1)*(s-2)*(g 2)*(g 6)^2/2 + s*(s-1)*(g 2)*(g 12) + s*(s-1)*(s-2)*(s-3)*(g 3)^3*(g 5)/6 + s*(s-1)*(s-2)*(s-3)*(g 3)^2*(g 4)^2/4 + s*(s-1)*(s-2)*(g 3)^2*(g 8)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)*(g 7) + s*(s-1)*(s-2)*(g 3)*(g 5)*(g 6) + s*(s-1)*(g 3)*(g 11) + s*(s-1)*(s-2)*(g 4)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 4)*(g 5)^2/2 + s*(s-1)*(g 4)*(g 10) + s*(s-1)*(g 5)*(g 9) + s*(s-1)*(g 6)*(g 8) + s*(s-1)*(g 7)^2/2 + s*(g 14)
  | _ => 0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem powerCoeff_succ (s : ℂ) (g : ℕ → ℂ) (h0 : g 0=1) (h1 : g 1=0)
    (k : ℕ) (hk : k≤14) :
    (∑ j∈range (k+1), powerCoeff s g j * g (k-j)) = powerCoeff (s+1) g k := by
  interval_cases k <;> norm_num [sum_range_succ,powerCoeff,h0,h1] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem coeff_power (G : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 G=1)
    (g1 : PowerSeries.coeff 1 G=0) (m k : ℕ) (hk : k≤14) :
    PowerSeries.coeff k (G^m) = powerCoeff (m:ℂ) (fun j => PowerSeries.coeff j G) k := by
  induction m generalizing k with
  | zero => interval_cases k <;> norm_num [PowerSeries.coeff_one,powerCoeff]
  | succ m ih =>
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [← powerCoeff_succ _ _ g0 g1 k hk]
    apply sum_congr rfl
    intro j hj
    rw [ih j (by have := mem_range.mp hj; omega)]
end Jet114
namespace Deg5
def quotientCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 16*(a 1)*(a 3)/125 + 9*(a 2)^2/125 - 12*(a 3)^3/625
  | 1 => 2*(a 0)/5 + 12*(a 2)*(a 3)/125
  | 2 => 9*(a 1)/25 + 4*(a 3)^2/125
  | 3 => 8*(a 2)/25
  | 4 => 7*(a 3)/25
  | 5 => 0
  | 6 => 1/5
  | _ => 0

def remainderCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0)^2 - 16*(a 1)^2*(a 3)/125 - 9*(a 1)*(a 2)^2/125 + 12*(a 1)*(a 3)^3/625
  | 1 => 8*(a 0)*(a 1)/5 - 44*(a 1)*(a 2)*(a 3)/125 - 18*(a 2)^3/125 + 24*(a 2)*(a 3)^3/625
  | 2 => 6*(a 0)*(a 2)/5 + 16*(a 1)^2/25 - 52*(a 1)*(a 3)^2/125 - 51*(a 2)^2*(a 3)/125 + 36*(a 3)^4/625
  | 3 => 4*(a 0)*(a 3)/5 + 24*(a 1)*(a 2)/25 - 44*(a 2)*(a 3)^2/125
  | _ => 0

def quotientVelocity (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 192*(a 0)*(a 1)*(a 3)/625 + 108*(a 0)*(a 2)^2/625 - 144*(a 0)*(a 3)^3/3125 + 672*(a 1)^2*(a 2)/3125 - 3208*(a 1)*(a 2)*(a 3)^2/15625 - 1206*(a 2)^3*(a 3)/15625 + 2616*(a 2)*(a 3)^4/78125
  | 1 => 2*(a 0)^2/5 + 24*(a 0)*(a 2)*(a 3)/125 + 32*(a 1)^2*(a 3)/3125 + 198*(a 1)*(a 2)^2/3125 - 504*(a 1)*(a 3)^3/15625 - 228*(a 2)^2*(a 3)^2/3125 + 432*(a 3)^5/78125
  | 2 => 72*(a 0)*(a 1)/125 + 32*(a 0)*(a 3)^2/625 - 204*(a 1)*(a 2)*(a 3)/3125 - 162*(a 2)^3/3125 - 136*(a 2)*(a 3)^3/15625
  | 3 => 48*(a 0)*(a 2)/125 + 128*(a 1)^2/625 - 416*(a 1)*(a 3)^2/3125 - 408*(a 2)^2*(a 3)/3125 + 288*(a 3)^4/15625
  | 4 => 28*(a 0)*(a 3)/125 + 168*(a 1)*(a 2)/625 - 308*(a 2)*(a 3)^2/3125
  | 5 => 0
  | 6 => 0
  | _ => 0

def weightCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 3*(a 0)^2/25 + 36*(a 0)*(a 2)*(a 3)/625 + 16*(a 1)^2*(a 3)/625 + 18*(a 1)*(a 2)^2/625 - 148*(a 1)*(a 3)^3/15625 - 249*(a 2)^2*(a 3)^2/15625 + 84*(a 3)^5/78125
  | 1 => 54*(a 0)*(a 1)/125 + 24*(a 0)*(a 3)^2/625 + 198*(a 1)*(a 2)*(a 3)/3125 + 27*(a 2)^3/3125 - 164*(a 2)*(a 3)^3/15625
  | 2 => 72*(a 0)*(a 2)/125 + 177*(a 1)^2/625 + 96*(a 1)*(a 3)^2/3125 + 99*(a 2)^2*(a 3)/3125 - 4*(a 3)^4/3125
  | 3 => 84*(a 0)*(a 3)/125 + 84*(a 1)*(a 2)/125 + 28*(a 2)*(a 3)^2/625
  | 4 => 933*(a 1)*(a 3)/1250 + 471*(a 2)^2/1250 + 64*(a 3)^3/3125
  | 5 => 18*(a 0)/25 + 528*(a 2)*(a 3)/625
  | 6 => 99*(a 1)/125 + 289*(a 3)^2/625
  | 7 => 108*(a 2)/125
  | 8 => 231*(a 3)/250
  | 9 => 0
  | 10 => 12/25
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem division_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (hc : p.coeff 4=0) :
    (∀ j≤6, (EHP.deformationQuotient p).coeff j = quotientCoeff p.coeff j) ∧
    (∀ j≤3, (EHP.deformationRemainder p).coeff j = remainderCoeff p.coeff j) := by
  have pt : p.coeff 5=1 := hd ▸ hp.coeff_natDegree
  have pz (j : ℕ) (hj : 5<j) : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have qd := EHP.deformationQuotient_natDegree p (by omega)
  have qz (j : ℕ) (hj : 6<j) : (EHP.deformationQuotient p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have rd := EHP.deformationRemainder_natDegree_lt p (by omega)
  have rz (j : ℕ) (hj : 3<j) : (EHP.deformationRemainder p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have eqn (j : ℕ) : (∑ i∈range (j+1), p.coeff i * p.coeff (j-i)) =
      (∑ i∈range (j+1), p.coeff (i+1) * ((i:ℂ)+1) * (EHP.deformationQuotient p).coeff (j-i))
        + (EHP.deformationRemainder p).coeff j := by
    have h := congrArg (fun f : ℂ[X] => f.coeff j) (EHP.deformation_division p)
    simpa only [pow_two,coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_derivative] using h
  have q6 : (EHP.deformationQuotient p).coeff 6 = 1/5 := by
    have h := eqn 10
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),qz 7 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),rz 10 (by decide)] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q5 : (EHP.deformationQuotient p).coeff 5 = 0 := by
    have h := eqn 9
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),qz 7 (by decide),qz 8 (by decide),qz 9 (by decide),rz 9 (by decide),q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q4 : (EHP.deformationQuotient p).coeff 4 = 7*(p.coeff 3)/25 := by
    have h := eqn 8
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),qz 7 (by decide),qz 8 (by decide),rz 8 (by decide),q5,q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q3 : (EHP.deformationQuotient p).coeff 3 = 8*(p.coeff 2)/25 := by
    have h := eqn 7
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),pz 7 (by decide),pz 8 (by decide),qz 7 (by decide),rz 7 (by decide),q4,q5,q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q2 : (EHP.deformationQuotient p).coeff 2 = 9*(p.coeff 1)/25 + 4*(p.coeff 3)^2/125 := by
    have h := eqn 6
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),pz 7 (by decide),rz 6 (by decide),q3,q4,q5,q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q1 : (EHP.deformationQuotient p).coeff 1 = 2*(p.coeff 0)/5 + 12*(p.coeff 2)*(p.coeff 3)/125 := by
    have h := eqn 5
    norm_num [sum_range_succ,pt,hc,pz 6 (by decide),rz 5 (by decide),q2,q3,q4,q5,q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have q0 : (EHP.deformationQuotient p).coeff 0 = 16*(p.coeff 1)*(p.coeff 3)/125 + 9*(p.coeff 2)^2/125 - 12*(p.coeff 3)^3/625 := by
    have h := eqn 4
    norm_num [sum_range_succ,pt,hc,rz 4 (by decide),q1,q2,q3,q4,q5,q6] at h
    first | exact h | exact h.symm | linear_combination -h/5
  have r3 : (EHP.deformationRemainder p).coeff 3 = 4*(p.coeff 0)*(p.coeff 3)/5 + 24*(p.coeff 1)*(p.coeff 2)/25 - 44*(p.coeff 2)*(p.coeff 3)^2/125 := by
    have h := eqn 3
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3] at h
    first | exact h | exact h.symm | linear_combination -h
  have r2 : (EHP.deformationRemainder p).coeff 2 = 6*(p.coeff 0)*(p.coeff 2)/5 + 16*(p.coeff 1)^2/25 - 52*(p.coeff 1)*(p.coeff 3)^2/125 - 51*(p.coeff 2)^2*(p.coeff 3)/125 + 36*(p.coeff 3)^4/625 := by
    have h := eqn 2
    norm_num [sum_range_succ,pt,hc,q0,q1,q2] at h
    first | exact h | exact h.symm | linear_combination -h
  have r1 : (EHP.deformationRemainder p).coeff 1 = 8*(p.coeff 0)*(p.coeff 1)/5 - 44*(p.coeff 1)*(p.coeff 2)*(p.coeff 3)/125 - 18*(p.coeff 2)^3/125 + 24*(p.coeff 2)*(p.coeff 3)^3/625 := by
    have h := eqn 1
    norm_num [sum_range_succ,pt,hc,q0,q1] at h
    first | exact h | exact h.symm | linear_combination -h
  have r0 : (EHP.deformationRemainder p).coeff 0 = (p.coeff 0)^2 - 16*(p.coeff 1)^2*(p.coeff 3)/125 - 9*(p.coeff 1)*(p.coeff 2)^2/125 + 12*(p.coeff 1)*(p.coeff 3)^3/625 := by
    have h := eqn 0
    norm_num [sum_range_succ,pt,hc,q0] at h
    first | exact h | exact h.symm | linear_combination -h
  constructor
  · intro j hj; interval_cases j <;> simp [quotientCoeff, q0,q1,q2,q3,q4,q5,q6]
  · intro j hj; interval_cases j <;> simp [remainderCoeff, r0,r1,r2,r3]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem quotientCoeff_hasDerivAt (a : ℂ → ℕ → ℂ)
    (ha : ∀ j≤3, HasDerivAt (fun t => a t j) (remainderCoeff (a 0) j) 0)
    (j : ℕ) (hj : j≤6) : HasDerivAt (fun t => quotientCoeff (a t) j)
      (quotientVelocity (a 0) j) 0 := by
  interval_cases j
  · have h := ((((hasDerivAt_const (0:ℂ) (-12/625:ℂ)).mul ((ha 3 (by decide)).pow 3)).add ((hasDerivAt_const (0:ℂ) (9/125:ℂ)).mul ((ha 2 (by decide)).pow 2))).add (((hasDerivAt_const (0:ℂ) (16/125:ℂ)).mul (ha 1 (by decide))).mul (ha 3 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (2/5:ℂ)).mul (ha 0 (by decide))).add (((hasDerivAt_const (0:ℂ) (12/125:ℂ)).mul (ha 2 (by decide))).mul (ha 3 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (4/125:ℂ)).mul ((ha 3 (by decide)).pow 2)).add ((hasDerivAt_const (0:ℂ) (9/25:ℂ)).mul (ha 1 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (8/25:ℂ)).mul (ha 2 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (7/25:ℂ)).mul (ha 3 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (0:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (1/5:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem secondSourceWeight_eval (a : ℕ → ℂ) (j : ℕ) (hj : j≤10) :
    EHP.secondSourceWeight 5 (quotientCoeff a) (quotientVelocity a) j = weightCoeff a j := by
  interval_cases j <;> norm_num [EHP.secondSourceWeight,sum_range_succ,quotientCoeff,
    quotientVelocity,weightCoeff] <;> ring

end Deg5
namespace Deg5
open Jet114
def inverseCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(a 3)/5
  | 3 => -(a 2)/5
  | 4 => -(a 1)/5 + (a 3)^2/25
  | 5 => -(a 0)/5 + (a 2)*(a 3)/25
  | 6 => 0
  | 7 => -(a 0)*(a 3)/25 - (a 1)*(a 2)/25 + 2*(a 2)*(a 3)^2/125
  | 8 => -2*(a 0)*(a 2)/25 - (a 1)^2/25 + 3*(a 1)*(a 3)^2/125 + 3*(a 2)^2*(a 3)/125 - 2*(a 3)^4/625
  | 9 => -3*(a 0)*(a 1)/25 + 3*(a 0)*(a 3)^2/125 + 6*(a 1)*(a 2)*(a 3)/125 + (a 2)^3/125 - 7*(a 2)*(a 3)^3/625
  | 10 => -2*(a 0)^2/25 + 4*(a 0)*(a 2)*(a 3)/125 + 2*(a 1)^2*(a 3)/125 + 2*(a 1)*(a 2)^2/125 - 4*(a 1)*(a 3)^3/625 - 6*(a 2)^2*(a 3)^2/625 + 11*(a 3)^5/15625
  | _ => 0

def sqrtCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => (a 3)/10
  | 3 => (a 2)/5
  | 4 => 3*(a 1)/10 - 13*(a 3)^2/200
  | 5 => 2*(a 0)/5 - (a 2)*(a 3)/10
  | 6 => -3*(a 1)*(a 3)/100 - (a 2)^2/50 + 13*(a 3)^3/2000
  | 7 => 2*(a 0)*(a 3)/25 + 3*(a 1)*(a 2)/50 - (a 2)*(a 3)^2/40
  | 8 => (a 0)*(a 2)/5 + 19*(a 1)^2/200 - 123*(a 1)*(a 3)^2/2000 - 31*(a 2)^2*(a 3)/500 + 27*(a 3)^4/3200
  | 9 => 9*(a 0)*(a 1)/25 - 39*(a 0)*(a 3)^2/500 - 81*(a 1)*(a 2)*(a 3)/500 - 7*(a 2)^3/250 + 79*(a 2)*(a 3)^3/2000
  | 10 => 7*(a 0)^2/25 - 7*(a 0)*(a 2)*(a 3)/50 - 29*(a 1)^2*(a 3)/400 - 39*(a 1)*(a 2)^2/500 + 621*(a 1)*(a 3)^3/20000 + 481*(a 2)^2*(a 3)^2/10000 - 14357*(a 3)^5/4000000
  | _ => 0

def exteriorWeight (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -3*(a 3)/10
  | 3 => -2*(a 2)/5
  | 4 => -(a 1)/2 + 51*(a 3)^2/200
  | 5 => -3*(a 0)/5 + 3*(a 2)*(a 3)/5
  | 6 => 69*(a 1)*(a 3)/100 + 17*(a 2)^2/50 - 463*(a 3)^3/2000
  | 7 => 39*(a 0)*(a 3)/50 + 19*(a 1)*(a 2)/25 - 387*(a 2)*(a 3)^2/500
  | 8 => 21*(a 0)*(a 2)/25 + 83*(a 1)^2/200 - 1707*(a 1)*(a 3)^2/2000 - 423*(a 2)^2*(a 3)/500 + 17187*(a 3)^4/80000
  | 9 => 9*(a 0)*(a 1)/10 - 933*(a 0)*(a 3)^2/1000 - 459*(a 1)*(a 2)*(a 3)/250 - 38*(a 2)^3/125 + 4651*(a 2)*(a 3)^3/5000
  | 10 => 12*(a 0)^2/25 - 99*(a 0)*(a 2)*(a 3)/50 - 393*(a 1)^2*(a 3)/400 - 489*(a 1)*(a 2)^2/500 + 20021*(a 1)*(a 3)^3/20000 + 14931*(a 2)^2*(a 3)^2/10000 - 807057*(a 3)^5/4000000
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem inverse_coefficients (a : ℕ → ℂ) (pt : a 5=1) (pc : a 4=0)
    (S : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 S=1)
    (heq : (∑ j ∈ range (5+1), PowerSeries.C (a j) * (PowerSeries.X^(5-j)*S^j))=1) :
    ∀ k≤10, PowerSeries.coeff k S = inverseCoeff a k := by
  have he (k:ℕ) : (∑ j∈range (5+1), a j *
      (if 5-j≤k then PowerSeries.coeff (k-(5-j)) (S^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.coeff k) heq
    simpa only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] using h
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih,g0]
  have hp2 : PowerSeries.coeff 1 (S^2) = 2*PowerSeries.coeff 1 S := by
    rw [show S^2 = S^1*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,pow_one] <;> ring
  have hp3 : PowerSeries.coeff 1 (S^3) = 3*PowerSeries.coeff 1 S := by
    rw [show S^3 = S^2*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp2] <;> ring
  have hp4 : PowerSeries.coeff 1 (S^4) = 4*PowerSeries.coeff 1 S := by
    rw [show S^4 = S^3*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp3] <;> ring
  have hp5 : PowerSeries.coeff 1 (S^5) = 5*PowerSeries.coeff 1 S := by
    rw [show S^5 = S^4*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp4] <;> ring
  have g1 : PowerSeries.coeff 1 S=0 := by
    have h:=he 1
    norm_num [sum_range_succ,pt,pc,PowerSeries.coeff_one,hp5] at h
    first | exact h | linear_combination h/5
  have pw := coeff_power S g0 g1
  have g2 : PowerSeries.coeff 2 S = inverseCoeff a 2 := by
    have e := he 2
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 3 0 (by decide),pw 5 2 (by decide)] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g3 : PowerSeries.coeff 3 S = inverseCoeff a 3 := by
    have e := he 3
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 2 0 (by decide),pw 3 1 (by decide),pw 5 3 (by decide),g2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g4 : PowerSeries.coeff 4 S = inverseCoeff a 4 := by
    have e := he 4
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 1 0 (by decide),pw 2 1 (by decide),pw 3 2 (by decide),pw 5 4 (by decide),g2,g3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g5 : PowerSeries.coeff 5 S = inverseCoeff a 5 := by
    have e := he 5
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 0 (by decide),pw 1 1 (by decide),pw 2 2 (by decide),pw 3 3 (by decide),pw 5 5 (by decide),g2,g3,g4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g6 : PowerSeries.coeff 6 S = inverseCoeff a 6 := by
    have e := he 6
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 1 (by decide),pw 1 2 (by decide),pw 2 3 (by decide),pw 3 4 (by decide),pw 5 6 (by decide),g2,g3,g4,g5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g7 : PowerSeries.coeff 7 S = inverseCoeff a 7 := by
    have e := he 7
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 2 (by decide),pw 1 3 (by decide),pw 2 4 (by decide),pw 3 5 (by decide),pw 5 7 (by decide),g2,g3,g4,g5,g6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g8 : PowerSeries.coeff 8 S = inverseCoeff a 8 := by
    have e := he 8
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 3 (by decide),pw 1 4 (by decide),pw 2 5 (by decide),pw 3 6 (by decide),pw 5 8 (by decide),g2,g3,g4,g5,g6,g7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g9 : PowerSeries.coeff 9 S = inverseCoeff a 9 := by
    have e := he 9
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 4 (by decide),pw 1 5 (by decide),pw 2 6 (by decide),pw 3 7 (by decide),pw 5 9 (by decide),g2,g3,g4,g5,g6,g7,g8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  have g10 : PowerSeries.coeff 10 S = inverseCoeff a 10 := by
    have e := he 10
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 5 (by decide),pw 1 6 (by decide),pw 2 7 (by decide),pw 3 8 (by decide),pw 5 10 (by decide),g2,g3,g4,g5,g6,g7,g8,g9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/5
  intro k hk
  interval_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact g4 | exact g5 | exact g6 | exact g7 | exact g8 | exact g9 | exact g10

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sqrt_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (se : ∀ k≤10, PowerSeries.coeff k S=inverseCoeff a k)
    (he : ∀ k,PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    ∀ k≤10, PowerSeries.coeff k G=sqrtCoeff a k := by
  have u1 : PowerSeries.coeff 1 G=sqrtCoeff a 1 := by
    have e:=he 1
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 1 (by decide),inverseCoeff,sqrtCoeff] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u2 : PowerSeries.coeff 2 G=sqrtCoeff a 2 := by
    have e:=he 2
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 2 (by decide),inverseCoeff,sqrtCoeff,u1] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u3 : PowerSeries.coeff 3 G=sqrtCoeff a 3 := by
    have e:=he 3
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 3 (by decide),inverseCoeff,sqrtCoeff,u1,u2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u4 : PowerSeries.coeff 4 G=sqrtCoeff a 4 := by
    have e:=he 4
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 4 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u5 : PowerSeries.coeff 5 G=sqrtCoeff a 5 := by
    have e:=he 5
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 5 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u6 : PowerSeries.coeff 6 G=sqrtCoeff a 6 := by
    have e:=he 6
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 6 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u7 : PowerSeries.coeff 7 G=sqrtCoeff a 7 := by
    have e:=he 7
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 7 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u8 : PowerSeries.coeff 8 G=sqrtCoeff a 8 := by
    have e:=he 8
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 8 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u9 : PowerSeries.coeff 9 G=sqrtCoeff a 9 := by
    have e:=he 9
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 9 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u10 : PowerSeries.coeff 10 G=sqrtCoeff a 10 := by
    have e:=he 10
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 10 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  intro k hk
  interval_cases k <;> first | exact g0 | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6 | exact u7 | exact u8 | exact u9 | exact u10

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem weighted_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (s0 : PowerSeries.coeff 0 S=1) (s1 : PowerSeries.coeff 1 S=0)
    (se : ∀ k≤10, PowerSeries.coeff k S=inverseCoeff a k)
    (ge : ∀ k≤10, PowerSeries.coeff k G=sqrtCoeff a k) :
    ∀ k≤10, PowerSeries.coeff k (S^k * G)=exteriorWeight a k := by
  have pw (m k : ℕ) (hk : k≤10) : PowerSeries.coeff k (S^m) =
      powerCoeff (m:ℂ) (inverseCoeff a) k := by
    rw [coeff_power S s0 s1 m k (by omega)]
    interval_cases k <;> simp (disch := decide) only [powerCoeff,se]
  intro k hk
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;> simp (disch := decide) only [sum_range_succ,Finset.sum_range_zero,
    Nat.reduceAdd,Nat.zero_sub,Nat.reduceSub,Nat.sub_zero,zero_add,pw,ge]
    <;> norm_num [powerCoeff,inverseCoeff,sqrtCoeff,exteriorWeight] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Aeq (a : ℕ → ℂ) : sqrtCoeff a 5 = Apoly 5 a := by
  simp [sqrtCoeff,Apoly] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Beq (a : ℕ → ℂ) : sqrtCoeff a 10 = Bpoly 5 a := by
  simp [sqrtCoeff,Bpoly] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem gamma_eq (a:ℕ→ℂ) :
    (∑ j∈range (10+1),weightCoeff a j * exteriorWeight a j) =
      ((5-1:ℂ)/(2*5))*(((5-1:ℂ)/(2*5))+1)/2*Bpoly 5 a -
      ((5-1:ℂ)/(2*5))*dApoly 5 a (remainderCoeff a) := by
  norm_num [sum_range_succ,weightCoeff,exteriorWeight,Bpoly,dApoly,remainderCoeff] <;> ring
end Deg5
namespace Deg5
open Jet114
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem jets_of_exterior (q : ℂ[X]) (hqm : q.Monic) (hqd : q.natDegree=5) (hqc:q.coeff 4=0)
    (r : ℝ) (hr:0<r) (φ g:ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0=1)
    (hrel : ∀ t∈ball 0 r,t≠0 → t^5*q.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 r)) (hg0:g 0=1)
    (hsq : ∀ t∈ball 0 r,g t^2=φ t-t*deriv φ t) :
    (iteratedDeriv 5 g 0 / ((5:ℕ).factorial:ℂ) = Apoly 5 q.coeff) ∧
    (iteratedDeriv 10 g 0 / ((10:ℕ).factorial:ℂ) = Bpoly 5 q.coeff) ∧
    (∀ k≤10, PowerSeries.coeff k ((analyticTaylorSeries φ)^k * analyticTaylorSeries g)=exteriorWeight q.coeff k) := by
  obtain ⟨hS0,hG0,he,hg'⟩ := series_eq 5 q hqd r hr φ g hφ hφ0 hrel hg hg0 hsq
  have ht : q.coeff 5=1 := hqd ▸ hqm.coeff_natDegree
  have se := inverse_coefficients q.coeff ht hqc _ hS0 he
  have ge := sqrt_coefficients q.coeff _ _ hG0 se hg'
  have hS1 : PowerSeries.coeff 1 (analyticTaylorSeries φ)=0 := by simpa [inverseCoeff] using se 1 (by decide)
  refine ⟨?_,?_,weighted_coefficients q.coeff _ _ hS0 hS1 se ge⟩
  · rw [←analyticTaylorSeries_coeff, ge 5 (by decide), Aeq]
  · rw [←analyticTaylorSeries_coeff, ge 10 (by decide), Beq]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem second_identity (p : ℂ[X]) (hp:p.Monic) (hd:p.natDegree=5) (hc:p.coeff 4=0)
    (φ g : ℂ→ℂ) (F : ℂ→ℂ[X]) (φF gF : ℂ→ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0:φ 0=1)
    (hrel:∀ t∈ball 0 1,t≠0→t^5*p.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 1)) (hg0:g 0=1) (hsq:∀ t∈ball 0 1,g t^2=φ t-t*deriv φ t)
    (hF0:F 0=p)
    (hF:∀ β∈ball (0:ℂ) 1,(F β).Monic ∧ (F β).natDegree=5 ∧ (F β).coeff 4=0 ∧
      ∀ j,HasDerivAt (fun t => (F t).coeff j) (((F β)^2%(F β).derivative).coeff j) β)
    (hEF:∀ β∈ball (0:ℂ) (1/2),
      DifferentiableOn ℂ (φF β) (ball 0 (1/2)) ∧ φF β 0=1 ∧
      (∀ t∈ball 0 (1/2), t≠0 → t^5*(F β).eval (φF β t/t)=1) ∧
      DifferentiableOn ℂ (gF β) (ball 0 (1/2)) ∧ gF β 0=1 ∧
      (∀ t∈ball 0 (1/2),gF β t^2=φF β t-t*deriv (φF β) t))
    (P:ℕ→ℂ→ℂ[X]) (hp0:∀ t,P 0 t=1)
    (hpS:∀ k t, P (k+1) t =
      (∑ j ∈ range (5*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2/(F t).derivative)*(P k t).derivative+C (1/2:ℂ)*((F t)^2/(F t).derivative).derivative*P k t)) :
    iteratedDeriv 10 (fun t:ℂ => ((C (1/2:ℂ)*P 2 0).scaleRoots t).eval (φ t)*g t) 0/((10:ℕ).factorial:ℂ) =
      ((5-1:ℂ)/(2*5))*(((5-1:ℂ)/(2*5))+1)/2 * (iteratedDeriv 10 g 0/((10:ℕ).factorial:ℂ)) -
      ((5-1:ℂ)/(2*5))*deriv (fun β => iteratedDeriv 5 (gF β) 0/((5:ℕ).factorial:ℂ)) 0 := by
  let Q : ℂ→ℂ[X] := fun t=>EHP.deformationQuotient (F t)
  have hP : P=EHP.sourceSqrtJet 5 Q := by
    funext k t
    induction k generalizing t with
    | zero => simpa only [EHP.sourceSqrtJet] using hp0 t
    | succ k ih =>
      have hk : P k=EHP.sourceSqrtJet 5 Q k := funext ih
      rw [hpS,hk]
      rfl
  have hB : C (1/2:ℂ)*P 2 0=EHP.sourceSqrtCoefficient 5 Q 2 := by
    rw [hP,EHP.sourceSqrtCoefficient]; norm_num
  let B := EHP.sourceSqrtCoefficient 5 Q 2
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hbase (t:ℂ) (ht:t∈ball 0 1) : (F t).Monic ∧ (F t).natDegree=5 := ⟨(hF t ht).1,(hF t ht).2.1⟩
  have hdeg : B.natDegree=10 := EHP.sourceSqrtCoefficient_natDegree 5 (by decide) Q (ball 0 1) h0
    (fun t ht => (EHP.deformationQuotient_family_degree 5 (by decide) F _ hbase t ht).le)
    (EHP.deformationQuotient_family_top_coeff 5 (by decide) F _ hbase) 2
  have hdiv (t:ℂ) (ht:t∈ball 0 1) :=
    division_coefficients (F t) (hF t ht).1 (hF t ht).2.1 (hF t ht).2.2.1
  let v : ℕ→ℂ := quotientVelocity p.coeff
  have ha (j:ℕ) (hj:j≤3) :
      HasDerivAt (fun t => (F t).coeff j) (remainderCoeff (F 0).coeff j) 0 := by
    rw [←(hdiv 0 h0).2 j hj]
    exact (hF 0 h0).2.2.2 j
  have hv (j:ℕ) (hj:j≤6) : HasDerivAt (fun t => (Q t).coeff j) (v j) 0 := by
    have h := quotientCoeff_hasDerivAt (fun t => (F t).coeff) ha j hj
    change HasDerivAt (fun t => quotientCoeff (F t).coeff j) (quotientVelocity (F 0).coeff j) 0 at h
    rw [hF0] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    exact (hdiv t ht).1 j hj
  have hq : (Q 0).coeff=quotientCoeff p.coeff := by
    funext j
    by_cases hj:j≤6
    · change (EHP.deformationQuotient (F 0)).coeff j = _
      have h := (hdiv 0 h0).1 j hj
      simpa only [hF0] using h
    · have hdq := EHP.deformationQuotient_natDegree p (by omega)
      rw [hd] at hdq
      change (EHP.deformationQuotient (F 0)).coeff j=_
      rw [hF0,coeff_eq_zero_of_natDegree_lt (by omega)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤j by omega)
      rw [Nat.add_comm 7 k]
      rfl
  have hBj (j:ℕ) (hj:j≤10) : B.coeff j=weightCoeff p.coeff j := by
    change (EHP.sourceSqrtCoefficient 5 Q 2).coeff j=_
    rw [EHP.sourceSqrtCoefficient_two_coeff 5 Q v hv j,hq]
    exact secondSourceWeight_eval p.coeff j hj
  obtain ⟨hA,hC,hjet⟩ := jets_of_exterior p hp hd hc 1 zero_lt_one φ g hφ hφ0 hrel hg hg0 hsq
  have hder : deriv (fun β=>iteratedDeriv 5 (gF β) 0/((5:ℕ).factorial:ℂ)) 0 =
      dApoly 5 p.coeff (remainderCoeff p.coeff) := by
    have hev : (fun β=>iteratedDeriv 5 (gF β) 0/((5:ℕ).factorial:ℂ)) =ᶠ[nhds 0]
        (fun β=>Apoly 5 (F β).coeff) := by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with β hβ
      have hβ' : β∈ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
      obtain ⟨hφ,hφ0,hr,hg,hg0,hg'⟩ := hEF β hβ
      exact (jets_of_exterior (F β) (hF β hβ').1 (hF β hβ').2.1 (hF β hβ').2.2.1
        (1/2) (by norm_num) (φF β) (gF β) hφ hφ0 hr hg hg0 hg').1
    have hd' := hasDerivAt_Apoly 5 (by decide) (by decide) (fun β=>(F β).coeff) _ 0
      (fun j=>(hF 0 h0).2.2.2 j)
    rw [hev.deriv_eq,hd'.deriv,hF0]
    have he := (division_coefficients p hp hd hc).2
    have hr : ∀ j≤3, (p^2%p.derivative).coeff j=remainderCoeff p.coeff j := he
    norm_num [dApoly, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
  rw [hB]
  change iteratedDeriv 10 (fun t => (B.scaleRoots t).eval (φ t)*g t) 0/((10:ℕ).factorial:ℂ)=_
  rw [weighted_middle B 10 hdeg φ g (hφ.analyticOnNhd isOpen_ball 0 h0)
    (hg.analyticOnNhd isOpen_ball 0 h0),hC,hder]
  calc
    _ = ∑ j∈range (10+1),weightCoeff p.coeff j*exteriorWeight p.coeff j := by
      apply sum_congr rfl
      intro j hj
      have hj' : j≤10 := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [hBj j hj',hjet j hj']
    _ = _ := gamma_eq p.coeff
end Deg5
namespace Deg6
def quotientCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 5*(a 1)*(a 4)/54 + (a 2)*(a 3)/9 - 5*(a 3)*(a 4)^2/108
  | 1 => (a 0)/3 + 2*(a 2)*(a 4)/27 + (a 3)^2/24 - (a 4)^3/81
  | 2 => 11*(a 1)/36 + (a 3)*(a 4)/18
  | 3 => 5*(a 2)/18 + (a 4)^2/54
  | 4 => (a 3)/4
  | 5 => 2*(a 4)/9
  | 6 => 0
  | 7 => 1/6
  | _ => 0

def remainderCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0)^2 - 5*(a 1)^2*(a 4)/54 - (a 1)*(a 2)*(a 3)/9 + 5*(a 1)*(a 3)*(a 4)^2/108
  | 1 => 5*(a 0)*(a 1)/3 - 7*(a 1)*(a 2)*(a 4)/27 - (a 1)*(a 3)^2/24 + (a 1)*(a 4)^3/81 - 2*(a 2)^2*(a 3)/9 + 5*(a 2)*(a 3)*(a 4)^2/54
  | 2 => 4*(a 0)*(a 2)/3 + 25*(a 1)^2/36 - (a 1)*(a 3)*(a 4)/3 - 4*(a 2)^2*(a 4)/27 - 5*(a 2)*(a 3)^2/12 + 2*(a 2)*(a 4)^3/81 + 5*(a 3)^2*(a 4)^2/36
  | 3 => (a 0)*(a 3) + 10*(a 1)*(a 2)/9 - 7*(a 1)*(a 4)^2/18 - 7*(a 2)*(a 3)*(a 4)/9 - (a 3)^3/8 + 2*(a 3)*(a 4)^3/9
  | 4 => 2*(a 0)*(a 4)/3 + 5*(a 1)*(a 3)/6 + 4*(a 2)^2/9 - (a 2)*(a 4)^2/3 - (a 3)^2*(a 4)/3 + 4*(a 4)^4/81
  | _ => 0

def quotientVelocity (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 35*(a 0)*(a 1)*(a 4)/162 + 7*(a 0)*(a 2)*(a 3)/27 - 35*(a 0)*(a 3)*(a 4)^2/324 + 25*(a 1)^2*(a 3)/162 + 40*(a 1)*(a 2)^2/243 - 109*(a 1)*(a 2)*(a 4)^2/729 - 193*(a 1)*(a 3)^2*(a 4)/1296 + 415*(a 1)*(a 4)^4/17496 - 40*(a 2)^2*(a 3)*(a 4)/243 - 13*(a 2)*(a 3)^3/216 + 25*(a 2)*(a 3)*(a 4)^3/243 + 5*(a 3)^3*(a 4)^2/96 - 65*(a 3)*(a 4)^5/4374
  | 1 => (a 0)^2/3 + 4*(a 0)*(a 2)*(a 4)/27 + (a 0)*(a 3)^2/12 - 2*(a 0)*(a 4)^3/81 + 5*(a 1)^2*(a 4)/243 + 19*(a 1)*(a 2)*(a 3)/162 - 47*(a 1)*(a 3)*(a 4)^2/648 + 8*(a 2)^3/243 - 38*(a 2)^2*(a 4)^2/729 - 13*(a 2)*(a 3)^2*(a 4)/108 + 13*(a 2)*(a 4)^4/729 - (a 3)^4/96 + 10*(a 3)^2*(a 4)^3/243 - 4*(a 4)^6/2187
  | 2 => 55*(a 0)*(a 1)/108 + 5*(a 0)*(a 3)*(a 4)/54 - 17*(a 1)*(a 2)*(a 4)/972 + 29*(a 1)*(a 3)^2/864 - 13*(a 1)*(a 4)^3/729 - 7*(a 2)^2*(a 3)/162 - 65*(a 2)*(a 3)*(a 4)^2/1944 - 11*(a 3)^3*(a 4)/432 + 11*(a 3)*(a 4)^4/729
  | 3 => 10*(a 0)*(a 2)/27 + 2*(a 0)*(a 4)^2/81 + 125*(a 1)^2/648 - 5*(a 1)*(a 3)*(a 4)/81 - 2*(a 2)^2*(a 4)/81 - 25*(a 2)*(a 3)^2/216 - 4*(a 2)*(a 4)^3/729 + 17*(a 3)^2*(a 4)^2/648 + 4*(a 4)^5/2187
  | 4 => (a 0)*(a 3)/4 + 5*(a 1)*(a 2)/18 - 7*(a 1)*(a 4)^2/72 - 7*(a 2)*(a 3)*(a 4)/36 - (a 3)^3/32 + (a 3)*(a 4)^3/18
  | 5 => 4*(a 0)*(a 4)/27 + 5*(a 1)*(a 3)/27 + 8*(a 2)^2/81 - 2*(a 2)*(a 4)^2/27 - 2*(a 3)^2*(a 4)/27 + 8*(a 4)^4/729
  | 6 => 0
  | 7 => 0
  | _ => 0

def weightCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 7*(a 0)^2/72 + 7*(a 0)*(a 2)*(a 4)/162 + 7*(a 0)*(a 3)^2/288 - 7*(a 0)*(a 4)^3/972 + 25*(a 1)^2*(a 4)/1296 + 5*(a 1)*(a 2)*(a 3)/108 - 11*(a 1)*(a 3)*(a 4)^2/486 + 2*(a 2)^3/243 - (a 2)^2*(a 4)^2/81 - 17*(a 2)*(a 3)^2*(a 4)/648 + 37*(a 2)*(a 4)^4/8748 - 11*(a 3)^4/4608 + 23*(a 3)^2*(a 4)^3/2592 - 23*(a 4)^6/52488
  | 1 => 77*(a 0)*(a 1)/216 + 7*(a 0)*(a 3)*(a 4)/108 + 17*(a 1)*(a 2)*(a 4)/324 + 17*(a 1)*(a 3)^2/576 - 59*(a 1)*(a 4)^3/5832 + 2*(a 2)^2*(a 3)/81 - 7*(a 2)*(a 3)*(a 4)^2/243 - (a 3)^3*(a 4)/96 + 65*(a 3)*(a 4)^4/11664
  | 2 => 35*(a 0)*(a 2)/72 + 7*(a 0)*(a 4)^2/216 + 617*(a 1)^2/2592 + 37*(a 1)*(a 3)*(a 4)/648 + (a 2)^2*(a 4)/36 + 13*(a 2)*(a 3)^2/576 - 17*(a 2)*(a 4)^3/1944 - 53*(a 3)^2*(a 4)^2/5184 + 5*(a 4)^5/5832
  | 3 => 7*(a 0)*(a 3)/12 + 745*(a 1)*(a 2)/1296 + 11*(a 1)*(a 4)^2/432 + 37*(a 2)*(a 3)*(a 4)/648 + (a 3)^3/96 - (a 3)*(a 4)^3/216
  | 4 => 35*(a 0)*(a 4)/54 + 563*(a 1)*(a 3)/864 + 845*(a 2)^2/2592 + 145*(a 2)*(a 4)^2/3888 + (a 3)^2*(a 4)/24 - 59*(a 4)^4/23328
  | 5 => 457*(a 1)*(a 4)/648 + 103*(a 2)*(a 3)/144 + 17*(a 3)*(a 4)^2/324
  | 6 => 49*(a 0)/72 + 127*(a 2)*(a 4)/162 + 229*(a 3)^2/576 + 11*(a 4)^3/648
  | 7 => 319*(a 1)/432 + 185*(a 3)*(a 4)/216
  | 8 => 115*(a 2)/144 + 589*(a 4)^2/1296
  | 9 => 41*(a 3)/48
  | 10 => 97*(a 4)/108
  | 11 => 0
  | 12 => 133/288
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem division_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : p.coeff 5=0) :
    (∀ j≤7, (EHP.deformationQuotient p).coeff j = quotientCoeff p.coeff j) ∧
    (∀ j≤4, (EHP.deformationRemainder p).coeff j = remainderCoeff p.coeff j) := by
  have pt : p.coeff 6=1 := hd ▸ hp.coeff_natDegree
  have pz (j : ℕ) (hj : 6<j) : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have qd := EHP.deformationQuotient_natDegree p (by omega)
  have qz (j : ℕ) (hj : 7<j) : (EHP.deformationQuotient p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have rd := EHP.deformationRemainder_natDegree_lt p (by omega)
  have rz (j : ℕ) (hj : 4<j) : (EHP.deformationRemainder p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have eqn (j : ℕ) : (∑ i∈range (j+1), p.coeff i * p.coeff (j-i)) =
      (∑ i∈range (j+1), p.coeff (i+1) * ((i:ℂ)+1) * (EHP.deformationQuotient p).coeff (j-i))
        + (EHP.deformationRemainder p).coeff j := by
    have h := congrArg (fun f : ℂ[X] => f.coeff j) (EHP.deformation_division p)
    simpa only [pow_two,coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_derivative] using h
  have q7 : (EHP.deformationQuotient p).coeff 7 = 1/6 := by
    have h := eqn 12
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),rz 12 (by decide)] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q6 : (EHP.deformationQuotient p).coeff 6 = 0 := by
    have h := eqn 11
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),rz 11 (by decide),q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q5 : (EHP.deformationQuotient p).coeff 5 = 2*(p.coeff 4)/9 := by
    have h := eqn 10
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),rz 10 (by decide),q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q4 : (EHP.deformationQuotient p).coeff 4 = (p.coeff 3)/4 := by
    have h := eqn 9
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),qz 8 (by decide),qz 9 (by decide),rz 9 (by decide),q5,q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q3 : (EHP.deformationQuotient p).coeff 3 = 5*(p.coeff 2)/18 + (p.coeff 4)^2/54 := by
    have h := eqn 8
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),qz 8 (by decide),rz 8 (by decide),q4,q5,q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q2 : (EHP.deformationQuotient p).coeff 2 = 11*(p.coeff 1)/36 + (p.coeff 3)*(p.coeff 4)/18 := by
    have h := eqn 7
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),pz 8 (by decide),rz 7 (by decide),q3,q4,q5,q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q1 : (EHP.deformationQuotient p).coeff 1 = (p.coeff 0)/3 + 2*(p.coeff 2)*(p.coeff 4)/27 + (p.coeff 3)^2/24 - (p.coeff 4)^3/81 := by
    have h := eqn 6
    norm_num [sum_range_succ,pt,hc,pz 7 (by decide),rz 6 (by decide),q2,q3,q4,q5,q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have q0 : (EHP.deformationQuotient p).coeff 0 = 5*(p.coeff 1)*(p.coeff 4)/54 + (p.coeff 2)*(p.coeff 3)/9 - 5*(p.coeff 3)*(p.coeff 4)^2/108 := by
    have h := eqn 5
    norm_num [sum_range_succ,pt,hc,rz 5 (by decide),q1,q2,q3,q4,q5,q6,q7] at h
    first | exact h | exact h.symm | linear_combination -h/6
  have r4 : (EHP.deformationRemainder p).coeff 4 = 2*(p.coeff 0)*(p.coeff 4)/3 + 5*(p.coeff 1)*(p.coeff 3)/6 + 4*(p.coeff 2)^2/9 - (p.coeff 2)*(p.coeff 4)^2/3 - (p.coeff 3)^2*(p.coeff 4)/3 + 4*(p.coeff 4)^4/81 := by
    have h := eqn 4
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3,q4] at h
    first | exact h | exact h.symm | linear_combination -h
  have r3 : (EHP.deformationRemainder p).coeff 3 = (p.coeff 0)*(p.coeff 3) + 10*(p.coeff 1)*(p.coeff 2)/9 - 7*(p.coeff 1)*(p.coeff 4)^2/18 - 7*(p.coeff 2)*(p.coeff 3)*(p.coeff 4)/9 - (p.coeff 3)^3/8 + 2*(p.coeff 3)*(p.coeff 4)^3/9 := by
    have h := eqn 3
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3] at h
    first | exact h | exact h.symm | linear_combination -h
  have r2 : (EHP.deformationRemainder p).coeff 2 = 4*(p.coeff 0)*(p.coeff 2)/3 + 25*(p.coeff 1)^2/36 - (p.coeff 1)*(p.coeff 3)*(p.coeff 4)/3 - 4*(p.coeff 2)^2*(p.coeff 4)/27 - 5*(p.coeff 2)*(p.coeff 3)^2/12 + 2*(p.coeff 2)*(p.coeff 4)^3/81 + 5*(p.coeff 3)^2*(p.coeff 4)^2/36 := by
    have h := eqn 2
    norm_num [sum_range_succ,pt,hc,q0,q1,q2] at h
    first | exact h | exact h.symm | linear_combination -h
  have r1 : (EHP.deformationRemainder p).coeff 1 = 5*(p.coeff 0)*(p.coeff 1)/3 - 7*(p.coeff 1)*(p.coeff 2)*(p.coeff 4)/27 - (p.coeff 1)*(p.coeff 3)^2/24 + (p.coeff 1)*(p.coeff 4)^3/81 - 2*(p.coeff 2)^2*(p.coeff 3)/9 + 5*(p.coeff 2)*(p.coeff 3)*(p.coeff 4)^2/54 := by
    have h := eqn 1
    norm_num [sum_range_succ,pt,hc,q0,q1] at h
    first | exact h | exact h.symm | linear_combination -h
  have r0 : (EHP.deformationRemainder p).coeff 0 = (p.coeff 0)^2 - 5*(p.coeff 1)^2*(p.coeff 4)/54 - (p.coeff 1)*(p.coeff 2)*(p.coeff 3)/9 + 5*(p.coeff 1)*(p.coeff 3)*(p.coeff 4)^2/108 := by
    have h := eqn 0
    norm_num [sum_range_succ,pt,hc,q0] at h
    first | exact h | exact h.symm | linear_combination -h
  constructor
  · intro j hj; interval_cases j <;> simp [quotientCoeff, q0,q1,q2,q3,q4,q5,q6,q7]
  · intro j hj; interval_cases j <;> simp [remainderCoeff, r0,r1,r2,r3,r4]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem quotientCoeff_hasDerivAt (a : ℂ → ℕ → ℂ)
    (ha : ∀ j≤4, HasDerivAt (fun t => a t j) (remainderCoeff (a 0) j) 0)
    (j : ℕ) (hj : j≤7) : HasDerivAt (fun t => quotientCoeff (a t) j)
      (quotientVelocity (a 0) j) 0 := by
  interval_cases j
  · have h := (((((hasDerivAt_const (0:ℂ) (-5/108:ℂ)).mul (ha 3 (by decide))).mul ((ha 4 (by decide)).pow 2)).add (((hasDerivAt_const (0:ℂ) (1/9:ℂ)).mul (ha 2 (by decide))).mul (ha 3 (by decide)))).add (((hasDerivAt_const (0:ℂ) (5/54:ℂ)).mul (ha 1 (by decide))).mul (ha 4 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((((hasDerivAt_const (0:ℂ) (-1/81:ℂ)).mul ((ha 4 (by decide)).pow 3)).add ((hasDerivAt_const (0:ℂ) (1/3:ℂ)).mul (ha 0 (by decide)))).add ((hasDerivAt_const (0:ℂ) (1/24:ℂ)).mul ((ha 3 (by decide)).pow 2))).add (((hasDerivAt_const (0:ℂ) (2/27:ℂ)).mul (ha 2 (by decide))).mul (ha 4 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (11/36:ℂ)).mul (ha 1 (by decide))).add (((hasDerivAt_const (0:ℂ) (1/18:ℂ)).mul (ha 3 (by decide))).mul (ha 4 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (1/54:ℂ)).mul ((ha 4 (by decide)).pow 2)).add ((hasDerivAt_const (0:ℂ) (5/18:ℂ)).mul (ha 2 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (1/4:ℂ)).mul (ha 3 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (2/9:ℂ)).mul (ha 4 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (0:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (1/6:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem secondSourceWeight_eval (a : ℕ → ℂ) (j : ℕ) (hj : j≤12) :
    EHP.secondSourceWeight 6 (quotientCoeff a) (quotientVelocity a) j = weightCoeff a j := by
  interval_cases j <;> norm_num [EHP.secondSourceWeight,sum_range_succ,quotientCoeff,
    quotientVelocity,weightCoeff] <;> ring

end Deg6
namespace Deg6
open Jet114
def inverseCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(a 4)/6
  | 3 => -(a 3)/6
  | 4 => -(a 2)/6 + (a 4)^2/24
  | 5 => -(a 1)/6 + (a 3)*(a 4)/18
  | 6 => -(a 0)/6 + (a 2)*(a 4)/36 + (a 3)^2/72 - 7*(a 4)^3/1296
  | 7 => 0
  | 8 => -(a 0)*(a 4)/36 - (a 1)*(a 3)/36 - (a 2)^2/72 + 5*(a 2)*(a 4)^2/432 + 5*(a 3)^2*(a 4)/432 - 55*(a 4)^4/31104
  | 9 => -(a 0)*(a 3)/18 - (a 1)*(a 2)/18 + (a 1)*(a 4)^2/54 + (a 2)*(a 3)*(a 4)/27 + (a 3)^3/162 - 5*(a 3)*(a 4)^3/486
  | 10 => -(a 0)*(a 2)/12 + (a 0)*(a 4)^2/48 - (a 1)^2/24 + (a 1)*(a 3)*(a 4)/24 + (a 2)^2*(a 4)/48 + (a 2)*(a 3)^2/48 - (a 2)*(a 4)^3/96 - (a 3)^2*(a 4)^2/64 + (a 4)^5/768
  | 11 => -(a 0)*(a 1)/9 + (a 0)*(a 3)*(a 4)/27 + (a 1)*(a 2)*(a 4)/27 + (a 1)*(a 3)^2/54 - 2*(a 1)*(a 4)^3/243 + (a 2)^2*(a 3)/54 - 2*(a 2)*(a 3)*(a 4)^2/81 - 2*(a 3)^3*(a 4)/243 + 7*(a 3)*(a 4)^4/1458
  | 12 => -5*(a 0)^2/72 + 5*(a 0)*(a 2)*(a 4)/216 + 5*(a 0)*(a 3)^2/432 - 35*(a 0)*(a 4)^3/7776 + 5*(a 1)^2*(a 4)/432 + 5*(a 1)*(a 2)*(a 3)/216 - 35*(a 1)*(a 3)*(a 4)^2/2592 + 5*(a 2)^3/1296 - 35*(a 2)^2*(a 4)^2/5184 - 35*(a 2)*(a 3)^2*(a 4)/2592 + 455*(a 2)*(a 4)^4/186624 - 35*(a 3)^4/31104 + 455*(a 3)^2*(a 4)^3/93312 - 1729*(a 4)^6/6718464
  | _ => 0

def sqrtCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => (a 4)/12
  | 3 => (a 3)/6
  | 4 => (a 2)/4 - 19*(a 4)^2/288
  | 5 => (a 1)/3 - (a 3)*(a 4)/8
  | 6 => 5*(a 0)/12 - 13*(a 2)*(a 4)/144 - 7*(a 3)^2/144 + 197*(a 4)^3/10368
  | 7 => -(a 1)*(a 4)/36 - (a 2)*(a 3)/24 + 37*(a 3)*(a 4)^2/1728
  | 8 => (a 0)*(a 4)/16 + (a 1)*(a 3)/24 + 5*(a 2)^2/288 - 19*(a 2)*(a 4)^2/1152 - (a 3)^2*(a 4)/64 + 403*(a 4)^4/165888
  | 9 => 11*(a 0)*(a 3)/72 + 5*(a 1)*(a 2)/36 - 43*(a 1)*(a 4)^2/864 - 85*(a 2)*(a 3)*(a 4)/864 - 43*(a 3)^3/2592 + 1739*(a 3)*(a 4)^3/62208
  | 10 => 13*(a 0)*(a 2)/48 - 247*(a 0)*(a 4)^2/3456 + 19*(a 1)^2/144 - 125*(a 1)*(a 3)*(a 4)/864 - 251*(a 2)^2*(a 4)/3456 - 43*(a 2)*(a 3)^2/576 + 173*(a 2)*(a 4)^3/4608 + 2365*(a 3)^2*(a 4)^2/41472 - 28715*(a 4)^5/5971968
  | 11 => 5*(a 0)*(a 1)/12 - 5*(a 0)*(a 3)*(a 4)/32 - 23*(a 1)*(a 2)*(a 4)/144 - (a 1)*(a 3)^2/12 + 385*(a 1)*(a 4)^3/10368 - 49*(a 2)^2*(a 3)/576 + 265*(a 2)*(a 3)*(a 4)^2/2304 + 5*(a 3)^3*(a 4)/128 - 7615*(a 3)*(a 4)^4/331776
  | 12 => 85*(a 0)^2/288 - 221*(a 0)*(a 2)*(a 4)/1728 - 119*(a 0)*(a 3)^2/1728 + 3349*(a 0)*(a 4)^3/124416 - 113*(a 1)^2*(a 4)/1728 - 127*(a 1)*(a 2)*(a 3)/864 + 1799*(a 1)*(a 3)*(a 4)^2/20736 - 265*(a 2)^3/10368 + 409*(a 2)^2*(a 4)^2/9216 + 1891*(a 2)*(a 3)^2*(a 4)/20736 - 98645*(a 2)*(a 4)^4/5971968 + 967*(a 3)^4/124416 - 50255*(a 3)^2*(a 4)^3/1492992 + 772193*(a 4)^6/429981696
  | _ => 0

def exteriorWeight (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(a 4)/4
  | 3 => -(a 3)/3
  | 4 => -5*(a 2)/12 + 61*(a 4)^2/288
  | 5 => -(a 1)/2 + (a 3)*(a 4)/2
  | 6 => -7*(a 0)/12 + 83*(a 2)*(a 4)/144 + 41*(a 3)^2/144 - 1999*(a 4)^3/10368
  | 7 => 47*(a 1)*(a 4)/72 + 23*(a 2)*(a 3)/36 - 559*(a 3)*(a 4)^2/864
  | 8 => 35*(a 0)*(a 4)/48 + 17*(a 1)*(a 3)/24 + 101*(a 2)^2/288 - 2473*(a 2)*(a 4)^2/3456 - 409*(a 3)^2*(a 4)/576 + 29779*(a 4)^4/165888
  | 9 => 7*(a 0)*(a 3)/9 + 55*(a 1)*(a 2)/72 - 1355*(a 1)*(a 4)^2/1728 - 167*(a 2)*(a 3)*(a 4)/108 - 83*(a 3)^3/324 + 379*(a 3)*(a 4)^3/486
  | 10 => 119*(a 0)*(a 2)/144 - 2947*(a 0)*(a 4)^2/3456 + 59*(a 1)^2/144 - 1445*(a 1)*(a 3)*(a 4)/864 - 319*(a 2)^2*(a 4)/384 - 1429*(a 2)*(a 3)^2/1728 + 104711*(a 2)*(a 4)^3/124416 + 52085*(a 3)^2*(a 4)^2/41472 - 1009631*(a 4)^5/5971968
  | 11 => 7*(a 0)*(a 1)/8 - 259*(a 0)*(a 3)*(a 4)/144 - 1535*(a 1)*(a 2)*(a 4)/864 - 85*(a 1)*(a 3)^2/96 + 18733*(a 1)*(a 4)^3/20736 - 761*(a 2)^2*(a 3)/864 + 27829*(a 2)*(a 3)*(a 4)^2/10368 + 4619*(a 3)^3*(a 4)/5184 - 49847*(a 3)*(a 4)^4/55296
  | 12 => 133*(a 0)^2/288 - 3269*(a 0)*(a 2)*(a 4)/1728 - 1631*(a 0)*(a 3)^2/1728 + 120085*(a 0)*(a 4)^3/124416 - 1625*(a 1)^2*(a 4)/1728 - 1615*(a 1)*(a 2)*(a 3)/864 + 59231*(a 1)*(a 3)*(a 4)^2/20736 - 3217*(a 2)^3/10368 + 39307*(a 2)^2*(a 4)^2/27648 + 58771*(a 2)*(a 3)^2*(a 4)/20736 - 5718797*(a 2)*(a 4)^4/5971968 + 29287*(a 3)^4/124416 - 2849063*(a 3)^2*(a 4)^3/1492992 + 68971889*(a 4)^6/429981696
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem inverse_coefficients (a : ℕ → ℂ) (pt : a 6=1) (pc : a 5=0)
    (S : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 S=1)
    (heq : (∑ j ∈ range (6+1), PowerSeries.C (a j) * (PowerSeries.X^(6-j)*S^j))=1) :
    ∀ k≤12, PowerSeries.coeff k S = inverseCoeff a k := by
  have he (k:ℕ) : (∑ j∈range (6+1), a j *
      (if 6-j≤k then PowerSeries.coeff (k-(6-j)) (S^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.coeff k) heq
    simpa only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] using h
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih,g0]
  have hp2 : PowerSeries.coeff 1 (S^2) = 2*PowerSeries.coeff 1 S := by
    rw [show S^2 = S^1*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,pow_one] <;> ring
  have hp3 : PowerSeries.coeff 1 (S^3) = 3*PowerSeries.coeff 1 S := by
    rw [show S^3 = S^2*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp2] <;> ring
  have hp4 : PowerSeries.coeff 1 (S^4) = 4*PowerSeries.coeff 1 S := by
    rw [show S^4 = S^3*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp3] <;> ring
  have hp5 : PowerSeries.coeff 1 (S^5) = 5*PowerSeries.coeff 1 S := by
    rw [show S^5 = S^4*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp4] <;> ring
  have hp6 : PowerSeries.coeff 1 (S^6) = 6*PowerSeries.coeff 1 S := by
    rw [show S^6 = S^5*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp5] <;> ring
  have g1 : PowerSeries.coeff 1 S=0 := by
    have h:=he 1
    norm_num [sum_range_succ,pt,pc,PowerSeries.coeff_one,hp6] at h
    first | exact h | linear_combination h/6
  have pw := coeff_power S g0 g1
  have g2 : PowerSeries.coeff 2 S = inverseCoeff a 2 := by
    have e := he 2
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 4 0 (by decide),pw 6 2 (by decide)] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g3 : PowerSeries.coeff 3 S = inverseCoeff a 3 := by
    have e := he 3
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 3 0 (by decide),pw 4 1 (by decide),pw 6 3 (by decide),g2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g4 : PowerSeries.coeff 4 S = inverseCoeff a 4 := by
    have e := he 4
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 2 0 (by decide),pw 3 1 (by decide),pw 4 2 (by decide),pw 6 4 (by decide),g2,g3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g5 : PowerSeries.coeff 5 S = inverseCoeff a 5 := by
    have e := he 5
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 1 0 (by decide),pw 2 1 (by decide),pw 3 2 (by decide),pw 4 3 (by decide),pw 6 5 (by decide),g2,g3,g4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g6 : PowerSeries.coeff 6 S = inverseCoeff a 6 := by
    have e := he 6
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 0 (by decide),pw 1 1 (by decide),pw 2 2 (by decide),pw 3 3 (by decide),pw 4 4 (by decide),pw 6 6 (by decide),g2,g3,g4,g5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g7 : PowerSeries.coeff 7 S = inverseCoeff a 7 := by
    have e := he 7
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 1 (by decide),pw 1 2 (by decide),pw 2 3 (by decide),pw 3 4 (by decide),pw 4 5 (by decide),pw 6 7 (by decide),g2,g3,g4,g5,g6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g8 : PowerSeries.coeff 8 S = inverseCoeff a 8 := by
    have e := he 8
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 2 (by decide),pw 1 3 (by decide),pw 2 4 (by decide),pw 3 5 (by decide),pw 4 6 (by decide),pw 6 8 (by decide),g2,g3,g4,g5,g6,g7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g9 : PowerSeries.coeff 9 S = inverseCoeff a 9 := by
    have e := he 9
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 3 (by decide),pw 1 4 (by decide),pw 2 5 (by decide),pw 3 6 (by decide),pw 4 7 (by decide),pw 6 9 (by decide),g2,g3,g4,g5,g6,g7,g8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g10 : PowerSeries.coeff 10 S = inverseCoeff a 10 := by
    have e := he 10
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 4 (by decide),pw 1 5 (by decide),pw 2 6 (by decide),pw 3 7 (by decide),pw 4 8 (by decide),pw 6 10 (by decide),g2,g3,g4,g5,g6,g7,g8,g9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g11 : PowerSeries.coeff 11 S = inverseCoeff a 11 := by
    have e := he 11
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 5 (by decide),pw 1 6 (by decide),pw 2 7 (by decide),pw 3 8 (by decide),pw 4 9 (by decide),pw 6 11 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  have g12 : PowerSeries.coeff 12 S = inverseCoeff a 12 := by
    have e := he 12
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 6 (by decide),pw 1 7 (by decide),pw 2 8 (by decide),pw 3 9 (by decide),pw 4 10 (by decide),pw 6 12 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10,g11] at e ⊢
    first | exact e | exact e.symm | linear_combination e/6
  intro k hk
  interval_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact g4 | exact g5 | exact g6 | exact g7 | exact g8 | exact g9 | exact g10 | exact g11 | exact g12

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sqrt_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (se : ∀ k≤12, PowerSeries.coeff k S=inverseCoeff a k)
    (he : ∀ k,PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    ∀ k≤12, PowerSeries.coeff k G=sqrtCoeff a k := by
  have u1 : PowerSeries.coeff 1 G=sqrtCoeff a 1 := by
    have e:=he 1
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 1 (by decide),inverseCoeff,sqrtCoeff] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u2 : PowerSeries.coeff 2 G=sqrtCoeff a 2 := by
    have e:=he 2
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 2 (by decide),inverseCoeff,sqrtCoeff,u1] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u3 : PowerSeries.coeff 3 G=sqrtCoeff a 3 := by
    have e:=he 3
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 3 (by decide),inverseCoeff,sqrtCoeff,u1,u2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u4 : PowerSeries.coeff 4 G=sqrtCoeff a 4 := by
    have e:=he 4
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 4 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u5 : PowerSeries.coeff 5 G=sqrtCoeff a 5 := by
    have e:=he 5
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 5 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u6 : PowerSeries.coeff 6 G=sqrtCoeff a 6 := by
    have e:=he 6
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 6 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u7 : PowerSeries.coeff 7 G=sqrtCoeff a 7 := by
    have e:=he 7
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 7 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u8 : PowerSeries.coeff 8 G=sqrtCoeff a 8 := by
    have e:=he 8
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 8 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u9 : PowerSeries.coeff 9 G=sqrtCoeff a 9 := by
    have e:=he 9
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 9 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u10 : PowerSeries.coeff 10 G=sqrtCoeff a 10 := by
    have e:=he 10
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 10 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u11 : PowerSeries.coeff 11 G=sqrtCoeff a 11 := by
    have e:=he 11
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 11 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u12 : PowerSeries.coeff 12 G=sqrtCoeff a 12 := by
    have e:=he 12
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 12 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  intro k hk
  interval_cases k <;> first | exact g0 | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6 | exact u7 | exact u8 | exact u9 | exact u10 | exact u11 | exact u12

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem weighted_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (s0 : PowerSeries.coeff 0 S=1) (s1 : PowerSeries.coeff 1 S=0)
    (se : ∀ k≤12, PowerSeries.coeff k S=inverseCoeff a k)
    (ge : ∀ k≤12, PowerSeries.coeff k G=sqrtCoeff a k) :
    ∀ k≤12, PowerSeries.coeff k (S^k * G)=exteriorWeight a k := by
  have pw (m k : ℕ) (hk : k≤12) : PowerSeries.coeff k (S^m) =
      powerCoeff (m:ℂ) (inverseCoeff a) k := by
    rw [coeff_power S s0 s1 m k (by omega)]
    interval_cases k <;> simp (disch := decide) only [powerCoeff,se]
  intro k hk
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;> simp (disch := decide) only [sum_range_succ,Finset.sum_range_zero,
    Nat.reduceAdd,Nat.zero_sub,Nat.reduceSub,Nat.sub_zero,zero_add,pw,ge]
    <;> norm_num [powerCoeff,inverseCoeff,sqrtCoeff,exteriorWeight] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Aeq (a : ℕ → ℂ) : sqrtCoeff a 6 = Apoly 6 a := by
  simp [sqrtCoeff,Apoly] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Beq (a : ℕ → ℂ) : sqrtCoeff a 12 = Bpoly 6 a := by
  simp [sqrtCoeff,Bpoly] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem gamma_eq (a:ℕ→ℂ) :
    (∑ j∈range (12+1),weightCoeff a j * exteriorWeight a j) =
      ((6-1:ℂ)/(2*6))*(((6-1:ℂ)/(2*6))+1)/2*Bpoly 6 a -
      ((6-1:ℂ)/(2*6))*dApoly 6 a (remainderCoeff a) := by
  norm_num [sum_range_succ,weightCoeff,exteriorWeight,Bpoly,dApoly,remainderCoeff] <;> ring
end Deg6
namespace Deg6
open Jet114
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem jets_of_exterior (q : ℂ[X]) (hqm : q.Monic) (hqd : q.natDegree=6) (hqc:q.coeff 5=0)
    (r : ℝ) (hr:0<r) (φ g:ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0=1)
    (hrel : ∀ t∈ball 0 r,t≠0 → t^6*q.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 r)) (hg0:g 0=1)
    (hsq : ∀ t∈ball 0 r,g t^2=φ t-t*deriv φ t) :
    (iteratedDeriv 6 g 0 / ((6:ℕ).factorial:ℂ) = Apoly 6 q.coeff) ∧
    (iteratedDeriv 12 g 0 / ((12:ℕ).factorial:ℂ) = Bpoly 6 q.coeff) ∧
    (∀ k≤12, PowerSeries.coeff k ((analyticTaylorSeries φ)^k * analyticTaylorSeries g)=exteriorWeight q.coeff k) := by
  obtain ⟨hS0,hG0,he,hg'⟩ := series_eq 6 q hqd r hr φ g hφ hφ0 hrel hg hg0 hsq
  have ht : q.coeff 6=1 := hqd ▸ hqm.coeff_natDegree
  have se := inverse_coefficients q.coeff ht hqc _ hS0 he
  have ge := sqrt_coefficients q.coeff _ _ hG0 se hg'
  have hS1 : PowerSeries.coeff 1 (analyticTaylorSeries φ)=0 := by simpa [inverseCoeff] using se 1 (by decide)
  refine ⟨?_,?_,weighted_coefficients q.coeff _ _ hS0 hS1 se ge⟩
  · rw [←analyticTaylorSeries_coeff, ge 6 (by decide), Aeq]
  · rw [←analyticTaylorSeries_coeff, ge 12 (by decide), Beq]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem second_identity (p : ℂ[X]) (hp:p.Monic) (hd:p.natDegree=6) (hc:p.coeff 5=0)
    (φ g : ℂ→ℂ) (F : ℂ→ℂ[X]) (φF gF : ℂ→ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0:φ 0=1)
    (hrel:∀ t∈ball 0 1,t≠0→t^6*p.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 1)) (hg0:g 0=1) (hsq:∀ t∈ball 0 1,g t^2=φ t-t*deriv φ t)
    (hF0:F 0=p)
    (hF:∀ β∈ball (0:ℂ) 1,(F β).Monic ∧ (F β).natDegree=6 ∧ (F β).coeff 5=0 ∧
      ∀ j,HasDerivAt (fun t => (F t).coeff j) (((F β)^2%(F β).derivative).coeff j) β)
    (hEF:∀ β∈ball (0:ℂ) (1/2),
      DifferentiableOn ℂ (φF β) (ball 0 (1/2)) ∧ φF β 0=1 ∧
      (∀ t∈ball 0 (1/2), t≠0 → t^6*(F β).eval (φF β t/t)=1) ∧
      DifferentiableOn ℂ (gF β) (ball 0 (1/2)) ∧ gF β 0=1 ∧
      (∀ t∈ball 0 (1/2),gF β t^2=φF β t-t*deriv (φF β) t))
    (P:ℕ→ℂ→ℂ[X]) (hp0:∀ t,P 0 t=1)
    (hpS:∀ k t, P (k+1) t =
      (∑ j ∈ range (6*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2/(F t).derivative)*(P k t).derivative+C (1/2:ℂ)*((F t)^2/(F t).derivative).derivative*P k t)) :
    iteratedDeriv 12 (fun t:ℂ => ((C (1/2:ℂ)*P 2 0).scaleRoots t).eval (φ t)*g t) 0/((12:ℕ).factorial:ℂ) =
      ((6-1:ℂ)/(2*6))*(((6-1:ℂ)/(2*6))+1)/2 * (iteratedDeriv 12 g 0/((12:ℕ).factorial:ℂ)) -
      ((6-1:ℂ)/(2*6))*deriv (fun β => iteratedDeriv 6 (gF β) 0/((6:ℕ).factorial:ℂ)) 0 := by
  let Q : ℂ→ℂ[X] := fun t=>EHP.deformationQuotient (F t)
  have hP : P=EHP.sourceSqrtJet 6 Q := by
    funext k t
    induction k generalizing t with
    | zero => simpa only [EHP.sourceSqrtJet] using hp0 t
    | succ k ih =>
      have hk : P k=EHP.sourceSqrtJet 6 Q k := funext ih
      rw [hpS,hk]
      rfl
  have hB : C (1/2:ℂ)*P 2 0=EHP.sourceSqrtCoefficient 6 Q 2 := by
    rw [hP,EHP.sourceSqrtCoefficient]; norm_num
  let B := EHP.sourceSqrtCoefficient 6 Q 2
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hbase (t:ℂ) (ht:t∈ball 0 1) : (F t).Monic ∧ (F t).natDegree=6 := ⟨(hF t ht).1,(hF t ht).2.1⟩
  have hdeg : B.natDegree=12 := EHP.sourceSqrtCoefficient_natDegree 6 (by decide) Q (ball 0 1) h0
    (fun t ht => (EHP.deformationQuotient_family_degree 6 (by decide) F _ hbase t ht).le)
    (EHP.deformationQuotient_family_top_coeff 6 (by decide) F _ hbase) 2
  have hdiv (t:ℂ) (ht:t∈ball 0 1) :=
    division_coefficients (F t) (hF t ht).1 (hF t ht).2.1 (hF t ht).2.2.1
  let v : ℕ→ℂ := quotientVelocity p.coeff
  have ha (j:ℕ) (hj:j≤4) :
      HasDerivAt (fun t => (F t).coeff j) (remainderCoeff (F 0).coeff j) 0 := by
    rw [←(hdiv 0 h0).2 j hj]
    exact (hF 0 h0).2.2.2 j
  have hv (j:ℕ) (hj:j≤7) : HasDerivAt (fun t => (Q t).coeff j) (v j) 0 := by
    have h := quotientCoeff_hasDerivAt (fun t => (F t).coeff) ha j hj
    change HasDerivAt (fun t => quotientCoeff (F t).coeff j) (quotientVelocity (F 0).coeff j) 0 at h
    rw [hF0] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    exact (hdiv t ht).1 j hj
  have hq : (Q 0).coeff=quotientCoeff p.coeff := by
    funext j
    by_cases hj:j≤7
    · change (EHP.deformationQuotient (F 0)).coeff j = _
      have h := (hdiv 0 h0).1 j hj
      simpa only [hF0] using h
    · have hdq := EHP.deformationQuotient_natDegree p (by omega)
      rw [hd] at hdq
      change (EHP.deformationQuotient (F 0)).coeff j=_
      rw [hF0,coeff_eq_zero_of_natDegree_lt (by omega)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤j by omega)
      rw [Nat.add_comm 8 k]
      rfl
  have hBj (j:ℕ) (hj:j≤12) : B.coeff j=weightCoeff p.coeff j := by
    change (EHP.sourceSqrtCoefficient 6 Q 2).coeff j=_
    rw [EHP.sourceSqrtCoefficient_two_coeff 6 Q v hv j,hq]
    exact secondSourceWeight_eval p.coeff j hj
  obtain ⟨hA,hC,hjet⟩ := jets_of_exterior p hp hd hc 1 zero_lt_one φ g hφ hφ0 hrel hg hg0 hsq
  have hder : deriv (fun β=>iteratedDeriv 6 (gF β) 0/((6:ℕ).factorial:ℂ)) 0 =
      dApoly 6 p.coeff (remainderCoeff p.coeff) := by
    have hev : (fun β=>iteratedDeriv 6 (gF β) 0/((6:ℕ).factorial:ℂ)) =ᶠ[nhds 0]
        (fun β=>Apoly 6 (F β).coeff) := by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with β hβ
      have hβ' : β∈ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
      obtain ⟨hφ,hφ0,hr,hg,hg0,hg'⟩ := hEF β hβ
      exact (jets_of_exterior (F β) (hF β hβ').1 (hF β hβ').2.1 (hF β hβ').2.2.1
        (1/2) (by norm_num) (φF β) (gF β) hφ hφ0 hr hg hg0 hg').1
    have hd' := hasDerivAt_Apoly 6 (by decide) (by decide) (fun β=>(F β).coeff) _ 0
      (fun j=>(hF 0 h0).2.2.2 j)
    rw [hev.deriv_eq,hd'.deriv,hF0]
    have he := (division_coefficients p hp hd hc).2
    have hr : ∀ j≤4, (p^2%p.derivative).coeff j=remainderCoeff p.coeff j := he
    norm_num [dApoly, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide)]
  rw [hB]
  change iteratedDeriv 12 (fun t => (B.scaleRoots t).eval (φ t)*g t) 0/((12:ℕ).factorial:ℂ)=_
  rw [weighted_middle B 12 hdeg φ g (hφ.analyticOnNhd isOpen_ball 0 h0)
    (hg.analyticOnNhd isOpen_ball 0 h0),hC,hder]
  calc
    _ = ∑ j∈range (12+1),weightCoeff p.coeff j*exteriorWeight p.coeff j := by
      apply sum_congr rfl
      intro j hj
      have hj' : j≤12 := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [hBj j hj',hjet j hj']
    _ = _ := gamma_eq p.coeff
end Deg6
namespace Deg7
def quotientCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 24*(a 1)*(a 5)/343 + 30*(a 2)*(a 4)/343 + 16*(a 3)^2/343 - 92*(a 3)*(a 5)^2/2401 - 93*(a 4)^2*(a 5)/2401 + 100*(a 5)^4/16807
  | 1 => 2*(a 0)/7 + 20*(a 2)*(a 5)/343 + 24*(a 3)*(a 4)/343 - 76*(a 4)*(a 5)^2/2401
  | 2 => 13*(a 1)/49 + 16*(a 3)*(a 5)/343 + 9*(a 4)^2/343 - 20*(a 5)^3/2401
  | 3 => 12*(a 2)/49 + 12*(a 4)*(a 5)/343
  | 4 => 11*(a 3)/49 + 4*(a 5)^2/343
  | 5 => 10*(a 4)/49
  | 6 => 9*(a 5)/49
  | 7 => 0
  | 8 => 1/7
  | _ => 0

def remainderCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0)^2 - 24*(a 1)^2*(a 5)/343 - 30*(a 1)*(a 2)*(a 4)/343 - 16*(a 1)*(a 3)^2/343 + 92*(a 1)*(a 3)*(a 5)^2/2401 + 93*(a 1)*(a 4)^2*(a 5)/2401 - 100*(a 1)*(a 5)^4/16807
  | 1 => 12*(a 0)*(a 1)/7 - 68*(a 1)*(a 2)*(a 5)/343 - 24*(a 1)*(a 3)*(a 4)/343 + 76*(a 1)*(a 4)*(a 5)^2/2401 - 60*(a 2)^2*(a 4)/343 - 32*(a 2)*(a 3)^2/343 + 184*(a 2)*(a 3)*(a 5)^2/2401 + 186*(a 2)*(a 4)^2*(a 5)/2401 - 200*(a 2)*(a 5)^4/16807
  | 2 => 10*(a 0)*(a 2)/7 + 36*(a 1)^2/49 - 88*(a 1)*(a 3)*(a 5)/343 - 9*(a 1)*(a 4)^2/343 + 20*(a 1)*(a 5)^3/2401 - 40*(a 2)^2*(a 5)/343 - 138*(a 2)*(a 3)*(a 4)/343 + 152*(a 2)*(a 4)*(a 5)^2/2401 - 48*(a 3)^3/343 + 276*(a 3)^2*(a 5)^2/2401 + 279*(a 3)*(a 4)^2*(a 5)/2401 - 300*(a 3)*(a 5)^4/16807
  | 3 => 8*(a 0)*(a 3)/7 + 60*(a 1)*(a 2)/49 - 108*(a 1)*(a 4)*(a 5)/343 - 92*(a 2)*(a 3)*(a 5)/343 - 138*(a 2)*(a 4)^2/343 + 40*(a 2)*(a 5)^3/2401 - 136*(a 3)^2*(a 4)/343 + 596*(a 3)*(a 4)*(a 5)^2/2401 + 372*(a 4)^3*(a 5)/2401 - 400*(a 4)*(a 5)^4/16807
  | 4 => 6*(a 0)*(a 4)/7 + 48*(a 1)*(a 3)/49 - 124*(a 1)*(a 5)^2/343 + 25*(a 2)^2/49 - 254*(a 2)*(a 4)*(a 5)/343 - 128*(a 3)^2*(a 5)/343 - 123*(a 3)*(a 4)^2/343 + 520*(a 3)*(a 5)^3/2401 + 769*(a 4)^2*(a 5)^2/2401 - 500*(a 5)^5/16807
  | 5 => 4*(a 0)*(a 5)/7 + 36*(a 1)*(a 4)/49 + 40*(a 2)*(a 3)/49 - 108*(a 2)*(a 5)^2/343 - 220*(a 3)*(a 4)*(a 5)/343 - 36*(a 4)^3/343 + 460*(a 4)*(a 5)^3/2401
  | _ => 0

def quotientVelocity (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 384*(a 0)*(a 1)*(a 5)/2401 + 480*(a 0)*(a 2)*(a 4)/2401 + 256*(a 0)*(a 3)^2/2401 - 1472*(a 0)*(a 3)*(a 5)^2/16807 - 1488*(a 0)*(a 4)^2*(a 5)/16807 + 1600*(a 0)*(a 5)^4/117649 + 1944*(a 1)^2*(a 4)/16807 + 4320*(a 1)*(a 2)*(a 3)/16807 - 13464*(a 1)*(a 2)*(a 5)^2/117649 - 27504*(a 1)*(a 3)*(a 4)*(a 5)/117649 - 4482*(a 1)*(a 4)^3/117649 + 60864*(a 1)*(a 4)*(a 5)^3/823543 + 750*(a 2)^3/16807 - 2130*(a 2)^2*(a 4)*(a 5)/16807 - 14912*(a 2)*(a 3)^2*(a 5)/117649 - 15966*(a 2)*(a 3)*(a 4)^2/117649 + 9376*(a 2)*(a 3)*(a 5)^3/117649 + 102078*(a 2)*(a 4)^2*(a 5)^2/823543 - 66680*(a 2)*(a 5)^5/5764801 - 5792*(a 3)^3*(a 4)/117649 + 104152*(a 3)^2*(a 4)*(a 5)^2/823543 + 70236*(a 3)*(a 4)^3*(a 5)/823543 - 345992*(a 3)*(a 4)*(a 5)^4/5764801 + 3348*(a 4)^5/823543 - 234438*(a 4)^3*(a 5)^3/5764801 + 313800*(a 4)*(a 5)^6/40353607
  | 1 => 2*(a 0)^2/7 + 40*(a 0)*(a 2)*(a 5)/343 + 48*(a 0)*(a 3)*(a 4)/343 - 152*(a 0)*(a 4)*(a 5)^2/2401 + 384*(a 1)^2*(a 5)/16807 + 1740*(a 1)*(a 2)*(a 4)/16807 + 928*(a 1)*(a 3)^2/16807 - 7096*(a 1)*(a 3)*(a 5)^2/117649 - 6942*(a 1)*(a 4)^2*(a 5)/117649 + 8424*(a 1)*(a 5)^4/823543 + 200*(a 2)^2*(a 3)/2401 - 4860*(a 2)^2*(a 5)^2/117649 - 21544*(a 2)*(a 3)*(a 4)*(a 5)/117649 - 576*(a 2)*(a 4)^3/16807 + 48920*(a 2)*(a 4)*(a 5)^3/823543 - 576*(a 3)^3*(a 5)/16807 - 888*(a 3)^2*(a 4)^2/16807 + 27728*(a 3)^2*(a 5)^3/823543 + 81128*(a 3)*(a 4)^2*(a 5)^2/823543 - 57520*(a 3)*(a 5)^5/5764801 + 14400*(a 4)^4*(a 5)/823543 - 137964*(a 4)^2*(a 5)^4/5764801 + 38000*(a 5)^7/40353607
  | 2 => 156*(a 0)*(a 1)/343 + 192*(a 0)*(a 3)*(a 5)/2401 + 108*(a 0)*(a 4)^2/2401 - 240*(a 0)*(a 5)^3/16807 + 76*(a 1)*(a 2)*(a 5)/16807 + 1128*(a 1)*(a 3)*(a 4)/16807 - 5132*(a 1)*(a 4)*(a 5)^2/117649 - 330*(a 2)^2*(a 4)/16807 + 32*(a 2)*(a 3)^2/2401 - 3208*(a 2)*(a 3)*(a 5)^2/117649 - 4362*(a 2)*(a 4)^2*(a 5)/117649 + 4520*(a 2)*(a 5)^4/823543 - 8000*(a 3)^2*(a 4)*(a 5)/117649 - 2790*(a 3)*(a 4)^3/117649 + 39456*(a 3)*(a 4)*(a 5)^3/823543 + 21954*(a 4)^3*(a 5)^2/823543 - 43000*(a 4)*(a 5)^5/5764801
  | 3 => 120*(a 0)*(a 2)/343 + 120*(a 0)*(a 4)*(a 5)/2401 + 432*(a 1)^2/2401 - 480*(a 1)*(a 3)*(a 5)/16807 + 324*(a 1)*(a 4)^2/16807 - 1248*(a 1)*(a 5)^3/117649 - 180*(a 2)^2*(a 5)/16807 - 24*(a 2)*(a 3)*(a 4)/343 - 360*(a 2)*(a 4)*(a 5)^2/16807 - 576*(a 3)^3/16807 + 1776*(a 3)^2*(a 5)^2/117649 - 768*(a 3)*(a 4)^2*(a 5)/117649 + 2640*(a 3)*(a 5)^4/823543 - 432*(a 4)^4/117649 + 14748*(a 4)^2*(a 5)^3/823543 - 6000*(a 5)^6/5764801
  | 4 => 88*(a 0)*(a 3)/343 + 32*(a 0)*(a 5)^2/2401 + 660*(a 1)*(a 2)/2401 - 900*(a 1)*(a 4)*(a 5)/16807 - 692*(a 2)*(a 3)*(a 5)/16807 - 1518*(a 2)*(a 4)^2/16807 - 424*(a 2)*(a 5)^3/117649 - 1496*(a 3)^2*(a 4)/16807 + 4796*(a 3)*(a 4)*(a 5)^2/117649 + 3804*(a 4)^3*(a 5)/117649 - 720*(a 4)*(a 5)^4/823543
  | 5 => 60*(a 0)*(a 4)/343 + 480*(a 1)*(a 3)/2401 - 1240*(a 1)*(a 5)^2/16807 + 250*(a 2)^2/2401 - 2540*(a 2)*(a 4)*(a 5)/16807 - 1280*(a 3)^2*(a 5)/16807 - 1230*(a 3)*(a 4)^2/16807 + 5200*(a 3)*(a 5)^3/117649 + 7690*(a 4)^2*(a 5)^2/117649 - 5000*(a 5)^5/823543
  | 6 => 36*(a 0)*(a 5)/343 + 324*(a 1)*(a 4)/2401 + 360*(a 2)*(a 3)/2401 - 972*(a 2)*(a 5)^2/16807 - 1980*(a 3)*(a 4)*(a 5)/16807 - 324*(a 4)^3/16807 + 4140*(a 4)*(a 5)^3/117649
  | 7 => 0
  | 8 => 0
  | _ => 0

def weightCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 4*(a 0)^2/49 + 80*(a 0)*(a 2)*(a 5)/2401 + 96*(a 0)*(a 3)*(a 4)/2401 - 304*(a 0)*(a 4)*(a 5)^2/16807 + 36*(a 1)^2*(a 5)/2401 + 90*(a 1)*(a 2)*(a 4)/2401 + 48*(a 1)*(a 3)^2/2401 - 2180*(a 1)*(a 3)*(a 5)^2/117649 - 2232*(a 1)*(a 4)^2*(a 5)/117649 + 2516*(a 1)*(a 5)^4/823543 + 50*(a 2)^2*(a 3)/2401 - 1165*(a 2)^2*(a 5)^2/117649 - 718*(a 2)*(a 3)*(a 4)*(a 5)/16807 - 873*(a 2)*(a 4)^3/117649 + 1650*(a 2)*(a 4)*(a 5)^3/117649 - 880*(a 3)^3*(a 5)/117649 - 1410*(a 3)^2*(a 4)^2/117649 + 6036*(a 3)^2*(a 5)^3/823543 + 18668*(a 3)*(a 4)^2*(a 5)^2/823543 - 12660*(a 3)*(a 5)^5/5764801 + 909*(a 4)^4*(a 5)/235298 - 661*(a 4)^2*(a 5)^4/117649 + 8500*(a 5)^7/40353607
  | 1 => 104*(a 0)*(a 1)/343 + 128*(a 0)*(a 3)*(a 5)/2401 + 72*(a 0)*(a 4)^2/2401 - 160*(a 0)*(a 5)^3/16807 + 730*(a 1)*(a 2)*(a 5)/16807 + 876*(a 1)*(a 3)*(a 4)/16807 - 446*(a 1)*(a 4)*(a 5)^2/16807 + 375*(a 2)^2*(a 4)/16807 + 400*(a 2)*(a 3)^2/16807 - 60*(a 2)*(a 3)*(a 5)^2/2401 - 3135*(a 2)*(a 4)^2*(a 5)/117649 + 3660*(a 2)*(a 5)^4/823543 - 3328*(a 3)^2*(a 4)*(a 5)/117649 - 1179*(a 3)*(a 4)^3/117649 + 16376*(a 3)*(a 4)*(a 5)^3/823543 + 8619*(a 4)^3*(a 5)^2/823543 - 18180*(a 4)*(a 5)^5/5764801
  | 2 => 144*(a 0)*(a 2)/343 + 144*(a 0)*(a 4)*(a 5)/2401 + 493*(a 1)^2/2401 + 848*(a 1)*(a 3)*(a 5)/16807 + 477*(a 1)*(a 4)^2/16807 - 1168*(a 1)*(a 5)^3/117649 + 405*(a 2)^2*(a 5)/16807 + 108*(a 2)*(a 3)*(a 4)/2401 - 3042*(a 2)*(a 4)*(a 5)^2/117649 + 96*(a 3)^3/16807 - 1256*(a 3)^2*(a 5)^2/117649 - 387*(a 3)*(a 4)^2*(a 5)/16807 + 3536*(a 3)*(a 5)^4/823543 - 243*(a 4)^4/117649 + 7533*(a 4)^2*(a 5)^3/823543 - 2900*(a 5)^6/5764801
  | 3 => 176*(a 0)*(a 3)/343 + 64*(a 0)*(a 5)^2/2401 + 1206*(a 1)*(a 2)/2401 + 846*(a 1)*(a 4)*(a 5)/16807 + 860*(a 2)*(a 3)*(a 5)/16807 + 360*(a 2)*(a 4)^2/16807 - 944*(a 2)*(a 5)^3/117649 + 360*(a 3)^2*(a 4)/16807 - 2092*(a 3)*(a 4)*(a 5)^2/117649 - 468*(a 4)^3*(a 5)/117649 + 2224*(a 4)*(a 5)^4/823543
  | 4 => 200*(a 0)*(a 4)/343 + 2773*(a 1)*(a 3)/4802 + 356*(a 1)*(a 5)^2/16807 + 1381*(a 2)^2/4802 + 856*(a 2)*(a 4)*(a 5)/16807 + 64*(a 3)^2*(a 5)/2401 + 507*(a 3)*(a 4)^2/16807 - 568*(a 3)*(a 5)^3/117649 - 839*(a 4)^2*(a 5)^2/117649 + 60*(a 5)^5/823543
  | 5 => 216*(a 0)*(a 5)/343 + 218*(a 1)*(a 4)/343 + 1530*(a 2)*(a 3)/2401 + 522*(a 2)*(a 5)^2/16807 + 1244*(a 3)*(a 4)*(a 5)/16807 + 234*(a 4)^3/16807 - 1186*(a 4)*(a 5)^3/117649
  | 6 => 1623*(a 1)*(a 5)/2401 + 1650*(a 2)*(a 4)/2401 + 829*(a 3)^2/2401 + 736*(a 3)*(a 5)^2/16807 + 117*(a 4)^2*(a 5)/2401 - 500*(a 5)^4/117649
  | 7 => 32*(a 0)/49 + 254*(a 2)*(a 5)/343 + 1814*(a 3)*(a 4)/2401 + 762*(a 4)*(a 5)^2/16807
  | 8 => 481*(a 1)/686 + 3859*(a 3)*(a 5)/4802 + 979*(a 4)^2/2401 + 32*(a 5)^3/2401
  | 9 => 258*(a 2)/343 + 6*(a 4)*(a 5)/7
  | 10 => 275*(a 3)/343 + 1072*(a 5)^2/2401
  | 11 => 290*(a 4)/343
  | 12 => 603*(a 5)/686
  | 13 => 0
  | 14 => 22/49
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem division_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : p.coeff 6=0) :
    (∀ j≤8, (EHP.deformationQuotient p).coeff j = quotientCoeff p.coeff j) ∧
    (∀ j≤5, (EHP.deformationRemainder p).coeff j = remainderCoeff p.coeff j) := by
  have pt : p.coeff 7=1 := hd ▸ hp.coeff_natDegree
  have pz (j : ℕ) (hj : 7<j) : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have qd := EHP.deformationQuotient_natDegree p (by omega)
  have qz (j : ℕ) (hj : 8<j) : (EHP.deformationQuotient p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have rd := EHP.deformationRemainder_natDegree_lt p (by omega)
  have rz (j : ℕ) (hj : 5<j) : (EHP.deformationRemainder p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have eqn (j : ℕ) : (∑ i∈range (j+1), p.coeff i * p.coeff (j-i)) =
      (∑ i∈range (j+1), p.coeff (i+1) * ((i:ℂ)+1) * (EHP.deformationQuotient p).coeff (j-i))
        + (EHP.deformationRemainder p).coeff j := by
    have h := congrArg (fun f : ℂ[X] => f.coeff j) (EHP.deformation_division p)
    simpa only [pow_two,coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_derivative] using h
  have q8 : (EHP.deformationQuotient p).coeff 8 = 1/7 := by
    have h := eqn 14
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),pz 14 (by decide),pz 15 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),qz 13 (by decide),qz 14 (by decide),rz 14 (by decide)] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q7 : (EHP.deformationQuotient p).coeff 7 = 0 := by
    have h := eqn 13
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),pz 14 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),qz 13 (by decide),rz 13 (by decide),q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q6 : (EHP.deformationQuotient p).coeff 6 = 9*(p.coeff 5)/49 := by
    have h := eqn 12
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),rz 12 (by decide),q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q5 : (EHP.deformationQuotient p).coeff 5 = 10*(p.coeff 4)/49 := by
    have h := eqn 11
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),rz 11 (by decide),q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q4 : (EHP.deformationQuotient p).coeff 4 = 11*(p.coeff 3)/49 + 4*(p.coeff 5)^2/343 := by
    have h := eqn 10
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),qz 9 (by decide),qz 10 (by decide),rz 10 (by decide),q5,q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q3 : (EHP.deformationQuotient p).coeff 3 = 12*(p.coeff 2)/49 + 12*(p.coeff 4)*(p.coeff 5)/343 := by
    have h := eqn 9
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),qz 9 (by decide),rz 9 (by decide),q4,q5,q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q2 : (EHP.deformationQuotient p).coeff 2 = 13*(p.coeff 1)/49 + 16*(p.coeff 3)*(p.coeff 5)/343 + 9*(p.coeff 4)^2/343 - 20*(p.coeff 5)^3/2401 := by
    have h := eqn 8
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),pz 9 (by decide),rz 8 (by decide),q3,q4,q5,q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q1 : (EHP.deformationQuotient p).coeff 1 = 2*(p.coeff 0)/7 + 20*(p.coeff 2)*(p.coeff 5)/343 + 24*(p.coeff 3)*(p.coeff 4)/343 - 76*(p.coeff 4)*(p.coeff 5)^2/2401 := by
    have h := eqn 7
    norm_num [sum_range_succ,pt,hc,pz 8 (by decide),rz 7 (by decide),q2,q3,q4,q5,q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have q0 : (EHP.deformationQuotient p).coeff 0 = 24*(p.coeff 1)*(p.coeff 5)/343 + 30*(p.coeff 2)*(p.coeff 4)/343 + 16*(p.coeff 3)^2/343 - 92*(p.coeff 3)*(p.coeff 5)^2/2401 - 93*(p.coeff 4)^2*(p.coeff 5)/2401 + 100*(p.coeff 5)^4/16807 := by
    have h := eqn 6
    norm_num [sum_range_succ,pt,hc,rz 6 (by decide),q1,q2,q3,q4,q5,q6,q7,q8] at h
    first | exact h | exact h.symm | linear_combination -h/7
  have r5 : (EHP.deformationRemainder p).coeff 5 = 4*(p.coeff 0)*(p.coeff 5)/7 + 36*(p.coeff 1)*(p.coeff 4)/49 + 40*(p.coeff 2)*(p.coeff 3)/49 - 108*(p.coeff 2)*(p.coeff 5)^2/343 - 220*(p.coeff 3)*(p.coeff 4)*(p.coeff 5)/343 - 36*(p.coeff 4)^3/343 + 460*(p.coeff 4)*(p.coeff 5)^3/2401 := by
    have h := eqn 5
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3,q4,q5] at h
    first | exact h | exact h.symm | linear_combination -h
  have r4 : (EHP.deformationRemainder p).coeff 4 = 6*(p.coeff 0)*(p.coeff 4)/7 + 48*(p.coeff 1)*(p.coeff 3)/49 - 124*(p.coeff 1)*(p.coeff 5)^2/343 + 25*(p.coeff 2)^2/49 - 254*(p.coeff 2)*(p.coeff 4)*(p.coeff 5)/343 - 128*(p.coeff 3)^2*(p.coeff 5)/343 - 123*(p.coeff 3)*(p.coeff 4)^2/343 + 520*(p.coeff 3)*(p.coeff 5)^3/2401 + 769*(p.coeff 4)^2*(p.coeff 5)^2/2401 - 500*(p.coeff 5)^5/16807 := by
    have h := eqn 4
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3,q4] at h
    first | exact h | exact h.symm | linear_combination -h
  have r3 : (EHP.deformationRemainder p).coeff 3 = 8*(p.coeff 0)*(p.coeff 3)/7 + 60*(p.coeff 1)*(p.coeff 2)/49 - 108*(p.coeff 1)*(p.coeff 4)*(p.coeff 5)/343 - 92*(p.coeff 2)*(p.coeff 3)*(p.coeff 5)/343 - 138*(p.coeff 2)*(p.coeff 4)^2/343 + 40*(p.coeff 2)*(p.coeff 5)^3/2401 - 136*(p.coeff 3)^2*(p.coeff 4)/343 + 596*(p.coeff 3)*(p.coeff 4)*(p.coeff 5)^2/2401 + 372*(p.coeff 4)^3*(p.coeff 5)/2401 - 400*(p.coeff 4)*(p.coeff 5)^4/16807 := by
    have h := eqn 3
    norm_num [sum_range_succ,pt,hc,q0,q1,q2,q3] at h
    first | exact h | exact h.symm | linear_combination -h
  have r2 : (EHP.deformationRemainder p).coeff 2 = 10*(p.coeff 0)*(p.coeff 2)/7 + 36*(p.coeff 1)^2/49 - 88*(p.coeff 1)*(p.coeff 3)*(p.coeff 5)/343 - 9*(p.coeff 1)*(p.coeff 4)^2/343 + 20*(p.coeff 1)*(p.coeff 5)^3/2401 - 40*(p.coeff 2)^2*(p.coeff 5)/343 - 138*(p.coeff 2)*(p.coeff 3)*(p.coeff 4)/343 + 152*(p.coeff 2)*(p.coeff 4)*(p.coeff 5)^2/2401 - 48*(p.coeff 3)^3/343 + 276*(p.coeff 3)^2*(p.coeff 5)^2/2401 + 279*(p.coeff 3)*(p.coeff 4)^2*(p.coeff 5)/2401 - 300*(p.coeff 3)*(p.coeff 5)^4/16807 := by
    have h := eqn 2
    norm_num [sum_range_succ,pt,hc,q0,q1,q2] at h
    first | exact h | exact h.symm | linear_combination -h
  have r1 : (EHP.deformationRemainder p).coeff 1 = 12*(p.coeff 0)*(p.coeff 1)/7 - 68*(p.coeff 1)*(p.coeff 2)*(p.coeff 5)/343 - 24*(p.coeff 1)*(p.coeff 3)*(p.coeff 4)/343 + 76*(p.coeff 1)*(p.coeff 4)*(p.coeff 5)^2/2401 - 60*(p.coeff 2)^2*(p.coeff 4)/343 - 32*(p.coeff 2)*(p.coeff 3)^2/343 + 184*(p.coeff 2)*(p.coeff 3)*(p.coeff 5)^2/2401 + 186*(p.coeff 2)*(p.coeff 4)^2*(p.coeff 5)/2401 - 200*(p.coeff 2)*(p.coeff 5)^4/16807 := by
    have h := eqn 1
    norm_num [sum_range_succ,pt,hc,q0,q1] at h
    first | exact h | exact h.symm | linear_combination -h
  have r0 : (EHP.deformationRemainder p).coeff 0 = (p.coeff 0)^2 - 24*(p.coeff 1)^2*(p.coeff 5)/343 - 30*(p.coeff 1)*(p.coeff 2)*(p.coeff 4)/343 - 16*(p.coeff 1)*(p.coeff 3)^2/343 + 92*(p.coeff 1)*(p.coeff 3)*(p.coeff 5)^2/2401 + 93*(p.coeff 1)*(p.coeff 4)^2*(p.coeff 5)/2401 - 100*(p.coeff 1)*(p.coeff 5)^4/16807 := by
    have h := eqn 0
    norm_num [sum_range_succ,pt,hc,q0] at h
    first | exact h | exact h.symm | linear_combination -h
  constructor
  · intro j hj; interval_cases j <;> simp [quotientCoeff, q0,q1,q2,q3,q4,q5,q6,q7,q8]
  · intro j hj; interval_cases j <;> simp [remainderCoeff, r0,r1,r2,r3,r4,r5]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem quotientCoeff_hasDerivAt (a : ℂ → ℕ → ℂ)
    (ha : ∀ j≤5, HasDerivAt (fun t => a t j) (remainderCoeff (a 0) j) 0)
    (j : ℕ) (hj : j≤8) : HasDerivAt (fun t => quotientCoeff (a t) j)
      (quotientVelocity (a 0) j) 0 := by
  interval_cases j
  · have h := (((((((hasDerivAt_const (0:ℂ) (16/343:ℂ)).mul ((ha 3 (by decide)).pow 2)).add ((hasDerivAt_const (0:ℂ) (100/16807:ℂ)).mul ((ha 5 (by decide)).pow 4))).add (((hasDerivAt_const (0:ℂ) (-93/2401:ℂ)).mul (ha 5 (by decide))).mul ((ha 4 (by decide)).pow 2))).add (((hasDerivAt_const (0:ℂ) (-92/2401:ℂ)).mul (ha 3 (by decide))).mul ((ha 5 (by decide)).pow 2))).add (((hasDerivAt_const (0:ℂ) (24/343:ℂ)).mul (ha 1 (by decide))).mul (ha 5 (by decide)))).add (((hasDerivAt_const (0:ℂ) (30/343:ℂ)).mul (ha 2 (by decide))).mul (ha 4 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((((hasDerivAt_const (0:ℂ) (2/7:ℂ)).mul (ha 0 (by decide))).add (((hasDerivAt_const (0:ℂ) (-76/2401:ℂ)).mul (ha 4 (by decide))).mul ((ha 5 (by decide)).pow 2))).add (((hasDerivAt_const (0:ℂ) (20/343:ℂ)).mul (ha 2 (by decide))).mul (ha 5 (by decide)))).add (((hasDerivAt_const (0:ℂ) (24/343:ℂ)).mul (ha 3 (by decide))).mul (ha 4 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((((hasDerivAt_const (0:ℂ) (-20/2401:ℂ)).mul ((ha 5 (by decide)).pow 3)).add ((hasDerivAt_const (0:ℂ) (9/343:ℂ)).mul ((ha 4 (by decide)).pow 2))).add ((hasDerivAt_const (0:ℂ) (13/49:ℂ)).mul (ha 1 (by decide)))).add (((hasDerivAt_const (0:ℂ) (16/343:ℂ)).mul (ha 3 (by decide))).mul (ha 5 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (12/49:ℂ)).mul (ha 2 (by decide))).add (((hasDerivAt_const (0:ℂ) (12/343:ℂ)).mul (ha 4 (by decide))).mul (ha 5 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (((hasDerivAt_const (0:ℂ) (4/343:ℂ)).mul ((ha 5 (by decide)).pow 2)).add ((hasDerivAt_const (0:ℂ) (11/49:ℂ)).mul (ha 3 (by decide))))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (10/49:ℂ)).mul (ha 4 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := ((hasDerivAt_const (0:ℂ) (9/49:ℂ)).mul (ha 5 (by decide)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (0:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  · have h := (hasDerivAt_const (0:ℂ) (1/7:ℂ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num [quotientVelocity,remainderCoeff] <;> ring
    · filter_upwards with t
      norm_num [quotientCoeff,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem secondSourceWeight_eval (a : ℕ → ℂ) (j : ℕ) (hj : j≤14) :
    EHP.secondSourceWeight 7 (quotientCoeff a) (quotientVelocity a) j = weightCoeff a j := by
  interval_cases j <;> norm_num [EHP.secondSourceWeight,sum_range_succ,quotientCoeff,
    quotientVelocity,weightCoeff] <;> ring

end Deg7
namespace Deg7
open Jet114
def inverseCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(a 5)/7
  | 3 => -(a 4)/7
  | 4 => -(a 3)/7 + 2*(a 5)^2/49
  | 5 => -(a 2)/7 + 3*(a 4)*(a 5)/49
  | 6 => -(a 1)/7 + 2*(a 3)*(a 5)/49 + (a 4)^2/49 - 3*(a 5)^3/343
  | 7 => -(a 0)/7 + (a 2)*(a 5)/49 + (a 3)*(a 4)/49 - 4*(a 4)*(a 5)^2/343
  | 8 => 0
  | 9 => -(a 0)*(a 5)/49 - (a 1)*(a 4)/49 - (a 2)*(a 3)/49 + 3*(a 2)*(a 5)^2/343 + 6*(a 3)*(a 4)*(a 5)/343 + (a 4)^3/343 - 13*(a 4)*(a 5)^3/2401
  | 10 => -2*(a 0)*(a 4)/49 - 2*(a 1)*(a 3)/49 + 5*(a 1)*(a 5)^2/343 - (a 2)^2/49 + 10*(a 2)*(a 4)*(a 5)/343 + 5*(a 3)^2*(a 5)/343 + 5*(a 3)*(a 4)^2/343 - 20*(a 3)*(a 5)^3/2401 - 30*(a 4)^2*(a 5)^2/2401 + 19*(a 5)^5/16807
  | 11 => -3*(a 0)*(a 3)/49 + 6*(a 0)*(a 5)^2/343 - 3*(a 1)*(a 2)/49 + 12*(a 1)*(a 4)*(a 5)/343 + 12*(a 2)*(a 3)*(a 5)/343 + 6*(a 2)*(a 4)^2/343 - 22*(a 2)*(a 5)^3/2401 + 6*(a 3)^2*(a 4)/343 - 66*(a 3)*(a 4)*(a 5)^2/2401 - 22*(a 4)^3*(a 5)/2401 + 99*(a 4)*(a 5)^4/16807
  | 12 => -4*(a 0)*(a 2)/49 + 12*(a 0)*(a 4)*(a 5)/343 - 2*(a 1)^2/49 + 12*(a 1)*(a 3)*(a 5)/343 + 6*(a 1)*(a 4)^2/343 - 20*(a 1)*(a 5)^3/2401 + 6*(a 2)^2*(a 5)/343 + 12*(a 2)*(a 3)*(a 4)/343 - 60*(a 2)*(a 4)*(a 5)^2/2401 + 2*(a 3)^3/343 - 30*(a 3)^2*(a 5)^2/2401 - 60*(a 3)*(a 4)^2*(a 5)/2401 + 85*(a 3)*(a 5)^4/16807 - 5*(a 4)^4/2401 + 170*(a 4)^2*(a 5)^3/16807 - 68*(a 5)^6/117649
  | 13 => -5*(a 0)*(a 1)/49 + 10*(a 0)*(a 3)*(a 5)/343 + 5*(a 0)*(a 4)^2/343 - 15*(a 0)*(a 5)^3/2401 + 10*(a 1)*(a 2)*(a 5)/343 + 10*(a 1)*(a 3)*(a 4)/343 - 45*(a 1)*(a 4)*(a 5)^2/2401 + 5*(a 2)^2*(a 4)/343 + 5*(a 2)*(a 3)^2/343 - 45*(a 2)*(a 3)*(a 5)^2/2401 - 45*(a 2)*(a 4)^2*(a 5)/2401 + 60*(a 2)*(a 5)^4/16807 - 45*(a 3)^2*(a 4)*(a 5)/2401 - 15*(a 3)*(a 4)^3/2401 + 240*(a 3)*(a 4)*(a 5)^3/16807 + 120*(a 4)^3*(a 5)^2/16807 - 276*(a 4)*(a 5)^5/117649
  | 14 => -3*(a 0)^2/49 + 6*(a 0)*(a 2)*(a 5)/343 + 6*(a 0)*(a 3)*(a 4)/343 - 24*(a 0)*(a 4)*(a 5)^2/2401 + 3*(a 1)^2*(a 5)/343 + 6*(a 1)*(a 2)*(a 4)/343 + 3*(a 1)*(a 3)^2/343 - 24*(a 1)*(a 3)*(a 5)^2/2401 - 24*(a 1)*(a 4)^2*(a 5)/2401 + 30*(a 1)*(a 5)^4/16807 + 3*(a 2)^2*(a 3)/343 - 12*(a 2)^2*(a 5)^2/2401 - 48*(a 2)*(a 3)*(a 4)*(a 5)/2401 - 8*(a 2)*(a 4)^3/2401 + 120*(a 2)*(a 4)*(a 5)^3/16807 - 8*(a 3)^3*(a 5)/2401 - 12*(a 3)^2*(a 4)^2/2401 + 60*(a 3)^2*(a 5)^3/16807 + 180*(a 3)*(a 4)^2*(a 5)^2/16807 - 132*(a 3)*(a 5)^5/117649 + 30*(a 4)^4*(a 5)/16807 - 330*(a 4)^2*(a 5)^4/117649 + 638*(a 5)^7/5764801
  | _ => 0

def sqrtCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => (a 5)/14
  | 3 => (a 4)/7
  | 4 => 3*(a 3)/14 - 25*(a 5)^2/392
  | 5 => 2*(a 2)/7 - 13*(a 4)*(a 5)/98
  | 6 => 5*(a 1)/14 - 23*(a 3)*(a 5)/196 - 3*(a 4)^2/49 + 145*(a 5)^3/5488
  | 7 => 3*(a 0)/7 - 4*(a 2)*(a 5)/49 - 9*(a 3)*(a 4)/98 + 3*(a 4)*(a 5)^2/56
  | 8 => -5*(a 1)*(a 5)/196 - 2*(a 2)*(a 4)/49 - 9*(a 3)^2/392 + 121*(a 3)*(a 5)^2/5488 + 8*(a 4)^2*(a 5)/343 - 1205*(a 5)^4/307328
  | 9 => 5*(a 0)*(a 5)/98 + 3*(a 1)*(a 4)/98 + (a 2)*(a 3)/49 - 15*(a 2)*(a 5)^2/1372 - 25*(a 3)*(a 4)*(a 5)/1372 - (a 4)^3/343 + 215*(a 4)*(a 5)^3/38416
  | 10 => 6*(a 0)*(a 4)/49 + 3*(a 1)*(a 3)/28 - 225*(a 1)*(a 5)^2/5488 + 5*(a 2)^2/98 - 27*(a 2)*(a 4)*(a 5)/343 - 213*(a 3)^2*(a 5)/5488 - 27*(a 3)*(a 4)^2/686 + 1749*(a 3)*(a 5)^3/76832 + 657*(a 4)^2*(a 5)^2/19208 - 1919*(a 5)^5/614656
  | 11 => 3*(a 0)*(a 3)/14 - 25*(a 0)*(a 5)^2/392 + 10*(a 1)*(a 2)/49 - 173*(a 1)*(a 4)*(a 5)/1372 - 43*(a 2)*(a 3)*(a 5)/343 - 22*(a 2)*(a 4)^2/343 + 325*(a 2)*(a 5)^3/9604 - 177*(a 3)^2*(a 4)/2744 + 3945*(a 3)*(a 4)*(a 5)^2/38416 + 83*(a 4)^3*(a 5)/2401 - 6875*(a 4)*(a 5)^4/307328
  | 12 => 16*(a 0)*(a 2)/49 - 52*(a 0)*(a 4)*(a 5)/343 + 9*(a 1)^2/56 - 419*(a 1)*(a 3)*(a 5)/2744 - 27*(a 1)*(a 4)^2/343 + 2895*(a 1)*(a 5)^3/76832 - 15*(a 2)^2*(a 5)/196 - 55*(a 2)*(a 3)*(a 4)/343 + 159*(a 2)*(a 4)*(a 5)^2/1372 - 149*(a 3)^3/5488 + 8977*(a 3)^2*(a 5)^2/153664 + 569*(a 3)*(a 4)^2*(a 5)/4802 - 103671*(a 3)*(a 5)^4/4302592 + 24*(a 4)^4/2401 - 6543*(a 4)^2*(a 5)^3/134456 + 337667*(a 5)^6/120472576
  | 13 => 45*(a 0)*(a 1)/98 - 207*(a 0)*(a 3)*(a 5)/1372 - 27*(a 0)*(a 4)^2/343 + 1305*(a 0)*(a 5)^3/38416 - 15*(a 1)*(a 2)*(a 5)/98 - 225*(a 1)*(a 3)*(a 4)/1372 + 4101*(a 1)*(a 4)*(a 5)^2/38416 - 57*(a 2)^2*(a 4)/686 - 117*(a 2)*(a 3)^2/1372 + 2097*(a 2)*(a 3)*(a 5)^2/19208 + 267*(a 2)*(a 4)^2*(a 5)/2401 - 22865*(a 2)*(a 5)^4/1075648 + 4329*(a 3)^2*(a 4)*(a 5)/38416 + 183*(a 3)*(a 4)^3/4802 - 46785*(a 3)*(a 4)*(a 5)^3/537824 - 5917*(a 4)^3*(a 5)^2/134456 + 437949*(a 4)*(a 5)^5/30118144
  | 14 => 15*(a 0)^2/49 - 40*(a 0)*(a 2)*(a 5)/343 - 45*(a 0)*(a 3)*(a 4)/343 + 15*(a 0)*(a 4)*(a 5)^2/196 - 325*(a 1)^2*(a 5)/5488 - 47*(a 1)*(a 2)*(a 4)/343 - 393*(a 1)*(a 3)^2/5488 + 885*(a 1)*(a 3)*(a 5)^2/10976 + 795*(a 1)*(a 4)^2*(a 5)/9604 - 63825*(a 1)*(a 5)^4/4302592 - 101*(a 2)^2*(a 3)/1372 + 225*(a 2)^2*(a 5)^2/5488 + 825*(a 2)*(a 3)*(a 4)*(a 5)/4802 + 10*(a 2)*(a 4)^3/343 - 8355*(a 2)*(a 4)*(a 5)^3/134456 + 2245*(a 3)^3*(a 5)/76832 + 855*(a 3)^2*(a 4)^2/19208 - 67845*(a 3)^2*(a 5)^3/2151296 - 25815*(a 3)*(a 4)^2*(a 5)^2/268912 + 607911*(a 3)*(a 5)^5/60236288 - 545*(a 4)^4*(a 5)/33614 + 384555*(a 4)^2*(a 5)^4/15059072 - 11984425*(a 5)^7/11806312448
  | _ => 0

def exteriorWeight (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -3*(a 5)/14
  | 3 => -2*(a 4)/7
  | 4 => -5*(a 3)/14 + 71*(a 5)^2/392
  | 5 => -3*(a 2)/7 + 3*(a 4)*(a 5)/7
  | 6 => -(a 1)/2 + 97*(a 3)*(a 5)/196 + 12*(a 4)^2/49 - 907*(a 5)^3/5488
  | 7 => -4*(a 0)/7 + 55*(a 2)*(a 5)/98 + 27*(a 3)*(a 4)/49 - 109*(a 4)*(a 5)^2/196
  | 8 => 123*(a 1)*(a 5)/196 + 30*(a 2)*(a 4)/49 + 17*(a 3)^2/56 - 3383*(a 3)*(a 5)^2/5488 - 30*(a 4)^2*(a 5)/49 + 47435*(a 5)^4/307328
  | 9 => 34*(a 0)*(a 5)/49 + 33*(a 1)*(a 4)/49 + 65*(a 2)*(a 3)/98 - 1857*(a 2)*(a 5)^2/2744 - 131*(a 3)*(a 4)*(a 5)/98 - 76*(a 4)^3/343 + 12913*(a 4)*(a 5)^3/19208
  | 10 => 36*(a 0)*(a 4)/49 + 141*(a 1)*(a 3)/196 - 4045*(a 1)*(a 5)^2/5488 + 5*(a 2)^2/14 - 71*(a 2)*(a 4)*(a 5)/49 - 3953*(a 3)^2*(a 5)/5488 - 246*(a 3)*(a 4)^2/343 + 55869*(a 3)*(a 5)^3/76832 + 5213*(a 4)^2*(a 5)^2/4802 - 627205*(a 5)^5/4302592
  | 11 => 38*(a 0)*(a 3)/49 - 547*(a 0)*(a 5)^2/686 + 75*(a 1)*(a 2)/98 - 153*(a 1)*(a 4)*(a 5)/98 - 2119*(a 2)*(a 3)*(a 5)/1372 - 264*(a 2)*(a 4)^2/343 + 30043*(a 2)*(a 5)^3/38416 - 1051*(a 3)^2*(a 4)/1372 + 44669*(a 3)*(a 4)*(a 5)^2/19208 + 1854*(a 4)^3*(a 5)/2401 - 838035*(a 4)*(a 5)^4/1075648
  | 12 => 40*(a 0)*(a 2)/49 - 82*(a 0)*(a 4)*(a 5)/49 + 159*(a 1)^2/392 - 4523*(a 1)*(a 3)*(a 5)/2744 - 282*(a 1)*(a 4)^2/343 + 64303*(a 1)*(a 5)^3/76832 - 1125*(a 2)^2*(a 5)/1372 - 559*(a 2)*(a 3)*(a 4)/343 + 23817*(a 2)*(a 4)*(a 5)^2/9604 - 1485*(a 3)^3/5488 + 189745*(a 3)^2*(a 5)^2/153664 + 5911*(a 3)*(a 4)^2*(a 5)/2401 - 3568255*(a 3)*(a 5)^4/4302592 + 491*(a 4)^4/2401 - 111129*(a 4)^2*(a 5)^3/67228 + 16702755*(a 5)^6/120472576
  | 13 => 6*(a 0)*(a 1)/7 - 601*(a 0)*(a 3)*(a 5)/343 - 300*(a 0)*(a 4)^2/343 + 8565*(a 0)*(a 5)^3/9604 - 2381*(a 1)*(a 2)*(a 5)/1372 - 1185*(a 1)*(a 3)*(a 4)/686 + 50599*(a 1)*(a 4)*(a 5)^2/19208 - 295*(a 2)^2*(a 4)/343 - 2353*(a 2)*(a 3)^2/2744 + 100407*(a 2)*(a 3)*(a 5)^2/38416 + 6260*(a 2)*(a 4)^2*(a 5)/2401 - 1892185*(a 2)*(a 5)^4/2151296 + 49907*(a 3)^2*(a 4)*(a 5)/19208 + 2074*(a 3)*(a 4)^3/2401 - 940029*(a 3)*(a 4)*(a 5)^3/268912 - 58585*(a 4)^3*(a 5)^2/33614 + 1889165*(a 4)*(a 5)^5/2151296
  | 14 => 22*(a 0)^2/49 - 628*(a 0)*(a 2)*(a 5)/343 - 626*(a 0)*(a 3)*(a 4)/343 + 1913*(a 0)*(a 4)*(a 5)^2/686 - 5001*(a 1)^2*(a 5)/5488 - 621*(a 1)*(a 2)*(a 4)/343 - 4957*(a 1)*(a 3)^2/5488 + 30269*(a 1)*(a 3)*(a 5)^2/10976 + 6609*(a 1)*(a 4)^2*(a 5)/2401 - 4000485*(a 1)*(a 5)^4/4302592 - 1235*(a 2)^2*(a 3)/1372 + 1077*(a 2)^2*(a 5)^2/784 + 26263*(a 2)*(a 3)*(a 4)*(a 5)/4802 + 312*(a 2)*(a 4)^3/343 - 495513*(a 2)*(a 4)*(a 5)^3/134456 + 69837*(a 3)^3*(a 5)/76832 + 6533*(a 3)^2*(a 4)^2/4802 - 3951977*(a 3)^2*(a 5)^3/2151296 - 369633*(a 3)*(a 4)^2*(a 5)^2/67228 + 55684975*(a 3)*(a 5)^5/60236288 - 30729*(a 4)^4*(a 5)/33614 + 8678865*(a 4)^2*(a 5)^4/3764768 - 1564673885*(a 5)^7/11806312448
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem inverse_coefficients (a : ℕ → ℂ) (pt : a 7=1) (pc : a 6=0)
    (S : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 S=1)
    (heq : (∑ j ∈ range (7+1), PowerSeries.C (a j) * (PowerSeries.X^(7-j)*S^j))=1) :
    ∀ k≤14, PowerSeries.coeff k S = inverseCoeff a k := by
  have he (k:ℕ) : (∑ j∈range (7+1), a j *
      (if 7-j≤k then PowerSeries.coeff (k-(7-j)) (S^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.coeff k) heq
    simpa only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] using h
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih,g0]
  have hp2 : PowerSeries.coeff 1 (S^2) = 2*PowerSeries.coeff 1 S := by
    rw [show S^2 = S^1*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,pow_one] <;> ring
  have hp3 : PowerSeries.coeff 1 (S^3) = 3*PowerSeries.coeff 1 S := by
    rw [show S^3 = S^2*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp2] <;> ring
  have hp4 : PowerSeries.coeff 1 (S^4) = 4*PowerSeries.coeff 1 S := by
    rw [show S^4 = S^3*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp3] <;> ring
  have hp5 : PowerSeries.coeff 1 (S^5) = 5*PowerSeries.coeff 1 S := by
    rw [show S^5 = S^4*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp4] <;> ring
  have hp6 : PowerSeries.coeff 1 (S^6) = 6*PowerSeries.coeff 1 S := by
    rw [show S^6 = S^5*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp5] <;> ring
  have hp7 : PowerSeries.coeff 1 (S^7) = 7*PowerSeries.coeff 1 S := by
    rw [show S^7 = S^6*S by rw [←pow_succ], PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hp0,g0,hp6] <;> ring
  have g1 : PowerSeries.coeff 1 S=0 := by
    have h:=he 1
    norm_num [sum_range_succ,pt,pc,PowerSeries.coeff_one,hp7] at h
    first | exact h | linear_combination h/7
  have pw := coeff_power S g0 g1
  have g2 : PowerSeries.coeff 2 S = inverseCoeff a 2 := by
    have e := he 2
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 5 0 (by decide),pw 7 2 (by decide)] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g3 : PowerSeries.coeff 3 S = inverseCoeff a 3 := by
    have e := he 3
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 4 0 (by decide),pw 5 1 (by decide),pw 7 3 (by decide),g2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g4 : PowerSeries.coeff 4 S = inverseCoeff a 4 := by
    have e := he 4
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 3 0 (by decide),pw 4 1 (by decide),pw 5 2 (by decide),pw 7 4 (by decide),g2,g3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g5 : PowerSeries.coeff 5 S = inverseCoeff a 5 := by
    have e := he 5
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 2 0 (by decide),pw 3 1 (by decide),pw 4 2 (by decide),pw 5 3 (by decide),pw 7 5 (by decide),g2,g3,g4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g6 : PowerSeries.coeff 6 S = inverseCoeff a 6 := by
    have e := he 6
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 1 0 (by decide),pw 2 1 (by decide),pw 3 2 (by decide),pw 4 3 (by decide),pw 5 4 (by decide),pw 7 6 (by decide),g2,g3,g4,g5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g7 : PowerSeries.coeff 7 S = inverseCoeff a 7 := by
    have e := he 7
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 0 (by decide),pw 1 1 (by decide),pw 2 2 (by decide),pw 3 3 (by decide),pw 4 4 (by decide),pw 5 5 (by decide),pw 7 7 (by decide),g2,g3,g4,g5,g6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g8 : PowerSeries.coeff 8 S = inverseCoeff a 8 := by
    have e := he 8
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 1 (by decide),pw 1 2 (by decide),pw 2 3 (by decide),pw 3 4 (by decide),pw 4 5 (by decide),pw 5 6 (by decide),pw 7 8 (by decide),g2,g3,g4,g5,g6,g7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g9 : PowerSeries.coeff 9 S = inverseCoeff a 9 := by
    have e := he 9
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 2 (by decide),pw 1 3 (by decide),pw 2 4 (by decide),pw 3 5 (by decide),pw 4 6 (by decide),pw 5 7 (by decide),pw 7 9 (by decide),g2,g3,g4,g5,g6,g7,g8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g10 : PowerSeries.coeff 10 S = inverseCoeff a 10 := by
    have e := he 10
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 3 (by decide),pw 1 4 (by decide),pw 2 5 (by decide),pw 3 6 (by decide),pw 4 7 (by decide),pw 5 8 (by decide),pw 7 10 (by decide),g2,g3,g4,g5,g6,g7,g8,g9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g11 : PowerSeries.coeff 11 S = inverseCoeff a 11 := by
    have e := he 11
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 4 (by decide),pw 1 5 (by decide),pw 2 6 (by decide),pw 3 7 (by decide),pw 4 8 (by decide),pw 5 9 (by decide),pw 7 11 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g12 : PowerSeries.coeff 12 S = inverseCoeff a 12 := by
    have e := he 12
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 5 (by decide),pw 1 6 (by decide),pw 2 7 (by decide),pw 3 8 (by decide),pw 4 9 (by decide),pw 5 10 (by decide),pw 7 12 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10,g11] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g13 : PowerSeries.coeff 13 S = inverseCoeff a 13 := by
    have e := he 13
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 6 (by decide),pw 1 7 (by decide),pw 2 8 (by decide),pw 3 9 (by decide),pw 4 10 (by decide),pw 5 11 (by decide),pw 7 13 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  have g14 : PowerSeries.coeff 14 S = inverseCoeff a 14 := by
    have e := he 14
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 7 (by decide),pw 1 8 (by decide),pw 2 9 (by decide),pw 3 10 (by decide),pw 4 11 (by decide),pw 5 12 (by decide),pw 7 14 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13] at e ⊢
    first | exact e | exact e.symm | linear_combination e/7
  intro k hk
  interval_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact g4 | exact g5 | exact g6 | exact g7 | exact g8 | exact g9 | exact g10 | exact g11 | exact g12 | exact g13 | exact g14

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sqrt_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (se : ∀ k≤14, PowerSeries.coeff k S=inverseCoeff a k)
    (he : ∀ k,PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    ∀ k≤14, PowerSeries.coeff k G=sqrtCoeff a k := by
  have u1 : PowerSeries.coeff 1 G=sqrtCoeff a 1 := by
    have e:=he 1
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 1 (by decide),inverseCoeff,sqrtCoeff] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u2 : PowerSeries.coeff 2 G=sqrtCoeff a 2 := by
    have e:=he 2
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 2 (by decide),inverseCoeff,sqrtCoeff,u1] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u3 : PowerSeries.coeff 3 G=sqrtCoeff a 3 := by
    have e:=he 3
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 3 (by decide),inverseCoeff,sqrtCoeff,u1,u2] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u4 : PowerSeries.coeff 4 G=sqrtCoeff a 4 := by
    have e:=he 4
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 4 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u5 : PowerSeries.coeff 5 G=sqrtCoeff a 5 := by
    have e:=he 5
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 5 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u6 : PowerSeries.coeff 6 G=sqrtCoeff a 6 := by
    have e:=he 6
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 6 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u7 : PowerSeries.coeff 7 G=sqrtCoeff a 7 := by
    have e:=he 7
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 7 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u8 : PowerSeries.coeff 8 G=sqrtCoeff a 8 := by
    have e:=he 8
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 8 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u9 : PowerSeries.coeff 9 G=sqrtCoeff a 9 := by
    have e:=he 9
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 9 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u10 : PowerSeries.coeff 10 G=sqrtCoeff a 10 := by
    have e:=he 10
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 10 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u11 : PowerSeries.coeff 11 G=sqrtCoeff a 11 := by
    have e:=he 11
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 11 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u12 : PowerSeries.coeff 12 G=sqrtCoeff a 12 := by
    have e:=he 12
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 12 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u13 : PowerSeries.coeff 13 G=sqrtCoeff a 13 := by
    have e:=he 13
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 13 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  have u14 : PowerSeries.coeff 14 G=sqrtCoeff a 14 := by
    have e:=he 14
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    norm_num [sum_range_succ,g0,se 14 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13] at e ⊢
    first | exact e | exact e.symm | linear_combination e/2
  intro k hk
  interval_cases k <;> first | exact g0 | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6 | exact u7 | exact u8 | exact u9 | exact u10 | exact u11 | exact u12 | exact u13 | exact u14

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem weighted_coefficients (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (s0 : PowerSeries.coeff 0 S=1) (s1 : PowerSeries.coeff 1 S=0)
    (se : ∀ k≤14, PowerSeries.coeff k S=inverseCoeff a k)
    (ge : ∀ k≤14, PowerSeries.coeff k G=sqrtCoeff a k) :
    ∀ k≤14, PowerSeries.coeff k (S^k * G)=exteriorWeight a k := by
  have pw (m k : ℕ) (hk : k≤14) : PowerSeries.coeff k (S^m) =
      powerCoeff (m:ℂ) (inverseCoeff a) k := by
    rw [coeff_power S s0 s1 m k (by omega)]
    interval_cases k <;> simp (disch := decide) only [powerCoeff,se]
  intro k hk
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;> simp (disch := decide) only [sum_range_succ,Finset.sum_range_zero,
    Nat.reduceAdd,Nat.zero_sub,Nat.reduceSub,Nat.sub_zero,zero_add,pw,ge]
    <;> norm_num [powerCoeff,inverseCoeff,sqrtCoeff,exteriorWeight] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Aeq (a : ℕ → ℂ) : sqrtCoeff a 7 = Apoly 7 a := by
  simp [sqrtCoeff,Apoly] <;> ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem Beq (a : ℕ → ℂ) : sqrtCoeff a 14 = Bpoly 7 a := by
  simp [sqrtCoeff,Bpoly] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem gamma_eq (a:ℕ→ℂ) :
    (∑ j∈range (14+1),weightCoeff a j * exteriorWeight a j) =
      ((7-1:ℂ)/(2*7))*(((7-1:ℂ)/(2*7))+1)/2*Bpoly 7 a -
      ((7-1:ℂ)/(2*7))*dApoly 7 a (remainderCoeff a) := by
  norm_num [sum_range_succ,weightCoeff,exteriorWeight,Bpoly,dApoly,remainderCoeff] <;> ring
end Deg7
namespace Deg7
open Jet114
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem jets_of_exterior (q : ℂ[X]) (hqm : q.Monic) (hqd : q.natDegree=7) (hqc:q.coeff 6=0)
    (r : ℝ) (hr:0<r) (φ g:ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0=1)
    (hrel : ∀ t∈ball 0 r,t≠0 → t^7*q.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 r)) (hg0:g 0=1)
    (hsq : ∀ t∈ball 0 r,g t^2=φ t-t*deriv φ t) :
    (iteratedDeriv 7 g 0 / ((7:ℕ).factorial:ℂ) = Apoly 7 q.coeff) ∧
    (iteratedDeriv 14 g 0 / ((14:ℕ).factorial:ℂ) = Bpoly 7 q.coeff) ∧
    (∀ k≤14, PowerSeries.coeff k ((analyticTaylorSeries φ)^k * analyticTaylorSeries g)=exteriorWeight q.coeff k) := by
  obtain ⟨hS0,hG0,he,hg'⟩ := series_eq 7 q hqd r hr φ g hφ hφ0 hrel hg hg0 hsq
  have ht : q.coeff 7=1 := hqd ▸ hqm.coeff_natDegree
  have se := inverse_coefficients q.coeff ht hqc _ hS0 he
  have ge := sqrt_coefficients q.coeff _ _ hG0 se hg'
  have hS1 : PowerSeries.coeff 1 (analyticTaylorSeries φ)=0 := by simpa [inverseCoeff] using se 1 (by decide)
  refine ⟨?_,?_,weighted_coefficients q.coeff _ _ hS0 hS1 se ge⟩
  · rw [←analyticTaylorSeries_coeff, ge 7 (by decide), Aeq]
  · rw [←analyticTaylorSeries_coeff, ge 14 (by decide), Beq]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem second_identity (p : ℂ[X]) (hp:p.Monic) (hd:p.natDegree=7) (hc:p.coeff 6=0)
    (φ g : ℂ→ℂ) (F : ℂ→ℂ[X]) (φF gF : ℂ→ℂ→ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0:φ 0=1)
    (hrel:∀ t∈ball 0 1,t≠0→t^7*p.eval (φ t/t)=1)
    (hg:DifferentiableOn ℂ g (ball 0 1)) (hg0:g 0=1) (hsq:∀ t∈ball 0 1,g t^2=φ t-t*deriv φ t)
    (hF0:F 0=p)
    (hF:∀ β∈ball (0:ℂ) 1,(F β).Monic ∧ (F β).natDegree=7 ∧ (F β).coeff 6=0 ∧
      ∀ j,HasDerivAt (fun t => (F t).coeff j) (((F β)^2%(F β).derivative).coeff j) β)
    (hEF:∀ β∈ball (0:ℂ) (1/2),
      DifferentiableOn ℂ (φF β) (ball 0 (1/2)) ∧ φF β 0=1 ∧
      (∀ t∈ball 0 (1/2), t≠0 → t^7*(F β).eval (φF β t/t)=1) ∧
      DifferentiableOn ℂ (gF β) (ball 0 (1/2)) ∧ gF β 0=1 ∧
      (∀ t∈ball 0 (1/2),gF β t^2=φF β t-t*deriv (φF β) t))
    (P:ℕ→ℂ→ℂ[X]) (hp0:∀ t,P 0 t=1)
    (hpS:∀ k t, P (k+1) t =
      (∑ j ∈ range (7*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2/(F t).derivative)*(P k t).derivative+C (1/2:ℂ)*((F t)^2/(F t).derivative).derivative*P k t)) :
    iteratedDeriv 14 (fun t:ℂ => ((C (1/2:ℂ)*P 2 0).scaleRoots t).eval (φ t)*g t) 0/((14:ℕ).factorial:ℂ) =
      ((7-1:ℂ)/(2*7))*(((7-1:ℂ)/(2*7))+1)/2 * (iteratedDeriv 14 g 0/((14:ℕ).factorial:ℂ)) -
      ((7-1:ℂ)/(2*7))*deriv (fun β => iteratedDeriv 7 (gF β) 0/((7:ℕ).factorial:ℂ)) 0 := by
  let Q : ℂ→ℂ[X] := fun t=>EHP.deformationQuotient (F t)
  have hP : P=EHP.sourceSqrtJet 7 Q := by
    funext k t
    induction k generalizing t with
    | zero => simpa only [EHP.sourceSqrtJet] using hp0 t
    | succ k ih =>
      have hk : P k=EHP.sourceSqrtJet 7 Q k := funext ih
      rw [hpS,hk]
      rfl
  have hB : C (1/2:ℂ)*P 2 0=EHP.sourceSqrtCoefficient 7 Q 2 := by
    rw [hP,EHP.sourceSqrtCoefficient]; norm_num
  let B := EHP.sourceSqrtCoefficient 7 Q 2
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hbase (t:ℂ) (ht:t∈ball 0 1) : (F t).Monic ∧ (F t).natDegree=7 := ⟨(hF t ht).1,(hF t ht).2.1⟩
  have hdeg : B.natDegree=14 := EHP.sourceSqrtCoefficient_natDegree 7 (by decide) Q (ball 0 1) h0
    (fun t ht => (EHP.deformationQuotient_family_degree 7 (by decide) F _ hbase t ht).le)
    (EHP.deformationQuotient_family_top_coeff 7 (by decide) F _ hbase) 2
  have hdiv (t:ℂ) (ht:t∈ball 0 1) :=
    division_coefficients (F t) (hF t ht).1 (hF t ht).2.1 (hF t ht).2.2.1
  let v : ℕ→ℂ := quotientVelocity p.coeff
  have ha (j:ℕ) (hj:j≤5) :
      HasDerivAt (fun t => (F t).coeff j) (remainderCoeff (F 0).coeff j) 0 := by
    rw [←(hdiv 0 h0).2 j hj]
    exact (hF 0 h0).2.2.2 j
  have hv (j:ℕ) (hj:j≤8) : HasDerivAt (fun t => (Q t).coeff j) (v j) 0 := by
    have h := quotientCoeff_hasDerivAt (fun t => (F t).coeff) ha j hj
    change HasDerivAt (fun t => quotientCoeff (F t).coeff j) (quotientVelocity (F 0).coeff j) 0 at h
    rw [hF0] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    exact (hdiv t ht).1 j hj
  have hq : (Q 0).coeff=quotientCoeff p.coeff := by
    funext j
    by_cases hj:j≤8
    · change (EHP.deformationQuotient (F 0)).coeff j = _
      have h := (hdiv 0 h0).1 j hj
      simpa only [hF0] using h
    · have hdq := EHP.deformationQuotient_natDegree p (by omega)
      rw [hd] at hdq
      change (EHP.deformationQuotient (F 0)).coeff j=_
      rw [hF0,coeff_eq_zero_of_natDegree_lt (by omega)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 9≤j by omega)
      rw [Nat.add_comm 9 k]
      rfl
  have hBj (j:ℕ) (hj:j≤14) : B.coeff j=weightCoeff p.coeff j := by
    change (EHP.sourceSqrtCoefficient 7 Q 2).coeff j=_
    rw [EHP.sourceSqrtCoefficient_two_coeff 7 Q v hv j,hq]
    exact secondSourceWeight_eval p.coeff j hj
  obtain ⟨hA,hC,hjet⟩ := jets_of_exterior p hp hd hc 1 zero_lt_one φ g hφ hφ0 hrel hg hg0 hsq
  have hder : deriv (fun β=>iteratedDeriv 7 (gF β) 0/((7:ℕ).factorial:ℂ)) 0 =
      dApoly 7 p.coeff (remainderCoeff p.coeff) := by
    have hev : (fun β=>iteratedDeriv 7 (gF β) 0/((7:ℕ).factorial:ℂ)) =ᶠ[nhds 0]
        (fun β=>Apoly 7 (F β).coeff) := by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with β hβ
      have hβ' : β∈ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
      obtain ⟨hφ,hφ0,hr,hg,hg0,hg'⟩ := hEF β hβ
      exact (jets_of_exterior (F β) (hF β hβ').1 (hF β hβ').2.1 (hF β hβ').2.2.1
        (1/2) (by norm_num) (φF β) (gF β) hφ hφ0 hr hg hg0 hg').1
    have hd' := hasDerivAt_Apoly 7 (by decide) (by decide) (fun β=>(F β).coeff) _ 0
      (fun j=>(hF 0 h0).2.2.2 j)
    rw [hev.deriv_eq,hd'.deriv,hF0]
    have he := (division_coefficients p hp hd hc).2
    have hr : ∀ j≤5, (p^2%p.derivative).coeff j=remainderCoeff p.coeff j := he
    norm_num [dApoly, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide)]
  rw [hB]
  change iteratedDeriv 14 (fun t => (B.scaleRoots t).eval (φ t)*g t) 0/((14:ℕ).factorial:ℂ)=_
  rw [weighted_middle B 14 hdeg φ g (hφ.analyticOnNhd isOpen_ball 0 h0)
    (hg.analyticOnNhd isOpen_ball 0 h0),hC,hder]
  calc
    _ = ∑ j∈range (14+1),weightCoeff p.coeff j*exteriorWeight p.coeff j := by
      apply sum_congr rfl
      intro j hj
      have hj' : j≤14 := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [hBj j hj',hjet j hj']
    _ = _ := gamma_eq p.coeff
end Deg7
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro n hn5 hn7 E p hp hd hc hu φ g F φF gF hE hF0 hF hEF P hp0 hpS
  obtain ⟨hφ,hφ0,hrel,hg,hg0,hsq⟩ := hE
  dsimp only [E] at hEF
  interval_cases n
  · have h := Deg5.second_identity p hp hd hc φ g F φF gF hφ hφ0 hrel hg hg0 hsq hF0 hF hEF P hp0 hpS
    norm_num at h ⊢
    exact h
  · have h := Deg6.second_identity p hp hd hc φ g F φF gF hφ hφ0 hrel hg hg0 hsq hF0 hF hEF P hp0 hpS
    norm_num at h ⊢
    exact h
  · have h := Deg7.second_identity p hp hd hc φ g F φF gF hφ hφ0 hrel hg hg0 hsq hF0 hF hEF P hp0 hpS
    norm_num at h ⊢
    exact h
