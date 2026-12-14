import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
noncomputable section
namespace Jet114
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

theorem iteratedDeriv_power_mul_zero (n m : ℕ) (hnm : n < m)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t ^ m * f t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, if_neg him, Nat.cast_zero, mul_zero, zero_mul]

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

theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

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

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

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


set_option maxHeartbeats 4000000 in
theorem affine_identities_5 (a q R s : ℕ → ℂ) (α d m : ℂ) (hdm : d * m^5 = 1)
    (ha0 : a 0 = α + d*q 0) (haj : ∀ j, 1 ≤ j → a j = d*m^j*q j)
    (hR0 : R 0 = α^2 + 2*α*d*q 0 + d^2*s 0)
    (hRj : ∀ j, 1 ≤ j → R j = 2*α*d*m^j*(1 - (j:ℂ)/5)*q j + d^2*m^j*s j) :
    Apoly 5 a = ((5:ℂ)-1)/(2*5)*α + d*Apoly 5 q ∧
    Bpoly 5 a = ((5:ℂ)-1)/(2*5)*(((5:ℂ)-1)/(2*5)+1)/2*α^2 +
      (((5:ℂ)-1)/(2*5)+1)*d*α*Apoly 5 q + d^2*Bpoly 5 q ∧
    dApoly 5 a R = ((5:ℂ)-1)/(2*5)*α^2 + 2*d*α*Apoly 5 q + d^2*dApoly 5 q s := by
  simp only [Apoly, Bpoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  simp only [ha0, haj 1 (by norm_num), haj 2 (by norm_num), haj 3 (by norm_num), hR0, hRj 1 (by norm_num), hRj 2 (by norm_num), hRj 3 (by norm_num)]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-d*(q 2)*(q 3)/10) * hdm
  · linear_combination (-7*α*d*(q 2)*(q 3)/50 - 14357*d^4*m^10*(q 3)^5/4000000 + 621*d^3*m^5*(q 1)*(q 3)^3/20000 + 481*d^3*m^5*(q 2)^2*(q 3)^2/10000 - 14357*d^3*m^5*(q 3)^5/4000000 - 7*d^2*(q 0)*(q 2)*(q 3)/50 - 29*d^2*(q 1)^2*(q 3)/400 - 39*d^2*(q 1)*(q 2)^2/500 + 621*d^2*(q 1)*(q 3)^3/20000 + 481*d^2*(q 2)^2*(q 3)^2/10000 - 14357*d^2*(q 3)^5/4000000) * hdm
  · linear_combination (-α*d*(q 2)*(q 3)/5 - d^2*(q 2)*(s 3)/10 - d^2*(q 3)*(s 2)/10) * hdm

set_option maxHeartbeats 4000000 in
theorem affine_identities_6 (a q R s : ℕ → ℂ) (α d m : ℂ) (hdm : d * m^6 = 1)
    (ha0 : a 0 = α + d*q 0) (haj : ∀ j, 1 ≤ j → a j = d*m^j*q j)
    (hR0 : R 0 = α^2 + 2*α*d*q 0 + d^2*s 0)
    (hRj : ∀ j, 1 ≤ j → R j = 2*α*d*m^j*(1 - (j:ℂ)/6)*q j + d^2*m^j*s j) :
    Apoly 6 a = ((6:ℂ)-1)/(2*6)*α + d*Apoly 6 q ∧
    Bpoly 6 a = ((6:ℂ)-1)/(2*6)*(((6:ℂ)-1)/(2*6)+1)/2*α^2 +
      (((6:ℂ)-1)/(2*6)+1)*d*α*Apoly 6 q + d^2*Bpoly 6 q ∧
    dApoly 6 a R = ((6:ℂ)-1)/(2*6)*α^2 + 2*d*α*Apoly 6 q + d^2*dApoly 6 q s := by
  simp only [Apoly, Bpoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  simp only [ha0, haj 1 (by norm_num), haj 2 (by norm_num), haj 3 (by norm_num), haj 4 (by norm_num), hR0, hRj 1 (by norm_num), hRj 2 (by norm_num), hRj 3 (by norm_num), hRj 4 (by norm_num)]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (197*d^2*m^6*(q 4)^3/10368 - 13*d*(q 2)*(q 4)/144 - 7*d*(q 3)^2/144 + 197*d*(q 4)^3/10368) * hdm
  · linear_combination (3349*α*d^2*m^6*(q 4)^3/124416 - 221*α*d*(q 2)*(q 4)/1728 - 119*α*d*(q 3)^2/1728 + 3349*α*d*(q 4)^3/124416 + 772193*d^5*m^18*(q 4)^6/429981696 - 98645*d^4*m^12*(q 2)*(q 4)^4/5971968 - 50255*d^4*m^12*(q 3)^2*(q 4)^3/1492992 + 772193*d^4*m^12*(q 4)^6/429981696 + 3349*d^3*m^6*(q 0)*(q 4)^3/124416 + 1799*d^3*m^6*(q 1)*(q 3)*(q 4)^2/20736 + 409*d^3*m^6*(q 2)^2*(q 4)^2/9216 + 1891*d^3*m^6*(q 2)*(q 3)^2*(q 4)/20736 - 98645*d^3*m^6*(q 2)*(q 4)^4/5971968 + 967*d^3*m^6*(q 3)^4/124416 - 50255*d^3*m^6*(q 3)^2*(q 4)^3/1492992 + 772193*d^3*m^6*(q 4)^6/429981696 - 221*d^2*(q 0)*(q 2)*(q 4)/1728 - 119*d^2*(q 0)*(q 3)^2/1728 + 3349*d^2*(q 0)*(q 4)^3/124416 - 113*d^2*(q 1)^2*(q 4)/1728 - 127*d^2*(q 1)*(q 2)*(q 3)/864 + 1799*d^2*(q 1)*(q 3)*(q 4)^2/20736 - 265*d^2*(q 2)^3/10368 + 409*d^2*(q 2)^2*(q 4)^2/9216 + 1891*d^2*(q 2)*(q 3)^2*(q 4)/20736 - 98645*d^2*(q 2)*(q 4)^4/5971968 + 967*d^2*(q 3)^4/124416 - 50255*d^2*(q 3)^2*(q 4)^3/1492992 + 772193*d^2*(q 4)^6/429981696) * hdm
  · linear_combination (197*α*d^2*m^6*(q 4)^3/5184 - 13*α*d*(q 2)*(q 4)/72 - 7*α*d*(q 3)^2/72 + 197*α*d*(q 4)^3/5184 + 197*d^3*m^6*(q 4)^2*(s 4)/3456 - 13*d^2*(q 2)*(s 4)/144 - 7*d^2*(q 3)*(s 3)/72 + 197*d^2*(q 4)^2*(s 4)/3456 - 13*d^2*(q 4)*(s 2)/144) * hdm

set_option maxHeartbeats 4000000 in
theorem affine_identities_7 (a q R s : ℕ → ℂ) (α d m : ℂ) (hdm : d * m^7 = 1)
    (ha0 : a 0 = α + d*q 0) (haj : ∀ j, 1 ≤ j → a j = d*m^j*q j)
    (hR0 : R 0 = α^2 + 2*α*d*q 0 + d^2*s 0)
    (hRj : ∀ j, 1 ≤ j → R j = 2*α*d*m^j*(1 - (j:ℂ)/7)*q j + d^2*m^j*s j) :
    Apoly 7 a = ((7:ℂ)-1)/(2*7)*α + d*Apoly 7 q ∧
    Bpoly 7 a = ((7:ℂ)-1)/(2*7)*(((7:ℂ)-1)/(2*7)+1)/2*α^2 +
      (((7:ℂ)-1)/(2*7)+1)*d*α*Apoly 7 q + d^2*Bpoly 7 q ∧
    dApoly 7 a R = ((7:ℂ)-1)/(2*7)*α^2 + 2*d*α*Apoly 7 q + d^2*dApoly 7 q s := by
  simp only [Apoly, Bpoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  simp only [ha0, haj 1 (by norm_num), haj 2 (by norm_num), haj 3 (by norm_num), haj 4 (by norm_num), haj 5 (by norm_num), hR0, hRj 1 (by norm_num), hRj 2 (by norm_num), hRj 3 (by norm_num), hRj 4 (by norm_num), hRj 5 (by norm_num)]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (3*d^2*m^7*(q 4)*(q 5)^2/56 - 4*d*(q 2)*(q 5)/49 - 9*d*(q 3)*(q 4)/98 + 3*d*(q 4)*(q 5)^2/56) * hdm
  · linear_combination (15*α*d^2*m^7*(q 4)*(q 5)^2/196 - 40*α*d*(q 2)*(q 5)/343 - 45*α*d*(q 3)*(q 4)/343 + 15*α*d*(q 4)*(q 5)^2/196 - 11984425*d^6*m^28*(q 5)^7/11806312448 + 607911*d^5*m^21*(q 3)*(q 5)^5/60236288 + 384555*d^5*m^21*(q 4)^2*(q 5)^4/15059072 - 11984425*d^5*m^21*(q 5)^7/11806312448 - 63825*d^4*m^14*(q 1)*(q 5)^4/4302592 - 8355*d^4*m^14*(q 2)*(q 4)*(q 5)^3/134456 - 67845*d^4*m^14*(q 3)^2*(q 5)^3/2151296 - 25815*d^4*m^14*(q 3)*(q 4)^2*(q 5)^2/268912 + 607911*d^4*m^14*(q 3)*(q 5)^5/60236288 - 545*d^4*m^14*(q 4)^4*(q 5)/33614 + 384555*d^4*m^14*(q 4)^2*(q 5)^4/15059072 - 11984425*d^4*m^14*(q 5)^7/11806312448 + 15*d^3*m^7*(q 0)*(q 4)*(q 5)^2/196 + 885*d^3*m^7*(q 1)*(q 3)*(q 5)^2/10976 + 795*d^3*m^7*(q 1)*(q 4)^2*(q 5)/9604 - 63825*d^3*m^7*(q 1)*(q 5)^4/4302592 + 225*d^3*m^7*(q 2)^2*(q 5)^2/5488 + 825*d^3*m^7*(q 2)*(q 3)*(q 4)*(q 5)/4802 + 10*d^3*m^7*(q 2)*(q 4)^3/343 - 8355*d^3*m^7*(q 2)*(q 4)*(q 5)^3/134456 + 2245*d^3*m^7*(q 3)^3*(q 5)/76832 + 855*d^3*m^7*(q 3)^2*(q 4)^2/19208 - 67845*d^3*m^7*(q 3)^2*(q 5)^3/2151296 - 25815*d^3*m^7*(q 3)*(q 4)^2*(q 5)^2/268912 + 607911*d^3*m^7*(q 3)*(q 5)^5/60236288 - 545*d^3*m^7*(q 4)^4*(q 5)/33614 + 384555*d^3*m^7*(q 4)^2*(q 5)^4/15059072 - 11984425*d^3*m^7*(q 5)^7/11806312448 - 40*d^2*(q 0)*(q 2)*(q 5)/343 - 45*d^2*(q 0)*(q 3)*(q 4)/343 + 15*d^2*(q 0)*(q 4)*(q 5)^2/196 - 325*d^2*(q 1)^2*(q 5)/5488 - 47*d^2*(q 1)*(q 2)*(q 4)/343 - 393*d^2*(q 1)*(q 3)^2/5488 + 885*d^2*(q 1)*(q 3)*(q 5)^2/10976 + 795*d^2*(q 1)*(q 4)^2*(q 5)/9604 - 63825*d^2*(q 1)*(q 5)^4/4302592 - 101*d^2*(q 2)^2*(q 3)/1372 + 225*d^2*(q 2)^2*(q 5)^2/5488 + 825*d^2*(q 2)*(q 3)*(q 4)*(q 5)/4802 + 10*d^2*(q 2)*(q 4)^3/343 - 8355*d^2*(q 2)*(q 4)*(q 5)^3/134456 + 2245*d^2*(q 3)^3*(q 5)/76832 + 855*d^2*(q 3)^2*(q 4)^2/19208 - 67845*d^2*(q 3)^2*(q 5)^3/2151296 - 25815*d^2*(q 3)*(q 4)^2*(q 5)^2/268912 + 607911*d^2*(q 3)*(q 5)^5/60236288 - 545*d^2*(q 4)^4*(q 5)/33614 + 384555*d^2*(q 4)^2*(q 5)^4/15059072 - 11984425*d^2*(q 5)^7/11806312448) * hdm
  · linear_combination (3*α*d^2*m^7*(q 4)*(q 5)^2/28 - 8*α*d*(q 2)*(q 5)/49 - 9*α*d*(q 3)*(q 4)/49 + 3*α*d*(q 4)*(q 5)^2/28 + 3*d^3*m^7*(q 4)*(q 5)*(s 5)/28 + 3*d^3*m^7*(q 5)^2*(s 4)/56 - 4*d^2*(q 2)*(s 5)/49 - 9*d^2*(q 3)*(s 4)/98 + 3*d^2*(q 4)*(q 5)*(s 5)/28 - 9*d^2*(q 4)*(s 3)/98 + 3*d^2*(q 5)^2*(s 4)/56 - 4*d^2*(q 5)*(s 2)/49) * hdm

theorem coeff_X_mul_derivative (Q : ℂ[X]) (j : ℕ) :
    (X * Q.derivative).coeff j = (j:ℂ) * Q.coeff j := by
  cases j with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Remainder of `P^2` modulo `P'` for an affine image `P = α + d Q(m z)` of a centered monic `Q`. -/
theorem sq_mod_derivative_affine (Q : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (hQ : Q.Monic)
    (hd : Q.natDegree = n) (hc : Q.coeff (n-1) = 0) (α d m : ℂ) (hd0 : d ≠ 0) (hm0 : m ≠ 0) :
    (C α + C d * Q.comp (C m * X))^2 % (C α + C d * Q.comp (C m * X)).derivative =
      C (α^2) + C (2*α*d) * (Q - C (1/(n:ℂ)) * (X * Q.derivative)).comp (C m * X) +
        C (d^2) * (Q^2 % Q.derivative).comp (C m * X) := by
  set P := C α + C d * Q.comp (C m * X) with hPdef
  set RHS := C (α^2) + C (2*α*d) * (Q - C (1/(n:ℂ)) * (X * Q.derivative)).comp (C m * X) +
        C (d^2) * (Q^2 % Q.derivative).comp (C m * X) with hRdef
  have htop : Q.coeff n = 1 := hd ▸ hQ.coeff_natDegree
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hP' : P.derivative = C (d*m) * Q.derivative.comp (C m * X) := by
    simp only [hPdef, derivative_add, derivative_C, zero_add, derivative_mul, derivative_comp,
      derivative_X, mul_one, zero_mul, C_mul]
    ring
  have hQ'0 : Q.derivative ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.coeff (n-1)) h0
    simp only [coeff_derivative, coeff_zero, show n - 1 + 1 = n by omega, htop, one_mul] at this
    have : ((n - 1 : ℕ) : ℂ) + 1 = 0 := this
    rw [show ((n - 1 : ℕ) : ℂ) + 1 = (n:ℂ) by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring] at this
    exact hn0 this
  have hcoefP' : P.derivative.coeff (n-1) = d*m^n*n := by
    rw [hP', coeff_C_mul, comp_C_mul_X_coeff, coeff_derivative, show n - 1 + 1 = n by omega, htop]
    rw [show m ^ n = m * m^(n-1) by rw [← pow_succ', show n - 1 + 1 = n by omega]]
    rw [show ((n - 1 : ℕ) : ℂ) + 1 = (n:ℂ) by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring]
    ring
  have hP'0 : P.derivative ≠ 0 := by
    intro h0; have := hcoefP'; rw [h0, coeff_zero] at this
    exact (mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero _ hm0)) hn0) this.symm
  have hdegP' : ((n-1 : ℕ) : WithBot ℕ) ≤ P.derivative.degree := by
    apply le_degree_of_ne_zero; rw [hcoefP']
    exact mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero _ hm0)) hn0
  have hmoddeg : (Q^2 % Q.derivative).degree < ((n-1 : ℕ) : WithBot ℕ) := by
    have h1 := degree_mod_lt (Q^2) hQ'0
    have h2 : Q.derivative.degree ≤ ((n-1 : ℕ) : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]; intro k hk
      have hk' : n - 1 < k := by exact_mod_cast hk
      rw [coeff_derivative, Q.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact lt_of_lt_of_le h1 h2
  have hRdeg : RHS.degree < ((n-1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro k hk
    have hk1 : 1 ≤ k := by omega
    simp only [hRdef, coeff_add, coeff_C_mul, comp_C_mul_X_coeff, coeff_sub,
      coeff_X_mul_derivative, coeff_C, show k ≠ 0 by omega, if_false]
    have hmod0 : (Q^2 % Q.derivative).coeff k = 0 := by
      rw [degree_lt_iff_coeff_zero] at hmoddeg; exact hmoddeg k hk
    rw [hmod0]
    rcases Nat.lt_or_ge n k with hkn | hkn
    · rw [Q.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    · rcases (show k = n - 1 ∨ k = n by omega) with rfl | rfl
      · rw [hc]; ring
      · rw [htop]; field_simp; ring
  have hdvd : P.derivative ∣ P^2 - RHS := by
    have hdm := EuclideanDomain.div_add_mod (Q^2) Q.derivative
    have hcomp := congrArg (fun f => f.comp (C m * X)) hdm
    simp only [add_comp, mul_comp, pow_comp] at hcomp
    refine ⟨C (d*m)⁻¹ * (C 2 * C α * C d * C m * C (1/(n:ℂ)) * X + C (d^2) * (Q^2 / Q.derivative).comp (C m * X)), ?_⟩
    rw [hP']
    have hCi : C (d*m) * C (d*m)⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ (mul_ne_zero hd0 hm0), C_1]
    simp only [hPdef, hRdef, sub_comp, mul_comp, X_comp, C_comp, pow_two] at hcomp ⊢
    simp only [C_mul, C_pow, C_ofNat] at hCi ⊢
    linear_combination (-(C d * C d)) * hcomp +
      (-(Q.derivative.comp (C m * X)) * (2 * C α * C d * C m * C (1/(n:ℂ)) * X +
        C d * C d * (Q * Q / Q.derivative).comp (C m * X))) * hCi
  rw [Polynomial.mod_eq_of_dvd_sub hdvd, (Polynomial.mod_eq_self_iff hP'0).2 (lt_of_lt_of_le hRdeg hdegP')]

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

theorem affine_identities (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7) (a q R s : ℕ → ℂ) (α d m : ℂ)
    (hdm : d * m^n = 1) (ha0 : a 0 = α + d*q 0) (haj : ∀ j, 1 ≤ j → a j = d*m^j*q j)
    (hR0 : R 0 = α^2 + 2*α*d*q 0 + d^2*s 0)
    (hRj : ∀ j, 1 ≤ j → R j = 2*α*d*m^j*(1 - (j:ℂ)/(n:ℂ))*q j + d^2*m^j*s j) :
    Apoly n a = ((n:ℂ)-1)/(2*n)*α + d*Apoly n q ∧
    Bpoly n a = ((n:ℂ)-1)/(2*n)*(((n:ℂ)-1)/(2*n)+1)/2*α^2 +
      (((n:ℂ)-1)/(2*n)+1)*d*α*Apoly n q + d^2*Bpoly n q ∧
    dApoly n a R = ((n:ℂ)-1)/(2*n)*α^2 + 2*d*α*Apoly n q + d^2*dApoly n q s := by
  interval_cases n
  · have := affine_identities_5 a q R s α d m hdm ha0 haj hR0 (fun j hj => by rw [hRj j hj]; push_cast; ring)
    push_cast; exact this
  · have := affine_identities_6 a q R s α d m hdm ha0 haj hR0 (fun j hj => by rw [hRj j hj]; push_cast; ring)
    push_cast; exact this
  · have := affine_identities_7 a q R s α d m hdm ha0 haj hR0 (fun j hj => by rw [hRj j hj]; push_cast; ring)
    push_cast; exact this
set_option maxHeartbeats 12000000 in
theorem jets5 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 4 = 0) (htop : a 5 = 1)
    (he : (∑ j ∈ Finset.range (5+1), PowerSeries.C (a j) * (PowerSeries.X^(5-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 5 G = Apoly 5 a ∧ PowerSeries.coeff 10 G = Bpoly 5 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp5_1] at h
    first | exact h | linear_combination h / 5
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 3)/5 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp4_1, hp5_2] at h
    first | exact h | linear_combination h / 5
  have hg2 : PowerSeries.coeff 2 G = (a 3)/10 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 2)/5 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp3_1, hp4_2, hp5_3] at h
    first | exact h | linear_combination h / 5
  have hg3 : PowerSeries.coeff 3 G = (a 2)/5 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 3)^2/25 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = 3*(a 3)^2/25 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = 6*(a 3)^2/25 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 2*(a 3)^2/5 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 1)/5 + (a 3)^2/25 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp2_1, hp3_2, hp4_3, hp5_4] at h
    first | exact h | linear_combination h / 5
  have hg4 : PowerSeries.coeff 4 G = 3*(a 1)/10 - 13*(a 3)^2/200 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = 2*(a 2)*(a 3)/25 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = 6*(a 2)*(a 3)/25 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = 12*(a 2)*(a 3)/25 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 4*(a 2)*(a 3)/5 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 0)/5 + (a 2)*(a 3)/25 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp2_2, hp3_3, hp4_4, hp5_5] at h
    first | exact h | linear_combination h / 5
  have hg5 : PowerSeries.coeff 5 G = 2*(a 0)/5 - (a 2)*(a 3)/10 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  have hp2_6 : PowerSeries.coeff 6 (S^2) = 2*(a 1)*(a 3)/25 + (a 2)^2/25 - 2*(a 3)^3/125 + 2*(PowerSeries.coeff 6 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, pow_one] <;> ring
  have hp3_6 : PowerSeries.coeff 6 (S^3) = 6*(a 1)*(a 3)/25 + 3*(a 2)^2/25 - 7*(a 3)^3/125 + 3*(PowerSeries.coeff 6 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6] <;> ring
  have hp4_6 : PowerSeries.coeff 6 (S^4) = 12*(a 1)*(a 3)/25 + 6*(a 2)^2/25 - 16*(a 3)^3/125 + 4*(PowerSeries.coeff 6 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6] <;> ring
  have hp5_6 : PowerSeries.coeff 6 (S^5) = 4*(a 1)*(a 3)/5 + 2*(a 2)^2/5 - 6*(a 3)^3/25 + 5*(PowerSeries.coeff 6 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6] <;> ring
  have hs6 : PowerSeries.coeff 6 S = 0 := by
    have h := congrArg (PowerSeries.coeff 6) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hp2_3, hp3_4, hp4_5, hp5_6] at h
    first | exact h | linear_combination h / 5
  have hg6 : PowerSeries.coeff 6 G = -3*(a 1)*(a 3)/100 - (a 2)^2/50 + 13*(a 3)^3/2000 := by
    have h := hg 6
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs6, hg1, hg2, hg3, hg4, hg5] at h
    first | exact h | linear_combination h / 2
  have hp2_7 : PowerSeries.coeff 7 (S^2) = 2*(a 0)*(a 3)/25 + 2*(a 1)*(a 2)/25 - 4*(a 2)*(a 3)^2/125 + 2*(PowerSeries.coeff 7 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, pow_one] <;> ring
  have hp3_7 : PowerSeries.coeff 7 (S^3) = 6*(a 0)*(a 3)/25 + 6*(a 1)*(a 2)/25 - 3*(a 2)*(a 3)^2/25 + 3*(PowerSeries.coeff 7 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7] <;> ring
  have hp4_7 : PowerSeries.coeff 7 (S^4) = 12*(a 0)*(a 3)/25 + 12*(a 1)*(a 2)/25 - 36*(a 2)*(a 3)^2/125 + 4*(PowerSeries.coeff 7 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7] <;> ring
  have hp5_7 : PowerSeries.coeff 7 (S^5) = 4*(a 0)*(a 3)/5 + 4*(a 1)*(a 2)/5 - 14*(a 2)*(a 3)^2/25 + 5*(PowerSeries.coeff 7 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7] <;> ring
  have hs7 : PowerSeries.coeff 7 S = -(a 0)*(a 3)/25 - (a 1)*(a 2)/25 + 2*(a 2)*(a 3)^2/125 := by
    have h := congrArg (PowerSeries.coeff 7) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hp2_4, hp3_5, hp4_6, hp5_7] at h
    first | exact h | linear_combination h / 5
  have hg7 : PowerSeries.coeff 7 G = 2*(a 0)*(a 3)/25 + 3*(a 1)*(a 2)/50 - (a 2)*(a 3)^2/40 := by
    have h := hg 7
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs7, hg1, hg2, hg3, hg4, hg5, hg6] at h
    first | exact h | linear_combination h / 2
  have hp2_8 : PowerSeries.coeff 8 (S^2) = 2*(a 0)*(a 2)/25 + (a 1)^2/25 - 2*(a 1)*(a 3)^2/125 - 2*(a 2)^2*(a 3)/125 + (a 3)^4/625 + 2*(PowerSeries.coeff 8 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, pow_one] <;> ring
  have hp3_8 : PowerSeries.coeff 8 (S^3) = 6*(a 0)*(a 2)/25 + 3*(a 1)^2/25 - 9*(a 1)*(a 3)^2/125 - 9*(a 2)^2*(a 3)/125 + 6*(a 3)^4/625 + 3*(PowerSeries.coeff 8 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8] <;> ring
  have hp4_8 : PowerSeries.coeff 8 (S^4) = 12*(a 0)*(a 2)/25 + 6*(a 1)^2/25 - 24*(a 1)*(a 3)^2/125 - 24*(a 2)^2*(a 3)/125 + 19*(a 3)^4/625 + 4*(PowerSeries.coeff 8 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8] <;> ring
  have hp5_8 : PowerSeries.coeff 8 (S^5) = 4*(a 0)*(a 2)/5 + 2*(a 1)^2/5 - 2*(a 1)*(a 3)^2/5 - 2*(a 2)^2*(a 3)/5 + 9*(a 3)^4/125 + 5*(PowerSeries.coeff 8 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8] <;> ring
  have hs8 : PowerSeries.coeff 8 S = -2*(a 0)*(a 2)/25 - (a 1)^2/25 + 3*(a 1)*(a 3)^2/125 + 3*(a 2)^2*(a 3)/125 - 2*(a 3)^4/625 := by
    have h := congrArg (PowerSeries.coeff 8) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_5, hp3_6, hp4_7, hp5_8] at h
    first | exact h | linear_combination h / 5
  have hg8 : PowerSeries.coeff 8 G = (a 0)*(a 2)/5 + 19*(a 1)^2/200 - 123*(a 1)*(a 3)^2/2000 - 31*(a 2)^2*(a 3)/500 + 27*(a 3)^4/3200 := by
    have h := hg 8
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs8, hg1, hg2, hg3, hg4, hg5, hg6, hg7] at h
    first | exact h | linear_combination h / 2
  have hp2_9 : PowerSeries.coeff 9 (S^2) = 2*(a 0)*(a 1)/25 - 2*(a 2)*(a 3)^3/625 + 2*(PowerSeries.coeff 9 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, pow_one] <;> ring
  have hp3_9 : PowerSeries.coeff 9 (S^3) = 6*(a 0)*(a 1)/25 - 3*(a 0)*(a 3)^2/125 - 6*(a 1)*(a 2)*(a 3)/125 - (a 2)^3/125 + 3*(a 2)*(a 3)^3/625 + 3*(PowerSeries.coeff 9 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9] <;> ring
  have hp4_9 : PowerSeries.coeff 9 (S^4) = 12*(a 0)*(a 1)/25 - 12*(a 0)*(a 3)^2/125 - 24*(a 1)*(a 2)*(a 3)/125 - 4*(a 2)^3/125 + 28*(a 2)*(a 3)^3/625 + 4*(PowerSeries.coeff 9 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9] <;> ring
  have hp5_9 : PowerSeries.coeff 9 (S^5) = 4*(a 0)*(a 1)/5 - 6*(a 0)*(a 3)^2/25 - 12*(a 1)*(a 2)*(a 3)/25 - 2*(a 2)^3/25 + 18*(a 2)*(a 3)^3/125 + 5*(PowerSeries.coeff 9 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9] <;> ring
  have hs9 : PowerSeries.coeff 9 S = -3*(a 0)*(a 1)/25 + 3*(a 0)*(a 3)^2/125 + 6*(a 1)*(a 2)*(a 3)/125 + (a 2)^3/125 - 7*(a 2)*(a 3)^3/625 := by
    have h := congrArg (PowerSeries.coeff 9) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_6, hp3_7, hp4_8, hp5_9] at h
    first | exact h | linear_combination h / 5
  have hg9 : PowerSeries.coeff 9 G = 9*(a 0)*(a 1)/25 - 39*(a 0)*(a 3)^2/500 - 81*(a 1)*(a 2)*(a 3)/500 - 7*(a 2)^3/250 + 79*(a 2)*(a 3)^3/2000 := by
    have h := hg 9
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs9, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8] at h
    first | exact h | linear_combination h / 2
  have hp2_10 : PowerSeries.coeff 10 (S^2) = (a 0)^2/25 + 4*(a 0)*(a 2)*(a 3)/125 + 2*(a 1)^2*(a 3)/125 + 2*(a 1)*(a 2)^2/125 - 6*(a 1)*(a 3)^3/625 - 9*(a 2)^2*(a 3)^2/625 + 4*(a 3)^5/3125 + 2*(PowerSeries.coeff 10 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, pow_one] <;> ring
  have hp3_10 : PowerSeries.coeff 10 (S^3) = 3*(a 0)^2/25 + 6*(a 0)*(a 2)*(a 3)/125 + 3*(a 1)^2*(a 3)/125 + 3*(a 1)*(a 2)^2/125 - 12*(a 1)*(a 3)^3/625 - 18*(a 2)^2*(a 3)^2/625 + 9*(a 3)^5/3125 + 3*(PowerSeries.coeff 10 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10] <;> ring
  have hp4_10 : PowerSeries.coeff 10 (S^4) = 6*(a 0)^2/25 - 8*(a 1)*(a 3)^3/625 - 12*(a 2)^2*(a 3)^2/625 + 8*(a 3)^5/3125 + 4*(PowerSeries.coeff 10 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10] <;> ring
  have hp5_10 : PowerSeries.coeff 10 (S^5) = 2*(a 0)^2/5 - 4*(a 0)*(a 2)*(a 3)/25 - 2*(a 1)^2*(a 3)/25 - 2*(a 1)*(a 2)^2/25 + 4*(a 1)*(a 3)^3/125 + 6*(a 2)^2*(a 3)^2/125 - 11*(a 3)^5/3125 + 5*(PowerSeries.coeff 10 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10] <;> ring
  have hs10 : PowerSeries.coeff 10 S = -2*(a 0)^2/25 + 4*(a 0)*(a 2)*(a 3)/125 + 2*(a 1)^2*(a 3)/125 + 2*(a 1)*(a 2)^2/125 - 4*(a 1)*(a 3)^3/625 - 6*(a 2)^2*(a 3)^2/625 + 11*(a 3)^5/15625 := by
    have h := congrArg (PowerSeries.coeff 10) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_7, hp3_8, hp4_9, hp5_10] at h
    first | exact h | linear_combination h / 5
  have hg10 : PowerSeries.coeff 10 G = 7*(a 0)^2/25 - 7*(a 0)*(a 2)*(a 3)/50 - 29*(a 1)^2*(a 3)/400 - 39*(a 1)*(a 2)^2/500 + 621*(a 1)*(a 3)^3/20000 + 481*(a 2)^2*(a 3)^2/10000 - 14357*(a 3)^5/4000000 := by
    have h := hg 10
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs10, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9] at h
    first | exact h | linear_combination h / 2
  constructor
  · rw [hg5]
    simp [Apoly] <;> ring
  · rw [hg10]
    simp [Bpoly] <;> ring
set_option maxHeartbeats 12000000 in
theorem jets6 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 5 = 0) (htop : a 6 = 1)
    (he : (∑ j ∈ Finset.range (6+1), PowerSeries.C (a j) * (PowerSeries.X^(6-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 6 G = Apoly 6 a ∧ PowerSeries.coeff 12 G = Bpoly 6 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hp6_1 : PowerSeries.coeff 1 (S^6) = 6*(PowerSeries.coeff 1 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp5_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp6_1] at h
    first | exact h | linear_combination h / 6
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hp6_2 : PowerSeries.coeff 2 (S^6) = 6*(PowerSeries.coeff 2 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp5_1, hp5_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 4)/6 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp5_1, hp6_2] at h
    first | exact h | linear_combination h / 6
  have hg2 : PowerSeries.coeff 2 G = (a 4)/12 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hp6_3 : PowerSeries.coeff 3 (S^6) = 6*(PowerSeries.coeff 3 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp5_1, hp5_2, hp5_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 3)/6 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp4_1, hp5_2, hp6_3] at h
    first | exact h | linear_combination h / 6
  have hg3 : PowerSeries.coeff 3 G = (a 3)/6 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 4)^2/36 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = (a 4)^2/12 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = (a 4)^2/6 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 5*(a 4)^2/18 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hp6_4 : PowerSeries.coeff 4 (S^6) = 5*(a 4)^2/12 + 6*(PowerSeries.coeff 4 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp5_1, hp5_2, hp5_3, hp5_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 2)/6 + (a 4)^2/24 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp3_1, hp4_2, hp5_3, hp6_4] at h
    first | exact h | linear_combination h / 6
  have hg4 : PowerSeries.coeff 4 G = (a 2)/4 - 19*(a 4)^2/288 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = (a 3)*(a 4)/18 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = (a 3)*(a 4)/6 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = (a 3)*(a 4)/3 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 5*(a 3)*(a 4)/9 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hp6_5 : PowerSeries.coeff 5 (S^6) = 5*(a 3)*(a 4)/6 + 6*(PowerSeries.coeff 5 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 1)/6 + (a 3)*(a 4)/18 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp2_1, hp3_2, hp4_3, hp5_4, hp6_5] at h
    first | exact h | linear_combination h / 6
  have hg5 : PowerSeries.coeff 5 G = (a 1)/3 - (a 3)*(a 4)/8 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  have hp2_6 : PowerSeries.coeff 6 (S^2) = (a 2)*(a 4)/18 + (a 3)^2/36 - (a 4)^3/72 + 2*(PowerSeries.coeff 6 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, pow_one] <;> ring
  have hp3_6 : PowerSeries.coeff 6 (S^3) = (a 2)*(a 4)/6 + (a 3)^2/12 - 5*(a 4)^3/108 + 3*(PowerSeries.coeff 6 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6] <;> ring
  have hp4_6 : PowerSeries.coeff 6 (S^4) = (a 2)*(a 4)/3 + (a 3)^2/6 - 11*(a 4)^3/108 + 4*(PowerSeries.coeff 6 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6] <;> ring
  have hp5_6 : PowerSeries.coeff 6 (S^5) = 5*(a 2)*(a 4)/9 + 5*(a 3)^2/18 - 5*(a 4)^3/27 + 5*(PowerSeries.coeff 6 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6] <;> ring
  have hp6_6 : PowerSeries.coeff 6 (S^6) = 5*(a 2)*(a 4)/6 + 5*(a 3)^2/12 - 65*(a 4)^3/216 + 6*(PowerSeries.coeff 6 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6] <;> ring
  have hs6 : PowerSeries.coeff 6 S = -(a 0)/6 + (a 2)*(a 4)/36 + (a 3)^2/72 - 7*(a 4)^3/1296 := by
    have h := congrArg (PowerSeries.coeff 6) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hp2_2, hp3_3, hp4_4, hp5_5, hp6_6] at h
    first | exact h | linear_combination h / 6
  have hg6 : PowerSeries.coeff 6 G = 5*(a 0)/12 - 13*(a 2)*(a 4)/144 - 7*(a 3)^2/144 + 197*(a 4)^3/10368 := by
    have h := hg 6
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs6, hg1, hg2, hg3, hg4, hg5] at h
    first | exact h | linear_combination h / 2
  have hp2_7 : PowerSeries.coeff 7 (S^2) = (a 1)*(a 4)/18 + (a 2)*(a 3)/18 - 7*(a 3)*(a 4)^2/216 + 2*(PowerSeries.coeff 7 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, pow_one] <;> ring
  have hp3_7 : PowerSeries.coeff 7 (S^3) = (a 1)*(a 4)/6 + (a 2)*(a 3)/6 - (a 3)*(a 4)^2/9 + 3*(PowerSeries.coeff 7 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7] <;> ring
  have hp4_7 : PowerSeries.coeff 7 (S^4) = (a 1)*(a 4)/3 + (a 2)*(a 3)/3 - (a 3)*(a 4)^2/4 + 4*(PowerSeries.coeff 7 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7] <;> ring
  have hp5_7 : PowerSeries.coeff 7 (S^5) = 5*(a 1)*(a 4)/9 + 5*(a 2)*(a 3)/9 - 25*(a 3)*(a 4)^2/54 + 5*(PowerSeries.coeff 7 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7] <;> ring
  have hp6_7 : PowerSeries.coeff 7 (S^6) = 5*(a 1)*(a 4)/6 + 5*(a 2)*(a 3)/6 - 55*(a 3)*(a 4)^2/72 + 6*(PowerSeries.coeff 7 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7] <;> ring
  have hs7 : PowerSeries.coeff 7 S = 0 := by
    have h := congrArg (PowerSeries.coeff 7) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hp2_3, hp3_4, hp4_5, hp5_6, hp6_7] at h
    first | exact h | linear_combination h / 6
  have hg7 : PowerSeries.coeff 7 G = -(a 1)*(a 4)/36 - (a 2)*(a 3)/24 + 37*(a 3)*(a 4)^2/1728 := by
    have h := hg 7
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs7, hg1, hg2, hg3, hg4, hg5, hg6] at h
    first | exact h | linear_combination h / 2
  have hp2_8 : PowerSeries.coeff 8 (S^2) = (a 0)*(a 4)/18 + (a 1)*(a 3)/18 + (a 2)^2/36 - 5*(a 2)*(a 4)^2/216 - 5*(a 3)^2*(a 4)/216 + 55*(a 4)^4/15552 + 2*(PowerSeries.coeff 8 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, pow_one] <;> ring
  have hp3_8 : PowerSeries.coeff 8 (S^3) = (a 0)*(a 4)/6 + (a 1)*(a 3)/6 + (a 2)^2/12 - (a 2)*(a 4)^2/12 - (a 3)^2*(a 4)/12 + 73*(a 4)^4/5184 + 3*(PowerSeries.coeff 8 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8] <;> ring
  have hp4_8 : PowerSeries.coeff 8 (S^4) = (a 0)*(a 4)/3 + (a 1)*(a 3)/3 + (a 2)^2/6 - 7*(a 2)*(a 4)^2/36 - 7*(a 3)^2*(a 4)/36 + 31*(a 4)^4/864 + 4*(PowerSeries.coeff 8 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8] <;> ring
  have hp5_8 : PowerSeries.coeff 8 (S^5) = 5*(a 0)*(a 4)/9 + 5*(a 1)*(a 3)/9 + 5*(a 2)^2/18 - 10*(a 2)*(a 4)^2/27 - 10*(a 3)^2*(a 4)/27 + 575*(a 4)^4/7776 + 5*(PowerSeries.coeff 8 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8] <;> ring
  have hp6_8 : PowerSeries.coeff 8 (S^6) = 5*(a 0)*(a 4)/6 + 5*(a 1)*(a 3)/6 + 5*(a 2)^2/12 - 5*(a 2)*(a 4)^2/8 - 5*(a 3)^2*(a 4)/8 + 695*(a 4)^4/5184 + 6*(PowerSeries.coeff 8 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8] <;> ring
  have hs8 : PowerSeries.coeff 8 S = -(a 0)*(a 4)/36 - (a 1)*(a 3)/36 - (a 2)^2/72 + 5*(a 2)*(a 4)^2/432 + 5*(a 3)^2*(a 4)/432 - 55*(a 4)^4/31104 := by
    have h := congrArg (PowerSeries.coeff 8) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_4, hp3_5, hp4_6, hp5_7, hp6_8] at h
    first | exact h | linear_combination h / 6
  have hg8 : PowerSeries.coeff 8 G = (a 0)*(a 4)/16 + (a 1)*(a 3)/24 + 5*(a 2)^2/288 - 19*(a 2)*(a 4)^2/1152 - (a 3)^2*(a 4)/64 + 403*(a 4)^4/165888 := by
    have h := hg 8
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs8, hg1, hg2, hg3, hg4, hg5, hg6, hg7] at h
    first | exact h | linear_combination h / 2
  have hp2_9 : PowerSeries.coeff 9 (S^2) = (a 0)*(a 3)/18 + (a 1)*(a 2)/18 - (a 1)*(a 4)^2/72 - (a 2)*(a 3)*(a 4)/36 - (a 3)^3/216 + 25*(a 3)*(a 4)^3/3888 + 2*(PowerSeries.coeff 9 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, pow_one] <;> ring
  have hp3_9 : PowerSeries.coeff 9 (S^3) = (a 0)*(a 3)/6 + (a 1)*(a 2)/6 - (a 1)*(a 4)^2/18 - (a 2)*(a 3)*(a 4)/9 - (a 3)^3/54 + 5*(a 3)*(a 4)^3/162 + 3*(PowerSeries.coeff 9 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9] <;> ring
  have hp4_9 : PowerSeries.coeff 9 (S^4) = (a 0)*(a 3)/3 + (a 1)*(a 2)/3 - 5*(a 1)*(a 4)^2/36 - 5*(a 2)*(a 3)*(a 4)/18 - 5*(a 3)^3/108 + 19*(a 3)*(a 4)^3/216 + 4*(PowerSeries.coeff 9 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9] <;> ring
  have hp5_9 : PowerSeries.coeff 9 (S^5) = 5*(a 0)*(a 3)/9 + 5*(a 1)*(a 2)/9 - 5*(a 1)*(a 4)^2/18 - 5*(a 2)*(a 3)*(a 4)/9 - 5*(a 3)^3/54 + 95*(a 3)*(a 4)^3/486 + 5*(PowerSeries.coeff 9 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9] <;> ring
  have hp6_9 : PowerSeries.coeff 9 (S^6) = 5*(a 0)*(a 3)/6 + 5*(a 1)*(a 2)/6 - 35*(a 1)*(a 4)^2/72 - 35*(a 2)*(a 3)*(a 4)/36 - 35*(a 3)^3/216 + 485*(a 3)*(a 4)^3/1296 + 6*(PowerSeries.coeff 9 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9] <;> ring
  have hs9 : PowerSeries.coeff 9 S = -(a 0)*(a 3)/18 - (a 1)*(a 2)/18 + (a 1)*(a 4)^2/54 + (a 2)*(a 3)*(a 4)/27 + (a 3)^3/162 - 5*(a 3)*(a 4)^3/486 := by
    have h := congrArg (PowerSeries.coeff 9) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_5, hp3_6, hp4_7, hp5_8, hp6_9] at h
    first | exact h | linear_combination h / 6
  have hg9 : PowerSeries.coeff 9 G = 11*(a 0)*(a 3)/72 + 5*(a 1)*(a 2)/36 - 43*(a 1)*(a 4)^2/864 - 85*(a 2)*(a 3)*(a 4)/864 - 43*(a 3)^3/2592 + 1739*(a 3)*(a 4)^3/62208 := by
    have h := hg 9
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs9, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8] at h
    first | exact h | linear_combination h / 2
  have hp2_10 : PowerSeries.coeff 10 (S^2) = (a 0)*(a 2)/18 - (a 0)*(a 4)^2/216 + (a 1)^2/36 - (a 1)*(a 3)*(a 4)/108 - (a 2)^2*(a 4)/216 - (a 2)*(a 3)^2/216 + (a 2)*(a 4)^3/3888 + (a 3)^2*(a 4)^2/2592 + 13*(a 4)^5/93312 + 2*(PowerSeries.coeff 10 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, pow_one] <;> ring
  have hp3_10 : PowerSeries.coeff 10 (S^3) = (a 0)*(a 2)/6 - (a 0)*(a 4)^2/36 + (a 1)^2/12 - (a 1)*(a 3)*(a 4)/18 - (a 2)^2*(a 4)/36 - (a 2)*(a 3)^2/36 + 13*(a 2)*(a 4)^3/1296 + 13*(a 3)^2*(a 4)^2/864 - 7*(a 4)^5/7776 + 3*(PowerSeries.coeff 10 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10] <;> ring
  have hp4_10 : PowerSeries.coeff 10 (S^4) = (a 0)*(a 2)/3 - (a 0)*(a 4)^2/12 + (a 1)^2/6 - (a 1)*(a 3)*(a 4)/6 - (a 2)^2*(a 4)/12 - (a 2)*(a 3)^2/12 + (a 2)*(a 4)^3/24 + (a 3)^2*(a 4)^2/16 - (a 4)^5/192 + 4*(PowerSeries.coeff 10 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10] <;> ring
  have hp5_10 : PowerSeries.coeff 10 (S^5) = 5*(a 0)*(a 2)/9 - 5*(a 0)*(a 4)^2/27 + 5*(a 1)^2/18 - 10*(a 1)*(a 3)*(a 4)/27 - 5*(a 2)^2*(a 4)/27 - 5*(a 2)*(a 3)^2/27 + 215*(a 2)*(a 4)^3/1944 + 215*(a 3)^2*(a 4)^2/1296 - 23*(a 4)^5/1458 + 5*(PowerSeries.coeff 10 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10] <;> ring
  have hp6_10 : PowerSeries.coeff 10 (S^6) = 5*(a 0)*(a 2)/6 - 25*(a 0)*(a 4)^2/72 + 5*(a 1)^2/12 - 25*(a 1)*(a 3)*(a 4)/36 - 25*(a 2)^2*(a 4)/72 - 25*(a 2)*(a 3)^2/72 + 305*(a 2)*(a 4)^3/1296 + 305*(a 3)^2*(a 4)^2/864 - 1139*(a 4)^5/31104 + 6*(PowerSeries.coeff 10 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10] <;> ring
  have hs10 : PowerSeries.coeff 10 S = -(a 0)*(a 2)/12 + (a 0)*(a 4)^2/48 - (a 1)^2/24 + (a 1)*(a 3)*(a 4)/24 + (a 2)^2*(a 4)/48 + (a 2)*(a 3)^2/48 - (a 2)*(a 4)^3/96 - (a 3)^2*(a 4)^2/64 + (a 4)^5/768 := by
    have h := congrArg (PowerSeries.coeff 10) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_6, hp3_7, hp4_8, hp5_9, hp6_10] at h
    first | exact h | linear_combination h / 6
  have hg10 : PowerSeries.coeff 10 G = 13*(a 0)*(a 2)/48 - 247*(a 0)*(a 4)^2/3456 + 19*(a 1)^2/144 - 125*(a 1)*(a 3)*(a 4)/864 - 251*(a 2)^2*(a 4)/3456 - 43*(a 2)*(a 3)^2/576 + 173*(a 2)*(a 4)^3/4608 + 2365*(a 3)^2*(a 4)^2/41472 - 28715*(a 4)^5/5971968 := by
    have h := hg 10
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs10, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9] at h
    first | exact h | linear_combination h / 2
  have hp2_11 : PowerSeries.coeff 11 (S^2) = (a 0)*(a 1)/18 + (a 0)*(a 3)*(a 4)/108 + (a 1)*(a 2)*(a 4)/108 + (a 1)*(a 3)^2/216 - 17*(a 1)*(a 4)^3/3888 + (a 2)^2*(a 3)/216 - 17*(a 2)*(a 3)*(a 4)^2/1296 - 17*(a 3)^3*(a 4)/3888 + 319*(a 3)*(a 4)^4/93312 + 2*(PowerSeries.coeff 11 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, pow_one] <;> ring
  have hp3_11 : PowerSeries.coeff 11 (S^3) = (a 0)*(a 1)/6 - (a 1)*(a 4)^3/162 - (a 2)*(a 3)*(a 4)^2/54 - (a 3)^3*(a 4)/162 + (a 3)*(a 4)^4/162 + 3*(PowerSeries.coeff 11 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11] <;> ring
  have hp4_11 : PowerSeries.coeff 11 (S^4) = (a 0)*(a 1)/3 - (a 0)*(a 3)*(a 4)/18 - (a 1)*(a 2)*(a 4)/18 - (a 1)*(a 3)^2/36 + (a 1)*(a 4)^3/216 - (a 2)^2*(a 3)/36 + (a 2)*(a 3)*(a 4)^2/72 + (a 3)^3*(a 4)/216 + 13*(a 3)*(a 4)^4/15552 + 4*(PowerSeries.coeff 11 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11] <;> ring
  have hp5_11 : PowerSeries.coeff 11 (S^5) = 5*(a 0)*(a 1)/9 - 5*(a 0)*(a 3)*(a 4)/27 - 5*(a 1)*(a 2)*(a 4)/27 - 5*(a 1)*(a 3)^2/54 + 10*(a 1)*(a 4)^3/243 - 5*(a 2)^2*(a 3)/54 + 10*(a 2)*(a 3)*(a 4)^2/81 + 10*(a 3)^3*(a 4)/243 - 35*(a 3)*(a 4)^4/1458 + 5*(PowerSeries.coeff 11 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11] <;> ring
  have hp6_11 : PowerSeries.coeff 11 (S^6) = 5*(a 0)*(a 1)/6 - 5*(a 0)*(a 3)*(a 4)/12 - 5*(a 1)*(a 2)*(a 4)/12 - 5*(a 1)*(a 3)^2/24 + 155*(a 1)*(a 4)^3/1296 - 5*(a 2)^2*(a 3)/24 + 155*(a 2)*(a 3)*(a 4)^2/432 + 155*(a 3)^3*(a 4)/1296 - 875*(a 3)*(a 4)^4/10368 + 6*(PowerSeries.coeff 11 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11] <;> ring
  have hs11 : PowerSeries.coeff 11 S = -(a 0)*(a 1)/9 + (a 0)*(a 3)*(a 4)/27 + (a 1)*(a 2)*(a 4)/27 + (a 1)*(a 3)^2/54 - 2*(a 1)*(a 4)^3/243 + (a 2)^2*(a 3)/54 - 2*(a 2)*(a 3)*(a 4)^2/81 - 2*(a 3)^3*(a 4)/243 + 7*(a 3)*(a 4)^4/1458 := by
    have h := congrArg (PowerSeries.coeff 11) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp2_7, hp3_8, hp4_9, hp5_10, hp6_11] at h
    first | exact h | linear_combination h / 6
  have hg11 : PowerSeries.coeff 11 G = 5*(a 0)*(a 1)/12 - 5*(a 0)*(a 3)*(a 4)/32 - 23*(a 1)*(a 2)*(a 4)/144 - (a 1)*(a 3)^2/12 + 385*(a 1)*(a 4)^3/10368 - 49*(a 2)^2*(a 3)/576 + 265*(a 2)*(a 3)*(a 4)^2/2304 + 5*(a 3)^3*(a 4)/128 - 7615*(a 3)*(a 4)^4/331776 := by
    have h := hg 11
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs11, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10] at h
    first | exact h | linear_combination h / 2
  have hp2_12 : PowerSeries.coeff 12 (S^2) = (a 0)^2/36 + (a 0)*(a 2)*(a 4)/36 + (a 0)*(a 3)^2/72 - 29*(a 0)*(a 4)^3/3888 + (a 1)^2*(a 4)/72 + (a 1)*(a 2)*(a 3)/36 - 29*(a 1)*(a 3)*(a 4)^2/1296 + (a 2)^3/216 - 29*(a 2)^2*(a 4)^2/2592 - 29*(a 2)*(a 3)^2*(a 4)/1296 + 49*(a 2)*(a 4)^4/10368 - 29*(a 3)^4/15552 + 49*(a 3)^2*(a 4)^3/5184 - 1855*(a 4)^6/3359232 + 2*(PowerSeries.coeff 12 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, pow_one] <;> ring
  have hp3_12 : PowerSeries.coeff 12 (S^3) = (a 0)^2/12 + (a 0)*(a 2)*(a 4)/18 + (a 0)*(a 3)^2/36 - 23*(a 0)*(a 4)^3/1296 + (a 1)^2*(a 4)/36 + (a 1)*(a 2)*(a 3)/18 - 23*(a 1)*(a 3)*(a 4)^2/432 + (a 2)^3/108 - 23*(a 2)^2*(a 4)^2/864 - 23*(a 2)*(a 3)^2*(a 4)/432 + 95*(a 2)*(a 4)^4/7776 - 23*(a 3)^4/5184 + 95*(a 3)^2*(a 4)^3/3888 - 1687*(a 4)^6/1119744 + 3*(PowerSeries.coeff 12 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11, hp2_12] <;> ring
  have hp4_12 : PowerSeries.coeff 12 (S^4) = (a 0)^2/6 + (a 0)*(a 2)*(a 4)/18 + (a 0)*(a 3)^2/36 - 5*(a 0)*(a 4)^3/216 + (a 1)^2*(a 4)/36 + (a 1)*(a 2)*(a 3)/18 - 5*(a 1)*(a 3)*(a 4)^2/72 + (a 2)^3/108 - 5*(a 2)^2*(a 4)^2/144 - 5*(a 2)*(a 3)^2*(a 4)/72 + 275*(a 2)*(a 4)^4/15552 - 5*(a 3)^4/864 + 275*(a 3)^2*(a 4)^3/7776 - 1301*(a 4)^6/559872 + 4*(PowerSeries.coeff 12 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11, hp3_12] <;> ring
  have hp5_12 : PowerSeries.coeff 12 (S^5) = 5*(a 0)^2/18 - 25*(a 0)*(a 4)^3/1944 - 25*(a 1)*(a 3)*(a 4)^2/648 - 25*(a 2)^2*(a 4)^2/1296 - 25*(a 2)*(a 3)^2*(a 4)/648 + 25*(a 2)*(a 4)^4/1944 - 25*(a 3)^4/7776 + 25*(a 3)^2*(a 4)^3/972 - 3215*(a 4)^6/1679616 + 5*(PowerSeries.coeff 12 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11, hp4_12] <;> ring
  have hp6_12 : PowerSeries.coeff 12 (S^6) = 5*(a 0)^2/12 - 5*(a 0)*(a 2)*(a 4)/36 - 5*(a 0)*(a 3)^2/72 + 35*(a 0)*(a 4)^3/1296 - 5*(a 1)^2*(a 4)/72 - 5*(a 1)*(a 2)*(a 3)/36 + 35*(a 1)*(a 3)*(a 4)^2/432 - 5*(a 2)^3/216 + 35*(a 2)^2*(a 4)^2/864 + 35*(a 2)*(a 3)^2*(a 4)/432 - 455*(a 2)*(a 4)^4/31104 + 35*(a 3)^4/5184 - 455*(a 3)^2*(a 4)^3/15552 + 1729*(a 4)^6/1119744 + 6*(PowerSeries.coeff 12 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11, hp5_12] <;> ring
  have hs12 : PowerSeries.coeff 12 S = -5*(a 0)^2/72 + 5*(a 0)*(a 2)*(a 4)/216 + 5*(a 0)*(a 3)^2/432 - 35*(a 0)*(a 4)^3/7776 + 5*(a 1)^2*(a 4)/432 + 5*(a 1)*(a 2)*(a 3)/216 - 35*(a 1)*(a 3)*(a 4)^2/2592 + 5*(a 2)^3/1296 - 35*(a 2)^2*(a 4)^2/5184 - 35*(a 2)*(a 3)^2*(a 4)/2592 + 455*(a 2)*(a 4)^4/186624 - 35*(a 3)^4/31104 + 455*(a 3)^2*(a 4)^3/93312 - 1729*(a 4)^6/6718464 := by
    have h := congrArg (PowerSeries.coeff 12) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp2_8, hp3_9, hp4_10, hp5_11, hp6_12] at h
    first | exact h | linear_combination h / 6
  have hg12 : PowerSeries.coeff 12 G = 85*(a 0)^2/288 - 221*(a 0)*(a 2)*(a 4)/1728 - 119*(a 0)*(a 3)^2/1728 + 3349*(a 0)*(a 4)^3/124416 - 113*(a 1)^2*(a 4)/1728 - 127*(a 1)*(a 2)*(a 3)/864 + 1799*(a 1)*(a 3)*(a 4)^2/20736 - 265*(a 2)^3/10368 + 409*(a 2)^2*(a 4)^2/9216 + 1891*(a 2)*(a 3)^2*(a 4)/20736 - 98645*(a 2)*(a 4)^4/5971968 + 967*(a 3)^4/124416 - 50255*(a 3)^2*(a 4)^3/1492992 + 772193*(a 4)^6/429981696 := by
    have h := hg 12
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs12, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11] at h
    first | exact h | linear_combination h / 2
  constructor
  · rw [hg6]
    simp [Apoly] <;> ring
  · rw [hg12]
    simp [Bpoly] <;> ring
set_option maxHeartbeats 12000000 in
theorem jets7 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 6 = 0) (htop : a 7 = 1)
    (he : (∑ j ∈ Finset.range (7+1), PowerSeries.C (a j) * (PowerSeries.X^(7-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 7 G = Apoly 7 a ∧ PowerSeries.coeff 14 G = Bpoly 7 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hp6_1 : PowerSeries.coeff 1 (S^6) = 6*(PowerSeries.coeff 1 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp5_1] <;> ring
  have hp7_1 : PowerSeries.coeff 1 (S^7) = 7*(PowerSeries.coeff 1 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp6_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp7_1] at h
    first | exact h | linear_combination h / 7
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hp6_2 : PowerSeries.coeff 2 (S^6) = 6*(PowerSeries.coeff 2 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp5_1, hp5_2] <;> ring
  have hp7_2 : PowerSeries.coeff 2 (S^7) = 7*(PowerSeries.coeff 2 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp6_1, hp6_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 5)/7 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp6_1, hp7_2] at h
    first | exact h | linear_combination h / 7
  have hg2 : PowerSeries.coeff 2 G = (a 5)/14 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hp6_3 : PowerSeries.coeff 3 (S^6) = 6*(PowerSeries.coeff 3 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp5_1, hp5_2, hp5_3] <;> ring
  have hp7_3 : PowerSeries.coeff 3 (S^7) = 7*(PowerSeries.coeff 3 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp6_1, hp6_2, hp6_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 4)/7 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp5_1, hp6_2, hp7_3] at h
    first | exact h | linear_combination h / 7
  have hg3 : PowerSeries.coeff 3 G = (a 4)/7 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 5)^2/49 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = 3*(a 5)^2/49 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = 6*(a 5)^2/49 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 10*(a 5)^2/49 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hp6_4 : PowerSeries.coeff 4 (S^6) = 15*(a 5)^2/49 + 6*(PowerSeries.coeff 4 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp5_1, hp5_2, hp5_3, hp5_4] <;> ring
  have hp7_4 : PowerSeries.coeff 4 (S^7) = 3*(a 5)^2/7 + 7*(PowerSeries.coeff 4 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp6_1, hp6_2, hp6_3, hp6_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 3)/7 + 2*(a 5)^2/49 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp4_1, hp5_2, hp6_3, hp7_4] at h
    first | exact h | linear_combination h / 7
  have hg4 : PowerSeries.coeff 4 G = 3*(a 3)/14 - 25*(a 5)^2/392 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = 2*(a 4)*(a 5)/49 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = 6*(a 4)*(a 5)/49 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = 12*(a 4)*(a 5)/49 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 20*(a 4)*(a 5)/49 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hp6_5 : PowerSeries.coeff 5 (S^6) = 30*(a 4)*(a 5)/49 + 6*(PowerSeries.coeff 5 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5] <;> ring
  have hp7_5 : PowerSeries.coeff 5 (S^7) = 6*(a 4)*(a 5)/7 + 7*(PowerSeries.coeff 5 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 2)/7 + 3*(a 4)*(a 5)/49 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp3_1, hp4_2, hp5_3, hp6_4, hp7_5] at h
    first | exact h | linear_combination h / 7
  have hg5 : PowerSeries.coeff 5 G = 2*(a 2)/7 - 13*(a 4)*(a 5)/98 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  have hp2_6 : PowerSeries.coeff 6 (S^2) = 2*(a 3)*(a 5)/49 + (a 4)^2/49 - 4*(a 5)^3/343 + 2*(PowerSeries.coeff 6 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, pow_one] <;> ring
  have hp3_6 : PowerSeries.coeff 6 (S^3) = 6*(a 3)*(a 5)/49 + 3*(a 4)^2/49 - 13*(a 5)^3/343 + 3*(PowerSeries.coeff 6 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6] <;> ring
  have hp4_6 : PowerSeries.coeff 6 (S^4) = 12*(a 3)*(a 5)/49 + 6*(a 4)^2/49 - 4*(a 5)^3/49 + 4*(PowerSeries.coeff 6 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6] <;> ring
  have hp5_6 : PowerSeries.coeff 6 (S^5) = 20*(a 3)*(a 5)/49 + 10*(a 4)^2/49 - 50*(a 5)^3/343 + 5*(PowerSeries.coeff 6 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6] <;> ring
  have hp6_6 : PowerSeries.coeff 6 (S^6) = 30*(a 3)*(a 5)/49 + 15*(a 4)^2/49 - 80*(a 5)^3/343 + 6*(PowerSeries.coeff 6 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6] <;> ring
  have hp7_6 : PowerSeries.coeff 6 (S^7) = 6*(a 3)*(a 5)/7 + 3*(a 4)^2/7 - 17*(a 5)^3/49 + 7*(PowerSeries.coeff 6 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6] <;> ring
  have hs6 : PowerSeries.coeff 6 S = -(a 1)/7 + 2*(a 3)*(a 5)/49 + (a 4)^2/49 - 3*(a 5)^3/343 := by
    have h := congrArg (PowerSeries.coeff 6) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hp2_1, hp3_2, hp4_3, hp5_4, hp6_5, hp7_6] at h
    first | exact h | linear_combination h / 7
  have hg6 : PowerSeries.coeff 6 G = 5*(a 1)/14 - 23*(a 3)*(a 5)/196 - 3*(a 4)^2/49 + 145*(a 5)^3/5488 := by
    have h := hg 6
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs6, hg1, hg2, hg3, hg4, hg5] at h
    first | exact h | linear_combination h / 2
  have hp2_7 : PowerSeries.coeff 7 (S^2) = 2*(a 2)*(a 5)/49 + 2*(a 3)*(a 4)/49 - 10*(a 4)*(a 5)^2/343 + 2*(PowerSeries.coeff 7 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, pow_one] <;> ring
  have hp3_7 : PowerSeries.coeff 7 (S^3) = 6*(a 2)*(a 5)/49 + 6*(a 3)*(a 4)/49 - 33*(a 4)*(a 5)^2/343 + 3*(PowerSeries.coeff 7 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7] <;> ring
  have hp4_7 : PowerSeries.coeff 7 (S^4) = 12*(a 2)*(a 5)/49 + 12*(a 3)*(a 4)/49 - 72*(a 4)*(a 5)^2/343 + 4*(PowerSeries.coeff 7 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7] <;> ring
  have hp5_7 : PowerSeries.coeff 7 (S^5) = 20*(a 2)*(a 5)/49 + 20*(a 3)*(a 4)/49 - 130*(a 4)*(a 5)^2/343 + 5*(PowerSeries.coeff 7 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7] <;> ring
  have hp6_7 : PowerSeries.coeff 7 (S^6) = 30*(a 2)*(a 5)/49 + 30*(a 3)*(a 4)/49 - 30*(a 4)*(a 5)^2/49 + 6*(PowerSeries.coeff 7 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7] <;> ring
  have hp7_7 : PowerSeries.coeff 7 (S^7) = 6*(a 2)*(a 5)/7 + 6*(a 3)*(a 4)/7 - 45*(a 4)*(a 5)^2/49 + 7*(PowerSeries.coeff 7 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7] <;> ring
  have hs7 : PowerSeries.coeff 7 S = -(a 0)/7 + (a 2)*(a 5)/49 + (a 3)*(a 4)/49 - 4*(a 4)*(a 5)^2/343 := by
    have h := congrArg (PowerSeries.coeff 7) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hp2_2, hp3_3, hp4_4, hp5_5, hp6_6, hp7_7] at h
    first | exact h | linear_combination h / 7
  have hg7 : PowerSeries.coeff 7 G = 3*(a 0)/7 - 4*(a 2)*(a 5)/49 - 9*(a 3)*(a 4)/98 + 3*(a 4)*(a 5)^2/56 := by
    have h := hg 7
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs7, hg1, hg2, hg3, hg4, hg5, hg6] at h
    first | exact h | linear_combination h / 2
  have hp2_8 : PowerSeries.coeff 8 (S^2) = 2*(a 1)*(a 5)/49 + 2*(a 2)*(a 4)/49 + (a 3)^2/49 - 8*(a 3)*(a 5)^2/343 - 8*(a 4)^2*(a 5)/343 + 10*(a 5)^4/2401 + 2*(PowerSeries.coeff 8 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, pow_one] <;> ring
  have hp3_8 : PowerSeries.coeff 8 (S^3) = 6*(a 1)*(a 5)/49 + 6*(a 2)*(a 4)/49 + 3*(a 3)^2/49 - 27*(a 3)*(a 5)^2/343 - 27*(a 4)^2*(a 5)/343 + 36*(a 5)^4/2401 + 3*(PowerSeries.coeff 8 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8] <;> ring
  have hp4_8 : PowerSeries.coeff 8 (S^4) = 12*(a 1)*(a 5)/49 + 12*(a 2)*(a 4)/49 + 6*(a 3)^2/49 - 60*(a 3)*(a 5)^2/343 - 60*(a 4)^2*(a 5)/343 + 85*(a 5)^4/2401 + 4*(PowerSeries.coeff 8 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8] <;> ring
  have hp5_8 : PowerSeries.coeff 8 (S^5) = 20*(a 1)*(a 5)/49 + 20*(a 2)*(a 4)/49 + 10*(a 3)^2/49 - 110*(a 3)*(a 5)^2/343 - 110*(a 4)^2*(a 5)/343 + 165*(a 5)^4/2401 + 5*(PowerSeries.coeff 8 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8] <;> ring
  have hp6_8 : PowerSeries.coeff 8 (S^6) = 30*(a 1)*(a 5)/49 + 30*(a 2)*(a 4)/49 + 15*(a 3)^2/49 - 180*(a 3)*(a 5)^2/343 - 180*(a 4)^2*(a 5)/343 + 285*(a 5)^4/2401 + 6*(PowerSeries.coeff 8 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8] <;> ring
  have hp7_8 : PowerSeries.coeff 8 (S^7) = 6*(a 1)*(a 5)/7 + 6*(a 2)*(a 4)/7 + 3*(a 3)^2/7 - 39*(a 3)*(a 5)^2/49 - 39*(a 4)^2*(a 5)/49 + 65*(a 5)^4/343 + 7*(PowerSeries.coeff 8 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8] <;> ring
  have hs8 : PowerSeries.coeff 8 S = 0 := by
    have h := congrArg (PowerSeries.coeff 8) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hp2_3, hp3_4, hp4_5, hp5_6, hp6_7, hp7_8] at h
    first | exact h | linear_combination h / 7
  have hg8 : PowerSeries.coeff 8 G = -5*(a 1)*(a 5)/196 - 2*(a 2)*(a 4)/49 - 9*(a 3)^2/392 + 121*(a 3)*(a 5)^2/5488 + 8*(a 4)^2*(a 5)/343 - 1205*(a 5)^4/307328 := by
    have h := hg 8
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs8, hg1, hg2, hg3, hg4, hg5, hg6, hg7] at h
    first | exact h | linear_combination h / 2
  have hp2_9 : PowerSeries.coeff 9 (S^2) = 2*(a 0)*(a 5)/49 + 2*(a 1)*(a 4)/49 + 2*(a 2)*(a 3)/49 - 6*(a 2)*(a 5)^2/343 - 12*(a 3)*(a 4)*(a 5)/343 - 2*(a 4)^3/343 + 26*(a 4)*(a 5)^3/2401 + 2*(PowerSeries.coeff 9 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, pow_one] <;> ring
  have hp3_9 : PowerSeries.coeff 9 (S^3) = 6*(a 0)*(a 5)/49 + 6*(a 1)*(a 4)/49 + 6*(a 2)*(a 3)/49 - 3*(a 2)*(a 5)^2/49 - 6*(a 3)*(a 4)*(a 5)/49 - (a 4)^3/49 + 99*(a 4)*(a 5)^3/2401 + 3*(PowerSeries.coeff 9 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9] <;> ring
  have hp4_9 : PowerSeries.coeff 9 (S^4) = 12*(a 0)*(a 5)/49 + 12*(a 1)*(a 4)/49 + 12*(a 2)*(a 3)/49 - 48*(a 2)*(a 5)^2/343 - 96*(a 3)*(a 4)*(a 5)/343 - 16*(a 4)^3/343 + 244*(a 4)*(a 5)^3/2401 + 4*(PowerSeries.coeff 9 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9] <;> ring
  have hp5_9 : PowerSeries.coeff 9 (S^5) = 20*(a 0)*(a 5)/49 + 20*(a 1)*(a 4)/49 + 20*(a 2)*(a 3)/49 - 90*(a 2)*(a 5)^2/343 - 180*(a 3)*(a 4)*(a 5)/343 - 30*(a 4)^3/343 + 10*(a 4)*(a 5)^3/49 + 5*(PowerSeries.coeff 9 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9] <;> ring
  have hp6_9 : PowerSeries.coeff 9 (S^6) = 30*(a 0)*(a 5)/49 + 30*(a 1)*(a 4)/49 + 30*(a 2)*(a 3)/49 - 150*(a 2)*(a 5)^2/343 - 300*(a 3)*(a 4)*(a 5)/343 - 50*(a 4)^3/343 + 870*(a 4)*(a 5)^3/2401 + 6*(PowerSeries.coeff 9 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9] <;> ring
  have hp7_9 : PowerSeries.coeff 9 (S^7) = 6*(a 0)*(a 5)/7 + 6*(a 1)*(a 4)/7 + 6*(a 2)*(a 3)/7 - 33*(a 2)*(a 5)^2/49 - 66*(a 3)*(a 4)*(a 5)/49 - 11*(a 4)^3/49 + 29*(a 4)*(a 5)^3/49 + 7*(PowerSeries.coeff 9 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9] <;> ring
  have hs9 : PowerSeries.coeff 9 S = -(a 0)*(a 5)/49 - (a 1)*(a 4)/49 - (a 2)*(a 3)/49 + 3*(a 2)*(a 5)^2/343 + 6*(a 3)*(a 4)*(a 5)/343 + (a 4)^3/343 - 13*(a 4)*(a 5)^3/2401 := by
    have h := congrArg (PowerSeries.coeff 9) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hp2_4, hp3_5, hp4_6, hp5_7, hp6_8, hp7_9] at h
    first | exact h | linear_combination h / 7
  have hg9 : PowerSeries.coeff 9 G = 5*(a 0)*(a 5)/98 + 3*(a 1)*(a 4)/98 + (a 2)*(a 3)/49 - 15*(a 2)*(a 5)^2/1372 - 25*(a 3)*(a 4)*(a 5)/1372 - (a 4)^3/343 + 215*(a 4)*(a 5)^3/38416 := by
    have h := hg 9
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs9, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8] at h
    first | exact h | linear_combination h / 2
  have hp2_10 : PowerSeries.coeff 10 (S^2) = 2*(a 0)*(a 4)/49 + 2*(a 1)*(a 3)/49 - 4*(a 1)*(a 5)^2/343 + (a 2)^2/49 - 8*(a 2)*(a 4)*(a 5)/343 - 4*(a 3)^2*(a 5)/343 - 4*(a 3)*(a 4)^2/343 + 2*(a 3)*(a 5)^3/343 + 3*(a 4)^2*(a 5)^2/343 - 12*(a 5)^5/16807 + 2*(PowerSeries.coeff 10 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, pow_one] <;> ring
  have hp3_10 : PowerSeries.coeff 10 (S^3) = 6*(a 0)*(a 4)/49 + 6*(a 1)*(a 3)/49 - 15*(a 1)*(a 5)^2/343 + 3*(a 2)^2/49 - 30*(a 2)*(a 4)*(a 5)/343 - 15*(a 3)^2*(a 5)/343 - 15*(a 3)*(a 4)^2/343 + 60*(a 3)*(a 5)^3/2401 + 90*(a 4)^2*(a 5)^2/2401 - 57*(a 5)^5/16807 + 3*(PowerSeries.coeff 10 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10] <;> ring
  have hp4_10 : PowerSeries.coeff 10 (S^4) = 12*(a 0)*(a 4)/49 + 12*(a 1)*(a 3)/49 - 36*(a 1)*(a 5)^2/343 + 6*(a 2)^2/49 - 72*(a 2)*(a 4)*(a 5)/343 - 36*(a 3)^2*(a 5)/343 - 36*(a 3)*(a 4)^2/343 + 160*(a 3)*(a 5)^3/2401 + 240*(a 4)^2*(a 5)^2/2401 - 164*(a 5)^5/16807 + 4*(PowerSeries.coeff 10 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10] <;> ring
  have hp5_10 : PowerSeries.coeff 10 (S^5) = 20*(a 0)*(a 4)/49 + 20*(a 1)*(a 3)/49 - 10*(a 1)*(a 5)^2/49 + 10*(a 2)^2/49 - 20*(a 2)*(a 4)*(a 5)/49 - 10*(a 3)^2*(a 5)/49 - 10*(a 3)*(a 4)^2/49 + 340*(a 3)*(a 5)^3/2401 + 510*(a 4)^2*(a 5)^2/2401 - 53*(a 5)^5/2401 + 5*(PowerSeries.coeff 10 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10] <;> ring
  have hp6_10 : PowerSeries.coeff 10 (S^6) = 30*(a 0)*(a 4)/49 + 30*(a 1)*(a 3)/49 - 120*(a 1)*(a 5)^2/343 + 15*(a 2)^2/49 - 240*(a 2)*(a 4)*(a 5)/343 - 120*(a 3)^2*(a 5)/343 - 120*(a 3)*(a 4)^2/343 + 90*(a 3)*(a 5)^3/343 + 135*(a 4)^2*(a 5)^2/343 - 726*(a 5)^5/16807 + 6*(PowerSeries.coeff 10 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10] <;> ring
  have hp7_10 : PowerSeries.coeff 10 (S^7) = 6*(a 0)*(a 4)/7 + 6*(a 1)*(a 3)/7 - 27*(a 1)*(a 5)^2/49 + 3*(a 2)^2/7 - 54*(a 2)*(a 4)*(a 5)/49 - 27*(a 3)^2*(a 5)/49 - 27*(a 3)*(a 4)^2/49 + 152*(a 3)*(a 5)^3/343 + 228*(a 4)^2*(a 5)^2/343 - 184*(a 5)^5/2401 + 7*(PowerSeries.coeff 10 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10] <;> ring
  have hs10 : PowerSeries.coeff 10 S = -2*(a 0)*(a 4)/49 - 2*(a 1)*(a 3)/49 + 5*(a 1)*(a 5)^2/343 - (a 2)^2/49 + 10*(a 2)*(a 4)*(a 5)/343 + 5*(a 3)^2*(a 5)/343 + 5*(a 3)*(a 4)^2/343 - 20*(a 3)*(a 5)^3/2401 - 30*(a 4)^2*(a 5)^2/2401 + 19*(a 5)^5/16807 := by
    have h := congrArg (PowerSeries.coeff 10) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hp2_5, hp3_6, hp4_7, hp5_8, hp6_9, hp7_10] at h
    first | exact h | linear_combination h / 7
  have hg10 : PowerSeries.coeff 10 G = 6*(a 0)*(a 4)/49 + 3*(a 1)*(a 3)/28 - 225*(a 1)*(a 5)^2/5488 + 5*(a 2)^2/98 - 27*(a 2)*(a 4)*(a 5)/343 - 213*(a 3)^2*(a 5)/5488 - 27*(a 3)*(a 4)^2/686 + 1749*(a 3)*(a 5)^3/76832 + 657*(a 4)^2*(a 5)^2/19208 - 1919*(a 5)^5/614656 := by
    have h := hg 10
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs10, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9] at h
    first | exact h | linear_combination h / 2
  have hp2_11 : PowerSeries.coeff 11 (S^2) = 2*(a 0)*(a 3)/49 - 2*(a 0)*(a 5)^2/343 + 2*(a 1)*(a 2)/49 - 4*(a 1)*(a 4)*(a 5)/343 - 4*(a 2)*(a 3)*(a 5)/343 - 2*(a 2)*(a 4)^2/343 + 4*(a 2)*(a 5)^3/2401 - 2*(a 3)^2*(a 4)/343 + 12*(a 3)*(a 4)*(a 5)^2/2401 + 4*(a 4)^3*(a 5)/2401 - 8*(a 4)*(a 5)^4/16807 + 2*(PowerSeries.coeff 11 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, pow_one] <;> ring
  have hp3_11 : PowerSeries.coeff 11 (S^3) = 6*(a 0)*(a 3)/49 - 9*(a 0)*(a 5)^2/343 + 6*(a 1)*(a 2)/49 - 18*(a 1)*(a 4)*(a 5)/343 - 18*(a 2)*(a 3)*(a 5)/343 - 9*(a 2)*(a 4)^2/343 + 27*(a 2)*(a 5)^3/2401 - 9*(a 3)^2*(a 4)/343 + 81*(a 3)*(a 4)*(a 5)^2/2401 + 27*(a 4)^3*(a 5)/2401 - 102*(a 4)*(a 5)^4/16807 + 3*(PowerSeries.coeff 11 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11] <;> ring
  have hp4_11 : PowerSeries.coeff 11 (S^4) = 12*(a 0)*(a 3)/49 - 24*(a 0)*(a 5)^2/343 + 12*(a 1)*(a 2)/49 - 48*(a 1)*(a 4)*(a 5)/343 - 48*(a 2)*(a 3)*(a 5)/343 - 24*(a 2)*(a 4)^2/343 + 88*(a 2)*(a 5)^3/2401 - 24*(a 3)^2*(a 4)/343 + 264*(a 3)*(a 4)*(a 5)^2/2401 + 88*(a 4)^3*(a 5)/2401 - 396*(a 4)*(a 5)^4/16807 + 4*(PowerSeries.coeff 11 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11] <;> ring
  have hp5_11 : PowerSeries.coeff 11 (S^5) = 20*(a 0)*(a 3)/49 - 50*(a 0)*(a 5)^2/343 + 20*(a 1)*(a 2)/49 - 100*(a 1)*(a 4)*(a 5)/343 - 100*(a 2)*(a 3)*(a 5)/343 - 50*(a 2)*(a 4)^2/343 + 30*(a 2)*(a 5)^3/343 - 50*(a 3)^2*(a 4)/343 + 90*(a 3)*(a 4)*(a 5)^2/343 + 30*(a 4)^3*(a 5)/343 - 1045*(a 4)*(a 5)^4/16807 + 5*(PowerSeries.coeff 11 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11] <;> ring
  have hp6_11 : PowerSeries.coeff 11 (S^6) = 30*(a 0)*(a 3)/49 - 90*(a 0)*(a 5)^2/343 + 30*(a 1)*(a 2)/49 - 180*(a 1)*(a 4)*(a 5)/343 - 180*(a 2)*(a 3)*(a 5)/343 - 90*(a 2)*(a 4)^2/343 + 60*(a 2)*(a 5)^3/343 - 90*(a 3)^2*(a 4)/343 + 180*(a 3)*(a 4)*(a 5)^2/343 + 60*(a 4)^3*(a 5)/343 - 2250*(a 4)*(a 5)^4/16807 + 6*(PowerSeries.coeff 11 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11] <;> ring
  have hp7_11 : PowerSeries.coeff 11 (S^7) = 6*(a 0)*(a 3)/7 - 3*(a 0)*(a 5)^2/7 + 6*(a 1)*(a 2)/7 - 6*(a 1)*(a 4)*(a 5)/7 - 6*(a 2)*(a 3)*(a 5)/7 - 3*(a 2)*(a 4)^2/7 + 107*(a 2)*(a 5)^3/343 - 3*(a 3)^2*(a 4)/7 + 321*(a 3)*(a 4)*(a 5)^2/343 + 107*(a 4)^3*(a 5)/343 - 87*(a 4)*(a 5)^4/343 + 7*(PowerSeries.coeff 11 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, hp6_11] <;> ring
  have hs11 : PowerSeries.coeff 11 S = -3*(a 0)*(a 3)/49 + 6*(a 0)*(a 5)^2/343 - 3*(a 1)*(a 2)/49 + 12*(a 1)*(a 4)*(a 5)/343 + 12*(a 2)*(a 3)*(a 5)/343 + 6*(a 2)*(a 4)^2/343 - 22*(a 2)*(a 5)^3/2401 + 6*(a 3)^2*(a 4)/343 - 66*(a 3)*(a 4)*(a 5)^2/2401 - 22*(a 4)^3*(a 5)/2401 + 99*(a 4)*(a 5)^4/16807 := by
    have h := congrArg (PowerSeries.coeff 11) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hp2_6, hp3_7, hp4_8, hp5_9, hp6_10, hp7_11] at h
    first | exact h | linear_combination h / 7
  have hg11 : PowerSeries.coeff 11 G = 3*(a 0)*(a 3)/14 - 25*(a 0)*(a 5)^2/392 + 10*(a 1)*(a 2)/49 - 173*(a 1)*(a 4)*(a 5)/1372 - 43*(a 2)*(a 3)*(a 5)/343 - 22*(a 2)*(a 4)^2/343 + 325*(a 2)*(a 5)^3/9604 - 177*(a 3)^2*(a 4)/2744 + 3945*(a 3)*(a 4)*(a 5)^2/38416 + 83*(a 4)^3*(a 5)/2401 - 6875*(a 4)*(a 5)^4/307328 := by
    have h := hg 11
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs11, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10] at h
    first | exact h | linear_combination h / 2
  have hp2_12 : PowerSeries.coeff 12 (S^2) = 2*(a 0)*(a 2)/49 + (a 1)^2/49 - 4*(a 1)*(a 5)^3/2401 - 12*(a 2)*(a 4)*(a 5)^2/2401 - 6*(a 3)^2*(a 5)^2/2401 - 12*(a 3)*(a 4)^2*(a 5)/2401 + 4*(a 3)*(a 5)^4/2401 - (a 4)^4/2401 + 8*(a 4)^2*(a 5)^3/2401 - 29*(a 5)^6/117649 + 2*(PowerSeries.coeff 12 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, pow_one] <;> ring
  have hp3_12 : PowerSeries.coeff 12 (S^3) = 6*(a 0)*(a 2)/49 - 6*(a 0)*(a 4)*(a 5)/343 + 3*(a 1)^2/49 - 6*(a 1)*(a 3)*(a 5)/343 - 3*(a 1)*(a 4)^2/343 - 3*(a 2)^2*(a 5)/343 - 6*(a 2)*(a 3)*(a 4)/343 - (a 3)^3/343 + 30*(a 3)*(a 5)^4/16807 + 60*(a 4)^2*(a 5)^3/16807 - 43*(a 5)^6/117649 + 3*(PowerSeries.coeff 12 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11, hp2_12] <;> ring
  have hp4_12 : PowerSeries.coeff 12 (S^4) = 12*(a 0)*(a 2)/49 - 24*(a 0)*(a 4)*(a 5)/343 + 6*(a 1)^2/49 - 24*(a 1)*(a 3)*(a 5)/343 - 12*(a 1)*(a 4)^2/343 + 4*(a 1)*(a 5)^3/343 - 12*(a 2)^2*(a 5)/343 - 24*(a 2)*(a 3)*(a 4)/343 + 12*(a 2)*(a 4)*(a 5)^2/343 - 4*(a 3)^3/343 + 6*(a 3)^2*(a 5)^2/343 + 12*(a 3)*(a 4)^2*(a 5)/343 - 80*(a 3)*(a 5)^4/16807 + (a 4)^4/343 - 160*(a 4)^2*(a 5)^3/16807 + 38*(a 5)^6/117649 + 4*(PowerSeries.coeff 12 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11, hp3_12] <;> ring
  have hp5_12 : PowerSeries.coeff 12 (S^5) = 20*(a 0)*(a 2)/49 - 60*(a 0)*(a 4)*(a 5)/343 + 10*(a 1)^2/49 - 60*(a 1)*(a 3)*(a 5)/343 - 30*(a 1)*(a 4)^2/343 + 100*(a 1)*(a 5)^3/2401 - 30*(a 2)^2*(a 5)/343 - 60*(a 2)*(a 3)*(a 4)/343 + 300*(a 2)*(a 4)*(a 5)^2/2401 - 10*(a 3)^3/343 + 150*(a 3)^2*(a 5)^2/2401 + 300*(a 3)*(a 4)^2*(a 5)/2401 - 425*(a 3)*(a 5)^4/16807 + 25*(a 4)^4/2401 - 850*(a 4)^2*(a 5)^3/16807 + 340*(a 5)^6/117649 + 5*(PowerSeries.coeff 12 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11, hp4_12] <;> ring
  have hp6_12 : PowerSeries.coeff 12 (S^6) = 30*(a 0)*(a 2)/49 - 120*(a 0)*(a 4)*(a 5)/343 + 15*(a 1)^2/49 - 120*(a 1)*(a 3)*(a 5)/343 - 60*(a 1)*(a 4)^2/343 + 240*(a 1)*(a 5)^3/2401 - 60*(a 2)^2*(a 5)/343 - 120*(a 2)*(a 3)*(a 4)/343 + 720*(a 2)*(a 4)*(a 5)^2/2401 - 20*(a 3)^3/343 + 360*(a 3)^2*(a 5)^2/2401 + 720*(a 3)*(a 4)^2*(a 5)/2401 - 1170*(a 3)*(a 5)^4/16807 + 60*(a 4)^4/2401 - 2340*(a 4)^2*(a 5)^3/16807 + 1046*(a 5)^6/117649 + 6*(PowerSeries.coeff 12 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11, hp5_12] <;> ring
  have hp7_12 : PowerSeries.coeff 12 (S^7) = 6*(a 0)*(a 2)/7 - 30*(a 0)*(a 4)*(a 5)/49 + 3*(a 1)^2/7 - 30*(a 1)*(a 3)*(a 5)/49 - 15*(a 1)*(a 4)^2/49 + 68*(a 1)*(a 5)^3/343 - 15*(a 2)^2*(a 5)/49 - 30*(a 2)*(a 3)*(a 4)/49 + 204*(a 2)*(a 4)*(a 5)^2/343 - 5*(a 3)^3/49 + 102*(a 3)^2*(a 5)^2/343 + 204*(a 3)*(a 4)^2*(a 5)/343 - 361*(a 3)*(a 5)^4/2401 + 17*(a 4)^4/343 - 722*(a 4)^2*(a 5)^3/2401 + 344*(a 5)^6/16807 + 7*(PowerSeries.coeff 12 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, hp6_11, hp6_12] <;> ring
  have hs12 : PowerSeries.coeff 12 S = -4*(a 0)*(a 2)/49 + 12*(a 0)*(a 4)*(a 5)/343 - 2*(a 1)^2/49 + 12*(a 1)*(a 3)*(a 5)/343 + 6*(a 1)*(a 4)^2/343 - 20*(a 1)*(a 5)^3/2401 + 6*(a 2)^2*(a 5)/343 + 12*(a 2)*(a 3)*(a 4)/343 - 60*(a 2)*(a 4)*(a 5)^2/2401 + 2*(a 3)^3/343 - 30*(a 3)^2*(a 5)^2/2401 - 60*(a 3)*(a 4)^2*(a 5)/2401 + 85*(a 3)*(a 5)^4/16807 - 5*(a 4)^4/2401 + 170*(a 4)^2*(a 5)^3/16807 - 68*(a 5)^6/117649 := by
    have h := congrArg (PowerSeries.coeff 12) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hp2_7, hp3_8, hp4_9, hp5_10, hp6_11, hp7_12] at h
    first | exact h | linear_combination h / 7
  have hg12 : PowerSeries.coeff 12 G = 16*(a 0)*(a 2)/49 - 52*(a 0)*(a 4)*(a 5)/343 + 9*(a 1)^2/56 - 419*(a 1)*(a 3)*(a 5)/2744 - 27*(a 1)*(a 4)^2/343 + 2895*(a 1)*(a 5)^3/76832 - 15*(a 2)^2*(a 5)/196 - 55*(a 2)*(a 3)*(a 4)/343 + 159*(a 2)*(a 4)*(a 5)^2/1372 - 149*(a 3)^3/5488 + 8977*(a 3)^2*(a 5)^2/153664 + 569*(a 3)*(a 4)^2*(a 5)/4802 - 103671*(a 3)*(a 5)^4/4302592 + 24*(a 4)^4/2401 - 6543*(a 4)^2*(a 5)^3/134456 + 337667*(a 5)^6/120472576 := by
    have h := hg 12
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs12, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11] at h
    first | exact h | linear_combination h / 2
  have hp2_13 : PowerSeries.coeff 13 (S^2) = 2*(a 0)*(a 1)/49 + 4*(a 0)*(a 3)*(a 5)/343 + 2*(a 0)*(a 4)^2/343 - 10*(a 0)*(a 5)^3/2401 + 4*(a 1)*(a 2)*(a 5)/343 + 4*(a 1)*(a 3)*(a 4)/343 - 30*(a 1)*(a 4)*(a 5)^2/2401 + 2*(a 2)^2*(a 4)/343 + 2*(a 2)*(a 3)^2/343 - 30*(a 2)*(a 3)*(a 5)^2/2401 - 30*(a 2)*(a 4)^2*(a 5)/2401 + 50*(a 2)*(a 5)^4/16807 - 30*(a 3)^2*(a 4)*(a 5)/2401 - 10*(a 3)*(a 4)^3/2401 + 200*(a 3)*(a 4)*(a 5)^3/16807 + 100*(a 4)^3*(a 5)^2/16807 - 264*(a 4)*(a 5)^5/117649 + 2*(PowerSeries.coeff 13 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, pow_one] <;> ring
  have hp3_13 : PowerSeries.coeff 13 (S^3) = 6*(a 0)*(a 1)/49 + 6*(a 0)*(a 3)*(a 5)/343 + 3*(a 0)*(a 4)^2/343 - 3*(a 0)*(a 5)^3/343 + 6*(a 1)*(a 2)*(a 5)/343 + 6*(a 1)*(a 3)*(a 4)/343 - 9*(a 1)*(a 4)*(a 5)^2/343 + 3*(a 2)^2*(a 4)/343 + 3*(a 2)*(a 3)^2/343 - 9*(a 2)*(a 3)*(a 5)^2/343 - 9*(a 2)*(a 4)^2*(a 5)/343 + 117*(a 2)*(a 5)^4/16807 - 9*(a 3)^2*(a 4)*(a 5)/343 - 3*(a 3)*(a 4)^3/343 + 468*(a 3)*(a 4)*(a 5)^3/16807 + 234*(a 4)^3*(a 5)^2/16807 - 657*(a 4)*(a 5)^5/117649 + 3*(PowerSeries.coeff 13 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11, hp2_12, hp2_13] <;> ring
  have hp4_13 : PowerSeries.coeff 13 (S^4) = 12*(a 0)*(a 1)/49 - 20*(a 0)*(a 5)^3/2401 - 60*(a 1)*(a 4)*(a 5)^2/2401 - 60*(a 2)*(a 3)*(a 5)^2/2401 - 60*(a 2)*(a 4)^2*(a 5)/2401 + 20*(a 2)*(a 5)^4/2401 - 60*(a 3)^2*(a 4)*(a 5)/2401 - 20*(a 3)*(a 4)^3/2401 + 80*(a 3)*(a 4)*(a 5)^3/2401 + 40*(a 4)^3*(a 5)^2/2401 - 872*(a 4)*(a 5)^5/117649 + 4*(PowerSeries.coeff 13 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11, hp3_12, hp3_13] <;> ring
  have hp5_13 : PowerSeries.coeff 13 (S^5) = 20*(a 0)*(a 1)/49 - 20*(a 0)*(a 3)*(a 5)/343 - 10*(a 0)*(a 4)^2/343 + 10*(a 0)*(a 5)^3/2401 - 20*(a 1)*(a 2)*(a 5)/343 - 20*(a 1)*(a 3)*(a 4)/343 + 30*(a 1)*(a 4)*(a 5)^2/2401 - 10*(a 2)^2*(a 4)/343 - 10*(a 2)*(a 3)^2/343 + 30*(a 2)*(a 3)*(a 5)^2/2401 + 30*(a 2)*(a 4)^2*(a 5)/2401 + 25*(a 2)*(a 5)^4/16807 + 30*(a 3)^2*(a 4)*(a 5)/2401 + 10*(a 3)*(a 4)^3/2401 + 100*(a 3)*(a 4)*(a 5)^3/16807 + 50*(a 4)^3*(a 5)^2/16807 - 375*(a 4)*(a 5)^5/117649 + 5*(PowerSeries.coeff 13 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11, hp4_12, hp4_13] <;> ring
  have hp6_13 : PowerSeries.coeff 13 (S^6) = 30*(a 0)*(a 1)/49 - 60*(a 0)*(a 3)*(a 5)/343 - 30*(a 0)*(a 4)^2/343 + 90*(a 0)*(a 5)^3/2401 - 60*(a 1)*(a 2)*(a 5)/343 - 60*(a 1)*(a 3)*(a 4)/343 + 270*(a 1)*(a 4)*(a 5)^2/2401 - 30*(a 2)^2*(a 4)/343 - 30*(a 2)*(a 3)^2/343 + 270*(a 2)*(a 3)*(a 5)^2/2401 + 270*(a 2)*(a 4)^2*(a 5)/2401 - 360*(a 2)*(a 5)^4/16807 + 270*(a 3)^2*(a 4)*(a 5)/2401 + 90*(a 3)*(a 4)^3/2401 - 1440*(a 3)*(a 4)*(a 5)^3/16807 - 720*(a 4)^3*(a 5)^2/16807 + 1656*(a 4)*(a 5)^5/117649 + 6*(PowerSeries.coeff 13 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11, hp5_12, hp5_13] <;> ring
  have hp7_13 : PowerSeries.coeff 13 (S^7) = 6*(a 0)*(a 1)/7 - 18*(a 0)*(a 3)*(a 5)/49 - 9*(a 0)*(a 4)^2/49 + 5*(a 0)*(a 5)^3/49 - 18*(a 1)*(a 2)*(a 5)/49 - 18*(a 1)*(a 3)*(a 4)/49 + 15*(a 1)*(a 4)*(a 5)^2/49 - 9*(a 2)^2*(a 4)/49 - 9*(a 2)*(a 3)^2/49 + 15*(a 2)*(a 3)*(a 5)^2/49 + 15*(a 2)*(a 4)^2*(a 5)/49 - 170*(a 2)*(a 5)^4/2401 + 15*(a 3)^2*(a 4)*(a 5)/49 + 5*(a 3)*(a 4)^3/49 - 680*(a 3)*(a 4)*(a 5)^3/2401 - 340*(a 4)^3*(a 5)^2/2401 + 914*(a 4)*(a 5)^5/16807 + 7*(PowerSeries.coeff 13 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, hp6_11, hp6_12, hp6_13] <;> ring
  have hs13 : PowerSeries.coeff 13 S = -5*(a 0)*(a 1)/49 + 10*(a 0)*(a 3)*(a 5)/343 + 5*(a 0)*(a 4)^2/343 - 15*(a 0)*(a 5)^3/2401 + 10*(a 1)*(a 2)*(a 5)/343 + 10*(a 1)*(a 3)*(a 4)/343 - 45*(a 1)*(a 4)*(a 5)^2/2401 + 5*(a 2)^2*(a 4)/343 + 5*(a 2)*(a 3)^2/343 - 45*(a 2)*(a 3)*(a 5)^2/2401 - 45*(a 2)*(a 4)^2*(a 5)/2401 + 60*(a 2)*(a 5)^4/16807 - 45*(a 3)^2*(a 4)*(a 5)/2401 - 15*(a 3)*(a 4)^3/2401 + 240*(a 3)*(a 4)*(a 5)^3/16807 + 120*(a 4)^3*(a 5)^2/16807 - 276*(a 4)*(a 5)^5/117649 := by
    have h := congrArg (PowerSeries.coeff 13) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hp2_8, hp3_9, hp4_10, hp5_11, hp6_12, hp7_13] at h
    first | exact h | linear_combination h / 7
  have hg13 : PowerSeries.coeff 13 G = 45*(a 0)*(a 1)/98 - 207*(a 0)*(a 3)*(a 5)/1372 - 27*(a 0)*(a 4)^2/343 + 1305*(a 0)*(a 5)^3/38416 - 15*(a 1)*(a 2)*(a 5)/98 - 225*(a 1)*(a 3)*(a 4)/1372 + 4101*(a 1)*(a 4)*(a 5)^2/38416 - 57*(a 2)^2*(a 4)/686 - 117*(a 2)*(a 3)^2/1372 + 2097*(a 2)*(a 3)*(a 5)^2/19208 + 267*(a 2)*(a 4)^2*(a 5)/2401 - 22865*(a 2)*(a 5)^4/1075648 + 4329*(a 3)^2*(a 4)*(a 5)/38416 + 183*(a 3)*(a 4)^3/4802 - 46785*(a 3)*(a 4)*(a 5)^3/537824 - 5917*(a 4)^3*(a 5)^2/134456 + 437949*(a 4)*(a 5)^5/30118144 := by
    have h := hg 13
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs13, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12] at h
    first | exact h | linear_combination h / 2
  have hp2_14 : PowerSeries.coeff 14 (S^2) = (a 0)^2/49 + 8*(a 0)*(a 2)*(a 5)/343 + 8*(a 0)*(a 3)*(a 4)/343 - 6*(a 0)*(a 4)*(a 5)^2/343 + 4*(a 1)^2*(a 5)/343 + 8*(a 1)*(a 2)*(a 4)/343 + 4*(a 1)*(a 3)^2/343 - 6*(a 1)*(a 3)*(a 5)^2/343 - 6*(a 1)*(a 4)^2*(a 5)/343 + 60*(a 1)*(a 5)^4/16807 + 4*(a 2)^2*(a 3)/343 - 3*(a 2)^2*(a 5)^2/343 - 12*(a 2)*(a 3)*(a 4)*(a 5)/343 - 2*(a 2)*(a 4)^3/343 + 240*(a 2)*(a 4)*(a 5)^3/16807 - 2*(a 3)^3*(a 5)/343 - 3*(a 3)^2*(a 4)^2/343 + 120*(a 3)^2*(a 5)^3/16807 + 360*(a 3)*(a 4)^2*(a 5)^2/16807 - 288*(a 3)*(a 5)^5/117649 + 60*(a 4)^4*(a 5)/16807 - 720*(a 4)^2*(a 5)^4/117649 + 212*(a 5)^7/823543 + 2*(PowerSeries.coeff 14 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, pow_one] <;> ring
  have hp3_14 : PowerSeries.coeff 14 (S^3) = 3*(a 0)^2/49 + 18*(a 0)*(a 2)*(a 5)/343 + 18*(a 0)*(a 3)*(a 4)/343 - 108*(a 0)*(a 4)*(a 5)^2/2401 + 9*(a 1)^2*(a 5)/343 + 18*(a 1)*(a 2)*(a 4)/343 + 9*(a 1)*(a 3)^2/343 - 108*(a 1)*(a 3)*(a 5)^2/2401 - 108*(a 1)*(a 4)^2*(a 5)/2401 + 165*(a 1)*(a 5)^4/16807 + 9*(a 2)^2*(a 3)/343 - 54*(a 2)^2*(a 5)^2/2401 - 216*(a 2)*(a 3)*(a 4)*(a 5)/2401 - 36*(a 2)*(a 4)^3/2401 + 660*(a 2)*(a 4)*(a 5)^3/16807 - 36*(a 3)^3*(a 5)/2401 - 54*(a 3)^2*(a 4)^2/2401 + 330*(a 3)^2*(a 5)^3/16807 + 990*(a 3)*(a 4)^2*(a 5)^2/16807 - 828*(a 3)*(a 5)^5/117649 + 165*(a 4)^4*(a 5)/16807 - 2070*(a 4)^2*(a 5)^4/117649 + 90*(a 5)^7/117649 + 3*(PowerSeries.coeff 14 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11, hp2_12, hp2_13, hp2_14] <;> ring
  have hp4_14 : PowerSeries.coeff 14 (S^4) = 6*(a 0)^2/49 + 24*(a 0)*(a 2)*(a 5)/343 + 24*(a 0)*(a 3)*(a 4)/343 - 24*(a 0)*(a 4)*(a 5)^2/343 + 12*(a 1)^2*(a 5)/343 + 24*(a 1)*(a 2)*(a 4)/343 + 12*(a 1)*(a 3)^2/343 - 24*(a 1)*(a 3)*(a 5)^2/343 - 24*(a 1)*(a 4)^2*(a 5)/343 + 276*(a 1)*(a 5)^4/16807 + 12*(a 2)^2*(a 3)/343 - 12*(a 2)^2*(a 5)^2/343 - 48*(a 2)*(a 3)*(a 4)*(a 5)/343 - 8*(a 2)*(a 4)^3/343 + 1104*(a 2)*(a 4)*(a 5)^3/16807 - 8*(a 3)^3*(a 5)/343 - 12*(a 3)^2*(a 4)^2/343 + 552*(a 3)^2*(a 5)^3/16807 + 1656*(a 3)*(a 4)^2*(a 5)^2/16807 - 1452*(a 3)*(a 5)^5/117649 + 276*(a 4)^4*(a 5)/16807 - 3630*(a 4)^2*(a 5)^4/117649 + 1144*(a 5)^7/823543 + 4*(PowerSeries.coeff 14 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, hp3_11, hp3_12, hp3_13, hp3_14] <;> ring
  have hp5_14 : PowerSeries.coeff 14 (S^5) = 10*(a 0)^2/49 + 20*(a 0)*(a 2)*(a 5)/343 + 20*(a 0)*(a 3)*(a 4)/343 - 180*(a 0)*(a 4)*(a 5)^2/2401 + 10*(a 1)^2*(a 5)/343 + 20*(a 1)*(a 2)*(a 4)/343 + 10*(a 1)*(a 3)^2/343 - 180*(a 1)*(a 3)*(a 5)^2/2401 - 180*(a 1)*(a 4)^2*(a 5)/2401 + 325*(a 1)*(a 5)^4/16807 + 10*(a 2)^2*(a 3)/343 - 90*(a 2)^2*(a 5)^2/2401 - 360*(a 2)*(a 3)*(a 4)*(a 5)/2401 - 60*(a 2)*(a 4)^3/2401 + 1300*(a 2)*(a 4)*(a 5)^3/16807 - 60*(a 3)^3*(a 5)/2401 - 90*(a 3)^2*(a 4)^2/2401 + 650*(a 3)^2*(a 5)^3/16807 + 1950*(a 3)*(a 4)^2*(a 5)^2/16807 - 1810*(a 3)*(a 5)^5/117649 + 325*(a 4)^4*(a 5)/16807 - 4525*(a 4)^2*(a 5)^4/117649 + 1485*(a 5)^7/823543 + 5*(PowerSeries.coeff 14 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11, hp4_12, hp4_13, hp4_14] <;> ring
  have hp6_14 : PowerSeries.coeff 14 (S^6) = 15*(a 0)^2/49 - 90*(a 0)*(a 4)*(a 5)^2/2401 - 90*(a 1)*(a 3)*(a 5)^2/2401 - 90*(a 1)*(a 4)^2*(a 5)/2401 + 30*(a 1)*(a 5)^4/2401 - 45*(a 2)^2*(a 5)^2/2401 - 180*(a 2)*(a 3)*(a 4)*(a 5)/2401 - 30*(a 2)*(a 4)^3/2401 + 120*(a 2)*(a 4)*(a 5)^3/2401 - 30*(a 3)^3*(a 5)/2401 - 45*(a 3)^2*(a 4)^2/2401 + 60*(a 3)^2*(a 5)^3/2401 + 180*(a 3)*(a 4)^2*(a 5)^2/2401 - 1314*(a 3)*(a 5)^5/117649 + 30*(a 4)^4*(a 5)/2401 - 3285*(a 4)^2*(a 5)^4/117649 + 1158*(a 5)^7/823543 + 6*(PowerSeries.coeff 14 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11, hp5_12, hp5_13, hp5_14] <;> ring
  have hp7_14 : PowerSeries.coeff 14 (S^7) = 3*(a 0)^2/7 - 6*(a 0)*(a 2)*(a 5)/49 - 6*(a 0)*(a 3)*(a 4)/49 + 24*(a 0)*(a 4)*(a 5)^2/343 - 3*(a 1)^2*(a 5)/49 - 6*(a 1)*(a 2)*(a 4)/49 - 3*(a 1)*(a 3)^2/49 + 24*(a 1)*(a 3)*(a 5)^2/343 + 24*(a 1)*(a 4)^2*(a 5)/343 - 30*(a 1)*(a 5)^4/2401 - 3*(a 2)^2*(a 3)/49 + 12*(a 2)^2*(a 5)^2/343 + 48*(a 2)*(a 3)*(a 4)*(a 5)/343 + 8*(a 2)*(a 4)^3/343 - 120*(a 2)*(a 4)*(a 5)^3/2401 + 8*(a 3)^3*(a 5)/343 + 12*(a 3)^2*(a 4)^2/343 - 60*(a 3)^2*(a 5)^3/2401 - 180*(a 3)*(a 4)^2*(a 5)^2/2401 + 132*(a 3)*(a 5)^5/16807 - 30*(a 4)^4*(a 5)/2401 + 330*(a 4)^2*(a 5)^4/16807 - 638*(a 5)^7/823543 + 7*(PowerSeries.coeff 14 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, hp6_11, hp6_12, hp6_13, hp6_14] <;> ring
  have hs14 : PowerSeries.coeff 14 S = -3*(a 0)^2/49 + 6*(a 0)*(a 2)*(a 5)/343 + 6*(a 0)*(a 3)*(a 4)/343 - 24*(a 0)*(a 4)*(a 5)^2/2401 + 3*(a 1)^2*(a 5)/343 + 6*(a 1)*(a 2)*(a 4)/343 + 3*(a 1)*(a 3)^2/343 - 24*(a 1)*(a 3)*(a 5)^2/2401 - 24*(a 1)*(a 4)^2*(a 5)/2401 + 30*(a 1)*(a 5)^4/16807 + 3*(a 2)^2*(a 3)/343 - 12*(a 2)^2*(a 5)^2/2401 - 48*(a 2)*(a 3)*(a 4)*(a 5)/2401 - 8*(a 2)*(a 4)^3/2401 + 120*(a 2)*(a 4)*(a 5)^3/16807 - 8*(a 3)^3*(a 5)/2401 - 12*(a 3)^2*(a 4)^2/2401 + 60*(a 3)^2*(a 5)^3/16807 + 180*(a 3)*(a 4)^2*(a 5)^2/16807 - 132*(a 3)*(a 5)^5/117649 + 30*(a 4)^4*(a 5)/16807 - 330*(a 4)^2*(a 5)^4/117649 + 638*(a 5)^7/5764801 := by
    have h := congrArg (PowerSeries.coeff 14) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hp2_9, hp3_10, hp4_11, hp5_12, hp6_13, hp7_14] at h
    first | exact h | linear_combination h / 7
  have hg14 : PowerSeries.coeff 14 G = 15*(a 0)^2/49 - 40*(a 0)*(a 2)*(a 5)/343 - 45*(a 0)*(a 3)*(a 4)/343 + 15*(a 0)*(a 4)*(a 5)^2/196 - 325*(a 1)^2*(a 5)/5488 - 47*(a 1)*(a 2)*(a 4)/343 - 393*(a 1)*(a 3)^2/5488 + 885*(a 1)*(a 3)*(a 5)^2/10976 + 795*(a 1)*(a 4)^2*(a 5)/9604 - 63825*(a 1)*(a 5)^4/4302592 - 101*(a 2)^2*(a 3)/1372 + 225*(a 2)^2*(a 5)^2/5488 + 825*(a 2)*(a 3)*(a 4)*(a 5)/4802 + 10*(a 2)*(a 4)^3/343 - 8355*(a 2)*(a 4)*(a 5)^3/134456 + 2245*(a 3)^3*(a 5)/76832 + 855*(a 3)^2*(a 4)^2/19208 - 67845*(a 3)^2*(a 5)^3/2151296 - 25815*(a 3)*(a 4)^2*(a 5)^2/268912 + 607911*(a 3)*(a 5)^5/60236288 - 545*(a 4)^4*(a 5)/33614 + 384555*(a 4)^2*(a 5)^4/15059072 - 11984425*(a 5)^7/11806312448 := by
    have h := hg 14
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs14, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13] at h
    first | exact h | linear_combination h / 2
  constructor
  · rw [hg7]
    simp [Apoly] <;> ring
  · rw [hg14]
    simp [Bpoly] <;> ring
theorem analytic_jets (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (q : ℂ[X]) (hqm : q.Monic) (hqd : q.natDegree = n) (hqc : q.coeff (n-1) = 0)
    (r : ℝ) (hr : 0 < r) (φ g : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0 = 1)
    (hrel : ∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : g 0 = 1)
    (hsq : ∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u) :
    iteratedDeriv n g 0 / (n.factorial:ℂ) = Apoly n q.coeff ∧
    iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ) = Bpoly n q.coeff := by
  obtain ⟨hS0,hG0,he,hg'⟩ := series_eq n q hqd r hr φ g hφ hφ0 hrel hg hg0 hsq
  have ht : q.coeff n = 1 := hqd ▸ hqm.coeff_natDegree
  interval_cases n
  · simpa only [analyticTaylorSeries_coeff] using jets5 _ _ _ hS0 hG0 hqc ht he hg'
  · simpa only [analyticTaylorSeries_coeff] using jets6 _ _ _ hS0 hG0 hqc ht he hg'
  · simpa only [analyticTaylorSeries_coeff] using jets7 _ _ _ hS0 hG0 hqc ht he hg'
end Jet114
open Jet114
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n hn5 hn7 b Cn C2 M E Fl Q α d m hQ hdm rp rQ φ g φQ gQ hrp hrQ hpE hQE
  obtain ⟨hQm,hQd,hQc⟩ := hQ
  let P := C α + C d * Q.comp (C m * X)
  have hn2 : 2 ≤ n := by omega
  have hd0 : d ≠ 0 := by intro h; simp [h] at hdm
  have hm0 : m ≠ 0 := by intro h; rw [h,zero_pow (by omega),mul_zero] at hdm; exact zero_ne_one hdm
  have htop : Q.coeff n = 1 := hQd ▸ hQm.coeff_natDegree
  have ha0 : P.coeff 0 = α+d*Q.coeff 0 := by simp [P,comp_C_mul_X_coeff]
  have haj : ∀ j, 1 ≤ j → P.coeff j = d*m^j*Q.coeff j := by
    intro j hj
    simp only [P, coeff_add, coeff_C, coeff_C_mul, comp_C_mul_X_coeff, show j ≠ 0 by omega, if_false,zero_add]
    ring
  have hpTop : P.coeff n = 1 := by rw [haj _ (by omega),htop,mul_one,hdm]
  have hpLe : P.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [haj _ (by omega),Q.coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  have hpD : P.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hpLe (hpTop ▸ one_ne_zero)
  have hpM : P.Monic := by rw [Monic,leadingCoeff,hpD,hpTop]
  have hpC : P.coeff (n-1) = 0 := by rw [haj _ (by omega),hQc,mul_zero]
  have hj (q : ℂ[X]) (hq : M q) (r : ℝ) (hr : 0<r) (φ g : ℂ→ℂ) (he : E q r φ g) :
      Cn g = Apoly n q.coeff ∧ C2 g = Bpoly n q.coeff := by
    obtain ⟨hm,hd,hc⟩ := hq
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he
    exact analytic_jets n hn5 hn7 q hm hd hc r hr φ g h1 h2 h3 h4 h5 h6
  obtain ⟨hAp,hBp⟩ := hj P ⟨hpM,hpD,hpC⟩ rp hrp φ g hpE
  obtain ⟨hAQ,hBQ⟩ := hj Q ⟨hQm,hQd,hQc⟩ rQ hrQ φQ gQ hQE
  have hmod := sq_mod_derivative_affine Q n hn2 hQm hQd hQc α d m hd0 hm0
  change P^2 % P.derivative = _ at hmod
  have hR0 : (P^2 % P.derivative).coeff 0 =
      α^2 + 2*α*d*Q.coeff 0 + d^2*(Q^2 % Q.derivative).coeff 0 := by
    rw [hmod]
    simp only [coeff_add, coeff_C_mul, comp_C_mul_X_coeff, coeff_sub, coeff_X_mul_derivative, coeff_C,
      if_true, pow_zero, mul_one]
    push_cast; ring
  have hRj : ∀ j, 1 ≤ j → (P^2 % P.derivative).coeff j =
      2*α*d*m^j*(1 - (j:ℂ)/(n:ℂ))*Q.coeff j + d^2*m^j*(Q^2 % Q.derivative).coeff j := by
    intro j hj
    rw [hmod]
    simp only [coeff_add, coeff_C_mul, comp_C_mul_X_coeff, coeff_sub, coeff_X_mul_derivative, coeff_C,
      show j ≠ 0 by omega, if_false, zero_add]
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  obtain ⟨hA,hB,hdA⟩ := affine_identities n hn5 hn7 P.coeff Q.coeff (P^2 % P.derivative).coeff
    (Q^2 % Q.derivative).coeff α d m hdm ha0 haj hR0 hRj
  refine ⟨?_,?_,?_⟩
  · rw [hAp,hAQ]; exact hA
  · rw [hBp,hAQ,hBQ]; exact hB
  intro F FQ φF gF φFQ gFQ ρ r ρQ rQ' hρ hr hρQ hrQ' hFl hFlQ
  have hflow (q : ℂ[X]) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ) (ρ r : ℝ)
      (hρ : 0 < ρ) (hr : 0 < r) (hf : Fl q F φF gF ρ r) :
      deriv (fun β => Cn (gF β)) 0 = dApoly n q.coeff (q^2 % q.derivative).coeff := by
    obtain ⟨hF0,hFall⟩ := hf
    have hev : (fun β => Cn (gF β)) =ᶠ[nhds 0] (fun β => Apoly n (F β).coeff) := by
      filter_upwards [ball_mem_nhds (0:ℂ) hρ] with β hβ
      obtain ⟨hm,_,he⟩ := hFall β hβ
      exact (hj _ hm r hr _ _ he).1
    have hD := hasDerivAt_Apoly n hn5 hn7 (fun β => (F β).coeff) _ 0
      (fun j => (hFall 0 (mem_ball_self hρ)).2.1 j)
    rw [hev.deriv_eq,hD.deriv,hF0]
  rw [hflow P F φF gF ρ r hρ hr hFl,hflow Q FQ φFQ gFQ ρQ rQ' hρQ hrQ' hFlQ,hAQ]
  exact hdA
