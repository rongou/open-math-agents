import OMAStatements.S_oeis_a227597
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Credit: @minimumnz
/-!
The exact Weyl coefficient and a comparison of two explicit compact integrals
separate the combinatorial identification from the local limit calculation.
The rectangular factorial asymptotic, its transfer, and the numerical
prefactor are proved below. The desk notes give proofs of both hypotheses.
-/
namespace OMA.R_oeis_a227597_R1

open OMA.S_oeis_a227597 Filter Finset MeasureTheory
open scoped Topology
/-- Paired rectangular Weyl integrals for sorted paths and standard tableaux. -/
def H1 : Prop :=
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 6:ℝ)*(2*Real.pi)^5)
  ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 6^6 * 7^(6*(n-1)) * I n true ∧
    (((6*n).factorial:ℝ) * (∏ j ∈ range 6, (j.factorial:ℝ)) /
      ∏ j ∈ range 6, ((n+j).factorial:ℝ)) = 6^(6*n) * I n false

/-- Gaussian comparison for the two explicit trigonometric integrals. -/
def H2 : Prop :=
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 6:ℝ)*(2*Real.pi)^5)
  Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (48/49:ℝ))^35))

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227597.main := by
  classical
  intro count gaussian
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    Real.sqrt k * (∏ j ∈ range k, (j.factorial:ℝ)) / (Real.sqrt (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [Nat.factorial_ne_zero]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [Nat.add_sub_cancel] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (Real.sqrt n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (Real.sqrt (2*Real.pi) / Real.sqrt (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/Real.exp 1 = (k:ℝ)*((n:ℝ)/Real.exp 1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/Real.exp 1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n k]
    have hex : (Real.sqrt n)^((d+1)^2-1) = (Real.sqrt n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, Real.sq_sqrt hnP.le, ← Finset.prod_pow_eq_pow_sum]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (Real.sqrt n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,Real.sqrt_mul hkP.le,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow,div_pow]
    have he : (Real.sqrt n)^k = (Real.sqrt n)^d * Real.sqrt n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 6:ℝ)*(2*Real.pi)^5)
  have hexact : ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 6^6 * 7^(6*(n-1)) * I n true ∧
    (((6*n).factorial:ℝ) * (∏ j ∈ range 6, (j.factorial:ℝ)) /
      ∏ j ∈ range 6, ((n+j).factorial:ℝ)) = 6^(6*n) * I n false := count
  have hg : Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (48/49:ℝ))^35)) := gaussian
  let C : ℝ := (6/7:ℝ)^6 * (U 6 * (1 / (Real.sqrt (48/49:ℝ))^35))
  have hU : U 6 = Real.sqrt 6 * 34560 / (Real.sqrt (2*Real.pi))^5 := by
    norm_num [U, Finset.prod_range_succ, Nat.factorial]
  have hC : 0 < C := by dsimp only [C]; rw [hU]; positivity
  have hr : Tendsto (fun n : ℕ => hook 6 n * (Real.sqrt n)^35 / (6:ℝ)^(6*n))
      atTop (𝓝 (U 6)) := by
    have t := scaled_hook 5
    rw [show ((5:ℕ):ℝ)+1=6 by norm_num] at t
    exact t
  have comb := (hr.mul hg).const_mul ((6/7:ℝ)^6)
  have norm : Tendsto (fun n : ℕ => (a n:ℝ) * (Real.sqrt n)^35 / (7:ℝ)^(6*n))
      atTop (𝓝 C) := by
    apply comb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ha, hh⟩ := hexact n hn
    change hook 6 n = _ at hh
    have pos : 0 < hook 6 n := by dsimp [hook]; positivity
    have hi : I n false ≠ 0 := by
      intro h
      rw [hh,h,mul_zero] at pos
      exact (lt_irrefl _ pos)
    have hpow : (7:ℝ)^(6*n) = 7^(6*(n-1))*7^6 := by
      rw [← pow_add]
      congr 1
      omega
    try dsimp only
    rw [ha, hh, hpow]
    field_simp [hi]
    <;> ring
  have rootpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (Real.sqrt x ^ q)^2 = x^q := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hx]
  have hp : (Real.sqrt Real.pi)^2=Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hconst : C = ((5:ℝ)*7^29/(2^58*3^8)) / (Real.sqrt Real.pi)^5 := by
    dsimp only [C]
    rw [hU, Real.sqrt_mul (by norm_num : (0:ℝ)≤2), mul_pow]
    have small : (6/7:ℝ)^6 * (Real.sqrt 6 * 34560 / (Real.sqrt 2)^5 * (1 / (Real.sqrt (48/49:ℝ))^35))
        = (5:ℝ)*7^29/(2^58*3^8) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, div_pow, one_pow, rootpow 2 (by norm_num) 5, rootpow (48/49:ℝ) (by norm_num) 35,
        Real.sq_sqrt (by norm_num : (0:ℝ)≤6), Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
      norm_num
    linear_combination (norm := field_simp <;> ring) (1 / (Real.sqrt Real.pi)^5) * small
  have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(Real.sqrt x)^q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have target (n : ℕ) : 5 * (7 : ℝ) ^ (6 * n + 29) /
        ((2 : ℝ) ^ 58 * (3 : ℝ) ^ 8 * Real.pi ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((35 : ℝ) / 2)) =
      C * (7:ℝ)^(6*n) / (Real.sqrt n)^35 := by
    rw [hconst, pow_add]
    rw [← rr Real.pi Real.pi_pos.le 5, ← rr (n:ℝ) (Nat.cast_nonneg n) 35]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := norm.div_const C
  rw [div_self hC.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (C*(7:ℝ)^(6*n)/(Real.sqrt n)^35) := by
      try dsimp only
      field_simp [hC.ne']
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n).symm

end OMA.R_oeis_a227597_R1


namespace OMACombCase1


open Filter Finset MeasureTheory Set
open scoped Topology

section GenericWeylH1

/-! ### Part 1: Integral-to-Laurent-Coefficient Bridge -/

private theorem integral_char_h1 (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst k; simp; ring
  · rw [if_neg hk,
      integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := Complex.exp_int_mul_two_pi_mul_I k
    have hr : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    conv_lhs => lhs; lhs; rw [hr, Complex.exp_add, he, mul_one]
    simp

private theorem cube_char_h1 {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, Complex.exp ((k i : ℂ) * Complex.I * (x i : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      (Set.univ : Set (Fin d)).pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) =>
      Complex.exp ((k i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_char_h1]
  by_cases hk : k = 0
  · subst k; simp
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem finite_fourier_integral_h1 {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, Complex.exp ((k j i : ℂ) * Complex.I * (x i : ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2 * Real.pi : ℂ) ^ d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, cube_char_h1]
    split <;> simp_all
  · intro j _
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

private theorem exists_chart_h1 (d : ℕ) :
    ∃ E : (Fin d → ℝ) → AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ,
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1) =
      Complex.exp (Complex.I * (x i : ℂ))) ∧
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1) =
      star (Complex.exp (Complex.I * (x i : ℂ)))) ∧
    ∀ p, (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (E x p).re) =
      (p.coeff 0).re * (2 * Real.pi) ^ d := by
  classical
  let character (x : Fin d → ℝ) : Multiplicative (Fin d → ℤ) →* ℂ := {
    toFun k := ∏ i, Complex.exp (((Multiplicative.toAdd k i : ℤ) : ℂ) * Complex.I * (x i : ℂ))
    map_one' := by simp
    map_mul' k l := by
      change (∏ i, Complex.exp ((((k.toAdd i + l.toAdd i : ℤ) : ℂ)) * Complex.I * x i)) = _
      simp_rw [Int.cast_add, add_mul, Complex.exp_add]
      rw [Finset.prod_mul_distrib] }
  let evaluate (x : Fin d → ℝ) : AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ :=
    AddMonoidAlgebra.lift ℂ ℂ _ (character x)
  have eval_single (x : Fin d → ℝ) (k : Fin d → ℤ) (c : ℂ) :
      evaluate x (AddMonoidAlgebra.single k c) =
        c * ∏ i, Complex.exp ((k i : ℂ) * Complex.I * x i) := by
    simp [evaluate, AddMonoidAlgebra.lift_apply, character]
  have integral_evaluate (p : AddMonoidAlgebra ℂ (Fin d → ℤ)) :
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p) =
        p.coeff 0 * (2 * Real.pi : ℂ) ^ d := by
    have he (x : Fin d → ℝ) : evaluate x p = ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, Complex.exp ((j i : ℂ) * Complex.I * x i) := rfl
    simp_rw [he]
    rw [finite_fourier_integral_h1]
    by_cases hz : 0 ∈ p.coeff.support
    · simp [hz]
    · have hc : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hz
      simp [hz, hc]
  refine ⟨evaluate, ?_, ?_, ?_⟩
  · intro x i
    rw [eval_single, one_mul, Finset.prod_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro x i
    rw [eval_single, one_mul, Finset.prod_eq_single i]
    · simp [← Complex.exp_conj, mul_comm]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro p
    have hc : Continuous (fun x : Fin d → ℝ => evaluate x p) := by
      change Continuous (fun x : Fin d → ℝ => ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, Complex.exp ((j i : ℂ) * Complex.I * x i))
      fun_prop
    have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x; simp [abs_le, Pi.le_def, forall_and]
    have hi : IntegrableOn (fun x => evaluate x p) {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
      rw [box]; exact hc.continuousOn.integrableOn_compact isCompact_Icc
    rw [show (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (evaluate x p).re) =
        (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p).re from integral_re hi,
      integral_evaluate]
    rw [show (2 * (Real.pi : ℂ)) ^ d = (((2 * Real.pi) ^ d : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.re_mul_ofReal _ _

private theorem orderedWeight_h1 {k : ℕ} (z : Fin k → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖z i - z j‖) =
      ‖∏ i, ∏ j, (if i < j then z i - z j else 1)‖ ^ 2 := by
  classical
  have row (i : Fin k) : (∏ j ∈ univ.erase i, ‖z i - z j‖) =
      ∏ j, (‖(if i < j then z i - z j else 1)‖ * ‖(if j < i then z j - z i else 1)‖) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, if_false, norm_one, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.mpr h.le, norm_sub_rev]
    · simp [h, not_lt.mpr h.le]
  simp_rw [row, Finset.prod_mul_distrib]
  conv_lhs => rhs; rw [Finset.prod_comm]
  simp [sq, norm_prod]

private abbrev Alg (d : ℕ) := AddMonoidAlgebra ℂ (Fin d → ℤ)

private def eVec (d : ℕ) : Fin (d + 1) → (Fin d → ℤ) :=
  Fin.cases 0 (fun i => Pi.single i (1 : ℤ))

private lemma eVec_eval (d : ℕ) (a : Fin (d + 1) → ℤ) (j : Fin d) :
    (∑ i : Fin (d + 1), a i • eVec d i) j = a j.succ := by
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  simp only [eVec, Fin.cases_zero, Pi.zero_apply, Fin.cases_succ, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma sum_zsmul_eVec_eq_zero_iff (d : ℕ) (a : Fin (d + 1) → ℤ)
    (hsum : ∑ i : Fin (d + 1), a i = 0) :
    (∑ i : Fin (d + 1), a i • eVec d i = 0) ↔ ∀ i : Fin (d + 1), a i = 0 := by
  constructor
  · intro h
    have hsucc : ∀ j : Fin d, a j.succ = 0 := by
      intro j; rw [← eVec_eval d a j, h]; rfl
    have h0 : a 0 = 0 := by
      rw [Fin.sum_univ_succ] at hsum
      have hrest : ∑ j : Fin d, a j.succ = 0 := Finset.sum_eq_zero (fun j _ => hsucc j)
      linarith
    intro i; refine Fin.cases h0 hsucc i
  · intro h; exact Finset.sum_eq_zero (fun i _ => by simp [h i])

private lemma single_one_pow {R G : Type*} [CommRing R] [AddCommGroup G] (g : G) (k : ℕ) :
    (AddMonoidAlgebra.single g (1 : R)) ^ k = AddMonoidAlgebra.single ((k : ℤ) • g) 1 := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; push_cast; rw [add_smul, one_smul]

private lemma prod_single_one {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (g : ι → G) :
    (∏ i ∈ s, AddMonoidAlgebra.single (g i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_insert ha]

private lemma coeff_zero_sum {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R G) :
    (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma prod_lt_mul_prod_lt_eq_det_mul_det {A : Type*} [CommRing A] {k : ℕ}
    (u v : Fin k → A) :
    (∏ i : Fin k, ∏ j : Fin k, if i < j then u i - u j else 1) *
      (∏ i : Fin k, ∏ j : Fin k, if i < j then v i - v j else 1) =
      (Matrix.vandermonde u).det * (Matrix.vandermonde v).det := by
  have hsingle : ∀ w : Fin k → A,
      (∏ i : Fin k, ∏ j : Fin k, if i < j then w i - w j else 1) =
        (-1 : A) ^ (∑ i : Fin k, (Finset.Ioi i).card) * (Matrix.vandermonde w).det := by
    intro w
    rw [Matrix.det_vandermonde]
    have hinner : ∀ i : Fin k,
        (∏ j : Fin k, if i < j then w i - w j else 1) =
          (-1 : A) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (w j - w i) := by
      intro i
      have hfilt : (∏ j : Fin k, if i < j then w i - w j else 1) =
          ∏ j ∈ Finset.Ioi i, (w i - w j) := by
        rw [← Finset.prod_filter]; congr 1; ext j; simp [Finset.mem_Ioi]
      rw [hfilt]
      have hneg : (∏ j ∈ Finset.Ioi i, (w i - w j)) =
          ∏ j ∈ Finset.Ioi i, ((-1 : A) * (w j - w i)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hsingle u, hsingle v]
  set C := ∑ i : Fin k, (Finset.Ioi i).card
  have hsq : (-1 : A) ^ C * (-1 : A) ^ C = 1 := by
    rw [← mul_pow]; norm_num
  calc
    ((-1 : A) ^ C * (Matrix.vandermonde u).det) * ((-1 : A) ^ C * (Matrix.vandermonde v).det)
      = ((-1 : A) ^ C * (-1 : A) ^ C) * ((Matrix.vandermonde u).det * (Matrix.vandermonde v).det) := by ring
    _ = (Matrix.vandermonde u).det * (Matrix.vandermonde v).det := by rw [hsq, one_mul]

/-! ### Part 2: Rectangular SYT Hook-Length Formula (Generic `d`) -/

private lemma det_vandermonde_single_gen (d : ℕ) (f : Fin (d + 1) → (Fin d → ℤ)) :
    (Matrix.vandermonde (fun i => AddMonoidAlgebra.single (f i) (1 : ℂ))).det =
      ∑ σ : Equiv.Perm (Fin (d + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (d + 1))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change Equiv.Perm.sign σ⁻¹ •
      (∏ i : Fin (d + 1), Matrix.vandermonde (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1
  have hprod : (∏ i : Fin (d + 1), Matrix.vandermonde
      (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
    simp_rw [Matrix.vandermonde_apply, single_one_pow]
    rw [prod_single_one]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ) • f (σ⁻¹ i))]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hinv : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hprod, map_inv, hinv, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

private lemma multinomial_sum_single_gen (d m : ℕ) :
    (∑ i : Fin (d + 1), AddMonoidAlgebra.single (eVec d i) (1 : ℂ)) ^ m =
      ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag m,
        (Nat.multinomial Finset.univ k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : (∏ i : Fin (d + 1), AddMonoidAlgebra.single (eVec d i) (1 : ℂ) ^ k i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
    simp_rw [single_one_pow]
    exact prod_single_one Finset.univ (fun i => ((k i : ℕ) : ℤ) • eVec d i)
  rw [hprod, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]

private noncomputable def invFactMat (d n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun i j => if (j : ℕ) ≤ n + (i : ℕ) then (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)⁻¹) else 0

private lemma inner_piAntidiag_sum_gen (d n : ℕ) (σ τ : Equiv.Perm (Fin (d + 1))) :
    (∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
      if (∑ i : Fin (d + 1),
          (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
      then (Nat.multinomial Finset.univ k : ℂ)
      else 0) =
      (((d + 1) * n).factorial : ℂ) * ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i) := by
  have hperm_sum : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ)) = ∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) := by
    rw [Equiv.sum_comp σ (fun x : Fin (d + 1) => ((x : ℕ) : ℤ)),
      Equiv.sum_comp τ (fun x : Fin (d + 1) => ((x : ℕ) : ℤ))]
  have hcond_iff : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
      ((∑ i : Fin (d + 1),
          (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0) ↔
        ∀ i : Fin (d + 1), ((k i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
    intro k hk
    have hk_sum : ∑ i : Fin (d + 1), k i = (d + 1) * n := (Finset.mem_piAntidiag.mp hk).1
    have ha_sum : ∑ i : Fin (d + 1),
        (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_sum_z : (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ)) = ((d + 1 : ℕ) : ℤ) * (n : ℤ) := by
        exact_mod_cast hk_sum
      linarith
    rw [sum_zsmul_eVec_eq_zero_iff d _ ha_sum]
    constructor <;> intro h i <;> linarith [h i]
  by_cases hle : ∀ i : Fin (d + 1), (σ i : ℕ) ≤ n + (τ i : ℕ)
  · let k₀ : Fin (d + 1) → ℕ := fun i => n + (τ i : ℕ) - (σ i : ℕ)
    have hk₀_z : ∀ i : Fin (d + 1),
        ((k₀ i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
      intro i; dsimp [k₀]; have hi := hle i; omega
    have hk₀_sum : ∑ i : Fin (d + 1), k₀ i = (d + 1) * n := by
      have hz : ((∑ i : Fin (d + 1), k₀ i : ℕ) : ℤ) = (((d + 1) * n : ℕ) : ℤ) := by
        push_cast
        rw [Finset.sum_congr rfl fun i _ => hk₀_z i]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith
      exact Int.ofNat.inj hz
    have hk₀_mem : k₀ ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n) :=
      Finset.mem_piAntidiag.mpr ⟨hk₀_sum, fun i _ => Finset.mem_univ i⟩
    rw [Finset.sum_eq_single k₀]
    · rw [if_pos ((hcond_iff k₀ hk₀_mem).mpr hk₀_z)]
      have hspec : (∏ i : Fin (d + 1), (k₀ i).factorial) * Nat.multinomial Finset.univ k₀ =
          ((d + 1) * n).factorial := by
        rw [Nat.multinomial_spec, hk₀_sum]
      have hspec_c : (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ)) * (Nat.multinomial Finset.univ k₀ : ℂ) =
          (((d + 1) * n).factorial : ℂ) := by exact_mod_cast hspec
      have hprod_ne : (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        exact_mod_cast Nat.factorial_ne_zero (k₀ i)
      have hmat : (∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) =
          (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [invFactMat, hle i, k₀]
      rw [hmat]
      apply mul_left_cancel₀ hprod_ne
      rw [hspec_c, mul_comm (((d + 1) * n).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    · intro k hk hne
      refine if_neg fun h => hne ?_
      have hkz := (hcond_iff k hk).mp h
      funext i; have hi := hkz i; have hi0 := hk₀_z i; omega
    · intro h; exact absurd hk₀_mem h
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hlhs : (∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
        if (∑ i : Fin (d + 1),
            (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
        then (Nat.multinomial Finset.univ k : ℂ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      refine if_neg fun h => ?_
      have hi := (hcond_iff k hk).mp h i₀; omega
    have hrhs : (∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [invFactMat, Nat.not_le.mpr hi₀]
    rw [hlhs, hrhs, mul_zero]

private lemma sum_perm_perm_eq_factorial_mul_det_gen (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) :
    (∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin k, M (τ i) (σ i)) =
      (Nat.factorial k : ℂ) * M.det := by
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin k),
      (∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin k, M (τ i) (σ i)) = M.det := by
    intro τ
    rw [← Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulRight τ)),
      Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    change ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) =
      Equiv.Perm.sign π • ∏ i : Fin k, M (π i) i
    have hinv : (Equiv.Perm.sign π)⁻¹ = Equiv.Perm.sign π := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hsign : ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hinv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      linear_combination ((Equiv.Perm.sign π : ℤ) : ℂ) * hsq
    have hprod : (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin k, M (π i) i := by
      have h1 : (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin k, M i (π⁻¹ i) :=
        Equiv.prod_comp τ (fun x => M x (π⁻¹ x))
      rw [h1, ← Equiv.prod_comp π (fun x => M x (π⁻¹ x))]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hsign, hprod, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private noncomputable def fallingPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => fallingPoly j * (Polynomial.X - Polynomial.C (j : ℂ))

private lemma fallingPoly_monic (j : ℕ) : (fallingPoly j).Monic := by
  induction j with
  | zero => exact Polynomial.monic_one
  | succ j ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma fallingPoly_natDegree (j : ℕ) : (fallingPoly j).natDegree = j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, (fallingPoly_monic j).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

private lemma fallingPoly_eval (j : ℕ) (z : ℂ) :
    (fallingPoly j).eval z = ∏ r ∈ Finset.range j, (z - (r : ℂ)) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_range_succ]

private lemma factorial_mul_invFactMat_gen (d n : ℕ) (i j : Fin (d + 1)) :
    ((n + (i : ℕ)).factorial : ℂ) * invFactMat d n i j =
      (fallingPoly j).eval ((n + (i : ℕ) : ℕ) : ℂ) := by
  rw [fallingPoly_eval]
  by_cases hle : (j : ℕ) ≤ n + (i : ℕ)
  · simp only [invFactMat, if_pos hle]
    have hprod_fact : ∀ (m k : ℕ), k ≤ m →
        ((m - k).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) = (m.factorial : ℂ) := by
      intro m k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.prod_range_succ, ← mul_assoc]
        have hstep : ((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ)) = ((m - k).factorial : ℂ) := by
          have hm : m - k = (m - (k + 1)) + 1 := by omega
          rw [hm, Nat.factorial_succ]; push_cast
          have hsub : ((m - (k + 1) : ℕ) : ℂ) + 1 = (m : ℂ) - (k : ℂ) := by
            have : (m - (k + 1)) + 1 + k = m := by omega
            have hcast : (((m - (k + 1)) + 1 + k : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
            push_cast at hcast; linear_combination hcast
          rw [hsub]; ring
        calc
          ((m - (k + 1)).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) * ((m : ℂ) - (k : ℂ))
              = (((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ))) *
                  (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) := by ring
          _ = ((m - k).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) := by rw [hstep]
          _ = (m.factorial : ℂ) := ih (by omega)
    have hne : (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hpf := hprod_fact (n + (i : ℕ)) (j : ℕ) hle
    apply mul_left_cancel₀ hne
    rw [hpf, mul_comm ((n + (i : ℕ)).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [invFactMat, if_neg hle, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hle)) ?_
    simp

private lemma vandermonde_fin_prod (k : ℕ) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - (i : ℕ))) =
      ∏ j ∈ Finset.range k, j.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Finset.prod_range_succ, mul_comm _ (k.factorial)]
    congr 1
    · have h0 : (Finset.Ioi (0 : Fin (k + 1))) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        constructor
        · intro hj
          refine ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩
        · rintro ⟨m, rfl⟩; exact Fin.succ_pos m
      rw [h0, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      rw [Fin.prod_univ_eq_prod_range (fun m => m + 1) k]
      clear ih h0
      induction k with
      | zero => simp
      | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, mul_comm]
    · rw [← ih]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsucc : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          have hpos : j ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) hj)
          refine ⟨j.pred hpos, ?_, Fin.succ_pred j hpos⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
          exact hj
        · rintro ⟨m, hm, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hm
      rw [hsucc, Finset.prod_map]
      refine Finset.prod_congr rfl fun m _ => ?_
      simp

private lemma det_invFactMat_gen (d n : ℕ) :
    (∏ i ∈ Finset.range (d + 1), ((n + i).factorial : ℂ)) * (invFactMat d n).det =
      ∏ j ∈ Finset.range (d + 1), (j.factorial : ℂ) := by
  let diag : Fin (d + 1) → ℂ := fun i => ((n + (i : ℕ)).factorial : ℂ)
  let x : Fin (d + 1) → ℂ := fun i => ((n + (i : ℕ) : ℕ) : ℂ)
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun k j => (fallingPoly j).coeff k
  have hprod_mat : Matrix.diagonal diag * invFactMat d n = Matrix.vandermonde x * U := by
    ext i j
    rw [Matrix.diagonal_mul, factorial_mul_invFactMat_gen d n i j, Matrix.mul_apply]
    simp_rw [Matrix.vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by rw [fallingPoly_natDegree]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (fallingPoly j).coeff k) (d + 1)]
    refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := fun k j hkj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hkj)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp [U]
    have hcoeff : (fallingPoly j).coeff j = (fallingPoly j).leadingCoeff := by
      rw [Polynomial.leadingCoeff, fallingPoly_natDegree]
    rw [hcoeff]
    exact (fallingPoly_monic j).leadingCoeff
  have hdet_eq : (∏ i : Fin (d + 1), diag i) * (invFactMat d n).det = (Matrix.vandermonde x).det := by
    have h1 := congr_arg Matrix.det hprod_mat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU_det, mul_one] at h1
    exact h1
  have hd_eq : (∏ i : Fin (d + 1), diag i) = ∏ i ∈ Finset.range (d + 1), ((n + i).factorial : ℂ) :=
    Fin.prod_univ_eq_prod_range (fun i => ((n + i).factorial : ℂ)) (d + 1)
  have hvand : (Matrix.vandermonde x).det = ∏ j ∈ Finset.range (d + 1), (j.factorial : ℂ) := by
    rw [Matrix.det_vandermonde]
    have hcast : (∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i)) =
        ((∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, ((j : ℕ) - (i : ℕ)) : ℕ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      rw [Nat.cast_sub (le_of_lt hlt)]; dsimp [x]; push_cast; ring
    rw [hcast, vandermonde_fin_prod (d + 1)]
    push_cast; rfl
  rw [← hd_eq, hdet_eq, hvand]

private lemma coeff_zero_four_sums_gen {d : ℕ} {α β γ : Type*}
    (sa : Finset α) (sb : Finset β) (sc : Finset γ)
    (ca : α → ℂ) (cb : β → ℂ) (cc : γ → ℂ)
    (ga : α → Fin d → ℤ) (gb : β → Fin d → ℤ) (gc : γ → Fin d → ℤ) (gd : Fin d → ℤ) :
    (((∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
     ((∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ))).coeff 0 =
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc,
      ca a * cb b * cc c * (AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ)).coeff 0 := by
  have hsingle : ∀ a b c,
      ((ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
        (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
      ((cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ)) =
      (ca a * cb b * cc c) • AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ) := by
    intro a b c
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ring
  have hab : (∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) =
      ∑ a ∈ sa, ∑ b ∈ sb,
        (ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
          (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hcd : (∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ) =
      ∑ c ∈ sc, (cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ) := Finset.sum_mul _ _ _
  rw [hab, hcd, Finset.sum_mul, coeff_zero_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, coeff_zero_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, coeff_zero_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hsingle a b c, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem hook_coeff_generic (d n : ℕ) (hn : 0 < n) :
    let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
    let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
    let D (v : Fin (d + 1) → Alg d) : Alg d := ∏ i, ∏ j, if i < j then v i - v j else 1
    let W : Alg d := D U * D V
    let S : Alg d := ∑ i, U i
    let T : Alg d := ∏ i, V i
    let B : Alg d := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
    ((((d + 1) * n).factorial : ℝ) * (∏ j ∈ Finset.range (d + 1), (j.factorial : ℝ)) /
      ∏ j ∈ Finset.range (d + 1), ((n + j).factorial : ℝ)) =
      ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * ((W * (B * B ^ (n - 1))).coeff 0).re /
        ((Nat.factorial (d + 1) : ℝ)) := by
  intro U V D W S T B
  have hU_eq : U = fun i => AddMonoidAlgebra.single (eVec d i) 1 := by
    funext i; refine Fin.cases ?_ (fun _ => rfl) i
    simp [U, eVec, AddMonoidAlgebra.one_def]
  have hV_eq : V = fun i => AddMonoidAlgebra.single (-eVec d i) 1 := by
    funext i; refine Fin.cases ?_ ?_ i
    · simp [V, eVec, AddMonoidAlgebra.one_def]
    · intro j; simp [V, eVec, Pi.single_neg]
  have hBpow : B * B ^ (n - 1) = ((((d + 1 : ℕ) : ℂ)⁻¹) ^ ((d + 1) * n)) • (S ^ ((d + 1) * n) * T ^ n) := by
    have h1 : B * B ^ (n - 1) = B ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [h1]; dsimp [B]
    rw [mul_pow, smul_pow, smul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc]
  have hW_eq : W = (Matrix.vandermonde U).det * (Matrix.vandermonde V).det :=
    prod_lt_mul_prod_lt_eq_det_mul_det U V
  have hTn : T ^ n = AddMonoidAlgebra.single (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i) 1 := by
    dsimp [T]; rw [hV_eq, prod_single_one, single_one_pow]; congr 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [smul_neg, neg_smul]
  have hd_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hcoeff_c : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n)) * (W * (B * B ^ (n - 1))).coeff 0 =
      (Nat.factorial (d + 1) : ℂ) * (((d + 1) * n).factorial : ℂ) * (invFactMat d n).det := by
    rw [hBpow, mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have hcancel : ((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n) *
        (((d + 1 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * n) * (W * (S ^ ((d + 1) * n) * T ^ n)).coeff 0) =
        (W * (S ^ ((d + 1) * n) * T ^ n)).coeff 0 := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd_ne, one_pow, one_mul]
    rw [hcancel, hW_eq, hU_eq, hV_eq]
    have hS : S ^ ((d + 1) * n) = ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
        (Nat.multinomial Finset.univ k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
      dsimp [S]; rw [hU_eq]; exact multinomial_sum_single_gen d ((d + 1) * n)
    have hexp : ∀ (σ τ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1) → ℕ),
        (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
          (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
          ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
            (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i)) =
          ∑ i : Fin (d + 1),
            (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i := by
      intro σ τ k
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_neg, sub_eq_add_neg, add_smul, neg_smul]; abel
    rw [det_vandermonde_single_gen, det_vandermonde_single_gen, hS, hTn, coeff_zero_four_sums_gen]
    have hterm : ∀ (σ τ : Equiv.Perm (Fin (d + 1))),
        (∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (Nat.multinomial Finset.univ k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
                  (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
                  ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
                    (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i))) 1).coeff 0) =
        (((d + 1) * n).factorial : ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) := by
      intro σ τ
      have hpull : (∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (Nat.multinomial Finset.univ k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
                  (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
                  ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
                    (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i))) 1).coeff 0) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
              if (∑ i : Fin (d + 1),
                  (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
              then (Nat.multinomial Finset.univ k : ℂ)
              else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hexp σ τ k, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> ring
      rw [hpull, inner_piAntidiag_sum_gen]; ring
    trans (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin (d + 1)),
      (((d + 1) * n).factorial : ℂ) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)))
    · exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hterm σ τ
    · simp_rw [← Finset.mul_sum]
      rw [sum_perm_perm_eq_factorial_mul_det_gen]; ring
  have hdenom_ne_c : (∏ j ∈ Finset.range (d + 1), ((n + j).factorial : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact_mod_cast Nat.factorial_ne_zero (n + j)
  have hdet_div : (invFactMat d n).det =
      (∏ j ∈ Finset.range (d + 1), (j.factorial : ℂ)) /
        ∏ j ∈ Finset.range (d + 1), ((n + j).factorial : ℂ) := by
    rw [eq_div_iff hdenom_ne_c, mul_comm]; exact det_invFactMat_gen d n
  rw [hdet_div] at hcoeff_c
  have hreal_rhs : (Nat.factorial (d + 1) : ℂ) * (((d + 1) * n).factorial : ℂ) *
      ((∏ j ∈ Finset.range (d + 1), (j.factorial : ℂ)) /
        ∏ j ∈ Finset.range (d + 1), ((n + j).factorial : ℂ)) =
      (((Nat.factorial (d + 1) : ℝ) * (((d + 1) * n).factorial : ℝ) *
        ((∏ j ∈ Finset.range (d + 1), (j.factorial : ℝ)) /
          ∏ j ∈ Finset.range (d + 1), ((n + j).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_rhs] at hcoeff_c
  have hre := congr_arg Complex.re hcoeff_c
  rw [Complex.ofReal_re] at hre
  have hlhs_re : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n) * (W * (B * B ^ (n - 1))).coeff 0).re =
      ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * ((W * (B * B ^ (n - 1))).coeff 0).re := by
    have hk : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n)) = ((((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hk, Complex.re_ofReal_mul]
  rw [hlhs_re] at hre
  have hkf_ne : (Nat.factorial (d + 1) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hkf_ne, mul_comm, hre]; ring

/-! ### Part 3: Hockey-Stick Determinant Identity for Sorted Multi-Step Lattice Paths -/

private abbrev LAlg (d : ℕ) := AddMonoidAlgebra ℤ (Fin (d + 1) → ℤ)

private noncomputable def LX (d : ℕ) (i : Fin (d + 1)) : LAlg d :=
  AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1

private noncomputable def LY (d : ℕ) (i : Fin (d + 1)) : LAlg d :=
  AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1

private lemma LX_mul_LY (d : ℕ) (i : Fin (d + 1)) : LX d i * LY d i = 1 := by
  unfold LX LY
  rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, add_neg_cancel,
    Pi.single_zero, AddMonoidAlgebra.one_def]

private noncomputable def LS (d : ℕ) : LAlg d := ∑ i : Fin (d + 1), LX d i

private noncomputable def LΔX (d : ℕ) : LAlg d := (Matrix.vandermonde (LX d)).det

private noncomputable def LΔY (d : ℕ) : LAlg d := (Matrix.vandermonde (LY d)).det

private noncomputable def gPoly {A : Type*} [CommRing A] (y : A) : ℕ → A
  | 0 => 1
  | p + 1 => y * (1 + y) ^ p

private lemma sum_gPoly {A : Type*} [CommRing A] (y : A) (p : ℕ) (hp : 1 ≤ p) :
    ∑ q ∈ Finset.range p, gPoly y q = (1 + y) ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [gPoly]
    | succ m =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel, gPoly, pow_succ]
      ring

private noncomputable def Hmat (d : ℕ) (p : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
  fun i j => LY d i ^ (j : ℕ) * gPoly (LY d i) (p j)

private noncomputable def Hdet (d : ℕ) (p : Fin (d + 1) → ℕ) : LAlg d := (Hmat d p).det

private lemma Hdet_zero (d : ℕ) : Hdet d (fun _ => 0) = LΔY d := by
  unfold Hdet LΔY Hmat
  congr 1; ext i j; simp [gPoly, Matrix.vandermonde_apply]

private lemma Hdet_const (d n : ℕ) :
    Hdet d (fun _ => n) = (∏ i : Fin (d + 1), gPoly (LY d i) n) * LΔY d := by
  unfold Hdet LΔY
  have hm : Hmat d (fun _ => n) =
      Matrix.diagonal (fun i : Fin (d + 1) => gPoly (LY d i) n) * Matrix.vandermonde (LY d) := by
    ext i j
    rw [Matrix.diagonal_mul, Hmat, Matrix.vandermonde_apply, mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]

private noncomputable def HmatCol (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1))
    (col : Fin (d + 1) → LAlg d) : Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
  fun i l => if l = j then col i else Hmat d p i l

private lemma sum_Hdet_update (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) (r : ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ Finset.range r, Hdet d (Function.update p j q)) =
      (HmatCol d p j (fun i => LX d i * LY d i ^ (j : ℕ) * gPoly (LY d i) r)).det := by
  classical
  unfold Hdet
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  have hfac : ∀ q : ℕ,
      (∏ l : Fin (d + 1), Hmat d (Function.update p j q) (σ l) l) =
        Hmat d (Function.update p j q) (σ j) j *
          ∏ l ∈ Finset.univ.erase j, Hmat d p (σ l) l := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hne : l ≠ j := (Finset.mem_erase.mp hl).1
    simp [Hmat, Function.update_of_ne hne]
  simp_rw [hfac, ← Finset.sum_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp only [HmatCol, Hmat, Function.update_self]
    rw [← Finset.mul_sum, sum_gPoly (LY d (σ j)) r hr]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [gPoly]
    have hxy := LX_mul_LY d (σ j)
    calc
      LY d (σ j) ^ (j : ℕ) * (1 + LY d (σ j)) ^ r'
        = (LX d (σ j) * LY d (σ j)) * (LY d (σ j) ^ (j : ℕ) * (1 + LY d (σ j)) ^ r') := by
            rw [hxy, one_mul]
      _ = LX d (σ j) * LY d (σ j) ^ (j : ℕ) * (LY d (σ j) * (1 + LY d (σ j)) ^ r') := by ring
  · refine Finset.prod_congr rfl fun l hl => ?_
    simp only [HmatCol, if_neg (Finset.mem_erase.mp hl).1]

private lemma sum_Hdet_update_prev_zero (d : ℕ) (p : Fin (d + 1) → ℕ)
    (j : Fin (d + 1)) (hj : 0 < (j : ℕ)) :
    let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
    (∑ q ∈ Finset.range (p j'), Hdet d (Function.update p j q)) = 0 := by
  intro j'
  by_cases hp : p j' = 0
  · simp [hp]
  · rw [sum_Hdet_update d p j (p j') (by omega)]
    have hne : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
    refine Matrix.det_zero_of_column_eq hne fun i => ?_
    simp only [HmatCol, if_neg hne, Hmat]
    have hj_eq : (j : ℕ) = (j' : ℕ) + 1 := by dsimp [j']; omega
    rw [hj_eq, pow_succ]
    have hxy := LX_mul_LY d i
    calc
      LY d i ^ (j' : ℕ) * gPoly (LY d i) (p j')
        = (LX d i * LY d i) * (LY d i ^ (j' : ℕ) * gPoly (LY d i) (p j')) := by rw [hxy, one_mul]
      _ = LX d i * (LY d i ^ (j' : ℕ) * LY d i) * gPoly (LY d i) (p j') := by ring

private def loVal (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  if h : 0 < (j : ℕ) then p ⟨(j : ℕ) - 1, by omega⟩ else 0

private lemma loVal_le (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) (j : Fin (d + 1)) :
    loVal d p j ≤ p j := by
  unfold loVal
  split_ifs with h
  · exact hp (show (⟨(j : ℕ) - 1, by omega⟩ : Fin (d + 1)) ≤ j from by change (j : ℕ) - 1 ≤ (j : ℕ); omega)
  · exact Nat.zero_le _

private lemma sum_Hdet_preds (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) :
    (∑ j : Fin (d + 1), ∑ q ∈ Finset.Ico (loVal d p j) (p j), Hdet d (Function.update p j q)) =
      LS d * Hdet d p -
        if p 0 = 0 then (HmatCol d p 0 (LX d)).det else 0 := by
  classical
  let Mcol (j : Fin (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
    fun i l => if l = j then LX d i * Hmat d p i j else Hmat d p i l
  have hsum_all : (∑ j : Fin (d + 1), (Mcol j).det) = LS d * Hdet d p := by
    unfold Hdet
    simp_rw [Matrix.det_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum, mul_smul_comm]
    congr 1
    have hterm : ∀ j : Fin (d + 1),
        (∏ l : Fin (d + 1), Mcol j (σ l) l) =
          LX d (σ j) * ∏ l : Fin (d + 1), Hmat d p (σ l) l := by
      intro j
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun l => Hmat d p (σ l) l) (Finset.mem_univ j)]
      simp only [Mcol, if_pos rfl, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun l hl => by rw [if_neg (Finset.mem_erase.mp hl).1]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    unfold LS
    exact Equiv.sum_comp σ (fun i => LX d i)
  have hterm_j : ∀ j : Fin (d + 1),
      (∑ q ∈ Finset.Ico (loVal d p j) (p j), Hdet d (Function.update p j q)) =
        if j = 0 ∧ p 0 = 0 then 0 else (Mcol j).det := by
    intro j
    have hsplit : (∑ q ∈ Finset.range (loVal d p j), Hdet d (Function.update p j q)) +
        (∑ q ∈ Finset.Ico (loVal d p j) (p j), Hdet d (Function.update p j q)) =
        ∑ q ∈ Finset.range (p j), Hdet d (Function.update p j q) :=
      Finset.sum_range_add_sum_Ico _ (loVal_le d hp j)
    have hlo_zero : (∑ q ∈ Finset.range (loVal d p j), Hdet d (Function.update p j q)) = 0 := by
      unfold loVal
      split_ifs with hj
      · exact sum_Hdet_update_prev_zero d p j hj
      · simp
    rw [hlo_zero, zero_add] at hsplit
    rw [hsplit]
    by_cases hpj : p j = 0
    · simp only [hpj, Finset.range_zero, Finset.sum_empty]
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos ⟨rfl, hpj⟩]
      · rw [if_neg (fun h => hj0 h.1)]
        symm
        have hjpos : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.mpr hj0
        let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hne : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
        have hpj' : p j' = 0 := Nat.eq_zero_of_le_zero (hpj ▸ loVal_le d hp j |> fun h => by
          simpa [loVal, hjpos, j'] using h)
        refine Matrix.det_zero_of_column_eq hne fun i => ?_
        dsimp only [Mcol]
        rw [if_neg hne, if_pos rfl, Hmat, Hmat, hpj, hpj', gPoly, mul_one, mul_one]
        have hj_eq : (j : ℕ) = (j' : ℕ) + 1 := by dsimp [j']; omega
        rw [hj_eq, pow_succ]
        have hxy := LX_mul_LY d i
        calc
          LY d i ^ (j' : ℕ) = LY d i ^ (j' : ℕ) * (LX d i * LY d i) := by rw [hxy, mul_one]
          _ = LX d i * (LY d i ^ (j' : ℕ) * LY d i) := by ring
    · have hnot : ¬ (j = 0 ∧ p 0 = 0) := by rintro ⟨rfl, h0⟩; exact hpj h0
      rw [if_neg hnot, sum_Hdet_update d p j (p j) (by omega)]
      congr 1; ext i l; dsimp only [Mcol, HmatCol]
      split_ifs <;> simp [Hmat, mul_assoc]
  simp_rw [hterm_j]
  by_cases hp0 : p 0 = 0
  · rw [if_pos hp0, ← hsum_all]
    have hsplit_sum : (∑ j : Fin (d + 1), (Mcol j).det) =
        (Mcol 0).det + ∑ j ∈ Finset.univ.erase 0, (Mcol j).det :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hlhs_sum : (∑ j : Fin (d + 1), if j = 0 ∧ p 0 = 0 then 0 else (Mcol j).det) =
        ∑ j ∈ Finset.univ.erase 0, (Mcol j).det := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), if_pos ⟨rfl, hp0⟩, zero_add]
      refine Finset.sum_congr rfl fun j hj => by rw [if_neg (fun h => (Finset.mem_erase.mp hj).1 h.1)]
    have hM0 : Mcol 0 = HmatCol d p 0 (LX d) := by
      ext i l; dsimp only [Mcol, HmatCol]
      split_ifs
      · simp [Hmat, hp0, gPoly]
      · rfl
    rw [hsplit_sum, hlhs_sum, hM0]; abel
  · rw [if_neg hp0, sub_zero, ← hsum_all]
    refine Finset.sum_congr rfl fun j _ => by rw [if_neg (fun h => hp0 h.2)]

private lemma mem_support_mul_add {R G : Type*} [CommRing R] [AddCommGroup G]
    {a b : AddMonoidAlgebra R G} {g : G} (hg : g ∈ (a * b).coeff.support) :
    ∃ x ∈ a.coeff.support, ∃ y ∈ b.coeff.support, x + y = g := by
  classical
  by_contra h
  push Not at h
  have hzero : (a * b).coeff g = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    rw [Finsupp.mem_support_iff] at hx hy
    have hne : x + y ≠ g := h x (Finsupp.mem_support_iff.mpr hx) y (Finsupp.mem_support_iff.mpr hy)
    dsimp only
    rw [if_neg hne]
  exact (Finsupp.mem_support_iff.mp hg) hzero

private lemma mem_support_sum {R G ι : Type*} [CommRing R] [AddCommGroup G]
    {s : Finset ι} {f : ι → AddMonoidAlgebra R G} {g : G}
    (hg : g ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, g ∈ (f i).coeff.support := by
  classical
  by_contra h
  push Not at h
  have hz : (∑ i ∈ s, f i).coeff g = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Finsupp.notMem_support_iff.mp (h i hi)
  exact (Finsupp.mem_support_iff.mp hg) hz

private lemma mem_support_single {R G : Type*} [CommRing R] [AddCommGroup G]
    {x g : G} {c : R} (hg : g ∈ (AddMonoidAlgebra.single x c).coeff.support) : g = x := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  by_contra hne
  exact hg (if_neg (Ne.symm hne))

private lemma mem_support_LΔX (d : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LΔX d).coeff.support) :
    (∀ i, 0 ≤ g i ∧ g i ≤ (d : ℤ)) ∧ ∑ i : Fin (d + 1), g i = ∑ i : Fin (d + 1), (i : ℤ) := by
  unfold LΔX at hg
  rw [Matrix.det_apply] at hg
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hg
  have hprod : (∏ j : Fin (d + 1), Matrix.vandermonde (LX d) (σ j) j) =
      AddMonoidAlgebra.single (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (1 : ℤ)) (1 : ℤ) := by
    simp_rw [Matrix.vandermonde_apply, LX, single_one_pow]
    exact prod_single_one Finset.univ _
  rw [hprod, Units.smul_def] at hσ
  have hσ' : g ∈ (AddMonoidAlgebra.single
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (1 : ℤ)) (1 : ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  have hgeq := mem_support_single hσ'
  subst hgeq
  have heval : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • (Pi.single (σ j) (1 : ℤ) : Fin (d + 1) → ℤ)) i = ((σ⁻¹ i : ℕ) : ℤ) := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (σ⁻¹ i)]
    · simp [Pi.single_eq_same]
    · intro j _ hj
      have hne : σ j ≠ i := fun h => hj (by simp [← h])
      simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro i; rw [heval i]; constructor <;> omega
  · simp_rw [heval]
    exact Equiv.sum_comp σ⁻¹ (fun x : Fin (d + 1) => (x : ℤ))

private lemma mem_support_LΔY (d : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LΔY d).coeff.support) :
    ∑ i : Fin (d + 1), g i = -∑ i : Fin (d + 1), (i : ℤ) := by
  unfold LΔY at hg
  rw [Matrix.det_apply] at hg
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hg
  have hprod : (∏ j : Fin (d + 1), Matrix.vandermonde (LY d) (σ j) j) =
      AddMonoidAlgebra.single (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (-1 : ℤ)) (1 : ℤ) := by
    simp_rw [Matrix.vandermonde_apply, LY, single_one_pow]
    exact prod_single_one Finset.univ _
  rw [hprod, Units.smul_def] at hσ
  have hσ' : g ∈ (AddMonoidAlgebra.single
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (-1 : ℤ)) (1 : ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  have hgeq := mem_support_single hσ'
  subst hgeq
  have heval : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • (Pi.single (σ j) (-1 : ℤ) : Fin (d + 1) → ℤ)) i = -((σ⁻¹ i : ℕ) : ℤ) := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (σ⁻¹ i)]
    · simp [Pi.single_eq_same]
    · intro j _ hj
      have hne : σ j ≠ i := fun h => hj (by simp [← h])
      simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [heval, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp σ⁻¹ (fun x : Fin (d + 1) => (x : ℤ))

private lemma mem_support_LS_pow (d m : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LS d ^ m).coeff.support) :
    (∀ i, 0 ≤ g i) ∧ ∑ i : Fin (d + 1), g i = (m : ℤ) := by
  induction m generalizing g with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0; simp
  | succ m ih =>
    rw [pow_succ] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    obtain ⟨hx_nn, hx_sum⟩ := ih hx
    obtain ⟨j, _, hj⟩ := mem_support_sum hy
    have hy_eq := mem_support_single hj; subst hy_eq
    constructor
    · intro i
      simp only [Pi.add_apply]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]; linarith [hx_nn i]
      · simp [Pi.single_eq_of_ne hij]; exact hx_nn i
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hx_sum]
      have h1 : ∑ i : Fin (d + 1), (Pi.single j (1 : ℤ) : Fin (d + 1) → ℤ) i = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1]; push_cast; ring

private lemma mem_support_gPoly_LY (d : ℕ) (i : Fin (d + 1)) (q : ℕ)
    {g : Fin (d + 1) → ℤ} (hg : g ∈ (gPoly (LY d i) q).coeff.support) :
    (∀ l, l ≠ i → g l = 0) ∧ (1 ≤ q → g i ≤ -1) := by
  cases q with
  | zero =>
    simp only [gPoly, AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0; simp
  | succ r =>
    have hpow : ∀ k : ℕ, ∀ h ∈ ((1 + LY d i) ^ k).coeff.support,
        (∀ l, l ≠ i → h l = 0) ∧ h i ≤ 0 := by
      intro k
      induction k with
      | zero =>
        intro h hh; rw [pow_zero, AddMonoidAlgebra.one_def] at hh
        have h0 := mem_support_single hh; subst h0; simp
      | succ k ih =>
        intro h hh
        rw [pow_succ] at hh
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hh
        obtain ⟨hx_o, hx_i⟩ := ih x hx
        have hy_cases : y = 0 ∨ y = Pi.single i (-1 : ℤ) := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hy
          by_cases h1 : (1 : LAlg d).coeff y ≠ 0
          · left; exact mem_support_single (Finsupp.mem_support_iff.mpr (by rwa [AddMonoidAlgebra.one_def] at h1))
          · right
            push Not at h1
            rw [h1, zero_add] at hy
            exact mem_support_single (Finsupp.mem_support_iff.mpr hy)
        rcases hy_cases with rfl | rfl
        · simpa using ⟨hx_o, hx_i⟩
        · constructor
          · intro l hl; simp [Pi.single_eq_of_ne hl, hx_o l hl]
          · simp [Pi.single_eq_same]; omega
    simp only [gPoly] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    have hx_eq := mem_support_single hx; subst hx_eq
    obtain ⟨hy_o, hy_i⟩ := hpow r y hy
    constructor
    · intro l hl; simp [Pi.single_eq_of_ne hl, hy_o l hl]
    · intro _; simp [Pi.single_eq_same]; omega

private lemma mem_support_Hmat_entry (d : ℕ) (p : Fin (d + 1) → ℕ) (i j : Fin (d + 1))
    {g : Fin (d + 1) → ℤ} (hg : g ∈ (Hmat d p i j).coeff.support) :
    (∀ l, l ≠ i → g l = 0) ∧ (1 ≤ p j → g i ≤ -((j : ℕ) : ℤ) - 1) := by
  unfold Hmat at hg
  rw [LY, single_one_pow] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
  have hx_eq := mem_support_single hx; subst hx_eq
  obtain ⟨hy_o, hy_i⟩ := mem_support_gPoly_LY d i (p j) hy
  constructor
  · intro l hl; simp [Pi.single_eq_of_ne hl, hy_o l hl]
  · intro hpj
    have := hy_i hpj
    simp [Pi.single_eq_same]
    omega

private lemma mem_support_finset_prod {R G ι : Type*} [CommRing R] [AddCommGroup G]
    {s : Finset ι} {f : ι → AddMonoidAlgebra R G} {g : G}
    (hg : g ∈ (∏ i ∈ s, f i).coeff.support) :
    ∃ h : ι → G, (∀ i ∈ s, h i ∈ (f i).coeff.support) ∧ ∑ i ∈ s, h i = g := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    obtain ⟨h, hh_mem, hh_sum⟩ := ih hy
    refine ⟨Function.update h a x, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa using hx
      · have hne : i ≠ a := fun heq => ha (heq ▸ hit)
        simpa [Function.update_of_ne hne] using hh_mem i hit
    · rw [Finset.sum_insert ha, Function.update_self]
      have hrest : ∑ i ∈ t, Function.update h a x i = ∑ i ∈ t, h i :=
        Finset.sum_congr rfl fun i hit =>
          Function.update_of_ne (fun (heq : i = a) => ha (heq ▸ hit)) _ _
      rw [hrest, hh_sum]

private lemma coeff_zero_col0_vanish (d m : ℕ) (p : Fin (d + 1) → ℕ) :
    (LΔX d * LS d ^ m * (HmatCol d p 0 (LX d)).det).coeff 0 = 0 := by
  classical
  by_contra hne
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * LS d ^ m * (HmatCol d p 0 (LX d)).det).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  have hu1_nn := (mem_support_LΔX d hu1).1
  have hu2_nn := (mem_support_LS_pow d m hu2).1
  rw [Matrix.det_apply] at hv
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hv
  rw [Units.smul_def] at hσ
  have hσ' : v ∈ (∏ l : Fin (d + 1), HmatCol d p 0 (LX d) (σ l) l).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod hσ'
  have hv_eval : v (σ 0) = 1 := by
    rw [← hh_sum, Finset.sum_apply, Finset.sum_eq_single (0 : Fin (d + 1))]
    · have h0m := hh_mem 0 (Finset.mem_univ 0)
      simp only [HmatCol] at h0m
      have heq := mem_support_single h0m
      rw [heq]; simp [Pi.single_eq_same]
    · intro l _ hl
      have hlm := hh_mem l (Finset.mem_univ l)
      simp only [HmatCol, if_neg hl] at hlm
      exact (mem_support_Hmat_entry d p (σ l) l hlm).1 (σ 0) (fun heq => hl (σ.injective heq).symm)
    · intro hnot; exact absurd (Finset.mem_univ 0) hnot
  have hsum0 := congr_fun huv (σ 0)
  simp only [Pi.add_apply, Pi.zero_apply, hv_eval] at hsum0
  have h1 := (hu1_nn (σ 0)).1
  have h2 := hu2_nn (σ 0)
  omega

private lemma coeff_zero_base_zero (d : ℕ) :
    (LΔX d * LΔY d).coeff 0 = ((d + 1).factorial : ℤ) := by
  have hdet : ∀ (f : Fin (d + 1) → (Fin (d + 1) → ℤ)),
      (Matrix.vandermonde (fun i => AddMonoidAlgebra.single (f i) (1 : ℤ))).det =
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          (Equiv.Perm.sign σ : ℤ) •
            AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) (1 : ℤ) := by
    intro f
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (d + 1))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : (∏ i : Fin (d + 1), Matrix.vandermonde
        (fun k => AddMonoidAlgebra.single (f k) (1 : ℤ)) (σ⁻¹ i) i) =
        AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
      simp_rw [Matrix.vandermonde_apply, single_one_pow]
      rw [prod_single_one]; congr 1
      rw [← Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ) • f (σ⁻¹ i))]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hinv : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    change Equiv.Perm.sign σ⁻¹ •
        (∏ i : Fin (d + 1), Matrix.vandermonde (fun k => AddMonoidAlgebra.single (f k) (1 : ℤ)) (σ⁻¹ i) i) = _
    rw [hprod, map_inv, hinv, Units.smul_def]
  unfold LΔX LΔY LX LY
  rw [hdet, hdet, Finset.sum_mul, coeff_zero_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin (d + 1)),
      (((Equiv.Perm.sign σ : ℤ) • AddMonoidAlgebra.single (∑ i, ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) (1 : ℤ)) *
        ∑ τ : Equiv.Perm (Fin (d + 1)),
          (Equiv.Perm.sign τ : ℤ) • AddMonoidAlgebra.single (∑ i, ((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ)).coeff 0 = 1 := by
    intro σ
    rw [Finset.mul_sum, coeff_zero_sum, Finset.sum_eq_single σ]
    · rw [smul_mul_assoc, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
      have h0 : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) +
          (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) = 0 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [h0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · intro τ _ hne
      rw [smul_mul_assoc, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, zsmul_eq_mul, zsmul_eq_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      have hvec_ne : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) +
          (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) ≠ 0 := by
        intro hz
        apply hne
        ext j
        have hj := congr_fun hz j
        simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hj
        have hs1 : (∑ i : Fin (d + 1), (((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) j) =
            ((σ j : ℕ) : ℤ) := by
          rw [Finset.sum_eq_single j]
          · simp [Pi.single_eq_same]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hs2 : (∑ i : Fin (d + 1), (((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j) =
            -((τ j : ℕ) : ℤ) := by
          rw [Finset.sum_eq_single j]
          · simp [Pi.single_eq_same]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hs1, hs2] at hj
        omega
      rw [if_neg hvec_ne, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma coeff_zero_base_ne_zero (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) (hne : p ≠ 0) :
    (LΔX d * Hdet d p).coeff 0 = 0 := by
  classical
  have hlast : 1 ≤ p (Fin.last d) := by
    by_contra hlt
    push Not at hlt
    have hz : p (Fin.last d) = 0 := by omega
    apply hne; ext i
    exact Nat.eq_zero_of_le_zero (hz ▸ hp (Fin.le_last i))
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * Hdet d p).coeff.support := Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  have hu_le := (mem_support_LΔX d hu).1
  unfold Hdet at hv
  rw [Matrix.det_apply] at hv
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hv
  rw [Units.smul_def] at hσ
  have hσ' : v ∈ (∏ l : Fin (d + 1), Hmat d p (σ l) l).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod hσ'
  have hv_le : v (σ (Fin.last d)) ≤ -((d : ℤ) + 1) := by
    rw [← hh_sum, Finset.sum_apply, Finset.sum_eq_single (Fin.last d)]
    · have hm := (mem_support_Hmat_entry d p (σ (Fin.last d)) (Fin.last d)
        (hh_mem (Fin.last d) (Finset.mem_univ _))).2 hlast
      simp only [Fin.val_last] at hm; omega
    · intro l _ hl
      exact (mem_support_Hmat_entry d p (σ l) l (hh_mem l (Finset.mem_univ l))).1
        (σ (Fin.last d)) (fun heq => hl (σ.injective heq).symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsum0 := congr_fun huv (σ (Fin.last d))
  simp only [Pi.add_apply, Pi.zero_apply] at hsum0
  have hu_bd := (hu_le (σ (Fin.last d))).2
  omega

private lemma coeff_zero_p0_succ (d m : ℕ) :
    (LΔX d * LS d ^ (m + 1) * Hdet d (fun _ => 0)).coeff 0 = 0 := by
  rw [Hdet_zero]
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * LS d ^ (m + 1) * LΔY d).coeff.support :=
    Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  have h1 := (mem_support_LΔX d hu1).2
  have h2 := (mem_support_LS_pow d (m + 1) hu2).2
  have h3 := mem_support_LΔY d hv
  have htot : ∑ i : Fin (d + 1), (u1 + u2 + v) i = 0 := by rw [huv]; simp
  simp only [Pi.add_apply, Finset.sum_add_distrib] at htot
  omega

private lemma coeff_zero_LΔX_LΔY_deg_mismatch (d m : ℕ) (r : Fin (d + 1) → ℕ)
    (hne : m ≠ ∑ i : Fin (d + 1), r i) :
    (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ r i) * LΔY d)).coeff 0 = 0 := by
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈
      (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ r i) * LΔY d)).coeff.support :=
    Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  obtain ⟨v1, hv1, v2, hv2, rfl⟩ := mem_support_mul_add hv
  have hprod : (∏ i : Fin (d + 1), LY d i ^ r i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ) := by
    simp_rw [LY, single_one_pow]; exact prod_single_one Finset.univ _
  rw [hprod] at hv1
  have hv1_eq := mem_support_single hv1; subst hv1_eq
  have hv1_sum : ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) j =
      -((∑ i : Fin (d + 1), r i : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 := (mem_support_LΔX d hu1).2
  have h2 := (mem_support_LS_pow d m hu2).2
  have h3 := mem_support_LΔY d hv2
  have htot : ∑ i : Fin (d + 1),
      (u1 + u2 + ((∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) + v2)) i = 0 := by
    rw [huv]; simp
  simp only [Pi.add_apply, Finset.sum_add_distrib] at htot
  rw [h1, h2, hv1_sum, h3] at htot
  exact hne (by omega)

private lemma sum_m_Hdet_const (d n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.range ((d + 1) * n + 1), (LΔX d * LS d ^ m * Hdet d (fun _ => n)).coeff 0) =
      (LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
        (∏ i : Fin (d + 1), LY d i) ^ n)).coeff 0 := by
  classical
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hprod_expand : ∀ z : LAlg d,
      (∏ i : Fin (d + 1), (z * LY d i) * (1 + z * LY d i) ^ n') =
        ∑ c ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (n' + 1)),
          (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
            (z ^ (∑ i : Fin (d + 1), (c i + 1)) * ∏ i : Fin (d + 1), LY d i ^ (c i + 1)) := by
    intro z
    have hfac : ∀ i : Fin (d + 1),
        (z * LY d i) * (1 + z * LY d i) ^ n' =
          ∑ k ∈ Finset.range (n' + 1),
            ((n'.choose k : ℤ) • (z ^ (k + 1) * LY d i ^ (k + 1))) := by
      intro i
      rw [add_comm 1 _, add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, zsmul_eq_mul, Int.cast_natCast, pow_succ, pow_succ]
      ring
    simp_rw [hfac]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Int.cast_prod]
  have hlhs_exp : Hdet d (fun _ => n' + 1) =
      (∑ c ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (n' + 1)),
        (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          (∏ i : Fin (d + 1), LY d i ^ (c i + 1))) * LΔY d := by
    rw [Hdet_const]
    congr 1
    have h1 := hprod_expand 1
    simpa [gPoly] using h1
  have hrhs_eq : LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ n') *
      (∏ i : Fin (d + 1), LY d i) ^ (n' + 1)) =
      LΔX d * LΔY d * (∏ i : Fin (d + 1), (LS d * LY d i) * (1 + LS d * LY d i) ^ n') := by
    congr 1
    have hpow : (∏ i : Fin (d + 1), LY d i) ^ (n' + 1) =
        (∏ i : Fin (d + 1), LY d i) * (∏ i : Fin (d + 1), LY d i ^ n') := by
      rw [pow_succ', Finset.prod_pow]
    have hS : LS d ^ (d + 1) = ∏ _i : Fin (d + 1), LS d := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, hS]
    have h1 : (∏ _i : Fin (d + 1), LS d) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ n') *
        ((∏ i : Fin (d + 1), LY d i) * (∏ i : Fin (d + 1), LY d i ^ n')) =
        (∏ i : Fin (d + 1), (LS d * LY d i)) *
          (∏ i : Fin (d + 1), ((LS d + LX d i) * LY d i) ^ n') := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_mul, LX_mul_LY, add_comm (LS d * LY d i) 1]
  simp only [Nat.succ_sub_one]
  rw [hrhs_eq, hprod_expand (LS d), Finset.mul_sum, coeff_zero_sum]
  simp_rw [hlhs_exp, Finset.sum_mul, Finset.mul_sum, coeff_zero_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_le : ∀ i : Fin (d + 1), c i ≤ n' := fun i =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) i))
  have hsum_le : ∑ i : Fin (d + 1), (c i + 1) ≤ (d + 1) * (n' + 1) := by
    calc
      ∑ i : Fin (d + 1), (c i + 1) ≤ ∑ _i : Fin (d + 1), (n' + 1) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hc_le i) 1
      _ = (d + 1) * (n' + 1) := by simp
  rw [Finset.sum_eq_single (∑ i : Fin (d + 1), (c i + 1))]
  · congr 1
    simp only [zsmul_eq_mul]; ring
  · intro m _ hne
    have hpull : LΔX d * LS d ^ m *
        (((∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          ∏ i : Fin (d + 1), LY d i ^ (c i + 1)) * LΔY d) =
        (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ (c i + 1)) * LΔY d)) := by
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [hpull, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      coeff_zero_LΔX_LΔY_deg_mismatch d m (fun i => c i + 1) hne, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le)) hnot

/-! ### Part 4: Quotient Map `LAlg d →+* Alg d` and Path Counting Bridge -/

private def projHom (d : ℕ) : (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun a := ∑ i : Fin (d + 1), a i • eVec d i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

private noncomputable def liftToAlg (d : ℕ) : LAlg d →+* Alg d :=
  (AddMonoidAlgebra.lift ℤ (Alg d) (Fin (d + 1) → ℤ) {
    toFun := fun a => AddMonoidAlgebra.single (projHom d (Multiplicative.toAdd a)) (1 : ℂ)
    map_one' := by simp [AddMonoidAlgebra.one_def]
    map_mul' := fun a b => by
      change AddMonoidAlgebra.single (projHom d (Multiplicative.toAdd a + Multiplicative.toAdd b)) (1 : ℂ) = _
      rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul]
  }).toRingHom

private lemma liftToAlg_single (d : ℕ) (a : Fin (d + 1) → ℤ) (c : ℤ) :
    liftToAlg d (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (projHom d a) (c : ℂ) := by
  change (AddMonoidAlgebra.lift ℤ (Alg d) (Fin (d + 1) → ℤ) _) (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.lift_apply]
  change (AddMonoidAlgebra.single a c).coeff.sum
      (fun g r => r • AddMonoidAlgebra.single (projHom d g) (1 : ℂ)) = _
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp only [zero_smul])]
  ext x
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply, zsmul_eq_mul]
  split_ifs <;> simp

private lemma liftToAlg_LX (d : ℕ) (i : Fin (d + 1)) :
    liftToAlg d (LX d i) = AddMonoidAlgebra.single (eVec d i) (1 : ℂ) := by
  rw [LX, liftToAlg_single, Int.cast_one]
  congr 1
  change ∑ j : Fin (d + 1), (Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) j • eVec d j = eVec d i
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma liftToAlg_LY (d : ℕ) (i : Fin (d + 1)) :
    liftToAlg d (LY d i) = AddMonoidAlgebra.single (-eVec d i) (1 : ℂ) := by
  rw [LY, liftToAlg_single, Int.cast_one]
  congr 1
  change ∑ j : Fin (d + 1), (Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j • eVec d j = -eVec d i
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma liftToAlg_coeff_zero_of_deg_zero (d : ℕ) (P : LAlg d)
    (hdeg : ∀ a ∈ P.coeff.support, ∑ i : Fin (d + 1), a i = 0) :
    (liftToAlg d P).coeff 0 = (P.coeff 0 : ℂ) := by
  classical
  have hdecomp : P = ∑ a ∈ P.coeff.support, AddMonoidAlgebra.single a (P.coeff a) := by
    ext a
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro b _ hba; simp [AddMonoidAlgebra.coeff_single, hba]
    · intro hnot
      rw [Finsupp.mem_support_iff, not_not] at hnot
      simp [hnot]
  conv_lhs => rw [hdecomp]
  rw [map_sum, coeff_zero_sum]
  simp_rw [liftToAlg_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h0 : (0 : Fin (d + 1) → ℤ) ∈ P.coeff.support
  · rw [Finset.sum_eq_single 0]
    · simp [projHom]
    · intro a ha hne
      have hproj_ne : projHom d a ≠ 0 := by
        intro hz
        have hall := (sum_zsmul_eVec_eq_zero_iff d a (hdeg a ha)).mp hz
        exact hne (funext hall)
      rw [if_neg hproj_ne]
    · intro hnot; exact absurd h0 hnot
  · have hP0 : P.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
    rw [hP0, Int.cast_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hproj_ne : projHom d a ≠ 0 := by
      intro hz
      have hall := (sum_zsmul_eVec_eq_zero_iff d a (hdeg a ha)).mp hz
      exact hne (funext hall)
    rw [if_neg hproj_ne]

private def GenStep (d : ℕ) (p q : Fin (d + 1) → ℕ) : Prop :=
  ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

private def GenIsPath (d n : ℕ) (L : List (Fin (d + 1) → ℕ)) : Prop :=
  L.head? = some (fun _ => n) ∧ L.getLast? = some (fun _ => 0) ∧ L.IsChain (GenStep d) ∧
    ∀ p ∈ L, Monotone p

private def RevPath (d m : ℕ) (p : Fin (d + 1) → ℕ) (L : List (Fin (d + 1) → ℕ)) : Prop :=
  L.length = m + 1 ∧ L.head? = some (fun _ => 0) ∧ L.getLast? = some p ∧
    L.IsChain (fun a b => GenStep d b a) ∧ ∀ q ∈ L, Monotone q

private lemma revPath_zero_set (d : ℕ) (p : Fin (d + 1) → ℕ) :
    {L | RevPath d 0 p L} = if p = 0 then {[fun _ => 0]} else ∅ := by
  ext L
  simp only [Set.mem_ofPred_eq]
  split_ifs with hp
  · subst hp
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlen, hhead, _, _, _⟩
      cases L with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil => simp at hhead; subst hhead; rfl
        | cons _ _ => simp at hlen
    · rintro rfl
      refine ⟨rfl, rfl, rfl, List.isChain_singleton _, fun q hq => ?_⟩
      simp at hq; subst hq; exact monotone_const
  · simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlen, hhead, hlast, _, _⟩
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil =>
        simp at hhead hlast
        exact hp (by rw [← hlast, hhead]; rfl)
      | cons _ _ => simp at hlen

private lemma revPath_succ_equiv (d m : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) :
    {L | RevPath d (m + 1) p L} =
      ⋃ j : Fin (d + 1), ⋃ q ∈ Finset.Ico (loVal d p j) (p j),
        (fun L' => L' ++ [p]) '' {L' | RevPath d m (Function.update p j q) L'} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hlen, hhead, hlast, hchain, hmono⟩
    have hne : L ≠ [] := by intro h; subst h; simp at hlen
    have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hlast_val : L.getLast hne = p := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    rw [hlast_val] at hsplit
    set L' := L.dropLast
    have hL'_len : L'.length = m + 1 := by
      have := congr_arg List.length hsplit
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hL'_ne : L' ≠ [] := by intro h; rw [h] at hL'_len; simp at hL'_len
    have hhead' : L'.head? = some (fun _ => 0) := by
      rw [hsplit, List.head?_append_of_ne_nil _ hL'_ne] at hhead
      exact hhead
    rw [hsplit] at hchain hmono
    have hchain_app := List.isChain_append.mp hchain
    have hchain' : L'.IsChain (fun a b => GenStep d b a) := hchain_app.1
    have hstep_last : GenStep d p (L'.getLast hL'_ne) := by
      have := hchain_app.2.2 (L'.getLast hL'_ne) (List.getLast?_eq_some_getLast hL'_ne) p rfl
      exact this
    obtain ⟨j, hj_lt, hj_eq⟩ := hstep_last
    have hlast_eq : L'.getLast hL'_ne = Function.update p j (L'.getLast hL'_ne j) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp
      · rw [Function.update_of_ne hlj, hj_eq l hlj]
    have hmono' : ∀ r ∈ L', Monotone r := fun r hr => hmono r (List.mem_append_left _ hr)
    have hmono_last : Monotone (L'.getLast hL'_ne) := hmono' _ (List.getLast_mem hL'_ne)
    have hlo : loVal d p j ≤ L'.getLast hL'_ne j := by
      unfold loVal
      split_ifs with hjpos
      · let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hne_jj' : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
        have hle : j' ≤ j := by change (j : ℕ) - 1 ≤ (j : ℕ); omega
        have h1 := hmono_last hle
        rw [hj_eq j' hne_jj'] at h1
        exact h1
      · exact Nat.zero_le _
    refine ⟨j, L'.getLast hL'_ne j, ⟨hlo, hj_lt⟩, L', ?_, hsplit.symm⟩
    refine ⟨hL'_len, hhead', ?_, hchain', hmono'⟩
    conv_lhs => rw [List.getLast?_eq_some_getLast hL'_ne, hlast_eq]
  · rintro ⟨j, q, ⟨hlo, hlt⟩, L', ⟨hlen', hhead', hlast', hchain', hmono'⟩, rfl⟩
    have hL'_ne : L' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    refine ⟨by simp [hlen'], ?_, by simp, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hL'_ne]; exact hhead'
    · rw [List.isChain_append]
      refine ⟨hchain', List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [hlast'] at hx; have hx_eq := Option.some.inj hx; subst hx_eq
      simp at hy; subst hy
      exact ⟨j, by simpa using hlt, fun l hl => Function.update_of_ne hl q p⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr' | hr'
      · exact hmono' r hr'
      · simp at hr'; subst hr'; exact hp

private lemma revPath_finite_and_ncard (d m : ℕ) :
    ∀ p : Fin (d + 1) → ℕ, Monotone p →
      ({L | RevPath d m p L}).Finite ∧
      ((d + 1).factorial : ℤ) * (Set.ncard {L | RevPath d m p L} : ℤ) =
        (LΔX d * LS d ^ m * Hdet d p).coeff 0 := by
  induction m with
  | zero =>
    intro p hp
    rw [revPath_zero_set, pow_zero, mul_one]
    by_cases hp0 : p = 0
    · subst hp0
      rw [if_pos rfl]
      refine ⟨Set.finite_singleton _, ?_⟩
      rw [Set.ncard_singleton, Nat.cast_one, mul_one]
      change ((d + 1).factorial : ℤ) = (LΔX d * Hdet d (fun _ => 0)).coeff 0
      rw [Hdet_zero, coeff_zero_base_zero]
    · rw [if_neg hp0]
      refine ⟨Set.finite_empty, ?_⟩
      rw [Set.ncard_empty, Nat.cast_zero, mul_zero, coeff_zero_base_ne_zero d hp hp0]
  | succ m ih =>
    intro p hp
    have hmono_upd : ∀ (j : Fin (d + 1)) (q : ℕ),
        loVal d p j ≤ q → q < p j → Monotone (Function.update p j q) := by
      intro j q hlo hlt a b hab
      by_cases ha : a = j
      · subst ha
        by_cases hb : b = a
        · subst hb; exact le_rfl
        · rw [Function.update_self, Function.update_of_ne hb]
          exact le_trans (le_of_lt hlt) (hp hab)
      · rw [Function.update_of_ne ha]
        by_cases hb : b = j
        · subst hb
          rw [Function.update_self]
          have hlt_ab : (a : ℕ) < (b : ℕ) := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
          have hb_pos : 0 < (b : ℕ) := by omega
          let b' : Fin (d + 1) := ⟨(b : ℕ) - 1, by omega⟩
          have hab' : a ≤ b' := by change (a : ℕ) ≤ (b : ℕ) - 1; omega
          have hlo' : p b' ≤ q := by simpa [loVal, hb_pos, b'] using hlo
          exact le_trans (hp hab') hlo'
        · rw [Function.update_of_ne hb]; exact hp hab
    let S_pair : Finset (Fin (d + 1) × ℕ) :=
      Finset.univ.sigma (fun j => Finset.Ico (loVal d p j) (p j)) |>.map
        ⟨fun x => (x.1, x.2), fun a b h => by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    let piece (x : Fin (d + 1) × ℕ) : Set (List (Fin (d + 1) → ℕ)) :=
      (fun L' => L' ++ [p]) '' {L' | RevPath d m (Function.update p x.1 x.2) L'}
    have hunion : {L | RevPath d (m + 1) p L} = ⋃ x ∈ S_pair, piece x := by
      rw [revPath_succ_equiv d m hp]
      ext L
      simp only [Set.mem_iUnion, S_pair, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
        true_and, piece]
      constructor
      · rintro ⟨j, q, hq, hL⟩
        exact ⟨(j, q), ⟨⟨j, q⟩, hq, rfl⟩, hL⟩
      · rintro ⟨⟨j, q⟩, ⟨⟨j', q'⟩, hq', heq⟩, hL⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨j', q', hq', hL⟩
    have hfin_piece : ∀ x ∈ S_pair, (piece x).Finite := by
      intro x hx
      simp only [S_pair, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_Ico] at hx
      obtain ⟨⟨j, q⟩, ⟨hlo, hlt⟩, rfl⟩ := hx
      exact ((ih _ (hmono_upd j q hlo hlt)).1).image _
    have hdisj : (S_pair : Set (Fin (d + 1) × ℕ)).PairwiseDisjoint piece := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, S_pair, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
        true_and, Finset.mem_Ico] at hx hy
      obtain ⟨⟨jx, qx⟩, ⟨_, hltx⟩, rfl⟩ := hx
      obtain ⟨⟨jy, qy⟩, ⟨_, hlty⟩, rfl⟩ := hy
      dsimp only at hltx hlty
      simp only [Set.disjoint_left, piece, Set.mem_image, Set.mem_ofPred_eq]
      rintro L ⟨L1, h1, rfl⟩ ⟨L2, h2, hL⟩
      have hL12 : L1 = L2 := (by simpa using hL : L2 = L1).symm
      subst hL12
      have hlast : Function.update p jx qx = Function.update p jy qy :=
        Option.some.inj (h1.2.2.1.symm.trans h2.2.2.1)
      by_cases hj : jx = jy
      · subst hj
        have hq := congr_fun hlast jx
        simp only [Function.update_self] at hq
        exact hxy (Prod.ext rfl hq)
      · have hq := congr_fun hlast jx
        simp only [Function.update_self, Function.update_of_ne hj] at hq
        omega
    have hfin : ({L | RevPath d (m + 1) p L}).Finite := by
      rw [hunion]
      exact S_pair.finite_toSet.biUnion hfin_piece
    refine ⟨hfin, ?_⟩
    have hcard_piece : ∀ x : Fin (d + 1) × ℕ,
        Set.ncard (piece x) = Set.ncard {L' | RevPath d m (Function.update p x.1 x.2) L'} := by
      intro x
      exact Set.ncard_image_of_injective _ (fun a b h => by simpa using h)
    have hncard_union : ∀ (s : Finset (Fin (d + 1) × ℕ)),
        (∀ x ∈ s, (piece x).Finite) → (s : Set (Fin (d + 1) × ℕ)).PairwiseDisjoint piece →
        Set.ncard (⋃ x ∈ s, piece x) = ∑ x ∈ s, Set.ncard (piece x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a t hat ihs =>
        intro hf hd
        have hbt : (⋃ x ∈ t, piece x).Finite := t.finite_toSet.biUnion fun x hx => hf x (Finset.mem_insert_of_mem hx)
        have hda : Disjoint (piece a) (⋃ x ∈ t, piece x) := by
          rw [Set.disjoint_iUnion₂_right]
          intro x hx
          exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) (fun h => hat (h ▸ hx))
        rw [Finset.set_biUnion_insert, Set.ncard_union_eq hda (hf a (Finset.mem_insert_self a t)) hbt,
          ihs (fun x hx => hf x (Finset.mem_insert_of_mem hx))
            (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))),
          Finset.sum_insert hat]
    rw [hunion, hncard_union S_pair hfin_piece hdisj]
    simp_rw [hcard_piece]
    have hsum_sigma : (∑ x ∈ S_pair, Set.ncard {L' | RevPath d m (Function.update p x.1 x.2) L'}) =
        ∑ j : Fin (d + 1), ∑ q ∈ Finset.Ico (loVal d p j) (p j),
          Set.ncard {L' | RevPath d m (Function.update p j q) L'} := by
      dsimp only [S_pair]
      rw [Finset.sum_map, Finset.sum_sigma]
      rfl
    rw [hsum_sigma, Nat.cast_sum, Finset.mul_sum]
    have hinner : ∀ j : Fin (d + 1),
        ((d + 1).factorial : ℤ) * (∑ q ∈ Finset.Ico (loVal d p j) (p j),
          (Set.ncard {L' | RevPath d m (Function.update p j q) L'} : ℤ)) =
        ∑ q ∈ Finset.Ico (loVal d p j) (p j), (LΔX d * LS d ^ m * Hdet d (Function.update p j q)).coeff 0 := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Ico] at hq
      exact (ih _ (hmono_upd j q hq.1 hq.2)).2
    have hcast_inner : ∀ j : Fin (d + 1),
        ((d + 1).factorial : ℤ) *
          ((∑ q ∈ Finset.Ico (loVal d p j) (p j),
              Set.ncard {L' | RevPath d m (Function.update p j q) L'} : ℕ) : ℤ) =
        ∑ q ∈ Finset.Ico (loVal d p j) (p j), (LΔX d * LS d ^ m * Hdet d (Function.update p j q)).coeff 0 := by
      intro j; rw [Nat.cast_sum]; exact hinner j
    simp_rw [hcast_inner]
    have hpull : (∑ j : Fin (d + 1), ∑ q ∈ Finset.Ico (loVal d p j) (p j),
        (LΔX d * LS d ^ m * Hdet d (Function.update p j q)).coeff 0) =
        (LΔX d * LS d ^ m * (∑ j : Fin (d + 1), ∑ q ∈ Finset.Ico (loVal d p j) (p j),
          Hdet d (Function.update p j q))).coeff 0 := by
      rw [Finset.mul_sum, coeff_zero_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, coeff_zero_sum]
    rw [hpull, sum_Hdet_preds d hp, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hsub0 : (LΔX d * LS d ^ m *
        (if p 0 = 0 then (HmatCol d p 0 (LX d)).det else 0)).coeff 0 = 0 := by
      split_ifs
      · exact coeff_zero_col0_vanish d m p
      · simp
    rw [hsub0, sub_zero]
    congr 1; rw [pow_succ]; ring

private lemma genIsPath_ncard (d n : ℕ) (hn : 0 < n) :
    ((d + 1).factorial : ℤ) * (Set.ncard {L | GenIsPath d n L} : ℤ) =
      (LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
        (∏ i : Fin (d + 1), LY d i) ^ n)).coeff 0 := by
  have hstep_sum_lt : ∀ a b : Fin (d + 1) → ℕ, GenStep d b a →
      (∑ i : Fin (d + 1), a i) < ∑ i : Fin (d + 1), b i := by
    rintro a b ⟨i, hlt, heq⟩
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hlt⟩
    by_cases hji : j = i
    · subst hji; exact le_of_lt hlt
    · rw [heq j hji]
  have hchain_len : ∀ (L : List (Fin (d + 1) → ℕ)) (a b : Fin (d + 1) → ℕ),
      L.head? = some a → L.getLast? = some b → L.IsChain (fun x y => GenStep d y x) →
      L.length - 1 + ∑ i : Fin (d + 1), a i ≤ ∑ i : Fin (d + 1), b i := by
    intro L
    induction L with
    | nil => intro a b h; simp at h
    | cons x t ih =>
      intro a b hhead hlast hchain
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; simp
      | cons y rest =>
        rw [List.isChain_cons_cons] at hchain
        have hstep := hstep_sum_lt x y hchain.1
        have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
        have hih := ih y b rfl hlast' hchain.2
        simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
        omega
  have hrev_bij : {L | GenIsPath d n L} =
      List.reverse '' (⋃ m ∈ Finset.range ((d + 1) * n + 1),
        {L | RevPath d m (fun _ => n) L}) := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hhead, hlast, hchain, hmono⟩
      refine ⟨L.reverse, ?_, List.reverse_reverse L⟩
      have hne : L ≠ [] := by intro h; subst h; simp at hhead
      have hlen_pos : 1 ≤ L.length := List.length_pos_iff.mpr hne
      have hhead_r : L.reverse.head? = some (fun _ => 0) := by
        rw [List.head?_reverse]; exact hlast
      have hlast_r : L.reverse.getLast? = some (fun _ => n) := by
        rw [List.getLast?_reverse]; exact hhead
      have hchain_r : L.reverse.IsChain (fun a b => GenStep d b a) :=
        List.isChain_reverse.mpr hchain
      have hle := hchain_len L.reverse (fun _ => 0) (fun _ => n) hhead_r hlast_r hchain_r
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, List.length_reverse] at hle
      refine ⟨L.length - 1, Nat.lt_succ_of_le hle, ?_, hhead_r, hlast_r, hchain_r, ?_⟩
      · rw [List.length_reverse, Nat.sub_add_cancel hlen_pos]
      · intro q hq; exact hmono q (List.mem_reverse.mp hq)
    · rintro ⟨L', ⟨m, _, hlen', hhead', hlast', hchain', hmono'⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.head?_reverse]; exact hlast'
      · rw [List.getLast?_reverse]; exact hhead'
      · exact List.isChain_reverse.mpr (by simpa [List.reverse_reverse] using hchain')
      · intro q hq; exact hmono' q (List.mem_reverse.mp hq)
  rw [hrev_bij, Set.ncard_image_of_injective _ List.reverse_injective]
  have hfin_m : ∀ m ∈ Finset.range ((d + 1) * n + 1), ({L | RevPath d m (fun _ => n) L}).Finite :=
    fun m _ => (revPath_finite_and_ncard d m (fun _ => n) monotone_const).1
  have hdisj : ((Finset.range ((d + 1) * n + 1) : Set ℕ)).PairwiseDisjoint
      (fun m => {L | RevPath d m (fun _ => n) L}) := by
    intro m1 _ m2 _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro L h1 h2
    have hlen1 := h1.1; have hlen2 := h2.1
    omega
  have hncard_range : ∀ (s : Finset ℕ),
      (∀ m ∈ s, ({L | RevPath d m (fun _ => n) L}).Finite) →
      (s : Set ℕ).PairwiseDisjoint (fun m => {L | RevPath d m (fun _ => n) L}) →
      Set.ncard (⋃ m ∈ s, {L | RevPath d m (fun _ => n) L}) =
        ∑ m ∈ s, Set.ncard {L | RevPath d m (fun _ => n) L} := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a t hat ihs =>
      intro hf hd
      have hbt : (⋃ m ∈ t, {L | RevPath d m (fun _ => n) L}).Finite :=
        t.finite_toSet.biUnion fun m hm => hf m (Finset.mem_insert_of_mem hm)
      have hda : Disjoint {L | RevPath d a (fun _ => n) L} (⋃ m ∈ t, {L | RevPath d m (fun _ => n) L}) := by
        rw [Set.disjoint_iUnion₂_right]
        intro m hm
        exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) (fun h => hat (h ▸ hm))
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq hda (hf a (Finset.mem_insert_self a t)) hbt,
        ihs (fun m hm => hf m (Finset.mem_insert_of_mem hm))
          (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))),
        Finset.sum_insert hat]
  rw [hncard_range _ hfin_m hdisj, Nat.cast_sum, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range ((d + 1) * n + 1),
      ((d + 1).factorial : ℤ) * (Set.ncard {L | RevPath d m (fun _ => n) L} : ℤ) =
        (LΔX d * LS d ^ m * Hdet d (fun _ => n)).coeff 0 :=
    fun m _ => (revPath_finite_and_ncard d m (fun _ => n) monotone_const).2
  rw [Finset.sum_congr rfl hterm]
  exact sum_m_Hdet_const d n hn

private lemma paths_coeff_generic (d n : ℕ) (hn : 0 < n) :
    let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
    let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
    let D (v : Fin (d + 1) → Alg d) : Alg d := ∏ i, ∏ j, if i < j then v i - v j else 1
    let W : Alg d := D U * D V
    let S : Alg d := ∑ i, U i
    let T : Alg d := ∏ i, V i
    let B : Alg d := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
    let Q : Alg d := (∏ i, ((((d + 2 : ℕ) : ℂ)⁻¹) • (S + U i))) * T
    (Set.ncard {L | GenIsPath d n L} : ℝ) =
      ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
        ((W * (B * Q ^ (n - 1))).coeff 0).re / ((Nat.factorial (d + 1) : ℝ)) := by
  intro U V D W S T B Q
  let P : LAlg d := LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
    (∏ i : Fin (d + 1), LY d i) ^ n)
  have hP_deg0 : ∀ a ∈ P.coeff.support, ∑ i : Fin (d + 1), a i = 0 := by
    have hsum_single : ∀ i : Fin (d + 1), ∀ v : ℤ,
        ∑ j : Fin (d + 1), (Pi.single i v : Fin (d + 1) → ℤ) j = v := by
      intro i v
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hLS_add_LX : ∀ (i : Fin (d + 1)) (k : ℕ) (a : Fin (d + 1) → ℤ),
        a ∈ ((LS d + LX d i) ^ k).coeff.support → ∑ j : Fin (d + 1), a j = (k : ℤ) := by
      intro i k
      induction k with
      | zero =>
        intro a ha; rw [pow_zero, AddMonoidAlgebra.one_def] at ha
        have h0 := mem_support_single ha; subst h0; simp
      | succ k ih =>
        intro a ha; rw [pow_succ] at ha
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add ha
        have hx_sum := ih x hx
        have hy_sum : ∑ j : Fin (d + 1), y j = 1 := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hy
          by_cases h1 : (LS d).coeff y ≠ 0
          · obtain ⟨l, _, hl⟩ := mem_support_sum (Finsupp.mem_support_iff.mpr h1)
            have heq := mem_support_single hl; subst heq; exact hsum_single l 1
          · push Not at h1; rw [h1, zero_add] at hy
            have heq := mem_support_single (Finsupp.mem_support_iff.mpr hy); subst heq
            exact hsum_single i 1
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, hx_sum, hy_sum]; push_cast; ring
    have hprod_Q : ∀ a ∈ (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)).coeff.support,
        ∑ j : Fin (d + 1), a j = ((d + 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      intro a ha
      obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod ha
      rw [← hh_sum]
      simp_rw [Finset.sum_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin (d + 1), ∑ j : Fin (d + 1), h i j = ((n - 1 : ℕ) : ℤ) :=
        fun i => hLS_add_LX i (n - 1) (h i) (hh_mem i (Finset.mem_univ i))
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hprod_Y : (∏ i : Fin (d + 1), LY d i) ^ n =
        AddMonoidAlgebra.single (∑ i : Fin (d + 1), (n : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ) := by
      simp_rw [LY]
      rw [prod_single_one, single_one_pow]
      congr 1; rw [Finset.smul_sum]
    intro a ha
    dsimp only [P] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_support_mul_add ha
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := mem_support_mul_add hv
    obtain ⟨v1a, hv1a, v1b, hv1b, rfl⟩ := mem_support_mul_add hv1
    have h1 := (mem_support_LΔX d hu1).2
    have h2 := mem_support_LΔY d hu2
    have h3 := (mem_support_LS_pow d (d + 1) hv1a).2
    have h4 := hprod_Q v1b hv1b
    rw [hprod_Y] at hv2
    have hv2_eq := mem_support_single hv2; subst hv2_eq
    have h5 : ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), (n : ℤ) • Pi.single i (-1 : ℤ)) j =
        -((d + 1 : ℕ) : ℤ) * (n : ℤ) := by
      simp_rw [Finset.sum_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin (d + 1),
          ∑ j : Fin (d + 1), ((n : ℤ) • Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j = -(n : ℤ) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [h1, h2, h3, h4, h5]
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hsub]; ring
  have hlift_P : liftToAlg d P =
      ((d + 1 : ℕ) : ℂ) ^ (d + 1) • (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) •
        (W * (B * Q ^ (n - 1)))) := by
    have hU_eq : U = fun i => AddMonoidAlgebra.single (eVec d i) 1 := by
      funext i; refine Fin.cases ?_ (fun _ => rfl) i
      simp [U, eVec, AddMonoidAlgebra.one_def]
    have hV_eq : V = fun i => AddMonoidAlgebra.single (-eVec d i) 1 := by
      funext i; refine Fin.cases ?_ ?_ i
      · simp [V, eVec, AddMonoidAlgebra.one_def]
      · intro j; simp [V, eVec, Pi.single_neg]
    have hW_eq : W = (Matrix.vandermonde U).det * (Matrix.vandermonde V).det :=
      prod_lt_mul_prod_lt_eq_det_mul_det U V
    have hlift_ΔX : liftToAlg d (LΔX d) = (Matrix.vandermonde U).det := by
      unfold LΔX
      rw [RingHom.map_det]
      congr 1; ext i j
      simp [Matrix.vandermonde_apply, liftToAlg_LX, hU_eq]
    have hlift_ΔY : liftToAlg d (LΔY d) = (Matrix.vandermonde V).det := by
      unfold LΔY
      rw [RingHom.map_det]
      congr 1; ext i j
      simp [Matrix.vandermonde_apply, liftToAlg_LY, hV_eq]
    have hlift_S : liftToAlg d (LS d) = S := by
      unfold LS; rw [map_sum]; dsimp [S]; rw [hU_eq]
      exact Finset.sum_congr rfl fun i _ => liftToAlg_LX d i
    have hlift_T : liftToAlg d (∏ i : Fin (d + 1), LY d i) = T := by
      rw [map_prod]; dsimp [T]; rw [hV_eq]
      exact Finset.prod_congr rfl fun i _ => liftToAlg_LY d i
    have hB_eq : B = (((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • (S ^ (d + 1) * T) := by
      dsimp [B]; rw [smul_pow, smul_mul_assoc]
    have hQ_eq : Q = (((d + 2 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • ((∏ i : Fin (d + 1), (S + U i)) * T) := by
      dsimp [Q]
      have hprod_smul : ∀ (s : Finset (Fin (d + 1))) (c : ℂ) (f : Fin (d + 1) → Alg d),
          (∏ i ∈ s, c • f i) = c ^ s.card • ∏ i ∈ s, f i := by
        intro s c f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
            Finset.card_insert_of_notMem hat, pow_succ', Finset.prod_insert hat]
      rw [hprod_smul, Finset.card_univ, Fintype.card_fin, smul_mul_assoc]
    have hBQ : B * Q ^ (n - 1) =
        (((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • ((((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1))) •
          (S ^ (d + 1) * (∏ i : Fin (d + 1), (S + U i) ^ (n - 1)) * T ^ n)) := by
      rw [hB_eq, hQ_eq, smul_pow, ← pow_mul, mul_pow, Finset.prod_pow, smul_mul_assoc,
        mul_smul_comm]
      congr 2
      have hTn : T * T ^ (n - 1) = T ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [mul_assoc, ← mul_assoc T, mul_comm T ((∏ i : Fin (d + 1), (S + U i)) ^ (n - 1)),
        mul_assoc, hTn, ← mul_assoc]
    have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hd2_ne : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))
    rw [hBQ, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    have hcancel : ((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
        ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1) * ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1)) = 1 := by
      have h1 : ((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd1_ne, one_pow]
      have h2 : ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
          ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1)) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd2_ne, one_pow]
      calc
        _ = (((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) *
              (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) * ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    rw [hcancel, one_smul, hW_eq]
    dsimp only [P]
    simp only [map_mul, map_pow, map_prod, map_add, hlift_ΔX, hlift_ΔY, hlift_S, hlift_T]
    congr 3
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [liftToAlg_LX, hU_eq]
  have hcoeff := liftToAlg_coeff_zero_of_deg_zero d P hP_deg0
  rw [hlift_P, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hcoeff
  have hncard := genIsPath_ncard d n hn
  change ((d + 1).factorial : ℤ) * (Set.ncard {L | GenIsPath d n L} : ℤ) = P.coeff 0 at hncard
  have hre := congr_arg Complex.re hcoeff
  rw [Complex.intCast_re, ← hncard] at hre
  have hlhs_re : (((d + 1 : ℕ) : ℂ) ^ (d + 1) * (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
      (W * (B * Q ^ (n - 1))).coeff 0)).re =
      ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
        ((W * (B * Q ^ (n - 1))).coeff 0).re := by
    have hc : (((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1))) =
        ((((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← mul_assoc, hc, Complex.re_ofReal_mul]
  rw [hlhs_re] at hre
  have hkf_ne : (Nat.factorial (d + 1) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hkf_ne, mul_comm, hre]
  push_cast; rfl

private theorem H1_generic (d : ℕ) :
    let angle (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x
    let z (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ := Complex.exp (Complex.I * angle x i)
    let S (x : Fin d → ℝ) := ∑ i, z x i
    let Z (x : Fin d → ℝ) := ∏ i, z x i
    let B (x : Fin d → ℝ) := (S x / ((d + 1 : ℕ) : ℂ)) ^ (d + 1) / Z x
    let Q (x : Fin d → ℝ) := (∏ i, (S x + z x i) / ((d + 2 : ℕ) : ℂ)) / Z x
    let W (x : Fin d → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
    let I (n : ℕ) (b : Bool) : ℝ :=
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x) ^ (n - 1)).re) /
        ((Nat.factorial (d + 1) : ℝ) * (2 * Real.pi) ^ d)
    ∀ n : ℕ, 0 < n →
      (Set.ncard {L | GenIsPath d n L} : ℝ) =
        ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) * I n true ∧
      ((((d + 1) * n).factorial : ℝ) * (∏ j ∈ range (d + 1), (j.factorial : ℝ)) /
        ∏ j ∈ range (d + 1), ((n + j).factorial : ℝ)) =
        ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * I n false := by
  classical
  intro angle z s t b q w I n hn
  let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
  let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
  let D (v : Fin (d + 1) → Alg d) := ∏ i, ∏ j, if i < j then v i - v j else 1
  let W := D U * D V
  let S := ∑ i, U i
  let T := ∏ i, V i
  let B := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
  let Q := (∏ i, ((((d + 2 : ℕ) : ℂ)⁻¹) • (S + U i))) * T
  obtain ⟨E, hpos, hneg, hint⟩ := exists_chart_h1 d
  have hu (x) (i : Fin (d + 1)) : E x (U i) = z x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U, z, angle]
    · simpa [U, z, angle] using hpos x j
  have hv (x) (i : Fin (d + 1)) : E x (V i) = star (z x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [V, z, angle]
    · simpa [V, z, angle] using hneg x j
  have invz (x i) : star (z x i) = (z x i)⁻¹ := by
    simp [z, ← Complex.exp_conj, ← Complex.exp_neg]
  have hs (x) : E x S = s x := by simp [S, s, hu]
  have ht (x) : E x T = (t x)⁻¹ := by simp [T, t, hv, invz]
  have hb (x) : E x B = b x := by simp [B, b, map_smul, hs, ht, div_eq_mul_inv, mul_comm]
  have hq (x) : E x Q = q x := by simp [Q, q, map_smul, hs, ht, hu, div_eq_mul_inv, mul_comm, mul_add]
  have hw (x) : E x W = (w x : ℂ) := by
    let u : ℂ := ∏ i, ∏ j, if i < j then z x i - z x j else 1
    have hw' : w x = ‖u‖ ^ 2 := orderedWeight_h1 (z x)
    have hdu : E x (D U) = u := by simp [D, u, apply_ite, hu]
    have hdv : E x (D V) = star u := by simp [D, u, apply_ite, hv, map_prod, star_prod, star_sub]
    rw [show W = D U * D V from rfl, map_mul, hdu, hdv, hw']
    change u * (starRingEnd ℂ) u = _
    rw [Complex.mul_conj, Complex.sq_norm]
  have area : (2 * Real.pi) ^ d ≠ 0 := by positivity
  have bridge (P : Alg d) (f : (Fin d → ℝ) → ℂ) (hp : ∀ x, E x P = f x) :
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, w x * (b x * (f x) ^ (n - 1)).re) =
        ((W * (B * P ^ (n - 1))).coeff 0).re * (2 * Real.pi) ^ d := by
    convert hint (W * (B * P ^ (n - 1))) using 1
    simp [map_mul, map_pow, hw, hb, hp]
  have hc := paths_coeff_generic d n hn
  have hh := hook_coeff_generic d n hn
  have hdiv : ∀ c y : ℝ, c * (y * (2 * Real.pi) ^ d / ((Nat.factorial (d + 1) : ℝ) * (2 * Real.pi) ^ d)) =
      c * y / (Nat.factorial (d + 1) : ℝ) := fun c y => by field_simp [area]
  constructor
  · change _ = ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
      ((∫ x in _, w x * (b x * (q x) ^ (n - 1)).re) / ((Nat.factorial (d + 1) : ℝ) * (2 * Real.pi) ^ d))
    rw [bridge Q q hq, hdiv, hc]
  · change _ = ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) *
      ((∫ x in _, w x * (b x * (b x) ^ (n - 1)).re) / ((Nat.factorial (d + 1) : ℝ) * (2 * Real.pi) ^ d))
    rw [bridge B b hb, hdiv, hh]

end GenericWeylH1

theorem oeis_a227597_case1Proof : OMA.R_oeis_a227597_R1.H1 := by
  intro n hn
  have h := H1_generic 5 n hn
  have hset : {L : List (Fin 6 → ℕ) | OMA.S_oeis_a227597.IsPath n L} =
      {L : List (Fin 6 → ℕ) | GenIsPath 5 n L} := by
    ext L
    exact Iff.rfl
  have ha : OMA.S_oeis_a227597.a n = Set.ncard {L | GenIsPath 5 n L} := by
    rw [OMA.S_oeis_a227597.a, hset]
  dsimp only [OMA.R_oeis_a227597_R1.H1]
  rw [ha]
  simpa using h

end OMACombCase1


namespace OMACombCase2


open Filter Finset MeasureTheory Set
open scoped Topology Pointwise

section GenericGaussian

private def ang (d : ℕ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x

private noncomputable def zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  Complex.exp (Complex.I * (ang d x i : ℂ))

private noncomputable def SS (d : ℕ) (x : Fin d → ℝ) : ℂ := ∑ i, zz d x i

private noncomputable def ZZ (d : ℕ) (x : Fin d → ℝ) : ℂ := ∏ i, zz d x i

private noncomputable def BB (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (SS d x / ((d + 1 : ℕ) : ℂ)) ^ (d + 1) / ZZ d x

private noncomputable def QQ (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (∏ i, (SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)) / ZZ d x

private noncomputable def WW (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖zz d x i - zz d x j‖

private noncomputable def W0 (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d u i - ang d u j|

private noncomputable def mu (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), ang d u i) / ((d + 1 : ℕ) : ℝ)

private noncomputable def yy (d : ℕ) (u : Fin d → ℝ) (i : Fin (d + 1)) : ℝ :=
  ang d u i - mu d u

private noncomputable def VV (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), (yy d u i) ^ 2) / ((d + 1 : ℕ) : ℝ)

private lemma ang_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    ang d (c • u) i = c * ang d u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ang]
  · simp [ang]

private lemma mu_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    mu d (c • u) = c * mu d u := by
  unfold mu
  simp_rw [ang_smul, ← Finset.mul_sum, mul_div_assoc]

private lemma yy_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    yy d (c • u) i = c * yy d u i := by
  unfold yy
  rw [ang_smul, mu_smul, mul_sub]

private lemma sum_yy (d : ℕ) (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), yy d u i = 0 := by
  unfold yy mu
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma VV_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    VV d (c • u) = c ^ 2 * VV d u := by
  unfold VV
  simp_rw [yy_smul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

private lemma VV_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ VV d u := by
  unfold VV
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private lemma W0_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ W0 d u := by
  unfold W0
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _

private lemma W0_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    W0 d (c • u) = |c| ^ ((d + 1) * d) * W0 d u := by
  unfold W0
  have hterm : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      |ang d (c • u) i - ang d (c • u) j| = |c| * |ang d u i - ang d u j| := by
    intro i j _
    rw [ang_smul, ang_smul, ← mul_sub, abs_mul]
  calc
    ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d (c • u) i - ang d (c • u) j|
      = ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (|c| * |ang d u i - ang d u j|) := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hterm i j hj
    _ = ∏ i : Fin (d + 1), (|c| ^ d * ∏ j ∈ univ.erase i, |ang d u i - ang d u j|) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    _ = |c| ^ ((d + 1) * d) * W0 d u := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm d (d + 1)]
          rfl

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((a - b) / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * (((a - b) / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have h2 : ∀ t : ℝ,
      Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin t : ℂ) := by
    intro t
    have he1 : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (-(Complex.I * (t : ℂ))) =
        (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    rw [he1, he2]; ring
  rw [h1, h2, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_I_sub_exp_I]
  have h := @Real.abs_sin_le_abs ((a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma WW_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ WW d x := by
  unfold WW
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

private lemma WW_le_W0 (d : ℕ) (x : Fin d → ℝ) : WW d x ≤ W0 d x := by
  unfold WW W0
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  exact norm_exp_I_sub_le (ang d x i) (ang d x j)

private lemma norm_zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ‖zz d x i‖ = 1 := by
  unfold zz
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_ZZ (d : ℕ) (x : Fin d → ℝ) : ‖ZZ d x‖ = 1 := by
  unfold ZZ
  rw [norm_prod]
  simp [norm_zz]

private lemma norm_SS_le (d : ℕ) (x : Fin d → ℝ) : ‖SS d x‖ ≤ ((d + 1 : ℕ) : ℝ) := by
  unfold SS
  calc
    ‖∑ i : Fin (d + 1), zz d x i‖ ≤ ∑ i : Fin (d + 1), ‖zz d x i‖ := norm_sum_le _ _
    _ = ((d + 1 : ℕ) : ℝ) := by simp [norm_zz]

private lemma norm_BB_le_one (d : ℕ) (x : Fin d → ℝ) : ‖BB d x‖ ≤ 1 := by
  unfold BB
  rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, Complex.norm_natCast]
  have h : ‖SS d x‖ / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact norm_SS_le d x
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) (by positivity)) h

private lemma one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - Real.cos t := by
  have hcos : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    have hsq := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hcos]
  have habs : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : 2 / Real.pi * |t / 2| ≤ Real.sin |t / 2| :=
    Real.mul_le_sin (abs_nonneg _) habs
  have hsin_eq : Real.sin |t / 2| = |Real.sin (t / 2)| := by
    rcases le_or_gt 0 (t / 2) with h | h
    · have ht2 : t / 2 ≤ Real.pi / 2 := by rw [abs_of_nonneg h] at habs; exact habs
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, ht2]))]
    · have ht2 : -(t / 2) ≤ Real.pi / 2 := by rw [abs_of_neg h] at habs; exact habs
      rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
      have : 0 ≤ Real.sin (-(t / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, ht2])
      rw [Real.sin_neg] at this; linarith
  rw [hsin_eq] at hsin
  have hsq : (2 / Real.pi * |t / 2|) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [sq_abs] at hsq
  have hlhs : (2 / Real.pi * |t / 2|) ^ 2 = (1 / Real.pi ^ 2) * t ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hlhs] at hsq
  have h2 : (2 / Real.pi ^ 2) * t ^ 2 = 2 * ((1 / Real.pi ^ 2) * t ^ 2) := by ring
  linarith

private lemma norm_SS_sq_eq (d : ℕ) (x : Fin d → ℝ) :
    ‖SS d x‖ ^ 2 = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Real.cos (ang d x i - ang d x j) := by
  have hre : (SS d x).re = ∑ i : Fin (d + 1), Real.cos (ang d x i) := by
    unfold SS zz
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (SS d x).im = ∑ i : Fin (d + 1), Real.sin (ang d x i) := by
    unfold SS zz
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him, sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]

private lemma norm_BB_and_QQ_le_exp (d : ℕ) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ Real.pi) :
    let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
    ‖BB d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) ∧
    ‖QQ d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
  intro c
  have hc_pos : 0 < c := by unfold c; positivity
  set r : ℝ := ∑ m : Fin d, (x m) ^ 2
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSsq : ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := by
    rw [norm_SS_sq_eq]
    have hdiff : ((d + 1 : ℕ) : ℝ) ^ 2 -
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Real.cos (ang d x i - ang d x j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    have hge : (2 / Real.pi ^ 2) * r ≤
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) := by
      have h0 : ∑ j : Fin (d + 1), (1 - Real.cos (ang d x 0 - ang d x j)) ≤
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) :=
        Finset.single_le_sum
          (f := fun i : Fin (d + 1) => ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)))
          (fun i _ => Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (ang d x i - ang d x j)])
          (mem_univ (0 : Fin (d + 1)))
      have h0' : (2 / Real.pi ^ 2) * r ≤ ∑ j : Fin (d + 1), (1 - Real.cos (ang d x 0 - ang d x j)) := by
        rw [Fin.sum_univ_succ]
        have hzero : 1 - Real.cos (ang d x 0 - ang d x 0) = 0 := by simp
        rw [hzero, zero_add]
        dsimp only [r]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have hang : ang d x 0 - ang d x m.succ = -x m := by simp [ang]
        rw [hang, Real.cos_neg]
        exact one_sub_cos_ge (x m) (hx m)
      exact le_trans h0' h0
    linarith
  set a : ℝ := ‖SS d x‖ / ((d + 1 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := div_nonneg (norm_nonneg _) (by positivity)
  have ha_sq : a ^ 2 ≤ 1 - 2 * c * r := by
    dsimp only [a, c]
    rw [div_pow]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hd_pos]
    calc
      ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := hSsq
      _ = (1 - 2 * (1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * r) * ((d + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hd_pos.ne']
  have h1cr_nn : 0 ≤ 1 - c * r := by nlinarith [sq_nonneg a]
  have ha_le : a ≤ 1 - c * r := by
    have hsq : a ^ 2 ≤ (1 - c * r) ^ 2 := by nlinarith [sq_nonneg (c * r)]
    nlinarith [sq_nonneg (a - (1 - c * r))]
  constructor
  · unfold BB
    rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, Complex.norm_natCast]
    change a ^ (d + 1) ≤ Real.exp (-(c / 2) * r)
    have hexp : a ≤ Real.exp (-c * r) := by
      calc a ≤ 1 - c * r := ha_le
        _ = -c * r + 1 := by ring
        _ ≤ Real.exp (-c * r) := Real.add_one_le_exp _
    calc
      a ^ (d + 1) ≤ (Real.exp (-c * r)) ^ (d + 1) := pow_le_pow_left₀ ha_nn hexp (d + 1)
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-c * r)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(c / 2) * r) := by
          apply Real.exp_le_exp.mpr
          have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          nlinarith [mul_nonneg hc_pos.le hr_nn]
  · unfold QQ
    rw [norm_div, norm_ZZ, div_one, norm_prod]
    have hfac : ∀ i : Fin (d + 1),
        ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖ ≤
          Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := by
      intro i
      rw [norm_div, Complex.norm_natCast]
      have htri : ‖SS d x + zz d x i‖ ≤ ((d + 1 : ℕ) : ℝ) * a + 1 := by
        calc
          ‖SS d x + zz d x i‖ ≤ ‖SS d x‖ + ‖zz d x i‖ := norm_add_le _ _
          _ = ((d + 1 : ℕ) : ℝ) * a + 1 := by
              rw [norm_zz]; dsimp only [a]
              have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [mul_div_cancel₀ _ hd]
      have h1 : ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ) ≤
          1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r := by
        have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hd2]
        have hd1 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        have hmul : ((d + 1 : ℕ) : ℝ) * a ≤ ((d + 1 : ℕ) : ℝ) * (1 - c * r) :=
          mul_le_mul_of_nonneg_left ha_le hd1
        have hrhs : (1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) * ((d + 2 : ℕ) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (1 - c * r) + 1 := by
          field_simp [hd2.ne']
          push_cast
          ring
        linarith
      calc
        ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ)
          ≤ -(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r + 1 := by linarith
        _ ≤ Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := Real.add_one_le_exp _
    calc
      ∏ i : Fin (d + 1), ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖
        ≤ ∏ _i : Fin (d + 1), Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hfac i)
      _ = (Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) ^ (d + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) := by
            rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(c / 2) * r) := by
            apply Real.exp_le_exp.mpr
            have hcoef : (1 / 2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
              have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
              rw [← mul_div_assoc, le_div_iff₀ hd2]
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              push_cast
              nlinarith
            nlinarith [mul_nonneg hc_pos.le hr_nn]

private lemma integrable_W0_exp_sum_sq (d : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : Fin d → ℝ => W0 d u * Real.exp (-b * ∑ m : Fin d, (u m) ^ 2)) volume := by
  have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2)) volume := by
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2) ≤ C * Real.exp (-(b / 2) * t ^ 2) := by
      refine ⟨(2 : ℝ) ^ (2 * d) * (1 + ((d.factorial : ℝ) / (b / 2) ^ d)), by positivity, fun t => ?_⟩
      have hpow : (1 + |t|) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d) := by
        have hmax : 1 + |t| ≤ 2 * max 1 |t| := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have h1 : (1 + |t|) ^ (2 * d) ≤ (2 * max 1 |t|) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) hmax (2 * d)
        rw [mul_pow] at h1
        have h2 : (max 1 |t|) ^ (2 * d) ≤ 1 + (t ^ 2) ^ d := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h, pow_mul, sq_abs]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (sq_nonneg t) d]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hexp_split : Real.exp (-b * t ^ 2) =
          Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfac : (t ^ 2) ^ d * Real.exp (-(b / 2) * t ^ 2) ≤ (d.factorial : ℝ) / (b / 2) ^ d := by
        have hle := Real.pow_div_factorial_le_exp ((b / 2) * t ^ 2) (by positivity) d
        have hpos : 0 < Real.exp ((b / 2) * t ^ 2) := Real.exp_pos _
        rw [mul_pow] at hle
        have hmul : (b / 2) ^ d * (t ^ 2) ^ d ≤ (d.factorial : ℝ) * Real.exp ((b / 2) * t ^ 2) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))] at hle
          linarith
        rw [show -(b / 2) * t ^ 2 = -((b / 2) * t ^ 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
        linarith
      have h1e : 1 * Real.exp (-(b / 2) * t ^ 2) ≤ 1 := by
        rw [one_mul, Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
      rw [hexp_split]
      calc
        (1 + |t|) ^ (2 * d) * (Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2))
          ≤ ((2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d)) *
              (Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 : ℝ) ^ (2 * d) * (1 * Real.exp (-(b / 2) * t ^ 2) +
              (t ^ 2) ^ d * Real.exp (-(b / 2) * t ^ 2)) * Real.exp (-(b / 2) * t ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (2 * d) * (1 + (d.factorial : ℝ) / (b / 2) ^ d) *
              Real.exp (-(b / 2) * t ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    obtain ⟨C, _, hC⟩ := hbd
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul C).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      exact hC t
  have hprod : Integrable (fun u : Fin d → ℝ => ∏ m : Fin d, ((1 + |u m|) ^ (2 * d) * Real.exp (-b * (u m) ^ 2)))
      volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => h1d)
  have hle_W0 : ∀ u : Fin d → ℝ, W0 d u ≤ ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
    intro u
    have hab : ∀ x y : ℝ, |x - y| ≤ (1 + |x|) * (1 + |y|) := fun x y => by
      have htri : |x - y| ≤ |x| + |y| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
      nlinarith [abs_nonneg x, abs_nonneg y]
    calc
      W0 d u
        ≤ ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, ((1 + |ang d u i|) * (1 + |ang d u j|)) := by
            unfold W0
            refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hab _ _
      _ = (∏ i : Fin (d + 1), (1 + |ang d u i|) ^ d) *
            (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.add_sub_cancel]
      _ = ∏ i : Fin (d + 1), (1 + |ang d u i|) ^ (2 * d) := by
            have hswap : (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                ∏ j : Fin (d + 1), (1 + |ang d u j|) ^ d := by
              have h1 : ∀ i : Fin (d + 1),
                  (∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                  ∏ j : Fin (d + 1), if j ≠ i then (1 + |ang d u j|) else 1 := by
                intro i
                rw [← Finset.prod_filter]
                congr 1; ext j; simp [Finset.mem_erase, Finset.mem_filter]
              simp_rw [h1]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← Finset.prod_filter]
              have hfilt : univ.filter (fun i : Fin (d + 1) => j ≠ i) = univ.erase j := by
                ext i; simp [Finset.mem_erase, ne_comm]
              rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
            rw [hswap, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_add, two_mul]
      _ = ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
            rw [Fin.prod_univ_succ]
            simp [ang]
  refine hprod.mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * Real.exp (-b * ∑ m : Fin d, (u m) ^ 2)) := by
      unfold W0 ang
      refine Continuous.mul ?_ (by fun_prop)
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      refine Continuous.abs (Continuous.sub ?_ ?_)
      · refine Fin.cases continuous_const (fun m => continuous_apply m) i
      · refine Fin.cases continuous_const (fun m => continuous_apply m) j
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le)]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (hle_W0 u) (Real.exp_pos _).le

private lemma VV_ge_sum_sq (d : ℕ) (u : Fin d → ℝ) :
    (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 ≤ VV d u := by
  have hsum : ∑ m : Fin d, (u m) ^ 2 ≤ 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
    have hterm : ∀ m : Fin d, (u m) ^ 2 ≤ 2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2 := by
      intro m
      have hu : u m = yy d u m.succ - yy d u 0 := by simp [yy, ang]
      rw [hu]; nlinarith [sq_nonneg (yy d u m.succ + yy d u 0)]
    calc
      ∑ m : Fin d, (u m) ^ 2
        ≤ ∑ m : Fin d, (2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2) :=
            Finset.sum_le_sum fun m _ => hterm m
      _ = 2 * (∑ m : Fin d, (yy d u m.succ) ^ 2) + 2 * (d : ℝ) * (yy d u 0) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((d + 1 : ℕ) : ℝ) * ((yy d u 0) ^ 2 + ∑ m : Fin d, (yy d u m.succ) ^ 2) := by
            have hs_nn : 0 ≤ ∑ m : Fin d, (yy d u m.succ) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            push_cast
            nlinarith [sq_nonneg (yy d u 0)]
      _ = 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
            rw [Fin.sum_univ_succ]
  unfold VV
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  have h1 : (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * (∑ m : Fin d, (u m) ^ 2) * ((d + 1 : ℕ) : ℝ) =
      (∑ m : Fin d, (u m) ^ 2) / (2 * ((d + 1 : ℕ) : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [h1, div_le_iff₀ (by positivity)]
  linarith

private lemma integrable_W0_exp_VV (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : Fin d → ℝ => W0 d u * Real.exp (-a * VV d u)) volume := by
  let b : ℝ := a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)
  have hb : 0 < b := by positivity
  refine (integrable_W0_exp_sum_sq d b hb).mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * Real.exp (-a * VV d u)) := by
      have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hW0 : Continuous (W0 d) := by
        unfold W0
        exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hang i).sub (hang j)).abs
      have hmu : Continuous (mu d) := by
        unfold mu
        exact (continuous_finsetSum _ fun i _ => hang i).div_const _
      have hVV : Continuous (VV d) := by
        unfold VV yy
        exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
      exact hW0.mul (Real.continuous_exp.comp (continuous_const.mul hVV))
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (W0_nonneg d u)
    apply Real.exp_le_exp.mpr
    have hV := VV_ge_sum_sq d u
    dsimp only [b]
    have hmul := mul_le_mul_of_nonneg_left hV ha.le
    have hrew : a * (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2) * ∑ m : Fin d, (u m) ^ 2) =
        (a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 := by ring
    linarith

private lemma integral_comp_smul_pi (d : ℕ) (c : ℝ) (hc : 0 < c) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    ∫ x : Fin d → ℝ, f x = c ^ d * ∫ u : Fin d → ℝ, f (c • u) := by
  have hmap : Measure.map (fun u : Fin d → ℝ => c • u) volume =
      ENNReal.ofReal (|c⁻¹| ^ d) • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun u : Fin d → ℝ => c • u) ⁻¹' s = c⁻¹ • s := by
      ext u
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro h; exact ⟨c • u, h, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨v, hv, rfl⟩; simpa [smul_smul, hc.ne'] using hv
    rw [hpre, Measure.addHaar_smul, Module.finrank_fin_fun]
    simp [abs_pow]
  have hint : ∫ u : Fin d → ℝ, f (c • u) =
      (|c⁻¹| ^ d) * ∫ x : Fin d → ℝ, f x := by
    have h1 := MeasureTheory.integral_map (continuous_const_smul c).measurable.aemeasurable
      (by rw [hmap]; exact hf.smul_measure _)
    rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at h1
    exact h1.symm
  rw [hint, abs_of_pos (inv_pos.mpr hc), inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'),
    one_mul]

private lemma integral_W0_exp_VV_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < ∫ u : Fin d → ℝ, W0 d u * Real.exp (-a * VV d u) := by
  let f : (Fin d → ℝ) → ℝ := fun u => W0 d u * Real.exp (-a * VV d u)
  have hf_nn : 0 ≤ f := fun u => mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
  have hf_int : Integrable f volume := integrable_W0_exp_VV d a ha
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hcont : Continuous f := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hW0 : Continuous (W0 d) := by
      unfold W0
      exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hang i).sub (hang j)).abs
    have hmu : Continuous (mu d) := by
      unfold mu
      exact (continuous_finsetSum _ fun i _ => hang i).div_const _
    have hVV : Continuous (VV d) := by
      unfold VV yy
      exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
    exact hW0.mul (Real.continuous_exp.comp (continuous_const.mul hVV))
  let u0 : Fin d → ℝ := fun m => ((m.1 + 1 : ℕ) : ℝ)
  have hu0 : 0 < f u0 := by
    apply mul_pos _ (Real.exp_pos _)
    unfold W0
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hang_val : ∀ k : Fin (d + 1), ang d u0 k = (k.1 : ℝ) := by
      intro k
      refine Fin.cases ?_ (fun m => ?_) k
      · simp [ang]
      · simp [ang, u0]
    rw [hang_val i, hang_val j, abs_pos, sub_ne_zero]
    exact_mod_cast Fin.val_ne_of_ne hne
  have hopen : IsOpen {u : Fin d → ℝ | 0 < f u} := isOpen_lt continuous_const hcont
  have hpos : 0 < volume {u : Fin d → ℝ | 0 < f u} := hopen.measure_pos volume ⟨u0, hu0⟩
  exact lt_of_lt_of_le hpos (measure_mono fun u hu => ne_of_gt hu)

private lemma tendsto_sqrt_mul_sin_div (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n * Real.sin (t / (2 * Real.sqrt n))) atTop (𝓝 (t / 2)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hs : Tendsto (fun n : ℕ => t / (2 * Real.sqrt n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ => 2 * Real.sqrt n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hsq
      exact tendsto_const_nhds.div_atTop hmul
    have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hderiv.tendsto_slope_zero
      refine h0.congr fun x => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hne : ∀ᶠ n : ℕ in atTop, t / (2 * Real.sqrt n) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      exact div_ne_zero ht (by positivity)
    have hcomp : Tendsto (fun n : ℕ => Real.sin (t / (2 * Real.sqrt n)) / (t / (2 * Real.sqrt n)))
        atTop (𝓝 1) :=
      hslope'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs hne)
    have hres := hcomp.const_mul (t / 2)
    rw [mul_one] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (Real.sqrt n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp [ht, hpos]

private lemma abs_sin_sub_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 := Real.sin_gt_sub_cube hpos
    have h2 := Real.sin_lt hpos
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hx, abs_of_nonneg (by linarith)]
    linarith [show (-x) ^ 3 = -(x ^ 3) by ring]
  · simp
  · have h1 := Real.sin_gt_sub_cube hx
    have h2 := Real.sin_lt hx
    rw [abs_of_pos hx, abs_of_nonpos (by linarith)]
    linarith

private lemma tendsto_nat_mul_exp_I_rem (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (Complex.exp (Complex.I * ((y / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((y / Real.sqrt n : ℝ) : ℂ))) atTop (𝓝 ((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
  have hre : Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (y / Real.sqrt n) - 1)) atTop
      (𝓝 (-(y ^ 2 / 2))) := by
    have h := ((tendsto_sqrt_mul_sin_div y).pow 2).const_mul (-2 : ℝ)
    have hlim : (-2 : ℝ) * (y / 2) ^ 2 = -(y ^ 2 / 2) := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : Real.cos (y / Real.sqrt n) - 1 = -2 * (Real.sin (y / (2 * Real.sqrt n))) ^ 2 := by
      have := Real.cos_two_mul' (y / (2 * Real.sqrt n))
      rw [show 2 * (y / (2 * Real.sqrt n)) = y / Real.sqrt n by ring] at this
      have hsq := Real.sin_sq_add_cos_sq (y / (2 * Real.sqrt n))
      linarith
    rw [hcos, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have him : Tendsto (fun n : ℕ => (n : ℝ) * (Real.sin (y / Real.sqrt n) - y / Real.sqrt n))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ => |y| ^ 3 / (6 * Real.sqrt n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => 6 * Real.sqrt n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |Real.sin (y / Real.sqrt n) - y / Real.sqrt n|
        ≤ (n : ℝ) * (|y / Real.sqrt n| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube _) (Nat.cast_nonneg n)
      _ = |y| ^ 3 / (6 * Real.sqrt n) := by
            rw [abs_div, abs_of_pos hpos, div_pow]
            have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            have h3 : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by rw [pow_succ', hsq, mul_comm]
            rw [h3]
            field_simp [hpos.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne')]
  have hcomb : Tendsto (fun n : ℕ =>
      (((n : ℝ) * (Real.cos (y / Real.sqrt n) - 1) : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) * (Real.sin (y / Real.sqrt n) - y / Real.sqrt n) : ℝ) : ℂ))
      atTop (𝓝 (((-(y ^ 2 / 2) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp him))
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hcomb
  refine hcomb.congr fun n => ?_
  rw [mul_comm Complex.I ((y / Real.sqrt n : ℝ) : ℂ), Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast]
  ring

private lemma tendsto_inv_natCast_complex :
    Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun n => by simp

private lemma tendsto_pow_sub_one_exp {w : ℕ → ℂ} {L : ℂ}
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + w n) ^ (n - 1)) atTop (𝓝 (Complex.exp L)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hw
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hlog : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) * Complex.log (1 + w n)) atTop (𝓝 L) := by
    have hderiv : HasDerivAt Complex.log 1 1 := by
      simpa using Complex.hasDerivAt_log (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num)
    have hslope : Tendsto (fun z : ℂ => if z = 0 then (1 : ℂ) else Complex.log (1 + z) / z)
        (𝓝 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 := hderiv.tendsto_slope_zero
      rw [Metric.tendsto_nhds] at h0
      have hmem := eventually_nhdsWithin_iff.mp (h0 ε hε)
      filter_upwards [hmem] with z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [hε]
      · rw [if_neg hz0]
        simpa [smul_eq_mul, div_eq_inv_mul, add_comm] using hz hz0
    have hq : Tendsto (fun n : ℕ => if w n = 0 then (1 : ℂ) else Complex.log (1 + w n) / w n)
        atTop (𝓝 1) := hslope.comp hw0
    have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) - ((n : ℂ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_natCast_complex
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0, one_div]
    have hprod := (hratio.mul hw).mul hq
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hwz : w n = 0
    · simp [hwz]
    · rw [if_neg hwz]
      field_simp [hn0, hwz]
  have hexp := (Complex.continuous_exp.continuousAt.tendsto).comp hlog
  refine hexp.congr' ?_
  have hne : ∀ᶠ n : ℕ in atTop, 1 + w n ≠ 0 := by
    have h1 : Tendsto (fun n : ℕ => 1 + w n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hw0
    exact h1.eventually_ne one_ne_zero
  filter_upwards [hne] with n hn
  change Complex.exp (((n - 1 : ℕ) : ℂ) * Complex.log (1 + w n)) = (1 + w n) ^ (n - 1)
  rw [Complex.exp_nat_mul, Complex.exp_log hn]

private lemma tendsto_finset_prod_expansion {ι : Type*} (s : Finset ι)
    (a L : ι → ℂ) (b : ι → ℕ → ℂ)
    (hb : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      ((∏ i ∈ s, (1 + a i / (Real.sqrt n : ℂ) + b i n)) - 1 -
        (∑ i ∈ s, a i) / (Real.sqrt n : ℂ)))
      atTop (𝓝 ((∑ i ∈ s, L i) + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert k s hk ih =>
    have hbk : Tendsto (fun n : ℕ => (n : ℂ) * b k n) atTop (𝓝 (L k)) :=
      hb k (mem_insert_self k s)
    have hbs : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) :=
      fun i hi => hb i (mem_insert_of_mem hi)
    have hih := ih hbs
    set A : ℂ := ∑ i ∈ s, a i
    set R : ℕ → ℂ := fun n =>
      (∏ i ∈ s, (1 + a i / (Real.sqrt n : ℂ) + b i n)) - 1 - A / (Real.sqrt n : ℂ)
    set RL : ℂ := (∑ i ∈ s, L i) + (A ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2
    have hinv_sqrt : Tendsto (fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun n => by simp
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have hmul := tendsto_inv_natCast_complex.mul hih
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [R]
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    have hcomb : Tendsto (fun n : ℕ =>
        (n : ℂ) * b k n + (n : ℂ) * R n + a k * A +
          a k * ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((Real.sqrt n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n)
        atTop (𝓝 (L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0)) := by
      refine (((((hbk.add hih).add tendsto_const_nhds).add
        ((tendsto_const_nhds.mul hinv_sqrt).mul hih)).add
        (hbk.mul (tendsto_const_nhds.mul hinv_sqrt))).add
        (hbk.mul hR0))
    have hlim_eq : L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0 =
        (∑ i ∈ insert k s, L i) +
          ((∑ i ∈ insert k s, a i) ^ 2 - ∑ i ∈ insert k s, (a i) ^ 2) / 2 := by
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk]
      dsimp only [RL, A]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    have hsq0 : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    have hP : ∏ i ∈ s, (1 + a i / ((Real.sqrt n : ℝ) : ℂ) + b i n) =
        1 + A / ((Real.sqrt n : ℝ) : ℂ) + R n := by
      dsimp only [R]; ring
    rw [hP]
    have hdiv : (n : ℂ) * (a k / ((Real.sqrt n : ℝ) : ℂ) * (A / ((Real.sqrt n : ℝ) : ℂ))) =
        a k * A := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)
      rw [div_mul_div_comm, ← sq, hsq, mul_div_cancel₀ _ hn0]
    have h1 : (n : ℂ) * ((1 + a k / ((Real.sqrt n : ℝ) : ℂ) + b k n) *
          (1 + A / ((Real.sqrt n : ℝ) : ℂ) + R n) - 1 -
          (a k + A) / ((Real.sqrt n : ℝ) : ℂ)) =
        (n : ℂ) * b k n + (n : ℂ) * R n +
          (n : ℂ) * (a k / ((Real.sqrt n : ℝ) : ℂ) * (A / ((Real.sqrt n : ℝ) : ℂ))) +
          a k * ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((Real.sqrt n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n := by
      simp only [div_eq_mul_inv]
      ring
    rw [h1, hdiv]

private lemma BB_shift (d : ℕ) (x : Fin d → ℝ) :
    BB d x = ((∑ i : Fin (d + 1), Complex.exp (Complex.I * (yy d x i : ℂ))) /
      ((d + 1 : ℕ) : ℂ)) ^ (d + 1) := by
  unfold BB SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      Complex.exp (Complex.I * (ang d x i : ℂ)) =
        Complex.exp (Complex.I * (mu d x : ℂ)) * Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum : (∑ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      Complex.exp (Complex.I * (mu d x : ℂ)) *
        ∑ i : Fin (d + 1), Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => hshift i
  have hprod : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    have h1 : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
        Complex.exp (∑ i : Fin (d + 1), Complex.I * (ang d x i : ℂ)) := by
      rw [Complex.exp_sum]
    rw [h1, ← Finset.mul_sum, ← Complex.exp_nat_mul]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd]
  rw [hsum, hprod, mul_div_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]

private lemma QQ_shift (d : ℕ) (x : Fin d → ℝ) :
    QQ d x = ∏ i : Fin (d + 1),
      (((∑ j : Fin (d + 1), Complex.exp (Complex.I * (yy d x j : ℂ))) +
        Complex.exp (Complex.I * (yy d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
  unfold QQ SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      Complex.exp (Complex.I * (ang d x i : ℂ)) =
        Complex.exp (Complex.I * (mu d x : ℂ)) * Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum : (∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) =
      Complex.exp (Complex.I * (mu d x : ℂ)) *
        ∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => hshift j
  have hprod : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.exp_nat_mul]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd]
  rw [hprod]
  have hnum : (∏ i : Fin (d + 1),
      ((∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) +
        Complex.exp (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) *
        ∏ i : Fin (d + 1),
          (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
    have hfac : ∀ i : Fin (d + 1),
        ((∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) +
          Complex.exp (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ) =
        Complex.exp (Complex.I * (mu d x : ℂ)) *
          (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
      intro i; rw [hsum, hshift i, ← mul_add, mul_div_assoc]
    calc
      _ = ∏ i : Fin (d + 1), (Complex.exp (Complex.I * (mu d x : ℂ)) *
            (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
              Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ))) :=
          Finset.prod_congr rfl fun i _ => hfac i
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]

private lemma tendsto_BB_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((Real.sqrt n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    Complex.exp (Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let s : ℕ → ℂ := fun n => (∑ i : Fin (d + 1), r i n) / ((d + 1 : ℕ) : ℂ)
  have hs : Tendsto (fun n : ℕ => (n : ℂ) * s n) atTop (𝓝 (-(VV d u : ℂ) / 2)) := by
    have hsum := tendsto_finsetSum univ (fun i _ => hr i)
    have hdiv := hsum.div_const ((d + 1 : ℕ) : ℂ)
    have hlim : (∑ i : Fin (d + 1), ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 1 : ℕ) : ℂ) =
        -(VV d u : ℂ) / 2 := by
      unfold VV
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_natCast, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [s]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hs
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  let w : ℕ → ℂ := fun n => (1 + s n) ^ (d + 1) - 1
  have hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop
      (𝓝 (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ))) := by
    have hgeom : ∀ n : ℕ, (n : ℂ) * w n =
        ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by
      intro n
      dsimp only [w]
      have h := geom_sum_mul (1 + s n) (d + 1)
      have h1 : (1 + s n) - 1 = s n := by ring
      rw [h1] at h
      calc
        (n : ℂ) * ((1 + s n) ^ (d + 1) - 1) = (n : ℂ) * ((∑ j ∈ range (d + 1), (1 + s n) ^ j) * s n) := by
            rw [h]
        _ = ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by ring
    simp_rw [hgeom]
    have hsum1 : Tendsto (fun n : ℕ => ∑ j ∈ range (d + 1), (1 + s n) ^ j) atTop
        (𝓝 ((d + 1 : ℕ) : ℂ)) := by
      have h := tendsto_finsetSum (range (d + 1)) fun j _ =>
        ((tendsto_const_nhds (x := (1 : ℂ))).add hs0).pow j
      simpa using h
    have hmul := hs.mul hsum1
    have hlim : (-(VV d u : ℂ) / 2) * ((d + 1 : ℕ) : ℂ) =
        -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by ring
    rwa [hlim] at hmul
  have hpow := tendsto_pow_sub_one_exp hw
  refine hpow.congr fun n => ?_
  have hBB : BB d ((Real.sqrt n)⁻¹ • u) = 1 + w n := by
    rw [BB_shift]
    dsimp only [w]
    rw [add_sub_cancel]
    congr 1
    have hsum_y : ∑ i : Fin (d + 1), Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) = 0 := by
      have : ∀ i : Fin (d + 1),
          Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) =
            (Complex.I / (Real.sqrt n : ℂ)) * (yy d u i : ℂ) := by
        intro i; push_cast; ring
      simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy, Complex.ofReal_zero, mul_zero]
    have hsum_e : (∑ i : Fin (d + 1), Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) i : ℂ))) =
        ((d + 1 : ℕ) : ℂ) + ∑ i : Fin (d + 1), r i n := by
      have he : ∀ i : Fin (d + 1),
          Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) i : ℂ)) =
            1 + Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) + r i n := by
        intro i
        rw [yy_smul, inv_mul_eq_div]
        dsimp only [r]; ring
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_y, add_zero]
    rw [hsum_e, add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
  rw [hBB]

private lemma tendsto_QQ_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => QQ d ((Real.sqrt n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    Complex.exp (Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let a : Fin (d + 1) → ℂ := fun i => Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)
  let b : Fin (d + 1) → ℕ → ℂ := fun i n =>
    ((∑ j : Fin (d + 1), r j n) + r i n) / ((d + 2 : ℕ) : ℂ)
  let L : Fin (d + 1) → ℂ := fun i =>
    (-(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) + (yy d u i : ℂ) ^ 2)) / (2 * ((d + 2 : ℕ) : ℂ))
  have hb : ∀ i ∈ (univ : Finset (Fin (d + 1))),
      Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) := by
    intro i _
    have hsum := (tendsto_finsetSum univ (fun j _ => hr j)).add (hr i)
    have hdiv := hsum.div_const ((d + 2 : ℕ) : ℂ)
    have hlim : ((∑ j : Fin (d + 1), ((-(yy d u j ^ 2 / 2) : ℝ) : ℂ)) +
        ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 2 : ℕ) : ℂ) = L i := by
      dsimp only [L]
      unfold VV
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hd2 : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_natCast, Finset.sum_neg_distrib, ← Finset.sum_div]
      field_simp [hd1, hd2]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [b]
    rw [← Finset.mul_sum, ← mul_add, mul_div_assoc]
  have hexp_prod := tendsto_finset_prod_expansion (univ : Finset (Fin (d + 1))) a L b hb
  have hsum_a : ∑ i : Fin (d + 1), a i = 0 := by
    dsimp only [a]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy,
      Complex.ofReal_zero, mul_zero, zero_div]
  simp only [hsum_a, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hexp_prod
  have hlim_eq : (∑ i : Fin (d + 1), L i) + (-(∑ i : Fin (d + 1), (a i) ^ 2)) / 2 =
      -(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ) := by
    have hsum_yy2 : ∑ i : Fin (d + 1), (yy d u i : ℂ) ^ 2 = ((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) := by
      unfold VV
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      push_cast
      rw [mul_div_cancel₀ _ hd1]
    have hsumL : ∑ i : Fin (d + 1), L i = -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by
      dsimp only [L]
      rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_yy2]
      have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
      push_cast
      field_simp [hd2]
      ring
    have hsuma2 : ∑ i : Fin (d + 1), (a i) ^ 2 =
        -(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ)) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
      dsimp only [a]
      have hterm : ∀ i : Fin (d + 1),
          (Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)) ^ 2 =
            -((yy d u i : ℂ) ^ 2) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
        intro i; rw [div_pow, mul_pow, Complex.I_sq]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib, hsum_yy2]
    rw [hsumL, hsuma2]
    have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
    push_cast
    field_simp [hd2]
    ring
  rw [hlim_eq] at hexp_prod
  have hpow := tendsto_pow_sub_one_exp hexp_prod
  refine hpow.congr fun n => ?_
  congr 1
  rw [add_sub_cancel, QQ_shift]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsum_y : ∑ j : Fin (d + 1), Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) = 0 := by
    have : ∀ j : Fin (d + 1),
        Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) =
          (Complex.I / (Real.sqrt n : ℂ)) * (yy d u j : ℂ) := by
      intro j; push_cast; ring
    simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy, Complex.ofReal_zero, mul_zero]
  have he : ∀ j : Fin (d + 1),
      Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) j : ℂ)) =
        1 + Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) + r j n := by
    intro j
    rw [yy_smul, inv_mul_eq_div]
    dsimp only [r]; ring
  rw [he i]
  have hsum_e : (∑ j : Fin (d + 1), Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) j : ℂ))) =
      ((d + 1 : ℕ) : ℂ) + ∑ j : Fin (d + 1), r j n := by
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_y, add_zero]
  rw [hsum_e]
  dsimp only [a, b]
  have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  have hterm_a : Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ) / (Real.sqrt n : ℂ) =
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) / ((d : ℂ) + 2) := by
    push_cast; ring
  rw [hterm_a]
  push_cast
  field_simp [hd2]
  ring

private lemma tendsto_WW_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u))
      atTop (𝓝 (W0 d u)) := by
  have hfac : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      Tendsto (fun n : ℕ => Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i -
        zz d ((Real.sqrt n)⁻¹ • u) j‖) atTop (𝓝 |ang d u i - ang d u j|) := by
    intro i j _
    have h := ((tendsto_sqrt_mul_sin_div (ang d u i - ang d u j)).abs).const_mul (2 : ℝ)
    have hlim : 2 * |(ang d u i - ang d u j) / 2| = |ang d u i - ang d u j| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hlim] at h
    refine h.congr fun n => ?_
    unfold zz
    rw [norm_exp_I_sub_exp_I, ang_smul, ang_smul, ← mul_sub, inv_mul_eq_div, div_div, mul_comm (Real.sqrt n) 2,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
    ring
  have hprod : Tendsto (fun n : ℕ => ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i,
      (Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖))
      atTop (𝓝 (W0 d u)) := by
    unfold W0
    exact tendsto_finsetProd univ fun i _ => tendsto_finsetProd (univ.erase i) fun j hj => hfac i j hj
  refine hprod.congr fun n => ?_
  unfold WW
  have h1 : ∀ i : Fin (d + 1),
      (∏ j ∈ univ.erase i, (Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖)) =
      (Real.sqrt n) ^ d * ∏ j ∈ univ.erase i, ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖ := by
    intro i
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d (d + 1)]

private lemma tendsto_BB_zero (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((Real.sqrt n)⁻¹ • u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmul : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • u) atTop (𝓝 (0 : Fin d → ℝ)) := by
    simpa using hinv.smul_const u
  have hcont : Continuous (BB d) := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hzz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hang i)))
    unfold BB SS ZZ
    refine Continuous.div ?_ (continuous_finsetProd _ fun i _ => hzz i) ?_
    · exact (((continuous_finsetSum _ fun i _ => hzz i).div_const _).pow (d + 1))
    · intro x
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
  have hBB0 : BB d 0 = 1 := by
    unfold BB SS ZZ zz ang
    have h0 : ∀ i : Fin (d + 1), Complex.exp (Complex.I * ((Fin.cases (0 : ℝ) (0 : Fin d → ℝ) i : ℝ) : ℂ)) = 1 := by
      intro i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hd1, one_pow, Finset.prod_const, div_one]
  rw [← hBB0]
  exact hcont.continuousAt.tendsto.comp hsmul

private lemma tendsto_scaled_Jint (d : ℕ) (b : Bool) :
    let α : ℝ := if b then ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 else 1
    Tendsto (fun n : ℕ =>
      (Real.sqrt n) ^ (d * (d + 2)) *
        ∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
          WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)
      atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
  intro α
  let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  let bound : (Fin d → ℝ) → ℝ := fun u => W0 d u * Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2)
  have hbound_int : Integrable bound volume := integrable_W0_exp_sum_sq d (c / 4) (by positivity)
  let F : ℕ → (Fin d → ℝ) → ℝ := fun n u =>
    if n < 2 then 0 else
      Set.indicator {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n}
        (fun u => (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u) *
          (BB d ((Real.sqrt n)⁻¹ • u) *
            (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re) u
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn : n < 2
    · simp only [F, if_pos hn]; exact aestronglyMeasurable_const
    · simp only [F, if_neg hn]
      have hset : MeasurableSet {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} := by
        have : {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} =
            ⋂ i : Fin d, {u : Fin d → ℝ | |u i| ≤ Real.pi * Real.sqrt n} := by
          ext u; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
      have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_ang i)))
      have hcont_WW : Continuous (WW d) :=
        continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hcont_zz i).sub (hcont_zz j)).norm
      have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
      have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
        Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
      have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
      have hcont_BB : Continuous (BB d) :=
        ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
      have hcont_QQ : Continuous (QQ d) :=
        (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
      have hcont_inner : Continuous (fun u : Fin d → ℝ =>
          (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u) *
            (BB d ((Real.sqrt n)⁻¹ • u) *
              (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re) := by
        have hsc : Continuous (fun u : Fin d → ℝ => (Real.sqrt n)⁻¹ • u) := continuous_const_smul _
        refine (continuous_const.mul (hcont_WW.comp hsc)).mul ?_
        refine Complex.continuous_re.comp ((hcont_BB.comp hsc).mul ?_)
        cases b
        · exact (hcont_BB.comp hsc).pow (n - 1)
        · exact (hcont_QQ.comp hsc).pow (n - 1)
      exact hcont_inner.aestronglyMeasurable.indicator hset
  have hF_bd : ∀ n : ℕ, ∀ᵐ u : Fin d → ℝ ∂volume, ‖F n u‖ ≤ bound u := by
    intro n
    filter_upwards with u
    by_cases hn : n < 2
    · simp only [F, if_pos hn, norm_zero]
      exact mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
    · simp only [F, if_neg hn]
      by_cases hu : ∀ i, |u i| ≤ Real.pi * Real.sqrt n
      · rw [Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu)]
        have hn1 : 1 ≤ n := by omega
        have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
        set x : Fin d → ℝ := (Real.sqrt n)⁻¹ • u
        have hx : ∀ i, |x i| ≤ Real.pi := by
          intro i
          simp only [x, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
          rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
          exact hu i
        have hW : (Real.sqrt n) ^ ((d + 1) * d) * WW d x ≤ W0 d u := by
          calc
            (Real.sqrt n) ^ ((d + 1) * d) * WW d x
              ≤ (Real.sqrt n) ^ ((d + 1) * d) * W0 d x :=
                  mul_le_mul_of_nonneg_left (WW_le_W0 d x) (by positivity)
            _ = (Real.sqrt n) ^ ((d + 1) * d) * (|(Real.sqrt n)⁻¹| ^ ((d + 1) * d) * W0 d u) := by
                  rw [W0_smul]
            _ = W0 d u := by
                  rw [abs_of_pos (inv_pos.mpr hsq_pos), inv_pow, ← mul_assoc,
                    mul_inv_cancel₀ (pow_ne_zero _ hsq_pos.ne'), one_mul]
        have hBQ := norm_BB_and_QQ_le_exp d x hx
        have hbase : ‖if b then QQ d x else BB d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
          cases b
          · exact hBQ.1
          · exact hBQ.2
        have hsum_x : ∑ m : Fin d, (x m) ^ 2 = (∑ m : Fin d, (u m) ^ 2) / (n : ℝ) := by
          have hterm : ∀ m : Fin d, (x m) ^ 2 = (u m) ^ 2 / (n : ℝ) := by
            intro m
            simp only [x, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
              div_eq_inv_mul]
          simp_rw [hterm, ← Finset.sum_div]
        have hre_bd : |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re| ≤
            Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
          calc
            |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re|
              ≤ ‖BB d x * (if b then QQ d x else BB d x) ^ (n - 1)‖ := Complex.abs_re_le_norm _
            _ = ‖BB d x‖ * ‖if b then QQ d x else BB d x‖ ^ (n - 1) := by rw [norm_mul, norm_pow]
            _ ≤ 1 * (Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2)) ^ (n - 1) :=
                  mul_le_mul (norm_BB_le_one d x)
                    (pow_le_pow_left₀ (norm_nonneg _) hbase (n - 1)) (by positivity) (by norm_num)
            _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ)))) := by
                  rw [one_mul, ← Real.exp_nat_mul, hsum_x]
            _ ≤ Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
                  apply Real.exp_le_exp.mpr
                  have hr_nn : 0 ≤ ∑ m : Fin d, (u m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
                  have hhalf : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
                    rw [Nat.cast_sub hn1, Nat.cast_one, le_div_iff₀ (by linarith)]
                    linarith
                  have hlhs : ((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ))) =
                      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (c / 2 * ∑ m : Fin d, (u m) ^ 2) := by ring
                  rw [hlhs]
                  nlinarith [mul_nonneg (show 0 ≤ c / 2 by positivity) hr_nn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (WW_nonneg d x))]
        exact mul_le_mul hW hre_bd (abs_nonneg _) (W0_nonneg d u)
      · rw [Set.indicator_of_notMem (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu), norm_zero]
        exact mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ u : Fin d → ℝ ∂volume,
      Tendsto (fun n => F n u) atTop
        (𝓝 (W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
    filter_upwards with u
    have hpow_lim : Tendsto (fun n : ℕ =>
        (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1))
        atTop (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ)))) := by
      cases b
      · simpa [α] using tendsto_BB_scaled d u
      · simpa [α] using tendsto_QQ_scaled d u
    have hre_lim : Tendsto (fun n : ℕ =>
        (BB d ((Real.sqrt n)⁻¹ • u) *
          (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re)
        atTop (𝓝 (Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
      have hmul := (tendsto_BB_zero d u).mul hpow_lim
      rw [one_mul] at hmul
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hmul
      have hval : (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ))).re =
          Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u) := by
        have harg : -(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ) =
            ((-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
      rwa [hval] at hre
    have hprod := (tendsto_WW_scaled d u).mul hre_lim
    refine hprod.congr' ?_
    have hev_in : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, |u i| ≤ Real.pi * Real.sqrt n := by
      have hall : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, |u i| ≤ Real.pi * Real.sqrt n := by
        intro i
        have htop : Tendsto (fun n : ℕ => Real.pi * Real.sqrt n) atTop atTop :=
          Tendsto.const_mul_atTop Real.pi_pos
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        exact htop.eventually_ge_atTop |u i|
      exact Filter.eventually_all.mpr hall
    filter_upwards [eventually_ge_atTop 2, hev_in] with n hn hin
    simp only [F, if_neg (show ¬n < 2 by omega),
      Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hin)]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hset_x : MeasurableSet {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
    have : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        ⋂ i : Fin d, {x : Fin d → ℝ | |x i| ≤ Real.pi} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
  have hmeas_g : AEStronglyMeasurable
      (Set.indicator {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}
        (fun x => WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)) volume := by
    have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_ang i)))
    have hcont_WW : Continuous (WW d) :=
      continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hcont_zz i).sub (hcont_zz j)).norm
    have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
    have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
      Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
    have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
    have hcont_BB : Continuous (BB d) :=
      ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
    have hcont_QQ : Continuous (QQ d) :=
      (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
    have hcont_g : Continuous (fun x : Fin d → ℝ =>
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) := by
      refine hcont_WW.mul (Complex.continuous_re.comp (hcont_BB.mul ?_))
      cases b
      · exact hcont_BB.pow (n - 1)
      · exact hcont_QQ.pow (n - 1)
    exact hcont_g.aestronglyMeasurable.indicator hset_x
  rw [← MeasureTheory.integral_indicator hset_x,
    integral_comp_smul_pi d (Real.sqrt n)⁻¹ (inv_pos.mpr hsq_pos) _ hmeas_g]
  have hpow_split : (Real.sqrt n) ^ (d * (d + 2)) * ((Real.sqrt n)⁻¹) ^ d =
      (Real.sqrt n) ^ ((d + 1) * d) := by
    rw [show d * (d + 2) = (d + 1) * d + d by ring, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hsq_pos.ne'), mul_one]
  rw [← mul_assoc, hpow_split, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [F, if_neg (show ¬n < 2 by omega)]
  have hiff : (∀ i : Fin d, |((Real.sqrt n)⁻¹ • u) i| ≤ Real.pi) ↔
      (∀ i : Fin d, |u i| ≤ Real.pi * Real.sqrt n) := by
    refine forall_congr' fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
    rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
  by_cases hu : ∀ i, |u i| ≤ Real.pi * Real.sqrt n
  · rw [Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu),
      Set.indicator_of_mem (show ((Real.sqrt n)⁻¹ • u) ∈ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from hiff.mpr hu)]; ring
  · rw [Set.indicator_of_notMem (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu),
      Set.indicator_of_notMem (show ((Real.sqrt n)⁻¹ • u) ∉ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from mt hiff.mp hu),
      mul_zero]

private theorem gaussian_comparison_generic (d : ℕ) :
    let α : ℝ := ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2
    let I (n : ℕ) (b : Bool) : ℝ :=
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) /
        (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d)
    Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt α) ^ (d * (d + 2)))) := by
  intro α I
  have hα_pos : 0 < α := by positivity
  have ht := tendsto_scaled_Jint d true
  have hf := tendsto_scaled_Jint d false
  simp only [↓reduceIte] at ht
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hf
  set C0 : ℝ := ∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * VV d u)
  have hC0_pos : 0 < C0 := integral_W0_exp_VV_pos d (((d + 1 : ℕ) : ℝ) / 2) (by positivity)
  have hC1 : (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)) =
      (1 / (Real.sqrt α) ^ (d * (d + 2))) * C0 := by
    let g : (Fin d → ℝ) → ℝ := fun u =>
      W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)
    have hg_int : Integrable g volume := by
      have : g = fun u => W0 d u * Real.exp (-((((d + 1 : ℕ) : ℝ) / 2 * α)) * VV d u) := by
        ext u; dsimp only [g]; congr 1; congr 1; ring
      rw [this]
      exact integrable_W0_exp_VV d (((d + 1 : ℕ) : ℝ) / 2 * α) (by positivity)
    rw [integral_comp_smul_pi d (Real.sqrt α)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)) g
      hg_int.aestronglyMeasurable]
    have hscale : ∀ v : Fin d → ℝ,
        g ((Real.sqrt α)⁻¹ • v) =
          ((Real.sqrt α)⁻¹) ^ ((d + 1) * d) *
            (W0 d v * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * VV d v)) := by
      intro v
      dsimp only [g]
      rw [W0_smul, VV_smul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hα_pos))]
      simp only [inv_pow, Real.sq_sqrt hα_pos.le]
      have hcancel : -(((d + 1 : ℕ) : ℝ) / 2) * α * (α⁻¹ * VV d v) =
          -(((d + 1 : ℕ) : ℝ) / 2) * VV d v := by
        field_simp [hα_pos.ne']
      rw [hcancel]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← pow_add, show d + (d + 1) * d = d * (d + 2) by ring, inv_pow, one_div]
  change Tendsto _ atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) at ht
  rw [hC1] at ht
  have hdiv := ht.div hf hC0_pos.ne'
  rw [mul_div_cancel_right₀ _ hC0_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d) ≠ 0 := by positivity
  have hsq : (Real.sqrt n) ^ (d * (d + 2)) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  dsimp only [I]
  simp only [Pi.div_apply, Bool.false_eq_true, ↓reduceIte]
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hsq]

end GenericGaussian

theorem oeis_a227597_case2Proof : OMA.R_oeis_a227597_R1.H2 := by
  have h := gaussian_comparison_generic 5
  have hα : ((5 + 1 : ℕ) * (5 + 3 : ℕ) : ℝ) / ((5 + 2 : ℕ) : ℝ) ^ 2 = (48 / 49 : ℝ) := by norm_num
  have hexp : 5 * (5 + 2) = 35 := by norm_num
  dsimp only at h
  rw [hα, hexp] at h
  unfold OMA.R_oeis_a227597_R1.H2
  refine h.congr' ?_
  filter_upwards with n
  dsimp only [WW, BB, QQ, SS, ZZ, zz, ang]
  norm_num

end OMACombCase2


theorem OMA.solution : type_of% @OMA.S_oeis_a227597.main :=
  OMA.R_oeis_a227597_R1.main OMACombCase1.oeis_a227597_case1Proof OMACombCase2.oeis_a227597_case2Proof
