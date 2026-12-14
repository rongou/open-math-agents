import OMAStatements.S_mo_28124
import Mathlib

namespace OMA.W209

open Finset OMA.S_mo_28124

theorem gen {m : ℕ} (θ : Fin m → ℝ) (z : ℂ) :
    ∑ n ∈ range (m + 1), (e θ n : ℂ) * z ^ n
      = ∏ i, ((Real.cos (θ i) : ℂ) + z * Real.sin (θ i)) := by
  have h1 : ∏ i, ((Real.cos (θ i) : ℂ) + z * Real.sin (θ i))
      = ∏ i, (z * Real.sin (θ i) + (Real.cos (θ i) : ℂ)) := by
    simp only [add_comm]
  rw [h1, Finset.prod_add, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [e]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_powersetCard] at ht
  rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2]
  ring

theorem cis_eq (x : ℝ) : (Real.cos x : ℂ) + Complex.I * Real.sin x = Complex.exp (x * Complex.I) := by
  rw [Complex.exp_mul_I]; push_cast; ring

theorem gen_I {m : ℕ} (θ : Fin m → ℝ) :
    ∑ n ∈ range (m + 1), (e θ n : ℂ) * Complex.I ^ n
      = Complex.exp ((∑ i, θ i : ℝ) * Complex.I) := by
  rw [gen]
  simp only [cis_eq]
  rw [← Complex.exp_sum]
  push_cast
  rw [Finset.sum_mul]

theorem deriv_id {m : ℕ} (θ : Fin m → ℝ) (z : ℂ) :
    ∑ n ∈ range (m + 1), (n : ℂ) * (e θ n : ℂ) * z ^ n
      = z * ∑ i, (∏ j ∈ univ.erase i, ((Real.cos (θ j) : ℂ) + z * Real.sin (θ j)))
          * Real.sin (θ i) := by
  have hL : HasDerivAt (fun z : ℂ => ∑ n ∈ range (m + 1), (e θ n : ℂ) * z ^ n)
      (∑ n ∈ range (m + 1), (e θ n : ℂ) * ((n : ℂ) * z ^ (n - 1))) z := by
    apply HasDerivAt.fun_sum
    intro n _
    exact (hasDerivAt_pow n z).const_mul _
  have hR : HasDerivAt (fun z : ℂ => ∏ i, ((Real.cos (θ i) : ℂ) + z * Real.sin (θ i)))
      (∑ i, (∏ j ∈ univ.erase i, ((Real.cos (θ j) : ℂ) + z * Real.sin (θ j)))
          • (Real.sin (θ i) : ℂ)) z := by
    apply HasDerivAt.fun_finsetProd
    intro i _
    simpa using ((hasDerivAt_id z).mul_const (Real.sin (θ i) : ℂ)).const_add (Real.cos (θ i) : ℂ)
  have hfun : (fun z : ℂ => ∑ n ∈ range (m + 1), (e θ n : ℂ) * z ^ n)
      = (fun z : ℂ => ∏ i, ((Real.cos (θ i) : ℂ) + z * Real.sin (θ i))) := by
    funext z; exact gen θ z
  rw [hfun] at hL
  have hu := hL.unique hR
  simp only [smul_eq_mul] at hu
  rw [← hu, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

end OMA.W209

namespace OMA.W209

theorem Ipow_even (k : ℕ) : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, Complex.I_sq]

theorem Ipow_odd (k : ℕ) : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
  rw [pow_succ, Ipow_even]

theorem p01 (n : ℕ) (E : ℝ) : (E : ℂ) * Complex.I ^ n =
    ((if Even n then (-1 : ℝ) ^ (n / 2) * E else 0 : ℝ) : ℂ)
      + Complex.I * ((if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) * E else 0 : ℝ) : ℂ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : Even (2 * k) := even_two_mul k
    have h2 : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr h1
    rw [if_pos h1, if_neg h2, Ipow_even, Nat.mul_div_cancel_left k two_pos]
    push_cast; ring
  · have h2 : Odd (2 * k + 1) := odd_two_mul_add_one k
    have h1 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr h2
    rw [if_pos h2, if_neg h1, Ipow_odd, Nat.add_sub_cancel, Nat.mul_div_cancel_left k two_pos]
    push_cast; ring

theorem p23 (n : ℕ) (E : ℝ) : (n : ℂ) * (E : ℂ) * Complex.I ^ n =
    -((if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) * E else 0 : ℝ) : ℂ)
      + Complex.I * (((if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) * E else 0 : ℝ) : ℂ)
        - ((if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) * E else 0 : ℝ) : ℂ)) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : Even (2 * k) := even_two_mul k
    have h2 : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr h1
    rw [if_neg h2, if_neg (show ¬ (Odd (2 * k) ∧ 3 ≤ 2 * k) from fun h => h2 h.1), Ipow_even]
    rcases k with _ | j
    · simp
    · have h3 : Even (2 * (j + 1)) ∧ 2 ≤ 2 * (j + 1) := ⟨h1, by omega⟩
      have h4 : (2 * (j + 1) - 2) / 2 = j := by omega
      rw [if_pos h3, h4]
      push_cast; ring
  · have h2 : Odd (2 * k + 1) := odd_two_mul_add_one k
    rw [if_neg (show ¬ (Even (2 * k + 1) ∧ 2 ≤ 2 * k + 1) from
      fun h => (Nat.not_even_iff_odd.mpr h2) h.1)]
    rw [if_pos h2, Ipow_odd, Nat.add_sub_cancel, Nat.mul_div_cancel_left k two_pos]
    rcases k with _ | j
    · simp; ring
    · have h3 : Odd (2 * (j + 1) + 1) ∧ 3 ≤ 2 * (j + 1) + 1 := ⟨h2, by omega⟩
      have h4 : (2 * (j + 1) + 1 - 3) / 2 = j := by omega
      rw [if_pos h3, h4]
      push_cast; ring

end OMA.W209

namespace OMA.W209

theorem reim {a b c d : ℝ} (h : (a : ℂ) + Complex.I * b = c + Complex.I * d) : a = c ∧ b = d :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

theorem reim2 {a b c x y : ℝ} (h : -(a : ℂ) + Complex.I * ((b : ℂ) - c) = -(x : ℂ) + Complex.I * y) :
    a = x ∧ b - c = y :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

open Finset OMA.S_mo_28124 in
theorem main28124 (m : ℕ) (θ : Fin m → ℝ) :
    f0 θ = Real.cos (∑ i, θ i) ∧ f1 θ = Real.sin (∑ i, θ i) ∧
    ((∑ i, θ i) = Real.pi →
      f2 θ = ∑ i, Real.sin (θ i) ^ 2 ∧ f3 θ = (1 / 2) * ∑ i, Real.sin (2 * θ i)) := by
  have H01 : (f0 θ : ℂ) + Complex.I * (f1 θ : ℂ)
      = (Real.cos (∑ i, θ i) : ℂ) + Complex.I * (Real.sin (∑ i, θ i) : ℂ) := by
    rw [cis_eq, ← gen_I]
    simp only [f0, f1]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [p01 n (e θ n)]
  obtain ⟨h0, h1⟩ := reim H01
  refine ⟨h0, h1, fun hS => ?_⟩
  have H23 : -(f2 θ : ℂ) + Complex.I * ((f1 θ : ℂ) - f3 θ)
      = (-(∑ i, Real.sin (θ i) ^ 2 : ℝ) : ℂ)
        + Complex.I * ((-(∑ i, Real.sin (θ i) * Real.cos (θ i)) : ℝ) : ℂ) := by
    have L : -(f2 θ : ℂ) + Complex.I * ((f1 θ : ℂ) - f3 θ)
        = ∑ n ∈ range (m + 1), (n : ℂ) * (e θ n : ℂ) * Complex.I ^ n := by
      simp only [f1, f2, f3]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [p23 n (e θ n)]
    rw [L, deriv_id]
    have E : ∀ i, (∏ j ∈ univ.erase i, ((Real.cos (θ j) : ℂ) + Complex.I * Real.sin (θ j)))
        = -(Real.cos (θ i) : ℂ) + Complex.I * Real.sin (θ i) := by
      intro i
      simp only [cis_eq]
      rw [← Complex.exp_sum, ← Finset.sum_mul]
      have : ∑ j ∈ univ.erase i, ((θ j : ℝ) : ℂ) = ((Real.pi - θ i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hS]
      rw [this, ← cis_eq, Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast; ring
    simp only [E]
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have key : ∀ i, Complex.I * ((-Complex.cos (θ i : ℂ) + Complex.I * Complex.sin (θ i : ℂ))
        * Complex.sin (θ i : ℂ)) = -(Complex.sin (θ i : ℂ) ^ 2)
          + Complex.I * (-(Complex.sin (θ i : ℂ) * Complex.cos (θ i : ℂ))) := by
      intro i
      linear_combination (Complex.sin (θ i : ℂ) ^ 2) * hI
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  obtain ⟨h2, h3⟩ := reim2 H23
  refine ⟨by linarith, ?_⟩
  rw [hS, Real.sin_pi] at h1
  have : ∑ i, Real.sin (2 * θ i) = 2 * ∑ i, Real.sin (θ i) * Real.cos (θ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.sin_two_mul]; ring
  rw [this]
  linarith

end OMA.W209

theorem OMA.solution : type_of% @OMA.S_mo_28124.main := OMA.W209.main28124

