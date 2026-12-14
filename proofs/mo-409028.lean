import OMAStatements.S_mo_409028

open OMA.S_mo_409028

namespace OMA.P_mo_409028

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]

private lemma prod_exp_sum {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) :
    ∏ j ∈ s, ((Real.cos (θ j) : ℂ) + Complex.I * (Real.sin (θ j) : ℂ)) =
      Complex.exp (Complex.I * ((∑ j ∈ s, θ j : ℝ) : ℂ)) := by
  have h1 : ∀ j ∈ s, ((Real.cos (θ j) : ℂ) + Complex.I * (Real.sin (θ j) : ℂ)) =
      Complex.exp (Complex.I * (θ j : ℂ)) := fun j _ => (exp_I_mul_real (θ j)).symm
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]

private lemma prod_expand {N : ℕ} (θ : Fin N → ℝ) :
    ∏ j : Fin N, (Complex.I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
      ∑ A : Finset (Fin N), Complex.I ^ A.card * (P θ A : ℂ) := by
  rw [Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := Finset.powerset_univ
  rw [hpow]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hcompl : (Finset.univ : Finset (Fin N)) \ A = Aᶜ := by
    ext x; simp
  rw [hcompl, P]
  push_cast
  ring

private lemma sum_card_mul_expand {N : ℕ} (θ : Fin N → ℝ) :
    ∑ A : Finset (Fin N), (A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ) =
      ∑ k : Fin N, (Complex.I * (Real.sin (θ k) : ℂ)) *
        ∏ j ∈ Finset.univ.erase k, (Complex.I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) := by
  have h1 : ∀ A : Finset (Fin N),
      (A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ) =
        ∑ k ∈ A, Complex.I ^ A.card * (P θ A : ℂ) := by
    intro A
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  simp_rw [h1]
  trans ∑ A : Finset (Fin N), ∑ k : Fin N,
      if k ∈ A then Complex.I ^ A.card * (P θ A : ℂ) else 0
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_add, Finset.mul_sum]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun A hA => A.erase k) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, Finset.mem_univ x⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
    have := congr_arg (insert k) heq
    rwa [Finset.insert_erase hA₁, Finset.insert_erase hA₂] at this
  · intro B hB
    rw [Finset.mem_powerset] at hB
    refine ⟨insert k B, ?_, ?_⟩
    · simp
    · have hk : k ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
      exact Finset.erase_insert hk
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    have hcard : A.card = (A.erase k).card + 1 := (Finset.card_erase_add_one hA).symm
    have hsin : (∏ j ∈ A, (Real.sin (θ j) : ℂ)) =
        (Real.sin (θ k) : ℂ) * ∏ j ∈ A.erase k, (Real.sin (θ j) : ℂ) :=
      (Finset.mul_prod_erase A (fun j => (Real.sin (θ j) : ℂ)) hA).symm
    have hdiff : (Finset.univ.erase k) \ (A.erase k) = Aᶜ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
      constructor
      · rintro ⟨hxk, hnot⟩ hxA
        exact hnot ⟨hxk, hxA⟩
      · intro hxA
        refine ⟨?_, fun h => hxA h.2⟩
        rintro rfl
        exact hxA hA
    rw [Finset.prod_mul_distrib, Finset.prod_const, hdiff, P]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod]
    rw [hcard, pow_succ, hsin]
    ring

private lemma prod_erase_eq {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ i, θ i = Real.pi) (k : Fin N) :
    ∏ j ∈ Finset.univ.erase k, (Complex.I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
      -(Real.cos (θ k) : ℂ) + Complex.I * (Real.sin (θ k) : ℂ) := by
  have hcomm : ∀ j ∈ Finset.univ.erase k,
      Complex.I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ) =
        (Real.cos (θ j) : ℂ) + Complex.I * (Real.sin (θ j) : ℂ) := fun j _ => add_comm _ _
  rw [Finset.prod_congr rfl hcomm, prod_exp_sum]
  have hsum_erase : ∑ j ∈ Finset.univ.erase k, θ j = Real.pi - θ k := by
    have := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ k)
    linarith
  rw [hsum_erase, exp_I_mul_real]
  simp [Real.cos_pi_sub, Real.sin_pi_sub]

private lemma I_pow_re (n : ℕ) :
    (Complex.I ^ n).re = if Even n then (-1 : ℝ) ^ (n / 2) else 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [if_pos hev]
    have h2 : m + m = 2 * m := (two_mul m).symm
    rw [h2, pow_mul, Complex.I_sq, Nat.mul_div_right m (by omega)]
    norm_cast
  · have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    rw [if_neg hodd, pow_succ, pow_mul, Complex.I_sq]
    have hneg : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by norm_cast
    rw [hneg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma I_pow_im (n : ℕ) :
    (Complex.I ^ n).im = if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨m, rfl⟩
    rw [if_neg hnot]
    have h2 : m + m = 2 * m := (two_mul m).symm
    rw [h2, pow_mul, Complex.I_sq]
    have hneg : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by norm_cast
    rw [hneg, Complex.ofReal_im]
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [if_pos hodd, pow_succ, pow_mul, Complex.I_sq]
    have hsub : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hsub]
    have hneg : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by norm_cast
    rw [hneg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

end OMA.P_mo_409028

theorem OMA.solution : type_of% @OMA.S_mo_409028.main := by
  intro N θ hsum
  have hG1 : ∑ A : Finset (Fin N), Complex.I ^ A.card * (P θ A : ℂ) = -1 := by
    rw [← OMA.P_mo_409028.prod_expand]
    have hcomm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Complex.I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ) =
          (Real.cos (θ j) : ℂ) + Complex.I * (Real.sin (θ j) : ℂ) := fun j _ => add_comm _ _
    rw [Finset.prod_congr rfl hcomm, OMA.P_mo_409028.prod_exp_sum, hsum, OMA.P_mo_409028.exp_I_mul_real]
    simp
  have hG'1 : ∑ A : Finset (Fin N), (A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ) =
      ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) - Complex.I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)) := by
    rw [OMA.P_mo_409028.sum_card_mul_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OMA.P_mo_409028.prod_erase_eq θ hsum k]
    simp only [Complex.ofReal_mul]
    have hI2 : Complex.I * Complex.I = -1 := by
      rw [← sq, Complex.I_sq]
    linear_combination (Real.sin (θ k) : ℂ) ^ 2 * hI2
  constructor
  · have hdiff : ∑ A : Finset (Fin N), ((A.card : ℂ) - 1) * Complex.I ^ A.card * (P θ A : ℂ) =
        ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) - Complex.I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)) + 1 := by
      have hsplit : ∀ A : Finset (Fin N),
          ((A.card : ℂ) - 1) * Complex.I ^ A.card * (P θ A : ℂ) =
            (A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ) - Complex.I ^ A.card * (P θ A : ℂ) := by
        intro A; ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, hG'1, hG1]
      ring
    have him := congr_arg Complex.im hdiff
    simp only [Complex.im_sum, Complex.add_im, Complex.one_im, add_zero] at him
    have hrhs : ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) -
        Complex.I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)).im =
        -((1 / 2 : ℝ) * ∑ k : Fin N, Real.sin (2 * θ k)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : ((Real.sin (θ k) : ℂ) ^ 2) = (((Real.sin (θ k) ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_pow]
      rw [hsq, Real.sin_two_mul]
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.ofReal_re,
        neg_zero, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      ring
    have hlhs : ∑ A : Finset (Fin N), (((A.card : ℂ) - 1) * Complex.I ^ A.card * (P θ A : ℂ)).im =
        -f3 θ := by
      rw [f3, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin N) => Odd A.card ∧ 3 ≤ A.card)]
      have hzero : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => ¬(Odd A.card ∧ 3 ≤ A.card)),
          (((A.card : ℂ) - 1) * Complex.I ^ A.card * (P θ A : ℂ)).im = 0 := by
        refine Finset.sum_eq_zero fun A hA => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hcast : ((A.card : ℂ) - 1) = (((A.card : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          OMA.P_mo_409028.I_pow_im]
        by_cases hodd : Odd A.card
        · rw [if_pos hodd]
          have hle : ¬ 3 ≤ A.card := fun h => hA ⟨hodd, h⟩
          rcases hodd with ⟨m, hm⟩
          have h1 : A.card = 1 := by omega
          simp [h1]
        · rw [if_neg hodd]
          ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun A hA => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hcast : ((A.card : ℂ) - 1) = (((A.card : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        OMA.P_mo_409028.I_pow_im, if_pos hA.1]
      have hpow : (A.card - 1) / 2 = (A.card - 3) / 2 + 1 := by
        rcases hA.1 with ⟨m, hm⟩
        have := hA.2
        omega
      rw [hpow, pow_succ]
      ring
    rw [hlhs, hrhs] at him
    linarith
  · have hre := congr_arg Complex.re hG'1
    simp only [Complex.re_sum] at hre
    have hrhs : ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) -
        Complex.I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)).re =
        -∑ k : Fin N, Real.sin (θ k) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : ((Real.sin (θ k) : ℂ) ^ 2) = (((Real.sin (θ k) ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_pow]
      rw [hsq]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    have hlhs : ∑ A : Finset (Fin N), ((A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ)).re =
        -f2 θ := by
      rw [f2, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin N) => Even A.card ∧ 2 ≤ A.card)]
      have hzero : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => ¬(Even A.card ∧ 2 ≤ A.card)),
          ((A.card : ℂ) * Complex.I ^ A.card * (P θ A : ℂ)).re = 0 := by
        refine Finset.sum_eq_zero fun A hA => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hcast : (A.card : ℂ) = ((A.card : ℝ) : ℂ) := by norm_cast
        rw [hcast, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          OMA.P_mo_409028.I_pow_re]
        by_cases hev : Even A.card
        · rw [if_pos hev]
          have hle : ¬ 2 ≤ A.card := fun h => hA ⟨hev, h⟩
          rcases hev with ⟨m, hm⟩
          have h0 : A.card = 0 := by omega
          simp [h0]
        · rw [if_neg hev]
          ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun A hA => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hcast : (A.card : ℂ) = ((A.card : ℝ) : ℂ) := by norm_cast
      rw [hcast, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        OMA.P_mo_409028.I_pow_re, if_pos hA.1]
      have hpow : A.card / 2 = (A.card - 2) / 2 + 1 := by
        rcases hA.1 with ⟨m, hm⟩
        have := hA.2
        omega
      rw [hpow, pow_succ]
      ring
    rw [hlhs, hrhs] at hre
    linarith
