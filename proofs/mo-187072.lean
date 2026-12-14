import OMAStatements.S_mo_187072

open OMA.S_mo_187072

namespace OMA.P_mo_187072

lemma eI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp

lemma e1 : Complex.exp (2 * Real.pi * Complex.I * ((1:ℕ):ℂ) / ((4:ℕ):ℂ)) = Complex.I := by
  have : 2 * (Real.pi:ℂ) * Complex.I * ((1:ℕ):ℂ) / ((4:ℕ):ℂ) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [this, eI]

lemma e3 : Complex.exp (2 * Real.pi * Complex.I * ((3:ℕ):ℂ) / ((4:ℕ):ℂ)) = -Complex.I := by
  have : 2 * (Real.pi:ℂ) * Complex.I * ((3:ℕ):ℂ) / ((4:ℕ):ℂ)
      = ((3:ℕ):ℂ) * (Real.pi / 2 * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_nat_mul, eI, pow_succ, pow_two, Complex.I_mul_I]; ring

lemma sq_mod4 (m k : ℤ) : (m^2 + k^2) % 4 ≠ 3 := by
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' m <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' k
  · have : (2*a)^2 + (2*b)^2 = 4*(a^2+b^2) := by ring
    rw [this]; generalize a^2+b^2 = X; omega
  · have : (2*a)^2 + (2*b+1)^2 = 4*(a^2+b^2+b)+1 := by ring
    rw [this]; generalize a^2+b^2+b = X; omega
  · have : (2*a+1)^2 + (2*b)^2 = 4*(a^2+b^2+a)+1 := by ring
    rw [this]; generalize a^2+b^2+a = X; omega
  · have : (2*a+1)^2 + (2*b+1)^2 = 4*(a^2+b^2+a+b)+2 := by ring
    rw [this]; generalize a^2+b^2+a+b = X; omega

lemma term (n : ℕ) (h : n % 4 ≠ 3) :
    Complex.I ^ n - (-Complex.I) ^ n = if n % 4 = 1 then 2 * Complex.I else 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n/4, n%4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hm : (4*q+r) % 4 = r := by omega
  have hI' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  rw [hm] at h ⊢
  rw [pow_add, pow_add, pow_mul, pow_mul, Complex.I_pow_four, hI', one_pow,
    one_mul, one_mul]
  interval_cases r
  · simp
  · simp; ring
  · simp [pow_two]
  · exact absurd rfl h

end OMA.P_mo_187072

open OMA.P_mo_187072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187072.main) := by
  rintro ⟨c, hc⟩
  obtain ⟨N1, hN1⟩ := hc 1 4 (by norm_num) (by norm_num) (by norm_num) (1/64) (by norm_num)
  obtain ⟨N3, hN3⟩ := hc 3 4 (by norm_num) (by norm_num) (by norm_num) (1/64) (by norm_num)
  obtain ⟨x, hx1, hx3, hx8⟩ : ∃ x, N1 ≤ x ∧ N3 ≤ x ∧ 8 ≤ x :=
    ⟨max (max N1 N3) 8, by omega, by omega, by omega⟩
  have h1 := hN1 x hx1
  have h3 := hN3 x hx3
  set F := (disk x).filter (fun p => (p.1^2+p.2^2).toNat % 4 = 1) with hF
  have hdiff : twist 1 4 x - twist 3 4 x = (F.card : ℂ) * (2 * Complex.I) := by
    simp only [twist, e1, e3]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun p _ => term _ (by
        have h0 := sq_mod4 p.1 p.2
        have hnn : (0:ℤ) ≤ p.1^2+p.2^2 := by positivity
        generalize p.1^2+p.2^2 = t at h0 hnn ⊢
        omega)), Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, add_zero,
      nsmul_eq_mul]
  set s := Nat.sqrt (x/8) with hs
  have hss : s * s ≤ x / 8 := Nat.sqrt_le _
  have hlt : x / 8 < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hcard : s * s ≤ F.card := by
    have hc : ((Finset.range s) ×ˢ (Finset.range s)).card = s * s := by simp
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun ij : ℕ × ℕ => ((2*(ij.1:ℤ)+1), (2*(ij.2:ℤ)+2)))
    · intro ij hij
      obtain ⟨i, j⟩ := ij
      simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_range,
        Set.mem_prod] at hij
      obtain ⟨hi, hj⟩ := hij
      have hss' : (s:ℤ) * s * 8 ≤ x := by
        have : s * s * 8 ≤ x := by
          have := Nat.div_mul_le_self x 8
          generalize s * s = S at hss ⊢; omega
        exact_mod_cast this
      have hi' : (i:ℤ) + 1 ≤ s := by exact_mod_cast hi
      have hj' : (j:ℤ) + 1 ≤ s := by exact_mod_cast hj
      have hi0 : (0:ℤ) ≤ i := by positivity
      have hj0 : (0:ℤ) ≤ j := by positivity
      rw [hF, Finset.mem_coe, Finset.mem_filter, disk, Finset.mem_filter]
      simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
      have hK : (2*(i:ℤ)+1)^2+(2*(j:ℤ)+2)^2 = ((4*(i*i+i+j*j+2*j+1)+1 : ℕ):ℤ) := by
        push_cast; ring
      refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
        by nlinarith, by nlinarith⟩, ?_⟩
      rw [hK]
      generalize (i*i+i+j*j+2*j+1) = K
      omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨ha1, ha2⟩ := hab
      ext <;> omega
  have hx32 : x ≤ 32 * (F.card) := by
    have h8 : x < 8 * (x/8) + 8 := by omega
    have h4 : (s+1)^2 ≤ 4*(s*s) := by nlinarith
    generalize s * s = S at hss h4 hcard
    omega
  have hnorm : ‖twist 1 4 x - twist 3 4 x‖ ≤ 2 * (1/64) * (x:ℝ) := by
    have : twist 1 4 x - twist 3 4 x
        = (twist 1 4 x - c 4 * x / 4) - (twist 3 4 x - c 4 * x / 4) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    push_cast at h1 h3 ⊢
    linarith
  rw [hdiff] at hnorm
  simp [Complex.norm_I] at hnorm
  have hx32' : (x:ℝ) ≤ 32 * (F.card:ℝ) := by exact_mod_cast hx32
  have hx8' : (8:ℝ) ≤ x := by exact_mod_cast hx8
  nlinarith
