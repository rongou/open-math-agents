import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R3.H1.R1 of step Erdos936.erdos_936.variants.two_pow_add_one.R3.H1
-- Credit: @pRizz

/-! It suffices to estimate abc triples with two separated square endpoints.
The two hypotheses cover the parity of the sum of the coprime roots. -/

open OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3 (pairwise_of_sum)

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y : ℕ, 0 < x → 2*x ≤ y →
    x.Coprime y → Even (x+y) →
    (y : ℝ)^2 < K * ((∏ p ∈ (x*(y-x)*y*(x+y)).primeFactors, p : ℕ) : ℝ) ^ (1+δ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y : ℕ, 0 < x → 2*x ≤ y →
    x.Coprime y → Odd (x+y) →
    (y : ℝ)^2 < K * ((∏ p ∈ (x*(y-x)*y*(x+y)).primeFactors, p : ℕ) : ℝ) ^ (1+δ)

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H1 := by
  intro evenSquare oddSquare

  let rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

  let squareEstimate (parity : ℕ → Prop) : Prop :=
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y : ℕ, 0 < x → 2*x ≤ y →
      x.Coprime y → parity (x+y) →
      (y : ℝ)^2 < K * (rad (x*(y-x)*y*(x+y)) : ℝ) ^ (1+δ)

  have rad_pos (n : ℕ) : 0 < rad n := by
    unfold rad
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

  have rad_mul_le (m n : ℕ) (hn : 0 < n) : rad (m*n) ≤ rad m*n := by
    have h := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n (fun p => p)
    change rad (m.gcd n)*rad (m*n) = rad m*rad n at h
    have hleft : rad (m*n) ≤ rad (m.gcd n)*rad (m*n) := by
      have hg : 1 ≤ rad (m.gcd n) := Nat.succ_le_of_lt (rad_pos (m.gcd n))
      simpa only [one_mul] using Nat.mul_le_mul_right (rad (m*n)) hg
    have hright : rad n ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    exact hleft.trans (h.le.trans (Nat.mul_le_mul_left _ hright))

  have square_bound_to_original {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
      {C R T : ℝ} (hC : 0 < C) (hR : 0 ≤ R) (hT : 0 ≤ T)
      (hrad : T ≤ R*(2*C))
      (hsquare : C^2 < K*T^(1+ε/(ε+2))) :
      C < (K*(2:ℝ)^(1+ε/(ε+2)))^((1-ε/(ε+2))⁻¹)*R^(1+ε) := by
    let δ := ε/(ε+2)
    have hden : 0 < ε+2 := by linarith
    have hδ : 0 < δ := div_pos hε hden
    have hδlt : δ < 1 := (div_lt_one hden).mpr (by linarith)
    have hη : 0 < 1-δ := sub_pos.mpr hδlt
    have hδeq : δ*(ε+2)=ε := div_mul_cancel₀ _ hden.ne'
    have hexp : (1+δ)*(1-δ)⁻¹=1+ε := by
      rw [← div_eq_mul_inv, div_eq_iff hη.ne']
      nlinarith only [hδeq]
    have h2 : C^2 < (K*(2:ℝ)^(1+δ)*R^(1+δ))*C^(1+δ) := by
      change C^2 < K*T^(1+δ) at hsquare
      have hlarge := hsquare.trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT hrad (by positivity : 0 ≤ 1+δ)) hK.le)
      rw [Real.mul_rpow hR (by positivity), Real.mul_rpow (by norm_num : (0:ℝ)≤2) hC.le] at hlarge
      calc
        C^2 < K*(R^(1+δ)*((2:ℝ)^(1+δ)*C^(1+δ))) := hlarge
        _ = (K*(2:ℝ)^(1+δ)*R^(1+δ))*C^(1+δ) := by ring
    have hd : C^(1-δ) < (K*(2:ℝ)^(1+δ))*R^(1+δ) := by
      apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hC.le (1+δ))
      rw [← Real.rpow_add hC, show (1-δ)+(1+δ)=2 by ring, Real.rpow_two]
      exact h2
    have hfinal := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hd (inv_pos.mpr hη)
    rw [← Real.rpow_mul hC.le, mul_inv_cancel₀ hη.ne', Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ K*(2:ℝ)^(1+δ)) (Real.rpow_nonneg hR _),
      ← Real.rpow_mul hR, hexp] at hfinal
    exact hfinal

  have abc_of_square (evenSquare : squareEstimate Even) (oddSquare : squareEstimate Odd) :
      OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H1 := by
    intro ε hε
    let δ := ε/(ε+2)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨Ke,hKe⟩ := evenSquare δ hδ
    obtain ⟨Ko,hKo⟩ := oddSquare δ hδ
    let K := max 1 (max Ke Ko)
    have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨(K*(2:ℝ)^(1+δ))^((1-δ)⁻¹),?_⟩
    have estimate (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
        (hcop : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime) (habc : a+b=c) (hab : a≤b) :
        (c:ℝ) < (K*(2:ℝ)^(1+δ))^((1-δ)⁻¹)*(rad (a*b*c):ℝ)^(1+ε) := by
      have hsep : 2*a≤c := by omega
      have hac : a.Coprime c := hcop (by simp) (by simp) (by omega)
      have hpower : (c:ℝ)^2 < K*(rad (a*(c-a)*c*(a+c)):ℝ)^(1+δ) := by
        have hnn : 0 ≤ (rad (a*(c-a)*c*(a+c)):ℝ)^(1+δ) := by positivity
        rcases Nat.even_or_odd (a+c) with he | ho
        · exact (hKe a c ha hsep hac he).trans_le
            (mul_le_mul_of_nonneg_right ((le_max_left Ke Ko).trans (le_max_right 1 _)) hnn)
        · exact (hKo a c ha hsep hac ho).trans_le
            (mul_le_mul_of_nonneg_right ((le_max_right Ke Ko).trans (le_max_right 1 _)) hnn)
      have hradN : rad (a*(c-a)*c*(a+c)) ≤ rad (a*b*c)*(2*c) := by
        rw [show c-a=b by omega]
        exact (rad_mul_le (a*b*c) (a+c) (by omega)).trans
          (Nat.mul_le_mul_left _ (by omega))
      have hradR : (rad (a*(c-a)*c*(a+c)):ℝ) ≤ (rad (a*b*c):ℝ)*(2*(c:ℝ)) := by
        exact_mod_cast hradN
      exact square_bound_to_original hε hK (by exact_mod_cast hc) (by positivity) (by positivity)
        hradR hpower
    intro a b c ha hb hc hcop habc
    change (c:ℝ) < (K*(2:ℝ)^(1+δ))^((1-δ)⁻¹)*(rad (a*b*c):ℝ)^(1+ε)
    rcases le_total a b with hab | hba
    · exact estimate a b c ha hb hc hcop habc hab
    · have hsets : ({b,a,c} : Set ℕ) = {a,b,c} := by
        ext n
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← Nat.mul_comm b a]
      exact estimate b a c hb ha hc (hsets.symm ▸ hcop) (by omega) hba
  exact abc_of_square evenSquare oddSquare

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1
