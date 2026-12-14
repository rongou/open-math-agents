import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

-- Shorter proof (the first solve keeps its credit).
-- A prime p with p^2 | n / 2^v gives p^2 | n; p = 2 would give 2^(v+2) | n, contradicting v = v_2(n).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H1 := by
  intro n hn hs
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hs
  obtain ⟨p, hp, hd⟩ := hs
  have h := Nat.mul_dvd_of_dvd_div pow_padicValNat_dvd hd
  have d : p * p ∣ n := (dvd_mul_left _ _).trans h
  refine ⟨p, Nat.mem_primeFactors.2 ⟨hp, (dvd_mul_right p p).trans d, hn.2.ne'⟩, ?_, (hp.pow_dvd_iff_le_factorization hn.2.ne').1 (by rwa [sq])⟩
  rintro rfl
  exact pow_succ_padicValNat_not_dvd hn.2.ne' ((mul_dvd_mul_left _ (dvd_mul_left 2 2)).trans h)
