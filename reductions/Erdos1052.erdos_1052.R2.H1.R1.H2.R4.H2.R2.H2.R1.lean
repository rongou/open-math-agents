import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1)))
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    q.Prime → L < c.factorization q → (T.filter (fun p => q ∣ ordCompl[2] (p + 1))).card ≤ L

def H2 : Prop :=
  ∀ q : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1)))
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    q.Prime → L < c.factorization q → ∀ p ∈ T, (ordCompl[2] (p + 1)).factorization q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2.H2 := by
  intro hCount hOrder q
  obtain ⟨A, hA⟩ := hCount q
  obtain ⟨D, hD⟩ := hOrder q
  refine ⟨q ^ max (max A D) (A * D), ?_⟩
  intro n hn S R c T hs hr ha hq k hc hprod
  apply Nat.pow_le_pow_right hq.pos
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hk := (hq.pow_dvd_iff_le_factorization hc0).mp hc
  by_cases hsmall : c.factorization q ≤ max A D
  · exact hk.trans (hsmall.trans (le_max_left _ _))
  have count := hA n hn hs hr ha hq (show A < c.factorization q by omega)
  have order := hD n hn hs hr ha hq (show D < c.factorization q by omega)
  let f := fun p : ℕ => ordCompl[2] (p + 1)
  have hf : ∀ p ∈ T, f p ≠ 0 := fun p _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'
  have hsum := (hq.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr hf)).mp hprod
  rw [Nat.factorization_prod_apply hf] at hsum
  apply le_trans hsum
  apply le_trans _ (le_max_right _ _)
  calc
    ∑ p ∈ T, (f p).factorization q ≤ ∑ p ∈ T, (if q ∣ f p then D else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · exact order p hp
      · simp [Nat.factorization_eq_zero_of_not_dvd h]
    _ = (T.filter (fun p => q ∣ f p)).card * D := by rw [← Finset.sum_filter]; simp
    _ ≤ A * D := Nat.mul_le_mul_right D count

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2_H2_R1
