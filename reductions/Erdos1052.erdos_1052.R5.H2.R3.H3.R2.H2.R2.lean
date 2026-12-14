import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2

-- With boundedly many factors, a product of ratios (x+1)/x equal to two
-- has bounded denominators. The distinguished denominator is t.
def H1 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (t : ℕ),
    s.card ≤ K →
    (∏ i ∈ s, (1 + x i)) * (1 + t) = 2 * (∏ i ∈ s, x i) * t →
    (∏ i ∈ s, x i) ≤ B

-- Bound the number of distinct cofactor primes in exceptional completions.
def H2 : Prop :=
  ∃ K : ℕ, ∀ m q e : ℕ, 0 < m → q.Prime → 5 ≤ q → m.Coprime q →
    3 ≤ e → Odd e → 2 * padicValNat 2 m < q →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * m * q ^ e → m.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2.H2 := by
  rintro hfinite ⟨K, hcard⟩
  obtain ⟨B, hB⟩ := hfinite K
  refine ⟨B, ?_⟩
  intro m d hm _ ha hsum q e hq hfive hcop he hodd hratio
  by_contra! hlarge
  have hproduct :
      (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
        2 * m * q ^ e := by
    nlinarith only [congrArg (fun a : ℕ => a * (1 + q ^ e)) hsum, hratio]
  have hc := hcard m q e hm hq hfive hcop he hodd hlarge hproduct
  have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hb := hB m.primeFactors (fun p => p ^ m.factorization p) (q ^ e) hc
  simp only [hfac] at hb
  exact (not_lt_of_ge ((Nat.padicValNat_le_self m).trans (hb hproduct))) ha

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2
