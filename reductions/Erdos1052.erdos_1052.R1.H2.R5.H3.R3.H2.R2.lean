import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2

/-- Bound the number of starts of Cunningham chains of the second kind
in the residual set. The successor of r is 2*r-1. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    (S.filter fun q => ¬ ∃ r ∈ S, q = 2 * r - 1).card ≤ B

/-- Bound the length of a consecutive run in a single residual chain.
The j-th member starting at r has value 1 + 2^j * (r-1). -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    ∀ r k : ℕ, (∀ j ≤ k, 1 + 2 ^ j * (r - 1) ∈ S) → k ≤ B

lemma trace_chain (S : Finset ℕ) (hlarge : ∀ q ∈ S, 1 < q) (q : ℕ) (hq : q ∈ S) :
    ∃ r ∈ S.filter (fun x => ¬ ∃ y ∈ S, x = 2 * y - 1), ∃ k : ℕ,
      q = 1 + 2 ^ k * (r - 1) ∧ ∀ j ≤ k, 1 + 2 ^ j * (r - 1) ∈ S := by
  classical
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : ∃ y ∈ S, q = 2 * y - 1
    · obtain ⟨y, hy, hqy⟩ := h
      have hy' := hlarge y hy
      obtain ⟨r, hr, k, hk, hrun⟩ := ih y (by omega) hy
      have hnext : q = 1 + 2 ^ (k + 1) * (r - 1) := by
        rw [pow_succ]
        have hmul : 2 ^ k * 2 * (r - 1) = 2 * (2 ^ k * (r - 1)) := by ring
        rw [hmul]
        omega
      refine ⟨r, hr, k + 1, hnext, fun j hj => ?_⟩
      by_cases heq : j = k + 1
      · simpa [heq, ← hnext] using hq
      · exact hrun j (by omega)
    · have hq' := hlarge q hq
      have heq : 1 + 2 ^ 0 * (q - 1) = q := by simp; omega
      refine ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩, 0, heq.symm, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      rwa [hj0, heq]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3.H2 := by
  classical
  intro hstarts hlength e
  obtain ⟨A, ha⟩ := hstarts e
  obtain ⟨L, hl⟩ := hlength e
  refine ⟨A * (L + 1), fun n p hn hp hp2 hmin he hpe => ?_⟩
  let S := (n.primeFactors.erase 2).filter fun q =>
    ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
  let T := S.filter fun q => ¬ ∃ r ∈ S, q = 2 * r - 1
  let F := T ×ˢ Finset.range (L + 1)
  have hsub : S ⊆ F.image (fun x : ℕ × ℕ => 1 + 2 ^ x.2 * (x.1 - 1)) := by
    intro q hq
    obtain ⟨r, hr, k, hk, hrun⟩ := trace_chain S (fun x hx =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)).one_lt) q hq
    exact Finset.mem_image.mpr ⟨(r,k), Finset.mem_product.mpr ⟨hr, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hl n p hn hp hp2 hmin he hpe r k hrun))⟩, hk.symm⟩
  calc
    S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le
    _ = T.card * (L + 1) := by simp [F]
    _ ≤ _ := Nat.mul_le_mul_right _ (ha n p hn hp hp2 hmin he hpe)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2
