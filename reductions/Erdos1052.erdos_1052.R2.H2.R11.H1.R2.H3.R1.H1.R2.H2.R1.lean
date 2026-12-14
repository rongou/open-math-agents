import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1

/-- Split an odd divisor across the constant and a squarefree product. -/
def H1 : Prop :=
  ∀ (c n b : ℕ) (S : Finset ℕ), (∀ r ∈ S, Nat.Prime r) →
    ¬ 2 ∣ c → c ∣ 2^n*b*(∏ r ∈ S, r) →
    ∃ a : ℕ, a ∣ b ∧ ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = S ∧
      c = a*(∏ r ∈ A, r)

/-- After cancellation only the complementary primes occur on the right. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ h.Prime ∧ (Nat.fermatNumber h).Prime ∧
    ∃ p k a : ℕ, p = 2^h-1 ∧ p.Prime ∧ 0 < k ∧ (2*k*p+1).Prime ∧
    a ∣ 19683 ∧ ∃ A B : Finset ℕ, Disjoint A B ∧ 2*k*p+1 ∉ A ∪ B ∧
    (∀ r ∈ A ∪ B, r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (2*k*p+1)*(a*(∏ r ∈ A, r)) = 2^p+1 ∧
    a*(k*p+1)*2^15*(∏ r ∈ A ∪ B, (r+1)) = 2^p*19683*(∏ r ∈ B, r)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2.H2 := by
  intro splitFactors fin
  apply fin.subset
  rintro h ⟨high, hp, fp, p, k, c, pe, pp, kp, qp, fac, S, nq, good, bal⟩
  have oddC : ¬ 2 ∣ c := by
    intro hd
    have d := dvd_mul_of_dvd_right hd (2*k*p+1)
    rw [fac] at d
    have evenPow : 2 ∣ 2^p := dvd_pow_self 2 pp.ne_zero
    omega
  have dc : c ∣ 2^p*19683*(∏ r ∈ S, r) := by
    rw [← bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right c _) _) _
  obtain ⟨a, ab, A, B, dis, unionEq, ce⟩ := splitFactors c p 19683 S
    (fun r hr => (good r hr).1) oddC dc
  subst S
  subst c
  refine ⟨high, hp, fp, p, k, a, pe, pp, kp, qp, ab, A, B, dis, nq, good, fac, ?_⟩
  have posA : 0 < ∏ r ∈ A, r := Finset.prod_pos fun r hr =>
    (good r (Finset.mem_union_left B hr)).1.pos
  rw [Finset.prod_union dis (f := fun r : ℕ => r)] at bal
  apply Nat.eq_of_mul_eq_mul_left posA
  linear_combination bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1
