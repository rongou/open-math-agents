import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1

open scoped ArithmeticFunction.Omega

/-- A finite prime support and a divisor-count ceiling bound the possible integers. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (D : ℕ),
    {b : ℕ | 0 < b ∧ b.primeFactors ⊆ P ∧ b.divisors.card ≤ D}.Finite

/-- For a fixed powerful core, the primes occurring in the sixth part of
an admissible exponent belong to a common finite set. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ P : Finset ℕ, ∀ b : ℕ, Odd b →
      let z := 2^(6*b)*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
        U*(∏ p ∈ S, (1+p)) = (2*z)*∏ p ∈ S, p → b.primeFactors ⊆ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2.H2 := by
  intro finiteNumbers support c oc powerful
  by_cases special : c = 3^7*139^2
  · apply Set.finite_empty.subset
    rintro a ⟨⟨_,h4⟩,res,_⟩
    have := h4 special
    omega
  obtain ⟨P,hP⟩ := support c oc powerful special
  let C := ordCompl[2](∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  let Z := (2^(2*3)+1)*C*((if 5∣c then 1 else 3)*(if 13∣c then 1 else 7))
  apply ((finiteNumbers P (Ω (c/c.gcd Z) + 1)).image (fun b : ℕ => 6*b)).subset
  rintro a ⟨_,res,budget,_,S,hcard,_,hp,eq⟩
  let b := a / 6
  have ab : a = 6*b := by dsimp [b]; omega
  have oddb : Odd b := by rw [Nat.odd_iff]; dsimp [b]; omega
  have bound := budget 3 b (by decide) (by decide) oddb ab
  change b.divisors.card - 1 ≤ Ω (c/c.gcd Z) at bound
  rw [ab] at hp eq
  exact ⟨b,⟨oddb.pos,hP b oddb S hcard hp eq,by omega⟩,ab.symm⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1
