import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1

/-- Recover the primes in descending order from the reduced fraction x/y.
The greatest remaining odd prime exceeds every prime factor of every
remaining successor, so it survives in the reduced numerator. -/
def H1 : Prop :=
  ∀ (x y : ℕ) (B S : Finset ℕ), 0 < x → 0 < y →
    (∀ q ∈ B, q.Prime ∧ q ≠ 2 ∧ q ∉ S) →
    x * (∏ q ∈ B, (q+1)) = y * (∏ q ∈ B, q) →
    ∃ b, Relation.ReflTransGen
      (fun x z : ℕ × ℕ =>
        let q := (x.1 / Nat.gcd x.1 y).primeFactors.sup id
        2 < q ∧ q < x.2 ∧ q ∉ S ∧ q ∣ x.1 ∧ z = (x.1 / q * (q+1), q))
      (x, x+1) (y,b)

/-- Only finitely many squarefree composite Fermat numbers give a
successor product whose descending prime-removal path reaches the
specified power of two times three to the ninth. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ ∃ A : Finset ℕ, 2 ≤ A.card ∧
    (∀ q ∈ A, q.Prime) ∧ (∏ q ∈ A, q) = Nat.fermatNumber h ∧
    let x := (∏ q ∈ A, (q+1))*2^15
    let y := 2^(2^h+1)*19683
    let S := A ∪ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)
    ∃ b, Relation.ReflTransGen
      (fun x z : ℕ × ℕ =>
        let q := (x.1 / Nat.gcd x.1 y).primeFactors.sup id
        2 < q ∧ q < x.2 ∧ q ∉ S ∧ q ∣ x.1 ∧ z = (x.1 / q * (q+1), q))
      (x,x+1) (y,b)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2.H2 := by
  intro recover finitePaths
  apply finitePaths.subset
  rintro h ⟨high,A,B,card,disj,prime,prod,good,bal⟩
  refine ⟨high,A,card,prime,prod,?_⟩
  dsimp only
  apply recover _ _ B _ _ _ _ bal
  · exact Nat.mul_pos (Finset.prod_pos fun q _ => Nat.succ_pos q) (by decide)
  · positivity
  · intro q hq
    obtain ⟨pr,odd,out⟩ := good q hq
    exact ⟨pr,odd,fun hm => (Finset.mem_union.mp hm).elim
      (fun ha => Finset.disjoint_left.mp disj ha hq) out⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1
