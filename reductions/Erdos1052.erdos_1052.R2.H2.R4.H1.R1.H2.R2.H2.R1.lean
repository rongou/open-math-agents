import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1

-- Each iteration counts one more generation. A balanced factorization
-- bounds the cumulative counts even if the expansion is truncated early.
def H1 : Prop :=
  ∀ x e m : ℕ, 0 < x → Odd m →
    x * (∏ p ∈ m.primeFactors, (1+p)^m.factorization p) = 2^e * m →
    ∀ d : ℕ,
      let expand := fun v : ℕ → ℕ => fun r : ℕ =>
        x.factorization r + ∑ p ∈ (Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ 2 < p),
          v p * (1+p).factorization r
      let v := expand^[d] (fun _ => 0)
      v 2 ≤ e ∧ ∀ r, Nat.Prime r → r ≠ 2 → v r ≤ m.factorization r

-- Only finitely many squarefree composite Fermat numbers stay within
-- both budgets at every finite depth of their prime expansions.
def H2 : Prop :=
  ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
    ¬ Nat.Prime x ∧ Squarefree x ∧ ∀ d : ℕ,
      let expand := fun v : ℕ → ℕ => fun r : ℕ =>
        x.factorization r + ∑ p ∈ (Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ 2 < p),
          v p * (1+p).factorization r
      let v := expand^[d] (fun _ => 0)
      2^(v 2) ≤ A*x ∧
        ∀ r, Nat.Prime r → r ≠ 2 → v r ≤ 1+B.factorization r}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2.H2 := by
  intro bound finiteDepth A B
  apply (finiteDepth A B).subset
  intro k hk
  obtain ⟨hc, hs, e, m, hm, he, hsize, hmult⟩ := hk
  refine ⟨hc, hs, fun d => ?_⟩
  obtain ⟨ht, ho⟩ := bound (2^(2^k : ℕ)+1) e m (by positivity) hm he d
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans hsize,
    fun r hr hn => (ho r hr hn).trans (hmult r hr hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1
