import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2_H1_R1

/-- A uniform cutoff for the bases of repeated odd-exponent blocks. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    P < n.factorization 2 → ∀ q ∈ n.primeFactors, q ≠ 2 →
    3 ≤ n.factorization q → Odd (n.factorization q) → q ≤ P

/-- For a fixed odd prime, its odd multiplicity and the multiplicity of
two cannot both grow without bound in the four-singleton family. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd (n.factorization q) → min (n.factorization 2) (n.factorization q) ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2.H1 := by
  rintro ⟨P, hp⟩ h
  classical
  let S := (Finset.range (P + 1)).filter (fun q => Nat.Prime q ∧ q ≠ 2)
  let bound (q : ℕ) := if hq : Nat.Prime q ∧ q ≠ 2 then
    (h q hq.1 hq.2).choose else 0
  let E := S.sup bound
  refine ⟨max (max P E) (P ^ E), ?_⟩
  intro n hn hs hlarge q hq hodd he hpar
  have hP : P < n.factorization 2 :=
    lt_of_le_of_lt ((le_max_left P E).trans (le_max_left _ _)) hlarge
  have hE : E < n.factorization 2 :=
    lt_of_le_of_lt ((le_max_right P E).trans (le_max_left _ _)) hlarge
  have hbase := hp n hn hs hP q hq hodd he hpar
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hmem : q ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hprime, hodd⟩
  have hlocal := (h q hprime hodd).choose_spec n hn hs hpar
  have hle : bound q ≤ E := Finset.le_sup hmem
  simp only [bound, dif_pos (And.intro hprime hodd)] at hle
  have hexp : n.factorization q ≤ E := by omega
  exact ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by have := hprime.pos; omega) hexp)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2_H1_R1
