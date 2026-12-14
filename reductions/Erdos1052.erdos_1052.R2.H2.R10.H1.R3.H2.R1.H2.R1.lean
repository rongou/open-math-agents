import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R1

open scoped Classical

/- Descend from the prime divisors of F through odd prime divisors of
successors. The balance forces precisely the reachable primes. -/
def H1 : Prop :=
  ∀ F u v : ℕ, 0 < F → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139) →
    F*2^u*(∏ p ∈ P, (p+1)) = 2^v*1565001*(∏ p ∈ P, p) →
    P = ((Finset.range (F+1)).filter fun q =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 139 ∧ r ∣ F ∧
        Relation.ReflTransGen (fun (p s : ℕ) =>
          s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 139 ∧ s ∣ p+1) r q)

/- A test on k alone. At large heights the successor closure must hit
a forbidden prime or fail the numerical balance. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let F := 2^(2^k)+1
    let S := ((Finset.range (F+1)).filter fun q =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 139 ∧ r ∣ F ∧
        Relation.ReflTransGen (fun (p s : ℕ) =>
          s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 139 ∧ s ∣ p+1) r q)
    (∃ p ∈ S, p ∈ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)) ∨
    F*2^21*(∏ p ∈ S, (p+1)) ≠ 2^(2^k+1)*1565001*(∏ p ∈ S, p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1.H2 := by
  intro closure ⟨K, obstruction⟩
  refine ⟨2^(2^K)+2, ?_⟩
  intro k _ P hp bal
  have he := closure (2^(2^k)+1) 21 (2^k+1) (by positivity) P
    (fun p h => ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2.1, (hp p h).2.2.2.1⟩) bal
  have hk : k < K := by
    by_contra! h
    have bad := obstruction k h
    dsimp only at bad
    rw [← he] at bad
    rcases bad with ⟨p, hP, hbad⟩ | hbad
    · exact (hp p hP).2.2.2.2 hbad
    · exact hbad bal
  rw [he]
  apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
  rw [Finset.card_range]
  have hpow : (2:ℕ)^(2^k) ≤ 2^(2^K) := by gcongr <;> omega
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R1
