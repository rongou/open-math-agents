import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1

/-- Prime factors of the binary order on the odd part of a shifted residual prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ r ∈ P, (orderOf (2 : ZMod (ordCompl[2] (r+1)))).primeFactors.card ≤ K

/-- Each Mersenne prime divisor contributes its own distinct prime exponent
to the binary order on the odd part of the multiple. -/
def H2 : Prop :=
  ∀ (n q : ℕ), 0 < n → q.Prime → 3 < q → ordCompl[2] (q+1) = 1 → q ∣ n →
    let p := Nat.log 2 (q+1)
    p ∈ (orderOf (2 : ZMod (ordCompl[2] n))).primeFactors ∧ q+1 = 2^p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2.H3 := by
  classical
  rintro ⟨K, bound⟩ encode
  refine ⟨K, ?_⟩
  intro a P ha hp balance r hr
  let F := P.filter fun q => ordCompl[2] (q+1) = 1 ∧ q ∣ r+1
  have code (q : ℕ) (hq : q ∈ F) :
      Nat.log 2 (q+1) ∈ (orderOf (2 : ZMod (ordCompl[2] (r+1)))).primeFactors ∧
      q+1 = 2^(Nat.log 2 (q+1)) := by
    obtain ⟨hqP, hm, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨pq, ex⟩ := hp q hqP
    have ne2 : q ≠ 2 := fun h => ex (by simp [h])
    have ne3 : q ≠ 3 := fun h => ex (by simp [h])
    have low := pq.two_le
    exact encode (r+1) q (by omega) pq (by omega) hm hd
  refine le_trans ?_ (bound a P ha hp balance r hr)
  apply Finset.card_le_card_of_injOn (fun q => Nat.log 2 (q+1))
  · intro q hq
    exact (code q hq).1
  · intro x hx y hy he
    have h := (code x hx).2
    change Nat.log 2 (x+1) = Nat.log 2 (y+1) at he
    rw [he] at h
    exact Nat.add_right_cancel (h.trans (code y hy).2.symm)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1
