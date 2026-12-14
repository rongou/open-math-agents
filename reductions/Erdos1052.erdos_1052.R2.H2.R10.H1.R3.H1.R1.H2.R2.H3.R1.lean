import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1

-- Each accepted scan records a squarefree multiplier supported off F.
def H1 : Prop :=
  ∀ (N D B : ℕ) (F : Finset ℕ),
    let r := (List.range (B+1)).reverse.foldl (fun (s : ℕ × ℕ) p =>
      if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
        (s.1*p,s.2*(p+1)) else s) (N,D)
    r.1 = r.2 → ∃ V : Finset ℕ, (∀ p ∈ V, p.Prime ∧ p ∉ F) ∧
      N*(∏ p ∈ V,p) = D*(∏ p ∈ V,(p+1))

-- The product of seed primes can be tested by an integer balance
-- linear in the seed product, with its exponent recovered by logarithm.
def H2 : Prop :=
  {m : ℕ | ∃ U V : Finset ℕ,
    m = ∏ p ∈ U,p ∧
    let t := 3*m-1
    let a := Nat.log 2 t
    Odd a ∧ a.Prime ∧ 5 ≤ a ∧ t = 2^a ∧
    (∀ p ∈ U, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
    (∀ p ∈ U, 2*a ∣ p-1) ∧
    (∀ p ∈ V, p.Prime ∧ p ∉ U ∪ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
    (2*t)*1565001*(∏ p ∈ V,p) =
      3*2^21*(∏ p ∈ U,(p+1))*(∏ p ∈ V,(p+1))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2.H3 := by
  intro extract fin
  apply (fin.image (fun m : ℕ => Nat.log 2 (3*m-1))).subset
  intro a ha
  obtain ⟨odd, prime, lo, U, good, ord, seed, scan⟩ := ha
  have ht : 3*(∏ p ∈ U,p)-1 = 2^a := by rw [← seed, Nat.add_sub_cancel]
  have hl : Nat.log 2 (3*(∏ p ∈ U,p)-1) = a := by
    rw [ht, Nat.log_pow (by decide : 1 < 2)]
  refine ⟨_, ⟨U, ?_⟩, hl⟩
  obtain ⟨V, hv, bal⟩ := extract _ _ _ _ scan
  refine ⟨V, rfl, ?_⟩
  dsimp only
  rw [hl, ht]
  refine ⟨odd, prime, lo, rfl, good, ord, hv, ?_⟩
  simpa only [pow_succ, Nat.mul_comm (2^a) 2] using bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1
