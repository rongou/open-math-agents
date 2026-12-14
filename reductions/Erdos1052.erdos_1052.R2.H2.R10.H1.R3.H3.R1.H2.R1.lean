import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

/- The alternating geometric sum after division by 17 is coprime to 17
because its residue modulo 17 is the prime exponent r. -/
def H1 : Prop :=
  ∀ r : ℕ, Odd r → r.Prime → 37 ≤ r →
    ∃ b : ℕ, 2^(4*r)+1 = 17*b ∧ ¬17 ∣ b

/- Extract the prime 17 from the squarefree denominator and cancel
its successor 18 against the original constants. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2^a+1 = 17*b → ∀ P : Finset ℕ,
    (∀ q ∈ P, q.Prime) →
    (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) →
    b*2^22*(∏ q ∈ P.erase 17,(q+1)) =
      2^(a+1)*173889*(∏ q ∈ P.erase 17,q)

/- Every seed divisor of the normalized balance lies in the single
residue class 1 modulo twice the exponent. -/
def H3 : Prop :=
  {a : ℕ | (∃ r : ℕ, Odd r ∧ r.Prime ∧ 37 ≤ r ∧ a = 4*r) ∧
    ∃ b : ℕ, 17*b = 2^a+1 ∧
      (∀ p : ℕ, p.Prime → p ∣ b → 2*a ∣ p-1) ∧
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
        q ∉ ({17,5,19,23,137,151,547,4831,9661} : Finset ℕ)) ∧
        b*2^22*(∏ q ∈ S,(q+1)) = 2^(a+1)*173889*(∏ q ∈ S,q)}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1.H2 := by
  intro factor peel fin
  apply fin.subset
  intro a hw
  obtain ⟨shape, orders, P, good, bal⟩ := hw
  obtain ⟨r, odd, prime, large, eq⟩ := shape
  subst a
  obtain ⟨b, hb, hn⟩ := factor r odd prime large
  refine ⟨⟨r, odd, prime, large, rfl⟩, b, hb.symm, ?_, P.erase 17, ?_, ?_⟩
  · intro p hp hd
    have h : p ∣ 2^(4*r)+1 := hb.symm ▸ dvd_mul_of_dvd_right hd 17
    exact (orders p hp h).resolve_left (fun e => hn (e ▸ hd))
  · intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨pr, h2, h3, h139, hout⟩ := good q hmem
    exact ⟨pr, h2, h3, h139, fun h => (Finset.mem_insert.mp h).elim hne hout⟩
  · exact peel _ b hb P (fun q h => (good q h).1) bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1
