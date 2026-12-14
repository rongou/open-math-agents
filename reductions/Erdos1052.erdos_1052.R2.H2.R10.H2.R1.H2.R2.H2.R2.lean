import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2

/-- Bound the number of exceptional edges on a monochromatic support segment. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ (q m : ℕ), (∀ i ≤ m, d^[i] q ∈ S ∧ d^[i] q % 15 = 13) →
        ((Finset.range m).filter fun i =>
          (1 + d^[i] q) % 7 ≠ d^[i+1] q % 7).card ≤ L

/-- Seven consecutive prime vertices of this color cannot all advance by one modulo seven. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, (∀ i < 7, (x i).Prime ∧ x i % 15 = 13) →
    ∃ i < 6, (1+x i)%7 ≠ x (i+1)%7

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2.H2 := by
  classical
  intro budget sieve c hc hp he
  obtain ⟨L, bound⟩ := budget c hc hp he
  refine ⟨7*(L+1), ?_⟩
  intro a S b u ha hs hsub hprime bal d q
  by_contra! stay
  let x (i : ℕ) := d^[i] q
  have mem (i : ℕ) (hi : i ≤ 7*(L+1)) : x i ∈ S ∧ x i % 15 = 13 := stay i hi
  let E := (Finset.range (7*(L+1))).filter fun i => (1+x i)%7 ≠ x (i+1)%7
  have small : E.card ≤ L := bound a S ha hs hsub hprime bal q _ mem
  have blocks (k : Fin (L+1)) : ∃ i < 6, (1+x (7*k.val+i))%7 ≠ x (7*k.val+i+1)%7 := by
    apply sieve (fun i => x (7*k.val+i))
    intro i hi
    have h := mem (7*k.val+i) (by have := k.isLt; omega)
    exact ⟨(hprime _ h.1).1, h.2⟩
  choose idx hlt hedge using blocks
  let pick (k : Fin (L+1)) : ↥E :=
    ⟨7*k.val+idx k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := k.isLt
      have := hlt k
      omega), hedge k⟩⟩
  have inj : Function.Injective pick := by
    intro i j h
    have eq : 7*i.val+idx i = 7*j.val+idx j := congrArg Subtype.val h
    apply Fin.ext
    have := hlt i
    have := hlt j
    omega
  have big := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_fin, Fintype.card_coe] at big
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2
