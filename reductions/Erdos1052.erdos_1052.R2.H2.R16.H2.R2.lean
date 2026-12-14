import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2

def H1 : Prop :=
  ∀ K : ℕ, {a : ℕ | ∃ P : Finset ℕ, P.card ≤ K ∧ (∀ q ∈ P, 0 < q) ∧
    (∏ q ∈ P, ((q:ℚ)+1)/(q:ℚ)) =
      (2*243/((2:ℚ)^8))*((2:ℚ)^a/((2:ℚ)^a+1))}.Finite

def H2 : Prop :=
  ∃ K : ℕ, ∀ (a : ℕ) (P : Finset ℕ), (Even a ∨ a.Prime) → 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ)) →
    (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) →
    P.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H2 := by
  intro finiteMass ⟨K,bound⟩
  apply (finiteMass K).subset
  intro a ha
  obtain ⟨kind,lower,S,_,_,hp,E⟩ := ha
  have pos : 0 < a := by omega
  have htwo := (dvd_pow_self 2 pos.ne').mul_right (3^7)
  have hthree := (dvd_pow_self 3 (by decide : 7≠0)).mul_left (2^a)
  have primes : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q h
    exact ⟨(hp q h).1, by rintro rfl; exact (hp _ h).2 htwo,
      by rintro rfl; exact (hp _ h).2 hthree⟩
  have bal : (2^a+1)*(1+3^7)*(∏ p ∈ S,(p+1)) =
      2^(a+1)*3^7*(∏ p ∈ S,p) := by
    rw [Core2187Seed.sigma pos] at E
    have repl : (∏ p ∈ S,(1+p)) = ∏ p ∈ S,(p+1) :=
      Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
    rw [repl] at E
    rw [E,pow_succ (2:ℕ) a]
    ac_rfl
  obtain ⟨_,_,pr,res,_,_⟩ := Core2187Seed.residual pos primes bal
  let P := S \ ({23,137,547} : Finset ℕ)
  have pp : ∀ q ∈ P, 0 < q := fun q h => (pr q h).1.pos
  exact ⟨P,bound a P kind lower pr res,pp,Core2187Seed.residual_mass_exact pp res⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2
