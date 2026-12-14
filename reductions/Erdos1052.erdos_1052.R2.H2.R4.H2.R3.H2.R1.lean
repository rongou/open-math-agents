import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3

/-! Reduce finiteness of passing odd indices to a common multiple for passing prime powers. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1

/- The normalized odd geometric quotients form a divisibility sequence. -/
def H1 : Prop :=
  ∀ a u d : ℕ, 0 < a → Odd u → Odd d → u ∣ d →
    ∃ t : ℕ, 0 < t ∧ 0 < (a^u+1)/(a+1) ∧
      (a^d+1)/(a+1) = ((a^u+1)/(a+1))*t

/- Terminal leaf count dominates the size of each cofactor. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ t, t ≤ 2 ^ W 2 t

/- A single common multiple suffices for the passing prime powers. -/
def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ p e : ℕ, p.Prime → Odd (p^e) →
      let u := p^e
      let x := (2^((2^k)*u) + 1) / (2^(2^k : ℕ) + 1)
      2 ^ W 2 x ≤ 2 * 2 ^ W 2 c * x →
      (∀ r, Nat.Prime r → 3 ≤ r → W r x ≤ 1 + W r c) → u ∣ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.H2 := by
  intro hquot hsize hpp W hone hmul htwo hprime c hc hpower k
  obtain ⟨M, hM, hbound⟩ := hpp W hone hmul htwo hprime c hc hpower k
  apply (Set.finite_Iic M).subset
  rintro d ⟨hd, hterminal, hvisit⟩
  apply Nat.le_of_dvd hM
  apply (Nat.factorization_le_iff_dvd hd.pos.ne' hM.ne').mp
  intro p
  by_cases hp : p.Prime
  · let u := p ^ d.factorization p
    have hu : u ∣ d := (hp.pow_dvd_iff_le_factorization hd.pos.ne').mpr le_rfl
    have huodd : Odd u := by
      rcases hu with ⟨v, hv⟩
      exact (Nat.odd_mul.mp (hv ▸ hd)).1
    let a := 2^(2^k : ℕ)
    let y := (a^u+1)/(a+1)
    obtain ⟨t, ht, hy, heq⟩ := hquot a u d (by dsimp [a]; positivity) huodd hd hu
    change (a^d+1)/(a+1) = y*t at heq
    simp only [pow_mul] at hterminal hvisit ⊢
    change 2 ^ W 2 ((a^d+1)/(a+1)) ≤ 2 * 2 ^ W 2 c * ((a^d+1)/(a+1)) at hterminal
    rw [heq, hmul 2 y t hy ht, pow_add, ← Nat.mul_assoc] at hterminal
    have hle := hsize W hone hmul htwo hprime t
    apply (hp.pow_dvd_iff_le_factorization hM.ne').mp
    apply hbound p (d.factorization p) hp huodd
    · simp only [pow_mul]
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hle).trans hterminal) ht
    · intro r hr hr3
      have h := hvisit r hr hr3
      change W r ((a^d+1)/(a+1)) ≤ 1 + W r c at h
      rw [heq, hmul r y t hy ht] at h
      simp only [pow_mul]
      exact (Nat.le_add_right (W r y) (W r t)).trans h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1
