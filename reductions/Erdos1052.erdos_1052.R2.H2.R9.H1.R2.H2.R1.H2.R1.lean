import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1

/-- Uniform bound on the number of simple odd primes in a completion. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ b : ℕ, Odd b →
      let z := 2^(6*b)*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
        U*(∏ p ∈ S, (1+p)) = (2*z)*∏ p ∈ S, p → S.card ≤ K

/-- Finiteness of binary exponents for a fixed rational product and bounded
number of reciprocal factors. Sorted denominator tuples of fixed length
have an increasing pair in every infinite sequence. -/
def H2 : Prop :=
  ∀ A C K : ℕ, 0 < A → 0 < C →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, S.card ≤ K → (∀ p ∈ S, 0 < p) →
      (1 + 2^a) * A * (∏ p ∈ S, (1+p)) = 2^a * C * ∏ p ∈ S, p → a ≤ M

/-- Split the binary prime power out of the unitary divisor sum. -/
def H3 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a →
    let z := 2^a*c
    (∏ q ∈ z.primeFactors, (1+q^z.factorization q)) =
      (1+2^a)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1.H2 := by
  intro width finiteExp split c hc powerful ex
  obtain ⟨K,hK⟩ := width c hc powerful ex
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hA : 0 < A := Finset.prod_pos (fun q _ => by positivity)
  obtain ⟨M,hM⟩ := finiteExp A (2*c) K hA (by have := hc.pos; omega)
  refine ⟨Finset.Iic M, ?_⟩
  intro b hb
  dsimp only
  intro S hs hp eqn
  have bound := hK b hb S hs hp eqn
  have he := split c (6*b) hc (by have := hb.pos; omega)
  dsimp only at he eqn
  rw [he] at eqn
  have hm := hM (6*b) S bound (fun p h => (hp p h).1.pos) (by
    convert eqn using 1 <;> ring)
  intro p h
  have := Nat.le_of_dvd hb.pos (Nat.dvd_of_mem_primeFactors h)
  apply Finset.mem_Iic.mpr
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1
