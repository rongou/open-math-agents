import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1

-- Simultaneous balanced semiprimes in the normalized linear forms.
def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧
    let n := m * (k + 2).factorial ^ (k + 1) - 1
    ∀ i ≤ k, ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ k + 1 < u ∧ u < v ∧ v < 2 * u ∧
      n = i + (i + 1) * u * v ∧
      u ≤ 2 * (i + 1) * (v - u) ∧ 2 * (i + 1) * (v - u) ≤ v

-- At either prime of a balanced pair, doubling the quotient has a units carry.
def H2 : Prop :=
  ∀ a u v : ℕ, 0 < a → a < u → u < v → v < 2 * u →
    u ≤ 2 * a * (v - u) → 2 * a * (v - u) ≤ v →
    ∀ p ∈ ([u, v] : List ℕ),
      p ≤ 2 * (((a - 1 + a * u * v) / p) % p)

-- A units carry gives a prime divisor of the middle binomial coefficient.
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → p ≤ 2 * (q % p) →
    1 ≤ q.centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2.H2 := by
  intro hpairs hgap hcarry k
  obtain ⟨m, hm, hw⟩ := hpairs k
  refine ⟨m, hm, ?_⟩
  dsimp only at hw ⊢
  intro p hp hpk i hi hd
  obtain ⟨u, v, hu, hv, hku, huv, hclose, hn, hlo, hhi⟩ := hw i hi
  rw [hn, Nat.add_sub_cancel_left] at hd ⊢
  have ha : ¬ p ∣ i + 1 := fun h => by
    have := Nat.le_of_dvd (by omega : 0 < i + 1) h
    omega
  have hmem : p ∈ ([u, v] : List ℕ) := by
    rcases hp.dvd_mul.mp hd with h | h
    · have he := (hp.dvd_mul.mp h).resolve_left ha
      simp [((Nat.prime_dvd_prime_iff_eq hp hu).mp he)]
    · simp [((Nat.prime_dvd_prime_iff_eq hp hv).mp h)]
  have hc := hgap (i + 1) u v (by omega) (by omega) huv hclose hlo hhi p hmem
  simp only [Nat.add_sub_cancel] at hc
  have hb := hcarry _ _ hp hc
  have hab := Nat.factorization_eq_zero_of_not_dvd ha
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) hu.ne_zero) hv.ne_zero,
    Nat.factorization_mul (by omega) hu.ne_zero]
  simp only [Finsupp.add_apply, hab, zero_add]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · have hz := Nat.factorization_eq_zero_of_not_dvd
        (fun h => (Nat.prime_dvd_prime_iff_eq hp hv).mp h |> fun he => (Nat.ne_of_lt huv) he)
    rw [hz, hp.factorization_self]
    omega
  · have hz := Nat.factorization_eq_zero_of_not_dvd
        (fun h => (Nat.prime_dvd_prime_iff_eq hp hu).mp h |> fun he => (Nat.ne_of_lt huv) he.symm)
    rw [hz, hp.factorization_self]
    omega

end OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1
