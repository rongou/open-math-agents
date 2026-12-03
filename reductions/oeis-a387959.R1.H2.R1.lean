import OMAReductions.R_oeis_a387959_R1

-- Reduction oeis-a387959.R1.H2.R1 of step oeis-a387959.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a387959_R1_H2_R1

open OMA.S_oeis_a387959

/-- A restricted binary Goldbach problem for successors of twice an odd prime. -/
def H1 : Prop := ∀ r : ℕ, r.Prime → 3 ≤ r →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

/-- At the other moduli, split the modulus between a prime difference and a shifted sum. -/
def H2 : Prop := ∀ n m : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 9} : Finset ℕ) →
  prime n < m → m < prime (n + 1) → (¬ ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ m = 2 * r) →
  ∃ a b p q : ℕ, m = a * b ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧
    (a : ℤ) ∣ (q : ℤ) - p ∧ (b : ℤ) ∣ (q : ℤ) + p - 2

private lemma index_below {p n : ℕ} (hp : p.Prime) (hlt : p < prime (n + 1)) :
    ∃ i ∈ Set.Icc 1 n, prime i = p := by
  have he := Nat.nth_count hp
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime n := by
    simpa [prime, he] using hlt
  have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h
  exact ⟨Nat.count Nat.Prime p + 1, ⟨by omega, by omega⟩, by simpa [prime] using he⟩

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1.H2 := by
  intro hgold hsplit n hn hexc m hlo hhi
  obtain ⟨p, q, hp, hq, hpq, hqm, hd⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧
      (m : ℤ) ∣ ((q : ℤ) - p) * ((q : ℤ) + p - 2) := by
    by_cases h : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ m = 2 * r
    · obtain ⟨r, hr, hr3, rfl⟩ := h
      obtain ⟨p, q, hp, hq, hpq, hqr, hsum⟩ := hgold r hr hr3
      refine ⟨p, q, hp, hq, hpq, hqr, ?_⟩
      have hs : (q : ℤ) + p - 2 = ((2 * r : ℕ) : ℤ) := by omega
      rw [hs]
      exact dvd_mul_left _ _
    · obtain ⟨a, b, p, q, rfl, hp, hq, hpq, hqm, ha, hb⟩ := hsplit n m hn hexc hlo hhi h
      exact ⟨p, q, hp, hq, hpq, hqm, by exact_mod_cast (mul_dvd_mul ha hb)⟩
  obtain ⟨i, hi, hip⟩ := index_below hp (by omega : p < prime (n + 1))
  obtain ⟨j, hj, hjq⟩ := index_below hq (by omega : q < prime (n + 1))
  have hmod : (p - 1) ^ 2 ≡ (q - 1) ^ 2 [MOD m] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast [Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p),
      Nat.cast_sub (by have := hq.two_le; omega : 1 ≤ q)]
    convert hd using 2 <;> ring
  intro hinj
  have hij := hinj hi hj (by simpa only [hip, hjq] using (show (p - 1) ^ 2 % m = (q - 1) ^ 2 % m from hmod))
  subst j
  omega

end OMA.R_oeis_a387959_R1_H2_R1
