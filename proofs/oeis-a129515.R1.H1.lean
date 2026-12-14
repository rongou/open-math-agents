import OMAReductions.R_oeis_a129515_R1

-- Step oeis-a129515.R1.H1: hypothesis H1 of reduction oeis-a129515.R1
-- Credit: @absane

/-!
One term covers every bound: `m = 2 ^ 209 - 1` with `k = m + 1 = 2 ^ 209`. By the parent's
`samePrimeFactors_succ_of_dvd` it suffices that every prime factor of `m + 1 = 2 ^ 209` divides
`centralBinom (m + 1)` (only `2`, and central binomials are even) and every prime factor of
`2 (2 m + 1) = 2 (2 ^ 210 - 1)` divides `centralBinom m`.
`2 ^ 210 - 1 = 3^2 · 7^2 · 11 · 31 · 43 · 71 · 127 · 151 · 211 · 281 · 331 · 337 · 5419 · 29191 ·
86171 · 106681 · 122921 · 152041 · 664441 · 1564921`, and for each of these primes `p` an explicit
level `i` has a Kummer carry `p ^ i ≤ 2 (m % p ^ i)` (parent's `dvd_centralBinom_iff_carry`).
-/

namespace OMA.A129515H1

open OMA.S_oeis_a129515 OMA.R_oeis_a129515_R1

/-- Prime factors of `2 ^ 210 - 1` with a carry level for `m = 2 ^ 209 - 1`. -/
def F : List (ℕ × ℕ × ℕ) :=
  [(3, 2, 3), (7, 2, 4), (11, 1, 2), (31, 1, 3), (43, 1, 5), (71, 1, 2), (127, 1, 2), (151, 1, 2),
    (211, 1, 4), (281, 1, 2), (331, 1, 7), (337, 1, 2), (5419, 1, 3), (29191, 1, 3),
    (86171, 1, 2), (106681, 1, 2), (122921, 1, 4), (152041, 1, 2), (664441, 1, 5),
    (1564921, 1, 2)]

theorem F_prod : 2 * (2 * (2 ^ 209 - 1) + 1) = 2 * (F.map fun x => x.1 ^ x.2.1).prod := by
  norm_num [F]

theorem F_prime : ∀ x ∈ F, x.1.Prime := by
  intro x hx
  simp only [F, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem F_carry : ∀ x ∈ F, 0 < x.2.2 ∧
    x.1 ^ x.2.2 ≤ 2 * ((2 ^ 209 - 1) % x.1 ^ x.2.2) := by
  intro x hx
  simp only [F, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide +kernel⟩

theorem mem_of_dvd {p : ℕ} (hp : p.Prime) : ∀ L : List (ℕ × ℕ × ℕ), (∀ x ∈ L, x.1.Prime) →
    p ∣ (L.map fun x => x.1 ^ x.2.1).prod → ∃ x ∈ L, x.1 = p
  | [], _, h => by simp at h; exact absurd h hp.ne_one
  | x :: L, hL, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact ⟨x, List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hp
        (hL x (List.mem_cons_self ..))).mp (hp.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨y, hy, hyp⟩ := mem_of_dvd hp L (fun y hy => hL y (List.mem_cons_of_mem _ hy)) h
      exact ⟨y, List.mem_cons_of_mem _ hy, hyp⟩

end OMA.A129515H1

open OMA.A129515H1 OMA.R_oeis_a129515_R1 in
theorem OMA.solution : OMA.R_oeis_a129515_R1.H1 := by
  intro N hN
  refine ⟨2 ^ 209 - 1, by omega, 2 ^ 209 - 1 + 1, by omega, ?_⟩
  apply samePrimeFactors_succ_of_dvd
  · intro p hp hd
    rw [show 2 ^ 209 - 1 + 1 = 2 ^ 209 by norm_num] at hd ⊢
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)]
    exact Nat.two_dvd_centralBinom_of_one_le (by norm_num)
  · intro p hp hd
    rw [F_prod] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2]
      exact Nat.two_dvd_centralBinom_of_one_le (by norm_num)
    · obtain ⟨x, hx, rfl⟩ := mem_of_dvd hp F F_prime hd
      exact (dvd_centralBinom_iff_carry hp).mpr ⟨x.2.2, F_carry x hx⟩
