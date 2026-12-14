import OMAReductions.R_oeis_a092940_R1

-- Reduction oeis-a092940.R1.H2.R1 of step oeis-a092940.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a092940_R1_H2_R1

open OMA.S_oeis_a092940

/-- Prime centers in the class 1 modulo 6, after the possible summand 3 is handled. -/
def H1 : Prop :=
  ∀ m : ℕ, 541 < 6 * m + 1 → Nat.Prime (6 * m + 1) →
    ¬ Nat.Prime (2 * (6 * m + 1) - 3) →
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧
      Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

/-- Prime centers in the class 5 modulo 6, after the possible summand 3 is handled. -/
def H2 : Prop :=
  ∀ m : ℕ, 541 < 6 * m + 5 → Nat.Prime (6 * m + 5) →
    ¬ Nat.Prime (2 * (6 * m + 5) - 3) →
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧
      Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem prime_hundred : prime 100 = 541 := by
  change Nat.nth Nat.Prime 99 = 541
  have hc : Nat.count Nat.Prime 541 = 99 := by decide
  have hp : Nat.Prime 541 := by decide
  simpa only [hc] using (Nat.nth_count hp)

private theorem prime_mod_six {r : ℕ} (hr : r.Prime) (h : 3 < r) :
    r % 6 = 1 ∨ r % 6 = 5 := by
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
  have hmod : r % 3 ≠ 0 := by
    intro hm
    have heq := (hr.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hm)
    omega
  omega

private theorem ne_of_prime_pair {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hsum : p + q = 2 * prime n) : a n ≠ prime n := by
  have hp0 := hp.pos
  have hqmem : q ∈ (Finset.range (2 * prime n)).filter
      (fun t => t.Prime ∧ (2 * prime n - t).Prime) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, ?_⟩
    rwa [show 2 * prime n - q = p by omega]
  have hle : q ≤ a n := Finset.le_sup (f := id) hqmem
  omega

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a092940_R1.H2
  intro n hn
  have hr : (prime n).Prime := Nat.prime_nth_prime (n - 1)
  have hlarge : 541 < prime n := by
    rw [← prime_hundred]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (show 100 - 1 < n - 1 by omega)
  by_cases h3 : Nat.Prime (2 * prime n - 3)
  · exact ne_of_prime_pair Nat.prime_three h3 (by omega) (by omega)
  · let m := prime n / 6
    rcases prime_mod_six hr (by omega) with hc | hc
    · have heq : prime n = 6 * m + 1 := by dsimp [m]; omega
      obtain ⟨d, hd, hdm, hp, hq⟩ :=
        h1 m (heq ▸ hlarge) (heq ▸ hr) (heq ▸ h3)
      exact ne_of_prime_pair hp hq (by omega) (by omega)
    · have heq : prime n = 6 * m + 5 := by dsimp [m]; omega
      obtain ⟨d, hd, hdm, hp, hq⟩ :=
        h2 m (heq ▸ hlarge) (heq ▸ hr) (heq ▸ h3)
      exact ne_of_prime_pair hp hq (by omega) (by omega)

end OMA.R_oeis_a092940_R1_H2_R1
