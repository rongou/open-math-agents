import OMAReductions.R_oeis_a005843_R2

-- Reduction oeis-a005843.R2.H2.R2 of step oeis-a005843.R2.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a005843_R2_H2_R2

/-- Sieve the complement of a prime up to the cube root of the even target. -/
def H1 : Prop :=
  ∀ n : ℕ, 51 < n → ∃ p ≤ n, p.Prime ∧ 2*n < (2*n-p).minFac ^ 3

/-- A surviving semiprime can be replaced by a complement with a larger least factor. -/
def H2 : Prop :=
  ∀ n p : ℕ, 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)
theorem semiprime_below_cube {m p : ℕ} (hm : 1 < m) (composite : ¬m.Prime)
    (lower : p ≤ m.minFac) (upper : m < p ^ 3) : m.IsSemiprime := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨d, eq⟩ := Nat.minFac_dvd m
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := by omega
    rw [zero, Nat.mul_zero] at eq
    omega
  have nonunit : d ≠ 1 := by
    intro hd
    have same : m = m.minFac := by simpa only [hd, Nat.mul_one] using eq
    exact composite (same.symm ▸ prime)
  have dprime : d.Prime := by
    by_contra bad
    have dq := Nat.minFac_prime nonunit
    have divides : d ∣ m := ⟨m.minFac, eq.trans (Nat.mul_comm _ _)⟩
    have factor := Nat.minFac_le_of_dvd dq.two_le ((Nat.minFac_dvd d).trans divides)
    have square := Nat.minFac_sq_le_self positive bad
    have product : p * p^2 ≤ m.minFac * d :=
      Nat.mul_le_mul lower ((Nat.pow_le_pow_left (lower.trans factor) 2).trans square)
    have cubed : p^3 ≤ m := by
      calc
        p^3 = p * p^2 := by ring
        _ ≤ m.minFac * d := product
        _ = m := eq.symm
    exact (not_lt_of_ge cubed) upper
  exact eq.symm ▸ prime.mul_isAlmostPrime_two dprime

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2.H2 := by
  intro sieve lift n hn
  obtain ⟨seed, hseed, seedPrime, seedCube⟩ := sieve n hn
  let primes := (Finset.Iic n).filter Nat.Prime
  have mem (p : ℕ) : p ∈ primes ↔ p ≤ n ∧ p.Prime := by simp [primes]
  have seedMem := (mem seed).mpr ⟨hseed, seedPrime⟩
  obtain ⟨p, hp, maximal⟩ :=
    primes.exists_max_image (fun t => (2*n-t).minFac) ⟨seed, seedMem⟩
  obtain ⟨hpLe, hpPrime⟩ := (mem p).mp hp
  have cube := seedCube.trans_le (Nat.pow_le_pow_left (maximal seed seedMem) 3)
  refine ⟨p, 2*n-p, hpPrime, ?_, by omega⟩
  by_contra composite
  have semi := semiprime_below_cube (by omega : 1 < 2*n-p) composite
    (le_refl _) ((Nat.sub_le _ _).trans_lt cube)
  obtain ⟨p', hp'Le, hp'Prime, improves⟩ := lift n p hn hpLe hpPrime semi cube
  exact (not_lt_of_ge (maximal p' ((mem p').mpr ⟨hp'Le, hp'Prime⟩))) improves

end OMA.R_oeis_a005843_R2_H2_R2
