import OMAReductions.R_oeis_a078611_R3

-- Credit: @Aranduil
-- At the fifth-root cutoff the dimension-one lower sieve gives an
-- asymptotic lower constant 8*C2*log(3/2), greater than 2. A prime q
-- counted in H2 is lost at exactly one medium prime, minFac (2*p-q).
namespace OMA.R_oeis_a078611_R3_H1_R1

/-- Enough prime lower endpoints survive the fifth-root cutoff. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 9781 < p → ¬ (2 * p - 3).Prime → ¬ (2 * p - 5).Prime →
    let kept := (Finset.range p).filter fun q => q.Prime ∧ 2 * p < (2 * p - q).minFac ^ 5
    2 * (p : ℝ) < Real.log p ^ 2 * kept.card

/-- The candidates lost before the cube-root cutoff fit under the same bound. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 9781 < p → ¬ (2 * p - 3).Prime → ¬ (2 * p - 5).Prime →
    let lost := (Finset.range p).filter fun q =>
      q.Prime ∧ 2 * p < (2 * p - q).minFac ^ 5 ∧ (2 * p - q).minFac ^ 3 ≤ 2 * p
    Real.log p ^ 2 * lost.card ≤ 2 * (p : ℝ)

lemma coprime_certificate {n : ℕ} (hn : n < 141 ^ 2) (hlarge : 140 < n)
    (hc : n.Coprime (Nat.factorial 140)) : n.Prime := by
  by_contra hcomp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
  have hd : n.minFac ≤ 140 := by
    by_contra! hbig
    have := Nat.pow_le_pow_left (show 141 ≤ n.minFac by omega) 2
    omega
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd n)
    (Nat.dvd_factorial hp.pos hd))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- The finite bridge holds for composite centers as well. The factorial
contains every possible least factor of a composite endpoint in range. -/
lemma finite_pair {p : ℕ} (h3 : 3 < p) (hp : p ≤ 9781) :
    ∃ q < p, q.Prime ∧ (2 * p - q).Prime := by
  let primes : List ℕ :=
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
     139, 149, 151, 157, 163, 167, 173]
  let test := fun n : ℕ =>
    if n ≤ 140 then decide n.Prime else decide (n.Coprime (Nat.factorial 140))
  let check := fun m : ℕ => decide (m ≤ 3) ||
    primes.any (fun q => decide (q < m) && test (2 * m - q))
  have primeList : primes.all (fun q => decide q.Prime) = true := by
    dsimp only [primes]
    decide +kernel
  have blocks (group : ℕ) (hg : group < 10) :
      (List.range 8).all (fun j => (List.range 128).all (fun i =>
        check (1024 * group + 128 * j + i))) = true := by
    dsimp only [check, test, primes]
    interval_cases group <;> decide +kernel
  have hb := List.all_eq_true.mp (blocks (p / 1024) (by omega)) (p % 1024 / 128)
    (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp hb (p % 128) (List.mem_range.mpr (by omega))
  rw [show 1024 * (p / 1024) + 128 * (p % 1024 / 128) + p % 128 = p by omega] at hi
  have hany : primes.any (fun q => decide (q < p) && test (2*p-q)) = true := by
    simpa [check, Nat.not_le.mpr h3] using hi
  obtain ⟨q, hmem, hq⟩ := List.any_eq_true.mp hany
  have hprime := of_decide_eq_true (List.all_eq_true.mp primeList q hmem)
  obtain ⟨hqp, hr⟩ := Bool.and_eq_true_iff.mp hq
  refine ⟨q, of_decide_eq_true hqp, hprime, ?_⟩
  by_cases h : 2*p-q ≤ 140
  · simpa [test, h] using hr
  · exact coprime_certificate (by omega) (by omega) (by simpa [test, h] using hr)

theorem main : H1 → H2 → OMA.R_oeis_a078611_R3.H1 := by
  intro lower upper p hp hp5 h3 h5
  by_cases hsmall : p ≤ 9781
  · obtain ⟨q, hqp, hq, hr⟩ := finite_pair (by omega) hsmall
    refine ⟨q, hqp, hq, ?_⟩
    rw [hr.minFac_eq]
    calc
      2 * p < 2 * (2*p-q) := by omega
      _ ≤ (2*p-q)^2 := by simpa [pow_two] using Nat.mul_le_mul_right (2*p-q) hr.two_le
      _ ≤ (2*p-q)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlo := lower p hp (by omega) h3 h5
  have hup := upper p hp (by omega) h3 h5
  by_contra! hnone
  let kept := (Finset.range p).filter fun q => q.Prime ∧ 2*p < (2*p-q).minFac^5
  let lost := (Finset.range p).filter fun q =>
    q.Prime ∧ 2*p < (2*p-q).minFac^5 ∧ (2*p-q).minFac^3 ≤ 2*p
  have heq : kept = lost := by
    ext q
    simp only [kept, lost, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqp, hq, hr⟩
      exact ⟨hqp, hq, hr, hnone q hqp hq⟩
    · rintro ⟨hqp, hq, hr, _⟩
      exact ⟨hqp, hq, hr⟩
  change 2 * (p : ℝ) < Real.log p ^ 2 * kept.card at hlo
  change Real.log p ^ 2 * lost.card ≤ 2 * (p : ℝ) at hup
  rw [heq] at hlo
  exact (not_lt_of_ge hup) hlo

end OMA.R_oeis_a078611_R3_H1_R1
