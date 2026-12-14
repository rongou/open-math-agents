import OMAStatements.S_oeis_a143697
import Mathlib

-- Problem: OEIS A143697 (T. D. Noe's claim, conditional on the stated Goldbach-type hypothesis).
-- Upstream: statements/oeis-a143697.lean (declaration OMA.S_oeis_a143697.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `n^2 - k^2 = (n-k)(n+k)`. If this equals `p*q` with primes `p < q`, then either `n - k = 1`
(so `k = n - 1`), or `n - k = p` and `n + k = q`; hence the least admissible `k` is the least
`k > 0` with `n ± k` prime, i.e. `A082467 n` (which exists by the hypothesis). Reading `p = n - k`
gives the largest prime `p < n` with `2n - p` prime, i.e. `A078587 n = n - A082467 n`. -/


open OMA.S_oeis_a143697

theorem odd_of_ne (n K : ℕ) (hn : 4 ≤ n) (hK : K < n) (hp : (n - K).Prime) (hq : (n + K).Prime) :
    Odd (n - K) ∧ Odd (n + K) := by
  constructor
  · rcases hp.eq_two_or_odd' with h | h
    · exfalso
      have h2 : n + K = 2 * (n - 1) := by omega
      rw [h2] at hq
      have := (Nat.prime_mul_iff.mp hq)
      rcases this with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · omega
    · exact h
  · rcases hq.eq_two_or_odd' with h | h
    · omega
    · exact h

theorem factor_cases (s t p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hst : s < t)
    (h2 : 2 ≤ s) (h : s * t = p * q) : s = p ∧ t = q := by
  have hdvd : p ∣ s * t := ⟨q, h.symm ▸ rfl⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with ⟨s', rfl⟩ | ⟨t', rfl⟩
  · have hp0 : 0 < p := hp.pos
    have e : s' * t = q := by
      have : p * (s' * t) = p * q := by rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    rw [← e] at hq
    rcases Nat.prime_mul_iff.mp hq with ⟨_, h4⟩ | ⟨_, h4⟩
    · subst h4
      have : p * s' ≥ p * 2 := by omega
      nlinarith
    · subst h4
      constructor
      · ring
      · omega
  · have hp0 : 0 < p := hp.pos
    have e : s * t' = q := by
      have : p * (s * t') = p * q := by rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    rw [← e] at hq
    rcases Nat.prime_mul_iff.mp hq with ⟨_, h4⟩ | ⟨_, h4⟩
    · subst h4
      exfalso
      have : s * 1 = q := e
      omega
    · omega

theorem sq_id (n K : ℕ) (h : K ≤ n) : K ^ 2 + (n - K) * (n + K) = n ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = K + d := ⟨n - K, by omega⟩
  rw [show K + d - K = d by omega]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a143697.main := by
  intro hG n hn
  obtain ⟨k1, hk1⟩ := hG n hn
  have hKmem : 0 < A082467 n ∧ A082467 n < n ∧ (n - A082467 n).Prime ∧ (n + A082467 n).Prime :=
    Nat.sInf_mem (s := {k | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime}) ⟨k1, hk1⟩
  have hKle : ∀ k, 0 < k → k < n → (n - k).Prime → (n + k).Prime → A082467 n ≤ k :=
    fun k h1 h2 h3 h4 => Nat.sInf_le ⟨h1, h2, h3, h4⟩
  obtain ⟨hK0, hKn, hKp, hKq⟩ := hKmem
  obtain ⟨hodd1, hodd2⟩ := odd_of_ne n (A082467 n) hn hKn hKp hKq
  have hmemA : A082467 n ^ 2 ∈ {m | ∃ k p q : ℕ, m = k ^ 2 ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      p < q ∧ k ^ 2 + p * q = n ^ 2} := by
    refine ⟨A082467 n, n - A082467 n, n + A082467 n, rfl, hKp, hKq, hodd1, hodd2, by omega, ?_⟩
    exact sq_id n (A082467 n) hKn.le
  refine ⟨le_antisymm (Nat.sInf_le hmemA) ?_, ?_⟩
  · apply le_csInf ⟨_, hmemA⟩
    rintro m ⟨k, p, q, rfl, hp, hq, _, _, hpq, heq⟩
    apply Nat.pow_le_pow_left
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hkn : k < n := by
      by_contra hc
      push_neg at hc
      have : n ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hc 2
      nlinarith
    have hk0 : 0 < k := by
      by_contra hc
      have hk : k = 0 := by omega
      subst hk
      have h1 : p * q = n ^ 2 := by simpa using heq
      have hpn : p ∣ n := hp.dvd_of_dvd_pow (n := 2) ⟨q, by rw [← h1]⟩
      obtain ⟨c, hc⟩ := hpn
      rw [hc] at h1
      have hpq' : p ∣ q := by
        have : p * q = p * (p * c ^ 2) := by rw [h1]; ring
        have := Nat.eq_of_mul_eq_mul_left hp.pos this
        exact ⟨c ^ 2, this⟩
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq'
      omega
    have hst : (n - k) * (n + k) = p * q := by
      have h3 := sq_id n k hkn.le
      rw [← heq] at h3
      exact Nat.add_left_cancel h3
    by_cases hs1 : n - k = 1
    · omega
    · obtain ⟨e1, e2⟩ := factor_cases (n - k) (n + k) p q hp hq hpq (by omega) (by omega) hst
      exact hKle k hk0 hkn (e1 ▸ hp) (e2 ▸ hq)
  · apply IsGreatest.csSup_eq
    constructor
    · refine ⟨by omega, hKp, ?_⟩
      rw [show 2 * n - (n - A082467 n) = n + A082467 n by omega]
      exact hKq
    · rintro p ⟨hpn, hp, hp2⟩
      have h2 := hp.two_le
      have := hKle (n - p) (by omega) (by omega) (by rw [show n - (n - p) = p by omega]; exact hp)
        (by rw [show n + (n - p) = 2 * n - p by omega]; exact hp2)
      omega

