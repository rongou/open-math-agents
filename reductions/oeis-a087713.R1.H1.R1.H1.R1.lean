import OMAReductions.R_oeis_a087713_R1_H1_R1

-- Credit: @TheBeems

/-!
# A087713: prime witnesses for both neighbours

For each prime factor at least five of either neighbour of a prime `p`, seek
a prime `r` at least as large with a prime neighbour of `2 * r` at most `p`.
The least prime whose term reaches a given threshold relates this condition
to the strict-record bound in the parent reduction.
-/

namespace OMA.R_oeis_a087713_R1_H1_R1_H1_R1

open OMA.S_oeis_a087713

/-- A prime factor of the upper neighbour admits a prime witness by the current position. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

/-- A prime factor of the lower neighbour admits a prime witness by the current position. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q → q ∣ p - 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

section

-- Helper adapted from @survexman.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a087713.R2.lean#L31-L40 (via LTS Wiki)
private theorem term_mem (p : ℕ) (hp : p.Prime) :
    termAtPrime p ∈ ((p - 1) * (p + 1)).primeFactors := by
  have h2 := hp.two_le
  have h1 : 1 < (p - 1) * (p + 1) := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr h1) id
  unfold termAtPrime
  rw [he]
  exact hi

-- Helper adapted from @survexman.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a087713.R2.lean#L43-L64 (via LTS Wiki)
private theorem fac_bound (r t : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r)
    (ht : t ∈ ((r - 1) * (r + 1)).primeFactors) : 2 * t ≤ r + 1 := by
  have htp : t.Prime := Nat.prime_of_mem_primeFactors ht
  have htd : t ∣ (r - 1) * (r + 1) := Nat.dvd_of_mem_primeFactors ht
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h <;> omega
  have ht2 := htp.two_le
  rcases htp.dvd_mul.mp htd with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · omega
      · have : t = r - 1 := by omega
        rcases htp.eq_two_or_odd with h | h <;> omega
    · have := Nat.mul_le_mul_left t hk2
      omega
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · omega
      · have : t = r + 1 := by omega
        rcases htp.eq_two_or_odd with h | h <;> omega
    · have := Nat.mul_le_mul_left t hk2
      omega

-- Helper adapted from @survexman.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a087713.R2.lean#L78-L85 (via LTS Wiki)
private theorem term_ge (p q : ℕ) (hp : 2 ≤ p) (hq : q.Prime)
    (h : q ∣ (p - 1) * (p + 1)) : q ≤ termAtPrime p := by
  have hmem : q ∈ ((p - 1) * (p + 1)).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hq, h, ?_⟩
    have : 0 < p - 1 := by omega
    positivity
  exact Finset.le_sup (f := id) hmem

private theorem term_dvd (p q : ℕ) (hp : p.Prime) (hterm : termAtPrime p = q) :
    q ∣ (p - 1) * (p + 1) := by
  rw [← hterm]
  exact Nat.dvd_of_mem_primeFactors (term_mem p hp)

private theorem witness_of_record_bound (hbound : OMA.R_oeis_a087713_R1_H1_R1.H1)
    (p q : ℕ) (hp : p.Prime) (hq5 : 5 ≤ q) (hqp : q ≤ termAtPrime p) :
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1) := by
  classical
  have hex : ∃ t : ℕ, t.Prime ∧ q ≤ termAtPrime t := ⟨p, hp, hqp⟩
  let u := Nat.find hex
  have hu : u.Prime ∧ q ≤ termAtPrime u := Nat.find_spec hex
  have hup : u ≤ p := Nat.find_min' hex (show p.Prime ∧ q ≤ termAtPrime p from ⟨hp, hqp⟩)
  let r := termAtPrime u
  have hqr : q ≤ r := hu.2
  have hr : r.Prime := OMA.R_oeis_a087713_R1.term_prime u hu.1
  have hrec : ∀ t < u, t.Prime → termAtPrime t < r := by
    intro t htu ht
    have hlt : termAtPrime t < q := by
      exact lt_of_not_ge (fun hge => Nat.find_min hex htu ⟨ht, hge⟩)
    exact lt_of_lt_of_le hlt hqr
  have hu2 : u ≠ 2 := by
    intro heq
    have hq3 := hu.2
    rw [heq, OMA.R_oeis_a087713_R1.term_two] at hq3
    omega
  have huodd : u % 2 = 1 := by rcases hu.1.eq_two_or_odd with h | h <;> omega
  have hu3 : 3 ≤ u := by
    have := hu.1.two_le
    omega
  have hnear : (2 * r - 1).Prime ∨ (2 * r + 1).Prime :=
    OMA.R_oeis_a087713_R1_H1_R1.main hbound
      (fun t v ht _ hv => term_dvd t v ht hv) u r hu.1 hr (by omega) rfl hrec
  have hsize : 2 * r ≤ u + 1 := fac_bound u r hu.1 hu3 (term_mem u hu.1)
  by_cases heq : u + 1 = 2 * r
  · exact ⟨r, u, hr, hqr, hu.1, hup, Or.inl heq⟩
  · rcases hnear with hminus | hplus
    · exact ⟨r, 2 * r - 1, hr, hqr, hminus, by omega, Or.inl (by omega)⟩
    · exact ⟨r, 2 * r + 1, hr, hqr, hplus, by omega, Or.inr rfl⟩

private theorem criterion : OMA.R_oeis_a087713_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro hbound
    constructor
    · intro p q hp hq hq5 hd
      exact witness_of_record_bound hbound p q hp hq5
        (term_ge p q hp.two_le hq (Dvd.dvd.mul_left hd (p - 1)))
    · intro p q hp hq hq5 hd
      exact witness_of_record_bound hbound p q hp hq5
        (term_ge p q hp.two_le hq (Dvd.dvd.mul_right hd (p + 1)))
  · rintro ⟨hplus, hminus⟩ p q hp hq hq2 hterm hrec hlate
    have hq3 : q ≠ 3 := by
      intro heq
      have htwo : 2 < p := by omega
      have hprev := hrec 2 htwo Nat.prime_two
      rw [OMA.R_oeis_a087713_R1.term_two, heq] at hprev
      omega
    have hqodd : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
    have hq5 : 5 ≤ q := by
      have := hq.two_le
      omega
    have hw :
        ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1) := by
      rcases hq.dvd_mul.mp (term_dvd p q hp hterm) with hd | hd
      · exact hminus p q hp hq hq5 hd
      · exact hplus p q hp hq hq5 hd
    obtain ⟨r, s, hr, hqr, hs, hsp, hnear⟩ := hw
    have hdiv : r ∣ (s - 1) * (s + 1) := by
      rcases hnear with h | h
      · exact Dvd.dvd.mul_left ⟨2, by omega⟩ (s - 1)
      · exact Dvd.dvd.mul_right ⟨2, by omega⟩ (s + 1)
    have hrterm : r ≤ termAtPrime s := term_ge s r hs.two_le hr hdiv
    have hse : s = p := by
      by_contra hne
      have hst : s < p := lt_of_le_of_ne hsp hne
      exact (not_lt_of_ge (hqr.trans hrterm)) (hrec s hst hs)
    rw [hse, hterm] at hrterm
    have hre : r = q := le_antisymm hrterm hqr
    rw [hse, hre] at hnear
    rcases hnear with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a087713_R1_H1_R1.H1 := by
  exact fun h k => criterion.mpr ⟨h, k⟩

end

end OMA.R_oeis_a087713_R1_H1_R1_H1_R1
