import FormalConjectures.OEIS.«234642»

-- Reduction OeisA234642.conjecture.R3 of Smallest $x$ such that $x \bmod \phi(x) = n$, or $0$ if no such $x$ exists
-- Credit: @AdrienPortier
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Lifted semiprime witnesses. For primes 5 ≤ p < q and exponents a, b, the number
x = p^a * (q^b * (p*q)) satisfies phi(x) = p^a * q^b * (p-1)(q-1) and
x mod phi(x) = p^a * q^b * (p+q-1), with room to spare (twice the remainder is below phi(x)),
so doubling x doubles the remainder.

Hence it suffices that every odd m ≥ 15 has the form p^a * q^b * (p+q-1). This is weaker
than the Goldbach-type hypotheses of reduction R2 (take a = b = 0): an odd m is also covered
when it is p^a * q^b times a value p+q-1, e.g. 105 = 5 * (5+17-1). The two hypotheses split
odd m by its residue mod 4. A direct search found every odd m with 15 ≤ m ≤ 100000
of this form (already with a = b = 0).

The doubling argument and the small cases are adapted from reduction R2 of this problem. -/

namespace OMA.R_OeisA234642_conjecture_R3

open OeisA234642

/-- Odd targets congruent to 1 mod 4 are lifted semiprime remainders. -/
def H1 : Prop := ∀ m : ℕ, m % 4 = 1 → 15 ≤ m →
  ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p^a * q^b * (p + q - 1) = m

/-- Odd targets congruent to 3 mod 4 are lifted semiprime remainders. -/
def H2 : Prop := ∀ m : ℕ, m % 4 = 3 → 15 ≤ m →
  ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p^a * q^b * (p + q - 1) = m

theorem totient_pow_mul {p n : ℕ} (hp : p.Prime) (h : p ∣ n) (a : ℕ) :
    (p^a * n).totient = p^a * n.totient := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show p^(a+1) * n = p * (p^a * n) by ring,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right h _), ih]
    ring

theorem base_facts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (hlt : p < q) :
    p*q = (p*q).totient + (p+q-1) ∧ 2*(p+q-1) < (p*q).totient ∧ 2 < p*q := by
  have h7 : 7 ≤ q := by
    have hoq := hq.odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := hoq; omega
  have ht := Nat.totient_mul (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.dvd_prime hq).mp h |>.elim hp.ne_one (Nat.ne_of_lt hlt)))
  rw [Nat.totient_prime hp, Nat.totient_prime hq] at ht
  have hp1 : p-1+1=p := by omega
  have hq1 : q-1+1=q := by omega
  have hs : p + q = (p+q-1) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]; nlinarith [congrArg₂ Nat.mul hp1 hq1, hs]
  · rw [ht]
    nlinarith [Nat.mul_le_mul (show 2 ≤ p-3 by omega) (show 4 ≤ q-3 by omega),
      congrArg₂ Nat.mul (show p-3+2=p-1 by omega) (show q-3+2=q-1 by omega), hs]
  · nlinarith [Nat.mul_le_mul h5 h7]

theorem lifted_witness {p q a b m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hlt : p < q) (hs : p^a * q^b * (p + q - 1) = m) :
    Odd (p^a * (q^b * (p*q))) ∧ 2 < p^a * (q^b * (p*q)) ∧
      ModTotientEq m (p^a * (q^b * (p*q))) ∧
      (p^a * (q^b * (p*q))) % ((p^a * (q^b * (p*q))).totient/2) = m := by
  obtain ⟨hn0, hb, h2⟩ := base_facts hp hq h5 hlt
  have hop := hp.odd_of_ne_two (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have htq : (q^b * (p*q)).totient = q^b * (p*q).totient :=
    totient_pow_mul hq (dvd_mul_left q p) b
  have htp : (p^a * (q^b * (p*q))).totient = p^a * q^b * (p*q).totient := by
    rw [totient_pow_mul hp (dvd_mul_of_dvd_right (dvd_mul_right p q) _) a, htq]; ring
  have hTeven : 2 ∣ (p*q).totient := (Nat.totient_even h2).two_dvd
  generalize hT : (p*q).totient = T at hn0 hb htp hTeven
  generalize hd : p^a * q^b = d at hs htp
  have hdpos : 0 < d := by rw [← hd]; exact Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hx : p^a * (q^b * (p*q)) = d * T + m := by
    rw [← hs, ← hd, show p^a * (q^b * (p*q)) = p^a * q^b * (p*q) by ring, hn0]; ring
  have hbound : 2 * m < d * T := by
    have := mul_lt_mul_of_pos_left hb hdpos
    rw [← hs]; nlinarith [this]
  have hdT : 2 ∣ d * T := dvd_mul_of_dvd_right hTeven d
  have hlarge : 2 < p^a * (q^b * (p*q)) := by
    have hTd : T ≤ d * T := by nlinarith
    rw [hx]; omega
  refine ⟨hop.pow.mul (hoq.pow.mul (hop.mul hoq)), hlarge, ⟨?_, ?_⟩, ?_⟩
  · rw [htp]; omega
  · rw [htp]; nth_rw 1 [hx]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [htp]
    have hrepr : p^a * (q^b * (p*q)) = m + 2 * ((d * T) / 2) := by rw [hx]; omega
    nth_rw 1 [hrepr]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8000 in
private theorem odd_witness (h1 : H1) (h3 : H2) {m : ℕ} (hm : Odd m) :
    ∃ u : ℕ, Odd u ∧ 2 < u ∧ ModTotientEq m u ∧ u % (u.totient/2) = m := by
  obtain ⟨k, rfl⟩ := hm
  by_cases hk : k < 7
  · interval_cases k
    · exact ⟨5, by decide⟩
    · exact ⟨195, by decide⟩
    · exact ⟨25, by decide⟩
    · exact ⟨49, by decide⟩
    · exact ⟨105, by decide⟩
    · exact ⟨35, by decide⟩
    · exact ⟨169, by decide⟩
  have h15 : 15 ≤ 2*k+1 := by omega
  have hmod : (2*k+1) % 4 = 1 ∨ (2*k+1) % 4 = 3 := by omega
  rcases hmod with hm1 | hm3
  · obtain ⟨p, q, a, b, h5, hlt, pp, qp, hs⟩ := h1 (2*k+1) hm1 h15
    exact ⟨_, lifted_witness pp qp h5 hlt hs⟩
  · obtain ⟨p, q, a, b, h5, hlt, pp, qp, hs⟩ := h3 (2*k+1) hm3 h15
    exact ⟨_, lifted_witness pp qp h5 hlt hs⟩

private theorem even_witness (h1 : H1) (h3 : H2) (m : ℕ) (hm : 0 < m) :
    ∃ u : ℕ, Even u ∧ ModTotientEq (2*m) u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k, rfl⟩ := he
      obtain ⟨u, hu, hpos, hrem⟩ := ih k (by omega) (by omega)
      refine ⟨2*u, even_two_mul _, ?_⟩
      unfold ModTotientEq
      rw [Nat.totient_two_mul_of_even hu, Nat.mul_mod_mul_left, hrem]
      constructor <;> omega
    · obtain ⟨u,hu,hlarge,hpos,hrem⟩ := odd_witness h1 h3 ho
      have he := (Nat.totient_even hlarge).two_dvd
      have heq : u.totient = 2 * (u.totient / 2) := by omega
      refine ⟨2*u, even_two_mul _, ?_⟩
      unfold ModTotientEq
      rw [Nat.totient_two_mul_of_odd hu]
      refine ⟨hpos.1, ?_⟩
      conv_lhs => rw [heq, Nat.mul_mod_mul_left, hrem]

theorem main : H1 → H2 → type_of% @OeisA234642.conjecture := by
  intro h1 h3 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a_0]
  have h : ∃ u, ModTotientEq n u := by
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k,rfl⟩ := he
      obtain ⟨u,_,hu⟩ := even_witness h1 h3 k (by omega)
      exact ⟨u, by simpa [two_mul] using hu⟩
    · obtain ⟨u,_,_,hu,_⟩ := odd_witness h1 h3 ho
      exact ⟨u, hu⟩
  exact Nat.totient_pos.mp (Nat.sInf_mem h).1

end OMA.R_OeisA234642_conjecture_R3
