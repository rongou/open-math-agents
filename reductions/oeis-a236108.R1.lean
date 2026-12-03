import OMAStatements.S_oeis_a236108

/-!
Source: https://oeis.org/A236108

Every counterexample has a divisor with exactly three prime factors, counted
with multiplicity, that is itself a counterexample. Such a divisor occurs
precisely when its prime factors and all three pair products are partition
numbers. The two remaining cases are a repeated factor and distinct factors.
-/

namespace OMA.R_oeis_a236108_R1

open OMA.S_oeis_a236108

private theorem dvd_prime_mul_cases {p m d : ℕ} (hp : p.Prime) (hd : d ∣ p * m) :
    d ∣ m ∨ ∃ e, e ∣ m ∧ d = p * e := by
  by_cases h : p ∣ d
  · obtain ⟨e, rfl⟩ := h
    exact Or.inr ⟨e, (mul_dvd_mul_iff_left hp.ne_zero).1 hd, rfl⟩
  · exact Or.inl (((hp.coprime_iff_not_dvd.2 h).symm.dvd_mul_left).1 hd)

private theorem part_one : IsPartNum 1 := ⟨0, Fintype.card_unique⟩

private theorem mem_triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (h : IsPartNum p ∧ IsPartNum q ∧ IsPartNum r ∧
      IsPartNum (p * q) ∧ IsPartNum (p * r) ∧ IsPartNum (q * r)) :
    InSeq (p * (q * r)) := by
  obtain ⟨hP, hQ, hR, hPQ, hPR, hQR⟩ := h
  have hlt : p < p * (q * r) := by
    exact lt_mul_of_one_lt_right hp.pos (by nlinarith [hq.two_le, hr.two_le])
  refine ⟨hp.one_lt.trans hlt,
    Nat.not_prime_of_dvd_of_lt (dvd_mul_right p (q * r)) hp.two_le hlt, ?_⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.1 hd
  rcases dvd_prime_mul_cases hp hdvd with hqr | ⟨e, he, rfl⟩
  · rcases dvd_prime_mul_cases hq hqr with hd' | ⟨f, hf, rfl⟩
    · rcases hr.eq_one_or_self_of_dvd _ hd' with rfl | rfl
      · exact part_one
      · exact hR
    · rcases hr.eq_one_or_self_of_dvd _ hf with rfl | rfl
      · simpa using hQ
      · exact hQR
  · rcases dvd_prime_mul_cases hq he with he' | ⟨f, hf, rfl⟩
    · rcases hr.eq_one_or_self_of_dvd _ he' with rfl | rfl
      · simpa using hP
      · exact hPR
    · rcases hr.eq_one_or_self_of_dvd _ hf with rfl | rfl
      · simpa using hPQ
      · exact (lt_irrefl _ hdlt).elim

private theorem triple_not_pair {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ha : a.Prime) (hb : b.Prime) : p * (q * r) ≠ a * b := by
  intro he
  have hd : p ∣ a * b := he ▸ dvd_mul_right p (q * r)
  have hqr : ¬ (q * r).Prime := by
    apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right q r) hq.two_le
    exact lt_mul_of_one_lt_right hq.pos hr.one_lt
  rcases hp.dvd_mul.1 hd with hpa | hpb
  · have := (Nat.prime_dvd_prime_iff_eq hp ha).1 hpa
    subst a
    exact hqr ((mul_left_cancel₀ hp.ne_zero he) ▸ hb : (q * r).Prime)
  · have := (Nat.prime_dvd_prime_iff_eq hp hb).1 hpb
    subst b
    rw [mul_comm a p] at he
    exact hqr ((mul_left_cancel₀ hp.ne_zero he) ▸ ha : (q * r).Prime)

private theorem part_of_lt_dvd {n d : ℕ} (hn : InSeq n) (hd : d ∣ n)
    (hlt : d < n) : IsPartNum d :=
  hn.2.2 d (Nat.mem_properDivisors.2 ⟨hd, hlt⟩)

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum (p * p) ∧ IsPartNum (p * q))

def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum r ∧
      IsPartNum (p * q) ∧ IsPartNum (p * r) ∧ IsPartNum (q * r))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236108.main := by
  intro h₁ h₂ n hn
  have hnn : 1 < n := hn.1
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hnn.ne'
  have hk1 : 1 < k := by
    have hp' := hp.two_le
    by_contra! hh
    interval_cases k
    · simp at hk
      omega
    · rw [Nat.mul_one] at hk
      exact hn.2.1 (hk ▸ hp)
  obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd hk1.ne'
  have hprod : n = p * (q * r) := by rw [hk, hr]
  have hpn : p < n := by
    rw [hk]
    exact lt_mul_of_one_lt_right hp.pos hk1
  have hqn : q < n := by
    have hqk := Nat.le_of_dvd (Nat.zero_lt_of_lt hk1) (hr ▸ dvd_mul_right q r : q ∣ k)
    rw [hk, mul_comm]
    exact hqk.trans_lt (lt_mul_of_one_lt_right (by omega) hp.one_lt)
  have hP := part_of_lt_dvd hn (hk ▸ dvd_mul_right p k : p ∣ n) hpn
  have hQ := part_of_lt_dvd hn (hprod ▸ ⟨p * r, by ac_rfl⟩ : q ∣ n) hqn
  by_cases hr1 : r = 1
  · exact ⟨p, q, hp, hq, hP, hQ, by simpa [hr1] using hprod⟩
  obtain ⟨s, hs, t, ht⟩ := Nat.exists_prime_and_dvd hr1
  have htriple : p * (q * s) ∣ n := ⟨t, by rw [hprod, ht]; ac_rfl⟩
  have hparts {d e : ℕ} (hd : d * e = p * (q * s)) (hdp : 0 < d) (he : 1 < e) :
      IsPartNum d := by
    have hnpos := Nat.zero_lt_of_lt hnn
    have hh := Nat.le_of_dvd hnpos htriple
    rw [← hd] at hh
    exact part_of_lt_dvd hn (dvd_trans (hd ▸ dvd_mul_right d e : d ∣ p * (q * s)) htriple)
      ((lt_mul_of_one_lt_right hdp he).trans_le hh)
  have hS := hparts (d := s) (e := p*q) (by ac_rfl) hs.pos (by nlinarith [hp.two_le,hq.two_le])
  have hPQ := hparts (d := p*q) (e := s) (by ac_rfl) (Nat.mul_pos hp.pos hq.pos) hs.one_lt
  have hPS := hparts (d := p*s) (e := q) (by ac_rfl) (Nat.mul_pos hp.pos hs.pos) hq.one_lt
  have hQS := hparts (d := q*s) (e := p) (by ac_rfl) (Nat.mul_pos hq.pos hs.pos) hp.one_lt
  exfalso
  by_cases hpq' : p = q
  · subst q
    exact h₁ p s hp hs ⟨hP, hS, hPQ, hPS⟩
  by_cases hps : p = s
  · subst s
    exact h₁ p q hp hq ⟨hP, hQ, hPS, hPQ⟩
  by_cases hqs : q = s
  · subst s
    exact h₁ q p hq hp ⟨hQ, hP, hQS, by simpa [mul_comm] using hPQ⟩
  exact h₂ p q s hp hq hs hpq' hps hqs ⟨hP, hQ, hS, hPQ, hPS, hQS⟩

theorem converse (h : type_of% @OMA.S_oeis_a236108.main) : H1 ∧ H2 := by
  constructor
  · rintro p q hp hq ⟨hP, hQ, hPP, hPQ⟩
    obtain ⟨a, b, ha, hb, _, _, he⟩ := h _ (mem_triple hp hp hq ⟨hP, hP, hQ, hPP, hPQ, hPQ⟩)
    exact triple_not_pair hp hp hq ha hb he
  · intro p q r hp hq hr _ _ _ ht
    obtain ⟨a, b, ha, hb, _, _, he⟩ := h _ (mem_triple hp hq hr ht)
    exact triple_not_pair hp hq hr ha hb he

end OMA.R_oeis_a236108_R1
