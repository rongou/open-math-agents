import OMAReductions.R_oeis_a241100_R1_H1_R1

/-!
# The first digit of a least almost-repdigit prime

For an n-digit candidate beginning with 1, if a digit other than 1
occurs at least n-1 times it fills the whole tail. Primality leaves only
tails of 3s, 7s or 9s. At lengths with no candidate beginning with 1,
a prime with n-1 ones must have those ones in the tail; its leading
digit is one of 2 through 9. These two tests, together with ordinary
candidate existence, characterize the least-candidate assertion for n > 30.
-/
-- Credit: @William7743

open scoped BigOperators

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2.Digits

private theorem eq_replicate_of_count_ge (d : ℕ) (l : List ℕ)
    (hc : l.length ≤ l.count d) : l = List.replicate l.length d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hb : l.count d ≤ l.length := List.count_le_length
    by_cases ha : a = d
    · subst a
      simp only [List.length_cons, List.count_cons_self] at hc
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (d :: ·) (ih (by omega))
    · simp [ha] at hc
      omega

theorem ofDigits_replicate (d k : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * ∑ j ∈ Finset.range k, 10 ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    ring

theorem leading_digit_formula {q n a d : ℕ} (hn : 0 < n)
    (hlen : (Nat.digits 10 q).length = n)
    (ha : q / 10 ^ (n-1) = a) (had : a ≠ d)
    (hc : n-1 ≤ (Nat.digits 10 q).count d) :
    q = a * 10 ^ (n-1) + d * ∑ j ∈ Finset.range (n-1), 10 ^ j := by
  generalize he : Nat.digits 10 q = xs at hlen hc
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton l b ih =>
    have hlength : l.length = n-1 := by
      simp at hlen
      omega
    have hb10 : b < 10 := Nat.digits_lt_base (by decide) (by rw [he]; simp)
    have hv := Nat.ofDigits_digits 10 q
    rw [he, Nat.ofDigits_append, Nat.ofDigits_singleton] at hv
    have hsmall : Nat.ofDigits 10 l < 10 ^ l.length :=
      Nat.ofDigits_lt_base_pow_length (by decide) (fun x hx =>
        Nat.digits_lt_base (by decide) (by rw [he]; exact List.mem_append_left _ hx))
    have hb : b = a := by
      rw [← hlength] at ha
      rw [← hv, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsmall, zero_add] at ha
      exact ha
    have hcount : l.length ≤ l.count d := by
      simpa [← hlength, hb, List.count_append, List.count_cons, had, Ne.symm had] using hc
    rw [eq_replicate_of_count_ge d l hcount, ofDigits_replicate, hlength, hb] at hv
    simpa [Nat.mul_comm a, add_comm] using hv.symm

theorem classify {q n d : ℕ} (hn : 30 < n) (hp : q.Prime)
    (hlen : (Nat.digits 10 q).length = n)
    (hbound : q < 2 * 10 ^ (n-1)) (hd : d ≠ 1)
    (hc : n-1 ≤ (Nat.digits 10 q).count d) :
    q = 10 ^ (n-1) + d * (∑ j ∈ Finset.range (n-1), 10 ^ j) ∧
      (d = 3 ∨ d = 7 ∨ d = 9) := by
  have hlo : 10 ^ (n-1) ≤ q := by
    have h := Nat.base_pow_length_digits_le 10 q (by decide) hp.ne_zero
    rw [hlen, show n = (n-1)+1 by omega, pow_succ] at h
    omega
  have hlead : q / 10 ^ (n-1) = 1 := by
    have hpos : 0 < (10 : ℕ) ^ (n-1) := by positivity
    have h1 : 1 ≤ q / 10 ^ (n-1) := (Nat.le_div_iff_mul_le hpos).2 (by simpa using hlo)
    have h2 : q / 10 ^ (n-1) < 2 := (Nat.div_lt_iff_lt_mul hpos).2 hbound
    omega
  have hf := leading_digit_formula (by omega) hlen hlead (Ne.symm hd) hc
  rw [one_mul] at hf
  refine ⟨hf, ?_⟩
  have hmem : d ∈ Nat.digits 10 q := List.count_pos_iff.1 (by omega)
  have hlt : d < 10 := Nat.digits_lt_base (by decide) hmem
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n-1 = k+1 := ⟨n-2, by omega⟩
  rw [hk,pow_succ,Finset.sum_range_succ'] at hf
  simp only [pow_succ, pow_zero, ← Finset.sum_mul] at hf
  have hm : q % 10 = d := by
    have heq : q = (10^k + d * (∑ j ∈ Finset.range k, 10^j)) * 10 + d := by
      rw [hf]
      ring
    omega
  have hq : 10 ≤ q := by
    rw [hk, pow_succ] at hlo
    have hpow : 0 < (10 : ℕ)^k := by positivity
    omega
  have hn2 : ¬ 2 ∣ q := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  have hn5 : ¬ 5 ∣ q := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at hn2 hn5
  omega

theorem classifyUpper {q n : ℕ} (hn : 30 < n)
    (hlen : (Nat.digits 10 q).length = n)
    (hbound : 2 * 10 ^ (n-1) ≤ q)
    (hc : n-1 ≤ (Nat.digits 10 q).count 1) :
    ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      q = a * 10 ^ (n-1) + ∑ j ∈ Finset.range (n-1), 10 ^ j := by
  let a := q / 10 ^ (n-1)
  have hpos : 0 < (10 : ℕ) ^ (n-1) := by positivity
  have hlow : 2 ≤ a := (Nat.le_div_iff_mul_le hpos).2 hbound
  have hhigh : a < 10 := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    have h := Nat.lt_base_pow_length_digits (b := 10) (m := q) (by decide)
    rw [hlen, show n = (n-1)+1 by omega, pow_succ, Nat.mul_comm] at h
    exact h
  exact ⟨a, hlow, hhigh, by
    simpa using leading_digit_formula (by omega) hlen (show q / 10 ^ (n-1) = a from rfl)
      (show a ≠ 1 by omega) hc⟩

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2.Digits

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2

open scoped BigOperators

theorem digits_with_constant_tail (a d k : ℕ) (ha : 0 < a) (ha10 : a < 10) (hd : d < 10) :
    Nat.digits 10 (a * 10 ^ k + d * ∑ j ∈ Finset.range k, 10 ^ j) =
      List.replicate k d ++ [a] := by
  have hvalue : Nat.ofDigits 10 (List.replicate k d ++ [a]) =
      a * 10 ^ k + d * ∑ j ∈ Finset.range k, 10 ^ j := by
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_replicate,
      Digits.ofDigits_replicate]
    ring
  rw [← hvalue]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simpa [(List.eq_of_mem_replicate hx)] using hd
    · simpa [List.mem_singleton.1 hx] using ha10
  · intro h
    simpa using (Nat.ne_of_gt ha)

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2

open OMA.S_oeis_a241100
open Finset

/-- At least one prime of each length has all but at most one decimal digit equal. -/
def H1 : Prop := ∀ n : ℕ, 30 < n → ∃ q : ℕ, IsCandidate n q

/-- If a prime starts with 1 followed by copies of 3, 7, or 9, then some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- At a length with no candidate starting with 1, at most eight explicit
numbers can supply a prime below or equal to a given candidate. -/
def H3 : Prop :=
  ∀ n : ℕ, 30 < n → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241100_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 n hn
  have hex := h1 n hn
  let p := Nat.find hex
  have hp : IsCandidate n p := Nat.find_spec hex
  have hmin (q : ℕ) (hq : IsCandidate n q) : p ≤ q := Nat.find_min' hex hq
  refine ⟨p, ⟨hp, fun {q} hq => hmin q hq⟩, ?_⟩
  by_contra hbad
  by_cases hlow : p < 2 * 10 ^ (n - 1)
  · obtain ⟨d, hd⟩ := hp.2.2
    have hne : d ≠ 1 := by rintro rfl; exact hbad hd
    obtain ⟨hform, hset⟩ := Digits.classify hn hp.1 hp.2.1 hlow hne hd
    obtain ⟨q, hq, hlt⟩ := h2 n hn d hset (hform ▸ hp.1)
    exact (not_lt_of_ge (hmin q hq)) (hform ▸ hlt : q < p)
  · have hall (q : ℕ) (hq : IsCandidate n q) : 2 * 10 ^ (n - 1) ≤ q :=
      le_trans (Nat.le_of_not_gt hlow) (hmin q hq)
    obtain ⟨a, ha, ha10, hprime, hle⟩ := h3 n hn hall p hp
    let t := a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j
    have ht : Nat.digits 10 t = List.replicate (n - 1) 1 ++ [a] := by
      simpa [t] using digits_with_constant_tail a 1 (n - 1) (by omega) ha10 (by decide)
    have hc : n - 1 ≤ (Nat.digits 10 t).count 1 := by rw [ht]; simp
    have hlen : (Nat.digits 10 t).length = n := by simp [ht]; omega
    have htcan : IsCandidate n t := ⟨hprime, hlen, 1, hc⟩
    have heq : p = t := le_antisymm (hmin t htcan) hle
    exact hbad (heq ▸ hc)

theorem necessary (h : OMA.R_oeis_a241100_R1_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp, _⟩ := h n hn
    exact ⟨p, hp.1⟩
  · intro n hn d hd hprime
    have hdne : d ≠ 1 := by rcases hd with h | h | h <;> omega
    have hd10 : d < 10 := by rcases hd with h | h | h <;> omega
    let t := 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)
    have ht : Nat.digits 10 t = List.replicate (n - 1) d ++ [1] := by
      simpa [t] using digits_with_constant_tail 1 d (n - 1) (by decide) (by decide) hd10
    have hc : n - 1 ≤ (Nat.digits 10 t).count d := by rw [ht]; simp
    have hlen : (Nat.digits 10 t).length = n := by simp [ht]; omega
    have htcan : IsCandidate n t := ⟨hprime, hlen, d, hc⟩
    obtain ⟨p, hp, hones⟩ := h n hn
    have hne : p ≠ t := by
      rintro rfl
      rw [ht] at hones
      simp [List.count_replicate, hdne] at hones
      omega
    exact ⟨p, hp.1, lt_of_le_of_ne (hp.2 htcan) hne⟩
  · intro n hn hall q hq
    obtain ⟨p, hp, hones⟩ := h n hn
    have hc : IsCandidate n p := hp.1
    obtain ⟨a, ha, ha10, he⟩ := Digits.classifyUpper hn hc.2.1 (hall p hc) hones
    exact ⟨a, ha, ha10, he ▸ hc.1, he ▸ hp.2 hq⟩

theorem tail_iff : OMA.R_oeis_a241100_R1_H1_R1.H2 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary, fun ⟨h₁, h₂, h₃⟩ => main h₁ h₂ h₃⟩

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2
