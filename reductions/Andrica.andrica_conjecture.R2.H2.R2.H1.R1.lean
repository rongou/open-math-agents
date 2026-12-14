import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2

-- Reduction Andrica.andrica_conjecture.R2.H2.R2.H1.R1
-- Credit: @pRizz

/-!
The even-start windows are covered by a single short bracket around the
pronic point. Small parameters have direct witnesses. Bounded Andrica gap
information then covers every m below 2^32; the remaining hypothesis is a
single short prime-or-square bracket per unbounded parameter.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1

open Finset

private theorem prime_or_square_rough {m y : ℕ}
    (hy : (y.Prime ∧ m < y) ∨ ((m + 1).Prime ∧ y = (m + 1)^2)) :
    ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y := by
  intro r hr rm div
  rcases hy with ⟨prime, large⟩ | ⟨prime, rfl⟩
  · have same := (Nat.prime_dvd_prime_iff_eq hr prime).mp div
    omega
  · have same := (Nat.prime_dvd_prime_iff_eq hr prime).mp (hr.dvd_of_dvd_pow div)
    omega

private theorem bracket_primes {c : ℕ} (h : 127 < c) (even : c % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 127 ≤ p ∧ p < c ∧ c < q ∧
      ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
  classical
  let s := (range c).filter Nat.Prime
  have base : 127 ∈ s := by
    exact mem_filter.mpr ⟨mem_range.mpr h, by decide⟩
  let p := s.max' ⟨127, base⟩
  have pm : p ∈ s := max'_mem _ _
  have large : 127 ≤ p := le_max' s 127 base
  obtain ⟨before, pp⟩ := mem_filter.mp pm
  have exists_q : ∃ r, c < r ∧ r.Prime := by
    obtain ⟨r, gr, prime⟩ := Nat.exists_infinite_primes (c + 1)
    exact ⟨r, by omega, prime⟩
  let q := Nat.find exists_q
  obtain ⟨after, qp⟩ := Nat.find_spec exists_q
  refine ⟨p, q, pp, qp, large, mem_range.mp before, after, ?_⟩
  intro r pr rq rp
  rcases lt_trichotomy r c with lt | eq | gt
  · have rs : r ∈ s := mem_filter.mpr ⟨mem_range.mpr lt, rp⟩
    have le := le_max' s r rs
    omega
  · have odd := rp.eq_two_or_odd.resolve_left (by omega)
    omega
  · have le := Nat.find_min' exists_q ⟨gt, rp⟩
    exact (not_le_of_gt rq) le

private theorem short_of_integer_gap {m p q : ℕ}
    (p_prime : p.Prime) (q_prime : q.Prime)
    (p3 : 3 ≤ p) (q3 : 3 ≤ q) (before : p < m * (m + 1))
    (gap : (q - p - 1) ^ 2 < 4 * p) : q ≤ p + 2 * m := by
  have p_odd := (p_prime.eq_two_or_odd).resolve_left (by omega)
  have q_odd := (q_prime.eq_two_or_odd).resolve_left (by omega)
  by_contra! length
  have lower : 2 * m + 1 ≤ q - p - 1 := by omega
  have sq := Nat.pow_le_pow_left lower 2
  nlinarith

private def smallP : ℕ → ℕ
  | 2 => 5
  | 3 => 11
  | 4 => 19
  | 5 => 29
  | 6 => 41
  | 7 => 53
  | 8 => 71
  | 9 => 89
  | _ => 109

private def smallQ : ℕ → ℕ
  | 2 => 7
  | 3 => 13
  | 4 => 23
  | 5 => 31
  | 6 => 43
  | 7 => 59
  | 8 => 73
  | 9 => 97
  | _ => 113

private theorem gap_small {m : ℕ} (hm : 2 ≤ m) (limit : m < 11) :
    ∃ p q : ℕ, p.Prime ∧ m < p ∧ q.Prime ∧ m < q ∧
      p < m * (m + 1) ∧ m * (m + 1) < q ∧ q ≤ p + 2 * m := by
  have numbers : ∀ i : Fin 11, 2 ≤ i.val →
      (smallP i.val).Prime ∧ i.val < smallP i.val ∧ (smallQ i.val).Prime ∧
      smallP i.val < i.val * (i.val + 1) ∧ i.val * (i.val + 1) < smallQ i.val ∧
      smallQ i.val ≤ smallP i.val + 2 * i.val := by decide
  obtain ⟨pp, mp, qp, before, after, short⟩ := numbers ⟨m, limit⟩ hm
  have mq : m < smallQ m := mp.trans (before.trans after)
  exact ⟨_, _, pp, mp, qp, mq, before, after, short⟩

/-- The integer form of the verified bounded Andrica inequality. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 127 ≤ p → p < 2 ^ 64 → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → (q - p - 1) ^ 2 < 4 * p

/-- One short bracket per unbounded pronic point. The only eligible
nonprime upper endpoint is the square of a prime m+1. -/
def H2 : Prop := ∀ m : ℕ, 2 ^ 32 ≤ m →
    ∃ p q : ℕ, p.Prime ∧ m < p ∧
      ((q.Prime ∧ m < q) ∨ ((m + 1).Prime ∧ q = (m + 1)^2)) ∧
      p < m * (m + 1) ∧ m * (m + 1) < q ∧ q ≤ p + 2 * m

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2_H2_R2.H1 := by
  intro known tail m x hm even lower upper
  have want : ∃ p q : ℕ, p.Prime ∧ m < p ∧
      ((q.Prime ∧ m < q) ∨ ((m + 1).Prime ∧ q = (m + 1)^2)) ∧
      p < m * (m + 1) ∧ m * (m + 1) < q ∧ q ≤ p + 2 * m := by
    rcases lt_or_ge m 11 with small | not_small
    · obtain ⟨p, q, pp, mp, qp, mq, before, after, short⟩ := gap_small hm small
      exact ⟨p, q, pp, mp, Or.inl ⟨qp, mq⟩, before, after, short⟩
    rcases lt_or_ge m (2 ^ 32) with bounded | large
    · have c_big : 127 < m * (m + 1) := by nlinarith
      obtain ⟨p, q, pp, qp, p127, before, after, adjacent⟩ :=
        bracket_primes c_big (OMA.R_Andrica_andrica_conjecture_R2_H2_R2.pronic_even m)
      have c_lt : m * (m + 1) < 2 ^ 64 := by
        calc
          _ < (2 ^ 32 : ℕ) * (m + 1) := Nat.mul_lt_mul_of_pos_right bounded (by omega)
          _ ≤ (2 ^ 32 : ℕ) * 2 ^ 32 := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by norm_num
      have bound := known p q pp qp p127 (before.trans c_lt) (before.trans after) adjacent
      have short := short_of_integer_gap pp qp (by omega) (by omega) before bound
      have center : 3 * m ≤ m * (m + 1) := by
        rw [Nat.mul_add, mul_one]
        have low := Nat.mul_le_mul_right m hm
        omega
      exact ⟨p, q, pp, by omega, Or.inl ⟨qp, by omega⟩, before, after, short⟩
    · exact tail m large
  obtain ⟨p, q, pp, mp, eligible, before, after, short⟩ := want
  by_cases xp : x < p
  · have center : m * (m + 1) = m ^ 2 + m := by ring
    exact ⟨p, xp, by omega, prime_or_square_rough (Or.inl ⟨pp, mp⟩)⟩
  · have odd := pp.eq_two_or_odd.resolve_left (by omega)
    exact ⟨q, by omega, by omega, prime_or_square_rough eligible⟩

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1
