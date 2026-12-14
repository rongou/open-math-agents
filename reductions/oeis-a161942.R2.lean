import OMAStatements.S_oeis_a161942

-- Reduction oeis-a161942.R2 of A161942: Odd part of sum of divisors of n.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Reduction of A161942 into the two-step-exception classes.

`a` is the odd part of `σ`. Every value of `a` is odd and positive, so after one step an orbit
stays among odd numbers. For an odd `m > 1`, if `a m < m` or `a (a m) < m` then strong induction
finishes at once: the orbit has dropped below `m` in one or two steps. This file proves that
reduction completely, so the conjecture is left only for odd `m` that survive two steps, i.e.
`m ≤ a m` and `m ≤ a (a m)`, split into odd squares (`H1`) and odd non-squares (`H2`).
(Up to 2*10^6 the only odd `m > 1` surviving two steps is 81; up to 2*10^7 the OEIS entry
A161942/A162284 lists only 81 and 18966025.) -/

namespace OMA.R_oeis_a161942_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

/-- Odd squares that do not drop below their start in two steps eventually drop below it. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → IsSquare m → m ≤ a m → m ≤ a (a m) → ∃ k, a^[k] m < m

/-- Odd non-squares that do not drop below their start in two steps eventually drop below it. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬ IsSquare m → m ≤ a m → m ≤ a (a m) → ∃ k, a^[k] m < m

lemma a_odd (x : ℕ) (hx : 1 ≤ x) : Odd (a x) := by
  have h0 : σ 1 x ≠ 0 := (sigma_pos 1 x (by omega)).ne'
  have := Nat.coprime_ordCompl Nat.prime_two h0
  exact Nat.coprime_two_left.mp this

lemma a_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ a x := by
  obtain ⟨j, hj⟩ := a_odd x hx
  omega

lemma iter_pos (k x : ℕ) (hx : 1 ≤ x) : 1 ≤ a^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_pos _ ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161942.main := by
  intro h1 h2
  have hodd : ∀ m, Odd m → ∃ k, a^[k] m = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · refine ⟨0, ?_⟩
        simp only [Function.iterate_zero, id_eq]
        obtain ⟨j, hj⟩ := hm
        omega
      · have hm1 : 1 ≤ m := by omega
        have key : ∃ k, a^[k] m < m := by
          by_cases hsq : IsSquare m
          · by_cases ha : a m < m
            · exact ⟨1, by simpa using ha⟩
            · by_cases hb : a (a m) < m
              · exact ⟨2, by
                  rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
                    Function.iterate_succ_apply]
                  simpa using hb⟩
              · have ha' : m ≤ a m := Nat.le_of_not_lt ha
                have hb' : m ≤ a (a m) := Nat.le_of_not_lt hb
                exact h1 m (by omega) hm hsq ha' hb'
          · by_cases ha : a m < m
            · exact ⟨1, by simpa using ha⟩
            · by_cases hb : a (a m) < m
              · exact ⟨2, by
                  rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
                    Function.iterate_succ_apply]
                  simpa using hb⟩
              · have ha' : m ≤ a m := Nat.le_of_not_lt ha
                have hb' : m ≤ a (a m) := Nat.le_of_not_lt hb
                exact h2 m (by omega) hm hsq ha' hb'
        obtain ⟨k, hk⟩ := key
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
          rcases k with _ | k'
          · simp at hk
          · exact ⟨k', rfl⟩
        have hodd' : Odd (a^[k' + 1] m) := by
          rw [Function.iterate_succ_apply']
          exact a_odd _ (iter_pos k' m hm1)
        obtain ⟨j, hj⟩ := ih _ hk hodd'
        exact ⟨j + (k' + 1), by rw [Function.iterate_add_apply, hj]⟩
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := hodd (a n) (a_odd n hn)
    exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩
  · exact hodd n ho

end OMA.R_oeis_a161942_R2
