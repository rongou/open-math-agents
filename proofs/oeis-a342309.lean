import OMAStatements.S_oeis_a342309
import Mathlib

open OMA.S_oeis_a342309

/-- Among `p` consecutive terms of an arithmetic progression whose difference is not divisible
by the prime `p`, one is divisible by `p`; if all are prime, one equals `p`. -/
theorem OMA.a342309_G (p n q : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hq : ∀ j < p, (q + j * n).Prime) : ∃ j < p, q + j * n = p := by
  haveI := Fact.mk hp
  let f : Fin p → ZMod p := fun j => ((q + (j : ℕ) * n : ℕ) : ZMod p)
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpn
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    push_cast at hab
    have h1 : ((a : ℕ) : ZMod p) * n = ((b : ℕ) : ZMod p) * n := add_left_cancel hab
    have h2 := mul_right_cancel₀ hn0 h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h2
    exact Fin.ext h2
  have hsurj : Function.Surjective f := by
    have := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
    exact this.2
  obtain ⟨j, hj⟩ := hsurj 0
  refine ⟨j, j.2, ?_⟩
  have hd : p ∣ q + (j : ℕ) * n := (ZMod.natCast_eq_zero_iff _ _).mp hj
  rcases (hq j j.2).eq_one_or_self_of_dvd p hd with h | h
  · exact absurd h hp.one_lt.ne'
  · exact h.symm

/-- If moreover every smaller prime divides `n`, a progression of `p` primes starts at `p`. -/
theorem OMA.a342309_U (p n q : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ r, r.Prime → r < p → r ∣ n) (hn : 1 ≤ n) (hq : ∀ j < p, (q + j * n).Prime) :
    q = p := by
  obtain ⟨j, hj, e⟩ := OMA.a342309_G p n q hp hpn hq
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using e
  · exfalso
    have hq0 : q.Prime := by simpa using hq 0 hp.pos
    have hqp : q < p := by nlinarith
    have hqn := hmin q hq0 hqp
    have h1 : (q + n).Prime := by simpa using hq 1 hp.one_lt
    have hd : q ∣ q + n := Nat.dvd_add dvd_rfl hqn
    rcases h1.eq_one_or_self_of_dvd q hd with h | h
    · exact hq0.one_lt.ne' h
    · omega

/-- Upper bound when the progression from `p` itself has exactly `p` terms. -/
theorem OMA.a342309_ub1 (p n : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ r, r.Prime → r < p → r ∣ n) (hn : 1 ≤ n) :
    ∀ L ∈ {L : ℕ | ∃ q : ℕ, ∀ j < L, (q + j * n).Prime}, L ≤ p := by
  rintro L ⟨q, hq⟩
  by_contra hlt
  have hqp := OMA.a342309_U p n q hp hpn hmin hn (fun j hj => hq j (by omega))
  subst hqp
  have h := hq q (by omega)
  rw [show q + q * n = q * (1 + n) by ring] at h
  rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩
  · omega
  · exact hp.one_lt.ne' h1

/-- Upper bound `p - 1` when the progression from `p` breaks before `p` terms. -/
theorem OMA.a342309_ub2 (p n : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ r, r.Prime → r < p → r ∣ n) (hn : 1 ≤ n) (hfail : ¬ ∀ j < p, (p + j * n).Prime) :
    ∀ L ∈ {L : ℕ | ∃ q : ℕ, ∀ j < L, (q + j * n).Prime}, L ≤ p - 1 := by
  rintro L ⟨q, hq⟩
  by_contra hlt
  have h := fun j (hj : j < p) => hq j (by omega)
  have hqp := OMA.a342309_U p n q hp hpn hmin hn h
  subst hqp
  exact hfail h

theorem OMA.a342309_53 (p n : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ r, r.Prime → r < p → r ∣ n) : A053669 n = p := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hp, hpn⟩, ?_⟩
  rintro r ⟨hr, hrn⟩
  by_contra hlt
  exact hrn (hmin r hr (by omega))

theorem OMA.a342309_f1 : Nat.Prime 2 ∧ ¬ 2 ∣ 1 ∧ ∀ r, r.Prime → r < 2 → r ∣ 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L1 : A123556 1 = 2 := by
  have h := OMA.a342309_f1
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 1 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q1 : A342309 1 = 2 := by
  unfold A342309
  rw [OMA.a342309_L1]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p1 : A053669 1 = 2 := by
  have h := OMA.a342309_f1
  exact OMA.a342309_53 2 1 h.1 h.2.1 h.2.2

theorem OMA.a342309_f2 : Nat.Prime 3 ∧ ¬ 3 ∣ 2 ∧ ∀ r, r.Prime → r < 3 → r ∣ 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L2 : A123556 2 = 3 := by
  have h := OMA.a342309_f2
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 2 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q2 : A342309 2 = 3 := by
  unfold A342309
  rw [OMA.a342309_L2]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p2 : A053669 2 = 3 := by
  have h := OMA.a342309_f2
  exact OMA.a342309_53 3 2 h.1 h.2.1 h.2.2

theorem OMA.a342309_f3 : Nat.Prime 2 ∧ ¬ 2 ∣ 3 ∧ ∀ r, r.Prime → r < 2 → r ∣ 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L3 : A123556 3 = 2 := by
  have h := OMA.a342309_f3
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 3 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q3 : A342309 3 = 2 := by
  unfold A342309
  rw [OMA.a342309_L3]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p3 : A053669 3 = 2 := by
  have h := OMA.a342309_f3
  exact OMA.a342309_53 2 3 h.1 h.2.1 h.2.2

theorem OMA.a342309_f4 : Nat.Prime 3 ∧ ¬ 3 ∣ 4 ∧ ∀ r, r.Prime → r < 3 → r ∣ 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L4 : A123556 4 = 3 := by
  have h := OMA.a342309_f4
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 4 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q4 : A342309 4 = 3 := by
  unfold A342309
  rw [OMA.a342309_L4]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p4 : A053669 4 = 3 := by
  have h := OMA.a342309_f4
  exact OMA.a342309_53 3 4 h.1 h.2.1 h.2.2

theorem OMA.a342309_f5 : Nat.Prime 2 ∧ ¬ 2 ∣ 5 ∧ ∀ r, r.Prime → r < 2 → r ∣ 5 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L5 : A123556 5 = 2 := by
  have h := OMA.a342309_f5
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 5 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q5 : A342309 5 = 2 := by
  unfold A342309
  rw [OMA.a342309_L5]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p5 : A053669 5 = 2 := by
  have h := OMA.a342309_f5
  exact OMA.a342309_53 2 5 h.1 h.2.1 h.2.2

theorem OMA.a342309_f6 : Nat.Prime 5 ∧ ¬ 5 ∣ 6 ∧ ∀ r, r.Prime → r < 5 → r ∣ 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L6 : A123556 6 = 5 := by
  have h := OMA.a342309_f6
  apply IsGreatest.csSup_eq
  refine ⟨⟨5, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 5 6 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q6 : A342309 6 = 5 := by
  unfold A342309
  rw [OMA.a342309_L6]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)
    | (have := hq 3 (by norm_num); norm_num at this; done)
    | (have := hq 4 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p6 : A053669 6 = 5 := by
  have h := OMA.a342309_f6
  exact OMA.a342309_53 5 6 h.1 h.2.1 h.2.2

theorem OMA.a342309_f7 : Nat.Prime 2 ∧ ¬ 2 ∣ 7 ∧ ∀ r, r.Prime → r < 2 → r ∣ 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L7 : A123556 7 = 1 := by
  have h := OMA.a342309_f7
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 2 7 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 1 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q7 : A342309 7 = 2 := by
  unfold A342309
  rw [OMA.a342309_L7]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p7 : A053669 7 = 2 := by
  have h := OMA.a342309_f7
  exact OMA.a342309_53 2 7 h.1 h.2.1 h.2.2

theorem OMA.a342309_f8 : Nat.Prime 3 ∧ ¬ 3 ∣ 8 ∧ ∀ r, r.Prime → r < 3 → r ∣ 8 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L8 : A123556 8 = 3 := by
  have h := OMA.a342309_f8
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 8 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q8 : A342309 8 = 3 := by
  unfold A342309
  rw [OMA.a342309_L8]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p8 : A053669 8 = 3 := by
  have h := OMA.a342309_f8
  exact OMA.a342309_53 3 8 h.1 h.2.1 h.2.2

theorem OMA.a342309_f9 : Nat.Prime 2 ∧ ¬ 2 ∣ 9 ∧ ∀ r, r.Prime → r < 2 → r ∣ 9 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L9 : A123556 9 = 2 := by
  have h := OMA.a342309_f9
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 9 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q9 : A342309 9 = 2 := by
  unfold A342309
  rw [OMA.a342309_L9]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p9 : A053669 9 = 2 := by
  have h := OMA.a342309_f9
  exact OMA.a342309_53 2 9 h.1 h.2.1 h.2.2

theorem OMA.a342309_f10 : Nat.Prime 3 ∧ ¬ 3 ∣ 10 ∧ ∀ r, r.Prime → r < 3 → r ∣ 10 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L10 : A123556 10 = 3 := by
  have h := OMA.a342309_f10
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 10 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q10 : A342309 10 = 3 := by
  unfold A342309
  rw [OMA.a342309_L10]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p10 : A053669 10 = 3 := by
  have h := OMA.a342309_f10
  exact OMA.a342309_53 3 10 h.1 h.2.1 h.2.2

theorem OMA.a342309_f11 : Nat.Prime 2 ∧ ¬ 2 ∣ 11 ∧ ∀ r, r.Prime → r < 2 → r ∣ 11 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L11 : A123556 11 = 2 := by
  have h := OMA.a342309_f11
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 11 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q11 : A342309 11 = 2 := by
  unfold A342309
  rw [OMA.a342309_L11]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p11 : A053669 11 = 2 := by
  have h := OMA.a342309_f11
  exact OMA.a342309_53 2 11 h.1 h.2.1 h.2.2

theorem OMA.a342309_f12 : Nat.Prime 5 ∧ ¬ 5 ∣ 12 ∧ ∀ r, r.Prime → r < 5 → r ∣ 12 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L12 : A123556 12 = 5 := by
  have h := OMA.a342309_f12
  apply IsGreatest.csSup_eq
  refine ⟨⟨5, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 5 12 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q12 : A342309 12 = 5 := by
  unfold A342309
  rw [OMA.a342309_L12]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)
    | (have := hq 3 (by norm_num); norm_num at this; done)
    | (have := hq 4 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p12 : A053669 12 = 5 := by
  have h := OMA.a342309_f12
  exact OMA.a342309_53 5 12 h.1 h.2.1 h.2.2

theorem OMA.a342309_f13 : Nat.Prime 2 ∧ ¬ 2 ∣ 13 ∧ ∀ r, r.Prime → r < 2 → r ∣ 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L13 : A123556 13 = 1 := by
  have h := OMA.a342309_f13
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 2 13 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 1 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q13 : A342309 13 = 2 := by
  unfold A342309
  rw [OMA.a342309_L13]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p13 : A053669 13 = 2 := by
  have h := OMA.a342309_f13
  exact OMA.a342309_53 2 13 h.1 h.2.1 h.2.2

theorem OMA.a342309_f14 : Nat.Prime 3 ∧ ¬ 3 ∣ 14 ∧ ∀ r, r.Prime → r < 3 → r ∣ 14 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L14 : A123556 14 = 3 := by
  have h := OMA.a342309_f14
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 14 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q14 : A342309 14 = 3 := by
  unfold A342309
  rw [OMA.a342309_L14]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p14 : A053669 14 = 3 := by
  have h := OMA.a342309_f14
  exact OMA.a342309_53 3 14 h.1 h.2.1 h.2.2

theorem OMA.a342309_f15 : Nat.Prime 2 ∧ ¬ 2 ∣ 15 ∧ ∀ r, r.Prime → r < 2 → r ∣ 15 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L15 : A123556 15 = 2 := by
  have h := OMA.a342309_f15
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 15 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q15 : A342309 15 = 2 := by
  unfold A342309
  rw [OMA.a342309_L15]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p15 : A053669 15 = 2 := by
  have h := OMA.a342309_f15
  exact OMA.a342309_53 2 15 h.1 h.2.1 h.2.2

theorem OMA.a342309_f16 : Nat.Prime 3 ∧ ¬ 3 ∣ 16 ∧ ∀ r, r.Prime → r < 3 → r ∣ 16 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L16 : A123556 16 = 2 := by
  have h := OMA.a342309_f16
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 3 16 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 2 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q16 : A342309 16 = 3 := by
  unfold A342309
  rw [OMA.a342309_L16]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p16 : A053669 16 = 3 := by
  have h := OMA.a342309_f16
  exact OMA.a342309_53 3 16 h.1 h.2.1 h.2.2

theorem OMA.a342309_f17 : Nat.Prime 2 ∧ ¬ 2 ∣ 17 ∧ ∀ r, r.Prime → r < 2 → r ∣ 17 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L17 : A123556 17 = 2 := by
  have h := OMA.a342309_f17
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 17 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q17 : A342309 17 = 2 := by
  unfold A342309
  rw [OMA.a342309_L17]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p17 : A053669 17 = 2 := by
  have h := OMA.a342309_f17
  exact OMA.a342309_53 2 17 h.1 h.2.1 h.2.2

theorem OMA.a342309_f18 : Nat.Prime 5 ∧ ¬ 5 ∣ 18 ∧ ∀ r, r.Prime → r < 5 → r ∣ 18 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L18 : A123556 18 = 4 := by
  have h := OMA.a342309_f18
  apply IsGreatest.csSup_eq
  refine ⟨⟨5, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 5 18 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 4 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q18 : A342309 18 = 5 := by
  unfold A342309
  rw [OMA.a342309_L18]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)
    | (have := hq 3 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p18 : A053669 18 = 5 := by
  have h := OMA.a342309_f18
  exact OMA.a342309_53 5 18 h.1 h.2.1 h.2.2

theorem OMA.a342309_f19 : Nat.Prime 2 ∧ ¬ 2 ∣ 19 ∧ ∀ r, r.Prime → r < 2 → r ∣ 19 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L19 : A123556 19 = 1 := by
  have h := OMA.a342309_f19
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 2 19 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 1 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q19 : A342309 19 = 2 := by
  unfold A342309
  rw [OMA.a342309_L19]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p19 : A053669 19 = 2 := by
  have h := OMA.a342309_f19
  exact OMA.a342309_53 2 19 h.1 h.2.1 h.2.2

theorem OMA.a342309_f20 : Nat.Prime 3 ∧ ¬ 3 ∣ 20 ∧ ∀ r, r.Prime → r < 3 → r ∣ 20 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L20 : A123556 20 = 3 := by
  have h := OMA.a342309_f20
  apply IsGreatest.csSup_eq
  refine ⟨⟨3, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 3 20 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q20 : A342309 20 = 3 := by
  unfold A342309
  rw [OMA.a342309_L20]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)
    | (have := hq 2 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p20 : A053669 20 = 3 := by
  have h := OMA.a342309_f20
  exact OMA.a342309_53 3 20 h.1 h.2.1 h.2.2

theorem OMA.a342309_f21 : Nat.Prime 2 ∧ ¬ 2 ∣ 21 ∧ ∀ r, r.Prime → r < 2 → r ∣ 21 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L21 : A123556 21 = 2 := by
  have h := OMA.a342309_f21
  apply IsGreatest.csSup_eq
  refine ⟨⟨2, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub1 2 21 h.1 h.2.1 h.2.2 (by norm_num) L' hL'
  omega

theorem OMA.a342309_q21 : A342309 21 = 2 := by
  unfold A342309
  rw [OMA.a342309_L21]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p21 : A053669 21 = 2 := by
  have h := OMA.a342309_f21
  exact OMA.a342309_53 2 21 h.1 h.2.1 h.2.2

theorem OMA.a342309_f22 : Nat.Prime 3 ∧ ¬ 3 ∣ 22 ∧ ∀ r, r.Prime → r < 3 → r ∣ 22 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr hlt
  interval_cases r
  all_goals (revert hr; norm_num)

theorem OMA.a342309_L22 : A123556 22 = 2 := by
  have h := OMA.a342309_f22
  apply IsGreatest.csSup_eq
  refine ⟨⟨7, (fun j hj => by interval_cases j <;> norm_num)⟩, fun L' hL' => ?_⟩
  have := OMA.a342309_ub2 3 22 h.1 h.2.1 h.2.2 (by norm_num) (fun hh => by have := hh 1 (by norm_num); norm_num at this) L' hL'
  omega

theorem OMA.a342309_q22 : A342309 22 = 7 := by
  unfold A342309
  rw [OMA.a342309_L22]
  apply IsLeast.csInf_eq
  refine ⟨(fun j hj => by interval_cases j <;> norm_num), fun q hq => ?_⟩
  by_contra hlt
  have hlt' : q < _ := Nat.lt_of_not_le hlt
  interval_cases q <;> first
    | (have := hq 0 (by norm_num); norm_num at this; done)
    | (have := hq 1 (by norm_num); norm_num at this; done)

theorem OMA.a342309_p22 : A053669 22 = 3 := by
  have h := OMA.a342309_f22
  exact OMA.a342309_53 3 22 h.1 h.2.1 h.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a342309.main := by
  refine ⟨fun n h1 h2 => ?_, OMA.a342309_q22, OMA.a342309_p22⟩
  interval_cases n
  · rw [OMA.a342309_q1, OMA.a342309_p1]
  · rw [OMA.a342309_q2, OMA.a342309_p2]
  · rw [OMA.a342309_q3, OMA.a342309_p3]
  · rw [OMA.a342309_q4, OMA.a342309_p4]
  · rw [OMA.a342309_q5, OMA.a342309_p5]
  · rw [OMA.a342309_q6, OMA.a342309_p6]
  · rw [OMA.a342309_q7, OMA.a342309_p7]
  · rw [OMA.a342309_q8, OMA.a342309_p8]
  · rw [OMA.a342309_q9, OMA.a342309_p9]
  · rw [OMA.a342309_q10, OMA.a342309_p10]
  · rw [OMA.a342309_q11, OMA.a342309_p11]
  · rw [OMA.a342309_q12, OMA.a342309_p12]
  · rw [OMA.a342309_q13, OMA.a342309_p13]
  · rw [OMA.a342309_q14, OMA.a342309_p14]
  · rw [OMA.a342309_q15, OMA.a342309_p15]
  · rw [OMA.a342309_q16, OMA.a342309_p16]
  · rw [OMA.a342309_q17, OMA.a342309_p17]
  · rw [OMA.a342309_q18, OMA.a342309_p18]
  · rw [OMA.a342309_q19, OMA.a342309_p19]
  · rw [OMA.a342309_q20, OMA.a342309_p20]
  · rw [OMA.a342309_q21, OMA.a342309_p21]
