import OMAReductions.R_OeisA100474_conjecture_R1_H1_R1
import Mathlib

-- Step OeisA100474.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA100474.conjecture.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA100474


namespace OMA.AuxStep

open OeisA100474

theorem tri_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

theorem nth_ge (i : ℕ) (h : 2 ≤ i) : 5 ≤ Nat.nth Nat.Prime i := by
  rw [← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h

noncomputable def Q (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.Ico (triangular (n + 1) - 1) (triangular (n + 2) - 1), Nat.nth Nat.Prime i

theorem a_rec (n : ℕ) : a (n + 2) = Q n - a (n + 1) := by
  rw [a]; rfl

theorem tri_ge (n : ℕ) : 3 ≤ triangular (n + 2) := by
  rw [tri_succ, tri_succ]; omega

theorem card_Q (n : ℕ) :
    (Finset.Ico (triangular (n + 1) - 1) (triangular (n + 2) - 1)).card = n + 2 := by
  rw [Nat.card_Ico]
  have h1 : triangular (n + 2) = triangular (n + 1) + (n + 2) := tri_succ (n + 1)
  have h2 : triangular (n + 1) = triangular n + (n + 1) := tri_succ n
  omega

theorem Q_odd (n : ℕ) : Odd (Q (n + 1)) := by
  unfold Q
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro i hi
  rw [Finset.mem_Ico] at hi
  have h3 : 3 ≤ triangular (n + 1 + 1) := tri_ge n
  have h5 := nth_ge i (by omega)
  have hp := Nat.prime_nth_prime i
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h

theorem Q_step (n : ℕ) : Q n + 3 ≤ Q (n + 1) := by
  have h3 := tri_ge n
  set p := Nat.nth Nat.Prime (triangular (n + 2) - 2) with hp
  set r := Nat.nth Nat.Prime (triangular (n + 2) - 1) with hr
  have hmono := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
  have hle : Q n ≤ p ^ (n + 2) := by
    have := Finset.prod_le_pow_card (Finset.Ico (triangular (n + 1) - 1) (triangular (n + 2) - 1))
      (Nat.nth Nat.Prime) p (by
        intro x hx
        rw [Finset.mem_Ico] at hx
        exact hmono (by omega))
    rw [card_Q] at this
    exact this
  have hge : r ^ (n + 3) ≤ Q (n + 1) := by
    have := Finset.pow_card_le_prod (Finset.Ico (triangular (n + 2) - 1) (triangular (n + 3) - 1))
      (Nat.nth Nat.Prime) r (by
        intro x hx
        rw [Finset.mem_Ico] at hx
        exact hmono (by omega))
    have hc := card_Q (n + 1)
    rw [hc] at this
    exact this
  have hr5 : 5 ≤ r := nth_ge _ (by omega)
  have hpr : p ≤ r := hmono (by omega)
  have hppos : 0 < p := (Nat.prime_nth_prime _).pos
  have hpow : p ^ (n + 2) ≤ r ^ (n + 2) := Nat.pow_le_pow_left hpr _
  have hX : 0 < p ^ (n + 2) := pow_pos hppos _
  have : r ^ (n + 3) = r * r ^ (n + 2) := by ring
  nlinarith

theorem inv (n : ℕ) : 3 ≤ a (n + 2) ∧ a (n + 2) ≤ Q n ∧ a (n + 2) % 2 = (n + 1) % 2 := by
  induction n with
  | zero =>
    have h2 : a 2 = 5 := a_2
    have hq : Q 0 = 6 := by
      unfold Q
      simp [triangular]
      simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    rw [h2, hq]; omega
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := Q_step k
    have ho := Q_odd k
    obtain ⟨m, hm⟩ := ho
    rw [a_rec (k + 1)]
    have : a (k + 1 + 1) = a (k + 2) := rfl
    rw [this]
    omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_OeisA100474_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA100474_conjecture_R1_H1_R1.H1
  intro n hn hodd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h1, _, h3⟩ := OMA.AuxStep.inv m
  rcases hp.eq_two_or_odd with h | h <;> omega
