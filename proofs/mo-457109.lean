import OMAStatements.S_mo_457109
import Mathlib

-- Problem: mo-457109
-- Upstream: https://mathoverflow.net/questions/457109
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  have part1 : ∀ d : Nat → Nat, OMA.S_mo_457109.IsArithDeriv d → d 0 = 0 ∧ d 1 = 0 := by
    intro d h
    refine ⟨by simpa using h 0 0, ?_⟩
    have e := h 1 1
    simp only [Nat.one_mul, Nat.mul_one] at e
    omega
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → ℕ → ℕ, (∀ n, G 0 n = 0) ∧ ∀ k n, G (k+1) n =
        (if n < 2 then 0 else f n.minFac * (n / n.minFac) + n.minFac * G k (n / n.minFac)) :=
      ⟨fun k => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun _ h n => if n < 2 then 0 else f n.minFac * (n / n.minFac) + n.minFac * h (n / n.minFac)) k,
        fun _ => rfl, fun _ _ => rfl⟩
    have stab : ∀ n k1 k2, n ≤ k1 → n ≤ k2 → G k1 n = G k2 n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k1 k2 h1 h2
        by_cases hn : n < 2
        · have z : ∀ k, G k n = 0 := by
            intro k
            cases k with
            | zero => exact hG0 n
            | succ j => rw [hGs, if_pos hn]
          rw [z, z]
        · obtain ⟨j1, rfl⟩ : ∃ j, k1 = j + 1 := ⟨k1 - 1, by omega⟩
          obtain ⟨j2, rfl⟩ : ∃ j, k2 = j + 1 := ⟨k2 - 1, by omega⟩
          rw [hGs, hGs, if_neg hn, if_neg hn]
          have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
          have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) (by omega)
          rw [ih _ hlt j1 j2 (by omega) (by omega)]
    obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ n, D n = G n n := ⟨fun n => G n n, fun _ => rfl⟩
    have D0 : D 0 = 0 := by rw [hD]; exact hG0 0
    have D1 : D 1 = 0 := by rw [hD, hGs, if_pos (by omega)]
    have Ds : ∀ n, 2 ≤ n → D n = f n.minFac * (n / n.minFac) + n.minFac * D (n / n.minFac) := by
      intro n hn
      obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) (by omega)
      rw [hD, hD]
      conv_lhs => rw [hj]
      rw [hGs, if_neg (by omega), ← hj, stab _ j (n / n.minFac) (by omega) le_rfl]
    have Dlb : OMA.S_mo_457109.IsArithDeriv D := by
      have key : ∀ m a b, a * b = m → D (a * b) = a * D b + D a * b := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro a b hab
          rcases Nat.lt_or_ge a 2 with ha | ha
          · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
            all_goals simp [D0, D1]
          rcases Nat.lt_or_ge b 2 with hb | hb
          · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
            all_goals simp [D0, D1]
          have hab2 : 2 ≤ a * b := Nat.le_trans ha (Nat.le_mul_of_pos_right a (by omega))
          have hqp := Nat.minFac_prime (show a * b ≠ 1 by omega)
          have hq2 := hqp.two_le
          rcases hqp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hqa | hqb
          · have hma : a.minFac = (a * b).minFac := by
              apply Nat.le_antisymm (Nat.minFac_le_of_dvd hq2 hqa)
              exact Nat.minFac_le_of_dvd (Nat.minFac_prime (show a ≠ 1 by omega)).two_le
                (Nat.dvd_trans (Nat.minFac_dvd a) (Nat.dvd_mul_right a b))
            rw [Ds (a * b) hab2, Ds a ha, hma]
            generalize (a * b).minFac = q at hqa hq2 hab ⊢
            obtain ⟨c, rfl⟩ := hqa
            have hqpos : 0 < q := by omega
            have hc1 : q * c * b / q = c * b := by
              rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hqpos]
            have hc2 : q * c / q = c := Nat.mul_div_cancel_left _ hqpos
            have hcpos : 0 < c := by
              rcases Nat.eq_zero_or_pos c with h | h
              · subst h; omega
              · exact h
            have hlt : c * b < m := by
              rw [← hab, Nat.mul_assoc]
              have h3 := Nat.mul_le_mul_right (c * b) hq2
              have h4 : 0 < c * b := Nat.mul_pos hcpos (by omega)
              omega
            rw [hc1, hc2, ih _ hlt c b rfl]
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            omega
          · have hmb : b.minFac = (a * b).minFac := by
              apply Nat.le_antisymm (Nat.minFac_le_of_dvd hq2 hqb)
              exact Nat.minFac_le_of_dvd (Nat.minFac_prime (show b ≠ 1 by omega)).two_le
                (Nat.dvd_trans (Nat.minFac_dvd b) (Nat.dvd_mul_left b a))
            rw [Ds (a * b) hab2, Ds b hb, hmb]
            generalize (a * b).minFac = q at hqb hq2 hab ⊢
            obtain ⟨c, rfl⟩ := hqb
            have hqpos : 0 < q := by omega
            have hc1 : a * (q * c) / q = a * c := by
              rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ hqpos]
            have hc2 : q * c / q = c := Nat.mul_div_cancel_left _ hqpos
            have hcpos : 0 < c := by
              rcases Nat.eq_zero_or_pos c with h | h
              · subst h; omega
              · exact h
            have hlt : a * c < m := by
              rw [← hab, Nat.mul_left_comm]
              have h3 := Nat.mul_le_mul_right (a * c) hq2
              have h4 : 0 < a * c := Nat.mul_pos (by omega) hcpos
              omega
            rw [hc1, hc2, ih _ hlt a c rfl]
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            omega
      exact fun a b => key _ a b rfl
    have Dp : ∀ p : ℕ, p.Prime → D p = f p := by
      intro p hp
      rw [Ds p hp.two_le, hp.minFac_eq, Nat.div_self hp.pos, D1]
      simp
    refine ⟨D, ⟨Dlb, Dp⟩, ?_⟩
    rintro d' ⟨hd', hfp⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · obtain ⟨a0, a1⟩ := part1 d' hd'
        obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · rw [a0, D0]
        · rw [a1, D1]
      · have hpp := Nat.minFac_prime (show n ≠ 1 by omega)
        obtain ⟨m, hm⟩ := Nat.minFac_dvd n
        have hmlt : m < n := by
          have := hpp.two_le
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hm; omega
          · conv_rhs => rw [hm]
            have h3 := Nat.mul_le_mul_right m this
            omega
        have e1 := hd' n.minFac m
        have e2 := Dlb n.minFac m
        rw [← hm] at e1 e2
        rw [e1, e2, ih m hmlt, hfp _ hpp, Dp _ hpp]
  · intro d h hadd n
    have h1 := (part1 d h).2
    induction n with
    | zero => exact (part1 d h).1
    | succ n ih => rw [hadd, ih, h1]
  · intro R _ D
    have aux : ∀ x : R, x = x + x → x = 0 := by
      intro x e
      calc x = x + x - x := (add_sub_cancel_right _ _).symm
        _ = x - x := by rw [← e]
        _ = 0 := sub_self _
    refine ⟨fun h => ⟨aux _ ?_, by simpa using h 0 0⟩, fun h => ⟨aux _ ?_, by simpa using h 0 0⟩,
      fun h => ⟨aux _ ?_, by simpa using h 0 0⟩⟩ <;>
    · have e := h 1 1
      simp only [one_mul, mul_one] at e
      exact e
  · intro R _ D
    refine ⟨⟨fun h a b => ?_, fun h a b => ?_⟩, ⟨fun h a b => ?_, fun h a b => ?_⟩⟩
    · rw [h a b, mul_comm (D a) b]
    · rw [h a b, mul_comm (D a) b]
    · rw [h a b, add_comm, mul_comm (D b) a]
    · rw [h a b, add_comm, mul_comm (D b) a]
  · refine ⟨fun X => (⟨1, 0, 0, 0⟩ : OMA.S_mo_457109.Mat2Z) * X - X * ⟨1, 0, 0, 0⟩, ?_, ?_, ?_, ?_⟩
    · intro a b
      simp only [mul_sub, sub_mul, mul_assoc]
      exact (sub_add_sub_cancel' _ _ _).symm
    · intro x y
      simp only [mul_add, add_mul]
      exact add_sub_add_comm _ _ _ _
    · intro h
      have := congrArg OMA.S_mo_457109.Mat2Z.a12 (h ⟨0, 1, 0, 0⟩ ⟨1, 0, 0, 0⟩)
      exact absurd this (by decide)
    · intro h
      have := congrArg OMA.S_mo_457109.Mat2Z.a12 (h ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩)
      exact absurd this (by decide)
  · intro N D h
    have h1 : D N.one = N.zero := by
      have e := h N.one N.one
      simp only [N.one_mul, N.mul_one] at e
      calc D N.one = N.add (N.add (N.neg (D N.one)) (D N.one)) (D N.one) := by
            rw [N.neg_add_cancel, N.zero_add]
        _ = N.add (N.neg (D N.one)) (N.add (D N.one) (D N.one)) := N.add_assoc _ _ _
        _ = N.add (N.neg (D N.one)) (D N.one) := by rw [← e]
        _ = N.zero := N.neg_add_cancel _
    have h0 : D N.zero = N.zero := by
      have e := h N.zero N.zero
      simp only [N.zero_mul, N.mul_zero, N.zero_add] at e
      exact e
    refine ⟨h1, h0, fun hadd n => ?_⟩
    induction n with
    | zero => exact h0
    | succ n ih =>
      show D (N.add (OMA.S_mo_457109.nearNatCast N n) N.one) = N.zero
      rw [hadd, ih, h1, N.zero_add]
