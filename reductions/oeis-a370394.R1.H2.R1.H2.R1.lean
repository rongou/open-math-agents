import OMAReductions.R_oeis_a370394_R1_H2_R1

/-! For each of the two progressions write n = 486 q + r. Following affine
orbits for at most 15 steps eliminates 20 of the 27 classes of q for r = 135
and 8 of the 27 for r = 243. The extra ternary digit used in the verification
keeps the slope integral through nine divisions. -/
-- Credit: @SaveEnergy

namespace OMA.R_oeis_a370394_R1_H2_R1_H2_R1

open OMA.S_oeis_a370394


def H1 : Prop := ∀ q : ℕ, q % 27 ∈ ([5, 6, 10, 14, 17, 20, 23] : List ℕ) →
    ∃ k : ℕ, f^[k] (486 * q + 135) < 486 * q + 135

def H2 : Prop := ∀ q : ℕ, q % 27 ∈ ([1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 22, 23, 24, 25, 26] : List ℕ) →
    ∃ k : ℕ, f^[k] (486 * q + 243) < 486 * q + 243

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H2_R1.H2 := by
  /- Track a progression a*u+b until it lies below the initial progression
  A*u+B. Stop without certifying if the next branch or division depends on u. -/
  let drops (A B fuel : ℕ) : ℕ → ℕ → Bool := Nat.rec
    (fun a b => decide (a ≤ A ∧ b < B))
    (fun _ prev a b =>
      if a ≤ A ∧ b < B then true
      else if a % 2 ≠ 0 then false
      else if b % 2 = 1 then prev (5*a) (5*b+1)
      else if a % 3 = 0 then prev (a/3) (b/3)
      else false) fuel

  have drops_sound (A B u fuel a b : ℕ)
      (h : drops A B fuel a b = true) : ∃ k ≤ fuel, f^[k] (a*u+b) < A*u+B := by
    induction fuel generalizing a b with
    | zero =>
      simp [drops] at h
      exact ⟨0, le_rfl, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u h.1) h.2⟩
    | succ fuel ih =>
      simp only [drops] at h
      split at h
      · rename_i hsmall
        exact ⟨0, Nat.zero_le _, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u hsmall.1) hsmall.2⟩
      split at h
      · contradiction
      rename_i ha
      have heven : (a*u+b) % 2 = b % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, show a % 2 = 0 by omega]
        simp
      split at h
      · rename_i hb
        obtain ⟨k, hk, hlt⟩ := ih _ _ h
        refine ⟨k+1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, f, if_pos (heven.trans hb)]
        convert hlt using 2; ring
      split at h
      · rename_i ha3
        obtain ⟨k, hk, hlt⟩ := ih _ _ h
        refine ⟨k+1, by omega, ?_⟩
        have haeq : 3*(a/3) = a := by omega
        have hdiv : (a*u+b)/3 = (a/3)*u+b/3 := by
          calc
            _ = (b + 3*((a/3)*u))/3 := by congr 1; rw [← Nat.mul_assoc, haeq, Nat.add_comm]
            _ = _ := by rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_comm]
        rw [Function.iterate_succ_apply, f, if_neg (by omega), hdiv]
        exact hlt
      · contradiction

  have checked135 : ∀ i : Fin 81, i.val % 27 ∉ ([5, 6, 10, 14, 17, 20, 23] : List ℕ) →
      drops 39366 (486*i.val+135) 15 39366 (486*i.val+135) = true := by dsimp only [drops]; decide

  have checked243 : ∀ i : Fin 81, i.val % 27 ∉ ([1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 22, 23, 24, 25, 26] : List ℕ) →
      drops 39366 (486*i.val+243) 15 39366 (486*i.val+243) = true := by dsimp only [drops]; decide

  have lift_descent (q r : ℕ) (E : List ℕ)
      (table : ∀ i : Fin 81, i.val % 27 ∉ E →
        drops 39366 (486*i.val+r) 15 39366 (486*i.val+r) = true)
      (hq : q % 27 ∉ E) : ∃ k : ℕ, f^[k] (486*q+r) < 486*q+r := by
    let i : Fin 81 := ⟨q % 81, Nat.mod_lt _ (by decide)⟩
    have hi : i.val % 27 = q % 27 := Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)
    obtain ⟨k, _, hk⟩ := drops_sound 39366 (486*i.val+r) (q/81) 15 39366 (486*i.val+r) (table i (hi ▸ hq))
    have heq : 39366*(q/81)+(486*i.val+r) = 486*q+r := by dsimp [i]; omega
    exact ⟨k, heq ▸ hk⟩

  intro h135 h243 n hn
  rcases hn with h | h
  · have eqn : n = 486*(n/486)+135 := by omega
    rw [eqn]
    by_cases he : n/486 % 27 ∈ ([5, 6, 10, 14, 17, 20, 23] : List ℕ)
    · exact h135 _ he
    · exact lift_descent _ _ _ checked135 he
  · have eqn : n = 486*(n/486)+243 := by omega
    rw [eqn]
    by_cases he : n/486 % 27 ∈ ([1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 22, 23, 24, 25, 26] : List ℕ)
    · exact h243 _ he
    · exact lift_descent _ _ _ checked243 he

end OMA.R_oeis_a370394_R1_H2_R1_H2_R1
