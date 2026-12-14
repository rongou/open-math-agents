import OMAReductions.R_OeisA96535_conjecture_R1
-- Every k <= 20 occurs in a(n) = (a(n-1) + a(n-2)) mod n at an index above 20000.
--
-- The kernel iterates the recurrence 1400000 times, in fourteen blocks of 100000 whose
-- end states (two consecutive terms and a bit mask of the values <= 20 met at indices
-- above 20000) are stated explicitly, so each block is an independent kernel evaluation.
-- `check_sound` proves that a block which evaluates to true carries the invariant along.

namespace A96535Run
open OeisA96535

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y, m, x', y', m' => Nat.beq x x' && (Nat.beq y y' && Nat.beq m m')
  | f+1, n, x, y, m, x', y', m' =>
    force ((y + x) % (n+2)) fun z =>
    force (bif Nat.blt 20000 (n+2) && Nat.ble z 20 then m ||| 2^z else m) fun w =>
    force (n+1) fun n1 => check f n1 y z w x' y' m'

structure Inv (n x y m : ℕ) : Prop where
  hx : x = a n
  hy : y = a (n+1)
  hm : ∀ k, m.testBit k = true → ∃ i, 20000 < i ∧ a i = k

theorem inv_zero : Inv 0 1 1 0 where
  hx := rfl
  hy := rfl
  hm := fun k h => by simp at h

theorem beq_iff (p q : ℕ) : Nat.beq p q = true ↔ p = q :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl p⟩

theorem check_sound : ∀ (f n x y m x' y' m' : ℕ), check f n x y m x' y' m' = true →
    Inv n x y m → Inv (n+f) x' y' m'
  | 0, n, x, y, m, x', y', m', h, I => by
    simp only [check, Bool.and_eq_true, beq_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact I
  | f+1, n, x, y, m, x', y', m', h, I => by
    simp only [check, force_eq] at h
    have hz : (y + x) % (n+2) = a (n+2) := by
      rw [I.hx, I.hy]; rfl
    have key := check_sound f (n+1) y _ _ x' y' m' h ⟨I.hy, hz, ?_⟩
    · have e : n + (f+1) = n + 1 + f := by omega
      rw [e]; exact key
    · intro k hk
      cases hb : (Nat.blt 20000 (n+2) && Nat.ble ((y + x) % (n+2)) 20) with
      | false =>
        rw [hb, cond_false] at hk
        exact I.hm k hk
      | true =>
        rw [hb, cond_true, Nat.testBit_lor, Bool.or_eq_true] at hk
        rcases hk with hk | hk
        · exact I.hm k hk
        · rw [Nat.testBit_two_pow] at hk
          have hk' : (y + x) % (n+2) = k := by simpa using hk
          rw [Bool.and_eq_true] at hb
          have hlt : 20000 < n+2 := by
            have := hb.1
            rw [Nat.blt_eq] at this
            exact this
          exact ⟨n+2, hlt, by rw [← hz, hk']⟩

theorem c0 : check 100000 0 1 1 0 23178 96256 1046011 = true := by decide +kernel
theorem c1 : check 100000 100000 23178 96256 1046011 77716 66796 2095099 = true := by decide +kernel
theorem c2 : check 100000 200000 77716 66796 2095099 29935 285418 2097147 = true := by decide +kernel
theorem c3 : check 100000 300000 29935 285418 2097147 98854 125602 2097147 = true := by decide +kernel
theorem c4 : check 100000 400000 98854 125602 2097147 372023 487572 2097147 = true := by decide +kernel
theorem c5 : check 100000 500000 372023 487572 2097147 113443 103002 2097147 = true := by decide +kernel
theorem c6 : check 100000 600000 113443 103002 2097147 51287 99614 2097147 = true := by decide +kernel
theorem c7 : check 100000 700000 51287 99614 2097147 545372 596179 2097147 = true := by decide +kernel
theorem c8 : check 100000 800000 545372 596179 2097147 673146 792088 2097147 = true := by decide +kernel
theorem c9 : check 100000 900000 673146 792088 2097147 763030 11038 2097147 = true := by decide +kernel
theorem c10 : check 100000 1000000 763030 11038 2097147 305019 882882 2097147 = true := by decide +kernel
theorem c11 : check 100000 1100000 305019 882882 2097147 11905 147399 2097147 = true := by decide +kernel
theorem c12 : check 100000 1200000 11905 147399 2097147 926371 415722 2097147 = true := by decide +kernel
theorem c13 : check 100000 1300000 926371 415722 2097147 1244741 882729 2097151 = true := by decide +kernel

theorem final : Inv 1400000 1244741 882729 2097151 := by
  have h1 : Inv 100000 23178 96256 1046011 := check_sound _ _ _ _ _ _ _ _ c0 inv_zero
  have h2 : Inv 200000 77716 66796 2095099 := check_sound _ _ _ _ _ _ _ _ c1 h1
  have h3 : Inv 300000 29935 285418 2097147 := check_sound _ _ _ _ _ _ _ _ c2 h2
  have h4 : Inv 400000 98854 125602 2097147 := check_sound _ _ _ _ _ _ _ _ c3 h3
  have h5 : Inv 500000 372023 487572 2097147 := check_sound _ _ _ _ _ _ _ _ c4 h4
  have h6 : Inv 600000 113443 103002 2097147 := check_sound _ _ _ _ _ _ _ _ c5 h5
  have h7 : Inv 700000 51287 99614 2097147 := check_sound _ _ _ _ _ _ _ _ c6 h6
  have h8 : Inv 800000 545372 596179 2097147 := check_sound _ _ _ _ _ _ _ _ c7 h7
  have h9 : Inv 900000 673146 792088 2097147 := check_sound _ _ _ _ _ _ _ _ c8 h8
  have h10 : Inv 1000000 763030 11038 2097147 := check_sound _ _ _ _ _ _ _ _ c9 h9
  have h11 : Inv 1100000 305019 882882 2097147 := check_sound _ _ _ _ _ _ _ _ c10 h10
  have h12 : Inv 1200000 11905 147399 2097147 := check_sound _ _ _ _ _ _ _ _ c11 h11
  have h13 : Inv 1300000 926371 415722 2097147 := check_sound _ _ _ _ _ _ _ _ c12 h12
  have h14 : Inv 1400000 1244741 882729 2097151 := check_sound _ _ _ _ _ _ _ _ c13 h13
  exact h14

end A96535Run

open A96535Run in
theorem OMA.solution : OMA.R_OeisA96535_conjecture_R1.H1 := by
  intro k N hk hN
  have hbit : (2097151 : ℕ).testBit k = true := by
    have e : (2097151 : ℕ) = 2^21 - 1 := by norm_num
    rw [e, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨i, hi, e⟩ := final.hm k hbit
  exact ⟨i, by omega, e⟩
