import OMAReductions.R_mo_435104_R1

namespace O
open OMA.S_mo_435104

theorem o (m : ℕ) (k : ℕ) :
    entries (2*m+1) k = (k:ℚ) * entries m k + entries m (k-1) := by
  have h : 2*m+1 = Nat.bit true m := by simp [Nat.bit_val]
  rw [h, entries, Nat.binaryRec_eq true m (Or.inr (fun _ => rfl))]
  rfl

theorem p (r : ℕ) : ∀ k, entries (2^r-1) k = Nat.stirlingSecond (r+2) k := by
  induction r with
  | zero =>
    intro k
    simp only [pow_zero, Nat.sub_self]
    rcases k with _ | _ | _ | k
    · simp [entries]
    · simp [entries, Nat.stirlingSecond]
    · simp [entries, Nat.stirlingSecond]
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp [entries]
  | succ r ih =>
    intro k
    have h : 2^(r+1)-1 = 2*(2^r-1)+1 := by
      have := Nat.one_le_two_pow (n := r); rw [pow_succ]; omega
    rw [h, o]
    rcases k with _ | k
    · simp [ih, Nat.stirlingSecond_succ_zero]
    · rw [show r+1+2 = (r+2)+1 by ring, Nat.stirlingSecond_succ_succ, ih, ih]
      push_cast; simp

end O

theorem OMA.solution : OMA.R_mo_435104_R1.H2 :=
  fun r k _ => O.p r k

