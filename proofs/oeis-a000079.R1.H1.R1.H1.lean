import OMAReductions.R_oeis_a000079_R1_H1_R1
open OMA.S_oeis_a000079 OMA.R_oeis_a000079_R1
namespace AffineCertificate

def check (fuel a b A B : ℕ) : Bool :=
  if a ≤ A ∧ b < B then true else
  match fuel with
  | 0 => false
  | k + 1 =>
    if a % 2 = 0 then
      if b % 2 = 0 then check k (a / 2) (b / 2) A B
      else check k (3 * a) (3 * b + 1) A B
    else false

lemma sound (fuel a b A B t : ℕ) (h : check fuel a b A B = true) :
    ∃ k : ℕ, (hailstoneStep^[k]) (a * t + b) < A * t + B := by
  induction fuel generalizing a b with
  | zero =>
    by_cases hd : a ≤ A ∧ b < B
    · refine ⟨0, ?_⟩
      simp only [Function.iterate_zero_apply]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hd.1) hd.2
    · simp [check, hd] at h
  | succ fuel ih =>
    by_cases hd : a ≤ A ∧ b < B
    · refine ⟨0, ?_⟩
      simp only [Function.iterate_zero_apply]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hd.1) hd.2
    · rw [check, if_neg hd] at h
      by_cases ha : a % 2 = 0
      · rw [if_pos ha] at h
        have he : a * t = 2 * ((a / 2) * t) := by
          have ha' : a = 2 * (a / 2) := by omega
          nlinarith [congrArg (fun z : ℕ => z * t) ha']
        by_cases hb : b % 2 = 0
        · rw [if_pos hb] at h
          obtain ⟨k, hk⟩ := ih (a / 2) (b / 2) h
          have hs : hailstoneStep (a * t + b) = (a / 2) * t + b / 2 :=
            s_val _ _ (Or.inl ⟨by omega, by omega⟩)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hs]
          exact hk
        · rw [if_neg hb] at h
          obtain ⟨k, hk⟩ := ih (3 * a) (3 * b + 1) h
          have hs : hailstoneStep (a * t + b) = (3 * a) * t + (3 * b + 1) :=
            s_val _ _ (Or.inr ⟨by omega, by ring⟩)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hs]
          exact hk
      · simp [ha] at h

end AffineCertificate
theorem OMA.solution : OMA.R_oeis_a000079_R1_H1_R1.H1 := by
  intro n _ _ hres
  have hc : ([347, 507, 539, 923, 1019, 1371, 1435, 1531, 1563, 1787, 1947, 2075, 2203, 2331, 2395, 2555, 2587, 2907, 2971, 3067, 3419, 3483, 3579, 3675, 3835, 3995, 4091, 4251, 4443, 4507, 4603, 4859, 4955, 5019, 5115, 5275, 5371, 5467, 5531, 5627, 5723, 5787, 5883, 5979, 6043, 6299, 6491, 6651, 6683, 6747, 7003, 7067, 7259, 7515, 7675, 7771, 8091] : List ℕ).all
      (fun r => AffineCertificate.check 21 8192 r 8192 r) = true := by decide
  have hcheck := List.all_eq_true.mp hc (n % 8192) hres
  have hs := AffineCertificate.sound 21 8192 (n % 8192) 8192 (n % 8192)
    (n / 8192) hcheck
  simpa only [Nat.div_add_mod] using hs
