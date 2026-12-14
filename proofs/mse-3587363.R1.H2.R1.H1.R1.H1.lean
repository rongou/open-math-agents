import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R1.H1 := by
  intro n p x t s u w
  haveI : Fact p.Prime := ⟨t⟩
  have a : 8 ∣ n.factorial := dvd_trans (by decide : 8 ∣ (4:ℕ).factorial) (Nat.factorial_dvd_factorial (by omega))
  have b := congrArg (· % 8) w
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd a, zero_add, Nat.mod_mod, Nat.pow_mod x 2 8] at b
  have c := t.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have d : p%8=1 := by
    have e : x%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases x%8 <;> norm_num at b <;> omega
  have f (q : ℕ) (s : q < p) : IsSquare (q : ZMod p) := by
    induction q using Nat.strong_induction_on with
    | h q g =>
      by_cases i : q < 2
      · interval_cases q <;> simp
      by_cases j : q.Prime
      · haveI : Fact q.Prime := ⟨j⟩
        by_cases k : q=2
        · subst q; simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inl d)
        · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=q) (by omega) k).mpr
          have l := Nat.dvd_factorial j.pos (s.le.trans u)
          have m := (ZMod.natCast_eq_zero_iff _ q).mpr l
          have o := congrArg (fun k : ℕ => (k : ZMod q)) w
          push_cast at o
          exact ⟨(x : ZMod q), by simpa [m,pow_two] using o⟩
      · obtain ⟨u,v,y,p,q⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp j
        rw [← q,Nat.cast_mul]; exact (g u y (y.trans s)).mul (g v p (p.trans s))
  obtain ⟨z,r⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  exact r (by simpa using f z.val z.val_lt)
