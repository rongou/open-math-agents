import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Kummer-Lucas base-p formula for central binomial coefficients modulo p

Step oeis-a246133.R1.H2.R1.H2.R1.H1.

For any odd prime `p` and `m : ℕ`,
`Nat.centralBinom m ≡ ((Nat.digits p m).map (fun d => if 2 * d < p then Nat.centralBinom d else 0)).prod [MOD p]`.
-/

namespace OMA.KummerLucasBaseP

/-- Base-`p` Kummer-Lucas formula for `Nat.centralBinom m` modulo an odd prime `p`. -/
lemma centralBinom_modEq_digits (p : ℕ) (hp : p.Prime) (hodd : Odd p) (m : ℕ) :
    Nat.centralBinom m ≡
      ((Nat.digits p m).map (fun d => if 2 * d < p then Nat.centralBinom d else 0)).prod [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp; rfl
    · rw [Nat.digits_def' hp1 hm, List.map_cons, List.prod_cons]
      have hdiv : m / p < m := Nat.div_lt_self hm hp1
      have ih' := ih (m / p) hdiv
      have hluc : (2 * m).choose m ≡
          ((2 * m) % p).choose (m % p) * ((2 * m) / p).choose (m / p) [MOD p] :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat
      rw [← Nat.centralBinom_eq_two_mul_choose] at hluc
      have hdm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      by_cases hd : 2 * (m % p) < p
      · have h2m : 2 * m = 2 * (m % p) + p * (2 * (m / p)) := by
          conv_lhs => rw [hdm]
          ring
        have hmod2 : (2 * m) % p = 2 * (m % p) := by
          rw [h2m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hdiv2 : (2 * m) / p = 2 * (m / p) := by
          rw [h2m, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hd, zero_add]
        rw [if_pos hd]
        rw [hmod2, hdiv2, ← Nat.centralBinom_eq_two_mul_choose,
          ← Nat.centralBinom_eq_two_mul_choose] at hluc
        exact hluc.trans (Nat.ModEq.mul_left _ ih')
      · have hmp : m % p < p := Nat.mod_lt m hp.pos
        have hne : 2 * (m % p) ≠ p := by
          intro he
          have hev : Even p := ⟨m % p, by omega⟩
          exact (Nat.not_even_iff_odd.2 hodd) hev
        have hgt : p < 2 * (m % p) := by omega
        have h2m : 2 * m = (2 * (m % p) - p) + p * (2 * (m / p) + 1) := by
          conv_lhs => rw [hdm]
          zify [hgt.le]
          ring
        have hmod2 : (2 * m) % p = 2 * (m % p) - p := by
          rw [h2m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hzero : ((2 * m) % p).choose (m % p) = 0 := by
          rw [hmod2]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero, zero_mul] at hluc
        rw [if_neg hd, zero_mul]
        exact hluc

end OMA.KummerLucasBaseP

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1.H1 := by
  intro p m hp hodd
  exact OMA.KummerLucasBaseP.centralBinom_modEq_digits p hp hodd m
