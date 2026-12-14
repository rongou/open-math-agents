import OMAStatements.S_mo_204151
import Mathlib
open OMA.S_mo_204151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204151.main) := by
  rintro ⟨v,H⟩
  let t := 1 / (|v|+1)
  have hd : 0 < |v|+1 := by positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [abs_nonneg v])
  have hv : t*v < 2 := by dsimp [t]; rw [one_div_mul_eq_div]; apply (div_lt_iff₀ hd).mpr; linarith [le_abs_self v, abs_nonneg v]
  have hs : Summable (fun n : ℤ => Real.exp (-((1-0+(n:ℝ)*2)^2)/(4*t))) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> apply (summable_nat_add_iff 2).mp <;> apply Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) _ Real.summable_exp_neg_nat <;> intro n <;> apply Real.exp_le_exp.mpr <;> apply (div_le_iff₀ (by positivity : 0 < 4*t)).mpr <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ht1), sq_nonneg (n:ℝ)]
  have hp : 0 < heat t 1 0 := by
    unfold heat
    apply div_pos _ (by positivity)
    exact hs.tsum_pos (fun i => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have h := H t (by dsimp [t]; positivity) 1 0
  simp at h
  linarith [Real.exp_le_exp.mp ((mul_le_mul_iff_left₀ hp).mp h)]
