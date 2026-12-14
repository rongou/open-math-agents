import OMAStatements.S_mo_461737
import Mathlib
open OMA.S_mo_461737 Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_461737.main := by
  constructor
  · refine ⟨-2,1,3,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    norm_num [ordinary]
  intro d hd
  constructor
  · letI : NeZero d := ⟨by omega⟩
    let shift : ℕ ≃ {l : ℤ // -(d:ℤ) ≤ l} := { toFun := fun k => ⟨(k:ℤ)-d, by omega⟩, invFun := fun l => (l.val+d).toNat, left_inv := by intro k; simp, right_inv := by intro l; apply Subtype.ext; dsimp; omega }
    refine ⟨(Nat.divModEquiv d).symm.trans shift, ?_⟩
    intro a r
    change ((a*d+r.val : ℕ):ℤ)-d = _
    push_cast
    unfold idx
    ring
  intro a b r s hr hs
  constructor
  · grind [idx]
  unfold symbolBracket
  by_cases h : r+s ≥ d
  · rw [if_pos h, if_pos (Or.inl (by omega))]
  rw [if_neg h]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  by_cases hz : a+b=0
  · obtain rfl : a=0 := by omega
    obtain rfl : b=0 := by omega
    simp [idx, show (d:ℤ)*(-1)+r+((d:ℤ)*(-1)+s) < -(d:ℤ) by omega, derivative_monomial]
  have hn : ¬ (r+1+(s+1)>d+1 ∨ idx d a r + idx d b s < -(d:ℤ)) := by
    rw [not_or]
    constructor
    · omega
    unfold idx
    nlinarith [mul_nonneg (show 0 ≤ (d:ℤ) by positivity) (show 0 ≤ (a:ℤ)+b-1 by omega)]
  rw [if_neg hn]
  cases a <;> cases b <;> try omega
  all_goals
    simp only [derivative_monomial, one_mul, C_mul_monomial, monomial_mul_monomial, mul_one, Nat.cast_zero, mul_zero, map_zero, zero_mul, sub_zero, zero_sub, Nat.succ_sub_one, Nat.zero_add, Nat.add_zero, Nat.add_succ, Nat.succ_add]
    simp only [← map_sub, ← map_neg, idx]
    congr 1 <;> push_cast <;> field_simp <;> ring
