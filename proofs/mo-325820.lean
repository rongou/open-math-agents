import OMAStatements.S_mo_325820
import Mathlib
open OMA.S_mo_325820 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_325820.main := by
  constructor
  · rintro ⟨f, ⟨d,P,Q,_,_,hfin,hinf,hz,hInf⟩, h⟩
    have hn : Q.coeff d ≠ 0 := by
      intro H
      exact h none (by simp [ratio, H, hInf])
    have hd : d ≤ Q.natDegree := le_of_not_gt (fun H => hn (coeff_eq_zero_of_natDegree_lt H))
    have hq : Q ≠ 0 := by rintro rfl; simp at hn
    have hl : P.natDegree < (X * Q).natDegree := by rw [natDegree_X_mul hq]; omega
    have hpos : 0 < (P - X * Q).natDegree := by rw [natDegree_sub_eq_right_of_natDegree_lt hl]; omega
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_root (P - X * Q) (by intro H; simp [natDegree, H] at hpos)
    have he : P.eval z = z * Q.eval z := by simpa [IsRoot.def,sub_eq_zero] using hr
    have hden : Q.eval z ≠ 0 := by intro H; have := hfin z; simp [he, H] at this
    apply h (some z)
    simp [hz,ratio,hden,he]
  · rintro ⟨A,_,_,_,ht,hg⟩
    obtain ⟨t, h, _⟩ := ht none (some 0) (some 1) (by simp) (by simp)
    have H := hg 2 0 0 (1/2) (by norm_num) t none (some 0) (by simp)
    rw [h] at H
    norm_num [mobius, ratio, h] at H

