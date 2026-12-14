import OMAStatements.S_mo_458529
import Mathlib
open OMA.S_mo_458529 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_458529.main := by
  intro N w P hw hP ho cd m hm j
  induction j with
  | zero =>
    have quot (p : ℝ[X]) (x : ℝ) : ∃ r : ℝ[X], ∀ y : ℝ, p.eval y - p.eval x = (y-x)*r.eval y :=
      (X_sub_C_dvd_sub_C_eval).elim fun r hr => ⟨r, fun y => by simpa using congrArg (eval y) hr⟩
    choose r hr using quot
    let s := ip N w (P m) (P m)
    have h : s ≠ 0 := (hP m hm.le).2.2.ne'
    refine ⟨fun x y => -(r (P m) x).eval y / s, fun x y => (r (P (m+1)) x).eval y / s, ?_⟩
    intro x
    have eqf : K N w P m x = fun y => -(r (P m) x).eval y / s * (P (m+1)).eval x + (r (P (m+1)) x).eval y / s * (P m).eval x := by
      apply Continuous.ext_on (dense_compl_singleton x)
      · unfold K; fun_prop
      · fun_prop
      · intro y hy
        rw [cd m hm x y (Ne.symm hy)]
        change _ / ((x-y)*s) = _
        field_simp [sub_ne_zero.mpr (Ne.symm hy), h]
        linear_combination (P (m+1)).eval x * (hr (P m) x y) - (P m).eval x * (hr (P (m+1)) x y)
    exact fun y => congrFun eqf y
  | succ j ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨fun x y => a x (y+1)-a x y, fun x y => b x (y+1)-b x y, ?_⟩
    intro x y
    simp only [D,h]
    ring

