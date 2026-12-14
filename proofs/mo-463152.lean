import OMAStatements.S_mo_463152

open OMA.S_mo_463152

namespace OMA.P_mo_463152

lemma pd1 (h : ℝ → ℝ) (i : Fin 3) (x : E) :
    partialD (fun y => h (y 0)) i x = if i = 0 then deriv h (x 0) else 0 := by
  unfold partialD
  split_ifs with hi
  · subst hi
    simp only [Function.update_self]
  · have e : ∀ t, Function.update x i t 0 = x 0 := fun t =>
      Function.update_of_ne (Ne.symm hi) t x
    simp only [e, deriv_const]

lemma pd2 (h : ℝ → ℝ) (x : E) :
    ∑ i, partialD (partialD (fun y => h (y 0)) i) i x = deriv (deriv h) (x 0) := by
  have e : ∀ i, partialD (fun y => h (y 0)) i =
      fun y => (if i = 0 then deriv h else fun _ => 0) (y 0) := by
    intro i; funext y; rw [pd1]; split_ifs <;> rfl
  simp only [e, pd1]
  simp [Fin.sum_univ_three]

lemma pd3 (h : ℝ → ℝ) (x : E) :
    ∑ i, (partialD (fun y => h (y 0)) i x)^2 = (deriv h (x 0))^2 := by
  simp [pd1, Fin.sum_univ_three]

end OMA.P_mo_463152

open OMA.P_mo_463152 in
theorem OMA.solution : type_of% @OMA.S_mo_463152.main := by
  let g : Fin 3 → ℝ → ℝ := ![Real.cos, Real.sin, fun _ => 0]
  refine ⟨fun y a => g a (y 0), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    apply contDiff_pi.2
    intro a
    fin_cases a
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 0)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)
    · exact contDiff_const
  · intro x _
    simp [g, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
  · intro x _ a
    rw [pd2, Finset.sum_comm]
    have hb : ∀ b, (∑ i, (partialD (fun y => g b (y 0)) i x)^2) = (deriv (g b) (x 0))^2 :=
      fun b => pd3 (g b) x
    simp only [hb]
    have dc : deriv Real.cos = fun t => - Real.sin t := by
      funext t; exact Real.deriv_cos
    have ds : deriv Real.sin = Real.cos := Real.deriv_sin
    have dz : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
      funext t; exact deriv_const t 0
    have s := Real.sin_sq_add_cos_sq (x 0)
    fin_cases a <;> simp [g, Fin.sum_univ_three, dc, ds, dz] <;> nlinarith [s]
  · refine ⟨fun _ => Real.pi, ?_, fun _ => 2 * Real.pi, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp [Real.pi_ne_zero] at this
    · intro h; have := congrFun h 0; simp [Real.pi_ne_zero] at this
    · intro h
      have := congrFun h 0
      simp [g] at this
      norm_num at this
