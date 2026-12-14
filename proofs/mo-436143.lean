import OMAStatements.S_mo_436143
open OMA.S_mo_436143
namespace Counter436143
abbrev G := ZMod 6
abbrev C := AddChar G ℂ
noncomputable def w : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
noncomputable def v : ℂ := ⟨-1/2, -(Real.sqrt 3 / 2)⟩
theorem w2 : w*w = v := by
  have hs : Real.sqrt 3 ^ 2 = 3 := by norm_num
  apply Complex.ext <;> simp [w,v,Complex.mul_re,Complex.mul_im] <;> nlinarith
theorem vw : v*w = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := by norm_num
  apply Complex.ext <;> simp [w,v,Complex.mul_re,Complex.mul_im] <;> nlinarith
theorem w3 : w^3 = 1 := by simpa [pow_succ,w2] using vw
noncomputable def a : C := AddChar.zmodChar 6 (ζ := (-1:ℂ)) (by norm_num)
noncomputable def b : C := AddChar.zmodChar 6 (ζ := w) (by rw [show (6:ℕ)=3*2 by decide,pow_mul,w3,one_pow])
def pair (t : C) : Fin 2 → C := ![1,t]
theorem inj (t : C) (ht : t 1 ≠ 1) : Function.Injective (pair t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pair]
  all_goals apply ht; simpa using congrArg (fun c : C => c 1) (by first | exact h | exact h.symm : t = 1)
theorem a1 : a 1 = -1 := by change (-1 : ℂ)^1 = -1; ring
theorem b1 : b 1 = w := by change w^1 = w; ring
theorem large : 2 ≤ discrepancy (pair a) := by
  classical
  apply Finset.le_inf'
  intro f _
  unfold peak
  cases h : f 0 <;> cases j : f 1
  all_goals first | solve | apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ (0:G))); norm_num [Fin.sum_univ_two,pair,h,j,AddChar.map_zero_eq_one] | apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ (1:G))); norm_num [Fin.sum_univ_two,pair,h,j,a1]
theorem small : discrepancy (pair b) < 2 := by
  classical
  let f : Fin 2 → Bool := ![false,true]
  apply lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ f))
  apply (Finset.sup'_lt_iff _).2
  intro x _
  have H : b x = 1 ∨ b x = w ∨ b x = v := by
    show w^x.val = 1 ∨ w^x.val = w ∨ w^x.val = v
    have hx : x.val < 6 := x.isLt
    interval_cases h : x.val <;> simp [pow_succ,w2,vw]
  have hs : Real.sqrt 3 ^ 2 = 3 := by norm_num
  rcases H with h|h|h <;> simp [Fin.sum_univ_two,f,pair,h,Complex.norm_def,Complex.normSq_apply,w,v] <;> apply (Real.sqrt_lt' (by norm_num)).2 <;> nlinarith
end Counter436143
open Counter436143 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436143.main) := by
  intro hall
  obtain ⟨d, hd⟩ := hall (ZMod 6)
  have h₁ := hd 2 (pair a) (inj a (by rw [a1]; norm_num))
  have h₂ := hd 2 (pair b) (inj b (by rw [b1]; intro h; have := congrArg Complex.re h; norm_num [w] at this))
  linarith [large,small]
