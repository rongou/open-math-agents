import OMAStatements.S_mo_230766

/-!
MathOverflow 230766. Credit: @koolkao.

In `ℝ^(k+3)` take `u = e₀`, `v = -e₀`, `w = e₁`, `x = -e₁` and
`y = (-1/9, -8/9, 4/9, 0, …)`. Then `u + v + x = x`, `u + v + y = y`, `u + w + x = e₀` and
`u + w + y = (8/9, 1/9, 4/9, 0, …)`, all unit vectors. (A rational variant of the example in the
answer by Steffen Kionke.)
-/

open OMA.S_mo_230766

noncomputable def pt (k : ℕ) (a b c : ℝ) : EuclideanSpace ℝ (Fin (k + 3)) :=
  WithLp.toLp 2 (fun i => if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else 0)

lemma add_pt (k : ℕ) (a b c x y z : ℝ) :
    pt k a b c + pt k x y z = pt k (a+x) (b+y) (c+z) := by
  ext i
  simp only [pt, PiLp.add_apply]
  split_ifs <;> ring

lemma norm_pt (k : ℕ) (a b c : ℝ) :
    ‖pt k a b c‖ = Real.sqrt (a^2 + b^2 + c^2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [pt, Fin.sum_univ_succ]
  ring

lemma admits (k : ℕ) : Admits (k + 3) := by
  refine ⟨pt k 1 0 0, pt k (-1) 0 0, pt k 0 1 0, pt k 0 (-1) 0,
    pt k (-1/9) (-8/9) (4/9), ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      have h₀ := congrArg (· ⟨0, by omega⟩) h
      have h₁ := congrArg (· ⟨1, by omega⟩) h
      norm_num [pt] at h₀ <;> norm_num [pt] at h₁
  · norm_num [add_pt, norm_pt]

theorem OMA.solution : type_of% @OMA.S_mo_230766.main := by
  refine ⟨admits 0, fun d hd => ?_⟩
  rw [← Nat.sub_add_cancel hd.le]
  exact admits (d - 3)
