import OMAStatements.S_mo_476782

open OMA.S_mo_476782 Matrix

noncomputable section
def f : (ℂ →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.applyₗ 1)
def g : (ℂ →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.applyₗ Complex.I)

theorem root_apply (b : Bool) (s : ℤ) (z : ℂ) :
    root b s z = (s : ℂ) * 2 * (if b then star z else z) := by
  cases b <;> simp [root, Complex.real_smul, mul_assoc]

def sys (L : (ℂ →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ) : Set (ℂ →ₗ[ℝ] ℂ) :=
  {r | ∃ b, ∃ s ∈ ({-1, 1} : Set ℤ), r = root b s ∧ 0 < L r}

theorem f_pos : Positive (sys f) := by
  refine ⟨f, ?_, rfl⟩
  intro b s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  show (root b s 1).re ≠ 0
  rcases hs with rfl | rfl <;> cases b <;> norm_num [root_apply, Complex.mul_re]

theorem g_pos : Positive (sys g) := by
  refine ⟨g, ?_, rfl⟩
  intro b s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  show (root b s Complex.I).im ≠ 0
  rcases hs with rfl | rfl <;> cases b <;> norm_num [root_apply, Complex.mul_re, Complex.mul_im]

theorem both (b : Bool) : root b 1 ∈ sys f := by
  refine ⟨b, 1, by simp, rfl, ?_⟩
  show 0 < (root b 1 1).re
  cases b <;> norm_num [root_apply, Complex.mul_re]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476782.main) := by
  intro hall
  obtain ⟨u, a, hd, hu, ha, hQ⟩ := hall (sys f) (sys g) f_pos g_pos
  have him (b : Bool) : 0 < (root b 1 (a Complex.I)).im := by
    have hh : (root b 1).comp a.toLinearMap ∈ sys g := by
      rw [hQ]
      exact ⟨root b 1, both b, rfl⟩
    obtain ⟨_, _, _, _, hp⟩ := hh
    exact hp
  have hp := him false
  have hn := him true
  norm_num [root_apply, Complex.mul_im] at hp hn
  linarith
