import OMAStatements.S_mo_384866

open OMA.S_mo_384866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro H
  have hsmooth : ∀ z ∈ disk, ∀ v : fiber (fun z : ℂ => z) z, 2 * v.val ≠ 0 := by
    intro z hz v
    have hv : v.val ≠ 0 := by
      intro hv
      exact hz.1 (by simpa [hv] using v.property.symm)
    exact mul_ne_zero (by norm_num) hv
  have hzero : ∀ z ∈ disk, ∀ p : ℕ,
      ∀ T : (hodge (fun z : ℂ => z) z (p : ℤ)) →ₗ[ℂ]
        (hodge (fun z : ℂ => z) z ((p : ℤ) - 1)), T = 0 := by
    intro z _ p T
    apply LinearMap.ext
    intro x
    change T x = 0
    by_cases hp : p = 0
    · have htarget : hodge (fun z : ℂ => z) z ((p : ℤ) - 1) = ⊥ := by
        simp [hodge, hp]
      have hx : (T x).val ∈
          (⊥ : Submodule ℂ (H0 (fun z : ℂ => z) z)) := by
        rw [← htarget]
        exact (T x).property
      exact Subtype.ext ((Submodule.mem_bot ℂ).mp hx)
    · have hx : x = 0 := by
        simpa [hodge, hp] using x.property
      simp [hx]
  let w : ℝ → ℂ := fun t =>
    (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))
  have hwcont : Continuous w := by
    unfold w
    fun_prop
  have hsq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (w t) ^ 2 = (fun z : ℂ => z) (loop (1 / 4 : ℝ) t) := by
    intro t _
    simp only [w, loop]
    rw [mul_pow]
    have hexp :
        (Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ 2 =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    norm_num
  have h0 : (w 0) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ) : ℂ)) := by
    norm_num [w]
  have h1 : (w 1) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ) : ℂ)) := by
    norm_num [w, Complex.exp_pi_mul_I]
  have h := H (fun z : ℂ => z) differentiableOn_id hsmooth hzero
    (1 / 4 : ℝ) (by norm_num) (by norm_num) w hwcont hsq
    (fun x => x.val) h0 h1
  change w 0 = w 1 at h
  have hw0 : w 0 = (1 / 2 : ℂ) := by
    norm_num [w]
  have hw1 : w 1 = -(1 / 2 : ℂ) := by
    norm_num [w, Complex.exp_pi_mul_I]
  rw [hw0, hw1] at h
  norm_num at h
