import OMAStatements.S_mo_409588
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Ring

open OMA.S_mo_409588

private def sqrtTwoLattice : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ k m : ℤ, x = (k : ℝ) * Real.sqrt 2 + (m : ℝ)}
  add_mem' := by
    rintro _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
    refine ⟨k₁ + k₂, m₁ + m₂, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨k, m, rfl⟩
    refine ⟨-k, -m, ?_⟩
    push_cast
    ring

private lemma dense_sqrtTwoLattice : Dense (sqrtTwoLattice : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic sqrtTwoLattice with hd | ⟨a, ha⟩
  · exact hd
  · exfalso
    have h1 : (1 : ℝ) ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]
      exact ⟨0, 1, by simp⟩
    have h2 : Real.sqrt 2 ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]
      exact ⟨1, 0, by simp⟩
    rw [AddSubgroup.mem_closure_singleton] at h1 h2
    rcases h1 with ⟨m, hm⟩
    rcases h2 with ⟨k, hk⟩
    rw [zsmul_eq_mul] at hm hk
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hm
      exact zero_ne_one hm
    have hq : (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hm0]
      calc
        (k : ℝ) = (k : ℝ) * ((m : ℝ) * a) := by rw [hm, mul_one]
        _ = ((k : ℝ) * a) * (m : ℝ) := by ring
        _ = Real.sqrt 2 * (m : ℝ) := by rw [hk]
    exact irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), hq⟩

theorem OMA.solution : type_of% @OMA.S_mo_409588.main := by
  have hnotmem : ((1 : ℂ), (-1 : ℂ)) ∉ Set.range (fun t : ℝ => irrFlow t (1, 1)) := by
    rintro ⟨t, ht⟩
    have h1 : Complex.exp (Complex.I * (t : ℂ)) = 1 := by
      simpa [irrFlow] using congrArg Prod.fst ht
    have h2 : Complex.exp (Complex.I * ((Real.sqrt 2 * t : ℝ) : ℂ)) = -1 := by
      simpa [irrFlow] using congrArg Prod.snd ht
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have ht_eq : t = 2 * Real.pi * (k : ℝ) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hneg1 : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
    rw [hneg1, Complex.exp_eq_exp_iff_exists_int] at h2
    rcases h2 with ⟨m, hm⟩
    have him2 := congrArg Complex.im hm
    simp at him2
    rw [ht_eq] at him2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrel : Real.sqrt 2 * (2 * (k : ℝ)) = 2 * (m : ℝ) + 1 := by
      apply mul_right_cancel₀ hpi
      linarith
    have hk0 : (k : ℤ) ≠ 0 := by
      intro h0
      rw [h0] at hrel
      simp only [Int.cast_zero, mul_zero] at hrel
      have : (2 * m + 1 : ℤ) = 0 := by
        exact_mod_cast (by linarith : (2 * (m : ℝ) + 1 : ℝ) = 0)
      omega
    have hkR : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk0)
    have hq : ((((2 * m + 1 : ℤ) : ℚ) / ((2 * k : ℤ) : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hkR]
      linarith
    exact irrational_sqrt_two ⟨((2 * m + 1 : ℤ) : ℚ) / ((2 * k : ℤ) : ℚ), hq⟩
  have hclos : ((1 : ℂ), (-1 : ℂ)) ∈ closure (Set.range (fun t : ℝ => irrFlow t (1, 1))) := by
    let g : ℝ → ℂ × ℂ := fun x => (1, Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)))
    have hg_cont : Continuous g := by
      refine Continuous.prodMk continuous_const ?_
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have hg_half : g (1 / 2) = (1, -1) := by
      dsimp only [g]
      congr 1
      have harg : Complex.I * ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_pi_mul_I]
    have hg_sub : g '' (sqrtTwoLattice : Set ℝ) ⊆ Set.range (fun t : ℝ => irrFlow t (1, 1)) := by
      rintro _ ⟨x, ⟨k, m, rfl⟩, rfl⟩
      refine ⟨2 * Real.pi * (k : ℝ), ?_⟩
      dsimp only [g, irrFlow]
      apply Prod.ext
      · simp only [mul_one]
        have ha : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [ha, Complex.exp_int_mul_two_pi_mul_I]
      · simp only [mul_one]
        have hb : Complex.I * ((2 * Real.pi * ((k : ℝ) * Real.sqrt 2 + (m : ℝ)) : ℝ) : ℂ) =
            Complex.I * ((Real.sqrt 2 * (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [hb, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hmem_cl : (1 / 2 : ℝ) ∈ closure (sqrtTwoLattice : Set ℝ) := by
      rw [dense_sqrtTwoLattice.closure_eq]
      trivial
    have h1 : g (1 / 2) ∈ closure (g '' (sqrtTwoLattice : Set ℝ)) :=
      image_closure_subset_closure_image hg_cont ⟨1 / 2, hmem_cl, rfl⟩
    rw [hg_half] at h1
    exact closure_mono hg_sub h1
  refine ⟨?_, ?_, hnotmem, hclos, fun hcl => hnotmem (hcl.closure_eq ▸ hclos)⟩
  · intro p
    simp [irrFlow]
  · intro s t p
    dsimp only [irrFlow]
    apply Prod.ext
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
