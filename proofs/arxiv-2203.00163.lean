import OMAStatements.S_arxiv_2203_00163

open OMA.S_arxiv_2203_00163
open scoped BigOperators

private theorem interaction_reflect (s t : ℝ) (q : ℤ) :
    interaction s (-t + q * (2 * Real.pi)) = -interaction s t := by
  simp [interaction, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163.main := by
  rintro N hN ⟨k, hk⟩ s _
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let step : ℝ := 2 * Real.pi / N
  have hstep : 0 < step := div_pos (by positivity) hNreal
  have hperiod : (N : ℝ) * step = 2 * Real.pi := by
    dsimp [step]
    field_simp
  -- The axis at angle zero passes through the midpoints of opposite edges.
  let θ (i : Fin N) : ℝ := ((i.val : ℝ) + 1 / 2) * step - Real.pi
  let m (i : Fin N) : ℝ := if (i.val : ℤ) % 2 = 0 then 1 else 2
  have hrev (i : Fin N) : (i.rev.val : ℤ) + i.val + 1 = N := by
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  refine ⟨θ, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    exact sub_lt_sub_right (mul_lt_mul_of_pos_right (add_lt_add_left h _) hstep) _
  · intro i
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hlo : (0 : ℝ) < (i.val : ℝ) + 1 / 2 := by positivity
    have hhi : (i.val : ℝ) + 1 / 2 < N := by linarith
    change -Real.pi < θ i ∧ θ i < Real.pi
    have hlt := mul_lt_mul_of_pos_right hhi hstep
    rw [hperiod] at hlt
    dsimp [θ]
    constructor
    · linarith [mul_pos hlo hstep]
    · linarith
  · intro i
    have hr : (i.rev.val : ℝ) + i.val + 1 = N := by exact_mod_cast hrev i
    constructor
    · change ((i.rev.val : ℝ) + 1 / 2) * step - Real.pi =
        -(((i.val : ℝ) + 1 / 2) * step - Real.pi)
      linear_combination hr * step + hperiod
    · intro he
      have h := hrev i
      rw [he] at h
      omega
  · intro i
    simp only [m]
    split <;> norm_num
  · let i : Fin N := ⟨0, by omega⟩
    refine ⟨i, ?_⟩
    have hi : i.val = 0 := rfl
    have hr := hrev i
    have hm : (i.rev.val : ℤ) % 2 ≠ 0 := by omega
    have hzero : (i.val : ℤ) % 2 = 0 := rfl
    simp only [m, hm, hzero, if_false, if_true]
    norm_num
  · intro i
    have hdiag : interaction s 0 = 0 := by simp [interaction]
    simp only [show ∀ j, (if i = j then 0 else interaction s (θ i - θ j)) =
        interaction s (θ i - θ j) by
      intro j
      by_cases h : i = j <;> simp [h, hdiag]]
    -- Reflection in the diameter through vertex i preserves the mass at each vertex.
    let reflect (j : Fin N) : Fin N :=
      ⟨((2 * (i.val : ℤ) - j.val) % N).toNat,
        Int.natMod_lt (by omega)⟩
    have hNint : (0 : ℤ) < N := by omega
    have hreflect (j : Fin N) :
        ((reflect j).val : ℤ) = (2 * (i.val : ℤ) - j.val) % N :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hNint))
    have hinv (j : Fin N) : reflect (reflect j) = j := by
      apply Fin.ext
      exact_mod_cast (show ((reflect (reflect j)).val : ℤ) = j.val by
        rw [hreflect, hreflect, Int.sub_emod_emod, sub_sub_cancel,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)])
    let e : Fin N ≃ Fin N := ⟨reflect, reflect, hinv, hinv⟩
    have htwo : (2 : ℤ) ∣ N := ⟨k, by omega⟩
    have hmass (j : Fin N) : m (reflect j) = m j := by
      have hparity : ((reflect j).val : ℤ) % 2 = (j.val : ℤ) % 2 := by
        rw [hreflect, Int.emod_emod_of_dvd _ htwo]
        omega
      simp only [m, hparity]
    have hang (j : Fin N) :
        θ i - θ (reflect j) =
          -(θ i - θ j) + ((2 * (i.val : ℤ) - j.val) / (N : ℤ) : ℤ) * (2 * Real.pi) := by
      let q : ℤ := (2 * (i.val : ℤ) - j.val) / N
      have hmod : q * (N : ℤ) + ((reflect j).val : ℤ) = 2 * (i.val : ℤ) - j.val := by
        rw [hreflect]
        exact Int.ediv_mul_add_emod _ _
      have hc : (q : ℝ) * N + (reflect j).val = 2 * (i.val : ℝ) - j.val := by
        exact_mod_cast hmod
      change θ i - θ (reflect j) = -(θ i - θ j) + q * (2 * Real.pi)
      dsimp [θ]
      linear_combination -hc * step + hperiod * (q : ℝ)
    let f (j : Fin N) := interaction s (θ i - θ j) * m j
    have hcancel (j : Fin N) : f (e j) = -f j := by
      change interaction s (θ i - θ (reflect j)) * m (reflect j) = -f j
      rw [hang, interaction_reflect, hmass, neg_mul]
    have hsum : (∑ j, f j) = -(∑ j, f j) := by
      rw [← Finset.sum_neg_distrib]
      calc
        (∑ j, f j) = ∑ j, f (e j) := (Equiv.sum_comp e f).symm
        _ = ∑ j, -f j := Finset.sum_congr rfl fun j _ => hcancel j
    change (∑ j, f j) = 0
    linarith
