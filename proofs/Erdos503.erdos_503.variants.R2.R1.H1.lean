import OMAReductions.R_Erdos503_erdos_503_variants_R2_R1

-- Credit: @mrcoven94
/-!
A regular pentagon and its center form a six-point isosceles set for Erdős problem 503.
-/

open scoped EuclideanGeometry
open Real

theorem OMA.solution : OMA.R_Erdos503_erdos_503_variants_R2_R1.H1 := by
  let θ := 2 * π / 5
  let v (k : Fin 5) : ℝ² := WithLp.toLp 2 ![cos (θ * k.val), sin (θ * k.val)]
  let pts : Option (Fin 5) → ℝ² := fun a => a.elim 0 v
  have radius (k : Fin 5) : dist 0 (v k) = 1 := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, v, Real.dist_eq, cos_sq_add_sin_sq]
  have sq (i j : Fin 5) :
      dist (v i) (v j) ^ 2 = 2 - 2 * cos (θ * ((i.val : ℝ) - j.val)) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, mul_sub, cos_sub]
    simp [v, Real.dist_eq, sq_abs]
    linear_combination cos_sq_add_sin_sq (θ * i.val) + cos_sq_add_sin_sq (θ * j.val)
  let chord (x : ℝ) := √(2 - 2 * cos x)
  have lengths (i j : Fin 5) (hne : i ≠ j) :
      dist (v i) (v j) = chord θ ∨ dist (v i) (v j) = chord (2 * θ) := by
    wlog h : j < i generalizing i j
    · rw [dist_comm]
      exact this j i hne.symm (lt_of_le_of_ne (le_of_not_gt h) hne)
    have gap : (i.val : ℤ) - j.val = 1 ∨ (i.val : ℤ) - j.val = 2 ∨
        (i.val : ℤ) - j.val = 3 ∨ (i.val : ℤ) - j.val = 4 := by omega
    rw [← Real.sqrt_sq (dist_nonneg (x := v i) (y := v j)), sq,
      show (i.val : ℝ) - j.val = (((i.val : ℤ) - j.val : ℤ) : ℝ) by simp]
    rcases gap with e | e | e | e <;> rw [e] <;> push_cast
    · left; rw [mul_one]
    · right; rw [mul_comm θ]
    · right
      rw [show θ * 3 = 2 * π - 2 * θ by unfold θ; ring, cos_two_pi_sub]
    · left
      rw [show θ * 4 = 2 * π - θ by unfold θ; ring, cos_two_pi_sub]
  have pos (x : ℝ) (hx : 0 < x) (hx' : x ≤ π) : 0 < chord x := by
    apply Real.sqrt_pos.2
    linarith [cos_lt_cos_of_nonneg_of_le_pi le_rfl hx' hx, cos_zero]
  have p₁ : 0 < chord θ := by apply pos <;> unfold θ <;> linarith [pi_pos]
  have p₂ : 0 < chord (2 * θ) := by apply pos <;> unfold θ <;> linarith [pi_pos]
  have inj : Function.Injective pts := by
    have nz (i : Fin 5) : 0 ≠ v i := dist_pos.mp (by rw [radius]; norm_num)
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (nz j h).elim
    · exact (nz i h.symm).elim
    · congr 1
      by_contra hij
      have hp : 0 < dist (v i) (v j) := by
        rcases lengths i j hij with e | e <;> rw [e] <;> assumption
      exact dist_pos.mp hp h
  refine ⟨Set.range pts, ⟨⟨⟨0, none, rfl⟩⟩, ?_⟩, ?_⟩
  · rintro _ ⟨(_ | i), rfl⟩ _ ⟨(_ | j), rfl⟩ _ ⟨(_ | k), rfl⟩ hij hjk hik <;>
      simp [pts, IsIsosceles, dist_comm _ (0 : ℝ²), radius] at hij hjk hik ⊢
    rcases lengths i j (fun e => hij (congrArg v e)) with a | a <;>
      rcases lengths j k (fun e => hjk (congrArg v e)) with b | b <;>
      rcases lengths k i (fun e => hik (congrArg v e.symm)) with c | c <;> simp [a, b, c]
  · rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    simp
