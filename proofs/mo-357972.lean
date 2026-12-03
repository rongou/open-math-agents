import OMAStatements.S_mo_357972

namespace EqualityMultiplier

private theorem factor {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (c : X →L[ℝ] ℝ) :
    (∃ y : Y →L[ℝ] ℝ, ∀ x, y (A x) = c x) ↔
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖c x‖ ≤ M * ‖A x‖ := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨‖y‖, norm_nonneg _, fun x ↦ (hy x) ▸ y.le_opNorm (A x)⟩
  · rintro ⟨M, _, hM⟩
    let R := A.toLinearMap.range
    let T : X →ₗ[ℝ] R := A.toLinearMap.rangeRestrict
    obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
    have hr (z : R) : A (s z) = (z : Y) := by
      exact congrArg Subtype.val (DFunLike.congr_fun hs z)
    let f := c.toLinearMap.comp s
    have hf (z : R) : ‖f z‖ ≤ M * ‖z‖ := by
      change ‖c (s z)‖ ≤ _
      simpa [hr] using hM (s z)
    let F := f.mkContinuous M hf
    obtain ⟨y, hy, _⟩ := exists_extension_norm_eq R F
    refine ⟨y, fun x ↦ ?_⟩
    have he := hy (T x)
    change y (A x) = c (s (T x)) at he
    rw [he]
    have hb := hM (s (T x) - x)
    rw [map_sub, map_sub, hr, show (T x : Y) = A x from rfl, sub_self, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

theorem result : type_of% @OMA.S_mo_357972.main := by
  refine ⟨fun A c ↦ factor A c, ?_, ?_, ?_⟩
  · simpa only [abs_pow, abs_of_pos (by norm_num : 0 < (1/2:ℝ))] using
      summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  · intro x _ h
    have hx (n : ℕ) : x n = 0 := (mul_eq_zero.mp (h n)).resolve_left (by positivity)
    simp [hx]
  · rintro ⟨y, ⟨M, hM⟩, hy⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
    have he : y n = (2:ℝ)^n := by
      apply mul_left_cancel₀ (show (1 / 4 : ℝ)^n ≠ 0 by positivity)
      rw [hy, ← mul_pow]
      norm_num
    have h := hM n
    rw [he, abs_of_nonneg (by positivity)] at h
    linarith

end EqualityMultiplier

theorem OMA.solution : type_of% @OMA.S_mo_357972.main := EqualityMultiplier.result
