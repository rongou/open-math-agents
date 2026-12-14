import OMAStatements.S_mo_356761

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  classical
  intro X Y _ _ _ _ _ _ μ _ g hg hAC L hL
  let d := denseSeq X
  have hd : DenseRange d := denseRange_denseSeq X
  let f (x : X) (y : Y) : ℝ := ((g x).rnDeriv μ y).toReal
  let F (x : X) (y : Y) (n : ℕ) : ℝ := f (d n) y + (L : ℝ) * dist x (d n)
  let H (x : X) (y : Y) : ℝ := ⨅ n, F x y n
  have hL0 : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hb (x : X) (y : Y) : BddBelow (range (F x y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hL0 dist_nonneg)
  have hle (x : X) (y : Y) (n : ℕ) : H x y ≤ F x y n :=
    ciInf_le (hb x y) n
  refine ⟨fun p ↦ H p.1 p.2, ?_, ?_, ?_⟩
  · change Measurable (fun p : X × Y ↦ ⨅ n, F p.1 p.2 n)
    apply Measurable.iInf
    intro n
    exact (((Measure.measurable_rnDeriv (g (d n)) μ).ennreal_toReal).comp measurable_snd).add
      (measurable_const.mul (measurable_fst.dist measurable_const))
  · intro y
    have hcomp (x x' : X) : H x y - (L : ℝ) * dist x x' ≤ H x' y := by
      apply le_ciInf
      intro n
      have ht := mul_le_mul_of_nonneg_left (dist_triangle x x' (d n)) hL0
      have hh := hle x y n
      dsimp [F] at hh ⊢
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    change dist (H x y) (H x' y) ≤ _
    rw [Real.dist_eq, abs_le]
    have h₁ := hcomp x x'
    have h₂ := hcomp x' x
    rw [dist_comm x' x] at h₂
    constructor <;> linarith
  · intro x
    have ha : ∀ᵐ y ∂μ, ∀ n : ℕ, dist (f x y) (f (d n) y) ≤ (L : ℝ) * dist x (d n) :=
      ae_all_iff.mpr fun n ↦ hL x (d n)
    filter_upwards [ha] with y hy
    change H x y = f x y
    have hbound (n : ℕ) := abs_le.mp (by simpa only [Real.dist_eq] using hy n :
      |f x y - f (d n) y| ≤ (L : ℝ) * dist x (d n))
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hp : 0 < 2 * (L : ℝ) + 1 := by linarith
      obtain ⟨n, hn⟩ := hd.exists_dist_lt x (div_pos hε hp)
      have ht := (lt_div_iff₀ hp).mp hn
      have hh := hle x y n
      have hl := (hbound n).1
      have hd0 : 0 ≤ dist x (d n) := dist_nonneg
      dsimp [F] at hh
      linarith
    · apply le_ciInf
      intro n
      have hh := (hbound n).2
      dsimp [F]
      linarith
