import OMAStatements.S_mo_269406
import Mathlib.Analysis.SpecificLimits.Basic

open Filter

-- STUCK_REASON: The Lean MCP tools are unavailable in this session.
-- PARTIAL_PROGRESS: Complete proof with Mathlib signatures checked against documentation.
-- UNSTUCK_IDEA: Run check_lean on this file to verify elaboration and axioms.

theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro A _ l hnonneg hsub
  have ha (h : A) : Subadditive (fun n : ℕ => l (n • h)) := by
    intro m n
    simpa only [add_smul] using hsub (m • h) (n • h)
  have hb (h : A) :
      BddBelow (Set.range (fun n : ℕ => l (n • h) / (n : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hnonneg _) (Nat.cast_nonneg n)
  let s : A → ℝ := fun h => (ha h).lim
  have ht (h : A) :
      Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) atTop (nhds (s h)) :=
    (ha h).tendsto_lim (hb h)
  refine ⟨s, ht, ?_, ?_, ?_⟩
  · intro h
    constructor
    · exact ge_of_tendsto' (ht h) fun n =>
        div_nonneg (hnonneg _) (Nat.cast_nonneg n)
    · simpa only [one_smul, Nat.cast_one, div_one] using
        (ha h).lim_le_div (hb h) (n := 1) one_ne_zero
  · intro x y
    apply le_of_tendsto_of_tendsto (ht (x + y)) ((ht x).add (ht y))
    refine Eventually.of_forall fun n => ?_
    change l (n • (x + y)) / (n : ℝ) ≤
      l (n • x) / (n : ℝ) + l (n • y) / (n : ℝ)
    rw [smul_add, ← add_div]
    exact div_le_div_of_nonneg_right (hsub _ _) (Nat.cast_nonneg n)
  · intro k h
    by_cases hk : k = 0
    · subst k
      rw [zero_smul, Nat.cast_zero, zero_mul]
      apply tendsto_nhds_unique (ht 0)
      simpa only [smul_zero] using
        (tendsto_const_div_atTop_nhds_zero_nat (l (0 : A)))
    · have htop : Tendsto (fun n : ℕ => n * k) atTop atTop := by
        apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
        intro n
        exact Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hk)
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      apply tendsto_nhds_unique (ht (k • h))
      apply (((ht h).comp htop).const_mul (k : ℝ)).congr'
      refine Eventually.of_forall fun n => ?_
      change (k : ℝ) * (l ((n * k) • h) / ((n * k : ℕ) : ℝ)) =
        l (n • (k • h)) / (n : ℝ)
      rw [mul_smul, Nat.cast_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hk']
