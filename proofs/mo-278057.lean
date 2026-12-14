import OMAStatements.S_mo_278057
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_278057

theorem OMA.solution : type_of% @OMA.S_mo_278057.main := by
  intro q hq
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  let a : ℕ → ℝ := fun n => (heronSeq q n : ℝ)
  have ha0 : a 0 = 1 := by simp [a, heronSeq]
  have hasucc : ∀ n, a (n + 1) = (a n + (q : ℝ) / a n) / 2 := by
    intro n
    simp [a, heronSeq]
  have ha_pos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => rw [ha0]; norm_num
    | succ n ih =>
      rw [hasucc]
      positivity
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqR.le
  have ha_ge : ∀ n, Real.sqrt (q : ℝ) ≤ a (n + 1) := by
    intro n
    rw [hasucc]
    have hpos := ha_pos n
    have hdiff : (a n + (q : ℝ) / a n) / 2 - Real.sqrt (q : ℝ) =
        (a n - Real.sqrt (q : ℝ)) ^ 2 / (2 * a n) := by
      field_simp [hpos.ne']
      nlinarith [hsq]
    have hnonneg : 0 ≤ (a n - Real.sqrt (q : ℝ)) ^ 2 / (2 * a n) := by positivity
    linarith
  let b : ℕ → ℝ := fun n => a (n + 1)
  have hb_ge : ∀ n, Real.sqrt (q : ℝ) ≤ b n := ha_ge
  have hb_step : ∀ n, b (n + 1) ≤ b n := by
    intro n
    change a (n + 2) ≤ a (n + 1)
    rw [hasucc (n + 1)]
    have hpos := ha_pos (n + 1)
    have hge := ha_ge n
    have hsq_le : (q : ℝ) ≤ a (n + 1) ^ 2 := by
      rw [← hsq]
      have hsqrt_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hdiff : a (n + 1) - (a (n + 1) + (q : ℝ) / a (n + 1)) / 2 =
        (a (n + 1) ^ 2 - (q : ℝ)) / (2 * a (n + 1)) := by
      field_simp [hpos.ne']
      ring
    have hnonneg : 0 ≤ (a (n + 1) ^ 2 - (q : ℝ)) / (2 * a (n + 1)) := by
      apply div_nonneg (by linarith) (by positivity)
    linarith
  have hb_anti : Antitone b := antitone_nat_of_succ_le hb_step
  have hb_bdd : BddBelow (Set.range b) := ⟨Real.sqrt (q : ℝ), by rintro _ ⟨n, rfl⟩; exact hb_ge n⟩
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds (⨅ n, b n)) :=
    tendsto_atTop_ciInf hb_anti hb_bdd
  set L := ⨅ n, b n
  have hL_ge : Real.sqrt (q : ℝ) ≤ L := le_ciInf hb_ge
  have hL_pos : 0 < L := (Real.sqrt_pos.mpr hqR).trans_le hL_ge
  have hb_shift : Filter.Tendsto (fun n => b (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hb_tendsto
  have hb_rhs : Filter.Tendsto (fun n => (b n + (q : ℝ) / b n) / 2) Filter.atTop
      (nhds ((L + (q : ℝ) / L) / 2)) :=
    (hb_tendsto.add (tendsto_const_nhds.div hb_tendsto hL_pos.ne')).div_const 2
  have hEq : (fun n => b (n + 1)) = (fun n => (b n + (q : ℝ) / b n) / 2) := by
    funext n
    exact hasucc (n + 1)
  rw [hEq] at hb_shift
  have hL_eq : L = (L + (q : ℝ) / L) / 2 := tendsto_nhds_unique hb_shift hb_rhs
  have hL_sq : L ^ 2 = (q : ℝ) := by
    field_simp [hL_pos.ne'] at hL_eq
    nlinarith
  have hL_sqrt : L = Real.sqrt (q : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR
    nlinarith [hsq, hL_sq]
  rw [hL_sqrt] at hb_tendsto
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hb_tendsto
