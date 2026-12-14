import OMAStatements.S_mo_292482
import Mathlib
open OMA.S_mo_292482 MeasureTheory Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292482.main) := by
  intro h
  obtain ⟨C, _, hc⟩ := h 1 (by decide) 1 2 1 1 (1/2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  let A := Ioo (-2:ℝ) (-1)
  let B := Ioo (1:ℝ) 2
  let D := ann (n := 1) 1 2
  have hd : D = A ∪ B := by
    ext x
    change (1 < |x| ∧ |x| < 2) ↔ (_ ∧ _) ∨ (_ ∧ _)
    simp only [abs_lt, lt_abs, mem_Ioo, A, B] <;> grind
  let u : ℝ → ℝ := fun x => if x < 0 then -1 else 1
  have hn (x : ℝ) (hx : x < 0) : u =ᶠ[𝓝 x] fun _ => -1 := by filter_upwards [gt_mem_nhds hx] with y hy using if_pos hy
  have hp (x : ℝ) (hx : 0 < x) : u =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [lt_mem_nhds hx] with y hy using if_neg (not_lt.mpr hy.le)
  have hs : ContDiffOn ℝ 1 u (closure D) := by
    rw [hd, closure_union]
    dsimp only [A, B]
    rw [closure_Ioo (by norm_num : (-2:ℝ) ≠ -1), closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    intro x hx
    rcases hx with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (hn x (by linarith [h.2]))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hp x (by linarith [h.1]))).contDiffWithinAt
  have hi := hc u hs
  change L D 2 _ ≤ C * L D 1 _ ^ _ * L D 1 _ ^ _ at hi
  have dis : Disjoint A B := Set.disjoint_left.mpr (fun x ha hb => by linarith [ha.2, hb.1])
  have volA : volume A = 1 := by norm_num [A, Real.volume_Ioo]
  have volB : volume B = 1 := by norm_num [B, Real.volume_Ioo]
  have split (f : ℝ → ℝ) (a b : ℝ) (ha : EqOn f (fun _ => a) A) (hb : EqOn f (fun _ => b) B) : (∫ x in D, f x) = a+b := by
    have ia : IntegrableOn f A := (integrableOn_const (C := a) (by simp [volA])).congr_fun ha.symm measurableSet_Ioo
    have ib : IntegrableOn f B := (integrableOn_const (C := b) (by simp [volB])).congr_fun hb.symm measurableSet_Ioo
    rw [hd, setIntegral_union dis measurableSet_Ioo ia ib, setIntegral_congr_fun measurableSet_Ioo ha, setIntegral_congr_fun measurableSet_Ioo hb]
    simp [measureReal_def, volA, volB] <;> ring
  have ua : EqOn u (fun _ => -1) A := fun x hx => (hn x (by linarith [hx.2])).eq_of_nhds
  have ub : EqOn u (fun _ => 1) B := fun x hx => (hp x (by linarith [hx.1])).eq_of_nhds
  have mean : (∫ x in D, u x) = 0 := by rw [split u (-1) 1 ua ub]; norm_num
  have gr : L D 1 (fun x => ‖fderiv ℝ u x‖) = 0 := by
    unfold L
    rw [split _ 0 0]
    · norm_num
    · intro x hx; simp only; rw [(hn x (by linarith [hx.2])).fderiv_eq (𝕜 := ℝ)]; simp
    · intro x hx; simp only; rw [(hp x (by linarith [hx.1])).fderiv_eq (𝕜 := ℝ)]; simp
  rw [gr] at hi
  change L D 2 (fun x => u x - (∫ y in D, u y)/(volume D).toReal) ≤ _ at hi
  rw [mean] at hi
  simp only [zero_div, sub_zero] at hi
  have val : (∫ x in D, |u x| ^ (2:ℝ)) = 1+1 := split _ 1 1 (fun x hx => by rw [ua hx]; norm_num) (fun x hx => by rw [ub hx]; norm_num)
  have lhs : 0 < L D 2 u := by
    unfold L
    rw [val]
    positivity
  have hz : (0:ℝ) ^ (1/2:ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [hz, mul_zero, zero_mul] at hi
  exact (not_lt_of_ge hi) lhs
