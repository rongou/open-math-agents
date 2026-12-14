import OMAStatements.S_mo_459313
import Mathlib

namespace OMA.S_mo_459313
open MeasureTheory
open scoped ENNReal

private lemma cont_end {n : ℕ} (σ : ℝ) : Continuous (endpoint (n := n) σ) := by
  unfold endpoint direction
  fun_prop

private lemma meas_near {n : ℕ} (σ ε : ℝ) : MeasurableSet (nearBoth (n := n) σ ε) := by
  exact ((isOpen_lt (cont_end σ).norm continuous_const).inter
    (isOpen_lt (cont_end (1 - σ)).norm continuous_const)).measurableSet

private def shift (n : ℕ) (a : Phase) : Fin (n + 1) → Phase := Fin.cons a 0

private lemma delta {n : ℕ} (σ : ℝ) (x : Fin (n + 1) → Phase) (a b : Phase) :
    ‖endpoint σ (shift n a + x) - endpoint σ (shift n b + x)‖ =
      ‖direction a - direction b‖ := by
  have hz : ‖(AddCircle.toCircle (x 0) : ℂ)‖ = 1 := by
    simpa using mem_sphere_iff_norm.mp (AddCircle.toCircle (x 0)).property
  simp [endpoint, Fin.sum_univ_succ, shift, direction, AddCircle.toCircle_add,
    ← sub_mul, hz]

private lemma pack (n : ℕ) (σ ε : ℝ) (S : Finset Phase)
    (h : (↑S : Set Phase).Pairwise
      (fun a b => 2 * ε ≤ ‖direction a - direction b‖)) :
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  let U := fun a : Phase => (fun x => shift n a + x) ⁻¹' nearBoth σ ε
  have hm (a : Phase) : MeasurableSet (U a) := by
    exact (meas_near σ ε).preimage (measurable_const.add measurable_id)
  have hd : (↑S : Set Phase).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have h1 := h ha hb hab
    have h2 := norm_sub_le (endpoint σ (shift n a + x))
      (endpoint σ (shift n b + x))
    rw [delta] at h2
    exact (not_lt_of_ge h1) (h2.trans_lt
      (by simpa [two_mul] using add_lt_add hxa.1 hxb.1))
  have he (a : Phase) :
      phases (n + 1) (U a) = phases (n + 1) (nearBoth σ ε) := by
    exact (measurePreserving_pi _ _
      (fun i => measurePreserving_add_left AddCircle.haarAddCircle
        (shift n a i))).measure_preimage (meas_near (n := n + 1) σ ε).nullMeasurableSet
  have hu := measure_biUnion_finset hd (fun i _ => hm i)
    (μ := phases (n + 1))
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const,
    nsmul_eq_mul] at hu
  rw [← hu]
  unfold phases
  exact prob_le_one

end OMA.S_mo_459313

open OMA.S_mo_459313 in
theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨pack, ?_⟩
  intro n σ ε hε
  let a : Phase := ((1 / 2 : ℝ) : Phase)
  have ha : direction a = -1 := by
    change (Circle.exp _ : ℂ) = -1
    rw [Circle.coe_exp]
    convert Complex.exp_pi_mul_I using 2 <;> push_cast <;> ring
  have hz : direction 0 = 1 := by simp [direction]
  have hne : (0 : Phase) ≠ a := by
    intro h
    rw [← h, hz] at ha
    norm_num at ha
  have hp : (↑({0, a} : Finset Phase) : Set Phase).Pairwise
      (fun x y => 2 * ε ≤ ‖direction x - direction y‖) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · norm_num [hz, ha]
        linarith
    · rcases hy with rfl | rfl
      · norm_num [hz, ha]
        linarith
      · exact False.elim (hxy rfl)
  have h := pack n σ ε {0, a} hp
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl (by norm_num))).2
  simpa [hne, mul_comm] using h
