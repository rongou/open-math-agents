import OMAStatements.S_mo_466844
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NoisyCircuitMinimax

open OMA.S_mo_466844

private lemma probability_range (p : ℝ) (hp : p ∈ Set.Icc 0 1) (m : ℕ)
    (event : (Fin m → Bool) → Bool) :
    0 ≤ successProbability p m event ∧ successProbability p m event ≤ 1 := by
  induction m with
  | zero =>
    rw [successProbability]
    split <;> norm_num
  | succ m ih =>
    rw [successProbability]
    let event0 := fun flips : Fin m → Bool => event (Fin.cons false flips)
    let event1 := fun flips : Fin m → Bool => event (Fin.cons true flips)
    have hp0 : 0 ≤ p := hp.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    change 0 ≤ (1 - p) * successProbability p m event0 + p * successProbability p m event1 ∧
      (1 - p) * successProbability p m event0 + p * successProbability p m event1 ≤ 1
    refine ⟨add_nonneg (mul_nonneg hp1 (ih event0).1) (mul_nonneg hp0 (ih event1).1), ?_⟩
    calc
      _ ≤ (1 - p) * 1 + p * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih event0).2 hp1)
          (mul_le_mul_of_nonneg_left (ih event1).2 hp0)
      _ = 1 := by ring

private lemma probability_distance_ordered (p q : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) (m : ℕ)
    (event : (Fin m → Bool) → Bool) :
    |successProbability p m event - successProbability q m event| ≤
      1 - (1 - (q - p)) ^ m := by
  induction m with
  | zero => simp [successProbability]
  | succ m ih =>
    let event0 := fun flips : Fin m → Bool => event (Fin.cons false flips)
    let event1 := fun flips : Fin m → Bool => event (Fin.cons true flips)
    let f0 := successProbability p m event0
    let f1 := successProbability p m event1
    let g0 := successProbability q m event0
    let g1 := successProbability q m event1
    let radius := 1 - (1 - (q - p)) ^ m
    have h0 : |f0 - g0| ≤ radius := ih event0
    have h1 : |f1 - g1| ≤ radius := ih event1
    have hx : |f0 - g1| ≤ 1 := by
      have hf := probability_range p hp m event0
      have hg := probability_range q hq m event1
      change 0 ≤ f0 ∧ f0 ≤ 1 at hf
      change 0 ≤ g1 ∧ g1 ≤ 1 at hg
      exact abs_le.mpr ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have hp0 : 0 ≤ p := hp.1
    have hqp0 : 0 ≤ q - p := sub_nonneg.mpr hpq
    rw [successProbability, successProbability]
    change |((1 - p) * f0 + p * f1) - ((1 - q) * g0 + q * g1)| ≤ _
    rw [show ((1 - p) * f0 + p * f1) - ((1 - q) * g0 + q * g1) =
      ((1 - q) * (f0 - g0) + p * (f1 - g1)) + (q - p) * (f0 - g1) by ring]
    calc
      _ ≤ (|(1 - q) * (f0 - g0)| + |p * (f1 - g1)|) + |(q - p) * (f0 - g1)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ ((1 - q) * radius + p * radius) + (q - p) * 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq1, abs_of_nonneg hp0, abs_of_nonneg hqp0]
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h0 hq1) (mul_le_mul_of_nonneg_left h1 hp0))
          (mul_le_mul_of_nonneg_left hx hqp0)
      _ = _ := by
        unfold radius
        rw [pow_succ]
        ring

private lemma probability_distance (p q : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (m : ℕ) (event : (Fin m → Bool) → Bool) :
    |successProbability p m event - successProbability q m event| ≤
      1 - (1 - |p - q|) ^ m := by
  rcases le_total p q with hpq | hqp
  · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr hpq)]
    exact probability_distance_ordered p q hp hq hpq m event
  · rw [abs_sub_comm (successProbability p m event), abs_of_nonneg (sub_nonneg.mpr hqp)]
    exact probability_distance_ordered q p hq hp hqp m event

private lemma infimum_shift_le {ι : Type} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) (radius : ℝ) (h : ∀ i, f i ≤ g i + radius) :
    Finset.univ.inf' Finset.univ_nonempty f ≤
      Finset.univ.inf' Finset.univ_nonempty g + radius := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  rw [heq]
  exact (Finset.inf'_le f hi).trans (h i)

private lemma supremum_shift_le {ι : Type} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) (radius : ℝ) (h : ∀ i, f i ≤ g i + radius) :
    Finset.univ.sup' Finset.univ_nonempty f ≤
      Finset.univ.sup' Finset.univ_nonempty g + radius := by
  refine Finset.sup'_le _ _ fun i hi => (h i).trans ?_
  exact add_le_add_left (Finset.le_sup' g hi) radius

private lemma minimax_one_sided {m : ℕ} {Target Simulator Input : Type}
    [Fintype Target] [Fintype Simulator] [Fintype Input]
    [Nonempty Target] [Nonempty Simulator] [Nonempty Input]
    (target : Target → Input → Bool)
    (simulate : Simulator → Input → (Fin m → Bool) → Bool)
    (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    minimaxValue target simulate p ≤ minimaxValue target simulate q +
      (1 - (1 - |p - q|) ^ m) := by
  unfold minimaxValue
  apply infimum_shift_le
  intro a
  apply supremum_shift_le
  intro b
  apply infimum_shift_le
  intro x
  have h := (abs_le.mp (probability_distance p q hp hq m
    (fun flips => decide (target a x = simulate b x flips)))).2
  linarith

end NoisyCircuitMinimax

open NoisyCircuitMinimax in
theorem OMA.solution : type_of% @OMA.S_mo_466844.main := by
  intro m Target Simulator Input _ _ _ _ _ _ target simulate p q hp hq
  have h1 := minimax_one_sided target simulate p q hp hq
  have h2 := minimax_one_sided target simulate q p hq hp
  rw [abs_sub_comm q p] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
