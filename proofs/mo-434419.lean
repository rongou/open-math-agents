import OMAStatements.S_mo_434419
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_434419

private def omegaSign (m : ℤ) (u v : ℕ × ℕ) : ℚ :=
  (-1 : ℚ) ^ (m * ((u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ)))

private lemma omegaSign_cocycle (m : ℤ) (u v w : ℕ × ℕ) :
    omegaSign m u v * omegaSign m (u.1 + v.1, u.2 + v.2) w =
    omegaSign m v w * omegaSign m u (v.1 + w.1, v.2 + w.2) := by
  unfold omegaSign
  rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  congr 1
  push_cast
  ring

private lemma ksMul_single_single (m : ℤ) (u v : ℕ × ℕ) (c d : ℚ) :
    ksMul m (Finsupp.single u c) (Finsupp.single v d) =
      Finsupp.single (u.1 + v.1, u.2 + v.2) (omegaSign m u v * c * d) := by
  unfold ksMul omegaSign
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma ksMul_add_left (m : ℤ) (f₁ f₂ g : (ℕ × ℕ) →₀ ℚ) :
    ksMul m (f₁ + f₂) g = ksMul m f₁ g + ksMul m f₂ g := by
  unfold ksMul
  rw [Finsupp.sum_add_index']
  · intro u
    simp
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun v _ => ?_
    rw [← Finsupp.single_add]
    congr 1
    ring

private lemma ksMul_add_right (m : ℤ) (f g₁ g₂ : (ℕ × ℕ) →₀ ℚ) :
    ksMul m f (g₁ + g₂) = ksMul m f g₁ + ksMul m f g₂ := by
  unfold ksMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.sum_add_index']
  · intro v; simp
  · intro v d₁ d₂
    rw [← Finsupp.single_add]
    congr 1
    ring

theorem OMA.solution : type_of% @OMA.S_mo_434419.main := by
  intro m
  refine ⟨?_, ?_, ?_, ksMul_add_left m, ksMul_add_right m, ?_⟩
  · intro a b c d
    rw [ksMul_single_single]
    simp [omegaSign, Finsupp.smul_single]
  · intro f
    constructor
    · unfold ksMul ksOne
      rw [Finsupp.sum_single_index (by simp)]
      conv_rhs => rw [← Finsupp.sum_single f]
      refine Finsupp.sum_congr fun v _ => ?_
      simp
    · unfold ksMul ksOne
      conv_rhs => rw [← Finsupp.sum_single f]
      refine Finsupp.sum_congr fun u _ => ?_
      rw [Finsupp.sum_single_index (by simp)]
      simp
  · intro f g h
    induction f using Finsupp.induction_linear with
    | zero => simp [ksMul]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [ksMul_add_left, ksMul_add_left, ksMul_add_left, ih₁, ih₂]
    | single u c =>
      induction g using Finsupp.induction_linear with
      | zero => simp [ksMul]
      | add g₁ g₂ ih₁ ih₂ =>
        rw [ksMul_add_right, ksMul_add_left, ksMul_add_left, ksMul_add_right, ih₁, ih₂]
      | single v d =>
        induction h using Finsupp.induction_linear with
        | zero => simp [ksMul]
        | add h₁ h₂ ih₁ ih₂ =>
          rw [ksMul_add_right, ksMul_add_right, ksMul_add_right, ih₁, ih₂]
        | single w e =>
          rw [ksMul_single_single, ksMul_single_single, ksMul_single_single, ksMul_single_single]
          have hidx : (u.1 + v.1 + w.1, u.2 + v.2 + w.2) = (u.1 + (v.1 + w.1), u.2 + (v.2 + w.2)) := by
            ext <;> omega
          rw [hidx]
          congr 1
          have hcoc := omegaSign_cocycle m u v w
          linear_combination c * d * e * hcoc
  · intro r f g
    constructor
    · induction f using Finsupp.induction_linear with
      | zero => simp [ksMul]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [smul_add, ksMul_add_left, ksMul_add_left, smul_add, ih₁, ih₂]
      | single u c =>
        induction g using Finsupp.induction_linear with
        | zero => simp [ksMul]
        | add g₁ g₂ ih₁ ih₂ =>
          rw [ksMul_add_right, ksMul_add_right, smul_add, ih₁, ih₂]
        | single v d =>
          rw [Finsupp.smul_single, ksMul_single_single, ksMul_single_single, Finsupp.smul_single]
          congr 1
          simp [smul_eq_mul]
          ring
    · induction f using Finsupp.induction_linear with
      | zero => simp [ksMul]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [ksMul_add_left, ksMul_add_left, smul_add, ih₁, ih₂]
      | single u c =>
        induction g using Finsupp.induction_linear with
        | zero => simp [ksMul]
        | add g₁ g₂ ih₁ ih₂ =>
          rw [smul_add, ksMul_add_right, ksMul_add_right, smul_add, ih₁, ih₂]
        | single v d =>
          rw [Finsupp.smul_single, ksMul_single_single, ksMul_single_single, Finsupp.smul_single]
          congr 1
          simp [smul_eq_mul]
          ring
