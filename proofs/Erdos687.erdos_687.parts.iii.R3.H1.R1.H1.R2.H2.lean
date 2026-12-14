import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import Mathlib

-- Credit: @tharunekam

/-!
# The van der Corput B-process for power bounds on exponential sums

Copyright (c) 2026 Expdb contributors. All rights reserved.
Released under the Apache License, Version 2.0, as described in the repository LICENSE.
The 29 original modules are from teorth/expdb at b6152785cc500eb1cb893d6799883d1f5aaff41b.
The sections retain the definitions and lemmas used in this proof. The two local
comparison notations are written as their ordinary definitions. Continuity of
the squared norm uses the original continuity lemma directly.
Finite Big-O sums use the lambda-shaped lemma in the target Mathlib.
-/

/- ## Expdb.Basic.Definitions -/
section
section
namespace Expdb
def IsSeparatedFamily {ι α : Type*} [PseudoMetricSpace α] (δ : ℝ) (x : ι → α) : Prop :=
  Pairwise fun i j => δ ≤ dist (x i) (x j)
def IsSeparated {α : Type*} [PseudoMetricSpace α] (δ : ℝ) (W : Finset α) : Prop :=
  IsSeparatedFamily δ fun t : W => (t : α)
abbrev IsOneSeparated {α : Type*} [PseudoMetricSpace α] (W : Finset α) : Prop :=
  IsSeparated 1 W
def IsBoundedFamily {ι β : Type*} [Norm β] (C : ℝ) (a : ι → β) : Prop :=
  ∀ i, ‖a i‖ ≤ C
abbrev IsOneBounded {ι β : Type*} [Norm β] (a : ι → β) : Prop :=
  IsBoundedFamily 1 a
end Expdb
end
end

/- ## Expdb.Basic.Asymptotics -/
section
section
open Filter Topology
namespace Expdb
universe u v
abbrev VariableObject (α : Type u) := ℕ → α
abbrev VariableFunction (domain : VariableObject (Type u)) (codomain : Type v) :=
  ∀ i, domain i → codomain
namespace VariableObject
abbrev fixed {α : Type u} (x : α) : VariableObject α := fun _ ↦ x
variable {α : Type u} [SeminormedAddCommGroup α]
def IsBounded (X : VariableObject α) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ‖X i‖ ≤ C
def IsUnbounded (X : VariableObject α) : Prop :=
  Tendsto (fun i ↦ ‖X i‖) atTop atTop
theorem isUnbounded_iff_tendsto_atTop {X : VariableObject ℝ} (hX : ∀ i, 0 ≤ X i) :
    X.IsUnbounded ↔ Tendsto X atTop atTop := by
  rw [IsUnbounded]
  exact tendsto_congr fun i ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hX i)]
def IsInfinitesimal (X : VariableObject α) : Prop :=
  Tendsto (fun i ↦ ‖X i‖) atTop (nhds 0)
theorem isInfinitesimal_iff_forall_pos (X : VariableObject α) :
    X.IsInfinitesimal ↔
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ‖X i‖ < δ := by
  rw [IsInfinitesimal, Metric.tendsto_nhds]
  simp only [dist_zero_right, norm_norm]
end VariableObject
namespace VariableFunction
variable {domain : VariableObject (Type u)}
variable {α : Type v} [SeminormedAddCommGroup α]
def IsChoicewiseBounded (f : VariableFunction domain α) : Prop :=
  ∀ x : ∀ i, domain i, VariableObject.IsBounded (fun i ↦ f i (x i))
def IsChoicewiseInfinitesimal (f : VariableFunction domain α) : Prop :=
  ∀ x : ∀ i, domain i, VariableObject.IsInfinitesimal (fun i ↦ f i (x i))
example :
    (∀ x : ℝ, VariableObject.IsInfinitesimal
      (fun i : ℕ ↦ x / ((i : ℝ) + 1))) ∧
    ¬ IsChoicewiseInfinitesimal
      ((fun i (x : ℝ) ↦ x / ((i : ℝ) + 1)) :
        VariableFunction (VariableObject.fixed ℝ) ℝ) := by
  constructor
  · intro x
    rw [VariableObject.IsInfinitesimal]
    have h := (tendsto_const_nhds (x := x)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [div_eq_mul_inv] using h.norm
  · intro h
    have hx := h (fun i : ℕ ↦ (i : ℝ) + 1)
    have hsmall :=
      (VariableObject.isInfinitesimal_iff_forall_pos _).1 hx 1 zero_lt_one
    rw [Filter.eventually_atTop] at hsmall
    obtain ⟨N, hN⟩ := hsmall
    have hcontra := hN N le_rfl
    have hdenom : (N : ℝ) + 1 ≠ 0 := by positivity
    change ‖((N : ℝ) + 1) / ((N : ℝ) + 1)‖ < 1 at hcontra
    rw [div_self hdenom, norm_one] at hcontra
    exact (lt_irrefl (1 : ℝ)) hcontra
end VariableFunction
section InfinitesimalRelations
variable {E : Type u} [SeminormedAddCommGroup E]
def IsEqUpToInfinitesimal (X Y : VariableObject E) : Prop :=
  (X - Y).IsInfinitesimal
def IsLEUpToInfinitesimal (X Y : VariableObject ℝ) : Prop :=
  VariableObject.IsInfinitesimal (fun i ↦ max (X i - Y i) 0)

theorem isEqUpToInfinitesimal_iff_tendsto_sub
    (X Y : VariableObject E) :
    (Expdb.IsEqUpToInfinitesimal (X) (Y)) ↔ Tendsto (fun i ↦ X i - Y i) atTop (nhds 0) := by
  rw [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal]
  change Tendsto (fun i ↦ ‖X i - Y i‖) atTop (nhds 0) ↔
    Tendsto (fun i ↦ X i - Y i) atTop (nhds 0)
  exact tendsto_zero_iff_norm_tendsto_zero.symm
theorem IsEqUpToInfinitesimal.refl (X : VariableObject E) :
    Expdb.IsEqUpToInfinitesimal (X) (X) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub]
  simpa only [Pi.sub_apply, sub_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (nhds 0))
theorem IsEqUpToInfinitesimal.symm
    {X Y : VariableObject E} (h : Expdb.IsEqUpToInfinitesimal (X) (Y)) :
    Expdb.IsEqUpToInfinitesimal (Y) (X) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at h ⊢
  simpa only [Pi.sub_apply, neg_sub, neg_zero] using h.neg
theorem IsEqUpToInfinitesimal.trans
    {X Y Z : VariableObject E} (hXY : Expdb.IsEqUpToInfinitesimal (X) (Y)) (hYZ : Expdb.IsEqUpToInfinitesimal (Y) (Z)) :
    Expdb.IsEqUpToInfinitesimal (X) (Z) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at hXY hYZ ⊢
  simpa only [sub_add_sub_cancel, zero_add] using hXY.add hYZ
theorem IsEqUpToInfinitesimal.neg
    {X Y : VariableObject E} (h : Expdb.IsEqUpToInfinitesimal (X) (Y)) :
    Expdb.IsEqUpToInfinitesimal (-X) (-Y) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at h ⊢
  simpa [sub_eq_add_neg, add_comm] using h.neg
theorem IsEqUpToInfinitesimal.add
    {X₁ X₂ Y₁ Y₂ : VariableObject E}
    (h₁ : Expdb.IsEqUpToInfinitesimal (X₁) (Y₁)) (h₂ : Expdb.IsEqUpToInfinitesimal (X₂) (Y₂)) :
    Expdb.IsEqUpToInfinitesimal (X₁ + X₂) (Y₁ + Y₂) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at h₁ h₂ ⊢
  simpa only [Pi.add_apply, add_sub_add_comm, zero_add] using h₁.add h₂
theorem IsEqUpToInfinitesimal.sub
    {X₁ X₂ Y₁ Y₂ : VariableObject E}
    (h₁ : Expdb.IsEqUpToInfinitesimal (X₁) (Y₁)) (h₂ : Expdb.IsEqUpToInfinitesimal (X₂) (Y₂)) :
    Expdb.IsEqUpToInfinitesimal (X₁ - X₂) (Y₁ - Y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsEqUpToInfinitesimal.const_smul
    {𝕜 : Type u} {F : Type v}
    [NormedField 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {X Y : VariableObject F} (h : Expdb.IsEqUpToInfinitesimal (X) (Y)) (c : 𝕜) :
    Expdb.IsEqUpToInfinitesimal (c • X) (c • Y) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at h ⊢
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_sub, smul_zero] using h.const_smul c
theorem isEqUpToInfinitesimal_iff_forall_pos
    (X Y : VariableObject E) :
    (Expdb.IsEqUpToInfinitesimal (X) (Y)) ↔
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ‖X i - Y i‖ < δ := by
  rw [IsEqUpToInfinitesimal, VariableObject.isInfinitesimal_iff_forall_pos]
  simp only [Pi.sub_apply]
end InfinitesimalRelations
namespace VariableObject
theorem isBounded_iff_isBigO_one {E : Type*} [SeminormedAddCommGroup E]
    (X : VariableObject E) : X.IsBounded ↔ X =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_one_iff ℝ]
  rfl
theorem IsBounded.const {E : Type*} [SeminormedAddCommGroup E] (c : E) :
    IsBounded (fixed c) := ⟨‖c‖, Eventually.of_forall fun _ ↦ le_rfl⟩
theorem IsBounded.sub {E : Type*} [SeminormedAddCommGroup E] {X Y : VariableObject E}
    (hX : X.IsBounded) (hY : Y.IsBounded) : (X - Y).IsBounded := by
  rw [isBounded_iff_isBigO_one] at hX hY ⊢
  exact hX.sub hY
theorem IsBounded.mul {X Y : VariableObject ℝ} (hX : X.IsBounded) (hY : Y.IsBounded) :
    (X * Y).IsBounded := by
  rw [isBounded_iff_isBigO_one] at hX hY ⊢
  change (fun i ↦ X i * Y i) =O[atTop] (fun _ ↦ (1 : ℝ))
  simpa only [one_mul] using hX.mul hY
theorem IsBounded.sum {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    {X : ι → VariableObject E} (hX : ∀ j ∈ s, (X j).IsBounded) :
    IsBounded (fun i ↦ ∑ j ∈ s, X j i) := by
  rw [isBounded_iff_isBigO_one]
  exact Asymptotics.IsBigO.fun_sum fun j hj ↦ (isBounded_iff_isBigO_one _).1 (hX j hj)
theorem isBounded_inv_of_norm_ge {X : VariableObject ℝ} {c : ℝ} (hc : 0 < c)
    (hX : ∀ᶠ i in atTop, c ≤ ‖X i‖) : IsBounded (fun i ↦ (X i)⁻¹) := by
  refine ⟨c⁻¹, hX.mono fun i hi ↦ ?_⟩
  rw [norm_inv]
  exact inv_anti₀ hc hi
end VariableObject
theorem IsEqUpToInfinitesimal.isBounded_left {E : Type*} [SeminormedAddCommGroup E]
    {X Y : VariableObject E} (h : Expdb.IsEqUpToInfinitesimal (X) (Y)) (hY : Y.IsBounded) : X.IsBounded := by
  obtain ⟨C, hC⟩ := hY
  have hsmall := (isEqUpToInfinitesimal_iff_forall_pos X Y).1 h 1 zero_lt_one
  refine ⟨1 + C, ?_⟩
  filter_upwards [hsmall, hC] with i hi hYi
  calc
    ‖X i‖ = ‖X i - Y i + Y i‖ := by rw [sub_add_cancel]
    _ ≤ ‖X i - Y i‖ + ‖Y i‖ := norm_add_le _ _
    _ ≤ 1 + C := add_le_add hi.le hYi
theorem IsEqUpToInfinitesimal.congr {E : Type*} [SeminormedAddCommGroup E]
    {X Y X' Y' : VariableObject E} (h : Expdb.IsEqUpToInfinitesimal (X) (Y))
    (hX : X =ᶠ[atTop] X') (hY : Y =ᶠ[atTop] Y') : Expdb.IsEqUpToInfinitesimal (X') (Y') := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at h ⊢
  apply h.congr'
  filter_upwards [hX, hY] with i hiX hiY
  rw [hiX, hiY]
theorem IsEqUpToInfinitesimal.sum {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    {X Y : ι → VariableObject E} (h : ∀ j ∈ s, Expdb.IsEqUpToInfinitesimal (X j) (Y j)) :
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ ∑ j ∈ s, X j i)) ((fun i ↦ ∑ j ∈ s, Y j i)) := by
  rw [isEqUpToInfinitesimal_iff_tendsto_sub]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const_zero] using
    tendsto_finsetSum s fun j hj ↦ (isEqUpToInfinitesimal_iff_tendsto_sub _ _).1 (h j hj)
theorem IsEqUpToInfinitesimal.mul {X Y X' Y' : VariableObject ℝ}
    (hX : Expdb.IsEqUpToInfinitesimal (X) (X')) (hY : Expdb.IsEqUpToInfinitesimal (Y) (Y')) (hX' : X'.IsBounded) (hY' : Y'.IsBounded) :
    Expdb.IsEqUpToInfinitesimal (X * Y) (X' * Y') := by
  have hYbdd : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖Y i‖) :=
    (Asymptotics.isBigO_one_iff ℝ).1
      ((VariableObject.isBounded_iff_isBigO_one _).1 (hY.isBounded_left hY'))
  have hX'bdd : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖X' i‖) :=
    (Asymptotics.isBigO_one_iff ℝ).1 ((VariableObject.isBounded_iff_isBigO_one _).1 hX')
  rw [isEqUpToInfinitesimal_iff_tendsto_sub] at hX hY ⊢
  have hsum := (hX.zero_mul_isBoundedUnder_le hYbdd).add
    (hY.zero_mul_isBoundedUnder_le hX'bdd)
  convert hsum using 1
  · ext i
    simp only [Pi.mul_apply]
    ring
  · simp
theorem IsEqUpToInfinitesimal.inv {X Y : VariableObject ℝ} (h : Expdb.IsEqUpToInfinitesimal (X) (Y)) {c : ℝ}
    (hc : 0 < c) (hY : ∀ᶠ i in atTop, c ≤ ‖Y i‖) :
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ (X i)⁻¹)) ((fun i ↦ (Y i)⁻¹)) := by
  have hsmall := (isEqUpToInfinitesimal_iff_forall_pos X Y).1 h (c / 2) (half_pos hc)
  have hX : ∀ᶠ i in atTop, c / 2 ≤ ‖X i‖ := by
    filter_upwards [hsmall, hY] with i hi hYi
    have := norm_sub_norm_le (Y i) (X i)
    rw [norm_sub_rev] at this
    linarith
  have hprod : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖(X i)⁻¹ * (Y i)⁻¹‖) :=
    (Asymptotics.isBigO_one_iff ℝ).1
      ((VariableObject.isBounded_iff_isBigO_one _).1
        ((VariableObject.isBounded_inv_of_norm_ge (half_pos hc) hX).mul
          (VariableObject.isBounded_inv_of_norm_ge hc hY)))
  have hneg := ((isEqUpToInfinitesimal_iff_tendsto_sub X Y).1 h).neg
  rw [isEqUpToInfinitesimal_iff_tendsto_sub]
  have hzero : Tendsto (fun i ↦ -(X i - Y i)) atTop (𝓝 0) := by simpa using hneg
  refine (hzero.zero_mul_isBoundedUnder_le hprod).congr' ?_
  filter_upwards [hX, hY] with i hXi hYi
  have hXne := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hc) hXi)
  have hYne := norm_pos_iff.1 (lt_of_lt_of_le hc hYi)
  rw [inv_sub_inv' hXne hYne]
  ring
theorem isLEUpToInfinitesimal_iff_forall_pos (X Y : VariableObject ℝ) :
    (Expdb.IsLEUpToInfinitesimal (X) (Y)) ↔
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, X i ≤ Y i + δ := by
  rw [IsLEUpToInfinitesimal, VariableObject.isInfinitesimal_iff_forall_pos]
  constructor
  · intro h δ hδ
    filter_upwards [h δ hδ] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hi
    linarith [le_max_left (X i - Y i) 0]
  · intro h δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    filter_upwards [h (δ / 2) hδ2] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by linarith) hδ
theorem isEqUpToInfinitesimal_iff_leUpToInfinitesimal
    (X Y : VariableObject ℝ) :
    (Expdb.IsEqUpToInfinitesimal (X) (Y)) ↔ (Expdb.IsLEUpToInfinitesimal (X) (Y) ∧ Expdb.IsLEUpToInfinitesimal (Y) (X)) := by
  rw [isEqUpToInfinitesimal_iff_forall_pos,
    isLEUpToInfinitesimal_iff_forall_pos,
    isLEUpToInfinitesimal_iff_forall_pos]
  constructor
  · intro h
    constructor
    · intro δ hδ
      filter_upwards [h δ hδ] with i hi
      rw [Real.norm_eq_abs] at hi
      linarith [lt_of_le_of_lt (le_abs_self (X i - Y i)) hi]
    · intro δ hδ
      filter_upwards [h δ hδ] with i hi
      rw [Real.norm_eq_abs] at hi
      linarith [lt_of_le_of_lt (neg_le_abs (X i - Y i)) hi]
  · rintro ⟨hXY, hYX⟩ δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    filter_upwards [hXY (δ / 2) hδ2, hYX (δ / 2) hδ2] with i hiXY hiYX
    rw [Real.norm_eq_abs]
    rw [abs_lt]
    constructor <;> linarith
end Expdb
end
end

/- ## Expdb.Basic.PowerAsymptotics -/
section
section
open Filter Topology

noncomputable section
namespace Expdb
def IsPowerAsymptotic (N T : VariableObject ℝ) (α : ℝ) : Prop :=
  ∃ exponent : VariableObject ℝ,
    Expdb.IsEqUpToInfinitesimal (exponent) (VariableObject.fixed α) ∧
      ∀ᶠ i in atTop, N i = T i ^ exponent i
def IsPowerBounded {E : Type*} [SeminormedAddCommGroup E]
    (X : VariableObject E) (T : VariableObject ℝ) (β : ℝ) : Prop :=
  ∃ exponent : VariableObject ℝ,
    Expdb.IsEqUpToInfinitesimal (exponent) (VariableObject.fixed β) ∧
      Asymptotics.IsBigO atTop X (fun i ↦ T i ^ exponent i)
theorem IsPowerAsymptotic.comp_tendsto
    {N T : VariableObject ℝ} {α : ℝ} (h : IsPowerAsymptotic N T α)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsPowerAsymptotic (N ∘ φ) (T ∘ φ) α := by
  obtain ⟨e, he, heq⟩ := h
  refine ⟨e ∘ φ, ?_, hφ.eventually heq⟩
  rw [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal] at he ⊢
  exact he.comp hφ
private theorem isEqUpToInfinitesimal_fixed_iff_tendsto {e : VariableObject ℝ} {α : ℝ} :
    Expdb.IsEqUpToInfinitesimal (e) (VariableObject.fixed α) ↔ Tendsto e atTop (𝓝 α) := by
  rw [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal]
  constructor
  · intro he
    have hzero : Tendsto (fun i ↦ e i - α) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr he
    simpa using hzero.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ α) atTop (𝓝 α))
  · intro he
    simpa using (he.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ α) atTop (𝓝 α))).norm
theorem IsPowerAsymptotic.change_base {N S T : VariableObject ℝ} {α κ : ℝ}
    (hN : IsPowerAsymptotic N T α) (hS : IsPowerAsymptotic S T κ)
    (hκ : 0 < κ) (hT : ∀ i, 1 ≤ T i) :
    IsPowerAsymptotic N S (α / κ) := by
  obtain ⟨a, ha, hNa⟩ := hN
  obtain ⟨b, hb, hSb⟩ := hS
  have hatop := isEqUpToInfinitesimal_fixed_iff_tendsto.mp ha
  have hbtop := isEqUpToInfinitesimal_fixed_iff_tendsto.mp hb
  refine ⟨a / b, isEqUpToInfinitesimal_fixed_iff_tendsto.mpr (hatop.div hbtop hκ.ne'), ?_⟩
  have hbpos := hbtop.eventually (lt_mem_nhds hκ)
  filter_upwards [hNa, hSb, hbpos] with i hiN hiS hiB
  rw [hiN, hiS, ← Real.rpow_mul (zero_le_one.trans (hT i))]
  congr 1
  dsimp
  field_simp
theorem IsPowerAsymptotic.eventually_between
    {N T : VariableObject ℝ} {α ε : ℝ}
    (hNT : IsPowerAsymptotic N T α)
    (hT : ∀ᶠ i in atTop, 1 ≤ T i)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, T i ^ (α - ε) ≤ N i ∧ N i ≤ T i ^ (α + ε) := by
  obtain ⟨exponent, hexponent, hN⟩ := hNT
  obtain ⟨hexponent_le, halpha_le⟩ :=
    (isEqUpToInfinitesimal_iff_leUpToInfinitesimal
      exponent (VariableObject.fixed α)).1 hexponent
  have hupper := (isLEUpToInfinitesimal_iff_forall_pos
    exponent (VariableObject.fixed α)).1 hexponent_le ε hε
  have hlower := (isLEUpToInfinitesimal_iff_forall_pos
    (VariableObject.fixed α) exponent).1 halpha_le ε hε
  filter_upwards [hT, hN, hupper, hlower] with i hiT hiN hiupper hilower
  rw [hiN]
  exact
    ⟨Real.rpow_le_rpow_of_exponent_le hiT (by linarith),
      Real.rpow_le_rpow_of_exponent_le hiT (by linarith)⟩
theorem isPowerAsymptotic_of_logb_tendsto
    {N T : VariableObject ℝ} {α : ℝ}
    (hT : ∀ᶠ i in atTop, 1 < T i) (hN : ∀ᶠ i in atTop, 0 < N i)
    (hexponent : Tendsto (fun i ↦ Real.logb (T i) (N i)) atTop (nhds α)) :
    IsPowerAsymptotic N T α := by
  let exponent : VariableObject ℝ := fun i ↦ Real.logb (T i) (N i)
  refine ⟨exponent, ?_, ?_⟩
  · rw [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal]
    have hsub : Tendsto (fun i ↦ Real.logb (T i) (N i) - α) atTop (nhds 0) := by
      simpa using hexponent.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ α) atTop (nhds α))
    convert (continuous_norm.tendsto 0).comp hsub using 1 <;>
      simp [Function.comp_def, exponent, VariableObject.fixed]
  · filter_upwards [hT, hN] with i hiT hiN
    exact (Real.rpow_logb (zero_lt_one.trans hiT) hiT.ne' hiN).symm
private theorem tendsto_logb_of_between_const_rpow
    {N T : VariableObject ℝ} {α A B : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 < B)
    (hNtop : Tendsto N atTop atTop)
    (hT : ∀ᶠ i in atTop, A * N i ^ α⁻¹ ≤ T i ∧ T i ≤ B * N i ^ α⁻¹) :
    Tendsto (fun i ↦ Real.logb (T i) (N i)) atTop (nhds α) := by
  have hlogNtop : Tendsto (fun i ↦ Real.log (N i)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNtop
  have hNgt : ∀ᶠ i in atTop, 1 < N i := hNtop.eventually (eventually_gt_atTop 1)
  have hlogNpos : ∀ᶠ i in atTop, 0 < Real.log (N i) := by
    filter_upwards [hNgt] with i hi
    exact Real.log_pos hi
  have hpowtop : Tendsto (fun i ↦ N i ^ α⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hα)).comp hNtop
  have hpowlarge : ∀ᶠ i in atTop, 1 / A < N i ^ α⁻¹ :=
    hpowtop.eventually (eventually_gt_atTop (1 / A))
  have hTgt : ∀ᶠ i in atTop, 1 < T i := by
    filter_upwards [hpowlarge, hT] with i hi hTi
    have : 1 < A * N i ^ α⁻¹ := by
      simpa [mul_comm] using (div_lt_iff₀ hA).1 hi
    exact this.trans_le hTi.1
  have hratio : Tendsto (fun i ↦ Real.log (T i) / Real.log (N i)) atTop (nhds α⁻¹) := by
    have hlowerLimit : Tendsto
        (fun i ↦ Real.log A / Real.log (N i) + α⁻¹) atTop (nhds α⁻¹) := by
      simpa using (tendsto_const_nhds.div_atTop hlogNtop).add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ α⁻¹) atTop (nhds α⁻¹))
    have hupperLimit : Tendsto
        (fun i ↦ Real.log B / Real.log (N i) + α⁻¹) atTop (nhds α⁻¹) := by
      simpa using (tendsto_const_nhds.div_atTop hlogNtop).add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ α⁻¹) atTop (nhds α⁻¹))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowerLimit hupperLimit
    · filter_upwards [hNgt, hlogNpos, hT] with i hNi hlogNi hTi
      have hbase : 0 < N i := zero_lt_one.trans hNi
      have hlower := Real.log_le_log (mul_pos hA (Real.rpow_pos_of_pos hbase _)) hTi.1
      rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hbase _).ne',
          Real.log_rpow hbase] at hlower
      apply (le_div_iff₀ hlogNi).2
      rw [add_mul, div_mul_cancel₀ _ hlogNi.ne']
      simpa [mul_comm] using hlower
    · filter_upwards [hNgt, hlogNpos, hT] with i hNi hlogNi hTi
      have hbase : 0 < N i := zero_lt_one.trans hNi
      have hupper := Real.log_le_log (lt_of_lt_of_le
        (mul_pos hA (Real.rpow_pos_of_pos hbase _)) hTi.1) hTi.2
      rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hbase _).ne',
          Real.log_rpow hbase] at hupper
      apply (div_le_iff₀ hlogNi).2
      rw [add_mul, div_mul_cancel₀ _ hlogNi.ne']
      simpa [mul_comm] using hupper
  have hinv := hratio.inv₀ (inv_ne_zero hα.ne')
  have hinv' : Tendsto (fun i ↦ Real.logb (T i) (N i)) atTop (nhds α⁻¹⁻¹) :=
    hinv.congr' <| by
      filter_upwards [hlogNpos, hTgt] with i hlogNi hTi
      dsimp [Real.logb]
      field_simp [hlogNi.ne', (Real.log_pos hTi).ne']
  simpa using hinv'
theorem isPowerAsymptotic_of_between_const_rpow
    {N T : VariableObject ℝ} {α A B : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 < B)
    (hNtop : Tendsto N atTop atTop)
    (hT : ∀ᶠ i in atTop, A * N i ^ α⁻¹ ≤ T i ∧ T i ≤ B * N i ^ α⁻¹) :
    IsPowerAsymptotic N T α := by
  have hNpos : ∀ᶠ i in atTop, 0 < N i :=
    hNtop.eventually (eventually_gt_atTop 0)
  have hpowtop : Tendsto (fun i ↦ N i ^ α⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hα)).comp hNtop
  have hpowlarge : ∀ᶠ i in atTop, 1 / A < N i ^ α⁻¹ :=
    hpowtop.eventually (eventually_gt_atTop (1 / A))
  have hTgt : ∀ᶠ i in atTop, 1 < T i := by
    filter_upwards [hpowlarge, hT] with i hi hTi
    have : 1 < A * N i ^ α⁻¹ := by
      simpa [mul_comm] using (div_lt_iff₀ hA).1 hi
    exact this.trans_le hTi.1
  exact isPowerAsymptotic_of_logb_tendsto hTgt
    hNpos (tendsto_logb_of_between_const_rpow hα hA hB hNtop hT)
theorem isPowerAsymptotic_self (T : VariableObject ℝ) :
    IsPowerAsymptotic T T 1 :=
  ⟨VariableObject.fixed 1, IsEqUpToInfinitesimal.refl _,
    Filter.Eventually.of_forall fun i ↦ (Real.rpow_one (T i)).symm⟩
theorem IsPowerAsymptotic.mul
    {A B T : VariableObject ℝ} {α β : ℝ}
    (hA : IsPowerAsymptotic A T α) (hB : IsPowerAsymptotic B T β)
    (hT : ∀ i, 1 ≤ T i) :
    IsPowerAsymptotic (A * B) T (α + β) := by
  obtain ⟨a, ha, hAeq⟩ := hA
  obtain ⟨b, hb, hBeq⟩ := hB
  refine ⟨a + b, ?_, ?_⟩
  · have hab := ha.add hb
    convert hab using 1
    · ext i
      rfl
  · filter_upwards [hAeq, hBeq] with i hiA hiB
    simp only [Pi.mul_apply, hiA, hiB]
    simpa only [Pi.add_apply] using
      (Real.rpow_add (zero_lt_one.trans_le (hT i)) (a i) (b i)).symm
theorem IsPowerAsymptotic.div
    {A B T : VariableObject ℝ} {α β : ℝ}
    (hA : IsPowerAsymptotic A T α) (hB : IsPowerAsymptotic B T β)
    (hT : ∀ i, 1 ≤ T i) :
    IsPowerAsymptotic (A / B) T (α - β) := by
  obtain ⟨a, ha, hAeq⟩ := hA
  obtain ⟨b, hb, hBeq⟩ := hB
  refine ⟨a - b, ?_, ?_⟩
  · have hab := ha.sub hb
    convert hab using 1
    · ext i
      rfl
  · filter_upwards [hAeq, hBeq] with i hiA hiB
    simp only [Pi.div_apply, hiA, hiB]
    simpa only [Pi.sub_apply] using
      (Real.rpow_sub (zero_lt_one.trans_le (hT i)) (a i) (b i)).symm
theorem IsPowerAsymptotic.tendsto_atTop_of_pos
    {X T : VariableObject ℝ} {α : ℝ} (hX : IsPowerAsymptotic X T α)
    (hα : 0 < α) (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    Tendsto X atTop atTop := by
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).mp hTunbounded
  have hbetween := hX.eventually_between (Filter.Eventually.of_forall hT)
    (show 0 < α / 2 by linarith)
  apply tendsto_atTop_mono' atTop (hbetween.mono fun _ hi ↦ hi.1)
  exact (tendsto_rpow_atTop (show 0 < α - α / 2 by linarith)).comp hTtop
theorem isPowerAsymptotic_zero_of_tendsto_pos
    {X T : VariableObject ℝ} {c : ℝ} (hc : 0 < c) (hX : Tendsto X atTop (𝓝 c))
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    IsPowerAsymptotic X T 0 := by
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).mp hTunbounded
  have hTgt : ∀ᶠ i in atTop, 1 < T i := hTtop.eventually (eventually_gt_atTop 1)
  have hXpos : ∀ᶠ i in atTop, 0 < X i := hX.eventually (eventually_gt_nhds hc)
  apply isPowerAsymptotic_of_logb_tendsto hTgt hXpos
  have hlogX : Tendsto (fun i ↦ Real.log (X i)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hX
  have hlogTtop := Real.tendsto_log_atTop.comp hTtop
  simpa [Real.logb] using hlogX.div_atTop hlogTtop
def floorRpow (T : VariableObject ℝ) (κ : ℝ) : VariableObject ℕ :=
  fun i ↦ max 1 ⌊T i ^ κ⌋₊
theorem isPowerBounded_const (T : VariableObject ℝ) (K : ℝ) :
    IsPowerBounded (fun _ ↦ K) T 0 := by
  refine ⟨VariableObject.fixed 0, IsEqUpToInfinitesimal.refl _, ?_⟩
  simp only [VariableObject.fixed, Real.rpow_zero]
  exact Asymptotics.isBigO_const_const K one_ne_zero atTop
theorem IsPowerBounded.comp_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β : ℝ}
    (h : IsPowerBounded X T β) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsPowerBounded (X ∘ φ) (T ∘ φ) β := by
  obtain ⟨e, he, hbound⟩ := h
  refine ⟨e ∘ φ, ?_, hbound.comp_tendsto hφ⟩
  rw [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal] at he ⊢
  exact he.comp hφ
theorem IsPowerBounded.change_base {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {S T : VariableObject ℝ} {β κ : ℝ}
    (hX : IsPowerBounded X S β) (hS : IsPowerAsymptotic S T κ)
    (hT : ∀ i, 1 ≤ T i) : IsPowerBounded X T (κ * β) := by
  obtain ⟨a, ha, hXa⟩ := hX
  obtain ⟨b, hb, hSb⟩ := hS
  have hatop := isEqUpToInfinitesimal_fixed_iff_tendsto.mp ha
  have hbtop := isEqUpToInfinitesimal_fixed_iff_tendsto.mp hb
  refine ⟨b * a, isEqUpToInfinitesimal_fixed_iff_tendsto.mpr (hbtop.mul hatop), ?_⟩
  apply hXa.congr' Filter.EventuallyEq.rfl
  filter_upwards [hSb] with i hiS
  rw [hiS, ← Real.rpow_mul (zero_le_one.trans (hT i))]
  rfl
theorem IsPowerAsymptotic.isPowerBounded {N T : VariableObject ℝ} {α : ℝ}
    (h : IsPowerAsymptotic N T α) : IsPowerBounded N T α := by
  obtain ⟨e, he, heq⟩ := h
  have heq' : N =ᶠ[atTop] (fun i ↦ T i ^ e i) := heq
  exact ⟨e, he, (Asymptotics.isBigO_refl _ atTop).congr' heq'.symm Filter.EventuallyEq.rfl⟩
theorem IsPowerBounded.norm {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β : ℝ}
    (h : IsPowerBounded X T β) : IsPowerBounded (fun i ↦ ‖X i‖) T β := by
  obtain ⟨e, he, hbound⟩ := h
  exact ⟨e, he, hbound.norm_left⟩
theorem IsPowerBounded.mul {X Y T : VariableObject ℝ} {β γ : ℝ}
    (hX : IsPowerBounded X T β) (hY : IsPowerBounded Y T γ)
    (hT : ∀ i, 1 ≤ T i) : IsPowerBounded (X * Y) T (β + γ) := by
  obtain ⟨e, he, hXe⟩ := hX
  obtain ⟨f, hf, hYf⟩ := hY
  refine ⟨e + f, he.add hf, ?_⟩
  apply (hXe.mul hYf).congr' Filter.EventuallyEq.rfl
  filter_upwards [] with i
  simpa using (Real.rpow_add (zero_lt_one.trans_le (hT i)) (e i) (f i)).symm
theorem IsPowerBounded.const_mul {X T : VariableObject ℝ} {β : ℝ} (hX : IsPowerBounded X T β)
    (K : ℝ) : IsPowerBounded (fun i ↦ K * X i) T β := by
  obtain ⟨e, he, hXe⟩ := hX
  exact ⟨e, he, hXe.const_mul_left K⟩
theorem isLittleO_rpow_comp_tendsto_of_lt
    {T : VariableObject ℝ} {β γ : ℝ}
    (hT : Tendsto T atTop atTop) (hβγ : β < γ) :
    (fun i ↦ T i ^ β) =o[atTop] (fun i ↦ T i ^ γ) := by
  have hzero : ∀ᶠ i in atTop, T i ^ γ = 0 → T i ^ β = 0 := by
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with i hi
    exact fun hzero ↦ ((Real.rpow_pos_of_pos hi γ).ne' hzero).elim
  rw [Asymptotics.isLittleO_iff_tendsto' hzero]
  have hlimit := (tendsto_rpow_neg_atTop (sub_pos.mpr hβγ)).comp hT
  apply hlimit.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with i hi
  change T i ^ (-(γ - β)) = T i ^ β / T i ^ γ
  rw [← Real.rpow_sub hi]
  congr 1
  ring
theorem isPowerBounded_iff_forall_pos
    {E : Type*} [SeminormedAddCommGroup E]
    (X : VariableObject E) (T : VariableObject ℝ) (β : ℝ)
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    IsPowerBounded X T β ↔
      ∀ ε : ℝ, 0 < ε →
        Asymptotics.IsBigO atTop X (fun i ↦ T i ^ (β + ε)) := by
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      fun i ↦ zero_le_one.trans (hT i)).1 hTunbounded
  have hTgt : ∀ᶠ i in atTop, 1 < T i :=
    (tendsto_atTop.1 hTtop 2).mono fun _ hi ↦ by linarith
  constructor
  · rintro ⟨exponent, hexponent, hX⟩ ε hε
    refine hX.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    have hexponent_upper :=
      (isEqUpToInfinitesimal_iff_forall_pos
        exponent (VariableObject.fixed β)).1 hexponent ε hε
    filter_upwards [hexponent_upper] with i hi
    rw [one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hT i)) _),
      Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hT i)) _)]
    apply Real.rpow_le_rpow_of_exponent_le (hT i)
    rw [Real.norm_eq_abs] at hi
    linarith [le_abs_self (exponent i - β)]
  · intro hX
    let exponent : VariableObject ℝ := fun i ↦
      if ‖X i‖ = 0 then β else
        max β (Real.log ‖X i‖ / Real.log (T i))
    refine ⟨exponent, ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
    · apply (isEqUpToInfinitesimal_iff_forall_pos
        exponent (VariableObject.fixed β)).2
      intro δ hδ
      have hδ3 : 0 < δ / 3 := by linarith
      obtain ⟨C, hCpos, hC⟩ := (hX (δ / 3) hδ3).exists_pos
      have hC' : ∀ᶠ i in atTop,
          ‖X i‖ ≤ C * T i ^ (β + δ / 3) := hC.bound.mono fun i hi ↦ by
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)] using hi
      have hpowtop : Tendsto (fun i ↦ T i ^ (δ / 3)) atTop atTop :=
        (tendsto_rpow_atTop hδ3).comp hTtop
      have hCpower : ∀ᶠ i in atTop, C ≤ T i ^ (δ / 3) :=
        tendsto_atTop.1 hpowtop C
      filter_upwards [hTgt, hC', hCpower] with i hiT hiX hiC
      by_cases hXi : ‖X i‖ = 0
      · simp [exponent, hXi, hδ]
      · have hXpos : 0 < ‖X i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hXi)
        have hiTpos : 0 < T i := lt_trans zero_lt_one hiT
        have hXpower : ‖X i‖ ≤ T i ^ (β + 2 * δ / 3) := by
          calc
            ‖X i‖ ≤ C * T i ^ (β + δ / 3) := hiX
            _ ≤ T i ^ (δ / 3) * T i ^ (β + δ / 3) := by gcongr
            _ = T i ^ (β + 2 * δ / 3) := by
              rw [← Real.rpow_add hiTpos]
              congr 1
              ring
        have hratio :
            Real.log ‖X i‖ / Real.log (T i) ≤ β + 2 * δ / 3 := by
          apply (div_le_iff₀ (Real.log_pos hiT)).2
          exact (Real.le_rpow_iff_log_le hXpos hiTpos).1 hXpower
        rw [Real.norm_eq_abs, abs_lt]
        constructor
        · simp only [exponent, hXi, ↓reduceIte, VariableObject.fixed]
          linarith [le_max_left β
            (Real.log ‖X i‖ / Real.log (T i))]
        · simp only [exponent, hXi, ↓reduceIte, VariableObject.fixed]
          have := max_lt (show β < β + δ by linarith)
            (lt_of_le_of_lt hratio (show β + 2 * δ / 3 < β + δ by linarith))
          linarith
    · filter_upwards [hTgt] with i hiT
      rw [one_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hT i)) _)]
      by_cases hXi : ‖X i‖ = 0
      · rw [hXi]
        exact Real.rpow_nonneg (le_trans zero_le_one (hT i)) _
      · have hXpos : 0 < ‖X i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hXi)
        have hiTpos : 0 < T i := lt_trans zero_lt_one hiT
        apply (Real.le_rpow_iff_log_le hXpos hiTpos).2
        apply (div_le_iff₀ (Real.log_pos hiT)).1
        simp only [exponent, hXi, ↓reduceIte]
        exact le_max_right β (Real.log ‖X i‖ / Real.log (T i))
theorem IsPowerBounded.mono
    {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β γ : ℝ}
    (hX : IsPowerBounded X T β) (hT : ∀ᶠ i in atTop, 1 ≤ T i)
    (hβγ : β ≤ γ) :
    IsPowerBounded X T γ := by
  obtain ⟨exponent, hexponent, hX⟩ := hX
  let shiftedExponent : VariableObject ℝ :=
    fun i ↦ exponent i + (γ - β)
  refine ⟨shiftedExponent, ?_, hX.trans (Asymptotics.IsBigO.of_bound 1 ?_)⟩
  · have hshift := hexponent.add
      (IsEqUpToInfinitesimal.refl (VariableObject.fixed (γ - β)))
    convert hshift using 1
    · ext i
      dsimp [shiftedExponent]
    · ext i
      dsimp [shiftedExponent]
      ring
  filter_upwards [hT] with i hiT
  have hT0 : 0 ≤ T i := zero_le_one.trans hiT
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hT0 _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hT0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hiT (by
    dsimp [shiftedExponent]
    linarith)
theorem exponent_le_of_isPowerBounded_of_eventually_norm_ge_rpow
    {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β γ c : ℝ}
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hbound : IsPowerBounded X T β) (hc : 0 < c)
    (hlower : ∀ᶠ i in atTop, c * T i ^ γ ≤ ‖X i‖) :
    γ ≤ β := by
  by_contra hγβ
  have hβγ : β < γ := lt_of_not_ge hγβ
  let ε := (γ - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hO := (isPowerBounded_iff_forall_pos X T β hT hTunbounded).1 hbound ε hε
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      fun i ↦ zero_le_one.trans (hT i)).1 hTunbounded
  have hpowO : (fun i ↦ T i ^ γ) =O[atTop] X := by
    apply Asymptotics.IsBigO.of_bound (1 / c)
    filter_upwards [hlower] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)]
    calc
      T i ^ γ ≤ ‖X i‖ / c := (le_div_iff₀ hc).2 (by simpa [mul_comm] using hi)
      _ = 1 / c * ‖X i‖ := by ring
  have hsmall : (fun i ↦ T i ^ (β + ε)) =o[atTop] (fun i ↦ T i ^ γ) :=
    isLittleO_rpow_comp_tendsto_of_lt hTtop (by dsimp [ε]; linarith)
  have hnonzero : ∃ᶠ i in atTop, T i ^ (β + ε) ≠ 0 :=
    (Filter.Eventually.of_forall fun i ↦
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hT i)) _).ne').frequently
  exact hsmall.not_isBigO hnonzero (hpowO.trans hO)
theorem IsPowerBounded.of_forall_gt
    {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β : ℝ}
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (h : ∀ γ : ℝ, β < γ → IsPowerBounded X T γ) :
    IsPowerBounded X T β := by
  apply (isPowerBounded_iff_forall_pos X T β hT hTunbounded).2
  intro ε hε
  have hb := (isPowerBounded_iff_forall_pos X T (β + ε / 2) hT hTunbounded).1
    (h (β + ε / 2) (by linarith)) (ε / 2) (by linarith)
  simpa only [show β + ε / 2 + ε / 2 = β + ε by ring] using hb
theorem IsPowerBounded.add {X Y T : VariableObject ℝ} {β γ : ℝ}
    (hX : IsPowerBounded X T β) (hY : IsPowerBounded Y T γ)
    (hT : ∀ i, 1 ≤ T i) : IsPowerBounded (X + Y) T (max β γ) := by
  obtain ⟨e, he, hXe⟩ := hX
  obtain ⟨f, hf, hYf⟩ := hY
  let m : VariableObject ℝ := fun i ↦ max (e i) (f i)
  have hm : Expdb.IsEqUpToInfinitesimal (m) (VariableObject.fixed (max β γ)) :=
    isEqUpToInfinitesimal_fixed_iff_tendsto.mpr
      ((isEqUpToInfinitesimal_fixed_iff_tendsto.mp he).max
        (isEqUpToInfinitesimal_fixed_iff_tendsto.mp hf))
  have hupper (g : VariableObject ℝ) (hg : ∀ i, g i ≤ m i) :
      Asymptotics.IsBigO atTop (fun i ↦ T i ^ g i) (fun i ↦ T i ^ m i) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with i
    simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)]
    exact Real.rpow_le_rpow_of_exponent_le (hT i) (hg i)
  exact ⟨m, hm, (hXe.trans (hupper e fun i ↦ le_max_left _ _)).add
    (hYf.trans (hupper f fun i ↦ le_max_right _ _))⟩
theorem isPowerBounded_finset_sum {ι : Type*} (s : Finset ι) {X : ι → VariableObject ℝ}
    {T : VariableObject ℝ} {β : ℝ} (hT : ∀ i, 1 ≤ T i)
    (hX : ∀ j ∈ s, IsPowerBounded (X j) T β) :
    IsPowerBounded (fun i ↦ ∑ j ∈ s, X j i) T β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨VariableObject.fixed β, IsEqUpToInfinitesimal.refl _,
      Asymptotics.isBigO_zero _ _⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have h := (hX j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)) hT
    rw [max_self] at h
    exact h
theorem isPowerBounded_log_of_le_const_rpow {X T : VariableObject ℝ} {C p : ℝ}
    (hC : 1 ≤ C) (hp : 0 ≤ p) (hT : ∀ i, 1 ≤ T i) (hTunb : T.IsUnbounded)
    (hX1 : ∀ᶠ i in atTop, 1 ≤ X i) (hXle : ∀ᶠ i in atTop, X i ≤ C * T i ^ p) :
    IsPowerBounded (fun i ↦ Real.log (X i)) T 0 := by
  apply (isPowerBounded_iff_forall_pos _ T 0 hT hTunb).2
  intro ε hε
  apply Asymptotics.IsBigO.of_bound (Real.log C + p / ε)
  filter_upwards [hX1, hXle] with i h1 h2
  have hTpos : 0 < T i := zero_lt_one.trans_le (hT i)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hlog : Real.log (X i) ≤ Real.log C + p * Real.log (T i) := by
    calc Real.log (X i) ≤ Real.log (C * T i ^ p) :=
          Real.log_le_log (zero_lt_one.trans_le h1) h2
      _ = Real.log C + p * Real.log (T i) := by
          rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hTpos _).ne', Real.log_rpow hTpos]
  have hlogT := Real.log_le_rpow_div hTpos.le hε
  have hTε := Real.one_le_rpow (hT i) hε.le
  have hlogC := Real.log_nonneg hC
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), zero_add,
    Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _)]
  calc Real.log (X i) ≤ Real.log C + p * Real.log (T i) := hlog
    _ ≤ Real.log C * T i ^ ε + p * (T i ^ ε / ε) :=
      add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left hlogT hp)
    _ = _ := by ring
theorem IsPowerBounded.of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {Y T : VariableObject ℝ} {β : ℝ}
    (hY : IsPowerBounded Y T β) (hXY : ∀ᶠ i in atTop, ‖X i‖ ≤ Y i) :
    IsPowerBounded X T β := by
  obtain ⟨e, he, hYe⟩ := hY
  refine ⟨e, he, (Asymptotics.IsBigO.of_bound 1 ?_).trans hYe⟩
  exact hXY.mono fun i hi ↦ by simpa using hi.trans (le_abs_self (Y i))
end Expdb
end
end
end

/- ## Expdb.Basic.AutomaticUniformity -/
section
section
open Filter Topology
namespace Expdb
variable {ι α : Type*} [SeminormedAddCommGroup α]
private theorem extract_bad_seq_i
    (E : VariableObject (Set ι)) (f : VariableFunction (fun i ↦ E i) α)
    (bad : ∀ j, ∃ i ≥ j, ∃ x : E i, (j : ℝ) < ‖f i x‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ x : ∀ n, E (φ n), ∀ n, n < ‖f (φ n) (x n)‖ := by
  have step : ∀ (n prev : ℕ), ∃ i > prev, ∃ x : E i, (n : ℝ) < ‖f i x‖ :=
    fun n prev => by
      obtain ⟨i, hi, x, hx⟩ := bad (max (prev + 1) n)
      exact ⟨i, by have := le_max_left (prev+1) n; omega,
             x, lt_of_le_of_lt (by exact_mod_cast le_max_right (prev+1) n) hx⟩
  let data : ℕ → Σ i, E i :=
    fun n => n.rec ⟨(step 0 0).choose, (step 0 0).choose_spec.2.choose⟩
      fun n p => ⟨(step (n+1) p.1).choose, (step (n+1) p.1).choose_spec.2.choose⟩
  exact ⟨fun n => (data n).1,
         strictMono_nat_of_lt_succ fun n => (step (n+1) (data n).1).choose_spec.1,
         fun n => (data n).2,
         fun n => n.casesOn (step 0 0).choose_spec.2.choose_spec
                             (fun _ => (step _ _).choose_spec.2.choose_spec)⟩
open Classical in
private noncomputable def extend_subsequence
    (E : VariableObject (Set ι)) (hE : ∀ i, (E i).Nonempty)
    (φ : ℕ → ℕ) (x : ∀ n, E (φ n)) : ∀ j, E j :=
  fun j =>
    if h : ∃ n, φ n = j then
      (show E (φ h.choose) = E j by rw [h.choose_spec]) ▸ x h.choose
    else ⟨(hE j).choose, (hE j).choose_spec⟩
private theorem norm_extend_subsequence_apply
    {E : VariableObject (Set ι)} (hE : ∀ i, (E i).Nonempty)
    {f : VariableFunction (fun i ↦ E i) α} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (x : ∀ n, E (φ n)) (m : ℕ) :
    ‖f (φ m) (extend_subsequence E hE φ x (φ m))‖ = ‖f (φ m) (x m)‖ := by
  classical
  simp only [extend_subsequence]
  split_ifs with h
  · have hm : h.choose = m := hφ.injective h.choose_spec
    have hx : x h.choose ≍ x m := by rw [hm]
    apply congrArg
    apply congrArg
    apply eq_of_heq
    exact rec_heq_of_heq _ hx
  · exact absurd ⟨m, rfl⟩ h
theorem VariableFunction.isChoicewiseBounded_iff_eventually_uniform
    (E : VariableObject (Set ι)) (hE : ∀ i, (E i).Nonempty)
    (f : VariableFunction (fun i ↦ E i) α) :
    f.IsChoicewiseBounded ↔
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x : E i, ‖f i x‖ ≤ C := by
  constructor
  · intro hf
    by_contra h
    push Not at h
    have bad : ∀ j, ∃ i ≥ j, ∃ x : E i, (j : ℝ) < ‖f i x‖ := fun j => by
      rcases Filter.frequently_atTop.mp (h j) j with ⟨i, hi, x, hx⟩
      exact ⟨i, hi, x, hx⟩
    obtain ⟨φ, hφ, x, hx⟩ := extract_bad_seq_i E f bad
    let y : ∀ j, E j := extend_subsequence E hE φ x
    obtain ⟨C, hC⟩ := hf y
    rw [Filter.eventually_atTop] at hC
    obtain ⟨j₀, hj₀⟩ := hC
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt C
    obtain ⟨m, hm_ge, hm_large⟩ : ∃ m, φ m ≥ j₀ ∧ m > n₁ := by
      obtain ⟨m, hm⟩ := (hφ.tendsto_atTop).eventually (eventually_ge_atTop j₀) |>.exists
      exact ⟨max m (n₁ + 1), le_trans hm (hφ.monotone (le_max_left _ _)), by omega⟩
    have heq := norm_extend_subsequence_apply hE (f := f) hφ x m
    linarith [hj₀ (φ m) hm_ge, hx m,
      show C < (m : ℝ) from
        lt_trans hn₁ (by exact_mod_cast hm_large),
      heq ▸ hj₀ (φ m) hm_ge]
  · rintro ⟨C, hC⟩ x
    exact ⟨C, hC.mono fun i hi ↦ hi (x i)⟩
theorem VariableFunction.isChoicewiseInfinitesimal_iff_forall_pos_uniform
    (E : VariableObject (Set ι)) (hE : ∀ i, (E i).Nonempty)
    (f : VariableFunction (fun i ↦ E i) α) :
    f.IsChoicewiseInfinitesimal ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ x : E i, ‖f i x‖ < ε := by
  constructor
  · intro hf ε hε
    classical
    let x₀ : ∀ i, E i := fun i ↦ ⟨(hE i).choose, (hE i).choose_spec⟩
    let x : ∀ i, E i := fun i ↦
      if h : ∃ y : E i, ε ≤ ‖f i y‖ then h.choose else x₀ i
    have hx (i : ℕ) (h : ∃ y : E i, ε ≤ ‖f i y‖) :
        ε ≤ ‖f i (x i)‖ := by
      simp only [x, dif_pos h]
      exact h.choose_spec
    have hsmall :=
      (VariableObject.isInfinitesimal_iff_forall_pos
        (fun i ↦ f i (x i))).1 (hf x) ε hε
    by_contra h
    have hfrequent :
        ∃ᶠ i in atTop, ε ≤ ‖f i (x i)‖ := (not_eventually.mp h).mono fun i hi ↦ by
      apply hx i
      simpa only [not_forall, not_lt] using hi
    obtain ⟨i, hilarge, hismall⟩ := (hfrequent.and_eventually hsmall).exists
    exact (not_lt_of_ge hilarge) hismall
  · intro h x
    apply (VariableObject.isInfinitesimal_iff_forall_pos
      (fun i ↦ f i (x i))).2
    intro ε hε
    filter_upwards [h ε hε] with i hi
    exact hi (x i)
end Expdb
end
end

/- ## Expdb.Mathlib.IteratedDeriv -/
section
section
namespace Expdb
open scoped ContDiff
theorem iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (n m : ℕ) :
    iteratedDeriv n (iteratedDeriv m f) = iteratedDeriv (n + m) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]
theorem norm_iteratedDeriv_mul_sub_le {f g h : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x)
    {A : ℕ → ℝ} {ε : ℝ}
    (hA : ∀ m ≤ n, ‖iteratedDeriv m f x‖ ≤ A m)
    (hε : ∀ m ≤ n, ‖iteratedDeriv m g x - iteratedDeriv m h x‖ ≤ ε) :
    ‖iteratedDeriv n (fun y ↦ f y * g y) x -
        iteratedDeriv n (fun y ↦ f y * h y) x‖ ≤
      (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * A m) * ε := by
  rw [iteratedDeriv_fun_mul hf hg, iteratedDeriv_fun_mul hf hh,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
  have hA0 : 0 ≤ A m := (norm_nonneg _).trans (hA m hmn)
  rw [← mul_sub, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA m hmn) (Nat.cast_nonneg _))
    (hε (n - m) (Nat.sub_le _ _)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hA0)
theorem iteratedDerivWithin_eq_of_restriction
    {f g : ℝ → ℝ} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hg : ContDiffOn ℝ ∞ g t) (heq : Set.EqOn g f s) {x : ℝ} (hx : x ∈ s) (k : ℕ) :
    iteratedDerivWithin k g t x = iteratedDerivWithin k f s x := by
  have hsub := iteratedFDerivWithin_subset hst hs ht
    (hg.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) : ContDiffOn ℝ k g t) hx
  have hderiv : iteratedDerivWithin k g s x = iteratedDerivWithin k g t x := by
    simp only [iteratedDerivWithin, hsub]
  rw [← hderiv]
  exact iteratedDerivWithin_congr heq hx
theorem exists_bound_iteratedDeriv_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedDeriv k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)) (hc.iteratedFDeriv (𝕜 := ℝ) k)
  refine ⟨C, fun x ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x
end Expdb
end
end

/- ## Expdb.ExponentialSums.PhaseFunctions -/
section
section
open Filter Topology
open scoped ContDiff
noncomputable section
namespace Expdb
def phaseInterval : Set ℝ := Set.Icc 1 2
def IsPhaseFunction (F : VariableFunction (VariableObject.fixed ℝ) ℝ) : Prop :=
  ∀ i : ℕ, ContDiffOn ℝ ∞ (F i) phaseInterval
def modelPhase (σ : ℝ) : ℝ → ℝ := fun u ↦ u ^ (-σ)
def modelPhaseErrorAt (F : ℝ → ℝ) (σ : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  iteratedDerivWithin (p + 1) F phaseInterval u -
    iteratedDerivWithin p (modelPhase σ) phaseInterval u
def modelPhaseError
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ) (σ : ℝ) (p : ℕ) :
    VariableFunction (VariableObject.fixed phaseInterval) ℝ :=
  fun i u ↦ modelPhaseErrorAt (F i) σ p u
@[simp] theorem modelPhaseError_apply
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ) (σ : ℝ) (p i : ℕ)
    (u : phaseInterval) :
    modelPhaseError F σ p i u = modelPhaseErrorAt (F i) σ p u :=
  rfl
theorem uniqueDiffOn_phaseInterval : UniqueDiffOn ℝ phaseInterval :=
  uniqueDiffOn_Icc (by norm_num [phaseInterval])
def IsApproximateModelPhaseFunction
    (F : ℝ → ℝ) (σ : ℝ) (P : ℕ) (δ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ F phaseInterval ∧
    ∀ p : ℕ, p ≤ P → ∀ u : phaseInterval,
      ‖modelPhaseErrorAt F σ p u‖ ≤ δ
def HasPhaseDerivBound (F : ℝ → ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ u ∈ phaseInterval,
    ‖iteratedDerivWithin k F phaseInterval u‖ ≤ K
def HasPhaseFirstDerivLowerBound (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ u ∈ phaseInterval, c ≤ iteratedDerivWithin 1 F phaseInterval u
theorem HasPhaseDerivBound.of_le {F : ℝ → ℝ} {m n : ℕ} {K : ℝ}
    (hF : HasPhaseDerivBound F n K) (hmn : m ≤ n) :
    HasPhaseDerivBound F m K :=
  fun k hk hkm u hu ↦ hF k hk (hkm.trans hmn) u hu
structure IsModelPhaseFunctionWith
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ) (σ : ℝ) : Prop where
  isPhaseFunction : IsPhaseFunction F
  error_isChoicewiseInfinitesimal :
    ∀ p : ℕ, (modelPhaseError F σ p).IsChoicewiseInfinitesimal
def IsModelPhaseFunction (F : VariableFunction (VariableObject.fixed ℝ) ℝ) : Prop :=
  IsPhaseFunction F ∧
    ∃ σ : ℝ, 0 < σ ∧
      ∀ p : ℕ, (modelPhaseError F σ p).IsChoicewiseInfinitesimal
theorem IsModelPhaseFunctionWith.isModelPhaseFunction
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) (hσ : 0 < σ) :
    IsModelPhaseFunction F :=
  ⟨hF.isPhaseFunction, σ, hσ, hF.error_isChoicewiseInfinitesimal⟩
theorem IsModelPhaseFunction.exists_with
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ}
    (hF : IsModelPhaseFunction F) :
    ∃ σ : ℝ, 0 < σ ∧ IsModelPhaseFunctionWith F σ := by
  rcases hF with ⟨hphase, σ, hσ, herror⟩
  exact ⟨σ, hσ, ⟨hphase, herror⟩⟩
theorem IsModelPhaseFunctionWith.comp_tendsto
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsModelPhaseFunctionWith (fun i ↦ F (φ i)) σ := by
  refine ⟨fun i ↦ hF.isPhaseFunction (φ i), ?_⟩
  intro p u
  apply (VariableObject.isInfinitesimal_iff_forall_pos _).2
  intro ε hε
  have hsmall :=
    (VariableFunction.isChoicewiseInfinitesimal_iff_forall_pos_uniform
      (VariableObject.fixed phaseInterval)
      (fun _ ↦ ⟨1, by simp [phaseInterval]⟩)
      (modelPhaseError F σ p)).1 (hF.error_isChoicewiseInfinitesimal p) ε hε
  exact (hφ.eventually hsmall).mono fun i hi ↦ hi (u i)
theorem IsModelPhaseFunctionWith.eventually_isApproximate
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, IsApproximateModelPhaseFunction (F i) σ P δ := by
  have hp : ∀ p ∈ Finset.range (P + 1), ∀ᶠ i in atTop,
      ∀ u : phaseInterval, ‖modelPhaseError F σ p i u‖ < δ :=
    fun p _ ↦
      (VariableFunction.isChoicewiseInfinitesimal_iff_forall_pos_uniform
        (VariableObject.fixed phaseInterval)
        (fun _ ↦ ⟨1, by simp [phaseInterval]⟩)
        (modelPhaseError F σ p)).1
        (hF.error_isChoicewiseInfinitesimal p) δ hδ
  have hall :
      ∀ᶠ i in atTop, ∀ p ∈ Finset.range (P + 1),
        ∀ u : phaseInterval, ‖modelPhaseError F σ p i u‖ < δ :=
    (Finset.range (P + 1)).eventually_all.mpr hp
  filter_upwards [hall] with i hi
  refine ⟨hF.isPhaseFunction i, ?_⟩
  intro p hp' u
  exact (hi p (Finset.mem_range.mpr (by omega)) u).le
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.LogPhase -/
section
section
open Filter Topology
open scoped ContDiff FourierTransform
noncomputable section
namespace Expdb
def logPhase : VariableFunction (VariableObject.fixed ℝ) ℝ :=
  fun _ ↦ Real.log
theorem iteratedDerivWithin_log_eq_rpow_neg_one
    (p : ℕ) (u : phaseInterval) :
    iteratedDerivWithin (p + 1) Real.log phaseInterval u =
      iteratedDerivWithin p (modelPhase 1) phaseInterval u := by
  have hu_pos : 0 < (u : ℝ) := lt_of_lt_of_le zero_lt_one u.property.1
  rw [show modelPhase 1 = fun v : ℝ ↦ v ^ (-(1 : ℝ)) from rfl]
  have hunique : UniqueDiffOn ℝ phaseInterval :=
    uniqueDiffOn_Icc (by norm_num [phaseInterval])
  rw [iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiffAt_log.2 hu_pos.ne') u.property,
    iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiffAt_rpow_const_of_ne hu_pos.ne') u.property,
    iteratedDeriv_succ', Real.deriv_log']
  congr 1
  funext v
  exact (Real.rpow_neg_one v).symm
theorem isModelPhaseFunction_log : IsModelPhaseFunction logPhase := by
  refine ⟨?_, 1, zero_lt_one, ?_⟩
  · intro i
    change ContDiffOn ℝ ∞ Real.log phaseInterval
    exact Real.contDiffOn_log.mono fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
  · intro p u
    rw [VariableObject.IsInfinitesimal]
    simp only [modelPhaseError_apply, modelPhaseErrorAt, logPhase,
      iteratedDerivWithin_log_eq_rpow_neg_one, sub_self, norm_zero]
    exact tendsto_const_nhds
theorem log_div_separated
    {N : ℝ} {a b : ℕ} (hN : 0 < N) (ha : N ≤ a) (hb : (b : ℝ) ≤ 2 * N) :
    IsSeparatedFamily (1 / (2 * N))
      (fun n : ↥(Finset.Icc a b) ↦ Real.log ((n : ℝ) / N)) := by
  have hordered (m n : ↥(Finset.Icc a b)) (hmn : (m : ℕ) < n) :
      1 / (2 * N) ≤ Real.log ((n : ℝ) / N) - Real.log ((m : ℝ) / N) := by
    have hm_mem := Finset.mem_Icc.mp m.property
    have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le hN (ha.trans (by exact_mod_cast hm_mem.1))
    have hnpos : 0 < (n : ℝ) := lt_trans hmpos (by exact_mod_cast hmn)
    have hlog : 1 - (m : ℝ) / n ≤ Real.log ((n : ℝ) / m) := by
      simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hnpos hmpos)
    have hdiff : 1 / (2 * N) ≤ 1 - (m : ℝ) / n := by
      have hgapNat : (m : ℕ) + 1 ≤ (n : ℕ) := Nat.add_one_le_iff.mpr hmn
      have hgapCast : ((m : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hgapNat
      have hgap : (1 : ℝ) ≤ (n : ℝ) - m := by linarith
      have hn_mem := Finset.mem_Icc.mp n.property
      have hnle : (n : ℝ) ≤ 2 * N := le_trans (by exact_mod_cast hn_mem.2) hb
      rw [one_sub_div hnpos.ne']
      calc
        1 / (2 * N) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hnpos hnle
        _ ≤ ((n : ℝ) - m) / n := (div_le_div_iff_of_pos_right hnpos).2 hgap
    calc
      1 / (2 * N) ≤ Real.log ((n : ℝ) / m) := hdiff.trans hlog
      _ = Real.log ((n : ℝ) / N) - Real.log ((m : ℝ) / N) := by
        rw [Real.log_div (ne_of_gt hnpos) hN.ne', Real.log_div (ne_of_gt hmpos) hN.ne',
          Real.log_div (ne_of_gt hnpos) (ne_of_gt hmpos)]
        ring
  intro m n hmn
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hmn) with hmn' | hnm'
  · have hbound := hordered m n hmn'
    have hsign : Real.log ((m : ℝ) / N) - Real.log ((n : ℝ) / N) ≤ 0 := by
      have : 0 < 1 / (2 * N) := by positivity
      linarith
    rw [abs_of_nonpos hsign, neg_sub]
    exact hbound
  · have hbound := hordered n m hnm'
    have hsign : 0 ≤ Real.log ((m : ℝ) / N) - Real.log ((n : ℝ) / N) := by
      have : 0 < 1 / (2 * N) := by positivity
      linarith
    rw [abs_of_nonneg hsign]
    exact hbound
def logPhaseMainTerm (N T : ℝ) : ℂ :=
  (N : ℂ) * (2 * 𝐞 (T * Real.log 2) - 1) /
    (1 + (2 * Real.pi : ℂ) * Complex.I * T)
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.FixedExponentialSum -/
section
section
open scoped ContDiff FourierTransform
noncomputable section
namespace Expdb
abbrev IsDyadicSubinterval (N : ℝ) (a b : ℕ) : Prop :=
  N ≤ (a : ℝ) ∧ (b : ℝ) ≤ 2 * N
def oscillatory (F : ℝ → ℝ) (T N : ℝ) (x : ℝ) : ℂ :=
  𝐞 (T * F (x / N))
@[simp] theorem norm_oscillatory (F : ℝ → ℝ) (T N x : ℝ) :
    ‖oscillatory F T N x‖ = 1 := by
  exact Circle.norm_coe _
def exponentialSumAt (F : ℝ → ℝ) (T N : ℝ) (a b : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc a b, oscillatory F T N n
theorem norm_exponentialSumAt_le_card (F : ℝ → ℝ) (T N : ℝ) (a b : ℕ) :
    ‖exponentialSumAt F T N a b‖ ≤ ((Finset.Icc a b).card : ℝ) := by
  simpa [exponentialSumAt] using norm_sum_le (Finset.Icc a b) fun n ↦ oscillatory F T N n
@[simp] theorem exponentialSumAt_self (F : ℝ → ℝ) (T N : ℝ) (a : ℕ) :
    exponentialSumAt F T N a a = oscillatory F T N a := by
  simp [exponentialSumAt]
structure HasSmallEulerMaclaurinRemainder (s : ℕ) (T N K : ℝ) : Prop where
  ratio_le_one : K * T / N ≤ 1
  remainder_le_one : N * (K * T / N) ^ (s + 1) ≤ 1
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ExponentSumGrowth -/
section
section
open Filter Topology
open scoped FourierTransform NNReal
noncomputable section
namespace Expdb
def exponentialSum
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (T N : VariableObject ℝ) (a b : VariableObject ℕ) :
    VariableObject ℂ :=
  fun i ↦ exponentialSumAt (F i) (T i) (N i) (a i) (b i)
@[simp] theorem exponentialSum_apply
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (T N : VariableObject ℝ) (a b : VariableObject ℕ) (i : ℕ) :
    exponentialSum F T N a b i = exponentialSumAt (F i) (T i) (N i) (a i) (b i) :=
  rfl
def IsExponentSumBound (α : ℝ≥0) (β : ℝ) : Prop :=
  ∀ (N T : VariableObject ℝ)
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (a b : VariableObject ℕ),
    (∀ i, 1 ≤ N i) →
    (∀ i, 1 ≤ T i) →
    T.IsUnbounded →
    IsPowerAsymptotic N T (α : ℝ) →
    IsModelPhaseFunction F →
    (∀ i, IsDyadicSubinterval (N i) (a i) (b i)) →
    IsPowerBounded (exponentialSum F T N a b) T β
theorem IsExponentSumBound.isPowerBounded_of_eventually_setup
    {α : ℝ≥0} {β σ : ℝ} (hβ : IsExponentSumBound α β) (hσ : 0 < σ)
    {N T : VariableObject ℝ} {F : VariableFunction (VariableObject.fixed ℝ) ℝ}
    {a b : VariableObject ℕ} (hTtop : Tendsto T atTop atTop)
    (hNT : IsPowerAsymptotic N T α) (hF : IsModelPhaseFunctionWith F σ)
    (hsetup : ∀ᶠ i in atTop, 1 ≤ N i ∧ 1 ≤ T i ∧
      IsDyadicSubinterval (N i) (a i) (b i)) :
    IsPowerBounded (exponentialSum F T N a b) T β := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsetup
  let φ : ℕ → ℕ := fun i ↦ i + i₀
  have hφ : Tendsto φ atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    dsimp [φ]
    omega
  have hT : ∀ i, 1 ≤ T (φ i) := fun i ↦ (hi₀ _ (by dsimp [φ]; omega)).2.1
  have hTunbounded : VariableObject.IsUnbounded (T ∘ φ) :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).2 (hTtop.comp hφ)
  have htail := hβ (N ∘ φ) (T ∘ φ) (fun i ↦ F (φ i)) (a ∘ φ) (b ∘ φ)
    (fun i ↦ (hi₀ _ (by dsimp [φ]; omega)).1) hT hTunbounded
    (hNT.comp_tendsto hφ) ((hF.comp_tendsto hφ).isModelPhaseFunction hσ)
    (fun i ↦ (hi₀ _ (by dsimp [φ]; omega)).2.2)
  let ψ : ℕ → ℕ := fun i ↦ i - i₀
  have hψ : Tendsto ψ atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k + i₀)] with i hi
    dsimp [ψ]
    omega
  obtain ⟨e, he, hbound⟩ := htail.comp_tendsto hψ
  refine ⟨e, he, hbound.congr' ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop i₀] with i hi
    have hidx : φ (ψ i) = i := Nat.sub_add_cancel hi
    change exponentialSumAt (F (φ (ψ i))) (T (φ (ψ i))) (N (φ (ψ i)))
      (a (φ (ψ i))) (b (φ (ψ i))) = exponentialSumAt (F i) (T i) (N i) (a i) (b i)
    rw [hidx]
  · filter_upwards [eventually_ge_atTop i₀] with i hi
    have hidx : φ (ψ i) = i := Nat.sub_add_cancel hi
    change T (φ (ψ i)) ^ e i = T i ^ e i
    rw [hidx]
def IsFullIntervalExponentSumBound (α : ℝ≥0) (β : ℝ) : Prop :=
  ∀ (N T : VariableObject ℝ)
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ),
    (∀ i, 1 ≤ N i) →
    (∀ i, 1 ≤ T i) →
    T.IsUnbounded →
    IsPowerAsymptotic N T (α : ℝ) →
    IsModelPhaseFunction F →
    IsPowerBounded
      (exponentialSum F T N (fun i ↦ ⌈N i⌉₊) (fun i ↦ ⌊2 * N i⌋₊)) T β
theorem IsExponentSumBound.fullInterval {α : ℝ≥0} {β : ℝ}
    (h : IsExponentSumBound α β) : IsFullIntervalExponentSumBound α β := by
  intro N T F hN hT hTunbounded hNT hF
  apply h N T F _ _ hN hT hTunbounded hNT hF
  intro i
  exact ⟨Nat.le_ceil _, Nat.floor_le (by linarith [hN i])⟩
def exponentSumBounds (α : ℝ≥0) : Set ℝ :=
  {β : ℝ | IsExponentSumBound α β}
@[simp] theorem mem_exponentSumBounds {α : ℝ≥0} {β : ℝ} :
    β ∈ exponentSumBounds α ↔ IsExponentSumBound α β :=
  Iff.rfl
def exponentSumGrowthExponent (α : ℝ≥0) : ℝ :=
  sInf (exponentSumBounds α)
theorem IsExponentSumBound.mono {α : ℝ≥0} {β γ : ℝ}
    (hβ : IsExponentSumBound α β) (hβγ : β ≤ γ) :
    IsExponentSumBound α γ := by
  intro N T F a b hN hT hTunbounded hNT hF hab
  exact (hβ N T F a b hN hT hTunbounded hNT hF hab).mono
    (Filter.Eventually.of_forall hT) hβγ
theorem isExponentSumBound_of_forall_gt {α : ℝ≥0} {β : ℝ}
    (h : ∀ γ : ℝ, β < γ → IsExponentSumBound α γ) : IsExponentSumBound α β := by
  intro N T F a b hN hT hTunbounded hNT hF hab
  exact IsPowerBounded.of_forall_gt hT hTunbounded
    (fun γ hγ ↦ h γ hγ N T F a b hN hT hTunbounded hNT hF hab)
private theorem norm_exponentialSum_le_three_mul
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (T N : VariableObject ℝ) (a b : VariableObject ℕ)
    (hN : ∀ i, 1 ≤ N i)
    (hab : ∀ i, IsDyadicSubinterval (N i) (a i) (b i))
    (i : ℕ) :
    ‖exponentialSum F T N a b i‖ ≤ 3 * N i := by
  calc
    ‖exponentialSum F T N a b i‖ ≤ ((Finset.Icc (a i) (b i)).card : ℝ) :=
      norm_exponentialSumAt_le_card _ _ _ _ _
    _ ≤ (b i : ℝ) + 1 := by
      rw [Nat.card_Icc]
      exact_mod_cast Nat.sub_le _ _
    _ ≤ 3 * N i := by linarith [hab i |>.2, hN i]
theorem isExponentSumBound_self (α : ℝ≥0) :
    IsExponentSumBound α (α : ℝ) := by
  intro N T F a b hN hT _ hNT _ hab
  obtain ⟨exponent, hexponent, hNpower⟩ := hNT
  refine ⟨exponent, hexponent, Asymptotics.IsBigO.of_bound 3 ?_⟩
  filter_upwards [hNpower] with i hi
  calc
    ‖exponentialSum F T N a b i‖ ≤ 3 * N i :=
      norm_exponentialSum_le_three_mul F T N a b hN hab i
    _ = 3 * T i ^ exponent i := by rw [hi]
    _ = 3 * ‖T i ^ exponent i‖ := by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hT i)) _)]
private theorem exponentSumBounds_nonempty (α : ℝ≥0) :
    (exponentSumBounds α).Nonempty :=
  ⟨α, isExponentSumBound_self α⟩
theorem IsExponentSumBound.nonneg
    {α : ℝ≥0} {β : ℝ} (hβ : IsExponentSumBound α β) :
    0 ≤ β := by
  let T : VariableObject ℝ := fun i ↦ (i : ℝ) + 2
  let N : VariableObject ℝ := fun i ↦ T i ^ (α : ℝ)
  let a : VariableObject ℕ := fun i ↦ ⌈N i⌉₊
  have hT : ∀ i, 1 ≤ T i := by
    intro i
    dsimp [T]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hTunbounded : T.IsUnbounded := by
    apply (VariableObject.isUnbounded_iff_tendsto_atTop
      fun i ↦ zero_le_one.trans (hT i)).2
    exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hN : ∀ i, 1 ≤ N i := fun i ↦ Real.one_le_rpow (hT i) α.property
  have hNT : IsPowerAsymptotic N T (α : ℝ) := by
    refine ⟨VariableObject.fixed (α : ℝ), IsEqUpToInfinitesimal.refl _, ?_⟩
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have ha : ∀ i, N i ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 2 * N i := by
    intro i
    have hN0 : 0 ≤ N i := zero_le_one.trans (hN i)
    refine ⟨Nat.le_ceil _, ?_⟩
    exact (Nat.ceil_lt_add_one hN0).le.trans (by linarith [hN i])
  have hbound :=
    hβ N T logPhase a a hN hT hTunbounded hNT
      isModelPhaseFunction_log ha
  apply exponent_le_of_isPowerBounded_of_eventually_norm_ge_rpow
    hT hTunbounded hbound zero_lt_one
  exact Filter.Eventually.of_forall fun i ↦ by simp
private theorem exponentSumBounds_bddBelow {α : ℝ≥0} :
    BddBelow (exponentSumBounds α) :=
  ⟨0, fun _ hβ ↦ hβ.nonneg⟩
theorem isExponentSumBound_exponentSumGrowthExponent (α : ℝ≥0) :
    IsExponentSumBound α (exponentSumGrowthExponent α) := by
  apply isExponentSumBound_of_forall_gt
  intro γ hγ
  obtain ⟨β, hβ, hβγ⟩ := exists_lt_of_csInf_lt (exponentSumBounds_nonempty α) hγ
  exact IsExponentSumBound.mono hβ hβγ.le
theorem exponentSumGrowthExponent_le_iff {α : ℝ≥0} {β : ℝ} :
    exponentSumGrowthExponent α ≤ β ↔ IsExponentSumBound α β := by
  constructor
  · exact fun h ↦ (isExponentSumBound_exponentSumGrowthExponent α).mono h
  · intro hβ
    exact csInf_le exponentSumBounds_bddBelow hβ
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ExponentSumGrowthNonAsymptotic -/
section
section
open Filter Topology
open scoped ContDiff FourierTransform NNReal
noncomputable section
namespace Expdb
def IsExponentSumBoundNonAsymptotic (α : ℝ≥0) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ σ : ℝ, 0 < σ →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ P : ℕ, 1 ≤ P ∧
          ∃ C : ℝ, 1 ≤ C ∧
            ∀ (T N : ℝ) (F : ℝ → ℝ) (a b : ℕ),
              C ≤ T →
              T ^ ((α : ℝ) - δ) ≤ N → N ≤ T ^ ((α : ℝ) + δ) →
              IsApproximateModelPhaseFunction F σ P δ →
              IsDyadicSubinterval N a b →
              ‖exponentialSumAt F T N a b‖ ≤ C * T ^ (β + ε)
end Expdb
end
end
end

/- ## Expdb.Mathlib.EulerMaclaurin

Adapted from `Interval/EulerMaclaurin/Bernoulli.lean` and
`Interval/EulerMaclaurin/EulerMaclaurin.lean` in
[`girving/interval`](https://github.com/girving/interval) at commit
`f4a3231fd735cdf6d5265864d9a9207744a7aca2`, licensed under Apache-2.0.
-/
section
namespace Expdb.EulerMaclaurin
open Filter Set
open MeasureTheory (volume)
open scoped Real Topology
open intervalIntegral
noncomputable section
section
variable {s : ℕ} {a : ℤ}
private def presaw (s : ℕ) (a : ℤ) (x : ℝ) : ℝ :=
  (s.factorial : ℝ)⁻¹ • bernoulliFun s (x - a)
@[simp] private theorem presaw_zero {x : ℝ} : presaw 0 a x = 1 := by
  simp only [presaw, Nat.factorial_zero, Nat.cast_one, inv_one, bernoulliFun_zero, smul_eq_mul,
    mul_one]
def saw (s : ℕ) (x : ℝ) : ℝ :=
  (s.factorial : ℝ)⁻¹ * periodizedBernoulli s (x : AddCircle (1 : ℝ))
private theorem saw_eq_bernoulliFun_fract (s : ℕ) (x : ℝ) :
    saw s x = (s.factorial : ℝ)⁻¹ * bernoulliFun s (Int.fract x) := by
  rw [saw, ← AddCircle.coe_fract x, periodizedBernoulli, AddCircle.liftIco_coe_apply]
  constructor
  · exact Int.fract_nonneg x
  · simpa using Int.fract_lt_one x
private theorem saw_eqOn {a : ℤ} : EqOn (saw s) (presaw s a) (Ico a (a + 1)) := by
  intro x m
  simp only [mem_Ico, ← Int.floor_eq_iff] at m
  simp only [saw_eq_bernoulliFun_fract, presaw, smul_eq_mul, Int.fract, m]
@[simp] private theorem presaw_coe_same {a : ℤ} : presaw s a a = saw s 0 := by
  rw [← saw_eqOn (a := a)]
  all_goals simp [saw_eq_bernoulliFun_fract]
@[simp] private theorem presaw_coe_succ {a : ℤ} :
    presaw (s + 2) a (a + 1) = saw (s + 2) 0 := by
  simp [presaw, bernoulliFun_endpoints_eq_of_ne_one, saw_eq_bernoulliFun_fract]
@[simp] private theorem presaw_one_coe_succ {a : ℤ} : presaw 1 a (a + 1) = 1 / 2 := by
  simp only [presaw, Nat.factorial_one, Nat.cast_one, inv_one, add_sub_cancel_left,
    bernoulliFun_one, one_div, smul_eq_mul, one_mul]
  norm_num
private theorem saw_one {x : ℝ} : saw 1 x = Int.fract x - 1 / 2 := by
  simp only [saw_eq_bernoulliFun_fract, Nat.factorial_one, Nat.cast_one, inv_one,
    bernoulliFun_one, one_div, one_mul]
@[simp] private theorem saw_one_zero : saw 1 0 = -2⁻¹ := by
  simp only [saw_one, Int.fract_zero, one_div, zero_sub]
def sawBound (s : ℕ) : ℝ :=
  (s.factorial : ℝ)⁻¹ * ∑ i ∈ Finset.range (s + 1),
    |(_root_.bernoulli (s - i) : ℝ) * (s.choose i : ℝ)|
@[simp] lemma sawBound_nonneg {s : ℕ} : 0 ≤ sawBound s := by
  simp only [sawBound]
  positivity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {t : Set ℝ} {b c : ℤ} {n : ℕ}
private def trapezoid_sum (f : ℝ → E) (a : ℤ) : ℕ → E
  | 0 => 0
  | n + 1 => trapezoid_sum f a n + (2⁻¹ : ℝ) • (f (a + n) + f (a + n + 1))
@[simp] private theorem trapezoid_sum_zero : trapezoid_sum f a 0 = 0 := rfl
private theorem map_Icc_natCast_int (a b : ℕ) :
    (Finset.Icc a b).map
      ⟨(fun n : ℕ ↦ (n : ℤ)), fun _ _ h ↦ Int.ofNat_inj.mp h⟩ =
      Finset.Icc (a : ℤ) (b : ℤ) := by
  ext z
  simp only [Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨n, hn, rfl⟩
    change (a : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (b : ℤ)
    exact_mod_cast hn
  · intro hz
    have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg a) hz.1
    have hzt : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    refine ⟨z.toNat, ?_, hzt⟩
    constructor
    · exact_mod_cast (show (a : ℤ) ≤ (z.toNat : ℤ) by simpa [hzt] using hz.1)
    · exact_mod_cast (show (z.toNat : ℤ) ≤ (b : ℤ) by simpa [hzt] using hz.2)
omit [NormedSpace ℝ E] in
private theorem sum_Icc_int_eq_sum_Icc_nat
    (f : ℝ → E) (a b : ℕ) :
    ∑ z ∈ Finset.Icc (a : ℤ) (b : ℤ), f z =
      ∑ n ∈ Finset.Icc a b, f n := by
  rw [← map_Icc_natCast_int]
  exact (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun n _ => congrArg f (Int.cast_natCast n))
end
end
end Expdb.EulerMaclaurin
end

/- ## Expdb.ExponentialSums.OscillatoryBounds -/
section
section
open Filter Topology
open scoped ContDiff FourierTransform
noncomputable section
namespace Expdb
theorem contDiff_fourierChar : ContDiff ℝ ∞ (𝐞 · : ℝ → ℂ) := by
  rw [show (𝐞 · : ℝ → ℂ) = fun x : ℝ ↦
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by
    funext x
    exact Real.fourierChar_apply x]
  have hreal : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * Real.pi * x) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const).cexp
theorem iteratedDeriv_fourierChar (n : ℕ) (x : ℝ) :
    iteratedDeriv n (𝐞 · : ℝ → ℂ) x =
      ((2 * Real.pi : ℂ) * Complex.I) ^ n * 𝐞 x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (𝐞 · : ℝ → ℂ) =
          fun y ↦ ((2 * Real.pi : ℂ) * Complex.I) * 𝐞 y := by
        funext y
        exact Real.deriv_fourierChar y
      rw [hderiv, iteratedDeriv_const_mul _
        (contDiff_fourierChar.contDiffAt.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)), ih]
      ring
@[simp] theorem norm_iteratedDeriv_fourierChar (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (𝐞 · : ℝ → ℂ) x‖ = (2 * Real.pi) ^ n := by
  rw [iteratedDeriv_fourierChar, norm_mul, norm_pow]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, Circle.norm_coe]
private def oscillatoryErrorConstant (s : ℕ) : ℝ :=
  1 +
    (∑ m ∈ Finset.range s, |EulerMaclaurin.saw (m + 2) 0| *
      (2 * (((m + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (m + 1)))) +
    EulerMaclaurin.sawBound (s + 1) *
      (((s + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (s + 1))
private def oscillatorySumConstant (s : ℕ) (K c : ℝ) : ℝ :=
  oscillatoryErrorConstant s + (2 / c + K / c ^ 2)
end Expdb
end
end
end

/- ## Expdb.Fourier.Bump -/
section
section
open MeasureTheory Real Complex Filter Topology BigOperators
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Expdb.L2Bump
def rawBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
def rawL2 : ℝ := ∫ x : ℝ, (rawBump x) ^ 2
private theorem rawL2_pos : 0 < rawL2 := by
  have hraw : Continuous (rawBump : ℝ → ℝ) :=
    (rawBump.contDiff (n := ⊤)).continuous
  have hsq : Continuous (fun x : ℝ => (rawBump x) ^ 2) := by
    convert (continuous_pow 2).comp hraw using 1
    ext x
    rfl
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0)
  · exact hsq
  · apply hsq.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact rawBump.hasCompactSupport.isCompact
    intro x hx
    apply subset_tsupport rawBump
    simp only [Function.mem_support] at hx ⊢
    intro hzero
    apply hx
    simp [hzero]
  · intro x
    positivity
  · have hzero : (rawBump : ℝ → ℝ) 0 = 1 := by
      apply rawBump.one_of_mem_closedBall
      simp [rawBump, Metric.mem_closedBall]
    simp [hzero]
def bump (x : ℝ) : ℝ := rawBump x / Real.sqrt rawL2
lemma bump_smooth : ContDiff ℝ ∞ bump := by
  change ContDiff ℝ ∞ (fun x => rawBump x / Real.sqrt rawL2)
  exact (rawBump.contDiff (n := ⊤)).div_const (Real.sqrt rawL2)
lemma bump_hasCompactSupport : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact rawBump.hasCompactSupport.isCompact
  intro x hx
  apply subset_tsupport rawBump
  simp only [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  simp [bump, hzero]
lemma bump_supp (x : ℝ) (hx : bump x ≠ 0) : |x| ≤ 1 / 4 := by
  have hraw : (rawBump : ℝ → ℝ) x ≠ 0 := by
    intro hzero
    apply hx
    simp [bump, hzero]
  have hmem : x ∈ Metric.ball (0 : ℝ) rawBump.rOut := by
    rw [← rawBump.support_eq]
    exact hraw
  have : |x| < 1 / 4 := by
    simpa [rawBump, Metric.mem_ball, Real.dist_eq] using hmem
  exact this.le
lemma bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  div_nonneg (rawBump.nonneg' x) (Real.sqrt_nonneg rawL2)
lemma bump_l2norm : ∫ x : ℝ, (bump x) ^ 2 = 1 := by
  rw [show (fun x : ℝ => (bump x) ^ 2) = fun x => (rawBump x) ^ 2 / rawL2 by
        funext x
        simp only [bump, div_pow]
        rw [Real.sq_sqrt rawL2_pos.le]]
  rw [integral_div]
  exact div_self (ne_of_gt rawL2_pos)
def bumpFourier (u : ℝ) : ℂ :=
  ∫ x : ℝ, (bump x : ℂ) * 𝐞 (-(x * u))
lemma bump_integrable : Integrable bump :=
  bump_smooth.continuous.integrable_of_hasCompactSupport bump_hasCompactSupport
private theorem bump_integral_pos : 0 < ∫ x : ℝ, bump x := by
  have hne : ∃ x, bump x ≠ 0 := by
    by_contra h
    push Not at h
    have hsquare : ∫ x : ℝ, (bump x) ^ 2 = 0 := by
      calc
        ∫ x : ℝ, (bump x) ^ 2
            = ∫ x : ℝ, (0 : ℝ) ^ 2 := by
              congr 1
              ext x
              rw [h x]
        _ = 0 := by simp
    linarith [bump_l2norm, hsquare]
  obtain ⟨x, hx⟩ := hne
  exact integral_pos_of_integrable_nonneg_nonzero
    bump_smooth.continuous bump_integrable bump_nonneg hx
private theorem bump_complex_hasCompactSupport : HasCompactSupport (fun x : ℝ => (bump x : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -1 / 4) (b := 1 / 4)) (by
      intro x hx
      simp only [Function.mem_support] at hx
      have h := bump_supp x (by exact_mod_cast hx)
      simp only [Set.mem_Icc, abs_le] at h ⊢
      simpa only [neg_div] using h)
private theorem bump_complex_smooth : ContDiff ℝ ∞ (fun x : ℝ => (bump x : ℂ)) := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ bump)
  exact (Complex.ofRealCLM.contDiff (n := ∞)).comp bump_smooth
private def bumpSchwartz : 𝓢(ℝ, ℂ) :=
  bump_complex_hasCompactSupport.toSchwartzMap bump_complex_smooth
private theorem bumpFourier_eq_fourier : bumpFourier = 𝓕 (bumpSchwartz : ℝ → ℂ) := by
  funext u
  rw [Real.fourier_real_eq]
  simp only [bumpFourier, Real.fourierChar_apply, mul_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul, bumpSchwartz,
    HasCompactSupport.toSchwartzMap_toFun, Circle.smul_def, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring
lemma bumpFourier_continuous : Continuous bumpFourier := by
  rw [bumpFourier_eq_fourier]
  exact (𝓕 bumpSchwartz).continuous
lemma bumpFourier_l2 : ∫ u : ℝ, ‖bumpFourier u‖ ^ 2 = 1 := by
  simp_rw [bumpFourier_eq_fourier]
  rw [← SchwartzMap.fourier_coe, SchwartzMap.integral_norm_sq_fourier]
  simpa [bumpSchwartz, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _)] using bump_l2norm
lemma bumpFourier_sq_integrable :
    Integrable (fun u : ℝ => ‖bumpFourier u‖ ^ 2) := by
  by_contra h
  have hzero := bumpFourier_l2
  rw [integral_undef h] at hzero
  norm_num at hzero
lemma bumpFourier_decay (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖bumpFourier u‖ ≤ C * (1 + |u|) ^ (-(K : ℝ)) := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 bumpSchwartz
  have hfourier : ∀ u : ℝ, bumpFourier u = g u := by
    intro u
    exact congr_fun bumpFourier_eq_fourier u
  let c : ℝ := 2 ^ K * (Finset.Iic (K, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  refine ⟨|c| + 1, by positivity, ?_⟩
  intro u
  have hweight : (1 + |u|) ^ K * ‖bumpFourier u‖ ≤ c := by
    have hw := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (K, 0)) (k := K) (n := 0) le_rfl le_rfl g u
    rw [norm_iteratedFDeriv_zero, ← hfourier u] at hw
    simpa [c, Real.norm_eq_abs] using hw
  have hbase : 0 < 1 + |u| := by positivity
  have hpow : 0 < (1 + |u|) ^ K := by positivity
  have hrpow : (1 + |u|) ^ (-(K : ℝ)) = ((1 + |u|) ^ K)⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_neg hbase.le]
  rw [hrpow, ← div_eq_mul_inv]
  apply (le_div_iff₀ hpow).2
  calc
    ‖bumpFourier u‖ * (1 + |u|) ^ K =
        (1 + |u|) ^ K * ‖bumpFourier u‖ := by ring
    _ ≤ c := hweight
    _ ≤ |c| + 1 := by linarith [le_abs_self c]
lemma bumpFourier_lower_bound :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ u : ℝ, |u| ≤ δ → c ≤ ‖bumpFourier u‖ ^ 2 := by
  have hcts : Continuous bumpFourier := bumpFourier_continuous
  have hpsi0_eq : (bumpFourier 0).re = ∫ x : ℝ, bump x := by
    simp only [bumpFourier, mul_zero, neg_zero]
    have hbumpc : Integrable (fun x : ℝ => (bump x : ℂ)) := bump_integrable.ofReal
    simpa using (integral_re hbumpc).symm
  have hpsi0 : 0 < (bumpFourier 0).re := by
    rw [hpsi0_eq]
    exact bump_integral_pos
  have hpos : 0 < ‖bumpFourier 0‖ := by
    rw [norm_pos_iff]
    intro hzero
    have : (bumpFourier 0).re = 0 := by rw [hzero]; rfl
    linarith
  set v₀ := ‖bumpFourier 0‖
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.continuousAt_iff.mp hcts.continuousAt) (v₀ / 2) (by linarith)
  refine ⟨(v₀ / 2) ^ 2, δ / 2, by positivity, by positivity, ?_⟩
  intro u hu
  have hdist : dist (bumpFourier u) (bumpFourier 0) < v₀ / 2 := by
    apply hball
    rw [Real.dist_eq]
    simp only [sub_zero]
    exact lt_of_le_of_lt hu (by linarith)
  have hbound : v₀ - ‖bumpFourier u‖ < v₀ / 2 := by
    calc
      v₀ - ‖bumpFourier u‖ = ‖bumpFourier 0‖ - ‖bumpFourier u‖ := rfl
      _ ≤ ‖bumpFourier 0 - bumpFourier u‖ := norm_sub_norm_le _ _
      _ = dist (bumpFourier u) (bumpFourier 0) := by
        rw [dist_eq_norm_sub, norm_sub_rev]
      _ < v₀ / 2 := hdist
  have hball' : v₀ / 2 < ‖bumpFourier u‖ := by linarith
  nlinarith [norm_nonneg (bumpFourier u)]
def bumpShift (w : ℝ) : 𝓢(ℝ, ℂ) := by
  let f : ℝ → ℂ := fun x => (bump (x + w) : ℂ)
  have hcomp : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -w - 1 / 4) (b := -w + 1 / 4))
    intro x hx
    change (bump (x + w) : ℂ) ≠ 0 at hx
    have hx' : bump (x + w) ≠ 0 := by exact_mod_cast hx
    have h := abs_le.mp (bump_supp (x + w) hx')
    constructor <;> linarith
  have hsmooth : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ ((fun x : ℝ => (bump x : ℂ)) ∘ fun x => x + w)
    exact
      ((Complex.ofRealCLM.contDiff (n := ∞)).comp bump_smooth).comp
        (contDiff_id.add contDiff_const)
  exact hcomp.toSchwartzMap hsmooth
lemma bumpShift_apply (w x : ℝ) : bumpShift w x = bump (x + w) := rfl
lemma fourier_bumpShift (w u : ℝ) :
    (𝓕 (bumpShift w : ℝ → ℂ)) u =
      𝐞 (w * u) * bumpFourier u := by
  have hcoe : (bumpShift w : ℝ → ℂ) = fun x : ℝ => (bump (x + w) : ℂ) := by
    ext x
    exact_mod_cast bumpShift_apply w x
  rw [hcoe, Real.fourier_real_eq]
  have hpsi : bumpFourier u =
      ∫ x : ℝ, 𝐞 (-(x * u)) * (bump x : ℂ) := by
    simp only [bumpFourier]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hpsi]
  have ht := congr_fun
    (Fourier.fourierIntegral_comp_add_right 𝐞 volume (fun x : ℝ => (bump x : ℂ)) w) u
  simpa [Fourier.fourierIntegral_def, Circle.smul_def, Real.fourierChar_apply] using ht
private theorem bumpShift_inner_eq_zero {v w : ℝ} (hvw : 1 ≤ |v - w|) :
    ∫ x : ℝ, inner ℂ (bumpShift v x) (bumpShift w x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hxv : bump (x + v) = 0
  · simp [bumpShift_apply, hxv]
  by_cases hxw : bump (x + w) = 0
  · simp [bumpShift_apply, hxw]
  exfalso
  have hv := bump_supp (x + v) hxv
  have hw := bump_supp (x + w) hxw
  have hbound : |v - w| ≤ 1 / 2 := by
    calc
      |v - w| = |(x + v) - (x + w)| := by ring_nf
      _ ≤ |x + v| + |x + w| := abs_sub _ _
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ = 1 / 2 := by norm_num
  linarith
private theorem bumpShift_inner_self (w : ℝ) :
    ∫ x : ℝ, inner ℂ (bumpShift w x) (bumpShift w x) = 1 := by
  calc
    ∫ x : ℝ, inner ℂ (bumpShift w x) (bumpShift w x) =
        ∫ x : ℝ, (((bump (x + w)) ^ 2 : ℝ) : ℂ) := by
          apply integral_congr_ae
          filter_upwards with x
          simp [bumpShift_apply, abs_of_nonneg (bump_nonneg _)]
    _ = ((∫ x : ℝ, (bump (x + w)) ^ 2 : ℝ) : ℂ) := integral_ofReal
    _ = ((∫ x : ℝ, (bump x) ^ 2 : ℝ) : ℂ) := by
      rw [integral_add_right_eq_self (fun x : ℝ => (bump x) ^ 2) w]
    _ = 1 := by rw [bump_l2norm]; norm_num
lemma bumpShift_orthonormal {ι : Type*} [Finite ι]
    (ξ : ι → ℝ) (N : ℝ) (hN : 0 < N)
    (hsep : IsSeparatedFamily (1 / N) ξ) :
    Orthonormal ℂ (fun r => (bumpShift (N * ξ r)).toLp 2) := by
  classical
  let := Fintype.ofFinite ι
  rw [orthonormal_iff_ite]
  intro r s
  rw [SchwartzMap.inner_toL2_toL2_eq
    (bumpShift (N * ξ r)) (bumpShift (N * ξ s)) volume]
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl, bumpShift_inner_self]
  · rw [if_neg hrs]
    apply bumpShift_inner_eq_zero
    rw [show N * ξ r - N * ξ s = N * (ξ r - ξ s) by ring, abs_mul, abs_of_pos hN]
    calc
      1 = N * (1 / N) := by field_simp
      _ ≤ N * |ξ r - ξ s| := mul_le_mul_of_nonneg_left (hsep hrs) hN.le
end Expdb.L2Bump
end
end
end

/- ## Expdb.Fourier.L2Integral -/
section
section
open MeasureTheory Real Complex Filter Topology BigOperators
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Expdb
open L2Bump
def expSum {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ r, a r * 𝐞 (ξ r * t)
private def expSumSq {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) : ℝ :=
  ‖expSum a ξ t‖ ^ 2
private theorem expSumSq_nonneg {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    0 ≤ expSumSq a ξ t :=
  sq_nonneg _
private theorem coeff_eq_zero_of_sum_norm_sq_eq_zero
    {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (h : ∑ r, ‖a r‖ ^ 2 = 0) : ∀ r, a r = 0 := by
  intro r
  apply norm_eq_zero.mp
  have hr : ‖a r‖ ^ 2 = 0 :=
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖a i‖)).1 h) r (Finset.mem_univ r)
  nlinarith [norm_nonneg (a r)]
lemma expSum_continuous {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) :
    Continuous (expSum a ξ) := by
  unfold expSum
  fun_prop
private theorem expSumSq_continuous {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ξ : ι → ℝ) :
    Continuous (expSumSq a ξ) := by
  exact (expSum_continuous a ξ).norm.pow 2
private theorem weighted_l2_identity {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ)
    (N : ℝ) (hN : 0 < N) (t₀ : ℝ)
    (hsep : IsSeparatedFamily (1 / N) ξ) :
    ∫ t : ℝ, expSumSq a ξ t * ‖bumpFourier ((t - t₀) / N)‖ ^ 2 =
      N * ∑ r, ‖a r‖ ^ 2 := by
  classical
  let c : ι → ℂ := fun r => a r * 𝐞 (ξ r * t₀)
  let G : 𝓢(ℝ, ℂ) := ∑ r, c r • bumpShift (N * ξ r)
  have hfourier (u : ℝ) :
      (𝓕 G : 𝓢(ℝ, ℂ)) u = expSum a ξ (t₀ + N * u) * bumpFourier u := by
    change (SchwartzMap.fourierTransformCLM ℂ
      (∑ r, c r • bumpShift (N * ξ r))) u = _
    rw [map_sum]
    simp_rw [map_smul]
    have hsum_apply (s : Finset ι) (f : ι → 𝓢(ℝ, ℂ)) :
        (∑ r ∈ s, f r) u = ∑ r ∈ s, f r u := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hrs ih =>
          simp [Finset.sum_insert, hrs, ih]
    rw [hsum_apply Finset.univ]
    simp_rw [smul_apply, smul_eq_mul]
    have hshift (r : ι) :
        SchwartzMap.fourierTransformCLM ℂ (bumpShift (N * ξ r)) u =
          𝐞 ((N * ξ r) * u) * bumpFourier u := by
      rw [SchwartzMap.fourierTransformCLM_apply]
      rw [SchwartzMap.fourier_coe]
      exact fourier_bumpShift (N * ξ r) u
    simp_rw [hshift]
    rw [show (∑ r, c r * (𝐞 ((N * ξ r) * u) * bumpFourier u)) =
        (∑ r, c r * 𝐞 ((N * ξ r) * u)) * bumpFourier u by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [c]
    calc
      a r * 𝐞 (ξ r * t₀) * 𝐞 ((N * ξ r) * u) =
          a r * (𝐞 (ξ r * t₀) * 𝐞 ((N * ξ r) * u)) := by ring
      _ = a r * 𝐞 (ξ r * (t₀ + N * u)) := by
        simp only [Real.fourierChar_apply]
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  have hG_toLp :
      G.toLp 2 = ∑ r, c r • (bumpShift (N * ξ r)).toLp 2 := by
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume G = _
    simp [G]
  have hG_norm : ‖G.toLp 2‖ ^ 2 = ∑ r, ‖a r‖ ^ 2 := by
    have horth := (bumpShift_orthonormal ξ N hN hsep).inner_sum c c Finset.univ
    have hc_norm : ∑ r, ‖c r‖ ^ 2 = ∑ r, ‖a r‖ ^ 2 := by
      simp only [c, norm_mul, Circle.norm_coe, mul_one]
    have hsum_norm :
        ‖∑ r, c r • (bumpShift (N * ξ r)).toLp 2‖ ^ 2 = ∑ r, ‖c r‖ ^ 2 := by
      calc
        ‖∑ r, c r • (bumpShift (N * ξ r)).toLp 2‖ ^ 2 =
            (inner ℂ (∑ r, c r • (bumpShift (N * ξ r)).toLp 2)
              (∑ r, c r • (bumpShift (N * ξ r)).toLp 2)).re :=
                by
                  exact norm_sq_eq_re_inner (𝕜 := ℂ)
                    (∑ r, c r • (bumpShift (N * ξ r)).toLp 2)
        _ = (∑ r, (starRingEnd ℂ) (c r) * c r).re := congrArg Complex.re horth
        _ = ∑ r, ‖c r‖ ^ 2 := by
          rw [Complex.re_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [Complex.conj_mul']
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hG_toLp, hsum_norm, hc_norm]
  have hG_inner : inner ℂ (G.toLp 2) (G.toLp 2) =
      ((∑ r, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact congrArg (RCLike.ofReal : ℝ → ℂ) hG_norm
  have hG_l2 : ∫ x : ℝ, ‖G x‖ ^ 2 = ∑ r, ‖a r‖ ^ 2 := by
    have hinner_integral : ∫ x : ℝ, inner ℂ (G x) (G x) =
        ((∑ r, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
      rw [← SchwartzMap.inner_toL2_toL2_eq G G volume]
      exact hG_inner
    apply Complex.ofRealLI.injective
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hinner_integral
  let H : ℝ → ℝ := fun u => ‖(𝓕 G : 𝓢(ℝ, ℂ)) u‖ ^ 2
  have hrewrite : (fun t : ℝ =>
      expSumSq a ξ t * ‖bumpFourier ((t - t₀) / N)‖ ^ 2) =
      fun t => H ((1 / N) * t + (-t₀ / N)) := by
    funext t
    rw [show (1 / N) * t + -t₀ / N = (t - t₀) / N by
      field_simp
      ring]
    have hu : t₀ + N * ((t - t₀) / N) = t := by
      field_simp
      ring
    simp only [H, hfourier, hu, expSumSq, norm_mul, mul_pow]
  rw [hrewrite]
  let K : ℝ → ℝ := fun x => H (x + (-t₀ / N))
  change ∫ t : ℝ, K ((1 / N) * t) = N * ∑ r, ‖a r‖ ^ 2
  rw [Measure.integral_comp_mul_left K (1 / N)]
  rw [show (∫ y : ℝ, K y) = ∫ y : ℝ, H y by
    exact integral_add_right_eq_self H (-t₀ / N)]
  rw [show (∫ y : ℝ, H y) = ∑ r, ‖a r‖ ^ 2 by
    simpa only [H] using (SchwartzMap.integral_norm_sq_fourier G).trans hG_l2]
  simp [abs_of_pos hN]
private theorem local_l2_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (N : ℝ),
    0 < N →
    IsSeparatedFamily (1 / N) ξ →
    ∀ j₀ : ℝ,
    ∫ t in Set.Icc j₀ (j₀ + N), expSumSq a ξ t ≤
      C * N * ∑ r, ‖a r‖ ^ 2 := by
  obtain ⟨c, δ, hc, hδ, hlb⟩ := bumpFourier_lower_bound
  refine ⟨(1 + 1 / δ) / c, by positivity, ?_⟩
  intro ι _ a ξ N hN hsep j₀
  by_cases hmass : ∑ r, ‖a r‖ ^ 2 = 0
  · have hzero := coeff_eq_zero_of_sum_norm_sq_eq_zero hmass
    simp [expSumSq, expSum, hzero]
  have hmasspos : 0 < ∑ r, ‖a r‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ sq_nonneg ‖a r‖) (Ne.symm hmass)
  set M := N * (1 + 1 / δ)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hNM : N ≤ M := by
    have hinvδ : 0 ≤ 1 / δ := by positivity
    dsimp [M]
    nlinarith
  have hsepM : IsSeparatedFamily (1 / M) ξ := by
    intro r s hrs
    apply le_trans _ (hsep hrs)
    apply (div_le_div_iff₀ hM hN).2
    simpa using hNM
  set t₀ := j₀ + N / 2
  have h2 := weighted_l2_identity a ξ M hM t₀ hsepM
  have hlb_J : ∀ t ∈ Set.Icc j₀ (j₀ + N),
      c ≤ ‖bumpFourier ((t - t₀) / M)‖ ^ 2 := by
    intro t ht
    apply hlb
    rw [abs_div, abs_of_pos hM]
    apply (div_le_iff₀ hM).2
    have habs : |t - t₀| ≤ N / 2 := by
      rw [abs_le]
      constructor <;> simp only [t₀] <;> linarith [ht.1, ht.2]
    apply habs.trans
    have hscale : δ * M = δ * N + N := by
      dsimp [M]
      field_simp
    rw [hscale]
    nlinarith
  have hFcont : Continuous (expSumSq a ξ) := expSumSq_continuous a ξ
  have hweighted : Integrable (fun t : ℝ =>
      expSumSq a ξ t * ‖bumpFourier ((t - t₀) / M)‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at h2
    nlinarith
  have hFub : c * ∫ t in Set.Icc j₀ (j₀ + N), expSumSq a ξ t ≤
      M * ∑ r, ‖a r‖ ^ 2 := by
    calc c * ∫ t in Set.Icc j₀ (j₀ + N), expSumSq a ξ t
        = ∫ t in Set.Icc j₀ (j₀ + N), c * expSumSq a ξ t :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ t in Set.Icc j₀ (j₀ + N),
            expSumSq a ξ t * ‖bumpFourier ((t - t₀) / M)‖ ^ 2 := by
          apply setIntegral_mono_on
          · exact (continuous_const.mul hFcont).integrableOn_Icc
          · exact hweighted.integrableOn
          · exact measurableSet_Icc
          · intro t ht
            calc
              c * expSumSq a ξ t = expSumSq a ξ t * c := by ring
              _ ≤ expSumSq a ξ t * ‖bumpFourier ((t - t₀) / M)‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hlb_J t ht) (sq_nonneg _)
      _ ≤ ∫ t : ℝ, expSumSq a ξ t * ‖bumpFourier ((t - t₀) / M)‖ ^ 2 :=
          setIntegral_le_integral hweighted (ae_of_all _ fun t =>
            mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = M * ∑ r, ‖a r‖ ^ 2 := h2
  rw [show (1 + 1 / δ) / c * N * ∑ r, ‖a r‖ ^ 2 =
      (M * ∑ r, ‖a r‖ ^ 2) / c by
    dsimp [M]
    ring]
  apply (le_div_iff₀ hc).2
  nlinarith
private def smoothingKernel (N : ℝ) (left right : ℝ) (t : ℝ) : ℝ :=
  (1 / N) * (∫ t₀ in Set.Icc left right, ‖bumpFourier ((t - t₀) / N)‖ ^ 2) -
  Set.indicator (Set.Icc left right) (fun _ => (1 : ℝ)) t
private theorem smoothingKernelAverage_eq_intervalIntegral (N : ℝ) (hN : 0 < N)
    (left right : ℝ) (hleft_right : left ≤ right) (t : ℝ) :
    (1 / N) * (∫ t₀ in Set.Icc left right, ‖bumpFourier ((t - t₀) / N)‖ ^ 2) =
    ∫ u in (t - right) / N..(t - left) / N, ‖bumpFourier u‖ ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hleft_right]
  have hchange : (fun t₀ : ℝ => ‖bumpFourier ((t - t₀) / N)‖ ^ 2) =
      fun t₀ => ‖bumpFourier (t / N - t₀ / N)‖ ^ 2 := by
    funext t₀
    rw [sub_div]
  rw [hchange]
  simpa only [one_div, smul_eq_mul] using
    (intervalIntegral.inv_smul_integral_comp_sub_div
      (f := fun u : ℝ => ‖bumpFourier u‖ ^ 2) (a := left) (b := right) N (t / N)).trans (by
        congr 1 <;> field_simp)
private theorem smoothing_identity {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ)
    (N : ℝ) (hN : 0 < N)
    (hsep : IsSeparatedFamily (1 / N) ξ)
    (left right : ℝ) (T : ℝ) (hT : T = right - left) (hleft_right : left ≤ right) :
    ∫ t in Set.Icc left right, expSumSq a ξ t =
    T * ∑ r, ‖a r‖ ^ 2 -
      ∫ t : ℝ, expSumSq a ξ t * smoothingKernel N left right t := by
  by_cases hmass : ∑ r, ‖a r‖ ^ 2 = 0
  · have hzero := coeff_eq_zero_of_sum_norm_sq_eq_zero hmass
    simp [expSumSq, expSum, hzero]
  have hmasspos : 0 < ∑ r, ‖a r‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ sq_nonneg ‖a r‖) (Ne.symm hmass)
  let F : ℝ → ℝ := expSumSq a ξ
  let K : ℝ → ℝ → ℝ := fun t₀ t => ‖bumpFourier ((t - t₀) / N)‖ ^ 2
  let H : ℝ × ℝ → ℝ := fun p => F p.2 * K p.1 p.2
  have hF_nonneg : ∀ t, 0 ≤ F t := expSumSq_nonneg a ξ
  have hK_nonneg : ∀ t₀ t, 0 ≤ K t₀ t := fun t₀ t => sq_nonneg _
  have hH_nonneg : ∀ p, 0 ≤ H p := fun p =>
    mul_nonneg (hF_nonneg p.2) (hK_nonneg p.1 p.2)
  have hF_cont : Continuous F := expSumSq_continuous a ξ
  have hbumpFourier_cont : Continuous bumpFourier := bumpFourier_continuous
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    exact ((hbumpFourier_cont.comp
      ((continuous_snd.sub continuous_fst).div_const N)).norm.pow 2)
  have hH_cont : Continuous H :=
    (hF_cont.comp continuous_snd).mul hK_cont
  have h31 : ∀ t₀ : ℝ,
      ∫ t : ℝ, H (t₀, t) = N * ∑ r, ‖a r‖ ^ 2 := by
    intro t₀
    simpa only [H, F, K] using weighted_l2_identity a ξ N hN t₀ hsep
  have hslice : ∀ t₀ : ℝ, Integrable (fun t => H (t₀, t)) := by
    intro t₀
    by_contra h
    have hzero := h31 t₀
    rw [integral_undef h] at hzero
    nlinarith
  have hH_int : Integrable H ((volume.restrict (Set.Icc left right)).prod volume) := by
    apply (integrable_prod_iff hH_cont.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ hslice
    · have hmarginal : (fun t₀ : ℝ => ∫ t : ℝ, ‖H (t₀, t)‖) =
          fun _ => N * ∑ r, ‖a r‖ ^ 2 := by
        funext t₀
        rw [show (fun t : ℝ => ‖H (t₀, t)‖) = fun t => H (t₀, t) by
          funext t
          exact Real.norm_of_nonneg (hH_nonneg (t₀, t))]
        exact h31 t₀
      rw [hmarginal]
      exact integrableOn_const measure_Icc_lt_top.ne
  have hNT : ∫ _ in Set.Icc left right, N * ∑ r, ‖a r‖ ^ 2 =
      N * T * ∑ r, ‖a r‖ ^ 2 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hleft_right, smul_eq_mul, hT]
    ring
  have hswap :
      (∫ t₀ in Set.Icc left right, ∫ t : ℝ, H (t₀, t)) =
      ∫ t : ℝ, ∫ t₀ in Set.Icc left right, H (t₀, t) := by
    exact integral_integral_swap hH_int
  have hFubini : ∫ t : ℝ, F t * (∫ t₀ in Set.Icc left right, K t₀ t) =
      N * T * ∑ r, ‖a r‖ ^ 2 := by
    calc
      ∫ t : ℝ, F t * (∫ t₀ in Set.Icc left right, K t₀ t) =
          ∫ t : ℝ, ∫ t₀ in Set.Icc left right, H (t₀, t) := by
            congr 1
            ext t
            change F t * (∫ t₀ in Set.Icc left right, K t₀ t) =
              ∫ t₀ in Set.Icc left right, F t * K t₀ t
            rw [integral_const_mul]
      _ = ∫ t₀ in Set.Icc left right, ∫ t : ℝ, H (t₀, t) := hswap.symm
      _ = ∫ _ in Set.Icc left right, N * ∑ r, ‖a r‖ ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t₀ _
        exact h31 t₀
      _ = N * T * ∑ r, ‖a r‖ ^ 2 := hNT
  have hFK_int : Integrable (fun t : ℝ => F t *
      (∫ t₀ in Set.Icc left right, K t₀ t)) := by
    have hmarginal := hH_int.integral_prod_right
    apply hmarginal.congr
    apply ae_of_all
    intro t
    change (∫ t₀ in Set.Icc left right, F t * K t₀ t) =
      F t * (∫ t₀ in Set.Icc left right, K t₀ t)
    rw [integral_const_mul]
  have hFI_int : Integrable ((Set.Icc left right).indicator F) :=
    hF_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hexpand : (fun t : ℝ => expSumSq a ξ t * smoothingKernel N left right t) =
      fun t => (1 / N) * (F t * (∫ t₀ in Set.Icc left right, K t₀ t)) -
        (Set.Icc left right).indicator F t := by
    funext t
    simp only [smoothingKernel, F, K]
    by_cases ht : t ∈ Set.Icc left right
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  rw [hexpand, integral_sub (hFK_int.const_mul _) hFI_int,
    integral_const_mul, hFubini, integral_indicator measurableSet_Icc]
  field_simp
  ring
private theorem smoothing_kernel_decay :
    ∃ C : ℝ, 0 < C ∧
    ∀ N : ℝ, 0 < N →
    ∀ left right : ℝ, left ≤ right →
    ∀ t : ℝ,
    |smoothingKernel N left right t| ≤
    C * (1 + min (|t - left| / N) (|t - right| / N)) ^ (-(10 : ℝ)) := by
  let f : ℝ → ℝ := fun u => ‖bumpFourier u‖ ^ 2
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => sq_nonneg _
  have hf_int : Integrable f := by
    simpa only [f] using bumpFourier_sq_integrable
  obtain ⟨C₀, hC₀, hdecay⟩ := bumpFourier_decay 6
  let w : ℝ → ℝ := fun u => (1 + |u|) ^ (-(2 : ℝ))
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u => Real.rpow_nonneg (by positivity) _
  have hw_int : Integrable w := by
    simpa only [w, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num))
  let A := ∫ u : ℝ, w u
  have hA : 0 ≤ A := integral_nonneg hw_nonneg
  let C := C₀ ^ 2 * (A + 1)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have htail : ∀ d : ℝ, 0 ≤ d →
      ∫ u in {u : ℝ | d ≤ |u|}, f u ≤ C * (1 + d) ^ (-(10 : ℝ)) := by
    intro d hd
    let q := (1 + d) ^ (-(10 : ℝ))
    have hq : 0 ≤ q := Real.rpow_nonneg (by positivity) _
    have hmajorant : Integrable (fun u => C₀ ^ 2 * q * w u) :=
      by simpa only [mul_assoc] using (hw_int.const_mul q).const_mul (C₀ ^ 2)
    calc
      ∫ u in {u : ℝ | d ≤ |u|}, f u ≤
          ∫ u in {u : ℝ | d ≤ |u|}, C₀ ^ 2 * q * w u := by
        apply setIntegral_mono_on hf_int.integrableOn hmajorant.integrableOn
          (measurableSet_le measurable_const (continuous_abs.measurable))
        intro u hu
        change d ≤ |u| at hu
        have hsquare : f u ≤ C₀ ^ 2 * (1 + |u|) ^ (-(12 : ℝ)) := by
          dsimp [f]
          have hd' := hdecay u
          have hp : 0 ≤ (1 + |u|) ^ (-(6 : ℝ)) := Real.rpow_nonneg (by positivity) _
          have hp_sq : (1 + |u|) ^ (-(12 : ℝ)) =
              ((1 + |u|) ^ (-(6 : ℝ))) ^ 2 := by
            rw [pow_two, ← Real.rpow_add (by positivity)]
            norm_num
          calc
            ‖bumpFourier u‖ ^ 2 ≤ (C₀ * (1 + |u|) ^ (-(6 : ℝ))) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₀.le hp)).2 hd'
            _ = C₀ ^ 2 * ((1 + |u|) ^ (-(6 : ℝ))) ^ 2 := by ring
            _ = C₀ ^ 2 * (1 + |u|) ^ (-(12 : ℝ)) := by rw [hp_sq]
        have hfactor : (1 + |u|) ^ (-(12 : ℝ)) =
            w u * (1 + |u|) ^ (-(10 : ℝ)) := by
          dsimp [w]
          rw [← Real.rpow_add (by positivity)]
          norm_num
        have hmono : (1 + |u|) ^ (-(10 : ℝ)) ≤ q := by
          dsimp [q]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        calc
          f u ≤ C₀ ^ 2 * (1 + |u|) ^ (-(12 : ℝ)) := hsquare
          _ = C₀ ^ 2 * (w u * (1 + |u|) ^ (-(10 : ℝ))) := by rw [hfactor]
          _ ≤ C₀ ^ 2 * (w u * q) := by gcongr
          _ = C₀ ^ 2 * q * w u := by ring
      _ ≤ ∫ u : ℝ, C₀ ^ 2 * q * w u :=
        setIntegral_le_integral hmajorant (ae_of_all _ fun u => by positivity)
      _ = C₀ ^ 2 * q * A := by simp only [integral_const_mul, A]
      _ ≤ C * q := by
        dsimp [C]
        nlinarith [mul_nonneg (sq_nonneg C₀) hq]
      _ = C * (1 + d) ^ (-(10 : ℝ)) := rfl
  refine ⟨C, hC, ?_⟩
  intro N hN left right hleft_right t
  let uLower := (t - right) / N
  let uUpper := (t - left) / N
  let d := min |uUpper| |uLower|
  have hLowerUpper : uLower ≤ uUpper := by
    dsimp [uLower, uUpper]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hleft_right t) hN.le
  have hd : 0 ≤ d := le_min (abs_nonneg _) (abs_nonneg _)
  have hsubst : (1 / N) * (∫ t₀ in Set.Icc left right, f ((t - t₀) / N)) =
      ∫ u in Set.Icc uLower uUpper, f u := by
    simpa only [f, uLower, uUpper, intervalIntegral.integral_of_le hLowerUpper,
      integral_Icc_eq_integral_Ioc] using
      smoothingKernelAverage_eq_intervalIntegral N hN left right hleft_right t
  have hd_eq : d = min (|t - left| / N) (|t - right| / N) := by
    dsimp [d, uLower, uUpper]
    rw [abs_div, abs_div, abs_of_pos hN]
  by_cases ht : t ∈ Set.Icc left right
  · have huLower_nonpos : uLower ≤ 0 := by
      dsimp [uLower]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hN.le
    have huUpper_nonneg : 0 ≤ uUpper := by
      dsimp [uUpper]
      exact div_nonneg (sub_nonneg.mpr ht.1) hN.le
    have hsubset : (Set.Icc uLower uUpper)ᶜ ⊆ {u : ℝ | d ≤ |u|} := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
      simp only [Set.mem_ofPred_eq]
      rcases hu with hu | hu
      · rw [abs_of_nonpos (hu.le.trans huLower_nonpos)]
        exact (min_le_right |uUpper| |uLower|).trans (by
          rw [abs_of_nonpos huLower_nonpos]
          linarith)
      · rw [abs_of_nonneg (huUpper_nonneg.trans hu.le)]
        exact (min_le_left |uUpper| |uLower|).trans (by
          rw [abs_of_nonneg huUpper_nonneg]
          linarith)
    have hcomp : (∫ u in Set.Icc uLower uUpper, f u) - 1 =
        -(∫ u in (Set.Icc uLower uUpper)ᶜ, f u) := by
      rw [setIntegral_compl measurableSet_Icc hf_int, bumpFourier_l2]
      ring
    rw [smoothingKernel, Set.indicator_of_mem ht]
    change |(1 / N) * (∫ t₀ in Set.Icc left right, f ((t - t₀) / N)) - 1| ≤ _
    rw [hsubst, hcomp, abs_neg, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Icc.compl fun u _ => hf_nonneg u)]
    rw [← hd_eq]
    exact (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nonneg)
      (ae_of_all _ hsubset)).trans (htail d hd)
  · have hzero : (0 : ℝ) ∉ Set.Icc uLower uUpper := by
      intro h0
      apply ht
      constructor
      · apply sub_nonneg.mp
        rcases div_nonneg_iff.mp h0.2 with h | h
        · exact h.1
        · exact (hN.not_ge h.2).elim
      · apply sub_nonpos.mp
        rcases div_nonpos_iff.mp h0.1 with h | h
        · exact (hN.not_ge h.2).elim
        · exact h.1
    have hsubset : Set.Icc uLower uUpper ⊆ {u : ℝ | d ≤ |u|} := by
      intro u hu
      rcases hu with ⟨hu1, hu2⟩
      simp only [Set.mem_ofPred_eq]
      have hzero' : 0 < uLower ∨ uUpper < 0 := by
        simpa only [Set.mem_Icc, not_and_or, not_le] using hzero
      rcases hzero' with hLowerPos | hUpperNeg
      · rw [abs_of_nonneg (hLowerPos.le.trans hu1)]
        exact (min_le_right |uUpper| |uLower|).trans (by
          rw [abs_of_nonneg hLowerPos.le]
          linarith)
      · rw [abs_of_nonpos (hu2.trans hUpperNeg.le)]
        exact (min_le_left |uUpper| |uLower|).trans (by
          rw [abs_of_nonpos hUpperNeg.le]
          linarith)
    rw [smoothingKernel, Set.indicator_of_notMem ht]
    change |(1 / N) * (∫ t₀ in Set.Icc left right, f ((t - t₀) / N)) - 0| ≤ _
    rw [sub_zero, hsubst, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Icc fun u _ => hf_nonneg u)]
    rw [← hd_eq]
    exact (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nonneg)
      (ae_of_all _ hsubset)).trans (htail d hd)
private theorem smoothingKernelAverage_continuous (N : ℝ) (hN : 0 < N)
    (left right : ℝ) (hleft_right : left ≤ right) :
    Continuous (fun t : ℝ =>
      (1 / N) * (∫ t₀ in Set.Icc left right, ‖bumpFourier ((t - t₀) / N)‖ ^ 2)) := by
  let f : ℝ → ℝ := fun u => ‖bumpFourier u‖ ^ 2
  have hf_int : Integrable f := by
    simpa only [f] using bumpFourier_sq_integrable
  let P : ℝ → ℝ := fun x => ∫ u in 0..x, f u
  have hP_cont : Continuous P :=
    intervalIntegral.continuous_primitive (fun x y => hf_int.intervalIntegrable) 0
  have havg : (fun t : ℝ =>
      (1 / N) * (∫ t₀ in Set.Icc left right, ‖bumpFourier ((t - t₀) / N)‖ ^ 2)) =
      fun t => P ((t - left) / N) - P ((t - right) / N) := by
    funext t
    rw [smoothingKernelAverage_eq_intervalIntegral N hN left right hleft_right t]
    dsimp [P]
    exact (intervalIntegral.integral_interval_sub_left
      hf_int.intervalIntegrable hf_int.intervalIntegrable).symm
  rw [havg]
  exact (hP_cont.comp ((continuous_id.sub continuous_const).div_const N)).sub
    (hP_cont.comp ((continuous_id.sub continuous_const).div_const N))
private theorem smoothingKernel_aestronglyMeasurable (N : ℝ) (hN : 0 < N)
    (left right : ℝ) (hleft_right : left ≤ right) :
    AEStronglyMeasurable (smoothingKernel N left right) := by
  have hind_meas : AEStronglyMeasurable
      (Set.indicator (Set.Icc left right) (fun _ => (1 : ℝ))) :=
    (Measurable.indicator measurable_const measurableSet_Icc).aestronglyMeasurable
  exact (smoothingKernelAverage_continuous N hN left right hleft_right).aestronglyMeasurable.sub
    hind_meas
private theorem smoothing_error_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (N : ℝ),
    0 < N →
    IsSeparatedFamily (1 / N) ξ →
    ∀ left right : ℝ, left ≤ right →
    |∫ t : ℝ, expSumSq a ξ t * smoothingKernel N left right t| ≤
      C * N * ∑ r, ‖a r‖ ^ 2 := by
  obtain ⟨C₃, hC₃, hlocal_bound⟩ := local_l2_bound
  obtain ⟨C₅, hC₅, hkernel_bound⟩ := smoothing_kernel_decay
  let b : ℤ → ℝ := fun k => |(k : ℝ) + 1 / 2| ^ (-(10 : ℝ))
  have hb_nonneg : ∀ k, 0 ≤ b k :=
    fun k => Real.rpow_nonneg (abs_nonneg _) _
  have hb_summable : Summable b := by
    have h := (Real.summable_one_div_int_add_rpow (1 / 2) 10).2 (by norm_num)
    apply h.congr
    intro k
    dsimp [b]
    rw [Real.rpow_neg (abs_nonneg _)]
    rw [one_div]
  let B := ∑' k : ℤ, b k
  have hB : 0 ≤ B := tsum_nonneg hb_nonneg
  refine ⟨2 * C₅ * C₃ * (B + 1), by positivity, ?_⟩
  intro ι _ a ξ N hN hsep left right hleft_right
  let F : ℝ → ℝ := expSumSq a ξ
  have hF_nonneg : ∀ t, 0 ≤ F t := expSumSq_nonneg a ξ
  have hF_cont : Continuous F := expSumSq_continuous a ξ
  have hlocal := hlocal_bound a ξ N hN hsep
  have hE := hkernel_bound N hN left right hleft_right
  let weight : ℝ → ℝ → ℝ :=
    fun c t => (1 + |t - c| / N) ^ (-(10 : ℝ))
  have hweight_nonneg : ∀ c t, 0 ≤ weight c t :=
    fun c t => Real.rpow_nonneg (by positivity) _
  have hweight_cont : ∀ c, Continuous (weight c) := by
    intro c
    dsimp [weight]
    apply Continuous.rpow_const
    · fun_prop
    · intro t
      left
      positivity
  let W : ℝ → ℝ → ℝ := fun c t => F t * weight c t
  have hW_nonneg : ∀ c t, 0 ≤ W c t :=
    fun c t => mul_nonneg (hF_nonneg t) (hweight_nonneg c t)
  have hW_cont : ∀ c, Continuous (W c) :=
    fun c => hF_cont.mul (hweight_cont c)
  let cell : ℝ → ℤ → Set ℝ :=
    fun c k => Set.Ico (c + k • N) (c + (k + 1) • N)
  have hcell_meas : ∀ c k, MeasurableSet (cell c k) :=
    fun c k => measurableSet_Ico
  have hcell_pairwise : ∀ c, Pairwise (fun i j => Disjoint (cell c i) (cell c j)) := by
    intro c
    simpa only [cell] using Set.pairwise_disjoint_Ico_add_zsmul c N
  have hcell_cover : ∀ c, ⋃ k : ℤ, cell c k = Set.univ := by
    intro c
    simpa only [cell] using iUnion_Ico_add_zsmul hN c
  have hcell_weight : ∀ c k t, t ∈ cell c k → weight c t ≤ b k := by
    intro c k t ht
    have ht' : c + (k : ℝ) * N ≤ t ∧ t < c + ((k : ℝ) + 1) * N := by
      change c + k • N ≤ t ∧ t < c + (k + 1) • N at ht
      simpa only [zsmul_eq_mul, Int.cast_add, Int.cast_one] using ht
    let x := (t - c) / N
    have hx_left : (k : ℝ) ≤ x := by
      apply (le_div_iff₀ hN).2
      linarith [ht'.1]
    have hx_right : x < (k : ℝ) + 1 := by
      apply (div_lt_iff₀ hN).2
      linarith [ht'.2]
    have hmid_pos : 0 < |(k : ℝ) + 1 / 2| := by
      rw [abs_pos]
      intro hk
      have hk' : (2 : ℝ) * (k : ℝ) = -1 := by linarith
      have hk'' : (2 * k : ℤ) = -1 := by exact_mod_cast hk'
      omega
    have hmid : |((k : ℝ) + 1 / 2) - x| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hbase : |(k : ℝ) + 1 / 2| ≤ 1 + |x| := by
      calc
        |(k : ℝ) + 1 / 2| = |(((k : ℝ) + 1 / 2) - x) + x| := by ring_nf
        _ ≤ |((k : ℝ) + 1 / 2) - x| + |x| := abs_add_le _ _
        _ ≤ 1 / 2 + |x| := by linarith
        _ ≤ 1 + |x| := by linarith
    have hrpow := Real.rpow_le_rpow_of_nonpos hmid_pos hbase (by norm_num : (-(10 : ℝ)) ≤ 0)
    have hxabs : |t - c| / N = |x| := by
      dsimp [x]
      rw [abs_div, abs_of_pos hN]
    simpa only [weight, b, hxabs] using hrpow
  have hcell_bound : ∀ c k,
      ∫ t in cell c k, W c t ≤
        b k * (C₃ * N * ∑ r, ‖a r‖ ^ 2) := by
    intro c k
    let cellLeft := c + k • N
    have hend : c + (k + 1) • N = cellLeft + N := by
      dsimp [cellLeft]
      rw [add_smul, one_smul]
      ring
    have hcell_eq : cell c k = Set.Ico cellLeft (cellLeft + N) := by
      dsimp [cell]
      rw [hend]
    have hWcell : IntegrableOn (W c) (cell c k) :=
      (hW_cont c).integrableOn_Icc.mono_set (by
        rw [hcell_eq]
        exact Set.Ico_subset_Icc_self)
    have hbFcell : IntegrableOn (fun t => b k * F t) (cell c k) :=
      ((continuous_const.mul hF_cont).integrableOn_Icc).mono_set (by
        rw [hcell_eq]
        exact Set.Ico_subset_Icc_self)
    have hFcell :
        ∫ t in cell c k, F t ≤ ∫ t in Set.Icc cellLeft (cellLeft + N), F t := by
      apply setIntegral_mono_set hF_cont.integrableOn_Icc
        (ae_of_all _ fun t => hF_nonneg t)
      apply ae_of_all
      rw [hcell_eq]
      exact Set.Ico_subset_Icc_self
    calc
      ∫ t in cell c k, W c t ≤ ∫ t in cell c k, b k * F t := by
        apply setIntegral_mono_on hWcell hbFcell (hcell_meas c k)
        intro t ht
        dsimp [W]
        calc
          F t * weight c t ≤ F t * b k :=
            mul_le_mul_of_nonneg_left (hcell_weight c k t ht) (hF_nonneg t)
          _ = b k * F t := by ring
      _ = b k * ∫ t in cell c k, F t := integral_const_mul _ _
      _ ≤ b k * ∫ t in Set.Icc cellLeft (cellLeft + N), F t :=
        mul_le_mul_of_nonneg_left hFcell (hb_nonneg k)
      _ ≤ b k * (C₃ * N * ∑ r, ‖a r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hlocal cellLeft) (hb_nonneg k)
  have hW : ∀ c, Integrable (W c) ∧ ∫ t : ℝ, W c t ≤
      B * (C₃ * N * ∑ r, ‖a r‖ ^ 2) := by
    intro c
    have hcell_int : ∀ k, IntegrableOn (W c) (cell c k) := by
      intro k
      exact (hW_cont c).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hmajor_summable : Summable
        (fun k => b k * (C₃ * N * ∑ r, ‖a r‖ ^ 2)) :=
      hb_summable.mul_right (C₃ * N * ∑ r, ‖a r‖ ^ 2)
    have hsum_norm : Summable (fun k => ∫ t in cell c k, ‖W c t‖) := by
      refine Summable.of_nonneg_of_le
        (f := fun k => b k * (C₃ * N * ∑ r, ‖a r‖ ^ 2))
        (g := fun k => ∫ t in cell c k, ‖W c t‖) ?_ ?_
        hmajor_summable
      · intro k
        exact setIntegral_nonneg (hcell_meas c k) fun t _ => norm_nonneg _
      · intro k
        rw [show (fun t => ‖W c t‖) = W c by
          funext t
          exact Real.norm_of_nonneg (hW_nonneg c t)]
        exact hcell_bound c k
    have hsum : Summable (fun k => ∫ t in cell c k, W c t) := by
      apply hsum_norm.congr
      intro k
      rw [show (fun t => ‖W c t‖) = W c by
        funext t
        exact Real.norm_of_nonneg (hW_nonneg c t)]
    have hW_int : Integrable (W c) := by
      have hu := integrableOn_iUnion_of_summable_integral_norm hcell_int hsum_norm
      rw [hcell_cover c] at hu
      simpa only [integrableOn_univ] using hu
    refine ⟨hW_int, ?_⟩
    have hpartition :
        ∫ t : ℝ, W c t = ∑' k : ℤ, ∫ t in cell c k, W c t := by
      rw [← setIntegral_univ, ← hcell_cover c]
      exact integral_iUnion (hcell_meas c) (hcell_pairwise c) hW_int.integrableOn
    rw [hpartition]
    calc
      ∑' k : ℤ, ∫ t in cell c k, W c t ≤
          ∑' k : ℤ, b k * (C₃ * N * ∑ r, ‖a r‖ ^ 2) :=
        hsum.tsum_le_tsum (hcell_bound c) hmajor_summable
      _ = B * (C₃ * N * ∑ r, ‖a r‖ ^ 2) := by
        exact hb_summable.tsum_mul_right (C₃ * N * ∑ r, ‖a r‖ ^ 2)
  have hmin_split : ∀ t,
      (1 + min (|t - left| / N) (|t - right| / N)) ^ (-(10 : ℝ)) ≤
      weight left t + weight right t := by
    intro t
    rcases le_total (|t - left| / N) (|t - right| / N) with h | h
    · rw [min_eq_left h]
      dsimp [weight]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    · rw [min_eq_right h]
      dsimp [weight]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  have hmajor : ∀ t,
      F t * |smoothingKernel N left right t| ≤ C₅ * (W left t + W right t) := by
    intro t
    calc
      F t * |smoothingKernel N left right t| ≤
          F t * (C₅ * (1 + min (|t - left| / N) (|t - right| / N)) ^ (-(10 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hE t) (hF_nonneg t)
      _ ≤ F t * (C₅ * (weight left t + weight right t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmin_split t) hC₅.le) (hF_nonneg t)
      _ = C₅ * (W left t + W right t) := by
        dsimp [W]
        ring
  have hWLeft := hW left
  have hWRight := hW right
  have hmajor_int : Integrable (fun t => C₅ * (W left t + W right t)) :=
    (hWLeft.1.add hWRight.1).const_mul C₅
  have hkernel_meas := smoothingKernel_aestronglyMeasurable N hN left right hleft_right
  have hkernel_abs_meas : AEStronglyMeasurable
      (fun t => |smoothingKernel N left right t|) := by
    simpa only [Real.norm_eq_abs] using hkernel_meas.norm
  have hFEabs_meas : AEStronglyMeasurable
      (fun t => F t * |smoothingKernel N left right t|) :=
    hF_cont.aestronglyMeasurable.mul hkernel_abs_meas
  have hFEabs : Integrable (fun t => F t * |smoothingKernel N left right t|) := by
    apply hmajor_int.mono' hFEabs_meas
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hF_nonneg t) (abs_nonneg _))]
    exact hmajor t
  have hFE : Integrable (fun t => F t * smoothingKernel N left right t) := by
    apply hFEabs.mono' (hF_cont.aestronglyMeasurable.mul hkernel_meas)
    filter_upwards with t
    change |F t * smoothingKernel N left right t| ≤ F t * |smoothingKernel N left right t|
    rw [abs_mul, abs_of_nonneg (hF_nonneg t)]
  calc
    |∫ t : ℝ, expSumSq a ξ t * smoothingKernel N left right t| =
        |∫ t : ℝ, F t * smoothingKernel N left right t| := by rfl
    _ ≤ ∫ t : ℝ, |F t * smoothingKernel N left right t| :=
      abs_integral_le_integral_abs
    _ = ∫ t : ℝ, F t * |smoothingKernel N left right t| := by
      congr 1
      funext t
      rw [abs_mul, abs_of_nonneg (hF_nonneg t)]
    _ ≤ ∫ t : ℝ, C₅ * (W left t + W right t) :=
      integral_mono hFEabs hmajor_int hmajor
    _ = C₅ * ((∫ t : ℝ, W left t) + ∫ t : ℝ, W right t) := by
      rw [integral_const_mul, integral_add hWLeft.1 hWRight.1]
    _ ≤ C₅ * (B * (C₃ * N * ∑ r, ‖a r‖ ^ 2) +
        B * (C₃ * N * ∑ r, ‖a r‖ ^ 2)) := by
      gcongr
      · exact hWLeft.2
      · exact hWRight.2
    _ ≤ 2 * C₅ * C₃ * (B + 1) * N * ∑ r, ‖a r‖ ^ 2 := by
      calc
        C₅ * (B * (C₃ * N * ∑ r, ‖a r‖ ^ 2) +
            B * (C₃ * N * ∑ r, ‖a r‖ ^ 2)) =
            (2 * C₅ * C₃ * N * ∑ r, ‖a r‖ ^ 2) * B := by ring
        _ ≤ (2 * C₅ * C₃ * N * ∑ r, ‖a r‖ ^ 2) * (B + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = 2 * C₅ * C₃ * (B + 1) * N * ∑ r, ‖a r‖ ^ 2 := by ring
theorem l2_integral_estimate :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (N : ℝ),
    0 < N →
    IsSeparatedFamily (1 / N) ξ →
    ∀ left right T : ℝ,
    T = right - left →
    left ≤ right →
    ∃ θ : ℝ, |θ| ≤ C ∧
    ∫ t in Set.Icc left right,
      ‖∑ r, a r * 𝐞 (ξ r * t)‖ ^ 2 =
    (T + θ * N) * ∑ r, ‖a r‖ ^ 2 := by
  obtain ⟨C, hC, herror⟩ := smoothing_error_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ a ξ N hN hsep left right T hT hleft_right
  change ∃ θ : ℝ, |θ| ≤ C ∧
    ∫ t in Set.Icc left right, expSumSq a ξ t =
    (T + θ * N) * ∑ r, ‖a r‖ ^ 2
  set M := ∑ r, ‖a r‖ ^ 2
  by_cases hM0 : M = 0
  · refine ⟨0, by simpa using hC.le, ?_⟩
    have hzero := coeff_eq_zero_of_sum_norm_sq_eq_zero (by simpa only [M] using hM0)
    simp [expSumSq, expSum, hzero, hM0]
  · have hMpos : 0 < M :=
      lt_of_le_of_ne (Finset.sum_nonneg fun r _ => sq_nonneg _) (Ne.symm hM0)
    have h4 := smoothing_identity a ξ N hN hsep left right T hT hleft_right
    have h6 := herror a ξ N hN hsep left right hleft_right
    set err := ∫ t : ℝ, expSumSq a ξ t * smoothingKernel N left right t
    have hA_eq : ∫ t in Set.Icc left right, expSumSq a ξ t = T * M - err := by
      simpa only [err, M] using h4
    have herr_bd : |err| ≤ C * N * M := by
      simpa only [err, M] using h6
    have hNM : 0 < N * M := mul_pos hN hMpos
    refine ⟨-err / (N * M), ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hNM, div_le_iff₀ hNM]
      simpa only [mul_assoc] using herr_bd
    · rw [hA_eq]
      field_simp [hN.ne', hMpos.ne']
      ring
theorem l2_integral_estimate_exists_norm_sq_ge :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ) (N : ℝ),
    0 < N →
    IsSeparatedFamily (1 / N) ξ →
    ∀ left right : ℝ,
    2 * C * N ≤ right - left →
    ∃ t ∈ Set.Icc left right,
      (∑ r, ‖a r‖ ^ 2) / 2 ≤ ‖∑ r, a r * 𝐞 (ξ r * t)‖ ^ 2 := by
  obtain ⟨C, hC, hestimate⟩ := l2_integral_estimate
  refine ⟨C, hC, ?_⟩
  intro ι _ a ξ N hN hsep left right hlength
  have hlr : left < right := by nlinarith
  obtain ⟨θ, hθ, hint⟩ := hestimate a ξ N hN hsep
    left right (right - left) rfl hlr.le
  let g : ℝ → ℝ := fun t ↦ ‖∑ r, a r * 𝐞 (ξ r * t)‖ ^ 2
  let S : ℝ := ∑ r, ‖a r‖ ^ 2
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ sq_nonneg ‖a r‖
  have hfactor : (right - left) / 2 ≤ right - left + θ * N := by
    have hθlower : -C ≤ θ := neg_le_of_abs_le hθ
    nlinarith
  have hint_lower : (right - left) / 2 * S ≤
      ∫ t in Set.Icc left right, g t := by
    rw [show (∫ t in Set.Icc left right, g t) =
        (right - left + θ * N) * S by
      simpa only [g, S] using hint]
    exact mul_le_mul_of_nonneg_right hfactor hS
  obtain ⟨t, ht, htavg⟩ := exists_eq_interval_average hlr.ne hg.continuousOn
  have ht' : t ∈ Set.Ioo left right := by
    simpa [Set.uIoo_of_le hlr.le] using ht
  refine ⟨t, ⟨ht'.1.le, ht'.2.le⟩, ?_⟩
  rw [show ‖∑ r, a r * 𝐞 (ξ r * t)‖ ^ 2 = g t by rfl, htavg,
    interval_average_eq_div]
  have hset_interval : (∫ x in left..right, g x) =
      ∫ x in Set.Icc left right, g x := by
    rw [intervalIntegral.integral_of_le hlr.le,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hset_interval]
  apply (le_div_iff₀ (sub_pos.mpr hlr)).2
  nlinarith [hint_lower]
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.TrivialBounds -/
section
section
open Filter Topology
open scoped ContDiff FourierTransform NNReal
noncomputable section
namespace Expdb
private structure OscillatoryScaleParameters (δ : ℝ) where
  order : ℕ
  exponent : ℝ
  one_le_order : 1 ≤ order
  exponent_pos : 0 < exponent
  exponent_le : exponent ≤ δ
  exponent_mul_order_succ : exponent * (order + 1 : ℕ) = δ / 2
  one_add_half_le_order_mul : 1 + δ / 2 ≤ (order : ℝ) * δ
private noncomputable def oscillatoryScaleParameters
    {δ : ℝ} (hδ : 0 < δ) : OscillatoryScaleParameters δ := by
  let hs_exists := exists_nat_ge ((1 + δ / 2) / δ)
  let s : ℕ := Classical.choose hs_exists
  have hs : (1 + δ / 2) / δ ≤ s :=
    Classical.choose_spec hs_exists
  have hsone : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    have hs_cast : (s : ℝ) = 0 := by exact_mod_cast hs_eq
    rw [hs_cast] at hs
    have : 0 < (1 + δ / 2) / δ := by positivity
    linarith
  let q : ℝ := δ / (2 * (s + 1 : ℕ))
  have hq : 0 < q := by dsimp [q]; positivity
  have hqδ : q ≤ δ := by
    dsimp [q]
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * ((s : ℝ) + 1))).2
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hqmul : q * (s + 1 : ℕ) = δ / 2 := by
    dsimp [q]
    field_simp
  have hsδ : 1 + δ / 2 ≤ (s : ℝ) * δ :=
    (div_le_iff₀ hδ).1 (by simpa [mul_comm] using hs)
  exact
    { order := s
      exponent := q
      one_le_order := hsone
      exponent_pos := hq
      exponent_le := hqδ
      exponent_mul_order_succ := hqmul
      one_add_half_le_order_mul := hsδ }
private theorem exists_logPhase_sum_norm_sq_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R N : ℝ} {a b : ℕ},
        0 < R → 0 < N → N ≤ a → (b : ℝ) ≤ 2 * N → N ≤ R / (4 * C) →
        ∃ t ∈ Set.Icc R (2 * R),
          ((Finset.Icc a b).card : ℝ) / 2 ≤
            ‖exponentialSumAt Real.log t N a b‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hlarge⟩ := l2_integral_estimate_exists_norm_sq_ge
  refine ⟨C₀, hC₀, ?_⟩
  intro R N a b hR hN ha hb hNR
  let ξ : ↥(Finset.Icc a b) → ℝ := fun n ↦ Real.log ((n : ℝ) / N)
  let coeff : ↥(Finset.Icc a b) → ℂ := fun _ ↦ 1
  have hsep : IsSeparatedFamily (1 / (2 * N)) ξ :=
    log_div_separated hN ha hb
  have hlength : 2 * C₀ * (2 * N) ≤ 2 * R - R := by
    have hCN : N * (4 * C₀) ≤ R :=
      (le_div_iff₀ (by positivity : 0 < 4 * C₀)).1 hNR
    nlinarith
  obtain ⟨t, ht, htlarge⟩ := hlarge coeff ξ (2 * N) (by positivity) hsep
    R (2 * R) hlength
  have hmass : ∑ n, ‖coeff n‖ ^ 2 = ((Finset.Icc a b).card : ℝ) := by
    simp [coeff]
  rw [hmass] at htlarge
  refine ⟨t, ht, ?_⟩
  rw [exponentialSumAt, Finset.sum_subtype (Finset.Icc a b) (fun _ ↦ Iff.rfl)]
  simpa only [expSum, oscillatory, coeff, ξ, one_mul, mul_comm] using htlarge
theorem IsFullIntervalExponentSumBound.half_le
    {α : ℝ≥0} {β : ℝ} (hbound : IsFullIntervalExponentSumBound α β)
    (hα : 0 < α) (hαone : α ≤ 1) : (α : ℝ) / 2 ≤ β := by
  have hαR : 0 < (α : ℝ) := by exact_mod_cast hα
  have hαoneR : (α : ℝ) ≤ 1 := by exact_mod_cast hαone
  obtain ⟨C, hC, hlarge⟩ := exists_logPhase_sum_norm_sq_ge
  let D : ℝ := max (4 * C) 1
  have hD : 1 ≤ D := le_max_right _ _
  have hCD : 4 * C ≤ D := le_max_left _ _
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let n : VariableObject ℕ := fun i ↦ i + 2
  let N : VariableObject ℝ := fun i ↦ n i
  let a : VariableObject ℕ := n
  let b : VariableObject ℕ := fun i ↦ 2 * n i
  let R : VariableObject ℝ := fun i ↦ D * N i ^ (α : ℝ)⁻¹
  have hN (i : ℕ) : 2 ≤ N i := by
    dsimp [N, n]
    exact_mod_cast Nat.le_add_left 2 i
  have hNpos (i : ℕ) : 0 < N i := zero_lt_two.trans_le (hN i)
  have hNtop : Tendsto N atTop atTop := by
    dsimp [N, n]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hinvα : 1 ≤ (α : ℝ)⁻¹ := (one_le_inv₀ hαR).2 hαoneR
  have hNR (i : ℕ) : N i ≤ R i / (4 * C) := by
    have hpow : N i ≤ N i ^ (α : ℝ)⁻¹ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (hN i)) hinvα
    apply (le_div_iff₀ (by positivity : 0 < 4 * C)).2
    dsimp [R]
    calc
      N i * (4 * C) ≤ N i * D := mul_le_mul_of_nonneg_left hCD (hNpos i).le
      _ = D * N i := by ring
      _ ≤ D * N i ^ (α : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow hDpos.le
  have hgood (i : ℕ) : ∃ t ∈ Set.Icc (R i) (2 * R i),
      ((Finset.Icc (a i) (b i)).card : ℝ) / 2 ≤
        ‖exponentialSumAt Real.log t (N i) (a i) (b i)‖ ^ 2 := by
    apply hlarge (mul_pos hDpos (Real.rpow_pos_of_pos (hNpos i) _)) (hNpos i)
    · dsimp [N, a, n]
      norm_num
    · dsimp [N, b, n]
      push_cast
      norm_num
    · exact hNR i
  let T : VariableObject ℝ := fun i ↦ (hgood i).choose
  have hTmem (i : ℕ) : T i ∈ Set.Icc (R i) (2 * R i) := (hgood i).choose_spec.1
  have hTsquare (i : ℕ) : ((Finset.Icc (a i) (b i)).card : ℝ) / 2 ≤
      ‖exponentialSumAt Real.log (T i) (N i) (a i) (b i)‖ ^ 2 :=
    (hgood i).choose_spec.2
  have hTbounds (i : ℕ) : D * N i ^ (α : ℝ)⁻¹ ≤ T i ∧
      T i ≤ 2 * (D * N i ^ (α : ℝ)⁻¹) := by
    simpa only [R] using Set.mem_Icc.mp (hTmem i)
  have hTgt (i : ℕ) : 1 < T i := by
    have hpow : 1 < N i ^ (α : ℝ)⁻¹ :=
      Real.one_lt_rpow (one_lt_two.trans_le (hN i)) (inv_pos.mpr hαR)
    exact hpow.trans_le <| (le_mul_of_one_le_left
      (Real.rpow_nonneg (hNpos i).le _) hD).trans (hTbounds i).1
  have hT : ∀ i, 1 ≤ T i := fun i ↦ (hTgt i).le
  have hRtop : Tendsto R atTop atTop := by
    exact (tendsto_rpow_atTop (inv_pos.mpr hαR)).comp hNtop |>.const_mul_atTop hDpos
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.Eventually.of_forall fun i ↦ (hTmem i).1) hRtop
  have hTunbounded : T.IsUnbounded :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      fun i ↦ zero_le_one.trans (hT i)).2 hTtop
  have hNT : IsPowerAsymptotic N T (α : ℝ) :=
    isPowerAsymptotic_of_between_const_rpow (A := D) (B := 2 * D) hαR
      (zero_lt_one.trans_le hD) (mul_pos (by norm_num) (zero_lt_one.trans_le hD)) hNtop
      (Filter.Eventually.of_forall fun i ↦ by
        simpa only [mul_assoc] using hTbounds i)
  let L : ℝ := (2 * D) ^ ((α : ℝ) / 2)
  have hL : 0 < L := Real.rpow_pos_of_pos (mul_pos (by norm_num) hDpos) _
  have hlower : ∀ᶠ i in atTop,
      (1 / (2 * L)) * T i ^ ((α : ℝ) / 2) ≤
        ‖exponentialSum logPhase T N a b i‖ :=
    Filter.Eventually.of_forall fun i ↦ by
      have hcard : N i ≤ ((Finset.Icc (a i) (b i)).card : ℝ) := by
        have hcardNat : n i ≤ (Finset.Icc (a i) (b i)).card := by
          rw [Nat.card_Icc]
          dsimp [a, b]
          omega
        change ((n i : ℕ) : ℝ) ≤ ((Finset.Icc (a i) (b i)).card : ℝ)
        exact_mod_cast hcardNat
      have hsumSquare : N i / 2 ≤ ‖exponentialSum logPhase T N a b i‖ ^ 2 := by
        calc
          N i / 2 ≤ ((Finset.Icc (a i) (b i)).card : ℝ) / 2 := by gcongr
          _ ≤ ‖exponentialSum logPhase T N a b i‖ ^ 2 := by
            simpa only [exponentialSum_apply, logPhase] using hTsquare i
      have hrootSquare : (N i ^ (1 / 2 : ℝ)) ^ 2 = N i := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (hNpos i).le]
        norm_num
      have hroot : N i ^ (1 / 2 : ℝ) / 2 ≤
          ‖exponentialSum logPhase T N a b i‖ := by
        have hrootNonneg := Real.rpow_nonneg (hNpos i).le (1 / 2 : ℝ)
        have hnormNonneg := norm_nonneg (exponentialSum logPhase T N a b i)
        nlinarith
      have hTpower : T i ^ ((α : ℝ) / 2) ≤ L * N i ^ (1 / 2 : ℝ) := by
        calc
          T i ^ ((α : ℝ) / 2) ≤
              (2 * (D * N i ^ (α : ℝ)⁻¹)) ^ ((α : ℝ) / 2) :=
            Real.rpow_le_rpow (zero_le_one.trans (hT i)) (hTbounds i).2 (by positivity)
          _ = L * N i ^ (1 / 2 : ℝ) := by
            rw [show 2 * (D * N i ^ (α : ℝ)⁻¹) = (2 * D) * N i ^ (α : ℝ)⁻¹ by ring,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg (hNpos i).le _),
              ← Real.rpow_mul (hNpos i).le]
            dsimp [L]
            congr 2
            field_simp [hαR.ne']
      calc
        (1 / (2 * L)) * T i ^ ((α : ℝ) / 2) ≤
            (1 / (2 * L)) * (L * N i ^ (1 / 2 : ℝ)) := by gcongr
        _ = N i ^ (1 / 2 : ℝ) / 2 := by field_simp [hL.ne']
        _ ≤ ‖exponentialSum logPhase T N a b i‖ := hroot
  have hs := hbound N T logPhase (fun i ↦ (hN i).trans' one_le_two)
    hT hTunbounded hNT isModelPhaseFunction_log
  have ha : (fun i ↦ ⌈N i⌉₊) = a := by
    funext i
    simp [N, a]
  have hb : (fun i ↦ ⌊2 * N i⌋₊) = b := by
    funext i
    dsimp [N, b]
    rw [show (2 : ℝ) * (n i : ℝ) = ((2 * n i : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [ha, hb] at hs
  exact exponent_le_of_isPowerBounded_of_eventually_norm_ge_rpow hT hTunbounded
    hs (by positivity) hlower
theorem exponentSumGrowthExponent_nonneg (α : ℝ≥0) :
    0 ≤ exponentSumGrowthExponent α :=
  (isExponentSumBound_exponentSumGrowthExponent α).nonneg
theorem exponentSumGrowthExponent_le_self (α : ℝ≥0) :
    exponentSumGrowthExponent α ≤ (α : ℝ) :=
  exponentSumGrowthExponent_le_iff.mpr (isExponentSumBound_self α)
@[simp] theorem exponentSumGrowthExponent_zero :
    exponentSumGrowthExponent 0 = 0 := by
  apply le_antisymm
  · simpa using exponentSumGrowthExponent_le_self 0
  · exact exponentSumGrowthExponent_nonneg 0
end Expdb
end
end
end

/- ## Expdb.Basic.DerivativeAsymptotics -/
section
section
namespace Expdb
open Filter Topology
open scoped ContDiff
noncomputable section
private theorem const_eq_and_bounded (c : ℝ) :
    Expdb.IsEqUpToInfinitesimal (VariableObject.fixed c) (VariableObject.fixed c) ∧
      VariableObject.IsBounded (VariableObject.fixed c) :=
  ⟨IsEqUpToInfinitesimal.refl _, VariableObject.IsBounded.const c⟩
private theorem mul_eq_and_bounded {u₁ v₁ u₂ v₂ : VariableObject ℝ}
    (h₁ : Expdb.IsEqUpToInfinitesimal (u₁) (v₁) ∧ v₁.IsBounded) (h₂ : Expdb.IsEqUpToInfinitesimal (u₂) (v₂) ∧ v₂.IsBounded) :
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ u₁ i * u₂ i)) ((fun i ↦ v₁ i * v₂ i)) ∧
      VariableObject.IsBounded (fun i ↦ v₁ i * v₂ i) := by
  exact ⟨by simpa only [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal, Pi.sub_apply,
      Pi.mul_apply] using h₁.1.mul h₂.1 h₁.2 h₂.2,
    by simpa only [VariableObject.IsBounded, Pi.mul_apply] using h₁.2.mul h₂.2⟩
private theorem sum_eq_and_bounded {ι : Type*} (s : Finset ι)
    {U V : ι → VariableObject ℝ} (h : ∀ k ∈ s, Expdb.IsEqUpToInfinitesimal (U k) (V k) ∧ (V k).IsBounded) :
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ ∑ k ∈ s, U k i)) ((fun i ↦ ∑ k ∈ s, V k i)) ∧
      VariableObject.IsBounded (fun i ↦ ∑ k ∈ s, V k i) :=
  ⟨IsEqUpToInfinitesimal.sum s fun k hk ↦ (h k hk).1,
    VariableObject.IsBounded.sum s fun k hk ↦ (h k hk).2⟩
private theorem congr_eq_and_bounded {u v u' v' : VariableObject ℝ}
    (h : Expdb.IsEqUpToInfinitesimal (u) (v) ∧ v.IsBounded) (hu : u =ᶠ[atTop] u') (hv : v =ᶠ[atTop] v') :
    Expdb.IsEqUpToInfinitesimal (u') (v') ∧ v'.IsBounded := by
  refine ⟨h.1.congr hu hv, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨C, ?_⟩
  filter_upwards [hC, hv] with i hi hvi
  rwa [← hvi]
def DerivativesClose (f g : ℕ → ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n,
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ iteratedDeriv k (f i) (x i))) ((fun i ↦ iteratedDeriv k (g i) (y i))) ∧
      VariableObject.IsBounded (fun i ↦ iteratedDeriv k (g i) (y i))
def PositiveDerivativesClose (f g : ℕ → ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n →
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ iteratedDeriv k (f i) (x i))) ((fun i ↦ iteratedDeriv k (g i) (y i))) ∧
      VariableObject.IsBounded (fun i ↦ iteratedDeriv k (g i) (y i))
theorem DerivativesClose.of_uniform {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (hconv : ∀ k, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x,
      ‖iteratedDeriv k (f i) x - iteratedDeriv k f₀ x‖ ≤ ε)
    (hbdd : ∀ k, ∃ K, ∀ x, ‖iteratedDeriv k f₀ x‖ ≤ K)
    {p p' : ℕ → ℝ} (hpp : Tendsto (fun i ↦ p i - p' i) atTop (𝓝 0)) (n : ℕ) :
    DerivativesClose f (fun _ ↦ f₀) p p' n := by
  intro k _
  obtain ⟨K, hK⟩ := hbdd k
  obtain ⟨K', hK'⟩ := hbdd (k + 1)
  refine ⟨?_, ⟨K, ?_⟩⟩
  · rw [isEqUpToInfinitesimal_iff_tendsto_sub]
    have h1 : Tendsto (fun i ↦ iteratedDeriv k (f i) (p i) - iteratedDeriv k f₀ (p i))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hconv k (ε / 2) (half_pos hε)] with i hi
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hi _) (half_lt_self hε)
    have hlip : ∀ x y, ‖iteratedDeriv k f₀ x - iteratedDeriv k f₀ y‖ ≤ K' * ‖x - y‖ := by
      intro x y
      exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
        (fun z _ ↦ (hf₀.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _))
          z)
        (fun z _ ↦ by rw [← iteratedDeriv_succ]; exact hK' z) convex_univ trivial trivial
    have h2 : Tendsto (fun i ↦ iteratedDeriv k f₀ (p i) - iteratedDeriv k f₀ (p' i))
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun i ↦ hlip _ _)
      simpa using hpp.norm.const_mul K'
    simpa using h1.add h2
  · exact Eventually.of_forall fun i ↦ hK _
theorem DerivativesClose.of_uniform_bound {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, ∃ K, ∀ᶠ i in atTop, ∀ x, ‖iteratedDeriv k (f i) x‖ ≤ K) :
    DerivativesClose f f z z n := by
  intro k hk
  obtain ⟨K, hK⟩ := h k hk
  exact ⟨IsEqUpToInfinitesimal.refl _, K, hK.mono fun i hi ↦ hi (z i)⟩
theorem DerivativesClose.mono {f g : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {m n : ℕ}
    (h : DerivativesClose f g x y n) (hmn : m ≤ n) : DerivativesClose f g x y m :=
  fun k hk ↦ h k (hk.trans hmn)
theorem DerivativesClose.positiveDerivativesClose {f g : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {n : ℕ}
    (h : DerivativesClose f g x y n) : PositiveDerivativesClose f g x y n :=
  fun k _ hk ↦ h k hk
theorem PositiveDerivativesClose.mono {f g : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {m n : ℕ}
    (h : PositiveDerivativesClose f g x y n) (hmn : m ≤ n) : PositiveDerivativesClose f g x y m :=
  fun k hk1 hk ↦ h k hk1 (hk.trans hmn)
theorem DerivativesClose.shift {f g : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {n : ℕ}
    (h : DerivativesClose f g x y (n + 1)) :
    DerivativesClose (fun i ↦ deriv (f i)) (fun i ↦ deriv (g i)) x y n := by
  intro k hk
  simpa only [← iteratedDeriv_succ'] using h (k + 1) (by omega)
theorem DerivativesClose.unshift {f g : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {n : ℕ}
    (h0 : Expdb.IsEqUpToInfinitesimal ((fun i ↦ f i (x i))) ((fun i ↦ g i (y i))))
    (hb0 : VariableObject.IsBounded (fun i ↦ g i (y i)))
    (h : DerivativesClose (fun i ↦ deriv (f i)) (fun i ↦ deriv (g i)) x y n) :
    DerivativesClose f g x y (n + 1) := by
  intro k hk
  rcases k with _ | k
  · exact ⟨h0, hb0⟩
  · simpa only [iteratedDeriv_succ'] using h k (by omega)
theorem DerivativesClose.mul {f g f' g' : ℕ → ℝ → ℝ} {x y : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hf' : ∀ i, ContDiff ℝ ∞ (f' i)) (hg' : ∀ i, ContDiff ℝ ∞ (g' i))
    (h₁ : DerivativesClose f f' x y n) (h₂ : DerivativesClose g g' x y n) :
    DerivativesClose (fun i z ↦ f i z * g i z) (fun i z ↦ f' i z * g' i z) x y n := by
  intro k hk
  simp only [iteratedDeriv_fun_mul ((hf _).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hg _).contDiffAt.of_le (by exact_mod_cast le_top)), iteratedDeriv_fun_mul
    ((hf' _).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hg' _).contDiffAt.of_le (by exact_mod_cast le_top))]
  apply sum_eq_and_bounded
  intro m hm
  have hm' := Finset.mem_range.1 hm
  exact mul_eq_and_bounded (mul_eq_and_bounded (const_eq_and_bounded _)
    (h₁ m (by omega))) (h₂ (k - m) (by omega))
private theorem iteratedDeriv_succ_comp {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (g ∘ f) x =
      ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
        iteratedDeriv m (deriv g ∘ f) x * iteratedDeriv (j - m + 1) f x := by
  have hd : deriv (g ∘ f) = fun y ↦ (deriv g ∘ f) y * deriv f y := by
    funext y
    exact deriv_comp y ((hg.differentiable (by simp)) _) ((hf.differentiable (by simp)) _)
  rw [iteratedDeriv_succ', hd,
    iteratedDeriv_fun_mul
      (((hg.deriv' (n := ∞)).comp hf).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hf.deriv' (n := ∞)).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← iteratedDeriv_succ']
theorem DerivativesClose.comp {n : ℕ} :
    ∀ {g g' f f' : ℕ → ℝ → ℝ} {x x' : ℕ → ℝ},
    (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, ContDiff ℝ ∞ (g' i)) →
    (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, ContDiff ℝ ∞ (f' i)) →
    DerivativesClose g g' (fun i ↦ f i (x i)) (fun i ↦ f' i (x' i)) n →
    PositiveDerivativesClose f f' x x' n →
    DerivativesClose (fun i ↦ g i ∘ f i) (fun i ↦ g' i ∘ f' i) x x' n := by
  induction n with
  | zero =>
    intro g g' f f' x x' _ _ _ _ hg _ k hk
    obtain rfl : k = 0 := by omega
    simpa using hg 0 le_rfl
  | succ n ih =>
    intro g g' f f' x x' hgs hg's hfs hf's hg hf k hk
    rcases k with _ | j
    · simpa using hg 0 (by omega)
    · have hIH := ih (g := fun i ↦ deriv (g i)) (g' := fun i ↦ deriv (g' i))
        (fun i ↦ (hgs i).deriv' (n := ∞)) (fun i ↦ (hg's i).deriv' (n := ∞))
        hfs hf's hg.shift (hf.mono (by omega))
      simp only [iteratedDeriv_succ_comp (hgs _) (hfs _),
        iteratedDeriv_succ_comp (hg's _) (hf's _)]
      apply sum_eq_and_bounded
      intro m hm
      have hm' := Finset.mem_range.1 hm
      exact mul_eq_and_bounded (mul_eq_and_bounded (const_eq_and_bounded _)
        (hIH m (by omega))) (hf (j - m + 1) (by omega) (by omega))
theorem DerivativesClose.of_mul_eq {u u' a a' b b' : ℕ → ℝ → ℝ} {x x' : ℕ → ℝ} {n : ℕ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hu' : ∀ i, ContDiff ℝ ∞ (u' i))
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (ha' : ∀ i, ContDiff ℝ ∞ (a' i))
    (heq : ∀ i y, u i y * a i y = b i y) (heq' : ∀ i y, u' i y * a' i y = b' i y)
    (haj : DerivativesClose a a' x x' n) (hbj : DerivativesClose b b' x x' n)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ᶠ i in atTop, c ≤ ‖a' i (x' i)‖) :
    DerivativesClose u u' x x' n := by
  have hclose : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ a i (x i))) ((fun i ↦ a' i (x' i))) ∧
      VariableObject.IsBounded (fun i ↦ a' i (x' i))) := by
    simpa using haj 0 (Nat.zero_le _)
  have hainv : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ (a i (x i))⁻¹)) ((fun i ↦ (a' i (x' i))⁻¹)) ∧
      VariableObject.IsBounded (fun i ↦ (a' i (x' i))⁻¹)) :=
    ⟨hclose.1.inv hc hlow, VariableObject.isBounded_inv_of_norm_ge hc hlow⟩
  have ha0 : ∀ᶠ i in atTop, a i (x i) ≠ 0 ∧ a' i (x' i) ≠ 0 := by
    have hsmall : ∀ᶠ i in atTop, ‖a i (x i) - a' i (x' i)‖ ≤ c / 2 :=
      ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).1 hclose.1).norm.eventually
        (Iic_mem_nhds (by simpa using half_pos hc))
    filter_upwards [hsmall, hlow] with i h1 h2
    constructor
    · intro h0
      rw [h0, zero_sub, norm_neg] at h1
      linarith
    · intro h0
      rw [h0, norm_zero] at h2
      linarith
  have hformula : ∀ (v A B : ℝ → ℝ), ContDiff ℝ ∞ v → ContDiff ℝ ∞ A →
      (∀ y, v y * A y = B y) → ∀ k z, A z ≠ 0 →
      iteratedDeriv k v z = (iteratedDeriv k B z -
        ∑ m ∈ Finset.range k, (k.choose m : ℝ) * iteratedDeriv m v z *
          iteratedDeriv (k - m) A z) * (A z)⁻¹ := by
    intro v A B hv hA hvAB k z hz
    have hB : B = fun y ↦ v y * A y := funext fun y ↦ (hvAB y).symm
    rw [hB, iteratedDeriv_fun_mul ((hv).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hA).contDiffAt.of_le (by exact_mod_cast le_top)), Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
    field_simp
    ring
  have key : DerivativesClose u u' x x' n := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hsum := sum_eq_and_bounded (Finset.range k) (fun m hm ↦ by
        have hm' := Finset.mem_range.1 hm
        exact mul_eq_and_bounded (mul_eq_and_bounded (const_eq_and_bounded (k.choose m : ℝ))
          (ih m hm' (by omega))) (haj (k - m) (by omega)))
      have hexpr := mul_eq_and_bounded
        ⟨(hbj k hk).1.sub hsum.1, (hbj k hk).2.sub hsum.2⟩ hainv
      refine congr_eq_and_bounded hexpr ?_ ?_
      · filter_upwards [ha0] with i hi
        exact (hformula (u i) (a i) (b i) (hu i) (ha i) (heq i) k (x i) hi.1).symm
      · filter_upwards [ha0] with i hi
        exact (hformula (u' i) (a' i) (b' i) (hu' i) (ha' i) (heq' i) k (x' i) hi.2).symm
  exact key
theorem DerivativesClose.of_mul_self_eq {s s' h h' : ℕ → ℝ → ℝ} {x x' : ℕ → ℝ} {n : ℕ}
    (hs : ∀ i, ContDiff ℝ ∞ (s i)) (hs' : ∀ i, ContDiff ℝ ∞ (s' i))
    (hpos : ∀ i y, 0 ≤ s i y) (hpos' : ∀ i y, 0 ≤ s' i y)
    (heq : ∀ i y, s i y * s i y = h i y) (heq' : ∀ i y, s' i y * s' i y = h' i y)
    (hhj : DerivativesClose h h' x x' n)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ᶠ i in atTop, c ≤ s' i (x' i)) :
    DerivativesClose s s' x x' n := by
  have hh0 : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ h i (x i))) ((fun i ↦ h' i (x' i))) ∧
      VariableObject.IsBounded (fun i ↦ h' i (x' i))) := by
    simpa using hhj 0 (Nat.zero_le _)
  have h0 : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ s i (x i))) ((fun i ↦ s' i (x' i))) ∧
      VariableObject.IsBounded (fun i ↦ s' i (x' i))) := by
    have hbd : VariableObject.IsBounded (fun i ↦ s' i (x' i)) := by
      obtain ⟨C, hC⟩ := hh0.2
      refine ⟨C + 1, ?_⟩
      filter_upwards [hC] with i hi
      rw [← heq'] at hi
      rw [Real.norm_of_nonneg (hpos' _ _)]
      rw [Real.norm_of_nonneg (mul_self_nonneg _)] at hi
      nlinarith [hpos' i (x' i)]
    refine ⟨?_, hbd⟩
    rw [isEqUpToInfinitesimal_iff_tendsto_sub]
    have hq : IsBoundedUnder (· ≤ ·) atTop
        (fun i ↦ ‖(s i (x i) + s' i (x' i))⁻¹‖) := by
      refine ⟨c⁻¹, ?_⟩
      simp only [eventually_map]
      filter_upwards [hlow] with i hi
      rw [norm_inv, Real.norm_of_nonneg (add_nonneg (hpos _ _) (hpos' _ _))]
      exact inv_anti₀ hc (by linarith [hpos i (x i)])
    have := ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).1 hh0.1).zero_mul_isBoundedUnder_le hq
    refine this.congr' ?_
    filter_upwards [hlow] with i hi
    have hne : s i (x i) + s' i (x' i) ≠ 0 := by linarith [hpos i (x i)]
    rw [← heq, ← heq']
    field_simp
    ring
  have hs0 : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ (2 * s i (x i))⁻¹)) ((fun i ↦ (2 * s' i (x' i))⁻¹)) ∧
      VariableObject.IsBounded (fun i ↦ (2 * s' i (x' i))⁻¹)) := by
    have heq : Expdb.IsEqUpToInfinitesimal ((fun i ↦ 2 * s i (x i))) ((fun i ↦ 2 * s' i (x' i))) := by
      simpa only [IsEqUpToInfinitesimal, VariableObject.IsInfinitesimal, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] using h0.1.const_smul (2 : ℝ)
    have hlow2 : ∀ᶠ i in atTop, 2 * c ≤ ‖2 * s' i (x' i)‖ := by
      filter_upwards [hlow] with i hi
      rw [Real.norm_of_nonneg (by linarith [hpos' i (x' i)])]
      linarith
    exact ⟨heq.inv (by positivity) hlow2,
      VariableObject.isBounded_inv_of_norm_ge (by positivity) hlow2⟩
  have hlowl : ∀ᶠ i in atTop, s i (x i) ≠ 0 := by
    have hsmall : ∀ᶠ i in atTop, ‖s i (x i) - s' i (x' i)‖ ≤ c / 2 :=
      ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).1 h0.1).norm.eventually
        (Iic_mem_nhds (by simpa using half_pos hc))
    filter_upwards [hsmall, hlow] with i h1 h2 h3
    rw [h3, zero_sub, norm_neg, Real.norm_of_nonneg (hpos' _ _)] at h1
    linarith
  have hlowr : ∀ᶠ i in atTop, s' i (x' i) ≠ 0 := by
    filter_upwards [hlow] with i hi h0
    rw [h0] at hi
    linarith
  have hformula : ∀ (v H : ℝ → ℝ), ContDiff ℝ ∞ v → (∀ y, v y * v y = H y) →
      ∀ k z, v z ≠ 0 →
      iteratedDeriv (k + 1) v z = (iteratedDeriv (k + 1) H z -
        ∑ m ∈ Finset.range k, ((k + 1).choose (m + 1) : ℝ) * iteratedDeriv (m + 1) v z *
          iteratedDeriv (k + 1 - (m + 1)) v z) * (2 * v z)⁻¹ := by
    intro v H hv hvH k z hz
    have hH : H = fun y ↦ v y * v y := funext fun y ↦ (hvH y).symm
    rw [hH, iteratedDeriv_fun_mul ((hv).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hv).contDiffAt.of_le (by exact_mod_cast le_top)), Finset.sum_range_succ',
      Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      Nat.choose_zero_right, Nat.sub_zero]
    field_simp
    ring
  have key : DerivativesClose s s' x x' n := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | k
      · simpa using h0
      · have hsum := sum_eq_and_bounded (Finset.range k) (fun m hm ↦ by
          have hm' := Finset.mem_range.1 hm
          exact mul_eq_and_bounded (mul_eq_and_bounded
            (const_eq_and_bounded ((k + 1).choose (m + 1) : ℝ))
            (ih (m + 1) (by omega) (by omega)))
            (ih (k + 1 - (m + 1)) (by omega) (by omega)))
        have hexpr := mul_eq_and_bounded
          ⟨(hhj (k + 1) hk).1.sub hsum.1, (hhj (k + 1) hk).2.sub hsum.2⟩ hs0
        refine congr_eq_and_bounded hexpr ?_ ?_
        · filter_upwards [hlowl] with i hi
          exact (hformula (s i) (h i) (hs i) (heq i) k (x i) hi).symm
        · filter_upwards [hlowr] with i hi
          exact (hformula (s' i) (h' i) (hs' i) (heq' i) k (x' i) hi).symm
  exact key
theorem DerivativesClose.inverse {X X' Y Y' : ℕ → ℝ → ℝ} {x x' : ℕ → ℝ} {n : ℕ}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hX' : ∀ i, ContDiff ℝ ∞ (X' i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hY' : ∀ i, ContDiff ℝ ∞ (Y' i))
    (hinv : ∀ i y, Y i (X i y) = y) (hinv' : ∀ i y, Y' i (X' i y) = y)
    (hYj : DerivativesClose (fun i ↦ deriv (Y i)) (fun i ↦ deriv (Y' i))
      (fun i ↦ X i (x i)) (fun i ↦ X' i (x' i)) n)
    (h0 : Expdb.IsEqUpToInfinitesimal ((fun i ↦ X i (x i))) ((fun i ↦ X' i (x' i))))
    (hb0 : VariableObject.IsBounded (fun i ↦ X' i (x' i)))
    {c : ℝ} (hc : 0 < c) (hlow : ∀ᶠ i in atTop, c ≤ ‖deriv (Y' i) (X' i (x' i))‖) :
    DerivativesClose X X' x x' (n + 1) := by
  have hprod : ∀ (X₀ Y₀ : ℝ → ℝ), ContDiff ℝ ∞ X₀ → ContDiff ℝ ∞ Y₀ →
      (∀ y, Y₀ (X₀ y) = y) → ∀ y, deriv X₀ y * (deriv Y₀ ∘ X₀) y = 1 := by
    intro X₀ Y₀ hX₀ hY₀ hinv₀ y
    have hcomp : deriv (Y₀ ∘ X₀) y = 1 := by
      have : Y₀ ∘ X₀ = id := funext hinv₀
      rw [this, deriv_id]
    rw [deriv_comp y ((hY₀.differentiable (by simp)) _) ((hX₀.differentiable (by simp)) _)]
      at hcomp
    simpa [mul_comm] using hcomp
  have step : ∀ m ≤ n, DerivativesClose X X' x x' m → DerivativesClose X X' x x' (m + 1) := by
    intro m hm hXm
    have hcomp := DerivativesClose.comp (g := fun i ↦ deriv (Y i)) (g' := fun i ↦ deriv (Y' i))
      (fun i ↦ (hY i).deriv' (n := ∞)) (fun i ↦ (hY' i).deriv' (n := ∞))
      hX hX' (hYj.mono hm) hXm.positiveDerivativesClose
    have hu := DerivativesClose.of_mul_eq (u := fun i ↦ deriv (X i)) (u' := fun i ↦ deriv (X' i))
      (b := fun _ _ ↦ 1) (b' := fun _ _ ↦ 1)
      (fun i ↦ (hX i).deriv' (n := ∞)) (fun i ↦ (hX' i).deriv' (n := ∞))
      (fun i ↦ ((hY i).deriv' (n := ∞)).comp (hX i))
      (fun i ↦ ((hY' i).deriv' (n := ∞)).comp (hX' i))
      (fun i y ↦ hprod (X i) (Y i) (hX i) (hY i) (hinv i) y)
      (fun i y ↦ hprod (X' i) (Y' i) (hX' i) (hY' i) (hinv' i) y)
      hcomp (by
        intro k _
        rcases k with _ | k
        · exact const_eq_and_bounded 1
        · simpa [iteratedDeriv_succ'] using const_eq_and_bounded 0) hc hlow
    exact DerivativesClose.unshift h0 hb0 hu
  have : ∀ m ≤ n + 1, DerivativesClose X X' x x' m := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      obtain rfl : k = 0 := by omega
      exact ⟨h0, hb0⟩
    | succ m ih => intro hm; exact step m (by omega) (ih (by omega))
  exact this (n + 1) le_rfl
end
end Expdb
end
end

/- ## Expdb.Mathlib.SmoothExtension

Adapted from `DifferentialGeometry/Analysis/Calculus/SmoothExtension/BorelHalfLine/Basic.lean`
and `DifferentialGeometry/Analysis/Calculus/SmoothExtension/JetGluing/Seam.lean` in
[`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry)
at commit `fd2f07fba4c6c102ba626c59153ad98da8f0d442`, licensed under Apache-2.0
(see the root LICENSE). Applicable upstream NOTICE:

> DifferentialGeometry
> Copyright 2026 The DifferentialGeometry contributors
-/
section
section
namespace Expdb.SmoothExtension
noncomputable section
open Set Filter Topology
open scoped ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private def borelCutoff (s : ℝ) : ℝ := Real.smoothTransition (2 - s ^ 2)
private theorem borelCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n borelCutoff := by
  unfold borelCutoff
  have h : ContDiff ℝ (n : WithTop ℕ∞) (fun s : ℝ => 2 - s ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  exact Real.smoothTransition.contDiff.comp h
private theorem borelCutoff_eq_one {s : ℝ} (hs : s ^ 2 ≤ 1) : borelCutoff s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  linarith
private theorem borelCutoff_eq_zero {s : ℝ} (hs : 2 ≤ s ^ 2) : borelCutoff s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  linarith
private def borelBumpMono (n : ℕ) (s : ℝ) : ℝ := borelCutoff s * s ^ n / (Nat.factorial n : ℝ)
private theorem borelBumpMono_contDiff {N : ℕ∞} (n : ℕ) :
    ContDiff ℝ N (borelBumpMono n) :=
  ((borelCutoff_contDiff.mul ((contDiff_id).pow n)).div_const _)
private theorem borelBumpMono_comp_smul_contDiff {N : ℕ∞} (n : ℕ) (a : ℝ) :
    ContDiff ℝ N (fun s : ℝ => borelBumpMono n (a * s)) :=
  (borelBumpMono_contDiff n).comp (contDiff_const.mul contDiff_id)
private theorem borelBumpMono_support_subset (n : ℕ) :
    Function.support (borelBumpMono n) ⊆ Icc (-2 : ℝ) 2 := by
  intro s hs
  by_contra hmem
  apply hs
  have h2 : (2 : ℝ) ≤ s ^ 2 := by
    rcases not_and_or.1 hmem with h | h
    · have : s < -2 := lt_of_not_ge h
      nlinarith
    · have : (2 : ℝ) < s := lt_of_not_ge h
      nlinarith
  simp [borelBumpMono, borelCutoff_eq_zero h2]
private theorem borelBumpMono_hasCompactSupport (n : ℕ) :
    HasCompactSupport (borelBumpMono n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (borelBumpMono_support_subset n)
private theorem borelBumpMono_deriv_bound (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ k ≤ n, ∀ s : ℝ,
      ‖iteratedDeriv k (borelBumpMono n) s‖ ≤ G := by
  have hbnd : ∀ k, ∃ C : ℝ, ∀ s : ℝ,
      ‖iteratedDeriv k (borelBumpMono n) s‖ ≤ C := by
    intro k
    have hcs : HasCompactSupport (iteratedFDeriv ℝ k (borelBumpMono n)) :=
      (borelBumpMono_hasCompactSupport n).iteratedFDeriv k
    have hcont : Continuous (iteratedFDeriv ℝ k (borelBumpMono n)) :=
      (borelBumpMono_contDiff (N := (⊤ : ℕ∞)) n).continuous_iteratedFDeriv
        (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
    refine ⟨C, fun s => ?_⟩
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC s
  choose C hC using hbnd
  refine ⟨(Finset.range (n + 1)).sup' (by simp) (fun k => max (C k) 0), ?_, ?_⟩
  · exact le_trans (le_max_right _ _)
      (Finset.le_sup' (fun k => max (C k) 0) (by simp : (0 : ℕ) ∈ Finset.range (n + 1)))
  · intro k hk s
    refine le_trans (hC k s) ?_
    refine le_trans (le_max_left (C k) 0) ?_
    exact Finset.le_sup' (fun k => max (C k) 0)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
private def borelScale (c : ℕ → F) (n : ℕ) : ℝ :=
  max 1 (2 ^ n * Classical.choose (borelBumpMono_deriv_bound n) * (1 + ‖c n‖))
omit [NormedSpace ℝ F] in
private theorem one_le_borelScale (c : ℕ → F) (n : ℕ) : 1 ≤ borelScale c n :=
  le_max_left _ _
omit [NormedSpace ℝ F] in
private theorem borelScale_pos (c : ℕ → F) (n : ℕ) : 0 < borelScale c n :=
  lt_of_lt_of_le one_pos (one_le_borelScale c n)
private def borelTerm (c : ℕ → F) (n : ℕ) (t : ℝ) : F :=
  ((borelScale c n)⁻¹ ^ n * borelBumpMono n (borelScale c n * t)) • c n
private theorem borelTerm_contDiff {N : ℕ∞} (c : ℕ → F) (n : ℕ) :
    ContDiff ℝ N (borelTerm c n) := by
  refine ContDiff.smul ?_ contDiff_const
  exact contDiff_const.mul (borelBumpMono_comp_smul_contDiff n (borelScale c n))
private theorem borelTerm_hasCompactSupport (c : ℕ → F) (n : ℕ) :
    HasCompactSupport (borelTerm c n) := by
  apply HasCompactSupport.smul_right
    (f := fun t => (borelScale c n)⁻¹ ^ n * borelBumpMono n (borelScale c n * t))
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-(2 / borelScale c n)) (2 / borelScale c n)) isCompact_Icc
  intro t ht
  by_contra hmem
  apply ht
  have hL0 : 0 < borelScale c n := borelScale_pos c n
  have h2 : 2 ≤ (borelScale c n * t) ^ 2 := by
    rcases not_and_or.1 hmem with h | h
    · have ht' : t < -(2 / borelScale c n) := lt_of_not_ge h
      have hlt : borelScale c n * t < borelScale c n * (-(2 / borelScale c n)) :=
        mul_lt_mul_of_pos_left ht' hL0
      rw [mul_neg, mul_div_cancel₀ _ hL0.ne'] at hlt
      nlinarith
    · have ht' : 2 / borelScale c n < t := lt_of_not_ge h
      have hlt : borelScale c n * (2 / borelScale c n) < borelScale c n * t :=
        mul_lt_mul_of_pos_left ht' hL0
      rw [mul_div_cancel₀ _ hL0.ne'] at hlt
      nlinarith
  simp only [borelBumpMono, borelCutoff_eq_zero h2, zero_mul, zero_div, mul_zero]
private theorem borelTerm_iteratedDeriv_global_bound (c : ℕ → F) (n k : ℕ) :
    ∃ B : ℝ, ∀ t : ℝ, ‖iteratedDeriv k (borelTerm c n) t‖ ≤ B := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ k (borelTerm c n)) :=
    (borelTerm_hasCompactSupport c n).iteratedFDeriv k
  have hcont : Continuous (iteratedFDeriv ℝ k (borelTerm c n)) :=
    (borelTerm_contDiff (N := (⊤ : ℕ∞)) c n).continuous_iteratedFDeriv
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hcont
  refine ⟨B, fun t => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hB t
private theorem borelTerm_iteratedDeriv (c : ℕ → F) (n k : ℕ) (t : ℝ) :
    iteratedDeriv k (borelTerm c n) t =
      ((borelScale c n)⁻¹ ^ n *
        (borelScale c n) ^ k * iteratedDeriv k (borelBumpMono n) (borelScale c n * t))
        • c n := by
  have hcd : ContDiffAt ℝ k (fun s => borelBumpMono n (borelScale c n * s)) t :=
    (borelBumpMono_comp_smul_contDiff (N := (k : ℕ∞)) n (borelScale c n)).contDiffAt
  have hsmul : iteratedDeriv k (borelTerm c n) t =
      (iteratedDeriv k (fun s => (borelScale c n)⁻¹ ^ n *
        borelBumpMono n (borelScale c n * s)) t) • c n :=
    iteratedDeriv_smul_const (contDiff_const.contDiffAt.mul hcd) _
  rw [hsmul]
  congr 1
  have hconst : iteratedDeriv k (fun s => (borelScale c n)⁻¹ ^ n *
      borelBumpMono n (borelScale c n * s)) t =
      (borelScale c n)⁻¹ ^ n •
        iteratedDeriv k (fun s => borelBumpMono n (borelScale c n * s)) t := by
    have := iteratedDeriv_const_smul
      (𝕜 := ℝ) (R := ℝ) (n := k) (x := t)
      (f := fun s => borelBumpMono n (borelScale c n * s)) hcd ((borelScale c n)⁻¹ ^ n)
    simpa only [Pi.smul_apply, smul_eq_mul] using! this
  rw [hconst]
  have hcomp : iteratedDeriv k (fun s => borelBumpMono n (borelScale c n * s)) t =
      (borelScale c n) ^ k • iteratedDeriv k (borelBumpMono n) (borelScale c n * t) := by
    have h := iteratedDeriv_comp_const_smul
      (n := k) (f := borelBumpMono n)
      (borelBumpMono_contDiff (N := (k : ℕ∞)) n) (borelScale c n)
    exact congrFun h t
  rw [hcomp]
  simp only [smul_eq_mul]
  ring
private theorem borelTerm_iteratedDeriv_bound (c : ℕ → F) {n k : ℕ} (hkn : k < n) (t : ℝ) :
    ‖iteratedDeriv k (borelTerm c n) t‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  set G : ℝ := Classical.choose (borelBumpMono_deriv_bound n) with hGdef
  have hGspec := Classical.choose_spec (borelBumpMono_deriv_bound n)
  rw [← hGdef] at hGspec
  obtain ⟨hGnn, hGbound⟩ := hGspec
  set L : ℝ := borelScale c n with hLdef
  have hL1 : 1 ≤ L := one_le_borelScale c n
  have hL0 : 0 < L := borelScale_pos c n
  have hLmax : 2 ^ n * G * (1 + ‖c n‖) ≤ L := le_max_right _ _
  rw [borelTerm_iteratedDeriv, norm_smul]
  have hcn0 : (0 : ℝ) ≤ ‖c n‖ := norm_nonneg _
  have hD : ‖iteratedDeriv k (borelBumpMono n) (L * t)‖ ≤ G :=
    hGbound k (le_of_lt hkn) (L * t)
  have hpow : L⁻¹ ^ n * L ^ k ≤ L⁻¹ := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    have hrw : L ^ n * L⁻¹ = L ^ (n - 1) := by
      have : L ^ n = L ^ (n - 1) * L := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [this, mul_assoc, mul_inv_cancel₀ hL0.ne', mul_one]
    rw [hrw]
    exact pow_le_pow_right₀ hL1 (by omega)
  have hcoeff : ‖L⁻¹ ^ n * L ^ k * iteratedDeriv k (borelBumpMono n) (L * t)‖
      ≤ L⁻¹ * G := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos hL0]
    exact mul_le_mul hpow hD (norm_nonneg _) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hcoeff hcn0) ?_
  rcases eq_or_lt_of_le hGnn with hG0 | hGpos
  · rw [← hG0]
    simp only [mul_zero, zero_mul]
    positivity
  · have hLinv : L⁻¹ ≤ (2 ^ n * G * (1 + ‖c n‖))⁻¹ :=
      inv_anti₀ (by positivity) hLmax
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    have h1cn : (0 : ℝ) < 1 + ‖c n‖ := by positivity
    have hcnle : ‖c n‖ ≤ 1 + ‖c n‖ := by linarith
    calc L⁻¹ * G * ‖c n‖
        ≤ (2 ^ n * G * (1 + ‖c n‖))⁻¹ * G * ‖c n‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLinv hGnn) hcn0
      _ = ‖c n‖ / (2 ^ n * (1 + ‖c n‖)) := by
          field_simp
      _ ≤ (2 : ℝ)⁻¹ ^ n := by
          rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ h2pos]
          calc ‖c n‖ * 2 ^ n ≤ (1 + ‖c n‖) * 2 ^ n :=
                mul_le_mul_of_nonneg_right hcnle h2pos.le
            _ = 2 ^ n * (1 + ‖c n‖) := by ring
private def borelDomBound (c : ℕ → F) (k n : ℕ) : ℝ :=
  if k < n then (2 : ℝ)⁻¹ ^ n
  else Classical.choose (borelTerm_iteratedDeriv_global_bound c n k)
private theorem borelDomBound_summable (c : ℕ → F) (k : ℕ) :
    Summable (borelDomBound c k) := by
  have hgeom : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) := by
    simpa only [one_div] using summable_geometric_two
  refine Summable.congr_cofinite hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [borelDomBound, if_pos hn]
private theorem borelDomBound_bound (c : ℕ → F) (k n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (borelTerm c n) t‖ ≤ borelDomBound c k n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, borelDomBound]
  by_cases hkn : k < n
  · rw [if_pos hkn]
    exact borelTerm_iteratedDeriv_bound c hkn t
  · rw [if_neg hkn]
    exact Classical.choose_spec (borelTerm_iteratedDeriv_global_bound c n k) t
private theorem borelTerm_iteratedDeriv_zero (c : ℕ → F) (n k : ℕ) :
    iteratedDeriv k (borelTerm c n) 0 = (if n = k then (1 : ℝ) else 0) • c n := by
  have hL0 : 0 < borelScale c n := borelScale_pos c n
  have hev : borelTerm c n =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((borelScale c n)⁻¹ ^ n * ((borelScale c n * t) ^ n / (Nat.factorial n : ℝ)))
        • c n := by
    refine eventuallyEq_of_mem (Ioo_mem_nhds (a := -(1 / borelScale c n))
      (b := 1 / borelScale c n) (by simpa using by positivity) (by positivity)) ?_
    intro t ht
    have h1 : (borelScale c n * t) ^ 2 ≤ 1 := by
      rw [mul_pow]
      have htabs : |t| < 1 / borelScale c n := by
        rw [abs_lt]; exact ⟨by simpa using ht.1, ht.2⟩
      have ht2 : t ^ 2 ≤ (1 / borelScale c n) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) htabs.le 2
      calc borelScale c n ^ 2 * t ^ 2
          ≤ borelScale c n ^ 2 * (1 / borelScale c n) ^ 2 :=
            mul_le_mul_of_nonneg_left ht2 (by positivity)
        _ = 1 := by field_simp
    simp only [borelTerm, borelBumpMono, borelCutoff_eq_one h1, one_mul]
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hev]
  have hcd : ContDiffAt ℝ k
      (fun t => (borelScale c n)⁻¹ ^ n * ((borelScale c n * t) ^ n / (Nat.factorial n : ℝ))) 0 := by
    fun_prop
  rw [iteratedDeriv_smul_const hcd]
  have hpow : iteratedDeriv k
      (fun t => (borelScale c n)⁻¹ ^ n * ((borelScale c n * t) ^ n / (Nat.factorial n : ℝ))) 0 =
      if n = k then (1 : ℝ) else 0 := by
    have hfun : (fun t => (borelScale c n)⁻¹ ^ n *
        ((borelScale c n * t) ^ n / (Nat.factorial n : ℝ))) =
        (fun t => ((borelScale c n)⁻¹ ^ n * (borelScale c n) ^ n / (Nat.factorial n : ℝ)) *
          t ^ n) := by
      funext t; rw [mul_pow]; ring
    rw [hfun]
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    have hLn : (borelScale c n)⁻¹ ^ n * borelScale c n ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hL0.ne', one_pow]
    rcases eq_or_ne n k with h | h
    · subst h
      rw [if_pos rfl, if_pos rfl]
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [div_mul_cancel₀ _ hfac, hLn]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
      simp
  rw [hpow]
private theorem borelTerm_bound_of_norm_le_one (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℕ → F), ‖c n‖ ≤ 1 →
      ∀ t : ℝ, ‖iteratedDeriv k (borelTerm c n) t‖ ≤ B := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ k (borelBumpMono n)) :=
    (borelBumpMono_hasCompactSupport n).iteratedFDeriv k
  have hcont := (borelBumpMono_contDiff (N := (⊤ : ℕ∞)) n).continuous_iteratedFDeriv
    (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  obtain ⟨D, hD⟩ := hcs.exists_bound_of_continuous hcont
  let G := Classical.choose (borelBumpMono_deriv_bound n)
  have hG : 0 ≤ G := (Classical.choose_spec (borelBumpMono_deriv_bound n)).1
  let U : ℝ := max 1 (2 ^ n * G * 2)
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨U ^ k * max D 0, by positivity, ?_⟩
  intro c hc t
  have hL : borelScale c n ≤ U := by
    apply max_le hU
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 + ‖c n‖ ≤ 2)
      (by positivity : 0 ≤ 2 ^ n * G)).trans (le_max_right _ _)
  have hL0 := borelScale_pos c n
  have hi : (borelScale c n)⁻¹ ^ n ≤ 1 := by
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_borelScale c n))
  have hd : ‖iteratedDeriv k (borelBumpMono n) (borelScale c n * t)‖ ≤ max D 0 := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hD (borelScale c n * t)).trans (le_max_left _ _)
  rw [borelTerm_iteratedDeriv, norm_smul, norm_mul, norm_mul, norm_pow, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.2 hL0.le), Real.norm_of_nonneg hL0.le]
  calc
    (borelScale c n)⁻¹ ^ n * borelScale c n ^ k *
        ‖iteratedDeriv k (borelBumpMono n) (borelScale c n * t)‖ * ‖c n‖
      ≤ 1 * U ^ k * max D 0 * 1 := by
        gcongr
    _ = _ := by ring
private theorem exists_contDiff_iteratedDeriv_eq_with_bound [CompleteSpace F] (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → F), (∀ n ≤ P, ‖c n‖ ≤ 1) →
      ∃ h : ℝ → F, ContDiff ℝ ∞ h ∧ (∀ k, iteratedDeriv k h 0 = c k) ∧
        ∀ k ≤ P, ∀ t, ‖iteratedDeriv k h t‖ ≤ C := by
  choose B hBnonneg hB using (borelTerm_bound_of_norm_le_one (F := F))
  let v (k n : ℕ) : ℝ := if n ≤ P then B n k else (2 : ℝ)⁻¹ ^ n
  have hvnonneg (k n : ℕ) : 0 ≤ v k n := by
    dsimp [v]
    split_ifs
    · exact hBnonneg n k
    · positivity
  have hvs (k : ℕ) : Summable (v k) := by
    refine Summable.congr_cofinite summable_geometric_two ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop P] with n hn
    simp [v, not_le.mpr hn]
  let C := ∑ k ∈ Finset.range (P + 1), ∑' n, v k n
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => tsum_nonneg (hvnonneg k))
  refine ⟨C, hC, ?_⟩
  intro c hc
  let h : ℝ → F := fun t => ∑' n, borelTerm c n t
  have hh : ContDiff ℝ ∞ h :=
    contDiff_tsum (N := (⊤ : ℕ∞)) (v := borelDomBound c)
      (fun n => borelTerm_contDiff c n)
      (fun k _ => borelDomBound_summable c k)
      (fun k n t _ => borelDomBound_bound c k n t)
  have hderiv (k : ℕ) (t : ℝ) :
      iteratedDeriv k h t = ∑' n, iteratedDeriv k (borelTerm c n) t := by
    have hFD := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (v := borelDomBound c)
      (fun n => borelTerm_contDiff c n)
      (fun k _ => borelDomBound_summable c k)
      (fun k n t _ => borelDomBound_bound c k n t)
      (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞)) t
    change iteratedDeriv k (fun t => ∑' n, borelTerm c n t) t = _
    rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply, hFD,
      ← LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) F).symm.toContinuousLinearEquiv.map_tsum]
    congr 1
  refine ⟨h, hh, ?_, ?_⟩
  · intro k
    rw [hderiv, tsum_congr (fun n => borelTerm_iteratedDeriv_zero c n k)]
    rw [tsum_eq_single k (fun n hn => by rw [if_neg hn, zero_smul])]
    rw [if_pos rfl, one_smul]
  · intro k hk t
    have hbound (n : ℕ) : ‖iteratedDeriv k (borelTerm c n) t‖ ≤ v k n := by
      dsimp [v]
      split_ifs with hn
      · exact hB n k c (hc n hn) t
      · exact borelTerm_iteratedDeriv_bound c (by omega) t
    have hnorms : Summable (fun n => ‖iteratedDeriv k (borelTerm c n) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hvs k)
    rw [hderiv]
    exact ((norm_tsum_le_tsum_norm hnorms).trans
      (hnorms.tsum_le_tsum hbound (hvs k))).trans
        (Finset.single_le_sum (fun j _ => tsum_nonneg (hvnonneg j))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
theorem exists_contDiff_iteratedDeriv_eq_with_small_bound [CompleteSpace F] (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ (c : ℕ → F),
      (∀ n ≤ P, ‖c n‖ ≤ δ) →
      ∃ h : ℝ → F, ContDiff ℝ ∞ h ∧ (∀ k, iteratedDeriv k h 0 = c k) ∧
        ∀ k ≤ P, ∀ t, ‖iteratedDeriv k h t‖ ≤ C * δ := by
  obtain ⟨C, hC, hrealize⟩ := exists_contDiff_iteratedDeriv_eq_with_bound (F := F) P
  refine ⟨C, hC, ?_⟩
  intro δ hδ c hc
  obtain ⟨h, hh, hjets, hbound⟩ := hrealize (fun n => δ⁻¹ • c n) (by
    intro n hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
    calc
      δ⁻¹ * ‖c n‖ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left (hc n hn) (by positivity)
      _ = 1 := inv_mul_cancel₀ hδ.ne')
  refine ⟨fun t => δ • h t, contDiff_const.smul hh, ?_, ?_⟩
  · intro k
    rw [iteratedDeriv_fun_const_smul_field, hjets, smul_smul, mul_inv_cancel₀ hδ.ne',
      one_smul]
  · intro k hk t
    rw [iteratedDeriv_fun_const_smul_field, norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (hbound k hk t) hδ.le).trans_eq (mul_comm _ _)
theorem contDiffOn_Icc_ite_of_jet_match {fL fR : ℝ → F} {a b x₀ : ℝ} (ha : a < x₀) (hb : x₀ < b)
    (hL : ContDiffOn ℝ ∞ fL (Icc a x₀)) (hR : ContDiffOn ℝ ∞ fR (Icc x₀ b))
    (hjet : ∀ n : ℕ, iteratedDerivWithin n fL (Icc a x₀) x₀
      = iteratedDerivWithin n fR (Icc x₀ b) x₀) :
    ContDiffOn ℝ ∞ (fun t => if t ≤ x₀ then fL t else fR t) (Icc a b) := by
  set f : ℝ → F := fun t => if t ≤ x₀ then fL t else fR t with hf_def
  set pL : ℝ → FormalMultilinearSeries ℝ ℝ F := ftaylorSeriesWithin ℝ fL (Icc a x₀) with hpL_def
  set pR : ℝ → FormalMultilinearSeries ℝ ℝ F := ftaylorSeriesWithin ℝ fR (Icc x₀ b) with hpR_def
  set p : ℝ → FormalMultilinearSeries ℝ ℝ F :=
    fun t => if t ≤ x₀ then pL t else pR t with hp_def
  have hTL : HasFTaylorSeriesUpToOn ∞ fL pL (Icc a x₀) :=
    hL.ftaylorSeriesWithin (uniqueDiffOn_Icc ha)
  have hTR : HasFTaylorSeriesUpToOn ∞ fR pR (Icc x₀ b) :=
    hR.ftaylorSeriesWithin (uniqueDiffOn_Icc hb)
  have hjetF : ∀ n : ℕ, pL x₀ n = pR x₀ n := by
    intro n
    have heL := congrFun (iteratedFDerivWithin_eq_equiv_comp (𝕜 := ℝ) (n := n) (f := fL)
      (s := Icc a x₀)) x₀
    have heR := congrFun (iteratedFDerivWithin_eq_equiv_comp (𝕜 := ℝ) (n := n) (f := fR)
      (s := Icc x₀ b)) x₀
    simp only [Function.comp_apply] at heL heR
    have hLR : iteratedFDerivWithin ℝ n fL (Icc a x₀) x₀
        = iteratedFDerivWithin ℝ n fR (Icc x₀ b) x₀ := by
      rw [heL, heR, hjet n]
    simpa only [hpL_def, hpR_def, ftaylorSeriesWithin] using hLR
  have hEqL : ∀ m : ℕ, Set.EqOn (fun y => p y m) (fun y => pL y m) (Icc a x₀) := by
    intro m y hy
    simp only [hp_def, if_pos hy.2]
  have hEqR : ∀ m : ℕ, Set.EqOn (fun y => p y m) (fun y => pR y m) (Icc x₀ b) := by
    intro m y hy
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · subst hy0
      simp only [hp_def, if_pos (le_refl x₀), hjetF]
    · simp only [hp_def, if_neg (not_le.mpr hy0)]
  have hzero : ∀ x ∈ Icc a b, (p x 0).curry0 = f x := by
    intro x hx
    by_cases hx' : x ≤ x₀
    · have hval : (pL x 0).curry0 = fL x := hTL.zero_eq x ⟨hx.1, hx'⟩
      simp only [hp_def, hf_def, if_pos hx', hval]
    · have hx'' : x₀ ≤ x := le_of_lt (not_le.mp hx')
      have hval : (pR x 0).curry0 = fR x := hTR.zero_eq x ⟨hx'', hx.2⟩
      simp only [hp_def, hf_def, if_neg hx', hval]
  have hm_lt : ∀ m : ℕ, (m : WithTop ℕ∞) < ∞ := fun m => by
    exact_mod_cast (Nat.cast_lt.mpr m.lt_succ_self).trans_le le_top
  have hderiv : ∀ m : ℕ, ∀ x ∈ Icc a b,
      HasFDerivWithinAt (fun y => p y m) (p x m.succ).curryLeft (Icc a b) x := by
    intro m x hx
    have hpL_succ : ∀ y : ℝ, y ≤ x₀ → p y m.succ = pL y m.succ := fun y hy => by
      simp only [hp_def, if_pos hy]
    have hpR_succ : ∀ y : ℝ, x₀ ≤ y → p y m.succ = pR y m.succ := by
      intro y hy
      rcases eq_or_lt_of_le hy with hy0 | hy0
      · subst hy0; simp only [hp_def, if_pos (le_refl x₀), hjetF]
      · simp only [hp_def, if_neg (not_le.mpr hy0)]
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have hdL : HasFDerivWithinAt (fun y => pL y m) (pL x m.succ).curryLeft (Icc a x₀) x :=
        hTL.fderivWithin m (hm_lt m) x ⟨hx.1, hlt.le⟩
      have hmem : Icc a x₀ ∈ 𝓝[Icc a b] x :=
        mem_of_superset
          (inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)) self_mem_nhdsWithin)
          (fun y hy => ⟨hy.2.1, hy.1.le⟩)
      have hdL' : HasFDerivWithinAt (fun y => pL y m) (pL x m.succ).curryLeft (Icc a b) x :=
        hdL.mono_of_mem_nhdsWithin hmem
      have hee : (fun y => p y m) =ᶠ[𝓝[Icc a b] x] (fun y => pL y m) :=
        eventuallyEq_iff_exists_mem.mpr ⟨Icc a x₀, hmem, fun y hy => hEqL m hy⟩
      have hfd : HasFDerivWithinAt (fun y => p y m) (pL x m.succ).curryLeft (Icc a b) x :=
        hdL'.congr_of_eventuallyEq hee (hEqL m ⟨hx.1, hlt.le⟩)
      rw [hpL_succ x hlt.le]
      exact hfd
    · subst x
      have hdL0 : HasFDerivWithinAt (fun y => pL y m) (pL x₀ m.succ).curryLeft (Icc a x₀) x₀ :=
        hTL.fderivWithin m (hm_lt m) x₀ ⟨ha.le, le_refl x₀⟩
      have hdL0' : HasFDerivWithinAt (fun y => p y m) (pL x₀ m.succ).curryLeft (Icc a x₀) x₀ :=
        hdL0.congr (hEqL m) (hEqL m ⟨ha.le, le_refl x₀⟩)
      have hdR0 : HasFDerivWithinAt (fun y => pR y m) (pR x₀ m.succ).curryLeft (Icc x₀ b) x₀ :=
        hTR.fderivWithin m (hm_lt m) x₀ ⟨le_refl x₀, hb.le⟩
      have hdR0' : HasFDerivWithinAt (fun y => p y m) (pL x₀ m.succ).curryLeft (Icc x₀ b) x₀ := by
        have hval : (pR x₀ m.succ).curryLeft = (pL x₀ m.succ).curryLeft := by rw [hjetF]
        rw [← hval]
        exact hdR0.congr (hEqR m) (hEqR m ⟨le_refl x₀, hb.le⟩)
      have hunion : HasFDerivWithinAt (fun y => p y m) (pL x₀ m.succ).curryLeft
          (Icc a x₀ ∪ Icc x₀ b) x₀ := hdL0'.union hdR0'
      rw [Set.Icc_union_Icc_eq_Icc ha.le hb.le] at hunion
      rw [hpL_succ x₀ (le_refl x₀)]
      exact hunion
    · have hdR : HasFDerivWithinAt (fun y => pR y m) (pR x m.succ).curryLeft (Icc x₀ b) x :=
        hTR.fderivWithin m (hm_lt m) x ⟨hgt.le, hx.2⟩
      have hmem : Icc x₀ b ∈ 𝓝[Icc a b] x :=
        mem_of_superset
          (inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)) self_mem_nhdsWithin)
          (fun y hy => ⟨hy.1.le, hy.2.2⟩)
      have hdR' : HasFDerivWithinAt (fun y => pR y m) (pR x m.succ).curryLeft (Icc a b) x :=
        hdR.mono_of_mem_nhdsWithin hmem
      have hee : (fun y => p y m) =ᶠ[𝓝[Icc a b] x] (fun y => pR y m) :=
        eventuallyEq_iff_exists_mem.mpr ⟨Icc x₀ b, hmem, fun y hy => hEqR m hy⟩
      have hfd : HasFDerivWithinAt (fun y => p y m) (pR x m.succ).curryLeft (Icc a b) x :=
        hdR'.congr_of_eventuallyEq hee (hEqR m ⟨hgt.le, hx.2⟩)
      rw [hpR_succ x hgt.le]
      exact hfd
  have hTaylor : HasFTaylorSeriesUpToOn ∞ f p (Icc a b) :=
    (hasFTaylorSeriesUpToOn_top_iff' (le_refl _)).mpr ⟨hzero, hderiv⟩
  exact hTaylor.contDiffOn
theorem exists_contDiffOn_Icc_extension_with_bound (P : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ ∞ f (Icc 1 2) →
      (∀ k ≤ P, ∀ x ∈ Icc 1 2, ‖iteratedDerivWithin k f (Icc 1 2) x‖ ≤ δ) →
      ∀ l u : ℝ, l < 1 → 2 < u →
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc l u) ∧ EqOn g f (Icc 1 2) ∧
        ∀ k ≤ P, ∀ x ∈ Icc l u, ‖iteratedDerivWithin k g (Icc l u) x‖ ≤ C * δ := by
  obtain ⟨C, hC, hrealize⟩ :=
    exists_contDiff_iteratedDeriv_eq_with_small_bound (F := ℝ) P
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro δ hδ f hf hbound l u hl hu
  obtain ⟨L, hL, hLj, hLb⟩ := hrealize δ hδ
    (fun k => iteratedDerivWithin k f (Icc 1 2) 1)
    (fun k hk => hbound k hk 1 (by norm_num))
  obtain ⟨R, hR, hRj, hRb⟩ := hrealize δ hδ
    (fun k => iteratedDerivWithin k f (Icc 1 2) 2)
    (fun k hk => hbound k hk 2 (by norm_num))
  let fL : ℝ → ℝ := fun x => L (x - 1)
  let fR : ℝ → ℝ := fun x => R (x - 2)
  have hfL : ContDiff ℝ ∞ fL := hL.comp (contDiff_id.sub contDiff_const)
  have hfR : ContDiff ℝ ∞ fR := hR.comp (contDiff_id.sub contDiff_const)
  have hLderiv (k : ℕ) (x : ℝ) : iteratedDeriv k fL x = iteratedDeriv k L (x - 1) :=
    congrFun (iteratedDeriv_comp_sub_const k L 1) x
  have hRderiv (k : ℕ) (x : ℝ) : iteratedDeriv k fR x = iteratedDeriv k R (x - 2) :=
    congrFun (iteratedDeriv_comp_sub_const k R 2) x
  have hLzero : fL 1 = f 1 := by
    simpa [fL, iteratedDeriv_zero, iteratedDerivWithin_zero] using hLj 0
  have hRzero : fR 2 = f 2 := by
    simpa [fR, iteratedDeriv_zero, iteratedDerivWithin_zero] using hRj 0
  let g₁ : ℝ → ℝ := fun x => if x ≤ 1 then fL x else f x
  have hg₁ : ContDiffOn ℝ ∞ g₁ (Icc l 2) := by
    apply contDiffOn_Icc_ite_of_jet_match hl (by norm_num)
      hfL.contDiffOn hf
    intro k
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hl)
      (hfL.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
        ⟨hl.le, le_rfl⟩, hLderiv, sub_self, hLj]
  have hg₁eq : EqOn g₁ f (Icc 1 2) := by
    intro x hx
    dsimp [g₁]
    split_ifs with h
    · have : x = 1 := le_antisymm h hx.1
      subst x
      exact hLzero
    · rfl
  have hsub : Icc 1 2 ⊆ Icc l 2 := fun x hx => ⟨hl.le.trans hx.1, hx.2⟩
  let g : ℝ → ℝ := fun x => if x ≤ 2 then g₁ x else fR x
  have hg : ContDiffOn ℝ ∞ g (Icc l u) := by
    apply contDiffOn_Icc_ite_of_jet_match (by linarith) hu
      hg₁ hfR.contDiffOn
    intro k
    rw [iteratedDerivWithin_eq_of_restriction hsub (uniqueDiffOn_Icc (by norm_num))
      (uniqueDiffOn_Icc (by linarith)) hg₁ hg₁eq (by norm_num) k]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
      (hfR.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
        ⟨le_rfl, hu.le⟩, hRderiv, sub_self, hRj]
  have hgeq : EqOn g f (Icc 1 2) := by
    intro x hx
    exact (if_pos hx.2).trans (hg₁eq hx)
  have hgLeq : EqOn g fL (Icc l 1) := by
    intro x hx
    dsimp [g, g₁]
    rw [if_pos (hx.2.trans (by norm_num)), if_pos hx.2]
  have hgReq : EqOn g fR (Icc 2 u) := by
    intro x hx
    dsimp [g]
    split_ifs with h
    · have : x = 2 := le_antisymm h hx.1
      subst x
      exact (hg₁eq (by norm_num)).trans hRzero.symm
    · rfl
  have hJ : UniqueDiffOn ℝ (Icc l u) := uniqueDiffOn_Icc (by linarith)
  have hleftSub : Icc l 1 ⊆ Icc l u := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have hrightSub : Icc 2 u ⊆ Icc l u := fun y hy => ⟨by linarith [hy.1], hy.2⟩
  have hmiddleSub : Icc 1 2 ⊆ Icc l u :=
    fun y hy => ⟨hl.le.trans hy.1, hy.2.trans hu.le⟩
  refine ⟨g, hg, hgeq, ?_⟩
  intro k hk x hx
  by_cases hleft : x ≤ 1
  · have hxL : x ∈ Icc l 1 := ⟨hx.1, hleft⟩
    rw [iteratedDerivWithin_eq_of_restriction
      hleftSub
      (uniqueDiffOn_Icc hl) hJ hg hgLeq hxL k,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hl)
        (hfL.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt hxL, hLderiv]
    exact (hLb k hk _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le)
  · by_cases hright : 2 ≤ x
    · have hxR : x ∈ Icc 2 u := ⟨hright, hx.2⟩
      rw [iteratedDerivWithin_eq_of_restriction
        hrightSub
        (uniqueDiffOn_Icc hu) hJ hg hgReq hxR k,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
          (hfR.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt hxR, hRderiv]
      exact (hRb k hk _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le)
    · have hxF : x ∈ Icc 1 2 := ⟨(lt_of_not_ge hleft).le, (lt_of_not_ge hright).le⟩
      rw [iteratedDerivWithin_eq_of_restriction
        hmiddleSub
        (uniqueDiffOn_Icc (by norm_num)) hJ hg hgeq hxF k]
      exact (hbound k hk x hxF).trans (by
        simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) hδ.le)
theorem contDiff_mul_of_tsupport {χ g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiffOn ℝ ∞ g U) (hsupp : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ χ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
  · have hnot : x ∉ tsupport χ := fun h ↦ hx (hsupp h)
    have hzero : (fun y ↦ χ y * g y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hnot)] with y hy
      simp [show χ y = 0 from hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
theorem exists_contDiff_eqOn_Icc (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Icc (l / 2) (2 * u))) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ EqOn G g (Icc l u) := by
  let χ : ContDiffBump ((l + u) / 2 : ℝ) :=
    ⟨(u - l) / 2 + l / 8, (u - l) / 2 + l / 4, by linarith, by linarith⟩
  let G : ℝ → ℝ := fun x => χ x * g x
  have hsupport : tsupport (χ : ℝ → ℝ) ⊆ Ioo (l / 2) (2 * u) := by
    intro x hx
    rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -((u - l) / 2 + l / 4) ≤ x - (l + u) / 2 ∧
      x - (l + u) / 2 ≤ (u - l) / 2 + l / 4 at hx
    constructor <;> linarith [hx.1, hx.2]
  have hG : ContDiff ℝ ∞ G :=
    contDiff_mul_of_tsupport isOpen_Ioo χ.contDiff
      (hg.mono Ioo_subset_Icc_self) hsupport
  refine ⟨G, hG, ?_⟩
  intro x hx
  have hχ : χ x = 1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((u - l) / 2 + l / 8) ≤ x - (l + u) / 2 ∧
      x - (l + u) / 2 ≤ (u - l) / 2 + l / 8
    constructor <;> linarith [hx.1, hx.2]
  simp [G, hχ]
end
end Expdb.SmoothExtension
end
end

/- ## Expdb.ExponentialSums.PhaseExtension -/
section
section
namespace Expdb
open Set
open scoped ContDiff Topology
noncomputable section
private def modelPhasePrimitive (σ : ℝ) (x : ℝ) : ℝ :=
  if σ = 1 then Real.log x else x ^ (1 - σ) / (1 - σ)
private theorem hasDerivAt_modelPhasePrimitive (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (modelPhasePrimitive σ) (modelPhase σ x) x := by
  change HasDerivAt (fun y => if σ = 1 then Real.log y else y ^ (1 - σ) / (1 - σ))
    (modelPhase σ x) x
  by_cases hσ : σ = 1
  · subst σ
    simpa [modelPhasePrimitive, modelPhase, Real.rpow_neg_one] using Real.hasDerivAt_log hx.ne'
  · have h := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx.ne')).div_const (1 - σ)
    have hd : (1 - σ) * x ^ (1 - σ - 1) / (1 - σ) = x ^ (-σ) := by
      have hs : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
      rw [show 1 - σ - 1 = -σ by ring, mul_div_cancel_left₀ _ hs]
    simpa only [modelPhasePrimitive, if_neg hσ, modelPhase, hd] using h
private theorem contDiffOn_modelPhasePrimitive (σ : ℝ) {s : Set ℝ}
    (hs : ∀ x ∈ s, 0 < x) : ContDiffOn ℝ ∞ (modelPhasePrimitive σ) s := by
  intro x hx
  change ContDiffWithinAt ℝ ∞
    (fun y => if σ = 1 then Real.log y else y ^ (1 - σ) / (1 - σ)) s x
  by_cases hσ : σ = 1
  · simp only [hσ]
    exact (Real.contDiffAt_log.mpr (hs x hx).ne').contDiffWithinAt
  · simp only [if_neg hσ]
    exact ((Real.contDiffAt_rpow_const_of_ne (hs x hx).ne').div_const _).contDiffWithinAt
private theorem iteratedDerivWithin_modelPhasePrimitive (σ c : ℝ) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hpos : ∀ x ∈ s, 0 < x) (p : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin (p + 1) (fun y ↦ c + modelPhasePrimitive σ y) s x =
      iteratedDerivWithin p (modelPhase σ) s x := by
  rw [iteratedDerivWithin_const_add (by omega), iteratedDerivWithin_succ']
  apply iteratedDerivWithin_congr (s := s) _ hx
  intro y hy
  exact (hasDerivAt_modelPhasePrimitive σ (hpos y hy)).hasDerivWithinAt.derivWithin
    (hs.uniqueDiffWithinAt hy)
theorem exists_approximateModelPhase_extension (P : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ (σ : ℝ) (F : ℝ → ℝ),
      IsApproximateModelPhaseFunction F σ P δ →
      ∀ l u : ℝ, 0 < l → l < 1 → 2 < u →
      ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Icc l u) ∧ EqOn G F phaseInterval ∧
        ∀ p ≤ P, ∀ x ∈ Icc l u,
          ‖iteratedDerivWithin (p + 1) G (Icc l u) x -
            iteratedDerivWithin p (modelPhase σ) (Icc l u) x‖ ≤ C * δ := by
  obtain ⟨C, hC, hextend⟩ := SmoothExtension.exists_contDiffOn_Icc_extension_with_bound (P + 1)
  refine ⟨C, hC, ?_⟩
  intro δ hδ σ F hF l u hl0 hl hu
  have hpos : ∀ x ∈ phaseInterval, 0 < x := fun x hx => zero_lt_one.trans_le hx.1
  have hQ := contDiffOn_modelPhasePrimitive σ hpos
  let c : ℝ := F 1 - modelPhasePrimitive σ 1
  let Q : ℝ → ℝ := fun x => c + modelPhasePrimitive σ x
  let f : ℝ → ℝ := fun x => F x - Q x
  have hQc : ContDiffOn ℝ ∞ Q phaseInterval := contDiffOn_const.add hQ
  have hf : ContDiffOn ℝ ∞ f phaseInterval := hF.1.sub hQc
  have hf0 : f 1 = 0 := by dsimp [f, Q, c]; ring
  have herror (p : ℕ) {x : ℝ} (hx : x ∈ phaseInterval) :
      iteratedDerivWithin (p + 1) f phaseInterval x = modelPhaseErrorAt F σ p x := by
    change iteratedDerivWithin (p + 1) (F - Q) phaseInterval x = _
    rw [iteratedDerivWithin_sub hx uniqueDiffOn_phaseInterval
      ((hF.1.of_le (by exact_mod_cast (le_top : ((p + 1) : ℕ∞) ≤ ⊤))) x hx)
      ((hQc.of_le (by exact_mod_cast (le_top : ((p + 1) : ℕ∞) ≤ ⊤))) x hx)]
    change iteratedDerivWithin (p + 1) F phaseInterval x -
      iteratedDerivWithin (p + 1) (fun x => c + modelPhasePrimitive σ x) phaseInterval x = _
    rw [iteratedDerivWithin_modelPhasePrimitive σ c uniqueDiffOn_phaseInterval hpos p hx]
    rfl
  have hfirst : ∀ x ∈ phaseInterval, ‖derivWithin f phaseInterval x‖ ≤ δ := by
    intro x hx
    have h := hF.2 0 (by omega) ⟨x, hx⟩
    rw [← herror 0 hx] at h
    simpa only [Nat.zero_add, iteratedDerivWithin_one] using h
  have hb : ∀ k ≤ P + 1, ∀ x ∈ phaseInterval,
      ‖iteratedDerivWithin k f phaseInterval x‖ ≤ δ := by
    intro k hk x hx
    cases k with
    | zero =>
      have h := (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_derivWithin_le
        (hf.differentiableOn (by simp)) hfirst
        (show (1 : ℝ) ∈ phaseInterval by norm_num [phaseInterval]) hx
      have hnorm : ‖x - 1‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.2 hx.1)]
        linarith [hx.2]
      simp only [hf0, sub_zero] at h
      exact h.trans (by simpa using mul_le_mul_of_nonneg_left hnorm hδ.le)
    | succ p =>
      rw [herror p hx]
      exact hF.2 p (by omega) ⟨x, hx⟩
  obtain ⟨g, hg, hgeq, hgb⟩ := hextend δ hδ f hf hb l u hl hu
  let G : ℝ → ℝ := fun x => g x + Q x
  have hposJ : ∀ x ∈ Icc l u, 0 < x := fun x hx => hl0.trans_le hx.1
  have hQJ : ContDiffOn ℝ ∞ Q (Icc l u) :=
    contDiffOn_const.add (contDiffOn_modelPhasePrimitive σ hposJ)
  refine ⟨G, hg.add hQJ, ?_, ?_⟩
  · intro x hx
    dsimp [G]
    rw [hgeq hx]
    dsimp [f]
    ring
  · intro p hp x hx
    have hJ := uniqueDiffOn_Icc (show l < u by linarith)
    rw [iteratedDerivWithin_fun_add hx hJ
      ((hg.of_le (by exact_mod_cast (le_top : ((p + 1) : ℕ∞) ≤ ⊤))) x hx)
      ((hQJ.of_le (by exact_mod_cast (le_top : ((p + 1) : ℕ∞) ≤ ⊤))) x hx)]
    change ‖iteratedDerivWithin (p + 1) g (Icc l u) x +
      iteratedDerivWithin (p + 1) (fun x => c + modelPhasePrimitive σ x) (Icc l u) x - _‖ ≤ _
    rw [iteratedDerivWithin_modelPhasePrimitive σ c hJ hposJ p hx, add_sub_cancel_right]
    exact hgb (p + 1) (by omega) x hx
theorem exists_global_approximateModelPhase_extension (P : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ σ : ℝ, ∀ F : ℝ → ℝ,
      IsApproximateModelPhaseFunction F σ P δ →
      ∀ l u : ℝ, 0 < l → l < 1 → 2 < u →
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ EqOn G F phaseInterval ∧
        ∀ p ≤ P, ∀ x ∈ Icc l u,
          ‖iteratedDeriv (p + 1) G x - iteratedDeriv p (modelPhase σ) x‖ ≤ C * δ := by
  obtain ⟨C, hC, hext⟩ := exists_approximateModelPhase_extension P
  refine ⟨C, hC, ?_⟩
  intro δ hδ σ F hF l u hl0 hl hu
  have hlu : l < u := by linarith
  obtain ⟨g, hg, heq, hb⟩ := hext δ hδ σ F hF (l / 2) (2 * u)
    (by positivity) (by linarith) (by linarith)
  obtain ⟨G, hG, hGg⟩ := SmoothExtension.exists_contDiff_eqOn_Icc l u hl0 hlu g hg
  have hJ : UniqueDiffOn ℝ (Icc l u) := uniqueDiffOn_Icc hlu
  have hK : UniqueDiffOn ℝ (Icc (l / 2) (2 * u)) := uniqueDiffOn_Icc (by linarith)
  have hJK : Icc l u ⊆ Icc (l / 2) (2 * u) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hmodel : ContDiffOn ℝ ∞ (modelPhase σ) (Icc (l / 2) (2 * u)) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (show 0 < x by linarith
      [hx.1]))).contDiffWithinAt
  refine ⟨G, hG, ?_, ?_⟩
  · intro x hx
    exact (hGg ⟨hl.le.trans hx.1, hx.2.trans hu.le⟩).trans (heq hx)
  · intro p hp x hx
    have hphase := iteratedDerivWithin_eq_of_restriction hJK hJ hK hg hGg.symm hx (p + 1)
    have hreference := iteratedDerivWithin_eq_of_restriction hJK hJ hK hmodel
      (fun _ _ => rfl) hx p
    have hGa : ContDiffAt ℝ (p + 1) G x := hG.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p + 1))
    have hma : ContDiffAt ℝ p (modelPhase σ) x :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hl0.trans_le hx.1))
    rw [iteratedDerivWithin_eq_iteratedDeriv hJ hGa hx] at hphase
    rw [iteratedDerivWithin_eq_iteratedDeriv hJ hma hx] at hreference
    rw [← hphase, ← hreference]
    exact hb p hp x (hJK hx)
end
end Expdb
end
end

/- ## Expdb.Mathlib.InverseFunction -/
section
section
namespace Expdb
open Filter Topology
open scoped ContDiff
noncomputable section
theorem mul_abs_sub_le_abs_sub_of_le_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (h : ∀ x, c ≤ deriv f x) (a b : ℝ) : c * |a - b| ≤ |f a - f b| := by
  rcases le_total a b with hab | hab
  · have := mul_sub_le_image_sub_of_le_deriv hf h hab
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab), abs_sub_comm]
    exact this.trans (le_abs_self _)
  · have := mul_sub_le_image_sub_of_le_deriv hf h hab
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact this.trans (le_abs_self _)
theorem exists_smooth_inverse_of_le_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : 0 < c) (h : ∀ x, c ≤ deriv f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hmono : StrictMono f :=
    strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le hc (h x)
  have htop : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (f 0)
        (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := mul_sub_le_image_sub_of_le_deriv hd h hx
    simp only [sub_zero, id] at this ⊢
    linarith
  have hbot : Tendsto f atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left atBot (f 0)
        (tendsto_id.const_mul_atBot hc))
    filter_upwards [eventually_le_atBot 0] with x hx
    have := mul_sub_le_image_sub_of_le_deriv hd h hx
    simp only [zero_sub, id] at this ⊢
    linarith
  have hsurj : Function.Surjective f := hd.continuous.surjective htop hbot
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hmono hsurj
  let E : ℝ ≃ₜ ℝ := e.toHomeomorph
  have hE : (E : ℝ → ℝ) = f := rfl
  have hsmooth : ContDiff ℝ ∞ (E.symm : ℝ → ℝ) := by
    apply E.contDiff_symm_deriv (f' := deriv f)
    · exact fun x ↦ (lt_of_lt_of_le hc (h x)).ne'
    · exact fun x ↦ (hd x).hasDerivAt
    · exact hf
  refine ⟨E.symm, hsmooth, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact E.symm_apply_apply x
  · exact E.apply_symm_apply y
theorem exists_smooth_inverse_of_deriv_le_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : 0 < c) (h : ∀ x, deriv f x ≤ -c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  have hneg : ∀ x, c ≤ deriv (fun y ↦ -f y) x := by
    intro x
    rw [deriv.fun_neg]
    linarith [h x]
  obtain ⟨g, hg, hgf, hfg⟩ := exists_smooth_inverse_of_le_deriv hf.neg hc hneg
  refine ⟨fun y ↦ g (-y), hg.comp contDiff_neg, fun x ↦ ?_, fun y ↦ ?_⟩
  · simpa using hgf x
  · have := hfg (-y)
    linarith
private theorem abs_inverse_sub_le {f g : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c ≤ deriv f x) (hfg : ∀ y, f (g y) = y) (y y' : ℝ) :
    |g y - g y'| ≤ |y - y'| / c := by
  have := mul_abs_sub_le_abs_sub_of_le_deriv hf h (g y) (g y')
  rw [hfg, hfg] at this
  rw [le_div_iff₀ hc]
  linarith
theorem abs_inverse_sub_le_of_neg {f g : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (hc : 0 < c) (h : ∀ x, deriv f x ≤ -c) (hfg : ∀ y, f (g y) = y) (y y' : ℝ) :
    |g y - g y'| ≤ |y - y'| / c := by
  have hneg : ∀ x, c ≤ deriv (fun y ↦ -f y) x := by
    intro x
    rw [deriv.fun_neg]
    linarith [h x]
  have := abs_inverse_sub_le (f := fun y ↦ -f y) (g := fun y ↦ g (-y)) hf.neg hc hneg
    (fun y ↦ by simp [hfg]) (-y) (-y')
  rw [show -y - -y' = -(y - y') by ring, abs_neg] at this
  simpa using this
end
end Expdb
end
end

/- ## Expdb.Mathlib.QuadraticNormalization -/
section
section
namespace Expdb
open MeasureTheory
open scoped ContDiff Topology
noncomputable section
def phaseQuadraticFactor (F : ℝ → ℝ) (v x : ℝ) : ℝ :=
  2 * ∫ t : ℝ in 0..1, (1 - t) * iteratedDeriv 2 F (v + t * (x - v))
theorem phase_sub_tangent_eq_quadraticFactor (F : ℝ → ℝ) (v x : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (v + t * (x - v))) :
    F x - F v - deriv F v * (x - v) =
      (x - v) ^ 2 * phaseQuadraticFactor F v x / 2 := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv
    (n := 1) (x := v) (y := x - v) hF
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_zero,
    iteratedDeriv_one, smul_eq_mul, one_mul, Nat.reduceAdd] at h
  rw [show v + (x - v) = x by ring] at h
  have he : (∫ t : ℝ in 0..1,
      (1 - t) * ((x - v) ^ 2 * iteratedDeriv 2 F (v + t * (x - v)))) =
      (x - v) ^ 2 * ∫ t : ℝ in 0..1,
        (1 - t) * iteratedDeriv 2 F (v + t * (x - v)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [he] at h
  dsimp [phaseQuadraticFactor]
  linarith
private theorem integral_one_sub : (∫ t : ℝ in 0..1, 1 - t) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (g := fun t : ℝ => t) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  norm_num
@[simp] theorem phaseQuadraticFactor_self (F : ℝ → ℝ) (v : ℝ) :
    phaseQuadraticFactor F v v = iteratedDeriv 2 F v := by
  simp only [phaseQuadraticFactor, sub_self, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const]
  rw [integral_one_sub]
  ring
theorem phaseQuadraticFactor_bounds (F : ℝ → ℝ) (v x : ℝ) {c C : ℝ}
    (hcontinuous : ContinuousOn (fun t : ℝ => iteratedDeriv 2 F (v + t * (x - v)))
      (Set.Icc 0 1))
    (hlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ iteratedDeriv 2 F (v + t * (x - v)))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 F (v + t * (x - v)) ≤ C) :
    c ≤ phaseQuadraticFactor F v x ∧ phaseQuadraticFactor F v x ≤ C := by
  have hi : IntervalIntegrable
      (fun t : ℝ => (1 - t) * iteratedDeriv 2 F (v + t * (x - v))) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => (1 - t) *
        iteratedDeriv 2 F (v + t * (x - v))) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn.mul hcontinuous
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hc
  have hconst (a : ℝ) : (∫ t : ℝ in 0..1, (1 - t) * a) = a / 2 := by
    rw [intervalIntegral.integral_mul_const]
    rw [integral_one_sub]
    ring
  have hl := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * c)).intervalIntegrable 0 1) hi
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (sub_nonneg.2 ht.2))
  have hu := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num) hi
    ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * C)).intervalIntegrable 0 1)
    (fun t ht => mul_le_mul_of_nonneg_left (hupper t ht) (sub_nonneg.2 ht.2))
  rw [hconst] at hl hu
  dsimp [phaseQuadraticFactor]
  constructor <;> linarith
private theorem hasDerivAt_average {f f' : ℝ → ℝ → ℝ} (x : ℝ)
    (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ x t, HasDerivAt (fun y => f y t) (f' x t) x) :
    HasDerivAt (fun y => ∫ t : ℝ in 0..1, f y t)
      (∫ t : ℝ in 0..1, f' x t) x := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Set.Icc (x - 1) (x + 1))).prod
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).bddAbove_image
    (hf'.norm.continuousOn : ContinuousOn
      (fun p : ℝ × ℝ => ‖f' p.1 p.2‖)
      (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc 0 1))
  have hm (y : ℝ) : Continuous (f y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hm' : Continuous (f' x) :=
    hf'.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ∀ y ∈ Set.Ioo (x - 1) (x + 1), ‖f' y t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y hy
    have hp : (y, t) ∈ Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨hy.1.le, hy.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
    exact hB (Set.mem_image_of_mem (fun p : ℝ × ℝ => ‖f' p.1 p.2‖) hp)
  have hd' : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ∀ y ∈ Set.Ioo (x - 1) (x + 1), HasDerivAt (fun z => f z t) (f' y t) y :=
    Filter.Eventually.of_forall (fun t y _ => hd y t)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (bound := fun _ => B)
    (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
    (Filter.Eventually.of_forall (fun y => (hm y).aestronglyMeasurable))
    ((hm x).intervalIntegrable 0 1).1 hm'.aestronglyMeasurable hb
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 1).1 hd'
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hi.2
theorem hasDerivAt_phaseQuadraticFactor (F : ℝ → ℝ) (v x : ℝ)
    (hF : ContDiff ℝ 3 F) :
    HasDerivAt (phaseQuadraticFactor F v)
      (2 * ∫ t : ℝ in 0..1,
        (1 - t) * t * iteratedDeriv 3 F (v + t * (x - v))) x := by
  have h₂ := hF.continuous_iteratedDeriv 2 (by norm_num)
  have h₃ := hF.continuous_iteratedDeriv 3 le_rfl
  have hd₂ := hF.differentiable_iteratedDeriv 2 (by norm_num)
  have hd (y t : ℝ) : HasDerivAt
      (fun z : ℝ => (1 - t) * iteratedDeriv 2 F (v + t * (z - v)))
      ((1 - t) * t * iteratedDeriv 3 F (v + t * (y - v))) y := by
    have he : HasDerivAt (fun z : ℝ => v + t * (z - v)) t y := by
      convert! (((hasDerivAt_id y).sub_const v).const_mul t).const_add v using 1
      ring
    have hh := ((hd₂ _).hasDerivAt.comp y he).const_mul (1 - t)
    rw [← iteratedDeriv_succ] at hh
    convert! hh using 1
    ring
  exact (hasDerivAt_average x (by fun_prop) (by fun_prop) hd).const_mul 2
private def quadraticFactorJet (F : ℝ → ℝ) (v : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  2 * ∫ t : ℝ in 0..1,
    (1 - t) * t ^ j * iteratedDeriv (j + 2) F (v + t * (x - v))
private theorem hasDerivAt_quadraticFactorJet (F : ℝ → ℝ) (v x : ℝ) (j : ℕ)
    (hF : ContDiff ℝ ∞ F) :
    HasDerivAt (quadraticFactorJet F v j) (quadraticFactorJet F v (j + 1) x) x := by
  have h₂ := hF.continuous_iteratedDeriv (j + 2)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have h₃ := hF.continuous_iteratedDeriv (j + 3)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hd₂ := (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (j + 2 +
    1))).differentiable_iteratedDeriv'
    (j + 2)
  have hd (y t : ℝ) : HasDerivAt
      (fun z : ℝ => (1 - t) * t ^ j * iteratedDeriv (j + 2) F (v + t * (z - v)))
      ((1 - t) * t ^ (j + 1) * iteratedDeriv (j + 3) F (v + t * (y - v))) y := by
    have he : HasDerivAt (fun z : ℝ => v + t * (z - v)) t y := by
      convert! (((hasDerivAt_id y).sub_const v).const_mul t).const_add v using 1
      ring
    have hh := ((hd₂ _).hasDerivAt.comp y he).const_mul ((1 - t) * t ^ j)
    rw [← iteratedDeriv_succ] at hh
    convert! hh using 1
    simp only [pow_succ, Nat.add_assoc]
    ring
  simpa only [quadraticFactorJet, show j + 1 + 2 = j + 3 by omega] using!
    (hasDerivAt_average x (by fun_prop) (by fun_prop) hd).const_mul 2
private theorem iteratedDeriv_quadraticFactorJet (F : ℝ → ℝ) (v : ℝ)
    (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    iteratedDeriv j (phaseQuadraticFactor F v) = quadraticFactorJet F v j := by
  induction j with
  | zero =>
    funext x
    simp [quadraticFactorJet, phaseQuadraticFactor]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_quadraticFactorJet F v x j hF).deriv
theorem iteratedDeriv_phaseQuadraticFactor (F : ℝ → ℝ) (v x : ℝ) (j : ℕ)
    (hF : ContDiff ℝ ∞ F) :
    iteratedDeriv j (phaseQuadraticFactor F v) x =
      2 * ∫ t : ℝ in 0..1,
        (1 - t) * t ^ j * iteratedDeriv (j + 2) F (v + t * (x - v)) := by
  rw [iteratedDeriv_quadraticFactorJet F v hF j]
  rfl
theorem contDiff_phaseQuadraticFactor (F : ℝ → ℝ) (v : ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (phaseQuadraticFactor F v) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro j _
    rw [iteratedDeriv_quadraticFactorJet F v hF j]
    exact continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_quadraticFactorJet F v x j hF).continuousAt)
  · intro j _
    rw [iteratedDeriv_quadraticFactorJet F v hF j]
    exact fun x => (hasDerivAt_quadraticFactorJet F v x j hF).differentiableAt
def phaseQuadraticCoordinate (F : ℝ → ℝ) (v x : ℝ) : ℝ :=
  (x - v) * Real.sqrt (-phaseQuadraticFactor F v x)
@[simp] theorem phaseQuadraticCoordinate_self (F : ℝ → ℝ) (v : ℝ) :
    phaseQuadraticCoordinate F v v = 0 := by
  simp [phaseQuadraticCoordinate]
theorem phase_sub_tangent_eq_neg_coordinate_sq (F : ℝ → ℝ) (v x : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (v + t * (x - v)))
    (hq : phaseQuadraticFactor F v x ≤ 0) :
    F x - F v - deriv F v * (x - v) =
      -(phaseQuadraticCoordinate F v x) ^ 2 / 2 := by
  rw [phase_sub_tangent_eq_quadraticFactor F v x hF]
  simp only [phaseQuadraticCoordinate, mul_pow,
    Real.sq_sqrt (neg_nonneg.mpr hq)]
  ring
theorem contDiffOn_phaseQuadraticCoordinate (F : ℝ → ℝ) (v : ℝ) {s : Set ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hq : ∀ x ∈ s, phaseQuadraticFactor F v x < 0) :
    ContDiffOn ℝ ∞ (phaseQuadraticCoordinate F v) s := by
  exact (contDiff_id.sub contDiff_const).contDiffOn.mul
    ((contDiff_phaseQuadraticFactor F v hF).neg.contDiffOn.sqrt
      (fun x hx => ne_of_gt (neg_pos.mpr (hq x hx))))
theorem hasDerivAt_phaseQuadraticCoordinate (F : ℝ → ℝ) (v x : ℝ)
    (hF : ContDiff ℝ 3 F) (hq : phaseQuadraticFactor F v x < 0) :
    HasDerivAt (phaseQuadraticCoordinate F v)
      (Real.sqrt (-phaseQuadraticFactor F v x) -
        (x - v) * (2 * ∫ t : ℝ in 0..1,
          (1 - t) * t * iteratedDeriv 3 F (v + t * (x - v))) /
          (2 * Real.sqrt (-phaseQuadraticFactor F v x))) x := by
  have hs := (hasDerivAt_phaseQuadraticFactor F v x hF).neg.sqrt
    (ne_of_gt (neg_pos.mpr hq))
  convert! ((hasDerivAt_id x).sub_const v).mul hs using 1
  simp only [Pi.neg_apply, id_eq]
  ring
theorem hasDerivAt_phaseQuadraticCoordinate_self (F : ℝ → ℝ) (v : ℝ)
    (hF : ContDiff ℝ 3 F) (hcurvature : iteratedDeriv 2 F v < 0) :
    HasDerivAt (phaseQuadraticCoordinate F v) (Real.sqrt (-iteratedDeriv 2 F v)) v := by
  simpa only [phaseQuadraticFactor_self, sub_self, zero_mul, zero_div, sub_zero] using
    hasDerivAt_phaseQuadraticCoordinate F v v hF
      (by simpa only [phaseQuadraticFactor_self] using hcurvature)
theorem phaseQuadraticCoordinate_mul_deriv (F : ℝ → ℝ) (v x : ℝ)
    (hF : ContDiff ℝ 3 F) (hq : phaseQuadraticFactor F v x < 0) :
    phaseQuadraticCoordinate F v x * deriv (phaseQuadraticCoordinate F v) x =
      -(deriv F x - deriv F v) := by
  have hd := hasDerivAt_phaseQuadraticCoordinate F v x hF hq
  have he : (fun y => -(phaseQuadraticCoordinate F v y) ^ 2 / 2) =ᶠ[𝓝 x]
      (fun y => F y - F v - deriv F v * (y - v)) := by
    have hn := (hasDerivAt_phaseQuadraticFactor F v x hF).continuousAt.eventually_lt_const hq
    filter_upwards [hn] with y hy
    exact (phase_sub_tangent_eq_neg_coordinate_sq F v y
      (fun _ _ => (hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt) hy.le).symm
  have ht := ((hF.differentiable (by norm_num) x).hasDerivAt).sub_const (F v)
  have ht' := ht.sub (((hasDerivAt_id x).sub_const v).const_mul (deriv F v))
  have hn := ((hd.pow 2).neg.div_const 2).congr_of_eventuallyEq he.symm
  have hu := hn.unique ht'
  rw [hd.deriv] at ⊢
  simp only [mul_one] at hu
  nlinarith
theorem phaseQuadraticCoordinate_deriv_lower (F : ℝ → ℝ) (v : ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hv : v ∈ s) {c C : ℝ} (hc : 0 < c)
    (hF : ContDiff ℝ 3 F)
    (hlower : ∀ x ∈ s, -C ≤ iteratedDeriv 2 F x)
    (hupper : ∀ x ∈ s, iteratedDeriv 2 F x ≤ -c)
    (x : ℝ) (hx : x ∈ s) :
    c / Real.sqrt C ≤ deriv (phaseQuadraticCoordinate F v) x := by
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : v + t * (x - v) ∈ s :=
    hs.add_smul_sub_mem hv hx ht
  have hcont := hF.continuous_iteratedDeriv 2 (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hcontseg : ContinuousOn (fun t : ℝ => iteratedDeriv 2 F (v + t * (x - v)))
      (Set.Icc 0 1) := (hcont.comp (by fun_prop)).continuousOn
  obtain ⟨hqlo, hqhi⟩ := phaseQuadraticFactor_bounds F v x hcontseg
    (fun t ht => hlower _ (hseg t ht)) (fun t ht => hupper _ (hseg t ht))
  have hq : phaseQuadraticFactor F v x < 0 := lt_of_le_of_lt hqhi (neg_neg_of_pos hc)
  have hC : 0 < C := by linarith [hlower v hv, hupper v hv]
  have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsqc := Real.sq_sqrt hc.le
  have hsqq := Real.sq_sqrt (show 0 ≤ -phaseQuadraticFactor F v x by linarith)
  have hj := phaseQuadraticCoordinate_mul_deriv F v x hF hq
  have hdx := hF.differentiable_iteratedDeriv 1 (by norm_num : (1 : ℕ∞ω) < 3)
  have hdy : Continuous (deriv F) := by simpa only [iteratedDeriv_one] using hdx.continuous
  have hddy : Differentiable ℝ (deriv F) := by simpa only [iteratedDeriv_one] using hdx
  have hm (a : ℝ) (ha : a ∈ s) (b : ℝ) (hb : b ∈ s) (hab : a ≤ b) :
      deriv F b - deriv F a ≤ -c * (b - a) := by
    apply hs.image_sub_le_mul_sub_of_deriv_le hdy.continuousOn hddy.differentiableOn
      (fun y hy => ?_) a ha b hb hab
    simpa only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one] using
      hupper y (interior_subset hy)
  have hroot := Real.sqrt_le_sqrt (show -phaseQuadraticFactor F v x ≤ C by linarith)
  have hrootpos : 0 < Real.sqrt (-phaseQuadraticFactor F v x) :=
    Real.sqrt_pos.mpr (neg_pos.mpr hq)
  by_cases he : x = v
  · subst x
    rw [(hasDerivAt_phaseQuadraticCoordinate_self F v hF
      (lt_of_le_of_lt (hupper v hv) (neg_neg_of_pos hc))).deriv]
    apply (div_le_iff₀ hsqrtC).mpr
    have hs := Real.sqrt_le_sqrt (show c ≤ -iteratedDeriv 2 F v by linarith [hupper v hv])
    have hsC := Real.sqrt_le_sqrt (show c ≤ C by linarith [hlower v hv, hupper v hv])
    nlinarith [Real.sqrt_nonneg c, Real.sqrt_nonneg (-iteratedDeriv 2 F v)]
  · have hxv : x < v ∨ v < x := lt_or_gt_of_ne he
    rcases hxv with hlt | hgt
    · have hg := hm x hx v hv hlt.le
      have hy : phaseQuadraticCoordinate F v x < 0 := by
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hrootpos
      have hp : 0 < deriv (phaseQuadraticCoordinate F v) x := by
        nlinarith
      apply (div_le_iff₀ hsqrtC).mpr
      dsimp [phaseQuadraticCoordinate] at hj
      nlinarith [mul_le_mul_of_nonneg_right hroot hp.le]
    · have hg := hm v hv x hx hgt.le
      have hy : 0 < phaseQuadraticCoordinate F v x := by
        exact mul_pos (sub_pos.mpr hgt) hrootpos
      have hp : 0 < deriv (phaseQuadraticCoordinate F v) x := by
        nlinarith
      apply (div_le_iff₀ hsqrtC).mpr
      dsimp [phaseQuadraticCoordinate] at hj
      nlinarith [mul_le_mul_of_nonneg_right hroot hp.le]
theorem norm_iteratedDeriv_phaseQuadraticFactor_le (F : ℝ → ℝ) (v x : ℝ) (j : ℕ)
    (hF : ContDiff ℝ ∞ F) {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv (j + 2) F (v + t * (x - v))‖ ≤ C) :
    ‖iteratedDeriv j (phaseQuadraticFactor F v) x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 (by norm_num))
  rw [iteratedDeriv_phaseQuadraticFactor F v x j hF, norm_mul, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖(1 - t) * t ^ j * iteratedDeriv (j + 2) F (v + t * (x - v))‖ ≤ (1 - t) * C := by
    apply Filter.Eventually.of_forall
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg (pow_nonneg ht.1.le _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
    exact (mul_le_mul_of_nonneg_left (hbound t ht') (pow_nonneg ht.1.le _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) hC)
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (by norm_num : (0 : ℝ) ≤ 1) hb
    ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * C)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, integral_one_sub] at hi
  linarith
theorem phaseQuadraticFactor_mem {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ}
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c) (v x : ℝ) :
    -C ≤ phaseQuadraticFactor H v x ∧ phaseQuadraticFactor H v x ≤ -c :=
  phaseQuadraticFactor_bounds H v x
    ((hH.continuous_iteratedDeriv 2 (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
      (by fun_prop)).continuousOn
    (fun _ _ ↦ (hcurv _).1) (fun _ _ ↦ (hcurv _).2)
theorem contDiff_phaseQuadraticCoordinate {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ}
    (hc : 0 < c) (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    (v : ℝ) : ContDiff ℝ ∞ (phaseQuadraticCoordinate H v) :=
  contDiffOn_univ.1 (contDiffOn_phaseQuadraticCoordinate H v hH
    (fun x _ ↦ (phaseQuadraticFactor_mem hH hcurv v x).2.trans_lt (by linarith)))
theorem le_deriv_phaseQuadraticCoordinate {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ}
    (hc : 0 < c) (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    (v x : ℝ) : c / Real.sqrt C ≤ deriv (phaseQuadraticCoordinate H v) x :=
  phaseQuadraticCoordinate_deriv_lower H v convex_univ (Set.mem_univ v) hc
    (hH.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)) (fun x _ ↦ (hcurv x).1) (fun x
      _ ↦ (hcurv x).2)
    x (Set.mem_univ x)
def quadInverse (H : ℝ → ℝ) (v : ℝ) : ℝ → ℝ :=
  Function.invFun (phaseQuadraticCoordinate H v)
theorem quadInverse_spec {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c) (v : ℝ) :
    ContDiff ℝ ∞ (quadInverse H v) ∧
      (∀ y, phaseQuadraticCoordinate H v (quadInverse H v y) = y) ∧
      (∀ x, quadInverse H v (phaseQuadraticCoordinate H v x) = x) := by
  have hC : 0 < C := by linarith [(hcurv 0).1, (hcurv 0).2]
  obtain ⟨g, hg, hgY, hYg⟩ := exists_smooth_inverse_of_le_deriv
    (contDiff_phaseQuadraticCoordinate hH hc hcurv v) (div_pos hc (Real.sqrt_pos.2 hC))
    (le_deriv_phaseQuadraticCoordinate hH hc hcurv v)
  have heq : quadInverse H v = g :=
    Function.invFun_eq_of_injective_of_rightInverse
      (show Function.LeftInverse g _ from hgY).injective hYg
  rw [heq]
  exact ⟨hg, hYg, hgY⟩
theorem abs_phaseQuadraticCoordinate_le {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ}
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c) (v x : ℝ) :
    |phaseQuadraticCoordinate H v x| ≤ |x - v| * Real.sqrt C := by
  have hq := phaseQuadraticFactor_mem hH hcurv v x
  rw [phaseQuadraticCoordinate, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg _)
end
end Expdb
end
end

/- ## Expdb.Mathlib.StationaryPhase

Adapted from `lean/OAI/Dynamics/ThreeTorus/StationaryPhase.lean` and
`lean/OAI/MeasureTheory/Falconer/Fourier/SchwartzFourierMomentBounds.lean` in
[OpenAI Math](https://github.com/openai/math) at commit
`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`, licensed under Apache-2.0 (see the root LICENSE).
-/
section
section
namespace Expdb.StationaryPhase
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real ContDiff ComplexConjugate
private theorem quadratic_gaussian_pairing (f : 𝓢(ℝ, ℂ)) {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      (1 / b ^ (1 / 2 : ℂ)) * (∫ ξ : ℝ, (𝓕⁻ f) ξ *
        Complex.exp (-Real.pi / b * ξ ^ 2)) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (-Real.pi * b * x ^ 2)) := by
    have hb' : 0 < ((Real.pi : ℂ) * b).re := by
      simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos Real.pi_pos hb
    simpa only [neg_mul, mul_zero, zero_mul, add_zero] using
      integrable_cexp_quadratic hb' 0 0
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
      (𝓕⁻ f).integrable hi
  have hinv : (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) = (f : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have h' : (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      ∫ x : ℝ, (𝓕⁻ f) x * (𝓕 fun y : ℝ => Complex.exp (-Real.pi * b * y ^ 2)) x := by
    rw [flip_innerₗ] at h
    change (∫ x : ℝ, (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x •
      Complex.exp (-Real.pi * b * x ^ 2)) = _ at h
    simpa only [hinv, smul_eq_mul] using! h
  rw [h', fourier_gaussian_pi hb, ← integral_const_mul]
  congr 1
  ext x
  ring
private theorem norm_quadratic_exp_le_one {b : ℂ} (hb : 0 ≤ b.re) (x : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * b * x ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2).re = -Real.pi * b.re * x ^ 2 := by
    simp [mul_re, mul_im, pow_two]
  rw [he]
  have := mul_nonneg (mul_nonneg Real.pi_pos.le hb) (sq_nonneg x)
  linarith
private theorem quadratic_boundary_pairing (f : 𝓢(ℝ, ℂ)) {b : ℂ}
    (hb : 0 ≤ b.re) (hbslit : b ∈ Complex.slitPlane) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      (1 / b ^ (1 / 2 : ℂ)) * (∫ ξ : ℝ, (𝓕⁻ f) ξ *
        Complex.exp (-Real.pi / b * ξ ^ 2)) := by
  have hb0 : b ≠ 0 := Complex.slitPlane_ne_zero hbslit
  have hparam : Tendsto (fun ε : ℝ => b + (ε : ℂ)) (𝓝[>] 0) (𝓝 b) := by
    have hcast : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using hcast.const_add b
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hre : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (b + (ε : ℂ)).re := by
    filter_upwards [heps] with ε hε
    simp only [add_re, ofReal_re]
    linarith
  have hleft : Tendsto (fun ε : ℝ => ∫ x : ℝ,
      f x * Complex.exp (-Real.pi * (b + (ε : ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      ?_ ?_ f.integrable.norm ?_
    · exact Eventually.of_forall (fun ε => by apply Continuous.aestronglyMeasurable; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_quadratic_exp_le_one hε.le x)
        (norm_nonneg (f x))).trans_eq (mul_one _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((hparam.const_mul _).mul_const _).cexp)
  have hintegral : Tendsto (fun ε : ℝ => ∫ x : ℝ,
      (𝓕⁻ f) x * Complex.exp (-Real.pi / (b + (ε : ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, (𝓕⁻ f) x * Complex.exp (-Real.pi / b * x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖(𝓕⁻ f) x‖)
      ?_ ?_ (𝓕⁻ f).integrable.norm ?_
    · exact Eventually.of_forall (fun ε => by apply Continuous.aestronglyMeasurable; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [norm_mul, div_eq_mul_inv]
      have hb' : 0 ≤ (b + (ε : ℂ))⁻¹.re := by
        rw [Complex.inv_re]
        exact div_nonneg hε.le (Complex.normSq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (norm_quadratic_exp_le_one hb' x)
        (norm_nonneg ((𝓕⁻ f) x))).trans_eq (mul_one _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.div hparam hb0).mul_const _).cexp)
  have hpow : Tendsto (fun ε : ℝ => 1 / (b + (ε : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (1 / b ^ (1 / 2 : ℂ))) := by
    apply tendsto_const_nhds.div
    · exact (continuousAt_cpow_const hbslit).tendsto.comp hparam
    · exact cpow_ne_zero_iff.mpr (Or.inl hb0)
  have hr := hpow.mul hintegral
  have hright := hr.congr' (hre.mono (fun ε hε => (quadratic_gaussian_pairing f hε).symm))
  exact tendsto_nhds_unique hleft hright
private theorem cpow_pos_mul {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((t : ℂ) * z) ^ w = (t : ℂ) ^ w * z ^ w := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr ht.ne') hz),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul ht hz,
    ← Complex.ofReal_log ht.le, add_mul, Complex.exp_add]
private theorem quadratic_factor {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) / ((t : ℂ) * (-I)) ^ (1 / 2 : ℂ) =
      Complex.exp ((Real.pi : ℂ) / 4 * I) := by
  have hs : (Real.sqrt t : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    norm_num
  rw [cpow_pos_mul ht (neg_ne_zero.mpr I_ne_zero), hs, div_mul_eq_div_div,
    div_self (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))),
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I,
    one_div, ← Complex.exp_neg]
  congr 1
  ring
private theorem integral_fourierInv (f : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, (𝓕⁻ f) x) = f 0 := by
  have he : (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) 0 = f 0 := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  simpa [Real.fourier_eq] using he
lemma quadratic_stationary_identity (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) =
      Complex.exp ((Real.pi : ℂ) / 4 * I) *
        (∫ ξ : ℝ, (𝓕⁻ f) ξ * Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))) := by
  have hb : 0 ≤ ((t : ℂ) * (-I)).re := by simp
  have hslit : (t : ℂ) * (-I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using ht.ne'
  have he := quadratic_boundary_pairing f hb hslit
  have hleft : ∀ x : ℝ, Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) * (-I)) * x^2) =
      Complex.exp (I * (Real.pi * t * x^2 : ℝ)) := by
    intro x
    congr 1
    push_cast
    ring
  have hright : ∀ x : ℝ, Complex.exp (-(Real.pi : ℂ) / ((t : ℂ) * (-I)) * x^2) =
      Complex.exp (I * (-Real.pi / t * x^2 : ℝ)) := by
    intro x
    congr 1
    push_cast
    field_simp
    simp [I_sq]
    ring
  simp only [hleft, hright] at he
  rw [he, ← mul_assoc, ← div_eq_mul_one_div, quadratic_factor ht]
lemma quadratic_stationary_error (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    ‖(Real.sqrt t : ℂ) * (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) -
      Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0‖ ≤
        (Real.pi / t) * (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ f) ξ‖) := by
  rw [quadratic_stationary_identity f ht, ← mul_sub, norm_mul]
  have hnorm : ‖Complex.exp ((Real.pi : ℂ) / 4 * I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hnorm, one_mul, ← integral_fourierInv f]
  have hi : Integrable (fun ξ : ℝ => (𝓕⁻ f) ξ *
      Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))) := by
    apply ((𝓕⁻ f).integrable (μ := volume)).mul_bdd
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards [] with ξ
      have he : ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))‖ = 1 := by
        rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
      exact he.le
  rw [← integral_sub hi (𝓕⁻ f).integrable]
  have hd : Integrable (fun ξ : ℝ => ξ^2 * ‖(𝓕⁻ f) ξ‖) := by
    have hh := (𝓕⁻ f).integrable_pow_mul volume 2
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hd.const_mul (Real.pi / t))
  filter_upwards [] with ξ
  have heq : (𝓕⁻ f) ξ * Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - (𝓕⁻ f) ξ =
      (𝓕⁻ f) ξ * (Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1) := by ring
  rw [heq, norm_mul]
  have he := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -Real.pi / t * ξ^2)
  have he' : ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1‖ ≤
      Real.pi / t * ξ^2 := by
    convert he using 1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos ht, abs_of_nonneg (sq_nonneg ξ)]
  calc
    ‖(𝓕⁻ f) ξ‖ * ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1‖ ≤
        ‖(𝓕⁻ f) ξ‖ * (Real.pi / t * ξ^2) :=
      mul_le_mul_of_nonneg_left he' (norm_nonneg _)
    _ = _ := by ring
private theorem schwartz_iteratedDeriv_integrable (φ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (iteratedDeriv n (φ : ℝ → ℂ)) := by
  apply (φ.integrable_pow_mul_iteratedFDeriv volume 0 n).mono'
    ((φ.smooth ⊤).continuous_iteratedDeriv n
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).aestronglyMeasurable
  filter_upwards with x
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
noncomputable def fourierDerivativeL1 (φ : 𝓢(ℝ, ℂ)) (n : ℕ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖)/(2*Real.pi)^n
private theorem schwartz_fourier_weighted_pointwise (φ : 𝓢(ℝ, ℂ)) (n : ℕ) (ξ : ℝ) :
    ‖ξ‖^n * ‖𝓕 φ ξ‖ ≤ fourierDerivativeL1 φ n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (φ.smooth ⊤)
    (fun k _ => schwartz_iteratedDeriv_integrable φ k) (n := n) (by simp)) ξ
  have hh := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n (φ : ℝ → ℂ)) ξ
  have hh' : ‖𝓕 (iteratedDeriv n (φ : ℝ → ℂ)) ξ‖ ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    simpa using! hh
  rw [he] at hh'
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one] at hh'
  have hh'' : (2*Real.pi)^n * (‖ξ‖^n*‖𝓕 φ ξ‖) ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    convert hh' using 1
    simp only [mul_pow,Real.norm_eq_abs,SchwartzMap.fourier_coe]
    ring
  exact (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^n)).mpr (by simpa [mul_comm] using hh'')
theorem schwartz_fourier_moment_bound (φ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    (∫ ξ : ℝ, ‖ξ‖^n*‖𝓕 φ ξ‖) ≤
      (fourierDerivativeL1 φ n + fourierDerivativeL1 φ (n+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹ := by
  have hi : Integrable (fun ξ : ℝ => ‖ξ‖^n*‖𝓕 φ ξ‖) := (𝓕 φ).integrable_pow_mul volume n
  rw [← integral_const_mul]
  apply integral_mono hi (integrable_inv_one_add_sq.const_mul _) _
  intro ξ
  have h₀ := schwartz_fourier_weighted_pointwise φ n ξ
  have h₂ := schwartz_fourier_weighted_pointwise φ (n+2) ξ
  have hp : 0 < 1+ξ^2 := by positivity
  dsimp only
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  have he : ‖ξ‖^(n+2)*‖𝓕 φ ξ‖ = (‖ξ‖^n*‖𝓕 φ ξ‖)*ξ^2 := by
    rw [pow_add,Real.norm_eq_abs,sq_abs]
    ring
  rw [he] at h₂
  nlinarith
lemma integral_sq_norm_fourierInv (f : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, ξ ^ 2 * ‖(𝓕⁻ f) ξ‖) = ∫ ξ : ℝ, ξ ^ 2 * ‖(𝓕 f) ξ‖ := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun ξ : ℝ => ξ ^ 2 * ‖(𝓕 f) ξ‖) volume
  simpa only [Real.fourierInv_eq_fourier_neg, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe, neg_sq] using h
lemma quadratic_stationary_error_of_derivative_bounds (f : 𝓢(ℝ, ℂ))
    {t B₂ B₄ : ℝ} (ht : 0 < t)
    (h₂ : fourierDerivativeL1 f 2 ≤ B₂) (h₄ : fourierDerivativeL1 f 4 ≤ B₄) :
    ‖(∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x ^ 2 : ℝ))) -
        Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0 / (Real.sqrt t : ℂ)‖ ≤
      (Real.pi * ((B₂ + B₄) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)) /
        (t * Real.sqrt t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hm := schwartz_fourier_moment_bound f 2
  simp only [Real.norm_eq_abs, sq_abs] at hm
  have hmoment : (∫ ξ : ℝ, ξ ^ 2 * ‖(𝓕⁻ f) ξ‖) ≤
      (B₂ + B₄) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ := by
    rw [integral_sq_norm_fourierInv]
    exact hm.trans (mul_le_mul_of_nonneg_right (add_le_add h₂ h₄)
      (integral_nonneg (fun _ => by positivity)))
  have he := (quadratic_stationary_error f ht).trans
    (mul_le_mul_of_nonneg_left hmoment (by positivity))
  have hfactor :
      (Real.sqrt t : ℂ) *
          ((∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x ^ 2 : ℝ))) -
            Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0 / (Real.sqrt t : ℂ)) =
        (Real.sqrt t : ℂ) *
            (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x ^ 2 : ℝ))) -
          Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0 := by
    have hs0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  rw [← hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at he
  calc
    _ ≤ ((Real.pi / t) *
        ((B₂ + B₄) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)) / Real.sqrt t :=
      (le_div_iff₀ hs).2 (by simpa only [mul_comm] using he)
    _ = _ := by ring
lemma quadratic_stationary_error_negative_of_derivative_bounds (f : 𝓢(ℝ, ℂ))
    {t B₂ B₄ : ℝ} (ht : 0 < t)
    (h₂ : fourierDerivativeL1 f 2 ≤ B₂) (h₄ : fourierDerivativeL1 f 4 ≤ B₄) :
    ‖(∫ x : ℝ, f x * Complex.exp (-I * (Real.pi * t * x ^ 2 : ℝ))) -
        Complex.exp (-(Real.pi : ℂ) / 4 * I) * f 0 / (Real.sqrt t : ℂ)‖ ≤
      (Real.pi * ((B₂ + B₄) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)) /
        (t * Real.sqrt t) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ)
    Complex.conjCLE.toContinuousLinearMap f
  have hg (x : ℝ) : g x = conj (f x) := rfl
  have hderiv (k : ℕ) (x : ℝ) :
      iteratedDeriv k (g : ℝ → ℂ) x = conj (iteratedDeriv k (f : ℝ → ℂ) x) := by
    change iteratedFDeriv ℝ k (Complex.conjCLE ∘ (f : ℝ → ℂ)) x (fun _ => 1) = _
    rw [Complex.conjCLE.iteratedFDeriv_comp_left]
    rfl
  have hL1 (k : ℕ) : fourierDerivativeL1 g k = fourierDerivativeL1 f k := by
    unfold fourierDerivativeL1
    simp only [hderiv, Complex.norm_conj]
  have he := quadratic_stationary_error_of_derivative_bounds g ht
    (by simpa only [hL1] using h₂) (by simpa only [hL1] using h₄)
  have hphase (a : ℝ) : conj (Complex.exp (-I * (a : ℂ))) =
      Complex.exp (I * (a : ℂ)) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hmain : conj (Complex.exp (-(Real.pi : ℂ) / 4 * I)) =
      Complex.exp ((Real.pi : ℂ) / 4 * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have hconj :
      conj ((∫ x : ℝ, f x * Complex.exp (-I * (Real.pi * t * x ^ 2 : ℝ))) -
        Complex.exp (-(Real.pi : ℂ) / 4 * I) * f 0 / (Real.sqrt t : ℂ)) =
      (∫ x : ℝ, g x * Complex.exp (I * (Real.pi * t * x ^ 2 : ℝ))) -
        Complex.exp ((Real.pi : ℂ) / 4 * I) * g 0 / (Real.sqrt t : ℂ) := by
    rw [map_sub, ← integral_conj, map_div₀, map_mul, hmain, Complex.conj_ofReal]
    simp only [map_mul, hphase, hg]
  rw [← Complex.norm_conj, hconj]
  exact he
private theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ (g y : ℂ)) x = ((iteratedDeriv k g x : ℝ) : ℂ) := by
  change iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ g) x (fun _ ↦ 1) = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast le_top)]
  rfl
theorem integral_norm_le_of_support_Icc {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ y, y ∉ Icc a b → g y = 0) (hB : ∀ y ∈ Icc a b, ‖g y‖ ≤ B) :
    ∫ y, ‖g y‖ ≤ B * (b - a) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
  · have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b)
      (f := fun y ↦ ‖g y‖) (C := B) (by simp) (fun y hy ↦ by simpa using hB y hy)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    simpa only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] using h
  · intro y hy
    simp [hzero y hy]
private theorem integral_norm_le_of_support {g : ℝ → ℝ} {R B : ℝ} (hR : 0 ≤ R)
    (hzero : ∀ y, R < |y| → g y = 0) (hB : ∀ y, ‖g y‖ ≤ B) :
    ∫ y, ‖g y‖ ≤ 2 * R * B := by
  have h := integral_norm_le_of_support_Icc (g := g) (a := -R) (b := R) (by linarith)
    (fun y hy ↦ hzero y (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)) (fun y _ ↦ hB y)
  nlinarith
theorem norm_integral_stationary_sub_le {H w X : ℝ → ℝ} {c C lam R B v : ℝ}
    (hH : ContDiff ℝ ∞ H) (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    (hw : ContDiff ℝ ∞ w) (hX : ContDiff ℝ ∞ X)
    (hYX : ∀ y, phaseQuadraticCoordinate H v (X y) = y)
    (hlam : 0 < lam) (hR : 0 ≤ R)
    (hsupp : ∀ y, R < |y| → w (X y) = 0)
    (hB2 : ∀ y, ‖iteratedDeriv 2 (fun y ↦ w (X y) * deriv X y) y‖ ≤ B)
    (hB4 : ∀ y, ‖iteratedDeriv 4 (fun y ↦ w (X y) * deriv X y) y‖ ≤ B) :
    ‖(∫ x : ℝ, (w x : ℂ) * 𝐞 (lam * (H x - deriv H v * x))) -
        𝐞 (lam * (H v - deriv H v * v)) *
          (Complex.exp (-(Real.pi : ℂ) / 4 * I) *
            ((w v / Real.sqrt (-iteratedDeriv 2 H v) : ℝ) : ℂ) / (Real.sqrt lam : ℂ))‖ ≤
      4 * Real.pi ^ 2 * R * B / (lam * Real.sqrt lam) := by
  set Y := phaseQuadraticCoordinate H v with hYdef
  have hC : 0 < C := by linarith [(hcurv 0).1, (hcurv 0).2]
  have hY : ContDiff ℝ ∞ Y := contDiff_phaseQuadraticCoordinate hH hc hcurv v
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hXd : Differentiable ℝ X := hX.differentiable (by simp)
  have hYpos : ∀ x, 0 < deriv Y x := fun x ↦
    lt_of_lt_of_le (div_pos hc (Real.sqrt_pos.2 hC)) (le_deriv_phaseQuadraticCoordinate hH hc
      hcurv v x)
  have hchain : ∀ y, deriv Y (X y) * deriv X y = 1 := by
    intro y
    have h1 : deriv (Y ∘ X) y = 1 := by
      have : Y ∘ X = id := funext hYX
      rw [this, deriv_id]
    rwa [deriv_comp y (hYd _) (hXd _)] at h1
  have hXpos : ∀ y, 0 < deriv X y := by
    intro y
    have := hchain y
    have := hYpos (X y)
    by_contra h
    push Not at h
    nlinarith
  set amp : ℝ → ℝ := fun y ↦ w (X y) * deriv X y with hamp
  have hampS : ContDiff ℝ ∞ amp := (hw.comp hX).mul (hX.deriv' (n := ∞))
  have hampz : ∀ y, R < |y| → amp y = 0 := fun y hy ↦ by simp [amp, hsupp y hy]
  have hampzd : ∀ k y, R < |y| → iteratedDeriv k amp y = 0 := by
    intro k y hy
    have hev : amp =ᶠ[𝓝 y] fun _ ↦ 0 := by
      have hopen : IsOpen {z : ℝ | R < |z|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hampz z hz
    rw [hev.iteratedDeriv_eq]
    simp
  set ampC : ℝ → ℂ := fun y ↦ (amp y : ℂ) with hampC
  have hampCS : ContDiff ℝ ∞ ampC := Complex.ofRealCLM.contDiff.comp hampS
  have hampCc : HasCompactSupport ampC := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R)
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hy
    simp [ampC, hampz y hy]
  let f : 𝓢(ℝ, ℂ) := hampCc.toSchwartzMap hampCS
  have hf : ∀ y, f y = ampC y := fun y ↦ by simp [f]
  have hfcoe : (f : ℝ → ℂ) = ampC := funext hf
  have hL1 : ∀ k, (∀ y, ‖iteratedDeriv k amp y‖ ≤ B) →
      StationaryPhase.fourierDerivativeL1 f k ≤ 2 * R * B := by
    intro k hk
    unfold StationaryPhase.fourierDerivativeL1
    rw [hfcoe]
    have hint : ∫ y, ‖iteratedDeriv k ampC y‖ ≤ 2 * R * B := by
      have : (fun y ↦ ‖iteratedDeriv k ampC y‖) = fun y ↦ ‖iteratedDeriv k amp y‖ := by
        funext y
        rw [hampC, iteratedDeriv_ofReal_comp hampS, Complex.norm_real]
      rw [this]
      exact integral_norm_le_of_support hR (fun y hy ↦ hampzd k y hy) hk
    have hpow : 1 ≤ (2 * Real.pi) ^ k :=
      one_le_pow₀ (by nlinarith [Real.two_le_pi])
    have hnn : 0 ≤ ∫ y, ‖iteratedDeriv k ampC y‖ := integral_nonneg fun _ ↦ norm_nonneg _
    calc (∫ y, ‖iteratedDeriv k ampC y‖) / (2 * Real.pi) ^ k
        ≤ ∫ y, ‖iteratedDeriv k ampC y‖ := div_le_self hnn hpow
      _ ≤ 2 * R * B := hint
  have herr := StationaryPhase.quadratic_stationary_error_negative_of_derivative_bounds f hlam
    (hL1 2 hB2) (hL1 4 hB4)
  rw [integral_univ_inv_one_add_sq] at herr
  have hX0 : X 0 = v := by
    have hYv : Y v = 0 := phaseQuadraticCoordinate_self H v
    have hinj : Function.Injective Y := (strictMono_of_deriv_pos hYpos).injective
    apply hinj
    rw [hYX, hYv]
  have hcurvv : iteratedDeriv 2 H v < 0 := by linarith [(hcurv v).2]
  have hYv' : deriv Y v = Real.sqrt (-iteratedDeriv 2 H v) :=
    (hasDerivAt_phaseQuadraticCoordinate_self H v
      (hH.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3))
      hcurvv).deriv
  have hf0 : f 0 = ((w v / Real.sqrt (-iteratedDeriv 2 H v) : ℝ) : ℂ) := by
    rw [hf]
    simp only [ampC, amp, hX0]
    have h := hchain 0
    rw [hX0, hYv'] at h
    have hs : 0 < Real.sqrt (-iteratedDeriv 2 H v) := Real.sqrt_pos.2 (by linarith)
    congr 1
    field_simp
    rw [mul_assoc, mul_comm (deriv X 0), h, mul_one]
  set ν := deriv H v
  set A := H v - ν * v
  have hcov : (∫ x : ℝ, (w x : ℂ) * 𝐞 (lam * (H x - ν * x))) =
      𝐞 (lam * A) * ∫ y : ℝ, f y * Complex.exp (-I * (Real.pi * lam * y ^ 2 : ℝ)) := by
    have hsurj : X '' univ = univ := by
      rw [image_univ, range_eq_univ]
      intro x
      exact ⟨Y x, by
        have hinj : Function.Injective Y := (strictMono_of_deriv_pos hYpos).injective
        apply hinj
        rw [hYX]⟩
    have hinjX : InjOn X univ := fun a _ b _ hab ↦ by
      have := congrArg Y hab
      rwa [hYX, hYX] at this
    have hcv := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := X) (f' := deriv X)
      MeasurableSet.univ (fun y _ ↦ (hXd y).hasDerivAt.hasDerivWithinAt) hinjX
      (fun x ↦ (w x : ℂ) * 𝐞 (lam * (H x - ν * x)))
    rw [hsurj, setIntegral_univ, setIntegral_univ] at hcv
    rw [hcv, ← integral_const_mul]
    congr 1
    funext y
    have hq := phaseQuadraticFactor_mem hH hcurv v (X y)
    have hphase := phase_sub_tangent_eq_neg_coordinate_sq H v (X y)
      (fun _ _ ↦ (hH.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt) (by
        linarith [hq.2])
    rw [← hYdef, hYX] at hphase
    rw [abs_of_pos (hXpos y), hf]
    simp only [ampC, amp, Real.fourierChar_apply, real_smul]
    have : (2 * Real.pi * (lam * (H (X y) - ν * X y)) : ℝ) =
        2 * Real.pi * (lam * A) + (-(Real.pi * lam * y ^ 2)) := by
      simp only [A]
      linear_combination (2 * Real.pi * lam) * hphase
    rw [this]
    push_cast
    rw [show ((2 : ℂ) * Real.pi * (lam * A) + -(Real.pi * lam * y ^ 2)) * I =
      (2 * Real.pi * (lam * A)) * I + -I * (Real.pi * lam * y ^ 2) by ring, Complex.exp_add]
    ring
  rw [hcov, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  rw [hf0] at herr
  calc _ ≤ Real.pi * ((2 * R * B + 2 * R * B) * Real.pi) / (lam * Real.sqrt lam) := herr
    _ = _ := by ring
theorem abs_inv_sqrt_sub_le {c s s' : ℝ} (hc : 0 < c) (hs : c ≤ s) (hs' : c ≤ s') :
    |1 / Real.sqrt s - 1 / Real.sqrt s'| ≤ |s - s'| / (2 * c * Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hrs : Real.sqrt c ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
  have hrs' : Real.sqrt c ≤ Real.sqrt s' := Real.sqrt_le_sqrt hs'
  have hps : 0 < Real.sqrt s := lt_of_lt_of_le hsc hrs
  have hps' : 0 < Real.sqrt s' := lt_of_lt_of_le hsc hrs'
  have h1 : 1 / Real.sqrt s - 1 / Real.sqrt s' =
      (s' - s) / (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) := by
    have e1 := Real.sq_sqrt (hc.le.trans hs)
    have e2 := Real.sq_sqrt (hc.le.trans hs')
    field_simp
    nlinarith [e1, e2]
  have hdpos : 0 < Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s') :=
    mul_pos (mul_pos hps hps') (add_pos hps hps')
  have h2c : 0 < 2 * c * Real.sqrt c := mul_pos (mul_pos two_pos hc) hsc
  rw [h1, abs_div, abs_of_pos hdpos, abs_sub_comm s' s]
  have hden : 2 * c * Real.sqrt c ≤
      Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s') := by
    have e : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    have h2 : Real.sqrt c * Real.sqrt c ≤ Real.sqrt s * Real.sqrt s' :=
      mul_le_mul hrs hrs' hsc.le hps.le
    have h3 : 2 * Real.sqrt c ≤ Real.sqrt s + Real.sqrt s' := by linarith
    calc 2 * c * Real.sqrt c = (Real.sqrt c * Real.sqrt c) * (2 * Real.sqrt c) := by
          rw [e]; ring
      _ ≤ (Real.sqrt s * Real.sqrt s') * (Real.sqrt s + Real.sqrt s') :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
  calc |s - s'| / (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s'))
      ≤ |s - s'| / (2 * c * Real.sqrt c) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h2c hden
def phaseInverse (H : ℝ → ℝ) : ℝ → ℝ := Function.invFun (deriv H)
theorem phaseInverse_spec {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) :
    ContDiff ℝ ∞ (phaseInverse H) ∧ (∀ x, phaseInverse H (deriv H x) = x) ∧
      ∀ y, deriv H (phaseInverse H y) = y := by
  have hH1 : ContDiff ℝ ∞ (deriv H) := hH.deriv' (n := ∞)
  have hd : ∀ x, deriv (deriv H) x ≤ -c := fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hcurv x
  obtain ⟨g, hg, hgf, hfg⟩ := exists_smooth_inverse_of_deriv_le_neg hH1 hc hd
  have heq : phaseInverse H = g :=
    Function.invFun_eq_of_injective_of_rightInverse
      (show Function.LeftInverse g _ from hgf).injective hfg
  rw [heq]
  exact ⟨hg, hgf, hfg⟩
def legendre (H : ℝ → ℝ) (ν : ℝ) : ℝ := H (phaseInverse H ν) - ν * phaseInverse H ν
theorem contDiff_legendre {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) : ContDiff ℝ ∞ (legendre H) := by
  have hψ := (phaseInverse_spec hH hc hcurv).1
  exact (hH.comp hψ).sub (contDiff_id.mul hψ)
theorem hasDerivAt_legendre {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) (ν : ℝ) :
    HasDerivAt (legendre H) (-phaseInverse H ν) ν := by
  obtain ⟨hψ, -, hfg⟩ := phaseInverse_spec hH hc hcurv
  have hψd : HasDerivAt (phaseInverse H) (deriv (phaseInverse H) ν) ν :=
    ((hψ.differentiable (by simp)) ν).hasDerivAt
  have hHd : HasDerivAt H (deriv H (phaseInverse H ν)) (phaseInverse H ν) :=
    ((hH.differentiable (by simp)) _).hasDerivAt
  have h := (hHd.comp ν hψd).sub ((hasDerivAt_id ν).mul hψd)
  refine h.congr_deriv ?_
  rw [hfg]
  simp only [id]
  ring
end
end Expdb.StationaryPhase
end
end

/- ## Expdb.ExponentialSums.DualPhase -/
section
section
namespace Expdb.BProcess
open StationaryPhase
open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
section Primitives
private theorem contDiff_integral_from {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x₀ : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in x₀..x, h t) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x ↦
    (hh.continuous.integral_hasStrictDerivAt x₀ x).hasDerivAt.differentiableAt, ?_⟩
  rw [show deriv (fun x ↦ ∫ t in x₀..x, h t) = h from
    funext fun x ↦ Continuous.deriv_integral h hh.continuous x₀ x]
  exact hh
private def secondPrimitive (h : ℝ → ℝ) (x₀ y₀ y₁ : ℝ) (x : ℝ) : ℝ :=
  y₀ + ∫ t in x₀..x, (y₁ + ∫ s in x₀..t, h s)
private theorem deriv_secondPrimitive {h : ℝ → ℝ} (hh : Continuous h) (x₀ y₀ y₁ : ℝ) :
    deriv (secondPrimitive h x₀ y₀ y₁) = fun x ↦ y₁ + ∫ s in x₀..x, h s := by
  have hc : Continuous fun t ↦ y₁ + ∫ s in x₀..t, h s :=
    continuous_const.add (continuous_iff_continuousAt.2 fun t ↦
      (hh.integral_hasStrictDerivAt x₀ t).hasDerivAt.continuousAt)
  funext x
  have : HasDerivAt (secondPrimitive h x₀ y₀ y₁) (y₁ + ∫ s in x₀..x, h s) x :=
    (hc.integral_hasStrictDerivAt x₀ x).hasDerivAt.const_add y₀
  exact this.deriv
private theorem contDiff_secondPrimitive {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x₀ y₀ y₁ : ℝ) :
    ContDiff ℝ ∞ (secondPrimitive h x₀ y₀ y₁) := by
  unfold secondPrimitive
  exact contDiff_const.add (contDiff_integral_from
    (contDiff_const.add (contDiff_integral_from hh x₀)) x₀)
private theorem iteratedDeriv_two_secondPrimitive {h : ℝ → ℝ} (hh : Continuous h) (x₀ y₀ y₁ : ℝ) :
    iteratedDeriv 2 (secondPrimitive h x₀ y₀ y₁) = h := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_secondPrimitive hh]
  funext x
  have : HasDerivAt (fun x ↦ y₁ + ∫ s in x₀..x, h s) (h x) x :=
    (hh.integral_hasStrictDerivAt x₀ x).hasDerivAt.const_add y₁
  exact this.deriv
private theorem iteratedDeriv_add_two_secondPrimitive {h : ℝ → ℝ} (hh : Continuous h)
    (x₀ y₀ y₁ : ℝ) (k : ℕ) :
    iteratedDeriv (k + 2) (secondPrimitive h x₀ y₀ y₁) = iteratedDeriv k h := by
  rw [← iteratedDeriv_iteratedDeriv, iteratedDeriv_two_secondPrimitive hh]
private def plateauBump {a b η : ℝ} (hab : a < b) (hη : 0 < η) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 2, (b - a) / 2 + η, by linarith, by linarith⟩
private theorem plateauBump_eq_one {a b η : ℝ} (hab : a < b) (hη : 0 < η) {x : ℝ}
    (hx : x ∈ Icc a b) : plateauBump hab hη x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Real.closedBall_eq_Icc]
  change x ∈ Icc ((a + b) / 2 - (b - a) / 2) ((a + b) / 2 + (b - a) / 2)
  constructor <;> linarith [hx.1, hx.2]
private theorem tsupport_plateauBump {a b η : ℝ} (hab : a < b) (hη : 0 < η) :
    tsupport (plateauBump hab hη : ℝ → ℝ) = Icc (a - η) (b + η) := by
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  change Icc ((a + b) / 2 - ((b - a) / 2 + η)) ((a + b) / 2 + ((b - a) / 2 + η)) = _
  congr 1 <;> ring
private theorem iteratedDeriv_mul_eq_zero_of_notMem_tsupport {χ g : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport χ) (k : ℕ) : iteratedDeriv k (fun y ↦ χ y * g y) x = 0 := by
  have hzero : (fun y ↦ χ y * g y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
    simp [show χ y = 0 from hy]
  rw [hzero.iteratedDeriv_eq]
  simp
private theorem norm_integral_le_of_vanishing_outside {f : ℝ → ℝ} (hf : Continuous f)
    {a b x₀ ε : ℝ} (hab : a ≤ b)
    (hzero : ∀ t, t ∉ Icc a b → f t = 0) (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ ε) (x : ℝ) :
    ‖∫ t in x₀..x, f t‖ ≤ ε * (b - a) := by
  have hsupp : Function.support f ⊆ Icc a b := by
    intro y hy
    by_contra h
    exact hy (hzero y h)
  have hint : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  calc
    ‖∫ t in x₀..x, f t‖ ≤ ∫ t in uIoc x₀ x, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t, ‖f t‖ := setIntegral_le_integral hint.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ε * (b - a) := integral_norm_le_of_support_Icc hab hzero hbound
end Primitives
section Regularization
structure RegularizedPhases (σ a b : ℝ) (G H : ℕ → ℝ → ℝ) (H₀ : ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (H i)
  smooth_lim : ContDiff ℝ ∞ H₀
  eqOn : ∀ᶠ i in atTop, EqOn (H i) (G i) (Icc a b)
  curv : ∃ c C : ℝ, 0 < c ∧
    (∀ i x, -C ≤ iteratedDeriv 2 (H i) x ∧ iteratedDeriv 2 (H i) x ≤ -c) ∧
    ∀ x, -C ≤ iteratedDeriv 2 H₀ x ∧ iteratedDeriv 2 H₀ x ≤ -c
  conv : ∀ k, 1 ≤ k → ∀ ε > 0, ∀ᶠ i in atTop, ∀ x,
    ‖iteratedDeriv k (H i) x - iteratedDeriv k H₀ x‖ ≤ ε
  bdd : ∀ k, 2 ≤ k → ∃ K, ∀ x, ‖iteratedDeriv k H₀ x‖ ≤ K
  model : EqOn (deriv H₀) (modelPhase σ) (Icc a b)
private theorem secondPrimitive_eqOn {h F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (heq : EqOn h (iteratedDeriv 2 F) (Icc a b)) :
    EqOn (secondPrimitive h x₀ (F x₀) (deriv F x₀)) F (Icc a b) := by
  have hF1 : ContDiff ℝ ∞ (deriv F) := hF.deriv' (n := ∞)
  have hF2 : ContDiff ℝ ∞ (deriv (deriv F)) := hF1.deriv' (n := ∞)
  have hsub : ∀ x ∈ Icc a b, uIcc x₀ x ⊆ Icc a b := fun x hx ↦
    uIcc_subset_Icc hx₀ hx
  have hderiv : ∀ x ∈ Icc a b, deriv F x₀ + ∫ s in x₀..x, h s = deriv F x := by
    intro x hx
    have hcongr : ∫ s in x₀..x, h s = ∫ s in x₀..x, deriv (deriv F) s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [heq (hsub x hx hs), iteratedDeriv_succ, iteratedDeriv_one]
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ (hF1.differentiable (by simp)) s) (hF2.continuous.intervalIntegrable _ _)]
    ring
  intro x hx
  unfold secondPrimitive
  have hcongr : ∫ t in x₀..x, (deriv F x₀ + ∫ s in x₀..t, h s) =
      ∫ t in x₀..x, deriv F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hderiv t (hsub x hx ht)
  rw [hcongr, intervalIntegral.integral_deriv_eq_sub
    (fun s _ ↦ (hF.differentiable (by simp)) s) (hF1.continuous.intervalIntegrable _ _)]
  ring
private def regSecond (χ : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ x * g x - c * (1 - χ x)
private theorem regSecond_bounds {χ g : ℝ → ℝ} {c C x : ℝ} (hcC : c ≤ C)
    (h0 : 0 ≤ χ x) (h1 : χ x ≤ 1) (hg : χ x ≠ 0 → -C ≤ g x ∧ g x ≤ -c) :
    -C ≤ regSecond χ c g x ∧ regSecond χ c g x ≤ -c := by
  unfold regSecond
  by_cases hχ : χ x = 0
  · rw [hχ]
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := hg hχ
    constructor <;> nlinarith
theorem exists_regularizedPhases {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {G : ℕ → ℝ → ℝ} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hconv : ∀ p : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Icc (a / 2) (b + 1),
      ‖iteratedDeriv (p + 1) (G i) x - iteratedDeriv p (modelPhase σ) x‖ ≤ ε) :
    ∃ H H₀, RegularizedPhases σ a b G H H₀ := by
  classical
  set η : ℝ := min (a / 4) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  let χb := plateauBump hab hη
  let χ : ℝ → ℝ := χb
  have hχs : ContDiff ℝ ∞ χ := χb.contDiff (n := ⊤)
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ χb.nonneg
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ χb.le_one
  have hχone : ∀ x ∈ Icc a b, χ x = 1 := fun x hx ↦ plateauBump_eq_one hab hη hx
  have htsupp : tsupport χ ⊆ Icc (a / 2) (b + 1) := by
    rw [tsupport_plateauBump hab hη]
    apply Icc_subset_Icc
    · have : η ≤ a / 4 := min_le_left _ _
      linarith
    · have : η ≤ 1 / 2 := min_le_right _ _
      linarith
  have hχzero : ∀ x, x ∉ Icc (a / 2) (b + 1) → χ x = 0 := by
    intro x hx
    by_contra h
    exact hx (htsupp (subset_tsupport _ h))
  have hnotsupp : ∀ x, x ∉ Icc (a / 2) (b + 1) → x ∉ tsupport χ :=
    fun x hx h ↦ hx (htsupp h)
  have hχcs : HasCompactSupport χ := χb.hasCompactSupport
  let φ : ℝ → ℝ := modelPhase σ
  let g₀ : ℝ → ℝ := deriv φ
  have hφsmooth : ContDiffOn ℝ ∞ φ (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hg₀smooth : ContDiffOn ℝ ∞ g₀ (Ioi 0) :=
    hφsmooth.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg₀eq : ∀ x, g₀ x = -σ * x ^ (-σ - 1) := by
    intro x
    exact Real.deriv_rpow_const x (-σ)
  set c₁ : ℝ := σ * (b + 1) ^ (-σ - 1) / 2 with hc₁_def
  have hb1 : 0 < b + 1 := by linarith
  have hc₁ : 0 < c₁ := by positivity
  set C₁ : ℝ := σ * (a / 2) ^ (-σ - 1) + c₁ with hC₁_def
  have hg₀bounds : ∀ x ∈ Icc (a / 2) (b + 1),
      -σ * (a / 2) ^ (-σ - 1) ≤ g₀ x ∧ g₀ x ≤ -2 * c₁ := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    have h1 : x ^ (-σ - 1) ≤ (a / 2) ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by linarith)
    have h2 : (b + 1) ^ (-σ - 1) ≤ x ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)
    rw [hg₀eq]
    constructor
    · nlinarith
    · rw [hc₁_def]
      nlinarith
  have hcC : c₁ ≤ C₁ := by
    rw [hC₁_def]
    have : 0 ≤ σ * (a / 2) ^ (-σ - 1) := by positivity
    linarith
  have hr₀bounds : ∀ x, -C₁ ≤ regSecond χ c₁ g₀ x ∧ regSecond χ c₁ g₀ x ≤ -c₁ := by
    intro x
    apply regSecond_bounds hcC (hχ0 x) (hχ1 x)
    intro hx
    have hxI : x ∈ Icc (a / 2) (b + 1) := by
      by_contra h
      exact hx (hχzero x h)
    have h2 := hg₀bounds x hxI
    rw [hC₁_def]
    constructor <;> linarith [h2.1, h2.2]
  let good : ℕ → Prop := fun i ↦ ∀ x ∈ Icc (a / 2) (b + 1),
    ‖iteratedDeriv 2 (G i) x - g₀ x‖ ≤ c₁
  have hgood : ∀ᶠ i in atTop, good i := by
    filter_upwards [hconv 1 c₁ hc₁] with i hi x hx
    simpa [g₀, φ, iteratedDeriv_one] using hi x hx
  let r : ℕ → ℝ → ℝ := fun i ↦ regSecond χ c₁ (iteratedDeriv 2 (G i))
  let r₀ : ℝ → ℝ := regSecond χ c₁ g₀
  have hG2 : ∀ i, ContDiff ℝ ∞ (iteratedDeriv 2 (G i)) := fun i ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hG i).deriv' (n := ∞))).deriv' (n := ∞)
  have hχg₀ : ContDiff ℝ ∞ (fun x ↦ χ x * g₀ x) :=
    SmoothExtension.contDiff_mul_of_tsupport isOpen_Ioi hχs hg₀smooth (fun x hx ↦
      show (0 : ℝ) < x from lt_of_lt_of_le (by linarith) (htsupp hx).1)
  have hrs : ∀ i, ContDiff ℝ ∞ (r i) := fun i ↦
    (hχs.mul (hG2 i)).sub (contDiff_const.mul (contDiff_const.sub hχs))
  have hr₀s : ContDiff ℝ ∞ r₀ := hχg₀.sub (contDiff_const.mul (contDiff_const.sub hχs))
  let H₀ : ℝ → ℝ := secondPrimitive r₀ a 0 (φ a)
  let H : ℕ → ℝ → ℝ := fun i ↦
    if good i then secondPrimitive (r i) a (G i a) (deriv (G i) a) else H₀
  have hH₀s : ContDiff ℝ ∞ H₀ := contDiff_secondPrimitive hr₀s _ _ _
  have hHs : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    by_cases hi : good i
    · simp only [H, if_pos hi]
      exact contDiff_secondPrimitive (hrs i) _ _ _
    · simp only [H, if_neg hi]
      exact hH₀s
  have hH₀2 : iteratedDeriv 2 H₀ = r₀ := iteratedDeriv_two_secondPrimitive hr₀s.continuous _ _ _
  have hHgood : ∀ i, good i →
      H i = secondPrimitive (r i) a (G i a) (deriv (G i) a) := fun i hi ↦ by
    simp only [H, if_pos hi]
  have hHbad : ∀ i, ¬ good i → H i = H₀ := fun i hi ↦ by simp only [H, if_neg hi]
  have ha_mem : a ∈ Icc (a / 2) (b + 1) := ⟨by linarith, by linarith⟩
  refine ⟨H, H₀, ⟨hHs, hH₀s, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    filter_upwards [hgood] with i hi
    rw [hHgood i hi]
    apply secondPrimitive_eqOn (hG i) ⟨le_rfl, hab.le⟩
    intro x hx
    simp only [r, regSecond, hχone x hx]
    ring
  ·
    refine ⟨c₁, C₁, hc₁, fun i x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hi : good i
      · rw [hHgood i hi, iteratedDeriv_two_secondPrimitive (hrs i).continuous]
        apply regSecond_bounds hcC (hχ0 x) (hχ1 x)
        intro hx
        have hxI : x ∈ Icc (a / 2) (b + 1) := by
          by_contra h
          exact hx (hχzero x h)
        have h1 := hi x hxI
        have h2 := hg₀bounds x hxI
        rw [Real.norm_eq_abs, abs_le] at h1
        rw [hC₁_def]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [hHbad i hi, hH₀2]
        exact hr₀bounds x
    · rw [hH₀2]
      exact hr₀bounds x
  ·
    intro k hk ε hε
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    ·
      obtain rfl : k = 1 := by omega
      set δ : ℝ := ε / (b + 3) with hδ_def
      have hδ : 0 < δ := div_pos hε (by linarith)
      filter_upwards [hgood, hconv 0 δ hδ, hconv 1 δ hδ] with i hi h0 h1
      intro x
      rw [hHgood i hi, iteratedDeriv_one, iteratedDeriv_one,
        deriv_secondPrimitive (hrs i).continuous, deriv_secondPrimitive hr₀s.continuous]
      have hint : (∫ s in a..x, r i s) - ∫ s in a..x, r₀ s = ∫ s in a..x, (r i s - r₀ s) :=
        (intervalIntegral.integral_sub ((hrs i).continuous.intervalIntegrable _ _)
          (hr₀s.continuous.intervalIntegrable _ _)).symm
      have hdiff : ∀ s, r i s - r₀ s = χ s * (iteratedDeriv 2 (G i) s - g₀ s) := by
        intro s
        simp only [r, r₀, regSecond]
        ring
      have hbound := norm_integral_le_of_vanishing_outside (x₀ := a)
        (f := fun s ↦ r i s - r₀ s)
        ((hrs i).continuous.sub hr₀s.continuous) (by linarith : a / 2 ≤ b + 1)
        (fun s hs ↦ by rw [hdiff, hχzero s hs, zero_mul])
        (fun s hs ↦ by
          rw [hdiff, norm_mul, Real.norm_of_nonneg (hχ0 s)]
          have := h1 s hs
          simp only [iteratedDeriv_one] at this
          calc χ s * ‖iteratedDeriv 2 (G i) s - g₀ s‖ ≤ 1 * δ :=
                mul_le_mul (hχ1 s) this (norm_nonneg _) zero_le_one
            _ = δ := one_mul δ) x
      have hfirst := h0 a ha_mem
      simp only [zero_add, iteratedDeriv_one, iteratedDeriv_zero] at hfirst
      change ‖deriv (G i) a + (∫ s in a..x, r i s) - (φ a + ∫ s in a..x, r₀ s)‖ ≤ ε
      rw [show deriv (G i) a + (∫ s in a..x, r i s) - (φ a + ∫ s in a..x, r₀ s) =
        (deriv (G i) a - φ a) + ((∫ s in a..x, r i s) - ∫ s in a..x, r₀ s) by ring, hint]
      have hδε : δ * (b + 3) = ε := by
        rw [hδ_def, div_mul_cancel₀ _ (by linarith : b + 3 ≠ 0)]
      calc ‖(deriv (G i) a - φ a) + ∫ s in a..x, (r i s - r₀ s)‖
          ≤ ‖deriv (G i) a - φ a‖ + ‖∫ s in a..x, (r i s - r₀ s)‖ := norm_add_le _ _
        _ ≤ δ + δ * (b + 1 - a / 2) := add_le_add hfirst hbound
        _ ≤ ε := by nlinarith
    ·
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hKχ : ∀ m, ∃ K, ∀ x, ‖iteratedDeriv m χ x‖ ≤ K := fun m ↦
        exists_bound_iteratedDeriv_of_hasCompactSupport hχs hχcs m
      choose Kχ hKχ using hKχ
      set L : ℝ := ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * Kχ m with hL_def
      have hKχ0 : ∀ m, 0 ≤ Kχ m := fun m ↦ (norm_nonneg _).trans (hKχ m 0)
      have hL0 : 0 ≤ L := Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hKχ0 m)
      set δ : ℝ := ε / (L + 1) with hδ_def
      have hδ : 0 < δ := div_pos hε (by linarith)
      have hall : ∀ᶠ i in atTop, ∀ m ∈ Finset.range (j + 1), ∀ x ∈ Icc (a / 2) (b + 1),
          ‖iteratedDeriv (j - m + 1 + 1) (G i) x - iteratedDeriv (j - m + 1) φ x‖ ≤ δ :=
        (Finset.range (j + 1)).eventually_all.2 fun m _ ↦ hconv (j - m + 1) δ hδ
      filter_upwards [hgood, hall] with i hi hconvi
      intro x
      rw [hHgood i hi, iteratedDeriv_add_two_secondPrimitive (hrs i).continuous,
        iteratedDeriv_add_two_secondPrimitive hr₀s.continuous]
      have hsplit : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ (fun y ↦ χ y * g y) →
          iteratedDeriv j (regSecond χ c₁ g) x =
            iteratedDeriv j (fun y ↦ χ y * g y) x -
              iteratedDeriv j (fun y ↦ c₁ * (1 - χ y)) x := by
        intro g hg
        exact iteratedDeriv_fun_sub
          (hg.contDiffAt.of_le (by exact_mod_cast le_top))
          ((contDiff_const.mul (contDiff_const.sub hχs)).contDiffAt.of_le
            (by exact_mod_cast le_top))
      have hr_eq : r i = regSecond χ c₁ (iteratedDeriv 2 (G i)) := rfl
      rw [hr_eq, hsplit _ (hχs.mul (hG2 i)), hsplit _ hχg₀, sub_sub_sub_cancel_right]
      by_cases hx : x ∈ Icc (a / 2) (b + 1)
      · have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
        have hg₀at : ContDiffAt ℝ ∞ g₀ x := hg₀smooth.contDiffAt (isOpen_Ioi.mem_nhds hx0)
        have hbound := norm_iteratedDeriv_mul_sub_le (n := j) (x := x)
          (hχs.contDiffAt.of_le (by exact_mod_cast le_top))
          ((hG2 i).contDiffAt.of_le (by exact_mod_cast le_top))
          (hg₀at.of_le (by exact_mod_cast le_top))
          (A := Kχ) (ε := δ) (fun m _ ↦ hKχ m x) (fun m hm ↦ by
            rw [iteratedDeriv_iteratedDeriv, show iteratedDeriv m g₀ =
              iteratedDeriv (m + 1) φ from (by rw [iteratedDeriv_succ'])]
            simpa only [show j - (j - m) = m by omega, Nat.add_assoc] using
              hconvi (j - m) (Finset.mem_range.2 (by omega)) x hx)
        calc _ ≤ L * δ := hbound
          _ ≤ ε := by
            rw [hδ_def, mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
      · rw [iteratedDeriv_mul_eq_zero_of_notMem_tsupport (hnotsupp x hx),
          iteratedDeriv_mul_eq_zero_of_notMem_tsupport (hnotsupp x hx), sub_zero, norm_zero]
        exact hε.le
  ·
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hcs : HasCompactSupport (fun y ↦ χ y * (g₀ y + c₁)) :=
      hχcs.mul_right
    have hsm : ContDiff ℝ ∞ (fun y ↦ χ y * (g₀ y + c₁)) := by
      have : (fun y ↦ χ y * (g₀ y + c₁)) = fun y ↦ χ y * g₀ y + c₁ * χ y := by
        funext y
        ring
      rw [this]
      exact hχg₀.add (contDiff_const.mul hχs)
    obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv_of_hasCompactSupport hsm hcs j
    refine ⟨K + |c₁|, fun x ↦ ?_⟩
    rw [iteratedDeriv_add_two_secondPrimitive hr₀s.continuous]
    have hr₀eq : r₀ = fun y ↦ χ y * (g₀ y + c₁) - c₁ := by
      funext y
      simp only [r₀, regSecond]
      ring
    rw [hr₀eq]
    have := iteratedDeriv_sub (n := j) (x := x) (f := fun y ↦ χ y * (g₀ y + c₁))
      (g := fun _ ↦ c₁) (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
      contDiffAt_const
    change iteratedDeriv j ((fun y ↦ χ y * (g₀ y + c₁)) - fun _ ↦ c₁) x = _ at this
    rw [show (fun y ↦ χ y * (g₀ y + c₁) - c₁) =
      (fun y ↦ χ y * (g₀ y + c₁)) - fun _ ↦ c₁ from rfl, this]
    calc ‖iteratedDeriv j (fun y ↦ χ y * (g₀ y + c₁)) x - iteratedDeriv j (fun _ ↦ c₁) x‖
        ≤ ‖iteratedDeriv j (fun y ↦ χ y * (g₀ y + c₁)) x‖ +
          ‖iteratedDeriv j (fun _ ↦ c₁) x‖ := norm_sub_le _ _
      _ ≤ K + |c₁| := by
          apply add_le_add (hK x)
          rcases j with _ | j
          · simp
          · rw [iteratedDeriv_const]
            simp
  ·
    intro x hx
    rw [deriv_secondPrimitive hr₀s.continuous]
    have hsub : uIcc a x ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hx
    have hcongr : ∫ s in a..x, r₀ s = ∫ s in a..x, deriv φ s := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [r₀, regSecond, hχone s (hsub hs), g₀]
      ring
    have hpos : ∀ s ∈ uIcc a x, 0 < s := fun s hs ↦ lt_of_lt_of_le ha (hsub hs).1
    change φ a + (∫ s in a..x, r₀ s) = modelPhase σ x
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub
      (fun s hs ↦ ((hφsmooth.contDiffAt (isOpen_Ioi.mem_nhds (hpos s hs))).differentiableAt
        (by simp)))
      (ContinuousOn.intervalIntegrable (hg₀smooth.continuousOn.mono fun s hs ↦ hpos s hs))]
    simp [φ]
end Regularization
section Extension
theorem exists_global_extensions {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) {l u : ℝ} (hl : 0 < l) (hl1 : l < 1) (hu : 2 < u) :
    ∃ G : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (G i)) ∧
      (∀ᶠ i in atTop, EqOn (G i) (F i) phaseInterval) ∧
      ∀ p : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Icc l u,
        ‖iteratedDeriv (p + 1) (G i) x - iteratedDeriv p (modelPhase σ) x‖ ≤ ε := by
  classical
  choose C hC hext using fun P : ℕ ↦ exists_global_approximateModelPhase_extension P
  let δ : ℕ → ℝ := fun P ↦ 1 / ((P + 1) * C P)
  have hCpos : ∀ P, 0 < C P := fun P ↦ lt_of_lt_of_le one_pos (hC P)
  have hδ : ∀ P, 0 < δ P := fun P ↦ by
    have := hCpos P
    positivity
  have hCδ : ∀ P, C P * δ P = 1 / (P + 1) := fun P ↦ by
    have := (hCpos P).ne'
    simp only [δ]
    field_simp
  let good : ℕ → ℕ → Prop := fun P i ↦
    ∀ Q ≤ P, IsApproximateModelPhaseFunction (F i) σ Q (δ Q)
  have hgood : ∀ P, ∀ᶠ i in atTop, good P i := by
    intro P
    have := (Finset.range (P + 1)).eventually_all.2 fun Q _ ↦
      hF.eventually_isApproximate Q (hδ Q)
    filter_upwards [this] with i hi Q hQ
    exact hi Q (Finset.mem_range.2 (by omega))
  let Pidx : ℕ → ℕ := fun i ↦ Nat.findGreatest (fun P ↦ good P i) i
  let G : ℕ → ℝ → ℝ := fun i ↦
    if h : good (Pidx i) i then
      Classical.choose (hext (Pidx i) (δ (Pidx i)) (hδ _) σ (F i) (h (Pidx i) le_rfl) l u
        hl hl1 hu)
    else fun _ ↦ 0
  have hGspec : ∀ i (h : good (Pidx i) i),
      ContDiff ℝ ∞ (G i) ∧ EqOn (G i) (F i) phaseInterval ∧
        ∀ p ≤ Pidx i, ∀ x ∈ Icc l u,
          ‖iteratedDeriv (p + 1) (G i) x - iteratedDeriv p (modelPhase σ) x‖ ≤
            C (Pidx i) * δ (Pidx i) := by
    intro i h
    simp only [G, dif_pos h]
    exact Classical.choose_spec (hext (Pidx i) (δ (Pidx i)) (hδ _) σ (F i)
      (h (Pidx i) le_rfl) l u hl hl1 hu)
  have hgoodP : ∀ᶠ i in atTop, good (Pidx i) i := by
    filter_upwards [hgood 0] with i hi
    exact Nat.findGreatest_spec (P := fun P ↦ good P i) (Nat.zero_le i) hi
  have hPlarge : ∀ P, ∀ᶠ i in atTop, P ≤ Pidx i := by
    intro P
    filter_upwards [hgood P, eventually_ge_atTop P] with i hi hPi
    exact Nat.le_findGreatest (P := fun P ↦ good P i) hPi hi
  refine ⟨G, fun i ↦ ?_, ?_, ?_⟩
  · by_cases h : good (Pidx i) i
    · exact (hGspec i h).1
    · simp only [G, dif_neg h]
      exact contDiff_const
  · filter_upwards [hgoodP] with i hi
    exact (hGspec i hi).2.1
  · intro p ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hgoodP, hPlarge (max p M)] with i hi hPi x hx
    refine ((hGspec i hi).2.2 p (le_of_max_le_left hPi) x hx).trans ?_
    rw [hCδ]
    have hM' : (M : ℝ) ≤ Pidx i := by exact_mod_cast le_of_max_le_right hPi
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hM
    nlinarith
end Extension
section DualPhase
def dualPhase (H : ℝ → ℝ) (κ S : ℝ) (u : ℝ) : ℝ := -legendre H (κ * u) / S
private theorem contDiff_dualPhase {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) (κ S : ℝ) : ContDiff ℝ ∞ (dualPhase H κ S) :=
  ((contDiff_legendre hH hc hcurv).comp (contDiff_const.mul contDiff_id)).neg.div_const S
private theorem deriv_dualPhase {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) (κ S : ℝ) :
    deriv (dualPhase H κ S) = fun u ↦ κ / S * phaseInverse H (κ * u) := by
  funext u
  have h1 : HasDerivAt (fun u ↦ κ * u) κ u := by
    simpa using (hasDerivAt_id u).const_mul κ
  have h : HasDerivAt (dualPhase H κ S) (-(-phaseInverse H (κ * u) * κ) / S) u :=
    ((hasDerivAt_legendre hH hc hcurv (κ * u)).comp u h1).neg.div_const S
  rw [h.deriv]
  ring
namespace RegularizedPhases
variable {σ a b : ℝ} {G H : ℕ → ℝ → ℝ} {H₀ : ℝ → ℝ}
private theorem phaseInverse_lim_eq (hR : RegularizedPhases σ a b G H H₀) (hσ : 0 < σ)
    (ha : 0 < a) (hab : a < b) {ν : ℝ} (hν : ν ∈ Icc (b ^ (-σ)) (a ^ (-σ))) :
    phaseInverse H₀ ν = ν ^ (-1 / σ) := by
  obtain ⟨c, C, hc, -, hcurv₀⟩ := hR.curv
  obtain ⟨-, hinv, -⟩ := phaseInverse_spec hR.smooth_lim hc (fun x ↦ (hcurv₀ x).2)
  have hb : 0 < b := ha.trans hab
  have hν0 : 0 < ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hb _) hν.1
  set x := ν ^ (-1 / σ) with hx_def
  have hxa : a ≤ x := by
    have := Real.rpow_le_rpow_of_nonpos hν0 hν.2 (show -1 / σ ≤ 0 by
      have : 0 < 1 / σ := by positivity
      rw [neg_div]; linarith)
    rwa [← Real.rpow_mul ha.le, show -σ * (-1 / σ) = 1 by field_simp, Real.rpow_one] at this
  have hxb : x ≤ b := by
    have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb _) hν.1 (show -1 / σ ≤ 0 by
      have : 0 < 1 / σ := by positivity
      rw [neg_div]; linarith)
    rwa [← Real.rpow_mul hb.le, show -σ * (-1 / σ) = 1 by field_simp, Real.rpow_one] at this
  have hderiv : deriv H₀ x = ν := by
    rw [hR.model ⟨hxa, hxb⟩, modelPhase, hx_def, ← Real.rpow_mul hν0.le,
      show -1 / σ * -σ = 1 by field_simp, Real.rpow_one]
  rw [← hderiv, hinv]
private theorem tendsto_phaseInverse_sub (hR : RegularizedPhases σ a b G H H₀) (ν : ℕ → ℝ) :
    Tendsto (fun i ↦ phaseInverse (H i) (ν i) - phaseInverse H₀ (ν i)) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hcurv, hcurv₀⟩ := hR.curv
  have hspec := fun i ↦ phaseInverse_spec (hR.smooth i) hc (fun x ↦ (hcurv i x).2)
  have hspec₀ := phaseInverse_spec hR.smooth_lim hc (fun x ↦ (hcurv₀ x).2)
  have hd₀ : ∀ x, deriv (deriv H₀) x ≤ -c := fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hcurv₀ x).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR.conv 1 le_rfl (ε * c / 2) (by positivity)] with i hi
  rw [dist_zero_right]
  set y := phaseInverse (H i) (ν i)
  have hy : deriv (H i) y = ν i := (hspec i).2.2 _
  have hy₀ : phaseInverse H₀ (deriv H₀ y) = y := hspec₀.2.1 y
  have hlip := abs_inverse_sub_le_of_neg
    ((hR.smooth_lim.deriv' (n := ∞)).differentiable (by simp)) hc hd₀ hspec₀.2.2
    (deriv H₀ y) (ν i)
  rw [hy₀] at hlip
  have hclose := hi y
  simp only [iteratedDeriv_one] at hclose
  rw [Real.norm_eq_abs]
  calc |y - phaseInverse H₀ (ν i)| ≤ |deriv H₀ y - ν i| / c := hlip
    _ = ‖deriv (H i) y - deriv H₀ y‖ / c := by
        rw [← hy, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ (ε * c / 2) / c := div_le_div_of_nonneg_right hclose hc.le
    _ < ε := by
        rw [show ε * c / 2 / c = ε / 2 by field_simp]
        linarith
private theorem derivativesClose_phaseInverse (hR : RegularizedPhases σ a b G H H₀) {ν : ℕ → ℝ}
    (hν : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖ν i‖)) (n : ℕ) :
    DerivativesClose (fun i ↦ phaseInverse (H i)) (fun _ ↦ phaseInverse H₀) ν ν n := by
  obtain ⟨c, C, hc, hcurv, hcurv₀⟩ := hR.curv
  have hspec := fun i ↦ phaseInverse_spec (hR.smooth i) hc (fun x ↦ (hcurv i x).2)
  have hspec₀ := phaseInverse_spec hR.smooth_lim hc (fun x ↦ (hcurv₀ x).2)
  have hd₀ : ∀ x, deriv (deriv H₀) x ≤ -c := fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hcurv₀ x).2
  have h0 : (Expdb.IsEqUpToInfinitesimal ((fun i ↦ phaseInverse (H i) (ν i))) ((fun i ↦ phaseInverse H₀ (ν i))) ∧
      VariableObject.IsBounded (fun i ↦ phaseInverse H₀ (ν i))) := by
    refine ⟨(isEqUpToInfinitesimal_iff_tendsto_sub _ _).2 (hR.tendsto_phaseInverse_sub ν), ?_⟩
    obtain ⟨B, hB⟩ := hν
    refine ⟨|phaseInverse H₀ 0| + B / c, ?_⟩
    filter_upwards [hB] with i hi
    have hlip := abs_inverse_sub_le_of_neg
      ((hR.smooth_lim.deriv' (n := ∞)).differentiable (by simp)) hc hd₀ hspec₀.2.2
      (ν i) 0
    rw [Real.norm_eq_abs]
    calc |phaseInverse H₀ (ν i)| ≤ |phaseInverse H₀ (ν i) - phaseInverse H₀ 0| +
          |phaseInverse H₀ 0| := by
          have := abs_add_le (phaseInverse H₀ (ν i) - phaseInverse H₀ 0) (phaseInverse H₀ 0)
          simpa using this
      _ ≤ |ν i - 0| / c + |phaseInverse H₀ 0| := add_le_add hlip le_rfl
      _ ≤ B / c + |phaseInverse H₀ 0| := by
          apply add_le_add _ le_rfl
          rw [sub_zero]
          exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hi) hc.le
      _ = _ := by ring
  have hcurvature : DerivativesClose (fun i ↦ deriv (deriv (H i))) (fun _ ↦ deriv (deriv H₀))
      (fun i ↦ phaseInverse (H i) (ν i)) (fun i ↦ phaseInverse H₀ (ν i)) n := by
    have h2 : ∀ (F : ℝ → ℝ), deriv (deriv F) = iteratedDeriv 2 F := fun F ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [h2]
    apply DerivativesClose.of_uniform
    · rw [← h2]
      exact ((hR.smooth_lim.deriv' (n := ∞))).deriv' (n := ∞)
    · intro k ε hε
      filter_upwards [hR.conv (k + 2) (by omega) ε hε] with i hi x
      simpa only [iteratedDeriv_iteratedDeriv] using hi x
    · intro k
      obtain ⟨K, hK⟩ := hR.bdd (k + 2) (by omega)
      refine ⟨K, fun x ↦ ?_⟩
      simpa only [iteratedDeriv_iteratedDeriv] using hK x
    · exact hR.tendsto_phaseInverse_sub ν
  have hinv := DerivativesClose.inverse (X := fun i ↦ phaseInverse (H i))
    (X' := fun _ ↦ phaseInverse H₀) (Y := fun i ↦ deriv (H i)) (Y' := fun _ ↦ deriv H₀)
    (x := ν) (x' := ν) (n := n)
    (fun i ↦ (hspec i).1) (fun _ ↦ hspec₀.1)
    (fun i ↦ (hR.smooth i).deriv' (n := ∞))
    (fun _ ↦ hR.smooth_lim.deriv' (n := ∞))
    (fun i y ↦ (hspec i).2.2 y) (fun _ y ↦ hspec₀.2.2 y) hcurvature h0.1 h0.2 hc
    (Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs]
      have := hd₀ (phaseInverse H₀ (ν i))
      rw [abs_of_neg (by linarith)]
      linarith)
  exact hinv.mono (Nat.le_succ n)
theorem isModelPhaseFunctionWith_dualPhase (hR : RegularizedPhases σ a b G H H₀)
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) {κ : ℝ} (hκ : 0 < κ) (hlo : b ^ (-σ) < κ)
    (hhi : 2 * κ < a ^ (-σ)) :
    IsModelPhaseFunctionWith (fun i ↦ dualPhase (H i) κ (κ ^ (1 - 1 / σ))) (1 / σ) := by
  obtain ⟨c, C, hc, hcurv, hcurv₀⟩ := hR.curv
  set S := κ ^ (1 - 1 / σ) with hS_def
  have hS : 0 < S := Real.rpow_pos_of_pos hκ _
  have hsmooth : ∀ i, ContDiff ℝ ∞ (dualPhase (H i) κ S) := fun i ↦
    contDiff_dualPhase (hR.smooth i) hc (fun x ↦ (hcurv i x).2) κ S
  have hψs : ∀ i, ContDiff ℝ ∞ (phaseInverse (H i)) := fun i ↦
    (phaseInverse_spec (hR.smooth i) hc (fun x ↦ (hcurv i x).2)).1
  have hψ₀s : ContDiff ℝ ∞ (phaseInverse H₀) :=
    (phaseInverse_spec hR.smooth_lim hc (fun x ↦ (hcurv₀ x).2)).1
  have hder : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → ∀ (p : ℕ) (u : ℝ),
      iteratedDeriv p (fun u ↦ κ / S * ψ (κ * u)) u =
        κ / S * (κ ^ p * iteratedDeriv p ψ (κ * u)) := by
    intro ψ hψ p u
    rw [iteratedDeriv_const_mul (f := fun u ↦ ψ (κ * u)) _ ((hψ.comp (contDiff_const.mul
      contDiff_id)).contDiffAt.of_le
      (by exact_mod_cast le_top))]
    rw [iteratedDeriv_comp_const_mul (hψ.of_le (by exact_mod_cast le_top)) κ]
  set U : Set ℝ := Ioo (b ^ (-σ) / κ) (a ^ (-σ) / κ) with hU_def
  have hUopen : IsOpen U := isOpen_Ioo
  have hIU : phaseInterval ⊆ U := by
    intro u hu
    constructor
    · rw [div_lt_iff₀ hκ]
      nlinarith [hu.1]
    · rw [lt_div_iff₀ hκ]
      nlinarith [hu.2]
  have hrefeq : ∀ u ∈ U, modelPhase (1 / σ) u = κ / S * phaseInverse H₀ (κ * u) := by
    intro u hu
    have hκu : κ * u ∈ Icc (b ^ (-σ)) (a ^ (-σ)) := by
      constructor
      · have := hu.1
        rw [div_lt_iff₀ hκ] at this
        linarith
      · have := hu.2
        rw [lt_div_iff₀ hκ] at this
        linarith
    have hu0 : 0 < u := by
      have hb0 : 0 < b ^ (-σ) / κ := div_pos (Real.rpow_pos_of_pos (ha.trans hab) _) hκ
      linarith [hu.1]
    rw [hR.phaseInverse_lim_eq hσ ha hab hκu, Real.mul_rpow hκ.le hu0.le, modelPhase, hS_def]
    rw [show -(1 / σ) = -1 / σ by ring]
    rw [show κ / κ ^ (1 - 1 / σ) * (κ ^ (-1 / σ) * u ^ (-1 / σ)) =
      (κ ^ (1 : ℝ) / κ ^ (1 - 1 / σ) * κ ^ (-1 / σ)) * u ^ (-1 / σ) by rw [Real.rpow_one]; ring]
    rw [div_mul_eq_mul_div, ← Real.rpow_add hκ, ← Real.rpow_sub hκ,
      show (1 : ℝ) + -1 / σ - (1 - 1 / σ) = 0 by ring, Real.rpow_zero, one_mul]
  refine ⟨fun i ↦ (hsmooth i).contDiffOn, ?_⟩
  intro p u
  rw [VariableObject.IsInfinitesimal]
  set x : ℕ → ℝ := fun i ↦ κ * (u i : ℝ) with hx_def
  have hxb : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ‖x i‖) := by
    refine ⟨κ * 2, ?_⟩
    simp only [eventually_map]
    exact Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have := (u i).2.1
        simp only [hx_def]
        positivity)]
      simp only [hx_def]
      nlinarith [(u i).2.2]
  have hderivatives := (hR.derivativesClose_phaseInverse hxb p) p le_rfl
  have hlim := ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).1 hderivatives.1).const_mul
    (κ / S * κ ^ p)
  rw [mul_zero] at hlim
  have hlim' := hlim.norm
  rw [norm_zero] at hlim'
  refine hlim'.congr fun i ↦ ?_
  congr 1
  have hu : (u i : ℝ) ∈ phaseInterval := (u i).2
  simp only [modelPhaseError_apply, modelPhaseErrorAt]
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_phaseInterval
      ((hsmooth i).contDiffAt.of_le (by exact_mod_cast le_top)) hu,
    iteratedDerivWithin_eq_iteratedDeriv (f := modelPhase (1 / σ)) uniqueDiffOn_phaseInterval
      (show ContDiffAt ℝ p (modelPhase (1 / σ)) (u i : ℝ) from
        Real.contDiffAt_rpow_const_of_ne (ne_of_gt (lt_of_lt_of_le one_pos hu.1))) hu]
  rw [iteratedDeriv_succ', deriv_dualPhase (hR.smooth i) hc (fun x ↦ (hcurv i x).2),
    hder _ (hψs i)]
  have hevent : modelPhase (1 / σ) =ᶠ[𝓝 (u i : ℝ)]
      fun u ↦ κ / S * phaseInverse H₀ (κ * u) := by
    filter_upwards [hUopen.mem_nhds (hIU hu)] with v hv
    exact hrefeq v hv
  rw [hevent.iteratedDeriv_eq, hder _ hψ₀s]
  simp only [hx_def]
  ring
end RegularizedPhases
end DualPhase
end
end Expdb.BProcess
end
end

/- ## Expdb.Mathlib.FourierCompletion -/
section
section
open scoped FourierTransform
noncomputable section
namespace Expdb
private theorem norm_fourierChar_sub_one (x : ℝ) :
    ‖(𝐞 x : ℂ) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [Real.fourierChar_apply]
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm Complex.I,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h
private theorem fourierChar_sub_one_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤ ‖(𝐞 x : ℂ) - 1‖ := by
  rw [norm_fourierChar_sub_one]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hx) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hs]
  by_cases hh : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * x)
      (by positivity) (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [he] at h
    linarith
  · rw [min_eq_right (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * (1 - x))
      (by positivity) (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [he, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at h
    linarith
private theorem norm_geometric_interval_le (z : ℂ) (hz : ‖z‖ = 1) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b, z ^ n‖ * ‖z - 1‖ ≤ 2 := by
  by_cases hab : a ≤ b
  · rw [← norm_mul, ← Finset.Ico_add_one_right_eq_Icc,
      geom_sum_Ico_mul z (by omega)]
    calc
      ‖z ^ (b + 1) - z ^ a‖ ≤ ‖z ^ (b + 1)‖ + ‖z ^ a‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_pow, hz, one_pow]; norm_num
  · simp [Finset.Icc_eq_empty hab]
private def intervalCoefficient (q a b j : ℕ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ n ∈ Finset.Icc a b, (𝐞 ((j : ℝ) * n / q) : ℂ)
private theorem coefficient_zero_le {q a b : ℕ} (hq : 0 < q) (hb : b < q) :
    ‖intervalCoefficient q a b 0‖ ≤ 1 := by
  simp only [intervalCoefficient, Nat.cast_zero, zero_mul, zero_div,
    Finset.sum_const, nsmul_eq_mul,
    norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).2
  have hc : (Finset.Icc a b).card ≤ q := by rw [Nat.card_Icc]; omega
  simpa using (show ((Finset.Icc a b).card : ℝ) ≤ q by exact_mod_cast hc)
private theorem coefficient_nonzero_le {q a b j : ℕ} (hj : 0 < j) (hjq : j < q) :
    ‖intervalCoefficient q a b j‖ ≤ 1 / (j : ℝ) + 1 / ((q - j : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (hj.trans hjq)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hdiff : (0 : ℝ) < (q : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < q := by exact_mod_cast hjq
    linarith
  let x : ℝ := (j : ℝ) / q
  have hx : 0 < x := div_pos hjr hq
  have hx1 : x < 1 := (div_lt_one hq).2 (by exact_mod_cast hjq)
  have he (n : ℕ) : (𝐞 ((j : ℝ) * n / q) : ℂ) = (𝐞 x : ℂ) ^ n := by
    have hh := AddChar.map_nsmul_eq_pow Real.fourierChar n x
    have hn : n • x = (j : ℝ) * n / q := by simp only [nsmul_eq_mul, x]; ring
    rw [hn] at hh
    exact congrArg (fun z : Circle ↦ (z : ℂ)) hh
  have hgeom := norm_geometric_interval_le (𝐞 x : ℂ) (Circle.norm_coe _) a b
  have hlower := fourierChar_sub_one_lower hx.le hx1.le
  have hm : 0 < min x (1 - x) := lt_min hx (by linarith)
  have hbnd : ‖∑ n ∈ Finset.Icc a b, (𝐞 x : ℂ) ^ n‖ ≤ 1 / (2 * min x (1 - x)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [norm_nonneg (∑ n ∈ Finset.Icc a b, (𝐞 x : ℂ) ^ n)]
  simp only [intervalCoefficient, he, norm_mul, norm_inv, Complex.norm_natCast]
  have hd : ((q - j : ℕ) : ℝ) = (q : ℝ) - j := Nat.cast_sub hjq.le
  rw [hd]
  calc
    (q : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc a b, (𝐞 x : ℂ) ^ n‖ ≤
        (q : ℝ)⁻¹ * (1 / (2 * min x (1 - x))) :=
      mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hq.le)
    _ ≤ 1 / (j : ℝ) + 1 / ((q : ℝ) - j) := by
      by_cases hh : x ≤ 1 - x
      · rw [min_eq_left hh]
        dsimp [x]
        field_simp
        nlinarith
      · rw [min_eq_right (le_of_not_ge hh)]
        dsimp [x]
        field_simp
        nlinarith
private theorem coefficient_mass_le {q a b : ℕ} (hq : 0 < q) (hb : b < q) :
    ∑ j ∈ Finset.range q, ‖intervalCoefficient q a b j‖ ≤ 3 + 2 * Real.log q := by
  have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hsum := Finset.sum_le_sum (fun (j : ℕ) (hj : j ∈ Finset.Ico 1 q) ↦ coefficient_nonzero_le
    (by have := (Finset.mem_Ico.mp hj).1; omega) (Finset.mem_Ico.mp hj).2 (a := a) (b := b))
  have hreverse : ∑ j ∈ Finset.Ico 1 q, 1 / ((q - j : ℕ) : ℝ) =
      ∑ j ∈ Finset.Ico 1 q, 1 / (j : ℝ) := by
    simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] using
      (Finset.sum_Ico_reflect (fun j ↦ 1 / (j : ℝ)) 1 (n := q) (m := q) (by omega))
  rw [Finset.sum_add_distrib, hreverse] at hsum
  have hharm : ∑ j ∈ Finset.Ico 1 q, 1 / (j : ℝ) ≤ 1 + Real.log q := by
    have h := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast, one_div] at h ⊢
    apply le_trans ?_ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ _
      positivity
  linarith [coefficient_zero_le (a := a) hq hb]
private theorem stdAddChar_mul_nat {q : ℕ} [NeZero q] (h : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (h * (n : ZMod q)) = (𝐞 ((h.val : ℝ) * n / q) : ℂ) := by
  rw [← h.natCast_zmod_val, ← Nat.cast_mul, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast, Real.fourierChar_apply]
  push_cast
  rw [ZMod.val_natCast_of_lt h.val_lt]
  congr 1
  ring
private theorem sum_character_eq {q m n : ℕ} [NeZero q] (hm : m < q) (hn : n < q) :
    ∑ j ∈ Finset.range q,
      (𝐞 ((j : ℝ) * m / q) : ℂ) * (𝐞 (-((j : ℝ) * n / q)) : ℂ) =
      if m = n then (q : ℂ) else 0 := by
  have he (h : ZMod q) : ZMod.stdAddChar (h * ((m : ZMod q) - (n : ZMod q))) =
      (𝐞 ((h.val : ℝ) * m / q) : ℂ) * (𝐞 (-((h.val : ℝ) * n / q)) : ℂ) := by
    rw [mul_sub, AddChar.map_sub_eq_div, stdAddChar_mul_nat, stdAddChar_mul_nat]
    rw [← Circle.coe_div, ← AddChar.map_sub_eq_div, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
  have hsum := AddChar.sum_mulShift ((m : ZMod q) - (n : ZMod q)) (ZMod.isPrimitive_stdAddChar q)
  have hzero : (m : ZMod q) - (n : ZMod q) = 0 ↔ m = n := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      simpa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] using hv
    · rintro rfl
      rfl
  simp only [hzero, ZMod.card, Nat.cast_ite, Nat.cast_zero] at hsum
  rw [← hsum]
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv.symm
  intro h
  rw [he]
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl
private theorem interval_completion_identity {q A B a b : ℕ} [NeZero q]
    (hAa : A ≤ a) (hbB : b ≤ B) (hBq : B < q) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc a b, f n =
      ∑ j ∈ Finset.range q, intervalCoefficient q a b j *
        ∑ n ∈ Finset.Icc A B, f n * (𝐞 (-((j : ℝ) * n / q)) : ℂ) := by
  classical
  simp only [intervalCoefficient]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range q) (t := Finset.Icc a b)]
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc A B) :
      ∑ m ∈ Finset.Icc a b, ∑ j ∈ Finset.range q,
        ((q : ℂ)⁻¹ * (𝐞 ((j : ℝ) * m / q) : ℂ)) *
          (f n * (𝐞 (-((j : ℝ) * n / q)) : ℂ)) =
      if n ∈ Finset.Icc a b then f n else 0 := by
    have hnq : n < q := (Finset.mem_Icc.mp hn).2.trans_lt hBq
    have ht (m : ℕ) (hm : m ∈ Finset.Icc a b) :
        ∑ j ∈ Finset.range q,
          ((q : ℂ)⁻¹ * (𝐞 ((j : ℝ) * m / q) : ℂ)) *
            (f n * (𝐞 (-((j : ℝ) * n / q)) : ℂ)) =
          if m = n then f n else 0 := by
      have hmq : m < q := (Finset.mem_Icc.mp hm).2.trans hbB |>.trans_lt hBq
      calc
        _ = (q : ℂ)⁻¹ * f n * (∑ j ∈ Finset.range q,
            (𝐞 ((j : ℝ) * m / q) : ℂ) * (𝐞 (-((j : ℝ) * n / q)) : ℂ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [sum_character_eq hmq hnq]
          have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
          split_ifs
          · rw [mul_assoc, mul_comm (f n) (q : ℂ), ← mul_assoc,
              inv_mul_cancel₀ hqne, one_mul]
          · simp
    simp_rw [Finset.sum_congr rfl ht]
    simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega
theorem exists_norm_sum_Icc_le_log_mul_twist {q A B a b : ℕ}
    (hq : 0 < q) (hAa : A ≤ a) (hbB : b ≤ B) (hBq : B < q) (f : ℕ → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ‖∑ n ∈ Finset.Icc a b, f n‖ ≤ (3 + 2 * Real.log q) *
        ‖∑ n ∈ Finset.Icc A B, f n * (𝐞 (-(r * n)) : ℂ)‖ := by
  let : NeZero q := ⟨hq.ne'⟩
  let S (j : ℕ) : ℝ := ‖∑ n ∈ Finset.Icc A B, f n * (𝐞 (-((j : ℝ) * n / q)) : ℂ)‖
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range q) S (by simp; omega)
  refine ⟨(j : ℝ) / q, (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ?_, ?_⟩
  · apply (div_le_one (by exact_mod_cast hq : (0 : ℝ) < q)).2
    exact_mod_cast (Finset.mem_range.mp hj).le
  have hS : 0 ≤ S j := norm_nonneg _
  have he : ∑ n ∈ Finset.Icc A B, f n * (𝐞 (-((j : ℝ) / q * n)) : ℂ) =
      ∑ n ∈ Finset.Icc A B, f n * (𝐞 (-((j : ℝ) * n / q)) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _
    congr 3
    ring
  rw [he]
  calc
    _ = ‖∑ k ∈ Finset.range q, intervalCoefficient q a b k *
        ∑ n ∈ Finset.Icc A B, f n * (𝐞 (-((k : ℝ) * n / q)) : ℂ)‖ := by
      rw [interval_completion_identity hAa hbB hBq]
    _ ≤ ∑ k ∈ Finset.range q, ‖intervalCoefficient q a b k‖ * S k := by
      exact (norm_sum_le _ _).trans_eq (by simp [S])
    _ ≤ ∑ k ∈ Finset.range q, ‖intervalCoefficient q a b k‖ * S j := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hmax k hk) (norm_nonneg _)
    _ = (∑ k ∈ Finset.range q, ‖intervalCoefficient q a b k‖) * S j :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (3 + 2 * Real.log q) * S j :=
      mul_le_mul_of_nonneg_right (coefficient_mass_le hq (hbB.trans_lt hBq)) hS
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.SmoothCompletion -/
section
section
namespace Expdb
open scoped FourierTransform
noncomputable section
def phaseCutoff : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
lemma phaseCutoff_eq_one {x : ℝ} (hx : x ∈ phaseInterval) : phaseCutoff x = 1 := by
  apply phaseCutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 2 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 2
  constructor <;> linarith [hx.1, hx.2]
lemma support_phaseCutoff :
    Function.support (phaseCutoff : ℝ → ℝ) = Set.Ioo (3 / 4 : ℝ) (9 / 4) := by
  rw [phaseCutoff.support_eq]
  ext x
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  change (-((3 / 4 : ℝ)) < x - 3 / 2 ∧ x - 3 / 2 < 3 / 4) ↔ _
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
lemma phaseCutoff_eq_zero {x : ℝ} (hx : x ∉ Set.Ioo (3 / 4 : ℝ) (9 / 4)) :
    phaseCutoff x = 0 := by
  rw [← support_phaseCutoff] at hx
  exact Function.notMem_support.1 hx
theorem exists_norm_exponentialSumAt_le_smooth_twist
    (F : ℝ → ℝ) (T : ℝ) {N : ℝ} (hN : 0 < N)
    {q A B a b : ℕ} (hq : 0 < q) (hAa : A ≤ a) (hbB : b ≤ B) (hBq : B < q)
    (hNa : N ≤ a) (hbN : (b : ℝ) ≤ 2 * N) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ‖exponentialSumAt F T N a b‖ ≤ (3 + 2 * Real.log q) *
        ‖∑ n ∈ Finset.Icc A B, (phaseCutoff ((n : ℝ) / N) : ℂ) *
          (𝐞 (T * F ((n : ℝ) / N) - r * n) : ℂ)‖ := by
  let f : ℕ → ℂ := fun n => (phaseCutoff ((n : ℝ) / N) : ℂ) *
    (𝐞 (T * F ((n : ℝ) / N)) : ℂ)
  have heq : (∑ n ∈ Finset.Icc a b, f n) = exponentialSumAt F T N a b := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hx : (n : ℝ) / N ∈ phaseInterval := by
      constructor
      · apply (le_div_iff₀ hN).2
        simpa only [one_mul] using hNa.trans (by exact_mod_cast hn'.1)
      · exact (div_le_iff₀ hN).2 (by
          simpa only [mul_comm] using (show (n : ℝ) ≤ b by exact_mod_cast hn'.2).trans hbN)
    simp only [f, phaseCutoff_eq_one hx, Complex.ofReal_one, one_mul, oscillatory]
  obtain ⟨r, hr, hr', hcomplete⟩ :=
    exists_norm_sum_Icc_le_log_mul_twist hq hAa hbB hBq f
  refine ⟨r, hr, hr', ?_⟩
  rw [heq] at hcomplete
  convert hcomplete using 2
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp [f]
  rw [mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
end
end Expdb
end
end

/- ## Expdb.Mathlib.Poisson -/
section
section
namespace Expdb
open MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable section
theorem poisson_scaled (f : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) :
    (∑' n : ℤ, f ((n : ℝ) / N)) =
      N • ∑' m : ℤ, ∫ u : ℝ, 𝐞 (-(u * (N * m))) • f u := by
  let e : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ N⁻¹ (inv_ne_zero hN.ne')).toContinuousLinearEquiv
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg (x : ℝ) : g x = f (x / N) := by
    change f (N⁻¹ * x) = f (x / N)
    rw [div_eq_mul_inv, mul_comm]
  have hfourier (m : ℤ) :
      (𝓕 g) (m : ℝ) = N • ∫ u : ℝ, 𝐞 (-(u * (N * m))) • f u := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    have h := Measure.integral_comp_mul_left
      (fun u : ℝ => 𝐞 (-(u * (N * m))) • f u) N⁻¹
    simp only [inv_inv, abs_of_pos hN] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with x
    rw [hg]
    congr 2
    · field_simp
    · rw [div_eq_mul_inv, mul_comm]
  have h := g.tsum_eq_tsum_fourier 0
  simp only [zero_add, hg, AddCircle.coe_zero, fourier_eval_zero, mul_one] at h
  rw [h, tsum_congr hfourier, tsum_const_smul'']
end
end Expdb
end
end

/- ## Expdb.Mathlib.NonstationaryPhase

Adapted from `Proof/MRTNonstationaryPhaseTwoIBP.lean` in
[`jconorgrogan/prime-minor-arcs-2-15`](https://github.com/jconorgrogan/prime-minor-arcs-2-15)
at commit `f369f267b4dcfebf010c8e7baa2c9602e2960eba`, licensed under Apache-2.0
(see the root LICENSE).
-/
section
section
namespace Expdb.NonstationaryPhase
open MeasureTheory Set Filter Topology Complex
open scoped ContDiff FourierTransform
noncomputable section
theorem two_integration_by_parts_identity
    {a b : ℝ} {E Ed q qd qdd amplitude amplitude' amplitude'' : ℝ → ℂ}
    (hab : a ≤ b)
    (hE : ∀ w ∈ Set.Icc a b, HasDerivAt E (Ed w) w)
    (hq : ∀ w ∈ Set.Icc a b, HasDerivAt q (qd w) w)
    (hqd : ∀ w ∈ Set.Icc a b, HasDerivAt qd (qdd w) w)
    (ha : ∀ w ∈ Set.Icc a b, HasDerivAt amplitude (amplitude' w) w)
    (ha' : ∀ w ∈ Set.Icc a b, HasDerivAt amplitude' (amplitude'' w) w)
    (hEdCont : ContinuousOn Ed (Set.Icc a b))
    (hqddCont : ContinuousOn qdd (Set.Icc a b))
    (ha''Cont : ContinuousOn amplitude'' (Set.Icc a b))
    (hinverse : ∀ w ∈ Set.Icc a b, q w * Ed w = E w)
    (ha_left : amplitude a = 0) (ha_right : amplitude b = 0)
    (ha'_left : amplitude' a = 0) (ha'_right : amplitude' b = 0) :
    (∫ w : ℝ in a..b, E w * amplitude w) =
      ∫ w : ℝ in a..b,
        (((amplitude'' w * q w + amplitude' w * qd w) +
              (amplitude' w * qd w + amplitude w * qdd w)) * q w +
          (amplitude' w * q w + amplitude w * qd w) * qd w) * E w := by
  let u : ℝ → ℂ := fun w ↦ amplitude w * q w
  let ud : ℝ → ℂ := fun w ↦ amplitude' w * q w + amplitude w * qd w
  let udd : ℝ → ℂ := fun w ↦
    (amplitude'' w * q w + amplitude' w * qd w) +
      (amplitude' w * qd w + amplitude w * qdd w)
  let v : ℝ → ℂ := fun w ↦ ud w * q w
  let vd : ℝ → ℂ := fun w ↦ udd w * q w + ud w * qd w
  have hu : ∀ w ∈ Set.Icc a b, HasDerivAt u (ud w) w := by
    intro w hw
    exact (ha w hw).mul (hq w hw)
  have hud : ∀ w ∈ Set.Icc a b, HasDerivAt ud (udd w) w := by
    intro w hw
    exact (ha' w hw).mul (hq w hw) |>.add ((ha w hw).mul (hqd w hw))
  have hv : ∀ w ∈ Set.Icc a b, HasDerivAt v (vd w) w := by
    intro w hw
    exact (hud w hw).mul (hq w hw)
  have hECont : ContinuousOn E (Set.Icc a b) :=
    fun w hw ↦ (hE w hw).continuousAt.continuousWithinAt
  have hqCont : ContinuousOn q (Set.Icc a b) :=
    fun w hw ↦ (hq w hw).continuousAt.continuousWithinAt
  have hqdCont : ContinuousOn qd (Set.Icc a b) :=
    fun w hw ↦ (hqd w hw).continuousAt.continuousWithinAt
  have haCont : ContinuousOn amplitude (Set.Icc a b) :=
    fun w hw ↦ (ha w hw).continuousAt.continuousWithinAt
  have ha'Cont : ContinuousOn amplitude' (Set.Icc a b) :=
    fun w hw ↦ (ha' w hw).continuousAt.continuousWithinAt
  have huCont : ContinuousOn u (Set.Icc a b) := haCont.mul hqCont
  have hudCont : ContinuousOn ud (Set.Icc a b) :=
    (ha'Cont.mul hqCont).add (haCont.mul hqdCont)
  have huddCont : ContinuousOn udd (Set.Icc a b) :=
    ((ha''Cont.mul hqCont).add (ha'Cont.mul hqdCont)).add
      ((ha'Cont.mul hqdCont).add (haCont.mul hqddCont))
  have hvCont : ContinuousOn v (Set.Icc a b) := hudCont.mul hqCont
  have hvdCont : ContinuousOn vd (Set.Icc a b) :=
    (huddCont.mul hqCont).add (hudCont.mul hqdCont)
  have hiEd : IntervalIntegrable Ed volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using hEdCont
  have hiud : IntervalIntegrable ud volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using hudCont
  have hivd : IntervalIntegrable vd volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using hvdCont
  have hibp1 : (∫ w : ℝ in a..b, u w * Ed w) =
      u b * E b - u a * E a - ∫ w : ℝ in a..b, ud w * E w := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (by simpa [Set.uIcc_of_le hab] using hu)
      (by simpa [Set.uIcc_of_le hab] using hE) hiud hiEd
  have hibp2 : (∫ w : ℝ in a..b, v w * Ed w) =
      v b * E b - v a * E a - ∫ w : ℝ in a..b, vd w * E w := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (by simpa [Set.uIcc_of_le hab] using hv)
      (by simpa [Set.uIcc_of_le hab] using hE) hivd hiEd
  have hfirstIntegrand : ∀ w ∈ Set.uIcc a b,
      E w * amplitude w = u w * Ed w := by
    intro w hw
    have hw' : w ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hw
    unfold u
    rw [mul_assoc, hinverse w hw']
    ac_rfl
  have hsecondIntegrand : ∀ w ∈ Set.uIcc a b,
      ud w * E w = v w * Ed w := by
    intro w hw
    have hw' : w ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hw
    unfold v
    rw [mul_assoc, hinverse w hw']
  have huEnds : u a = 0 ∧ u b = 0 := by simp [u, ha_left, ha_right]
  have hudEnds : ud a = 0 ∧ ud b = 0 := by
    simp [ud, ha_left, ha_right, ha'_left, ha'_right]
  have hvEnds : v a = 0 ∧ v b = 0 := by simp [v, hudEnds]
  rw [intervalIntegral.integral_congr hfirstIntegrand, hibp1,
    huEnds.1, huEnds.2]
  simp only [zero_mul, sub_zero, zero_sub]
  rw [intervalIntegral.integral_congr hsecondIntegrand, hibp2,
    hvEnds.1, hvEnds.2]
  simp only [zero_mul, sub_zero, zero_sub, neg_neg]
  rfl
theorem norm_integral_le_two_ibp_budgets
    {a b A0 A1 A2 Q0 Q1 Q2 : ℝ}
    {E Ed q qd qdd amplitude amplitude' amplitude'' : ℝ → ℂ}
    (hab : a ≤ b)
    (hE : ∀ w ∈ Set.Icc a b, HasDerivAt E (Ed w) w)
    (hq : ∀ w ∈ Set.Icc a b, HasDerivAt q (qd w) w)
    (hqd : ∀ w ∈ Set.Icc a b, HasDerivAt qd (qdd w) w)
    (ha : ∀ w ∈ Set.Icc a b, HasDerivAt amplitude (amplitude' w) w)
    (ha' : ∀ w ∈ Set.Icc a b, HasDerivAt amplitude' (amplitude'' w) w)
    (hEdCont : ContinuousOn Ed (Set.Icc a b))
    (hqddCont : ContinuousOn qdd (Set.Icc a b))
    (ha''Cont : ContinuousOn amplitude'' (Set.Icc a b))
    (hinverse : ∀ w ∈ Set.Icc a b, q w * Ed w = E w)
    (ha_left : amplitude a = 0) (ha_right : amplitude b = 0)
    (ha'_left : amplitude' a = 0) (ha'_right : amplitude' b = 0)
    (hA0 : (∫ w : ℝ in a..b, ‖amplitude w‖) ≤ A0)
    (hA1 : (∫ w : ℝ in a..b, ‖amplitude' w‖) ≤ A1)
    (hA2 : (∫ w : ℝ in a..b, ‖amplitude'' w‖) ≤ A2)
    (hQ0 : ∀ w ∈ Set.Icc a b, ‖q w‖ ≤ Q0)
    (hQ1 : ∀ w ∈ Set.Icc a b, ‖qd w‖ ≤ Q1)
    (hQ2 : ∀ w ∈ Set.Icc a b, ‖qdd w‖ ≤ Q2)
    (hEUnit : ∀ w ∈ Set.Icc a b, ‖E w‖ = 1)
    (hQ0nonneg : 0 ≤ Q0) (hQ1nonneg : 0 ≤ Q1) (hQ2nonneg : 0 ≤ Q2) :
    ‖∫ w : ℝ in a..b, E w * amplitude w‖ ≤
      Q0 ^ 2 * A2 + 3 * Q0 * Q1 * A1 +
        (Q0 * Q2 + Q1 ^ 2) * A0 := by
  have hid := two_integration_by_parts_identity hab hE hq hqd ha ha'
    hEdCont hqddCont ha''Cont hinverse ha_left ha_right ha'_left ha'_right
  rw [hid]
  let vd : ℝ → ℂ := fun w ↦
    (((amplitude'' w * q w + amplitude' w * qd w) +
          (amplitude' w * qd w + amplitude w * qdd w)) * q w +
      (amplitude' w * q w + amplitude w * qd w) * qd w) * E w
  have hqCont : ContinuousOn q (Set.Icc a b) :=
    fun w hw ↦ (hq w hw).continuousAt.continuousWithinAt
  have hqdCont : ContinuousOn qd (Set.Icc a b) :=
    fun w hw ↦ (hqd w hw).continuousAt.continuousWithinAt
  have haCont : ContinuousOn amplitude (Set.Icc a b) :=
    fun w hw ↦ (ha w hw).continuousAt.continuousWithinAt
  have ha'Cont : ContinuousOn amplitude' (Set.Icc a b) :=
    fun w hw ↦ (ha' w hw).continuousAt.continuousWithinAt
  have hECont : ContinuousOn E (Set.Icc a b) :=
    fun w hw ↦ (hE w hw).continuousAt.continuousWithinAt
  have hvdCont : ContinuousOn vd (Set.Icc a b) := by
    unfold vd
    fun_prop
  have hivd : IntervalIntegrable vd volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using hvdCont
  have hmajorCont : ContinuousOn
      (fun w ↦ Q0 ^ 2 * ‖amplitude'' w‖ +
        3 * Q0 * Q1 * ‖amplitude' w‖ +
          (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖) (Set.Icc a b) := by
    fun_prop
  have himajor : IntervalIntegrable
      (fun w ↦ Q0 ^ 2 * ‖amplitude'' w‖ +
        3 * Q0 * Q1 * ‖amplitude' w‖ +
          (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using hmajorCont
  have hpoint : ∀ w ∈ Set.Icc a b,
      ‖vd w‖ ≤ Q0 ^ 2 * ‖amplitude'' w‖ +
        3 * Q0 * Q1 * ‖amplitude' w‖ +
          (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖ := by
    intro w hw
    have h0 := hQ0 w hw
    have h1 := hQ1 w hw
    have h2 := hQ2 w hw
    have ha2q : ‖amplitude'' w * q w‖ ≤ ‖amplitude'' w‖ * Q0 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
    have ha1qd : ‖amplitude' w * qd w‖ ≤ ‖amplitude' w‖ * Q1 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have ha0qdd : ‖amplitude w * qdd w‖ ≤ ‖amplitude w‖ * Q2 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have ha1q : ‖amplitude' w * q w‖ ≤ ‖amplitude' w‖ * Q0 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
    have ha0qd : ‖amplitude w * qd w‖ ≤ ‖amplitude w‖ * Q1 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hblock1 :
        ‖(amplitude'' w * q w + amplitude' w * qd w) +
            (amplitude' w * qd w + amplitude w * qdd w)‖ ≤
          (‖amplitude'' w‖ * Q0 + ‖amplitude' w‖ * Q1) +
            (‖amplitude' w‖ * Q1 + ‖amplitude w‖ * Q2) := by
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ha2q ha1qd))
        ((norm_add_le _ _).trans (add_le_add ha1qd ha0qdd)))
    have hblock2 :
        ‖amplitude' w * q w + amplitude w * qd w‖ ≤
          ‖amplitude' w‖ * Q0 + ‖amplitude w‖ * Q1 := by
      exact (norm_add_le _ _).trans (add_le_add ha1q ha0qd)
    have hraw :
        ‖vd w‖ ≤
          ((‖amplitude'' w‖ * Q0 + ‖amplitude' w‖ * Q1) +
            (‖amplitude' w‖ * Q1 + ‖amplitude w‖ * Q2)) * Q0 +
          (‖amplitude' w‖ * Q0 + ‖amplitude w‖ * Q1) * Q1 := by
      unfold vd
      rw [norm_mul, hEUnit w hw, mul_one]
      calc
        ‖(((amplitude'' w * q w + amplitude' w * qd w) +
              (amplitude' w * qd w + amplitude w * qdd w)) * q w +
            (amplitude' w * q w + amplitude w * qd w) * qd w)‖ ≤
            ‖((amplitude'' w * q w + amplitude' w * qd w) +
              (amplitude' w * qd w + amplitude w * qdd w)) * q w‖ +
              ‖(amplitude' w * q w + amplitude w * qd w) * qd w‖ :=
          norm_add_le _ _
        _ = ‖(amplitude'' w * q w + amplitude' w * qd w +
                (amplitude' w * qd w + amplitude w * qdd w))‖ * ‖q w‖ +
              ‖amplitude' w * q w + amplitude w * qd w‖ * ‖qd w‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ ((‖amplitude'' w‖ * Q0 + ‖amplitude' w‖ * Q1) +
              (‖amplitude' w‖ * Q1 + ‖amplitude w‖ * Q2)) * Q0 +
            (‖amplitude' w‖ * Q0 + ‖amplitude w‖ * Q1) * Q1 := by
          apply add_le_add
          · exact mul_le_mul hblock1 h0 (norm_nonneg _)
              (by positivity)
          · exact mul_le_mul hblock2 h1 (norm_nonneg _)
              (by positivity)
    calc
      ‖vd w‖ ≤ _ := hraw
      _ = Q0 ^ 2 * ‖amplitude'' w‖ +
          3 * Q0 * Q1 * ‖amplitude' w‖ +
            (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖ := by ring
  have hnorm : ‖∫ w : ℝ in a..b, vd w‖ ≤
      ∫ w : ℝ in a..b,
        (Q0 ^ 2 * ‖amplitude'' w‖ +
          3 * Q0 * Q1 * ‖amplitude' w‖ +
            (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖) := by
    calc
      ‖∫ w : ℝ in a..b, vd w‖ ≤ ∫ w : ℝ in a..b, ‖vd w‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ _ := intervalIntegral.integral_mono_on hab hivd.norm himajor hpoint
  have hA0nonneg : 0 ≤ A0 :=
    le_trans (intervalIntegral.integral_nonneg hab (fun _ _ ↦ norm_nonneg _)) hA0
  have hA1nonneg : 0 ≤ A1 :=
    le_trans (intervalIntegral.integral_nonneg hab (fun _ _ ↦ norm_nonneg _)) hA1
  have hA2nonneg : 0 ≤ A2 :=
    le_trans (intervalIntegral.integral_nonneg hab (fun _ _ ↦ norm_nonneg _)) hA2
  have hiA0 : IntervalIntegrable (fun w ↦ ‖amplitude w‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using haCont.norm
  have hiA1 : IntervalIntegrable (fun w ↦ ‖amplitude' w‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using ha'Cont.norm
  have hiA2 : IntervalIntegrable (fun w ↦ ‖amplitude'' w‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hab] using ha''Cont.norm
  calc
    ‖∫ w : ℝ in a..b, vd w‖ ≤ _ := hnorm
    _ = Q0 ^ 2 * (∫ w : ℝ in a..b, ‖amplitude'' w‖) +
        3 * Q0 * Q1 * (∫ w : ℝ in a..b, ‖amplitude' w‖) +
          (Q0 * Q2 + Q1 ^ 2) * (∫ w : ℝ in a..b, ‖amplitude w‖) := by
      rw [show (fun w ↦ Q0 ^ 2 * ‖amplitude'' w‖ +
          3 * Q0 * Q1 * ‖amplitude' w‖ +
            (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖) =
          (fun w ↦ Q0 ^ 2 * ‖amplitude'' w‖ +
            (3 * Q0 * Q1 * ‖amplitude' w‖ +
              (Q0 * Q2 + Q1 ^ 2) * ‖amplitude w‖)) by
            funext w; ring,
        intervalIntegral.integral_add (hiA2.const_mul _)
          ((hiA1.const_mul _).add (hiA0.const_mul _)),
        intervalIntegral.integral_add (hiA1.const_mul _) (hiA0.const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    _ ≤ Q0 ^ 2 * A2 + 3 * Q0 * Q1 * A1 +
        (Q0 * Q2 + Q1 ^ 2) * A0 := by
      gcongr
private theorem eventually_zero_of_notMem {w : ℝ → ℝ} {a' b' x : ℝ}
    (hw0 : ∀ y, y ∉ Icc a' b' → w y = 0) (hx' : x < a' ∨ b' < x) :
    w =ᶠ[𝓝 x] fun _ ↦ 0 := by
  rcases hx' with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    exact hw0 y fun hm ↦ by linarith [hm.1, (show y < a' from hy)]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    exact hw0 y fun hm ↦ by linarith [hm.2, (show b' < y from hy)]
theorem norm_integral_nonstationary_le {H w : ℝ → ℝ} {lam ν d C2 C3 W a a' b' b : ℝ}
    (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b)
    (hH : ContDiff ℝ ∞ H) (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ x, x ∉ Icc a' b' → w x = 0)
    (hlam : 0 < lam) (hd : 0 < d)
    (hsep : ∀ x ∈ Icc a b, d ≤ |deriv H x - ν|)
    (h2 : ∀ x ∈ Icc a b, |iteratedDeriv 2 H x| ≤ C2)
    (h3 : ∀ x ∈ Icc a b, |iteratedDeriv 3 H x| ≤ C3)
    (hW : ∀ k ≤ 2, ∀ x, |iteratedDeriv k w x| ≤ W) :
    ‖∫ x : ℝ, (w x : ℂ) * 𝐞 (lam * (H x - ν * x))‖ ≤
      (b - a) * W * (1 + 3 * C2 / d + (C3 / d + 3 * C2 ^ 2 / d ^ 2)) / (lam ^ 2 * d ^ 2) := by
  have hab : a ≤ b := by linarith
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hC2 : 0 ≤ C2 := (abs_nonneg _).trans (h2 a haI)
  have hC3 : 0 ≤ C3 := (abs_nonneg _).trans (h3 a haI)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 (by norm_num) 0)
  set D1 := deriv H with hD1
  set D2 := deriv D1 with hD2
  set D3 := deriv D2 with hD3
  have hD1s : ContDiff ℝ ∞ D1 := (contDiff_infty_iff_deriv.1 hH).2
  have hD2s : ContDiff ℝ ∞ D2 := (contDiff_infty_iff_deriv.1 hD1s).2
  have hD3s : ContDiff ℝ ∞ D3 := (contDiff_infty_iff_deriv.1 hD2s).2
  have hHd : ∀ x, HasDerivAt H (D1 x) x := fun x ↦
    ((hH.differentiable (by simp)) x).hasDerivAt
  have hD1d : ∀ x, HasDerivAt D1 (D2 x) x := fun x ↦
    ((hD1s.differentiable (by simp)) x).hasDerivAt
  have hD2d : ∀ x, HasDerivAt D2 (D3 x) x := fun x ↦
    ((hD2s.differentiable (by simp)) x).hasDerivAt
  have hi2 : iteratedDeriv 2 H = D2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hi3 : iteratedDeriv 3 H = D3 := by
    rw [iteratedDeriv_succ, hi2]
  rw [hi2] at h2
  rw [hi3] at h3
  set w1 := deriv w with hw1
  set w2 := deriv w1 with hw2
  have hw1s : ContDiff ℝ ∞ w1 := (contDiff_infty_iff_deriv.1 hw).2
  have hw2s : ContDiff ℝ ∞ w2 := (contDiff_infty_iff_deriv.1 hw1s).2
  have hwd : ∀ x, HasDerivAt w (w1 x) x := fun x ↦
    ((hw.differentiable (by simp)) x).hasDerivAt
  have hw1d : ∀ x, HasDerivAt w1 (w2 x) x := fun x ↦
    ((hw1s.differentiable (by simp)) x).hasDerivAt
  have hWw : ∀ x, |w x| ≤ W := fun x ↦ by simpa using hW 0 (by norm_num) x
  have hWw1 : ∀ x, |w1 x| ≤ W := fun x ↦ by simpa [iteratedDeriv_one] using hW 1 (by norm_num) x
  have hWw2 : ∀ x, |w2 x| ≤ W := fun x ↦ by
    have := hW 2 (by norm_num) x
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  set L : ℝ := 2 * Real.pi * lam with hL
  have hLpos : 0 < L := by positivity
  have hLlam : lam ≤ L := by
    rw [hL]; nlinarith [Real.two_le_pi]
  set E : ℝ → ℂ := fun x ↦ (𝐞 (lam * (H x - ν * x)) : ℂ) with hE
  set g : ℝ → ℂ := fun x ↦ ((L * (D1 x - ν) : ℝ) : ℂ) * I with hg
  set g1 : ℝ → ℂ := fun x ↦ ((L * D2 x : ℝ) : ℂ) * I with hg1
  set g2 : ℝ → ℂ := fun x ↦ ((L * D3 x : ℝ) : ℂ) * I with hg2
  have hnormg : ∀ x, ‖g x‖ = L * |D1 x - ν| := fun x ↦ by
    simp only [g]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hLpos]
  have hnormg1 : ∀ x, ‖g1 x‖ = L * |D2 x| := fun x ↦ by
    simp only [g1]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hLpos]
  have hnormg2 : ∀ x, ‖g2 x‖ = L * |D3 x| := fun x ↦ by
    simp only [g2]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hLpos]
  have hglow : ∀ x ∈ Icc a b, L * d ≤ ‖g x‖ := fun x hx ↦ by
    rw [hnormg]; exact mul_le_mul_of_nonneg_left (hsep x hx) hLpos.le
  have hgne : ∀ x ∈ Icc a b, g x ≠ 0 := fun x hx h ↦ by
    have := hglow x hx
    rw [h, norm_zero] at this
    nlinarith
  have hgd : ∀ x, HasDerivAt g (g1 x) x := fun x ↦ by
    have := (((hD1d x).sub_const ν).const_mul L).ofReal_comp.mul_const I
    simpa [g, g1] using this
  have hg1d : ∀ x, HasDerivAt g1 (g2 x) x := fun x ↦ by
    have := ((hD2d x).const_mul L).ofReal_comp.mul_const I
    simpa [g1, g2] using this
  set Ed : ℝ → ℂ := fun x ↦ g x * E x with hEd
  have hEder : ∀ x, HasDerivAt E (Ed x) x := fun x ↦ by
    have hφ : HasDerivAt (fun y ↦ lam * (H y - ν * y)) (lam * (D1 x - ν)) x := by
      have := ((hHd x).sub ((hasDerivAt_id x).const_mul ν)).const_mul lam
      simpa using this
    have hchar := (Real.hasDerivAt_fourierChar (lam * (H x - ν * x))).scomp x hφ
    have : HasDerivAt (fun y ↦ (𝐞 (lam * (H y - ν * y)) : ℂ))
        (((2 * Real.pi : ℝ) : ℂ) * I * (𝐞 (lam * (H x - ν * x)) : ℂ) *
          (lam * (D1 x - ν) : ℝ)) x := by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hchar
    convert this using 1
    simp only [Ed, g, E, L]
    push_cast
    ring
  set q : ℝ → ℂ := fun x ↦ (g x)⁻¹ with hq
  set qd : ℝ → ℂ := fun x ↦ -g1 x / g x ^ 2 with hqd
  set qdd : ℝ → ℂ := fun x ↦ -g2 x / g x ^ 2 + 2 * g1 x ^ 2 / g x ^ 3 with hqdd
  have hqder : ∀ x ∈ Icc a b, HasDerivAt q (qd x) x := fun x hx ↦ by
    have := HasDerivAt.fun_inv (hgd x) (hgne x hx)
    simpa [q, qd, neg_div] using this
  have hqdder : ∀ x ∈ Icc a b, HasDerivAt qd (qdd x) x := fun x hx ↦ by
    have hne := hgne x hx
    have h1 : HasDerivAt (fun y ↦ -g1 y / g y ^ 2) _ x :=
      (HasDerivAt.fun_neg (hg1d x)).fun_div ((hgd x).fun_pow 2) (pow_ne_zero 2 hne)
    refine h1.congr_deriv ?_
    simp only [qdd, Nat.cast_ofNat]
    field_simp
    ring
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun x ↦ (hEder x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hgd x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun x ↦ (hg1d x).continuousAt
  have hg2c : Continuous g2 := by
    simp only [g2]
    exact (continuous_ofReal.comp (continuous_const.mul hD3s.continuous)).mul continuous_const
  have hEdc : ContinuousOn Ed (Icc a b) := (hgc.mul hEc).continuousOn
  have hqddc : ContinuousOn qdd (Icc a b) := by
    apply ContinuousOn.add
    · exact (hg2c.neg.continuousOn).div (hgc.pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (hgne x hx)
    · exact (continuous_const.mul (hg1c.pow 2)).continuousOn.div (hgc.pow 3).continuousOn
        fun x hx ↦ pow_ne_zero 3 (hgne x hx)
  have hw2c : ContinuousOn (fun x ↦ (w2 x : ℂ)) (Icc a b) :=
    (continuous_ofReal.comp hw2s.continuous).continuousOn
  have haz : w =ᶠ[𝓝 a] fun _ ↦ 0 :=
    eventually_zero_of_notMem hw0 (Or.inl haa')
  have hbz : w =ᶠ[𝓝 b] fun _ ↦ 0 :=
    eventually_zero_of_notMem hw0 (Or.inr hb'b)
  have hw1a : w1 a = 0 := by simp [w1, haz.deriv_eq]
  have hw1b : w1 b = 0 := by simp [w1, hbz.deriv_eq]
  have hbud : ∀ (u : ℝ → ℝ), (∀ x, |u x| ≤ W) →
      (∫ x in a..b, ‖(u x : ℂ)‖) ≤ (b - a) * W := by
    intro u hu
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x ↦ ‖(u x : ℂ)‖) (C := W) (fun x _ ↦ by simpa using hu x)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at this
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    linarith
  have hQ0 : ∀ x ∈ Icc a b, ‖q x‖ ≤ 1 / (L * d) := fun x hx ↦ by
    simp only [q, norm_inv]
    rw [one_div]
    exact inv_anti₀ (by positivity) (hglow x hx)
  have hQ1 : ∀ x ∈ Icc a b, ‖qd x‖ ≤ C2 / (L * d ^ 2) := fun x hx ↦ by
    simp only [qd, norm_div, norm_neg, norm_pow, hnormg1]
    have hl := hglow x hx
    have hgpos : 0 < ‖g x‖ := lt_of_lt_of_le (by positivity) hl
    rw [div_le_div_iff₀ (pow_pos hgpos 2) (by positivity)]
    have : (L * d) ^ 2 ≤ ‖g x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    have h2x := h2 x hx
    calc L * |D2 x| * (L * d ^ 2) = L * (L * d ^ 2) * |D2 x| := by ring
      _ ≤ L * (L * d ^ 2) * C2 := by gcongr
      _ = C2 * (L * d) ^ 2 := by ring
      _ ≤ C2 * ‖g x‖ ^ 2 := by gcongr
  have hQ2 : ∀ x ∈ Icc a b, ‖qdd x‖ ≤ C3 / (L * d ^ 2) + 2 * C2 ^ 2 / (L * d ^ 3) :=
    fun x hx ↦ by
    have hl := hglow x hx
    have hgpos : 0 < ‖g x‖ := lt_of_lt_of_le (by positivity) hl
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_div, norm_neg, norm_pow, hnormg2]
      rw [div_le_div_iff₀ (pow_pos hgpos 2) (by positivity)]
      have : (L * d) ^ 2 ≤ ‖g x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
      have h3x := h3 x hx
      calc L * |D3 x| * (L * d ^ 2) = L * (L * d ^ 2) * |D3 x| := by ring
        _ ≤ L * (L * d ^ 2) * C3 := by gcongr
        _ = C3 * (L * d) ^ 2 := by ring
        _ ≤ C3 * ‖g x‖ ^ 2 := by gcongr
    · simp only [norm_div, norm_mul, norm_pow, hnormg1, Complex.norm_ofNat]
      rw [div_le_div_iff₀ (pow_pos hgpos 3) (by positivity)]
      have : (L * d) ^ 3 ≤ ‖g x‖ ^ 3 := pow_le_pow_left₀ (by positivity) hl 3
      have h2x := h2 x hx
      have : (L * |D2 x|) ^ 2 ≤ (L * C2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2x hLpos.le) 2
      calc 2 * (L * |D2 x|) ^ 2 * (L * d ^ 3) ≤ 2 * (L * C2) ^ 2 * (L * d ^ 3) := by gcongr
        _ = 2 * C2 ^ 2 * (L * d) ^ 3 := by ring
        _ ≤ 2 * C2 ^ 2 * ‖g x‖ ^ 3 := by gcongr
  have hmain := NonstationaryPhase.norm_integral_le_two_ibp_budgets (a := a) (b := b)
    (amplitude := fun x ↦ (w x : ℂ)) (amplitude' := fun x ↦ (w1 x : ℂ))
    (amplitude'' := fun x ↦ (w2 x : ℂ)) hab (fun x _ ↦ hEder x) hqder hqdder
    (fun x _ ↦ (hwd x).ofReal_comp) (fun x _ ↦ (hw1d x).ofReal_comp) hEdc hqddc hw2c
    (fun x hx ↦ by
      simp only [q, Ed]
      rw [← mul_assoc, inv_mul_cancel₀ (hgne x hx), one_mul])
    (by simp [haz.eq_of_nhds]) (by simp [hbz.eq_of_nhds]) (by simp [hw1a]) (by simp [hw1b])
    (hbud w hWw) (hbud w1 hWw1) (hbud w2 hWw2) hQ0 hQ1 hQ2
    (fun _ _ ↦ Circle.norm_coe _) (by positivity) (by positivity) (by positivity)
  have hint : (∫ x : ℝ, (w x : ℂ) * 𝐞 (lam * (H x - ν * x))) =
      ∫ x in a..b, E x * (w x : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc a b)]
    · exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp only [E]; ring
    · intro x hx
      have : x ∉ Icc a' b' := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hw0 x this]
  rw [hint]
  refine hmain.trans ?_
  have hd2 : 0 < d ^ 2 := by positivity
  have key : (1 / (L * d)) ^ 2 * ((b - a) * W) +
      3 * (1 / (L * d)) * (C2 / (L * d ^ 2)) * ((b - a) * W) +
      (1 / (L * d) * (C3 / (L * d ^ 2) + 2 * C2 ^ 2 / (L * d ^ 3)) +
        (C2 / (L * d ^ 2)) ^ 2) * ((b - a) * W) =
      (b - a) * W * (1 + 3 * C2 / d + (C3 / d + 3 * C2 ^ 2 / d ^ 2)) / (L ^ 2 * d ^ 2) := by
    field_simp
    ring
  rw [key]
  have hnum : 0 ≤ (b - a) * W * (1 + 3 * C2 / d + (C3 / d + 3 * C2 ^ 2 / d ^ 2)) := by
    have : 0 ≤ b - a := sub_nonneg.2 hab
    positivity
  apply div_le_div_of_nonneg_left hnum (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam.le hLlam 2) hd2.le
end
end Expdb.NonstationaryPhase
end
end

/- ## Expdb.ExponentialSums.ExponentialSumTransformation -/
section
section
namespace Expdb.BProcess
open StationaryPhase
open Filter Topology Set MeasureTheory Complex
open scoped ContDiff FourierTransform SchwartzMap
noncomputable section
section AmplitudeBounds
private theorem iteratedDeriv_sub_const_eq (a : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ y - a) x =
      if k = 0 then x - a else if k = 1 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have h := iteratedDeriv_const_add (f := id) (x := x) (Nat.pos_of_ne_zero hk) (-a)
    simpa [sub_eq_add_neg, add_comm, iteratedDeriv_id, hk] using h
private theorem derivativesClose_sub_const {v z : ℕ → ℝ}
    (hb : VariableObject.IsBounded (fun i ↦ z i - v i)) (n : ℕ) :
    DerivativesClose (fun i y ↦ y - v i) (fun i y ↦ y - v i) z z n := by
  intro k _
  simp only [iteratedDeriv_sub_const_eq]
  rcases k with _ | _ | k
  · exact ⟨IsEqUpToInfinitesimal.refl _, hb⟩
  · exact ⟨IsEqUpToInfinitesimal.refl _, VariableObject.IsBounded.const 1⟩
  · exact ⟨IsEqUpToInfinitesimal.refl _, VariableObject.IsBounded.const 0⟩
section Sequences
variable {H : ℕ → ℝ → ℝ} {c C : ℝ}
private theorem amplitude_seq_bound (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hc : 0 < c)
    (hcurv : ∀ i x, -C ≤ iteratedDeriv 2 (H i) x ∧ iteratedDeriv 2 (H i) x ≤ -c)
    (hbdd : ∀ k, 2 ≤ k → ∃ K, ∀ᶠ i in atTop, ∀ x, ‖iteratedDeriv k (H i) x‖ ≤ K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwb : ∀ k, ∃ K, ∀ x, ‖iteratedDeriv k w x‖ ≤ K)
    {v y : ℕ → ℝ} {M : ℝ} (hv : ∀ i, |v i| ≤ M)
    (hz : ∀ i, |quadInverse (H i) (v i) (y i)| ≤ M) (k : ℕ) :
    ∃ B, ∀ᶠ i in atTop, ‖iteratedDeriv k
      (fun t ↦ w (quadInverse (H i) (v i) t) * deriv (quadInverse (H i) (v i)) t) (y i)‖ ≤ B := by
  have hC : 0 < C := by linarith [(hcurv 0 0).1, (hcurv 0 0).2]
  set X : ℕ → ℝ → ℝ := fun i ↦ quadInverse (H i) (v i) with hXdef
  set Y : ℕ → ℝ → ℝ := fun i ↦ phaseQuadraticCoordinate (H i) (v i) with hYdef
  have hspec := fun i ↦ quadInverse_spec (hH i) hc (hcurv i) (v i)
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i ↦ (hspec i).1
  have hYX : ∀ i t, Y i (X i t) = t := fun i ↦ (hspec i).2.1
  have hY : ∀ i, ContDiff ℝ ∞ (Y i) := fun i ↦
    contDiff_phaseQuadraticCoordinate (hH i) hc (hcurv i) (v i)
  set z : ℕ → ℝ := fun i ↦ X i (y i) with hzdef
  set Q : ℕ → ℝ → ℝ := fun i x ↦ -phaseQuadraticFactor (H i) (v i) x with hQdef
  have hQs : ∀ i, ContDiff ℝ ∞ (Q i) := fun i ↦
    (contDiff_phaseQuadraticFactor (H i) (v i) (hH i)).neg
  have hQb : ∀ j, ∃ K, ∀ᶠ i in atTop, ∀ x, ‖iteratedDeriv j (Q i) x‖ ≤ K := by
    intro j
    obtain ⟨K, hK⟩ := hbdd (j + 2) (by omega)
    refine ⟨K, hK.mono fun i hi x ↦ ?_⟩
    simp only [Q, iteratedDeriv_fun_neg, norm_neg]
    exact norm_iteratedDeriv_phaseQuadraticFactor_le (H i) (v i) x j (hH i)
      (fun t _ ↦ hi _)
  have hQlow : ∀ i x, c ≤ Q i x := fun i x ↦ by
    have := (phaseQuadraticFactor_mem (hH i) (hcurv i) (v i) x).2
    simp only [Q]
    linarith
  set S : ℕ → ℝ → ℝ := fun i x ↦ Real.sqrt (Q i x) with hSdef
  have hSs : ∀ i, ContDiff ℝ ∞ (S i) := fun i ↦
    (hQs i).sqrt fun x ↦ (lt_of_lt_of_le hc (hQlow i x)).ne'
  have hzb : VariableObject.IsBounded z :=
    ⟨M,
      Eventually.of_forall fun i ↦ by simpa [Real.norm_eq_abs] using hz i⟩
  have hzv : VariableObject.IsBounded (fun i ↦ z i - v i) :=
    ⟨2 * M, Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs]
      have := hz i
      have := hv i
      simp only [z, X] at *
      calc |quadInverse (H i) (v i) (y i) - v i|
          ≤ |quadInverse (H i) (v i) (y i)| + |v i| := abs_sub _ _
        _ ≤ 2 * M := by linarith⟩
  have hYj : ∀ n, DerivativesClose Y Y z z n := by
    intro n
    have hSj : DerivativesClose S S z z n := by
      refine DerivativesClose.of_mul_self_eq hSs hSs (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun i x ↦ Real.mul_self_sqrt (hc.le.trans (hQlow i x)))
        (fun i x ↦ Real.mul_self_sqrt (hc.le.trans (hQlow i x)))
        (DerivativesClose.of_uniform_bound fun j _ ↦ hQb j) (Real.sqrt_pos.2 hc)
        (Eventually.of_forall fun i ↦ Real.sqrt_le_sqrt (hQlow i (z i)))
    exact DerivativesClose.mul (f := fun i y ↦ y - v i) (g := S)
      (f' := fun i y ↦ y - v i) (g' := S)
      (fun _ ↦ contDiff_id.sub contDiff_const) hSs (fun _ ↦ contDiff_id.sub contDiff_const)
      hSs (derivativesClose_sub_const hzv n) hSj
  have hXj : ∀ n, DerivativesClose X X y y (n + 1) := by
    intro n
    refine DerivativesClose.inverse hX hX hY hY hYX hYX (hYj (n + 1)).shift
      (IsEqUpToInfinitesimal.refl _) hzb
      (div_pos hc (Real.sqrt_pos.2 hC)) (Eventually.of_forall fun i ↦ ?_)
    have := le_deriv_phaseQuadraticCoordinate (hH i) hc (hcurv i) (v i) (z i)
    rw [Real.norm_of_nonneg ((div_pos hc (Real.sqrt_pos.2 hC)).le.trans this)]
    exact this
  have hwj : DerivativesClose (fun _ ↦ w) (fun _ ↦ w) z z k := DerivativesClose.of_uniform_bound
    fun j _ ↦ by
      obtain ⟨K, hK⟩ := hwb j
      exact ⟨K, Eventually.of_forall fun _ ↦ hK⟩
  have hcomp := DerivativesClose.comp (g := fun _ ↦ w) (g' := fun _ ↦ w) (f := X) (f' := X)
    (x := y) (x' := y) (fun _ ↦ hw) (fun _ ↦ hw) hX hX hwj
    ((hXj k).mono (by omega)).positiveDerivativesClose
  have hamp := DerivativesClose.mul (f := fun i ↦ w ∘ X i) (g := fun i ↦ deriv (X i))
    (f' := fun i ↦ w ∘ X i) (g' := fun i ↦ deriv (X i))
    (fun i ↦ hw.comp (hX i)) (fun i ↦ (hX i).deriv' (n := ∞))
    (fun i ↦ hw.comp (hX i)) (fun i ↦ (hX i).deriv' (n := ∞)) hcomp (hXj k).shift
  exact (hamp k le_rfl).2
theorem exists_amplitude_bound (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hc : 0 < c)
    (hcurv : ∀ i x, -C ≤ iteratedDeriv 2 (H i) x ∧ iteratedDeriv 2 (H i) x ≤ -c)
    (hbdd : ∀ k, 2 ≤ k → ∃ K, ∀ᶠ i in atTop, ∀ x, ‖iteratedDeriv k (H i) x‖ ≤ K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {p q : ℝ} (hpq : p ≤ q)
    (hw0 : ∀ x, x ∉ Icc p q → w x = 0) {M : ℝ} (k : ℕ) :
    ∃ B, ∀ᶠ i in atTop, ∀ v, |v| ≤ M → ∀ t, ‖iteratedDeriv k
      (fun t ↦ w (quadInverse (H i) v t) * deriv (quadInverse (H i) v) t) t‖ ≤ B := by
  classical
  have hwc : HasCompactSupport w := by
    apply HasCompactSupport.intro (isCompact_Icc (a := p) (b := q))
    exact hw0
  have hwb : ∀ k, ∃ K, ∀ x, ‖iteratedDeriv k w x‖ ≤ K := fun k ↦
    exists_bound_iteratedDeriv_of_hasCompactSupport hw hwc k
  by_cases hM : 0 ≤ M
  swap
  · exact ⟨0, Eventually.of_forall fun i v hv ↦ absurd ((abs_nonneg v).trans hv) hM⟩
  set M' : ℝ := max M (max |p - 1| |q + 1|) with hM'
  let P := {v : ℝ // |v| ≤ M} × ℝ
  have : Nonempty P := ⟨(⟨0, by simpa using hM⟩, 0)⟩
  let g : ℕ → P → ℝ := fun i r ↦ iteratedDeriv k
    (fun t ↦ w (quadInverse (H i) r.1 t) * deriv (quadInverse (H i) r.1) t) r.2
  suffices hsuff : ∃ B, ∀ᶠ i in atTop, ∀ r, ‖g i r‖ ≤ B by
    obtain ⟨B, hB⟩ := hsuff
    exact ⟨B, hB.mono fun i hi v hv t ↦ hi (⟨v, hv⟩, t)⟩
  let E : VariableObject (Set P) := fun _ ↦ Set.univ
  let f : VariableFunction (fun i ↦ E i) ℝ := fun i q ↦ g i q
  suffices hf : f.IsChoicewiseBounded by
    obtain ⟨C, hC⟩ :=
      (f.isChoicewiseBounded_iff_eventually_uniform E (fun _ ↦ Set.univ_nonempty)).1 hf
    exact ⟨C, hC.mono fun i hi q ↦ hi ⟨q, Set.mem_univ q⟩⟩
  intro choice
  let r : ℕ → P := fun i ↦ (choice i).val
  change ∃ B, ∀ᶠ i in atTop, ‖g i (r i)‖ ≤ B
  set v : ℕ → ℝ := fun i ↦ (r i).1.1
  set y : ℕ → ℝ := fun i ↦ (r i).2
  set good : ℕ → Prop := fun i ↦ quadInverse (H i) (v i) (y i) ∈ Icc (p - 1) (q + 1)
  set y' : ℕ → ℝ := fun i ↦ if good i then y i else phaseQuadraticCoordinate (H i) (v i) p
  have hspec := fun i ↦ quadInverse_spec (hH i) hc (hcurv i) (v i)
  have hz' : ∀ i, |quadInverse (H i) (v i) (y' i)| ≤ M' := by
    intro i
    by_cases hg : good i
    · simp only [y', if_pos hg]
      have := hg
      simp only [good, mem_Icc] at this
      rw [abs_le]
      constructor
      · have : -|p - 1| ≤ p - 1 := neg_abs_le _
        have : |p - 1| ≤ M' := le_max_of_le_right (le_max_left _ _)
        linarith
      · have : q + 1 ≤ |q + 1| := le_abs_self _
        have : |q + 1| ≤ M' := le_max_of_le_right (le_max_right _ _)
        linarith
    · simp only [y', if_neg hg, (hspec i).2.2]
      rw [abs_le]
      constructor
      · have : -|p - 1| ≤ p - 1 := neg_abs_le _
        have : |p - 1| ≤ M' := le_max_of_le_right (le_max_left _ _)
        linarith
      · have : q + 1 ≤ |q + 1| := le_abs_self _
        have : |q + 1| ≤ M' := le_max_of_le_right (le_max_right _ _)
        linarith
  have hv' : ∀ i, |v i| ≤ M' := fun i ↦ (r i).1.2.trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := amplitude_seq_bound hH hc hcurv hbdd hw hwb hv' hz' k
  refine ⟨B, hB.mono fun i hi ↦ ?_⟩
  by_cases hg : good i
  · simpa [g, y', if_pos hg] using hi
  · have hzero : iteratedDeriv k
        (fun t ↦ w (quadInverse (H i) (v i) t) * deriv (quadInverse (H i) (v i)) t) (y i) = 0 := by
      have hcont : Continuous (quadInverse (H i) (v i)) := (hspec i).1.continuous
      have hopen : IsOpen {t | quadInverse (H i) (v i) t ∉ Icc p q} :=
        (isClosed_Icc.preimage hcont).isOpen_compl
      have hmem : y i ∈ {t | quadInverse (H i) (v i) t ∉ Icc p q} := by
        intro hmem
        apply hg
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hev : (fun t ↦ w (quadInverse (H i) (v i) t) * deriv (quadInverse (H i) (v i)) t)
          =ᶠ[𝓝 (y i)] fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        simp [hw0 _ ht]
      rw [hev.iteratedDeriv_eq]
      simp
    have : g i (r i) = 0 := hzero
    rw [this, norm_zero]
    exact (norm_nonneg _).trans hi
end Sequences
end AmplitudeBounds
section SmoothPoisson
private theorem smooth_sum_eq_poisson {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {T N : ℝ} (hT : 0 < T)
    (hN : 0 < N) {B : ℕ} (hB : 9 / 4 * N ≤ B) :
    ∑ n ∈ Finset.Icc 0 B, (phaseCutoff ((n : ℝ) / N) : ℂ) * 𝐞 (T * φ ((n : ℝ) / N)) =
      N * ∑' m : ℤ, ∫ u : ℝ, (phaseCutoff u : ℂ) * 𝐞 (T * (φ u - N * m / T * u)) := by
  set g : ℝ → ℂ := fun u ↦ (phaseCutoff u : ℂ) * 𝐞 (T * φ u) with hg
  have hchar : ContDiff ℝ ∞ (fun u ↦ (𝐞 (T * φ u) : ℂ)) := by
    simp only [Real.fourierChar_apply]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_const.mul hφ))).mul contDiff_const)
  have hgs : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp phaseCutoff.contDiff).mul hchar
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.mul_right
    exact phaseCutoff.hasCompactSupport.comp_left Complex.ofReal_zero
  let f : 𝓢(ℝ, ℂ) := hgc.toSchwartzMap hgs
  have hf : ∀ u, f u = g u := fun u ↦ by simp [f]
  have hP := poisson_scaled f hN
  simp only [hf] at hP
  have hleft : (∑' n : ℤ, g ((n : ℝ) / N)) =
      ∑ n ∈ Finset.Icc 0 B, (phaseCutoff ((n : ℝ) / N) : ℂ) * 𝐞 (T * φ ((n : ℝ) / N)) := by
    rw [tsum_eq_sum (s := (Finset.Icc 0 B).image (fun n : ℕ ↦ (n : ℤ)))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
      rfl
    · intro n hn
      have hz : phaseCutoff ((n : ℝ) / N) = 0 := by
        apply phaseCutoff_eq_zero
        rintro ⟨h1, h2⟩
        apply hn
        rw [Finset.mem_image]
        have hn0 : 0 ≤ n := by
          by_contra h
          push Not at h
          have : (n : ℝ) / N < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hN
          linarith
        refine ⟨n.toNat, Finset.mem_Icc.2 ⟨Nat.zero_le _, ?_⟩, Int.toNat_of_nonneg hn0⟩
        have : (n : ℝ) < 9 / 4 * N := by rwa [div_lt_iff₀ hN] at h2
        have : (n : ℝ) < B := lt_of_lt_of_le this hB
        have : n < (B : ℤ) := by exact_mod_cast this
        omega
      simp [g, hz]
  rw [← hleft, hP, Complex.real_smul]
  congr 1
  apply tsum_congr
  intro m
  apply integral_congr_ae
  filter_upwards with u
  simp only [g, Circle.smul_def, smul_eq_mul]
  rw [mul_left_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  field_simp
  ring
end SmoothPoisson
section Transformation
def mainAmplitude (H : ℝ → ℝ) (ν : ℝ) : ℝ :=
  phaseCutoff (phaseInverse H ν) / Real.sqrt (-iteratedDeriv 2 H (phaseInverse H ν))
def mainTerm (H : ℝ → ℝ) (T ν : ℝ) : ℂ :=
  𝐞 (T * legendre H ν) * (Complex.exp (-(Real.pi : ℂ) / 4 * I) *
    (mainAmplitude H ν : ℂ) / (Real.sqrt T : ℂ))
def stationaryAmplitude (H : ℝ → ℝ) (v : ℝ) (y : ℝ) : ℝ :=
  phaseCutoff (quadInverse H v y) * deriv (quadInverse H v) y
private theorem summable_inv_one_add_abs_sq : Summable (fun m : ℤ ↦ 1 / (1 + |(m : ℝ)|) ^ 2) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [Int.cast_natCast, Int.cast_neg, abs_neg, Real.rpow_two,
    abs_of_nonneg, add_comm] using h
theorem exists_phaseCutoff_bound (n : ℕ) :
    ∃ W, ∀ k ≤ n, ∀ x, |iteratedDeriv k (phaseCutoff : ℝ → ℝ) x| ≤ W := by
  classical
  choose B hB using fun k : ℕ ↦ exists_bound_iteratedDeriv_of_hasCompactSupport
    phaseCutoff.contDiff phaseCutoff.hasCompactSupport k
  refine ⟨∑ k ∈ Finset.range (n + 1), B k, fun k hk x ↦ ?_⟩
  calc
    |iteratedDeriv k (phaseCutoff : ℝ → ℝ) x| ≤ B k := by
      simpa only [Real.norm_eq_abs] using hB k x
    _ ≤ _ := Finset.single_le_sum (fun j _ ↦ (norm_nonneg _).trans (hB j 0))
      (Finset.mem_range.2 (by omega))
section
variable {H : ℝ → ℝ} {c C : ℝ}
private theorem norm_integral_sub_mainTerm_le (hH : ContDiff ℝ ∞ H) (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    {T ν M0 Bamp : ℝ} (hT : 0 < T) (hv : |phaseInverse H ν| ≤ M0)
    (hamp : ∀ v, |v| ≤ M0 → ∀ y, ‖iteratedDeriv 2 (stationaryAmplitude H v) y‖ ≤ Bamp ∧
      ‖iteratedDeriv 4 (stationaryAmplitude H v) y‖ ≤ Bamp) :
    ‖(∫ u : ℝ, (phaseCutoff u : ℂ) * 𝐞 (T * (H u - ν * u))) - mainTerm H T ν‖ ≤
      4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp / (T * Real.sqrt T) := by
  set v := phaseInverse H ν with hvdef
  obtain ⟨-, -, hfg⟩ := phaseInverse_spec hH hc (fun x ↦ (hcurv x).2)
  have hνv : deriv H v = ν := hfg ν
  obtain ⟨hX, hYX, -⟩ := quadInverse_spec hH hc hcurv v
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans hv
  have hC : 0 ≤ C := by linarith [(hcurv 0).1, (hcurv 0).2]
  have hsupp : ∀ y, (9 / 4 + M0) * Real.sqrt C < |y| → phaseCutoff (quadInverse H v y) = 0 := by
    intro y hy
    by_contra hne
    have hmem : quadInverse H v y ∈ Ioo (3 / 4 : ℝ) (9 / 4) := by
      by_contra h
      exact hne (phaseCutoff_eq_zero h)
    have hb := abs_phaseQuadraticCoordinate_le hH hcurv v (quadInverse H v y)
    rw [hYX] at hb
    have h1 : |quadInverse H v y - v| ≤ 9 / 4 + M0 := by
      calc |quadInverse H v y - v| ≤ |quadInverse H v y| + |v| := abs_sub _ _
        _ ≤ 9 / 4 + M0 := by
          rw [abs_of_pos (by linarith [hmem.1])]
          linarith [hmem.2]
    have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg C)
    linarith
  have hst := StationaryPhase.norm_integral_stationary_sub_le
    (w := phaseCutoff) (X := quadInverse H v)
    (lam := T) (R := (9 / 4 + M0) * Real.sqrt C) (B := Bamp) hH hc hcurv phaseCutoff.contDiff
    hX hYX hT (by positivity) hsupp (fun y ↦ (hamp v hv y).1) (fun y ↦ (hamp v hv y).2)
  rw [hνv] at hst
  convert hst using 3
  simp only [mainTerm, mainAmplitude, legendre, ← hvdef]
private theorem norm_integral_nonstationary_freq_le (hH : ContDiff ℝ ∞ H) (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    {T ν δ C3 W : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8), δ * (1 + |ν|) ≤ |deriv H x - ν|)
    (h3 : ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8), |iteratedDeriv 3 H x| ≤ C3)
    (hW : ∀ k ≤ 2, ∀ x, |iteratedDeriv k (phaseCutoff : ℝ → ℝ) x| ≤ W) :
    ‖∫ u : ℝ, (phaseCutoff u : ℂ) * 𝐞 (T * (H u - ν * u))‖ ≤
      (7 / 4 * W * (1 + 3 * C / δ + (C3 / δ + 3 * C ^ 2 / δ ^ 2))) /
        (T ^ 2 * (δ * (1 + |ν|)) ^ 2) := by
  have hd : 0 < δ * (1 + |ν|) := by positivity
  have hdδ : δ ≤ δ * (1 + |ν|) := by nlinarith [abs_nonneg ν]
  have hC2 : ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8), |iteratedDeriv 2 H x| ≤ C := fun x _ ↦ by
    rw [abs_le]; constructor <;> linarith [(hcurv x).1, (hcurv x).2]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hC2 1 ⟨by norm_num, by norm_num⟩)
  have hC3 : 0 ≤ C3 := (abs_nonneg _).trans (h3 1 ⟨by norm_num, by norm_num⟩)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 (by norm_num) 0)
  have h := NonstationaryPhase.norm_integral_nonstationary_le
    (a := 5 / 8) (a' := 3 / 4) (b' := 9 / 4) (b := 19 / 8)
    (by norm_num) (by norm_num) (by norm_num) hH phaseCutoff.contDiff
    (fun x hx ↦ phaseCutoff_eq_zero fun h ↦ hx ⟨h.1.le, h.2.le⟩) hT hd hsep hC2 h3 hW
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e1 : 3 * C / (δ * (1 + |ν|)) ≤ 3 * C / δ :=
    div_le_div_of_nonneg_left (by positivity) hδ hdδ
  have e2 : C3 / (δ * (1 + |ν|)) ≤ C3 / δ := div_le_div_of_nonneg_left hC3 hδ hdδ
  have e3 : 3 * C ^ 2 / (δ * (1 + |ν|)) ^ 2 ≤ 3 * C ^ 2 / δ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hδ.le hdδ 2)
  norm_num
  gcongr
theorem norm_smooth_sum_sub_main_le (hH : ContDiff ℝ ∞ H) (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    {T N : ℝ} (hT : 0 < T) (hN : 0 < N) (hNT : N ≤ T) {B : ℕ} (hB : 9 / 4 * N ≤ B)
    {P₀ P₁ : ℕ} {M0 Bamp δ C3 W : ℝ} (hδ : 0 < δ)
    (hstat : ∀ m ∈ Finset.Ico P₀ P₁, |phaseInverse H (N * m / T)| ≤ M0)
    (hamp : ∀ v, |v| ≤ M0 → ∀ y, ‖iteratedDeriv 2 (stationaryAmplitude H v) y‖ ≤ Bamp ∧
      ‖iteratedDeriv 4 (stationaryAmplitude H v) y‖ ≤ Bamp)
    (hsep : ∀ m : ℤ, (m < P₀ ∨ (P₁ : ℤ) ≤ m) → ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8),
      δ * (1 + |N * m / T|) ≤ |deriv H x - N * m / T|)
    (h3 : ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8), |iteratedDeriv 3 H x| ≤ C3)
    (hW : ∀ k ≤ 2, ∀ x, |iteratedDeriv k (phaseCutoff : ℝ → ℝ) x| ≤ W) :
    ‖∑ n ∈ Finset.Icc 0 B, (phaseCutoff ((n : ℝ) / N) : ℂ) * 𝐞 (T * H ((n : ℝ) / N)) -
        N * ∑ m ∈ Finset.Ico P₀ P₁, mainTerm H T (N * m / T)‖ ≤
      N * (((P₁ - P₀ : ℕ) : ℝ) *
          (4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp / (T * Real.sqrt T))) +
        (7 / 4 * W * (1 + 3 * C / δ + (C3 / δ + 3 * C ^ 2 / δ ^ 2))) *
          (∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2) / (δ ^ 2 * N) := by
  classical
  set Es : ℝ := 4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp / (T * Real.sqrt T)
    with hEs
  set Kn : ℝ := 7 / 4 * W * (1 + 3 * C / δ + (C3 / δ + 3 * C ^ 2 / δ ^ 2)) with hKn
  set S0 : ℝ := ∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2 with hS0
  rw [smooth_sum_eq_poisson hH hT hN hB]
  set I : ℤ → ℂ := fun m ↦ ∫ u : ℝ, (phaseCutoff u : ℂ) * 𝐞 (T * (H u - N * m / T * u))
    with hI
  set S : Finset ℤ := (Finset.Ico P₀ P₁).image (fun n : ℕ ↦ (n : ℤ)) with hS
  set f : ℤ → ℂ := fun m ↦ if m ∈ S then mainTerm H T (N * m / T) else 0 with hf
  set E : ℤ → ℂ := fun m ↦ I m - f m with hE
  set g : ℤ → ℝ := fun m ↦ (if m ∈ S then Es else 0) +
    Kn / (δ ^ 2 * N ^ 2) * (1 / (1 + |(m : ℝ)|) ^ 2) with hg
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 (by norm_num) 0)
  have hC : 0 ≤ C := by linarith [(hcurv 0).1, (hcurv 0).2]
  have hC3 : 0 ≤ C3 := (abs_nonneg _).trans (h3 1 ⟨by norm_num, by norm_num⟩)
  have hKn : 0 ≤ Kn := by positivity
  have hmemS : ∀ m : ℤ, m ∈ S ↔ ∃ n ∈ Finset.Ico P₀ P₁, (n : ℤ) = m := by
    intro m; simp [S]
  have hbound : ∀ m, ‖E m‖ ≤ g m := by
    intro m
    have h2 : 0 ≤ Kn / (δ ^ 2 * N ^ 2) * (1 / (1 + |(m : ℝ)|) ^ 2) := by positivity
    by_cases hm : m ∈ S
    · obtain ⟨n, hn, rfl⟩ := (hmemS m).1 hm
      simp only [E, f, g, if_pos hm]
      have := norm_integral_sub_mainTerm_le hH hc hcurv (ν := N * (n : ℤ) / T) hT
        (by simpa using hstat n hn) hamp
      simp only [I]
      linarith
    · simp only [E, f, g, if_neg hm, sub_zero, zero_add]
      have hout : m < P₀ ∨ (P₁ : ℤ) ≤ m := by
        by_contra hcon
        push Not at hcon
        apply hm
        rw [hmemS]
        refine ⟨m.toNat, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      have hns := norm_integral_nonstationary_freq_le hH hc hcurv (ν := N * m / T) hT hδ
        (hsep m hout) h3 hW
      refine hns.trans ?_
      have hden : δ ^ 2 * N ^ 2 * (1 + |(m : ℝ)|) ^ 2 ≤ T ^ 2 * (δ * (1 + |N * m / T|)) ^ 2 := by
        have h1 : N * (1 + |(m : ℝ)|) ≤ T * (1 + |N * m / T|) := by
          rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos hT]
          field_simp
          nlinarith [abs_nonneg (m : ℝ)]
        have h2 : (N * (1 + |(m : ℝ)|)) ^ 2 ≤ (T * (1 + |N * m / T|)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg δ]
      calc Kn / (T ^ 2 * (δ * (1 + |N * m / T|)) ^ 2)
          ≤ Kn / (δ ^ 2 * N ^ 2 * (1 + |(m : ℝ)|) ^ 2) :=
            div_le_div_of_nonneg_left hKn (by positivity) hden
        _ = Kn / (δ ^ 2 * N ^ 2) * (1 / (1 + |(m : ℝ)|) ^ 2) := by
            field_simp
  have hgs : Summable g := by
    refine Summable.add ?_ (summable_inv_one_add_abs_sq.mul_left _)
    exact summable_of_ne_finset_zero (s := S) (fun m hm ↦ by simp [hm])
  have hEs' : Summable E := Summable.of_norm_bounded hgs hbound
  have hfs : Summable f := summable_of_ne_finset_zero (s := S) (fun m hm ↦ by simp [f, hm])
  have hIf : ∀ m, I m = f m + E m := fun m ↦ by simp [E]
  have hsumf : ∑' m, f m = ∑ m ∈ Finset.Ico P₀ P₁, mainTerm H T (N * m / T) := by
    rw [tsum_eq_sum (s := S) (fun m hm ↦ by simp [f, hm])]
    simp only [f, Finset.sum_ite_mem, Finset.inter_self]
    rw [hS, Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
    simp only [Int.cast_natCast]
  have htsum : ∑' m, I m = ∑ m ∈ Finset.Ico P₀ P₁, mainTerm H T (N * m / T) + ∑' m, E m := by
    rw [tsum_congr hIf, hfs.tsum_add hEs', hsumf]
  have hcard : S.card = P₁ - P₀ := by
    rw [hS, Finset.card_image_of_injective _ (fun a b h ↦ by exact_mod_cast h), Nat.card_Ico]
  have hsumg : ∑' m, g m = ((P₁ - P₀ : ℕ) : ℝ) * Es + Kn / (δ ^ 2 * N ^ 2) * S0 := by
    rw [(summable_of_ne_finset_zero (s := S) (fun m hm ↦ by simp [hm])).tsum_add
      (summable_inv_one_add_abs_sq.mul_left _), tsum_mul_left,
      tsum_eq_sum (s := S) (fun m hm ↦ by simp [hm])]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, hcard, nsmul_eq_mul, S0]
  have hnormE : ‖∑' m, E m‖ ≤ ((P₁ - P₀ : ℕ) : ℝ) * Es + Kn / (δ ^ 2 * N ^ 2) * S0 := by
    rw [← hsumg]
    exact tsum_of_norm_bounded hgs.hasSum hbound
  rw [htsum, mul_add, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
  calc N * ‖∑' m, E m‖ ≤ N * (((P₁ - P₀ : ℕ) : ℝ) * Es + Kn / (δ ^ 2 * N ^ 2) * S0) :=
        mul_le_mul_of_nonneg_left hnormE hN.le
    _ = _ := by field_simp
end
end Transformation
end
end Expdb.BProcess
end
end

/- ## Expdb.Mathlib.PartialSummation -/
section
section
namespace Expdb.PartialSummation
noncomputable section
theorem norm_sum_Ico_mul_le (a z : ℕ → ℂ) {P Q : ℕ} (hPQ : P ≤ Q) {D : ℝ}
    (hD : ∀ k ∈ Finset.Icc P Q, ‖∑ m ∈ Finset.Ico P k, z m‖ ≤ D) :
    ‖∑ m ∈ Finset.Ico P Q, a m * z m‖ ≤
      (‖a (Q - 1)‖ + ∑ m ∈ Finset.Ico P (Q - 1), ‖a (m + 1) - a m‖) * D := by
  have hD0 : 0 ≤ D := by
    have := hD P (Finset.mem_Icc.2 ⟨le_rfl, hPQ⟩)
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero] at this
    exact this
  rcases eq_or_lt_of_le hPQ with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hD0
  set g : ℕ → ℂ := fun i ↦ if P ≤ i then z i else 0 with hg
  have hparts := Finset.sum_Ico_by_parts a g hlt
  have hlhs : ∑ i ∈ Finset.Ico P Q, a i • g i = ∑ m ∈ Finset.Ico P Q, a m * z m :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [smul_eq_mul, hg]; simp only [if_pos (Finset.mem_Ico.1 hi).1]
  rw [hlhs] at hparts
  rw [hparts]
  have hZ : ∀ k, P ≤ k → ∑ i ∈ Finset.range k, g i = ∑ i ∈ Finset.Ico P k, z i :=
    by
      intro k hk
      change (∑ i ∈ Finset.range k, if P ≤ i then z i else 0) = _
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
  rw [hZ Q hPQ, hZ P le_rfl, Finset.Ico_self, Finset.sum_empty, smul_zero, sub_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  apply add_le_add
  · rw [smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hD Q (Finset.mem_Icc.2 ⟨hPQ, le_rfl⟩)) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' := Finset.mem_Ico.1 hi
    rw [smul_eq_mul, norm_mul, hZ (i + 1) (by omega)]
    exact mul_le_mul_of_nonneg_left (hD (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      (norm_nonneg _)
theorem norm_sum_Ico_lipschitz_mul_le (A : ℝ → ℝ) {Amax LA M : ℝ} (hM : 0 < M)
    (hA : ∀ ν, |A ν| ≤ Amax) (hLip : ∀ ν ν', |A ν - A ν'| ≤ LA * |ν - ν'|)
    (z : ℕ → ℂ) {P Q : ℕ} (hPQ : P ≤ Q) {D : ℝ}
    (hD : ∀ k ∈ Finset.Icc P Q, ‖∑ m ∈ Finset.Ico P k, z m‖ ≤ D) :
    ‖∑ m ∈ Finset.Ico P Q, ((A (m / M) : ℝ) : ℂ) * z m‖ ≤
      (Amax + LA * ((Q : ℝ) - P) / M) * D := by
  have hD0 : 0 ≤ D := by
    have := hD P (Finset.mem_Icc.2 ⟨le_rfl, hPQ⟩)
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero] at this
    exact this
  have hLA : 0 ≤ LA := by
    have := hLip 1 0
    norm_num at this
    linarith [abs_nonneg (A 1 - A 0)]
  refine (norm_sum_Ico_mul_le _ z hPQ hD).trans (mul_le_mul_of_nonneg_right ?_ hD0)
  apply add_le_add
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hA _
  · have hstep : ∀ m ∈ Finset.Ico P (Q - 1),
        ‖((A (((m + 1 : ℕ) : ℝ) / M) : ℝ) : ℂ) - ((A ((m : ℝ) / M) : ℝ) : ℂ)‖ ≤ LA / M := by
      intro m _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (hLip _ _).trans (le_of_eq ?_)
      push_cast
      rw [show ((m : ℝ) + 1) / M - m / M = 1 / M by field_simp; ring,
        abs_of_pos (by positivity)]
      ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcount : ((Q - 1 - P : ℕ) : ℝ) ≤ (Q : ℝ) - P := by
      have h1 : (Q - 1 - P : ℕ) ≤ Q - P := by omega
      calc ((Q - 1 - P : ℕ) : ℝ) ≤ ((Q - P : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (Q : ℝ) - P := by rw [Nat.cast_sub hPQ]
    calc ((Q - 1 - P : ℕ) : ℝ) * (LA / M) ≤ ((Q : ℝ) - P) * (LA / M) :=
          mul_le_mul_of_nonneg_right hcount (div_nonneg hLA hM.le)
      _ = LA * ((Q : ℝ) - P) / M := by ring
end
end Expdb.PartialSummation
end
end

/- ## Expdb.ExponentialSums.BProcess -/
section
section
namespace Expdb.BProcess
open StationaryPhase
open Filter Topology Set MeasureTheory Complex PartialSummation
open scoped ContDiff FourierTransform NNReal
noncomputable section
section DualBlocks
private theorem sum_Ico_eq_sum_blocks {E : Type*} [AddCommMonoid E] (f : ℕ → E) {P : ℕ → ℕ}
    (hP : Monotone P) (J : ℕ) :
    ∑ m ∈ Finset.Ico (P 0) (P J), f m =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ico (P j) (P (j + 1)), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ (hP (Nat.zero_le J))
      (hP (Nat.le_succ J))]
private theorem norm_sum_Ico_fourierChar_legendre_eq (H : ℝ → ℝ) {T N κ S : ℝ} (hT : 0 < T)
    (hκ : 0 < κ) (hS : 0 < S) {P k : ℕ} (hP : 1 ≤ P) :
    ‖∑ m ∈ Finset.Ico P k, (𝐞 (T * legendre H (N * m / T)) : ℂ)‖ =
      ‖exponentialSumAt (dualPhase H κ S) (T * S) (κ * (T / N)) P (k - 1)‖ := by
  have hIco : Finset.Ico P k = Finset.Icc P (k - 1) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [exponentialSumAt, hIco, ← Complex.norm_conj, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [oscillatory]
  have hconj (x : ℝ) : (𝐞 (-x) : ℂ) = (starRingEnd ℂ) (𝐞 x : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [← hconj]
  congr 2
  simp only [dualPhase]
  field_simp
section
variable {H : ℝ → ℝ} {c C : ℝ}
private theorem abs_mainAmplitude_le (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c) {W : ℝ}
    (hW : ∀ x, |phaseCutoff x| ≤ W) (ν : ℝ) :
    |mainAmplitude H ν| ≤ W / Real.sqrt c := by
  have hs : Real.sqrt c ≤ Real.sqrt (-iteratedDeriv 2 H (phaseInverse H ν)) :=
    Real.sqrt_le_sqrt (by linarith [(hcurv (phaseInverse H ν)).2])
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [mainAmplitude, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  calc |phaseCutoff (phaseInverse H ν)| / Real.sqrt (-iteratedDeriv 2 H (phaseInverse H ν))
      ≤ W / Real.sqrt (-iteratedDeriv 2 H (phaseInverse H ν)) :=
        div_le_div_of_nonneg_right (hW _) (Real.sqrt_nonneg _)
    _ ≤ W / Real.sqrt c := div_le_div_of_nonneg_left hW0 hsc hs
private theorem abs_mainAmplitude_sub_le (hH : ContDiff ℝ ∞ H) (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c) {W K3 : ℝ}
    (hW : ∀ x, |phaseCutoff x| ≤ W) (hW1 : ∀ x, |deriv (phaseCutoff : ℝ → ℝ) x| ≤ W)
    (h3 : ∀ x, |iteratedDeriv 3 H x| ≤ K3) (ν ν' : ℝ) :
    |mainAmplitude H ν - mainAmplitude H ν'| ≤
      (W / Real.sqrt c + W * (K3 / (2 * c * Real.sqrt c))) / c * |ν - ν'| := by
  obtain ⟨-, -, hfg⟩ := phaseInverse_spec hH hc (fun x ↦ (hcurv x).2)
  have hH1 : ContDiff ℝ ∞ (deriv H) := hH.deriv' (n := ∞)
  have hH2 : ContDiff ℝ ∞ (iteratedDeriv 2 H) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hH1.deriv' (n := ∞)
  have hd2 : ∀ x, deriv (deriv H) x ≤ -c := fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hcurv x).2
  set x := phaseInverse H ν
  set x' := phaseInverse H ν'
  have hxx : |x - x'| ≤ |ν - ν'| / c :=
    abs_inverse_sub_le_of_neg (hH1.differentiable (by simp)) hc hd2 hfg ν ν'
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have hK3 : 0 ≤ K3 := (abs_nonneg _).trans (h3 0)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hwl : |phaseCutoff x - phaseCutoff x'| ≤ W * |x - x'| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := (phaseCutoff : ℝ → ℝ)) (s := univ)
      (x := x') (y := x) (C := W)
      (fun z _ ↦ ((phaseCutoff.contDiff (n := 1)).differentiable (by simp)) z)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hW1 z) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have hsl : |iteratedDeriv 2 H x - iteratedDeriv 2 H x'| ≤ K3 * |x - x'| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv 2 H) (s := univ)
      (x := x') (y := x) (C := K3)
      (fun z _ ↦ (hH2.differentiable (by simp)) z)
      (fun z _ ↦ by
        rw [← iteratedDeriv_succ]
        simpa [Real.norm_eq_abs] using h3 z) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  set s := -iteratedDeriv 2 H x
  set s' := -iteratedDeriv 2 H x'
  have hs : c ≤ s := by linarith [(hcurv x).2]
  have hs' : c ≤ s' := by linarith [(hcurv x').2]
  have hrs : Real.sqrt c ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
  have hrs' : Real.sqrt c ≤ Real.sqrt s' := Real.sqrt_le_sqrt hs'
  have hss : |s - s'| ≤ K3 * |x - x'| := by
    simp only [s, s']
    rw [show -iteratedDeriv 2 H x - -iteratedDeriv 2 H x' =
      -(iteratedDeriv 2 H x - iteratedDeriv 2 H x') by ring, abs_neg]
    exact hsl
  have hg : |1 / Real.sqrt s - 1 / Real.sqrt s'| ≤ K3 / (2 * c * Real.sqrt c) * |x - x'| := by
    calc _ ≤ |s - s'| / (2 * c * Real.sqrt c) := abs_inv_sqrt_sub_le hc hs hs'
      _ ≤ K3 * |x - x'| / (2 * c * Real.sqrt c) :=
        div_le_div_of_nonneg_right hss (by positivity)
      _ = _ := by ring
  have hgb : |1 / Real.sqrt s| ≤ 1 / Real.sqrt c := by
    rw [abs_of_pos (one_div_pos.2 (lt_of_lt_of_le hsc hrs))]
    exact div_le_div_of_nonneg_left zero_le_one hsc hrs
  have hwb : |phaseCutoff x'| ≤ W := hW x'
  have hA : mainAmplitude H ν - mainAmplitude H ν' =
      (phaseCutoff x - phaseCutoff x') * (1 / Real.sqrt s) +
        phaseCutoff x' * (1 / Real.sqrt s - 1 / Real.sqrt s') := by
    simp only [mainAmplitude, s, s', x, x']
    ring
  rw [hA]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 : |phaseCutoff x - phaseCutoff x'| * |1 / Real.sqrt s| ≤
      W * |x - x'| * (1 / Real.sqrt c) :=
    mul_le_mul hwl hgb (abs_nonneg _) (by positivity)
  have e2 : |phaseCutoff x'| * |1 / Real.sqrt s - 1 / Real.sqrt s'| ≤
      W * (K3 / (2 * c * Real.sqrt c) * |x - x'|) :=
    mul_le_mul hwb hg (abs_nonneg _) hW0
  have hxx' : |x - x'| * c ≤ |ν - ν'| := by rwa [le_div_iff₀ hc] at hxx
  calc _ ≤ W * |x - x'| * (1 / Real.sqrt c) + W * (K3 / (2 * c * Real.sqrt c) * |x - x'|) :=
        add_le_add e1 e2
    _ = (W / Real.sqrt c + W * (K3 / (2 * c * Real.sqrt c))) * |x - x'| := by ring
    _ ≤ (W / Real.sqrt c + W * (K3 / (2 * c * Real.sqrt c))) * (|ν - ν'| / c) :=
        mul_le_mul_of_nonneg_left hxx (by positivity)
    _ = _ := by ring
private theorem norm_sum_mainTerm_block_le {T N : ℝ} (hT : 0 < T) (hN : 0 < N) {Amax LA : ℝ}
    (hA : ∀ ν, |mainAmplitude H ν| ≤ Amax)
    (hLip : ∀ ν ν', |mainAmplitude H ν - mainAmplitude H ν'| ≤ LA * |ν - ν'|)
    {P Q : ℕ} (hPQ : P ≤ Q) {D : ℝ}
    (hD : ∀ k ∈ Finset.Icc P Q,
      ‖∑ m ∈ Finset.Ico P k, (𝐞 (T * legendre H (N * m / T)) : ℂ)‖ ≤ D) :
    ‖∑ m ∈ Finset.Ico P Q, mainTerm H T (N * m / T)‖ ≤
      (Amax + LA * ((Q : ℝ) - P) / (T / N)) * D / Real.sqrt T := by
  have hM : 0 < T / N := div_pos hT hN
  have hν : ∀ m : ℕ, N * (m : ℝ) / T = (m : ℝ) / (T / N) := fun m ↦ by field_simp
  have hsum : ∑ m ∈ Finset.Ico P Q, mainTerm H T (N * m / T) =
      (Complex.exp (-(Real.pi : ℂ) / 4 * I) / (Real.sqrt T : ℂ)) *
        ∑ m ∈ Finset.Ico P Q, ((mainAmplitude H ((m : ℝ) / (T / N)) : ℝ) : ℂ) *
          (𝐞 (T * legendre H (N * m / T)) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mainTerm, hν m]
    ring
  rw [hsum, norm_mul, norm_div, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) / 4 * I).re = 0 := by simp
  rw [hre, Real.exp_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hb := norm_sum_Ico_lipschitz_mul_le (mainAmplitude H) hM hA hLip
    (fun m ↦ (𝐞 (T * legendre H (N * m / T)) : ℂ)) hPQ hD
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)
end
end DualBlocks
section Assembly
private theorem exists_block_constants {σ : ℝ} (hσ : 0 < σ) :
    ∃ (J : ℕ) (κ : ℕ → ℝ), κ 0 = (3 : ℝ) ^ (-σ) ∧ κ J = (2 : ℝ) ^ σ ∧ StrictMono κ ∧
      (∀ j, 0 < κ j) ∧ ∀ j, κ (j + 1) ≤ 2 * κ j := by
  set J : ℕ := ⌈3 * σ⌉₊ + 1 with hJ
  have hJpos : (0 : ℝ) < J := by positivity
  have hJ3 : 3 * σ ≤ J := by
    have := Nat.le_ceil (3 * σ)
    simp only [hJ, Nat.cast_add, Nat.cast_one]
    linarith
  set ρ : ℝ := (6 : ℝ) ^ (σ / J) with hρ
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (div_pos hσ hJpos)
  have hρ2 : ρ ≤ 2 := by
    calc ρ ≤ (8 : ℝ) ^ (σ / J) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (div_pos hσ hJpos).le
      _ = (2 : ℝ) ^ (3 * σ / J) := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          ring_nf
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hJpos).2 hJ3)
      _ = 2 := Real.rpow_one 2
  refine ⟨J, fun j ↦ (3 : ℝ) ^ (-σ) * ρ ^ j, by simp, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ σ hJpos.ne', Real.rpow_neg (by norm_num),
      show (6 : ℝ) = 3 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    field_simp
  · intro j k hjk
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρ1 hjk) (by positivity)
  · intro j; positivity
  · intro j
    simp only [pow_succ]
    have : 0 < (3 : ℝ) ^ (-σ) * ρ ^ j := by positivity
    nlinarith
private theorem sep_of_deriv_mem {H : ℝ → ℝ} {κ₀ κJ g : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ < κJ)
    (hg : 0 < g) (hg1 : g ≤ 1) {s : Set ℝ}
    (hmem : ∀ x ∈ s, κ₀ + g ≤ deriv H x ∧ deriv H x ≤ κJ - g)
    {ν : ℝ} (hν : ν < κ₀ ∨ κJ ≤ ν) (x : ℝ) (hx : x ∈ s) :
    g / (1 + κJ) * (1 + |ν|) ≤ |deriv H x - ν| := by
  obtain ⟨h1, h2⟩ := hmem x hx
  have hκJ : 0 < 1 + κJ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hκJ]
  rcases hν with hν | hν
  · rw [abs_of_pos (by linarith : 0 < deriv H x - ν)]
    rcases le_or_gt 0 ν with h0 | h0
    · rw [abs_of_nonneg h0]
      nlinarith
    · rw [abs_of_neg h0]
      nlinarith
  · rw [abs_of_neg (by linarith : deriv H x - ν < 0), abs_of_pos (by linarith : 0 < ν)]
    nlinarith
private theorem abs_phaseInverse_le {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, iteratedDeriv 2 H x ≤ -c) (ν : ℝ) :
    |phaseInverse H ν| ≤ 1 + (|ν| + |deriv H 1|) / c := by
  obtain ⟨-, hgf, hfg⟩ := phaseInverse_spec hH hc hcurv
  have hd2 : ∀ x, deriv (deriv H) x ≤ -c := fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hcurv x
  have h := abs_inverse_sub_le_of_neg ((hH.deriv' (n := ∞)).differentiable (by simp))
    hc hd2 hfg ν (deriv H 1)
  rw [hgf] at h
  have h' : |ν - deriv H 1| ≤ |ν| + |deriv H 1| := abs_sub _ _
  calc |phaseInverse H ν| = |(phaseInverse H ν - 1) + 1| := by ring_nf
    _ ≤ |phaseInverse H ν - 1| + 1 := by simpa using abs_add_le (phaseInverse H ν - 1) 1
    _ ≤ (|ν| + |deriv H 1|) / c + 1 := by
        linarith [div_le_div_of_nonneg_right h' hc.le]
    _ = _ := by ring
private theorem norm_smooth_sum_le_blocks {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c C : ℝ} (hc : 0 < c)
    (hcurv : ∀ x, -C ≤ iteratedDeriv 2 H x ∧ iteratedDeriv 2 H x ≤ -c)
    {T N : ℝ} (hN1 : 1 ≤ N) (hNT : N ≤ T) {Bc : ℕ} (hBc : 9 / 4 * N ≤ Bc)
    {J : ℕ} {κ : ℕ → ℝ} (hκmono : Monotone κ) (hκpos : ∀ j, 0 < κ j)
    {M0 Bamp δ K3 W : ℝ} (hM0 : 0 ≤ M0) (hδ : 0 < δ)
    (hstat : ∀ ν ∈ Icc (κ 0) (κ J), |phaseInverse H ν| ≤ M0)
    (hamp : ∀ v, |v| ≤ M0 → ∀ y, ‖iteratedDeriv 2 (stationaryAmplitude H v) y‖ ≤ Bamp ∧
      ‖iteratedDeriv 4 (stationaryAmplitude H v) y‖ ≤ Bamp)
    (hsep : ∀ ν, (ν < κ 0 ∨ κ J ≤ ν) → ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8),
      δ * (1 + |ν|) ≤ |deriv H x - ν|)
    (h3 : ∀ x, |iteratedDeriv 3 H x| ≤ K3)
    (hW : ∀ k ≤ 2, ∀ x, |iteratedDeriv k (phaseCutoff : ℝ → ℝ) x| ≤ W)
    {D : ℕ → ℝ}
    (hD : ∀ j < J, ∀ k ∈ Finset.Icc ⌈κ j * (T / N)⌉₊ ⌈κ (j + 1) * (T / N)⌉₊,
      ‖∑ m ∈ Finset.Ico ⌈κ j * (T / N)⌉₊ k, (𝐞 (T * legendre H (N * m / T)) : ℂ)‖ ≤ D j) :
    ‖∑ n ∈ Finset.Icc 0 Bc, (phaseCutoff ((n : ℝ) / N) : ℂ) * 𝐞 (T * H ((n : ℝ) / N))‖ ≤
      N / Real.sqrt T * ((W / Real.sqrt c + (W / Real.sqrt c +
          W * (K3 / (2 * c * Real.sqrt c))) / c * (κ J + 1)) * ∑ j ∈ Finset.range J, D j) +
        ((κ J + 1) * (4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp) +
          (7 / 4 * W * (1 + 3 * C / δ + (K3 / δ + 3 * C ^ 2 / δ ^ 2))) *
            (∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2) / δ ^ 2) := by
  have hN : 0 < N := zero_lt_one.trans_le hN1
  have hT : 0 < T := hN.trans_le hNT
  have hT1 : 1 ≤ T := hN1.trans hNT
  set M : ℝ := T / N with hMdef
  have hM : 0 < M := div_pos hT hN
  have hM1 : 1 ≤ M := (one_le_div hN).2 hNT
  set P : ℕ → ℕ := fun j ↦ ⌈κ j * M⌉₊ with hPdef
  have hPmono : Monotone P := fun j k hjk ↦
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (hκmono hjk) hM.le)
  have hC : 0 ≤ C := by linarith [(hcurv 0).1, (hcurv 0).2]
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 (by norm_num) 0)
  have hBamp : 0 ≤ Bamp := (norm_nonneg _).trans (hamp 0 (by simpa using hM0) 0).1
  have hS0 : 0 ≤ ∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2 := tsum_nonneg fun m ↦ by positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hνeq : ∀ m : ℝ, N * m / T = m / M := fun m ↦ by rw [hMdef]; field_simp
  have hstat' : ∀ m ∈ Finset.Ico (P 0) (P J), |phaseInverse H (N * m / T)| ≤ M0 := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
    apply hstat
    rw [hνeq]
    constructor
    · rw [le_div_iff₀ hM]
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · rw [div_le_iff₀ hM]
      exact (Nat.lt_ceil.1 h2).le
  have hsep' : ∀ m : ℤ, (m < P 0 ∨ ((P J : ℕ) : ℤ) ≤ m) → ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8),
      δ * (1 + |N * m / T|) ≤ |deriv H x - N * m / T| := by
    intro m hm x hx
    apply hsep _ _ x hx
    rw [hνeq]
    rcases hm with hm | hm
    · left
      rw [div_lt_iff₀ hM]
      rcases lt_or_ge m 0 with hneg | hnn
      · have : (m : ℝ) < 0 := by exact_mod_cast hneg
        nlinarith [hκpos 0]
      · have hm' : m.toNat < P 0 := by omega
        have := Nat.lt_ceil.1 hm'
        have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        rw [hcast] at this
        exact this
    · right
      rw [le_div_iff₀ hM]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hK3 : 0 ≤ K3 := (abs_nonneg _).trans (h3 0)
  have hdec := norm_smooth_sum_sub_main_le hH hc hcurv hT hN hNT hBc hδ hstat' hamp hsep'
    (fun x _ ↦ h3 x) hW
  have hblocks : ∑ m ∈ Finset.Ico (P 0) (P J), mainTerm H T (N * m / T) =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ico (P j) (P (j + 1)), mainTerm H T (N * m / T) :=
    sum_Ico_eq_sum_blocks _ hPmono J
  set Amax : ℝ := W / Real.sqrt c with hAmax
  set LA : ℝ := (W / Real.sqrt c + W * (K3 / (2 * c * Real.sqrt c))) / c with hLA
  have hLA0 : 0 ≤ LA := by positivity
  have hAb : ∀ ν, |mainAmplitude H ν| ≤ Amax := abs_mainAmplitude_le hc hcurv
    (fun x ↦ by simpa using hW 0 (by norm_num) x)
  have hLip : ∀ ν ν', |mainAmplitude H ν - mainAmplitude H ν'| ≤ LA * |ν - ν'| :=
    abs_mainAmplitude_sub_le hH hc hcurv (fun x ↦ by simpa using hW 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hW 1 (by norm_num) x) h3
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m ∈ Finset.Ico (P j) (P (j + 1)), mainTerm H T (N * m / T)‖ ≤
        (Amax + LA * (κ J + 1)) * D j / Real.sqrt T := by
    intro j hj
    have hjJ := Finset.mem_range.1 hj
    have hDj := hD j hjJ
    have hD0 : 0 ≤ D j := by
      have := hDj (P j) (Finset.mem_Icc.2 ⟨le_rfl, hPmono (Nat.le_succ j)⟩)
      simp only [P, Finset.Ico_self, Finset.sum_empty, norm_zero] at this
      exact this
    have h1 := norm_sum_mainTerm_block_le (H := H) hT hN hAb hLip (hPmono (Nat.le_succ j)) hDj
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    apply mul_le_mul_of_nonneg_right _ hD0
    apply add_le_add le_rfl
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hLA0
    rw [div_le_iff₀ hM]
    have hQ : ((P (j + 1) : ℕ) : ℝ) < κ (j + 1) * M + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (hκpos _).le hM.le)
    have hP : κ j * M ≤ ((P j : ℕ) : ℝ) := Nat.le_ceil _
    have hκj : κ (j + 1) ≤ κ J := hκmono (by omega)
    have : 0 ≤ κ j * M := mul_nonneg (hκpos _).le hM.le
    nlinarith
  have hmain : ‖(N : ℂ) * ∑ m ∈ Finset.Ico (P 0) (P J), mainTerm H T (N * m / T)‖ ≤
      N / Real.sqrt T * ((Amax + LA * (κ J + 1)) * ∑ j ∈ Finset.range J, D j) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le, hblocks]
    calc N * ‖∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ico (P j) (P (j + 1)),
          mainTerm H T (N * m / T)‖
        ≤ N * ∑ j ∈ Finset.range J, (Amax + LA * (κ J + 1)) * D j / Real.sqrt T :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hblock)) hN.le
      _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum]; ring
  set R : ℝ := 4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp with hR
  have hR0 : 0 ≤ R := by positivity
  have herr1 : N * (((P J - P 0 : ℕ) : ℝ) * (R / (T * Real.sqrt T))) ≤ (κ J + 1) * R := by
    have hcount : ((P J - P 0 : ℕ) : ℝ) ≤ κ J * M + 1 := by
      have h1 : ((P J - P 0 : ℕ) : ℝ) ≤ ((P J : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h2 : ((P J : ℕ) : ℝ) < κ J * M + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (hκpos _).le hM.le)
      linarith
    have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT1
    have hsTpos : 0 < Real.sqrt T := zero_lt_one.trans_le hsT
    calc N * (((P J - P 0 : ℕ) : ℝ) * (R / (T * Real.sqrt T)))
        ≤ N * ((κ J * M + 1) * (R / (T * Real.sqrt T))) := by
          gcongr
      _ = (κ J * T + N) * R / (T * Real.sqrt T) := by
          rw [hMdef]; field_simp
      _ ≤ (κ J * T + T) * R / (T * Real.sqrt T) := by gcongr
      _ = (κ J + 1) * R / Real.sqrt T := by field_simp
      _ ≤ (κ J + 1) * R := div_le_self (mul_nonneg (by linarith [hκpos J]) hR0) hsT
  set Kn : ℝ := 7 / 4 * W * (1 + 3 * C / δ + (K3 / δ + 3 * C ^ 2 / δ ^ 2)) with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  have herr2 : Kn * (∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2) / (δ ^ 2 * N) ≤
      Kn * (∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2) / δ ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg δ, pow_pos hδ 2]
  have htri := norm_le_insert' (∑ n ∈ Finset.Icc 0 Bc,
      (phaseCutoff ((n : ℝ) / N) : ℂ) * 𝐞 (T * H ((n : ℝ) / N)))
    ((N : ℂ) * ∑ m ∈ Finset.Ico (P 0) (P J), mainTerm H T (N * m / T))
  linarith
end Assembly
section Setup
private theorem RegularizedPhases.eventually_setup {σ ar : ℝ} {G H : ℕ → ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hR : RegularizedPhases σ ar 4 G H H₀) (hσ : 0 < σ) (har0 : 0 < ar) (har : ar ≤ 1 / 2)
    {J : ℕ} {κ : ℕ → ℝ} (hκ0 : κ 0 = (3 : ℝ) ^ (-σ)) (hκJ : κ J = (2 : ℝ) ^ σ)
    (hκpos : ∀ j, 0 < κ j) :
    ∃ c C M0 Bamp δ K3 : ℝ, 0 < c ∧ 0 ≤ M0 ∧ 0 < δ ∧
      (∀ i x, -C ≤ iteratedDeriv 2 (H i) x ∧ iteratedDeriv 2 (H i) x ≤ -c) ∧
      ∀ᶠ i in atTop,
        (∀ ν ∈ Icc (κ 0) (κ J), |phaseInverse (H i) ν| ≤ M0) ∧
        (∀ v, |v| ≤ M0 → ∀ y, ‖iteratedDeriv 2 (stationaryAmplitude (H i) v) y‖ ≤ Bamp ∧
          ‖iteratedDeriv 4 (stationaryAmplitude (H i) v) y‖ ≤ Bamp) ∧
        (∀ ν, (ν < κ 0 ∨ κ J ≤ ν) → ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8),
          δ * (1 + |ν|) ≤ |deriv (H i) x - ν|) ∧
        (∀ x, |iteratedDeriv 3 (H i) x| ≤ K3) := by
  obtain ⟨c, C, hc, hcurv, -⟩ := hR.curv
  have hbdd : ∀ k, 2 ≤ k → ∃ K, ∀ᶠ i in atTop, ∀ x, ‖iteratedDeriv k (H i) x‖ ≤ K := by
    intro k hk
    obtain ⟨K, hK⟩ := hR.bdd k hk
    refine ⟨K + 1, (hR.conv k (by omega) 1 one_pos).mono fun i hi x ↦ ?_⟩
    have h1 := hi x
    have h2 := hK x
    calc ‖iteratedDeriv k (H i) x‖
        = ‖(iteratedDeriv k (H i) x - iteratedDeriv k H₀ x) + iteratedDeriv k H₀ x‖ := by
          ring_nf
      _ ≤ ‖iteratedDeriv k (H i) x - iteratedDeriv k H₀ x‖ + ‖iteratedDeriv k H₀ x‖ :=
          norm_add_le _ _
      _ ≤ K + 1 := by linarith
  obtain ⟨K3, hK3⟩ := hbdd 3 (by norm_num)
  have hJ : (0 : ℝ) < κ J := hκpos J
  set M0 : ℝ := 1 + (κ J + 2) / c with hM0
  have hM0pos : 0 ≤ M0 := by positivity
  have h1mem : (1 : ℝ) ∈ Icc ar 4 := ⟨by linarith, by norm_num⟩
  have hd1 : ∀ᶠ i in atTop, |deriv (H i) 1| ≤ 2 := by
    filter_upwards [hR.conv 1 le_rfl 1 one_pos] with i hi
    have h := hi 1
    simp only [iteratedDeriv_one] at h
    have hm : deriv H₀ 1 = 1 := by
      rw [hR.model h1mem]
      simp [modelPhase]
    rw [hm, Real.norm_eq_abs] at h
    have := abs_sub_abs_le_abs_sub (deriv (H i) 1) 1
    rw [abs_one] at this
    linarith
  have hw0 : ∀ x, x ∉ Icc (3 / 4 : ℝ) (9 / 4) → phaseCutoff x = 0 :=
    fun x hx ↦ phaseCutoff_eq_zero fun h ↦ hx ⟨h.1.le, h.2.le⟩
  obtain ⟨B2, hB2⟩ := exists_amplitude_bound hR.smooth hc hcurv hbdd phaseCutoff.contDiff
    (p := 3 / 4) (q := 9 / 4) (by norm_num) hw0 (M := M0) 2
  obtain ⟨B4, hB4⟩ := exists_amplitude_bound hR.smooth hc hcurv hbdd phaseCutoff.contDiff
    (p := 3 / 4) (q := 9 / 4) (by norm_num) hw0 (M := M0) 4
  have hA : (3 : ℝ) ^ (-σ) < (19 / 8 : ℝ) ^ (-σ) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
  have h58 : (5 / 8 : ℝ) ^ (-σ) = (8 / 5 : ℝ) ^ σ := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num
  have hB : (8 / 5 : ℝ) ^ σ < (2 : ℝ) ^ σ := Real.rpow_lt_rpow (by norm_num) (by norm_num) hσ
  set g : ℝ := min 1 (min ((19 / 8 : ℝ) ^ (-σ) - (3 : ℝ) ^ (-σ))
    ((2 : ℝ) ^ σ - (8 / 5 : ℝ) ^ σ)) / 2 with hg
  have hgpos : 0 < g := by
    simp only [hg]
    apply div_pos _ two_pos
    exact lt_min one_pos (lt_min (by linarith) (by linarith))
  have hg1 : g ≤ 1 := by
    have := min_le_left (1 : ℝ) (min ((19 / 8 : ℝ) ^ (-σ) - (3 : ℝ) ^ (-σ))
      ((2 : ℝ) ^ σ - (8 / 5 : ℝ) ^ σ))
    simp only [hg]; linarith
  have hgA : 2 * g ≤ (19 / 8 : ℝ) ^ (-σ) - (3 : ℝ) ^ (-σ) := by
    have := (min_le_right (1 : ℝ) _).trans (min_le_left ((19 / 8 : ℝ) ^ (-σ) - (3 : ℝ) ^ (-σ))
      ((2 : ℝ) ^ σ - (8 / 5 : ℝ) ^ σ))
    simp only [hg]; linarith
  have hgB : 2 * g ≤ (2 : ℝ) ^ σ - (8 / 5 : ℝ) ^ σ := by
    have := (min_le_right (1 : ℝ) _).trans (min_le_right ((19 / 8 : ℝ) ^ (-σ) - (3 : ℝ) ^ (-σ))
      ((2 : ℝ) ^ σ - (8 / 5 : ℝ) ^ σ))
    simp only [hg]; linarith
  have hκlt : κ 0 < κ J := by
    rw [hκ0, hκJ]
    have : (3 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : (1 : ℝ) < 2 ^ σ := Real.one_lt_rpow (by norm_num) hσ
    linarith
  have hmemd : ∀ᶠ i in atTop, ∀ x ∈ Icc (5 / 8 : ℝ) (19 / 8),
      κ 0 + g ≤ deriv (H i) x ∧ deriv (H i) x ≤ κ J - g := by
    filter_upwards [hR.conv 1 le_rfl g hgpos] with i hi x hx
    have h := hi x
    simp only [iteratedDeriv_one, Real.norm_eq_abs] at h
    have hxm : x ∈ Icc ar 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hR.model hxm] at h
    have hx0 : 0 < x := by linarith [hx.1]
    have hlo : (19 / 8 : ℝ) ^ (-σ) ≤ modelPhase σ x :=
      Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)
    have hhi : modelPhase σ x ≤ (8 / 5 : ℝ) ^ σ := by
      rw [← h58]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)
    rw [abs_le] at h
    rw [hκ0, hκJ]
    constructor <;> linarith [h.1, h.2]
  refine ⟨c, C, M0, max B2 B4, g / (1 + κ J), K3, hc, hM0pos, by positivity, hcurv, ?_⟩
  filter_upwards [hd1, hB2, hB4, hmemd, hK3] with i hi1 hiB2 hiB4 himemd hiK3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν hν
    have hνabs : |ν| ≤ κ J := by
      rw [abs_of_pos (lt_of_lt_of_le (hκpos 0) hν.1)]; exact hν.2
    refine (abs_phaseInverse_le (hR.smooth i) hc (fun x ↦ (hcurv i x).2) ν).trans ?_
    simp only [hM0]
    gcongr
  · intro v hv y
    exact ⟨(hiB2 v hv y).trans (le_max_left _ _), (hiB4 v hv y).trans (le_max_right _ _)⟩
  · intro ν hν x hx
    exact sep_of_deriv_mem (hκpos 0) hκlt hgpos hg1 himemd hν x hx
  · intro x
    simpa [Real.norm_eq_abs] using hiK3 x
end Setup
section PowerBounds
private theorem isPowerBounded_dual {α : ℝ≥0} (hα1 : α < 1) {B σ' κ S : ℝ}
    (hB : IsExponentSumBound (1 - α) B) (hσ' : 0 < σ') (hκ : 0 < κ) (hS : 0 < S)
    {Hd : ℕ → ℝ → ℝ} (hmodel : IsModelPhaseFunctionWith Hd σ')
    {N T : VariableObject ℝ} (hT : ∀ i, 1 ≤ T i)
    (hTunb : T.IsUnbounded) (hNT : IsPowerAsymptotic N T α)
    {a' b' : ℕ → ℕ}
    (hab : ∀ᶠ i in atTop, IsDyadicSubinterval (κ * (T i / N i)) (a' i) (b' i)) :
    IsPowerBounded
      (fun i ↦ exponentialSumAt (Hd i) (T i * S) (κ * (T i / N i)) (a' i) (b' i)) T B := by
  set T' : VariableObject ℝ := fun i ↦ T i * S with hT'
  set N' : VariableObject ℝ := fun i ↦ κ * (T i / N i) with hN'
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop (fun i ↦ zero_le_one.trans (hT i))).1 hTunb
  have hT'top : Tendsto T' atTop atTop := hTtop.atTop_mul_const hS
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hTN : IsPowerAsymptotic (T / N) T (1 - α) := (isPowerAsymptotic_self T).div hNT hT
  have hN'T : IsPowerAsymptotic N' T (1 - α) := by
    have := (isPowerAsymptotic_zero_of_tendsto_pos hκ tendsto_const_nhds hT hTunb).mul hTN hT
    rw [zero_add] at this
    exact this
  have hT'T : IsPowerAsymptotic T' T 1 := by
    have := (isPowerAsymptotic_self T).mul (isPowerAsymptotic_zero_of_tendsto_pos hS
      tendsto_const_nhds hT hTunb) hT
    rw [add_zero] at this
    exact this
  have hN'T' : IsPowerAsymptotic N' T' ((1 - α : ℝ≥0) : ℝ) := by
    have := hN'T.change_base hT'T one_pos hT
    rw [div_one] at this
    rwa [NNReal.coe_sub hα1.le, NNReal.coe_one]
  have hN'top : Tendsto N' atTop atTop :=
    hN'T.tendsto_atTop_of_pos (by linarith) hT hTunb
  have hsetup : ∀ᶠ i in atTop, 1 ≤ N' i ∧ 1 ≤ T' i ∧
      IsDyadicSubinterval (N' i) (a' i) (b' i) := by
    filter_upwards [hN'top.eventually (eventually_ge_atTop 1),
      hT'top.eventually (eventually_ge_atTop 1), hab] with i h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have h := IsExponentSumBound.isPowerBounded_of_eventually_setup hB hσ' hT'top hN'T' hmodel hsetup
  have h' := h.change_base hT'T hT
  rw [one_mul] at h'
  exact h'
private theorem isPowerBounded_three_add_two_log {X T : VariableObject ℝ} {C p : ℝ} (hC : 1 ≤ C)
    (hp : 0 ≤ p) (hT : ∀ i, 1 ≤ T i) (hTunb : T.IsUnbounded)
    (hX1 : ∀ᶠ i in atTop, 1 ≤ X i) (hXle : ∀ᶠ i in atTop, X i ≤ C * T i ^ p) :
    IsPowerBounded (fun i ↦ 3 + 2 * Real.log (X i)) T 0 := by
  have hlog := isPowerBounded_log_of_le_const_rpow hC hp hT hTunb hX1 hXle
  have hconst := isPowerBounded_const T 3
  simpa only [Pi.add_def, max_self] using hconst.add (hlog.const_mul 2) hT
private theorem iteratedDeriv_succ_sub_linear {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (p : ℕ)
    (x : ℝ) :
    iteratedDeriv (p + 1) (fun y ↦ g y - c * y) x =
      iteratedDeriv (p + 1) g x - if p = 0 then c else 0 := by
  rw [iteratedDeriv_fun_sub
    (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p + 1))).contDiffAt (by fun_prop),
    iteratedDeriv_const_mul_field]
  change _ - c * iteratedDeriv (p + 1) id x = _
  simp only [iteratedDeriv_id]
  split_ifs <;> simp_all
end PowerBounds
end
end Expdb.BProcess
namespace Expdb
open Filter Topology Set Complex
open scoped NNReal ContDiff FourierTransform
open BProcess StationaryPhase
noncomputable section
theorem isExponentSumBound_bProcess {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {B : ℝ}
    (hB : IsExponentSumBound (1 - α) B) :
    IsExponentSumBound α ((α : ℝ) - 1 / 2 + B) := by
  intro N T F a b hN hT hTunb hNT hF hab
  obtain ⟨σ, hσ, hFσ⟩ := hF.exists_with
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop (fun i ↦ zero_le_one.trans (hT i))).1 hTunb
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hNpos : ∀ i, 0 < N i := fun i ↦ zero_lt_one.trans_le (hN i)
  have hTpos : ∀ i, 0 < T i := fun i ↦ zero_lt_one.trans_le (hT i)
  have hBlow : (1 - (α : ℝ)) / 2 ≤ B := by
    have h := hB.fullInterval.half_le (tsub_pos_of_lt hα1) tsub_le_self
    rwa [NNReal.coe_sub hα1.le, NNReal.coe_one] at h
  have hexp : 0 ≤ (α : ℝ) - 1 / 2 + B := by linarith
  have hTN : IsPowerAsymptotic (T / N) T (1 - α) := (isPowerAsymptotic_self T).div hNT hT
  have hMtop : Tendsto (fun i ↦ T i / N i) atTop atTop :=
    hTN.tendsto_atTop_of_pos (by linarith) hT hTunb
  have hNleT : ∀ᶠ i in atTop, N i ≤ T i := by
    filter_upwards [hMtop.eventually (eventually_ge_atTop 1)] with i hi
    rwa [le_div_iff₀ (hNpos i), one_mul] at hi
  have hNT0 : Tendsto (fun i ↦ N i / T i) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp hMtop
    refine this.congr fun i ↦ ?_
    simp
  obtain ⟨J, κ, hκ0, hκJ, hκmono, hκpos, hκ2⟩ := exists_block_constants hσ
  set ar : ℝ := min (1 / 2) ((2 * 2 ^ σ) ^ (-1 / σ)) with har_def
  have har0 : 0 < ar := lt_min (by norm_num) (by positivity)
  have har : ar ≤ 1 / 2 := min_le_left _ _
  have harσ : 2 * (2 : ℝ) ^ σ ≤ ar ^ (-σ) := by
    have hy : 0 < (2 * (2 : ℝ) ^ σ) := by positivity
    have h1 : ((2 * (2 : ℝ) ^ σ) ^ (-1 / σ)) ^ (-σ) = 2 * (2 : ℝ) ^ σ := by
      rw [← Real.rpow_mul hy.le, show -1 / σ * -σ = 1 by field_simp, Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos har0 (min_le_right _ _) (by linarith)
  obtain ⟨G, hGs, hGeq, hGconv⟩ := exists_global_extensions hFσ (l := ar / 2) (u := 5)
    (by positivity) (by linarith) (by norm_num)
  set Bc : ℕ → ℕ := fun i ↦ ⌈9 / 4 * N i⌉₊ with hBc
  have hcomp : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ‖exponentialSumAt (G i) (T i) (N i) (a i) (b i)‖ ≤
        (3 + 2 * Real.log ((Bc i + 1 : ℕ) : ℝ)) *
          ‖∑ n ∈ Finset.Icc 0 (Bc i), (phaseCutoff ((n : ℝ) / N i) : ℂ) *
            (𝐞 (T i * G i ((n : ℝ) / N i) - r * n) : ℂ)‖ := by
    intro i
    refine exists_norm_exponentialSumAt_le_smooth_twist (G i) (T i) (hNpos i) (q := Bc i + 1)
      (A := 0) (B := Bc i) (by omega) (Nat.zero_le _) ?_ (by omega) (hab i).1 (hab i).2
    have h1 : (b i : ℝ) ≤ Bc i := by
      calc (b i : ℝ) ≤ 2 * N i := (hab i).2
        _ ≤ 9 / 4 * N i := by linarith [hNpos i]
        _ ≤ Bc i := Nat.le_ceil _
    exact_mod_cast h1
  choose r hr0 hr1 hrb using hcomp
  set cT : ℕ → ℝ := fun i ↦ r i * N i / T i with hcT
  have hcT0 : Tendsto cT atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) hNT0
    · exact div_nonneg (mul_nonneg (hr0 i) (hNpos i).le) (hTpos i).le
    · simp only [hcT]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hr1 i, hNpos i]) (hTpos i).le
  set Gt : ℕ → ℝ → ℝ := fun i x ↦ G i x - cT i * x with hGt
  have hGts : ∀ i, ContDiff ℝ ∞ (Gt i) := fun i ↦ (hGs i).sub (contDiff_const.mul contDiff_id)
  have hGtconv : ∀ p : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Icc (ar / 2) (4 + 1),
      ‖iteratedDeriv (p + 1) (Gt i) x - iteratedDeriv p (modelPhase σ) x‖ ≤ ε := by
    intro p ε hε
    filter_upwards [hGconv p (ε / 2) (half_pos hε),
      (hcT0.norm.eventually
        (ge_mem_nhds (show ‖(0 : ℝ)‖ < ε / 2 by simpa using half_pos hε)))] with i hi hci x hx
    have hx' : x ∈ Icc (ar / 2) 5 := ⟨hx.1, by linarith [hx.2]⟩
    simp only [hGt]
    rw [iteratedDeriv_succ_sub_linear (hGs i)]
    have h1 := hi x hx'
    have h2 : ‖(if p = 0 then cT i else 0)‖ ≤ ε / 2 := by
      split_ifs
      · simpa using hci
      · simp; linarith
    calc ‖iteratedDeriv (p + 1) (G i) x - (if p = 0 then cT i else 0) -
          iteratedDeriv p (modelPhase σ) x‖
        = ‖(iteratedDeriv (p + 1) (G i) x - iteratedDeriv p (modelPhase σ) x) -
            (if p = 0 then cT i else 0)‖ := by ring_nf
      _ ≤ ‖iteratedDeriv (p + 1) (G i) x - iteratedDeriv p (modelPhase σ) x‖ +
            ‖(if p = 0 then cT i else 0)‖ := norm_sub_le _ _
      _ ≤ ε := by linarith
  obtain ⟨H, H₀, hR⟩ := exists_regularizedPhases hσ har0 (by linarith) hGts hGtconv
  obtain ⟨c, C, M0, Bamp, δ, K3, hc, hM0, hδ, hcurv, hsetup⟩ :=
    hR.eventually_setup hσ har0 har hκ0 hκJ hκpos
  obtain ⟨W, hW⟩ := exists_phaseCutoff_bound 2
  set S : ℕ → ℝ := fun j ↦ κ j ^ (1 - 1 / σ) with hS
  have hmodel : ∀ j < J, IsModelPhaseFunctionWith
      (fun i ↦ dualPhase (H i) (κ j) (S j)) (1 / σ) := by
    intro j hj
    apply hR.isModelPhaseFunctionWith_dualPhase hσ har0 (by linarith) (hκpos j)
    · have h1 : (4 : ℝ) ^ (-σ) < (3 : ℝ) ^ (-σ) :=
        Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
      have h2 : κ 0 ≤ κ j := hκmono.monotone (Nat.zero_le j)
      rw [hκ0] at h2
      linarith
    · have h1 : κ j < κ J := hκmono hj
      rw [hκJ] at h1
      linarith
  set Pf : ℕ → ℕ → ℕ := fun j i ↦ ⌈κ j * (T i / N i)⌉₊ with hPf
  have hkex : ∀ j i, ∃ k ∈ Finset.Icc (Pf j i) (Pf (j + 1) i),
      ∀ k' ∈ Finset.Icc (Pf j i) (Pf (j + 1) i),
        ‖∑ m ∈ Finset.Ico (Pf j i) k', (𝐞 (T i * legendre (H i) (N i * m / T i)) : ℂ)‖ ≤
          ‖∑ m ∈ Finset.Ico (Pf j i) k, (𝐞 (T i * legendre (H i) (N i * m / T i)) : ℂ)‖ := by
    intro j i
    apply Finset.exists_max_image
    exact ⟨Pf j i, Finset.mem_Icc.2 ⟨le_rfl, Nat.ceil_mono
      (mul_le_mul_of_nonneg_right (hκmono.monotone (Nat.le_succ j)) (div_pos (hTpos i) (hNpos
        i)).le)⟩⟩
  choose kk hkk hkkmax using hkex
  set D : ℕ → ℕ → ℝ := fun j i ↦ ‖exponentialSumAt (dualPhase (H i) (κ j) (S j))
    (T i * S j) (κ j * (T i / N i)) (Pf j i) (kk j i - 1)‖ with hD
  have hDeq : ∀ j i, ‖∑ m ∈ Finset.Ico (Pf j i) (kk j i),
      (𝐞 (T i * legendre (H i) (N i * m / T i)) : ℂ)‖ = D j i := by
    intro j i
    have hP : 1 ≤ Pf j i := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1
      (Nat.ceil_pos.2 (mul_pos (hκpos j) (div_pos (hTpos i) (hNpos i)))))
    exact norm_sum_Ico_fourierChar_legendre_eq (H i) (hTpos i) (hκpos j)
      (Real.rpow_pos_of_pos (hκpos j) _) hP
  have hDpow : ∀ j ∈ Finset.range J, IsPowerBounded (D j) T B := by
    intro j hj
    have hjJ := Finset.mem_range.1 hj
    refine (isPowerBounded_dual hα1 hB (one_div_pos.2 hσ) (hκpos j)
      (Real.rpow_pos_of_pos (hκpos j) _) (hmodel j hjJ) hT hTunb hNT
      (a' := Pf j) (b' := fun i ↦ kk j i - 1) (Eventually.of_forall fun i ↦ ?_)).norm
    have hM : 0 < T i / N i := div_pos (hTpos i) (hNpos i)
    refine ⟨Nat.le_ceil _, ?_⟩
    have hk := (Finset.mem_Icc.1 (hkk j i)).2
    have hQ : ((Pf (j + 1) i : ℕ) : ℝ) < κ (j + 1) * (T i / N i) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (hκpos _).le hM.le)
    have hκ2' : κ (j + 1) * (T i / N i) ≤ 2 * (κ j * (T i / N i)) := by
      nlinarith [hκ2 j]
    have hk1 : ((kk j i - 1 : ℕ) : ℝ) ≤ κ (j + 1) * (T i / N i) := by
      rcases Nat.eq_zero_or_pos (kk j i) with h0 | hpos
      · rw [h0]; simp only [Nat.zero_sub, Nat.cast_zero]
        exact mul_nonneg (hκpos _).le hM.le
      · rw [Nat.cast_sub hpos, Nat.cast_one]
        have : ((kk j i : ℕ) : ℝ) ≤ ((Pf (j + 1) i : ℕ) : ℝ) := by exact_mod_cast hk
        linarith
    linarith
  set KA : ℝ := W / Real.sqrt c + (W / Real.sqrt c + W * (K3 / (2 * c * Real.sqrt c))) / c *
    (κ J + 1) with hKA
  set KE : ℝ := (κ J + 1) * (4 * Real.pi ^ 2 * ((9 / 4 + M0) * Real.sqrt C) * Bamp) +
    (7 / 4 * W * (1 + 3 * C / δ + (K3 / δ + 3 * C ^ 2 / δ ^ 2))) *
      (∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2) / δ ^ 2 with hKE
  have hmain : ∀ᶠ i in atTop, ‖exponentialSum F T N a b i‖ ≤
      (3 + 2 * Real.log ((Bc i + 1 : ℕ) : ℝ)) *
        (N i / Real.sqrt (T i) * (KA * ∑ j ∈ Finset.range J, D j i) + KE) := by
    filter_upwards [hGeq, hR.eqOn, hsetup, hNleT] with i hGi hHi hsi hNTi
    obtain ⟨hstat, hamp, hsep, h3⟩ := hsi
    have h1 : exponentialSum F T N a b i = exponentialSumAt (G i) (T i) (N i) (a i) (b i) := by
      simp only [exponentialSum_apply, exponentialSumAt]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.1 hn
      have hx : (n : ℝ) / N i ∈ phaseInterval := by
        constructor
        · rw [le_div_iff₀ (hNpos i), one_mul]
          exact (hab i).1.trans (by exact_mod_cast hn'.1)
        · rw [div_le_iff₀ (hNpos i)]
          have : (n : ℝ) ≤ b i := by exact_mod_cast hn'.2
          linarith [(hab i).2]
      simp only [oscillatory, hGi hx]
    have h2 : ∑ n ∈ Finset.Icc 0 (Bc i), (phaseCutoff ((n : ℝ) / N i) : ℂ) *
          (𝐞 (T i * G i ((n : ℝ) / N i) - r i * n) : ℂ) =
        ∑ n ∈ Finset.Icc 0 (Bc i), (phaseCutoff ((n : ℝ) / N i) : ℂ) *
          𝐞 (T i * H i ((n : ℝ) / N i)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hw : phaseCutoff ((n : ℝ) / N i) = 0
      · simp [hw]
      · have hmem : (n : ℝ) / N i ∈ Ioo (3 / 4 : ℝ) (9 / 4) := by
          by_contra h
          exact hw (phaseCutoff_eq_zero h)
        have hx : (n : ℝ) / N i ∈ Icc ar 4 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        rw [hHi hx]
        have : T i * Gt i ((n : ℝ) / N i) = T i * G i ((n : ℝ) / N i) - r i * n := by
          simp only [hGt, hcT]
          have := hNpos i
          have := hTpos i
          field_simp
        rw [this]
    have h3' := norm_smooth_sum_le_blocks (hR.smooth i) hc (hcurv i) (hN i) hNTi
      (Nat.le_ceil _) hκmono.monotone hκpos hM0 hδ hstat hamp hsep h3 hW
      (D := fun j ↦ D j i) (fun j _ k hk ↦ (hkkmax j i k hk).trans (le_of_eq (hDeq j i)))
    have hlog : 0 ≤ 3 + 2 * Real.log ((Bc i + 1 : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((Bc i + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (Bc i))
      linarith
    rw [h1]
    refine (hrb i).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_left h3' hlog
  have hX1 : IsPowerBounded (fun i ↦ 3 + 2 * Real.log ((Bc i + 1 : ℕ) : ℝ)) T 0 := by
    apply isPowerBounded_three_add_two_log (C := 5) (p := 1) (by norm_num) zero_le_one hT hTunb
    · exact Eventually.of_forall fun i ↦ by exact_mod_cast Nat.le_add_left 1 (Bc i)
    · filter_upwards [hNleT] with i hi
      rw [Real.rpow_one]
      have h1 : ((Bc i : ℕ) : ℝ) < 9 / 4 * N i + 1 :=
        Nat.ceil_lt_add_one (by linarith [hNpos i])
      push_cast
      linarith [hT i]
  have hsqrt : IsPowerAsymptotic (fun i ↦ Real.sqrt (T i)) T (1 / 2) :=
    ⟨VariableObject.fixed (1 / 2), IsEqUpToInfinitesimal.refl _,
      Eventually.of_forall fun i ↦ Real.sqrt_eq_rpow (T i)⟩
  have hNs : IsPowerBounded (fun i ↦ N i / Real.sqrt (T i)) T ((α : ℝ) - 1 / 2) :=
    (hNT.div hsqrt hT).isPowerBounded
  have hsum := IsPowerBounded.const_mul (isPowerBounded_finset_sum (Finset.range J) hT hDpow) KA
  have hprod := hNs.mul hsum hT
  have hconst := (isPowerBounded_const T KE).mono (Eventually.of_forall hT) hexp
  have hX2 := hprod.add hconst hT
  rw [max_self] at hX2
  have hX := hX1.mul hX2 hT
  rw [zero_add] at hX
  exact hX.of_norm_le hmain
end
end Expdb
end
end


namespace Fleet687.Analytic
open Filter Topology
open scoped ContDiff FourierTransform NNReal

/-- Reflection for growth exponents of smooth dyadic exponential sums.
The phase is asymptotic, to every fixed derivative order and along every
choice of points of [1,2], to the model with derivative u^(-σ). -/
def FourierBProcess : Prop :=
  let interval : Set ℝ := Set.Icc 1 2
  let bound : ℝ≥0 → ℝ → Prop := fun α β =>
    ∀ (N T : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (a b : ℕ → ℕ),
      (∀ i, 1 ≤ N i) → (∀ i, 1 ≤ T i) →
      Tendsto (fun i => ‖T i‖) atTop atTop →
      (∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - (α:ℝ)‖) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, N i = T i ^ e i) →
      ((∀ i, ContDiffOn ℝ ∞ (F i) interval) ∧
        ∃ σ : ℝ, 0 < σ ∧ ∀ p : ℕ, ∀ u : ℕ → interval,
          Tendsto (fun i =>
            ‖iteratedDerivWithin (p+1) (F i) interval (u i) -
              iteratedDerivWithin p (fun x : ℝ => x ^ (-σ)) interval (u i)‖)
            atTop (𝓝 0)) →
      (∀ i, N i ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ 2 * N i) →
      ∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - β‖) atTop (𝓝 0) ∧
        Asymptotics.IsBigO atTop
          (fun i => ∑ n ∈ Finset.Icc (a i) (b i),
            (𝐞 (T i * F i ((n : ℝ) / N i)) : ℂ))
          (fun i => T i ^ e i)
  ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∀ {B : ℝ},
    bound (1-α) B → bound α ((α:ℝ)-1/2+B)

end Fleet687.Analytic

namespace Fleet687.Analytic
/-- The B-process follows from Poisson summation and the stationary-phase estimate. -/
theorem fourier_b_process : FourierBProcess := by
  exact @Expdb.isExponentSumBound_bProcess
end Fleet687.Analytic

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H2 := Fleet687.Analytic.fourier_b_process
