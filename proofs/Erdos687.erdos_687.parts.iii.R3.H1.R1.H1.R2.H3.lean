import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import Mathlib

-- Credit: @tharunekam

/-!
# Complementary logarithmic exponential sums from the B-process

Copyright (c) 2026 Expdb contributors. All rights reserved.
Released under the Apache License, Version 2.0, as described in the repository LICENSE. The 25 source modules come from teorth/expdb at
b6152785cc500eb1cb893d6799883d1f5aaff41b. The B-process is displayed as a
single explicit hypothesis. Its unconditional proof is the companion step H2.
This file derives both concrete exponent pairs and the normalized power 27/164
with an arbitrarily small loss. It retains the required definitions and lemmas.
One private lemma is renamed to preserve module scope. The two comparison
notations are expanded to their original definitions.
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
theorem isUnbounded_iff_forall_eventually_norm_ge (X : VariableObject α) :
    X.IsUnbounded ↔ ∀ C : ℝ, ∀ᶠ i in atTop, C ≤ ‖X i‖ := by
  rw [IsUnbounded, tendsto_atTop]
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
theorem IsEqUpToInfinitesimal.comp_of_isCompact {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsCompact s) (hf : ContinuousOn f s) {x y : VariableObject ℝ}
    (hxy : Expdb.IsEqUpToInfinitesimal (x) (y)) (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s) :
    Expdb.IsEqUpToInfinitesimal ((fun i ↦ f (x i))) ((fun i ↦ f (y i))) := by
  have hu := hs.uniformContinuousOn_of_continuous hf
  have hclose := (isEqUpToInfinitesimal_iff_tendsto_sub x y).1 hxy
  rw [isEqUpToInfinitesimal_iff_tendsto_sub, Metric.tendsto_nhds]
  rw [Metric.uniformContinuousOn_iff] at hu
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := hu ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hclose) δ hδ] with i hi
  simpa [dist_eq_norm] using hdist (x i) (hx i) (y i) (hy i)
    (by simpa [Real.dist_eq] using hi)
end InfinitesimalRelations
namespace VariableObject
theorem isBounded_iff_isBigO_one {E : Type*} [SeminormedAddCommGroup E]
    (X : VariableObject E) : X.IsBounded ↔ X =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_one_iff ℝ]
  rfl
theorem IsBounded.sub {E : Type*} [SeminormedAddCommGroup E] {X Y : VariableObject E}
    (hX : X.IsBounded) (hY : Y.IsBounded) : (X - Y).IsBounded := by
  rw [isBounded_iff_isBigO_one] at hX hY ⊢
  exact hX.sub hY
theorem IsBounded.mul {X Y : VariableObject ℝ} (hX : X.IsBounded) (hY : Y.IsBounded) :
    (X * Y).IsBounded := by
  rw [isBounded_iff_isBigO_one] at hX hY ⊢
  change (fun i ↦ X i * Y i) =O[atTop] (fun _ ↦ (1 : ℝ))
  simpa only [one_mul] using hX.mul hY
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
theorem isPowerAsymptotic_of_between_of_infinitesimal
    {N T δ : VariableObject ℝ} {α : ℝ}
    (hT : ∀ i, 1 < T i) (hN : ∀ i, 0 < N i)
    (hδ : δ.IsInfinitesimal)
    (hbetween : ∀ i,
      T i ^ (α - δ i) ≤ N i ∧ N i ≤ T i ^ (α + δ i)) :
    IsPowerAsymptotic N T α := by
  let exponent : VariableObject ℝ := fun i ↦ Real.logb (T i) (N i)
  refine ⟨exponent, ?_, Filter.Eventually.of_forall fun i ↦ ?_⟩
  · apply (isEqUpToInfinitesimal_iff_forall_pos
    exponent (VariableObject.fixed α)).2
    intro ε hε
    have hδsmall :=
      (VariableObject.isInfinitesimal_iff_forall_pos δ).1 hδ ε hε
    filter_upwards [hδsmall] with i hi
    have hlower : α - δ i ≤ exponent i :=
      (Real.le_logb_iff_rpow_le (hT i) (hN i)).2 (hbetween i).1
    have hupper : exponent i ≤ α + δ i :=
      (Real.logb_le_iff_le_rpow (hT i) (hN i)).2 (hbetween i).2
    rw [Real.norm_eq_abs, abs_lt]
    rw [Real.norm_eq_abs] at hi
    have hδupper : δ i < ε := (le_abs_self (δ i)).trans_lt hi
    constructor <;> dsimp [exponent, VariableObject.fixed] at * <;> linarith
  · exact (Real.rpow_logb (lt_trans zero_lt_one (hT i))
      (hT i).ne' (hN i)).symm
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
theorem IsPowerAsymptotic.tendsto_zero_of_neg
    {X T : VariableObject ℝ} {α : ℝ} (hX : IsPowerAsymptotic X T α)
    (hα : α < 0) (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    Tendsto X atTop (𝓝 0) := by
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).mp hTunbounded
  have hbetween := hX.eventually_between (Filter.Eventually.of_forall hT)
    (show 0 < -α / 2 by linarith)
  have hpowzero : Tendsto (fun i ↦ T i ^ (α + -α / 2)) atTop (𝓝 0) := by
    have : 0 < -(α + -α / 2) := by linarith
    simpa [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop this).comp hTtop
  apply squeeze_zero'
  · filter_upwards [hbetween] with i hi
    exact (Real.rpow_nonneg (zero_le_one.trans (hT i)) _).trans hi.1
  · exact hbetween.mono fun _ hi ↦ hi.2
  · exact hpowzero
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
theorem IsPowerAsymptotic.tendsto_logb {N T : VariableObject ℝ} {α : ℝ}
    (hNT : IsPowerAsymptotic N T α) (hT : ∀ᶠ i in atTop, 1 < T i) :
    Tendsto (fun i ↦ Real.logb (T i) (N i)) atTop (𝓝 α) := by
  obtain ⟨e, he, heq⟩ := hNT
  apply (isEqUpToInfinitesimal_fixed_iff_tendsto.mp he).congr'
  filter_upwards [heq, hT] with i hi hiT
  rw [hi, Real.logb_rpow (zero_lt_one.trans hiT) hiT.ne']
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
theorem isPowerAsymptotic_zero_of_tendsto_one
    {X T : VariableObject ℝ} (hX : Tendsto X atTop (𝓝 1))
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    IsPowerAsymptotic X T 0 :=
  isPowerAsymptotic_zero_of_tendsto_pos zero_lt_one hX hT hTunbounded
def floorRpow (T : VariableObject ℝ) (κ : ℝ) : VariableObject ℕ :=
  fun i ↦ max 1 ⌊T i ^ κ⌋₊
theorem floorRpow_pos (T : VariableObject ℝ) (κ : ℝ) (i : ℕ) :
    0 < floorRpow T κ i := by
  simp [floorRpow]
theorem tendsto_floorRpow_cast_div_rpow_one
    {T : VariableObject ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun i ↦ (floorRpow T κ i : ℝ) / T i ^ κ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun i ↦ T i ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp hT
  have hlarge : ∀ᶠ i in atTop, 1 ≤ T i ^ κ := hpow.eventually (eventually_ge_atTop 1)
  have hfloor : ∀ᶠ i in atTop,
      floorRpow T κ i = ⌊T i ^ κ⌋₊ := by
    filter_upwards [hlarge] with i hi
    exact max_eq_right ((Nat.one_le_floor_iff _).mpr hi)
  apply (tendsto_nat_floor_div_atTop.comp hpow).congr'
  filter_upwards [hfloor] with i hi
  simp only [Function.comp_apply]
  rw [hi]
theorem isPowerAsymptotic_floorRpow
    {T : VariableObject ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) :
    IsPowerAsymptotic (fun i ↦ (floorRpow T κ i : ℝ)) T κ := by
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).mp hTunbounded
  have hratio := tendsto_floorRpow_cast_div_rpow_one hκ hTtop
  have hTgt : ∀ᶠ i in atTop, 1 < T i := hTtop.eventually (eventually_gt_atTop 1)
  have hqpos : ∀ᶠ i in atTop, 0 < (floorRpow T κ i : ℝ) :=
    Filter.Eventually.of_forall fun i ↦ by exact_mod_cast floorRpow_pos T κ i
  apply isPowerAsymptotic_of_logb_tendsto hTgt hqpos
  have hlogratio : Tendsto (fun i ↦
      Real.log ((floorRpow T κ i : ℝ) / T i ^ κ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hlogTtop := Real.tendsto_log_atTop.comp hTtop
  have hsmall := hlogratio.div_atTop hlogTtop
  have hlimit : Tendsto (fun i ↦ κ +
      Real.log ((floorRpow T κ i : ℝ) / T i ^ κ) / (Real.log ∘ T) i)
      atTop (𝓝 κ) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ κ) atTop (𝓝 κ)).add hsmall
  apply hlimit.congr'
  filter_upwards [hTgt] with i hi
  rw [Real.logb]
  have hTi : 0 < T i := zero_lt_one.trans hi
  have hqi : 0 < (floorRpow T κ i : ℝ) := by exact_mod_cast floorRpow_pos T κ i
  rw [Real.log_div hqi.ne' (Real.rpow_pos_of_pos hTi κ).ne', Real.log_rpow hTi]
  dsimp only [Function.comp_apply]
  field_simp [(Real.log_pos hi).ne']
  ring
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
theorem IsPowerBounded.of_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β : ℝ}
    (hX : IsPowerBounded (fun i ↦ ‖X i‖ ^ 2) T (2 * β))
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded) : IsPowerBounded X T β := by
  apply (isPowerBounded_iff_forall_pos X T β hT hTunbounded).2
  intro ε hε
  have hO := (isPowerBounded_iff_forall_pos _ T (2 * β) hT hTunbounded).1 hX
    (2 * ε) (by linarith)
  have hpow (i : ℕ) : (T i ^ (β + ε)) ^ 2 = T i ^ (2 * β + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hT i))]
    congr 1
    norm_num
    ring
  have hsq : ((fun i ↦ ‖X i‖) ^ 2) =O[atTop] ((fun i ↦ T i ^ (β + ε)) ^ 2) := by
    change (fun i ↦ ‖X i‖ ^ 2) =O[atTop] (fun i ↦ (T i ^ (β + ε)) ^ 2)
    simpa only [hpow] using hO
  exact Asymptotics.isBigO_norm_left.mp (hsq.of_pow (by decide : (2 : ℕ) ≠ 0))
theorem isPowerBounded_of_subsequences {E : Type*} [SeminormedAddCommGroup E]
    {X : VariableObject E} {T : VariableObject ℝ} {β : ℝ}
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        IsPowerBounded (X ∘ φ ∘ ψ) (T ∘ φ ∘ ψ) β) :
    IsPowerBounded X T β := by
  apply (isPowerBounded_iff_forall_pos X T β hT hTunbounded).2
  intro ε hε
  by_contra hO
  have hbad : ∀ k, ∃ i ≥ k, T i ^ (β + ε) < ‖X i‖ := by
    intro k
    by_contra hk
    push Not at hk
    apply hO
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop k] with i hi
    simpa only [one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)] using hk i hi
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hbad)
  obtain ⟨ψ, hψ, hbound⟩ := hsub φ hφ
  have hT' : ∀ i, 1 ≤ (T ∘ φ ∘ ψ) i := fun i ↦ hT _
  have hTtop := (VariableObject.isUnbounded_iff_tendsto_atTop
    (fun i ↦ zero_le_one.trans (hT i))).1 hTunbounded
  have hT'unbounded : VariableObject.IsUnbounded (T ∘ φ ∘ ψ) :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT' i))).2
      ((hTtop.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
  have hle := exponent_le_of_isPowerBounded_of_eventually_norm_ge_rpow
    hT' hT'unbounded hbound zero_lt_one
    (Filter.Eventually.of_forall fun i ↦ by simpa using (hφbad (ψ i)).le)
  linarith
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
open Classical in
private noncomputable def extend_subsequence
    (E : VariableObject (Set ι)) (hE : ∀ i, (E i).Nonempty)
    (φ : ℕ → ℕ) (x : ∀ n, E (φ n)) : ∀ j, E j :=
  fun j =>
    if h : ∃ n, φ n = j then
      (show E (φ h.choose) = E j by rw [h.choose_spec]) ▸ x h.choose
    else ⟨(hE j).choose, (hE j).choose_spec⟩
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
theorem iteratedDerivWithin_comp_affine_of_mapsTo
    {f : ℝ → ℝ} {s t : Set ℝ} {x c d : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : x ∈ s) (hst : Set.MapsTo (fun y ↦ c * y + d) s t) :
    iteratedDerivWithin n (fun y ↦ f (c * y + d)) s x =
      c ^ n * iteratedDerivWithin n f t (c * x + d) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hcx : c * x + d ∈ t := hst hx
      have heq : Set.EqOn
          (iteratedDerivWithin n (fun y ↦ f (c * y + d)) s)
          (fun y ↦ c ^ n * iteratedDerivWithin n f t (c * y + d)) s :=
        fun y hy ↦ ih hf.of_succ hy
      have houter : DifferentiableWithinAt ℝ (iteratedDerivWithin n f t) t (c * x + d) :=
        hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr n.lt_succ_self) ht _ hcx
      have haffine : HasDerivWithinAt (fun y : ℝ ↦ c * y + d) c s x := by
        simpa using (((hasDerivAt_id x).const_mul c).add_const d |>.hasDerivWithinAt)
      have hcomp : DifferentiableWithinAt ℝ
          (fun y ↦ iteratedDerivWithin n f t (c * y + d)) s x := by
        change DifferentiableWithinAt ℝ
          ((iteratedDerivWithin n f t) ∘ fun y ↦ c * y + d) s x
        exact houter.comp x haffine.differentiableWithinAt hst
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (ih hf.of_succ hx),
        derivWithin_const_mul _ hcomp, iteratedDerivWithin_succ,
        ← Function.comp_def, derivWithin.scomp x houter
          haffine.differentiableWithinAt hst]
      rw [haffine.derivWithin (hs.uniqueDiffWithinAt hx)]
      simp only [pow_succ]
      ring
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
theorem contDiffOn_modelPhase (σ : ℝ) :
    ContDiffOn ℝ ∞ (modelPhase σ) phaseInterval := by
  intro u hu
  exact (Real.contDiffAt_rpow_const_of_ne
    (ne_of_gt (zero_lt_one.trans_le hu.1))).contDiffWithinAt
theorem iteratedDerivWithin_modelPhase (σ : ℝ) (p : ℕ) {u : ℝ}
    (hu : u ∈ phaseInterval) :
    iteratedDerivWithin p (modelPhase σ) phaseInterval u =
      (descPochhammer ℝ p).eval (-σ) * u ^ (-σ - p) := by
  have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu.1)
  have hsmooth : ContDiffAt ℝ p (modelPhase σ) u := by
    change ContDiffAt ℝ p (fun x : ℝ ↦ x ^ (-σ)) u
    exact Real.contDiffAt_rpow_const_of_ne hu0
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_phaseInterval hsmooth hu,
    iteratedDeriv_eq_iterate]
  exact Real.iter_deriv_rpow_const (-σ) u p
theorem norm_iteratedDerivWithin_modelPhase_le {σ : ℝ} (hσ : 0 ≤ σ) (p : ℕ)
    {u : ℝ} (hu : u ∈ phaseInterval) :
    ‖iteratedDerivWithin p (modelPhase σ) phaseInterval u‖ ≤
      ‖(descPochhammer ℝ p).eval (-σ)‖ := by
  rw [iteratedDerivWithin_modelPhase σ p hu, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hu.1) _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hu.1 (by
      have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith))
    (norm_nonneg ((descPochhammer ℝ p).eval (-σ)))
theorem continuousOn_iteratedDerivWithin_modelPhase (σ : ℝ) (p : ℕ) :
    ContinuousOn (iteratedDerivWithin p (modelPhase σ) phaseInterval) phaseInterval :=
  (contDiffOn_modelPhase σ).continuousOn_iteratedDerivWithin
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl p) uniqueDiffOn_phaseInterval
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
theorem IsModelPhaseFunctionWith.comp_affine_tendsto_id
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) {c d : VariableObject ℝ}
    (hc : Tendsto c atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 0))
    (hmap : ∀ i, Set.MapsTo (fun u ↦ c i * u + d i) phaseInterval phaseInterval) :
    IsModelPhaseFunctionWith (fun i u ↦ F i (c i * u + d i)) σ := by
  refine ⟨fun i ↦ (hF.isPhaseFunction i).comp (by fun_prop) (hmap i), ?_⟩
  intro p u
  rw [VariableObject.IsInfinitesimal]
  let v : ∀ i, phaseInterval :=
    fun i ↦ ⟨c i * (u i : ℝ) + d i, hmap i (u i).property⟩
  have herr := hF.error_isChoicewiseInfinitesimal p v
  rw [VariableObject.IsInfinitesimal] at herr
  have hcsub : Tendsto (fun i ↦ c i - 1) atTop (𝓝 0) := by
    simpa using hc.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  have huBounded : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ fun i ↦ (u i : ℝ)) :=
    Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall fun i ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg
        (zero_le_one.trans (u i).property.1)]
      exact (u i).property.2
  have hmul : Tendsto (fun i ↦ (c i - 1) * (u i : ℝ)) atTop (𝓝 0) :=
    hcsub.zero_mul_isBoundedUnder_le huBounded
  have hvsub : Tendsto (fun i ↦ (v i : ℝ) - (u i : ℝ)) atTop (𝓝 0) := by
    convert hmul.add hd using 1
    · ext i
      dsimp [v]
      ring_nf
    · ring_nf
  have hcpow : Tendsto (fun i ↦ c i ^ (p + 1)) atTop (𝓝 1) := by
    simpa using hc.pow (p + 1)
  have href := continuousOn_iteratedDerivWithin_modelPhase σ p
  have hrefclose : Tendsto (fun i ↦
      iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
        iteratedDerivWithin p (modelPhase σ) phaseInterval (u i)) atTop (𝓝 0) :=
    (isEqUpToInfinitesimal_iff_tendsto_sub _ _).1
      (IsEqUpToInfinitesimal.comp_of_isCompact isCompact_Icc href
        ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).2 hvsub)
        (fun i ↦ (v i).property) (fun i ↦ (u i).property))
  have hzero : Tendsto (fun i ↦ c i ^ (p + 1) - 1) atTop (𝓝 0) := by
    simpa using hcpow.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn href
  have hrefBounded : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ fun i ↦
        iteratedDerivWithin p (modelPhase σ) phaseInterval (v i)) :=
    Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall fun i ↦
      hD (v i) (v i).property
  have hscale : Tendsto (fun i ↦
      (c i ^ (p + 1) - 1) *
        iteratedDerivWithin p (modelPhase σ) phaseInterval (v i)) atTop (𝓝 0) :=
    hzero.zero_mul_isBoundedUnder_le hrefBounded
  have hmajor : Tendsto (fun i ↦
      ‖c i ^ (p + 1)‖ * ‖modelPhaseErrorAt (F i) σ p (v i)‖ +
        ‖(c i ^ (p + 1) - 1) *
            iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) +
          (iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
            iteratedDerivWithin p (modelPhase σ) phaseInterval (u i))‖)
      atTop (𝓝 0) := by
    simpa using (hcpow.norm.mul herr).add (hscale.add hrefclose).norm
  apply squeeze_zero' (g := fun i ↦
    ‖c i ^ (p + 1)‖ * ‖modelPhaseErrorAt (F i) σ p (v i)‖ +
      ‖(c i ^ (p + 1) - 1) *
          iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) +
        (iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
          iteratedDerivWithin p (modelPhase σ) phaseInterval (u i))‖)
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [] with i
    change ‖modelPhaseErrorAt (fun x ↦ F i (c i * x + d i)) σ p (u i)‖ ≤ _
    rw [modelPhaseErrorAt,
      iteratedDerivWithin_comp_affine_of_mapsTo (s := phaseInterval) (t := phaseInterval)
        ((hF.isPhaseFunction i).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p + 1)))
        uniqueDiffOn_phaseInterval uniqueDiffOn_phaseInterval (u i).property (hmap i)]
    change ‖c i ^ (p + 1) *
        iteratedDerivWithin (p + 1) (F i) phaseInterval (v i) - _‖ ≤ _
    rw [show iteratedDerivWithin (p + 1) (F i) phaseInterval (v i) =
        modelPhaseErrorAt (F i) σ p (v i) +
          iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) by
      simp [modelPhaseErrorAt]]
    calc
      _ = ‖c i ^ (p + 1) * modelPhaseErrorAt (F i) σ p (v i) +
          ((c i ^ (p + 1) - 1) *
              iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) +
            (iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
              iteratedDerivWithin p (modelPhase σ) phaseInterval (u i)))‖ := by
        congr 1
        ring
      _ ≤ ‖c i ^ (p + 1)‖ * ‖modelPhaseErrorAt (F i) σ p (v i)‖ +
          ‖(c i ^ (p + 1) - 1) *
              iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) +
            (iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
              iteratedDerivWithin p (modelPhase σ) phaseInterval (u i))‖ := by
        simpa only [norm_mul] using norm_add_le
          (c i ^ (p + 1) * modelPhaseErrorAt (F i) σ p (v i))
          ((c i ^ (p + 1) - 1) *
              iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) +
            (iteratedDerivWithin p (modelPhase σ) phaseInterval (v i) -
              iteratedDerivWithin p (modelPhase σ) phaseInterval (u i)))
      _ = _ := by rfl
  · exact hmajor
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
theorem isModelPhaseFunction_of_approximations
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ}
    {σ : ℝ} {P : VariableObject ℕ} {δ : VariableObject ℝ}
    (hσ : 0 < σ)
    (hP : ∀ p : ℕ, ∀ᶠ i in atTop, p ≤ P i)
    (hδ : δ.IsInfinitesimal)
    (happrox : ∀ i, IsApproximateModelPhaseFunction (F i) σ (P i) (δ i)) :
    IsModelPhaseFunction F := by
  refine ⟨fun i ↦ (happrox i).1, σ, hσ, ?_⟩
  intro p
  apply (VariableFunction.isChoicewiseInfinitesimal_iff_forall_pos_uniform
    (VariableObject.fixed phaseInterval)
    (fun _ ↦ ⟨1, by simp [phaseInterval]⟩)
    (modelPhaseError F σ p)).2
  intro ε hε
  have hδsmall :=
    (VariableObject.isInfinitesimal_iff_forall_pos δ).1 hδ ε hε
  filter_upwards [hP p, hδsmall] with i hip hiδ
  intro u
  have herror := (happrox i).2 p hip u
  rw [Real.norm_eq_abs] at hiδ
  exact lt_of_le_of_lt herror ((le_abs_self (δ i)).trans_lt hiδ)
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
theorem logPhase_integral_eq_mainTerm
    {N T : ℝ} (hN : 0 < N) :
    (∫ x in N..2 * N, (𝐞 (T * Real.log (x / N)) : ℂ)) =
      logPhaseMainTerm N T := by
  let r : ℂ := (2 * Real.pi : ℂ) * Complex.I * T
  have hchar (u : ℝ) (hu : 0 < u) :
      (𝐞 (T * Real.log u) : ℂ) = (u : ℂ) ^ r := by
    rw [Real.fourierChar_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')]
    rw [← Complex.ofReal_log hu.le]
    congr 1
    dsimp [r]
    push_cast
    ring
  have hscale :
      (∫ x in N..2 * N, (𝐞 (T * Real.log (x / N)) : ℂ)) =
        (N : ℂ) * ∫ u in (1 : ℝ)..2, (𝐞 (T * Real.log u) : ℂ) := by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (f := fun x : ℝ ↦ (𝐞 (T * Real.log (x / N)) : ℂ))
      (a := (1 : ℝ)) (b := 2) N
    rw [show N * (1 : ℝ) = N by ring, show N * 2 = 2 * N by ring] at h
    rw [← h, Complex.real_smul]
    refine congrArg (fun z : ℂ ↦ (N : ℂ) * z) ?_
    apply intervalIntegral.integral_congr
    intro u _
    exact congrArg (fun y : ℝ ↦ (𝐞 (T * Real.log y) : ℂ))
      (by field_simp [hN.ne'] : N * u / N = u)
  rw [hscale]
  have hint :
      (∫ u in (1 : ℝ)..2, (𝐞 (T * Real.log u) : ℂ)) =
        ((2 : ℂ) ^ (r + 1) - (1 : ℂ) ^ (r + 1)) / (r + 1) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      (fun u hu ↦ hchar u (by linarith [hu.1]))]
    exact integral_cpow (Or.inl (by simp [r]))
  rw [hint, Complex.one_cpow]
  rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  have htwo : (2 : ℂ) ^ r = (𝐞 (T * Real.log 2) : ℂ) :=
    (hchar 2 (by norm_num)).symm
  simp only [htwo]
  dsimp [logPhaseMainTerm, r]
  ring
theorem norm_logPhaseMainTerm_bounds
    {N T : ℝ} (hN : 0 < N) (hT : 1 ≤ T) :
    (1 / (1 + 2 * Real.pi)) * (N / T) ≤ ‖logPhaseMainTerm N T‖ ∧
      ‖logPhaseMainTerm N T‖ ≤ (3 / (2 * Real.pi)) * (N / T) := by
  let τ : ℂ := (2 * Real.pi : ℂ) * Complex.I
  let denom : ℂ := 1 + τ * T
  have hdenom : denom ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [denom, τ] at hre
  have hnumLower : 1 ≤ ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ := by
    calc
      1 = ‖(2 : ℂ) * 𝐞 (T * Real.log 2)‖ - ‖(1 : ℂ)‖ := by norm_num [norm_mul, Circle.norm_coe]
      _ ≤ ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ := norm_sub_norm_le _ _
  have hnumUpper : ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ ≤ 3 := by
    calc
      ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ ≤
          ‖(2 : ℂ) * 𝐞 (T * Real.log 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 3 := by norm_num [norm_mul, Circle.norm_coe]
  have hdenUpper : ‖denom‖ ≤ (1 + 2 * Real.pi) * T := by
    calc
      ‖denom‖ ≤ ‖(1 : ℂ)‖ + ‖τ * T‖ := by
        dsimp [denom]
        exact norm_add_le _ _
      _ = 1 + 2 * Real.pi * T := by
        dsimp [τ]
        simp [Complex.norm_real, Real.norm_eq_abs, Real.pi_pos.le,
          abs_of_nonneg (le_trans zero_le_one hT)]
      _ ≤ (1 + 2 * Real.pi) * T := by
        nlinarith [Real.pi_pos]
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hdenLower : 2 * Real.pi * T ≤ ‖denom‖ := by
    have him := Complex.abs_im_le_norm denom
    simpa [denom, τ, abs_of_pos Real.pi_pos, abs_of_pos hTpos] using him
  have hdenpos : 0 < ‖denom‖ := norm_pos_iff.mpr hdenom
  have hcoefpos : 0 < 1 + 2 * Real.pi := by positivity
  constructor
  · rw [logPhaseMainTerm, show (1 + (2 * Real.pi : ℂ) * Complex.I * T) = denom by
      simp only [denom, τ, mul_assoc], norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    apply (le_div_iff₀ hdenpos).2
    calc
      (1 / (1 + 2 * Real.pi)) * (N / T) * ‖denom‖ ≤
          (1 / (1 + 2 * Real.pi)) * (N / T) * ((1 + 2 * Real.pi) * T) := by
        gcongr
      _ = N := by field_simp [hcoefpos.ne', hTpos.ne']
      _ ≤ N * ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnumLower hN.le
  · rw [logPhaseMainTerm, show (1 + (2 * Real.pi : ℂ) * Complex.I * T) = denom by
      simp only [denom, τ, mul_assoc], norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    apply (div_le_iff₀ hdenpos).2
    calc
      N * ‖(2 : ℂ) * 𝐞 (T * Real.log 2) - 1‖ ≤ N * 3 :=
        mul_le_mul_of_nonneg_left hnumUpper hN.le
      _ = (3 / (2 * Real.pi) * (N / T)) * (2 * Real.pi * T) := by
        field_simp [Real.pi_ne_zero, hTpos.ne']
      _ ≤ (3 / (2 * Real.pi) * (N / T)) * ‖denom‖ := by
        exact mul_le_mul_of_nonneg_left hdenLower (by positivity)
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
theorem norm_exponentialSumAt_le_add_one (F : ℝ → ℝ) (T N : ℝ) (a b : ℕ) :
    ‖exponentialSumAt F T N a b‖ ≤ (b : ℝ) + 1 := by
  calc
    ‖exponentialSumAt F T N a b‖ ≤ ((Finset.Icc a b).card : ℝ) :=
      norm_exponentialSumAt_le_card _ _ _ _ _
    _ ≤ (b : ℝ) + 1 := by
      rw [Nat.card_Icc]
      exact_mod_cast Nat.sub_le _ _
@[simp] theorem exponentialSumAt_self (F : ℝ → ℝ) (T N : ℝ) (a : ℕ) :
    exponentialSumAt F T N a a = oscillatory F T N a := by
  simp [exponentialSumAt]
theorem exponentialSumAt_of_lt {a b : ℕ} (hab : b < a) (F : ℝ → ℝ) (T N : ℝ) :
    exponentialSumAt F T N a b = 0 := by
  simp [exponentialSumAt, Finset.Icc_eq_empty (by omega : ¬ a ≤ b)]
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
private theorem norm_variable_exponentialSum_le_three_mul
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
      norm_variable_exponentialSum_le_three_mul F T N a b hN hab i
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
private theorem isExponentSumBound_of_nonAsymptotic
    {α : ℝ≥0} {β : ℝ}
    (hbound : IsExponentSumBoundNonAsymptotic α β) :
    IsExponentSumBound α β := by
  intro N T F a b hN hT hTunbounded hNT hF hab
  apply (isPowerBounded_iff_forall_pos
    (exponentialSum F T N a b) T β hT hTunbounded).2
  intro ε hε
  rcases hF with ⟨hphase, σ, hσ, herror⟩
  obtain ⟨δ, hδ, P, hP, C, hC, hfixed⟩ :=
    hbound ε hε σ hσ
  have hTC : ∀ᶠ i in atTop, C ≤ T i := by
    have hnorm := (VariableObject.isUnbounded_iff_forall_eventually_norm_ge T).1
      hTunbounded C
    filter_upwards [hnorm] with i hi
    simpa [Real.norm_eq_abs, abs_of_nonneg
      (le_trans zero_le_one (hT i))] using hi
  have hNT' :=
    hNT.eventually_between
      (Filter.Eventually.of_forall hT) hδ
  have happrox :=
    (IsModelPhaseFunctionWith.mk hphase herror).eventually_isApproximate P hδ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hTC, hNT', happrox] with i hiT hiNT hiF
  simpa only [exponentialSum_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hT i)) _)] using
      hfixed (T i) (N i) (F i) (a i) (b i)
        hiT hiNT.1 hiNT.2 hiF (hab i)
theorem approximate_model_phase_deriv_bounds
    {σ : ℝ} (hσ : 0 < σ) (P : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {δ : ℝ} {F : ℝ → ℝ},
        δ ≤ min ((2 : ℝ) ^ (-σ) / 2) 1 →
        IsApproximateModelPhaseFunction F σ P δ →
        HasPhaseFirstDerivLowerBound F ((2 : ℝ) ^ (-σ) / 2) ∧
        HasPhaseDerivBound F (P + 1) K := by
  let B : ℕ → ℝ := fun p ↦ ‖(descPochhammer ℝ p).eval (-σ)‖
  have hBnonneg (p : ℕ) : 0 ≤ B p := norm_nonneg _
  have hB (p : ℕ) (u : phaseInterval) :
      ‖iteratedDerivWithin p (modelPhase σ) phaseInterval u‖ ≤ B p :=
    norm_iteratedDerivWithin_modelPhase_le hσ.le p u.property
  let K : ℝ := 1 + ∑ p ∈ Finset.range (P + 1), B p
  have hK : 1 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hBnonneg p)
  refine ⟨K, hK, ?_⟩
  intro δ F hδ hF
  have hδc : δ ≤ (2 : ℝ) ^ (-σ) / 2 := hδ.trans (min_le_left _ _)
  have hδone : δ ≤ 1 := hδ.trans (min_le_right _ _)
  constructor
  · intro u hu
    have huPos : 0 < (u : ℝ) := zero_lt_one.trans_le hu.1
    have huLower : (2 : ℝ) ^ (-σ) ≤ (u : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos huPos hu.2 (neg_nonpos.mpr hσ.le)
    have he := hF.2 0 (Nat.zero_le P) ⟨u, hu⟩
    rw [Real.norm_eq_abs, abs_le] at he
    simp only [modelPhaseErrorAt, modelPhase, zero_add, iteratedDerivWithin_zero] at he
    linarith
  · intro k hk hkP u hu
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hpP : p ≤ P := by omega
    have hpMem : p ∈ Finset.range (P + 1) := Finset.mem_range.mpr (by omega)
    have he := hF.2 p hpP ⟨u, hu⟩
    rw [modelPhaseErrorAt] at he
    have htriangle :
        ‖iteratedDerivWithin (p + 1) F phaseInterval u‖ ≤
          ‖iteratedDerivWithin (p + 1) F phaseInterval u -
            iteratedDerivWithin p (modelPhase σ) phaseInterval u‖ +
          ‖iteratedDerivWithin p (modelPhase σ) phaseInterval u‖ :=
      norm_le_norm_sub_add _ _
    calc
      ‖iteratedDerivWithin (1 + p) F phaseInterval u‖ ≤ 1 + B p := by
        simpa [Nat.add_comm] using htriangle.trans (add_le_add (he.trans hδone) (hB p ⟨u, hu⟩))
      _ ≤ K := by
        dsimp [K]
        gcongr
        exact Finset.single_le_sum (fun q _ ↦ hBnonneg q) hpMem
theorem isApproximateModelPhaseFunction_log (P : ℕ) :
    IsApproximateModelPhaseFunction Real.log 1 P 0 := by
  refine ⟨isModelPhaseFunction_log.1 0, ?_⟩
  intro p _ u
  rw [modelPhaseErrorAt, iteratedDerivWithin_log_eq_rpow_neg_one, sub_self, norm_zero]
private theorem nonAsymptotic_of_isExponentSumBound
    {α : ℝ≥0} {β : ℝ} (hbound : IsExponentSumBound α β) :
    IsExponentSumBoundNonAsymptotic α β := by
  intro ε hε σ hσ
  by_contra hfailure
  push Not at hfailure
  let δ : VariableObject ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  let P : VariableObject ℕ := fun i ↦ i + 1
  let C : VariableObject ℝ := fun i ↦ (i : ℝ) + 3
  have hδpos : ∀ i, 0 < δ i := fun i ↦ by
    dsimp [δ]
    positivity
  have hPone : ∀ i, 1 ≤ P i := fun i ↦ by
    dsimp [P]
    omega
  have hCone : ∀ i, 1 ≤ C i := fun i ↦ by
    dsimp [C]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  choose T N F a b hCT hlower hupper happrox hab hviolate using fun i ↦
    hfailure (δ i) (hδpos i) (P i) (hPone i) (C i) (hCone i)
  have hTgt : ∀ i, 1 < T i := fun i ↦ by
    have hCthree : 3 ≤ C i := by
      dsimp [C]
      exact le_add_of_nonneg_left (Nat.cast_nonneg i)
    linarith [hCT i]
  have hTone : ∀ i, 1 ≤ T i := fun i ↦ (hTgt i).le
  have hTunbounded : VariableObject.IsUnbounded T := by
    apply (VariableObject.isUnbounded_iff_forall_eventually_norm_ge T).2
    intro D
    obtain ⟨k : ℕ, hk : D ≤ (k : ℝ)⟩ := exists_nat_ge D
    filter_upwards [eventually_ge_atTop k] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (hTone i))]
    calc
      D ≤ (k : ℝ) := hk
      _ ≤ (i : ℝ) := by exact_mod_cast hi
      _ ≤ C i := by
        dsimp [C]
        linarith
      _ ≤ T i := hCT i
  have hδinfinitesimal : δ.IsInfinitesimal := by
    rw [VariableObject.IsInfinitesimal]
    have hlim : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert hlim using 1
    ext i
    rw [Real.norm_eq_abs, abs_of_pos (hδpos i)]
  have hPtop : ∀ p : ℕ, ∀ᶠ i in atTop, p ≤ P i := by
    intro p
    filter_upwards [eventually_ge_atTop p] with i hi
    dsimp [P]
    omega
  have hNpos : ∀ i, 0 < N i := fun i ↦
    lt_of_lt_of_le
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hTgt i)) _)
      (hlower i)
  have hβnonneg : 0 ≤ β := hbound.nonneg
  have hNone : ∀ i, 1 ≤ N i := by
    intro i
    by_contra hiN
    have hNlt : N i < 1 := lt_of_not_ge hiN
    have hblt : (b i : ℝ) < 2 := lt_of_le_of_lt (hab i).2 (by linarith)
    have hbNat : b i < 2 := by exact_mod_cast hblt
    have hsum :
        ‖exponentialSumAt (F i) (T i) (N i) (a i) (b i)‖ ≤ 2 := by
      calc
        ‖exponentialSumAt (F i) (T i) (N i) (a i) (b i)‖ ≤
            (b i : ℝ) + 1 :=
          norm_exponentialSumAt_le_add_one
            (F i) (T i) (N i) (a i) (b i)
        _ ≤ 2 := by
          have : b i ≤ 1 := by omega
          exact_mod_cast Nat.add_le_add_right this 1
    have hpow : 1 ≤ T i ^ (β + ε) :=
      Real.one_le_rpow (hTone i) (by linarith)
    have hCthree : 3 ≤ C i := by
      dsimp [C]
      exact le_add_of_nonneg_left (Nat.cast_nonneg i)
    have hrhs : 3 ≤ C i * T i ^ (β + ε) := by
      calc
        3 ≤ C i := hCthree
        _ = C i * 1 := by ring
        _ ≤ C i * T i ^ (β + ε) :=
          mul_le_mul_of_nonneg_left hpow (le_trans (by norm_num) hCthree)
    linarith [hviolate i]
  have hNT : IsPowerAsymptotic N T (α : ℝ) :=
    isPowerAsymptotic_of_between_of_infinitesimal hTgt hNpos
      hδinfinitesimal
      (fun i ↦ ⟨hlower i, hupper i⟩)
  have hF : IsModelPhaseFunction F :=
    isModelPhaseFunction_of_approximations hσ hPtop
      hδinfinitesimal happrox
  have hasymptotic :=
    hbound N T F a b hNone hTone hTunbounded hNT hF hab
  have hO :=
    (isPowerBounded_iff_forall_pos
      (exponentialSum F T N a b) T β hTone hTunbounded).1
      hasymptotic (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := hO.bound
  have hCK : ∀ᶠ i in atTop, K ≤ C i := by
    obtain ⟨k : ℕ, hk : K ≤ (k : ℝ)⟩ := exists_nat_ge K
    filter_upwards [eventually_ge_atTop k] with i hi
    calc
      K ≤ (k : ℝ) := hk
      _ ≤ (i : ℝ) := by exact_mod_cast hi
      _ ≤ C i := by
        dsimp [C]
        linarith
  obtain ⟨i, hiK, hiCK⟩ := (hK.and hCK).exists
  have hnorm :
      ‖exponentialSumAt (F i) (T i) (N i) (a i) (b i)‖ ≤
        K * T i ^ (β + ε / 2) := by
    simpa only [exponentialSum_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hTone i)) _)] using hiK
  have hdominated :
      ‖exponentialSumAt (F i) (T i) (N i) (a i) (b i)‖ ≤
        C i * T i ^ (β + ε) := by
    calc
      ‖exponentialSumAt (F i) (T i) (N i) (a i) (b i)‖ ≤
          K * T i ^ (β + ε / 2) := hnorm
      _ ≤ C i * T i ^ (β + ε / 2) := by
        exact mul_le_mul_of_nonneg_right hiCK
          (Real.rpow_nonneg (le_trans zero_le_one (hTone i)) _)
      _ ≤ C i * T i ^ (β + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hTone i) (by linarith))
          (le_trans zero_le_one (hCone i))
  exact (not_lt_of_ge hdominated) (hviolate i)
theorem exponentSumGrowthExponent_le_iff_nonAsymptotic
    {α : ℝ≥0} {β : ℝ} :
    exponentSumGrowthExponent α ≤ β ↔
      IsExponentSumBoundNonAsymptotic α β := by
  rw [exponentSumGrowthExponent_le_iff]
  exact ⟨nonAsymptotic_of_isExponentSumBound,
    isExponentSumBound_of_nonAsymptotic⟩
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
private theorem contDiff_presaw : ContDiff ℝ ⊤ (presaw s a) := by
  exact ((contDiff_bernoulliFun _).comp (contDiff_id.sub contDiff_const)).const_smul _
private theorem hasDerivAt_presaw {x : ℝ} :
    HasDerivAt (presaw (s + 1) a) (presaw s a x) x := by
  have e : presaw (s + 1) a = (fun x ↦ presaw (s + 1) a x) := rfl
  simp only [presaw, Nat.factorial_succ, mul_comm _ s.factorial, Nat.cast_mul,
    mul_inv, ← smul_smul, e]
  apply HasDerivAt.fun_const_smul
  have s0 : ((s + 1 : ℕ) : ℝ) ≠ 0 := by
    simp only [Nat.cast_ne_zero]
    omega
  have sc : s = s + 1 - 1 := by
    omega
  rw [← inv_smul_smul₀ s0 (x := bernoulliFun s (x - ↑a))]
  nth_rw 5 [sc]
  apply HasDerivAt.fun_const_smul
  rw [Nat.cast_smul_eq_nsmul]
  rw [← mul_one ((s + 1) • bernoulliFun (s + 1 - 1) (x - ↑a))]
  simp only [nsmul_eq_mul]
  exact HasDerivAt.comp _ (hasDerivAt_bernoulliFun (s + 1) _) (h := fun x : ℝ ↦ x - a)
    ((hasDerivAt_id' x).sub_const _)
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
private theorem abs_bernoulliFun_le (s : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) :
    |bernoulliFun s x| ≤ ∑ i ∈ Finset.range (s + 1),
      |(_root_.bernoulli (s - i) : ℝ) * (s.choose i : ℝ)| := by
  rw [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_natCast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
lemma abs_saw_le (s : ℕ) (x : ℝ) : |saw s x| ≤ sawBound s := by
  have hs : 0 ≤ (s.factorial : ℝ)⁻¹ := by positivity
  rw [saw_eq_bernoulliFun_fract, sawBound, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left
    (abs_bernoulliFun_le s _ (unitInterval.fract_mem x)) hs
@[simp] lemma sawBound_nonneg {s : ℕ} : 0 ≤ sawBound s := by
  simp only [sawBound]
  positivity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {t : Set ℝ} {b c : ℤ} {n : ℕ}
private theorem intervalIntegrable_presaw_smul
    (fc : ContDiffOn ℝ n f t) {a b : ℝ} (ab : a ≤ b)
    (u : UniqueDiffOn ℝ t) (abt : Icc a b ⊆ t) {s : ℕ} :
    IntervalIntegrable (fun x ↦ presaw s c x • iteratedDerivWithin n f t x) volume a b := by
  refine (contDiff_presaw.continuous.continuousOn.smul ?_).intervalIntegrable
  simp only [uIcc_of_le ab]
  exact (fc.continuousOn_iteratedDerivWithin le_rfl u).mono abt
private theorem integral_saw_eq_integral_presaw :
    ∫ x in a..a + 1, saw s x • iteratedDerivWithin s f t x =
      ∫ x in a..a + 1, presaw s a x • iteratedDerivWithin s f t x := by
  apply intervalIntegral.integral_congr_ae
  have e : uIoc (a : ℝ) (a + 1) =ᵐ[volume] Ioo a (a + 1) := by
    rw [uIoc_of_le]
    · exact MeasureTheory.Ioo_ae_eq_Ioc.symm
    · simp only [(lt_add_one _).le]
  simp only [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
    MeasureTheory.ae_restrict_congr_set e,
    MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  filter_upwards
  intro x m
  rw [saw_eqOn (a := a)]
  exact Ioo_subset_Ico_self m
private theorem presaw_smul_iteratedDeriv_by_parts [CompleteSpace E]
    (fc : ContDiffOn ℝ (s + 1) f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (a + 1) ⊆ t) :
    ∫ x in a..a + 1, presaw s c x • iteratedDerivWithin s f t x =
      presaw (s + 1) c (a + 1) • iteratedDerivWithin s f t (a + 1) -
      presaw (s + 1) c a • iteratedDerivWithin s f t a -
      ∫ x in a..a + 1, presaw (s + 1) c x • iteratedDerivWithin (s + 1) f t x := by
  have i0 := intervalIntegrable_presaw_smul (s := s) (c := c) fc.of_succ (by linarith) u abt
  have i1 : IntervalIntegrable (fun x ↦ presaw (s + 1) c x •
      iteratedDerivWithin (s + 1) f t x) volume (a : ℝ) (a + 1) :=
    intervalIntegrable_presaw_smul (s := s + 1) (c := c) fc (by linarith) u abt
  have ha : (a : ℝ) ≤ a + 1 := by norm_num
  rw [eq_sub_iff_add_eq, ← intervalIntegral.integral_add i0 i1]
  apply intervalIntegral.integral_deriv_smul_eq_sub_of_hasDeriv_right
  · exact contDiff_presaw.continuous.continuousOn
  · simpa only [uIcc_of_le ha] using
      (fc.continuousOn_iteratedDerivWithin le_self_add u).mono abt
  · intro x _
    exact hasDerivAt_presaw.hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo (a : ℝ) (a + 1) := by
      simpa [min_eq_left ha, max_eq_right ha] using hx
    have mt := abt (Ioo_subset_Icc_self hx')
    apply HasDerivAt.hasDerivWithinAt
    apply HasDerivWithinAt.hasDerivAt
    · rw [iteratedDerivWithin_succ, hasDerivWithinAt_derivWithin_iff]
      apply (fc.contDiffWithinAt mt).differentiableWithinAt_iteratedDerivWithin
      · simp only [← Nat.cast_add_one, Nat.cast_lt, Nat.lt_add_one]
      · simp only [mt, insert_eq_of_mem, u]
    · exact Filter.monotone_mem (subset_trans Ioo_subset_Icc_self abt)
        (isOpen_Ioo.mem_nhds hx')
  · exact contDiff_presaw.continuous.intervalIntegrable _ _
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le ha] using
      (fc.continuousOn_iteratedDerivWithin le_rfl u).mono abt
private theorem presaw_iterated_by_parts [CompleteSpace E] (fc : ContDiffOn ℝ (s + 1) f t)
    (u : UniqueDiffOn ℝ t) (abt : Icc (a : ℝ) (a + 1) ⊆ t) :
    ∫ x in a..a + 1, f x = (2⁻¹ : ℝ) • (f a + f (a + 1)) -
      ∑ m ∈ Finset.range s, (-1 : ℝ) ^ m • saw (m + 2) 0 •
        (iteratedDerivWithin (m + 1) f t (a + 1) - iteratedDerivWithin (m + 1) f t a) -
      (-1 : ℝ) ^ s •
        ∫ x in a..a + 1, presaw (s + 1) a x • iteratedDerivWithin (s + 1) f t x := by
  induction s
  · simpa only [zero_add, presaw_one_coe_succ, presaw_coe_same, saw_one_zero, neg_smul,
      sub_neg_eq_add, one_div, iteratedDerivWithin_zero, presaw_zero, smul_add,
      Finset.range_zero, Finset.sum_empty, sub_zero, ← smul_add, Int.reduceNeg, pow_zero,
      one_smul, Int.cast_add, Int.cast_one, add_comm _ (f a)] using
      presaw_smul_iteratedDeriv_by_parts fc u abt (c := a)
  · rename_i s h
    refine (h fc.of_succ).trans ?_
    clear h
    have z : (-1 : ℝ) ^ s ≠ 0 := by simp
    simp only [sub_sub, add_left_cancel_iff, sub_right_inj, Finset.sum_range_succ, add_assoc,
      ← smul_smul, pow_succ, ← smul_add, neg_smul, ← sub_eq_add_neg, one_smul,
      smul_right_inj z]
    refine (presaw_smul_iteratedDeriv_by_parts fc u abt (c := a)).trans ?_
    simp only [(by omega : s + 1 + 1 = s + 2), presaw_coe_same, Nat.reduceAdd,
      presaw_coe_succ, ← smul_sub]
private def trapezoid_sum (f : ℝ → E) (a : ℤ) : ℕ → E
  | 0 => 0
  | n + 1 => trapezoid_sum f a n + (2⁻¹ : ℝ) • (f (a + n) + f (a + n + 1))
@[simp] private theorem trapezoid_sum_zero : trapezoid_sum f a 0 = 0 := rfl
private theorem trapezoid_sum_succ :
    trapezoid_sum f a (n + 1) =
      trapezoid_sum f a n + (2⁻¹ : ℝ) • (f (a + n) + f (a + n + 1)) := rfl
private theorem trapezoid_sum_eq_sum_Icc_sub (f : ℝ → E) (a : ℤ) (n : ℕ) :
    trapezoid_sum f a n =
      ∑ k ∈ Finset.Icc a (a + n), f k - (2⁻¹ : ℝ) • (f a + f (a + n)) := by
  induction n with
  | zero =>
      rw [trapezoid_sum_zero]
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self,
        Finset.sum_singleton]
      module
  | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [trapezoid_sum_succ, ih]
      have hinsert :
          Finset.Icc a (a + ((n : ℤ) + 1)) =
            insert (a + ((n : ℤ) + 1)) (Finset.Icc a (a + n)) := by
        have hle : a ≤ Order.succ (a + (n : ℤ)) := by
          rw [Order.succ_eq_add_one]
          omega
        have h := Finset.insert_Icc_right_eq_Icc_succ hle
        rw [Order.succ_eq_add_one] at h
        simpa only [add_assoc] using h.symm
      rw [hinsert, Finset.sum_insert]
      · push_cast
        simp only [add_assoc]
        module
      · simp
private theorem intervalIntegrable_saw_smul
    (fc : ContDiffOn ℝ s f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (a + n) ⊆ t) :
    IntervalIntegrable (fun x ↦ saw s x • iteratedDerivWithin s f t x) volume a (a + n) := by
  induction n
  · simp
  · rename_i n h
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
    refine (h (subset_trans (Icc_subset_Icc (by rfl) (by simp)) abt)).trans ?_
    have ab1 : Icc ((a + n : ℤ) : ℝ) ((a + n : ℤ) + 1) ⊆ t := by
      refine subset_trans (Icc_subset_Icc ?_ ?_) abt
      all_goals simp [← add_assoc]
    have i := intervalIntegrable_presaw_smul (s := s) (c := a + n) fc (by simp) u ab1
    simp only [Int.cast_add, Int.cast_natCast, intervalIntegrable_iff,
      le_add_iff_nonneg_right, zero_le_one, uIoc_of_le] at i ⊢
    apply i.congr
    simp only [MeasureTheory.ae_restrict_iff' measurableSet_Ioc, Filter.EventuallyEq]
    filter_upwards [MeasureTheory.Measure.ae_ne volume (a + n + 1 : ℝ)]
    intro x ne m
    rw [saw_eqOn (a := a + n)]
    simp only [mem_Ioc, ne_eq, Int.cast_add, Int.cast_natCast, mem_Ico] at m ne ⊢
    exact ⟨m.1.le, Ne.lt_of_le ne m.2⟩
private theorem trapezoid_sum_eq_integral_add [CompleteSpace E]
    (fc : ContDiffOn ℝ (s + 1) f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (a + n) ⊆ t) :
    trapezoid_sum f a n = (∫ x in a..a + n, f x) +
      ∑ m ∈ Finset.range s, (-1 : ℝ) ^ m • saw (m + 2) 0 •
        (iteratedDerivWithin (m + 1) f t (a + n) - iteratedDerivWithin (m + 1) f t a) +
      (-1 : ℝ) ^ s •
        ∫ x in a..a + n, saw (s + 1) x • iteratedDerivWithin (s + 1) f t x := by
  induction n
  · simp only [trapezoid_sum_zero, CharP.cast_eq_zero, add_zero, integral_same, sub_self,
      smul_zero, Finset.sum_const_zero]
  · rename_i n h
    generalize hb : a + n = b
    have hb' : (a + n : ℝ) = b := by simp [← hb]
    have ab0 : Icc (a : ℝ) (a + n) ⊆ t :=
      subset_trans (Icc_subset_Icc (by rfl) (by simp)) abt
    have ab1 : Icc (a + n : ℝ) (a + n + 1) ⊆ t :=
      subset_trans (Icc_subset_Icc (by simp) (by simp [add_assoc])) abt
    simp only [hb', Nat.cast_add, Nat.cast_one, ← add_assoc] at ab0 ab1 h ⊢
    simp only [trapezoid_sum_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + n),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := b + 1),
      h ab0]
    · simp only [presaw_iterated_by_parts (a := b) fc u ab1,
        ← integral_saw_eq_integral_presaw, smul_sub, smul_add, Finset.sum_sub_distrib, hb']
      abel
    · rw [← hb']
      exact intervalIntegrable_saw_smul (by simpa) u (by simpa only [hb'])
    · rw [← Nat.cast_one (R := ℝ)]
      exact intervalIntegrable_saw_smul (by simpa) u (by simpa only [Nat.cast_one])
    · exact (fc.continuousOn.mono (by simpa only [hb'])).intervalIntegrable_of_Icc (by linarith)
    · exact (fc.continuousOn.mono (by simpa only [hb'])).intervalIntegrable_of_Icc (by linarith)
theorem sum_Icc_eq_integral_add [CompleteSpace E]
    (fc : ContDiffOn ℝ (s + 1) f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (a + n) ⊆ t) :
    ∑ k ∈ Finset.Icc a (a + n), f k =
      (∫ x in a..a + n, f x) +
      (2⁻¹ : ℝ) • (f a + f (a + n)) +
      ∑ m ∈ Finset.range s, (-1 : ℝ) ^ m • saw (m + 2) 0 •
        (iteratedDerivWithin (m + 1) f t (a + n) - iteratedDerivWithin (m + 1) f t a) +
      (-1 : ℝ) ^ s •
        ∫ x in a..a + n, saw (s + 1) x • iteratedDerivWithin (s + 1) f t x := by
  have h := trapezoid_sum_eq_integral_add fc u abt
  rw [trapezoid_sum_eq_sum_Icc_sub, sub_eq_iff_eq_add] at h
  rw [h]
  module
private theorem norm_integral_saw_smul_iteratedDerivWithin_le
    {C : ℝ}
    (hderiv : ∀ x ∈ Icc (a : ℝ) (a + n),
      ‖iteratedDerivWithin (s + 1) f t x‖ ≤ C) :
    ‖∫ x in a..a + n, saw (s + 1) x • iteratedDerivWithin (s + 1) f t x‖ ≤
      sawBound (s + 1) * C * n := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := sawBound (s + 1) * C) ?_).trans ?_
  · intro x hx
    have hxIcc : x ∈ Icc (a : ℝ) (a + n) := by
      rw [uIoc_of_le (by simp), mem_Ioc] at hx
      exact ⟨hx.1.le, hx.2⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_saw_le _ _) (hderiv x hxIcc) (norm_nonneg _)
      sawBound_nonneg
  · simp only [add_sub_cancel_left]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
private theorem norm_sum_Icc_int_sub_integral_le [CompleteSpace E]
    (fc : ContDiffOn ℝ (s + 1) f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (a + n) ⊆ t)
    {C₀ : ℝ} (ha : ‖f a‖ ≤ C₀) (hb : ‖f (a + n)‖ ≤ C₀)
    (C : ℕ → ℝ)
    (hderiv : ∀ k, 1 ≤ k → k ≤ s + 1 →
      ∀ x ∈ Icc (a : ℝ) (a + n), ‖iteratedDerivWithin k f t x‖ ≤ C k) :
    ‖(∑ k ∈ Finset.Icc a (a + n), f k) - ∫ x in a..a + n, f x‖ ≤ C₀ +
        (∑ m ∈ Finset.range s, |saw (m + 2) 0| * (2 * C (m + 1))) +
        sawBound (s + 1) * C (s + 1) * n := by
  let endpoint : E := (2⁻¹ : ℝ) • (f a + f (a + n))
  let correction : E := ∑ m ∈ Finset.range s, (-1 : ℝ) ^ m • saw (m + 2) 0 •
    (iteratedDerivWithin (m + 1) f t (a + n) - iteratedDerivWithin (m + 1) f t a)
  let remainder : E := (-1 : ℝ) ^ s • ∫ x in a..a + n,
    saw (s + 1) x • iteratedDerivWithin (s + 1) f t x
  have hformula : (∑ k ∈ Finset.Icc a (a + n), f k) = (∫ x in a..a + n, f x) +
      endpoint + correction + remainder := by
    simpa only [endpoint, correction, remainder] using sum_Icc_eq_integral_add fc u abt
  have hendpoint : ‖endpoint‖ ≤ C₀ := by
    calc
      ‖endpoint‖ ≤ |(2⁻¹ : ℝ)| * (‖f a‖ + ‖f (a + n)‖) := by
        simpa only [endpoint, norm_smul, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left (norm_add_le (f a) (f (a + n))) (abs_nonneg _)
      _ ≤ |(2⁻¹ : ℝ)| * (C₀ + C₀) := by gcongr
      _ = C₀ := by ring_nf
  have hcorrection : ‖correction‖ ≤
      ∑ m ∈ Finset.range s, |saw (m + 2) 0| * (2 * C (m + 1)) := by
    calc
      ‖correction‖ ≤ ∑ m ∈ Finset.range s,
          ‖(-1 : ℝ) ^ m • saw (m + 2) 0 •
            (iteratedDerivWithin (m + 1) f t (a + n) -
              iteratedDerivWithin (m + 1) f t a)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range s, |saw (m + 2) 0| * (2 * C (m + 1)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmS : m < s := Finset.mem_range.mp hm
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc
          |saw (m + 2) 0| * ‖_ - _‖ ≤
              |saw (m + 2) 0| * (C (m + 1) + C (m + 1)) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add
              (hderiv (m + 1) (by omega) (by omega) (a + n) (by simp))
              (hderiv (m + 1) (by omega) (by omega) a (by simp)))
          _ = |saw (m + 2) 0| * (2 * C (m + 1)) := by ring
  have hremainder : ‖remainder‖ ≤ sawBound (s + 1) * C (s + 1) * n := by
    rw [show ‖remainder‖ =
        ‖∫ x in a..a + n, saw (s + 1) x • iteratedDerivWithin (s + 1) f t x‖ by
      dsimp only [remainder]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
    exact norm_integral_saw_smul_iteratedDerivWithin_le
      (fun x hx ↦ hderiv (s + 1) (by omega) le_rfl x hx)
  rw [hformula]
  rw [show ((∫ x in a..a + n, f x) + endpoint + correction + remainder) -
      (∫ x in a..a + n, f x) = endpoint + correction + remainder by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans <|
    add_le_add (add_le_add hendpoint hcorrection) hremainder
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
theorem norm_sum_Icc_nat_sub_integral_le [CompleteSpace E]
    {a b s : ℕ} (hab : a ≤ b)
    (fc : ContDiffOn ℝ (s + 1) f t) (u : UniqueDiffOn ℝ t)
    (abt : Icc (a : ℝ) (b : ℝ) ⊆ t)
    {C₀ : ℝ} (hendpoint : ∀ x ∈ Icc (a : ℝ) (b : ℝ), ‖f x‖ ≤ C₀)
    (C : ℕ → ℝ)
    (hderiv : ∀ k, 1 ≤ k → k ≤ s + 1 →
      ∀ x ∈ Icc (a : ℝ) (b : ℝ), ‖iteratedDerivWithin k f t x‖ ≤ C k) :
    ‖(∑ n ∈ Finset.Icc a b, f n) - ∫ x in (a : ℝ)..b, f x‖ ≤
      C₀ +
        (∑ m ∈ Finset.range s, |saw (m + 2) 0| * (2 * C (m + 1))) +
        sawBound (s + 1) * C (s + 1) * (b - a : ℕ) := by
  have hendNat : a + (b - a) = b := Nat.add_sub_of_le hab
  have hendInt : (a : ℤ) + (b - a : ℕ) = (b : ℤ) := by exact_mod_cast hendNat
  have hendReal : ((a : ℤ) : ℝ) + (b - a : ℕ) = ((b : ℤ) : ℝ) := by
    exact_mod_cast hendNat
  have hendRealNat : (a : ℝ) + (b - a : ℕ) = (b : ℝ) := by
    exact_mod_cast hendNat
  have hraw := norm_sum_Icc_int_sub_integral_le
    (s := s) (a := (a : ℤ)) (n := b - a) (f := f) (t := t)
    fc u (by simpa only [Int.cast_natCast, hendRealNat] using abt)
    (hendpoint a ⟨le_rfl, by exact_mod_cast hab⟩)
    (by simpa only [Int.cast_natCast, hendRealNat] using
      hendpoint b ⟨by exact_mod_cast hab, le_rfl⟩)
    C (fun k hk hks x hx ↦ hderiv k hk hks x (by
      simpa only [Int.cast_natCast, hendRealNat] using hx))
  rw [hendInt, hendReal, sum_Icc_int_eq_sum_Icc_nat] at hraw
  simpa only [Int.cast_natCast] using hraw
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
private theorem norm_iteratedDeriv_fourierChar_le
    {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    ‖iteratedDeriv k (𝐞 · : ℝ → ℂ) x‖ ≤ (2 * Real.pi + 1) ^ n := by
  rw [norm_iteratedDeriv_fourierChar]
  exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
    (pow_le_pow_right₀ (by linarith [Real.pi_pos]) hk)
theorem norm_iteratedDerivWithin_oscillatory_le
    {F : ℝ → ℝ} {s : Set ℝ} {x T N K : ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ n F phaseInterval) (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hmap : Set.MapsTo (N⁻¹ * ·) s phaseInterval)
    (hT : 1 ≤ T) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hderiv : HasPhaseDerivBound F n K) :
    ‖iteratedDerivWithin n (oscillatory F T N) s x‖ ≤
      (n.factorial : ℝ) * (2 * Real.pi + 1) ^ n * (K * T / N) ^ n := by
  let q : ℝ → ℝ := fun y ↦ T * F (N⁻¹ * y)
  have hscale : ContDiffOn ℝ n (N⁻¹ * ·) s := by fun_prop
  have hFscale : ContDiffOn ℝ n (fun y ↦ F (N⁻¹ * y)) s :=
    by
      change ContDiffOn ℝ n (F ∘ fun y ↦ N⁻¹ * y) s
      exact hF.comp hscale hmap
  have hq : ContDiffOn ℝ n q s := by
    dsimp [q]
    exact contDiffOn_const.mul hFscale
  have houter : ContDiffOn ℝ n (𝐞 · : ℝ → ℂ) Set.univ :=
    (contDiff_fourierChar.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffOn
  have hC : ∀ k, k ≤ n →
      ‖iteratedFDerivWithin ℝ k (𝐞 · : ℝ → ℂ) Set.univ (q x)‖ ≤
        (2 * Real.pi + 1) ^ n := by
    intro k hk
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ
        (contDiff_fourierChar.contDiffAt.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) (Set.mem_univ _)]
    exact norm_iteratedDeriv_fourierChar_le hk _
  have hD : ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDerivWithin ℝ k q s x‖ ≤ (K * T / N) ^ k := by
    intro k hk hkn
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have hrescale : iteratedDerivWithin k (fun y ↦ F (N⁻¹ * y)) s x =
        N⁻¹ ^ k * iteratedDerivWithin k F phaseInterval (N⁻¹ * x) := by
      simpa only [add_zero] using iteratedDerivWithin_comp_affine_of_mapsTo
        (f := F) (c := N⁻¹) (d := 0) (n := k)
        (hF.of_le (Nat.cast_le.mpr hkn)) hs
        (uniqueDiffOn_Icc (by norm_num [phaseInterval])) hx
        (by simpa only [add_zero] using hmap)
    have hqderiv : iteratedDerivWithin k q s x =
        T * N⁻¹ ^ k * iteratedDerivWithin k F phaseInterval (N⁻¹ * x) := by
      rw [show q = fun y ↦ T * F (N⁻¹ * y) by rfl,
        iteratedDerivWithin_const_mul_field, hrescale]
      ring
    rw [hqderiv, norm_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_le_one hT), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hN)) _)]
    have hFx : ‖iteratedDerivWithin k F phaseInterval (N⁻¹ * x)‖ ≤ K :=
      hderiv k hk hkn _ (hmap hx)
    calc
      T * N⁻¹ ^ k * ‖iteratedDerivWithin k F phaseInterval (N⁻¹ * x)‖ ≤
          T * N⁻¹ ^ k * K := by gcongr
      _ = (K * T) * N⁻¹ ^ k := by ring
      _ ≤ (K * T) ^ k * N⁻¹ ^ k := by
        gcongr
        simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hK hT) hk
      _ = (K * T / N) ^ k := by simp only [div_eq_mul_inv, mul_pow]
  have hcomp := norm_iteratedFDerivWithin_comp_le
    houter hq (by rfl) uniqueDiffOn_univ hs (Set.mapsTo_univ q s) hx hC hD
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hcomp
  change ‖iteratedDerivWithin n (fun y ↦ (𝐞 (q y) : ℂ)) s x‖ ≤
    (n.factorial : ℝ) * (2 * Real.pi + 1) ^ n * (K * T / N) ^ n at hcomp
  rw [show oscillatory F T N = fun y ↦ (𝐞 (T * F (y / N)) : ℂ) from rfl]
  simpa only [q, div_eq_mul_inv, mul_comm N⁻¹] using hcomp
theorem contDiffOn_oscillatory
    {F : ℝ → ℝ} {s : Set ℝ} {T N : ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ n F phaseInterval)
    (hmap : Set.MapsTo (N⁻¹ * ·) s phaseInterval) :
    ContDiffOn ℝ n (oscillatory F T N) s := by
  have hscale : ContDiffOn ℝ n (N⁻¹ * ·) s := by fun_prop
  have hFscale : ContDiffOn ℝ n (fun x ↦ F (N⁻¹ * x)) s := by
    change ContDiffOn ℝ n (F ∘ fun x ↦ N⁻¹ * x) s
    exact hF.comp hscale hmap
  have hinner : ContDiffOn ℝ n (fun x ↦ T * F (N⁻¹ * x)) s :=
    contDiffOn_const.mul hFscale
  have heq : oscillatory F T N =
      (𝐞 · : ℝ → ℂ) ∘ fun x ↦ T * F (N⁻¹ * x) := by
    funext x
    simp only [oscillatory, Function.comp_apply, div_eq_mul_inv]
    rw [mul_comm x N⁻¹]
  rw [heq]
  exact (contDiff_fourierChar.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).comp_contDiffOn hinner
theorem norm_integral_oscillatory_le
    {F : ℝ → ℝ} {A B T c K : ℝ}
    (hAB : A ≤ B) (hsub : Set.Icc A B ⊆ phaseInterval)
    (hF : ContDiffOn ℝ 2 F phaseInterval) (hT : 0 < T) (hc : 0 < c)
    (hfirst : ∀ x ∈ Set.Icc A B,
      c ≤ iteratedDerivWithin 1 F phaseInterval x)
    (hsecond : ∀ x ∈ Set.Icc A B,
      ‖iteratedDerivWithin 2 F phaseInterval x‖ ≤ K) :
    ‖∫ x in A..B, (𝐞 (T * F x) : ℂ)‖ ≤ (2 / c + K / c ^ 2) / T := by
  let d : ℝ → ℝ := iteratedDerivWithin 1 F phaseInterval
  let dd : ℝ → ℝ := iteratedDerivWithin 2 F phaseInterval
  let τ : ℂ := (2 * Real.pi : ℂ) * Complex.I
  let v : ℝ → ℂ := fun x ↦ 𝐞 (T * F x)
  let vp : ℝ → ℂ := fun x ↦ τ * T * d x * v x
  let z : ℝ → ℂ := fun x ↦ τ * T * d x
  let u : ℝ → ℂ := z⁻¹
  let up : ℝ → ℂ := fun x ↦ -(τ * T * dd x) / (z x) ^ 2
  have hunique : UniqueDiffOn ℝ phaseInterval := uniqueDiffOn_Icc (by
    norm_num [phaseInterval])
  have hτnorm : ‖τ‖ = 2 * Real.pi := by
    dsimp [τ]
    simp [Complex.norm_real, Real.norm_eq_abs, Real.pi_pos.le]
  have hτone : 1 ≤ ‖τ‖ := by rw [hτnorm]; linarith [Real.pi_gt_three]
  have hderivF (x : ℝ) (hx : x ∈ Set.Icc A B) :
      HasDerivWithinAt F (d x) (Set.Icc A B) x := by
    dsimp [d]
    rw [iteratedDerivWithin_one]
    exact ((hF.differentiableOn (by norm_num) x (hsub hx)).hasDerivWithinAt).mono hsub
  have hderivD (x : ℝ) (hx : x ∈ Set.Icc A B) :
      HasDerivWithinAt d (dd x) (Set.Icc A B) x := by
    simpa only [d, dd, show (2 : ℕ) = 1 + 1 by omega,
      iteratedDerivWithin_succ] using
        ((hF.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hunique
          x (hsub hx)).hasDerivWithinAt).mono hsub
  have hv (x : ℝ) (hx : x ∈ Set.Icc A B) :
      HasDerivWithinAt v (vp x) (Set.Icc A B) x := by
    have hinner := (hderivF x hx).const_mul T
    have h := (Real.hasDerivAt_fourierChar (T * F x)).hasDerivWithinAt.scomp
      x hinner (Set.mapsTo_univ _ _)
    dsimp only [v]
    change HasDerivWithinAt ((𝐞 · : ℝ → ℂ) ∘ fun y ↦ T * F y)
      (vp x) (Set.Icc A B) x
    rw [show vp x = (T * d x : ℝ) •
        ((2 * Real.pi : ℂ) * Complex.I * 𝐞 (T * F x)) by
      dsimp [vp, τ]
      simp only [Complex.ofReal_mul]
      ring]
    exact h
  have hz (x : ℝ) (hx : x ∈ Set.Icc A B) :
      HasDerivWithinAt z (τ * T * dd x) (Set.Icc A B) x := by
    have h := (hderivD x hx).ofReal_comp.const_mul (τ * T)
    dsimp [z]
    simpa only [mul_assoc] using h
  have hz_ne (x : ℝ) (hx : x ∈ Set.Icc A B) : z x ≠ 0 := by
    have hdpos : 0 < d x := hc.trans_le (hfirst x hx)
    dsimp [z]
    exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mp
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hτone)))
        (Complex.ofReal_ne_zero.mpr hT.ne'))
      (Complex.ofReal_ne_zero.mpr hdpos.ne')
  have hu (x : ℝ) (hx : x ∈ Set.Icc A B) :
      HasDerivWithinAt u (up x) (Set.Icc A B) x := by
    have h := (hz x hx).inv (hz_ne x hx)
    simpa only [u, up, Pi.inv_apply, div_eq_mul_inv] using h
  have hvCont : ContinuousOn v (Set.Icc A B) :=
    fun x hx ↦ (hv x hx).continuousWithinAt
  have huCont : ContinuousOn u (Set.Icc A B) :=
    fun x hx ↦ (hu x hx).continuousWithinAt
  have hvpCont : ContinuousOn vp (Set.Icc A B) := by
    have hdCont : ContinuousOn d (Set.Icc A B) := by
      dsimp [d]
      exact (hF.continuousOn_iteratedDerivWithin (by norm_num) hunique).mono hsub
    dsimp [vp]
    fun_prop
  have hupCont : ContinuousOn up (Set.Icc A B) := by
    have hdCont : ContinuousOn d (Set.Icc A B) := by
      dsimp [d]
      exact (hF.continuousOn_iteratedDerivWithin (by norm_num) hunique).mono hsub
    have hddCont : ContinuousOn dd (Set.Icc A B) := by
      dsimp [dd]
      exact (hF.continuousOn_iteratedDerivWithin (by norm_num) hunique).mono hsub
    have hdC : ContinuousOn (fun x ↦ (d x : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hdCont
    have hddC : ContinuousOn (fun x ↦ (dd x : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hddCont
    dsimp [up, z]
    exact ((continuousOn_const.mul continuousOn_const).mul hddC).neg.div
      (((continuousOn_const.mul continuousOn_const).mul hdC).pow 2)
      (fun x hx ↦ pow_ne_zero _ (hz_ne x hx))
  have hu' : ∀ x ∈ Set.uIcc A B, HasDerivWithinAt u (up x) (Set.uIcc A B) x := by
    simpa [Set.uIcc_of_le hAB] using hu
  have hv' : ∀ x ∈ Set.uIcc A B, HasDerivWithinAt v (vp x) (Set.uIcc A B) x := by
    simpa [Set.uIcc_of_le hAB] using hv
  have hupInt : IntervalIntegrable up MeasureTheory.volume A B := by
    have hc : ContinuousOn up (Set.uIcc A B) := by
      simpa [Set.uIcc_of_le hAB] using hupCont
    exact hc.intervalIntegrable
  have hvpInt : IntervalIntegrable vp MeasureTheory.volume A B := by
    have hc : ContinuousOn vp (Set.uIcc A B) := by
      simpa [Set.uIcc_of_le hAB] using hvpCont
    exact hc.intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu' hv' hupInt hvpInt
  have huv (x : ℝ) (hx : x ∈ Set.Icc A B) : u x * vp x = v x := by
    change (z x)⁻¹ * (z x * v x) = v x
    rw [← mul_assoc, inv_mul_cancel₀ (hz_ne x hx), one_mul]
  have hIntegral : (∫ x in A..B, v x) =
      u B * v B - u A * v A - ∫ x in A..B, up x * v x := by
    rw [← hparts]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (huv x (by simpa [Set.uIcc_of_le hAB] using hx)).symm
  have huBound (x : ℝ) (hx : x ∈ Set.Icc A B) : ‖u x‖ ≤ 1 / (T * c) := by
    rw [show ‖u x‖ = (‖τ‖ * T * |d x|)⁻¹ by
      dsimp [u, z]
      rw [norm_inv, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]]
    have hd : c ≤ |d x| := (hfirst x hx).trans (le_abs_self _)
    rw [one_div]
    apply (inv_le_inv₀
      (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one hτone) hT)
        (lt_of_lt_of_le hc hd)) (mul_pos hT hc)).2
    calc
      T * c ≤ ‖τ‖ * T * c := by
        calc
          T * c = 1 * (T * c) := by ring
          _ ≤ ‖τ‖ * (T * c) := mul_le_mul_of_nonneg_right hτone (by positivity)
          _ = ‖τ‖ * T * c := by ring
      _ ≤ ‖τ‖ * T * |d x| := by gcongr
  have hupBound (x : ℝ) (hx : x ∈ Set.Icc A B) :
      ‖up x‖ ≤ K / (T * c ^ 2) := by
    have hdpos : 0 < d x := hc.trans_le (hfirst x hx)
    have hzNorm : ‖z x‖ = ‖τ‖ * T * |d x| := by
      dsimp [z]
      rw [norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have hnumNorm : ‖-(τ * T * dd x)‖ = ‖τ‖ * T * |dd x| := by
      rw [norm_neg, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    rw [show ‖up x‖ = ‖-(τ * T * dd x)‖ / ‖z x‖ ^ 2 by
      simp only [up, norm_div, norm_pow], hnumNorm, hzNorm]
    rw [show ‖τ‖ * T * |dd x| / (‖τ‖ * T * |d x|) ^ 2 =
        |dd x| / (‖τ‖ * T * |d x| ^ 2) by
      field_simp [hT.ne', (lt_of_lt_of_le zero_lt_one hτone).ne', hdpos.ne']]
    have hden : T * c ^ 2 ≤ ‖τ‖ * T * |d x| ^ 2 := by
      have hd : c ≤ |d x| := (hfirst x hx).trans (le_abs_self _)
      calc
        T * c ^ 2 ≤ T * |d x| ^ 2 := by gcongr
        _ ≤ ‖τ‖ * T * |d x| ^ 2 := by
          have : 0 ≤ T * |d x| ^ 2 := by positivity
          calc
            T * |d x| ^ 2 = 1 * (T * |d x| ^ 2) := by ring
            _ ≤ ‖τ‖ * (T * |d x| ^ 2) := mul_le_mul_of_nonneg_right hτone this
            _ = ‖τ‖ * T * |d x| ^ 2 := by ring
    have hK0 : 0 ≤ K := (norm_nonneg (dd x)).trans (hsecond x hx)
    calc
      |dd x| / (‖τ‖ * T * |d x| ^ 2) ≤
          K / (‖τ‖ * T * |d x| ^ 2) :=
        div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hsecond x hx) (by positivity)
      _ ≤ K / (T * c ^ 2) :=
        div_le_div_of_nonneg_left hK0 (by positivity) hden
  rw [hIntegral]
  calc
    ‖u B * v B - u A * v A - ∫ x in A..B, up x * v x‖ ≤
        ‖u B‖ + ‖u A‖ + ‖∫ x in A..B, up x * v x‖ := by
      calc
        _ ≤ ‖u B * v B - u A * v A‖ + ‖∫ x in A..B, up x * v x‖ :=
          norm_sub_le _ _
        _ ≤ (‖u B * v B‖ + ‖u A * v A‖) + ‖∫ x in A..B, up x * v x‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by simp [v, Circle.norm_coe]
    _ ≤ 2 / (T * c) + (B - A) * (K / (T * c ^ 2)) := by
      have hA : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
      have hB : B ∈ Set.Icc A B := ⟨hAB, le_rfl⟩
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := A) (b := B) (C := K / (T * c ^ 2)) (fun x hx ↦ by
          have hx' : x ∈ Set.Icc A B := by
            rw [Set.uIoc_of_le hAB] at hx
            exact ⟨hx.1.le, hx.2⟩
          calc
            ‖up x * v x‖ = ‖up x‖ := by simp [v, Circle.norm_coe]
            _ ≤ K / (T * c ^ 2) := hupBound x hx')
      rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hint
      calc
        ‖u B‖ + ‖u A‖ + ‖∫ x in A..B, up x * v x‖ ≤
            1 / (T * c) + 1 / (T * c) +
              K / (T * c ^ 2) * (B - A) := by
          exact add_le_add (add_le_add (huBound B hB) (huBound A hA)) hint
        _ = 2 / (T * c) + (B - A) * (K / (T * c ^ 2)) := by ring
    _ ≤ (2 / c + K / c ^ 2) / T := by
      have hlen : B - A ≤ 1 := by
        have hA := (hsub ⟨le_rfl, hAB⟩).1
        have hB := (hsub ⟨hAB, le_rfl⟩).2
        linarith
      have hK0 : 0 ≤ K := (norm_nonneg (dd A)).trans (hsecond A ⟨le_rfl, hAB⟩)
      field_simp
      nlinarith
private def oscillatoryErrorConstant (s : ℕ) : ℝ :=
  1 +
    (∑ m ∈ Finset.range s, |EulerMaclaurin.saw (m + 2) 0| *
      (2 * (((m + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (m + 1)))) +
    EulerMaclaurin.sawBound (s + 1) *
      (((s + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (s + 1))
private theorem one_le_oscillatoryErrorConstant (s : ℕ) :
    1 ≤ oscillatoryErrorConstant s := by
  have hsum : 0 ≤ ∑ m ∈ Finset.range s, |EulerMaclaurin.saw (m + 2) 0| *
      (2 * (((m + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (m + 1))) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrem : 0 ≤ EulerMaclaurin.sawBound (s + 1) *
      (((s + 1).factorial : ℝ) * (2 * Real.pi + 1) ^ (s + 1)) :=
    mul_nonneg EulerMaclaurin.sawBound_nonneg (by positivity)
  dsimp only [oscillatoryErrorConstant]
  linarith
private theorem norm_oscillatory_sum_sub_integral_le
    (s : ℕ) {F : ℝ → ℝ} {T N K : ℝ} {a b : ℕ}
    (hab : a < b) (hN : 1 ≤ N) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hF : ContDiffOn ℝ ∞ F phaseInterval)
    (hderiv : HasPhaseDerivBound F (s + 1) K)
    (ha : N ≤ a) (hb : (b : ℝ) ≤ 2 * N)
    (hscale : HasSmallEulerMaclaurinRemainder s T N K) :
    ‖exponentialSumAt F T N a b -
      ∫ x in (a : ℝ)..b, oscillatory F T N x‖ ≤
        oscillatoryErrorConstant s := by
  obtain ⟨hratio, hremainder⟩ := hscale
  rw [exponentialSumAt]
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hrnonneg : 0 ≤ K * T / N := by positivity
  let interval : Set ℝ := Set.Icc (a : ℝ) (b : ℝ)
  have hmap : Set.MapsTo (N⁻¹ * ·) interval phaseInterval := by
    intro x hx
    simp only [interval, phaseInterval, Set.mem_Icc] at hx ⊢
    constructor
    · rw [inv_mul_eq_div, le_div_iff₀ hNpos]
      simpa using ha.trans hx.1
    · rw [inv_mul_eq_div, div_le_iff₀ hNpos]
      exact hx.2.trans hb
  have hunique : UniqueDiffOn ℝ interval := uniqueDiffOn_Icc (by exact_mod_cast hab)
  let A : ℕ → ℝ := fun k ↦ (k.factorial : ℝ) * (2 * Real.pi + 1) ^ k
  have hosc (k : ℕ) (hk : 1 ≤ k) (hkS : k ≤ s + 1)
      (x : ℝ) (hx : x ∈ interval) :
      ‖iteratedDerivWithin k (oscillatory F T N) interval x‖ ≤
        A k * (K * T / N) ^ k := by
    simpa only [A] using norm_iteratedDerivWithin_oscillatory_le
      (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
      hunique hx hmap hT hN hK
      (fun q hq hqk u hu ↦ hderiv q hq (hqk.trans hkS) u hu)
  have hraw := EulerMaclaurin.norm_sum_Icc_nat_sub_integral_le
    (f := oscillatory F T N) (t := interval)
    hab.le
    (contDiffOn_oscillatory
      (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (s + 1))) hmap)
    hunique Set.Subset.rfl
    (C₀ := 1) (fun _ _ ↦ by simp)
    (fun k ↦ A k * (K * T / N) ^ k) hosc
  let Ccorr : ℝ := ∑ m ∈ Finset.range s,
    |EulerMaclaurin.saw (m + 2) 0| * (2 * A (m + 1))
  let Crem : ℝ := EulerMaclaurin.sawBound (s + 1) * A (s + 1)
  have hCrem : 0 ≤ Crem := by
    dsimp [Crem, A]
    exact mul_nonneg EulerMaclaurin.sawBound_nonneg (by positivity)
  change _ ≤ 1 + Ccorr + Crem
  calc
    _ ≤ 1 +
        (∑ m ∈ Finset.range s, |EulerMaclaurin.saw (m + 2) 0| *
          (2 * (A (m + 1) * (K * T / N) ^ (m + 1)))) +
        EulerMaclaurin.sawBound (s + 1) *
          (A (s + 1) * (K * T / N) ^ (s + 1)) * (b - a : ℕ) := hraw
    _ ≤ 1 + Ccorr + Crem := by
      have hcorr :
          (∑ m ∈ Finset.range s, |EulerMaclaurin.saw (m + 2) 0| *
            (2 * (A (m + 1) * (K * T / N) ^ (m + 1)))) ≤ Ccorr := by
        dsimp [Ccorr]
        apply Finset.sum_le_sum
        intro m hm
        have hA0 : 0 ≤ A (m + 1) := by dsimp [A]; positivity
        have hp : (K * T / N) ^ (m + 1) ≤ 1 :=
          pow_le_one₀ hrnonneg hratio
        gcongr
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hA0
      have hlen : (b - a : ℝ) ≤ N := by
        linarith
      have hprod : (b - a : ℝ) * (K * T / N) ^ (s + 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hlen (pow_nonneg hrnonneg _)).trans hremainder
      have hrem :
          EulerMaclaurin.sawBound (s + 1) *
              (A (s + 1) * (K * T / N) ^ (s + 1)) * (b - a : ℕ) ≤ Crem := by
        calc
          EulerMaclaurin.sawBound (s + 1) *
              (A (s + 1) * (K * T / N) ^ (s + 1)) * (b - a : ℕ) =
              Crem * ((b - a : ℝ) * (K * T / N) ^ (s + 1)) := by
            dsimp [Crem]
            rw [Nat.cast_sub hab.le]
            ring
          _ ≤ Crem := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hCrem
      linarith
theorem exists_norm_oscillatory_sum_sub_integral_le (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {F : ℝ → ℝ} {T N K : ℝ} {a b : ℕ},
        a < b → 1 ≤ N → 1 ≤ T → 1 ≤ K →
        ContDiffOn ℝ ∞ F phaseInterval →
        HasPhaseDerivBound F (s + 1) K →
        N ≤ a → (b : ℝ) ≤ 2 * N →
        HasSmallEulerMaclaurinRemainder s T N K →
        ‖exponentialSumAt F T N a b -
          ∫ x in (a : ℝ)..b, oscillatory F T N x‖ ≤ C := by
  refine ⟨oscillatoryErrorConstant s, one_le_oscillatoryErrorConstant s, ?_⟩
  intro F T N K a b hab hN hT hK hF hderiv ha hb hscale
  exact norm_oscillatory_sum_sub_integral_le s hab hN hT hK hF hderiv
    ha hb hscale
private def oscillatorySumConstant (s : ℕ) (K c : ℝ) : ℝ :=
  oscillatoryErrorConstant s + (2 / c + K / c ^ 2)
private theorem one_le_oscillatorySumConstant
    (s : ℕ) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    1 ≤ oscillatorySumConstant s K c := by
  dsimp only [oscillatorySumConstant]
  have hE := one_le_oscillatoryErrorConstant s
  have hD : 0 ≤ 2 / c + K / c ^ 2 := by positivity
  linarith
private theorem norm_oscillatory_sum_le
    (s : ℕ) {F : ℝ → ℝ} {T N K c : ℝ} {a b : ℕ}
    (hs : 1 ≤ s) (hab : a ≤ b) (hN : 1 ≤ N) (hT : 1 ≤ T) (hK : 1 ≤ K) (hc : 0 < c)
    (hF : ContDiffOn ℝ ∞ F phaseInterval)
    (hfirst : HasPhaseFirstDerivLowerBound F c)
    (hderiv : HasPhaseDerivBound F (s + 1) K)
    (ha : N ≤ a) (hb : (b : ℝ) ≤ 2 * N)
    (hscale : HasSmallEulerMaclaurinRemainder s T N K) :
    ‖exponentialSumAt F T N a b‖ ≤
      oscillatorySumConstant s K c * (1 + N / T) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  by_cases heq : a = b
  · subst b
    rw [exponentialSumAt_self, norm_oscillatory]
    have hconst : 1 ≤ oscillatorySumConstant s K c := by
      dsimp only [oscillatorySumConstant]
      have hE := one_le_oscillatoryErrorConstant s
      have hD : 0 ≤ 2 / c + K / c ^ 2 := by positivity
      linarith
    have hNT : 0 ≤ N / T := div_nonneg hNpos.le hTpos.le
    nlinarith
  have hablt : a < b := hab.lt_of_ne heq
  have herr := norm_oscillatory_sum_sub_integral_le s hablt hN hT hK hF hderiv
    ha hb hscale
  have hAB : (a : ℝ) / N ≤ (b : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hNpos.le
  have hsub : Set.Icc ((a : ℝ) / N) ((b : ℝ) / N) ⊆ phaseInterval := by
    intro x hx
    constructor
    · exact ((le_div_iff₀ hNpos).2 (by simpa using ha)).trans hx.1
    · exact hx.2.trans ((div_le_iff₀ hNpos).2 (by simpa using hb))
  have hy := norm_integral_oscillatory_le hAB hsub
    (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hTpos hc
    (fun x hx ↦ hfirst x (hsub hx))
    (fun x hx ↦ hderiv 2 (by norm_num) (by omega) x (hsub hx))
  have hcomp := intervalIntegral.integral_comp_div
    (fun y : ℝ ↦ (𝐞 (T * F y) : ℂ)) (a := (a : ℝ)) (b := (b : ℝ)) hNpos.ne'
  have hint :
      ‖∫ x in (a : ℝ)..b, oscillatory F T N x‖ ≤
        (2 / c + K / c ^ 2) * (N / T) := by
    rw [show (fun x ↦ oscillatory F T N x) =
      fun x ↦ (𝐞 (T * F (x / N)) : ℂ) from rfl,
      hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    calc
      N * ‖∫ x in (a : ℝ) / N..(b : ℝ) / N, (𝐞 (T * F x) : ℂ)‖ ≤
          N * ((2 / c + K / c ^ 2) / T) := by gcongr
      _ = (2 / c + K / c ^ 2) * (N / T) := by ring
  calc
    ‖exponentialSumAt F T N a b‖ ≤
        ‖exponentialSumAt F T N a b -
          ∫ x in (a : ℝ)..b, oscillatory F T N x‖ +
        ‖∫ x in (a : ℝ)..b, oscillatory F T N x‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ oscillatoryErrorConstant s + (2 / c + K / c ^ 2) * (N / T) := by
      gcongr
    _ ≤ oscillatorySumConstant s K c * (1 + N / T) := by
      have hE := one_le_oscillatoryErrorConstant s
      have hD : 0 ≤ 2 / c + K / c ^ 2 := by positivity
      have hNT : 0 ≤ N / T := by positivity
      dsimp only [oscillatorySumConstant]
      nlinarith
theorem exists_norm_oscillatory_sum_le
    (s : ℕ) (hs : 1 ≤ s) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {F : ℝ → ℝ} {T N : ℝ} {a b : ℕ},
        a ≤ b → 1 ≤ N → 1 ≤ T →
        ContDiffOn ℝ ∞ F phaseInterval →
        HasPhaseFirstDerivLowerBound F c →
        HasPhaseDerivBound F (s + 1) K →
        N ≤ a → (b : ℝ) ≤ 2 * N →
        HasSmallEulerMaclaurinRemainder s T N K →
        ‖exponentialSumAt F T N a b‖ ≤
          C * (1 + N / T) := by
  refine ⟨oscillatorySumConstant s K c,
    one_le_oscillatorySumConstant s hK hc, ?_⟩
  intro F T N a b hab hN hT hF hfirst hderiv ha hb hscale
  exact norm_oscillatory_sum_le s hs hab hN hT hK hc hF hfirst hderiv
    ha hb hscale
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
private theorem OscillatoryScaleParameters.hasSmallEulerMaclaurinRemainder
    {δ K T N : ℝ} (params : OscillatoryScaleParameters δ)
    (hT : 1 ≤ T) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hKpower : K ≤ T ^ params.exponent) (hNlower : T ^ (δ + 1) ≤ N) :
    HasSmallEulerMaclaurinRemainder params.order T N K := by
  rcases params with ⟨s, q, hs, hq, hqδ, hqmul, hsδ⟩
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hKpow : K ^ (s + 1) ≤ T ^ (δ / 2) := by
    calc
      K ^ (s + 1) ≤ (T ^ q) ^ (s + 1) :=
        pow_le_pow_left₀ (zero_le_one.trans hK) hKpower _
      _ = T ^ (q * (s + 1 : ℕ)) :=
        (Real.rpow_mul_natCast hTpos.le q (s + 1)).symm
      _ = T ^ (δ / 2) := by rw [hqmul]
  constructor
  · apply (div_le_one hNpos).2
    calc
      K * T ≤ T ^ q * T := mul_le_mul_of_nonneg_right hKpower hTpos.le
      _ = T ^ (q + 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hTpos q 1).symm
      _ ≤ T ^ (δ + 1) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ ≤ N := hNlower
  · have hNpow : T ^ ((δ + 1) * s) ≤ N ^ s := by
      calc
        T ^ ((δ + 1) * s) = (T ^ (δ + 1)) ^ s :=
          Real.rpow_mul_natCast hTpos.le (δ + 1) s
        _ ≤ N ^ s := pow_le_pow_left₀ (Real.rpow_nonneg hTpos.le _) hNlower _
    have hexponent : δ / 2 + (s + 1 : ℕ) ≤ (δ + 1) * s := by
      push_cast
      linarith
    have hnum : K ^ (s + 1) * T ^ (s + 1) ≤ N ^ s := by
      calc
        K ^ (s + 1) * T ^ (s + 1) ≤ T ^ (δ / 2) * T ^ (s + 1 : ℕ) := by gcongr
        _ = T ^ (δ / 2 + (s + 1 : ℕ)) := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_add hTpos (δ / 2) (s + 1 : ℕ)).symm
        _ ≤ T ^ ((δ + 1) * s) := Real.rpow_le_rpow_of_exponent_le hT hexponent
        _ ≤ N ^ s := hNpow
    rw [show N * (K * T / N) ^ (s + 1) =
        (K ^ (s + 1) * T ^ (s + 1)) / N ^ s by
      rw [div_pow, mul_pow, pow_succ]
      field_simp [hNpos.ne', pow_ne_zero _ hNpos.ne']
      ring]
    exact (div_le_one (pow_pos hNpos _)).2 hnum
private theorem exponentSumGrowthExponent_le_sub_one
    {α : ℝ≥0} (hα : 1 < α) :
    exponentSumGrowthExponent α ≤ (α : ℝ) - 1 := by
  rw [exponentSumGrowthExponent_le_iff_nonAsymptotic]
  intro ε hε σ hσ
  have hαR : (1 : ℝ) < α := by exact_mod_cast hα
  let c : ℝ := (2 : ℝ) ^ (-σ) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let η : ℝ := min (((α : ℝ) - 1) / 4) (min (ε / 4) (min c 1))
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by linarith) (lt_min (by linarith) (lt_min hc zero_lt_one))
  have hηα : η ≤ ((α : ℝ) - 1) / 4 := min_le_left _ _
  have hηε : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ min c 1 := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := (α : ℝ) - η - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let params := oscillatoryScaleParameters hδ
  obtain ⟨K, hK, hphaseBounds⟩ :=
    approximate_model_phase_deriv_bounds hσ params.order
  obtain ⟨M, hMone, hsumBound⟩ :=
    exists_norm_oscillatory_sum_le params.order params.one_le_order hK hc
  have hM : 0 ≤ M := zero_le_one.trans hMone
  let C : ℝ := max 1 (max (2 * M) (K ^ params.exponent⁻¹))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨η, hη, params.order, params.one_le_order, C, hC, ?_⟩
  intro T N F a b hTC hNlower hNupper hF ⟨ha, hb⟩
  have hTone : 1 ≤ T := hC.trans hTC
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hNone : 1 ≤ N := by
    calc
      1 ≤ T ^ ((α : ℝ) - η) := Real.one_le_rpow hTone (by linarith)
      _ ≤ N := hNlower
  have hKbase : K ^ params.exponent⁻¹ ≤ T := by
    calc
      K ^ params.exponent⁻¹ ≤ max (2 * M) (K ^ params.exponent⁻¹) := le_max_right _ _
      _ ≤ C := le_max_right _ _
      _ ≤ T := hTC
  have hKpower : K ≤ T ^ params.exponent := by
    calc
      K = (K ^ params.exponent⁻¹) ^ params.exponent := by
        rw [← Real.rpow_mul (zero_le_one.trans hK),
          inv_mul_cancel₀ params.exponent_pos.ne', Real.rpow_one]
      _ ≤ T ^ params.exponent :=
        Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hK) _)
          hKbase params.exponent_pos.le
  have hNscale : T ^ (δ + 1) ≤ N := by
    simpa only [δ, sub_add_cancel] using hNlower
  have hscale := params.hasSmallEulerMaclaurinRemainder
    hTone hNone hK hKpower hNscale
  obtain ⟨hfirst, hderiv⟩ := hphaseBounds hηc hF
  have htargetNonneg : 0 ≤ (α : ℝ) - 1 + ε := by linarith
  have hNTdiv : N / T ≤ T ^ ((α : ℝ) - 1 + ε) := by
    calc
      N / T ≤ T ^ ((α : ℝ) + η) / T :=
        div_le_div_of_nonneg_right hNupper hTpos.le
      _ = T ^ ((α : ℝ) + η - 1) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_sub hTpos ((α : ℝ) + η) 1).symm
      _ ≤ T ^ ((α : ℝ) - 1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hTone (by linarith)
  have hone : 1 ≤ T ^ ((α : ℝ) - 1 + ε) := Real.one_le_rpow hTone htargetNonneg
  have hCM : 2 * M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  by_cases hab : a ≤ b
  · have hsum := hsumBound hab hNone hTone hF.1 hfirst hderiv ha hb hscale
    change ‖exponentialSumAt F T N a b‖ ≤ C * T ^ ((α : ℝ) - 1 + ε)
    calc
      ‖exponentialSumAt F T N a b‖ ≤ M * (1 + N / T) := by
        exact hsum
      _ ≤ M * (2 * T ^ ((α : ℝ) - 1 + ε)) := by
        gcongr
        linarith
      _ = (2 * M) * T ^ ((α : ℝ) - 1 + ε) := by ring
      _ ≤ C * T ^ ((α : ℝ) - 1 + ε) := by gcongr
  · rw [exponentialSumAt_of_lt (lt_of_not_ge hab), norm_zero]
    exact mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hTpos.le _)
theorem exists_norm_logPhase_sum_sub_mainTerm_le (s : ℕ) :
    ∃ K C : ℝ, 1 ≤ K ∧ 1 ≤ C ∧
      ∀ {N T : ℝ} {a b : ℕ},
        a < b → 1 ≤ N → 1 ≤ T →
        (a : ℝ) = N → (b : ℝ) = 2 * N →
        HasSmallEulerMaclaurinRemainder s T N K →
        ‖exponentialSumAt Real.log T N a b - logPhaseMainTerm N T‖ ≤ C := by
  obtain ⟨K, hK, hphaseBounds⟩ := approximate_model_phase_deriv_bounds zero_lt_one s
  obtain ⟨_, hderiv⟩ := hphaseBounds (δ := 0) (F := Real.log) (by norm_num)
    (isApproximateModelPhaseFunction_log s)
  obtain ⟨C, hC, herror⟩ := exists_norm_oscillatory_sum_sub_integral_le s
  refine ⟨K, C, hK, hC, ?_⟩
  intro N T a b hab hN hT ha hb hscale
  have herr := herror hab hN hT hK
    (isModelPhaseFunction_log.1 0) hderiv (by exact_mod_cast ha.ge)
    (by exact_mod_cast hb.le) hscale
  have hint : (∫ x in (a : ℝ)..b, oscillatory Real.log T N x) =
      logPhaseMainTerm N T := by
    rw [show (fun x ↦ oscillatory Real.log T N x) =
      fun x ↦ (𝐞 (T * Real.log (x / N)) : ℂ) from rfl, ha, hb]
    exact logPhase_integral_eq_mainTerm (zero_lt_one.trans_le hN)
  simp only [logPhase] at herr
  rw [hint] at herr
  exact herr
theorem IsFullIntervalExponentSumBound.sub_one_le
    {α : ℝ≥0} {β : ℝ} (hbound : IsFullIntervalExponentSumBound α β) (hα : 1 < α) :
    (α : ℝ) - 1 ≤ β := by
  have hαR : (1 : ℝ) < α := by exact_mod_cast hα
  let δ : ℝ := (α : ℝ) - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let params := oscillatoryScaleParameters hδ
  let N : VariableObject ℝ := fun i ↦ (i : ℝ) + 1
  let T : VariableObject ℝ := fun i ↦ N i ^ ((α : ℝ)⁻¹)
  let a : VariableObject ℕ := fun i ↦ i + 1
  let b : VariableObject ℕ := fun i ↦ 2 * (i + 1)
  have hN : ∀ i, 1 ≤ N i := by
    intro i
    dsimp [N]
    exact le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hT : ∀ i, 1 ≤ T i := by
    intro i
    dsimp [T]
    exact Real.one_le_rpow (hN i) (inv_nonneg.mpr (zero_le_one.trans hαR.le))
  have hNtop : Tendsto N atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hTtop : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr (zero_lt_one.trans hαR))).comp hNtop
  have hTunbounded : T.IsUnbounded :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      fun i ↦ zero_le_one.trans (hT i)).2 hTtop
  have hNTexact (i : ℕ) : N i = T i ^ (α : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_mul (le_trans zero_le_one (hN i)),
      inv_mul_cancel₀ (zero_lt_one.trans hαR).ne',
      Real.rpow_one]
  have hNT : IsPowerAsymptotic N T (α : ℝ) := by
    refine ⟨VariableObject.fixed (α : ℝ), IsEqUpToInfinitesimal.refl _, ?_⟩
    exact Filter.Eventually.of_forall hNTexact
  obtain ⟨K, E, hK, hEone, hlogEstimate⟩ :=
    exists_norm_logPhase_sum_sub_mainTerm_le params.order
  have hKpower : ∀ᶠ i in atTop, K ≤ T i ^ params.exponent :=
    tendsto_atTop.1 ((tendsto_rpow_atTop params.exponent_pos).comp hTtop) K
  let d : ℝ := 1 / (1 + 2 * Real.pi)
  have hd : 0 < d := by dsimp [d]; positivity
  have hE : 0 ≤ E := zero_le_one.trans hEone
  have herrorSmall : ∀ᶠ i in atTop, 2 * E / d ≤ T i ^ ((α : ℝ) - 1) :=
    tendsto_atTop.1 ((tendsto_rpow_atTop (by linarith : 0 < (α : ℝ) - 1)).comp hTtop)
      (2 * E / d)
  have hlower : ∀ᶠ i in atTop,
      (d / 2) * T i ^ ((α : ℝ) - 1) ≤
        ‖exponentialSum logPhase T N a b i‖ := by
    filter_upwards [hKpower, herrorSmall] with i hiK hiSmall
    have hTi : 0 < T i := zero_lt_one.trans_le (hT i)
    have hNi : 0 < N i := zero_lt_one.trans_le (hN i)
    have hNscale : T i ^ (δ + 1) ≤ N i := by
      rw [hNTexact]
      apply le_of_eq
      congr 1
      dsimp [δ]
      ring
    have hscale := params.hasSmallEulerMaclaurinRemainder
      (hT i) (hN i) hK hiK hNscale
    have hablt : a i < b i := by dsimp [a, b]; omega
    have haeq : (a i : ℝ) = N i := by dsimp [N, a]; push_cast; ring
    have hbeq : (b i : ℝ) = 2 * N i := by dsimp [N, b]; push_cast; ring
    have herr := hlogEstimate hablt (hN i) (hT i) haeq hbeq hscale
    have hInt := (norm_logPhaseMainTerm_bounds hNi (hT i)).1
    have hpower : N i / T i = T i ^ ((α : ℝ) - 1) := by
      rw [hNTexact]
      simpa only [Real.rpow_one] using (Real.rpow_sub hTi (α : ℝ) 1).symm
    rw [hpower] at hInt
    have htriangle :
        ‖logPhaseMainTerm (N i) (T i)‖ ≤
          ‖exponentialSum logPhase T N a b i‖ + E := by
      calc
        _ ≤ ‖exponentialSum logPhase T N a b i‖ +
            ‖exponentialSum logPhase T N a b i -
              logPhaseMainTerm (N i) (T i)‖ :=
          norm_le_norm_add_norm_sub _ _
        _ ≤ ‖exponentialSum logPhase T N a b i‖ + E := by
          gcongr
          simpa only [exponentialSum_apply, logPhase] using herr
    have hEsmall : E ≤ d / 2 * T i ^ ((α : ℝ) - 1) := by
      calc
        E = d / 2 * (2 * E / d) := by field_simp [hd.ne']
        _ ≤ d / 2 * T i ^ ((α : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hiSmall (by positivity)
    linarith
  have hs := hbound N T logPhase hN hT hTunbounded hNT isModelPhaseFunction_log
  have ha : (fun i ↦ ⌈N i⌉₊) = a := by
    funext i
    dsimp [N, a]
    rw [show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; rfl]
    exact Nat.ceil_natCast _
  have hb : (fun i ↦ ⌊2 * N i⌋₊) = b := by
    funext i
    dsimp [N, b]
    rw [show (2 : ℝ) * ((i : ℝ) + 1) = ((2 * (i + 1) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [ha, hb] at hs
  exact exponent_le_of_isPowerBounded_of_eventually_norm_ge_rpow hT hTunbounded
    hs (half_pos hd) (by simpa [d] using hlower)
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
theorem exponentSumGrowthExponent_eq_sub_one
    {α : ℝ≥0} (hα : 1 < α) :
    exponentSumGrowthExponent α = (α : ℝ) - 1 := by
  exact le_antisymm
    (exponentSumGrowthExponent_le_sub_one hα)
    ((isExponentSumBound_exponentSumGrowthExponent _).fullInterval.sub_one_le hα)
theorem exponentSumGrowthExponent_mem_Icc
    {α : ℝ≥0} (hα : α ≤ 1) :
    exponentSumGrowthExponent α ∈ Set.Icc ((α : ℝ) / 2) (α : ℝ) := by
  refine ⟨?_, exponentSumGrowthExponent_le_self α⟩
  by_cases hαzero : α = 0
  · subst α
    simpa using exponentSumGrowthExponent_nonneg 0
  · have hαpos : 0 < α := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ α) (Ne.symm hαzero)
    exact (isExponentSumBound_exponentSumGrowthExponent _).fullInterval.half_le hαpos hα
@[simp] theorem exponentSumGrowthExponent_zero :
    exponentSumGrowthExponent 0 = 0 := by
  apply le_antisymm
  · simpa using exponentSumGrowthExponent_le_self 0
  · exact exponentSumGrowthExponent_nonneg 0
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ScaleTransfer -/
section
section
open scoped FourierTransform
noncomputable section
namespace Expdb
def residueScale (N : ℝ) (q r : ℕ) : ℝ := (N - r) / q
def residuePhase (F : ℝ → ℝ) (N : ℝ) (r : ℕ) : ℝ → ℝ :=
  fun u ↦ F ((1 - (r : ℝ) / N) * u + (r : ℝ) / N)
lemma residuePhase_identity (F : ℝ → ℝ) (N : ℝ) (q r m : ℕ)
    (hN : N ≠ 0) (hrN : (r : ℝ) < N) :
    residuePhase F N r ((m : ℝ) / residueScale N q r) =
      F (((q * m + r : ℕ) : ℝ) / N) := by
  simp only [residuePhase, residueScale]
  push_cast
  field_simp [sub_ne_zero.mpr (ne_of_gt hrN)]
lemma exponentialSumAt_residue (F : ℝ → ℝ) (T N : ℝ) (a b q r : ℕ)
    (hq : 0 < q) (hr : r < q) (hra : r ≤ a) (hab : a ≤ b)
    (hN : N ≠ 0) (hrN : (r : ℝ) < N) :
    (∑ n ∈ Finset.Icc a b with n % q = r, oscillatory F T N n) =
      exponentialSumAt (residuePhase F N r) T (residueScale N q r)
        ((a - r) ⌈/⌉ q) ((b - r) / q) := by
  rw [exponentialSumAt]
  classical
  symm
  apply Finset.sum_bij (fun m _ ↦ q * m + r)
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · have ha : a - r ≤ q * m :=
          (ceilDiv_le_iff_le_mul hq).mp hm.1
        omega
      · have hb : q * m ≤ b - r := by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp hm.2
        omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · intro m₁ hm₁ m₂ hm₂ heq
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hnrepr : n = q * (n / q) + r := by
      have hnmod := hn.2
      have hdecomp := Nat.mod_add_div n q
      omega
    refine ⟨n / q, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      constructor
      · apply (ceilDiv_le_iff_le_mul hq).mpr
        omega
      · apply (Nat.le_div_iff_mul_le hq).mpr
        rw [Nat.mul_comm]
        omega
    · exact hnrepr.symm
  · intro m hm
    simp only [oscillatory]
    rw [residuePhase_identity F N q r m hN hrN]
private theorem residue_upper_endpoint_le (N : ℝ) (b q r : ℕ)
    (hq : 0 < q) (hr : r < q) (hb : (b : ℝ) ≤ 2 * N) :
    (b - r) / q ≤ ⌊2 * residueScale N q r⌋₊ + 1 := by
  by_cases hrb : r ≤ b
  · have hdiv : (((b - r) / q : ℕ) : ℝ) < (2 * residueScale N q r) + 1 := by
      have hnatdiv : (((b - r) / q : ℕ) : ℝ) ≤ ((b - r : ℕ) : ℝ) / q :=
        Nat.cast_div_le
      refine lt_of_le_of_lt hnatdiv ?_
      simp only [residueScale]
      rw [Nat.cast_sub hrb]
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hrR : (r : ℝ) < q := by exact_mod_cast hr
      rw [div_lt_iff₀ hqR]
      field_simp [show (q : ℝ) ≠ 0 by positivity]
      nlinarith
    have hfloor := Nat.lt_floor_add_one (2 * residueScale N q r)
    have hcast : (((b - r) / q : ℕ) : ℝ) <
        ((⌊2 * residueScale N q r⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : (b - r) / q < ⌊2 * residueScale N q r⌋₊ + 2 := by
      exact_mod_cast hcast
    omega
  · have hbr : b ≤ r := by omega
    simp [Nat.sub_eq_zero_of_le hbr]
lemma norm_exponentialSumAt_le_sum_residues
    (F : ℝ → ℝ) (T N : ℝ) (a b q : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N) (hN : N ≠ 0)
    (ha : N ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2 * N) :
    ‖exponentialSumAt F T N a b‖ ≤
      ∑ r ∈ Finset.range q,
        (‖exponentialSumAt (residuePhase F N r) T (residueScale N q r)
          ((a - r) ⌈/⌉ q)
          (min ((b - r) / q) ⌊2 * residueScale N q r⌋₊)‖ + 1) := by
  by_cases hab : a ≤ b
  swap
  · rw [exponentialSumAt, Finset.Icc_eq_empty hab]
    simp only [Finset.sum_empty, norm_zero]
    apply Finset.sum_nonneg
    intro r _
    exact add_nonneg (norm_nonneg (exponentialSumAt
      (residuePhase F N r) T (residueScale N q r)
      ((a - r) ⌈/⌉ q) (min ((b - r) / q) ⌊2 * residueScale N q r⌋₊))) zero_le_one
  rw [exponentialSumAt]
  classical
  have hpartition :
      ∑ n ∈ Finset.Icc a b, oscillatory F T N n =
        ∑ r ∈ Finset.range q,
          ∑ n ∈ Finset.Icc a b with n % q = r, oscillatory F T N n := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro n hn
    exact Finset.mem_range.mpr (Nat.mod_lt n hq)
  rw [hpartition]
  calc
    ‖∑ r ∈ Finset.range q, ∑ n ∈ Finset.Icc a b with n % q = r,
        oscillatory F T N n‖ ≤
        ∑ r ∈ Finset.range q,
          ‖∑ n ∈ Finset.Icc a b with n % q = r, oscillatory F T N n‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      have hrq := Finset.mem_range.mp hr
      have hrN : (r : ℝ) < N := lt_of_lt_of_le (by exact_mod_cast hrq) hqN
      have hra : r ≤ a := by
        have : (r : ℝ) < a := hrN.trans_le ha
        exact_mod_cast this.le
      rw [exponentialSumAt_residue F T N a b q r hq hrq hra hab hN hrN]
      let A := (a - r) ⌈/⌉ q
      let B := (b - r) / q
      let B' := min B ⌊2 * residueScale N q r⌋₊
      have hBB' : B ≤ B' + 1 := by
        dsimp [B, B']
        have hend := residue_upper_endpoint_le N b q r hq hrq hb
        rw [min_def]
        split_ifs <;> omega
      rw [exponentialSumAt]
      change ‖∑ n ∈ Finset.Icc A B,
          oscillatory (residuePhase F N r) T (residueScale N q r) n‖ ≤
        ‖∑ n ∈ Finset.Icc A B',
          oscillatory (residuePhase F N r) T (residueScale N q r) n‖ + 1
      by_cases hAB0 : A ≤ B
      swap
      · rw [Finset.Icc_eq_empty hAB0]
        simp only [Finset.sum_empty, norm_zero]
        positivity
      by_cases hle : B ≤ B'
      · have : B = B' := le_antisymm hle (min_le_left _ _)
        rw [this]
        exact le_add_of_nonneg_right (by norm_num)
      · have hsucc : B = B' + 1 := by omega
        by_cases hAB : A ≤ B'
        · rw [hsucc, Finset.sum_Icc_succ_top (hAB.trans (Nat.le_succ _))]
          calc
            _ ≤ ‖∑ n ∈ Finset.Icc A B',
                  oscillatory (residuePhase F N r) T (residueScale N q r) n‖ +
                ‖oscillatory (residuePhase F N r) T (residueScale N q r)
                  ((B' + 1 : ℕ) : ℝ)‖ :=
              norm_add_le _ _
            _ = _ := by
              rw [norm_oscillatory]
        · have hAeq : A = B' + 1 := by omega
          rw [hAeq, hsucc]
          simp [norm_oscillatory]
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.UpperSemicontinuity -/
section
section
open Filter Topology
open scoped ContDiff FourierTransform NNReal
noncomputable section
namespace Expdb
theorem exponentSumGrowthExponent_le_add_sub
    {α γ : ℝ≥0} (hαγ : α ≤ γ) :
    exponentSumGrowthExponent γ ≤
      exponentSumGrowthExponent α + (γ : ℝ) - (α : ℝ) := by
  by_cases heq : α = γ
  · subst γ; simp
  by_cases hαzero : α = 0
  · subst α
    simpa using (exponentSumGrowthExponent_le_iff.mpr (isExponentSumBound_self γ))
  have hαpos : 0 < (α : ℝ) := by positivity
  have hgap : 0 < (γ : ℝ) - (α : ℝ) := by
    have hlt : (α : ℝ) < (γ : ℝ) := by
      exact_mod_cast lt_of_le_of_ne hαγ heq
    linarith
  rw [exponentSumGrowthExponent_le_iff]
  intro N T F a b hN hT hTunbounded hNT hF hab
  apply (isPowerBounded_iff_forall_pos _ T _ hT hTunbounded).mpr
  intro ε hε
  obtain ⟨hphase, σ, hσ, herror⟩ := hF
  obtain ⟨δ, hδ, P, hP, C, hC, hfixed⟩ :=
    (exponentSumGrowthExponent_le_iff_nonAsymptotic.mp
      (le_rfl : exponentSumGrowthExponent α ≤ exponentSumGrowthExponent α))
      (ε / 4) (by linarith) σ hσ
  let η : ℝ := min (δ / 4) (min (ε / 8) ((α : ℝ) / 4))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηε : η ≤ ε / 8 :=
    (min_le_right (δ / 4) _).trans (min_le_left _ _)
  have hηα : η < (α : ℝ) := by
    have hηquarter : η ≤ (α : ℝ) / 4 :=
      (min_le_right (δ / 4) (min (ε / 8) ((α : ℝ) / 4))).trans
        (min_le_right (ε / 8) ((α : ℝ) / 4))
    linarith
  let κ : ℝ := (γ : ℝ) - (α : ℝ) + η
  have hκ : 0 < κ := by dsimp [κ]; linarith
  let q : VariableObject ℕ := floorRpow T κ
  let Q : VariableObject ℝ := fun i ↦ (q i : ℝ)
  have hTtop : Tendsto T atTop atTop :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT i))).mp hTunbounded
  have hQasym : IsPowerAsymptotic Q T κ :=
    isPowerAsymptotic_floorRpow hκ hT hTunbounded
  have hQdivNasym : IsPowerAsymptotic (Q / N) T (η - (α : ℝ)) := by
    have := hQasym.div hNT hT
    convert this using 1
    dsimp [κ]
    ring
  have hQdivNzero : Tendsto (Q / N) atTop (𝓝 0) := by
    apply hQdivNasym.tendsto_zero_of_neg
    · linarith
    · exact hT
    · exact hTunbounded
  have hqNevent : ∀ᶠ i in atTop, (q i : ℝ) ≤ N i := by
    have := (Metric.tendsto_nhds.1 hQdivNzero) 1 zero_lt_one
    filter_upwards [this] with i hi
    rw [dist_zero_right, Real.norm_eq_abs] at hi
    change |(q i : ℝ) / N i| < 1 at hi
    rw [
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hN i)))] at hi
    have hNpos : 0 < N i := zero_lt_one.trans_le (hN i)
    exact (div_le_one hNpos).mp hi.le
  classical
  let A : ℕ → ℕ → ℕ := fun i r ↦ (a i - r) ⌈/⌉ q i
  let B : ℕ → ℕ → ℕ := fun i r ↦
    min ((b i - r) / q i) ⌊2 * residueScale (N i) (q i) r⌋₊
  have hmax (i : ℕ) : ∃ r ∈ Finset.range (q i), ∀ s ∈ Finset.range (q i),
      ‖exponentialSumAt (residuePhase (F i) (N i) s) (T i)
          (residueScale (N i) (q i) s) (A i s) (B i s)‖ ≤
      ‖exponentialSumAt (residuePhase (F i) (N i) r) (T i)
          (residueScale (N i) (q i) r) (A i r) (B i r)‖ :=
    Finset.exists_max_image (Finset.range (q i))
      (fun r ↦ ‖exponentialSumAt (residuePhase (F i) (N i) r) (T i)
        (residueScale (N i) (q i) r) (A i r) (B i r)‖)
      ⟨0, Finset.mem_range.mpr (floorRpow_pos T κ i)⟩
  let r : VariableObject ℕ := fun i ↦
    if (q i : ℝ) ≤ N i then (hmax i).choose else 0
  have hrq (i : ℕ) : r i < q i := by
    dsimp [r]
    split_ifs
    · exact Finset.mem_range.mp (hmax i).choose_spec.1
    · exact floorRpow_pos T κ i
  have hrN (i : ℕ) : (r i : ℝ) < N i := by
    dsimp [r]
    split_ifs with hi
    · exact lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.mp (hmax i).choose_spec.1) hi
    · simpa only [Nat.cast_zero] using zero_lt_one.trans_le (hN i)
  let d : VariableObject ℝ := fun i ↦ (r i : ℝ) / N i
  let c : VariableObject ℝ := fun i ↦ 1 - d i
  have hdBound : ∀ i, 0 ≤ d i ∧ d i ≤ Q i / N i := by
    intro i
    constructor
    · dsimp [d]
      exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hN i))
    · dsimp [d, Q]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hrq i).le)
        (zero_le_one.trans (hN i))
  have hdZero : Tendsto d atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun i ↦ (hdBound i).1)
      (Filter.Eventually.of_forall fun i ↦ (hdBound i).2) hQdivNzero
  have hcOne : Tendsto c atTop (𝓝 1) := by
    simpa [c] using tendsto_const_nhds.sub hdZero
  let M : VariableObject ℝ := fun i ↦ residueScale (N i) (q i) (r i)
  have hNasymDiv : IsPowerAsymptotic (N / Q) T ((γ : ℝ) - κ) := hNT.div hQasym hT
  have hcasym : IsPowerAsymptotic c T 0 :=
    isPowerAsymptotic_zero_of_tendsto_one hcOne hT hTunbounded
  have hMformula : M = (N / Q) * c := by
    funext i
    dsimp [M, residueScale, Q, c, d]
    field_simp [show (q i : ℝ) ≠ 0 by exact_mod_cast (floorRpow_pos T κ i).ne',
      show N i ≠ 0 by exact (ne_of_gt (zero_lt_one.trans_le (hN i)))]
  have hMasym0 : IsPowerAsymptotic M T (((γ : ℝ) - κ) + 0) := by
    rw [hMformula]
    exact hNasymDiv.mul hcasym hT
  have hMasym : IsPowerAsymptotic M T ((α : ℝ) - η) := by
    convert hMasym0 using 1
    dsimp [κ]
    ring
  let G : VariableFunction (VariableObject.fixed ℝ) ℝ := fun i ↦ residuePhase (F i) (N i) (r i)
  have hmap (i : ℕ) : Set.MapsTo (fun u ↦ c i * u + d i) phaseInterval phaseInterval := by
    intro u hu
    have hdI : d i ∈ Set.Ico (0 : ℝ) 1 := by
      exact ⟨(hdBound i).1,
        (div_lt_one (zero_lt_one.trans_le (hN i))).mpr (hrN i)⟩
    rcases hu with ⟨hu1, hu2⟩
    dsimp [c, phaseInterval] at *
    constructor <;> nlinarith [hdI.1, hdI.2]
  have hGdata : IsModelPhaseFunctionWith G σ := by
    have hdata :=
      (IsModelPhaseFunctionWith.mk hphase herror).comp_affine_tendsto_id hcOne hdZero hmap
    change IsModelPhaseFunctionWith
      (fun i u ↦ F i ((1 - (r i : ℝ) / N i) * u + (r i : ℝ) / N i)) σ
    simpa only [c, d] using hdata
  have hGapprox : ∀ᶠ i in atTop, IsApproximateModelPhaseFunction (G i) σ P δ :=
    hGdata.eventually_isApproximate P hδ
  have hMbetween := hMasym.eventually_between
    (Filter.Eventually.of_forall hT) (sub_pos.mpr hηδ)
  have hMtop : Tendsto M atTop atTop := by
    have hpowtop : Tendsto (fun i ↦ T i ^ (((α : ℝ) - η) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp hTtop
    apply tendsto_atTop_mono' atTop _ hpowtop
    have hb := hMasym.eventually_between (Filter.Eventually.of_forall hT)
      (show 0 < ((α : ℝ) - η) / 2 by linarith)
    filter_upwards [hb] with i hi
    have hexp : ((α : ℝ) - η) / 2 =
        (α : ℝ) - η - ((α : ℝ) - η) / 2 := by ring
    rw [hexp]
    exact hi.1
  have hMone : ∀ᶠ i in atTop, 1 ≤ M i := hMtop.eventually (eventually_ge_atTop 1)
  have hthreshold : ∀ᶠ i in atTop, C ≤ T i := hTtop.eventually (eventually_ge_atTop C)
  have hqUpper : ∀ᶠ i in atTop, (q i : ℝ) ≤ T i ^ κ := by
    have hpowlarge : ∀ᶠ i in atTop, 1 ≤ T i ^ κ :=
      ((tendsto_rpow_atTop hκ).comp hTtop).eventually (eventually_ge_atTop 1)
    filter_upwards [hpowlarge] with i hi
    dsimp [q, floorRpow]
    rw [max_eq_right ((Nat.one_le_floor_iff _).mpr hi)]
    exact Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [hqNevent, hGapprox, hMbetween, hMone, hthreshold, hqUpper]
    with i hiqN hiG hiM hiMone hiC hiqUpper
  have hqi := floorRpow_pos T κ i
  have hMbounds : T i ^ ((α : ℝ) - δ) ≤ M i ∧ M i ≤ T i ^ ((α : ℝ) + δ) := by
    constructor
    · have hexp : (α : ℝ) - δ = (α : ℝ) - η - (δ - η) := by ring
      rw [hexp]
      exact hiM.1
    · exact hiM.2.trans (Real.rpow_le_rpow_of_exponent_le (hT i) (by linarith))
  have hA : M i ≤ (A i (r i) : ℝ) := by
    dsimp [M, residueScale, A]
    have hceil : a i - r i ≤ q i * ((a i - r i) ⌈/⌉ q i) :=
      le_smul_ceilDiv hqi
    have hra : r i ≤ a i := by
      exact_mod_cast (hrN i).le.trans (hab i).1
    have hceilR : ((a i - r i : ℕ) : ℝ) ≤
        (q i : ℝ) * (((a i - r i) ⌈/⌉ q i : ℕ) : ℝ) := by
      exact_mod_cast hceil
    rw [Nat.cast_sub hra] at hceilR
    rw [div_le_iff₀ (show (0 : ℝ) < q i by exact_mod_cast hqi)]
    nlinarith [(hab i).1]
  have hB : (B i (r i) : ℝ) ≤ 2 * M i := by
    dsimp [B, M]
    calc
      ((min ((b i - r i) / q i)
          ⌊2 * residueScale (N i) (q i) (r i)⌋₊ : ℕ) : ℝ) ≤
          (⌊2 * residueScale (N i) (q i) (r i)⌋₊ : ℕ) := by
        exact_mod_cast min_le_right ((b i - r i) / q i)
          ⌊2 * residueScale (N i) (q i) (r i)⌋₊
      _ ≤ 2 * residueScale (N i) (q i) (r i) :=
        Nat.floor_le (by linarith [hiMone])
  have hselected := hfixed (T i) (M i) (G i) (A i (r i)) (B i (r i))
    hiC hMbounds.1 hMbounds.2 hiG ⟨hA, hB⟩
  have hres := norm_exponentialSumAt_le_sum_residues (F i) (T i) (N i)
    (a i) (b i) (q i) hqi hiqN
      (ne_of_gt (zero_lt_one.trans_le (hN i))) (hab i).1 (hab i).2
  have hmaxEvent : ∀ s ∈ Finset.range (q i),
      ‖exponentialSumAt (residuePhase (F i) (N i) s) (T i)
          (residueScale (N i) (q i) s) (A i s) (B i s)‖ ≤
      ‖exponentialSumAt (G i) (T i) (M i) (A i (r i)) (B i (r i))‖ := by
    intro s hs
    have hri : r i = (hmax i).choose := by simp [r, hiqN]
    change ‖exponentialSumAt (residuePhase (F i) (N i) s) (T i)
        (residueScale (N i) (q i) s) (A i s) (B i s)‖ ≤
      ‖exponentialSumAt (residuePhase (F i) (N i) (r i)) (T i)
        (residueScale (N i) (q i) (r i)) (A i (r i)) (B i (r i))‖
    rw [hri]
    exact (hmax i).choose_spec.2 s hs
  have hsum : ‖exponentialSum F T N a b i‖ ≤
      (q i : ℝ) *
        (‖exponentialSumAt (G i) (T i) (M i) (A i (r i)) (B i (r i))‖ + 1) := by
    rw [exponentialSum_apply]
    refine hres.trans ?_
    calc
      _ ≤ ∑ _s ∈ Finset.range (q i),
          (‖exponentialSumAt (G i) (T i) (M i) (A i (r i)) (B i (r i))‖ + 1) := by
        gcongr with s hs
        simpa only [A, B] using hmaxEvent s hs
      _ = _ := by simp [mul_add, mul_comm]
  have hβnonneg : 0 ≤ exponentSumGrowthExponent α :=
    (isExponentSumBound_exponentSumGrowthExponent α).nonneg
  calc
    ‖exponentialSum F T N a b i‖ ≤
        (q i : ℝ) * (C * T i ^ (exponentSumGrowthExponent α + ε / 4) + 1) := by
      exact hsum.trans (mul_le_mul_of_nonneg_left
        (add_le_add hselected le_rfl) (Nat.cast_nonneg _))
    _ ≤ 2 * C * T i ^
        (exponentSumGrowthExponent α + (γ : ℝ) - (α : ℝ) + ε) := by
      have hone : 1 ≤ C * T i ^ (exponentSumGrowthExponent α + ε / 4) := by
        calc
          1 ≤ C := hC
          _ = C * 1 := by ring
          _ ≤ _ := by gcongr; exact Real.one_le_rpow (hT i) (by linarith)
      calc
        _ ≤ (q i : ℝ) * (2 * (C * T i ^ (exponentSumGrowthExponent α + ε / 4))) := by
          gcongr; linarith
        _ ≤ T i ^ κ * (2 * (C * T i ^ (exponentSumGrowthExponent α + ε / 4))) := by
          gcongr
        _ = 2 * C *
            (T i ^ κ * T i ^ (exponentSumGrowthExponent α + ε / 4)) := by ring
        _ = 2 * C * T i ^ (κ + exponentSumGrowthExponent α + ε / 4) := by
          congr 1
          rw [← Real.rpow_add (zero_lt_one.trans_le (hT i))]
          congr 1
          ring
        _ ≤ _ := by
          have hp : T i ^ (κ + exponentSumGrowthExponent α + ε / 4) ≤
              T i ^ (exponentSumGrowthExponent α + (γ : ℝ) - (α : ℝ) + ε) := by
            apply Real.rpow_le_rpow_of_exponent_le (hT i)
            dsimp [κ]
            linarith
          exact mul_le_mul_of_nonneg_left hp
            (mul_nonneg (by norm_num) (zero_le_one.trans hC))
    _ = 2 * C * ‖T i ^
        (exponentSumGrowthExponent α + (γ : ℝ) - (α : ℝ) + ε)‖ := by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hT i)) _)]
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.DifferencePhase -/
section
section
open Filter Topology
open scoped ContDiff
noncomputable section
namespace Expdb
def differencePhase (F : ℝ → ℝ) (σ r : ℝ) (u : ℝ) : ℝ :=
  -(σ * r)⁻¹ * (F ((1 - r) * u + 2 * r) - F ((1 - r) * u + r))
private theorem differencePhase_mapsTo {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Set.MapsTo (fun u ↦ (1 - r) * u + r) phaseInterval phaseInterval ∧
      Set.MapsTo (fun u ↦ (1 - r) * u + 2 * r) phaseInterval phaseInterval := by
  constructor <;> intro u hu <;> constructor <;>
    dsimp [phaseInterval] at hu ⊢ <;> nlinarith [hu.1, hu.2]
theorem contDiffOn_differencePhase {F : ℝ → ℝ} {σ r : ℝ}
    (hF : ContDiffOn ℝ ∞ F phaseInterval) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ContDiffOn ℝ ∞ (differencePhase F σ r) phaseInterval := by
  obtain ⟨hleft, hright⟩ := differencePhase_mapsTo hr hr1
  unfold differencePhase
  exact contDiffOn_const.mul ((hF.comp (by fun_prop) hright).sub
    (hF.comp (by fun_prop) hleft))
private theorem iteratedDerivWithin_differencePhase {F : ℝ → ℝ} {σ r u : ℝ}
    (hF : ContDiffOn ℝ ∞ F phaseInterval) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : u ∈ phaseInterval) (p : ℕ) :
    iteratedDerivWithin p (differencePhase F σ r) phaseInterval u =
      -(σ * r)⁻¹ * (1 - r) ^ p *
        (iteratedDerivWithin p F phaseInterval ((1 - r) * u + 2 * r) -
          iteratedDerivWithin p F phaseInterval ((1 - r) * u + r)) := by
  obtain ⟨hleft, hright⟩ := differencePhase_mapsTo hr hr1
  have hsmooth : ContDiffOn ℝ p F phaseInterval :=
    hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl p)
  have hsub := iteratedDerivWithin_sub (f := fun x ↦ F ((1 - r) * x + 2 * r))
    (g := fun x ↦ F ((1 - r) * x + r)) hu uniqueDiffOn_phaseInterval
    ((hsmooth.comp (by fun_prop) hright) u hu)
    ((hsmooth.comp (by fun_prop) hleft) u hu)
  change iteratedDerivWithin p (fun x ↦ F ((1 - r) * x + 2 * r) -
    F ((1 - r) * x + r)) phaseInterval u = _ at hsub
  unfold differencePhase
  rw [iteratedDerivWithin_const_mul_field, hsub,
    iteratedDerivWithin_comp_affine_of_mapsTo hsmooth uniqueDiffOn_phaseInterval
      uniqueDiffOn_phaseInterval hu hright,
    iteratedDerivWithin_comp_affine_of_mapsTo hsmooth uniqueDiffOn_phaseInterval
      uniqueDiffOn_phaseInterval hu hleft]
  ring
private theorem exists_iteratedDerivWithin_difference {F : ℝ → ℝ} {v r : ℝ}
    (hF : ContDiffOn ℝ ∞ F phaseInterval) (hr : 0 < r)
    (hv : v ∈ phaseInterval) (hvr : v + r ∈ phaseInterval) (p : ℕ) :
    ∃ w ∈ Set.Ioo v (v + r),
      iteratedDerivWithin p F phaseInterval (v + r) -
          iteratedDerivWithin p F phaseInterval v =
        r * iteratedDerivWithin (p + 1) F phaseInterval w := by
  have hsub : Set.Icc v (v + r) ⊆ phaseInterval := by
    intro x hx
    exact ⟨hv.1.trans hx.1, hx.2.trans hvr.2⟩
  have hcont := hF.continuousOn_iteratedDerivWithin (m := p)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl p)
    uniqueDiffOn_phaseInterval
  have hdiff := (hF.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p + 1))).differentiableOn_iteratedDerivWithin
    (m := p) (Nat.cast_lt.mpr p.lt_succ_self)
    uniqueDiffOn_phaseInterval
  obtain ⟨w, hw, heq⟩ := exists_hasDerivAt_eq_slope
    (iteratedDerivWithin p F phaseInterval)
    (iteratedDerivWithin (p + 1) F phaseInterval) (by linarith : v < v + r)
    (hcont.mono hsub) (fun x hx ↦ by
      have hxphase : x ∈ phaseInterval := hsub (Set.Ioo_subset_Icc_self hx)
      have hxinterior : phaseInterval ∈ 𝓝 x := Icc_mem_nhds
        (hv.1.trans_lt hx.1) (hx.2.trans_le hvr.2)
      simpa only [iteratedDerivWithin_succ] using
        (hdiff x hxphase).hasDerivWithinAt.hasDerivAt hxinterior)
  refine ⟨w, hw, ?_⟩
  have heq' : iteratedDerivWithin (p + 1) F phaseInterval w =
      (iteratedDerivWithin p F phaseInterval (v + r) -
        iteratedDerivWithin p F phaseInterval v) / r := by
    simpa using heq
  exact (eq_div_iff hr.ne').mp heq' |>.symm.trans (mul_comm _ _)
private theorem iteratedDerivWithin_modelPhase_succ (σ : ℝ) (p : ℕ)
    {u : ℝ} (hu : u ∈ phaseInterval) :
    iteratedDerivWithin (p + 1) (modelPhase σ) phaseInterval u =
      -σ * iteratedDerivWithin p (modelPhase (σ + 1)) phaseInterval u := by
  rw [iteratedDerivWithin_modelPhase σ (p + 1) hu,
    iteratedDerivWithin_modelPhase (σ + 1) p hu,
    descPochhammer_succ_left]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one]
  rw [show -σ - 1 = -(σ + 1) by ring,
    show -σ - ↑(p + 1) = -(σ + 1) - ↑p by push_cast; ring]
  ring
theorem IsModelPhaseFunctionWith.differencePhase
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {σ : ℝ}
    (hF : IsModelPhaseFunctionWith F σ) (hσ : 0 < σ)
    {r : VariableObject ℝ} (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hrzero : Tendsto r atTop (𝓝 0)) :
    IsModelPhaseFunctionWith (fun i ↦ differencePhase (F i) σ (r i)) (σ + 1) := by
  refine ⟨fun i ↦ contDiffOn_differencePhase (hF.isPhaseFunction i)
    (hr i).le (hr1 i).le, ?_⟩
  intro p u
  let v : VariableObject ℝ := fun i ↦ (1 - r i) * (u i : ℝ) + r i
  have hv : ∀ i, v i ∈ phaseInterval := fun i ↦
    (differencePhase_mapsTo (hr i).le (hr1 i).le).1 (u i).property
  have hvr : ∀ i, v i + r i ∈ phaseInterval := by
    intro i
    convert (differencePhase_mapsTo (hr i).le (hr1 i).le).2 (u i).property using 1
    dsimp [v]
    ring
  have hmean := fun i ↦ exists_iteratedDerivWithin_difference (hF.isPhaseFunction i)
    (hr i) (hv i) (hvr i) (p + 1)
  choose w hw hderiv using hmean
  let wphase : ∀ i, phaseInterval := fun i ↦ ⟨w i,
    ⟨(hv i).1.trans (hw i).1.le, (hw i).2.le.trans (hvr i).2⟩⟩
  have hwclose : Tendsto (fun i ↦ w i - (u i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hrzero
    filter_upwards [] with i
    rw [Real.norm_eq_abs, abs_le]
    have hu := (u i).property
    have hi := hw i
    dsimp [v, phaseInterval] at hi hu
    constructor <;> nlinarith [hr i, hu.1, hu.2, hi.1, hi.2]
  let ref : ℝ → ℝ := iteratedDerivWithin p (modelPhase (σ + 1)) phaseInterval
  have href := continuousOn_iteratedDerivWithin_modelPhase (σ + 1) p
  have hrefclose : Tendsto (fun i ↦ ref (w i) - ref (u i)) atTop (𝓝 0) :=
    (isEqUpToInfinitesimal_iff_tendsto_sub _ _).1
      (IsEqUpToInfinitesimal.comp_of_isCompact isCompact_Icc href
        ((isEqUpToInfinitesimal_iff_tendsto_sub _ _).2 hwclose)
        (fun i ↦ (wphase i).property) (fun i ↦ (u i).property))
  have hpow : Tendsto (fun i ↦ (1 - r i) ^ (p + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
      atTop (𝓝 1)).sub hrzero).pow (p + 1)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn href
  have hrefBounded : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun i ↦ ref (w i)) :=
    Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall
      fun i ↦ hD (w i) (wphase i).property
  have hpowzero : Tendsto (fun i ↦ (1 - r i) ^ (p + 1) - 1) atTop (𝓝 0) := by
    simpa using hpow.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  have hscale : Tendsto (fun i ↦ ((1 - r i) ^ (p + 1) - 1) * ref (w i))
      atTop (𝓝 0) :=
    hpowzero.zero_mul_isBoundedUnder_le hrefBounded
  have herr := hF.error_isChoicewiseInfinitesimal (p + 1) wphase
  rw [VariableObject.IsInfinitesimal] at herr ⊢
  have herrzero : Tendsto (fun i ↦ modelPhaseErrorAt (F i) σ (p + 1) (w i))
      atTop (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr herr
  have herror : Tendsto (fun i ↦
      ((1 - r i) ^ (p + 1) - 1) * ref (w i) + (ref (w i) - ref (u i)) -
        (1 - r i) ^ (p + 1) / σ * modelPhaseErrorAt (F i) σ (p + 1) (w i))
      atTop (𝓝 0) := by
    convert (hscale.add hrefclose).sub ((hpow.div_const σ).mul herrzero) using 1
    simp
  convert herror.norm using 1 <;> try simp only [norm_zero]
  ext i
  change ‖modelPhaseErrorAt (Expdb.differencePhase (F i) σ (r i)) (σ + 1) p (u i)‖ = _
  congr 1
  rw [modelPhaseErrorAt, iteratedDerivWithin_differencePhase (hF.isPhaseFunction i)
    (hr i).le (hr1 i).le (u i).property]
  have hvadd : (1 - r i) * (u i : ℝ) + 2 * r i = v i + r i := by dsimp [v]; ring
  rw [hvadd, hderiv i]
  have hmodel := iteratedDerivWithin_modelPhase_succ σ p (wphase i).property
  dsimp [ref, modelPhaseErrorAt]
  rw [show p + 1 + 1 = p + 2 by omega] at *
  rw [hmodel]
  field_simp [hσ.ne', (hr i).ne']
  ring
end Expdb
end
end
end

/- ## Expdb.Mathlib.VanDerCorput

Adapted from `MoltResearch/Discrepancy/ExpSums.lean` in
[ProofFleet/prooffleet](https://github.com/ProofFleet/prooffleet) at commit
`9f6f78688f83561d04616ab88e93b9cf81531e47`, licensed under Apache-2.0
(see the repository's `LICENSE`).
-/
section
section
namespace Expdb.VanDerCorput
open Complex
open scoped FourierTransform
noncomputable section
private abbrev e (x : ℝ) : ℂ := 𝐞 x
private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, AddChar.map_add_eq_mul]
private theorem e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by simp [e]
private theorem e_mul_conj (x y : ℝ) :
    e x * (starRingEnd ℂ) (e y) = e (x - y) := by
  rw [e_conj, ← e_add]
  congr 1
private theorem sum_shift (φ : ℕ → ℝ) {M N : ℕ} (h : ℕ) (hhM : h ≤ M)
    (hMN : M ≤ N + 1) :
    ∑ n ∈ Finset.Ico M (N + 1), e (φ n)
      = ∑ n ∈ Finset.Ico (M - h) (N + 1 - h), e (φ (n + h)) := by
  have hmap : Finset.Ico M (N + 1)
      = (Finset.Ico (M - h) (N + 1 - h)).map
          (addRightEmbedding h) := by
    rw [Finset.map_add_right_Ico]
    congr 1 <;> omega
  rw [hmap, Finset.sum_map]
  simp only [addRightEmbedding_apply]
private theorem norm_sum_sq_le_card_mul (W : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ n ∈ W, f n‖ ^ 2 ≤ (W.card : ℝ) * ∑ n ∈ W, ‖f n‖ ^ 2 := by
  have h1 : ‖∑ n ∈ W, f n‖ ≤ ∑ n ∈ W, ‖f n‖ := norm_sum_le _ _
  have h2 : (∑ n ∈ W, ‖f n‖) ^ 2 ≤ (W.card : ℝ) * ∑ n ∈ W, ‖f n‖ ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := W) (f := fun n => ‖f n‖)
  calc ‖∑ n ∈ W, f n‖ ^ 2
      ≤ (∑ n ∈ W, ‖f n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (W.card : ℝ) * ∑ n ∈ W, ‖f n‖ ^ 2 := h2
private theorem sum_norm_sq_expand (W K : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    ∑ n ∈ W, ‖∑ h ∈ K, c n h‖ ^ 2
      ≤ ∑ p ∈ K ×ˢ K, ‖∑ n ∈ W, c n p.1 * (starRingEnd ℂ) (c n p.2)‖ := by
  have hsq : ∀ z : ℂ, (‖z‖ : ℝ) ^ 2 = (z * (starRingEnd ℂ) z).re := by
    intro z
    rw [Complex.mul_conj]
    simp [Complex.sq_norm]
  have hexp : ∀ n, (∑ h ∈ K, c n h) * (starRingEnd ℂ) (∑ h ∈ K, c n h)
      = ∑ p ∈ K ×ˢ K, c n p.1 * (starRingEnd ℂ) (c n p.2) := by
    intro n
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  calc ∑ n ∈ W, ‖∑ h ∈ K, c n h‖ ^ 2
      = ∑ n ∈ W, ((∑ h ∈ K, c n h)
          * (starRingEnd ℂ) (∑ h ∈ K, c n h)).re := by
        refine Finset.sum_congr rfl fun n _ => hsq _
    _ = (∑ n ∈ W, ∑ p ∈ K ×ˢ K,
          c n p.1 * (starRingEnd ℂ) (c n p.2)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hexp]
    _ = (∑ p ∈ K ×ˢ K, ∑ n ∈ W,
          c n p.1 * (starRingEnd ℂ) (c n p.2)).re := by
        rw [Finset.sum_comm]
    _ ≤ ‖∑ p ∈ K ×ˢ K, ∑ n ∈ W,
          c n p.1 * (starRingEnd ℂ) (c n p.2)‖ := Complex.re_le_norm _
    _ ≤ ∑ p ∈ K ×ˢ K, ‖∑ n ∈ W,
          c n p.1 * (starRingEnd ℂ) (c n p.2)‖ := norm_sum_le _ _
private theorem sum_offdiag_le {H : ℕ} (F : ℕ → ℝ) (hF : ∀ g, 0 ≤ F g) :
    ∑ p ∈ ((Finset.range H) ×ˢ (Finset.range H)).filter
        (fun p => p.2 < p.1), F (p.1 - p.2)
      ≤ (H : ℝ) * ∑ g ∈ Finset.Ico 1 H, F g := by
  classical
  have hmaps : ∀ p ∈ ((Finset.range H) ×ˢ (Finset.range H)).filter
      (fun p => p.2 < p.1), p.1 - p.2 ∈ Finset.Ico 1 H := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at hp
    rw [Finset.mem_Ico]
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => p.1 - p.2) (t := Finset.Ico 1 H) hmaps
    (fun p : ℕ × ℕ => F (p.1 - p.2))
  rw [← hfib]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  have hcong : ∀ p ∈ (((Finset.range H) ×ˢ (Finset.range H)).filter
      (fun p => p.2 < p.1)).filter (fun p => p.1 - p.2 = g),
      F (p.1 - p.2) = F g := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [hp.2]
  rw [Finset.sum_congr rfl hcong, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF g)
  have hcard : ((((Finset.range H) ×ˢ (Finset.range H)).filter
      (fun p => p.2 < p.1)).filter (fun p => p.1 - p.2 = g)).card
      ≤ H := by
    have hinj : Set.MapsTo Prod.snd
        (↑((((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => p.2 < p.1)).filter (fun p => p.1 - p.2 = g))
          : Set (ℕ × ℕ))
        ((Finset.range H : Finset ℕ) : Set ℕ) := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_product] at hp
      rw [Finset.mem_coe]
      exact hp.1.1.2
    have h2 := Finset.card_le_card_of_injOn Prod.snd hinj ?_
    · rw [Finset.card_range] at h2
      exact h2
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp hq
      have h3 := hp.2
      have h4 := hq.2
      have h5 := hp.1.2
      have h6 := hq.1.2
      refine Prod.ext ?_ hpq
      omega
  exact_mod_cast hcard
private theorem e_zero : e 0 = 1 := by
  rw [e]
  norm_num
private theorem weyl_offdiag {φ : ℕ → ℝ} {M N H : ℕ} (hHM : H ≤ M) (hMN : M ≤ N)
    {h h' : ℕ} (hh' : h' < h) (hhH : h < H) :
    ∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
      (if n ∈ Finset.Ico (M - h) (N + 1 - h) then e (φ (n + h)) else 0)
        * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - h') (N + 1 - h')
            then e (φ (n + h')) else 0)
      = ∑ m ∈ Finset.Ico M (N + 1 - (h - h')),
          e (φ (m + (h - h')) - φ m) := by
  classical
  have h1 : ∀ n, (if n ∈ Finset.Ico (M - h) (N + 1 - h)
        then e (φ (n + h)) else 0)
      * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - h') (N + 1 - h')
          then e (φ (n + h')) else 0)
      = if n ∈ Finset.Ico (M - h') (N + 1 - h)
          then e (φ (n + h) - φ (n + h')) else 0 := by
    intro n
    by_cases hn1 : n ∈ Finset.Ico (M - h) (N + 1 - h)
    · by_cases hn2 : n ∈ Finset.Ico (M - h') (N + 1 - h')
      · rw [if_pos hn1, if_pos hn2, e_mul_conj, if_pos ?_]
        rw [Finset.mem_Ico] at hn1 hn2 ⊢
        omega
      · rw [if_pos hn1, if_neg hn2, map_zero, mul_zero, if_neg ?_]
        rw [Finset.mem_Ico] at hn1 hn2 ⊢
        omega
    · rw [if_neg hn1, zero_mul, if_neg ?_]
      rw [Finset.mem_Ico] at hn1 ⊢
      omega
  rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_ite_mem]
  have h2 : Finset.Ico (M - H + 1) (N + 1)
      ∩ Finset.Ico (M - h') (N + 1 - h)
      = Finset.Ico (M - h') (N + 1 - h) := by
    rw [Finset.inter_eq_right]
    intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  rw [h2]
  have h4 : ∑ m ∈ Finset.Ico M (N + 1 - (h - h')),
      e (φ (m + (h - h')) - φ m)
      = ∑ n ∈ Finset.Ico (M - h') (N + 1 - h),
          e (φ (n + h) - φ (n + h')) := by
    have h5 : Finset.Ico M (N + 1 - (h - h'))
        = (Finset.Ico (M - h') (N + 1 - h)).map
            (addRightEmbedding h') := by
      rw [Finset.map_add_right_Ico]
      congr 1 <;> omega
    rw [h5, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h6 : (addRightEmbedding h') n = n + h' := rfl
    rw [h6]
    have h7 : n + h' + (h - h') = n + h := by omega
    rw [h7]
  exact h4.symm
private theorem weyl_diag {φ : ℕ → ℝ} {M N H : ℕ} (hHM : H ≤ M) (hMN : M ≤ N)
    {h : ℕ} (hhH : h < H) :
    ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
      (if n ∈ Finset.Ico (M - h) (N + 1 - h) then e (φ (n + h)) else 0)
        * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - h) (N + 1 - h)
            then e (φ (n + h)) else 0)‖
      ≤ ((N + 1 - M : ℕ) : ℝ) := by
  classical
  have h1 : ∀ n, (if n ∈ Finset.Ico (M - h) (N + 1 - h)
        then e (φ (n + h)) else 0)
      * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - h) (N + 1 - h)
          then e (φ (n + h)) else 0)
      = if n ∈ Finset.Ico (M - h) (N + 1 - h) then 1 else 0 := by
    intro n
    by_cases hn : n ∈ Finset.Ico (M - h) (N + 1 - h)
    · rw [if_pos hn, if_pos hn, e_mul_conj, sub_self, e_zero]
    · rw [if_neg hn, zero_mul, if_neg hn]
  rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_ite_mem,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : Finset.Ico (M - H + 1) (N + 1)
      ∩ Finset.Ico (M - h) (N + 1 - h)
      = Finset.Ico (M - h) (N + 1 - h) := by
    rw [Finset.inter_eq_right]
    intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  rw [h2, Nat.card_Ico, Complex.norm_natCast]
  have h3 : N + 1 - h - (M - h) ≤ N + 1 - M := by omega
  exact_mod_cast h3
private theorem norm_sum_mul_conj_comm (W : Finset ℕ) (A B : ℕ → ℂ) :
    ‖∑ n ∈ W, A n * (starRingEnd ℂ) (B n)‖
      = ‖∑ n ∈ W, B n * (starRingEnd ℂ) (A n)‖ := by
  have h1 : ∑ n ∈ W, B n * (starRingEnd ℂ) (A n)
      = (starRingEnd ℂ) (∑ n ∈ W, A n * (starRingEnd ℂ) (B n)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [h1, RCLike.norm_conj]
private theorem weyl_differencing {φ : ℕ → ℝ} {M N H : ℕ}
    (hH : 1 ≤ H) (hHM : H ≤ M) (hMN : M ≤ N) :
    ‖∑ n ∈ Finset.Ico M (N + 1), e (φ n)‖ ^ 2
      ≤ (((N + 1 - M : ℕ) : ℝ) + H) / H
        * (((N + 1 - M : ℕ) : ℝ)
          + 2 * ∑ g ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖) := by
  classical
  have hHS : (H : ℂ) * ∑ n ∈ Finset.Ico M (N + 1), e (φ n)
      = ∑ n ∈ Finset.Ico (M - H + 1) (N + 1), ∑ h ∈ Finset.range H,
          (if n ∈ Finset.Ico (M - h) (N + 1 - h)
            then e (φ (n + h)) else 0) := by
    rw [Finset.sum_comm]
    have h1 : ∀ h ∈ Finset.range H,
        ∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
          (if n ∈ Finset.Ico (M - h) (N + 1 - h)
            then e (φ (n + h)) else 0)
        = ∑ n ∈ Finset.Ico M (N + 1), e (φ n) := by
      intro h hh
      rw [Finset.mem_range] at hh
      rw [Finset.sum_ite_mem]
      have h2 : Finset.Ico (M - H + 1) (N + 1)
          ∩ Finset.Ico (M - h) (N + 1 - h)
          = Finset.Ico (M - h) (N + 1 - h) := by
        rw [Finset.inter_eq_right]
        intro n hn
        rw [Finset.mem_Ico] at hn ⊢
        omega
      rw [h2, ← sum_shift φ h (by omega) (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hpairs : ∑ p ∈ (Finset.range H) ×ˢ (Finset.range H),
      ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
        (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
          then e (φ (n + p.1)) else 0)
        * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
            then e (φ (n + p.2)) else 0)‖
      ≤ (H : ℝ) * ((N + 1 - M : ℕ) : ℝ)
        + 2 * ((H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range H) ×ˢ (Finset.range H)) (fun p => p.2 < p.1),
      ← Finset.sum_filter_add_sum_filter_not
      (((Finset.range H) ×ˢ (Finset.range H)).filter
        (fun p => ¬ p.2 < p.1)) (fun p => p.1 < p.2)]
    have hS1 : ∑ p ∈ ((Finset.range H) ×ˢ (Finset.range H)).filter
        (fun p => p.2 < p.1),
        ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
          (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
            then e (φ (n + p.1)) else 0)
          * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
              then e (φ (n + p.2)) else 0)‖
        ≤ (H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖ := by
      have he : ∀ p ∈ ((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => p.2 < p.1),
          ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
            (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
              then e (φ (n + p.1)) else 0)
            * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
                then e (φ (n + p.2)) else 0)‖
          = ‖∑ m ∈ Finset.Ico M (N + 1 - (p.1 - p.2)),
              e (φ (m + (p.1 - p.2)) - φ m)‖ := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range] at hp
        rw [weyl_offdiag hHM hMN hp.2 hp.1.1]
      rw [Finset.sum_congr rfl he]
      exact sum_offdiag_le
        (fun g => ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖)
        (fun g => norm_nonneg _)
    have hS2 : ∑ p ∈ ((((Finset.range H) ×ˢ (Finset.range H)).filter
        (fun p => ¬ p.2 < p.1)).filter (fun p => p.1 < p.2)),
        ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
          (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
            then e (φ (n + p.1)) else 0)
          * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
              then e (φ (n + p.2)) else 0)‖
        ≤ (H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖ := by
      have he : ∀ p ∈ (((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => ¬ p.2 < p.1)).filter (fun p => p.1 < p.2),
          ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
            (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
              then e (φ (n + p.1)) else 0)
            * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
                then e (φ (n + p.2)) else 0)‖
          = ‖∑ m ∈ Finset.Ico M (N + 1 - (p.2 - p.1)),
              e (φ (m + (p.2 - p.1)) - φ m)‖ := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range] at hp
        rw [norm_sum_mul_conj_comm, weyl_offdiag hHM hMN hp.2 hp.1.1.2]
      rw [Finset.sum_congr rfl he]
      have hswap : ∑ p ∈ (((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => ¬ p.2 < p.1)).filter (fun p => p.1 < p.2),
          ‖∑ m ∈ Finset.Ico M (N + 1 - (p.2 - p.1)),
            e (φ (m + (p.2 - p.1)) - φ m)‖
          = ∑ p ∈ ((Finset.range H) ×ˢ (Finset.range H)).filter
            (fun p => p.2 < p.1),
            ‖∑ m ∈ Finset.Ico M (N + 1 - (p.1 - p.2)),
              e (φ (m + (p.1 - p.2)) - φ m)‖ := by
        refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_filter,
            Finset.mem_product] at hp
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.2⟩
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
          simp only [Prod.fst_swap, Prod.snd_swap]
          have h21 := hp.2
          exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, hp.2⟩
        · intro p _
          exact Prod.swap_swap p
        · intro p _
          exact Prod.swap_swap p
        · intro p _
          rfl
      rw [hswap]
      exact sum_offdiag_le
        (fun g => ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖)
        (fun g => norm_nonneg _)
    have hS3 : ∑ p ∈ ((((Finset.range H) ×ˢ (Finset.range H)).filter
        (fun p => ¬ p.2 < p.1)).filter (fun p => ¬ p.1 < p.2)),
        ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
          (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
            then e (φ (n + p.1)) else 0)
          * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
              then e (φ (n + p.2)) else 0)‖
        ≤ (H : ℝ) * ((N + 1 - M : ℕ) : ℝ) := by
      have hbound : ∀ p ∈ (((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => ¬ p.2 < p.1)).filter (fun p => ¬ p.1 < p.2),
          ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
            (if n ∈ Finset.Ico (M - p.1) (N + 1 - p.1)
              then e (φ (n + p.1)) else 0)
            * (starRingEnd ℂ) (if n ∈ Finset.Ico (M - p.2) (N + 1 - p.2)
                then e (φ (n + p.2)) else 0)‖
          ≤ ((N + 1 - M : ℕ) : ℝ) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range] at hp
        have hpe : p.2 = p.1 := by omega
        rw [hpe]
        exact weyl_diag hHM hMN hp.1.1.1
      refine le_trans (Finset.sum_le_sum hbound) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hcard : ((((Finset.range H) ×ˢ (Finset.range H)).filter
          (fun p => ¬ p.2 < p.1)).filter (fun p => ¬ p.1 < p.2)).card
          ≤ H := by
        have hinj := Finset.card_le_card_of_injOn Prod.fst
          (s := (((Finset.range H) ×ˢ (Finset.range H)).filter
            (fun p => ¬ p.2 < p.1)).filter (fun p => ¬ p.1 < p.2))
          (t := Finset.range H) ?_ ?_
        · rw [Finset.card_range] at hinj
          exact hinj
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter,
            Finset.mem_product] at hp
          rw [Finset.mem_coe]
          exact hp.1.1.1
        · intro p hp q hq hpq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp hq
          have h5 : p.2 = p.1 := by omega
          have h6 : q.2 = q.1 := by omega
          refine Prod.ext hpq ?_
          rw [h5, h6, hpq]
      exact_mod_cast hcard
    linarith [hS1, hS2, hS3]
  have hcs := norm_sum_sq_le_card_mul (Finset.Ico (M - H + 1) (N + 1))
    (fun n => ∑ h ∈ Finset.range H,
      (if n ∈ Finset.Ico (M - h) (N + 1 - h) then e (φ (n + h)) else 0))
  have hex := sum_norm_sq_expand (Finset.Ico (M - H + 1) (N + 1))
    (Finset.range H)
    (fun n h => if n ∈ Finset.Ico (M - h) (N + 1 - h)
      then e (φ (n + h)) else 0)
  beta_reduce at hcs hex
  have hWcard : ((Finset.Ico (M - H + 1) (N + 1)).card : ℝ)
      = ((N + 1 - M : ℕ) : ℝ) + (H : ℝ) - 1 := by
    rw [Nat.card_Ico]
    have h8 : N + 1 - (M - H + 1) = (N + 1 - M) + H - 1 := by omega
    rw [h8]
    have h9 : (N + 1 - M) + H - 1 + 1 = (N + 1 - M) + H := by omega
    have h10 := congrArg (fun k : ℕ => (k : ℝ)) h9
    push_cast at h10
    linarith
  have hchain : (H : ℝ) ^ 2
      * ‖∑ n ∈ Finset.Ico M (N + 1), e (φ n)‖ ^ 2
      ≤ (((N + 1 - M : ℕ) : ℝ) + (H : ℝ) - 1)
        * ((H : ℝ) * ((N + 1 - M : ℕ) : ℝ)
          + 2 * ((H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖)) := by
    have h11 : (H : ℝ) ^ 2
        * ‖∑ n ∈ Finset.Ico M (N + 1), e (φ n)‖ ^ 2
        = ‖(H : ℂ) * ∑ n ∈ Finset.Ico M (N + 1), e (φ n)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [h11, hHS]
    calc ‖∑ n ∈ Finset.Ico (M - H + 1) (N + 1), ∑ h ∈ Finset.range H,
          (if n ∈ Finset.Ico (M - h) (N + 1 - h)
            then e (φ (n + h)) else 0)‖ ^ 2
        ≤ ((Finset.Ico (M - H + 1) (N + 1)).card : ℝ)
          * ∑ n ∈ Finset.Ico (M - H + 1) (N + 1),
            ‖∑ h ∈ Finset.range H,
              (if n ∈ Finset.Ico (M - h) (N + 1 - h)
                then e (φ (n + h)) else 0)‖ ^ 2 := hcs
      _ ≤ ((Finset.Ico (M - H + 1) (N + 1)).card : ℝ)
          * ((H : ℝ) * ((N + 1 - M : ℕ) : ℝ)
            + 2 * ((H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.Ico M (N + 1 - g),
                  e (φ (m + g) - φ m)‖)) := by
          refine mul_le_mul_of_nonneg_left (le_trans hex hpairs)
            (Nat.cast_nonneg _)
      _ = (((N + 1 - M : ℕ) : ℝ) + (H : ℝ) - 1)
          * ((H : ℝ) * ((N + 1 - M : ℕ) : ℝ)
            + 2 * ((H : ℝ) * ∑ g ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.Ico M (N + 1 - g),
                  e (φ (m + g) - φ m)‖)) := by
          rw [hWcard]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hFpos : (0 : ℝ) ≤ ∑ g ∈ Finset.Ico 1 H,
      ‖∑ m ∈ Finset.Ico M (N + 1 - g), e (φ (m + g) - φ m)‖ :=
    Finset.sum_nonneg fun g _ => norm_nonneg _
  have hLpos : (0 : ℝ) ≤ ((N + 1 - M : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  have hs0 : (0 : ℝ) ≤ ‖∑ n ∈ Finset.Ico M (N + 1), e (φ n)‖ ^ 2 := by
    positivity
  nlinarith [hchain, hHpos, hFpos, hLpos, hs0]
private theorem e_eq_fourierChar (x : ℝ) : e x = (𝐞 x : ℂ) := rfl
theorem norm_sum_Icc_sq_le_correlations {φ : ℕ → ℝ} {a b H : ℕ}
    (hH : 1 ≤ H) (hHa : H ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, (𝐞 (φ n) : ℂ)‖ ^ 2 ≤
      (((b + 1 - a : ℕ) : ℝ) + H) / H *
        (((b + 1 - a : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico a (b + 1 - j), (𝐞 (φ (n + j) - φ n) : ℂ)‖) := by
  simpa only [e_eq_fourierChar, Finset.Ico_add_one_right_eq_Icc] using
    weyl_differencing (φ := φ) hH hHa hab
theorem exists_dyadic_weighted_bound (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    {H : ℕ} (hH : 1 ≤ H) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ H ∧
      (∑ k ∈ Finset.Ico 1 H, C k) ≤ (Nat.log 2 H + 1 : ℕ) * ((j : ℝ) * C j) := by
  classical
  by_cases hH1 : H = 1
  · refine ⟨1, le_rfl, by omega, ?_⟩
    simp only [hH1, Finset.Ico_self, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (by simpa using hC 1)
  let J := Finset.Ico 1 H
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image J (fun k ↦ (k : ℝ) * C k)
    ⟨1, by simp [J]; omega⟩
  let M : ℝ := (j : ℝ) * C j
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (hC j)
  have hbin : ∀ k : ℕ, (∑ n ∈ J with Nat.log 2 n = k, C n) ≤ M := by
    intro k
    let B := J.filter (fun n ↦ Nat.log 2 n = k)
    have hB : B ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
      intro n hn
      obtain ⟨hnJ, hnlog⟩ := Finset.mem_filter.1 hn
      have hnpos : n ≠ 0 := by have := (Finset.mem_Ico.1 hnJ).1; omega
      rw [Finset.mem_Ico]
      constructor
      · simpa [hnlog] using Nat.pow_log_le_self 2 hnpos
      · simpa [hnlog] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hcard : (B.card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hc := Finset.card_le_card hB
      rw [Nat.card_Ico, pow_succ] at hc
      have hc' : B.card ≤ 2 ^ k := by omega
      exact_mod_cast hc'
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have hentry : ∀ n ∈ B, C n ≤ M / (2 : ℝ) ^ k := by
      intro n hn
      have hnJ := (Finset.mem_filter.1 hn).1
      have hlower : (2 : ℝ) ^ k ≤ n := by exact_mod_cast (Finset.mem_Ico.1 (hB hn)).1
      apply (le_div_iff₀ hpow).2
      calc
        C n * 2 ^ k ≤ (n : ℝ) * C n := by nlinarith [hC n]
        _ ≤ M := hmax n hnJ
    calc
      _ ≤ ∑ _n ∈ B, M / (2 : ℝ) ^ k := Finset.sum_le_sum hentry
      _ = (B.card : ℝ) * (M / (2 : ℝ) ^ k) := by simp
      _ ≤ (2 : ℝ) ^ k * (M / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hM hpow.le)
      _ = M := by field_simp
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := J) (t := Finset.range (Nat.log 2 H + 1)) (g := Nat.log 2)
    (fun n hn ↦ Finset.mem_range.2 (by
      exact Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ico.1 hn).2.le))) C
  refine ⟨j, (Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2.le, ?_⟩
  calc
    _ = ∑ k ∈ Finset.range (Nat.log 2 H + 1), ∑ n ∈ J with Nat.log 2 n = k, C n :=
      hfiber.symm
    _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 H + 1), M :=
      Finset.sum_le_sum fun k _ ↦ hbin k
    _ = _ := by simp [M]
end
end Expdb.VanDerCorput
end
end

/- ## Expdb.ExponentialSums.Differencing -/
section
section
open scoped FourierTransform
noncomputable section
namespace Expdb
def correlationSumAt (F : ℝ → ℝ) (T N : ℝ) (a b j : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico a (b + 1 - j),
    (𝐞 (T * (F (((n + j : ℕ) : ℝ) / N) - F ((n : ℝ) / N))) : ℂ)
theorem norm_exponentialSumAt_sq_le_correlations
    (F : ℝ → ℝ) (T : ℝ) {N : ℝ} {a b H : ℕ}
    (hN : 1 ≤ N) (hNa : N ≤ (a : ℝ)) (hbN : (b : ℝ) ≤ 2 * N)
    (hH : 1 ≤ H) (hHN : (H : ℝ) ≤ N) :
    ‖exponentialSumAt F T N a b‖ ^ 2 ≤
      6 * N / H * (N + ∑ j ∈ Finset.Ico 1 H, ‖correlationSumAt F T N a b j‖) := by
  by_cases hab : a ≤ b
  · have hHa : H ≤ a := by exact_mod_cast hHN.trans hNa
    have hraw := VanDerCorput.norm_sum_Icc_sq_le_correlations
      (φ := fun n ↦ T * F ((n : ℝ) / N)) hH hHa hab
    simp only [← mul_sub] at hraw
    change ‖exponentialSumAt F T N a b‖ ^ 2 ≤ _ at hraw
    let L : ℝ := ((b + 1 - a : ℕ) : ℝ)
    let C : ℝ := ∑ j ∈ Finset.Ico 1 H, ‖correlationSumAt F T N a b j‖
    have hL : L ≤ 2 * N := by
      dsimp [L]
      rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
      linarith
    have hL0 : 0 ≤ L := Nat.cast_nonneg _
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
    calc
      _ ≤ (L + H) / H * (L + 2 * C) := hraw
      _ ≤ (3 * N) / H * (2 * (N + C)) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (by linarith) hHpos.le
        · linarith
        · positivity
        · positivity
      _ = _ := by dsimp [C]; ring
  · rw [exponentialSumAt_of_lt (by omega : b < a), norm_zero, zero_pow (by decide)]
    positivity
theorem norm_correlationSumAt_eq_differencePhase
    (F : ℝ → ℝ) {σ T N : ℝ} {a b j : ℕ}
    (hσ : σ ≠ 0) (hN : N ≠ 0) (hj : j ≠ 0) (hNj : N - (j : ℝ) ≠ 0)
    (hja : j ≤ a) (hjb : 2 * j ≤ b) :
    ‖correlationSumAt F T N a b j‖ =
      ‖exponentialSumAt (differencePhase F σ ((j : ℝ) / N))
        (σ * T * (j : ℝ) / N) (N - j) (a - j) (b - 2 * j)‖ := by
  have hr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hmap : Finset.Ico a (b + 1 - j) =
      (Finset.Icc (a - j) (b - 2 * j)).map (addRightEmbedding j) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.map_add_right_Ico]
    congr 1 <;> omega
  have hphase : ∀ m : ℕ,
      T * (F (((m + j + j : ℕ) : ℝ) / N) - F (((m + j : ℕ) : ℝ) / N)) =
        -(σ * T * (j : ℝ) / N * differencePhase F σ ((j : ℝ) / N)
          ((m : ℝ) / (N - j))) := by
    intro m
    have hleft : (1 - (j : ℝ) / N) * ((m : ℝ) / (N - j)) + (j : ℝ) / N =
        ((m + j : ℕ) : ℝ) / N := by
      push_cast
      field_simp
    have hright : (1 - (j : ℝ) / N) * ((m : ℝ) / (N - j)) + 2 * ((j : ℝ) / N) =
        ((m + j + j : ℕ) : ℝ) / N := by
      push_cast
      field_simp
      ring
    unfold differencePhase
    rw [hleft, hright]
    field_simp
  unfold correlationSumAt exponentialSumAt oscillatory
  rw [hmap, Finset.sum_map]
  have hsum : (∑ m ∈ Finset.Icc (a - j) (b - 2 * j),
      (𝐞 (T * (F (((m + j + j : ℕ) : ℝ) / N) -
        F (((m + j : ℕ) : ℝ) / N))) : ℂ)) =
      starRingEnd ℂ (∑ m ∈ Finset.Icc (a - j) (b - 2 * j),
        (𝐞 (σ * T * (j : ℝ) / N * differencePhase F σ ((j : ℝ) / N)
          ((m : ℝ) / (N - j))) : ℂ)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hphase]
    simp
  simp only [addRightEmbedding_apply, hsum, RCLike.norm_conj]
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.AProcess -/
section
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Expdb
private theorem isPowerBounded_dyadic_range_count {H : VariableObject ℕ}
    {T : VariableObject ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hHT : IsPowerAsymptotic (fun i ↦ (H i : ℝ)) T h) :
    IsPowerBounded (fun i ↦ ((Nat.log 2 (H i) + 1 : ℕ) : ℝ)) T 0 := by
  have hupper := hHT.eventually_between (Eventually.of_forall hT) zero_lt_one
  have hpos : ∀ᶠ i in atTop, 1 ≤ (H i : ℝ) := by
    filter_upwards [hupper] with i hi
    have hpos : 0 < (H i : ℝ) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hT i)) _).trans_le hi.1
    have hnat : 0 < H i := by exact_mod_cast hpos
    exact_mod_cast hnat
  have hlog := isPowerBounded_log_of_le_const_rpow (C := 1) le_rfl
    (by linarith : 0 ≤ h + 1) hT hTunbounded hpos (by simpa using hupper.mono fun i hi ↦ hi.2)
  have hconst := isPowerBounded_const T 1
  have hb : IsPowerBounded (fun i ↦ 1 / Real.log 2 * Real.log (H i) + 1) T 0 := by
    simpa only [Pi.add_def, max_self] using (hlog.const_mul (1 / Real.log 2)).add hconst hT
  apply hb.of_norm_le
  filter_upwards [hpos] with i hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [Nat.cast_add, Nat.cast_one]
  have h := Real.natLog_le_logb (H i) 2
  simpa [Real.logb, div_eq_mul_inv, mul_comm] using add_le_add_right h 1
private theorem correlation_isPowerBounded
    {α h' σ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hh' : 0 ≤ h') (hh'α : h' < α)
    (hσ : 0 < σ) {N T : VariableObject ℝ}
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {a b j : VariableObject ℕ}
    (hN : ∀ i, 1 ≤ N i) (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hNT : IsPowerAsymptotic N T α)
    (hjT : IsPowerAsymptotic (fun i ↦ (j i : ℝ)) T h') (hj : ∀ i, 0 < j i)
    (hF : IsModelPhaseFunctionWith F σ)
    (hab : ∀ i, IsDyadicSubinterval (N i) (a i) (b i) ∧ a i ≤ b i) :
    IsPowerBounded (fun i ↦ correlationSumAt (F i) (T i) (N i) (a i) (b i) (j i)) T
      ((1 + h' - α) * exponentSumGrowthExponent (α / (1 + h' - α)).toNNReal) := by
  let J : VariableObject ℝ := fun i ↦ (j i : ℝ)
  let κ : ℝ := 1 + h' - α
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hNpos : ∀ i, 0 < N i := fun i ↦ zero_lt_one.trans_le (hN i)
  have hJpos : ∀ i, 0 < J i := fun i ↦ by dsimp [J]; exact_mod_cast hj i
  have hTtop := (VariableObject.isUnbounded_iff_tendsto_atTop
    (fun i ↦ zero_le_one.trans (hT i))).1 hTunbounded
  have hNtop := hNT.tendsto_atTop_of_pos hα hT hTunbounded
  have hratio : Tendsto (J / N) atTop (𝓝 0) :=
    (hjT.div hNT hT).tendsto_zero_of_neg (by linarith) hT hTunbounded
  let r : VariableObject ℝ := fun i ↦ min (J i / N i) (1 / 2)
  have hr : ∀ i, 0 < r i := fun i ↦ lt_min (div_pos (hJpos i) (hNpos i)) (by norm_num)
  have hr1 : ∀ i, r i < 1 := fun i ↦ (min_le_right _ _).trans_lt (by norm_num)
  have hrzero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using hratio.min (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)))
  have hsmall : ∀ᶠ i in atTop, J i / N i < 1 / 2 :=
    hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let G : VariableFunction (VariableObject.fixed ℝ) ℝ :=
    fun i ↦ differencePhase (F i) σ (r i)
  have hG : IsModelPhaseFunctionWith G (σ + 1) := hF.differencePhase hσ hr hr1 hrzero
  let M : VariableObject ℝ := N - J
  have hMN : Tendsto (M / N) atTop (𝓝 1) := by
    have heq : M / N = fun i ↦ 1 - J i / N i := by
      ext i
      dsimp [M]
      field_simp [(hNpos i).ne']
    rw [heq]
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
      atTop (𝓝 1)).sub hratio
  have hMT : IsPowerAsymptotic M T α := by
    have hprod := (isPowerAsymptotic_zero_of_tendsto_one hMN hT hTunbounded).mul hNT hT
    convert hprod using 1
    · ext i
      dsimp
      field_simp [(hNpos i).ne']
    · simp
  let S : VariableObject ℝ := fun i ↦ σ * T i * J i / N i
  have hσT : IsPowerAsymptotic (fun _ : ℕ ↦ σ) T 0 :=
    isPowerAsymptotic_zero_of_tendsto_pos hσ tendsto_const_nhds hT hTunbounded
  have hST : IsPowerAsymptotic S T κ := by
    change IsPowerAsymptotic (((fun _ : ℕ ↦ σ) * T * (fun i ↦ (j i : ℝ))) / N) T κ
    simpa [κ] using
      ((hσT.mul (isPowerAsymptotic_self T) hT).mul hjT hT).div hNT hT
  have hStop : Tendsto S atTop atTop := hST.tendsto_atTop_of_pos hκ hT hTunbounded
  have hMS : IsPowerAsymptotic M S (α / κ) := hMT.change_base hST hκ hT
  have hακ : 0 ≤ α / κ := (div_pos hα hκ).le
  have hindices : ∀ᶠ i in atTop, j i ≤ a i ∧ 2 * j i ≤ b i := by
    filter_upwards [hsmall] with i hi
    have hjN : 2 * J i < N i := by
      have := (div_lt_iff₀ (hNpos i)).1 hi
      linarith
    have hja : j i ≤ a i := by
      have : J i ≤ (a i : ℝ) := by linarith [hJpos i, (hab i).1.1]
      dsimp [J] at this
      exact_mod_cast this
    have hjb : 2 * j i ≤ b i := by
      have : 2 * J i ≤ (b i : ℝ) := hjN.le.trans
        ((hab i).1.1.trans (by exact_mod_cast (hab i).2))
      dsimp [J] at this
      exact_mod_cast this
    exact ⟨hja, hjb⟩
  have hsetup : ∀ᶠ i in atTop, 1 ≤ M i ∧ 1 ≤ S i ∧
      M i ≤ ((a i - j i : ℕ) : ℝ) ∧ ((b i - 2 * j i : ℕ) : ℝ) ≤ 2 * M i := by
    filter_upwards [hindices, hsmall, hNtop.eventually (eventually_ge_atTop 2),
      hStop.eventually (eventually_ge_atTop 1)] with i hiIndices hi hiN hiS
    have hjN : 2 * J i < N i := by
      have := (div_lt_iff₀ (hNpos i)).1 hi
      linarith
    have hja := hiIndices.1
    have hjb := hiIndices.2
    dsimp [M]
    rw [Nat.cast_sub hja, Nat.cast_sub hjb, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith, hiS, by linarith [(hab i).1.1], by linarith [(hab i).1.2]⟩
  have hbound := IsExponentSumBound.isPowerBounded_of_eventually_setup
    (isExponentSumBound_exponentSumGrowthExponent (α / κ).toNNReal)
    (by linarith : 0 < σ + 1) hStop
    (by simpa [Real.coe_toNNReal _ hακ] using hMS) hG hsetup
  have hbase := hbound.change_base hST hT
  obtain ⟨e, he, hO⟩ := hbase
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  refine ⟨e, he, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [hC.bound, hsmall, hsetup, hindices] with i hiO hiSmall hiSetup hiIndices
  have hja := hiIndices.1
  have hjb := hiIndices.2
  have heq := norm_correlationSumAt_eq_differencePhase (F i) (T := T i) hσ.ne' (hNpos i).ne'
    (hj i).ne' (by dsimp [M] at hiSetup; linarith [hiSetup.1] : N i - (j i : ℝ) ≠ 0)
    hja hjb
  rw [heq]
  have hrEq : r i = J i / N i := min_eq_left hiSmall.le
  simpa [exponentialSum_apply, G, hrEq, S, M, J] using hiO
private theorem weighted_correlation_isPowerBounded
    {α h σ γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hh : 0 < h) (hhα : h < α)
    (hσ : 0 < σ) {N T : VariableObject ℝ}
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ} {a b j H : VariableObject ℕ}
    (hN : ∀ i, 1 ≤ N i) (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hNT : IsPowerAsymptotic N T α)
    (hHT : IsPowerAsymptotic (fun i ↦ (H i : ℝ)) T h)
    (hj : ∀ i, 0 < j i) (hjH : ∀ i, j i ≤ H i)
    (hF : IsModelPhaseFunctionWith F σ)
    (hab : ∀ i, IsDyadicSubinterval (N i) (a i) (b i) ∧ a i ≤ b i)
    (hγ : ∀ h' ∈ Set.Icc 0 h,
      h' + (1 + h' - α) * exponentSumGrowthExponent (α / (1 + h' - α)).toNNReal ≤ γ) :
    IsPowerBounded (fun i ↦ (j i : ℝ) *
      ‖correlationSumAt (F i) (T i) (N i) (a i) (b i) (j i)‖) T γ := by
  apply isPowerBounded_of_subsequences hT hTunbounded
  intro φ hφ
  have hTφ : ∀ i, 1 ≤ T (φ i) := fun i ↦ hT _
  have hTtop := (VariableObject.isUnbounded_iff_tendsto_atTop
    (fun i ↦ zero_le_one.trans (hT i))).1 hTunbounded
  have hTgt : ∀ᶠ i in atTop, 1 < T (φ i) :=
    (hTtop.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 1)
  have hlogH := (hHT.comp_tendsto hφ.tendsto_atTop).tendsto_logb hTgt
  let e : ℕ → ℝ := fun i ↦ Real.logb (T (φ i)) (j (φ i))
  have hcompact : ∀ᶠ i in atTop, e i ∈ Set.Icc 0 (h + 1) := by
    filter_upwards [hTgt, hlogH.eventually (gt_mem_nhds (by linarith : h < h + 1))]
      with i hiT hiH
    have hjpos : (0 : ℝ) < j (φ i) := by exact_mod_cast hj _
    have hlogle : e i ≤ Real.logb (T (φ i)) (H (φ i)) :=
      Real.logb_le_logb_of_le hiT hjpos (by exact_mod_cast hjH _)
    refine ⟨?_, hlogle.trans hiH.le⟩
    exact Real.logb_nonneg hiT (by exact_mod_cast hj _)
  obtain ⟨h', hh'mem, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq' hcompact.frequently
  have hTgt' := hψ.tendsto_atTop.eventually hTgt
  have hh'h : h' ≤ h := by
    apply le_of_tendsto_of_tendsto he (hlogH.comp hψ.tendsto_atTop)
    filter_upwards [hTgt'] with i hi
    change Real.logb (T (φ (ψ i))) (j (φ (ψ i))) ≤
      Real.logb (T (φ (ψ i))) (H (φ (ψ i)))
    exact Real.logb_le_logb_of_le hi (by exact_mod_cast hj (φ (ψ i)))
      (by exact_mod_cast hjH (φ (ψ i)))
  have hjpower : IsPowerAsymptotic (fun i ↦ (j (φ (ψ i)) : ℝ))
      (fun i ↦ T (φ (ψ i))) h' :=
    isPowerAsymptotic_of_logb_tendsto hTgt'
      (Filter.Eventually.of_forall fun i ↦ by exact_mod_cast hj (φ (ψ i))) he
  have hT' : ∀ i, 1 ≤ T (φ (ψ i)) := fun i ↦ hT _
  have hT'unbounded : VariableObject.IsUnbounded (fun i ↦ T (φ (ψ i))) :=
    (VariableObject.isUnbounded_iff_tendsto_atTop
      (fun i ↦ zero_le_one.trans (hT' i))).2
      ((hTtop.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
  have hcorrelation := correlation_isPowerBounded hα hα1 hh'mem.1
    (hh'h.trans_lt hhα) hσ (fun i ↦ hN _) hT' hT'unbounded
    ((hNT.comp_tendsto hφ.tendsto_atTop).comp_tendsto hψ.tendsto_atTop)
    hjpower (fun i ↦ hj _) ((hF.comp_tendsto hφ.tendsto_atTop).comp_tendsto hψ.tendsto_atTop)
    (fun i ↦ hab _)
  refine ⟨ψ, hψ, ?_⟩
  exact (hjpower.isPowerBounded.mul hcorrelation.norm hT').mono
    (Filter.Eventually.of_forall hT') (hγ h' ⟨hh'mem.1, hh'h⟩)
private theorem exponentialSum_A_bound
    {α h B σ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hh : 0 < h) (hhα : h < α)
    (hσ : 0 < σ) (hdiag : 2 * α - h ≤ 2 * B)
    (hcorr : ∀ h' ∈ Set.Icc (2 * α - 1) h,
      (1 + h' - α) * exponentSumGrowthExponent (α / (1 + h' - α)).toNNReal + h' ≤
        2 * B - α + h)
    {N T : VariableObject ℝ} {F : VariableFunction (VariableObject.fixed ℝ) ℝ}
    {a b : VariableObject ℕ}
    (hN : ∀ i, 1 ≤ N i) (hT : ∀ i, 1 ≤ T i) (hTunbounded : T.IsUnbounded)
    (hNT : IsPowerAsymptotic N T α) (hF : IsModelPhaseFunctionWith F σ)
    (hab : ∀ i, IsDyadicSubinterval (N i) (a i) (b i) ∧ a i ≤ b i) :
    IsPowerBounded (exponentialSum F T N a b) T B := by
  let H := floorRpow T h
  have hHpos : ∀ i, 0 < H i := floorRpow_pos T h
  have hHT := isPowerAsymptotic_floorRpow hh hT hTunbounded
  have hHNzero := (hHT.div hNT hT).tendsto_zero_of_neg (by linarith) hT hTunbounded
  have hHN : ∀ᶠ i in atTop, (H i : ℝ) ≤ N i := by
    have hsmall := hHNzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hsmall] with i hi
    exact ((div_lt_one (zero_lt_one.trans_le (hN i))).1 hi).le
  have hselect := fun i ↦ VanDerCorput.exists_dyadic_weighted_bound
    (fun j ↦ ‖correlationSumAt (F i) (T i) (N i) (a i) (b i) j‖)
    (fun j ↦ norm_nonneg _) (Nat.one_le_iff_ne_zero.2 (hHpos i).ne')
  choose j hj hjH hdyadic using hselect
  let γ : ℝ := 2 * B - α + h
  have hγ : α ≤ γ := by dsimp [γ]; linarith
  have hγbound : ∀ h' ∈ Set.Icc 0 h,
      h' + (1 + h' - α) * exponentSumGrowthExponent (α / (1 + h' - α)).toNNReal ≤ γ := by
    intro h' hh'
    by_cases hlarge : 2 * α - 1 ≤ h'
    · simpa [γ, add_comm] using hcorr h' ⟨hlarge, hh'.2⟩
    · have hκ : 0 < 1 + h' - α := by linarith [hh'.1]
      have hxpos : 0 ≤ α / (1 + h' - α) := (div_pos hα hκ).le
      have hxgt : (1 : ℝ≥0) < (α / (1 + h' - α)).toNNReal := by
        change (1 : ℝ) < ((α / (1 + h' - α)).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ hxpos]
        apply (lt_div_iff₀ hκ).2
        linarith
      rw [exponentSumGrowthExponent_eq_sub_one hxgt, Real.coe_toNNReal _ hxpos]
      have heq : h' + (1 + h' - α) * (α / (1 + h' - α) - 1) = 2 * α - 1 := by
        field_simp
        ring
      rw [heq]
      linarith
  let W : VariableObject ℝ := fun i ↦ (j i : ℝ) *
    ‖correlationSumAt (F i) (T i) (N i) (a i) (b i) (j i)‖
  have hW : IsPowerBounded W T γ := weighted_correlation_isPowerBounded hα hα1 hh hhα hσ
    hN hT hTunbounded hNT hHT (fun i ↦ lt_of_lt_of_le Nat.zero_lt_one (hj i)) hjH hF hab hγbound
  let K : VariableObject ℝ := fun i ↦ ((Nat.log 2 (H i) + 1 : ℕ) : ℝ)
  have hK : IsPowerBounded K T 0 := isPowerBounded_dyadic_range_count hh.le hT hTunbounded hHT
  have hKW : IsPowerBounded (K * W) T γ := by simpa using hK.mul hW hT
  have hsum : IsPowerBounded (N + K * W) T γ := by
    simpa [max_eq_right hγ] using hNT.isPowerBounded.add hKW hT
  have hratio : IsPowerAsymptotic (N / fun i ↦ (H i : ℝ)) T (α - h) := hNT.div hHT hT
  have hout := hratio.isPowerBounded.mul hsum hT
  let Y : VariableObject ℝ := fun i ↦ 6 * N i / H i * (N i + K i * W i)
  have hY : IsPowerBounded Y T (2 * B) := by
    convert hout.const_mul 6 using 1
    · ext i
      dsimp [Y]
      ring
    · dsimp [γ]
      ring
  have hsq : IsPowerBounded (fun i ↦ ‖exponentialSum F T N a b i‖ ^ 2) T (2 * B) := by
    apply hY.of_norm_le
    filter_upwards [hHN] with i hi
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 6 * N i / H i * (N i +
          ∑ k ∈ Finset.Ico 1 (H i), ‖correlationSumAt (F i) (T i) (N i) (a i) (b i) k‖) :=
        norm_exponentialSumAt_sq_le_correlations (F i) (T i) (hN i) (hab i).1.1
          (hab i).1.2 (hj i |>.trans (hjH i)) hi
      _ ≤ Y i := by
        dsimp [Y, K, W]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hdyadic i))
          (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hN i)))
            (Nat.cast_nonneg _))
  exact hsq.of_norm_sq hT hTunbounded
theorem isExponentSumBound_of_vanDerCorputA {α : ℝ≥0} {h B : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hh : 0 < h) (hhα : h < (α : ℝ))
    (hdiag : 2 * (α : ℝ) - h ≤ 2 * B)
    (hcorr : ∀ h' ∈ Set.Icc (2 * (α : ℝ) - 1) h,
      (1 + h' - α) * exponentSumGrowthExponent ((α : ℝ) / (1 + h' - α)).toNNReal + h' ≤
        2 * B - α + h) : IsExponentSumBound α B := by
  intro N T F a b hN hT hTunbounded hNT hF hab
  obtain ⟨σ, hσ, hFσ⟩ := hF.exists_with
  let a' : VariableObject ℕ := fun i ↦ if a i ≤ b i then a i else ⌈N i⌉₊
  let b' : VariableObject ℕ := fun i ↦ if a i ≤ b i then b i else ⌈N i⌉₊
  have hab' : ∀ i, IsDyadicSubinterval (N i) (a' i) (b' i) ∧ a' i ≤ b' i := by
    intro i
    dsimp [a', b']
    split_ifs with hi
    · exact ⟨hab i, hi⟩
    · refine ⟨⟨Nat.le_ceil _, ?_⟩, le_rfl⟩
      exact (Nat.ceil_lt_add_one (zero_le_one.trans (hN i))).le.trans (by linarith [hN i])
  have hbound := exponentialSum_A_bound (by exact_mod_cast hα) (by exact_mod_cast hα1)
    hh hhα hσ hdiag hcorr hN hT hTunbounded hNT hFσ hab'
  obtain ⟨e, he, hO⟩ := hbound
  refine ⟨e, he, (Asymptotics.IsBigO.of_bound 1 ?_).trans hO⟩
  filter_upwards [] with i
  by_cases hi : a i ≤ b i
  · simp [exponentialSum, a', b', hi]
  · simp [exponentialSum, a', b', hi, exponentialSumAt_of_lt (by omega : b i < a i)]
end Expdb
end
end
end

/- ## Expdb.Mathlib.FourierCompletion -/
section
section
open scoped FourierTransform
noncomputable section
namespace Expdb
private def intervalCoefficient (q a b j : ℕ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ n ∈ Finset.Icc a b, (𝐞 ((j : ℝ) * n / q) : ℂ)
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ExponentSumGrowthBounds -/
section
section
open Filter Topology
open scoped FourierTransform NNReal
noncomputable section
namespace Expdb
def exponentSumGrowthExponentReal (α : ℝ) : ℝ :=
  exponentSumGrowthExponent α.toNNReal
@[simp] theorem exponentSumGrowthExponentReal_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    exponentSumGrowthExponentReal α = exponentSumGrowthExponent ⟨α, hα⟩ := by
  unfold exponentSumGrowthExponentReal
  apply congrArg exponentSumGrowthExponent
  apply NNReal.eq
  rw [Real.coe_toNNReal _ hα]
  rfl
theorem vanDerCorputA_exponentSumGrowthExponent
    (α : ℝ≥0) (h : ℝ) (hα : α ≤ 2 / 3) (hh : 0 ≤ h) :
    2 * exponentSumGrowthExponent α ≤
      max (max (2 * (α : ℝ) - h) (2 * h))
        ((α : ℝ) - h + sSup
          ((fun h' : ℝ ↦
            (h' + 1 - α) *
                exponentSumGrowthExponentReal ((α : ℝ) / (h' + 1 - α)) + h') ''
            Set.Icc (2 * (α : ℝ) - 1) h)) := by
  let g : ℝ → ℝ := fun h' ↦ (h' + 1 - α) *
    exponentSumGrowthExponentReal ((α : ℝ) / (h' + 1 - α)) + h'
  let R : ℝ := max (max (2 * (α : ℝ) - h) (2 * h))
    ((α : ℝ) - h + sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h))
  change 2 * exponentSumGrowthExponent α ≤ R
  have hself := exponentSumGrowthExponent_le_self α
  have hdiag : 2 * (α : ℝ) - h ≤ R :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hhR : 2 * h ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  by_cases hαh : (α : ℝ) ≤ h
  · linarith
  by_cases hhzero : h = 0
  · rw [hhzero] at hdiag
    linarith
  have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hhzero)
  have hhα : h < (α : ℝ) := lt_of_not_ge hαh
  have hαpos : 0 < (α : ℝ) := hhpos.trans hhα
  have hαR : (α : ℝ) ≤ 2 / 3 := by exact_mod_cast hα
  have hα1 : (α : ℝ) < 1 := by linarith
  have hbounded : BddAbove (g '' Set.Icc (2 * (α : ℝ) - 1) h) := by
    refine ⟨(α : ℝ) + h, ?_⟩
    rintro y ⟨h', hh', rfl⟩
    have hκ : 0 < h' + 1 - (α : ℝ) := by linarith [hh'.1]
    have hx : 0 ≤ (α : ℝ) / (h' + 1 - α) := (div_pos hαpos hκ).le
    have hβ := exponentSumGrowthExponent_le_self ((α : ℝ) / (h' + 1 - α)).toNNReal
    rw [Real.coe_toNNReal _ hx] at hβ
    have hproduct := mul_le_mul_of_nonneg_left hβ hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at hproduct
    dsimp [g, exponentSumGrowthExponentReal]
    linarith [hh'.2]
  have hthird : (α : ℝ) - h + sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h) ≤ R :=
    le_max_right _ _
  have hbound : IsExponentSumBound α (R / 2) := by
    apply isExponentSumBound_of_vanDerCorputA
      (by exact_mod_cast hαpos) (by exact_mod_cast hα1) hhpos hhα
    · linarith
    · intro h' hh'
      have hg : g h' ≤ sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h) :=
        le_csSup hbounded ⟨h', hh', rfl⟩
      have heq : (1 + h' - α) *
          exponentSumGrowthExponent ((α : ℝ) / (1 + h' - α)).toNNReal + h' = g h' := by
        simp only [g, exponentSumGrowthExponentReal, add_comm 1 h']
      rw [heq]
      linarith
  have hβ := exponentSumGrowthExponent_le_iff.mpr hbound
  linarith
private theorem exponentSumGrowthExponent_le_half {α : ℝ≥0} (hαone : α ≤ 1) :
    exponentSumGrowthExponent α ≤ 1 / 2 := by
  have hinterior (α : ℝ≥0) (hα1 : α < 1) :
      exponentSumGrowthExponent α ≤ 1 / 2 := by
    by_cases hsmall : (α : ℝ) ≤ 1 / 2
    · exact (exponentSumGrowthExponent_le_self α).trans hsmall
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := min ε ((2 * (α : ℝ) - 1) / 4)
    have hδ : 0 < δ := lt_min hε (by linarith)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδsmall : δ ≤ (2 * (α : ℝ) - 1) / 4 := min_le_right _ _
    let h : ℝ := 2 * α - 1 - 2 * δ
    have hh : 0 < h := by dsimp [h]; linarith
    have hhα : h < (α : ℝ) := by
      dsimp [h]
      have : (α : ℝ) < 1 := by exact_mod_cast hα1
      linarith
    have hbound : IsExponentSumBound α (1 / 2 + δ) := by
      apply isExponentSumBound_of_vanDerCorputA
        (by change (0 : ℝ) < α; linarith) hα1 hh hhα
      · dsimp [h]; linarith
      · intro h' hh'
        dsimp [h] at hh'
        linarith [hh'.1, hh'.2]
    have hβ := exponentSumGrowthExponent_le_iff.mpr hbound
    linarith
  rcases lt_or_eq_of_le hαone with hlt | rfl
  · exact hinterior α hlt
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδsmall : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let x : ℝ≥0 := ⟨1 - δ, by linarith⟩
  have hxlt : x < 1 := by change 1 - δ < 1; linarith
  have hxhalf := hinterior x hxlt
  have htransfer := exponentSumGrowthExponent_le_add_sub (le_of_lt hxlt)
  change exponentSumGrowthExponent 1 ≤ exponentSumGrowthExponent x + 1 - (1 - δ)
    at htransfer
  linarith
theorem exponentSumGrowthExponent_le_vanDerCorput_of_le_one
    (α : ℝ≥0) (k : ℕ) (hk : 2 ≤ k) (hαone : α ≤ 1) :
    exponentSumGrowthExponent α ≤
      (α : ℝ) + (1 - k * (α : ℝ)) / ((2 : ℝ) ^ k - 2) := by
  induction k, hk using Nat.le_induction generalizing α with
  | base =>
    have h := exponentSumGrowthExponent_le_half hαone
    norm_num
    linarith
  | succ k hk ih =>
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hq : (2 : ℝ) * k ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.mul_le_pow (by decide : 2 ≠ 1) k
    have hqpos : 0 < (2 : ℝ) ^ k - 2 := by linarith
    have hqone : 0 < (2 : ℝ) ^ k - 1 := by linarith
    have hαreal : (α : ℝ) ≤ 1 := by exact_mod_cast hαone
    rw [pow_succ]
    push_cast
    by_cases hsmall : ((k : ℝ) + 1) * α ≤ 1
    · exact (exponentSumGrowthExponent_le_self α).trans
        (le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith)))
    by_cases heq : α = 1
    · subst α
      have hb := exponentSumGrowthExponent_le_half (le_refl (1 : ℝ≥0))
      have htarget : (1 / 2 : ℝ) ≤
          1 + (1 - ((k : ℝ) + 1) * 1) / ((2 : ℝ) ^ k * 2 - 2) := by
        have ht : (1 / 2 : ℝ) - 1 ≤
            (1 - ((k : ℝ) + 1) * 1) / ((2 : ℝ) ^ k * 2 - 2) := by
          apply (le_div_iff₀ (by linarith)).2
          nlinarith
        linarith
      exact hb.trans (by simpa using htarget)
    have hαlt : α < 1 := lt_of_le_of_ne hαone heq
    have hαpos : 0 < α := by
      change (0 : ℝ) < α
      nlinarith [α.coe_nonneg]
    let h : ℝ := (((k : ℝ) + 1) * α - 1) / ((2 : ℝ) ^ k - 1)
    have hh : 0 < h := div_pos (by linarith) hqone
    have hhα : h < (α : ℝ) := by
      apply (div_lt_iff₀ hqone).2
      have : (α : ℝ) < 1 := by exact_mod_cast hαlt
      nlinarith
    apply exponentSumGrowthExponent_le_iff.mpr
    apply isExponentSumBound_of_vanDerCorputA hαpos hαlt hh hhα
    · dsimp [h]
      field_simp
      nlinarith
    · intro s hs
      let w : ℝ := 1 + s - α
      have hwα : (α : ℝ) ≤ w := by dsimp [w]; linarith [hs.1]
      have hw : 0 < w := lt_of_lt_of_le (by exact_mod_cast hαpos) hwα
      have hx : 0 ≤ (α : ℝ) / w := div_nonneg α.coe_nonneg hw.le
      have hxone : ((α : ℝ) / w).toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx, NNReal.coe_one]
        exact (div_le_one hw).2 hwα
      have hb := ih ((α : ℝ) / w).toNNReal hxone
      rw [Real.coe_toNNReal _ hx] at hb
      have hmul := add_le_add (mul_le_mul_of_nonneg_left hb hw.le) (le_refl s)
      change w * exponentSumGrowthExponent ((α : ℝ) / w).toNNReal + s ≤ _
      have halg : w * ((α : ℝ) / w + (1 - k * ((α : ℝ) / w)) / ((2 : ℝ) ^ k - 2)) + s =
          (α : ℝ) + (1 - ((k : ℝ) + 1) * α + s) / ((2 : ℝ) ^ k - 2) + s := by
        have hwne : 1 + s - (α : ℝ) ≠ 0 := hw.ne'
        dsimp [w]
        field_simp [hwne, hqpos.ne']
        ring
      rw [halg] at hmul
      have hmono : (α : ℝ) + (1 - ((k : ℝ) + 1) * α + s) /
          ((2 : ℝ) ^ k - 2) + s ≤
          (α : ℝ) + (1 - ((k : ℝ) + 1) * α + h) /
          ((2 : ℝ) ^ k - 2) + h := by
        apply add_le_add ?_ hs.2
        apply add_le_add le_rfl
        exact (div_le_div_iff_of_pos_right hqpos).2 (by linarith [hs.2])
      have hend : (α : ℝ) + (1 - ((k : ℝ) + 1) * α + h) /
          ((2 : ℝ) ^ k - 2) + h =
          2 * ((α : ℝ) + (1 - ((k : ℝ) + 1) * α) /
            ((2 : ℝ) ^ k * 2 - 2)) - α + h := by
        dsimp [h]
        field_simp
        ring
      exact hmul.trans (hmono.trans_eq hend)
theorem exponentSumGrowthExponent_le_vanDerCorput
    (α : ℝ≥0) (k : ℕ) (hk : 2 ≤ k) (hα : 0 < α) :
    exponentSumGrowthExponent α ≤
      max ((α : ℝ) + (1 - k * (α : ℝ)) / ((2 : ℝ) ^ k - 2))
        ((1 - 2 ^ (2 - (k : ℤ))) * (α : ℝ) -
          (1 - k * (α : ℝ)) / ((2 : ℝ) ^ k - 2)) := by
  by_cases hαone : α ≤ 1
  · exact (exponentSumGrowthExponent_le_vanDerCorput_of_le_one α k hk hαone).trans
      (le_max_left _ _)
  have hαgt : 1 < α := lt_of_not_ge hαone
  rw [exponentSumGrowthExponent_eq_sub_one hαgt]
  apply le_max_of_le_right
  rcases eq_or_lt_of_le hk with rfl | hkgt
  · norm_num
    linarith
  rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hkgt'
  · norm_num
    linarith
  have hkfour : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hq : (2 : ℝ) * k ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.mul_le_pow (by decide : 2 ≠ 1) k
  have hqpos : 0 < (2 : ℝ) ^ k := by positivity
  have hd : 0 < (2 : ℝ) ^ k - 2 := by linarith
  have hz : (2 : ℝ) ^ (2 - (k : ℤ)) = 4 / (2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num
  rw [hz]
  have hr : 4 / (2 : ℝ) ^ k ≤ (k : ℝ) / ((2 : ℝ) ^ k - 2) := by
    apply (div_le_div_iff₀ hqpos hd).2
    nlinarith
  have hconst : 1 / ((2 : ℝ) ^ k - 2) ≤ 1 := by
    apply (div_le_one hd).2
    linarith
  have hm := mul_le_mul_of_nonneg_right hr (by exact_mod_cast hα.le : (0 : ℝ) ≤ α)
  have halg : (1 - 4 / (2 : ℝ) ^ k) * (α : ℝ) -
      (1 - k * (α : ℝ)) / ((2 : ℝ) ^ k - 2) =
      (α : ℝ) + ((k : ℝ) / ((2 : ℝ) ^ k - 2) - 4 / (2 : ℝ) ^ k) * α -
        1 / ((2 : ℝ) ^ k - 2) := by ring
  rw [halg]
  nlinarith
@[simp] theorem exponentSumGrowthExponent_one :
    exponentSumGrowthExponent 1 = 1 / 2 := by
  apply le_antisymm
  · have h := exponentSumGrowthExponent_le_vanDerCorput 1 2 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · exact (exponentSumGrowthExponent_mem_Icc (α := 1) (by norm_num)).1
abbrev BProcessPrinciple : Prop :=
  ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∀ {B : ℝ},
    IsExponentSumBound (1 - α) B → IsExponentSumBound α ((α : ℝ) - 1/2 + B)
theorem exponentSumGrowthExponent_reflection (reflect : BProcessPrinciple)
    (α : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    exponentSumGrowthExponent (1 - α) =
      1 / 2 - (α : ℝ) + exponentSumGrowthExponent α := by
  have hsub : ((1 - α : ℝ≥0) : ℝ) = 1 - α := by rw [NNReal.coe_sub hα'.le, NNReal.coe_one]
  apply le_antisymm
  ·
    have h := reflect (α := 1 - α) (tsub_pos_of_lt hα')
      (tsub_lt_self one_pos hα) (B := exponentSumGrowthExponent α)
      (by rw [tsub_tsub_cancel_of_le hα'.le]
          exact isExponentSumBound_exponentSumGrowthExponent α)
    rw [hsub] at h
    refine (exponentSumGrowthExponent_le_iff.mpr h).trans (le_of_eq ?_)
    · ring
  ·
    have h := reflect hα hα'
      (isExponentSumBound_exponentSumGrowthExponent (1 - α))
    have := exponentSumGrowthExponent_le_iff.mpr h
    linarith
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ExponentPairs -/
section
section
open Filter Topology
open scoped FourierTransform NNReal
noncomputable section
namespace Expdb
def IsExponentPairBound (k l : ℝ) : Prop :=
  ∀ (N T : VariableObject ℝ)
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (a b : VariableObject ℕ),
    (∀ i, 1 ≤ N i) →
    (∀ i, N i ≤ T i) →
    IsModelPhaseFunction F →
    (∀ i, IsDyadicSubinterval (N i) (a i) (b i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ k' l' : VariableObject ℝ,
          Expdb.IsEqUpToInfinitesimal (k') (VariableObject.fixed k) ∧ Expdb.IsEqUpToInfinitesimal (l') (VariableObject.fixed l) ∧
          Asymptotics.IsBigO atTop
            (fun j ↦ exponentialSum F T N a b (φ (ψ j)))
            (fun j ↦ (T (φ (ψ j)) / N (φ (ψ j))) ^ k' j * N (φ (ψ j)) ^ l' j)
def IsExponentPair (k l : ℝ) : Prop :=
  (0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l ≤ 1) ∧ IsExponentPairBound k l
theorem IsExponentPair.k_nonneg {k l : ℝ} (h : IsExponentPair k l) : 0 ≤ k := h.1.1
theorem IsExponentPair.half_le_l {k l : ℝ} (h : IsExponentPair k l) : 1 / 2 ≤ l := h.1.2.2.1
theorem IsExponentPair.bound {k l : ℝ} (h : IsExponentPair k l) : IsExponentPairBound k l :=
  h.2
theorem IsModelPhaseFunction.comp_strictMono
    {F : VariableFunction (VariableObject.fixed ℝ) ℝ}
    (hF : IsModelPhaseFunction F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsModelPhaseFunction (fun i ↦ F (φ i)) := by
  classical
  obtain ⟨hphase, σ, hσ, herror⟩ := hF
  refine ⟨fun i ↦ hphase (φ i), σ, hσ, ?_⟩
  intro p y
  set x : ∀ i, (VariableObject.fixed phaseInterval) i := fun j ↦
    if h : ∃ i, φ i = j then y h.choose
      else ⟨1, by simp [phaseInterval]⟩ with hxdef
  have hx : ∀ i, x (φ i) = y i := by
    intro i
    have h : ∃ i', φ i' = φ i := ⟨i, rfl⟩
    simp only [hxdef, dif_pos h]
    congr 1
    exact hφ.injective h.choose_spec
  have hlimit := (herror p x).comp hφ.tendsto_atTop
  refine hlimit.congr fun i ↦ ?_
  simp only [Function.comp_apply, hx i]
  rfl
theorem norm_exponentialSum_le_three_mul
    (F : VariableFunction (VariableObject.fixed ℝ) ℝ)
    (T N : VariableObject ℝ) (a b : VariableObject ℕ)
    (hN : ∀ i, 1 ≤ N i)
    (hab : ∀ i, IsDyadicSubinterval (N i) (a i) (b i))
    (i : ℕ) :
    ‖exponentialSum F T N a b i‖ ≤ 3 * N i := by
  have h := norm_exponentialSumAt_le_add_one (F i) (T i) (N i) (a i) (b i)
  have h2 := (hab i).2
  have h3 := hN i
  simpa [exponentialSum] using h.trans (by linarith)
private theorem exponentPairMajorant_shift (N T k l δ : ℝ) (hN : 0 < N) (hT : 0 < T) :
    (T / N) ^ (k + δ) * N ^ (l + δ) =
      ((T / N) ^ k * N ^ l) * T ^ δ := by
  rw [Real.rpow_add (div_pos hT hN), Real.rpow_add hN]
  calc
    (T / N) ^ k * (T / N) ^ δ * (N ^ l * N ^ δ) =
        ((T / N) ^ k * N ^ l) * ((T / N) ^ δ * N ^ δ) := by ring
    _ = ((T / N) ^ k * N ^ l) * T ^ δ := by
      rw [← Real.mul_rpow (div_pos hT hN).le hN.le, div_mul_cancel₀ T hN.ne']
private theorem exponentPairBound_isBigO
    (S : VariableObject ℂ) (N T : VariableObject ℝ) (k l : ℝ)
    (hN : ∀ i, 1 ≤ N i) (hNT : ∀ i, N i ≤ T i)
    (hS : ∃ k' l' : VariableObject ℝ,
      Expdb.IsEqUpToInfinitesimal (k') (VariableObject.fixed k) ∧ Expdb.IsEqUpToInfinitesimal (l') (VariableObject.fixed l) ∧
      Asymptotics.IsBigO atTop S (fun i ↦ (T i / N i) ^ k' i * N i ^ l' i)) :
    ∀ ε : ℝ, 0 < ε → Asymptotics.IsBigO atTop S
      (fun i ↦ (T i / N i) ^ (k + ε) * N i ^ (l + ε)) := by
  have hNpos : ∀ i, 0 < N i := fun i ↦ zero_lt_one.trans_le (hN i)
  have hT : ∀ i, 1 ≤ T i := fun i ↦ (hN i).trans (hNT i)
  have hTpos : ∀ i, 0 < T i := fun i ↦ zero_lt_one.trans_le (hT i)
  have hdiv : ∀ i, 1 ≤ T i / N i := fun i ↦ (le_div_iff₀ (hNpos i)).mpr (by simpa using hNT i)
  obtain ⟨k', l', hk', hl', hbound⟩ := hS
  intro ε hε
  have hk := (isEqUpToInfinitesimal_iff_forall_pos k' (VariableObject.fixed k)).mp hk' ε hε
  have hl := (isEqUpToInfinitesimal_iff_forall_pos l' (VariableObject.fixed l)).mp hl' ε hε
  refine hbound.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [hk, hl] with i hki hli
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (div_pos (hTpos i) (hNpos i)).le _) (Real.rpow_nonneg (hNpos i).le _)),
    one_mul]
  rw [Real.norm_eq_abs] at hki hli
  apply mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (hdiv i) (by
      dsimp [VariableObject.fixed] at hki; linarith [le_abs_self (k' i - k)]))
    (Real.rpow_le_rpow_of_exponent_le (hN i) (by
      dsimp [VariableObject.fixed] at hli; linarith [le_abs_self (l' i - l)]))
    (Real.rpow_nonneg (hNpos i).le _) (Real.rpow_nonneg (div_pos (hTpos i) (hNpos i)).le _)
private theorem exponentPairBound_iff_forall_pos
    (S : VariableObject ℂ) (N T : VariableObject ℝ) (k l : ℝ)
    (hN : ∀ i, 1 ≤ N i) (hNT : ∀ i, N i ≤ T i) (hTunbounded : T.IsUnbounded) :
    (∃ k' l' : VariableObject ℝ,
      Expdb.IsEqUpToInfinitesimal (k') (VariableObject.fixed k) ∧ Expdb.IsEqUpToInfinitesimal (l') (VariableObject.fixed l) ∧
      Asymptotics.IsBigO atTop S (fun i ↦ (T i / N i) ^ k' i * N i ^ l' i)) ↔
    ∀ ε : ℝ, 0 < ε → Asymptotics.IsBigO atTop S
      (fun i ↦ (T i / N i) ^ (k + ε) * N i ^ (l + ε)) := by
  have hNpos : ∀ i, 0 < N i := fun i ↦ zero_lt_one.trans_le (hN i)
  have hT : ∀ i, 1 ≤ T i := fun i ↦ (hN i).trans (hNT i)
  have hTpos : ∀ i, 0 < T i := fun i ↦ zero_lt_one.trans_le (hT i)
  constructor
  · intro hS
    exact exponentPairBound_isBigO S N T k l hN hNT hS
  · intro hS
    let B : VariableObject ℝ := fun i ↦ (T i / N i) ^ k * N i ^ l
    have hBpos : ∀ i, 0 < B i := fun i ↦ mul_pos
      (Real.rpow_pos_of_pos (div_pos (hTpos i) (hNpos i)) _) (Real.rpow_pos_of_pos (hNpos i) _)
    let X : VariableObject ℝ := fun i ↦ ‖S i‖ / B i
    have hX : IsPowerBounded X T 0 := by
      apply (isPowerBounded_iff_forall_pos X T 0 hT hTunbounded).mpr
      intro ε hε
      obtain ⟨C, hCpos, hC⟩ := (hS ε hε).exists_pos
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hC.bound] with i hi
      have hshift := exponentPairMajorant_shift (N i) (T i) k l ε (hNpos i) (hTpos i)
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (div_pos (hTpos i) (hNpos i)).le _)
        (Real.rpow_nonneg (hNpos i).le _))] at hi
      simp only [X, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hBpos i).le),
        zero_add, abs_of_nonneg (Real.rpow_nonneg (hTpos i).le _)]
      apply (div_le_iff₀ (hBpos i)).mpr
      rw [hshift] at hi
      dsimp [B]
      nlinarith [hi]
    obtain ⟨δ, hδ, hbound⟩ := hX
    refine ⟨fun i ↦ k + δ i, fun i ↦ l + δ i, ?_, ?_, ?_⟩
    · rw [isEqUpToInfinitesimal_iff_tendsto_sub] at hδ ⊢
      simpa [VariableObject.fixed] using hδ
    · rw [isEqUpToInfinitesimal_iff_tendsto_sub] at hδ ⊢
      simpa [VariableObject.fixed] using hδ
    · obtain ⟨C, hCpos, hC⟩ := hbound.exists_pos
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hC.bound] with i hi
      simp only [X, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hBpos i).le),
        abs_of_nonneg (Real.rpow_nonneg (hTpos i).le _)] at hi
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (div_pos (hTpos i) (hNpos i)).le _) (Real.rpow_nonneg (hNpos i).le _))]
      rw [exponentPairMajorant_shift (N i) (T i) k l (δ i) (hNpos i) (hTpos i)]
      have := (div_le_iff₀ (hBpos i)).mp hi
      dsimp [B] at this
      nlinarith [this]
theorem isExponentPairBound_iff_forall_pos {k l : ℝ} :
    IsExponentPairBound k l ↔
    ∀ (N T : VariableObject ℝ)
      (F : VariableFunction (VariableObject.fixed ℝ) ℝ) (a b : VariableObject ℕ),
      (∀ i, 1 ≤ N i) → (∀ i, N i ≤ T i) → IsModelPhaseFunction F →
      (∀ i, IsDyadicSubinterval (N i) (a i) (b i)) →
      ∀ ε : ℝ, 0 < ε → Asymptotics.IsBigO atTop (exponentialSum F T N a b)
        (fun i ↦ (T i / N i) ^ (k + ε) * N i ^ (l + ε)) := by
  constructor
  · intro h N T F a b hN hNT hF hab ε hε
    by_contra hO
    have hfreq : ∀ n : ℕ, ∃ᶠ i in atTop,
        (n : ℝ) * ‖(T i / N i) ^ (k + ε) * N i ^ (l + ε)‖ <
          ‖exponentialSum F T N a b i‖ := by
      intro n
      rw [Asymptotics.isBigO_iff] at hO
      push Not at hO
      simpa using hO n
    obtain ⟨φ, hφ, hφprop⟩ := extraction_forall_of_frequently hfreq
    obtain ⟨ψ, hψ, k', l', hk', hl', hbound⟩ := h N T F a b hN hNT hF hab φ hφ
    have hsubε := exponentPairBound_isBigO
      (fun j ↦ exponentialSum F T N a b (φ (ψ j)))
      (N ∘ φ ∘ ψ) (T ∘ φ ∘ ψ) k l (fun j ↦ hN _) (fun j ↦ hNT _)
      ⟨k', l', hk', hl', hbound⟩ ε hε
    obtain ⟨C, hCpos, hC⟩ := hsubε.exists_pos
    have hcontra : ∀ᶠ j : ℕ in atTop, (ψ j : ℝ) < C := by
      filter_upwards [hC.bound] with j hj
      have hf := hφprop (ψ j)
      have hNpos : 0 < N (φ (ψ j)) := zero_lt_one.trans_le (hN _)
      have hTpos : 0 < T (φ (ψ j)) := hNpos.trans_le (hNT _)
      have hRpos : 0 < ‖(T (φ (ψ j)) / N (φ (ψ j))) ^ (k + ε) *
          N (φ (ψ j)) ^ (l + ε)‖ := by
        exact norm_pos_iff.mpr (mul_pos
          (Real.rpow_pos_of_pos (div_pos hTpos hNpos) _)
          (Real.rpow_pos_of_pos hNpos _)).ne'
      change ‖exponentialSum F T N a b (φ (ψ j))‖ ≤
        C * ‖(T (φ (ψ j)) / N (φ (ψ j))) ^ (k + ε) *
          N (φ (ψ j)) ^ (l + ε)‖ at hj
      exact lt_of_mul_lt_mul_right (hf.trans_le hj) hRpos.le
    have hlarge : ∀ᶠ j : ℕ in atTop, C ≤ (ψ j : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop C)
    obtain ⟨j, hj, hjC⟩ := (hcontra.and hlarge).exists
    exact (not_lt_of_ge hjC) hj
  · intro h N T F a b hN hNT hF hab φ hφ
    have hNpos : ∀ i, 0 < N i := fun i ↦ zero_lt_one.trans_le (hN i)
    have hT : ∀ i, 1 ≤ T i := fun i ↦ (hN i).trans (hNT i)
    have hTpos : ∀ i, 0 < T i := fun i ↦ zero_lt_one.trans_le (hT i)
    let B : VariableObject ℝ := fun i ↦ (T i / N i) ^ k * N i ^ l
    have hBpos : ∀ i, 0 < B i := fun i ↦ mul_pos
      (Real.rpow_pos_of_pos (div_pos (hTpos i) (hNpos i)) _) (Real.rpow_pos_of_pos (hNpos i) _)
    let X : VariableObject ℝ := fun i ↦ ‖exponentialSum F T N a b i‖ / B i
    have hXbound : ∀ i, X i ≤ 3 * T i ^ (1 + |k| + |l|) := by
      intro i
      have hdiv1 : 1 ≤ T i / N i := (le_div_iff₀ (hNpos i)).mpr (by simpa using hNT i)
      have hdivT : T i / N i ≤ T i := by
        apply (div_le_iff₀ (hNpos i)).mpr
        nlinarith [hN i, hTpos i]
      have hkbound : (T i / N i) ^ (-k) ≤ T i ^ |k| :=
        (Real.rpow_le_rpow_of_exponent_le hdiv1 (neg_le_abs k)).trans
          (Real.rpow_le_rpow (div_pos (hTpos i) (hNpos i)).le hdivT (abs_nonneg k))
      have hlbound : N i ^ (-l) ≤ T i ^ |l| :=
        (Real.rpow_le_rpow_of_exponent_le (hN i) (neg_le_abs l)).trans
          (Real.rpow_le_rpow (hNpos i).le (hNT i) (abs_nonneg l))
      have hSbound : ‖exponentialSum F T N a b i‖ ≤ 3 * T i :=
        (norm_exponentialSum_le_three_mul F T N a b hN hab i).trans (by linarith [hNT i])
      have hinv : (B i)⁻¹ = (T i / N i) ^ (-k) * N i ^ (-l) := by
        dsimp [B]
        rw [mul_inv_rev, Real.rpow_neg (div_pos (hTpos i) (hNpos i)).le,
          Real.rpow_neg (hNpos i).le]
        ring
      calc
        X i = ‖exponentialSum F T N a b i‖ *
            ((T i / N i) ^ (-k) * N i ^ (-l)) := by
          dsimp [X]
          rw [div_eq_mul_inv, hinv]
        _ ≤ (3 * T i) * (T i ^ |k| * T i ^ |l|) := by
          exact mul_le_mul hSbound
            (mul_le_mul hkbound hlbound (Real.rpow_nonneg (hNpos i).le _)
              (Real.rpow_nonneg (hTpos i).le _))
            (mul_nonneg (Real.rpow_nonneg (div_pos (hTpos i) (hNpos i)).le _)
              (Real.rpow_nonneg (hNpos i).le _)) (mul_nonneg (by norm_num) (hTpos i).le)
        _ = 3 * T i ^ (1 + |k| + |l|) := by
          rw [Real.rpow_add (hTpos i), Real.rpow_add (hTpos i), Real.rpow_one]
          ring
    by_cases htop : Tendsto (T ∘ φ) atTop atTop
    · refine ⟨id, strictMono_id, ?_⟩
      have hTunbounded : VariableObject.IsUnbounded (T ∘ φ) :=
        (VariableObject.isUnbounded_iff_tendsto_atTop
          (fun j ↦ (hTpos (φ j)).le)).mpr htop
      apply (exponentPairBound_iff_forall_pos
        (fun j ↦ exponentialSum F T N a b (φ j)) (N ∘ φ) (T ∘ φ) k l
        (fun j ↦ hN _) (fun j ↦ hNT _) hTunbounded).mpr
      intro ε hε
      exact (h N T F a b hN hNT hF hab ε hε).comp_tendsto hφ.tendsto_atTop
    · have hfreq : ∃ M : ℝ, ∃ᶠ j in atTop, T (φ j) < M := by
        simpa only [Filter.tendsto_atTop, not_forall, Filter.not_eventually, not_le,
          Function.comp_apply]
          using htop
      obtain ⟨M, hM⟩ := hfreq
      obtain ⟨ψ, hψ, hψbound⟩ := extraction_of_frequently_atTop hM
      refine ⟨ψ, hψ, VariableObject.fixed k, VariableObject.fixed l,
        IsEqUpToInfinitesimal.refl _, IsEqUpToInfinitesimal.refl _, ?_⟩
      let Q : ℝ := max M 1
      have hMQ : M ≤ Q := le_max_left _ _
      refine Asymptotics.IsBigO.of_bound (3 * Q ^ (1 + |k| + |l|)) ?_
      filter_upwards [] with j
      have hsmall : T (φ (ψ j)) ≤ Q := (hψbound j).le.trans hMQ
      have hb := Real.rpow_le_rpow (hTpos (φ (ψ j))).le hsmall
        (show 0 ≤ 1 + |k| + |l| by positivity)
      have hx : X (φ (ψ j)) ≤ 3 * Q ^ (1 + |k| + |l|) :=
        (hXbound _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
      have hS := (div_le_iff₀ (hBpos (φ (ψ j)))).mp hx
      simpa only [B, VariableObject.fixed, Real.norm_eq_abs,
        abs_of_pos (hBpos (φ (ψ j)))] using hS
private theorem exponentPairMajorant_eq_rpow {N T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (k l a : ℝ) (hNa : N = T ^ a) :
    (T / N) ^ k * N ^ l = T ^ (k + (l - k) * a) := by
  rw [Real.div_rpow hT.le hN.le, div_mul_eq_mul_div, mul_div_assoc,
    ← Real.rpow_sub hN, hNa, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
  congr 1
  ring
private theorem exponentPairBound_of_isPowerBounded
    {S : VariableObject ℂ} {N T : VariableObject ℝ} {α k l : ℝ}
    (hN : ∀ i, 1 ≤ N i) (hT : ∀ i, 1 ≤ T i)
    (hNT : IsPowerAsymptotic N T α)
    (hS : IsPowerBounded S T (k + (l - k) * α)) :
    ∃ k' l' : VariableObject ℝ,
      Expdb.IsEqUpToInfinitesimal (k') (VariableObject.fixed k) ∧ Expdb.IsEqUpToInfinitesimal (l') (VariableObject.fixed l) ∧
      Asymptotics.IsBigO atTop S (fun i ↦ (T i / N i) ^ k' i * N i ^ l' i) := by
  obtain ⟨a, ha, hNa⟩ := hNT
  obtain ⟨e, he, hbound⟩ := hS
  let δ : VariableObject ℝ := fun i ↦ e i - (k + (l - k) * a i)
  have hδ : Expdb.IsEqUpToInfinitesimal (δ) (VariableObject.fixed 0) := by
    have h := he.sub ((IsEqUpToInfinitesimal.refl (VariableObject.fixed k)).add
      (ha.const_smul (l - k)))
    convert h using 1 <;> ext i <;> simp [δ, VariableObject.fixed, smul_eq_mul]
  refine ⟨fun i ↦ k + δ i, fun i ↦ l + δ i, ?_, ?_, ?_⟩
  · convert (IsEqUpToInfinitesimal.refl (VariableObject.fixed k)).add hδ using 1 <;>
      ext i <;> simp [VariableObject.fixed]
  · convert (IsEqUpToInfinitesimal.refl (VariableObject.fixed l)).add hδ using 1 <;>
      ext i <;> simp [VariableObject.fixed]
  · apply hbound.congr' Filter.EventuallyEq.rfl
    filter_upwards [hNa] with i hi
    rw [exponentPairMajorant_eq_rpow (zero_lt_one.trans_le (hN i))
      (zero_lt_one.trans_le (hT i)) (k + δ i) (l + δ i) (a i) hi]
    congr 1
    dsimp [δ]
    ring
theorem IsExponentPairBound.isExponentSumBound
    {k l : ℝ} (h : IsExponentPairBound k l)
    {α : ℝ≥0} (hα : (α : ℝ) < 1) :
    IsExponentSumBound α (k + (l - k) * α) := by
  intro N T F a b hN hT hTunbounded hNT hF hab
  have hbetween := hNT.eventually_between (Eventually.of_forall hT)
    (show 0 < (1 - (α : ℝ)) / 2 by linarith)
  have hNTle : ∀ᶠ i in atTop, N i ≤ T i := by
    filter_upwards [hbetween] with i hi
    calc N i ≤ T i ^ ((α : ℝ) + (1 - α) / 2) := hi.2
      _ ≤ T i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hT i) (by linarith)
      _ = T i := Real.rpow_one _
  let N' : VariableObject ℝ := fun i ↦ if N i ≤ T i then N i else T i
  let a' : VariableObject ℕ := fun i ↦ if N i ≤ T i then a i else ⌈T i⌉₊
  let b' : VariableObject ℕ := fun i ↦ if N i ≤ T i then b i else 0
  have hN' : ∀ i, 1 ≤ N' i := by
    intro i
    by_cases hi : N i ≤ T i <;> simp [N', hi, hN i, hT i]
  have hN'T : ∀ i, N' i ≤ T i := by
    intro i
    by_cases hi : N i ≤ T i <;> simp [N', hi]
  have hab' : ∀ i, IsDyadicSubinterval (N' i) (a' i) (b' i) := by
    intro i
    by_cases hi : N i ≤ T i
    · simpa [N', a', b', hi] using hab i
    · simp only [N', a', b', if_neg hi]
      exact ⟨Nat.le_ceil _, by simp; linarith [hT i]⟩
  apply isPowerBounded_of_subsequences hT hTunbounded
  intro φ hφ
  obtain ⟨ψ, hψ, k', l', hk', hl', hbound⟩ := h N' T F a' b' hN' hN'T hF hab' φ hφ
  obtain ⟨c, hc, hNc⟩ := hNT.comp_tendsto (hφ.comp hψ).tendsto_atTop
  let e : VariableObject ℝ := fun j ↦ k' j + (l' j - k' j) * c j
  have he := hk'.add ((hl'.sub hk').mul hc
    ⟨‖l - k‖, Eventually.of_forall fun _ ↦ le_rfl⟩
    ⟨‖(α : ℝ)‖, Eventually.of_forall fun _ ↦ le_rfl⟩)
  refine ⟨ψ, hψ, e, ?_, ?_⟩
  · convert he using 1 <;> ext j <;> rfl
  · have hgood := (hφ.comp hψ).tendsto_atTop.eventually hNTle
    refine hbound.congr' ?_ ?_
    · filter_upwards [hgood] with j hj
      simp only [exponentialSum, Function.comp_apply, N', a', b']
      dsimp [Function.comp_def] at hj
      simp only [if_pos hj]
    · filter_upwards [hgood, hNc] with j hj hjN
      dsimp [Function.comp_def] at hj hjN ⊢
      simp only [N', if_pos hj]
      exact exponentPairMajorant_eq_rpow (zero_lt_one.trans_le (hN _))
        (zero_lt_one.trans_le (hT _)) (k' j) (l' j) (c j) hjN
theorem IsExponentPair.exponentSumGrowthExponent_le
    {k l : ℝ} (h : IsExponentPair k l) {α : ℝ≥0} (hα : α ≤ 1) :
    exponentSumGrowthExponent α ≤ k + (l - k) * α := by
  by_cases hzero : α = 0
  · subst α
    simpa using h.k_nonneg
  by_cases hone : α = 1
  · subst α
    simpa using h.half_le_l
  exact exponentSumGrowthExponent_le_iff.mpr
    (h.bound.isExponentSumBound (by exact_mod_cast lt_of_le_of_ne hα hone))
theorem isExponentPairBound_of_forall_exponentSumGrowthExponent_le
    {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l)
    (hβ : ∀ α : ℝ≥0, α ≤ 1 → exponentSumGrowthExponent α ≤ k + (l - k) * α) :
    IsExponentPairBound k l := by
  intro N T F a b hN hNT hF hab φ hφ
  have hT1 : ∀ i, 1 ≤ T i := fun i ↦ (hN i).trans (hNT i)
  by_cases hNtop : Tendsto (N ∘ φ) atTop atTop
  · have hTtop : Tendsto (fun j ↦ T (φ j)) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ hNT (φ j)) hNtop
    set x : ℕ → ℝ := fun j ↦ max 0 (min 1 (Real.logb (T (φ j)) (N (φ j)))) with hxdef
    have hxmem : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    obtain ⟨α0, hα0mem, ψ, hψ, hlimit⟩ := isCompact_Icc.tendsto_subseq hxmem
    set φ2 : ℕ → ℕ := fun j ↦ φ (ψ j) with hφ2def
    have hφ2 : StrictMono φ2 := hφ.comp hψ
    set N₂ : VariableObject ℝ := fun j ↦ N (φ2 j) with hN₂def
    set T₂ : VariableObject ℝ := fun j ↦ T (φ2 j) with hT₂def
    set F₂ : VariableFunction (VariableObject.fixed ℝ) ℝ := fun j ↦ F (φ2 j) with hF₂def
    set a₂ : VariableObject ℕ := fun j ↦ a (φ2 j) with ha₂def
    set b₂ : VariableObject ℕ := fun j ↦ b (φ2 j) with hb₂def
    have hN₂1 : ∀ j, 1 ≤ N₂ j := fun j ↦ hN _
    have hT₂1 : ∀ j, 1 ≤ T₂ j := fun j ↦ hT1 _
    have hT₂top : Tendsto T₂ atTop atTop := hTtop.comp hψ.tendsto_atTop
    have hT₂unbounded : T₂.IsUnbounded :=
      (VariableObject.isUnbounded_iff_tendsto_atTop
        (fun j ↦ zero_le_one.trans (hT₂1 j))).2 hT₂top
    have hT₂gt : ∀ᶠ j in atTop, 1 < T₂ j := hT₂top.eventually (eventually_gt_atTop 1)
    have hlogb : Tendsto (fun j ↦ Real.logb (T₂ j) (N₂ j)) atTop (𝓝 α0) := by
      refine hlimit.congr' ?_
      filter_upwards [hT₂gt] with j hj
      have hlogT : 0 < Real.log (T₂ j) := Real.log_pos hj
      have hlogN : 0 ≤ Real.log (N₂ j) := Real.log_nonneg (hN₂1 j)
      have hle : Real.log (N₂ j) ≤ Real.log (T₂ j) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (hN₂1 j)) (hNT _)
      have h0 : 0 ≤ Real.logb (T₂ j) (N₂ j) := by
        rw [Real.logb]; positivity
      have h1 : Real.logb (T₂ j) (N₂ j) ≤ 1 := by
        rw [Real.logb, div_le_one hlogT]; exact hle
      simp only [Function.comp_apply, hxdef]
      change max 0 (min 1 (Real.logb (T₂ j) (N₂ j))) = Real.logb (T₂ j) (N₂ j)
      rw [min_eq_right h1, max_eq_right h0]
    have hpa : IsPowerAsymptotic N₂ T₂ α0 :=
      isPowerAsymptotic_of_logb_tendsto hT₂gt
        (Filter.Eventually.of_forall fun j ↦ lt_of_lt_of_le zero_lt_one (hN₂1 j)) hlogb
    set αnn : ℝ≥0 := ⟨α0, hα0mem.1⟩ with hαnndef
    have hαnncoe : (αnn : ℝ) = α0 := rfl
    have hαnnle : αnn ≤ 1 := by
      rw [← NNReal.coe_le_coe, hαnncoe, NNReal.coe_one]
      exact hα0mem.2
    have hsumbound : IsExponentSumBound αnn (k + (l - k) * α0) :=
      exponentSumGrowthExponent_le_iff.1 (hβ αnn hαnnle)
    have hpb := hsumbound N₂ T₂ F₂ a₂ b₂ hN₂1 hT₂1 hT₂unbounded hpa
      (hF.comp_strictMono hφ2) (fun j ↦ hab _)
    refine ⟨ψ, hψ, ?_⟩
    exact exponentPairBound_of_isPowerBounded hN₂1 hT₂1 hpa hpb
  ·
    have hfreq : ∃ M : ℝ, ∃ᶠ j in atTop, N (φ j) < M := by
      simpa only [Filter.tendsto_atTop, not_forall, Filter.not_eventually, not_le,
        Function.comp_apply] using hNtop
    obtain ⟨M, hM⟩ := hfreq
    obtain ⟨ψ, hψ, hψbound⟩ := extraction_of_frequently_atTop hM
    refine ⟨ψ, hψ, VariableObject.fixed k, VariableObject.fixed l,
      IsEqUpToInfinitesimal.refl _, IsEqUpToInfinitesimal.refl _, ?_⟩
    let Q : ℝ := max M 1
    have hQ : 1 ≤ Q := le_max_right _ _
    refine Asymptotics.IsBigO.of_bound (3 * Q) ?_
    filter_upwards [] with j
    have hNpos : 0 < N (φ (ψ j)) := zero_lt_one.trans_le (hN _)
    have hTpos : 0 < T (φ (ψ j)) := hNpos.trans_le (hNT _)
    have hdiv : 1 ≤ T (φ (ψ j)) / N (φ (ψ j)) :=
      (le_div_iff₀ hNpos).mpr (by simpa using hNT (φ (ψ j)))
    have hkpow := Real.one_le_rpow hdiv hk
    have hlpow := Real.one_le_rpow (hN (φ (ψ j))) (hk.trans hkl)
    have hmajor : 1 ≤ (T (φ (ψ j)) / N (φ (ψ j))) ^ k * N (φ (ψ j)) ^ l := by
      nlinarith
    have hS := norm_exponentialSum_le_three_mul F T N a b hN hab (φ (ψ j))
    have hNQ : N (φ (ψ j)) ≤ Q := (hψbound j).le.trans (le_max_left _ _)
    simp only [VariableObject.fixed, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hTpos hNpos) _)
        (Real.rpow_pos_of_pos hNpos _))]
    nlinarith
theorem isExponentPair_iff_forall_exponentSumGrowthExponent_le
    {k l : ℝ} (htriangle : 0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l ≤ 1) :
    IsExponentPair k l ↔
      ∀ α : ℝ≥0, α ≤ 1 → exponentSumGrowthExponent α ≤ k + (l - k) * α := by
  obtain ⟨hk, hk2, hl2, hl1, hkl⟩ := htriangle
  refine ⟨fun h _ hα ↦ h.exponentSumGrowthExponent_le hα, fun hβ ↦
    ⟨⟨hk, hk2, hl2, hl1, hkl⟩,
      isExponentPairBound_of_forall_exponentSumGrowthExponent_le hk
        (hk2.trans hl2) hβ⟩⟩
def exponentPairs : Set (ℝ × ℝ) := {p | IsExponentPair p.1 p.2}
@[simp] theorem mem_exponentPairs {p : ℝ × ℝ} :
    p ∈ exponentPairs ↔ IsExponentPair p.1 p.2 := Iff.rfl
theorem isExponentPair_zero_one : IsExponentPair 0 1 := by
  refine (isExponentPair_iff_forall_exponentSumGrowthExponent_le (by norm_num)).2 ?_
  intro α _
  simpa using exponentSumGrowthExponent_le_self α
theorem isExponentPair_half_half_of_exponentSumGrowthExponent_le_half
    (hβ : ∀ α : ℝ≥0, 1 / 2 ≤ (α : ℝ) → α ≤ 1 → exponentSumGrowthExponent α ≤ 1 / 2) :
    IsExponentPair (1 / 2) (1 / 2) := by
  refine (isExponentPair_iff_forall_exponentSumGrowthExponent_le (by norm_num)).2 ?_
  intro α hα
  simp only [sub_self, zero_mul, add_zero]
  rcases le_or_gt ((α : ℝ)) (1 / 2) with h | h
  · exact (exponentSumGrowthExponent_le_self α).trans h
  · exact hβ α h.le hα
theorem isExponentPair_half_half (reflect : BProcessPrinciple) : IsExponentPair (1 / 2) (1 / 2) := by
  apply isExponentPair_half_half_of_exponentSumGrowthExponent_le_half
  intro α hhalf hα
  by_cases hαone : α = 1
  · subst α
    simp
  have hαlt : α < 1 := lt_of_le_of_ne hα hαone
  let γ : ℝ≥0 := 1 - α
  have hγpos : 0 < γ := tsub_pos_of_lt hαlt
  have hαpos : 0 < α := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  have hγlt : γ < 1 := tsub_lt_self (by norm_num) hαpos
  have href := exponentSumGrowthExponent_reflection reflect γ hγpos hγlt
  have hγα : 1 - γ = α := tsub_tsub_cancel_of_le hα
  rw [hγα] at href
  rw [href]
  linarith [exponentSumGrowthExponent_le_self γ]
def ExponentPairConjecture : Prop :=
  IsExponentPair 0 (1 / 2)
def vanDerCorputA (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (2 * p.1 + 2), p.2 / (2 * p.1 + 2) + 1 / 2)
theorem vanDerCorputA_mem_triangle {k l : ℝ}
    (htriangle : 0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l ≤ 1) :
    0 ≤ (vanDerCorputA (k, l)).1 ∧ (vanDerCorputA (k, l)).1 ≤ 1 / 2 ∧
      1 / 2 ≤ (vanDerCorputA (k, l)).2 ∧ (vanDerCorputA (k, l)).2 ≤ 1 ∧
      (vanDerCorputA (k, l)).1 + (vanDerCorputA (k, l)).2 ≤ 1 := by
  obtain ⟨hk, hk2, hl2, hl1, hkl⟩ := htriangle
  have hpos : (0 : ℝ) < 2 * k + 2 := by linarith
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hhalf : l / (2 * k + 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have hsum : k / (2 * k + 2) + l / (2 * k + 2) = (k + l) / (2 * k + 2) := by ring
  have hsum' : (k + l) / (2 * k + 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]; linarith
  dsimp [vanDerCorputA]
  have hl0' : (0 : ℝ) ≤ l / (2 * k + 2) := by positivity
  refine ⟨by positivity, ?_, by linarith, by linarith, by linarith⟩
  rw [div_le_iff₀ hpos]; linarith
theorem IsExponentPair.vanDerCorputA {k l : ℝ} (hp : IsExponentPair k l) (reflect : BProcessPrinciple) :
    IsExponentPair (vanDerCorputA (k, l)).1 (vanDerCorputA (k, l)).2 := by
  apply (isExponentPair_iff_forall_exponentSumGrowthExponent_le
    (vanDerCorputA_mem_triangle hp.1)).mpr
  intro α hα
  let L : ℝ := (k + (l + 1) * (α : ℝ)) / (2 * k + 2)
  have hd : 0 < 2 * k + 2 := by linarith [hp.k_nonneg]
  have hL : (2 * k + 2) * L = k + (l + 1) * (α : ℝ) := by
    dsimp [L]
    exact mul_div_cancel₀ _ hd.ne'
  have htarget : (Expdb.vanDerCorputA (k, l)).1 +
      ((Expdb.vanDerCorputA (k, l)).2 - (Expdb.vanDerCorputA (k, l)).1) * (α : ℝ) = L := by
    dsimp [Expdb.vanDerCorputA, L]
    ring_nf
    field_simp [show 1 + k ≠ 0 by linarith [hp.k_nonneg]]
    ring
  rw [htarget]
  by_cases htrivial : (α : ℝ) ≤ L
  · exact (exponentSumGrowthExponent_le_self α).trans htrivial
  by_cases hhalf : 1 / 2 ≤ L
  · have hb := (isExponentPair_half_half reflect).exponentSumGrowthExponent_le hα
    simp only [sub_self, zero_mul, add_zero] at hb
    exact hb.trans hhalf
  have hLα : L < (α : ℝ) := lt_of_not_ge htrivial
  have hLhalf : L < 1 / 2 := lt_of_not_ge hhalf
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact div_nonneg (by nlinarith [hp.k_nonneg, hp.half_le_l, α.coe_nonneg]) hd.le
  have hαpos : 0 < (α : ℝ) := hLnonneg.trans_lt hLα
  have hsmall : (l + 1) * (α : ℝ) < 1 := by
    nlinarith [mul_pos hd (sub_pos.mpr hLhalf)]
  have hαtwo : (α : ℝ) ≤ 2 / 3 := by
    nlinarith [hp.half_le_l]
  have hLlower : 3 * (α : ℝ) / 4 ≤ L := by
    dsimp [L]
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hp.k_nonneg (show 0 ≤ 1 - 3 * (α : ℝ) / 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hp.half_le_l) α.coe_nonneg]
  let h : ℝ := 2 * (α : ℝ) - 2 * L
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hinterval : 2 * (α : ℝ) - 1 ≤ h := by dsimp [h]; linarith
  have hdiag : 2 * (α : ℝ) - h = 2 * L := by dsimp [h]; ring
  have hshort : 2 * h ≤ 2 * L := by dsimp [h]; linarith
  let g : ℝ → ℝ := fun t ↦ (t + 1 - α) *
    exponentSumGrowthExponentReal ((α : ℝ) / (t + 1 - α)) + t
  have hsup : sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h) ≤
      k + (l - 2 * k) * (α : ℝ) + (k + 1) * h := by
    apply csSup_le ((show (Set.Icc (2 * (α : ℝ) - 1) h).Nonempty from
      ⟨h, hinterval, le_rfl⟩).image g)
    rintro _ ⟨t, ht, rfl⟩
    have hD : 0 < t + 1 - (α : ℝ) := by linarith [ht.1]
    have hx : 0 ≤ (α : ℝ) / (t + 1 - α) := div_nonneg α.coe_nonneg hD.le
    have hxone : ((α : ℝ) / (t + 1 - α)).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx, NNReal.coe_one]
      exact (div_le_one hD).mpr (by linarith [ht.1])
    have hb := hp.exponentSumGrowthExponent_le hxone
    rw [Real.coe_toNNReal _ hx] at hb
    have hmul := mul_le_mul_of_nonneg_left hb hD.le
    rw [mul_add, mul_comm (l - k), ← mul_assoc, mul_div_cancel₀ _ hD.ne'] at hmul
    dsimp [g, exponentSumGrowthExponentReal]
    nlinarith [mul_nonneg (show 0 ≤ k + 1 by linarith [hp.k_nonneg])
      (sub_nonneg.mpr ht.2)]
  have hthird : (α : ℝ) - h +
      (k + (l - 2 * k) * (α : ℝ) + (k + 1) * h) = 2 * L := by
    dsimp [h]
    nlinarith [hL]
  have hb := vanDerCorputA_exponentSumGrowthExponent α h
    (by exact_mod_cast hαtwo) hh
  change 2 * exponentSumGrowthExponent α ≤
    max (max (2 * (α : ℝ) - h) (2 * h))
      ((α : ℝ) - h + sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h)) at hb
  have hmax : max (max (2 * (α : ℝ) - h) (2 * h))
      ((α : ℝ) - h + sSup (g '' Set.Icc (2 * (α : ℝ) - 1) h)) ≤ 2 * L := by
    apply max_le (max_le hdiag.le hshort)
    linarith [hsup, hthird]
  linarith
def vanDerCorputB (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - 1 / 2, p.1 + 1 / 2)
theorem vanDerCorputB_mem_triangle {k l : ℝ}
    (htriangle : 0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l ≤ 1) :
    0 ≤ (vanDerCorputB (k, l)).1 ∧ (vanDerCorputB (k, l)).1 ≤ 1 / 2 ∧
      1 / 2 ≤ (vanDerCorputB (k, l)).2 ∧ (vanDerCorputB (k, l)).2 ≤ 1 ∧
      (vanDerCorputB (k, l)).1 + (vanDerCorputB (k, l)).2 ≤ 1 := by
  obtain ⟨hk, hk2, hl2, hl1, hkl⟩ := htriangle
  dsimp [vanDerCorputB]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem IsExponentPair.vanDerCorputB {k l : ℝ} (hp : IsExponentPair k l) (reflect : BProcessPrinciple) :
    IsExponentPair (vanDerCorputB (k, l)).1 (vanDerCorputB (k, l)).2 := by
  apply (isExponentPair_iff_forall_exponentSumGrowthExponent_le
    (vanDerCorputB_mem_triangle hp.1)).mpr
  intro α hα
  dsimp [Expdb.vanDerCorputB]
  by_cases hzero : α = 0
  · subst α
    simp only [exponentSumGrowthExponent_zero, NNReal.coe_zero, mul_zero, add_zero]
    linarith [hp.half_le_l]
  by_cases hone : α = 1
  · subst α
    simp only [exponentSumGrowthExponent_one, NNReal.coe_one, mul_one]
    linarith [hp.k_nonneg]
  have hαpos : 0 < α := pos_iff_ne_zero.mpr hzero
  have hαlt : α < 1 := lt_of_le_of_ne hα hone
  have hb := hp.exponentSumGrowthExponent_le (α := 1 - α) (tsub_le_self)
  rw [NNReal.coe_sub hα, NNReal.coe_one] at hb
  have href := exponentSumGrowthExponent_reflection reflect α hαpos hαlt
  nlinarith
end Expdb
end
end
end

/- ## Expdb.ExponentialSums.ExponentPairsNonAsymptotic -/
section
section
open Filter Topology

noncomputable section
namespace Expdb
def IsExponentPairBoundNonAsymptotic (k l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ σ : ℝ, 0 < σ →
    ∃ δ : ℝ, 0 < δ ∧ ∃ P : ℕ, 1 ≤ P ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (T N : ℝ) (F : ℝ → ℝ) (a b : ℕ),
        1 ≤ N → N ≤ T → IsApproximateModelPhaseFunction F σ P δ →
        IsDyadicSubinterval N a b →
        ‖exponentialSumAt F T N a b‖ ≤ C * ((T / N) ^ (k + ε) * N ^ (l + ε))
theorem isExponentPairBound_iff_nonAsymptotic {k l : ℝ} :
    IsExponentPairBound k l ↔ IsExponentPairBoundNonAsymptotic k l := by
  constructor
  · intro h ε hε σ hσ
    by_contra hfailure
    push Not at hfailure
    let δ : VariableObject ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
    let P : VariableObject ℕ := fun i ↦ i + 1
    let C : VariableObject ℝ := fun i ↦ (i : ℝ) + 1
    have hδpos : ∀ i, 0 < δ i := fun i ↦ by dsimp [δ]; positivity
    have hPone : ∀ i, 1 ≤ P i := fun i ↦ by dsimp [P]; omega
    have hCone : ∀ i, 1 ≤ C i := fun i ↦ le_add_of_nonneg_left (Nat.cast_nonneg i)
    choose T N F a b hN hNT happrox hab hbad using fun i ↦
      hfailure (δ i) (hδpos i) (P i) (hPone i) (C i) (hCone i)
    have hδinfinitesimal : δ.IsInfinitesimal := by
      rw [VariableObject.IsInfinitesimal]
      have hlim : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      convert hlim using 1
      ext i
      rw [Real.norm_eq_abs, abs_of_pos (hδpos i)]
    have hPtop : ∀ p : ℕ, ∀ᶠ i in atTop, p ≤ P i := by
      intro p
      filter_upwards [eventually_ge_atTop p] with i hi
      dsimp [P]
      omega
    have hF : IsModelPhaseFunction F :=
      isModelPhaseFunction_of_approximations hσ hPtop hδinfinitesimal happrox
    have hO := isExponentPairBound_iff_forall_pos.mp h N T F a b hN hNT hF hab ε hε
    obtain ⟨K, hKpos, hK⟩ := hO.exists_pos
    have hCtop : Tendsto C atTop atTop :=
      tendsto_atTop_mono (fun i ↦ by dsimp [C]; linarith) tendsto_natCast_atTop_atTop
    have hCK : ∀ᶠ i in atTop, K ≤ C i := hCtop.eventually (eventually_ge_atTop K)
    obtain ⟨i, hi, hiC⟩ := (hK.bound.and hCK).exists
    have hNpos : 0 < N i := zero_lt_one.trans_le (hN i)
    have hTpos : 0 < T i := hNpos.trans_le (hNT i)
    have hmajor : 0 < (T i / N i) ^ (k + ε) * N i ^ (l + ε) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hTpos hNpos) _)
        (Real.rpow_pos_of_pos hNpos _)
    simp only [exponentialSum_apply, Real.norm_eq_abs, abs_of_pos hmajor] at hi
    exact (not_lt_of_ge (hi.trans (mul_le_mul_of_nonneg_right hiC hmajor.le))) (hbad i)
  · intro h
    apply isExponentPairBound_iff_forall_pos.mpr
    intro N T F a b hN hNT hF hab ε hε
    obtain ⟨σ, hσ, hFσ⟩ := hF.exists_with
    obtain ⟨δ, hδ, P, hP, C, hC, hfixed⟩ := h ε hε σ hσ
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hFσ.eventually_isApproximate P hδ] with i hi
    have hNpos : 0 < N i := zero_lt_one.trans_le (hN i)
    have hTpos : 0 < T i := hNpos.trans_le (hNT i)
    simpa only [exponentialSum_apply, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hTpos hNpos) _)
        (Real.rpow_pos_of_pos hNpos _))] using
      hfixed (T i) (N i) (F i) (a i) (b i) (hN i) (hNT i) hi (hab i)
end Expdb
end
end
end


namespace Fleet687.ClassicalPairs

open Expdb

theorem first_pair (reflect : BProcessPrinciple) : IsExponentPair (11/82) (57/82) := by
  have h₁ := isExponentPair_zero_one.vanDerCorputB reflect
  have h₂ := h₁.vanDerCorputA reflect
  have h₃ := h₂.vanDerCorputA reflect
  have h₄ := h₃.vanDerCorputA reflect
  have h₅ := h₄.vanDerCorputB reflect
  have h := h₅.vanDerCorputA reflect
  convert h using 1 <;> norm_num [vanDerCorputA, vanDerCorputB]

theorem complementary_pair (reflect : BProcessPrinciple) : IsExponentPair (8/41) (26/41) := by
  have h := (first_pair reflect).vanDerCorputB reflect
  convert h using 1 <;> norm_num [vanDerCorputB]

theorem log_phase (P : ℕ) {δ : ℝ} (positive : 0 < δ) :
    IsApproximateModelPhaseFunction Real.log 1 P δ := by
  constructor
  · exact Real.contDiffOn_log.mono fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
  · intro p _ u
    rw [modelPhaseErrorAt, iteratedDerivWithin_log_eq_rpow_neg_one p u, sub_self, norm_zero]
    exact positive.le

theorem log_sum_of_pair {k l : ℝ} (pair : IsExponentPair k l) {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^(k+ε) * N^(l+ε)) := by
  obtain ⟨δ, hδ, P, _, C, hC, bound⟩ :=
    isExponentPairBound_iff_nonAsymptotic.mp pair.bound ε loss 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro T N a b hN hNT segment
  exact bound T N Real.log a b hN hNT (log_phase P hδ) segment

theorem titchmarsh_log_sums (reflect : BProcessPrinciple) {ε : ℝ} (loss : 0 < ε) :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^((11:ℝ)/82+ε) * N^((57:ℝ)/82+ε))) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^((8:ℝ)/41+ε) * N^((26:ℝ)/41+ε))) :=
  ⟨log_sum_of_pair (first_pair reflect) loss, log_sum_of_pair (complementary_pair reflect) loss⟩


end Fleet687.ClassicalPairs


/- Two complementary exponent pairs give a uniform dyadic estimate on the critical line. -/

namespace Fleet687.ExponentPairs

/-- The normalized main term from the pair (11/82, 57/82) below the square-root scale. -/
theorem small_scale {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
    (h : p ≤ t^((1 : ℝ)/2)) :
    t^((11 : ℝ)/82) * p^((5 : ℝ)/82) ≤ t^((27 : ℝ)/164) := by
  calc
    _ ≤ t^((11 : ℝ)/82) * (t^((1 : ℝ)/2))^((5 : ℝ)/82) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp h (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      norm_num

/-- The B-transformed pair (8/41, 26/41) supplies the complementary estimate. -/
theorem large_scale {t p : ℝ} (ht : 0 < t) (h : t^((1 : ℝ)/2) ≤ p) :
    t^((8 : ℝ)/41) * p^(-(5 : ℝ)/82) ≤ t^((27 : ℝ)/164) := by
  calc
    _ ≤ t^((8 : ℝ)/41) * (t^((1 : ℝ)/2))^(-(5 : ℝ)/82) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) h (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      norm_num





end Fleet687.ExponentPairs


namespace Fleet687.ClassicalPairs

open Expdb

private theorem normalize_majorant (k l ε : ℝ) {T N : ℝ} (ht : 0 < T) (hn : 0 < N) :
    ((T/N)^(k+ε) * N^(l+ε)) / Real.sqrt N =
      (T^k * N^(l-k-1/2)) * T^ε := by
  rw [Real.div_rpow ht.le hn.le, Real.sqrt_eq_rpow, Real.rpow_add ht,
    show l-k-1/2 = (l+ε)-(k+ε)-1/2 by ring, Real.rpow_sub hn, Real.rpow_sub hn]
  ring

/-- The actual exponential sums for the logarithmic phase satisfy the normalized Titchmarsh bound. -/
theorem normalized_log_sum (reflect : BProcessPrinciple) {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * Real.sqrt N * T^((27:ℝ)/164+ε) := by
  obtain ⟨⟨c₁, h₁, first⟩, ⟨c₂, h₂, dual⟩⟩ := titchmarsh_log_sums reflect loss
  refine ⟨max c₁ c₂, h₁.trans (le_max_left _ _), ?_⟩
  intro T N a b hN hNT segment
  have npos : 0 < N := zero_lt_one.trans_le hN
  have tpos : 0 < T := npos.trans_le hNT
  have sqpos : 0 < Real.sqrt N := Real.sqrt_pos.2 npos
  have apply_pair (c k l : ℝ) (cpos : 0 ≤ c) (cm : c ≤ max c₁ c₂)
      (estimate : ‖exponentialSumAt Real.log T N a b‖ ≤ c*((T/N)^(k+ε)*N^(l+ε)))
      (scale : T^k * N^(l-k-1/2) ≤ T^((27:ℝ)/164)) :
      ‖exponentialSumAt Real.log T N a b‖ ≤ max c₁ c₂ * Real.sqrt N * T^((27:ℝ)/164+ε) := by
    have normalized :
        ‖exponentialSumAt Real.log T N a b‖ / Real.sqrt N ≤ max c₁ c₂ * T^((27:ℝ)/164+ε) := by
      calc
        _ ≤ (c*((T/N)^(k+ε)*N^(l+ε))) / Real.sqrt N := div_le_div_of_nonneg_right estimate sqpos.le
        _ = c*(((T/N)^(k+ε)*N^(l+ε))/Real.sqrt N) := by ring
        _ = c*((T^k * N^(l-k-1/2))*T^ε) := by rw [normalize_majorant k l ε tpos npos]
        _ ≤ c*(T^((27:ℝ)/164)*T^ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right scale (by positivity)) cpos
        _ ≤ max c₁ c₂ * T^((27:ℝ)/164+ε) := by
          rw [Real.rpow_add tpos]
          exact mul_le_mul_of_nonneg_right cm (by positivity)
    calc
      _ ≤ (max c₁ c₂ * T^((27:ℝ)/164+ε)) * Real.sqrt N := (div_le_iff₀ sqpos).mp normalized
      _ = _ := by ring
  rcases le_total N (T^((1:ℝ)/2)) with small | large
  · apply apply_pair c₁ (11/82) (57/82) (by linarith) (le_max_left _ _) (first T N a b hN hNT segment)
    rw [show (57:ℝ)/82-11/82-1/2 = 5/82 by norm_num]
    exact ExponentPairs.small_scale tpos npos.le small
  · apply apply_pair c₂ (8/41) (26/41) (by linarith) (le_max_right _ _) (dual T N a b hN hNT segment)
    rw [show (26:ℝ)/41-8/41-1/2 = -(5:ℝ)/82 by norm_num]
    exact ExponentPairs.large_scale tpos large


end Fleet687.ClassicalPairs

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


/-
The underlying contour, zero-count and Dirichlet-polynomial arguments are from
@carterleffen's canonical Erdős 687 prime-gap proof (Git blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12). The sharper critical-line exponent
is explicit throughout this adaptation. Every analytic premise of each transfer
is displayed as a theorem argument.
-/

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
alias î:=mul_le_mul_of_nonneg_left
alias ą:=mul_le_mul_of_nonneg_right
alias Ĉ:=pow_le_pow_left₀
alias ċ:=norm_nonneg
alias ħ:=div_le_div_iff₀
alias ĕ:=div_le_iff₀
alias ř:=div_le_div_of_nonneg_right
alias Ċ:=abs_of_pos
alias Ď:=mul_le_mul
alias Ş:=div_le_div_of_nonneg_left
alias Ϛ:=finsum_mem_eq_finite_toFinset_sum
alias Ξ:=differentiable_riemannZeta₁
alias ġ:=abs_of_nonneg
alias Ĥ:=le_div_iff₀
alias ĉ:=norm_mul
alias ğ:=le_max_left
alias ī:=le_trans
alias ū:=differentiableAt_id
alias Ģ:=mul_nonneg
alias Ņ:=dist_eq_norm
alias İ:=sub_ne_zero
alias ļ:=le_max_right
alias Ł:=nsmul_eq_mul
alias ὅ:=riemannZeta_ne_zero_of_one_le_re
alias ĩ:=sq_nonneg
alias ŀ:=norm_sum_le
alias ἕ:=abs_sub_abs_le_abs_sub
alias ĝ:=mul_one
alias Χ:=continuous_const
alias Ἴ:=one_div_le_one_div_of_le
alias Ś:=norm_add_le
alias ō:=div_le_one
alias Β:=one_le_pow₀
alias ĸ:=congrArg
alias ὄ:=pow_le_pow_iff_left₀
alias Ŕ:=abs_nonneg
alias Ũ:=norm_sub_le
alias Ἢ:=continuousOn_const
alias Ŝ:=add_le_add
alias Ķ:=pow_pos
alias Ū:=div_nonneg
alias ἰ:=lt_of_lt_of_le
alias ώ:=analyticOrderAt_eq_zero
alias ᾁ:=isOpen_compl_singleton
alias ύ:=smul_eq_mul
alias ὗ:=pow_le_pow_right₀
alias ά:=summable_nat_add_iff
alias ϋ:=mul_assoc
alias ᾡ:=norm_tsum_le_tsum_norm
alias Ŵ:=mul_comm
alias ś:=congrFun
alias Ϟ:=abs_of_neg
alias ί:=tendsto_const_nhds
alias Ἧ:=norm_pos_iff
alias Ὑ:=logDeriv_apply
alias Ῑ:=integrable_exp_neg_mul_sq
alias ų:=le_or_gt
alias ŵ:=add_zero
alias Œ:=one_mul
alias Α:=sub_self
alias ź:=norm_div
alias ŝ:=mul_pow
alias ϐ:=le_of_eq
alias ῢ:=mul_div_cancel_left₀
alias ᾮ:=div_eq_mul_one_div
alias 𝔩:=differentiableAt_riemannZeta
alias Ŭ:=mul_pos
alias ὂ:=abs_sub_comm
alias Ὢ:=mul_div_assoc
alias Ἇ:=norm_zero
alias ᾃ:=div_eq_mul_inv
alias ϟ:=zero_add
alias ώ:=one_div
alias 𝕾:=add_sub_cancel_left
alias ſ:=abs_neg
alias 𝖅:=intervalIntegrable_const
alias Ϻ:=sub_zero
alias ῄ:=mul_one_div_cancel
alias ῇ:=div_mul_eq_mul_div
alias ἶ:=pow_nonneg
alias ὤ:=mul_ne_zero
alias ῡ:=measurableSet_Ioi
alias ὡ:=le_abs_self
alias k7:=finsum_eq_sum_of_support_subset
alias ἲ:=norm_pow
alias lg:=le_of_mul_le_mul_left
alias ᾰ:=finsum_nonneg
alias l6:=tendsto_natCast_atTop_atTop
alias ᾄ:=pow_ne_zero
alias ἀ:=div_pow
alias Ί:=dist_zero_right
alias ma:=continuous_iff_continuousAt
alias mg:=riemannZeta_eq_inv_sub_mul
alias 𝔱:=div_div_eq_mul_div
alias ῧ:=eq_or_lt_of_le
alias Ἅ:=div_pos
alias m3:=mem_ball_zero_iff
alias m4:=isLittleO_log_rpow_atTop
alias m5:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias ᾥ:=mul_one_div
alias Ἔ:=map_sum
alias Ά:=lt_div_iff₀
alias nb:=harmonic_le_one_add_log
alias nm:=differentiableAt_const
alias ᾂ:=isOpen_lt
alias n3:=closure_ball
alias Ἦ:=abs_mul
alias ᾠ:=sub_nonneg
alias Ὓ:=pow_succ
alias og:=zeta_eq_tsum_one_div_nat_add_one_cpow
alias ῃ:=sub_eq_zero
alias ἷ:=pow_mul
alias Ὁ:=pow_add
alias oz:=logDeriv_congr_nhds
alias o0:=analyticOrderAt_mul
alias o9:=tendsto_zero_iff_norm_tendsto_zero
alias 𝕮:=tsum_mul_left
alias pn:=integral_rpow
alias 𝔮:=hasDerivAt_id
alias pq:=dist_triangle
alias 𝕸:=continuous_id
alias p7:=riemannZeta_ne_zero_of_one_lt_re
alias ᾧ:=neg_div
alias qa:=mul_div_cancel₀
alias ὶ:=map_mul
alias qc:=div_mul_cancel₀
alias qj:=LSeries_one_mul_Lseries_moebius
alias qm:=one_le_mul_of_one_le_of_one_le
alias qs:=norm_sub_norm_le
alias qt:=measurable_const
alias qy:=hasDerivAt_ofReal_cpow_const
alias 𝕹:=zero_lt_one
alias q8:=slope_def_field
alias q9:=pow_sum_div_card_le_sum_pow
alias ra:=norm_prod
alias 𝔬:=mul_eq_zero
alias rd:=integrableOn_Ioi_rpow_of_lt
alias rn:=LSeries_one_eq_riemannZeta
alias ro:=sub_eq_add_neg
alias rp:=mul_div_assoc'
alias 𝕲:=neg_abs_le
alias 𝔣:=div_eq_iff
alias se:=riemannZeta_one_ne_zero
alias ᾞ:=one_pow
alias 𝕶:=neg_zero
alias sh:=mul_lt_mul_of_pos_right
alias Ῐ:=lt_or_ge
alias sj:=logDeriv_prod
alias sm:=le_of_forall_pos_le_add
alias sn:=integral_complex_ofReal
alias 𝖇:=div_neg
alias su:=div_le_div₀
alias s3:=tendsto_rpow_neg_atTop
alias s4:=convex_halfSpace_re_gt
alias s5:=analyticOn_riemannZeta
alias tf:=logDeriv_mul
alias tg:=logDeriv_div
alias th:=finsum_mem_coe_finset
alias ti:=dslope_of_ne
alias ub:=tendsto_nhds_unique
alias uc:=one_div_pos
alias Ᾱ:=mul_add
alias ῥ:=abs_pos
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą

section
namespace É
open Complex Finset
open scoped Real
noncomputable def æ (x:ℝ):ℂ:=ϙ (((2*π*x:ℝ):ℂ)*I)
lemma Η (x:ℝ):‖æ x‖=1:=k9 _
lemma Ř (x y:ℝ):æ (x+y)=æ x*æ y:=by
 unfold æ; rw[ ←  ῐ]; congr 1; push_cast; ring
lemma Ὂ (k:ℤ):æ k=1:=by
 unfold æ
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=by push_cast; ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):æ (x+k)=æ x:=by
 rw[Ř,Ὂ,ĝ]
lemma Θ (x:ℝ):æ (-x)=(Ø ℂ) (æ x):=by
 unfold æ
 rw[ ←  m2,ὶ,lr,n1]
 congr 1; push_cast; ring
lemma az7 (d:ℝ):æ d=(Ő (2*π*d):ℂ)+(ľ (2*π*d):ℂ)*I:=by
 unfold æ; rw[Complex.exp_mul_I, ←  Ť, ←  ť]
lemma ᾎ {x y:ℝ} (d:0<x) (q:x ≤ y) (j:y<π):
  Ő y/ľ y ≤ Ő x/ľ x:=by
 have k:0<ľ x:=Ὰ d (by linarith)
 have c:0<ľ y:=Ὰ (by linarith) j
 rw[ħ c k]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (ᾠ.mpr q) (by linarith)
 rw[Real.sin_sub] at h
 linarith
lemma an2 {x:ℝ} (j:0<x) (d:x ≤ π/2):0 ≤ Ő x/ľ x:=
 Ū (Real.cos_nonneg_of_mem_Icc ⟨by linarith,d⟩)
  (Ὰ j (by linarith[Ŗ])).le
lemma an3 {x:ℝ} (g:0<x) (j:x ≤ π/2):Ő x/ľ x ≤ 1/x:=by
 have u:0<ľ x:=Ὰ g (by linarith[Ŗ])
 rw[ħ u g]
 rcases ῧ j with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have k:0<Ő x:=Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩
  have:=Real.lt_tan g h
  rw[Real.tan_eq_sin_div_cos,Ά k] at this
  linarith
lemma ahr {d:ℝ} (x:ľ (π*d)≠0):
  ((-1/2:ℂ)+((-(Ő (π*d)/ľ (π*d))/2:ℝ):ℂ)*I)*(æ d-1)=1:=by
 rw[az7]
 have k:2*π*d=2*(π*d):=by ring
 rw[k,Real.cos_two_mul,Real.sin_two_mul]
 set s:=ľ (π*d)
 set c:=Ő (π*d)
 have j:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply Ὥ
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*j
lemma apx (κ:ℕ → ℝ) (z:ℕ → ℂ) (ñ:∀ j,‖z j‖=1) (K:ℕ)
  (k:∀ j,j+1<K+1 → κ j ≤ κ (j+1)):
  ‖∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
    ≤  κ K-κ 0:=by
 induction K with
 | zero=>
  rw[Α,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K ih=>
  have q:=ih (λ j A ↦ k j (by omega))
  have B:=k K (by omega)
  rw[ἱ]
  have e:∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   push_cast; ring
  rw[e]
  refine (Ś _ _).trans ?_
  rw[ĉ,ñ,ĝ,Ĺ,Ě,abs_of_nonpos (by linarith)]
  linarith
lemma adx (φ:ℕ → ℝ) (K:ℕ) {δ:ℝ} (X:0<δ) (zn:δ ≤ 1/2)
  (hd:∀ j<K,δ ≤ φ (j+1)-φ j∧φ (j+1)-φ j ≤ 1-δ)
  (V:∀ j,j+1<K → φ (j+1)-φ j ≤ φ (j+2)-φ (j+1)):
  ‖∑ j∈Ó (K+1),æ (φ j)‖ ≤ 1+2*(Ő (π*δ)/ľ (π*δ)):=by
 have G:0<π*δ:=Ŭ Ŗ X
 have N:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have Y:=an2 G N
 rcases ό K with rfl | hK
 ·simp[Η]; linarith
 set d:ℕ → ℝ:=λ j ↦ φ (j+1)-φ j with L
 set B:ℝ:=Ő (π*δ)/ľ (π*δ)
 set κ:ℕ → ℝ:=λ j ↦ -(Ő (π*d j)/ľ (π*d j))/2 with hκ
 set z:ℕ → ℂ:=λ j ↦ æ (φ j) with H
 have E:∀ j,‖z j‖=1:=λ j ↦ Η _
 have D:∀ j<K,π*δ ≤ π*d j∧π*d j ≤ π-π*δ:=by
  intro j q
  obtain ⟨F,M⟩:=hd j q
  constructor
  ·exact î F Ŗ.le
  ·have:=î M Ŗ.le; linarith
 have S:∀ j<K,ľ (π*d j)≠0:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  exact (Ὰ (by linarith) (by linarith)).ne'
 have J:∀ j<K,-B/2 ≤ κ j∧κ j ≤ B/2:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  have u1:Ő (π*d j)/ľ (π*d j) ≤ B:=
   ᾎ G F (by linarith)
  have u2:Ő (π-π*δ)/ľ (π-π*δ) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) M (by linarith)
  rw[Real.cos_pi_sub,Real.sin_pi_sub,ᾧ] at u2
  simp only[hκ]
  constructor <;> linarith
 have O:∀ j,j+1<K → κ j ≤ κ (j+1):=by
  intro j q
  obtain ⟨F,_⟩:=D j (by omega)
  obtain ⟨_,W⟩:=D (j+1) q
  have hm:=V j q
  have:Ő (π*d (j+1))/ľ (π*d (j+1)) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) (î (by simpa [L] using hm)
    Ŗ.le) (by linarith)
  simp only[hκ]; linarith
 have Q:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j q
  have U:z (j+1)=z j*æ (d j):=by
   simp only[H,L]; rw[ ←  Ř]; congr 1; ring
  rw[U,show z j*æ (d j)-z j=z j*(æ (d j)-1) by ring,mul_left_comm,
   ahr (S j q),ĝ]
 obtain ⟨k,rfl⟩:∃ k,K=k+1:=⟨K-1,by omega⟩
 have hA:∑ j∈Ó (k+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (k+1)-z 0):=by
  rw[ ←  Ħ,r6 (λ j ↦ z j)]
 have P:∑ j∈Ó (k+1),z j=(-1/2:ℂ)*(z (k+1)-z 0)+
   I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[û rfl (λ j q ↦ Q j (ŏ.mp q)), ←  hA,Ħ,
    ←  ἁ]
  exact û rfl (λ j _ ↦ by ring)
 have C:∑ j∈Ó (k+1+1),z j=
   z (k+1)+(-1/2:ℂ)*(z (k+1)-z 0)+
    I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[ἱ,P]; ring
 have Z:=apx κ z E k (λ j q ↦ O j q)
 set T:=∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j)
 have hT:‖T‖ ≤ (κ k-κ 0)+|κ k|+|κ 0|:=by
  have e:T=(T-(κ k:ℂ)*z (k+1)+(κ 0:ℂ)*z 0)+(κ k:ℂ)*z (k+1)-
    (κ 0:ℂ)*z 0:=by ring
  rw[e]
  refine (Ũ _ _).trans ?_
  refine (Ŝ (Ś _ _) ì).trans ?_
  rw[ĉ,ĉ,E,E,ĝ,ĝ,Ĺ,Ĺ,
   Ě,Ě]
  linarith
 rw[H] at C
 simp only at C
 rw[C]
 have e2:æ (φ (k+1))+(-1/2:ℂ)*(æ (φ (k+1))-æ (φ 0))=
   (1/2:ℂ)*æ (φ (k+1))+(1/2:ℂ)*æ (φ 0):=by ring
 rw[e2]
 refine (Ś _ _).trans ?_
 refine (Ŝ (Ś _ _) ì).trans ?_
 rw[ĉ,ĉ,ĉ,Η,Η,ᾱ]
 have F:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw[F]
 obtain ⟨a1,a2⟩:=J k (by omega)
 obtain ⟨b1,b2⟩:=J 0 (by omega)
 have:(κ k-κ 0)+|κ k|+|κ 0| ≤ 2*B:=by
  rcases abs_cases (κ k) with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 linarith
lemma arp {δ:ℝ} (k:0<δ) (x:δ ≤ 1/2):
  1+2*(Ő (π*δ)/ľ (π*δ)) ≤ 2/δ:=by
 have c:0<π*δ:=Ŭ Ŗ k
 have j:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have h:=an3 c j
 have q:3<π:=ᾝ
 have w:1/(π*δ) ≤ 1/(3*δ):=Ἴ (by positivity) (by nlinarith)
 have B:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=by field_simp; ring
 have A:0 ≤ (4/3-δ)/δ:=Ū (by linarith) k.le
 linarith
lemma 𝓿 (φ:ℕ → ℝ) {A B:ℕ} (J:A ≤ B) {δ:ℝ} (F:0<δ) (E:δ ≤ 1/2)
  (k:ℤ) (K:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (H:∀ n,A ≤ n → n+1<B → φ (n+1)-φ n ≤ φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 set ψ:ℕ → ℝ:=λ j ↦ φ (A+j)-k*(A+j:ℕ)
 have D:=adx ψ (B-A) F E
  (by
   intro j G
   obtain ⟨O,N⟩:=K (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=by ring
   rw[e]; constructor <;> linarith)
  (by
   intro j G
   have h:=H (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have L:A+(j+1)=A+j+1:=by ring
   have M:A+(j+2)=A+j+2:=by ring
   rw[L,M]; linarith)
 have C:∑ n∈Icc A B,æ (φ n)=∑ j∈Ó (B-A+1),æ (ψ j):=by
  rw[ ←  Ὡ,ᾅ]
  rw[show B+1-A=B-A+1 by omega]
  refine û rfl (λ j _ ↦ ?_)
  simp only[ψ]
  rw[ro,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[C]
 exact D.trans (arp F E)
lemma ady (φ:ℕ → ℝ) {A B:ℕ} (j:A ≤ B) {δ:ℝ} (G:0<δ)
  (F:δ ≤ 1/2) (k:ℤ)
  (E:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (D:∀ n,A ≤ n → n+1<B → φ (n+2)-φ (n+1) ≤ φ (n+1)-φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 have g:=𝓿 (λ n ↦ -φ n) j G F (-k-1)
  (by
   intro n C q
   obtain ⟨a,b⟩:=E n C q
   push_cast; constructor <;> linarith)
  (by intro n C q; have:=D n C q; linarith)
 have e:∑ n∈Icc A B,æ (-φ n)=(Ø ℂ) (∑ n∈Icc A B,æ (φ n)):=by
  rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
 rw[e,Ἂ] at g
 exact g
def Ă (φ:ℕ → ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma ᾏ (φ:ℕ → ℝ) {A B:ℕ} {f:ℝ}
  (q:∀ n,A ≤ n → n+2 ≤ B → f ≤ Ă φ (n+1)-Ă φ n):
  ∀ j n,A ≤ n → n+j+1 ≤ B → (j:ℝ)*f ≤ Ă φ (n+j)-Ă φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n k x
  have C:=ih n k (by omega)
  have D:=q (n+j) (by omega) (by omega)
  rw[show n+(j+1)=n+j+1 by ring]
  push_cast; linarith
lemma zo (G:Finset ℕ) (f:G.Nonempty)
  (g:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G):
  G=Icc (G.min' f) (G.max' f):=by
 ext n
 constructor
 ·intro d
  exact ē.mpr ⟨G.min'_le n d,G.le_max' n d⟩
 ·intro d
  rw[ē] at d
  exact g _ (G.min'_mem f) _ (G.max'_mem f) n d.1 d.2
lemma 𝓤 (s:Finset ℕ) (φ:ℕ → ℝ):‖∑ n∈s,æ (φ n)‖ ≤ s.card:=by
 refine (ŀ _ _).trans ?_
 simp[Η]
lemma aeo (G:Finset ℕ) (c:ℝ) (E:0 ≤ c)
  (h:∀ a∈G,∀ b∈G,a ≤ b → (b:ℝ)-a ≤ c):(G.card:ℝ) ≤ c+1:=by
 rcases G.eq_empty_or_nonempty with B | f
 ·rw[B]; simp; linarith
 have k:G.min' f ≤ G.max' f:=G.min'_le _ (G.max'_mem f)
 have C:G ⊆ Icc (G.min' f) (G.max' f):=λ n z ↦ 
  ē.mpr ⟨G.min'_le n z,G.le_max' n z⟩
 have A:=Ž C
 rw[Ὤ] at A
 have H:=h _ (G.min'_mem f) _ (G.max'_mem f) k
 have J:((G.max' f+1-G.min' f:ℕ):ℝ)=(G.max' f:ℝ)-G.min' f+1:=by
  rw[ὁ (by omega)]; push_cast; ring
 have D:(G.card:ℝ) ≤ ((G.max' f+1-G.min' f:ℕ):ℝ):=by exact_mod_cast A
 linarith
lemma 𝓘             (φ : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B) {lam δ : ℝ} (vu   : 0 < lam)
    (uf : 0 < δ) (zn  : δ ≤ 1 / 2)
    (Z : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ Ă φ (n + 1) - Ă φ n) :
    ‖∑ n ∈ Icc A B, æ (φ n)‖ ≤
      1 + (Ă φ (B - 1) - Ă φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have R := ᾏ    φ Z
  have D : ∀ n m, A ≤ n → n ≤ m → m ≤ j → Ă φ n ≤ Ă φ m := by
    intro n m C O hm
    have := R (m - n) n C (by omega)
    rw [show n + (m - n) = m by omega] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
    linarith
  set κ : ℕ → ℤ := λ n ↦  ⌊Ă φ n + δ⌋ with hκ
  have E   : ∀ n m, A ≤ n → n ≤ m → m ≤ j → κ n ≤ κ m := by
    intro n m C O hm
    exact Int.floor_le_floor (by linarith [D n m C O hm])
  have H : ∀ n, (κ n : ℝ) ≤ Ă φ n + δ ∧ Ă φ n + δ < κ n + 1 := λ n ↦ 
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_fiberwise_of_maps_to
    (g := κ) (t := Icc (κ A) (κ j)) (by
      intro n C
      rw [Finset.mem_Icc] at C ⊢
      exact ⟨E   A n ì C.1 C.2, E   n j C.1 C.2 ì⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have yu   : ∀ k : ℤ, ‖∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ ≤ W := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not _ (λ n ↦  Ă φ n < k + δ)]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    set Y := (Icc A j).filter (λ n ↦  κ n = k ∧ Ă φ n < k + δ)
    set Gg := (Icc A j).filter (λ n ↦  κ n = k ∧ ¬ Ă φ n < k + δ)
    have U : ‖∑ n ∈ Y, æ (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (𝓤                  _ _).trans ?_
      refine aeo               Y (2 * δ / lam) (by positivity) ?_
      intro a K b Q X
      simp only [Y, Finset.mem_filter, Finset.mem_Icc] at K Q
      have hg := R (b - a) a K.1.1 (by omega)
      rw [show a + (b - a) = b by omega, Nat.cast_sub X] at hg
      have x1  := (H a).1
      rw [K.2.1] at x1 
      have hk2 := Q.2.2
      rw [le_div_iff₀ vu  ]; linarith
    have hg : ‖∑ n ∈ Gg, æ (φ n)‖ ≤ 2 / δ := by
      rcases Gg.eq_empty_or_nonempty with he | J 
      · rw [he]; simp; positivity
      have y7    : ∀ a ∈ Gg, ∀ b ∈ Gg, ∀ m, a ≤ m → m ≤ b → m ∈ Gg := by
        intro a K b U m M V
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at K U ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have := E   a m K.1.1 M (by omega)
          have := E   m b (by omega) V U.1.2
          omega
        · have := D a m K.1.1 M (by omega)
          intro v7 ; exact K.2.2 (by linarith)
      rw [zo            Gg J  y7   ]
      have S : Gg.min' J  ≤ Gg.max' J  := Gg.min'_le _ (Gg.max'_mem J )
      have T   : ∀ n, Gg.min' J  ≤ n → n ≤ Gg.max' J  → n ∈ Gg := λ n P Z ↦ 
        y7    _ (Gg.min'_mem J ) _ (Gg.max'_mem J ) n P Z
      refine 𝓿           φ S uf zn  k ?_ ?_
      · intro n P L
        have C := T   n P L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := H n
        rw [C.2.1] at this
        change k + δ ≤ Ă φ n ∧ Ă φ n ≤ k + 1 - δ
        constructor
        · push Not at C; exact C.2.2
        · linarith [this.2]
      · intro n P L
        have C := T   (n + 1) (by omega) L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := D n (n + 1) (by have := (T   n P (by omega)); simp only [Gg,
          Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1) (by omega) C.1.2
        simpa [Ă] using this
    linarith
  have a8l    : (((Icc (κ A) (κ j)).card : ℕ) : ℝ) ≤ Ă φ j - Ă φ A + 2 := by
    rw [Int.card_Icc]
    have hle : κ A ≤ κ j := E   A j ì (by omega) ì
    have h0 : (0 : ℤ) ≤ κ j + 1 - κ A := by omega
    have : (((κ j + 1 - κ A).toNat : ℕ) : ℝ) = ((κ j + 1 - κ A : ℤ) : ℝ) := by
      have := congrArg (λ z : ℤ ↦  (z : ℝ)) (Int.toNat_of_nonneg h0)
      exact_mod_cast this
    rw [this]; push_cast
    have a1 := (H A).2
    have a2 := (H j).1
    linarith
  have hW : 0 ≤ W := by positivity
  calc ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n) + æ (φ (j + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ + 1 := by
        refine (norm_add_le _ _).trans ?_; rw [Η     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ j), W) + 1 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (λ k _ ↦  yu   k))
    _ = ((Icc (κ A) (κ j)).card : ℝ) * W + 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ă φ j - Ă φ A + 2) * W + 1 := by gcongr
    _ = _ := by ring
lemma afg (φ:ℕ → ℝ) {A B:ℕ} (G:A+1 ≤ B) {C:ℝ} (E:0<C)
  (L:∀ n,A ≤ n → n+2 ≤ B → C ≤ Ă φ (n+1)-Ă φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ (Ă φ (B-1)-Ă φ A+2)*(6+4/å C):=by
 have U:0 ≤ Ă φ (B-1)-Ă φ A:=by
  have:=ᾏ φ L (B-1-A) A ì (by omega)
  rw[show A+(B-1-A)=B-1 by omega] at this
  have:(0:ℝ) ≤ ((B-1-A:ℕ):ℝ)*C:=by positivity
  linarith
 have F:0<å C:=ὀ.mpr E
 have S:å C^2=C:=ᾲ E.le
 have J:∃ δ:ℝ,0<δ∧δ ≤ 1/2∧2*δ/C+1+2/δ ≤ 5+4/å C:=by
  by_cases K:C ≤ 1/4
  ·refine ⟨å C,F, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=å (1/4) by
     rw[show (1/4:ℝ)=(1/2)^2 by norm_num,ϰ (by norm_num)]]
    exact ϝ K
   ·have Q:=ὧ E.le
    have:2*å C/C=2/å C:=by
     rw[div_eq_div_iff E.ne' F.ne']; linear_combination 2*Q
    rw[this]
    have:4/å C=2/å C+2/å C:=by ring
    linarith
  ·push Not at K
   refine ⟨1/2,by norm_num,ì, ?_⟩
   have R:1/å C ≤ 4:=by
    rw[ĕ F]
    have:(1/4:ℝ) ≤ å C:=by
     rw[show (1/4:ℝ)=å (1/16) by
      rw[show (1/16:ℝ)=(1/4)^2 by norm_num,ϰ (by norm_num)]]
     exact ϝ (by linarith)
    linarith
   have H:2*(1/2)/C=(1/å C)*(1/å C):=by
    rw[div_mul_div_comm,Œ,ὧ E.le]; ring
   rw[H]
   have:(1/å C)*(1/å C) ≤ 4*(1/å C):=
    ą R (by positivity)
   have e:4/å C=4*(1/å C):=by ring
   have O:2/(1/2:ℝ)=4:=by norm_num
   rw[e,O]; linarith
 obtain ⟨δ,P,M,T⟩:=J
 have:=𝓘 φ G E P M L
 have V:0 ≤ 4/å C:=by positivity
 calc ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(2*δ/C+1+2/δ):=
       this
  _ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(5+4/å C):=by gcongr
  _ ≤ _:=by nlinarith
def Ὦ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ă φ (n+1)-Ă φ n
def ἐ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ὦ φ (n+1)-Ὦ φ n
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
noncomputable def Ŀ (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (c:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[ᾯ _ _ (ofReal_ne_zero.mpr c.ne'),p6,Ŵ]
lemma zw (s:ℂ) {n:ℕ} (j:1 ≤ n):
  è (λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ἇ (n:ℝ) (n+1)):=by
 have q:(0:ℝ)<n:=by exact_mod_cast j
 intro x g
 rw[Ἷ (by linarith)] at g
 have k:0<x:=by linarith[g.1]
 apply 𝕰
 apply p4
 ·exact (continuous_ofReal.comp (𝕸.sub Χ)).continuousAt
 ·exact Ĕ x _ (Or.inr k.ne')
lemma 𝓴 {s:ℂ} (J:s≠0) (K:s≠1) {n:ℕ} (E:1 ≤ n):
  Ŀ s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have N:(0:ℝ)<n:=by exact_mod_cast E
 have C:(1-s)≠0:=İ.mpr (ᾆ K)
 set F:ℝ → ℂ:=λ y ↦ (y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with H
 have k:∀ x∈ἇ (n:ℝ) (n+1),ÿ F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x G
  rw[Ἷ (by linarith)] at G
  have B:0<x:=by linarith[G.1]
  have d1:=(qy B.ne' C).div_const (1-s)
  have Ὦ:=((qy B.ne' (neg_ne_zero.mpr J)).const_mul
   (n:ℂ)).div_const s
  refine (d1.add Ὦ).congr_deriv ?_
  have L:(1-s-1:ℂ)=(-s-1)+1:=by ring
  rw[L,ahs B]
  field_simp
  push_cast
  ring
 have j:=(zw s E).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold Ŀ
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt k j]
 simp only[H]
 push_cast
 field_simp
 ring
lemma ᾚ {s:ℂ} (A:0 ≤ s.re) {n:ℕ} (z:1 ≤ n):
  ‖Ŀ s n‖ ≤ (n:ℝ)^(-s.re-1):=by
 have q:(0:ℝ)<n:=by exact_mod_cast z
 have:=gs (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x j
   rw[Set.uIoc_of_le (by linarith)] at j
   have k:0<x:=by linarith[j.1]
   rw[ĉ,Ĺ,Ě,ě k]
   have D:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[j.1,j.2]
   have B:x^(-s-1).re ≤ (n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=by simp
    rw[this]
    exact Ὗ q j.1.le (by linarith)
   calc |x-n| *x^(-s-1).re ≤ 1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=Œ _)
 unfold Ŀ
 simpa using this
lemma alp {s:ℂ} (E:0<s.re) {n:ℕ} (q:1 ≤ n):
  ‖Ŀ s n‖ ≤ ((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have F:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℝ) ≤ n+1:=by linarith
 unfold Ŀ
 refine (intervalIntegral.norm_integral_le_integral_norm j).trans ?_
 have wv:è (λ x:ℝ ↦ x^(-s.re-1)) (ἇ (n:ℝ) (n+1)):=by
  intro x k
  rw[Ἷ j] at k
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith[k.1]))).continuousWithinAt
 have C:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖ ≤ 
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ᾼ j
  ·exact ((zw s q).norm).intervalIntegrable
  ·exact wv.intervalIntegrable
  ·intro x k
   have D:0<x:=by linarith[k.1]
   rw[ĉ,Ĺ,Ě,ě D]
   have G:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[k.1,k.2]
   have:(-s-1).re=-s.re-1:=by simp
   rw[this]
   calc |x-n| *x^(-s.re-1) ≤ 1*x^(-s.re-1):=by gcongr
    _=_:=Œ _
 refine C.trans (ϐ ?_)
 rw[pn (Or.inr ⟨by linarith,by
  rw[Ἷ j]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=by ring
 rw[e]
 have B:-s.re≠0:=by linarith
 field_simp
 ring
lemma aiz {s:ℂ} (F:s≠0) (k:s≠1) {M:ℕ} (A:1 ≤ M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*Ŀ s M:=by
 have q:(0:ℝ)<M:=by exact_mod_cast A
 have j:(M:ℂ)≠0:=by exact_mod_cast q.ne'
 have H:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=by linarith
  exact_mod_cast this.ne'
 have G:(1-s)≠0:=İ.mpr (ᾆ k)
 have J:(s-1)≠0:=İ.mpr k
 have B:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ j,p6,Ŵ]
 have E:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ H,p6,Ŵ]
 have D:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,ώ]
 rw[𝓴 F k A,D,B,E]
 field_simp
 ring
lemma agi {s:ℂ} (q:s≠0) (f:s≠1) {N:ℕ} (v:1 ≤ N) (j:ℕ):
  ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈Ó j,Ŀ s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[show N+(j+1)=(N+j)+1 by ring,ἱ,ih,ἱ,
   aiz q f (show 1 ≤ N+j by omega)]
  push_cast
  rw[show j+N=N+j by ring]
  ring
lemma ad0 {s:ℂ} (z:1<s.re) {N:ℕ} (C:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 have A:s≠0:=by intro h; rw[h] at z; simp at z; linarith
 have D:s≠1:=by intro h; rw[h] at z; simp at z
 have aeh:HasSum (λ k:ℕ ↦ 1/((k:ℂ)+1)^s) (Î s):=by
  rw[og z]
  have:ä (λ k:ℕ ↦ 1/((k:ℂ)+1)^s):=by
   have:=(ά 1).mpr (j7.mpr z)
   simpa using this
  exact this.hasSum
 have ai8:ä (λ k:ℕ ↦ Ŀ s (k+N)):=by
  refine q0 (g:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (ά N).mpr (ᾤ.mpr (by linarith))
  ·intro k; exact ᾚ (by linarith) (by omega)
 have E:ď (λ j ↦ ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  have:=aeh.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (λ j ↦ ?_)
  simp only[Ᾰ,add_comm j N]
 have F:ď (λ j:ℕ ↦ ((N+j:ℕ):ℂ)^(1-s)) Ć (𝓝 0):=by
  rw[o9]
  have h0:ď (λ j:ℕ ↦ ((N+j:ℕ):ℝ)^(-(s.re-1))) Ć (𝓝 0):=by
   have:=(s3 (show 0<s.re-1 by linarith)).comp
    (l6.comp (tendsto_add_atTop_nat N))
   refine this.congr (λ j ↦ ?_)
   simp only[Ᾰ]; push_cast; ring_nf
  refine h0.congr (λ j ↦ ?_)
  have B:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (show 0<N+j by omega)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   ě B]
  congr 1; simp
 have G:ď (λ j ↦ ∑ k∈Ó j,Ŀ s (k+N)) Ć (𝓝 (∑' k,Ŀ s (k+N))):=
  ai8.hasSum.tendsto_sum_nat
 have t4:ď (λ j ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈Ó j,Ŀ s (k+N)) Ć
   (𝓝 (∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,Ŀ s (k+N))):=by
  refine ((ί.add ((ί.sub F).div_const _)).sub
   (ί.mul G))
 have:=ub E (t4.congr (λ j ↦ (agi A D C j).symm))
 rw[this,Ϻ]
def ἓ:Set ℂ:={s | 1/4<s.re∧1<s.im}
lemma yy:IsOpen ἓ:=
 (ᾂ Χ ό).inter
  (ᾂ Χ Complex.continuous_im)
lemma aht:Convex ℝ ἓ:=
 (s4 (1/4)).inter (convex_halfSpace_im_gt 1)
lemma 𝖋 {s:ℂ} (f:s∈ἓ):s≠0∧s≠1:=by
 obtain ⟨_,d⟩:=f
 constructor <;> (intro h; rw[h] at d; simp at d; try linarith)
lemma adb (N k:ℕ) (G:1 ≤ N):
  à ℂ (λ s ↦ Ŀ s (k+N)) ἓ:=by
 have F:1 ≤ k+N:=by omega
 have E:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (show k+N≠0 by omega)
 have C:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=by positivity
  exact_mod_cast this.ne'
 refine DifferentiableOn.congr (f:=λ s:ℂ ↦ 
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  have q:(1-s)≠0:=İ.mpr (ᾆ B)
  apply ὼ
  apply DifferentiableAt.add
  ·apply 𝖉 _ _ q
   ·exact ((ū.const_sub 1).const_cpow (Or.inl C)).sub
     ((ū.const_sub 1).const_cpow (Or.inl E))
   ·exact ū.const_sub 1
  ·apply 𝖉 _ ū z
   exact (((ū.neg).const_cpow (Or.inl C)).sub
    ((ū.neg).const_cpow (Or.inl E))).const_mul _
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  show Ŀ s (k+N)=_
  rw[𝓴 z B F]
lemma 𝓡 {s:ℂ} (B:s∈ἓ) {N:ℕ} (M:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 set g:ℂ → ℂ:=λ s ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,Ŀ s (k+N) with S
 have H:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have zt:õ ℂ Î ἓ:=by
  apply pe _ yy
  intro s B
  exact (𝔩 (𝖋 B).2).differentiableWithinAt
 have hgd:à ℂ g ἓ:=by
  have F:à ℂ (λ s ↦ ∑' k,Ŀ s (k+N)) ἓ:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-(5/4:ℝ)))
    ((ά N).mpr (ᾤ.mpr (by norm_num)))
    (λ k ↦ adb N k M) yy ?_
   intro k s B
   refine (ᾚ (by linarith[B.1]) (by omega)).trans ?_
   apply ĺ
   ·exact_mod_cast (show 1 ≤ k+N by omega)
   ·linarith[B.1]
  intro s B
  obtain ⟨Q,R⟩:=𝖋 B
  have L:s-1≠0:=İ.mpr R
  apply qr
  ·apply DifferentiableWithinAt.add
   ·apply ὼ
    apply mj
    intro k _
    have C:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=by positivity
     exact_mod_cast this.ne'
    apply 𝖉 (nm _) _
    ·exact mm Q |>.mpr C |> λ h ↦ by
      simpa using (mm Q).mpr C
    ·exact ū.const_cpow (Or.inl C)
   ·apply ὼ
    exact ((ū.const_sub 1).const_cpow (Or.inl H)).div
     (ū.sub_const 1) L
  ·exact differentiableWithinAt_id.mul (F s B)
 have G:õ ℂ g ἓ:=hgd.analyticOnNhd yy
 have J:(2+2*I:ℂ)∈ἓ:=by
  constructor <;> norm_num
 have K:Î =ᶠ[𝓝 (2+2*I)] g:=by
  have an4:IsOpen {s:ℂ | 1<s.re}:=ᾂ Χ ό
  filter_upwards[an4.mem_nhds (show (1:ℝ)<(2+2*I:ℂ).re by norm_num)]
   with s B
  exact ad0 B M
 exact zt.eqOn_of_preconnected_of_eventuallyEq G aht.isPreconnected J K B
lemma 𝓪 {s:ℂ} (q:0<s.re) {N:ℕ} (A:1 ≤ N):
  ‖s*∑' k,Ŀ s (k+N)‖ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have hsum:ä (λ k:ℕ ↦ ‖Ŀ s (k+N)‖):=by
  refine ὖ (λ _ ↦ ċ _) (λ k ↦ ᾚ q.le (by omega))
   ((ά N).mpr (ᾤ.mpr (by linarith)))
 rw[ĉ]
 gcongr
 refine (ᾡ hsum).trans ?_
 refine hsum.tsum_le_of_sum_range_le (λ j ↦ ?_)
 have z:∀ k∈Ó j,‖Ŀ s (k+N)‖ ≤ 
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp q (by omega)).trans (ϐ ?_)
  push_cast; ring_nf
 refine (đ z).trans ?_
 rw[ ←  ϸ]
 have:=r0 (λ k ↦ (((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[ϟ]
 have:0 ≤ (((j+N:ℕ):ℝ))^(-s.re):=by positivity
 gcongr
 linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
lemma aw2 {x:ℝ} (k:0<x):
  1/(x+1) ≤ Ñ (x+1)-Ñ x∧Ñ (x+1)-Ñ x ≤ 1/x:=by
 have q:0<x+1:=by linarith
 rw[ ←  ἥ q.ne' k.ne']
 have j:0<(x+1)/x:=by positivity
 constructor
 ·have:=ἠ j
  have e:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  linarith
 ·have:=Ϲ j
  have e:(x+1)/x-1=1/x:=by field_simp; ring
  linarith
lemma aw3 {x:ℝ} (q:0<x):
  1/(x+1)^2 ≤ -(Ñ (x+2)-2*Ñ (x+1)+Ñ x):=by
 have z:0<x+1:=by linarith
 have j:0<x+2:=by linarith
 have e:-(Ñ (x+2)-2*Ñ (x+1)+Ñ x)=
   Ñ ((x+1)^2/(x*(x+2))):=by
  rw[ἥ (by positivity) (by positivity),Ļ q.ne' j.ne',ń]
  push_cast; ring
 rw[e]
 have k:0<(x+1)^2/(x*(x+2)):=by positivity
 have:=ἠ k
 have A:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=by field_simp; ring
 linarith
noncomputable def Ý (c:ℝ) (n:ℕ):ℝ:=c*Ñ n
lemma ap2 {c:ℝ} (q:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  c/((n:ℝ)+1)^2 ≤ Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have h:=aw3 k
 have e:Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n=
   c*(-(Ñ ((n:ℝ)+2)-2*Ñ ((n:ℝ)+1)+Ñ n)):=by
  simp only[Ă,Ý]; push_cast; ring_nf
 rw[e]
 have:=î h q
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _ ≤ _:=this
lemma ᾗ {c:ℝ} (f:0 ≤ c) {n:ℕ} (k:1 ≤ n):
  c/((n:ℝ)+1) ≤ Ă (Ý c) n∧Ă (Ý c) n ≤ c/n:=by
 have j:(0:ℝ)<n:=by exact_mod_cast k
 obtain ⟨z,q⟩:=aw2 j
 have e:Ă (Ý c) n=c*(Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[Ă,Ý]; push_cast; ring
 rw[e]
 constructor
 ·have:=î z f
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _ ≤ _:=this
 ·have:=î q f
  calc _ ≤ c*(1/(n:ℝ)):=this
   _=_:=by ring
lemma alq {c:ℝ} (k:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  Ă (Ý c) (n+1) ≤ Ă (Ý c) n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast j
 have e:∀ m:ℕ,1 ≤ m → Ă (Ý c) m=c*Ñ (((m:ℝ)+1)/m):=by
  intro m A
  have f:(0:ℝ)< m:=by exact_mod_cast A
  simp only[Ă,Ý]; push_cast
  rw[ἥ (by positivity) f.ne']; ring
 rw[e n j,e (n+1) (by omega)]
 apply î _ k
 apply ĥ (by positivity)
 push_cast
 rw[ħ (by positivity) z]
 nlinarith
lemma ἢ {τ:ℝ} (g:4 ≤ τ):
  0<τ^5/(2*π)∧τ^5/(2*π) ≤ τ^5∧τ^5/8 ≤ τ^5/(2*π)∧
   (16:ℝ) ≤ τ^2∧(1024:ℝ) ≤ τ^5:=by
 have k:3<π:=ᾝ
 have d:π<4:=ᾜ
 have c:0<τ:=by linarith
 have j:(1024:ℝ) ≤ τ^5:=by
  have:=Ĉ (by norm_num) g 5; norm_num at this; linarith
 refine ⟨by positivity, ?_, ?_,by nlinarith,j⟩
 ·rw[ĕ (by positivity)]; nlinarith[Ķ c 5]
 ·rw[ħ (by norm_num) (by positivity)]; nlinarith[Ķ c 5]
/-- At the frequency transition, the second-derivative estimate gives a constant after square-root normalization. -/
lemma w843_transition {c : ℝ} {P m : ℕ} (A : 0 < c) (O : 1 ≤ P)
    (H : P+1 ≤ m) (hm : m < 2*P) (low : c ≤ P) (upper : (P:ℝ) ≤ 2*c) :
    ‖∑ n∈Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
 have U : (1 : ℝ) ≤ P := by exact_mod_cast O
 have wa : (0 : ℝ) < P := by linarith
 set q:ℝ:=c/(4*(P:ℝ)^2) with Q
 have B:0<q:=by positivity
 have J:∀ n,P ≤ n → n+2 ≤ m → q ≤ Ă (λ k ↦ -Ý c k) (n+1)-
   Ă (λ k ↦ -Ý c k) n:=by
  intro n hn V
  refine ī ?_ (ap2 A.le (show 1 ≤ n by omega))
  have T:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[Q,ħ (by positivity) (by positivity)]
  have:=Ĉ (by positivity) T 2
  nlinarith
 have L:=afg (λ k ↦ -Ý c k) H B J
 have hD:Ă (λ k ↦ -Ý c k) (m-1)-Ă (λ k ↦ -Ý c k) P ≤ c/P:=by
  have a1:=(ᾗ A.le (show 1 ≤ m-1 by omega)).1
  have a2:=(ᾗ A.le O).2
  have Z:Ă (λ k ↦ -Ý c k) (m-1)=-Ă (Ý c) (m-1):=by simp only[Ă]; ring
  have e2:Ă (λ k ↦ -Ý c k) P=-Ă (Ý c) P:=by simp only[Ă]; ring
  rw[Z,e2]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have K:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ (c/P+2)*(6+4/å q):=by
  have e:∑ n∈Icc P m,æ (Ý c n)=(Ø ℂ) (∑ n∈Icc P m,æ (-Ý c n)):=by
   rw[Ἔ]
   exact û rfl (λ n _ ↦ by rw[Θ,Complex.conj_conj])
  rw[e,Ἂ]
  refine L.trans ?_
  have:0 ≤ 6+4/å q:=by positivity
  exact ą (by linarith) this
 have R:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ĩ (c/P-2)]
 have zr:(4/å q)^2=16/q:=by
  rw[ἀ,ᾲ B.le]; norm_num
 have hY:(6+4/å q)^2 ≤ 72+2*(16/q):=by
  nlinarith[ĩ (6-4/å q)]
 have N:16/q=64*(P:ℝ)^2/c:=by rw[Q]; field_simp; ring
 have G:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have W:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
  calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ ((c/P+2)*(6+4/å q))^2:=
        Ĉ W K 2
   _=(c/P+2)^2*(6+4/å q)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/q)):=
       Ď R hY (by positivity) (by positivity)
   _=_:=by rw[N]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at G
 have ratio : c/P ≤ 1 := (div_le_one wa).2 low
 have ratio₀ : 0 ≤ c/P := by positivity
 have ratio₂ : (c/P)^2 ≤ 1 := by
  nlinarith [mul_nonneg ratio₀ (sub_nonneg.mpr ratio)]
 have quad : (P:ℝ)^2/c ≤ 2*P := by
  apply (div_le_iff₀ A).2
  nlinarith [mul_nonneg wa.le (sub_nonneg.mpr upper)]
 nlinarith

/-- Above twice the frequency, the first-derivative estimate handles all remaining scales. -/
lemma w843_low_frequency {c : ℝ} {P m : ℕ} (C : 0 < c) (Z : 1 ≤ P)
    (E : P ≤ m) (hm : m < 2*P) (low : 2*c ≤ P) (upper : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n∈Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
 have R : (1 : ℝ) ≤ P := by exact_mod_cast Z
 have M : (0 : ℝ) < P := by linarith
 set δ : ℝ := c/(2*P) with B
 have J : 0 < δ := by positivity
 have X : δ ≤ 1/2 := by
  dsimp only [δ]
  apply (div_le_iff₀ (by positivity)).2
  linarith
 have D : (3/2)*c ≤ P := by linarith
 have hd:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ Ý c (n+1)-Ý c n∧
   Ý c (n+1)-Ý c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n N T
  obtain ⟨a,b⟩:=ᾗ C.le (show 1 ≤ n by omega)
  simp only[Ă] at a b
  have W:(P:ℝ) ≤ n:=by exact_mod_cast N
  have O:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,ϟ]
  constructor
  ·refine ī ?_ a
   rw[B,ħ (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n ≤ c/P:=Ş C.le M W
   have h5:c/P+δ ≤ 1:=by
    rw[B]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,ō M]; exact D
   linarith
 have G:=ady (Ý c) E J X 0 hd (by
  intro n N O
  have:=alq C.le (show 1 ≤ n by omega)
  simpa [Ă] using this)
 have F:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ 4*P/c:=by
  refine G.trans (ϐ ?_)
  rw[B]; field_simp; ring
 calc
  ‖∑ n ∈ Icc P m, æ (Ý c n)‖^2 ≤ (4*(P:ℝ)/c)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) F 2
  _ ≤ 4096*(P:ℝ) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos C)]
    nlinarith [mul_nonneg M.le (sub_nonneg.mpr upper)]

/-- All scales above the phase frequency admit a uniform absolute constant after normalization. -/
lemma w843_large_dyadic {c : ℝ} {P m : ℕ} (cpos : 0 < c) (p₀ : 1 ≤ P)
    (left : P ≤ m) (right : m < 2*P) (scale : c ≤ P) (bound : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n ∈ Icc P m, æ (Ý c n)‖ ≤ 64*Real.sqrt (P:ℝ) := by
 have hp : (1 : ℝ) ≤ P := by exact_mod_cast p₀
 have square : ‖∑ n ∈ Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
  rcases eq_or_lt_of_le left with rfl | many
  · simp only [Finset.Icc_self, Finset.sum_singleton, Η, one_pow]
    linarith
  rcases le_total (P:ℝ) (2*c) with near | far
  · exact w843_transition cpos p₀ (by omega) right scale near
  · exact w843_low_frequency cpos p₀ left right far bound
 calc
  ‖∑ n ∈ Icc P m, æ (Ý c n)‖ ≤ Real.sqrt (4096*(P:ℝ)) := Real.le_sqrt_of_sq_le square
  _ = 64*Real.sqrt (P:ℝ) := by
   rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4096)]
   norm_num

end É
end

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą


namespace Fleet687.ClassicalPairs

open Finset Expdb
open scoped FourierTransform

/-- Rescaling a logarithmic phase changes the entire sum by a single unit factor. -/
theorem phase_norm (T : ℝ) {P m : ℕ} (pos : 1 ≤ P) :
    ‖∑ n ∈ Icc P m, É.æ (É.Ý T n)‖ =
      ‖exponentialSumAt Real.log T P P m‖ := by
  have pn : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have factor : (∑ n ∈ Icc P m, É.æ (É.Ý T n)) =
      É.æ (T*Real.log P) * exponentialSumAt Real.log T P P m := by
    rw [exponentialSumAt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have nn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
    calc
      É.æ (É.Ý T n) = É.æ (T*Real.log P + T*Real.log ((n:ℝ)/P)) := by
        congr 1
        rw [É.Ý, Real.log_div nn.ne' pn.ne']
        ring
      _ = É.æ (T*Real.log P) * oscillatory Real.log T P n := by
        rw [É.Ř]
        exact congrArg (fun z : ℂ => É.æ (T*Real.log P) * z) (Real.fourierChar_apply _).symm
  rw [factor, norm_mul, É.Η, one_mul]

/-- Uniform square-root-normalized dyadic sums throughout the Euler–Maclaurin range. -/
theorem all_scales (reflect : BProcessPrinciple) {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ) (P m : ℕ), 1 ≤ T → 1 ≤ P →
      P ≤ m → m < 2*P → (P:ℝ) ≤ 256*T^2 →
      ‖∑ n ∈ Icc P m, É.æ (É.Ý T n)‖ ≤ C * Real.sqrt (P:ℝ) * T^((27:ℝ)/164+ε) := by
  obtain ⟨c, c₁, hsum⟩ := normalized_log_sum reflect loss
  refine ⟨max c 64, c₁.trans (le_max_left _ _), ?_⟩
  intro T P m ht hp left right bound
  have p₁ : (1 : ℝ) ≤ P := by exact_mod_cast hp
  have sq : 0 ≤ Real.sqrt (P:ℝ) := Real.sqrt_nonneg _
  have t₀ : 0 < T := zero_lt_one.trans_le ht
  have hpow : 1 ≤ T^((27:ℝ)/164+ε) := Real.one_le_rpow ht (by linarith)
  rcases le_total (P:ℝ) T with small | large
  · rw [phase_norm T hp]
    have segment : IsDyadicSubinterval (P:ℝ) P m := ⟨le_rfl, by exact_mod_cast right.le⟩
    exact (hsum T P P m p₁ small segment).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) sq) (by positivity))
  · calc
      _ ≤ 64*Real.sqrt (P:ℝ) := É.w843_large_dyadic t₀ hp left right large bound
      _ ≤ max c 64 * Real.sqrt (P:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) sq
      _ ≤ max c 64 * Real.sqrt (P:ℝ) * T^((27:ℝ)/164+ε) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) sq) hpow


end Fleet687.ClassicalPairs


noncomputable section
namespace É
open Complex Finset Filter Metric Topology MeasureTheory
open scoped Real

/-- The dyadic estimate supplied by the two classical exponent pairs and the low-frequency lemmas. -/
def W843DyadicBound (K : ℝ) : Prop :=
  ∀ (T : ℝ) (P m : ℕ), 1 ≤ T → 1 ≤ P → P ≤ m → m < 2*P → (P:ℝ) ≤ 256*T^2 →
   ‖∑ n ∈ Icc P m, æ (Ý T n)‖ ≤ K*Real.sqrt (P:ℝ)*T^((1351:ℝ)/8200)

theorem w843_dyadic_exists (reflect : Expdb.BProcessPrinciple) : ∃ K : ℝ, 1 ≤ K ∧ W843DyadicBound K := by
 have h := Fleet687.ClassicalPairs.all_scales reflect (ε := (1:ℝ)/8200) (by norm_num)
 have e : (27:ℝ)/164 + 1/8200 = 1351/8200 := by norm_num
 simpa only [W843DyadicBound, e] using h

lemma ai0 (a:ℕ → ℝ) (w:ℕ → ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈Ó (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)+
    ∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[ἱ,ih,ἱ (λ j ↦ ((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   ἱ (λ i ↦ w (P+i)) (J+1)]
  rw[show P+(J+1)=P+J+1 by ring]
  push_cast
  ring
lemma 𝓼 (a:ℕ → ℝ) (w:ℕ → ℂ) {P Q:ℕ} (C:P ≤ Q)
  (q:∀ n,P ≤ n → n ≤ Q → 0 ≤ a n) (D:∀ n,P ≤ n → n<Q → a (n+1) ≤ a n)
  {K:ℝ} (A:∀ m,P ≤ m → m ≤ Q → ‖∑ n∈Icc P m,w n‖ ≤ K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖ ≤ a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,by omega⟩
 have u:∀ (f:ℕ → ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈Ó (j+1),f (P+i):=by
  intro f j
  rw[ ←  Ὡ,ᾅ]
  rw[show P+j+1-P=j+1 by omega]
 have G:0 ≤ K:=(ċ _).trans (A P ì (by omega))
 rw[u,ai0]
 refine (Ś _ _).trans ?_
 have k:∀ j,j ≤ J → ‖∑ i∈Ó (j+1),w (P+i)‖ ≤ K:=by
  intro j z
  have:=A (P+j) (by omega) (by omega)
  rwa[u] at this
 have H:‖(a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)‖ ≤ a (P+J)*K:=by
  rw[ĉ,Ĺ,Ě,ġ (q _ (by omega) ì)]
  exact î (k J ì) (q _ (by omega) ì)
 have E:‖∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i)‖
    ≤  ∑ j∈Ó J,(a (P+j)-a (P+j+1))*K:=by
  refine (ŀ _ _).trans (đ (λ j z ↦ ?_))
  have z:=ŏ.mp z
  have B:0 ≤ a (P+j)-a (P+j+1):=by
   have:=D (P+j) (by omega) (by omega); linarith
  rw[ĉ,Ĺ,Ě,ġ B]
  exact î (k j z.le) B
 have F:∑ j∈Ó J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[ ←  Ἱ]
  have:=r0 (λ j ↦ a (P+j)) J
  simp only[ŵ] at this
  rw [show ∑ j∈Ó J,(a (P+j)-a (P+j+1))=
      ∑ j∈Ó J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[F] at E
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=by ring
 linarith
lemma ῳ {n:ℕ} (z:1 ≤ n) (t:ℝ):
  1/(n:ℂ)^((1/2:ℂ)+t *I)=
   ((1/å n:ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(1/2:ℂ)=((å n:ℝ):ℂ):=by
  rw[Ἵ,𝕻 k.le]; push_cast; ring_nf
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A]
 unfold æ Ý
 have D:(å n:ℂ)≠0:=by
  exact_mod_cast (ὀ.mpr k).ne'
 have q:(((2*π*-(t/(2*π)*Ñ n):ℝ):ℂ)*I)=
   -(((t *Ñ n:ℝ):ℂ)*I):=by
  push_cast; field_simp
 rw[q,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝖛 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),2^j ≤ n∧n<2^(j+1):=by
 intro n d
 simp only[ú,ē] at d
 obtain ⟨⟨k,_⟩,h2⟩:=d
 constructor
 ·rw[ ←  h2]; exact n6 2 (by omega)
 ·rw[ ←  h2]; exact Nat.lt_pow_succ_log_self (by norm_num) n
lemma w843_dirichlet {K τ:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (Y:4 ≤ τ) {N:ℕ} (hN:(N:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc 1 N,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 
   (K*(τ^5)^((1351:ℝ)/8200))*(Ī 2 N+1):=by
 set amp : ℝ := K*(τ^5)^((1351:ℝ)/8200)
 have K₀ : 0 ≤ K := by linarith
 have amp₀ : 0 ≤ amp := by dsimp only [amp]; positivity
 set c:=τ^5/(2*π) with hc
 have X:0<τ:=by linarith
 rw[ ←  ὢ (g:=λ n ↦ Ī 2 n) (t:=Ó (Ī 2 N+1))
  (by
   intro n C
   simp only[ē] at C
   exact ŏ.mpr (o3 (ᾣ C.2)))]
 refine (ŀ _ _).trans ?_
 have Z:∀ j,‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
   1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ amp:=by
  intro j
  set G:=(Icc 1 N).filter (λ n ↦ Ī 2 n=j) with M
  rcases G.eq_empty_or_nonempty with V | k
  ·rw[V,ῆ,Ἇ]; positivity
  have Q:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a W b T m D J
   simp only[M,ú,ē] at W T ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ᾣ (b:=2) D
   have:=ᾣ (b:=2) J
   omega
  rw[zo G k Q]
  set p:=G.min' k
  set q:=G.max' k
  have hp:=𝖛 N j p (G.min'_mem k)
  have hq:=𝖛 N j q (G.max'_mem k)
  have E:p ≤ q:=G.min'_le _ (G.max'_mem k)
  have A:=G.min'_mem k
  have L:=G.max'_mem k
  simp only[M,ú,ē] at A L
  have B:1 ≤ p:=A.1.1
  have hq2:q<2*p:=by
   have:2^(j+1)=2*2^j:=by ring
   omega
  have H:(p:ℝ) ≤ 2*τ^10:=by
   have:(p:ℝ) ≤ N:=by exact_mod_cast A.1.2
   linarith
  have R:∀ n∈Icc p q,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)=
    ((1/å n:ℝ):ℂ)*æ (-Ý c n):=by
   intro n C
   rw[ē] at C
   exact ῳ (by omega) _
  rw[û rfl R]
  have cfacts := ἢ Y
  have cpos : 0 < c := by simpa only [hc] using cfacts.1
  have c₁ : 1 ≤ c := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   linarith [cfacts.2.2.2.2]
  have upper : (p:ℝ) ≤ 256*c^2 := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   have sq := pow_le_pow_left₀ (show 0 ≤ τ^5/8 by positivity) hsmall 2
   nlinarith [show τ^10 = (τ^5)^2 by ring, sq_nonneg c]
  have power : c^((1351:ℝ)/8200) ≤ (τ^5)^((1351:ℝ)/8200) := by
   apply Real.rpow_le_rpow cpos.le _ (by norm_num)
   simpa only [hc] using cfacts.2.1
  have F : ∀ m, p ≤ m → m ≤ q → ‖∑ n ∈ Icc p m, æ (-Ý c n)‖ ≤ å p * amp := by
   intro m lower upperM
   have conjugate : ∑ n ∈ Icc p m, æ (-Ý c n) = (Ø ℂ) (∑ n ∈ Icc p m, æ (Ý c n)) := by
    rw [Ἔ]
    exact û rfl (fun n _ ↦ Θ _)
   rw [conjugate, Ἂ]
   calc
    _ ≤ K*å p*c^((1351:ℝ)/8200) := estimate c p m c₁ B lower (by omega) upper
    _ ≤ K*å p*(τ^5)^((1351:ℝ)/8200) :=
      mul_le_mul_of_nonneg_left power (mul_nonneg K₀ (Real.sqrt_nonneg _))
    _ = å p * amp := by dsimp only [amp]; ring
  have:=𝓼 (λ n ↦ 1/å n) (λ n ↦ æ (-Ý c n)) E
   (λ n _ _ ↦ by positivity)
   (λ n C _ ↦ by
    have U:(0:ℝ)<å n:=ὀ.mpr (by exact_mod_cast (show 0<n by omega))
    apply Ἴ U
    exact ϝ (by push_cast; linarith))
   F
  refine this.trans ?_
  have zc:(0:ℝ)<p:=by exact_mod_cast B
  have O:0<å p:=ὀ.mpr zc
  have cancel : 1/å p*(å p*amp) = amp := by field_simp
  exact cancel.le
 calc ∑ j∈Ó (Ī 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
       1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖
    ≤  ∑ j∈Ó (Ī 2 N+1),amp:=đ (λ j _ ↦ Z j)
  _=_:=by rw[ķ,Ἥ,Ł]; push_cast; ring
lemma w843_truncated_zeta {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (Y:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   K*t^((1351:ℝ)/8200)*(Ī 2 ⌈t^2⌉₊+1)+6:=by
 have q:0<t:=by linarith
 set τ:ℝ:=t^((5:ℕ)⁻¹:ℝ) with P
 have j:τ^5=t:=ΰ q.le (by norm_num)
 have W:0<τ:=Ἆ q _
 have F:4 ≤ τ:=by
  have:(4:ℝ)^5 ≤ τ^5:=by rw[j]; norm_num; linarith
  exact (ὄ (by norm_num) W.le (by norm_num)).mp this
 set N:ℕ:=⌈t^2⌉₊ with L
 have C:t^2 ≤ N:=Ϡ _
 have M:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have O:(1:ℝ) ≤ t^2:=by nlinarith
 have B:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have D:(0:ℝ)<N:=by exact_mod_cast B
 set s:ℂ:=(1/2:ℂ)+t *I with z
 have H:s.re=1/2:=by simp[z]
 have G:s.im=t:=by simp[z]
 have J:s∈ἓ:=⟨by rw[H]; norm_num,by rw[G]; linarith⟩
 rw[𝓡 J B]
 have A:∑ k∈Ó N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ὡ,ᾅ,
   show N+1-1=N by omega]
  refine û rfl (λ k _ ↦ ?_)
  push_cast; ring_nf
 have u5:‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1):=by
  rw[A]
  have E:s=(1/2:ℂ)+((τ^5:ℝ):ℂ)*I:=by rw[z,j]
  rw[E]
  have lim : (N:ℝ) ≤ 2*τ^10 := by
   have : (2:ℝ)*τ^10 = 2*t^2 := by rw [← j]; ring
   rw [this]; linarith
  simpa only [j] using w843_dirichlet Kpos estimate F lim
 have Q:å N ≤ 2*t:=by
  have:å N ≤ å ((2*t)^2):=ϝ (by nlinarith)
  rwa[ϰ (by linarith)] at this
 have base_le_root:t ≤ å N:=by
  have:å (t^2) ≤ å N:=ϝ C
  rwa[ϰ q.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 2:=by
  rw[ź,ó B]
  have S:(1-s).re=1/2:=by simp[z]; norm_num
  rw[S, ←  Ἵ]
  have Z:t ≤ ‖s-1‖:=by
   have:=ň (s-1)
   have e:(s-1).im=t:=by simp[z]
   rw[e,Ċ q] at this; exact this
  rw[ĕ (by linarith)]
  linarith
 have X:‖s*∑' k,Ŀ s (k+N)‖ ≤ 4:=by
  refine (𝓪 (by rw[H]; norm_num) B).trans ?_
  rw[H]
  have T:‖s‖ ≤ 2*t:=by
   rw[z]
   refine (Ś _ _).trans ?_
   rw[ĉ,ᾱ,ĝ,Ĺ,Ě,
    Ċ q]
   have:‖(1/2:ℂ)‖=1/2:=by norm_num
   rw[this]; linarith
  have V:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
   rw[Ἶ D.le, ←  Ἵ, ←  ώ]
   exact Ἴ q base_le_root
  calc ‖s‖*((N:ℝ)^(-(1/2:ℝ))/(1/2)) ≤ (2*t)*((1/t)/(1/2)):=by
        gcongr
   _=4:=by field_simp; ring
 calc ‖∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,Ŀ s (k+N)‖
    ≤  ‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,Ŀ s (k+N)‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1)+2+4:=by gcongr
  _=_:=by ring
lemma w843_zeta_log_bound {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (D:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t:=by
 have A:0<t:=by linarith
 have h:=w843_truncated_zeta Kpos estimate D
 set N:ℕ:=⌈t^2⌉₊ with E
 have F:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have k:0<N:=by
  have:(0:ℝ)<N:=ἰ (by positivity) (Ϡ (t^2))
  exact_mod_cast this
 have B:(2:ℝ)/3<Ñ 2:=by
  have:=ὠ; linarith
 have q:6 ≤ Ñ t:=by
  have O:Ù 6 ≤ 1024:=by
   have:=ὣ
   have e:Ù 6=Ù 1^6:=by rw[ ←  Ο]; norm_num
   rw[e]
   calc Ù 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=by norm_num
  rw[Ὣ A]; linarith
 have J:(Ī 2 N:ℝ)*Ñ 2 ≤ Ñ 2+2*Ñ t:=by
  have z:2^Ī 2 N ≤ N:=n6 2 k.ne'
  have H:((2:ℝ)^Ī 2 N) ≤ N:=by exact_mod_cast z
  have:=ĥ (by positivity) H
  rw[ń] at this
  have f:(N:ℝ) ≤ 2*t^2:=by nlinarith
  have:=this.trans (ĥ (by exact_mod_cast k) f)
  rw[Ļ (by norm_num) (by positivity),ń] at this
  push_cast at this; linarith
 have G:(Ī 2 N:ℝ)+1 ≤ 4*Ñ t:=by
  have L:(0:ℝ) ≤ Ī 2 N:=by positivity
  have:(Ī 2 N:ℝ) ≤ 1+3*Ñ t:=by
   by_contra j
   push Not at j
   have:(1+3*Ñ t)*Ñ 2<(Ī 2 N:ℝ)*Ñ 2:=
    sh j (by linarith)
   nlinarith
  linarith
 have p₁ : 1 ≤ t^((1351:ℝ)/8200) := Real.one_le_rpow (by linarith) (by norm_num)
 have K₀ : 0 ≤ K := by linarith
 have main₁ : 1 ≤ t^((1351:ℝ)/8200)*Ñ t :=
  one_le_mul_of_one_le_of_one_le p₁ (by linarith)
 calc
  _ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1)+6 := h
  _ ≤ K*t^((1351:ℝ)/8200)*(4*Ñ t)+6 := by gcongr
  _ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t := by nlinarith


lemma w843_critical_33_200 (bound : ∃ K : ℝ, 1 ≤ K ∧ W843DyadicBound K) :∃ K:ℝ,1 ≤ K∧∀ t:ℝ,
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ K*(|t|+3)^((33:ℝ)/200):=by
 obtain ⟨K, Kpos, estimate⟩ := bound
 have K₀ : 0 ≤ K := by linarith
 have coeff : 0 ≤ 4*K+6 := by linarith
 have J:è (λ t:ℝ ↦ Î ((1/2:ℂ)+t *I)) (ż (-1024) 1024):=by
  intro t _
  have E:(1/2:ℂ)+t *I≠1:=by
   intro h; have:=ĸ Ἲ h; simp at this
  have hc:â (λ t:ℝ ↦ (1/2:ℂ)+t *I):=by fun_prop
  exact ((𝔩 E).continuousAt.comp
   (f:=λ t:ℝ ↦ (1/2:ℂ)+t *I) hc.continuousAt).continuousWithinAt
 obtain ⟨k,L⟩:=isCompact_Icc.exists_bound_of_continuousOn J
 have z:∀ t:ℝ,1024 ≤ t → ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=by
  intro t D
  have B:0<t:=by linarith
  have h:=w843_zeta_log_bound Kpos estimate D
  have N:Ñ t ≤ 4100*t^((1:ℝ)/4100):=by
   have:=np B.le (show (0:ℝ)<1/4100 by norm_num)
   linarith[show t^((1:ℝ)/4100)/(1/4100)=4100*t^((1:ℝ)/4100) by ring]
  have F:t^((1351:ℝ)/8200)*t^((1:ℝ)/4100)=t^((33:ℝ)/200):=by
   rw[ ←  œ B]; norm_num
  have P:t^((33:ℝ)/200) ≤ (|t|+3)^((33:ℝ)/200):=by
   apply ϲ B.le _ (by norm_num)
   rw[Ċ B]; linarith
  have M:0 ≤ t^((1351:ℝ)/8200):=by positivity
  calc ‖Î ((1/2:ℂ)+t *I)‖ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t:=h
   _ ≤ (4*K+6)*t^((1351:ℝ)/8200)*(4100*t^((1:ℝ)/4100)):=by gcongr
   _=(4100*(4*K+6))*t^((33:ℝ)/200):=by rw[ ←  F]; ring
   _ ≤ _:=by gcongr
 refine ⟨max (4100*(4*K+6)) (max k 1),by simp,λ t ↦ ?_⟩
 have Q:(1:ℝ) ≤ (|t|+3)^((33:ℝ)/200):=
  Ἠ (by linarith[Ŕ t]) (by norm_num)
 have H:((4100*(4*K+6)):ℝ) ≤ max (4100*(4*K+6)) (max k 1):=ğ _ _
 rcases ų t (-1024) with D | D
 ·have hc:(1/2:ℂ)+t *I=(Ø ℂ) ((1/2:ℂ)+((-t:ℝ):ℂ)*I):=by
   apply Ὥ <;> simp
  rw[hc,riemannZeta_conj,Ἂ]
  have:=z (-t) (by linarith)
  rw[ſ] at this
  calc _ ≤ (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=this
   _ ≤ _:=by gcongr
 rcases ų t 1024 with q | q
 ·have G:=L t ⟨D.le,q⟩
  have:k ≤ max (4100*(4*K+6)) (max k 1):=le_max_of_le_right (ğ _ _)
  calc _ ≤ k:=G
   _ ≤ max (4100*(4*K+6)) (max k 1):=this
   _=max (4100*(4*K+6)) (max k 1)*1:=(ĝ _).symm
   _ ≤ _:=by gcongr
 ·calc _ ≤ (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=z t q.le
   _ ≤ _:=by gcongr


end É
end


namespace Fleet687.Analytic

/-- The van der Corput B-process implies the fixed critical-line exponent 33/200. -/
theorem criticalLineOfBProcess (reflect : FourierBProcess) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
      ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200) :=
  É.w843_critical_33_200 (É.w843_dyadic_exists (show Expdb.BProcessPrinciple from reflect))

end Fleet687.Analytic

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H3 := Fleet687.Analytic.criticalLineOfBProcess
