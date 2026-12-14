import Mathlib.Algebra.Lie.Classical
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

namespace OMA.S_mo_358242

section WeightSpaces

variable {K g V : Type*} [Field K] [LieRing g] [LieAlgebra K g]
  [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]

def weightSpace (h : LieSubalgebra K g) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (μ : h → K) : Submodule K V where
  carrier := {v : V | ∀ x : h, ⁅(x : g), v⁆ = μ x • v}
  add_mem' {u v} hu hv x := by
    change ⁅(x : g), u + v⁆ = μ x • (u + v)
    rw [lie_add, hu x, hv x, smul_add]
  zero_mem' x := by
    change ⁅(x : g), (0 : V)⁆ = μ x • (0 : V)
    rw [lie_zero, smul_zero]
  smul_mem' c {v} hv x := by
    change ⁅(x : g), c • v⁆ = μ x • (c • v)
    rw [lie_smul, hv x, smul_comm]

def genEigenspaceSubmodule (Ω : LieModuleHom K g V V) (α : K) : LieSubmodule K g V where
  carrier := {v : V | ∃ r : ℕ, ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ r) v = 0}
  add_mem' {u v} hu hv := by
    rcases hu with ⟨r, hr⟩
    rcases hv with ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    rw [map_add]
    have h1 : ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ (r + s)) u = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, hr, map_zero]
    have h2 : ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ (r + s)) v = 0 := by
      rw [pow_add, Module.End.mul_apply, hs, map_zero]
    rw [h1, h2, add_zero]
  zero_mem' := ⟨0, rfl⟩
  smul_mem' c {v} hv := by
    rcases hv with ⟨r, hr⟩
    exact ⟨r, by rw [map_smul, hr, smul_zero]⟩
  lie_mem {x v} hv := by
    rcases hv with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hcomm : ∀ n : ℕ, ∀ w : V,
        ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ n) ⁅x, w⁆ =
          ⁅x, ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ n) w⁆ := by
      intro n
      induction n with
      | zero => intro w; rfl
      | succ n ih =>
        intro w
        rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie, lie_sub, lie_smul]
    rw [hcomm r v, hr, lie_zero]

end WeightSpaces

section VermaM0

abbrev sl2Q := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

def sl2H : sl2Q :=
  ⟨!![1, 0; 0, -1], by
    show Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) = 0
    simp [Matrix.trace]⟩

def sl2E : sl2Q :=
  ⟨!![0, 1; 0, 0], by
    show Matrix.trace (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = 0
    simp [Matrix.trace]⟩

def sl2F : sl2Q :=
  ⟨!![0, 0; 1, 0], by
    show Matrix.trace (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = 0
    simp [Matrix.trace]⟩

noncomputable def vermaH : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun k : ℕ => (-2 * (k : ℚ)) • Finsupp.single k (1 : ℚ))

noncomputable def vermaF : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun k : ℕ => Finsupp.single (k + 1) (1 : ℚ))

noncomputable def vermaE : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun k : ℕ =>
    match k with
    | 0 => 0
    | n + 1 => (-(((n + 1 : ℕ) : ℚ) * (n : ℚ))) • Finsupp.single n (1 : ℚ))

noncomputable def sl2Act (X : sl2Q) (u : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  X.1 0 0 • vermaH u + X.1 0 1 • vermaE u + X.1 1 0 • vermaF u

noncomputable instance vermaM0LieRingModule : LieRingModule sl2Q (ℕ →₀ ℚ) where
  bracket := sl2Act
  add_lie X Y u := by
    change (X.1 + Y.1) 0 0 • vermaH u + (X.1 + Y.1) 0 1 • vermaE u +
        (X.1 + Y.1) 1 0 • vermaF u =
      (X.1 0 0 • vermaH u + X.1 0 1 • vermaE u + X.1 1 0 • vermaF u) +
      (Y.1 0 0 • vermaH u + Y.1 0 1 • vermaE u + Y.1 1 0 • vermaF u)
    simp only [Matrix.add_apply, add_smul]
    abel
  lie_add X u v := by
    simp only [sl2Act, map_add, smul_add]
    abel
  leibniz_lie X Y u := by
    have hHE : vermaH.comp vermaE - vermaE.comp vermaH = (2 : ℚ) • vermaE := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero =>
        simp [vermaH, vermaE]
      | succ n =>
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          Finsupp.lsingle_apply, vermaH, vermaE, Finsupp.linearCombination_single,
          map_smul, smul_smul]
        rw [← sub_smul]
        congr 1
        push_cast
        ring
    have hHF : vermaH.comp vermaF - vermaF.comp vermaH = (-2 : ℚ) • vermaF := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Finsupp.lsingle_apply, vermaH, vermaF, Finsupp.linearCombination_single,
        one_smul, map_smul, smul_smul]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
    have hEF : vermaE.comp vermaF - vermaF.comp vermaE = vermaH := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero =>
        simp [vermaH, vermaE, vermaF]
      | succ n =>
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
          vermaH, vermaE, vermaF, Finsupp.linearCombination_single, one_smul,
          map_smul, smul_smul]
        rw [← sub_smul]
        congr 1
        push_cast
        ring
    have htrX : X.1 1 1 = -X.1 0 0 := by
      have h : Matrix.trace X.1 = 0 := X.2
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
      linarith
    have htrY : Y.1 1 1 = -Y.1 0 0 := by
      have h : Matrix.trace Y.1 = 0 := Y.2
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
      linarith
    have hc00 : (⁅X, Y⁆ : sl2Q).1 0 0 = X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0 := by
      change (X.1 * Y.1 - Y.1 * X.1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hc01 : (⁅X, Y⁆ : sl2Q).1 0 1 = 2 * (X.1 0 0 * Y.1 0 1 - Y.1 0 0 * X.1 0 1) := by
      change (X.1 * Y.1 - Y.1 * X.1) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, htrX, htrY]
      ring
    have hc10 : (⁅X, Y⁆ : sl2Q).1 1 0 = -2 * (X.1 0 0 * Y.1 1 0 - Y.1 0 0 * X.1 1 0) := by
      change (X.1 * Y.1 - Y.1 * X.1) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, htrX, htrY]
      ring
    have hHEu : vermaH (vermaE u) - vermaE (vermaH u) = (2 : ℚ) • vermaE u :=
      congrFun (congrArg DFunLike.coe hHE) u
    have hHFu : vermaH (vermaF u) - vermaF (vermaH u) = (-2 : ℚ) • vermaF u :=
      congrFun (congrArg DFunLike.coe hHF) u
    have hEFu : vermaE (vermaF u) - vermaF (vermaE u) = vermaH u :=
      congrFun (congrArg DFunLike.coe hEF) u
    have hHE' : vermaH (vermaE u) = vermaE (vermaH u) + (2 : ℚ) • vermaE u :=
      eq_add_of_sub_eq' hHEu
    have hHF' : vermaH (vermaF u) = vermaF (vermaH u) + (-2 : ℚ) • vermaF u :=
      eq_add_of_sub_eq' hHFu
    have hEF' : vermaE (vermaF u) = vermaF (vermaE u) + vermaH u :=
      eq_add_of_sub_eq' hEFu
    simp only [sl2Act, hc00, hc01, hc10, map_add, map_smul, smul_add, smul_smul,
      hHE', hHF', hEF']
    module

noncomputable instance vermaM0LieModule : LieModule ℚ sl2Q (ℕ →₀ ℚ) where
  smul_lie c X u := by
    change (c • X.1) 0 0 • vermaH u + (c • X.1) 0 1 • vermaE u +
        (c • X.1) 1 0 • vermaF u =
      c • (X.1 0 0 • vermaH u + X.1 0 1 • vermaE u + X.1 1 0 • vermaF u)
    simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul]
  lie_smul c X u := by
    change sl2Act X (c • u) = c • sl2Act X u
    simp only [sl2Act, map_smul, smul_add, smul_smul]
    simp [mul_comm]

def vermaProperSub : LieSubmodule ℚ sl2Q (ℕ →₀ ℚ) where
  carrier := {u : ℕ →₀ ℚ | u 0 = 0}
  add_mem' {u v} hu hv := by
    change (u + v) 0 = 0
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {u} hu := by
    change (c • u) 0 = 0
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu, mul_zero]
  lie_mem {X u} _ := by
    change (sl2Act X u) 0 = 0
    have hH0 : (Finsupp.lapply 0).comp vermaH = 0 := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero => simp [vermaH]
      | succ n => simp [vermaH, Finsupp.single_eq_of_ne]
    have hE0 : (Finsupp.lapply 0).comp vermaE = 0 := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero => simp [vermaE]
      | succ n =>
        cases n with
        | zero => simp [vermaE]
        | succ m => simp [vermaE, Finsupp.single_eq_of_ne]
    have hF0 : (Finsupp.lapply 0).comp vermaF = 0 := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      simp [vermaF, Finsupp.single_eq_of_ne]
    have h1 : vermaH u 0 = 0 := congrFun (congrArg DFunLike.coe hH0) u
    have h2 : vermaE u 0 = 0 := congrFun (congrArg DFunLike.coe hE0) u
    have h3 : vermaF u 0 = 0 := congrFun (congrArg DFunLike.coe hF0) u
    simp [sl2Act, h1, h2, h3]

noncomputable def vermaCasimir (u : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  (1 / 2 : ℚ) • vermaH (vermaH u) + vermaH u + (2 : ℚ) • vermaF (vermaE u)

end VermaM0

theorem main :
    (∀ {K g V : Type*} [Field K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
        [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
        (h : LieSubalgebra K g)
        (_hspan : (⨆ μ : h → K, weightSpace h V μ) = ⊤)
        (_hfin : ∀ μ : h → K, Module.Finite K (weightSpace h V μ))
        (Ω : LieModuleHom K g V V),
        (∀ μ : h → K, ∀ v ∈ weightSpace h V μ, Ω v ∈ weightSpace h V μ) ∧
        (∀ v : V, ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W) ∧
        (iSupIndep (genEigenspaceSubmodule Ω) ∧
          (⨆ α : K, genEigenspaceSubmodule Ω α) = ⊤) ∧
        (Nontrivial V →
          (∀ U W : LieSubmodule K g V, IsCompl U W → U = ⊥ ∨ W = ⊥) →
          ∃! a : K, ∀ v : V, ∃ r : ℕ, ((Ω.toLinearMap - a • (1 : Module.End K V)) ^ r) v = 0)) ∧
    (∀ {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
        [AddCommGroup V] [Module K V]
        (B : LinearMap.BilinForm K E) (_hB : B.IsSymm) (lam mu rho : E),
        (B (lam + rho) (lam + rho) - B (mu + rho) (mu + rho) =
          2 * B (lam + rho) (lam - mu) - B (lam - mu) (lam - mu)) ∧
        (B (lam + rho) (lam + rho) = B (mu + rho) (mu + rho) ↔
          2 * B (lam + rho) (lam - mu) = B (lam - mu) (lam - mu)) ∧
        (∀ (T : Module.End K V) (a : K) (v₁ v₂ : V),
          (∀ v : V, ∃ r : ℕ, ((T - a • (1 : Module.End K V)) ^ r) v = 0) →
          v₁ ≠ 0 → v₂ ≠ 0 →
          T v₁ = (B (lam + rho) (lam + rho) - B rho rho) • v₁ →
          T v₂ = (B (mu + rho) (mu + rho) - B rho rho) • v₂ →
          2 * B (lam + rho) (lam - mu) = B (lam - mu) (lam - mu))) ∧
    (let v₀ : ℕ →₀ ℚ := Finsupp.single 0 1
     let v₁ : ℕ →₀ ℚ := Finsupp.single 1 1
     v₀ ≠ 0 ∧ v₁ ≠ 0 ∧
     ⁅sl2E, v₀⁆ = 0 ∧ ⁅sl2H, v₀⁆ = (0 : ℚ) • v₀ ∧
     ⁅sl2E, v₁⁆ = 0 ∧ ⁅sl2H, v₁⁆ = (-2 : ℚ) • v₁ ∧
     ⁅sl2F, v₀⁆ = v₁ ∧
     vermaProperSub ≠ ⊥ ∧ vermaProperSub ≠ ⊤ ∧
     (¬ ∃ W : LieSubmodule ℚ sl2Q (ℕ →₀ ℚ), IsCompl vermaProperSub W) ∧
     (∀ u : ℕ →₀ ℚ, vermaCasimir u = 0)) := by
  sorry

end OMA.S_mo_358242
