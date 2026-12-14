import OMAStatements.S_mo_290260
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct DirectSum

namespace OMA.X290260
open OMA.S_mo_290260

variable {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
  {B : Type} [CommRing B] [Algebra R B]
  (𝒜 : G → Submodule R B) [GradedRing 𝒜]

lemma coact_of_mem {g : G} {x : B} (hx : x ∈ 𝒜 g) :
    coact 𝒜 x = x ⊗ₜ[R] Finsupp.single g (1 : R) := by
  simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
      (DirectSum.lof R G (fun i => 𝒜 i) g ⟨x, hx⟩) = _
  simp [DirectSum.toModule_lof]

noncomputable def proj (g : G) : B ⊗[R] (G →₀ R) →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap ∘ₗ (Finsupp.lapply g).lTensor B

lemma proj_tmul (g : G) (x : B) (f : G →₀ R) : proj g (x ⊗ₜ[R] f) = f g • x := by
  simp [proj]

lemma proj_coact (g : G) (b : B) :
    proj g (coact 𝒜 b) = (DirectSum.decompose 𝒜 b g : B) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
    rw [coact_of_mem 𝒜 x.2, proj_tmul]
    by_cases h : i = g
    · subst h; simp [DirectSum.decompose_of_mem_same 𝒜 x.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 h]; simp [Finsupp.single_apply, h]
  | add x y hx hy => simp [map_add, hx, hy, DirectSum.decompose_add]

lemma part1 (b : B) : coact 𝒜 b = b ⊗ₜ[R] Finsupp.single (0 : G) (1 : R) ↔ b ∈ 𝒜 0 := by
  constructor
  · intro h
    have := congrArg (proj (R := R) (B := B) (0 : G)) h
    rw [proj_coact, proj_tmul] at this
    simp at this
    rw [← this]; exact (DirectSum.decompose 𝒜 b 0).2
  · intro h; exact coact_of_mem 𝒜 h

noncomputable def T (s : Finset (B × B)) : B →ₗ[R] B ⊗[degZeroSubalgebra 𝒜] B where
  toFun b := ∑ p ∈ s, (b * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2
  map_add' := by intros; simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, TensorProduct.smul_tmul', smul_mul_assoc]

noncomputable def psi (s : G → Finset (B × B)) :
    B ⊗[R] (G →₀ R) →ₗ[R] B ⊗[degZeroSubalgebra 𝒜] B :=
  TensorProduct.lift (Finsupp.linearCombination R (fun g => T 𝒜 (s g))).flip

lemma psi_tmul (s : G → Finset (B × B)) (b : B) (g : G) (r : R) :
    psi 𝒜 s (b ⊗ₜ[R] Finsupp.single g r) = r • T 𝒜 (s g) b := by
  simp [psi, Finsupp.linearCombination_single]

lemma galoisMap_tmul (a b : B) : galoisMap 𝒜 (a ⊗ₜ b) = mulLeftTensor a (coact 𝒜 b) := rfl


lemma right_inv (s : G → Finset (B × B)) (hs : ∀ g, ∀ p ∈ s g, p.1 ∈ 𝒜 (-g) ∧ p.2 ∈ 𝒜 g)
    (hsum : ∀ g, ∑ p ∈ s g, p.1 * p.2 = 1) (y : B ⊗[R] (G →₀ R)) :
    galoisMap 𝒜 (psi 𝒜 s y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | single g r =>
      rw [psi_tmul]
      change galoisMap 𝒜 (r • ∑ p ∈ s g, (b * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2) = _
      rw [Finset.smul_sum, map_sum]
      have h1 : ∀ p ∈ s g, galoisMap 𝒜 (r • ((b * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2)) =
          (r • (b * p.1 * p.2)) ⊗ₜ[R] Finsupp.single g (1 : R) := by
        intro p hp
        rw [TensorProduct.smul_tmul', galoisMap_tmul, coact_of_mem 𝒜 (hs g p hp).2]
        simp [mulLeftTensor, smul_mul_assoc]
      rw [Finset.sum_congr rfl h1, ← TensorProduct.sum_tmul, ← Finset.smul_sum]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hsum g, mul_one, TensorProduct.smul_tmul, Finsupp.smul_single_one]

lemma left_inv (s : G → Finset (B × B)) (hs : ∀ g, ∀ p ∈ s g, p.1 ∈ 𝒜 (-g) ∧ p.2 ∈ 𝒜 g)
    (hsum : ∀ g, ∑ p ∈ s g, p.1 * p.2 = 1) (x : B ⊗[degZeroSubalgebra 𝒜] B) :
    psi 𝒜 s (galoisMap 𝒜 x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | @homogeneous g x =>
      rw [galoisMap_tmul, coact_of_mem 𝒜 x.2]
      simp only [mulLeftTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
      rw [psi_tmul, one_smul]
      change ∑ p ∈ s g, (a * (x : B) * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2 = _
      have h1 : ∀ p ∈ s g, (a * (x : B) * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2 =
          a ⊗ₜ[degZeroSubalgebra 𝒜] ((x : B) * (p.1 * p.2)) := by
        intro p hp
        have hc : (x : B) * p.1 ∈ 𝒜 0 := by
          have := SetLike.GradedMul.mul_mem x.2 (hs g p hp).1
          simpa using this
        let c : degZeroSubalgebra 𝒜 := ⟨(x : B) * p.1, hc⟩
        have e1 : a * (x : B) * p.1 = c • a := by
          change _ = ((x : B) * p.1) * a
          ring
        have e2 : (x : B) * (p.1 * p.2) = c • p.2 := by
          change _ = ((x : B) * p.1) * p.2
          ring
        rw [e1, e2, TensorProduct.smul_tmul]
      rw [Finset.sum_congr rfl h1, ← TensorProduct.tmul_sum, ← Finset.mul_sum, hsum g, mul_one]

end OMA.X290260

theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  refine ⟨OMA.X290260.part1 𝒜, fun h => ?_⟩
  choose s hs hsum using h
  exact ⟨Function.LeftInverse.injective (OMA.X290260.left_inv 𝒜 s hs hsum),
    Function.RightInverse.surjective (OMA.X290260.right_inv 𝒜 s hs hsum)⟩
