import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H1_R1
-- adapted from proofs/Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H3.lean by @FarzanAhmedHossain

-- Step Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.
-- Kaplansky positivity over the complex numbers: an idempotent of the complex group ring with vanishing identity coefficient is zero (q6 on square-summable functions, orthogonal projection onto the fixed space).
-- Port of OpenAI openai/math (commit 3344da5, Apache-2.0), file
-- lean/OAI/RingTheory/BassTrace/RegularRepresentation.lean, adapted to Lean v4.33.1 / Mathlib 0df444a
-- (the original Mathlib import replaced by the reduction import; declarations otherwise unchanged).
-- Parent reductions: Kaplansky.idempotent_conjecture.R1 by @marcusbuffett,
-- R1.H2.R1 by @arindale, R2 by @cj-55m (authors per git log on main).
-- Ported by @FarzanAhmedHossain. Written with Claude Code (AI-assisted).


namespace OAI

/-! The regular representation on square-summable functions. -/

open scoped Classical BigOperators ComplexInnerProductSpace
noncomputable section
namespace TorsionFreeBass.Regular

/-- Square-summable functions on the discrete group. -/
abbrev q0 (G : Type*) := lp (fun _ : G => ℂ) 2

/-- Permuting coordinates is unitary on ℓ², including for arbitrary index sets. -/
def q1 {X : Type*} (s : Equiv.Perm X) : q0 X ≃ₗᵢ[ℂ] q0 X where
  toFun x := ⟨fun i => x (s.symm i), memℓp_gen <|
    (s.symm.summable_iff).mpr (x.2.summable (by norm_num))⟩
  invFun x := ⟨fun i => x (s i), memℓp_gen <|
    (s.summable_iff).mpr (x.2.summable (by norm_num))⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact s.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)

@[simp] lemma permute_apply {X : Type*} (s : Equiv.Perm X) (x : q0 X) (i : X) :
    q1 s x i = x (s.symm i) := rfl

variable {G : Type*} [Group G]

def q2 (g : G) : q0 G ≃ₗᵢ[ℂ] q0 G := q1 (Equiv.mulLeft g)
def q3 (g : G) : q0 G ≃ₗᵢ[ℂ] q0 G := q1 (Equiv.mulRight g)

@[simp] lemma leftShift_apply (g : G) (x : q0 G) (h : G) :
    q2 g x h = x (g⁻¹ * h) := rfl
@[simp] lemma rightShift_apply (g : G) (x : q0 G) (h : G) :
    q3 g x h = x (h * g⁻¹) := rfl

lemma q4 (g h : G) (x : q0 G) :
    q2 g (q3 h x) = q3 h (q2 g x) := by
  ext k
  simp [mul_assoc]

@[simp] lemma rightShift_inv (g : G) (x : q0 G) :
    q3 g (q3 g⁻¹ x) = x := by
  ext k
  simp [mul_assoc]

/-- The left regular representation by bounded operators. -/
def q5 : G →* (q0 G →L[ℂ] q0 G) where
  toFun g := (q2 g).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by ext x h; simp
  map_mul' g h := by ext x k; simp [mul_assoc]

@[simp] lemma leftRegular_apply (g : G) (x : q0 G) :
    q5 g x = q2 g x := rfl

/-- Convolution is the algebra homomorphism extending the left regular representation. -/
def q6 : MonoidAlgebra ℂ G →ₐ[ℂ] (q0 G →L[ℂ] q0 G) :=
  MonoidAlgebra.lift ℂ _ G q5

lemma q7 (a : MonoidAlgebra ℂ G) (x : q0 G) :
    q6 a x = ∑ g ∈ a.coeff.support, a.coeff g • q2 g x := by
  simp [q6, MonoidAlgebra.lift_apply, Finsupp.sum]

lemma q8 (a : MonoidAlgebra ℂ G) (g : G) (x : q0 G) :
    q6 a (q3 g x) = q3 g (q6 a x) := by
  simp only [q7, map_sum, map_smul, q4]

/-- The usual q9 functions. -/
def q9 (g : G) : q0 G := lp.single 2 g 1

omit [Group G] in
@[simp] lemma delta_apply (g h : G) : q9 g h = if h = g then 1 else 0 := by
  simp [q9, lp.single_apply, Pi.single_apply]

@[simp] lemma leftShift_delta (g h : G) : q2 g (q9 h) = q9 (g * h) := by
  ext k
  simp [inv_mul_eq_iff_eq_mul]

@[simp] lemma rightShift_delta (g h : G) : q3 g (q9 h) = q9 (h * g) := by
  ext k
  simp [mul_inv_eq_iff_eq_mul]

lemma q10 (a : MonoidAlgebra ℂ G) (g : G) :
    q6 a (q9 1) g = a.coeff g := by
  simp only [q7, leftShift_delta, mul_one, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, delta_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hg
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hg).symm

omit [Group G] in
lemma q11 (g : G) (x : q0 G) : inner ℂ (q9 g) x = x g := by
  simp [q9, lp.inner_single_left]

/-- Traciality against a finite q6 operator follows just from right invariance. -/
lemma q12 (a : MonoidAlgebra ℂ G) (T : q0 G →L[ℂ] q0 G)
    (hT : ∀ g x, T (q3 g x) = q3 g (T x)) :
    T (q6 a (q9 1)) 1 = q6 a (T (q9 1)) 1 := by
  simp only [q7, map_sum, map_smul, leftShift_delta, mul_one]
  have hh (g : G) : T (q9 g) = q3 g (T (q9 1)) := by
    simpa only [rightShift_delta, one_mul] using hT g (q9 1)
  change (∑ g ∈ a.coeff.support, a.coeff g • T (q9 g)) 1 =
    (∑ g ∈ a.coeff.support, a.coeff g • q2 g (T (q9 1))) 1
  have heq (g : G) : T (q9 g) 1 = q2 g (T (q9 1)) 1 := by
    rw [hh]
    simp only [rightShift_apply, leftShift_apply, one_mul, mul_one]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, heq]

end TorsionFreeBass.Regular
end


/-! Faithfulness of the coefficient trace on complex group-ring idempotents. -/

open scoped Classical BigOperators ComplexInnerProductSpace
noncomputable section
namespace TorsionFreeBass.Regular

variable {G : Type*} [Group G]

/-- A right-translation-invariant closed subspace has a right-invariant orthogonal projection. -/
lemma q13 (M : Submodule ℂ (q0 G)) [M.HasOrthogonalProjection]
    (hM : ∀ g x, x ∈ M → q3 g x ∈ M) (g : G) (x : q0 G) :
    M.starProjection (q3 g x) = q3 g (M.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hM g _ (M.starProjection_apply_mem x)
  · intro w hw
    calc
      inner ℂ (q3 g x - q3 g (M.starProjection x)) w =
          inner ℂ (q3 g (x - M.starProjection x))
            (q3 g (q3 g⁻¹ w)) := by rw [map_sub, rightShift_inv]
      _ = inner ℂ (x - M.starProjection x) (q3 g⁻¹ w) :=
        (q3 g).inner_map_map _ _
      _ = 0 := M.starProjection_inner_eq_zero x _ (hM _ _ hw)

/-- The coefficient trace detects zero idempotents in the complex group ring.
We project onto the closed range of left q6. This projection has the
same coefficient trace as the idempotent, and its trace is faithful. -/
theorem q14 (a : MonoidAlgebra ℂ G)
    (ha : a * a = a) (hzero : a.coeff 1 = 0) : a = 0 := by
  let E := q6 a
  have hEE (x : q0 G) : E (E x) = E x := by
    change (q6 a * q6 a) x = q6 a x
    rw [← map_mul, ha]
  let M : Submodule ℂ (q0 G) := (E - 1).ker
  have memM (x : q0 G) : x ∈ M ↔ E x = x := by
    change (E - 1) x = 0 ↔ _
    simp only [sub_apply, one_apply_eq_self, sub_eq_zero]
  have hEP (x : q0 G) : E (M.starProjection x) = M.starProjection x :=
    (memM _).mp (M.starProjection_apply_mem x)
  have hPE (x : q0 G) : M.starProjection (E x) = E x :=
    Submodule.starProjection_eq_self_iff.mpr ((memM _).mpr (hEE x))
  have hM (g : G) (x : q0 G) (hx : x ∈ M) : q3 g x ∈ M := by
    apply (memM _).mpr
    change q6 a (q3 g x) = q3 g x
    rw [q8, (memM x).mp hx]
  have hPcomm := q13 M hM
  have ht : (M.starProjection (q9 1)) 1 = 0 := by
    have h := q12 a M.starProjection hPcomm
    change M.starProjection (E (q9 1)) 1 = E (M.starProjection (q9 1)) 1 at h
    rw [hPE, hEP] at h
    rw [← h]
    exact (q10 a 1).trans hzero
  have hPδ : M.starProjection (q9 1) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [M.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem _)]
    exact (q11 _ _).trans ht
  have hPδg (g : G) : M.starProjection (q9 g) = 0 := by
    have h := hPcomm g (q9 1)
    rw [rightShift_delta, one_mul, hPδ, map_zero] at h
    exact h
  have hP (x : q0 G) : M.starProjection x = 0 := by
    ext g
    have h := M.inner_starProjection_left_eq_right (q9 g) x
    rw [hPδg, inner_zero_left, q11] at h
    exact h.symm
  have hEδ : E (q9 1) = 0 := (hPE _).symm.trans (hP _)
  ext g
  change a.coeff g = 0
  rw [← q10]
  change E (q9 1) g = 0
  rw [hEδ]
  rfl

end TorsionFreeBass.Regular
end

end OAI

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R2_H1_R1.H3 :=
  fun _ _ e he h1 => OAI.TorsionFreeBass.Regular.q14 e he h1
