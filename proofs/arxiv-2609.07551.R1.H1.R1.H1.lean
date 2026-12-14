import OMAReductions.R_arxiv_2609_07551_R1_H1_R1
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
open OMA.S_arxiv_2609_07551
namespace MidpointCatalogJets

/-- Symmetrized spatial derivative at a list of directions. -/
def symmetricJet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V) (p : E) (dirs : List E) : V :=
  (Fintype.card (Equiv.Perm (Fin dirs.length)) : ℝ)⁻¹ •
    ∑ π : Equiv.Perm (Fin dirs.length), iteratedFDeriv ℝ dirs.length F p (dirs.get ∘ π)

/-- Sixth-order vector for the four operation arities in the midpoint expansion. -/
def sixthValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (node : List E → E → E → E) (h : E) : E :=
  let opK := node []
  let opJ := fun p ↦ node [p]
  let opH := fun p q ↦ node [p,q]
  let opT := fun p q r ↦ node [p,q,r]
  let affineRows : List (ℚ × E) :=
    let k := opK h h
    let l := opK h k
    let m := opK h l
    let n := opK k k
    let L := opK h
    let U := opJ h k h
    let V := opJ k h h
    let T := opJ h h h
    [
      (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
      (2,L (opK k T)), (4,L (opJ h l h)), (12,L (opJ h k k)),
      (-18,L (opJ k k h)), (-6,L (opJ l h h)),
      (12,opK k (L T)), (-16,opK k U), (26,opK k V), (-12,opK l T),
      (24,opJ h m h), (-8,opJ h n h), (-4,opJ h l k),
      (-32,opJ k l h), (9,opJ k k k), (12,opJ l k h),
      (-22,opJ m h h), (14,opJ n h h)]
  let higherRows : List (ℚ × E) :=
    let k := opK h h
    let U := opJ h h h
    let V := opH h h h h
    let W := opT h h h h h
    [
      (1/90,opK h W), (-1/45,opJ h h V), (7/180,opJ V h h),
      (-1/180,opH h h h U), (1/60,opH h U h h),
      (-1/45,opT h h h h k), (1/40,opT h h k h h)]

  ((1 / 180 : ℚ) : ℝ) • (affineRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
    (higherRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum

def sixthTensor {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (p h : OMA.S_arxiv_2609_07551.Space d) : OMA.S_arxiv_2609_07551.Space d :=
  sixthValue (fun dirs u v ↦ symmetricJet B p dirs u v) h

private theorem registeredRows_iff {d : ℕ} (op : List (Space d) → Space d → Space d → Space d) (h : Space d) :
    (
      let node := op
      let K := node []
      let J := fun p ↦ node [p]
      let H := fun p q ↦ node [p,q]
      let T3 := fun p q r ↦ node [p,q,r]
      let A : List (ℚ × Space d) :=
        let k := K h h
        let l := K h k
        let m := K h l
        let n := K k k
        let L := K h
        let U := J h k h
        let V := J k h h
        let T := J h h h
        [    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
          (2,L (K k T)), (4,L (J h l h)), (12,L (J h k k)),
          (-18,L (J k k h)), (-6,L (J l h h)),
          (12,K k (L T)), (-16,K k U), (26,K k V), (-12,K l T),
          (24,J h m h), (-8,J h n h), (-4,J h l k),
          (-32,J k l h), (9,J k k k), (12,J l k h),
          (-22,J m h h), (14,J n h h)]
      let D : List (ℚ × Space d) :=
        let k := K h h
        let U := J h h h
        let V := H h h h h
        let W := T3 h h h h h
        [    (1/90,K h W), (-1/45,J h h V), (7/180,J V h h),
          (-1/180,H h h h U), (1/60,H h U h h),
          (-1/45,T3 h h h h k), (1/40,T3 h h k h h)]
      ((1 / 180 : ℚ) : ℝ) • (A.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
        (D.map (fun q ↦ (q.1 : ℝ) • q.2)).sum = 0) ↔ sixthValue op h = 0 := Iff.rfl

private theorem registeredRows_from_local_parts {d : ℕ}
    (h : Space d) (node : List (Space d) → Space d → Space d → Space d)
    (K : Space d → Space d → Space d)
    (J : Space d → Space d → Space d → Space d)
    (H : Space d → Space d → Space d → Space d → Space d)
    (T3 : Space d → Space d → Space d → Space d → Space d → Space d)
    (A D : List (ℚ × Space d))
    (hK : K = node []) (hJ : J = fun a ↦ node [a])
    (hH : H = fun a b ↦ node [a,b]) (hT : T3 = fun a b c ↦ node [a,b,c])
    (hA : A = (let k := K h h
        let l := K h k
        let m := K h l
        let n := K k k
        let L := K h
        let U := J h k h
        let V := J k h h
        let T := J h h h
        [    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
          (2,L (K k T)), (4,L (J h l h)), (12,L (J h k k)),
          (-18,L (J k k h)), (-6,L (J l h h)),
          (12,K k (L T)), (-16,K k U), (26,K k V), (-12,K l T),
          (24,J h m h), (-8,J h n h), (-4,J h l k),
          (-32,J k l h), (9,J k k k), (12,J l k h),
          (-22,J m h h), (14,J n h h)]))
    (hD : D = (let k := K h h
        let U := J h h h
        let V := H h h h h
        let W := T3 h h h h h
        [    (1/90,K h W), (-1/45,J h h V), (7/180,J V h h),
          (-1/180,H h h h U), (1/60,H h U h h),
          (-1/45,T3 h h h h k), (1/40,T3 h h k h h)]))
    (hv : sixthValue node h = 0) :
    ((1 / 180 : ℚ) : ℝ) • (A.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
      (D.map (fun q ↦ (q.1 : ℝ) • q.2)).sum = 0 := by
  subst A
  subst D
  subst K
  subst J
  subst H
  subst T3
  exact (registeredRows_iff node h).mpr hv


def quarticTensor {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) : Space d :=
  2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h -
    4 • (fderiv ℝ B p h) h (B p h h)

end MidpointCatalogJets

end

section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

namespace MidpointCatalogBridge

theorem symmetric_tensor {d : ℕ} {B : ConnectionTensor d} (h : CubicSymmetric B) :
    (∀ u v, B u v = B v u) ∧
      ∀ u v w, inner ℝ (B u v) w = inner ℝ v (B u w) := by
  refine ⟨fun u v => ext_inner_right ℝ (fun w => (h u v w).1), ?_⟩
  intro u v w
  exact (h u v w).2.trans (real_inner_comm v (B u w))

theorem smooth_lift {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : Submodule ℝ W) {Ω : Set V} {B : V → W}
    (hB : ContDiffOn ℝ ∞ B Ω) (hS : ∀ x ∈ Ω, B x ∈ S) :
    ∃ C : V → S, ContDiffOn ℝ ∞ C Ω ∧ ∀ x ∈ Ω, (C x : W) = B x := by
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let L := (S.projectionOnto T hT).toContinuousLinearMap
  refine ⟨L ∘ B, L.contDiff.comp_contDiffOn hB, ?_⟩
  intro x hx
  change ((S.projectionOnto T hT (B x) : S) : W) = B x
  rw [Submodule.projectionOnto_apply_of_mem_left hT (hS x hx)]

theorem two_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X V₁ A : ℝ → V} (hX : ∀ t, HasDerivAt X (V₁ t) t)
    (hV : ∀ t, HasDerivAt V₁ (A t) t) (hA : Continuous A) : ContDiff ℝ 2 X := by
  have dX : deriv X = V₁ := funext fun t => (hX t).deriv
  have dV : deriv V₁ = A := funext fun t => (hV t).deriv
  change ContDiff ℝ (1 + 1) X
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (hX t).differentiableAt, by simp, ?_⟩
  rw [dX]
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (hV t).differentiableAt, dV.symm ▸ hA⟩

theorem registered_geodesic {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {X V A : ℝ → Space d}
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : Continuous A) (hΩ : MapsTo X (Icc 0 1) Ω)
    (hforce : ∀ t ∈ Ioo (0:ℝ) 1, A t = -(B (X t) (V t) (V t))) :
    Geodesic Ω B X := by
  refine ⟨hΩ, fun _ _ => (two_derivatives hX hV hA).contDiffAt, ?_⟩
  have dX : deriv X = V := funext fun t => (hX t).deriv
  intro t ht
  rw [dX, (hV t).deriv, hforce t ht, neg_add_cancel]

end MidpointCatalogBridge
end

section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cubicSubspace (d : ℕ) :
    Submodule ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) where
  carrier := {B | (∀ u v, B u v = B v u) ∧
    ∀ u v w, ⟪B u v, w⟫_ℝ = ⟪v, B u w⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    rintro B D ⟨hB, hB'⟩ ⟨hD, hD'⟩
    exact ⟨fun u v ↦ by simp [hB u v, hD u v],
      fun u v w ↦ by simp [inner_add_left, inner_add_right, hB', hD']⟩
  smul_mem' := by
    rintro a B ⟨hB, hB'⟩
    exact ⟨fun u v ↦ by simp [hB u v],
      fun u v w ↦ by simp [real_inner_smul_left, real_inner_smul_right, hB']⟩

abbrev Cubic (d : ℕ) : Type := cubicSubspace d

section

instance cubicNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Cubic d) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicNormedSpace (d : ℕ) : NormedSpace ℝ (Cubic d) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicMulAction (d : ℕ) : MulAction ℝ (Cubic d) :=
  (cubicNormedSpace d).toModule.toDistribMulAction.toMulAction

end

variable {d : ℕ}

def K (c : (Cubic d)) (u v : (Space d)) : (Space d) := c.val u v

noncomputable abbrev midpointTime : ℝ := 1 / 2

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

@[simp] theorem K_smul_left (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c (r • u) v = r • K c u v := by simp [K]

@[simp] theorem K_smul_right (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c u (r • v) = r • K c u v := by simp [K]

@[simp] theorem K_neg_left (c : (Cubic d)) (u v : (Space d)) : K c (-u) v = -K c u v := by simp [K]

@[simp] theorem K_neg_right (c : (Cubic d)) (u v : (Space d)) : K c u (-v) = -K c u v := by simp [K]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem hasStrictFDerivAt_acceleration_zero {C : (Space d) → Cubic d} {p : (Space d)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    HasStrictFDerivAt (𝕜 := ℝ) (fun z : (Space d) × (Space d) ↦ -σ • K (C z.1) z.2 z.2) 0 (p, 0) := by
  let z₀ : (Space d) × (Space d) := (p, 0)
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) («E» := Cubic d)
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C p) inc
  have hc₀ := HasStrictFDerivAt.comp (𝕜 := ℝ) (f := C)
    (g := fun c : Cubic d => inc c) (f' := fderiv ℝ C p) (g' := inc)
    p hinc (hC.hasStrictFDerivAt one_ne_zero)
  have hc := hc₀.comp (f := fun z : (Space d) × (Space d) => z.1) z₀ (hasStrictFDerivAt_fst (𝕜 := ℝ))
  have hv := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z₀)
  apply (((hc.clm_apply hv).clm_apply hv).const_smul (-σ)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [z₀, inc]

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem velocity_secant_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖v t - (x 1 - x 0)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hvi : IntervalIntegrable v volume 0 1 :=
    hvc.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : (∫ s in (0 : ℝ)..1, v s) = x 1 - x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hvi
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
  have hid : (∫ s in (0 : ℝ)..1, (v t - v s)) = v t - (x 1 - x 0) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hvi,
      intervalIntegral.integral_const, hFTC]
    simp
  rw [← hid]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1, ‖v t - v s‖ ≤ M := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      have hs'' : s ∈ Ioc (0 : ℝ) 1 := by simpa using hs
      exact ⟨le_of_lt hs''.1, hs''.2⟩
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hv u hu).hasDerivWithinAt) ha (convex_Icc (0 : ℝ) 1) hs' ht
    have hdist : ‖t - s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1, hs'.2], by linarith [ht.2, hs'.1]⟩
    exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem position_chord_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - ((1 - t) • x 0 + t • x 1)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  let y : ℝ → V := fun s ↦ x s - (x 0 + s • (x 1 - x 0))
  have hy : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt y (v s - (x 1 - x 0)) (Icc (0 : ℝ) 1) s := by
    intro s hs
    simpa [y] using ((hx s hs).fun_sub ((hasDerivAt_id s).smul_const (x 1 - x 0) |>.const_add (x 0))).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s - (x 1 - x 0)‖ ≤ M :=
    fun s hs ↦ velocity_secant_bound x v a M hx hv ha s hs
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy hb
    (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  have hform : y t - y 0 = x t - ((1 - t) • x 0 + t • x 1) := by
    dsimp [y]
    module
  rw [hform] at hmean
  have hdist : ‖t - 0‖ ≤ (1 : ℝ) := by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))

theorem dirichlet_velocity_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ M := by
  simpa only [hx0, hx1, sub_self, sub_zero] using
    velocity_secant_bound x v a M hx hv ha t ht

theorem dirichlet_position_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x t‖ ≤ M := by
  simpa only [hx0, hx1, smul_zero, add_zero, sub_zero] using
    position_chord_bound x v a M hx hv ha t ht

theorem dirichlet_unique (x v : ℝ → V)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v 0 t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm
    (dirichlet_position_bound x v (fun _ ↦ 0) 0 hx hv (by simp) hx0 hx1 t ht)
    (norm_nonneg _)

end EuclideanMidpointRigidity
end

section

open Set MeasureTheory

noncomputable section

namespace EuclideanMidpointRigidity

abbrev UnitInterval := Icc (0 : ℝ) 1
abbrev AccelerationCurve (dim : ℕ) := C(UnitInterval, Space dim)
abbrev PhaseCurve (dim : ℕ) := C(UnitInterval, Space dim × Space dim)

variable {dim : ℕ}

def pathExtend (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  f (projIcc 0 1 (by norm_num) t)

theorem continuous_pathExtend (f : (AccelerationCurve dim)) : Continuous (pathExtend f) :=
  f.continuous.comp continuous_projIcc

theorem pathExtend_mem (f : (AccelerationCurve dim)) (t : ℝ) (ht : t ∈ UnitInterval) :
    pathExtend f t = f ⟨t, ht⟩ := by simp [pathExtend, projIcc_of_mem, ht]

def pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) := ∫ s in (0 : ℝ)..t, pathExtend f s

theorem hasDerivAt_pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathPrimitive f) (pathExtend f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathExtend f).intervalIntegrable _ _)
    (continuous_pathExtend f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathExtend f).continuousAt

theorem continuous_pathPrimitive (f : (AccelerationCurve dim)) : Continuous (pathPrimitive f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pathPrimitive f t).continuousAt

def pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  ∫ s in (0 : ℝ)..t, pathPrimitive f s

theorem hasDerivAt_pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathSecondPrimitive f) (pathPrimitive f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathPrimitive f).intervalIntegrable _ _)
    (continuous_pathPrimitive f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathPrimitive f).continuousAt

def greenPosition (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathSecondPrimitive f t - t • pathSecondPrimitive f 1

def greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathPrimitive f t - pathSecondPrimitive f 1

theorem hasDerivAt_greenPosition (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenPosition f) (greenVelocity f t) t := by
  convert! (hasDerivAt_pathSecondPrimitive f t).fun_sub
    ((hasDerivAt_id t).smul_const (pathSecondPrimitive f 1)) using 1
  simp [greenVelocity]

theorem hasDerivAt_greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenVelocity f) (pathExtend f t) t :=
  (hasDerivAt_pathPrimitive f t).sub_const _

@[simp] theorem greenPosition_zero (f : (AccelerationCurve dim)) : greenPosition f 0 = 0 := by
  simp [greenPosition, pathSecondPrimitive]

@[simp] theorem greenPosition_one (f : (AccelerationCurve dim)) : greenPosition f 1 = 0 := by
  simp [greenPosition]

def greenPath (f : (AccelerationCurve dim)) : (PhaseCurve dim) :=
  ⟨fun t => (greenPosition f t, greenVelocity f t),
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenPosition f t).continuousAt).prodMk
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenVelocity f t).continuousAt)).comp
      continuous_subtype_val⟩

theorem norm_greenPath_le (f : (AccelerationCurve dim)) : ‖greenPath f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change max ‖greenPosition f t‖ ‖greenVelocity f t‖ ≤ ‖f‖
  apply max_le
  · exact dirichlet_position_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property
  · exact dirichlet_velocity_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property

theorem pathPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (f+g) t = pathPrimitive f t + pathPrimitive g t := by
  exact intervalIntegral.integral_add
    ((continuous_pathExtend f).intervalIntegrable _ _) ((continuous_pathExtend g).intervalIntegrable _ _)

theorem pathPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (r • f) t = r • pathPrimitive f t := by
  exact intervalIntegral.integral_smul r _

theorem pathSecondPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (f+g) t = pathSecondPrimitive f t + pathSecondPrimitive g t := by
  simp only [pathSecondPrimitive, pathPrimitive_add]
  exact intervalIntegral.integral_add
    ((continuous_pathPrimitive f).intervalIntegrable _ _) ((continuous_pathPrimitive g).intervalIntegrable _ _)

theorem pathSecondPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (r • f) t = r • pathSecondPrimitive f t := by
  simp only [pathSecondPrimitive, pathPrimitive_smul, intervalIntegral.integral_smul]

def greenLinear : (AccelerationCurve dim) →ₗ[ℝ] (PhaseCurve dim) where
  toFun := greenPath
  map_add' f g := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_add, pathSecondPrimitive_add] <;> module
  map_smul' r f := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_smul, pathSecondPrimitive_smul] <;> module

def greenOperator : (AccelerationCurve dim) →L[ℝ] (PhaseCurve dim) :=
  greenLinear.mkContinuous 1 (fun f => by
    change ‖greenPath f‖ ≤ 1 * ‖f‖
    simpa using norm_greenPath_le f)

@[simp] theorem greenOperator_apply (f : (AccelerationCurve dim)) (t : UnitInterval) :
    greenOperator f t = (greenPosition f t, greenVelocity f t) := rfl

theorem norm_greenOperator_le : ‖greenOperator (dim := dim)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖greenPath f‖ ≤ 1 * ‖f‖
  simpa using norm_greenPath_le f

end EuclideanMidpointRigidity
end
end

section

open Set Metric

namespace EuclideanMidpointRigidity
variable {d : ℕ}

def IsGeodesicSegment (C : (Space d) → (Cubic d)) (σ : ℝ) (γ v : ℝ → (Space d)) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (v t) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-σ • K (C (γ t)) (v t) (v t)) t)

def IsShortGeodesic (C : (Space d) → (Cubic d)) (σ : ℝ) (p : (Space d)) (r : ℝ)
    (P Q : (Space d)) (γ v : ℝ → (Space d)) : Prop :=
  IsGeodesicSegment C σ γ v ∧ γ 0 = P ∧ γ 1 = Q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - p‖ < r ∧ ‖v t‖ < r

def IsCanonicalLocalMidpoint (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) (σ : ℝ)
    (p : (Space d)) (r : ℝ) (W : Set ((Space d) × (Space d))) (A : (Space d) → (Space d) → (Space d)) : Prop :=
  0 < r ∧ ball p r ⊆ Ω ∧ IsOpen W ∧ (p, p) ∈ W ∧
  ∀ P Q, (P, Q) ∈ W → ∃ γ v,
    IsShortGeodesic C σ p r P Q γ v ∧ A P Q = γ midpointTime ∧
    ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
      ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t ∧ v' t = v t

def LocalMidpointInvariance (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) : Prop :=
  ∀ p ∈ Ω, ∃ rPlus rMinus W APlus AMinus,
    IsCanonicalLocalMidpoint Ω C 1 p rPlus W APlus ∧
    IsCanonicalLocalMidpoint Ω C (-1) p rMinus W AMinus ∧
    ∀ P Q, (P, Q) ∈ W → APlus P Q + AMinus P Q = P + Q

def ArbitrarilyShortComplementaryPairs (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ P Q,
    P ∈ ball p δ → Q ∈ ball p δ → ∃ γPlus vPlus γMinus vMinus,
      IsShortGeodesic C 1 p r P Q γPlus vPlus ∧
      IsShortGeodesic C (-1) p r P Q γMinus vMinus ∧
      γPlus (1/2) + γMinus (1/2) = P + Q

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped NNReal

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

noncomputable section

section PathContraction

variable {T V W : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def BallPath (p : V) (r : ℝ) := closedBall (ContinuousMap.const T p) r

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem path_mem_ball {p : V} {r : ℝ} (y : BallPath (T := T) p r) (t : T) :
    y.1 t ∈ closedBall p r := by
  exact (ContinuousMap.dist_apply_le_dist t).trans y.2

def composeBallPath {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y : BallPath (T := T) p r) : C(T, W) :=
  ⟨F ∘ y.1, hF.continuousOn.comp_continuous y.1.continuous (path_mem_ball y)⟩

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_dist {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y z : BallPath (T := T) p r) :
    dist (composeBallPath hF y) (composeBallPath hF z) ≤ L * dist y z := by
  apply (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg (dist_nonneg))).mpr
  intro t
  exact (hF.dist_le_mul (y.1 t) (path_mem_ball y t) (z.1 t) (path_mem_ball z t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) L.coe_nonneg)

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_norm {p : V} {r : ℝ} (hr : 0 ≤ r)
    {F : V → W} {L : ℝ≥0} (hF : LipschitzOnWith L F (closedBall p r)) (hFp : F p = 0)
    (y : BallPath (T := T) p r) : ‖composeBallPath hF y‖ ≤ L * r := by
  apply (ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hr)).mpr
  intro t
  have h := hF.dist_le_mul (y.1 t) (path_mem_ball y t) p (mem_closedBall_self hr)
  have h' : ‖F (y.1 t)‖ ≤ L * dist (y.1 t) p := by simpa [hFp] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (path_mem_ball y t) L.coe_nonneg)

theorem exists_unique_green_path
    (G : C(T, W) →L[ℝ] C(T, V)) (p : V) (r : ℝ) (hr : 0 ≤ r)
    (F : V → W) (L : ℝ≥0) (hF : LipschitzOnWith L F (closedBall p r))
    (hFp : F p = 0) (hsmall : ‖G‖ * (L : ℝ) ≤ 1 / 2)
    (a : C(T, V)) (ha : dist a (ContinuousMap.const T p) ≤ r / 2) :
    ∃! y : BallPath (T := T) p r, y.1 = a + G (composeBallPath hF y) := by
  have hmaps (y : BallPath (T := T) p r) :
      a + G (composeBallPath hF y) ∈ closedBall (ContinuousMap.const T p) r := by
    have hb := G.le_opNorm (composeBallPath hF y)
    have hc := composeBallPath_norm hr hF hFp y
    have hbound : ‖G (composeBallPath hF y)‖ ≤ r / 2 := by
      calc
        ‖G (composeBallPath hF y)‖ ≤ ‖G‖ * ‖composeBallPath hF y‖ := hb
        _ ≤ ‖G‖ * (L * r) := mul_le_mul_of_nonneg_left hc (norm_nonneg G)
        _ ≤ r / 2 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hr]
    calc
      dist (a + G (composeBallPath hF y)) (ContinuousMap.const T p)
          ≤ dist (a + G (composeBallPath hF y)) a + dist a (ContinuousMap.const T p) :=
        dist_triangle _ _ _
      _ = ‖G (composeBallPath hF y)‖ + dist a (ContinuousMap.const T p) := by simp
      _ ≤ r := by linarith
  let f : BallPath (T := T) p r → BallPath (T := T) p r := fun y =>
    ⟨a + G (composeBallPath hF y), hmaps y⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist (a + G (composeBallPath hF y)) (a + G (composeBallPath hF z)) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist y z
    rw [dist_add_left]
    calc
      dist (G (composeBallPath hF y)) (G (composeBallPath hF z))
          ≤ ‖G‖ * dist (composeBallPath hF y) (composeBallPath hF z) := by
            simpa only [dist_eq_norm, map_sub] using
              G.le_opNorm (composeBallPath hF y - composeBallPath hF z)
      _ ≤ ‖G‖ * (L * dist y z) :=
        mul_le_mul_of_nonneg_left (composeBallPath_dist hF y z) (norm_nonneg G)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y z := by
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x := y) (y := z))]
  let : Nonempty (BallPath (T := T) p r) := ⟨⟨ContinuousMap.const T p, mem_closedBall_self hr⟩⟩
  let : CompleteSpace (BallPath (T := T) p r) := isClosed_closedBall.completeSpace_coe
  refine ⟨hf.fixedPoint f, ?_, ?_⟩
  · exact (congrArg Subtype.val hf.fixedPoint_isFixedPt).symm
  · intro y hy
    apply hf.fixedPoint_unique
    apply Subtype.ext
    exact hy.symm

end PathContraction

def affinePhase (P Q : (Space dim)) : (PhaseCurve dim) :=
  ⟨fun t => (P + (t : ℝ) • (Q - P), Q - P), by fun_prop⟩

theorem affinePhase_near (p P Q : (Space dim)) {r : ℝ} (hr : 0 ≤ r)
    (hP : dist P p ≤ r / 8) (hQ : dist Q p ≤ r / 8) :
    dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
  have hd : ‖Q - P‖ ≤ r / 4 := by
    calc
      ‖Q - P‖ = dist Q P := (dist_eq_norm Q P).symm
      _ ≤ dist Q p + dist p P := dist_triangle _ _ _
      _ ≤ r / 4 := by rw [dist_comm p P]; linarith
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ r / 2)).mpr
  intro t
  change max (dist (P + (t : ℝ) • (Q - P)) p) (dist (Q-P) 0) ≤ r / 2
  apply max_le
  · calc
      dist (P + (t : ℝ) • (Q - P)) p
          ≤ dist (P + (t : ℝ) • (Q - P)) P + dist P p := dist_triangle _ _ _
      _ = (t : ℝ) * ‖Q - P‖ + dist P p := by
        simp [norm_smul, abs_of_nonneg t.property.1]
      _ ≤ r / 2 := by
        have ht := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (Q-P))
        nlinarith
  · simpa using hd.trans (by linarith : r / 4 ≤ r / 2)

def bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  P + t • (Q-P) + greenPosition a t

def bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  Q-P + greenVelocity a t

@[simp] theorem bvpPosition_zero (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 0 = P := by simp [bvpPosition]

@[simp] theorem bvpPosition_one (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 1 = Q := by simp [bvpPosition]

theorem hasDerivAt_bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpPosition P Q a) (bvpVelocity P Q a t) t := by
  unfold bvpPosition bvpVelocity
  simpa only [id_eq, zero_add, one_smul] using
    ((hasDerivAt_const t P).fun_add ((hasDerivAt_id t).smul_const (Q-P))).fun_add
      (hasDerivAt_greenPosition a t)

theorem hasDerivAt_bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpVelocity P Q a) (pathExtend a t) t := by
  unfold bvpVelocity
  simpa only [zero_add] using
    (hasDerivAt_const t (Q-P)).fun_add (hasDerivAt_greenVelocity a t)

theorem fixed_green_isGeodesic (C : (Space dim) → (Cubic dim)) (σ : ℝ) (p P Q : (Space dim)) (r : ℝ)
    {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    (y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r)
    (hy : y.1 = affinePhase P Q + greenOperator (composeBallPath hF y)) :
    IsGeodesicSegment C σ (bvpPosition P Q (composeBallPath hF y))
      (bvpVelocity P Q (composeBallPath hF y)) ∧
    ∀ t (ht : t ∈ UnitInterval),
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
  have hpath (t : ℝ) (ht : t ∈ UnitInterval) :
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
    simpa [affinePhase, bvpPosition, bvpVelocity, greenOperator_apply] using
      (congrArg (fun z : (PhaseCurve dim) => z ⟨t, ht⟩) hy).symm
  refine ⟨⟨fun t _ => hasDerivAt_bvpPosition P Q _ t, ?_⟩, hpath⟩
  intro t ht
  have hacc : pathExtend (composeBallPath hF y) t =
      -σ • K (C (bvpPosition P Q (composeBallPath hF y) t))
        (bvpVelocity P Q (composeBallPath hF y) t)
        (bvpVelocity P Q (composeBallPath hF y) t) := by
    rw [pathExtend_mem _ t ht]
    change -σ • K (C (y.1 ⟨t, ht⟩).1) (y.1 ⟨t, ht⟩).2 (y.1 ⟨t, ht⟩).2 = _
    rw [← hpath t ht]
  simpa only [hacc] using hasDerivAt_bvpVelocity P Q (composeBallPath hF y) t

def segmentPhasePath {C : (Space dim) → (Cubic dim)} {σ : ℝ} {γ v : ℝ → (Space dim)}
    (hg : IsGeodesicSegment C σ γ v) : (PhaseCurve dim) :=
  ⟨fun t => (γ t, v t),
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn γ UnitInterval from fun t ht => (hg.1 t ht).continuousAt.continuousWithinAt)).prodMk
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn v UnitInterval from fun t ht => (hg.2 t ht).continuousAt.continuousWithinAt))⟩

theorem short_path_mem {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    segmentPhasePath h.1 ∈ closedBall (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) r := by
  apply (ContinuousMap.dist_le hr).mpr
  intro t
  change max (dist (γ t) p) (dist (v t) 0) ≤ r
  apply max_le
  · simpa only [dist_eq_norm] using (h.2.2.2 t t.property).1.le
  · simpa using (h.2.2.2 t t.property).2.le

theorem actual_geodesic_is_fixed {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
      ⟨segmentPhasePath h.1, short_path_mem hr h⟩
    y.1 = affinePhase P Q + greenOperator (composeBallPath hF y) := by
  let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath h.1, short_path_mem hr h⟩
  let a := composeBallPath hF y
  let xdiff := fun t => γ t - bvpPosition P Q a t
  let vdiff := fun t => v t - bvpVelocity P Q a t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xdiff (vdiff t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vdiff 0 t := by
    have he : pathExtend a t = -σ • K (C (γ t)) (v t) (v t) := by
      rw [pathExtend_mem a t ht]
      rfl
    simpa only [he, sub_self, vdiff, Pi.sub_apply] using (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
  have h0 : xdiff 0 = 0 := by simp [xdiff, h.2.1]
  have h1 : xdiff 1 = 0 := by simp [xdiff, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : γ t = bvpPosition P Q a t := by
    exact sub_eq_zero.mp (dirichlet_unique xdiff vdiff hx hv h0 h1 t ht)
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : v t = bvpVelocity P Q a t := by
    have hb := dirichlet_velocity_bound xdiff vdiff (fun _ => (0 : (Space dim))) 0
      hx hv (by simp) h0 h1 t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  change y.1 = _
  ext t : 1
  apply Prod.ext
  · change γ t = bvpPosition P Q a t
    exact hpos t t.property
  · change v t = bvpVelocity P Q a t
    exact hvel t t.property

theorem exists_unique_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ r > (0 : ℝ), r ≤ η ∧ ∃ δ > (0 : ℝ), ∀ P Q,
      P ∈ ball p δ → Q ∈ ball p δ → ∃ γ v,
        IsShortGeodesic C σ p r P Q γ v ∧
        ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
          ∀ t ∈ UnitInterval, γ' t = γ t ∧ v' t = v t := by
  let F : (Space dim × Space dim) → (Space dim) := fun z => -σ • K (C z.1) z.2 z.2
  have hFp : F (p, 0) = 0 := by simp [F, K]
  obtain ⟨S, hS, hLip⟩ := (hasStrictFDerivAt_acceleration_zero hC σ).exists_lipschitzOnWith_of_nnnorm_lt (1 / 4 : ℝ≥0) (by norm_num)
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let r := min (ε / 2) η
  have hr : 0 < r := lt_min (by positivity) hη
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrη : r ≤ η := min_le_right _ _
  have hFr : LipschitzOnWith (1 / 4 : ℝ≥0) F (closedBall (p, (0 : (Space dim))) r) :=
    hLip.mono (fun z hz => hεS (lt_of_le_of_lt hz hrε))
  refine ⟨r, hr, hrη, r / 16, by positivity, ?_⟩
  intro P Q hP hQ
  have ha : dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 4 := by
    have h := affinePhase_near p P Q (r := r / 2) (by positivity)
      (by change dist P p < r / 16 at hP; linarith)
      (by change dist Q p < r / 16 at hQ; linarith)
    linarith
  have hsmall : ‖greenOperator (dim := dim)‖ * ((1 / 4 : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    norm_num
    nlinarith [norm_greenOperator_le (dim := dim)]
  obtain ⟨y, hy, huniq⟩ := exists_unique_green_path greenOperator (p, (0 : (Space dim))) r hr.le
    F (1 / 4) hFr hFp hsmall (affinePhase P Q) (ha.trans (by linarith))
  let a := composeBallPath hFr y
  let γ := bvpPosition P Q a
  let v := bvpVelocity P Q a
  obtain ⟨hgeom, hpath⟩ := fixed_green_isGeodesic C σ p P Q r hFr y hy
  have hGbound : ‖greenOperator a‖ ≤ r / 4 := by
    have hn := composeBallPath_norm hr.le hFr hFp y
    have hg := norm_greenPath_le a
    change ‖greenPath a‖ ≤ r / 4
    norm_num at hn
    exact hg.trans (by simpa [a, div_eq_mul_inv, mul_comm] using hn)
  have hnear : dist y.1 (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
    rw [hy]
    calc
      dist (affinePhase P Q + greenOperator a) (ContinuousMap.const UnitInterval (p, (0 : (Space dim))))
          ≤ dist (affinePhase P Q + greenOperator a) (affinePhase P Q) +
            dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := dist_triangle _ _ _
      _ = ‖greenOperator a‖ + dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := by simp
      _ ≤ r / 2 := by linarith
  have hshort : IsShortGeodesic C σ p r P Q γ v := by
    refine ⟨hgeom, bvpPosition_zero P Q a, bvpPosition_one P Q a, ?_⟩
    intro t ht
    have hb := (ContinuousMap.dist_apply_le_dist (f := y.1)
      (g := ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ⟨t, ht⟩).trans hnear
    rw [← hpath t ht] at hb
    change max (dist (γ t) p) (dist (v t) 0) ≤ r / 2 at hb
    have hb1 := (max_le_iff.mp hb).1
    have hb2 := (max_le_iff.mp hb).2
    constructor
    · rw [dist_eq_norm] at hb1
      linarith
    · rw [dist_zero_right] at hb2
      linarith
  refine ⟨γ, v, hshort, ?_⟩
  intro γ' v' hg' t ht
  let y' : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath hg'.1, short_path_mem hr.le hg'⟩
  have hfix : y'.1 = affinePhase P Q + greenOperator (composeBallPath hFr y') :=
    actual_geodesic_is_fixed hr.le hFr hg'
  have he : y' = y := huniq y' hfix
  have heval := congrArg (fun z : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r => z.1 ⟨t, ht⟩) he
  change (γ' t, v' t) = y.1 ⟨t, ht⟩ at heval
  rw [← hpath t ht] at heval
  exact ⟨congrArg Prod.fst heval, congrArg Prod.snd heval⟩

end
end EuclideanMidpointRigidity
end

section

open Set Metric

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem IsShortGeodesic.mono_radius {C : (Space dim) → (Cubic dim)} {σ r s : ℝ}
    {p P Q : (Space dim)} {γ v : ℝ → (Space dim)}
    (h : IsShortGeodesic C σ p r P Q γ v) (hrs : r ≤ s) :
    IsShortGeodesic C σ p s P Q γ v := by
  obtain ⟨hg,h0,h1,hb⟩ := h
  refine ⟨hg,h0,h1,fun t ht => ?_⟩
  exact ⟨(hb t ht).1.trans_le hrs, (hb t ht).2.trans_le hrs⟩

theorem arbitrarilyShortPairs_of_canonical
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hlocal : LocalMidpointInvariance Ω C) (hp : p ∈ Ω)
    (hexists : ∀ σ ∈ ({1,-1} : Set ℝ), ∀ r > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
        ∃ γ v, IsShortGeodesic C σ p r P Q γ v) :
    ArbitrarilyShortComplementaryPairs C p := by
  obtain ⟨rp,rm,W,Ap,Am,hAp,hAm,hcomp⟩ := hlocal p hp
  obtain ⟨hrp,_,hW,hpp,hplus⟩ := hAp
  obtain ⟨hrm,_,_,_,hminus⟩ := hAm
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hW (p,p) hpp
  intro r hr
  let s := min r (min rp rm)
  have hs : 0 < s := lt_min hr (lt_min hrp hrm)
  obtain ⟨dp,hdp,hpSol⟩ := hexists 1 (by simp) s hs
  obtain ⟨dm,hdm,hmSol⟩ := hexists (-1) (by simp) s hs
  refine ⟨min e (min dp dm),lt_min he (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  have hPe : P ∈ ball p e := mem_ball.mpr ((mem_ball.mp hP).trans_le (min_le_left _ _))
  have hQe : Q ∈ ball p e := mem_ball.mpr ((mem_ball.mp hQ).trans_le (min_le_left _ _))
  have hPQ : (P,Q) ∈ W := hball (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hPe) (mem_ball.mp hQe))
  have hPp : P ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hQp : Q ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hPm : P ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hQm : Q ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨γp,vp,hgp⟩ := hpSol P Q hPp hQp
  obtain ⟨γm,vm,hgm⟩ := hmSol P Q hPm hQm
  obtain ⟨γp',vp',_,hmp,hup⟩ := hplus P Q hPQ
  obtain ⟨γm',vm',_,hmm,hum⟩ := hminus P Q hPQ
  have heqp := (hup γp vp (hgp.mono_radius ((min_le_right _ _).trans (min_le_left _ _)))
    (1/2) (by norm_num)).1
  have heqm := (hum γm vm (hgm.mono_radius ((min_le_right _ _).trans (min_le_right _ _)))
    (1/2) (by norm_num)).1
  refine ⟨γp,vp,γm,vm,hgp.mono_radius (min_le_left _ _),
    hgm.mono_radius (min_le_left _ _),?_⟩
  rw [heqp,heqm,←hmp,←hmm]
  exact hcomp P Q hPQ

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem exists_arbitrarily_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
      ∃ γ v, IsShortGeodesic C σ p r P Q γ v := by
  obtain ⟨s,hs,hsr,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ r hr
  refine ⟨δ,hδ,fun P Q hP hQ => ?_⟩
  obtain ⟨γ,v,hg,_⟩ := hsol P Q hP hQ
  exact ⟨γ,v,hg.mono_radius hsr⟩

theorem localMidpointInvariance_arbitrarilyShort
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hlocal : LocalMidpointInvariance Ω C) : ArbitrarilyShortComplementaryPairs C p := by
  apply arbitrarilyShortPairs_of_canonical hlocal hp
  intro σ _ r hr
  apply exists_arbitrarily_short_geodesic _ σ r hr
  exact ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)

theorem exists_canonical_local_midpoint {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    ∃ r W A, IsCanonicalLocalMidpoint Ω C σ p r W A := by
  classical
  obtain ⟨η,hη,hηΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  obtain ⟨r,hr,hrη,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ η hη
  let W : Set ((Space dim) × (Space dim)) := ball p δ ×ˢ ball p δ
  let A : (Space dim) → (Space dim) → (Space dim) := fun P Q =>
    if h : (P,Q) ∈ W then (Classical.choose (hsol P Q h.1 h.2)) (1/2) else 0
  refine ⟨r,W,A,hr,fun x hx => hηΩ (ball_subset_ball hrη hx),
    isOpen_ball.prod isOpen_ball,⟨mem_ball_self hδ,mem_ball_self hδ⟩,?_⟩
  intro P Q hPQ
  let sol := hsol P Q hPQ.1 hPQ.2
  refine ⟨Classical.choose sol,Classical.choose (Classical.choose_spec sol),
    (Classical.choose_spec (Classical.choose_spec sol)).1,?_,
    (Classical.choose_spec (Classical.choose_spec sol)).2⟩
  simp only [A, dif_pos hPQ]

end EuclideanMidpointRigidity
end
end

section

open Set Metric Filter
open scoped ContDiff Topology

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem IsCanonicalLocalMidpoint.restrict {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    {σ r : ℝ} {p : (Space d)} {W U : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)}
    (h : IsCanonicalLocalMidpoint Ω C σ p r W A)
    (hU : IsOpen U) (hpp : (p,p) ∈ U) (hsub : U ⊆ W) :
    IsCanonicalLocalMidpoint Ω C σ p r U A :=
  ⟨h.1, h.2.1, hU, hpp, fun P Q hPQ ↦ h.2.2.2.2 P Q (hsub hPQ)⟩

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem localMidpointInvariance_of_pairs {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (h : ∀ p ∈ Ω, ArbitrarilyShortComplementaryPairs C p) :
    LocalMidpointInvariance Ω C := by
  intro p hp
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
  obtain ⟨r,U,A,hA⟩ := exists_canonical_local_midpoint hΩ hp hd 1
  obtain ⟨s,V,B,hB⟩ := exists_canonical_local_midpoint hΩ hp hd (-1)
  obtain ⟨δ,hδ,hs⟩ := h p hp (min r s) (lt_min hA.1 hB.1)
  let W := (U ∩ V) ∩ ball p δ ×ˢ ball p δ
  have hW : IsOpen W := (hA.2.2.1.inter hB.2.2.1).inter (isOpen_ball.prod isOpen_ball)
  have hpp : (p,p) ∈ W := ⟨⟨hA.2.2.2.1,hB.2.2.2.1⟩,mem_ball_self hδ,mem_ball_self hδ⟩
  refine ⟨r,s,W,A,B,hA.restrict hW hpp (fun _ h ↦ h.1.1),hB.restrict hW hpp (fun _ h ↦ h.1.2),?_⟩
  intro P Q hPQ
  obtain ⟨γ,v,η,w,h₁,h₂,hm⟩ := hs P Q hPQ.2.1 hPQ.2.2
  obtain ⟨_,_,_,ha,hu⟩ := hA.2.2.2.2 P Q hPQ.1.1
  obtain ⟨_,_,_,hb,hv⟩ := hB.2.2.2.2 P Q hPQ.1.2
  have ht : midpointTime ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [midpointTime]
  rw [ha,hb,← (hu γ v (h₁.mono_radius (min_le_left _ _)) _ ht).1,← (hv η w (h₂.mono_radius (min_le_right _ _)) _ ht).1]
  exact hm

end EuclideanMidpointRigidity

end

section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

noncomputable section
namespace MidpointCatalogBridge
open EuclideanMidpointRigidity (Cubic IsShortGeodesic IsGeodesicSegment
  AccelerationCurve UnitInterval pathExtend pathExtend_mem continuous_pathExtend
  bvpPosition bvpVelocity hasDerivAt_bvpPosition hasDerivAt_bvpVelocity
  dirichlet_unique dirichlet_velocity_bound)

theorem short_registered {d : ℕ} {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {C : Space d → Cubic d} {p P Q : Space d} {r σ : ℝ} {γ v : ℝ → Space d}
    (h : IsShortGeodesic C σ p r P Q γ v) (hb : ball p r ⊆ Ω)
    (continuous_force : ∀ g w : ℝ → Space d, ContinuousOn g UnitInterval →
      ContinuousOn w UnitInterval → MapsTo g UnitInterval Ω →
      ContinuousOn (fun t => -(B (g t) (w t) (w t))) UnitInterval)
    (force : ∀ x ∈ Ω, ∀ u, -σ • EuclideanMidpointRigidity.K (C x) u u = -(B x u u)) :
    ∃ X, Geodesic Ω B X ∧ (∀ t ∈ UnitInterval, X t = γ t) ∧
      ∀ t ∈ UnitInterval, deriv X t = v t := by
  have hγΩ (t : ℝ) (ht : t ∈ UnitInterval) : γ t ∈ Ω :=
    hb (by simpa [mem_ball, dist_eq_norm] using (h.2.2.2 t ht).1)
  have hγ : ContinuousOn γ UnitInterval := fun t ht => (h.1.1 t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v UnitInterval := fun t ht => (h.1.2 t ht).continuousAt.continuousWithinAt
  let a : AccelerationCurve d :=
    ⟨fun t => -(B (γ t) (v t) (v t)), continuousOn_iff_continuous_domRestrict.mp
      (continuous_force γ v hγ hv hγΩ)⟩
  have ha (t : ℝ) (ht : t ∈ UnitInterval) :
      pathExtend a t = -(B (γ t) (v t) (v t)) := by rw [pathExtend_mem a t ht]; rfl
  let X := bvpPosition P Q a
  let V := bvpVelocity P Q a
  let xd := fun t => γ t - X t
  let vd := fun t => v t - V t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xd (vd t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hy (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vd 0 t := by
    have hh := (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
    simpa only [vd, V, ha t ht, force (γ t) (hγΩ t ht) (v t), sub_self] using hh
  have hz : xd 0 = 0 := by simp [xd, X, h.2.1]
  have ho : xd 1 = 0 := by simp [xd, X, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : X t = γ t :=
    (sub_eq_zero.mp (dirichlet_unique xd vd hx hy hz ho t ht)).symm
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : V t = v t := by
    have hbnd := dirichlet_velocity_bound xd vd (fun _ => 0) 0 hx hy (by simp) hz ho t ht
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbnd (norm_nonneg _)))).symm
  refine ⟨X, registered_geodesic (hasDerivAt_bvpPosition P Q a)
    (hasDerivAt_bvpVelocity P Q a) (continuous_pathExtend a) ?_ ?_, hpos, ?_⟩
  · intro t ht
    rw [hpos t ht]
    exact hγΩ t ht
  · intro t ht
    have ht' : t ∈ UnitInterval := ⟨ht.1.le,ht.2.le⟩
    change pathExtend a t = -(B (X t) (V t) (V t))
    rw [hpos t ht', hvel t ht', ha t ht']
  · intro t ht
    exact (hasDerivAt_bvpPosition P Q a t).deriv.trans (hvel t ht)

theorem canonical_of_registered {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hB : ContinuousOn B Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (agree : ∀ x ∈ Ω, (C x : ConnectionTensor d) = B x)
    (hm : MidpointInvariant Ω B) :
    EuclideanMidpointRigidity.LocalMidpointInvariance Ω C := by
  apply EuclideanMidpointRigidity.localMidpointInvariance_of_pairs hΩ hC
  intro p hp r hr
  obtain ⟨δ,s,hδ,hs,hmid⟩ := hm p hp
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let ρ := min r (min s e)
  have hρ : 0 < ρ := lt_min hr (lt_min hs he)
  have hrρ : ρ ≤ r := min_le_left _ _
  have hsρ : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have heρ : ρ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  obtain ⟨dp,hdp,sp⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd 1 ρ hρ
  obtain ⟨dm,hdm,sm⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd (-1) ρ hρ
  let ε := min δ (min dp dm)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεp : ε ≤ dp := (min_le_right _ _).trans (min_le_left _ _)
  have hεm : ε ≤ dm := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min hδ (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  obtain ⟨γ,v,hγ⟩ := sp P Q (ball_subset_ball hεp hP) (ball_subset_ball hεp hQ)
  obtain ⟨η,w,hη⟩ := sm P Q (ball_subset_ball hεm hP) (ball_subset_ball hεm hQ)
  have hinside : ball p ρ ⊆ Ω := (ball_subset_ball heρ).trans hball
  have applied (g w : ℝ → Space d) (hg : ContinuousOn g UnitInterval)
      (hw : ContinuousOn w UnitInterval) (hgΩ : MapsTo g UnitInterval Ω) :
      ContinuousOn (fun t => B (g t) (w t) (w t)) UnitInterval :=
    ((hB.comp hg hgΩ).clm_apply hw).clm_apply hw
  obtain ⟨X,Xgeo,Xpos,Xvel⟩ := short_registered hγ hinside
    (fun g w hg hw hgΩ => (applied g w hg hw hgΩ).neg) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  obtain ⟨Y,Ygeo,Ypos,Yvel⟩ := short_registered (B := -B) hη hinside
    (fun g w hg hw hgΩ => by
      change ContinuousOn (fun t => -(-(B (g t) (w t) (w t)))) UnitInterval
      simpa only [neg_neg] using applied g w hg hw hgΩ) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  have hz : (0:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have ho : (1:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have hhalf : (1/2:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have Xz := (Xpos 0 hz).trans hγ.2.1
  have Xo := (Xpos 1 ho).trans hγ.2.2.1
  have Yz := (Ypos 0 hz).trans hη.2.1
  have Yo := (Ypos 1 ho).trans hη.2.2.1
  have hmid' := hmid X Y Xgeo Ygeo (Xz.symm ▸ ball_subset_ball hεδ hP)
    (Xz.trans Yz.symm) (Xo.trans Yo.symm)
    (by rw [Xvel 0 hz]; exact (hγ.2.2.2 0 hz).2.trans_le hsρ)
    (by rw [Yvel 0 hz]; exact (hη.2.2.2 0 hz).2.trans_le hsρ)
  refine ⟨γ,v,η,w,hγ.mono_radius hrρ,hη.mono_radius hrρ,?_⟩
  simpa only [Xpos _ hhalf, Ypos _ hhalf, Xz, Xo] using hmid'

end MidpointCatalogBridge
end
end

section

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem norm_K_le_opNorm (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ ‖c‖ * ‖u‖ * ‖v‖ :=
  ((c.val u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (c.val.le_opNorm u) (norm_nonneg v))

theorem norm_K_le (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ 8 * ‖c‖ * ‖u‖ * ‖v‖ := by
  apply (norm_K_le_opNorm c u v).trans
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg u)) (norm_nonneg v)]

theorem K_diagonal_sub (c a : Cubic d) (v w : (Space d)) :
    K c v v - K a w w =
      K (c-a) v v + K a (v-w) v + K a w (v-w) := by
  simp [K, map_sub]

theorem norm_K_diagonal_sub_le (c a : Cubic d) (v w : (Space d)) :
    ‖K c v v - K a w w‖ ≤
      8 * ‖c-a‖ * ‖v‖ ^ 2 + 8 * ‖a‖ * (‖v‖ + ‖w‖) * ‖v-w‖ := by
  rw [K_diagonal_sub]
  calc
    _ ≤ ‖K (c-a) v v‖ + ‖K a (v-w) v‖ + ‖K a w (v-w)‖ := norm_add₃_le
    _ ≤ 8 * ‖c-a‖ * ‖v‖ * ‖v‖ + 8 * ‖a‖ * ‖v-w‖ * ‖v‖ +
        8 * ‖a‖ * ‖w‖ * ‖v-w‖ :=
      add_le_add (add_le_add (norm_K_le _ _ _) (norm_K_le _ _ _)) (norm_K_le _ _ _)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem obstruction_neg (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    obstruction (-c) (-J) h = obstruction c J h := by
  simp [obstruction, K_neg_coeff, K_neg_right]

def fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) : (Space dim) :=
  (((t - 1 / 2) ^ 2 - 1 / 4) / 2) • B₀ +
    (((t - 1 / 2) ^ 4 - 1 / 16) / 12) • B₂

@[simp] theorem fourthDirichlet_zero (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 0 = 0 := by
  norm_num [fourthDirichlet]

@[simp] theorem fourthDirichlet_one (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 1 = 0 := by
  norm_num [fourthDirichlet]

theorem fourthDirichlet_midpoint (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ (1 / 2) = -(1 / 8 : ℝ) • B₀ - (1 / 192 : ℝ) • B₂ := by
  norm_num [fourthDirichlet, sub_eq_add_neg, ← neg_smul]

theorem hasDerivAt_fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fourthDirichlet B₀ B₂)
      ((t - 1 / 2) • B₀ + ((t - 1 / 2) ^ 3 / 3) • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₂ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 2 - 1 / 4) / 2)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).sub_const (1 / 4)).div_const 2).congr_deriv
    norm_num <;> ring
  have h₄ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 4 - 1 / 16) / 12)
      ((t - 1 / 2) ^ 3 / 3) t := by
    apply (((hs.pow 4).sub_const (1 / 16)).div_const 12).congr_deriv
    norm_num <;> ring
  exact (h₂.smul_const B₀).add (h₄.smul_const B₂)

theorem hasDerivAt_fourthDirichlet_velocity (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀ + ((s - 1 / 2) ^ 3 / 3) • B₂)
      (B₀ + (t - 1 / 2) ^ 2 • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₀ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀) B₀ t := by
    simpa only [one_smul] using hs.smul_const B₀
  have h₃ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3)
      ((t - 1 / 2) ^ 2) t := by
    apply ((hs.pow 3).div_const 3).congr_deriv
    norm_num <;> ring
  exact h₀.add (h₃.smul_const B₂)

def fourthMidpointCoefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 384 : ℝ) •
    (-4 • K c h (K c h (K c h h)) + 2 • K c (K c h h) (K c h h) +
      K H h h + obstruction c J h)

def cubicJetVector (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  2 • K c h (K c h h) - K (J h) h h

def fourthAccelerationZero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 12 : ℝ) • K c h (cubicJetVector c J h) -
    (1 / 8 : ℝ) • K (J (K c h h)) h h

def fourthAccelerationTwo (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  -K c h (cubicJetVector c J h) - K c (K c h h) (K c h h) +
    2 • K (J h) h (K c h h) + (1 / 2 : ℝ) • K (J (K c h h)) h h -
      (1 / 2 : ℝ) • K H h h

theorem fourthDirichlet_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) :
    fourthDirichlet (fourthAccelerationZero c J h)
      (fourthAccelerationTwo c J H h) (1 / 2) = fourthMidpointCoefficient c J H h := by
  rw [fourthDirichlet_midpoint]
  simp only [fourthAccelerationZero, fourthAccelerationTwo, fourthMidpointCoefficient,
    cubicJetVector, obstruction, sub_eq_add_neg, K, map_add, map_nsmul, map_neg]
  module

theorem fourthMidpointCoefficient_add_opposite (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) :
    fourthMidpointCoefficient c J H h + fourthMidpointCoefficient (-c) (-J) (-H) h =
      (1 / 192 : ℝ) • obstruction c J h := by
  simp only [fourthMidpointCoefficient, K_neg_coeff, K_neg_left,
    K_neg_right, neg_neg, obstruction_neg]
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

abbrev SpatialHessian (dim : ℕ) := Space dim →L[ℝ] Space dim →L[ℝ] Cubic dim

variable {dim : ℕ}

def forceTail (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) : (Space dim) :=
  let W₃ := v₃ + ε • v₄
  let W₂ := v₂ + ε • W₃
  let U := v₁ + ε • W₂
  2 • K c v₁ v₄ + 2 • K c v₂ W₃ + ε • K c W₃ W₃ +
    2 • K c₁ v₁ W₃ + K c₁ W₂ W₂ +
    2 • K c₂ v₁ W₂ + ε • K c₂ W₂ W₂ + K c₃ U U

theorem force_expansion (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) :
    K (c + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄) =
    ε ^ 2 • K c v₁ v₁ +
      ε ^ 3 • (2 • K c v₁ v₂ + K c₁ v₁ v₁) +
      ε ^ 4 • (2 • K c v₁ v₃ + K c v₂ v₂ + 2 • K c₁ v₁ v₂ + K c₂ v₁ v₁) +
      ε ^ 5 • forceTail c c₁ c₂ c₃ v₁ v₂ v₃ v₄ ε := by
  simp only [forceTail, K_add_coeff, K_smul_coeff, K_add_left, K_add_right,
    K_smul_left, K_smul_right, K_symm]
  module

def coefficientTail (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) : (Cubic dim) :=
  let D := d₂ + ε • d₃ + ε ^ 2 • d₄
  J (d₃ + ε • d₄) + (1 / 2 : ℝ) • (H d₁ D + H D d₁) +
    (ε / 2) • H D D

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem coefficient_expansion (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) :
    let δ := ε • d₁ + ε ^ 2 • d₂ + ε ^ 3 • d₃ + ε ^ 4 • d₄
    c + J δ + (1 / 2 : ℝ) • H δ δ =
      c + ε • J d₁ + ε ^ 2 • (J d₂ + (1 / 2 : ℝ) • H d₁ d₁) +
        ε ^ 3 • coefficientTail J H d₁ d₂ d₃ d₄ ε := by
  simp only [coefficientTail, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply]
  module

def secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (1 / 8 - (1 / 2) * (t - 1 / 2) ^ 2 : ℝ) • K c h h

def thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 3 / 6 - (t - 1 / 2) / 24) • cubicJetVector c J h

def secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (-(t - 1 / 2)) • K c h h

def thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 2 / 2 - 1 / 24) • cubicJetVector c J h

def fourthJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) : ℝ → (Space dim) :=
  fourthDirichlet (fourthAccelerationZero c J h) (fourthAccelerationTwo c J (H h h) h)

def fourthJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (t - 1 / 2) • fourthAccelerationZero c J h +
    ((t - 1 / 2) ^ 3 / 3) • fourthAccelerationTwo c J (H h h) h

def approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • ((t - 1 / 2) • h) + ε ^ 2 • secondJet c h t +
    ε ^ 3 • thirdJet c J h t + ε ^ 4 • fourthJet c J H h t

def approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • h + ε ^ 2 • secondJetVelocity c h t +
    ε ^ 3 • thirdJetVelocity c J h t + ε ^ 4 • fourthJetVelocity c J H h t

def approxAcceleration (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε ^ 2 • (-K c h h) + ε ^ 3 • ((t - 1 / 2) • cubicJetVector c J h) +
    ε ^ 4 • (fourthAccelerationZero c J h +
      (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h)

@[simp] theorem secondJet_zero (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 0 = 0 := by
  norm_num [secondJet]
@[simp] theorem secondJet_one (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 1 = 0 := by
  norm_num [secondJet]
@[simp] theorem thirdJet_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 0 = 0 := by norm_num [thirdJet]
@[simp] theorem thirdJet_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 1 = 0 := by norm_num [thirdJet]

@[simp] theorem approxDisplacement_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 0 = (-ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

@[simp] theorem approxDisplacement_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 1 = (ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

theorem hasDerivAt_secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJet c h) (secondJetVelocity c h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / 8 - (1 / 2) * (s - 1 / 2) ^ 2)
      (-(t - 1 / 2)) t := by
    apply (((hs.pow 2).const_mul (1 / 2)).const_sub (1 / 8)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (K c h h)

theorem hasDerivAt_secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJetVelocity c h) (-K c h h) t := by
  have hs := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ secondJetVelocity c h s) _ t
  simpa [secondJetVelocity] using hs.neg.smul_const (K c h h)

theorem hasDerivAt_thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJet c J h) (thirdJetVelocity c J h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 6 - (s - 1 / 2) / 24)
      ((t - 1 / 2) ^ 2 / 2 - 1 / 24) t := by
    apply (((hs.pow 3).div_const 6).sub (hs.div_const 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJetVelocity c J h) ((t - 1 / 2) • cubicJetVector c J h) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 - 1 / 24)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).div_const 2).sub_const (1 / 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxDisplacement c J H h ε) (approxVelocity c J H h ε t) t := by
  have h₁ := (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).smul_const h).const_smul ε
  have h₂ := (hasDerivAt_secondJet c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJet c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxDisplacement c J H h ε s) _ t
  simpa [approxDisplacement, approxVelocity, fourthJet, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

theorem hasDerivAt_approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxVelocity c J H h ε) (approxAcceleration c J H h ε t) t := by
  have h₁ := hasDerivAt_const t (ε • h)
  have h₂ := (hasDerivAt_secondJetVelocity c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJetVelocity c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet_velocity (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxVelocity c J H h ε s) _ t
  simpa [approxVelocity, approxAcceleration, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem cubic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (secondJetVelocity c h t) + K (J ((t - 1 / 2) • h)) h h =
      -((t - 1 / 2) • cubicJetVector c J h) := by
  simp [secondJetVelocity, cubicJetVector, sub_eq_add_neg, K]
  module

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem quartic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (thirdJetVelocity c J h t) +
      K c (secondJetVelocity c h t) (secondJetVelocity c h t) +
      2 • K (J ((t - 1 / 2) • h)) h (secondJetVelocity c h t) +
      K (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h)) h h =
      -(fourthAccelerationZero c J h +
        (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h) := by
  letI : AddMonoid (Cubic dim) := (cubicSubspace dim).addCommMonoid.toAddMonoid
  simp only [secondJetVelocity, thirdJetVelocity, secondJet, fourthAccelerationZero,
    fourthAccelerationTwo, cubicJetVector, sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℝ,
    map_smul, ContinuousLinearMap.smul_apply, K_add_coeff, K_neg_coeff, K_smul_coeff,
    K_add_left, K_add_right, K_neg_left, K_neg_right, K_smul_left, K_smul_right]
  module

def approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  forceTail c (J ((t - 1 / 2) • h))
    (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h))
    (coefficientTail J H ((t - 1 / 2) • h) (secondJet c h t)
      (thirdJet c J h t) (fourthJet c J H h t) ε)
    h (secondJetVelocity c h t) (thirdJetVelocity c J h t) (fourthJetVelocity c J H h t) ε

theorem approx_residual_exact (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    let δ := approxDisplacement c J H h ε t
    approxAcceleration c J H h ε t +
      K (c + J δ + (1 / 2 : ℝ) • H δ δ)
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t) =
      ε ^ 5 • approxResidualTail c J H h ε t := by
  dsimp only
  unfold approxDisplacement approxVelocity
  rw [coefficient_expansion, force_expansion, cubic_force_coefficient, quartic_force_coefficient]
  unfold approxAcceleration approxResidualTail
  module

def approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  (t - 1 / 2) • h + ε • secondJet c h t +
    ε ^ 2 • thirdJet c J h t + ε ^ 3 • fourthJet c J H h t

def approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  h + ε • secondJetVelocity c h t +
    ε ^ 2 • thirdJetVelocity c J h t + ε ^ 3 • fourthJetVelocity c J H h t

theorem approxDisplacement_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxDisplacement c J H h ε t = ε • approxDisplacementScaled c J H h ε t := by
  unfold approxDisplacement approxDisplacementScaled
  module

theorem approxVelocity_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxVelocity c J H h ε t = ε • approxVelocityScaled c J H h ε t := by
  unfold approxVelocity approxVelocityScaled
  module

theorem continuous_approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxDisplacementScaled c J H h p.1 p.2) := by
  unfold approxDisplacementScaled secondJet thirdJet fourthJet fourthDirichlet
  fun_prop

theorem continuous_approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxVelocityScaled c J H h p.1 p.2) := by
  unfold approxVelocityScaled secondJetVelocity thirdJetVelocity fourthJetVelocity
  fun_prop

theorem continuous_K_family {X : Type*} [TopologicalSpace X]
    {c : X → (Cubic dim)} {u v : X → (Space dim)} (hc : Continuous c) (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun x ↦ K (c x) (u x) (v x)) := by
  exact ((continuous_subtype_val.comp hc).clm_apply hu).clm_apply hv

theorem continuous_approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxResidualTail c J H h p.1 p.2) := by
  let D₁ (p : ℝ × ℝ) : (Space dim) := (p.2 - 1 / 2) • h
  let D₂ (p : ℝ × ℝ) : (Space dim) := secondJet c h p.2
  let D₃ (p : ℝ × ℝ) : (Space dim) := thirdJet c J h p.2
  let D₄ (p : ℝ × ℝ) : (Space dim) := fourthJet c J H h p.2
  have hD₁ : Continuous D₁ := by unfold D₁; fun_prop
  have hD₂ : Continuous D₂ := by unfold D₂ secondJet; fun_prop
  have hD₃ : Continuous D₃ := by unfold D₃ thirdJet; fun_prop
  have hD₄ : Continuous D₄ := by unfold D₄ fourthJet fourthDirichlet; fun_prop
  let V₂ (p : ℝ × ℝ) : (Space dim) := secondJetVelocity c h p.2
  let V₃ (p : ℝ × ℝ) : (Space dim) := thirdJetVelocity c J h p.2
  let V₄ (p : ℝ × ℝ) : (Space dim) := fourthJetVelocity c J H h p.2
  have hV₂ : Continuous V₂ := by unfold V₂ secondJetVelocity; fun_prop
  have hV₃ : Continuous V₃ := by unfold V₃ thirdJetVelocity; fun_prop
  have hV₄ : Continuous V₄ := by unfold V₄ fourthJetVelocity; fun_prop
  have hε : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hH {f g : ℝ × ℝ → (Space dim)} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ H (f p) (g p)) := (H.continuous.comp hf).clm_apply hg
  let D (p : ℝ × ℝ) : (Space dim) := D₂ p + p.1 • D₃ p + p.1 ^ 2 • D₄ p
  have hD : Continuous D := (hD₂.add (hε.smul hD₃)).add ((hε.pow 2).smul hD₄)
  let C₁ (p : ℝ × ℝ) : (Cubic dim) := J (D₁ p)
  let C₂ (p : ℝ × ℝ) : (Cubic dim) := J (D₂ p) + (1 / 2 : ℝ) • H (D₁ p) (D₁ p)
  let C₃ (p : ℝ × ℝ) : (Cubic dim) := coefficientTail J H (D₁ p) (D₂ p) (D₃ p) (D₄ p) p.1
  have hC₁ : Continuous C₁ := J.continuous.comp hD₁
  have hC₂ : Continuous C₂ :=
    (J.continuous.comp hD₂).add ((hH hD₁ hD₁).const_smul (1 / 2 : ℝ))
  have hhalf : Continuous (fun p : ℝ × ℝ ↦ p.1 / 2) := by fun_prop
  have hC₃ : Continuous C₃ :=
    ((J.continuous.comp (hD₃.add (hε.smul hD₄))).add
      (((hH hD₁ hD).add (hH hD hD₁)).const_smul (1 / 2 : ℝ))).add
      (hhalf.smul (hH hD hD))
  let W₃ (p : ℝ × ℝ) : (Space dim) := V₃ p + p.1 • V₄ p
  let W₂ (p : ℝ × ℝ) : (Space dim) := V₂ p + p.1 • W₃ p
  let U (p : ℝ × ℝ) : (Space dim) := h + p.1 • W₂ p
  have hW₃ : Continuous W₃ := hV₃.add (hε.smul hV₄)
  have hW₂ : Continuous W₂ := hV₂.add (hε.smul hW₃)
  have hh : Continuous (fun _ : ℝ × ℝ ↦ h) := continuous_const
  have hc : Continuous (fun _ : ℝ × ℝ ↦ c) := continuous_const
  have hU : Continuous U := hh.add (hε.smul hW₂)
  have a₁ := (continuous_K_family hc hh hV₄).const_smul (2 : ℕ)
  have a₂ := (continuous_K_family hc hV₂ hW₃).const_smul (2 : ℕ)
  have a₃ := hε.smul (continuous_K_family hc hW₃ hW₃)
  have a₄ := (continuous_K_family hC₁ hh hW₃).const_smul (2 : ℕ)
  have a₅ := continuous_K_family hC₁ hW₂ hW₂
  have a₆ := (continuous_K_family hC₂ hh hW₂).const_smul (2 : ℕ)
  have a₇ := hε.smul (continuous_K_family hC₂ hW₂ hW₂)
  have a₈ := continuous_K_family hC₃ hU hU
  exact ((((((a₁.add a₂).add a₃).add a₄).add a₅).add a₆).add a₇).add a₈

theorem approx_uniform_bounds (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ R : ℝ, 0 ≤ R ∧
      ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        ‖approxDisplacement c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxVelocity c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxResidualTail c J H h ε t‖ ≤ R := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxDisplacementScaled c J H h).continuousOn
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxVelocityScaled c J H h).continuousOn
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxResidualTail c J H h).continuousOn
  let B := max 1 (max D V)
  have hDB : D ≤ B := (le_max_left D V).trans (le_max_right 1 (max D V))
  have hVB : V ≤ B := (le_max_right D V).trans (le_max_right 1 (max D V))
  refine ⟨B, le_max_left _ _, max 0 T, le_max_left _ _, ?_⟩
  intro ε t hε ht
  have hp : (ε,t) ∈ S := ⟨abs_le.mp hε, ht⟩
  refine ⟨?_, ?_, (hT (ε,t) hp).trans (le_max_right _ _)⟩
  · rw [approxDisplacement_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxDisplacementScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hD (ε,t) hp).trans hDB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _
  · rw [approxVelocity_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxVelocityScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hV (ε,t) hp).trans hVB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _

theorem approxDisplacement_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) =
      (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h := by
  simp only [approxDisplacement, secondJet, thirdJet, fourthJet,
    fourthDirichlet_coefficient]
  norm_num
  module

theorem approxDisplacement_add_opposite_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) +
      approxDisplacement (-c) (-J) (-H) h ε (1 / 2) =
      (ε ^ 4 / 192) • obstruction c J h := by
  have hk : K (-c) h h = -K c h h := by
    exact K_neg_coeff c h h
  rw [approxDisplacement_midpoint, approxDisplacement_midpoint]
  simp only [ContinuousLinearMap.neg_apply, hk]
  calc
    (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h +
        ((ε ^ 2 / 8) • -K c h h + ε ^ 4 • fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) =
      ε ^ 4 • (fourthMidpointCoefficient c J (H h h) h +
        fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) := by module
    _ = _ := by
      rw [fourthMidpointCoefficient_add_opposite]
      module

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped Topology

namespace EuclideanMidpointRigidity

set_option maxHeartbeats 800000 in
theorem second_order_line_remainder {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x v a : ℝ → V} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t - a 0‖ ≤ M) :
    ‖x 1 - x 0 - v 0 - (1 / 2 : ℝ) • a 0‖ ≤ M := by
  let vErr : ℝ → V := fun t ↦ v t - t • a 0
  have hvErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt vErr (a t - a 0) t := by
    simpa only [vErr, one_smul] using
      (hv t ht).fun_sub ((hasDerivAt_id' t).smul_const (a 0))
  have hvBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖vErr t - vErr 0‖ ≤ M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hvErr s hs).hasDerivWithinAt)
      (fun s hs ↦ ha s (Ico_subset_Icc_self hs)) t ht
    exact h.trans (by simpa only [sub_zero] using mul_le_of_le_one_right hM ht.2)
  let xErr : ℝ → V := fun t ↦ x t - t • v 0 - (t ^ 2 / 2) • a 0
  have hxErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt xErr (vErr t - vErr 0) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      apply (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      norm_num <;> ring
    apply (((hx t ht).fun_sub ((hasDerivAt_id' t).smul_const (v 0))).fun_sub
      (hp.smul_const (a 0))).congr_deriv
    simp only [vErr, one_smul, zero_smul, sub_zero]
    abel
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs ↦ (hxErr s hs).hasDerivWithinAt)
    (fun s hs ↦ hvBound s (Ico_subset_Icc_self hs))
  simpa [xErr, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

set_option maxHeartbeats 800000 in
theorem second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {J : U → U →L[ℝ] V} {H : U → U →L[ℝ] U →L[ℝ] V}
    {S : Set U} {p d : U} {η : ℝ} (hη : 0 ≤ η)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ S)
    (hf : ∀ y ∈ S, HasFDerivAt f (J y) y)
    (hJ : ∀ y ∈ S, HasFDerivAt J (H y) y)
    (hH : ∀ y ∈ S, ‖H y - H p‖ ≤ η) :
    ‖f (p + d) - f p - J p d - (1 / 2 : ℝ) • H p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • d) d t := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const d)
  have hfline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ f (p + s • d)) (J (p + t • d) d) t :=
    (hf _ (hseg t ht)).comp_hasDerivAt t (hline t)
  have hJline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ J (p + s • d) d) (H (p + t • d) d d) t := by
    apply (((hJ _ (hseg t ht)).comp_hasDerivAt t (hline t)).clm_apply
      (hasDerivAt_const t d)).congr_deriv
    simp only [Function.comp_apply, map_zero, add_zero]
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖H (p + t • d) d d - H (p + (0 : ℝ) • d) d d‖ ≤ η * ‖d‖ ^ 2 := by
    simp only [zero_smul, add_zero]
    calc
      ‖H (p + t • d) d d - H p d d‖ = ‖((H (p + t • d) - H p) d) d‖ := by rfl
      _ ≤ ‖(H (p + t • d) - H p) d‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H (p + t • d) - H p‖ * ‖d‖) * ‖d‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (η * ‖d‖) * ‖d‖ := by
        gcongr
        exact hH _ (hseg t ht)
      _ = η * ‖d‖ ^ 2 := by ring
  have h := second_order_line_remainder (mul_nonneg hη (sq_nonneg ‖d‖))
    hfline hJline hvar
  simpa using h

set_option maxHeartbeats 800000 in
theorem exists_second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {Ω : Set U} {p : U}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), Metric.ball p r ⊆ Ω ∧ ∀ d : U, ‖d‖ < r →
      ‖f (p + d) - f p - fderiv ℝ f p d -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hJ : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hHc : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    (hJ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).continuousAt (hΩ.mem_nhds hp)
  have hsmall : ∀ᶠ y in nhds p,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) p‖ < η := by
    have h : ∀ᶠ y in nhds p, fderiv ℝ (fderiv ℝ f) y ∈
        Metric.ball (fderiv ℝ (fderiv ℝ f) p) η :=
      hHc.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ f) p) hη)
    filter_upwards [h] with y hy
    rw [Metric.mem_ball] at hy
    rw [← dist_eq_norm (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) p)]
    exact hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsmall.and (hΩ.mem_nhds hp))
  refine ⟨r, hr, fun y hy ↦ (hball hy).2, ?_⟩
  intro d hd
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • d ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hd
  exact second_order_spatial_remainder hη.le hseg
    (fun y hy ↦ ((hf.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ ((hJ.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ (hball hy).1.le)

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem dirichlet_stability (x v a : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ R + Lx * ‖x t‖ + Lv * ‖v t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t‖ ≤ R / (1-Lx-Lv) := by
  have hxc : ContinuousOn x (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) (hxc.norm.sup hvc.norm)
  let M := max ‖x s‖ ‖v s‖
  have hxM : ∀ u ∈ Icc (0 : ℝ) 1, ‖x u‖ ≤ M :=
    fun u hu ↦ (le_max_left _ _).trans (hmax hu)
  have hvM : ∀ u ∈ Icc (0 : ℝ) 1, ‖v u‖ ≤ M :=
    fun u hu ↦ (le_max_right _ _).trans (hmax hu)
  have haM : ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ ≤ R + Lx * M + Lv * M := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left (hxM u hu) hLx
    have h2 := mul_le_mul_of_nonneg_left (hvM u hu) hLv
    linarith [hres u hu]
  have hMx : ‖x s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_position_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMv : ‖v s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_velocity_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMM : M ≤ R + Lx * M + Lv * M := max_le hMx hMv
  have hd : 0 < 1-Lx-Lv := by linarith
  have hfinal : M ≤ R / (1-Lx-Lv) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  exact ⟨(hxM t ht).trans hfinal, (hvM t ht).trans hfinal⟩

theorem bvp_stability (x v a y w b : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a t - b t‖ ≤ R + Lx * ‖x t - y t‖ + Lv * ‖v t - w t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - y t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t - w t‖ ≤ R / (1-Lx-Lv) := by
  exact dirichlet_stability (fun s ↦ x s - y s) (fun s ↦ v s - w s)
    (fun s ↦ a s - b s) R Lx Lv
    (fun s hs ↦ (hx s hs).fun_sub (hy s hs))
    (fun s hs ↦ (hv s hs).fun_sub (hw s hs))
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) hLx hLv hsmall hres t ht

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem force_difference_bound (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x - C y‖ ≤ L * ‖x-y‖)
    {x y v w : (Space dim)} (hx : x ∈ S) (hy : y ∈ S) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖K (C x) v v - K (C y) w w‖ ≤
      (8 * L * r ^ 2) * ‖x-y‖ + (16 * M * r) * ‖v-w‖ := by
  calc
    ‖K (C x) v v - K (C y) w w‖ ≤
        8 * ‖C x-C y‖ * ‖v‖ ^ 2 + 8 * ‖C y‖ * (‖v‖+‖w‖) * ‖v-w‖ :=
      norm_K_diagonal_sub_le _ _ _ _
    _ ≤ 8 * (L * ‖x-y‖) * r ^ 2 + 8 * M * (r+r) * ‖v-w‖ := by
      gcongr
      · exact hLip x hx y hy
      · exact hbound y hy
    _ = _ := by ring

theorem geodesic_polynomial_comparison
    (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r R : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x-C y‖ ≤ L * ‖x-y‖)
    (hsmall : 8 * L * r ^ 2 + 16 * M * r < 1)
    (x v y w b : ℝ → (Space dim))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt v (-K (C (x t)) (v t) (v t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hxS : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ S)
    (hyS : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ S)
    (hvsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ r)
    (hwsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ r)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t + K (C (y t)) (w t) (w t)‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t-y t‖ ≤ R / (1-8*L*r^2-16*M*r) ∧
      ‖v t-w t‖ ≤ R / (1-8*L*r^2-16*M*r) := by
  apply bvp_stability x v (fun s ↦ -K (C (x s)) (v s) (v s)) y w b
    R (8*L*r^2) (16*M*r) hx hv hy hw h0 h1
    (by positivity) (by positivity) hsmall _ t ht
  intro s hs
  have hforce := force_difference_bound C S M L r hM hL hr hbound hLip
    (hxS s hs) (hyS s hs) (hvsmall s hs) (hwsmall s hs)
  calc
    ‖-K (C (x s)) (v s) (v s) - b s‖ =
        ‖-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)) -
          (b s + K (C (y s)) (w s) (w s))‖ := by congr 1; module
    _ ≤ ‖K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)‖ +
        ‖b s + K (C (y s)) (w s) (w s)‖ := by
      simpa only [norm_neg] using norm_sub_le
        (-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)))
        (b s + K (C (y s)) (w s) (w s))
    _ ≤ R + (8*L*r^2)*‖x s-y s‖ + (16*M*r)*‖v s-w s‖ := by
      linarith [hres s hs]

theorem force_taylor_error_bound (c d : (Cubic dim)) (x v : (Space dim)) (η B ε : ℝ)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcoeff : ‖c-d‖ ≤ η * ‖x‖ ^ 2)
    (hx : ‖x‖ ≤ B * ε) (hv : ‖v‖ ≤ B * ε) :
    ‖K c v v - K d v v‖ ≤ 8 * η * B ^ 4 * ε ^ 4 := by
  have he : K c v v - K d v v = K (c-d) v v := by
    exact (K_sub_coeff c d v v).symm
  rw [he]
  calc
    ‖K (c-d) v v‖ ≤ 8 * ‖c-d‖ * ‖v‖ * ‖v‖ := norm_K_le _ _ _
    _ ≤ 8 * (η * (B*ε) ^ 2) * (B*ε) * (B*ε) := by
      gcongr
      exact hcoeff.trans (by gcongr)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem approx_actual_residual_bound (C : (Space dim) → (Cubic dim)) (p : (Space dim))
    (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (η B T ε t : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hd : ‖approxDisplacement c J H h ε t‖ ≤ B*ε)
    (hv : ‖approxVelocity c J H h ε t‖ ≤ B*ε)
    (htail : ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hcoeff : let d := approxDisplacement c J H h ε t
      ‖C (p+d) - c - J d - (1/2 : ℝ) • H d d‖ ≤ η * ‖d‖ ^ 2) :
    ‖approxAcceleration c J H h ε t +
      K (C (p + approxDisplacement c J H h ε t))
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t)‖ ≤
      (8*η*B^4+T*ε)*ε^4 := by
  let d := approxDisplacement c J H h ε t
  let v := approxVelocity c J H h ε t
  let a := approxAcceleration c J H h ε t
  let cTaylor := c + J d + (1/2 : ℝ) • H d d
  have hcoeff' : ‖C (p+d)-cTaylor‖ ≤ η * ‖d‖^2 := by
    convert! hcoeff using 1 <;> congr 1 <;> dsimp [cTaylor] <;> module
  have hforce := force_taylor_error_bound (C (p+d)) cTaylor d v η B ε
    hη hB hε hcoeff' hd hv
  have hpoly : a + K cTaylor v v = ε^5 • approxResidualTail c J H h ε t :=
    approx_residual_exact c J H h ε t
  change ‖a + K (C (p+d)) v v‖ ≤ _
  calc
    ‖a + K (C (p+d)) v v‖ = ‖(a+K cTaylor v v) +
        (K (C (p+d)) v v-K cTaylor v v)‖ := by congr 1; module
    _ ≤ ‖a+K cTaylor v v‖ + ‖K (C (p+d)) v v-K cTaylor v v‖ := norm_add_le _ _
    _ ≤ T*ε^5 + 8*η*B^4*ε^4 := by
      apply add_le_add _ hforce
      rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε 5)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left htail (pow_nonneg hε 5)
    _ = _ := by ring

theorem short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L η B T ε ρ : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 < r) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hcoeff : ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (hsize : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hεr : B*ε < r) (hερ : B*ε < ρ)
    (γ v : ℝ → (Space dim))
    (hγ : IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v) :
    ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤
      2*(8*η*B^4+T*ε)*ε^4 := by
  let y : ℝ → (Space dim) := fun t ↦ p+approxDisplacement c J H h ε t
  let w := approxVelocity c J H h ε
  let b := approxAcceleration c J H h ε
  have hy (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt y (w t) t := by
    simpa only [y,w,zero_add] using
      (hasDerivAt_const t p).fun_add (hasDerivAt_approxDisplacement c J H h ε t)
  have hw (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt w (b t) t :=
    hasDerivAt_approxVelocity c J H h ε t
  have hyS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y t ∈ Metric.ball p r := by
    change ‖p+approxDisplacement c J H h ε t-p‖ < r
    simpa only [add_sub_cancel_left] using ((hsize t ht).1.trans_lt hεr)
  have hres (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖b t+K (C (y t)) (w t) (w t)‖ ≤ (8*η*B^4+T*ε)*ε^4 :=
    approx_actual_residual_bound C p c J H h η B T ε t hη hB hε
      (hsize t ht).1 (hsize t ht).2.1 (hsize t ht).2.2
      (hcoeff _ ((hsize t ht).1.trans_lt hερ))
  have hcmp := geodesic_polynomial_comparison C (Metric.ball p r) M L r
    ((8*η*B^4+T*ε)*ε^4) hM hL hr.le hbound hLip (by linarith)
    γ v y w b hγ.1.1 (by simpa using hγ.1.2) hy hw
    (by simpa [y, approxDisplacement_zero, sub_eq_add_neg, neg_div, neg_smul] using hγ.2.1)
    (by simpa [y, approxDisplacement_one] using hγ.2.2.1)
    (fun t ht ↦ hγ.2.2.2 t ht |>.1) hyS
    (fun t ht ↦ (hγ.2.2.2 t ht).2.le)
    (fun t ht ↦ (hsize t ht).2.1.trans hεr.le) hres (1/2) (by norm_num)
  have hden : 0 < 1-8*L*r^2-16*M*r := by linarith
  have hR : 0 ≤ (8*η*B^4+T*ε)*ε^4 := by positivity
  refine hcmp.1.trans ?_
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem exists_short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < δ → ∀ γ v : ℝ → (Space dim),
      IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v →
      ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤ κ*ε^4 := by
  obtain ⟨B,hB,T,hT,hsize⟩ := approx_uniform_bounds c J H h
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let η := κ / (32*B^4)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ρ,hρ,hcoeff⟩ := hTaylor η hη
  let δ := min 1 (min (r/B) (min (ρ/B) (κ/(4*(T+1)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ γ v hγ
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεr : ε < r/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' (min_le_right _ _))
  have hερ : ε < ρ/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hεT : ε < κ/(4*(T+1)) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hBr : B*ε < r := by nlinarith [(lt_div_iff₀ hBpos).mp hεr]
  have hBρ : B*ε < ρ := by nlinarith [(lt_div_iff₀ hBpos).mp hερ]
  have hεabs : |ε| ≤ 1 := by simpa only [abs_of_nonneg hε] using hε1.le
  have hsizeε : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T := by
    intro t ht
    simpa only [abs_of_nonneg hε] using (hsize ε t hεabs ht)
  have happrox := short_geodesic_approximation C p c J H h r M L η B T ε ρ
    hM hL hr hη.le hBpos.le hT hε hbound hLip hsmall hcoeff
    hsizeε
    hBr hBρ γ v hγ
  have hηeq : 16*η*B^4 = κ/2 := by
    dsimp [η]
    field_simp [ne_of_gt hBpos]
    ring
  have hTε : 4*T*ε ≤ κ := by
    have := (lt_div_iff₀ (show 0 < 4*(T+1) by positivity)).mp hεT
    nlinarith
  refine happrox.trans ?_
  have hc : 2*(8*η*B^4+T*ε) ≤ κ := by nlinarith
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hε 4)

end EuclideanMidpointRigidity
end
end

section

open Set Metric
open scoped ContDiff

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem local_coefficient_bounds {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ball p r ⊆ Ω ∧
      (∀ x ∈ ball p r, ‖C x‖ ≤ M) ∧
      (∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x - C y‖ ≤ L * ‖x-y‖) ∧
      8 * L * r^2 + 16 * M * r < 1/2 := by
  have hc : ContDiffAt ℝ 1 C p :=
    ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)
  obtain ⟨L,U,hU,hLip⟩ := hc.exists_lipschitzOnWith
  obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hΩ.mem_nhds hp))
  let M : ℝ := ‖C p‖ + L
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) L.coe_nonneg
  have hs : 0 < (L : ℝ) + M + 1 := by positivity
  let r := min e (min 1 ((64*((L : ℝ)+M+1))⁻¹))
  have hr : 0 < r := lt_min he (lt_min (by norm_num) (inv_pos.mpr (by positivity)))
  have hre : r ≤ e := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hri : r ≤ (64*((L : ℝ)+M+1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball p r ⊆ U ∩ Ω := fun x hx => heU (ball_subset_ball hre hx)
  refine ⟨r,hr,M,hM,L,L.coe_nonneg,fun x hx => (hsub hx).2,?_,?_,?_⟩
  · intro x hx
    have hpU : p ∈ U := (heU (mem_ball_self he)).1
    have hb := hLip.norm_sub_le (hsub hx).1 hpU
    have hd : ‖x-p‖ ≤ 1 := (mem_ball.mp hx).le.trans hr1
    calc
      ‖C x‖ ≤ ‖C x-C p‖+‖C p‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ)*‖x-p‖+‖C p‖ := add_le_add hb le_rfl
      _ ≤ M := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg]
  · intro x hx y hy
    exact hLip.norm_sub_le (hsub hx).1 (hsub hy).1
  · have hi : r * (64*((L : ℝ)+M+1)) ≤ 1 := by
      rw [inv_eq_one_div] at hri
      exact (le_div_iff₀ (by positivity)).mp hri
    have hrs : r^2 ≤ r := by nlinarith
    have hLr := mul_le_mul_of_nonneg_left hrs L.coe_nonneg
    have hL0 := mul_nonneg L.coe_nonneg hr.le
    nlinarith

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem neg_coeff_taylor_remainder (C : (Space dim) → (Cubic dim)) (p d : (Space dim)) (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) :
    ‖(-C) (p+d) - (-c) - (-J) d - (1 / 2 : ℝ) • (-H) d d‖ =
      ‖C (p+d) - c - J d - (1 / 2 : ℝ) • H d d‖ := by
  simp only [Pi.neg_apply, neg_apply]
  rw [show -C (p+d) - (-c) - (-J d) - (1 / 2 : ℝ) • (-H d d) =
    -(C (p+d) - c - J d - (1 / 2 : ℝ) • H d d) by module]
  exact norm_neg _

theorem norm_neg_coeff_sub (C : (Space dim) → (Cubic dim)) (p q : (Space dim)) :
    ‖(-C) p - (-C) q‖ = ‖C p - C q‖ := by
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem isGeodesicSegment_neg (C : (Space dim) → (Cubic dim)) (γ v : ℝ → (Space dim)) :
    IsGeodesicSegment C (-1) γ v ↔ IsGeodesicSegment (-C) 1 γ v := by
  have hk (c : (Cubic dim)) (u : (Space dim)) : K (-c) u u = -K c u u := by
    exact K_neg_coeff c u u
  simp only [IsGeodesicSegment, Pi.neg_apply, hk, neg_neg, one_smul,
    neg_smul, neg_one_smul]

theorem isShortGeodesic_neg (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (r : ℝ) (P Q : (Space dim)) (γ v : ℝ → (Space dim)) :
    IsShortGeodesic C (-1) p r P Q γ v ↔ IsShortGeodesic (-C) 1 p r P Q γ v := by
  simp only [IsShortGeodesic, isGeodesicSegment_neg]

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set Metric

theorem obstruction_of_short_complementary_pairs {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hpairs : ArbitrarilyShortComplementaryPairs C p) (h : (Space dim)) :
    obstruction (C p) (fderiv ℝ C p) h = 0 := by
  let c := C p
  let J := fderiv ℝ C p
  let H : (SpatialHessian dim) := fderiv ℝ (fderiv ℝ C) p
  let e := obstruction c J h
  change e = 0
  by_contra he
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
  let κ := ‖e‖ / 1000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨r,hr,M,hM,L,hL,_hsub,hbound,hLip,hsmall⟩ := local_coefficient_bounds hΩ hp hC
  have hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,_hsub,herr⟩ := exists_second_order_spatial_remainder hΩ hp hC hη
    exact ⟨ρ,hρ,herr⟩
  have hTaylorMinus : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖(-C) (p+d)-(-c)-(-J) d-(1/2 : ℝ)•(-H) d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,herr⟩ := hTaylor η hη
    refine ⟨ρ,hρ,?_⟩
    intro d hd
    rw [neg_coeff_taylor_remainder]
    exact herr d hd
  obtain ⟨δPlus,hδPlus,hPlus⟩ := exists_short_geodesic_approximation
    C p c J H h r M L hr hM hL hbound hLip hsmall hTaylor κ hκ
  obtain ⟨δMinus,hδMinus,hMinus⟩ := exists_short_geodesic_approximation
    (-C) p (-c) (-J) (-H) h r M L hr hM hL
    (fun x hx ↦ by simpa only [Pi.neg_apply, norm_neg] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [norm_neg_coeff_sub] using hLip x hx y hy)
    hsmall hTaylorMinus κ hκ
  obtain ⟨δPair,hδPair,hPair⟩ := hpairs r hr
  obtain ⟨ε,hε,hεδ⟩ := exists_between
    (show 0 < min δPlus (min δMinus (δPair/(‖h‖+1))) by positivity)
  have hεPlus : ε < δPlus := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεMinus : ε < δMinus := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεEnd : ε < δPair/(‖h‖+1) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_right _ _))
  have hscalar : (ε/2)*‖h‖ < δPair := by
    have hh := (lt_div_iff₀ (show 0 < ‖h‖+1 by positivity)).mp hεEnd
    nlinarith [norm_nonneg h]
  have hP : p-(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm]
    have hh : p-(ε/2)•h-p = -((ε/2)•h) := by module
    rw [hh, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  have hQ : p+(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  obtain ⟨γPlus,vPlus,γMinus,vMinus,hγPlus,hγMinus,hcomp⟩ := hPair _ _ hP hQ
  have herrPlus := hPlus ε hε.le hεPlus γPlus vPlus hγPlus
  have herrMinus := hMinus ε hε.le hεMinus γMinus vMinus
    ((isShortGeodesic_neg C p r _ _ γMinus vMinus).mp hγMinus)
  let dPlus := approxDisplacement c J H h ε (1/2)
  let dMinus := approxDisplacement (-c) (-J) (-H) h ε (1/2)
  have hdefect : ‖dPlus+dMinus‖ ≤ 2*κ*ε^4 := by
    calc
      ‖dPlus+dMinus‖ = ‖(p+dPlus-γPlus (1/2))+(p+dMinus-γMinus (1/2))‖ := by
        congr 1
        have hsum : p+p = γPlus (1/2)+γMinus (1/2) := by
          calc
            p+p = (p-(ε/2)•h)+(p+(ε/2)•h) := by module
            _ = _ := hcomp.symm
        calc
          dPlus+dMinus = (p+dPlus)+(p+dMinus)-(p+p) := by module
          _ = _ := by rw [hsum]; module
      _ ≤ ‖p+dPlus-γPlus (1/2)‖+‖p+dMinus-γMinus (1/2)‖ := norm_add_le _ _
      _ ≤ κ*ε^4+κ*ε^4 := add_le_add
        (by simpa only [norm_sub_rev] using herrPlus)
        (by simpa only [norm_sub_rev] using herrMinus)
      _ = _ := by ring
  have hpoly : dPlus+dMinus = (ε^4/192)•e :=
    approxDisplacement_add_opposite_midpoint c J H h ε
  rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hdefect
  have hε4 : 0 < ε^4 := pow_pos hε 4
  have hnorm : ‖e‖/192 ≤ 2*κ := by
    apply le_of_mul_le_mul_right (a := ε^4) _ hε4
    nlinarith
  dsimp [κ] at hnorm
  linarith

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

theorem obstruction_of_localMidpointInvariance (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) {p : Space d} (hp : p ∈ Ω) (h : Space d) :
    obstruction (C p) (fderiv ℝ C p) h = 0 :=
  obstruction_of_short_complementary_pairs hΩ hp hc
    (localMidpointInvariance_arbitrarilyShort hΩ hp hc hm) h

theorem QuarticOn.of_midpoint (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) : QuarticOn Ω C :=
  fun _ hp h ↦ obstruction_of_localMidpointInvariance hΩ hc hm hp h

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedDeriv_spatial_line {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (p v : U) (t : ℝ) (ht : p+t • v ∈ Ω) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ f (p+s • v)) t =
      iteratedFDeriv ℝ k f (p+t • v) (fun _ ↦ v) := by
  let A := (fun y : U ↦ p+y) ⁻¹' Ω
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hA : IsOpen A := hΩ.preimage (continuous_const.add continuous_id)
  have hB : IsOpen (L ⁻¹' A) := hA.preimage L.continuous
  have hshift : ContDiffOn ℝ ∞ (fun y : U ↦ f (p+y)) A :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx ↦ hx)
  have hcomp := L.iteratedFDerivWithin_comp_right hshift hA.uniqueDiffOn hB.uniqueDiffOn
    (show L t ∈ A from ht) (i := k) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)
  rw [iteratedFDerivWithin_of_isOpen k hB (show t ∈ L ⁻¹' A from ht),
    iteratedFDerivWithin_of_isOpen k hA (show L t ∈ A from ht),
    iteratedFDeriv_comp_add_left] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k ((fun y : U ↦ f (p+y)) ∘ L) t) (fun _ ↦ (1:ℝ)) = _
  rw [hcomp]
  simp [L]

def spatialTaylor (f : U → V) (n : ℕ) (p v : U) : V :=
  ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹) •
    iteratedFDeriv ℝ k f p (fun _ ↦ v)

theorem exists_spatialTaylor_bound {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {p : U} (hp : p ∈ Ω) (n : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ v : U, ‖v‖ < ρ →
      ‖f (p+v) - spatialTaylor f n p v‖ ≤ M*‖v‖^(n+1) := by
  let M := ‖iteratedFDeriv ℝ (n+1) f p‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have horder : (n : WithTop ℕ∞) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (n+1))
  have hcont := (hf.contDiffAt (hΩ.mem_nhds hp)).continuousAt_iteratedFDeriv
    (k := n+1) (by simpa only [Nat.cast_add, Nat.cast_one] using horder)
  have hb : ∀ᶠ x in 𝓝 p, ‖iteratedFDeriv ℝ (n+1) f x‖ < M :=
    hcont.norm (Iio_mem_nhds (show ‖iteratedFDeriv ℝ (n+1) f p‖ < M by dsimp [M]; linarith))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hp) hb)
  refine ⟨ρ,M/(n.factorial:ℝ),hρ,by positivity,?_⟩
  intro v hv
  let line := fun t : ℝ ↦ p+t • v
  let F := f ∘ line
  have hseg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line t ∈ ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [line, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hF {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ F t :=
    (hf.contDiffAt (hΩ.mem_nhds (hball (hseg ht)).1)).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have heval (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k F (Icc (0:ℝ) 1) t =
        iteratedFDeriv ℝ k f (line t) (fun _ ↦ v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hF ht).of_le (m := (k : ℕ)) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)) ht]
    exact iteratedDeriv_spatial_line hΩ hf p v t (hball (hseg ht)).1 k
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) F (Icc (0:ℝ) 1) t‖ ≤ M*‖v‖^(n+1) := by
    rw [heval _ ht]
    have h := (iteratedFDeriv ℝ (n+1) f (line t)).le_opNorm (fun _ ↦ v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hball (hseg ht)).2.le (by positivity))
  have hT := taylor_mean_remainder_bound (n := n) (show (0:ℝ) ≤ 1 from zero_le_one)
    (fun t (ht : t ∈ Icc (0:ℝ) 1) ↦ ((hF ht).of_le horder).contDiffWithinAt)
    (show (1:ℝ) ∈ Icc 0 1 by simp) hder
  rw [taylor_within_apply] at hT
  simp only [sub_zero, one_pow, mul_one, heval _ (show (0:ℝ) ∈ Icc 0 1 by simp),
    F, Function.comp_apply, line, zero_smul, one_smul, add_zero] at hT
  unfold spatialTaylor
  convert hT using 1
  ring

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev SpatialForm (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ U) V

def symmetricPart {n : ℕ} (B : SpatialForm U V n) : SpatialForm U V n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), B.domDomCongr σ

theorem symmetricPart_apply {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U) :
    symmetricPart B v = (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), B (v ∘ σ) := by
  classical
  simp [symmetricPart, ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def]

theorem symmetricPart_perm {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U)
    (τ : Equiv.Perm (Fin n)) : symmetricPart B (v ∘ τ) = symmetricPart B v := by
  classical
  rw [symmetricPart_apply, symmetricPart_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) ↦ B (v ∘ σ))

theorem symmetricPart_diagonal {n : ℕ} (B : SpatialForm U V n) (v : U) :
    symmetricPart B (fun _ ↦ v) = B (fun _ ↦ v) := by
  rw [symmetricPart_apply]
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Function.comp_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]

def listForm (B : ∀ k, SpatialForm U V k) (vs : List U) : V :=
  symmetricPart (B vs.length) vs.get

private theorem perm_get_equiv {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ σ : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (σ i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l l' _ ih =>
    obtain ⟨σ,hσ⟩ := ih
    let e := (finSuccEquiv l.length).trans (σ.optionCongr.trans (finSuccEquiv l'.length).symm)
    refine ⟨e,?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e]
    · simpa [e] using hσ j
  | swap a b l =>
    let σ : Equiv.Perm (Fin (l.length+2)) := Equiv.swap 0 1
    refine ⟨σ,?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · simp [σ]
    · simp [σ]
    · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ 1 := by
        change k.succ.succ ≠ (0 : Fin (l.length+1)).succ
        exact fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h)
      simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ,hσ⟩ := ih₁
    obtain ⟨τ,hτ⟩ := ih₂
    exact ⟨σ.trans τ, fun i ↦ (hσ i).trans (hτ (σ i))⟩

private theorem form_congr (B : ∀ k, SpatialForm U V k) {n m : ℕ} (hlen : n=m)
    (u : Fin n → U) (v : Fin m → U) (σ : Fin n ≃ Fin m) (hσ : ∀ i, u i = v (σ i)) :
    symmetricPart (B n) u = symmetricPart (B m) v := by
  subst m
  exact (congrArg (symmetricPart (B n)) (funext hσ)).trans
    (symmetricPart_perm _ _ σ)

theorem listForm_perm (B : ∀ k, SpatialForm U V k) {xs ys : List U} (h : xs.Perm ys) :
    listForm B xs = listForm B ys := by
  obtain ⟨σ,hσ⟩ := perm_get_equiv h
  exact form_congr B h.length_eq xs.get ys.get σ hσ

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

def same (p q : TimePolynomial) : Bool := (collect (p ++ scale (-1) q)).isEmpty

def differentiate (p : TimePolynomial) : TimePolynomial :=
  p.filterMap fun m ↦ if m.power = 0 then none else
    some {m with power := m.power-1, coeff := m.coeff*m.power}

def atTime (p : TimePolynomial) (t : ℚ) : TimePolynomial :=
  collect (p.map (fun m ↦ {m with power := 0, coeff := m.coeff*t^m.power}))

def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Term.value (m : Term) (f : Tree → V) (t : ℝ) : V :=
  ((m.coeff:ℝ)*t^m.power) • f m.tree

def value (p : TimePolynomial) (f : Tree → V) (t : ℝ) : V :=
  (p.map (fun m ↦ m.value f t)).sum

private theorem value_combine (m : Term) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (combine m p) f t = m.value f t + value p f t := by
  induction p with
  | nil =>
    by_cases hm : m.coeff = 0 <;> simp [combine, value, Term.value, hm]
  | cons n ns ih =>
    by_cases ht : m.tree = n.tree ∧ m.power = n.power
    · by_cases hc : m.coeff + n.coeff = 0
      · have h' : m.coeff = -n.coeff := eq_neg_of_add_eq_zero_left hc
        simp [combine, ht, value, Term.value, h']
      · simp [combine, ht, hc, value, Term.value, add_mul, add_smul, add_assoc]
    · simp only [combine, if_neg ht, value, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      abel

theorem value_collect (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (collect p) f t = value p f t := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change value (combine m (collect ms)) f t = m.value f t + value ms f t
    rw [value_combine, ih]

theorem value_scale (s : ℚ) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (scale s p) f t = (s:ℝ) • value p f t := by
  induction p with
  | nil => simp [scale,value]
  | cons m ms ih =>
    change ({m with coeff := s*m.coeff}:Term).value f t + value (scale s ms) f t =
      (s:ℝ) • (m.value f t + value ms f t)
    simp [Term.value, ih, smul_add, smul_smul, mul_assoc]

theorem same_sound {p q : TimePolynomial} (h : same p q = true) (f : Tree → V) (t : ℝ) :
    value p f t = value q f t := by
  have hc : collect (p ++ scale (-1) q) = [] := List.isEmpty_iff.mp h
  have hv := congrArg (fun s ↦ value s f t) hc
  change value (collect (p ++ scale (-1) q)) f t = 0 at hv
  rw [value_collect] at hv
  have happ (a b : TimePolynomial) : value (a++b) f t = value a f t+value b f t := by
    simp [value]
  rw [happ, value_scale] at hv
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using hv

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

def compositions : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, k+1 => (List.range n).flatMap fun i ↦
      (compositions (n-(i+1)) k).map ((i+1) :: ·)

def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def productTerm (ps : List Term) (u v : Term) : Option Term := do
  let tree ← product (ps.map Term.tree) u.tree v.tree
  return ⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩

def applyProduct (positions : List TimePolynomial) (left right : TimePolynomial) : TimePolynomial :=
  (choices positions).flatMap fun ps ↦
    left.flatMap fun u ↦ right.filterMap (productTerm ps u)

def forcing (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) : TimePolynomial :=
  collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap fun ds ↦
      let positions := (ds.take s).map (fun j ↦ paths[j]?.getD [])
      match ds.drop s with
      | [i,j] => scale (-σ/(s.factorial:ℚ))
          (applyProduct positions (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
      | _ => [])

def signedPaths (σ : ℚ) : List TimePolynomial :=
  [2,3,4,5,6].foldl (fun paths n ↦ paths ++ [dirichlet (forcing σ paths n)])
    [[],[⟨.direction,1,1⟩]]

def midpointCoefficient (n : ℕ) : TimePolynomial :=
  collect (atTime ((signedPaths 1)[n]?.getD []) 0 ++ atTime ((signedPaths (-1))[n]?.getD []) 0)

def boundaryEquations (σ : ℚ) : Bool :=
  let paths := signedPaths σ
  [2,3,4,5,6].all fun n ↦
    let p := paths[n]?.getD []
    same (differentiate (differentiate p)) (forcing σ paths n) &&
      same (atTime p (-1)) [] && same (atTime p 1) []

def canonical : Tree → Tree
  | .direction => .direction
  | t@(.k u v) => (product [] (canonical u) (canonical v)).getD t
  | t@(.j p u v) => (product [canonical p] (canonical u) (canonical v)).getD t
  | t@(.hess p q u v) => (product [canonical p,canonical q] (canonical u) (canonical v)).getD t
  | t@(.third p q r u v) =>
    (product [canonical p,canonical q,canonical r] (canonical u) (canonical v)).getD t
  | t@(.fourth p q r s u v) =>
    (product [canonical p,canonical q,canonical r,canonical s] (canonical u) (canonical v)).getD t

def literal (rows : List (ℚ × Tree)) : TimePolynomial :=
  rows.map fun (q,t) ↦ ⟨canonical t,0,q⟩

def affineSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let l := Tree.k h k
  let m := Tree.k h l
  let n := Tree.k k k
  let L := Tree.k h
  let U := Tree.j h k h
  let V := Tree.j k h h
  let T := Tree.j h h h
  scale (1/180) (literal [
    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
    (2,L (.k k T)), (4,L (.j h l h)), (12,L (.j h k k)),
    (-18,L (.j k k h)), (-6,L (.j l h h)),
    (12,.k k (L T)), (-16,.k k U), (26,.k k V), (-12,.k l T),
    (24,.j h m h), (-8,.j h n h), (-4,.j h l k),
    (-32,.j k l h), (9,.j k k k), (12,.j l k h),
    (-22,.j m h h), (14,.j n h h)])

def higherSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let U := Tree.j h h h
  let V := Tree.hess h h h h
  let W := Tree.third h h h h h
  literal [
    (1/90,.k h W), (-1/45,.j h h V), (7/180,.j V h h),
    (-1/180,.hess h h h U), (1/60,.hess h U h h),
    (-1/45,.third h h h h k), (1/40,.third h h k h h)]

end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem value_append (p q : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (p++q) f t = value p f t+value q f t := by simp [value]

theorem value_atTime (p : TimePolynomial) (f : Tree → V) (s : ℚ) (t : ℝ) :
    value (atTime p s) f t = value p f (s:ℝ) := by
  rw [atTime,value_collect]
  induction p with
  | nil => rfl
  | cons m ms ih =>
    exact congrArg₂ (·+·) (show ({m with power := 0, coeff := m.coeff*s^m.power}:Term).value f t =
      m.value f (s:ℝ) by simp [Term.value]) ih

private theorem hasDerivAt_term (m : Term) (f : Tree → V) (t : ℝ) :
    HasDerivAt (m.value f) (((m.coeff:ℝ)*m.power*t^(m.power-1)) • f m.tree) t := by
  have h := ((hasDerivAt_pow m.power t).const_mul (m.coeff:ℝ)).smul_const (f m.tree)
  change HasDerivAt (fun x : ℝ ↦ ((m.coeff:ℝ)*x^m.power) • f m.tree) _ t
  simpa only [mul_assoc] using h

theorem hasDerivAt_value (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    HasDerivAt (value p f) (value (differentiate p) f t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons m ms ih =>
    have h := (hasDerivAt_term m f t).fun_add ih
    change HasDerivAt (fun x ↦ m.value f x + value ms f x) _ t
    by_cases hz : m.power = 0
    · simpa [differentiate, hz] using h
    · simp only [differentiate, List.filterMap_cons, hz, reduceIte]
      change HasDerivAt _ (({m with power := m.power-1, coeff := m.coeff*m.power}:Term).value f t +
        value (differentiate ms) f t) t
      simpa [Term.value] using h

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}
abbrev Derivatives (d : ℕ) := ∀ k, SpatialForm (Space d) (Cubic d) k

def Tree.realize (D : Derivatives d) (z : (Space d)) : Tree → (Space d)
  | .direction => z
  | .k u v => K (listForm D []) (u.realize D z) (v.realize D z)
  | .j p u v => K (listForm D [p.realize D z]) (u.realize D z) (v.realize D z)
  | .hess p q u v => K (listForm D [p.realize D z,q.realize D z]) (u.realize D z) (v.realize D z)
  | .third p q r u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z])
      (u.realize D z) (v.realize D z)
  | .fourth p q r s u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z,s.realize D z])
      (u.realize D z) (v.realize D z)

private theorem insertTree_perm (x : Tree) (xs : List Tree) :
    (insertTree x xs).Perm (x::xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertTree]
    split
    · rfl
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

private theorem sorted_perm (xs : List Tree) : (xs.foldr insertTree []).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (insertTree_perm x _).trans (ih.cons x)

private theorem branch_realize {ps : List Tree} {u v w : Tree} (hw : branch ps u v = some w)
    (D : Derivatives d) (z : (Space d)) :
    w.realize D z = K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  unfold branch at hw
  split at hw <;> simp_all <;> subst w <;> rfl

theorem product_realize {ps : List Tree} {u v w : Tree} (hw : product ps u v = some w)
    (D : Derivatives d) (z : (Space d)) :
    w.realize D z = K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  have hs := listForm_perm D ((sorted_perm ps).map (Tree.realize D z))
  unfold product at hw
  split at hw
  · simpa only [hs] using branch_realize hw D z
  · rw [K_symm]
    simpa only [hs] using branch_realize hw D z

private theorem branch_exists (ps : List Tree) (u v : Tree) (hs : ps.length ≤ 4) :
    ∃ w, branch ps u v = some w := by
  rcases ps with _ | ⟨a,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨b,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨c,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨d,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨e,ps⟩
  · exact ⟨_,rfl⟩
  simp at hs
  omega

theorem product_exists (ps : List Tree) (u v : Tree) (hs : ps.length ≤ 4) :
    ∃ w, product ps u v = some w := by
  have hl := (sorted_perm ps).length_eq.trans_le hs
  unfold product
  split <;> exact branch_exists _ _ _ hl

def fieldDerivatives (C : (Space d) → (Cubic d)) (p : (Space d)) : Derivatives d :=
  fun k ↦ iteratedFDeriv ℝ k C p

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def taylorModel (D : Derivatives d) (n : ℕ) (v : (Space d)) : (Cubic d) :=
  ((List.range (n+1)).map fun s ↦ (s.factorial:ℝ)⁻¹ • listForm D (List.replicate s v)).sum

theorem listForm_replicate (D : Derivatives d) (n : ℕ) (v : (Space d)) :
    listForm D (List.replicate n v) = D n (fun _ ↦ v) := by
  have hv : (List.replicate n v).get = fun _ ↦ v := by
    funext i
    simp
  rw [listForm, hv, symmetricPart_diagonal]
  exact congrArg (fun k ↦ D k (fun _ ↦ v)) (List.length_replicate (n := n) (a := v))

theorem sum_map_range {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem taylorModel_field (C : (Space d) → (Cubic d)) (p : (Space d)) (n : ℕ) (v : (Space d)) :
    taylorModel (fieldDerivatives C p) n v = spatialTaylor C n p v := by
  simp only [taylorModel, listForm_replicate, sum_map_range, fieldDerivatives, spatialTaylor]

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem realize_product_default (D : Derivatives d) (z : (Space d))
    (ps : List Tree) (u v fallback : Tree) (hs : ps.length ≤ 4) :
    ((product ps u v).getD fallback).realize D z =
      K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  obtain ⟨w,hw⟩ := product_exists ps u v hs
  simpa only [hw,Option.getD_some] using product_realize hw D z

theorem canonical_realize (t : Tree) (D : Derivatives d) (z : (Space d)) :
    (canonical t).realize D z = t.realize D z := by
  induction t <;> simp [canonical, realize_product_default, Tree.realize, *]

theorem value_literal (rows : List (ℚ × Tree)) (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    value (literal rows) (Tree.realize D z) t =
      (rows.map (fun q ↦ (q.1:ℝ) • q.2.realize D z)).sum := by
  simp [literal,value,Term.value,List.map_map,Function.comp_def,canonical_realize]

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V α : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (D : ∀ k, SpatialForm U V k)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private theorem get_cons_eq (a : U) (xs : List U) :
    (a::xs).get = Fin.cons a xs.get := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem listForm_head_add (a b : U) (xs : List U) :
    listForm D ((a+b)::xs) = listForm D (a::xs) + listForm D (b::xs) := by
  simpa only [listForm, List.length_cons, get_cons_eq] using
    (symmetricPart (D (xs.length+1))).cons_add xs.get a b

private theorem listForm_head_smul (a : U) (s : ℝ) (xs : List U) :
    listForm D ((s • a)::xs) = s • listForm D (a::xs) := by
  simpa only [listForm, List.length_cons, get_cons_eq] using
    (symmetricPart (D (xs.length+1))).cons_smul xs.get s a

private theorem listForm_middle (pre post : List U) (a : U) :
    listForm D (pre ++ a::post) = listForm D (a::(pre++post)) :=
  listForm_perm D List.perm_middle

theorem listForm_middle_add (pre post : List U) (a b : U) :
    listForm D (pre ++ (a+b)::post) =
      listForm D (pre ++ a::post) + listForm D (pre ++ b::post) := by
  simp only [listForm_middle D pre post, listForm_head_add]

theorem listForm_middle_smul (pre post : List U) (s : ℝ) (a : U) :
    listForm D (pre ++ (s • a)::post) = s • listForm D (pre ++ a::post) := by
  simp only [listForm_middle D pre post, listForm_head_smul]

private theorem listForm_middle_sum (pre post : List U) (vs : List α) (f : α → U) :
    listForm D (pre ++ (vs.map f).sum::post) =
      (vs.map (fun a ↦ listForm D (pre ++ (f a)::post))).sum := by
  induction vs with
  | nil => simpa using listForm_middle_smul D pre post 0 (0:U)
  | cons m ms ih => simp only [List.map_cons, List.sum_cons, listForm_middle_add, ih]

theorem listForm_product_scalars (xs : List α) (s : α → ℝ) (f : α → U) :
    listForm D (xs.map fun a ↦ s a • f a) = (xs.map s).prod • listForm D (xs.map f) := by
  suffices ∀ pre : List U, listForm D (pre ++ xs.map fun a ↦ s a • f a) =
        (xs.map s).prod • listForm D (pre ++ xs.map f) by simpa using this []
  induction xs with
  | nil => intro pre; simp
  | cons a xs ih =>
    intro pre
    simp only [List.map_cons, List.prod_cons, listForm_middle_smul, mul_smul]
    simpa using congrArg (fun v : V ↦ s a • v) (ih (pre ++ [f a]))

theorem sum_flatMap_eq {γ δ : Type*} [AddMonoid δ] (l : List γ) (F : γ → List δ) :
    (l.flatMap F).sum = (l.map fun a ↦ (F a).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

theorem listForm_choices (xss : List (List α)) (f : α → U) :
    listForm D (xss.map fun vs ↦ (vs.map f).sum) =
      ((Jet.choices xss).map fun args ↦ listForm D (args.map f)).sum := by
  suffices ∀ pre : List U, listForm D (pre ++ xss.map fun vs ↦ (vs.map f).sum) =
      ((Jet.choices xss).map fun args ↦ listForm D (pre ++ args.map f)).sum by simpa using this []
  induction xss with
  | nil => intro pre; simp [Jet.choices]
  | cons vs ss ih =>
    intro pre
    simp only [List.map_cons, listForm_middle_sum, Jet.choices, List.map_flatMap, sum_flatMap_eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simpa [List.map_map, Function.comp_def] using ih (pre ++ [f a])

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem coeff_product (ps : List Term) (t : ℝ) :
    ((ps.map Term.coeff).prod:ℝ) * t^(ps.map Term.power).sum =
      (ps.map (fun a ↦ (a.coeff:ℝ)*t^a.power)).prod := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Rat.cast_mul, pow_add, ← ih]
    ring

private theorem productTerm_value (ps : List Term) (u v : Term) (hs : ps.length ≤ 4)
    (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    ∃ w, productTerm ps u v = some w ∧
      w.value f t = K (listForm D (ps.map (fun a ↦ a.value f t))) (u.value f t) (v.value f t) := by
  let f := Tree.realize D h
  obtain ⟨tree,ht⟩ := product_exists (ps.map Term.tree) u.tree v.tree (by simpa using hs)
  refine ⟨⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩,
    by simp [productTerm,ht],?_⟩
  simp only [Term.value, Rat.cast_mul, pow_add]
  rw [product_realize ht D h, listForm_product_scalars (D := D)]
  simp only [K_smul_coeff, K_smul_left, K_smul_right, smul_smul, List.map_map, Function.comp_def]
  rw [← coeff_product ps t]
  congr 1
  ring

private theorem value_right (ps : List Term) (u : Term) (right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (right.filterMap (productTerm ps u)) f t =
      K (listForm D (ps.map (fun a ↦ a.value f t))) (u.value f t) (value right f t) := by
  dsimp only
  induction right with
  | nil => simp [value,K]
  | cons v vs ih =>
    obtain ⟨w,hw,hval⟩ := productTerm_value ps u v hs D h t
    simp only [List.filterMap_cons,hw]
    change w.value _ t + value (vs.filterMap _) _ t = K _ _ (v.value _ t+value vs _ t)
    rw [hval,ih,K_add_right]

private theorem value_pair (ps : List Term) (left right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (left.flatMap fun u ↦ right.filterMap (productTerm ps u)) f t =
      K (listForm D (ps.map (fun a ↦ a.value f t))) (value left f t) (value right f t) := by
  dsimp only
  induction left with
  | nil => simp [value,K]
  | cons u us ih =>
    simp only [List.flatMap_cons, value_append, value_right _ _ _ hs D h t, ih]
    exact (K_add_left _ _ _ _).symm

theorem length_of_mem_choices {α : Type*} {ps : List α} {vs : List (List α)}
    (hp : ps ∈ choices vs) : ps.length = vs.length := by
  induction vs generalizing ps with
  | nil => simpa [choices] using hp
  | cons ys vs ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨a,_,p,hp,rfl⟩ := hp
    simp [ih hp]

theorem value_applyProduct (ps : List TimePolynomial) (left right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (applyProduct ps left right) f t =
      K (listForm D (ps.map (fun p ↦ value p f t))) (value left f t) (value right f t) := by
  let f := Tree.realize D h
  have hsum (args : List (List Term)) (hsize : ∀ a ∈ args, a.length ≤ 4) :
      value (args.flatMap fun a ↦ left.flatMap fun u ↦ right.filterMap (productTerm a u)) f t =
      K ((args.map fun a ↦ listForm D (a.map (fun m ↦ m.value f t))).sum)
        (value left f t) (value right f t) := by
    induction args with
    | nil => simp [value,K]
    | cons a args ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, value_append, K_add_coeff]
      rw [value_pair a left right (hsize a (by simp)) D h t, ih (fun b hb ↦ hsize b (by simp [hb]))]
  dsimp only
  unfold applyProduct
  rw [hsum (choices ps) (fun a ha ↦ (length_of_mem_choices ha).trans_le hs)]
  congr 1
  exact (listForm_choices D ps (fun m ↦ m.value f t)).symm

end EuclideanMidpointRigidity.Jet
end
end

section

namespace EuclideanMidpointRigidity.Jet

def positiveOrders (m : ℕ) := (List.range m).map (·+1)

def boundedChoices (m k : ℕ) := choices (List.replicate k (positiveOrders m))

private theorem filter_prepend_sum (ds : List (List ℕ)) (a n : ℕ) :
    ((ds.map (a::·)).filter (fun l ↦ decide (l.sum=n))) =
      if a ≤ n then (ds.filter (fun l ↦ decide (l.sum=n-a))).map (a::·) else [] := by
  rw [List.filter_map]
  by_cases h : a ≤ n
  · rw [if_pos h]
    congr 1
    apply List.filter_congr
    intro x _
    change decide (a+x.sum=n) = decide (x.sum=n-a)
    by_cases hx : x.sum=n-a
    · simp [hx, Nat.add_sub_of_le h]
    · simp [hx, show ¬ a+x.sum=n by omega]
  · simp only [if_neg h, Function.comp_def, List.sum_cons]
    have hx (x : List ℕ) : ¬a+x.sum=n := by omega
    simp [hx]

theorem boundedChoices_filter (m n k : ℕ) (hn : n ≤ m) :
    (boundedChoices m k).filter (fun ds ↦ decide (ds.sum=n)) = compositions n k := by
  induction k generalizing n with
  | zero =>
    by_cases h : n=0 <;> simp [boundedChoices,choices,compositions,h,eq_comm]
  | succ k ih =>
    change (((positiveOrders m).flatMap fun i ↦ (boundedChoices m k).map (i::·)).filter
      (fun ds ↦ decide (ds.sum=n))) = _
    simp only [positiveOrders, List.flatMap_map, List.filter_flatMap,
      filter_prepend_sum]
    have hr : List.range m = List.range n ++ (List.range (m-n)).map (n+·) := by
      rw [← List.range_add, Nat.add_sub_of_le hn]
    rw [hr,List.flatMap_append]
    have hexcess : ((List.range (m-n)).map (n+·)).flatMap (fun a ↦
        if a+1 ≤ n then ((boundedChoices m k).filter (fun l ↦ decide (l.sum=n-(a+1)))).map ((a+1)::·)
        else []) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      rw [if_neg (by omega)]
    rw [hexcess,List.append_nil]
    apply List.flatMap_congr
    intro i hi
    have hlt := List.mem_range.mp hi
    rw [if_pos (by omega), ih _ (by omega)]

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def amplitudeSum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (ε : ℝ) (X : ℕ → V) : V :=
  ((positiveOrders m).map (fun i ↦ ε^i • X i)).sum

def tupleValue (D : Derivatives d) (X V : ℕ → (Space d)) (s : ℕ) (ds : List ℕ) : (Space d) :=
  match ds.drop s with
  | [i,j] => K (listForm D ((ds.take s).map X)) (V i) (V j)
  | _ => 0

theorem choices_append {α : Type*} (xs ys : List (List α)) :
    choices (xs++ys) = (choices xs).flatMap (fun a ↦ (choices ys).map (a++·)) := by
  induction xs with
  | nil => simp [choices]
  | cons ss xs ih =>
    simp [choices,ih,List.flatMap_assoc,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def]

private theorem boundedChoices_two_right (m s : ℕ) :
    boundedChoices m (s+2) = (boundedChoices m s).flatMap (fun pos ↦
      (positiveOrders m).flatMap fun i ↦ (positiveOrders m).map fun j ↦ pos ++ [i,j]) := by
  unfold boundedChoices
  rw [List.replicate_add, choices_append]
  simp [choices,List.replicate_succ,List.map_flatMap,← List.map_eq_flatMap,Function.comp_def]

private theorem tupleValue_append (D : Derivatives d) (X V : ℕ → (Space d))
    (s : ℕ) (p : List ℕ) (hl : p.length=s) (i j : ℕ) :
    tupleValue D X V s (p++[i,j]) = K (listForm D (p.map X)) (V i) (V j) := by
  subst s
  simp [tupleValue]

private theorem K_sum_right {α : Type*} (c : (Cubic d)) (x : (Space d)) (vs : List α) (Y : α → (Space d)) :
    K c x (vs.map Y).sum = (vs.map (fun v ↦ K c x (Y v))).sum := by
  induction vs with
  | nil => simp [K]
  | cons v vs ih => simp [ih]

private theorem K_sum_left {α : Type*} (c : (Cubic d)) (x : (Space d)) (vs : List α) (Y : α → (Space d)) :
    K c (vs.map Y).sum x = (vs.map (fun v ↦ K c (Y v) x)).sum := by
  induction vs with
  | nil => simp [K]
  | cons v vs ih => simp [ih]

theorem K_sum_coeff {α : Type*} (u v : (Space d)) (as : List α) (C : α → (Cubic d)) :
    K (as.map C).sum u v = (as.map (fun a ↦ K (C a) u v)).sum := by
  induction as with
  | nil => simp [K]
  | cons a as ih => simp [ih]

theorem box_product (D : Derivatives d) (X V : ℕ → (Space d)) (m s : ℕ) :
    K (listForm D (List.replicate s ((positiveOrders m).map X).sum))
      ((positiveOrders m).map V).sum ((positiveOrders m).map V).sum =
      ((boundedChoices m (s+2)).map (tupleValue D X V s)).sum := by
  have hs := listForm_choices D (List.replicate s (positiveOrders m)) X
  simp only [List.map_replicate] at hs
  rw [hs,K_sum_coeff,boundedChoices_two_right]
  simp only [List.map_flatMap,sum_flatMap_eq,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [K_sum_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [K_sum_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact (tupleValue_append D X V s p
    (by simpa [boundedChoices] using length_of_mem_choices hp) i j).symm

private theorem prod_powers (p : List ℕ) (ε : ℝ) : (p.map fun i ↦ ε^i).prod = ε^p.sum := by
  induction p with
  | nil => simp
  | cons i p ih => simp [ih,pow_add]

theorem tupleValue_scaled (D : Derivatives d) (X V : ℕ → (Space d)) (s : ℕ) (ds : List ℕ) (ε : ℝ) :
    tupleValue D (fun n ↦ ε^n • X n) (fun n ↦ ε^n • V n) s ds =
      ε^ds.sum • tupleValue D X V s ds := by
  unfold tupleValue
  generalize he : ds.drop s = tail
  rcases tail with _ | ⟨i,tail⟩
  · simp
  rcases tail with _ | ⟨j,tail⟩
  · simp
  rcases tail with _ | ⟨k,tail⟩
  · have hadd : ds.sum = (ds.take s).sum+i+j := by
      have hh := congrArg List.sum (List.take_append_drop s ds)
      simp [he] at hh
      omega
    simp only [listForm_product_scalars,prod_powers,K_smul_coeff,K_smul_left,K_smul_right,
      smul_smul,hadd,pow_add,mul_assoc,mul_left_comm,mul_comm]
  · simp

theorem amplitude_box_product (D : Derivatives d) (X V : ℕ → (Space d)) (m s : ℕ) (ε : ℝ) :
    K (listForm D (List.replicate s (amplitudeSum m ε X)))
      (amplitudeSum m ε V) (amplitudeSum m ε V) =
      ((boundedChoices m (s+2)).map (fun ds ↦ ε^ds.sum • tupleValue D X V s ds)).sum := by
  unfold amplitudeSum
  rw [box_product D (fun i ↦ ε^i • X i) (fun i ↦ ε^i • V i) m s]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ds _
  exact tupleValue_scaled D X V s ds ε

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem compact_power_sum_bound {α : Type*} (terms : List α) (deg : α → ℕ)
    (f : α → ℝ → V) {S : Set ℝ} (hs : IsCompact S) (k : ℕ)
    (hk : ∀ a ∈ terms, k ≤ deg a) (hf : ∀ a ∈ terms, ContinuousOn (f a) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε t : ℝ), |ε| ≤ 1 → t ∈ S →
      ‖(terms.map (fun a ↦ ε^(deg a) • f a t)).sum‖ ≤ M*|ε|^k := by
  induction terms with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a terms ih =>
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hf a (by simp))
    obtain ⟨M,hM,hrest⟩ := ih (fun i hi ↦ hk i (by simp [hi])) (fun i hi ↦ hf i (by simp [hi]))
    refine ⟨max B 0+M,by positivity,?_⟩
    intro ε t hε ht
    have hpow := pow_le_pow_of_le_one (abs_nonneg ε) hε (hk a (by simp))
    have hterm : ‖ε^(deg a) • f a t‖ ≤ |ε|^k * max B 0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul hpow ((hB t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ |ε|^k * max B 0 + M*|ε|^k := add_le_add hterm (hrest ε t hε ht)
      _ = _ := by ring

def horner : List V → ℝ → V
  | [], _ => 0
  | a :: p, t => a+t • horner p t

theorem continuous_horner (p : List V) : Continuous (horner p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.smul ih)

theorem horner_coefficients_zero (p : List V) {δ M : ℝ} (hδ : 0 < δ)
    (hb : ∀ t : ℝ, 0< t → t<δ → ‖horner p t‖ ≤ M*t^p.length) :
    ∀ a ∈ p, a=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0< t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t<δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    have hnorm : Tendsto (fun x : ℝ ↦ ‖horner (a::p) x‖) (𝓝[>] 0) (𝓝 ‖horner (a::p) 0‖) :=
      (continuous_horner (a::p)).norm.continuousAt.continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ M*t^(a::p).length) (𝓝[>] 0) (𝓝 (M*(0:ℝ)^(a::p).length)) :=
      (continuous_const.mul (continuous_id.pow _)).continuousAt.continuousWithinAt
    have hle := le_of_tendsto_of_tendsto hnorm hlim
      ((hpos.and hsmall).mono fun t ht ↦ hb t ht.1 ht.2)
    have ha : a=0 := by simpa [horner] using hle
    have htail (t : ℝ) (ht : 0< t) (htδ : t<δ) : ‖horner p t‖ ≤ M*t^p.length := by
      have h := hb t ht htδ
      simp only [horner, ha, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        List.length_cons, pow_succ] at h
      apply le_of_mul_le_mul_right (a := t) _ ht
      linarith only [h]
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hm
    · exact ha
    · exact ih htail b hm

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set
variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def degreeCoefficient (terms : List α) (degree : α → ℕ) (f : α → V) (k : ℕ) : V :=
  ((terms.filter (fun a ↦ decide (degree a=k))).map f).sum

private theorem degreeCoefficient_cons (a : α) (terms : List α) (degree : α → ℕ)
    (f : α → V) (k : ℕ) :
    degreeCoefficient (a::terms) degree f k =
      (if degree a=k then f a else 0) + degreeCoefficient terms degree f k := by
  by_cases h : degree a=k <;> simp [degreeCoefficient,h]

theorem collect_amplitude_degrees (terms : List α) (degree : α → ℕ) (f : α → V)
    (cut : ℕ) (ε : ℝ) :
    (terms.map (fun a ↦ ε^(degree a) • f a)).sum =
      (∑ k ∈ Finset.range (cut+1), ε^k • degreeCoefficient terms degree f k) +
      (((terms.filter (fun a ↦ decide (cut< degree a))).map fun a ↦ ε^(degree a) • f a).sum) := by
  induction terms with
  | nil => simp [degreeCoefficient]
  | cons a terms ih =>
    have hsingle : (∑ k ∈ Finset.range (cut+1), ε^k • (if degree a=k then f a else 0)) =
        if degree a≤ cut then ε^(degree a) • f a else 0 := by
      simp [smul_ite,Nat.lt_succ_iff]
    simp only [List.map_cons,List.sum_cons,degreeCoefficient_cons,smul_add,Finset.sum_add_distrib,
      hsingle,ih]
    by_cases h : cut< degree a
    · simp [h,(not_le.mpr h)]
      abel
    · simp [h,le_of_not_gt h,add_assoc]

theorem uniform_remainder_after_collection (terms : List α) (degree : α → ℕ)
    (f : α → ℝ → V) {S : Set ℝ} (hS : IsCompact S) (cut : ℕ)
    (hf : ∀ a ∈ terms, ContinuousOn (f a) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε t : ℝ), |ε|≤1 → t ∈ S →
      ‖(terms.map (fun a ↦ ε^(degree a) • f a t)).sum -
        (∑ k ∈ Finset.range (cut+1), ε^k • degreeCoefficient terms degree (fun a ↦ f a t) k)‖
        ≤ M*|ε|^(cut+1) := by
  let high := terms.filter (fun a ↦ decide (cut< degree a))
  have hi {a : α} (ha : a ∈ high) : a ∈ terms ∧ cut< degree a := by
    simpa [high] using ha
  obtain ⟨M,hM,hb⟩ := compact_power_sum_bound high degree f hS (cut+1)
    (fun _ h ↦ (hi h).2) (fun _ h ↦ hf _ (hi h).1)
  refine ⟨M,hM,?_⟩
  intro ε t hε ht
  rw [collect_amplitude_degrees terms degree (fun a ↦ f a t) cut ε,add_sub_cancel_left]
  exact hb ε t hε ht

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def forceIndexEnumeration (m arity : ℕ) :
    {xs : List (ℕ × List ℕ) // xs =
      (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·)} := 
  Classical.choice ⟨⟨_,rfl⟩⟩

def forceIndices (m arity : ℕ) : List (ℕ × List ℕ) := (forceIndexEnumeration m arity).1

theorem forceIndices_eq (m arity : ℕ) : forceIndices m arity =
    (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·) :=
  (forceIndexEnumeration m arity).2

def forceDegree (a : ℕ × List ℕ) := a.2.sum

def forceValue (σ : ℚ) (D : Derivatives d) (X V : ℕ → (Space d)) (a : ℕ × List ℕ) : (Space d) :=
  (-(σ:ℝ)/(a.1.factorial:ℝ)) • tupleValue D X V a.1 a.2

theorem full_force_expansion (σ : ℚ) (D : Derivatives d) (X V : ℕ → (Space d))
    (m arity : ℕ) (ε : ℝ) :
    (-(σ:ℝ)) • K (taylorModel D arity (amplitudeSum m ε X)) (amplitudeSum m ε V)
      (amplitudeSum m ε V) =
      ((forceIndices m arity).map fun a ↦ ε^(forceDegree a) • forceValue σ D X V a).sum := by
  simp only [taylorModel, K_sum_coeff, K_smul_coeff, amplitude_box_product, List.smul_sum,
    List.map_map, Function.comp_def, forceIndices_eq, List.map_flatMap, sum_flatMap_eq,
    forceDegree, forceValue, smul_smul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem compositions_eq_nil_of_lt (n k : ℕ) (hk : n< k) : compositions n k = [] := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [ih (n-(i+1)) (by omega)]

theorem degreeCoefficient_force {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ × List ℕ → V) (n : ℕ) (hn : n≤6) :
    degreeCoefficient (forceIndices 6 4) forceDegree f n =
      ((List.range (n-1)).map (fun s ↦ ((compositions n (s+2)).map (fun ds ↦ f (s,ds))).sum)).sum := by
  simp only [degreeCoefficient, forceIndices_eq, forceDegree, List.filter_flatMap, List.filter_map,
    List.map_flatMap, sum_flatMap_eq, List.map_map, Function.comp_def]
  change ((List.range (4+1)).map fun s ↦
    (((boundedChoices 6 (s+2)).filter (fun ds ↦ decide (ds.sum=n))).map
      (fun ds ↦ f (s,ds))).sum).sum = _
  have hfilter (s : ℕ) := boundedChoices_filter 6 n (s+2) hn
  simp only [hfilter]
  have hr : List.range 5 = List.range (n-1) ++ (List.range (5-(n-1))).map ((n-1)+·) := by
    rw [← List.range_add, Nat.add_sub_of_le (by omega : n-1≤5)]
  rw [show 4+1=5 by decide, hr,List.map_append,List.sum_append]
  suffices (((List.range (5-(n-1))).map ((n-1)+·)).map
      (fun s ↦ ((compositions n (s+2)).map (fun ds ↦ f (s,ds))).sum)).sum=0 by rw [this,add_zero]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  simp [compositions_eq_nil_of_lt n (n-1+i+2) (by omega)]

end EuclideanMidpointRigidity.Jet
end
end

section

namespace EuclideanMidpointRigidity.Jet.DirichletTables
open EuclideanMidpointRigidity.Jet.Tree (direction)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def withSign (negative : Bool) (q : ℚ) : ℚ := if negative then -q else q

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree1 : Tree := .k direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree2 : Tree := .j direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree3 : Tree := .k direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree4 : Tree := .hess direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree5 : Tree := .j tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree6 : Tree := .j direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree7 : Tree := .k direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree8 : Tree := .k direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree9 : Tree := .k tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree10 : Tree := .third direction direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree11 : Tree := .hess direction tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree12 : Tree := .hess direction direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree13 : Tree := .j tree2 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree14 : Tree := .j tree3 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree15 : Tree := .j tree1 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree16 : Tree := .j direction direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree17 : Tree := .j direction direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree18 : Tree := .j direction tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree19 : Tree := .k direction tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree20 : Tree := .k direction tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree21 : Tree := .k direction tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree22 : Tree := .k direction tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree23 : Tree := .k direction tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree24 : Tree := .k direction tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree25 : Tree := .k tree1 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree26 : Tree := .k tree1 tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree27 : Tree := .fourth direction direction direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree28 : Tree := .third direction direction tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree29 : Tree := .third direction direction direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree30 : Tree := .hess direction tree2 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree31 : Tree := .hess direction tree3 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree32 : Tree := .hess tree1 tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree33 : Tree := .hess direction tree1 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree34 : Tree := .hess direction direction direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree35 : Tree := .hess direction direction direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree36 : Tree := .hess direction direction tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree37 : Tree := .j tree4 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree38 : Tree := .j tree5 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree39 : Tree := .j tree6 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree40 : Tree := .j tree7 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree41 : Tree := .j tree8 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree42 : Tree := .j tree9 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree43 : Tree := .j tree2 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree44 : Tree := .j tree3 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree45 : Tree := .j tree1 direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree46 : Tree := .j tree1 direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree47 : Tree := .j tree1 tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree48 : Tree := .j direction direction tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree49 : Tree := .j direction direction tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree50 : Tree := .j direction direction tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree51 : Tree := .j direction direction tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree52 : Tree := .j direction direction tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree53 : Tree := .j direction direction tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree54 : Tree := .j direction tree1 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree55 : Tree := .j direction tree1 tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree56 : Tree := .k direction tree10
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree57 : Tree := .k direction tree11
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree58 : Tree := .k direction tree12
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree59 : Tree := .k direction tree13
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree60 : Tree := .k direction tree14
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree61 : Tree := .k direction tree15
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree62 : Tree := .k direction tree16
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree63 : Tree := .k direction tree17
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree64 : Tree := .k direction tree18
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree65 : Tree := .k direction tree19
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree66 : Tree := .k direction tree20
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree67 : Tree := .k direction tree21
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree68 : Tree := .k direction tree22
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree69 : Tree := .k direction tree23
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree70 : Tree := .k direction tree24
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree71 : Tree := .k direction tree25
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree72 : Tree := .k direction tree26
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree73 : Tree := .k tree1 tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree74 : Tree := .k tree1 tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree75 : Tree := .k tree1 tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree76 : Tree := .k tree1 tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree77 : Tree := .k tree1 tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree78 : Tree := .k tree1 tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree79 : Tree := .k tree2 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree80 : Tree := .k tree3 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree81 : Tree := .k tree3 tree3

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force2 (negative : Bool) : TimePolynomial :=
  [⟨tree1, 0, withSign negative (-1)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path2 (negative : Bool) : TimePolynomial := dirichlet (force2 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force3 (negative : Bool) : TimePolynomial :=
  [⟨tree2, 1, withSign negative (-1)⟩, ⟨tree3, 1, 2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path3 (negative : Bool) : TimePolynomial := dirichlet (force3 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force4 (negative : Bool) : TimePolynomial :=
  [⟨tree4, 2, withSign negative (-1/2)⟩, ⟨tree5, 2, 1/2⟩, ⟨tree5, 0, -1/2⟩,
    ⟨tree6, 2, 2⟩, ⟨tree7, 2, 1⟩, ⟨tree7, 0, -1/3⟩,
    ⟨tree8, 2, withSign negative (-2)⟩, ⟨tree8, 0, withSign negative (2/3)⟩, ⟨tree9, 2, withSign negative (-1)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path4 (negative : Bool) : TimePolynomial := dirichlet (force4 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force5 (negative : Bool) : TimePolynomial :=
  [⟨tree10, 3, withSign negative (-1/6)⟩, ⟨tree11, 3, 1/2⟩, ⟨tree11, 1, -1/2⟩,
    ⟨tree12, 3, 1⟩, ⟨tree13, 3, 1/6⟩, ⟨tree13, 1, -1/6⟩,
    ⟨tree14, 3, withSign negative (-1/3)⟩, ⟨tree14, 1, withSign negative (1/3)⟩, ⟨tree15, 3, withSign negative (-1)⟩,
    ⟨tree15, 1, withSign negative (1)⟩, ⟨tree16, 3, 1⟩, ⟨tree16, 1, -1/3⟩,
    ⟨tree17, 3, withSign negative (-2)⟩, ⟨tree17, 1, withSign negative (2/3)⟩, ⟨tree18, 3, withSign negative (-1)⟩,
    ⟨tree19, 3, 1/3⟩, ⟨tree20, 3, withSign negative (-1/3)⟩, ⟨tree20, 1, withSign negative (1)⟩,
    ⟨tree21, 3, withSign negative (-4/3)⟩, ⟨tree22, 3, withSign negative (-2/3)⟩, ⟨tree22, 1, withSign negative (2/3)⟩,
    ⟨tree23, 3, 4/3⟩, ⟨tree23, 1, -4/3⟩, ⟨tree24, 3, 2/3⟩,
    ⟨tree25, 3, withSign negative (-1)⟩, ⟨tree25, 1, withSign negative (1/3)⟩, ⟨tree26, 3, 2⟩,
    ⟨tree26, 1, -2/3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path5 (negative : Bool) : TimePolynomial := dirichlet (force5 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force6 (negative : Bool) : TimePolynomial :=
  [⟨tree27, 4, withSign negative (-1/24)⟩, ⟨tree28, 4, 1/4⟩, ⟨tree28, 2, -1/4⟩,
    ⟨tree29, 4, 1/3⟩, ⟨tree30, 4, 1/6⟩, ⟨tree30, 2, -1/6⟩,
    ⟨tree31, 4, withSign negative (-1/3)⟩, ⟨tree31, 2, withSign negative (1/3)⟩, ⟨tree32, 4, withSign negative (-1/8)⟩,
    ⟨tree32, 2, withSign negative (1/4)⟩, ⟨tree32, 0, withSign negative (-1/8)⟩, ⟨tree33, 4, withSign negative (-1)⟩,
    ⟨tree33, 2, withSign negative (1)⟩, ⟨tree34, 4, 1/2⟩, ⟨tree34, 2, -1/6⟩,
    ⟨tree35, 4, withSign negative (-1)⟩, ⟨tree35, 2, withSign negative (1/3)⟩, ⟨tree36, 4, withSign negative (-1/2)⟩,
    ⟨tree37, 4, 1/24⟩, ⟨tree37, 0, -1/24⟩, ⟨tree38, 4, withSign negative (-1/24)⟩,
    ⟨tree38, 2, withSign negative (1/4)⟩, ⟨tree38, 0, withSign negative (-5/24)⟩, ⟨tree39, 4, withSign negative (-1/6)⟩,
    ⟨tree39, 0, withSign negative (1/6)⟩, ⟨tree40, 4, withSign negative (-1/12)⟩, ⟨tree40, 2, withSign negative (1/6)⟩,
    ⟨tree40, 0, withSign negative (-1/12)⟩, ⟨tree41, 4, 1/6⟩, ⟨tree41, 2, -1/3⟩,
    ⟨tree41, 0, 1/6⟩, ⟨tree42, 4, 1/12⟩, ⟨tree42, 0, -1/12⟩,
    ⟨tree43, 4, withSign negative (-1/3)⟩, ⟨tree43, 2, withSign negative (1/3)⟩, ⟨tree44, 4, 2/3⟩,
    ⟨tree44, 2, -2/3⟩, ⟨tree45, 4, withSign negative (-1/2)⟩, ⟨tree45, 2, withSign negative (2/3)⟩,
    ⟨tree46, 4, 1⟩, ⟨tree46, 2, -4/3⟩, ⟨tree45, 0, withSign negative (-1/6)⟩,
    ⟨tree46, 0, 1/3⟩, ⟨tree47, 4, 1/2⟩, ⟨tree47, 2, -1/2⟩,
    ⟨tree48, 4, 1/3⟩, ⟨tree49, 4, withSign negative (-1/3)⟩, ⟨tree49, 2, withSign negative (1)⟩,
    ⟨tree50, 4, withSign negative (-4/3)⟩, ⟨tree51, 4, withSign negative (-2/3)⟩, ⟨tree51, 2, withSign negative (2/3)⟩,
    ⟨tree52, 4, 4/3⟩, ⟨tree52, 2, -4/3⟩, ⟨tree53, 4, 2/3⟩,
    ⟨tree54, 4, withSign negative (-1)⟩, ⟨tree54, 2, withSign negative (1/3)⟩, ⟨tree55, 4, 2⟩,
    ⟨tree55, 2, -2/3⟩, ⟨tree56, 4, 1/12⟩, ⟨tree56, 0, -1/60⟩,
    ⟨tree57, 4, withSign negative (-1/4)⟩, ⟨tree57, 2, withSign negative (1/2)⟩, ⟨tree57, 0, withSign negative (-7/60)⟩,
    ⟨tree58, 4, withSign negative (-1/2)⟩, ⟨tree58, 0, withSign negative (1/10)⟩, ⟨tree59, 4, withSign negative (-1/12)⟩,
    ⟨tree59, 2, withSign negative (1/6)⟩, ⟨tree59, 0, withSign negative (-7/180)⟩, ⟨tree60, 4, 1/6⟩,
    ⟨tree60, 2, -1/3⟩, ⟨tree60, 0, 7/90⟩, ⟨tree61, 4, 1/2⟩,
    ⟨tree61, 2, -1⟩, ⟨tree61, 0, 7/30⟩, ⟨tree62, 4, withSign negative (-1/2)⟩,
    ⟨tree62, 2, withSign negative (1/3)⟩, ⟨tree62, 0, withSign negative (-1/90)⟩, ⟨tree63, 4, 1⟩,
    ⟨tree63, 2, -2/3⟩, ⟨tree63, 0, 1/45⟩, ⟨tree64, 4, 1/2⟩,
    ⟨tree64, 0, -1/10⟩, ⟨tree65, 4, withSign negative (-1/6)⟩, ⟨tree65, 0, withSign negative (1/30)⟩,
    ⟨tree66, 4, 1/6⟩, ⟨tree66, 2, -1⟩, ⟨tree66, 0, 3/10⟩,
    ⟨tree67, 4, 2/3⟩, ⟨tree67, 0, -2/15⟩, ⟨tree68, 4, 1/3⟩,
    ⟨tree68, 2, -2/3⟩, ⟨tree68, 0, 7/45⟩, ⟨tree69, 4, withSign negative (-2/3)⟩,
    ⟨tree69, 2, withSign negative (4/3)⟩, ⟨tree69, 0, withSign negative (-14/45)⟩, ⟨tree70, 4, withSign negative (-1/3)⟩,
    ⟨tree70, 0, withSign negative (1/15)⟩, ⟨tree71, 4, 1/2⟩, ⟨tree71, 2, -1/3⟩,
    ⟨tree71, 0, 1/90⟩, ⟨tree72, 4, withSign negative (-1)⟩, ⟨tree72, 2, withSign negative (2/3)⟩,
    ⟨tree72, 0, withSign negative (-1/45)⟩, ⟨tree73, 4, withSign negative (-1/3)⟩, ⟨tree74, 4, 1/3⟩,
    ⟨tree74, 2, -1⟩, ⟨tree75, 4, 4/3⟩, ⟨tree76, 4, 2/3⟩,
    ⟨tree76, 2, -2/3⟩, ⟨tree77, 4, withSign negative (-4/3)⟩, ⟨tree77, 2, withSign negative (4/3)⟩,
    ⟨tree78, 4, withSign negative (-2/3)⟩, ⟨tree79, 4, withSign negative (-1/4)⟩, ⟨tree79, 2, withSign negative (1/6)⟩,
    ⟨tree80, 4, 1⟩, ⟨tree80, 2, -2/3⟩, ⟨tree79, 0, withSign negative (-1/36)⟩,
    ⟨tree80, 0, 1/9⟩, ⟨tree81, 4, withSign negative (-1)⟩, ⟨tree81, 2, withSign negative (2/3)⟩,
    ⟨tree81, 0, withSign negative (-1/9)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path6 (negative : Bool) : TimePolynomial := dirichlet (force6 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def paths (negative : Bool) : List TimePolynomial :=
  [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force2_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2 = force2 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate2 (negative : Bool) : dirichlet (force2 negative) = path2 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step2 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩]] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2)] =
      [[], [⟨direction, 1, 1⟩], path2 negative] := by
  rw [force2_prefix, integrate2]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force3_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3 = force3 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate3 (negative : Bool) : dirichlet (force3 negative) = path3 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step3 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] := by
  rw [force3_prefix, integrate3]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force4_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4 = force4 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate4 (negative : Bool) : dirichlet (force4 negative) = path4 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step4 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] := by
  rw [force4_prefix, integrate4]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force5_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5 = force5 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate5 (negative : Bool) : dirichlet (force5 negative) = path5 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step5 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] := by
  rw [force5_prefix, integrate5]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force6_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6 = force6 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate6 (negative : Bool) : dirichlet (force6 negative) = path6 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step6 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative] := by
  rw [force6_prefix, integrate6]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem paths_checked (negative : Bool) : signedPaths (withSign negative 1) = paths negative := by
  unfold signedPaths paths
  rw [List.foldl_cons, step2, List.foldl_cons, step3, List.foldl_cons, step4, List.foldl_cons, step5, List.foldl_cons, step6]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem lookup_after_prefix {α : Type} (beforeList suffix : List α) (value fallback : α) :
    ((beforeList ++ value :: suffix)[beforeList.length]?).getD fallback = value := by
  induction beforeList with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.cons_append, List.length_cons, List.getElem?_cons_succ] using ih

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def boundaryTest (negative : Bool) (n : ℕ) : Bool :=
  let p := (paths negative)[n]?.getD []
  same (differentiate (differentiate p)) (forcing (withSign negative 1) (paths negative) n) &&
    same (atTime p (-1)) [] && same (atTime p 1) []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force2_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 2 = force2 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary2 (negative : Bool) : boundaryTest negative 2 = true := by
  have hindex : ((paths negative)[2]?).getD [] = path2 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩]]
      [path3 negative, path4 negative, path5 negative, path6 negative] (path2 negative) []
  simp only [boundaryTest, hindex]
  rw [force2_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force3_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 3 = force3 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary3 (negative : Bool) : boundaryTest negative 3 = true := by
  have hindex : ((paths negative)[3]?).getD [] = path3 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative]
      [path4 negative, path5 negative, path6 negative] (path3 negative) []
  simp only [boundaryTest, hindex]
  rw [force3_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force4_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 4 = force4 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary4 (negative : Bool) : boundaryTest negative 4 = true := by
  have hindex : ((paths negative)[4]?).getD [] = path4 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative]
      [path5 negative, path6 negative] (path4 negative) []
  simp only [boundaryTest, hindex]
  rw [force4_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force5_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 5 = force5 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary5 (negative : Bool) : boundaryTest negative 5 = true := by
  have hindex : ((paths negative)[5]?).getD [] = path5 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative]
      [path6 negative] (path5 negative) []
  simp only [boundaryTest, hindex]
  rw [force5_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force6_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 6 = force6 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary6 (negative : Bool) : boundaryTest negative 6 = true := by
  have hindex : ((paths negative)[6]?).getD [] = path6 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative, path5 negative]
      [] (path6 negative) []
  simp only [boundaryTest, hindex]
  rw [force6_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundaries (negative : Bool) : boundaryEquations (withSign negative 1) = true := by
  unfold boundaryEquations
  rw [paths_checked]
  change [2, 3, 4, 5, 6].all (boundaryTest negative) = true
  simp only [List.all_cons, List.all_nil, boundary2, boundary3, boundary4, boundary5, boundary6, Bool.and_self]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem positiveBoundary : boundaryEquations 1 = true := boundaries false
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem negativeBoundary : boundaryEquations (-1) = true := boundaries true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixthCoefficient : same (midpointCoefficient 6) (affineSixth ++ higherSixth) = true := by
  have hp : signedPaths 1 = paths false := paths_checked false
  have hm : signedPaths (-1) = paths true := paths_checked true
  rw [midpointCoefficient, hp, hm]
  decide +kernel

end EuclideanMidpointRigidity.Jet.DirichletTables
end

section

namespace EuclideanMidpointRigidity.Jet

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem positive_boundary_equations : boundaryEquations 1 = true :=
  DirichletTables.positiveBoundary

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem negative_boundary_equations : boundaryEquations (-1) = true :=
  DirichletTables.negativeBoundary

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixth_recursion : same (midpointCoefficient 6) (affineSixth ++ higherSixth) = true :=
  DirichletTables.sixthCoefficient

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixth_value {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Tree → V) :
    value (midpointCoefficient 6) f 0 = value affineSixth f 0 + value higherSixth f 0 := by
  rw [same_sound sixth_recursion]
  simp [value]

end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def pathTerm (σ : ℚ) (n : ℕ) : TimePolynomial := (signedPaths σ)[n]?.getD []

theorem dirichlet_equations {σ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    {n : ℕ} (hn : n ∈ [2,3,4,5,6]) (f : Tree → V) :
    let p := pathTerm σ n
    value p f (-1) = 0 ∧ value p f 1 = 0 ∧
    ∀ t : ℝ, HasDerivAt (value p f) (value (differentiate p) f t) t ∧
      HasDerivAt (value (differentiate p) f) (value (forcing σ (signedPaths σ) n) f t) t := by
  have hb : boundaryEquations σ = true := hσ.elim
    (fun h ↦ h ▸ positive_boundary_equations) (fun h ↦ h ▸ negative_boundary_equations)
  unfold boundaryEquations at hb
  have hall := List.all_eq_true.mp hb n hn
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨hode,hl⟩,hr⟩ := hall
  have hl' := same_sound hl f 0
  have hr' := same_sound hr f 0
  simp only [value_atTime, Rat.cast_neg, Rat.cast_one] at hl' hr'
  refine ⟨hl',hr',fun t ↦ ⟨hasDerivAt_value _ _ _,?_⟩⟩
  rw [← same_sound hode f t]
  exact hasDerivAt_value _ _ _

theorem summed_sixth_midpoint (f : Tree → V) :
    value (pathTerm 1 6) f 0 + value (pathTerm (-1) 6) f 0 =
      value affineSixth f 0 + value higherSixth f 0 := by
  have h := sixth_value f
  simpa only [midpointCoefficient, pathTerm, value_collect, value_append, value_atTime,
    Rat.cast_zero] using h

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def positionCoefficient (paths : List TimePolynomial) (f : Tree → (Space d)) (t : ℝ) (j : ℕ) : (Space d) :=
  value (paths[j]?.getD []) f t

def velocityCoefficient (paths : List TimePolynomial) (f : Tree → (Space d)) (t : ℝ) (j : ℕ) : (Space d) :=
  value (differentiate (paths[j]?.getD [])) f t

def displacement (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (positionCoefficient (signedPaths σ) f t)

def velocity (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (velocityCoefficient (signedPaths σ) f t)

def acceleration (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (fun j ↦ value (forcing σ (signedPaths σ) j) f t)

theorem pathTerm_one (σ : ℚ) : pathTerm σ 1 = [⟨.direction,1,1⟩] := rfl

theorem position_one (σ : ℚ) (f : Tree → (Space d)) (t : ℝ) :
    positionCoefficient (signedPaths σ) f t 1 = t • f .direction := by
  change value (pathTerm σ 1) f t = _
  rw [pathTerm_one]
  simp [value,Term.value]

theorem velocity_one (σ : ℚ) (f : Tree → (Space d)) (t : ℝ) :
    velocityCoefficient (signedPaths σ) f t 1 = f .direction := by
  change value (differentiate (pathTerm σ 1)) f t = _
  rw [pathTerm_one]
  simp [differentiate,value,Term.value]

private theorem hasDerivAt_weightedSum (ns : List ℕ) (ε t : ℝ) (X Y : ℕ → ℝ → (Space d))
    (h : ∀ i ∈ ns, HasDerivAt (X i) (Y i t) t) :
    HasDerivAt (fun s ↦ (ns.map fun i ↦ ε^i • X i s).sum)
      ((ns.map fun i ↦ ε^i • Y i t).sum) t := by
  induction ns with
  | nil => exact hasDerivAt_const _ _
  | cons i ns ih =>
    exact ((h i (by simp)).const_smul (ε^i)).fun_add (ih (fun j hj ↦ h j (by simp [hj])))

theorem hasDerivAt_displacement (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) :
    HasDerivAt (displacement σ f ε) (velocity σ f ε t) t := by
  exact hasDerivAt_weightedSum (positiveOrders 6) ε t
    (fun i s ↦ positionCoefficient (signedPaths σ) f s i)
    (fun i s ↦ velocityCoefficient (signedPaths σ) f s i) (fun _ _ ↦ hasDerivAt_value _ f t)

theorem hasDerivAt_velocity {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (f : Tree → (Space d)) (ε t : ℝ) :
    HasDerivAt (velocity σ f ε) (acceleration σ f ε t) t := by
  refine hasDerivAt_weightedSum (positiveOrders 6) ε t
    (fun i s ↦ velocityCoefficient (signedPaths σ) f s i)
    (fun i s ↦ value (forcing σ (signedPaths σ) i) f s) ?_
  intro i hi
  change i ∈ ([1,2,3,4,5,6] : List ℕ) at hi
  rcases List.mem_cons.mp hi with rfl | hmem
  · change HasDerivAt (fun s ↦ velocityCoefficient (signedPaths σ) f s 1) (0:(Space d)) t
    simp only [velocity_one]
    exact hasDerivAt_const t (f .direction)
  · exact ((dirichlet_equations hσ hmem f).2.2 t).2

theorem displacement_endpoints {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (f : Tree → (Space d)) (ε : ℝ) :
    displacement σ f ε (-1) = -(ε • f .direction) ∧ displacement σ f ε 1 = ε • f .direction := by
  have hend (t : ℝ) (ht : ∀ i ∈ ([2,3,4,5,6] : List ℕ), positionCoefficient (signedPaths σ) f t i=0) :
      displacement σ f ε t = ε • (t • f .direction) := by
    simp only [displacement, amplitudeSum, show positiveOrders 6=[1,2,3,4,5,6] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, position_one, ht 2 (by decide),
      ht 3 (by decide), ht 4 (by decide), ht 5 (by decide), ht 6 (by decide), smul_zero,
      add_zero,pow_one]
  exact ⟨by simpa using hend (-1) (fun _ hi ↦ (dirichlet_equations hσ hi f).1),
    by simpa using hend 1 (fun _ hi ↦ (dirichlet_equations hσ hi f).2.1)⟩

theorem trajectory_size (σ : ℚ) (f : Tree → (Space d)) :
    ∃ B : ℝ, 1≤ B ∧ ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖displacement σ f ε t‖ ≤ B*|ε| ∧ ‖velocity σ f ε t‖ ≤ B*|ε| := by
  have hp (i : ℕ) (hi : i ∈ positiveOrders 6) : 1 ≤ i := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    omega
  have bound (P : ℕ → TimePolynomial) := compact_power_sum_bound (positiveOrders 6) id
    (fun i ↦ value (P i) f) (isCompact_Icc (a := (-1:ℝ)) (b := 1)) 1 hp
    (fun i _ ↦ (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_value (P i) f t).continuousAt).continuousOn)
  obtain ⟨B₁,h₁,hX⟩ := bound (pathTerm σ)
  obtain ⟨B₂,h₂,hV⟩ := bound (fun i ↦ differentiate (pathTerm σ i))
  refine ⟨max 1 (max B₁ B₂), le_max_left _ _,?_⟩
  intro ε t hε ht
  have hx := hX ε t hε ht
  have hv := hV ε t hε ht
  simp only [pow_one,id_eq,pathTerm] at hx hv
  dsimp only [displacement,velocity,amplitudeSum,positionCoefficient,velocityCoefficient]
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right
    ((le_max_left B₁ B₂).trans (le_max_right 1 _)) (abs_nonneg ε)),
    hv.trans (mul_le_mul_of_nonneg_right
    ((le_max_right B₁ B₂).trans (le_max_right 1 _)) (abs_nonneg ε))⟩

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def forceTerm (σ : ℚ) (paths : List TimePolynomial) (s : ℕ) (ds : List ℕ) : TimePolynomial :=
  let ps := (ds.take s).map fun j ↦ paths[j]?.getD []
  match ds.drop s with
  | [i,j] => scale (-σ/(s.factorial:ℚ))
      (applyProduct ps (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
  | _ => []

theorem forceTerm_value (σ : ℚ) (paths : List TimePolynomial) (s : ℕ) (ds : List ℕ)
    (hs : s≤4) (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    let f := Tree.realize D z
    value (forceTerm σ paths s ds) f t =
      forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t) (s,ds) := by
  have hlen : ((ds.take s).map fun j ↦ paths[j]?.getD []).length ≤ 4 :=
    (List.length_map ..).le.trans ((List.length_take_le ..).trans hs)
  simp only [forceTerm,forceValue,tupleValue]
  generalize ds.drop s = tail
  rcases tail with _ | ⟨i,tail⟩
  · simp [value]
  rcases tail with _ | ⟨j,tail⟩
  · simp [value]
  rcases tail with _ | ⟨k,tail⟩
  · rw [value_scale, value_applyProduct _ _ _ hlen D z t]
    simp [List.map_map, Function.comp_def, velocityCoefficient]
    rfl
  · simp [value]

theorem value_flatMap {V α : Type*} [AddCommGroup V] [Module ℝ V]
    (items : List α) (g : α → TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (items.flatMap g) f t = (items.map (fun a ↦ value (g a) f t)).sum := by
  simp [value,List.map_flatMap,sum_flatMap_eq]

theorem forcing_value (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) (hn : n≤6)
    (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    let f := Tree.realize D z
    value (forcing σ paths n) f t = degreeCoefficient (forceIndices 6 4) forceDegree
      (forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t)) n := by
  let f := Tree.realize D z
  change value (collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap (forceTerm σ paths s))) f t = _
  rw [value_collect, value_flatMap, degreeCoefficient_force _ n hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [value_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ds _
  exact forceTerm_value σ paths s ds (by have := List.mem_range.mp hs; omega) D z t

theorem continuous_forceValue (σ : ℚ) (paths : List TimePolynomial) (D : Derivatives d)
    (z : (Space d)) {a : ℕ × List ℕ} (ha : a ∈ forceIndices 6 4) :
    let f := Tree.realize D z
    Continuous (fun t ↦ forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t) a) := by
  rcases a with ⟨s,ds⟩
  rw [forceIndices_eq] at ha
  obtain ⟨s',hs',hds⟩ := List.mem_flatMap.mp ha
  obtain ⟨ds',_,he⟩ := List.mem_map.mp hds
  have hs : s≤4 := by
    have heq := congrArg Prod.fst he
    change s'=s at heq
    have := List.mem_range.mp hs'
    omega
  apply continuous_iff_continuousAt.mpr
  intro t
  simpa only [← forceTerm_value σ paths s ds hs D z] using
    (hasDerivAt_value (forceTerm σ paths s ds) (Tree.realize D z) t).continuousAt

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

theorem amplitudeSum_eq_range {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (ε : ℝ) (X : ℕ → V) (h0 : X 0 = 0) :
    amplitudeSum m ε X = ∑ k ∈ Finset.range (m+1), ε^k • X k := by
  rw [Finset.sum_range_succ']
  simp only [amplitudeSum, positiveOrders, List.map_map, Function.comp_def, sum_map_range,
    h0,smul_zero,add_zero]

theorem amplitudeSum_add {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (t : ℝ) (X Y : ℕ → V) :
    amplitudeSum m t (fun i ↦ X i+Y i) = amplitudeSum m t X+amplitudeSum m t Y := by
  simp only [amplitudeSum,positiveOrders,List.map_map,Function.comp_def,sum_map_range,
    smul_add,Finset.sum_add_distrib]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem horner_range (X : ℕ → V) (n : ℕ) (t : ℝ) :
    horner ((List.range n).map X) t = ∑ i ∈ Finset.range n, t^i • X i := by
  induction n generalizing X with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,horner,ih,
      Finset.sum_range_succ' (fun i ↦ t^i • X i) n,Finset.smul_sum]
    simp only [Function.comp_def, pow_zero, one_smul, pow_succ', smul_smul]
    rw [add_comm]

theorem last_coefficient_zero (m : ℕ) (X : ℕ → V) (h0 : X 0=0) {δ M : ℝ} (hδ : 0<δ)
    (hb : ∀ t : ℝ, 0< t → t<δ → ‖amplitudeSum m t X‖ ≤ M*t^(m+1)) : X m=0 := by
  let cs := (List.range (m+1)).map X
  refine horner_coefficients_zero cs (M := M) hδ ?_ (X m)
    (List.mem_map.mpr ⟨m,List.mem_range.mpr (Nat.lt_succ_self m),rfl⟩)
  intro t ht htd
  simpa only [cs,List.length_map,List.length_range,horner_range,← amplitudeSum_eq_range _ t X h0]
    using hb t ht htd

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem residual_of_force_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : ℝ) {a k full low : V} {R : ℝ} (hf : (-q) • k = full) (hl : low = a)
    (hb : ‖full - low‖ ≤ R) : ‖a + q • k‖ ≤ R := by
  rw [← hf, hl, norm_sub_rev, neg_smul, sub_neg_eq_add] at hb
  exact hb

private theorem residual_of_force_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : ℝ) {b realForce modelForce : V} {R S : ℝ} (hq : |q| = 1)
    (hm : ‖b + q • modelForce‖ ≤ R) (he : ‖realForce - modelForce‖ ≤ S) :
    ‖b + q • realForce‖ ≤ R + S := by
  have hs : ‖q • (realForce - modelForce)‖ ≤ S := by
    rw [norm_smul, Real.norm_eq_abs, hq, one_mul]
    exact he
  calc
    ‖b + q • realForce‖ = ‖(b + q • modelForce) + q • (realForce - modelForce)‖ := by
      apply congrArg (fun x : V ↦ ‖x‖)
      rw [smul_sub]
      abel
    _ ≤ R + S := (norm_add_le _ _).trans (add_le_add hm hs)

private theorem uniform_sixth_force_residual {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (terms : List ι) (degree : ι → ℕ)
    (F : ι → ℝ → V) {S : Set ℝ} (compact : IsCompact S)
    (continuous : ∀ a ∈ terms, ContinuousOn (F a) S) (q : ℝ)
    (acc force : ℝ → ℝ → V)
    (full : ∀ ε t : ℝ, (-q) • force ε t = (terms.map fun a ↦ ε^(degree a) • F a t).sum)
    (low : ∀ ε t : ℝ, (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient terms degree
      (fun a ↦ F a t) k) = acc ε t) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ S →
      ‖acc ε t + q • force ε t‖ ≤ T*|ε|^7 := by
  obtain ⟨T,hT,hb⟩ := uniform_remainder_after_collection terms degree F compact 6 continuous
  refine ⟨T,hT,?_⟩
  intro ε t he ht
  have bound := hb ε t he ht
  change ‖(terms.map fun a ↦ ε^(degree a) • F a t).sum -
    (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient terms degree (fun a ↦ F a t) k)‖ ≤
      T*|ε|^7 at bound
  exact residual_of_force_sum q (full ε t) (low ε t) bound

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem model_residual_on_paths (σ : ℚ) (D : Derivatives d) (z : Space d)
    (paths : List TimePolynomial) :
    let f := Tree.realize D z
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t) +
        (σ:ℝ) • K (taylorModel D 4 (amplitudeSum 6 ε (positionCoefficient paths f t)))
          (amplitudeSum 6 ε (velocityCoefficient paths f t))
          (amplitudeSum 6 ε (velocityCoefficient paths f t))‖ ≤ T*|ε|^7 := by
  let f := Tree.realize D z
  let X := fun t : ℝ ↦ positionCoefficient paths f t
  let V := fun t : ℝ ↦ velocityCoefficient paths f t
  have low (ε t : ℝ) :
      (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient (forceIndices 6 4) forceDegree
        (forceValue σ D (X t) (V t)) k) =
          amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t) := by
    refine Eq.trans ?_ (amplitudeSum_eq_range 6 ε (fun k ↦ value (forcing σ paths k) f t) ?_).symm
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ 6 := by have := Finset.mem_range.mp hk; omega
      exact congrArg (fun u : Space d ↦ ε^k • u) (forcing_value σ paths k hk' D z t).symm
    · rfl
  exact uniform_sixth_force_residual (forceIndices 6 4) forceDegree
    (fun a t ↦ forceValue σ D (X t) (V t) a) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (fun _ ha ↦ (continuous_forceValue σ paths D z ha).continuousOn) (σ:ℝ)
    (fun ε t ↦ amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t))
    (fun ε t ↦ K (taylorModel D 4 (amplitudeSum 6 ε (X t)))
      (amplitudeSum 6 ε (V t)) (amplitudeSum 6 ε (V t)))
    (fun ε t ↦ full_force_expansion σ D (X t) (V t) 6 4 ε) low

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem model_residual (σ : ℚ) (D : Derivatives d) (z : (Space d)) :
    let f := Tree.realize D z
    ∃ T : ℝ, 0≤ T ∧ ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (taylorModel D 4 (displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*|ε|^7 := by
  unfold acceleration displacement velocity
  exact model_residual_on_paths σ D z (signedPaths σ)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem force_error (c a : (Cubic d)) (x v : (Space d)) (η B ε : ℝ)
    (hη : 0≤η) (hB : 0≤ B) (hε : 0≤ε) (hc : ‖c-a‖ ≤ η*‖x‖^5)
    (hx : ‖x‖≤ B*ε) (hv : ‖v‖≤ B*ε) :
    ‖K c v v-K a v v‖ ≤ 8*η*B^7*ε^7 := by
  rw [← K_sub_coeff]
  calc
    _ ≤ 8*‖c-a‖*‖v‖*‖v‖ := norm_K_le _ _ _
    _ ≤ 8*(η*(B*ε)^5)*(B*ε)*(B*ε) := by
      gcongr
      exact hc.trans (by gcongr)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_for_paths (C : (Space d) → (Cubic d)) (p : (Space d)) (model : (Space d) → (Cubic d)) (q : ℝ)
    (X V A : ℝ → ℝ → (Space d)) (ρ η B T : ℝ) (hρ : 0<ρ) (hη : 0≤η) (hB : 1≤B) (hT : 0≤T)
    (hq : |q|=1)
    (hTaylor : ∀ x : (Space d), ‖x‖<ρ → ‖C (p+x)-model x‖ ≤ η*‖x‖^5)
    (hsize : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖≤B*|ε| ∧ ‖V ε t‖≤B*|ε|)
    (hmodel : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (model (X ε t)) (V ε t) (V ε t)‖ ≤ T*|ε|^7) :
    ∃ δ S : ℝ, 0<δ ∧ 0≤S ∧ ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ S*ε^7 := by
  have hBpos : 0<B := by linarith only [hB]
  refine ⟨min 1 (ρ/B),T+8*η*B^7,by positivity,by positivity,?_⟩
  intro ε t hε hδ ht
  have hε1 : |ε|≤1 := by rw [abs_of_nonneg hε]; exact (lt_min_iff.mp hδ).1.le
  obtain ⟨hx,hv⟩ := hsize ε t hε1 ht
  rw [abs_of_nonneg hε] at hx hv
  have hxρ : ‖X ε t‖<ρ := hx.trans_lt (by
    simpa only [mul_comm] using (lt_div_iff₀ hBpos).mp (lt_min_iff.mp hδ).2)
  have hdiff := force_error (C (p+X ε t)) (model (X ε t)) (X ε t) (V ε t) η B ε
    hη hBpos.le hε (hTaylor _ hxρ) hx hv
  have hlow := hmodel ε t hε1 ht
  rw [abs_of_nonneg hε] at hlow
  calc
    ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ T*ε^7 + (8*η*B^7)*ε^7 :=
      residual_of_force_error q hq hlow hdiff
    _ = (T+8*η*B^7)*ε^7 := (add_mul _ _ _).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_of_estimates (C : Space d → Cubic d) (p : Space d)
    (model spatial : Space d → Cubic d) (q : ℝ) (X V A : ℝ → ℝ → Space d)
    (agree : ∀ x, model x = spatial x) (hq : |q| = 1)
    (spatialBound : ∃ ρ η : ℝ, 0 < ρ ∧ 0 ≤ η ∧ ∀ x : Space d, ‖x‖ < ρ →
      ‖C (p+x) - spatial x‖ ≤ η*‖x‖^5)
    (sizeBound : ∃ B : ℝ, 1 ≤ B ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖ ≤ B*|ε| ∧ ‖V ε t‖ ≤ B*|ε|)
    (modelBound : ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t + q • K (model (X ε t)) (V ε t) (V ε t)‖ ≤ T*|ε|^7) :
    ∃ δ S : ℝ, 0 < δ ∧ 0 ≤ S ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t + q • K (C (p + X ε t)) (V ε t) (V ε t)‖ ≤ S*ε^7 := by
  obtain ⟨ρ,η,hρ,hη,ht⟩ := spatialBound
  obtain ⟨B,hB,hs⟩ := sizeBound
  obtain ⟨T,hT,hm⟩ := modelBound
  exact actual_residual_for_paths C p model q X V A ρ η B T hρ hη hB hT hq
    (fun x hx ↦ by rw [agree x]; exact ht x hx) hs hm

private theorem cast_sign_abs_one {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) : |(σ : ℝ)| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_with_evaluator {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {p : Space d} (hp : p ∈ Ω)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) (f : Tree → Space d)
    (modelBound : ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K
          (taylorModel (fieldDerivatives C p) 4 (displacement σ f ε t))
          (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*|ε|^7) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p + displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7 :=
  actual_residual_of_estimates C p (taylorModel (fieldDerivatives C p) 4) (spatialTaylor C 4 p)
    (σ : ℝ) (displacement σ f) (velocity σ f) (acceleration σ f)
    (taylorModel_field C p 4) (cast_sign_abs_one hσ)
    (exists_spatialTaylor_bound hΩ hC hp 4) (trajectory_size σ f) modelBound

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem actual_residual {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    {p : (Space d)} (hp : p ∈ Ω) {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    ∃ δ T : ℝ, 0<δ ∧ 0≤ T ∧ ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p+displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7 :=
  @actual_residual_with_evaluator d Ω C hΩ hC p hp σ hσ (Tree.realize (fieldDerivatives C p) z)
    (@model_residual d σ (fieldDerivatives C p) z)

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem scale_comparison_force (q : ℝ) (a v : (Space d)) (c : (Cubic d)) :
    (4 : ℝ) • a + K (q • c) ((2 : ℝ) • v) ((2 : ℝ) • v) =
    (4 : ℝ) • (a + q • K c v v) := by
  simp only [K_smul_coeff, K_smul_left, K_smul_right, smul_add, smul_smul]
  ring_nf

private theorem rescale_seventh_bound (L M r T ε : ℝ)
    (hsmall : 8*L*r^2+16*M*r < 1/2) (hR : 0 ≤ 4*T*ε^7) :
    (4*T)*ε^7/(1-8*L*r^2-16*M*r) ≤ (8*T)*ε^7 := by
  have hgap : 0 ≤ (1-8*L*r^2-16*M*r)-(1/2) := by linarith only [hsmall]
  apply (div_le_iff₀ (by linarith only [hsmall] : 0 < 1-8*L*r^2-16*M*r)).mpr
  nlinarith only [mul_nonneg hR hgap]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem sixth_comparison_for_paths (C : (Space d) → (Cubic d)) (p z : (Space d)) (q : ℝ) (hq : |q|=1)
    (X V A : ℝ → ℝ → (Space d)) (r M L : ℝ) (hr : 0<r) (hM : 0≤M) (hL : 0≤L)
    (hbound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2) (δ T B : ℝ) (hδ : 0<δ) (hT : 0≤T) (hB : 1≤B)
    (herr : ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ T*ε^7)
    (hsize : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖≤B*|ε| ∧ ‖V ε t‖≤B*|ε|)
    (dX : ∀ ε t : ℝ, HasDerivAt (X ε) (V ε t) t)
    (dV : ∀ ε t : ℝ, HasDerivAt (V ε) (A ε t) t)
    (endpoints : ∀ ε : ℝ, X ε (-1) = -(ε • z) ∧ X ε 1 = ε • z) :
    ∃ δ' S : ℝ, 0<δ' ∧ 0≤S ∧ ∀ ε : ℝ, 0≤ε → ε<δ' → ∀ γ v : ℝ → (Space d),
      IsShortGeodesic C q p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+X ε 0)‖ ≤ S*ε^7 := by
  have hBpos : 0< B := by linarith only [hB]
  refine ⟨min δ (min 1 (r/(2*B))),8*T,by positivity,by positivity,?_⟩
  intro ε hε hεsmall γ v hγ
  obtain ⟨hεδ,hmin⟩ := lt_min_iff.mp hεsmall
  obtain ⟨hε1,hεB⟩ := lt_min_iff.mp hmin
  have hεabs : |ε|≤1 := by simpa only [abs_of_nonneg hε] using hε1.le
  have hBr : 2*(B*ε)< r := by linarith only [(lt_div_iff₀ (by positivity : 0<2*B)).mp hεB]
  let τ := fun t : ℝ ↦ 2*t-1
  let y := fun t ↦ p+X ε (τ t)
  let w := fun t ↦ (2:ℝ) • V ε (τ t)
  let b := fun t ↦ (4:ℝ) • A ε (τ t)
  let Cs := fun x ↦ q • C x
  have hτ (t : ℝ) : HasDerivAt τ 2 t := by
    simpa [τ] using (((hasDerivAt_id t).const_mul (2:ℝ)).sub_const (1:ℝ))
  have hτmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : τ t ∈ Icc (-1:ℝ) 1 :=
    ⟨by dsimp [τ]; linarith [ht.1], by dsimp [τ]; linarith [ht.2]⟩
  have hy (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt y (w t) t := by
    simpa only [y,w,Function.comp_def] using
      (((dX ε (τ t)).scomp t (hτ t)).const_add p)
  have hw (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt w (b t) t := by
    simpa only [w,b,Function.comp_def,smul_smul,show (2:ℝ)*2=4 by norm_num] using
      (((dV ε (τ t)).scomp t (hτ t)).fun_const_smul (2:ℝ))
  have hS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖X ε (τ t)‖≤ B*ε ∧ ‖V ε (τ t)‖≤ B*ε := by
    simpa only [abs_of_nonneg hε] using hsize ε (τ t) hεabs (hτmem t ht)
  have hyS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y t ∈ ball p r := by
    rw [mem_ball,dist_eq_norm]
    simpa only [y,add_sub_cancel_left] using (hS t ht).1.trans_lt
      (show B*ε< r by nlinarith [mul_nonneg hBpos.le hε])
  have hwS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖w t‖≤ r := by
    simp only [w,norm_smul,Real.norm_ofNat]
    linarith [(hS t ht).2]
  have hcM (x : (Space d)) (hx : x ∈ ball p r) : ‖Cs x‖≤ M := by
    simpa only [Cs,norm_smul,Real.norm_eq_abs,hq,one_mul] using hbound x hx
  have hcL (x : (Space d)) (hx : x ∈ ball p r) (y : (Space d)) (hy : y ∈ ball p r) :
      ‖Cs x-Cs y‖ ≤ L*‖x-y‖ := by
    simpa only [Cs,← smul_sub,norm_smul,Real.norm_eq_abs,hq,one_mul] using hLip x hx y hy
  have hend := endpoints ε
  have hy0 : γ 0 = y 0 := by
    change γ 0 = p + X ε (τ 0)
    rw [show τ 0 = -1 by norm_num [τ], hend.1]
    change γ 0 = p + -(ε • z)
    simpa only [sub_eq_add_neg] using hγ.2.1
  have hy1 : γ 1 = y 1 := by
    rw [show y 1=p+X ε (τ 1) from rfl,show τ 1=1 by norm_num [τ],hend.2]
    exact hγ.2.2.1
  have hres (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖b t+K (Cs (y t)) (w t) (w t)‖ ≤ (4*T)*ε^7 := by
    have he : b t+K (Cs (y t)) (w t) (w t) =
        (4:ℝ) • (A ε (τ t)+q •
          K (C (y t)) (V ε (τ t)) (V ε (τ t))) := by
      exact scale_comparison_force q (A ε (τ t)) (V ε (τ t)) (C (y t))
    rw [he,norm_smul,Real.norm_ofNat]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤4)
    dsimp only [y]
    exact herr ε (τ t) hε hεδ (hτmem t ht)
  have hc := geodesic_polynomial_comparison Cs (ball p r) M L r ((4*T)*ε^7)
    hM hL hr.le hcM hcL (by linarith only [hsmall]) γ v y w b hγ.1.1
    (by simpa only [Cs,K_smul_coeff,neg_smul] using hγ.1.2) hy hw hy0 hy1
    (fun t ht ↦ (hγ.2.2.2 t ht).1) hyS (fun t ht ↦ (hγ.2.2.2 t ht).2.le) hwS hres
    (1/2) (by norm_num)
  have hmid : τ (1/2)=0 := by norm_num [τ]
  have hR : 0≤4*T*ε^7 := by positivity
  have hmidBound := hc.1
  rw [show y (1/2)=p+X ε 0 by simp only [y,hmid]] at hmidBound
  exact hmidBound.trans (rescale_seventh_bound L M r T ε hsmall hR)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem sixth_comparison_with_tree (C : Space d → Cubic d) (p z : Space d)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (f : Tree → Space d) (direction : f .direction = z)
    (r M L : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (bound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (lip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (small : 8*L*r^2 + 16*M*r < 1/2)
    (residual : ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p+displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ → ∀ γ v : ℝ → Space d,
      IsShortGeodesic C (σ:ℝ) p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+displacement σ f ε 0)‖ ≤ T*ε^7 := by
  obtain ⟨δ,T,hδ,hT,error⟩ := residual
  obtain ⟨B,hB,size⟩ := trajectory_size σ f
  have sign : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have endpoints (ε : ℝ) : displacement σ f ε (-1) = -(ε • z) ∧ displacement σ f ε 1 = ε • z := by
    simpa only [direction] using displacement_endpoints hσ f ε
  exact sixth_comparison_for_paths C p z (σ:ℝ) sign
    (displacement σ f) (velocity σ f) (acceleration σ f) r M L hr hM hL bound lip small
    δ T B hδ hT hB error size (hasDerivAt_displacement σ f) (hasDerivAt_velocity hσ f) endpoints

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem sixth_geodesic_comparison {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) {p : (Space d)} (hp : p ∈ Ω) (z : (Space d)) {σ : ℚ} (hσ : σ=1 ∨ σ= -1)
    (r M L : ℝ) (hr : 0< r) (hM : 0≤ M) (hL : 0≤ L)
    (hbound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2) :
    let f := Tree.realize (fieldDerivatives C p) z
    ∃ δ T : ℝ, 0<δ ∧ 0≤ T ∧ ∀ ε : ℝ, 0≤ε → ε<δ → ∀ γ v : ℝ → (Space d),
      IsShortGeodesic C (σ:ℝ) p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+displacement σ f ε 0)‖ ≤ T*ε^7 :=
  sixth_comparison_with_tree C p z σ hσ (Tree.realize (fieldDerivatives C p) z) rfl
    r M L hr hM hL hbound hLip hsmall
    (actual_residual (Ω := Ω) (C := C) hΩ hC (p := p) hp (σ := σ) hσ z)

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

theorem sixth_obstruction_of_short_complementary_pairs {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {p : (Space d)} (hp : p ∈ Ω)
    (hpairs : ArbitrarilyShortComplementaryPairs C p) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0 := by
  let f := Tree.realize (fieldDerivatives C p) z
  let X := fun i ↦ positionCoefficient (signedPaths 1) f 0 i +
    positionCoefficient (signedPaths (-1)) f 0 i
  change value affineSixth f 0 + value higherSixth f 0 = 0
  rw [← summed_sixth_midpoint]
  change X 6=0
  have h0 : X 0=0 := by change (0:(Space d))+0=0; exact add_zero _
  obtain ⟨r,hr,M,hM,L,hL,_,hbound,hLip,hsmall⟩ :=
    local_coefficient_bounds hΩ hp (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp))
  obtain ⟨δ₁,T₁,hδ₁,hT₁,hPlus⟩ := sixth_geodesic_comparison hΩ hC hp z
    (σ := 1) (Or.inl rfl) r M L hr hM hL hbound hLip hsmall
  obtain ⟨δ₂,T₂,hδ₂,hT₂,hMinus⟩ := sixth_geodesic_comparison hΩ hC hp z
    (σ := -1) (Or.inr rfl) r M L hr hM hL hbound hLip hsmall
  obtain ⟨ρ,hρ,hpairs'⟩ := hpairs r hr
  let δ := min δ₁ (min δ₂ (ρ/(‖z‖+1)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  apply last_coefficient_zero 6 X h0 (M := T₁+T₂) hδ
  intro ε hε hεδ
  obtain ⟨hε₁,hεrest⟩ := lt_min_iff.mp hεδ
  obtain ⟨hε₂,hεend⟩ := lt_min_iff.mp hεrest
  have hz : ε*‖z‖<ρ := by
    nlinarith only [(lt_div_iff₀ (by positivity : 0<‖z‖+1)).mp hεend,hε]
  have hP : p-ε • z ∈ ball p ρ := by
    rwa [mem_ball,dist_eq_norm,show p-ε • z-p = -(ε • z) by abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  have hQ : p+ε • z ∈ ball p ρ := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  obtain ⟨γ,v,η,w,hγ,hη,hcomp⟩ := hpairs' _ _ hP hQ
  let x := displacement 1 f ε 0
  let y := displacement (-1) f ε 0
  have hx : ‖γ (1/2)-(p+x)‖≤ T₁*ε^7 :=
    hPlus ε hε.le hε₁ γ v (by simpa only [Rat.cast_one] using hγ)
  have hy : ‖η (1/2)-(p+y)‖≤ T₂*ε^7 :=
    hMinus ε hε.le hε₂ η w (by simpa only [Rat.cast_neg,Rat.cast_one] using hη)
  have hxy : amplitudeSum 6 ε X = x+y :=
    amplitudeSum_add 6 ε (positionCoefficient (signedPaths 1) f 0)
      (positionCoefficient (signedPaths (-1)) f 0)
  have hsum : γ (1/2)+η (1/2)=p+p := by rw [hcomp]; abel
  have hdef : x+y = (p+x-γ (1/2))+(p+y-η (1/2)) := by
    calc
      _ = (p+x)+(p+y)-(p+p) := by abel
      _ = _ := by rw [← hsum]; abel
  rw [hxy,hdef,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_sub_rev] using hx) (by simpa only [norm_sub_rev] using hy))

theorem sixth_obstruction_of_localMidpointInvariance {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hm : LocalMidpointInvariance Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0 :=
  sixth_obstruction_of_short_complementary_pairs hΩ hC hp
    (localMidpointInvariance_arbitrarilyShort hΩ hp (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm) z

end EuclideanMidpointRigidity
end
end

section

open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

structure MidpointJetEquations (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop where
  quartic : QuarticOn Ω C
  sixth : ∀ ⦃p⦄, p ∈ Ω → ∀ z : Space d,
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0

theorem MidpointJetEquations.of_midpoint {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hm : LocalMidpointInvariance Ω C) :
    MidpointJetEquations Ω C :=
  ⟨QuarticOn.of_midpoint hΩ (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm,
    fun _ hp z ↦ sixth_obstruction_of_localMidpointInvariance hΩ hC hm hp z⟩

end EuclideanMidpointRigidity

end


noncomputable section
open Set
open scoped ContDiff
namespace MidpointCatalogJets

private abbrev JetCLM (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := V →L[ℝ] W

theorem symmetricJet_map {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {F : E → V} {p : E} (hF : ContDiffAt ℝ ∞ F p) (dirs : List E) :
    symmetricJet (L ∘ F) p dirs = L (symmetricJet F p dirs) := by
  classical
  unfold symmetricJet
  rw [map_smul, map_sum, L.iteratedFDeriv_comp_left hF (by
    first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | simp)] <;> rfl

end MidpointCatalogJets
end

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet
variable {d : ℕ}

theorem sixth_value_as_tensor_table (D : Derivatives d) (h : Space d) :
    value affineSixth (Tree.realize D h) 0 + value higherSixth (Tree.realize D h) 0 =
      MidpointCatalogJets.sixthValue (fun ps u v ↦ K (listForm D ps) u v) h := by
  rw [affineSixth, value_scale, value_literal, higherSixth, value_literal] <;> rfl

theorem listForm_eq_symmetricJet (F : Space d → Cubic d) (p : Space d) (dirs : List (Space d)) :
    listForm (fieldDerivatives F p) dirs = MidpointCatalogJets.symmetricJet F p dirs :=
  symmetricPart_apply (iteratedFDeriv ℝ dirs.length F p) dirs.get

private def checkedNativeNode (F : Space d → Cubic d) (p : Space d) :
    List (Space d) → Space d → Space d → Space d :=
  fun ds u v ↦ K (listForm (fieldDerivatives F p) ds) u v

private def checkedCatalogNode
    (G : Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d) (p : Space d) :
    List (Space d) → Space d → Space d → Space d :=
  fun ds u v ↦ MidpointCatalogJets.symmetricJet G p ds u v

private theorem transportCheckedNodes {D A B U V W : Type*}
    (n s : D → A) (c : D → B) (f : A → B)
    (k : A → U → V → W) (b : B → U → V → W)
    (hn : ∀ i, n i = s i) (hc : ∀ i, c i = f (s i))
    (he : ∀ z u v, b (f z) u v = k z u v) :
    (fun i u v ↦ k (n i) u v) = (fun i u v ↦ b (c i) u v) := by
  funext i u v
  exact (congrArg (fun z ↦ k z u v) (hn i)).trans
    ((he (s i) u v).symm.trans (congrArg (fun z ↦ b z u v) (hc i).symm))

private abbrev NativeJetMap (d : ℕ) :=
  @MidpointCatalogJets.JetCLM (Cubic d) (OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (cubicNormedAddCommGroup d) (cubicNormedSpace d) inferInstance inferInstance

private abbrev checkedCatalogJet_mapPoint (d : ℕ) :=
  @MidpointCatalogJets.symmetricJet_map (Space d) (Cubic d)
    (OMA.S_arxiv_2609_07551.ConnectionTensor d) inferInstance inferInstance
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) inferInstance inferInstance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6400000 in
private theorem checkedNativeNode_map
    (L : NativeJetMap d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    checkedNativeNode F p = checkedCatalogNode (L ∘ F) p :=
  @transportCheckedNodes (List (Space d)) (Cubic d)
    (OMA.S_arxiv_2609_07551.ConnectionTensor d) (Space d) (Space d) (Space d)
    (listForm (fieldDerivatives F p)) (MidpointCatalogJets.symmetricJet F p)
    (MidpointCatalogJets.symmetricJet (L ∘ F) p) (fun z ↦ L z)
    (fun z u v ↦ K z u v) (fun z u v ↦ z u v)
    (listForm_eq_symmetricJet F p) (@checkedCatalogJet_mapPoint d L F p smooth) evaluate

private theorem checkedNativeEndpoint (F : Space d → Cubic d) (p h : Space d) :
    value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0 =
        MidpointCatalogJets.sixthValue (checkedNativeNode F p) h := by
  unfold checkedNativeNode
  exact sixth_value_as_tensor_table (fieldDerivatives F p) h

private theorem checkedSixthEndpoint
    (G : Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d) (p h : Space d) :
    MidpointCatalogJets.sixthValue (checkedCatalogNode G p) h =
      MidpointCatalogJets.sixthTensor G p h := by
  unfold MidpointCatalogJets.sixthTensor checkedCatalogNode
  rfl

private theorem transportSixthNode {A N : Type*} (x y : A) (f : N → A) (n m : N)
    (hx : x = f n) (hn : n = m) (hy : f m = y) : x = y :=
  hx.trans ((congrArg f hn).trans hy)

section

set_option maxHeartbeats 1600000 in
theorem sixth_value_as_catalog_tensor
    (L : NativeJetMap d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p h : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0 =
        MidpointCatalogJets.sixthTensor (L ∘ F) p h :=
  transportSixthNode (A := Space d) (N := List (Space d) → Space d → Space d → Space d)
    (value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0)
    (MidpointCatalogJets.sixthTensor (L ∘ F) p h)
    (fun op ↦ MidpointCatalogJets.sixthValue op h)
    (checkedNativeNode F p) (checkedCatalogNode (L ∘ F) p)
    (checkedNativeEndpoint F p h)
    (checkedNativeNode_map L evaluate F p smooth)
    (checkedSixthEndpoint (L ∘ F) p h)
end

end EuclideanMidpointRigidity.Jet
end

noncomputable section
open Set Filter
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K cubicNormedAddCommGroup cubicNormedSpace)
namespace MidpointCatalogJets

private def boundedReadout {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (read : F → G)
    (add : ∀ x y, read (x+y) = read x + read y)
    (smul : ∀ (r : ℝ) x, read (r • x) = r • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) : F →L[ℝ] G :=
  let L : F →ₗ[ℝ] G := { toFun := read, map_add' := add, map_smul' := smul }
  L.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)

private def tensorMap (d : ℕ) : EuclideanMidpointRigidity.Jet.NativeJetMap d :=
  @boundedReadout (Cubic d) (ConnectionTensor d) (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

private theorem linear_fderiv_value {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : F →L[ℝ] V) (G : E → F) (p v : E) (smooth : ContDiffAt ℝ ∞ G p) :
    fderiv ℝ (L ∘ G) p v = L (fderiv ℝ G p v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp p (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv v

private theorem symmetricJet_congr {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : E → V} {p : E}
    (same : F =ᶠ[𝓝 p] G) (ds : List E) : symmetricJet F p ds = symmetricJet G p ds := by
  unfold symmetricJet
  rw [(same.iteratedFDeriv (𝕜 := ℝ) ds.length).eq_of_nhds]

private theorem sixthTensor_congr {d : ℕ} {F G : Space d → ConnectionTensor d} {p : Space d}
    (same : F =ᶠ[𝓝 p] G) (h : Space d) : sixthTensor F p h = sixthTensor G p h :=
  congrArg (fun node : List (Space d) → Space d → Space d → Space d ↦ sixthValue node h)
    (funext fun ds ↦ funext fun u ↦ funext fun v ↦
      congrArg (fun c : ConnectionTensor d ↦ c u v) (symmetricJet_congr same ds))

theorem registered_midpoint_has_raw_jets : OMA.R_arxiv_2609_07551_R1_H1_R1.H1 := by
  intro d Ω B hΩ smooth sym midpoint
  obtain ⟨F, smoothF, agree⟩ :=
    MidpointCatalogBridge.smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
      smooth (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (sym q hq))
  have canonical := MidpointCatalogBridge.canonical_of_registered hΩ smooth.continuousOn smoothF agree midpoint
  have jets := EuclideanMidpointRigidity.MidpointJetEquations.of_midpoint hΩ smoothF canonical
  let L := tensorMap d
  have germ (p : Space d) (hp : p ∈ Ω) : L ∘ F =ᶠ[𝓝 p] B :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ω from hΩ.mem_nhds hp).mono fun x hx ↦ agree x hx
  have coeff (p : Space d) (hp : p ∈ Ω) (v : Space d) :
      fderiv ℝ B p v = (fderiv ℝ F p v : Cubic d).val :=
    (DFunLike.congr_fun ((germ p hp).fderiv_eq (𝕜 := ℝ)).symm v).trans
      (@linear_fderiv_value (Space d) (Cubic d) (ConnectionTensor d) _ _
        (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _ L F p v
        (smoothF.contDiffAt (hΩ.mem_nhds hp)))
  constructor
  · intro p hp h
    simp only [quarticTensor, coeff p hp, ← agree p hp]
    exact jets.quartic hp h
  · intro p hp h
    have comparison := EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L
      (fun (c : Cubic d) (u v : Space d) ↦ rfl)
      F p h (smoothF.contDiffAt (hΩ.mem_nhds hp))
    have catalogSixth : sixthTensor B p h = 0 :=
      (sixthTensor_congr (germ p hp) h).symm.trans (comparison.symm.trans (jets.sixth hp h))
    intro node K J H T3 A D
    have hn : node = fun ds u v ↦ symmetricJet B p ds u v := rfl
    have hz : sixthValue node h = 0 :=
      (congrArg (fun f ↦ sixthValue f h = 0) hn).mpr catalogSixth
    exact registeredRows_from_local_parts h node K J H T3 A D
      rfl rfl rfl rfl rfl rfl hz
end MidpointCatalogJets
end

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H1_R1.H1 :=
  MidpointCatalogJets.registered_midpoint_has_raw_jets
