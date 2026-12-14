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

private theorem registeredLiteralSixth_iff {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) :
    (
      let node (s : List (Space d)) (v w : Space d) :=
        ((Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
          ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)) v w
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
        (D.map (fun q ↦ (q.1 : ℝ) • q.2)).sum = 0) ↔ sixthTensor B p h = 0 :=
  registeredRows_iff (fun (s : List (Space d)) (v w : Space d) ↦
        ((Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
          ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)) v w) h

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

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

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

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contract_obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) :
    ⟪obstruction c J h, h⟫_ℝ =
      5 * ⟪K (J (K c h h)) h h, h⟫_ℝ - 2 * ⟪K c h h, K (J h) h h⟫_ℝ := by
  simp only [obstruction, inner_sub_left, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
  rw [K_selfAdjoint c h (K (J h) h h) h,
      K_selfAdjoint (J h) h (K c h h) h, real_inner_comm (K (J h) h h) (K c h h)]
  push_cast
  ring

theorem critical_axis_eigenrelation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : obstruction c J e = 0) :
    (2 : ℝ) • K c e (K (J e) e e) + a • K (J e) e e = 0 := by
  simp only [obstruction, he, map_smul, K_smul_coeff, K_smul_right] at hE
  linear_combination (norm := module) hE

theorem hasDerivAt_K {C : ℝ → (Cubic d)} {u v : ℝ → (Space d)} {t : ℝ} {C' : (Cubic d)} {u' v' : (Space d)}
    (hc : HasDerivAt C C' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ K (C s) (u s) (v s))
      (K C' (u t) (v t) + K (C t) u' (v t) + K (C t) (u t) v') t := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C t) inc
  have hc' : HasDerivAt (inc ∘ C) (inc C') t :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (F := (Cubic d)) t hinc hc
  exact ((hc'.clm_apply hu).clm_apply hv)

private theorem triangular_pair (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v e, e⟫_ℝ = ⟪K c e e, v⟫_ℝ := by
  rw [K_symm c v e, K_selfAdjoint, real_inner_comm]

theorem critical_axis_test_relation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) (v : (Space d)) :
    let U := K (J e) e e
    let g := fun l ↦ ⟪K (J l) e e, e⟫_ℝ
    11*a*⟪U,v⟫_ℝ - 4*⟪K c e v,U⟫_ℝ + 10*g (K c e v) - 2*a*g v = 0 := by
  let y := fun t : ℝ ↦ e + t • v
  have hy : HasDerivAt y v 0 := by
    simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add e
  have hy0 : y 0 = e := by simp [y]
  let q := fun t ↦ K c (y t) (y t)
  let u := fun t ↦ K (J (y t)) (y t) (y t)
  have hq : HasDerivAt q ((2 : ℝ) • K c e v) 0 := by
    convert! hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy using 1
    simp only [hy0, K_symm c v e, two_smul]
    simp [K]
  have hq0 : q 0 = a • e := by simp [q, hy0, he]
  have hu : HasDerivAt u
      (K (J v) e e + K (J e) v e + K (J e) e v) 0 := by
    simpa only [u, Function.comp_apply, hy0] using
      (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hy) hy hy)
  let s := fun t ↦ ⟪K (J (q t)) (y t) (y t), y t⟫_ℝ
  have hs := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).inner ℝ hy
  have ht := hq.inner ℝ hu
  have hdiff := (hs.const_mul 5).sub (ht.const_mul 2)
  have hzero : (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) = fun _ ↦ (0:ℝ) := by
    funext t
    change 5*⟪K (J (K c (y t) (y t))) (y t) (y t), y t⟫_ℝ -
      2*⟪K c (y t) (y t), K (J (y t)) (y t) (y t)⟫_ℝ = 0
    rw [← contract_obstruction, hE, inner_zero_left]
  have hz : HasDerivAt (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) 0 0 := by
    rw [hzero]
    exact hasDerivAt_const _ _
  have hval := hdiff.unique hz
  dsimp only
  simp only [Function.comp_apply, hy0, hq0, u, K_smul_coeff, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, K_symm (J e) e v,
    triangular_pair] at hval
  rw [real_inner_comm (K (J v) e e) e, real_inner_comm (K (J e) v e) e,
    triangular_pair (J e) e v] at hval
  linarith only [hval]

theorem critical_axis_source {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (ha : a ≠ 0) (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) :
    let U := K (J e) e e
    7*⟪K (J U) e e,e⟫_ℝ = 13*⟪U,U⟫_ℝ := by
  let U := K (J e) e e
  have hu : (2 : ℝ) • K c e U + a • U = 0 := critical_axis_eigenrelation he (hE e)
  have h₁ := congrArg (fun z : (Space d) ↦ ⟪z,U⟫_ℝ) hu
  have h₂ := congrArg (fun z : (Space d) ↦ ⟪K (J z) e e,e⟫_ℝ) hu
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h₁
  simp [inner_add_left, real_inner_smul_left, K] at h₂
  have ht := critical_axis_test_relation he hE U
  change 11*a*⟪U,U⟫_ℝ - 4*⟪K c e U,U⟫_ℝ +
    10*⟪K (J (K c e U)) e e,e⟫_ℝ - 2*a*⟪K (J U) e e,e⟫_ℝ = 0 at ht
  change 2*⟪K (J (K c e U)) e e,e⟫_ℝ + a*⟪K (J U) e e,e⟫_ℝ = 0 at h₂
  apply mul_left_cancel₀ ha
  change a*(7*⟪K (J U) e e,e⟫_ℝ) = a*(13*⟪U,U⟫_ℝ)
  linarith only [ht, h₁, h₂]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem norm_K_le_opNorm (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ ‖c‖ * ‖u‖ * ‖v‖ :=
  ((c.val u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (c.val.le_opNorm u) (norm_nonneg v))

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def liftStep (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e : (Space d)) : (Space d) := (2*a)⁻¹ • K (J e) e e
def liftDefect (a : ℝ) (c : (Cubic d)) (e : (Space d)) : (Space d) := K c e e-a • e
def liftDefectRate (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e v : (Space d)) : (Space d) :=
  (2*a)⁻¹ • ((4:ℝ) • K (J e) e v - (5:ℝ) • K (J v) e e)

theorem critical_lift_rate {a : ℝ} (ha : a≠0) {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)}
    (hE : obstruction c J e=0) :
    K (J e) e e + K c (liftStep a J e) e + K c e (liftStep a J e) - a • liftStep a J e =
      liftDefectRate a J e (liftDefect a c e) := by
  let U := K (J e) e e
  let v := liftDefect a c e
  let k : ℝ := (2*a)⁻¹
  have hk : 2*a*k=1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) ha)
  have hU : (1:ℝ) • U=(2*a*k) • U := by rw [hk]
  have h : (2:ℝ) • K c e U + a • U + (5:ℝ) • K (J v) e e - (4:ℝ) • K (J e) e v = 0 := by
    dsimp only [v,liftDefect,U]
    simp only [sub_eq_add_neg,map_add,map_neg,map_smul,K_add_coeff,K_neg_coeff,K_smul_coeff,
      K_add_right,K_neg_right,K_smul_right]
    simp only [obstruction,← Nat.cast_smul_eq_nsmul ℝ] at hE
    push_cast at hE
    linear_combination (norm := module) hE
  rw [K_symm c (liftStep a J e) e]
  change U + K c e (k • U) + K c e (k • U) - a • (k • U) =
    k • ((4:ℝ) • K (J e) e v - (5:ℝ) • K (J v) e e)
  simp only [K_smul_right]
  linear_combination (norm := module) k • h + hU

theorem norm_liftDefectRate (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e v : (Space d)) :
    ‖liftDefectRate a J e v‖ ≤ (|(2*a)⁻¹| * (9*‖J‖*‖e‖^2))*‖v‖ := by
  have h₁ : ‖K (J e) e v‖ ≤ (‖J‖*‖e‖)*‖e‖*‖v‖ :=
    (norm_K_le_opNorm _ _ _).trans (by gcongr; exact J.le_opNorm e)
  have h₂ : ‖K (J v) e e‖ ≤ (‖J‖*‖v‖)*‖e‖*‖e‖ :=
    (norm_K_le_opNorm _ _ _).trans (by gcongr; exact J.le_opNorm v)
  rw [liftDefectRate,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |(2*a)⁻¹| * (‖(4:ℝ) • K (J e) e v‖+‖(5:ℝ) • K (J v) e e‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ |(2*a)⁻¹| * (4*((‖J‖*‖e‖)*‖e‖*‖v‖)+5*((‖J‖*‖v‖)*‖e‖*‖e‖)) := by
      simp only [norm_smul,Real.norm_ofNat]
      gcongr
    _ = _ := by ring

theorem critical_lift_preserves {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hE : ∀ x ∈ Ω, ∀ e, obstruction (C x) (fderiv ℝ C x) e=0)
    {a b₀ b₁ : ℝ} (ha : a≠0) (x e : ℝ → (Space d)) (hxΩ : MapsTo x (Icc b₀ b₁) Ω)
    (hx : ∀ t ∈ Icc b₀ b₁, HasDerivAt x (e t) t)
    (he : ∀ t ∈ Icc b₀ b₁, HasDerivAt e (liftStep a (fderiv ℝ C (x t)) (e t)) t)
    (hstart : K (C (x b₀)) (e b₀) (e b₀)=a • e b₀) :
    ∀ t ∈ Icc b₀ b₁, K (C (x t)) (e t) (e t)=a • e t := by
  let D := fun t ↦ liftDefect a (C (x t)) (e t)
  let J := fun t ↦ fderiv ℝ C (x t)
  let R := fun t ↦ liftDefectRate a (J t) (e t) (D t)
  have hD (t : ℝ) (ht : t ∈ Icc b₀ b₁) : HasDerivAt D (R t) t := by
    have hc := ((hC.contDiffAt (hΩ.mem_nhds (hxΩ ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hx t ht)
    have h := (hasDerivAt_K hc (he t ht) (he t ht)).fun_sub ((he t ht).fun_const_smul a)
    dsimp only [R,J,D]
    rw [← critical_lift_rate ha (hE (x t) (hxΩ ht) (e t))]
    exact h
  have hJ : ContinuousOn J (Icc b₀ b₁) := by
    intro t ht
    exact ((hC.contDiffAt (hΩ.mem_nhds (hxΩ ht))).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (hx t ht).continuousAt.continuousWithinAt
  have hec : ContinuousOn e (Icc b₀ b₁) := fun t ht ↦ (he t ht).continuousAt.continuousWithinAt
  have hbound : ContinuousOn (fun t ↦ |(2*a)⁻¹| * (9*‖J t‖*‖e t‖^2)) (Icc b₀ b₁) :=
    continuousOn_const.mul ((continuousOn_const.mul hJ.norm).mul (hec.norm.pow 2))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hbound
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := D) (f' := R) (K := B)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show D b₀=0 from sub_eq_zero.mpr hstart) (by
      intro t ht
      have hb := (le_abs_self _).trans (hB t (Ico_subset_Icc_self ht))
      exact (norm_liftDefectRate a (J t) (e t) (D t)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  exact fun t ht ↦ sub_eq_zero.mp (hz t ht)

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem critical_axial_orthogonal {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (ha : a≠0) (he : K c e e=a • e) (h₄ : obstruction c J e=0) :
    ⟪K (J e) e e,e⟫_ℝ =0 := by
  let U := K (J e) e e
  have h := congrArg (fun y : (Space d) ↦ ⟪y,e⟫_ℝ) (critical_axis_eigenrelation he h₄)
  change ⟪(2:ℝ) • K c e U + a • U,e⟫_ℝ = ⟪0,e⟫_ℝ at h
  simp only [inner_add_left,real_inner_smul_left,K_selfAdjoint,he,real_inner_smul_right,inner_zero_left] at h
  exact (mul_eq_zero.mp (show a*⟪U,e⟫_ℝ =0 by linarith only [h])).resolve_left ha

theorem hasDerivAt_critical_value {c : ℝ → (Cubic d)} {e : ℝ → (Space d)} {t a : ℝ} {c' : (Cubic d)} {e' : (Space d)}
    (hc : HasDerivAt c c' t) (he : HasDerivAt e e' t) (hunit : ∀ᶠ s in 𝓝 t, ‖e s‖=1)
    (hcrit : K (c t) (e t) (e t)=a • e t) :
    HasDerivAt (fun s ↦ ⟪K (c s) (e s) (e s),e s⟫_ℝ) ⟪K c' (e t) (e t),e t⟫_ℝ t := by
  have hs : ∀ᶠ s in 𝓝 t, ⟪e s,e s⟫_ℝ =1 := hunit.mono fun s h ↦ by
    rw [real_inner_self_eq_norm_sq,h,one_pow]
  have hd : HasDerivAt (fun s ↦ ⟪e s,e s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hs
  have htan := (he.inner ℝ he).unique hd
  have hcomm : ⟪e t,e'⟫_ℝ =⟪e',e t⟫_ℝ := real_inner_comm _ _
  have h₀ : ⟪e',e t⟫_ℝ =0 := by rw [hcomm] at htan; linarith
  have hcross : ⟪K (c t) (e t) e',e t⟫_ℝ =0 := by
    rw [K_selfAdjoint,hcrit,real_inner_smul_right,h₀,mul_zero]
  have h := (hasDerivAt_K hc he he).inner ℝ he
  simpa only [inner_add_left,K_symm (c t) e' (e t),hcross,hcrit,
    real_inner_smul_left,hcomm,h₀,mul_zero,add_zero,zero_add] using h

theorem critical_lift_speed {a b₀ b₁ : ℝ} (ha : a≠0) (c : ℝ → (Cubic d))
    (J : ℝ → (Space d) →L[ℝ] (Cubic d)) (e : ℝ → (Space d))
    (hcrit : ∀ t ∈ Icc b₀ b₁, K (c t) (e t) (e t)=a • e t)
    (hE : ∀ t ∈ Icc b₀ b₁, obstruction (c t) (J t) (e t)=0)
    (he : ∀ t ∈ Icc b₀ b₁, HasDerivAt e (liftStep a (J t) (e t)) t) :
    ∀ t ∈ Icc b₀ b₁, ‖e t‖=‖e b₀‖ := by
  let f := fun t ↦ ⟪e t,e t⟫_ℝ -⟪e b₀,e b₀⟫_ℝ
  have hdf (t : ℝ) (ht : t ∈ Icc b₀ b₁) : HasDerivAt f 0 t := by
    have h := critical_axial_orthogonal ha (hcrit t ht) (hE t ht)
    have h' : ⟪e t,K (J t (e t)) (e t) (e t)⟫_ℝ =0 := (real_inner_comm _ _).trans h
    simpa only [f,liftStep,real_inner_smul_left,real_inner_smul_right,h,h',mul_zero,add_zero] using
      (((he t ht).inner ℝ (he t ht)).sub_const ⟪e b₀,e b₀⟫_ℝ)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f) (f' := fun _ ↦ 0) (K := 0)
    (fun t ht ↦ (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show f b₀=0 by simp [f]) (by simp)
  intro t ht
  have h := sub_eq_zero.mp (hz t ht)
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (e t),norm_nonneg (e b₀)]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem K_zero_left' (c : (Cubic d)) (h : (Space d)) : K c 0 h = 0 := by simp [K]
private theorem K_zero_right' (c : (Cubic d)) (h : (Space d)) : K c h 0 = 0 := by simp [K]

theorem hasDerivAt_obstruction {c : ℝ → (Cubic d)} {j : ℝ → (Space d) →L[ℝ] (Cubic d)}
    {c' : (Cubic d)} {j' : (Space d) →L[ℝ] (Cubic d)} {t : ℝ}
    (hc : HasDerivAt c c' t) (hj : HasDerivAt j j' t) (h : (Space d)) :
    HasDerivAt (fun s ↦ obstruction (c s) (j s) h)
      (obstruction (c t) j' h + obstruction c' (j t) h) t := by
  have hh := hasDerivAt_const t h
  have hjh : HasDerivAt (fun s ↦ j s h) (j' h) t := by simpa using hj.clm_apply hh
  have hq : HasDerivAt (fun s ↦ K (c s) h h) (K c' h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hc hh hh
  have hu : HasDerivAt (fun s ↦ K (j s h) h h) (K (j' h) h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hjh hh hh
  have h₁ := (hasDerivAt_K hc hh hu).const_smul (2:ℝ)
  have h₂ := (hasDerivAt_K (hj.clm_apply hq) hh hh).const_smul (5:ℝ)
  have h₃ := (hasDerivAt_K hjh hh hq).const_smul (4:ℝ)
  have hv := (h₁.add h₂).sub h₃
  simp only [obstruction, ← Nat.cast_smul_eq_nsmul ℝ]
  convert! hv using 1
  simp only [K_zero_left', K_zero_right', K_add_coeff, add_zero]
  push_cast
  module

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem prolongation_of_quartic {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ 2 C Ω) (hm : QuarticOn Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (l h : (Space d)) :
    obstruction (C p) ((fderiv ℝ (fderiv ℝ C) p) l) h +
      obstruction ((fderiv ℝ C p) l) (fderiv ℝ C p) h = 0 := by
  let line := fun s : ℝ ↦ p+s • l
  have hline : HasDerivAt line l 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have h₀ : line 0 = p := by simp [line]
  have hC := smooth.contDiffAt (hΩ.mem_nhds hp)
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) p := hC.fderiv_right (by norm_num)
  have hc := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hd := hasDerivAt_obstruction hc hj h
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), line s ∈ Ω :=
    hline.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hz : HasDerivAt (fun s ↦ obstruction (C (line s)) (fderiv ℝ C (line s)) h) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq
      (hnear.mono fun s hs ↦ hm hs h)
  simpa only [Function.comp_apply, h₀] using hd.unique hz

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def sectionValue (C : (Space d) → (Cubic d)) (e : (Space d) → (Space d)) (p : (Space d)) : ℝ :=
  ⟪K (C p) (e p) (e p),e p⟫_ℝ

theorem contDiffOn_sectionValue {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)}
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) : ContDiffOn ℝ ∞ (sectionValue C e) Ω := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) Ω := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hC
  exact ((hi.clm_apply he).clm_apply he).inner ℝ he

private theorem line_derivative (p l : (Space d)) : HasDerivAt (fun t : ℝ ↦ p+t • l) l 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p

theorem sectionValue_gradient {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) {p : (Space d)} (hp : p ∈ Ω) {a : ℝ}
    (hc : K (C p) (e p) (e p)=a • e p) (l : (Space d)) :
    ⟪gradient (sectionValue C e) p,l⟫_ℝ = ⟪K (fderiv ℝ C p l) (e p) (e p),e p⟫_ℝ := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have hA := hasDerivAt_critical_value dC de (hnear.mono fun t ht ↦ hunit _ ht)
    (by simpa only [Function.comp_apply,h₀] using hc)
  have hF := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  rw [inner_gradient_left]
  simpa only [Function.comp_apply,h₀] using hF.unique hA

theorem critical_section_differential {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    sectionValue C e p • fderiv ℝ e p l - (2:ℝ) • K (C p) (e p) (fderiv ℝ e p l) =
      K (fderiv ℝ C p l) (e p) (e p) - (fderiv ℝ (sectionValue C e) p l) • e p := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have dA := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have lhs := hasDerivAt_K dC de de
  have rhs := dA.smul de
  have h := lhs.unique (rhs.congr_of_eventuallyEq (hnear.mono fun t ht ↦ hc _ ht))
  simp only [Function.comp_apply,h₀,K_symm (C p) (fderiv ℝ e p l) (e p)] at h
  linear_combination (norm := module) -h

theorem critical_section_value_along_axis {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) {p : (Space d)} (hp : p ∈ Ω) {a : ℝ} (ha : a≠0)
    (hc : K (C p) (e p) (e p)=a • e p) : fderiv ℝ (sectionValue C e) p (e p)=0 := by
  rw [← inner_gradient_left,sectionValue_gradient hΩ hC he hunit hp hc]
  exact critical_axial_orthogonal ha hc (hm hp _)

theorem gradient_transport_along_section {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    (ha : ∀ x ∈ Ω, sectionValue C e x≠0) {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    let A := sectionValue C e
    fderiv ℝ (fderiv ℝ A) p (e p) l = -fderiv ℝ A p (fderiv ℝ e p l) := by
  let A := sectionValue C e
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hA : ContDiffAt ℝ ∞ A p := (contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ A) p := hA.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have dJ := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have hz : HasDerivAt (fun t ↦ fderiv ℝ A (line t) (e (line t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (hnear.mono fun t ht ↦
      critical_section_value_along_axis hΩ hC he hm hunit ht (ha _ ht) (hc _ ht))
  have h := (dJ.clm_apply de).unique hz
  simp only [Function.comp_apply,h₀] at h
  change fderiv ℝ (fderiv ℝ A) p (e p) l = _
  rw [(hA.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) (e p) l]
  linarith only [h]

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem unitize {v : (Space d)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem norm_le_of_unit_tests {v : (Space d)} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ w : (Space d), ‖w‖ = 1 → ⟪v,w⟫_ℝ ≤ b) : ‖v‖ ≤ b := by
  by_cases hz : v = 0
  · simpa [hz] using hb
  have h := hs _ (unitize hz)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖v‖⁻¹ * ‖v‖^2 = ‖v‖ := by field_simp
  rwa [hnorm] at h

private theorem attaining_vector {x w : (Space d)} {m : ℝ} (hm : 0 ≤ m)
    (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ m) (hpair : ⟪x,w⟫_ℝ = m) : x = m • w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real x (m • w)
  rw [real_inner_smul_right, hpair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, hw, mul_one] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, norm_nonneg (x-m • w)]

private theorem unit_pair_to_quadratic {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {w : (Space d)} (hw : ‖w‖ = 1) (v : (Space d)) : ⟪K c v v,w⟫_ℝ ≤ m*‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz, K]
  have hu := h _ w (unitize hz) hw
  simp only [K_smul_left, K_smul_right, real_inner_smul_left] at hu
  have hn := norm_pos_iff.mpr hz
  field_simp [hn.ne'] at hu
  linarith only [hu]

private theorem unit_pair_to_triple {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {u v w : (Space d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪K c u v,w⟫_ℝ ≤ m := by
  have h₁ := unit_pair_to_quadratic h hw (u+v)
  have h₂ := unit_pair_to_quadratic h (show ‖-w‖=1 by simpa using hw) (u-v)
  rw [norm_add_sq_real, hu, hv] at h₁
  rw [norm_sub_sq_real, hu, hv] at h₂
  simp only [sub_eq_add_neg, K_add_left, K_add_right, K_neg_left, K_neg_right,
    K_symm c v u, inner_add_left, inner_neg_right, inner_neg_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem cubic_diagonal_norm_bound (c : (Cubic d)) (a : ℝ) (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a) (z : (Space d)) :
    ‖K c z z‖ ≤ a*‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz,K]
  let S : Set (Space d) := sphere (0:(Space d)) 1
  let f := fun p : (Space d) × (Space d) ↦ ⟪K c p.1 p.1,p.2⟫_ℝ
  let g := fun p : (Space d) × (Space d) ↦ ⟪p.1,p.2⟫_ℝ
  have hf : Continuous f := by
    exact (((c.val.continuous.comp continuous_fst).clm_apply continuous_fst).inner continuous_snd)
  have hg : Continuous g := continuous_fst.inner continuous_snd
  have memS (v : (Space d)) : v ∈ S ↔ ‖v‖ = 1 := by simp [S]
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := ⟨_, (memS _).mpr (unitize hz)⟩
  obtain ⟨p,hp,hm⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne) hf.continuousOn
  let m := f p
  let T := (S ×ˢ S) ∩ {q | f q = m}
  have hT : IsCompact T := (hS.prod hS).inter_right (isClosed_eq hf continuous_const)
  obtain ⟨⟨v,w⟩,hwit,halign⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hg.continuousOn
  have hv := (memS _).mp hwit.1.1
  have hw := (memS _).mp hwit.1.2
  have hpair : ⟪K c v v,w⟫_ℝ = m := hwit.2
  have hub (i j : (Space d)) (hi : ‖i‖=1) (hj : ‖j‖=1) : ⟪K c i i,j⟫_ℝ ≤ m :=
    hm (show (i,j) ∈ S ×ˢ S from ⟨(memS _).mpr hi, (memS _).mpr hj⟩)
  have hm₀ : 0 ≤ m := by
    have hn := hub v (-w) hv (by simpa using hw)
    rw [inner_neg_right, hpair] at hn
    linarith
  have hvv : K c v v = m • w := attaining_vector hm₀ hw
    (norm_le_of_unit_tests hm₀ (fun j hj ↦ hub v j hv hj)) hpair
  have hvw : K c v w = m • v := by
    apply attaining_vector hm₀ hv (norm_le_of_unit_tests hm₀ (fun j hj ↦ unit_pair_to_triple hub hv hw hj))
    rw [K_selfAdjoint, real_inner_comm (K c v v) w, hpair]
  have han : 0 ≤ ⟪v,w⟫_ℝ := by
    have hn : (-v,w) ∈ T := ⟨⟨(memS _).mpr (by simpa using hv),hwit.1.2⟩, by simpa [f] using hpair⟩
    have h := halign hn
    change ⟪-v,w⟫_ℝ ≤ ⟪v,w⟫_ℝ at h
    rw [inner_neg_left] at h
    linarith
  let R := ‖v+w‖
  have hR : R^2 = 2 + 2*⟪v,w⟫_ℝ := by rw [norm_add_sq_real, hv, hw]; ring
  have hR₀ : 0 < R := by nlinarith [show 0 ≤ R from norm_nonneg _]
  let u := R⁻¹ • (v+w)
  have hunit : ‖u‖ = 1 := unitize (norm_pos_iff.mp hR₀)
  have hprod : K c v u = m • u := by
    simp only [u, K_smul_right, K_add_right, hvv, hvw]
    module
  have hnew : (u,v) ∈ T := by
    refine ⟨⟨(memS u).mpr hunit,(memS v).mpr hv⟩, ?_⟩
    change ⟪K c u u,v⟫_ℝ = m
    rw [K_selfAdjoint, K_symm c u v, hprod, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  have hmono := halign hnew
  change ⟪R⁻¹ • (v+w),v⟫_ℝ ≤ ⟪v,w⟫_ℝ at hmono
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm v w, ← div_eq_inv_mul] at hmono
  have hlt := (div_le_iff₀ hR₀).mp hmono
  have hRle : R ≤ 2*⟪v,w⟫_ℝ := by
    apply le_of_mul_le_mul_right (a := R) _ hR₀
    nlinarith only [hR,hlt]
  have hupper := real_inner_le_norm v w
  rw [hv,hw,one_mul] at hupper
  have heq : ⟪v,w⟫_ℝ = 1 := by
    have hp := pow_le_pow_left₀ hR₀.le hRle 2
    by_contra hne'
    have hlt' := lt_of_le_of_ne hupper hne'
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2*⟪v,w⟫_ℝ +1 by linarith) (sub_neg.mpr hlt')]
  have hvw' : v = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real v w, show 0 ≤ ‖v-w‖ from norm_nonneg _]
  have hma : m ≤ a := by simpa [← hvw', ← hpair] using diag v hv
  apply norm_le_of_unit_tests (mul_nonneg ha (sq_nonneg _))
  intro i hi
  exact (unit_pair_to_quadratic hub hi z).trans (mul_le_mul_of_nonneg_right hma (sq_nonneg _))

theorem maximizing_axis_product {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a)
    {e : (Space d)} (he : ‖e‖=1) (hmax : ⟪K c e e,e⟫_ℝ = a) : K c e e = a • e := by
  apply attaining_vector ha he _ hmax
  simpa [he] using cubic_diagonal_norm_bound c a ha diag e

end EuclideanMidpointRigidity
end
end

section

open Set Filter Metric
open scoped Topology

namespace EuclideanMidpointRigidity

theorem left_le_right_of_stationary_support {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (htouch : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, HasDerivAt g 0 x ∧ g x = F x ∧
      ∀ y ∈ Icc a b, g y ≤ F y) : F a ≤ F b := by
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x ↦ -F x) (B := fun _ ↦ -F a) (B' := fun _ ↦ (0 : ℝ))
    hF.neg (le_refl _) continuousOn_const
    (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_
    (x := b) ⟨hab, le_refl b⟩
  · exact neg_le_neg_iff.mp h
  intro x hx r hr
  obtain ⟨g, hg, hgf, hle⟩ := htouch x hx
  have hn : HasDerivWithinAt (fun x ↦ -g x) 0 (Ioi x) x := by
    convert! hg.neg.hasDerivWithinAt (s := Ioi x) using 1
    simp
  apply Filter.Eventually.frequently
  filter_upwards [hn.limsup_slope_le' (lt_irrefl x) hr,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hsl hxy hyb
  apply lt_of_le_of_lt _ hsl
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (by rw [hgf]; linarith [hle y ⟨hx.1.trans hxy.le, hyb.le⟩])
    (sub_nonneg.mpr hxy.le)

theorem constant_of_stationary_supports {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ContinuousOn F Ω)
    (htouch : ∀ x ∈ Ω, ∃ g : V → ℝ, HasFDerivAt g (0 : V →L[ℝ] ℝ) x ∧ g x = F x ∧
      ∀ y ∈ Ω, g y ≤ F y) : ∃ a : ℝ, ∀ x ∈ Ω, F x = a := by
  have along {S : Set V} (hS : Convex ℝ S) (hsub : S ⊆ Ω) {p q : V}
      (hp : p ∈ S) (hq : q ∈ S) : F p ≤ F q := by
    let z := fun t : ℝ ↦ p + t • (q-p)
    have hz (t : ℝ) : HasDerivAt z (q-p) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
    have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ Ω := by
      apply hsub
      rw [show z t = (1-t) • p + t • q by dsimp [z]; module]
      exact hS hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcont : ContinuousOn (F ∘ z) (Icc 0 1) :=
      hF.comp (fun t _ ↦ (hz t).continuousAt.continuousWithinAt) (fun _ ht ↦ hmem ht)
    have h := left_le_right_of_stationary_support zero_le_one hcont ?_
    · simpa [z] using h
    intro t ht
    obtain ⟨g, hg, heq, hle⟩ := htouch (z t) (hmem ⟨ht.1, ht.2.le⟩)
    refine ⟨g ∘ z, ?_, heq, fun s hs ↦ hle _ (hmem hs)⟩
    simpa using hg.comp_hasDerivAt t (hz t)
  have hder (x : V) (hx : x ∈ Ω) : HasFDerivAt F (0 : V →L[ℝ] ℝ) x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    apply (hasFDerivAt_const (F x) x).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact le_antisymm (along (convex_ball x r) hball hy (mem_ball_self hr))
      (along (convex_ball x r) hball (mem_ball_self hr) hy)
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hder x hx).fderiv)

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def directionProfile (z : (Space d)) : (Cubic d) →L[ℝ] ℝ :=
  (innerSL ℝ z).comp (((ContinuousLinearMap.apply ℝ (Space d) z).comp
    (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) z)).comp (cubicSubspace d).subtypeL)

theorem directionProfile_apply (z : (Space d)) (c : (Cubic d)) :
    directionProfile z c = ⟪K c z z,z⟫_ℝ := by
  change ⟪z,K c z z⟫_ℝ = _
  exact real_inner_comm _ _

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

theorem continuous_amplitude : Continuous (amplitude (d := d)) :=
  (isCompact_closedBall (0:(Space d)) 1).continuous_sSup continuous_directionProfile

theorem exists_maximizing_direction (c : (Cubic d)) :
    ∃ z ∈ closedBall (0:(Space d)) 1, amplitude c=directionProfile z c ∧
      ∀ w ∈ closedBall (0:(Space d)) 1, directionProfile w c ≤ directionProfile z c := by
  apply (isCompact_closedBall (0:(Space d)) 1).exists_sSup_image_eq_and_ge
    ⟨0,mem_closedBall_self zero_le_one⟩
  exact (continuous_directionProfile.comp (Continuous.prodMk_right c)).continuousOn

theorem directionProfile_le_amplitude {z : (Space d)} (hz : z ∈ closedBall (0:(Space d)) 1) (c : (Cubic d)) :
    directionProfile z c ≤ amplitude c := by
  obtain ⟨w,_,hw,hm⟩ := exists_maximizing_direction c
  rw [hw]
  exact hm z hz

theorem amplitude_nonneg (c : (Cubic d)) : 0 ≤ amplitude c := by
  simpa [directionProfile_apply,K] using directionProfile_le_amplitude
    (z := (0:(Space d))) (mem_closedBall_self zero_le_one) c

theorem amplitude_eq_zero_iff (c : (Cubic d)) : amplitude c=0 ↔ c=0 := by
  constructor
  · intro ha
    have hub (z : (Space d)) (hz : ‖z‖=1) : ⟪K c z z,z⟫_ℝ ≤ 0 := by
      rw [← ha,← directionProfile_apply]
      exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c
    have hz (z : (Space d)) : K c z z=0 := by
      apply norm_le_zero_iff.mp
      simpa using cubic_diagonal_norm_bound c 0 le_rfl hub z
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h := hz (u+v)
    simp only [K_add_left,K_add_right,hz u,hz v,K_symm c v u,zero_add,add_zero] at h
    change K c u v=0
    simpa using (show (2:ℝ) • K c u v=0 by simpa [two_smul] using h)
  · rintro rfl
    obtain ⟨z,_,he,_⟩ := exists_maximizing_direction (0:(Cubic d))
    simpa [directionProfile_apply,K] using he

theorem exists_unit_max_of_pos {c : (Cubic d)} (ha : 0 < amplitude c) :
    ∃ e : (Space d), ‖e‖=1 ∧ directionProfile e c=amplitude c := by
  obtain ⟨w,hw,he,_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hw₀ : w≠0 := by
    rintro rfl
    simp [directionProfile_apply,K] at he
    linarith
  let e := ‖w‖⁻¹ • w
  have hpos := norm_pos_iff.mpr hw₀
  have hen : ‖e‖=1 := by simp [e,norm_smul,hpos.ne']
  have hre : ‖w‖ • e=w := by simp [e,smul_smul,hpos.ne']
  have hsc : directionProfile w c=‖w‖^3 * directionProfile e c := by
    conv_lhs => rw [← hre,directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right]
    rw [directionProfile_apply]
    ring
  have hle := directionProfile_le_amplitude (z := e) (by simp [mem_closedBall,dist_zero_right,hen]) c
  have hge : 1 ≤ ‖w‖^3 := by
    apply le_of_mul_le_mul_right (a := amplitude c) _ ha
    calc
      1*amplitude c = ‖w‖^3*directionProfile e c := by rw [one_mul,← hsc,← he]
      _ ≤ ‖w‖^3*amplitude c := mul_le_mul_of_nonneg_left hle (by positivity)
  have hone : ‖w‖=1 := by
    by_contra hn
    exact (not_lt_of_ge hge) (pow_lt_one₀ hpos.le (lt_of_le_of_ne hw₁ hn) (by decide))
  exact ⟨w,hone,he.symm⟩

theorem amplitude_eq_of_unit_max {c : (Cubic d)} {z : (Space d)} (hz : ‖z‖=1) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ w : (Space d), ‖w‖=1 → ⟪K c w w,w⟫_ℝ ≤ a) (he : ⟪K c z z,z⟫_ℝ =a) :
    amplitude c=a := by
  obtain ⟨w,hw,hw',_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hnorm := cubic_diagonal_norm_bound c a ha hm w
  apply le_antisymm
  · rw [hw',directionProfile_apply]
    calc
      _ ≤ ‖K c w w‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖w‖^2) * ‖w‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ a := by
        have hpow : ‖w‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw₁
        nlinarith only [mul_le_mul_of_nonneg_left hpow ha]
  · rw [← he,← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c

def StationaryMaximum (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∃ z ∈ closedBall (0:(Space d)) 1, directionProfile z (C p)=amplitude (C p) ∧
    ∀ l : (Space d), directionProfile z (fderiv ℝ C p l)=0

theorem stationaryMaximum_of_amplitude_zero {C : (Space d) → (Cubic d)} {p : (Space d)} (ha : amplitude (C p)=0) :
    StationaryMaximum C p := by
  refine ⟨0,mem_closedBall_self zero_le_one,?_,?_⟩ <;> simp [ha,directionProfile_apply,K]

private theorem closed_exists_direction {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [CompactSpace B] (f g : X × B → ℝ) (w : I → X × B → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hw : ∀ l, Continuous (w l)) :
    IsClosed {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} := by
  let active := {q : X × B | f q=g q}
  let still := ⋂ l : I, {q : X × B | w l q=0}
  have h₀ : IsClosed active := isClosed_eq hf hg
  have h₁ : IsClosed still := isClosed_iInter fun l ↦ isClosed_eq (hw l) continuous_const
  have heq : {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} =
      Prod.fst '' (active ∩ still) := by
    ext x
    constructor
    · rintro ⟨z,hz,hs⟩
      exact ⟨(x,z),⟨hz,mem_iInter.mpr hs⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨hz,hs⟩,rfl⟩
      change (x,z) ∈ (⋂ l : I, {q : X × B | w l q=0}) at hs
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hs
      exact ⟨z,hz,hs⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (h₀.inter h₁)

private theorem continuous_applied_profile {X : Type*} [TopologicalSpace X]
    {F : X → (Cubic d)} {Z : X → (Space d)} (hf : Continuous F) (hz : Continuous Z) :
    Continuous (fun x ↦ directionProfile (Z x) (F x)) := by
  let u : (Cubic d) × (Space d) → ℝ := fun p ↦ directionProfile p.2 p.1
  let v : X → (Cubic d) × (Space d) := fun x ↦ (F x,Z x)
  have hu : Continuous u := continuous_directionProfile (d := d)
  have hv : Continuous v := hf.prodMk hz
  exact Continuous.comp (g := u) (f := v) hu hv

theorem isClosed_stationaryMaximum {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) : IsClosed {p : Ω | StationaryMaximum C p} := by
  let B := closedBall (0:(Space d)) 1
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:(Space d)) 1)
  let f := fun q : Ω × B ↦ C (q.1 : (Space d))
  let j := fun q : Ω × B ↦ fderiv ℝ C (q.1 : (Space d))
  let z := fun q : Ω × B ↦ (q.2 : (Space d))
  have hf : Continuous f := hC.continuousOn.domRestrict.comp continuous_fst
  have hz : Continuous z := continuous_subtype_val.comp continuous_snd
  have hj₀ : ContinuousOn (fderiv ℝ C) Ω := fun p hp ↦
    ((hC.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hj : Continuous j := hj₀.domRestrict.comp continuous_fst
  have hw (l : (Space d)) : Continuous (fun q : Ω × B ↦ directionProfile (z q) (j q l)) := by
    apply continuous_applied_profile (d := d) _ hz
    exact hj.clm_apply (continuous_const (y := l))
  have h := closed_exists_direction (fun q ↦ directionProfile (z q) (f q))
    (fun q ↦ amplitude (f q)) (fun l q ↦ directionProfile (z q) (j q l))
    (continuous_applied_profile (d := d) hf hz) ((continuous_amplitude (d := d)).comp hf) hw
  convert h using 1
  apply Set.ext
  intro p
  constructor
  · rintro ⟨v,hv,hm,hs⟩
    exact ⟨⟨v,hv⟩,hm,hs⟩
  · rintro ⟨v,hm,hs⟩
    exact ⟨v,v.property,hm,hs⟩

theorem amplitude_constant_of_dense_stationaryMaximum {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hd : Dense {p : Ω | StationaryMaximum C p}) :
    ∃ a : ℝ, ∀ p ∈ Ω, amplitude (C p)=a := by
  have hall := (isClosed_stationaryMaximum hΩ hC).closure_eq.symm.trans hd.closure_eq
  apply constant_of_stationary_supports hΩ hc (continuous_amplitude.comp_continuousOn hC.continuousOn)
  intro p hp
  obtain ⟨z,hz,he,hs⟩ : StationaryMaximum C p := by
    change (⟨p,hp⟩ : Ω) ∈ {q : Ω | StationaryMaximum C q}
    rw [hall]
    trivial
  refine ⟨fun q ↦ directionProfile z (C q),?_,he,fun q _ ↦ directionProfile_le_amplitude hz (C q)⟩
  have h := (directionProfile z).hasFDerivAt.comp p
    ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have heq : (directionProfile z).comp (fderiv ℝ C p)=0 := ContinuousLinearMap.ext hs
  rwa [heq] at h

end EuclideanMidpointRigidity

end
end

section

open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem smooth_implicit_patch {f : E × F → G} {O : Set (E × F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hinv : ∀ v ∈ O, (fderiv ℝ f v ∘L .inr ℝ E F).IsInvertible)
    {u : E × F} (hu : u ∈ O) :
    ∃ (V : Set E) (D : Set (E × F)) (s : E → F), IsOpen V ∧ IsOpen D ∧ u ∈ D ∧
      ContDiffOn ℝ ∞ s V ∧ (∀ x ∈ V, f (x,s x)=f u) ∧
      ∀ y ∈ D, y.1 ∈ V ∧ (f y=f u → s y.1=y.2) := by
  have hc := hf.contDiffAt (hO.mem_nhds hu)
  have h₁ : (∞ : ℕ∞ω)≠0 := by decide
  let s := hc.implicitFunction h₁ (hinv u hu)
  have hs : s u.1=u.2 := hc.implicitFunction_apply_self h₁ _
  have hsc : ContDiffAt ℝ ∞ s u.1 := hc.contDiffAt_implicitFunction h₁ _
  have hgraph : Tendsto (fun x ↦ (x,s x)) (𝓝 u.1) (𝓝 u) := by
    simpa only [id_eq,hs,Prod.mk.eta] using (tendsto_id (x := 𝓝 u.1)).prodMk_nhds hsc.continuousAt
  obtain ⟨D,hD,hDo,huD⟩ := mem_nhds_iff.mp (hc.eventually_apply_eq_iff_implicitFunction h₁ (hinv u hu))
  have hnear : ∀ᶠ x in 𝓝 u.1, (x,s x) ∈ O ∩ D ∧ f (x,s x)=f u :=
    (hgraph.eventually ((hO.inter hDo).mem_nhds ⟨hu,huD⟩)).and
      (hc.eventually_apply_implicitFunction h₁ (hinv u hu))
  obtain ⟨V,hV,hVo,huV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V,D ∩ Prod.fst ⁻¹' V,s,hVo,hDo.inter (hVo.preimage continuous_fst),⟨huD,huV⟩,?_,
    fun x hx ↦ (hV hx).2,?_⟩
  · intro x hx
    let v := (x,s x)
    have hvO : v ∈ O := (hV hx).1.1
    have hvD : v ∈ D := (hV hx).1.2
    have hcv := hf.contDiffAt (hO.mem_nhds hvO)
    let g := hcv.implicitFunction h₁ (hinv v hvO)
    have hgs : g x=s x := hcv.implicitFunction_apply_self h₁ _
    have hgc : ContDiffAt ℝ ∞ g x := hcv.contDiffAt_implicitFunction h₁ _
    have ht : Tendsto (fun y ↦ (y,g y)) (𝓝 x) (𝓝 v) := by
      simpa only [id_eq,hgs,v] using (tendsto_id (x := 𝓝 x)).prodMk_nhds hgc.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply hgc.congr_of_eventuallyEq
    filter_upwards [ht.eventually (hDo.mem_nhds hvD),
      hcv.eventually_apply_implicitFunction h₁ (hinv v hvO)] with y hy he
    exact (hD hy).mp (he.trans (hV hx).2)
  · intro y hy
    exact ⟨hy.2,(hD hy.1).mp⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_spatial_inverse {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) (hinv : (fderiv ℝ f p).IsInvertible) :
    ∃ (V : Set F) (r : F → E), IsOpen V ∧ f p ∈ V ∧ r (f p)=p ∧ ContDiffOn ℝ ∞ r V ∧
      ∀ q ∈ V, r q ∈ W ∧ f (r q)=q ∧ (fderiv ℝ f (r q)).IsInvertible := by
  let W' := W ∩ fderiv ℝ f ⁻¹' {T : E →L[ℝ] F | T.IsInvertible}
  have hW' : IsOpen W' := (hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearEquiv.isOpen
  let O := (univ : Set F) ×ˢ W'
  have hO : IsOpen O := isOpen_univ.prod hW'
  let G := fun v : F × E ↦ f v.2-v.1
  have hmaps : MapsTo (Prod.snd : F × E → E) O W := fun v hv ↦ hv.2.1
  have hg : ContDiffOn ℝ ∞ G O :=
    (hf.comp contDiffOn_snd hmaps).sub contDiffOn_fst
  have hreg (v : F × E) (hv : v ∈ O) : (fderiv ℝ G v ∘L .inr ℝ F E).IsInvertible := by
    have hcomp := ((hg.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.comp
      v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((hf.contDiffAt (hW.mem_nhds hv.2.1)).differentiableAt (by simp)).hasFDerivAt.sub_const v.1
    have he : fderiv ℝ G v ∘L .inr ℝ F E=fderiv ℝ f v.2 := hcomp.unique hd
    exact he ▸ hv.2.2
  have hbase : (f p,p) ∈ O := ⟨trivial,hp,hinv⟩
  obtain ⟨V,D,r,hV,_,hD,hr,hsol,hgraph⟩ := smooth_implicit_patch hO hg hreg hbase
  obtain ⟨hpV,hrp⟩ := hgraph (f p,p) hD
  have he : r (f p)=p := hrp rfl
  let U := V ∩ r ⁻¹' W'
  have hU : IsOpen U := hr.continuousOn.isOpen_inter_preimage hV hW'
  refine ⟨U,r,hU,⟨hpV,by change r (f p) ∈ W'; rw [he]; exact hbase.2⟩,he,hr.mono inter_subset_left,?_⟩
  intro q hq
  refine ⟨hq.2.1,?_,hq.2.2⟩
  have h := hsol q hq.1
  change f (r q)-q=f p-f p at h
  exact sub_eq_zero.mp (h.trans (sub_self _))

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

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Term.value (m : Term) (f : Tree → V) (t : ℝ) : V :=
  ((m.coeff:ℝ)*t^m.power) • f m.tree

def value (p : TimePolynomial) (f : Tree → V) (t : ℝ) : V :=
  (p.map (fun m ↦ m.value f t)).sum

theorem value_scale (s : ℚ) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (scale s p) f t = (s:ℝ) • value p f t := by
  induction p with
  | nil => simp [scale,value]
  | cons m ms ih =>
    change ({m with coeff := s*m.coeff}:Term).value f t + value (scale s ms) f t =
      (s:ℝ) • (m.value f t + value ms f t)
    simp [Term.value, ih, smul_add, smul_smul, mul_assoc]

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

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

theorem listForm_replicate (D : Derivatives d) (n : ℕ) (v : (Space d)) :
    listForm D (List.replicate n v) = D n (fun _ ↦ v) := by
  have hv : (List.replicate n v).get = fun _ ↦ v := by
    funext i
    simp
  rw [listForm, hv, symmetricPart_diagonal]
  exact congrArg (fun k ↦ D k (fun _ ↦ v)) (List.length_replicate (n := n) (a := v))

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

theorem field_nil (C : (Space d) → (Cubic d)) (p : (Space d)) : listForm (fieldDerivatives C p) [] = C p := by
  simpa only [List.replicate_zero,fieldDerivatives,iteratedFDeriv_zero_apply] using
    listForm_replicate (fieldDerivatives C p) 0 (0:(Space d))

theorem field_single (C : (Space d) → (Cubic d)) (p u : (Space d)) :
    listForm (fieldDerivatives C p) [u] = fderiv ℝ C p u := by
  simpa only [List.replicate_one,fieldDerivatives,iteratedFDeriv_one_apply] using
    listForm_replicate (fieldDerivatives C p) 1 u

theorem critical_affine_sixth (C : (Space d) → (Cubic d)) (p e : (Space d)) (a : ℝ)
    (he : K (C p) e e = a • e) (hE : obstruction (C p) (fderiv ℝ C p) e=0) :
    (360:ℝ) • value affineSixth (Tree.realize (fieldDerivatives C p) e) 0 =
      a^3 • K (fderiv ℝ C p e) e e := by
  let U := K (fderiv ℝ C p e) e e
  have hj : K (fderiv ℝ C p e) e e=U := rfl
  have hB : K (C p) e U = (-a/2) • U := by
    have hu := critical_axis_eigenrelation he hE
    change (2:ℝ) • K (C p) e U + a • U = 0 at hu
    linear_combination (norm := module) (1/2:ℝ) • hu
  rw [affineSixth,value_scale,value_literal]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tree.realize,field_nil,
    field_single,K_smul_left,K_smul_right,map_smul,K_smul_coeff,he,hj,hB]
  push_cast
  module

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

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem mixed_eq_of_diagonal
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : U →L[ℝ] U →L[ℝ] V) (u v : U) (m : V)
    (symm_uv : H v u = H u v)
    (diag : (H u u + m) + (m + H v v) = H (u+v) (u+v)) :
    m = H u v := by
  have split := congrArg (fun A : U →L[ℝ] V ↦ A (u+v)) (H.map_add u v)
  have h := diag.trans split
  change (H u u + m) + (m + H v v) = H u (u+v) + H v (u+v) at h
  rw [(H u).map_add u v, (H v).map_add u v, symm_uv] at h
  linear_combination (norm := module) (1/2 : ℝ) • h

theorem field_pair (C : (Space d) → (Cubic d)) (p : (Space d)) (hC : ContDiffAt ℝ ∞ C p) (u v : (Space d)) :
    listForm (fieldDerivatives C p) [u,v] = fderiv ℝ (fderiv ℝ C) p u v := by
  let D := fieldDerivatives C p
  let H := fderiv ℝ (fderiv ℝ C) p
  have hd (x : (Space d)) : listForm D [x,x] = H x x := by
    change listForm D (List.replicate 2 x) = _
    rw [listForm_replicate]
    exact iteratedFDeriv_two_apply C p (fun _ ↦ x)
  have h₁ : listForm D [u+v,u+v] = listForm D [u,u+v]+listForm D [v,u+v] :=
    listForm_middle_add D [] [u+v] u v
  have h₂ (x : (Space d)) : listForm D [x,u+v] = listForm D [x,u]+listForm D [x,v] :=
    listForm_middle_add D [x] [] u v
  have hswap : listForm D [v,u] = listForm D [u,v] := listForm_perm D (List.Perm.swap u v [])
  have hsym : H v u=H u v := (hC.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) v u
  have h := hd (u+v)
  rw [h₁,h₂,h₂,hswap,hd u,hd v] at h
  exact mixed_eq_of_diagonal H u v (listForm D [u,v]) hsym h

theorem field_triple_diagonal (C : (Space d) → (Cubic d)) (p e : (Space d)) :
    listForm (fieldDerivatives C p) [e,e,e] = fderiv ℝ (fderiv ℝ (fderiv ℝ C)) p e e e := by
  change listForm (fieldDerivatives C p) (List.replicate 3 e) = _
  rw [listForm_replicate]
  change iteratedFDeriv ℝ (2+1) C p (fun _ ↦ e) = _
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply]
  rfl

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathApply : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let ev := fun (a : C(I,E →L[ℝ] F)) (h : C(I,E)) ↦
    (⟨fun i ↦ a i (h i),a.continuous.clm_apply h.continuous⟩ : C(I,F))
  let B := LinearMap.mk₂ ℝ ev (by intros; ext; rfl) (by intros; ext; rfl)
    (by intro a h k; ext i; exact (a i).map_add _ _) (by intro r a h; ext i; exact (a i).map_smul r _)
  refine LinearMap.mkContinuous₂ (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 ?_
  intro a h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  change ‖a i (h i)‖ ≤ _
  rw [one_mul]
  exact ((a i).le_opNorm (h i)).trans (mul_le_mul (a.norm_coe_le_norm i) (h.norm_coe_le_norm i)
    (norm_nonneg (h i)) (norm_nonneg a))

theorem postcomp_hasFDerivAt {f : E → F} (hf : ContDiff ℝ 1 f) (g : C(I,E)) :
    HasFDerivAt (ContinuousMap.comp (⟨f,hf.continuous⟩ : C(E,F)))
      (pathApply ((⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F)).comp g)) g := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩
  let A : C(I,E) → C(I,E →L[ℝ] F) := ContinuousMap.comp D
  have ha : Continuous A := ContinuousMap.continuous_postcomp D
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := (Metric.continuousAt_iff (f := A) (a := g)).mp ha.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(I,E)) hδ] with h hh
  have hh' : ‖h‖<δ := by simpa [Metric.mem_ball,dist_zero_right] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro i
  let q := fun s : ℝ ↦ g i+s • h i
  let R := fun s : ℝ ↦ f (q s)-s • (fderiv ℝ f (g i) (h i))
  let R' := fun s : ℝ ↦ (fderiv ℝ f (q s)-fderiv ℝ f (g i)) (h i)
  have hd (s : ℝ) : HasDerivAt R (R' s) s := by
    have hq : HasDerivAt q (h i) s := by simpa [q] using ((hasDerivAt_id s).smul_const (h i)).const_add (g i)
    have h₁ := ((hf.differentiable (by decide) (q s)).hasFDerivAt.comp_hasDerivAt s hq)
    have h₂ := (hasDerivAt_id s).smul_const (fderiv ℝ f (g i) (h i))
    simpa [R,R',Function.comp_def] using h₁.fun_sub h₂
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖R' s‖≤ε*‖h‖ := by
    have hgs : dist (g+s • h) g<δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2.le).trans_lt hh'
    have hclose := hnear hgs
    have hpoint := (ContinuousMap.dist_apply_le_dist (f := A (g+s • h)) (g := A g) i).trans hclose.le
    change dist (fderiv ℝ f (q s)) (fderiv ℝ f (g i)) ≤ ε at hpoint
    have hnorm : ‖fderiv ℝ f (q s)-fderiv ℝ f (g i)‖≤ε := by
      rwa [dist_eq_norm (fderiv ℝ f (q s)) (fderiv ℝ f (g i))] at hpoint
    exact ((fderiv ℝ f (q s)-fderiv ℝ f (g i)).le_opNorm _).trans
      (mul_le_mul hnorm (h.norm_coe_le_norm i) (norm_nonneg _) hε.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ ↦ (hd s).hasDerivWithinAt) hb
  change ‖f (g i+h i)-f (g i)-fderiv ℝ f (g i) (h i)‖≤ε*‖h‖
  simpa [R,q,sub_sub_sub_comm,sub_right_comm] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem postcomp_contDiff_nat (n : ℕ) (f : C(E,F)) (hf : ContDiff ℝ n (f : E → F)) :
    ContDiff ℝ n (f.comp : C(I,E) → C(I,F)) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp f)
  | succ n ih =>
    have hs : ContDiff ℝ ((n:ℕ∞ω)+1) (f : E → F) := hf
    obtain ⟨hfd,_,hDs⟩ := contDiff_succ_iff_fderiv.mp hs
    have h₁ : ContDiff ℝ 1 (f : E → F) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hDs.continuous⟩
    let A := fun g : C(I,E) ↦ pathApply (D.comp g)
    have he (g : C(I,E)) : HasFDerivAt f.comp (A g) g := postcomp_hasFDerivAt h₁ g
    have heq : fderiv ℝ (f.comp : C(I,E) → C(I,F))=A := funext (fun g ↦ (he g).fderiv)
    change ContDiff ℝ ((n:ℕ∞ω)+1) (f.comp : C(I,E) → C(I,F))
    apply (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (n:ℕ∞ω)) (f := (f.comp : C(I,E) → C(I,F)))).mpr
    refine ⟨fun g ↦ (he g).differentiableAt,by simp,?_⟩
    rw [heq]
    exact (pathApply (I := I) (E := E) (F := F)).contDiff.comp (ih D hDs)

theorem postcomp_contDiff (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) :
    ContDiff ℝ ∞ (f.comp : C(I,E) → C(I,F)) :=
  contDiff_infty.mpr fun n ↦ postcomp_contDiff_nat n f (contDiff_infty.mp hf n)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_smooth_representative {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨b,hb,_,hs,_,hb₀⟩ := exists_contDiff_tsupport_subset (n := (⊤:ℕ∞)) (hW.mem_nhds hp)
  let k := fun x ↦ Real.smoothTransition (2*b x)
  have hk : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (contDiff_const.mul hs)
  refine ⟨fun x ↦ k x • f x,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hk.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hx))
    · have hnb : x ∉ tsupport b := fun h ↦ hx (hb h)
      apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnb] with y hy
      simp [k,show b y=0 from hy,Real.smoothTransition.zero]
  · have htwo : Continuous (fun x ↦ (2:ℝ)*b x) := continuous_const.mul hs.continuous
    have hnear : ∀ᶠ x in 𝓝 p, 1<2*b x :=
      htwo.continuousAt (Ioi_mem_nhds (show 1<2*b p by rw [hb₀]; norm_num))
    filter_upwards [hnear] with x hx
    simp [k,Real.smoothTransition.one_of_one_le hx.le]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem obstruction_smul_coeff (s : ℝ) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (w : (Space d)) :
    obstruction (s • c) J w=s • obstruction c J w := by
  simp only [obstruction,K_smul_coeff,map_smul,K_smul_right]
  module

theorem eigen_section_derivative {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e f : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) {p : (Space d)} (hp : p ∈ Ω)
    (hf : DifferentiableAt ℝ f p) {b : ℝ}
    (heig : ∀ᶠ q in 𝓝 p, K (C q) (e q) (f q)=(b*sectionValue C e q) • f q) (l : (Space d)) :
    K (fderiv ℝ C p l) (e p) (f p)+K (C p) (fderiv ℝ e p l) (f p)+
      K (C p) (e p) (fderiv ℝ f p l)=
      (b*sectionValue C e p) • fderiv ℝ f p l+(b*fderiv ℝ (sectionValue C e) p l) • f p := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have df := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dA := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dl := hasDerivAt_K dC de df
  have dr := (dA.const_mul b).smul df
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), K (C (line t)) (e (line t)) (f (line t))=
      (b*sectionValue C e (line t)) • f (line t) :=
    hd.continuousAt (h₀ ▸ heig)
  simpa only [Function.comp_apply,h₀] using dl.unique (dr.congr_of_eventuallyEq hn)

theorem eigen_section_tangent {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e f : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ q ∈ Ω, ‖e q‖=1) {p : (Space d)} (hp : p ∈ Ω)
    (hc : K (C p) (e p) (e p)=sectionValue C e p • e p) (ha : sectionValue C e p≠0)
    (hf : DifferentiableAt ℝ f p) {b : ℝ}
    (heig : ∀ᶠ q in 𝓝 p, K (C q) (e q) (f q)=(b*sectionValue C e q) • f q) :
    ⟪K (fderiv ℝ C p (e p)) (e p) (f p),f p⟫_ℝ =
      -⟪K (C p) (fderiv ℝ e p (e p)) (f p),f p⟫_ℝ := by
  have hv := eigen_section_derivative hΩ hC he hp hf heig (e p)
  rw [critical_section_value_along_axis hΩ hC he hm hunit hp ha hc] at hv
  have h := congrArg (fun w : (Space d) ↦ ⟪w,f p⟫_ℝ) hv
  simp only [mul_zero,zero_smul,add_zero,inner_add_left,
    real_inner_smul_left,K_selfAdjoint (C p) (e p) (fderiv ℝ f p (e p)) (f p),
    heig.self_of_nhds,real_inner_smul_right] at h
  linarith only [h]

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

theorem MidpointJetEquations.mono {Ω V : Set (Space d)} {C : Space d → Cubic d}
    (h : MidpointJetEquations Ω C) (hV : V ⊆ Ω) : MidpointJetEquations V C :=
  ⟨fun _ hp ↦ h.quartic (hV hp),fun _ hp ↦ h.sixth (hV hp)⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem second_prolongation_of_quartic {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ C Ω) (hm : QuarticOn Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (l z : (Space d)) :
    let J := fderiv ℝ C
    let H := fderiv ℝ J
    let T := fderiv ℝ H
    obstruction (C p) (T p l l) z + (2:ℝ) • obstruction (J p l) (H p l) z +
      obstruction (H p l l) (J p) z = 0 := by
  let J := fderiv ℝ C
  let H := fderiv ℝ J
  let T := fderiv ℝ H
  let line := fun t : ℝ ↦ p+t • l
  have hline : HasDerivAt line l 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have h₀ : line 0=p := by simp [line]
  have hC := smooth.contDiffAt (hΩ.mem_nhds hp)
  have hJ : ContDiffAt ℝ 2 J p := hC.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have hH : ContDiffAt ℝ 1 H p := hJ.fderiv_right (by norm_num)
  have hc := (hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h₀.symm
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h₀.symm
  have hh := (hH.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h₀.symm
  letI : AddZeroClass (Cubic d) :=
    (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid.toAddZeroClass
  have hjl : HasDerivAt (fun t ↦ J (line t) l) (H p l l) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using hj.clm_apply (hasDerivAt_const 0 l)
  have hhl : HasDerivAt (fun t ↦ H (line t) l) (T p l l) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using hh.clm_apply (hasDerivAt_const 0 l)
  have hd := (hasDerivAt_obstruction hc hhl z).fun_add (hasDerivAt_obstruction hjl hj z)
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hline.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hz : HasDerivAt (fun t ↦ obstruction (C (line t)) (H (line t) l) z+
      obstruction (J (line t) l) (J (line t)) z) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq
      (hnear.mono fun t ht ↦ prolongation_of_quartic hΩ (smooth.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm ht l z)
  have heq := hd.unique hz
  simp only [Function.comp_apply,h₀] at heq
  change obstruction (C p) (T p l l) z + (2:ℝ) • obstruction (J p l) (H p l) z +
    obstruction (H p l l) (J p) z = 0
  linear_combination (norm := module) heq

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
private theorem higher_sixth_at_axis (C : (Space d) → (Cubic d)) (p e : (Space d)) (a : ℝ)
    (hc : ContDiffAt ℝ ∞ C p) (he : K (C p) e e=a • e) :
    let J := fderiv ℝ C p
    let H := fderiv ℝ (fderiv ℝ C) p
    let T := fderiv ℝ (fderiv ℝ (fderiv ℝ C)) p
    let U := K (J e) e e
    let V := K (H e e) e e
    let W := K (T e e e) e e
    (360:ℝ) • value higherSixth (Tree.realize (fieldDerivatives C p) e) 0 =
      (4:ℝ) • K (C p) e W - (8:ℝ) • K (J e) e V + (14:ℝ) • K (J V) e e -
      (2:ℝ) • K (H e e) e U + (6:ℝ) • K (H e U) e e + a • W := by
  let D := fieldDerivatives C p
  have hsp : listForm D [e,e,a • e] = a • listForm D [e,e,e] := listForm_middle_smul D [e,e] [] a e
  dsimp only [D] at hsp
  dsimp only
  rw [higherSixth,value_literal]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tree.realize,field_nil,
    field_single,field_pair C p hc,field_triple_diagonal,he,hsp,K_smul_coeff,K_smul_right]
  push_cast
  module

theorem critical_sixth_vector {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ C Ω) (hm : MidpointJetEquations Ω C) {p : (Space d)} (hp : p ∈ Ω)
    (e : (Space d)) (a : ℝ) (he : K (C p) e e=a • e) :
    let J := fderiv ℝ C p
    let H := fderiv ℝ (fderiv ℝ C) p
    let T := fderiv ℝ (fderiv ℝ (fderiv ℝ C)) p
    let U := K (J e) e e
    let V := K (H e e) e e
    let W := K (T e e e) e e
    a • W = a^3 • U + (4:ℝ) • K (J V) e e - (8:ℝ) • K (J e) e V +
      (10:ℝ) • K (H e e) e U - (14:ℝ) • K (H e U) e e := by
  have h₄ := hm.quartic hp e
  have h₆ := hm.sixth hp e
  have hA := critical_affine_sixth C p e a he h₄
  have hR := higher_sixth_at_axis C p e a (smooth.contDiffAt (hΩ.mem_nhds hp)) he
  have h₂ := second_prolongation_of_quartic hΩ smooth hm.quartic hp e e
  dsimp only at h₆ h₂ hR ⊢
  simp only [obstruction,he,map_smul,K_smul_coeff,K_smul_right,← Nat.cast_smul_eq_nsmul ℝ] at h₂
  push_cast at h₂
  linear_combination (norm := module) hA + hR - (360:ℝ) • h₆ + (2:ℝ) • h₂

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem last_slot (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c e v,e⟫_ℝ =⟪K c e e,v⟫_ℝ := by rw [K_selfAdjoint,real_inner_comm]

theorem first_prolongation_scalar {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ 2 C Ω) (hm : QuarticOn Ω C) {p : (Space d)} (hp : p ∈ Ω)
    (a : ℝ) (e l : (Space d)) (he : K (C p) e e=a • e) :
    let J := fderiv ℝ C p
    let H := fderiv ℝ (fderiv ℝ C) p
    let U := K (J e) e e
    let R := K (J l) e e
    3*a*⟪K (H l e) e e,e⟫_ℝ + 5*⟪K (J R) e e,e⟫_ℝ - 2*⟪R,U⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ) (prolongation_of_quartic hΩ hC hm hp l e)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_zero_left,contract_obstruction,he,map_smul,K_smul_coeff,
    real_inner_smul_left] at h
  rw [show ⟪e,K (fderiv ℝ (fderiv ℝ C) p l e) e e⟫_ℝ =
    ⟪K (fderiv ℝ (fderiv ℝ C) p l e) e e,e⟫_ℝ from real_inner_comm _ _] at h
  linarith only [h]

theorem critical_sixth_scalar {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hm : MidpointJetEquations Ω C) {p : (Space d)} (hp : p ∈ Ω)
    {a : ℝ} (ha : a≠0) (e : (Space d)) (he : K (C p) e e=a • e) :
    let J := fderiv ℝ C p
    let H := fderiv ℝ (fderiv ℝ C) p
    let U := K (J e) e e
    let V := K (H e e) e e
    17*⟪K (J V) e e,e⟫_ℝ = 32*⟪K (H e U) e e,e⟫_ℝ := by
  let J := fderiv ℝ C p
  let H := fderiv ℝ (fderiv ℝ C) p
  let T := fderiv ℝ (fderiv ℝ (fderiv ℝ C)) p
  let U := K (J e) e e
  let V := K (H e e) e e
  let W := K (T e e e) e e
  have hU : ⟪U,e⟫_ℝ =0 := critical_axial_orthogonal ha he
    (hm.quartic hp e)
  have h₆ := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ) (critical_sixth_vector hΩ hC hm hp e a he)
  change ⟪a • W,e⟫_ℝ =⟪a^3 • U + (4:ℝ) • K (J V) e e - (8:ℝ) • K (J e) e V +
    (10:ℝ) • K (H e e) e U - (14:ℝ) • K (H e U) e e,e⟫_ℝ at h₆
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,hU,mul_zero,zero_add,
    last_slot (J e) e V,last_slot (H e e) e U] at h₆
  have h₂ := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ)
    (second_prolongation_of_quartic hΩ hC hm.quartic hp e e)
  change ⟪obstruction (C p) (T e e) e + (2:ℝ) • obstruction (J e) (H e) e +
    obstruction (H e e) J e,e⟫_ℝ =⟪0,e⟫_ℝ at h₂
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left,contract_obstruction,he,
    map_smul,K_smul_coeff] at h₂
  change 5*(a*⟪W,e⟫_ℝ)-2*(a*⟪e,W⟫_ℝ) +
    2*(5*⟪K (H e U) e e,e⟫_ℝ -2*⟪U,V⟫_ℝ) +
    (5*⟪K (J V) e e,e⟫_ℝ -2*⟪V,U⟫_ℝ)=0 at h₂
  rw [show ⟪e,W⟫_ℝ =⟪W,e⟫_ℝ from real_inner_comm _ _,
    show ⟪V,U⟫_ℝ =⟪U,V⟫_ℝ from real_inner_comm _ _] at h₂
  change a*⟪W,e⟫_ℝ = 4*⟪K (J V) e e,e⟫_ℝ -8*⟪U,V⟫_ℝ +
    10*⟪V,U⟫_ℝ -14*⟪K (H e U) e e,e⟫_ℝ at h₆
  rw [show ⟪V,U⟫_ℝ =⟪U,V⟫_ℝ from real_inner_comm _ _] at h₆
  change 17*⟪K (J V) e e,e⟫_ℝ = 32*⟪K (H e U) e e,e⟫_ℝ
  linarith only [h₆,h₂]

end EuclideanMidpointRigidity
end
end

section

open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem critical_axis_resonances {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e g : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0)
    (hg : ∀ v, ⟪K (J v) e e,e⟫_ℝ = ⟪g,v⟫_ℝ) :
    let U := K (J e) e e
    let V := g - (13/7 : ℝ) • U
    K c e U = (-a/2) • U ∧ K c e V = (a/5) • V := by
  let U := K (J e) e e
  have hu := critical_axis_eigenrelation he (hE e)
  change (2:ℝ) • K c e U + a • U = 0 at hu
  have hU : K c e U = (-a/2) • U := by
    linear_combination (norm := module) (1/2:ℝ) • hu
  refine ⟨hU,?_⟩
  change K c e (g-(13/7:ℝ) • U) = (a/5) • (g-(13/7:ℝ) • U)
  apply ext_inner_right ℝ
  intro v
  have ht := critical_axis_test_relation he hE v
  dsimp only at ht
  rw [hg, hg] at ht
  have hB : ⟪K c e v,U⟫_ℝ = (-a/2)*⟪U,v⟫_ℝ := by
    rw [K_selfAdjoint, hU, real_inner_smul_right, real_inner_comm U v]
  change 11*a*⟪U,v⟫_ℝ - 4*⟪K c e v,U⟫_ℝ + 10*⟪g,K c e v⟫_ℝ - 2*a*⟪g,v⟫_ℝ = 0 at ht
  rw [hB, ← K_selfAdjoint c e g v] at ht
  simp only [sub_eq_add_neg, K_add_right, K_neg_right, K_smul_right, hU,
    inner_add_left, inner_neg_left, real_inner_smul_left]
  linarith only [ht]

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem critical_gradient_product {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {z g : (Space d)} {a : ℝ}
    (hc : K c z z=a • z) (h₄ : ∀ v, obstruction c J v=0)
    (hg : ∀ l, ⟪K (J l) z z,z⟫_ℝ =⟪g,l⟫_ℝ) :
    K c z g=(a/5) • g-(13*a/10) • K (J z) z z := by
  obtain ⟨hU,hV⟩ := critical_axis_resonances hc h₄ hg
  simp only [sub_eq_add_neg,K_add_right,K_neg_right,K_smul_right,smul_add,smul_neg,smul_smul,hU] at hV
  linear_combination (norm := module) hV

theorem section_axial_hessian {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    (ha : ∀ x ∈ Ω, sectionValue C e x≠0) {p : (Space d)} (hp : p ∈ Ω) :
    let A := sectionValue C e
    let a := A p
    let z := e p
    let g := gradient A p
    let J := fderiv ℝ C p
    let U := K (J z) z z
    let r := K (J U) z z
    6*a*fderiv ℝ (fderiv ℝ A) p z U = 13*⟪U,r⟫_ℝ -10*⟪g,r⟫_ℝ := by
  let A := sectionValue C e
  let a := A p
  let z := e p
  let g := gradient A p
  let J := fderiv ℝ C p
  let U := K (J z) z z
  let r := K (J U) z z
  let q := fderiv ℝ e p U
  have hg (l : (Space d)) : ⟪K (J l) z z,z⟫_ℝ =⟪g,l⟫_ℝ :=
    (sectionValue_gradient hΩ hC he hunit hp (hc p hp) l).symm
  have h₄ := hm hp
  have hU : K (C p) z U = (-a/2) • U := (critical_axis_resonances (hc p hp) h₄ hg).1
  have hG : K (C p) z g = (a/5) • g-(13*a/10) • U := critical_gradient_product (hc p hp) h₄ hg
  have huz : ⟪U,z⟫_ℝ =0 := critical_axial_orthogonal (ha p hp) (hc p hp) (h₄ z)
  have hgz : ⟪g,z⟫_ℝ =0 := (hg z).symm.trans huz
  have hdiff : a • q-(2:ℝ) • K (C p) z q=r-(fderiv ℝ A p U) • z :=
    critical_section_differential hΩ hC he hc hp U
  have hqg := congrArg (fun w : (Space d) ↦ ⟪g,w⟫_ℝ) hdiff
  have hqu := congrArg (fun w : (Space d) ↦ ⟪U,w⟫_ℝ) hdiff
  simp only [inner_sub_right,real_inner_smul_right,huz,hgz,mul_zero,sub_zero,
    ← K_selfAdjoint (C p) z g q,← K_selfAdjoint (C p) z U q,hG,hU,inner_sub_left,
    real_inner_smul_left] at hqg hqu
  have hh := gradient_transport_along_section hΩ hC he hm hunit hc ha hp U
  change fderiv ℝ (fderiv ℝ A) p z U = -fderiv ℝ A p q at hh
  rw [← inner_gradient_left] at hh
  change 6*a*fderiv ℝ (fderiv ℝ A) p z U = 13*⟪U,r⟫_ℝ -10*⟪g,r⟫_ℝ
  rw [hh]
  change 6*a*(-⟪g,q⟫_ℝ) = _
  linarith only [hqg,hqu]

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def firstProduct (C : (Space d) → (Cubic d)) (x l u v : (Space d)) : (Space d) := K (fderiv ℝ C x l) u v

def secondProduct (C : (Space d) → (Cubic d)) (x l m u v : (Space d)) : (Space d) :=
  K (fderiv ℝ (fderiv ℝ C) x l m) u v

def thirdProduct (C : (Space d) → (Cubic d)) (x k l m u v : (Space d)) : (Space d) :=
  K (fderiv ℝ (fderiv ℝ (fderiv ℝ C)) x k l m) u v

theorem hasDerivAt_firstProduct (C : (Space d) → (Cubic d)) {t : ℝ} {x l u v : ℝ → (Space d)}
    {x' l' u' v' : (Space d)} (hc : ContDiffAt ℝ ∞ C (x t)) (hx : HasDerivAt x x' t)
    (hl : HasDerivAt l l' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ firstProduct C (x s) (l s) (u s) (v s))
      (secondProduct C (x t) x' (l t) (u t) (v t) + firstProduct C (x t) l' (u t) (v t) +
       firstProduct C (x t) (l t) u' (v t) + firstProduct C (x t) (l t) (u t) v') t := by
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) (x t) := hc.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  simpa only [firstProduct,secondProduct,Function.comp_apply,K_add_coeff] using
    hasDerivAt_K (hj.clm_apply hl) hu hv

theorem hasDerivAt_secondProduct (C : (Space d) → (Cubic d)) {t : ℝ} {x l m u v : ℝ → (Space d)}
    {x' l' m' u' v' : (Space d)} (hc : ContDiffAt ℝ ∞ C (x t)) (hx : HasDerivAt x x' t)
    (hl : HasDerivAt l l' t) (hm : HasDerivAt m m' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ secondProduct C (x s) (l s) (m s) (u s) (v s))
      (thirdProduct C (x t) x' (l t) (m t) (u t) (v t) +
       secondProduct C (x t) l' (m t) (u t) (v t) + secondProduct C (x t) (l t) m' (u t) (v t) +
       secondProduct C (x t) (l t) (m t) u' (v t) + secondProduct C (x t) (l t) (m t) (u t) v') t := by
  have hJ : ContDiffAt ℝ 2 (fderiv ℝ C) (x t) := hc.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have hH : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ C)) (x t) := hJ.fderiv_right (by norm_num)
  have hh := (hH.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  simpa only [firstProduct,secondProduct,thirdProduct,Function.comp_apply,K_add_coeff,
    ContinuousLinearMap.add_apply] using hasDerivAt_K ((hh.clm_apply hl).clm_apply hm) hu hv

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem section_jet_transport {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    (ha : ∀ x ∈ Ω, sectionValue C e x≠0) {p : (Space d)} (hp : p ∈ Ω) :
    let A := sectionValue C e
    let z := e p
    let q := fderiv ℝ e p z
    let U := firstProduct C p z z z
    let Y := secondProduct C p z z z z + firstProduct C p q z z +
      firstProduct C p z q z + firstProduct C p z z q
    7*(fderiv ℝ (fderiv ℝ A) p z U + fderiv ℝ A p Y) = 26*⟪U,Y⟫_ℝ ∧
      (2:ℝ) • (firstProduct C p z z U + K (C p) q U + K (C p) z Y) + A p • Y=0 := by
  let A := sectionValue C e
  let z := e p
  let q := fderiv ℝ e p z
  let U := fun x ↦ firstProduct C x (e x) (e x) (e x)
  let Y := secondProduct C p z z z z + firstProduct C p q z z +
    firstProduct C p z q z + firstProduct C p z z q
  let line := fun t : ℝ ↦ p+t • z
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line z 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add p
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hCp := hC.contDiffAt (hΩ.mem_nhds hp)
  have hA : ContDiffAt ℝ ∞ A p := (contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ A) p := hA.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have dC := (hCp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have de : HasDerivAt (e ∘ line) q 0 :=
    ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dU : HasDerivAt (U ∘ line) Y 0 := by
    simpa only [U,Y,z,Function.comp_def,h₀] using hasDerivAt_firstProduct C (h₀ ▸ hCp) hd de de de
  have dD := (hD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dA : HasDerivAt (A ∘ line) 0 0 := by
    have h := (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
    rwa [critical_section_value_along_axis hΩ hC he hm hunit hp (ha p hp) (hc p hp)] at h
  have hE (x : (Space d)) (hx : x ∈ Ω) := hm hx
  have hsrc (x : (Space d)) (hx : x ∈ Ω) : 7*(fderiv ℝ A x (U x))=13*⟪U x,U x⟫_ℝ := by
    rw [← inner_gradient_left,sectionValue_gradient hΩ hC he hunit hx (hc x hx)]
    exact critical_axis_source (ha x hx) (hc x hx) (hE x hx)
  have hsym : ⟪Y,U p⟫_ℝ =⟪U p,Y⟫_ℝ := real_inner_comm _ _
  have d₁ := (dD.clm_apply dU).const_mul 7
  have d₂ := (dU.inner ℝ dU).const_mul 13
  have hs := d₁.unique (d₂.congr_of_eventuallyEq (hnear.mono fun t ht ↦ hsrc (line t) ht))
  simp only [Function.comp_apply,h₀,hsym] at hs
  have d₃ := (hasDerivAt_K dC de dU).fun_const_smul (2:ℝ)
  have d₄ := dA.smul dU
  have hzero : HasDerivAt (fun t ↦ (2:ℝ) • K (C (line t)) (e (line t)) (U (line t)) +
      A (line t) • U (line t)) 0 0 := (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq
      (hnear.mono fun t ht ↦ critical_axis_eigenrelation (hc _ ht) (hE _ ht _))
  have hv := (d₃.fun_add d₄).unique hzero
  simp only [Function.comp_apply,h₀,zero_smul,add_zero,zero_add] at hv
  exact ⟨by linarith only [hs],hv⟩

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem first_jet_elimination {a gY uY hess gV gR uR gZ gK h : ℝ} (ha : a≠0)
    (hy : gY=gV+(2*a)⁻¹*gR+(2*(2*a)⁻¹)*gZ)
    (ht : 7*(hess+gY)=26*uY)
    (hv : 2*(gZ+(2*a)⁻¹*gK+(a/5*gY-13*a/10*uY))+a*gY=0)
    (hh : 6*a*hess=13*uR-10*gR) (h₆ : 17*gV=32*h)
    (h₄ : 3*a*h+5*gR-2*uR=0) :
    a*(217*uR+231*gR-918*gZ)-340*gK=0 := by
  have hys : 2*a*gY=2*a*gV+gR+2*gZ := by
    field_simp [ha] at hy
    linarith only [hy]
  have hvs : 20*a*gZ+10*gK+14*a^2*gY-26*a^2*uY=0 := by
    field_simp [ha] at hv
    linarith only [hv]
  have hmix : 42*a^2*gV+91*a*gR+162*a*gZ-91*a*uR+60*gK=0 := by
    linear_combination 6*hvs - (6*a^2)*ht - (21*a)*hys + (7*a)*hh
  linear_combination (-17/3)*hmix + (14*a^2)*h₆ + (448/3*a)*h₄

theorem gradient_sixth_equation {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : MidpointJetEquations Ω C)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    (ha : ∀ x ∈ Ω, sectionValue C e x≠0) {p : (Space d)} (hp : p ∈ Ω)
    (hstep : fderiv ℝ e p (e p)=liftStep (sectionValue C e p) (fderiv ℝ C p) (e p)) :
    let a := sectionValue C e p
    let g := gradient (sectionValue C e) p
    let z := e p
    let J := fderiv ℝ C p
    let U := K (J z) z z
    let R := K (J U) z z
    let Z := K (J z) z U
    a*(217*⟪U,R⟫_ℝ +231*⟪g,R⟫_ℝ -918*⟪g,Z⟫_ℝ)-340*⟪g,K (C p) U U⟫_ℝ =0 := by
  let A := sectionValue C e
  let a := A p
  let g := gradient A p
  let z := e p
  let q := fderiv ℝ e p z
  let J := fderiv ℝ C p
  let H := fderiv ℝ (fderiv ℝ C) p
  let U := K (J z) z z
  let V := K (H z z) z z
  let R := K (J U) z z
  let Z := K (J z) z U
  let k := (2*a)⁻¹
  let Y := V+K (J q) z z+K (J z) q z+K (J z) z q
  have hq : q=k • U := hstep
  have hg (l : (Space d)) : ⟪K (J l) z z,z⟫_ℝ =⟪g,l⟫_ℝ :=
    (sectionValue_gradient hΩ hC he hunit hp (hc p hp) l).symm
  have hY : Y=V+k • R+(2*k) • Z := by
    dsimp only [Y,R,Z]
    rw [hq]
    simp only [map_smul,K_smul_coeff,K_smul_left,K_smul_right,K_symm (J z) U z]
    module
  have hy := congrArg (fun w : (Space d) ↦ ⟪g,w⟫_ℝ) hY
  simp only [inner_add_right,real_inner_smul_right] at hy
  obtain ⟨ht,hv⟩ := section_jet_transport hΩ hC he hm.quartic hunit hc ha hp
  change 7*(fderiv ℝ (fderiv ℝ A) p z U+fderiv ℝ A p Y)=26*⟪U,Y⟫_ℝ at ht
  rw [← inner_gradient_left] at ht
  change (2:ℝ) • (Z + K (C p) q U + K (C p) z Y) + a • Y=0 at hv
  have hB : K (C p) z g=(a/5) • g-(13*a/10) • U :=
    critical_gradient_product (hc p hp) (hm.quartic hp) hg
  have hvg := congrArg (fun w : (Space d) ↦ ⟪g,w⟫_ℝ) hv
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,hq,K_smul_left,
    ← K_selfAdjoint (C p) z g Y,hB,inner_sub_left,real_inner_smul_left] at hvg
  have hh := section_axial_hessian hΩ hC he hm.quartic hunit hc ha hp
  have h₆ := critical_sixth_scalar hΩ hC hm hp (ha p hp) z (hc p hp)
  change 17*⟪K (J V) z z,z⟫_ℝ =32*⟪K (H z U) z z,z⟫_ℝ at h₆
  rw [hg V] at h₆
  have h₄ := first_prolongation_scalar hΩ (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm.quartic hp a z U (hc p hp)
  change 3*a*⟪K (H U z) z z,z⟫_ℝ +5*⟪K (J R) z z,z⟫_ℝ -2*⟪R,U⟫_ℝ =0 at h₄
  have hs : H U z=H z U := ((hC.contDiffAt (hΩ.mem_nhds hp)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) U z
  rw [hs,hg R,show ⟪R,U⟫_ℝ =⟪U,R⟫_ℝ from real_inner_comm _ _] at h₄
  exact first_jet_elimination (ha p hp) hy ht hvg hh h₆ h₄

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem first_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    (2:ℝ) • K c z U + (2:ℝ) • B (R z) + (4:ℝ) • B (Z z) +
      (10:ℝ) • R (B z) + (6*a) • Z z - (4*a) • R z - (8:ℝ) • Z (B z) = 0 := by
  let y := fun t : ℝ ↦ e+t • z
  have hy : HasDerivAt y z 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add e
  have h₀ : y 0=e := by simp [y]
  have hj := J.hasFDerivAt.comp_hasDerivAt 0 hy
  have hq := hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy
  have hu := hasDerivAt_K hj hy hy
  have ht₁ := (hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hu).fun_const_smul (2:ℝ)
  have ht₂ := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).fun_const_smul (5:ℝ)
  have ht₃ := (hasDerivAt_K hj hy hq).fun_const_smul (4:ℝ)
  have hd := (ht₁.fun_add ht₂).fun_sub ht₃
  have hz : HasDerivAt (fun t ↦ obstruction c J (y t)) 0 0 := by
    simpa only [hE] using hasDerivAt_const (0:ℝ) (0:(Space d))
  have hh := hd.unique (by simpa [obstruction,← Nat.cast_smul_eq_nsmul ℝ] using hz)
  have hzero (u v : (Space d)) : K (0:(Cubic d)) u v=0 := rfl
  simp only [Function.comp_apply,h₀,he,hzero,zero_add,map_add,map_smul,K_add_coeff,K_add_right,
    K_smul_coeff,K_smul_right,K_symm _ z e] at hh
  dsimp only
  linear_combination (norm := module) hh

private theorem second_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let k := K c z z
    (2:ℝ) • K c z (R z+(2:ℝ) • Z z) +
      (2:ℝ) • B (K (J e) z z + (2:ℝ) • K (J z) e z) +
      (5:ℝ) • R k + (20:ℝ) • K (J (B z)) e z + (5*a) • K (J e) z z -
      (4*a) • K (J z) e z - (8:ℝ) • K (J z) e (B z) -
      (8:ℝ) • K (J e) z (B z) - (4:ℝ) • Z k = 0 := by
  have h₁ := hE (e+z)
  have h₂ := hE (e-z)
  have h₃ := hE e
  have h₄ := hE z
  dsimp only
  simp only [obstruction,sub_eq_add_neg,map_add,map_neg,map_smul,K_add_coeff,K_add_left,
    K_add_right,K_neg_coeff,K_neg_left,K_neg_right,K_smul_coeff,K_smul_right,
    K_symm _ z e,he,← Nat.cast_smul_eq_nsmul ℝ] at h₁ h₂ h₃ h₄ ⊢
  push_cast at h₁ h₂ h₃ h₄
  linear_combination (norm := module) (1/2:ℝ) • h₁ + (1/2:ℝ) • h₂ - h₃ - h₄

private theorem inner_axis_pair (c : (Cubic d)) (e x y : (Space d)) :
    ⟪K c x y,e⟫_ℝ =⟪K c e x,y⟫_ℝ := by
  rw [K_selfAdjoint,K_symm c x e,real_inner_comm]

theorem second_quartic_normal_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    let k := K c z z
    20*⟪R (B z),z⟫_ℝ -6*⟪B z,R z⟫_ℝ +(7*a)*⟪Z z,z⟫_ℝ -
      4*⟪Z z,B z⟫_ℝ +5*⟪R k,e⟫_ℝ -4*⟪U,k⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ) (second_quartic_test he hE z)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,
    inner_axis_pair _ e,he,inner_add_right,real_inner_smul_right,real_inner_smul_left] at h
  rw [show ⟪e,K (J e) z z⟫_ℝ =⟪K (J e) z z,e⟫_ℝ from real_inner_comm _ _,
    show ⟪e,K (J z) e z⟫_ℝ =⟪K (J z) e z,e⟫_ℝ from real_inner_comm _ _] at h
  simp only [inner_axis_pair _ e] at h
  rw [show ⟪K c e z,K (J e) e z⟫_ℝ =⟪K (J e) e z,K c e z⟫_ℝ from real_inner_comm _ _,
    show ⟪K (J z) e e,K c e z⟫_ℝ =⟪K c e z,K (J z) e e⟫_ℝ from real_inner_comm _ _] at h
  linear_combination (norm := ring_nf) h

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem eigenpair_vector_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (2*s+10*b-4*a)*⟪K (J x) e e,y⟫_ℝ +(4*s+6*a-8*b)*⟪K (J e) e x,y⟫_ℝ +
      2*⟪U,K c x y⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,y⟫_ℝ) (first_quartic_test hc hE x)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,hx,map_smul,
    K_smul_coeff,K_smul_right,K_selfAdjoint c e _ y,hy,real_inner_smul_right,
    K_selfAdjoint c x _ y] at h
  linarith only [h]

theorem eigenpair_normal_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e g x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hg : ∀ l, ⟪K (J l) e e,e⟫_ℝ =⟪g,l⟫_ℝ)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (20*b-6*s)*⟪K (J x) e e,y⟫_ℝ + (20*s-6*b)*⟪K (J y) e e,x⟫_ℝ +
      (14*a-4*(b+s))*⟪K (J e) e x,y⟫_ℝ + 10*⟪g,K c x y⟫_ℝ - 8*⟪U,K c x y⟫_ℝ =0 := by
  have h := second_quartic_normal_test hc hE (x+y)
  have h₁ := second_quartic_normal_test hc hE x
  have h₂ := second_quartic_normal_test hc hE y
  dsimp only at h h₁ h₂ ⊢
  have hz : ⟪K (J e) e y,x⟫_ℝ =⟪K (J e) e x,y⟫_ℝ := by
    rw [K_selfAdjoint,real_inner_comm]
  simp only [K_add_left,K_add_right,map_add,K_add_coeff,inner_add_left,inner_add_right,
    K_symm c y x,hx,hy,map_smul,K_smul_coeff,real_inner_smul_left,real_inner_smul_right,hg,hz,
    show ⟪x,K (J y) e e⟫_ℝ =⟪K (J y) e e,x⟫_ℝ from real_inner_comm _ _,
    show ⟪y,K (J x) e e⟫_ℝ =⟪K (J x) e e,y⟫_ℝ from real_inner_comm _ _] at h h₁ h₂
  linear_combination h-h₁-h₂

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

structure ResonantPlane where
  u : ℝ
  v : ℝ
  t111 : ℝ
  t112 : ℝ
  t122 : ℝ
  t222 : ℝ
  r11 : ℝ
  r12 : ℝ
  r21 : ℝ
  r22 : ℝ
  z11 : ℝ
  z12 : ℝ
  z22 : ℝ

namespace ResonantPlane
variable {d : ℕ}

def ofJet (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y : (Space d)) (u v : ℝ) : ResonantPlane :=
  ⟨u,v,⟪x,K c x x⟫_ℝ,⟪y,K c x x⟫_ℝ,⟪x,K c y y⟫_ℝ,⟪y,K c y y⟫_ℝ,
    ⟪K (J x) e e,x⟫_ℝ,⟪K (J y) e e,x⟫_ℝ,⟪K (J x) e e,y⟫_ℝ,⟪K (J y) e e,y⟫_ℝ,
    ⟪K (J e) e x,x⟫_ℝ,⟪K (J e) e x,y⟫_ℝ,⟪K (J e) e y,y⟫_ℝ⟩

structure LowRows (p : ResonantPlane) : Prop where
  first11 : -10*p.r11+8*p.z11+(14/13)*p.u*p.t111=0
  normal11 : -14*p.r11+18*p.z11+(74/13)*p.u*p.t111+10*p.v*p.t112=0
  first22 : (-8/5)*p.r22+(26/5)*p.z22+(14/13)*p.u*p.t122=0
  normal22 : (28/5)*p.r22+(62/5)*p.z22+(74/13)*p.u*p.t122+10*p.v*p.t222=0
  first21 : (-43/5)*p.r21+(54/5)*p.z12+(14/13)*p.u*p.t112=0
  first12 : -3*p.r12+(12/5)*p.z12+(14/13)*p.u*p.t112=0
  normal12 : (-56/5)*p.r21+7*p.r12+(76/5)*p.z12+(74/13)*p.u*p.t112+10*p.v*p.t122=0
  tangent11 : p.z11=-(7/26)*p.u*p.t111
  tangent22 : p.z22=-(7/26)*p.u*p.t122

theorem lowRows_of_jet {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {u v : ℝ}
    (hc : K c e e=(1:ℝ) • e) (hE : ∀ w, obstruction c J w=0)
    (hx : K c e x=(-1/2:ℝ) • x) (hy : K c e y=(1/5:ℝ) • y)
    (hU : K (J e) e e=(7/13*u) • x) (hg : ∀ l, ⟪K (J l) e e,e⟫_ℝ =⟪u • x+v • y,l⟫_ℝ)
    (htx : ⟪K (J e) e x,x⟫_ℝ =-(7/26)*u*⟪x,K c x x⟫_ℝ)
    (hty : ⟪K (J e) e y,y⟫_ℝ =-(7/26)*u*⟪x,K c y y⟫_ℝ) :
    (ofJet c J e x y u v).LowRows := by
  have v₁ := eigenpair_vector_row hc hE hx hx
  have n₁ := eigenpair_normal_row hc hE hg hx hx
  have v₂ := eigenpair_vector_row hc hE hy hy
  have n₂ := eigenpair_normal_row hc hE hg hy hy
  have v₂₁ := eigenpair_vector_row hc hE hx hy
  have v₁₂ := eigenpair_vector_row hc hE hy hx
  have n₁₂ := eigenpair_normal_row hc hE hg hx hy
  have hα : ⟪x,K c x y⟫_ℝ =⟪y,K c x x⟫_ℝ := by rw [← K_selfAdjoint,real_inner_comm]
  have hβ : ⟪y,K c x y⟫_ℝ =⟪x,K c y y⟫_ℝ := by rw [K_symm c x y,← K_selfAdjoint,real_inner_comm]
  have hZ : ⟪K (J e) e y,x⟫_ℝ =⟪K (J e) e x,y⟫_ℝ := by rw [K_selfAdjoint,real_inner_comm]
  dsimp only at v₁ n₁ v₂ n₂ v₂₁ v₁₂ n₁₂
  simp only [hU,inner_add_left,real_inner_smul_left,K_symm c y x,hα,hβ,hZ] at v₁ n₁ v₂ n₂ v₂₁ v₁₂ n₁₂
  constructor <;> dsimp only [ofJet] <;> linarith only [v₁,n₁,v₂,n₂,v₂₁,v₁₂,n₁₂,htx,hty]

structure Solution (p : ResonantPlane) : Prop where
  t111 : p.u*p.t111=-(650/153)*p.v*p.t112
  t222 : p.v*p.t222=-(159/1300)*p.u*p.t122
  r11 : p.r11=(70/153)*p.v*p.t112
  r12 : p.r12=-(5/7059)*(634*p.u*p.t112+1677*p.v*p.t122)
  r21 : p.r21=-(5/4706)*(1076*p.u*p.t112+1755*p.v*p.t122)
  r22 : p.r22=-(21/104)*p.u*p.t122
  z11 : p.z11=(175/153)*p.v*p.t112
  z12 : p.z12=-(5/28236)*(5704*p.u*p.t112+8385*p.v*p.t122)
  z22 : p.z22=-(7/26)*p.u*p.t122

theorem LowRows.solve {p : ResonantPlane} (h : p.LowRows) : p.Solution := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  constructor <;> linarith only [a,b,c,d,e,f,g,i,j]

def scalarSixth (p : ResonantPlane) : ℝ :=
  let s := 7/13*p.u
  217*s^2*p.r11 + 231*s*(p.u*p.r11+p.v*p.r21) - 918*s*(p.u*p.z11+p.v*p.z12) -
    340*s^2*(p.u*p.t111+p.v*p.t112)

theorem mixed_cubic_relation {p : ResonantPlane} (h : p.LowRows) (hu : 0< p.u) (hv : 0< p.v)
    (hs : p.scalarSixth=0) : 86354*p.u*p.t112+219375*p.v*p.t122=0 := by
  have q := h.solve
  rw [scalarSixth,q.r11,q.r21,q.z11,q.z12,q.t111] at hs
  have hmul : (70/30589*p.u*p.v)*(86354*p.u*p.t112+219375*p.v*p.t122)=0 := by
    linear_combination hs
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (by positivity))

end ResonantPlane
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem scalarSixth_of_gradient {D c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)}
    {e x y g : (Space d)} {a u v : ℝ} (ha : a≠0) (hD : D=a • c)
    (hg : g=u • x+v • y) (hU : K (J e) e e=(7/13*u) • x)
    (hs : let U := K (J e) e e
          let R := K (J U) e e
          let Z := K (J e) e U
          a*(217*⟪U,R⟫_ℝ +231*⟪g,R⟫_ℝ -918*⟪g,Z⟫_ℝ)-340*⟪g,K D U U⟫_ℝ =0) :
    (ResonantPlane.ofJet c J e x y u v).scalarSixth=0 := by
  dsimp only at hs
  simp only [hD,hg,hU,map_smul,K_smul_coeff,K_smul_left,K_smul_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right] at hs
  have hr : ∀ w : (Space d), ⟪w,K (J x) e e⟫_ℝ =⟪K (J x) e e,w⟫_ℝ := fun _ ↦ real_inner_comm _ _
  have hz : ∀ w : (Space d), ⟪w,K (J e) e x⟫_ℝ =⟪K (J e) e x,w⟫_ℝ := fun _ ↦ real_inner_comm _ _
  simp only [hr,hz] at hs
  apply (mul_eq_zero.mp (show a*(ResonantPlane.ofJet c J e x y u v).scalarSixth=0 by
    dsimp only [ResonantPlane.scalarSixth,ResonantPlane.ofJet]
    linear_combination hs)).resolve_left ha

private theorem normalize_tangent {D c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)}
    {e x f q : (Space d)} {a u : ℝ} (ha : a≠0) (hD : D=a • c)
    (hq : q=liftStep a J e) (hU : K (J e) e e=(7/13*u) • x)
    (ht : ⟪K (J e) e f,f⟫_ℝ = -⟪K D q f,f⟫_ℝ) :
    ⟪K (J e) e f,f⟫_ℝ = -(7/26)*u*⟪x,K c f f⟫_ℝ := by
  rw [ht,hq,liftStep,hU,hD]
  simp only [K_smul_coeff,K_smul_left,real_inner_smul_left,K_symm c x f,K_selfAdjoint c f x f]
  field_simp
  ring

theorem mixed_plane_of_sections {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e x y : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : MidpointJetEquations Ω C)
    (hunit : ∀ q ∈ Ω, ‖e q‖=1) (hc : ∀ q ∈ Ω, K (C q) (e q) (e q)=sectionValue C e q • e q)
    (ha : ∀ q ∈ Ω, sectionValue C e q≠0) {p : (Space d)} (hp : p ∈ Ω)
    (hstep : fderiv ℝ e p (e p)=liftStep (sectionValue C e p) (fderiv ℝ C p) (e p))
    (hdx : DifferentiableAt ℝ x p) (hdy : DifferentiableAt ℝ y p)
    (hx : ∀ᶠ q in 𝓝 p, K (C q) (e q) (x q)=((-1/2:ℝ)*sectionValue C e q) • x q)
    (hy : ∀ᶠ q in 𝓝 p, K (C q) (e q) (y q)=((1/5:ℝ)*sectionValue C e q) • y q)
    {u v : ℝ} (hg : gradient (sectionValue C e) p=u • x p+v • y p)
    (hU : K (fderiv ℝ C p (e p)) (e p) (e p)=(7/13*u) • x p) :
    let c := (sectionValue C e p)⁻¹ • C p
    let plane := ResonantPlane.ofJet c (fderiv ℝ C p) (e p) (x p) (y p) u v
    plane.LowRows ∧ plane.scalarSixth=0 := by
  let a := sectionValue C e p
  let c := a⁻¹ • C p
  have hap : a≠0 := ha _ hp
  have hD : C p=a • c := by simp [c,smul_smul,hap]
  have hE := hm.quartic hp
  have hEn (w : (Space d)) : obstruction c (fderiv ℝ C p) w=0 := by
    rw [show c=a⁻¹ • C p from rfl,obstruction_smul_coeff,hE,smul_zero]
  have hcn : K c (e p) (e p)=(1:ℝ) • e p := by
    simp only [c,K_smul_coeff,hc p hp,smul_smul]
    change (a⁻¹*a) • e p=_
    rw [inv_mul_cancel₀ hap]
  have hn (f : (Space d)) (b : ℝ) (h : K (C p) (e p) f=(b*a) • f) : K c (e p) f=b • f := by
    simp only [c,K_smul_coeff,h,smul_smul]
    rw [mul_left_comm,inv_mul_cancel₀ hap,mul_one]
  have hprof (l : (Space d)) : ⟪K (fderiv ℝ C p l) (e p) (e p),e p⟫_ℝ =⟪u • x p+v • y p,l⟫_ℝ := by
    rw [← hg,sectionValue_gradient hΩ hC he hunit hp (hc _ hp)]
  have ht₁ := eigen_section_tangent hΩ hC he hm.quartic hunit hp (hc _ hp) hap hdx hx
  have ht₂ := eigen_section_tangent hΩ hC he hm.quartic hunit hp (hc _ hp) hap hdy hy
  refine ⟨ResonantPlane.lowRows_of_jet hcn hEn (hn _ _ hx.self_of_nhds) (hn _ _ hy.self_of_nhds)
    hU hprof (normalize_tangent hap hD hstep hU ht₁) (normalize_tangent hap hD hstep hU ht₂),?_⟩
  exact scalarSixth_of_gradient hap hD hg hU (gradient_sixth_equation hΩ hC he hm hunit hc ha hp hstep)

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def negativeComponent (C : (Space d) → (Cubic d)) (e : (Space d) → (Space d)) (p : (Space d)) : (Space d) :=
  (13/7:ℝ) • K (fderiv ℝ C p (e p)) (e p) (e p)

def positiveComponent (C : (Space d) → (Cubic d)) (e : (Space d) → (Space d)) (p : (Space d)) : (Space d) :=
  gradient (sectionValue C e) p-negativeComponent C e p

theorem contDiffAt_negativeComponent {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {p : (Space d)}
    (hC : ContDiffAt ℝ ∞ C p) (he : ContDiffAt ℝ ∞ e p) :
    ContDiffAt ℝ ∞ (negativeComponent C e) p := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ C) p := hC.fderiv_right (by simp)
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hprod : ContDiffAt ℝ ∞ (fun q ↦ K (fderiv ℝ C q (e q)) (e q) (e q)) p :=
    (((hi.contDiffAt.comp p (hJ.clm_apply he)).clm_apply he).clm_apply he)
  exact hprod.const_smul (13/7:ℝ)

theorem contDiffAt_positiveComponent {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) {p : (Space d)} (hp : p ∈ Ω) :
    ContDiffAt ℝ ∞ (positiveComponent C e) p := by
  let riesz : ((Space d) →L[ℝ] ℝ) →L[ℝ] (Space d) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hA := (contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (sectionValue C e)) p := hA.fderiv_right (by simp)
  have hg : ContDiffAt ℝ ∞ (gradient (sectionValue C e)) p := riesz.contDiff.contDiffAt.comp p hD
  exact hg.sub (contDiffAt_negativeComponent (hC.contDiffAt (hΩ.mem_nhds hp))
    (he.contDiffAt (hΩ.mem_nhds hp)))

theorem component_eigenvalues {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ q ∈ Ω, ‖e q‖=1) {p : (Space d)} (hp : p ∈ Ω)
    (hc : K (C p) (e p) (e p)=sectionValue C e p • e p) :
    K (C p) (e p) (negativeComponent C e p)=((-1/2:ℝ)*sectionValue C e p) • negativeComponent C e p ∧
    K (C p) (e p) (positiveComponent C e p)=((1/5:ℝ)*sectionValue C e p) • positiveComponent C e p := by
  obtain ⟨h₁,h₂⟩ := critical_axis_resonances hc
    (hm hp)
    (fun l ↦ (sectionValue_gradient hΩ hC he hunit hp hc l).symm)
  constructor
  · simp only [negativeComponent,K_smul_right,h₁]
    module
  · rw [show (1/5:ℝ)*sectionValue C e p=sectionValue C e p/5 by ring]
    exact h₂

theorem axial_eigenvectors_orthogonal {c : (Cubic d)} {e x y : (Space d)} {b s : ℝ} (hbs : b≠s)
    (hx : K c e x=b • x) (hy : K c e y=s • y) : ⟪x,y⟫_ℝ =0 := by
  have h := K_selfAdjoint c e x y
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_zero.mp (show (b-s)*⟪x,y⟫_ℝ =0 by linarith only [h])).resolve_left (sub_ne_zero.mpr hbs)

theorem mixed_resonant_frame {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : MidpointJetEquations Ω C)
    (hunit : ∀ q ∈ Ω, ‖e q‖=1) (hc : ∀ q ∈ Ω, K (C q) (e q) (e q)=sectionValue C e q • e q)
    (ha : ∀ q ∈ Ω, sectionValue C e q≠0) {p : (Space d)} (hp : p ∈ Ω)
    (hstep : fderiv ℝ e p (e p)=liftStep (sectionValue C e p) (fderiv ℝ C p) (e p))
    (h₁ : negativeComponent C e p≠0) (h₂ : positiveComponent C e p≠0) :
    let a := sectionValue C e p
    let u := ‖negativeComponent C e p‖
    let v := ‖positiveComponent C e p‖
    let x := u⁻¹ • negativeComponent C e p
    let y := v⁻¹ • positiveComponent C e p
    let plane := ResonantPlane.ofJet (a⁻¹ • C p) (fderiv ℝ C p) (e p) x y u v
    ‖x‖=1 ∧ ‖y‖=1 ∧ ⟪x,y⟫_ℝ =0 ∧ ⟪e p,x⟫_ℝ =0 ∧ ⟪e p,y⟫_ℝ =0 ∧
      plane.LowRows ∧ plane.scalarSixth=0 ∧ 86354*u*plane.t112+219375*v*plane.t122=0 := by
  let u := ‖negativeComponent C e p‖
  let v := ‖positiveComponent C e p‖
  let x := fun q ↦ u⁻¹ • negativeComponent C e q
  let y := fun q ↦ v⁻¹ • positiveComponent C e q
  let a := sectionValue C e p
  have hu : 0< u := norm_pos_iff.mpr h₁
  have hv : 0< v := norm_pos_iff.mpr h₂
  have hs (q : (Space d)) (hq : q ∈ Ω) := component_eigenvalues hΩ hC he hm.quartic hunit hq (hc q hq)
  have hx : ∀ᶠ q in 𝓝 p, K (C q) (e q) (x q)=((-1/2:ℝ)*sectionValue C e q) • x q := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    rw [show x q=u⁻¹ • negativeComponent C e q from rfl,K_smul_right,(hs q hq).1,smul_comm]
  have hy : ∀ᶠ q in 𝓝 p, K (C q) (e q) (y q)=((1/5:ℝ)*sectionValue C e q) • y q := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    rw [show y q=v⁻¹ • positiveComponent C e q from rfl,K_smul_right,(hs q hq).2,smul_comm]
  have hdx : DifferentiableAt ℝ x p := ((contDiffAt_negativeComponent
    (hC.contDiffAt (hΩ.mem_nhds hp)) (he.contDiffAt (hΩ.mem_nhds hp))).const_smul u⁻¹).differentiableAt (by simp)
  have hdy : DifferentiableAt ℝ y p := ((contDiffAt_positiveComponent
    hΩ hC he hp).const_smul v⁻¹).differentiableAt (by simp)
  have hg : gradient (sectionValue C e) p=u • x p+v • y p := by
    simp [x,y,smul_smul,hu.ne',hv.ne',positiveComponent]
  have hU : K (fderiv ℝ C p (e p)) (e p) (e p)=(7/13*u) • x p := by
    simp only [x,negativeComponent,smul_smul]
    have heq : (7/13*u)*(u⁻¹*(13/7))=1 := by field_simp
    rw [heq,one_smul]
  obtain ⟨low,six⟩ := mixed_plane_of_sections hΩ hC he hm hunit hc ha hp hstep hdx hdy hx hy hg hU
  have hap := ha p hp
  refine ⟨norm_smul_inv_norm h₁,norm_smul_inv_norm h₂,
    axial_eigenvectors_orthogonal (by intro h; apply hap; linarith only [h]) hx.self_of_nhds hy.self_of_nhds,
    axial_eigenvectors_orthogonal (by intro h; apply hap; linarith only [h]) (hc p hp) hx.self_of_nhds,
    axial_eigenvectors_orthogonal (by intro h; apply hap; linarith only [h]) (hc p hp) hy.self_of_nhds,
    low,six,ResonantPlane.mixed_cubic_relation low hu hv six⟩

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

structure LiftedSection (d : ℕ) where
  domain : Set (Space d)
  field : Space d → Cubic d
  axis : Space d → Space d
  isOpen : IsOpen domain
  smooth : ContDiffOn ℝ ∞ field domain
  smoothAxis : ContDiffOn ℝ ∞ axis domain
  equations : MidpointJetEquations domain field
  unit : ∀ p ∈ domain, ‖axis p‖=1
  critical : ∀ p ∈ domain, K (field p) (axis p) (axis p)=sectionValue field axis p • axis p
  positive : ∀ p ∈ domain, 0< sectionValue field axis p
  lift : ∀ p ∈ domain, fderiv ℝ axis p (axis p)=liftStep (sectionValue field axis p) (fderiv ℝ field p) (axis p)

namespace LiftedSection
variable (S : LiftedSection d)

def a := sectionValue S.field S.axis
def u (p : (Space d)) := ‖negativeComponent S.field S.axis p‖
def v (p : (Space d)) := ‖positiveComponent S.field S.axis p‖
def x (p : (Space d)) := (S.u p)⁻¹ • negativeComponent S.field S.axis p
def y (p : (Space d)) := (S.v p)⁻¹ • positiveComponent S.field S.axis p
def ratio (p : (Space d)) := S.v p/S.u p
def cubic (p : (Space d)) := (S.a p)⁻¹ • S.field p
def jet (p : (Space d)) := (S.u p)⁻¹ • fderiv ℝ S.field p

def IsMixed (p : (Space d)) : Prop :=
  p ∈ S.domain ∧ negativeComponent S.field S.axis p≠0 ∧ positiveComponent S.field S.axis p≠0

theorem eventually_mixed {p : (Space d)} (hm : S.IsMixed p) : ∀ᶠ q in 𝓝 p, S.IsMixed q := by
  have h₁ := (contDiffAt_negativeComponent (S.smooth.contDiffAt (S.isOpen.mem_nhds hm.1))
    (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hm.1))).continuousAt.eventually_ne hm.2.1
  have h₂ := (contDiffAt_positiveComponent S.isOpen S.smooth S.smoothAxis hm.1).continuousAt.eventually_ne hm.2.2
  filter_upwards [S.isOpen.mem_nhds hm.1,h₁,h₂] with q hq h₁ h₂
  exact ⟨hq,h₁,h₂⟩

theorem smooth_frame {p : (Space d)} (hm : S.IsMixed p) :
    ContDiffAt ℝ ∞ S.u p ∧ ContDiffAt ℝ ∞ S.v p ∧ ContDiffAt ℝ ∞ S.x p ∧ ContDiffAt ℝ ∞ S.y p := by
  have hn := contDiffAt_negativeComponent (S.smooth.contDiffAt (S.isOpen.mem_nhds hm.1))
    (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hm.1))
  have hh := contDiffAt_positiveComponent S.isOpen S.smooth S.smoothAxis hm.1
  have hu := hn.norm ℝ hm.2.1
  have hv := hh.norm ℝ hm.2.2
  exact ⟨hu,hv,(hu.inv (norm_pos_iff.mpr hm.2.1).ne').smul hn,
    (hv.inv (norm_pos_iff.mpr hm.2.2).ne').smul hh⟩

theorem eigenvectors {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.field p) (S.axis p) (S.x p)=((-1/2:ℝ)*S.a p) • S.x p ∧
    K (S.field p) (S.axis p) (S.y p)=((1/5:ℝ)*S.a p) • S.y p := by
  obtain ⟨h₁,h₂⟩ := component_eigenvalues S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit hp (S.critical p hp)
  constructor
  · rw [x,K_smul_right,h₁,smul_comm]; rfl
  · rw [y,K_smul_right,h₂,smul_comm]; rfl

theorem split_gradient {p : (Space d)} (hm : S.IsMixed p) :
    gradient S.a p=S.u p • S.x p+S.v p • S.y p := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have hv : S.v p≠0 := (norm_pos_iff.mpr hm.2.2).ne'
  simp [x,y,smul_smul,hu,hv,positiveComponent,a]

theorem axial_jet {p : (Space d)} (hm : S.IsMixed p) :
    K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)=(7/13*S.u p) • S.x p := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  simp only [x,negativeComponent,smul_smul]
  rw [show (7/13*S.u p)*((S.u p)⁻¹*(13/7))=1 by field_simp,one_smul]

theorem normalized_eigenvector {p : (Space d)} (hp : p ∈ S.domain) {f : (Space d)} {s : ℝ}
    (hf : K (S.field p) (S.axis p) f=(s*S.a p) • f) :
    K (S.cubic p) (S.axis p) f=s • f := by
  simp only [cubic,K_smul_coeff,hf,smul_smul]
  rw [mul_left_comm,inv_mul_cancel₀ (show S.a p≠0 from (S.positive p hp).ne'),mul_one]

theorem normalized_axis {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.cubic p) (S.axis p) (S.axis p)=(1:ℝ) • S.axis p :=
  S.normalized_eigenvector hp (by simpa only [a,one_mul] using S.critical p hp)

theorem normalized_obstruction {p : (Space d)} (hp : p ∈ S.domain) (w : (Space d)) : obstruction (S.cubic p) (S.jet p) w=0 := by
  have h := S.equations.quartic hp w
  rw [cubic,obstruction_smul_coeff]
  suffices obstruction (S.field p) (S.jet p) w=(S.u p)⁻¹ • obstruction (S.field p) (fderiv ℝ S.field p) w by
    rw [this,h,smul_zero,smul_zero]
  simp only [obstruction,jet,smul_apply,K_smul_coeff,K_smul_right]
  module

theorem normalized_jet_data {p : (Space d)} (hm : S.IsMixed p) :
    K (S.jet p (S.axis p)) (S.axis p) (S.axis p)=(7/13:ℝ) • S.x p ∧
      ∀ w, ⟪K (S.jet p w) (S.axis p) (S.axis p),S.axis p⟫_ℝ =⟪S.x p+S.ratio p • S.y p,w⟫_ℝ := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  constructor
  · simp only [jet,smul_apply,K_smul_coeff,S.axial_jet hm,smul_smul]
    congr 1
    field_simp
  · intro w
    simp only [jet,smul_apply,K_smul_coeff,real_inner_smul_left]
    rw [← sectionValue_gradient S.isOpen S.smooth S.smoothAxis S.unit hm.1 (S.critical _ hm.1)]
    change (S.u p)⁻¹*⟪gradient S.a p,w⟫_ℝ =_
    rw [S.split_gradient hm]
    simp only [ratio,inner_add_left,real_inner_smul_left]
    field_simp

theorem plane_data {p : (Space d)} (hm : S.IsMixed p) :
    let plane := ResonantPlane.ofJet (S.cubic p) (fderiv ℝ S.field p) (S.axis p) (S.x p) (S.y p) (S.u p) (S.v p)
    ‖S.x p‖=1 ∧ ‖S.y p‖=1 ∧ ⟪S.x p,S.y p⟫_ℝ =0 ∧
      ⟪S.axis p,S.x p⟫_ℝ =0 ∧ ⟪S.axis p,S.y p⟫_ℝ =0 ∧ plane.LowRows ∧ plane.scalarSixth=0 ∧
      86354*S.u p*plane.t112+219375*S.v p*plane.t122=0 :=
  mixed_resonant_frame S.isOpen S.smooth S.smoothAxis S.equations S.unit S.critical
    (fun q hq ↦ (S.positive q hq).ne') hm.1 (S.lift p hm.1) hm.2.1 hm.2.2

end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem axis_section_coordinate {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hc : ∀ q ∈ Ω, K (C q) (e q) (e q)=sectionValue C e q • e q)
    {p : (Space d)} (hp : p ∈ Ω) {w : (Space d)} {b : ℝ} (hor : ⟪e p,w⟫_ℝ =0)
    (hw : K (C p) (e p) w=(b*sectionValue C e p) • w) (l : (Space d)) :
    sectionValue C e p*(1-2*b)*⟪fderiv ℝ e p l,w⟫_ℝ =⟪K (fderiv ℝ C p l) (e p) (e p),w⟫_ℝ := by
  have h := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) (critical_section_differential hΩ hC he hc hp l)
  simp only [inner_sub_left,real_inner_smul_left,K_selfAdjoint (C p) (e p) _ w,hw,
    real_inner_smul_right,hor,mul_zero,sub_zero] at h
  linarith only [h]

theorem eigen_rotation_coordinate {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e f : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) {p : (Space d)} (hp : p ∈ Ω)
    (hf : DifferentiableAt ℝ f p) {b s : ℝ}
    (heig : ∀ᶠ q in 𝓝 p, K (C q) (e q) (f q)=(b*sectionValue C e q) • f q)
    {w : (Space d)} (hw : K (C p) (e p) w=(s*sectionValue C e p) • w)
    (hor : ⟪f p,w⟫_ℝ =0) (l : (Space d)) :
    (b-s)*sectionValue C e p*⟪fderiv ℝ f p l,w⟫_ℝ =
      ⟪K (fderiv ℝ C p l) (e p) (f p),w⟫_ℝ +⟪K (C p) (fderiv ℝ e p l) (f p),w⟫_ℝ := by
  have h := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) (eigen_section_derivative hΩ hC he hp hf heig l)
  simp only [inner_add_left,real_inner_smul_left,K_selfAdjoint (C p) (e p) _ w,hw,
    real_inner_smul_right,hor,mul_zero,add_zero] at h
  linarith only [h]

theorem gradient_frame_derivative {A u v : (Space d) → ℝ} {x y : (Space d) → (Space d)} {p : (Space d)}
    (hA : ContDiffAt ℝ ∞ A p) (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hg : ∀ᶠ q in 𝓝 p, gradient A q=u q • x q+v q • y q) (l w : (Space d)) :
    fderiv ℝ (fderiv ℝ A) p l w=
      u p*⟪fderiv ℝ x p l,w⟫_ℝ +fderiv ℝ u p l*⟪x p,w⟫_ℝ +
      (v p*⟪fderiv ℝ y p l,w⟫_ℝ +fderiv ℝ v p l*⟪y p,w⟫_ℝ) := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ A) p := hA.fderiv_right (by simp)
  have dJ := (hJ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dx := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dy := hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have du := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dv := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dw := hasDerivAt_const (0:ℝ) w
  have d₁ := dJ.clm_apply dw
  have d₂ := ((du.smul dx).fun_add (dv.smul dy)).inner ℝ dw
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), gradient A (line t)=u (line t) • x (line t)+v (line t) • y (line t) :=
    hd.continuousAt (h₀ ▸ hg)
  have h := d₁.unique (d₂.congr_of_eventuallyEq (hnear.mono fun t ht ↦ by
    change fderiv ℝ A (line t) w=⟪u (line t) • x (line t)+v (line t) • y (line t),w⟫_ℝ
    rw [← ht,inner_gradient_left]))
  simpa only [Function.comp_apply,h₀,map_zero,zero_add,add_zero,inner_zero_right,
    inner_add_left,real_inner_smul_left] using h

theorem gradient_frame_transport {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e x y : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) (hm : QuarticOn Ω C)
    (hunit : ∀ q ∈ Ω, ‖e q‖=1) (hc : ∀ q ∈ Ω, K (C q) (e q) (e q)=sectionValue C e q • e q)
    (ha : ∀ q ∈ Ω, sectionValue C e q≠0) {p : (Space d)} (hp : p ∈ Ω) {u v : (Space d) → ℝ}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hg : ∀ᶠ q in 𝓝 p, gradient (sectionValue C e) q=u q • x q+v q • y q) (w : (Space d)) :
    u p*⟪fderiv ℝ x p (e p),w⟫_ℝ +fderiv ℝ u p (e p)*⟪x p,w⟫_ℝ +
      (v p*⟪fderiv ℝ y p (e p),w⟫_ℝ +fderiv ℝ v p (e p)*⟪y p,w⟫_ℝ) =
      -(u p*⟪fderiv ℝ e p w,x p⟫_ℝ +v p*⟪fderiv ℝ e p w,y p⟫_ℝ) := by
  have h := gradient_transport_along_section hΩ hC he hm hunit hc ha hp w
  dsimp only at h
  rw [gradient_frame_derivative ((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)) hx hy hu hv hg,
    ← inner_gradient_left (f := sectionValue C e),hg.self_of_nhds,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪x p,fderiv ℝ e p w⟫_ℝ =⟪fderiv ℝ e p w,x p⟫_ℝ from real_inner_comm _ _,
    show ⟪y p,fderiv ℝ e p w⟫_ℝ =⟪fderiv ℝ e p w,y p⟫_ℝ from real_inner_comm _ _] at h
  exact h

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

structure MixedChannel where
  q : ℝ
  l : ℝ
  h : ℝ
  r1w : ℝ
  rw1 : ℝ
  z1w : ℝ
  r2w : ℝ
  rw2 : ℝ
  z2w : ℝ
  rot1 : ℝ
  rot2 : ℝ

namespace MixedChannel
variable {d : ℕ}

def ofJet (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y w : (Space d)) (t o p : ℝ) : MixedChannel :=
  ⟨⟪w,K c x x⟫_ℝ,t*⟪w,K c x y⟫_ℝ,t^2*⟪w,K c y y⟫_ℝ,
    ⟪K (J w) e e,x⟫_ℝ,⟪K (J x) e e,w⟫_ℝ,⟪K (J e) e x,w⟫_ℝ,
    t*⟪K (J w) e e,y⟫_ℝ,t*⟪K (J y) e e,w⟫_ℝ,t*⟪K (J e) e y,w⟫_ℝ,o,p⟩

structure LowRows (v : MixedChannel) (s : ℝ) : Prop where
  normal1 : (20*s+3)*v.r1w+(-6*s-10)*v.rw1+(16-4*s)*v.z1w+74/13*v.q+10*v.l=0
  first1w : (10*s-5)*v.r1w+(4-8*s)*v.z1w+14/13*v.q=0
  firstw1 : (2*s-9)*v.rw1+(4*s+10)*v.z1w+14/13*v.q=0
  normal2 : (20*s-6/5)*v.r2w+(4-6*s)*v.rw2+(66/5-4*s)*v.z2w+74/13*v.l+10*v.h=0
  first2w : (10*s-18/5)*v.r2w+(34/5-8*s)*v.z2w+14/13*v.l=0
  firstw2 : (2*s-2)*v.rw2+(4*s+22/5)*v.z2w+14/13*v.l=0

structure Equations (v : MixedChannel) (s : ℝ) : Prop extends v.LowRows s where
  rotate1 : (-1/2-s)*v.rot1=v.z1w+7/26*v.q
  rotate2 : (1/5-s)*v.rot2=v.z2w+7/26*v.l
  transport : v.rot1+v.rot2+v.r1w/2+5*v.r2w/3=0

theorem lowRows_of_jet {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y w : (Space d)} {t s : ℝ}
    (hc : K c e e=(1:ℝ) • e) (hE : ∀ z, obstruction c J z=0)
    (hx : K c e x=(-1/2:ℝ) • x) (hy : K c e y=(1/5:ℝ) • y) (hw : K c e w=s • w)
    (hU : K (J e) e e=(7/13:ℝ) • x)
    (hg : ∀ l, ⟪K (J l) e e,e⟫_ℝ =⟪x+t • y,l⟫_ℝ) (o p : ℝ) :
    (ofJet c J e x y w t o p).LowRows s := by
  have h₁ := eigenpair_normal_row hc hE hg hx hw
  have h₂ := eigenpair_vector_row hc hE hw hx
  have h₃ := eigenpair_vector_row hc hE hx hw
  have h₄ := eigenpair_normal_row hc hE hg hy hw
  have h₅ := eigenpair_vector_row hc hE hw hy
  have h₆ := eigenpair_vector_row hc hE hy hw
  have htri (f g : (Space d)) : ⟪f,K c g w⟫_ℝ =⟪w,K c f g⟫_ℝ := by
    rw [← K_selfAdjoint,K_symm c g f,real_inner_comm]
  have hZ (f : (Space d)) : ⟪K (J e) e w,f⟫_ℝ =⟪K (J e) e f,w⟫_ℝ := by
    rw [K_selfAdjoint,real_inner_comm]
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
  simp only [hU,K_symm c w x,K_symm c w y,htri,K_add_left,K_smul_left,
    inner_add_right,real_inner_smul_right,K_symm c y x,hZ] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> dsimp only [ofJet]
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination t*h₄
  · linear_combination t*h₅
  · linear_combination t*h₆

theorem zero_at_half {v : MixedChannel} (he : v.Equations (1/2)) (h₁ : v.rw1=0) (h₂ : v.rw2=0) :
    v.q=0 ∧ v.l=0 ∧ v.h=0 ∧ v.r1w=0 ∧ v.z1w=0 ∧ v.r2w=0 ∧ v.z2w=0 ∧
      v.rot1=0 ∧ v.rot2=0 := by
  obtain ⟨⟨a,b,c,d,e,f⟩,g,i,j⟩ := he
  constructor <;> repeat' apply And.intro
  all_goals linarith only [a,b,c,d,e,f,g,i,j,h₁,h₂]

end MixedChannel
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection

variable {d : ℕ}
variable (S : LiftedSection d)

def rotation (p : (Space d)) (f : (Space d) → (Space d)) (w : (Space d)) : ℝ :=
  S.a p/S.u p*⟪fderiv ℝ f p (S.axis p),w⟫_ℝ

def channel (p w : (Space d)) : MixedChannel :=
  MixedChannel.ofJet (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p) w (S.ratio p)
    (S.rotation p S.x w) (S.ratio p*S.rotation p S.y w)

theorem acceleration {p : (Space d)} (hm : S.IsMixed p) :
    fderiv ℝ S.axis p (S.axis p)=(7/26*S.u p/S.a p) • S.x p := by
  rw [S.lift _ hm.1,liftStep,S.axial_jet hm,smul_smul]
  change ((2*S.a p)⁻¹*(7/13*S.u p)) • S.x p=_
  congr 1
  ring

theorem rotation_equation {p : (Space d)} (hm : S.IsMixed p) {f : (Space d) → (Space d)} (hf : DifferentiableAt ℝ f p)
    {b s : ℝ} (heig : ∀ᶠ q in 𝓝 p, K (S.field q) (S.axis q) (f q)=(b*S.a q) • f q)
    {w : (Space d)} (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) (hfw : ⟪f p,w⟫_ℝ =0) :
    (b-s)*S.rotation p f w=⟪K (S.jet p (S.axis p)) (S.axis p) (f p),w⟫_ℝ +
      7/26*⟪w,K (S.cubic p) (S.x p) (f p)⟫_ℝ := by
  have h := eigen_rotation_coordinate S.isOpen S.smooth S.smoothAxis hm.1 hf heig hw hfw (S.axis p)
  rw [S.acceleration hm,K_smul_left,real_inner_smul_left] at h
  change (b-s)*S.a p*_=_ at h
  simp only [rotation,jet,cubic,smul_apply,K_smul_coeff,real_inner_smul_left,real_inner_smul_right]
  rw [show ⟪w,K (S.field p) (S.x p) (f p)⟫_ℝ =⟪K (S.field p) (S.x p) (f p),w⟫_ℝ from real_inner_comm _ _]
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  linear_combination (norm := (field_simp [hu,ha]; ring)) (S.u p)⁻¹*h

theorem channel_equations {p : (Space d)} (hm : S.IsMixed p) {w : (Space d)} {s : ℝ}
    (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w)
    (hxw : ⟪S.x p,w⟫_ℝ =0) (hyw : ⟪S.y p,w⟫_ℝ =0) :
    (S.channel p w).Equations s := by
  obtain ⟨hu,hv,hx,hy⟩ := S.smooth_frame hm
  have hne : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ex := (S.eigenvectors hm.1).1
  have ey := (S.eigenvectors hm.1).2
  obtain ⟨_,_,_,hex,hey,_,_,_⟩ := S.plane_data hm
  obtain ⟨hU,hg⟩ := S.normalized_jet_data hm
  have hx' := hx.differentiableAt (by simp)
  have hy' := hy.differentiableAt (by simp)
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ S.domain := S.isOpen.mem_nhds hm.1
  have rot₁ := S.rotation_equation hm hx'
    (hnear.mono fun q hq ↦ (S.eigenvectors hq).1) hw hxw
  have rot₂ := S.rotation_equation hm hy'
    (hnear.mono fun q hq ↦ (S.eigenvectors hq).2) hw hyw
  refine ⟨MixedChannel.lowRows_of_jet (S.normalized_axis hm.1) (S.normalized_obstruction hm.1)
    (S.normalized_eigenvector hm.1 ex) (S.normalized_eigenvector hm.1 ey)
    (S.normalized_eigenvector hm.1 hw) hU hg _ _,rot₁,?_,?_⟩
  · dsimp only [channel,MixedChannel.ofJet]
    linear_combination S.ratio p*rot₂
  · have hF := gradient_frame_transport S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit S.critical
      (fun q hq ↦ (S.positive q hq).ne') hm.1 hx' hy' (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
      ((S.eventually_mixed hm).mono fun _ hq ↦ S.split_gradient hq) w
    simp only [hxw,hyw,mul_zero,add_zero] at hF
    have h₁ := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hex ex w
    have h₂ := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hey ey w
    change S.a p*(1-2*(-1/2:ℝ))*_= _ at h₁
    change S.a p*(1-2*(1/5:ℝ))*_= _ at h₂
    dsimp only [channel,MixedChannel.ofJet,rotation,ratio,jet]
    simp only [smul_apply,K_smul_coeff,real_inner_smul_left,← h₁,← h₂]
    linear_combination (norm := (field_simp [hne]; ring)) (S.a p/(S.u p)^2)*hF

theorem null_channel {p : (Space d)} (hm : S.IsMixed p) {w : (Space d)}
    (hw : K (S.field p) (S.axis p) w=((1/2:ℝ)*S.a p) • w)
    (hew : ⟪S.axis p,w⟫_ℝ =0) (hxw : ⟪S.x p,w⟫_ℝ =0) (hyw : ⟪S.y p,w⟫_ℝ =0) :
    let v := S.channel p w
    v.q=0 ∧ v.l=0 ∧ v.h=0 ∧ v.r1w=0 ∧ v.rw1=0 ∧ v.z1w=0 ∧
      v.r2w=0 ∧ v.rw2=0 ∧ v.z2w=0 ∧ v.rot1=0 ∧ v.rot2=0 := by
  have hr (l : (Space d)) : ⟪K (S.jet p l) (S.axis p) (S.axis p),w⟫_ℝ =0 := by
    have h := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hew hw l
    norm_num at h
    simp [jet,smul_apply,real_inner_smul_left,← h]
  have h₁ : (S.channel p w).rw1=0 := hr _
  have h₂ : (S.channel p w).rw2=0 := by simp only [channel,MixedChannel.ofJet,hr,mul_zero]
  obtain ⟨q,l,h,a,b,c,d,i,j⟩ := MixedChannel.zero_at_half (S.channel_equations hm hw hxw hyw) h₁ h₂
  exact ⟨q,l,h,a,h₁,b,c,h₂,d,i,j⟩

end EuclideanMidpointRigidity.LiftedSection
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

namespace ResonantPlane

def k : ℝ := 219375/86354

theorem ratio_coordinates {p : ResonantPlane} (hl : p.LowRows) (hs : p.scalarSixth=0)
    (hu : 0< p.u) (hv : 0< p.v) {t : ℝ} (ht : p.v=t*p.u) :
    p.t111=(650/153)*k*t^2*p.t122 ∧ p.t112= -k*t*p.t122 ∧
      t*p.t222= -(159/1300)*p.t122 := by
  have hm := mixed_cubic_relation hl hu hv hs
  have hd := hl.solve
  have hx := hd.t111
  have hy := hd.t222
  rw [ht] at hm hx hy
  have h₁ : p.t112= -k*t*p.t122 := by
    apply (mul_left_inj' hu.ne').mp
    unfold k
    linear_combination hm / 86354
  refine ⟨?_,h₁,?_⟩
  · apply (mul_left_inj' hu.ne').mp
    rw [h₁] at hx
    linear_combination hx
  · apply (mul_left_inj' hu.ne').mp
    linear_combination hy

end ResonantPlane

variable {d : ℕ}

private theorem quadratic_components (c : (Cubic d)) (w x y : (Space d)) (α β t : ℝ) :
    let Y := α • x+(t*β) • y
    ⟪w,K c Y Y⟫_ℝ =α^2*⟪w,K c x x⟫_ℝ +2*t*α*β*⟪w,K c x y⟫_ℝ +
      t^2*β^2*⟪w,K c y y⟫_ℝ := by
  simp only [K_add_left,K_add_right,K_smul_left,K_smul_right,K_symm c y x,
    inner_add_right,real_inner_smul_right]
  ring

theorem mixed_norm_inequality {ι : Type*} [Fintype ι] (outside : ι → (Space d))
    {c : (Cubic d)} {e x y : (Space d)} {t n : ℝ}
    (hon : Orthonormal ℝ (Sum.elim ![e,x,y] outside))
    (hdiag : ∀ w : (Space d), ‖w‖=1 → ⟪K c w w,w⟫_ℝ ≤1)
    (hbx : K c e x=(-1/2:ℝ) • x) (hby : K c e y=(1/5:ℝ) • y)
    (h111 : ⟪x,K c x x⟫_ℝ =(650/153)*ResonantPlane.k*t^2*n)
    (h112 : ⟪y,K c x x⟫_ℝ = -ResonantPlane.k*t*n)
    (h122 : ⟪x,K c y y⟫_ℝ =n) (h222 : t*⟪y,K c y y⟫_ℝ = -(159/1300)*n)
    (α β : ℝ) :
    let r := t^2
    let h := r*n^2
    let P := (650/153)*ResonantPlane.k*α^2-2*ResonantPlane.k*α*β+β^2
    let J := -ResonantPlane.k*α^2+2*α*β-(159/1300)*β^2
    (∑ i, (α^2*⟪outside i,K c x x⟫_ℝ +2*α*β*(t*⟪outside i,K c x y⟫_ℝ)+
      β^2*(t^2*⟪outside i,K c y y⟫_ℝ))^2)+(r*P^2+J^2)*h ≤
      (3/4)*α^4+(11/5)*r*α^2*β^2+(24/25)*r^2*β^4 := by
  classical
  let Y := α • x+(t*β) • y
  let r := t^2
  let h := r*n^2
  let P := (650/153)*ResonantPlane.k*α^2-2*ResonantPlane.k*α*β+β^2
  let J := -ResonantPlane.k*α^2+2*α*β-(159/1300)*β^2
  have hx : ‖x‖=1 := hon.norm_eq_one (Sum.inl (1 : Fin 3))
  have hy : ‖y‖=1 := hon.norm_eq_one (Sum.inl (2 : Fin 3))
  have hxy : ⟪x,y⟫_ℝ =0 := hon.inner_eq_zero (i := Sum.inl (1 : Fin 3)) (j := Sum.inl 2)
    (fun h ↦ (by decide : (1 : Fin 3)≠2) (Sum.inl.inj h))
  have hxx : ⟪x,x⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hx]; norm_num
  have hyy : ⟪y,y⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
  have hY : ‖Y‖^2=α^2+r*β^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Y,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hxx,hyy,hxy,show ⟪y,x⟫_ℝ =0 by rw [real_inner_comm,hxy]]
    dsimp only [r]
    ring
  have tri (l m : (Space d)) : ⟪e,K c l m⟫_ℝ =⟪K c e l,m⟫_ℝ := by rw [← K_selfAdjoint,K_symm c l e]
  have he : ⟪e,K c Y Y⟫_ℝ = -α^2/2+r*β^2/5 := by
    rw [quadratic_components,tri,tri,tri,hbx,hby]
    simp only [real_inner_smul_left,hxx,hxy,hyy]
    dsimp only [r]
    ring
  have h₁ : ⟪x,K c Y Y⟫_ℝ =r*n*P := by
    rw [quadratic_components,h111,h122,show ⟪x,K c x y⟫_ℝ =⟪y,K c x x⟫_ℝ by
      rw [← K_selfAdjoint,real_inner_comm],h112]
    dsimp only [r,P]
    ring
  have h₂ : ⟪y,K c Y Y⟫_ℝ =t*n*J := by
    rw [quadratic_components,h112,show ⟪y,K c x y⟫_ℝ =⟪x,K c y y⟫_ℝ by
      rw [K_symm c x y,← K_selfAdjoint,real_inner_comm],h122]
    dsimp only [J]
    linear_combination t*β^2*h222
  have hout (i : ι) : ⟪outside i,K c Y Y⟫_ℝ =
      α^2*⟪outside i,K c x x⟫_ℝ +2*α*β*(t*⟪outside i,K c x y⟫_ℝ)+
      β^2*(t^2*⟪outside i,K c y y⟫_ℝ) := by rw [quadratic_components]; ring
  have hnorm := cubic_diagonal_norm_bound c 1 (by norm_num) hdiag Y
  rw [one_mul,hY] at hnorm
  have hb := hon.sum_inner_products_le (s := Finset.univ) (K c Y Y)
  simp only [Fintype.sum_sum_type,Fin.sum_univ_three,Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Real.norm_eq_abs,sq_abs] at hb
  change ⟪e,K c Y Y⟫_ℝ^2+⟪x,K c Y Y⟫_ℝ^2+⟪y,K c Y Y⟫_ℝ^2+
    (∑ i, ⟪outside i,K c Y Y⟫_ℝ^2) ≤ ‖K c Y Y‖^2 at hb
  rw [he,h₁,h₂] at hb
  simp only [hout] at hb
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  change _+(r*P^2+J^2)*h ≤ _
  dsimp only [h,r] at hb hsq ⊢
  linarith only [hb,hsq]

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

theorem stationary_inner_derivative {d : ℕ} {x y : Space d → Space d} {p : Space d} {c : ℝ}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hc : ∀ᶠ q in 𝓝 p, ⟪x q,y q⟫_ℝ =c) (l : Space d) :
    ⟪fderiv ℝ x p l,y p⟫_ℝ +⟪x p,fderiv ℝ y p l⟫_ℝ =0 := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have dx := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have dy := hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ⟪x (line t),y (line t)⟫_ℝ =c := hd.continuousAt (h₀ ▸ hc)
  have h := (dx.inner ℝ dy).unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq hn)
  simpa only [Function.comp_apply,h₀,add_comm] using h

namespace ResonantPlane

theorem amplitude_rates {p : ResonantPlane} (h : p.LowRows) (hs : p.scalarSixth=0)
    (hu : 0< p.u) (hv : 0< p.v) {du dv w : ℝ}
    (hw : (7/10)*w=p.z12+(7/26)*p.u*p.t112)
    (h₁ : du= -p.u*p.r11/2-5*p.v*p.r21/3-p.v*w)
    (h₂ : dv= -p.u*p.r12/2-5*p.v*p.r22/3+p.u*w) :
    du= -(1261750/734009)*p.v^2*p.t122 ∧ dv=(4164755/4490408)*p.u*p.v*p.t122 := by
  have sol := h.solve
  have mix := mixed_cubic_relation h hu hv hs
  rw [sol.z12] at hw
  rw [sol.r11,sol.r21] at h₁
  rw [sol.r12,sol.r22] at h₂
  constructor
  · linear_combination h₁ - (10/7*p.v)*hw + (5*106034/(193851*86354)*p.v)*mix
  · linear_combination h₂ + (10/7*p.u)*hw - (5*65920/(395304*86354)*p.u)*mix

end ResonantPlane

namespace LiftedSection
variable {d : ℕ}
variable (S : LiftedSection d)

def n (p : (Space d)) : ℝ := ⟪S.x p,K (S.cubic p) (S.y p) (S.y p)⟫_ℝ

theorem frame_derivatives {p : (Space d)} (hm : S.IsMixed p) :
    ⟪fderiv ℝ S.x p (S.axis p),S.x p⟫_ℝ =0 ∧ ⟪fderiv ℝ S.y p (S.axis p),S.y p⟫_ℝ =0 ∧
      ⟪fderiv ℝ S.x p (S.axis p),S.y p⟫_ℝ = -⟪fderiv ℝ S.y p (S.axis p),S.x p⟫_ℝ := by
  obtain ⟨_,_,hx,hy⟩ := S.smooth_frame hm
  have hd (q : (Space d)) (hq : S.IsMixed q) := S.plane_data hq
  have hxx := stationary_inner_derivative (hx.differentiableAt (by simp)) (hx.differentiableAt (by simp))
    ((S.eventually_mixed hm).mono fun q hq ↦ show ⟪S.x q,S.x q⟫_ℝ =1 by
      rw [real_inner_self_eq_norm_sq,(hd q hq).1]; norm_num) (S.axis p)
  have hyy := stationary_inner_derivative (hy.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    ((S.eventually_mixed hm).mono fun q hq ↦ show ⟪S.y q,S.y q⟫_ℝ =1 by
      rw [real_inner_self_eq_norm_sq,(hd q hq).2.1]; norm_num) (S.axis p)
  have hxy := stationary_inner_derivative (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    ((S.eventually_mixed hm).mono fun q hq ↦ (hd q hq).2.2.1) (S.axis p)
  rw [show ⟪S.x p,fderiv ℝ S.x p (S.axis p)⟫_ℝ =_ from real_inner_comm _ _] at hxx
  rw [show ⟪S.y p,fderiv ℝ S.y p (S.axis p)⟫_ℝ =_ from real_inner_comm _ _] at hyy
  rw [show ⟪S.x p,fderiv ℝ S.y p (S.axis p)⟫_ℝ =_ from real_inner_comm _ _] at hxy
  exact ⟨by linarith only [hxx],by linarith only [hyy],by linarith only [hxy]⟩

theorem amplitude_rates {p : (Space d)} (hm : S.IsMixed p) :
    S.a p*fderiv ℝ S.u p (S.axis p)= -(1261750/734009)*(S.v p)^2*S.n p ∧
      S.a p*fderiv ℝ S.v p (S.axis p)=(4164755/4490408)*S.u p*S.v p*S.n p := by
  obtain ⟨hu,hv,hx,hy⟩ := S.smooth_frame hm
  obtain ⟨hxn,hyn,hxy,hex,hey,low,six,_⟩ := S.plane_data hm
  obtain ⟨hx₀,hy₀,hmv⟩ := S.frame_derivatives hm
  let W := S.a p*⟪fderiv ℝ S.y p (S.axis p),S.x p⟫_ℝ
  have hr (l : (Space d)) := gradient_frame_transport S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit S.critical
    (fun q hq ↦ (S.positive q hq).ne') hm.1 (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
    ((S.eventually_mixed hm).mono fun _ hq ↦ S.split_gradient hq) l
  have h₁ := hr (S.x p)
  have h₂ := hr (S.y p)
  have hyx : ⟪S.y p,S.x p⟫_ℝ =0 := inner_eq_zero_symm.mp hxy
  have hxx : ⟪S.x p,S.x p⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hxn]; norm_num
  have hyy : ⟪S.y p,S.y p⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hyn]; norm_num
  simp only [hx₀,hy₀,hxx,hyy,hxy,hyx,hmv,mul_zero,mul_one,add_zero,zero_add] at h₁ h₂
  have ex := (S.eigenvectors hm.1).1
  have ey := (S.eigenvectors hm.1).2
  have ax (l : (Space d)) := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hex ex l
  have ay (l : (Space d)) := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hey ey l
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ S.domain := S.isOpen.mem_nhds hm.1
  have hrw := eigen_rotation_coordinate S.isOpen S.smooth S.smoothAxis hm.1 (hy.differentiableAt (by simp))
    (hnear.mono fun q hq ↦ (S.eigenvectors hq).2) ex hyx (S.axis p)
  rw [S.acceleration hm,K_smul_left,real_inner_smul_left] at hrw
  have hcyc : ⟪K (S.field p) (S.x p) (S.y p),S.x p⟫_ℝ =⟪S.y p,K (S.field p) (S.x p) (S.x p)⟫_ℝ :=
    K_selfAdjoint _ _ _ _
  have hZ : ⟪K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.y p),S.x p⟫_ℝ =
      ⟪K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.x p),S.y p⟫_ℝ := by rw [K_selfAdjoint,real_inner_comm]
  rw [hcyc,hZ] at hrw
  apply ResonantPlane.amplitude_rates low six (norm_pos_iff.mpr hm.2.1) (norm_pos_iff.mpr hm.2.2) (w := W)
  · dsimp only [ResonantPlane.ofJet,W,cubic]
    simp only [K_smul_coeff,real_inner_smul_right]
    change (1/5- -1/2)*S.a p*_=_ at hrw
    linear_combination hrw
  · dsimp only [ResonantPlane.ofJet,W]
    rw [← ax,← ay]
    simp only [a]
    linear_combination sectionValue S.field S.axis p*h₁
  · dsimp only [ResonantPlane.ofJet,W]
    rw [← ax,← ay]
    simp only [a]
    linear_combination sectionValue S.field S.axis p*h₂

end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Submodule
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

theorem extend_orthonormal_eigenvectors {d : ℕ} {ι : Type*} [Fintype ι]
    (T : Space d →ₗ[ℝ] Space d) (hT : T.IsSymmetric) (f : ι → Space d) (a : ι → ℝ)
    (hf : Orthonormal ℝ f) (he : ∀ i, T (f i)=a i • f i) :
    ∃ (n : ℕ) (B : OrthonormalBasis (ι ⊕ Fin n) ℝ (Space d)) (s : Fin n → ℝ),
      (∀ i, B (.inl i)=f i) ∧ ∀ i, T (B (.inr i))=s i • B (.inr i) := by
  classical
  let P := span ℝ (range f)
  have hP : ∀ z ∈ P, T z ∈ P := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [he]
      exact P.smul_mem _ (subset_span (mem_range_self i))
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul r x _ hx => simpa using P.smul_mem r hx
  have hi : ∀ z ∈ Pᗮ, T z ∈ Pᗮ := by
    intro z hz
    apply (P.mem_orthogonal _).2
    intro w hw
    rw [← hT w z]
    exact P.inner_right_of_mem_orthogonal (hP w hw) hz
  let n := Module.finrank ℝ Pᗮ
  let H := hT.restrict_invariant hi
  let V : OrthonormalBasis (Fin n) ℝ Pᗮ := H.eigenvectorBasis rfl
  let s : Fin n → ℝ := H.eigenvalues rfl
  let F : ι ⊕ Fin n → Space d := Sum.elim f (fun i ↦ (V i : Space d))
  have horth (i : ι) (j : Fin n) : ⟪f i,(V j : Space d)⟫_ℝ =0 :=
    P.inner_right_of_mem_orthogonal (subset_span (mem_range_self i)) (V j).property
  have hon : Orthonormal ℝ F := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [F] using orthonormal_iff_ite.mp hf i j
      | inr j => simpa [F] using horth i j
    | inr i =>
      cases j with
      | inl j => simpa [F] using (inner_eq_zero_symm.mp (horth j i))
      | inr j =>
        have h := orthonormal_iff_ite.mp V.orthonormal i j
        simpa [F,Submodule.coe_inner] using h
  let Q := span ℝ (range F)
  have hpq : P≤ Q := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact subset_span (mem_range_self (f := F) (Sum.inl i)))
  have hq : Pᗮ≤ Q := by
    intro w hw
    let z : Pᗮ := ⟨w,hw⟩
    have h := congrArg (fun w : Pᗮ ↦ (w : Space d)) (V.sum_repr z)
    change (∑ i, V.repr z i • V i : Pᗮ).val=w at h
    rw [Submodule.coe_sum] at h
    rw [← h]
    exact Q.sum_mem fun i _ ↦ Q.smul_mem _ (subset_span (mem_range_self (f := F) (Sum.inr i)))
  have htop : ⊤≤ Q := by rw [← P.isCompl_orthogonal.sup_eq_top]; exact sup_le hpq hq
  let B := OrthonormalBasis.mk hon htop
  have hB : ⇑B=F := OrthonormalBasis.coe_mk _ _
  refine ⟨n,B,s,fun i ↦ congrFun hB (.inl i),?_⟩
  intro i
  rw [congrFun hB (.inr i)]
  exact congrArg (fun w : Pᗮ ↦ (w : Space d)) (H.apply_eigenvectorBasis (n := n) rfl i)

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem cycle_slots (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v v,e⟫_ℝ = ⟪K c e v,v⟫_ℝ := by
  rw [K_selfAdjoint, K_symm c v e, real_inner_comm]

private theorem cubic_even_part (c : (Cubic d)) (e v : (Space d)) (s t : ℝ) :
    let P := fun x : (Space d) ↦ ⟪K c x x,x⟫_ℝ
    P (s • e + t • v) + P (s • e + (-t) • v) =
      2*s^3*P e + 6*s*t^2*⟪K c e v,v⟫_ℝ := by
  dsimp only
  simp only [K_add_left, K_add_right, K_smul_left, K_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    K_symm c v e, cycle_slots c e v]
  ring

theorem maximizing_axis_spectral_bounds {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖=1 → ⟪K c u u,u⟫_ℝ ≤ a) {e v : (Space d)}
    (he : ‖e‖=1) (hv : ‖v‖=1) (hort : ⟪e,v⟫_ℝ =0) (hmax : ⟪K c e e,e⟫_ℝ =a) :
    -a ≤ ⟪K c e v,v⟫_ℝ ∧ ⟪K c e v,v⟫_ℝ ≤ a/2 := by
  let b := ⟪K c e v,v⟫_ℝ
  have hnorm (z : (Space d)) := cubic_diagonal_norm_bound c a ha diag z
  have hlow := real_inner_le_norm (-K c v v) e
  rw [inner_neg_left, norm_neg, he, mul_one, cycle_slots] at hlow
  have hnv : ‖K c v v‖ ≤ a := by simpa [hv] using hnorm v
  refine ⟨by linarith,?_⟩
  let y := fun t : ℝ ↦ (1-t^2) • e + (2*t) • v
  have hlen (t : ℝ) : ‖y t‖ = 1+t^2 := by
    have h := norm_add_sq_real ((1-t^2) • e) ((2*t) • v)
    simp only [real_inner_smul_left, real_inner_smul_right, hort, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he, hv, mul_one, sq_abs] at h
    change ‖(1-t^2) • e+(2*t) • v‖ = 1+t^2
    nlinarith [norm_nonneg (y t), sq_nonneg t, sq_nonneg (t^2)]
  have hside (t : ℝ) : ⟪K c (y t) (y t),y t⟫_ℝ ≤ a*(1+t^2)^3 := by
    calc
      _ ≤ ‖K c (y t) (y t)‖ * ‖y t‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖y t‖^2) * ‖y t‖ := mul_le_mul_of_nonneg_right (hnorm _) (norm_nonneg _)
      _ = _ := by rw [hlen]; ring
  have heven (t : ℝ) : (1-t^2)^3*a + 12*(1-t^2)*t^2*b ≤ a*(1+t^2)^3 := by
    have h := cubic_even_part c e v (1-t^2) (2*t)
    dsimp only at h
    rw [hmax] at h
    have h₂ := hside (-t)
    simp only [y, neg_sq, mul_neg] at h₂
    have h₁ := hside t
    dsimp [y] at h₁
    dsimp [b]
    linarith only [h,h₁,h₂]
  have hdiv (t : ℝ) (ht : 0< t) : 12*(1-t^2)*b ≤ a*(6+2*t^4) := by
    apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_pos ht)
    linarith only [heven t]
  have h₁ : Tendsto (fun t : ℝ ↦ 12*(1-t^2)*b) (𝓝[>] 0) (𝓝 (12*(1-(0:ℝ)^2)*b)) :=
    (show ContinuousAt (fun t : ℝ ↦ 12*(1-t^2)*b) 0 by fun_prop).continuousWithinAt
  have h₂ : Tendsto (fun t : ℝ ↦ a*(6+2*t^4)) (𝓝[>] 0) (𝓝 (a*(6+2*(0:ℝ)^4))) :=
    (show ContinuousAt (fun t : ℝ ↦ a*(6+2*t^4)) 0 by fun_prop).continuousWithinAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hb := le_of_tendsto_of_tendsto h₁ h₂ (hpos.mono fun t ht ↦ hdiv t ht)
  change b ≤ a/2
  linarith only [hb]

end EuclideanMidpointRigidity
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection

variable {d : ℕ}

structure SpectralFrame (S : LiftedSection d) (p : (Space d)) (ι : Type*) [Fintype ι] where
  basis : OrthonormalBasis (Fin 3 ⊕ ι) ℝ (Space d)
  value : ι → ℝ
  internal : ∀ i, basis (.inl i)=![S.axis p,S.x p,S.y p] i
  external : ∀ i, K (S.cubic p) (S.axis p) (basis (.inr i))=value i • basis (.inr i)

theorem exists_spectral_frame (S : LiftedSection d) {p : (Space d)} (hm : S.IsMixed p) :
    ∃ n : ℕ, Nonempty (SpectralFrame S p (Fin n)) := by
  let f : Fin 3 → (Space d) := ![S.axis p,S.x p,S.y p]
  let T : (Space d) →ₗ[ℝ] (Space d) := ((S.cubic p).val (S.axis p)).toLinearMap
  have hT : T.IsSymmetric := K_selfAdjoint _ _
  obtain ⟨hx,hy,hxy,hex,hey,_,_,_⟩ := S.plane_data hm
  have hf : Orthonormal ℝ f := by
    simp [f,orthonormal_vecCons_iff,Fin.forall_fin_succ,hx,hy,hxy,hex,hey,S.unit _ hm.1]
  let a : Fin 3 → ℝ := ![1,-1/2,1/5]
  have he (i : Fin 3) : T (f i)=a i • f i := by
    fin_cases i
    · exact S.normalized_axis hm.1
    · exact S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).1
    · exact S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).2
  obtain ⟨n,B,s,h₁,h₂⟩ := extend_orthonormal_eigenvectors T hT f a hf he
  exact ⟨n,⟨B,s,h₁,h₂⟩⟩

namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

def w (i : ι) := B.basis (.inr i)

theorem orthonormal : Orthonormal ℝ (Sum.elim ![S.axis p,S.x p,S.y p] B.w) := by
  have h : Sum.elim ![S.axis p,S.x p,S.y p] B.w=⇑B.basis := by
    funext i
    cases i with
    | inl i => exact (B.internal i).symm
    | inr i => rfl
  rw [h]
  exact B.basis.orthonormal

theorem transverse (i : ι) :
    ‖B.w i‖=1 ∧ ⟪S.axis p,B.w i⟫_ℝ =0 ∧ ⟪S.x p,B.w i⟫_ℝ =0 ∧ ⟪S.y p,B.w i⟫_ℝ =0 := by
  have h (j : Fin 3) := B.orthonormal.inner_eq_zero (i := Sum.inl j) (j := Sum.inr i) (by simp)
  exact ⟨B.basis.orthonormal.norm_eq_one (.inr i),h 0,h 1,h 2⟩

theorem physical_eigenvalue (hp : p ∈ S.domain) (i : ι) :
    K (S.field p) (S.axis p) (B.w i)=(B.value i*S.a p) • B.w i := by
  have ha : S.a p≠0 := (S.positive p hp).ne'
  have hD : S.field p=S.a p • S.cubic p := by simp [cubic,smul_smul,ha]
  rw [hD,K_smul_coeff,show K (S.cubic p) (S.axis p) (B.w i)=_ from B.external i,smul_smul,mul_comm]
  rfl

theorem channel_equations (hm : S.IsMixed p) (i : ι) : (S.channel p (B.w i)).Equations (B.value i) :=
  S.channel_equations hm (B.physical_eigenvalue hm.1 i) (B.transverse i).2.2.1 (B.transverse i).2.2.2

theorem value_bounds (hm : S.IsMixed p) (hmax : ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p) (i : ι) :
    -1≤ B.value i ∧ B.value i≤1/2 := by
  obtain ⟨hn,he,_,_⟩ := B.transverse i
  have ha : 0< S.a p := S.positive p hm.1
  have h := maximizing_axis_spectral_bounds ha.le hmax (S.unit p hm.1) hn he
    (show ⟪K (S.field p) (S.axis p) (S.axis p),S.axis p⟫_ℝ =S.a p from rfl)
  rw [B.physical_eigenvalue hm.1 i,real_inner_smul_left,real_inner_self_eq_norm_sq,hn] at h
  constructor
  · apply le_of_mul_le_mul_right (a := S.a p) _ ha
    linarith only [h.1]
  · apply le_of_mul_le_mul_right (a := S.a p) _ ha
    linarith only [h.2]

theorem norm_inequality (hm : S.IsMixed p) (hmax : ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p)
    (α β : ℝ) :
    let t := S.ratio p
    let r := t^2
    let n := ⟪S.x p,K (S.cubic p) (S.y p) (S.y p)⟫_ℝ
    let P := (650/153)*ResonantPlane.k*α^2-2*ResonantPlane.k*α*β+β^2
    let J := -ResonantPlane.k*α^2+2*α*β-(159/1300)*β^2
    let ch := fun i ↦ S.channel p (B.w i)
    (∑ i, (α^2*(ch i).q+2*α*β*(ch i).l+β^2*(ch i).h)^2)+(r*P^2+J^2)*(r*n^2) ≤
      (3/4)*α^4+(11/5)*r*α^2*β^2+(24/25)*r^2*β^4 := by
  obtain ⟨_,_,_,_,_,low,six,_⟩ := S.plane_data hm
  have hu : 0< S.u p := norm_pos_iff.mpr hm.2.1
  have hv : 0< S.v p := norm_pos_iff.mpr hm.2.2
  have hr : S.v p=S.ratio p*S.u p := by simp [ratio,div_mul_cancel₀ _ hu.ne']
  have ha : 0< S.a p := S.positive p hm.1
  have hd (z : (Space d)) (hz : ‖z‖=1) : ⟪K (S.cubic p) z z,z⟫_ℝ ≤1 := by
    rw [cubic,K_smul_coeff,real_inner_smul_left,← div_eq_inv_mul]
    exact (div_le_one ha).mpr (hmax z hz)
  obtain ⟨h₁,h₂,h₃⟩ := ResonantPlane.ratio_coordinates low six hu hv hr
  exact mixed_norm_inequality B.w B.orthonormal hd
    (S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).1) (S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).2)
    h₁ h₂ rfl h₃ α β

end SpectralFrame
end EuclideanMidpointRigidity.LiftedSection
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic

variable {d : ℕ}

def term (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out i j k l : (Space d)) : ℝ :=
  2*⟪K c i (K (J j) k l),out⟫_ℝ +5*⟪K (J (K c i j)) k l,out⟫_ℝ -
    4*⟪K (J i) j (K c k l),out⟫_ℝ

private theorem term_diagonal (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out z : (Space d)) :
    term c J out z z z z=⟪obstruction c J z,out⟫_ℝ := by
  simp only [term,obstruction,inner_sub_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left]
  norm_num

private theorem term_add₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o a b j k l : (Space d)) :
    term c J o (a+b) j k l=term c J o a j k l+term c J o b j k l := by
  simp only [term,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i a b k l : (Space d)) :
    term c J o i (a+b) k l=term c J o i a k l+term c J o i b k l := by
  simp only [term,K_add_right,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j a b l : (Space d)) :
    term c J o i j (a+b) l=term c J o i j a l+term c J o i j b l := by
  simp only [term,K_add_right,K_add_left,inner_add_left]; ring

private theorem term_add₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k a b : (Space d)) :
    term c J o i j k (a+b)=term c J o i j k a+term c J o i j k b := by
  simp only [term,K_add_right,inner_add_left]; ring

private theorem term_neg₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o (-i) j k l= -term c J o i j k l := by
  simp only [term,K_neg_left,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i (-j) k l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j (-k) l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,inner_neg_left]; ring

private theorem term_neg₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j k (-l)= -term c J o i j k l := by
  simp only [term,K_neg_right,inner_neg_left]; ring

def row22 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a b b+F a b a b+F a b b a+F b a a b+F b a b a+F b b a a

def row211 {V : Type*} (F : V → V → V → V → ℝ) (a b c : V) :=
  F a a b c+F a a c b+F a b a c+F a c a b+F a b c a+F a c b a+
  F b a a c+F c a a b+F b a c a+F c a b a+F b c a a+F c b a a

theorem row22_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row22 (term c J o) a b=0 := by
  have h (w : (Space d)) : term c J o w w w w=0 := by rw [term_diagonal,hE,inner_zero_left]
  have h₁ := h (a+b)
  have h₂ := h (a+(-b))
  simp only [term_add₁,term_add₂,term_add₃,term_add₄,term_neg₁,term_neg₂,term_neg₃,term_neg₄] at h₁ h₂
  dsimp only [row22]
  linear_combination h₁/2+h₂/2-h a-h b

theorem row211_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b w : (Space d)) :
    row211 (term c J o) a b w=0 := by
  have h₁ := row22_zero hE o a (b+w)
  have h₂ := row22_zero hE o a b
  have h₃ := row22_zero hE o a w
  simp only [row22,term_add₁,term_add₂,term_add₃,term_add₄] at h₁ h₂ h₃
  dsimp only [row211]
  linear_combination h₁-h₂-h₃

def cubicEntry (c : (Cubic d)) (i j k : (Space d)) := ⟪K c i j,k⟫_ℝ
def jetEntry (J : (Space d) →L[ℝ] (Cubic d)) (i j k l : (Space d)) := cubicEntry (J i) j k l

def contraction {V : Type*} (T : V → V → V → ℝ) (J : V → V → V → V → ℝ)
    (r o i j k l : V) : ℝ :=
  2*T i o r*J j k l r+5*T i j r*J r k l o-4*J i j o r*T k l r

private theorem eval_spatial_sum {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d))
    (J : (Space d) →L[ℝ] (Cubic d)) (v k l o : (Space d)) :
    jetEntry J v k l o=∑ i, ⟪v,B i⟫_ℝ *jetEntry J (B i) k l o := by
  rw [← B.sum_repr' v] at ⊢
  conv_rhs => simp only [B.sum_repr']
  have eval_sum (s : Finset ι) :
      jetEntry J (∑ i ∈ s, ⟪B i,v⟫_ℝ • B i) k l o =
      ∑ i ∈ s, ⟪B i,v⟫_ℝ *jetEntry J (B i) k l o := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [jetEntry,cubicEntry,K]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      simp only [jetEntry,cubicEntry,map_add,map_smul,K_add_coeff,K_smul_coeff,
        inner_add_left,real_inner_smul_left] at ih ⊢
      rw [ih]
  rw [eval_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [real_inner_comm v (B i)])

theorem term_eq_sum {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d))
    (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j k l=∑ r, contraction (cubicEntry c) (jetEntry J) (B r) o i j k l := by
  have hj := eval_spatial_sum B J (K c i j) k l o
  have h₁ := B.sum_inner_mul_inner (K c i o) (K (J j) k l)
  have h₃ := B.sum_inner_mul_inner (K (J i) j o) (K c k l)
  simp only [term,contraction,jetEntry,cubicEntry,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum] at hj ⊢
  rw [K_selfAdjoint c i _ o,K_selfAdjoint (J i) j _ o,hj]
  rw [show ⟪K c i o,K (J j) k l⟫_ℝ =⟪K (J j) k l,K c i o⟫_ℝ from real_inner_comm _ _] at h₁
  rw [show ⟪K (J i) j o,K c k l⟫_ℝ =⟪K c k l,K (J i) j o⟫_ℝ from real_inner_comm _ _] at h₃
  simp_rw [show ∀ r, ⟪B r,K (J j) k l⟫_ℝ =⟪K (J j) k l,B r⟫_ℝ from fun _ ↦ real_inner_comm _ _] at h₁
  simp_rw [show ∀ r, ⟪B r,K c k l⟫_ℝ =⟪K c k l,B r⟫_ℝ from fun _ ↦ real_inner_comm _ _] at h₃
  rw [h₁,h₃]

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

theorem cubicEntry_swap₁ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c j i k := by
  simp only [cubicEntry,K_symm c i j]

theorem cubicEntry_swap₂ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c i k j := by
  simp only [cubicEntry,K_selfAdjoint c i j k]
  exact real_inner_comm _ _

theorem jetEntry_swap₁ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l j i k :=
  cubicEntry_swap₁ _ _ _ _

theorem jetEntry_swap₂ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l i k j :=
  cubicEntry_swap₂ _ _ _ _

def row31 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a a b+F a a b a+F a b a a+F b a a a

theorem row31_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row31 (term c J o) a b=0 := by
  have h := row211_zero hE o a a b
  dsimp only [row211,row31] at h ⊢
  linear_combination h/3

inductive Pattern | twoTwo | twoOneOne | threeOne

def Pattern.eval {V : Type*} (p : Pattern) (F : V → V → V → V → ℝ) (a b c : V) : ℝ :=
  match p with
  | .twoTwo => row22 F a b
  | .twoOneOne => row211 F a b c
  | .threeOne => row31 F a b

def termAt (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (p : Pattern) (r o a b w : (Space d)) : ℝ :=
  p.eval (contraction (cubicEntry c) (jetEntry J) r o) a b w

theorem sum_termAt_eq_zero {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d))
    {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (p : Pattern) (o a b w : (Space d)) :
    ∑ i, termAt c J p (B i) o a b w=0 := by
  have hh : p.eval (term c J o) a b w=0 := by
    cases p with
    | twoTwo => exact row22_zero hE o a b
    | twoOneOne => exact row211_zero hE o a b w
    | threeOne => exact row31_zero hE o a b
  cases p <;> simp only [termAt,Pattern.eval,row22,row211,row31,Finset.sum_add_distrib,term_eq_sum B] at hh ⊢ <;> exact hh

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

structure CoreEntries where
  t : ℝ
  d1 : ℝ
  m : ℝ
  n : ℝ
  d2 : ℝ
  r11 : ℝ
  r12 : ℝ
  r21 : ℝ
  r22 : ℝ
  z11 : ℝ
  z12 : ℝ
  z22 : ℝ
  j1xx : ℝ
  j1xy : ℝ
  j1yy : ℝ
  j2xx : ℝ
  j2xy : ℝ
  j2yy : ℝ
  s111 : ℝ
  s112 : ℝ
  s122 : ℝ
  s222 : ℝ

def CoreEntries.ofJet (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y : (Space d)) (t : ℝ) : CoreEntries :=
  ⟨t,cubicEntry c x x x,cubicEntry c x x y,cubicEntry c x y y,cubicEntry c y y y,
    jetEntry J x e e x,jetEntry J y e e x,jetEntry J x e e y,jetEntry J y e e y,
    jetEntry J e e x x,jetEntry J e e x y,jetEntry J e e y y,
    jetEntry J x e x x,jetEntry J x e x y,jetEntry J x e y y,
    jetEntry J y e x x,jetEntry J y e x y,jetEntry J y e y y,
    jetEntry J e x x x,jetEntry J e x x y,jetEntry J e x y y,jetEntry J e y y y⟩

structure OutsideEntries where
  q : ℝ
  l : ℝ
  h : ℝ
  r1w : ℝ
  rw1 : ℝ
  z1w : ℝ
  r2w : ℝ
  rw2 : ℝ
  z2w : ℝ

def OutsideEntries.ofJet (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y w : (Space d)) : OutsideEntries :=
  ⟨cubicEntry c x x w,cubicEntry c x y w,cubicEntry c y y w,
    jetEntry J w e e x,jetEntry J x e e w,jetEntry J e e x w,
    jetEntry J w e e y,jetEntry J y e e w,jetEntry J e e y w⟩

structure CoreLeading (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y : (Space d)) (t : ℝ) : Prop where
  eee : cubicEntry c e e e=1
  eex : cubicEntry c e e x=0
  eey : cubicEntry c e e y=0
  exx : cubicEntry c e x x= -1/2
  exy : cubicEntry c e x y=0
  eyy : cubicEntry c e y y=1/5
  je : jetEntry J e e e e=0
  jx : jetEntry J x e e e=1
  jy : jetEntry J y e e e=t
  ux : jetEntry J e e e x=7/13
  uy : jetEntry J e e e y=0

structure OutsideLeading (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y w : (Space d)) : Prop where
  ee : cubicEntry c e e w=0
  ex : cubicEntry c e x w=0
  ey : cubicEntry c e y w=0
  jw : jetEntry J w e e e=0
  uw : jetEntry J e e e w=0

private theorem leading_values {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {t : ℝ}
    (hc : K c e e=(1:ℝ) • e) (hx : K c e x=(-1/2:ℝ) • x) (hy : K c e y=(1/5:ℝ) • y)
    (hU : K (J e) e e=(7/13:ℝ) • x) (hg : ∀ w, ⟪K (J w) e e,e⟫_ℝ =⟪x+t • y,w⟫_ℝ)
    (h₀ : ‖e‖=1) (h₁ : ‖x‖=1) (h₂ : ‖y‖=1) (hex : ⟪e,x⟫_ℝ =0) (hey : ⟪e,y⟫_ℝ =0)
    (hxy : ⟪x,y⟫_ℝ =0) : CoreLeading c J e x y t := by
  have hxe := inner_eq_zero_symm.mp hex
  have hyx := inner_eq_zero_symm.mp hxy
  constructor <;> simp only [jetEntry,cubicEntry,hc,hx,hy,hU,hg,inner_add_left,real_inner_smul_left,
    one_smul,real_inner_self_eq_norm_sq,h₀,h₁,h₂,hex,hey,hxy,hxe,hyx] <;> ring

theorem core_leading (S : LiftedSection d) {p : (Space d)} (hm : S.IsMixed p) :
    CoreLeading (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p) (S.ratio p) := by
  obtain ⟨hx,hy,hxy,hex,hey,_,_,_⟩ := S.plane_data hm
  obtain ⟨hU,hg⟩ := S.normalized_jet_data hm
  exact leading_values (S.normalized_axis hm.1) (S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).1)
    (S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).2) hU hg (S.unit p hm.1) hx hy hex hey hxy

theorem outside_leading (S : LiftedSection d) {p : (Space d)} (hm : S.IsMixed p) {w : (Space d)}
    (he : ⟪S.axis p,w⟫_ℝ =0) (hx : ⟪S.x p,w⟫_ℝ =0) (hy : ⟪S.y p,w⟫_ℝ =0) :
    OutsideLeading (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p) w := by
  obtain ⟨hU,hg⟩ := S.normalized_jet_data hm
  have h₁ := S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).1
  have h₂ := S.normalized_eigenvector hm.1 (S.eigenvectors hm.1).2
  constructor <;> simp only [jetEntry,cubicEntry,S.normalized_axis hm.1,h₁,h₂,hU,hg,one_smul,
    inner_add_left,real_inner_smul_left,he,hx,hy] <;> ring

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

namespace ResonantPlane

def rescale (p : ResonantPlane) (s : ℝ) : ResonantPlane :=
  ⟨s*p.u,s*p.v,p.t111,p.t112,p.t122,p.t222,s*p.r11,s*p.r12,s*p.r21,s*p.r22,s*p.z11,s*p.z12,s*p.z22⟩

theorem LowRows.rescale {p : ResonantPlane} (h : p.LowRows) (s : ℝ) : (p.rescale s).LowRows := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  constructor <;> dsimp only [ResonantPlane.rescale]
  · linear_combination s*a
  · linear_combination s*b
  · linear_combination s*c
  · linear_combination s*d
  · linear_combination s*e
  · linear_combination s*f
  · linear_combination s*g
  · linear_combination s*i
  · linear_combination s*j

theorem scalarSixth_rescale (p : ResonantPlane) (s : ℝ) : (p.rescale s).scalarSixth=s^3*p.scalarSixth := by
  dsimp only [rescale,scalarSixth]; ring

local instance (d : ℕ) : AddMonoid (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid

theorem rescale_ofJet {d : ℕ} (c : Cubic d) (J : Space d →L[ℝ] Cubic d) (e x y : Space d) (u v s : ℝ) :
    (ofJet c J e x y u v).rescale s=ofJet c (s • J) e x y (s*u) (s*v) := by
  simp only [rescale,ofJet,smul_apply,K_smul_coeff,real_inner_smul_left]

end ResonantPlane

namespace Quartic.CoreEntries

def plane (p : CoreEntries) : ResonantPlane :=
  ⟨1,p.t,p.d1,p.m,p.n,p.d2,p.r11,p.r12,p.r21,p.r22,p.z11,p.z12,p.z22⟩

theorem plane_eq {d : ℕ} (c : Cubic d) (J : Space d →L[ℝ] Cubic d) (e x y : Space d) (t : ℝ) :
    (ofJet c J e x y t).plane=ResonantPlane.ofJet c J e x y 1 t := by
  simp only [plane,ofJet,ResonantPlane.ofJet,jetEntry,cubicEntry]
  congr 1 <;> first | exact real_inner_comm _ _ | rw [K_symm c x y,K_selfAdjoint]

structure Normalized (p : CoreEntries) : Prop where
  d1 : p.d1=(650/153)*ResonantPlane.k*p.t^2*p.n
  m : p.m= -ResonantPlane.k*p.t*p.n
  d2 : p.t*p.d2= -(159/1300)*p.n
  r11 : p.r11=(70/153)*p.t*p.m
  r12 : p.r12= -(5/7059)*(634*p.m+1677*p.t*p.n)
  r21 : p.r21= -(5/4706)*(1076*p.m+1755*p.t*p.n)
  r22 : p.r22= -(21/104)*p.n
  z11 : p.z11=(175/153)*p.t*p.m
  z12 : p.z12= -(5/28236)*(5704*p.m+8385*p.t*p.n)
  z22 : p.z22= -(7/26)*p.n

theorem normalized_of_plane {p : CoreEntries} (ht : 0< p.t)
    (hl : p.plane.LowRows) (hs : p.plane.scalarSixth=0) : p.Normalized := by
  obtain ⟨a,b,c⟩ := ResonantPlane.ratio_coordinates hl hs (by norm_num [plane]) ht (t := p.t) (by simp [plane])
  obtain ⟨_,_,d,e,f,g,i,j,k⟩ := hl.solve
  dsimp only [plane] at a b c d e f g i j k
  exact ⟨a,b,c,d,by linarith only [e],by linarith only [f],by linarith only [g],
    i,by linarith only [j],by linarith only [k]⟩

end Quartic.CoreEntries

namespace LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

def core (p : Space d) : CoreEntries :=
  CoreEntries.ofJet (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p) (S.ratio p)

theorem normalized_entries {p : Space d} (hm : S.IsMixed p) : (S.core p).Normalized := by
  obtain ⟨_,_,_,_,_,hl,hs,_⟩ := S.plane_data hm
  have hu : 0< S.u p := norm_pos_iff.mpr hm.2.1
  have hv : 0< S.v p := norm_pos_iff.mpr hm.2.2
  have hc := hl.rescale (S.u p)⁻¹
  have h₆ := ResonantPlane.scalarSixth_rescale
    (ResonantPlane.ofJet (S.cubic p) (fderiv ℝ S.field p) (S.axis p) (S.x p) (S.y p) (S.u p) (S.v p)) (S.u p)⁻¹
  rw [hs,mul_zero] at h₆
  have ht : (S.u p)⁻¹*S.v p=S.ratio p := by rw [ratio,div_eq_inv_mul]
  rw [ResonantPlane.rescale_ofJet,inv_mul_cancel₀ hu.ne',ht] at hc h₆
  apply CoreEntries.normalized_of_plane (p := S.core p) (div_pos hv hu)
  · rw [core,CoreEntries.plane_eq]; exact hc
  · rw [core,CoreEntries.plane_eq]; exact h₆

end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

local instance (d : ℕ) : AddMonoid (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid

local instance (d : ℕ) : AddZeroClass (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid.toAddZeroClass

def axisLine (p : (Space d)) (t : ℝ) : (Space d) := p+t • ((S.a p/S.u p) • S.axis p)

@[simp] theorem axisLine_zero (p : (Space d)) : S.axisLine p 0=p := by simp [axisLine]

theorem axisLine_derivative (p : (Space d)) : HasDerivAt (S.axisLine p) ((S.a p/S.u p) • S.axis p) 0 := by
  change HasDerivAt (fun t : ℝ ↦ p+t • ((S.a p/S.u p) • S.axis p)) _ _
  simpa using
    ((hasDerivAt_id (0:ℝ)).smul_const ((S.a p/S.u p) • S.axis p)).const_add p

def rate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (Space d) → V) (p : (Space d)) :=
  deriv (f ∘ S.axisLine p) 0

theorem along_axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Space d) → V} {p : (Space d)}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (f ∘ S.axisLine p) ((S.a p/S.u p) • fderiv ℝ f p (S.axis p)) 0 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (S.axisLine_derivative p) (S.axisLine_zero p).symm
  simpa only [map_smul] using h

theorem along_axis_rate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Space d) → V} {p : (Space d)}
    (hf : DifferentiableAt ℝ f p) : HasDerivAt (f ∘ S.axisLine p) (S.rate f p) 0 :=
  (S.along_axis hf).differentiableAt.hasDerivAt

theorem rate_a {p : (Space d)} (hp : p ∈ S.domain) : HasDerivAt (S.a ∘ S.axisLine p) 0 0 := by
  have h := S.along_axis (((contDiffOn_sectionValue S.smooth S.smoothAxis).contDiffAt
    (S.isOpen.mem_nhds hp)).differentiableAt (by simp))
  simpa only [a,critical_section_value_along_axis S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit hp
    (S.positive _ hp).ne' (S.critical _ hp),smul_zero] using h

theorem rate_cubic {p : (Space d)} (hm : S.IsMixed p) :
    HasDerivAt (S.cubic ∘ S.axisLine p) (S.jet p (S.axis p)) 0 := by
  have h := S.along_axis ((S.smooth.contDiffAt (S.isOpen.mem_nhds hm.1)).differentiableAt (by simp))
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  have hh := ((S.rate_a hm.1).inv (show (S.a ∘ S.axisLine p) 0≠0 by simpa only [Function.comp_apply,axisLine_zero] using ha)).smul h
  change HasDerivAt (S.cubic ∘ S.axisLine p) _ 0 at hh
  change HasDerivAt _ ((S.u p)⁻¹ • fderiv ℝ S.field p (S.axis p)) _
  simpa only [Pi.inv_apply,Function.comp_apply,axisLine_zero,neg_zero,zero_div,zero_smul,add_zero,
    smul_smul,div_eq_mul_inv,zero_mul,← mul_assoc,inv_mul_cancel₀ ha,one_mul] using hh

theorem ratio_rates {p : (Space d)} (hm : S.IsMixed p) :
    S.rate S.u p/S.u p= -(1261750/734009)*(S.ratio p)^2*S.n p ∧
      S.rate S.ratio p=S.ratio p*S.n p*(4164755/4490408+(1261750/734009)*(S.ratio p)^2) := by
  obtain ⟨hu,hv,_,_⟩ := S.smooth_frame hm
  have du := S.along_axis (hu.differentiableAt (by simp))
  have dv := S.along_axis (hv.differentiableAt (by simp))
  have hn : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have dt := dv.div du (show (S.u ∘ S.axisLine p) 0≠0 by simpa only [Function.comp_apply,axisLine_zero] using hn)
  change HasDerivAt (S.ratio ∘ S.axisLine p) _ 0 at dt
  obtain ⟨h₁,h₂⟩ := S.amplitude_rates hm
  simp only [Function.comp_apply,axisLine_zero,smul_eq_mul] at dt
  constructor
  · rw [rate,du.deriv,smul_eq_mul,ratio]
    linear_combination (norm := (field_simp [hn] <;> ring)) (S.u p)⁻¹^2*h₁
  · rw [rate,dt.deriv,ratio]
    linear_combination (norm := (field_simp [hn] <;> ring)) (S.u p)⁻¹^2*h₂ -
      (S.v p*(S.u p)⁻¹^3)*h₁

def shape (f g h : (Space d) → (Space d)) (p : (Space d)) : ℝ := cubicEntry (S.cubic p) (f p) (g p) (h p)

theorem shape_derivative {p : (Space d)} (hm : S.IsMixed p) {f g h : (Space d) → (Space d)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    HasDerivAt (S.shape f g h ∘ S.axisLine p)
      (jetEntry (S.jet p) (S.axis p) (f p) (g p) (h p)+
       cubicEntry (S.cubic p) (S.rate f p) (g p) (h p)+
       cubicEntry (S.cubic p) (f p) (S.rate g p) (h p)+
       cubicEntry (S.cubic p) (f p) (g p) (S.rate h p)) 0 := by
  have hk := hasDerivAt_K (S.rate_cubic hm) (S.along_axis_rate hf) (S.along_axis_rate hg)
  have hd := hk.inner ℝ (S.along_axis_rate hh)
  simp only [Function.comp_apply,axisLine_zero,inner_add_left] at hd
  change HasDerivAt _ (⟪K _ _ _,_⟫_ℝ +⟪K _ _ _,_⟫_ℝ +⟪K _ _ _,_⟫_ℝ +⟪K _ _ _,_⟫_ℝ) _
  convert hd using 1 <;> first | rfl | ring

end EuclideanMidpointRigidity.LiftedSection
end
end

section

noncomputable section
open Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

theorem shape_n (p : (Space d)) : S.shape S.x S.y S.y p=S.n p := by
  unfold shape cubicEntry n
  rw [K_symm (S.cubic p) (S.x p) (S.y p),K_selfAdjoint]

def ratioSource (t n : ℝ) := t^2*n^2*(4164755/4490408+(1261750/734009)*t^2)

theorem differentiated_relations {p : (Space d)} (hm : S.IsMixed p) :
    let t := S.ratio p
    let N := S.shape S.x S.y S.y
    let M := S.shape S.x S.x S.y
    let X := S.shape S.x S.x S.x
    let Y := S.shape S.y S.y S.y
    let k := ResonantPlane.k
    let src := ratioSource t (N p)
    t*S.rate M p+k*(t^2*S.rate N p)+k*src=0 ∧
    S.rate X p-(650/153)*k*(t^2*S.rate N p)-2*(650/153)*k*src=0 ∧
    t^3*S.rate Y p+(159/1300)*(t^2*S.rate N p)-(159/1300)*src=0 := by
  let M := S.shape S.x S.x S.y
  let N := S.shape S.x S.y S.y
  let X := S.shape S.x S.x S.x
  let Y := S.shape S.y S.y S.y
  let t := S.ratio p
  let k := ResonantPlane.k
  obtain ⟨hu,hv,hx,hy⟩ := S.smooth_frame hm
  have dx := hx.differentiableAt (by simp)
  have dy := hy.differentiableAt (by simp)
  have dm : HasDerivAt (M ∘ S.axisLine p) (S.rate M p) 0 := (S.shape_derivative hm dx dx dy).differentiableAt.hasDerivAt
  have dn : HasDerivAt (N ∘ S.axisLine p) (S.rate N p) 0 := (S.shape_derivative hm dx dy dy).differentiableAt.hasDerivAt
  have dX : HasDerivAt (X ∘ S.axisLine p) (S.rate X p) 0 := (S.shape_derivative hm dx dx dx).differentiableAt.hasDerivAt
  have dY : HasDerivAt (Y ∘ S.axisLine p) (S.rate Y p) 0 := (S.shape_derivative hm dy dy dy).differentiableAt.hasDerivAt
  have dr : DifferentiableAt ℝ S.ratio p :=
    (hv.div hu (show S.u p≠0 from (norm_pos_iff.mpr hm.2.1).ne')).differentiableAt (by simp)
  have dt := S.along_axis_rate dr
  have near : ∀ᶠ z in 𝓝 (0:ℝ), S.IsMixed (S.axisLine p z) :=
    (S.axisLine_derivative p).continuousAt (S.axisLine_zero p ▸ S.eventually_mixed hm)
  have eqm : ∀ᶠ z in 𝓝 (0:ℝ), M (S.axisLine p z)= -k*(S.ratio (S.axisLine p z)*N (S.axisLine p z)) := by
    filter_upwards [near] with z hz
    have h := (S.normalized_entries hz).m
    change M _= -k*S.ratio _*N _ at h
    linear_combination h
  have eqx : ∀ᶠ z in 𝓝 (0:ℝ), X (S.axisLine p z)= ((650/153)*k)*
      (S.ratio (S.axisLine p z)*S.ratio (S.axisLine p z)*N (S.axisLine p z)) := by
    filter_upwards [near] with z hz
    have h := (S.normalized_entries hz).d1
    change X _= (650/153)*k*(S.ratio _)^2*N _ at h
    linear_combination h
  have eqy : ∀ᶠ z in 𝓝 (0:ℝ), S.ratio (S.axisLine p z)*Y (S.axisLine p z)= -(159/1300)*N (S.axisLine p z) :=
    near.mono fun _ hz ↦ (S.normalized_entries hz).d2
  have e₁ := dm.unique (((dt.mul dn).const_mul (-k)).congr_of_eventuallyEq eqm)
  have e₂ := dX.unique ((((dt.mul dt).mul dn).const_mul ((650/153)*k)).congr_of_eventuallyEq eqx)
  have e₃ := (dt.mul dY).unique ((dn.const_mul (-(159/1300))).congr_of_eventuallyEq eqy)
  have h := (S.ratio_rates hm).2
  rw [← S.shape_n p] at h
  change S.rate S.ratio p=t*N p*(4164755/4490408+(1261750/734009)*t^2) at h
  simp only [Pi.mul_apply,Function.comp_apply,axisLine_zero] at e₁ e₂ e₃
  rw [h] at e₁ e₂ e₃
  change t*S.rate M p+k*(t^2*S.rate N p)+k*ratioSource t (N p)=0 ∧
    S.rate X p-(650/153)*k*(t^2*S.rate N p)-2*(650/153)*k*ratioSource t (N p)=0 ∧
    t^3*S.rate Y p+(159/1300)*(t^2*S.rate N p)-(159/1300)*ratioSource t (N p)=0
  have hy₀ : t*Y p= -(159/1300)*N p := (S.normalized_entries hm).d2
  dsimp only [t,ratioSource] at *
  exact ⟨by linear_combination S.ratio p*e₁,by linear_combination e₂,
    by linear_combination (S.ratio p)^2*e₃-(S.ratio p)^2*N p*(4164755/4490408+(1261750/734009)*(S.ratio p)^2)*hy₀⟩

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ}
variable (S : LiftedSection d)

def axisDerivative (p l : (Space d)) := (S.a p/S.u p) • fderiv ℝ S.axis p l

theorem axisDerivative_normal {p : (Space d)} (hm : S.IsMixed p) (l : (Space d)) :
    ⟪S.axis p,S.axisDerivative p l⟫_ℝ =0 := by
  have he := (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hm.1)).differentiableAt (by simp)
  have hn : ∀ᶠ q in 𝓝 p, ‖S.axis q‖=1 :=
    (show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hm.1).mono (fun q hq ↦ S.unit q hq)
  have h := stationary_inner_derivative he he (hn.mono fun q hq ↦ show ⟪S.axis q,S.axis q⟫_ℝ =1 by
    rw [real_inner_self_eq_norm_sq,hq]; norm_num) l
  rw [show ⟪fderiv ℝ S.axis p l,S.axis p⟫_ℝ =⟪S.axis p,fderiv ℝ S.axis p l⟫_ℝ from real_inner_comm _ _] at h
  rw [axisDerivative,real_inner_smul_right,show ⟪S.axis p,fderiv ℝ S.axis p l⟫_ℝ =0 by linarith only [h],mul_zero]

theorem axisDerivative_coordinate {p : (Space d)} (hm : S.IsMixed p) {w : (Space d)} {s : ℝ}
    (hor : ⟪S.axis p,w⟫_ℝ =0) (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) (l : (Space d)) :
    (1-2*s)*⟪w,S.axisDerivative p l⟫_ℝ =jetEntry (S.jet p) l (S.axis p) (S.axis p) w := by
  have h := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical hm.1 hor hw l
  change S.a p*(1-2*s)*_= _ at h
  simp only [axisDerivative,jet,jetEntry,cubicEntry,smul_apply,K_smul_coeff,real_inner_smul_left,
    real_inner_smul_right,show ⟪w,fderiv ℝ S.axis p l⟫_ℝ =⟪fderiv ℝ S.axis p l,w⟫_ℝ from real_inner_comm _ _]
  linear_combination (S.u p)⁻¹*h

theorem normalized_diagonal_rate {p : (Space d)} (hm : S.IsMixed p) {f : (Space d) → (Space d)} {b : ℝ}
    (hf : DifferentiableAt ℝ f p) (hu : ‖f p‖=1)
    (he : ∀ᶠ q in 𝓝 p, K (S.field q) (S.axis q) (f q)=(b*S.a q) • f q) (l : (Space d)) :
    jetEntry (S.jet p) l (S.axis p) (f p) (f p)=
      b*⟪S.x p+S.ratio p • S.y p,l⟫_ℝ -cubicEntry (S.cubic p) (f p) (f p) (S.axisDerivative p l) := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,f p⟫_ℝ) (eigen_section_derivative S.isOpen S.smooth S.smoothAxis hm.1 hf he l)
  have hff : ⟪f p,f p⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have heq : K (S.field p) (S.axis p) (f p)=(b*sectionValue S.field S.axis p) • f p := he.self_of_nhds
  simp only [inner_add_left,real_inner_smul_left,K_selfAdjoint (S.field p) (S.axis p) (fderiv ℝ f p l) (f p),
    heq,real_inner_smul_right,hff,mul_one] at h
  have hsym : ⟪K (S.field p) (fderiv ℝ S.axis p l) (f p),f p⟫_ℝ =⟪K (S.field p) (f p) (f p),fderiv ℝ S.axis p l⟫_ℝ := by
    rw [K_symm,K_selfAdjoint,real_inner_comm]
  have hsplit := S.split_gradient hm
  unfold a at hsplit
  rw [hsym,← inner_gradient_left (f := sectionValue S.field S.axis),hsplit] at h
  simp only [inner_add_left,real_inner_smul_left] at h
  have hn : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  simp only [jetEntry,cubicEntry,jet,cubic,axisDerivative,ratio,smul_apply,K_smul_coeff,inner_add_left,
    real_inner_smul_left,real_inner_smul_right]
  linear_combination (norm := (field_simp [hn,ha]; ring)) (S.u p)⁻¹*h

namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

theorem expand_diagonal {f : (Space d) → (Space d)} {b : ℝ} (hm : S.IsMixed p)
    (hf : DifferentiableAt ℝ f p) (hu : ‖f p‖=1)
    (he : ∀ᶠ q in 𝓝 p, K (S.field q) (S.axis q) (f q)=(b*S.a q) • f q) (l : (Space d)) :
    let c := S.cubic p
    let J := S.jet p
    let e := S.axis p
    let x := S.x p
    let y := S.y p
    jetEntry J l e (f p) (f p)=b*⟪x+S.ratio p • y,l⟫_ℝ -
      (cubicEntry c (f p) (f p) x*jetEntry J l e e x/2+
       (5/3)*cubicEntry c (f p) (f p) y*jetEntry J l e e y+
       ∑ i, cubicEntry c (f p) (f p) (B.w i)*⟪B.w i,S.axisDerivative p l⟫_ℝ) := by
  obtain ⟨_,_,_,hex,hey,_,_,_⟩ := S.plane_data hm
  have hx := S.axisDerivative_coordinate hm hex (S.eigenvectors hm.1).1 l
  have hy := S.axisDerivative_coordinate hm hey (S.eigenvectors hm.1).2 l
  have hx' : ⟪S.x p,S.axisDerivative p l⟫_ℝ =jetEntry (S.jet p) l (S.axis p) (S.axis p) (S.x p)/2 := by
    linarith only [hx]
  have hy' : ⟪S.y p,S.axisDerivative p l⟫_ℝ =5/3*jetEntry (S.jet p) l (S.axis p) (S.axis p) (S.y p) := by
    linarith only [hy]
  have h := B.basis.sum_inner_mul_inner (K (S.cubic p) (f p) (f p)) (S.axisDerivative p l)
  rw [Fintype.sum_sum_type,Fin.sum_univ_three] at h
  simp only [B.internal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  let k := K (S.cubic p) (f p) (f p)
  let v := S.axisDerivative p l
  change ⟪k,S.axis p⟫_ℝ *⟪S.axis p,v⟫_ℝ +⟪k,S.x p⟫_ℝ *⟪S.x p,v⟫_ℝ +
    ⟪k,S.y p⟫_ℝ *⟪S.y p,v⟫_ℝ +(∑ i, ⟪k,B.w i⟫_ℝ *⟪B.w i,v⟫_ℝ)=⟪k,v⟫_ℝ at h
  dsimp only [k,v] at h
  rw [S.axisDerivative_normal hm,hx',hy',mul_zero,zero_add] at h
  dsimp only
  rw [S.normalized_diagonal_rate hm hf hu he l]
  dsimp only [cubicEntry]
  linear_combination h

end SpectralFrame
end EuclideanMidpointRigidity.LiftedSection
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

inductive HighRow
  | oneNormal
  | oneTangent
  | twoNormal
  | twoTangent
  | xxyNormal
  | xxyFirst
  | xxySecond
  | xyyNormal
  | xyySecond
  | xyyFirst

def HighRow.test (r : HighRow) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e x y w : (Space d)) : ℝ :=
  match r with
  | .oneNormal => termAt c J .threeOne w e x e e
  | .oneTangent => termAt c J .twoTwo w x e x x
  | .twoNormal => termAt c J .threeOne w e y e e
  | .twoTangent => termAt c J .twoTwo w y e y y
  | .xxyNormal => termAt c J .twoOneOne w e x e y
  | .xxyFirst => termAt c J .twoOneOne w x e x y
  | .xxySecond => termAt c J .twoTwo w y e x x
  | .xyyNormal => termAt c J .twoOneOne w e y e x
  | .xyySecond => termAt c J .twoOneOne w y e y x
  | .xyyFirst => termAt c J .twoTwo w x e y y

def HighRow.core (r : HighRow) (p : CoreEntries) : ℝ :=
  match r with
  | .oneNormal => 6*p.d1*p.r11 - 4*p.d1*p.z11 - p.j1xx + 10*p.m*p.r12 - 4*p.m*p.r21 - 4*p.m*p.z12 - p.s111 + 5/13
  | .oneTangent => 7*p.d1*p.r11 - 12*p.j1xx + 5*p.m*p.r12 + 2*p.m*p.r21 + 8*p.s111 - 61/26
  | .twoNormal => 6*p.d2*p.r22 - 4*p.d2*p.z22 + 16*p.j2yy/5 - 4*p.n*p.r12 + 10*p.n*p.r21 - 4*p.n*p.z12 + 2*p.s222/5 - 4*p.t/5
  | .twoTangent => 7*p.d2*p.r22 - 4*p.j2yy/5 + 2*p.n*p.r12 + 5*p.n*p.r21 + 19*p.s222/5 + 2*p.t/5
  | .xxyNormal => -4*p.d1*p.r12 + 10*p.d1*p.r21 - 4*p.d1*p.z12 - 24*p.j1xy/5 + 6*p.j2xx + 12*p.m*p.r11 + 6*p.m*p.r22 - 8*p.m*p.z11 - 4*p.m*p.z22 + 20*p.n*p.r12 - 8*p.n*p.r21 - 8*p.n*p.z12 - 8*p.s112/5 + 2*p.t
  | .xxyFirst => 2*p.d1*p.r12 + 4*p.d1*p.z12 - 88*p.j1xy/5 + 2*p.j2xx + 12*p.m*p.r11 + 2*p.m*p.r22 - 4*p.m*p.z11 + 4*p.m*p.z22 + 10*p.n*p.r12 + 2*p.n*p.r21 - 4*p.n*p.z12 + 52*p.s112/5 - p.t
  | .xxySecond => 5*p.d1*p.r21 - 4*p.d1*p.z12 - 46*p.j1xy/5 + 2*p.m*p.r11 + 5*p.m*p.r22 + 4*p.m*p.z11 - 4*p.m*p.z22 + 2*p.n*p.r21 + 4*p.n*p.z12 + 47*p.s112/5
  | .xyyNormal => 10*p.d2*p.r12 - 4*p.d2*p.r21 - 4*p.d2*p.z12 - 19*p.j1yy/5 + 46*p.j2xy/5 - 8*p.m*p.r12 + 20*p.m*p.r21 - 8*p.m*p.z12 + 6*p.n*p.r11 + 12*p.n*p.r22 - 4*p.n*p.z11 - 8*p.n*p.z22 - p.s122/5 - 2/13
  | .xyySecond => 2*p.d2*p.r21 + 4*p.d2*p.z12 - 74*p.j1yy/5 + 24*p.j2xy/5 + 2*p.m*p.r12 + 10*p.m*p.r21 - 4*p.m*p.z12 + 2*p.n*p.r11 + 12*p.n*p.r22 + 4*p.n*p.z11 - 4*p.n*p.z22 + 66*p.s122/5 + 54/65
  | .xyyFirst => 5*p.d2*p.r12 - 4*p.d2*p.z12 - 18*p.j2xy/5 + 2*p.m*p.r12 + 4*p.m*p.z12 + 5*p.n*p.r11 + 2*p.n*p.r22 - 4*p.n*p.z11 + 4*p.n*p.z22 + 12*p.s122/5 + 7/65

def HighRow.outside (r : HighRow) (p : OutsideEntries) : ℝ :=
  match r with
  | .oneNormal => 10*p.q*p.r1w - 4*p.q*p.rw1 - 4*p.q*p.z1w
  | .oneTangent => 5*p.q*p.r1w + 2*p.q*p.rw1
  | .twoNormal => 10*p.h*p.r2w - 4*p.h*p.rw2 - 4*p.h*p.z2w
  | .twoTangent => 5*p.h*p.r2w + 2*p.h*p.rw2
  | .xxyNormal => 20*p.l*p.r1w - 8*p.l*p.rw1 - 8*p.l*p.z1w + 10*p.q*p.r2w - 4*p.q*p.rw2 - 4*p.q*p.z2w
  | .xxyFirst => 10*p.l*p.r1w + 2*p.l*p.rw1 - 4*p.l*p.z1w + 2*p.q*p.rw2 + 4*p.q*p.z2w
  | .xxySecond => 2*p.l*p.rw1 + 4*p.l*p.z1w + 5*p.q*p.r2w - 4*p.q*p.z2w
  | .xyyNormal => 10*p.h*p.r1w - 4*p.h*p.rw1 - 4*p.h*p.z1w + 20*p.l*p.r2w - 8*p.l*p.rw2 - 8*p.l*p.z2w
  | .xyySecond => 2*p.h*p.rw1 + 4*p.h*p.z1w + 10*p.l*p.r2w + 2*p.l*p.rw2 - 4*p.l*p.z2w
  | .xyyFirst => 5*p.h*p.r1w - 4*p.h*p.z1w + 2*p.l*p.rw2 + 4*p.l*p.z2w

set_option maxHeartbeats 1200000 in
theorem HighRow.core_eq (r : HighRow) {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {t : ℝ}
    (hc : CoreLeading c J e x y t) :
    r.test c J e x y e+r.test c J e x y x+r.test c J e x y y=r.core (CoreEntries.ofJet c J e x y t) := by
  obtain ⟨a,b,f,g,h,i,j,k,l,m,n⟩ := hc
  cases r <;> dsimp only [test,termAt,Pattern.eval,row22,row211,row31,contraction,core,CoreEntries.ofJet]
  all_goals
    simp only [cubicEntry_swap₁,cubicEntry_swap₂,jetEntry_swap₁,jetEntry_swap₂] at *
    simp only [a,b,f,g,h,i,k,l,m,n]
    ring

set_option maxHeartbeats 1200000 in
theorem HighRow.outside_eq (r : HighRow) {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y w : (Space d)}
    (hc : OutsideLeading c J e x y w) :
    r.test c J e x y w=r.outside (OutsideEntries.ofJet c J e x y w) := by
  obtain ⟨a,b,f,g,h⟩ := hc
  cases r <;> dsimp only [test,termAt,Pattern.eval,row22,row211,row31,contraction,outside,OutsideEntries.ofJet]
  all_goals
    simp only [cubicEntry_swap₁,jetEntry_swap₁,jetEntry_swap₂] at *
    simp only [a,b,f]
    ring

theorem HighRow.sum_zero (r : HighRow) {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : LiftedSection.SpectralFrame S p ι) :
    let c := S.cubic p
    let J := S.jet p
    let e := S.axis p
    let x := S.x p
    let y := S.y p
    r.core (CoreEntries.ofJet c J e x y (S.ratio p))+
      ∑ i, r.outside (OutsideEntries.ofJet c J e x y (B.w i))=0 := by
  let g := r.test (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p)
  have hz : ∑ i, g (B.basis i)=0 := by
    cases r <;> apply sum_termAt_eq_zero B.basis (S.normalized_obstruction hm.1)
  rw [Fintype.sum_sum_type,Fin.sum_univ_three] at hz
  simp only [B.internal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hz
  change g (S.axis p)+g (S.x p)+g (S.y p)+(∑ i, g (B.w i))=0 at hz
  dsimp only [g] at hz
  rw [r.core_eq (core_leading S hm)] at hz
  have hw (i : ι) := r.outside_eq (outside_leading S hm (B.transverse i).2.1
    (B.transverse i).2.2.1 (B.transverse i).2.2.2)
  simpa only [hw] using hz

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Quartic

def MixedChannel.unscaled (v : MixedChannel) (t : ℝ) : OutsideEntries :=
  ⟨v.q,v.l/t,v.h/t^2,v.r1w,v.rw1,v.z1w,v.r2w/t,v.rw2/t,v.z2w/t⟩

namespace LiftedSection.SpectralFrame
variable {d : ℕ} {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

def entries (i : ι) : OutsideEntries :=
  (S.channel p (B.w i)).unscaled (S.ratio p)

theorem entries_eq (hm : S.IsMixed p) (i : ι) :
    B.entries i=OutsideEntries.ofJet (S.cubic p) (S.jet p) (S.axis p) (S.x p) (S.y p) (B.w i) := by
  have ht : S.ratio p≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  dsimp only [entries,channel,MixedChannel.unscaled,MixedChannel.ofJet,OutsideEntries.ofJet,jetEntry,cubicEntry]
  simp only [mul_div_cancel_left₀ _ ht,mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
  congr 1 <;> exact real_inner_comm _ _

theorem high_equations (hm : S.IsMixed p) (r : HighRow) :
    r.core (S.core p)+∑ i, r.outside (B.entries i)=0 := by
  simpa only [core,B.entries_eq hm] using r.sum_zero hm B

theorem axis_product (hm : S.IsMixed p) (i : ι) {z : (Space d)} (hz : z=S.x p ∨ z=S.y p) (l : (Space d)) :
    cubicEntry (S.cubic p) z z (B.w i)*⟪B.w i,S.axisDerivative p l⟫_ℝ =
    cubicEntry (S.cubic p) z z (B.w i)*jetEntry (S.jet p) l (S.axis p) (S.axis p) (B.w i)/(1-2*B.value i) := by
  have h := S.axisDerivative_coordinate hm (B.transverse i).2.1 (B.physical_eigenvalue hm.1 i) l
  by_cases hs : 1-2*B.value i=0
  · have he : B.value i=1/2 := by linarith only [hs]
    have hw := B.physical_eigenvalue hm.1 i
    rw [he] at hw
    obtain ⟨hq,_,hh,_,_,_,_,_,_,_,_⟩ := S.null_channel hm hw (B.transverse i).2.1
      (B.transverse i).2.2.1 (B.transverse i).2.2.2
    have hq' := congrArg OutsideEntries.q (B.entries_eq hm i)
    have hh' := congrArg OutsideEntries.h (B.entries_eq hm i)
    change (S.channel p (B.w i)).q=cubicEntry _ _ _ _ at hq'
    change (S.channel p (B.w i)).h/(S.ratio p)^2=cubicEntry _ _ _ _ at hh'
    rcases hz with rfl|rfl
    · rw [← hq',hq,zero_mul,zero_mul,zero_div]
    · rw [← hh',hh,zero_div,zero_mul,zero_mul,zero_div]
  · rw [← h]
    field_simp

theorem diagonal_equations (hm : S.IsMixed p) :
    let P := S.core p
    let A := B.entries
    let s := B.value
    P.j1xx= -1/2-P.d1*P.r11/2-(5/3)*P.m*P.r21-(∑ i, (A i).q*(A i).rw1/(1-2*s i)) ∧
    P.j2xx= -P.t/2-P.d1*P.r12/2-(5/3)*P.m*P.r22-(∑ i, (A i).q*(A i).rw2/(1-2*s i)) ∧
    P.j1yy= 1/5-P.n*P.r11/2-(5/3)*P.d2*P.r21-(∑ i, (A i).h*(A i).rw1/(1-2*s i)) ∧
    P.j2yy= P.t/5-P.n*P.r12/2-(5/3)*P.d2*P.r22-(∑ i, (A i).h*(A i).rw2/(1-2*s i)) := by
  obtain ⟨_,_,hx,hy⟩ := S.smooth_frame hm
  obtain ⟨hxn,hyn,hxy,_,_,_,_,_⟩ := S.plane_data hm
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ S.domain := S.isOpen.mem_nhds hm.1
  have hx' (l : (Space d)) := B.expand_diagonal hm (hx.differentiableAt (by simp)) hxn
    (hnear.mono fun q hq ↦ (S.eigenvectors hq).1) l
  have hy' (l : (Space d)) := B.expand_diagonal hm (hy.differentiableAt (by simp)) hyn
    (hnear.mono fun q hq ↦ (S.eigenvectors hq).2) l
  have h₁ := hx' (S.x p)
  have h₂ := hx' (S.y p)
  have h₃ := hy' (S.x p)
  have h₄ := hy' (S.y p)
  have hi (i : ι) (l : (Space d)) := B.axis_product hm i (z := S.x p) (Or.inl rfl) l
  have hj (i : ι) (l : (Space d)) := B.axis_product hm i (z := S.y p) (Or.inr rfl) l
  have hyx := inner_eq_zero_symm.mp hxy
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  simp only [hi,hj,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hxn,hyn,hxy,hyx,
    one_pow,mul_one,mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  simp only [LiftedSection.core,CoreEntries.ofJet,B.entries_eq hm,OutsideEntries.ofJet]
  simp only [cubicEntry_swap₁,cubicEntry_swap₂] at h₁ h₂ h₃ h₄ ⊢
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩

end LiftedSection.SpectralFrame
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

def omega (p : (Space d)) := (10/7)*((S.core p).z12+(7/26)*(S.core p).m)

theorem rate_coordinate {f : (Space d) → (Space d)} {p : (Space d)} (hf : DifferentiableAt ℝ f p) (w : (Space d)) :
    ⟪S.rate f p,w⟫_ℝ =S.rotation p f w := by
  rw [rate,(S.along_axis hf).deriv,real_inner_smul_left,rotation]

theorem internal_rotations {p : (Space d)} (hm : S.IsMixed p) :
    S.rotation p S.x (S.axis p)= -7/26 ∧ S.rotation p S.y (S.axis p)=0 ∧
    S.rotation p S.x (S.x p)=0 ∧ S.rotation p S.y (S.y p)=0 ∧
    S.rotation p S.x (S.y p)= -S.omega p ∧ S.rotation p S.y (S.x p)=S.omega p := by
  obtain ⟨_,_,hx,hy⟩ := S.smooth_frame hm
  have dx := hx.differentiableAt (by simp)
  have dy := hy.differentiableAt (by simp)
  have de := (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hm.1)).differentiableAt (by simp)
  have near := S.eventually_mixed hm
  have xe := stationary_inner_derivative de dx (near.mono fun q hq ↦ (S.plane_data hq).2.2.2.1) (S.axis p)
  have ye := stationary_inner_derivative de dy (near.mono fun q hq ↦ (S.plane_data hq).2.2.2.2.1) (S.axis p)
  obtain ⟨xx,yy,xy⟩ := S.frame_derivatives hm
  obtain ⟨hn,_,hor,_,_,_,_,_⟩ := S.plane_data hm
  have yx := inner_eq_zero_symm.mp hor
  have h := S.rotation_equation hm dy (near.mono fun q hq ↦ (S.eigenvectors hq.1).2) (S.eigenvectors hm.1).1 yx
  have z : ⟪K (S.jet p (S.axis p)) (S.axis p) (S.y p),S.x p⟫_ℝ =(S.core p).z12 :=
    jetEntry_swap₂ _ _ _ _ _
  have m : ⟪S.x p,K (S.cubic p) (S.x p) (S.y p)⟫_ℝ =(S.core p).m := by
    rw [real_inner_comm]
    exact cubicEntry_swap₂ _ _ _ _
  rw [z,m] at h
  have oy : S.rotation p S.y (S.x p)=S.omega p := by unfold omega; linarith only [h]
  rw [S.acceleration hm,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,
    show ⟪S.axis p,fderiv ℝ S.x p (S.axis p)⟫_ℝ =_ from real_inner_comm _ _] at xe
  rw [S.acceleration hm,real_inner_smul_left,hor,mul_zero,zero_add,
    show ⟪S.axis p,fderiv ℝ S.y p (S.axis p)⟫_ℝ =_ from real_inner_comm _ _] at ye
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  refine ⟨?_,?_,?_,?_,?_,oy⟩
  · unfold rotation
    linear_combination (norm := (field_simp [ha,hu] <;> ring)) (S.a p/S.u p)*xe
  · simp only [rotation,ye,mul_zero]
  · simp only [rotation,xx,mul_zero]
  · simp only [rotation,yy,mul_zero]
  · rw [← oy]
    simp only [rotation,xy,mul_neg]

namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

theorem contract_rate {f : (Space d) → (Space d)} (hf : DifferentiableAt ℝ f p) (z w : (Space d)) :
    let c := S.cubic p
    cubicEntry c z w (S.rate f p)=cubicEntry c z w (S.axis p)*S.rotation p f (S.axis p)+
      cubicEntry c z w (S.x p)*S.rotation p f (S.x p)+cubicEntry c z w (S.y p)*S.rotation p f (S.y p)+
      ∑ i, cubicEntry c z w (B.w i)*S.rotation p f (B.w i) := by
  have h := B.basis.sum_inner_mul_inner (K (S.cubic p) z w) (S.rate f p)
  rw [Fintype.sum_sum_type,Fin.sum_univ_three] at h
  simp only [B.internal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  let k := K (S.cubic p) z w
  let v := S.rate f p
  change ⟪k,S.axis p⟫_ℝ *⟪S.axis p,v⟫_ℝ +⟪k,S.x p⟫_ℝ *⟪S.x p,v⟫_ℝ +
    ⟪k,S.y p⟫_ℝ *⟪S.y p,v⟫_ℝ +(∑ i, ⟪k,B.w i⟫_ℝ *⟪B.w i,v⟫_ℝ)=⟪k,v⟫_ℝ at h
  have hv (w : (Space d)) : ⟪w,v⟫_ℝ =S.rotation p f w := (real_inner_comm _ _).trans (S.rate_coordinate hf w)
  change ⟪k,v⟫_ℝ =_
  rw [← h]
  simp only [hv]
  rfl

end SpectralFrame
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

theorem shape_rate {p : (Space d)} (hm : S.IsMixed p) {f g h : (Space d) → (Space d)}
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (dh : DifferentiableAt ℝ h p) :
    let C := S.cubic p
    S.rate (S.shape f g h) p=jetEntry (S.jet p) (S.axis p) (f p) (g p) (h p)+
      cubicEntry C (g p) (h p) (S.rate f p)+cubicEntry C (f p) (h p) (S.rate g p)+
      cubicEntry C (f p) (g p) (S.rate h p) := by
  have h₀ := (S.shape_derivative hm df dg dh).deriv
  dsimp only
  change S.rate (S.shape f g h) p=_ at h₀
  simpa only [cubicEntry_swap₁,cubicEntry_swap₂] using h₀

namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

theorem contract_x (hm : S.IsMixed p) (z w : (Space d)) :
    let c := S.cubic p
    cubicEntry c z w (S.rate S.x p)= -(7/26)*cubicEntry c z w (S.axis p)-
      S.omega p*cubicEntry c z w (S.y p)+∑ i, cubicEntry c z w (B.w i)*(S.channel p (B.w i)).rot1 := by
  obtain ⟨xe,_,xx,_,xy,_⟩ := S.internal_rotations hm
  have h := B.contract_rate ((S.smooth_frame hm).2.2.1.differentiableAt (by simp)) z w
  dsimp only at h ⊢
  rw [xe,xx,xy,mul_zero,add_zero] at h
  change _=_+∑ i, cubicEntry _ z w (B.w i)*S.rotation p S.x (B.w i)
  linarith only [h]

theorem contract_y (hm : S.IsMixed p) (z w : (Space d)) :
    let c := S.cubic p
    cubicEntry c z w (S.rate S.y p)=S.omega p*cubicEntry c z w (S.x p)+
      ∑ i, cubicEntry c z w (B.w i)*((S.channel p (B.w i)).rot2/S.ratio p) := by
  obtain ⟨_,ye,_,yy,_,yx⟩ := S.internal_rotations hm
  have h := B.contract_rate ((S.smooth_frame hm).2.2.2.differentiableAt (by simp)) z w
  have ht : S.ratio p≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  dsimp only at h ⊢
  rw [ye,yy,yx,mul_zero,mul_zero,zero_add,add_zero] at h
  simp only [channel,MixedChannel.ofJet,mul_div_cancel_left₀ _ ht]
  linarith only [h]

theorem shape_rates (hm : S.IsMixed p) :
    let A := S.core p
    let O := S.omega p
    let c := fun i ↦ S.channel p (B.w i)
    let t := S.ratio p
    S.rate (S.shape S.x S.x S.x) p=A.s111-3*O*A.m+3*(7/26)/2+
      ∑ i, 3*((c i).q*(c i).rot1) ∧
    S.rate (S.shape S.x S.x S.y) p=A.s112+O*(A.d1-2*A.n)+
      ∑ i, (2*(((c i).l/t)*(c i).rot1)+(c i).q*((c i).rot2/t)) ∧
    S.rate (S.shape S.x S.y S.y) p=A.s122+O*(2*A.m-A.d2)-(7/26)/5+
      ∑ i, (((c i).h/t^2)*(c i).rot1+2*(((c i).l/t)*((c i).rot2/t))) ∧
    S.rate (S.shape S.y S.y S.y) p=A.s222+3*O*A.n+
      ∑ i, 3*(((c i).h/t^2)*((c i).rot2/t)) := by
  let c := S.cubic p
  let x := S.x p
  let y := S.y p
  let e := S.axis p
  let P := S.core p
  let ch := fun i ↦ S.channel p (B.w i)
  have dx := (S.smooth_frame hm).2.2.1.differentiableAt (by simp)
  have dy := (S.smooth_frame hm).2.2.2.differentiableAt (by simp)
  have h₁ := S.shape_rate hm dx dx dx
  have h₂ := S.shape_rate hm dx dx dy
  have h₃ := S.shape_rate hm dx dy dy
  have h₄ := S.shape_rate hm dy dy dy
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  simp only [B.contract_x hm,B.contract_y hm] at h₁ h₂ h₃ h₄
  have rotate (a b j : (Space d)) : cubicEntry c a b j=cubicEntry c j a b := by simp only [cubicEntry_swap₁,cubicEntry_swap₂]
  have lead := core_leading S hm
  have xx : cubicEntry c x x e= -1/2 := (rotate _ _ _).trans lead.exx
  have xy : cubicEntry c x y e=0 := (rotate _ _ _).trans lead.exy
  have yy : cubicEntry c y y e=1/5 := (rotate _ _ _).trans lead.eyy
  have xxy : cubicEntry c x y x=P.m := cubicEntry_swap₂ _ _ _ _
  have xyy : cubicEntry c y y x=P.n := rotate _ _ _
  have extQ (i : ι) : cubicEntry c x x (B.w i)=(ch i).q := (congrArg OutsideEntries.q (B.entries_eq hm i)).symm
  have extL (i : ι) : cubicEntry c x y (B.w i)=(ch i).l/S.ratio p := (congrArg OutsideEntries.l (B.entries_eq hm i)).symm
  have extH (i : ι) : cubicEntry c y y (B.w i)=(ch i).h/(S.ratio p)^2 := (congrArg OutsideEntries.h (B.entries_eq hm i)).symm
  dsimp only [c,x,y,e,P,ch] at xx xy yy xxy xyy extQ extL extH
  simp only [xx,xy,yy,xxy,xyy,extQ,extL,extH] at h₁ h₂ h₃ h₄
  dsimp only [core,CoreEntries.ofJet] at h₁ h₂ h₃ h₄ ⊢
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃,by linear_combination h₄⟩

end SpectralFrame
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

structure Moment (ι : Type*) where
  internal : ℝ
  external : ι → ℝ

namespace Moment
variable {ι : Type*}

def add (x y : Moment ι) : Moment ι := ⟨x.internal+y.internal,fun i ↦ x.external i+y.external i⟩
def scale (a : ℝ) (x : Moment ι) : Moment ι := ⟨a*x.internal,fun i ↦ a*x.external i⟩
def total [Fintype ι] (x : Moment ι) := x.internal+∑ i, x.external i

@[simp] theorem total_add [Fintype ι] (x y : Moment ι) : (x.add y).total=x.total+y.total := by
  simp only [add,total,Finset.sum_add_distrib]; ring
@[simp] theorem total_scale [Fintype ι] (a : ℝ) (x : Moment ι) : (x.scale a).total=a*x.total := by
  simp only [scale,total,← Finset.mul_sum]; ring

end Moment
end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Quartic

inductive DiagonalRow | j1xx | j2xx | j1yy | j2yy

def highMoment {ι : Type*} (p : CoreEntries) (v : ι → MixedChannel) (r : HighRow) : Moment ι :=
  ⟨r.core p,fun i ↦ r.outside ((v i).unscaled p.t)⟩

def DiagonalRow.internal (r : DiagonalRow) (p : CoreEntries) : ℝ :=
  match r with
  | .j1xx => p.j1xx+1/2+p.d1*p.r11/2+5/3*p.m*p.r21
  | .j2xx => p.j2xx+p.t/2+p.d1*p.r12/2+5/3*p.m*p.r22
  | .j1yy => p.j1yy-1/5+p.n*p.r11/2+5/3*p.d2*p.r21
  | .j2yy => p.j2yy-p.t/5+p.n*p.r12/2+5/3*p.d2*p.r22

def DiagonalRow.external (r : DiagonalRow) (s : ℝ) (a : OutsideEntries) : ℝ :=
  match r with
  | .j1xx => a.q*a.rw1/(1-2*s)
  | .j2xx => a.q*a.rw2/(1-2*s)
  | .j1yy => a.h*a.rw1/(1-2*s)
  | .j2yy => a.h*a.rw2/(1-2*s)

def diagMoment {ι : Type*} (p : CoreEntries) (s : ι → ℝ) (v : ι → MixedChannel) (r : DiagonalRow) : Moment ι :=
  ⟨r.internal p,fun i ↦ r.external (s i) ((v i).unscaled p.t)⟩

structure QuarticMoments {ι : Type*} [Fintype ι] (p : CoreEntries) (s : ι → ℝ) (v : ι → MixedChannel) : Prop where
  high : ∀ r, (highMoment p v r).total=0
  diagonal : ∀ r, (diagMoment p s v r).total=0

theorem geometric_quartic_moments {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : LiftedSection.SpectralFrame S p ι) :
    QuarticMoments (S.core p) B.value (fun i ↦ S.channel p (B.w i)) := by
  constructor
  · exact B.high_equations hm
  · obtain ⟨a,b,c,d⟩ := B.diagonal_equations hm
    intro r
    cases r <;> dsimp only [diagMoment,DiagonalRow.internal,DiagonalRow.external,Moment.total]
    · change _+(∑ i, (B.entries i).q*(B.entries i).rw1/(1-2*B.value i))=0
      linarith only [a]
    · change _+(∑ i, (B.entries i).q*(B.entries i).rw2/(1-2*B.value i))=0
      linarith only [b]
    · change _+(∑ i, (B.entries i).h*(B.entries i).rw1/(1-2*B.value i))=0
      linarith only [c]
    · change _+(∑ i, (B.entries i).h*(B.entries i).rw2/(1-2*B.value i))=0
      linarith only [d]

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Quartic

set_option maxHeartbeats 1500000 in
inductive Reduction
  | c111
  | c222
  | c112
  | c122
  | s111
  | s222
  | s112
  | j1xy
  | s122
  | j2xy

set_option maxHeartbeats 1500000 in
def Reduction.internal : Reduction → ℝ → ℝ → ℝ
  | .c111, t, n => 101375244140625*n^2*t^4/538769212081 + 332731546875*n^2*t^2/3728506658 + 279/26
  | .c222, t, n => -4757711*n^2*t^4/86354 + 87927*n^2*t^2/67600 + 44*t^4/25
  | .c112, t, n => 176176518984375*n^2*t^4/3866461404346 - 142588075*n^2*t^2/10535188 + 39*t^2/61
  | .c122, t, n => -6742475671750*n^2*t^4/538769212081 + 824089*n^2*t^2/143131755 + 3188*t^2/82875
  | .s111, t, n => 47308447265625*n^2*t^4/1077538424162 + 136785796875*n^2*t^2/7457013316 + 23/26
  | .s222, t, n => -683795*n^2*t^4/43177 + 7791*n^2*t^2/27040 + 2*t^4/5
  | .s112, t, n => 13620673828125*n^2*t^4/1933230702173 - 106925875*n^2*t^2/21070376 - 25*t^2/244
  | .j1xy, t, n => 27536635546875*n^2*t^4/3866461404346 - 255912125*n^2*t^2/84281504 - 85*t^2/488
  | .s122, t, n => 2722975766875*n^2*t^4/1616307636243 + 272479109*n^2*t^2/687032424 + 6176*t^2/49725
  | .j2xy, t, n => 20871466695625*n^2*t^4/6465230544972 + 168889*n^2*t^2/26424324 + 10147*t^2/99450

set_option maxHeartbeats 1500000 in
def Reduction.external (row : Reduction) (s : ℝ) (v : MixedChannel) : ℝ :=
  let z := (1-2*s)⁻¹
  match row with
  | .c111 => 85*v.q*v.r1w + 20*v.q*v.rw1*z - 30*v.q*v.rw1 - 32*v.q*v.z1w
  | .c222 => -90*v.h*v.r2w + 156*v.h*v.rw2*z/5 + 40*v.h*v.rw2 + 38*v.h*v.z2w
  | .c112 => 1245*v.l*v.r1w/122 - 815*v.l*v.rw1/122 - 5*v.l*v.z1w/61 + 850*v.q*v.r2w/61 - 467*v.q*v.rw2*z/122 - 623*v.q*v.rw2/122 - 649*v.q*v.z2w/61
  | .c122 => 167*v.h*v.r1w/17 - 956*v.h*v.rw1*z/1275 - 581*v.h*v.rw1/255 - 338*v.h*v.z1w/51 + 403*v.l*v.r2w/51 - 563*v.l*v.rw2/255 + 214*v.l*v.z2w/255
  | .s111 => 10*v.q*v.r1w + v.q*v.rw1*z - 4*v.q*v.rw1 - 4*v.q*v.z1w
  | .s222 => -25*v.h*v.r2w + 8*v.h*v.rw2*z + 10*v.h*v.rw2 + 10*v.h*v.z2w
  | .s112 => 475*v.l*v.r1w/122 - 235*v.l*v.rw1/122 - 95*v.l*v.z1w/61 + 275*v.q*v.r2w/122 - 75*v.q*v.rw2*z/61 - 125*v.q*v.rw2/122 - 70*v.q*v.z2w/61
  | .j1xy => 175*v.l*v.r1w/61 - 125*v.l*v.rw1/122 - 70*v.l*v.z1w/61 + 325*v.q*v.r2w/244 - 205*v.q*v.rw2*z/244 - 30*v.q*v.rw2/61 - 55*v.q*v.z2w/122
  | .s122 => 20*v.h*v.r1w/51 - 737*v.h*v.rw1*z/765 - 47*v.h*v.rw1/153 - 70*v.h*v.z1w/153 + 5*v.l*v.r2w/153 - 71*v.l*v.rw2/153 - 2*v.l*v.z2w/153
  | .j2xy => -55*v.h*v.r1w/51 - 332*v.h*v.rw1*z/765 + 131*v.h*v.rw1/306 + 65*v.h*v.z1w/153 - 665*v.l*v.r2w/306 + 263*v.l*v.rw2/306 + 133*v.l*v.z2w/153

set_option maxHeartbeats 1500000 in
def Reduction.target (row : Reduction) (p : CoreEntries) : ℝ :=
  match row with
  | .c111 => 0
  | .c222 => 0
  | .c112 => 0
  | .c122 => 0
  | .s111 => p.s111
  | .s222 => p.t^3*p.s222
  | .s112 => p.t^1*p.s112
  | .j1xy => p.t^1*p.j1xy
  | .s122 => p.t^2*p.s122
  | .j2xy => p.t^2*p.j2xy

set_option maxHeartbeats 1500000 in
def Reduction.combination {ι : Type*} (row : Reduction) (p : CoreEntries) (s : ι → ℝ) (v : ι → MixedChannel) : Moment ι :=
  let H := highMoment p v
  let D := diagMoment p s v
  match row with
  | .c111 => ((((H .oneNormal).scale (8)).add (H .oneTangent)).add ((D .j1xx).scale (20)))
  | .c222 => ((((H .twoNormal).scale (-19/2)).add (H .twoTangent)).add ((D .j2yy).scale (156/5))).scale (p.t^3)
  | .c112 => (((((H .xxyNormal).scale (109/122)).add ((H .xxyFirst).scale (-187/244))).add (H .xxySecond)).add ((D .j2xx).scale (-467/122))).scale (p.t^1)
  | .c122 => (((((H .xyyNormal).scale (41/85)).add ((H .xyySecond).scale (-89/510))).add (H .xyyFirst)).add ((D .j1yy).scale (-956/1275))).scale (p.t^2)
  | .s111 => ((H .oneNormal).add (D .j1xx))
  | .s222 => (((H .twoNormal).scale (-5/2)).add ((D .j2yy).scale (8))).scale (p.t^3)
  | .s112 => ((((H .xxyNormal).scale (55/244)).add ((H .xxyFirst).scale (-15/244))).add ((D .j2xx).scale (-75/61))).scale (p.t^1)
  | .j1xy => ((((H .xxyNormal).scale (65/488)).add ((H .xxyFirst).scale (5/244))).add ((D .j2xx).scale (-205/244))).scale (p.t^1)
  | .s122 => ((((H .xyyNormal).scale (2/51)).add ((H .xyySecond).scale (-23/306))).add ((D .j1yy).scale (-737/765))).scale (p.t^2)
  | .j2xy => ((((H .xyyNormal).scale (-11/102)).add ((H .xyySecond).scale (-1/612))).add ((D .j1yy).scale (-332/765))).scale (p.t^2)

set_option maxHeartbeats 1500000 in
theorem Reduction.identity {ι : Type*} [Fintype ι] (row : Reduction) {p : CoreEntries}
    {s : ι → ℝ} {v : ι → MixedChannel} (hn : p.Normalized) (ht : p.t≠0) (hm : QuarticMoments p s v) :
    row.internal p.t p.n+∑ i, row.external (s i) (v i)=row.target p := by
  have hz : (row.combination p s v).total=0 := by
    cases row <;> simp [combination,hm.high,hm.diagonal]
  have hi : (row.combination p s v).internal=row.internal p.t p.n-row.target p := by
    have hd : p.d2= -(159/1300)*p.n/p.t := (eq_div_iff ht).mpr (by linear_combination hn.d2)
    cases row <;> dsimp only [combination,highMoment,diagMoment,Moment.add,Moment.scale,HighRow.core,
      DiagonalRow.internal,internal,target] <;>
      simp only [hn.r11,hn.r12,hn.r21,hn.r22,hn.z11,hn.z12,hn.z22,hn.m,hn.d1,hd,ResonantPlane.k] <;>
      field_simp [ht] <;> ring
  have he (i : ι) : (row.combination p s v).external i=row.external (s i) (v i) := by
    cases row <;> dsimp only [combination,highMoment,diagMoment,Moment.add,Moment.scale,HighRow.outside,
      DiagonalRow.external,external,MixedChannel.unscaled] <;> simp only [div_eq_mul_inv]
    all_goals
      generalize (1-2*s i)⁻¹=z
      field_simp [ht]
      ring
  simp only [Moment.total,hi,he] at hz
  linarith only [hz]

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Quartic
open LiftedSection
inductive CubicSlot | d1 | m | n | d2

namespace CubicSlot

def shape {d : ℕ} (S : LiftedSection d) : CubicSlot → Space d → ℝ
  | .d1 => S.shape S.x S.x S.x
  | .m => S.shape S.x S.x S.y
  | .n => S.shape S.x S.y S.y
  | .d2 => S.shape S.y S.y S.y

def weight (t : ℝ) : CubicSlot → ℝ
  | .d1 => 1 | .m => t | .n => t^2 | .d2 => t^3

def reconstruction : CubicSlot → Reduction
  | .d1 => .s111 | .m => .s112 | .n => .s122 | .d2 => .s222

def jet (P : CoreEntries) : CubicSlot → ℝ
  | .d1 => P.s111 | .m => P.s112 | .n => P.s122 | .d2 => P.s222

def frame (P : CoreEntries) (i : CubicSlot) : ℝ :=
  let O := (10/7)*(P.z12+(7/26)*P.m)
  match i with
  | .d1 => -3*O*P.m+3*(7/26)/2
  | .m => O*(P.d1-2*P.n)
  | .n => O*(2*P.m-P.d2)-(7/26)/5
  | .d2 => 3*O*P.n

def rotation (t : ℝ) (v : MixedChannel) : CubicSlot → ℝ
  | .d1 => 3*(v.q*v.rot1)
  | .m => 2*((v.l/t)*v.rot1)+v.q*(v.rot2/t)
  | .n => (v.h/t^2)*v.rot1+2*((v.l/t)*(v.rot2/t))
  | .d2 => 3*((v.h/t^2)*(v.rot2/t))

def angular (v : MixedChannel) : CubicSlot → ℝ
  | .d1 => 3*v.q*v.rot1
  | .m => 2*v.l*v.rot1+v.q*v.rot2
  | .n => v.h*v.rot1+2*v.l*v.rot2
  | .d2 => 3*v.h*v.rot2

def framePart (t n : ℝ) (i : CubicSlot) : ℝ :=
  let m := -ResonantPlane.k*t*n
  let O := (10/7)*(-(5/28236)*(5704*m+8385*t*n)+(7/26)*m)
  match i with
  | .d1 => -3*O*m+3*(7/26)/2
  | .m => t*O*((650/153)*ResonantPlane.k*t^2*n-2*n)
  | .n => 2*t^2*O*m+(159/1300)*t*O*n-t^2*(7/26)/5
  | .d2 => 3*t^3*O*n

def internal (i : CubicSlot) (t n : ℝ) := i.reconstruction.internal t n+i.framePart t n

def external (i : CubicSlot) (s : ℝ) (v : MixedChannel) := i.reconstruction.external s v+i.angular v

theorem frame_identity (i : CubicSlot) {P : CoreEntries} (hn : P.Normalized) (ht : P.t≠0) :
    i.weight P.t*i.frame P=i.framePart P.t P.n := by
  have hd : P.d2= -(159/1300)*P.n/P.t := (eq_div_iff ht).mpr (by linear_combination hn.d2)
  cases i <;> dsimp only [weight,frame,framePart] <;> simp only [hn.z12,hn.m,hn.d1,hd] <;> field_simp <;> ring

theorem angular_identity (i : CubicSlot) {t : ℝ} (ht : t≠0) (v : MixedChannel) :
    i.weight t*i.rotation t v=i.angular v := by
  cases i <;> dsimp only [weight,rotation,angular] <;> field_simp <;> ring

theorem differential {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : CubicSlot) :
    let P := S.core p
    S.rate (i.shape S) p=i.jet P+i.frame P+∑ j, i.rotation P.t (S.channel p (B.w j)) := by
  obtain ⟨a,b,c,f⟩ := B.shape_rates hm
  dsimp only at a b c f ⊢
  have ht : (S.core p).t=S.ratio p := rfl
  cases i <;> dsimp only [shape,jet,frame,rotation]
  all_goals simp only [LiftedSection.omega,ht] at a b c f ⊢
  all_goals first | linear_combination a | linear_combination b | linear_combination c | linear_combination f

theorem weighted_identity {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : CubicSlot) :
    let P := S.core p
    i.weight P.t*S.rate (i.shape S) p=i.internal P.t P.n+∑ j, i.external (B.value j) (S.channel p (B.w j)) := by
  let P := S.core p
  let v := fun j ↦ S.channel p (B.w j)
  have ht : P.t≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  have hn := S.normalized_entries hm
  have h := i.reconstruction.identity hn ht (geometric_quartic_moments hm B)
  have hjet : i.reconstruction.target P=i.weight P.t*i.jet P := by
    cases i <;> simp only [reconstruction,Reduction.target,weight,jet,one_mul,pow_one]
  change _+_=i.reconstruction.target P at h
  rw [hjet] at h
  change i.reconstruction.internal P.t P.n+(∑ j, i.reconstruction.external (B.value j) (v j))=i.weight P.t*i.jet P at h
  have hf : i.weight P.t*i.frame P=i.framePart P.t P.n := i.frame_identity hn ht
  have hs : i.weight P.t*(∑ j, i.rotation P.t (v j))=∑ j, i.angular (v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ i.angular_identity ht (v j)
  change i.weight P.t*S.rate (i.shape S) p=i.internal P.t P.n+∑ j, i.external (B.value j) (v j)
  rw [i.differential hm B]
  change i.weight P.t*(i.jet P+i.frame P+∑ j, i.rotation P.t (v j))=_
  rw [mul_add,mul_add,hs,hf,← h]
  simp only [internal,external,Finset.sum_add_distrib]
  ring

end CubicSlot
end EuclideanMidpointRigidity.Quartic

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.MixedChannel

set_option maxHeartbeats 1500000 in
def regularDenominator (s : ℝ) : ℝ := (s - 1)*(2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(170*s^2 + 16*s + 93)

set_option maxHeartbeats 1500000 in
def regular_q (s l h : ℝ) : ℝ :=
  (- 25*(2*s - 1)^2*(348000*s^5 - 349980*s^4 - 11446*s^3 + 307417*s^2 - 225665*s + 26930)/72)*l + (- 1625*(s - 1)*(2*s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(30*s^2 + 18*s - 41)/18)*h

set_option maxHeartbeats 1500000 in
def regular_r1w (s l h : ℝ) : ℝ :=
  (5*(2*s - 1)*(4225000*s^5 - 1759000*s^4 + 6231710*s^3 - 4747193*s^2 - 1018131*s + 401574)/468)*l + (125*(s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(130*s^2 - 174*s + 93)/9)*h

set_option maxHeartbeats 1500000 in
def regular_rw1 (s l h : ℝ) : ℝ :=
  (25*(2*s - 1)*(1541500*s^5 + 687210*s^4 + 217762*s^3 - 1268325*s^2 - 19949*s + 80130)/468)*l + (- 125*(s - 1)*(2*s + 1)*(10*s^2 + 76*s - 177)*(25*s^2 - 45*s + 11)/9)*h

set_option maxHeartbeats 1500000 in
def regular_z1w (s l h : ℝ) : ℝ :=
  (25*(2*s - 1)*(447250*s^5 + 172715*s^4 + 1577958*s^3 - 1724778*s^2 + 140381*s + 53266)/468)*l + (125*(s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(110*s^2 - 249*s + 188)/9)*h

set_option maxHeartbeats 1500000 in
def regular_r2w (s l h : ℝ) : ℝ :=
  (- 5*(s - 1)*(2*s - 1)*(5*s - 1)*(325*s - 241)*(170*s^2 + 16*s + 93)/39)*l + (- 25*(s - 1)^2*(5*s - 1)*(20*s - 17)*(170*s^2 + 16*s + 93)/6)*h

set_option maxHeartbeats 1500000 in
def regular_rw2 (s l h : ℝ) : ℝ :=
  (5*(s - 1)*(2*s - 1)*(5*s - 1)*(25*s + 171)*(170*s^2 + 16*s + 93)/39)*l + (5*(s - 1)*(5*s - 1)*(10*s + 11)*(25*s - 9)*(170*s^2 + 16*s + 93)/6)*h

set_option maxHeartbeats 1500000 in
def regular_z2w (s l h : ℝ) : ℝ :=
  (- 5*(s - 1)*(2*s - 1)*(5*s - 1)*(275*s - 219)*(170*s^2 + 16*s + 93)/39)*l + (- 25*(s - 1)^2*(5*s - 1)*(25*s - 9)*(170*s^2 + 16*s + 93)/6)*h

set_option maxHeartbeats 1500000 in
def regular_rot1 (s l h : ℝ) : ℝ :=
  (25*(2*s - 1)*(2436000*s^5 - 5780360*s^4 + 3689558*s^3 - 2808715*s^2 + 2198299*s - 401574)/936)*l + (125*(s - 1)*(25*s^2 - 45*s + 11)*(420*s^3 - 398*s^2 + 296*s - 465)/18)*h

set_option maxHeartbeats 1500000 in
def regular_rot2 (s l h : ℝ) : ℝ :=
  (- 5*(s - 1)*(2*s - 1)*(170*s^2 + 16*s + 93)*(2625*s^2 - 2645*s + 636)/78)*l + (125*(s - 1)^2*(25*s - 9)*(170*s^2 + 16*s + 93)/6)*h

set_option maxHeartbeats 1500000 in
theorem regular_coordinates {v : MixedChannel} {s : ℝ} (he : v.Equations s) :
    regularDenominator s*v.q=regular_q s v.l v.h ∧
    regularDenominator s*v.r1w=regular_r1w s v.l v.h ∧
    regularDenominator s*v.rw1=regular_rw1 s v.l v.h ∧
    regularDenominator s*v.z1w=regular_z1w s v.l v.h ∧
    regularDenominator s*v.r2w=regular_r2w s v.l v.h ∧
    regularDenominator s*v.rw2=regular_rw2 s v.l v.h ∧
    regularDenominator s*v.z2w=regular_z2w s v.l v.h ∧
    regularDenominator s*v.rot1=regular_rot1 s v.l v.h ∧
    regularDenominator s*v.rot2=regular_rot2 s v.l v.h := by
  obtain ⟨⟨a,b,c,d,e,f⟩,g,i,j⟩ := he
  repeat' apply And.intro
  · dsimp only [regularDenominator,regular_q]
    linear_combination (13*(s - 2)*(2*s - 9)*(2*s - 1)^2*(5*s - 1)*(125*s^2 + 5*s - 74)/8)*a +
      (13*(2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(4*s^3 + 64*s^2 - 77*s - 19)/8)*b +
      (13*(s - 2)*(2*s - 1)^2*(3*s + 5)*(5*s - 1)*(125*s^2 + 5*s - 74)/4)*c +
      (325*(s - 1)*(2*s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(30*s^2 + 18*s - 41)/36)*d +
      (325*(2*s - 1)*(2*s + 1)*(30*s^2 + 18*s - 41)*(50*s^3 + 205*s^2 - 245*s + 32)/72)*e +
      (325*(2*s - 1)*(2*s + 1)*(3*s - 2)*(25*s^2 - 45*s + 11)*(30*s^2 + 18*s - 41)/36)*f +
      (- 13*(2*s - 1)^2*(5*s - 1)*(30*s^2 + 18*s - 41)*(125*s^2 + 5*s - 74)/2)*g +
      (- 65*(2*s - 1)^2*(2*s + 1)*(30*s^2 + 18*s - 41)*(125*s^2 + 5*s - 74)/4)*i +
      (- 13*(2*s - 1)^2*(2*s + 1)*(5*s - 1)*(30*s^2 + 18*s - 41)*(125*s^2 + 5*s - 74)/4)*j
  · dsimp only [regularDenominator,regular_r1w]
    linear_combination (7*s*(2*s - 9)*(2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)/4)*a +
      ((2*s - 1)*(5*s - 1)*(14*s^2 + 89*s + 93)*(125*s^2 + 5*s - 74)/4)*b +
      (7*s*(2*s - 1)*(3*s + 5)*(5*s - 1)*(125*s^2 + 5*s - 74)/2)*c +
      (- 25*(s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(130*s^2 - 174*s + 93)/18)*d +
      (- 25*(2*s + 1)*(130*s^2 - 174*s + 93)*(50*s^3 + 205*s^2 - 245*s + 32)/36)*e +
      (- 25*(2*s + 1)*(3*s - 2)*(25*s^2 - 45*s + 11)*(130*s^2 - 174*s + 93)/18)*f +
      ((2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(130*s^2 - 174*s + 93))*g +
      (5*(2*s - 1)*(2*s + 1)*(125*s^2 + 5*s - 74)*(130*s^2 - 174*s + 93)/2)*i +
      ((2*s - 1)*(2*s + 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(130*s^2 - 174*s + 93)/2)*j
  · dsimp only [regularDenominator,regular_rw1]
    linear_combination (- 7*(2*s - 1)*(5*s - 1)*(8*s^2 + 8*s - 3)*(125*s^2 + 5*s - 74)/4)*a +
      ((2*s - 1)*(5*s - 1)*(57*s^2 + 101*s + 24)*(125*s^2 + 5*s - 74)/2)*b +
      ((2*s - 1)*(5*s - 1)*(86*s^2 + 9*s + 9)*(125*s^2 + 5*s - 74)/2)*c +
      (25*(s - 1)*(2*s + 1)*(10*s^2 + 76*s - 177)*(25*s^2 - 45*s + 11)/18)*d +
      (25*(2*s + 1)*(10*s^2 + 76*s - 177)*(50*s^3 + 205*s^2 - 245*s + 32)/36)*e +
      (25*(2*s + 1)*(3*s - 2)*(10*s^2 + 76*s - 177)*(25*s^2 - 45*s + 11)/18)*f +
      (- (2*s - 1)*(5*s - 1)*(10*s^2 + 76*s - 177)*(125*s^2 + 5*s - 74))*g +
      (- 5*(2*s - 1)*(2*s + 1)*(10*s^2 + 76*s - 177)*(125*s^2 + 5*s - 74)/2)*i +
      (- (2*s - 1)*(2*s + 1)*(5*s - 1)*(10*s^2 + 76*s - 177)*(125*s^2 + 5*s - 74)/2)*j
  · dsimp only [regularDenominator,regular_z1w]
    linear_combination (7*(2*s - 9)*(2*s - 1)*(3*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)/8)*a +
      (- (2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(128*s^2 - 407*s - 113)/8)*b +
      (7*(2*s - 1)*(3*s - 1)*(3*s + 5)*(5*s - 1)*(125*s^2 + 5*s - 74)/4)*c +
      (- 25*(s - 1)*(2*s + 1)*(25*s^2 - 45*s + 11)*(110*s^2 - 249*s + 188)/18)*d +
      (- 25*(2*s + 1)*(110*s^2 - 249*s + 188)*(50*s^3 + 205*s^2 - 245*s + 32)/36)*e +
      (- 25*(2*s + 1)*(3*s - 2)*(25*s^2 - 45*s + 11)*(110*s^2 - 249*s + 188)/18)*f +
      ((2*s - 1)*(5*s - 1)*(110*s^2 - 249*s + 188)*(125*s^2 + 5*s - 74))*g +
      (5*(2*s - 1)*(2*s + 1)*(110*s^2 - 249*s + 188)*(125*s^2 + 5*s - 74)/2)*i +
      ((2*s - 1)*(2*s + 1)*(5*s - 1)*(110*s^2 - 249*s + 188)*(125*s^2 + 5*s - 74)/2)*j
  · dsimp only [regularDenominator,regular_r2w]
    linear_combination (5*(s - 1)^2*(5*s - 1)*(20*s - 17)*(170*s^2 + 16*s + 93)/12)*d +
      (5*(s - 1)*(5*s - 1)*(20*s^2 + 56*s - 55)*(170*s^2 + 16*s + 93)/12)*e +
      (5*(s - 1)*(3*s - 2)*(5*s - 1)*(20*s - 17)*(170*s^2 + 16*s + 93)/12)*f
  · dsimp only [regularDenominator,regular_rw2]
    linear_combination (- (s - 1)*(5*s - 1)*(10*s + 11)*(25*s - 9)*(170*s^2 + 16*s + 93)/12)*d +
      ((s - 1)*(5*s - 1)*(10*s + 11)*(50*s - 3)*(170*s^2 + 16*s + 93)/12)*e +
      ((s - 1)*(5*s - 1)*(170*s^2 + 16*s + 93)*(750*s^2 + 5*s - 246)/12)*f
  · dsimp only [regularDenominator,regular_z2w]
    linear_combination (5*(s - 1)^2*(5*s - 1)*(25*s - 9)*(170*s^2 + 16*s + 93)/12)*d +
      (- 5*(s - 1)^2*(5*s - 1)*(50*s - 3)*(170*s^2 + 16*s + 93)/12)*e +
      (5*(s - 1)*(3*s - 2)*(5*s - 1)*(25*s - 9)*(170*s^2 + 16*s + 93)/12)*f
  · dsimp only [regularDenominator,regular_rot1]
    linear_combination (- 7*s*(2*s - 9)*(2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)/8)*a +
      (- (2*s - 1)*(5*s - 1)*(14*s^2 + 89*s + 93)*(125*s^2 + 5*s - 74)/8)*b +
      (- 7*s*(2*s - 1)*(3*s + 5)*(5*s - 1)*(125*s^2 + 5*s - 74)/4)*c +
      (- 25*(s - 1)*(25*s^2 - 45*s + 11)*(420*s^3 - 398*s^2 + 296*s - 465)/36)*d +
      (- 25*(50*s^3 + 205*s^2 - 245*s + 32)*(420*s^3 - 398*s^2 + 296*s - 465)/72)*e +
      (- 25*(3*s - 2)*(25*s^2 - 45*s + 11)*(420*s^3 - 398*s^2 + 296*s - 465)/36)*f +
      (- (2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(130*s^2 - 174*s + 93)/2)*g +
      (5*(2*s - 1)*(125*s^2 + 5*s - 74)*(420*s^3 - 398*s^2 + 296*s - 465)/4)*i +
      ((2*s - 1)*(5*s - 1)*(125*s^2 + 5*s - 74)*(420*s^3 - 398*s^2 + 296*s - 465)/4)*j
  · dsimp only [regularDenominator,regular_rot2]
    linear_combination (- 25*(s - 1)^2*(25*s - 9)*(170*s^2 + 16*s + 93)/12)*d +
      (25*(s - 1)^2*(50*s - 3)*(170*s^2 + 16*s + 93)/12)*e +
      (- 25*(s - 1)*(3*s - 2)*(25*s - 9)*(170*s^2 + 16*s + 93)/12)*f +
      (- 5*(s - 1)*(2*s - 1)*(125*s^2 + 5*s - 74)*(170*s^2 + 16*s + 93))*i

set_option maxHeartbeats 1500000 in
def angularDenominator (s : ℝ) : ℝ := (s - 1)*(1200*s^4 - 1000*s^3 - 1464*s^2 - 722*s + 465)

set_option maxHeartbeats 1500000 in
def angular_q (s l h : ℝ) : ℝ :=
  (- 13*(s - 1)*(2*s - 1)*(8400*s^4 + 10200*s^3 - 38948*s^2 + 41622*s - 10627)/49)*l + (- 3380*(s - 1)*(2*s - 9)*(2*s - 1)*(25*s^2 - 45*s + 11)/49)*h

set_option maxHeartbeats 1500000 in
def angular_l (s l h : ℝ) : ℝ :=
  (312*(s - 1)^2*(25*s - 9)*(170*s^2 + 16*s + 93)/245)*l + (- 104*(s - 1)*(25*s^2 - 45*s + 11)*(420*s^3 - 398*s^2 + 296*s - 465)/245)*h

set_option maxHeartbeats 1500000 in
def angular_h (s l h : ℝ) : ℝ :=
  (24*(s - 1)*(2*s - 1)*(170*s^2 + 16*s + 93)*(2625*s^2 - 2645*s + 636)/6125)*l + (2*(2*s - 1)*(2436000*s^5 - 5780360*s^4 + 3689558*s^3 - 2808715*s^2 + 2198299*s - 401574)/1225)*h

set_option maxHeartbeats 1500000 in
def angular_r1w (s l h : ℝ) : ℝ :=
  (2*(s - 1)*(5200*s^4 - 10080*s^3 + 20720*s^2 - 4542*s - 651)/7)*l + (208*s*(s - 1)*(2*s - 9)*(25*s^2 - 45*s + 11)/7)*h

set_option maxHeartbeats 1500000 in
def angular_rw1 (s l h : ℝ) : ℝ :=
  (- 2*(s - 1)*(400*s^4 - 12500*s^3 - 16678*s^2 + 9872*s - 867)/7)*l + (- 260*(s - 1)*(2*s - 1)*(2*s + 3)*(25*s^2 - 45*s + 11)/7)*h

set_option maxHeartbeats 1500000 in
def angular_z1w (s l h : ℝ) : ℝ :=
  (2*(s - 1)*(4400*s^4 - 15150*s^3 + 35637*s^2 - 16083*s + 1843)/7)*l + (130*(s - 1)*(2*s - 9)*(2*s - 1)*(25*s^2 - 45*s + 11)/7)*h

set_option maxHeartbeats 1500000 in
def angular_r2w (s l h : ℝ) : ℝ :=
  (- 12*(s - 1)^2*(20*s - 7)*(170*s^2 + 16*s + 93)/35)*l + (- 3*(s - 1)*(2*s - 1)*(1360*s^3 - 3296*s^2 + 1768*s - 651)/7)*h

set_option maxHeartbeats 1500000 in
def angular_rw2 (s l h : ℝ) : ℝ :=
  (12*(s - 1)*(10*s + 1)*(25*s - 9)*(170*s^2 + 16*s + 93)/175)*l + (3*(76000*s^5 - 133440*s^4 + 27756*s^3 - 53460*s^2 + 20663*s - 1023)/35)*h

set_option maxHeartbeats 1500000 in
def angular_z2w (s l h : ℝ) : ℝ :=
  (- 12*(s - 1)^2*(25*s - 9)*(170*s^2 + 16*s + 93)/35)*l + (- (s - 1)*(14400*s^4 - 32792*s^3 + 20454*s^2 - 15079*s + 3441)/7)*h

set_option maxHeartbeats 1500000 in
theorem angular_coordinates {v : MixedChannel} {s : ℝ} (he : v.Equations s) :
    angularDenominator s*v.q=angular_q s v.rot1 v.rot2 ∧
    angularDenominator s*v.l=angular_l s v.rot1 v.rot2 ∧
    angularDenominator s*v.h=angular_h s v.rot1 v.rot2 ∧
    angularDenominator s*v.r1w=angular_r1w s v.rot1 v.rot2 ∧
    angularDenominator s*v.rw1=angular_rw1 s v.rot1 v.rot2 ∧
    angularDenominator s*v.z1w=angular_z1w s v.rot1 v.rot2 ∧
    angularDenominator s*v.r2w=angular_r2w s v.rot1 v.rot2 ∧
    angularDenominator s*v.rw2=angular_rw2 s v.rot1 v.rot2 ∧
    angularDenominator s*v.z2w=angular_z2w s v.rot1 v.rot2 := by
  obtain ⟨⟨a,b,c,d,e,f⟩,g,i,j⟩ := he
  repeat' apply And.intro
  · dsimp only [angularDenominator,angular_q]
    linear_combination (- 65*(s - 1)*(2*s - 9)*(2*s - 1)*(20*s - 7)/28)*a +
      (13*(s - 1)*(2*s - 9)*(2800*s^2 + 1390*s - 849)/196)*b +
      (- 65*(s - 1)*(2*s - 1)*(3*s + 5)*(20*s - 7)/14)*c +
      (21125*(s - 1)*(2*s - 9)*(2*s - 1)/98)*e +
      (- 26*(s - 1)*(2*s - 1)*(4200*s^3 + 3000*s^2 - 16099*s + 5168)/49)*g +
      (- 4225*(s - 1)*(2*s - 9)*(2*s - 1)*(20*s - 17)/49)*i +
      (- 2535*(s - 1)*(2*s - 9)*(2*s - 1)*(25*s - 9)/49)*j
  · dsimp only [angularDenominator,angular_l]
    linear_combination (39*s*(s - 1)*(2*s - 9)*(25*s - 9)/35)*a +
      (39*(s - 1)*(25*s - 9)*(14*s^2 + 89*s + 93)/245)*b +
      (78*s*(s - 1)*(3*s + 5)*(25*s - 9)/35)*c +
      (65*(s - 1)*(420*s^3 - 398*s^2 + 296*s - 465)/49)*e +
      (156*(s - 1)*(25*s - 9)*(130*s^2 - 174*s + 93)/245)*g +
      (- 26*(s - 1)*(20*s - 17)*(420*s^3 - 398*s^2 + 296*s - 465)/49)*i +
      (- 78*(s - 1)*(25*s - 9)*(420*s^3 - 398*s^2 + 296*s - 465)/245)*j
  · dsimp only [angularDenominator,angular_h]
    linear_combination (3*s*(2*s - 9)*(2*s - 1)*(2625*s^2 - 2645*s + 636)/875)*a +
      (3*(2*s - 1)*(14*s^2 + 89*s + 93)*(2625*s^2 - 2645*s + 636)/6125)*b +
      (6*s*(2*s - 1)*(3*s + 5)*(2625*s^2 - 2645*s + 636)/875)*c +
      ((s - 1)*(1200*s^4 - 1000*s^3 - 1464*s^2 - 722*s + 465)/10)*d +
      ((58800*s^5 - 189280*s^4 + 472340*s^3 - 434216*s^2 + 139162*s - 58125)/490)*e +
      ((3*s - 2)*(1200*s^4 - 1000*s^3 - 1464*s^2 - 722*s + 465)/10)*f +
      (12*(2*s - 1)*(130*s^2 - 174*s + 93)*(2625*s^2 - 2645*s + 636)/6125)*g +
      (4*(2*s - 1)*(887250*s^4 - 2066035*s^3 + 802523*s^2 - 566851*s + 560325)/1225)*i +
      (- 6*(2*s - 1)*(2625*s^2 - 2645*s + 636)*(420*s^3 - 398*s^2 + 296*s - 465)/6125)*j
  · dsimp only [angularDenominator,angular_r1w]
    linear_combination (s*(s - 1)*(2*s - 9)*(20*s - 7))*a +
      ((s - 1)*(20*s - 7)*(14*s^2 + 89*s + 93)/7)*b +
      (2*s*(s - 1)*(3*s + 5)*(20*s - 7))*c +
      (- 650*s*(s - 1)*(2*s - 9)/7)*e +
      (4*(s - 1)*(20*s - 7)*(130*s^2 - 174*s + 93)/7)*g +
      (260*s*(s - 1)*(2*s - 9)*(20*s - 17)/7)*i +
      (156*s*(s - 1)*(2*s - 9)*(25*s - 9)/7)*j
  · dsimp only [angularDenominator,angular_rw1]
    linear_combination (- 5*(s - 1)*(2*s - 1)*(2*s + 3)*(20*s - 7)/4)*a +
      ((s - 1)*(2*s + 3)*(2800*s^2 + 1390*s - 849)/28)*b +
      ((s - 1)*(600*s^3 + 310*s^2 - 59*s - 45)/2)*c +
      (1625*(s - 1)*(2*s - 1)*(2*s + 3)/14)*e +
      (- 2*(s - 1)*(400*s^3 - 2950*s^2 - 8963*s + 3531)/7)*g +
      (- 325*(s - 1)*(2*s - 1)*(2*s + 3)*(20*s - 17)/7)*i +
      (- 195*(s - 1)*(2*s - 1)*(2*s + 3)*(25*s - 9)/7)*j
  · dsimp only [angularDenominator,angular_z1w]
    linear_combination (5*(s - 1)*(2*s - 9)*(2*s - 1)*(20*s - 7)/8)*a +
      (- (s - 1)*(2*s - 9)*(2800*s^2 + 1390*s - 849)/56)*b +
      (5*(s - 1)*(2*s - 1)*(3*s + 5)*(20*s - 7)/4)*c +
      (- 1625*(s - 1)*(2*s - 9)*(2*s - 1)/28)*e +
      ((s - 1)*(8800*s^3 - 24950*s^2 + 31489*s - 8423)/7)*g +
      (325*(s - 1)*(2*s - 9)*(2*s - 1)*(20*s - 17)/14)*i +
      (195*(s - 1)*(2*s - 9)*(2*s - 1)*(25*s - 9)/14)*j
  · dsimp only [angularDenominator,angular_r2w]
    linear_combination (- 3*s*(s - 1)*(2*s - 9)*(20*s - 7)/10)*a +
      (- 3*(s - 1)*(20*s - 7)*(14*s^2 + 89*s + 93)/70)*b +
      (- 3*s*(s - 1)*(3*s + 5)*(20*s - 7)/5)*c +
      (195*s*(s - 1)*(2*s - 9)/7)*e +
      (- 6*(s - 1)*(20*s - 7)*(130*s^2 - 174*s + 93)/35)*g +
      (- 78*s*(s - 1)*(2*s - 9)*(20*s - 17)/7)*i +
      (3*(s - 1)*(20*s - 7)*(420*s^3 - 398*s^2 + 296*s - 465)/35)*j
  · dsimp only [angularDenominator,angular_rw2]
    linear_combination (3*s*(2*s - 9)*(10*s + 1)*(25*s - 9)/50)*a +
      (3*(10*s + 1)*(25*s - 9)*(14*s^2 + 89*s + 93)/350)*b +
      (3*s*(3*s + 5)*(10*s + 1)*(25*s - 9)/25)*c +
      ((10*s + 1)*(420*s^3 - 398*s^2 + 296*s - 465)/14)*e +
      ((1200*s^4 - 1000*s^3 - 1464*s^2 - 722*s + 465)/2)*f +
      (6*(10*s + 1)*(25*s - 9)*(130*s^2 - 174*s + 93)/175)*g +
      (6*(27500*s^4 - 48540*s^3 - 5439*s^2 - 14627*s + 4650)/35)*i +
      (- 3*(10*s + 1)*(25*s - 9)*(420*s^3 - 398*s^2 + 296*s - 465)/175)*j
  · dsimp only [angularDenominator,angular_z2w]
    linear_combination (- 3*s*(s - 1)*(2*s - 9)*(25*s - 9)/10)*a +
      (- 3*(s - 1)*(25*s - 9)*(14*s^2 + 89*s + 93)/70)*b +
      (- 3*s*(s - 1)*(3*s + 5)*(25*s - 9)/5)*c +
      (- 5*(s - 1)*(420*s^3 - 398*s^2 + 296*s - 465)/14)*e +
      (- 6*(s - 1)*(25*s - 9)*(130*s^2 - 174*s + 93)/35)*g +
      (- 2*(s - 1)*(4050*s^3 - 11467*s^2 + 4639*s - 2325)/7)*i +
      (3*(s - 1)*(25*s - 9)*(420*s^3 - 398*s^2 + 296*s - 465)/35)*j

end EuclideanMidpointRigidity.MixedChannel
end
end

section

namespace EuclideanMidpointRigidity.IntervalPolynomial

def eval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def plus : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => (c+d) :: plus cs ds

theorem eval_plus (p q : List ℚ) (x : ℝ) :
    eval (plus p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [plus, eval]
  | cons c cs ih =>
    cases q with
    | nil => simp [plus, eval]
    | cons d ds => simp [plus, eval, ih]; ring

theorem eval_scale (p : List ℚ) (a : ℚ) (x : ℝ) :
    eval (p.map (a*·)) x = a * eval p x := by
  induction p with
  | nil => simp [eval]
  | cons c cs ih => simp [eval, ih]; ring

def affine (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs =>
    let q := affine a b cs
    plus (plus [c] (q.map (a*·))) (0 :: q.map (b*·))

theorem eval_affine (p : List ℚ) (a b : ℚ) (x : ℝ) :
    eval (affine a b p) x = eval p (a + b*x) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [affine, eval_plus, eval_scale, eval, Rat.cast_zero, zero_add, mul_zero, add_zero, ih]
    ring

def lower : List ℚ → ℚ
  | [] => 0
  | c :: cs => c + min 0 (lower cs)

private theorem lower_le (p : List ℚ) {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    (lower p : ℝ) ≤ eval p x := by
  induction p with
  | nil => simp [lower, eval]
  | cons c cs ih =>
    simp only [lower, eval, Rat.cast_add, add_le_add_iff_left]
    by_cases hs : 0 ≤ lower cs
    · rw [min_eq_left hs, Rat.cast_zero]
      exact mul_nonneg hx ((by exact_mod_cast hs : (0:ℝ) ≤ lower cs).trans ih)
    · rw [min_eq_right (le_of_not_ge hs)]
      have hneg : (lower cs : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hs
      calc
        (lower cs : ℝ) ≤ x * (lower cs : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (neg_nonneg.mpr hneg)]
        _ ≤ x * eval cs x := mul_le_mul_of_nonneg_left ih hx

def check : ℕ → List ℚ → Bool
  | 0, p => decide (0 ≤ lower p)
  | n+1, p => decide (0 ≤ lower p) ||
      (check n (affine 0 (1/2) p) && check n (affine (1/2) (1/2) p))

theorem check_sound {n : ℕ} {p : List ℚ} (hc : check n p = true)
    {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) : 0 ≤ eval p x := by
  induction n generalizing p x with
  | zero =>
    have hp : 0 ≤ lower p := of_decide_eq_true hc
    exact (by exact_mod_cast hp : (0:ℝ) ≤ lower p).trans (lower_le p hx h₁)
  | succ n ih =>
    simp only [check, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
    rcases hc with hp | ⟨hl,hr⟩
    · exact (by exact_mod_cast hp : (0:ℝ) ≤ lower p).trans (lower_le p hx h₁)
    · by_cases hm : x ≤ 1/2
      · have hv := ih hl (x := 2*x) (by linarith) (by linarith)
        simpa [eval_affine] using hv
      · have hv := ih hr (x := 2*x-1) (by linarith) (by linarith)
        rw [eval_affine] at hv
        convert hv using 2
        push_cast
        ring

def times : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, q => plus (q.map (c*·)) (0 :: times cs q)

theorem eval_times (p q : List ℚ) (x : ℝ) :
    eval (times p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [times, eval]
  | cons c cs ih => simp [times, eval_plus, eval_scale, eval, ih]; ring

def trim : List ℚ → List ℚ
  | [] => []
  | c :: cs =>
    let q := trim cs
    if c = 0 ∧ q = [] then [] else c :: q

theorem eval_trim (p : List ℚ) (x : ℝ) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim]
    split_ifs with h
    · obtain ⟨rfl,h⟩ := h
      rw [h] at ih
      simp only [eval] at ih
      simp [eval, ← ih]
    · simp [eval, ih]

structure SignWitness where
  scale : ℚ
  leftRoot : Bool
  rightRoot : Bool
  square : List ℚ
  core : List ℚ
  depth : ℕ

def SignWitness.product (w : SignWitness) : List ℚ :=
  let l := if w.leftRoot then [1,1] else [1]
  let r := if w.rightRoot then [1,-2] else [1]
  let core := affine (2/3) (2/3) w.core
  (times (times l r) (times core (times w.square w.square))).map (w.scale*·)

def SignWitness.verify (w : SignWitness) (p : List ℚ) : Bool :=
  decide (0 ≤ w.scale) && check w.depth w.core && decide (trim p = trim w.product)

theorem SignWitness.sound {w : SignWitness} {p : List ℚ} (hv : w.verify p = true)
    {x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 1/2) : 0 ≤ eval p x := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hscale,hc⟩,he⟩ := hv
  rw [← eval_trim p, he, eval_trim]
  simp only [product, eval_scale, eval_times, eval_affine]
  have hy₀ : (0:ℝ) ≤ (2/3:ℚ) + (2/3:ℚ)*x := by push_cast; linarith
  have hy₁ : (2/3:ℚ) + (2/3:ℚ)*x ≤ (1:ℝ) := by push_cast; linarith
  have hcore := check_sound hc hy₀ hy₁
  have hleft : 0 ≤ eval (if w.leftRoot then [1,1] else [1]) x := by
    split <;> simp [eval] <;> linarith
  have hright : 0 ≤ eval (if w.rightRoot then [1,-2] else [1]) x := by
    split <;> norm_num [eval] <;> linarith
  exact mul_nonneg (by exact_mod_cast hscale)
    (mul_nonneg (mul_nonneg hleft hright) (mul_nonneg hcore (mul_self_nonneg _)))

end EuclideanMidpointRigidity.IntervalPolynomial
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

structure Row where
  a : List ℚ
  b : List ℚ
  c : List ℚ
  internal : List ℚ
  rhs : List ℚ

def Row.zero : Row := ⟨[],[],[],[],[]⟩

def Row.add (u v : Row) : Row :=
  ⟨plus u.a v.a, plus u.b v.b, plus u.c v.c,
    plus u.internal v.internal, plus u.rhs v.rhs⟩

def Row.scale (w : ℚ) (u : Row) : Row :=
  ⟨u.a.map (w*·), u.b.map (w*·), u.c.map (w*·), u.internal.map (w*·), u.rhs.map (w*·)⟩

def Row.determinant (u : Row) : List ℚ :=
  plus ((times u.a u.c).map (4*·)) ((times u.b u.b).map ((-1)*·))

def Row.atChannel (u : Row) (x L H : ℝ) : ℝ :=
  eval u.a x * L^2 + eval u.b x * L*H + eval u.c x * H^2

theorem Row.channel_nonnegative {u : Row} {wa wc wd : SignWitness}
    (hA : wa.verify u.a = true) (hC : wc.verify u.c = true)
    (hD : wd.verify u.determinant = true) {x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 1/2)
    (L H : ℝ) : 0 ≤ u.atChannel x L H := by
  have ha := wa.sound hA hl hr
  have hc := wc.sound hC hl hr
  have hd := wd.sound hD hl hr
  simp only [determinant, eval_plus, eval_scale, eval_times] at hd
  norm_num at hd
  unfold atChannel
  by_cases hz : eval u.a x = 0
  · rw [hz] at hd ⊢
    have hb : eval u.b x = 0 := by nlinarith [sq_nonneg (eval u.b x)]
    rw [hb]
    simpa using mul_nonneg hc (sq_nonneg H)
  · have hpos := lt_of_le_of_ne ha (Ne.symm hz)
    have he :
        4*eval u.a x * (eval u.a x * L^2 + eval u.b x * L*H + eval u.c x * H^2) =
        (2*eval u.a x*L + eval u.b x*H)^2 +
          (4*eval u.a x*eval u.c x - (eval u.b x)^2)*H^2 := by ring
    have hdet : 0 ≤ 4*eval u.a x*eval u.c x - (eval u.b x)^2 := by linarith only [hd]
    exact nonneg_of_mul_nonneg_right
      (he.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg H))) (by positivity)

end EuclideanMidpointRigidity.Spectral
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

structure RatioWitness where
  lo : ℚ
  hi : ℚ
  n₀ : ℚ
  n₁ : ℚ
  b₀ : ℚ
  b₁ : ℚ
  b₂ : ℚ

def RatioWitness.linear (q : RatioWitness) (s : ℚ) :=
  q.n₀*(1-s)+q.n₁*s

def RatioWitness.quadratic (q : RatioWitness) (s t : ℚ) :=
  q.b₀*(1-s)*(1-t) + q.b₁*(s*(1-t)+t*(1-s))/2 + q.b₂*s*t

def RatioWitness.verify (q : RatioWitness) (u : Row) : Bool :=
  decide (trim u.internal = trim [q.n₀,q.n₁] ∧ trim u.rhs = trim [q.b₀,q.b₁,q.b₂] ∧
    q.lo < q.hi ∧ 0 < q.linear q.lo ∧ 0 < q.linear q.hi ∧
    q.quadratic q.lo q.lo < 0 ∧ q.quadratic q.lo q.hi < 0 ∧ q.quadratic q.hi q.hi < 0)

private theorem mix_pos {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v)
    (ha : 0 < a) (hb : 0 < b) : 0 < u*a+v*b := by
  have hm := mul_pos huv (lt_min ha hb)
  linarith only [hm, mul_le_mul_of_nonneg_left (min_le_left a b) hu,
    mul_le_mul_of_nonneg_left (min_le_right a b) hv]

private theorem mix_neg {u v a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v)
    (ha : a < 0) (hb : b < 0) (hc : c < 0) : u^2*a + 2*u*v*b + v^2*c < 0 := by
  let m := max a (max b c)
  have hm : m < 0 := max_lt ha (max_lt hb hc)
  have hmax := mul_neg_of_pos_of_neg (sq_pos_of_pos huv) hm
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left a (max b c)) (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_left ((le_max_left b c).trans (le_max_right a _))
    (show 0 ≤ 2*u*v by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ((le_max_right b c).trans (le_max_right a _)) (sq_nonneg v)
  dsimp [m] at hmax
  linarith only [hmax,h₁,h₂,h₃]

theorem RatioWitness.signs {q : RatioWitness} {row : Row} (hc : q.verify row = true)
    {r : ℝ} (hr : 0 ≤ r) (hl : q.lo*(1+r) ≤ r) (hu : r ≤ q.hi*(1+r)) :
    0 < eval row.internal r ∧ eval row.rhs r < 0 := by
  obtain ⟨hn,hb,hlh,hn₁,hn₂,hb₁,hb₂,hb₃⟩ := of_decide_eq_true hc
  let u := q.hi*(1+r)-r
  let v := r-q.lo*(1+r)
  have h₀ : 0 ≤ u := sub_nonneg.mpr hu
  have h₁ : 0 ≤ v := sub_nonneg.mpr hl
  have hwidth : 0 < (q.hi:ℝ) - q.lo := sub_pos.mpr (by exact_mod_cast hlh)
  have hsum : 0 < u+v := by
    have h := mul_pos hwidth (show 0 < 1+r by linarith)
    dsimp [u,v]
    linarith only [h]
  have hn' := mix_pos h₀ h₁ hsum (by exact_mod_cast hn₁ : (0:ℝ) < q.linear q.lo)
    (by exact_mod_cast hn₂ : (0:ℝ) < q.linear q.hi)
  have hb' := mix_neg h₀ h₁ hsum (by exact_mod_cast hb₁ : (q.quadratic q.lo q.lo:ℝ) < 0)
    (by exact_mod_cast hb₂ : (q.quadratic q.lo q.hi:ℝ) < 0)
    (by exact_mod_cast hb₃ : (q.quadratic q.hi q.hi:ℝ) < 0)
  rw [← eval_trim row.internal, hn, eval_trim, ← eval_trim row.rhs, hb, eval_trim]
  simp only [eval, mul_zero, add_zero]
  dsimp [u,v,linear,quadratic] at hn' hb'
  push_cast at hn' hb'
  constructor
  · apply pos_of_mul_pos_right (a := (q.hi:ℝ)-q.lo) _ hwidth.le
    linarith only [hn']
  · apply neg_of_mul_neg_right (a := ((q.hi:ℝ)-q.lo)^2) _ (sq_nonneg _)
    linarith only [hb']

end EuclideanMidpointRigidity.Spectral
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

def physicalRows : List Row := [
  ⟨[18181730590625/90396, -1214528290625/324, 9690372569148125/361584, -78117707386250/837, 54855357024873125/361584, 240822802071875/20088, -12804869982066875/22599, 2903792094085625/2511, -21959672098688750/22599, -123006358190000/837, 26251936031012500/22599, -2881513061125000/2511, 3613954300000000/7533, -45385000000000/837],
   [-19433936396875/22599, 461634241046875/45198, -190664151884375/5022, 74134184556250/22599, 14748242203296875/45198, -11962914723378125/15066, 4917017881750000/22599, 1532211586384375/729, -29371226273837500/7533, 49296614093187500/22599, 33089180466875000/22599, -20834434562500000/7533, 11059936062500000/7533, -230425000000000/837],
   [-1558916734375/22599, 103232593750/22599, -1942993000000/279, 1539842744781250/22599, -2579701630187500/22599, -982562588312500/2511, 27690842768265625/22599, -5613234239031250/22599, -18883628574687500/7533, 69789331625000000/22599, -15884192492187500/22599, -7301499765625000/7533, 5238603906250000/7533, -38289062500000/279],
   [480612234375/57791853199, 292861816406250/16701845574511],
   [-1]⟩,
  ⟨[],
   [7952323050/143, -333382668375/143, 3883056886900/143, -20171011534275/143, 55880737652600/143, -98664037439525/143, 128233458891500/143, -97359527818125/143, -44321042481250/143, 17295678000000/11, -351305894375000/143, 35195626562500/13, -262353828125000/143, 6773437500000/13],
   [-336013650, 80143231275/22, -138908791575/44, -2114698558175/22, 20375928446475/44, -10796780035750/11, 65459352314375/44, -3242137278125/2, 11106177765625/44, 44428212421875/22, -3729100000000, 52959796875000/11, -42110693359375/11, 13405761718750/11],
   [87927/118976, -118942775/3799576],
   [0, 0, -1]⟩,
  ⟨[-1132045362850/4563, 16559539534925/4212, -706177089793025/36504, 603971784669925/54756, 913488034196450/4563, -4635382387066775/6084, 5557062695176175/4056, -81646553364190625/54756, 14395326513023125/18252, 23852048169671875/27378, -11650879979046875/4563, 11795666952343750/4563, -5606378750000000/4563, 37917968750000/169],
   [822370266875/1404, -10917395920625/8424, -342979034485625/8424, 1007043330342875/4212, -483496826534875/1404, -1548962383670875/2808, 7047870437424625/2808, -4489731782979875/1053, 20029363388696875/4212, -4864471530934375/2106, -1099464154843750/351, 2277068015000000/351, -122722835937500/27, 140044140625000/117],
   [47666471875/54, -862365021250/81, 2687715236875/81, 8093123591875/162, -66193296603125/162, 43493086200625/81, 17630411573750/81, -227247768228125/162, 232766426359375/81, -308951633125000/81, 52680678906250/27, 2972878906250/3, -4260859375000/3, 3619140625000/9],
   [-142588075/6735612, 4517346640625/63384613186],
   [0, -1]⟩,
  ⟨[-2908171473000/797, 50578777601000/797, -1062496997713250/2391, 3979180682587250/2391, -9220934670234500/2391, 14863965752975500/2391, -17075231461615250/2391, 3046417986313750/797, 11928237047675000/2391, -35674400201000000/2391, 50605421504375000/2391, -50393995871875000/2391, 30984168125000000/2391, -2738726562500000/797],
   [-20689584422875/2391, 1125027822525875/7173, -31791018450870125/28692, 57514949262770125/14346, -120302309087469125/14346, 154948559556688375/14346, -78342328390223375/9564, -14941064690111875/14346, 119916452154696875/7173, -408574827697140625/14346, 196145743296953125/7173, -154322277756640625/7173, 34156711835937500/2391, -10963721679687500/2391],
   [56749830816250/2391, -1851938104176875/7173, 2014505027006875/2391, -2114043389696875/7173, -23076503226188750/7173, 44931744011155625/7173, -12035731392953125/2391, 3610270116171875/7173, 23426926914218750/2391, -134713766677343750/7173, 69520915039062500/7173, 45284946484375000/7173, -19228792578125000/2391, 5235800781250000/2391],
   [20602225/137648276, -16434784449890625/50517536709242],
   [0, -1]⟩,
  ⟨[1796204739614119/4917978, -602661791169722197/95900571, 1454292767108002147/28414984, -220285778640102080047/767204568, 32999665583592150307/28414984, -266600436871805734903/85244952, 226470809168901260303/42622476, -2126801622337597703783/383602284, 30043411863241823945/10655619, 254579530795769262125/95900571, -93097262167168729250/10655619, 307372030826016265000/31966857, -149033008011396125000/31966857, 2658365875037500000/3551873],
   [15919359479343875/2458989, -618880471518352840/7376967, 11036260542032757875/29507868, -11901046581914697815/14753934, 4427844042779280590/2458989, -13690840518128816135/2458989, 113105807799034164685/9835956, -210125485179785347825/14753934, 176388312431521479125/14753934, -17445568482720258125/7376967, -36929582677610281250/2458989, 6464476615497750000/273221, -35498637111432500000/2458989, 203249228468750000/63051],
   [2248191907445000/189153, -86413380147960625/567459, 360231561525056875/567459, -591599360324621875/567459, 504762168400681250/567459, -1051579885464295625/567459, 2421865236291288125/567459, -3355652682810289375/567459, 4371084220140493750/567459, -3817307111600500000/567459, -331094723558125000/189153, 1633887491345312500/189153, -384033175062500000/63051, 87309436718750000/63051],
   [-1651468854735/47187452468, 126551881528209375/666077207665081],
   [0, -1]⟩,
  ⟨[78035809493238303125/270875745324, -1069925863870756046875/270875745324, 23345762076006438150625/1083502981296, -7764436635198265196875/135437872662, 992135920496451971875/21245156496, 37061982933260500770625/180583830216, -59958563833227032485625/67718936331, 113863170945655363427500/67718936331, -107770784781387485053750/67718936331, 12660367279199242647500/67718936331, 26370518919344061762500/22572978777, -24419343178016307625000/22572978777, 119200601864712500000/442607427, 387199920625000000/8678577],
   [11298088356973559375/67718936331, 620035923797244621875/135437872662, -3818744873705363956250/67718936331, 13969048282636394309375/67718936331, -506330519931575990625/1672072502, 12265745758678269446875/45145957554, -146139890687665139565625/135437872662, 14563906249192934968750/3983466843, -383932481154884901240625/67718936331, 206189084199104035656250/67718936331, 58470820238814295000000/22572978777, -35197900634383703125000/7524326259, 18349988987749656250000/7524326259, -189007659303125000000/442607427],
   [613468896480171875/1010730393, 19881272562682375000/22572978777, -129129350957955968750/2508108753, 22078742250690216812500/67718936331, -311634312334904000000/336910131, 23837153974515481843750/22572978777, -6639648496112749203125/67718936331, 1770056886054532562500/7524326259, -56946040385251160000000/22572978777, 186881372366319312500000/67718936331, 11497175653913523437500/22572978777, -57222027995337968750000/22572978777, 11709542684236718750000/7524326259, -137983025984375000000/442607427],
   [-400312098265625/216585223256562, 405782900605824218750/26495917189554302843],
   [-1, 1478116250/2508108753]⟩,
  ⟨[-80972213807/5746, 3596165456207/17238, -263893230511301/206856, 903700179599753/206856, -58714836068549/6084, 1560491611707167/103428, -3414384310677917/206856, 521053955181355/68952, 705777226440575/51714, -952419912166000/25857, 2618292320534375/51714, -2528304852784375/51714, 44671232187500/1521, -3903160156250/507],
   [-30387290573459/413712, -1117967812705349/1241136, 107634528835325027/4964544, -328425073599130447/2482272, 120085822585935397/310284, -873673317148831157/1241136, 1569735497552027969/1654848, -111781306062214015/146016, -618387283859697925/2482272, 1959453326753253875/1241136, -395748056950611875/155142, 68612930598190625/23868, -101809380208515625/51714, 852892210937500/1521],
   [-13998320062235/15912, 71338192029845/7344, -854514943581295/31824, -5450817042352475/95472, 21243409804469095/47736, -97937712569760005/95472, 53291924792532325/31824, -188074008703032125/95472, 8299218664116875/15912, 11992355090450000/5967, -48063334995953125/11934, 130418816596953125/23868, -8816948924218750/1989, 165676533203125/117],
   [68976445027/119085620160, -2029974170281575/56031998056424],
   [0, -370841/17238000, -1]⟩,
  ⟨[-47562792854998978000/393966299909, 2297985729070971940625/1181898899727, -10576773585162710495125/787932599818, 62576617520934866145625/1181898899727, -53281710720123364065250/393966299909, 273276995344163705982875/1181898899727, -78643332963061848326125/337685399922, 11909364723276003606625/1181898899727, 173546117122795195435625/393966299909, -1118151822336084158781250/1181898899727, 68449418904849863812500/56280899987, -1201252369470233303750000/1181898899727, 84956247903864125000000/168842699961, -6301048043857812500000/56280899987],
   [120380139371112674750/90915299979, -9651264907339218411125/545491799874, 86550970411697769995125/1090983599748, -76553081688093460140125/545491799874, 25950101082785652163625/272745899937, -41490788028607849617125/545491799874, 9355427423246184187625/51951599988, -178436887580473830484375/545491799874, 401539954669171626653125/545491799874, -287913446494082662109375/272745899937, 24186462812609890000000/38963699991, 33481852130424601562500/272745899937, -5278065771730703125000/12987899997, 2437942455882812500000/12987899997],
   [574375257255030302500/90915299979, -21895077885994074441875/272745899937, 33077340434838039705625/90915299979, -209050794298014568778125/272745899937, 228481650754335717895000/272745899937, -99627309478943642768125/272745899937, -2357764773663797346875/4329299999, 441600001932302909515625/272745899937, -161288426142399828593750/90915299979, 125139509927586456250000/272745899937, 22999543505317437500000/38963699991, -78339175312353007812500/272745899937, -1780468080828125000000/12987899997, 1025406267285156250000/12987899997],
   [-863688370935425/747704744227292, -2330406962312649675000/137205502901382593407],
   [0, -1]⟩,
  ⟨[40026939470233527625/1669726609236, -3425901610919197946125/1669726609236, 452717854351079035172375/20036719310832, -993814731341191881021625/10018359655416, 232219369388262137796875/1178630547696, -401786673653009276832625/5009179827708, -24924072535923859554625/59633093187, 157591421748412705135375/185525178804, -594112950398281783257500/1252294956927, -13929958061725286646875/21225338253, 292150659420033132781250/178899279561, -2059604534894702038437500/1252294956927, 2896036017960640625000/3507829011, -10217292610156250000/68780961],
   [-704300000233893285625/278287768206, 32446009547028867261875/1252294956927, -89542009655527298894375/1113151072824, -58132618296445969680625/5009179827708, 1535751239808716575084375/2504589913854, -609825876904168063221875/417431652309, 574739351826624648210625/477064745496, 231112210200486255509375/294657636924, -1310022595648015746859375/556575536412, 2493865255133051293203125/2504589913854, 307357147776387322656250/178899279561, -1014936196631988160156250/417431652309, 8241004783613164062500/6625899243, -859797090191406250000/3507829011],
   [-868494835312347100000/417431652309, 37393197174078306396875/2504589913854, -88761757455069746084375/2504589913854, 24910181453055833796875/2504589913854, 356485072170170119840625/1252294956927, -3278559280737113431784375/2504589913854, 850346578195645186703125/357798559122, -925942405079199231953125/834863304618, -858136515694269880859375/417431652309, 1254246876853395546875000/417431652309, -66392868431734609375000/59633093187, -403592409311752832031250/1252294956927, 6191009057187500000000/19877697729, -193815634873046875000/3507829011],
   [99644296557225875/6866074838760264, 4495452531268050625000/209990030263482609099],
   [-1, -14208563005/39755395458]⟩]

def denominator : List ℚ := [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500]
def firstNumerator : List ℚ := [-336625/36, 8334625/72, -32944925/72, 26797175/36, -2892100/9, -5319175/9, 2908250/3, -1450000/3]
def secondNumerator : List ℚ := [732875/18, -2026375/9, 1417000/9, 15227875/18, -12871625/9, 2575625/9, 1787500/3, -812500/3]

end EuclideanMidpointRigidity.Spectral
end

section

noncomputable section
open Filter
open scoped Topology
namespace EuclideanMidpointRigidity.MixedChannel
open IntervalPolynomial

theorem charts_cover {s : ℝ} (hs : s<1) : regularDenominator s≠0 ∨ angularDenominator s≠0 := by
  by_contra! h
  apply hs.ne
  have hz : s-1=0 := by
    dsimp only [regularDenominator,angularDenominator] at h
    linear_combination
      (-2*(1295256191907379888716600*s^3-634519150785269947133800*s^2-
        1788139569897362973448352*s-1398297125001887949214245)/6265856580782496416618041935)*h.1 +
      ((458736567967197043920462500*s^5-102035987725222955706454000*s^4-47585359102656904315537450*s^3-
        13257128894786467204938140*s^2-147286490699618687429338912*s+
        54864555288835445483017011)/6265856580782496416618041935)*h.2
  exact sub_eq_zero.mp hz

theorem denominator_eq (s : ℝ) : eval Spectral.denominator s=regularDenominator s := by
  norm_num [Spectral.denominator,eval,regularDenominator]
  ring

theorem numerators_eq (s l h : ℝ) :
    eval Spectral.firstNumerator s*l+eval Spectral.secondNumerator s*h=regular_q s l h := by
  norm_num [Spectral.firstNumerator,Spectral.secondNumerator,eval,regular_q]
  ring

theorem cubic_transport {v : MixedChannel} {s : ℝ} (he : v.Equations s) :
    eval Spectral.denominator s*v.q=eval Spectral.firstNumerator s*v.l+eval Spectral.secondNumerator s*v.h := by
  rw [denominator_eq,numerators_eq]
  exact (regular_coordinates he).1

def inRegular (s l h : ℝ) : MixedChannel :=
  let D := regularDenominator s
  ⟨regular_q s l h/D,l,h,regular_r1w s l h/D,regular_rw1 s l h/D,regular_z1w s l h/D,
    regular_r2w s l h/D,regular_rw2 s l h/D,regular_z2w s l h/D,regular_rot1 s l h/D,regular_rot2 s l h/D⟩

theorem inRegular_eq {v : MixedChannel} {s : ℝ} (he : v.Equations s) (hs : regularDenominator s≠0) :
    inRegular s v.l v.h=v := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := regular_coordinates he
  cases v
  dsimp only [inRegular] at *
  congr 1 <;> apply (div_eq_iff hs).mpr <;> linarith only [a,b,c,d,e,f,g,h,i]

def inAngular (s o p : ℝ) : MixedChannel :=
  let D := angularDenominator s
  ⟨angular_q s o p/D,angular_l s o p/D,angular_h s o p/D,
    angular_r1w s o p/D,angular_rw1 s o p/D,angular_z1w s o p/D,
    angular_r2w s o p/D,angular_rw2 s o p/D,angular_z2w s o p/D,o,p⟩

theorem inAngular_eq {v : MixedChannel} {s : ℝ} (he : v.Equations s) (hs : angularDenominator s≠0) :
    inAngular s v.rot1 v.rot2=v := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := angular_coordinates he
  cases v
  dsimp only [inAngular] at *
  congr 1 <;> apply (div_eq_iff hs).mpr <;> linarith only [a,b,c,d,e,f,g,h,i]

theorem inAngular_equations {s : ℝ} (hs : angularDenominator s≠0) (o p : ℝ) :
    (inAngular s o p).Equations s := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    dsimp only [inAngular] <;> field_simp [hs] <;>
    simp only [angularDenominator,angular_q,angular_l,angular_h,angular_r1w,angular_rw1,angular_z1w,
      angular_r2w,angular_rw2,angular_z2w] <;> ring

theorem eventually_regular (s : ℝ) : ∀ᶠ t in 𝓝[≠] s, regularDenominator t≠0 := by
  let X := Polynomial.X (R := ℝ)
  let f := (X-1)*(2*X-1)*(5*X-1)*(125*X^2+5*X-74)*(170*X^2+16*X+93)
  have heval (t : ℝ) : f.eval t=regularDenominator t := by
    simp [f,X,regularDenominator]
  have hn : f≠0 := by
    intro hz
    have h := heval 0
    rw [hz] at h
    norm_num [regularDenominator] at h
  have hfinite : ∀ᶠ t in Filter.cofinite, f.eval t ≠ 0 :=
    (Polynomial.finite_setOfPred_isRoot hn).compl_mem_cofinite
  exact (hfinite.filter_mono (nhdsNE_le_cofinite s)).mono
    (fun t ht ↦ heval t ▸ ht)

theorem nonnegative_on_channels {F : ℝ → MixedChannel → ℝ} {s : ℝ} (hl : -1< s) (hr : s<1/2)
    {v : MixedChannel} (hv : v.Equations s)
    (hcont : ∀ o p, angularDenominator s≠0 → ContinuousAt (fun t ↦ F t (inAngular t o p)) s)
    (hreg : ∀ t, -1< t → t<1/2 → regularDenominator t≠0 → ∀ w : MixedChannel, w.Equations t → 0≤ F t w) :
    0≤ F s v := by
  by_cases hs : regularDenominator s≠0
  · exact hreg s hl hr hs v hv
  have ha := (charts_cover (lt_trans hr (by norm_num))).resolve_left hs
  have hc := (hcont v.rot1 v.rot2 ha).continuousWithinAt (s := {s}ᶜ)
  have hd : ContinuousAt angularDenominator s := by unfold angularDenominator; fun_prop
  have hne : ∀ᶠ t in 𝓝[≠] s, angularDenominator t≠0 :=
    (hd.eventually_ne ha).filter_mono nhdsWithin_le_nhds
  have bounds : ∀ᶠ t in 𝓝[≠] s, -1< t ∧ t<1/2 :=
    ((lt_mem_nhds hl).and (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[≠] s, 0≤ F t (inAngular t v.rot1 v.rot2) := by
    filter_upwards [eventually_regular s,hne,bounds] with t ht hd hb
    exact hreg t hb.1 hb.2 ht _ (inAngular_equations hd _ _)
  simpa only [inAngular_eq hv ha] using ge_of_tendsto hc hpos

end EuclideanMidpointRigidity.MixedChannel
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral.QuarticRows
open IntervalPolynomial Quartic MixedChannel

def kind : Fin 4 → Reduction := ![.c111,.c222,.c112,.c122]
def scale : Fin 4 → ℝ := ![279/26,44/25,39/61,3188/82875]
def table (i : Fin 4) : Row := physicalRows.getD i.val Row.zero

theorem internal_eq (i : Fin 4) (t n : ℝ) :
    (kind i).internal t n/scale i=eval (table i).internal (t^2)*(t^2*n^2)-eval (table i).rhs (t^2) := by
  fin_cases i <;> norm_num [kind,scale,table,physicalRows,Reduction.internal,eval,List.getD] <;> ring

private theorem regular_formula (i : Fin 4) {s : ℝ} (hd : regularDenominator s≠0) (l h : ℝ) :
    (kind i).external s (inRegular s l h)/scale i=(table i).atChannel s (l/regularDenominator s) (h/regularDenominator s) := by
  have hgap : 1-2*s≠0 := by
    intro hz
    apply hd
    have he : 2*s-1=0 := by linarith only [hz]
    simp [regularDenominator,he]
  fin_cases i <;>
    norm_num [kind,scale,table,physicalRows,Row.atChannel,eval,List.getD,Reduction.external,inRegular] <;>
    field_simp [hd,hgap] <;>
    simp only [regularDenominator,regular_q,regular_r1w,regular_rw1,regular_z1w,
      regular_r2w,regular_rw2,regular_z2w] <;> ring

theorem external_eq (i : Fin 4) {v : MixedChannel} {s : ℝ} (hv : v.Equations s) (hd : regularDenominator s≠0) :
    (kind i).external s v/scale i=(table i).atChannel s (v.l/regularDenominator s) (v.h/regularDenominator s) := by
  simpa only [inRegular_eq hv hd] using regular_formula i hd v.l v.h

theorem geometric_row {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : LiftedSection.SpectralFrame S p ι) (i : Fin 4) :
    let c := S.core p
    let v := fun j ↦ S.channel p (B.w j)
    (∑ j, (kind i).external (B.value j) (v j)/scale i)+eval (table i).internal (c.t^2)*(c.t^2*c.n^2)=
      eval (table i).rhs (c.t^2) := by
  let c := S.core p
  have ht : c.t≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  have h := (kind i).identity (S.normalized_entries hm) ht (geometric_quartic_moments hm B)
  have hz : (kind i).target c=0 := by fin_cases i <;> rfl
  change (kind i).internal c.t c.n+_= (kind i).target c at h
  rw [hz] at h
  have q := congrArg (fun z : ℝ ↦ z/scale i) h
  simp only [add_div,zero_div,Finset.sum_div,internal_eq] at q
  dsimp only
  change _+eval (table i).internal (c.t^2)*(c.t^2*c.n^2)=eval (table i).rhs (c.t^2)
  linarith only [q]

end EuclideanMidpointRigidity.Spectral.QuarticRows
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral.DerivativeRows
open IntervalPolynomial Quartic MixedChannel LiftedSection

def combine (i : Fin 3) (z₁ zM zN z₂ source : ℝ) : ℝ :=
  let k := ResonantPlane.k
  ![zM+k*zN+k*source,z₁-(650/153)*k*zN-2*(650/153)*k*source,z₂+(159/1300)*zN-(159/1300)*source] i

def internal (i : Fin 3) (t n : ℝ) := combine i (CubicSlot.d1.internal t n) (CubicSlot.m.internal t n) (CubicSlot.n.internal t n)
  (CubicSlot.d2.internal t n) (ratioSource t n)

def external (i : Fin 3) (s : ℝ) (v : MixedChannel) := combine i (CubicSlot.d1.external s v) (CubicSlot.m.external s v) (CubicSlot.n.external s v)
  (CubicSlot.d2.external s v) 0

def scale : Fin 3 → ℝ := ![6830525/89549098,67/52,2/5]

def table (i : Fin 3) : Row := physicalRows.getD (4+i.val) Row.zero

theorem internal_eq (i : Fin 3) (t n : ℝ) :
    internal i t n/scale i=eval (table i).internal (t^2)*(t^2*n^2)-eval (table i).rhs (t^2) := by
  fin_cases i <;> norm_num [internal,scale,table,combine,CubicSlot.internal,CubicSlot.reconstruction,
    CubicSlot.framePart,Reduction.internal,ResonantPlane.k,ratioSource,physicalRows,eval,List.getD] <;> ring

private theorem regular_formula (i : Fin 3) {s : ℝ} (hd : regularDenominator s≠0) (l h : ℝ) :
    external i s (inRegular s l h)/scale i=(table i).atChannel s (l/regularDenominator s) (h/regularDenominator s) := by
  have hgap : 1-2*s≠0 := by
    intro hz
    apply hd
    have he : 2*s-1=0 := by linarith only [hz]
    simp [regularDenominator,he]
  fin_cases i <;>
    norm_num [external,combine,scale,table,Row.atChannel,eval,List.getD,physicalRows,CubicSlot.external,
      CubicSlot.reconstruction,CubicSlot.angular,Reduction.external,inRegular,ResonantPlane.k] <;>
    field_simp [hd,hgap] <;>
    simp only [regularDenominator,regular_q,regular_r1w,regular_rw1,regular_z1w,regular_r2w,regular_rw2,
      regular_z2w,regular_rot1,regular_rot2] <;> ring

theorem external_eq (i : Fin 3) {v : MixedChannel} {s : ℝ} (hv : v.Equations s) (hd : regularDenominator s≠0) :
    external i s v/scale i=(table i).atChannel s (v.l/regularDenominator s) (v.h/regularDenominator s) := by
  simpa only [inRegular_eq hv hd] using regular_formula i hd v.l v.h

theorem raw_geometric_row {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : Fin 3) :
    internal i (S.ratio p) (S.core p).n+∑ j, external i (B.value j) (S.channel p (B.w j))=0 := by
  obtain ⟨q₁,q₂,q₃⟩ := S.differentiated_relations hm
  have h₁ := CubicSlot.weighted_identity hm B .d1
  have hM := CubicSlot.weighted_identity hm B .m
  have hN := CubicSlot.weighted_identity hm B .n
  have h₂ := CubicSlot.weighted_identity hm B .d2
  dsimp only [CubicSlot.weight,CubicSlot.shape,one_mul] at h₁ hM hN h₂
  have ht : (S.core p).t=S.ratio p := rfl
  have hn : S.shape S.x S.y S.y p=(S.core p).n := rfl
  simp only [ht,one_mul] at h₁ hM hN h₂
  simp only [hn] at q₁ q₂ q₃
  rw [hM,hN] at q₁
  rw [h₁,hN] at q₂
  rw [h₂,hN] at q₃
  fin_cases i <;>
    simp [internal,external,combine,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  · linear_combination q₁
  · linear_combination q₂
  · linear_combination q₃

theorem geometric_row {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : Fin 3) :
    let c := S.core p
    let v := fun j ↦ S.channel p (B.w j)
    (∑ j, external i (B.value j) (v j)/scale i)+eval (table i).internal (c.t^2)*(c.t^2*c.n^2)=
      eval (table i).rhs (c.t^2) := by
  have h := raw_geometric_row hm B i
  have q := congrArg (fun z : ℝ ↦ z/scale i) h
  simp only [add_div,zero_div,Finset.sum_div,internal_eq] at q
  dsimp only
  rw [show (S.core p).t=S.ratio p from rfl]
  linarith only [q]

end EuclideanMidpointRigidity.Spectral.DerivativeRows

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def axisU (C : (Space d) → (Cubic d)) (p e : (Space d)) := firstProduct C p e e e
def axisV (C : (Space d) → (Cubic d)) (p e : (Space d)) := secondProduct C p e e e e

def axisUDerivative (a : ℝ) (C : (Space d) → (Cubic d)) (p e : (Space d)) : (Space d) :=
  let q := liftStep a (fderiv ℝ C p) e
  axisV C p e + firstProduct C p q e e + firstProduct C p e q e + firstProduct C p e e q

def axisMoment (a : ℝ) (C : (Space d) → (Cubic d)) (p e : (Space d)) : (Space d) :=
  let U := axisU C p e
  a • axisV C p e + (13:ℝ) • firstProduct C p U e e - (11:ℝ) • firstProduct C p e e U

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem transport_algebra {a : ℝ} (ha : a≠0) (J : (Space d) →L[ℝ] (Cubic d))
    (H : (Space d) →L[ℝ] (Space d) →L[ℝ] (Cubic d)) (e U V W Y : (Space d)) (hsym : H U e=H e U)
    (hW : a • W = a^3 • U + (4:ℝ) • K (J V) e e - (8:ℝ) • K (J e) e V +
      (10:ℝ) • K (H e e) e U - (14:ℝ) • K (H e U) e e) :
    let k := (2*a)⁻¹
    let q := k • U
    a • (W+K (H q e) e e+K (H e q) e e+K (H e e) q e+K (H e e) e q) +
      (13:ℝ) • (K (H e U) e e+K (J Y) e e+K (J U) q e+K (J U) e q) -
      (11:ℝ) • (K (H e e) e U+K (J q) e U+K (J e) q U+K (J e) e Y) =
    a^3 • U + (4:ℝ) • K (J V) e e - (8:ℝ) • K (J e) e V +
      (13:ℝ) • K (J Y) e e - (11:ℝ) • K (J e) e Y +
      (15*k) • K (J U) e U - (11*k) • K (J e) U U := by
  have hk : a*(2*a)⁻¹=(1/2:ℝ) := by field_simp
  letI : AddMonoid (Cubic d) := (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid
  simp only [map_smul,smul_apply,K_smul_coeff,K_smul_left,K_smul_right,
    hsym,K_symm (H e e) U e,K_symm (J U) U e,smul_add,smul_smul,hk]
  linear_combination (norm := module) hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem critical_axis_transport {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hm : MidpointJetEquations Ω C)
    (x e : ℝ → (Space d)) {t a : ℝ} (ha : a≠0) (ht : x t ∈ Ω)
    (haxis : K (C (x t)) (e t) (e t)=a • e t) (hx : HasDerivAt x (e t) t)
    (he : HasDerivAt e (liftStep a (fderiv ℝ C (x t)) (e t)) t) :
    let p := x t
    let z := e t
    let U := axisU C p z
    let V := axisV C p z
    let Y := axisUDerivative a C p z
    let k := (2*a)⁻¹
    HasDerivAt (fun s ↦ axisMoment a C (x s) (e s))
      (a^3 • U + (4:ℝ) • firstProduct C p V z z - (8:ℝ) • firstProduct C p z z V +
       (13:ℝ) • firstProduct C p Y z z - (11:ℝ) • firstProduct C p z z Y +
       (15*k) • firstProduct C p U z U - (11*k) • firstProduct C p z U U) t := by
  let p := x t
  let z := e t
  let U := axisU C p z
  let V := axisV C p z
  let Y := axisUDerivative a C p z
  let J := fderiv ℝ C p
  let H := fderiv ℝ (fderiv ℝ C) p
  let W := thirdProduct C p z z z z z
  have hc := hC.contDiffAt (hΩ.mem_nhds ht)
  have hu : HasDerivAt (fun s ↦ axisU C (x s) (e s)) Y t := hasDerivAt_firstProduct C hc hx he he he
  have hv := hasDerivAt_secondProduct C hc hx he he he he
  have hr := hasDerivAt_firstProduct C hc hx hu he he
  have hz := hasDerivAt_firstProduct C hc hx he he hu
  have hd := ((hv.fun_const_smul a).fun_add (hr.fun_const_smul (13:ℝ))).fun_sub (hz.fun_const_smul (11:ℝ))
  have hS : H U z=H z U := (hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) U z
  have heq := transport_algebra ha J H z U V W Y hS (critical_sixth_vector hΩ hC hm ht z a haxis)
  dsimp only [p,z,U,V,W,Y,J,H] at heq
  dsimp only [firstProduct,secondProduct,thirdProduct,axisU,axisV,liftStep] at hd heq ⊢
  rw [← heq]
  exact hd

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def sectionU (p : (Space d)) := axisU S.field p (S.axis p)
def sectionV (p : (Space d)) := axisV S.field p (S.axis p)
def sectionY (p : (Space d)) := axisUDerivative (S.a p) S.field p (S.axis p)
def force (p : (Space d)) := axisMoment (S.a p) S.field p (S.axis p)

def forceSource (p : (Space d)) : (Space d) :=
  let U := S.sectionU p
  let V := S.sectionV p
  let Y := S.sectionY p
  let e := S.axis p
  let k := (2*S.a p)⁻¹
  (S.a p)^3 • U+(4:ℝ) • firstProduct S.field p V e e-(8:ℝ) • firstProduct S.field p e e V+
    (13:ℝ) • firstProduct S.field p Y e e-(11:ℝ) • firstProduct S.field p e e Y+
    (15*k) • firstProduct S.field p U e U-(11*k) • firstProduct S.field p e U U

def axisRay (p : (Space d)) (t : ℝ) := p+t • S.axis p

@[simp] theorem axisRay_zero (p : (Space d)) : S.axisRay p 0=p := by simp [axisRay]

theorem ray_rescale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : (Space d)} {f : (Space d) → V} {v : V}
    (h : HasDerivAt (f ∘ S.axisRay p) v 0) : HasDerivAt (f ∘ S.axisLine p) ((S.a p/S.u p) • v) 0 := by
  let m := S.a p/S.u p
  have dt : HasDerivAt (fun z : ℝ ↦ m*z) m 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul m
  have hd := h.scomp_of_eq 0 dt (by simp)
  have heq : f ∘ S.axisLine p=(f ∘ S.axisRay p) ∘ (fun z : ℝ ↦ m*z) := by
    funext z
    simp only [Function.comp_apply,axisLine,axisRay,smul_smul,m,mul_comm z]
  rw [heq]
  exact hd

theorem ray_derivatives {p : (Space d)} (hp : p ∈ S.domain) :
    HasDerivAt (S.sectionU ∘ S.axisRay p) (S.sectionY p) 0 ∧
    DifferentiableAt ℝ (S.sectionV ∘ S.axisRay p) 0 ∧
    HasDerivAt ((fun q ↦ axisMoment (S.a p) S.field q (S.axis q)) ∘ S.axisRay p) (S.forceSource p) 0 := by
  let l := S.axisRay p
  let z := S.axis ∘ l
  have hl : l 0=p := S.axisRay_zero p
  have dz : z 0=S.axis p := by simp [z,hl]
  have dx : HasDerivAt l (S.axis p) 0 := by
    change HasDerivAt (fun t : ℝ ↦ p+t • S.axis p) _ _
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (S.axis p)).const_add p
  have he := (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have de := he.hasFDerivAt.comp_hasDerivAt_of_eq 0 dx hl.symm
  rw [S.lift p hp] at de
  have dc : ContDiffAt ℝ ∞ S.field (l 0) := hl ▸ S.smooth.contDiffAt (S.isOpen.mem_nhds hp)
  have u := hasDerivAt_firstProduct S.field dc dx de de de
  have v := hasDerivAt_secondProduct S.field dc dx de de de de
  have dx' : HasDerivAt l (z 0) 0 := dz ▸ dx
  have de' : HasDerivAt z (liftStep (S.a p) (fderiv ℝ S.field (l 0)) (z 0)) 0 := by rw [hl,dz]; exact de
  have h := critical_axis_transport S.isOpen S.smooth S.equations l z (a := S.a p) (S.positive p hp).ne'
    (hl ▸ hp) (by rw [hl,dz]; exact S.critical p hp) dx' de'
  simp only [Function.comp_apply,hl] at u
  simp only [hl,dz] at h
  exact ⟨u,v.differentiableAt,h⟩

theorem force_derivative {p : (Space d)} (hp : p ∈ S.domain) :
    HasDerivAt (S.force ∘ S.axisLine p) ((S.a p/S.u p) • S.forceSource p) 0 := by
  obtain ⟨_,dv,hf⟩ := S.ray_derivatives hp
  have hF := S.ray_rescale hf
  have hV := S.ray_rescale (f := S.sectionV) dv.hasDerivAt
  have ha := (S.rate_a hp).sub_const (S.a p)
  have h := (ha.smul hV).fun_add hF
  simp only [Function.comp_apply,axisLine_zero,sub_self,zero_smul,add_zero,zero_add] at h
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  let q := S.axisLine p t
  let r := (13:ℝ) • firstProduct S.field q (S.sectionU q) (S.axis q) (S.axis q)
  let z := (11:ℝ) • firstProduct S.field q (S.axis q) (S.axis q) (S.sectionU q)
  change S.a q • S.sectionV q+r-z=(S.a q-S.a p) • S.sectionV q+(S.a p • S.sectionV q+r-z)
  module

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

local instance (d : ℕ) : AddMonoid (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid

def rMap (p : (Space d)) : (Space d) →ₗ[ℝ] (Space d) where
  toFun l := K (S.jet p l) (S.axis p) (S.axis p)
  map_add' _ _ := by simp only [map_add,K_add_coeff]
  map_smul' _ _ := by simp only [map_smul,K_smul_coeff,RingHom.id_apply]

def zMap (p : (Space d)) : (Space d) →ₗ[ℝ] (Space d) := ((S.jet p (S.axis p)).val (S.axis p)).toLinearMap

def axialU (p : (Space d)) : (Space d) := (7/13:ℝ) • S.x p
def drift (p : (Space d)) : ℝ := S.rate S.u p/S.u p
def theta (p : (Space d)) : (Space d) := (7/13:ℝ) • (S.drift p • S.x p+S.rate S.x p)
def correction (p : (Space d)) : (Space d) := S.rMap p (S.axialU p)+(2:ℝ) • S.zMap p (S.axialU p)
def psi (p : (Space d)) : (Space d) := S.theta p-(12:ℝ) • S.zMap p (S.axialU p)+(25/2:ℝ) • S.rMap p (S.axialU p)
def forceTerm (p : (Space d)) : (Space d) :=
  (17:ℝ) • S.rMap p (S.theta p)-(19:ℝ) • S.zMap p (S.theta p)-
    (2:ℝ) • S.rMap p (S.correction p)+(4:ℝ) • S.zMap p (S.correction p)+
    ((7/13:ℝ)^2/2) • ((15:ℝ) • K (S.jet p (S.x p)) (S.axis p) (S.x p)-
      (11:ℝ) • K (S.jet p (S.axis p)) (S.x p) (S.x p))

theorem sectionU_eq {p : (Space d)} (hm : S.IsMixed p) : S.sectionU p=S.u p • S.axialU p := by
  change K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)=_
  rw [S.axial_jet hm,axialU,smul_smul,mul_comm]

theorem sectionY_eq {p : (Space d)} (hm : S.IsMixed p) : S.sectionY p=((S.u p)^2/S.a p) • S.theta p := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  obtain ⟨u,_,x,_⟩ := S.smooth_frame hm
  have dU := S.ray_rescale (S.ray_derivatives hm.1).1
  have du := S.along_axis_rate (u.differentiableAt (by simp))
  have dx := S.along_axis_rate (x.differentiableAt (by simp))
  have near : ∀ᶠ t in 𝓝 (0:ℝ), S.IsMixed (S.axisLine p t) :=
    (S.axisLine_derivative p).continuousAt (S.axisLine_zero p ▸ S.eventually_mixed hm)
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), S.sectionU (S.axisLine p t)=
      (7/13:ℝ) • (S.u (S.axisLine p t) • S.x (S.axisLine p t)) := by
    filter_upwards [near] with t ht
    rw [S.sectionU_eq ht,axialU,smul_comm]
  have h := dU.unique (((du.smul dx).fun_const_smul (7/13:ℝ)).congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,axisLine_zero] at h
  apply ext_inner_right ℝ
  intro w
  have hh := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) h
  simp only [theta,drift,real_inner_smul_left,inner_add_left] at hh ⊢
  linear_combination (norm := (field_simp [hu,ha]; ring)) (S.u p/S.a p)*hh

theorem first_scaled {p : (Space d)} (hm : S.IsMixed p) (z v w : (Space d)) :
    firstProduct S.field p z v w=S.u p • K (S.jet p z) v w := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  simp only [firstProduct,jet,smul_apply,K_smul_coeff,smul_smul,mul_inv_cancel₀ hu,one_smul]

theorem first_r {p : (Space d)} (hm : S.IsMixed p) (z : (Space d)) :
    firstProduct S.field p z (S.axis p) (S.axis p)=S.u p • S.rMap p z := S.first_scaled hm _ _ _

theorem first_z {p : (Space d)} (hm : S.IsMixed p) (z : (Space d)) :
    firstProduct S.field p (S.axis p) (S.axis p) z=S.u p • S.zMap p z := S.first_scaled hm _ _ _

theorem sectionV_eq {p : (Space d)} (hm : S.IsMixed p) :
    S.sectionV p=((S.u p)^2/S.a p) • (S.theta p-(1/2:ℝ) • S.correction p) := by
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  have step : liftStep (S.a p) (fderiv ℝ S.field p) (S.axis p)=(S.u p/(2*S.a p)) • S.axialU p := by
    change (2*S.a p)⁻¹ • S.sectionU p=_
    rw [S.sectionU_eq hm,smul_smul]
    congr 1
    ring
  have h : S.sectionY p=S.sectionV p+((S.u p)^2/(2*S.a p)) • S.correction p := by
    change axisUDerivative _ _ _ _=axisV _ _ _+_
    dsimp only [axisUDerivative]
    rw [step]
    simp only [S.first_scaled hm,map_smul,K_smul_coeff,K_smul_left,K_smul_right,
      K_symm (S.jet p (S.axis p)) (S.axialU p) (S.axis p)]
    change _=axisV _ _ _+_ • (K (S.jet p (S.axialU p)) (S.axis p) (S.axis p)+
      (2:ℝ) • K (S.jet p (S.axis p)) (S.axis p) (S.axialU p))
    apply ext_inner_right ℝ
    intro w
    simp only [inner_add_left,real_inner_smul_left]
    ring
  rw [S.sectionY_eq hm] at h
  apply ext_inner_right ℝ
  intro w
  have hh := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) h
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at hh ⊢
  linear_combination (norm := (field_simp [ha]; ring)) -hh

theorem force_eq {p : (Space d)} (hm : S.IsMixed p) : S.force p=(S.u p)^2 • S.psi p := by
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  change S.a p • S.sectionV p+(13:ℝ) • firstProduct S.field p (S.sectionU p) (S.axis p) (S.axis p)-
    (11:ℝ) • firstProduct S.field p (S.axis p) (S.axis p) (S.sectionU p)=_
  rw [S.sectionV_eq hm,S.first_r hm,S.first_z hm,S.sectionU_eq hm]
  apply ext_inner_right ℝ
  intro w
  simp only [correction,psi,map_smul,inner_add_left,inner_sub_left,real_inner_smul_left]
  field_simp [ha]
  ring

theorem forceSource_eq {p : (Space d)} (hm : S.IsMixed p) :
    (S.a p/S.u p) • S.forceSource p=(S.a p)^4 • S.axialU p+(S.u p)^2 • S.forceTerm p := by
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  have ha : S.a p≠0 := (S.positive _ hm.1).ne'
  dsimp only [forceSource]
  simp only [S.first_r hm,S.first_z hm,S.sectionV_eq hm,S.sectionY_eq hm,S.sectionU_eq hm,map_smul,map_sub]
  simp only [S.first_scaled hm,axialU,map_smul,K_smul_coeff,K_smul_left,K_smul_right]
  apply ext_inner_right ℝ
  intro w
  simp only [forceTerm,axialU,inner_add_left,inner_sub_left,real_inner_smul_left]
  field_simp [ha,hu]
  ring

theorem normalized_force_rate {p : (Space d)} (hm : S.IsMixed p) :
    HasDerivAt (S.force ∘ S.axisLine p) ((S.a p)^4 • S.axialU p+(S.u p)^2 • S.forceTerm p) 0 := by
  rw [← S.forceSource_eq hm]
  exact S.force_derivative hm.1

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

def phiX : ℝ := 191351125/19084234
def phiY : ℝ := -660275/2245204

theorem drift_eq {p : (Space d)} (hm : S.IsMixed p) :
    S.drift p= -(1261750/734009)*(S.ratio p)^2*(S.core p).n := by
  rw [drift,(S.ratio_rates hm).1,← S.shape_n p]
  rfl

theorem psi_components {p : (Space d)} (hm : S.IsMixed p) :
    ⟪S.psi p,S.x p⟫_ℝ =phiX*(S.ratio p)^2*(S.core p).n ∧
    ⟪S.psi p,S.y p⟫_ℝ =phiY*S.ratio p*(S.core p).n := by
  have hn := S.normalized_entries hm
  have ht : (S.core p).t=S.ratio p := rfl
  obtain ⟨hx,_,hxy,_,_,_,_,_⟩ := S.plane_data hm
  have dx := (S.smooth_frame hm).2.2.1.differentiableAt (by simp)
  obtain ⟨_,_,xx,_,xy,_⟩ := S.internal_rotations hm
  have r₁ : ⟪S.rMap p (S.x p),S.x p⟫_ℝ =(S.core p).r11 := rfl
  have r₂ : ⟪S.rMap p (S.x p),S.y p⟫_ℝ =(S.core p).r21 := rfl
  have z₁ : ⟪S.zMap p (S.x p),S.x p⟫_ℝ =(S.core p).z11 := rfl
  have z₂ : ⟪S.zMap p (S.x p),S.y p⟫_ℝ =(S.core p).z12 := rfl
  simp only [psi,theta,axialU,map_smul,inner_add_left,inner_sub_left,real_inner_smul_left,
    S.rate_coordinate dx,xx,xy,r₁,r₂,z₁,z₂,real_inner_self_eq_norm_sq,hx,hxy,S.drift_eq hm,
    omega,hn.r11,hn.r21,hn.z11,hn.z12,hn.m,ht,phiX,phiY,ResonantPlane.k]
  constructor <;> ring

theorem force_projection {p : (Space d)} (hm : S.IsMixed p) {f : (Space d) → (Space d)} (df : DifferentiableAt ℝ f p) {v : ℝ}
    (dv : HasDerivAt ((fun q ↦ ⟪S.psi q,f q⟫_ℝ) ∘ S.axisLine p) v 0) :
    v+2*S.drift p*⟪S.psi p,f p⟫_ℝ -⟪S.psi p,S.rate f p⟫_ℝ -⟪S.forceTerm p,f p⟫_ℝ =
      (S.a p)^4/(S.u p)^2*⟪S.axialU p,f p⟫_ℝ := by
  have du := S.along_axis_rate ((S.smooth_frame hm).1.differentiableAt (by simp))
  have h₁ := (S.normalized_force_rate hm).inner ℝ (S.along_axis_rate df)
  have h₂ := (du.mul du).mul dv
  have near : ∀ᶠ t in 𝓝 (0:ℝ), S.IsMixed (S.axisLine p t) :=
    (S.axisLine_derivative p).continuousAt (S.axisLine_zero p ▸ S.eventually_mixed hm)
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), ⟪S.force (S.axisLine p t),f (S.axisLine p t)⟫_ℝ =
      (S.u (S.axisLine p t)*S.u (S.axisLine p t))*⟪S.psi (S.axisLine p t),f (S.axisLine p t)⟫_ℝ := by
    filter_upwards [near] with t ht
    rw [S.force_eq ht,real_inner_smul_left,pow_two]
  have h := h₁.unique (h₂.congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,axisLine_zero,Pi.mul_apply,S.force_eq hm,real_inner_smul_left,inner_add_left] at h
  have hu : S.u p≠0 := (norm_pos_iff.mpr hm.2.1).ne'
  unfold drift
  linear_combination (norm := (field_simp [hu]; ring)) -((S.u p)⁻¹^2)*h

theorem projected_equations {p : (Space d)} (hm : S.IsMixed p) :
    let t := S.ratio p
    let n := (S.core p).n
    let v := S.rate S.ratio p
    let w := S.rate (S.shape S.x S.y S.y) p
    phiX*(2*t*v*n+t^2*w)+2*S.drift p*(phiX*t^2*n)-⟪S.psi p,S.rate S.x p⟫_ℝ -⟪S.forceTerm p,S.x p⟫_ℝ =
      (7/13)*(S.a p)^4/(S.u p)^2 ∧
    phiY*(v*n+t*w)+2*S.drift p*(phiY*t*n)-⟪S.psi p,S.rate S.y p⟫_ℝ -⟪S.forceTerm p,S.y p⟫_ℝ =0 := by
  obtain ⟨hu,hv,hx,hy⟩ := S.smooth_frame hm
  have dx := hx.differentiableAt (by simp)
  have dy := hy.differentiableAt (by simp)
  have dN := (S.shape_derivative hm dx dy dy).differentiableAt.hasDerivAt
  change HasDerivAt ((S.shape S.x S.y S.y) ∘ S.axisLine p) (S.rate (S.shape S.x S.y S.y) p) 0 at dN
  have dr : DifferentiableAt ℝ S.ratio p :=
    (hv.div hu (show S.u p≠0 from (norm_pos_iff.mpr hm.2.1).ne')).differentiableAt (by simp)
  have dt := S.along_axis_rate dr
  have near : ∀ᶠ z in 𝓝 (0:ℝ), S.IsMixed (S.axisLine p z) :=
    (S.axisLine_derivative p).continuousAt (S.axisLine_zero p ▸ S.eventually_mixed hm)
  have ex : ∀ᶠ z in 𝓝 (0:ℝ), ⟪S.psi (S.axisLine p z),S.x (S.axisLine p z)⟫_ℝ =
      phiX*(S.ratio (S.axisLine p z)*S.ratio (S.axisLine p z)*S.shape S.x S.y S.y (S.axisLine p z)) := by
    filter_upwards [near] with z hz
    have h := (S.psi_components hz).1
    change _=phiX*(S.ratio _)^2*S.shape S.x S.y S.y _ at h
    linear_combination h
  have ey : ∀ᶠ z in 𝓝 (0:ℝ), ⟪S.psi (S.axisLine p z),S.y (S.axisLine p z)⟫_ℝ =
      phiY*(S.ratio (S.axisLine p z)*S.shape S.x S.y S.y (S.axisLine p z)) := by
    filter_upwards [near] with z hz
    have h := (S.psi_components hz).2
    change _=phiY*S.ratio _*S.shape S.x S.y S.y _ at h
    linear_combination h
  have q₁ := S.force_projection hm dx (((((dt.mul dt).mul dN).const_mul phiX)).congr_of_eventuallyEq ex)
  have q₂ := S.force_projection hm dy (((dt.mul dN).const_mul phiY).congr_of_eventuallyEq ey)
  obtain ⟨h₀,_,hxy,_,_,_,_,_⟩ := S.plane_data hm
  simp only [Function.comp_apply,axisLine_zero,Pi.mul_apply,axialU,real_inner_smul_left,real_inner_self_eq_norm_sq,
    h₀,hxy,one_pow,mul_one,mul_zero,(S.psi_components hm).1,(S.psi_components hm).2,
    show S.shape S.x S.y S.y p=(S.core p).n from rfl] at q₁ q₂
  exact ⟨by linear_combination q₁,by linear_combination q₂⟩

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity
open Quartic

inductive ForceAxis | negative | positive

def ForceAxis.pick {α : Type*} (i : ForceAxis) (x y : α) := match i with
  | .negative => x | .positive => y

structure ForceColumn where
  x : ℝ
  dx : ℝ
  df : ℝ
  rx : ℝ
  zx : ℝ
  ro : ℝ
  zo : ℝ

def ForceColumn.cost (c : ForceColumn) (h : ℝ) : ℝ :=
  let l : ℝ := 7/13
  let v := l*(h*c.x+c.dx)
  let f := v-12*l*c.zx+(25/2)*l*c.rx
  f*c.df+(17*c.ro-19*c.zo)*v-2*(c.ro-2*c.zo)*l*(c.rx+2*c.zx)

namespace LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def forceColumn (p f g w : (Space d)) : ForceColumn :=
  ⟨⟪S.x p,w⟫_ℝ,⟪S.rate S.x p,w⟫_ℝ,⟪g,w⟫_ℝ,⟪S.rMap p (S.x p),w⟫_ℝ,
    ⟪S.zMap p (S.x p),w⟫_ℝ,⟪S.rMap p w,f⟫_ℝ,⟪S.zMap p w,f⟫_ℝ⟩

theorem linear_coordinates {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d)) (L : (Space d) →ₗ[ℝ] (Space d)) (v f : (Space d)) :
    ⟪L v,f⟫_ℝ =∑ j, ⟪v,B j⟫_ℝ *⟪L (B j),f⟫_ℝ := by
  have h := congrArg (fun z : (Space d) ↦ ⟪L z,f⟫_ℝ) (B.sum_repr' v)
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm v]

theorem force_contraction {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d)) (p f g : (Space d)) :
    ⟪S.psi p,g⟫_ℝ +⟪S.forceTerm p,f⟫_ℝ =
      (∑ i, (S.forceColumn p f g (B i)).cost (S.drift p))+
      ((7/13:ℝ)^2/2)*(15*jetEntry (S.jet p) (S.x p) (S.axis p) (S.x p) f-
        11*jetEntry (S.jet p) (S.axis p) (S.x p) (S.x p) f) := by
  have hp : ⟪S.psi p,g⟫_ℝ =∑ i, ⟪S.psi p,B i⟫_ℝ *⟪g,B i⟫_ℝ := by
    rw [← B.sum_inner_mul_inner (S.psi p) g]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [real_inner_comm g])
  let X := S.theta p
  let Y := S.correction p
  let R := S.rMap p
  let Z := S.zMap p
  have h : (∑ i, (S.forceColumn p f g (B i)).cost (S.drift p))=
      (∑ i, ⟪S.psi p,B i⟫_ℝ *⟪g,B i⟫_ℝ)+17*(∑ i, ⟪X,B i⟫_ℝ *⟪R (B i),f⟫_ℝ)-
      19*(∑ i, ⟪X,B i⟫_ℝ *⟪Z (B i),f⟫_ℝ)-2*(∑ i, ⟪Y,B i⟫_ℝ *⟪R (B i),f⟫_ℝ)+
      4*(∑ i, ⟪Y,B i⟫_ℝ *⟪Z (B i),f⟫_ℝ) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [X,Y,R,Z,ForceColumn.cost,forceColumn,psi,correction,theta,axialU]
    simp only [map_smul,inner_add_left,inner_sub_left,real_inner_smul_left]
    ring
  rw [h,← hp,← linear_coordinates B R X f,← linear_coordinates B Z X f,
    ← linear_coordinates B R Y f,← linear_coordinates B Z Y f]
  simp only [X,Y,R,Z,forceTerm,inner_add_left,inner_sub_left,real_inner_smul_left,jetEntry,cubicEntry]
  ring

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace ContDiff
namespace EuclideanMidpointRigidity
open Quartic LiftedSection

namespace ForceAxis

def field {d : ℕ} (i : ForceAxis) (S : LiftedSection d) := i.pick S.x S.y

def coreColumn (i : ForceAxis) (P : CoreEntries) (O : ℝ) : Fin 3 → ForceColumn :=
  ![⟨0,-7/26,i.pick (-7/26) 0,1,7/13,i.pick (7/13) 0,i.pick (7/13) 0⟩,
    ⟨1,0,i.pick 0 O,P.r11,P.z11,i.pick P.r11 P.r21,i.pick P.z11 P.z12⟩,
    ⟨0,-O,i.pick (-O) 0,P.r21,P.z12,i.pick P.r12 P.r22,i.pick P.z12 P.z22⟩]

def outsideColumn (i : ForceAxis) (t : ℝ) (v : MixedChannel) : ForceColumn :=
  ⟨0,v.rot1,i.pick v.rot1 (v.rot2/t),v.rw1,v.z1w,i.pick v.r1w (v.r2w/t),i.pick v.z1w (v.z2w/t)⟩

def directJet (i : ForceAxis) (P : CoreEntries) : ℝ :=
  ((7/13:ℝ)^2/2)*(15*i.pick P.j1xx P.j1xy-11*i.pick P.s111 P.s112)

def coreCost (i : ForceAxis) (P : CoreEntries) (O h : ℝ) :=
  (i.coreColumn P O 0).cost h+(i.coreColumn P O 1).cost h+(i.coreColumn P O 2).cost h+i.directJet P

end ForceAxis

namespace LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def column (p : (Space d)) (i : ForceAxis) (w : (Space d)) := S.forceColumn p (i.field S p) (S.rate (i.field S) p) w

theorem z_pair (p v w : (Space d)) : ⟪S.zMap p v,w⟫_ℝ =⟪S.zMap p w,v⟫_ℝ := by
  change ⟪K _ _ v,w⟫_ℝ =⟪K _ _ w,v⟫_ℝ
  rw [K_selfAdjoint,real_inner_comm v]

theorem core_columns {p : (Space d)} (hm : S.IsMixed p) (i : ForceAxis) :
    let c := i.coreColumn (S.core p) (S.omega p)
    S.column p i (S.axis p)=c 0 ∧ S.column p i (S.x p)=c 1 ∧ S.column p i (S.y p)=c 2 := by
  let x := S.x p
  let y := S.y p
  let e := S.axis p
  let P := S.core p
  have dx := (S.smooth_frame hm).2.2.1.differentiableAt (by simp)
  have dy := (S.smooth_frame hm).2.2.2.differentiableAt (by simp)
  obtain ⟨xe,ye,xx,yy,xy,yx⟩ := S.internal_rotations hm
  obtain ⟨hn,_,hxy,hex,_,_,_,_⟩ := S.plane_data hm
  have hxe := inner_eq_zero_symm.mp hex
  have hxx : ⟪x,x⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hn]; norm_num
  have L := core_leading S hm
  have a : ⟪S.rMap p x,e⟫_ℝ =1 := L.jx
  have b : ⟪S.rMap p e,x⟫_ℝ =7/13 := L.ux
  have c : ⟪S.rMap p e,y⟫_ℝ =0 := L.uy
  have f : ⟪S.zMap p e,x⟫_ℝ =7/13 := L.ux
  have g : ⟪S.zMap p e,y⟫_ℝ =0 := L.uy
  have j : ⟪S.zMap p x,e⟫_ℝ =7/13 := (S.z_pair p x e).trans f
  have rr : ⟪S.zMap p y,x⟫_ℝ =P.z12 := (S.z_pair p y x).trans rfl
  dsimp only [x,y,e,P] at hxx a b c f g j rr
  cases i <;> simp only [column,forceColumn,ForceAxis.field,ForceAxis.pick,ForceAxis.coreColumn,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    S.rate_coordinate dx,S.rate_coordinate dy,xe,ye,xx,yy,xy,yx,hxe,hxx,hxy,a,b,c,f,g,j,rr]
  all_goals repeat' constructor

namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

theorem outside_column (hm : S.IsMixed p) (i : ForceAxis) (j : ι) :
    S.column p i (B.w j)=i.outsideColumn (S.ratio p) (S.channel p (B.w j)) := by
  have dx := (S.smooth_frame hm).2.2.1.differentiableAt (by simp)
  have dy := (S.smooth_frame hm).2.2.2.differentiableAt (by simp)
  have hx := (B.transverse j).2.2.1
  have ht : S.ratio p≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  have zx := S.z_pair p (B.w j) (S.x p)
  have zy := S.z_pair p (B.w j) (S.y p)
  cases i <;> simp only [column,forceColumn,ForceAxis.field,ForceAxis.pick,ForceAxis.outsideColumn,
    channel,MixedChannel.ofJet,hx,S.rate_coordinate dx,S.rate_coordinate dy,zx,zy,mul_div_cancel_left₀ _ ht]
  all_goals rfl

theorem force_cost (hm : S.IsMixed p) (i : ForceAxis) :
    let f := i.field S
    ⟪S.psi p,S.rate f p⟫_ℝ +⟪S.forceTerm p,f p⟫_ℝ =
      i.coreCost (S.core p) (S.omega p) (S.drift p)+
      ∑ j, (i.outsideColumn (S.ratio p) (S.channel p (B.w j))).cost (S.drift p) := by
  let f := i.field S
  have h := S.force_contraction B.basis p (f p) (S.rate f p)
  rw [Fintype.sum_sum_type,Fin.sum_univ_three] at h
  simp only [B.internal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  have direct : (7/13:ℝ)^2/2*(15*jetEntry (S.jet p) (S.x p) (S.axis p) (S.x p) (f p)-
      11*jetEntry (S.jet p) (S.axis p) (S.x p) (S.x p) (f p))=i.directJet (S.core p) := by cases i <;> rfl
  let cost := fun z ↦ (S.column p i z).cost (S.drift p)
  change _=cost (S.axis p)+cost (S.x p)+cost (S.y p)+(∑ j, cost (B.w j))+_ at h
  dsimp only [cost] at h
  obtain ⟨a,b,c⟩ := S.core_columns hm i
  rw [a,b,c,direct] at h
  simp only [B.outside_column hm] at h
  dsimp only [ForceAxis.coreCost]
  linear_combination h

end SpectralFrame
end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.ForceAxis
open Quartic LiftedSection

def weight (i : ForceAxis) (t : ℝ) := i.pick 1 t
def phi (i : ForceAxis) := i.pick phiX phiY
def factor (i : ForceAxis) : ℝ := i.pick 2 1
def source (i : ForceAxis) (a u : ℝ) := i.pick ((7/13)*a^4/u^2) 0

def lowCost (i : ForceAxis) (P : CoreEntries) (O h : ℝ) :=
  (i.coreColumn P O 0).cost h+(i.coreColumn P O 1).cost h+(i.coreColumn P O 2).cost h

def jetH (i : ForceAxis) (P : CoreEntries) := i.pick P.j1xx (P.t*P.j1xy)
def jetS (i : ForceAxis) (P : CoreEntries) := i.pick P.s111 (P.t*P.s112)

theorem direct_eq (i : ForceAxis) (P : CoreEntries) :
    i.weight P.t*i.directJet P=(7/13:ℝ)^2/2*(15*i.jetH P-11*i.jetS P) := by
  cases i <;> dsimp only [weight,directJet,jetH,jetS,pick] <;> ring

theorem outside_cost (i : ForceAxis) {t : ℝ} (ht : t≠0) (h : ℝ) (v : MixedChannel) :
    i.weight t*(i.outsideColumn t v).cost h=(i.outsideColumn 1 v).cost 0 := by
  cases i <;> dsimp only [weight,outsideColumn,pick,ForceColumn.cost] <;> field_simp <;> ring

theorem balance {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p) (i : ForceAxis) :
    let t := S.ratio p
    let n := (S.core p).n
    let f := i.field S
    i.phi*(i.factor*ratioSource t n+t^2*S.rate (S.shape S.x S.y S.y) p)+
      2*S.drift p*(i.phi*t^2*n)-i.weight t*(⟪S.psi p,S.rate f p⟫_ℝ +⟪S.forceTerm p,f p⟫_ℝ)=
      i.source (S.a p) (S.u p) := by
  obtain ⟨q₁,q₂⟩ := S.projected_equations hm
  have hr := (S.ratio_rates hm).2
  rw [← S.shape_n p] at hr
  change S.rate S.ratio p=S.ratio p*(S.core p).n*(4164755/4490408+1261750/734009*(S.ratio p)^2) at hr
  rw [hr] at q₁ q₂
  cases i <;> dsimp only [phi,factor,weight,field,source,pick,ratioSource]
  · linear_combination q₁
  · linear_combination S.ratio p*q₂

theorem cost_identity {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : ForceAxis) :
    let P := S.core p
    let f := i.field S
    i.weight P.t*(⟪S.psi p,S.rate f p⟫_ℝ +⟪S.forceTerm p,f p⟫_ℝ)=
      i.weight P.t*i.lowCost P (S.omega p) (S.drift p)+
      (∑ j, (i.outsideColumn 1 (S.channel p (B.w j))).cost 0)+
      (7/13:ℝ)^2/2*(15*i.jetH P-11*i.jetS P) := by
  let t := S.ratio p
  have ht : t≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  have h := B.force_cost hm i
  dsimp only
  rw [h,show i.coreCost (S.core p) (S.omega p) (S.drift p)=i.lowCost (S.core p) (S.omega p) (S.drift p)+
    i.directJet (S.core p) from rfl,mul_add,mul_add,i.direct_eq]
  have he (j : ι) := i.outside_cost ht (S.drift p) (S.channel p (B.w j))
  have es : i.weight t*(∑ j, (i.outsideColumn t (S.channel p (B.w j))).cost (S.drift p))=
      ∑ j, (i.outsideColumn 1 (S.channel p (B.w j))).cost 0 := by simp only [Finset.mul_sum,he]
  change _+i.weight t*(∑ j, (i.outsideColumn t (S.channel p (B.w j))).cost (S.drift p))=_
  rw [es]
  ring

def hInternal (i : ForceAxis) (P : CoreEntries) :=
  i.pick (-1/2-P.d1*P.r11/2-(5/3)*P.m*P.r21) (Reduction.j1xy.internal P.t P.n)

def hExternal (i : ForceAxis) (s : ℝ) (v : MixedChannel) :=
  i.pick (-(v.q*v.rw1/(1-2*s))) (Reduction.j1xy.external s v)

def sKind (i : ForceAxis) := i.pick Reduction.s111 Reduction.s112

theorem h_identity {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : ForceAxis) :
    i.hInternal (S.core p)+(∑ j, i.hExternal (B.value j) (S.channel p (B.w j)))=i.jetH (S.core p) := by
  have ht : (S.core p).t≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  cases i with
  | negative =>
    have h := (B.diagonal_equations hm).1
    dsimp only [hInternal,hExternal,jetH,pick,Finset.sum_neg_distrib]
    rw [Finset.sum_neg_distrib]
    exact (by simpa only [SpectralFrame.entries,MixedChannel.unscaled,sub_eq_add_neg] using h.symm)
  | positive =>
    simpa only [hInternal,hExternal,jetH,pick,Reduction.target,pow_one] using
      Reduction.j1xy.identity (S.normalized_entries hm) ht (geometric_quartic_moments hm B)

theorem s_identity {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : ForceAxis) :
    i.sKind.internal (S.ratio p) (S.core p).n+(∑ j, i.sKind.external (B.value j) (S.channel p (B.w j)))=
      i.jetS (S.core p) := by
  have ht : (S.core p).t≠0 := (div_pos (norm_pos_iff.mpr hm.2.2) (norm_pos_iff.mpr hm.2.1)).ne'
  have h := i.sKind.identity (S.normalized_entries hm) ht (geometric_quartic_moments hm B)
  cases i <;> simpa only [sKind,pick,Reduction.target,jetS,pow_one,show (S.core p).t=S.ratio p from rfl] using h

def internal (i : ForceAxis) (t n : ℝ) : ℝ :=
  let r := t^2
  i.pick (53555352865*r/75917082852+8673/4394+
      r*n^2*(50131355036899062500*r/1186384351771088187+375582348561851375/13111487545203216))
    (212135699951*r/1089633424464+
      r*n^2*(-365993401132435365625*r/110682681288761521446-42320730175835825/188188409472328512))

def external (i : ForceAxis) (s : ℝ) (v : MixedChannel) : ℝ :=
  i.phi*CubicSlot.n.external s v-(i.outsideColumn 1 v).cost 0-
    (15*((7/13:ℝ)^2/2))*i.hExternal s v+(11*((7/13:ℝ)^2/2))*i.sKind.external s v

theorem internal_identity (i : ForceAxis) {P : CoreEntries} (hn : P.Normalized) :
    let t := P.t
    let n := P.n
    let h := -(1261750/734009)*t^2*n
    let O := (10/7)*(P.z12+(7/26)*P.m)
    i.internal t n=i.phi*(i.factor*ratioSource t n+CubicSlot.n.internal t n)+
      2*h*(i.phi*t^2*n)-i.weight t*i.lowCost P O h-
      (15*((7/13:ℝ)^2/2))*i.hInternal P+(11*((7/13:ℝ)^2/2))*i.sKind.internal t n := by
  cases i <;> dsimp only [internal,phi,factor,weight,lowCost,coreColumn,ForceColumn.cost,
    hInternal,sKind,pick,CubicSlot.internal,CubicSlot.framePart,CubicSlot.reconstruction,Reduction.internal,
    ratioSource,phiX,phiY]
  all_goals simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Matrix.cons_val_succ,
    hn.r11,hn.r12,hn.r21,hn.r22,hn.z11,hn.z12,hn.z22,hn.d1,hn.m,ResonantPlane.k]
  all_goals ring

theorem geometric_force {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : ForceAxis) :
    i.internal (S.ratio p) (S.core p).n+(∑ j, i.external (B.value j) (S.channel p (B.w j)))=
      i.source (S.a p) (S.u p) := by
  let P := S.core p
  let t := P.t
  let v := fun j ↦ S.channel p (B.w j)
  have hc := i.cost_identity hm B
  have h := i.balance hm
  have hn := CubicSlot.weighted_identity hm B .n
  have hH := i.h_identity hm B
  have hS := i.s_identity hm B
  change _+_-i.weight t*_=i.source _ _ at h
  dsimp only [CubicSlot.shape,CubicSlot.weight] at hn
  change (S.ratio p)^2*S.rate (S.shape S.x S.y S.y) p=_ at hn
  rw [hc,hn,← hH,← hS] at h
  change i.internal P.t P.n+(∑ j, i.external (B.value j) (v j))=_
  rw [i.internal_identity (S.normalized_entries hm)]
  simp only [external,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [S.drift_eq hm] at h
  dsimp only [t,P,v,LiftedSection.omega] at *
  simp only [show (S.core p).t=S.ratio p from rfl] at *
  linear_combination h

end EuclideanMidpointRigidity.ForceAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral.ForceRows
open IntervalPolynomial Quartic MixedChannel LiftedSection

set_option maxHeartbeats 1000000 in
def scale : ForceAxis → ℝ
  | .positive => 212135699951/1089633424464
  | .negative => 8673/4394

set_option maxHeartbeats 1000000 in
def table : ForceAxis → Row
  | .positive => physicalRows.getD 7 Row.zero
  | .negative => physicalRows.getD 8 Row.zero

set_option maxHeartbeats 1000000 in
theorem scale_pos (i : ForceAxis) : 0< scale i := by cases i <;> norm_num [scale]

set_option maxHeartbeats 1000000 in
theorem internal_eq (i : ForceAxis) (t n : ℝ) :
    i.internal t n/scale i=eval (table i).internal (t^2)*(t^2*n^2)-eval (table i).rhs (t^2) := by
  cases i <;> norm_num [scale,table,physicalRows,ForceAxis.internal,ForceAxis.pick,eval,List.getD] <;> ring

set_option maxHeartbeats 1000000 in
private theorem regular_formula (i : ForceAxis) {s : ℝ} (hd : regularDenominator s≠0) (l h : ℝ) :
    i.external s (inRegular s l h)/scale i=(table i).atChannel s (l/regularDenominator s) (h/regularDenominator s) := by
  have hgap : 1-2*s≠0 := by
    intro hz
    apply hd
    have he : 2*s-1=0 := by linarith only [hz]
    simp [regularDenominator,he]
  cases i <;>
    norm_num [scale,table,physicalRows,Row.atChannel,eval,List.getD,ForceAxis.external,ForceAxis.phi,
      ForceAxis.outsideColumn,ForceColumn.cost,ForceAxis.hExternal,ForceAxis.sKind,ForceAxis.pick,phiX,phiY,
      CubicSlot.external,CubicSlot.reconstruction,CubicSlot.angular,Reduction.external,inRegular] <;>
    field_simp [hd,hgap] <;>
    simp only [regularDenominator,regular_q,regular_r1w,regular_rw1,regular_z1w,regular_r2w,regular_rw2,
      regular_z2w,regular_rot1,regular_rot2] <;> ring

set_option maxHeartbeats 1000000 in
theorem external_eq (i : ForceAxis) {v : MixedChannel} {s : ℝ} (hv : v.Equations s) (hd : regularDenominator s≠0) :
    i.external s v/scale i=(table i).atChannel s (v.l/regularDenominator s) (v.h/regularDenominator s) := by
  simpa only [inRegular_eq hv hd] using regular_formula i hd v.l v.h

set_option maxHeartbeats 1000000 in
theorem geometric_row {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (i : ForceAxis) :
    let t := S.ratio p
    let n := (S.core p).n
    let v := fun j ↦ S.channel p (B.w j)
    (∑ j, i.external (B.value j) (v j)/scale i)+eval (table i).internal (t^2)*(t^2*n^2)=
      eval (table i).rhs (t^2)+i.source (S.a p) (S.u p)/scale i := by
  have h := i.geometric_force hm B
  have q := congrArg (fun z : ℝ ↦ z/scale i) h
  simp only [add_div,Finset.sum_div,internal_eq] at q
  dsimp only
  linarith only [q]

end EuclideanMidpointRigidity.Spectral.ForceRows

end
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

structure NormTest where
  x : ℚ
  z : ℚ
  weight : ℚ

def NormTest.row (t : NormTest) : Row :=
  let x := t.x
  let z := t.z
  let k : ℚ := 219375/86354
  let U := plus (firstNumerator.map (x^2*·)) (denominator.map ((2*x*z)*·))
  let V := plus (secondNumerator.map (x^2*·)) (denominator.map (z^2*·))
  let P := (650/153)*k*x^2-2*k*x*z+z^2
  let J := -k*x^2+2*x*z-(159/1300)*z^2
  Row.scale (1/(x^2+z^2)^2)
    ⟨times U U, (times U V).map (2*·), times V V, [J^2,P^2],
      [3*x^4/4,11*x^2*z^2/5,24*z^4/25]⟩

structure MixedCertificate where
  weights : List ℚ
  tests : List NormTest
  ratio : RatioWitness
  aSign : SignWitness
  cSign : SignWitness
  detSign : SignWitness

def MixedCertificate.combined (w : MixedCertificate) : Row :=
  let physical := (w.weights.zip physicalRows).map (fun (y,u) ↦ u.scale y)
  let bounds := w.tests.map (fun t ↦ t.row.scale t.weight)
  (physical ++ bounds).foldr Row.add Row.zero

def MixedCertificate.validWeights (w : MixedCertificate) : Bool :=
  decide (w.weights.length = 9 ∧ w.weights.getLastD 0 ≤ 0) &&
    w.tests.all fun t ↦ decide (0 < t.weight ∧ 0 < t.x^2+t.z^2)

def MixedCertificate.verify (w : MixedCertificate) : Bool :=
  let u := w.combined
  w.validWeights && w.ratio.verify u && w.aSign.verify u.a &&
    w.cSign.verify u.c && w.detSign.verify u.determinant

end EuclideanMidpointRigidity.Spectral
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral.NormTest
open IntervalPolynomial MixedChannel LiftedSection

def divisor (T : NormTest) : ℝ := ((T.x:ℝ)^2+(T.z:ℝ)^2)^2

def raw (T : NormTest) (v : MixedChannel) : ℝ :=
  ((T.x:ℝ)^2*v.q+2*(T.x:ℝ)*T.z*v.l+(T.z:ℝ)^2*v.h)^2/T.divisor

theorem regular_evaluation (T : NormTest) (s L H : ℝ) :
    T.row.atChannel s L H=
      ((T.x:ℝ)^2*(eval firstNumerator s*L+eval secondNumerator s*H)+
        (2*(T.x:ℝ)*T.z*L+(T.z:ℝ)^2*H)*eval denominator s)^2/T.divisor := by
  simp only [row,Row.atChannel,Row.scale,eval_scale,eval_times,eval_plus,divisor]
  push_cast
  ring

theorem raw_eq (T : NormTest) {v : MixedChannel} {s : ℝ} (hv : v.Equations s) (hd : regularDenominator s≠0) :
    T.raw v=T.row.atChannel s (v.l/regularDenominator s) (v.h/regularDenominator s) := by
  have h := cubic_transport hv
  rw [denominator_eq] at h
  rw [T.regular_evaluation,denominator_eq]
  unfold raw
  congr 2
  linear_combination (norm := (field_simp [hd]; ring)) ((T.x:ℝ)^2/(regularDenominator s))*h

theorem scalar_evaluations (T : NormTest) (r : ℝ) :
    let a : ℝ := T.x
    let b : ℝ := T.z
    let k := ResonantPlane.k
    let P := (650/153)*k*a^2-2*k*a*b+b^2
    let J := -k*a^2+2*a*b-(159/1300)*b^2
    eval T.row.internal r=(r*P^2+J^2)/T.divisor ∧
    eval T.row.rhs r=((3/4)*a^4+(11/5)*r*a^2*b^2+(24/25)*r^2*b^4)/T.divisor := by
  simp only [row,Row.scale,eval_scale,eval,divisor,ResonantPlane.k]
  push_cast
  constructor <;> ring

theorem geometric_bound {d : ℕ} {S : LiftedSection d} {p : Space d} (hm : S.IsMixed p)
    (hmax : ∀ z : Space d, ‖z‖=1 → inner ℝ (K (S.field p) z z) z≤ S.a p)
    {ι : Type*} [Fintype ι] (B : SpectralFrame S p ι) (T : NormTest) (hT : 0< T.x^2+T.z^2) :
    let r := (S.ratio p)^2
    let n := inner ℝ (S.x p) (K (S.cubic p) (S.y p) (S.y p))
    (∑ j, T.raw (S.channel p (B.w j)))+eval T.row.internal r*(r*n^2)≤ eval T.row.rhs r := by
  have hd₀ : 0<(T.x:ℝ)^2+(T.z:ℝ)^2 := by exact_mod_cast hT
  have hd : 0< T.divisor := sq_pos_of_pos hd₀
  have h := B.norm_inequality hm hmax (T.x:ℝ) (T.z:ℝ)
  dsimp only at h ⊢
  have hi := (div_le_div_iff_of_pos_right hd).mpr h
  rw [(T.scalar_evaluations _).1,(T.scalar_evaluations _).2]
  unfold raw
  simp only [add_div,Finset.sum_div] at hi
  linear_combination hi

end EuclideanMidpointRigidity.Spectral.NormTest

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
open Spectral Quartic

namespace MixedChannel

def zero : MixedChannel := ⟨0,0,0,0,0,0,0,0,0,0,0⟩

structure ContinuousCoordinates (f : ℝ → MixedChannel) (s : ℝ) : Prop where
  q : ContinuousAt (fun t ↦ (f t).q) s
  l : ContinuousAt (fun t ↦ (f t).l) s
  h : ContinuousAt (fun t ↦ (f t).h) s
  r1w : ContinuousAt (fun t ↦ (f t).r1w) s
  rw1 : ContinuousAt (fun t ↦ (f t).rw1) s
  z1w : ContinuousAt (fun t ↦ (f t).z1w) s
  r2w : ContinuousAt (fun t ↦ (f t).r2w) s
  rw2 : ContinuousAt (fun t ↦ (f t).rw2) s
  z2w : ContinuousAt (fun t ↦ (f t).z2w) s
  rot1 : ContinuousAt (fun t ↦ (f t).rot1) s
  rot2 : ContinuousAt (fun t ↦ (f t).rot2) s

theorem angular_continuous {s : ℝ} (hd : angularDenominator s≠0) (o p : ℝ) :
    ContinuousCoordinates (fun t ↦ inAngular t o p) s := by
  have hc : ContinuousAt angularDenominator s := by unfold angularDenominator; fun_prop
  constructor <;> dsimp only [inAngular,angular_q,angular_l,angular_h,angular_r1w,angular_rw1,angular_z1w,
    angular_r2w,angular_rw2,angular_z2w] <;> fun_prop (disch := assumption)

end MixedChannel
open MixedChannel

structure RawRegularity (F : ℝ → MixedChannel → ℝ) : Prop where
  null : ∀ s, F s MixedChannel.zero=0
  strict : ∀ {f : ℝ → MixedChannel} {s : ℝ}, ContinuousCoordinates f s → s<1/2 →
    ContinuousAt (fun t ↦ F t (f t)) s

theorem Quartic.Reduction.regularity (r : Reduction) : RawRegularity r.external := by
  constructor
  · intro s; cases r <;> simp [Reduction.external,MixedChannel.zero]
  · intro f s hf hs
    have hgap : 1-2*s≠0 := by linarith
    obtain ⟨q,l,h,a,b,c,d,e,g,o,p⟩ := hf
    cases r <;> dsimp only [Reduction.external] <;> fun_prop (disch := assumption)

theorem Quartic.CubicSlot.regularity (i : CubicSlot) : RawRegularity i.external := by
  constructor
  · intro s; simp only [CubicSlot.external,i.reconstruction.regularity.null]
    cases i <;> simp [CubicSlot.angular,MixedChannel.zero]
  · intro f s hf hs
    have h := i.reconstruction.regularity.strict hf hs
    obtain ⟨q,l,hc,a,b,c,d,e,g,o,p⟩ := hf
    unfold CubicSlot.external
    apply h.add
    cases i <;> dsimp only [CubicSlot.angular] <;> fun_prop

theorem Spectral.DerivativeRows.regularity (i : Fin 3) : RawRegularity (external i) := by
  constructor
  · intro s
    have hz (r : CubicSlot) := r.regularity.null s
    fin_cases i <;> simp [external,combine,hz]
  · intro f s hf hs
    have a := CubicSlot.d1.regularity.strict hf hs
    have b := CubicSlot.m.regularity.strict hf hs
    have c := CubicSlot.n.regularity.strict hf hs
    have d := CubicSlot.d2.regularity.strict hf hs
    fin_cases i <;> simp [external,combine] <;> fun_prop

theorem ForceAxis.regularity (i : ForceAxis) : RawRegularity i.external := by
  constructor
  · intro s
    have hn := CubicSlot.n.regularity.null s
    have hz (r : Reduction) := r.regularity.null s
    cases i <;> simp only [ForceAxis.external,hn,ForceAxis.hExternal,ForceAxis.sKind,ForceAxis.pick,hz] <;>
      simp [ForceAxis.outsideColumn,ForceAxis.pick,ForceColumn.cost,MixedChannel.zero]
  · intro f s hf hs
    have hN := CubicSlot.n.regularity.strict hf hs
    have hH := Reduction.j1xy.regularity.strict hf hs
    have h₁ := Reduction.s111.regularity.strict hf hs
    have h₂ := Reduction.s112.regularity.strict hf hs
    have gap : 1-2*s≠0 := by linarith
    obtain ⟨q,l,h,a,b,c,d,e,g,o,p⟩ := hf
    cases i <;> dsimp only [ForceAxis.external,ForceAxis.hExternal,ForceAxis.sKind,ForceAxis.pick,
      ForceAxis.outsideColumn,ForceColumn.cost] <;> fun_prop (disch := assumption)

theorem Spectral.NormTest.regularity (T : NormTest) : RawRegularity (fun _ v ↦ T.raw v) := by
  constructor
  · intro s; simp [raw,MixedChannel.zero]
  · intro f s hf _
    obtain ⟨q,l,h,_,_,_,_,_,_,_,_⟩ := hf
    dsimp only [raw]
    fun_prop

theorem LiftedSection.SpectralFrame.channel_at_half {d : ℕ} {S : LiftedSection d} {p : Space d}
    {ι : Type*} [Fintype ι] (B : S.SpectralFrame p ι) (hm : S.IsMixed p) (j : ι) (hs : B.value j=1/2) :
    S.channel p (B.w j)=MixedChannel.zero := by
  have h := B.physical_eigenvalue hm.1 j
  rw [hs] at h
  obtain ⟨_,he,hx,hy⟩ := B.transverse j
  have hc := S.null_channel hm h he hx hy
  cases hh : S.channel p (B.w j) with
  | mk q l h a b c d e g o p =>
    rw [hh] at hc
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hc
    rfl

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial MixedChannel Quartic

structure ChannelData (ι : Type*) where
  eigenvalue : ι → ℝ
  channel : ι → MixedChannel
  ratioSq : ℝ
  internalWeight : ℝ
  extraSource : ℝ

structure PhysicalRow where
  table : Row
  raw : ℝ → MixedChannel → ℝ
  coefficient : ℚ
  compatible : ∀ {v : MixedChannel} {s : ℝ}, v.Equations s → regularDenominator s≠0 →
    raw s v=table.atChannel s (v.l/regularDenominator s) (v.h/regularDenominator s)
  regularity : RawRegularity raw

namespace PhysicalRow

def residual {ι : Type*} [Fintype ι] (a : PhysicalRow) (d : ChannelData ι) : ℝ :=
  (∑ j, a.raw (d.eigenvalue j) (d.channel j))+eval a.table.internal d.ratioSq*d.internalWeight-
    eval a.table.rhs d.ratioSq-(a.coefficient:ℝ)*d.extraSource

def zero : PhysicalRow :=
  ⟨Row.zero,fun _ _ ↦ 0,0,by intros; simp [Row.zero,Row.atChannel,eval],
    ⟨fun _ ↦ rfl,by intros; fun_prop⟩⟩

def add (a b : PhysicalRow) : PhysicalRow :=
  ⟨a.table.add b.table,fun s v ↦ a.raw s v+b.raw s v,a.coefficient+b.coefficient,by
    intro v s h hd
    rw [a.compatible h hd,b.compatible h hd]
    simp only [Row.add,Row.atChannel,eval_plus]
    ring, ⟨by intro s; simp [a.regularity.null,b.regularity.null],
      fun hf hs ↦ (a.regularity.strict hf hs).add (b.regularity.strict hf hs)⟩⟩

def scale (k : ℚ) (a : PhysicalRow) : PhysicalRow :=
  ⟨a.table.scale k,fun s v ↦ (k:ℝ)*a.raw s v,k*a.coefficient,by
    intro v s h hd
    rw [a.compatible h hd]
    simp only [Row.scale,Row.atChannel,eval_scale]
    ring, ⟨by intro s; simp [a.regularity.null],
      fun hf hs ↦ continuousAt_const.mul (a.regularity.strict hf hs)⟩⟩

@[simp] theorem residual_zero {ι : Type*} [Fintype ι] (d : ChannelData ι) : zero.residual d=0 := by
  simp [residual,zero,Row.zero,eval]

@[simp] theorem residual_add {ι : Type*} [Fintype ι] (a b : PhysicalRow) (d : ChannelData ι) :
    (a.add b).residual d=a.residual d+b.residual d := by
  simp only [residual,add,Row.add,eval_plus,Finset.sum_add_distrib,Rat.cast_add]
  ring

@[simp] theorem residual_scale {ι : Type*} [Fintype ι] (k : ℚ) (a : PhysicalRow) (d : ChannelData ι) :
    (a.scale k).residual d=(k:ℝ)*a.residual d := by
  simp only [residual,scale,Row.scale,eval_scale,← Finset.mul_sum,Rat.cast_mul]
  ring

def sum (xs : List PhysicalRow) := xs.foldr add zero

theorem sum_table (xs : List PhysicalRow) : (sum xs).table=(xs.map table).foldr Row.add Row.zero := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a.table.add ·) ih

theorem sum_coefficient (xs : List PhysicalRow) : (sum xs).coefficient=(xs.map coefficient).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [sum,List.foldr_cons,add,List.map_cons,List.sum_cons] using congrArg (a.coefficient+·) ih

theorem sum_residual_nonpos {ι : Type*} [Fintype ι] (d : ChannelData ι) (xs : List PhysicalRow)
    (h : ∀ a ∈ xs, a.residual d≤0) : (sum xs).residual d≤0 := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    change (a.add (sum xs)).residual d≤0
    rw [residual_add]
    exact add_nonpos (h a (.head _)) (ih fun b hb ↦ h b (.tail _ hb))

def quartic (i : Fin 4) : PhysicalRow :=
  ⟨QuarticRows.table i,fun s v ↦ (QuarticRows.kind i).external s v/QuarticRows.scale i,0,QuarticRows.external_eq i,
    ⟨fun s ↦ by rw [(QuarticRows.kind i).regularity.null,zero_div],
      fun hf hs ↦ ((QuarticRows.kind i).regularity.strict hf hs).div_const _⟩⟩

def differentiated (i : Fin 3) : PhysicalRow :=
  ⟨DerivativeRows.table i,fun s v ↦ DerivativeRows.external i s v/DerivativeRows.scale i,0,DerivativeRows.external_eq i,
    ⟨fun s ↦ by rw [(DerivativeRows.regularity i).null,zero_div],
      fun hf hs ↦ ((DerivativeRows.regularity i).strict hf hs).div_const _⟩⟩

def force (i : ForceAxis) : PhysicalRow :=
  ⟨ForceRows.table i,fun s v ↦ i.external s v/ForceRows.scale i,i.pick 1 0,ForceRows.external_eq i,
    ⟨fun s ↦ by rw [i.regularity.null,zero_div],fun hf hs ↦ (i.regularity.strict hf hs).div_const _⟩⟩

def test (t : NormTest) : PhysicalRow :=
  ⟨t.row,fun _ v ↦ t.raw v,0,t.raw_eq,t.regularity⟩

def physical : List PhysicalRow := [quartic 0,quartic 1,quartic 2,quartic 3,
    differentiated 0,differentiated 1,differentiated 2,force .positive,force .negative]

theorem physical_table : physical.map table=physicalRows := by rfl

end PhysicalRow
end EuclideanMidpointRigidity.Spectral

end
end

section

namespace EuclideanMidpointRigidity.Spectral.CertificateRows
open IntervalPolynomial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem row_eq (u v : Row) (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c)
    (hi : u.internal = v.internal) (hr : u.rhs = v.rhs) : u = v := by
  cases u
  cases v
  simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def uCoeffs : List ℚ := [mkRat (-9228887) 828, mkRat 215169959 1656, mkRat (-806167819) 1656, mkRat 27421199 36, mkRat (-67016990) 207, mkRat (-128432225) 207, mkRat 72879250 69, mkRat (-37175000) 69]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def vCoeffs : List ℚ := [mkRat 388805759 9522, mkRat (-1076353672) 4761, mkRat 758674477 4761, mkRat 349773107 414, mkRat (-6808341590) 4761, mkRat 1371642425 4761, mkRat 936603250 1587, mkRat (-424075000) 1587]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def normRow : Row :=
  ⟨[mkRat 45056175931888801 375119424, mkRat (-1050477216587579857) 375119424, mkRat 496726023967452837 18524416, mkRat (-104078249989958110393) 750238848, mkRat 641422225146631996997 1500477696, mkRat (-32717939285527584443) 41679936, mkRat 257725251139766645501 375119424, mkRat 36028676840149221385 93779856, mkRat (-15177523903192549625) 7814988, mkRat 57469134437371401125 23444964, mkRat (-25380767957116386875) 23444964, mkRat (-1816767878288740625) 1953747, mkRat 3370138807290359375 1953747, mkRat (-716606178409375000) 651249, mkRat 182766937656250000 651249],
   [mkRat (-82529621539485359) 93779856, mkRat 315338956881531239 20839968, mkRat (-18506893092645988999) 187559712, mkRat 3071614813484269609 10419984, mkRat (-49788864287065985749) 187559712, mkRat (-17371060563789993701) 20839968, mkRat 136215991559244509983 46889928, mkRat (-35925311500089720715) 10419984, mkRat 5726507906795567075 23444964, mkRat 10981497111217018625 2604996, mkRat (-57551055832745905625) 11722482, mkRat 1001245815268975000 651249, mkRat 2394885532737156250 1953747, mkRat (-251943892756250000) 217083, mkRat 181297363437500000 651249],
   [mkRat 151169918231566081 93779856, mkRat (-104623126598599262) 5861241, mkRat 484504744363932209 7814988, mkRat (-138550874753284277) 46889928, mkRat (-10730565523364868073) 23444964, mkRat 591473327302384262 651249, mkRat 15954890758424031281 93779856, mkRat (-14808426623840767135) 5861241, mkRat 21463422914568904175 7814988, mkRat 998337887631241625 11722482, mkRat (-46613658313985849375) 23444964, mkRat 2085966106436065625 1953747, mkRat 367079605241984375 1953747, mkRat (-198595011621875000) 651249, mkRat 44959901406250000 651249],
   [mkRat 6928869937211370142569 911918829544838440000, mkRat 19843504200368538561 155943515821572964],
   [mkRat 839523 1157776, mkRat 52371 1447220, mkRat 486 1809025]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem u_checked :
    plus (firstNumerator.map ((1:ℚ)^2*·)) (denominator.map ((2*1*(-3/23:ℚ))*·)) = uCoeffs := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem v_checked :
    plus (secondNumerator.map ((1:ℚ)^2*·)) (denominator.map ((-3/23:ℚ)^2*·)) = vCoeffs := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem norm_checked (q : ℚ) : (⟨1,-3/23,q⟩ : NormTest).row = normRow := by
  simp only [NormTest.row, u_checked, v_checked]
  apply row_eq
  all_goals
    simp only [Row.scale, normRow, uCoeffs, vCoeffs, Rat.mkRat_eq_div, times, plus,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def weightedRows (weights : List ℚ) (bounds : List Row) : Row :=
  (((weights.zip physicalRows).map (fun (w,u) ↦ Row.scale w u)) ++ bounds).foldr Row.add Row.zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem no_test (w : MixedCertificate) (h : w.tests = []) :
    w.combined = weightedRows w.weights [] := by
  simp only [MixedCertificate.combined, weightedRows, h, List.map_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_test (w : MixedCertificate) (q : ℚ) (h : w.tests = [⟨1,-3/23,q⟩]) :
    w.combined = weightedRows w.weights [normRow.scale q] := by
  simp only [MixedCertificate.combined, weightedRows, h, List.map_cons, List.map_nil, norm_checked]

end EuclideanMidpointRigidity.Spectral.CertificateRows
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def spectralQuotient (divisor : List ℚ) : Nat → List ℚ → List ℚ
  | 0, _ => []
  | n+1, p =>
    let c := p.headD 0 / divisor.headD 0
    let rest := IntervalPolynomial.plus p (divisor.map (fun t => -(c*t)))
    c :: spectralQuotient divisor n rest.tail

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def spectralCore (p : List ℚ) (scale : ℚ) (left right : Bool)
    (square : List ℚ) : List ℚ :=
  let l := if left then [1,1] else [1]
  let r := if right then [1,-2] else [1]
  let q := IntervalPolynomial.trim p
  let divisor := IntervalPolynomial.trim
    ((IntervalPolynomial.times (IntervalPolynomial.times l r)
      (IntervalPolynomial.times square square)).map (scale*·))
  let normalized := spectralQuotient divisor (q.length + 1 - divisor.length) q
  IntervalPolynomial.trim (IntervalPolynomial.affine (-1) (3/2) normalized)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def spectralSign (p : List ℚ) (scale : ℚ) (left right : Bool)
    (square : List ℚ) (depth : Nat) : SignWitness :=
  ⟨scale, left, right, square, spectralCore p scale left right square, depth⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights1 : List ℚ := [7735309/625000, -70064773/5000000, 1305337/5000000, 225501/2500000, 307057/10000000, -12675413/2500000, 116087359/10000000, -824951/2500000, -28405921/5000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row1 : Row := CertificateRows.weightedRows weights1 []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case1 : MixedCertificate :=
  ⟨weights1,
   [],
   ⟨0, 1/4, 15388006029742864269784577764486772655206050804649/769008495102855263037231141962564183260800000000, 528854352473692542913819623849770194620322366481951/14473311704665427917094743417456404451053244800000, -325029/200000, -5668763495174751837537367/4501503427709340000000000, 24042187/10000000⟩,
   spectralSign row1.a (1/145075474023871782679195595129237053440000000) false false [-1, 2] 7,
   spectralSign row1.c (1/12275617032789150842085781126320058368000000) false false [-1, 1] 5,
   spectralSign row1.determinant (1/203019297891691857575095798892463474504515014867677755016744783115773542400000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 10⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case1_combined : case1.combined = row1 := calc
  case1.combined = CertificateRows.weightedRows case1.weights [] :=
    CertificateRows.no_test case1 rfl
  _ = row1 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case1_verified : case1.verify = true := by
  have hrow := case1_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights2 : List ℚ := [44147277/1250000, -77248723/2500000, 19807637/10000000, 632169/2500000, -3892841/10000000, -154863521/10000000, 255310987/10000000, -14301729/10000000, -161767461/10000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row2 : Row := CertificateRows.weightedRows weights2 []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case2 : MixedCertificate :=
  ⟨weights2,
   [],
   ⟨1/4, 23/50, 13561379765187306453873761261169350386754060295889/256336165034285087679077047320854727753600000000, 421450188728907815122368974096226767264464461360247/4824437234888475972364914472485468150351081600000, -18273617/5000000, -6464925751601614154331977/1500501142569780000000000, 10736781/2000000⟩,
   spectralSign row2.a (1/48358491341290594226398531709745684480000000) false false [-1, 2] 7,
   spectralSign row2.c (1/4091872344263050280695260375440019456000000) false false [-1, 1] 6,
   spectralSign row2.determinant (1/22557699765743539730566199876940386056057223874186417224082753679530393600000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 10⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case2_combined : case2.combined = row2 := calc
  case2.combined = CertificateRows.weightedRows case2.weights [] :=
    CertificateRows.no_test case2 rfl
  _ = row2 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case2_verified : case2.verify = true := by
  have hrow := case2_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights3 : List ℚ := [889556607/5000000, -1212150141/10000000, 117571283/10000000, 366729/250000, -3188779/1250000, -401800763/5000000, 986247511/10000000, -45250157/5000000, -830550787/10000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row3 : Row := CertificateRows.weightedRows weights3 []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case3 : MixedCertificate :=
  ⟨weights3,
   [],
   ⟨23/50, 14/25, 92800998037586528403051391238920597709767700489213/384504247551427631518615570981282091630400000000, 163762145081990647873707095706719841740489864443829/452290990770794622409210731795512639095413900000, -144960901/10000000, -96421754012703337382893943/4501503427709340000000000, 22590263/1000000⟩,
   spectralSign row3.a (1/145075474023871782679195595129237053440000000) false false [-1, 2] 6,
   spectralSign row3.c (1/12275617032789150842085781126320058368000000) false false [-1, 1] 5,
   spectralSign row3.determinant (1/203019297891691857575095798892463474504515014867677755016744783115773542400000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 11⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case3_combined : case3.combined = row3 := calc
  case3.combined = CertificateRows.weightedRows case3.weights [] :=
    CertificateRows.no_test case3 rfl
  _ = row3 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case3_verified : case3.verify = true := by
  have hrow := case3_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights4 : List ℚ := [438095643/2000000, -288926583/10000000, 95890859/5000000, 13866771/5000000, -53475521/10000000, -966464551/10000000, 30260339/2000000, -64737169/10000000, -522706819/5000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row4 : Row := CertificateRows.weightedRows weights4 [CertificateRows.normRow.scale (148603749/5000000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case4 : MixedCertificate :=
  ⟨weights4,
   [⟨1, -3/23, 148603749/5000000⟩],
   ⟨14/25, 31/50, 153475799215531597508393835984755608854745608543087627799/316171725648509714139983424224733561732583800000000000, 4545662532177020455950988671026891293539467398494430377437/1190117395751471624441923555034730548275754371560000000, 21366853320639/5788880000000, -1887580953980641832154861220907/65146657906495110348000000000, 62277826464557/4522562500000⟩,
   spectralSign row4.a (1/10497806375841386066449272459146722423971840000000) false false [-1, 2] 7,
   spectralSign row4.c (1/403761783686207156401895094582566247075840000000) false false [-1, 1] 7,
   spectralSign row4.determinant (1/121410573675543095090838901683120243624968685874710991989807183892896605798400000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 13⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case4_combined : case4.combined = row4 := calc
  case4.combined = CertificateRows.weightedRows case4.weights [CertificateRows.normRow.scale (148603749/5000000)] :=
    CertificateRows.one_test case4 (148603749/5000000) rfl
  _ = row4 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case4_verified : case4.verify = true := by
  have hrow := case4_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights5 : List ℚ := [4230332593/10000000, -12760619/250000, 198700081/5000000, 71598957/10000000, -32548697/5000000, -366967071/2000000, 377548363/10000000, -33738393/2000000, -506449279/2500000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row5 : Row := CertificateRows.weightedRows weights5 [CertificateRows.normRow.scale (295182529/2500000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case5 : MixedCertificate :=
  ⟨weights5,
   [⟨1, -3/23, 295182529/2500000⟩],
   ⟨31/50, 17/25, 8386124917812065007813006918020027601666411231870709826351/6955777964267213711079635332944138358116843600000000000, 394783705365099158613088065493521204228216445229613515553913/26182582706532375737722318210764072062066596174320000000, 140805040181499/2894440000000, -18173249084198311471469052757259/325733289532475551740000000000, 240950558919301/18090250000000⟩,
   spectralSign row5.a (1/10497806375841386066449272459146722423971840000000) false false [-1, 2] 7,
   spectralSign row5.c (1/4441379620548278720420846040408228717834240000000) false false [-1, 1] 10,
   spectralSign row5.determinant (1/102834755903185001541940549725602846350348476935880210215366684757283425111244800000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 14⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case5_combined : case5.combined = row5 := calc
  case5.combined = CertificateRows.weightedRows case5.weights [CertificateRows.normRow.scale (295182529/2500000)] :=
    CertificateRows.one_test case5 (295182529/2500000) rfl
  _ = row5 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case5_verified : case5.verify = true := by
  have hrow := case5_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights6 : List ℚ := [3710640481/10000000, -514278111/10000000, 348031953/10000000, 34132289/5000000, -39995653/10000000, -401485007/2500000, 85440197/2000000, -87448457/5000000, -891974093/5000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row6 : Row := CertificateRows.weightedRows weights6 [CertificateRows.normRow.scale (1162455109/10000000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case6 : MixedCertificate :=
  ⟨weights6,
   [⟨1, -3/23, 1162455109/10000000⟩],
   ⟨17/25, 18/25, 7568951398020576178152406708407093188714820845242343836499/6955777964267213711079635332944138358116843600000000000, 194783590585674933828778889054974506593407713989273744094881/13091291353266187868861159105382036031033298087160000000, 120909704758963/2315552000000, -3109987251187826264539164550561/65146657906495110348000000000, 39522412761281/4522562500000⟩,
   spectralSign row6.a (1/10497806375841386066449272459146722423971840000000) false false [-1, 2] 7,
   spectralSign row6.c (1/4441379620548278720420846040408228717834240000000) false false [-1, 1] 10,
   spectralSign row6.determinant (1/102834755903185001541940549725602846350348476935880210215366684757283425111244800000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 13⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case6_combined : case6.combined = row6 := calc
  case6.combined = CertificateRows.weightedRows case6.weights [CertificateRows.normRow.scale (1162455109/10000000)] :=
    CertificateRows.one_test case6 (1162455109/10000000) rfl
  _ = row6 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case6_verified : case6.verify = true := by
  have hrow := case6_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights7 : List ℚ := [255245667/2000000, -68268063/2000000, 29860379/2500000, 8276293/2500000, 17502027/10000000, -544663403/10000000, 361764059/10000000, -27741657/2500000, -124422741/2000000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row7 : Row := CertificateRows.weightedRows weights7 [CertificateRows.normRow.scale (661684677/10000000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case7 : MixedCertificate :=
  ⟨weights7,
   [⟨1, -3/23, 661684677/10000000⟩],
   ⟨18/25, 77/100, 117697722737470600160053426921325651834346552721792089411/257621406083970878188134641960894013263586800000000000, 1553650189598614353223178060820181783917979722627673029719/181823491017585942623071654241417167097684695655000000, 428779501297919/11577760000000, -512364456936916948795497230743/36192587725830616860000000000, -18312742368289/9045125000000⟩,
   spectralSign row7.a (1/499895541706732669830917736149843924951040000000) false false [-1, 2] 7,
   spectralSign row7.c (1/211494267645156129543849811448010891325440000000) false false [-1, 1] 13,
   spectralSign row7.determinant (1/1632297712748968278443500789295283275402356776760003336751852139004498811289600000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 13⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case7_combined : case7.combined = row7 := calc
  case7.combined = CertificateRows.weightedRows case7.weights [CertificateRows.normRow.scale (661684677/10000000)] :=
    CertificateRows.one_test case7 (661684677/10000000) rfl
  _ = row7 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case7_verified : case7.verify = true := by
  have hrow := case7_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights8 : List ℚ := [67934329/2000000, -17757263/1000000, 1980443/625000, 6525493/5000000, 4452377/2500000, -14022667/1000000, 204222227/10000000, -6141163/1250000, -42515319/2500000]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row8 : Row := CertificateRows.weightedRows weights8 [CertificateRows.normRow.scale (160048531/5000000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case8 : MixedCertificate :=
  ⟨weights8,
   [⟨1, -3/23, 160048531/5000000⟩],
   ⟨77/100, 81/100, 417291139093501256282299092214032983092151949186439527569/2318592654755737903693211777648046119372281200000000000, 36036141005734890549995291752049926239094749492831291039097/8727527568844125245907439403588024020688865391440000000, 117354552144001/5788880000000, -304983065437488252336198205337/108577763177491850580000000000, -48054220040793/18090250000000⟩,
   spectralSign row8.a (1/1499686625120198009492753208449531774853120000000) false false [-1, 2] 7,
   spectralSign row8.c (1/634482802935468388631549434344032673976320000000) false false [-1, 1] 11,
   spectralSign row8.determinant (1/4896893138246904835330502367885849826207070330280010010255556417013496433868800000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 12⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case8_combined : case8.combined = row8 := calc
  case8.combined = CertificateRows.weightedRows case8.weights [CertificateRows.normRow.scale (160048531/5000000)] :=
    CertificateRows.one_test case8 (160048531/5000000) rfl
  _ = row8 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case8_verified : case8.verify = true := by
  have hrow := case8_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def weights9 : List ℚ := [-50736707/10000000, -19213429/2000000, -341769/200000, 5225551/10000000, 8378231/5000000, 2444669/2000000, 64055001/5000000, -180609/78125, 0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def row9 : Row := CertificateRows.weightedRows weights9 [CertificateRows.normRow.scale (96230247/5000000)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def case9 : MixedCertificate :=
  ⟨weights9,
   [⟨1, -3/23, 96230247/5000000⟩],
   ⟨81/100, 1, 1079135717244553091775962211260488692600114624130952189/13099393529693434484142439421740373555775600000000000, 112482609204613218462673089879452892741606818226431521607/49308065360701272575748245218011435145134832720000000, 103082428753637/5788880000000, 909005422627606597006893497/306716845134157770000000000, -57872793584341/18090250000000⟩,
   spectralSign row9.a (1/88964460812215136156349766602938325626880000000) false false [-1, 2] 7,
   spectralSign row9.c (1/37638810343629480681532593562781599303680000000) false false [-1, 1] 11,
   spectralSign row9.determinant (1/820603561422204678907246877698002221187625498227522504830721414322859212800000000000000) false false [6882, -54337, 112117, -66447, 9235, 112800, -332750, 212500] 10⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem case9_combined : case9.combined = row9 := calc
  case9.combined = CertificateRows.weightedRows case9.weights [CertificateRows.normRow.scale (96230247/5000000)] :=
    CertificateRows.one_test case9 (96230247/5000000) rfl
  _ = row9 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case9_verified : case9.verify = true := by
  have hrow := case9_combined
  simp only [MixedCertificate.verify, hrow, SignWitness.verify, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

end EuclideanMidpointRigidity.Spectral
end

section

namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial

theorem certificate_cover {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : MixedCertificate, w.verify = true ∧
      w.ratio.lo*(1+r) ≤ r ∧ r ≤ w.ratio.hi*(1+r) := by
  by_cases h₁ : r ≤ ((1/4:ℚ):ℝ)*(1+r)
  · exact ⟨case1,case1_verified,by simpa [case1] using hr,h₁⟩
  by_cases h₂ : r ≤ ((23/50:ℚ):ℝ)*(1+r)
  · exact ⟨case2,case2_verified,(le_of_not_ge h₁),h₂⟩
  by_cases h₃ : r ≤ ((14/25:ℚ):ℝ)*(1+r)
  · exact ⟨case3,case3_verified,(le_of_not_ge h₂),h₃⟩
  by_cases h₄ : r ≤ ((31/50:ℚ):ℝ)*(1+r)
  · exact ⟨case4,case4_verified,(le_of_not_ge h₃),h₄⟩
  by_cases h₅ : r ≤ ((17/25:ℚ):ℝ)*(1+r)
  · exact ⟨case5,case5_verified,(le_of_not_ge h₄),h₅⟩
  by_cases h₆ : r ≤ ((18/25:ℚ):ℝ)*(1+r)
  · exact ⟨case6,case6_verified,(le_of_not_ge h₅),h₆⟩
  by_cases h₇ : r ≤ ((77/100:ℚ):ℝ)*(1+r)
  · exact ⟨case7,case7_verified,(le_of_not_ge h₆),h₇⟩
  by_cases h₈ : r ≤ ((81/100:ℚ):ℝ)*(1+r)
  · exact ⟨case8,case8_verified,(le_of_not_ge h₇),h₈⟩
  exact ⟨case9,case9_verified,(le_of_not_ge h₈),by simp [case9]⟩

end EuclideanMidpointRigidity.Spectral
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Spectral
open IntervalPolynomial MixedChannel PhysicalRow

namespace MixedCertificate

def physicalTerms (ws : List ℚ) (xs : List PhysicalRow) :=
  (ws.zip xs).map (fun (k,x) ↦ x.scale k)

def testTerms (ts : List NormTest) := ts.map (fun t ↦ (PhysicalRow.test t).scale t.weight)

def lifted (w : MixedCertificate) := PhysicalRow.sum (physicalTerms w.weights physical++testTerms w.tests)

private theorem tables (ws : List ℚ) (xs : List PhysicalRow) :
    (physicalTerms ws xs).map PhysicalRow.table=
    (ws.zip (xs.map PhysicalRow.table)).map (fun (k,x) ↦ x.scale k) := by
  induction ws generalizing xs with
  | nil => simp [physicalTerms]
  | cons k ws ih =>
    cases xs with
    | nil => simp [physicalTerms]
    | cons x xs =>
      change (x.table.scale k)::(physicalTerms ws xs).map PhysicalRow.table=(x.table.scale k)::_
      rw [ih]
      simp only [List.zip]

theorem lifted_table (w : MixedCertificate) : w.lifted.table=w.combined := by
  rw [lifted,sum_table,List.map_append,tables,physical_table]
  simp only [combined,testTerms,List.map_map,Function.comp_def,PhysicalRow.test,PhysicalRow.scale]

private theorem nine {ws : List ℚ} (hn : ws.length=9) :
    ∃ a b c d e f g h i, ws=[a,b,c,d,e,f,g,h,i] := by
  rcases ws with _|⟨a,ws⟩
  · simp at hn
  rcases ws with _|⟨b,ws⟩
  · simp at hn
  rcases ws with _|⟨c,ws⟩
  · simp at hn
  rcases ws with _|⟨d,ws⟩
  · simp at hn
  rcases ws with _|⟨e,ws⟩
  · simp at hn
  rcases ws with _|⟨f,ws⟩
  · simp at hn
  rcases ws with _|⟨g,ws⟩
  · simp at hn
  rcases ws with _|⟨h,ws⟩
  · simp at hn
  rcases ws with _|⟨i,ws⟩
  · simp at hn
  cases ws with
  | nil => exact ⟨a,b,c,d,e,f,g,h,i,rfl⟩
  | cons j js => simp at hn

private theorem test_coefficients (ts : List NormTest) : ((testTerms ts).map PhysicalRow.coefficient).sum=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.weight*0+_=0
    rw [mul_zero,zero_add]
    exact ih

theorem lifted_coefficient (w : MixedCertificate) (hn : w.weights.length=9) :
    w.lifted.coefficient=w.weights.getLastD 0 := by
  rw [lifted,sum_coefficient,List.map_append,List.sum_append,test_coefficients,add_zero]
  obtain ⟨a,b,c,d,e,f,g,h,i,hs⟩ := nine hn
  rw [hs]
  simp [physicalTerms,physical,List.zip,PhysicalRow.quartic,PhysicalRow.differentiated,PhysicalRow.force,
    PhysicalRow.scale,ForceAxis.pick,List.getLastD]

theorem geometric_weights {w : MixedCertificate} (hw : w.verify=true) :
    (w.weights.length=9 ∧ w.weights.getLastD 0≤0) ∧
    ∀ t ∈ w.tests, 0< t.weight ∧ 0< t.x^2+t.z^2 := by
  simp only [verify,Bool.and_eq_true] at hw
  simpa only [validWeights,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hw.1.1.1.1

theorem lifted_residual {ι : Type*} [Fintype ι] {w : MixedCertificate} (hw : w.verify=true) (d : ChannelData ι)
    (hphys : ∀ r ∈ physical, r.residual d=0)
    (htests : ∀ t : NormTest, 0< t.x^2+t.z^2 → (PhysicalRow.test t).residual d≤0) : w.lifted.residual d≤0 := by
  apply sum_residual_nonpos
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨⟨k,r⟩,hr,rfl⟩ := List.mem_map.mp h
    rw [residual_scale,hphys r (List.of_mem_zip hr).2,mul_zero]
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨hp,hn⟩ := (geometric_weights hw).2 t ht
    rw [residual_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.le) (htests t hn)

theorem channel_nonnegative {w : MixedCertificate} (hw : w.verify=true) {v : MixedChannel} {s : ℝ}
    (hl : -1≤ s) (hr : s≤1/2) (hv : v.Equations s) (hn : s=1/2 → v=MixedChannel.zero) :
    0≤ w.lifted.raw s v := by
  simp only [verify,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨_,_⟩,ha⟩,hc⟩,hd⟩ := hw
  have regular {t : ℝ} (hlo : -1≤ t) (hhi : t≤1/2) (ht : regularDenominator t≠0)
      (u : MixedChannel) (hu : u.Equations t) : 0≤ w.lifted.raw t u := by
    rw [w.lifted.compatible hu ht,w.lifted_table]
    exact Row.channel_nonnegative ha hc hd hlo hhi _ _
  by_cases hi : s=1/2
  · rw [hn hi,w.lifted.regularity.null]
  by_cases lo : s= -1
  · subst s
    apply regular hl hr _ v hv
    norm_num [regularDenominator]
  apply nonnegative_on_channels (lt_of_le_of_ne hl (Ne.symm lo)) (lt_of_le_of_ne hr hi) hv
  · intro o p hD
    exact w.lifted.regularity.strict (angular_continuous hD o p) (lt_of_le_of_ne hr hi)
  · intro t h₁ h₂ hD u hu
    exact regular h₁.le h₂.le hD u hu

end MixedCertificate
end EuclideanMidpointRigidity.Spectral

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Spectral IntervalPolynomial

variable {d : ℕ}
namespace SpectralFrame
variable {S : LiftedSection d} {p : Space d}
variable {ι : Type*} [Fintype ι]
variable (B : SpectralFrame S p ι)

def observations : ChannelData ι :=
  ⟨B.value,fun j ↦ S.channel p (B.w j),(S.ratio p)^2,(S.ratio p)^2*(S.core p).n^2,
    ForceAxis.negative.source (S.a p) (S.u p)/ForceRows.scale .negative⟩

theorem quartic_residual (hm : S.IsMixed p) (i : Fin 4) : (PhysicalRow.quartic i).residual B.observations=0 := by
  have h := QuarticRows.geometric_row hm B i
  dsimp only at h
  simp only [show (S.core p).t=S.ratio p from rfl] at h
  simp only [PhysicalRow.residual,observations,PhysicalRow.quartic,Rat.cast_zero,zero_mul,sub_zero]
  linear_combination h

theorem derivative_residual (hm : S.IsMixed p) (i : Fin 3) : (PhysicalRow.differentiated i).residual B.observations=0 := by
  have h := DerivativeRows.geometric_row hm B i
  dsimp only at h
  simp only [show (S.core p).t=S.ratio p from rfl] at h
  simp only [PhysicalRow.residual,observations,PhysicalRow.differentiated,Rat.cast_zero,zero_mul,sub_zero]
  linear_combination h

theorem force_residual (hm : S.IsMixed p) (i : ForceAxis) : (PhysicalRow.force i).residual B.observations=0 := by
  have h := ForceRows.geometric_row hm B i
  dsimp only at h
  cases i <;> simp only [PhysicalRow.residual,observations,PhysicalRow.force,ForceAxis.source,ForceAxis.pick,
    Rat.cast_zero,Rat.cast_one,zero_mul,one_mul,zero_div,add_zero,sub_zero] at h ⊢ <;> linear_combination h

theorem physical_residuals (hm : S.IsMixed p) (a : PhysicalRow) (ha : a ∈ PhysicalRow.physical) :
    a.residual B.observations=0 := by
  simp only [PhysicalRow.physical,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h <;> subst a
  · exact B.quartic_residual hm 0
  · exact B.quartic_residual hm 1
  · exact B.quartic_residual hm 2
  · exact B.quartic_residual hm 3
  · exact B.derivative_residual hm 0
  · exact B.derivative_residual hm 1
  · exact B.derivative_residual hm 2
  · exact B.force_residual hm .positive
  · exact B.force_residual hm .negative

theorem test_residual (hm : S.IsMixed p) (hmax : ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p)
    (T : NormTest) (ht : 0< T.x^2+T.z^2) : (PhysicalRow.test T).residual B.observations≤0 := by
  have h := NormTest.geometric_bound hm hmax B T ht
  change (∑ j, T.raw (S.channel p (B.w j)))+eval T.row.internal ((S.ratio p)^2)*((S.ratio p)^2*(S.n p)^2)≤_ at h
  rw [← S.shape_n p] at h
  change (∑ j, T.raw (S.channel p (B.w j)))+eval T.row.internal ((S.ratio p)^2)*((S.ratio p)^2*(S.core p).n^2)≤_ at h
  simp only [PhysicalRow.residual,PhysicalRow.test,observations,Rat.cast_zero,zero_mul,sub_zero]
  linear_combination h

end SpectralFrame

theorem not_mixed_at_maximum (S : LiftedSection d) {p : (Space d)}
    (hmax : ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p) : ¬ S.IsMixed p := by
  intro hm
  obtain ⟨n,⟨B⟩⟩ := S.exists_spectral_frame hm
  let D := B.observations
  have hr : 0≤ D.ratioSq := sq_nonneg _
  have hn : 0≤ D.internalWeight := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : 0≤ D.extraSource := by
    change 0≤((7/13)*(S.a p)^4/(S.u p)^2)/ForceRows.scale .negative
    exact div_nonneg (by positivity) (ForceRows.scale_pos _).le
  obtain ⟨w,hw,hlo,hhi⟩ := certificate_cover hr
  have hbounds := w.lifted_residual hw D (B.physical_residuals hm) (B.test_residual hm hmax)
  have hpos (j : Fin n) : 0≤ w.lifted.raw (D.eigenvalue j) (D.channel j) := by
    obtain ⟨lo,hi⟩ := B.value_bounds hm hmax j
    exact w.channel_nonnegative hw lo hi (B.channel_equations hm j) (B.channel_at_half hm j)
  have hsum : 0≤∑ j, w.lifted.raw (D.eigenvalue j) (D.channel j) := Finset.sum_nonneg fun j _ ↦ hpos j
  obtain ⟨⟨hlen,hlast⟩,_⟩ := w.geometric_weights hw
  have hy : (w.weights.getLastD 0 : ℝ)≤0 := by exact_mod_cast hlast
  have hw' := hw
  simp only [MixedCertificate.verify,Bool.and_eq_true] at hw'
  have signs := RatioWitness.signs hw'.1.1.1.2 hr hlo hhi
  simp only [PhysicalRow.residual,w.lifted_table,w.lifted_coefficient hlen] at hbounds
  linarith only [hbounds,hsum,mul_nonneg signs.1.le hn,signs.2,mul_nonpos_of_nonpos_of_nonneg hy hs]

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

inductive PureResonance | negative | positive

namespace PureResonance

def b : PureResonance → ℝ | .negative => -1/2 | .positive => 1/5
def axial : PureResonance → ℝ | .negative => 7/13 | .positive => 0
def γ (r : PureResonance) : ℝ := r.axial/2

end PureResonance

structure PureChannel where
  x : ℝ
  y : ℝ
  z : ℝ
  q : ℝ

namespace PureChannel

structure Equations (v : PureChannel) (r : PureResonance) (s : ℝ) : Prop where
  normal : (10*s-3*r.b)*v.x+(10*r.b-3*s)*v.y+(7-2*r.b-2*s)*v.z+(5-4*r.axial)*v.q=0
  forward : (r.b+5*s-2)*v.x+(2*r.b-4*s+3)*v.z+r.axial*v.q=0
  reverse : (5*r.b+s-2)*v.y+(-4*r.b+2*s+3)*v.z+r.axial*v.q=0
  transport : (1-2*r.b)*(v.z+r.γ*v.q)=(s-r.b)*v.x

def cost (v : PureChannel) (r : PureResonance) (s : ℝ) :=
  match r with
  | .negative => v.q*(85*v.x+20*v.y/(1-2*s)-30*v.y-32*v.z)
  | .positive => v.q*(-90*v.x+(156/5)*v.y/(1-2*s)+40*v.y+38*v.z)

theorem negative_zero {v : PureChannel} {s : ℝ} (hs : s≤1/2) (h : v.Equations .negative s) : v.q=0 := by
  obtain ⟨a,b,c,d⟩ := h
  dsimp only [PureResonance.b,PureResonance.axial,PureResonance.γ] at a b c d
  have hz : (4/13*(s-1)*(170*s^2+16*s+93))*v.q=0 := by
    linear_combination (s-2)*(2*s-9)*(2*s-1)*a+(4*s^3+64*s^2-77*s-19)*b+
      2*(s-2)*(2*s-1)*(3*s+5)*c+(2*s-1)*(30*s^2+18*s-41)*d
  have hp : 0<170*s^2+16*s+93 := by nlinarith only [sq_nonneg (s+4/85)]
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hp.ne')

theorem positive_alternatives {v : PureChannel} {s : ℝ} (hs : s≤1/2) (h : v.Equations .positive s) :
    (v.q=0 ∧ v.x=0 ∧ v.y=0 ∧ v.z=0) ∨
    (7/25< s ∧ s<1/2 ∧ 25*s^2-45*s+11=0 ∧
      v.q= -2*(1385*s-316)/225*v.x ∧
      -90*v.x+(156/5)*v.y/(1-2*s)+40*v.y+38*v.z= -2*(14005*s-3608)/63*v.x) := by
  obtain ⟨a,b,c,d⟩ := h
  dsimp only [PureResonance.b,PureResonance.axial,PureResonance.γ] at a b c d
  have hz : v.z=(5*s-1)/3*v.x := by linear_combination (5/3)*d
  rw [hz] at b c a
  have hp : (25*s^2-45*s+11)*v.x=0 := by linear_combination -(15/4)*b
  have hn : 1-s≠0 := by linarith
  have hy : v.y= -5*(34*s-11)/9*v.x := by
    apply mul_left_cancel₀ hn
    linear_combination -c-(28/45)*hp
  rw [hy] at a
  have hq : v.q= -2*(1385*s-316)/225*v.x := by linear_combination a/5-(32/75)*hp
  by_cases hzero : v.x=0
  · left
    exact ⟨by rw [hq,hzero,mul_zero],hzero,by rw [hy,hzero,mul_zero],by rw [hz,hzero,mul_zero]⟩
  have he := (mul_eq_zero.mp hp).resolve_right hzero
  have hl : 7/25< s := by
    by_contra! hn
    have hh : 25*s-38≤0 := by linarith
    nlinarith only [he,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) hh]
  have hr : s<1/2 := by
    refine lt_of_le_of_ne hs ?_
    intro hh
    rw [hh] at he
    norm_num at he
  have gap : 1-2*s≠0 := by linarith
  right
  refine ⟨hl,hr,he,hq,?_⟩
  apply mul_left_cancel₀ gap
  simp only [mul_add]
  rw [show (1-2*s)*((156/5)*v.y/(1-2*s))=(156/5)*v.y by field_simp]
  rw [hy,hz]
  linear_combination (416/21)*hp

theorem cost_nonnegative {v : PureChannel} {s : ℝ} {r : PureResonance} (hs : s≤1/2) (h : v.Equations r s) :
    0≤ v.cost r s := by
  cases r with
  | negative => simp [cost,negative_zero hs h]
  | positive =>
    rcases positive_alternatives hs h with ⟨q,_,_,_⟩|⟨hl,_,_,q,hc⟩
    · simp [cost,q]
    · dsimp only [cost]
      rw [q,hc]
      have a : 0<1385*s-316 := by linarith
      have b : 0<14005*s-3608 := by linarith
      calc
        0 ≤ (4/(225*63):ℝ)*(1385*s-316)*(14005*s-3608)*v.x^2 := by positivity
        _ = _ := by ring

theorem diagonal_zero {r : PureResonance} {v : PureChannel} (h : v.Equations r r.b) : v.q=0 := by
  cases r with
  | negative => exact negative_zero (by norm_num [PureResonance.b]) h
  | positive =>
    rcases positive_alternatives (by norm_num [PureResonance.b]) h with ⟨q,_,_,_⟩|⟨hl,_,_,_⟩
    · exact q
    · norm_num [PureResonance.b] at hl

theorem half_zero {r : PureResonance} {v : PureChannel} (h : v.Equations r (1/2)) : v.q=0 := by
  cases r with
  | negative => exact negative_zero le_rfl h
  | positive =>
    rcases positive_alternatives le_rfl h with ⟨q,_,_,_⟩|⟨_,hh,_⟩
    · exact q
    · exact (lt_irrefl _ hh).elim

end PureChannel
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ} (S : LiftedSection d)

def gradLength (p : (Space d)) := ‖gradient S.a p‖
def gradUnit (p : (Space d)) := (S.gradLength p)⁻¹ • gradient S.a p
def gradExtension (p q : (Space d)) := (S.gradLength p)⁻¹ • gradient S.a q
def pureJet (p : (Space d)) := (S.gradLength p)⁻¹ • fderiv ℝ S.field p
def pureAxisDerivative (p l : (Space d)) := (S.a p/S.gradLength p) • fderiv ℝ S.axis p l

structure PureAt (r : PureResonance) (p : (Space d)) : Prop where
  mem : p ∈ S.domain
  nonzero : gradient S.a p≠0
  eigen : ∀ᶠ q in 𝓝 p, K (S.field q) (S.axis q) (gradient S.a q)=(r.b*S.a q) • gradient S.a q

namespace PureAt
variable {S : LiftedSection d} {r : PureResonance} {p : Space d}

theorem length_pos (h : S.PureAt r p) : 0< S.gradLength p := norm_pos_iff.mpr h.nonzero

theorem smooth_gradient (h : S.PureAt r p) : ContDiffAt ℝ ∞ (gradient S.a) p := by
  let L : ((Space d) →L[ℝ] ℝ) →L[ℝ] (Space d) := (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ha := (contDiffOn_sectionValue S.smooth S.smoothAxis).contDiffAt (S.isOpen.mem_nhds h.mem)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ S.a) p := ha.fderiv_right (by simp)
  exact L.contDiff.contDiffAt.comp p hd

theorem extension (h : S.PureAt r p) :
    DifferentiableAt ℝ (S.gradExtension p) p ∧
    ∀ᶠ q in 𝓝 p, K (S.field q) (S.axis q) (S.gradExtension p q)=(r.b*S.a q) • S.gradExtension p q := by
  refine ⟨(h.smooth_gradient.differentiableAt (by simp)).const_smul (S.gradLength p)⁻¹,?_⟩
  filter_upwards [h.eigen] with q hq
  rw [gradExtension,K_smul_right,hq,smul_comm]

theorem unit (h : S.PureAt r p) : ‖S.gradUnit p‖=1 := by
  simp only [gradUnit,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h.length_pos]
  exact inv_mul_cancel₀ h.length_pos.ne'

theorem section_gradient (h : S.PureAt r p) : gradient S.a p=S.gradLength p • S.gradUnit p := by
  simp only [gradUnit,smul_smul,mul_inv_cancel₀ h.length_pos.ne',one_smul]

theorem first_data (h : S.PureAt r p) :
    (∀ l, ⟪K (S.pureJet p l) (S.axis p) (S.axis p),S.axis p⟫_ℝ =⟪S.gradUnit p,l⟫_ℝ) ∧
    K (S.pureJet p (S.axis p)) (S.axis p) (S.axis p)=r.axial • S.gradUnit p := by
  let e := S.axis p
  let U := K (fderiv ℝ S.field p e) e e
  have hg (l : (Space d)) : ⟪K (fderiv ℝ S.field p l) e e,e⟫_ℝ =⟪gradient S.a p,l⟫_ℝ :=
    (sectionValue_gradient S.isOpen S.smooth S.smoothAxis S.unit h.mem (S.critical p h.mem) l).symm
  have h₄ := S.equations.quartic h.mem
  have hv := critical_gradient_product (S.critical p h.mem) h₄ hg
  change K (S.field p) e (gradient S.a p)=(S.a p/5) • gradient S.a p-(13*S.a p/10) • U at hv
  rw [h.eigen.self_of_nhds] at hv
  have ha : S.a p≠0 := (S.positive _ h.mem).ne'
  have eq : U=r.axial • gradient S.a p := by
    apply ext_inner_right ℝ
    intro w
    have hh := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) hv
    simp only [inner_sub_left,real_inner_smul_left] at hh ⊢
    cases r <;> dsimp only [PureResonance.b,PureResonance.axial] at hh ⊢ <;>
      linear_combination (norm := (field_simp [ha]; ring)) (10/(13*S.a p))*hh
  constructor
  · intro l
    simp only [pureJet,gradUnit,smul_apply,K_smul_coeff,real_inner_smul_left]
    rw [hg]
  · change K (S.pureJet p e) e e=_
    simp only [pureJet,smul_apply,K_smul_coeff,gradUnit]
    change (S.gradLength p)⁻¹ • U=_
    rw [eq,smul_comm]

theorem frame (h : S.PureAt r p) :
    ⟪S.axis p,S.gradUnit p⟫_ℝ =0 ∧
    K (S.cubic p) (S.axis p) (S.gradUnit p)=r.b • S.gradUnit p ∧
    fderiv ℝ S.axis p (S.axis p)=(r.γ*S.gradLength p/S.a p) • S.gradUnit p := by
  have heig : K (S.field p) (S.axis p) (S.gradUnit p)=(r.b*S.a p) • S.gradUnit p := h.extension.2.self_of_nhds
  have ha : 0< S.a p := S.positive p h.mem
  have hn : (1:ℝ)*S.a p≠r.b*S.a p := by
    cases r <;> dsimp [PureResonance.b] <;> linarith
  have hu := h.first_data.2
  simp only [pureJet,smul_apply,K_smul_coeff] at hu
  refine ⟨axial_eigenvectors_orthogonal hn (by simpa only [a,one_mul] using S.critical p h.mem) heig,
    S.normalized_eigenvector h.mem heig,?_⟩
  rw [S.lift p h.mem,liftStep]
  have hz := congrArg (fun v : (Space d) ↦ S.gradLength p • v) hu
  simp only [smul_smul,mul_inv_cancel₀ h.length_pos.ne',one_smul] at hz
  rw [hz,smul_smul,PureResonance.γ]
  congr 1
  unfold a
  ring

theorem quartic (h : S.PureAt r p) (w : (Space d)) : obstruction (S.cubic p) (S.pureJet p) w=0 := by
  have he := S.equations.quartic h.mem w
  rw [cubic,obstruction_smul_coeff]
  suffices obstruction (S.field p) (S.pureJet p) w=(S.gradLength p)⁻¹ • obstruction (S.field p) (fderiv ℝ S.field p) w by
    rw [this,he,smul_zero,smul_zero]
  simp only [obstruction,pureJet,smul_apply,K_smul_coeff,K_smul_right]
  module

theorem grad_transport (h : S.PureAt r p) (w : (Space d)) :
    ⟪fderiv ℝ (S.gradExtension p) p (S.axis p),w⟫_ℝ = -⟪fderiv ℝ S.axis p w,S.gradUnit p⟫_ℝ := by
  let G := S.gradLength p
  have hg : ∀ᶠ q in 𝓝 p, gradient S.a q=(fun _ : (Space d) ↦ G) q • S.gradExtension p q+
      (fun _ : (Space d) ↦ (0:ℝ)) q • (fun _ : (Space d) ↦ (0:(Space d))) q := by
    apply Filter.Eventually.of_forall
    intro q
    simp only [gradExtension,G,smul_smul,mul_inv_cancel₀ h.length_pos.ne',one_smul,zero_smul,add_zero]
  have z := gradient_frame_transport S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit S.critical
    (fun q hq ↦ (S.positive q hq).ne') h.mem h.extension.1 (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) hg w
  simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,add_zero,zero_add] at z
  change G*_= -(G*⟪fderiv ℝ S.axis p w,S.gradUnit p⟫_ℝ) at z
  apply mul_left_cancel₀ h.length_pos.ne'
  simpa only [mul_neg] using z

end PureAt
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
open Quartic
variable {d : ℕ}

def pureChannel (S : LiftedSection d) (p w : (Space d)) : PureChannel :=
  let e := S.axis p
  let f := S.gradUnit p
  let J := S.pureJet p
  ⟨jetEntry J w e e f,jetEntry J f e e w,jetEntry J e e f w,cubicEntry (S.cubic p) f f w⟩

namespace PureAt
variable {S : LiftedSection d} {p : Space d} {r : PureResonance}

theorem rotation {w : (Space d)} {s : ℝ} (h : S.PureAt r p)
    (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) :
    let v := S.pureChannel p w
    (1-2*r.b)*(v.z+r.γ*v.q)=(s-r.b)*v.x := by
  let e := S.axis p
  let f := S.gradUnit p
  let F := S.gradExtension p
  have hf : K (S.field p) e f=(r.b*S.a p) • f := h.extension.2.self_of_nhds
  have q := eigen_section_derivative S.isOpen S.smooth S.smoothAxis h.mem h.extension.1 h.extension.2 e
  rw [critical_section_value_along_axis S.isOpen S.smooth S.smoothAxis S.equations.quartic S.unit h.mem
    (S.positive _ h.mem).ne' (S.critical _ h.mem)] at q
  have eq := congrArg (fun v : (Space d) ↦ ⟪v,w⟫_ℝ) q
  change ⟪K (fderiv ℝ S.field p e) e f+K (S.field p) (fderiv ℝ S.axis p e) f+
     K (S.field p) e (fderiv ℝ F p e),w⟫_ℝ =⟪(r.b*S.a p) • fderiv ℝ F p e+(r.b*0) • f,w⟫_ℝ at eq
  have he : fderiv ℝ S.axis p e=(r.γ*S.gradLength p/S.a p) • f := h.frame.2.2
  have ht : ⟪fderiv ℝ F p e,w⟫_ℝ = -⟪fderiv ℝ S.axis p w,f⟫_ℝ := h.grad_transport w
  change K (S.field p) e w=(s*S.a p) • w at hw
  simp only [he,K_smul_left,mul_zero,zero_smul,add_zero,inner_add_left,real_inner_smul_left,
    K_selfAdjoint (S.field p) e (fderiv ℝ F p e) w,hw,real_inner_smul_right,ht] at eq
  have hc := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical h.mem h.frame.1 hf w
  change S.a p*(1-2*r.b)*⟪fderiv ℝ S.axis p w,f⟫_ℝ =⟪K (fderiv ℝ S.field p w) e e,f⟫_ℝ at hc
  dsimp only [pureChannel,jetEntry,cubicEntry,pureJet,cubic]
  simp only [smul_apply,K_smul_coeff,real_inner_smul_left]
  dsimp only [e,f] at eq hc
  have hu := h.length_pos.ne'
  have ha : S.a p≠0 := (S.positive _ h.mem).ne'
  linear_combination (norm := (field_simp [hu,ha]; ring)) ((1-2*r.b)/S.gradLength p)*eq+
    ((s-r.b)/S.gradLength p)*hc

theorem channel_equations {w : (Space d)} {s : ℝ} (h : S.PureAt r p)
    (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) : (S.pureChannel p w).Equations r s := by
  let e := S.axis p
  let f := S.gradUnit p
  let c := S.cubic p
  let J := S.pureJet p
  have he := S.normalized_axis h.mem
  have hf := h.frame.2.1
  have hs := S.normalized_eigenvector h.mem hw
  obtain ⟨hg,hU⟩ := h.first_data
  have hN := eigenpair_normal_row he h.quartic hg hf hs
  have hF := eigenpair_vector_row he h.quartic hs hf
  have hR := eigenpair_vector_row he h.quartic hf hs
  have z : ⟪K (J e) e w,f⟫_ℝ =⟪K (J e) e f,w⟫_ℝ := by rw [K_selfAdjoint,real_inner_comm]
  have q : ⟪f,K c f w⟫_ℝ =⟪K c f f,w⟫_ℝ := (K_selfAdjoint _ _ _ _).symm
  dsimp only [e,f,c,J] at z q
  dsimp only at hN hF hR
  simp only [hU,K_symm (S.cubic p) w (S.gradUnit p),real_inner_smul_left,q,z] at hN hF hR
  refine ⟨?_,?_,?_,h.rotation hw⟩ <;> dsimp only [pureChannel,cubicEntry,jetEntry]
  · linear_combination hN/2
  · linear_combination hF/2
  · linear_combination hR/2

theorem axis_coordinate {w : (Space d)} {s : ℝ} (h : S.PureAt r p) (hor : ⟪S.axis p,w⟫_ℝ =0)
    (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) (l : (Space d)) :
    (1-2*s)*⟪S.pureAxisDerivative p l,w⟫_ℝ =jetEntry (S.pureJet p) l (S.axis p) (S.axis p) w := by
  have q := axis_section_coordinate S.isOpen S.smooth S.smoothAxis S.critical h.mem hor hw l
  change S.a p*(1-2*s)*_= _ at q
  simp only [pureAxisDerivative,pureJet,jetEntry,cubicEntry,smul_apply,K_smul_coeff,real_inner_smul_left]
  linear_combination (S.gradLength p)⁻¹*q

theorem diagonal_rate (h : S.PureAt r p) (l : (Space d)) :
    let e := S.axis p
    let f := S.gradUnit p
    jetEntry (S.pureJet p) l e f f=r.b*⟪f,l⟫_ℝ -cubicEntry (S.cubic p) f f (S.pureAxisDerivative p l) := by
  let f := S.gradUnit p
  have F := h.extension
  have q := eigen_section_derivative S.isOpen S.smooth S.smoothAxis h.mem F.1 F.2 l
  have eq := congrArg (fun v : (Space d) ↦ ⟪v,f⟫_ℝ) q
  have hf : K (S.field p) (S.axis p) f=(r.b*S.a p) • f := F.2.self_of_nhds
  have hf₁ : ⟪f,f⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,h.unit]; norm_num
  change ⟪K (fderiv ℝ S.field p l) (S.axis p) f+K (S.field p) (fderiv ℝ S.axis p l) f+
    K (S.field p) (S.axis p) (fderiv ℝ (S.gradExtension p) p l),f⟫_ℝ =
    ⟪(r.b*S.a p) • (fderiv ℝ (S.gradExtension p) p l)+(r.b*fderiv ℝ S.a p l) • f,f⟫_ℝ at eq
  have hsym : ⟪K (S.field p) (fderiv ℝ S.axis p l) f,f⟫_ℝ =⟪K (S.field p) f f,fderiv ℝ S.axis p l⟫_ℝ := by
    rw [K_symm,K_selfAdjoint,real_inner_comm]
  simp only [inner_add_left,real_inner_smul_left,hf₁,mul_one,hsym,K_selfAdjoint (S.field p) (S.axis p) _ f,hf,
    real_inner_smul_right,← inner_gradient_left (f := S.a),h.section_gradient] at eq
  dsimp only [f] at eq
  dsimp only [pureJet,cubic,pureAxisDerivative,jetEntry,cubicEntry]
  simp only [smul_apply,K_smul_coeff,real_inner_smul_left,real_inner_smul_right]
  have hu := h.length_pos.ne'
  have ha : S.a p≠0 := (S.positive _ h.mem).ne'
  linear_combination (norm := (field_simp [hu,ha]; ring)) (S.gradLength p)⁻¹*eq

end PureAt
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.PureResonance
open Quartic
variable {d : ℕ}

def normalWeight : PureResonance → ℝ | .negative => 8 | .positive => -19/2
def slopeWeight : PureResonance → ℝ | .negative => 20 | .positive => 156/5
def offset : PureResonance → ℝ | .negative => 19/26 | .positive => 8

def high (i : PureResonance) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e f w : (Space d)) :=
  i.normalWeight*termAt c J .threeOne w e f e e+termAt c J .twoTwo w f e f f

def raw (i : PureResonance) (v : PureChannel) := match i with
  | .negative => v.q*(85*v.x-30*v.y-32*v.z)
  | .positive => v.q*(-90*v.x+40*v.y+38*v.z)

theorem cost_eq (i : PureResonance) (v : PureChannel) (s : ℝ) :
    v.cost i s=i.raw v+i.slopeWeight*(v.q*v.y/(1-2*s)) := by
  cases i <;> dsimp only [PureChannel.cost,raw,slopeWeight] <;> ring

structure Leading (i : PureResonance) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (e f : (Space d)) : Prop where
  eee : cubicEntry c e e e=1
  eef : cubicEntry c e e f=0
  eff : cubicEntry c e f f=i.b
  fff : cubicEntry c f f f=0
  normal : jetEntry J e e e e=0
  gradient : jetEntry J f e e e=1
  axialJet : jetEntry J e e e f=i.axial

theorem sum_high {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d)) (i : PureResonance)
    {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ v, obstruction c J v=0) (e f : (Space d)) :
    ∑ j, i.high c J e f (B j)=0 := by
  simp only [high,Finset.sum_add_distrib,← Finset.mul_sum,sum_termAt_eq_zero B hE,mul_zero,add_zero]

theorem core_high {i : PureResonance} {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e f : (Space d)} (h : i.Leading c J e f) :
    i.high c J e f e+i.high c J e f f=i.offset-i.slopeWeight*jetEntry J f e f f := by
  obtain ⟨a,b,c,d,g,l,k⟩ := h
  cases i <;> dsimp only [high,normalWeight,offset,slopeWeight,termAt,Pattern.eval,row31,row22,contraction]
  all_goals
    simp only [cubicEntry_swap₁,cubicEntry_swap₂,jetEntry_swap₁,jetEntry_swap₂] at *
    simp only [a,b,c,d,g,l,k,PureResonance.b,axial]
    ring

theorem outside_high (i : PureResonance) {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e f w : (Space d)}
    (h₀ : cubicEntry c e e w=0) (h₁ : cubicEntry c e f w=0) :
    i.high c J e f w=i.raw ⟨jetEntry J w e e f,jetEntry J f e e w,jetEntry J e e f w,cubicEntry c f f w⟩ := by
  cases i <;> dsimp only [high,normalWeight,raw,termAt,Pattern.eval,row31,row22,contraction]
  all_goals
    simp only [cubicEntry_swap₁,cubicEntry_swap₂,jetEntry_swap₁,jetEntry_swap₂] at *
    simp only [h₀,h₁]
    ring

theorem offset_pos (i : PureResonance) : 0 < i.offset-i.slopeWeight*i.b := by
  cases i <;> norm_num [offset,slopeWeight,b]

end EuclideanMidpointRigidity.PureResonance

end
end

section

noncomputable section
open Filter
open scoped InnerProductSpace ContDiff Topology
namespace EuclideanMidpointRigidity.LiftedSection.PureAt
open Quartic
variable {d : ℕ} {S : LiftedSection d} {p : Space d} {r : PureResonance}

theorem axis_normal (h : S.PureAt r p) (l : (Space d)) : ⟪S.axis p,S.pureAxisDerivative p l⟫_ℝ =0 := by
  have de := (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds h.mem)).differentiableAt (by simp)
  have hn : ∀ᶠ q in 𝓝 p, ‖S.axis q‖=1 :=
    (show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds h.mem).mono fun q hq ↦ S.unit q hq
  have q := stationary_inner_derivative de de (hn.mono fun q hq ↦ show ⟪S.axis q,S.axis q⟫_ℝ =1 by
    rw [real_inner_self_eq_norm_sq,hq]; norm_num) l
  rw [show ⟪fderiv ℝ S.axis p l,S.axis p⟫_ℝ =⟪S.axis p,fderiv ℝ S.axis p l⟫_ℝ from real_inner_comm _ _] at q
  rw [pureAxisDerivative,real_inner_smul_right,show ⟪S.axis p,fderiv ℝ S.axis p l⟫_ℝ =0 by linarith only [q],mul_zero]

theorem leading (h : S.PureAt r p) : r.Leading (S.cubic p) (S.pureJet p) (S.axis p) (S.gradUnit p) := by
  have hf : K (S.field p) (S.axis p) (S.gradUnit p)=(r.b*S.a p) • S.gradUnit p := h.extension.2.self_of_nhds
  have q := PureChannel.diagonal_zero (h.channel_equations hf)
  have hfe := inner_eq_zero_symm.mp h.frame.1
  obtain ⟨hg,hU⟩ := h.first_data
  refine ⟨?_,?_,?_,q,?_,?_,?_⟩
  all_goals simp only [cubicEntry,jetEntry,S.normalized_axis h.mem,h.frame.1,h.frame.2.1,hg,hU,hfe,
    one_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit,S.unit p h.mem] <;> ring

theorem channel_product (h : S.PureAt r p) {w : (Space d)} {s : ℝ} (hor : ⟪S.axis p,w⟫_ℝ =0)
    (hw : K (S.field p) (S.axis p) w=(s*S.a p) • w) :
    let v := S.pureChannel p w
    v.q*⟪w,S.pureAxisDerivative p (S.gradUnit p)⟫_ℝ =v.q*v.y/(1-2*s) := by
  have hc := h.axis_coordinate hor hw (S.gradUnit p)
  rw [show ⟪S.pureAxisDerivative p (S.gradUnit p),w⟫_ℝ =⟪w,S.pureAxisDerivative p (S.gradUnit p)⟫_ℝ from
    real_inner_comm _ _] at hc
  dsimp only
  by_cases he : 1-2*s=0
  · have hs : s=1/2 := by linarith
    have heq := h.channel_equations hw
    rw [hs] at heq
    rw [PureChannel.half_zero heq,zero_mul,zero_mul,zero_div]
  · change (1-2*s)*_=(S.pureChannel p w).y at hc
    rw [← hc]
    field_simp

private theorem impossible_in_basis {ι : Type*} [Fintype ι] (h : S.PureAt r p)
    (B : OrthonormalBasis (Fin 2 ⊕ ι) ℝ (Space d)) (s : ι → ℝ)
    (hi : ∀ j, B (.inl j)=![S.axis p,S.gradUnit p] j)
    (ho : ∀ j, K (S.field p) (S.axis p) (B (.inr j))=(s j*S.a p) • B (.inr j))
    (hs : ∀ j, s j≤1/2) : False := by
  let e := S.axis p
  let f := S.gradUnit p
  let c := S.cubic p
  let J := S.pureJet p
  let w := fun j ↦ B (.inr j)
  let v := fun j ↦ S.pureChannel p (w j)
  let A := S.pureAxisDerivative p f
  let H := jetEntry J f e f f
  have e0 : B (.inl 0)=e := hi 0
  have e1 : B (.inl 1)=f := hi 1
  have hew (j : ι) : ⟪e,w j⟫_ℝ =0 := by
    rw [← e0]; exact B.orthonormal.inner_eq_zero (by simp [w])
  have hfw (j : ι) : ⟪f,w j⟫_ℝ =0 := by
    rw [← e1]; exact B.orthonormal.inner_eq_zero (by simp [w])
  have hff : ⟪f,f⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,h.unit]; norm_num
  have L : r.Leading c J e f := h.leading
  have high := r.sum_high B h.quartic e f
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,e0,e1] at high
  change r.high c J e f e+r.high c J e f f+(∑ j, r.high c J e f (w j))=0 at high
  have ext (j : ι) : r.high c J e f (w j)=r.raw (v j) := by
    apply r.outside_high
    · change ⟪K (S.cubic p) (S.axis p) (S.axis p),w j⟫_ℝ =0
      rw [S.normalized_axis h.mem,one_smul]; exact hew j
    · change ⟪K (S.cubic p) (S.axis p) (S.gradUnit p),w j⟫_ℝ =0
      rw [h.frame.2.1,real_inner_smul_left,hfw j,mul_zero]
  rw [PureResonance.core_high L] at high
  simp only [ext] at high
  have expand := B.sum_inner_mul_inner (K c f f) A
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,e0,e1] at expand
  change cubicEntry c f f e*⟪e,A⟫_ℝ +cubicEntry c f f f*⟪f,A⟫_ℝ +
    (∑ j, (v j).q*⟪w j,A⟫_ℝ)=cubicEntry c f f A at expand
  have normal : ⟪e,A⟫_ℝ =0 := h.axis_normal f
  have prod (j : ι) : (v j).q*⟪w j,A⟫_ℝ =(v j).q*(v j).y/(1-2*s j) := h.channel_product (hew j) (ho j)
  simp only [L.fff,normal,mul_zero,zero_mul,zero_add,prod] at expand
  have tangent := h.diagonal_rate f
  change H=r.b*⟪f,f⟫_ℝ -cubicEntry c f f A at tangent
  rw [hff,mul_one,← expand] at tangent
  have plus : 0≤∑ j, (v j).cost r (s j) := Finset.sum_nonneg fun j _ ↦
    PureChannel.cost_nonnegative (hs j) (h.channel_equations (ho j))
  simp only [PureResonance.cost_eq,Finset.sum_add_distrib,← Finset.mul_sum] at plus
  change r.offset-r.slopeWeight*H+(∑ j, r.raw (v j))=0 at high
  rw [tangent] at high
  linarith only [high,plus,r.offset_pos]

theorem impossible (h : S.PureAt r p) (hmax : ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p) : False := by
  let V : Fin 2 → (Space d) := ![S.axis p,S.gradUnit p]
  let eig : Fin 2 → ℝ := ![1,r.b]
  let T : (Space d) →ₗ[ℝ] (Space d) := ((S.cubic p).val (S.axis p)).toLinearMap
  have hon : Orthonormal ℝ V := by
    simp [V,orthonormal_vecCons_iff,Fin.forall_fin_succ,h.unit,S.unit p h.mem,h.frame.1]
  have he (i : Fin 2) : T (V i)=eig i • V i := by
    fin_cases i
    · exact S.normalized_axis h.mem
    · exact h.frame.2.1
  obtain ⟨n,B,s,hi,ho⟩ := extend_orthonormal_eigenvectors T (K_selfAdjoint _ _) V eig hon he
  have ha : 0< S.a p := S.positive p h.mem
  have hc : S.field p=S.a p • S.cubic p := by simp [cubic,smul_smul,ha.ne']
  have hp (j : Fin n) : K (S.field p) (S.axis p) (B (.inr j))=(s j*S.a p) • B (.inr j) := by
    rw [hc,K_smul_coeff,show K (S.cubic p) (S.axis p) (B (.inr j))=_ from ho j,smul_smul,mul_comm]
  apply h.impossible_in_basis B s hi hp
  intro j
  have e₀ : B (.inl 0)=S.axis p := hi 0
  have hw : ‖B (.inr j)‖=1 := B.orthonormal.norm_eq_one _
  have hw₀ : ⟪S.axis p,B (.inr j)⟫_ℝ =0 := e₀ ▸ B.orthonormal.inner_eq_zero (by simp)
  have hb := maximizing_axis_spectral_bounds ha.le hmax (S.unit p h.mem) hw hw₀
    (show ⟪K (S.field p) (S.axis p) (S.axis p),S.axis p⟫_ℝ =S.a p from rfl)
  rw [hp,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at hb
  apply le_of_mul_le_mul_right (a := S.a p) _ ha
  linarith only [hb.2]

end EuclideanMidpointRigidity.LiftedSection.PureAt

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def Maximizes (p : (Space d)) : Prop := ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p

theorem gradient_zero {p : (Space d)} (hp : p ∈ S.domain) (hmax : ∀ᶠ q in 𝓝 p, S.Maximizes q) : gradient S.a p=0 := by
  by_contra hg
  have hn : ∀ᶠ q in 𝓝 p, q ∈ S.domain := S.isOpen.mem_nhds hp
  let N := negativeComponent S.field S.axis
  let P := positiveComponent S.field S.axis
  have hsplit (q : (Space d)) : P q=gradient S.a q-N q := rfl
  have eig (q : (Space d)) (hq : q ∈ S.domain) := component_eigenvalues S.isOpen S.smooth S.smoothAxis S.equations.quartic
    S.unit hq (S.critical q hq)
  by_cases hN : N p≠0
  · have near := (contDiffAt_negativeComponent (S.smooth.contDiffAt (S.isOpen.mem_nhds hp))
      (S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp))).continuousAt.eventually_ne hN
    apply PureAt.impossible (r := .negative) (S := S) (p := p) _ hmax.self_of_nhds
    refine ⟨hp,hg,?_⟩
    filter_upwards [hn,hmax,near] with q hq hm nz
    have hP : P q=0 := by
      by_contra hh
      exact S.not_mixed_at_maximum hm ⟨hq,nz,hh⟩
    have same := sub_eq_zero.mp ((hsplit q).symm.trans hP)
    rw [same]
    exact (eig q hq).1
  · have h₀ : N p=0 := not_ne_iff.mp hN
    have nz : P p≠0 := by simpa only [hsplit,h₀,sub_zero] using hg
    have near := (contDiffAt_positiveComponent S.isOpen S.smooth S.smoothAxis hp).continuousAt.eventually_ne nz
    apply PureAt.impossible (r := .positive) (S := S) (p := p) _ hmax.self_of_nhds
    refine ⟨hp,hg,?_⟩
    filter_upwards [hn,hmax,near] with q hq hm nonzero
    have hNq : N q=0 := by
      by_contra hh
      exact S.not_mixed_at_maximum hm ⟨hq,hh,nonzero⟩
    have same : P q=gradient S.a q := by rw [hsplit,hNq,sub_zero]
    rw [← same]
    exact (eig q hq).2

theorem amplitude_constant (hconn : IsPreconnected S.domain) (hmax : ∀ p ∈ S.domain, S.Maximizes p) :
    ∃ a : ℝ, ∀ p ∈ S.domain, S.a p=a := by
  apply S.isOpen.exists_is_const_of_fderiv_eq_zero hconn ((contDiffOn_sectionValue S.smooth S.smoothAxis).differentiableOn (by simp))
  intro p hp
  have hm := (show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hp).mono hmax
  have h := S.gradient_zero hp hm
  change fderiv ℝ S.a p=0
  rw [← toDual_gradient (f := S.a),h,map_zero]

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set MeasureTheory
namespace EuclideanMidpointRigidity.PathIntegral

abbrev Time := Icc (0:ℝ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (f : C(Time,E)) (t : ℝ) : E := f (projIcc 0 1 zero_le_one t)

theorem continuous_extend (f : C(Time,E)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

theorem extend_mem (f : C(Time,E)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extend f t=f ⟨t,ht⟩ := by simp [extend,projIcc_of_mem,ht]

def primitive (f : C(Time,E)) (t : ℝ) : E := ∫ s in (0:ℝ)..t, extend f s

theorem hasDerivAt_primitive (f : C(Time,E)) (t : ℝ) : HasDerivAt (primitive f) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend f).intervalIntegrable _ _)
    (continuous_extend f).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_extend f).continuousAt

theorem continuous_primitive (f : C(Time,E)) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive f t).continuousAt

theorem primitive_add (f g : C(Time,E)) (t : ℝ) : primitive (f+g) t=primitive f t+primitive g t :=
  intervalIntegral.integral_add ((continuous_extend f).intervalIntegrable _ _) ((continuous_extend g).intervalIntegrable _ _)

theorem primitive_smul (r : ℝ) (f : C(Time,E)) (t : ℝ) : primitive (r • f) t=r • primitive f t :=
  intervalIntegral.integral_smul r _

def integration : C(Time,E) →L[ℝ] C(Time,E) := by
  let L : C(Time,E) →ₗ[ℝ] C(Time,E) := {
    toFun := fun f ↦ ⟨fun s ↦ primitive f s,(continuous_primitive f).comp continuous_subtype_val⟩
    map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ primitive_add f g t
    map_smul' := fun r f ↦ ContinuousMap.ext fun t ↦ primitive_smul r f t }
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  change ‖∫ s in (0:ℝ)..t.val, extend f s‖ ≤ ‖f‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t.val)
    (f := extend f) (C := ‖f‖) (fun s _ ↦ f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f)])

end EuclideanMidpointRigidity.PathIntegral

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flowResidual (f : C(E,E)) (q : (E × ℝ) × (C(Time,E))) : (C(Time,E)) :=
  q.2 - ContinuousMap.const Time q.1.1 - q.1.2 • integration (f.comp q.2)

theorem contDiff_flowResidual (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) :
    ContDiff ℝ ∞ (flowResidual f) := by
  have hi : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  let constPath : E →L[ℝ] (C(Time,E)) := ContinuousLinearMap.const ℝ Time
  have hc : ContDiff ℝ ∞ (ContinuousMap.const Time : E → (C(Time,E))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E) (F := (C(Time,E))) constPath
  have hA : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ integration (f.comp q.2)) :=
    (integration (E := E)).contDiff.comp ((postcomp_contDiff f hf).comp contDiff_snd)
  exact (contDiff_snd.sub (hc.comp hi)).sub (ht.smul hA)

theorem smooth_flow_paths (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (s : E × ℝ → (C(Time,E))), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ s V ∧
      (∀ q ∈ V, s q=ContinuousMap.const Time q.1+q.2 • integration (f.comp (s q))) ∧
      ∀ q ∈ V, (fderiv ℝ (flowResidual f) (q,s q) ∘L .inr ℝ (E × ℝ) (C(Time,E))).IsInvertible := by
  let u : (E × ℝ) × (C(Time,E)) := ((p,0),ContinuousMap.const Time p)
  let R := flowResidual f
  let L := fun v : (E × ℝ) × (C(Time,E)) ↦ fderiv ℝ R v ∘L .inr ℝ (E × ℝ) (C(Time,E))
  have hr := contDiff_flowResidual f hf
  have hL : Continuous L := (hr.continuous_fderiv (by decide)).clm_comp continuous_const
  let O := L ⁻¹' {T : (C(Time,E)) →L[ℝ] (C(Time,E)) | T.IsInvertible}
  have hO : IsOpen O := ContinuousLinearEquiv.isOpen.preimage hL
  have hu : u ∈ O := by
    have hcomp := ((hr.differentiable (by decide) u).hasFDerivAt).comp u.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
    have hid : HasFDerivAt (fun Z : (C(Time,E)) ↦ flowResidual f (u.1,Z)) (ContinuousLinearMap.id ℝ (C(Time,E))) u.2 := by
      simpa [flowResidual,u] using (hasFDerivAt_id u.2).sub_const (ContinuousMap.const Time p)
    have he : L u=ContinuousLinearMap.id ℝ (C(Time,E)) := hcomp.unique hid
    change (L u).IsInvertible
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ (C(Time,E)),rfl⟩
  obtain ⟨V,D,s,hV,hD,huD,hs,hsol,hgraph⟩ := smooth_implicit_patch hO hr.contDiffOn
    (fun v hv ↦ (show (L v).IsInvertible from hv)) hu
  have hpV := (hgraph u huD).1
  have hsu : s (p,0)=ContinuousMap.const Time p := (hgraph u huD).2 rfl
  have hR₀ : R u=0 := by simp [R,u,flowResidual]
  let V' := V ∩ (fun q ↦ (q,s q)) ⁻¹' O
  have hV' : IsOpen V' := (continuousOn_id.prodMk hs.continuousOn).isOpen_inter_preimage hV hO
  refine ⟨V',s,hV',⟨hpV,by change ((p,0),s (p,0)) ∈ O; rwa [hsu]⟩,hs.mono inter_subset_left,?_,fun q hq ↦ hq.2⟩
  intro q hq
  have he := (hsol q hq.1).trans hR₀
  change s q-ContinuousMap.const Time q.1-q.2 • integration (f.comp (s q))=0 at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem smooth_autonomous_unique {F : E → E} (hF : ContDiff ℝ 1 F) {a b : ℝ → E}
    (ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a (F (a r)) r)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (F (b r)) r) (h₀ : a 0=b 0) :
    EqOn a b (Icc (0:ℝ) 1) := by
  have hca := HasDerivAt.continuousOn ha
  have hcb := HasDerivAt.continuousOn hb
  let S := a '' Icc (0:ℝ) 1 ∪ b '' Icc (0:ℝ) 1
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hca).union (isCompact_Icc.image_of_continuousOn hcb)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ S) (fun _ _ ↦ hK) hca
    (fun r hr ↦ (ha r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inl (mem_image_of_mem a (Ico_subset_Icc_self hr))) hcb
    (fun r hr ↦ (hb r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inr (mem_image_of_mem b (Ico_subset_Icc_self hr))) h₀

def flowCurve (f : C(E,E)) (y : E) (τ : ℝ) (Z : (C(Time,E))) (r : ℝ) : E := y+τ • primitive (f.comp Z) r

theorem flowCurve_at {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) (r : Time) : flowCurve f y τ Z r=Z r := by
  exact (congrArg (fun curve : C(Time,E) ↦ curve r) hZ).symm

theorem flowCurve_derivative {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (flowCurve f y τ Z) (τ • f (flowCurve f y τ Z r)) r := by
  have h := ((hasDerivAt_primitive (f.comp Z) r).fun_const_smul τ).const_add y
  rw [extend_mem _ hr] at h
  have hv : flowCurve f y τ Z r=Z ⟨r,hr⟩ := flowCurve_at hZ (⟨r,hr⟩ : Time)
  rw [hv]
  exact h

theorem flowCurve_scale (f : C(E,E)) (hf : ContDiff ℝ 1 (f : E → E)) {y : E} {τ k : ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) {Z Z' : (C(Time,E))} (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z))
    (hZ' : Z'=ContinuousMap.const Time y+(k*τ) • integration (f.comp Z')) :
    Z' (⟨1,by simp⟩ : Time)=flowCurve f y τ Z k := by
  let a := flowCurve f y (k*τ) Z'
  let b := fun r ↦ flowCurve f y τ Z (k*r)
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt b ((k*τ) • f (b r)) r := by
    have hm : k*r ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_right hk.1 hr.2).trans hk.2⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ k*s) k r := by simpa using (hasDerivAt_id r).const_mul k
    have h := (flowCurve_derivative hZ hm).scomp r hlin
    simpa [b,Function.comp_def,smul_smul] using h
  have ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a ((k*τ) • f (a r)) r := fun r hr ↦ flowCurve_derivative hZ' hr
  have h₀ : a 0=b 0 := by simp [a,b,flowCurve,primitive]
  have he := smooth_autonomous_unique (hf.const_smul (k*τ)) ha hb h₀ (x := 1) (by simp)
  simpa only [a,b,mul_one,flowCurve_at hZ' (⟨1,by simp⟩ : Time)] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_autonomous_flow (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨V,s,hV,hp,hs,hsol,_⟩ := smooth_flow_paths f hf p
  let one : Time := ⟨1,by simp⟩
  let L : (C(Time,E)) →L[ℝ] E := ContinuousMap.evalCLM ℝ one
  let Φ := fun q ↦ L (s q)
  have hph : ContDiffOn ℝ ∞ Φ V := L.contDiff.comp_contDiffOn hs
  have hs₀ (y : E) (hy : (y,0) ∈ V) : s (y,0)=ContinuousMap.const Time y := by simpa using hsol (y,0) hy
  have h₀ (y : E) (hy : (y,0) ∈ V) : Φ (y,0)=y := by change s (y,0) one=y; rw [hs₀ y hy]; rfl
  refine ⟨V,Φ,hV,hp,hph,h₀,?_⟩
  rintro ⟨y,τ⟩ hq
  let g := fun r ↦ Φ (y,r)
  have hline : ContDiff ℝ ∞ (fun r : ℝ ↦ (y,r)) := contDiff_const.prodMk contDiff_id
  have hsc : ContDiffAt ℝ ∞ (fun r ↦ s (y,r)) τ :=
    (hs.contDiffAt (hV.mem_nhds hq)).comp τ hline.contDiffAt
  have hgc : ContDiffAt ℝ ∞ g τ := L.contDiff.contDiffAt.comp τ hsc
  change HasDerivAt g (f (g τ)) τ
  by_cases ht : τ=0
  · subst τ
    let A := fun r ↦ L (integration (f.comp (s (y,r))))
    have hA : ContDiffAt ℝ ∞ A 0 := L.contDiff.contDiffAt.comp 0 ((integration (E := E)).contDiff.contDiffAt.comp 0
      ((postcomp_contDiff f hf).contDiffAt.comp 0 hsc))
    have he : g =ᶠ[𝓝 0] fun r ↦ y+r • A r := by
      filter_upwards [hline.continuous.continuousAt (hV.mem_nhds hq)] with r hr
      exact congrArg (fun a : (C(Time,E)) ↦ a one) (hsol (y,r) hr)
    have hpA : A 0=f y := by
      change primitive (f.comp (s (y,0))) 1=f y
      rw [hs₀ y hq]
      simp [primitive,extend]
    have h := (((hasDerivAt_id (0:ℝ)).smul (hA.differentiableAt (by decide)).hasDerivAt).const_add y)
    have hg₀ : g 0=y := h₀ y hq
    rw [hg₀]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [hpA,Function.id_def] using h
  · have h₁ : ContDiff ℝ 1 (f : E → E) := hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
    have hg := (hgc.differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r*τ) τ 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const τ
    have hd : HasDerivAt g (deriv g τ) (1*τ) := by simpa using hg
    have hleft := hd.scomp 1 hlin
    have hj : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hnear : ∀ᶠ r in 𝓝 (1:ℝ), (y,r*τ) ∈ V := by
      have hc : Continuous (fun r : ℝ ↦ (y,r*τ)) := continuous_const.prodMk (continuous_id.mul continuous_const)
      apply hc.continuousAt (hV.mem_nhds _)
      simpa using hq
    have heq : (fun r ↦ g (r*τ)) =ᶠ[𝓝[Icc (0:ℝ) 1] 1] flowCurve f y τ (s (y,τ)) := by
      filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with r hr hv
      exact flowCurve_scale f h₁ hr (hsol (y,τ) hq) (hsol (y,r*τ) hv)
    have hcurve := flowCurve_derivative (hsol (y,τ) hq) hj
    have hat : flowCurve f y τ (s (y,τ)) 1=g τ := flowCurve_at (hsol _ hq) one
    rw [hat] at hcurve
    have hright := hcurve.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq hj
    have huniq := uniqueDiffOn_Icc_zero_one 1 hj
    have hv := (hleft.hasDerivWithinAt.derivWithin huniq).symm.trans (hright.derivWithin huniq)
    have hd' : deriv g τ=f (g τ) := by
      simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using congrArg (fun v : E ↦ τ⁻¹ • v) hv
    rwa [hd'] at hg

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem smooth_local_flow {W : Set E} (hW : IsOpen W) {f : E → E} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      MapsTo Φ V W ∧ (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨g,hg,heq⟩ := local_smooth_representative hW hf hp
  obtain ⟨U,hUeq,hU,hpU⟩ := mem_nhds_iff.mp (heq.and (hW.mem_nhds hp))
  obtain ⟨V,Φ,hV,hpV,hs,h₀,hd⟩ := smooth_autonomous_flow (⟨g,hg.continuous⟩ : C(E,E)) hg p
  let D := V ∩ Φ ⁻¹' U
  have hD : IsOpen D := hs.continuousOn.isOpen_inter_preimage hV hU
  refine ⟨D,Φ,hD,⟨hpV,by change Φ (p,0) ∈ U; rwa [h₀ p hpV]⟩,hs.mono inter_subset_left,
    fun q hq ↦ (hUeq hq.2).2,fun y hy ↦ h₀ y hy.1,?_⟩
  intro q hq
  rw [← (hUeq hq.2).1]
  exact hd q hq.1

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}
abbrev AxisPhase (d : ℕ) := (Space d × Space d) × ℝ

def criticalPhaseDomain (Ω : Set (Space d)) : Set (AxisPhase d) := {v | v.1.1 ∈ Ω ∧ v.2≠0}
def criticalPhaseVector (C : (Space d) → (Cubic d)) (v : (AxisPhase d)) : (AxisPhase d) := ((v.1.2,liftStep v.2 (fderiv ℝ C v.1.1) v.1.2),0)

theorem isOpen_criticalPhaseDomain {Ω : Set (Space d)} (hΩ : IsOpen Ω) : IsOpen (criticalPhaseDomain Ω) :=
  (hΩ.preimage (continuous_fst.comp continuous_fst)).inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)

theorem smooth_criticalPhaseVector {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (criticalPhaseVector C) (criticalPhaseDomain Ω) := by
  let D := criticalPhaseDomain Ω
  have hx : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ v.1.1) D := (contDiff_fst.comp contDiff_fst).contDiffOn
  have he : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ v.1.2) D := (contDiff_snd.comp contDiff_fst).contDiffOn
  have hm : MapsTo (fun v : (AxisPhase d) ↦ v.1.1) D Ω := fun _ hv ↦ hv.1
  have hJ : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ fderiv ℝ C v.1.1) D := (hc.fderiv_of_isOpen hΩ (by simp)).comp hx hm
  have hj := hJ.clm_apply he
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hB : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ inc (fderiv ℝ C v.1.1 v.1.2)) D := hinc.comp_contDiffOn hj
  have hden : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ (2*v.2)⁻¹) D :=
    (contDiffOn_const.mul contDiffOn_snd).inv (fun v hv ↦ mul_ne_zero (by norm_num) hv.2)
  exact (he.prodMk (hden.smul ((hB.clm_apply he).clm_apply he))).prodMk contDiffOn_const

theorem hasDerivAt_first_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt s h

theorem hasDerivAt_second_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt s h

theorem critical_phase_invariants {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ ∞ C Ω)
    (hQ : QuarticOn Ω C) {γ : ℝ → (AxisPhase d)} {b : ℝ} (hγ : MapsTo γ (Icc 0 b) (criticalPhaseDomain Ω))
    (hd : ∀ s ∈ Icc 0 b, HasDerivAt γ (criticalPhaseVector C (γ s)) s)
    (ha : (γ 0).2≠0) (hu : ‖(γ 0).1.2‖=1)
    (hcrit : K (C (γ 0).1.1) (γ 0).1.2 (γ 0).1.2=(γ 0).2 • (γ 0).1.2) :
    ∀ s ∈ Icc 0 b, (γ s).2=(γ 0).2 ∧ ‖(γ s).1.2‖=1 ∧
      K (C (γ s).1.1) (γ s).1.2 (γ s).1.2=(γ 0).2 • (γ s).1.2 := by
  let x := fun s ↦ (γ s).1.1
  let e := fun s ↦ (γ s).1.2
  let a := (γ 0).2
  have hda (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt (fun u ↦ (γ u).2) 0 s :=
    hasDerivAt_second_projection (hd s hs)
  have heq : ∀ s ∈ Icc 0 b, (γ s).2=a := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hda)
    (fun s hs ↦ (hda s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have hdx (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt x (e s) s :=
    hasDerivAt_first_projection (hasDerivAt_first_projection (hd s hs))
  have hde (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt e (liftStep a (fderiv ℝ C (x s)) (e s)) s := by
    rw [← heq s hs]
    exact hasDerivAt_second_projection (hasDerivAt_first_projection (hd s hs))
  have hdom : MapsTo x (Icc 0 b) Ω := fun s hs ↦ (hγ hs).1
  have hcr := critical_lift_preserves hΩ hc (fun x hx w ↦ hQ hx w) ha x e hdom hdx hde hcrit
  have hsp := critical_lift_speed ha (fun s ↦ C (x s)) (fun s ↦ fderiv ℝ C (x s)) e hcr
    (fun s hs ↦ hQ (hdom hs) (e s)) hde
  exact fun s hs ↦ ⟨heq s hs,(hsp s hs).trans hu,hcr s hs⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def transverseLinear (v : E) : E →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.id ℝ E-(innerSL ℝ v).smulRight v).prod (innerSL ℝ v)

def transverseCoordinates (p v y : E) : E × ℝ := (p,0)+transverseLinear v (y-p)

@[simp] theorem transverseCoordinates_center (p v : E) : transverseCoordinates p v p=(p,0) := by
  simp [transverseCoordinates]

theorem transverseLinear_axis {v : E} (hv : ‖v‖=1) : transverseLinear v v=(0,1) := by
  ext <;> simp [transverseLinear,hv]

theorem hasFDerivAt_transverseCoordinates (p v y : E) :
    HasFDerivAt (transverseCoordinates p v) (transverseLinear v) y := by
  have h := ((transverseLinear v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)).const_add (p,0)
  change HasFDerivAt (fun x ↦ (p,0)+transverseLinear v (x-p)) (transverseLinear v) y
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h

theorem contDiff_transverseCoordinates (p v : E) : ContDiff ℝ ∞ (transverseCoordinates p v) :=
  contDiff_const.add ((transverseLinear v).contDiff.comp (contDiff_id.sub contDiff_const))

theorem fderiv_time_direction {Z : E × ℝ → F} {q : E × ℝ} (hZ : DifferentiableAt ℝ Z q)
    {b : F} (ht : HasDerivAt (fun t ↦ Z (q.1,t)) b q.2) : fderiv ℝ Z q (0,1)=b := by
  have hline : HasDerivAt (fun t : ℝ ↦ (q.1,t)) (0,1) q.2 := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hZ.hasFDerivAt.comp_hasDerivAt q.2 hline).unique ht

theorem transverse_axial_derivative {p v y : E} (hv : ‖v‖=1) {Z : E × ℝ → F}
    (hZ : DifferentiableAt ℝ Z (transverseCoordinates p v y)) {b : F}
    (ht : HasDerivAt (fun t ↦ Z ((transverseCoordinates p v y).1,t)) b (transverseCoordinates p v y).2) :
    fderiv ℝ (Z ∘ transverseCoordinates p v) y v=b := by
  rw [(hZ.hasFDerivAt.comp y (hasFDerivAt_transverseCoordinates p v y)).fderiv,
    ContinuousLinearMap.comp_apply,transverseLinear_axis hv]
  exact fderiv_time_direction hZ ht

theorem transverse_initial_derivative {p v : E} {Z : E × ℝ → E} (hZ : DifferentiableAt ℝ Z (p,0))
    (hinit : ∀ᶠ y in 𝓝 p, Z (y,0)=y) (ht : HasDerivAt (fun t ↦ Z (p,t)) v 0) :
    fderiv ℝ (Z ∘ transverseCoordinates p v) p=ContinuousLinearMap.id ℝ E := by
  let L := fderiv ℝ Z (p,0)
  have hcomp := hZ.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
  have hid : HasFDerivAt (fun y ↦ Z (y,0)) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq hinit
  have hl : L ∘L .inl ℝ E ℝ=ContinuousLinearMap.id ℝ E := hcomp.unique hid
  have hleft (w : E) : L (w,0)=w := congrArg (fun A : E →L[ℝ] E ↦ A w) hl
  have htime : L (0,1)=v := fderiv_time_direction hZ ht
  have hz : HasFDerivAt Z L (transverseCoordinates p v p) := by simpa only [transverseCoordinates_center] using hZ.hasFDerivAt
  rw [(hz.comp p (hasFDerivAt_transverseCoordinates p v p)).fderiv]
  ext w
  change L (transverseLinear v w)=w
  let t := ⟪v,w⟫_ℝ
  have hsplit : transverseLinear v w=(w-t • v,0)+t • ((0,1) : E × ℝ) := by
    ext <;> simp [transverseLinear,t]
  rw [hsplit,map_add,map_smul,hleft,htime,sub_add_cancel]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def smoothCoefficients (W : Set X) : Subring (X → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f W}
  add_mem' := fun hf hg ↦ ContDiffOn.add hf hg
  zero_mem' := contDiffOn_const
  neg_mem' := fun hf ↦ ContDiffOn.neg hf
  mul_mem' := fun hf hg ↦ ContDiffOn.mul hf hg
  one_mem' := contDiffOn_const

abbrev SmoothCoefficient (W : Set X) : Type _ := smoothCoefficients W

namespace SmoothPolynomial
variable {W : Set X} {n : ℕ}

def evaluateCoefficient (x : X) : (SmoothCoefficient W) →+* ℝ :=
  (Pi.evalRingHom (fun _ : X ↦ ℝ) x).comp (smoothCoefficients W).subtype

def specialize (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) : MvPolynomial (Fin n) ℝ := MvPolynomial.map (evaluateCoefficient x) f

@[simp] theorem specialize_coeff (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) (j : Fin n →₀ ℕ) :
    (specialize f x).coeff j = (f.coeff j).val x := MvPolynomial.coeff_map _ _ _

theorem smooth_coeff (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (j : Fin n →₀ ℕ) :
    ContDiffOn ℝ ∞ (fun x ↦ (specialize f x).coeff j) W := by
  simp only [specialize_coeff]
  exact (f.coeff j).property

@[simp] theorem specialize_pow (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) (k : ℕ) :
    specialize (f^k) x=(specialize f x)^k := map_pow _ _ _

@[simp] theorem specialize_mul (f g : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) :
    specialize (f*g) x=specialize f x*specialize g x := map_mul _ _ _

@[simp] theorem specialize_monomial (a : Fin n →₀ ℕ) (s : (SmoothCoefficient W)) (x : X) :
    specialize (MvPolynomial.monomial a s) x = MvPolynomial.monomial a (s.val x) := by
  simp [specialize,evaluateCoefficient]

@[simp] theorem specialize_pderiv (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (i : Fin n) (x : X) :
    specialize (MvPolynomial.pderiv i f) x=MvPolynomial.pderiv i (specialize f x) := by
  exact MvPolynomial.pderiv_map.symm

end SmoothPolynomial
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem contDiffOn_cubic_entry {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (u v w : (Space d)) :
    ContDiffOn ℝ ∞ (fun p ↦ ⟪K (C p) u v,w⟫_ℝ) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) W := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hc
  exact ((hi.clm_apply contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

def cubicCoordinate {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (i j k : Fin d) :
    SmoothCoefficient W := ⟨_,contDiffOn_cubic_entry hc ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) k)⟩

theorem expand_cubic (c : (Cubic d)) (v : (Space d)) :
    ⟪K c v v,v⟫_ℝ = ∑ i, ∑ j, ∑ k, ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ * v i * v j * v k := by
  have hv : ∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i=v := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have flip (i j k : Fin d) : ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by
    rw [K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),K_selfAdjoint,real_inner_comm,K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) i)]
  calc
    _ = ⟪K c (∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i) (∑ j, v j • (EuclideanSpace.basisFun (Fin d) ℝ) j),∑ k, v k • (EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by rw [hv]
    _ = _ := by
      simp only [K,map_sum,map_smul,sum_apply,smul_apply,
        sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
      simp only [mul_comm,mul_left_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [show ⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ from flip i j k]

def sphericalLagrangian {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) :
    MvPolynomial (Fin (d+1)) (SmoothCoefficient W) :=
  (∑ i, ∑ j, ∑ k, MvPolynomial.C (cubicCoordinate hc i j k) *
    MvPolynomial.X i.succ * MvPolynomial.X j.succ * MvPolynomial.X k.succ) -
  MvPolynomial.X 0 * ((∑ i : Fin d, MvPolynomial.X i.succ ^ 2)-1)

def sphericalCoordinates (z : Fin (d+1) → ℝ) : (Space d) := WithLp.toLp 2 (fun i ↦ z i.succ)

theorem eval_sphericalLagrangian {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (p : (Space d))
    (z : Fin (d+1) → ℝ) :
    MvPolynomial.eval z (specialize (sphericalLagrangian hc) p) =
    ⟪K (C p) (sphericalCoordinates z) (sphericalCoordinates z),sphericalCoordinates z⟫_ℝ -
      z 0*(‖sphericalCoordinates z‖^2-1) := by
  rw [expand_cubic,EuclideanSpace.real_norm_sq_eq]
  simp [sphericalLagrangian,specialize,cubicCoordinate,evaluateCoefficient,sphericalCoordinates]

end EuclideanMidpointRigidity

end
end

section

open Set Topology
namespace EuclideanMidpointRigidity

theorem exists_subpatch_of_locallyClosed_cover {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {W : Set X} (hW : IsOpen W) (hn : W.Nonempty)
    (T : ι → Set X) (hT : ∀ i, IsLocallyClosed (T i)) (hcover : W ⊆ ⋃ i, T i) :
    ∃ (i : ι) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ V ⊆ T i := by
  let _ : BaireSpace W := hW.baireSpace
  let _ : Nonempty W := hn.to_subtype
  let F := fun i ↦ ((↑) : W → X) ⁻¹' closure (T i)
  have hF (i : ι) : IsClosed (F i) := isClosed_closure.preimage continuous_subtype_val
  have hc : ⋃ i, F i=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨i,subset_closure hi⟩
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed hF hc
  let U := ((↑) : W → X) '' interior (F i)
  have hU : IsOpen U := hW.isOpenMap_subtype_val _ isOpen_interior
  have hUW : U ⊆ W := by rintro x ⟨w,_,rfl⟩; exact w.property
  have hUF : U ⊆ closure (T i) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (show w ∈ F i from interior_subset hw)
  obtain ⟨x,hx⟩ := hi.image ((↑) : W → X)
  obtain ⟨y,hy,ht⟩ := mem_closure_iff.mp (hUF hx) U hU hx
  refine ⟨i,U ∩ coborder (T i),hU.inter (hT i).isOpen_coborder,
    ⟨y,hy,subset_coborder ht⟩,fun _ h ↦ hUW h.1,?_⟩
  intro w hw
  by_contra hn
  exact hw.2 ⟨hUF hw.1, hn⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Polynomial
open scoped ContDiff
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

def fiber (P : Polynomial (SmoothCoefficient W)) (x : E) : Polynomial ℝ := P.map (evaluateCoefficient x)

theorem smooth_fiber_eval (P : Polynomial (SmoothCoefficient W)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ (fiber P q.1).eval q.2) (W ×ˢ univ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [fiber,Polynomial.map_add,Polynomial.eval_add] using hP.add hQ
  | monomial j a =>
    simp only [fiber,Polynomial.map_monomial,Polynomial.eval_monomial]
    have proj : MapsTo (Prod.fst : E × ℝ → E) (W ×ˢ univ) W := fun _ h ↦ h.1
    exact (a.property.comp contDiffOn_fst proj).mul (contDiffOn_snd.pow j)

theorem continuous_shifted_coeff (P : Polynomial (SmoothCoefficient W)) {a : E → ℝ} (ha : ContinuousOn a W) (j : ℕ) :
    ContinuousOn (fun x ↦ (Polynomial.taylor (a x) (fiber P x)).coeff j) W := by
  have h := (smooth_fiber_eval (Polynomial.hasseDeriv j P)).continuousOn.comp
    (continuousOn_id.prodMk ha) (fun x hx ↦ show (x,a x) ∈ W ×ˢ univ from ⟨hx,trivial⟩)
  have hmap (x : E) : Polynomial.hasseDeriv j (P.map (evaluateCoefficient x)) =
      (Polynomial.hasseDeriv j P).map (evaluateCoefficient x) := by
    ext n
    simp [Polynomial.hasseDeriv_coeff]
  simpa only [fiber,Polynomial.taylor_coeff,hmap,Function.comp_def,id_eq] using h

def monicEquation {N : ℕ} (c : Fin N → (SmoothCoefficient W)) : Polynomial (SmoothCoefficient W) :=
  X^N-∑ j : Fin N, Polynomial.monomial (j:ℕ) (c j)

theorem monicEquation_fiber_ne_zero {N : ℕ} (c : Fin N → (SmoothCoefficient W)) (x : E) :
    fiber (monicEquation c) x≠0 := by
  intro he
  have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff N) he
  have hz (i : Fin N) : (i : ℕ)≠N := Nat.ne_of_lt i.isLt
  simp [fiber,monicEquation,Polynomial.coeff_monomial,hz] at h

theorem eval_monicEquation {N : ℕ} (c : Fin N → (SmoothCoefficient W)) (x : E) (t : ℝ) :
    (fiber (monicEquation c) x).eval t=t^N-∑ j, (c j).val x*t^(j:ℕ) := by
  simp [fiber,monicEquation,evaluateCoefficient,Polynomial.map_sum,Polynomial.eval_finsetSum]

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
variable {W : Set E}

structure ScalarChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen_domain : IsOpen domain
  val : E → ℝ
  smooth : ContDiffOn ℝ ∞ val domain

private theorem scalar_invertible {a : ℝ} (ha : a≠0) : (ContinuousLinearMap.toSpanSingleton ℝ a).IsInvertible := by
  let f := ContinuousLinearMap.toSpanSingleton ℝ a
  have hb : Function.Bijective f.toLinearMap := by
    constructor
    · intro x y h
      change x*a=y*a at h
      exact mul_right_cancel₀ ha h
    · intro y
      exact ⟨y/a,by change y/a*a=y; field_simp⟩
  refine ⟨(LinearEquiv.ofBijective f.toLinearMap hb).toContinuousLinearEquiv,?_⟩
  ext
  rfl

theorem countable_simple_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, ∀ z : ℝ,
      (fiber P x).eval z=0 → (fiber P x).derivative.eval z≠0 →
      ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  let f := fun v : E × ℝ ↦ (fiber P v.1).eval v.2
  let df := fun v : E × ℝ ↦ (fiber P v.1).derivative.eval v.2
  let O := (W ×ˢ (univ : Set ℝ)) ∩ df ⁻¹' ({0}ᶜ : Set ℝ)
  have hdf : ContinuousOn df (W ×ˢ univ) := by
    simpa only [df,fiber,Polynomial.derivative_map] using (smooth_fiber_eval P.derivative).continuousOn
  have hO : IsOpen O := hdf.isOpen_inter_preimage (hW.prod isOpen_univ) isClosed_singleton.isOpen_compl
  have hf : ContDiffOn ℝ ∞ f O := (smooth_fiber_eval P).mono inter_subset_left
  have hinv (v : E × ℝ) (hv : v ∈ O) : (fderiv ℝ f v ∘L .inr ℝ E ℝ).IsInvertible := by
    have hl := ((hf.contDiffAt (hO.mem_nhds hv)).differentiableAt (by decide)).hasFDerivAt
    have hcomp := hl.comp v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((fiber P v.1).hasDerivAt v.2).hasFDerivAt
    have he : (fderiv ℝ f v ∘L .inr ℝ E ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (df v) := hcomp.unique hd
    rw [he]
    exact scalar_invertible hv.2
  let T := {v : E × ℝ | v ∈ O ∧ f v=0}
  have charts (v : T) : ∃ (D : Set (E × ℝ)) (s : ScalarChart E), IsOpen D ∧ v.val ∈ D ∧
      ∀ y ∈ D, y.1 ∈ s.domain ∧ (f y=0 → s.val y.1=y.2) := by
    obtain ⟨V,D,s,hV,hD,hvD,hs,_,hgraph⟩ := smooth_implicit_patch hO hf hinv v.property.1
    refine ⟨D,⟨V,hV,s,hs⟩,hD,hvD,?_⟩
    intro y hy
    exact ⟨(hgraph y hy).1,fun h ↦ (hgraph y hy).2 (h.trans v.property.2.symm)⟩
  choose D s hD hbase hgraph using charts
  obtain ⟨I,hI,he⟩ := eq_open_union_countable D hD
  refine ⟨s '' I,hI.image s,?_⟩
  intro x hx z hz hd
  have hT : (x,z) ∈ T := ⟨⟨⟨hx,trivial⟩,hd⟩,hz⟩
  have hmem : (x,z) ∈ ⋃ i ∈ I, D i := he ▸ mem_iUnion.mpr ⟨⟨(x,z),hT⟩,hbase _⟩
  obtain ⟨i,hmem⟩ := mem_iUnion.mp hmem
  obtain ⟨hi,hy⟩ := mem_iUnion.mp hmem
  exact ⟨s i,mem_image_of_mem s hi,(hgraph i _ hy).1,(hgraph i _ hy).2 hz⟩

private theorem exists_simple_derived_root {P : Polynomial ℝ} (hP : P≠0) {z : ℝ} (hz : P.eval z=0) :
    ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z=0 ∧
      ((Polynomial.derivative^[j]) P).derivative.eval z≠0 := by
  classical
  have hex : ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z≠0 := by
    refine ⟨P.natDegree,?_⟩
    rw [← Polynomial.factorial_smul_hasseDeriv,LinearMap.smul_apply,Polynomial.hasseDeriv_natDegree_eq_C]
    simp [Polynomial.leadingCoeff_ne_zero.mpr hP,Nat.factorial_ne_zero]
  have hn := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he,Function.iterate_zero_apply] at hn
    exact hn hz
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j,?_,?_⟩
  · by_contra h
    exact Nat.find_min hex (by omega : j< Nat.find hex) h
  · simpa only [hj,Function.iterate_succ_apply'] using hn

theorem countable_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, fiber P x≠0 → ∀ z : ℝ,
      (fiber P x).eval z=0 → ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  choose S hS hcover using fun j : ℕ ↦ countable_simple_root_charts ((Polynomial.derivative^[j]) P) hW
  refine ⟨⋃ j, S j,countable_iUnion hS,?_⟩
  intro x hx hP z hz
  obtain ⟨j,h₀,h₁⟩ := exists_simple_derived_root hP hz
  have he : fiber ((Polynomial.derivative^[j]) P) x=(Polynomial.derivative^[j]) (fiber P x) :=
    (Polynomial.iterate_derivative_map P (evaluateCoefficient x) j).symm
  obtain ⟨s,hs,hxD,hv⟩ := hcover j x hx z (he ▸ h₀) (he ▸ h₁)
  exact ⟨s,mem_iUnion.mpr ⟨j,hs⟩,hxD,hv⟩

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def radialObjective (c : (Cubic d)) (z : (Space d)) : ℝ := directionProfile z c-‖z‖^4

theorem directionProfile_smul (c : (Cubic d)) (s : ℝ) (e : (Space d)) :
    directionProfile (s • e) c=s^3*directionProfile e c := by
  simp only [directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem directionProfile_le_radial (c : (Cubic d)) (v : (Space d)) :
    directionProfile v c ≤ amplitude c*‖v‖^3 := by
  have h := cubic_diagonal_norm_bound c (amplitude c) (amplitude_nonneg c) (by
    intro w hw
    rw [← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hw]) c) v
  rw [directionProfile_apply]
  calc
    _ ≤ ‖K c v v‖*‖v‖ := real_inner_le_norm _ _
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

theorem continuous_radialObjective (c : (Cubic d)) : Continuous (radialObjective c) :=
  (continuous_directionProfile.comp (Continuous.prodMk_right c)).sub (continuous_norm.pow _)

theorem normalized_radial_max {c : (Cubic d)} (ha : 0< amplitude c) {z : (Space d)}
    (hm : ∀ v, radialObjective c v ≤ radialObjective c z) :
    z≠0 ∧ ‖‖z‖⁻¹ • z‖=1 ∧ directionProfile (‖z‖⁻¹ • z) c=amplitude c := by
  obtain ⟨e,hu,he⟩ := exists_unit_max_of_pos ha
  have hs (r : ℝ) (hr : 0≤ r) :
      radialObjective c (r • e)=r^3*amplitude c-r^4 := by
    simp [radialObjective,directionProfile_smul,he,norm_smul,abs_of_nonneg hr,hu]
  have h₀ : z≠0 := by
    rintro rfl
    have h := hm ((amplitude c / 2) • e)
    rw [hs _ (by positivity)] at h
    have hz : radialObjective c 0=0 := by simp [radialObjective,directionProfile_apply,K]
    rw [hz] at h
    nlinarith only [h,pow_pos ha 4]
  have hn := norm_pos_iff.mpr h₀
  have hu' : ‖‖z‖⁻¹ • z‖=1 := by simp [norm_smul,hn.ne']
  refine ⟨h₀,hu',?_⟩
  have h := hm (‖z‖ • e)
  rw [hs _ hn.le] at h
  have he' : directionProfile z c=amplitude c*‖z‖^3 := by
    apply le_antisymm (directionProfile_le_radial c z)
    dsimp only [radialObjective] at h
    rw [mul_comm (amplitude c)]
    linarith only [h]
  rw [directionProfile_smul,he']
  field_simp

theorem radial_perturbation_limit (c : (Cubic d)) (L : (Space d) → ℝ) (hL : Continuous L)
    (hpos : ∀ z, 0≤ L z) (hzero : L 0=0) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j v, radialObjective c v-t j*L v ≤ radialObjective c (z j)-t j*L (z j)) ∧
      ∀ v, radialObjective c v ≤ radialObjective c w := by
  let s : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0< s j := by dsimp [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := closedBall (0:(Space d)) (amplitude c+1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have h₀ : (0:(Space d)) ∈ B := mem_closedBall_self (by linarith [amplitude_nonneg c])
  let P := fun j z ↦ radialObjective c z-s j*L z
  have hex (j : ℕ) : ∃ z ∈ B, ∀ v, P j v ≤ P j z := by
    have hc : Continuous (P j) := (continuous_radialObjective c).sub (continuous_const.mul hL)
    obtain ⟨z,hz,hm⟩ := hB.exists_isMaxOn ⟨0,h₀⟩ hc.continuousOn
    refine ⟨z,hz,fun v ↦ ?_⟩
    by_cases hv : v ∈ B
    · exact isMaxOn_iff.mp hm v hv
    · apply le_trans _ (isMaxOn_iff.mp hm 0 h₀)
      have hnorm : amplitude c+1<‖v‖ := by simpa [B,mem_closedBall,dist_zero_right] using hv
      have hdiff : 0≤‖v‖-amplitude c := by linarith
      have hpow : 0≤‖v‖^3 := by positivity
      have hpr := directionProfile_le_radial c v
      have hz₀ : P j 0=0 := by simp [P,radialObjective,directionProfile_apply,K,hzero]
      rw [hz₀]
      dsimp only [P,radialObjective]
      nlinarith only [mul_nonneg hdiff hpow,hpr,mul_nonneg (hs j).le (hpos v)]
  choose u hu hmax using hex
  obtain ⟨w,_,φ,hφ,hlim⟩ := hB.tendsto_subseq hu
  have ht := hst.comp hφ.tendsto_atTop
  refine ⟨w,s ∘ φ,u ∘ φ,ht,fun j ↦ hs _,hlim,fun j v ↦ hmax _ _,?_⟩
  intro v
  have hleft := (tendsto_const_nhds (x := radialObjective c v)).sub (ht.mul_const (L v))
  have hright := ((continuous_radialObjective c).continuousAt.tendsto.comp hlim).sub
    (ht.mul (hL.continuousAt.tendsto.comp hlim))
  simpa only [zero_mul,sub_zero] using le_of_tendsto_of_tendsto' hleft hright (fun j ↦ hmax (φ j) v)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
variable {n : ℕ}

def coordinateStep (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (j : Fin n) : ℝ :=
  z j+t*(if j=i then 1 else 0)

@[simp] theorem coordinateStep_zero (z : Fin n → ℝ) (i : Fin n) : coordinateStep z i 0=z := by
  funext j
  simp [coordinateStep]

theorem hasDerivAt_coordinateStep (z : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t ↦ coordinateStep z i t j) (if j=i then 1 else 0) 0 := by
  simpa [coordinateStep] using (((hasDerivAt_id (0:ℝ)).mul_const (if j=i then (1:ℝ) else 0)).const_add (z j))

theorem hasDerivAt_eval_coordinate (f : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (coordinateStep z i t) f)
      (MvPolynomial.eval z (MvPolynomial.pderiv i f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add f g hf hg =>
    simpa only [map_add] using hf.fun_add hg
  | mul_X f j hf =>
    have h := hf.fun_mul (hasDerivAt_coordinateStep z i j)
    by_cases hij : j=i
    · subst j
      simpa [MvPolynomial.pderiv_mul,mul_comm,add_comm] using h
    · simpa [MvPolynomial.pderiv_mul,hij,coordinateStep,mul_comm] using h

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

def radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W) :
    MvPolynomial (Fin d) (SmoothCoefficient W) :=
  (∑ i, ∑ j, ∑ k, MvPolynomial.C (cubicCoordinate hC i j k) *
    MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) -
    (∑ i : Fin d, MvPolynomial.X i^2)^2

theorem eval_radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (z : Fin d → ℝ) :
    MvPolynomial.eval z (specialize (radialPolynomial hC) p) =
      radialObjective (C p) (WithLp.toLp 2 z) := by
  rw [radialObjective,directionProfile_apply,expand_cubic,
    show ‖(WithLp.toLp 2 z : (Space d))‖^4=(‖(WithLp.toLp 2 z : (Space d))‖^2)^2 by ring,
    EuclideanSpace.real_norm_sq_eq]
  simp [radialPolynomial,specialize,cubicCoordinate,evaluateCoefficient]

def evenPenalty (b : ℕ) (z : Fin d → ℝ) : ℝ :=
  (∑ j, z j^(2*b+2))/(2*(b:ℝ)+2)

theorem evenPenalty_nonneg (b : ℕ) (z : Fin d → ℝ) : 0≤ evenPenalty b z := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro j _
  rw [show 2*b+2=2*(b+1) by omega,pow_mul]
  positivity

theorem hasDerivAt_evenPenalty (b : ℕ) (z : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ evenPenalty b (coordinateStep z i s)) (z i^(2*b+1)) 0 := by
  have h (j : Fin d) := (hasDerivAt_coordinateStep z i j).fun_pow (2*b+2)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)).div_const (2*(b:ℝ)+2)
  change HasDerivAt (fun s ↦ (∑ j : Fin d, (coordinateStep z i s j)^(2*b+2)) /
    (2*(b:ℝ)+2)) (z i^(2*b+1)) 0
  have hden : 2*(b:ℝ)+2 ≠ 0 := by positivity
  apply hd.congr_deriv
  simp [coordinateStep_zero, mul_ite, show 2*b+2-1=2*b+1 by omega]
    <;> field_simp [hden] <;> ring

theorem critical_radial_perturbation {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) (t : ℝ) {z : (Space d)} (hm : ∀ v : (Space d),
      radialObjective (C p) v-t*evenPenalty b v.ofLp ≤ radialObjective (C p) z-t*evenPenalty b z.ofLp)
    (i : Fin d) :
    t*z i^(2*b+1)=(MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) z.ofLp := by
  let f := specialize (radialPolynomial hC) p
  let g := fun s ↦ MvPolynomial.eval (coordinateStep z.ofLp i s) f-t*evenPenalty b (coordinateStep z.ofLp i s)
  have hg : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro s
    change g s≤ g 0
    simpa only [g,f,eval_radialPolynomial,coordinateStep_zero,WithLp.toLp_ofLp] using
      hm (WithLp.toLp 2 (coordinateStep z.ofLp i s))
  have hd := (hasDerivAt_eval_coordinate f z.ofLp i).fun_sub ((hasDerivAt_evenPenalty b z.ofLp i).const_mul t)
  have he := hg.hasDerivAt_eq_zero hd
  rw [MvPolynomial.eval₂_eq_eval_map]
  change _=MvPolynomial.eval z.ofLp (specialize (MvPolynomial.pderiv i (radialPolynomial hC)) p)
  rw [specialize_pderiv]
  exact (sub_eq_zero.mp he).symm

theorem polynomial_perturbation_limit {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j i, t j*(z j i)^(2*b+1) =
        (MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) (z j).ofLp) ∧
      ∀ v, radialObjective (C p) v≤ radialObjective (C p) w := by
  let L := fun z : (Space d) ↦ evenPenalty b z.ofLp
  have hL : Continuous L := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow _
  have h₀ : L 0=0 := by simp [L,evenPenalty]
  obtain ⟨w,t,z,ht,hpos,hz,hm,hmax⟩ := radial_perturbation_limit (C p) L hL (fun z ↦ evenPenalty_nonneg b _) h₀
  exact ⟨w,t,z,ht,hpos,hz,fun j i ↦ critical_radial_perturbation hC p b (t j) (hm j) i,hmax⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

def scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R)) :
    Polynomial (Polynomial R) :=
  H.eval₂ (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))
    (Polynomial.X * Polynomial.C Polynomial.X)

theorem eval_scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R))
    (φ : R →+* ℝ) (t z : ℝ) :
    (scaledCoordinates H).eval₂ (Polynomial.eval₂RingHom φ z) t =
      H.eval₂ (Polynomial.eval₂RingHom φ t) (t*z) := by
  have hc : (Polynomial.eval₂RingHom φ z).comp Polynomial.C = φ := by ext x; simp
  induction H using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [scaledCoordinates,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | monomial k a =>
    simp [scaledCoordinates,Polynomial.eval₂_monomial,Polynomial.eval₂_map,hc,
      Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.coe_eval₂RingHom] <;> left <;> ring

theorem scaledCoordinates_has_coefficient {R : Type*} [CommRing R] {H : Polynomial (Polynomial R)}
    (hm : H.Monic) (φ : R →+* ℝ) :
    ∃ j, ((scaledCoordinates H).coeff j).map φ≠0 := by
  classical
  by_contra h
  push Not at h
  let M := H.map (Polynomial.eval₂RingHom φ (1:ℝ))
  have hM : M=0 := by
    apply Polynomial.funext
    intro z
    have hc : (scaledCoordinates H).map (Polynomial.eval₂RingHom φ z)=0 := by
      ext j
      rw [Polynomial.coeff_map,Polynomial.coeff_zero]
      change ((scaledCoordinates H).coeff j).eval₂ φ z=0
      rw [Polynomial.eval₂_eq_eval_map,h,Polynomial.eval_zero]
    have he := eval_scaledCoordinates H φ 1 z
    rw [Polynomial.eval₂_eq_eval_map,hc,Polynomial.eval_zero,one_mul] at he
    simpa [M,Polynomial.eval_map] using he.symm
  exact (hm.map (Polynomial.eval₂RingHom φ (1:ℝ))).ne_zero hM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

theorem limiting_coordinate_polynomial {H : Polynomial (Polynomial (SmoothCoefficient W))} (hm : H.Monic)
    {U : Set E} (hU : IsOpen U) (hn : U.Nonempty) (hUW : U ⊆ W) :
    ∃ (V : Set E) (q : Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, fiber q x≠0) ∧ ∀ x ∈ V, ∀ (t z : ℕ → ℝ) (w : ℝ),
        Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) → (∀ j, t j≠0) →
        (∀ j, H.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
        (fiber q x).eval w=0 := by
  classical
  let P := scaledCoordinates H
  have hex : ∃ j, ∃ x ∈ U, fiber (P.coeff j) x≠0 := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨j,hj⟩ := scaledCoordinates_has_coefficient hm (evaluateCoefficient (W := W) x)
    exact ⟨j,x,hx,hj⟩
  let r := Nat.find hex
  obtain ⟨p,hp,hr⟩ := Nat.find_spec hex
  change fiber (P.coeff r) p≠0 at hr
  have low {j : ℕ} (hj : j< r) {x : E} (hx : x ∈ U) : fiber (P.coeff j) x=0 := by
    by_contra hne
    exact Nat.find_min hex hj ⟨x,hx,hne⟩
  obtain ⟨b,hb⟩ : ∃ b, (fiber (P.coeff r) p).coeff b≠0 := by
    by_contra h
    push Not at h
    apply hr
    ext j
    exact (h j).trans (Polynomial.coeff_zero j).symm
  let F := ((P.coeff r).coeff b).val
  let V := U ∩ F ⁻¹' ({0}ᶜ : Set ℝ)
  have hV : IsOpen V := (((P.coeff r).coeff b).property.continuousOn.mono hUW).isOpen_inter_preimage
    hU isClosed_singleton.isOpen_compl
  have hcoeff (x : E) : (fiber (P.coeff r) x).coeff b=F x := Polynomial.coeff_map ..
  refine ⟨V,P.coeff r,hV,⟨p,hp,by change F p≠0; simpa only [hcoeff] using hb⟩,inter_subset_left,?_,?_⟩
  · intro x hx h
    have h₀ := congrArg (fun q : Polynomial ℝ ↦ q.coeff b) h
    exact hx.2 (by change F x=0; simpa only [hcoeff,Polynomial.coeff_zero] using h₀)
  intro x hx t z w ht hz ht₀ hroot
  let Q := fun j ↦ fiber (P.coeff j) x
  let G := fun u : ℝ × ℝ ↦ ∑ j ∈ P.support, if r≤ j then (Q j).eval u.2*u.1^(j-r) else 0
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro j _
    by_cases h : r≤ j
    · simp only [if_pos h]
      exact ((Q j).continuous.comp continuous_snd).mul (continuous_fst.pow _)
    · simp only [if_neg h]
      exact continuous_const
  have atzero : G (0,w)=(Q r).eval w := by
    dsimp only [G]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      by_cases h : r≤ j
      · have hpos : j-r≠0 := by omega
        simp [h,hpos]
      · simp [h]
    · intro h
      have he : P.coeff r=0 := Polynomial.notMem_support_iff.mp h
      simp [Q,fiber,he]
  have hdiv (j : ℕ) : G (t j,z j)=0 := by
    have he := (eval_scaledCoordinates H (evaluateCoefficient x) (t j) (z j)).trans (hroot j)
    have hf : (t j)^r*G (t j,z j)=P.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (z j)) (t j) := by
      rw [Polynomial.eval₂_eq_sum]
      change (t j)^r*(∑ k ∈ P.support, _) = ∑ k ∈ P.support, _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hk : Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)=(Q k).eval (z j) := by
        exact Polynomial.eval₂_eq_eval_map _
      change (t j)^r*(if r≤ k then (Q k).eval (z j)*(t j)^(k-r) else 0) =
        Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)*(t j)^k
      rw [hk]
      by_cases h : r≤ k
      · rw [if_pos h,show t j^k=t j^r*t j^(k-r) by rw [← pow_add,Nat.add_sub_of_le h]]
        ring
      · have hq : Q k=0 := low (lt_of_not_ge h) hx.1
        simp [h,hq]
    exact (mul_eq_zero.mp (hf.trans he)).resolve_left (pow_ne_zero _ (ht₀ j))
  have htend := hG.continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  have hlim : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 (G (0,w))) := htend
  have h₀ : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 0) := by
    simpa only [hdiv] using (show Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
  rw [← atzero]
  exact tendsto_nhds_unique hlim h₀

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set MvPolynomial
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def powerReductionIdeal (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range fun i ↦ (MvPolynomial.X i)^m-g i)

theorem finite_power_reduction (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m) :
    Module.Finite R ((MvPolynomial (Fin n) R) ⧸ powerReductionIdeal m g) := by
  classical
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let f : (MvPolynomial (Fin n) R) →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let mon := fun a : Fin n →₀ ℕ ↦ MvPolynomial.monomial a (1:R)
  let exp := fun u : Fin n → Fin m ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (u i : ℕ))
  let V : Submodule R Q := Submodule.span R (Set.range fun u ↦ f (mon (exp u)))
  have power (i : Fin n) : f (MvPolynomial.X i)^m=f (g i) := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  let deg := fun a : Fin n →₀ ℕ ↦ ∑ i, a i
  have addDeg (a b : Fin n →₀ ℕ) : deg (a+b)=deg a+deg b := by simp [deg,Finset.sum_add_distrib]
  have small (i : Fin n) {a : Fin n →₀ ℕ} (ha : a ∈ (g i).support) : deg a< m := by
    have h := MvPolynomial.le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h.trans_lt (hg i)
  have inside (a : Fin n →₀ ℕ) : f (mon a) ∈ V := by
    induction a using (measure deg).wf.induction with
    | h a ih =>
      by_cases hbox : ∀ i, a i< m
      · apply Submodule.subset_span
        refine ⟨fun i ↦ ⟨a i,hbox i⟩,?_⟩
        exact congrArg (fun b ↦ f (mon b)) (Finsupp.ext fun _ ↦ rfl)
      push Not at hbox
      obtain ⟨i,hi⟩ := hbox
      let β := a-Finsupp.single i m
      have hle : Finsupp.single i m ≤ a := by
        intro j
        by_cases hji : i=j
        · subst j; simpa using hi
        · simp [hji]
      have heq : β+Finsupp.single i m=a := tsub_add_cancel_of_le hle
      have hdeg : deg β+m=deg a := by
        rw [← heq,addDeg]
        simp [deg]
      have split : mon a=mon β*(MvPolynomial.X i)^m := by
        rw [← heq]
        simp [mon,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul]
      rw [split,map_mul,map_pow,power,← map_mul]
      have hsum : mon β*g i=∑ b ∈ (g i).support, (g i).coeff b • mon (β+b) := by
        conv_lhs => rhs; rw [(g i).as_sum]
        simp only [Finset.mul_sum,mon,MvPolynomial.monomial_mul,one_mul,
          MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
      rw [hsum,map_sum]
      apply Submodule.sum_mem
      intro b hb
      rw [map_smul]
      apply Submodule.smul_mem
      apply ih
      change deg (β+b)< deg a
      rw [addDeg,← hdeg]
      exact Nat.add_lt_add_left (small i hb) _
  have htop : V=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f p ∈ V
    have he := congrArg f p.as_sum
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro b _
    have h : MvPolynomial.monomial b (p.coeff b)=p.coeff b • mon b := by
      simp [mon,MvPolynomial.smul_monomial]
    rw [h,map_smul]
    exact V.smul_mem _ (inside b)
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

theorem monic_relation_of_power_reductions (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ Polynomial.aeval (MvPolynomial.X i) h ∈ powerReductionIdeal m g := by
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let _ : Module.Finite R Q := finite_power_reduction m g hg
  obtain ⟨h,hm,hz⟩ := IsIntegral.of_finite (R := R) (algebraMap (MvPolynomial (Fin n) R) Q (MvPolynomial.X i))
  refine ⟨h,hm,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change algebraMap (MvPolynomial (Fin n) R) Q (Polynomial.aeval (MvPolynomial.X i) h)=0
  rwa [← Polynomial.aeval_algebraMap_apply]

theorem specialized_power_relation (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ ∀ (φ : R →+* ℝ) (z : Fin n → ℝ),
      (∀ j, z j^m=(g j).eval₂ φ z) → h.eval₂ φ (z i)=0 := by
  obtain ⟨h,hm,hI⟩ := monic_relation_of_power_reductions m g hg i
  refine ⟨h,hm,?_⟩
  intro φ z hz
  let F := MvPolynomial.eval₂Hom φ z
  have hk : powerReductionIdeal m g ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_pow]
    apply sub_eq_zero.mpr
    simpa only [F,MvPolynomial.eval₂Hom_X',MvPolynomial.coe_eval₂Hom] using (hz j)
  have he := RingHom.mem_ker.mp (hk hI)
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂] at he
  have hcomp : F.comp (algebraMap R (MvPolynomial (Fin n) R))=φ := by
    ext a
    exact MvPolynomial.eval₂Hom_C φ z a
  simpa only [hcomp,F,MvPolynomial.eval₂Hom_X'] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def scaledRightSide (k : ℕ) (g : (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) (Polynomial R) :=
  ∑ a ∈ g.support, MvPolynomial.monomial a
    (Polynomial.C (g.coeff a)*Polynomial.X^(k-∑ i, a i))

theorem scaledRightSide_degree {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) :
    (scaledRightSide k g).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans ((MvPolynomial.le_totalDegree ha).trans hg)

theorem eval_scaledRightSide {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) (φ : R →+* ℝ)
    (t : ℝ) (z : Fin n → ℝ) :
    (scaledRightSide k g).eval₂ (Polynomial.eval₂RingHom φ t) (fun i ↦ t*z i) =
      t^k*g.eval₂ φ z := by
  classical
  rw [MvPolynomial.eval₂_eq' φ z g,Finset.mul_sum]
  change MvPolynomial.eval₂Hom _ _ (∑ a ∈ g.support, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hdeg := (MvPolynomial.le_totalDegree ha).trans hg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have ht : t^(k-∑ i, a i)*t^(∑ i, a i)=t^k := by rw [← pow_add,Nat.sub_add_cancel hdeg]
  linear_combination (φ (g.coeff a)*(∏ i, z i ^ a i))*ht

theorem regularized_coordinate_relation (k : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree ≤ k)
    (i : Fin n) : ∃ h : Polynomial (Polynomial R), h.Monic ∧ ∀ (φ : R →+* ℝ) (t : ℝ) (z : Fin n → ℝ),
      (∀ j, t*z j^(k+1)=(g j).eval₂ φ z) → h.eval₂ (Polynomial.eval₂RingHom φ t) (t*z i)=0 := by
  obtain ⟨h,hm,he⟩ := specialized_power_relation (k+1) (fun j ↦ scaledRightSide k (g j))
    (fun j ↦ Nat.lt_succ_of_le (scaledRightSide_degree (hg j))) i
  refine ⟨h,hm,?_⟩
  intro φ t z hz
  apply he (Polynomial.eval₂RingHom φ t) (fun j ↦ t*z j)
  intro j
  rw [eval_scaledRightSide (hg j),← hz j,mul_pow,pow_succ t]
  ring

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E} {n : ℕ}

theorem regularized_coordinate_patch (g : Fin n → MvPolynomial (Fin n) (SmoothCoefficient W)) (k : ℕ)
    (hg : ∀ i, (g i).totalDegree≤ k) (hW : IsOpen W) (hn : W.Nonempty) :
    ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧
      ∀ x ∈ V, ∀ (t : ℕ → ℝ) (z : ℕ → Fin n → ℝ) (w : Fin n → ℝ),
        Tendsto t atTop (𝓝 0) → (∀ j, t j≠0) → (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) →
        (∀ j i, t j*(z j i)^(k+1)=(g i).eval₂ (evaluateCoefficient x) (z j)) →
        ∀ i, (fiber (q i) x).eval (w i)=0 := by
  classical
  choose H hmon hrel using regularized_coordinate_relation k g hg
  let Q := fun (i : Fin n) (q : Polynomial (SmoothCoefficient W)) (x : E) ↦ fiber q x≠0 ∧
    ∀ (t z : ℕ → ℝ) (w : ℝ), Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) →
      (∀ j, t j≠0) →
      (∀ j, (H i).eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
      (fiber q x).eval w=0
  have aux (S : Finset (Fin n)) : ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ ∀ i ∈ S, ∀ x ∈ V, Q i (q i) x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨W,0,hW,hn,Subset.rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨U,q,hU,hnU,hUW,hq⟩ := ih
      obtain ⟨V,q',hV,hnV,hVU,hne,hl⟩ := limiting_coordinate_polynomial (hmon i) hU hnU hUW
      refine ⟨V,Function.update q i q',hV,hnV,hVU.trans hUW,?_⟩
      intro a ha x hx
      rcases Finset.mem_insert.mp ha with rfl | h
      · rw [Function.update_self]
        exact ⟨hne _ hx,hl _ hx⟩
      · have hai : a≠i := by rintro rfl; exact hi h
        rw [Function.update_of_ne hai]
        exact hq a h x (hVU hx)
  obtain ⟨V,q,hV,hnV,hVW,hq⟩ := aux Finset.univ
  refine ⟨V,q,hV,hnV,hVW,fun x hx i ↦ (hq i (Finset.mem_univ i) x hx).1,?_⟩
  intro x hx t z w ht ht₀ hz he i
  apply (hq i (Finset.mem_univ i) x hx).2 t (fun j ↦ z j i) (w i) ht (hz i) ht₀
  exact fun j ↦ hrel i (evaluateCoefficient x) (t j) (z j) (he j)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem maximizing_coordinate_patch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) :
    ∃ (V : Set (Space d)) (q : Fin d → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧ ∀ x ∈ V, ∃ w : (Space d),
        (∀ i, (fiber (q i) x).eval (w i)=0) ∧ ∀ v, radialObjective (C x) v≤ radialObjective (C x) w := by
  let g := fun i ↦ MvPolynomial.pderiv i (radialPolynomial hC)
  let b := Finset.univ.sup (fun i ↦ (g i).totalDegree)
  have hb (i : Fin d) : (g i).totalDegree≤ b := Finset.le_sup (f := fun i ↦ (g i).totalDegree) (Finset.mem_univ i)
  obtain ⟨V,q,hV,hnV,hVW,hq,hlim⟩ := regularized_coordinate_patch g (2*b)
    (fun i ↦ by have := hb i; omega) hW hn
  refine ⟨V,q,hV,hnV,hVW,hq,?_⟩
  intro x hx
  obtain ⟨w,t,z,ht,hpos,hz,he,hm⟩ := polynomial_perturbation_limit hC x b
  refine ⟨w,hlim x hx t (fun j ↦ (z j).ofLp) w.ofLp ht (fun j ↦ (hpos j).ne') ?_ he,hm⟩
  exact fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem continuous_joint_radialObjective :
    Continuous (fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2) :=
  continuous_directionProfile.sub (continuous_snd.norm.pow _)

set_option maxHeartbeats 1200000 in
private theorem closed_maximizing_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → ℝ) (z : X → Y) (hf : Continuous f) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, f (x,v)≤ f (x,z x)} := by
  have hright : Continuous (fun x ↦ f (x,z x)) := hf.comp (continuous_id.prodMk hz)
  rw [show {x : X | ∀ v, f (x,v)≤ f (x,z x)}=⋂ v, {x : X | f (x,v)≤ f (x,z x)} by
    ext x; simp only [mem_ofPred_eq,mem_iInter]]
  apply isClosed_iInter
  intro v
  exact isClosed_le (hf.comp (continuous_id.prodMk (continuous_const (y := v)))) hright

set_option maxHeartbeats 1200000 in
private theorem closed_radial_graph {X : Type} [TopologicalSpace X] (c : X → (Cubic d)) (z : X → (Space d))
    (hc : Continuous c) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, radialObjective (c x) v ≤ radialObjective (c x) (z x)} := by
  let f := fun p : X × (Space d) ↦ radialObjective (c p.1) p.2
  have hleft : Continuous (fun p : X × (Space d) ↦ c p.1) := hc.comp continuous_fst
  have hpair : Continuous (fun p : X × (Space d) ↦ (c p.1,p.2)) := hleft.prodMk continuous_snd
  have hf : Continuous f := Continuous.comp (g := fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2)
    (f := fun p : X × (Space d) ↦ (c p.1,p.2)) continuous_joint_radialObjective hpair
  exact closed_maximizing_graph f z hf hz

set_option maxHeartbeats 1200000 in
theorem smooth_maximizing_direction_on_subpatch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) (ha : ∀ x ∈ W, 0< amplitude (C x)) :
    ∃ (U : Set (Space d)) (e : (Space d) → (Space d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ ContDiffOn ℝ ∞ e U ∧
      ∀ x ∈ U, ‖e x‖=1 ∧ directionProfile (e x) (C x)=amplitude (C x) := by
  classical
  obtain ⟨V,q,hV,hnV,hVW,hq,hw⟩ := maximizing_coordinate_patch hW hn hC
  choose S hS hcharts using fun i ↦ countable_root_charts (q i) hW
  let (i : Fin d) : Countable (S i) := (hS i).to_subtype
  let I := (i : Fin d) → S i
  let D := fun l : I ↦ V ∩ ⋂ i, (l i).val.domain
  let z := fun (l : I) (x : (Space d)) ↦ (WithLp.toLp 2 (fun i ↦ (l i).val.val x) : (Space d))
  have hD (l : I) : IsOpen (D l) := hV.inter (isOpen_iInter_of_finite (fun i ↦ (l i).val.isOpen_domain))
  have hDW (l : I) : D l ⊆ W := inter_subset_left.trans hVW
  have hz (l : I) : ContDiffOn ℝ ∞ (z l) (D l) := by
    have h : ContDiffOn ℝ ∞ (fun x i ↦ (l i).val.val x) (D l) :=
      contDiffOn_pi.mpr fun i ↦ (l i).val.smooth.mono (fun x hx ↦ mem_iInter.mp hx.2 i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn h
  let F := fun l : I ↦ {x : D l | ∀ v, radialObjective (C x) v ≤ radialObjective (C x) (z l x)}
  let T := fun l : I ↦ ((↑) : D l → (Space d)) '' F l
  have hT (l : I) : IsLocallyClosed (T l) := by
    have hC' := (hC.continuousOn.mono (hDW l)).domRestrict
    have hz' := (hz l).continuousOn.domRestrict
    have hF : IsClosed (F l) := closed_radial_graph (X := D l) (fun u ↦ C u.val)
      (fun u ↦ z l u.val) hC' hz'
    apply hF.isLocallyClosed.image Topology.IsInducing.subtypeVal
    rw [Subtype.range_coe]
    exact (hD l).isLocallyClosed
  have cover : V ⊆ ⋃ l, T l := by
    intro x hx
    obtain ⟨w,hroot,hm⟩ := hw x hx
    have hc (i : Fin d) : ∃ s : S i, x ∈ s.val.domain ∧ s.val.val x=w i := by
      obtain ⟨s,hs,hxD,he⟩ := hcharts i x (hVW hx) (hq x hx i) (w i) (hroot i)
      exact ⟨⟨s,hs⟩,hxD,he⟩
    choose l hxl hl using hc
    have hxD : x ∈ D l := ⟨hx,mem_iInter.mpr hxl⟩
    have he : z l x=w := by ext i; exact hl i
    exact mem_iUnion.mpr ⟨l,⟨x,hxD⟩,by change ∀ v, _; rw [he]; exact hm,rfl⟩
  obtain ⟨l,U,hU,hnU,hUV,hUT⟩ := exists_subpatch_of_locallyClosed_cover hV hnV T hT cover
  have hUD : U ⊆ D l := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := hUT hx
    exact u.property
  have hnorm (x : (Space d)) (hx : x ∈ U) : z l x≠0 ∧ ‖‖z l x‖⁻¹ • z l x‖=1 ∧
      directionProfile (‖z l x‖⁻¹ • z l x) (C x)=amplitude (C x) := by
    obtain ⟨u,hu,he⟩ := hUT hx
    apply normalized_radial_max (ha x (hVW (hUV hx)))
    change ∀ v, radialObjective (C u.val) v ≤ radialObjective (C u.val) (z l u.val) at hu
    simpa only [← he] using hu
  have hzu := (hz l).mono hUD
  have hnn := hzu.norm ℝ (fun x hx ↦ (hnorm x hx).1)
  exact ⟨U,fun x ↦ ‖z l x‖⁻¹ • z l x,hU,hnU,hUV.trans hVW,
    (hnn.inv (fun x hx ↦ norm_ne_zero_iff.mpr (hnorm x hx).1)).smul hzu,fun x hx ↦ (hnorm x hx).2⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Algebra Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct
namespace EuclideanMidpointRigidity

theorem algebraic_of_differential_zero (k L : Type) [Field k] [CharZero k] [Field L]
    [Algebra k L] [Algebra.EssFiniteType k L] {z : L} (hz : D k L z=0) : IsAlgebraic k z := by
  classical
  by_contra h
  let T := k⟮z⟯
  let g : T := AdjoinSimple.gen k z
  let _ : Algebra k[X] T := (aeval g).toRingHom.toAlgebra
  let _ : Algebra k[X] L := (aeval z).toRingHom.toAlgebra
  let _ : IsScalarTower k k[X] L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap k L a = aeval z (C a)
    simp
  let _ : IsScalarTower k[X] T L := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change aeval z p=(algebraMap T L) (aeval g p)
    rw [← aeval_algebraMap_apply]
    rfl
  let e : RatFunc k ≃ₐ[k[X]] T := {
    __ := (RatFunc.algEquivOfTranscendental z h).toRingEquiv
    commutes' := fun p ↦ RatFunc.algEquivOfTranscendental_algebraMap z h p }
  let _ : Algebra.FormallySmooth k[X] (RatFunc k) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors k[X])
  let _ : Algebra.FormallySmooth k[X] T := Algebra.FormallySmooth.of_equiv e
  let _ : Algebra.EssFiniteType T L := Algebra.EssFiniteType.of_comp k T L
  let _ : Algebra.FormallySmooth k[X] L := Algebra.FormallySmooth.comp k[X] T L
  let dx := D k k[X] X
  have h₀ : mapBaseChange k k[X] L ((1:L) ⊗ₜ[k[X]] dx)=0 := by
    rw [mapBaseChange_tmul,one_smul,map_D]
    change D k L (aeval z X)=0
    simpa using hz
  obtain ⟨v,hv⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k k[X] L _).mp h₀
  rw [show v=0 from Subsingleton.elim _ _,map_zero] at hv
  let f : Ω[k[X]⁄k] →ₗ[k[X]] L :=
    (Algebra.linearMap k[X] L).comp (polynomialEquiv k).toLinearMap
  have h₁ := congrArg (f.liftBaseChange L) hv
  simp [f,dx] at h₁

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Algebra KaehlerDifferential
namespace EuclideanMidpointRigidity

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

def gradientIdeal (f : (MvPolynomial (Fin n) k)) : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range fun i ↦ MvPolynomial.pderiv i f)

omit [CharZero k] in
private theorem differential_at_critical (L : Type) [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin n) k) L]
    [IsScalarTower k (MvPolynomial (Fin n) k) L] (f : (MvPolynomial (Fin n) k)) (h : ∀ i, algebraMap (MvPolynomial (Fin n) k) L (MvPolynomial.pderiv i f)=0) :
    D k L (algebraMap (MvPolynomial (Fin n) k) L f)=0 := by
  let B := mvPolynomialBasis k (Fin n)
  have hs := congrArg (KaehlerDifferential.map k k (MvPolynomial (Fin n) k) L) (B.sum_repr (D k (MvPolynomial (Fin n) k) f))
  rw [map_D] at hs
  rw [← hs,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,← IsScalarTower.algebraMap_smul L]
  simp only [B,mvPolynomialBasis_repr_apply,h,zero_smul]

private theorem relation_at_prime (f : (MvPolynomial (Fin n) k)) (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (hP : gradientIdeal f ≤ P) :
    ∃ m : Polynomial k, m.Monic ∧ Polynomial.aeval f m ∈ P := by
  let A := (MvPolynomial (Fin n) k) ⧸ P
  let L := FractionRing A
  let _ : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  let _ : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
  have hzero (i : Fin n) : algebraMap (MvPolynomial (Fin n) k) L (MvPolynomial.pderiv i f)=0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) k) A L]
    have hq : algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.pderiv i f)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hP (Ideal.subset_span (Set.mem_range_self i)))
    rw [hq,map_zero]
  have halg := algebraic_of_differential_zero k L (differential_at_critical L f hzero)
  obtain ⟨m,hm,hval⟩ := halg.isIntegral
  refine ⟨m,hm,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  apply (IsFractionRing.injective A L)
  change algebraMap A L (algebraMap (MvPolynomial (Fin n) k) A (Polynomial.aeval f m))=algebraMap A L 0
  rw [← IsScalarTower.algebraMap_apply,map_zero,← Polynomial.aeval_algebraMap_apply]
  exact hval

theorem exists_monic_critical_relation (f : (MvPolynomial (Fin n) k)) :
    ∃ m : Polynomial k, m.Monic ∧ Polynomial.aeval f m ∈ gradientIdeal f := by
  classical
  let I := gradientIdeal f
  let _ : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) k) I).fintype
  have hloc (P : I.minimalPrimes) :
      ∃ m : Polynomial k, m.Monic ∧ Polynomial.aeval f m ∈ P.val := by
    let _ : P.val.IsPrime := P.property.1.1
    exact relation_at_prime f P.val P.property.1.2
  choose m hm hv using hloc
  let s := ∏ P, m P
  have hs : s.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hm i
  have hrad : Polynomial.aeval f s ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    intro P hP
    let i : I.minimalPrimes := ⟨P,hP⟩
    apply P.mem_of_dvd _ (hv i)
    apply map_dvd (Polynomial.aeval f)
    exact Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  obtain ⟨r,hr⟩ := hrad
  exact ⟨s^r,hs.pow r,by simpa only [map_pow] using hr⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity

abbrev CriticalColumn (n N : ℕ) (S : Finset (Fin n →₀ ℕ)) := Fin N ⊕ (Fin n × S)

def criticalColumn {k : Type*} [CommRing k] {n N : ℕ} {S : Finset (Fin n →₀ ℕ)}
    (f : MvPolynomial (Fin n) k) : CriticalColumn n N S → MvPolynomial (Fin n) k
  | .inl i => f^(i:ℕ)
  | .inr (j,a) => MvPolynomial.monomial a.val 1 * MvPolynomial.pderiv j f

private theorem coefficients_on_support {k : Type*} [CommRing k] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (S : Finset (Fin n →₀ ℕ)) (hs : p.support ⊆ S) :
    ∑ α : S, (p.coeff α.val) • MvPolynomial.monomial α.val 1=p := by
  classical
  simp only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
  calc
    _ = ∑ α ∈ S, MvPolynomial.monomial α (p.coeff α) :=
      Finset.sum_coe_sort S (fun α ↦ MvPolynomial.monomial α (p.coeff α))
    _ = ∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α) := by
      apply (Finset.sum_subset hs ?_).symm
      intro x _ hx
      simp [MvPolynomial.notMem_support_iff.mp hx]
    _ = _ := MvPolynomial.support_sum_monomial_coeff p

private theorem monic_value_expansion {k : Type*} [Field k] {n : ℕ} {m : Polynomial k}
    (hm : m.Monic) (f : MvPolynomial (Fin n) k) :
    Polynomial.aeval f m = (∑ j : Fin m.natDegree, m.coeff j • f^(j:ℕ))+f^m.natDegree := by
  have h := congrArg (Polynomial.aeval f) m.as_sum_range_C_mul_X_pow
  rw [map_sum,Finset.sum_range_succ] at h
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ m.coeff j • f^j) m.natDegree]
  simpa only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,hm.coeff_natDegree,map_one,
    one_mul,MvPolynomial.smul_eq_C_mul,MvPolynomial.algebraMap_eq] using h

theorem exists_critical_column_relation {k : Type} [Field k] [CharZero k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) :
    ∃ (N : ℕ) (S : Finset (Fin n →₀ ℕ)) (v : CriticalColumn n N S → k),
      ∑ j, v j • criticalColumn f j=f^N := by
  classical
  obtain ⟨m,hm,hI⟩ := exists_monic_critical_relation f
  let grad := fun i : Fin n ↦ MvPolynomial.pderiv i f
  obtain ⟨b,he⟩ := (Submodule.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) k) (v := grad)).mp hI
  let S := Finset.univ.biUnion fun i ↦ (b i).support
  have hS (i : Fin n) : (b i).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j : Fin n ↦ (b j).support) (Finset.mem_univ i)
  let v : CriticalColumn n m.natDegree S → k := Sum.elim (fun j ↦ -m.coeff j) (fun s ↦ (b s.1).coeff s.2.val)
  refine ⟨m.natDegree,S,v,?_⟩
  have hgrad (i : Fin n) :
      (∑ α : S, (b i).coeff α.val • (MvPolynomial.monomial α.val 1 * grad i)) = b i*grad i := by
    calc
      _ = (∑ α : S, (b i).coeff α.val • MvPolynomial.monomial α.val 1)*grad i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ (smul_mul_assoc _ _ _).symm
      _ = _ := by rw [coefficients_on_support (b i) S (hS i)]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [v,Sum.elim_inl,Sum.elim_inr,criticalColumn,neg_smul,Finset.sum_neg_distrib]
  change -(∑ j : Fin m.natDegree, m.coeff j • f^(j:ℕ))+
    (∑ i : Fin n, ∑ α : S, (b i).coeff α.val • (MvPolynomial.monomial α.val 1*grad i))=f^m.natDegree
  simp_rw [hgrad]
  change ∑ i, b i*grad i=Polynomial.aeval f m at he
  rw [he,monic_value_expansion hm]
  abel

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

private theorem sum_row_sub {n : ℕ} (c a b : Fin n → ℝ) (r : ℝ) :
    ∑ j, c j*(a j-r*b j) = (∑ j, c j*a j)-r*∑ j, c j*b j := by
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem smooth_linear_solution_on_subpatch {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (A : Fin m → I → X → ℝ) (b : I → X → ℝ) {W : Set X}
    (hW : IsOpen W) (hn : W.Nonempty) (hA : ∀ j i, ContDiffOn ℝ ∞ (A j i) W)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) W)
    (hs : ∀ x ∈ W, ∃ v : Fin m → ℝ, ∀ i, ∑ j, v j*A j i x=b i x) :
    ∃ (V : Set X) (v : Fin m → X → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ j, ContDiffOn ℝ ∞ (v j) V) ∧ ∀ x ∈ V, ∀ i, ∑ j, v j x*A j i x=b i x := by
  classical
  induction m generalizing b W with
  | zero =>
    refine ⟨W,fun _ _ ↦ 0,hW,hn,Subset.rfl,fun _ ↦ contDiffOn_const,?_⟩
    intro x hx i
    obtain ⟨v,hv⟩ := hs x hx
    simpa using hv i
  | succ m ih =>
    by_cases h : ∀ x ∈ W, ∀ j i, A j i x=0
    · refine ⟨W,fun _ _ ↦ 0,hW,hn,Subset.rfl,fun _ ↦ contDiffOn_const,?_⟩
      intro x hx i
      obtain ⟨v,hv⟩ := hs x hx
      simpa [h x hx] using hv i
    push Not at h
    obtain ⟨p,hp,j₀,i₀,hpiv⟩ := h
    let U := W ∩ (A j₀ i₀) ⁻¹' ({0}ᶜ : Set ℝ)
    have hU : IsOpen U := (hA j₀ i₀).continuousOn.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
    have hUW : U ⊆ W := inter_subset_left
    have hne (x : X) (hx : x ∈ U) : A j₀ i₀ x≠0 := hx.2
    let r := fun i x ↦ A j₀ i x/A j₀ i₀ x
    have hr (i : I) : ContDiffOn ℝ ∞ (r i) U :=
      ((hA j₀ i).mono hUW).div ((hA j₀ i₀).mono hUW) hne
    let E := fun (j : Fin m) i x ↦ A (j₀.succAbove j) i x-r i x*A (j₀.succAbove j) i₀ x
    let f := fun i x ↦ b i x-r i x*b i₀ x
    have hE (j : Fin m) (i : I) : ContDiffOn ℝ ∞ (E j i) U :=
      ((hA _ i).mono hUW).sub ((hr i).mul ((hA _ i₀).mono hUW))
    have hf (i : I) : ContDiffOn ℝ ∞ (f i) U := ((hb i).mono hUW).sub ((hr i).mul ((hb i₀).mono hUW))
    have hsolve (x : X) (hx : x ∈ U) : ∃ v : Fin m → ℝ, ∀ i, ∑ j, v j*E j i x=f i x := by
      obtain ⟨v,hv⟩ := hs x (hUW hx)
      refine ⟨fun j ↦ v (j₀.succAbove j),?_⟩
      intro i
      have eq₁ := hv i
      have eq₀ := hv i₀
      rw [Fin.sum_univ_succAbove _ j₀] at eq₁ eq₀
      have hcancel : r i x*A j₀ i₀ x=A j₀ i x := div_mul_cancel₀ _ (hne x hx)
      dsimp only [E,f]
      rw [sum_row_sub]
      linear_combination eq₁ - r i x*eq₀ + v j₀*hcancel
    obtain ⟨V,v,hV,hVn,hVU,hv,hsol⟩ := ih E f hU ⟨p,hp,hpiv⟩ hE hf hsolve
    let t := fun x ↦ ∑ j, v j x*A (j₀.succAbove j) i₀ x
    let y := fun x ↦ (b i₀ x-t x)/A j₀ i₀ x
    let c : Fin (m+1) → X → ℝ := j₀.insertNth y v
    have hVW := hVU.trans hUW
    have ht : ContDiffOn ℝ ∞ t V := ContDiffOn.sum fun j _ ↦ (hv j).mul ((hA _ _).mono hVW)
    have hy : ContDiffOn ℝ ∞ y V := (((hb i₀).mono hVW).sub ht).div
      ((hA j₀ i₀).mono hVW) (fun x hx ↦ hne x (hVU hx))
    refine ⟨V,c,hV,hVn,hVW,?_,?_⟩
    · exact j₀.succAboveCases (by simpa [c] using hy) (fun j ↦ by simpa [c] using hv j)
    · intro x hx i
      have eq := hsol x hx i
      dsimp only [E,f] at eq
      rw [sum_row_sub] at eq
      change (∑ j, v j x*A (j₀.succAbove j) i x)-r i x*t x=b i x-r i x*b i₀ x at eq
      rw [Fin.sum_univ_succAbove _ j₀]
      simp only [c,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      have hcancel : y x*A j₀ i x=r i x*(b i₀ x-t x) := by dsimp only [y,r]; ring
      rw [hcancel]
      linarith only [eq]

end EuclideanMidpointRigidity

end
end

section

open Set Metric Topology
open scoped ContDiff
namespace EuclideanMidpointRigidity

private theorem isClosed_bounded_solutions {X I : Type*} [TopologicalSpace X] {m : ℕ}
    (A : Fin m → I → X → ℝ) (b : I → X → ℝ) (hA : ∀ j i, Continuous (A j i))
    (hb : ∀ i, Continuous (b i)) (N : ℕ) :
    IsClosed {x : X | ∃ v ∈ closedBall (0 : Fin m → ℝ) (N:ℝ), ∀ i,
      ∑ j, v j*A j i x=b i x} := by
  let B := closedBall (0 : Fin m → ℝ) (N:ℝ)
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := fun i ↦ {p : X × B | ∑ j, (p.2.val j)*A j i p.1=b i p.1}
  have hF (i : I) : IsClosed (F i) := by
    apply isClosed_eq _ ((hb i).comp continuous_fst)
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply j).comp continuous_subtype_val).comp continuous_snd).mul
      ((hA j i).comp continuous_fst)
  have hrel : {x : X | ∃ v ∈ B, ∀ i, ∑ j, v j*A j i x=b i x} =
      Prod.fst '' (⋂ i, F i) := by
    ext x
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨(x,⟨v,hv⟩),mem_iInter.mpr h,rfl⟩
    · rintro ⟨⟨x,v⟩,h,rfl⟩
      exact ⟨v,v.property,mem_iInter.mp h⟩
  rw [show closedBall (0 : Fin m → ℝ) (N:ℝ)=B from rfl,hrel]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter hF)

theorem smooth_certificate_on_subpatch {X I τ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [BaireSpace X] [Countable τ] (m : τ → ℕ) (A : (k : τ) → Fin (m k) → I → X → ℝ)
    (b : τ → I → X → ℝ) {W : Set X} (hW : IsOpen W) (hn : W.Nonempty)
    (hA : ∀ k j i, ContDiffOn ℝ ∞ (A k j i) W) (hb : ∀ k i, ContDiffOn ℝ ∞ (b k i) W)
    (hs : ∀ x ∈ W, ∃ k, ∃ v : Fin (m k) → ℝ, ∀ i, ∑ j, v j*A k j i x=b k i x) :
    ∃ (k : τ) (V : Set X) (v : Fin (m k) → X → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ j, ContDiffOn ℝ ∞ (v j) V) ∧ ∀ x ∈ V, ∀ i, ∑ j, v j x*A k j i x=b k i x := by
  let _ : BaireSpace W := hW.baireSpace
  let _ : Nonempty W := hn.to_subtype
  let T := fun c : τ × ℕ ↦ {x : W | ∃ v ∈ closedBall (0 : Fin (m c.1) → ℝ) (c.2:ℝ),
    ∀ i, ∑ j, v j*A c.1 j i x=b c.1 i x}
  have hT (c : τ × ℕ) : IsClosed (T c) := isClosed_bounded_solutions
    (fun j i (x : W) ↦ A c.1 j i x) (fun i (x : W) ↦ b c.1 i x)
    (fun j i ↦ (hA c.1 j i).continuousOn.domRestrict) (fun i ↦ (hb c.1 i).continuousOn.domRestrict) c.2
  have hcover : univ ⊆ ⋃ c, T c := by
    intro x _
    obtain ⟨k,v,hv⟩ := hs x x.property
    obtain ⟨N,hN⟩ := exists_nat_ge ‖v‖
    exact mem_iUnion.mpr ⟨(k,N),v,by simpa [mem_closedBall,dist_zero_right] using hN,hv⟩
  obtain ⟨⟨k,N⟩,U,hU,hUn,_,hUT⟩ := exists_subpatch_of_locallyClosed_cover isOpen_univ
    (univ_nonempty (α := W)) T (fun c ↦ (hT c).isLocallyClosed) hcover
  let V := ((↑) : W → X) '' U
  have hV : IsOpen V := hW.isOpenMap_subtype_val _ hU
  have hVW : V ⊆ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hsolve (x : X) (hx : x ∈ V) : ∃ v : Fin (m k) → ℝ, ∀ i, ∑ j, v j*A k j i x=b k i x := by
    obtain ⟨w,hw,rfl⟩ := hx
    obtain ⟨v,_,hv⟩ := hUT hw
    exact ⟨v,hv⟩
  obtain ⟨V',v,hV',hn',hsub,hv,he⟩ := smooth_linear_solution_on_subpatch (m k) (A k) (b k)
    hV (hUn.image _) (fun j i ↦ (hA k j i).mono hVW) (fun i ↦ (hb k i).mono hVW) hsolve
  exact ⟨k,V',v,hV',hn',hsub.trans hVW,hv,he⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [BaireSpace X]
variable {W : Set X} {n : ℕ}

omit [BaireSpace X] in
private theorem specialize_column (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) {N : ℕ} {S : Finset (Fin n →₀ ℕ)}
    (j : CriticalColumn n N S) :
    specialize (criticalColumn f j) x=criticalColumn (specialize f x) j := by
  rcases j with j|⟨i,a⟩ <;> simp [criticalColumn]

theorem critical_values_on_subpatch (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (hW : IsOpen W) (hn : W.Nonempty) :
    ∃ (V : Set X) (N : ℕ) (c : Fin N → X → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ j, ContDiffOn ℝ ∞ (c j) V) ∧ ∀ x ∈ V, ∀ z : Fin n → ℝ,
        (∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i (specialize f x))=0) →
        (MvPolynomial.eval z (specialize f x))^N=∑ j, c j x*(MvPolynomial.eval z (specialize f x))^(j:ℕ) := by
  classical
  let τ := ℕ × Finset (Fin n →₀ ℕ)
  let J := fun k : τ ↦ CriticalColumn n k.1 k.2
  let m := fun k ↦ Fintype.card (J k)
  let e := fun k ↦ Fintype.equivFin (J k)
  let A := fun (k : τ) (j : Fin (m k)) (s : Fin n →₀ ℕ) (x : X) ↦
    (specialize (criticalColumn f ((e k).symm j)) x).coeff s
  let b := fun (k : τ) (s : Fin n →₀ ℕ) (x : X) ↦ (specialize (f^k.1) x).coeff s
  have hA (k : τ) (j : Fin (m k)) (s : Fin n →₀ ℕ) : ContDiffOn ℝ ∞ (A k j s) W :=
    smooth_coeff (criticalColumn f ((e k).symm j)) s
  have hb (k : τ) (s : Fin n →₀ ℕ) : ContDiffOn ℝ ∞ (b k s) W := smooth_coeff (f^k.1) s
  have hs (x : X) (_ : x ∈ W) :
      ∃ k, ∃ v : Fin (m k) → ℝ, ∀ s, ∑ j, v j*A k j s x=b k s x := by
    obtain ⟨N,S,v,hv⟩ := exists_critical_column_relation (specialize f x)
    let k : τ := (N,S)
    refine ⟨k,fun j ↦ v ((e k).symm j),?_⟩
    intro s
    have h := congrArg (fun g : MvPolynomial (Fin n) ℝ ↦ g.coeff s) hv
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul] at h
    change (∑ j, v ((e k).symm j)*(specialize (criticalColumn f ((e k).symm j)) x).coeff s)=
      (specialize (f^N) x).coeff s
    simp only [specialize_column,specialize_pow]
    exact ((e k).symm.sum_comp (fun j ↦ v j*(criticalColumn (specialize f x) j).coeff s)).trans h
  obtain ⟨k,V,v,hV,hVn,hVW,hv,hrel⟩ := smooth_certificate_on_subpatch m A b hW hn hA hb hs
  let c := fun (j : J k) ↦ v (e k j)
  refine ⟨V,k.1,fun j ↦ c (.inl j),hV,hVn,hVW,fun j ↦ hv _,?_⟩
  intro x hx z hz
  let g := specialize f x
  have hcert : (∑ j : J k, c j x • criticalColumn g j)=g^k.1 := by
    apply MvPolynomial.ext
    intro s
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul]
    have h := hrel x hx s
    dsimp only [A,b] at h
    simp only [specialize_column,specialize_pow] at h
    rw [← h]
    simpa only [Equiv.symm_apply_apply,c] using
      (e k).sum_comp (fun j ↦ v j x*(criticalColumn g ((e k).symm j)).coeff s)
  have h := congrArg (MvPolynomial.eval z) hcert
  change ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i g)=0 at hz
  rw [map_sum,Fintype.sum_sum_type,Fintype.sum_prod_type,map_pow] at h
  simp only [criticalColumn,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,map_pow,hz,
    mul_zero,Finset.sum_const_zero,add_zero] at h
  exact h.symm

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

theorem root_isolated_on_subpatch (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) (hn : W.Nonempty)
    {a : E → ℝ} (ha : ContinuousOn a W) (hP : ∀ x ∈ W, fiber P x≠0) :
    ∃ p ∈ W, ∀ᶠ q : E × ℝ in 𝓝 (p,a p), (fiber P q.1).eval q.2=0 → q.2=a q.1 := by
  classical
  let c := fun j x ↦ (Polynomial.taylor (a x) (fiber P x)).coeff j
  have hex : ∃ j, ∃ x ∈ W, c j x≠0 := by
    obtain ⟨x,hx⟩ := hn
    by_contra h
    push Not at h
    apply hP x hx
    apply (Polynomial.taylor_eq_zero (a x) _).mp
    ext j
    exact (h j x hx).trans (Polynomial.coeff_zero j).symm
  let m := Nat.find hex
  obtain ⟨p,hp,hm⟩ := Nat.find_spec hex
  change c m p≠0 at hm
  have low {j : ℕ} (hj : j< m) (x : E) (hx : x ∈ W) : c j x=0 := by
    by_contra hne
    exact Nat.find_min hex hj ⟨x,hx,hne⟩
  let N := P.natDegree
  have degree (x : E) : (Polynomial.taylor (a x) (fiber P x)).natDegree ≤ N := by
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le
  have hmN : m≤ N := le_trans (Polynomial.le_natDegree_of_ne_zero hm) (degree p)
  let Q := fun q : E × ℝ ↦ ∑ j ∈ Finset.range (N+1),
    if m≤ j then c j q.1*(q.2-a q.1)^(j-m) else 0
  have center : Q (p,a p)=c m p := by
    dsimp only [Q]
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj
      by_cases h : m≤ j
      · have hnz : j-m≠0 := by omega
        simp [h,hnz]
      · simp [h]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have proj : MapsTo (Prod.fst : E × ℝ → E) (W ×ˢ univ) W := fun _ h ↦ h.1
  have hQ : ContinuousOn Q (W ×ˢ univ) := by
    apply continuousOn_finsetSum
    intro j _
    by_cases h : m≤ j
    · simp only [if_pos h]
      exact ((continuous_shifted_coeff P ha j).comp continuousOn_fst proj).mul
        ((continuousOn_snd.sub (ha.comp continuousOn_fst proj)).pow _)
    · simp only [if_neg h]
      exact continuousOn_const
  have hprod : W ×ˢ (univ : Set ℝ) ∈ 𝓝 (p,a p) :=
    (hW.prod isOpen_univ).mem_nhds ⟨hp,trivial⟩
  have hnon := (hQ.continuousAt hprod).eventually_ne (center ▸ hm : Q (p,a p)≠0)
  refine ⟨p,hp,?_⟩
  filter_upwards [hprod,hnon] with q hq hnq
  intro hroot
  let s := q.2-a q.1
  have fact : (fiber P q.1).eval q.2 = s^m*Q q := by
    rw [← Polynomial.taylor_eval_sub (a q.1) (fiber P q.1)]
    rw [Polynomial.eval_eq_sum_range' (n := N+1) (by have := degree q.1; omega)]
    dsimp only [Q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change c j q.1*s^j = s^m*(if m≤ j then c j q.1*s^(j-m) else 0)
    by_cases h : m≤ j
    · rw [if_pos h,show s^j=s^m*s^(j-m) by rw [← pow_add,Nat.add_sub_of_le h]]
      ring
    · rw [low (lt_of_not_ge h) q.1 hq.1,if_neg h,zero_mul,mul_zero]
  have hsm := (mul_eq_zero.mp (fact.symm.trans hroot)).resolve_right hnq
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsm)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

theorem critical_value_separation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [BaireSpace E]
    {W : Set E} {n : ℕ} (f : MvPolynomial (Fin n) (SmoothCoefficient W))
    (hW : IsOpen W) (hn : W.Nonempty) {a : E → ℝ} (ha : ContinuousOn a W) :
    ∃ p ∈ W, ∀ᶠ q : E × ℝ in 𝓝 (p,a p), ∀ z : Fin n → ℝ,
      (∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i (specialize f q.1))=0) →
      MvPolynomial.eval z (specialize f q.1)=q.2 → q.2=a q.1 := by
  obtain ⟨V,N,c,hV,hVn,hVW,hc,hrel⟩ := critical_values_on_subpatch f hW hn
  let u := fun j : Fin N ↦ (⟨c j,hc j⟩ : SmoothCoefficient V)
  obtain ⟨p,hp,hgap⟩ := root_isolated_on_subpatch (monicEquation u) hV hVn (ha.mono hVW)
    (fun x _ ↦ monicEquation_fiber_ne_zero u x)
  refine ⟨p,hVW hp,?_⟩
  have near : ∀ᶠ q : E × ℝ in 𝓝 (p,a p), q.1 ∈ V := continuousAt_fst (hV.mem_nhds hp)
  filter_upwards [near,hgap] with q hq h
  intro z hz hv
  apply h
  rw [eval_monicEquation,sub_eq_zero,← hv]
  exact hrel q.1 hq z hz

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

private theorem multiplier_line_stationary {c : (Cubic d)} {e : (Space d)} {a : ℝ}
    (hu : ‖e‖=1) (hc : K c e e=a • e) (v : (Space d)) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪K c (e+t • v) (e+t • v),e+t • v⟫_ℝ -
      (3*a/2+t*r)*(‖e+t • v‖^2-1)) 0 0 := by
  let w := fun t : ℝ ↦ e+t • v
  have hw : HasDerivAt w v 0 := by simpa [w] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add e
  have w₀ : w 0=e := by simp [w]
  have hK := hasDerivAt_K (hasDerivAt_const 0 c) hw hw
  have hC := hK.inner ℝ hw
  have hN := (hw.inner ℝ hw).sub_const 1
  have hmult : HasDerivAt (fun t : ℝ ↦ 3*a/2+t*r) r 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const r).const_add (3*a/2)
  have h := hC.fun_sub (hmult.fun_mul hN)
  have hzero : K (0:(Cubic d)) e e=0 := by simp [K]
  simp only [w₀,zero_mul,mul_zero,add_zero,zero_add,hzero,
    real_inner_self_eq_norm_sq,hu,one_pow,sub_self] at h
  have h₁ : ⟪K c e v,e⟫_ℝ =a*⟪v,e⟫_ℝ := by rw [K_selfAdjoint,hc,real_inner_smul_right]
  have h₂ : ⟪K c v e,e⟫_ℝ =a*⟪v,e⟫_ℝ := by rw [K_symm,h₁]
  have h₃ : ⟪K c e e,v⟫_ℝ = a*⟪e,v⟫_ℝ := by rw [hc,real_inner_smul_left]
  apply h.congr_deriv
  simp only [inner_add_left,h₁,h₂,h₃,real_inner_comm v e] <;> ring

theorem spherical_critical_specialization {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) {e : (Space d)} {a : ℝ} (hu : ‖e‖=1) (hc : K (C p) e e=a • e) :
    let z : Fin (d+1) → ℝ := Fin.cons (3*a/2) (fun i ↦ e i)
    MvPolynomial.eval z (specialize (sphericalLagrangian hC) p)=a ∧
      ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i (specialize (sphericalLagrangian hC) p))=0 := by
  let z : Fin (d+1) → ℝ := Fin.cons (3*a/2) (fun i ↦ e i)
  have he : sphericalCoordinates z=e := by ext i; simp [sphericalCoordinates,z]
  change MvPolynomial.eval z _=a ∧ _
  constructor
  · rw [eval_sphericalLagrangian,he,hc,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  · intro i
    let v : (Space d) := WithLp.toLp 2 (fun j : Fin d ↦ if j.succ=i then (1:ℝ) else 0)
    have hz (t : ℝ) : sphericalCoordinates (coordinateStep z i t)=e+t • v := by
      ext j
      simp [sphericalCoordinates,coordinateStep,z,v]
    have h := hasDerivAt_eval_coordinate (specialize (sphericalLagrangian hC) p) z i
    have hline := multiplier_line_stationary hu hc v (if 0=i then (1:ℝ) else 0)
    apply h.unique
    apply hline.congr_of_eventuallyEq
    filter_upwards with t
    rw [eval_sphericalLagrangian,hz] <;> rfl

theorem spherical_critical_value_gap {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hn : W.Nonempty)
    (hC : ContDiffOn ℝ ∞ C W) : ∃ p ∈ W, ∀ᶠ q : (Space d) × ℝ in 𝓝 (p,amplitude (C p)),
      ∀ e : (Space d), ‖e‖=1 → K (C q.1) e e=q.2 • e → q.2=amplitude (C q.1) := by
  obtain ⟨p,hp,hgap⟩ := critical_value_separation (sphericalLagrangian hC) hW hn
    ((continuous_amplitude (d := d)).comp_continuousOn hC.continuousOn)
  refine ⟨p,hp,?_⟩
  filter_upwards [hgap] with q h
  intro e hu hc
  obtain ⟨he,hg⟩ := spherical_critical_specialization hC q.1 hu hc
  exact h _ hg he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

structure MaximizingCharacteristics (W : Set (Space d)) (C : (Space d) → (Cubic d)) (p : (Space d)) where
  domain : Set ((Space d) × ℝ)
  position : (Space d) × ℝ → (Space d)
  axis : (Space d) × ℝ → (Space d)
  isOpen : IsOpen domain
  center : (p,0) ∈ domain
  smoothPosition : ContDiffOn ℝ ∞ position domain
  smoothAxis : ContDiffOn ℝ ∞ axis domain
  initial : ∀ y, (y,0) ∈ domain → position (y,0)=y
  unitCenter : ‖axis (p,0)‖=1
  velocity : ∀ q ∈ domain, HasDerivAt (fun t ↦ position (q.1,t)) (axis q) q.2
  forward : ∀ q ∈ domain, 0≤ q.2 → position q ∈ W ∧ ‖axis q‖=1 ∧
    0< amplitude (C (position q)) ∧ directionProfile (axis q) (C (position q))=amplitude (C (position q)) ∧
    HasDerivAt (fun t ↦ axis (q.1,t)) (liftStep (amplitude (C (position q))) (fderiv ℝ C (position q)) (axis q)) q.2

theorem maximizing_characteristics_at {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hC : ContDiffOn ℝ ∞ C W) (hQ : QuarticOn W C) {e : (Space d) → (Space d)} (he : ContDiffOn ℝ ∞ e W)
    (ha : ∀ x ∈ W, 0< amplitude (C x)) (hm : ∀ x ∈ W, ‖e x‖=1 ∧ directionProfile (e x) (C x)=amplitude (C x))
    {p : (Space d)} (hp : p ∈ W) (hgap : ∀ᶠ q : (Space d) × ℝ in 𝓝 (p,amplitude (C p)), ∀ v : (Space d), ‖v‖=1 →
      K (C q.1) v v=q.2 • v → q.2=amplitude (C q.1)) : Nonempty (MaximizingCharacteristics W C p) := by
  let a := sectionValue C e
  have heq (x : (Space d)) (hx : x ∈ W) : a x=amplitude (C x) := (directionProfile_apply (e x) (C x)).symm.trans (hm x hx).2
  have hapos (x : (Space d)) (hx : x ∈ W) : 0< a x := by rw [heq x hx]; exact ha x hx
  have hmax (x : (Space d)) (hx : x ∈ W) : K (C x) (e x) (e x)=a x • e x := by
    apply maximizing_axis_product (a := a x) (hapos x hx).le _ (hm x hx).1 rfl
    intro v hv
    rw [heq x hx,← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hv]) _
  let A : (Space d) → (AxisPhase d) := fun y ↦ ((y,e y),a y)
  have hA : ContDiffOn ℝ ∞ A W := (contDiffOn_id.prodMk he).prodMk (contDiffOn_sectionValue hC he)
  have hbase : A p ∈ criticalPhaseDomain W := ⟨hp,(hapos p hp).ne'⟩
  obtain ⟨R,φ,hR,hrp,hφ,hrange,hzero,hd⟩ := smooth_local_flow (isOpen_criticalPhaseDomain hW) (smooth_criticalPhaseVector hW hC) hbase
  let I := fun q : (Space d) × ℝ ↦ (A q.1,q.2)
  let B := W ×ˢ (univ : Set ℝ)
  have hB : IsOpen B := hW.prod isOpen_univ
  have hfirst : MapsTo (Prod.fst : (Space d) × ℝ → (Space d)) B W := fun q hq ↦ hq.1
  have hI : ContDiffOn ℝ ∞ I B := (hA.comp contDiffOn_fst hfirst).prodMk contDiffOn_snd
  let J := B ∩ I ⁻¹' R
  have hJ : IsOpen J := hI.continuousOn.isOpen_inter_preimage hB hR
  have hpJ : (p,0) ∈ J := ⟨⟨hp,trivial⟩,hrp⟩
  let γ := φ ∘ I
  have hγ : ContDiffOn ℝ ∞ γ J := hφ.comp (hI.mono inter_subset_left) (fun q hq ↦ hq.2)
  let X := fun q ↦ (γ q).1.1
  let Y := fun q ↦ (γ q).1.2
  have hX : ContDiffOn ℝ ∞ X J := hγ.fst.fst
  have hY : ContDiffOn ℝ ∞ Y J := hγ.fst.snd
  have hstart (y : (Space d)) (hy : (y,0) ∈ J) : γ (y,0)=A y := hzero _ hy.2
  have hdot (q : (Space d) × ℝ) (hq : q ∈ J) : HasDerivAt (fun s ↦ γ (q.1,s)) (criticalPhaseVector C (γ q)) q.2 := hd _ hq.2
  let G := fun q : (Space d) × ℝ ↦ (X q,a q.1)
  have hG : ContinuousOn G J := hX.continuousOn.prodMk
    (((contDiffOn_sectionValue hC he).continuousOn.comp continuousOn_fst hfirst).mono inter_subset_left)
  have hGp : G (p,0)=(p,amplitude (C p)) := by
    change (((γ (p,0)).1.1),a p)=(p,_)
    rw [hstart p hpJ,heq p hp]
  have hnear : Tendsto G (𝓝 (p,0)) (𝓝 (p,amplitude (C p))) := by
    rw [← hGp]
    exact hG.continuousAt (hJ.mem_nhds hpJ)
  have hgood := (hnear.eventually hgap).and (hJ.mem_nhds hpJ)
  obtain ⟨M,hM,N,hN,hMN⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  let D := U ×ˢ ball (0:ℝ) δ
  have hsub : D ⊆ M ×ˢ N := Set.prod_mono hUM hball
  have hDJ : D ⊆ J := fun q hq ↦ (hMN (hsub hq)).2
  have hpD : (p,0) ∈ D := ⟨hpU,mem_ball_self hδ⟩
  refine ⟨⟨D,X,Y,hU.prod isOpen_ball,hpD,hX.mono hDJ,hY.mono hDJ,
    fun y hy ↦ congrArg (fun v : (AxisPhase d) ↦ v.1.1) (hstart y (hDJ hy)),?_,?_,?_⟩⟩
  · change ‖(γ (p,0)).1.2‖=1
    rw [hstart p hpJ]
    exact (hm p hp).1
  · intro q hq
    exact hasDerivAt_first_projection (hasDerivAt_first_projection (hdot q (hDJ hq)))
  · rintro ⟨y,t⟩ hyt ht
    have hseg (s : ℝ) (hs : s ∈ Icc 0 t) : (y,s) ∈ D := by
      refine ⟨hyt.1,?_⟩
      have htδ : t<δ := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg ht] using hyt.2
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hs.1] using hs.2.trans_lt htδ
    have hγdom : MapsTo (fun s ↦ γ (y,s)) (Icc 0 t) (criticalPhaseDomain W) :=
      fun s hs ↦ hrange (hDJ (hseg s hs)).2
    have ht₀ : (y,0) ∈ J := hDJ (hseg 0 ⟨le_rfl,ht⟩)
    have hyW : y ∈ W := ht₀.1.1
    have h₀ := hstart y ht₀
    have hpos : 0< a y := (heq y hyW).symm ▸ ha y hyW
    have hinv := critical_phase_invariants hW hC hQ hγdom (fun s hs ↦ hdot (y,s) (hDJ (hseg s hs)))
      (by rw [h₀]; exact hpos.ne') (by rw [h₀]; exact (hm y hyW).1) (by rw [h₀]; exact hmax y hyW)
      t ⟨ht,le_rfl⟩
    rw [h₀] at hinv
    change (γ (y,t)).2=a y ∧ ‖Y (y,t)‖=1 ∧ K (C (X (y,t))) (Y (y,t)) (Y (y,t))=a y • Y (y,t) at hinv
    obtain ⟨hs,hu,hcr⟩ := hinv
    have hsep : a y=amplitude (C (X (y,t))) := (hMN (hsub hyt)).1 (Y (y,t)) hu hcr
    refine ⟨(hγdom (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)).1,hu,hsep ▸ hpos,?_,?_⟩
    · rw [directionProfile_apply,hcr,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,hsep]
    · rw [← hsep,← hs]
      exact hasDerivAt_second_projection (hasDerivAt_first_projection (hdot (y,t) (hDJ hyt)))

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

namespace LiftedSection
variable (S : LiftedSection d)

theorem stationaryMaximum {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ᶠ q in 𝓝 p, S.Maximizes q) :
    StationaryMaximum S.field p := by
  have he := S.unit p hp
  have ha := amplitude_eq_of_unit_max he (S.positive p hp).le hm.self_of_nhds rfl
  refine ⟨S.axis p,by simp [mem_closedBall,dist_zero_right,he],?_,?_⟩
  · rw [ha,directionProfile_apply]
    rfl
  · intro l
    have h := sectionValue_gradient S.isOpen S.smooth S.smoothAxis S.unit hp (S.critical p hp) l
    change ⟪gradient S.a p,l⟫_ℝ = _ at h
    rw [S.gradient_zero hp hm,inner_zero_left] at h
    simpa only [directionProfile_apply] using h.symm

end LiftedSection

def HasMaximizingSection (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∃ S : LiftedSection d, S.field=C ∧ p ∈ S.domain ∧ ∀ q ∈ S.domain, S.Maximizes q

theorem HasMaximizingSection.stationary {C : (Space d) → (Cubic d)} {p : (Space d)} (h : HasMaximizingSection C p) :
    StationaryMaximum C p := by
  obtain ⟨S,rfl,hp,hm⟩ := h
  exact S.stationaryMaximum hp ((show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hp).mono hm)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem MaximizingCharacteristics.exists_section {W : Set (Space d)} {C : (Space d) → (Cubic d)} {p : (Space d)}
    (H : MaximizingCharacteristics W C p) (hC : ContDiffOn ℝ ∞ C W) (heq : MidpointJetEquations W C) :
    ∃ x ∈ W, HasMaximizingSection C x := by
  let v := H.axis (p,0)
  let T := transverseCoordinates p v
  let X := H.position ∘ T
  let e := H.axis ∘ T
  let R := T ⁻¹' H.domain
  have hT := contDiff_transverseCoordinates p v
  have hR : IsOpen R := H.isOpen.preimage hT.continuous
  have hpR : p ∈ R := by change transverseCoordinates p v p ∈ H.domain; rw [transverseCoordinates_center]; exact H.center
  have hX : ContDiffOn ℝ ∞ X R := H.smoothPosition.comp hT.contDiffOn (fun _ h ↦ h)
  have he : ContDiffOn ℝ ∞ e R := H.smoothAxis.comp hT.contDiffOn (fun _ h ↦ h)
  have hstart : ∀ᶠ y in 𝓝 p, H.position (y,0)=y := by
    have hnear : ∀ᶠ y in 𝓝 p, (y,(0:ℝ)) ∈ H.domain :=
      (continuous_id.prodMk continuous_const).continuousAt (H.isOpen.mem_nhds H.center)
    exact hnear.mono H.initial
  have hcen : fderiv ℝ X p=ContinuousLinearMap.id ℝ (Space d) := transverse_initial_derivative
    ((H.smoothPosition.contDiffAt (H.isOpen.mem_nhds H.center)).differentiableAt (by simp)) hstart (H.velocity _ H.center)
  let N := R ∩ fderiv ℝ X ⁻¹' {L : (Space d) →L[ℝ] (Space d) | L.IsInvertible}
  have hN : IsOpen N := (hX.continuousOn_fderiv_of_isOpen hR (by simp)).isOpen_inter_preimage hR
    ContinuousLinearEquiv.isOpen
  have hpN : p ∈ N := by
    refine ⟨hpR,?_⟩
    change (fderiv ℝ X p).IsInvertible
    rw [hcen]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Space d),rfl⟩
  let B := N ∩ (fun y ↦ (T y).2) ⁻¹' Ioi 0
  have hB : IsOpen B := hN.inter (isOpen_Ioi.preimage (continuous_snd.comp hT.continuous))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hpN)
  let s := δ/2
  have hs : 0< s := half_pos hδ
  let y₀ := p+s • v
  have hyN : y₀ ∈ N := hball (by
    simp only [y₀,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,H.unitCenter,v,mul_one]
    exact half_lt_self hδ)
  have hyB : y₀ ∈ B := by
    refine ⟨hyN,?_⟩
    change 0<(transverseCoordinates p v (p+s • v)).2
    have hv : transverseLinear v v=(0,1) := transverseLinear_axis H.unitCenter
    simpa [transverseCoordinates,map_smul,hv] using hs
  have hBR : B ⊆ R := fun _ h ↦ h.1.1
  obtain ⟨V,r,hV,hbase,_,hr,hinv⟩ := smooth_spatial_inverse hB (hX.mono hBR) hyB hyN.2
  let axis := e ∘ r
  have hrR : MapsTo r V R := fun q hq ↦ hBR (hinv q hq).1
  have haxis : ContDiffOn ℝ ∞ axis V := he.comp hr hrR
  have hprop (q : (Space d)) (hq : q ∈ V) :
      q ∈ W ∧ ‖axis q‖=1 ∧ 0< amplitude (C q) ∧ directionProfile (axis q) (C q)=amplitude (C q) := by
    obtain ⟨hb,hpos,_⟩ := hinv q hq
    obtain ⟨hW,hu,ha,hc,_⟩ := H.forward (T (r q)) (hrR hq) (le_of_lt hb.2)
    change X (r q) ∈ W at hW
    change 0< amplitude (C (X (r q))) at ha
    change directionProfile (axis q) (C (X (r q)))=amplitude (C (X (r q))) at hc
    rw [hpos] at hW ha hc
    exact ⟨hW,hu,ha,hc⟩
  have value (q : (Space d)) (hq : q ∈ V) : sectionValue C axis q=amplitude (C q) :=
    (directionProfile_apply (axis q) (C q)).symm.trans (hprop q hq).2.2.2
  have hVW : V ⊆ W := fun q hq ↦ (hprop q hq).1
  have hub (q : (Space d)) (hq : q ∈ V) (z : (Space d)) (hz : ‖z‖=1) : ⟪K (C q) z z,z⟫_ℝ ≤ sectionValue C axis q := by
    rw [value q hq,← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) _
  have hlift (q : (Space d)) (hq : q ∈ V) :
      fderiv ℝ axis q (axis q)=liftStep (sectionValue C axis q) (fderiv ℝ C q) (axis q) := by
    obtain ⟨hb,hx,hreg⟩ := hinv q hq
    have hy := hrR hq
    have hZ := (H.smoothPosition.contDiffAt (H.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hY := (H.smoothAxis.contDiffAt (H.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hxv : fderiv ℝ X (r q) v=axis q := transverse_axial_derivative H.unitCenter hZ (H.velocity _ hy)
    have hd := (hr.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    have hDX := (hX.contDiffAt (hR.mem_nhds hy)).differentiableAt (by simp)
    have hid : HasFDerivAt (X ∘ r) (ContinuousLinearMap.id ℝ (Space d)) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 q, y ∈ V from hV.mem_nhds hq).mono
        (fun y hy' ↦ (hinv y hy').2.1))
    have hprod := (hDX.hasFDerivAt.comp q hd.hasFDerivAt).unique hid
    have hdr : fderiv ℝ r q (axis q)=v := hreg.injective
      ((congrArg (fun L : (Space d) →L[ℝ] (Space d) ↦ L (axis q)) hprod).trans hxv.symm)
    have hDy := (he.contDiffAt (hR.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (e ∘ r) q (axis q)=_
    rw [(hDy.hasFDerivAt.comp q hd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,hdr,value q hq]
    have ht := (H.forward (T (r q)) hy (le_of_lt hb.2)).2.2.2.2
    have hey := transverse_axial_derivative H.unitCenter hY ht
    change fderiv ℝ e (r q) v=liftStep (amplitude (C (X (r q)))) (fderiv ℝ C (X (r q))) (axis q) at hey
    rwa [hx] at hey
  let S : LiftedSection d := {
    domain := V, field := C, axis := axis, isOpen := hV, smooth := hC.mono hVW, smoothAxis := haxis
    equations := heq.mono hVW, unit := fun q hq ↦ (hprop q hq).2.1
    critical := fun q hq ↦ maximizing_axis_product ((value q hq).symm ▸ (hprop q hq).2.2.1.le)
      (hub q hq) (hprop q hq).2.1 rfl
    positive := fun q hq ↦ (value q hq).symm ▸ (hprop q hq).2.2.1
    lift := hlift }
  exact ⟨X y₀,hVW hbase,S,rfl,hbase,hub⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem exists_maximizing_section_on_subpatch {W : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hW : IsOpen W) (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) (hQ : MidpointJetEquations W C)
    (ha : ∀ x ∈ W, 0< amplitude (C x)) : ∃ x ∈ W, HasMaximizingSection C x := by
  obtain ⟨U,e,hU,hnU,hUW,he,hm⟩ := smooth_maximizing_direction_on_subpatch hW hn hC ha
  obtain ⟨p,hp,hgap⟩ := spherical_critical_value_gap hU hnU (hC.mono hUW)
  obtain ⟨H⟩ := maximizing_characteristics_at hU (hC.mono hUW) (hQ.mono hUW).quartic he
    (fun x hx ↦ ha x (hUW hx)) hm hp hgap
  obtain ⟨x,hx,hs⟩ := H.exists_section (hC.mono hUW) (hQ.mono hUW)
  exact ⟨x,hUW hx,hs⟩

end EuclideanMidpointRigidity

end
end


noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

/-- The fourth and sixth midpoint identities supply stationary maximizing directions densely. -/
theorem dense_stationaryMaximum_of_midpoint_jets {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (jets : MidpointJetEquations Ω C) :
    Dense {p : Ω | StationaryMaximum C p} := by
  apply dense_iff_inter_open.mpr
  intro U hU hnU
  let W := ((↑) : Ω → Space d) '' U
  have hW : IsOpen W := hΩ.isOpenMap_subtype_val _ hU
  have sub : W ⊆ Ω := by rintro _ ⟨x, _, rfl⟩; exact x.property
  by_cases hz : ∃ x ∈ W, C x = 0
  · obtain ⟨x, ⟨p, hp, rfl⟩, he⟩ := hz
    exact ⟨p, hp, stationaryMaximum_of_amplitude_zero ((amplitude_eq_zero_iff _).mpr he)⟩
  · have pos (x : Space d) (hx : x ∈ W) : 0 < amplitude (C x) := by
      refine lt_of_le_of_ne (amplitude_nonneg _) (fun eq ↦ hz ⟨x, hx, ?_⟩)
      exact (amplitude_eq_zero_iff _).mp eq.symm
    obtain ⟨x, ⟨p, hp, rfl⟩, sectionAt⟩ :=
      exists_maximizing_section_on_subpatch hW (hnU.image _) (hC.mono sub) (jets.mono sub) pos
    exact ⟨p, hp, sectionAt.stationary⟩


theorem scalar_amplitude_of_midpoint_jets {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (jets : MidpointJetEquations Ω C) : ∃ a : ℝ, ∀ p ∈ Ω, amplitude (C p) = a :=
  amplitude_constant_of_dense_stationaryMaximum hΩ conn hC
    (dense_stationaryMaximum_of_midpoint_jets hΩ hC jets)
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
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
def JetScalarAmplitudeLaw : Prop :=
  ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a

end EuclideanMidpointRigidity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K MidpointJetEquations amplitude directionProfile_apply
  JetScalarAmplitudeLaw cubicNormedAddCommGroup cubicNormedSpace)
namespace MidpointCatalogJets

/-- The universal scalar amplitude law stated with the catalog's unbundled tensors. -/
def RawScalarJetAmplitudeLaw : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsPreconnected Ω → ContDiffOn ℝ ∞ B Ω → (∀ p ∈ Ω, CubicSymmetric (B p)) →
    (∀ p ∈ Ω, ∀ h : Space d, quarticTensor B p h = 0) →
    (∀ p ∈ Ω, ∀ h : Space d, sixthTensor B p h = 0) →
    ∃ a : ℝ, ∀ p ∈ Ω, sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) = a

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

/-- Lift an arbitrary raw symmetric field locally, including its Fréchet derivatives.
The scalar envelope law for bundled cubic-valued fields then applies to the catalog field. -/
theorem raw_scalar_law_of_native (native : JetScalarAmplitudeLaw) : RawScalarJetAmplitudeLaw := by
  intro d Ω B hΩ connected smooth sym fourth sixth
  obtain ⟨F, smoothF, agree⟩ :=
    MidpointCatalogBridge.smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
      smooth (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (sym q hq))
  let L := tensorMap d
  have germ (p : Space d) (hp : p ∈ Ω) : L ∘ F =ᶠ[𝓝 p] B :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ω from hΩ.mem_nhds hp).mono fun x hx ↦ agree x hx
  have coeff (p : Space d) (hp : p ∈ Ω) (v : Space d) :
      fderiv ℝ B p v = (fderiv ℝ F p v : Cubic d).val :=
    (DFunLike.congr_fun ((germ p hp).fderiv_eq (𝕜 := ℝ)).symm v).trans
      (@linear_fderiv_value (Space d) (Cubic d) (ConnectionTensor d) _ _
        (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _ L F p v
        (smoothF.contDiffAt (hΩ.mem_nhds hp)))
  have nativeFourth : EuclideanMidpointRigidity.QuarticOn Ω F := by
    intro p hp h
    have eq := fourth p hp h
    simp only [quarticTensor, coeff p hp] at eq
    rw [← agree p hp] at eq
    exact eq
  have jets : MidpointJetEquations Ω F :=
    ⟨nativeFourth, fun {p} hp h ↦
      (EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L
        (fun _ _ _ ↦ rfl) F p h (smoothF.contDiffAt (hΩ.mem_nhds hp))).trans
        ((sixthTensor_congr (germ p hp) h).trans (sixth p hp h))⟩
  obtain ⟨a, height⟩ := native d Ω F hΩ connected smoothF jets
  refine ⟨a, ?_⟩
  intro p hp
  have level : amplitude (F p) =
      sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, K, agree p hp]
  exact level.symm.trans (height p hp)

theorem raw_scalar_amplitude_of_midpoint_jets : RawScalarJetAmplitudeLaw :=
  raw_scalar_law_of_native fun _ _ _ hΩ connected smooth jets ↦
    EuclideanMidpointRigidity.scalar_amplitude_of_midpoint_jets hΩ connected smooth jets

end MidpointCatalogJets
end

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K amplitude amplitude_nonneg amplitude_eq_zero_iff
  directionProfile_apply)
open MidpointCatalogJets

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H1_R1.H2 := by
  intro d Ω B hΩ connected smooth sym fourth sixth
  have rawFourth : ∀ p ∈ Ω, ∀ h : Space d, quarticTensor B p h = 0 := by
    intro p hp h
    simpa only [quarticTensor] using fourth p hp h
  have rawSixth : ∀ p ∈ Ω, ∀ h : Space d, sixthTensor B p h = 0 := by
    intro p hp h
    have actual := sixth p hp h
    refine (registeredLiteralSixth_iff B p h).mp ?_
    extract_lets -descend +merge +useContext at actual
    extract_lets -descend +merge +useContext
    exact actual
  obtain ⟨a, height⟩ := raw_scalar_amplitude_of_midpoint_jets d Ω B hΩ
    connected.isPreconnected smooth sym rawFourth rawSixth
  by_cases positive : 0 < a
  · exact Or.inr ⟨a, positive, height⟩
  · obtain ⟨F, _, agree⟩ :=
      MidpointCatalogBridge.smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
        smooth (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (sym q hq))
    have level (p : Space d) (hp : p ∈ Ω) : amplitude (F p) = a := by
      calc
        _ = sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) := by
          simp only [amplitude, directionProfile_apply, K, agree p hp]
        _ = a := height p hp
    obtain ⟨p, hp⟩ := connected.nonempty
    have nonnegative : 0 ≤ a := (level p hp) ▸ amplitude_nonneg (F p)
    have zero : a = 0 := le_antisymm (le_of_not_gt positive) nonnegative
    left
    intro q hq
    have vanish : F q = 0 := (amplitude_eq_zero_iff _).mp ((level q hq).trans zero)
    exact (agree q hq).symm.trans (congrArg (fun c : Cubic d ↦ c.val) vanish)
end
