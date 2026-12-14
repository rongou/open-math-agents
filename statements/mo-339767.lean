import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Which Tetrahedra Are Scissor Congruent to a Cube? (MO 339767)

We formalize the Euclidean Dehn invariant
$$D(T) = \sum_{e} \ell_e \otimes (\alpha_e \bmod 2\pi\mathbb{Z})
  \in \mathbb{R} \otimes_{\mathbb{Z}} (\mathbb{R} / 2\pi\mathbb{Z})$$
and the rational angle rank
$$r(T) = \dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}\{\alpha_1, \dots, \alpha_6, \pi\}$$
for Euclidean tetrahedra $T \subset \mathbb{R}^3$ given by four vertices, with edge lengths and
dihedral angles computed directly from the 3D Euclidean inner product and cross product.

We prove:
1. For every tetrahedron $T$, $1 \le r(T) \le 7$, $r(T) = 1$ iff every dihedral angle is a rational
   multiple of $\pi$, and $r(T) = 1$ implies $D(T) = 0$.
2. The Kuhn cube-corner orthoscheme `hillTet 0` is non-degenerate with $r(T) = 1$ and $D(T) = 0$.
3. Hill's continuous 1-parameter family `hillTet c` ($c \in (-1/2, 1)$) consists of pairwise
   non-similar non-degenerate tetrahedra with $D(\mathrm{hillTet}(c)) = 0$ for all $c$.
4. The Hill tetrahedra `hillTet (1/2)` and `hillTet (-1/4)` have irrational dihedral angles
   ($r(T) = 2$) yet vanishing Dehn invariant $D(T) = 0$.
5. The regular tetrahedron `regularTet` has all edges $\sqrt{2}$, all dihedral angles
   $\arccos(1/3)$, $r(T) = 2$, and non-vanishing Dehn invariant $D(T) \ne 0$.
-/

namespace OMA.S_mo_339767

open scoped TensorProduct

abbrev Vec3 : Type := ℝ × ℝ × ℝ

def vecSub (u v : Vec3) : Vec3 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

noncomputable def norm3 (u : Vec3) : ℝ :=
  Real.sqrt (dot3 u u)

def det3 (u v w : Vec3) : ℝ :=
  dot3 u (cross3 v w)

structure Tetrahedron where
  v0 : Vec3
  v1 : Vec3
  v2 : Vec3
  v3 : Vec3

def vert (T : Tetrahedron) : Fin 4 → Vec3
  | 0 => T.v0
  | 1 => T.v1
  | 2 => T.v2
  | 3 => T.v3

def isNonDegenerate (T : Tetrahedron) : Prop :=
  det3 (vecSub T.v1 T.v0) (vecSub T.v2 T.v0) (vecSub T.v3 T.v0) ≠ 0

def edgePairs : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

def edgeOpp : Fin 6 → Fin 4 × Fin 4
  | 0 => (2, 3)
  | 1 => (1, 3)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | 5 => (0, 1)

def faceVerts : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

noncomputable def edgeLength (T : Tetrahedron) (e : Fin 6) : ℝ :=
  norm3 (vecSub (vert T (edgePairs e).2) (vert T (edgePairs e).1))

noncomputable def faceNormal (T : Tetrahedron) (i : Fin 4) : Vec3 :=
  let (a, b, c) := faceVerts i
  let n := cross3 (vecSub (vert T b) (vert T a)) (vecSub (vert T c) (vert T a))
  if 0 < dot3 n (vecSub (vert T i) (vert T a)) then (-n.1, -n.2.1, -n.2.2) else n

noncomputable def dihedralAngle (T : Tetrahedron) (e : Fin 6) : ℝ :=
  let n1 := faceNormal T (edgeOpp e).1
  let n2 := faceNormal T (edgeOpp e).2
  Real.arccos (-(dot3 n1 n2) / (norm3 n1 * norm3 n2))

abbrev AngleQuot : Type :=
  ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi)

noncomputable def dehnInvariant (T : Tetrahedron) : ℝ ⊗[ℤ] AngleQuot :=
  ∑ e : Fin 6, edgeLength T e ⊗ₜ[ℤ] (QuotientAddGroup.mk (dihedralAngle T e))

noncomputable def angleRank (T : Tetrahedron) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}))

noncomputable def hillTet (c : ℝ) : Tetrahedron :=
  let u := (Real.sqrt (1 + 2 * c) + 2 * Real.sqrt (1 - c)) / 3
  let v := (Real.sqrt (1 + 2 * c) - Real.sqrt (1 - c)) / 3
  { v0 := (0, 0, 0)
    v1 := (u, v, v)
    v2 := (u + v, u + v, 2 * v)
    v3 := (u + 2 * v, u + 2 * v, u + 2 * v) }

def regularTet : Tetrahedron :=
  { v0 := (0, 0, 0)
    v1 := (1, 1, 0)
    v2 := (1, 0, 1)
    v3 := (0, 1, 1) }

theorem main :
    (∀ T : Tetrahedron,
      1 ≤ angleRank T ∧ angleRank T ≤ 7 ∧
      (angleRank T = 1 ↔ ∀ e : Fin 6, ∃ q : ℚ, dihedralAngle T e = (q : ℝ) * Real.pi) ∧
      (angleRank T = 1 → dehnInvariant T = 0)) ∧
    (isNonDegenerate (hillTet 0) ∧
      angleRank (hillTet 0) = 1 ∧
      dehnInvariant (hillTet 0) = 0) ∧
    ((∀ c : ℝ, -(1 / 2 : ℝ) < c → c < 1 →
      isNonDegenerate (hillTet c) ∧
      edgeLength (hillTet c) 0 = 1 ∧
      edgeLength (hillTet c) 3 = 1 ∧
      edgeLength (hillTet c) 5 = 1 ∧
      edgeLength (hillTet c) 1 = Real.sqrt (2 + 2 * c) ∧
      edgeLength (hillTet c) 4 = Real.sqrt (2 + 2 * c) ∧
      edgeLength (hillTet c) 2 = Real.sqrt (3 + 6 * c) ∧
      dihedralAngle (hillTet c) 1 = Real.pi / 2 ∧
      dihedralAngle (hillTet c) 4 = Real.pi / 2 ∧
      dihedralAngle (hillTet c) 2 = Real.pi / 3 ∧
      dihedralAngle (hillTet c) 0 = dihedralAngle (hillTet c) 5 ∧
      dihedralAngle (hillTet c) 3 = Real.pi - 2 * dihedralAngle (hillTet c) 0 ∧
      dehnInvariant (hillTet c) = 0) ∧
      (∀ c₁ c₂ : ℝ, -(1 / 2 : ℝ) < c₁ → c₁ < c₂ → c₂ < 1 →
        edgeLength (hillTet c₁) 2 / edgeLength (hillTet c₁) 0 <
          edgeLength (hillTet c₂) 2 / edgeLength (hillTet c₂) 0)) ∧
    ((angleRank (hillTet (1 / 2)) = 2 ∧ dehnInvariant (hillTet (1 / 2)) = 0) ∧
      (angleRank (hillTet (-(1 / 4))) = 2 ∧ dehnInvariant (hillTet (-(1 / 4))) = 0)) ∧
    (isNonDegenerate regularTet ∧
      (∀ e : Fin 6, edgeLength regularTet e = Real.sqrt 2 ∧
        dihedralAngle regularTet e = Real.arccos (1 / 3)) ∧
      angleRank regularTet = 2 ∧
      dehnInvariant regularTet ≠ 0) := by
  sorry

end OMA.S_mo_339767
