import OMAStatements.S_mo_382335
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_382335_R1

open OMA.S_mo_382335

/-- The four bounded-graph calculations, still polynomial identities in arbitrary integers. -/
def H1 : Prop :=
  (∀ x0 x1 x2 : Int,
    spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) =
      4 * (x0 - x1) * (x0 - x2) * (x1 - x2) ∧
    spinorIG 3 [(0, 1), (0, 2)] (vec3 x0 x1 x2) =
      2 * (x0 - x1) * (x0 - x2)) ∧
  (∀ x0 x1 x2 x3 : Int,
    spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
      144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3) ∧
    spinorIG 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (vec4 x0 x1 x2 x3) =
      16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
      2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
      16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
      40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
      16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
      2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
      16 * x2 ^ 2 * x3 ^ 2)

/-- General contraction identity and laws for orientations and coordinate changes. -/
def H2 : Prop :=
  (∀ n edges, isValidGraph n edges → ∀ x y : Nat → Int,
    spinorIGHom n edges x y = permIGHom n edges x y) ∧
  (∀ n pre i j post, isValidGraph n (pre ++ (i, j) :: post) → ∀ x y : Nat → Int,
    spinorIGHom n (pre ++ (j, i) :: post) x y = -spinorIGHom n (pre ++ (i, j) :: post) x y) ∧
  (∀ n edges, isValidGraph n edges → ∀ (c t : Int) (x : Nat → Int),
    spinorIG n edges (fun v => c * x v) = c ^ edges.length * spinorIG n edges x ∧
    spinorIG n edges (fun v => x v + t) = spinorIG n edges x) ∧
  (∀ n edges, isValidGraph n edges → ∀ (a b c d : Int) (x y : Nat → Int),
    spinorIGHom n edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * spinorIGHom n edges x y ∧
    jGraphHom edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * jGraphHom edges x y) ∧
  (∀ n edges, isValidGraph n edges → ∀ (lam x y : Nat → Int),
    spinorIGHom n edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        spinorIGHom n edges x y ∧
    jGraphHom edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        jGraphHom edges x y)

/-- Behavior of the homogeneous polynomial under relabeling and disjoint union. -/
def H3 : Prop :=
  (∀ n edges σ σInv, isValidGraph n edges → isGraphAuto n edges σ σInv → ∀ x y : Nat → Int,
    spinorIGHom n edges (fun v => x (σ v)) (fun v => y (σ v)) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIGHom n edges x y) ∧
  (∀ n1 n2 edges1 edges2, isValidGraph n1 edges1 → isValidGraph n2 edges2 → ∀ x y : Nat → Int,
    spinorIGHom (n1 + n2) (disjointUnionEdges n1 edges1 edges2) x y =
      spinorIGHom n1 edges1 x y *
      spinorIGHom n2 edges2 (fun v => x (v + n1)) (fun v => y (v + n1)))

/-- The complete-graph assertions in arbitrary size, unlike the fixed examples. -/
def H4 : Prop :=
  (∀ n, isValidGraph n (completeEdges n)) ∧
  (∀ n u v, u < v → v < n → ∀ x : Nat → Int,
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 ∧
    spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      -spinorIG n (completeEdges n) x ∧
    (x u = x v → spinorIG n (completeEdges n) x = 0))

-- The affine polynomial is the homogeneous polynomial with first coordinates all one.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382335.main := by
  intro examples coord structural complete
  rcases coord with ⟨contraction, orientation, affine, matrix, scaling⟩
  rcases structural with ⟨auto, union⟩
  rcases complete with ⟨valid, alternate⟩
  rcases examples with ⟨three, four⟩
  refine ⟨?_, ?_, affine, matrix, scaling, ?_, ?_, valid, alternate, three, four⟩
  · intro n edges h x y
    exact ⟨contraction n edges h x y, contraction n edges h (fun _ => 1) x⟩
  · intro n pre i j post h x y
    exact ⟨orientation n pre i j post h x y, orientation n pre i j post h (fun _ => 1) x⟩
  · intro n edges σ σInv h hσ x y
    exact ⟨auto n edges σ σInv h hσ x y, auto n edges σ σInv h hσ (fun _ => 1) x⟩
  · intro n1 n2 edges1 edges2 h1 h2 x y
    exact ⟨union n1 n2 edges1 edges2 h1 h2 x y, union n1 n2 edges1 edges2 h1 h2 (fun _ => 1) x⟩

end OMA.R_mo_382335_R1
