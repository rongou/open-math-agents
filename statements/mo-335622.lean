import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_335622

open Finset

/-!
# Strongly Simply Connected Quiver Algebras (MO 335622)

Formalization of:
1. Triangular bound quiver data `(a, r)` on `Fin n`, convex (path-closed) subcategories,
   the Tits quadratic form `q_A`, positive roots, and weak positivity.
2. Normalized 1-cocycles / derivations and inner derivations (`HH^1 = 0`) for schurian
   triangular bound quivers with commutativity relations.
3. Resolution of Question 1 (simply connected vs. strongly simply connected):
   - No 2-vertex Kronecker obstruction (`a i j ≥ 2`) or 4-cycle crown (`A~_3`) can
     occur in a weakly positive (hence representation-finite) algebra.
   - Explicit 5-vertex triangular algebra `A = kQ/I` with `I = ⟨αβ - γδ, αλ - γμ⟩`
     that has `HH^1(A) = 0` over every field `k`, yet fails strong simple connectedness
     via a convex 4-cycle subcategory `{0, 1, 2, 4}` with `HH^1 ≠ 0` and `q_A(d) = 0`.
   - Explicit strongly simply connected representation-finite algebra (4-vertex
     commutative square `D_4`): `HH^1 = 0` on all convex subcategories, `q_A` weakly
     positive, and complete classification of its positive roots.
4. Resolution of Question 2 (fast test):
   - Convex-hereditariness of weak positivity and `HH^1 = 0` for tree quivers.
-/

def IsTriangular {n : ℕ} (a : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, j ≤ i → a i j = 0

def HasEdge {n : ℕ} (a : Fin n → Fin n → ℕ) (i j : Fin n) : Prop :=
  0 < a i j

def Reachable {n : ℕ} (a : Fin n → Fin n → ℕ) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (HasEdge a)

def IsConvex {n : ℕ} (a : Fin n → Fin n → ℕ) (J : Finset (Fin n)) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, ∀ j : Fin n, Reachable a i j → Reachable a j k → j ∈ J

def titsForm {n : ℕ} (a r : Fin n → Fin n → ℕ) (d : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, d i ^ 2) -
  (∑ i : Fin n, ∑ j : Fin n, (a i j : ℤ) * d i * d j) +
  (∑ i : Fin n, ∑ j : Fin n, (r i j : ℤ) * d i * d j)

def IsWeaklyPositive {n : ℕ} (a r : Fin n → Fin n → ℕ) : Prop :=
  ∀ d : Fin n → ℕ, (∃ i : Fin n, 0 < d i) → 0 < titsForm a r (fun i => (d i : ℤ))

def IsPositiveRoot {n : ℕ} (a r : Fin n → Fin n → ℕ) (d : Fin n → ℕ) : Prop :=
  (∃ i : Fin n, 0 < d i) ∧ titsForm a r (fun i => (d i : ℤ)) = 1

def restrictArrows {n : ℕ} (a : Fin n → Fin n → ℕ) (J : Finset (Fin n)) :
    Fin n → Fin n → ℕ :=
  fun i j => if i ∈ J ∧ j ∈ J then a i j else 0

-- 5-vertex simply connected (HH^1 = 0) but not strongly simply connected algebra:
-- Vertices: 0, 1, 2, 3, 4 (topological order: 0,4 -> 1,2 -> 3)
-- Arrows: 0->1, 0->2, 4->1, 4->2, 1->3, 2->3
-- Relations: r(0,3) = 1 (αβ = γδ), r(4,3) = 1 (αλ = γμ)
def ex5Arrows (i j : Fin 5) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 4 ∧ j = 1) ∨
     (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) then 1 else 0

def ex5Rels (i j : Fin 5) : ℕ :=
  if (i = 0 ∧ j = 3) ∨ (i = 4 ∧ j = 3) then 1 else 0

def IsEx5Deriv (k : Type) [Field k] (c01 c02 c41 c42 c13 c23 : k) : Prop :=
  c13 + c01 = c23 + c02 ∧ c13 + c41 = c23 + c42

def IsEx5Inner (k : Type) [Field k] (c01 c02 c41 c42 c13 c23 : k) : Prop :=
  ∃ z0 z1 z2 z3 z4 : k,
    c01 = z1 - z0 ∧ c02 = z2 - z0 ∧ c41 = z1 - z4 ∧
    c42 = z2 - z4 ∧ c13 = z3 - z1 ∧ c23 = z3 - z2

def IsEx5SubInner (k : Type) [Field k] (c01 c02 c41 c42 : k) : Prop :=
  ∃ z0 z1 z2 z4 : k,
    c01 = z1 - z0 ∧ c02 = z2 - z0 ∧ c41 = z1 - z4 ∧ c42 = z2 - z4

-- 4-vertex commutative square (D_4): 0 -> 1 -> 3, 0 -> 2 -> 3, r(0,3) = 1
def sq4Arrows (i j : Fin 4) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) then 1 else 0

def sq4Rels (i j : Fin 4) : ℕ :=
  if i = 0 ∧ j = 3 then 1 else 0

def IsSq4Deriv (k : Type) [Field k] (c01 c02 c13 c23 : k) : Prop :=
  c13 + c01 = c23 + c02

def IsSq4Inner (k : Type) [Field k] (c01 c02 c13 c23 : k) : Prop :=
  ∃ z0 z1 z2 z3 : k,
    c01 = z1 - z0 ∧ c02 = z2 - z0 ∧ c13 = z3 - z1 ∧ c23 = z3 - z2

-- Tree quiver HH^1 = 0: every 1-cocycle on a directed tree (with parent p(i) < i for i > 0)
-- is a coboundary (inner derivation).
def IsTreeInner (k : Type) [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (c : Fin (n + 1) → k) : Prop :=
  ∃ z : Fin (n + 1) → k, ∀ i : Fin (n + 1), i ≠ 0 → c i = z i - z (p i)

theorem main :
    -- 1. Convex restriction preserves the Tits form on supported vectors
    (∀ {n : ℕ} (a r : Fin n → Fin n → ℕ) (J : Finset (Fin n)) (d : Fin n → ℤ),
      (∀ i : Fin n, i ∉ J → d i = 0) →
      titsForm (restrictArrows a J) (restrictArrows r J) d = titsForm a r d) ∧
    -- 2. Kronecker obstruction: a(i,j) ≥ 2 with r(i,j) = 0 violates weak positivity
    (∀ {n : ℕ} (a r : Fin n → Fin n → ℕ) (i j : Fin n),
      i ≠ j → a i i = 0 → a j j = 0 → a j i = 0 → 2 ≤ a i j → r i i = 0 → r j j = 0 → r i j = 0 → r j i = 0 →
      ¬ IsWeaklyPositive a r) ∧
    -- 3. 5-vertex algebra A = kQ/I: HH^1(A) = 0 over every field k,
    --    yet {0,1,2,4} is convex, has HH^1 ≠ 0, and q_A(1,1,1,0,1) = 0 (not weakly positive)
    (∀ (k : Type) [Field k] (c01 c02 c41 c42 c13 c23 : k),
      IsEx5Deriv k c01 c02 c41 c42 c13 c23 →
      IsEx5Inner k c01 c02 c41 c42 c13 c23) ∧
    (IsConvex ex5Arrows ({0, 1, 2, 4} : Finset (Fin 5)) ∧
      (∀ (k : Type) [Field k], ¬ IsEx5SubInner k (1 : k) 0 0 0) ∧
      ¬ IsWeaklyPositive ex5Arrows ex5Rels) ∧
    -- 4. 4-vertex commutative square D_4: triangular, HH^1 = 0, and weakly positive
    (IsTriangular sq4Arrows ∧
      (∀ (k : Type) [Field k] (c01 c02 c13 c23 : k),
        IsSq4Deriv k c01 c02 c13 c23 → IsSq4Inner k c01 c02 c13 c23) ∧
      IsWeaklyPositive sq4Arrows sq4Rels ∧
      (∀ d : Fin 4 → ℕ, IsPositiveRoot sq4Arrows sq4Rels d →
        d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ d 2 ≤ 1 ∧ d 3 ≤ 1)) ∧
    -- 5. General tree HH^1 = 0 test: any cocycle on a rooted tree is inner
    (∀ (k : Type) [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
      (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (c : Fin (n + 1) → k),
      IsTreeInner k p c) := by
  sorry

end OMA.S_mo_335622
