import Mathlib.Tactic.Ring

namespace OMA.S_mo_506423

/-!
# Explicit Crepant Resolution of the Elliptic Threefold y^2 = x^3 + u^4 x + u^5 v (mo-506423)

Let X in A^4 be the hypersurface defined by y^2 = x^3 + u^4 x + u^5 v over a field K
of characteristic different from 2 and 3 (in particular over C).
We formalize:
1. The exact singular locus Sing(X) = {x = y = u = 0}.
2. Existence of a complete finite iterated codimension-3 blowup tree T of A^4
   and explicit affine chart equations, morphisms, and exceptional divisor factors
   giving a smooth crepant resolution of X:
   - each chart morphism factors identically as the blowup chain of its leaf in T,
   - every chart hypersurface is smooth by the Jacobian criterion,
   - the Weierstrass equation pulls back to exc * eq on every chart,
   - the 4x4 Jacobian determinant of each chart morphism equals +- exc identically
     (exact Poincare residue crepant condition pi^*(omega_X) = +- omega_{X~}),
   - every smooth point of X lifts with nonvanishing exc (birational isomorphism),
   - every point of X (including all singular points) lies in the image of the resolution.
-/

inductive Expr4 where
  | const : Int → Expr4
  | var : Fin 4 → Expr4
  | add : Expr4 → Expr4 → Expr4
  | sub : Expr4 → Expr4 → Expr4
  | mul : Expr4 → Expr4 → Expr4
  | pow : Expr4 → Nat → Expr4

def eval4 {K : Type*} [CommRing K] : Expr4 → (Fin 4 → K) → K
  | .const c, _ => (c : K)
  | .var i, p => p i
  | .add a b, p => eval4 a p + eval4 b p
  | .sub a b, p => eval4 a p - eval4 b p
  | .mul a b, p => eval4 a p * eval4 b p
  | .pow a n, p => (eval4 a p) ^ n

def pderiv (i : Fin 4) : Expr4 → Expr4
  | .const _ => .const 0
  | .var j => if i = j then .const 1 else .const 0
  | .add a b => .add (pderiv i a) (pderiv i b)
  | .sub a b => .sub (pderiv i a) (pderiv i b)
  | .mul a b => .add (.mul (pderiv i a) b) (.mul a (pderiv i b))
  | .pow a n =>
    match n with
    | 0 => .const 0
    | k + 1 => .mul (.mul (.const (k + 1 : Int)) (.pow a k)) (pderiv i a)

def det3 {K : Type*} [CommRing K] (M : Fin 3 → Fin 3 → K) : K :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

def det4 {K : Type*} [CommRing K] (M : Fin 4 → Fin 4 → K) : K :=
  M 0 0 * det3 (fun i j => M i.succ j.succ) -
  M 0 1 * det3 (fun i j => M i.succ (if j.val < 1 then ⟨j.val, by omega⟩ else j.succ)) +
  M 0 2 * det3 (fun i j => M i.succ (if j.val < 2 then ⟨j.val, by omega⟩ else j.succ)) -
  M 0 3 * det3 (fun i j => M i.succ ⟨j.val, by omega⟩)

def jacobianDet4 {K : Type*} [CommRing K] (m : Fin 4 → Expr4) (p : Fin 4 → K) : K :=
  det4 (fun i j => eval4 (pderiv j (m i)) p)

def weierstrassPoly : Expr4 :=
  .sub (.sub (.sub (.pow (.var 1) 2) (.pow (.var 0) 3))
    (.mul (.pow (.var 2) 4) (.var 0)))
    (.mul (.pow (.var 2) 5) (.var 3))

def IsSingularPoint (K : Type*) [CommRing K] (f : Expr4) (p : Fin 4 → K) : Prop :=
  eval4 f p = 0 ∧ ∀ i : Fin 4, eval4 (pderiv i f) p = 0

def IsSmoothHypersurface (K : Type*) [CommRing K] (f : Expr4) : Prop :=
  ∀ p : Fin 4 → K, ¬ IsSingularPoint K f p

structure ElemBlowup where
  pivot : Fin 4
  free : Fin 4
  shifts : Fin 4 → Int

def elemBlowupMap (b : ElemBlowup) (j : Fin 4) : Expr4 :=
  if j = b.free then .var j
  else if j = b.pivot then .sub (.var j) (.const (b.shifts j))
  else .sub (.mul (.var b.pivot) (.var j)) (.const (b.shifts j))

def evalElemBlowup {K : Type*} [CommRing K] (b : ElemBlowup) (p : Fin 4 → K) : Fin 4 → K :=
  fun j => eval4 (elemBlowupMap b j) p

def evalBlowupChain {K : Type*} [CommRing K] : List ElemBlowup → (Fin 4 → K) → (Fin 4 → K)
  | [], p => p
  | b :: bs, p => evalElemBlowup b (evalBlowupChain bs p)

def threeOthers (free : Fin 4) (k : Fin 3) : Fin 4 :=
  match free.val, k.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, _ => 3
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, _ => 3
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, _ => 3
  | _, 0 => 0
  | _, 1 => 1
  | _, _ => 2

inductive BlowupTree where
  | leaf : BlowupTree
  | node : Fin 4 → (Fin 4 → Int) → BlowupTree → BlowupTree → BlowupTree → BlowupTree

def BlowupTree.leaves : BlowupTree → List (List ElemBlowup)
  | .leaf => [[]]
  | .node free shifts c0 c1 c2 =>
    let p0 := threeOthers free 0
    let p1 := threeOthers free 1
    let p2 := threeOthers free 2
    (c0.leaves.map (fun bs => ⟨p0, free, shifts⟩ :: bs)) ++
    (c1.leaves.map (fun bs => ⟨p1, free, shifts⟩ :: bs)) ++
    (c2.leaves.map (fun bs => ⟨p2, free, shifts⟩ :: bs))

theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ p : Fin 4 → K, IsSingularPoint K weierstrassPoly p ↔ p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) ∧
    (∃ (T : BlowupTree) (charts : List (Expr4 × (Fin 4 → Expr4) × Expr4)),
      charts.length = T.leaves.length ∧
      ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
        (∀ (i : Nat) (hi : i < T.leaves.length) (hc : i < charts.length),
          let ch := T.leaves[i]'hi
          let (eq, map, exc) := charts[i]'hc
          (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain ch p j = eval4 (map j) p) ∧
          IsSmoothHypersurface K eq ∧
          (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map j) p) = eval4 exc p * eval4 eq p) ∧
          (∀ (p : Fin 4 → K), jacobianDet4 map p = eval4 exc p ∨ jacobianDet4 map p = - eval4 exc p)) ∧
        (∀ p : Fin 4 → K, eval4 weierstrassPoly p = 0 →
          ¬ (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) →
          ∃ (i : Nat) (hc : i < charts.length) (t : Fin 4 → K),
            let (eq, map, exc) := charts[i]'hc
            eval4 eq t = 0 ∧ (∀ j, eval4 (map j) t = p j) ∧ eval4 exc t ≠ 0) ∧
        (∀ p : Fin 4 → K, eval4 weierstrassPoly p = 0 →
          ∃ (i : Nat) (hc : i < charts.length) (t : Fin 4 → K),
            let (eq, map, _exc) := charts[i]'hc
            eval4 eq t = 0 ∧ (∀ j, eval4 (map j) t = p j))) := by
  sorry

end OMA.S_mo_506423
