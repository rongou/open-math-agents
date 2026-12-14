import Mathlib.Logic.Equiv.Defs

/-
Problem: mo-248538
Title: Dominating reals: another low-level Q
Source: https://mathoverflow.net/questions/248538/dominating-reals-another-low-level-q
-/

namespace OMA.S_mo_248538

/-- Conditions of the dominating (Hechler) forcing D: pairs (m, f) with m : Nat and f : Nat -> Nat. -/
abbrev DomCond : Type := Nat × (Nat → Nat)

/-- Forcing order on D: (m, f) <= (m', f') means (m', f') is stronger than (m, f),
i.e. m <= m', f(k) <= f'(k) for all k, and f'(k) = f(k) for all k < m. -/
def domLe (p q : DomCond) : Prop :=
  p.1 ≤ q.1 ∧ (∀ k : Nat, p.2 k ≤ q.2 k) ∧ (∀ k : Nat, k < p.1 → q.2 k = p.2 k)

/-- Compatibility of two conditions in D. -/
def domCompat (p q : DomCond) : Prop :=
  ∃ r : DomCond, domLe p r ∧ domLe q r

/-- Density of a subset E of D (stronger conditions are larger in domLe). -/
def domDense (E : DomCond → Prop) : Prop :=
  ∀ p : DomCond, ∃ q : DomCond, domLe p q ∧ E q

/-- The canonical filter G_a in D determined by a real a : Nat -> Nat. -/
def domFilter (a : Nat → Nat) (p : DomCond) : Prop :=
  (∀ k : Nat, k < p.1 → a k = p.2 k) ∧ (∀ k : Nat, p.2 k ≤ a k)

/-- Termwise shift map T_a(m, f) = (m, a + f) on D. -/
def domShift (a : Nat → Nat) (p : DomCond) : DomCond :=
  (p.1, fun k => a k + p.2 k)

/-- The dominance dense set E_h in D forcing the generic real to eventually dominate h. -/
def domDomSet (h : Nat → Nat) (p : DomCond) : Prop :=
  ∀ k : Nat, p.1 ≤ k → h k ≤ p.2 k

/-- Product forcing order on D × D. -/
def prodDomLe (p q : DomCond × DomCond) : Prop :=
  domLe p.1 q.1 ∧ domLe p.2 q.2

/-- Density in the product forcing D × D. -/
def prodDomDense (E : DomCond × DomCond → Prop) : Prop :=
  ∀ p : DomCond × DomCond, ∃ q : DomCond × DomCond, prodDomLe p q ∧ E q

/-- Dense set in D × D forcing f1(k) = f2(k) + c for some k >= N inside both stems. -/
def prodDiffHit (N c : Nat) (p : DomCond × DomCond) : Prop :=
  ∃ k : Nat, N ≤ k ∧ k < p.1.1 ∧ k < p.2.1 ∧ p.1.2 k = p.2.2 k + c

/-- Dense set in D × D forcing f1(k) <= f2(k) for some k >= N inside both stems. -/
def prodLeHit (N : Nat) (p : DomCond × DomCond) : Prop :=
  ∃ k : Nat, N ≤ k ∧ k < p.1.1 ∧ k < p.2.1 ∧ p.1.2 k ≤ p.2.2 k

/-- Quotient subposet P / F of conditions compatible with every element of an intermediate filter F. -/
def quotientPred {P : Type} (le : P → P → Prop) (F : P → Prop) (p : P) : Prop :=
  ∀ q : P, F q → ∃ r : P, le p r ∧ le q r

/-- Main theorem for mo-248538 (Dominating reals: another low-level Q):
1. Structural properties of dominating forcing D: domLe is a partial order, exact finitary
   characterization of compatibility in D, and sigma-centeredness (same-stem compatibility).
2. Canonical filter G_a and dominance: domFilter a is nonempty, downward-closed, and directed;
   domDomSet h is dense in D and meeting it forces a to eventually dominate h.
3. Q4 (positive shift invariance): termwise addition T_a(m, f) = (m, a + f) is an order-embedding
   preserving density under preimage and mapping G_b into G_{a+b}, so D-genericity of b transfers
   to D-genericity of a + b.
4. Q4 / Answer 2 (obstruction to product genericity): prodDiffHit N c and prodLeHit N are dense
   in D × D; hence if (a + b, b) meets prodLeHit N for all N then a(k) = 0 infinitely often
   (contradicting a dominating the constant function 1), and meeting prodDiffHit N c forces a
   to hit every c : Nat infinitely often.
5. Q3 / Answer 1 (quotient forcing): for any preorder (P, le) and subfilter F <= G, every p in G
   lies in P / F, and if G is P-generic then G is (P / F)-generic. -/
theorem main :
    ((∀ p : DomCond, domLe p p) ∧
     (∀ p q r : DomCond, domLe p q → domLe q r → domLe p r) ∧
     (∀ p q : DomCond, domLe p q → domLe q p → p = q) ∧
     (∀ p q : DomCond, domCompat p q ↔
       (p.1 ≤ q.1 ∧ (∀ k, k < p.1 → p.2 k = q.2 k) ∧
         (∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k)) ∨
       (q.1 ≤ p.1 ∧ (∀ k, k < q.1 → q.2 k = p.2 k) ∧
         (∀ k, q.1 ≤ k → k < p.1 → q.2 k ≤ p.2 k))) ∧
     (∀ p q : DomCond, p.1 = q.1 → (∀ k, k < p.1 → p.2 k = q.2 k) → domCompat p q)) ∧
    ((∀ a : Nat → Nat,
       domFilter a (0, fun _ => 0) ∧
       (∀ p q : DomCond, domLe p q → domFilter a q → domFilter a p) ∧
       (∀ p q : DomCond, domFilter a p → domFilter a q →
         ∃ r : DomCond, domLe p r ∧ domLe q r ∧ domFilter a r)) ∧
     (∀ h : Nat → Nat, domDense (domDomSet h)) ∧
     (∀ a h : Nat → Nat, (∃ p : DomCond, domFilter a p ∧ domDomSet h p) →
       ∃ m : Nat, ∀ k : Nat, m ≤ k → h k ≤ a k)) ∧
    (∀ a : Nat → Nat,
      (∀ p q : DomCond, domLe p q ↔ domLe (domShift a p) (domShift a q)) ∧
      (∀ b : Nat → Nat, ∀ p : DomCond,
        domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p)) ∧
      (∀ E : DomCond → Prop, domDense E → domDense (fun p => E (domShift a p))) ∧
      (∀ b : Nat → Nat, ∀ E : DomCond → Prop,
        (∃ p : DomCond, domFilter b p ∧ E (domShift a p)) →
        ∃ q : DomCond, domFilter (fun k => a k + b k) q ∧ E q)) ∧
    ((∀ N c : Nat, prodDomDense (prodDiffHit N c)) ∧
     (∀ N : Nat, prodDomDense (prodLeHit N)) ∧
     (∀ a b : Nat → Nat,
       (∀ N : Nat, ∃ p : DomCond × DomCond,
         domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodLeHit N p) →
       (∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a k = 0) ∧
       ¬ (∃ p : DomCond, domFilter a p ∧ domDomSet (fun _ => 1) p)) ∧
     (∀ a b : Nat → Nat,
       (∀ N c : Nat, ∃ p : DomCond × DomCond,
         domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodDiffHit N c p) →
       ∀ N c : Nat, ∃ k : Nat, N ≤ k ∧ a k = c)) ∧
    (∀ (P : Type) (le : P → P → Prop),
      (∀ x : P, le x x) →
      (∀ x y z : P, le x y → le y z → le x z) →
      ∀ (F G : P → Prop),
        (∀ x : P, F x → G x) →
        (∀ x y : P, G x → G y → ∃ z : P, le x z ∧ le y z ∧ G z) →
        (∀ x : P, G x → quotientPred le F x) ∧
        (∀ E : P → Prop,
          (∀ p : P, quotientPred le F p → ∃ q : P, quotientPred le F q ∧ le p q ∧ E q) →
          (∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q)) ∧
          ((∀ D : P → Prop, (∀ p : P, ∃ q : P, le p q ∧ D q) → ∃ p : P, G p ∧ D p) →
            ∃ p : P, G p ∧ E p))) := by
  sorry

end OMA.S_mo_248538
