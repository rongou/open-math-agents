import Mathlib.Computability.PartrecCode

/-!
# MathOverflow 461055: Non-realizability of Scott's axiom (Yankov's theorem)

Formalization of V. A. Yankov's 1963 theorem showing that Scott's axiom
`((¬¬a → a) → (¬a ∨ ¬¬a)) → (¬a ∨ ¬¬a)` is not Kleene-realizable.

Using Mathlib's concrete Gödel numbering `Nat.Partrec.Code.ofNatCode` and step-bounded
Kleene evaluation `Nat.Partrec.Code.evaln`, we define standard Kleene number realizability
and Yankov's arithmetical formula `yankovS x`, asserting that `φ_x(0)` halts in some
number of steps `y` and there exists a strict upper bound `z` on all halting outputs
`φ_t(0)` for `t ≤ y`. We state:
1. Yankov's bound lemma: any realizer `k` of `¬¬S(x) → S(x)` bounds the halting time of
   `φ_x(0)` whenever `φ_x(0)` halts.
2. The antecedent `∀ x, (¬¬S(x) → S(x)) → (¬S(x) ∨ ¬¬S(x))` is Kleene-realizable.
3. The consequent `∀ x, ¬S(x) ∨ ¬¬S(x)` is not Kleene-realizable.
4. The universal closure `∀ x, scottFormula (yankovS x)` of Scott's axiom instantiated
   at `yankovS` is not Kleene-realizable.
5. Consequently, Scott's axiom admits no uniform Kleene realizer across realizability
   predicates.
-/

namespace OMA.S_mo_461055

/-- Kleene partial application `φ_e(n)` via Mathlib's Gödel numbering `Nat.Partrec.Code`. -/
def kleeneApp (e n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode e) n

/-- Kleene realizability for falsity `⊥`. -/
def rFalse : ℕ → Prop :=
  fun _ => False

/-- Kleene realizability for an atomic arithmetical proposition `P`. -/
def rAtom (P : Prop) : ℕ → Prop :=
  fun _ => P

/-- Kleene realizability for conjunction `A ∧ B`. -/
def rAnd (A B : ℕ → Prop) : ℕ → Prop :=
  fun e => A (Nat.unpair e).1 ∧ B (Nat.unpair e).2

/-- Kleene realizability for disjunction `A ∨ B`. -/
def rOr (A B : ℕ → Prop) : ℕ → Prop :=
  fun e =>
    ((Nat.unpair e).1 = 0 ∧ A (Nat.unpair e).2) ∨
    ((Nat.unpair e).1 ≠ 0 ∧ B (Nat.unpair e).2)

/-- Kleene realizability for implication `A → B`. -/
def rImp (A B : ℕ → Prop) : ℕ → Prop :=
  fun e => ∀ n, A n → ∃ m, m ∈ kleeneApp e n ∧ B m

/-- Kleene realizability for negation `¬A := A → ⊥`. -/
def rNot (A : ℕ → Prop) : ℕ → Prop :=
  rImp A rFalse

/-- Kleene realizability for universal quantification `∀ x, F x`. -/
def rForall (F : ℕ → ℕ → Prop) : ℕ → Prop :=
  fun e => ∀ x, ∃ m, m ∈ kleeneApp e x ∧ F x m

/-- Kleene realizability for existential quantification `∃ x, F x`. -/
def rExists (F : ℕ → ℕ → Prop) : ℕ → Prop :=
  fun e => F (Nat.unpair e).1 (Nat.unpair e).2

/-- A realizability predicate is Kleene-realizable if it has at least one realizer. -/
def IsRealizable (A : ℕ → Prop) : Prop :=
  ∃ e : ℕ, A e

/-- Step-bounded halting predicate: `φ_x(0)` halts within `y` steps. -/
def haltsIn (x y : ℕ) : Prop :=
  (Nat.Partrec.Code.evaln y (Nat.Partrec.Code.ofNatCode x) 0).isSome

/-- `z` strictly bounds the output of `φ_t(0)` if it halts within `v` steps. -/
def valBound (t v z : ℕ) : Prop :=
  ∀ w, w ∈ Nat.Partrec.Code.evaln v (Nat.Partrec.Code.ofNatCode t) 0 → w < z

/-- Yankov's arithmetical formula `S(x)`: `φ_x(0)` halts in `y` steps and there is a strict
upper bound `z` on all halting values `φ_t(0)` for `t ≤ y`. -/
def yankovS (x : ℕ) : ℕ → Prop :=
  rExists fun y =>
    rAnd (rAtom (haltsIn x y))
      (rExists fun z =>
        rForall fun t =>
          rImp (rAtom (t ≤ y))
            (rForall fun v =>
              rAtom (valBound t v z)))

/-- Scott's axiom `((¬¬A → A) → (¬A ∨ ¬¬A)) → (¬A ∨ ¬¬A)` in Kleene realizability. -/
def scottFormula (A : ℕ → Prop) : ℕ → Prop :=
  rImp
    (rImp (rImp (rNot (rNot A)) A) (rOr (rNot A) (rNot (rNot A))))
    (rOr (rNot A) (rNot (rNot A)))

theorem main :
    (∀ x k : ℕ,
      rImp (rNot (rNot (yankovS x))) (yankovS x) k →
      (kleeneApp x 0).Dom →
      haltsIn x k) ∧
    IsRealizable (rForall fun x =>
      rImp (rImp (rNot (rNot (yankovS x))) (yankovS x))
        (rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))))) ∧
    ¬ IsRealizable (rForall fun x =>
      rOr (rNot (yankovS x)) (rNot (rNot (yankovS x)))) ∧
    ¬ IsRealizable (rForall fun x => scottFormula (yankovS x)) ∧
    ¬ ∃ e : ℕ, ∀ (A : ℕ → Prop), scottFormula A e := by
  sorry

end OMA.S_mo_461055
