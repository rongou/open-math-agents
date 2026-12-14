import Mathlib

namespace OMA.S_mo_156072

/-- First-order formulas in equality and two binary relation symbols.
The index gives the size of the variable context. A binder adds variable zero. -/
inductive Formula : ℕ → Type
  | falsum {n : ℕ} : Formula n
  | equal {n : ℕ} : Fin n → Fin n → Formula n
  | relR {n : ℕ} : Fin n → Fin n → Formula n
  | relS {n : ℕ} : Fin n → Fin n → Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

def Formula.Realize {X : Type} (R S : X → X → Prop) :
    {n : ℕ} → Formula n → (Fin n → X) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .relR i j, v => R (v i) (v j)
  | _, .relS i j, v => S (v i) (v j)
  | _, .imp p q, v => p.Realize R S v → q.Realize R S v
  | _, .all p, v => ∀ x : X, p.Realize R S (Fin.cons x v)

def IsOrder {X : Type} (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ∨ R y x) ∧
  (∀ x y, R x y → R y x → x = y) ∧
  (∀ x y z, R x y → R y z → R x z)

def Valid {n : ℕ} (p : Formula n) : Prop :=
  ∀ (X : Type) [Finite X] [Nonempty X] (R S : X → X → Prop),
    IsOrder R → IsOrder S → ∀ v : Fin n → X, p.Realize R S v

/-- A tagged tree code. Positive constructor codes exceed their payload,
so unpairing and checking the variable bounds gives an effective parser. -/
def Formula.code : {n : ℕ} → Formula n → ℕ
  | _, .falsum => 0
  | _, .equal i j => Nat.pair 0 (Nat.pair i.val j.val) + 1
  | _, .relR i j => Nat.pair 1 (Nat.pair i.val j.val) + 1
  | _, .relS i j => Nat.pair 2 (Nat.pair i.val j.val) + 1
  | _, .imp p q => Nat.pair 3 (Nat.pair p.code q.code) + 1
  | _, .all p => Nat.pair 4 p.code + 1

def theory (k : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Formula n), k = Nat.pair n p.code ∧ Valid p

/--
Goldstern, The theory of two finite linear orders
https://mathoverflow.net/questions/156072

There is no algorithm deciding which first-order formulas in equality and two binary
relation symbols hold in every finite structure in which both relations are linear orders.

The sentence specifying finite structures with R and S linear orders on X is represented
by one carrier X, with independent non-strict orders R and S. Totality includes reflexivity.
The term first-order models is taken in the usual nonempty-domain sense. Strict orders
give the same decision problem by replacing a strict comparison with a non-strict comparison
and inequality, and a non-strict comparison with a strict comparison or equality.

The sentence defining T says all first-order formulas valid in all those models.
Validity therefore quantifies over every assignment to the free variables. Falsity,
implication and universal quantification form a classically complete basis. Variable
contexts and tagged natural-number codes give an effective presentation of the syntax.
Each input pairs the context size and the formula code. Ill-formed inputs lie outside T.

The question whether T is undecidable is the part stated here. Jeřábek's comment links
to a discussion citing Lavrov's result.
https://mathoverflow.net/questions/156072#comment399620_156072
https://www.mathnet.ru/eng/al974

Not stated here: Pi-zero-one completeness is the separate stronger question.

Lean checks on Fin 1 and Fin 2 agreed with the truth tables for
R(x,y) → S(x,y) at x = 0 and y = 1 on Fin 2, and at x = y = 0 on Fin 1.
The implication holds for coincident orders and fails for the ascending R and reversed
S on Fin 2. The formula ∀x R(x,y) with ascending R on Fin 2 held at y = 1
and failed at y = 0. The sentence ∀x x = x held on Fin 1.
Lean and an independent calculation gave codes 21418386, 33408402, 626, and 484
for R(x,y) → S(x,y), S(x,y) → R(x,y), ∀x R(x,y), and ∀x x = x, respectively.
-/
theorem main : ¬ ComputablePred theory := by
  sorry

end OMA.S_mo_156072
