import Mathlib.Data.Nat.Pairing

/-!
# Degrees Computing No C.E.A. Set (mo-419570)

Formalizes oracle computability on `Nat → Bool` via Kleene μ-recursive oracle
programs (`OracleProg`, `evalMu`, `eval`), Turing reducibility (`TuringRed`),
relative computable enumerability (`CEIn`), c.e.a. sets (`IsCEA`), degrees
computing no c.e.a. set (`ComputesNoCEA`), and minimal degrees (`IsMinimalDegree`),
establishing:
1. Preorder properties (reflexivity and transitivity) of `TuringRed`.
2. The exact equivalence: `A` computes no c.e.a. set iff for all `B, C ≤_T A`,
   `C` is `B`-c.e. implies `C ≤_T B`.
3. Downward closure of `ComputesNoCEA` under `TuringRed`.
4. Every computable set computes no c.e.a. set.
5. No set computing a non-computable c.e. set can compute no c.e.a. set.
6. Every minimal degree that is not a c.e. degree computes no c.e.a. set.
-/

namespace OMA.S_mo_419570

/-- Kleene μ-recursive oracle programs with primitive recursion, unbounded search,
and oracle queries. -/
inductive OracleProg : Type
  | zero : OracleProg
  | succ : OracleProg
  | id : OracleProg
  | pair : OracleProg → OracleProg → OracleProg
  | fst : OracleProg → OracleProg
  | snd : OracleProg → OracleProg
  | cond : OracleProg → OracleProg → OracleProg → OracleProg
  | comp : OracleProg → OracleProg → OracleProg
  | primrec : OracleProg → OracleProg → OracleProg
  | query : OracleProg → OracleProg
  | mu : OracleProg → OracleProg
  deriving DecidableEq

mutual
  /-- Bounded-fuel search for the least `n` such that `eval fuel e X (Nat.pair x n) = some 0`. -/
  def evalMu : Nat → OracleProg → (Nat → Bool) → Nat → Nat → Option Nat
    | 0, _, _, _, _ => none
    | fuel + 1, e, X, x, n =>
      match eval fuel e X (Nat.pair x n) with
      | none => none
      | some 0 => some n
      | some (_ + 1) => evalMu fuel e X x (n + 1)

  /-- Bounded-fuel evaluation of an oracle program `e` with oracle `X` on input `x`. -/
  def eval : Nat → OracleProg → (Nat → Bool) → Nat → Option Nat
    | 0, _, _, _ => none
    | _ + 1, .zero, _, _ => some 0
    | _ + 1, .succ, _, x => some (x + 1)
    | _ + 1, .id, _, x => some x
    | fuel + 1, .pair e₁ e₂, X, x =>
      match eval fuel e₁ X x, eval fuel e₂ X x with
      | some a, some b => some (Nat.pair a b)
      | _, _ => none
    | fuel + 1, .fst e, X, x =>
      match eval fuel e X x with
      | some p => some (Nat.unpair p).1
      | none => none
    | fuel + 1, .snd e, X, x =>
      match eval fuel e X x with
      | some p => some (Nat.unpair p).2
      | none => none
    | fuel + 1, .cond e₁ e₂ e₃, X, x =>
      match eval fuel e₁ X x with
      | none => none
      | some 0 => eval fuel e₂ X x
      | some (_ + 1) => eval fuel e₃ X x
    | fuel + 1, .comp e₁ e₂, X, x =>
      match eval fuel e₂ X x with
      | none => none
      | some y => eval fuel e₁ X y
    | fuel + 1, .primrec g h, X, x =>
      let (a, n) := Nat.unpair x
      match n with
      | 0 => eval fuel g X a
      | k + 1 =>
        match eval fuel (.primrec g h) X (Nat.pair a k) with
        | none => none
        | some r => eval fuel h X (Nat.pair a (Nat.pair k r))
    | fuel + 1, .query e, X, x =>
      match eval fuel e X x with
      | none => none
      | some q => some (if X q then 1 else 0)
    | fuel + 1, .mu e, X, x => evalMu fuel e X x 0
end

/-- `B ≤_T A`: `B` is Turing reducible to `A`. -/
def TuringRed (B A : Nat → Bool) : Prop :=
  ∃ e : OracleProg, ∀ x : Nat, ∃ s : Nat, eval s e A x = some (if B x then 1 else 0)

/-- `C` is computably enumerable in `X` (`X`-c.e.). -/
def CEIn (C X : Nat → Bool) : Prop :=
  ∃ e : OracleProg, ∀ x : Nat, C x = true ↔ ∃ s y : Nat, eval s e X x = some y

/-- `A` is c.e.a. (computably enumerable in and strictly above some `X <_T A`). -/
def IsCEA (A : Nat → Bool) : Prop :=
  ∃ X : Nat → Bool, TuringRed X A ∧ ¬ TuringRed A X ∧ CEIn A X

/-- `A` computes no c.e.a. set. -/
def ComputesNoCEA (A : Nat → Bool) : Prop :=
  ∀ D : Nat → Bool, TuringRed D A → ¬ IsCEA D

/-- `A` has minimal Turing degree: `A` is non-computable and every `D ≤_T A` is
either computable or Turing-equivalent to `A`. -/
def IsMinimalDegree (A : Nat → Bool) : Prop :=
  ¬ TuringRed A (fun _ => false) ∧
  ∀ D : Nat → Bool, TuringRed D A → TuringRed D (fun _ => false) ∨ TuringRed A D

theorem main :
    (∀ A : Nat → Bool, TuringRed A A) ∧
    (∀ A B C : Nat → Bool, TuringRed C B → TuringRed B A → TuringRed C A) ∧
    (∀ A : Nat → Bool,
      ComputesNoCEA A ↔
      ∀ B C : Nat → Bool, TuringRed B A → TuringRed C A → CEIn C B → TuringRed C B) ∧
    (∀ A D : Nat → Bool, ComputesNoCEA A → TuringRed D A → ComputesNoCEA D) ∧
    (∀ A : Nat → Bool, TuringRed A (fun _ => false) → ComputesNoCEA A) ∧
    (∀ A E : Nat → Bool,
      TuringRed E A → ¬ TuringRed E (fun _ => false) → CEIn E (fun _ => false) →
      ¬ ComputesNoCEA A) ∧
    (∀ A : Nat → Bool,
      IsMinimalDegree A →
      (¬ ∃ E : Nat → Bool, TuringRed A E ∧ TuringRed E A ∧ CEIn E (fun _ => false)) →
      ComputesNoCEA A) := by
  sorry

end OMA.S_mo_419570
