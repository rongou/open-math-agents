import Mathlib.Logic.Basic

/-!
# MathOverflow 194415: Analogues of Primitive Recursive Functions on Admissible Sets

We formalize the Jensen–Karp (1971) theory of primitive recursive set functions (`PRSet`)
over the concrete Ackermann model of the hereditarily finite admissible set `HF`, and prove
its exact specialization to classical primitive recursive arithmetic (`PRNat`) on `ω ⊂ HF`
alongside its strict separation from general computable/Σ₁-definable functions:

1. **Concrete Ackermann Model of `HF` and Von Neumann Ordinals**: coding `HF` on `Nat` via
   bit-membership `memHF a b := Nat.testBit b a`, we verify extensionality, empty set,
   pairing, union, set difference, strict foundation (`memHF z y = true → z < y`), and the
   exact properties of the von Neumann ordinal embedding `vnOrd : Nat → Nat` (injectivity,
   membership characterization `z ∈ vnOrd n ↔ ∃ k < n, z = vnOrd k`, and predecessor
   identity `⋃ (vnOrd (n + 1)) = vnOrd n`).
2. **Exact Specialization (`PRNat ↪ PRSet` on `HF`)**: every classical primitive recursive
   function `f : PRNat k` is simulated on von Neumann ordinals by a Jensen–Karp primitive
   recursive set function `F : PRSet k` (built from `∅`, projections, pairing, union, set
   difference, membership conditional, composition, and `∈`-recursion):
   `evalPRSet F (vnOrd ∘ vec) = vnOrd (evalPRNat f vec)`.
3. **Properness / Ackermann Separation**: every `f : PRNat k` is strictly dominated by
   Ackermann's function `ack R (max_i vec_i)` for some `R : Nat`, so the diagonal Ackermann
   function `fun n => ack n n` is total and computable yet strictly not primitive recursive.
-/

namespace OMA.S_mo_194415

/-- Bit-membership `a ∈_HF b` in Ackermann's model of hereditarily finite sets `HF`. -/
def memHF (a b : Nat) : Bool := Nat.testBit b a

/-- Unordered pair `{x, y}` in `HF`. -/
def pairHF (x y : Nat) : Nat := (2 ^ x) ||| (2 ^ y)

/-- Auxiliary fold computing `⋃ {k < m | k ∈_HF x}`. -/
def unionHFAux (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let rest := unionHFAux x k
      if memHF k x then rest ||| k else rest

/-- Set union `⋃ x` in `HF`. -/
def unionHF (x : Nat) : Nat := unionHFAux x x

/-- Set difference `x \ y` in `HF`. -/
def diffHF (x y : Nat) : Nat := Nat.bitwise (fun a b => a && !b) x y

/-- Von Neumann ordinal embedding `ω ↪ HF`: `vnOrd 0 = ∅`, `vnOrd (n + 1) = vnOrd n ∪ {vnOrd n}`. -/
def vnOrd : Nat → Nat
  | 0 => 0
  | n + 1 => vnOrd n ||| (2 ^ vnOrd n)

/-- Classical primitive recursive function codes of arity `k`. -/
inductive PRNat : Nat → Type where
  | zero : PRNat 0
  | succ : PRNat 1
  | proj {k : Nat} (i : Fin k) : PRNat k
  | comp {k m : Nat} (g : PRNat m) (hs : Fin m → PRNat k) : PRNat k
  | prec {k : Nat} (base : PRNat k) (step : PRNat (k + 2)) : PRNat (k + 1)

/-- Primitive recursion helper on `Nat` for evaluating `PRNat.prec`. -/
def evalPRNatRec {k : Nat} (base : (Fin k → Nat) → Nat)
    (step : (Fin (k + 2) → Nat) → Nat) (vec : Fin k → Nat) : Nat → Nat
  | 0 => base vec
  | n + 1 =>
      let prev := evalPRNatRec base step vec n
      step (fun i =>
        if h : i.1 < k then vec ⟨i.1, h⟩
        else if i.1 = k then n
        else prev)

/-- Standard evaluator for classical primitive recursive function codes. -/
def evalPRNat : {k : Nat} → PRNat k → (Fin k → Nat) → Nat
  | 0, PRNat.zero, _ => 0
  | 1, PRNat.succ, v => v ⟨0, by decide⟩ + 1
  | _, PRNat.proj i, v => v i
  | _, PRNat.comp g hs, v => evalPRNat g (fun j => evalPRNat (hs j) v)
  | k + 1, PRNat.prec base step, v =>
      evalPRNatRec (evalPRNat base) (evalPRNat step)
        (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (v ⟨k, Nat.lt_succ_self k⟩)

/-- Jensen–Karp (1971) primitive recursive set function codes of arity `k`. -/
inductive PRSet : Nat → Type where
  | empty (k : Nat) : PRSet k
  | proj {k : Nat} (i : Fin k) : PRSet k
  | pair : PRSet 2
  | union : PRSet 1
  | diff : PRSet 2
  | cond : PRSet 4
  | comp {k m : Nat} (g : PRSet m) (hs : Fin m → PRSet k) : PRSet k
  | epsRec {k : Nat} (g : PRSet (k + 2)) : PRSet (k + 1)

/-- Auxiliary fold collecting `{f j | j < k ∧ j ∈_HF y}` in `HF`. -/
def collectImage (y : Nat) : (k : Nat) → ((j : Nat) → j < k → Nat) → Nat
  | 0, _ => 0
  | j + 1, f =>
      let rest := collectImage y j (fun i hi => f i (Nat.lt_succ_of_lt hi))
      if memHF j y then rest ||| (2 ^ f j (Nat.lt_succ_self j)) else rest

/-- `∈`-recursion evaluator `F(y) = step y {F(z) | z ∈_HF y}` on `HF`. -/
def evalEpsRec (step : Nat → Nat → Nat) (y : Nat) : Nat :=
  step y (collectImage y y (fun j _ => evalEpsRec step j))
termination_by y

/-- Standard evaluator for Jensen–Karp primitive recursive set function codes on `HF`. -/
def evalPRSet : {k : Nat} → PRSet k → (Fin k → Nat) → Nat
  | _, PRSet.empty _, _ => 0
  | _, PRSet.proj i, v => v i
  | 2, PRSet.pair, v => pairHF (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
  | 1, PRSet.union, v => unionHF (v ⟨0, by decide⟩)
  | 2, PRSet.diff, v => diffHF (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
  | 4, PRSet.cond, v =>
      if memHF (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
      then v ⟨2, by decide⟩
      else v ⟨3, by decide⟩
  | _, PRSet.comp g hs, v => evalPRSet g (fun j => evalPRSet (hs j) v)
  | k + 1, PRSet.epsRec g, v =>
      evalEpsRec
        (fun y recSet =>
          evalPRSet g (fun i =>
            if h : i.1 < k then v ⟨i.1, Nat.lt_succ_of_lt h⟩
            else if i.1 = k then y
            else recSet))
        (v ⟨k, Nat.lt_succ_self k⟩)

/-- Ackermann's total computable function. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

/-- Maximum of a finite tuple of natural numbers. -/
def maxTuple : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, v =>
      Nat.max (maxTuple (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (v ⟨k, Nat.lt_succ_self k⟩)

theorem main :
    -- (1) Concrete Ackermann model of HF and von Neumann ordinals
    ((∀ x y : Nat, (∀ a : Nat, memHF a x = memHF a y) → x = y) ∧
      (∀ a : Nat, memHF a 0 = false) ∧
      (∀ x y a : Nat, memHF a (pairHF x y) = true ↔ a = x ∨ a = y) ∧
      (∀ x a : Nat, memHF a (unionHF x) = true ↔ ∃ y : Nat, memHF y x = true ∧ memHF a y = true) ∧
      (∀ x y a : Nat, memHF a (diffHF x y) = true ↔ memHF a x = true ∧ memHF a y = false) ∧
      (∀ z y : Nat, memHF z y = true → z < y) ∧
      (∀ m n : Nat, vnOrd m = vnOrd n → m = n) ∧
      (∀ n z : Nat, memHF z (vnOrd n) = true ↔ ∃ k : Nat, k < n ∧ z = vnOrd k) ∧
      (∀ n : Nat, unionHF (vnOrd (n + 1)) = vnOrd n)) ∧
    -- (2) Exact specialization: every PRNat function is realized by a PRSet function on HF
    (∀ (k : Nat) (f : PRNat k), ∃ F : PRSet k,
      ∀ v : Fin k → Nat, evalPRSet F (fun i => vnOrd (v i)) = vnOrd (evalPRNat f v)) ∧
    -- (3) Properness: every PRNat function is Ackermann-bounded, so diag(ack) is not PRNat
    ((∀ (k : Nat) (f : PRNat k), ∃ R : Nat, ∀ v : Fin k → Nat,
        evalPRNat f v < ack R (maxTuple v)) ∧
      ¬ ∃ f : PRNat 1, ∀ n : Nat, evalPRNat f (fun _ => n) = ack n n) := by
  sorry

end OMA.S_mo_194415
