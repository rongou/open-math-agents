import Mathlib.Logic.Basic

/-!
# MathOverflow 314621: Hyperarithmetical Homogeneous Solutions for Clopen Partitions

In the context of the Galvin-Prikry / Nash-Williams generalization of Ramsey's theorem
to clopen partitions of [N]^N, Solovay (1978, Hyperarithmetically encodable sets) and
Clote (1984, A recursion theoretic analysis of the clopen Ramsey theorem) established
a hyperarithmetical basis theorem: every computable (or arithmetically coded) clopen
subset P of [N]^N admits an infinite homogeneous set B (either [B]^N <= P or
[B]^N cap P = empty) that is hyperarithmetical (Delta^1_1 = Sigma^1_1 cap Pi^1_1).

We formalize:
1. Infinite subsets of N (`InfSet`), subsequences (`SubInf`), and clopen partitions
   represented by well-founded decision codes (`ClopenAt`, `EvalClopen`).
2. First-order and second-order arithmetic (`NumTerm`, `Arith0Form`, `Arith2Form`)
   defining Sigma^1_1, Pi^1_1, and hyperarithmetical (Delta^1_1) sets (`IsHyp`),
   together with Cantor-style pairing (`cantorPair`) and finite-sequence coding
   (`encodeList`) for arithmetically coded clopen partitions (`arithCode`).
3. In `main`:
   (a) The Galvin-Prikry / Nash-Williams Clopen Ramsey Theorem for arbitrary
       well-founded clopen partitions.
   (b) The Pi^0_1 barrier characterization of homogeneous sets.
   (c) The Solovay-Clote Hyperarithmetical Basis Theorem: every arithmetically coded
       clopen partition has a hyperarithmetical (Delta^1_1) homogeneous set.
   (d) Non-degeneracy of the analytical hierarchy: both Sigma^1_1 and Pi^1_1 (and
       hence Delta^1_1 = IsHyp) are proper subsets of P(N).
-/

namespace OMA.S_mo_314621

/-- An infinite subset of N, represented by its strictly increasing enumeration. -/
structure InfSet where
  val : Nat → Nat
  strictMono : ∀ i j : Nat, i < j → val i < val j

/-- Membership in the range of an infinite set. -/
def InRange (A : InfSet) (n : Nat) : Prop :=
  ∃ i : Nat, A.val i = n

/-- Inclusion of infinite subsets of N. -/
def SubInf (B A : InfSet) : Prop :=
  ∀ n : Nat, InRange B n → InRange A n

/-- The initial segment of length k of an infinite set. -/
def prefixInf (C : InfSet) : Nat → List Nat
  | 0 => []
  | k + 1 => prefixInf C k ++ [C.val k]

/-- A natural number strictly above every element of a finite sequence. -/
def AboveList (s : List Nat) (n : Nat) : Prop :=
  ∀ x : Nat, x ∈ s → x < n

/-- Well-foundedness of a clopen decision code on strictly increasing sequences. -/
inductive ClopenAt (code : List Nat → Option Bool) : List Nat → Prop
  | leaf (s : List Nat) (c : Bool) (h : code s = some c) : ClopenAt code s
  | branch (s : List Nat) (h : code s = none)
      (child : ∀ n : Nat, AboveList s n → ClopenAt code (s ++ [n])) : ClopenAt code s

/-- Evaluation of a clopen decision code on an infinite set C: the shortest prefix
    of C reaching a leaf has color c. -/
def EvalClopen (code : List Nat → Option Bool) (C : InfSet) (c : Bool) : Prop :=
  ∃ k : Nat, code (prefixInf C k) = some c ∧ ∀ j : Nat, j < k → code (prefixInf C j) = none

/-- B is homogeneous of color c for the clopen partition `code`. -/
def IsHomogeneous (code : List Nat → Option Bool) (B : InfSet) (c : Bool) : Prop :=
  ∀ C : InfSet, SubInf C B → EvalClopen code C c

/-- Strict monotonicity of a finite list of natural numbers. -/
def StrictIncList (s : List Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < s.length) (hj : j < s.length), i < j → s[i] < s[j]

/-- All elements of a finite list belong to the range of B. -/
def ListInRange (s : List Nat) (B : InfSet) : Prop :=
  ∀ x : Nat, x ∈ s → InRange B x

/-- Prefix relation on lists of natural numbers. -/
def IsPrefixList (p s : List Nat) : Prop :=
  ∃ r : List Nat, p ++ r = s

/-- First-order arithmetic terms. -/
inductive NumTerm : Type
  | var : Nat → NumTerm
  | zero : NumTerm
  | succ : NumTerm → NumTerm
  | add : NumTerm → NumTerm → NumTerm
  | mul : NumTerm → NumTerm → NumTerm

/-- Evaluation of an arithmetic term under a variable assignment. -/
def evalNumTerm (env : Nat → Nat) : NumTerm → Nat
  | .var v => env v
  | .zero => 0
  | .succ t => evalNumTerm env t + 1
  | .add t₁ t₂ => evalNumTerm env t₁ + evalNumTerm env t₂
  | .mul t₁ t₂ => evalNumTerm env t₁ * evalNumTerm env t₂

/-- Single-variable environment update. -/
def updateEnv (env : Nat → Nat) (v n : Nat) : Nat → Nat :=
  fun w => if w = v then n else env w

/-- First-order arithmetic formulas (no set variables). -/
inductive Arith0Form : Type
  | eq : NumTerm → NumTerm → Arith0Form
  | lt : NumTerm → NumTerm → Arith0Form
  | not : Arith0Form → Arith0Form
  | and : Arith0Form → Arith0Form → Arith0Form
  | ex : Nat → Arith0Form → Arith0Form

/-- Tarski semantics of first-order arithmetic formulas. -/
def evalArith0 (env : Nat → Nat) : Arith0Form → Prop
  | .eq t₁ t₂ => evalNumTerm env t₁ = evalNumTerm env t₂
  | .lt t₁ t₂ => evalNumTerm env t₁ < evalNumTerm env t₂
  | .not φ => ¬ evalArith0 env φ
  | .and φ ψ => evalArith0 env φ ∧ evalArith0 env ψ
  | .ex v φ => ∃ n : Nat, evalArith0 (updateEnv env v n) φ

/-- A first-order formula whose truth depends only on variable 0. -/
def OnlyVar0 (φ : Arith0Form) : Prop :=
  ∀ env₁ env₂ : Nat → Nat, env₁ 0 = env₂ 0 → (evalArith0 env₁ φ ↔ evalArith0 env₂ φ)

/-- Second-order arithmetic matrix formulas with a single set parameter X. -/
inductive Arith2Form : Type
  | eq : NumTerm → NumTerm → Arith2Form
  | lt : NumTerm → NumTerm → Arith2Form
  | mem : NumTerm → Arith2Form
  | not : Arith2Form → Arith2Form
  | and : Arith2Form → Arith2Form → Arith2Form
  | ex : Nat → Arith2Form → Arith2Form

/-- Semantics of second-order arithmetic matrix formulas relative to X : Nat -> Prop. -/
def evalArith2 (X : Nat → Prop) (env : Nat → Nat) : Arith2Form → Prop
  | .eq t₁ t₂ => evalNumTerm env t₁ = evalNumTerm env t₂
  | .lt t₁ t₂ => evalNumTerm env t₁ < evalNumTerm env t₂
  | .mem t => X (evalNumTerm env t)
  | .not φ => ¬ evalArith2 X env φ
  | .and φ ψ => evalArith2 X env φ ∧ evalArith2 X env ψ
  | .ex v φ => ∃ n : Nat, evalArith2 X (updateEnv env v n) φ

/-- Sigma^1_1 subsets of N. -/
def IsSigma11 (A : Nat → Prop) : Prop :=
  ∃ φ : Arith2Form, ∀ n : Nat, A n ↔ ∃ X : Nat → Prop, evalArith2 X (fun _ => n) φ

/-- Pi^1_1 subsets of N. -/
def IsPi11 (A : Nat → Prop) : Prop :=
  ∃ φ : Arith2Form, ∀ n : Nat, A n ↔ ∀ X : Nat → Prop, evalArith2 X (fun _ => n) φ

/-- Hyperarithmetical (Delta^1_1 = Sigma^1_1 cap Pi^1_1) subsets of N. -/
def IsHyp (A : Nat → Prop) : Prop :=
  IsSigma11 A ∧ IsPi11 A

/-- Cantor pairing function. -/
def cantorPair (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

/-- Bijective encoding of finite lists of natural numbers via iterated Cantor pairing. -/
def encodeList : List Nat → Nat :=
  List.foldl (fun acc x => cantorPair acc x + 1) 0

/-- The clopen decision code defined by two arithmetical formulas (leaf predicate and
    leaf color predicate) on encoded finite sequences. -/
noncomputable def arithCode (φLeaf φColor : Arith0Form) : List Nat → Option Bool :=
  open Classical in
  fun s =>
    if evalArith0 (fun _ => encodeList s) φLeaf then
      some (if evalArith0 (fun _ => encodeList s) φColor then true else false)
    else
      none

/-- Main theorem for MO-314621:
    1. Galvin-Prikry / Nash-Williams Clopen Ramsey Theorem.
    2. Pi^0_1 barrier characterization of homogeneous sets.
    3. Solovay-Clote Hyperarithmetical Basis Theorem for arithmetically coded clopen
       partitions of [N]^N.
    4. Properness of Sigma^1_1, Pi^1_1, and Delta^1_1 (IsHyp) inside P(N). -/
theorem main :
    (∀ (code : List Nat → Option Bool), ClopenAt code [] →
      ∀ A : InfSet, ∃ (B : InfSet) (c : Bool), SubInf B A ∧ IsHomogeneous code B c) ∧
    (∀ (code : List Nat → Option Bool), ClopenAt code [] →
      ∀ (B : InfSet) (c : Bool),
        IsHomogeneous code B c ↔
          ∀ s : List Nat, StrictIncList s → ListInRange s B →
            (∀ p : List Nat, p.length < s.length → IsPrefixList p s → code p = none) →
            ∀ c' : Bool, code s = some c' → c' = c) ∧
    (∀ (φLeaf φColor : Arith0Form),
      OnlyVar0 φLeaf → OnlyVar0 φColor →
      ClopenAt (arithCode φLeaf φColor) [] →
      ∃ (B : InfSet) (c : Bool),
        IsHomogeneous (arithCode φLeaf φColor) B c ∧ IsHyp (InRange B)) ∧
    ((∃ D₁ : Nat → Prop, ¬ IsSigma11 D₁ ∧ ¬ IsHyp D₁) ∧
     (∃ D₂ : Nat → Prop, ¬ IsPi11 D₂ ∧ ¬ IsHyp D₂)) := by
  sorry

end OMA.S_mo_314621
