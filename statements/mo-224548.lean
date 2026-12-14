import Mathlib.Logic.Basic

/-!
# MathOverflow 224548: Time Hierarchy Theorem and P vs NP

Formalizes a concrete 4-opcode clocked universal machine model `evalM` (with Szudzik
pairing, fuel-monotone base simulation, clocked diagonalization, brute-force NP witness
enumeration, and quadratic NP padding) and establishes the core structural complexity
theorems answering MathOverflow 224548:

1. Szudzik pairing soundness (`unpair (pair a b) = (a, b)`) and fuel-monotonicity of `evalM`.
2. **Hartmanis–Stearns Time Hierarchy Theorem**: every time-constructible bound `T`
   dominating `f` on every program slice yields a language in `DTIME(T + 2) \ DTIME(f)`;
   in particular, every superpolynomial time-constructible class strictly contains `P`.
3. **Consequence 1 (Separation Strategy & Contrapositive)**: if any superpolynomial
   time-constructible `DTIME(T + 2)` is contained in `NP`, then `P ≠ NP` (with an
   explicit separating language); contrapositively, `P = NP` forbids any such class in `NP`.
4. **Consequence 2 (Unconditional `NP ⊆ EXP` Obstruction)**: every `NP` language lies in
   `EXP`, so unconditionally no time-constructible class dominating all `2^(n^k + k)`
   (such as doubly-exponential time) can be contained in `NP`.
5. **Consequence 3 (Conditional Upper-Bound Obstruction & Quadratic Padding Closure)**:
   if `NP ⊆ DTIME(T₀)`, then no time-constructible class dominating `T₀` lies in `NP`;
   moreover, `NP` is unconditionally closed under quadratic input padding `x ↦ pair x (x * x)`.
-/

namespace OMA.S_mo_224548

/-- Szudzik's injective quadratic pairing on `Nat`. -/
def pair (a b : Nat) : Nat :=
  if a < b then b * b + a else a * a + a + b

/-- Inverse of Szudzik's pairing via integer square root. -/
def unpair (z : Nat) : Nat × Nat :=
  let s := Nat.sqrt z
  let r := z - s * s
  if r < s then (r, s) else (s, r - s)

/-- Fuel-monotone wrapper around an arbitrary base machine family `base`. -/
def runBase (base : Nat → Nat → Nat → Option Nat) (p x : Nat) : Nat → Option Nat
  | 0 => none
  | t + 1 =>
      match runBase base p x t with
      | some v => some v
      | none => base p x t

/-- Bounded witness search over `w ∈ {0, ..., n - 1}`: returns `1` iff some witness
causes the verifier `chk` to halt with an odd output. -/
def scanWitness (chk : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      match chk n with
      | some v => if v % 2 = 1 then 1 else scanWitness chk n
      | none => scanWitness chk n

/-- Concrete 4-opcode fuel-monotone universal clocked evaluator:
- `tag 0`: base machine simulation `runBase base (p / 4) x t`
- `tag 1`: clocked diagonalizer using clock program `pT = p / 4`
- `tag 2`: brute-force NP witness enumerator `(pv, kw, kt)`
- `tag 3`: quadratic padding wrapper `(pv, kw)` for `x ↦ pair x (x * x)`. -/
def evalM (base : Nat → Nat → Nat → Option Nat) (p x : Nat) : Nat → Option Nat
  | 0 => none
  | t + 1 =>
      let tag := p % 4
      let body := p / 4
      if tag = 0 then
        runBase base body x t
      else if tag = 1 then
        match evalM base body x t with
        | none => none
        | some B =>
            if _hB : B + 1 ≤ t then
              match evalM base (unpair x).1 x B with
              | some v => some (if v % 2 = 1 then 0 else 1)
              | none => some 0
            else none
      else if tag = 2 then
        let pv := (unpair body).1
        let bounds := unpair (unpair body).2
        let kw := bounds.1
        let kt := bounds.2
        let W := 2 ^ (x ^ kw + kw)
        let V := x ^ kt + kt
        if _hWV : V ≤ t ∧ W * (V + 1) ≤ t then
          some (scanWitness (fun w => evalM base pv (pair x w) (Nat.min V t)) W)
        else none
      else
        let pv := (unpair body).1
        let kw := (unpair body).2
        let a := (unpair x).1
        let w := (unpair x).2
        let y := pair a (a * a)
        if w < 2 ^ (y ^ kw + kw) then
          evalM base pv (pair y w) t
        else some 0
termination_by t => t
decreasing_by all_goals (first | exact Nat.lt_succ_of_le (Nat.min_le_right _ _) | omega)

/-- `T : Nat → Nat` is time-constructible if some program outputs `T x` within `T x` steps. -/
def TimeConstructible (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) : Prop :=
  ∃ pT : Nat, ∀ x : Nat, evalM base pT x (T x) = some (T x)

/-- Language `L` belongs to `DTIME(f)` under `evalM base`. -/
def InDTIME (base : Nat → Nat → Nat → Option Nat) (f : Nat → Nat) (L : Nat → Prop) : Prop :=
  ∃ p : Nat, ∀ x : Nat, ∃ v : Nat,
    evalM base p x (f x) = some v ∧ (L x ↔ v % 2 = 1)

/-- Deterministic polynomial time `P = ⋃_{k, c} DTIME(n^k + c)`. -/
def InP (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop) : Prop :=
  ∃ k c : Nat, InDTIME base (fun n => n ^ k + c) L

/-- Nondeterministic polynomial time `NP` via total poly-time verifiers and `2^(n^k + k)` witnesses. -/
def InNP (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop) : Prop :=
  ∃ pv kw kt : Nat,
    (∀ x w : Nat, w < 2 ^ (x ^ kw + kw) →
      ∃ v : Nat, evalM base pv (pair x w) (x ^ kt + kt) = some v) ∧
    (∀ x : Nat, L x ↔
      ∃ w : Nat, w < 2 ^ (x ^ kw + kw) ∧
        ∃ v : Nat, evalM base pv (pair x w) (x ^ kt + kt) = some v ∧ v % 2 = 1)

/-- Deterministic exponential time `EXP = ⋃_k DTIME(2^(n^k + k))`. -/
def InEXP (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop) : Prop :=
  ∃ k : Nat, InDTIME base (fun n => 2 ^ (n ^ k + k)) L

/-- `T` is superpolynomial if it eventually dominates every polynomial `n^k + c`. -/
def SuperPoly (T : Nat → Nat) : Prop :=
  ∀ k c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → n ^ k + c ≤ T n

/-- `T` is superexponential if it eventually dominates every `2^(n^k + k)`. -/
def SuperExp (T : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → 2 ^ (n ^ k + k) ≤ T n

theorem main :
    -- 1. Pairing soundness & fuel-monotonicity of evalM
    ((∀ a b : Nat, unpair (pair a b) = (a, b)) ∧
     (∀ base p x t₁ t₂ v, t₁ ≤ t₂ → evalM base p x t₁ = some v → evalM base p x t₂ = some v)) ∧
    -- 2. Hartmanis–Stearns Time Hierarchy Theorem & superpolynomial separation from P
    ((∀ base T f, TimeConstructible base T →
        (∀ q : Nat, ∃ y : Nat, f (pair q y) ≤ T (pair q y)) →
        ∃ L, InDTIME base (fun n => T n + 2) L ∧ ¬ InDTIME base f L) ∧
     (∀ base T, TimeConstructible base T → SuperPoly T →
        ∃ L, InDTIME base (fun n => T n + 2) L ∧ ¬ InP base L)) ∧
    -- 3. MO 224548 Consequence 1: superpolynomial DTIME(T+2) ⊆ NP implies P ≠ NP (and contrapositive)
    ((∀ base T, TimeConstructible base T → SuperPoly T →
        (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L) →
        ∃ L, InNP base L ∧ ¬ InP base L) ∧
     (∀ base, (∀ L, InNP base L → InP base L) →
        ∀ T, TimeConstructible base T → SuperPoly T →
        ¬ (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L))) ∧
    -- 4. MO 224548 Consequence 2: Unconditional NP ⊆ EXP and superexponential obstruction
    ((∀ base L, InNP base L → InEXP base L) ∧
     (∀ base T, TimeConstructible base T → SuperExp T →
        ¬ (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L))) ∧
    -- 5. MO 224548 Consequence 3: Conditional obstruction under NP ⊆ DTIME(T₀) & quadratic padding
    ((∀ base T₀ T, (∀ L, InNP base L → InDTIME base T₀ L) →
        TimeConstructible base T →
        (∀ q : Nat, ∃ y : Nat, T₀ (pair q y) ≤ T (pair q y)) →
        ¬ (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L)) ∧
     (∀ base L, InNP base L → InNP base (fun x => L (pair x (x * x))))) := by
  sorry

end OMA.S_mo_224548
