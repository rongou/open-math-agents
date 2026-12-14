import Mathlib

/-!
# Linear-time logspace encodable error correcting code with constant

Source: https://mathoverflow.net/questions/353835
Credit: @lee-young-jik

Use the deterministic multitape Turing transducer model, with sequential access to
the read-only input and a write-only output. All work tapes start blank. There is
one machine for all input lengths, so the time bound includes any preprocessing.

A polylogarithmic factor may have exponent zero, covering the constant-rate,
linear-time version. The source also accepts subpolynomial losses. Its reference
to an exponent less than zero is read as allowing growth below every positive
power, since a blowup factor is at least one. The space bound is logarithmic
in both versions. Encoders may be nonlinear.
-/

namespace OMA.S_mo_353835

inductive Move where
  | left
  | stay
  | right

def Move.apply (move : Move) (position : ℕ) : ℕ :=
  match move with
  | .left => position - 1
  | .stay => position
  | .right => position + 1

inductive InputSymbol where
  | leftEnd
  | bit (value : Bool)
  | rightEnd

def inputSymbol {n : ℕ} (word : Fin n → Bool) (position : ℕ) : InputSymbol :=
  if position = 0 then .leftEnd
  else if h : position - 1 < n then .bit (word ⟨position - 1, h⟩)
  else .rightEnd

structure Instruction (states tapes : ℕ) where
  nextState : Fin states
  inputMove : Move
  write : Fin tapes → Option Bool
  workMove : Fin tapes → Move
  emit : Option Bool

structure Machine (states tapes : ℕ) where
  start : Fin states
  halt : Fin states → Bool
  transition :
    Fin states → InputSymbol → (Fin tapes → Option Bool) → Instruction states tapes

structure Configuration (states tapes : ℕ) where
  state : Fin states
  inputHead : ℕ
  workHead : Fin tapes → ℕ
  work : Fin tapes → ℕ → Option Bool
  reverseOutput : List Bool

def Machine.initial {states tapes : ℕ} (machine : Machine states tapes) :
    Configuration states tapes :=
  ⟨machine.start, 0, fun _ => 0, fun _ _ => none, []⟩

def Machine.step {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (current : Configuration states tapes) :
    Configuration states tapes :=
  if machine.halt current.state then current
  else
    let action := machine.transition current.state (inputSymbol word current.inputHead)
      (fun tape => current.work tape (current.workHead tape))
    { state := action.nextState
      inputHead := min (n + 1) (action.inputMove.apply current.inputHead)
      workHead := fun tape => (action.workMove tape).apply (current.workHead tape)
      work := fun tape cell =>
        if cell = current.workHead tape then action.write tape else current.work tape cell
      reverseOutput := match action.emit with
        | none => current.reverseOutput
        | some value => value :: current.reverseOutput }

def Machine.run {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (time : ℕ) : Configuration states tapes :=
  (machine.step word)^[time] machine.initial

def logSize (n : ℕ) : ℕ := Nat.log2 (n + 2) + 1

def PolylogFactor (factor : ℕ → ℕ) : Prop :=
  ∃ multiplier > 0, ∃ exponent : ℕ, ∀ n,
    factor n ≤ multiplier * logSize n ^ exponent

def SubpolynomialFactor (factor : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ multiplier : ℝ, 0 < multiplier ∧
    ∀ n : ℕ, (factor n : ℝ) ≤ multiplier * (n + 1 : ℝ) ^ ε

def HasEncoder (factor : ℕ → ℕ) : Prop :=
  ∃ (states tapes distanceDenominator workspaceMultiplier : ℕ)
    (machine : Machine states tapes) (length : ℕ → ℕ)
    (encode : ∀ n, (Fin n → Bool) → (Fin (length n) → Bool)),
    0 < distanceDenominator ∧ 0 < workspaceMultiplier ∧
    ∀ n : ℕ, 0 < n →
      0 < length n ∧ length n ≤ n * factor n ∧
      (∀ x y : Fin n → Bool, x ≠ y →
        length n ≤ distanceDenominator * hammingDist (encode n x) (encode n y)) ∧
      ∀ x : Fin n → Bool, ∃ time : ℕ, time ≤ n * factor n ∧
        machine.halt (machine.run x time).state = true ∧
        (machine.run x time).reverseOutput.reverse = List.ofFn (encode n x) ∧
        ∀ t ≤ time, ∀ tape, (machine.run x t).workHead tape < workspaceMultiplier * logSize n

theorem main : ∃ factor : ℕ → ℕ,
    (PolylogFactor factor ∨ SubpolynomialFactor factor) ∧ HasEncoder factor := by
  sorry

end OMA.S_mo_353835
