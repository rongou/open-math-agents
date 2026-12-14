import Mathlib

/-!
# Surreal numbers and the Collatz iteration as a game?

Source: https://mathoverflow.net/questions/375541
Credit: @marcusbuffett

These finite one-option Conway games always have integer values. Work
backward from 1, whose game has value zero. An even position with
successor value z has value max(0,z+1). An odd position with successor
value z has value min(0,z−1). The algorithm applies to the ordinary and
accelerated iterations without assuming that every trajectory terminates.
-/

namespace OMA.S_mo_375541

inductive Game where
  | zero
  | left (g : Game)
  | right (g : Game)

def value : Game → ℤ
  | .zero => 0
  | .left g => max 0 (value g + 1)
  | .right g => min 0 (value g - 1)

def canonical : ℤ → Game
  | .ofNat 0 => .zero
  | .ofNat (n + 1) => (fun g => Game.left g)^[n + 1] .zero
  | .negSucc n => (fun g => Game.right g)^[n + 1] .zero

def conwayLE : Game → Game → Prop
  | .left a, .right b => ¬ conwayLE (.right b) a ∧ ¬ conwayLE b (.left a)
  | .left a, .left b => ¬ conwayLE (.left b) a
  | .left a, .zero => ¬ conwayLE .zero a
  | .right a, .right b => ¬ conwayLE b (.right a)
  | .zero, .right b => ¬ conwayLE b .zero
  | _, _ => True
termination_by g h => sizeOf g + sizeOf h
decreasing_by all_goals (simp_wf <;> omega)

def step (accelerated : Bool) (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n % 2 = 0 then n / 2
  else if accelerated then (3 * n + 1) / 2 else 3 * n + 1

def build (accelerated : Bool) : ℕ → ℕ → Game
  | 0, _ => .zero
  | k + 1, n =>
    if n = 1 then .zero else
      let g := build accelerated k (step accelerated n)
      if n % 2 = 0 then .left g else .right g

inductive PlaysToOne (accelerated : Bool) : ℕ → Game → Prop
  | stop : PlaysToOne accelerated 1 .zero
  | even {n g} : n ≠ 1 → n % 2 = 0 → PlaysToOne accelerated (step accelerated n) g →
      PlaysToOne accelerated n (.left g)
  | odd {n g} : n ≠ 1 → n % 2 ≠ 0 → PlaysToOne accelerated (step accelerated n) g →
      PlaysToOne accelerated n (.right g)

theorem main :
    (∀ g h, conwayLE g h ↔ value g ≤ value h) ∧
    (∀ z, value (canonical z) = z) ∧
    (∀ accelerated k n, (step accelerated)^[k] n = 1 →
      PlaysToOne accelerated n (build accelerated k n)) := by
  sorry

end OMA.S_mo_375541
