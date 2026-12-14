import Mathlib.Algebra.Group.Defs

/-!
# Counterexample to `H_*(A_0^-(K)) = F[U]` Implying L-Space Knot (MO 206746)

We formalize the `Z × Z`-filtered `CFK^∞`-type chain complex model over `F_2[U, U^{-1}]`
(with `F_2` coefficients represented by `Bool` and `xor`), classify the Alexander subcomplex
homology `H_*(A_s^-(Box(p, q)))` for every shifted `1 × 1` box summand and every `s ∈ Z`,
and construct an explicit `(i, j) ↔ (j, i)`-symmetric knot Floer complex
`F_2[U, U^{-1}]⟨x_0⟩ ⊕ Box(1, -1) ⊕ Box(-1, 1)` whose `A_0^-` homology is `F_2[U]`
(both box summands acyclic at `s = 0`), while `H_*(A_2^-)` and `H_*(A_{-2}^-)` contain
nonzero `U`-torsion classes.
-/

namespace OMA.S_mo_206746

/-- Zero chain in a `1 × 1` box summand at a single `U`-power level. -/
def boxZero : Bool × Bool × Bool × Bool :=
  (false, false, false, false)

/-- Differential `∂(ca, cb, cc, ce) = (0, ca, ca, cb + cc)` on a `1 × 1` box summand
over `F_2[U, U^{-1}]` (applied levelwise at each `U`-power `k ∈ ℤ`). -/
def boxDiff (v : ℤ → Bool × Bool × Bool × Bool) (k : ℤ) : Bool × Bool × Bool × Bool :=
  let (ca, cb, cc, _) := v k
  (false, ca, ca, xor cb cc)

/-- The `U`-action on a `ℤ`-graded family of box levels: `(U · v)_k = v_{k - 1}`. -/
def uShift {α : Type*} (v : ℤ → α) (k : ℤ) : α :=
  v (k - 1)

/-- Membership of a chain `v` in the Alexander filtration subcomplex `A_s^-(Box(p, q))`
defined by `i ≤ 0 ∧ j ≤ s`, where `U^k a, U^k b, U^k c, U^k e` lie at bidegrees
`(p-k, q-k)`, `(p-1-k, q-k)`, `(p-k, q-1-k)`, `(p-1-k, q-1-k)`. -/
def InBoxAs (p q s : ℤ) (v : ℤ → Bool × Bool × Bool × Bool) : Prop :=
  ∀ k : ℤ,
    ((v k).1 = true → p - k ≤ 0 ∧ q - k ≤ s) ∧
    ((v k).2.1 = true → p - 1 - k ≤ 0 ∧ q - k ≤ s) ∧
    ((v k).2.2.1 = true → p - k ≤ 0 ∧ q - 1 - k ≤ s) ∧
    ((v k).2.2.2 = true → p - 1 - k ≤ 0 ∧ q - 1 - k ≤ s)

/-- Membership of a chain in the base staircase summand `A_s^-(F_2[U, U^{-1}]⟨x_0⟩)`
where `U^k x_0` has bidegree `(-k, -k)`. -/
def InBaseAs (s : ℤ) (x : ℤ → Bool) : Prop :=
  ∀ k : ℤ, x k = true → -k ≤ 0 ∧ -k ≤ s

/-- The canonical cycle `U^{p-1} e` in `Box(p, q)` supported at `U`-level `k = p - 1`. -/
def torsionCycle (p : ℤ) (k : ℤ) : Bool × Bool × Bool × Bool :=
  if k = p - 1 then (false, false, false, true) else boxZero

/-- Main theorem for MO 206746:
1. On any `1 × 1` box `Box(p, q)`, `∂^2 = 0`, `∂` commutes with `U`, and both `∂` and `U`
   preserve the Alexander subcomplex `A_s^-(Box(p, q))`.
2. Complete homology classification of `A_s^-(Box(p, q))`:
   - Whenever `s ≠ q - p`, `A_s^-(Box(p, q))` is acyclic (every cycle is a boundary).
   - When `s = q - p`, `torsionCycle p` lies in `A_s^-(Box(p, q))`, is a cycle, is not a
     boundary in `A_s^-(Box(p, q))`, and its `U`-shift IS a boundary in `A_s^-(Box(p, q))`
     (a nonzero `U`-torsion homology class).
3. On the base summand `F_2[U, U^{-1}]⟨x_0⟩` (modeling an L-space staircase with zero
   differential), `U` preserves `A_s^-` and acts injectively with no nonzero `U`-torsion
   for every `s ∈ ℤ`.
4. Counterexample to `H_*(A_0^-(K)) = F_2[U] ⟹ K` is an L-space knot: in the symmetric
   complex `F_2[U, U^{-1}]⟨x_0⟩ ⊕ Box(1, -1) ⊕ Box(-1, 1)`, BOTH box summands are
   acyclic at `s = 0` (so `H_*(A_0^-) ≅ F_2[U]`), whereas `A_2^-` and `A_{-2}^-` each
   admit a nonzero `U`-torsion class. -/
theorem main :
    (∀ p q s : ℤ, ∀ v : ℤ → Bool × Bool × Bool × Bool,
      (∀ k, boxDiff (boxDiff v) k = boxZero) ∧
      (∀ k, boxDiff (uShift v) k = uShift (boxDiff v) k) ∧
      (InBoxAs p q s v → InBoxAs p q s (boxDiff v)) ∧
      (InBoxAs p q s v → InBoxAs p q s (uShift v))) ∧
    (∀ p q s : ℤ,
      (s ≠ q - p →
        ∀ v, InBoxAs p q s v → (∀ k, boxDiff v k = boxZero) →
          ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k) ∧
      (s = q - p →
        InBoxAs p q s (torsionCycle p) ∧
        (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
        (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
        (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k))) ∧
    (∀ s : ℤ, ∀ x : ℤ → Bool,
      (InBaseAs s x → InBaseAs s (uShift x)) ∧
      ((∀ k, uShift x k = false) → ∀ k, x k = false)) ∧
    ((∀ v1 v2,
        InBoxAs 1 (-1) 0 v1 → (∀ k, boxDiff v1 k = boxZero) →
        InBoxAs (-1) 1 0 v2 → (∀ k, boxDiff v2 k = boxZero) →
        (∃ w1, InBoxAs 1 (-1) 0 w1 ∧ ∀ k, boxDiff w1 k = v1 k) ∧
        (∃ w2, InBoxAs (-1) 1 0 w2 ∧ ∀ k, boxDiff w2 k = v2 k)) ∧
      (InBoxAs (-1) 1 2 (torsionCycle (-1)) ∧
        (∀ k, boxDiff (torsionCycle (-1)) k = boxZero) ∧
        (¬ ∃ w, InBoxAs (-1) 1 2 w ∧ ∀ k, boxDiff w k = torsionCycle (-1) k) ∧
        (∃ w, InBoxAs (-1) 1 2 w ∧ ∀ k, boxDiff w k = uShift (torsionCycle (-1)) k)) ∧
      (InBoxAs 1 (-1) (-2) (torsionCycle 1) ∧
        (∀ k, boxDiff (torsionCycle 1) k = boxZero) ∧
        (¬ ∃ w, InBoxAs 1 (-1) (-2) w ∧ ∀ k, boxDiff w k = torsionCycle 1 k) ∧
        (∃ w, InBoxAs 1 (-1) (-2) w ∧ ∀ k, boxDiff w k = uShift (torsionCycle 1) k))) := by
  sorry

end OMA.S_mo_206746
