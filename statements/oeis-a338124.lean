import Mathlib

/-!
# A338124: Edges formed by rays from three equally spaced points

Source: https://oeis.org/A338124, Lars Blomberg (CC BY-SA 4.0).
Drawing convention: https://oeis.org/A338122.
Credit: @rongou

The first ray from each vertex of an equilateral triangle points away from the
center. A ray stops upon reaching either of the other two starting points.
For the illustrated arrangements the outer polygon joins the unbounded rays
beyond all their intersections. Each unbounded edge contributes one polygon
side. The published initial values 3 and 9 count just the ray edges.
-/
namespace OMA.S_oeis_a338124

/-- Rotation by one of k equal angular steps about zero in the complex plane. -/
noncomputable def turn (j k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def origin (s : Fin 3) : ℂ := turn s.val 3

abbrev Ray (n : ℕ) := Fin 3 × Fin n

noncomputable def direction {n : ℕ} (r : Ray n) : ℂ := origin r.1 * turn r.2.val n

noncomputable def point {n : ℕ} (r : Ray n) (t : ℝ) : ℂ :=
  origin r.1 + (t : ℂ) * direction r

/-- Another starting point stops the ray only after that point has been included. -/
def trace {n : ℕ} (r : Ray n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = point r t ∧
    ∀ (v : Fin 3) (u : ℝ), v ≠ r.1 → 0 < u → u < t → point r u ≠ origin v}

def drawing (n : ℕ) : Set ℂ := {z | ∃ r : Ray n, z ∈ trace r}

def vertex (n : ℕ) : Set ℂ :=
  Set.range origin ∪ {z | ∃ r s : Ray n, z ∈ trace r ∧ z ∈ trace s ∧
    (direction r).re * (direction s).im ≠ (direction r).im * (direction s).re}

def reachesBoundary {n : ℕ} (r : Ray n) : Prop :=
  ∀ (v : Fin 3) (t : ℝ), v ≠ r.1 → 0 < t → point r t ≠ origin v

/-- Removing all vertices leaves one connected component for each distinct ray edge,
including shared segments and half-infinite edges. The clipping polygon has one
side for each ray that reaches its boundary. -/
noncomputable def edgeCount (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents ↥(drawing n \ vertex n)) +
    if 3 ≤ n then Nat.card {r : Ray n // reachesBoundary r} else 0

/-- The numerator and denominator in Blomberg's residue table. -/
def quadraticRow (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  match n % 12 with
  | 1 | 5 => (6*x^2 + 21*x - 3, 4)
  | 2 | 10 => (3*x^2 + 3*x + 12, 2)
  | 3 => (6*x^2 + 9*x + 15, 4)
  | 6 => (3*x^2 - 6*x + 48, 2)
  | 7 => (6*x^2 + 21*x + 39, 4)
  | 9 => (6*x^2 + 9*x + 33, 4)
  | 11 => (6*x^2 + 21*x - 9, 4)
  | 4 | 8 =>
    match n % 24 with
    | 4 | 20 => (3*x^2 - 6*x + 48, 2)
    | _ => (3*x^2 - 6*x + 84, 2)
  | _ =>
    match n % 120 with
    | 0 => (3*x^2 - 33*x - 12, 2)
    | 12 | 36 | 84 | 108 => (3*x^2 - 33*x + 240, 2)
    | 60 => (3*x^2 - 33*x - 48, 2)
    | _ => (3*x^2 - 33*x + 276, 2)

theorem main :
    (∀ n : ℕ, 78 < n →
      edgeCount n + edgeCount (n-4) + edgeCount (n-72) + edgeCount (n-76) =
      4320 + edgeCount (n-12) + edgeCount (n-16) + edgeCount (n-60) + edgeCount (n-64)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 →
      (quadraticRow n).2 * (edgeCount n : ℤ) = (quadraticRow n).1) := by
  sorry

end OMA.S_oeis_a338124
