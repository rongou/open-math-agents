import Mathlib

/-!
# A parity obstruction to a single cohomology growth asymptotic

Source: https://mathoverflow.net/questions/382510

Take a graded rational vector space with three degree-zero basis
vectors and their degree-one partners. Give the first pair one
color and the other two pairs a second color. On adjacent tensor
factors the differential raises the degree of the first factor
along its pair exactly when the two colors coincide.

The local terms use the Koszul sign. On each fixed color word the
complex is a tensor product, with an acyclic factor if two adjacent
colors coincide. The alternating color words therefore give the
dimension, with different normalized constants for even and odd
tensor lengths.
-/

namespace OMA.S_mo_382510

abbrev Letter := Fin 3 × Bool

abbrev Word (n : ℕ) := Fin n → Letter

def degree (l : Letter) : ℕ :=
  if l.2 then 1 else 0

def firstColor (l : Letter) : Prop :=
  l.1 = 0

def prefixDegree {n : ℕ} (u : Word n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if j < i then degree (u j) else 0

noncomputable def differential (n : ℕ) : Matrix (Word n) (Word n) ℚ := by
  classical
  exact Matrix.of fun v u =>
    ∑ i : Fin n,
      if hi : i.val + 1 < n then
        let j : Fin n := ⟨i.val + 1, hi⟩
        if (u i).2 = false ∧ (firstColor (u i) ↔ firstColor (u j)) ∧
            v = Function.update u i ((u i).1, true)
        then (-1 : ℚ) ^ prefixDegree u i
        else 0
      else 0

noncomputable def homologyDimension (n : ℕ) : ℕ :=
  Fintype.card (Word n) - 2 * (differential n).rank

theorem main :
    (∀ n : ℕ, differential n * differential n = 0) ∧
    (∀ n : ℕ, 0 < n →
      homologyDimension n =
        if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2)) ∧
    ¬ ∃ (C a : ℝ) (b : ℤ), 0 < C ∧ 0 < a ∧ IsAlgebraic ℚ a ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (homologyDimension n : ℝ))
        (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b) := by
  sorry

end OMA.S_mo_382510
