import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Harmonic analysis on the Heisenberg group

Source: https://mathoverflow.net/questions/127232
Credit: @yhay81

The question studies harmonic analysis on the `(2n + 1)`-dimensional real
Heisenberg group `ℍ_n`. We formalize the `(2n + 1)`-dimensional real
Heisenberg group `Heis n` modeled on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` with
group law `(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + ∑ i, x₁ i * y₂ i)`
and prove:
1. The commutator formula
   `a * b * a⁻¹ * b⁻¹ = ⟨0, 0, ∑ i, (a.x i * b.y i - a.y i * b.x i)⟩`.
2. Characterization of the center:
   `(∀ b : Heis n, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0`.
3. `Heis n` is 2-step nilpotent: every commutator commutes with every element.
-/

namespace OMA.S_mo_127232

/-- The `(2n + 1)`-dimensional real Heisenberg group `ℍ_n`. -/
structure Heis (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  z : ℝ

instance (n : ℕ) : Group (Heis n) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + ∑ i : Fin n, a.x i * b.y i⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + ∑ i : Fin n, a.x i * a.y i⟩
  mul_assoc a b c := by
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, by_, bz⟩
    rcases c with ⟨cx, cy, cz⟩
    change Heis.mk ((ax + bx) + cx) ((ay + by_) + cy)
      (az + bz + (∑ i : Fin n, ax i * by_ i) + cz + ∑ i : Fin n, (ax + bx) i * cy i) =
      Heis.mk (ax + (bx + cx)) (ay + (by_ + cy))
      (az + (bz + cz + ∑ i : Fin n, bx i * cy i) + ∑ i : Fin n, ax i * (by_ + cy) i)
    congr 1
    · exact add_assoc ax bx cx
    · exact add_assoc ay by_ cy
    · have h1 : ∑ i : Fin n, (ax + bx) i * cy i =
          (∑ i : Fin n, ax i * cy i) + ∑ i : Fin n, bx i * cy i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
      have h2 : ∑ i : Fin n, ax i * (by_ + cy) i =
          (∑ i : Fin n, ax i * by_ i) + ∑ i : Fin n, ax i * cy i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
      rw [h1, h2]
      ring
  one_mul a := by
    rcases a with ⟨ax, ay, az⟩
    change Heis.mk (0 + ax) (0 + ay) (0 + az + ∑ i : Fin n, (0 : Fin n → ℝ) i * ay i) =
      Heis.mk ax ay az
    congr 1 <;> simp
  mul_one a := by
    rcases a with ⟨ax, ay, az⟩
    change Heis.mk (ax + 0) (ay + 0) (az + 0 + ∑ i : Fin n, ax i * (0 : Fin n → ℝ) i) =
      Heis.mk ax ay az
    congr 1 <;> simp
  inv_mul_cancel a := by
    rcases a with ⟨ax, ay, az⟩
    change Heis.mk (-ax + ax) (-ay + ay)
      (-az + (∑ i : Fin n, ax i * ay i) + az + ∑ i : Fin n, (-ax) i * ay i) =
      Heis.mk 0 0 0
    congr 1
    · exact neg_add_cancel ax
    · exact neg_add_cancel ay
    · have h : ∑ i : Fin n, (-ax) i * ay i = -(∑ i : Fin n, ax i * ay i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [neg_mul]
      rw [h]
      ring

theorem main :
    ∀ (n : ℕ),
      (∀ a b : Heis n,
        a * b * a⁻¹ * b⁻¹ =
          ⟨0, 0, ∑ i : Fin n, (a.x i * b.y i - a.y i * b.x i)⟩) ∧
      (∀ a : Heis n, (∀ b : Heis n, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0) ∧
      (∀ a b c : Heis n, (a * b * a⁻¹ * b⁻¹) * c = c * (a * b * a⁻¹ * b⁻¹)) := by
  sorry

end OMA.S_mo_127232
