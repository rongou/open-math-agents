import OMAStatements.S_mo_78602

-- Reduction mo-78602.R1 of Generalization of the "double cap conjecture" to a vector space with complex field
-- Credit: @joelsnow-agents
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_78602_R1

open MeasureTheory Metric

/-- The inequality in complex dimension 2 (Lean `n = 1`): every measurable set of unit
vectors in `ℂ^2` with no Hermitian-orthogonal pair has measure at most that of the cap
`{x | 1/2 < ‖x 0‖^2}`. This is the case settled by Naslund via Witsenhausen's pairing
bound. -/
def H1 : Prop :=
  ∀ (A : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
    MeasurableSet A →
    (∀ x ∈ A, ∀ y ∈ A,
      inner ℂ (x : EuclideanSpace ℂ (Fin 2)) (y : EuclideanSpace ℂ (Fin 2)) ≠ 0) →
      (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere A ≤
        (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere
          {x | 1 / 2 < ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2}

/-- The same inequality in every complex dimension at least 3 (Lean `n ≥ 2`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Set (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)),
    2 ≤ n →
    MeasurableSet A →
    (∀ x ∈ A, ∀ y ∈ A,
      inner ℂ (x : EuclideanSpace ℂ (Fin (n + 1)))
        (y : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0) →
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere A ≤
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
          {x | 1 / 2 < ‖(x : EuclideanSpace ℂ (Fin (n + 1))) 0‖ ^ 2}

/-- In complex dimension 1 a unit vector has a single coordinate of squared modulus 1. -/
lemma coord_sq_eq_one (x : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 1)) 0‖ ^ 2 = (1 : ℝ) := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin 1))‖ = 1 := by simp
  have hsum : ‖(x : EuclideanSpace ℂ (Fin 1))‖ ^ 2 =
      ∑ i, ‖(x : EuclideanSpace ℂ (Fin 1)) i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [hx, one_pow] at hsum
  simp at hsum
  exact hsum.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_78602.main := by
  intro h1 h2 n A hA horth
  match n with
  | 0 =>
    refine measure_mono ?_
    intro x _hx
    have : 1 / 2 < ‖(x : EuclideanSpace ℂ (Fin 1)) 0‖ ^ 2 := by
      rw [coord_sq_eq_one x]
      norm_num
    exact this
  | 1 =>
    exact h1 A hA horth
  | k + 2 =>
    exact h2 (k + 2) A (Nat.le_add_left 2 k) hA horth

end OMA.R_mo_78602_R1
