import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4
-- Credit: @perturbedmuffin
-- Two shears (x, y) -> (x + t y, y) and then (x, y) -> (x, y + s x): each parameter only has to avoid the
-- finitely many values at which two points of the set get the same coordinate.

namespace GenericCoords

/-- The composition of two shears, as a linear equivalence of the plane. -/
theorem shear_equiv (t s : ℝ) : ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
    ∀ p : EuclideanSpace ℝ (Fin 2), (e p) 0 = p 0 + t * p 1 ∧ (e p) 1 = p 1 + s * (p 0 + t * p 1) := by
  refine ⟨{ toFun := fun p => WithLp.toLp 2 ![p 0 + t * p 1, p 1 + s * (p 0 + t * p 1)]
            invFun := fun q => WithLp.toLp 2 ![q 0 - t * (q 1 - s * q 0), q 1 - s * q 0]
            map_add' := ?_
            map_smul' := ?_
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro p q
    ext i
    fin_cases i <;> simp <;> ring
  · intro c p
    ext i
    fin_cases i <;> simp <;> ring
  · intro p
    ext i
    fin_cases i <;> simp
  · intro q
    ext i
    fin_cases i <;> simp
  · intro p
    constructor <;> simp

/-- A linear change of coordinates after which the points of a finite set have pairwise distinct
first coordinates and pairwise distinct second coordinates: two shears with generic parameters. -/
theorem generic (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  have hx : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro p hp q hq hpq heq
    by_cases h1 : p 1 = q 1
    · apply hpq
      ext i
      fin_cases i
      · show p 0 = q 0
        rw [h1] at heq
        linarith
      · exact h1
    · apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      show (q 0 - p 0) / (p 1 - q 1) = t
      rw [div_eq_iff hne]
      linarith
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (pq.2 1 - pq.1 1) / ((pq.1 0 + t * pq.1 1) - (pq.2 0 + t * pq.2 1))))
  obtain ⟨e, he⟩ := shear_equiv t s
  refine ⟨e, fun p hp q hq hpq => ?_⟩
  rw [(he p).1, (he q).1, (he p).2, (he q).2]
  refine ⟨hx p hp q hq hpq, fun heq => ?_⟩
  apply hs
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have hne : (p 0 + t * p 1) - (q 0 + t * q 1) ≠ 0 := sub_ne_zero.mpr (hx p hp q hq hpq)
  show (q 1 - p 1) / ((p 0 + t * p 1) - (q 0 + t * q 1)) = s
  rw [div_eq_iff hne]
  linarith

end GenericCoords

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2.H1 := by
  intro S
  exact GenericCoords.generic S
