import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

/-- A finite planar configuration has a separating linear coordinate. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², ∃ x : ℝ² →ₗ[ℝ] ℝ, Set.InjOn x (T : Set ℝ²)

/-- Vanishing barycentric constraints on all quadruples imply quadratic
interpolation on each rich line. -/
def H2 : Prop :=
  ∀ (T : Finset ℝ²) (x : ℝ² →ₗ[ℝ] ℝ), Set.InjOn x (T : Set ℝ²) →
    ∀ f : T → ℝ,
    (∀ v : Fin 4 → T, Function.Injective v →
      (∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∀ i, (v i).val ∈ L) →
      ∑ p : T, (∑ i : Fin 4, if (v i).val = p.val then
        (∏ j ∈ Finset.univ.erase i, (x (v i) - x (v j)))⁻¹ else 0) * f p = 0) →
    ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 2 ∧ ∀ p : T, p.val ∈ L →
        f p = MvPolynomial.eval (fun i => p.val i) Q

/-- A nullity bound for a matrix with finitely many columns gives a
nonsingular minor of complementary size. -/
def H3 : Prop :=
  ∀ (I J : Type) [Fintype J] (A : Matrix I J ℝ) (D : ℝ),
    (∀ (m : ℕ) (F : Fin m → J → ℝ), (∀ j i, ∑ p, A i p * F j p = 0) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p, ∑ j, a j * F j p = 0) →
    ∃ (k : ℕ) (r : Fin k → I) (c : Fin k → J),
      (Fintype.card J : ℝ) ≤ k + D ∧ Function.Injective c ∧
      Matrix.det (A.submatrix r c) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R20_H2_R3.H1 := by
  classical
  intro separate interpolate extract T D _ bounded
  obtain ⟨x, hx⟩ := separate T
  let I := {v : Fin 4 → T // Function.Injective v ∧
    ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∀ i, (v i).val ∈ L}
  let A : Matrix I T ℝ := fun v p => ∑ i : Fin 4, if (v.val i).val = p.val then
    (∏ j ∈ Finset.univ.erase i, (x (v.val i) - x (v.val j)))⁻¹ else 0
  have dep : ∀ (m : ℕ) (F : Fin m → T → ℝ), (∀ j i, ∑ p, A i p * F j p = 0) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p, ∑ j, a j * F j p = 0 := by
    intro m F hF hm
    let G (j : Fin m) (p : ℝ²) := if h : p ∈ T then F j ⟨p,h⟩ else 0
    obtain ⟨a, ha, h⟩ := bounded m G (by
      intro j L hL
      obtain ⟨Q, hQ, he⟩ := interpolate T x hx (F j)
        (fun v hv h => hF j ⟨v, hv, h⟩) L hL
      exact ⟨Q, hQ, fun p hp hl => by simpa [G, hp] using he ⟨p,hp⟩ hl⟩) hm
    exact ⟨a, ha, fun p => by simpa [G, p.property] using h p p.property⟩
  obtain ⟨k, r, c, hk, hc, hd⟩ := extract I T A D dep
  refine ⟨x, k, fun s i => (r s |>.val i).val, fun s => (c s).val, hx,
    by simpa using hk, Subtype.val_injective.comp hc, fun s => (c s).property, ?_, hd⟩
  intro s
  obtain ⟨L, hL, h⟩ := (r s).property.2
  exact ⟨Subtype.val_injective.comp (r s).property.1, L, hL,
    fun i => ⟨((r s).val i).property, h i⟩⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
