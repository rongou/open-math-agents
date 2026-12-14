import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite)

/-- A positive fraction of square interpolation matrices in the focal configuration
are singular. This requires no control of an additional evaluation point. -/
def H1 : Prop :=
  ∀ η t : ℝ, 0 < η → 0 < t → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V W S : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      W ⊆ V → η * (V.card : ℝ) ≤ W.card →
      (0 : ℝ²) ∈ V → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      S ⊆ V → t * (V.card : ℝ) ≤ S.card →
      (∀ p ∈ S, t * (V.card : ℝ) ≤
        ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
      let P := restrictTotalDegree (Fin 2) ℝ d
      let m := Module.finrank ℝ P
      c * (S.card : ℝ) ^ m ≤
        (Finset.univ.filter (fun u : Fin m → ↥S =>
          ¬ Function.Injective (fun F : P => fun j => eval (fun i => (u j).val i) F.val))).card

/-- Amplify singularity of square samples to rank deficiency after one more draw.
In a singular square sample at least one row lies in the span of the others.
By exchangeability the last row is redundant with probability at least a/r.
Conditional on the prefix, two independent rows both fall in its span with
probability equal to the square of the one-row probability. -/
def H2 : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Type) (S : Finset A) (v : A → E →ₗ[ℝ] ℝ) (a : ℝ), 0 < a →
    let r := Module.finrank ℝ E
    a * (S.card : ℝ) ^ r ≤
      (Finset.univ.filter (fun u : Fin r → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card →
    (a / (r + 1 : ℝ)) ^ 2 * (S.card : ℝ) ^ (r + 1) ≤
      (Finset.univ.filter (fun u : Fin (r + 1) → ↥S =>
        ¬ Function.Injective (fun x : E => fun j => v (u j).val x))).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1.H1 := by
  intro square extend η t hη ht
  obtain ⟨d, a, ha, N, h⟩ := square η t hη ht
  let P := restrictTotalDegree (Fin 2) ℝ d
  let r := Module.finrank ℝ P
  refine ⟨d, (a / (r + 1 : ℝ)) ^ 2, by positivity, N, ?_⟩
  intro V W S hN hnc hWV hW hO hX hY hweb hSV hS hdeg
  let v (p : ℝ²) : P →ₗ[ℝ] ℝ :=
    (aeval (fun i => p i)).toLinearMap.comp P.subtype
  exact extend P ℝ² S v a ha
    (h V W S hN hnc hWV hW hO hX hY hweb hSV hS hdeg)

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1_H1_R1
