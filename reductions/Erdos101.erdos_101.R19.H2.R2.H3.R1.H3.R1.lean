import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H3_R1

open EuclideanGeometry
open scoped Classical

/-- The conflict graph joining sites in a common coordinate fiber has maximum
degree four. Color it with five colors on each side and retain the heaviest
of the twenty-five pairs of color classes. -/
def H1 : Prop :=
  ∀ (T R : Finset ℝ²), R ⊆ T →
    (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) →
    ∀ (P : ℝ² → ℝ² → Prop) [DecidableRel P] (d : ℝ),
    (∀ z ∈ R, d ≤ ((T.filter (P z)).card : ℝ)) →
    ∃ A ⊆ R, ∃ B ⊆ T,
      (∀ i : Fin 2, Set.InjOn (fun x : ℝ² => x i) (A : Set ℝ²)) ∧
      (∀ i : Fin 2, Set.InjOn (fun x : ℝ² => x i) (B : Set ℝ²)) ∧
      d * R.card ≤ 25 * ((((A ×ˢ B).filter (fun e => P e.1 e.2)).card) : ℝ)

/-- Count rich joins between two partial permutations of the coordinate values.
The first endpoint occupies two full fibers and both endpoints are radial. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → (0 : ℝ²) ∈ T →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) →
    ∀ A ⊆ T, ∀ B ⊆ T,
    (∀ i : Fin 2, Set.InjOn (fun x : ℝ² => x i) (A : Set ℝ²)) →
    (∀ i : Fin 2, Set.InjOn (fun x : ℝ² => x i) (B : Set ℝ²)) →
    (∀ z ∈ A, (∀ i : Fin 2, (T.filter (fun x => x i = z i)).card = 3) ∧
      line[ℝ,(0 : ℝ²),z] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (((A ×ˢ B).filter (fun e =>
      line[ℝ,(0 : ℝ²),e.2] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ,e.2,e.1] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ) < δ * T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H3 := by
  intro select sparse ε hε
  obtain ⟨N, bound⟩ := sparse (ε ^ 2 / 25) (by positivity)
  refine ⟨N, ?_⟩
  intro T hN hzero h5 fibers R hRT marked
  let P := fun z y : ℝ² =>
    line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²)
  obtain ⟨A, hAR, B, hBT, injA, injB, heavy⟩ :=
    select T R hRT fibers P (ε * T.card) (fun z hz => (marked z hz).2.2)
  have small := bound T hN hzero h5 fibers A (hAR.trans hRT) B hBT injA injB
    (fun z hz => ⟨(marked z (hAR hz)).1, (marked z (hAR hz)).2.1⟩)
  change (((A ×ˢ B).filter (fun e => P e.1 e.2)).card : ℝ) < _ at small
  by_contra! large
  have lower := mul_le_mul_of_nonneg_left large (show 0 ≤ ε * T.card by positivity)
  nlinarith

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H3_R1
