import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Approximate the separating coordinate while realizing the same labelled
collinear subsets over the real algebraic numbers. Only the finite
restriction of the relabelling is constrained geometrically. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (x : ℝ² →ₗ[ℝ] ℝ), Set.InjOn x (T : Set ℝ²) →
    ∀ ε : ℝ, 0 < ε → ∃ f : ℝ² → ℝ², Function.Injective f ∧
      (∀ p ∈ T, |f p 0 - x p| < ε) ∧
      (∀ p ∈ T, ∀ i : Fin 2, IsAlgebraic ℚ (f p i)) ∧
      ∀ S ⊆ (T : Set ℝ²), Collinear ℝ (f '' S) ↔ Collinear ℝ S

/-- The separating ordinates and a marked nonsingular minor survive a small
perturbation, since the finitely many denominators stay away from zero. -/
def H2 : Prop :=
  ∀ (T : Finset ℝ²) (x : ℝ² → ℝ) (k : ℕ) (v : Fin k → Fin 4 → ℝ²)
    (c : Fin k → ℝ²), Set.InjOn x (T : Set ℝ²) →
    (∀ r, Function.Injective (v r)) → (∀ r i, v r i ∈ T) →
    Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
      (∏ j ∈ Finset.univ.erase i, (x (v r i) - x (v r j)))⁻¹ else 0) ≠ 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ² → ℝ, (∀ p ∈ T, |y p - x p| < ε) →
      Set.InjOn y (T : Set ℝ²) ∧
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (y (v r i) - y (v r j)))⁻¹ else 0) ≠ 0

/-- Relabelling the collinear subsets induces a correspondence on rich
lines, preserving their degrees and the supports of marked quadruples. -/
def H3 : Prop :=
  ∀ (T : Finset ℝ²) (f : ℝ² → ℝ²), Function.Injective f →
    (∀ S ⊆ (T : Set ℝ²), Collinear ℝ (f '' S) ↔ Collinear ℝ S) →
    ∀ b : ℕ, NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), b ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    let U := T.image f
    NonCollinearFor 5 (U : Set ℝ²) ∧
    (∀ p ∈ U, ∃ A : Finset (AffineSubspace ℝ ℝ²), b ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
    ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      ∃ M ∈ linesWithPointsFor 4 (U : Set ℝ²), ∀ p ∈ T, p ∈ L → f p ∈ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R20_H2_R3.H2 := by
  classical
  intro approx stable transport T b cap deg x k v c sep cin cm rows det
  have mem : ∀ r i, v r i ∈ T := by
    intro r i
    obtain ⟨_, _, h⟩ := (rows r).2
    exact (h i).1
  obtain ⟨ε, pos, ball⟩ := stable T x k v c sep (fun r => (rows r).1) mem det
  obtain ⟨f, inj, near, alg, coll⟩ := approx T x sep ε pos
  obtain ⟨sep', det'⟩ := ball (fun p => f p 0) near
  obtain ⟨cap', deg', lines⟩ := transport T f inj coll b cap deg
  refine ⟨T.image f, Finset.card_image_of_injective _ inj, ?_, cap', deg',
    fun r i => f (v r i), f ∘ c, ?_, inj.comp cin, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact alg q hq
  · intro p hp q hq he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg f (sep' ha hd he)
  · intro s
    exact Finset.mem_image_of_mem f (cm s)
  · intro r
    obtain ⟨L, hL, hr⟩ := (rows r).2
    obtain ⟨M, hM, incidence⟩ := lines L hL
    exact ⟨inj.comp (rows r).1, M, hM, fun i =>
      ⟨Finset.mem_image_of_mem f (hr i).1, incidence _ (hr i).1 (hr i).2⟩⟩
  · simpa only [Function.comp_apply, inj.eq_iff] using det'

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1
