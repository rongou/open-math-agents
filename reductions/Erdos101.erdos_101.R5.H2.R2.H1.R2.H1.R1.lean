import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R2

/-!
Project onto a generic axis and cut the ordered points into equal-size blocks.
A four-point line with two points in a common block consumes a pair in that
block. Summing these pair budgets discards few incidences. Pigeonholing the
four surviving block indices and the marked position gives the first step.
The second step concerns only lines crossing four fixed, ordered strips.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extract four separated blocks, retaining a positive density of marks
each incident to a linear number of transversals. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ V S : Finset ℝ², N ≤ V.card → S ⊆ V → ρ * (V.card : ℝ) ≤ S.card →
      (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²), ρ * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      ∃ (B : Fin 4 → Finset ℝ²) (u : ℝ² →ₗ[ℝ] ℝ) (j : Fin 4) (T : Finset ℝ²),
        (∀ i, B i ⊆ V) ∧ (∀ i k, i < k → ∀ x ∈ B i, ∀ y ∈ B k, u x < u y) ∧
        T ⊆ S ∧ T ⊆ B j ∧ a * (V.card : ℝ) ≤ T.card ∧
        ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), a * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            ∀ i, ∃ x ∈ B i, x ∈ L

/-- Algebraic concentration in a marked strip of a dense family of
four-strip transversals in a focal-triangle configuration. -/
def H2 : Prop :=
  ∀ η a : ℝ, 0 < η → 0 < a → ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V →
      NonCollinearFor 5 (V : Set ℝ²) →
      let q : Fin 3 → ℝ² := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
      let P := fun i : Fin 3 => W.image (fun p => line[ℝ, q i, p])
      (∀ i, q i ∈ V) → η * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, η * (V.card : ℝ) ≤ (P i).card) →
      ∀ (B : Fin 4 → Finset ℝ²) (u : ℝ² →ₗ[ℝ] ℝ) (j : Fin 4) (T : Finset ℝ²),
        (∀ i, B i ⊆ V) → (∀ i k, i < k → ∀ x ∈ B i, ∀ y ∈ B k, u x < u y) →
        T ⊆ B j → a * (V.card : ℝ) ≤ T.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), a * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            ∀ i, ∃ x ∈ B i, x ∈ L) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          b * T.card ≤ (T.filter (fun p => eval (fun j => p j) F = 0)).card

/-- All ordered draws from a positive-density zero set witness singularity. -/
lemma sample :
  ∀ (d : ℕ) (c : ℝ) (S Z : Finset ℝ²), 0 < c → Z ⊆ S → c * S.card ≤ Z.card →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      (∀ p ∈ Z, eval (fun j => p j) F = 0) →
      let m := (d + 2).choose 2
      c ^ m * (S.card : ℝ) ^ m ≤ (Finset.univ.filter (fun x : Fin m → S =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => (x i).val j) P = 0)).card := by
  intro d c S Z hc hZS hmass F hF hd hzero
  classical
  let m := (d + 2).choose 2
  let lift (x : Fin m → Z) (i : Fin m) : S := ⟨(x i).val, hZS (x i).property⟩
  have hinj : Function.Injective lift := by
    intro x y h
    funext i
    exact Subtype.ext (congrArg (fun z : S => z.val) (congrFun h i))
  let G := Finset.univ.filter (fun x : Fin m → S =>
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ i, eval (fun j => (x i).val j) P = 0)
  have hsub : Finset.univ.image lift ⊆ G := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, hF, hd, fun i => hzero _ (x i).property⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcount
  have hn : Z.card ^ m ≤ G.card := by simpa using hcount
  change c ^ m * (S.card : ℝ) ^ m ≤ G.card
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hmass m).trans (by exact_mod_cast hn)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2.H1 := by
  intro extract concentrate η ρ hη hρ
  obtain ⟨a, ha, N, blocks⟩ := extract ρ hρ
  obtain ⟨d, b, hb, M, curve⟩ := concentrate η a hη ha
  refine ⟨d, (b * a) ^ ((d + 2).choose 2), by positivity, max N M, ?_⟩
  intro V W S hn hWV hSV hnc q P hq hW hlines hdis hsz hS hdeg
  obtain ⟨B, u, j, T, hBV, hord, hTS, hTB, hT, hcross⟩ :=
    blocks V S (by omega) hSV hS hdeg
  obtain ⟨F, hF, hd, hz⟩ := curve V W (by omega) hWV hnc hq hW hlines hdis hsz
    B u j T hBV hord hTB hT hcross
  let Z := T.filter (fun p => eval (fun j => p j) F = 0)
  have hcard : (S.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hSV
  have hmass : (b * a) * S.card ≤ Z.card := calc
    _ = b * (a * S.card) := by ring
    _ ≤ b * T.card := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hcard ha.le).trans hT) hb.le
    _ ≤ _ := hz
  exact sample d (b * a) S Z (mul_pos hb ha) ((Finset.filter_subset ..).trans hTS)
    hmass F hF hd (fun _ hp => (Finset.mem_filter.mp hp).2)

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2_H1_R1
