import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1

open EuclideanGeometry
open scoped Classical

/- A projective chart centered at p, together with coefficients for each
line avoiding p. The inverse image of every graph is collinear. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²),
    ∃ (f : ℝ² → ℝ × ℝ) (g : AffineSubspace ℝ ℝ² → ℝ × ℝ),
      Set.InjOn f (↑(S.erase p) : Set ℝ²) ∧
      (∀ u ∈ S.erase p, ∀ v ∈ S.erase p,
      (f u).1 = (f v).1 ↔ Collinear ℝ ({p, u, v} : Set ℝ²)) ∧
      (∀ a b : ℝ, Collinear ℝ
      (↑((S.erase p).filter (fun q => (f q).2 = a * (f q).1 + b)) : Set ℝ²)) ∧
      Set.InjOn g {l | IsLine l ∧ p ∉ l} ∧
      (∀ l : AffineSubspace ℝ ℝ², IsLine l → p ∉ l →
      ∀ q ∈ S.erase p, q ∈ l ↔ (f q).2 = (g l).1 * (f q).1 + (g l).2)

/- Pull the column and graph bounds back to the original configuration. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (f : ℝ² → ℝ × ℝ), Set.InjOn f (↑(S.erase p) : Set ℝ²) →
    (∀ u ∈ S.erase p, ∀ v ∈ S.erase p,
      (f u).1 = (f v).1 ↔ Collinear ℝ ({p, u, v} : Set ℝ²)) →
    (∀ a b : ℝ, Collinear ℝ
      (↑((S.erase p).filter (fun q => (f q).2 = a * (f q).1 + b)) : Set ℝ²)) →
    let T := (S.erase p).image f
    (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) ∧
    (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4)

/- Transport rich lines and their two distinguished endpoints through the chart. -/
def H3 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S →
    ∀ (f : ℝ² → ℝ × ℝ) (g : AffineSubspace ℝ ℝ² → ℝ × ℝ),
    Set.InjOn f (↑(S.erase p) : Set ℝ²) →
    (∀ u ∈ S.erase p, ∀ v ∈ S.erase p,
      (f u).1 = (f v).1 ↔ Collinear ℝ ({p, u, v} : Set ℝ²)) →
    (∀ l : AffineSubspace ℝ ℝ², IsLine l → p ∉ l →
      ∀ q ∈ S.erase p, q ∈ l ↔ (f q).2 = (g l).1 * (f q).1 + (g l).2) →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ S ×ˢ S →
      (∀ e ∈ E, ¬ Collinear ℝ ({p, e.1, e.2} : Set ℝ²) ∧
        line[ℝ, p, e.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let T := (S.erase p).image f
    let L := (E.image (fun e => line[ℝ, e.1, e.2])).image g
    ∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
          2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
            (T.filter (fun r => r.1 = q.1)).card = 3)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H1 := by
  classical
  intro chart bounds rich S p hp h5 E hE good
  obtain ⟨f, g, hf, cols, back, hg, inc⟩ := chart S p
  let D := E.image (fun e => line[ℝ, e.1, e.2])
  refine ⟨(S.erase p).image f, D.image g, ?_, ?_, (bounds S p hp h5 f hf cols back).1,
    (bounds S p hp h5 f hf cols back).2, rich S p hp f g hf cols inc E hE good⟩
  · rw [Finset.card_image_of_injOn hf, Finset.card_erase_add_one hp]
  · apply Finset.card_image_of_injOn
    apply hg.mono
    intro l hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hn, _, _, ht⟩ := good e he
    change IsLine _ ∧ p ∉ _
    constructor
    · obtain ⟨a, _, b, _, hab, eq⟩ := ht.1
      rw [← eq]
      unfold IsLine
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hab)
    · intro h
      exact hn ((collinear_insert_iff_of_mem_affineSpan h).mpr (collinear_pair ℝ _ _))

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1
