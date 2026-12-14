import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- A projective chart preserves collinear triples and straightens both pencils. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (u v : ℝ²), u ≠ v →
    let U := T.filter (fun p => p ∉ line[ℝ, u, v])
    ∃ g : ℝ² → ℝ², Set.InjOn g (U : Set ℝ²) ∧
      (∀ a ∈ U, ∀ b ∈ U, ∀ p ∈ U, p ∈ line[ℝ, a, b] ↔ g p ∈ line[ℝ, g a, g b]) ∧
      (∀ p ∈ U, ∀ q ∈ U, ∀ i : Fin 2, g p i = g q i ↔
        line[ℝ, (if i = 0 then u else v), p] = line[ℝ, (if i = 0 then u else v), q])

/-- Restriction to the chart preserves anchor intersections and general position. -/
def H2 : Prop :=
  ∀ (T B : Finset ℝ²) (u v : ℝ²) (g : ℝ² → ℝ²),
    let U := T.filter (fun p => p ∉ line[ℝ, u, v])
    u ≠ v → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ b ∈ B, b ∉ line[ℝ, u, v]) →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b' ∈ B, ∃ e ∈ B, ∃ f ∈ B,
      a ≠ b' ∧ e ≠ f ∧ line[ℝ, a, b'] ≠ line[ℝ, e, f] ∧
      p ∈ line[ℝ, a, b'] ∧ p ∈ line[ℝ, e, f]) →
    Set.InjOn g (U : Set ℝ²) → (∀ a ∈ U, ∀ b ∈ U, ∀ p ∈ U, p ∈ line[ℝ, a, b] ↔ g p ∈ line[ℝ, g a, g b]) →
    let S := U.image g
    let E := B.image g
    S.card ≤ T.card ∧ T.card ≤ S.card + 4 ∧ E.card = B.card ∧
    NonCollinearFor 5 (S : Set ℝ²) ∧ E ⊆ S ∧ (∀ p ∈ S, p ∈ E ∨ ∃ a ∈ E, ∃ b' ∈ E, ∃ e ∈ E, ∃ f ∈ E,
      a ≠ b' ∧ e ≠ f ∧ line[ℝ, a, b'] ≠ line[ℝ, e, f] ∧
      p ∈ line[ℝ, a, b'] ∧ p ∈ line[ℝ, e, f])

/-- Removing a pencil centre leaves three points in each occupied fiber. -/
def H3 : Prop :=
  ∀ (T X : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (u v : ℝ²) (g : ℝ² → ℝ²),
    let U := T.filter (fun p => p ∉ line[ℝ, u, v])
    u ∈ T → v ∈ T → u ≠ v → X ⊆ T → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ p ∈ X, p ∉ line[ℝ, u, v] ∧ line[ℝ, u, p] ∈ A ∧ line[ℝ, v, p] ∈ A) →
    Set.InjOn (fun p => line[ℝ, u, p]) (X : Set ℝ²) →
    Set.InjOn (fun p => line[ℝ, v, p]) (X : Set ℝ²) →
    Set.InjOn g (U : Set ℝ²) → (∀ p ∈ U, ∀ q ∈ U, ∀ i : Fin 2, g p i = g q i ↔
        line[ℝ, (if i = 0 then u else v), p] = line[ℝ, (if i = 0 then u else v), q]) →
    let S := U.image g
    let Y := X.image g
    Y.card = X.card ∧ Y ⊆ S ∧
    (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (Y : Set ℝ²)) ∧
    (∀ p ∈ Y, ∀ i : Fin 2, (S.filter (fun q => q i = p i)).card = 3)

/-- Each deleted point spoils at most one rich line through a surviving point. -/
def H4 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (u v : ℝ²) (g : ℝ² → ℝ²),
    let U := T.filter (fun p => p ∉ line[ℝ, u, v])
    u ≠ v → NonCollinearFor 5 (T : Set ℝ²) → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    Set.InjOn g (U : Set ℝ²) → (∀ a ∈ U, ∀ b ∈ U, ∀ p ∈ U, p ∈ line[ℝ, a, b] ↔ g p ∈ line[ℝ, g a, g b]) →
    let S := U.image g
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      ∀ p ∈ U, (A.filter (fun L => p ∈ L)).card ≤
        (F.filter (fun L => g p ∈ L)).card + 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H2 := by
  intro chart anchors fibers richLines T B X D A u v h5 hB hX hgen hA hD hu hv huv havoid hp hi hj
  obtain ⟨g, hinj, hcol, hcoord⟩ := chart T u v huv
  obtain ⟨hs, hloss, he, hs5, hes, hspan⟩ :=
    anchors T B u v g huv h5 hB havoid hgen hinj hcol
  obtain ⟨hy, hys, hperm, hthree⟩ :=
    fibers T X A u v g hu hv huv hX hA hp hi hj hinj hcoord
  obtain ⟨F, hF, hdegree⟩ := richLines T A u v g huv h5 hA hinj hcol
  refine ⟨_, _, X.image g, F, hs, hloss, he, hy, hs5, hes, hys, hspan, hperm, hthree, hF, ?_⟩
  intro q hq
  obtain ⟨p, hx, rfl⟩ := Finset.mem_image.mp hq
  exact (hD p hx).trans (hdegree p (Finset.mem_filter.mpr ⟨hX hx, (hp p hx).1⟩))

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
