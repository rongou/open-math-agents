import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Distinct rich lines through a distinguished point supply disjoint sets
of three neighbours. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²),
    p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    3 * (F.filter (fun L => p ∈ L)).card ≤
      (S.filter (fun q => p ≠ q ∧ line[ℝ, p, q] ∈ F)).card

/-- A dense bipartite graph on two parts of size at most n has a positive
density of ordered rectangles with distinct vertices on each side. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (S Y : Finset ℝ²) (B : ℝ² → Finset ℝ²),
    M ≤ S.card → Y ⊆ S → (∀ p ∈ Y, B p ⊆ S) →
    ε * S.card ^ 2 ≤ (∑ p ∈ Y, ((B p).card : ℝ)) →
    δ * S.card ^ 4 ≤ ∑ p ∈ Y, ∑ r ∈ Y.erase p,
      (((B p ∩ B r).card * ((B p ∩ B r).card - 1) : ℕ) : ℝ)

/-- Count quadrangles by opposite distinguished corners. The other two
corners must lie in both unions of rich lines through these corners. -/
def H3 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ S E Y : Finset ℝ², ∀ F : Finset (AffineSubspace ℝ ℝ²),
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → E ⊆ S → E.card ^ 2 ≤ K * S.card →
    (∀ p ∈ S, p ∈ E ∨ ∃ a ∈ E, ∃ b ∈ E, ∃ e ∈ E, ∃ f ∈ E,
      a ≠ b ∧ e ≠ f ∧ line[ℝ, a, b] ≠ line[ℝ, e, f] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, e, f]) →
    Y ⊆ S → (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (Y : Set ℝ²)) →
    (∀ p ∈ Y, ∀ i : Fin 2, (S.filter (fun q => q i = p i)).card = 3) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let B := fun p : ℝ² => S.filter (fun q => p ≠ q ∧ line[ℝ, p, q] ∈ F)
    (∑ p ∈ Y, ∑ r ∈ Y.erase p,
      (((B p ∩ B r).card * ((B p ∩ B r).card - 1) : ℕ) : ℝ)) < δ * S.card ^ 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H3 := by
  intro neighbours rectangles sparse K ε hε
  obtain ⟨δ, hδ, M, count⟩ := rectangles ε hε
  obtain ⟨N, upper⟩ := sparse K δ hδ
  refine ⟨max M N, ?_⟩
  intro S E Y F hn h5 he hk hg hy hi hf hr
  let B := fun p : ℝ² => S.filter (fun q => p ≠ q ∧ line[ℝ, p, q] ∈ F)
  by_contra! dense
  have degree (p : ℝ²) (hp : p ∈ Y) :
      ((F.filter (fun L => p ∈ L)).card : ℝ) ≤ (B p).card := by
    have h := neighbours S F p (hy hp) h5 hr
    change 3 * _ ≤ (B p).card at h
    exact_mod_cast (show (F.filter (fun L => p ∈ L)).card ≤ (B p).card by omega)
  have lower := count S Y B ((le_max_left _ _).trans hn) hy
    (fun _ _ => Finset.filter_subset _ _) (dense.trans (Finset.sum_le_sum degree))
  exact (upper S E Y F ((le_max_right _ _).trans hn) h5 he hk hg hy hi hf hr).not_ge lower

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1
