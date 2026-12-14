import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3

/-! Split four-point lines according to whether two points share a witness anchor. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Each anchor generates at most two external points on each of its secants.
Pairs of points sharing an anchor therefore account for cubically many lines. -/
def H1 : Prop :=
  ∀ (T A Q : Finset ℝ²) (W : ℝ² → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (T : Set ℝ²) → A ⊆ T → Q ⊆ T \ A →
      (∀ p ∈ Q, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ W p = {a, b, c, d}) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        T.filter (fun p => p ∈ L) ⊆ Q) →
      (F.filter fun L => ∃ p ∈ T.filter (fun x => x ∈ L), ∃ q ∈ T.filter (fun x => x ∈ L), p ≠ q ∧ ¬ Disjoint (W p) (W q)).card ≤ 8 * A.card ^ 3

/-- Sparsity for lines supported on four mutually disjoint sets of witnesses. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ (T A Q : Finset ℝ²)
    (W : ℝ² → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    A ⊆ T → Q ⊆ T \ A → A.card ^ 2 ≤ C * T.card →
      (∀ p ∈ Q, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ W p = {a, b, c, d}) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        T.filter (fun p => p ∈ L) ⊆ Q) →
      (∀ L ∈ F, ∀ p ∈ T.filter (fun x => x ∈ L), ∀ q ∈ T.filter (fun x => x ∈ L),
        p ≠ q → Disjoint (W p) (W q)) → k * F.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3.H2 := by
  intro collisions sparse s C hs
  obtain ⟨N, bound⟩ := sparse (8 * s) C (by omega)
  let d := 64 * s * C
  refine ⟨max N (d ^ 2 * C), ?_⟩
  intro T A Q hn cap sub outside budget W F gen rich _ _
  let B := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ T.filter (fun x => x ∈ L), ∃ q ∈ T.filter (fun x => x ∈ L), p ≠ q ∧ ¬ Disjoint (W p) (W q)
  have upper := collisions T A Q W F cap sub outside gen rich
  have upperB : (F.filter B).card ≤ 8 * A.card ^ 3 := by
    convert upper using 2
    ext L
    simp [B]
  have small := bound T A Q W (F.filter fun L => ¬ B L)
    ((le_max_left _ _).trans hn) cap sub outside budget gen
    (fun L h => rich L (Finset.mem_filter.mp h).1) (by
      intro L h p hp q hq ne
      by_contra fail
      exact (Finset.mem_filter.mp h).2 ⟨p, hp, q, hq, ne, fail⟩)
  have hlim := (le_max_right N (d ^ 2 * C)).trans hn
  have sq : (d * A.card) ^ 2 ≤ T.card ^ 2 := calc
    _ = d ^ 2 * A.card ^ 2 := mul_pow _ _ _
    _ ≤ d ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ budget
    _ = (d ^ 2 * C) * T.card := by ring
    _ ≤ T.card ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right T.card hlim
  have lin := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sq
  have cost : 8 * s * (F.filter B).card ≤ T.card ^ 2 := calc
    _ ≤ 8 * s * (8 * A.card ^ 3) := Nat.mul_le_mul_left _ upperB
    _ = (64 * s * A.card) * A.card ^ 2 := by ring
    _ ≤ (64 * s * A.card) * (C * T.card) := Nat.mul_le_mul_left _ budget
    _ = (d * A.card) * T.card := by dsimp [d]; ring
    _ ≤ T.card ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right T.card lin
  have split := Finset.card_filter_add_card_filter_not (s := F) (p := B)
  have total := congrArg ((8 * s) * ·) split
  rw [Nat.mul_add] at total
  change 8 * s * (F.filter B).card + 8 * s * (F.filter fun L => ¬ B L).card =
    8 * s * F.card at total
  have twice : 8 * s * F.card = 2 * (4 * s * F.card) := by ring
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R1
