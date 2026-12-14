import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical

/-- Choose two generating secants for every non-anchor. A given anchor
occurs in certificates for at most twice the number of anchors in cells,
since each secant contains at most two further points. Thus pairs of
cells sharing a certificate anchor cost only O(card A * card S) lines.
For every remaining line, a random four-coloring makes the four
certificates monochromatic in prescribed distinct colors with probability
at least four to the power minus sixteen. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (S A : Finset ℝ²) (J : Finset (AffineSubspace ℝ ℝ²)),
    A ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ z ∈ S, z ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A,
      a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,e]) →
    (↑J : Set _) ⊆ linesWithPointsFor 4 (S : Set ℝ²) →
    ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ A) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∃ F ⊆ J, J.card ≤ d * F.card + d * A.card * S.card ∧
        ∀ L ∈ F, ∃ x : Fin 4 → ℝ², Function.Injective x ∧
          ∀ i, x i ∈ S ∧ x i ∈ L ∧
            ∃ a ∈ B i, ∃ b ∈ B i, ∃ c ∈ B i, ∃ e ∈ B i,
              a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
              x i ∈ line[ℝ,a,b] ∧ x i ∈ line[ℝ,c,e]

/-- Bound common transversals of four separately generated sets of
secant intersections. Only two points on each transversal need both
coordinate fibers full. Points elsewhere in S need no certificates. -/
def H2 : Prop :=
  ∀ h C : ℕ, 0 < h → ∃ N : ℕ, ∀ (S : Finset ℝ²) (B : Fin 4 → Finset ℝ²),
    N ≤ S.card → (∀ i, B i ⊆ S ∧ (B i).card ^ 2 ≤ C * S.card) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ (i : Fin 2) (t : ℝ), (S.filter (fun x => x.ofLp i = t)).card ≤ 3) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (↑F : Set _) ⊆ linesWithPointsFor 4 (S : Set ℝ²) →
      (∀ L ∈ F, ∃ x : Fin 4 → ℝ², Function.Injective x ∧
        ∀ i, x i ∈ S ∧ x i ∈ L ∧
          ∃ a ∈ B i, ∃ b ∈ B i, ∃ c ∈ B i, ∃ e ∈ B i,
            a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
            x i ∈ line[ℝ,a,b] ∧ x i ∈ line[ℝ,c,e]) →
      (∀ L ∈ F, 2 ≤ (S.filter (fun x => x ∈ L ∧ ∀ i : Fin 2,
        (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3)).card) →
      h * F.card < S.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2.H3 := by
  intro extract bound k C hk
  obtain ⟨d, hd, split⟩ := extract
  let h := 2*k*d
  have hp : 0 < h := by dsimp [h]; positivity
  obtain ⟨N, small⟩ := bound h C hp
  refine ⟨max N (h^2*C+1), ?_⟩
  intro S A hn sub budget cap gen fibers J rich cells
  obtain ⟨B, subB, disj, F, subF, size, cert⟩ := split S A J sub cap gen rich
  have few := small S B ((le_max_left _ _).trans hn)
    (fun i => ⟨(subB i).trans sub,
      (Nat.pow_le_pow_left (Finset.card_le_card (subB i)) 2).trans budget⟩)
    disj cap fibers F (fun _ hm => rich (subF hm)) cert (fun L hm => cells L (subF hm))
  have large := (le_max_right _ _).trans hn
  have cheap : h * A.card < S.card := by
    by_contra! expensive
    have sq := Nat.pow_le_pow_left expensive 2
    rw [mul_pow] at sq
    have b := Nat.mul_le_mul_left (h^2) budget
    have lt := Nat.mul_lt_mul_of_pos_right (show h^2*C < S.card by omega)
      (show 0 < S.card by omega)
    nlinarith only [sq, b, lt]
  have cost := Nat.mul_lt_mul_of_pos_right cheap (show 0 < S.card by omega)
  have total := Nat.mul_le_mul_left (2*k) size
  dsimp [h] at few cost
  nlinarith only [few, cost, total]

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H3_R1
