import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2

/-! Split four-point lines by intersections among their selected anchor pairs. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite)

-- A fixed anchor participates in at most |B| selected private secants.
-- Two distinct supported points determine their common line.
def H1 : Prop :=
  ∀ (B W : Finset ℝ²) (a b : ℝ² → ℝ²),
    (∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧
      W.filter (fun x => x ∈ line[ℝ,a p,b p]) = {p}) →
    (((four_lines_finite W).toFinset).filter fun l =>
      ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
        ¬ Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}).card ≤ B.card ^ 3

-- Only count lines for which the four selected anchor pairs form a matching.
-- Each point also has an independent private secant through a second pair.
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ C : ℕ, ∀ (B W : Finset ℝ²) (a b : ℝ² → ℝ²),
    Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧
      W.filter (fun x => x ∈ line[ℝ,a p,b p]) = {p} ∧
      ∃ M ∈ B.offDiag.image (fun ab => line[ℝ,ab.1,ab.2]),
        line[ℝ,a p,b p] ≠ M ∧ W.filter (fun x => x ∈ M) = {p}) →
    t * (((four_lines_finite W).toFinset).filter fun l =>
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → p ∈ l → q ∈ l →
        Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}).card ≤ B.card ^ 4 + C

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2.H2 := by
  classical
  intro collisions matching s hs
  obtain ⟨C, hm⟩ := matching (2*s) (by omega)
  refine ⟨C + s*(2*s)^3, ?_⟩
  intro B W hd hn privateLines
  have pick (p : ℝ²) : ∃ a b : ℝ², p ∈ W →
      a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ W.filter (fun x => x ∈ line[ℝ,a,b]) = {p} ∧
      ∃ M ∈ B.offDiag.image (fun ab => line[ℝ,ab.1,ab.2]),
        line[ℝ,a,b] ≠ M ∧ W.filter (fun x => x ∈ M) = {p} := by
    by_cases hp : p ∈ W
    · obtain ⟨L,hL,M,hM,hn',hl,hr⟩ := privateLines p hp
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨ha,hb,hab'⟩ := Finset.mem_offDiag.mp hab
      exact ⟨a,b,fun _ => ⟨ha,hb,hab',hl,M,hM,hn',hr⟩⟩
    · exact ⟨p,p,fun h => (hp h).elim⟩
  choose a b spec using pick
  have bad := collisions B W a b fun p hp => by
    obtain ⟨ha,hb,hab,hf,_⟩ := spec p hp
    exact ⟨ha,hb,hab,hf⟩
  have good := hm B W a b hd hn spec
  let A := (four_lines_finite W).toFinset
  let P := fun l : AffineSubspace ℝ ℝ² =>
    ∀ p ∈ W, ∀ q ∈ W, p ≠ q → p ∈ l → q ∈ l →
      Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}
  have hb : (A.filter fun l => ¬ P l).card ≤ B.card^3 := by
    apply le_trans (Finset.card_le_card ?_) bad
    intro l hl
    obtain ⟨hlA,hnP⟩ := Finset.mem_filter.mp hl
    apply Finset.mem_filter.mpr
    refine ⟨hlA, ?_⟩
    unfold P at hnP
    push Not at hnP
    exact hnP
  change 2*s*(A.filter P).card ≤ B.card^4+C at good
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite W)]
  change s*A.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not P, Nat.mul_add]
  have h := Nat.mul_le_mul_left s hb
  by_cases big : 2*s ≤ B.card
  · have bound := Nat.mul_le_mul_right (B.card^3) big
    rw [show B.card ^ 4 = B.card * B.card^3 by ring] at good ⊢
    rw [Nat.mul_assoc] at good bound
    omega
  · have bound := Nat.mul_le_mul_left s (Nat.pow_le_pow_left (Nat.le_of_lt (lt_of_not_ge big)) 3)
    nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1
