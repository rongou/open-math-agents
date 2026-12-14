import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2

/-! Separate four disjoint anchor pairs by coloring their endpoints. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite four_points line_through)

-- Color the endpoints of each edge independently. For a given matching,
-- prescribing four distinct monochromatic edges costs at most a factor 4^8.
def H1 : Prop :=
  ∀ (α β γ : Type) (A : Finset γ) (E : γ → Finset β) (a b : β → α),
    (∀ j ∈ A, (E j).card = 4 ∧ ∀ p ∈ E j, ∀ q ∈ E j, p ≠ q →
      Disjoint ({a p,b p} : Finset α) {a q,b q}) →
    ∃ c : α → Fin 4, A.card ≤ 4^8 * (A.filter fun j =>
      ∀ i : Fin 4, ∃ p ∈ E j, c (a p) = i ∧ c (b p) = i).card

-- Join classes zero and one, and independently join classes two and three.
-- Count the common lines of the two resulting families of secants.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ C : ℕ, ∀ (B W : Finset ℝ²) (a b : ℝ² → ℝ²) (c : ℝ² → Fin 4),
    Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧
      W.filter (fun x => x ∈ line[ℝ,a p,b p]) = {p} ∧
      ∃ M ∈ B.offDiag.image (fun ab => line[ℝ,ab.1,ab.2]),
        line[ℝ,a p,b p] ≠ M ∧ W.filter (fun x => x ∈ M) = {p}) →
    let U := fun i : Fin 4 => W.filter fun p => c (a p) = i ∧ c (b p) = i
    let J := fun i j : Fin 4 => ((U i) ×ˢ (U j)).image (fun pq => line[ℝ,pq.1,pq.2])
    s * ((J 0 1) ∩ (J 2 3)).card ≤ B.card^4 + C

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2.H2 := by
  classical
  intro color sparse t ht
  obtain ⟨C,hC⟩ := sparse (t * 4^8) (by positivity)
  refine ⟨C, ?_⟩
  intro B W a b hd hn sec
  let E := fun L : AffineSubspace ℝ ℝ² => W.filter fun p => p ∈ L
  let A := (four_lines_finite W).toFinset.filter fun L =>
    ∀ p ∈ W, ∀ q ∈ W, p ≠ q → p ∈ L → q ∈ L →
      Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}
  obtain ⟨c,hc⟩ := color _ _ _ A E a b (by
    intro L hL
    obtain ⟨hfour,hm⟩ := Finset.mem_filter.mp hL
    refine ⟨four_points ((four_lines_finite W).mem_toFinset.mp hfour), ?_⟩
    intro p hp q hq hpq
    obtain ⟨hpW,hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqW,hqL⟩ := Finset.mem_filter.mp hq
    have h := hm p hpW q hqW hpq hpL hqL
    simpa only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton] using h)
  let U := fun i : Fin 4 => W.filter fun p => c (a p) = i ∧ c (b p) = i
  let J := fun i j : Fin 4 => ((U i) ×ˢ (U j)).image (fun pq => line[ℝ,pq.1,pq.2])
  let F := A.filter fun L => ∀ i : Fin 4, ∃ p ∈ E L, c (a p) = i ∧ c (b p) = i
  have sub : F ⊆ J 0 1 ∩ J 2 3 := by
    intro L hL
    obtain ⟨hA,hit⟩ := Finset.mem_filter.mp hL
    have four := (four_lines_finite W).mem_toFinset.mp (Finset.mem_filter.mp hA).1
    have join (i j : Fin 4) (hne : i ≠ j) : L ∈ J i j := by
      obtain ⟨p,hp,hpa,hpb⟩ := hit i
      obtain ⟨q,hq,hqa,hqb⟩ := hit j
      obtain ⟨hpW,hpL⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqW,hqL⟩ := Finset.mem_filter.mp hq
      have hpq : p ≠ q := by
        rintro rfl
        exact hne (hpa.symm.trans hqa)
      exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpW,hpa,hpb⟩, Finset.mem_filter.mpr ⟨hqW,hqa,hqb⟩⟩,
        line_through four hpL hqL hpq⟩
    exact Finset.mem_inter.mpr ⟨join 0 1 (by decide), join 2 3 (by decide)⟩
  calc t * A.card ≤ t * (4^8 * F.card) := Nat.mul_le_mul_left t hc
       _ = (t * 4^8) * F.card := (Nat.mul_assoc ..).symm
       _ ≤ (t * 4^8) * (J 0 1 ∩ J 2 3).card :=
         Nat.mul_le_mul_left _ (Finset.card_le_card sub)
       _ ≤ B.card^4 + C := hC B W a b c hd hn sec

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2_H2_R1
