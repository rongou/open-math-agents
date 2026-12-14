import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1

/-! Four-color extraction for marked four-point secants. -/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Independently color the vertices. An edge survives with probability
two over 256 when its marked endpoints receive colors zero and one
and the two remaining vertices receive the remaining colors. -/
def H1 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E : Finset (α × α)) (S : ↥E → Finset α),
    (∀ e, (S e).card = 4 ∧ e.1.1 ∈ S e ∧ e.1.2 ∈ S e ∧ e.1.1 ≠ e.1.2) →
    ∃ χ : α → Fin 4, ∃ G ⊆ E, E.card ≤ 128 * G.card ∧
      ∀ e : ↥E, e.1 ∈ G → χ e.1.1 = 0 ∧ χ e.1.2 = 1 ∧
        (S e).image χ = Finset.univ

/-- In a dense family of distinct four-color transversals, a bounded-degree
curve captures linearly many of the marked color-zero points. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U : Finset ℝ²) (G : Finset (ℝ² × ℝ²)) (χ : ℝ² → Fin 4),
    N ≤ U.card → G ⊆ U ×ˢ U → η * (U.card : ℝ) ^ 2 ≤ G.card →
    (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    (∃ z : ↥G → ℝ², Function.Injective z ∧ ∀ p : ↥G,
      (z p) 1 = p.1.1 0 * (z p) 0 - p.1.1 1 ∧
      (z p) 1 = p.1.2 0 * (z p) 0 - p.1.2 1 ∧
      χ p.1.1 = 0 ∧ χ p.1.2 = 1 ∧
      ((U.filter (fun a => (z p) 1 = a 0 * (z p) 0 - a 1)).image χ) = Finset.univ) →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      c * (U.card : ℝ) ≤
        ((G.image Prod.fst).filter (fun a => eval (fun j => a j) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1.H1 := by
  intro color geom δ hδ
  obtain ⟨d,c,hc,N,hgeom⟩ := geom (δ ^ 2 / 128) (by positivity)
  refine ⟨d,c,hc,N,?_⟩
  intro U E hN hne hEU hdis hcap hz hl hr
  obtain ⟨z, hinj, hinc⟩ := hz
  let S (e : ↥E) := U.filter (fun a => (z e) 1 = a 0 * (z e) 0 - a 1)
  obtain ⟨χ,G,hGE,hsize,hχ⟩ := color E S (by
    intro e
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hEU e.2)
    refine ⟨(hinc e).2.2, Finset.mem_filter.mpr ⟨ha,(hinc e).1⟩,
      Finset.mem_filter.mpr ⟨hb,(hinc e).2.1⟩, ?_⟩
    intro he
    exact Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem Prod.fst e.2)
      (he.symm ▸ Finset.mem_image_of_mem Prod.snd e.2))
  obtain ⟨p,hp⟩ := hne
  let F := E.filter (fun e => e.2 = p.2)
  have hF : F.card ≤ (E.image Prod.fst).card := by
    calc
      F.card = (F.image Prod.fst).card := by
        symm
        apply Finset.card_image_of_injOn
        intro a ha b hb he
        exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset ..))
  have hA := (hr p.2 (Finset.mem_image_of_mem Prod.snd hp)).trans (Nat.cast_le.mpr hF)
  have hE := OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1.sum_left_fibers
    E (E.image Prod.fst) (fun _ h => h) _ hl
  have htotal := hE.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..)))
  have hdense := (mul_le_mul_of_nonneg_left hA (show 0 ≤ δ * (U.card : ℝ) by positivity)).trans htotal
  let lift (e : ↥G) : ↥E := ⟨e.1,hGE e.2⟩
  obtain ⟨P,hP,hdeg,hm⟩ := hgeom U G χ hN (hGE.trans hEU) (by
    have hs : (E.card : ℝ) ≤ 128 * G.card := by exact_mod_cast hsize
    have hd : δ ^ 2 * (U.card : ℝ) ^ 2 ≤ E.card := by
      calc
        _ = (δ * U.card) * (δ * U.card) := by ring
        _ ≤ _ := hdense
    linarith only [hd, hs]) hcap
    ⟨fun e => z (lift e), fun _ _ h => Subtype.ext (congrArg (fun p : ↥E => p.val) (hinj h)),
      fun e => ⟨(hinc (lift e)).1,(hinc (lift e)).2.1,hχ (lift e) e.2⟩⟩
  exact ⟨P,hP,hdeg,hm.trans (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.image_subset_image hGE))))⟩

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1
