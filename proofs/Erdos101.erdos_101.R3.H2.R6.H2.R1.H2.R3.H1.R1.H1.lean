import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1

-- Step Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3.H1.R1
-- H1 := many four-point lines give a nonempty subconfiguration where every point has degree >= n/(4s).
-- Proof: prune by strong induction. While some point p has 4s deg(p) < n, delete p and the lines
-- through p. The invariant n |V| <= 4s |E| survives each deletion strictly, so E stays nonempty;
-- the surviving lines keep all their points, so they stay four-point lines of the smaller set.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101E1P

lemma prune {α β : Type} (inc : α → β → Prop) (t n : ℕ) :
    ∀ (k : ℕ) (V : Finset α) (E : Finset β), V.card = k → E.Nonempty → n * V.card ≤ t * E.card →
    ∃ V' ⊆ V, ∃ E' ⊆ E, E'.Nonempty ∧ (∀ L ∈ E', ∀ p ∈ V, inc p L → p ∈ V') ∧
      ∀ p ∈ V', n ≤ t * (E'.filter (fun L => inc p L)).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V E hk hE hle
    by_cases hall : ∀ p ∈ V, n ≤ t * (E.filter (fun L => inc p L)).card
    · exact ⟨V, subset_rfl, E, subset_rfl, hE, fun L _ p hp _ => hp, hall⟩
    · push_neg at hall
      obtain ⟨p, hp, hlow⟩ := hall
      have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun L => inc p L)
      have hV1 : (V.erase p).card + 1 = V.card := Finset.card_erase_add_one hp
      have hle1 : n * (V.erase p).card < t * (E.filter (fun L => ¬ inc p L)).card := by
        have h1 : t * E.card = t * (E.filter (fun L => inc p L)).card +
            t * (E.filter (fun L => ¬ inc p L)).card := by rw [← mul_add, hsplit]
        have h2 : n * V.card = n * (V.erase p).card + n := by rw [← hV1, mul_add, mul_one]
        omega
      have hE1 : (E.filter (fun L => ¬ inc p L)).Nonempty := by
        rw [← Finset.card_pos]; by_contra h0; push_neg at h0
        rw [Nat.le_zero.1 h0, mul_zero] at hle1; omega
      obtain ⟨V', hV', E', hE', hne, hcl, hdeg⟩ :=
        ih (V.erase p).card (by omega) (V.erase p) _ rfl hE1 hle1.le
      refine ⟨V', hV'.trans (Finset.erase_subset _ _), E', hE'.trans (Finset.filter_subset _ _),
        hne, ?_, hdeg⟩
      intro L hL q hq hqL
      have hLp : ¬ inc p L := (Finset.mem_filter.1 (hE' hL)).2
      have hqp : q ≠ p := by rintro rfl; exact hLp hqL
      exact hcl L hL q (Finset.mem_erase.2 ⟨hqp, hq⟩) hqL

lemma lines_mono {U V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hVU : V ⊆ U)
    (h : ∀ p ∈ U, p ∈ L → p ∈ V) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hpqL⟩, hcard⟩ := hL
  have hpL : p ∈ L := by rw [← hpqL]; exact left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := by rw [← hpqL]; exact right_mem_affineSpan_pair ℝ p q
  have heq : (L : Set ℝ²) ∩ (V : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hxV⟩; exact ⟨hx, hVU hxV⟩
    · rintro ⟨hx, hxU⟩; exact ⟨hx, h x hxU hx⟩
  refine ⟨⟨p, ?_, q, ?_, hpq, hpqL⟩, ?_⟩
  · exact Finset.mem_coe.2 (h p (Finset.mem_coe.1 hp) hpL)
  · exact Finset.mem_coe.2 (h q (Finset.mem_coe.1 hq) hqL)
  · rw [heq]; exact hcard

end OMA.E101E1P

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1.H1 := by
  intro s n U A hn hU hA hbig
  have hApos : A.Nonempty := by
    rw [← Finset.card_pos]; by_contra h0; push_neg at h0
    rw [Nat.le_zero.1 h0, mul_zero] at hbig
    have : 0 < n ^ 2 := by positivity
    omega
  have hle : n * U.card ≤ 4 * s * A.card := by
    calc n * U.card ≤ n * n := Nat.mul_le_mul_left _ hU
      _ = n ^ 2 := (sq n).symm
      _ ≤ 4 * s * A.card := hbig
  obtain ⟨V, hVU, E, hEA, hEne, hcl, hdeg⟩ :=
    OMA.E101E1P.prune (fun p L => p ∈ L) (4 * s) n U.card U A rfl hApos hle
  have hEl : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    OMA.E101E1P.lines_mono (hA L (hEA hL)) hVU (fun p hp hpL => hcl L hL p hp hpL)
  refine ⟨V, hVU, ?_, E, hEA, hEl, hdeg⟩
  obtain ⟨L, hL⟩ := hEne
  obtain ⟨⟨p, hp, q, hq, hpq, hpqL⟩, _⟩ := hEl L hL
  exact ⟨p, Finset.mem_coe.1 hp⟩
