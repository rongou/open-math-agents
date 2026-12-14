import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2.H1.lean

-- Step Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2.H1
-- Proof: a counted line contains two points p, q of W whose anchor pairs share an anchor c. Each point of W is the
-- only point of W on the line through its two anchors, so p and q are recovered from (c, x, y), where x and y are
-- the other anchors of p and q, and the line is the line through p and q. This injects into B x B x B.

namespace OMA.Step_Erdos101_R3_R7_R2_R2_H1

open EuclideanGeometry
open scoped Classical

theorem lineThrough' {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem anchorBound (B W : Finset ℝ²) (a b : ℝ² → ℝ²)
    (hW : ∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧ W.filter (fun x => x ∈ line[ℝ,a p,b p]) = {p})
    (Ls : Finset (AffineSubspace ℝ ℝ²)) (hLs : ∀ l ∈ Ls, l ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (Ls.filter fun l => ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
      ¬ Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}).card ≤ B.card ^ 3 := by
  -- the private point of a pair of anchors
  let P : ℝ² → ℝ² → ℝ² := fun u v =>
    if h : ∃ p ∈ W, W.filter (fun x => x ∈ line[ℝ, u, v]) = {p} then h.choose else 0
  have hP : ∀ p ∈ W, ∀ u v : ℝ², ({u, v} : Set ℝ²) = {a p, b p} → P u v = p := by
    intro p hp u v huv
    have hf : W.filter (fun x => x ∈ line[ℝ, u, v]) = {p} := by
      rw [show line[ℝ, u, v] = line[ℝ, a p, b p] by rw [huv]]
      exact (hW p hp).2.2.2
    have hex : ∃ p ∈ W, W.filter (fun x => x ∈ line[ℝ, u, v]) = {p} := ⟨p, hp, hf⟩
    simp only [P, dif_pos hex]
    have h2 : W.filter (fun x => x ∈ line[ℝ, u, v]) = {hex.choose} := hex.choose_spec.2
    have h3 : ({p} : Finset ℝ²) = {hex.choose} := hf.symm.trans h2
    exact (Finset.singleton_inj.1 h3).symm
  let g : ℝ² × ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun t => line[ℝ, P t.1 t.2.1, P t.1 t.2.2]
  -- every pair through a shared anchor c: the other anchor
  have hother : ∀ p ∈ W, ∀ c, c ∈ ({a p, b p} : Finset ℝ²) →
      ∃ x ∈ B, ({c, x} : Set ℝ²) = {a p, b p} := by
    intro p hp c hc
    obtain ⟨ha, hb, -, -⟩ := hW p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨b p, hb, rfl⟩
    · exact ⟨a p, ha, Set.pair_comm _ _⟩
  have hsub : (Ls.filter fun l => ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
      ¬ Disjoint ({a p,b p} : Finset ℝ²) {a q,b q}) ⊆ (B ×ˢ B ×ˢ B).image g := by
    intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨hlL, p, hp, q, hq, hpq, hpl, hql, hnd⟩ := hl
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨c, hcp, hcq⟩ := hnd
    obtain ⟨x, hx, hcx⟩ := hother p hp c hcp
    obtain ⟨y, hy, hcy⟩ := hother q hq c hcq
    have hcB : c ∈ B := by
      have := (hW p hp)
      rw [Finset.mem_insert, Finset.mem_singleton] at hcp
      rcases hcp with rfl | rfl
      · exact this.1
      · exact this.2.1
    rw [Finset.mem_image]
    refine ⟨(c, x, y), by simp [hcB, hx, hy], ?_⟩
    simp only [g]
    rw [hP p hp c x hcx, hP q hq c y hcy]
    exact lineThrough' (hLs l hlL) hpl hql hpq
  calc _ ≤ ((B ×ˢ B ×ˢ B).image g).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ B ×ˢ B).card := Finset.card_image_le
    _ = B.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

end OMA.Step_Erdos101_R3_R7_R2_R2_H1

open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite) in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1.H1 := by
  intro B W a b hW
  exact OMA.Step_Erdos101_R3_R7_R2_R2_H1.anchorBound B W a b hW _
    (fun l hl => (Set.Finite.mem_toFinset _).1 hl)
