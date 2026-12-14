import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H1

Any family `G` of four-point lines of `V` contains at most `|V| / 4` vertical lines and at most
`|V| / 4` horizontal lines, because distinct lines sharing a fixed coordinate level are disjoint
affine subspaces and each carries four points of `V`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  apply le_antisymm hle
  intro r hr
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq hr ⊢
  obtain ⟨tp, htp⟩ := hp
  obtain ⟨tq, htq⟩ := hq
  obtain ⟨tr, htr⟩ := hr
  have hne : tq - tp ≠ 0 := by
    intro h0
    have hteq : tp = tq := by linarith
    apply hpq
    rw [← htp, ← htq, hteq]
  refine ⟨(tr - tp) / (tq - tp), ?_⟩
  ext i
  have hp_i : p i = (1 - tp) * a i + tp * b i := by
    have := congrArg (fun v : ℝ² => v i) htp.symm
    simpa [AffineMap.lineMap_apply_module] using this
  have hq_i : q i = (1 - tq) * a i + tq * b i := by
    have := congrArg (fun v : ℝ² => v i) htq.symm
    simpa [AffineMap.lineMap_apply_module] using this
  have hr_i : r i = (1 - tr) * a i + tr * b i := by
    have := congrArg (fun v : ℝ² => v i) htr.symm
    simpa [AffineMap.lineMap_apply_module] using this
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hp_i, hq_i, hr_i]
  field_simp [hne]
  ring

private lemma line_mem_iff_coord_eq {x y : ℝ²} (k : Fin 2) (hxy : x ≠ y) (hcoord : x k = y k) :
    ∀ r : ℝ², r ∈ line[ℝ, x, y] ↔ r k = x k := by
  intro r
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hcoord]
    ring
  · intro hr
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · have hy1 : y 1 - x 1 ≠ 0 := by
        intro h0
        apply hxy
        ext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact hcoord
        · linarith
      refine ⟨(r 1 - x 1) / (y 1 - x 1), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · rw [hr, ← hcoord]; ring
      · field_simp [hy1]; ring
    · have hy0 : y 0 - x 0 ≠ 0 := by
        intro h0
        apply hxy
        ext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · linarith
        · exact hcoord
      refine ⟨(r 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · field_simp [hy0]; ring
      · rw [hr, ← hcoord]; ring

private lemma coord_parallel_four_point_bound (k : Fin 2) (V : Finset ℝ²)
    (G : Finset (AffineSubspace ℝ ℝ²))
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    4 * (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)).card ≤
      V.card := by
  let Gp := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)
  have hsub : Gp.biUnion (fun L => V.filter (fun r => r ∈ L)) ⊆ V := by
    intro r hr
    obtain ⟨_, _, hrV⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrV).1
  have hdisj : (Gp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => V.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    apply hne
    obtain ⟨hL₁G, p₁, _, q₁, _, hp₁, hq₁, hpq₁, hc₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂G, p₂, _, q₂, _, hp₂, hq₂, hpq₂, hc₂⟩ := Finset.mem_filter.mp hL₂
    rcases (hG L₁ hL₁G).1 with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hG L₂ hL₂G).1 with ⟨a₂, _, b₂, _, _, rfl⟩
    have h1 : line[ℝ, p₁, q₁] = line[ℝ, a₁, b₁] := line_eq_of_mem_pair hpq₁ hp₁ hq₁
    have h2 : line[ℝ, p₂, q₂] = line[ℝ, a₂, b₂] := line_eq_of_mem_pair hpq₂ hp₂ hq₂
    have hr₁' : r ∈ line[ℝ, p₁, q₁] := by rw [h1]; exact (Finset.mem_filter.mp hr₁).2
    have hr₂' : r ∈ line[ℝ, p₂, q₂] := by rw [h2]; exact (Finset.mem_filter.mp hr₂).2
    have hrc₁ : r k = p₁ k := (line_mem_iff_coord_eq k hpq₁ hc₁ r).mp hr₁'
    have hrc₂ : r k = p₂ k := (line_mem_iff_coord_eq k hpq₂ hc₂ r).mp hr₂'
    have hpp : p₁ k = p₂ k := hrc₁.symm.trans hrc₂
    rw [← h1, ← h2]
    ext z
    rw [line_mem_iff_coord_eq k hpq₁ hc₁ z, line_mem_iff_coord_eq k hpq₂ hc₂ z, hpp]
  have hcard4 : ∀ L ∈ Gp, (V.filter (fun r => r ∈ L)).card = 4 := by
    intro L hL
    have hLG : L ∈ G := (Finset.mem_filter.mp hL).1
    have hcoe : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) =
        (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext x
      simp [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, and_comm]
    have hnc := (hG L hLG).2
    rw [← hcoe, Set.ncard_coe_finset] at hnc
    exact hnc
  have hbi : (Gp.biUnion (fun L => V.filter (fun r => r ∈ L))).card = 4 * Gp.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ L ∈ Gp, (V.filter (fun r => r ∈ L)).card
        = ∑ _L ∈ Gp, 4 := Finset.sum_congr rfl hcard4
      _ = 4 * Gp.card := by simp [Nat.mul_comm]
  rw [← hbi]
  exact Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  intro V G hG
  exact ⟨coord_parallel_four_point_bound 0 V G hG, coord_parallel_four_point_bound 1 V G hG⟩
