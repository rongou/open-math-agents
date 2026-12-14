import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R3

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R3.H1

Any family `G` of four-point lines of `V` contains at most `|V| / 4` lines of slope `+1`
(`p 1 - p 0 = q 1 - q 0`) and at most `|V| / 4` lines of slope `-1` (`p 1 + p 0 = q 1 + q 0`),
since distinct parallel four-point lines have disjoint 4-element intersections with `V`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  apply le_antisymm (affineSpan_pair_le_of_mem_of_mem hp hq)
  intro r hr
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq hr ⊢
  obtain ⟨tp, htp⟩ := hp
  obtain ⟨tq, htq⟩ := hq
  obtain ⟨tr, htr⟩ := hr
  have hne : tq - tp ≠ 0 := fun h0 => hpq (by rw [← htp, ← htq, show tp = tq by linarith])
  refine ⟨(tr - tp) / (tq - tp), ?_⟩
  ext i
  have hp_i : p i = (1 - tp) * a i + tp * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htp.symm
  have hq_i : q i = (1 - tq) * a i + tq * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htq.symm
  have hr_i : r i = (1 - tr) * a i + tr * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htr.symm
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hp_i, hq_i, hr_i]
  field_simp [hne]
  ring

private lemma line_mem_iff_slope_eq (s : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (hsl : x 1 - s * x 0 = y 1 - s * y 0) :
    ∀ r : ℝ², r ∈ line[ℝ, x, y] ↔ r 1 - s * r 0 = x 1 - s * x 0 := by
  intro r
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hy1 : y 1 = x 1 - s * x 0 + s * y 0 := by linarith
    rw [hy1]
    ring
  · intro hr
    have hx0 : y 0 - x 0 ≠ 0 := by
      intro h0
      apply hxy
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · linarith
      · have : x 0 = y 0 := by linarith
        rw [this] at hsl
        linarith
    refine ⟨(r 0 - x 0) / (y 0 - x 0), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · field_simp [hx0]; ring
    · have hy1 : y 1 = x 1 - s * x 0 + s * y 0 := by linarith
      have hr1 : r 1 = x 1 - s * x 0 + s * r 0 := by linarith
      rw [hy1, hr1]
      field_simp [hx0]
      ring

private lemma slope_four_point_bound (s : ℝ) (V : Finset ℝ²)
    (G : Finset (AffineSubspace ℝ ℝ²))
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    4 * (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - s * p 0 = q 1 - s * q 0)).card ≤ V.card := by
  let Gs := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    p 1 - s * p 0 = q 1 - s * q 0)
  have hsub : Gs.biUnion (fun L => V.filter (fun r => r ∈ L)) ⊆ V :=
    Finset.biUnion_subset.2 fun L _ => Finset.filter_subset _ _
  have hdisj : (Gs : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => V.filter (fun r => r ∈ L)) := by
    refine fun L₁ hL₁ L₂ hL₂ hne => Finset.disjoint_left.2 fun r hr₁ hr₂ => hne ?_
    obtain ⟨hL₁G, p₁, _, q₁, _, hp₁, hq₁, hpq₁, hs₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂G, p₂, _, q₂, _, hp₂, hq₂, hpq₂, hs₂⟩ := Finset.mem_filter.mp hL₂
    rcases (hG L₁ hL₁G).1 with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hG L₂ hL₂G).1 with ⟨a₂, _, b₂, _, _, rfl⟩
    have h1 := line_eq_of_mem_pair hpq₁ hp₁ hq₁
    have h2 := line_eq_of_mem_pair hpq₂ hp₂ hq₂
    have hr₁' : r ∈ line[ℝ, p₁, q₁] := h1 ▸ (Finset.mem_filter.mp hr₁).2
    have hr₂' : r ∈ line[ℝ, p₂, q₂] := h2 ▸ (Finset.mem_filter.mp hr₂).2
    have hrc₁ := (line_mem_iff_slope_eq s hpq₁ hs₁ r).mp hr₁'
    have hrc₂ := (line_mem_iff_slope_eq s hpq₂ hs₂ r).mp hr₂'
    have hpp : p₁ 1 - s * p₁ 0 = p₂ 1 - s * p₂ 0 := hrc₁.symm.trans hrc₂
    rw [← h1, ← h2]
    ext z
    rw [line_mem_iff_slope_eq s hpq₁ hs₁ z, line_mem_iff_slope_eq s hpq₂ hs₂ z, hpp]
  have hcard4 : ∀ L ∈ Gs, (V.filter (fun r => r ∈ L)).card = 4 := fun L hL => by
    rw [← Set.ncard_coe_finset, show ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V by
      ext; simp [and_comm]]
    exact (hG L (Finset.mem_filter.mp hL).1).2
  have hbi : (Gs.biUnion (fun L => V.filter (fun r => r ∈ L))).card = 4 * Gs.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard4]
    simp [Nat.mul_comm]
  exact hbi ▸ Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R3.H1 := by
  intro V G hG
  constructor
  · simpa using slope_four_point_bound 1 V G hG
  · have hneg := slope_four_point_bound (-1) V G hG
    convert hneg using 2
    refine congrArg Finset.card (Finset.filter_congr fun L _ => ?_)
    constructor
    · rintro ⟨p, hp, q, hq, hpL, hqL, hpq, hsum⟩
      exact ⟨p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
    · rintro ⟨p, hp, q, hq, hpL, hqL, hpq, hsub⟩
      exact ⟨p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
