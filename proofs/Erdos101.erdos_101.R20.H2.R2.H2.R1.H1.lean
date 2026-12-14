import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
open Finset

/-!
# Two-center common-neighbor pencil extraction (`Erdos101.erdos_101.R20.H2.R2.H2.R1.H1`)

Given minimum four-point-line degree `≥ θ * |U|` at every vertex `x ∈ U`, each vertex has at least
`3 * θ * |U|` collinear neighbors `N(x)`. Counting triples `(u, v, x)` with `u, v ∈ N(x)` and
`v ∉ line[ℝ, u, x]` gives `∑_{(u, v) ∈ U.offDiag} |T(u, v)| ≥ 4 * θ^2 * |U|^3`, so some pair
`u ≠ v` has a common-neighbor set `T ⊆ U` of size `≥ 4 * θ^2 * |U|`.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H1 := by
  classical
  intro θ hθ
  refine ⟨4 * θ ^ 2, by positivity, max 2 (⌈2 / θ⌉₊ + 1), ?_⟩
  intro U hUN _ hdeg
  have hU2 : 2 ≤ U.card := (le_max_left _ _).trans hUN
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hceil_le : ⌈2 / θ⌉₊ ≤ U.card := by
    have : ⌈2 / θ⌉₊ + 1 ≤ U.card := (le_max_right _ _).trans hUN
    omega
  have h2_div : 2 / θ ≤ (U.card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have h2_le_θU : 2 ≤ θ * (U.card : ℝ) := by
    have := (div_le_iff₀ hθ).mp h2_div
    linarith
  have hfin := OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.four_lines_finite U
  let B := hfin.toFinset
  have hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L => hfin.mem_toFinset
  let Ax : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun x => B.filter (fun L => x ∈ L)
  let Nx : ℝ² → Finset ℝ² :=
    fun x => (U.erase x).filter (fun u => line[ℝ, u, x] ∈ linesWithPointsFor 4 (U : Set ℝ²))
  have hNx_lb : ∀ x ∈ U, 3 * θ * (U.card : ℝ) ≤ ((Nx x).card : ℝ) := by
    intro x hx
    have hAx_deg : θ * (U.card : ℝ) ≤ ((Ax x).card : ℝ) := by
      have heq : ((Ax x : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
          {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | x ∈ L} := by
        ext L
        simp [Ax, hBiff]
      rw [← Set.ncard_coe_finset (Ax x), heq]
      exact hdeg x hx
    let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (U.filter (fun u => u ∈ L)).erase x
    have hdisj : (Ax x : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
      intro L1 hL1 L2 hL2 hne
      refine disjoint_left.mpr fun u hu1 hu2 => ?_
      obtain ⟨hux, hu1'⟩ := mem_erase.mp hu1
      obtain ⟨_, hu2'⟩ := mem_erase.mp hu2
      have hL1_4 := (hBiff L1).mp (mem_filter.mp hL1).1
      have hL2_4 := (hBiff L2).mp (mem_filter.mp hL2).1
      have e1 := OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.line_through hL1_4
        (mem_filter.mp hL1).2 (mem_filter.mp hu1').2 hux.symm
      have e2 := OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.line_through hL2_4
        (mem_filter.mp hL2).2 (mem_filter.mp hu2').2 hux.symm
      exact hne (e1.symm.trans e2)
    have hcard3 : ∀ L ∈ Ax x, (others L).card = 3 := by
      intro L hL
      have hL4 := (hBiff L).mp (mem_filter.mp hL).1
      have hx_mem : x ∈ U.filter (fun u => u ∈ L) :=
        mem_filter.mpr ⟨hx, (mem_filter.mp hL).2⟩
      dsimp [others]
      rw [card_erase_of_mem hx_mem,
        OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.four_points hL4]
    have hsub : (Ax x).biUnion others ⊆ Nx x := by
      intro u hu
      obtain ⟨L, hLAx, huL⟩ := mem_biUnion.mp hu
      obtain ⟨hux, huf⟩ := mem_erase.mp huL
      obtain ⟨huU, huL'⟩ := mem_filter.mp huf
      have hL4 := (hBiff L).mp (mem_filter.mp hLAx).1
      have hxL := (mem_filter.mp hLAx).2
      have hline : line[ℝ, u, x] = L :=
        OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.line_through hL4 huL' hxL hux
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hux, huU⟩, hline ▸ hL4⟩
    have hpack : 3 * (Ax x).card ≤ (Nx x).card := by
      calc
        3 * (Ax x).card = ∑ L ∈ Ax x, (others L).card := by
          rw [sum_congr rfl hcard3, sum_const, smul_eq_mul, mul_comm]
        _ = ((Ax x).biUnion others).card := (card_biUnion hdisj).symm
        _ ≤ (Nx x).card := card_le_card hsub
    have hpack_r : 3 * ((Ax x).card : ℝ) ≤ ((Nx x).card : ℝ) := by exact_mod_cast hpack
    linarith
  let good : ℝ² × ℝ² → ℝ² → Prop := fun uv x =>
    x ≠ uv.1 ∧ x ≠ uv.2 ∧
      line[ℝ, uv.1, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      line[ℝ, uv.2, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x]
  let Tof : ℝ² × ℝ² → Finset ℝ² := fun uv => U.filter (good uv)
  have hsum_dc : ∑ uv ∈ U.offDiag, (Tof uv).card =
      ∑ x ∈ U, (U.offDiag.filter (fun uv => good uv x)).card := by
    calc
      ∑ uv ∈ U.offDiag, (Tof uv).card
          = ∑ uv ∈ U.offDiag, ∑ x ∈ U, if good uv x then 1 else 0 :=
            sum_congr rfl fun uv _ => card_filter _ _
      _ = ∑ x ∈ U, ∑ uv ∈ U.offDiag, if good uv x then 1 else 0 := sum_comm
      _ = ∑ x ∈ U, (U.offDiag.filter (fun uv => good uv x)).card :=
            sum_congr rfl fun x _ => (card_filter _ _).symm
  have hfiber_lb : ∀ x ∈ U,
      4 * θ ^ 2 * (U.card : ℝ) ^ 2 ≤ ((U.offDiag.filter (fun uv => good uv x)).card : ℝ) := by
    intro x hx
    let bad : ℝ² → Finset ℝ² := fun u => (U.filter (fun v => v ∈ line[ℝ, u, x])).erase x
    have hbad3 : ∀ u ∈ Nx x, (bad u).card = 3 := by
      intro u hu
      have hu4 : line[ℝ, u, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) := (mem_filter.mp hu).2
      have hx_mem : x ∈ U.filter (fun v => v ∈ line[ℝ, u, x]) :=
        mem_filter.mpr ⟨hx, right_mem_affineSpan_pair ℝ u x⟩
      dsimp [bad]
      rw [card_erase_of_mem hx_mem,
        OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.four_points hu4]
    have hsub : ((Nx x) ×ˢ (Nx x)).filter (fun uv => uv.2 ∉ bad uv.1) ⊆
        U.offDiag.filter (fun uv => good uv x) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨huv_prod, hv_not⟩ := mem_filter.mp huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv_prod
      obtain ⟨hu_er, hu4⟩ := mem_filter.mp hu
      obtain ⟨hv_er, hv4⟩ := mem_filter.mp hv
      obtain ⟨hux, huU⟩ := mem_erase.mp hu_er
      obtain ⟨hvx, hvU⟩ := mem_erase.mp hv_er
      have hv_not_line : v ∉ line[ℝ, u, x] := by
        intro hvL
        exact hv_not (mem_erase.mpr ⟨hvx, mem_filter.mpr ⟨hvU, hvL⟩⟩)
      have huv_ne : u ≠ v := by
        rintro rfl
        exact hv_not_line (left_mem_affineSpan_pair ℝ u x)
      have hline_ne : line[ℝ, u, x] ≠ line[ℝ, v, x] := by
        intro heq
        apply hv_not_line
        rw [heq]
        exact left_mem_affineSpan_pair ℝ v x
      exact mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨huU, hvU, huv_ne⟩, hux.symm, hvx.symm, hu4, hv4, hline_ne⟩
    have hcount : ((Nx x).card : ℝ) * (((Nx x).card : ℝ) - 3) ≤
        ((U.offDiag.filter (fun uv => good uv x)).card : ℝ) := by
      have hprod_eq : (((Nx x) ×ˢ (Nx x)).filter (fun uv => uv.2 ∉ bad uv.1)).card =
          ∑ u ∈ Nx x, ((Nx x).filter (fun v => v ∉ bad u)).card := by
        rw [card_filter, sum_product]
        refine sum_congr rfl fun u _ => ?_
        rw [← card_filter]
      have hle_sum : ∑ u ∈ Nx x, (((Nx x).card : ℝ) - 3) ≤
          ∑ u ∈ Nx x, (((Nx x).filter (fun v => v ∉ bad u)).card : ℝ) := by
        apply sum_le_sum
        intro u hu
        have hcov : Nx x ⊆ (Nx x).filter (fun v => v ∉ bad u) ∪ bad u := by
          intro v hv
          by_cases hvb : v ∈ bad u
          · exact mem_union_right _ hvb
          · exact mem_union_left _ (mem_filter.mpr ⟨hv, hvb⟩)
        have hc1 := (card_le_card hcov).trans (card_union_le _ _)
        have hc3 := hbad3 u hu
        have hc_r : ((Nx x).card : ℝ) ≤
            (((Nx x).filter (fun v => v ∉ bad u)).card : ℝ) + 3 := by
          have : (Nx x).card ≤ ((Nx x).filter (fun v => v ∉ bad u)).card + 3 := by omega
          exact_mod_cast this
        linarith
      have hle_card : (((Nx x) ×ˢ (Nx x)).filter (fun uv => uv.2 ∉ bad uv.1)).card ≤
          (U.offDiag.filter (fun uv => good uv x)).card := card_le_card hsub
      have hle_card_r : (∑ u ∈ Nx x, (((Nx x).filter (fun v => v ∉ bad u)).card : ℝ)) ≤
          ((U.offDiag.filter (fun uv => good uv x)).card : ℝ) := by
        rw [← Nat.cast_sum, ← hprod_eq]
        exact_mod_cast hle_card
      rw [sum_const, nsmul_eq_mul] at hle_sum
      exact hle_sum.trans hle_card_r
    have hNx := hNx_lb x hx
    nlinarith
  have htotal_lb : 4 * θ ^ 2 * (U.card : ℝ) ^ 3 ≤
      ∑ uv ∈ U.offDiag, ((Tof uv).card : ℝ) := by
    have hsum_ge : ∑ _x ∈ U, (4 * θ ^ 2 * (U.card : ℝ) ^ 2) ≤
        ∑ x ∈ U, ((U.offDiag.filter (fun uv => good uv x)).card : ℝ) :=
      sum_le_sum hfiber_lb
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← hsum_dc, Nat.cast_sum] at hsum_ge
    nlinarith
  have hoff_ne : U.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < U.card)
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  have hex_uv : ∃ uv ∈ U.offDiag, 4 * θ ^ 2 * (U.card : ℝ) ≤ ((Tof uv).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt := sum_lt_sum_of_nonempty hoff_ne hlt
    rw [sum_const, nsmul_eq_mul] at hsum_lt
    have hoff_le : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      have hnat : U.offDiag.card ≤ U.card * U.card := by
        rw [offDiag_card]
        exact Nat.sub_le _ _
      have hcast : (U.offDiag.card : ℝ) ≤ ((U.card * U.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      nlinarith
    have hmul_le : (U.offDiag.card : ℝ) * (4 * θ ^ 2 * (U.card : ℝ)) ≤
        4 * θ ^ 2 * (U.card : ℝ) ^ 3 := by
      have hnonneg : 0 ≤ 4 * θ ^ 2 * (U.card : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hoff_le hnonneg
      linarith
    linarith
  obtain ⟨⟨u, v⟩, huv, hTcard⟩ := hex_uv
  obtain ⟨huU, hvU, huv_ne⟩ := mem_offDiag.mp huv
  refine ⟨u, huU, v, hvU, huv_ne, Tof (u, v), filter_subset _ _, hTcard, ?_⟩
  intro x hx
  exact (mem_filter.mp hx).2
