import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
# Purely Analytic Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1`

Reduces the `n = 12` high-block-count full-support `b_max ∈ {4, 5}` core
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3` (`36 ≤ |L|`, `4 ≤ |L_{≥3}| ≤ 13`,
`∃ b ∈ L, 4 ≤ |b|`, `∀ b ∈ L, |b| ≤ 5`, `|⋃ L_{≥3}| = 12`, peeled 12-core `M` outside
`|M| ≤ 18`, `E_2(M) = ∅`, `Δ(G_2(M)) ≤ 3`, and Peeled-Core Fournier) by proving unconditionally
inside `main`:

1. **All `3`-colorable `L_{≥3}` (`E19H3R1Analytic.close_chi_le_3_full_support_12`)**:
   - Under full support (`|⋃ L_{≥3}| = 12`), every vertex has `deg_{L_2}(v) ≤ 9` and every
     tight vertex (`deg_{L_2}(v) = 9`) lies in a unique `3`-block.
   - Two inclusion-maximal matchings absorbed into two of the `3` color classes leave an
     independent tight set in `L_2`, closed directly by `E19Fournier.fournier_edge_coloring`.
2. **All `4`-colorable `L_{≥3}` with `∀ v, deg_{L_2}(v) ≤ 8`
   (`E19H3R1Analytic.close_chi4_no_deg9_full_support_12`)**:
   - Every tight vertex (`deg_{L_2}(v) = 8`) lies in a unique `4`-block; the same two-matching
     theorem (`close_of_col_and_unique_tight_12`) closes all such configurations unconditionally.
3. **All `n_5 ≥ 3` (`E19H3R1Analytic.close_n5_ge_3_12`)**:
   - Three `5`-blocks on `Fin 12` must pairwise intersect with empty triple intersection,
     covering all `12` vertices (`deg_{L_2}(v) ≤ 7`) and leaving excess `≤ 3` (`|L_{≥3}| ≤ 4`),
     directly contradicting Peeled-Core Fournier (`4 + 7 = 11 < 12`).
4. **All `|L_{≥3}| = 4` (`E19H3R1Analytic.close_m4_12`)**:
   - If `b_max = 5`, closed by `color_of_large_block_m4_b5_12` via `color_of_hit_schedule_12`.
   - If `b_max = 4` and two blocks are disjoint, `L_{≥3}` is `3`-colorable (closed by 1).
   - If `b_max = 4` and all `4` blocks pairwise intersect, double-counting `∑ C(d(v), 2) = 6`
     with `C(d, 2) ≤ 2(d - 1)` forces `∑ |b| ≥ 15`, hence at most one `3`-block (`|V_9| ≤ 2`),
     and a cyclic-shift hit schedule `T_i = B_priv((i + 1) mod 4)` closes via
     `color_of_hit_schedule_12`.

Splits the surviving core (`5 ≤ |L_{≥3}| ≤ 13`, `4 ≤ χ(L_{≥3})`, `n_5 ≤ 2`) into four disjoint,
true sub-leaves:
- `H1`: `χ(L_{≥3}) = 4` (`∃ c3 : L_{≥3} → Fin 4`, `¬ 3-colorable`, `∃ v, deg_{L_2}(v) = 9`,
  `5 ≤ |L_{≥3}| ≤ 13`, `n_5 ≤ 2`);
- `H2`: `χ(L_{≥3}) = 5`, `b_max = 5` (`∃ c3 : L_{≥3} → Fin 5`, `¬ 4-colorable`,
  `∃ b, b.card = 5`, `n_5 ≤ 2`, `5 ≤ |L_{≥3}| ≤ 11`);
- `H3`: `χ(L_{≥3}) = 5`, `b_max = 4` (`∃ c3 : L_{≥3} → Fin 5`, `¬ 4-colorable`,
  `∀ b, b.card ≤ 4`, `∃ b, b.card = 4`, `5 ≤ |L_{≥3}| ≤ 13`);
- `H4`: `6 ≤ χ(L_{≥3})` (`¬ 5-colorable`, `6 ≤ |L_{≥3}| ≤ 13`, `n_5 ≤ 2`, `∃ b, 4 ≤ b.card`).
-/

section

namespace E19H3R1Analytic

open Finset
open scoped Classical

private lemma filter_L2_eq (L : Finset (Finset (Fin 12))) (v : Fin 12) :
    ((L.filter fun e => e.card = 2).filter fun e => v ∈ e) =
    L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
  ext e; simp only [Finset.mem_filter]; tauto

private lemma forest_of_card_le_two {n : ℕ} (E : Finset (Finset (Fin n)))
    (h2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin n)) (hT : T.card ≤ 2) :
    ∀ B : Finset (Fin n), B ⊆ T → B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hB2 : B.card ≤ 2 := (Finset.card_le_card hBT).trans hT
  have hsub : E.filter (fun e => x ∈ e ∧ e ⊆ B) ⊆
      (B.erase x).image (fun y => ({x, y} : Finset (Fin n))) := by
    intro e he
    obtain ⟨heE, hxe, heB⟩ := Finset.mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2 e heE)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, heB (by simp)⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, heB (by simp)⟩, Finset.pair_comm x u⟩
  calc (E.filter fun e => x ∈ e ∧ e ⊆ B).card
      ≤ ((B.erase x).image fun y => ({x, y} : Finset (Fin n))).card := Finset.card_le_card hsub
    _ ≤ (B.erase x).card := Finset.card_image_le
    _ ≤ 1 := by have := Finset.card_erase_add_one hxB; omega

private lemma forest_of_no_edge {n : ℕ} (E : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) (hno : ∀ e ∈ E, ¬ (e ⊆ T)) :
    ∀ B : Finset (Fin n), B ⊆ T → B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hemp : E.filter (fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨heE, _, heB⟩
    exact hno e heE (heB.trans hBT)
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le 1

/-- **Match-Absorb-Fournier on `Fin 12`**:
Given a proper `k`-coloring `c3` of `L_{≥3}` (`k ≤ 12`) and `k` matchings `N c` of `2`-edges
(each disjoint from color class `c`) such that `G_rem = L_2 \ ⋃ N` has `Δ(G_rem) ≤ 12 - k`
and `{v : deg_{G_rem}(v) = 12 - k}` acyclic, `L` admits a proper `12`-coloring. -/
theorem color_of_match_absorb_fournier_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 12)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v : Fin 12,
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12)
    (hforest : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let U := Finset.univ.biUnion N
  let E := L2 \ U
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hfilt_eq : ∀ v : Fin 12,
      E.filter (fun e => v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by
    intro v; ext e; simp only [E, L2, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hdegE : ∀ v : Fin 12, (E.filter fun e => v ∈ e).card ≤ 12 - k := by
    intro v; rw [hfilt_eq v]; dsimp only [U]; have := hdeg v; omega
  have hforE : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v => (E.filter fun e => v ∈ e).card = 12 - k) →
      B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hvE := (Finset.mem_filter.mp (hB hv)).2
    rw [hfilt_eq v] at hvE; dsimp only [U] at hvE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨c2, hc2⟩ := E19Fournier.fournier_edge_coloring E (12 - k) h2E hdegE hforE
  have hpick : ∀ e : Finset (Fin 12), e ∈ U → ∃ c : Fin k, e ∈ N c := fun e he => by
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he; exact ⟨c, hec⟩
  let col : L → Fin 12 := fun a =>
    if h3 : 3 ≤ a.1.card then
      ⟨(c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).1,
        by have := (c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).2; omega⟩
    else if hU : a.1 ∈ U then
      let c := (hpick a.1 hU).choose
      ⟨c.1, by have := c.2; omega⟩
    else
      have haE : a.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨a.2, by have := hsize a.1 a.2; omega⟩, hU⟩
      ⟨k + (c2 ⟨a.1, haE⟩).1, by have := (c2 ⟨a.1, haE⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  obtain ⟨z, hz⟩ := hmeet
  have hzA : z ∈ A.1 := (Finset.mem_inter.mp hz).1
  have hzB : z ∈ B.1 := (Finset.mem_inter.mp hz).2
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · simp only [dif_pos hA3, dif_pos hB3] at hval
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨z, hz⟩ (Fin.ext hval)
  · by_cases hBU : B.1 ∈ U
    · simp only [dif_pos hA3, dif_neg hB3, dif_pos hBU] at hval
      have hce : c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ B.1
        (hce ▸ (hpick B.1 hBU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_pos hA3, dif_neg hB3, dif_neg hBU] at hval
      have := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_pos hB3] at hval
      have hce : c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ = (hpick A.1 hAU).choose := Fin.ext hval.symm
      have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ A.1
        (hce ▸ (hpick A.1 hAU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzB hzA
    · simp only [dif_neg hA3, dif_neg hAU, dif_pos hB3] at hval
      have := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U <;> by_cases hBU : B.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_pos hBU] at hval
      have hce : (hpick A.1 hAU).choose = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNmatch (hpick A.1 hAU).choose A.1 (hpick A.1 hAU).choose_spec B.1
        (hce ▸ (hpick B.1 hBU).choose_spec) (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_neg hBU] at hval
      have := (hpick A.1 hAU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hAU, dif_neg hB3, dif_pos hBU] at hval
      have := (hpick B.1 hBU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hAU, dif_neg hB3, dif_neg hBU] at hval
      have hAE : A.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩, hAU⟩
      have hBE : B.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩, hBU⟩
      exact hc2 ⟨A.1, hAE⟩ ⟨B.1, hBE⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨z, hz⟩ (Fin.ext (by omega))

private lemma deg_sdiff_matching {n : ℕ} (E M : Finset (Finset (Fin n)))
    (hML : M ⊆ E) (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin n) :
    ((E \ M).filter fun e => v ∈ e).card =
      (E.filter fun e => v ∈ e).card - if ∃ e ∈ M, v ∈ e then 1 else 0 := by
  have hsub : M.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
    Finset.filter_subset_filter _ hML
  have heq : (E \ M).filter (fun e => v ∈ e) =
      (E.filter fun e => v ∈ e) \ (M.filter fun e => v ∈ e) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff_of_subset hsub]
  congr 1
  split_ifs with h
  · obtain ⟨e₀, he₀M, hv0⟩ := h
    have hsing : M.filter (fun e => v ∈ e) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heM, hve⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hMdisj e heM e₀ he₀M hne) hve hv0
      · rintro rfl; exact ⟨he₀M, hv0⟩
    rw [hsing, Finset.card_singleton]
  · push Not at h
    have hemp : M.filter (fun e => v ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨heM, hve⟩; exact h e heM hve
    rw [hemp, Finset.card_empty]

private lemma deg_induced_add_s_ge {n : ℕ} (E : Finset (Finset (Fin n)))
    (h2 : ∀ e ∈ E, e.card = 2) (S : Finset (Fin n)) (v : Fin n) (hvS : v ∉ S) :
    (E.filter fun e => v ∈ e).card ≤
      (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S).card + S.card := by
  have hsub : E.filter (fun e => v ∈ e) ⊆
      (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪
      S.image (fun w => ({v, w} : Finset (Fin n))) := by
    intro e he
    obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
    by_cases hsubS : e ⊆ Finset.univ \ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, hsubS⟩)
    · rw [Finset.subset_sdiff] at hsubS
      have hnd : ¬ Disjoint e S := fun hd => hsubS ⟨Finset.subset_univ _, hd⟩
      obtain ⟨w, hwe, hwS⟩ := Finset.not_disjoint_iff.mp hnd
      have hvw : v ≠ w := fun h => hvS (h ▸ hwS)
      have heeq : e = {v, w} := by
        have hp : ({v, w} : Finset (Fin n)) ⊆ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hp (by rw [Finset.card_pair hvw, h2 e heE])).symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwS, heeq.symm⟩)
  calc (E.filter fun e => v ∈ e).card
      ≤ ((E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪
          S.image (fun w => ({v, w} : Finset (Fin n)))).card := Finset.card_le_card hsub
    _ ≤ (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S).card +
          (S.image (fun w => ({v, w} : Finset (Fin n)))).card := Finset.card_union_le _ _
    _ ≤ (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S).card + S.card :=
        Nat.add_le_add_left Finset.card_image_le _

/-- **Hit-Schedule Theorem on `Fin 12`** (powered by `E19Fournier.exists_matching_covering_of_deg_ge_card`
and `E19Fournier.fournier_edge_coloring`): given a proper `k`-coloring of `L_{≥3}` (`k ≤ 11`),
supports `S i`, and target sets `T i ⊆ univ \ S i` with `|T i| + |S i| ≤ 12 - k`, if removing
`1` edge per hit drops every vertex to `≤ 12 - k` with at most `2` tight vertices, then `L` is
`12`-colorable. -/
theorem color_of_hit_schedule_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 11)
    (colL : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hcolL : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → colL A ≠ colL B)
    (S : Fin k → Finset (Fin 12))
    (hS_cov : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)), A.1 ⊆ S (colL A))
    (T : Fin k → Finset (Fin 12))
    (hT_disj : ∀ i, Disjoint (T i) (S i))
    (hT_cap : ∀ i, (T i).Nonempty → (T i).card + (S i).card ≤ 12 - k)
    (hdeg_ub : ∀ v : Fin 12,
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
        (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ 12 - k)
    (htop_le2 : (Finset.univ.filter fun v : Fin 12 =>
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
        (Finset.univ.filter fun i : Fin k => v ∈ T i).card = 12 - k).card ≤ 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L2 := L.filter fun e => e.card = 2
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  set C := 12 - k
  have hstep : ∀ t ≤ k, ∃ (M : Fin k → Finset (Finset (Fin 12))),
      (∀ i, M i ⊆ L2) ∧
      (∀ i, t ≤ i.1 → M i = ∅) ∧
      (∀ i, ∀ e ∈ M i, e ⊆ Finset.univ \ S i) ∧
      (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ v : Fin 12,
        ((L2 \ Finset.univ.biUnion M).filter fun e => v ∈ e).card ≤
          max (C - 1) ((L2.filter fun e => v ∈ e).card -
            (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i).card)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun v => ?_⟩
      have hbi : (Finset.univ : Finset (Fin k)).biUnion
          (fun _ => (∅ : Finset (Finset (Fin 12)))) = ∅ := by ext e; simp
      have hfilt : (Finset.univ.filter fun i : Fin k => i.1 < 0 ∧ v ∈ T i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h, _⟩; omega
      rw [hbi, Finset.sdiff_empty, hfilt, Finset.card_empty, Nat.sub_zero]
      exact le_max_right _ _
    | succ t ih =>
      intro ht
      obtain ⟨M, hML2, hMzero, hMsub, hMdisj, hMpair, hdeg_prev⟩ := ih (by omega)
      let i0 : Fin k := ⟨t, by omega⟩
      set Ecur := L2 \ Finset.univ.biUnion M
      have hEcur_sub : Ecur ⊆ L2 := Finset.sdiff_subset
      have h2cur : ∀ e ∈ Ecur, e.card = 2 := fun e he => h2L2 e (hEcur_sub he)
      let U0 := (Finset.univ : Finset (Fin 12)) \ S i0
      let T0 := (T i0).filter (fun v => C ≤ (Ecur.filter fun e => v ∈ e).card)
      have hT0_sub : T0 ⊆ U0 := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mp (hT_disj i0) (Finset.mem_filter.mp hv).1⟩
      have hT0_deg : ∀ v ∈ T0, T0.card ≤ (Ecur.filter fun e => v ∈ e ∧ e ⊆ U0).card := by
        intro v hv
        have hvC : C ≤ (Ecur.filter fun e => v ∈ e).card := (Finset.mem_filter.mp hv).2
        have hvNotS : v ∉ S i0 := (Finset.mem_sdiff.mp (hT0_sub hv)).2
        have hind := deg_induced_add_s_ge Ecur h2cur (S i0) v hvNotS
        have hT0le : T0.card ≤ (T i0).card := Finset.card_filter_le _ _
        have hTne : (T i0).Nonempty := ⟨v, (Finset.mem_filter.mp hv).1⟩
        have hcap := hT_cap i0 hTne
        dsimp only [U0]; omega
      obtain ⟨Mi0, hMi0_E, hMi0_U, hMi0_disj, hMi0_cov⟩ :=
        E19Fournier.exists_matching_covering_of_deg_ge_card Ecur h2cur T0.card U0 T0 rfl hT0_sub hT0_deg
      have hMi0_disj_prev : ∀ j : Fin k, j ≠ i0 → Disjoint Mi0 (M j) := by
        intro j _
        rw [Finset.disjoint_left]; intro e heM hej
        have heE := hMi0_E heM
        exact (Finset.mem_sdiff.mp heE).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hej⟩)
      let M' : Fin k → Finset (Finset (Fin 12)) := fun i => if i = i0 then Mi0 else M i
      have hbi_eq : Finset.univ.biUnion M' = Finset.univ.biUnion M ∪ Mi0 := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, M']
        constructor
        · rintro ⟨i, hi⟩; by_cases h : i = i0
          · subst h; rw [if_pos rfl] at hi; exact Or.inr hi
          · rw [if_neg h] at hi; exact Or.inl ⟨i, hi⟩
        · rintro (⟨i, hi⟩ | hi)
          · by_cases h : i = i0
            · subst h; rw [hMzero i0 (le_refl t)] at hi; exact (Finset.notMem_empty _ hi).elim
            · exact ⟨i, by rw [if_neg h]; exact hi⟩
          · exact ⟨i0, by rw [if_pos rfl]; exact hi⟩
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [M']
        split_ifs
        · exact hMi0_E.trans hEcur_sub
        · exact hML2 i
      · intro i hi; dsimp only [M']
        have hne : i ≠ i0 := fun h => by subst h; dsimp [i0] at hi; omega
        rw [if_neg hne]; exact hMzero i (by omega)
      · intro i; dsimp only [M']
        split_ifs with h
        · subst h; exact hMi0_U
        · exact hMsub i
      · intro i; dsimp only [M']
        split_ifs
        · exact hMi0_disj
        · exact hMdisj i
      · intro i j hij; dsimp only [M']
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl, if_neg hij.symm]; exact hMi0_disj_prev j hij.symm
        · by_cases hj : j = i0
          · subst hj; rw [if_neg hi, if_pos rfl]; exact (hMi0_disj_prev i hi).symm
          · rw [if_neg hi, if_neg hj]; exact hMpair i j hij
      · intro v
        have hsd : L2 \ Finset.univ.biUnion M' = Ecur \ Mi0 := by
          rw [hbi_eq]; ext e; simp only [Ecur, Finset.mem_sdiff, Finset.mem_union]; tauto
        rw [hsd, deg_sdiff_matching Ecur Mi0 hMi0_E hMi0_disj v]
        have hprev := hdeg_prev v
        by_cases hvT : v ∈ T i0
        · have hcnt : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i).card =
              (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i).card + 1 := by
            have heq : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i) =
                insert i0 (Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hvi⟩
                by_cases h : i.1 = t
                · exact Or.inl (Fin.ext h)
                · exact Or.inr ⟨by omega, hvi⟩
              · rintro (rfl | ⟨hlt, hvi⟩)
                · exact ⟨by dsimp [i0]; omega, hvT⟩
                · exact ⟨by omega, hvi⟩
            rw [heq, Finset.card_insert_of_notMem]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro h; dsimp [i0] at h; omega
          rw [hcnt]
          by_cases hvC : C ≤ (Ecur.filter fun e => v ∈ e).card
          · have hcov_v := hMi0_cov v (Finset.mem_filter.mpr ⟨hvT, hvC⟩)
            rw [if_pos hcov_v]; omega
          · omega
        · have hcnt : (Finset.univ.filter fun i : Fin k => i.1 < t + 1 ∧ v ∈ T i) =
              Finset.univ.filter fun i : Fin k => i.1 < t ∧ v ∈ T i := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hvi⟩
              refine ⟨?_, hvi⟩
              by_contra hge
              have : i = i0 := Fin.ext (by dsimp [i0]; omega)
              exact hvT (this ▸ hvi)
            · rintro ⟨hlt, hvi⟩; exact ⟨by omega, hvi⟩
          rw [hcnt]; omega
  obtain ⟨M, hML2, _, hMsub, hMdisj, _, hdeg_fin⟩ := hstep k (le_refl k)
  refine color_of_match_absorb_fournier_12 L hsize k (by omega) colL M hcolL hMdisj ?_ ?_ ?_
  · intro A e he
    have heU := hMsub (colL A) e he
    have hAS := hS_cov A
    rw [Finset.disjoint_left]; intro z hzA hze
    exact (Finset.mem_sdiff.mp (heU hze)).2 (hAS hzA)
  · intro v
    have hfilt : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion M) =
        (L2 \ Finset.univ.biUnion M).filter fun e => v ∈ e := by
      ext e; simp only [L2, Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hfilt]
    have h1 := hdeg_fin v
    have h2 : (Finset.univ.filter fun i : Fin k => i.1 < k ∧ v ∈ T i) =
        Finset.univ.filter fun i : Fin k => v ∈ T i := by
      ext i; simp
    rw [h2] at h1
    have hub := hdeg_ub v
    change (L2.filter fun e => v ∈ e).card -
      (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at hub
    omega
  · intro B hB hBne
    refine forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
      (Finset.univ.filter fun v : Fin 12 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card = C)
      htop_le2 B (hB.trans ?_) hBne
    intro v hv
    have heq := (Finset.mem_filter.mp hv).2
    have hfilt : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion M) =
        (L2 \ Finset.univ.biUnion M).filter fun e => v ∈ e := by
      ext e; simp only [L2, Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hfilt] at heq
    have h1 := hdeg_fin v
    have h2 : (Finset.univ.filter fun i : Fin k => i.1 < k ∧ v ∈ T i) =
        Finset.univ.filter fun i : Fin k => v ∈ T i := by
      ext i; simp
    rw [h2] at h1
    have hub := hdeg_ub v
    change (L2.filter fun e => v ∈ e).card -
      (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at hub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- Inclusion-maximal matching in any simple `2`-graph `E` on a vertex subset `U`. -/
theorem exists_maximal_matching {n : ℕ} (E : Finset (Finset (Fin n)))
    (h2 : ∀ e ∈ E, e.card = 2) :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card = m →
      ∃ M : Finset (Finset (Fin n)), M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e ∈ E, ¬ (e ⊆ U \ M.biUnion id)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hUm
    by_cases hex : ∃ e ∈ E, e ⊆ U
    · obtain ⟨e₀, he₀E, he₀U⟩ := hex
      have he₀2 : e₀.card = 2 := h2 e₀ he₀E
      let U' := U \ e₀
      have hU'lt : U'.card < m := by
        rw [← hUm, Finset.card_sdiff_of_subset he₀U, he₀2]
        have : 2 ≤ U.card := he₀2 ▸ Finset.card_le_card he₀U
        omega
      obtain ⟨M', hM'E, hM'U, hM'disj, hM'max⟩ := ih U'.card hU'lt U' rfl
      refine ⟨insert e₀ M', ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact he₀E
        · exact hM'E he'
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact he₀U
        · exact (hM'U e he').trans Finset.sdiff_subset
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact (hne rfl).elim
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hM'U e₂ he₂' hz2)).2 hz1
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hM'U e₁ he₁' hz1)).2 hz2
        · exact hM'disj e₁ he₁' e₂ he₂' hne
      · intro e heE hsub
        apply hM'max e heE
        intro z hz
        have hz' := hsub hz
        obtain ⟨hzU, hzNot⟩ := Finset.mem_sdiff.mp hz'
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzU, fun hze0 => hzNot ?_⟩, fun hzM' => hzNot ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_insert_self _ _, hze0⟩
        · obtain ⟨e', he'M', hze'⟩ := Finset.mem_biUnion.mp hzM'
          exact Finset.mem_biUnion.mpr ⟨e', Finset.mem_insert_of_mem he'M', hze'⟩
    · push Not at hex
      refine ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun e heE hsub => hex e heE ?_⟩
      simpa using hsub

lemma mem_support_of_full_support_12 (L : Finset (Finset (Fin 12)))
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12) :
    ∃ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b := by
  have huniv : (L.filter fun b => 3 ≤ b.card).biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hw12)
  have hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id := by rw [huniv]; exact Finset.mem_univ v
  exact Finset.mem_biUnion.mp hv

lemma deg_L2_le_9_of_full_support_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
  obtain ⟨b, hb, hvb⟩ := mem_support_of_full_support_12 L hw12 v
  have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hb_mem : b ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hvb⟩
  have hle := Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
    (fun _ _ => Nat.zero_le _) hb_mem
  have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
  omega

/-- Under full support (`|⋃ L_{≥3}| = 12`), any vertex `v` with `8 ≤ deg_{L_2}(v)` lies in a
unique block `b ∈ L_{≥3}`, and `b.card = 12 - deg_{L_2}(v)`. -/
lemma unique_block_of_deg_L2_ge_8 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12)
    (h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∧
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b →
        b.card + (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 := by
  set S3 := L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)
  have hS3_eq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) = S3 := by
    ext b; simp only [S3, Finset.mem_filter]; tauto
  have hdeg : (L.filter fun e => e.card = 2 ∧ v ∈ e).card + ∑ a ∈ S3, (a.card - 1) = 11 :=
    E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hsum_ge : 2 * S3.card ≤ ∑ a ∈ S3, (a.card - 1) := by
    calc 2 * S3.card = ∑ _a ∈ S3, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S3, (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have := (Finset.mem_filter.mp ha).2.1; omega
  obtain ⟨b0, hb0, hvb0⟩ := mem_support_of_full_support_12 L hw12 v
  have hpos : 1 ≤ S3.card := Finset.card_pos.mpr
    ⟨b0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb0).1, (Finset.mem_filter.mp hb0).2, hvb0⟩⟩
  have hcard1 : S3.card = 1 := by omega
  refine ⟨hS3_eq ▸ hcard1, fun b hb hvb => ?_⟩
  have hbS3 : b ∈ S3 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hvb⟩
  have hsing : S3 = {b} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    rw [hx] at hbS3
    rw [hx, Finset.mem_singleton.mp hbS3]
  rw [hsing, Finset.sum_singleton] at hdeg
  have hb3 := (Finset.mem_filter.mp hb).2
  omega

lemma pair_mem_L2_of_unique_diff_block (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    {bu bv : Finset (Fin 12)} (hne : bu ≠ bv)
    (hu : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), u ∈ b → b = bu)
    (hv : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b = bv) :
    ({u, v} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    have he3 : e ∈ L.filter (fun b => 3 ≤ b.card) := Finset.mem_filter.mpr ⟨heL, by omega⟩
    exact hne ((hu e he3 hue).symm.trans (hv e he3 hve))
  have hsub : ({u, v} : Finset (Fin 12)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({u, v} : Finset (Fin 12)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])
  rw [heq]
  exact Finset.mem_filter.mpr ⟨heL, he2⟩

/-- **Two-Maximal-Matching Closure Theorem (`close_of_col_and_unique_tight_12`)**:
Given a proper `k`-coloring `c3` of `L_{≥3}` (`3 ≤ k ≤ 12`), if every vertex has
`deg_{L_2}(v) ≤ 12 - k` and every tight vertex (`deg_{L_2}(v) = 12 - k`) lies in a unique block
of `L_{≥3}`, then `L` is `12`-colorable. -/
theorem close_of_col_and_unique_tight_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {k : ℕ} (hk3 : 3 ≤ k) (hk12 : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hdeg_le : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12 - k)
    (huniq : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 - k →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  set T := Finset.univ.filter fun v : Fin 12 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 - k
  let S : Fin k → Finset (Fin 12) := fun c =>
    (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
  have hS_cov : ∀ (A : ↑L3), A.1 ⊆ S (c3 A) := fun A z hz =>
    Finset.mem_biUnion.mpr ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, rfl⟩, hz⟩
  have hT_ex : ∀ v ∈ T, ∃ b ∈ L3, v ∈ b ∧ ∀ b' ∈ L3, v ∈ b' → b' = b := by
    intro v hv
    have h1 := huniq v (Finset.mem_filter.mp hv).2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    have hbmem : b ∈ L3.filter (fun b => v ∈ b) := by rw [hb]; exact Finset.mem_singleton_self b
    refine ⟨b, (Finset.mem_filter.mp hbmem).1, (Finset.mem_filter.mp hbmem).2, fun b' hb' hvb' => ?_⟩
    have hb'mem : b' ∈ L3.filter (fun b => v ∈ b) := Finset.mem_filter.mpr ⟨hb', hvb'⟩
    rw [hb] at hb'mem
    exact Finset.mem_singleton.mp hb'mem
  have hT_col : ∀ v ∈ T, ∀ c₁ c₂ : Fin k, v ∈ S c₁ → v ∈ S c₂ → c₁ = c₂ := by
    intro v hv c₁ c₂ h1 h2
    obtain ⟨b, _, _, hbu⟩ := hT_ex v hv
    obtain ⟨b₁, hb₁, hvb₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨hb₁L3, hb₁', hc₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨b₂, hb₂, hvb₂⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨hb₂L3, hb₂', hc₂⟩ := Finset.mem_filter.mp hb₂
    have heq : b₁ = b₂ := (hbu b₁ hb₁L3 hvb₁).trans (hbu b₂ hb₂L3 hvb₂).symm
    subst heq
    exact hc₁.symm.trans hc₂
  have hT_mem_some : ∀ v ∈ T, ∃ c : Fin k, v ∈ S c := by
    intro v hv
    obtain ⟨b, hbL3, hvb, _⟩ := hT_ex v hv
    exact ⟨c3 ⟨b, hbL3⟩, hS_cov ⟨b, hbL3⟩ hvb⟩
  let c0 : Fin k := ⟨0, by omega⟩
  let U0 := T.filter fun v => v ∉ S c0
  obtain ⟨M0, hM0L2, hM0U0, hM0disj, hM0max⟩ := exists_maximal_matching L2 h2L2 U0.card U0 rfl
  let R0 := U0 \ M0.biUnion id
  have hR0_mono : ∀ u ∈ R0, ∀ v ∈ R0, ∀ c : Fin k, u ∈ S c → v ∈ S c := by
    intro u hu v hv c huc
    by_cases huv : u = v
    · exact huv ▸ huc
    · obtain ⟨bu, hbuL3, hvbu, hbu_uniq⟩ := hT_ex u (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
      obtain ⟨bv, hbvL3, hvbv, hbv_uniq⟩ := hT_ex v (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
      have hbeq : bu = bv := by
        by_contra hne
        have hp := pair_mem_L2_of_unique_diff_block L hsize hcov huv hne hbu_uniq hbv_uniq
        have hsub : ({u, v} : Finset (Fin 12)) ⊆ R0 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact hM0max {u, v} hp hsub
      have hcu : c = c3 ⟨bu, hbuL3⟩ := hT_col u (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
        c (c3 ⟨bu, hbuL3⟩) huc (hS_cov ⟨bu, hbuL3⟩ hvbu)
      rw [hcu]
      exact hbeq ▸ hS_cov ⟨bv, hbvL3⟩ hvbv
  have hc1_ex : ∃ c1 : Fin k, c1 ≠ c0 ∧ ∀ v ∈ R0, v ∉ S c1 := by
    by_cases hRne : R0.Nonempty
    · obtain ⟨r0, hr0⟩ := hRne
      obtain ⟨cstar, hrc⟩ := hT_mem_some r0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr0).1).1
      have hne0 : cstar ≠ c0 := fun h =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr0).1).2 (h ▸ hrc)
      let c1 : Fin k := if cstar.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hc1_ne0 : c1 ≠ c0 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [c1, c0] at hv
        split_ifs at hv <;> simp only at hv <;> omega
      have hc1_nes : c1 ≠ cstar := by
        intro h; have hv := congrArg Fin.val h; dsimp only [c1] at hv
        split_ifs at hv <;> simp only at hv <;> omega
      refine ⟨c1, hc1_ne0, fun v hv hvc1 => hc1_nes ?_⟩
      exact hT_col v (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1 c1 cstar hvc1
        (hR0_mono r0 hr0 v hv cstar hrc)
    · rw [Finset.not_nonempty_iff_eq_empty] at hRne
      refine ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [c0] at this; omega,
        fun v hv => by rw [hRne] at hv; exact (Finset.notMem_empty _ hv).elim⟩
  obtain ⟨c1, hc1_ne0, hR0_notS1⟩ := hc1_ex
  let U1 := (T.filter fun v => v ∈ S c0) ∪ R0
  have hU1_notS1 : ∀ v ∈ U1, v ∉ S c1 := by
    intro v hv hvS1
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have hc_eq := hT_col v (Finset.mem_filter.mp hv0).1 c0 c1 (Finset.mem_filter.mp hv0).2 hvS1
      exact hc1_ne0 hc_eq.symm
    · exact hR0_notS1 v hvR hvS1
  obtain ⟨M1, hM1L2, hM1U1, hM1disj, hM1max⟩ := exists_maximal_matching L2 h2L2 U1.card U1 rfl
  let N : Fin k → Finset (Finset (Fin 12)) := fun c =>
    if c = c0 then M0 else if c = c1 then M1 else ∅
  refine color_of_match_absorb_fournier_12 L hsize k hk12 c3 N hc3 ?_ ?_ ?_ ?_
  · intro c; dsimp only [N]; split_ifs
    · exact hM0disj
    · exact hM1disj
    · intro _ h; exact (Finset.notMem_empty _ h).elim
  · intro A e he
    dsimp only [N] at he
    split_ifs at he with h0 h1
    · rw [Finset.disjoint_left]; intro z hzA hze
      have hzS : z ∈ S c0 := h0 ▸ hS_cov A hzA
      exact (Finset.mem_filter.mp (hM0U0 e he hze)).2 hzS
    · rw [Finset.disjoint_left]; intro z hzA hze
      have hzS : z ∈ S c1 := h1 ▸ hS_cov A hzA
      exact hU1_notS1 z (hM1U1 e he hze) hzS
    · exact (Finset.notMem_empty _ he).elim
  · intro v
    have hle := Finset.card_le_card
      (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
    have hd := hdeg_le v
    omega
  · intro B hB hBne
    refine forest_of_no_edge _ (U1 \ M1.biUnion id) (fun e heE hsub =>
      hM1max e (Finset.mem_sdiff.mp heE).1 hsub) B (hB.trans ?_) hBne
    intro v hv
    have hv_eq := (Finset.mem_filter.mp hv).2
    have hle := Finset.card_le_card
      (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
    have hd := hdeg_le v
    have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hno_hit : ∀ e ∈ Finset.univ.biUnion N, e ∈ L2 → v ∉ e := by
      intro e heN heL2 hve
      have he_in : e ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, hve⟩
      have hlt : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card <
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
        have : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [heq]; exact he_in
        exact (Finset.mem_sdiff.mp this).2 heN
      omega
    have hvNotM0 : v ∉ M0.biUnion id := by
      intro hmem
      obtain ⟨e, heM0, hve⟩ := Finset.mem_biUnion.mp hmem
      have heN : e ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr
        ⟨c0, Finset.mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact heM0⟩
      exact hno_hit e heN (hM0L2 heM0) hve
    have hvNotM1 : v ∉ M1.biUnion id := by
      intro hmem
      obtain ⟨e, heM1, hve⟩ := Finset.mem_biUnion.mp hmem
      have heN : e ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr
        ⟨c1, Finset.mem_univ _, by dsimp only [N]; rw [if_neg hc1_ne0, if_pos rfl]; exact heM1⟩
      exact hno_hit e heN (hM1L2 heM1) hve
    refine Finset.mem_sdiff.mpr ⟨?_, hvNotM1⟩
    by_cases hvS0 : v ∈ S c0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, hvS0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvT, hvS0⟩, hvNotM0⟩)

/-- **Analytic Closure 1**: Every full-support `n = 12` linear space with `χ(L_{≥3}) ≤ 3` is
`12`-colorable. -/
theorem close_chi_le_3_full_support_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  close_of_col_and_unique_tight_12 L hsize hcov (k := 3) (by omega) (by omega) c3 hc3
    (deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12)
    (fun v hv => (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v (by omega)).1)

/-- **Analytic Closure 2**: Every full-support `n = 12` linear space with `χ(L_{≥3}) ≤ 4` and
`∀ v, deg_{L_2}(v) ≤ 8` is `12`-colorable. -/
theorem close_chi4_no_deg9_full_support_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hdeg8 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 8)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  close_of_col_and_unique_tight_12 L hsize hcov (k := 4) (by omega) (by omega) c3 hc3 hdeg8
    (fun v hv => (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v (by omega)).1)

private lemma sum_excess_L3_le_30 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h36 : 36 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 30 := by
  have hsum := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
  have hc12 : (12 : ℕ).choose 2 = 66 := rfl
  rw [hc12] at hsum
  have hle : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤
      ∑ a ∈ L, (a.card.choose 2 - 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- With `36 ≤ L.card` and a `5`-block on `Fin 12`, `|L_{≥3}| ≤ 11`. -/
lemma card_L3_le_11_of_has_five_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h36 : 36 ≤ L.card)
    (hex5 : ∃ b ∈ L, b.card = 5) :
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨b5, hb5L, hb5c⟩ := hex5
  have hb5L3 : b5 ∈ L3 := Finset.mem_filter.mpr ⟨hb5L, by omega⟩
  have hsum : ∑ a ∈ L3, (a.card.choose 2 - 1) ≤ 30 :=
    sum_excess_L3_le_30 L hsize hlin hcov h36
  have hsplit := Finset.add_sum_erase L3 (fun a => a.card.choose 2 - 1) hb5L3
  have hb5_ex : b5.card.choose 2 - 1 = 9 := by rw [hb5c]; decide
  have herase_ge : 2 * (L3.erase b5).card ≤ ∑ a ∈ L3.erase b5, (a.card.choose 2 - 1) := by
    calc 2 * (L3.erase b5).card = ∑ _a ∈ L3.erase b5, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ L3.erase b5, (a.card.choose 2 - 1) := Finset.sum_le_sum fun a ha => by
          have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
          have h3 : (3 : ℕ).choose 2 = 3 := rfl
          have := Nat.choose_le_choose 2 ha3
          omega
  have hcard_er := Finset.card_erase_add_one hb5L3
  omega

/-- **Analytic Closure 3**: In `H3`, having `≥ 3` blocks of size `5` forces all `12` vertices to
lie in a `5`-block (`deg_{L_2}(v) ≤ 7`) and `|L_{≥3}| ≤ 4`, directly contradicting Peeled-Core
Fournier (`4 + 7 = 11 < 12`). -/
theorem close_n5_ge_3_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h36 : 36 ≤ L.card)
    (hn5 : 3 ≤ (L.filter fun b => b.card = 5).card)
    (M : Finset (Finset (Fin 12))) (hML : M ⊆ L)
    (hnoFour : ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
      (∀ B : Finset (Fin 12),
        B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) :
    False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L5 := L.filter fun b => b.card = 5
  obtain ⟨B1, hB1⟩ := Finset.card_pos.mp (by omega : 0 < L5.card)
  have hcard1 : 2 ≤ (L5.erase B1).card := by have := Finset.card_erase_add_one hB1; omega
  obtain ⟨B2, hB2'⟩ := Finset.card_pos.mp (by omega : 0 < (L5.erase B1).card)
  have hB2 : B2 ∈ L5 := Finset.mem_of_mem_erase hB2'
  have h12 : B1 ≠ B2 := (Finset.ne_of_mem_erase hB2').symm
  have hcard2 : 1 ≤ ((L5.erase B1).erase B2).card := by
    have := Finset.card_erase_add_one hB2'; omega
  obtain ⟨B3, hB3''⟩ := Finset.card_pos.mp (by omega : 0 < ((L5.erase B1).erase B2).card)
  have hB3' : B3 ∈ L5.erase B1 := Finset.mem_of_mem_erase hB3''
  have hB3 : B3 ∈ L5 := Finset.mem_of_mem_erase hB3'
  have h23 : B2 ≠ B3 := (Finset.ne_of_mem_erase hB3'').symm
  have h13 : B1 ≠ B3 := (Finset.ne_of_mem_erase hB3').symm
  have hB1L : B1 ∈ L := (Finset.mem_filter.mp hB1).1
  have hB2L : B2 ∈ L := (Finset.mem_filter.mp hB2).1
  have hB3L : B3 ∈ L := (Finset.mem_filter.mp hB3).1
  have hB1c : B1.card = 5 := (Finset.mem_filter.mp hB1).2
  have hB2c : B2.card = 5 := (Finset.mem_filter.mp hB2).2
  have hB3c : B3.card = 5 := (Finset.mem_filter.mp hB3).2
  let T3 : Finset (Finset (Fin 12)) := {B1, B2, B3}
  have hT3sub : T3 ⊆ L3 := by
    intro a ha; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by omega⟩
  have hT3card : T3.card = 3 := by
    dsimp only [T3]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hT3ex : ∑ a ∈ T3, (a.card.choose 2 - 1) = 27 := by
    dsimp only [T3]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hB1c, hB2c, hB3c]
    decide
  have hsum : ∑ a ∈ L3, (a.card.choose 2 - 1) ≤ 30 :=
    sum_excess_L3_le_30 L hsize hlin hcov h36
  have hsplit := Finset.sum_sdiff hT3sub (f := fun a : Finset (Fin 12) => a.card.choose 2 - 1)
  have hrem_ge : 2 * (L3 \ T3).card ≤ ∑ a ∈ L3 \ T3, (a.card.choose 2 - 1) := by
    calc 2 * (L3 \ T3).card = ∑ _a ∈ L3 \ T3, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ L3 \ T3, (a.card.choose 2 - 1) := Finset.sum_le_sum fun a ha => by
          have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
          have h3 : (3 : ℕ).choose 2 = 3 := rfl
          have := Nat.choose_le_choose 2 ha3
          omega
  have hL3le4 : L3.card ≤ 4 := by
    have hs := Finset.card_sdiff_of_subset hT3sub
    omega
  have hpair_inter : ∀ A ∈ T3, ∀ B ∈ T3, A ≠ B → (A ∩ B).card = 1 := by
    intro A hA B hB hAB
    have hAL : A ∈ L := (Finset.mem_filter.mp (hT3sub hA)).1
    have hBL : B ∈ L := (Finset.mem_filter.mp (hT3sub hB)).1
    have hAc : A.card = 5 := by
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> assumption
    have hBc : B.card = 5 := by
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl <;> assumption
    have hle1 : (A ∩ B).card ≤ 1 := hlin A hAL B hBL hAB
    have hpos : 1 ≤ (A ∩ B).card := by
      by_contra h0
      have hAB0 : (A ∩ B).card = 0 := by omega
      have hABu : (A ∪ B).card = 10 := by
        have := Finset.card_union_add_card_inter A B; omega
      obtain ⟨C, hCT3, hCA, hCB⟩ : ∃ C ∈ T3, C ≠ A ∧ C ≠ B := by
        have hlt : ({A, B} : Finset (Finset (Fin 12))).card < T3.card := by
          rw [Finset.card_pair hAB, hT3card]; omega
        obtain ⟨C, hCT3, hCnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hCnot
        exact ⟨C, hCT3, hCnot.1, hCnot.2⟩
      have hCL : C ∈ L := (Finset.mem_filter.mp (hT3sub hCT3)).1
      have hCc : C.card = 5 := by
        simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hCT3
        rcases hCT3 with rfl | rfl | rfl <;> assumption
      have hCsub : C ⊆ (C ∩ A) ∪ (C ∩ B) ∪ (Finset.univ \ (A ∪ B)) := by
        intro z hz
        by_cases hzA : z ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzA⟩))
        · by_cases hzB : z ∈ B
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzA, hzB]⟩)
      have h1 := hlin C hCL A hAL hCA
      have h2 := hlin C hCL B hBL hCB
      have h3 : (Finset.univ \ (A ∪ B)).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hle4 : C.card ≤ (C ∩ A).card + (C ∩ B).card + (Finset.univ \ (A ∪ B)).card :=
        (Finset.card_le_card hCsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    omega
  have hi12 : (B1 ∩ B2).card = 1 := hpair_inter B1 (by simp [T3]) B2 (by simp [T3]) h12
  have hi13 : (B1 ∩ B3).card = 1 := hpair_inter B1 (by simp [T3]) B3 (by simp [T3]) h13
  have hi23 : (B2 ∩ B3).card = 1 := hpair_inter B2 (by simp [T3]) B3 (by simp [T3]) h23
  have htrip : Disjoint (B1 ∩ B3) (B2 ∩ B3) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxB1 : x ∈ B1 := (Finset.mem_inter.mp hx1).1
    have hxB2 : x ∈ B2 := (Finset.mem_inter.mp hx2).1
    have hxB3 : x ∈ B3 := (Finset.mem_inter.mp hx1).2
    have hdisj12 : Disjoint (B1.erase x) (B2.erase x) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy1).symm
      have hsub : ({x, y} : Finset (Fin 12)) ⊆ B1 ∩ B2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxB1, hxB2⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy1, Finset.mem_of_mem_erase hy2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; omega
    have hdisj13 : Disjoint (B1.erase x) (B3.erase x) := by
      rw [Finset.disjoint_left]; intro y hy1 hy3
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy1).symm
      have hsub : ({x, y} : Finset (Fin 12)) ⊆ B1 ∩ B3 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxB1, hxB3⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy1, Finset.mem_of_mem_erase hy3⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; omega
    have hdisj23 : Disjoint (B2.erase x) (B3.erase x) := by
      rw [Finset.disjoint_left]; intro y hy2 hy3
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy2).symm
      have hsub : ({x, y} : Finset (Fin 12)) ⊆ B2 ∩ B3 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxB2, hxB3⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy2, Finset.mem_of_mem_erase hy3⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; omega
    have hcard_u : ((B1.erase x ∪ B2.erase x) ∪ B3.erase x).card = 12 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12,
        Finset.card_erase_of_mem hxB1, Finset.card_erase_of_mem hxB2, Finset.card_erase_of_mem hxB3]
      omega
    have hx_not : x ∉ (B1.erase x ∪ B2.erase x) ∪ B3.erase x := by simp
    have h13 : (insert x ((B1.erase x ∪ B2.erase x) ∪ B3.erase x)).card = 13 := by
      rw [Finset.card_insert_of_notMem hx_not, hcard_u]
    have hle12 : (insert x ((B1.erase x ∪ B2.erase x) ∪ B3.erase x)).card ≤ 12 := by
      simpa using Finset.card_le_univ (insert x ((B1.erase x ∪ B2.erase x) ∪ B3.erase x))
    omega
  have hu12 : (B1 ∪ B2).card = 9 := by
    have := Finset.card_union_add_card_inter B1 B2; omega
  have hinter3 : ((B1 ∪ B2) ∩ B3).card = 2 := by
    have heq : (B1 ∪ B2) ∩ B3 = (B1 ∩ B3) ∪ (B2 ∩ B3) := Finset.union_inter_distrib_right B1 B2 B3
    rw [heq, Finset.card_union_of_disjoint htrip, hi13, hi23]
  have hu123 : ((B1 ∪ B2) ∪ B3).card = 12 := by
    have := Finset.card_union_add_card_inter (B1 ∪ B2) B3; omega
  have huniv : (B1 ∪ B2) ∪ B3 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hu123)
  have hdegM : ∀ v : Fin 12, (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7 := by
    intro v
    have hv : v ∈ (B1 ∪ B2) ∪ B3 := by rw [huniv]; exact Finset.mem_univ v
    have hex5v : ∃ b ∈ L, b.card = 5 ∧ v ∈ b := by
      simp only [Finset.mem_union] at hv
      rcases hv with (hv1 | hv2) | hv3
      · exact ⟨B1, hB1L, hB1c, hv1⟩
      · exact ⟨B2, hB2L, hB2c, hv2⟩
      · exact ⟨B3, hB3L, hB3c, hv3⟩
    obtain ⟨b, hbL, hbc, hvb⟩ := hex5v
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
    have hbmem : b ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) :=
      Finset.mem_filter.mpr ⟨hbL, by omega, hvb⟩
    have hsingle := Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
      (fun _ _ => Nat.zero_le _) hbmem
    have hsubM : M.filter (fun e => e.card = 2 ∧ v ∈ e) ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) :=
      Finset.filter_subset_filter _ hML
    have := Finset.card_le_card hsubM
    omega
  let eqv : L3 ≃ Fin L3.card := Fintype.equivFinOfCardEq (Fintype.card_coe L3)
  refine hnoFour ⟨L3.card, eqv, fun A B hne _ heq => hne (eqv.injective heq),
    fun v => by have := hdegM v; omega, fun B hB hBne => ?_⟩
  obtain ⟨x, hxB⟩ := hBne
  have hxeq := (Finset.mem_filter.mp (hB hxB)).2
  have := hdegM x
  omega

/-- **Analytic Closure 4a**: `|L_{≥3}| = 4`, `∃ B0 ∈ L, B0.card = 5`, `|⋃ L_{≥3}| = 12` closed via
`color_of_hit_schedule_12` (`W = univ \ B0`, `T i = W \ S i` for `i ≠ iB0`). -/
theorem color_of_large_block_m4_b5_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hex5 : ∃ B0 ∈ L, B0.card = 5) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨B0, hB0L, hB0c⟩ := hex5
  have hB0 : B0 ∈ L3 := Finset.mem_filter.mpr ⟨hB0L, by omega⟩
  let eqv : L3 ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm4])
  let iB0 : Fin 4 := eqv ⟨B0, hB0⟩
  let S : Fin 4 → Finset (Fin 12) := fun i => (eqv.symm i).1
  let W : Finset (Fin 12) := Finset.univ \ B0
  have hW_card : W.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B0), Finset.card_univ, Fintype.card_fin, hB0c]
  let T : Fin 4 → Finset (Fin 12) := fun i => if i = iB0 then ∅ else W \ S i
  have hdeg_strict : ∀ v : Fin 12,
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
        (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card ≤ 7 := by
    intro v
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
    rw [filter_L2_eq]
    by_cases hvB0 : v ∈ B0
    · have hge : B0.card - 1 ≤ ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) :=
        Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB0L, by omega, hvB0⟩)
      omega
    · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB0⟩
      have hhits_eq : (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card +
          (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card + 1 = 4 := by
        have h1 : (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card +
            (Finset.univ.filter fun i : Fin 4 => i ≠ iB0 ∧ v ∈ S i).card = 3 := by
          have hd : Disjoint (Finset.univ.filter fun i : Fin 4 => v ∈ T i)
              (Finset.univ.filter fun i : Fin 4 => i ≠ iB0 ∧ v ∈ S i) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have hT := (Finset.mem_filter.mp h1).2
            obtain ⟨hne, hvS⟩ := (Finset.mem_filter.mp h2).2
            dsimp only [T] at hT; rw [if_neg hne] at hT
            exact (Finset.mem_sdiff.mp hT).2 hvS
          have hu : (Finset.univ.filter fun i : Fin 4 => v ∈ T i) ∪
              (Finset.univ.filter fun i : Fin 4 => i ≠ iB0 ∧ v ∈ S i) = Finset.univ.erase iB0 := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, T]
            by_cases hi : i = iB0
            · subst hi; simp
            · rw [if_neg hi]; simp only [Finset.mem_sdiff, hvW, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu,
            Finset.card_erase_of_mem (Finset.mem_univ iB0), Finset.card_univ, Fintype.card_fin]
        have h2 : (Finset.univ.filter fun i : Fin 4 => i ≠ iB0 ∧ v ∈ S i).card =
            (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := by
          refine Finset.card_bij (fun i _ => S i) ?_ ?_ ?_
          · intro i hi
            obtain ⟨_, hvS⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eqv.symm i).2).1,
              (Finset.mem_filter.mp (eqv.symm i).2).2, hvS⟩
          · intro i₁ _ i₂ _ h
            exact eqv.symm.injective (Subtype.ext h)
          · intro b hb
            have hbL3 : b ∈ L3 := Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2.1⟩
            have hvb : v ∈ b := (Finset.mem_filter.mp hb).2.2
            refine ⟨eqv ⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro h; have : b = B0 := congrArg Subtype.val (eqv.injective h)
              exact hvB0 (this ▸ hvb)
            · dsimp only [S]; rw [Equiv.symm_apply_apply]; exact hvb
            · dsimp only [S]; rw [Equiv.symm_apply_apply]
        omega
      have hsum_ge : 2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤
          ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) := by
        calc 2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
            = ∑ _a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), 2 := by simp [mul_comm]
          _ ≤ ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) :=
              Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2.1; omega
      obtain ⟨bv, hbv, hvbv⟩ := mem_support_of_full_support_12 L hw12 v
      have hpos : 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
        Finset.card_pos.mpr ⟨bv, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hbv).1, (Finset.mem_filter.mp hbv).2, hvbv⟩⟩
      omega
  refine color_of_hit_schedule_12 L hsize (k := 4) (by omega) eqv
    (fun A B hne _ heq => hne (eqv.injective heq)) S
    (fun A => by dsimp only [S]; rw [Equiv.symm_apply_apply]) T ?_ ?_ ?_ ?_
  · intro i; dsimp only [T]; split_ifs
    · exact Finset.disjoint_empty_left _
    · exact disjoint_sdiff_self_left
  · intro i hTi; dsimp only [T] at hTi ⊢; split_ifs with hi
    · rw [if_pos hi] at hTi; exact (Finset.not_nonempty_empty hTi).elim
    · have hne : S i ≠ B0 := fun h => hi (by
        have h1 : eqv.symm i = ⟨B0, hB0⟩ := Subtype.ext h
        simpa [iB0] using congrArg eqv h1)
      have hinter : (S i ∩ B0).card ≤ 1 :=
        hlin (S i) (Finset.mem_filter.mp (eqv.symm i).2).1 B0 hB0L hne
      have hcap : (W \ S i).card + (S i).card = W.card + (S i ∩ B0).card := by
        have h1 : (W \ S i).card + (W ∩ S i).card = W.card := Finset.card_sdiff_add_card_inter W (S i)
        have h2 : (W ∩ S i).card + (S i ∩ B0).card = (S i).card := by
          have hd : Disjoint (W ∩ S i) (S i ∩ B0) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).1).2 (Finset.mem_inter.mp hz2).2
          have hu : (W ∩ S i) ∪ (S i ∩ B0) = S i := by
            ext z; simp only [W, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
              Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        omega
      omega
  · intro v; have := hdeg_strict v; omega
  · have hemp : (Finset.univ.filter fun v : Fin 12 =>
        ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card -
          (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card = 12 - 4) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := hdeg_strict v; omega
    rw [hemp, Finset.card_empty]; omega

private lemma m4_pw_sum_card_ge_15 (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hpw_meet : ∀ A ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ B ∈ L.filter (fun b => 3 ≤ b.card), A ≠ B → (A ∩ B).card = 1) :
    15 ≤ ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
  set L3 := L.filter fun b => 3 ≤ b.card
  change L3.card = 4 at hm4
  let d : Fin 12 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hd_ge1 : ∀ v : Fin 12, 1 ≤ d v := fun v => by
    obtain ⟨b, hb, hvb⟩ := mem_support_of_full_support_12 L hw12 v
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩⟩
  have hd_le4 : ∀ v : Fin 12, d v ≤ 4 := fun v =>
    (Finset.card_filter_le _ _).trans (le_of_eq hm4)
  have hsum_choose : ∑ v : Fin 12, (d v).choose 2 = 6 := by
    let P := L3.powersetCard 2
    have hP_card : P.card = 6 := by rw [Finset.card_powersetCard, hm4]; decide
    have hpw_disj : ((Finset.univ : Finset (Fin 12)) : Set (Fin 12)).PairwiseDisjoint
        (fun v => (L3.filter fun b => v ∈ b).powersetCard 2) := by
      intro u _ v _ huv
      change Disjoint ((L3.filter fun b => u ∈ b).powersetCard 2)
        ((L3.filter fun b => v ∈ b).powersetCard 2)
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨hpu, hp2c⟩ := Finset.mem_powersetCard.mp hp1
      obtain ⟨hpv, _⟩ := Finset.mem_powersetCard.mp hp2
      obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hp2c
      have hAu := Finset.mem_filter.mp (hpu (Finset.mem_insert_self A {B}))
      have hBu := Finset.mem_filter.mp (hpu (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      have hAv := Finset.mem_filter.mp (hpv (Finset.mem_insert_self A {B}))
      have hBv := Finset.mem_filter.mp (hpv (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      have hsub : ({u, v} : Finset (Fin 12)) ⊆ A ∩ B := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hAu.2, hBu.2⟩
        · exact Finset.mem_inter.mpr ⟨hAv.2, hBv.2⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair huv] at h2
      have h1 := hlin A (Finset.mem_filter.mp hAu.1).1 B (Finset.mem_filter.mp hBu.1).1 hAB
      omega
    have hunion : (Finset.univ : Finset (Fin 12)).biUnion
        (fun v => (L3.filter fun b => v ∈ b).powersetCard 2) = P := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard, P]
      constructor
      · rintro ⟨v, hsub, hc⟩
        exact ⟨fun b hb => (Finset.mem_filter.mp (hsub hb)).1, hc⟩
      · rintro ⟨hsub, hc⟩
        obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hc
        have hA : A ∈ L3 := hsub (by simp)
        have hB : B ∈ L3 := hsub (by simp)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hpw_meet A hA B hB hAB]; decide)
        refine ⟨v, fun b hb => ?_, Finset.card_pair hAB⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hv).1⟩
        · exact Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hv).2⟩
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_biUnion hpw_disj, hP_card] at hcard
    simpa only [Finset.card_powersetCard, d] using hcard
  have hsum_d : ∑ v : Fin 12, d v = ∑ b ∈ L3, b.card := by
    calc ∑ v : Fin 12, d v
        = ∑ v : Fin 12, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => by dsimp only [d]; rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v : Fin 12, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.card_filter]; congr 1; ext v; simp
  have hpt : ∀ v : Fin 12, (d v).choose 2 ≤ 2 * (d v - 1) := fun v => by
    have h1 := hd_ge1 v; have h4 := hd_le4 v
    interval_cases d v <;> decide
  have hle : ∑ v : Fin 12, (d v).choose 2 ≤ ∑ v : Fin 12, 2 * (d v - 1) :=
    Finset.sum_le_sum fun v _ => hpt v
  have hadd : ∑ v : Fin 12, (d v - 1) + 12 = ∑ v : Fin 12, d v := by
    have := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin 12)))
      (f := fun v => d v - 1) (g := fun _ => 1)
    have hcongr : ∑ v : Fin 12, (d v - 1 + 1) = ∑ v : Fin 12, d v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd_ge1 v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  rw [← Finset.mul_sum] at hle
  omega

private lemma m4_pw_V9_card_le_2 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle4 : ∀ b ∈ L, b.card ≤ 4)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hpw_meet : ∀ A ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ B ∈ L.filter (fun b => 3 ≤ b.card), A ≠ B → (A ∩ B).card = 1)
    (hsum_card_ge15 : 15 ≤ ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card) :
    (Finset.univ.filter fun v : Fin 12 =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9).card ≤ 2 := by
  set L3 := L.filter fun b => 3 ≤ b.card
  change L3.card = 4 at hm4
  change 15 ≤ ∑ b ∈ L3, b.card at hsum_card_ge15
  set V9 := Finset.univ.filter fun v : Fin 12 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9
  by_cases hne9 : V9.Nonempty
  · obtain ⟨v0, hv0⟩ := hne9
    have hv0_deg : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card = 9 := (Finset.mem_filter.mp hv0).2
    obtain ⟨b0, hb0, hv0b0⟩ := mem_support_of_full_support_12 L hw12 v0
    have hb0L3 : b0 ∈ L3 := hb0
    have hb0_c3 : b0.card = 3 := by
      have := (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v0 (by omega)).2 b0 hb0 hv0b0
      omega
    have hother4 : ∀ b ∈ L3, b ≠ b0 → b.card = 4 := by
      intro b hb hne
      have hle := hle4 b (Finset.mem_filter.mp hb).1
      by_contra hne4
      have hb3 : b.card ≤ 3 := by omega
      have hpair_sub : ({b0, b} : Finset (Finset (Fin 12))) ⊆ L3 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsplit := Finset.sum_sdiff hpair_sub (f := Finset.card)
      have hp_sum : ∑ x ∈ ({b0, b} : Finset (Finset (Fin 12))), x.card = b0.card + b.card := by
        rw [Finset.sum_pair hne.symm]
      have hrem_card : (L3 \ {b0, b}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, hm4, Finset.card_pair hne.symm]
      have hrem_sum : ∑ x ∈ L3 \ {b0, b}, x.card ≤ 4 * (L3 \ {b0, b}).card := by
        calc ∑ x ∈ L3 \ {b0, b}, x.card ≤ ∑ _x ∈ L3 \ {b0, b}, 4 :=
              Finset.sum_le_sum fun x hx => hle4 x (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
          _ = 4 * (L3 \ {b0, b}).card := by simp [mul_comm]
      omega
    have her_pos : 0 < (L3.erase b0).card := by
      have := Finset.card_erase_add_one hb0L3; omega
    obtain ⟨b1, hb1'⟩ := Finset.card_pos.mp her_pos
    have hb1 : b1 ∈ L3 := Finset.mem_of_mem_erase hb1'
    have hb1ne : b1 ≠ b0 := Finset.ne_of_mem_erase hb1'
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hpw_meet b0 hb0L3 b1 hb1 hb1ne.symm]; decide)
    have hwb0 : w ∈ b0 := (Finset.mem_inter.mp hw).1
    have hwb1 : w ∈ b1 := (Finset.mem_inter.mp hw).2
    have hw_notV9 : w ∉ V9 := by
      intro hwV9
      have hdegw : (L.filter fun e => e.card = 2 ∧ w ∈ e).card = 9 := (Finset.mem_filter.mp hwV9).2
      have h1 : (L3.filter fun b => w ∈ b).card = 1 :=
        (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 w (by omega)).1
      have hsub2 : ({b0, b1} : Finset (Finset (Fin 12))) ⊆ L3.filter (fun b => w ∈ b) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb0L3, hwb0⟩
        · exact Finset.mem_filter.mpr ⟨hb1, hwb1⟩
      have h2 := Finset.card_le_card hsub2; rw [Finset.card_pair hb1ne.symm] at h2
      omega
    have hV9sub : V9 ⊆ b0.erase w := by
      intro v hv
      have hdegv : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9 := (Finset.mem_filter.mp hv).2
      obtain ⟨bv, hbv, hvbv⟩ := mem_support_of_full_support_12 L hw12 v
      have hbvc3 : bv.card = 3 := by
        have := (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v (by omega)).2 bv hbv hvbv
        omega
      have hbveq : bv = b0 := by
        by_contra hne; have := hother4 bv hbv hne; omega
      exact Finset.mem_erase.mpr ⟨fun h => hw_notV9 (h ▸ hv), hbveq ▸ hvbv⟩
    calc V9.card ≤ (b0.erase w).card := Finset.card_le_card hV9sub
      _ = 2 := by rw [Finset.card_erase_of_mem hwb0, hb0_c3]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne9
    rw [hne9, Finset.card_empty]; omega

/-- **Analytic Closure 4b**: `|L_{≥3}| = 4`, `∀ b ∈ L, b.card ≤ 4`, `|⋃ L_{≥3}| = 12` closed via
`close_chi_le_3_full_support_12` (when two blocks are disjoint) or cyclic-shift
`color_of_hit_schedule_12` (when all `4` blocks pairwise intersect). -/
theorem close_m4_le4_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle4 : ∀ b ∈ L, b.card ≤ 4)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  change L3.card = 4 at hm4
  by_cases hdisj : ∃ A ∈ L3, ∃ B ∈ L3, A ≠ B ∧ Disjoint A B
  · obtain ⟨A0, hA0, B0, hB0, hAB, hABdisj⟩ := hdisj
    have hrem_card : ((L3.erase A0).erase B0).card = 2 := by
      have h1 := Finset.card_erase_add_one hA0
      have hB0' : B0 ∈ L3.erase A0 := Finset.mem_erase.mpr ⟨hAB.symm, hB0⟩
      have h2 := Finset.card_erase_add_one hB0'
      omega
    obtain ⟨C0, D0, hCD, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hC0neA : C0 ≠ A0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
      (by rw [hrem_eq]; exact Finset.mem_insert_self _ _))).1
    have hC0neB : C0 ≠ B0 := (Finset.mem_erase.mp
      (by rw [hrem_eq]; exact Finset.mem_insert_self _ _)).1
    have hD0neA : D0 ≠ A0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
      (by rw [hrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
    have hD0neB : D0 ≠ B0 := (Finset.mem_erase.mp
      (by rw [hrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    let c3 : ↑L3 → Fin 3 := fun X =>
      if X.1 = A0 ∨ X.1 = B0 then ⟨0, by omega⟩ else if X.1 = C0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    refine close_chi_le_3_full_support_12 L hsize hlin hcov hw12 c3 (fun X Y hne hmeet heq => ?_)
    have hmem : ∀ Z : ↑L3, Z.1 = A0 ∨ Z.1 = B0 ∨ Z.1 = C0 ∨ Z.1 = D0 := fun Z => by
      by_cases h1 : Z.1 = A0
      · exact Or.inl h1
      · by_cases h2 : Z.1 = B0
        · exact Or.inr (Or.inl h2)
        · have hZ : Z.1 ∈ (L3.erase A0).erase B0 :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Z.2⟩⟩
          rw [hrem_eq] at hZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with hC | hD
          · exact Or.inr (Or.inr (Or.inl hC))
          · exact Or.inr (Or.inr (Or.inr hD))
    have hXY : X.1 ≠ Y.1 := fun h => hne (Subtype.ext h)
    obtain ⟨z, hz⟩ := hmeet
    have hzX : z ∈ X.1 := (Finset.mem_inter.mp hz).1
    have hzY : z ∈ Y.1 := (Finset.mem_inter.mp hz).2
    have hval : (c3 X).1 = (c3 Y).1 := congrArg Fin.val heq
    rcases hmem X with hX | hX | hX | hX <;> rcases hmem Y with hY | hY | hY | hY
    all_goals
      first
      | exact hXY (hX.trans hY.symm)
      | (rw [hX] at hzX; rw [hY] at hzY; exact Finset.disjoint_left.mp hABdisj hzX hzY)
      | (rw [hX] at hzX; rw [hY] at hzY; exact Finset.disjoint_left.mp hABdisj hzY hzX)
      | (simp [c3, hX, hY, hC0neA, hC0neB, hD0neA, hD0neB, hCD.symm] at hval)
  · push Not at hdisj
    have hpw_meet : ∀ A ∈ L3, ∀ B ∈ L3, A ≠ B → (A ∩ B).card = 1 := fun A hA B hB hne => by
      obtain ⟨z, hzA, hzB⟩ := Finset.not_disjoint_iff.mp (hdisj A hA B hB hne)
      have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzA, hzB⟩⟩
      have hle1 : (A ∩ B).card ≤ 1 := hlin A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
      omega
    have hsum_card_ge15 := m4_pw_sum_card_ge_15 L hlin hm4 hw12 hpw_meet
    have hV9_le2 := m4_pw_V9_card_le_2 L hsize hlin hcov hle4 hm4 hw12 hpw_meet hsum_card_ge15
    let d : Fin 12 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let eqv : L3 ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm4])
    let S : Fin 4 → Finset (Fin 12) := fun i => (eqv.symm i).1
    let Bpriv : Fin 4 → Finset (Fin 12) := fun j => (S j).filter fun v => d v = 1
    have hBpriv_le3 : ∀ j : Fin 4, (Bpriv j).card ≤ 3 := fun j => by
      let j' : Fin 4 := ⟨(j.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      have hne : j ≠ j' := fun h => by
        have := congrArg Fin.val h; dsimp [j'] at this; omega
      have hSne : S j ≠ S j' := fun h => hne (eqv.symm.injective (Subtype.ext h))
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [hpw_meet (S j) (eqv.symm j).2 (S j') (eqv.symm j').2 hSne]; decide)
      have hwSj : w ∈ S j := (Finset.mem_inter.mp hw).1
      have hwSj' : w ∈ S j' := (Finset.mem_inter.mp hw).2
      have hdw : 2 ≤ d w := by
        have hsub : ({S j, S j'} : Finset (Finset (Fin 12))) ⊆ L3.filter (fun b => w ∈ b) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(eqv.symm j).2, hwSj⟩
          · exact Finset.mem_filter.mpr ⟨(eqv.symm j').2, hwSj'⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hSne] at this; exact this
      have hsub : Bpriv j ⊆ (S j).erase w := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hv).2; subst h; omega,
          (Finset.mem_filter.mp hv).1⟩
      have hSj4 : (S j).card ≤ 4 := hle4 (S j) (Finset.mem_filter.mp (eqv.symm j).2).1
      calc (Bpriv j).card ≤ ((S j).erase w).card := Finset.card_le_card hsub
        _ = (S j).card - 1 := Finset.card_erase_of_mem hwSj
        _ ≤ 3 := by omega
    let nxt : Fin 4 → Fin 4 := fun i => ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let prv : Fin 4 → Fin 4 := fun j => ⟨(j.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have hnxt_ne : ∀ i : Fin 4, nxt i ≠ i := fun i h => by
      have := congrArg Fin.val h; dsimp [nxt] at this; omega
    have hnxt_prv : ∀ j : Fin 4, nxt (prv j) = j := fun j => by
      apply Fin.ext; dsimp [nxt, prv]; omega
    let T : Fin 4 → Finset (Fin 12) := fun i => Bpriv (nxt i)
    have hhit_of_d1 : ∀ v : Fin 12, d v = 1 →
        1 ≤ (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card := by
      intro v hdv1
      obtain ⟨b, hb, hvb⟩ := mem_support_of_full_support_12 L hw12 v
      let j := eqv ⟨b, hb⟩
      have hvBp : v ∈ Bpriv j := Finset.mem_filter.mpr
        ⟨by dsimp only [S, j]; rw [Equiv.symm_apply_apply]; exact hvb, hdv1⟩
      refine Finset.card_pos.mpr ⟨prv j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [T]; rw [hnxt_prv]; exact hvBp
    refine color_of_hit_schedule_12 L hsize (k := 4) (by omega) eqv
      (fun A B hne _ heq => hne (eqv.injective heq)) S
      (fun A => by dsimp only [S]; rw [Equiv.symm_apply_apply]) T ?_ ?_ ?_ ?_
    · intro i
      rw [Finset.disjoint_left]; intro v hvT hvSi
      have hvSn : v ∈ S (nxt i) := (Finset.mem_filter.mp hvT).1
      have hdv1 : (L3.filter fun b => v ∈ b).card = 1 := (Finset.mem_filter.mp hvT).2
      have hSne : S (nxt i) ≠ S i := fun h => hnxt_ne i (eqv.symm.injective (Subtype.ext h))
      have hsub : ({S (nxt i), S i} : Finset (Finset (Fin 12))) ⊆ L3.filter (fun b => v ∈ b) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(eqv.symm (nxt i)).2, hvSn⟩
        · exact Finset.mem_filter.mpr ⟨(eqv.symm i).2, hvSi⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hSne] at this
      omega
    · intro i _
      have h3 := hBpriv_le3 (nxt i)
      have h4 := hle4 (S i) (Finset.mem_filter.mp (eqv.symm i).2).1
      dsimp only [T]; omega
    · intro v
      rw [filter_L2_eq]
      have hle9 := deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v
      by_cases h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
      · have hdv1 : d v = 1 := (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v h8).1
        have hhit := hhit_of_d1 v hdv1
        omega
      · omega
    · refine (Finset.card_le_card ?_).trans hV9_le2
      intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      rw [filter_L2_eq] at heq
      have hle9 := deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hne9
      have h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by omega
      have hdv1 : d v = 1 := (unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v h8).1
      have hhit := hhit_of_d1 v hdv1
      omega

/-- **Analytic Closure 4**: Every `H3` configuration with `|L_{≥3}| = 4` is `12`-colorable. -/
theorem close_m4_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  by_cases hex5 : ∃ B0 ∈ L, B0.card = 5
  · exact color_of_large_block_m4_b5_12 L hsize hlin hcov hm4 hw12 hex5
  · have hle4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
      have := hle5 b hb; by_contra hgt; exact hex5 ⟨b, hb, by omega⟩
    exact close_m4_le4_12 L hsize hlin hcov hle4 hm4 hw12

lemma card_L3_ge_6_of_not_five_col (L : Finset (Finset (Fin 12)))
    (hno5 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    6 ≤ (L.filter fun b => 3 ≤ b.card).card := by
  set L3 := L.filter fun b => 3 ≤ b.card
  by_contra hlt
  have hle5 : L3.card ≤ 5 := by omega
  let eqv : L3 ≃ Fin L3.card := Fintype.equivFinOfCardEq (Fintype.card_coe L3)
  let c5 : ↑L3 → Fin 5 := fun A => ⟨(eqv A).1, by have := (eqv A).2; omega⟩
  refine hno5 ⟨c5, fun A B hne _ heq => ?_⟩
  have hval : (c5 A).1 = (c5 B).1 := congrArg Fin.val heq
  dsimp only [c5] at hval
  exact hne (eqv.injective (Fin.ext hval))

end E19H3R1Analytic

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

open scoped Classical

/-- H1: `χ(L_{≥3}) = 4` full-support `n = 12` core with a `4`- or `5`-block and a `deg_{L_2} = 9`
vertex (`5 ≤ |L_{≥3}| ≤ 13`, `n_5 ≤ 2`, `36 ≤ L.card`, explicit proper `4`-coloring `c3` of
`L_{≥3}`, `¬ 3-colorable(L_{≥3})`, outside `Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `χ(L_{≥3}) = 5` full-support `b_max = 5` `n = 12` core (`∃ b ∈ L, b.card = 5`,
`n_5 ≤ 2`, `36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 11`, explicit proper `5`-coloring of `L_{≥3}`,
`¬ 4-colorable(L_{≥3})`, outside `Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, b.card = 5) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `χ(L_{≥3}) = 5` full-support `b_max = 4` `n = 12` core (`∀ b ∈ L, b.card ≤ 4`,
`∃ b ∈ L, b.card = 4`, `36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 13`, explicit proper `5`-coloring of
`L_{≥3}`, `¬ 4-colorable(L_{≥3})`, outside `Δ(G_2(M)) ≤ 3` and Peeled-Core Fournier). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 4) →
    (∃ b ∈ L, b.card = 4) →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `6 ≤ χ(L_{≥3})` full-support `b_max ∈ {4, 5}` `n = 12` core (`∃ b ∈ L, 4 ≤ b.card`,
`n_5 ≤ 2`, `36 ≤ L.card`, `6 ≤ |L_{≥3}| ≤ 13`, `¬ 5-colorable(L_{≥3})`, outside `Δ(G_2(M)) ≤ 3`
and Peeled-Core Fournier). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hle5 hex4 h36 hm4 hm13 hw12 hMpack
  by_cases h3col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h3col
    exact E19H3R1Analytic.close_chi_le_3_full_support_12 L hsize hlin hcov hw12 c3 hc3
  have hn5_le2 : (L.filter fun b => b.card = 5).card ≤ 2 := by
    by_contra hgt
    obtain ⟨M, hML, _, _, _, _, _, hnoFour⟩ := hMpack
    exact E19H3R1Analytic.close_n5_ge_3_12 L hsize hlin hcov h36 (by omega) M hML hnoFour
  by_cases hm4_eq : (L.filter fun b => 3 ≤ b.card).card = 4
  · exact E19H3R1Analytic.close_m4_12 L hsize hlin hcov hle5 hm4_eq hw12
  have hm5 : 5 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
  by_cases h4col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · by_cases hdeg8 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 8
    · obtain ⟨c3, hc3⟩ := h4col
      exact E19H3R1Analytic.close_chi4_no_deg9_full_support_12 L hsize hlin hcov hw12 hdeg8 c3 hc3
    · have hex9 : ∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9 := by
        push Not at hdeg8
        obtain ⟨v, hv⟩ := hdeg8
        have hle9 := E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v
        exact ⟨v, by omega⟩
      exact h1 L hsize hlin hcov hle5 hex4 hn5_le2 h36 hm5 hm13 hw12 hex9 h3col h4col hMpack
  by_cases h5col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · by_cases hex5 : ∃ b ∈ L, b.card = 5
    · have hm11 := E19H3R1Analytic.card_L3_le_11_of_has_five_12 L hsize hlin hcov h36 hex5
      exact h2 L hsize hlin hcov hle5 hex5 hn5_le2 h36 hm5 hm11 hw12 h4col h5col hMpack
    · have hle4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
        have := hle5 b hb; by_contra hgt; exact hex5 ⟨b, hb, by omega⟩
      have hex4_eq : ∃ b ∈ L, b.card = 4 := by
        obtain ⟨b, hbL, hb4⟩ := hex4
        exact ⟨b, hbL, by have := hle4 b hbL; omega⟩
      exact h3 L hsize hlin hcov hle4 hex4_eq h36 hm5 hm13 hw12 h4col h5col hMpack
  · have hm6 := E19H3R1Analytic.card_L3_ge_6_of_not_five_col L h5col
    exact h4 L hsize hlin hcov hle5 hex4 hn5_le2 h36 hm6 hm13 hw12 h5col hMpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
