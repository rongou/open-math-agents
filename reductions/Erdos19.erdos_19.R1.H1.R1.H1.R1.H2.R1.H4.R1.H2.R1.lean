import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
# Analytic + Small-Support Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1`

Reduces the `n = 12` high-block-count cone-vertex core
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2` (`36 ≤ |L|`, `4 ≤ |L_{≥3}| ≤ 15`,
`b_max ≤ 5`, `|⋃ L_{≥3}| ≤ 11`) by proving unconditionally inside `main`:

1. **All `2`-colorable `L_{≥3}` (`E19H2R1Analytic.color_of_two_colorable_cone_12`)**:
   - Powered by `E19Fournier.fournier_edge_coloring` (imported from `H4.R1`):
     - For a unique cone vertex (`|C| = 1`): absorbs one cone edge into a non-spanning color class
       (or splits one block into a 3rd color class when both classes span all 11 points of `W`),
       leaving tight set `⊆ {v₀}` acyclic.
     - For `≥ 2` cone vertices (`|C| ≥ 2`): decomposes a Hamiltonian path on the cone clique `C`
       into 2 edge-disjoint matchings absorbed into colors `0, 1`, hitting every interior cone twice
       and leaving tight set `⊆ {c_0, c_{|C|-1}}` of size `≤ 2` (acyclic).
2. **All `|⋃ L_{≥3}| ≤ 9` (`E19Cert12_w9.close_w9_12`)**:
   - Kernel-verified `Fin 12` Braun-tree certificate over all 374 isomorphism classes on `≤ 9` points
     with `b_max ≤ 5`, eliminating the `w ≤ 9` regime completely.
3. **All `|L_{≥3}| = 4`, `|⋃ L_{≥3}| = 11` (`E19H2R1Analytic.close_m4_w11_12`)**:
   - Powered by `E19Fournier.exists_matching_covering_of_deg_ge_card` and
     `E19Fournier.fournier_edge_coloring`:
     - Closes `χ(L_{≥3}) ≤ 2` via (1);
     - Closes `χ(L_{≥3}) = 3` via 1 cone-edge absorption in the pair color class plus 2 matching
       absorptions (`|T_i| + |b_i| ≤ 9`);
     - Closes `χ(L_{≥3}) = 4` (`K_4` on `11` points) via 4-color hit-schedule absorption
       (`|T_i| + |b_i| ≤ 8`) covering `v₀` four times and every private `3`- or `4`-block point.

Splits the surviving non-2-colorable `w ∈ {10, 11}` cone-vertex core into four disjoint, true
sub-leaves:
- `H1`: `|⋃ L_{≥3}| = 10` (`4 ≤ |L_{≥3}| ≤ 15`, `b_max ≤ 5`, `¬ 2-colorable(L_{≥3})`);
- `H2`: `|⋃ L_{≥3}| = 11`, `b_max = 5` (`5 ≤ |L_{≥3}| ≤ 13`, `¬ 2-colorable(L_{≥3})`);
- `H3`: `|⋃ L_{≥3}| = 11`, `b_max = 4` (`5 ≤ |L_{≥3}| ≤ 13`, `¬ 2-colorable(L_{≥3})`);
- `H4`: `|⋃ L_{≥3}| = 11`, `b_max ≤ 3` (`5 ≤ |L_{≥3}| ≤ 15`, `¬ 2-colorable(L_{≥3})`).
-/

section

namespace E19H2R1Analytic

open Finset
open scoped Classical

private lemma forest_of_card_le_two {n : ℕ} (E : Finset (Finset (Fin n)))
    (h2 : ∀ e ∈ E, e.card = 2)
    (S T : Finset (Fin n)) (hT : T.card ≤ 2) (hST : S ⊆ T) :
    ∀ B : Finset (Fin n), B ⊆ S → B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBS hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hB2 : B.card ≤ 2 := (Finset.card_le_card (hBS.trans hST)).trans hT
  have hsub : E.filter (fun e => x ∈ e ∧ e ⊆ B) ⊆ (B.erase x).image (fun y => ({x, y} : Finset (Fin n))) := by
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

/-- **Match-Absorb-Fournier on `Fin 12`**:
Given a proper `k`-coloring `c3` of `L_{≥3}` (`k ≤ 12`) and `k` matchings `N c` of 2-edges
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
  set L2 := L.filter fun e => e.card = 2
  set U := Finset.univ.biUnion N
  set E := L2 \ U
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hfilt_eq : ∀ v : Fin 12,
      E.filter (fun e => v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by
    intro v; ext e; simp only [E, L2, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hdegE : ∀ v : Fin 12, (E.filter fun e => v ∈ e).card ≤ 12 - k := by
    intro v; rw [hfilt_eq v]; have := hdeg v; omega
  have hforE : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v => (E.filter fun e => v ∈ e).card = 12 - k) →
      B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hvE := (Finset.mem_filter.mp (hB hv)).2
    rw [hfilt_eq v] at hvE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨c2, hc2⟩ := E19Fournier.fournier_edge_coloring E (12 - k) h2E hdegE hforE
  have hpick : ∀ e : Finset (Fin 12), e ∈ U → ∃ c : Fin k, e ∈ N c := fun e he => by
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he; exact ⟨c, hec⟩
  let col : L → Fin 12 := fun a =>
    if h3 : 3 ≤ a.1.card then
      ⟨(c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).1, by have := (c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).2; omega⟩
    else if hU : a.1 ∈ U then
      let c := (hpick a.1 hU).choose
      ⟨c.1, by have := c.2; omega⟩
    else
      have haE : a.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨a.2, by have := hsize a.1 a.2; omega⟩, hU⟩
      ⟨k + (c2 ⟨a.1, haE⟩).1, by have := (c2 ⟨a.1, haE⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · simp only [dif_pos hA3, dif_pos hB3] at hval
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hval)
  · by_cases hBU : B.1 ∈ U
    · simp only [dif_pos hA3, dif_neg hB3, dif_pos hBU] at hval
      have hce : c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ B.1 (hce ▸ (hpick B.1 hBU).choose_spec)
      obtain ⟨x, hx⟩ := hmeet
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    · simp only [dif_pos hA3, dif_neg hB3, dif_neg hBU] at hval
      have := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_pos hB3] at hval
      have hce : c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ = (hpick A.1 hAU).choose := Fin.ext hval.symm
      have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ A.1 (hce ▸ (hpick A.1 hAU).choose_spec)
      obtain ⟨x, hx⟩ := hmeet
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
    · simp only [dif_neg hA3, dif_neg hAU, dif_pos hB3] at hval
      have := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U <;> by_cases hBU : B.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_pos hBU] at hval
      have hce : (hpick A.1 hAU).choose = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNmatch (hpick A.1 hAU).choose A.1 (hpick A.1 hAU).choose_spec B.1
        (hce ▸ (hpick B.1 hBU).choose_spec) (fun h => hne (Subtype.ext h))
      obtain ⟨x, hx⟩ := hmeet
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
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
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext (by omega))

lemma pair_mem_L2_of_not_mem_support (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    (hcone : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id ∨
             v ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    ({u, v} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have he2 : e.card = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ e.card := by have := hsize e heL; omega
    have he3 : e ∈ L.filter (fun b => 3 ≤ b.card) := Finset.mem_filter.mpr ⟨heL, hge3⟩
    rcases hcone with hu | hv
    · exact hu (Finset.mem_biUnion.mpr ⟨e, he3, hue⟩)
    · exact hv (Finset.mem_biUnion.mpr ⟨e, he3, hve⟩)
  have hsub : ({u, v} : Finset (Fin 12)) ⊆ e := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq : e = {u, v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])).symm
  exact Finset.mem_filter.mpr ⟨heq ▸ heL, by rw [Finset.card_pair huv]⟩

lemma deg_L2_le_9_of_mem_support (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 12} (hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
  obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨haL, ha3⟩ := Finset.mem_filter.mp ha
  have hd := E19H4Analytic.deg2_add_two_L3_le_11 L L (Subset.refl _) hsize hlin hcov v
  have hpos : 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, ha3, hva⟩⟩
  omega

lemma deg_L2_le_11 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 11 := by
  have hd := E19H4Analytic.deg2_add_two_L3_le_11 L L (Subset.refl _) hsize hlin hcov v
  omega

/-- **Unconditional Closure of ALL `2`-Colorable `L_{≥3}` with a Cone Vertex on `Fin 12`**:
If `b_max ≤ 5`, `|⋃ L_{≥3}| ≤ 11`, and `L_{≥3}` admits a proper `2`-coloring, then `L` admits a
proper `12`-coloring. -/
theorem color_of_two_colorable_cone_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let C := Finset.univ \ W
  have hW_le11 : W.card ≤ 11 := hw11
  have hC_card : C.card + W.card = 12 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    simpa [C] using this
  have hC_pos : 1 ≤ C.card := by omega
  by_cases hC1 : C.card = 1
  · obtain ⟨v₀, hCeq⟩ := Finset.card_eq_one.mp hC1
    have hv₀C : v₀ ∈ C := hCeq ▸ Finset.mem_singleton_self v₀
    have hv₀W : v₀ ∉ W := (Finset.mem_sdiff.mp hv₀C).2
    have hW11 : W.card = 11 := by omega
    have hnot_v₀ : ∀ v : Fin 12, v ≠ v₀ → v ∈ W := by
      intro v hne; by_contra hvW
      have hvC : v ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩
      rw [hCeq, Finset.mem_singleton] at hvC; exact hne hvC
    let S0 : Finset (Fin 12) := (L3.attach.filter fun A => c3 A = 0).biUnion Subtype.val
    let S1 : Finset (Fin 12) := (L3.attach.filter fun A => c3 A = 1).biUnion Subtype.val
    by_cases h0 : ∃ x ∈ W, x ∉ S0
    · obtain ⟨x, hxW, hxS0⟩ := h0
      have hxv₀ : x ≠ v₀ := fun h => hv₀W (h ▸ hxW)
      have heL2 : ({v₀, x} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) :=
        pair_mem_L2_of_not_mem_support L hsize hcov hxv₀.symm (Or.inl hv₀W)
      let N : Fin 2 → Finset (Finset (Fin 12)) := fun i => if i = 0 then {{v₀, x}} else ∅
      have hUeq : Finset.univ.biUnion N = {{v₀, x}} := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, N, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi⟩
          split_ifs at hi with h
          · exact Finset.mem_singleton.mp hi
          · simp at hi
        · rintro rfl; exact ⟨0, by simp⟩
      refine color_of_match_absorb_fournier_12 L hsize 2 (by omega) c3 N hc3 ?_ ?_ ?_ ?_
      · intro i e₁ h1 e₂ h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · simp at h1
      · intro A e he; dsimp only [N] at he; split_ifs at he with hA0
        · rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
          intro z hz hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hv₀W (Finset.mem_biUnion.mpr ⟨A.1, A.2, hA⟩)
          · exact hxS0 (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA0⟩, hA⟩)
        · simp at he
      · intro v; rw [hUeq]
        by_cases hvv : v = v₀
        · rcases hvv.symm with rfl
          have hmem : ({v₀, x} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2 ∧ v₀ ∈ e) := by
            have := Finset.mem_filter.mp heL2
            exact Finset.mem_filter.mpr ⟨this.1, this.2, by simp⟩
          have hsd : ((L.filter fun e => e.card = 2 ∧ v₀ ∈ e) \ {{v₀, x}}).card =
              (L.filter fun e => e.card = 2 ∧ v₀ ∈ e).card - 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem]
          have h11 := deg_L2_le_11 L hsize hlin hcov v₀
          omega
        · have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov (hnot_v₀ v hvv)
          have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}}))
          omega
      · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _ {v₀} (by simp)
        intro v hv
        have heq := (Finset.mem_filter.mp hv).2
        rw [hUeq] at heq
        by_contra hne
        have hvv : v ≠ v₀ := fun h => hne (Finset.mem_singleton.mpr h)
        have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov (hnot_v₀ v hvv)
        have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}}))
        omega
    · by_cases h1 : ∃ x ∈ W, x ∉ S1
      · obtain ⟨x, hxW, hxS1⟩ := h1
        have hxv₀ : x ≠ v₀ := fun h => hv₀W (h ▸ hxW)
        have heL2 : ({v₀, x} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) :=
          pair_mem_L2_of_not_mem_support L hsize hcov hxv₀.symm (Or.inl hv₀W)
        let N : Fin 2 → Finset (Finset (Fin 12)) := fun i => if i = 1 then {{v₀, x}} else ∅
        have hUeq : Finset.univ.biUnion N = {{v₀, x}} := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, N, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi⟩
            split_ifs at hi with h
            · exact Finset.mem_singleton.mp hi
            · simp at hi
          · rintro rfl; exact ⟨1, by simp⟩
        refine color_of_match_absorb_fournier_12 L hsize 2 (by omega) c3 N hc3 ?_ ?_ ?_ ?_
        · intro i e₁ h1 e₂ h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact (hne rfl).elim
          · simp at h1
        · intro A e he; dsimp only [N] at he; split_ifs at he with hA1
          · rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
            intro z hz hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hv₀W (Finset.mem_biUnion.mpr ⟨A.1, A.2, hA⟩)
            · exact hxS1 (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA1⟩, hA⟩)
          · simp at he
        · intro v; rw [hUeq]
          by_cases hvv : v = v₀
          · rcases hvv.symm with rfl
            have hmem : ({v₀, x} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2 ∧ v₀ ∈ e) := by
              have := Finset.mem_filter.mp heL2
              exact Finset.mem_filter.mpr ⟨this.1, this.2, by simp⟩
            have hsd : ((L.filter fun e => e.card = 2 ∧ v₀ ∈ e) \ {{v₀, x}}).card =
                (L.filter fun e => e.card = 2 ∧ v₀ ∈ e).card - 1 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem]
            have h11 := deg_L2_le_11 L hsize hlin hcov v₀
            omega
          · have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov (hnot_v₀ v hvv)
            have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}}))
            omega
        · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _ {v₀} (by simp)
          intro v hv
          have heq := (Finset.mem_filter.mp hv).2
          rw [hUeq] at heq
          by_contra hne
          have hvv : v ≠ v₀ := fun h => hne (Finset.mem_singleton.mpr h)
          have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov (hnot_v₀ v hvv)
          have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}}))
          omega
      · push Not at h0 h1
        have hdegW7 : ∀ v ∈ W, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7 := by
          intro v hvW
          obtain ⟨A0, hA0, hvA0⟩ := Finset.mem_biUnion.mp (h0 v hvW)
          obtain ⟨A1, hA1, hvA1⟩ := Finset.mem_biUnion.mp (h1 v hvW)
          have hA0c : c3 A0 = 0 := (Finset.mem_filter.mp hA0).2
          have hA1c : c3 A1 = 1 := (Finset.mem_filter.mp hA1).2
          have hneA : A0.1 ≠ A1.1 := fun h => by
            have hsub : A0 = A1 := Subtype.ext h
            rw [hsub, hA1c] at hA0c; exact absurd hA0c (by decide)
          have hpair : ({A0.1, A1.1} : Finset (Finset (Fin 12))) ⊆ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) := by
            intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · have := Finset.mem_filter.mp A0.2; exact Finset.mem_filter.mpr ⟨this.1, this.2, hvA0⟩
            · have := Finset.mem_filter.mp A1.2; exact Finset.mem_filter.mpr ⟨this.1, this.2, hvA1⟩
          have h2 : 2 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
            (Finset.card_pair hneA).symm ▸ Finset.card_le_card hpair
          have hd := E19H4Analytic.deg2_add_two_L3_le_11 L L (Subset.refl _) hsize hlin hcov v
          omega
        obtain ⟨w0, hw0W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        obtain ⟨B0, hB0f, _⟩ := Finset.mem_biUnion.mp (h0 w0 hw0W)
        have hB0c : c3 B0 = 0 := (Finset.mem_filter.mp hB0f).2
        have hB03 : 3 ≤ B0.1.card := (Finset.mem_filter.mp B0.2).2
        have hB05 : B0.1.card ≤ 5 := hle5 B0.1 (Finset.mem_filter.mp B0.2).1
        obtain ⟨x, hxB0⟩ := Finset.card_pos.mp (by omega : 0 < B0.1.card)
        have hxW : x ∈ W := Finset.mem_biUnion.mpr ⟨B0.1, B0.2, hxB0⟩
        have hWB0_pos : 0 < (W \ B0.1).card := by
          have := Finset.card_sdiff_add_card_inter W B0.1
          have hle : (W ∩ B0.1).card ≤ B0.1.card := Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hyWB0⟩ := Finset.card_pos.mp hWB0_pos
        have hyW : y ∈ W := (Finset.mem_sdiff.mp hyWB0).1
        have hyB0 : y ∉ B0.1 := (Finset.mem_sdiff.mp hyWB0).2
        have hxy : x ≠ y := fun h => hyB0 (h ▸ hxB0)
        have hxv₀ : x ≠ v₀ := fun h => hv₀W (h ▸ hxW)
        have hyv₀ : y ≠ v₀ := fun h => hv₀W (h ▸ hyW)
        have he1 : ({v₀, x} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) :=
          pair_mem_L2_of_not_mem_support L hsize hcov hxv₀.symm (Or.inl hv₀W)
        have he2 : ({v₀, y} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) :=
          pair_mem_L2_of_not_mem_support L hsize hcov hyv₀.symm (Or.inl hv₀W)
        have he12_ne : ({v₀, x} : Finset (Fin 12)) ≠ {v₀, y} := by
          intro h
          have hx_in : x ∈ ({v₀, y} : Finset (Fin 12)) := h ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with rfl | rfl
          · exact hxv₀ rfl
          · exact hxy rfl
        let c3' : L3 → Fin 3 := fun A => if A = B0 then 2 else ⟨(c3 A).1, by have := (c3 A).2; omega⟩
        let N : Fin 3 → Finset (Finset (Fin 12)) := fun i =>
          if i = 0 then {{v₀, x}} else if i = 2 then {{v₀, y}} else ∅
        have hUeq : Finset.univ.biUnion N = {{v₀, x}, {v₀, y}} := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, N, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
            · exact Or.inl hi
            · exact Or.inr hi
          · rintro (rfl | rfl)
            · exact ⟨0, by simp⟩
            · exact ⟨2, by simp⟩
        refine color_of_match_absorb_fournier_12 L hsize 3 (by omega) c3' N ?_ ?_ ?_ ?_ ?_
        · intro A B hne hmeet heq
          dsimp only [c3'] at heq
          by_cases hAB0 : A = B0 <;> by_cases hBB0 : B = B0
          · exact hne (hAB0.trans hBB0.symm)
          · rw [if_pos hAB0, if_neg hBB0] at heq
            have hv := congrArg Fin.val heq; have := (c3 B).2; simp at hv; omega
          · rw [if_neg hAB0, if_pos hBB0] at heq
            have hv := congrArg Fin.val heq; have := (c3 A).2; simp at hv; omega
          · rw [if_neg hAB0, if_neg hBB0] at heq
            exact hc3 A B hne hmeet (Fin.ext (Fin.mk.inj heq))
        · intro i e₁ h1 e₂ h2 hne; dsimp only [N] at h1 h2; fin_cases i <;> simp at h1 h2
          · exact (hne (h1.trans h2.symm)).elim
          · exact (hne (h1.trans h2.symm)).elim
        · intro A e he; dsimp only [c3', N] at he
          by_cases hAB0 : A = B0
          · subst hAB0; simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, Finset.mem_singleton] at he
            subst he; rw [Finset.disjoint_right]; intro z hz hA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hv₀W (Finset.mem_biUnion.mpr ⟨A.1, A.2, hA⟩)
            · exact hyB0 hA
          · rw [if_neg hAB0] at he
            have hne2 : (⟨(c3 A).1, by have := (c3 A).2; omega⟩ : Fin 3) ≠ 2 := fun h => by
              have hv : (c3 A).1 = 2 := congrArg Fin.val h
              have := (c3 A).2; omega
            rw [if_neg hne2] at he
            split_ifs at he with hA0
            · rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
              intro z hz hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hzv | hzx
              · exact hv₀W (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzv ▸ hA⟩)
              · have hv0 : (c3 A).1 = 0 := congrArg Fin.val hA0
                have hcA0 : c3 A = 0 := Fin.ext hv0
                exact hc3 A B0 hAB0 ⟨x, Finset.mem_inter.mpr ⟨hzx ▸ hA, hxB0⟩⟩ (hcA0.trans hB0c.symm)
            · simp at he
        · intro v; rw [hUeq]
          by_cases hvv : v = v₀
          · rcases hvv.symm with rfl
            have hsub : ({{v₀, x}, {v₀, y}} : Finset (Finset (Fin 12))) ⊆
                L.filter (fun e => e.card = 2 ∧ v₀ ∈ e) := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · have := Finset.mem_filter.mp he1; exact Finset.mem_filter.mpr ⟨this.1, this.2, by simp⟩
              · have := Finset.mem_filter.mp he2; exact Finset.mem_filter.mpr ⟨this.1, this.2, by simp⟩
            have hsd := Finset.card_sdiff_of_subset hsub
            rw [Finset.card_pair he12_ne] at hsd
            have h11 := deg_L2_le_11 L hsize hlin hcov v₀
            omega
          · have h7 := hdegW7 v (hnot_v₀ v hvv)
            have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}, {v₀, y}}))
            omega
        · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _ {v₀} (by simp)
          intro v hv
          have heq := (Finset.mem_filter.mp hv).2
          rw [hUeq] at heq
          by_contra hne
          have hvv : v ≠ v₀ := fun h => hne (Finset.mem_singleton.mpr h)
          have h7 := hdegW7 v (hnot_v₀ v hvv)
          have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := {{v₀, x}, {v₀, y}}))
          omega
  · have hC2 : 2 ≤ C.card := by omega
    let m := C.card
    let eC : Fin m ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let pEdge : (j : Fin m) → j.1 + 1 < m → Finset (Fin 12) :=
      fun j hj => {(eC j).1, (eC ⟨j.1 + 1, hj⟩).1}
    have hpEdge_ne : ∀ (j : Fin m) (hj : j.1 + 1 < m), (eC j).1 ≠ (eC ⟨j.1 + 1, hj⟩).1 := by
      intro j hj h
      have := eC.injective (Subtype.ext h)
      have := congrArg Fin.val this; dsimp at this; omega
    let idx0 : Finset (Fin m) := Finset.univ.filter fun j => j.1 % 2 = 0 ∧ j.1 + 1 < m
    let idx1 : Finset (Fin m) := Finset.univ.filter fun j => j.1 % 2 = 1 ∧ j.1 + 1 < m
    let N0 : Finset (Finset (Fin 12)) :=
      idx0.attach.image fun j => pEdge j.1 (Finset.mem_filter.mp j.2).2.2
    let N1 : Finset (Finset (Fin 12)) :=
      idx1.attach.image fun j => pEdge j.1 (Finset.mem_filter.mp j.2).2.2
    let N : Fin 2 → Finset (Finset (Fin 12)) := fun i => if i = 0 then N0 else N1
    have hpEdge_mem_L2 : ∀ (j : Fin m) (hj : j.1 + 1 < m),
        pEdge j hj ∈ L.filter (fun e => e.card = 2) := fun j hj =>
      pair_mem_L2_of_not_mem_support L hsize hcov (hpEdge_ne j hj)
        (Or.inl (Finset.mem_sdiff.mp (eC j).2).2)
    have hpEdge_sub_C : ∀ (j : Fin m) (hj : j.1 + 1 < m), pEdge j hj ⊆ C := by
      intro j hj z hz; simp only [pEdge, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (eC j).2
      · exact (eC ⟨j.1 + 1, hj⟩).2
    have hdisj_same : ∀ {j₁ j₂ : Fin m} (h₁ : j₁.1 + 1 < m) (h₂ : j₂.1 + 1 < m),
        j₁.1 % 2 = j₂.1 % 2 → j₁ ≠ j₂ → Disjoint (pEdge j₁ h₁) (pEdge j₂ h₂) := by
      intro j₁ j₂ h₁ h₂ hmod hne
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [pEdge, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · have := congrArg Fin.val (eC.injective (Subtype.ext h)); omega
      · have := congrArg Fin.val (eC.injective (Subtype.ext h)); dsimp at this; omega
      · have := congrArg Fin.val (eC.injective (Subtype.ext h)); dsimp at this; omega
      · have := congrArg Fin.val (eC.injective (Subtype.ext h)); dsimp at this; omega
    have hne_cross : ∀ {j₁ j₂ : Fin m} (h₁ : j₁.1 + 1 < m) (h₂ : j₂.1 + 1 < m),
        j₁.1 % 2 ≠ j₂.1 % 2 → pEdge j₁ h₁ ≠ pEdge j₂ h₂ := by
      intro j₁ j₂ h₁ h₂ hmod heq
      have h1 : (eC j₁).1 ∈ pEdge j₂ h₂ := heq ▸ by simp [pEdge]
      have h2 : (eC ⟨j₁.1 + 1, h₁⟩).1 ∈ pEdge j₂ h₂ := heq ▸ by simp [pEdge]
      simp only [pEdge, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · have := congrArg Fin.val (eC.injective (Subtype.ext h1a)); omega
      · have := congrArg Fin.val (eC.injective (Subtype.ext h1a)); omega
      · have h1v := congrArg Fin.val (eC.injective (Subtype.ext h1b))
        have h2v := congrArg Fin.val (eC.injective (Subtype.ext h2a))
        dsimp at h1v h2v; omega
      · have h1v := congrArg Fin.val (eC.injective (Subtype.ext h1b))
        have h2v := congrArg Fin.val (eC.injective (Subtype.ext h2b))
        dsimp at h1v h2v; omega
    have hpEdge_mem_U : ∀ (j : Fin m) (hj : j.1 + 1 < m), pEdge j hj ∈ Finset.univ.biUnion N := by
      intro j hj
      by_cases hpar : j.1 % 2 = 0
      · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
        simp only [N, ↓reduceIte, N0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar, hj⟩, rfl⟩
      · have hpar1 : j.1 % 2 = 1 := by omega
        refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
        simp only [N, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, N1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar1, hj⟩, rfl⟩
    let cFirst : Fin 12 := (eC ⟨0, by omega⟩).1
    let cLast : Fin 12 := (eC ⟨m - 1, by omega⟩).1
    refine color_of_match_absorb_fournier_12 L hsize 2 (by omega) c3 N hc3 ?_ ?_ ?_ ?_
    · intro i e₁ h1 e₂ h2 hne
      fin_cases i
      · change e₁ ∈ N0 at h1; change e₂ ∈ N0 at h2
        obtain ⟨j₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, he₂⟩ := Finset.mem_image.mp h2
        rw [← he₁, ← he₂] at hne ⊢
        exact hdisj_same _ _ ((Finset.mem_filter.mp j₁.2).2.1.trans (Finset.mem_filter.mp j₂.2).2.1.symm)
          (fun h => hne (by have hj : j₁ = j₂ := Subtype.ext h; subst hj; rfl))
      · change e₁ ∈ N1 at h1; change e₂ ∈ N1 at h2
        obtain ⟨j₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, he₂⟩ := Finset.mem_image.mp h2
        rw [← he₁, ← he₂] at hne ⊢
        exact hdisj_same _ _ ((Finset.mem_filter.mp j₁.2).2.1.trans (Finset.mem_filter.mp j₂.2).2.1.symm)
          (fun h => hne (by have hj : j₁ = j₂ := Subtype.ext h; subst hj; rfl))
    · intro A e he
      have heC : e ⊆ C := by
        dsimp only [N] at he; split_ifs at he
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hpEdge_sub_C j.1 _
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hpEdge_sub_C j.1 _
      rw [Finset.disjoint_right]; intro z hz hA
      exact (Finset.mem_sdiff.mp (heC hz)).2 (Finset.mem_biUnion.mpr ⟨A.1, A.2, hA⟩)
    · intro v
      by_cases hvC : v ∈ C
      · let j : Fin m := eC.symm ⟨v, hvC⟩
        have hv_eq : (eC j).1 = v := congrArg Subtype.val (eC.apply_symm_apply ⟨v, hvC⟩)
        by_cases hj0 : j.1 = 0
        · have hjlt : j.1 + 1 < m := by omega
          have hmem : pEdge j hjlt ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
            have h2 := Finset.mem_filter.mp (hpEdge_mem_L2 j hjlt)
            exact Finset.mem_filter.mpr ⟨h2.1, h2.2, by simp [pEdge, hv_eq]⟩
          have hmemU := hpEdge_mem_U j hjlt
          have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).erase (pEdge j hjlt)).card :=
            Finset.card_le_card fun e he => by
              obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
              exact Finset.mem_erase.mpr ⟨fun h => he2 (h ▸ hmemU), he1⟩
          rw [Finset.card_erase_of_mem hmem] at hle
          have h11 := deg_L2_le_11 L hsize hlin hcov v
          omega
        · let jprev : Fin m := ⟨j.1 - 1, by omega⟩
          have hjplt : jprev.1 + 1 < m := by dsimp [jprev]; omega
          have hjp_eq : (⟨jprev.1 + 1, hjplt⟩ : Fin m) = j := Fin.ext (by dsimp [jprev]; omega)
          have hmem : pEdge jprev hjplt ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
            have h2 := Finset.mem_filter.mp (hpEdge_mem_L2 jprev hjplt)
            exact Finset.mem_filter.mpr ⟨h2.1, h2.2, by simp [pEdge, hjp_eq, hv_eq]⟩
          have hmemU := hpEdge_mem_U jprev hjplt
          have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).erase (pEdge jprev hjplt)).card :=
            Finset.card_le_card fun e he => by
              obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
              exact Finset.mem_erase.mpr ⟨fun h => he2 (h ▸ hmemU), he1⟩
          rw [Finset.card_erase_of_mem hmem] at hle
          have h11 := deg_L2_le_11 L hsize hlin hcov v
          omega
      · have hvW : v ∈ W := by by_contra hvW; exact hvC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩)
        have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov hvW
        have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
        omega
    · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _
        {cFirst, cLast} ((Finset.card_insert_le _ _).trans (by simp))
      intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      by_cases hvC : v ∈ C
      · let j : Fin m := eC.symm ⟨v, hvC⟩
        have hv_eq : (eC j).1 = v := congrArg Subtype.val (eC.apply_symm_apply ⟨v, hvC⟩)
        by_cases hj0 : j.1 = 0
        · have : v = cFirst := by
            have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [← hv_eq, hj_eq]
          simp [this]
        · by_cases hjlast : j.1 + 1 = m
          · have : v = cLast := by
              have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by change j.1 = m - 1; omega)
              rw [← hv_eq, hj_eq]
            simp [this]
          · exfalso
            have hjlt : j.1 + 1 < m := by have := j.2; omega
            let jprev : Fin m := ⟨j.1 - 1, by omega⟩
            have hjplt : jprev.1 + 1 < m := by dsimp [jprev]; omega
            have hjp_eq : (⟨jprev.1 + 1, hjplt⟩ : Fin m) = j := Fin.ext (by dsimp [jprev]; omega)
            have hmem1 : pEdge jprev hjplt ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
              have h2 := Finset.mem_filter.mp (hpEdge_mem_L2 jprev hjplt)
              exact Finset.mem_filter.mpr ⟨h2.1, h2.2, by simp [pEdge, hjp_eq, hv_eq]⟩
            have hmem2 : pEdge j hjlt ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
              have h2 := Finset.mem_filter.mp (hpEdge_mem_L2 j hjlt)
              exact Finset.mem_filter.mpr ⟨h2.1, h2.2, by simp [pEdge, hv_eq]⟩
            have hne12 : pEdge jprev hjplt ≠ pEdge j hjlt :=
              hne_cross hjplt hjlt (by dsimp [jprev]; omega)
            have hsub : ({pEdge jprev hjplt, pEdge j hjlt} : Finset (Finset (Fin 12))) ⊆
                (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hmem1, hpEdge_mem_U jprev hjplt⟩
              · exact Finset.mem_inter.mpr ⟨hmem2, hpEdge_mem_U j hjlt⟩
            have h2i : 2 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card :=
              le_trans (Finset.card_pair hne12).ge (Finset.card_le_card hsub)
            have hsd := Finset.card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
            have h11 := deg_L2_le_11 L hsize hlin hcov v
            have h_eq' : 2 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12 := heq
            exact absurd h_eq' (by
              generalize ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = a at hsd ⊢
              generalize ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = b at hsd h2i
              generalize (L.filter fun e => e.card = 2 ∧ v ∈ e).card = c at hsd h11
              omega)
      · exfalso
        have hvW : v ∈ W := by by_contra hvW; exact hvC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩)
        have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov hvW
        have hle := Finset.card_le_card (Finset.sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
        omega

private lemma deg_sdiff_matching {n : ℕ} (E M : Finset (Finset (Fin n)))
    (hML : M ⊆ E) (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin n) :
    ((E \ M).filter fun e => v ∈ e).card =
      (E.filter fun e => v ∈ e).card - if ∃ e ∈ M, v ∈ e then 1 else 0 := by
  have hsub : M.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
    Finset.filter_subset_filter _ hML
  have heq : (E \ M).filter (fun e => v ∈ e) = (E.filter fun e => v ∈ e) \ (M.filter fun e => v ∈ e) := by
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
      (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪ S.image (fun w => ({v, w} : Finset (Fin n))) := by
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
      ≤ ((E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S) ∪ S.image (fun w => ({v, w} : Finset (Fin n)))).card :=
        Finset.card_le_card hsub
    _ ≤ (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S).card + (S.image (fun w => ({v, w} : Finset (Fin n)))).card :=
        Finset.card_union_le _ _
    _ ≤ (E.filter fun e => v ∈ e ∧ e ⊆ Finset.univ \ S).card + S.card :=
        Nat.add_le_add_left Finset.card_image_le _

/-- **Hit-Schedule Theorem on `Fin 12` (powered by `exists_matching_covering_of_deg_ge_card` +
`fournier_edge_coloring`)**: given a proper `k`-coloring of `L_{≥3}` (`k ≤ 11`), supports `S i`,
and target sets `T i ⊆ univ \ S i` with `|T i| + |S i| ≤ 12 - k`, if removing `1` edge per hit
drops every vertex to `≤ 12 - k` with at most `2` tight vertices, then `L` is `12`-colorable. -/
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
      have hbi : (Finset.univ : Finset (Fin k)).biUnion (fun _ => (∅ : Finset (Finset (Fin 12)))) = ∅ := by ext e; simp
      have hfilt : (Finset.univ.filter fun i : Fin k => i.1 < 0 ∧ v ∈ T i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; rintro ⟨h, _⟩; omega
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
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hT_disj i0) (Finset.mem_filter.mp hv).1⟩
      have hT0_deg : ∀ v ∈ T0, T0.card ≤ (Ecur.filter fun e => v ∈ e ∧ e ⊆ U0).card := by
        intro v hv
        have hvC : C ≤ (Ecur.filter fun e => v ∈ e).card := (Finset.mem_filter.mp hv).2
        have hvNotS : v ∉ S i0 := (Finset.mem_sdiff.mp (hT0_sub hv)).2
        have hind := deg_induced_add_s_ge Ecur h2cur (S i0) v hvNotS
        have hTle : T0.card ≤ (T i0).card := Finset.card_le_card (Finset.filter_subset _ _)
        have hcap := hT_cap i0 ⟨v, (Finset.mem_filter.mp hv).1⟩
        change (T i0).card + (S i0).card ≤ C at hcap
        change (Ecur.filter fun e => v ∈ e).card ≤ (Ecur.filter fun e => v ∈ e ∧ e ⊆ U0).card + (S i0).card at hind
        omega
      obtain ⟨Mi0, hMi0_E, hMi0_U, hMi0_disj, hMi0_cov⟩ :=
        E19Fournier.exists_matching_covering_of_deg_ge_card Ecur h2cur T0.card U0 T0 rfl hT0_sub hT0_deg
      let M' : Fin k → Finset (Finset (Fin 12)) := fun i => if i = i0 then Mi0 else M i
      have hMi0_disj_prev : ∀ j : Fin k, j ≠ i0 → Disjoint Mi0 (M j) := by
        intro j hne; rw [Finset.disjoint_left]; intro e heM hej
        exact (Finset.mem_sdiff.mp (hMi0_E heM)).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hej⟩)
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
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro h; dsimp [i0] at h; omega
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
    change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at hub
    omega
  · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _
      (Finset.univ.filter fun v : Fin 12 =>
        (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card = C)
      htop_le2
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
    change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin k => v ∈ T i).card ≤ C at hub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma exists_subset_of_card {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) (hm : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m :=
  Finset.exists_subset_card_eq hm

/-- **Unconditional Closure of `|L_{≥3}| = 4`, `|⋃ L_{≥3}| = 11`, `b_max ≤ 5` on `Fin 12`**:
Closes every `4`-block full-`W` cone space (`b_max ∈ {3, 4, 5}`) via `color_of_two_colorable_cone_12`
(`χ ≤ 2`), explicit 1-cone-edge + 2-step matching absorption (`χ = 3`), and 4-color hit-schedule
absorption (`χ = 4`, `K_4`). -/
theorem close_m4_w11_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let W := L3.biUnion id
  have hm4' : L3.card = 4 := hm4
  have hw11' : W.card = 11 := hw11
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hC1 : (Finset.univ \ W).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [Finset.card_univ, Fintype.card_fin] at this
    change (Finset.univ \ W).card + W.card = 12 at this
    omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hC1
  have hv₀W : v₀ ∉ W := (Finset.mem_sdiff.mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)).2
  have hnot_v₀ : ∀ v : Fin 12, v ≠ v₀ → v ∈ W := by
    intro v hne; by_contra hvW
    have hvC : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩
    rw [hv₀_eq, Finset.mem_singleton] at hvC; exact hne hvC
  by_cases h2col : ∃ c3 : L3 → Fin 2, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h2col
    exact color_of_two_colorable_cone_12 L hsize hlin hcov hle5 (by omega) c3 hc3
  have hdeg_L2_eq : ∀ v : Fin 12,
      (L2.filter fun e => v ∈ e).card + ∑ a ∈ L3.filter (fun b => v ∈ b), (a.card - 1) = 11 := by
    intro v
    have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
    have h1 : L2.filter (fun e => v ∈ e) = L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      ext e; simp [L2, and_assoc]
    have h2 : L3.filter (fun b => v ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) := by
      ext b; simp [L3, and_assoc]
    rw [h1, h2]; exact h
  by_cases hdisj_ex : ∃ b0 ∈ L3, ∃ b1 ∈ L3, b0 ≠ b1 ∧ Disjoint b0 b1
  · obtain ⟨b0, hb0, b1, hb1, hb01_ne, hb01_disj⟩ := hdisj_ex
    have hrest_card : ((L3.erase b0).erase b1).card = 2 := by
      have hb1_in : b1 ∈ L3.erase b0 := Finset.mem_erase.mpr ⟨hb01_ne.symm, hb1⟩
      rw [Finset.card_erase_of_mem hb1_in, Finset.card_erase_of_mem hb0, hm4']
    obtain ⟨b2, b3, hb23_ne, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
    have hb2_mem : b2 ∈ (L3.erase b0).erase b1 := hrest_eq ▸ by simp
    have hb3_mem : b3 ∈ (L3.erase b0).erase b1 := hrest_eq ▸ by simp
    have hb2 : b2 ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2_mem)
    have hb3 : b3 ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3_mem)
    have hb2_ne1 : b2 ≠ b1 := (Finset.mem_erase.mp hb2_mem).1
    have hb2_ne0 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2_mem)).1
    have hb3_ne1 : b3 ≠ b1 := (Finset.mem_erase.mp hb3_mem).1
    have hb3_ne0 : b3 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3_mem)).1
    have hL3_eq : L3 = {b0, b1, b2, b3} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = b0
        · exact Or.inl hx0
        by_cases hx1 : x = b1
        · exact Or.inr (Or.inl hx1)
        have hxr : x ∈ (L3.erase b0).erase b1 :=
          Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩
        rw [hrest_eq, Finset.mem_insert, Finset.mem_singleton] at hxr
        rcases hxr with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    have hle5_3 : ∀ b ∈ L3, b.card ≤ 5 := fun b hb => hle5 b (Finset.mem_filter.mp hb).1
    have hge3_3 : ∀ b ∈ L3, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
    let col3 : L3 → Fin 3 := fun A => if A.1 = b2 then 1 else if A.1 = b3 then 2 else 0
    have hcol3 : ∀ A B : L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col3 A ≠ col3 B := by
      intro A B hne hmeet
      have hA : A.1 = b0 ∨ A.1 = b1 ∨ A.1 = b2 ∨ A.1 = b3 := by
        have hAm := (Finset.ext_iff.mp hL3_eq A.1).mp A.2; simpa using hAm
      have hB : B.1 = b0 ∨ B.1 = b1 ∨ B.1 = b2 ∨ B.1 = b3 := by
        have hBm := (Finset.ext_iff.mp hL3_eq B.1).mp B.2; simpa using hBm
      have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
      rcases hA with hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;>
        simp only [col3, hA, hB, hb2_ne0.symm, hb2_ne1.symm, hb3_ne0.symm, hb3_ne1.symm,
          hb23_ne.symm, ↓reduceIte, ne_eq]
      · exact (hne1 (hA.trans hB.symm)).elim
      · obtain ⟨x, hx⟩ := hmeet
        exact (Finset.disjoint_left.mp hb01_disj (hA ▸ (Finset.mem_inter.mp hx).1) (hB ▸ (Finset.mem_inter.mp hx).2)).elim
      · decide
      · decide
      · obtain ⟨x, hx⟩ := hmeet
        exact (Finset.disjoint_left.mp hb01_disj.symm (hA ▸ (Finset.mem_inter.mp hx).1) (hB ▸ (Finset.mem_inter.mp hx).2)).elim
      · exact (hne1 (hA.trans hB.symm)).elim
      · decide
      · decide
      · decide
      · decide
      · exact (hne1 (hA.trans hB.symm)).elim
      · decide
      · decide
      · decide
      · decide
      · exact (hne1 (hA.trans hB.symm)).elim
    have h01_le10 : (b0 ∪ b1).card ≤ 10 :=
      (Finset.card_union_le b0 b1).trans (by have := hle5_3 b0 hb0; have := hle5_3 b1 hb1; omega)
    have hW01_pos : 0 < (W \ (b0 ∪ b1)).card := by
      have := Finset.card_sdiff_add_card_inter W (b0 ∪ b1)
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := W) (s₂ := b0 ∪ b1))
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hW01_pos
    have hx0W : x0 ∈ W := (Finset.mem_sdiff.mp hx0).1
    have hx0_not01 : x0 ∉ b0 ∪ b1 := (Finset.mem_sdiff.mp hx0).2
    have hx0_ne : x0 ≠ v₀ := fun h => hv₀W (h ▸ hx0W)
    have he0_L2 : ({v₀, x0} : Finset (Fin 12)) ∈ L2 :=
      pair_mem_L2_of_not_mem_support L hsize hcov hx0_ne.symm (Or.inl hv₀W)
    let N0 : Finset (Finset (Fin 12)) := {{v₀, x0}}
    let E1 := L2 \ N0
    have h2E1 : ∀ e ∈ E1, e.card = 2 := fun e he => h2L2 e (Finset.mem_sdiff.mp he).1
    have hE1_deg : ∀ v : Fin 12, (E1.filter fun e => v ∈ e).card =
        (L2.filter fun e => v ∈ e).card - if v = v₀ ∨ v = x0 then 1 else 0 := by
      intro v
      have h1 := deg_sdiff_matching L2 N0 (Finset.singleton_subset_iff.mpr he0_L2)
        (fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim) v
      rw [h1]; congr 1
      have hiff : (∃ e ∈ N0, v ∈ e) ↔ v = v₀ ∨ v = x0 := by simp [N0]
      simp [hiff]
    let D9 : Finset (Fin 12) := W.filter fun v => (L2.filter fun e => v ∈ e).card = 9
    have hD9_unique : ∀ v ∈ D9, ∃! b ∈ L3, v ∈ b := by
      intro v hv
      have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
      have hv9 : (L2.filter fun e => v ∈ e).card = 9 := (Finset.mem_filter.mp hv).2
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hvW
      refine ⟨b, ⟨hb, hvb⟩, fun b' ⟨hb', hvb'⟩ => ?_⟩
      by_contra hne
      have hpair : ({b, b'} : Finset (Finset (Fin 12))) ⊆ L3.filter (fun a => v ∈ a) := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have hsum : 4 ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) := by
        calc 4 = (2 : ℕ) + 2 := rfl
          _ ≤ (b.card - 1) + (b'.card - 1) := by have := hge3_3 b hb; have := hge3_3 b' hb'; omega
          _ = ∑ a ∈ ({b, b'} : Finset (Finset (Fin 12))), (a.card - 1) := by rw [Finset.sum_pair (Ne.symm hne)]
          _ ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
      have heq := hdeg_L2_eq v; omega
    have hD9_size3 : ∀ v ∈ D9, ∀ b ∈ L3, v ∈ b → b.card = 3 := by
      intro v hv b hb hvb
      have hv9 : (L2.filter fun e => v ∈ e).card = 9 := (Finset.mem_filter.mp hv).2
      have hle : b.card - 1 ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) :=
        Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hb, hvb⟩)
      have heq := hdeg_L2_eq v; have h3 := hge3_3 b hb; omega
    let D9_2 := D9.filter fun v => v ∈ b2
    let D9_3 := D9.filter fun v => v ∈ b3
    let D9_0 := D9.filter fun v => v ∉ b2 ∧ v ∉ b3
    have hD9_2_card : D9_2.card ≤ if b2.card = 3 then 3 else 0 := by
      split_ifs with h
      · exact (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2).trans (by omega)
      · apply Nat.le_of_eq; rw [Finset.card_eq_zero]; ext v
        simp only [D9_2, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hv, hvb2⟩; exact h (hD9_size3 v hv b2 hb2 hvb2)
    have hD9_3_card : D9_3.card ≤ if b3.card = 3 then 3 else 0 := by
      split_ifs with h
      · exact (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2).trans (by omega)
      · apply Nat.le_of_eq; rw [Finset.card_eq_zero]; ext v
        simp only [D9_3, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hv, hvb3⟩; exact h (hD9_size3 v hv b3 hb3 hvb3)
    have hD9_0_card : D9_0.card ≤ 6 := by
      have hsub : D9_0 ⊆ (if b0.card = 3 then b0 else ∅) ∪ (if b1.card = 3 then b1 else ∅) := by
        intro v hv
        obtain ⟨hvD9, hnb2, hnb3⟩ := Finset.mem_filter.mp hv
        obtain ⟨b, ⟨hb, hvb⟩, _⟩ := hD9_unique v hvD9
        have hb3c := hD9_size3 v hvD9 b hb hvb
        rw [hL3_eq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp [hb3c, hvb])
        · exact Finset.mem_union_right _ (by simp [hb3c, hvb])
        · exact (hnb2 hvb).elim
        · exact (hnb3 hvb).elim
      calc D9_0.card ≤ ((if b0.card = 3 then b0 else ∅) ∪ (if b1.card = 3 then b1 else ∅)).card := Finset.card_le_card hsub
        _ ≤ (if b0.card = 3 then b0 else ∅).card + (if b1.card = 3 then b1 else ∅).card := Finset.card_union_le _ _
        _ ≤ 3 + 3 := Nat.add_le_add
          (by
            split_ifs with h0
            · omega
            · simp)
          (by
            split_ifs with h1
            · omega
            · simp)
        _ = 6 := rfl
    let cap1 := 8 - b2.card
    let cap2 := 8 - b3.card
    have hb2_5 : b2.card ≤ 5 := hle5_3 b2 hb2
    have hb3_5 : b3.card ≤ 5 := hle5_3 b3 hb3
    have hb2_3 : 3 ≤ b2.card := hge3_3 b2 hb2
    have hb3_3 : 3 ≤ b3.card := hge3_3 b3 hb3
    have hD9_3_le_cap1 : D9_3.card ≤ cap1 := by dsimp [cap1]; split_ifs at hD9_3_card <;> omega
    have hD9_2_le_cap2 : D9_2.card ≤ cap2 := by dsimp [cap2]; split_ifs at hD9_2_card <;> omega
    let take1 := min D9_0.card (cap1 - D9_3.card)
    obtain ⟨A1, hA1_sub, hA1_card⟩ := exists_subset_of_card D9_0 take1 (Nat.min_le_left _ _)
    let R0 := D9_0 \ A1
    let take2 := min R0.card (cap2 - D9_2.card)
    obtain ⟨A2, hA2_sub, hA2_card⟩ := exists_subset_of_card R0 take2 (Nat.min_le_left _ _)
    let T1 : Finset (Fin 12) := insert v₀ (D9_3 ∪ A1)
    let T2 : Finset (Fin 12) := insert v₀ (D9_2 ∪ A2)
    have hT1_disj : Disjoint T1 b2 := by
      rw [Finset.disjoint_left]; intro v hv hvb2
      simp only [T1, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hv3 | hvA
      · exact hv₀W (Finset.mem_biUnion.mpr ⟨b2, hb2, hvb2⟩)
      · obtain ⟨hvD9, hvb3⟩ := Finset.mem_filter.mp hv3
        obtain ⟨_, _, hun⟩ := hD9_unique v hvD9
        exact hb23_ne ((hun b2 ⟨hb2, hvb2⟩).trans (hun b3 ⟨hb3, hvb3⟩).symm)
      · exact (Finset.mem_filter.mp (hA1_sub hvA)).2.1 hvb2
    have hT2_disj : Disjoint T2 b3 := by
      rw [Finset.disjoint_left]; intro v hv hvb3
      simp only [T2, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hv2 | hvA
      · exact hv₀W (Finset.mem_biUnion.mpr ⟨b3, hb3, hvb3⟩)
      · obtain ⟨hvD9, hvb2⟩ := Finset.mem_filter.mp hv2
        obtain ⟨_, _, hun⟩ := hD9_unique v hvD9
        exact hb23_ne ((hun b2 ⟨hb2, hvb2⟩).trans (hun b3 ⟨hb3, hvb3⟩).symm)
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hA2_sub hvA)).1).2.2 hvb3
    have hT1_cap : T1.card + b2.card ≤ 9 := by
      have h1 : T1.card ≤ 1 + D9_3.card + A1.card := by
        calc T1.card ≤ (D9_3 ∪ A1).card + 1 := Finset.card_insert_le _ _
          _ ≤ D9_3.card + A1.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = 1 + D9_3.card + A1.card := by omega
      have h2 : A1.card ≤ cap1 - D9_3.card := hA1_card ▸ Nat.min_le_right _ _
      dsimp [cap1] at h2; omega
    have hT2_cap : T2.card + b3.card ≤ 9 := by
      have h1 : T2.card ≤ 1 + D9_2.card + A2.card := by
        calc T2.card ≤ (D9_2 ∪ A2).card + 1 := Finset.card_insert_le _ _
          _ ≤ D9_2.card + A2.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = 1 + D9_2.card + A2.card := by omega
      have h2 : A2.card ≤ cap2 - D9_2.card := hA2_card ▸ Nat.min_le_right _ _
      dsimp [cap2] at h2; omega
    set U1 := (Finset.univ : Finset (Fin 12)) \ b2
    let T1' := T1.filter fun v => 9 ≤ (E1.filter fun e => v ∈ e).card
    have hT1'_sub : T1' ⊆ U1 := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hT1_disj (Finset.mem_filter.mp hv).1⟩
    have hT1'_deg : ∀ v ∈ T1', T1'.card ≤ (E1.filter fun e => v ∈ e ∧ e ⊆ U1).card := by
      intro v hv
      have hge9 := (Finset.mem_filter.mp hv).2
      have hind := deg_induced_add_s_ge E1 h2E1 b2 v (Finset.mem_sdiff.mp (hT1'_sub hv)).2
      change (E1.filter fun e => v ∈ e).card ≤ (E1.filter fun e => v ∈ e ∧ e ⊆ U1).card + b2.card at hind
      have hle : T1'.card ≤ T1.card := Finset.card_le_card (Finset.filter_subset _ T1)
      omega
    obtain ⟨N1, hN1_E1, hN1_U1, hN1_disj, hN1_cov⟩ :=
      E19Fournier.exists_matching_covering_of_deg_ge_card E1 h2E1 T1'.card U1 T1' rfl hT1'_sub hT1'_deg
    let E2 := E1 \ N1
    have h2E2 : ∀ e ∈ E2, e.card = 2 := fun e he => h2E1 e (Finset.mem_sdiff.mp he).1
    set U2 := (Finset.univ : Finset (Fin 12)) \ b3
    let T2' := T2.filter fun v => 9 ≤ (E2.filter fun e => v ∈ e).card
    have hT2'_sub : T2' ⊆ U2 := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hT2_disj (Finset.mem_filter.mp hv).1⟩
    have hT2'_deg : ∀ v ∈ T2', T2'.card ≤ (E2.filter fun e => v ∈ e ∧ e ⊆ U2).card := by
      intro v hv
      have hge9 := (Finset.mem_filter.mp hv).2
      have hind := deg_induced_add_s_ge E2 h2E2 b3 v (Finset.mem_sdiff.mp (hT2'_sub hv)).2
      change (E2.filter fun e => v ∈ e).card ≤ (E2.filter fun e => v ∈ e ∧ e ⊆ U2).card + b3.card at hind
      have hle : T2'.card ≤ T2.card := Finset.card_le_card (Finset.filter_subset _ T2)
      omega
    obtain ⟨N2, hN2_E2, hN2_U2, hN2_disj, hN2_cov⟩ :=
      E19Fournier.exists_matching_covering_of_deg_ge_card E2 h2E2 T2'.card U2 T2' rfl hT2'_sub hT2'_deg
    let N : Fin 3 → Finset (Finset (Fin 12)) := fun i => if i = 0 then N0 else if i = 1 then N1 else N2
    have hbi_eq : Finset.univ.biUnion N = N0 ∪ N1 ∪ N2 := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, N]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((h | h) | h)
        · exact ⟨0, by simp [h]⟩
        · exact ⟨1, by simp [h]⟩
        · exact ⟨2, by simp [h]⟩
    have hErem_eq : L2 \ Finset.univ.biUnion N = E2 \ N2 := by
      rw [hbi_eq]; ext e; simp only [E2, E1, Finset.mem_sdiff, Finset.mem_union]; tauto
    have hrem_deg : ∀ v : Fin 12,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card =
        ((E2 \ N2).filter fun e => v ∈ e).card := by
      intro v; congr 1
      rw [← hErem_eq]; ext e; simp only [L2, Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hE2_deg : ∀ v : Fin 12, (E2.filter fun e => v ∈ e).card ≤
        if v ∈ T1 then max 8 ((E1.filter fun e => v ∈ e).card - 1) else (E1.filter fun e => v ∈ e).card := by
      intro v; rw [deg_sdiff_matching E1 N1 hN1_E1 hN1_disj v]
      by_cases hv : v ∈ T1
      · rw [if_pos hv]
        by_cases h9 : 9 ≤ (E1.filter fun e => v ∈ e).card
        · rw [if_pos (hN1_cov v (Finset.mem_filter.mpr ⟨hv, h9⟩))]; omega
        · omega
      · rw [if_neg hv]; omega
    have hE3_deg : ∀ v : Fin 12, ((E2 \ N2).filter fun e => v ∈ e).card ≤
        if v ∈ T2 then max 8 ((E2.filter fun e => v ∈ e).card - 1) else (E2.filter fun e => v ∈ e).card := by
      intro v; rw [deg_sdiff_matching E2 N2 hN2_E2 hN2_disj v]
      by_cases hv : v ∈ T2
      · rw [if_pos hv]
        by_cases h9 : 9 ≤ (E2.filter fun e => v ∈ e).card
        · rw [if_pos (hN2_cov v (Finset.mem_filter.mpr ⟨hv, h9⟩))]; omega
        · omega
      · rw [if_neg hv]; omega
    have hv₀_le8 : ((E2 \ N2).filter fun e => v₀ ∈ e).card ≤ 8 := by
      have h1 := hE1_deg v₀; simp only [true_or, ↓reduceIte] at h1
      have h11 := deg_L2_le_11 L hsize hlin hcov v₀
      have hL2v : (L2.filter fun e => v₀ ∈ e).card ≤ 11 := by
        convert h11 using 1; congr 1; ext e; simp [L2, and_assoc]
      have h2 := hE2_deg v₀; rw [if_pos (Finset.mem_insert_self v₀ _)] at h2
      have h3 := hE3_deg v₀; rw [if_pos (Finset.mem_insert_self v₀ _)] at h3
      omega
    let R1 := R0 \ A2
    have hR1_le2 : R1.card ≤ 2 := by
      have hR0 : R0.card = D9_0.card - A1.card := Finset.card_sdiff_of_subset hA1_sub
      have hR1 : R1.card = R0.card - A2.card := Finset.card_sdiff_of_subset hA2_sub
      rw [hA1_card] at hR0; rw [hA2_card] at hR1
      dsimp only [take1, take2, cap1, cap2] at hR0 hR1
      split_ifs at hD9_2_card hD9_3_card <;> omega
    refine color_of_match_absorb_fournier_12 L hsize 3 (by omega) col3 N hcol3 ?_ ?_ ?_ ?_
    · intro i e₁ h1 e₂ h2 hne
      fin_cases i
      · change e₁ ∈ N0 at h1; change e₂ ∈ N0 at h2
        rw [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim
      · change e₁ ∈ N1 at h1; change e₂ ∈ N1 at h2; exact hN1_disj e₁ h1 e₂ h2 hne
      · change e₁ ∈ N2 at h1; change e₂ ∈ N2 at h2; exact hN2_disj e₁ h1 e₂ h2 hne
    · intro A e he; dsimp only [col3, N] at he
      by_cases hAb2 : A.1 = b2
      · rw [if_pos hAb2] at he; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at he
        have heU := hN1_U1 e he
        rw [Finset.disjoint_left]; intro z hzA hze; exact (Finset.mem_sdiff.mp (heU hze)).2 (hAb2 ▸ hzA)
      · rw [if_neg hAb2] at he
        by_cases hAb3 : A.1 = b3
        · rw [if_pos hAb3] at he
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at he
          have heU := hN2_U2 e he
          rw [Finset.disjoint_left]; intro z hzA hze; exact (Finset.mem_sdiff.mp (heU hze)).2 (hAb3 ▸ hzA)
        · rw [if_neg hAb3] at he; simp only [↓reduceIte, N0, Finset.mem_singleton] at he
          subst he; rw [Finset.disjoint_right]; intro z hz hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hv₀W (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
          · have hA01 : A.1 = b0 ∨ A.1 = b1 := by
              have hAm : A.1 ∈ L3 := A.2; rw [hL3_eq] at hAm; simp only [Finset.mem_insert, Finset.mem_singleton] at hAm
              rcases hAm with h | h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact (hAb2 h).elim
              · exact (hAb3 h).elim
            rcases hA01 with h | h
            · exact hx0_not01 (Finset.mem_union_left _ (h ▸ hzA))
            · exact hx0_not01 (Finset.mem_union_right _ (h ▸ hzA))
    · intro v; rw [hrem_deg v]
      by_cases hvv : v = v₀
      · rcases hvv.symm with rfl; omega
      · have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov (hnot_v₀ v hvv)
        have hL2v : (L2.filter fun e => v ∈ e).card ≤ 9 := by
          convert h9 using 1; congr 1; ext e; simp [L2, and_assoc]
        have h1 := hE1_deg v; have h2 := hE2_deg v; have h3 := hE3_deg v
        split_ifs at h1 h2 h3 <;> omega
    · apply forest_of_card_le_two _ (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) _ R1 hR1_le2
      intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      rw [hrem_deg v] at heq
      have hvv : v ≠ v₀ := fun h => by subst h; omega
      have hvW := hnot_v₀ v hvv
      have h9 := deg_L2_le_9_of_mem_support L hsize hlin hcov hvW
      have hL2v : (L2.filter fun e => v ∈ e).card ≤ 9 := by
        convert h9 using 1; congr 1; ext e; simp [L2, and_assoc]
      have h1 := hE1_deg v; have h2 := hE2_deg v; have h3 := hE3_deg v
      have hv9 : (L2.filter fun e => v ∈ e).card = 9 := by split_ifs at h1 h2 h3 <;> omega
      have hvD9 : v ∈ D9 := Finset.mem_filter.mpr ⟨hvW, hv9⟩
      have hv_notT1 : v ∉ T1 := fun h => by
        rw [if_pos h] at h2; split_ifs at h1 h3 <;> omega
      have hv_notT2 : v ∉ T2 := fun h => by
        rw [if_pos h] at h3; split_ifs at h1 h2 <;> omega
      have hnb2 : v ∉ b2 := fun h => hv_notT2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvD9, h⟩)))
      have hnb3 : v ∉ b3 := fun h => hv_notT1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvD9, h⟩)))
      have hvD90 : v ∈ D9_0 := Finset.mem_filter.mpr ⟨hvD9, hnb2, hnb3⟩
      have hnA1 : v ∉ A1 := fun h => hv_notT1 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hnA2 : v ∉ A2 := fun h => hv_notT2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvD90, hnA1⟩, hnA2⟩
  · push Not at hdisj_ex
    have hpw_inter : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty := fun a ha b hb hne => by
      obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp (hdisj_ex a ha b hb hne)
      exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    obtain ⟨b0, hb0_mem, hb0_min⟩ := Finset.exists_min_image L3 Finset.card (Finset.card_pos.mp (by omega))
    let S1 := L3.erase b0
    have hS1_card : S1.card = 3 := by rw [Finset.card_erase_of_mem hb0_mem, hm4']
    obtain ⟨b1, hb1_mem, hb1_min⟩ := Finset.exists_min_image S1 Finset.card (Finset.card_pos.mp (by omega))
    let S2 := S1.erase b1
    have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem hb1_mem, hS1_card]
    obtain ⟨b2, hb2_mem, hb2_min⟩ := Finset.exists_min_image S2 Finset.card (Finset.card_pos.mp (by omega))
    let S3 := S2.erase b2
    have hS3_card : S3.card = 1 := by rw [Finset.card_erase_of_mem hb2_mem, hS2_card]
    obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp hS3_card
    have hb3_mem : b3 ∈ S3 := hb3_eq ▸ Finset.mem_singleton_self b3
    have hb1_L3 : b1 ∈ L3 := Finset.mem_of_mem_erase hb1_mem
    have hb2_S1 : b2 ∈ S1 := Finset.mem_of_mem_erase hb2_mem
    have hb2_L3 : b2 ∈ L3 := Finset.mem_of_mem_erase hb2_S1
    have hb3_S2 : b3 ∈ S2 := Finset.mem_of_mem_erase hb3_mem
    have hb3_S1 : b3 ∈ S1 := Finset.mem_of_mem_erase hb3_S2
    have hb3_L3 : b3 ∈ L3 := Finset.mem_of_mem_erase hb3_S1
    have hne01 : b0 ≠ b1 := (Finset.mem_erase.mp hb1_mem).1.symm
    have hne02 : b0 ≠ b2 := (Finset.mem_erase.mp hb2_S1).1.symm
    have hne03 : b0 ≠ b3 := (Finset.mem_erase.mp hb3_S1).1.symm
    have hne12 : b1 ≠ b2 := (Finset.mem_erase.mp hb2_mem).1.symm
    have hne13 : b1 ≠ b3 := (Finset.mem_erase.mp hb3_S2).1.symm
    have hne23 : b2 ≠ b3 := (Finset.mem_erase.mp hb3_mem).1.symm
    let B : Fin 4 → Finset (Fin 12) := fun i =>
      if i.1 = 0 then b0 else if i.1 = 1 then b1 else if i.1 = 2 then b2 else b3
    have hB_mem : ∀ i : Fin 4, B i ∈ L3 := by
      rintro ⟨i, hi⟩; interval_cases i
      · exact hb0_mem
      · exact hb1_L3
      · exact hb2_L3
      · exact hb3_L3
    have hB_inj : Function.Injective B := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      have hval : i = j := by
        interval_cases i <;> interval_cases j
        · rfl
        · exact (hne01 h).elim
        · exact (hne02 h).elim
        · exact (hne03 h).elim
        · exact (hne01 h.symm).elim
        · rfl
        · exact (hne12 h).elim
        · exact (hne13 h).elim
        · exact (hne02 h.symm).elim
        · exact (hne12 h.symm).elim
        · rfl
        · exact (hne23 h).elim
        · exact (hne03 h.symm).elim
        · exact (hne13 h.symm).elim
        · exact (hne23 h.symm).elim
        · rfl
      exact Fin.ext hval
    have hB_mono : ∀ i j : Fin 4, i ≤ j → (B i).card ≤ (B j).card := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have h01 : b0.card ≤ b1.card := hb0_min b1 hb1_L3
      have h12 : b1.card ≤ b2.card := hb1_min b2 hb2_S1
      have h23 : b2.card ≤ b3.card := hb2_min b3 hb3_S2
      change i ≤ j at hij
      interval_cases i <;> interval_cases j <;> dsimp only [B] <;>
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
          show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> omega
    have hL3_univ : L3 = Finset.univ.image B := by
      apply (Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hB_mem i)
        (by rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin, hm4'])).symm
    have hB_size : ∀ i : Fin 4, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := fun i =>
      ⟨(Finset.mem_filter.mp (hB_mem i)).2, hle5 (B i) (Finset.mem_filter.mp (hB_mem i)).1⟩
    let P : Fin 4 → Finset (Fin 12) := fun i =>
      (B i).filter fun v => ∀ j : Fin 4, j ≠ i → v ∉ B j
    let Q : Fin 4 → Finset (Fin 12) := fun i => if (B i).card ≤ 4 then P i else ∅
    have hP_disj_other : ∀ i j : Fin 4, i ≠ j → Disjoint (P i) (B j) := by
      intro i j hij; rw [Finset.disjoint_left]; intro v hv hvb
      exact (Finset.mem_filter.mp hv).2 j hij.symm hvb
    have hQ_disj_other : ∀ i j : Fin 4, i ≠ j → Disjoint (Q i) (B j) := by
      intro i j hij; dsimp only [Q]; split_ifs
      · exact hP_disj_other i j hij
      · exact Finset.disjoint_empty_left _
    have hP_card_le : ∀ i : Fin 4, (P i).card ≤ (B i).card - 1 := by
      intro i
      let j : Fin 4 := if i = 0 then 1 else 0
      have hij : i ≠ j := by
        dsimp [j]
        split_ifs with h
        · subst h; decide
        · exact h
      obtain ⟨x, hx⟩ := hpw_inter (B i) (hB_mem i) (B j) (hB_mem j) (fun h => hij (hB_inj h))
      have hxi : x ∈ B i := (Finset.mem_inter.mp hx).1
      have hxj : x ∈ B j := (Finset.mem_inter.mp hx).2
      have hsub : P i ⊆ (B i).erase x := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hv).2 j hij.symm (h ▸ hxj), (Finset.mem_filter.mp hv).1⟩
      calc (P i).card ≤ ((B i).erase x).card := Finset.card_le_card hsub
        _ = (B i).card - 1 := Finset.card_erase_of_mem hxi
    have hdeg_nonP : ∀ v ∈ W, (∀ i : Fin 4, v ∉ Q i) → (L2.filter fun e => v ∈ e).card ≤ 7 := by
      intro v hvW hnotQ
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hvW
      rw [hL3_univ] at hb; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      change v ∈ B i at hvb
      by_cases h5 : (B i).card = 5
      · have hle : 4 ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) := by
          have := Finset.single_le_sum (s := L3.filter fun a => v ∈ a)
            (f := fun a : Finset (Fin 12) => a.card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB_mem i, hvb⟩)
          omega
        have := hdeg_L2_eq v; omega
      · have hle4 : (B i).card ≤ 4 := by have := (hB_size i).2; omega
        have hv_notP : v ∉ P i := by simpa [Q, hle4] using hnotQ i
        simp only [P, Finset.mem_filter, hvb, true_and, not_forall, not_not] at hv_notP
        obtain ⟨j, hji, hvj⟩ := hv_notP
        have hpair : ({B i, B j} : Finset (Finset (Fin 12))) ⊆ L3.filter (fun a => v ∈ a) := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨hB_mem _, by assumption⟩
        have hsum : 4 ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) := by
          calc 4 ≤ ((B i).card - 1) + ((B j).card - 1) := by have := (hB_size i).1; have := (hB_size j).1; omega
            _ = ∑ a ∈ ({B i, B j} : Finset (Finset (Fin 12))), (a.card - 1) :=
              by rw [Finset.sum_pair (fun h => hji (hB_inj h).symm)]
            _ ≤ ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
        have := hdeg_L2_eq v; omega
    have hdeg_Q : ∀ (i : Fin 4) (v : Fin 12), v ∈ Q i →
        (L2.filter fun e => v ∈ e).card = 12 - (B i).card := by
      intro i v hvQ
      have hle4 : (B i).card ≤ 4 := by by_contra h; simp [Q, h] at hvQ
      have hvP : v ∈ P i := by simpa [Q, hle4] using hvQ
      have hfilt : L3.filter (fun a => v ∈ a) = {B i} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hva⟩
          rw [hL3_univ] at ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
          by_contra hne
          exact (Finset.mem_filter.mp hvP).2 j (fun h => hne (by subst h; rfl)) hva
        · rintro rfl; exact ⟨hB_mem i, (Finset.mem_filter.mp hvP).1⟩
      have heq := hdeg_L2_eq v
      rw [hfilt, Finset.sum_singleton] at heq
      have := (hB_size i).1; omega
    let col4 : L3 → Fin 4 := fun A =>
      (Finset.mem_image.mp ((Finset.ext_iff.mp hL3_univ A.1).mp A.2)).choose
    have hcol4_spec : ∀ A : L3, B (col4 A) = A.1 := fun A =>
      (Finset.mem_image.mp ((Finset.ext_iff.mp hL3_univ A.1).mp A.2)).choose_spec.2
    have hcol4 : ∀ A C : L3, A ≠ C → (A.1 ∩ C.1).Nonempty → col4 A ≠ col4 C := by
      intro A C hne _ heq
      exact hne (Subtype.ext ((hcol4_spec A).symm.trans (by rw [heq]; exact hcol4_spec C)))
    have hrun : ∀ (R : Fin 4 → Finset (Fin 12)),
        (∀ i, Disjoint (R i) (B i)) →
        (∀ i, (R i).card + (B i).card ≤ 7) →
        (∀ i v, v ∈ Q i → (B i).card = 3 → 2 ≤ (Finset.univ.filter fun j : Fin 4 => v ∈ R j).card) →
        (∀ i v, v ∈ Q i → (B i).card = 4 → 1 ≤ (Finset.univ.filter fun j : Fin 4 => v ∈ R j).card) →
        ∃ c : L → Fin 12, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
      intro R hRdisj hRcap hQ3 hQ4
      let T : Fin 4 → Finset (Fin 12) := fun i => insert v₀ (R i)
      refine color_of_hit_schedule_12 L hsize (by omega : 4 ≤ 11) col4 hcol4 B
        (fun A => by rw [hcol4_spec A]) T ?_ ?_ ?_ ?_
      · intro i; rw [Finset.disjoint_insert_left]
        exact ⟨fun h => hv₀W (Finset.mem_biUnion.mpr ⟨B i, hB_mem i, h⟩), hRdisj i⟩
      · intro i _; dsimp only [T]; have := Finset.card_insert_le v₀ (R i); have := hRcap i; omega
      · intro v
        by_cases hvv : v = v₀
        · rcases hvv.symm with rfl
          have h4 : (Finset.univ.filter fun i : Fin 4 => v₀ ∈ T i).card = 4 := by
            have : (Finset.univ.filter fun i : Fin 4 => v₀ ∈ T i) = Finset.univ := by
              ext i; simp [T]
            rw [this, Finset.card_univ, Fintype.card_fin]
          have h11 := deg_L2_le_11 L hsize hlin hcov v₀
          have hL2v : (L2.filter fun e => v₀ ∈ e).card ≤ 11 := by
            convert h11 using 1; congr 1; ext e; simp [L2, and_assoc]
          change (L2.filter fun e => v₀ ∈ e).card - (Finset.univ.filter fun i : Fin 4 => v₀ ∈ T i).card ≤ 8
          omega
        · have hvW := hnot_v₀ v hvv
          have hT_ge : (Finset.univ.filter fun i : Fin 4 => v ∈ R i).card ≤
              (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card :=
            Finset.card_le_card fun i hi => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).2⟩
          by_cases hexQ : ∃ i : Fin 4, v ∈ Q i
          · obtain ⟨i, hvQ⟩ := hexQ
            have hdv := hdeg_Q i v hvQ
            have hle4 : (B i).card ≤ 4 := by by_contra h; simp [Q, h] at hvQ
            have hge3 := (hB_size i).1
            change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun j : Fin 4 => v ∈ T j).card ≤ 8
            by_cases h3 : (B i).card = 3
            · have := hQ3 i v hvQ h3; omega
            · have h4 : (B i).card = 4 := by omega
              have := hQ4 i v hvQ h4; omega
          · push Not at hexQ
            have h7 := hdeg_nonP v hvW hexQ
            change (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun j : Fin 4 => v ∈ T j).card ≤ 8
            omega
      · have hemp : (Finset.univ.filter fun v : Fin 12 =>
            (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card = 8) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hvv : v = v₀
          · rcases hvv.symm with rfl
            have h4 : (Finset.univ.filter fun i : Fin 4 => v₀ ∈ T i).card = 4 := by
              have : (Finset.univ.filter fun i : Fin 4 => v₀ ∈ T i) = Finset.univ := by ext i; simp [T]
              rw [this, Finset.card_univ, Fintype.card_fin]
            have h11 := deg_L2_le_11 L hsize hlin hcov v₀
            have hL2v : (L2.filter fun e => v₀ ∈ e).card ≤ 11 := by
              convert h11 using 1; congr 1; ext e; simp [L2, and_assoc]
            omega
          · have hvW := hnot_v₀ v hvv
            have hT_ge : (Finset.univ.filter fun i : Fin 4 => v ∈ R i).card ≤
                (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card :=
              Finset.card_le_card fun i hi => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).2⟩
            by_cases hexQ : ∃ i : Fin 4, v ∈ Q i
            · obtain ⟨i, hvQ⟩ := hexQ
              have hdv := hdeg_Q i v hvQ
              have hle4 : (B i).card ≤ 4 := by by_contra h; simp [Q, h] at hvQ
              have hge3 := (hB_size i).1
              by_cases h3 : (B i).card = 3
              · have := hQ3 i v hvQ h3; omega
              · have h4 : (B i).card = 4 := by omega
                have := hQ4 i v hvQ h4; omega
            · push Not at hexQ
              have h7 := hdeg_nonP v hvW hexQ; omega
        change (Finset.univ.filter fun v : Fin 12 =>
            (L2.filter fun e => v ∈ e).card - (Finset.univ.filter fun i : Fin 4 => v ∈ T i).card = 8).card ≤ 2
        rw [hemp, Finset.card_empty]; omega
    have hs01 : (B 0).card ≤ (B 1).card := hB_mono 0 1 (by decide)
    have hs12 : (B 1).card ≤ (B 2).card := hB_mono 1 2 (by decide)
    have hs23 : (B 2).card ≤ (B 3).card := hB_mono 2 3 (by decide)
    have hQ_le : ∀ i : Fin 4, (Q i).card ≤ if (B i).card = 3 then 2 else if (B i).card = 4 then 3 else 0 := by
      intro i; dsimp only [Q]; have := hP_card_le i; have := hB_size i
      split_ifs <;> (try rw [Finset.card_empty]) <;> omega
    by_cases hstar : ∃ z : Fin 12, ∀ i : Fin 4, z ∈ B i
    · obtain ⟨z, hz⟩ := hstar
      have hpw_er : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun i => (B i).erase z) := by
        intro i _ j _ hij; change Disjoint ((B i).erase z) ((B j).erase z)
        rw [Finset.disjoint_left]; intro y hyi hyj
        obtain ⟨hyz, hyBi⟩ := Finset.mem_erase.mp hyi
        obtain ⟨_, hyBj⟩ := Finset.mem_erase.mp hyj
        have hsub : ({z, y} : Finset (Fin 12)) ⊆ B i ∩ B j := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hz i, hz j⟩
          · exact Finset.mem_inter.mpr ⟨hyBi, hyBj⟩
        have h2 : 2 ≤ (B i ∩ B j).card := le_trans (Finset.card_pair hyz.symm).ge (Finset.card_le_card hsub)
        have := hlin (B i) (Finset.mem_filter.mp (hB_mem i)).1 (B j) (Finset.mem_filter.mp (hB_mem j)).1
          (fun h => hij (hB_inj h))
        omega
      have hW_eq : W = insert z (Finset.univ.biUnion fun i : Fin 4 => (B i).erase z) := by
        ext y; simp only [W, hL3_univ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, id_eq]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hyi⟩
          by_cases hyz : y = z
          · exact Or.inl hyz
          · exact Or.inr ⟨i, hyz, hyi⟩
        · rintro (rfl | ⟨i, _, hyi⟩)
          · exact ⟨B 0, ⟨0, rfl⟩, hz 0⟩
          · exact ⟨B i, ⟨i, rfl⟩, hyi⟩
      have hz_not_in : z ∉ Finset.univ.biUnion (fun i : Fin 4 => (B i).erase z) := by
        simp [Finset.mem_biUnion]
      have hsum14 : (B 0).card + (B 1).card + (B 2).card + (B 3).card = 14 := by
        have h1 := congrArg Finset.card hW_eq
        rw [hw11', Finset.card_insert_of_notMem hz_not_in, Finset.card_biUnion hpw_er] at h1
        have h2 : ∑ i : Fin 4, ((B i).erase z).card = ∑ i : Fin 4, ((B i).card - 1) :=
          Finset.sum_congr rfl fun i _ => Finset.card_erase_of_mem (hz i)
        rw [h2, Fin.sum_univ_four] at h1
        have := (hB_size 0).1; have := (hB_size 1).1; have := (hB_size 2).1; have := (hB_size 3).1
        omega
      by_cases hs2_3 : (B 2).card = 3
      · have hs0 : (B 0).card = 3 := by have := (hB_size 0).1; omega
        have hs1 : (B 1).card = 3 := by have := (hB_size 1).1; omega
        have hs3 : (B 3).card = 5 := by omega
        have hQ3_emp : Q 3 = ∅ := by simp [Q, hs3]
        let R : Fin 4 → Finset (Fin 12) := fun i =>
          if i = 0 then Q 1 ∪ Q 2 else if i = 1 then Q 0 ∪ Q 2 else if i = 2 then Q 0 ∪ Q 1 else ∅
        refine hrun R ?_ ?_ ?_ ?_
        · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 1 0 (by decide), hQ_disj_other 2 0 (by decide)⟩
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 0 1 (by decide), hQ_disj_other 2 1 (by decide)⟩
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 0 2 (by decide), hQ_disj_other 1 2 (by decide)⟩
          · exact Finset.disjoint_empty_left _
        · intro i; have hq0 := hQ_le 0; have hq1 := hQ_le 1; have hq2 := hQ_le 2
          simp only [hs0, hs1, hs2_3, ↓reduceIte] at hq0 hq1 hq2
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
          · have := Finset.card_union_le (Q 1) (Q 2); omega
          · have := Finset.card_union_le (Q 0) (Q 2); omega
          · have := Finset.card_union_le (Q 0) (Q 1); omega
          · simp [hs3]
        · intro i v hvQ _
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
          · have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩
            exact (by decide : ({1, 2} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          · have hsub : ({0, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩
            exact (by decide : ({0, 2} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩
            exact (by decide : ({0, 1} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          · rw [hQ3_emp] at hvQ; exact (Finset.notMem_empty _ hvQ).elim
        · intro i _ _ h4; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> omega
      · have hs0 : (B 0).card = 3 := by have := (hB_size 0).1; have := (hB_size 3).2; omega
        have hs1 : (B 1).card = 3 := by have := (hB_size 1).1; have := (hB_size 3).2; omega
        have hs2 : (B 2).card = 4 := by have := (hB_size 2).1; have := (hB_size 3).2; omega
        have hs3 : (B 3).card = 4 := by omega
        have hq0 := hQ_le 0; have hq1 := hQ_le 1; have hq2 := hQ_le 2; have hq3 := hQ_le 3
        simp only [hs0, hs1, hs2, hs3, ↓reduceIte, show (4 : ℕ) ≠ 3 by decide] at hq0 hq1 hq2 hq3
        obtain ⟨Q2a, hQ2a_sub, hQ2a_card⟩ := exists_subset_of_card (Q 2) (min (Q 2).card 2) (Nat.min_le_left _ _)
        let Q2b := Q 2 \ Q2a
        have hQ2b_card : Q2b.card ≤ 1 := by
          rw [Finset.card_sdiff_of_subset hQ2a_sub, hQ2a_card]; omega
        obtain ⟨Q3a, hQ3a_sub, hQ3a_card⟩ := exists_subset_of_card (Q 3) (min (Q 3).card 2) (Nat.min_le_left _ _)
        let Q3b := Q 3 \ Q3a
        have hQ3b_card : Q3b.card ≤ 1 := by
          rw [Finset.card_sdiff_of_subset hQ3a_sub, hQ3a_card]; omega
        let R : Fin 4 → Finset (Fin 12) := fun i =>
          if i = 0 then Q 1 ∪ Q2a else if i = 1 then Q 0 ∪ Q3a else if i = 2 then Q 0 ∪ Q3b else Q 1 ∪ Q2b
        refine hrun R ?_ ?_ ?_ ?_
        · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 1 0 (by decide),
              Finset.disjoint_of_subset_left hQ2a_sub (hQ_disj_other 2 0 (by decide))⟩
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 0 1 (by decide),
              Finset.disjoint_of_subset_left hQ3a_sub (hQ_disj_other 3 1 (by decide))⟩
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 0 2 (by decide),
              Finset.disjoint_of_subset_left Finset.sdiff_subset (hQ_disj_other 3 2 (by decide))⟩
          · exact Finset.disjoint_union_left.mpr ⟨hQ_disj_other 1 3 (by decide),
              Finset.disjoint_of_subset_left Finset.sdiff_subset (hQ_disj_other 2 3 (by decide))⟩
        · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
          · have := Finset.card_union_le (Q 1) Q2a; omega
          · have := Finset.card_union_le (Q 0) Q3a; omega
          · have := Finset.card_union_le (Q 0) Q3b; omega
          · have := Finset.card_union_le (Q 1) Q2b; omega
        · intro i v hvQ h3
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
          · have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩
            exact (by decide : ({1, 2} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          · have hsub : ({0, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩
            exact (by decide : ({0, 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          · omega
          · omega
        · intro i v hvQ h4
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
          · omega
          · omega
          · by_cases h : v ∈ Q2a
            · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, h]⟩⟩
            · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, Q2b, hvQ, h]⟩⟩
          · by_cases h : v ∈ Q3a
            · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, h]⟩⟩
            · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, Q3b, hvQ, h]⟩⟩
    · push Not at hstar
      have hP_le2 : ∀ i : Fin 4, (P i).card ≤ (B i).card - 2 := by
        intro i
        let j : Fin 4 := if i = 0 then 1 else 0
        have hij : i ≠ j := by
          dsimp [j]
          split_ifs with h
          · subst h; decide
          · exact h
        obtain ⟨x, hx⟩ := hpw_inter (B i) (hB_mem i) (B j) (hB_mem j) (fun h => hij (hB_inj h))
        have hxi : x ∈ B i := (Finset.mem_inter.mp hx).1
        have hxj : x ∈ B j := (Finset.mem_inter.mp hx).2
        obtain ⟨k, hxk⟩ := hstar x
        have hik : i ≠ k := fun h => hxk (h ▸ hxi)
        obtain ⟨y, hy⟩ := hpw_inter (B i) (hB_mem i) (B k) (hB_mem k) (fun h => hik (hB_inj h))
        have hyi : y ∈ B i := (Finset.mem_inter.mp hy).1
        have hyk : y ∈ B k := (Finset.mem_inter.mp hy).2
        have hxy : x ≠ y := fun h => hxk (h ▸ hyk)
        have hsub : P i ⊆ (B i) \ {x, y} := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => (Finset.mem_filter.mp hv).2 j hij.symm (h ▸ hxj),
                 fun h => (Finset.mem_filter.mp hv).2 k hik.symm (h ▸ hyk)⟩
        have hxy_sub : ({x, y} : Finset (Fin 12)) ⊆ B i := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have hsd := Finset.card_sdiff_of_subset hxy_sub
        rw [Finset.card_pair hxy] at hsd
        exact (Finset.card_le_card hsub).trans (by omega)
      have hQ_ns : ∀ i : Fin 4, (Q i).card ≤ if (B i).card = 3 then 1 else if (B i).card = 4 then 2 else 0 := by
        intro i; dsimp only [Q]; have := hP_le2 i; have := hB_size i; split_ifs <;> (try rw [Finset.card_empty]) <;> omega
      have hW_sub : W = B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by
        ext v; simp only [W, hL3_univ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_union, id_eq]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hvi⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp [hvi]
        · rintro (((h | h) | h) | h)
          · exact ⟨B 0, ⟨0, rfl⟩, h⟩
          · exact ⟨B 1, ⟨1, rfl⟩, h⟩
          · exact ⟨B 2, ⟨2, rfl⟩, h⟩
          · exact ⟨B 3, ⟨3, rfl⟩, h⟩
      have hsum_ge16 : 16 ≤ (B 0).card + (B 1).card + (B 2).card + (B 3).card := by
        obtain ⟨x01, hx01⟩ := hpw_inter (B 0) (hB_mem 0) (B 1) (hB_mem 1) (fun h => absurd (hB_inj h) (by decide))
        have h01 : (B 0 ∪ B 1).card + 1 ≤ (B 0).card + (B 1).card := by
          have := Finset.card_union_add_card_inter (B 0) (B 1)
          have hpos : 1 ≤ (B 0 ∩ B 1).card := Finset.card_pos.mpr ⟨x01, hx01⟩
          omega
        by_cases hx01_2 : x01 ∈ B 2
        · have hx01_not3 : x01 ∉ B 3 := fun h => by
            obtain ⟨i, hi⟩ := hstar x01
            fin_cases i
            · exact hi (Finset.mem_inter.mp hx01).1
            · exact hi (Finset.mem_inter.mp hx01).2
            · exact hi hx01_2
            · exact hi h
          obtain ⟨y0, hy0⟩ := hpw_inter (B 3) (hB_mem 3) (B 0) (hB_mem 0) (fun h => absurd (hB_inj h) (by decide))
          obtain ⟨y1, hy1⟩ := hpw_inter (B 3) (hB_mem 3) (B 1) (hB_mem 1) (fun h => absurd (hB_inj h) (by decide))
          obtain ⟨y2, hy2⟩ := hpw_inter (B 3) (hB_mem 3) (B 2) (hB_mem 2) (fun h => absurd (hB_inj h) (by decide))
          have huniq_pair : ∀ (a b : Fin 4) (y : Fin 12), a ≠ b → x01 ∈ B a → x01 ∈ B b → y ∈ B a → y ∈ B b → y = x01 := by
            intro a b y hab hxa hxb hya hyb; by_contra hne
            have h2 : 2 ≤ (B a ∩ B b).card := le_trans (Finset.card_pair hne).ge (Finset.card_le_card (by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩))
            have := hlin (B a) (Finset.mem_filter.mp (hB_mem a)).1 (B b) (Finset.mem_filter.mp (hB_mem b)).1
              (fun h => hab (hB_inj h))
            omega
          have hy01 : y0 ≠ y1 := fun h => hx01_not3 (huniq_pair 0 1 y0 (by decide)
            (Finset.mem_inter.mp hx01).1 (Finset.mem_inter.mp hx01).2 (Finset.mem_inter.mp hy0).2
            (h ▸ (Finset.mem_inter.mp hy1).2) ▸ (Finset.mem_inter.mp hy0).1)
          have hy02 : y0 ≠ y2 := fun h => hx01_not3 (huniq_pair 0 2 y0 (by decide)
            (Finset.mem_inter.mp hx01).1 hx01_2 (Finset.mem_inter.mp hy0).2
            (h ▸ (Finset.mem_inter.mp hy2).2) ▸ (Finset.mem_inter.mp hy0).1)
          have hy12 : y1 ≠ y2 := fun h => hx01_not3 (huniq_pair 1 2 y1 (by decide)
            (Finset.mem_inter.mp hx01).2 hx01_2 (Finset.mem_inter.mp hy1).2
            (h ▸ (Finset.mem_inter.mp hy2).2) ▸ (Finset.mem_inter.mp hy1).1)
          have h3_card : 3 ≤ ((B 0 ∪ B 1 ∪ B 2) ∩ B 3).card := by
            calc 3 = ({y0, y1, y2} : Finset (Fin 12)).card := by
                  rw [Finset.card_insert_of_notMem (by simp [hy01, hy02]), Finset.card_pair hy12]
              _ ≤ _ := Finset.card_le_card (by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hy0).2), (Finset.mem_inter.mp hy0).1⟩
                · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hy1).2), (Finset.mem_inter.mp hy1).1⟩
                · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hy2).2, (Finset.mem_inter.mp hy2).1⟩)
          have h2_inter : 1 ≤ ((B 0 ∪ B 1) ∩ B 2).card :=
            Finset.card_pos.mpr ⟨x01, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx01).1, hx01_2⟩⟩
          have h012 := Finset.card_union_add_card_inter (B 0 ∪ B 1) (B 2)
          have h0123 := Finset.card_union_add_card_inter (B 0 ∪ B 1 ∪ B 2) (B 3)
          rw [← hW_sub, hw11'] at h0123
          omega
        · obtain ⟨z0, hz0⟩ := hpw_inter (B 2) (hB_mem 2) (B 0) (hB_mem 0) (fun h => absurd (hB_inj h) (by decide))
          obtain ⟨z1, hz1⟩ := hpw_inter (B 2) (hB_mem 2) (B 1) (hB_mem 1) (fun h => absurd (hB_inj h) (by decide))
          have hz01 : z0 ≠ z1 := by
            intro h
            have hne_xz : x01 ≠ z0 := fun heq => hx01_2 (heq.symm ▸ (Finset.mem_inter.mp hz0).1)
            have h2 : 2 ≤ (B 0 ∩ B 1).card := le_trans (Finset.card_pair hne_xz).ge (Finset.card_le_card (by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact hx01
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz0).2, h ▸ (Finset.mem_inter.mp hz1).2⟩))
            have := hlin (B 0) (Finset.mem_filter.mp (hB_mem 0)).1 (B 1) (Finset.mem_filter.mp (hB_mem 1)).1
              (fun h => absurd (hB_inj h) (by decide))
            omega
          have h2_inter : 2 ≤ ((B 0 ∪ B 1) ∩ B 2).card := le_trans (Finset.card_pair hz01).ge (Finset.card_le_card (by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hz0).2, (Finset.mem_inter.mp hz0).1⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hz1).2, (Finset.mem_inter.mp hz1).1⟩))
          have h3_sdiff : (B 3 \ (B 0 ∪ B 1 ∪ B 2)).card ≤ (B 3).card - 2 := by
            have hsub : B 3 \ (B 0 ∪ B 1 ∪ B 2) ⊆ P 3 := by
              intro v hv; obtain ⟨hv3, hnot⟩ := Finset.mem_sdiff.mp hv
              refine Finset.mem_filter.mpr ⟨hv3, fun j hj hvj => ?_⟩
              fin_cases j
              · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hvj))
              · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hvj))
              · exact hnot (Finset.mem_union_right _ hvj)
              · exact hj rfl
            exact (Finset.card_le_card hsub).trans (hP_le2 3)
          have h012 := Finset.card_union_add_card_inter (B 0 ∪ B 1) (B 2)
          have h0123 : W.card ≤ (B 0 ∪ B 1 ∪ B 2).card + (B 3 \ (B 0 ∪ B 1 ∪ B 2)).card := by
            rw [hW_sub, ← Finset.union_sdiff_self_eq_union]
            exact Finset.card_union_le _ _
          have := (hB_size 3).1
          omega
      let R : Fin 4 → Finset (Fin 12) := fun i =>
        if i = 0 then Q 1
        else if i = 1 then Q 0
        else if i = 2 then (if (B 0).card = 3 then Q 0 else ∅) ∪ Q 3
        else (if (B 1).card = 3 then Q 1 else ∅) ∪ Q 2
      refine hrun R ?_ ?_ ?_ ?_
      · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
        · exact hQ_disj_other 1 0 (by decide)
        · exact hQ_disj_other 0 1 (by decide)
        · refine Finset.disjoint_union_left.mpr ⟨?_, hQ_disj_other 3 2 (by decide)⟩
          split_ifs
          · exact hQ_disj_other 0 2 (by decide)
          · exact Finset.disjoint_empty_left _
        · refine Finset.disjoint_union_left.mpr ⟨?_, hQ_disj_other 2 3 (by decide)⟩
          split_ifs
          · exact hQ_disj_other 1 3 (by decide)
          · exact Finset.disjoint_empty_left _
      · intro i
        have hq0 := hQ_ns 0; have hq1 := hQ_ns 1; have hq2 := hQ_ns 2; have hq3 := hQ_ns 3
        have hb0 := hB_size 0; have hb1 := hB_size 1; have hb2 := hB_size 2; have hb3 := hB_size 3
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl <;> simp only [R, Fin.isValue, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
        · split_ifs at hq1 <;> omega
        · split_ifs at hq0 <;> omega
        · have hu := Finset.card_union_le (if (B 0).card = 3 then Q 0 else ∅) (Q 3)
          by_cases h03 : (B 0).card = 3
          · have h35 : (B 3).card = 5 := by omega
            rw [if_pos h03] at hu ⊢
            simp only [h03, h35, ↓reduceIte, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide] at hq0 hq3
            omega
          · rw [if_neg h03, Finset.empty_union]
            split_ifs at hq3 <;> omega
        · have hu := Finset.card_union_le (if (B 1).card = 3 then Q 1 else ∅) (Q 2)
          by_cases h13 : (B 1).card = 3
          · have h03 : (B 0).card = 3 := by omega
            have h25 : (B 2).card = 5 := by omega
            rw [if_pos h13] at hu ⊢
            simp only [h13, h25, ↓reduceIte, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide] at hq1 hq2
            omega
          · rw [if_neg h13, Finset.empty_union]
            split_ifs at hq2 <;> omega
      · intro i v hvQ h3
        have hb0 := hB_size 0; have hb1 := hB_size 1; have hb2 := hB_size 2; have hb3 := hB_size 3
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
        · have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, h3, hvQ]⟩
          exact (by decide : ({1, 2} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
        · have hsub : ({0, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => v ∈ R j) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, h3, hvQ]⟩
          exact (by decide : ({0, 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
        · omega
        · omega
      · intro i v hvQ _
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
        · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩⟩
        · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩⟩
        · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩⟩
        · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hvQ]⟩⟩

end E19H2R1Analytic

namespace E19Cert12_w9

open Finset
open scoped Classical

private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 9) :
    encode12 A < 512 := by
  change encode12 A < 2 ^ 9
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

private theorem decode12_dom {mask : Nat} (hlt : mask < 512) :
    ∀ x ∈ decode12 mask, x.val < 9 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ x.val)))
  rw [this] at ht; contradiction

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private def clearBit (x : Nat) : Nat := x &&& (x - 1)

private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

private def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

private def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

private def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]

private theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

private def candList : List Nat := [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448]

private theorem mem_candList (x : Nat) (hlt : x < 512) (h3 : 3 ≤ count12 x) (hmax : count12 x ≤ 5) :
    x ∈ candList := by
  have hall : (List.range 512).all (fun y => !(3 ≤ count12 y && count12 y ≤ 5) || candList.contains y) = true := by
    decide +kernel
  have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem] at hmem
  rcases hmem with (h | h) | h
  · exact (h h3).elim
  · exact (h hmax).elim
  · exact h

private theorem card_prefix_eq (k : Nat) (hk : k ≤ 12) :
    (Finset.univ.filter (fun i : Fin 12 => i.val < k)).card = k := by
  have heq : Finset.univ.filter (fun i : Fin 12 => i.val < k) =
      (Finset.range k).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin 12)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem relabel_support_lt (W : Finset (Fin 12)) (hW : W.card ≤ 9) :
    ∃ e : Fin 12 ≃ Fin 12, ∀ x ∈ W, (e x).val < 9 := by
  let P1 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => i.val < W.card)
  let P2 : Finset (Fin 12) := Finset.univ \ P1
  have hP1 : P1.card = W.card := card_prefix_eq W.card (by omega)
  have hP2 : P2.card = (Finset.univ \ W).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _), hP1]
  have e1 : ↥W ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(Finset.univ \ W) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  let f : Fin 12 → Fin 12 := fun x =>
    if h : x ∈ W then (e1 ⟨x, h⟩).val
    else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · simp only [f, dif_pos hx, dif_neg hy] at hxy
      have h1 := (e1 ⟨x, hx⟩).2
      have h2 := (Finset.mem_sdiff.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
      exact (h2 (hxy ▸ h1)).elim
    · simp only [f, dif_neg hx, dif_pos hy] at hxy
      have h1 := (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
      have h2 := (e1 ⟨y, hy⟩).2
      exact (h1 (hxy.symm ▸ h2)).elim
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩, fun x hx => ?_⟩
  change (f x).val < 9
  simp only [f, dif_pos hx]
  have := (Finset.mem_filter.mp (e1 ⟨x, hx⟩).2).2; omega

private inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

private def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

private def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

private def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 512) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 9, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 12)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 12 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 9 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

private theorem permuteMBits_eq (w x : Nat) (hx : x < 512) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

private theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)) = 511) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 9 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 9 → (e i).val < 9) := by
  have hlt_m : ∀ k < 9, posM w k < 9 := by
    intro k hk; by_contra hge
    have hbit : (511 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 9 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 9 → Fin 9 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (511 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 9 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 9 <;> by_cases hb : b.val < 9
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 9)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 9; simp [g, hi, f]; exact hlt_m i.val hi

private theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 9) (he : ∀ x : Fin 12, x.val < 9 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha9 : a.val < 9 := hdom a (mem_insert_self _ _)
    have hA9 : ∀ x ∈ A, x.val < 9 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha9, ih hA9]

private def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo12 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 1  => (c1  &&& x) == 0 && checkColorGo12 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 2  => (c2  &&& x) == 0 && checkColorGo12 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 3  => (c3  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11
      | 4  => (c4  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11
      | 5  => (c5  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11
      | 6  => (c6  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11
      | 7  => (c7  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11
      | 8  => (c8  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11
      | 9  => (c9  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11
      | 10 => (c10 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11
      | _  => (c11 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x)

private def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0

private def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11

private theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩

private theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

private theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
    {d : Fin 12}
    (hhead : (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf12 next i = d then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d ||| x
        else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 next i = colorOf12 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
        (if i = 0 then d else colorOf12 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf12 next (i - 1)) = (if j = 0 then d else colorOf12 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

private theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
    (h : checkColorGo12 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 code i = colorOf12 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf12 code i =
        if i = 0 then ⟨min 11 (code &&& 15), by omega⟩ else colorOf12 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf12]
      | succ k => simp [colorOf12_succ]
    simp only [hcol_eq]
    simp only [checkColorGo12] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd11 : 11 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → 11 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          by_contra hlt; have : n < 11 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd11
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd11]; exact h1 i hi

private theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hchk : checkColor12 blocks col = true) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 blocks) A → eligible12 (stateOf12 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs12.filter (quickFits blocks)
  have hspec := (checkColorGo12_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible12 (stateOf12 blocks) A → encode12 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf12, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode12_decode12 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair12_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs12 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode12_decode12 (hlt u hu), ← encode12_inter, count12_encode12]
      rw [Finset.inter_comm]
      exact hfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 12) → Fin 12 := fun A => colorOf12 col (ms.idxOf (encode12 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode12 A ∈ ms := hmem A hA
  have hmB : encode12 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode12 A)
  let j := ms.idxOf (encode12 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode12 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode12 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h; apply hne; apply encode12_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode12 A &&& encode12 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter12_nonzero_iff A B).mpr hmeet hdisj

private structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

private def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (count12 b)) 5

private theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 5)
    (hall : ∀ x ∈ blocks, k ≤ count12 x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ count12 y) → k ≤ l.foldl (fun acc b => min acc (count12 b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (count12 a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 5 hk hall

private def rowCands (blocks : List Nat) : List Nat :=
  let ms := minBlockSize blocks
  candList.filter (fun b => decide (count12 b ≤ ms) && quickFits blocks b)

private def rowsCount : Nat := 374

private def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 36
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)) == 511 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

private def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false

private theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

private def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 512) &&
  checkColor12 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

private def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r

private def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

private theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor12 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 512 < 4096)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 5)
    (hBdom : ∀ x ∈ B, x.val < 9)
    (hBmin : ∀ U ∈ stateOf12 row.blocks, B.card ≤ U.card)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 9 → (e x).val < 9) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 512 := hrow.1.1
  have hbm_lt : encode12 B < 512 := encode12_lt_of_dom hBdom
  have hb_in_cand : encode12 B ∈ candList :=
    mem_candList (encode12 B) hbm_lt (by rw [count12_encode12]; exact hB3) (by rw [count12_encode12]; exact hBmax)
  have hb_le_min : count12 (encode12 B) ≤ minBlockSize row.blocks := by
    rw [count12_encode12]
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 512 < 4096)
    have hmemU : decode12 u ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode12 u) hmemU
    rw [← count12_encode12 (decode12 u), encode12_decode12 hu_lt] at hc
    exact hc
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 512 < 4096)
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12]
    rw [Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_rc : encode12 B ∈ rowCands row.blocks :=
    List.mem_filter.mpr ⟨hb_in_cand, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hb_le_min, hb_qfits⟩⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 36) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 36) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 512 := hdst_row.1.1
        refine ⟨code >>> 36, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode12 B) hbm_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 512 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 512 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 512 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 512 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 512 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 512 < 4096))]
      · contradiction
  · contradiction

private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 5)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 9)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 9 → (g x).val < 9) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 5) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 9) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 9 → (g x).val < 9) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]; ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub'
        (fun X hX U hU => hge X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX) U hU)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 5 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBgdom : ∀ x ∈ Bg, x.val < 9 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hBgmin : ∀ U ∈ stateOf12 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      simp only [Bg, Finset.card_map]
      by_cases hAJ0 : A ∈ J0
      · exact hge B hB_sd A hAJ0
      · exact hB_min_sd A (Finset.mem_sdiff.mpr ⟨hJ'_sub hAJ', hAJ0⟩)
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgdom hBgmin hBgfit
    refine ⟨dest, hdest, dst, hdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdst_state, hstate]
    ext X
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨Y, rfl | ⟨A, hAJ', rfl⟩, rfl⟩
      · refine ⟨B, hBJ, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
      · refine ⟨A, hJ'_sub hAJ', ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
    · rintro ⟨A, hAJ, rfl⟩
      by_cases hAB : A = B
      · subst hAB; refine ⟨Bg, Or.inl rfl, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩
      · refine ⟨A.map g.toEmbedding, Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAB, hAJ⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[],0x45665432012b10719b28a913ba87789ab45687a9436500a78563412a3876540219,[0x1876543210,0x1876453210,0x1876435210,0x1876432510,0x1876432150,0x1876432105,0x1874653210,0x1874635210,0x1874632510,0x1874632150,0x1874632105,0x1874365210,0x1874362510,0x1874362150,0x1874362105,0x1874326510,0x1874326150,0x1874326105,0x1874321650,0x1874321605,0x1874321065,0x1847653210,0x1847635210,0x1847632510,0x1847632150,0x1847632105,0x1847365210,0x1847362510,0x1847362150,0x1847362105,0x1847326510,0x1847326150,0x1847326105,0x1847321650,0x1847321605,0x1847321065,0x1843765210,0x1843762510,0x1843762150,0x1843762105,0x1843726510,0x1843726150,0x1843726105,0x1843721650,0x1843721605,0x1843721065,0x1843276510,0x1843276150,0x1843276105,0x1843271650,0x1843271605,0x1843271065,0x1843217650,0x1843217605,0x1843217065,0x1843210765,0x1487653210,0x1487635210,0x1487632510,0x1487632150,0x1487632105,0x1487365210,0x1487362510,0x1487362150,0x1487362105,0x1487326510,0x1487326150,0x1487326105,0x1487321650,0x1487321605,0x1487321065,0x1483765210,0x1483762510,0x1483762150,0x1483762105,0x1483726510,0x1483726150,0x1483726105,0x1483721650,0x1483721605,0x1483721065,0x1483276510,0x1483276150,0x1483276105,0x1483271650,0x1483271605,0x1483271065,0x1483217650,0x1483217605,0x1483217065,0x1483210765,0x1438765210,0x1438762510,0x1438762150,0x1438762105,0x1438726510,0x1438726150,0x1438726105,0x1438721650,0x1438721605,0x1438721065,0x1438276510,0x1438276150,0x1438276105,0x1438271650,0x1438271605,0x1438271065,0x1438217650,0x1438217605,0x1438217065,0x1438210765,0x1432876510,0x1432876150,0x1432876105,0x1432871650,0x1432871605,0x1432871065,0x1432817650,0x1432817605,0x1432817065,0x1432810765,0x1432187650,0x1432187605,0x1432187065,0x1432180765,0x1432108765,0x2876543210,0x2876534210,0x2876532410,0x2876532140,0x2876532104,0x2876354210,0x2876352410,0x2876352140,0x2876352104,0x2876325410,0x2876325140,0x2876325104,0x2876321540,0x2876321504,0x2876321054,0x2873654210,0x2873652410,0x2873652140,0x2873652104,0x2873625410,0x2873625140,0x2873625104,0x2873621540,0x2873621504,0x2873621054,0x2873265410,0x2873265140,0x2873265104,0x2873261540,0x2873261504,0x2873261054,0x2873216540,0x2873216504,0x2873216054,0x2873210654,0x2837654210,0x2837652410,0x2837652140,0x2837652104,0x2837625410,0x2837625140,0x2837625104,0x2837621540,0x2837621504,0x2837621054,0x2837265410,0x2837265140,0x2837265104,0x2837261540,0x2837261504,0x2837261054,0x2837216540,0x2837216504,0x2837216054,0x2837210654,0x2832765410,0x2832765140,0x2832765104,0x2832761540,0x2832761504,0x2832761054,0x2832716540,0x2832716504,0x2832716054,0x2832710654,0x2832176540,0x2832176504,0x2832176054,0x2832170654,0x2832107654,0x2387654210,0x2387652410,0x2387652140,0x2387652104,0x2387625410,0x2387625140,0x2387625104,0x2387621540,0x2387621504,0x2387621054,0x2387265410,0x2387265140,0x2387265104,0x2387261540,0x2387261504,0x2387261054,0x2387216540,0x2387216504,0x2387216054,0x2387210654,0x2382765410,0x2382765140,0x2382765104,0x2382761540,0x2382761504,0x2382761054,0x2382716540,0x2382716504,0x2382716054,0x2382710654,0x2382176540,0x2382176504,0x2382176054,0x2382170654,0x2382107654,0x2328765410,0x2328765140,0x2328765104,0x2328761540,0x2328761504,0x2328761054,0x2328716540,0x2328716504,0x2328716054,0x2328710654,0x2328176540,0x2328176504,0x2328176054,0x2328170654,0x2328107654,0x2321876540,0x2321876504,0x2321876054,0x2321870654,0x2321807654,0x2321087654,0x3876543210,0x3876542310,0x3876542130,0x3876542103,0x3876524310,0x3876524130,0x3876524103,0x3876521430,0x3876521403,0x3876521043,0x3876254310,0x3876254130,0x3876254103,0x3876251430,0x3876251403,0x3876251043,0x3876215430,0x3876215403,0x3876215043,0x3876210543,0x3872654310,0x3872654130,0x3872654103,0x3872651430,0x3872651403,0x3872651043,0x3872615430,0x3872615403,0x3872615043,0x3872610543,0x3872165430,0x3872165403,0x3872165043,0x3872160543,0x3872106543,0x3827654310,0x3827654130,0x3827654103,0x3827651430,0x3827651403,0x3827651043,0x3827615430,0x3827615403,0x3827615043,0x3827610543,0x3827165430,0x3827165403,0x3827165043,0x3827160543,0x3827106543,0x3821765430,0x3821765403,0x3821765043,0x3821760543,0x3821706543,0x3821076543,0x3287654310,0x3287654130,0x3287654103,0x3287651430,0x3287651403,0x3287651043,0x3287615430,0x3287615403,0x3287615043,0x3287610543,0x3287165430,0x3287165403,0x3287165043,0x3287160543,0x3287106543,0x3281765430,0x3281765403,0x3281765043,0x3281760543,0x3281706543,0x3281076543,0x3218765430,0x3218765403,0x3218765043,0x3218760543,0x3218706543,0x3218076543,0x3210876543]⟩) (.leaf ⟨[480,13,84,138,145,262,280],0x12342aa493080b7ba56694539605478165487654200332211,[0x13e876532140,0x135875643120,0x140876542130]⟩)) (.leaf ⟨[84,176,259,296,448],0x120456b455310b383ab779a846879ba61a2867450398726543002112,[0xc6875634201,0xc6875634210,0xce753684102,0xce753684120,0xc7764851302,0xc7764851320,0xcf867425013,0xcf867425031,0xd4658732014,0xd4658732041,0xd8786351402,0xd8786351420,0xd3786425013,0xd3786425031,0xc3786534210]⟩)) (.node (.node (.leaf ⟨[35,84,152,224],0x102204431a5b3939b785ab67a9165b6587a4a785643029876524300211,[0x7b865274301,0x7b865274310,0x78865724310,0x7e867425103,0x7e867425130,0x7e876421503,0x7e876421530,0x85168472503,0x85168472530,0x85186475203,0x85186475230,0x7f276385410,0x86176583204,0x86176583240,0x80367842510,0x80376845210,0x83465873210,0x87278651304,0x87278651340,0x82378645210,0x87287653104,0x87287653140,0x82387642510]⟩) (.leaf ⟨[480,7,73,82,140,145,266,276],0x122bab193a4a3859069875467354856417654213322100,[0x162876543210]⟩)) (.leaf ⟨[133,168,208,262,280,352],0x2154b65a84201a937867658a36754189376254987654031320102,[0x116763458021,0x116764385021,0x116765834021,0x10d564783102,0x10d654873120,0x10e543872610,0x116768543021,0x10d567438102,0x10d658437120,0x10e548327610]⟩))) (.node (.node (.node (.leaf ⟨[35,76,112],0x103401342a62b38265978ba217a95046b768935987654320a98765432011,[0x3e875361402,0x3e875361420,0x3e875364102,0x3e875364120,0x43826413705,0x43826413750,0x43826417305,0x43826417350,0x40835671024,0x40835671042,0x40836572410,0x40836574210,0x41845732610,0x41845736210,0x41847531026,0x41847531062,0x43286413705,0x43286413750,0x43286417305,0x43286417350,0x40385671024,0x40385671042,0x40386572410,0x40386574210,0x41485732610,0x41485736210,0x41487531026,0x41487531062,0x44326841057,0x44326841075,0x44328645710,0x44328647510,0x45547683210,0x46547861032,0x46548763210]⟩) (.leaf ⟨[52,97,138,196,290,328,400],0x123b441bb5369a7a3072a956768548764529876540312100321,[0x15b657402381,0x15c468307512,0x15c853462071,0x15d875346120,0x146548372160,0x157856421703]⟩)) (.leaf ⟨[480,49,76,152,266,276],0x3145b325a416b250a957086a706489237165987642510241330,[0xf0876542310,0xeb856732410,0xf3867534210,0xf5867543210,0xf6786543210,0xed786542301,0xf7786543210]⟩)) (.node (.node (.leaf ⟨[480,35,76,148,280],0x2031ba3196454a2b0176a74657685989674250398765342032110,[0xa3768542103,0xa3768542130,0xa3786524103,0xa3786524130,0xa3876521403,0xa3876521430]⟩) (.leaf ⟨[284,480,38,49,69,74,137,146,259],0x34554309220aa201a9371856814967876253454310,[]⟩)) (.leaf ⟨[340,424,26,38,97,145,194],0x34b2430a9185b02a185960462735751687652102434310,[0x131874536210,0x132876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[248,69,134],0x133204ba9b49a21586a217645a78465389675341987654320210,[0x25876435210,0x25876453210,0x25876543210,0x26087654321,0x27168547203,0x27186547230,0x28276548310,0x27168574203,0x27186574230,0x28276584310,0x27168754203,0x27186754230,0x28276854310,0x29178654230,0x29187654203]⟩) (.leaf ⟨[49,82,164,200,268,352,400],0x230b324ba1695147a50987687650a41876539876542101043223,[0x148875642301,0x148876543210,0x146657834210,0x146658732401,0x14d785463210,0x14e876543210]⟩)) (.leaf ⟨[284,480,35,74,133,146],0x23043b59aa421a9058639174568154765808765140133202,[0xe3876453210]⟩)) (.node (.node (.leaf ⟨[225,326,408,42,52],0x4b3a0139b232185a916947568250765408764513243210,[0x8d876325410,0x8d876352140]⟩) (.leaf ⟨[7,25,98,176,200,296,336,388],0x4120aba9550a35668997021387568376215768532143210440,[]⟩)) (.leaf ⟨[112,133,168,266,276,448],0x210b539473150a67a3b6694754689537895634057a684901012122,[0x12a875361402,0x12c684375201,0x12a785634120,0x12c864732510,0x130876543210,0x124768241530,0x124678425103,0x11d658327410,0x11f685271340,0x11f865723104]⟩))) (.node (.node (.node (.leaf ⟨[102,408,161,321],0x20140313b6ba55a97b583496743a956701786541087265431022,[0x5c875426130,0x5c875426310,0x5c875462130,0x5c875462310]⟩) (.leaf ⟨[67,112,133,168,266,276,448],0x1025ab74343760a3b956a5960386547864573097865430121221,[0x15f486275103,0x15f846721530,0x159658327410,0x159685372140,0x159865731204]⟩)) (.leaf ⟨[480,25,82,140,266,276],0x23453a0b1109410b56478a56979256a78654987654301103322,[0x103876532410,0xff867523140,0xff876532410,0xea856721430,0x100867532410,0x100876523140]⟩)) (.node (.node (.leaf ⟨[480,73,148,262,280],0x2015b234a4a5139b046785376796850a786125498765431013220,[0xad876543210,0xb7876542310,0xb4875631402,0xb5865734120,0xa0865724310,0x9f865743102,0xa3875643210,0xa4867542130,0xb8876531420,0xb9876534120]⟩) (.leaf ⟨[56,70,73,133,146,224,259,292,336,392],0x3019a5a9b68a1292085764576086451742652130031324,[]⟩)) (.leaf ⟨[480,11,49,76,148,262,280],0x120b2a6b90453a44917a38569675783260587654300432211,[0x13b867543120]⟩)))))
private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[31],0x129b0ba94a976036a58b218735478326418741532536812764532190,[0x4765432108,0x4765432180,0x4765432810,0x4765438210,0x4765483210,0x5821065437,0x5821065473,0x5821065743,0x5821067543,0x5821076543,0x5281065437,0x5281065473,0x5281065743,0x5281067543,0x5281076543,0x5218065437,0x5218065473,0x5218065743,0x5218067543,0x5218076543,0x5210865437,0x5210865473,0x5210865743,0x5210867543,0x5210876543,0x6321087654,0x7871054326,0x7871054362,0x7871054632,0x7871056432,0x7871065432,0x7817054326,0x7817054362,0x7817054632,0x7817056432,0x7817065432,0x7810754326,0x7810754362,0x7810754632,0x7810756432,0x7810765432,0x8821076543,0x7187054326,0x7187054362,0x7187054632,0x7187056432,0x7187065432,0x7180754326,0x7180754362,0x7180754632,0x7180756432,0x7180765432,0x8281076543,0x7108754326,0x7108754362,0x7108754632,0x7108756432,0x7108765432,0x8218076543,0x8210876543]⟩) (.leaf ⟨[480,13,81,138,148,262,280],0x23053a1a70914596487a65407865391276587465101403322,[0x13f876542130,0x13b875643210]⟩)) (.leaf ⟨[52,200,259,336,416],0x2014b6304135b5976a78a9876596b574378a56340157368491010222,[0xc9876543201,0xc9876543210,0xd0756384102,0xd0756384120,0xd0765834102,0xd0765834120,0xd0738561402,0xd0738561420,0xd6658742103,0xd6658742130,0xd0783651402,0xd0783651420,0xd6685472103,0xd6685472130,0xc4876543210]⟩)) (.node (.node (.leaf ⟨[100,131,168,208],0x201102654a43b9ba733ba46a7856276983548967a50319836547101022,[0x7c873615402,0x7c873615420,0x7c876351402,0x7c876351420,0x7e874365012,0x7e874365021,0x78876453210,0x7d864752103,0x7d864752130,0x7d867425103,0x7d867425130,0x86087632514,0x86087632541,0x87184627035,0x87184627053,0x80285736410,0x87186472035,0x87186472053,0x80287563410,0x81385476210,0x88176824305,0x88176824350,0x83385764210,0x88178642305,0x88178642350,0x83387546210,0x84486532710]⟩) (.leaf ⟨[88,100,148,168,259,268,304,448],0x1246931a5a0a3824679587365498071298746502121036543,[]⟩)) (.leaf ⟨[88,133,168,262,304,448],0x12034b5a44210ba8b7967685a36745089376542987653140021123,[0x116785436201,0x116875463210,0x117875643210,0x118876543210,0x10f678524103,0x10f768542130,0x110658732410,0x113685372140,0x113865327104]⟩))) (.node (.node (.node (.leaf ⟨[67,76,112],0x12210543b654a983a4037698b6582704a967b5987516432a98765143210,[0x3f876251403,0x3f876251430,0x3f876254103,0x3f876254130,0x3f876521403,0x3f876521430,0x3f876524103,0x3f876524130,0x41827104635,0x41827104653,0x41827106435,0x41827106453,0x41827461035,0x41827461053,0x41827463510,0x41827465310,0x41827641035,0x41827641053,0x41827643510,0x41827645310,0x41287104635,0x41287104653,0x41287106435,0x41287106453,0x41287461035,0x41287461053,0x41287463510,0x41287465310,0x41287641035,0x41287641053,0x41287643510,0x41287645310,0x46108543267,0x46108543276,0x46108546732,0x46108547632,0x46108675432,0x46108765432,0x47768543210]⟩) (.leaf ⟨[14,97,162,208,304,324,392],0x136ba245469a14ba07285643927568765a39871650423021031,[0x148465781032,0x148647581302,0x156765483102,0x157687431502,0x157864731052]⟩)) (.leaf ⟨[240,44,70,73,133,138],0x12234619a45a93a585487a9062783069671438765210543210,[0xe9876542130,0xf8865743210,0xf9087654321,0xf7078653214,0xf7087653241,0xf5078653421,0xf5087654321,0xfa078654312,0xfa087654321]⟩)) (.node (.node (.leaf ⟨[480,76,148,259,280],0x20156ab521343b9608727a546a764589376450198765143012320,[0x9d876532401,0x9d876532410,0x9f857634201,0x9f857634210,0x9f875643201,0x9f875643210,0xa4768543102,0xa4768543120,0xa4786534102,0xa4786534120]⟩) (.leaf ⟨[480,41,50,76,81,138,148,262,280],0x23443215a519ba1098607960378648756210154332240,[]⟩)) (.leaf ⟨[308,456,14,82,97,145,162],0x53a429048607192a149305628563761587632103542410,[0x133876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[496,11,268],0x10b423302239648765a546723ba17654896745023987654302011,[0x26865472301,0x26865472310,0x26865742301,0x26865742310,0x26867542301,0x26867542310,0x26876542301,0x26876542310]⟩) (.leaf ⟨[50,104,152,196,261,336,416],0x24034a5a9b560657921785813760a31827659876135401024324,[0x149487653210,0x145378546210,0x14c748563210,0x14c784653210,0x144854763120]⟩)) (.leaf ⟨[332,432,19,98,138,193],0x41321a5a90683946275a0563982651750638765210321404,[0xe3865743210,0xe4865734210]⟩)) (.node (.node (.leaf ⟨[142,240,19,37,73],0x2344bab3280a929085a9031867258176546751347610543210,[0x8e083572641,0x8e085376241,0x8e083752461,0x8e085736421,0x8e087354261,0x8e087534621,0x8f087654321]⟩) (.leaf ⟨[21,26,35,73,100,134,168,208],0x122108b9ab8a99a38a9834456754762674507654120313210,[0x169063527841,0x169065874321,0x169068342571,0x169086345217]⟩)) (.leaf ⟨[112,137,194,280,324,416],0x12045154a7b43290a67b3567a78654089376541987654320032211,[0x127876521430,0x120867315420,0x129675483021,0x122856473201,0x11a758461320,0x123675831042,0x124865742301,0x10f765831420,0x11c765834120,0x10e765834210,0x112785462310,0x125876531042]⟩))) (.node (.node (.node (.leaf ⟨[120,19,37,70],0x1223b3b4a51a98b53176a84279561a807654967054287650433210,[0x5d805764213,0x5d807564231,0x5d807654321,0x5e806574321,0x5e806754231,0x5e807654213,0x5d085764213,0x5d087564231,0x5d087654321,0x5e086574321,0x5e086754231,0x5e087654213,0x5f106875324,0x5f108675342,0x5f108765432,0x60108765432,0x61107685243,0x61107865423,0x61108765432]⟩) (.leaf ⟨[284,480,38,49,69,74,137,146],0x2344320baa0969017825874956381567615042343210,[0x160876543210]⟩)) (.leaf ⟨[480,11,82,148,261,280],0x12046ab240493b79a56638752a9165478356408765304023211,[0xee876541320,0xf0875643201,0xef865742103,0xfb768534210]⟩)) (.node (.node (.leaf ⟨[480,49,82,148,280],0x1231b2b573a4a9650b786128947650a438765198764532043210,[0xa7587640321,0xa7857643021,0xa7875643201,0xa7876543210,0x9e576840321,0x9e756843021,0x9e765843201,0x9e578640312,0x9e758643012,0x9e768543210,0x9e587640132,0x9e785643102,0x9e786543120,0x9e857641032,0x9e875641302,0x9e876541320]⟩) (.leaf ⟨[69,82,104,131,152,164,262,265,304,448],0x2133a5a1b49a5480899067603565701874650124243321,[]⟩)) (.leaf ⟨[480,44,88,131,148,265,274],0x1234ba359b24a410956608496715780625487635403221130,[0x137765842013,0x136678524301,0x138678541320]⟩)))))
private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[15],0x9443032712a1b0b78a561ba96505628973465b7a9437856b412816543270,[0x9875432106,0x9875432160,0x9875432610,0x9875436210,0x9857432106,0x9857432160,0x9857432610,0x9857436210,0x9854732106,0x9854732160,0x9854732610,0x9854736210,0x9854372106,0x9854372160,0x9854372610,0x9854376210,0xa876543210,0x9587432106,0x9587432160,0x9587432610,0x9587436210,0x9584732106,0x9584732160,0x9584732610,0x9584736210,0x9584372106,0x9584372160,0x9584372610,0x9584376210,0xa786543210,0x9548732106,0x9548732160,0x9548732610,0x9548736210,0x9548372106,0x9548372160,0x9548372610,0x9548376210,0xa768543210,0x9543872106,0x9543872160,0x9543872610,0x9543876210,0xa765843210,0xa765483210,0xb876104325,0xb876104352,0xb876104532,0xb876105432,0xb871604325,0xb871604352,0xb871604532,0xb871605432,0xb871064325,0xb871064352,0xb871064532,0xb871065432,0xc872106543,0xb817604325,0xb817604352,0xb817604532,0xb817605432,0xb817064325,0xb817064352,0xb817064532,0xb817065432,0xc827106543,0xb810764325,0xb810764352,0xb810764532,0xb810765432,0xc821706543,0xc821076543,0xb187604325,0xb187604352,0xb187604532,0xb187605432,0xb187064325,0xb187064352,0xb187064532,0xb187065432,0xc287106543,0xb180764325,0xb180764352,0xb180764532,0xb180765432,0xc281706543,0xc281076543,0xb108764325,0xb108764352,0xb108764532,0xb108765432,0xc218706543,0xc218076543,0xc210876543]⟩) (.leaf ⟨[480,13,19,38,74,148,280],0x2331a1294b15a869054a5461785699674587654232332100,[]⟩)) (.leaf ⟨[67,176,276,296,448],0x10256134b2b470a84a67b79658a387651893726504987a5432003211,[0xd7832765401,0xd7832765410,0xc8853674102,0xc8853674120,0xc8853761402,0xc8853761420,0xc3867325410,0xbe758364210,0xbe758632410,0xd3786351402,0xd3786351420,0xd3786534102,0xd3786534120,0xbd786543210]⟩)) (.node (.node (.leaf ⟨[7,200,336,416],0x12430345ab36ab7b7a607689452198765438967a51329876b43212100,[0x7f548276103,0x7f548276130,0x7f548276310,0x7f584726103,0x7f584726130,0x7f584726310,0x7f854762103,0x7f854762130,0x7f854762310,0x79875643210,0x82548732106,0x82548732160,0x82548732610,0x82584372106,0x82584372160,0x82584372610,0x82854327106,0x82854327160,0x82854327610]⟩) (.leaf ⟨[7,26,112,168,196,292,328,400],0x213092b0a3a9567a4675041876875631498476521354321020,[]⟩)) (.leaf ⟨[42,84,97,134,176,200],0x2300324b5ab4a969481a9576843a16750871654987126540103322,[0x119876425310,0x119874652130,0x10c875463102,0x11a086734251,0x11a087643521,0x11b087546132,0x11c186427530,0x11b085764312,0x11c184672350,0x11d185476320,0x11e175842630,0x11e178524360,0x11f087654213]⟩))) (.node (.node (.node (.leaf ⟨[7,152,224],0x1351b472334022ba0754986ba68758294a671398765a321a98765432100,[0x40843726105,0x40843726150,0x40843726510,0x40843762105,0x40843762150,0x40843762510,0x40847326105,0x40847326150,0x40847326510,0x40847362105,0x40847362150,0x40847362510,0x44473258106,0x44473258160,0x44473258610,0x44473285106,0x44473285160,0x44473285610,0x44475832106,0x44475832160,0x44475832610,0x42564837210,0x42564873210,0x44478532106,0x44478532160,0x44478532610,0x42568437210,0x42568473210,0x46685432107,0x46685432170,0x46685432710]⟩) (.leaf ⟨[42,97,134,208,304,324,392],0x13b4026461a4b57a297a2563986548765439876541023210130,[0x15c875324610,0x15c647580132,0x148648371502,0x155763584102,0x145853276410,0x15e876523140]⟩)) (.leaf ⟨[480,11,84,152,268,274],0x30145a5262091486a57b6275a93768741605987645210210433,[0xf0867523410,0xea867532410,0xef876543120,0xfb876534210,0xf9786542310]⟩)) (.node (.node (.leaf ⟨[240,7,41,74,140],0x30120314bab5494ba1a2986974596870547826590876592121033,[0xa6076854213,0xa6078654231,0xa6087654321,0xa7087654321,0xa8067854132,0xa8076854312,0xa8068754123,0xa8078654321,0xa8086754213,0xa8087654231]⟩) (.leaf ⟨[480,7,56,73,82,140,145,266,276],0x233ba129498a47580956814656715276513244332100,[]⟩)) (.leaf ⟨[340,424,14,98,146,193,259],0x524ba509a1399084815327467632461087632014532510,[0x132874365210,0x132847632510,0x133865743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[496,131,268],0x463ba2351a3612721b5048768796435987654320a98765432110,[0x27765481302,0x27765481320,0x27765483102,0x27765483120,0x27765841302,0x27765841320,0x27765843102,0x27765843120,0x27768541302,0x27768541320,0x27768543102,0x27768543120]⟩) (.leaf ⟨[112,168,196,261,290,328,400],0x2405bab523650967491785813706a31876259876153401042432,[0x14c856437120,0x146856427310,0x14c865473120,0x146865472310,0x147876354201,0x144854376120,0x143865374210,0x14f768534210,0x14f786543210]⟩)) (.leaf ⟨[340,424,14,97,145,194],0x12a329038451507b936a4065964527856418765210243310,[0xe1875643210,0xe5876543210]⟩)) (.node (.node (.leaf ⟨[284,480,35,74,146],0x31241ab43a592a809465506748756217605498765412021303,[0x90867534210,0x91857463210,0x90876543210,0x91875436210]⟩) (.leaf ⟨[13,82,100,152,162,276,296,448],0x124a0b4aa5939473566184276586375498762154032110023,[0x166632785401,0x16a876543210]⟩)) (.leaf ⟨[168,208,265,274,352,388],0x23064a5b44121390687a7685ba5764089176543987654120102332,[0x12e875432610,0x125872416530,0x125874261503,0x11e873265410,0x125865734012,0x113864713502,0x11f875623410,0x11e864753102,0x112864752310,0x125867543021,0x11f876532401,0x113867431520,0x11e867435120,0x112867425301,0x12d786543021]⟩))) (.node (.node (.node (.leaf ⟨[240,7,74,140],0x20110256b343ab3b49a9586a9754748650387654a19874a61031022,[0x62876453210,0x62876543210,0x63087654321,0x64087564321,0x65178563240,0x65187563420,0x66187564320,0x64087654321,0x65178653240,0x65187653420,0x66187654320,0x67078654231,0x68178653420,0x67087654321,0x68187653240]⟩) (.leaf ⟨[340,424,26,38,97,145,194,259],0x45aa5403919820792133865873426107620132545410,[0x160874536210]⟩)) (.leaf ⟨[480,19,133,152,266,276],0x2304bab4503118956483a527679865491765408765401130322,[0x100875631420,0x100785634102,0xfb875643210,0x100876531420,0x100786534102,0xfb876543210]⟩)) (.node (.node (.leaf ⟨[240,69,74,131,140],0x122106ab5b95634894398a53716967325784a610876452043210,[0xa1876451320,0xa1876453102,0xa1876541320,0xa1876543102,0xb3087652431,0xb3087654213,0xb9078561324,0xb9078563142,0xb9087563412,0xb9087564321,0xb9078651324,0xb9078653142,0xb9087653412,0xb9087654321]⟩) (.leaf ⟨[56,84,98,138,164,193,262,289,328,400],0x2034abb9aa855641499086574716587165040132213032,[0x174746528310,0x174764582130]⟩)) (.leaf ⟨[480,41,81,138,148,262,280],0x230b3265a1494180a47a95696752078136587654101432230,[0x13a865742130,0x13a867524310]⟩)))))
private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[7],0x4328082b13ba70ba9356a9746505619784b658a9413274563182a1765492830,[0xd876532104,0xd876532140,0xd876532410,0xd876352104,0xd876352140,0xd876352410,0xd876325104,0xd876325140,0xd876325410,0xe876543210,0xd873652104,0xd873652140,0xd873652410,0xd873625104,0xd873625140,0xd873625410,0xe875643210,0xd873265104,0xd873265140,0xd873265410,0xe875463210,0xe875436210,0xd837652104,0xd837652140,0xd837652410,0xd837625104,0xd837625140,0xd837625410,0xe857643210,0xd837265104,0xd837265140,0xd837265410,0xe857463210,0xe857436210,0xd832765104,0xd832765140,0xd832765410,0xe854763210,0xe854736210,0xe854376210,0xd387652104,0xd387652140,0xd387652410,0xd387625104,0xd387625140,0xd387625410,0xe587643210,0xd387265104,0xd387265140,0xd387265410,0xe587463210,0xe587436210,0xd382765104,0xd382765140,0xd382765410,0xe584763210,0xe584736210,0xe584376210,0xd328765104,0xd328765140,0xd328765410,0xe548763210,0xe548736210,0xe548376210,0xe543876210]⟩) (.leaf ⟨[480,13,19,74,148,262,280],0x24054a0131396a8a926535670761538756198765041044322,[]⟩)) (.leaf ⟨[164,200,259,352,400],0x20175454b4b213ab0687a798623a8675489376540198765431010232,[0xca786514302,0xca786514320,0xcf783561402,0xcf783561420,0xcf785364102,0xcf785364120,0xc3785463210,0xd1765814203,0xd1765814230,0xd4864751203,0xd4864751230,0xbe865743210,0xd1768512403,0xd1768512430,0xd4867452103,0xd4867452130,0xbe867542310,0xbf876524310]⟩)) (.node (.node (.leaf ⟨[49,82,164,200],0x124103b4963b225387b6a327a9b658967542a78564309876541320110,[0x7b821640537,0x7b826145073,0x7b862415703,0x7b864217530,0x7c843276510,0x7c834726150,0x7c837421605,0x7c873241065,0x85235481076,0x85253841706,0x89265431870,0x89264538107,0x85258347160,0x85285437610,0x86354680712,0x86356487021,0x86345860172,0x86365847201,0x86348561027,0x86368542710,0x88468753210,0x86384651207,0x86386452170,0x88486573120]⟩) (.leaf ⟨[88,100,148,168,261,266,304,448],0x2304baa3209416961587675805419827698765431010325432,[0x164745683210,0x164754863210,0x164768453210,0x164786543210]⟩)) (.leaf ⟨[76,131,176,276,296,448],0x10346a649275b2487084a52763a657891736504987165340032121,[0x11a852476301,0x11a852476310,0x11a852743601,0x11a852743610,0x11b867351402,0x11b867351420,0x11b867534102,0x11b867534120]⟩))) (.node (.node (.node (.leaf ⟨[7,56,448],0x63394ab21a9b25a9751763296874525b8761437815634a287a254391000,[0x45548327106,0x45548327160,0x45548327610,0x45548372106,0x45548372160,0x45548372610,0x45548732106,0x45548732160,0x45548732610,0x45584327106,0x45584327160,0x45584327610,0x45584372106,0x45584372160,0x45584372610,0x45584732106,0x45584732160,0x45584732610,0x45854327106,0x45854327160,0x45854327610,0x45854372106,0x45854372160,0x45854372610,0x45854732106,0x45854732160,0x45854732610]⟩) (.leaf ⟨[74,97,134,176,276,296,448],0x12045134bb2469a0a9673865a765408637549876524100231231,[0x15c856724301,0x15c784651230,0x155764835102,0x14c786425013,0x14b867513042]⟩)) (.leaf ⟨[480,41,82,148,262,280],0x132ab42a519348b506a6478792650875613987653410143220,[0xfc867541320,0xf7867534210,0xfc876541230,0xf7876534120]⟩)) (.node (.node (.leaf ⟨[480,14,19,148,280],0x20334a5191084b1b54767a6435a758638976a40982765a0110322,[0xa9785642301,0xa9875643201,0xa9786542301,0xa9876543201,0xaa786543201,0xaa876542301]⟩) (.leaf ⟨[480,44,49,69,82,131,152,266,276],0x1233baa29491548057984580616703576520413423120,[]⟩)) (.leaf ⟨[300,464,19,74,97,133,162],0x340b4a5a38290581964217659815267510762502414303,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[496,259,268],0x1245b31a2b4b3967376098158a65741987652430a98765243210,[0x29865471302,0x29865471320,0x29865473102,0x29865473120,0x29865741302,0x29865741320,0x29865743102,0x29865743120,0x29867541302,0x29867541320,0x29867543102,0x29867543120,0x29876541302,0x29876541320,0x29876543102,0x29876543120]⟩) (.leaf ⟨[82,164,200,259,268,352,400],0x23065ab351a4512069849675a786284176059876534101032243,[0x14b875362410,0x14d875364210,0x14c847625301,0x146847615230,0x14e876543210,0x144865743210,0x14f867423501]⟩)) (.leaf ⟨[308,456,13,82,162,259],0x1239a2304a9b1375487a576298652765018746051243310,[0xe5857643201,0xe5875463201]⟩)) (.node (.node (.leaf ⟨[308,456,13,82,162],0x31b2a4029508b1266954a60537536487654198765341032210,[0x92857643201,0x92875463201,0x93876543210]⟩) (.leaf ⟨[112,146,168,196,276,290,328,385],0x124ba649258517364a3077954687645098376541201323210,[0x166783260541,0x166873625041,0x166786325401,0x169786325410,0x16b765483210,0x16b675842310,0x16b768542130]⟩)) (.leaf ⟨[69,138,176,276,296,448],0x120b5454b3264ba80a94a7156738650893176549876a2340032121,[0x127684572310,0x121862475301,0x128673845120,0x11a761843520,0x11b786451230,0x111758364210,0x10f786534120,0x12e876534120]⟩))) (.node (.node (.node (.leaf ⟨[240,37,74,140],0x20114a43295b933568ba32805746794065a78561439876541301220,[0x69876543210,0x5d875462310,0x5d874563201,0x6a876543210,0x6b087654321,0x65087653421,0x65086754312,0x6c175862403,0x6c178564230,0x6d285673401,0x6d286574310,0x6e167854230,0x6f276854310,0x6e168752403,0x6f278653401,0x70186753402,0x70187654320]⟩) (.leaf ⟨[308,456,14,82,97,145,162,259],0x23a539058407691185a4623964237108720143652510,[]⟩)) (.leaf ⟨[480,25,140,146,266,276],0x4015ba279102358b658073651a2467893765987653210321044,[0x104876532410,0x101785632140,0x101875632410,0xf9875621430,0x101786532140,0x101876532410,0xf9876521430]⟩)) (.node (.node (.leaf ⟨[480,7,152,266,276],0x20154a4b9103b74a52868a6753957604738651498765430110322,[0xb1875624031,0xa2865724310,0xb1875642301,0xa2865742130,0xb1876524031,0xa2867524310,0xb1876542301,0xa2867542130]⟩) (.leaf ⟨[73,82,100,133,152,162,259,276,296,448],0x1324ab9bab590485076a90684576540876540213132321,[0x174867215430,0x174876542103]⟩)) (.leaf ⟨[480,41,88,131,148,268,274],0x120b2164a3b54390a859675a9461783260587654304321120,[0x138875631420,0x138768523401,0x13c867541320]⟩)))))
private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[271,496],0x53443202bb0a9a0a89198634561732547614523876543210,[]⟩) (.leaf ⟨[480,13,19,138,148,262,280],0x40150aa592b53a26248719865937067863187362103210544,[]⟩)) (.leaf ⟨[224,259,292,328,400],0x30164550445ab691a387278946a26875389276105498762540121033,[0xd9837615402,0xd9837615420,0xd9873651402,0xd9873651420,0xd9876354102,0xd9876354120,0xc4876354210,0xd2846715203,0xd2846715230,0xd2864751203,0xd2864751230,0xbf864753210,0xd2847612503,0xd2847612530,0xd2867452103,0xd2867452130,0xbf867452310,0xd2874621503,0xd2874621530,0xd2876425103,0xd2876425130,0xbf876425310]⟩)) (.node (.node (.leaf ⟨[67,140,336,416],0x1345234862b726a37a9b8b149576a7684518907645239876504321001,[0x85537180426,0x85537180462,0x85537184026,0x85537184062,0x85573812604,0x85573812640,0x85573816204,0x85573816240,0x7f735681024,0x7f735681042,0x7f753862410,0x7f753864210,0x80548732610,0x80548736210,0x80584371026,0x80584371062,0x87854321706,0x87854321760,0x87854327106,0x87854327160]⟩) (.leaf ⟨[50,104,152,196,259,268,336,416],0x24039ab421a9058a7676581372531870698764351010425324,[0x164856374210,0x164865734210]⟩)) (.leaf ⟨[52,200,259,268,336,416],0x30145610424bba5872a859764a6857982760514879654021210333,[0x11f825167403,0x11f825167430,0x11f852617403,0x11f852617430,0x11f827145603,0x11f827145630,0x11f857642103,0x11f857642130,0x11f872415603,0x11f872415630,0x11f875462103,0x11f875462130]⟩))) (.node (.node (.node (.leaf ⟨[496,270,69,137],0x2342b14a319ab1ba5780524698753967543287654103210,[0x48876453210,0x48876543210]⟩) (.leaf ⟨[70,97,138,176,276,296,448],0x3104152b65aba9702a7758466894509627458746591200231331,[0x15d874625310,0x15d784652130,0x156763854102,0x147758364210,0x158786531402,0x158876513042]⟩)) (.leaf ⟨[480,82,133,152,266,276],0x301ba34ba129248506779563a54760872651987651420241330,[0xf3876542130,0xeb876541320,0xf6786534120,0xed875643210,0xf4876543210,0xfd786543120,0xfa867543210]⟩)) (.node (.node (.leaf ⟨[480,14,67,148,280],0x1241a2396a3347b5876a64751795648876542398076543221100,[0xab685731402,0xab865734102,0xac765842103,0xa6765842130,0xad786524103,0xad876521403]⟩) (.leaf ⟨[88,100,133,138,176,259,276,296,448],0x1234ba549321098607a65786195076348746250032112354,[]⟩)) (.leaf ⟨[308,456,11,82,97,145,162],0x51223a9154690a360834762a9463178062876104321505,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[195,332,432],0x1243051324a3b966a83a946059674507856142387654132210,[0x2a876251403,0x2a876251430,0x2a876254103,0x2a876254130,0x2a876521403,0x2a876521430,0x2a876524103,0x2a876524130]⟩) (.leaf ⟨[7,98,176,200,296,336,388],0x4315a5b9b162a5790a716328765484276359876354200432101,[0x150876543210,0x142437685120,0x142764385210]⟩)) (.leaf ⟨[340,424,73,98,133,146],0x2314320ba1594b08a4756903964257856418765410233210,[0xe0854327610,0xe0854763201,0xe6876543210]⟩)) (.node (.node (.leaf ⟨[368,396,42,145,194],0x3125430ba4192584b64a056279036587691498765142023310,[0x90874326510,0x8e865372410,0x94865734210,0x92867352410,0x95867435210,0x96876543210]⟩) (.leaf ⟨[82,104,140,176,266,276,289,448],0x312a544152ab09a78664755087696075487965402103122313,[0x16a876154320,0x16b854376210,0x169765843210,0x16c768345210,0x16c786354120]⟩)) (.leaf ⟨[82,168,196,265,352,400],0x2305424b57a6b5403a717946a18765089167354987651420103322,[0x128876542310,0x122687425310,0x123785462301,0x11c685274310,0x123856734012,0x11b756824301,0x11b658732410,0x110864753102,0x111865742310,0x125786452031,0x113867451320]⟩))) (.node (.node (.node (.leaf ⟨[240,41,74,140],0x1324b51483ba54267b921850967a90685a78365419876a43203210,[0x62876543210,0x5d847653021,0x5d874653201,0x5d876453210,0x5e865743210,0x5e867543201,0x5e876543021,0x66068754132,0x66086754312,0x66087654321,0x6d076854213,0x6d078654231,0x6d087654321,0x71376584210,0x6f067854132,0x6f076854312,0x6f068754123,0x6f078654321,0x6f086754213,0x6f087654231]⟩) (.leaf ⟨[480,50,76,81,138,148,262,280],0x341b4325a5291a2098a0567604876198763512025144330,[0x161786542310,0x161876543210]⟩)) (.leaf ⟨[480,38,84,152,266,273],0x12042b341b5469a0a9573864a63570876534987621540312120,[0xfe876543210,0xf3865734012,0x105867531042,0xfc768543102,0x106786542031,0xf3786541302]⟩)) (.node (.node (.leaf ⟨[480,133,152,266,276],0x30154a4651232a860983b5476a764508927645198765142023130,[0xb2876543210,0xb8875643210,0xb6875631420,0xb6785634102,0xa5875624310,0xa4785642301,0xa4875643210,0xb8876543210,0xb6876531420,0xb6786534102,0xa5876524310,0xa4786542301,0xa4876543210]⟩) (.leaf ⟨[56,76,81,98,138,148,161,265,274,292,448],0x1324ab9baa89698b5754607480567605402131323210,[0x175763542810]⟩)) (.leaf ⟨[480,49,82,133,152,266,276],0x34074a5932a9152085a675461837092176587651202314430,[0x137865740321,0x13a785642301,0x137687543012,0x13a876543210]⟩)))))
private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[248,135],0x3224a43b51b98b1837a196951a6073254876045239876543210,[0xf086547213,0xf086547231,0xf086547321,0xf086574213,0xf086574231,0xf086574321,0xf086754213,0xf086754231,0xf086754321,0xf087654213,0xf087654231,0xf087654321]⟩) (.leaf ⟨[480,49,74,137,148,268,274],0x1234bab54341a290957608547806196734587625401321230,[0x13e876543210,0x138865721430,0x138687512403]⟩)) (.leaf ⟨[25,42,196,336,416],0x1224343031a6b47a5862ba597676985438967a53198765430210201,[0xda843765021,0xc6537281640,0xc6573821604,0xc1543872610,0xc6418263057,0xcf538742106,0xc6481623075,0xcf583472160,0xcc832541076,0xd7837251604,0xd7873521640,0xd8854327610]⟩)) (.node (.node (.leaf ⟨[67,140,304,448],0x105523348236b04276a278a974560769843587a65942048b7659320111,[0x89864271503,0x89864271530,0x89864275103,0x89864275130,0x89864721503,0x89864721530,0x89864725103,0x89864725130,0x81758362410,0x81758364210,0x81758632410,0x81758634210,0x81785361024,0x81785361042,0x81785631024,0x81785631042,0x81875103624,0x81875103642,0x81875106324,0x81875106342]⟩) (.leaf ⟨[13,50,70,168,208,280,352,388],0x145b025ab25a193a643867926587316598763450243210041,[0x165587463210,0x165857643210]⟩)) (.leaf ⟨[35,69,88,138,148,224],0x120041b2494b5839ab6a971a385696725478369508763540031212,[0x10c864725310,0x120087431652,0x120078436125,0x121087346521,0x122078362415,0x122087364251,0x123078642513,0x123087645231,0x124087654321,0x125078524163,0x125087521436]⟩))) (.node (.node (.node (.leaf ⟨[248,35,69,134],0x1b2a3614935985287b321a6547905461876045298765433210,[0x49068745213,0x49086745231,0x49087645321,0x49068754213,0x49086754231,0x49087654321,0x4a076854321,0x4a078654231,0x4a087654213]⟩) (.leaf ⟨[104,134,208,266,276,321,416],0x123645b244ba3a10697a96537085648706459876540120321132,[0x15e874315620,0x157865170342,0x157857264103,0x14b865712043,0x158865721403,0x14c875641203,0x146863751240,0x14f786425013]⟩)) (.leaf ⟨[480,88,137,148,268,274],0x41251a3592a4b3807567065a607489376125987652310432410,[0xfb876532410,0xfc876543210,0xed786523401,0xed876532410,0xec876534210,0xec786543201,0xfd768543210,0xfa678524301,0xfa768542310]⟩)) (.node (.node (.leaf ⟨[480,21,82,140,280],0x12052303a3697b465843ba576a764508917654398765423002211,[0xa9876534210,0xab867543120,0xae876542310,0xa6875634201,0x9b856734120,0xa8768534102,0xaf786543120,0xad867543021,0xb0876542310]⟩) (.leaf ⟨[13,82,104,134,176,259,280,292,448],0x125ba359a90685238417694356764258761405210340312,[]⟩)) (.leaf ⟨[340,424,14,97,145,194,259],0x1b4a9a403185372846926538536267501762013254410,[0x133875643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[166,216,97],0x1224343b8ab0931abba9056957876815248765432987654031210,[0x2b876425130,0x2b876425310,0x2b876452130,0x2b876452310,0x2c085732461,0x2c085732641,0x2c087546321,0x2d185437260,0x2d185437620,0x2c087564321,0x2d185473260,0x2d185473620,0x2e185746320,0x2e185764320,0x2e187532460,0x2e187532640,0x2f087654321]⟩) (.leaf ⟨[25,98,176,200,296,336,388],0x4017052a669b16858a357a238760932871658796523104321044,[0x150876543210,0x147675438210,0x147765483210,0x147673854201,0x147768354201,0x147386754021,0x147837654021]⟩)) (.leaf ⟨[356,408,50,73,161,194],0x43a234059195518b026a2069674537816528765310324410,[0xe3857632410,0xe0876435210,0xe0874653201,0xe7876543210]⟩)) (.node (.node (.leaf ⟨[340,424,98,146,193],0x36452305a1a5409218679064a7265386175498763521043210,[0x91867352410,0x91876534210,0x92876543201,0x8e876543210,0x95875463210,0x95857642310,0x97865743210,0x98876543210]⟩) (.leaf ⟨[44,49,67,138,208,276,328,416],0x1b5494183a7b364295a246962757806541873065421303210,[0x165782651403]⟩)) (.leaf ⟨[97,162,208,304,324,392],0x23005a149574768432a16857ba574608917654298765a310231032,[0x121658740213,0x121685742031,0x121867542301,0x121876543210,0x110465781032,0x110647581302,0x11d765481320,0x11d756483102,0x110674583120,0x110765483210,0x11e765843210,0x11e678543120,0x11e687541302,0x11e865741032]⟩))) (.node (.node (.node (.leaf ⟨[240,76,133,138],0x12315654924b84ba2b3948a0756793065a78b61249876531403210,[0x6a876453120,0x5e876452310,0x5e876453201,0x6a876543120,0x5e876542310,0x5e876543201,0x72867543210,0x73087654321,0x68087653421,0x68087654312,0x70087562413,0x70087564231,0x6f187563402,0x6f187564320,0x70087652413,0x70087654231,0x6f187653402,0x6f187654320,0x74178652403,0x74178654230]⟩) (.leaf ⟨[480,11,50,84,140,145,262,280],0x12432a0a9498b07685a5364961573065876523004423211,[0x162875642310]⟩)) (.leaf ⟨[480,49,74,148,262,280],0x23054a419134ba2096775836a75640861754987265410132230,[0xff876543210,0xed865724310,0xf1867530412,0x105876541230,0xf6875634102]⟩)) (.node (.node (.leaf ⟨[480,11,21,134,280],0x2113a4b36293a7b40576a9461596875437856413876593222100,[0xa9765824310,0xa9765842130,0xa9768524310,0xa9768542130]⟩) (.leaf ⟨[25,42,52,70,97,133,146,200,259,268,336,416],0x13245bb4a9a4a890988075767656b0013223130214,[]⟩)) (.leaf ⟨[480,49,88,140,146,266,276],0x412ba431a2655390967086a50728734169876532103524140,[0x13b876541320,0x134875641320,0x13a687543120,0x13a867543210,0x13d768543210]⟩)))))
private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[496,15],0x23324b161ba9aba956798523458172643857634127685432100,[]⟩) (.leaf ⟨[480,41,81,140,146,266,276],0x12bb213a9935543068740765a902678641587465304321120,[0x13f876543210,0x13c785612430,0x13c876521430]⟩)) (.leaf ⟨[49,224,274,324,392],0x1234541325b5ba7769a8ba07658967324a786341598765430221001,[0xc6814250673,0xc6841256073,0xc9876315402,0xd7854127630,0xca843276510,0xce835721640,0xce853726140,0xc0864725310,0xc7728340165,0xca768425103,0xc8758326140,0xd1648375210,0xc7782341065,0xca786421503,0xc8785321640,0xd1684372510]⟩)) (.node (.node (.leaf ⟨[131,268,304,448],0x1025344652b3b018734b7189a34567a9b865a78b63902987654a200211,[0x86841372605,0x86841372650,0x86841376205,0x86841376250,0x86841732605,0x86841732650,0x86841736205,0x86841736250,0x80867103524,0x80867103542,0x80867105324,0x80867105342,0x80867351024,0x80867351042,0x82867352410,0x82867354210,0x80867531024,0x80867531042,0x82867532410,0x82867534210,0x83784362510,0x83784365210,0x83784632510,0x83784635210]⟩) (.leaf ⟨[84,104,138,176,265,274,292,448],0x12365a5413290a67954086a607587465298765431003122314,[0x165876451320,0x166765843120,0x167768543120,0x168876542310]⟩)) (.leaf ⟨[22,44,200,259,336,416],0x144353baa13269762873ba6757926548706543987065413102201,[0x126724086135,0x127634780125,0x116728051634,0x128657832014,0x123548732160,0x126681503724,0x128764381025]⟩))) (.node (.node (.node (.leaf ⟨[496,7,138,268],0x20153a3b9103ba4658a62754795460387645319876541031022,[0x4b875463210,0x4b875643210,0x4b876543210]⟩) (.leaf ⟨[67,84,133,168,266,352,400],0x1245bb3aab543196a8479065963871287560487625341032021,[0x15c473186205,0x15c536802471,0x155634781205,0x148734862150]⟩)) (.leaf ⟨[480,14,41,82,148,280],0x12034a4290b8537ba46a6574796250873654981763540032211,[0xfe678542301,0xfe687542031,0xff857643021,0xff875643201]⟩)) (.node (.node (.leaf ⟨[480,13,82,148,280],0x20150414a4593b87a56b36570a738648927654198763a14010322,[0xac768542130,0x9b587641320,0x9b857643120,0xa7875643201,0xb1687541320,0xa2786543120,0xb1867543120,0xa2876541320]⟩) (.leaf ⟨[50,76,137,148,224,261,296,336,386],0x124bab59690238317a45696457865128734650320110234,[0x170876542130]⟩)) (.leaf ⟨[340,424,73,98,133,146,259],0x34054302a1a95298a82595748163267105765012344310,[0x132854327610,0x132854763201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[284,480,131],0x10443b362b212ba6095788a5746796435a78563402987654320101,[0x2c864732501,0x2c864732510,0x2c864735201,0x2c864735210,0x2c864753201,0x2c864753210,0x2c867432501,0x2c867432510,0x2c867435201,0x2c867435210,0x2c867453201,0x2c867453210]⟩) (.leaf ⟨[67,104,133,152,262,336,416],0x1234b25a5b944a0b186a9569376851783654087653241023021,[0x14a643872105,0x148635782140,0x148653872410,0x14b854327106]⟩)) (.leaf ⟨[368,396,42,145,194,259],0x412b5409b31a2a95a3890365687432760158765120324410,[0xe2865372410,0xe6865734210,0xe5867352410,0xe7867435210]⟩)) (.node (.node (.leaf ⟨[308,456,82,162,259],0x2346b509240a1a96b615a38548764327106598765230143210,[0x93876543210,0x8f876435210,0x96856374210,0x96865734210,0x96837562410,0x98857643210,0x96873652410,0x98875463210]⟩) (.leaf ⟨[11,52,81,162,200,268,352,400],0x301b545a624aa2b19798546679158027654768045221303301,[0x16a758613420,0x16a785163402]⟩)) (.leaf ⟨[73,146,224,292,336,392],0x301ab445758912860b77a56429a6750942765188769a4210213033,[0x12b876543210,0x124875436210,0x124857463201,0x11d875364210,0x124587643021,0x11d785634120,0x11d758643102,0x115764853210,0x11f768543210,0x11f786534201,0x11f876354021]⟩))) (.node (.node (.node (.leaf ⟨[480,11,148,280],0x10254a459b037343b5762a67588917654a789620439876342a00211,[0x6b785642301,0x6b785642310,0x5f865734210,0x66865743102,0x66865743120,0x6b786542301,0x6b786542310,0x5f867534210,0x66867543102,0x66867543120,0x73876542301,0x73876542310]⟩) (.leaf ⟨[480,56,69,82,131,140,266,276],0x1235a149aa5932808729653604774065876415032131240,[0x161756821430]⟩)) (.leaf ⟨[480,84,138,145,262,280],0x2304a264a134b190586a6573796540871654987652410133220,[0x100876543210,0x105876532140,0xf1876541302,0xf6875643012,0xeb875634210,0xec875642130,0x107876542130,0xfd867543102]⟩)) (.node (.leaf ⟨[480,11,21,262,280],0x20174a1036b83a4b62957539806a9671548756314987654010322,[0xaa865724310,0xaa865742130,0xaa867524310,0xaa867542130,0xaa876524310,0xaa876542130]⟩) (.leaf ⟨[480,49,76,138,148,259,280],0x2305ba795a321544895067361827941760587641501332420,[0x136785623410,0x13a768543120]⟩)))))
private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[124,67],0x134b032b824a35b192a6a2177659187654987604523a9876543210,[0x10816543702,0x10816543720,0x10816547302,0x10816547320,0x10816574302,0x10816574320,0x10816754302,0x10816754320,0x10186543702,0x10186543720,0x10186547302,0x10186547320,0x10186574302,0x10186574320,0x10186754302,0x10186754320,0x11108765423,0x11108765432,0x12327654810,0x12327658410,0x12327685410,0x12327865410,0x13328765410]⟩) (.leaf ⟨[480,73,82,140,145,266,276],0x12342aa51349ba40956608547806396741587652401332210,[0x140876543210,0x136678521043,0x136786521304,0x136867521430,0x139876543210]⟩)) (.leaf ⟨[81,162,276,296,448],0x1205344253b105b7b6a787a9865a7864308967543298763415002112,[0xc6846170523,0xc6864715032,0xcc835274601,0xcc853726410,0xc7832576140,0xc7823751604,0xcf768230541,0xc1867425130,0xd3867234501,0xd4748632510,0xc1876241503,0xcf786325014,0xd3876325410,0xd4784365201,0xd9875321064]⟩)) (.node (.node (.leaf ⟨[259,268,304,448],0x127545102453ba7063ba94739860ba687459876a1423a984651b23210,[0x84810473625,0x84810473652,0x84810476325,0x84810476352,0x84810743625,0x84810743652,0x84810746325,0x84810746352,0x84847103625,0x84847103652,0x84847106325,0x84847106352,0x84847361025,0x84847361052,0x84847362510,0x84847365210,0x84847631025,0x84847631052,0x84847632510,0x84847635210,0x84874103625,0x84874103652,0x84874106325,0x84874106352,0x84874361025,0x84874361052,0x84874362510,0x84874365210,0x84874631025,0x84874631052,0x84874632510,0x84874635210]⟩) (.leaf ⟨[50,104,152,196,262,265,336,416],0x420ba652815309b61a76938765093176587569321010424324,[0x168756483210,0x168765843210,0x168748563120,0x168784653120]⟩)) (.leaf ⟨[56,133,208,268,352,386],0x1253465b3bab60381977a645295476a7864513987625430210012,[0x116872106453,0x126684270153,0x129763182540,0x12a865731042,0x122853712640,0x127786340152,0x121768321540,0x120658317204,0x11a758326140,0x125864271305]⟩))) (.node (.node (.node (.leaf ⟨[496,69,138,268],0x1b25461a463329b327a0856a78465896751439876541301220,[0x4c876453210,0x49865472310,0x49856473201,0x4c876543210,0x49865742310,0x49856743201,0x4d876543210]⟩) (.leaf ⟨[25,100,131,200,262,336,416],0x124b564ab64a193a07493865297561783265487635042100132,[0x155574806231,0x14a854761230,0x14c584372610]⟩)) (.leaf ⟨[480,14,49,82,148,280],0x30110a2594a8597b65a4671072485687264a983762501210433,[0xef578640321,0xef758643021,0xef587640231,0xef785643201,0xef857642031,0xef875642301]⟩)) (.node (.node (.leaf ⟨[480,14,148,259,280],0x12053a3b8023ba475986695472a67453876540398176543002211,[0xaf875631402,0xad865734012,0xb1865743102,0xa8865742130,0xaf876531402,0xad867534012,0xb1867543102,0xa8867542130,0xb2786534102]⟩) (.leaf ⟨[76,112,137,148,162,261,274,296,448],0x12335a5294a1098b45a04696757806538765201012441332,[0x171768542130]⟩)) (.leaf ⟨[356,408,50,73,161,194,259],0x504ba540a1293182376892498654367102763014325510,[0x132876435210,0x132874653201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[284,480,259],0x1245b230ba33ba618927a75462769845896704513987650431210,[0x2f854732601,0x2f854732610,0x2f854736201,0x2f854736210,0x2f854763201,0x2f854763210,0x2f857432601,0x2f857432610,0x2f857436201,0x2f857436210,0x2f857463201,0x2f857463210,0x2f875432601,0x2f875432610,0x2f875436201,0x2f875436210,0x2f875463201,0x2f875463210]⟩) (.leaf ⟨[56,67,133,200,262,336,416],0x1264b39445ab1072a96a6859376452783564187635042100123,[0x14d548732610,0x14d584372160,0x14d854327106]⟩)) (.leaf ⟨[308,456,82,97,145,162],0x2344320ba50916861795073a952467816438765210543210,[0xe4854762310,0xe4876543210,0xe1867543201,0xe1876543210,0xe8876543210]⟩)) (.node (.node (.leaf ⟨[284,480,35,73,146],0x12032ab319a35690586464753a946527856403876543022101,[0x90867532410,0x90876523401]⟩) (.leaf ⟨[35,88,148,224,273,292,322,392],0x1245a5493b42a56384a906783659176540876152432100213,[0x165871246503,0x16a874316520,0x166738520614]⟩)) (.leaf ⟨[7,50,200,268,336,416],0x1465a5104ab39872698b7615a2376548327654987ba0432210301,[0x127825176403,0x127852716403,0x128857642013,0x10f548732610,0x128875462013,0x10f584372610]⟩))) (.node (.node (.node (.leaf ⟨[480,19,148,280],0x20156443b3051ba64375b927868a97645a78961043987a543011022,[0x63876543201,0x63876543210,0x65685741302,0x65685741320,0x65865743102,0x65865743120,0x5f875643210,0x65687541302,0x65687541320,0x65867543102,0x65867543120,0x5f876543210,0x68786543102,0x68786543120,0x68876541302,0x68876541320]⟩) (.leaf ⟨[480,52,74,81,140,146,261,280],0x23453219a4a9a5806560749106781635876215014433220,[0x163785643120,0x161865743201]⟩)) (.leaf ⟨[480,35,69,152,266,276],0x12045ab215493b40a861a952693765478643508736540213120,[0xf6765823410,0xf6768532140,0xf2786521430]⟩)) (.node (.leaf ⟨[42,52,70,88,97],0x1231024ba6b598ba65747920a648173846589375698763520143210,[0xba875426310,0xba875462130,0xbb806714352,0xbb806741532,0xbb807645132,0xbc815437620,0xbb807654312,0xbc815473260,0xbb086714352,0xbb086741532,0xbb087645132,0xbc185437620,0xbb087654312,0xbc185473260,0xbd108754326,0xbe106735482,0xbe106753842,0xbe107658342,0xbe107685432,0xbf107864532,0xbf108765432]⟩) (.leaf ⟨[480,49,76,138,148,262,280],0x12a3496385614250547a06779068732169876541202514330,[0x13c786514320,0x13d876543210]⟩)))))
private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[248,7],0x341b0432981b769a25a937564b65872143a7856341298765432100,[0x11276548103,0x11276548130,0x11276548310,0x11276584103,0x11276584130,0x11276584310,0x11276854103,0x11276854130,0x11276854310,0x11278654103,0x11278654130,0x11278654310,0x11287654103,0x11287654130,0x11287654310]⟩) (.leaf ⟨[22,25,37,42,67,76,112],0x1463b259aa10984a50732874962407931658721876536543210,[0x141103576428,0x141103756482,0x141107356842,0x141107538642,0x141107683542,0x141107865342,0x141108765432]⟩)) (.leaf ⟨[161,196,290,328,400],0x12056445303b3ba6b2189896a577a98460a7864531987a5423001221,[0xc7782610345,0xc7872613054,0xc7786214503,0xc7876215430,0xc1872561043,0xd8783261504,0xd0873261540,0xd0783265104,0xd8873265140,0xc1875264310,0xcd875624310,0xd1783650412,0xd1873654021,0xcd876521043,0xd1786351204,0xd1876352140,0xd5768543210,0xd2784326150,0xd2874321605]⟩)) (.node (.node (.leaf ⟨[496,270,35,69,137],0x234ba213a5196514980872359056427605438765143210,[]⟩) (.leaf ⟨[11,49,82,164,200,268,352,400],0x13b5041b2ba72468939865a67519427650876354221403301,[0x165648713502]⟩)) (.leaf ⟨[13,148,224,296,336,386],0x1251b45a340b397b462a3675896754a78651429876ba230320101,[0x128875260341,0x11a863275140,0x128785623041,0x11a683721540,0x121654872103,0x114764852130,0x12b876542130,0x10d678241530,0x10d768425130]⟩))) (.node (.node (.node (.leaf ⟨[496,73,138,268],0x3b145639268412721a7456ba074658967534198765a3203210,[0x4b876543210,0x49587463021,0x49857463201,0x49875463210,0x49587643021,0x49857643201,0x49875643210,0x4a768543210,0x4a786543201,0x4a876543021]⟩) (.leaf ⟨[11,82,164,200,261,352,400],0x1234a5194a7b549607238765a95614786540287365242100331,[0x155583276410,0x148854760213,0x149476853210]⟩)) (.leaf ⟨[480,14,82,152,265,276],0x23045a139518047ab46ba645795603871659982761540130322,[0xfe876543021,0xff875642301,0xef875643201,0x100867542301,0x100786543021,0x101786543201]⟩)) (.node (.node (.leaf ⟨[480,21,152,268,274],0x3015b614b20a429b64757a86ba7265089371654987a5412021033,[0xaa876534210,0xad875642130,0xb0875632410,0xa8875634201,0xa2875634120,0xad876542130,0xb0876532410,0xa8876534201,0xa2876534120,0xb2876543120,0xb3786542310]⟩) (.leaf ⟨[88,100,134,137,176,261,274,296,448],0x4123a5a5b21a096509687930658736517685320024114243,[0x170765843210,0x171687543210]⟩)) (.leaf ⟨[308,456,82,97,145,162,259],0x34a293029608142a615867395764271043875016543210,[0x133867543201,0x133876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[142,368,385],0x1044235b220a675936a84b657302a7654208976543981765432011,[0x30864372150,0x30864372510,0x30864375210,0x30864732150,0x30864732510,0x30864735210,0x30867432150,0x30867432510,0x30867435210]⟩) (.leaf ⟨[67,88,133,168,262,304,448],0x12352b4a13540ba7b096a6877906451876524098765340133221,[0x14e658732410,0x14e685372140,0x14e865327104]⟩)) (.leaf ⟨[340,424,98,146,193,259],0x2b4a620591384075a1639574983652710648763201543210,[0xe5876543201,0xe2876543210,0xe7875463210,0xe7857642310,0xe8865743210]⟩)) (.node (.node (.leaf ⟨[368,396,19,161,194],0x30115a409b432b862759a4561a926547856401876492021330,[0x91865742310,0x91865743210,0x91867542301,0x91867543201]⟩) (.leaf ⟨[81,100,152,162,259,276,296,448],0x3125a429b41505aa4969067687458706542768541002131332,[0x16a835274601,0x16a853726410,0x168768425130,0x168786241503]⟩)) (.leaf ⟨[112,133,138,276,296,448],0x12035454a4210b977a86b7685a3576089376524987651430021123,[0x126865371402,0x120851376402,0x126865734120,0x120851734620,0x12f768425031,0x123768241530,0x123768425103,0x110748326510,0x12e876103254]⟩))) (.node (.node (.node (.leaf ⟨[480,67,148,280],0x1024312b334b76a60975ba57618967534a785643029876524302110,[0x64876543201,0x64876543210,0x6c685731402,0x6c685731420,0x6c865734102,0x6c865734120,0x60875643210,0x6d765842103,0x6d765842130,0x61768524310,0x70786524103,0x70786524130,0x70876521403,0x70876521430]⟩) (.leaf ⟨[480,42,67,84,133,152,268,274],0x124b2a3915a948305869654607273065876153043241210,[0x163876543120]⟩)) (.leaf ⟨[480,67,133,152,266,276],0x12042bb5434169a0a971a386596752478364508765340312120,[0xf1875610432,0xf1785614023,0xfc875624310,0xf3785641203,0xf3875642130,0xfd768524310]⟩)) (.node (.leaf ⟨[44,84,131,152,224],0x20110359ba4b29b5a47a9263658787654a3876054198765341010232,[0xbb854763102,0xbb854763120,0xbb857436102,0xbb857436120,0xc0176453802,0xc0176453820,0xc1173568402,0xc1173568420,0xc1175386402,0xc1175386420,0xc1176835402,0xc1176835420,0xbe285764310,0xc1178653402,0xc1178653420,0xbe287546310,0xbf286543710]⟩) (.leaf ⟨[240,38,41,69,74,131,140],0x12b4a9a218657134575386083519042776032876046543210,[0x13d067853214,0x13d068753241,0x13d086753421,0x13d087654321]⟩)))))
private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[71,120],0x1332b5b9a25a48ba087a94066857071863254967145238765143210,[0x14546328107,0x14546328170,0x14546328710,0x14546382107,0x14546382170,0x14546382710,0x14546832107,0x14546832170,0x14546832710,0x15807436215,0x15807436251,0x15807436521,0x15807463215,0x15807463251,0x15807463521,0x15807643215,0x15807643251,0x15807643521,0x15087436215,0x15087436251,0x15087436521,0x15087463215,0x15087463251,0x15087463521,0x15087643215,0x15087643251,0x15087643521,0x16108432657,0x16108432675,0x16108432765,0x16108657432,0x16108675432,0x16108765432,0x17108765432]⟩) (.leaf ⟨[13,56,84,98,146,164,200],0x401125764b20a935986a745986a7308327169863a51203254104,[0x142087654321,0x143165742830,0x143167548230,0x144036785421,0x144063875421,0x144078365421,0x144087635421]⟩)) (.leaf ⟨[25,98,168,336,388],0x107328289ba545934a643265b7390a7654742568a343695872010011,[0xdb876543210,0xc9372518640,0xc9735281640,0xc9371825604,0xd0543872610,0xc9738152604,0xd0458327610,0xc9183725064,0xd0385472160,0xd0387254106,0xc9817352064,0xd0834527160,0xd0832745106]⟩)) (.node (.node (.leaf ⟨[496,41,70,138,268],0x5234a239168651a13ba45679064587652498765421021330,[0x8a786543120,0x8a876543210,0x8b786543210,0x8b876543120]⟩) (.leaf ⟨[11,21,98,176,200,296,336,388],0x125b029ab56a154a934869370657831652874652343210410,[]⟩)) (.leaf ⟨[14,52,200,259,336,416],0x2014a530814bb867a53769473196734573a5648879630451102220,[0x12a735186024,0x12a753816024,0x12a718350624,0x12b658742103,0x124548732160,0x12a781530624,0x12b685472103,0x124584372160]⟩))) (.node (.node (.node (.leaf ⟨[496,140,261,266],0x125b634a2194a5b34750826893765a78561249876531403210,[0x4d875463120,0x4a875462310,0x4a875463201,0x4d875643120,0x4a875642310,0x4a875643201,0x4d876543120,0x4a876542310,0x4a876543201,0x4e786543210]⟩) (.leaf ⟨[97,138,164,208,262,304,328],0x1234546a72b4619ba0a38567936548765439876541200211023,[0x15b876524310,0x15d547681032,0x14a564781302,0x14a657483102,0x152453287610,0x14f876532104]⟩)) (.leaf ⟨[480,13,19,74,148,280],0x13b23a0296024a0b5476a684579645287156909876543033211,[0x102876543210,0x103876543210]⟩)) (.node (.node (.leaf ⟨[240,19,37,74,140],0x12003b32a85b17ba41a592698a547856439674530876543012210,[0xae087652431,0xae086754213,0xb4065782413,0xb4067584231,0xb4056872143,0xb4076854321,0xb4058671234,0xb4078653412,0xb4085761324,0xb4087563142]⟩) (.leaf ⟨[50,76,138,148,224,262,296,336,385],0x301ba447b19680a249725656846574982765401301221033,[0x172854376210,0x172584732610,0x172678432150]⟩)) (.leaf ⟨[240,25,38,69,74,131,140],0x51221aba59398543989437086318076267041764024321550,[0x134078563142,0x134087563412,0x134078651324,0x134087654321]⟩)))) (.node (.node (.node (.node (.leaf ⟨[120,37,70],0x1231023ba5ba98b54876a921865747964053a7856341987654320210,[0x31876534210,0x31876543210,0x32807654321,0x33815746203,0x33817546230,0x34826547310,0x33815764203,0x33817564230,0x34826574310,0x35816754230,0x35817654203,0x32087654321,0x33185746203,0x33187546230,0x34286547310,0x33185764203,0x33187564230,0x34286574310,0x35186754230,0x35187654203,0x36107865423,0x36108765432,0x37108765432,0x38108756432,0x38108765432,0x39107865423,0x39108765432]⟩) (.leaf ⟨[41,50,76,81,138,148,224],0x1233214b9a64a956480587a95649074378051687602540133221,[0x151876432510,0x152076854132,0x152078645312,0x152087654321,0x153065487321,0x154076843521,0x154078634251,0x154087643215]⟩)) (.leaf ⟨[30,480,35,69,137,273],0x40110b3bab39298a27051963705782653876512654321044,[]⟩)) (.node (.node (.leaf ⟨[308,456,67,145,162],0x30124ab5412950864b759a316a926457856041876542021303,[0x90875246301,0x90875426310,0x91874365210,0x91874635201]⟩) (.leaf ⟨[49,84,168,194,259,268,352,400],0x2036545081abb4979aa8654417688716509965741010232332,[0x16c865374120,0x16c856731420,0x16c837654102,0x16c873561402]⟩)) (.leaf ⟨[52,200,261,266,336,416],0x230b6503414a4b2761987a685a7856089175624987635410103223,[0x12e816370524,0x125835176204,0x12e861730524,0x125853716204,0x12e837165042,0x125817352640,0x113846751203,0x113857642130,0x12e873615042,0x125871532640,0x113864571203,0x113875462130]⟩))) (.node (.node (.node (.leaf ⟨[480,148,259,280],0x2014b334b1327a960a95b657828965734a785643019876514301220,[0x67876543201,0x67876543210,0x6e875631402,0x6e875631420,0x70865734012,0x70865734021,0x61875643210,0x6f865742103,0x6f865742130,0x6e876531402,0x6e876531420,0x70867534012,0x70867534021,0x61876543210,0x6f867542103,0x6f867542130,0x74786534102,0x74786534120]⟩) (.leaf ⟨[480,56,73,82,140,145,266,276],0x23413a9124a9568057605a9064781625876531024433210,[0x162876543210,0x161657843021,0x161675834201,0x161765843210]⟩)) (.leaf ⟨[480,81,138,148,262,280],0x301b5364b12a2a94086a6475796530872615987654120241330,[0x101876543210,0x106876542130,0xf2786542310,0xf2876543210,0xf7875643210,0xf5875642130,0xfa876524310]⟩)) (.node (.leaf ⟨[7,88,168,304,448],0x1230b440a6a5b408a796768532198765489672154398765431232100,[0xbd548732106,0xbd548732160,0xbd548732610,0xbd584372106,0xbd584372160,0xbd584372610,0xbd854327106,0xbd854327160,0xbd854327610]⟩) (.leaf ⟨[480,7,88,140,146,266,276],0x4015ba296102359a647738662571873609876532013210544,[0x13b786514320,0x13b876541320]⟩)))))
private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[15,240],0x43320912b25baba951ba95678a93469875143785634128761432500,[0x18065483217,0x18065483271,0x18065483721,0x18065487321,0x18065843217,0x18065843271,0x18065843721,0x18065847321,0x18068543217,0x18068543271,0x18068543721,0x18068547321,0x18086543217,0x18086543271,0x18086543721,0x18086547321]⟩) (.leaf ⟨[88,100,148,168,259,304,448],0x143a527ab60826718439859276a538476019876543101025432,[0x142276854301,0x142276854310,0x141876543210]⟩)) (.leaf ⟨[496,21,41,70,138,268],0x1b239318427ba265396054a94657856418765410123320,[0xdc876543210]⟩)) (.node (.node (.leaf ⟨[496,74,140,262,265],0x235b61a432a41969176853a4076587562498756321043210,[0x8b867452130,0x8b876452310,0x8b867542130,0x8b876542310,0x8c768543210,0x8c786543120]⟩) (.leaf ⟨[41,50,67,148,200,268,336,416],0x145b061a35943872a59276a92657836451876354021403201,[0x164548732610]⟩)) (.leaf ⟨[28,133,224,296,336,386],0x12b404b631b23a69587863577a9546a7865142987654320321010,[0x126873516042,0x126875361042,0x128684713052,0x122762813540,0x122654872103,0x10d854762130,0x128687431052,0x122768231540,0x122658427103,0x10d857426130]⟩))) (.node (.node (.node (.leaf ⟨[201,338,420,56],0x35b04841765210472a059216a934657893640876354123210,[0x4f876541320,0x50876425310,0x50786452301,0x50768542031]⟩) (.leaf ⟨[69,104,138,148,259,336,416],0x2015344b6b6739a5a9b318a75803674678541974950631022021,[0x15d437185206,0x15d473812560,0x156635781204,0x156653872140,0x158854327610]⟩)) (.leaf ⟨[480,13,19,152,266,276],0x3014ab12420a549b587679268a6574187365209876510210433,[0x103875642310,0x103876542310,0x104786543210]⟩)) (.node (.node (.leaf ⟨[240,37,74,131,140],0x30120b543912a84b916a83965781a974657826540876542021330,[0x9a875461320,0x9a874563102,0xb0087652431,0xb0086754213,0xb5086751234,0xb5087652143,0xb5086753412,0xb5087654321,0xb6086752143,0xb6086754321,0xb6087651234,0xb6087653412]⟩) (.leaf ⟨[13,82,100,152,162,259,276,296,448],0x301ba569495b24a529680641875472567681054210303312,[0x170621785403]⟩)) (.leaf ⟨[480,7,50,76,152,266,276],0x23053aa590181b4ba26895647605741659876340511043322,[0x135865724130,0x135867542310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[240,11,140],0x104401382b23ba7b696a85b658723a79265489a745023927654308011,[0x32875462301,0x32875462310,0x32875642301,0x32875642310,0x32876542301,0x32876542310,0x3a187653402,0x3a187653420,0x3b276583104,0x3b276583140,0x36286573410,0x37376584210,0x3b276853104,0x3b276853140,0x36286753410,0x37376854210,0x3b278653104,0x3b278653140,0x36287653410,0x37378654210,0x3c287653104,0x3c287653140]⟩) (.leaf ⟨[35,76,176,194,292,336,392],0x1245a5493a47956b1326847a762583076549870654133211002,[0x155845672301,0x152756381420,0x156875364210,0x145675284130,0x157784523601]⟩)) (.leaf ⟨[240,25,38,76,133,138],0x4011235b4aa59423a9392860875967057856218765310321440,[0xe9867543210,0xea087654321,0xeb086574231,0xec086573412,0xeb086752413,0xec086754321,0xed087563412,0xed087654321]⟩)) (.node (.node (.leaf ⟨[340,424,49,194,259],0x30154320a129ba456587a92647856239670154876540123310,[0x93832756401,0x93875326410,0x96853476210,0x96835742610,0x96847536201,0x96874352601]⟩) (.leaf ⟨[112,140,161,194,259,292,328,400],0x3125a4495086a4b21a60957957468706541768542001232133,[0x168782561403,0x16c874361520,0x16c873465102,0x168785264130,0x16b875624130,0x16b876521403]⟩)) (.leaf ⟨[7,25,98,164,328,400],0x14b3a4133b086a9429865a6570786153492756438726543022110,[0x12f458372610,0x12f485327160,0x118587243106,0x12f750642318]⟩))) (.node (.node (.node (.leaf ⟨[480,13,22,280],0x12b53a0294037a0345876b64725a7894638917654398765b2a00211,[0x75865743021,0x63865734120,0x63865743102,0x75867543021,0x63867534120,0x63867543102,0x75876543021,0x63876534120,0x63876543102,0x76876543021]⟩) (.leaf ⟨[480,49,76,82,133,152,266,276],0x341b4325a5a9128097a0649605782361875612025144330,[0x161867532410]⟩)) (.leaf ⟨[28,42,49,73,82,100],0x1221034b568a90438a95a781a6472793689563728754610543210,[0x108875432610,0x109806574132,0x109806754312,0x109807654321,0x109086574132,0x109086754312,0x109087654321,0x10a105764328,0x10a107564382,0x10a107654832,0x10b105678432,0x10b106587432,0x10b107856432,0x10b108765432]⟩)) (.node (.leaf ⟨[13,50,67,84,104],0x30110324baba5834ba9062857769480a927658762154987651421033,[0xc2807241563,0xc2807425163,0xc2807261345,0xc2807465321,0xc2807623145,0xc2807643521,0xc2087241563,0xc2087425163,0xc2087261345,0xc2087465321,0xc2087623145,0xc2087643521,0xc3108325467,0xc3108543276,0xc3108365724,0xc3108637524,0xc3108573642,0xc3108756342,0xc4108765432]⟩) (.leaf ⟨[480,69,88,140,146,266,276],0x4126a431a259a380675706459068736219857612303542140,[0x13c876543210,0x134876532410,0x13a687534210,0x13a867543210]⟩)))))
private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[60,35],0x1341034b2b2a982b45736a8317a75b617698a589670452398765043210,[0x19871543602,0x19871543620,0x19871546302,0x19871546320,0x19871564302,0x19871564320,0x19817543602,0x19817543620,0x19817546302,0x19817546320,0x19817564302,0x19817564320,0x1a810765423,0x1a810765432,0x1b832654710,0x1b832657410,0x1b832675410,0x1c832765410,0x19187543602,0x19187543620,0x19187546302,0x19187546320,0x19187564302,0x19187564320,0x1a180765423,0x1a180765432,0x1b382654710,0x1b382657410,0x1b382675410,0x1c382765410,0x1a108765423,0x1a108765432,0x1b328654710,0x1b328657410,0x1b328675410,0x1c328765410,0x1d210876543]⟩) (.leaf ⟨[112,168,196,259,292,328,400],0x30156a6a3409b76158297682473a428710569857624012103543,[0x144837625401,0x144837625410,0x144873652401,0x144873652410,0x144876354201,0x144876354210,0x141865374210]⟩)) (.leaf ⟨[496,41,70,140,261,266],0x1345a2495123286a4a9065967537856128765310321440,[0xdc876543120,0xdd786543210]⟩)) (.node (.node (.leaf ⟨[496,7,73,138,268],0x30140a2b9ba4195628a436596751047826540876542121033,[]⟩) (.leaf ⟨[81,98,152,164,259,276,296,448],0x12365a5214953a90486a076786359607542874651002134312,[0x165852374601,0x165852736410,0x164867325410]⟩)) (.leaf ⟨[69,74,112,131,148,168],0x12210459a54a93ab38ba836947596745278564038765143012210,[0x119834276105,0x119834721650,0x129087132654,0x129087316245,0x12c087436521,0x129078361425,0x12c078463251,0x129087465321,0x12c078642315,0x129078634152,0x129087643512,0x12d087654321]⟩))) (.node (.node (.node (.leaf ⟨[154,228,41,81],0x123a42ba94902b580a1984637159637547856a3287654013210,[0x51876532410,0x52084376251,0x52087643521,0x53087654321,0x54085637421,0x54086573421,0x54083756241,0x55085764321,0x54087365241,0x55087546321,0x56087654321]⟩) (.leaf ⟨[7,73,146,224,292,336,392],0x301b04a565a729b94a6685401287659872645176954122130330,[0x156854276310,0x156584726130,0x156548762103,0x150764853210]⟩)) (.leaf ⟨[480,19,37,74,148,280],0x1234b43a2a3619b5463a806579865496752438761543211200,[0xff785624103,0xff876521430]⟩)) (.node (.node (.leaf ⟨[480,7,74,148,280],0x1241b3ba643b94a50767a9652687534876542398765214321100,[0xac857634021,0x9b765824310,0xac875643201,0x9b756842130,0xb1768542103,0xb1786524013]⟩) (.leaf ⟨[88,100,146,168,193,265,304,322,388],0x301ba559b65440a186249927568726547685410012321330,[0x170678210543,0x172576438210,0x172756483201,0x172765843021]⟩)) (.leaf ⟨[480,44,84,137,146,262,280],0x231b324ba5491a40956a08676058761359876254101423320,[0x136865742310,0x137865743201,0x138867541320,0x134867534120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[240,67,140],0x10450b43283652b2172b3189a34567a94865a78963402987654a20110,[0x33865471302,0x33865471320,0x33865473102,0x33865473120,0x33865741302,0x33865741320,0x33865743102,0x33865743120,0x3b087652413,0x3b087652431,0x3b087654213,0x3b087654231,0x38367581024,0x38367581042,0x38376582410,0x38376584210,0x38367851024,0x38367851042,0x38376852410,0x38376854210,0x39378652410,0x39378654210,0x39387651024,0x39387651042]⟩) (.leaf ⟨[69,104,146,164,266,304,448],0x12056434bb264ba0a94a38567918508735649871652400322113,[0x155836754120,0x152743865210,0x157765832140,0x14d687514302]⟩)) (.leaf ⟨[480,11,50,76,148,280],0x12032a4b9b340a6a58679564671858637504987625340032211,[0xee675842310,0xef768543102,0xf0876543201,0xea876542310]⟩)) (.node (.node (.leaf ⟨[368,396,161,194,259],0x125bab50214349a3864957627836549671502876513043210,[0x96874652301,0x96876452310,0x96874653201,0x96876453210,0x98865732410,0x98865734210,0x98867532401,0x98867534201]⟩) (.leaf ⟨[25,97,146,168,196,266,292,336],0x1224a41976583a7b3459654a9062786145873654001330221,[0x16d438721506,0x167875432106]⟩)) (.leaf ⟨[7,25,98,168,336,388],0x518729347a62a9b3b4a6525864687549342395873695782100110,[0x130543872610,0x130458327610,0x130385472160,0x130387254106,0x130834527160,0x130832745106]⟩))) (.node (.node (.node (.leaf ⟨[480,25,138,276],0x1b539623312274756489b654738a07562a98765349876541321100,[0x75876542310,0x64685713042,0x64865731402,0x6b765821430,0x65765824310,0x65675842130,0x64687513042,0x64867531402,0x6b768521430,0x65768524310,0x65678542130,0x67786521403,0x67876512043]⟩) (.leaf ⟨[480,13,49,82,138,148,262,280],0x24034a1a9098513657a3650961477826875631015043422,[]⟩)) (.leaf ⟨[37,82,104,138,176,196],0x3011025b3a4ab92968b4a572936864705a78651987465210214033,[0x10c865743120,0x109875364210,0x10d087643251,0x10e178432650,0x10f058746321,0x110178526430,0x10f085764321,0x110187562430,0x111176854230,0x112176843250,0x113078635421,0x113087653421]⟩)) (.node (.leaf ⟨[7,26,100,168,208],0x125304a3b31b92ba8b691575846a752643896754398760543221001,[0xc5843762105,0xc5847326105,0xc6073568241,0xc7154638720,0xc6075386241,0xc7156483720,0xc6076835421,0xc7153846270,0xc8165874320,0xc6078653421,0xc7158364270,0xc8168547320,0xc9087654321,0xca184365270,0xca186543720]⟩) (.leaf ⟨[480,19,76,133,152,266,276],0x240ba719a0493185637465277856931765087635011404322,[0x135876532410,0x135786534201]⟩)))))
private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[120,7],0x32ab0234191b8719a26ba93556748658792b437856a34128765b432100,[0x1a826547103,0x1a826547130,0x1a826547310,0x1a826574103,0x1a826574130,0x1a826574310,0x1a826754103,0x1a826754130,0x1a826754310,0x1a827654103,0x1a827654130,0x1a827654310,0x1a286547103,0x1a286547130,0x1a286547310,0x1a286574103,0x1a286574130,0x1a286574310,0x1a286754103,0x1a286754130,0x1a286754310,0x1a287654103,0x1a287654130,0x1a287654310,0x1e328765104,0x1e328765140,0x1e328765410,0x1d437658210,0x1d437685210,0x1d437865210,0x1d438765210]⟩) (.leaf ⟨[25,52,76,98,131,168,208],0x2300124b9ab3a96548a685795318762941706587645101032432,[0x145065487312,0x145068754321,0x146075648231,0x146076584231,0x146074856213,0x146078465213,0x147087654321]⟩)) (.leaf ⟨[496,76,134,137,261,266],0x1261a4a923834559478062a53769674138765210543210,[0xdd876452130,0xdd876542130,0xde768543210]⟩)) (.node (.node (.leaf ⟨[496,35,69,138,268],0x5b2341a3319652b21a905467684358765430987654312210,[0x8a765481320,0x8a756483102]⟩) (.leaf ⟨[88,98,133,176,259,276,296,448],0x1235ba425351a4969706879067517806354874605203211324,[0x165834657210,0x164786534120]⟩)) (.leaf ⟨[13,82,162,276,296,448],0x1543ab433b62a47a2956690743718653862754987610543210012,[0x117821765403,0x127758613024,0x11b548732610,0x127785160324,0x11b584376210,0x12e854321076]⟩))) (.node (.node (.node (.leaf ⟨[300,464,67,162],0x20154343b1ba3095ba26a6873579564187694039876543101202,[0x57875462310,0x52875462310,0x57875463210,0x52875463210,0x58864753210,0x59876532410,0x59876534210]⟩) (.leaf ⟨[97,152,162,196,262,296,336],0x2013576a34b3449618a5a0b69453677685348796543010121022,[0x15d453817062,0x15f875426310,0x15f874562130,0x15d458371602,0x154435872610,0x154438527160,0x15a876532104]⟩)) (.leaf ⟨[480,7,41,82,148,280],0x1256441a3492b8ba56a90659371654783a5428769324321100,[0xf0768524310,0xf0786524130]⟩)) (.node (.node (.leaf ⟨[480,37,74,148,280],0x12043b345b236a10ba6386975796540a786245398716543021120,[0xab876543210,0x9f765842130,0x9f678541203,0xb7685720413,0xb5785624103,0xb7867524031,0xb5876521430]⟩) (.leaf ⟨[88,100,137,148,162,261,274,296,448],0x2135ab69541a089b465a0475869706548675401013221332,[0x172874326510,0x172874653201,0x173768453210]⟩)) (.leaf ⟨[480,50,88,140,145,266,276],0x341ba359a2491280567056a60748721659876352102443130,[0x135876542310,0x137875642301,0x139875643210,0x137768543120,0x13a768542301,0x134768543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[240,131,140],0x12240635941383b4176a3b96a7518a97b65a7856240398765a230210,[0x35875461302,0x35875461320,0x35875463102,0x35875463120,0x35875641302,0x35875641320,0x35875643102,0x35875643120,0x35876541302,0x35876541320,0x35876543102,0x35876543120,0x3c087652413,0x3c087652431,0x3c087654213,0x3c087654231,0x39286571034,0x39286571043,0x39286573410,0x39286574310,0x39286751034,0x39286751043,0x39286753410,0x39286754310,0x39287651034,0x39287651043,0x39287653410,0x39287654310]⟩) (.leaf ⟨[81,100,152,162,276,296,448],0x12354136a4290b57a466087a7645890765439876542010322113,[0x155857432601,0x155875346210,0x152835274601,0x152853726410,0x146768435120,0x146786341502,0x158876543210]⟩)) (.leaf ⟨[480,44,84,152,265,274],0x23154a4327591b40a566084a706589671354987625410231320,[0xee876543210,0xf1865734201,0xec765843102,0xf1867543210,0xec768534120,0xf2786543021,0xeb785634201,0xeb786543210]⟩)) (.node (.node (.leaf ⟨[58,452,73,145,289],0x3011045ba2a9b570462875a956498264187652107635421033,[0x99876432510]⟩) (.leaf ⟨[26,41,81,164,194,268,352,400],0x1245aa406193a453862956496754786251873650410332210,[0x16e874561320,0x165835241067]⟩)) (.leaf ⟨[496,21,41,70,138,259,268],0xb2a349421138a13654087519057676052876522134430,[]⟩))) (.node (.node (.node (.leaf ⟨[480,25,266,276],0x26b54303110941035a9788a5637b728564a98765439876543011022,[0x76876542310,0x67865713042,0x67865731402,0x73865721430,0x68865724310,0x68865742130,0x67867513042,0x67867531402,0x73867521430,0x68867524310,0x68867542130,0x67876513042,0x67876531402,0x73876521430,0x68876524310,0x68876542130]⟩) (.leaf ⟨[480,35,69,88,140,146,266,276],0x302193b1a4a924860475673981675620875642054321310,[]⟩)) (.leaf ⟨[49,88,100,148,168,194],0x40112450ba35972659ba65798687304a3287156987362150432104,[0x10c856432710,0x10c865437210,0x109832657401,0x109865327410,0x114087654321,0x111054673812,0x111067543821,0x111054768312,0x111076548321,0x115265438710,0x112067584321,0x112076854321,0x112058674312,0x112085764312]⟩)) (.node (.leaf ⟨[52,88,133,138,224],0x12052145b363ab3b4a0a896a75067698548967425398761543001221,[0xcb865473210,0xc5865710324,0xc2854726103,0xc5867513042,0xc2857421630,0xcc087615432,0xc7085643721,0xc7086547312,0xcd264358710,0xce174682503,0xce176485230,0xcf176842503,0xd0176845230,0xd1275846310,0xd0178642503,0xcf178645230,0xd1278543601,0xd2286574310]⟩) (.leaf ⟨[480,35,88,137,148,268,274],0x20b1a951845238470566375a6172943760587653402432110,[0x13c678524301,0x13c768542310]⟩)))))
private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[19,28],0x1453041b232a107b69386a3b7922654870b798a659876541a3a9876543210,[0x1f876231504,0x1f876231540,0x1f876235104,0x1f876235140,0x1f872631504,0x1f872631540,0x1f872635104,0x1f872635140,0x20873251046,0x20873251064,0x20873254610,0x20873256410,0x21875463210,0x1f827631504,0x1f827631540,0x1f827635104,0x1f827635140,0x20837251046,0x20837251064,0x20837254610,0x20837256410,0x21857463210,0x20832751046,0x20832751064,0x20832754610,0x20832756410,0x21854763210,0x22821076543,0x1f287631504,0x1f287631540,0x1f287635104,0x1f287635140,0x20387251046,0x20387251064,0x20387254610,0x20387256410,0x21587463210,0x20382751046,0x20382751064,0x20382754610,0x20382756410,0x21584763210,0x22281076543,0x20328751046,0x20328751064,0x20328754610,0x20328756410,0x21548763210,0x22218076543,0x22210876543]⟩) (.leaf ⟨[35,70,176,200,296,336,388],0x125102ba4a63597b957486a3761587465239837654024321001,[0x148785326401,0x148875362401,0x149874365201,0x145546387120,0x142864275310]⟩)) (.leaf ⟨[201,338,420,28,42,49],0xb3a049418532107628069215856467530764312543210,[0xdf876431520]⟩)) (.node (.node (.leaf ⟨[496,69,138,259,268],0x1234541a2b4b396a3a906157685418765240987652421330,[0x8b865471320,0x8b856473102,0x8b865741320,0x8b856743102]⟩) (.leaf ⟨[81,98,140,176,259,276,296,448],0x12365a3294a5098504b8167a67159407653876542003211423,[0x166853674120,0x166853761402]⟩)) (.leaf ⟨[88,168,193,304,322,388],0x1243a364653b407815729677a94365a7856342987654310012210,[0x117876210543,0x120568247013,0x120586427103,0x12c765438210,0x120658274031,0x12c675483201,0x120856472130,0x12c657843021,0x120685724301,0x120865742310,0x11e658732410,0x11e685372140,0x11e865327104]⟩))) (.node (.node (.node (.leaf ⟨[340,424,49,194],0x21b43204a5196083b6437a065a75642896751439876543102210,[0x57847362510,0x57874635210,0x53832756401,0x53875326410,0x54853476210,0x54835742610,0x54847536201,0x54874352601,0x5a876543210]⟩) (.leaf ⟨[138,148,224,262,296,336,385],0x12345a549028b013b077a456a754608967459876543120123321,[0x14f870216534,0x14f872061354,0x15a873265104,0x14f782603154,0x15a783621504,0x14f873652104,0x153783652140,0x15a786312054,0x14f786230514,0x14f876325014,0x153786325410]⟩)) (.leaf ⟨[480,19,73,148,262,280],0x12362404530a4b0a6945ba1367986a598765248765930032211,[0xfe875631402,0xff865734120,0xf0865734210,0x101876534120]⟩)) (.node (.node (.leaf ⟨[480,41,82,148,280],0x2013b454215a4a97056b3674a782650893761549876a341013220,[0xac876543210,0xa6876543210,0x9d576841320,0xb4678542301,0xa0768534210,0xb4687542031,0xa0786534120,0xb5857643021,0xb5875643201,0xa3876543210]⟩) (.leaf ⟨[13,19,70,97,138,176,276,296,448],0x301ba429b40a985529617854846516570476254123033210,[0x171548376210]⟩)) (.leaf ⟨[480,50,76,133,152,266,276],0x3415bab531292480964a05676058726519873615202414330,[0x137785634210,0x138876534210,0x13a786542301]⟩)))) (.node (.node (.node (.node (.leaf ⟨[480,7,280],0x1453b42a3522b3890b767a9865b1687a954a78961423987654132100,[0x36765824103,0x36765824130,0x36765824310,0x36765842103,0x36765842130,0x36765842310,0x36768524103,0x36768524130,0x36768524310,0x36768542103,0x36768542130,0x36768542310,0x36786524103,0x36786524130,0x36786524310,0x36786542103,0x36786542130,0x36786542310]⟩) (.leaf ⟨[49,84,168,194,268,352,400],0x3204250b41a6b4769aa6b5471865981765048796541021033223,[0x156857462310,0x156875643210,0x154764583210,0x154746852310,0x154758643201,0x154785462301,0x159876543210]⟩)) (.leaf ⟨[480,50,84,152,259,268],0x120b5a4213496a40984a7562736858637504987613540123210,[0xf1756832401,0xf1765834201,0xf3768534201,0xeb768524130,0xf3786532401,0xeb786521430]⟩)) (.node (.node (.leaf ⟨[240,25,38,74,140],0x30124aab3952831598ba616057479406587256498765421021330,[0x9a867543210,0x9a876543120,0x9b078654231,0x9b087654321,0x9c157683240,0x9c175683420,0x9d076854321,0x9e176854320,0x9f078564231,0xa0178654320,0x9f087564321,0xa0187654230]⟩) (.leaf ⟨[26,41,81,162,196,268,352,400],0x2013a4a0519643b583694a6567954857641768540310232210,[0x16d875362410,0x168543872610,0x16a832451076]⟩)) (.leaf ⟨[496,41,70,133,138,259,268],0x1245baa59328931495083166072376041876424321550,[]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,56],0x122103ab4439a85ba907b56720798516a638754875361498765243210,[0x77870436521,0x77870463251,0x77870643215,0x77807436521,0x77807463251,0x77807643215,0x78810264537,0x78810624573,0x78810642753,0x78810657243,0x78810675423,0x78810765432,0x77087436521,0x77087463251,0x77087643215,0x78180264537,0x78180624573,0x78180642753,0x78180657243,0x78180675423,0x78180765432,0x78108264537,0x78108624573,0x78108642753,0x78108657243,0x78108675423,0x78108765432,0x79210876543]⟩) (.leaf ⟨[480,49,76,82,138,148,262,280],0x1234a134a529658065a0617903874298756321036251440,[]⟩)) (.leaf ⟨[67,148,168,268,304,448],0x231b54ab32a5198b607a71657485689476a302987653240043211,[0x114872465301,0x114872465310,0x114872643501,0x114872643510,0x10a768354210,0x10a768532410]⟩)) (.node (.leaf ⟨[73,112,146,168,196],0x30120354ba6b5442a6178975984ba673508921756498756b21021303,[0xc5876432510,0xc2876425310,0xc2867452301,0xbc865374210,0xc2865743021,0xbb856724301,0xbb865742310,0xc8087654132,0xd3078534612,0xd3087543621,0xd1086547231,0xd4187536402,0xd1068574213,0xd4178563420,0xd5275486130,0xd4067845213,0xd4076854231,0xd6276843510,0xd2178563240,0xd2187536204]⟩) (.leaf ⟨[480,73,84,140,146,259,280],0x2304a263a159b8409857653a1762941760587651401324320,[0x138678524301,0x138687542310,0x137876534120,0x137867543102]⟩)))))
private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[7,56],0x34430219b1ab205b2a8775a936896745b65879143a7856341298765432100,[0x20874326105,0x20874326150,0x20874326510,0x20874362105,0x20874362150,0x20874362510,0x20874632105,0x20874632150,0x20874632510,0x20847326105,0x20847326150,0x20847326510,0x20847362105,0x20847362150,0x20847362510,0x20847632105,0x20847632150,0x20847632510,0x22865210437,0x22865210473,0x22865210743,0x22865437210,0x22865473210,0x22865743210,0x20487326105,0x20487326150,0x20487326510,0x20487362105,0x20487362150,0x20487362510,0x20487632105,0x20487632150,0x20487632510,0x22685210437,0x22685210473,0x22685210743,0x22685437210,0x22685473210,0x22685743210,0x22658210437,0x22658210473,0x22658210743,0x22658437210,0x22658473210,0x22658743210,0x23876543210]⟩) (.leaf ⟨[81,98,152,164,276,296,448],0x12052135ab390684a57796587460a43876259876453100432112,[0x14a785432610,0x14a875436210,0x145782365401,0x145872635410,0x143768325410,0x14b786542310,0x14b876543210]⟩)) (.leaf ⟨[340,424,14,98,146,193],0x43b5240a9175b062184a5036832657618987635210432410,[0xe0874365210,0xe0847632510,0xe1865743210,0xe2876543210]⟩)) (.node (.node (.leaf ⟨[496,133,138,259,268],0x1256a6592133484a5a307167965238746510987462543210,[0x8c875461320,0x8c875463102,0x8c875641320,0x8c875643102,0x8c876541320,0x8c876543102]⟩) (.leaf ⟨[49,82,164,200,259,268,352,400],0x23453a0a9b52495a6810785781649102765876513010244332,[0x167856734120,0x167857631402]⟩)) (.leaf ⟨[133,168,208,266,276,352],0x125433b474307ab69a326985816754a7856423987651430201102,[0x126674280513,0x120574286103,0x126764825031,0x120754821630,0x11a564781203,0x11a654872130,0x12a768543210,0x122758341620,0x122578436102,0x11c548327610]⟩))) (.node (.node (.node (.leaf ⟨[368,396,161,194],0x12342a054b417653a96608732a70645896714529876514303210,[0x59875423610,0x59875426310,0x58876543210,0x54874652301,0x54876452310,0x54874653201,0x54876453210,0x55865732410,0x55865734210,0x55867532401,0x55867534201,0x5b876543210]⟩) (.leaf ⟨[67,148,168,261,266,304,448],0x1236b534a4210a96b047a9056768953876541098762540321123,[0x157840376215,0x157840732651,0x14d867105432,0x14c867354120,0x14c867531402]⟩)) (.leaf ⟨[480,25,42,82,140,276],0x1223bb1a3b45a96583476548a7063896745987651243122100,[0x102876532410,0xfe675823410,0xfe768532410,0xfe586723140,0xfe857632140]⟩)) (.node (.node (.leaf ⟨[480,84,152,261,266],0x120345431b236ba0a963a74657685408967425398765143012210,[0xaf876543210,0xb7865702143,0xb4856721430,0xb4865724103,0x9c865724310,0x9d857641302,0x9d875643120,0xb8768510324,0xb6768524103,0xb8786513042,0xb6786521430]⟩) (.leaf ⟨[13,35,70,81,148,168,266,304,448],0x1251a3a9a50438629768415943657650487625403213210,[]⟩)) (.leaf ⟨[480,7,44,84,152,265,274],0x124ba219348ba49605a95663754783652487651341232100,[0x135765842103,0x135768524130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[480,19,28],0x1641232b23a7b36549872b9087568a97465a78561423987654132100,[0x3a765821403,0x3a765821430,0x3a765824103,0x3a765824130,0x3a768521403,0x3a768521430,0x3a768524103,0x3a768524130,0x3a786521403,0x3a786521430,0x3a786524103,0x3a786524130,0x3a876521403,0x3a876521430,0x3a876524103,0x3a876524130]⟩) (.leaf ⟨[112,164,200,268,289,322,400],0x12345a5410697a4328b0657a7546890765439876542010231321,[0x157874632501,0x157876435210,0x14d865471032,0x146873561402,0x154873562410,0x154875364201,0x146875364120,0x153865734210,0x153867532401,0x15a786543210]⟩)) (.leaf ⟨[480,49,84,152,268,274],0x4135bab1425972606530875a706389274165987653120342140,[0xef867541320,0xef876543120,0xec856741320,0xec865743120,0xf4867541320,0xec768543201,0xf5768543210,0xf4876543120,0xec786542301,0xf5786542310]⟩)) (.node (.node (.leaf ⟨[240,42,76,134,137],0x1243b56a931982487ab31ba05679406587526498765321043210,[0x9a875642130,0x9a876542310,0xa1865743210,0xa1867543120,0xa2086754231,0xa2087654321,0xa3087654213,0xa0086753241,0xa0087653421,0x9e087654321,0xa4086754132,0xa5176853420,0xa4087654312,0xa5178653240]⟩) (.leaf ⟨[56,97,146,196,273,292,322,392],0x125a42ba619b5043954a68593764783605876512432100132,[0x165816320475,0x165832164057,0x165821635704,0x165863217540]⟩)) (.leaf ⟨[496,70,73,133,138,259,268],0x1234a152a359a65648097139042578032876416543210,[]⟩))) (.node (.node (.node (.leaf ⟨[13,50,84,104],0x201102394b7ab325b9a065a98b65873a78564836715499876543101022,[0x7a876543210,0x7b807654321,0x7c815462730,0x7c815647230,0x7c815274603,0x7d825476310,0x7c815726403,0x7d825743610,0x7e817436502,0x7e817654320,0x7b087654321,0x7c185462730,0x7c185647230,0x7c185274603,0x7d285476310,0x7c185726403,0x7d285743610,0x7e187436502,0x7e187654320,0x7f108547623,0x7f108765432,0x80107465823,0x80107648523,0x80107584632,0x80107856432,0x81108765432]⟩) (.leaf ⟨[480,7,49,74,137,148,268,274],0x1254a4393182a7a5068965498451673547652413212300,[]⟩)) (.leaf ⟨[104,152,196,259,336,416],0x20139a7526a940517688647b386725a43876501987653410102432,[0x10d578436201,0x10d578436210,0x10f658274301,0x10f658274310,0x10f685724301,0x10f685724310,0x111854763102,0x111854763120,0x10a865743210,0x10b876435210]⟩)) (.node (.leaf ⟨[25,100,134,168,208],0x20153b642830a91b5446307b79168a6795a982765498765431010322,[0xc5873615420,0xbb874652130,0xc5876351420,0xbb876425130,0xd7087654321,0xca086543712,0xd8184627530,0xd1184537620,0xd8186472530,0xd1185473620,0xcf085746312,0xd3184726530,0xd4285764301,0xcf087564312,0xd3187462530,0xd4287546301,0xd9185476203]⟩) (.leaf ⟨[480,13,38,84,152,266,273],0x1224a3194b8a35ba46693549675478063587652143121200,[0x13e867531042,0x13f786542031]⟩)))))
private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.leaf ⟨[496,270,137],0x423491382137a1695b6a753a5076248765432987654130210,[0x24875463120,0x24875463210,0x24875643120,0x24875643210,0x24876543120,0x24876543210]⟩) (.leaf ⟨[67,100,138,176,276,296,448],0x12052145a3b5794b3670a965a786284376059876351400342112,[0x14a846725310,0x148763854210,0x144758364210,0x14c687531402]⟩)) (.leaf ⟨[284,480,38,74,146,259],0x23b7a605250943819526a417587436610987640321543210,[0xe2835726410,0xe2853762410,0xe2837524610,0xe2857364210,0xe2873542610,0xe2875346210]⟩)) (.node (.node (.leaf ⟨[195,340,424,13,50],0x2139013aa234a959485587408564067451276541233210,[]⟩) (.leaf ⟨[112,133,162,200,259,296,324,400],0x1234bab593957266810487a075269607354874605101322134,[0x166875416320,0x167875461320,0x168874365102,0x164783465120,0x164874365210]⟩)) (.leaf ⟨[84,133,168,266,304,448],0x1205414b53a409b673a8b2976863745a7862540987653041023121,[0x126874563210,0x129683475102,0x127673845021,0x120762843510,0x12f786452301,0x123687315204,0x11b678532104,0x10f867532140,0x113784362150]⟩))) (.node (.node (.node (.leaf ⟨[332,432,194,259],0x124a5340b142ba7a39669375476853287605149876540213210,[0x5a876352410,0x56875362410,0x5a876354210,0x56875364210,0x5a876532410,0x56875632410,0x5a876534210,0x56875634210,0x5b867453210,0x5b867543210,0x5b876324510,0x5b876325410]⟩) (.leaf ⟨[67,104,133,176,266,276,448],0x12042ab493b50a157946a6710638475876542098376540133221,[0x15b864053217,0x15b864721530,0x14e874631205]⟩)) (.leaf ⟨[480,19,84,152,261,266],0x1253a3192b3ba468543a507679865496745238765413122100,[0xfe856721430,0xfe865724103,0xee865724310,0x100768524103,0x100786521430]⟩)) (.node (.node (.leaf ⟨[480,82,152,265,276],0x3014b52431a476a6095b2674a7856308926715498765241023130,[0xb1876542310,0xa8876543210,0xb4876543021,0xb5875642301,0x9f867541320,0x9c876543120,0xa0875643201,0x9e875643102,0xb6867542301,0xa5768543210,0xb6786543021,0xb9786543201,0xa4786542310]⟩) (.leaf ⟨[19,41,69,138,164,208,262,304,328],0x213ab4ba5b399485a936745587438564376543021102210,[0x173453287610,0x173458732160,0x173874532106]⟩)) (.leaf ⟨[480,13,49,82,152,266,276],0x23065a4390a8147b65a916578463091276587641501304322,[0x135856741320,0x135786543021,0x13b786543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[25,42,52],0x1362021983a210458ba954b936ab4567b654783896745a0987a54312210,[0x3d876542310,0x3e871326054,0x3e871362504,0x3e871632540,0x3f872436510,0x3f872463150,0x3f872643105,0x3e817326054,0x3e817362504,0x3e817632540,0x3f827436510,0x3f827463150,0x3f827643105,0x40810476325,0x40810746352,0x40810764532,0x41810657243,0x41810675423,0x41810765432,0x3e187326054,0x3e187362504,0x3e187632540,0x3f287436510,0x3f287463150,0x3f287643105,0x40180476325,0x40180746352,0x40180764532,0x41180657243,0x41180675423,0x41180765432,0x40108476325,0x40108746352,0x40108764532,0x41108657243,0x41108675423,0x41108765432,0x42210876543]⟩) (.leaf ⟨[82,164,200,262,265,352,400],0x3205a4495b4712a0867a1b657586409617548796542101032233,[0x158875361420,0x154874265310,0x158857631240,0x154847625130,0x159876541320,0x147865743210,0x15a867431520,0x15a876341250]⟩)) (.leaf ⟨[480,44,82,148,259,280],0x23045214bba463a0694a9653718658716504987261540133220,[0xf4765843102,0xf1768542310,0xf2867543021,0xf6875643201,0xed786534120]⟩)) (.node (.node (.leaf ⟨[480,19,76,148,280],0x20130543a6491b87a456b6274a768589376105498765a30110322,[0x9b687532401,0x9b687532410,0x9b867534201,0x9b867534210,0xa2786534201,0xa2786534210,0xa2876532401,0xa2876532410]⟩) (.leaf ⟨[49,73,146,168,196,266,292,336],0x1026a459b343ab856a57749390865376594863547002110221,[0x16f876532410,0x16c543287610,0x16c548732160,0x16c875432106]⟩)) (.leaf ⟨[195,332,432,22,25,37,42],0x34a053195246a093680552837624917487166543210,[]⟩))) (.node (.node (.node (.leaf ⟨[56,73,82,100],0x12210354a546984b581b3a577a962a7840658937b64198736a4203210,[0x7a876541320,0x77875436210,0x77875463201,0x77875643021,0x7e807265143,0x7e807625413,0x7e807652431,0x7d816357042,0x7d816537402,0x7d816375024,0x7d816573420,0x7d816735204,0x7d816753240,0x7e087265143,0x7e087625413,0x7e087652431,0x7d186357042,0x7d186537402,0x7d186375024,0x7d186573420,0x7d186735204,0x7d186753240,0x82108547326,0x82108574362,0x82108754632,0x83107658324,0x83107685342,0x83107865432,0x84108765432]⟩) (.leaf ⟨[480,7,41,81,140,146,266,276],0x1221a5a9358493a3068476598625675417645343211200,[]⟩)) (.leaf ⟨[168,208,259,280,352,388],0x30156a7596032a619574289b748536a42870651987654210210343,[0x113872356401,0x113872356410,0x113873265401,0x113873265410,0x113875623401,0x113875623410,0x112854763102,0x112854763120,0x10b854763210,0x113876532401,0x113876532410,0x112857436102,0x112857436120,0x10b857436210]⟩)) (.node (.leaf ⟨[11,52,200,336,416],0x1243b3452b361a77698ba6735a78516489067452398706543221001,[0xcc758163402,0xcc758163420,0xd3548732106,0xd3548732160,0xcc785613402,0xcc785613420,0xd3584372106,0xd3584372160,0xd7854761302,0xd7854761320,0xc3854327610]⟩) (.leaf ⟨[480,13,49,74,148,262,280],0x1235ba049308420b956a54369675878165487625400322311,[0x13e876541230]⟩)))))

private def rowsTree : BTree Row :=
  .node (.node (.node (.node (subTree_0) (subTree_8)) (.node (subTree_4) (subTree_12))) (.node (.node (subTree_2) (subTree_10)) (.node (subTree_6) (subTree_14)))) (.node (.node (.node (subTree_1) (subTree_9)) (.node (subTree_5) (subTree_13))) (.node (.node (subTree_3) (subTree_11)) (.node (subTree_7) (subTree_15))))


private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

set_option maxHeartbeats 128000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx rowsTree idx = true) := PLift.up (by
  have c0a : checkRange rowsTree 0 8 = true := by decide +kernel
  have c0b : checkRange rowsTree 8 8 = true := by decide +kernel
  have c0 : checkRange rowsTree 0 16 = true := checkRange_add rfl rfl c0a c0b
  have c1a : checkRange rowsTree 16 8 = true := by decide +kernel
  have c1b : checkRange rowsTree 24 8 = true := by decide +kernel
  have c1 : checkRange rowsTree 16 16 = true := checkRange_add rfl rfl c1a c1b
  have c2a : checkRange rowsTree 32 8 = true := by decide +kernel
  have c2b : checkRange rowsTree 40 8 = true := by decide +kernel
  have c2 : checkRange rowsTree 32 16 = true := checkRange_add rfl rfl c2a c2b
  have c3a : checkRange rowsTree 48 8 = true := by decide +kernel
  have c3b : checkRange rowsTree 56 8 = true := by decide +kernel
  have c3 : checkRange rowsTree 48 16 = true := checkRange_add rfl rfl c3a c3b
  have c4 : checkRange rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange rowsTree 368 6 = true := by decide +kernel
  have m0 := checkRange_add rfl rfl c0 c1
  have m1 := checkRange_add rfl rfl c2 c3
  have m2 := checkRange_add rfl rfl c4 c5
  have m3 := checkRange_add rfl rfl c6 c7
  have m4 := checkRange_add rfl rfl c8 c9
  have m5 := checkRange_add rfl rfl c10 c11
  have m6 := checkRange_add rfl rfl c12 c13
  have m7 := checkRange_add rfl rfl c14 c15
  have m8 := checkRange_add rfl rfl c16 c17
  have m9 := checkRange_add rfl rfl c18 c19
  have m10 := checkRange_add rfl rfl c20 c21
  have m11 := checkRange_add rfl rfl c22 c23
  have n0 := checkRange_add rfl rfl m0 m1
  have n1 := checkRange_add rfl rfl m2 m3
  have n2 := checkRange_add rfl rfl m4 m5
  have n3 := checkRange_add rfl rfl m6 m7
  have n4 := checkRange_add rfl rfl m8 m9
  have n5 := checkRange_add rfl rfl m10 m11
  have p0 := checkRange_add rfl rfl n0 n1
  have p1 := checkRange_add rfl rfl n2 n3
  have p2 := checkRange_add rfl rfl n4 n5
  have q0 := checkRange_add rfl rfl p0 p1
  have all_ok := checkRange_add rfl rfl q0 p2
  intro idx hidx
  exact checkRange_mem all_ok (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_empty : (rowsTree.get? 0).map Row.blocks = some [] := by decide

private theorem pullback_coloring_12 (L : Finset (Finset (Fin 12))) (e : Fin 12 ≃ Fin 12)
    (hc : ∃ c : ↑(L.image (Finset.map e.toEmbedding)) → Fin 12,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun A => c ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩, fun A B hne hmeet => ?_⟩
  refine hc ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩
    ⟨B.1.map e.toEmbedding, Finset.mem_image_of_mem _ B.2⟩
    (fun h => hne (Subtype.ext (Finset.map_injective e.toEmbedding (Subtype.mk.inj h)))) ?_
  rw [← Finset.map_inter]; exact hmeet.map

/-- **Unconditional Closure of ALL `|⋃ L_{≥3}| ≤ 9`, `b_max ≤ 5` linear spaces on `Fin 12`**:
Verified against the 374-state `Fin 12` Braun-tree certificate. -/
theorem close_w9_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw9 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 9) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  obtain ⟨e, he⟩ := relabel_support_lt W hw9
  refine pullback_coloring_12 L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hsize a₀ ha₀
  have hL'_le5 : ∀ a ∈ L', a.card ≤ 5 := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hle5 a₀ ha₀
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 9 := by
    intro b hb x hx
    obtain ⟨hbL', hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3
    exact he x₀ (Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩)
  have hJ_max : ∀ b ∈ J \ ∅, b.card ≤ 5 := fun b hb =>
    hL'_le5 b (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_empty all_rows_checked
      J ∅ (Finset.empty_subset _) (by simp [stateOf12])
      (fun _ _ _ h => by simp at h) hJ_large hJ_max hJ_dom hJ_lin
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map

end E19Cert12_w9

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

open scoped Classical

/-- H1: Non-2-colorable `n = 12` cone-pair core (`|⋃ L_{≥3}| = 10`, `36 ≤ L.card`,
`4 ≤ |L_{≥3}| ≤ 15`, `b_max ≤ 5`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Non-2-colorable `n = 12` unique-cone core with a `5`-block (`|⋃ L_{≥3}| = 11`,
`36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 13`, `b_max = 5`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, b.card = 5) →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Non-2-colorable `n = 12` unique-cone core with `b_max = 4` (`|⋃ L_{≥3}| = 11`,
`36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 13`, `b_max = 4`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 4) →
    (∃ b ∈ L, b.card = 4) →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: Non-2-colorable `n = 12` unique-cone all-triples core (`|⋃ L_{≥3}| = 11`,
`36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 15`, `b_max ≤ 3`). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hle5 h36 hm4 hm15 hw11 hMpack hcone2
  by_cases hw9 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 9
  · exact E19Cert12_w9.close_w9_12 L hsize hlin hle5 hw9
  by_cases h2col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h2col
    exact E19H2R1Analytic.color_of_two_colorable_cone_12 L hsize hlin hcov hle5 hw11 c3 hc3
  by_cases hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10
  · exact h1 L hsize hlin hcov hle5 h36 hm4 hm15 hw10 h2col hMpack hcone2
  have hw11_eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 := by omega
  by_cases hm4_eq : (L.filter fun b => 3 ≤ b.card).card = 4
  · exact E19H2R1Analytic.close_m4_w11_12 L hsize hlin hcov hle5 hm4_eq hw11_eq
  have hm5 : 5 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
  have h13_imp := (E19H4Analytic.high_card_L3_bounds_12 L hsize hlin hcov h36).2
  by_cases hex5 : ∃ b ∈ L, b.card = 5
  · obtain ⟨b5, hb5L, hb5c⟩ := hex5
    have hm13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13 := h13_imp ⟨b5, hb5L, by omega⟩
    exact h2 L hsize hlin hcov hle5 ⟨b5, hb5L, hb5c⟩ h36 hm5 hm13 hw11_eq h2col hMpack hcone2
  have hle4 : ∀ b ∈ L, b.card ≤ 4 := by
    intro b hb; have := hle5 b hb; by_contra hgt; exact hex5 ⟨b, hb, by omega⟩
  by_cases hex4 : ∃ b ∈ L, b.card = 4
  · obtain ⟨b4, hb4L, hb4c⟩ := hex4
    have hm13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13 := h13_imp ⟨b4, hb4L, by omega⟩
    exact h3 L hsize hlin hcov hle4 ⟨b4, hb4L, hb4c⟩ h36 hm5 hm13 hw11_eq h2col hMpack hcone2
  have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
    intro b hb; have := hle4 b hb; by_contra hgt; exact hex4 ⟨b, hb, by omega⟩
  exact h4 L hsize hlin hcov hle3 h36 hm5 hm15 hw11_eq h2col hMpack hcone2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
