import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1` — Linear Huge-Block Closure (`7|b| ≥ 5n - 10`) & Dual König Theorem

Unconditionally closes three major infinite sub-families of `R1.H1.R1.H3.R1.H1` (`14 ≤ n`, `n ≤ 2|b|`, `7 ≤ n - |b|`):

1. **At most two blocks of size `≥ 3`** (`color_at_most_two_large`): immediate pullback from ancestor
   `EFLInterval.relabel_at_most_two` and `EFLInterval.color_family`, upgrading `2 ≤ |L_{≥3}|` to `3 ≤ |L_{≥3}|`.
2. **All-`n` Linear Huge-Block Closure (`(5(n - |b|) - 10)/2 ≤ |b|`, hence `7|b| ≥ 5n - 10` for all `n ≥ 14`)**:
   - Peeling `L_U(b)` by minimum `|a ∩ U|` proves degeneracy `≤ ⌊(5u - 10)/2⌋`, yielding a proper
     `(⌊(5u - 10)/2⌋ + 1)`-coloring of `L_U(b)` (`peeling_LU_coloring`).
   - Deficit-prioritized greedy matching extension + König (`color_of_small_outside_plus1`) upgrades
     `E19AsympBlock.color_of_small_outside` from `k + 1 ≤ |b|` to `k ≤ |b| + 1` (for all `u ≥ 7` with
     `(u + 1)(u - 2) < (u - 3)|b|`), closing `(5u - 10)/2 ≤ |b|` unconditionally for all `n ≥ 14`.
3. **Dual König Theorem (`color_of_disjoint_LU`)**: whenever `n ≤ 2|b|` and no block in `L_U(b)` intersects `b`
   (equivalently, no `≥ 3`-block other than `b` meets `b`), peeling gives a `(n - 1)`-coloring of `L_U(b)` and
   König's theorem on the trimmed non-incidence bipartite graph `U × Fin (n - 1)` completes an `n`-coloring.

Splits the remaining narrow band (`n/2 ≤ |b| < (5n - 10)/7` with a `≥ 3`-block hitting `b` and `3 ≤ |L_{≥3}|`)
into two clean subgoals:
- `H1`: Upper band `∃ b ∈ L, 3 * n ≤ 5 * b.card + 5` (i.e. `5|b| ≥ 3n - 5`).
- `H2`: Lower band `∀ b ∈ L, 5 * b.card + 5 < 3 * n` (i.e. `n/2 ≤ |b| < (3n - 5)/5`).
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

open Finset
open scoped Classical

/- ### Part 1: Pullback & closing `|L_{≥3}| ≤ 2` via ancestor `EFLInterval` -/

private theorem color_at_most_two_large {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (htwo : (L.filter fun a => 3 ≤ a.card).card ≤ 2) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨e, he⟩ := EFLInterval.relabel_at_most_two L htwo
  let K : Finset (Finset (Fin n)) := L.image (Finset.map e.toEmbedding)
  have hKsize : ∀ A ∈ K, 2 ≤ A.card := by
    intro A hA
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
    simpa only [Finset.card_map] using hsize U hU
  have hKlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hB
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin U hU W hW fun h => hne (congrArg (Finset.map e.toEmbedding) h)
  obtain ⟨cK, hcK⟩ := EFLInterval.color_family hn K hKlin hKsize he
  let f : L → K := fun A => ⟨A.val.map e.toEmbedding, Finset.mem_image_of_mem _ A.property⟩
  refine ⟨fun A => cK (f A), fun A B hne hmeet => hcK (f A) (f B) ?_ ?_⟩
  · intro heq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val heq)))
  · obtain ⟨x, hx⟩ := hmeet
    exact ⟨e x, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).1,
      Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).2⟩⟩

/- ### Part 2: Minimum-`|a ∩ U|` peeling degeneracy and coloring of `L_U(b)` -/

private theorem min_outside_deg_le {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (S : Finset (Finset (Fin n)))
    (hSsub : S ⊆ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card))
    (a : Finset (Fin n)) (haS : a ∈ S)
    (hmin : ∀ e ∈ S, (a ∩ (Finset.univ \ b)).card ≤ (e ∩ (Finset.univ \ b)).card) :
    let U := Finset.univ \ b
    let u := U.card
    let s := (a ∩ U).card
    ((S.erase a).filter (fun e => (a ∩ e).Nonempty)).card ≤
      s * ((u - s) / (s - 1)) + (if (a ∩ b).Nonempty then (u - s) / s else 0) := by
  intro U u s
  have haLU := hSsub haS
  have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
  have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).1
  have hs2 : 2 ≤ s := (Finset.mem_filter.mp haLU).2
  have hsubU : a ∩ U ⊆ U := Finset.inter_subset_right
  have hUrem : (U \ (a ∩ U)).card = u - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubU]
  let N := (S.erase a).filter (fun e => (a ∩ e).Nonempty)
  let N_U (v : Fin n) := N.filter (fun e => v ∈ e)
  let N_b := N.filter (fun e => (e ∩ (a ∩ b)).Nonempty)
  -- Every neighbor e ∈ N meets a in either a ∩ U or a ∩ b
  have hNcover : N ⊆ (a ∩ U).biUnion N_U ∪ N_b := by
    intro e he
    obtain ⟨heS, ⟨z, hz⟩⟩ := Finset.mem_filter.mp he
    obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
    by_cases hzb : z ∈ b
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ⟨z, Finset.mem_inter.mpr ⟨hze, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩⟩⟩)
    · have hzU : z ∈ a ∩ U := Finset.mem_inter.mpr ⟨hza, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzb⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, hzU, Finset.mem_filter.mpr ⟨he, hze⟩⟩)
  -- Bound each |N_U v| ≤ (u - s) / (s - 1)
  have hNU_le : ∀ v ∈ a ∩ U, (N_U v).card ≤ (u - s) / (s - 1) := by
    intro v hv
    have hva : v ∈ a := (Finset.mem_inter.mp hv).1
    have hdisj : ((N_U v) : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U) \ (a ∩ U)) := by
      intro e₁ h₁ e₂ h₂ hne
      apply Finset.disjoint_left.mpr
      intro w hw₁ hw₂
      have he₁S : e₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
      have he₂S : e₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
      have he₁L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₁S)).1).2
      have he₂L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₂S)).1).2
      have hve₁ : v ∈ e₁ := (Finset.mem_filter.mp h₁).2
      have hve₂ : v ∈ e₂ := (Finset.mem_filter.mp h₂).2
      have hwe₁ : w ∈ e₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₁).1).1
      have hwe₂ : w ∈ e₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₂).1).1
      have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw₁).2 (h ▸ hv)
      have hsub : ({w, v} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have h2 := (Finset.card_pair hwv).symm ▸ Finset.card_le_card hsub
      have h1 := hlin e₁ he₁L e₂ he₂L hne
      omega
    have hlow : ∀ e ∈ N_U v, s - 1 ≤ ((e ∩ U) \ (a ∩ U)).card := by
      intro e he
      have heN := (Finset.mem_filter.mp he).1
      have hve : v ∈ e := (Finset.mem_filter.mp he).2
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).1
      have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).2
      have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub heS)).1).2
      have hcard_inter : ((e ∩ U) ∩ (a ∩ U)).card ≤ 1 := by
        have hsub : (e ∩ U) ∩ (a ∩ U) ⊆ e ∩ a := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
        exact (Finset.card_le_card hsub).trans (hlin e heL a haL hea)
      have hsdiff := Finset.card_sdiff_add_card_inter (e ∩ U) (a ∩ U)
      have hmin_e : s ≤ (e ∩ U).card := hmin e heS
      omega
    have hmul : (N_U v).card * (s - 1) ≤ u - s := by
      calc (N_U v).card * (s - 1)
          = ∑ _e ∈ N_U v, (s - 1) := by simp
        _ ≤ ∑ e ∈ N_U v, ((e ∩ U) \ (a ∩ U)).card := Finset.sum_le_sum hlow
        _ = ((N_U v).biUnion (fun e => (e ∩ U) \ (a ∩ U))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card (fun w hw => by
            obtain ⟨e, _, hwe⟩ := Finset.mem_biUnion.mp hw
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hwe).1).2, (Finset.mem_sdiff.mp hwe).2⟩)
        _ = u - s := hUrem
    exact (Nat.le_div_iff_mul_le (by omega : 0 < s - 1)).mpr hmul
  -- Bound |N_b| ≤ if (a ∩ b).Nonempty then (u - s) / s else 0
  have hNb_le : N_b.card ≤ if (a ∩ b).Nonempty then (u - s) / s else 0 := by
    by_cases hab_ne : (a ∩ b).Nonempty
    · rw [if_pos hab_ne]
      obtain ⟨x, hxab⟩ := hab_ne
      have hx_uniq : ∀ z ∈ a ∩ b, z = x := by
        intro z hz
        exact Finset.card_le_one.mp (hlin a haL b hb hab) z hz x hxab
      have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
      have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
      have hmem_x : ∀ e ∈ N_b, x ∈ e := by
        intro e he
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp he).2
        have hzx := hx_uniq z (Finset.mem_inter.mp hz).2
        exact hzx ▸ (Finset.mem_inter.mp hz).1
      have hdisj : (N_b : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
        intro e₁ h₁ e₂ h₂ hne
        apply Finset.disjoint_left.mpr
        intro w hw₁ hw₂
        have he₁S : e₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have he₂S : e₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        have he₁L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₁S)).1).2
        have he₂L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub he₂S)).1).2
        have hwx : w ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₁).2).2 (h ▸ hxb)
        have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
          · exact Finset.mem_inter.mpr ⟨hmem_x e₁ h₁, hmem_x e₂ h₂⟩
        have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
        have h1 := hlin e₁ he₁L e₂ he₂L hne
        omega
      have hsub_rem : N_b.biUnion (fun e => e ∩ U) ⊆ U \ (a ∩ U) := by
        intro w hw
        obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwe).2, fun hwa => ?_⟩
        have heN := (Finset.mem_filter.mp he).1
        have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).1
        have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp heN).1).2
        have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub heS)).1).2
        have hwx : w ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwe).2).2 (h ▸ hxb)
        have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwe).1, (Finset.mem_inter.mp hwa).1⟩
          · exact Finset.mem_inter.mpr ⟨hmem_x e he, hxa⟩
        have h2 := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
        have h1 := hlin e heL a haL hea
        omega
      have hmul : N_b.card * s ≤ u - s := by
        calc N_b.card * s
            = ∑ _e ∈ N_b, s := by simp
          _ ≤ ∑ e ∈ N_b, (e ∩ U).card := Finset.sum_le_sum fun e he =>
              hmin e (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
          _ = (N_b.biUnion (fun e => e ∩ U)).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub_rem
          _ = u - s := hUrem
      exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr hmul
    · rw [if_neg hab_ne]
      have hemp : N_b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp he).2
        exact hab_ne ⟨z, (Finset.mem_inter.mp hz).2⟩
      simp [hemp]
  calc N.card
      ≤ ((a ∩ U).biUnion N_U ∪ N_b).card := Finset.card_le_card hNcover
    _ ≤ ((a ∩ U).biUnion N_U).card + N_b.card := Finset.card_union_le _ _
    _ ≤ (∑ v ∈ a ∩ U, (N_U v).card) + N_b.card := Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _v ∈ a ∩ U, ((u - s) / (s - 1))) + (if (a ∩ b).Nonempty then (u - s) / s else 0) :=
        Nat.add_le_add (Finset.sum_le_sum hNU_le) hNb_le
    _ = s * ((u - s) / (s - 1)) + (if (a ∩ b).Nonempty then (u - s) / s else 0) := by
        simp [s]

private theorem linear_peel_bound {u s : ℕ} (hu : 2 ≤ u) (hs : 2 ≤ s) (hsu : s ≤ u) :
    s * ((u - s) / (s - 1)) + (u - s) / s ≤ (5 * u - 10) / 2 := by
  by_cases hs2 : s = 2
  · subst hs2; omega
  by_cases hs3 : s = 3
  · subst hs3; omega
  have hs4 : 4 ≤ s := by omega
  set q := (u - s) / (s - 1)
  set r := (u - s) / s
  have hq : (s - 1) * q ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
  have hq3 : 3 * q ≤ u - s := (Nat.mul_le_mul_right q (by omega : 3 ≤ s - 1)).trans hq
  have hr : 4 * r ≤ u - s := (Nat.mul_le_mul_right r hs4).trans (Nat.mul_div_le (u - s) s)
  have hsq : s * q = (s - 1) * q + q := by
    have : s = (s - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

private theorem disjoint_peel_bound {u s : ℕ} (hu : 2 ≤ u) (hs : 2 ≤ s) (hsu : s ≤ u) :
    s * ((u - s) / (s - 1)) ≤ 2 * u - 4 := by
  by_cases hs2 : s = 2
  · subst hs2; omega
  have hs3 : 3 ≤ s := by omega
  set q := (u - s) / (s - 1)
  have hq : (s - 1) * q ≤ u - s := Nat.mul_div_le (u - s) (s - 1)
  have hq2 : 2 * q ≤ u - s := (Nat.mul_le_mul_right q (by omega : 2 ≤ s - 1)).trans hq
  have hsq : s * q = (s - 1) * q + q := by
    have : s = (s - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

private theorem peeling_coloring {n D : ℕ}
    (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter (fun e => (a ∩ e).Nonempty)).card ≤ D) :
    ∃ c : F → Fin (D + 1), ∀ A B : F, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  suffices h : ∀ S : Finset (Finset (Fin n)), S ⊆ F →
      ∃ c : Finset (Fin n) → Fin (D + 1), ∀ a ∈ S, ∀ e ∈ S, a ≠ e → (a ∩ e).Nonempty → c a ≠ c e by
    obtain ⟨c, hc⟩ := h F (Finset.Subset.refl _)
    exact ⟨fun A => c A.1, fun A B hne hmeet => hc A.1 A.2 B.1 B.2 (fun heq => hne (Subtype.ext heq)) hmeet⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSF
    by_cases hne : S.Nonempty
    · obtain ⟨a, haS, hadeg⟩ := hdeg S hSF hne
      obtain ⟨c, hc⟩ := ih (S.erase a) (Finset.erase_ssubset haS) ((Finset.erase_subset a S).trans hSF)
      let N := (S.erase a).filter (fun e => (a ∩ e).Nonempty)
      let used : Finset (Fin (D + 1)) := N.image c
      have hused : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Finset.card_image_le.trans_lt (Nat.lt_succ_of_le hadeg)
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro x hx y hy hxy hmeet
      dsimp only
      by_cases hxa : x = a
      · subst hxa
        have hya : y ≠ x := hxy.symm
        rw [if_pos rfl, if_neg hya]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, hy⟩, hmeet⟩, heq.symm⟩)
      · by_cases hya : y = a
        · subst hya
          rw [if_neg hxa, if_pos rfl]
          intro heq
          rw [Finset.inter_comm] at hmeet
          exact hcol (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, hmeet⟩, heq⟩)
        · rw [if_neg hxa, if_neg hya]
          exact hc x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hmeet
    · exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun a ha => (hne ⟨a, ha⟩).elim⟩

private theorem peeling_LU_coloring {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu2 : 2 ≤ (Finset.univ \ b).card) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin ((5 * U.card - 10) / 2 + 1),
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  apply peeling_coloring LU
  intro S hSF hne
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun e => (e ∩ U).card) hne
  refine ⟨a, haS, ?_⟩
  have h1 := min_outside_deg_le L b hb hlin S hSF a haS hmin
  dsimp only at h1
  have hs2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (hSF haS)).2
  have hsu : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have h2 := linear_peel_bound hu2 hs2 hsu
  dsimp only [U] at h2 ⊢
  split_ifs at h1
  · exact h1.trans h2
  · rw [add_zero] at h1
    exact h1.trans ((Nat.le_add_right _ _).trans h2)

private theorem peeling_disjoint_LU_coloring {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hdisj : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), Disjoint a b) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin (2 * U.card - 3),
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  have hD : 2 * U.card - 4 + 1 = 2 * U.card - 3 := by dsimp only [U]; omega
  suffices h : ∃ c : LU → Fin (2 * U.card - 4 + 1),
      ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B by
    obtain ⟨c, hc⟩ := h
    exact ⟨fun A => Fin.cast hD (c A), fun A B hne hmeet heq =>
      hc A B hne hmeet (Fin.cast_injective hD heq)⟩
  apply peeling_coloring LU
  intro S hSF hne
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun e => (e ∩ U).card) hne
  refine ⟨a, haS, ?_⟩
  have h1 := min_outside_deg_le L b hb hlin S hSF a haS hmin
  dsimp only at h1
  have hnot : ¬ (a ∩ b).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr
    (Finset.disjoint_iff_inter_eq_empty.mp (hdisj a (hSF haS)))
  rw [if_neg hnot, add_zero] at h1
  have hs2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (hSF haS)).2
  have hsu : (a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  exact h1.trans (disjoint_peel_bound hu2 hs2 hsu)

/- ### Part 3: Deficit-prioritized upgrade of `color_of_small_outside` to `k ≤ |b| + 1` -/

private theorem deficit_arith_contra {u b k t m S_good S_U : ℕ}
    (hk_eq : k + 1 = b + t)
    (hu_ge : t + 1 ≤ u)
    (hbal : t = 1 ∧ u ≤ b ∨ t = 2 ∧ (u + 1) * (u - 2) < (u - 3) * b)
    (hm_lt : m < t)
    (hgood : S_good + (t - m) ≤ t * b)
    (hU : S_U ≤ u * (u - 1))
    (hsum : k * u ≤ S_good + S_U + (m * (u - 1) + (k - m) * (t - 1))) : False := by
  rcases hbal with ⟨rfl, hub⟩ | ⟨rfl, hbal2⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    have hkb : k = b := by omega
    subst hkb
    have hu2 : 2 ≤ u := by omega
    have h1 : k * u + 1 ≤ k + u * (u - 1) := by omega
    have h2 : u * (u - 1) + u = u * u := by
      have : (u - 1) + 1 = u := by omega
      nlinarith
    nlinarith
  · have hkb : k = b + 1 := by omega
    subst hkb
    have hu3 : 3 ≤ u := by omega
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 3 := ⟨u - 3, by omega⟩
    have hu1 : u' + 3 - 1 = u' + 2 := by omega
    have hu2 : u' + 3 - 2 = u' + 1 := by omega
    have hu3' : u' + 3 - 3 = u' := by omega
    rw [hu1] at hU hsum
    rw [hu2, hu3'] at hbal2
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · have hsub1 : (b + 1) - 0 = b + 1 := by omega
      rw [hsub1] at hsum
      nlinarith
    · have hsub1 : (b + 1) - 1 = b := by omega
      rw [hsub1] at hsum
      nlinarith

private theorem greedy_matching_step {n t : ℕ}
    (b U b₀ Bcov_c Ucov_c Need : Finset (Fin n))
    (G prevE : Finset (Fin n × Fin n))
    (hb₀_sub : b₀ ⊆ b)
    (hb₀_G : ∀ x ∈ b₀, ∀ y ∈ U, (x, y) ∈ G)
    (hBcov_disj_b0 : ∀ x ∈ b₀, x ∉ Bcov_c)
    (hUcov_sub : Ucov_c ⊆ U)
    (hNeed_sub : Need ⊆ U \ Ucov_c)
    (hForb_bound : ∀ y ∈ Need,
      (b.filter (fun x => (x, y) ∉ G)).card +
      ((prevE.filter (fun e => e.2 = y)).image Prod.fst).card +
      Bcov_c.card + (U \ Ucov_c).card ≤ b.card) :
    ∃ M₁ : Finset (Fin n × Fin n),
      M₁ ⊆ G ∧ Disjoint M₁ prevE ∧
      (∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ M₁, e.1 ∉ Bcov_c ∧ e.2 ∈ U \ Ucov_c) ∧
      (∀ y ∈ Need, ∃ x, (x, y) ∈ M₁) ∧
      (∀ x_star ∈ b₀, (prevE.filter (fun p => p.1 = x_star)).card < t →
        x_star ∉ M₁.image Prod.fst →
        (M₁.filter (fun e => e.1 ∈ b₀ ∧ (prevE.filter (fun p => p.1 = e.1)).card < t)).card +
          Ucov_c.card + (t - 1) ≥ U.card) := by
  -- Phase 1: Greedily cover Need prioritizing x ∈ b₀ with deg_{prevE}(x) < t
  have hex_M₀ : ∀ W ⊆ Need, ∃ M₀ : Finset (Fin n × Fin n),
      M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
      (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ M₀, e.1 ∉ Bcov_c ∧ e.2 ∈ W) ∧
      (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = W.card ∧
      (∀ x_star ∈ b₀, (prevE.filter (fun p => p.1 = x_star)).card < t →
        x_star ∉ M₀.image Prod.fst →
        ∀ e ∈ M₀, (x_star, e.2) ∉ prevE →
          e.1 ∈ b₀ ∧ (prevE.filter (fun p => p.1 = e.1)).card < t) := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, rfl,
        fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert y W' hyW' ihW =>
      intro hWsub
      obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card, hM₀prio⟩ :=
        ihW ((Finset.subset_insert y W').trans hWsub)
      have hyNeed : y ∈ Need := hWsub (Finset.mem_insert_self y W')
      have hyU : y ∈ U := (Finset.mem_sdiff.mp (hNeed_sub hyNeed)).1
      let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
      let usedX : Finset (Fin n) := (prevE.filter (fun e => e.2 = y)).image Prod.fst
      let Forb : Finset (Fin n) := badX ∪ usedX ∪ Bcov_c ∪ M₀.image Prod.fst
      have hW'_le : W'.card + 1 ≤ (U \ Ucov_c).card := by
        have hsub : insert y W' ⊆ U \ Ucov_c := fun z hz => hNeed_sub (hWsub hz)
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hyW'] at this
      have hForb_lt : Forb.card < b.card := by
        have h1 : Forb.card ≤ badX.card + usedX.card + Bcov_c.card + (M₀.image Prod.fst).card := by
          dsimp only [Forb]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
        have h2 : (M₀.image Prod.fst).card ≤ W'.card := Finset.card_image_le.trans (le_of_eq hM₀card)
        have h3 := hForb_bound y hyNeed
        dsimp only [badX, usedX] at h1
        omega
      let Prio : Finset (Fin n) := (b₀ \ Forb).filter (fun x => (prevE.filter (fun p => p.1 = x)).card < t)
      have hex_x : ∃ x ∈ b, x ∉ Forb ∧ (Prio.Nonempty → x ∈ Prio) := by
        by_cases hp : Prio.Nonempty
        · obtain ⟨x, hx⟩ := hp
          have hx1 := (Finset.mem_filter.mp hx).1
          exact ⟨x, hb₀_sub (Finset.mem_sdiff.mp hx1).1, (Finset.mem_sdiff.mp hx1).2, fun _ => hx⟩
        · obtain ⟨x, hxb, hxF⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
          exact ⟨x, hxb, hxF, fun h => (hp h).elim⟩
      obtain ⟨x, hxb, hxForb, hxPrio⟩ := hex_x
      have hx_not_bad : x ∉ badX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hx_not_used : x ∉ usedX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hx_not_Bcov : x ∉ Bcov_c := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hx_not_M0 : x ∉ M₀.image Prod.fst := fun h => hxForb (Finset.mem_union_right _ h)
      have hxyG : (x, y) ∈ G := by
        by_contra hnot; exact hx_not_bad (Finset.mem_filter.mpr ⟨hxb, hnot⟩)
      have hxy_nprev : (x, y) ∉ prevE := fun hmem =>
        hx_not_used (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
      have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
      refine ⟨insert (x, y) M₀, Finset.insert_subset hxyG hM₀G,
        Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro e₁ h₁ e₂ h₂ hne
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact (hne rfl).elim
        · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩),
            fun h => hyW' (by dsimp only at h; rw [h]; exact (hM₀av e₂ h₂').2)⟩
        · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩),
            fun h => hyW' (by dsimp only at h; rw [← h]; exact (hM₀av e₁ h₁').2)⟩
        · exact hM₀m e₁ h₁' e₂ h₂' hne
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hx_not_Bcov, Finset.mem_insert_self y W'⟩
        · exact ⟨(hM₀av e he').1, Finset.mem_insert_of_mem (hM₀av e he').2⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨x, Finset.mem_insert_self _ _⟩
        · obtain ⟨x', hx'⟩ := hM₀cov z hz'; exact ⟨x', Finset.mem_insert_of_mem hx'⟩
      · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW', hM₀card]
      · intro x_star hxs_b0 hxs_deg hxs_nimg e he hxs_nprev
        have hxs_nM0 : x_star ∉ M₀.image Prod.fst := fun h => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact hxs_nimg (Finset.mem_image.mpr ⟨p, Finset.mem_insert_of_mem hp, rfl⟩)
        rcases Finset.mem_insert.mp he with rfl | he'
        · have hxs_nForb : x_star ∉ Forb := by
            intro hF
            dsimp only [Forb] at hF
            rcases Finset.mem_union.mp hF with h1 | hM
            · rcases Finset.mem_union.mp h1 with h2 | hB
              · rcases Finset.mem_union.mp h2 with hbad | hused
                · exact (Finset.mem_filter.mp hbad).2 (hb₀_G x_star hxs_b0 y hyU)
                · obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hused
                  obtain ⟨hpPrev, hp2⟩ := Finset.mem_filter.mp hp
                  have hpeq : p = (x_star, y) := Prod.ext hp1 hp2
                  exact hxs_nprev (hpeq ▸ hpPrev)
              · exact hBcov_disj_b0 x_star hxs_b0 hB
            · exact hxs_nM0 hM
          have hxsP : x_star ∈ Prio := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxs_b0, hxs_nForb⟩, hxs_deg⟩
          have hxP := hxPrio ⟨x_star, hxsP⟩
          exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hxP).1).1, (Finset.mem_filter.mp hxP).2⟩
        · exact hM₀prio x_star hxs_b0 hxs_deg hxs_nM0 e he' hxs_nprev
  obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _, hM₀prio⟩ := hex_M₀ Need (Finset.Subset.refl _)
  -- Phase 2: Greedily extend M₀ over R_U = (U \ Ucov_c) \ Need using deficit-reducing b₀ vertices
  let R_U : Finset (Fin n) := (U \ Ucov_c) \ Need
  have hex_M₁ : ∀ W ⊆ R_U, ∃ M₁ : Finset (Fin n × Fin n),
      M₀ ⊆ M₁ ∧ M₁ ⊆ G ∧ Disjoint M₁ prevE ∧
      (∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ M₁, e.1 ∉ Bcov_c ∧ e.2 ∈ Need ∪ W) ∧
      (∀ x_star ∈ b₀, (prevE.filter (fun p => p.1 = x_star)).card < t →
        x_star ∉ M₁.image Prod.fst →
        ∀ y ∈ W, (x_star, y) ∉ prevE → ∃ x, (x, y) ∈ M₁ ∧ x ∈ b₀ ∧ (prevE.filter (fun p => p.1 = x)).card < t) := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨M₀, Finset.Subset.refl _, hM₀G, hM₀prev, hM₀m,
        fun e he => ⟨(hM₀av e he).1, Finset.mem_union_left _ (hM₀av e he).2⟩,
        fun _ _ _ _ _ hy => (Finset.notMem_empty _ hy).elim⟩
    | @insert y W' hyW' ihW =>
      intro hWsub
      obtain ⟨M₁, hsub0, hM₁G, hM₁prev, hM₁m, hM₁av, hM₁cov⟩ :=
        ihW ((Finset.subset_insert y W').trans hWsub)
      have hyR : y ∈ R_U := hWsub (Finset.mem_insert_self y W')
      have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyR).1).1
      have hy_nNeed : y ∉ Need := (Finset.mem_sdiff.mp hyR).2
      have hy_nM1 : ∀ e ∈ M₁, e.2 ≠ y := by
        intro e he hye
        rcases Finset.mem_union.mp (hM₁av e he).2 with hN | hW'
        · exact hy_nNeed (hye ▸ hN)
        · exact hyW' (hye ▸ hW')
      let Cand : Finset (Fin n) := b₀.filter (fun x =>
        (prevE.filter (fun p => p.1 = x)).card < t ∧ x ∉ M₁.image Prod.fst ∧ (x, y) ∉ prevE)
      by_cases hC : Cand.Nonempty
      · obtain ⟨x, hxC⟩ := hC
        obtain ⟨hxb0, hxdeg, hxnM1, hxynprev⟩ := Finset.mem_filter.mp hxC
        have hxyG : (x, y) ∈ G := hb₀_G x hxb0 y hyU
        refine ⟨insert (x, y) M₁, hsub0.trans (Finset.subset_insert _ _),
          Finset.insert_subset hxyG hM₁G, Finset.disjoint_insert_left.mpr ⟨hxynprev, hM₁prev⟩, ?_, ?_, ?_⟩
        · intro e₁ h₁ e₂ h₂ hne
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hne rfl).elim
          · exact ⟨fun h => hxnM1 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩), fun h => hy_nM1 e₂ h₂' h.symm⟩
          · exact ⟨fun h => hxnM1 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩), fun h => hy_nM1 e₁ h₁' h⟩
          · exact hM₁m e₁ h₁' e₂ h₂' hne
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact ⟨hBcov_disj_b0 x hxb0, Finset.mem_union_right _ (Finset.mem_insert_self y W')⟩
          · refine ⟨(hM₁av e he').1, ?_⟩
            rcases Finset.mem_union.mp (hM₁av e he').2 with hN | hW'
            · exact Finset.mem_union_left _ hN
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hW')
        · intro x_star hxs_b0 hxs_deg hxs_nimg z hz hxs_nprev
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨x, Finset.mem_insert_self _ _, hxb0, hxdeg⟩
          · have hxs_nM1 : x_star ∉ M₁.image Prod.fst := fun h => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
              exact hxs_nimg (Finset.mem_image.mpr ⟨p, Finset.mem_insert_of_mem hp, rfl⟩)
            obtain ⟨x', hx'M, hx'b0, hx'deg⟩ := hM₁cov x_star hxs_b0 hxs_deg hxs_nM1 z hz' hxs_nprev
            exact ⟨x', Finset.mem_insert_of_mem hx'M, hx'b0, hx'deg⟩
      · refine ⟨M₁, hsub0, hM₁G, hM₁prev, hM₁m, ?_, ?_⟩
        · intro e he
          refine ⟨(hM₁av e he).1, ?_⟩
          rcases Finset.mem_union.mp (hM₁av e he).2 with hN | hW'
          · exact Finset.mem_union_left _ hN
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hW')
        · intro x_star hxs_b0 hxs_deg hxs_nimg z hz hxs_nprev
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (hC ⟨x_star, Finset.mem_filter.mpr ⟨hxs_b0, hxs_deg, hxs_nimg, hxs_nprev⟩⟩).elim
          · exact hM₁cov x_star hxs_b0 hxs_deg hxs_nimg z hz' hxs_nprev
  obtain ⟨M₁, hM₀subM₁, hM₁G, hM₁prev, hM₁m, hM₁av, hM₁cov⟩ := hex_M₁ R_U (Finset.Subset.refl _)
  refine ⟨M₁, hM₁G, hM₁prev, hM₁m, ?_, ?_, ?_⟩
  · intro e he
    refine ⟨(hM₁av e he).1, ?_⟩
    rcases Finset.mem_union.mp (hM₁av e he).2 with hN | hR
    · exact hNeed_sub hN
    · exact (Finset.mem_sdiff.mp hR).1
  · intro y hy
    obtain ⟨x, hx0⟩ := hM₀cov y hy
    exact ⟨x, hM₀subM₁ hx0⟩
  · intro x_star hxs_b0 hxs_deg hxs_nimg
    let goodM := M₁.filter (fun e => e.1 ∈ b₀ ∧ (prevE.filter (fun p => p.1 = e.1)).card < t)
    let freeY := (U \ Ucov_c).filter (fun y => (x_star, y) ∉ prevE)
    let blockedY := (U \ Ucov_c).filter (fun y => (x_star, y) ∈ prevE)
    have hpartY : freeY.card + blockedY.card = (U \ Ucov_c).card := by
      have := Finset.card_filter_add_card_filter_not (s := U \ Ucov_c) (fun y => (x_star, y) ∈ prevE)
      change blockedY.card + freeY.card = (U \ Ucov_c).card at this; omega
    have hblk_le : blockedY.card ≤ t - 1 := by
      have hle : blockedY.card ≤ (prevE.filter (fun p => p.1 = x_star)).card := by
        rw [← Finset.card_image_of_injOn (f := fun y => (x_star, y)) (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
      omega
    have hfree_le : freeY.card ≤ goodM.card := by
      have hsubY : freeY ⊆ goodM.image Prod.snd := by
        intro y hy
        obtain ⟨hyDiff, hxs_nprev⟩ := Finset.mem_filter.mp hy
        by_cases hyN : y ∈ Need
        · obtain ⟨x, hx0⟩ := hM₀cov y hyN
          have hxs_nM0 : x_star ∉ M₀.image Prod.fst := fun h => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
            exact hxs_nimg (Finset.mem_image.mpr ⟨p, hM₀subM₁ hp, rfl⟩)
          have hgp := hM₀prio x_star hxs_b0 hxs_deg hxs_nM0 (x, y) hx0 hxs_nprev
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hM₀subM₁ hx0, hgp⟩, rfl⟩
        · have hyR : y ∈ R_U := Finset.mem_sdiff.mpr ⟨hyDiff, hyN⟩
          obtain ⟨x, hx1, hxb0, hxdeg⟩ := hM₁cov x_star hxs_b0 hxs_deg hxs_nimg y hyR hxs_nprev
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hx1, hxb0, hxdeg⟩, rfl⟩
      exact (Finset.card_le_card hsubY).trans Finset.card_image_le
    have hUdiff : (U \ Ucov_c).card + Ucov_c.card = U.card :=
      Finset.card_sdiff_add_card_eq_card hUcov_sub
    change goodM.card + Ucov_c.card + (t - 1) ≥ U.card
    omega

private theorem deficit_telescoping_bound {n u k t : ℕ}
    (b b₀ : Finset (Fin n))
    (Ucov : Fin k → Finset (Fin n))
    (M : Fin k → Finset (Fin n × Fin n))
    (hb₀_sub : b₀ ⊆ b)
    (hk_eq : k + 1 = b.card + t)
    (hu_ge : t + 1 ≤ u)
    (hbal : t = 1 ∧ u ≤ b.card ∨ t = 2 ∧ (u + 1) * (u - 2) < (u - 3) * b.card)
    (hsum_Ucov : ∑ c : Fin k, (Ucov c).card ≤ u * (u - 1))
    (hMmatch : ∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hMdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂))
    (hMdef : ∀ c : Fin k,
      let prevE := (Finset.univ.filter (fun c' : Fin k => c'.val < c.val)).biUnion M
      ∀ x_star ∈ b₀, (prevE.filter (fun p => p.1 = x_star)).card < t →
        x_star ∉ (M c).image Prod.fst →
        ((M c).filter (fun e => e.1 ∈ b₀ ∧ (prevE.filter (fun p => p.1 = e.1)).card < t)).card +
          (Ucov c).card + (t - 1) ≥ u) :
    ∀ x ∈ b₀, t ≤ ((Finset.univ.biUnion M).filter (fun e => e.1 = x)).card := by
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  by_contra hno
  push Not at hno
  obtain ⟨x_star, hxs_b0, hxs_lt⟩ := hno
  let E : ℕ → Finset (Fin n × Fin n) := fun j => (Finset.univ.filter (fun c : Fin k => c.val < j)).biUnion M
  let D : ℕ → ℕ := fun j => ∑ x ∈ b₀, (t - min t ((E j).filter (fun p => p.1 = x)).card)
  have hE0 : E 0 = ∅ := by ext p; simp [E]
  have hEk : E k = allM := by
    ext p; simp only [E, allM, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, _, hp⟩ => ⟨c, hp⟩, fun ⟨c, hp⟩ => ⟨c, c.isLt, hp⟩⟩
  have hD0 : D 0 = t * b₀.card := by simp [D, hE0, Nat.mul_comm]
  have hstep_D : ∀ j (hj : j < k),
      D (j + 1) + ((M ⟨j, hj⟩).filter (fun e => e.1 ∈ b₀ ∧ ((E j).filter (fun p => p.1 = e.1)).card < t)).card = D j := by
    intro j hj
    let c₀ : Fin k := ⟨j, hj⟩
    have hEj1 : E (j + 1) = E j ∪ M c₀ := by
      ext p; simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hlt, hp⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · exact Or.inl ⟨c, h, hp⟩
        · exact Or.inr (by rwa [show c = c₀ from Fin.ext h] at hp)
      · rintro (⟨c, hlt, hp⟩ | hp)
        · exact ⟨c, Nat.lt_succ_of_lt hlt, hp⟩
        · exact ⟨c₀, Nat.lt_succ_self j, hp⟩
    have hdisj_j : Disjoint (E j) (M c₀) := by
      rw [Finset.disjoint_left]
      intro p hpE hpM
      obtain ⟨c, hc, hpMc⟩ := Finset.mem_biUnion.mp hpE
      have hlt := (Finset.mem_filter.mp hc).2
      have hne : c ≠ c₀ := fun h => by rw [h] at hlt; dsimp only [c₀] at hlt; omega
      exact Finset.disjoint_left.mp (hMdisj c c₀ hne) hpMc hpM
    have hdeg_step : ∀ x : Fin n,
        ((E (j + 1)).filter (fun p => p.1 = x)).card =
          ((E j).filter (fun p => p.1 = x)).card + (if x ∈ (M c₀).image Prod.fst then 1 else 0) := by
      intro x
      rw [hEj1, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun p h1 h2 => Finset.disjoint_left.mp hdisj_j (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)]
      congr 1
      by_cases hx : x ∈ (M c₀).image Prod.fst
      · rw [if_pos hx]
        obtain ⟨p₀, hp₀M, hp₀x⟩ := Finset.mem_image.mp hx
        have h1 : ((M c₀).filter (fun p => p.1 = x)).card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => by
          by_contra hne
          exact (hMmatch c₀ e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).1
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        have hpos : 0 < ((M c₀).filter (fun p => p.1 = x)).card :=
          Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀M, hp₀x⟩⟩
        omega
      · rw [if_neg hx]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpx; exact hx (Finset.mem_image.mpr ⟨p, hp, hpx⟩)
    have hgood_eq : ((M c₀).filter (fun e => e.1 ∈ b₀ ∧ ((E j).filter (fun p => p.1 = e.1)).card < t)).card =
        ∑ x ∈ b₀, if x ∈ (M c₀).image Prod.fst ∧ ((E j).filter (fun p => p.1 = x)).card < t then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      symm
      apply Finset.card_bij (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2.1
        exact (Finset.mem_image.mp h1).choose)
      · intro x hx
        have hxb0 := (Finset.mem_filter.mp hx).1
        have h1 := (Finset.mem_filter.mp hx).2.1
        have h2 := (Finset.mem_filter.mp hx).2.2
        have hs := (Finset.mem_image.mp h1).choose_spec
        refine Finset.mem_filter.mpr ⟨hs.1, ?_⟩
        rw [hs.2]; exact ⟨hxb0, h2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hs1 := (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).2.1).choose_spec
        have hs2 := (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).2.1).choose_spec
        rw [← hs1.2, ← hs2.2, heq]
      · intro e he
        obtain ⟨heM, heb0, hedeg⟩ := Finset.mem_filter.mp he
        have hmem : e.1 ∈ b₀.filter (fun x => x ∈ (M c₀).image Prod.fst ∧ ((E j).filter (fun p => p.1 = x)).card < t) :=
          Finset.mem_filter.mpr ⟨heb0, Finset.mem_image.mpr ⟨e, heM, rfl⟩, hedeg⟩
        refine ⟨e.1, hmem, ?_⟩
        have hs := (Finset.mem_image.mp (Finset.mem_filter.mp hmem).2.1).choose_spec
        by_contra hne
        exact (hMmatch c₀ _ hs.1 e heM hne).1 hs.2
    rw [hgood_eq]
    dsimp only [D]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdeg_step x]
    by_cases hx : x ∈ (M c₀).image Prod.fst
    · by_cases hlt : ((E j).filter (fun p => p.1 = x)).card < t
      · rw [if_pos hx, if_pos ⟨hx, hlt⟩]; omega
      · rw [if_pos hx, if_neg (fun h => hlt h.2)]; omega
    · rw [if_neg hx, if_neg (fun h => hx h.1)]; omega
  have htele : ∀ j ≤ k, D j + ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j),
      ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card = D 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj1
      have h1 := ih (by omega)
      have h2 := hstep_D j (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1) =
          insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
        constructor
        · intro hlt; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (rfl | hlt); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt hlt
      rw [hset, Finset.sum_insert (by simp [c₀])]
      dsimp only [c₀] at h2 ⊢
      omega
  have htele_k := htele k le_rfl
  have hfilt_univ : Finset.univ.filter (fun c : Fin k => c.val < k) = Finset.univ := by
    ext c; simp
  rw [hfilt_univ] at htele_k
  let C_hit := Finset.univ.filter (fun c : Fin k => x_star ∈ (M c).image Prod.fst)
  let C_miss := Finset.univ.filter (fun c : Fin k => x_star ∉ (M c).image Prod.fst)
  have hCpart : C_hit.card + C_miss.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun c => x_star ∈ (M c).image Prod.fst)
    simpa [C_hit, C_miss] using this
  have hm_eq : C_hit.card = (allM.filter (fun e => e.1 = x_star)).card := by
    have hdisj_x : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun c => (M c).filter (fun e => e.1 = x_star)) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp (hMdisj c₁ c₂ hne) (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hall_x : allM.filter (fun e => e.1 = x_star) =
        Finset.univ.biUnion (fun c => (M c).filter (fun e => e.1 = x_star)) := by
      ext e; simp [allM, Finset.mem_filter, Finset.mem_biUnion]
    rw [hall_x, Finset.card_biUnion hdisj_x]
    have hterm : ∀ c : Fin k, ((M c).filter (fun e => e.1 = x_star)).card = if c ∈ C_hit then 1 else 0 := by
      intro c
      by_cases hc : c ∈ C_hit
      · rw [if_pos hc]
        obtain ⟨p₀, hp₀M, hp₀x⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
        have h1 : ((M c).filter (fun e => e.1 = x_star)).card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => by
          by_contra hne
          exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).1
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        have hpos : 0 < ((M c).filter (fun e => e.1 = x_star)).card :=
          Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀M, hp₀x⟩⟩
        omega
      · rw [if_neg hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpx; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, hpx⟩⟩)
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext c; simp
  let m := C_hit.card
  have hm_lt : m < t := by dsimp only [m]; rw [hm_eq]; exact hxs_lt
  have hDk_ge : t - m ≤ D k := by
    have hsingle := Finset.single_le_sum (f := fun x => t - min t ((E k).filter (fun p => p.1 = x)).card)
      (fun _ _ => Nat.zero_le _) hxs_b0
    have h1 : ((E k).filter (fun p => p.1 = x_star)).card = m := by rw [hEk, ← hm_eq]
    rw [h1, Nat.min_eq_right (by omega : m ≤ t)] at hsingle
    exact hsingle
  have hEsub : ∀ c : Fin k, E c.val ⊆ allM := fun c p hp => by
    obtain ⟨c', _, hpM⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ _, hpM⟩
  have hdeg_lt_t : ∀ c : Fin k, ((E c.val).filter (fun p => p.1 = x_star)).card < t := fun c =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (hEsub c))).trans_lt hxs_lt
  have hper_c : ∀ c : Fin k,
      u ≤ ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card +
        (Ucov c).card + (if c ∈ C_hit then u - 1 else t - 1) := by
    intro c
    by_cases hc : c ∈ C_hit
    · rw [if_pos hc]
      obtain ⟨p₀, hp₀M, hp₀x⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
      have hpos : 1 ≤ ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card :=
        Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀M, hp₀x ▸ hxs_b0, hp₀x ▸ hdeg_lt_t c⟩⟩
      omega
    · rw [if_neg hc]
      have hmiss : x_star ∉ (M c).image Prod.fst := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hMdef c x_star hxs_b0 (hdeg_lt_t c) hmiss
  have hsum_all : k * u ≤
      (∑ c : Fin k, ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card) +
      (∑ c : Fin k, (Ucov c).card) + (m * (u - 1) + (k - m) * (t - 1)) := by
    have hsum_if : ∑ c : Fin k, (if c ∈ C_hit then u - 1 else t - 1) = m * (u - 1) + (k - m) * (t - 1) := by
      rw [Finset.sum_ite]
      have h1 : Finset.univ.filter (fun c : Fin k => c ∈ C_hit) = C_hit := by ext c; simp
      have h2 : Finset.univ.filter (fun c : Fin k => c ∉ C_hit) = C_miss := by ext c; simp [C_hit, C_miss]
      rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have : C_miss.card = k - m := by omega
      rw [this]
    calc k * u = ∑ _c : Fin k, u := by simp
      _ ≤ ∑ c : Fin k, (((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card +
            (Ucov c).card + (if c ∈ C_hit then u - 1 else t - 1)) := Finset.sum_le_sum fun c _ => hper_c c
      _ = (∑ c : Fin k, ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card) +
            (∑ c : Fin k, (Ucov c).card) + ∑ c : Fin k, (if c ∈ C_hit then u - 1 else t - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [hsum_if]
  have hb0_le : b₀.card ≤ b.card := Finset.card_le_card hb₀_sub
  have hgood_bound : (∑ c : Fin k, ((M c).filter (fun e => e.1 ∈ b₀ ∧ ((E c.val).filter (fun p => p.1 = e.1)).card < t)).card) +
      (t - m) ≤ t * b.card := by
    have hmul_b : t * b₀.card ≤ t * b.card := Nat.mul_le_mul_left t hb0_le
    omega
  exact deficit_arith_contra (u := u) hk_eq hu_ge hbal hm_lt hgood_bound hsum_Ucov hsum_all

private theorem color_of_small_outside_nonempty {n k t : ℕ}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hk_eq : k + 1 = b.card + t)
    (hu_ge : t + 1 ≤ (Finset.univ \ b).card)
    (hbal : t = 1 ∧ (Finset.univ \ b).card ≤ b.card ∨
      t = 2 ∧ ((Finset.univ \ b).card + 1) * ((Finset.univ \ b).card - 2) < ((Finset.univ \ b).card - 3) * b.card)
    (cU : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hnonempty : ∀ c : Fin k, ∃ A, cU A = c) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  have hu_ge' : t + 1 ≤ u := hu_ge
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  let F : ℕ := u - t
  have h1kF : 1 + k + F = n := by dsimp only [F]; omega
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Classification of lines outside {b} ∪ LU as unique pairs in G
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 => haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- b₀: vertices of b lying on NO line of LU
  let b₀ : Finset (Fin n) := b.filter (fun x => ∀ a ∈ LU, x ∉ a)
  have hb₀_sub : b₀ ⊆ b := Finset.filter_subset _ _
  have hb₀_G : ∀ x ∈ b₀, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hx y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
    have hxno : ∀ a ∈ LU, x ∉ a := (Finset.mem_filter.mp hx).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have henotLU : e ∉ LU := fun heLU => hxno e heLU hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb henotLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  -- Degree in G for x ∉ b₀ is at most u - 2 ≤ F; for all x, at most u
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1
  have hG_deg_nonb0 : ∀ x ∈ b, x ∉ b₀ → (G.filter (fun p => p.1 = x)).card ≤ F := by
    intro x hxb hxnot
    have hex : ∃ a ∈ LU, x ∈ a := by
      by_contra hno; push Not at hno
      exact hxnot (Finset.mem_filter.mpr ⟨hxb, hno⟩)
    obtain ⟨a, haLU, hxa⟩ := hex
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have hsub : (G.filter (fun p => p.1 = x)).image Prod.snd ⊆ U \ (a ∩ U) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpG, hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hyU, hpairL⟩ := (hG_mem p).mp hpG
      refine Finset.mem_sdiff.mpr ⟨hyU, fun hya => ?_⟩
      have ha_card : 3 ≤ a.card := by
        have hxnU : x ∉ a ∩ U := fun h => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp h).2
        have hsub' : insert x (a ∩ U) ⊆ a := Finset.insert_subset hxa Finset.inter_subset_left
        have := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hxnU] at this; omega
      have hne : a ≠ {x, p.2} := fun h => by
        rw [h, Finset.card_pair (hne_of_bU x hxb p.2 hyU)] at ha_card; omega
      have hsub2 : ({x, p.2} : Finset (Fin n)) ⊆ a ∩ {x, p.2} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, (Finset.mem_inter.mp hya).1])
      have h2 := (Finset.card_pair (hne_of_bU x hxb p.2 hyU)).symm ▸ Finset.card_le_card hsub2
      have h1 := hlin a haL {x, p.2} (hpx ▸ hpairL) hne
      omega
    have hUrem : (U \ (a ∩ U)).card = u - (a ∩ U).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub
      _ = u - (a ∩ U).card := hUrem
      _ ≤ F := by dsimp only [F]; omega
  -- Count LU lines at each y ∈ U
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hLU_deg_y : ∀ y ∈ U, (LU.filter (fun a => y ∈ a)).card ≤ u - 1 := by
    intro y hyU
    have hex_pt : ∀ a ∈ LU.filter (fun a => y ∈ a), ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      obtain ⟨haLU, hya⟩ := Finset.mem_filter.mp ha
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨hya, hyU⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy_in]; omega : 0 < ((a ∩ U).erase y).card)
      obtain ⟨hwy, hwin⟩ := Finset.mem_erase.mp hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwin).2⟩, (Finset.mem_inter.mp hwin).1⟩
    let pick : Finset (Fin n) → Fin n := fun a => if h : a ∈ LU.filter (fun a => y ∈ a) then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((LU.filter (fun a => y ∈ a) : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ LU.filter (fun a => y ∈ a) := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ LU.filter (fun a => y ∈ a) := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec
      have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw1.2, heq ▸ hw2.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2, (Finset.mem_filter.mp h₂').2⟩
      have h2 := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (LU.filter (fun a => y ∈ a)).card
        = ((LU.filter (fun a => y ∈ a)).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1
      _ = u - 1 := Finset.card_erase_of_mem hyU
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card = (LU.filter (fun a => y ∈ a)).card := by
    intro y _
    have hdisj : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext a
    simp only [Ty, Sy, Finset.mem_union, Finset.mem_filter]
    by_cases h : Disjoint a b
    · tauto
    · have hne : (a ∩ b).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp h
      tauto
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        exact ⟨e, Finset.mem_filter.mpr ⟨heLU, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx; dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1.1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1.2, (Finset.mem_filter.mp hx₁).1⟩
          · exact Finset.mem_inter.mpr ⟨heq ▸ ha2.2, (Finset.mem_filter.mp hx₂).1⟩
        have h2 := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have h1 := hlin a haL b hb hab
        omega
      · intro a ha
        obtain ⟨haLU, hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp haLU).2
            have hxnU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have := Finset.card_le_card (Finset.insert_subset hxa (Finset.inter_subset_left (s₁ := a) (s₂ := U)))
            rw [Finset.card_insert_of_notMem hxnU] at this; omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2 := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have h1 := hlin a haL {x, y} hpairL hne
          omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha'1.1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha'1.2, hxa⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha'1.1).2.1, hya⟩
        have h2 := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have h1 := hlin a' ha'L a haL hne
        omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Color classes of cU on LU
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hclass_pos : ∀ c : Fin k, 1 ≤ (classC c).card := by
    intro c
    obtain ⟨A, hA⟩ := hnonempty c
    exact Finset.card_pos.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA⟩, rfl⟩⟩
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp A.2).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = (classC c).card := by simp
  have hBcov_disj_b0 : ∀ c : Fin k, ∀ x ∈ b₀, x ∉ Bcov c := by
    intro c x hxb0 hxB
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hxb0).2 A.1 A.2 (Finset.mem_inter.mp hxa).1
  have hUcov_ge : ∀ c : Fin k, 2 * (classC c).card ≤ (Ucov c).card := by
    intro c
    have hdisj : ((classC c) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : cU A₁ = c := (Finset.mem_filter.mp hA₁).2
      have hc2 : cU A₂ = c := (Finset.mem_filter.mp hA₂).2
      have hdisjA : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int) (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp A.2).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  -- Total U-coverage across all k colors is at most u * (u - 1)
  have hsum_Ucov : ∑ c : Fin k, (Ucov c).card ≤ u * (u - 1) := by
    have hswap : ∑ c : Fin k, (Ucov c).card = ∑ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card := by
      have h1 : ∀ c : Fin k, (Ucov c).card = ∑ y ∈ U, if y ∈ Ucov c then 1 else 0 := by
        intro c; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext y; simp only [Finset.mem_filter]
        exact ⟨fun hy => ⟨hUcov_sub c hy, hy⟩, fun h => h.2⟩
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hswap]
    calc ∑ y ∈ U, (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
        ≤ ∑ y ∈ U, (LU.filter (fun a => y ∈ a)).card := by
          refine Finset.sum_le_sum fun y hyU => ?_
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((LU.filter (fun a => y ∈ a)).attach).image (fun A => cU ⟨A.1, (Finset.mem_filter.mp A.2).1⟩) := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp haC
            have hmem : A.1 ∈ LU.filter (fun a => y ∈ a) :=
              Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1⟩
            exact Finset.mem_image.mpr ⟨⟨A.1, hmem⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      _ ≤ ∑ _y ∈ U, (u - 1) := Finset.sum_le_sum hLU_deg_y
      _ = u * (u - 1) := by simp [u]
  let need : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  -- Inductive extraction of pairwise edge-disjoint matchings M c ⊆ G with deficit-prioritization
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (need y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ c : Fin k, c.val < j →
        let prevE := (Finset.univ.filter (fun c' : Fin k => c'.val < c.val)).biUnion M
        ∀ x_star ∈ b₀, (prevE.filter (fun p => p.1 = x_star)).card < t →
          x_star ∉ (M c).image Prod.fst →
          ((M c).filter (fun e => e.1 ∈ b₀ ∧ (prevE.filter (fun p => p.1 = e.1)).card < t)).card +
            (Ucov c).card + (t - 1) ≥ u) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun y _ => by simp, fun c hc => by omega⟩
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed, hMdef⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      have hForb_bound : ∀ y ∈ Need,
          (b.filter (fun x => (x, y) ∉ G)).card +
          ((prevE.filter (fun e => e.2 = y)).image Prod.fst).card +
          (Bcov c₀).card + (U \ Ucov c₀).card ≤ b.card := by
        intro y hyNeed
        obtain ⟨hyDiff, hyLt⟩ := Finset.mem_filter.mp hyNeed
        obtain ⟨hyU, _⟩ := Finset.mem_sdiff.mp hyDiff
        have hbad_card : (b.filter (fun x => (x, y) ∉ G)).card = (Ty y).card := by
          have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
          have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
            rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
            congr 1; ext ⟨x, y'⟩
            simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
            constructor
            · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
            · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
          have hdeg := hG_deg_y y hyU
          omega
        have hused_card : ((prevE.filter (fun e => e.2 = y)).image Prod.fst).card ≤ matchedCnt y := by
          have hsub_u : (prevE.filter (fun e => e.2 = y)).image Prod.fst ⊆
              (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).biUnion
                (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst) := by
            intro x hx
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hePrev, hey⟩ := Finset.mem_filter.mp he
            obtain ⟨c, hc, heM⟩ := Finset.mem_biUnion.mp hePrev
            exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2, ⟨e.1, by rwa [← hey]⟩⟩,
              Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hey⟩, rfl⟩⟩
          calc ((prevE.filter (fun e => e.2 = y)).image Prod.fst).card
              ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c),
                  (((M c).filter (fun e => e.2 = y)).image Prod.fst).card :=
                (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
            _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c), 1 := by
                refine Finset.sum_le_sum fun c _ => ?_
                refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_)
                by_contra hne
                exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).2
                  ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
            _ = matchedCnt y := by simp [matchedCnt]
        have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u :=
          Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
        have h3 := hBcov_le c₀
        have h4 := hUcov_ge c₀
        have h5 := hclass_pos c₀
        have hneed_pos : 0 < need y := by omega
        dsimp only [need, F] at hyLt hneed_pos
        omega
      obtain ⟨M₁, hM₁G, hM₁prev, hM₁m, hM₁av, hM₁covN, hM₁def⟩ :=
        greedy_matching_step (t := t) b U b₀ (Bcov c₀) (Ucov c₀) Need G prevE
          hb₀_sub hb₀_G (hBcov_disj_b0 c₀) (hUcov_sub c₀) (Finset.filter_subset _ _) hForb_bound
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₁ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₁G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₁m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc
          exact ⟨(hM₁av e he).1, (Finset.mem_sdiff.mp (hM₁av e he).2).2⟩
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hc2 : c₂.val < j
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) hM₁prev
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hc1 : c₁.val < j
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)) hM₁prev).symm
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]; exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hprev := hMneed y hyU
        have havail_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card +
              (if y ∉ Ucov c₀ then 1 else 0) := by
          by_cases hy0 : y ∉ Ucov c₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, hyc⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, hyc⟩)
                · exact ⟨Nat.lt_succ_self _, hy0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hyc⟩
              refine ⟨?_, hyc⟩
              by_contra hge
              exact hy0 ((Fin.ext (by dsimp only [c₀]; omega) : c = c₀) ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
        have hmatch_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedCnt y + (if ∃ x, (x, y) ∈ M₁ then 1 else 0) := by
          by_cases hy0 : ∃ x, (x, y) ∈ M₁
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hx⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · right; refine ⟨h, ?_⟩
                  have hne : c ≠ c₀ := fun hc => by rw [hc] at h; dsimp only [c₀] at h; omega
                  simpa [M', hne] using hx
                · exact Or.inl h
              · rintro (hc_eq | ⟨hlt, hx⟩)
                · have hceq : c = c₀ := Fin.ext hc_eq
                  refine ⟨by rw [hceq]; exact Nat.lt_succ_self _, ?_⟩
                  rw [hceq]; dsimp only [M']; rw [if_pos rfl]; exact hy0
                · have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
                  exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            obtain ⟨x, hx⟩ := hM₁covN y hyN
            rw [if_pos hy0, if_pos ⟨x, hx⟩]
            change min (need y) _ ≤ matchedCnt y at hprev; omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
      · intro c hcj
        have hprev_eq : (Finset.univ.filter (fun c' : Fin k => c'.val < c.val)).biUnion M' =
            (Finset.univ.filter (fun c' : Fin k => c'.val < c.val)).biUnion M := by
          refine Finset.biUnion_congr rfl fun c' hc' => ?_
          have hlt' := (Finset.mem_filter.mp hc').2
          have hne : c' ≠ c₀ := fun h => by rw [h] at hlt'; dsimp only [c₀] at hlt'; omega
          simp [M', hne]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcj) with hlt | heq
        · have hne : c ≠ c₀ := fun h => by rw [h] at hlt; dsimp only [c₀] at hlt; omega
          dsimp only
          rw [hprev_eq, show M' c = M c by simp [M', hne]]
          exact hMdef c hlt
        · have hceq : c = c₀ := Fin.ext heq
          subst hceq
          dsimp only
          have hprev_c0 : (Finset.univ.filter (fun c' : Fin k => c'.val < c₀.val)).biUnion M = prevE := rfl
          rw [hprev_eq, hprev_c0, show M' c₀ = M₁ by simp [M']]
          exact hM₁def
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed, hMdef⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Prove every x ∈ b₀ has at least t incident edges in allM by telescoping deficit!
  have hb0_matched : ∀ x ∈ b₀, t ≤ (allM.filter (fun e => e.1 = x)).card :=
    deficit_telescoping_bound (u := u) b b₀ Ucov M hb₀_sub hk_eq hu_ge' hbal hsum_Ucov
      hMmatch hMdisj (fun c => hMdef c c.isLt)
  -- Bound degrees of G' = G \ allM by F on both sides!
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hxb0 : x ∈ b₀
      · have hsub_all : allM ⊆ G := Finset.biUnion_subset.mpr fun c _ => hMG c
        have hfilt : G'.filter (fun e => e.1 = x) = (G.filter (fun e => e.1 = x)) \ (allM.filter (fun e => e.1 = x)) := by
          ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hsub_all)]
        have h1 := hG_deg_x x
        have h2 := hb0_matched x hxb0
        dsimp only [F]; omega
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hG_deg_nonb0 x hxb hxb0)
    · have hemp : G'.filter (fun e => e.1 = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hex
        exact hxb (hex ▸ ((hG_mem e).mp (Finset.mem_sdiff.mp he).1).1)
      simp [hemp]
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · have hneed_y := hMneed y hyU
      have havail_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hcompl : (Finset.univ.filter (fun c : Fin k => y ∉ Ucov c)).card +
            (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card = k := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun c => y ∈ Ucov c)
          simpa [add_comm] using this
        have hcov_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (LU.filter (fun a => y ∈ a)).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((LU.filter (fun a => y ∈ a)).attach).image (fun A => cU ⟨A.1, (Finset.mem_filter.mp A.2).1⟩) := by
            intro c hc
            obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp haC
            exact Finset.mem_image.mpr ⟨⟨A.1, Finset.mem_filter.mpr ⟨A.2, (Finset.mem_inter.mp hya).1⟩⟩,
              Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hfilt_eq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
            Finset.univ.filter (fun c : Fin k => y ∉ Ucov c) := by ext c; simp
        rw [hfilt_eq]
        have hdeg_y := hLU_deg_y y hyU
        have hTS := hTy_add_Sy y hyU
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        have hle_min : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card :=
          (le_min le_rfl havail_ge).trans hneed_y
        have hex_edge : ∀ c ∈ Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c),
            ∃ e ∈ allM.filter (fun e => e.2 = y), e ∈ M c := by
          intro c hc
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2.2
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hx⟩, rfl⟩, hx⟩
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
          then (hex_edge c h).choose else (y, y)
        have hinj : Set.InjOn pickE ((Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c) : Finset _) : Set _) := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne) (hex_edge c₁ h₁').choose_spec.2
            (heq ▸ (hex_edge c₂ h₂').choose_spec.2)
        calc need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := hle_min
          _ = ((Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).image pickE).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (allM.filter (fun e => e.2 = y)).card := Finset.card_le_card fun e he => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
              dsimp only [pickE]; rw [dif_pos hc]; exact (hex_edge c hc).choose_spec.1
      have hsub_all : allM ⊆ G := Finset.biUnion_subset.mpr fun c _ => hMG c
      have hfilt : G'.filter (fun e => e.2 = y) = (G.filter (fun e => e.2 = y)) \ (allM.filter (fun e => e.2 = y)) := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hsub_all)]
      have hgy := hG_deg_y y hyU
      dsimp only [need] at hmatched_ge; omega
    · have hemp : G'.filter (fun e => e.2 = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hey
        exact hyU (hey ▸ ((hG_mem e).mp (Finset.mem_sdiff.mp he).1).2.1)
      simp [hemp]
  -- Apply König's theorem from ancestor E19AsympBlock!
  obtain ⟨cG', hcG'_L, hcG'_R⟩ := E19AsympBlock.bipartite_edge_coloring G' F hG'_L hG'_R
  -- Assemble the full proper n-coloring of L!
  have hpair_uniq : ∀ (a : Finset (Fin n)), a ∈ L → a ≠ b → a ∉ LU →
      ∃! p : Fin n × Fin n, p ∈ G ∧ a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    refine ⟨(x, y), ⟨(hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨hpG, heq'⟩
    obtain ⟨hx'b, hy'U, _⟩ := (hG_mem (x', y')).mp hpG
    have hxx' : x' = x := by
      have : x' ∈ ({x, y} : Finset (Fin n)) := heq ▸ heq'.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x' hx'b y hyU)
    have hyy' : y' = y := by
      have : y' ∈ ({x, y} : Finset (Fin n)) := heq ▸ heq'.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x hxb y' hy'U).symm
    exact Prod.ext hxx' hyy'
  let col : Finset (Fin n) → Fin n := fun a =>
    if hab : a = b then ⟨0, by omega⟩
    else if haLU : a ∈ LU then ⟨1 + (cU ⟨a, haLU⟩).val, by have := (cU ⟨a, haLU⟩).isLt; omega⟩
    else if haL : a ∈ L then
      if hpM : (hpair_uniq a haL hab haLU).choose ∈ allM then
        ⟨1 + (Finset.mem_biUnion.mp hpM).choose.val,
          by have := (Finset.mem_biUnion.mp hpM).choose.isLt; omega⟩
      else
        ⟨1 + k + (cG' ⟨(hpair_uniq a haL hab haLU).choose,
            Finset.mem_sdiff.mpr ⟨(hpair_uniq a haL hab haLU).choose_spec.1.1, hpM⟩⟩).val,
          by have := (cG' ⟨(hpair_uniq a haL hab haLU).choose,
            Finset.mem_sdiff.mpr ⟨(hpair_uniq a haL hab haLU).choose_spec.1.1, hpM⟩⟩).isLt; omega⟩
    else ⟨0, by omega⟩
  -- Helper lemmas describing col on each piece
  have hcol_b : col b = ⟨0, by omega⟩ := by dsimp only [col]; rw [dif_pos rfl]
  have hcol_LU : ∀ (a : Finset (Fin n)) (ha : a ∈ LU),
      col a = ⟨1 + (cU ⟨a, ha⟩).val, by have := (cU ⟨a, ha⟩).isLt; omega⟩ := by
    intro a ha
    have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    dsimp only [col]; rw [dif_neg hab, dif_pos ha]
  have hcol_G : ∀ (a : Finset (Fin n)) (haL : a ∈ L) (hab : a ≠ b) (haLU : a ∉ LU)
      (p : Fin n × Fin n) (hpG : p ∈ G) (heq : a = {p.1, p.2}),
      (∀ c : Fin k, p ∈ M c → col a = ⟨1 + c.val, by have := c.isLt; omega⟩) ∧
      (∀ hpM : p ∉ allM, col a = ⟨1 + k + (cG' ⟨p, Finset.mem_sdiff.mpr ⟨hpG, hpM⟩⟩).val,
        by have := (cG' ⟨p, Finset.mem_sdiff.mpr ⟨hpG, hpM⟩⟩).isLt; omega⟩) := by
    intro a haL hab haLU p hpG heq
    have hp_eq : (hpair_uniq a haL hab haLU).choose = p :=
      (hpair_uniq a haL hab haLU).choose_spec.2 p ⟨hpG, heq⟩ |>.symm
    constructor
    · intro c hpMc
      have hpall : p ∈ allM := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hpMc⟩
      have hchoose_eq : (Finset.mem_biUnion.mp (hp_eq.symm ▸ hpall)).choose = c := by
        set c' := (Finset.mem_biUnion.mp (hp_eq.symm ▸ hpall)).choose
        have hc'M : p ∈ M c' := by
          rw [← hp_eq]
          exact (Finset.mem_biUnion.mp (hp_eq.symm ▸ hpall)).choose_spec.2
        by_contra hne
        exact Finset.disjoint_left.mp (hMdisj c' c hne) hc'M hpMc
      dsimp only [col]
      rw [dif_neg hab, dif_neg haLU, dif_pos haL, dif_pos (hp_eq.symm ▸ hpall)]
      exact Fin.ext (congrArg (1 + ·) (congrArg Fin.val hchoose_eq))
    · intro hpM
      dsimp only [col]
      rw [dif_neg hab, dif_neg haLU, dif_pos haL, dif_neg (hp_eq.symm ▸ hpM)]
      exact Fin.ext (congrArg (1 + k + ·) (congrArg (fun x => (cG' x).val) (Subtype.ext hp_eq)))
  -- Verify properness of col on L
  refine ⟨fun A => col A.1, fun A B hne hmeet => ?_⟩
  dsimp only
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  by_cases hAb : A.1 = b
  · rw [hAb, hcol_b]
    have hBb : B.1 ≠ b := hAb ▸ hAB.symm
    by_cases hBLU : B.1 ∈ LU
    · rw [hcol_LU B.1 hBLU]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · obtain ⟨p, ⟨hpG, hpEq⟩, _⟩ := hpair_uniq B.1 B.2 hBb hBLU
      by_cases hpM : p ∈ allM
      · obtain ⟨c, _, hcM⟩ := Finset.mem_biUnion.mp hpM
        rw [(hcol_G B.1 B.2 hBb hBLU p hpG hpEq).1 c hcM]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [(hcol_G B.1 B.2 hBb hBLU p hpG hpEq).2 hpM]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
  · by_cases hBb : B.1 = b
    · rw [hBb, hcol_b]
      by_cases hALU : A.1 ∈ LU
      · rw [hcol_LU A.1 hALU]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · obtain ⟨p, ⟨hpG, hpEq⟩, _⟩ := hpair_uniq A.1 A.2 hAb hALU
        by_cases hpM : p ∈ allM
        · obtain ⟨c, _, hcM⟩ := Finset.mem_biUnion.mp hpM
          rw [(hcol_G A.1 A.2 hAb hALU p hpG hpEq).1 c hcM]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · rw [(hcol_G A.1 A.2 hAb hALU p hpG hpEq).2 hpM]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · by_cases hALU : A.1 ∈ LU <;> by_cases hBLU : B.1 ∈ LU
      · rw [hcol_LU A.1 hALU, hcol_LU B.1 hBLU]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        exact hcU_prop ⟨A.1, hALU⟩ ⟨B.1, hBLU⟩ (fun h' => hAB (Subtype.mk.inj h')) hmeet (Fin.ext (by omega))
      · rw [hcol_LU A.1 hALU]
        obtain ⟨p, ⟨hpG, hpEq⟩, _⟩ := hpair_uniq B.1 B.2 hBb hBLU
        by_cases hpM : p ∈ allM
        · obtain ⟨c, _, hcM⟩ := Finset.mem_biUnion.mp hpM
          rw [(hcol_G B.1 B.2 hBb hBLU p hpG hpEq).1 c hcM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have hceq : cU ⟨A.1, hALU⟩ = c := Fin.ext (by omega)
          have hAinC : A.1 ∈ classC c := Finset.mem_image.mpr ⟨⟨A.1, hALU⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hceq⟩, rfl⟩
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
          rw [hpEq] at hzB
          rcases Finset.mem_insert.mp hzB with rfl | hz2
          · exact (hMavoid c p hcM).1 (Finset.mem_biUnion.mpr ⟨A.1, hAinC, Finset.mem_inter.mpr ⟨hzA, ((hG_mem p).mp hpG).1⟩⟩)
          · rw [Finset.mem_singleton.mp hz2] at hzA
            exact (hMavoid c p hcM).2 (Finset.mem_biUnion.mpr ⟨A.1, hAinC, Finset.mem_inter.mpr ⟨hzA, ((hG_mem p).mp hpG).2.1⟩⟩)
        · rw [(hcol_G B.1 B.2 hBb hBLU p hpG hpEq).2 hpM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := (cU ⟨A.1, hALU⟩).isLt; omega
      · rw [hcol_LU B.1 hBLU]
        obtain ⟨p, ⟨hpG, hpEq⟩, _⟩ := hpair_uniq A.1 A.2 hAb hALU
        by_cases hpM : p ∈ allM
        · obtain ⟨c, _, hcM⟩ := Finset.mem_biUnion.mp hpM
          rw [(hcol_G A.1 A.2 hAb hALU p hpG hpEq).1 c hcM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have hceq : cU ⟨B.1, hBLU⟩ = c := Fin.ext (by omega)
          have hBinC : B.1 ∈ classC c := Finset.mem_image.mpr ⟨⟨B.1, hBLU⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hceq⟩, rfl⟩
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
          rw [hpEq] at hzA
          rcases Finset.mem_insert.mp hzA with rfl | hz2
          · exact (hMavoid c p hcM).1 (Finset.mem_biUnion.mpr ⟨B.1, hBinC, Finset.mem_inter.mpr ⟨hzB, ((hG_mem p).mp hpG).1⟩⟩)
          · rw [Finset.mem_singleton.mp hz2] at hzB
            exact (hMavoid c p hcM).2 (Finset.mem_biUnion.mpr ⟨B.1, hBinC, Finset.mem_inter.mpr ⟨hzB, ((hG_mem p).mp hpG).2.1⟩⟩)
        · rw [(hcol_G A.1 A.2 hAb hALU p hpG hpEq).2 hpM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := (cU ⟨B.1, hBLU⟩).isLt; omega
      · obtain ⟨pA, ⟨hpAG, hpAEq⟩, _⟩ := hpair_uniq A.1 A.2 hAb hALU
        obtain ⟨pB, ⟨hpBG, hpBEq⟩, _⟩ := hpair_uniq B.1 B.2 hBb hBLU
        have hpne : pA ≠ pB := fun h => hAB (hpAEq.trans ((congrArg (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))) h).trans hpBEq.symm))
        have hshare : pA.1 = pB.1 ∨ pA.2 = pB.2 := by
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
          rw [hpAEq] at hzA; rw [hpBEq] at hzB
          have hA1 := ((hG_mem pA).mp hpAG).1; have hA2 := ((hG_mem pA).mp hpAG).2.1
          have hB1 := ((hG_mem pB).mp hpBG).1; have hB2 := ((hG_mem pB).mp hpBG).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
          rcases hzA with rfl | rfl <;> rcases hzB with h | h
          · exact Or.inl h
          · exact (hne_of_bU _ hA1 _ hB2 h).elim
          · exact (hne_of_bU _ hB1 _ hA2 h.symm).elim
          · exact Or.inr h
        by_cases hpAM : pA ∈ allM <;> by_cases hpBM : pB ∈ allM
        · obtain ⟨cA, _, hcAM⟩ := Finset.mem_biUnion.mp hpAM
          obtain ⟨cB, _, hcBM⟩ := Finset.mem_biUnion.mp hpBM
          rw [(hcol_G A.1 A.2 hAb hALU pA hpAG hpAEq).1 cA hcAM,
              (hcol_G B.1 B.2 hBb hBLU pB hpBG hpBEq).1 cB hcBM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have hceq : cA = cB := Fin.ext (by omega)
          subst hceq
          have hm := hMmatch cA pA hcAM pB hcBM hpne
          rcases hshare with h1 | h2 <;> [exact hm.1 h1; exact hm.2 h2]
        · obtain ⟨cA, _, hcAM⟩ := Finset.mem_biUnion.mp hpAM
          rw [(hcol_G A.1 A.2 hAb hALU pA hpAG hpAEq).1 cA hcAM,
              (hcol_G B.1 B.2 hBb hBLU pB hpBG hpBEq).2 hpBM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := cA.isLt; omega
        · obtain ⟨cB, _, hcBM⟩ := Finset.mem_biUnion.mp hpBM
          rw [(hcol_G A.1 A.2 hAb hALU pA hpAG hpAEq).2 hpAM,
              (hcol_G B.1 B.2 hBb hBLU pB hpBG hpBEq).1 cB hcBM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have := cB.isLt; omega
        · rw [(hcol_G A.1 A.2 hAb hALU pA hpAG hpAEq).2 hpAM,
              (hcol_G B.1 B.2 hBb hBLU pB hpBG hpBEq).2 hpBM]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          have hcGeq : cG' ⟨pA, Finset.mem_sdiff.mpr ⟨hpAG, hpAM⟩⟩ = cG' ⟨pB, Finset.mem_sdiff.mpr ⟨hpBG, hpBM⟩⟩ :=
            Fin.ext (by omega)
          have hsubne : (⟨pA, Finset.mem_sdiff.mpr ⟨hpAG, hpAM⟩⟩ : G') ≠ ⟨pB, Finset.mem_sdiff.mpr ⟨hpBG, hpBM⟩⟩ :=
            fun h' => hpne (congrArg Subtype.val h')
          rcases hshare with h1 | h2
          · exact hcG'_L _ _ hsubne h1 hcGeq
          · exact hcG'_R _ _ hsubne h2 hcGeq

private theorem color_of_small_outside_plus1 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu3 : 3 ≤ (Finset.univ \ b).card)
    (hub : (Finset.univ \ b).card ≤ b.card)
    (hbal2 : ((Finset.univ \ b).card + 1) * ((Finset.univ \ b).card - 2) < ((Finset.univ \ b).card - 3) * b.card)
    {k : ℕ} (hk : k ≤ b.card + 1)
    (hcU : ∃ cU : ↑((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hlt : k + 1 ≤ b.card
    · obtain ⟨cU, hcU_prop⟩ := hcU
      refine E19AsympBlock.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
        (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim) ?_ hlt
      exact ⟨fun A => cU ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩, fun A B hne hmeet =>
        hcU_prop ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet⟩
    · obtain ⟨cU, hcU_prop⟩ := hcU
      by_cases hall : ∀ c : Fin k, ∃ A, cU A = c
      · by_cases hkeq : k = b.card
        · exact color_of_small_outside_nonempty (t := 1) L b hb hsize hlin hcov (by omega) (by omega)
            (by omega) (by omega) (Or.inl ⟨rfl, hub⟩) cU hcU_prop hall
        · have hk1 : k = b.card + 1 := by omega
          exact color_of_small_outside_nonempty (t := 2) L b hb hsize hlin hcov (by omega) (by omega)
            (by omega) (by omega) (Or.inr ⟨rfl, hbal2⟩) cU hcU_prop hall
      · push Not at hall
        obtain ⟨c₀, hc₀⟩ := hall
        have hkpos : 0 < k := by have := hsize b hb; omega
        let drop : Fin k → Fin (k - 1) := fun c =>
          if h : c.val < c₀.val then ⟨c.val, by have := c₀.isLt; omega⟩
          else ⟨c.val - 1, by have := c.isLt; omega⟩
        have hdrop_val : ∀ c : Fin k, (drop c).val = if c.val < c₀.val then c.val else c.val - 1 := by
          intro c; dsimp only [drop]; split_ifs <;> rfl
        have hdrop_inj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₀ → c₂ ≠ c₀ → drop c₁ = drop c₂ → c₁ = c₂ := by
          intro c₁ c₂ h1 h2 heq
          have hv := congrArg Fin.val heq
          rw [hdrop_val, hdrop_val] at hv
          have h1v : c₁.val ≠ c₀.val := fun h => h1 (Fin.ext h)
          have h2v : c₂.val ≠ c₀.val := fun h => h2 (Fin.ext h)
          split_ifs at hv <;> exact Fin.ext (by omega)
        refine ih (k - 1) (by omega) (by omega) ⟨fun A => drop (cU A), fun A B hne hmeet heq => ?_⟩
        exact hcU_prop A B hne hmeet (hdrop_inj (cU A) (cU B) (hc₀ A) (hc₀ B) heq)

private theorem color_of_linear_outside {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu7 : 7 ≤ n - b.card)
    (hlin_b : (5 * (n - b.card) - 10) / 2 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hUcard : (Finset.univ \ b).card = n - b.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  have hu7' : 7 ≤ (Finset.univ \ b).card := by omega
  have hub : (Finset.univ \ b).card ≤ b.card := by omega
  have hbal2 : ((Finset.univ \ b).card + 1) * ((Finset.univ \ b).card - 2) <
      ((Finset.univ \ b).card - 3) * b.card := by
    set u := (Finset.univ \ b).card
    obtain ⟨u', hu'⟩ : ∃ u', u = u' + 7 := ⟨u - 7, by omega⟩
    have h2b : 5 * u' + 24 ≤ 2 * b.card := by omega
    have h1 : u - 2 = u' + 5 := by omega
    have h2 : u - 3 = u' + 4 := by omega
    rw [h1, h2, hu']
    nlinarith
  obtain ⟨cU, hcU⟩ := peeling_LU_coloring L b hb hlin (by omega)
  exact color_of_small_outside_plus1 L b hb hsize hlin hcov (by omega) hub hbal2 (by omega) ⟨cU, hcU⟩

/- ### Part 4: Dual König Theorem for `2 * |b| ≥ n` with `L_U(b)` disjoint from `b` -/

private theorem color_of_disjoint_LU {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu2 : 2 ≤ n - b.card)
    (h2b : n ≤ 2 * b.card)
    (hdisj : ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), Disjoint a b) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hub : u ≤ b.card := by omega
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Peel LU into 2u - 3 ≤ n - 1 colors
  have hu2' : 2 ≤ (Finset.univ \ b).card := by dsimp only [U, u] at hbu; omega
  obtain ⟨cU₀, hcU₀⟩ := peeling_disjoint_LU_coloring L b hb hlin hu2' hdisj
  have hfit : 2 * u - 3 ≤ n - 1 := by omega
  let cU : LU → Fin (n - 1) := fun A => Fin.castLE hfit (cU₀ A)
  have hcU : ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := fun A B hne hmeet heq =>
    hcU₀ A B hne hmeet (Fin.castLE_injective hfit heq)
  -- For every y ∈ U, at most u - 1 blocks of LU contain y, leaving ≥ |b| free colors in Fin (n - 1)
  have hLU_deg_y : ∀ y ∈ U, (LU.filter (fun a => y ∈ a)).card ≤ u - 1 := by
    intro y hyU
    have hex_pt : ∀ a ∈ LU.filter (fun a => y ∈ a), ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      obtain ⟨haLU, hya⟩ := Finset.mem_filter.mp ha
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨hya, hyU⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy_in]; omega : 0 < ((a ∩ U).erase y).card)
      obtain ⟨hwy, hwin⟩ := Finset.mem_erase.mp hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwin).2⟩, (Finset.mem_inter.mp hwin).1⟩
    let pick : Finset (Fin n) → Fin n := fun a => if h : a ∈ LU.filter (fun a => y ∈ a) then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((LU.filter (fun a => y ∈ a) : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec; have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw1.2, heq ▸ hw2.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2, (Finset.mem_filter.mp h₂').2⟩
      have h2 := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (LU.filter (fun a => y ∈ a)).card
        = ((LU.filter (fun a => y ∈ a)).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1
      _ = u - 1 := Finset.card_erase_of_mem hyU
  -- Free colors at each y ∈ U, trimmed to exact size |b|
  let freeC : Fin n → Finset (Fin (n - 1)) := fun y =>
    (Finset.univ : Finset (Fin (n - 1))).filter (fun c => ∀ A : LU, y ∈ A.1 → cU A ≠ c)
  have hfree_ge : ∀ y ∈ U, b.card ≤ (freeC y).card := by
    intro y hyU
    let usedC : Finset (Fin (n - 1)) :=
      ((LU.filter (fun a => y ∈ a)).attach).image (fun A => cU ⟨A.1, (Finset.mem_filter.mp A.2).1⟩)
    have hsub : (Finset.univ : Finset (Fin (n - 1))) \ usedC ⊆ freeC y := by
      intro c hc
      obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun A hyA heq => hnot ?_⟩
      exact Finset.mem_image.mpr ⟨⟨A.1, Finset.mem_filter.mpr ⟨A.2, hyA⟩⟩, Finset.mem_attach _ _, heq⟩
    have hused_le : usedC.card ≤ u - 1 :=
      Finset.card_image_le.trans (by simpa using hLU_deg_y y hyU)
    have hdiff : ((Finset.univ : Finset (Fin (n - 1))) \ usedC).card = (n - 1) - usedC.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub
    omega
  let trimC : Fin n → Finset (Fin (n - 1)) := fun y =>
    if hy : y ∈ U then (Finset.exists_subset_card_eq (hfree_ge y hy)).choose else ∅
  have htrim_sub : ∀ y ∈ U, trimC y ⊆ freeC y := fun y hy => by
    dsimp only [trimC]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (hfree_ge y hy)).choose_spec.1
  have htrim_card : ∀ y ∈ U, (trimC y).card = b.card := fun y hy => by
    dsimp only [trimC]; rw [dif_pos hy]; exact (Finset.exists_subset_card_eq (hfree_ge y hy)).choose_spec.2
  -- Build trimmed bipartite graph Htrim ⊆ U × Fin (n - 1)
  let Htrim : Finset (Fin n × Fin (n - 1)) := U.biUnion (fun y => (trimC y).image (fun c => (y, c)))
  have hHtrim_mem : ∀ p : Fin n × Fin (n - 1), p ∈ Htrim ↔ p.1 ∈ U ∧ p.2 ∈ trimC p.1 := by
    intro ⟨y, c⟩
    simp only [Htrim, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨y', hy', c', hc', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hy', hc'⟩
    · rintro ⟨hy, hc⟩; exact ⟨y, hy, c, hc, rfl⟩
  have hH_L : ∀ y : Fin n, (Htrim.filter (fun e => e.1 = y)).card ≤ b.card := by
    intro y
    by_cases hy : y ∈ U
    · have hfilt : Htrim.filter (fun e => e.1 = y) = (trimC y).image (fun c => (y, c)) := by
        ext ⟨y', c⟩; simp only [Finset.mem_filter, hHtrim_mem, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, hc⟩, rfl⟩; exact ⟨c, hc, rfl⟩
        · rintro ⟨c', hc', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hy, hc'⟩, rfl⟩
      rw [hfilt, Finset.card_image_of_injOn (fun _ _ _ _ h => (Prod.mk.inj h).2), htrim_card y hy]
    · have hemp : Htrim.filter (fun e => e.1 = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e he hey; exact hy (hey ▸ (hHtrim_mem e).mp he |>.1)
      simp [hemp]
  have hH_R : ∀ c : Fin (n - 1), (Htrim.filter (fun e => e.2 = c)).card ≤ b.card := by
    intro c
    calc (Htrim.filter (fun e => e.2 = c)).card
        = ((Htrim.filter (fun e => e.2 = c)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      _ ≤ U.card := Finset.card_le_card fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hHtrim_mem p).mp (Finset.mem_filter.mp hp).1).1
      _ ≤ b.card := hub
  -- König edge-coloring of Htrim with |b| colors!
  obtain ⟨φ, hφL, hφR⟩ := E19AsympBlock.bipartite_edge_coloring Htrim b.card hH_L hH_R
  let eB : b ≃ Fin b.card := b.equivFin
  -- At each y ∈ U, c ↦ φ(y, c) is a bijection trimC y ≃ Fin b.card, hence every x ∈ b gets a unique color!
  have hex_c : ∀ (x : Fin n) (hxb : x ∈ b) (y : Fin n) (hyU : y ∈ U),
      ∃ (c : Fin (n - 1)) (hc : c ∈ trimC y),
        φ ⟨(y, c), (hHtrim_mem (y, c)).mpr ⟨hyU, hc⟩⟩ = eB ⟨x, hxb⟩ := by
    intro x hxb y hyU
    let f : trimC y → Fin b.card := fun c => φ ⟨(y, c.1), (hHtrim_mem (y, c.1)).mpr ⟨hyU, c.2⟩⟩
    have hfinj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      have hsubne : (⟨(y, c₁.1), (hHtrim_mem (y, c₁.1)).mpr ⟨hyU, c₁.2⟩⟩ : Htrim) ≠
          ⟨(y, c₂.1), (hHtrim_mem (y, c₂.1)).mpr ⟨hyU, c₂.2⟩⟩ :=
        fun h => hne (Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).2)
      exact hφL _ _ hsubne rfl heq
    have hcard_eq : Fintype.card (trimC y) = Fintype.card (Fin b.card) := by
      rw [Fintype.card_coe, Fintype.card_fin, htrim_card y hyU]
    have hfsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
    obtain ⟨⟨c, hc⟩, hfc⟩ := hfsurj (eB ⟨x, hxb⟩)
    exact ⟨c, hc, hfc⟩
  -- Classification of lines in L \ ({b} ∪ LU) as unique crossing pairs {x, y}
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃! p : Fin n × Fin n, p.1 ∈ b ∧ p.2 ∈ U ∧ a = {p.1, p.2} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 => haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj' : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj', hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    have heq : a = {x, y} := by
      ext z
      have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
        simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      rw [hunion, hx, hy]; simp
    refine ⟨(x, y), ⟨hxb, hyU, heq⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨hx'b, hy'U, heq'⟩
    have hxx' : x' = x := by
      have : x' ∈ ({x, y} : Finset (Fin n)) := heq ▸ heq'.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x' hx'b y hyU)
    have hyy' : y' = y := by
      have : y' ∈ ({x, y} : Finset (Fin n)) := heq ▸ heq'.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x hxb y' hy'U).symm
    exact Prod.ext hxx' hyy'
  -- Assemble the n-coloring of L!
  let col : Finset (Fin n) → Fin n := fun a =>
    if hab : a = b then ⟨n - 1, by omega⟩
    else if haLU : a ∈ LU then ⟨(cU ⟨a, haLU⟩).val, by have := (cU ⟨a, haLU⟩).isLt; omega⟩
    else if haL : a ∈ L then
      let p := (hclass a haL hab haLU).choose
      have hp := (hclass a haL hab haLU).choose_spec.1
      let c := (hex_c p.1 hp.1 p.2 hp.2.1).choose
      ⟨c.val, by have := c.isLt; omega⟩
    else ⟨n - 1, by omega⟩
  have hcol_b : col b = ⟨n - 1, by omega⟩ := by dsimp only [col]; rw [dif_pos rfl]
  have hcol_LU : ∀ (a : Finset (Fin n)) (ha : a ∈ LU),
      col a = ⟨(cU ⟨a, ha⟩).val, by have := (cU ⟨a, ha⟩).isLt; omega⟩ := by
    intro a ha
    have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    dsimp only [col]; rw [dif_neg hab, dif_pos ha]
  have hcol_cross : ∀ (a : Finset (Fin n)) (haL : a ∈ L) (hab : a ≠ b) (haLU : a ∉ LU)
      (x : Fin n) (hxb : x ∈ b) (y : Fin n) (hyU : y ∈ U) (heq : a = {x, y}),
      ∃ (c : Fin (n - 1)) (hc : c ∈ trimC y),
        col a = ⟨c.val, by have := c.isLt; omega⟩ ∧
        φ ⟨(y, c), (hHtrim_mem (y, c)).mpr ⟨hyU, hc⟩⟩ = eB ⟨x, hxb⟩ := by
    intro a haL hab haLU x hxb y hyU heq
    have hp_eq : (hclass a haL hab haLU).choose = (x, y) :=
      ((hclass a haL hab haLU).choose_spec.2 (x, y) ⟨hxb, hyU, heq⟩).symm
    let p := (hclass a haL hab haLU).choose
    have hp := (hclass a haL hab haLU).choose_spec.1
    set c := (hex_c p.1 hp.1 p.2 hp.2.1).choose
    obtain ⟨hc_p, hφ_p⟩ := (hex_c p.1 hp.1 p.2 hp.2.1).choose_spec
    have hpx : p.1 = x := congrArg Prod.fst hp_eq
    have hpy : p.2 = y := congrArg Prod.snd hp_eq
    have hc_trim : c ∈ trimC y := hpy ▸ hc_p
    refine ⟨c, hc_trim, ?_, ?_⟩
    · dsimp only [col]; rw [dif_neg hab, dif_neg haLU, dif_pos haL]
    · have h1 : (⟨(p.2, c), (hHtrim_mem (p.2, c)).mpr ⟨hp.2.1, hc_p⟩⟩ : Htrim) =
          ⟨(y, c), (hHtrim_mem (y, c)).mpr ⟨hyU, hc_trim⟩⟩ := Subtype.ext (Prod.ext hpy rfl)
      have h2 : (⟨p.1, hp.1⟩ : b) = ⟨x, hxb⟩ := Subtype.ext hpx
      rw [← h1, ← h2]; exact hφ_p
  -- Verify properness on L
  refine ⟨fun A => col A.1, fun A B hne hmeet => ?_⟩
  dsimp only
  have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  by_cases hAb : A.1 = b
  · rw [hAb, hcol_b]
    have hBb : B.1 ≠ b := hAb ▸ hAB.symm
    by_cases hBLU : B.1 ∈ LU
    · rw [hcol_LU B.1 hBLU]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (cU ⟨B.1, hBLU⟩).isLt; omega
    · obtain ⟨⟨x, y⟩, ⟨hxb, hyU, heq⟩, _⟩ := hclass B.1 B.2 hBb hBLU
      obtain ⟨c, _, hcolB, _⟩ := hcol_cross B.1 B.2 hBb hBLU x hxb y hyU heq
      rw [hcolB]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := c.isLt; omega
  · by_cases hBb : B.1 = b
    · rw [hBb, hcol_b]
      by_cases hALU : A.1 ∈ LU
      · rw [hcol_LU A.1 hALU]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (cU ⟨A.1, hALU⟩).isLt; omega
      · obtain ⟨⟨x, y⟩, ⟨hxb, hyU, heq⟩, _⟩ := hclass A.1 A.2 hAb hALU
        obtain ⟨c, _, hcolA, _⟩ := hcol_cross A.1 A.2 hAb hALU x hxb y hyU heq
        rw [hcolA]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := c.isLt; omega
    · by_cases hALU : A.1 ∈ LU <;> by_cases hBLU : B.1 ∈ LU
      · rw [hcol_LU A.1 hALU, hcol_LU B.1 hBLU]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        exact hcU ⟨A.1, hALU⟩ ⟨B.1, hBLU⟩ (fun h' => hAB (Subtype.mk.inj h')) hmeet (Fin.ext hv)
      · rw [hcol_LU A.1 hALU]
        obtain ⟨⟨x, y⟩, ⟨hxb, hyU, heq⟩, _⟩ := hclass B.1 B.2 hBb hBLU
        obtain ⟨c, hc_trim, hcolB, _⟩ := hcol_cross B.1 B.2 hBb hBLU x hxb y hyU heq
        rw [hcolB]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        obtain ⟨z, hz⟩ := hmeet
        obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
        rw [heq] at hzB
        rcases Finset.mem_insert.mp hzB with rfl | hz2
        · exact Finset.disjoint_left.mp (hdisj A.1 hALU) hzA hxb
        · rw [Finset.mem_singleton.mp hz2] at hzA
          exact (Finset.mem_filter.mp (htrim_sub y hyU hc_trim)).2 ⟨A.1, hALU⟩ hzA (Fin.ext hv)
      · rw [hcol_LU B.1 hBLU]
        obtain ⟨⟨x, y⟩, ⟨hxb, hyU, heq⟩, _⟩ := hclass A.1 A.2 hAb hALU
        obtain ⟨c, hc_trim, hcolA, _⟩ := hcol_cross A.1 A.2 hAb hALU x hxb y hyU heq
        rw [hcolA]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        obtain ⟨z, hz⟩ := hmeet
        obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
        rw [heq] at hzA
        rcases Finset.mem_insert.mp hzA with rfl | hz2
        · exact Finset.disjoint_left.mp (hdisj B.1 hBLU) hzB hxb
        · rw [Finset.mem_singleton.mp hz2] at hzB
          exact (Finset.mem_filter.mp (htrim_sub y hyU hc_trim)).2 ⟨B.1, hBLU⟩ hzB (Fin.ext hv.symm)
      · obtain ⟨⟨xA, yA⟩, ⟨hxAb, hyAU, heqA⟩, _⟩ := hclass A.1 A.2 hAb hALU
        obtain ⟨⟨xB, yB⟩, ⟨hxBb, hyBU, heqB⟩, _⟩ := hclass B.1 B.2 hBb hBLU
        obtain ⟨cA, hcA_trim, hcolA, hφA⟩ := hcol_cross A.1 A.2 hAb hALU xA hxAb yA hyAU heqA
        obtain ⟨cB, hcB_trim, hcolB, hφB⟩ := hcol_cross B.1 B.2 hBb hBLU xB hxBb yB hyBU heqB
        rw [hcolA, hcolB]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        have hceq : cA = cB := Fin.ext hv
        subst hceq
        obtain ⟨z, hz⟩ := hmeet
        obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
        rw [heqA] at hzA; rw [heqB] at hzB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
        rcases hzA with hzxA | hzyA <;> rcases hzB with hzxB | hzyB
        · have hx_eq : xA = xB := hzxA.symm.trans hzxB
          have hyne : yA ≠ yB := fun h => hAB (heqA.trans ((by rw [hx_eq, h] : ({xA, yA} : Finset (Fin n)) = {xB, yB}).trans heqB.symm))
          have hsubne : (⟨(yA, cA), (hHtrim_mem (yA, cA)).mpr ⟨hyAU, hcA_trim⟩⟩ : Htrim) ≠
              ⟨(yB, cA), (hHtrim_mem (yB, cA)).mpr ⟨hyBU, hcB_trim⟩⟩ :=
            fun h' => hyne (Prod.mk.inj (Subtype.mk.inj h')).1
          have hxx : (⟨xA, hxAb⟩ : b) = ⟨xB, hxBb⟩ := Subtype.ext hx_eq
          exact hφR _ _ hsubne rfl (hφA.trans ((congrArg eB hxx).trans hφB.symm))
        · exact hne_of_bU _ hxAb _ hyBU (hzxA.symm.trans hzyB)
        · exact hne_of_bU _ hxBb _ hyAU (hzxB.symm.trans hzyA)
        · have hy_eq : yA = yB := hzyA.symm.trans hzyB
          have hxne : xA ≠ xB := fun h => hAB (heqA.trans ((by rw [h, hy_eq] : ({xA, yA} : Finset (Fin n)) = {xB, yB}).trans heqB.symm))
          have hsub_eq : (⟨(yA, cA), (hHtrim_mem (yA, cA)).mpr ⟨hyAU, hcA_trim⟩⟩ : Htrim) =
              ⟨(yB, cA), (hHtrim_mem (yB, cA)).mpr ⟨hyBU, hcB_trim⟩⟩ := Subtype.ext (Prod.ext hy_eq rfl)
          have heB_eq : eB ⟨xA, hxAb⟩ = eB ⟨xB, hxBb⟩ := hφA.symm.trans ((congrArg φ hsub_eq).trans hφB)
          exact hxne (Subtype.mk.inj (eB.injective heB_eq))

/- ### Part 5: Hypotheses `H1`, `H2` and main reduction theorem -/

/-- H1: Upper residual band `5 * |b| ≥ 3 * n - 5` (equivalently `3 * n ≤ 5 * |b| + 5`)
with `|b| < (5(n - |b|) - 10)/2` (so `7 * |b| < 5 * n - 10`), `3 ≤ |L_{≥3}|`, and every
half-sized block intersected by an outside `≥ 3`-block. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    (∀ b ∈ L, ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      b.card ≤ ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).erase a).filter
        (fun e => (a ∩ e).Nonempty)).card + 1) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) →
    (∃ b ∈ L, n ≤ 2 * b.card ∧ 3 * n ≤ 5 * b.card + 5) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Lower residual band `n / 2 ≤ |b| < (3 * n - 5) / 5` (all blocks satisfy `5 * |b| + 5 < 3 * n`)
with `3 ≤ |L_{≥3}|` and every half-sized block intersected by an outside `≥ 3`-block. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    (∀ b ∈ L, ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      b.card ≤ ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).erase a).filter
        (fun e => (a ∩ e).Nonempty)).card + 1) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n L hn14 hsize hlin hcov hcore _ hnoNear _ hLUbig hdegBig hbig
  -- Close spaces with at most two blocks of size >= 3 via ancestor EFLInterval
  by_cases htwo : (L.filter fun a => 3 ≤ a.card).card ≤ 2
  · exact color_at_most_two_large (by omega) L hsize hlin htwo
  have hlarge3 : 3 ≤ (L.filter fun a => 3 ≤ a.card).card := by omega
  -- Close all spaces having any block with (5 * (n - |b|) - 10) / 2 <= |b| (in particular 7|b| >= 5n - 10)
  by_cases hlinB : ∃ b ∈ L, (5 * (n - b.card) - 10) / 2 ≤ b.card
  · obtain ⟨b, hb, hlb⟩ := hlinB
    have hu7 : 7 ≤ n - b.card := by
      have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
      omega
    exact color_of_linear_outside L b hb hsize hlin hcov hu7 hlb
  have hnoLin : ∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2 := by
    intro b hb; by_contra hge; exact hlinB ⟨b, hb, by omega⟩
  -- Close all spaces having a half-sized block b with no outside >=3-block hitting b via Dual Konig
  by_cases hdisjB : ∃ b ∈ L, n ≤ 2 * b.card ∧
      ∀ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), Disjoint a b
  · obtain ⟨b, hb, h2b, hdisj⟩ := hdisjB
    have hu2 : 2 ≤ n - b.card := by
      have : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
      omega
    exact color_of_disjoint_LU L b hb hsize hlin hu2 h2b hdisj
  have hhitB : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty := by
    intro b hb h2b
    by_contra hno
    push Not at hno
    exact hdisjB ⟨b, hb, h2b, fun a ha => Finset.disjoint_iff_inter_eq_empty.mpr (hno a ha)⟩
  -- Split remaining narrow band at 5|b| >= 3n - 5 vs 5|b| < 3n - 5
  by_cases hupper : ∃ b ∈ L, 3 * n ≤ 5 * b.card + 5
  · obtain ⟨b, hb, h5b⟩ := hupper
    have h2b : n ≤ 2 * b.card := by omega
    exact h1 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin hLUbig hdegBig hhitB ⟨b, hb, h2b, h5b⟩
  · have hlower : ∀ b ∈ L, 5 * b.card + 5 < 3 * n := by
      intro b hb; by_contra hge; exact hupper ⟨b, hb, by omega⟩
    exact h2 n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin hLUbig hdegBig hhitB hbig hlower

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
