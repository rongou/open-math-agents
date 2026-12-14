import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
A cone vertex is incident only to 2-blocks. Pair-color the blocks outside its star
when there are at most 18 of them, and extend by Hall’s theorem.

In the remaining range, a minimal uncolorable core needs at least two vertices
of degree 8 or more. The Kempe bound and the parity of degrees outside the cone
exclude spaces with at most 17 two-blocks. The remaining cases split by rank.
-/

open Finset
open scoped Classical

namespace E19ConeLow

set_option maxHeartbeats 800000 in
-- Use the full palette outside the cone star. At most ten outside blocks
-- meet any given leaf of the star, which handles Hall sets of size one or two.
theorem extendCone (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (v₀ : Fin 12)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hcW : ∃ cW : ↑(L.filter fun a => v₀ ∉ a) → Fin 12,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cW A ≠ cW B) ∧
      (∀ γ : Fin 12, ((L.filter fun a => v₀ ∉ a).attach.filter (fun A => cW A = γ)).card ≤ 2)) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let W : Finset (Fin 12) := Finset.univ.erase v₀
  have hW_card : W.card = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  let LW := L.filter (fun a => v₀ ∉ a)
  obtain ⟨cW, hcW_prop, hcW_le2⟩ := hcW
  let avail : {w : Fin 12 // w ∈ W} → Finset (Fin 12) := fun w =>
    Finset.univ.filter (fun col : Fin 12 =>
      ∀ A : LW, w.1 ∈ A.1 → cW A ≠ col)
  have hhall : ∀ s : Finset {w : Fin 12 // w ∈ W}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs0 : s = ∅
    · simp [hs0]
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let Aset : Finset (Fin 12) := s.image Subtype.val
    have hA_card : Aset.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hA_subW : Aset ⊆ W := fun x hx => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.2
    have hA_le11 : Aset.card ≤ 11 := hW_card ▸ Finset.card_le_card hA_subW
    let blocked : Finset (Fin 12) := Finset.univ.filter (fun γ : Fin 12 => γ ∉ s.biUnion avail)
    have hcompl_le : (Finset.univ \ s.biUnion avail).card ≤ blocked.card := by
      rw [show Finset.univ \ s.biUnion avail = blocked by ext x; simp [blocked]]
    have hneed : blocked.card + Aset.card ≤ 12 → s.card ≤ (s.biUnion avail).card := by
      intro hba
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (s.biUnion avail))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    apply hneed
    have hB_cov : ∀ γ ∈ blocked, ∀ x ∈ Aset, ∃ B ∈ LW.attach.filter (fun X => cW X = γ), x ∈ B.1 := by
      intro γ hγ x hx
      have hnot := (Finset.mem_filter.mp hγ).2
      obtain ⟨w, hws, rfl⟩ := Finset.mem_image.mp hx
      have hnav : γ ∉ avail w := fun h => hnot (Finset.mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnav
      obtain ⟨B, hwB, hcB⟩ := hnav
      exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcB⟩, hwB⟩
    by_cases ha2 : Aset.card ≤ 2
    · obtain ⟨w, hw⟩ := hs_ne
      let x := w.1
      have hxW : x ∈ W := w.2
      have hxA : x ∈ Aset := Finset.mem_image_of_mem Subtype.val hw
      have hB_le_dx : blocked.card ≤ (LW.filter (fun a => x ∈ a)).card := by
        refine Finset.card_le_card_of_injOn (fun γ => if h : γ ∈ blocked then (hB_cov γ h x hxA).choose.1 else ∅) ?_ ?_
        · intro γ hγ
          have hγ' : γ ∈ blocked := hγ
          change (if h : γ ∈ blocked then (hB_cov γ h x hxA).choose.1 else ∅) ∈ LW.filter (fun a => x ∈ a)
          rw [dif_pos hγ']
          exact Finset.mem_filter.mpr ⟨(hB_cov γ hγ' x hxA).choose.2, (hB_cov γ hγ' x hxA).choose_spec.2⟩
        · intro γ1 h1 γ2 h2 heq
          have h1' : γ1 ∈ blocked := h1
          have h2' : γ2 ∈ blocked := h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          have hsub_eq : (hB_cov γ1 h1' x hxA).choose = (hB_cov γ2 h2' x hxA).choose := Subtype.ext heq
          have c1 := (Finset.mem_filter.mp (hB_cov γ1 h1' x hxA).choose_spec.1).2
          have c2 := (Finset.mem_filter.mp (hB_cov γ2 h2' x hxA).choose_spec.1).2
          rw [← c1, ← c2, hsub_eq]
      have hdx_le10 : (LW.filter (fun a => x ∈ a)).card ≤ 10 := by
        have hpw : ((LW.filter (fun a => x ∈ a)) : Set (Finset (Fin 12))).PairwiseDisjoint (fun a => a.erase x) := by
          intro a ha c hc hac
          change Disjoint (a.erase x) (c.erase x)
          rw [Finset.disjoint_left]; intro y hya hyc
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨_, hyc'⟩ := Finset.mem_erase.mp hyc
          have hsub : ({x, y} : Finset (Fin 12)) ⊆ a ∩ c := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hc).2⟩
            · exact Finset.mem_inter.mpr ⟨hya', hyc'⟩
          have h2 : 2 ≤ (a ∩ c).card := (Finset.card_pair hyx.symm).symm ▸ Finset.card_le_card hsub
          have := hlin a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1 hac
          omega
        have hbi : (LW.filter (fun a => x ∈ a)).biUnion (fun a => a.erase x) ⊆ W.erase x := by
          intro y hy
          obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
          have haLW := (Finset.mem_filter.mp ha).1
          have hnv0 := (Finset.mem_filter.mp haLW).2
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hya'), Finset.mem_univ _⟩⟩
        calc (LW.filter (fun a => x ∈ a)).card
            = ∑ _a ∈ LW.filter (fun a => x ∈ a), 1 := by simp
          _ ≤ ∑ a ∈ LW.filter (fun a => x ∈ a), (a.erase x).card := Finset.sum_le_sum fun a ha => by
              have h2 := hsize a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
          _ = ((LW.filter (fun a => x ∈ a)).biUnion (fun a => a.erase x)).card := (Finset.card_biUnion hpw).symm
          _ ≤ (W.erase x).card := Finset.card_le_card hbi
          _ = 10 := by rw [Finset.card_erase_of_mem hxW, hW_card]
      omega
    · have ha3 : 3 ≤ Aset.card := by
        have hpos : 0 < Aset.card := hA_card ▸ Finset.card_pos.mpr hs_ne
        omega
      by_cases ha11 : Aset.card = 11
      · have hB0 : blocked = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ
          let Cg := LW.attach.filter (fun X => cW X = γ)
          have hcov_A : Aset ⊆ Cg.biUnion (fun B => B.1) := fun x hx => by
            obtain ⟨B, hB, hxB⟩ := hB_cov γ hγ x hx
            exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
          have hsum_ge : 11 ≤ ∑ B ∈ Cg, B.1.card :=
            ha11 ▸ (Finset.card_le_card hcov_A).trans Finset.card_biUnion_le
          have hsum_le : ∑ B ∈ Cg, B.1.card ≤ Cg.card * 5 := by
            calc _ ≤ ∑ _B ∈ Cg, 5 := Finset.sum_le_sum fun B _ => hle5 B.1 (Finset.mem_filter.mp B.2).1
              _ = Cg.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
          have hle2 : Cg.card ≤ 2 := hcW_le2 γ
          omega
        rw [hB0, Finset.card_empty]; omega
      · have hper_γ : ∀ γ ∈ blocked,
            Aset.card * (Aset.card - 2) ≤
              2 * ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) := by
          intro γ hγ
          let Cg := LW.attach.filter (fun X => cW X = γ)
          have hcov_A : Aset ⊆ Cg.biUnion (fun B => B.1 ∩ Aset) := by
            intro x hx
            obtain ⟨B, hB, hxB⟩ := hB_cov γ hγ x hx
            exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩
          have hsum_ge : Aset.card ≤ ∑ B ∈ Cg, (B.1 ∩ Aset).card :=
            (Finset.card_le_card hcov_A).trans Finset.card_biUnion_le
          have hle2 : Cg.card ≤ 2 := hcW_le2 γ
          have hcases : Cg.card = 0 ∨ Cg.card = 1 ∨ Cg.card = 2 := by omega
          change Aset.card * (Aset.card - 2) ≤ 2 * ∑ B ∈ Cg, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)
          rcases hcases with hc0 | hc1 | hc2
          · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_ge; exfalso; omega
          · obtain ⟨B1, hB1⟩ := Finset.card_eq_one.mp hc1
            rw [hB1, Finset.sum_singleton] at hsum_ge ⊢
            set x := (B1.1 ∩ Aset).card
            have hx_ge : Aset.card ≤ x := hsum_ge
            have h1 : Aset.card * (Aset.card - 2) ≤ x * (x - 1) :=
              Nat.mul_le_mul hx_ge (by omega)
            omega
          · obtain ⟨B1, B2, hB12, hB_eq⟩ := Finset.card_eq_two.mp hc2
            rw [hB_eq, Finset.sum_pair hB12] at hsum_ge ⊢
            set x := (B1.1 ∩ Aset).card
            set y := (B2.1 ∩ Aset).card
            by_cases hx0 : x = 0
            · rw [hx0] at hsum_ge ⊢
              simp only [zero_mul, zero_add]
              have hy_ge : Aset.card ≤ y := by omega
              have h1 : Aset.card * (Aset.card - 2) ≤ y * (y - 1) :=
                Nat.mul_le_mul hy_ge (by omega)
              omega
            · by_cases hy0 : y = 0
              · rw [hy0] at hsum_ge ⊢
                simp only [zero_mul, add_zero]
                have hx_ge : Aset.card ≤ x := by omega
                have h1 : Aset.card * (Aset.card - 2) ≤ x * (x - 1) :=
                  Nat.mul_le_mul hx_ge (by omega)
                omega
              · zify [show 2 ≤ Aset.card by omega, show 1 ≤ x by omega, show 1 ≤ y by omega]
                nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
        have htot_pairs : ∑ γ ∈ blocked, ∑ B ∈ LW.attach.filter (fun X => cW X = γ),
            (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤ Aset.card * (Aset.card - 1) := by
          have hsub_tot : ∑ γ ∈ blocked, ∑ B ∈ LW.attach.filter (fun X => cW X = γ),
              (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤
              ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) := by
            rw [← Finset.sum_biUnion]
            · exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
                (fun _ _ _ => Nat.zero_le _)
            · intro γ1 _ γ2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro B h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hpw : (LW.attach : Set LW).PairwiseDisjoint (fun B => (B.1 ∩ Aset).offDiag) := by
            intro B1 _ B2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro p hp1 hp2
            obtain ⟨hp1a, hp1b, hne_p⟩ := Finset.mem_offDiag.mp hp1
            obtain ⟨hp2a, hp2b, _⟩ := Finset.mem_offDiag.mp hp2
            have hsub : ({p.1, p.2} : Finset (Fin 12)) ⊆ B1.1 ∩ B2.1 := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1a).1, (Finset.mem_inter.mp hp2a).1⟩
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1b).1, (Finset.mem_inter.mp hp2b).1⟩
            have h2 : 2 ≤ (B1.1 ∩ B2.1).card := (Finset.card_pair hne_p).symm ▸ Finset.card_le_card hsub
            have := hlin B1.1 (Finset.mem_filter.mp B1.2).1 B2.1 (Finset.mem_filter.mp B2.2).1
              (fun h => hne (Subtype.ext h))
            omega
          have hbi_sub : LW.attach.biUnion (fun B => (B.1 ∩ Aset).offDiag) ⊆ Aset.offDiag := by
            intro p hp
            obtain ⟨B, _, hpB⟩ := Finset.mem_biUnion.mp hp
            obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hpB
            exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hne⟩
          have hoff : ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤ Aset.card * (Aset.card - 1) := by
            have heq_off : ∀ S : Finset (Fin 12), S.offDiag.card = S.card * (S.card - 1) := fun S => by
              rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
            calc ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)
                = ∑ B ∈ LW.attach, (B.1 ∩ Aset).offDiag.card := Finset.sum_congr rfl fun B _ => (heq_off _).symm
              _ = (LW.attach.biUnion (fun B => (B.1 ∩ Aset).offDiag)).card := (Finset.card_biUnion hpw).symm
              _ ≤ Aset.offDiag.card := Finset.card_le_card hbi_sub
              _ = Aset.card * (Aset.card - 1) := heq_off Aset
          exact hsub_tot.trans hoff
        have hmul_ineq : blocked.card * (Aset.card * (Aset.card - 2)) ≤ 2 * (Aset.card * (Aset.card - 1)) := by
          calc blocked.card * (Aset.card * (Aset.card - 2))
              = ∑ _γ ∈ blocked, (Aset.card * (Aset.card - 2)) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ γ ∈ blocked, (2 * ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)) :=
                Finset.sum_le_sum hper_γ
            _ = 2 * ∑ γ ∈ blocked, ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * (Aset.card * (Aset.card - 1)) := Nat.mul_le_mul_left 2 htot_pairs
        have hcancel : blocked.card * (Aset.card - 2) ≤ 2 * (Aset.card - 1) := by
          have h1 : Aset.card * (blocked.card * (Aset.card - 2)) ≤ Aset.card * (2 * (Aset.card - 1)) := by
            linarith
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have ha_le10 : Aset.card ≤ 10 := by omega
        interval_cases ha_val : Aset.card <;> omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hhall
  have hcone_w : ∀ A : L, v₀ ∈ A.1 → ∃ w : {w : Fin 12 // w ∈ W}, A.1 = {v₀, w.1} := by
    intro A hv₀A
    have h2 := hcone A.1 A.2 hv₀A
    have hne : (A.1.erase v₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₀A, h2]; omega)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwne, hwA⟩ := Finset.mem_erase.mp hw
    refine ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ _⟩⟩, ?_⟩
    have hsub : ({v₀, w} : Finset (Fin 12)) ⊆ A.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwne.symm, h2])).symm
  let col : L → Fin 12 := fun A =>
    if h : v₀ ∈ A.1 then f (hcone_w A h).choose
    else (cW ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h⟩⟩)
  refine ⟨col, fun A B hne hmeet hceq => ?_⟩
  dsimp only [col] at hceq
  by_cases hA : v₀ ∈ A.1 <;> by_cases hB : v₀ ∈ B.1
  · rw [dif_pos hA, dif_pos hB] at hceq
    have hw_eq := hf_inj hceq
    have hAeq := (hcone_w A hA).choose_spec
    have hBeq := (hcone_w B hB).choose_spec
    exact hne (Subtype.ext (hAeq.trans (by rw [hw_eq, ← hBeq])))
  · rw [dif_pos hA, dif_neg hB] at hceq
    set w := (hcone_w A hA).choose
    have hAeq : A.1 = {v₀, w.1} := (hcone_w A hA).choose_spec
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with rfl | rfl
    · exact hB hzB
    · have hmem := (Finset.mem_filter.mp (hf_mem w)).2 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB⟩⟩ hzB
      exact hmem hceq.symm
  · rw [dif_neg hA, dif_pos hB] at hceq
    set w := (hcone_w B hB).choose
    have hBeq : B.1 = {v₀, w.1} := (hcone_w B hB).choose_spec
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with rfl | rfl
    · exact hA hzA
    · have hmem := (Finset.mem_filter.mp (hf_mem w)).2 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA⟩⟩ hzA
      exact hmem hceq
  · rw [dif_neg hA, dif_neg hB] at hceq
    have hc_eq := hceq
    exact hcW_prop ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet hc_eq

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block
private abbrev dg (S : Space) (v : Fin 12) := (S.filter fun b => v ∈ b).card
private abbrev ed (S : Space) (v : Fin 12) := S.filter fun b => b.card = 2 ∧ v ∈ b
private abbrev edges (S : Space) := S.filter fun b => b.card = 2
private abbrev proper (S : Space) (c : Block → Fin 12) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

private lemma pair_eq {b : Block} {u v : Fin 12} (huv : u ≠ v)
    (hb : b.card = 2) (hu : u ∈ b) (hv : v ∈ b) : b = {u, v} := by
  apply (eq_of_subset_of_card_le _ _).symm
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [card_pair huv, hb]

private lemma coneEdges (L : Space) (z : Fin 12)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hz : ∀ a ∈ L, z ∈ a → a.card = 2) :
    (ed L z).card = 11 := by
  have heq : ed L z = (univ.erase z).image (fun x => ({z,x} : Block)) := by
    apply Finset.ext
    intro e
    constructor
    · intro he
      obtain ⟨heL, he2, hze⟩ := mem_filter.mp he
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hze, he2]; decide :
        0 < (e.erase z).card)
      obtain ⟨hxz, hxe⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x, by simp [hxz], (pair_eq hxz.symm he2 hze hxe).symm⟩
    · rintro he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      have hxz := (mem_erase.mp hx).1
      obtain ⟨e, heL, hze, hxe⟩ := hcov z x hxz.symm
      rw [pair_eq hxz.symm (hz e heL hze) hze hxe] at heL
      exact mem_filter.mpr ⟨heL, card_pair hxz.symm, by simp⟩
  rw [heq, card_image_of_injOn, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  intro x hx y _ h
  change ({z,x} : Block) = {z,y} at h
  have hxy : x ∈ ({z,y} : Block) := by
    rw [← h]
    exact mem_insert_of_mem (mem_singleton_self x)
  simpa [(mem_erase.mp hx).1] using hxy

theorem closeSmall
    (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (v₀ : Fin 12)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hcard : L.card ≤ 29) :
    ∃ c : L → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let LW := L.filter (fun a => v₀ ∉ a)
  have hstar_eq : (L.filter fun a => v₀ ∈ a) = ed L v₀ := by
    apply Finset.ext
    intro a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, hva⟩
      exact ⟨ha, hcone a ha hva, hva⟩
    · rintro ⟨ha, _, hva⟩
      exact ⟨ha, hva⟩
  have hsplit := card_filter_add_card_filter_not (s := L) (p := fun a => v₀ ∈ a)
  rw [hstar_eq, coneEdges L v₀ hcov hcone] at hsplit
  change 11 + LW.card = L.card at hsplit
  apply extendCone L hsize hlin hcov hle5 v₀ hcone
  exact E19Wave5.pair_color_le2_of_card_le_linear_frac (r := 2) LW (by decide)
    (by omega) (fun a ha => hsize a (mem_filter.mp ha).1)
    (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)

private lemma splitDegree {S : Space} (hs : ∀ b ∈ S, 2 ≤ b.card) (v : Fin 12) :
    dg S v = (ed S v).card + (S.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := by
  have hdisj : Disjoint (ed S v) (S.filter fun b => 3 ≤ b.card ∧ v ∈ b) := by
    rw [disjoint_left]
    intro b h1 h2
    have := (mem_filter.mp h1).2.1
    have := (mem_filter.mp h2).2.1
    omega
  rw [← card_union_of_disjoint hdisj]
  apply congrArg Finset.card
  apply Finset.ext
  intro b
  simp only [mem_union, mem_filter]
  constructor
  · intro h
    have h2 := hs b h.1
    by_cases hcard : b.card = 2
    · exact Or.inl ⟨h.1,hcard,h.2⟩
    · exact Or.inr ⟨h.1,by omega,h.2⟩
  · rintro (⟨hb,_,hv⟩ | ⟨hb,_,hv⟩) <;> exact ⟨hb,hv⟩

private lemma profile (L : Space)
    (hs : ∀ b ∈ L, 2 ≤ b.card) (h5 : ∀ b ∈ L, b.card ≤ 5)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    let n2 := (edges L).card
    let n4 := (L.filter fun a => a.card = 4).card
    let n5 := (L.filter fun a => a.card = 5).card
    let vol := ∑ a ∈ L, a.card
    2 * vol + n4 + 3 * n5 = 3 * L.card + 66 ∧
    3 * vol + n2 + n5 = 6 * L.card + 66 := by
  intro n2 n4 n5 vol
  have hp := E19H4Analytic.sum_choose_two_eq L hs hl hc
  change ∑ a ∈ L, a.card.choose 2 = 66 at hp
  have hpt (a : Block) (ha : a ∈ L) :
      3 * a.card + (if a.card = 2 then 1 else 0) + (if a.card = 5 then 1 else 0) =
        6 + a.card.choose 2 := by
    have := hs a ha
    have := h5 a ha
    interval_cases a.card <;> decide
  have hsum := sum_congr rfl hpt
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul, Nat.cast_id] at hsum
  have hvol := E19H4Analytic.volume_identity_12 L hs h5 hl hc
  change 2 * vol + n4 + 3 * n5 = 3 * L.card + 66 at hvol
  rw [Nat.mul_comm L.card 6] at hsum
  change 3 * vol + n2 + n5 = 6 * L.card + (∑ a ∈ L, a.card.choose 2) at hsum
  rw [hp] at hsum
  exact ⟨hvol, hsum⟩

private lemma existsMinimal {L : Space} (hnot : ¬ ∃ c, proper L c) :
    ∃ S ⊆ L, (¬ ∃ c, proper S c) ∧ ∀ a ∈ S, ∃ c, proper (S.erase a) c := by
  obtain ⟨S,hSL,hS,hmin⟩ := (show ∀ n : ℕ, ∀ K : Space, K.card ≤ n →
      (¬ ∃ c, proper K c) → ∃ S ⊆ K, (¬ ∃ c, proper S c) ∧
        ∀ a ∈ S, ∃ c, proper (S.erase a) c from by
    intro n
    induction n with
    | zero =>
      intro K hK hnot
      exact False.elim (hnot ⟨fun _ => 0, by simp [card_eq_zero.mp (by omega : K.card = 0), proper]⟩)
    | succ n ih =>
      intro K hK hnot
      by_cases h : ∀ a ∈ K, ∃ c, proper (K.erase a) c
      · exact ⟨K, Subset.rfl, hnot, h⟩
      · push Not at h
        obtain ⟨a, ha, hna⟩ := h
        obtain ⟨S, hSK, hS, hm⟩ := ih (K.erase a) (by
          have := card_pos.mpr ⟨a,ha⟩
          rw [card_erase_of_mem ha]; omega) (fun ⟨c,hc⟩ => hna c hc)
        exact ⟨S, hSK.trans (erase_subset _ _), hS, hm⟩) L.card L le_rfl hnot
  exact ⟨S,hSL,hS,hmin⟩

set_option maxHeartbeats 1000000 in
theorem closeFewEdges (L : Space)
    (hs : ∀ b ∈ L, 2 ≤ b.card) (h5 : ∀ b ∈ L, b.card ≤ 5)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h30 : 30 ≤ L.card) (h35 : L.card ≤ 35)
    (hE17 : (edges L).card ≤ 17)
    (z : Fin 12) (hz : ∀ a ∈ L, z ∈ a → a.card = 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_contra hn
  have hn' : ¬ ∃ c, proper L c := by
    rintro ⟨c,hc⟩
    exact hn ⟨fun a => c a.1, fun a b hne => hc a.1 a.2 b.1 b.2 (hne ∘ Subtype.ext)⟩
  obtain ⟨S, hSL, hS, hm⟩ := existsMinimal hn'
  obtain ⟨hvol,hmirror⟩ := profile L hs h5 hl hc
  have hvol83 : ∑ a ∈ S, a.card ≤ 83 := by
    have hsum : ∑ a ∈ S, a.card ≤ ∑ a ∈ L, a.card :=
      sum_le_sum_of_subset_of_nonneg hSL (fun _ _ _ => Nat.zero_le _)
    by_contra! hgt
    interval_cases L.card <;> omega
  have hpairs {x y : Fin 12} (hxy : x ≠ y) (he : ({x,y} : Block) ∈ S) :
      (8 ≤ dg S x ∨ 8 ≤ dg S y) ∧ (dg S x = 8 → 7 ≤ dg S y) := by
    obtain ⟨hxy14, hx11, hy11, hr, _⟩ :=
      E19H4H1Kempe.kempe_rule1_fin12 L S hs hl hc hSL hS hm hxy he
    change 14 ≤ dg S x + dg S y at hxy14
    change dg S x ≤ 11 at hx11
    change dg S y ≤ 11 at hy11
    change (13 - dg S x) * (13 - dg S y + 1) + (13 - dg S y) * (13 - dg S x + 1) +
      4 * (dg S x + dg S y - 14) ≤ (∑ b ∈ S, b.card) - 2 at hr
    constructor
    · by_contra! hlow
      have hx : dg S x = 7 := by omega
      have hy : dg S y = 7 := by omega
      rw [hx, hy] at hr
      omega
    · intro hx
      by_contra! hy
      rw [hx] at hr hxy14
      have hy' : dg S y = 6 := by omega
      rw [hy'] at hr
      omega
  have hdegree (v : Fin 12) : 2 * dg S v ≤ 11 + (ed S v).card := by
    have h := E19H4Analytic.deg2_add_two_L3_le_11 L S hSL hs hl hc v
    change (ed S v).card + 2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 11 at h
    have hsplit := splitDegree (fun b hb => hs b (hSL hb)) v
    have hle := card_le_card (filter_subset_filter (fun b => 3 ≤ b.card ∧ v ∈ b) hSL)
    omega
  let P := (edges L).filter fun e => z ∉ e
  have hP : P.card ≤ 6 := by
    have hstar := coneEdges L z hc hz
    have h : ((edges L).filter fun e => z ∈ e).card + P.card = (edges L).card :=
      card_filter_add_card_filter_not (s := edges L) (p := fun e => z ∈ e)
    rw [show ((edges L).filter fun e => z ∈ e) = ed L z by ext e; simp [and_assoc]] at h
    omega
  let I := fun v : Fin 12 => P.filter fun e => v ∈ e
  have hOne (v : Fin 12) (hv : v ≠ z) :
      ((ed S v).filter fun e => z ∈ e).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have h1 := mem_filter.mp (mem_filter.mp ha).1
    have h2 := mem_filter.mp (mem_filter.mp hb).1
    rw [pair_eq hv h1.2.1 h1.2.2 (mem_filter.mp ha).2,
      pair_eq hv h2.2.1 h2.2.2 (mem_filter.mp hb).2]
  have hI (v : Fin 12) (hv : v ≠ z) : (ed S v).card ≤ (I v).card + 1 := by
    have hpart := card_filter_add_card_filter_not (s := ed S v) (p := fun e => z ∈ e)
    have hsub : (ed S v).filter (fun e => z ∉ e) ⊆ I v := by
      intro e he
      obtain ⟨hes,hz⟩ := mem_filter.mp he
      obtain ⟨heS, he2, hev⟩ := mem_filter.mp hes
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hSL heS,he2⟩,hz⟩,hev⟩
    have := card_le_card hsub
    have := hOne v hv
    omega
  -- A high-degree point other than the cone needs four edges outside its star.
  -- Two such points would need at least seven distinct edges.
  have hunique {x y : Fin 12} (hx : x ≠ z) (hy : y ≠ z) (hx8 : 8 ≤ dg S x)
      (hy8 : 8 ≤ dg S y) : x = y := by
    by_contra hxy
    have hle : (I x ∩ I y).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      have hs : ∀ e ∈ I x ∩ I y, e = {x,y} := by
        intro e he
        obtain ⟨hex,hey⟩ := mem_inter.mp he
        obtain ⟨heP,hex⟩ := mem_filter.mp hex
        exact pair_eq hxy (mem_filter.mp (mem_filter.mp heP).1).2 hex (mem_filter.mp hey).2
      exact (hs a ha).trans (hs b hb).symm
    have hcu := card_union_add_card_inter (I x) (I y)
    have hu := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      I x ∪ I y ⊆ P)
    have := hI x hx
    have := hI y hy
    have := hdegree x
    have := hdegree y
    omega
  have hTwo := E19H4H1Kempe.h8_card_ge_two_fin12 L S hs hl hc h5 h35 hSL hS hm
  let H := univ.filter fun v => 8 ≤ dg S v
  change 2 ≤ H.card at hTwo
  obtain ⟨x, hxH, hxz⟩ := not_subset.mp (show ¬ H ⊆ {z} from fun hh => by
    have := card_le_card hh
    simp at this
    omega)
  have hxz : x ≠ z := by simpa using hxz
  have hx8 : 8 ≤ dg S x := (mem_filter.mp hxH).2
  have houtside (y : Fin 12) (hyz : y ≠ z) (hyx : y ≠ x) : dg S y ≤ 7 := by
    by_contra! h
    exact hyx (hunique hyz hxz h hx8)
  have hcap (y : Fin 12) (hyz : y ≠ z) (hyx : y ≠ x) : (ed S y).card ≤ 2 := by
    apply (card_le_card (t := {({y,z} : Block), {y,x}}) ?_).trans (card_insert_le _ _ |>.trans (by simp))
    intro e he
    obtain ⟨heS,he2,hye⟩ := mem_filter.mp he
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hye, he2]; decide :
      0 < (e.erase y).card)
    obtain ⟨hwy,hwe⟩ := mem_erase.mp hw
    have heq := pair_eq hwy.symm he2 hye hwe
    have hhigh := (hpairs hwy.symm (heq ▸ heS)).1.resolve_left (by have := houtside y hyz hyx; omega)
    by_cases hwz : w = z
    · simp [heq, hwz]
    · have hwx := hunique hwz hxz hhigh hx8
      simp [heq, hwx]
  have hx9 : dg S x ≤ 9 := by
    have := hdegree x
    have := hI x hxz
    have hi : (I x).card ≤ P.card := card_le_card (filter_subset _ _)
    omega
  -- A degree-8 point needs degree-7 neighbors on its 2-blocks.
  have hxnot8 : dg S x ≠ 8 := by
    intro hx
    have hcard : 0 < ((ed S x).filter fun e => z ∉ e).card := by
      have hpart := card_filter_add_card_filter_not (s := ed S x) (p := fun e => z ∈ e)
      have := hOne x hxz
      have := hdegree x
      omega
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < ((ed S x).filter fun e => z ∉ e).card)
    obtain ⟨hex, hez⟩ := mem_filter.mp he
    obtain ⟨heS, he2, hxe⟩ := mem_filter.mp hex
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; decide :
      0 < (e.erase x).card)
    obtain ⟨hyx,hye⟩ := mem_erase.mp hy
    have hyz : y ≠ z := fun h => hez (h ▸ hye)
    have heq := pair_eq hyx.symm he2 hxe hye
    have hy7 := (hpairs hyx.symm (heq ▸ heS)).2 hx
    have := hdegree y
    have := hcap y hyz hyx
    omega
  have hx_eq9 : dg S x = 9 := by omega
  -- At degree 9, all six outside edges must meet x.
  have hPstar : I x = P := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have hi := hI x hxz
    have hd := hdegree x
    change P.card ≤ (I x).card
    omega
  have hP6 : P.card = 6 := by
    have hi := hI x hxz
    have hd := hdegree x
    rw [hPstar] at hi
    omega
  have hn4 : (L.filter fun a => a.card = 4).card ≤ 1 := by
    have hstar := coneEdges L z hc hz
    have hpart : ((edges L).filter fun e => z ∈ e).card + P.card = (edges L).card :=
      card_filter_add_card_filter_not (s := edges L) (p := fun e => z ∈ e)
    rw [show ((edges L).filter fun e => z ∈ e) = ed L z by ext e; simp [and_assoc]] at hpart
    change 2 * (∑ a ∈ L, a.card) + (L.filter fun a => a.card = 4).card +
      3 * (L.filter fun a => a.card = 5).card = 3 * L.card + 66 at hvol
    change 3 * (∑ a ∈ L, a.card) + (edges L).card +
      (L.filter fun a => a.card = 5).card = 6 * L.card + 66 at hmirror
    omega
  let Q := L.filter fun a => a.card = 4
  have hQcard : (Q.biUnion id).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (show ∀ a ∈ Q, (id a).card = 4 from fun a ha => (mem_filter.mp ha).2)]
    rw [sum_const, smul_eq_mul]
    change Q.card * 4 ≤ 4
    have hQ : Q.card ≤ 1 := hn4
    omega
  have hPv : ∀ e ∈ P, x ∈ e ∧ e.card = 2 ∧ z ∉ e := by
    intro e he
    have hx := (mem_filter.mp (show e ∈ I x from hPstar.symm ▸ he)).2
    exact ⟨hx, (mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
  have hOut : ∀ e ∈ P, ∃ y, y ≠ x ∧ y ≠ z ∧ e = {x,y} := by
    intro e he
    obtain ⟨hx, h2, hz⟩ := hPv e he
    obtain ⟨y,hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, h2]; decide :
      0 < (e.erase x).card)
    obtain ⟨hyx,hye⟩ := mem_erase.mp hy
    exact ⟨y,hyx,fun h => hz (h ▸ hye),pair_eq hyx.symm h2 hx hye⟩
  -- At least one of the six leaves avoids every 4-block. Its two incident
  -- 2-blocks and its odd-sized large blocks cannot account for eleven pairs.
  have hmissing : ∃ (e : Block) (he : e ∈ P), (hOut e he).choose ∉ Q.biUnion id := by
    by_contra! h
    have hle := card_le_card_of_injOn (fun e => if he : e ∈ P then (hOut e he).choose else z)
      (s := P) (t := Q.biUnion id) (fun e he => by
        change e ∈ P at he
        change (if he' : e ∈ P then (hOut e he').choose else z) ∈ Q.biUnion id
        rw [dif_pos he]
        exact h e he)
      (fun a ha b hb heq => by
        change a ∈ P at ha
        change b ∈ P at hb
        simp only [dif_pos ha, dif_pos hb] at heq
        rw [(hOut a ha).choose_spec.2.2, (hOut b hb).choose_spec.2.2, heq])
    omega
  obtain ⟨e,he,hyQ⟩ := hmissing
  let y := (hOut e he).choose
  obtain ⟨hyx,hyz,heq⟩ := (hOut e he).choose_spec
  have heL : ({x,y} : Block) ∈ L := by
    rw [← heq]
    exact (mem_filter.mp (mem_filter.mp he).1).1
  obtain ⟨f, hf, hzf, hyf⟩ := hc z y hyz.symm
  have hf_eq := pair_eq hyz.symm (hz f hf hzf) hzf hyf
  have hed : ed L y = {({z,y} : Block), {x,y}} := by
    apply Finset.ext
    intro a
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha,ha2,hya⟩
      by_cases hza : z ∈ a
      · exact Or.inl (pair_eq hyz.symm ha2 hza hya)
      · have hap : a ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,ha2⟩,hza⟩
        exact Or.inr (pair_eq hyx.symm ha2 (hPv a hap).1 hya)
    · rintro (rfl | rfl)
      · exact ⟨hf_eq ▸ hf,card_pair hyz.symm,by simp⟩
      · exact ⟨heL,card_pair hyx.symm,by simp⟩
  have hed2 : (ed L y).card = 2 := by
    rw [hed,card_pair]
    intro h
    have hzxy : z ∈ ({x,y} : Block) := h ▸ mem_insert_self z {y}
    have : z = x ∨ z = y := by simpa using hzxy
    exact this.elim hxz.symm hyz.symm
  have hval := E19H4Analytic.deg_L2_add_sum_L3_12 L hs hl hc y
  change (ed L y).card + (∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b), (b.card - 1)) = 11 at hval
  have hEven : ∀ b ∈ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b),
      b.card - 1 = 2 * ((b.card - 1) / 2) := by
    intro b hb
    obtain ⟨hbL,hb3,hyb⟩ := mem_filter.mp hb
    have hb5 := h5 b hbL
    have hb4 : b.card ≠ 4 := fun h => hyQ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hbL,h⟩,hyb⟩)
    omega
  rw [hed2, sum_congr rfl hEven, ← mul_sum] at hval
  omega

end E19ConeLow

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-- The all-triples case with 34 blocks. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    L.card = 34 →
    (L.filter fun b => 3 ≤ b.card).card = 16 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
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

/-- Spaces with a block of size 4 or 5 and at least 18 two-blocks. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    30 ≤ L.card →
    18 ≤ (L.filter fun b => b.card = 2).card →
    L.card ≤ 35 →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 →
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

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 L hsize hlin hcov hle5 hn5 h28 h35 hlarge hw hM hcone2
  have hne : (L.filter fun b => 3 ≤ b.card).biUnion id ≠ univ := by
    intro heq
    rw [heq, card_univ, Fintype.card_fin] at hw
    omega
  obtain ⟨v, _, hnot⟩ := not_subset.mp (show ¬ univ ⊆ (L.filter fun b => 3 ≤ b.card).biUnion id
    from fun hsub => hne (Subset.antisymm (subset_univ _) hsub))
  have hv : ∀ a ∈ L, v ∈ a → a.card = 2 := by
    intro a ha hva
    have ha2 := hsize a ha
    by_contra hne2
    exact hnot (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, by omega⟩, hva⟩)
  by_cases h30 : 30 ≤ L.card
  · by_cases h18 : 18 ≤ (L.filter fun b => b.card = 2).card
    · by_cases h3 : ∀ b ∈ L, b.card ≤ 3
      · have hp := E19H4H1Kempe.all_triples_card_eq_66_sub_two_L3 L hsize hlin hcov h3
        have hpart : (L.filter fun b => b.card = 2).card +
            (L.filter fun b => 3 ≤ b.card).card = L.card :=
          by
            have hs := card_filter_add_card_filter_not (s := L) (p := fun b => b.card = 2)
            rw [show (L.filter fun b => ¬ b.card = 2) = L.filter (fun b => 3 ≤ b.card) by
              ext b
              simp only [mem_filter]
              constructor <;> rintro ⟨hb, hbc⟩ <;> exact ⟨hb, by have := hsize b hb; omega⟩] at hs
            exact hs
        have hm16 : (L.filter fun b => 3 ≤ b.card).card = 16 := by omega
        let G := L.filter fun b => 3 ≤ b.card
        let W := G.biUnion id
        have hsub (b : Finset (Fin 12)) (hb : b ∈ G) : b ⊆ W :=
          fun x hx => mem_biUnion.mpr ⟨b, hb, hx⟩
        have hpoint : ∀ b ∈ G, (b ∩ W).card.choose 2 = 3 := by
          intro b hb
          obtain ⟨hbL,hb3⟩ := mem_filter.mp hb
          have hbcard : b.card = 3 := le_antisymm (h3 b hbL) hb3
          rw [inter_eq_left.mpr (hsub b hb), hbcard]; rfl
        have hsum := E19H4Analytic.sum_choose_two_inter L W hlin hcov
        have hsub' : G ⊆ L.filter (fun b => 2 ≤ (b ∩ W).card) := by
          intro b hb
          obtain ⟨hbL,hb3⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨hbL, by rw [inter_eq_left.mpr (hsub b hb)]; omega⟩
        have hle := sum_le_sum_of_subset_of_nonneg
          (f := fun b : Finset (Fin 12) => (b ∩ W).card.choose 2) hsub'
          (fun _ _ _ => Nat.zero_le _)
        rw [hsum, sum_congr rfl hpoint, sum_const, smul_eq_mul] at hle
        change G.card = 16 at hm16
        rw [hm16] at hle
        have hw11 : W.card = 11 := by
          change W.card ≤ 11 at hw
          by_contra hne
          have hw10 := Nat.choose_le_choose 2 (show W.card ≤ 10 by omega)
          have h45 : (10 : ℕ).choose 2 = 45 := rfl
          rw [h45] at hw10
          omega
        exact h1 L hsize hlin hcov h3 (by omega) hm16 hw11 hM hcone2
      · push Not at h3
        exact h2 L hsize hlin hcov hle5 (by obtain ⟨b,hb,hb3⟩ := h3; exact ⟨b,hb,by omega⟩)
          hn5 h30 h18 h35 hlarge hw hM hcone2
    · have h17 : (L.filter fun b => b.card = 2).card ≤ 17 := by omega
      exact E19ConeLow.closeFewEdges L hsize hle5 hlin hcov h30 h35 h17 v hv
  · exact E19ConeLow.closeSmall L hsize hlin hcov hle5 v hv (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
