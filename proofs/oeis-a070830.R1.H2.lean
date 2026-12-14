import OMAReductions.R_oeis_a070830_R1

-- Step oeis-a070830.R1.H2: hypothesis H2 of reduction oeis-a070830.R1
-- Credit: @z7Bri

namespace OMA.P_oeis_a070830_R1_H2

open OMA.S_oeis_a070830
open Finset

private lemma exists_kernel_matching {r M : ℕ} (val : Fin r → Fin M → ℕ) :
    ∀ (n : ℕ) (E : Finset (Fin r × Fin M)), E.card = n →
      (∀ i j₁ j₂, (i, j₁) ∈ E → (i, j₂) ∈ E → j₁ ≠ j₂ → val i j₁ ≠ val i j₂) →
      (∀ i₁ i₂ j, (i₁, j) ∈ E → (i₂, j) ∈ E → i₁ ≠ i₂ → val i₁ j ≠ val i₂ j) →
      ∃ K ⊆ E,
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
        (∀ p ∈ E, p ∉ K →
          (∃ j', (p.1, j') ∈ K ∧ val p.1 p.2 < val p.1 j') ∨
          (∃ i', (i', p.2) ∈ K ∧ val i' p.2 < val p.1 p.2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hcard hrow hcol
    by_cases hE : E.Nonempty
    · classical
      let P : Fin r → Prop := fun i => (E.filter (fun p => p.1 = i)).Nonempty
      let K0 : Finset (Fin r × Fin M) :=
        (Finset.univ.filter P).attach.image (fun ⟨i, hi⟩ =>
          Classical.choose (Finset.exists_max_image (E.filter (fun p => p.1 = i))
            (fun p => val p.1 p.2) (Finset.mem_filter.mp hi).2))
      have hK0_mem : ∀ {i : Fin r} (hi : i ∈ Finset.univ.filter P),
          let q := Classical.choose (Finset.exists_max_image (E.filter (fun p => p.1 = i))
            (fun p => val p.1 p.2) (Finset.mem_filter.mp hi).2)
          q ∈ E ∧ q.1 = i ∧ ∀ p ∈ E, p.1 = i → val p.1 p.2 ≤ val q.1 q.2 := by
        intro i hi
        have hspec := Classical.choose_spec (Finset.exists_max_image (E.filter (fun p => p.1 = i))
          (fun p => val p.1 p.2) (Finset.mem_filter.mp hi).2)
        have hqE : _ ∈ E.filter (fun p => p.1 = i) := hspec.1
        rw [Finset.mem_filter] at hqE
        refine ⟨hqE.1, hqE.2, ?_⟩
        intro p hpE hpi
        exact hspec.2 p (Finset.mem_filter.mpr ⟨hpE, hpi⟩)
      have hK0_sub : K0 ⊆ E := by
        intro q hq
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hq
        exact (hK0_mem hi).1
      have hK0_row_inj : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → x.1 ≠ y.1 := by
        intro x hx y hy hxy h1
        obtain ⟨⟨ix, hix⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨iy, hiy⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hx1 : _ = ix := (hK0_mem hix).2.1
        have hy1 : _ = iy := (hK0_mem hiy).2.1
        have hixy : ix = iy := by rw [← hx1, ← hy1, h1]
        subst hixy
        exact hxy rfl
      have hK0_max : ∀ q ∈ K0, ∀ p ∈ E, p.1 = q.1 → val p.1 p.2 ≤ val q.1 q.2 := by
        intro q hq p hpE hpq
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hq
        exact (hK0_mem hi).2.2 p hpE (hpq.trans (hK0_mem hi).2.1)
      by_cases hmatch : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → x.2 ≠ y.2
      · refine ⟨K0, hK0_sub, ?_, ?_⟩
        · intro x hx y hy hxy
          exact ⟨hK0_row_inj x hx y hy hxy, hmatch x hx y hy hxy⟩
        · intro p hpE hpK0
          left
          have hi : p.1 ∈ Finset.univ.filter P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩⟩
          let q := Classical.choose (Finset.exists_max_image (E.filter (fun q => q.1 = p.1))
            (fun q => val q.1 q.2) (Finset.mem_filter.mp hi).2)
          have hqK0 : q ∈ K0 := Finset.mem_image.mpr ⟨⟨p.1, hi⟩, Finset.mem_attach _ _, rfl⟩
          have hq_info := hK0_mem hi
          have hpq_ne : p ≠ q := fun h => hpK0 (h ▸ hqK0)
          have hcol_ne : p.2 ≠ q.2 := by
            intro h2
            apply hpq_ne
            exact Prod.ext hq_info.2.1.symm h2
          have hle : val p.1 p.2 ≤ val p.1 q.2 := by
            have hle' := hq_info.2.2 p hpE rfl
            change val p.1 p.2 ≤ val q.1 q.2 at hle'
            rw [hq_info.2.1] at hle'
            exact hle'
          have hne : val p.1 p.2 ≠ val p.1 q.2 := by
            apply hrow p.1 p.2 q.2 hpE _ hcol_ne
            rw [← hq_info.2.1]
            exact hq_info.1
          exact ⟨q.2, by rw [← hq_info.2.1]; exact hqK0, lt_of_le_of_ne hle hne⟩
      · push_neg at hmatch
        obtain ⟨x₀, hx₀, y₀, hy₀, hne₀, hcol₀⟩ := hmatch
        have hrow_ne : x₀.1 ≠ y₀.1 := hK0_row_inj x₀ hx₀ y₀ hy₀ hne₀
        have hval_ne : val x₀.1 x₀.2 ≠ val y₀.1 y₀.2 := by
          have hxE := hK0_sub hx₀
          have hyE : (y₀.1, x₀.2) ∈ E := by
            rw [hcol₀]
            exact hK0_sub hy₀
          rw [← hcol₀]
          exact hcol x₀.1 y₀.1 x₀.2 hxE hyE hrow_ne
        have hstep : ∀ x y, x ∈ K0 → y ∈ K0 → x ≠ y → x.2 = y.2 →
            val x.1 x.2 < val y.1 y.2 →
            ∃ K ⊆ E,
              (∀ a ∈ K, ∀ b ∈ K, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2) ∧
              (∀ p ∈ E, p ∉ K →
                (∃ j', (p.1, j') ∈ K ∧ val p.1 p.2 < val p.1 j') ∨
                (∃ i', (i', p.2) ∈ K ∧ val i' p.2 < val p.1 p.2)) := by
          intro x y hxK hyK hxy hcol_eq hlt
          let E' := E.erase y
          have hyE : y ∈ E := hK0_sub hyK
          have hcard' : E'.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hyE
          have hrow' : ∀ i j₁ j₂, (i, j₁) ∈ E' → (i, j₂) ∈ E' → j₁ ≠ j₂ → val i j₁ ≠ val i j₂ :=
            fun i j₁ j₂ h1 h2 => hrow i j₁ j₂ (Finset.erase_subset _ _ h1) (Finset.erase_subset _ _ h2)
          have hcol' : ∀ i₁ i₂ j, (i₁, j) ∈ E' → (i₂, j) ∈ E' → i₁ ≠ i₂ → val i₁ j ≠ val i₂ j :=
            fun i₁ i₂ j h1 h2 => hcol i₁ i₂ j (Finset.erase_subset _ _ h1) (Finset.erase_subset _ _ h2)
          obtain ⟨K, hKE', hKmatch, hKker⟩ := ih E'.card hcard' E' rfl hrow' hcol'
          refine ⟨K, hKE'.trans (Finset.erase_subset _ _), hKmatch, ?_⟩
          intro p hpE hpK
          by_cases hpE' : p ∈ E'
          · exact hKker p hpE' hpK
          · have hpy : p = y := by
              by_contra hne
              exact hpE' (Finset.mem_erase.mpr ⟨hne, hpE⟩)
            subst hpy
            right
            have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxy, hK0_sub hxK⟩
            by_cases hxK' : x ∈ K
            · exact ⟨x.1, by rw [← hcol_eq]; exact hxK', by rw [hcol_eq] at hlt; exact hlt⟩
            · rcases hKker x hxE' hxK' with ⟨j', hj'K, hj'lt⟩ | ⟨i', hi'K, hi'lt⟩
              · exfalso
                have hj'E : (x.1, j') ∈ E := Finset.erase_subset _ _ (hKE' hj'K)
                have hle := hK0_max x hxK (x.1, j') hj'E rfl
                dsimp only at hle
                omega
              · exact ⟨i', by rw [← hcol_eq]; exact hi'K, by
                  rw [hcol_eq] at hi'lt hlt
                  exact hi'lt.trans hlt⟩
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · exact hstep x₀ y₀ hx₀ hy₀ hne₀ hcol₀ hlt
        · exact hstep y₀ x₀ hy₀ hx₀ hne₀.symm hcol₀.symm hlt
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

private lemma exists_list_coloring {r M : ℕ} (val : Fin r → Fin M → ℕ) :
    ∀ (n : ℕ) (E : Finset (Fin r × Fin M)) (L : Fin r × Fin M → Finset ℕ),
      E.card = n →
      (∀ i j₁ j₂, (i, j₁) ∈ E → (i, j₂) ∈ E → j₁ ≠ j₂ → val i j₁ ≠ val i j₂) →
      (∀ i₁ i₂ j, (i₁, j) ∈ E → (i₂, j) ∈ E → i₁ ≠ i₂ → val i₁ j ≠ val i₂ j) →
      (∀ p ∈ E,
        (E.filter (fun q => q.1 = p.1 ∧ val p.1 p.2 < val p.1 q.2)).card +
        (E.filter (fun q => q.2 = p.2 ∧ val q.1 p.2 < val p.1 p.2)).card < (L p).card) →
      ∃ col : Fin r × Fin M → ℕ,
        (∀ p ∈ E, col p ∈ L p) ∧
        (∀ p ∈ E, ∀ q ∈ E, p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) → col p ≠ col q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E L hcard hrow hcol hdeg
    by_cases hE : E.Nonempty
    · classical
      obtain ⟨p₀, hp₀⟩ := hE
      have hL0 : (L p₀).Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hdeg p₀ hp₀))
      obtain ⟨c, hcL⟩ := hL0
      let Ec := E.filter (fun p => c ∈ L p)
      have hp₀c : p₀ ∈ Ec := Finset.mem_filter.mpr ⟨hp₀, hcL⟩
      have hEc_sub : Ec ⊆ E := Finset.filter_subset _ _
      obtain ⟨K, hKEc, hKmatch, hKker⟩ :=
        exists_kernel_matching val Ec.card Ec rfl
          (fun i j₁ j₂ h1 h2 => hrow i j₁ j₂ (hEc_sub h1) (hEc_sub h2))
          (fun i₁ i₂ j h1 h2 => hcol i₁ i₂ j (hEc_sub h1) (hEc_sub h2))
      have hK_ne : K.Nonempty := by
        by_contra hKe
        rw [Finset.not_nonempty_iff_eq_empty] at hKe
        have hp₀nK : p₀ ∉ K := by simp [hKe]
        rcases hKker p₀ hp₀c hp₀nK with ⟨j', hj', _⟩ | ⟨i', hi', _⟩
        · simp [hKe] at hj'
        · simp [hKe] at hi'
      let E' := E \ K
      let L' : Fin r × Fin M → Finset ℕ := fun p => (L p).erase c
      have hK_sub : K ⊆ E := hKEc.trans hEc_sub
      have hcard' : E'.card < n := by
        rw [← hcard]
        obtain ⟨k, hk⟩ := hK_ne
        have hss : E' ⊂ E := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ hK_sub hk)).2 hk⟩
        exact Finset.card_lt_card hss
      have hdeg' : ∀ p ∈ E',
          (E'.filter (fun q => q.1 = p.1 ∧ val p.1 p.2 < val p.1 q.2)).card +
          (E'.filter (fun q => q.2 = p.2 ∧ val q.1 p.2 < val p.1 p.2)).card < (L' p).card := by
        intro p hpE'
        have hpE : p ∈ E := (Finset.mem_sdiff.mp hpE').1
        have hpK : p ∉ K := (Finset.mem_sdiff.mp hpE').2
        let R := fun F : Finset (Fin r × Fin M) =>
          F.filter (fun q => q.1 = p.1 ∧ val p.1 p.2 < val p.1 q.2)
        let C := fun F : Finset (Fin r × Fin M) =>
          F.filter (fun q => q.2 = p.2 ∧ val q.1 p.2 < val p.1 p.2)
        have hRsub : R E' ⊆ R E := Finset.filter_subset_filter _ Finset.sdiff_subset
        have hCsub : C E' ⊆ C E := Finset.filter_subset_filter _ Finset.sdiff_subset
        by_cases hcp : c ∈ L p
        · have hpEc : p ∈ Ec := Finset.mem_filter.mpr ⟨hpE, hcp⟩
          have hLcard : (L' p).card + 1 = (L p).card := by
            have := Finset.card_erase_add_one hcp
            exact this
          rcases hKker p hpEc hpK with ⟨j', hj'K, hj'lt⟩ | ⟨i', hi'K, hi'lt⟩
          · have hRlt : (R E').card < (R E).card := by
              apply Finset.card_lt_card
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, fun heq => ?_⟩
              have hmem : (p.1, j') ∈ R E :=
                Finset.mem_filter.mpr ⟨hK_sub hj'K, rfl, hj'lt⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hj'K
            have hCle : (C E').card ≤ (C E).card := Finset.card_le_card hCsub
            have hmain := hdeg p hpE
            change (R E).card + (C E).card < (L p).card at hmain
            change (R E').card + (C E').card < (L' p).card
            omega
          · have hClt : (C E').card < (C E).card := by
              apply Finset.card_lt_card
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hCsub, fun heq => ?_⟩
              have hmem : (i', p.2) ∈ C E :=
                Finset.mem_filter.mpr ⟨hK_sub hi'K, rfl, hi'lt⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hi'K
            have hRle : (R E').card ≤ (R E).card := Finset.card_le_card hRsub
            have hmain := hdeg p hpE
            change (R E).card + (C E).card < (L p).card at hmain
            change (R E').card + (C E').card < (L' p).card
            omega
        · have hLcard : (L' p).card = (L p).card := by
            simp [L', Finset.erase_eq_of_notMem hcp]
          have hRle : (R E').card ≤ (R E).card := Finset.card_le_card hRsub
          have hCle : (C E').card ≤ (C E).card := Finset.card_le_card hCsub
          have hmain := hdeg p hpE
          change (R E).card + (C E).card < (L p).card at hmain
          change (R E').card + (C E').card < (L' p).card
          omega
      obtain ⟨col', hcol'L, hcol'inj⟩ := ih E'.card hcard' E' L' rfl
        (fun i j₁ j₂ h1 h2 => hrow i j₁ j₂ (Finset.sdiff_subset h1) (Finset.sdiff_subset h2))
        (fun i₁ i₂ j h1 h2 => hcol i₁ i₂ j (Finset.sdiff_subset h1) (Finset.sdiff_subset h2))
        hdeg'
      refine ⟨fun p => if p ∈ K then c else col' p, ?_, ?_⟩
      · intro p hpE
        by_cases hpK : p ∈ K
        · simp [hpK, (Finset.mem_filter.mp (hKEc hpK)).2]
        · have hpE' : p ∈ E' := Finset.mem_sdiff.mpr ⟨hpE, hpK⟩
          simp [hpK]
          exact Finset.erase_subset _ _ (hcol'L p hpE')
      · intro p hpE q hqE hpq hrc
        by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
        · exfalso
          have h := hKmatch p hpK q hqK hpq
          rcases hrc with h1 | h2
          · exact h.1 h1
          · exact h.2 h2
        · have hqE' : q ∈ E' := Finset.mem_sdiff.mpr ⟨hqE, hqK⟩
          simp [hpK, hqK]
          intro heq
          have hmem : c ∈ L' q := heq ▸ hcol'L q hqE'
          exact Finset.notMem_erase c (L q) hmem
        · have hpE' : p ∈ E' := Finset.mem_sdiff.mpr ⟨hpE, hpK⟩
          simp [hpK, hqK]
          intro heq
          have hmem : c ∈ L' p := heq.symm ▸ hcol'L p hpE'
          exact Finset.notMem_erase c (L p) hmem
        · have hpE' : p ∈ E' := Finset.mem_sdiff.mpr ⟨hpE, hpK⟩
          have hqE' : q ∈ E' := Finset.mem_sdiff.mpr ⟨hqE, hqK⟩
          simp [hpK, hqK]
          exact hcol'inj p hpE' q hqE' hpq hrc
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      exact ⟨fun _ => 0, by simp, by simp⟩

private lemma latin_strong {r : ℕ} (l : Fin r → ℕ) (T : Fin r → ℕ → ℕ)
    (ha : Antitone l)
    (hrow : ∀ i, (Finset.range (l i)).image (T i) = Finset.Icc 1 (l i))
    (hcol : ∀ i i' : Fin r, ∀ j : ℕ, i ≠ i' → j < l i → j < l i' → T i j ≠ T i' j)
    (shift : Fin r → ℕ) :
    ∃ T' : Fin r → ℕ → ℕ,
      (∀ i, (Finset.range (l i)).image (T' i) = Finset.Icc (shift i + 1) (shift i + l i)) ∧
      (∀ i i' : Fin r, ∀ j : ℕ, i ≠ i' → j < l i → j < l i' → T' i j ≠ T' i' j) := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let M : ℕ := l ⟨0, hrpos⟩
    have hlM : ∀ i : Fin r, l i ≤ M := fun i => ha (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
    let E : Finset (Fin r × Fin M) := Finset.univ.filter (fun p => p.2.val < l p.1)
    let val : Fin r → Fin M → ℕ := fun i j => T i j.val
    let L : Fin r × Fin M → Finset ℕ := fun p => Finset.Icc (shift p.1 + 1) (shift p.1 + l p.1)
    have hrow_inj : ∀ i, Set.InjOn (T i) (Finset.range (l i)) := fun i =>
      Finset.injOn_of_card_image_eq (by rw [hrow i]; simp)
    have hErow : ∀ i j₁ j₂, (i, j₁) ∈ E → (i, j₂) ∈ E → j₁ ≠ j₂ → val i j₁ ≠ val i j₂ := by
      intro i j₁ j₂ h1 h2 hne heq
      rw [Finset.mem_filter] at h1 h2
      exact hne (Fin.ext (hrow_inj i (Finset.mem_range.mpr h1.2) (Finset.mem_range.mpr h2.2) heq))
    have hEcol : ∀ i₁ i₂ j, (i₁, j) ∈ E → (i₂, j) ∈ E → i₁ ≠ i₂ → val i₁ j ≠ val i₂ j := by
      intro i₁ i₂ j h1 h2 hne
      rw [Finset.mem_filter] at h1 h2
      exact hcol i₁ i₂ j.val hne h1.2 h2.2
    have hdeg : ∀ p ∈ E,
        (E.filter (fun q => q.1 = p.1 ∧ val p.1 p.2 < val p.1 q.2)).card +
        (E.filter (fun q => q.2 = p.2 ∧ val q.1 p.2 < val p.1 p.2)).card < (L p).card := by
      intro p hpE
      rw [Finset.mem_filter] at hpE
      rcases p with ⟨i, j⟩
      have hjli : j.val < l i := hpE.2
      have hTp_mem : T i j.val ∈ Finset.Icc 1 (l i) := by
        rw [← hrow i]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjli)
      rw [Finset.mem_Icc] at hTp_mem
      let Rset := E.filter (fun q => q.1 = i ∧ val i j < val i q.2)
      let Cset := E.filter (fun q => q.2 = j ∧ val q.1 j < val i j)
      have hRcard : Rset.card ≤ l i - T i j.val := by
        have hmaps : Set.MapsTo (fun q : Fin r × Fin M => T i q.2.val) Rset
            (Finset.Icc (T i j.val + 1) (l i)) := by
          intro q hq
          dsimp only [Rset] at hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          have hqE := (Finset.mem_filter.mp hq.1).2
          rw [hq.2.1] at hqE
          have hq_mem : T i q.2.val ∈ Finset.Icc 1 (l i) := by
            rw [← hrow i]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hqE)
          rw [Finset.mem_Icc] at hq_mem
          rw [Finset.mem_coe, Finset.mem_Icc]
          exact ⟨hq.2.2, hq_mem.2⟩
        have hinj : Set.InjOn (fun q : Fin r × Fin M => T i q.2.val) Rset := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only [Rset] at hq₁ hq₂
          rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          have h1E := (Finset.mem_filter.mp hq₁.1).2
          have h2E := (Finset.mem_filter.mp hq₂.1).2
          rw [hq₁.2.1] at h1E
          rw [hq₂.2.1] at h2E
          have hveq : q₁.2.val = q₂.2.val :=
            hrow_inj i (Finset.mem_range.mpr h1E) (Finset.mem_range.mpr h2E) heq
          exact Prod.ext (hq₁.2.1.trans hq₂.2.1.symm) (Fin.ext hveq)
        have hle := Finset.card_le_card_of_injOn (fun q : Fin r × Fin M => T i q.2.val) hmaps hinj
        simpa [Nat.card_Icc] using hle
      have hCcard : Cset.card ≤ T i j.val - 1 := by
        have hmaps : Set.MapsTo (fun q : Fin r × Fin M => T q.1 j.val) Cset
            (Finset.Icc 1 (T i j.val - 1)) := by
          intro q hq
          dsimp only [Cset] at hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          have hqE := (Finset.mem_filter.mp hq.1).2
          rw [hq.2.1] at hqE
          have hq_mem : T q.1 j.val ∈ Finset.Icc 1 (l q.1) := by
            rw [← hrow q.1]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hqE)
          rw [Finset.mem_Icc] at hq_mem
          change T q.1 j.val ∈ Finset.Icc 1 (T i j.val - 1)
          rw [Finset.mem_Icc]
          have hlt : T q.1 j.val < T i j.val := hq.2.2
          exact ⟨hq_mem.1, by omega⟩
        have hinj : Set.InjOn (fun q : Fin r × Fin M => T q.1 j.val) Cset := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only [Cset] at hq₁ hq₂
          rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          have h1E := (Finset.mem_filter.mp hq₁.1).2
          have h2E := (Finset.mem_filter.mp hq₂.1).2
          rw [hq₁.2.1] at h1E
          rw [hq₂.2.1] at h2E
          by_cases h12 : q₁.1 = q₂.1
          · exact Prod.ext h12 (hq₁.2.1.trans hq₂.2.1.symm)
          · exfalso
            exact hcol q₁.1 q₂.1 j.val h12 h1E h2E heq
        have hle := Finset.card_le_card_of_injOn (fun q : Fin r × Fin M => T q.1 j.val) hmaps hinj
        simpa [Nat.card_Icc] using hle
      have hLcard : (L (i, j)).card = l i := by
        simp [L]
      change Rset.card + Cset.card < (L (i, j)).card
      rw [hLcard]
      omega
    obtain ⟨col, hcolL, hcol_inj⟩ := exists_list_coloring val E.card E L rfl hErow hEcol hdeg
    let T' : Fin r → ℕ → ℕ := fun i j => if hj : j < M then col (i, ⟨j, hj⟩) else 0
    refine ⟨T', ?_, ?_⟩
    · intro i
      have hsub : (Finset.range (l i)).image (T' i) ⊆ Finset.Icc (shift i + 1) (shift i + l i) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hjr := Finset.mem_range.mp hj
        have hjM : j < M := lt_of_lt_of_le hjr (hlM i)
        have hpE : (i, ⟨j, hjM⟩) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩
        simpa [T', hjM, L] using hcolL (i, ⟨j, hjM⟩) hpE
      have hinj : Set.InjOn (T' i) (Finset.range (l i)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hj₁r := Finset.mem_range.mp hj₁
        have hj₂r := Finset.mem_range.mp hj₂
        have hj₁M : j₁ < M := lt_of_lt_of_le hj₁r (hlM i)
        have hj₂M : j₂ < M := lt_of_lt_of_le hj₂r (hlM i)
        by_contra hne
        have hp₁E : (i, ⟨j₁, hj₁M⟩) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁r⟩
        have hp₂E : (i, ⟨j₂, hj₂M⟩) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂r⟩
        have hpne : (i, (⟨j₁, hj₁M⟩ : Fin M)) ≠ (i, ⟨j₂, hj₂M⟩) := by
          intro h; exact hne (congrArg (fun p => p.2.val) h)
        have hcne := hcol_inj (i, ⟨j₁, hj₁M⟩) hp₁E (i, ⟨j₂, hj₂M⟩) hp₂E hpne (Or.inl rfl)
        apply hcne
        simpa [T', hj₁M, hj₂M] using heq
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc]
      omega
    · intro i i' j hii' hj hj'
      have hjM : j < M := lt_of_lt_of_le hj (hlM i)
      have hpE : (i, ⟨j, hjM⟩) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hp'E : (i', ⟨j, hjM⟩) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
      have hpne : (i, (⟨j, hjM⟩ : Fin M)) ≠ (i', ⟨j, hjM⟩) := fun h => hii' (congrArg Prod.fst h)
      have hcne := hcol_inj (i, ⟨j, hjM⟩) hpE (i', ⟨j, hjM⟩) hp'E hpne (Or.inr rfl)
      simpa [T', hjM] using hcne

private lemma list_ofFn_eq_sort_desc {r : ℕ} (l : Fin r → ℕ) (ha : Antitone l)
    {s : Multiset ℕ} (hs : Multiset.map l Finset.univ.val = s) :
    s.sort (· ≥ ·) = List.ofFn l := by
  have hsorted : (List.ofFn l).Pairwise (· ≥ ·) := by
    refine List.pairwise_ofFn.mpr ?_
    intro i j hij
    exact ha hij.le
  have hperm : (s.sort (· ≥ ·)).Perm (List.ofFn l) := by
    have h1 : (s.sort (· ≥ ·) : Multiset ℕ) = s := Multiset.sort_eq s (· ≥ ·)
    have h2 : (List.ofFn l : Multiset ℕ) = s := by
      have huniv : Finset.univ.val = (List.finRange r : Multiset (Fin r)) := rfl
      rw [← hs, huniv, Multiset.map_coe, List.ofFn_eq_map]
    exact Multiset.coe_eq_coe.mp (h1.trans h2.symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort s (· ≥ ·)) hsorted

private lemma part_eq_of_latin {r : ℕ} (l : Fin r → ℕ) (ha : Antitone l)
    {s : Multiset ℕ} (hs : Multiset.map l Finset.univ.val = s) (i : ℕ) :
    ((s.sort (· ≥ ·))[i]?).getD 0 = if h : i < r then l ⟨i, h⟩ else 0 := by
  rw [list_ofFn_eq_sort_desc l ha hs]
  by_cases h : i < r
  · simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; exact Nat.le_of_not_lt h)]
    simp [h]

private lemma part_antitone (s : Multiset ℕ) :
    Antitone (fun i : ℕ => ((s.sort (· ≥ ·))[i]?).getD 0) := by
  intro i j hij
  set L := s.sort (· ≥ ·)
  have hsorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort s (· ≥ ·)
  by_cases hj : j < L.length
  · have hi : i < L.length := lt_of_le_of_lt hij hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.Pairwise.rel_get_of_lt hsorted hlt
  · have hnone : L[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
    simp [hnone]

private lemma card_part_pos_of_partition {m : ℕ} (q : Nat.Partition m) (i : ℕ) :
    ((q.parts.sort (· ≥ ·))[i]?).getD 0 > 0 ↔ i < q.parts.card := by
  set L := q.parts.sort (· ≥ ·)
  have hlen : L.length = q.parts.card := Multiset.length_sort (· ≥ ·)
  by_cases hi : i < L.length
  · have hmem : L[i] ∈ q.parts := by
      rw [← Multiset.mem_sort (· ≥ ·)]
      exact List.getElem_mem hi
    have hpos : 0 < L[i] := q.parts_pos hmem
    simp [List.getElem?_eq_getElem hi, hlen ▸ hi, hpos]
  · have hnone : L[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
    simp [hnone, hlen ▸ hi]

end OMA.P_oeis_a070830_R1_H2

theorem OMA.solution : OMA.R_oeis_a070830_R1.H2 := by
  classical
  dsimp only [OMA.R_oeis_a070830_R1.H2]
  intro k l n a b p hp ha hb
  let part (s : Multiset ℕ) (i : ℕ) := ((s.sort (· ≥ ·))[i]?).getD 0
  obtain ⟨r_a, l_a, T_a, ha_anti, ha_map, ha_row, ha_col⟩ := ha
  obtain ⟨r_b, l_b, T_b, hb_anti, hb_map, hb_row, hb_col⟩ := hb
  have hpart_a : ∀ i, part a.parts i = if h : i < r_a then l_a ⟨i, h⟩ else 0 :=
    OMA.P_oeis_a070830_R1_H2.part_eq_of_latin l_a ha_anti ha_map
  have hpart_b : ∀ i, part b.parts i = if h : i < r_b then l_b ⟨i, h⟩ else 0 :=
    OMA.P_oeis_a070830_R1_H2.part_eq_of_latin l_b hb_anti hb_map
  let r_p : ℕ := p.parts.card
  let l_p : Fin r_p → ℕ := fun i => part p.parts i.val
  have hp_anti : Antitone l_p := fun i j hij => OMA.P_oeis_a070830_R1_H2.part_antitone p.parts hij
  have hp_map : Multiset.map l_p Finset.univ.val = p.parts := by
    have hlen : (p.parts.sort (· ≥ ·)).length = r_p := Multiset.length_sort (· ≥ ·)
    have hlist : List.ofFn l_p = p.parts.sort (· ≥ ·) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_ofFn, l_p, part]
      have hi_len : i < (p.parts.sort (· ≥ ·)).length := hlen ▸ (by simpa using hi1 : i < r_p)
      simp [List.getElem?_eq_getElem hi_len]
    have hcoe : (List.ofFn l_p : Multiset ℕ) = p.parts := by
      rw [hlist, Multiset.sort_eq]
    have huniv : Finset.univ.val = (List.finRange r_p : Multiset (Fin r_p)) := rfl
    rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map, hcoe]
  have hra_le : r_a ≤ r_p := by
    by_contra hlt
    have hlt' : r_p < r_a := Nat.lt_of_not_le hlt
    have hmem : l_a ⟨r_p, hlt'⟩ ∈ a.parts := by
      rw [← ha_map]
      exact Multiset.mem_map_of_mem l_a (Finset.mem_val.mpr (Finset.mem_univ _))
    have hpos : 0 < l_a ⟨r_p, hlt'⟩ := a.parts_pos hmem
    have hpa : part a.parts r_p = l_a ⟨r_p, hlt'⟩ := by simp [hpart_a, hlt']
    have hpp : part p.parts r_p = 0 := by
      have h0 := (OMA.P_oeis_a070830_R1_H2.card_part_pos_of_partition p r_p).not.mpr (lt_irrefl r_p)
      dsimp only [part]
      omega
    have hsum := hp r_p
    dsimp only [part] at hpa hpp hsum
    omega
  have hrb_le : r_b ≤ r_p := by
    by_contra hlt
    have hlt' : r_p < r_b := Nat.lt_of_not_le hlt
    have hmem : l_b ⟨r_p, hlt'⟩ ∈ b.parts := by
      rw [← hb_map]
      exact Multiset.mem_map_of_mem l_b (Finset.mem_val.mpr (Finset.mem_univ _))
    have hpos : 0 < l_b ⟨r_p, hlt'⟩ := b.parts_pos hmem
    have hpb : part b.parts r_p = l_b ⟨r_p, hlt'⟩ := by simp [hpart_b, hlt']
    have hpp : part p.parts r_p = 0 := by
      have h0 := (OMA.P_oeis_a070830_R1_H2.card_part_pos_of_partition p r_p).not.mpr (lt_irrefl r_p)
      dsimp only [part]
      omega
    have hsum := hp r_p
    dsimp only [part] at hpb hpp hsum
    omega
  let shift_b : Fin r_b → ℕ := fun i => part a.parts i.val
  obtain ⟨T_b', hTb'_row, hTb'_col⟩ :=
    OMA.P_oeis_a070830_R1_H2.latin_strong l_b T_b hb_anti hb_row hb_col shift_b
  let M_a : ℕ := part a.parts 0
  let M_b : ℕ := part b.parts 0
  let l_a' : Fin r_p → ℕ := fun i => part a.parts i.val
  let l_b' : Fin r_p → ℕ := fun i => part b.parts i.val
  have hla'_anti : Antitone l_a' := fun i j hij => OMA.P_oeis_a070830_R1_H2.part_antitone a.parts hij
  have hlb'_anti : Antitone l_b' := fun i j hij => OMA.P_oeis_a070830_R1_H2.part_antitone b.parts hij
  have hla'_le : ∀ i : Fin r_p, l_a' i ≤ M_a := fun i =>
    OMA.P_oeis_a070830_R1_H2.part_antitone a.parts (Nat.zero_le i.val)
  have hlb'_le : ∀ i : Fin r_p, l_b' i ≤ M_b := fun i =>
    OMA.P_oeis_a070830_R1_H2.part_antitone b.parts (Nat.zero_le i.val)
  let colA : Fin M_a → ℕ := fun ja => (Finset.univ.filter (fun i : Fin r_p => ja.val < l_a' i)).card
  let colB : Fin M_b → ℕ := fun jb => (Finset.univ.filter (fun i : Fin r_p => jb.val < l_b' i)).card
  let w : Fin M_a ⊕ Fin M_b → ℕ := Sum.elim colA colB
  -- Sort Fin M_a ⊕ Fin M_b by w descending
  let items : List (Fin M_a ⊕ Fin M_b) :=
    (List.finRange M_a).map Sum.inl ++ (List.finRange M_b).map Sum.inr
  let sorted := items.mergeSort (fun x y => decide (w y ≤ w x))
  have hsorted_len : sorted.length = M_a + M_b := by
    have hperm := List.mergeSort_perm items (fun x y => decide (w y ≤ w x))
    rw [hperm.length_eq]
    simp [items]
  have hsorted_nodup : sorted.Nodup := by
    have hperm := List.mergeSort_perm items (fun x y => decide (w y ≤ w x))
    rw [hperm.nodup_iff]
    refine List.Nodup.append ((List.nodup_finRange M_a).map Sum.inl_injective)
      ((List.nodup_finRange M_b).map Sum.inr_injective) ?_
    intro x hx1 hx2
    simp at hx1 hx2
    rcases hx1 with ⟨_, rfl⟩
    rcases hx2 with ⟨_, h⟩
    cases h
  have hsorted_sorted : sorted.Pairwise (fun x y => w y ≤ w x) := by
    have hp := List.pairwise_mergeSort (l := items) (le := fun x y => decide (w y ≤ w x))
      (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; exact le_trans hyz hxy)
      (fun x y => by simpa using le_total (w y) (w x))
    exact hp.imp (fun {x y} h => by simpa using h)
  let e : Fin (M_a + M_b) → Fin M_a ⊕ Fin M_b := fun j => sorted[j.val]'(by rw [hsorted_len]; exact j.isLt)
  have he_inj : Function.Injective e := by
    intro j₁ j₂ heq
    exact Fin.ext (hsorted_nodup.getElem_inj_iff.mp heq)
  have he_surj : Function.Surjective e := by
    intro x
    have hx_mem : x ∈ sorted := by
      rw [(List.mergeSort_perm items (fun x y => decide (w y ≤ w x))).mem_iff]
      rcases x with ja | jb
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange ja))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange jb))
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx_mem
    exact ⟨⟨idx, hsorted_len ▸ hidx⟩, rfl⟩
  let eEquiv : Fin (M_a + M_b) ≃ Fin M_a ⊕ Fin M_b := Equiv.ofBijective e ⟨he_inj, he_surj⟩
  have hw_anti : Antitone (fun j : Fin (M_a + M_b) => w (e j)) := by
    intro j₁ j₂ hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · exact List.Pairwise.rel_get_of_lt hsorted_sorted hlt
  have hanti_filter_iff : ∀ (f : Fin r_p → ℕ) (hf : Antitone f) (i : Fin r_p) (m : ℕ),
      i.val < (Finset.univ.filter (fun i' : Fin r_p => m < f i')).card ↔ m < f i := by
    intro f hf i m
    constructor
    · intro hlt
      by_contra hle
      rw [not_lt] at hle
      have hsub : Finset.univ.filter (fun i' : Fin r_p => m < f i') ⊆
          Finset.univ.filter (fun i' : Fin r_p => i'.val < i.val) := by
        intro i' hi'
        rw [Finset.mem_filter] at hi' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hi_ge
        rw [not_lt] at hi_ge
        have : f i' ≤ f i := hf hi_ge
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter (fun i' : Fin r_p => i'.val < i.val)).card = i.val := by
        let g : Fin i.val ≃ {i' : Fin r_p // i'.val < i.val} :=
          { toFun := fun k => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, k.isLt⟩
            invFun := fun k => ⟨k.1.val, k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [Finset.mem_filter] using (Fintype.card_congr g).symm
      omega
    · intro hlt
      have hsub : Finset.univ.filter (fun i' : Fin r_p => i'.val ≤ i.val) ⊆
          Finset.univ.filter (fun i' : Fin r_p => m < f i') := by
        intro i' hi'
        rw [Finset.mem_filter] at hi' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have : f i ≤ f i' := hf hi'.2
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_eq : (Finset.univ.filter (fun i' : Fin r_p => i'.val ≤ i.val)).card = i.val + 1 := by
        let g : Fin (i.val + 1) ≃ {i' : Fin r_p // i'.val ≤ i.val} :=
          { toFun := fun k => ⟨⟨k.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩,
              Nat.lt_succ_iff.mp k.isLt⟩
            invFun := fun k => ⟨k.1.val, Nat.lt_succ_iff.mpr k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [Finset.mem_filter] using (Fintype.card_congr g).symm
      omega
  have hcolA_iff : ∀ (i : Fin r_p) (ja : Fin M_a), i.val < colA ja ↔ ja.val < l_a' i :=
    fun i ja => hanti_filter_iff l_a' hla'_anti i ja.val
  have hcolB_iff : ∀ (i : Fin r_p) (jb : Fin M_b), i.val < colB jb ↔ jb.val < l_b' i :=
    fun i jb => hanti_filter_iff l_b' hlb'_anti i jb.val
  have hl_p_eq : ∀ i : Fin r_p, l_p i = l_a' i + l_b' i := fun i => hp i.val
  have hw_iff : ∀ (i : Fin r_p) (j : Fin (M_a + M_b)), j.val < l_p i ↔ i.val < w (e j) := by
    intro i j
    let S := Finset.univ.filter (fun j' : Fin (M_a + M_b) => i.val < w (e j'))
    have hScard : S.card = l_p i := by
      let SA := Finset.univ.filter (fun ja : Fin M_a => ja.val < l_a' i)
      let SB := Finset.univ.filter (fun jb : Fin M_b => jb.val < l_b' i)
      have hSA : SA.card = l_a' i := by
        let g : Fin (l_a' i) ≃ {ja : Fin M_a // ja.val < l_a' i} :=
          { toFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt (hla'_le i)⟩, k.isLt⟩
            invFun := fun k => ⟨k.1.val, k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [SA, Finset.mem_filter] using (Fintype.card_congr g).symm
      have hSB : SB.card = l_b' i := by
        let g : Fin (l_b' i) ≃ {jb : Fin M_b // jb.val < l_b' i} :=
          { toFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt (hlb'_le i)⟩, k.isLt⟩
            invFun := fun k => ⟨k.1.val, k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [SB, Finset.mem_filter] using (Fintype.card_congr g).symm
      have hbij : S.card = SA.card + SB.card := by
        have h1 : S.card = (Finset.univ.filter (fun x : Fin M_a ⊕ Fin M_b => i.val < w x)).card := by
          refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ _ j₂ _ heq
            exact he_inj heq
          · intro x hx
            rw [Finset.mem_filter] at hx
            obtain ⟨j', rfl⟩ := he_surj x
            exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
        rw [h1]
        let g : {x : Fin M_a ⊕ Fin M_b // i.val < w x} ≃
            {ja : Fin M_a // ja.val < l_a' i} ⊕ {jb : Fin M_b // jb.val < l_b' i} :=
          { toFun := fun x => match x with
              | ⟨Sum.inl ja, hx⟩ => Sum.inl ⟨ja, (hcolA_iff i ja).mp hx⟩
              | ⟨Sum.inr jb, hx⟩ => Sum.inr ⟨jb, (hcolB_iff i jb).mp hx⟩
            invFun := fun y => match y with
              | Sum.inl ⟨ja, hx⟩ => ⟨Sum.inl ja, (hcolA_iff i ja).mpr hx⟩
              | Sum.inr ⟨jb, hx⟩ => ⟨Sum.inr jb, (hcolB_iff i jb).mpr hx⟩
            left_inv := fun x => by rcases x with ⟨ja | jb, hx⟩ <;> rfl
            right_inv := fun y => by rcases y with ⟨ja, hx⟩ | ⟨jb, hx⟩ <;> rfl }
        rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_sum]
        simpa [SA, SB, Finset.mem_filter] using Fintype.card_congr g
      rw [hbij, hSA, hSB, hl_p_eq i]
    constructor
    · intro hj
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun j' : Fin (M_a + M_b) => j'.val < j.val) := by
        intro j' hj'
        rw [Finset.mem_filter] at hj' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hj_ge
        rw [not_lt] at hj_ge
        have : w (e j') ≤ w (e j) := hw_anti hj_ge
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter (fun j' : Fin (M_a + M_b) => j'.val < j.val)).card = j.val := by
        let g : Fin j.val ≃ {j' : Fin (M_a + M_b) // j'.val < j.val} :=
          { toFun := fun k => ⟨⟨k.val, lt_trans k.isLt j.isLt⟩, k.isLt⟩
            invFun := fun k => ⟨k.1.val, k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [Finset.mem_filter] using (Fintype.card_congr g).symm
      omega
    · intro hiw
      have hsub : Finset.univ.filter (fun j' : Fin (M_a + M_b) => j'.val ≤ j.val) ⊆ S := by
        intro j' hj'
        rw [Finset.mem_filter] at hj' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have : w (e j) ≤ w (e j') := hw_anti hj'.2
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_eq : (Finset.univ.filter (fun j' : Fin (M_a + M_b) => j'.val ≤ j.val)).card = j.val + 1 := by
        let g : Fin (j.val + 1) ≃ {j' : Fin (M_a + M_b) // j'.val ≤ j.val} :=
          { toFun := fun k => ⟨⟨k.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) j.isLt⟩,
              Nat.lt_succ_iff.mp k.isLt⟩
            invFun := fun k => ⟨k.1.val, Nat.lt_succ_iff.mpr k.2⟩
            left_inv := fun k => by ext; rfl
            right_inv := fun k => by ext; rfl }
        rw [← Fintype.card_coe]
        simpa [Finset.mem_filter] using (Fintype.card_congr g).symm
      omega
  have hl_p_le_M : ∀ i : Fin r_p, l_p i ≤ M_a + M_b := by
    intro i
    rw [hl_p_eq i]
    exact Nat.add_le_add (hla'_le i) (hlb'_le i)
  let T_p : Fin r_p → ℕ → ℕ := fun i j =>
    if hj : j < M_a + M_b then
      match e ⟨j, hj⟩ with
      | Sum.inl ja => if hi : i.val < r_a then T_a ⟨i.val, hi⟩ ja.val else 0
      | Sum.inr jb => if hi : i.val < r_b then T_b' ⟨i.val, hi⟩ jb.val else 0
    else 0
  refine ⟨r_p, l_p, T_p, hp_anti, hp_map, ?_, ?_⟩
  · intro i
    have hsplit : Finset.Icc 1 (l_p i) =
        Finset.Icc 1 (l_a' i) ∪ Finset.Icc (l_a' i + 1) (l_a' i + l_b' i) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      rw [hl_p_eq i]
      omega
    rw [hsplit]
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjM : j < M_a + M_b := lt_of_lt_of_le hj (hl_p_le_M i)
      have hiw : i.val < w (e ⟨j, hjM⟩) := (hw_iff i ⟨j, hjM⟩).mp hj
      simp only [T_p, hjM, dite_true]
      cases hcase : e ⟨j, hjM⟩ with
      | inl ja =>
        have hja : ja.val < l_a' i := (hcolA_iff i ja).mp (by simpa [w, hcase] using hiw)
        have hi_a : i.val < r_a := by
          by_contra hnot
          have : l_a' i = 0 := by simp [l_a', hpart_a, hnot]
          omega
        have hla_eq : l_a ⟨i.val, hi_a⟩ = l_a' i := by simp [l_a', hpart_a, hi_a]
        simp only [hi_a, dite_true]
        left
        rw [← hla_eq, ← ha_row ⟨i.val, hi_a⟩]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hla_eq ▸ hja))
      | inr jb =>
        have hjb : jb.val < l_b' i := (hcolB_iff i jb).mp (by simpa [w, hcase] using hiw)
        have hi_b : i.val < r_b := by
          by_contra hnot
          have : l_b' i = 0 := by simp [l_b', hpart_b, hnot]
          omega
        have hlb_eq : l_b ⟨i.val, hi_b⟩ = l_b' i := by simp [l_b', hpart_b, hi_b]
        simp only [hi_b, dite_true]
        right
        have hmem : T_b' ⟨i.val, hi_b⟩ jb.val ∈
            Finset.Icc (shift_b ⟨i.val, hi_b⟩ + 1) (shift_b ⟨i.val, hi_b⟩ + l_b ⟨i.val, hi_b⟩) := by
          rw [← hTb'_row ⟨i.val, hi_b⟩]
          exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hlb_eq ▸ hjb))
        simpa [shift_b, l_a', hlb_eq] using hmem
    · rintro (hx | hx)
      · have hi_a : i.val < r_a := by
          by_contra hnot
          have : l_a' i = 0 := by simp [l_a', hpart_a, hnot]
          rw [this, Finset.mem_Icc] at hx
          omega
        have hla_eq : l_a ⟨i.val, hi_a⟩ = l_a' i := by simp [l_a', hpart_a, hi_a]
        rw [← hla_eq, ← ha_row ⟨i.val, hi_a⟩] at hx
        obtain ⟨ja_val, hja_lt, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range, hla_eq] at hja_lt
        let ja : Fin M_a := ⟨ja_val, lt_of_lt_of_le hja_lt (hla'_le i)⟩
        obtain ⟨j, hj⟩ := he_surj (Sum.inl ja)
        have hiw : i.val < w (e j) := by
          rw [hj]
          exact (hcolA_iff i ja).mpr hja_lt
        have hj_lt : j.val < l_p i := (hw_iff i j).mpr hiw
        refine ⟨j.val, hj_lt, ?_⟩
        simp only [T_p, j.isLt, dite_true, Fin.eta, hj, hi_a]
        rfl
      · have hi_b : i.val < r_b := by
          by_contra hnot
          have : l_b' i = 0 := by simp [l_b', hpart_b, hnot]
          rw [this, Finset.mem_Icc] at hx
          omega
        have hlb_eq : l_b ⟨i.val, hi_b⟩ = l_b' i := by simp [l_b', hpart_b, hi_b]
        have hx' : x ∈ Finset.Icc (shift_b ⟨i.val, hi_b⟩ + 1)
            (shift_b ⟨i.val, hi_b⟩ + l_b ⟨i.val, hi_b⟩) := by
          simpa [shift_b, l_a', hlb_eq] using hx
        rw [← hTb'_row ⟨i.val, hi_b⟩] at hx'
        obtain ⟨jb_val, hjb_lt, rfl⟩ := Finset.mem_image.mp hx'
        rw [Finset.mem_range, hlb_eq] at hjb_lt
        let jb : Fin M_b := ⟨jb_val, lt_of_lt_of_le hjb_lt (hlb'_le i)⟩
        obtain ⟨j, hj⟩ := he_surj (Sum.inr jb)
        have hiw : i.val < w (e j) := by
          rw [hj]
          exact (hcolB_iff i jb).mpr hjb_lt
        have hj_lt : j.val < l_p i := (hw_iff i j).mpr hiw
        refine ⟨j.val, hj_lt, ?_⟩
        simp only [T_p, j.isLt, dite_true, Fin.eta, hj, hi_b]
        rfl
  · intro i i' j hii' hj hj'
    have hjM : j < M_a + M_b := lt_of_lt_of_le hj (hl_p_le_M i)
    have hiw : i.val < w (e ⟨j, hjM⟩) := (hw_iff i ⟨j, hjM⟩).mp hj
    have hi'w : i'.val < w (e ⟨j, hjM⟩) := (hw_iff i' ⟨j, hjM⟩).mp hj'
    simp only [T_p, hjM, dite_true]
    cases hcase : e ⟨j, hjM⟩ with
    | inl ja =>
      have hja : ja.val < l_a' i := (hcolA_iff i ja).mp (by simpa [w, hcase] using hiw)
      have hja' : ja.val < l_a' i' := (hcolA_iff i' ja).mp (by simpa [w, hcase] using hi'w)
      have hi_a : i.val < r_a := by
        by_contra hnot
        have : l_a' i = 0 := by simp [l_a', hpart_a, hnot]
        omega
      have hi'_a : i'.val < r_a := by
        by_contra hnot
        have : l_a' i' = 0 := by simp [l_a', hpart_a, hnot]
        omega
      have hla_eq : l_a ⟨i.val, hi_a⟩ = l_a' i := by simp [l_a', hpart_a, hi_a]
      have hla'_eq : l_a ⟨i'.val, hi'_a⟩ = l_a' i' := by simp [l_a', hpart_a, hi'_a]
      have hine : (⟨i.val, hi_a⟩ : Fin r_a) ≠ ⟨i'.val, hi'_a⟩ := by
        intro h
        exact hii' (Fin.ext (congrArg (fun x : Fin r_a => x.val) h))
      simp only [hi_a, hi'_a, dite_true]
      exact ha_col ⟨i.val, hi_a⟩ ⟨i'.val, hi'_a⟩ ja.val hine (hla_eq ▸ hja) (hla'_eq ▸ hja')
    | inr jb =>
      have hjb : jb.val < l_b' i := (hcolB_iff i jb).mp (by simpa [w, hcase] using hiw)
      have hjb' : jb.val < l_b' i' := (hcolB_iff i' jb).mp (by simpa [w, hcase] using hi'w)
      have hi_b : i.val < r_b := by
        by_contra hnot
        have : l_b' i = 0 := by simp [l_b', hpart_b, hnot]
        omega
      have hi'_b : i'.val < r_b := by
        by_contra hnot
        have : l_b' i' = 0 := by simp [l_b', hpart_b, hnot]
        omega
      have hlb_eq : l_b ⟨i.val, hi_b⟩ = l_b' i := by simp [l_b', hpart_b, hi_b]
      have hlb'_eq : l_b ⟨i'.val, hi'_b⟩ = l_b' i' := by simp [l_b', hpart_b, hi'_b]
      have hine : (⟨i.val, hi_b⟩ : Fin r_b) ≠ ⟨i'.val, hi'_b⟩ := by
        intro h
        exact hii' (Fin.ext (congrArg (fun x : Fin r_b => x.val) h))
      simp only [hi_b, hi'_b, dite_true]
      exact hTb'_col ⟨i.val, hi_b⟩ ⟨i'.val, hi'_b⟩ jb.val hine (hlb_eq ▸ hjb) (hlb'_eq ▸ hjb')
