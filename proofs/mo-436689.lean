import OMAStatements.S_mo_436689

open Ordinal Cardinal Set Filter
open scoped Topology

namespace OMA.P_mo_436689

open OMA.S_mo_436689

/-! ## Part 1: Countable ordinals and cardinality lemmas -/

private noncomputable def om1 : Ordinal.{0} := (Cardinal.aleph 1).ord

private abbrev IIdx : Type 1 := { α : Ordinal.{0} // α < om1 }

private lemma om1_pos : (0 : Ordinal.{0}) < om1 := by
  rw [om1, Cardinal.lt_ord]
  simp

private noncomputable instance : Zero IIdx := ⟨⟨0, om1_pos⟩⟩

private lemma uncountable_IIdx : Uncountable IIdx := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change ℵ₀ < #(Set.Iio om1)
  rw [Cardinal.mk_Iio_ordinal, om1, Cardinal.card_ord]
  exact lt_of_lt_of_le
    (by simp)
    (le_of_eq (Cardinal.lift_aleph 1).symm)

private lemma countable_Iio_IIdx (α : IIdx) : Countable { ξ : IIdx // ξ < α } := by
  have hinj : Function.Injective (fun ξ : { ξ : IIdx // ξ < α } => (⟨ξ.1.1, ξ.2⟩ : Set.Iio α.1)) := by
    intro x y hxy
    ext1
    ext1
    exact congrArg (fun z : Set.Iio α.1 => z.1) hxy
  rw [← Cardinal.mk_le_aleph0_iff]
  have hmk : #{ ξ : IIdx // ξ < α } ≤ #(Set.Iio α.1) := Cardinal.mk_le_of_injective hinj
  have hcard : α.1.card ≤ ℵ₀ := by
    rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord]
    exact α.2
  have hIio : #(Set.Iio α.1) ≤ Cardinal.lift.{1, 0} ℵ₀ := by
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_le.mpr hcard
  exact hmk.trans (by simpa using hIio)

private lemma countable_Iic_IIdx (α : IIdx) : Countable { ξ : IIdx // ξ ≤ α } := by
  let enc : { ξ : IIdx // ξ ≤ α } → Option { ξ : IIdx // ξ < α } := fun ξ =>
    if h : ξ.1 < α then some ⟨ξ.1, h⟩ else none
  have hinj : Function.Injective enc := by
    intro x y hxy
    dsimp [enc] at hxy
    by_cases hx : x.1 < α <;> by_cases hy : y.1 < α
    · rw [dif_pos hx, dif_pos hy] at hxy
      ext1
      exact congrArg (fun z : { ξ : IIdx // ξ < α } => z.1) (Option.some.inj hxy)
    · rw [dif_pos hx, dif_neg hy] at hxy
      cases hxy
    · rw [dif_neg hx, dif_pos hy] at hxy
      cases hxy
    · ext1
      have hxa : x.1 = α := le_antisymm x.2 (le_of_not_gt hx)
      have hya : y.1 = α := le_antisymm y.2 (le_of_not_gt hy)
      exact hxa.trans hya.symm
  have : Countable { ξ : IIdx // ξ < α } := countable_Iio_IIdx α
  exact Function.Injective.countable hinj

private lemma exists_gt_IIdx (α : IIdx) : ∃ β : IIdx, α < β := by
  have : Countable { ξ : IIdx // ξ ≤ α } := countable_Iic_IIdx α
  have hlt : ¬ ∀ β : IIdx, β ≤ α := by
    intro h
    have hinj : Function.Injective (fun β : IIdx => (⟨β, h β⟩ : { ξ : IIdx // ξ ≤ α })) :=
      fun _ _ hxy => congrArg Subtype.val hxy
    exact uncountable_IIdx.not_countable (Function.Injective.countable hinj)
  push Not at hlt
  exact hlt

/-! ## Part 2: Coherent injective family on countable ordinals -/

private lemma compl_union_finite_infinite {E B : Set ℕ} (hE : Eᶜ.Infinite) (hB : B.Finite) :
    (E ∪ B)ᶜ.Infinite := by
  rw [Set.compl_union, ← Set.sdiff_eq]
  exact hE.sdiff hB

private lemma exists_next_eFun (α : IIdx)
    (prev : ∀ β, β < α → ({ ξ : IIdx // ξ < β } → ℕ))
    (h_inj : ∀ β h, Function.Injective (prev β h))
    (h_inf : ∀ β h, (Set.range (prev β h))ᶜ.Infinite)
    (h_coh : ∀ γ β (hγ : γ < β) (hβ : β < α),
      { ξ : { ξ : IIdx // ξ < γ } |
        prev β hβ ⟨ξ.1, ξ.2.trans hγ⟩ ≠ prev γ (hγ.trans hβ) ξ }.Finite) :
    ∃ f : { ξ : IIdx // ξ < α } → ℕ,
      Function.Injective f ∧
      (Set.range f)ᶜ.Infinite ∧
      ∀ β (hβ : β < α),
        { ξ : { ξ : IIdx // ξ < β } | f ⟨ξ.1, ξ.2.trans hβ⟩ ≠ prev β hβ ξ }.Finite := by
  classical
  by_cases hEmpty : IsEmpty { ξ : IIdx // ξ < α }
  · let f0 : { ξ : IIdx // ξ < α } → ℕ := fun x => isEmptyElim x
    refine ⟨f0, ?_, ?_, ?_⟩
    · intro x
      exact isEmptyElim x
    · have hrg : Set.range f0 = ∅ := by
        ext n
        simp [f0]
      rw [hrg, Set.compl_empty]
      exact Set.infinite_univ
    · intro β hβ
      exact isEmptyElim (⟨β, hβ⟩ : { ξ : IIdx // ξ < α })
  have hNE : Nonempty { ξ : IIdx // ξ < α } := not_isEmpty_iff.mp hEmpty
  by_cases hMax : ∃ β, ∃ _ : β < α, ∀ γ, γ < α → γ ≤ β
  · obtain ⟨β, hβ, hβmax⟩ := hMax
    let m : ℕ := Nat.nth (· ∉ Set.range (prev β hβ)) 0
    have hm : m ∉ Set.range (prev β hβ) :=
      Nat.nth_mem_of_infinite (p := (· ∉ Set.range (prev β hβ))) (h_inf β hβ) 0
    let f : { ξ : IIdx // ξ < α } → ℕ := fun ξ =>
      if h : ξ.1 < β then prev β hβ ⟨ξ.1, h⟩ else m
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp [f] at hxy
      by_cases hx : x.1 < β <;> by_cases hy : y.1 < β
      · rw [dif_pos hx, dif_pos hy] at hxy
        have hsub := h_inj β hβ hxy
        ext1
        exact congrArg (fun z : { ξ : IIdx // ξ < β } => z.1) hsub
      · rw [dif_pos hx, dif_neg hy] at hxy
        exact False.elim (hm ⟨⟨x.1, hx⟩, hxy⟩)
      · rw [dif_neg hx, dif_pos hy] at hxy
        exact False.elim (hm ⟨⟨y.1, hy⟩, hxy.symm⟩)
      · have hxβ : x.1 = β := le_antisymm (hβmax x.1 x.2) (le_of_not_gt hx)
        have hyβ : y.1 = β := le_antisymm (hβmax y.1 y.2) (le_of_not_gt hy)
        ext1
        exact hxβ.trans hyβ.symm
    · have hsub : Set.range f ⊆ insert m (Set.range (prev β hβ)) := by
        rintro n ⟨x, rfl⟩
        dsimp [f]
        split_ifs with hx
        · exact Or.inr ⟨⟨x.1, hx⟩, rfl⟩
        · exact Or.inl rfl
      have hcompl : (insert m (Set.range (prev β hβ)))ᶜ ⊆ (Set.range f)ᶜ :=
        Set.compl_subset_compl.mpr hsub
      have hinf2 : (insert m (Set.range (prev β hβ)))ᶜ.Infinite := by
        rw [Set.insert_eq, Set.union_comm]
        exact compl_union_finite_infinite (h_inf β hβ) (Set.finite_singleton m)
      exact hinf2.mono hcompl
    · intro γ hγ
      have hγβ : γ ≤ β := hβmax γ hγ
      rcases eq_or_lt_of_le hγβ with rfl | hlt
      · have hset : { ξ : { ξ : IIdx // ξ < γ } | f ⟨ξ.1, ξ.2.trans hγ⟩ ≠ prev γ hγ ξ } = ∅ := by
          ext ξ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, f]
          exact dif_pos ξ.2
        rw [hset]
        exact Set.finite_empty
      · have hset : { ξ : { ξ : IIdx // ξ < γ } | f ⟨ξ.1, ξ.2.trans hγ⟩ ≠ prev γ hγ ξ } =
            { ξ : { ξ : IIdx // ξ < γ } | prev β hβ ⟨ξ.1, ξ.2.trans hlt⟩ ≠ prev γ hγ ξ } := by
          ext ξ
          simp only [Set.mem_ofPred_eq, f, dif_pos (ξ.2.trans hlt)]
        rw [hset]
        exact h_coh γ β hlt hβ
  · push Not at hMax
    have hCnt : Countable { ξ : IIdx // ξ < α } := countable_Iio_IIdx α
    obtain ⟨s, hs⟩ := exists_surjective_nat { ξ : IIdx // ξ < α }
    obtain ⟨idx, hidx⟩ := exists_injective_nat { ξ : IIdx // ξ < α }
    let stepOrd : { ξ : IIdx // ξ < α } → { ξ : IIdx // ξ < α } := fun β =>
      let γ := Classical.choose (hMax β.1 β.2)
      let hγ := Classical.choose_spec (hMax β.1 β.2)
      ⟨γ, hγ.1⟩
    have hstepOrd : ∀ β, β < stepOrd β := fun β =>
      (Classical.choose_spec (hMax β.1 β.2)).2
    let a : ℕ → { ξ : IIdx // ξ < α } := Nat.rec (s 0) (fun n an => stepOrd (max an (s n)))
    have ha_step : ∀ n, a n < a (n + 1) := fun n =>
      lt_of_le_of_lt (le_max_left _ _) (hstepOrd (max (a n) (s n)))
    have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_step
    have ha_cofinal : ∀ ξ : { ξ : IIdx // ξ < α }, ∃ n, ξ < a n := by
      intro ξ
      obtain ⟨n, hn⟩ := hs ξ
      refine ⟨n + 1, ?_⟩
      calc ξ = s n := hn.symm
        _ ≤ max (a n) (s n) := le_max_right _ _
        _ < stepOrd (max (a n) (s n)) := hstepOrd _
    let LimState (n : ℕ) :=
      { p : ({ ξ : IIdx // ξ < α } → ℕ) × Finset ℕ //
        p.2.card = n ∧
        Set.InjOn p.1 { ξ | ξ < a n } ∧
        (∀ ξ, ξ < a n → p.1 ξ ∉ p.2) ∧
        { ξ : { ξ : IIdx // ξ < (a n).1 } |
          p.1 ⟨ξ.1, ξ.2.trans (a n).2⟩ ≠ prev (a n).1 (a n).2 ξ }.Finite }
    let a0 := a 0
    let g0 : { ξ : IIdx // ξ < α } → ℕ := fun ξ =>
      @dite ℕ (ξ < a0) (Classical.propDecidable _)
        (fun h => prev a0.1 a0.2 ⟨ξ.1, h⟩) (fun _ => 0)
    have hLim0 : LimState 0 := by
      refine ⟨(g0, ∅), rfl, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : x < a0 := hx
        have hy' : y < a0 := hy
        dsimp [g0] at hxy
        rw [dif_pos hx', dif_pos hy'] at hxy
        have hsub := h_inj a0.1 a0.2 hxy
        ext1
        exact congrArg (fun z : { ξ : IIdx // ξ < a0.1 } => z.1) hsub
      · intro ξ _
        simp
      · have hset : { ξ : { ξ : IIdx // ξ < (a 0).1 } |
            g0 ⟨ξ.1, ξ.2.trans (a 0).2⟩ ≠ prev (a 0).1 (a 0).2 ξ } = ∅ := by
          ext ξ
          have hlt0 : (⟨ξ.1, ξ.2.trans (a 0).2⟩ : { ξ : IIdx // ξ < α }) < a0 := ξ.2
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, g0,
            dif_pos hlt0]
          rfl
        rw [hset]
        exact Set.finite_empty
    let limStep : ∀ n, LimState n → LimState (n + 1) := fun n st => by
      let g := st.1.1
      let R := st.1.2
      have hRcard : R.card = n := st.2.1
      have hginj : Set.InjOn g { ξ | ξ < a n } := st.2.2.1
      have hgdisj : ∀ ξ, ξ < a n → g ξ ∉ R := st.2.2.2.1
      have hgfin : { ξ : { ξ : IIdx // ξ < (a n).1 } |
          g ⟨ξ.1, ξ.2.trans (a n).2⟩ ≠ prev (a n).1 (a n).2 ξ }.Finite := st.2.2.2.2
      let an := a n
      let an1 := a (n + 1)
      have han_lt : an < an1 := ha_step n
      let e1 := prev an1.1 an1.2
      let D : Set { ξ : IIdx // ξ < an.1 } :=
        { ξ | g ⟨ξ.1, ξ.2.trans an.2⟩ ≠ e1 ⟨ξ.1, ξ.2.trans han_lt⟩ }
      have hD : D.Finite := by
        have hsub : D ⊆ { ξ : { ξ : IIdx // ξ < an.1 } |
              g ⟨ξ.1, ξ.2.trans an.2⟩ ≠ prev an.1 an.2 ξ } ∪
            { ξ : { ξ : IIdx // ξ < an.1 } |
              prev an1.1 an1.2 ⟨ξ.1, ξ.2.trans han_lt⟩ ≠ prev an.1 an.2 ξ } := by
          intro ξ hξ
          by_cases h1 : g ⟨ξ.1, ξ.2.trans an.2⟩ = prev an.1 an.2 ξ
          · right
            intro heq
            exact hξ (h1.trans heq.symm)
          · left
            exact h1
        exact (hgfin.union (h_coh an.1 an1.1 han_lt an1.2)).subset hsub
      let badOld : Set ℕ := (fun ξ : { ξ : IIdx // ξ < an.1 } => g ⟨ξ.1, ξ.2.trans an.2⟩) '' D
      have hbadOld : badOld.Finite := hD.image _
      let A : Set ℕ := Set.range e1 ∪ (badOld ∪ (R : Set ℕ))
      have hAinf : Aᶜ.Infinite :=
        compl_union_finite_infinite (h_inf an1.1 an1.2) (hbadOld.union R.finite_toSet)
      let r : ℕ := Nat.nth (· ∉ A) 0
      have hr : r ∉ A := Nat.nth_mem_of_infinite (p := (· ∉ A)) hAinf 0
      have hrR : r ∉ R := fun h => hr (Or.inr (Or.inr h))
      have hre1 : r ∉ Set.range e1 := fun h => hr (Or.inl h)
      have hrg : ∀ ξ, ξ < an → g ξ ≠ r := by
        intro ξ hξ heq
        by_cases hd : g ξ = e1 ⟨ξ.1, hξ.trans han_lt⟩
        · exact hre1 ⟨⟨ξ.1, hξ.trans han_lt⟩, hd.symm.trans heq⟩
        · exact hr (Or.inr (Or.inl ⟨⟨ξ.1, hξ⟩, hd, heq⟩))
      let R' : Finset ℕ := insert r R
      have hR'card : R'.card = n + 1 := by
        rw [Finset.card_insert_of_notMem hrR, hRcard]
      let avoid : Set ℕ := badOld ∪ (R' : Set ℕ)
      have havoid : avoid.Finite := hbadOld.union R'.finite_toSet
      let F : Set ℕ := Set.range e1 ∪ avoid
      have hFinf : Fᶜ.Infinite := compl_union_finite_infinite (h_inf an1.1 an1.2) havoid
      let g' : { ξ : IIdx // ξ < α } → ℕ := fun ξ =>
        if ξ < an then g ξ
        else if h : ξ < an1 then
          if e1 ⟨ξ.1, h⟩ ∈ avoid then Nat.nth (· ∉ F) (idx ξ) else e1 ⟨ξ.1, h⟩
        else 0
      refine ⟨(g', R'), hR'card, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        dsimp at hx hy
        dsimp [g'] at hxy
        by_cases hx0 : x < an <;> by_cases hy0 : y < an
        · rw [if_pos hx0, if_pos hy0] at hxy
          exact hginj hx0 hy0 hxy
        · rw [if_pos hx0, if_neg hy0, dif_pos hy] at hxy
          have hxgF : g x ∈ F := by
            by_cases hd : g x = e1 ⟨x.1, hx0.trans han_lt⟩
            · exact Or.inl ⟨⟨x.1, hx0.trans han_lt⟩, hd.symm⟩
            · exact Or.inr (Or.inl ⟨⟨x.1, hx0⟩, hd, rfl⟩)
          split_ifs at hxy with hyav
          · have hmem : Nat.nth (· ∉ F) (idx y) ∉ F :=
              Nat.nth_mem_of_infinite (p := (· ∉ F)) hFinf (idx y)
            exact False.elim (hmem (hxy ▸ hxgF))
          · have hne : x.1 ≠ y.1 := ne_of_lt (lt_of_lt_of_le hx0 (le_of_not_gt hy0))
            have hne_e1 : e1 ⟨x.1, hx0.trans han_lt⟩ ≠ e1 ⟨y.1, hy⟩ := by
              intro heq
              apply hne
              exact congrArg (fun z : { ξ : IIdx // ξ < an1.1 } => z.1) (h_inj an1.1 an1.2 heq)
            have hd : g x ≠ e1 ⟨x.1, hx0.trans han_lt⟩ := by
              intro heq
              exact hne_e1 (heq.symm.trans hxy)
            exact False.elim (hyav (Or.inl ⟨⟨x.1, hx0⟩, hd, hxy⟩))
        · rw [if_neg hx0, dif_pos hx, if_pos hy0] at hxy
          have hygF : g y ∈ F := by
            by_cases hd : g y = e1 ⟨y.1, hy0.trans han_lt⟩
            · exact Or.inl ⟨⟨y.1, hy0.trans han_lt⟩, hd.symm⟩
            · exact Or.inr (Or.inl ⟨⟨y.1, hy0⟩, hd, rfl⟩)
          split_ifs at hxy with hxav
          · have hmem : Nat.nth (· ∉ F) (idx x) ∉ F :=
              Nat.nth_mem_of_infinite (p := (· ∉ F)) hFinf (idx x)
            exact False.elim (hmem (hxy.symm ▸ hygF))
          · have hne : y.1 ≠ x.1 := ne_of_lt (lt_of_lt_of_le hy0 (le_of_not_gt hx0))
            have hne_e1 : e1 ⟨y.1, hy0.trans han_lt⟩ ≠ e1 ⟨x.1, hx⟩ := by
              intro heq
              apply hne
              exact congrArg (fun z : { ξ : IIdx // ξ < an1.1 } => z.1) (h_inj an1.1 an1.2 heq)
            have hd : g y ≠ e1 ⟨y.1, hy0.trans han_lt⟩ := by
              intro heq
              exact hne_e1 (heq.symm.trans hxy.symm)
            exact False.elim (hxav (Or.inl ⟨⟨y.1, hy0⟩, hd, hxy.symm⟩))
        · rw [if_neg hx0, dif_pos hx, if_neg hy0, dif_pos hy] at hxy
          split_ifs at hxy with hxav hyav
          · have hnth := Nat.nth_injective (p := (· ∉ F)) hFinf hxy
            exact hidx hnth
          · have hmem : Nat.nth (· ∉ F) (idx x) ∉ F :=
              Nat.nth_mem_of_infinite (p := (· ∉ F)) hFinf (idx x)
            exact False.elim (hmem (hxy ▸ Or.inl ⟨⟨y.1, hy⟩, rfl⟩))
          · have hmem : Nat.nth (· ∉ F) (idx y) ∉ F :=
              Nat.nth_mem_of_infinite (p := (· ∉ F)) hFinf (idx y)
            exact False.elim (hmem (hxy.symm ▸ Or.inl ⟨⟨x.1, hx⟩, rfl⟩))
          · have hsub := h_inj an1.1 an1.2 hxy
            ext1
            exact congrArg (fun z : { ξ : IIdx // ξ < an1.1 } => z.1) hsub
      · intro ξ hξ
        dsimp [g']
        by_cases h0 : ξ < an
        · rw [if_pos h0]
          intro hmem
          rcases Finset.mem_insert.mp hmem with hreq | hmemR
          · exact hrg ξ h0 hreq
          · exact hgdisj ξ h0 hmemR
        · rw [if_neg h0, dif_pos hξ]
          split_ifs with hav
          · have hmem : Nat.nth (· ∉ F) (idx ξ) ∉ F :=
              Nat.nth_mem_of_infinite (p := (· ∉ F)) hFinf (idx ξ)
            intro hmemR
            exact hmem (Or.inr (Or.inr hmemR))
          · intro hmemR
            exact hav (Or.inr hmemR)
      · let D' : Set { ξ : IIdx // ξ < an1.1 } :=
          { ξ | ∃ h : ξ.1 < an.1, g ⟨ξ.1, lt_trans h an.2⟩ ≠ e1 ξ }
        have hD' : D'.Finite := by
          have himg : D' = (fun ξ : { ξ : IIdx // ξ < an.1 } => (⟨ξ.1, ξ.2.trans han_lt⟩ : { ξ : IIdx // ξ < an1.1 })) '' D := by
            ext ξ
            constructor
            · rintro ⟨h, hne⟩
              exact ⟨⟨ξ.1, h⟩, hne, rfl⟩
            · rintro ⟨η, hη, rfl⟩
              exact ⟨η.2, hη⟩
          rw [himg]
          exact hD.image _
        let B : Set { ξ : IIdx // ξ < an1.1 } := { ξ | e1 ξ ∈ avoid }
        have hB : B.Finite := havoid.preimage (fun x _ y _ h => h_inj an1.1 an1.2 h)
        have hsub : { ξ : { ξ : IIdx // ξ < an1.1 } |
            g' ⟨ξ.1, ξ.2.trans an1.2⟩ ≠ e1 ξ } ⊆ D' ∪ B := by
          intro ξ hξ
          dsimp [g'] at hξ
          by_cases h0 : (⟨ξ.1, ξ.2.trans an1.2⟩ : { ξ : IIdx // ξ < α }) < an
          · rw [if_pos h0] at hξ
            exact Or.inl ⟨h0, hξ⟩
          · have hlt : (⟨ξ.1, ξ.2.trans an1.2⟩ : { ξ : IIdx // ξ < α }) < an1 := ξ.2
            simp only [if_neg h0, dif_pos hlt] at hξ
            by_cases hav : e1 ξ ∈ avoid
            · exact Or.inr hav
            · rw [if_neg hav] at hξ
              exact False.elim (hξ rfl)
        exact (hD'.union hB).subset hsub
    let seq : ∀ n, LimState n := Nat.rec hLim0 limStep
    have hseq_ext : ∀ m n, m ≤ n → ∀ ξ : { ξ : IIdx // ξ < α }, ξ < a m → (seq n).1.1 ξ = (seq m).1.1 ξ := by
      intro m n hmn
      induction hmn with
      | refl => intro _ _; rfl
      | @step k hk ih =>
        intro ξ hξ
        have hξk : ξ < a k := lt_of_lt_of_le hξ (ha_mono.monotone hk)
        have hstep_val : (seq (k + 1)).1.1 ξ = (seq k).1.1 ξ := by
          change (limStep k (seq k)).1.1 ξ = (seq k).1.1 ξ
          dsimp [limStep]
          exact if_pos hξk
        exact hstep_val.trans (ih ξ hξ)
    have hR_sub : ∀ m n, m ≤ n → (seq m).1.2 ⊆ (seq n).1.2 := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k hk ih =>
        intro r hr
        have hsub : (seq k).1.2 ⊆ (seq (k + 1)).1.2 := by
          change (seq k).1.2 ⊆ (limStep k (seq k)).1.2
          dsimp [limStep]
          exact Finset.subset_insert _ _
        exact hsub (ih hr)
    let idxN (ξ : { ξ : IIdx // ξ < α }) : ℕ := Classical.choose (ha_cofinal ξ)
    have hidxN (ξ : { ξ : IIdx // ξ < α }) : ξ < a (idxN ξ) := Classical.choose_spec (ha_cofinal ξ)
    let f : { ξ : IIdx // ξ < α } → ℕ := fun ξ => (seq (idxN ξ)).1.1 ξ
    have hf_eq : ∀ n (ξ : { ξ : IIdx // ξ < α }), ξ < a n → f ξ = (seq n).1.1 ξ := by
      intro n ξ hξ
      let m := max n (idxN ξ)
      have hm1 : (seq m).1.1 ξ = (seq (idxN ξ)).1.1 ξ := hseq_ext (idxN ξ) m (le_max_right _ _) ξ (hidxN ξ)
      have hm2 : (seq m).1.1 ξ = (seq n).1.1 ξ := hseq_ext n m (le_max_left _ _) ξ hξ
      exact hm1.symm.trans hm2
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x y hxy
      let m := max (idxN x) (idxN y)
      have hx : x < a m := lt_of_lt_of_le (hidxN x) (ha_mono.monotone (le_max_left _ _))
      have hy : y < a m := lt_of_lt_of_le (hidxN y) (ha_mono.monotone (le_max_right _ _))
      have heq : (seq m).1.1 x = (seq m).1.1 y := by
        rw [← hf_eq m x hx, ← hf_eq m y hy, hxy]
      exact (seq m).2.2.1 hx hy heq
    · intro hfin
      let T : Finset ℕ := hfin.toFinset
      let n := T.card + 1
      have hsub : (seq n).1.2 ⊆ T := by
        intro r hr
        rw [Set.Finite.mem_toFinset]
        rintro ⟨ξ, hξeq⟩
        let m := max n (idxN ξ)
        have hmξ : ξ < a m := lt_of_lt_of_le (hidxN ξ) (ha_mono.monotone (le_max_right _ _))
        have hrm : f ξ ∈ (seq m).1.2 := hξeq ▸ hR_sub n m (le_max_left _ _) hr
        rw [hf_eq m ξ hmξ] at hrm
        exact (seq m).2.2.2.1 ξ hmξ hrm
      have hcard : (seq n).1.2.card ≤ T.card := Finset.card_le_card hsub
      rw [(seq n).2.1] at hcard
      omega
    · intro β hβ
      let n := idxN ⟨β, hβ⟩
      have hβn : (⟨β, hβ⟩ : { ξ : IIdx // ξ < α }) < a n := hidxN ⟨β, hβ⟩
      have hβ_lt : β < (a n).1 := hβn
      let inc : { ξ : IIdx // ξ < β } → { ξ : IIdx // ξ < (a n).1 } :=
        fun ξ => ⟨ξ.1, ξ.2.trans hβ_lt⟩
      have hinc_inj : Function.Injective inc := by
        intro x y hxy
        ext1
        exact congrArg (fun z : { ξ : IIdx // ξ < (a n).1 } => z.1) hxy
      let S1 : Set { ξ : IIdx // ξ < β } :=
        inc ⁻¹' { ξ : { ξ : IIdx // ξ < (a n).1 } |
          (seq n).1.1 ⟨ξ.1, ξ.2.trans (a n).2⟩ ≠ prev (a n).1 (a n).2 ξ }
      have hS1 : S1.Finite := (seq n).2.2.2.2.preimage (fun x _ y _ h => hinc_inj h)
      have hS2 : { ξ : { ξ : IIdx // ξ < β } |
          prev (a n).1 (a n).2 (inc ξ) ≠ prev β hβ ξ }.Finite :=
        h_coh β (a n).1 hβ_lt (a n).2
      have hsub : { ξ : { ξ : IIdx // ξ < β } | f ⟨ξ.1, ξ.2.trans hβ⟩ ≠ prev β hβ ξ } ⊆ S1 ∪
          { ξ : { ξ : IIdx // ξ < β } | prev (a n).1 (a n).2 (inc ξ) ≠ prev β hβ ξ } := by
        intro ξ hξ
        change f ⟨ξ.1, ξ.2.trans hβ⟩ ≠ prev β hβ ξ at hξ
        have hξ_lt : (⟨ξ.1, ξ.2.trans hβ⟩ : { ξ : IIdx // ξ < α }) < a n :=
          lt_trans ξ.2 hβn
        rw [hf_eq n ⟨ξ.1, ξ.2.trans hβ⟩ hξ_lt] at hξ
        by_cases h1 : (seq n).1.1 ⟨ξ.1, ξ.2.trans hβ⟩ = prev (a n).1 (a n).2 (inc ξ)
        · right
          intro heq
          exact hξ (h1.trans heq)
        · left
          exact h1
      exact (hS1.union hS2).subset hsub

private noncomputable def eFunStep (α : IIdx)
    (prev : ∀ β, β < α → ({ ξ : IIdx // ξ < β } → ℕ)) :
    { ξ : IIdx // ξ < α } → ℕ := by
  classical
  exact if h : ∃ f : { ξ : IIdx // ξ < α } → ℕ,
      Function.Injective f ∧
      (Set.range f)ᶜ.Infinite ∧
      ∀ β (hβ : β < α),
        { ξ : { ξ : IIdx // ξ < β } | f ⟨ξ.1, ξ.2.trans hβ⟩ ≠ prev β hβ ξ }.Finite
    then Classical.choose h
    else fun _ => 0

private noncomputable def eFun : ∀ α : IIdx, { ξ : IIdx // ξ < α } → ℕ :=
  WellFoundedLT.fix eFunStep

private lemma eFun_props (α : IIdx) :
    Function.Injective (eFun α) ∧
    (Set.range (eFun α))ᶜ.Infinite ∧
    ∀ β (hβ : β < α),
      { ξ : { ξ : IIdx // ξ < β } | eFun α ⟨ξ.1, ξ.2.trans hβ⟩ ≠ eFun β ξ }.Finite := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hex := exists_next_eFun α (fun β _ => eFun β)
      (fun β hβ => (ih β hβ).1)
      (fun β hβ => (ih β hβ).2.1)
      (fun γ β hγ hβ => (ih β hβ).2.2 γ hγ)
    have heq : eFun α = eFunStep α (fun β _ => eFun β) := by
      unfold eFun
      exact WellFoundedLT.fix_eq eFunStep α
    rw [heq]
    dsimp [eFunStep]
    rw [dif_pos hex]
    exact Classical.choose_spec hex

private lemma eFun_inj (α : IIdx) : Function.Injective (eFun α) :=
  (eFun_props α).1

private lemma eFun_coh {α β : IIdx} (h : α ≤ β) :
    { ξ : { ξ : IIdx // ξ < α } | eFun β ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ ≠ eFun α ξ }.Finite := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · have hset : { ξ : { ξ : IIdx // ξ < α } | eFun α ξ ≠ eFun α ξ } = ∅ := by
      ext ξ; simp
    rw [hset]
    exact Set.finite_empty
  · exact (eFun_props β).2.2 α hlt

/-! ## Part 3: Weighted l-infinity Banach spaces and equivalence -/

private noncomputable def wt (α : IIdx) (ξ : { ξ : IIdx // ξ < α }) : ℝ :=
  (eFun α ξ : ℝ) + 1

private lemma wt_ge_one (α : IIdx) (ξ : { ξ : IIdx // ξ < α }) : 1 ≤ wt α ξ := by
  dsimp [wt]
  linarith [Nat.cast_nonneg (α := ℝ) (eFun α ξ)]

private lemma wt_pos (α : IIdx) (ξ : { ξ : IIdx // ξ < α }) : 0 < wt α ξ :=
  lt_of_lt_of_le zero_lt_one (wt_ge_one α ξ)

private lemma exists_ratio_bounds {T : Type*} (p q : T → ℝ)
    (hp : ∀ t, 0 < p t) (hq : ∀ t, 0 < q t)
    (hfin : { t : T | p t ≠ q t }.Finite) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t, a * p t ≤ q t ∧ q t ≤ b * p t := by
  classical
  let D : Set T := { t : T | p t ≠ q t }
  let R : Set ℝ := insert 1 ((fun t => q t / p t) '' D)
  have hRfin : R.Finite := (hfin.image _).insert 1
  let Rf : Finset ℝ := hRfin.toFinset
  have hRne : Rf.Nonempty := ⟨1, hRfin.mem_toFinset.mpr (Set.mem_insert 1 _)⟩
  have hRpos : ∀ r ∈ Rf, 0 < r := by
    intro r hr
    rw [hRfin.mem_toFinset] at hr
    rcases hr with rfl | ⟨t, _, rfl⟩
    · exact zero_lt_one
    · exact div_pos (hq t) (hp t)
  let a := Rf.min' hRne
  let b := Rf.max' hRne
  have ha : 0 < a := hRpos a (Finset.min'_mem Rf hRne)
  have hb : 0 < b := hRpos b (Finset.max'_mem Rf hRne)
  refine ⟨a, b, ha, hb, fun t => ?_⟩
  have hmem : q t / p t ∈ Rf := by
    rw [hRfin.mem_toFinset]
    by_cases ht : p t = q t
    · left
      rw [ht, div_self (ne_of_gt (hq t))]
    · right
      exact ⟨t, ht, rfl⟩
  have hle1 : a ≤ q t / p t := Finset.min'_le Rf _ hmem
  have hle2 : q t / p t ≤ b := Finset.le_max' Rf _ hmem
  exact ⟨(le_div_iff₀ (hp t)).mp hle1, (div_le_iff₀ (hp t)).mp hle2⟩

private noncomputable def inStage (α : IIdx) (f : IIdx → ℝ) : Prop :=
  (∀ ξ, α ≤ ξ → f ξ = 0) ∧
  BddAbove (Set.range fun ξ : { ξ : IIdx // ξ < α } => wt α ξ * |f ξ.1|)

private lemma inStage_mono {α β : IIdx} (h : α ≤ β) {f : IIdx → ℝ} (hf : inStage α f) :
    inStage β f := by
  refine ⟨fun ξ hξ => hf.1 ξ (h.trans hξ), ?_⟩
  have hfin : { ξ : { ξ : IIdx // ξ < α } |
      wt α ξ ≠ wt β ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ }.Finite := by
    have hsub : { ξ : { ξ : IIdx // ξ < α } |
        wt α ξ ≠ wt β ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ } ⊆
        { ξ : { ξ : IIdx // ξ < α } | eFun β ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ ≠ eFun α ξ } := by
      intro ξ hne heq
      apply hne
      dsimp [wt]
      rw [heq]
    exact (eFun_coh h).subset hsub
  obtain ⟨a, b, _, hb, hab⟩ := exists_ratio_bounds
    (fun ξ : { ξ : IIdx // ξ < α } => wt α ξ)
    (fun ξ : { ξ : IIdx // ξ < α } => wt β ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩)
    (fun ξ => wt_pos α ξ)
    (fun ξ => wt_pos β _)
    hfin
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨max 0 (b * C), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  by_cases hξ : ξ.1 < α
  · have h1 : wt β ξ * |f ξ.1| ≤ b * (wt α ⟨ξ.1, hξ⟩ * |f ξ.1|) := by
      have hle := (hab ⟨ξ.1, hξ⟩).2
      calc wt β ξ * |f ξ.1| ≤ (b * wt α ⟨ξ.1, hξ⟩) * |f ξ.1| :=
            mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = b * (wt α ⟨ξ.1, hξ⟩ * |f ξ.1|) := mul_assoc _ _ _
    have h2 : wt α ⟨ξ.1, hξ⟩ * |f ξ.1| ≤ C := hC ⟨⟨ξ.1, hξ⟩, rfl⟩
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hb)) (le_max_right _ _))
  · have hf0 : f ξ.1 = 0 := hf.1 ξ.1 (le_of_not_gt hξ)
    simp [hf0]

private noncomputable def Vraw : Submodule ℝ (IIdx → ℝ) where
  carrier := { f : IIdx → ℝ | ∃ α : IIdx, inStage α f }
  zero_mem' := ⟨0, fun _ _ => rfl, ⟨0, by rintro _ ⟨ξ, rfl⟩; simp⟩⟩
  add_mem' := by
    rintro f g ⟨α, hf⟩ ⟨β, hg⟩
    refine ⟨max α β, ?_⟩
    have hf' := inStage_mono (le_max_left α β) hf
    have hg' := inStage_mono (le_max_right α β) hg
    refine ⟨fun ξ hξ => by simp [hf'.1 ξ hξ, hg'.1 ξ hξ], ?_⟩
    obtain ⟨Cf, hCf⟩ := hf'.2
    obtain ⟨Cg, hCg⟩ := hg'.2
    refine ⟨Cf + Cg, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    calc wt (max α β) ξ * |f ξ.1 + g ξ.1|
        ≤ wt (max α β) ξ * (|f ξ.1| + |g ξ.1|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (le_of_lt (wt_pos _ _))
      _ = wt (max α β) ξ * |f ξ.1| + wt (max α β) ξ * |g ξ.1| := mul_add _ _ _
      _ ≤ Cf + Cg := add_le_add (hCf ⟨ξ, rfl⟩) (hCg ⟨ξ, rfl⟩)
  smul_mem' := by
    rintro c f ⟨α, hf⟩
    refine ⟨α, fun ξ hξ => by simp [hf.1 ξ hξ], ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨|c| * C, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    calc wt α ξ * |c * f ξ.1|
        = |c| * (wt α ξ * |f ξ.1|) := by rw [abs_mul]; ring
      _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hC ⟨ξ, rfl⟩) (abs_nonneg c)

private abbrev VSp : Type 1 := ↥Vraw

private noncomputable def USub (α : IIdx) : Submodule ℝ VSp where
  carrier := { f : VSp | inStage α f.1 }
  zero_mem' := ⟨fun _ _ => rfl, ⟨0, by rintro _ ⟨ξ, rfl⟩; simp⟩⟩
  add_mem' := by
    rintro f g hf hg
    refine ⟨fun ξ hξ => by simp [hf.1 ξ hξ, hg.1 ξ hξ], ?_⟩
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    refine ⟨Cf + Cg, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    calc wt α ξ * |f.1 ξ.1 + g.1 ξ.1|
        ≤ wt α ξ * (|f.1 ξ.1| + |g.1 ξ.1|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (le_of_lt (wt_pos _ _))
      _ = wt α ξ * |f.1 ξ.1| + wt α ξ * |g.1 ξ.1| := mul_add _ _ _
      _ ≤ Cf + Cg := add_le_add (hCf ⟨ξ, rfl⟩) (hCg ⟨ξ, rfl⟩)
  smul_mem' := by
    rintro c f hf
    refine ⟨fun ξ hξ => by simp [hf.1 ξ hξ], ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨|c| * C, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    calc wt α ξ * |c * f.1 ξ.1|
        = |c| * (wt α ξ * |f.1 ξ.1|) := by rw [abs_mul]; ring
      _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hC ⟨ξ, rfl⟩) (abs_nonneg c)

private lemma hUSub_mono : Monotone USub :=
  fun _ _ h _ hf => inStage_mono h hf

private noncomputable def normVal (α : IIdx) (x : USub α) : ℝ :=
  sSup (insert 0 (Set.range fun ξ : { ξ : IIdx // ξ < α } => wt α ξ * |x.1.1 ξ.1|))

private lemma normVal_bdd (α : IIdx) (x : USub α) :
    BddAbove (insert 0 (Set.range fun ξ : { ξ : IIdx // ξ < α } => wt α ξ * |x.1.1 ξ.1|)) :=
  x.2.2.insert 0

private lemma normVal_nonneg (α : IIdx) (x : USub α) : 0 ≤ normVal α x :=
  le_csSup (normVal_bdd α x) (Set.mem_insert 0 _)

private lemma le_normVal (α : IIdx) (x : USub α) (ξ : { ξ : IIdx // ξ < α }) :
    wt α ξ * |x.1.1 ξ.1| ≤ normVal α x :=
  le_csSup (normVal_bdd α x) (Set.mem_insert_of_mem 0 (Set.mem_range_self ξ))

private lemma normVal_le (α : IIdx) (x : USub α) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ξ : { ξ : IIdx // ξ < α }, wt α ξ * |x.1.1 ξ.1| ≤ c) :
    normVal α x ≤ c := by
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro y (rfl | ⟨ξ, rfl⟩)
  · exact hc0
  · exact hc ξ

private noncomputable def stageNorm (α : IIdx) : StageNorm (USub α) where
  value := normVal α
  nonneg := normVal_nonneg α
  eq_zero := by
    intro x
    constructor
    · intro hx
      ext η
      by_cases hη : η < α
      · have hle : wt α ⟨η, hη⟩ * |x.1.1 η| ≤ 0 := hx ▸ le_normVal α x ⟨η, hη⟩
        have hpos : 0 < wt α ⟨η, hη⟩ := wt_pos α ⟨η, hη⟩
        have habs : |x.1.1 η| ≤ 0 := le_of_not_gt fun hgt => by nlinarith
        exact abs_nonpos_iff.mp habs
      · exact x.2.1 η (le_of_not_gt hη)
    · rintro rfl
      refine le_antisymm (normVal_le α 0 le_rfl (fun ξ => by simp)) (normVal_nonneg α 0)
  add_le := by
    intro x y
    refine normVal_le α (x + y) (add_nonneg (normVal_nonneg α x) (normVal_nonneg α y)) (fun ξ => ?_)
    calc wt α ξ * |(x + y).1.1 ξ.1|
        = wt α ξ * |x.1.1 ξ.1 + y.1.1 ξ.1| := rfl
      _ ≤ wt α ξ * (|x.1.1 ξ.1| + |y.1.1 ξ.1|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (le_of_lt (wt_pos α ξ))
      _ = wt α ξ * |x.1.1 ξ.1| + wt α ξ * |y.1.1 ξ.1| := mul_add _ _ _
      _ ≤ normVal α x + normVal α y := add_le_add (le_normVal α x ξ) (le_normVal α y ξ)
  smul := by
    intro a x
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, abs_zero, zero_mul]
      exact le_antisymm (normVal_le α 0 le_rfl (fun ξ => by simp)) (normVal_nonneg α 0)
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      refine le_antisymm ?_ ?_
      · refine normVal_le α (a • x) (mul_nonneg (abs_nonneg a) (normVal_nonneg α x)) (fun ξ => ?_)
        calc wt α ξ * |(a • x).1.1 ξ.1|
            = |a| * (wt α ξ * |x.1.1 ξ.1|) := by
              change wt α ξ * |a * x.1.1 ξ.1| = _
              rw [abs_mul]; ring
          _ ≤ |a| * normVal α x := mul_le_mul_of_nonneg_left (le_normVal α x ξ) (abs_nonneg a)
      · rw [← le_div_iff₀' ha_pos]
        refine normVal_le α x (div_nonneg (normVal_nonneg α (a • x)) (le_of_lt ha_pos)) (fun ξ => ?_)
        rw [le_div_iff₀' ha_pos]
        calc |a| * (wt α ξ * |x.1.1 ξ.1|)
            = wt α ξ * |(a • x).1.1 ξ.1| := by
              change _ = wt α ξ * |a * x.1.1 ξ.1|
              rw [abs_mul]; ring
          _ ≤ normVal α (a • x) := le_normVal α (a • x) ξ

private lemma stageNorm_complete (α : IIdx) : (stageNorm α).complete := by
  intro u hu
  have hcauchy : ∀ ξ : IIdx, CauchySeq (fun n => (u n).1.1 ξ) := by
    intro ξ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    by_cases hξ : ξ < α
    · have h1 : |(u m).1.1 ξ - (u n).1.1 ξ| ≤ wt α ⟨ξ, hξ⟩ * |(u m - u n).1.1 ξ| := by
        change |(u m).1.1 ξ - (u n).1.1 ξ| ≤ wt α ⟨ξ, hξ⟩ * |(u m).1.1 ξ - (u n).1.1 ξ|
        exact le_mul_of_one_le_left (abs_nonneg _) (wt_ge_one α ⟨ξ, hξ⟩)
      exact lt_of_le_of_lt (h1.trans (le_normVal α (u m - u n) ⟨ξ, hξ⟩)) (hN m n hm hn)
    · have h0m : (u m).1.1 ξ = 0 := (u m).2.1 ξ (le_of_not_gt hξ)
      have h0n : (u n).1.1 ξ = 0 := (u n).2.1 ξ (le_of_not_gt hξ)
      simpa [h0m, h0n] using hε
  have hlim_ex : ∀ ξ : IIdx, ∃ L : ℝ, Tendsto (fun n => (u n).1.1 ξ) atTop (𝓝 L) :=
    fun ξ => cauchySeq_tendsto_of_complete (hcauchy ξ)
  let xRaw : IIdx → ℝ := fun ξ => Classical.choose (hlim_ex ξ)
  have hxLim : ∀ ξ : IIdx, Tendsto (fun n => (u n).1.1 ξ) atTop (𝓝 (xRaw ξ)) :=
    fun ξ => Classical.choose_spec (hlim_ex ξ)
  have hxZero : ∀ ξ, α ≤ ξ → xRaw ξ = 0 := by
    intro ξ hξ
    have hconst : (fun n => (u n).1.1 ξ) = fun _ => (0 : ℝ) := by
      ext n
      exact (u n).2.1 ξ hξ
    have ht0 : Tendsto (fun n => (u n).1.1 ξ) atTop (𝓝 0) := by
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hxLim ξ) ht0
  have hxBdd : BddAbove (Set.range fun ξ : { ξ : IIdx // ξ < α } => wt α ξ * |xRaw ξ.1|) := by
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    refine ⟨normVal α (u N) + 1, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    have hdiff_le : wt α ξ * |xRaw ξ.1 - (u N).1.1 ξ.1| ≤ 1 := by
      have htend : Tendsto (fun m => wt α ξ * |(u m).1.1 ξ.1 - (u N).1.1 ξ.1|) atTop
          (𝓝 (wt α ξ * |xRaw ξ.1 - (u N).1.1 ξ.1|)) :=
        ((hxLim ξ.1).sub tendsto_const_nhds).abs.const_mul (wt α ξ)
      refine le_of_tendsto htend ?_
      rw [eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      exact le_trans (le_normVal α (u m - u N) ξ) (le_of_lt (hN m N hm le_rfl))
    have htri : |xRaw ξ.1| ≤ |xRaw ξ.1 - (u N).1.1 ξ.1| + |(u N).1.1 ξ.1| := by
      simpa using abs_add_le (xRaw ξ.1 - (u N).1.1 ξ.1) ((u N).1.1 ξ.1)
    calc wt α ξ * |xRaw ξ.1|
        ≤ wt α ξ * (|xRaw ξ.1 - (u N).1.1 ξ.1| + |(u N).1.1 ξ.1|) :=
          mul_le_mul_of_nonneg_left htri (le_of_lt (wt_pos α ξ))
      _ = wt α ξ * |xRaw ξ.1 - (u N).1.1 ξ.1| + wt α ξ * |(u N).1.1 ξ.1| := mul_add _ _ _
      _ ≤ 1 + normVal α (u N) := add_le_add hdiff_le (le_normVal α (u N) ξ)
      _ = normVal α (u N) + 1 := add_comm _ _
  have hxStage : inStage α xRaw := ⟨hxZero, hxBdd⟩
  let x : USub α := ⟨⟨xRaw, α, hxStage⟩, hxStage⟩
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hle : normVal α (u n - x) ≤ ε / 2 := by
    refine normVal_le α (u n - x) (le_of_lt (half_pos hε)) (fun ξ => ?_)
    have htend : Tendsto (fun m => wt α ξ * |(u n).1.1 ξ.1 - (u m).1.1 ξ.1|) atTop
        (𝓝 (wt α ξ * |(u n).1.1 ξ.1 - xRaw ξ.1|)) :=
      (tendsto_const_nhds.sub (hxLim ξ.1)).abs.const_mul (wt α ξ)
    refine le_of_tendsto htend ?_
    rw [eventually_atTop]
    refine ⟨N, fun m hm => ?_⟩
    exact le_trans (le_normVal α (u n - u m) ξ) (le_of_lt (hN n m hn hm))
  exact lt_of_le_of_lt hle (half_lt_self hε)

private lemma stageNorm_equiv (i j : IIdx) (hij : i ≤ j) :
    equivalentOn (stageNorm i).value
      (fun x => (stageNorm j).value (Submodule.inclusion (hUSub_mono hij) x)) := by
  have hfin : { ξ : { ξ : IIdx // ξ < i } |
      wt i ξ ≠ wt j ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩ }.Finite := by
    have hsub : { ξ : { ξ : IIdx // ξ < i } |
        wt i ξ ≠ wt j ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩ } ⊆
        { ξ : { ξ : IIdx // ξ < i } | eFun j ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩ ≠ eFun i ξ } := by
      intro ξ hne heq
      apply hne
      dsimp [wt]
      rw [heq]
    exact (eFun_coh hij).subset hsub
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ratio_bounds
    (fun ξ : { ξ : IIdx // ξ < i } => wt i ξ)
    (fun ξ : { ξ : IIdx // ξ < i } => wt j ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩)
    (fun ξ => wt_pos i ξ)
    (fun ξ => wt_pos j _)
    hfin
  refine ⟨a, b, ha, hb, fun x => ?_⟩
  constructor
  · rw [← le_div_iff₀' ha]
    refine normVal_le i x (div_nonneg (normVal_nonneg j _) (le_of_lt ha)) (fun ξ => ?_)
    rw [le_div_iff₀' ha]
    have h1 := (hab ξ).1
    calc a * (wt i ξ * |x.1.1 ξ.1|)
        = (a * wt i ξ) * |x.1.1 ξ.1| := by ring
      _ ≤ wt j ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩ * |x.1.1 ξ.1| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (stageNorm j).value (Submodule.inclusion (hUSub_mono hij) x) :=
          le_normVal j (Submodule.inclusion (hUSub_mono hij) x) ⟨ξ.1, lt_of_lt_of_le ξ.2 hij⟩
  · refine normVal_le j (Submodule.inclusion (hUSub_mono hij) x)
      (mul_nonneg (le_of_lt hb) (normVal_nonneg i x)) (fun ξ => ?_)
    by_cases hξ : ξ.1 < i
    · have h2 := (hab ⟨ξ.1, hξ⟩).2
      calc wt j ξ * |(Submodule.inclusion (hUSub_mono hij) x).1.1 ξ.1|
          = wt j ξ * |x.1.1 ξ.1| := rfl
        _ ≤ (b * wt i ⟨ξ.1, hξ⟩) * |x.1.1 ξ.1| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = b * (wt i ⟨ξ.1, hξ⟩ * |x.1.1 ξ.1|) := by ring
        _ ≤ b * (stageNorm i).value x :=
            mul_le_mul_of_nonneg_left (le_normVal i x ⟨ξ.1, hξ⟩) (le_of_lt hb)
    · have hx0 : x.1.1 ξ.1 = 0 := x.2.1 ξ.1 (le_of_not_gt hξ)
      change wt j ξ * |x.1.1 ξ.1| ≤ b * (stageNorm i).value x
      rw [hx0, abs_zero, mul_zero]
      exact mul_nonneg (le_of_lt hb) (normVal_nonneg i x)

/-! ## Part 4: Impossibility of compatible equivalent renorming -/

private noncomputable def basisRaw (ξ : IIdx) : IIdx → ℝ :=
  fun η => if η = ξ then 1 else 0

private lemma basis_inStage {ξ α : IIdx} (h : ξ < α) : inStage α (basisRaw ξ) := by
  refine ⟨fun η hη => ?_, ?_⟩
  · dsimp [basisRaw]
    exact if_neg (ne_of_gt (lt_of_lt_of_le h hη))
  · refine ⟨wt α ⟨ξ, h⟩, ?_⟩
    rintro _ ⟨η, rfl⟩
    dsimp [basisRaw]
    split_ifs with hη
    · have heq : η = ⟨ξ, h⟩ := Subtype.ext hη
      subst heq
      simp
    · simp [le_of_lt (wt_pos α ⟨ξ, h⟩)]

private noncomputable def basisIn (ξ α : IIdx) (h : ξ < α) : USub α :=
  ⟨⟨basisRaw ξ, α, basis_inStage h⟩, basis_inStage h⟩

private lemma stageNorm_basisIn {ξ α : IIdx} (h : ξ < α) :
    (stageNorm α).value (basisIn ξ α h) = wt α ⟨ξ, h⟩ := by
  refine le_antisymm ?_ ?_
  · refine normVal_le α (basisIn ξ α h) (le_of_lt (wt_pos α ⟨ξ, h⟩)) (fun η => ?_)
    change wt α η * |basisRaw ξ η.1| ≤ wt α ⟨ξ, h⟩
    dsimp [basisRaw]
    split_ifs with hη
    · have heq : η = ⟨ξ, h⟩ := Subtype.ext hη
      subst heq
      simp
    · simp [le_of_lt (wt_pos α ⟨ξ, h⟩)]
  · calc wt α ⟨ξ, h⟩ = wt α ⟨ξ, h⟩ * |(basisIn ξ α h).1.1 ξ| := by
          simp [basisIn, basisRaw]
      _ ≤ (stageNorm α).value (basisIn ξ α h) := le_normVal α (basisIn ξ α h) ⟨ξ, h⟩

private lemma no_renorming :
    ¬ ∃ newNorms : ∀ i, StageNorm (USub i),
      (∀ i, equivalentOn (stageNorm i).value (newNorms i).value) ∧
      ∀ i j (hij : i ≤ j) (x : USub i),
        (newNorms j).value (Submodule.inclusion (hUSub_mono hij) x) = (newNorms i).value x := by
  rintro ⟨newNorms, heq, hiso⟩
  let succIdx : IIdx → IIdx := fun ξ => Classical.choose (exists_gt_IIdx ξ)
  have hsuccIdx : ∀ ξ : IIdx, ξ < succIdx ξ := fun ξ => Classical.choose_spec (exists_gt_IIdx ξ)
  let wStar : IIdx → ℝ := fun ξ => (newNorms (succIdx ξ)).value (basisIn ξ (succIdx ξ) (hsuccIdx ξ))
  have hwStar_eq : ∀ (ξ α : IIdx) (h : ξ < α),
      (newNorms α).value (basisIn ξ α h) = wStar ξ := by
    intro ξ α h
    let γ := max α (succIdx ξ)
    have h1 : (newNorms γ).value (Submodule.inclusion (hUSub_mono (le_max_left α (succIdx ξ)))
        (basisIn ξ α h)) = (newNorms α).value (basisIn ξ α h) :=
      hiso α γ (le_max_left _ _) (basisIn ξ α h)
    have h2 : (newNorms γ).value (Submodule.inclusion (hUSub_mono (le_max_right α (succIdx ξ)))
        (basisIn ξ (succIdx ξ) (hsuccIdx ξ))) = wStar ξ :=
      hiso (succIdx ξ) γ (le_max_right _ _) (basisIn ξ (succIdx ξ) (hsuccIdx ξ))
    have hsub : Submodule.inclusion (hUSub_mono (le_max_left α (succIdx ξ))) (basisIn ξ α h) =
        Submodule.inclusion (hUSub_mono (le_max_right α (succIdx ξ)))
          (basisIn ξ (succIdx ξ) (hsuccIdx ξ)) := by
      ext η
      rfl
    rw [← h1, hsub, h2]
  let aOf : IIdx → ℝ := fun α => Classical.choose (heq α)
  have haOf_ex : ∀ α : IIdx, ∃ b : ℝ, 0 < aOf α ∧ 0 < b ∧
      ∀ x : USub α, aOf α * (stageNorm α).value x ≤ (newNorms α).value x ∧
        (newNorms α).value x ≤ b * (stageNorm α).value x :=
    fun α => Classical.choose_spec (heq α)
  have haOf_pos : ∀ α : IIdx, 0 < aOf α := fun α => (Classical.choose_spec (haOf_ex α)).1
  have haOf_le : ∀ (α : IIdx) (x : USub α), aOf α * (stageNorm α).value x ≤ (newNorms α).value x :=
    fun α x => ((Classical.choose_spec (haOf_ex α)).2.2 x).1
  let S : ℕ → Set IIdx := fun M => { α : IIdx | (1 : ℝ) / ((M : ℝ) + 1) ≤ aOf α }
  have hSuniv : (⋃ M : ℕ, S M) = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (haOf_pos α)
    exact ⟨M, le_of_lt hM⟩
  have hS_uncountable : ∃ M : ℕ, ¬ (S M).Countable := by
    by_contra hAll
    push Not at hAll
    have huniv : (Set.univ : Set IIdx).Countable := by
      rw [← hSuniv]
      exact Set.countable_iUnion hAll
    exact uncountable_IIdx.not_countable (Set.countable_univ_iff.mp huniv)
  obtain ⟨M, hSM⟩ := hS_uncountable
  let A : ℕ → Set IIdx := fun N => { ξ : IIdx | wStar ξ ≤ (N : ℝ) }
  have hAuniv : (⋃ N : ℕ, A N) = Set.univ := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A]
    obtain ⟨N, hN⟩ := exists_nat_ge (wStar ξ)
    exact ⟨N, hN⟩
  have hA_uncountable : ∃ N : ℕ, ¬ (A N).Countable := by
    by_contra hAll
    push Not at hAll
    have huniv : (Set.univ : Set IIdx).Countable := by
      rw [← hAuniv]
      exact Set.countable_iUnion hAll
    exact uncountable_IIdx.not_countable (Set.countable_univ_iff.mp huniv)
  obtain ⟨N, hAN⟩ := hA_uncountable
  have hAN_inf : (A N).Infinite := fun hfin => hAN hfin.countable
  obtain ⟨F, hFA, hFcard⟩ := hAN_inf.exists_subset_card_eq ((M + 1) * N + 1)
  let bad : Set IIdx := ⋃ ξ ∈ F, { α : IIdx | α ≤ ξ }
  have hbad : bad.Countable := by
    refine F.countable_toSet.biUnion fun ξ _ => ?_
    have : Countable { α : IIdx // α ≤ ξ } := countable_Iic_IIdx ξ
    exact Set.countable_coe_iff.mpr this
  have hdiff : (S M \ bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hSM (hbad.mono hempty)
  obtain ⟨α, hαS, hαbad⟩ := hdiff
  have hF_lt : ∀ ξ ∈ F, ξ < α := by
    intro ξ hξ
    by_contra hle
    exact hαbad (Set.mem_biUnion hξ (le_of_not_gt hle))
  have hmap : ∀ ξ (hξ : ξ ∈ F), eFun α ⟨ξ, hF_lt ξ hξ⟩ ∈ Finset.range ((M + 1) * N) := by
    intro ξ hξ
    have hlt := hF_lt ξ hξ
    have hw_le : aOf α * wt α ⟨ξ, hlt⟩ ≤ wStar ξ := by
      rw [← stageNorm_basisIn hlt, ← hwStar_eq ξ α hlt]
      exact haOf_le α (basisIn ξ α hlt)
    have h1 : (1 : ℝ) / ((M : ℝ) + 1) ≤ aOf α := hαS
    have h2 : wStar ξ ≤ (N : ℝ) := hFA hξ
    have h3 : ((eFun α ⟨ξ, hlt⟩ : ℝ) + 1) / ((M : ℝ) + 1) ≤ (N : ℝ) := by
      have hpos : 0 < wt α ⟨ξ, hlt⟩ := wt_pos α ⟨ξ, hlt⟩
      calc ((eFun α ⟨ξ, hlt⟩ : ℝ) + 1) / ((M : ℝ) + 1)
          = ((1 : ℝ) / ((M : ℝ) + 1)) * wt α ⟨ξ, hlt⟩ := by dsimp [wt]; ring
        _ ≤ aOf α * wt α ⟨ξ, hlt⟩ := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ ≤ wStar ξ := hw_le
        _ ≤ (N : ℝ) := h2
    have h4 : (eFun α ⟨ξ, hlt⟩ : ℝ) + 1 ≤ ((M : ℝ) + 1) * (N : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have h3' := (div_le_iff₀ hMpos).mp h3
      linarith
    have hnat : eFun α ⟨ξ, hlt⟩ + 1 ≤ (M + 1) * N := by
      exact_mod_cast h4
    rw [Finset.mem_range]
    omega
  have hinjF : Set.InjOn (fun ξ => if h : ξ < α then eFun α ⟨ξ, h⟩ else 0) F := by
    intro x hx y hy hxy
    have hx' := hF_lt x hx
    have hy' := hF_lt y hy
    dsimp only at hxy
    rw [dif_pos hx', dif_pos hy'] at hxy
    exact congrArg (fun z : { ξ : IIdx // ξ < α } => z.1) (eFun_inj α hxy)
  have hle_card : F.card ≤ (Finset.range ((M + 1) * N)).card := by
    refine Finset.card_le_card_of_injOn (fun ξ => if h : ξ < α then eFun α ⟨ξ, h⟩ else 0) ?_ hinjF
    intro ξ hξ
    rw [Finset.mem_coe]
    dsimp only
    rw [dif_pos (hF_lt ξ hξ)]
    exact hmap ξ hξ
  rw [Finset.card_range, hFcard] at hle_card
  omega

end OMA.P_mo_436689

open OMA.P_mo_436689

theorem OMA.solution : type_of% @OMA.S_mo_436689.main := by
  refine ⟨VSp, inferInstance, inferInstance, IIdx, inferInstance, USub, hUSub_mono, ?_, ?_⟩
  · intro x
    exact x.2
  · refine ⟨stageNorm, stageNorm_complete, stageNorm_equiv, no_renorming⟩
