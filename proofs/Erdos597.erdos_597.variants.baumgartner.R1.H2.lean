import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

/-!
# Proof of Erdos597.erdos_597.variants.baumgartner.R1.H2

Characterization of subsets of `ω_1 ×ₗ ω_1` containing an order-isomorphic copy of `ℕ ×ₗ ω_1`
as those with infinitely many uncountable row slices.
-/

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H2: hypothesis H2 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @illya-naumov
-- H2 := let W := (ω_ 1 : Ordinal.{0}).ToType   ∀ S : Set (W ×ₗ W),     (∃ f : (ℕ ×ₗ W) ↪o (W ×ₗ W), ∀ z, f z ∈ S) ↔     {a : W | ¬ {b : W | toLex (a,b) ∈ S}.Countable}.Infinite

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

private lemma W_uncountable : ¬ Countable (ω_ 1 : Ordinal.{0}).ToType := by
  intro h
  have h1 : #(ω_ 1 : Ordinal.{0}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr h
  rw [Cardinal.mk_toType, Ordinal.card_omega] at h1
  exact not_lt_of_ge h1 (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)

private lemma W_nonempty : Nonempty (ω_ 1 : Ordinal.{0}).ToType := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact W_uncountable inferInstance

private lemma Iio_countable (b : (ω_ 1 : Ordinal.{0}).ToType) : (Iio b).Countable := by
  have hlt : typeLT ↑(Iio b) < typeLT (ω_ 1 : Ordinal.{0}).ToType := by
    rw [Ordinal.type_lt_iff]
    refine ⟨⟨Subtype.relEmbedding (· < ·) _, b, ?_⟩⟩
    intro x
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy, fun hy => ⟨⟨x, hy⟩, rfl⟩⟩
  rw [Ordinal.type_toType] at hlt
  have hlt' : typeLT ↑(Iio b) < (ℵ_ 1 : Cardinal.{0}).ord := by
    rwa [Cardinal.ord_aleph]
  rw [Cardinal.lt_ord, Ordinal.card_type, Cardinal.lt_aleph_one_iff,
    Cardinal.le_aleph0_iff_set_countable] at hlt'
  exact hlt'

private lemma Iic_countable (b : (ω_ 1 : Ordinal.{0}).ToType) : (Iic b).Countable := by
  have h : Iic b = insert b (Iio b) := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  rw [h]
  exact (Iio_countable b).insert b

private lemma countable_of_injOn {α β : Type} {s : Set α} {t : Set β}
    (f : α → β) (hinj : s.InjOn f) (hmem : ∀ x ∈ s, f x ∈ t) (ht : t.Countable) :
    s.Countable := by
  have : Countable ↑t := ht
  have hfinj : Injective (fun x : s => (⟨f x.1, hmem x.1 x.2⟩ : t)) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact Subtype.ext (hinj hx hy (congrArg Subtype.val hxy))
  exact hfinj.countable.to_set

private lemma lex_fst_le_of_lt {α β : Type} [LinearOrder α] [Preorder β]
    {u v : α ×ₗ β} (h : u < v) : (ofLex u).1 ≤ (ofLex v).1 := by
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

private lemma lex_snd_lt_of_lt_of_eq {α β : Type} [Preorder α] [Preorder β]
    {u v : α ×ₗ β} (h : u < v) (heq : (ofLex u).1 = (ofLex v).1) :
    (ofLex u).2 < (ofLex v).2 := by
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨_, h2⟩
  · exact False.elim ((ne_of_lt h1) heq)
  · exact h2

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 := by
  classical
  intro S
  constructor
  · rintro ⟨f, hfS⟩
    obtain ⟨w0⟩ := W_nonempty
    let F : ℕ → (ω_ 1 : Ordinal.{0}).ToType → Set (ω_ 1 : Ordinal.{0}).ToType :=
      fun n a => {x | (ofLex (f (toLex (n, x)))).1 = a}
    have hex : ∀ n : ℕ, ∃ a, ¬ (F n a).Countable := by
      intro n
      let u := (ofLex (f (toLex (n + 1, w0)))).1
      by_contra! hsmall
      have hsub : (univ : Set (ω_ 1 : Ordinal.{0}).ToType) ⊆ ⋃ a ∈ Iic u, F n a := by
        intro x _
        have hlt : toLex (n, x) < toLex (n + 1, w0) :=
          Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self n))
        have hle : (ofLex (f (toLex (n, x)))).1 ≤ u :=
          lex_fst_le_of_lt (f.strictMono hlt)
        exact mem_biUnion hle rfl
      have hcnt : (univ : Set (ω_ 1 : Ordinal.{0}).ToType).Countable :=
        ((Iic_countable u).biUnion (fun a _ => hsmall a)).mono hsub
      exact W_uncountable (Set.countable_univ_iff.mp hcnt)
    choose a ha using hex
    have hmem : ∀ n, ¬ {b | toLex (a n, b) ∈ S}.Countable := by
      intro n hcnt
      apply ha n
      refine countable_of_injOn (fun x => (ofLex (f (toLex (n, x)))).2) ?_ ?_ hcnt
      · intro x hx y hy hxy
        have hfst : (ofLex (f (toLex (n, x)))).1 = (ofLex (f (toLex (n, y)))).1 :=
          hx.trans hy.symm
        have heq : f (toLex (n, x)) = f (toLex (n, y)) :=
          ofLex.injective (Prod.ext hfst hxy)
        exact congrArg Prod.snd (toLex.injective (f.injective heq))
      · intro x hx
        change toLex (a n, (ofLex (f (toLex (n, x)))).2) ∈ S
        have hpair : toLex (a n, (ofLex (f (toLex (n, x)))).2) = f (toLex (n, x)) := by
          apply ofLex.injective
          ext
          · exact hx.symm
          · rfl
        rw [hpair]
        exact hfS (toLex (n, x))
    have hlt_false : ∀ {n m : ℕ}, n < m → a n = a m → False := by
      intro n m hlt hnm
      have hne_F : (F m (a m)).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        exact ha m (by rw [hempty]; exact countable_empty)
      obtain ⟨y, hy⟩ := hne_F
      let bound := (ofLex (f (toLex (m, y)))).2
      apply ha n
      refine countable_of_injOn (fun x => (ofLex (f (toLex (n, x)))).2) ?_ ?_ (Iio_countable bound)
      · intro x hx z hz hxz
        have hfst : (ofLex (f (toLex (n, x)))).1 = (ofLex (f (toLex (n, z)))).1 :=
          hx.trans hz.symm
        have heq : f (toLex (n, x)) = f (toLex (n, z)) :=
          ofLex.injective (Prod.ext hfst hxz)
        exact congrArg Prod.snd (toLex.injective (f.injective heq))
      · intro x hx
        have hlt1 : toLex (n, x) < toLex (m, y) := Prod.Lex.lt_iff.mpr (Or.inl hlt)
        have hlt2 : f (toLex (n, x)) < f (toLex (m, y)) := f.strictMono hlt1
        have hfst : (ofLex (f (toLex (n, x)))).1 = (ofLex (f (toLex (m, y)))).1 :=
          hx.trans (hnm.trans hy.symm)
        exact lex_snd_lt_of_lt_of_eq hlt2 hfst
    have hinj : Injective a := by
      intro n m hnm
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exact False.elim (hlt_false hlt hnm)
      · rfl
      · exact False.elim (hlt_false hgt hnm.symm)
    exact Set.infinite_of_injective_forall_mem hinj hmem
  · intro hA
    let A := {a : (ω_ 1 : Ordinal.{0}).ToType | ¬ {b | toLex (a, b) ∈ S}.Countable}
    have hω : ω ≤ typeLT ↑A := by
      by_contra! hlt
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
      have hcard : #↑A < ℵ₀ := by
        rw [← Ordinal.card_type ((· < ·) : ↑A → ↑A → Prop)]
        change (typeLT ↑A).card < ℵ₀
        rw [hn, Ordinal.card_nat]
        exact Cardinal.natCast_lt_aleph0
      exact hA (Cardinal.lt_aleph0_iff_set_finite.mp hcard)
    have hle_nat : typeLT ℕ ≤ typeLT ↑A := by
      rwa [Ordinal.type_nat_lt]
    obtain ⟨segA⟩ := Ordinal.type_le_iff.mp hle_nat
    let g : ℕ ↪o (ω_ 1 : Ordinal.{0}).ToType :=
      OrderEmbedding.ofStrictMono (fun n => (segA n).1)
        (fun _ _ h => segA.toRelEmbedding.map_rel_iff.mpr h)
    have hg_mem : ∀ n, g n ∈ A := fun n => (segA n).2
    have hB_le : ∀ n, typeLT (ω_ 1 : Ordinal.{0}).ToType ≤ typeLT ↑{b | toLex (g n, b) ∈ S} := by
      intro n
      rw [Ordinal.type_toType]
      by_contra! hlt
      have hlt' : typeLT ↑{b | toLex (g n, b) ∈ S} < (ℵ_ 1 : Cardinal.{0}).ord := by
        rwa [Cardinal.ord_aleph]
      rw [Cardinal.lt_ord, Ordinal.card_type, Cardinal.lt_aleph_one_iff,
        Cardinal.le_aleph0_iff_set_countable] at hlt'
      exact hg_mem n hlt'
    have hsegB : ∀ n, Nonempty (InitialSeg ((· < ·) : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop)
        ((· < ·) : ↑{b | toLex (g n, b) ∈ S} → _ → Prop)) :=
      fun n => Ordinal.type_le_iff.mp (hB_le n)
    let segB : ∀ n, InitialSeg ((· < ·) : (ω_ 1 : Ordinal.{0}).ToType → _ → Prop)
        ((· < ·) : ↑{b | toLex (g n, b) ∈ S} → _ → Prop) :=
      fun n => Classical.choice (hsegB n)
    let h : ℕ → (ω_ 1 : Ordinal.{0}).ToType ↪o (ω_ 1 : Ordinal.{0}).ToType :=
      fun n => OrderEmbedding.ofStrictMono (fun x => (segB n x).1)
        (fun _ _ hlt => (segB n).toRelEmbedding.map_rel_iff.mpr hlt)
    let fFun : ℕ ×ₗ (ω_ 1 : Ordinal.{0}).ToType →
        (ω_ 1 : Ordinal.{0}).ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType :=
      fun z => toLex (g (ofLex z).1, h (ofLex z).1 (ofLex z).2)
    have hf_mono : StrictMono fFun := by
      intro z₁ z₂ hz
      rcases Prod.Lex.lt_iff.mp hz with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl (g.strictMono h1))
      · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg g h1, ?_⟩)
        change h (ofLex z₁).1 (ofLex z₁).2 < h (ofLex z₂).1 (ofLex z₂).2
        rw [← h1]
        exact (h (ofLex z₁).1).strictMono h2
    refine ⟨OrderEmbedding.ofStrictMono fFun hf_mono, fun z => ?_⟩
    exact (segB (ofLex z).1 (ofLex z).2).2
