import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

open Finset
open scoped BigOperators

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

section listColor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {p : ℕ} (hp : 0 < p) (lists : V → Finset (Fin p))

include hp in
private theorem listColor (S : Finset V)
    (hsmall : ∀ U ⊆ S, U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card < (lists v).card) :
    ∃ c : V → Fin p, (∀ v ∈ S, c v ∈ lists v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  revert hsmall
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsmall
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvsmall⟩ := hsmall S Subset.rfl hS
      let R := S.erase v
      have hRS : R ⊆ S := erase_subset _ _
      obtain ⟨c, hc, hproper⟩ := ih R (erase_ssubset hv)
        (fun U hU hne => hsmall U (hU.trans hRS) hne)
      let used := (R.filter (G.Adj v)).image c
      have hused : used.card < (lists v).card :=
        (card_image_le.trans (card_le_card (filter_subset_filter _ hRS))).trans_lt hvsmall
      obtain ⟨a, ha, haven⟩ := exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = v then a else c w, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, ha]
        · simpa [hwv] using hc w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          have hyR : y ∈ R := mem_erase.mpr ⟨hyv, hy⟩
          have hax : a ≠ c y := fun h => haven (mem_image.mpr
            ⟨y, mem_filter.mpr ⟨hyR, hxy⟩, h.symm⟩)
          simpa [hyv] using hax
        · subst y
          have hxR : x ∈ R := mem_erase.mpr ⟨hxv, hx⟩
          have hax : c x ≠ a := fun h => haven (mem_image.mpr
            ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩, h⟩)
          simpa [hxv] using hax
        · simpa [hxv, hyv] using hproper x (mem_erase.mpr ⟨hxv, hx⟩)
            y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨fun _ => ⟨0, hp⟩, by simp, by simp⟩

end listColor

section oriented

variable {V : Type*} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)

private def out (A : V → V → Prop) [DecidableRel A] (S : Finset V) (v : V) : Finset V :=
  S.filter (A v)

omit [Fintype V] in
include orient in
private theorem sum_degrees (S : Finset V) :
    ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
      2 * ∑ v ∈ S, (out A S v).card := by
  have hlocal (v : V) :
      (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
        (out A S v).card + (S.filter fun w => A w v).card := by
    have hEq : S.filter (fun w => (SimpleGraph.fromRel A).Adj v w) =
        out A S v ∪ S.filter (fun w => A w v) := by
      ext w
      simp only [out, mem_filter, mem_union, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hw, -, h⟩
        exact h.elim (fun h => Or.inl ⟨hw,h⟩) (fun h => Or.inr ⟨hw,h⟩)
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · exact ⟨hw, fun e => (orient v w h) (e ▸ h), Or.inl h⟩
        · exact ⟨hw, fun e => (orient w v h) (e ▸ h), Or.inr h⟩
    rw [hEq, card_union_of_disjoint]
    refine disjoint_left.mpr (fun w h₁ h₂ => ?_)
    exact orient v w (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  simp_rw [hlocal]
  rw [sum_add_distrib, two_mul]
  congr 1
  classical
  simp only [out, card_filter]
  exact sum_comm.trans (by rfl)

private def HasBistar (A : V → V → Prop) (r s : ℕ) : Prop :=
    ∃ u v : V, u ≠ v ∧ A u v ∧ ∃ X Y : Finset V,
      X.card = r ∧ Y.card = s ∧ Disjoint X Y ∧
      (∀ x ∈ X, x ≠ u ∧ x ≠ v ∧ A u x) ∧
      (∀ y ∈ Y, y ≠ u ∧ y ≠ v ∧ A v y)

include orient in
private theorem bistar_of_capacity {r s : ℕ} {u v : V} (huv : A u v)
    (hL : r ≤ ((out A univ u).erase v).card)
    (hR : s ≤ (out A univ v).card)
    (hUnion : r + s ≤ (((out A univ u).erase v) ∪ out A univ v).card) :
    HasBistar A r s := by
  let L := (out A univ u).erase v
  let R := out A univ v
  change r ≤ L.card at hL
  change s ≤ R.card at hR
  change r + s ≤ (L ∪ R).card at hUnion
  have hchoose : ∃ X ⊆ L, X.card = r ∧ s ≤ (R \ X).card := by
    by_cases hdis : r ≤ (L \ R).card
    · obtain ⟨X, hX, hc⟩ := exists_subset_card_eq hdis
      refine ⟨X, hX.trans sdiff_subset, hc, ?_⟩
      have hRsub : R ⊆ R \ X := by
        intro x hx
        exact mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp (hX h)).2 hx⟩
      exact hR.trans (card_le_card hRsub)
    · have ht : r - (L \ R).card ≤ (L ∩ R).card := by
        have h := card_sdiff_add_card_inter L R
        omega
      obtain ⟨W, hW, hc⟩ := exists_subset_card_eq ht
      have hdisjoint : Disjoint (L \ R) W := disjoint_left.mpr
        (fun x hx hxW => (mem_sdiff.mp hx).2 (mem_inter.mp (hW hxW)).2)
      have hWsub : W ⊆ R := fun _ hx => (mem_inter.mp (hW hx)).2
      refine ⟨(L \ R) ∪ W, union_subset sdiff_subset (fun _ hx => (mem_inter.mp (hW hx)).1),
        by rw [card_union_of_disjoint hdisjoint, hc]; omega, ?_⟩
      have he : R \ ((L \ R) ∪ W) = R \ W := by
        ext x
        simp
        grind
      rw [he, card_sdiff_of_subset hWsub, hc]
      have h := card_sdiff_add_card L R
      omega
  obtain ⟨X, hXL, hX, hXR⟩ := hchoose
  obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq hXR
  refine ⟨u,v,fun e => orient u v huv (e ▸ huv),huv,X,Y,hX,hc,disjoint_left.mpr (fun t ht hyt => (mem_sdiff.mp (hY hyt)).2 ht),?_,?_⟩
  · intro x hx
    obtain ⟨hxv, hx'⟩ := mem_erase.mp (hXL hx)
    have h := (mem_filter.mp hx').2
    exact ⟨fun e => orient x x (e ▸ h) (e ▸ h), hxv, h⟩
  · intro y hy
    have h := (mem_filter.mp (mem_sdiff.mp (hY hy)).1).2
    exact ⟨fun e => orient u v huv (e ▸ h), fun e => orient y y (e ▸ h) (e ▸ h), h⟩

include orient in
/-- An orientation with chromatic number at least twice the number of leaves
contains the outward double star with the specified nonempty leaf sets. -/
private theorem exists_outward_bistar (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hχ : ((2 * (r + s) : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel A).chromaticNumber) :
    HasBistar A r s := by
  classical
  by_contra havoid
  let d := r + s - 1
  let p := 2*d+1
  have hqd : r+s = d+1 := by dsimp [d]; omega
  have hd : 0 < d := by omega
  have hdp : p = 2*d+1 := rfl
  have hp : 0 < p := by omega
  let zero : Fin p := ⟨0, hp⟩
  let G := SimpleGraph.fromRel A
  let hi (v : V) := r+s ≤ (out A univ v).card
  let lo : Finset V := univ.filter (fun v => ¬ hi v)
  have hlo (v : V) (hv : v ∈ lo) : (out A univ v).card ≤ d := by
    have h : ¬ hi v := (mem_filter.mp hv).2
    dsimp [hi] at h
    omega
  have nhigh (u v : V) (hu : hi u) (hv : hi v) : ¬ A u v := by
    intro huv
    apply havoid
    apply bistar_of_capacity A orient huv
    · have hm : v ∈ out A univ u := mem_filter.mpr ⟨mem_univ v, huv⟩
      rw [card_erase_of_mem hm]
      dsimp [hi] at hu
      omega
    · exact (by omega : s ≤ r+s).trans hv
    · exact hv.trans (card_le_card subset_union_right)
  let touches (v : V) := ∃ w, hi w ∧ G.Adj v w
  let lists (v : V) : Finset (Fin p) := if touches v then univ.erase zero else univ
  have listLower (v : V) : 2*d ≤ (lists v).card := by
    unfold lists
    split <;> simp [card_erase_of_mem, hdp]
  have listFull (v : V) (h : ¬ touches v) : (lists v).card = p := by simp [lists, h]
  obtain ⟨colour, hlist, hproper⟩ := listColor G hp lists lo (by
    intro U hU hUn
    by_contra hbad
    push Not at hbad
    have hlow (v : V) (hv : v ∈ U) :
        2*d ≤ (U.filter (G.Adj v)).card := (listLower v).trans (hbad v hv)
    have hupper (v : V) (hv : v ∈ U) : (out A U v).card ≤ d :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hlo v (hU hv))
    have hcount := sum_degrees A orient U
    change ∑ v ∈ U, (U.filter (G.Adj v)).card =
      2 * ∑ v ∈ U, (out A U v).card at hcount
    have hdegSum : U.card * (2*d) ≤ ∑ v ∈ U, (U.filter (G.Adj v)).card := by
      simpa only [smul_eq_mul] using card_nsmul_le_sum _ _ _ hlow
    have houtSum : ∑ v ∈ U, (out A U v).card ≤ U.card * d := by
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum hupper : ∑ v ∈ U, (out A U v).card ≤ ∑ _v ∈ U, d)
    have hsumExact : ∑ v ∈ U, (out A U v).card = U.card*d := by nlinarith
    have houteq (v : V) (hv : v ∈ U) : (out A U v).card = d := by
      by_contra hne
      have hlt : (out A U v).card < d := Nat.lt_of_le_of_ne (hupper v hv) hne
      have hl := sum_lt_sum hupper ⟨v, hv, hlt⟩
      simp only [sum_const, smul_eq_mul] at hl
      omega
    have hclosed (v : V) (hv : v ∈ U) : out A univ v = out A U v :=
      (eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
        (by change (out A univ v).card ≤ (out A U v).card
            rw [houteq v hv]
            exact hlo v (hU hv))).symm
    have ht (v : V) (hv : v ∈ U) : touches v := by
      by_contra hvfull
      have hlt : 2*d < (U.filter (G.Adj v)).card := by
        have hle := hbad v hv
        rw [listFull v hvfull, hdp] at hle
        omega
      have hstrict := sum_lt_sum hlow ⟨v, hv, hlt⟩
      simp only [sum_const, smul_eq_mul] at hstrict
      nlinarith
    obtain ⟨v, hv⟩ := hUn
    obtain ⟨u, hu, hadj⟩ := ht v hv
    have huU : u ∉ U := fun hu' => (mem_filter.mp (hU hu')).2 hu
    have huv : A u v := by
      have ha : v ≠ u ∧ (A v u ∨ A u v) := hadj
      rcases ha.2 with h | h
      · have hm : u ∈ out A univ v := mem_filter.mpr ⟨mem_univ u, h⟩
        rw [hclosed v hv] at hm
        exact (huU (mem_filter.mp hm).1).elim
      · exact h
    let C := out A U u
    have hvC : v ∈ C := mem_filter.mpr ⟨hv, huv⟩
    have hdHigh : (out A univ u).card = r+s := by
      by_contra hne
      have hu' : r+s < (out A univ u).card := Nat.lt_of_le_of_ne hu (Ne.symm hne)
      have hcard : r+s ≤ ((out A univ u).erase v).card := by
        have hm : v ∈ out A univ u := mem_filter.mpr ⟨mem_univ v, huv⟩
        rw [card_erase_of_mem hm]
        omega
      apply havoid
      apply bistar_of_capacity A orient huv
      · exact (by omega : r ≤ r+s).trans hcard
      · rw [hclosed v hv, houteq v hv]
        omega
      · exact hcard.trans (card_le_card subset_union_left)
    have hCsmall : C.card ≤ r+s :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans hdHigh.le
    have hCout (w : V) (hw : w ∈ C) : (out A C w).card = d := by
      obtain ⟨hwU, huw⟩ := mem_filter.mp hw
      have hroot : ((out A univ u).erase w).card = d := by
        have hm : w ∈ out A univ u := mem_filter.mpr ⟨mem_univ w, huw⟩
        rw [card_erase_of_mem hm, hdHigh]
      have houtfull : (out A univ w).card = d := by rw [hclosed w hwU, houteq w hwU]
      have hsmall : (((out A univ u).erase w) ∪ out A univ w).card ≤ d := by
        by_contra hx
        have hx' : r+s ≤ (((out A univ u).erase w) ∪ out A univ w).card := by omega
        exact havoid (bistar_of_capacity A orient huw (by rw [hroot]; omega)
          (by rw [houtfull]; omega) hx')
      have hsub : out A univ w ⊆ (out A univ u).erase w := by
        have hEq : ((out A univ u).erase w) = ((out A univ u).erase w) ∪ out A univ w :=
          eq_of_subset_of_card_le subset_union_left (by rw [hroot]; exact hsmall)
        exact hEq ▸ subset_union_right
      have hsubC : out A univ w ⊆ out A C w := by
        intro x hx
        have hxU : x ∈ U := by
          rw [hclosed w hwU] at hx
          exact (mem_filter.mp hx).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxU,
          (mem_filter.mp (mem_erase.mp (hsub hx)).2).2⟩, (mem_filter.mp hx).2⟩
      have heq : out A C w = out A univ w :=
        eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (card_le_card hsubC)
      rw [heq, houtfull]
    have hcCount := sum_degrees A orient C
    have hcsum : ∑ w ∈ C, (out A C w).card = C.card * d := by
      rw [sum_congr rfl hCout, sum_const, smul_eq_mul]
    rw [hcsum] at hcCount
    have hdc (w : V) (hw : w ∈ C) : (C.filter (G.Adj w)).card ≤ C.card - 1 := by
      rw [← card_erase_of_mem hw]
      exact card_le_card (fun x hx => mem_erase.mpr
        ⟨fun h => G.irrefl (h ▸ (mem_filter.mp hx).2), (mem_filter.mp hx).1⟩)
    have hCbound : ∑ w ∈ C, (C.filter (G.Adj w)).card ≤ C.card*(C.card-1) := by
      simpa [smul_eq_mul] using
        (sum_le_sum hdc : ∑ w ∈ C, (C.filter (G.Adj w)).card ≤ ∑ _w ∈ C, (C.card-1))
    change ∑ v ∈ C, (C.filter (G.Adj v)).card = 2 * (C.card * d) at hcCount
    rw [hcCount, show 2*(C.card*d) = C.card*(2*d) by ring] at hCbound
    have := Nat.le_of_mul_le_mul_left hCbound (card_pos.mpr ⟨v,hvC⟩)
    omega)
  let f (v : V) := if hi v then zero else colour v
  have hvalid : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v huv
    by_cases hu : hi u <;> by_cases hv : hi v
    · have ha : u ≠ v ∧ (A u v ∨ A v u) := huv
      rcases ha.2 with h | h
      · exact (nhigh u v hu hv h).elim
      · exact (nhigh v u hv hu h).elim
    · have hw : v ∈ lo := mem_filter.mpr ⟨mem_univ v, hv⟩
      have ht : touches v := ⟨u,hu,huv.symm⟩
      have hcol := hlist v hw
      have hn : colour v ≠ zero := by simpa [lists, ht] using hcol
      simpa [f, hu, hv] using hn.symm
    · have hw : u ∈ lo := mem_filter.mpr ⟨mem_univ u, hu⟩
      have ht : touches u := ⟨v,hv,huv⟩
      have hcol := hlist u hw
      have hn : colour u ≠ zero := by simpa [lists, ht] using hcol
      simpa [f, hu, hv] using hn
    · have hu' : u ∈ lo := mem_filter.mpr ⟨mem_univ u, hu⟩
      have hv' : v ∈ lo := mem_filter.mpr ⟨mem_univ v, hv⟩
      simpa [f, hu, hv] using hproper u hu' v hv' huv
  have hcol := (SimpleGraph.chromaticNumber_le_iff_colorable (G := G)).mpr
    (show G.Colorable p from ⟨SimpleGraph.Coloring.mk f hvalid⟩)
  have hnat : 2 * (r+s) ≤ p := by exact_mod_cast hχ.trans hcol
  omega


end oriented


private theorem hasBistar_mono {V : Type*} {A B : V → V → Prop} {r s : ℕ}
    (hAB : ∀ v w, A v w → B v w) (h : HasBistar A r s) : HasBistar B r s := by
  obtain ⟨u,v,huv,hab,X,Y,hX,hY,hd,hA,hB⟩ := h
  refine ⟨u,v,huv,hAB u v hab,X,Y,hX,hY,hd,?_,?_⟩
  · intro x hx
    obtain ⟨hxu,hxv,hxA⟩ := hA x hx
    exact ⟨hxu,hxv,hAB u x hxA⟩
  · intro y hy
    obtain ⟨hyu,hyv,hyA⟩ := hB y hy
    exact ⟨hyu,hyv,hAB v y hyA⟩

private theorem digraph_hasBistar {V : Type*} [Fintype V] (A : V → V → Prop) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s)
    (hχ : ((2 * (r+s) : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel A).chromaticNumber) :
    HasBistar A r s := by
  classical
  let i := Fintype.equivFin V
  let A' (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have oriented : ∀ u v, A' u v → ¬ A' v u := by
    intro u v hu hv
    exact (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : SimpleGraph.fromRel A' = SimpleGraph.fromRel A := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, A']
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun he => hne (i.injective he)) with hlt | hgt
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => hlt⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => hgt⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩
  apply hasBistar_mono (A := A') (fun _ _ h => h.1)
  apply exists_outward_bistar A' oriented r s hr hs
  simpa only [he] using hχ

private abbrev Shape (r s : ℕ) := Fin 2 ⊕ (Fin r ⊕ Fin s)

/-- Central edge from the first center to the second, with all leaf edges outward. -/
private def shapeAdj {r s : ℕ} : Shape r s → Shape r s → Prop
  | .inl i, .inl j => i = 0 ∧ j = 1
  | .inl i, .inr (.inl _) => i = 0
  | .inl i, .inr (.inr _) => i = 1
  | _, _ => False

private theorem actual_embedding {V : Type*} {A : V → V → Prop} {r s : ℕ} (h : HasBistar A r s) :
    ∃ f : Shape r s ↪ V, ∀ a b, shapeAdj a b → A (f a) (f b) := by
  classical
  obtain ⟨u,v,huv,hab,X,Y,hX,hY,hdis,hL,hR⟩ := h
  let Ex : Fin r ≃ X := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans hX)).symm
  let Ey : Fin s ≃ Y := (Fintype.equivFinOfCardEq ((Fintype.card_coe Y).trans hY)).symm
  let f : Shape r s → V :=
    fun x => match x with
      | .inl i => if i = 0 then u else v
      | .inr (.inl i) => (Ex i).val
      | .inr (.inr i) => (Ey i).val
  have he (i : Fin r) (j : Fin s) : (Ex i).val ≠ (Ey j).val := by
    intro heq
    exact (Finset.disjoint_left.mp hdis) (Ex i).property (heq ▸ (Ey j).property)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (i | (i | i)) (j | (j | j))
    · fin_cases i <;> fin_cases j <;> simp [f, huv, huv.symm]
    · fin_cases i <;> simp [f, (hL _ (Ex j).property).1.symm,
        (hL _ (Ex j).property).2.1.symm]
    · fin_cases i <;> simp [f, (hR _ (Ey j).property).1.symm,
        (hR _ (Ey j).property).2.1.symm]
    · fin_cases j <;> simp [f, (hL _ (Ex i).property).1,
        (hL _ (Ex i).property).2.1]
    · intro hf
      have hi : Ex i = Ex j := Subtype.ext hf
      rw [Ex.injective hi]
    · simp [f, he]
    · fin_cases j <;> simp [f, (hR _ (Ey i).property).1,
        (hR _ (Ey i).property).2.1]
    · simp [f, (he j i).symm]
    · intro hf
      have hi : Ey i = Ey j := Subtype.ext hf
      rw [Ey.injective hi]
  · rintro (i | (i | i)) (j | (j | j)) <;> simp only [shapeAdj]
    · rintro ⟨rfl,rfl⟩
      change A u v
      exact hab
    · rintro rfl
      change A u (Ex j).val
      exact (hL _ (Ex j).property).2.2
    · rintro rfl
      change A v (Ey j).val
      exact (hR _ (Ey j).property).2.2
    all_goals simp

private theorem occurs_in_digraph {V : Type*} [Fintype V] (A : V → V → Prop) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s)
    (hχ : ((2 * (r+s) : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel A).chromaticNumber) :
    ∃ f : Shape r s ↪ V, ∀ a b, shapeAdj a b → A (f a) (f b) :=
  actual_embedding (digraph_hasBistar A r s hr hs hχ)




/-- A double star with all its leaf arcs outward, or the edge-reversal of such a tree. -/
private def IsSameDirectionDoubleStar {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ e : Fin k ≃ Shape r s,
    (∀ a b, T.Adj a b ↔ shapeAdj (e a) (e b)) ∨
      (∀ a b, T.Adj a b ↔ shapeAdj (e b) (e a))

/-- The tree has a vertex reaching all vertices, or a vertex reached from all vertices. -/
private def IsInOrOutArborescence {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  (∃ root, ∀ v, Relation.ReflTransGen T.Adj root v) ∨
    (∃ root, ∀ v, Relation.ReflTransGen T.Adj v root)

private theorem doubleStarCase {k : ℕ} {V : Type} [Fintype V] (D : Digraph V)
    (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (hT : IsSameDirectionDoubleStar T) : ContainsSubdigraph D T := by
  obtain ⟨r,s,hr,hs,e,h⟩ := hT
  have hk : k = 2 + (r+s) := by
    simpa [Shape] using Fintype.card_congr e
  have hbound : ((2*(r+s) : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber := by
    have hnat : 2*(r+s) ≤ 2*k-2 := by omega
    exact le_trans (by exact_mod_cast hnat) hχ
  rcases h with h | h
  · obtain ⟨f, hf⟩ := occurs_in_digraph D.Adj r s hr hs hbound
    exact ⟨f ∘ e,f.injective.comp e.injective, fun a b hab => hf _ _ ((h a b).mp hab)⟩
  · let rev (a b : V) := D.Adj b a
    have hgraph : SimpleGraph.fromRel rev = SimpleGraph.fromRel D.Adj := by
      ext a b
      simp [SimpleGraph.fromRel_adj, rev, or_comm]
    obtain ⟨f, hf⟩ := occurs_in_digraph rev r s hr hs (by rwa [hgraph])
    exact ⟨f ∘ e,f.injective.comp e.injective, fun a b hab => hf _ _ ((h a b).mp hab)⟩

/-- The arborescence cases beyond directed paths and the proved double-star family. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      IsInOrOutArborescence T → ¬ IsSameDirectionDoubleStar T →
      ContainsSubdigraph D T

/-- The oriented trees which have neither an inward nor an outward arborescence root. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      ¬ IsInOrOutArborescence T →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H2 := by
  classical
  intro h1 h2 k hk V _ D hχ T htree hpath
  by_cases hds : IsSameDirectionDoubleStar T
  · exact doubleStarCase D hχ T hds
  by_cases harb : IsInOrOutArborescence T
  · exact h1 k hk V D hχ T htree hpath harb hds
  · exact h2 k hk V D hχ T htree hpath harb

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
