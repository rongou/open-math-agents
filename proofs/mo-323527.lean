import OMAStatements.S_mo_323527
import Mathlib

open Set
open OMA.S_mo_323527

namespace CantorFanDisproof

noncomputable section

private abbrev Base := ↥cantorSet
private abbrev Level := Icc (0 : ℝ) 1

private abbrev q : CantorCylinder → CantorFan := @Quotient.mk' _ collapseApex

private def apex : CantorFan :=
  q (⟨0, zero_mem_cantorSet⟩, ⟨1, by norm_num⟩)

private def belowTop : Set Level := {t | (t : ℝ) < 1}

private theorem isOpen_belowTop : IsOpen belowTop :=
  isOpen_lt continuous_subtype_val continuous_const

private theorem eq_or_apex {p p' : CantorCylinder} (h : q p = q p') :
    p = p' ∨ (AtApex p ∧ AtApex p') :=
  Quotient.exact h

private theorem eq_apex_of_atApex {p : CantorCylinder} (h : AtApex p) :
    q p = apex :=
  Quotient.sound (Or.inr ⟨h, rfl⟩)

private theorem not_atApex {p : CantorCylinder} (hp : p.2 ∈ belowTop) :
    ¬ AtApex p :=
  ne_of_lt hp

private theorem height_respects (p p' : CantorCylinder) (h : collapseApex.r p p') :
    (p.2 : ℝ) = (p'.2 : ℝ) := by
  change p = p' ∨ (AtApex p ∧ AtApex p') at h
  rcases h with rfl | ⟨hp, hp'⟩
  · rfl
  · exact hp.trans hp'.symm

private def height : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (p.2 : ℝ)) height_respects

private theorem continuous_height : Continuous height :=
  (continuous_subtype_val.comp continuous_snd).quotient_lift height_respects

private def slab (U : Set Base) (V : Set Level) : Set CantorFan :=
  q '' (U ×ˢ V)

/-- A slab below the top is saturated for the quotient. -/
private theorem mem_slab_mk {U : Set Base} {V : Set Level} (hV : V ⊆ belowTop)
    {p : CantorCylinder} : q p ∈ slab U V ↔ p.1 ∈ U ∧ p.2 ∈ V := by
  constructor
  · rintro ⟨p', hp', heq⟩
    rcases eq_or_apex heq with rfl | h
    · exact hp'
    · exact (not_atApex (hV hp'.2) h.1).elim
  · intro hp
    exact ⟨p, hp, rfl⟩

private theorem isOpen_slab {U : Set Base} {V : Set Level} (hU : IsOpen U)
    (hV : IsOpen V) (hbelow : V ⊆ belowTop) : IsOpen (slab U V) := by
  have heq : q ⁻¹' slab U V = U ×ˢ V := by
    ext p
    exact mem_slab_mk hbelow
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  rw [heq]
  exact hU.prod hV

private theorem slab_nonempty {U : Set Base} {V : Set Level}
    (hU : U.Nonempty) (hV : V.Nonempty) : (slab U V).Nonempty :=
  (hU.prod hV).image q

private theorem disjoint_slab {U W : Set Base} (h : Disjoint U W) :
    Disjoint (slab U belowTop) (slab W belowTop) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨p, hp, rfl⟩ hw
  exact Set.disjoint_left.mp h hp.1 ((mem_slab_mk Subset.rfl).mp hw).1

private abbrev encode : Base ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool

private def coordinate (i : ℕ) (b : Bool) : Set Base :=
  {c | encode c i = b}

private theorem isClopen_coordinate (i : ℕ) (b : Bool) :
    IsClopen (coordinate i b) :=
  (isClopen_discrete ({b} : Set Bool)).preimage
    ((continuous_apply i).comp encode.continuous)

private theorem apex_mem_and_exists_below {X : Set CantorFan} (hX : IsConnected X)
    (hd : Dense X) : apex ∈ X ∧ ∃ p : CantorCylinder, q p ∈ X ∧ p.2 ∈ belowTop := by
  let U := coordinate 0 false
  let L := slab U belowTop
  let R := slab Uᶜ belowTop
  have hU : IsClopen U := isClopen_coordinate 0 false
  have hL : IsOpen L := isOpen_slab hU.isOpen isOpen_belowTop Subset.rfl
  have hR : IsOpen R := isOpen_slab hU.compl.isOpen isOpen_belowTop Subset.rfl
  have hzero : (⟨0, by norm_num⟩ : Level) ∈ belowTop := by
    change (0 : ℝ) < 1
    norm_num
  have hu : U.Nonempty := by
    refine ⟨encode.symm (fun _ => false), ?_⟩
    change encode (encode.symm (fun _ => false)) 0 = false
    rw [encode.apply_symm_apply]
  have huc : Uᶜ.Nonempty := by
    refine ⟨encode.symm (fun _ => true), ?_⟩
    change ¬ (encode (encode.symm (fun _ => true)) 0 = false)
    rw [encode.apply_symm_apply]
    decide
  obtain ⟨l, hl, hlX⟩ := hd.inter_open_nonempty L hL (slab_nonempty hu ⟨_, hzero⟩)
  obtain ⟨r, hr, hrX⟩ := hd.inter_open_nonempty R hR (slab_nonempty huc ⟨_, hzero⟩)
  have hLR : Disjoint L R := disjoint_slab disjoint_compl_right
  have ha : apex ∈ X := by
    by_contra hn
    have hcover : X ⊆ L ∪ R := by
      intro y
      induction y using Quotient.inductionOn with
      | _ p =>
        intro hy
        have hp : p.2 ∈ belowTop := by
          exact lt_of_le_of_ne p.2.property.2 (fun ht => hn (eq_apex_of_atApex ht ▸ hy))
        by_cases hb : p.1 ∈ U
        · exact Or.inl ⟨p, ⟨hb, hp⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨hb, hp⟩, rfl⟩
    have hempty : X ∩ (L ∩ R) = ∅ := by
      rw [disjoint_iff_inter_eq_empty.mp hLR, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.mp hX.isPreconnected L R hL hR hcover hempty with
      hXL | hXR
    · exact Set.disjoint_left.mp hLR (hXL hrX) hr
    · exact Set.disjoint_left.mp hLR hl (hXR hlX)
  rcases hl with ⟨p, hp, rfl⟩
  exact ⟨ha, p, hlX, hp.2⟩

private def wedge (X : Set CantorFan) (U : Set Base) : Set CantorFan :=
  insert apex (X ∩ slab U belowTop)

private theorem wedge_subset {X : Set CantorFan} (ha : apex ∈ X) (U : Set Base) :
    wedge X U ⊆ X := by
  rintro y (rfl | hy)
  · exact ha
  · exact hy.1

/-- Collapse the part over the complementary clopen set to the apex. -/
private theorem wedge_connected {X : Set CantorFan} (hX : IsConnected X)
    (ha : apex ∈ X) {U : Set Base} (hU : IsClopen U) : IsConnected (wedge X U) := by
  classical
  let P : Set CantorCylinder := Prod.fst ⁻¹' U
  let f : CantorCylinder → CantorFan := P.piecewise q (fun _ => apex)
  have hf : Continuous f := by
    have hP : IsClopen P := hU.preimage continuous_fst
    refine Continuous.piecewise (fun p hp => ?_) continuous_quotient_mk' continuous_const
    rw [hP.frontier_eq] at hp
    exact hp.elim
  have hf_apex (p : CantorCylinder) (hp : AtApex p) : f p = apex := by
    by_cases h : p.1 ∈ U
    · exact (piecewise_eq_of_mem P q (fun _ => apex) (show p ∈ P from h)).trans
        (eq_apex_of_atApex hp)
    · exact piecewise_eq_of_notMem P q (fun _ => apex) (show p ∉ P from h)
  have hf_rel (p p' : CantorCylinder) (h : collapseApex.r p p') : f p = f p' := by
    change p = p' ∨ (AtApex p ∧ AtApex p') at h
    rcases h with rfl | ⟨hp, hp'⟩
    · rfl
    · exact (hf_apex p hp).trans (hf_apex p' hp').symm
  let r : CantorFan → CantorFan := Quotient.lift f hf_rel
  have hr : Continuous r := hf.quotient_lift hf_rel
  have himage : r '' X = wedge X U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Quotient.inductionOn with
      | _ p =>
        change f p ∈ wedge X U
        by_cases hb : p ∈ P
        · rw [show f p = q p from piecewise_eq_of_mem P q (fun _ => apex) hb]
          by_cases ht : AtApex p
          · rw [eq_apex_of_atApex ht]
            exact mem_insert _ _
          · have hbelow : p.2 ∈ belowTop := lt_of_le_of_ne p.2.property.2 ht
            exact mem_insert_of_mem _ ⟨hz, ⟨p, ⟨hb, hbelow⟩, rfl⟩⟩
        · rw [show f p = apex from piecewise_eq_of_notMem P q (fun _ => apex) hb]
          exact mem_insert _ _
    · rintro (rfl | ⟨hy, ⟨p, hp, rfl⟩⟩)
      · exact ⟨apex, ha, hf_apex _ rfl⟩
      · exact ⟨q p, hy, piecewise_eq_of_mem P q (fun _ => apex) (show p ∈ P from hp.1)⟩
  rw [← himage]
  exact hX.image r hr.continuousOn

private def firstDiff (c : Base) (n : ℕ) : Set Base :=
  (⋂ i ∈ Finset.range n, coordinate i (encode c i)) ∩
    (coordinate n (encode c n))ᶜ

private theorem firstDiff_prefix {c b : Base} {n i : ℕ}
    (hb : b ∈ firstDiff c n) (hi : i < n) : encode b i = encode c i :=
  mem_iInter₂.mp hb.1 i (Finset.mem_range.mpr hi)

private theorem firstDiff_ne {c b : Base} {n : ℕ}
    (hb : b ∈ firstDiff c n) : encode b n ≠ encode c n :=
  hb.2

private theorem firstDiff_clopen (c : Base) (n : ℕ) : IsClopen (firstDiff c n) :=
  (isClopen_biInter_finset (fun i _ => isClopen_coordinate i (encode c i))).inter
    (isClopen_coordinate n (encode c n)).compl

private theorem firstDiff_nonempty (c : Base) (n : ℕ) : (firstDiff c n).Nonempty := by
  let digits := Function.update (encode c) n (!(encode c n))
  refine ⟨encode.symm digits, mem_iInter₂.mpr (fun i hi => ?_), ?_⟩
  · change encode (encode.symm digits) i = encode c i
    rw [encode.apply_symm_apply]
    exact Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi)) _ _
  · change encode (encode.symm digits) n ≠ encode c n
    rw [encode.apply_symm_apply]
    dsimp only [digits]
    rw [Function.update_self]
    cases encode c n <;> decide

private theorem firstDiff_disjoint (c : Base) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (firstDiff c m) (firstDiff c n) := by
  refine Set.disjoint_left.mpr (fun b hb hc => ?_)
  rcases lt_or_gt_of_ne hmn with h | h
  · exact firstDiff_ne hb (firstDiff_prefix hc h)
  · exact firstDiff_ne hc (firstDiff_prefix hb h)

/-- A basic neighborhood in the digit space constrains only finitely many coordinates. -/
private theorem firstDiff_eventually_subset {c : Base} {U : Set Base}
    (hU : IsOpen U) (hc : c ∈ U) : ∃ N : ℕ, ∀ n ≥ N, firstDiff c n ⊆ U := by
  have hpre : IsOpen (encode.symm ⁻¹' U) := hU.preimage encode.symm.continuous
  have henc : encode c ∈ encode.symm ⁻¹' U := by simpa using hc
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hpre (encode c) henc
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range I
  refine ⟨N, fun n hn b hb => ?_⟩
  have hbox : encode b ∈ (I : Set ℕ).pi V := by
    refine Set.mem_pi.mpr (fun i hi => ?_)
    have hil : i < n := (Finset.mem_range.mp (hN hi)).trans_le hn
    rw [firstDiff_prefix hb hil]
    exact (hV i hi).2
  have hmem := hsub hbox
  simpa using hmem

private def alternating (X : Set CantorFan) (c : Base) (parity : ℕ) : Set CantorFan :=
  ⋃ k : ℕ, wedge X (firstDiff c (2 * k + parity))

private theorem apex_mem_alternating (X : Set CantorFan) (c : Base) (parity : ℕ) :
    apex ∈ alternating X c parity :=
  mem_iUnion.mpr ⟨0, mem_insert _ _⟩

private theorem alternating_subset {X : Set CantorFan} (ha : apex ∈ X)
    (c : Base) (parity : ℕ) : alternating X c parity ⊆ X :=
  iUnion_subset (fun k => wedge_subset ha (firstDiff c (2 * k + parity)))

private theorem alternating_connected {X : Set CantorFan} (hX : IsConnected X)
    (ha : apex ∈ X) (c : Base) (parity : ℕ) : IsConnected (alternating X c parity) :=
  ⟨⟨apex, apex_mem_alternating X c parity⟩,
    isPreconnected_iUnion ⟨apex, mem_iInter.mpr (fun _ => mem_insert _ _)⟩
      (fun k => (wedge_connected hX ha (firstDiff_clopen c (2 * k + parity))).isPreconnected)⟩

private theorem alternating_inter (X : Set CantorFan) (c : Base) :
    alternating X c 0 ∩ alternating X c 1 = {apex} := by
  ext y
  constructor
  · rintro ⟨hy0, hy1⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy0
    obtain ⟨l, hl⟩ := mem_iUnion.mp hy1
    rcases hk with h | ⟨_, hk⟩
    · exact h
    rcases hl with h | ⟨_, hl⟩
    · exact h
    have hn : 2 * k + 0 ≠ 2 * l + 1 := by omega
    exact (Set.disjoint_left.mp (disjoint_slab (firstDiff_disjoint c hn)) hk hl).elim
  · rintro rfl
    exact ⟨apex_mem_alternating X c 0, apex_mem_alternating X c 1⟩

private theorem mk_mem_closure_alternating {X : Set CantorFan} (hd : Dense X)
    {p : CantorCylinder} (hp : p.2 ∈ belowTop) (parity : ℕ) :
    q p ∈ closure (alternating X p.1 parity) := by
  refine mem_closure_iff.mpr (fun O hO hx => ?_)
  have hpre : IsOpen (q ⁻¹' O) := hO.preimage continuous_quotient_mk'
  obtain ⟨U, V, hU, hV, hc, ht, hUV⟩ := isOpen_prod_iff.mp hpre p.1 p.2 hx
  obtain ⟨N, hN⟩ := firstDiff_eventually_subset hU hc
  let n := 2 * N + parity
  have hn : N ≤ n := by dsimp [n]; omega
  let S := slab (firstDiff p.1 n) (V ∩ belowTop)
  have hS : IsOpen S :=
    isOpen_slab (firstDiff_clopen p.1 n).isOpen (hV.inter isOpen_belowTop) inter_subset_right
  have hne : S.Nonempty := slab_nonempty (firstDiff_nonempty p.1 n) ⟨p.2, ht, hp⟩
  obtain ⟨y, hy, hyX⟩ := hd.inter_open_nonempty S hS hne
  rcases hy with ⟨z, hz, rfl⟩
  refine ⟨q z, hUV ⟨hN n hn hz.1, hz.2.1⟩, mem_iUnion.mpr ⟨N, ?_⟩⟩
  exact mem_insert_of_mem _ ⟨hyX, ⟨z, ⟨hz.1, hz.2.2⟩, rfl⟩⟩

private theorem connected_insert_of_mem_closure {S : Set CantorFan} (hS : IsConnected S)
    {x : CantorFan} (hx : x ∈ closure S) : IsConnected (insert x S) :=
  hS.subset_closure (subset_insert _ _) (insert_subset_iff.mpr ⟨hx, subset_closure⟩)

end

end CantorFanDisproof

open CantorFanDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  rintro ⟨X, hX, hd, hinter⟩
  obtain ⟨ha, p, hpX, hp⟩ := apex_mem_and_exists_below hX hd
  let x := q p
  let A := alternating X p.1 0
  let B := alternating X p.1 1
  have hA : IsConnected (insert x A) :=
    connected_insert_of_mem_closure (alternating_connected hX ha p.1 0)
      (mk_mem_closure_alternating hd hp 0)
  have hB : IsConnected (insert x B) :=
    connected_insert_of_mem_closure (alternating_connected hX ha p.1 1)
      (mk_mem_closure_alternating hd hp 1)
  have hAB := hinter (insert x A) (insert x B)
    (insert_subset_iff.mpr ⟨hpX, alternating_subset ha p.1 0⟩)
    (insert_subset_iff.mpr ⟨hpX, alternating_subset ha p.1 1⟩) hA hB
  have heq : insert x A ∩ insert x B = {x, apex} := by
    rw [← insert_inter_distrib, alternating_inter X p.1]
  rw [heq] at hAB
  have hImage := (hAB.image height continuous_height.continuousOn).ordConnected
  have ht : (p.2 : ℝ) < 1 := hp
  have hleft : (p.2 : ℝ) ∈ height '' ({x, apex} : Set CantorFan) :=
    ⟨x, mem_insert _ _, rfl⟩
  have hright : (1 : ℝ) ∈ height '' ({x, apex} : Set CantorFan) :=
    ⟨apex, mem_insert_of_mem _ (mem_singleton _), rfl⟩
  have hmid : ((p.2 : ℝ) + 1) / 2 ∈ Icc (p.2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, hyh⟩ := hImage.out hleft hright hmid
  rcases hy with rfl | hy
  · change (p.2 : ℝ) = ((p.2 : ℝ) + 1) / 2 at hyh
    linarith
  · rw [mem_singleton_iff] at hy
    subst y
    change (1 : ℝ) = ((p.2 : ℝ) + 1) / 2 at hyh
    linarith
