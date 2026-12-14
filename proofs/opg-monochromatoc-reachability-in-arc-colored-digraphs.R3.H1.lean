import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3
import Mathlib

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs (IsStable)

private theorem two_strict_orders_kernel {V : Type} [Fintype V] (B R : V → V → Prop)
    (bi : Std.Irrefl B) (ri : Std.Irrefl R) (bt : IsTrans V B) (rt : IsTrans V R) :
    ∃ S : Set V, (∀ x ∈ S, ∀ y ∈ S, ¬ B x y ∧ ¬ R x y) ∧
      ∀ x, x ∈ S ∨ ∃ y ∈ S, B x y ∨ R x y := by
  classical
  let absorbed : Finset V → V → Prop := fun S x => x ∈ S ∨ ∃ y ∈ S, B x y ∨ R x y
  let valid : Finset V → Prop := fun S =>
    (∀ x ∈ S, ∀ y ∈ S, ¬ B x y ∧ ¬ R x y) ∧
    (∀ x ∈ S, ∀ y, R x y → absorbed S y)
  let down : Finset V → Finset V := fun S =>
    Finset.univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, B x y)
  let good : Finset (Finset V) := Finset.univ.filter valid
  have hgood_ne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
  obtain ⟨S, hS_good, hS_max⟩ := Finset.exists_max_image good (fun U => (down U).card) hgood_ne
  have hS : valid S := (Finset.mem_filter.mp hS_good).2
  refine ⟨(S : Set V), ?_, ?_⟩
  · intro x hx y hy
    exact hS.1 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  · intro v
    by_contra hv
    have hv_not : ¬ absorbed S v := by
      simpa [absorbed] using hv
    let U : Set V := {x | ¬ absorbed S x}
    have hU_ne : U.Nonempty := ⟨v, hv_not⟩
    have hRrev_irrefl : Std.Irrefl (fun a b => R b a) := ⟨fun a => ri.irrefl a⟩
    have hRrev_trans : IsTrans V (fun a b => R b a) := ⟨fun _ _ _ h1 h2 => rt.trans _ _ _ h2 h1⟩
    have hwf : WellFounded (fun a b => R b a) :=
      Finite.wellFounded_of_trans_of_irrefl (fun a b => R b a)
    obtain ⟨x, hxU, hx_min⟩ := hwf.has_min U hU_ne
    have hx_not_abs : ¬ absorbed S x := hxU
    have hx_not_mem : x ∉ S := fun h => hx_not_abs (Or.inl h)
    have hx_no_out : ∀ s ∈ S, ¬ B x s ∧ ¬ R x s := by
      intro s hs
      exact ⟨fun h => hx_not_abs (Or.inr ⟨s, hs, Or.inl h⟩),
             fun h => hx_not_abs (Or.inr ⟨s, hs, Or.inr h⟩)⟩
    have hx_no_in_R : ∀ s ∈ S, ¬ R s x := fun s hs hRsx => hx_not_abs (hS.2 s hs x hRsx)
    have hx_R_abs : ∀ y, R x y → absorbed S y := by
      intro y hRxy
      by_contra hy_not
      exact hx_min y hy_not hRxy
    let T : Finset V := insert x (S.filter (fun s => ¬ B s x))
    have hT_valid : valid T := by
      constructor
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ⟨bi.irrefl _, ri.irrefl _⟩
          · exact hx_no_out b (Finset.mem_filter.mp hb').1
        · obtain ⟨haS, ha_nB⟩ := Finset.mem_filter.mp ha'
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ⟨ha_nB, hx_no_in_R a haS⟩
          · exact hS.1 a haS b (Finset.mem_filter.mp hb').1
      · intro a ha y hRay
        have hy_absS : absorbed S y := by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hx_R_abs y hRay
          · exact hS.2 a (Finset.mem_filter.mp ha').1 y hRay
        rcases hy_absS with hyS | ⟨s, hsS, hBys | hRys⟩
        · by_cases hByx : B y x
          · exact Or.inr ⟨x, Finset.mem_insert_self x _, Or.inl hByx⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hByx⟩))
        · by_cases hBsx : B s x
          · exact Or.inr ⟨x, Finset.mem_insert_self x _, Or.inl (bt.trans y s x hBys hBsx)⟩
          · exact Or.inr ⟨s, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsS, hBsx⟩), Or.inl hBys⟩
        · exfalso
          have hRas : R a s := rt.trans a y s hRay hRys
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact (hx_no_out s hsS).2 hRas
          · exact (hS.1 a (Finset.mem_filter.mp ha').1 s hsS).2 hRas
    have hT_good : T ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_valid⟩
    have hdown_ssub : down S ⊂ down T := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
        rcases hz' with hzS | ⟨s, hsS, hBzs⟩
        · by_cases hBzx : B z x
          · exact Or.inr ⟨x, Finset.mem_insert_self x _, hBzx⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS, hBzx⟩))
        · by_cases hBsx : B s x
          · exact Or.inr ⟨x, Finset.mem_insert_self x _, bt.trans z s x hBzs hBsx⟩
          · exact Or.inr ⟨s, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsS, hBsx⟩), hBzs⟩
      · intro h_eq
        have hx_in_T : x ∈ down T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl (Finset.mem_insert_self x _)⟩
        have hx_in_S : x ∈ down S := h_eq ▸ hx_in_T
        rcases (Finset.mem_filter.mp hx_in_S).2 with hxS | ⟨s, hsS, hBxs⟩
        · exact hx_not_mem hxS
        · exact (hx_no_out s hsS).1 hBxs
    have hcard_lt : (down S).card < (down T).card := Finset.card_lt_card hdown_ssub
    have hcard_le : (down T).card ≤ (down S).card := hS_max T hT_good
    omega

private def monoReach {V : Type} {k : ℕ} (G : Digraph V) (col : V → V → Fin k)
    (c : Fin k) (a b : V) : Prop :=
  Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) a b

private def tieOrd {V : Type} {k : ℕ} [Fintype V] (G : Digraph V) (col : V → V → Fin k)
    (f : V ≃ Fin (Fintype.card V)) (c : Fin k) (a b : V) : Prop :=
  monoReach G col c a b ∧ (¬ monoReach G col c b a ∨ f a < f b)

private lemma tieOrd_irrefl {V : Type} {k : ℕ} [Fintype V] (G : Digraph V) (col : V → V → Fin k)
    (f : V ≃ Fin (Fintype.card V)) (c : Fin k) :
    Std.Irrefl (tieOrd G col f c) := by
  refine ⟨fun a ⟨hreach, htie⟩ => ?_⟩
  rcases htie with hnr | hlt
  · exact hnr hreach
  · exact lt_irrefl _ hlt

private lemma tieOrd_trans {V : Type} {k : ℕ} [Fintype V] (G : Digraph V) (col : V → V → Fin k)
    (f : V ≃ Fin (Fintype.card V)) (c : Fin k) :
    IsTrans V (tieOrd G col f c) := by
  refine ⟨fun a b d ⟨hab, hab_tie⟩ ⟨hbd, hbd_tie⟩ => ?_⟩
  refine ⟨Relation.TransGen.trans hab hbd, ?_⟩
  by_cases hda : monoReach G col c d a
  · right
    have hba : monoReach G col c b a := Relation.TransGen.trans hbd hda
    have hdb : monoReach G col c d b := Relation.TransGen.trans hda hab
    have hfab : f a < f b := hab_tie.resolve_left (not_not.mpr hba)
    have hfbd : f b < f d := hbd_tie.resolve_left (not_not.mpr hdb)
    exact lt_trans hfab hfbd
  · exact Or.inl hda

private lemma stable_of_joint_antichain {V : Type} {k : ℕ} [Fintype V]
    (G : Digraph V) (col : V → V → Fin k) (f : V ≃ Fin (Fintype.card V))
    (K : Set V) (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ c : Fin k, ¬ tieOrd G col f c x y) :
    IsStable G K := by
  intro x hx y hy hxy hadj
  let c := col x y
  have hreach : monoReach G col c x y := Relation.TransGen.single ⟨hadj, rfl⟩
  by_cases hyx : monoReach G col c y x
  · have hne : f x ≠ f y := fun h => hxy (f.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hK x hx y hy c ⟨hreach, Or.inr hlt⟩
    · exact hK y hy x hx c ⟨hyx, Or.inr hgt⟩
  · exact hK x hx y hy c ⟨hreach, Or.inl hyx⟩

theorem OMA.solution : OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3.H1 := by
  intro k hk
  match k, hk with
  | 0, _ =>
    exact ⟨0, fun V _ G col => ⟨Fin.elim0, fun i => Fin.elim0 i, fun v => Fin.elim0 (col v v)⟩⟩
  | 1, _ =>
    refine ⟨1, fun V _ G col => ?_⟩
    let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    obtain ⟨S, hS_anti, hS_dom⟩ :=
      two_strict_orders_kernel
        (tieOrd G col f 0) (tieOrd G col f 0)
        (tieOrd_irrefl G col f 0) (tieOrd_irrefl G col f 0)
        (tieOrd_trans G col f 0) (tieOrd_trans G col f 0)
    refine ⟨fun _ => S, ?_, ?_⟩
    · intro _
      refine stable_of_joint_antichain G col f S ?_
      intro x hx y hy c
      rw [Subsingleton.elim c 0]
      exact (hS_anti x hx y hy).1
    · intro v
      rcases hS_dom v with hv | ⟨s, hs, hord | hord⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨0, hv⟩)
      · exact Or.inr ⟨s, Set.mem_iUnion.mpr ⟨0, hs⟩, 0, hord.1⟩
      · exact Or.inr ⟨s, Set.mem_iUnion.mpr ⟨0, hs⟩, 0, hord.1⟩
  | 2, _ =>
    refine ⟨1, fun V _ G col => ?_⟩
    let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    obtain ⟨S, hS_anti, hS_dom⟩ :=
      two_strict_orders_kernel
        (tieOrd G col f 0) (tieOrd G col f 1)
        (tieOrd_irrefl G col f 0) (tieOrd_irrefl G col f 1)
        (tieOrd_trans G col f 0) (tieOrd_trans G col f 1)
    refine ⟨fun _ => S, ?_, ?_⟩
    · intro _
      refine stable_of_joint_antichain G col f S ?_
      intro x hx y hy c
      fin_cases c
      · exact (hS_anti x hx y hy).1
      · exact (hS_anti x hx y hy).2
    · intro v
      rcases hS_dom v with hv | ⟨s, hs, hord0 | hord1⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨0, hv⟩)
      · exact Or.inr ⟨s, Set.mem_iUnion.mpr ⟨0, hs⟩, 0, hord0.1⟩
      · exact Or.inr ⟨s, Set.mem_iUnion.mpr ⟨0, hs⟩, 1, hord1.1⟩
  | k + 3, hk => omega
