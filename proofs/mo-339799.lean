import OMAStatements.S_mo_339799
import Mathlib

open OMA.S_mo_339799

namespace OMA.P_mo_339799

theorem iso_id {C : Cat} (A : C.Obj) : IsIso (C.id A) :=
  ⟨C.id A, C.id_comp _, C.id_comp _⟩

theorem iso_comp {C : Cat} {A B D : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    (hf : IsIso f) (hg : IsIso g) : IsIso (C.comp g f) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  refine ⟨C.comp u v, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc v g f, hv, C.id_comp, hu]
  · rw [C.comp_assoc, ← C.comp_assoc f u v, hu', C.id_comp, hv']

theorem push_eq {C : Cat} {A B D P Z : C.Obj} {i : C.Hom A B} {f : C.Hom A D}
    {l : C.Hom B P} {r : C.Hom D P} (h : IsPushout i f l r)
    {u v : C.Hom P Z} (hl : C.comp u l = C.comp v l)
    (hr : C.comp u r = C.comp v r) : u = v := by
  obtain ⟨k, _, _, hk⟩ := h.2 (C.comp v l) (C.comp v r) (by
    rw [C.comp_assoc, C.comp_assoc, h.1])
  exact (hk u hl hr).trans (hk v rfl rfl).symm

theorem glue {C : Cat} {A B D A' B' D' P P' : C.Obj}
    {i : C.Hom A B} {f : C.Hom A D} {l : C.Hom B P} {r : C.Hom D P}
    {i' : C.Hom A' B'} {f' : C.Hom A' D'} {l' : C.Hom B' P'} {r' : C.Hom D' P'}
    {a : C.Hom A A'} {b : C.Hom B B'} {d : C.Hom D D'} {p : C.Hom P P'}
    (h : IsPushout i f l r) (h' : IsPushout i' f' l' r')
    (hi : C.comp b i = C.comp i' a) (hf : C.comp d f = C.comp f' a)
    (hl : C.comp p l = C.comp l' b) (hr : C.comp p r = C.comp r' d)
    (ha : IsIso a) (hb : IsIso b) (hd : IsIso d) : IsIso p := by
  obtain ⟨a₀, aa, aa'⟩ := ha
  obtain ⟨b₀, bb, bb'⟩ := hb
  obtain ⟨d₀, dd, dd'⟩ := hd
  have hi₀ : C.comp b₀ i' = C.comp i a₀ := by
    calc
      _ = C.comp (C.comp b₀ i') (C.comp a a₀) := by rw [aa', C.comp_id]
      _ = _ := by
        rw [C.comp_assoc, ← C.comp_assoc i' a a₀, ← hi]
        simp only [← C.comp_assoc, bb, C.id_comp]
  have hf₀ : C.comp d₀ f' = C.comp f a₀ := by
    calc
      _ = C.comp (C.comp d₀ f') (C.comp a a₀) := by rw [aa', C.comp_id]
      _ = _ := by
        rw [C.comp_assoc, ← C.comp_assoc f' a a₀, ← hf]
        simp only [← C.comp_assoc, dd, C.id_comp]
  obtain ⟨q, ql, qr, _⟩ := h'.2 (C.comp l b₀) (C.comp r d₀) (by
    rw [C.comp_assoc, C.comp_assoc, hi₀, hf₀, ← C.comp_assoc, ← C.comp_assoc, h.1])
  refine ⟨q, push_eq h ?_ ?_, push_eq h' ?_ ?_⟩
  · rw [C.comp_assoc, hl, ← C.comp_assoc q l' b, ql, C.comp_assoc, bb, C.comp_id, C.id_comp]
  · rw [C.comp_assoc, hr, ← C.comp_assoc q r' d, qr, C.comp_assoc, dd, C.comp_id, C.id_comp]
  · rw [C.comp_assoc, ql, ← C.comp_assoc p l b₀, hl, C.comp_assoc, bb', C.comp_id, C.id_comp]
  · rw [C.comp_assoc, qr, ← C.comp_assoc p r d₀, hr, C.comp_assoc, dd', C.comp_id, C.id_comp]

theorem pullback {C D : PointedCat} (W : WaldCat C) (V : WaldCat D)
    (F : ExactFunctor W V) {M : Type} (m : CommMon M) (χ : D.Obj → M)
    (h : IsWaldAdditive V m χ) : IsWaldAdditive W m (fun A => χ (F.obj A)) := by
  obtain ⟨e, e₀, he, he'⟩ := F.map_zero_iso
  have hz : χ (F.obj C.zero) = χ D.zero := h.2.1 e (V.weq_iso e ⟨e₀, he, he'⟩)
  refine ⟨hz.trans h.1, fun w hw => h.2.1 _ (F.map_weq hw), ?_⟩
  intro A B Q i q z hi hp
  have hpo := F.map_pushout hi hp
  have hzero : D.comp e (F.map (C.toZero A)) = D.toZero (F.obj A) := D.toZero_uniq _
  have hpo' : IsPushout (F.map i) (D.toZero (F.obj A)) (F.map q) (D.comp (F.map z) e₀) := by
    rw [← hzero]
    refine ⟨?_, ?_⟩
    · rw [D.comp_assoc, ← D.comp_assoc e₀ e, he, D.id_comp, hpo.1]
    · intro Z u v hu
      obtain ⟨k, kl, kr, ku⟩ := hpo.2 u (D.comp v e) (by rwa [D.comp_assoc])
      refine ⟨k, kl, ?_, ?_⟩
      · rw [← D.comp_assoc, kr, D.comp_assoc, he', D.comp_id]
      · intro k' kl' kr'
        apply ku _ kl'
        calc
          D.comp k' (F.map z) = D.comp k' (D.comp (F.map z) (D.comp e₀ e)) := by rw [he, D.comp_id]
          _ = D.comp (D.comp k' (D.comp (F.map z) e₀)) e := by simp only [D.comp_assoc]
          _ = _ := by rw [kr']
  exact h.2.2 _ _ _ (F.map_cof hi) hpo'

theorem hom_ext {A B : PairObj} {f g : PairHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr
  exact funext h

theorem apply_eq {A B : PairObj} {f g : PairHom A B} (h : f = g) (x : A.X) :
    f.toFun x = g.toFun x := congrArg (fun k : PairHom A B => k.toFun x) h

theorem split_inj {A B : PairObj} {i : PairHom A B} (h : IsSplitMono (C := pairPointedCat.toCat) i) :
    Function.Injective i.toFun := by
  obtain ⟨r, hr⟩ := h
  intro x y hxy
  have h1 := apply_eq hr x
  have h2 := apply_eq hr y
  change r.toFun (i.toFun x) = x at h1
  change r.toFun (i.toFun y) = y at h2
  rw [← h1, ← h2, hxy]

noncomputable def preim {A B : PairObj} (i : PairHom A B) (b : B.X)
    (h : ∃ a, i.toFun a = b) : A.X := Classical.choose h

theorem preim_spec {A B : PairObj} (i : PairHom A B) (b : B.X)
    (h : ∃ a, i.toFun a = b) : i.toFun (preim i b h) = b := Classical.choose_spec h

noncomputable def poMap {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) (b : B.X) :
    D.X ⊕ {b : B.X // ¬ ∃ a, i.toFun a = b} := by
  classical
  exact if h : ∃ a, i.toFun a = b then Sum.inl (f.toFun (preim i b h)) else Sum.inr ⟨b, h⟩

theorem poMap_apply {A B D : PairObj} (i : PairHom A B) (f : PairHom A D)
    (hi : Function.Injective i.toFun) (a : A.X) :
    poMap i f (i.toFun a) = Sum.inl (f.toFun a) := by
  classical
  unfold poMap
  rw [dif_pos (show ∃ x, i.toFun x = i.toFun a from ⟨a, rfl⟩)]
  congr 2
  exact hi (preim_spec _ _ _)

noncomputable def poObj {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) : PairObj where
  X := D.X ⊕ {b : B.X // ¬ ∃ a, i.toFun a = b}
  pt := Sum.inl D.pt
  sub := fun x => (∃ b, B.sub b ∧ poMap i f b = x) ∨ (∃ d, D.sub d ∧ Sum.inl d = x)
  sub_pt := Or.inr ⟨D.pt, D.sub_pt, rfl⟩

noncomputable def poL {A B D : PairObj} (i : PairHom A B) (f : PairHom A D)
    (hi : Function.Injective i.toFun) : PairHom B (poObj i f) :=
  ⟨poMap i f, by change poMap i f B.pt = Sum.inl D.pt; rw [← i.map_pt, poMap_apply i f hi, f.map_pt],
    fun b hb => Or.inl ⟨b, hb, rfl⟩⟩

noncomputable def poR {A B D : PairObj} (i : PairHom A B) (f : PairHom A D) : PairHom D (poObj i f) :=
  ⟨Sum.inl, rfl, fun d hd => Or.inr ⟨d, hd, rfl⟩⟩

theorem po_univ {A B D : PairObj} (i : PairHom A B) (f : PairHom A D)
    (hi : Function.Injective i.toFun) :
    IsPushout (C := pairPointedCat.toCat) i f (poL i f hi) (poR i f) := by
  classical
  refine ⟨hom_ext (poMap_apply i f hi), ?_⟩
  intro Z u v huv
  let k : (poObj i f).X → Z.X := Sum.elim v.toFun (fun b => u.toFun b.val)
  have kl : ∀ b, k (poMap i f b) = u.toFun b := by
    intro b
    by_cases hb : ∃ a, i.toFun a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [poMap_apply i f hi]
      exact (apply_eq huv a).symm
    · simp [poMap, hb, k]
  let g : PairHom (poObj i f) Z := ⟨k, v.map_pt, by
    intro x hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [kl]; exact u.map_sub b hb
    · exact v.map_sub d hd⟩
  refine ⟨g, hom_ext kl, hom_ext (fun _ => rfl), ?_⟩
  intro g' gl gr
  apply hom_ext
  intro x
  cases x with
  | inl d => exact apply_eq gr d
  | inr b =>
    have hb := apply_eq gl b.val
    change g'.toFun (poMap i f b.val) = u.toFun b.val at hb
    simpa [poMap, b.property, g, k] using hb

theorem po_split {A B D : PairObj} (i : PairHom A B) (f : PairHom A D)
    (hi : IsSplitMono (C := pairPointedCat.toCat) i) :
    IsSplitMono (C := pairPointedCat.toCat) (poR i f) := by
  obtain ⟨r, hr⟩ := hi
  have h : pairPointedCat.comp (pairPointedCat.comp f r) i =
      pairPointedCat.comp (pairPointedCat.id D) f := by
    apply hom_ext
    intro x
    have hh := apply_eq hr x
    change r.toFun (i.toFun x) = x at hh
    change f.toFun (r.toFun (i.toFun x)) = f.toFun x
    rw [hh]
  obtain ⟨k, _, hk, _⟩ := (po_univ i f (split_inj ⟨r, hr⟩)).2 _ _ h
  exact ⟨k, hk⟩

theorem split_comp {A B D : PairObj} {g : PairHom B D} {f : PairHom A B}
    (hg : IsSplitMono (C := pairPointedCat.toCat) g)
    (hf : IsSplitMono (C := pairPointedCat.toCat) f) :
    IsSplitMono (C := pairPointedCat.toCat) (pairPointedCat.comp g f) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨pairPointedCat.comp u v, ?_⟩
  apply hom_ext
  intro x
  have h₁ := apply_eq hu x
  have h₂ := apply_eq hv (f.toFun x)
  change u.toFun (f.toFun x) = x at h₁
  change v.toFun (g.toFun (f.toFun x)) = f.toFun x at h₂
  change u.toFun (v.toFun (g.toFun (f.toFun x))) = x
  rw [h₂, h₁]

def Wsplit : WaldCat pairPointedCat where
  cof := IsSplitMono
  weq := IsIso
  cof_iso := fun _ ⟨g, h, _⟩ => ⟨g, h⟩
  cof_fromZero := fun A => ⟨pairPointedCat.toZero A, hom_ext (fun x => by cases x; rfl)⟩
  cof_comp := split_comp
  cof_pushout := fun i f hi => ⟨poObj i f, poL i f (split_inj hi), poR i f, po_univ i f _, po_split i f hi⟩
  weq_iso := fun _ h => h
  weq_comp := fun hg hf => iso_comp hf hg
  gluing := fun _ _ _ _ _ _ h h' hi hf hl hr ha hb hd => glue h h' hi hf hl hr ha hb hd

def Wmono : WaldCat pairPointedCat where
  cof := fun f => Function.Injective f.toFun
  weq := IsIso
  cof_iso := fun _ ⟨g, h, _⟩ => split_inj ⟨g, h⟩
  cof_fromZero := fun _ x y _ => by cases x; cases y; rfl
  cof_comp := fun hg hf => hg.comp hf
  cof_pushout := fun i f hi => ⟨poObj i f, poL i f hi, poR i f, po_univ i f hi, Sum.inl_injective⟩
  weq_iso := fun _ h => h
  weq_comp := fun hg hf => iso_comp hf hg
  gluing := fun _ _ _ _ _ _ h h' hi hf hl hr ha hb hd => glue h h' hi hf hl hr ha hb hd

theorem noextra_iso {A B : PairObj} (f : PairHom A B)
    (hf : IsIso (C := pairPointedCat.toCat) f) : noExtraA A = noExtraA B := by
  obtain ⟨g, hg, hf⟩ := hf
  apply propext
  constructor
  · intro h x hx
    have hh := apply_eq hf x
    change f.toFun (g.toFun x) = x at hh
    rw [← hh, h _ (g.map_sub x hx), f.map_pt]
  · intro h x hx
    have hh := apply_eq hg x
    change g.toFun (f.toFun x) = x at hh
    rw [← hh, h _ (f.map_sub x hx), g.map_pt]

theorem split_noextra : IsWaldAdditive Wsplit propAndMon noExtraA := by
  refine ⟨propext ⟨fun _ => trivial, fun _ x _ => by cases x; rfl⟩,
    (fun w hw => noextra_iso w hw), ?_⟩
  intro A B Q i q z hi hp
  have hinj := split_inj hi
  let P := poObj i (pairPointedCat.toZero A)
  have hp₀ := po_univ i (pairPointedCat.toZero A) hinj
  obtain ⟨p, pl, pr, _⟩ := hp₀.2 q z hp.1
  have hpiso : IsIso (C := pairPointedCat.toCat) p :=
    glue hp₀ hp (by rw [pairPointedCat.id_comp, pairPointedCat.comp_id])
      (by rw [pairPointedCat.id_comp, pairPointedCat.comp_id])
      (by rw [pl, pairPointedCat.comp_id]) (by rw [pr, pairPointedCat.comp_id])
      (iso_id A) (iso_id B) (iso_id pairPointedCat.zero)
  change noExtraA B = (noExtraA A ∧ noExtraA Q)
  rw [← noextra_iso p hpiso]
  apply propext
  constructor
  · intro h
    refine ⟨fun a ha => hinj ((h _ (i.map_sub a ha)).trans i.map_pt.symm), ?_⟩
    intro x hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h b hb]
      exact (poL i (pairPointedCat.toZero A) hinj).map_pt
    · cases d; rfl
  · rintro ⟨ha, hq⟩ b hb
    have hh := hq (poMap i (pairPointedCat.toZero A) b) (Or.inl ⟨b, hb, rfl⟩)
    classical
    by_cases h : ∃ a, i.toFun a = b
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨r, hr⟩ := hi
      have hsub := r.map_sub _ hb
      have hri := apply_eq hr a
      change r.toFun (i.toFun a) = a at hri
      rw [hri] at hsub
      rw [ha a hsub, i.map_pt]
    · change poMap i (pairPointedCat.toZero A) b = Sum.inl () at hh
      simp [poMap, h] at hh

theorem not_split : ¬ IsSplitMono (C := pairPointedCat.toCat) monoPS := by
  rintro ⟨r, hr⟩
  have h := r.map_sub true trivial
  have hh := apply_eq hr true
  change r.toFun true = true at hh
  change r.toFun true = false at h
  rw [hh] at h
  contradiction

theorem not_mono_add : ¬ IsWaldAdditive Wmono propAndMon noExtraA := by
  intro h
  have hi : Function.Injective monoPS.toFun := fun _ _ h => h
  have hp := po_univ monoPS (pairPointedCat.toZero objP) hi
  have he := h.2.2 monoPS _ _ (show Wmono.cof monoPS from hi) hp
  change noExtraA objS = (noExtraA objP ∧ noExtraA (poObj monoPS (pairPointedCat.toZero objP))) at he
  have hP : noExtraA objP := fun _ h => h
  have hQ : noExtraA (poObj monoPS (pairPointedCat.toZero objP)) := by
    intro x hx
    cases x with
    | inl d => cases d; rfl
    | inr b => exact False.elim (b.property ⟨b.val, rfl⟩)
  have hS := (Eq.mpr he ⟨hP, hQ⟩) true trivial
  contradiction

end OMA.P_mo_339799

open OMA.P_mo_339799

theorem OMA.solution : type_of% @OMA.S_mo_339799.main := by
  refine ⟨pullback, ?_, ?_⟩
  · intro cat W₁ W₂ hc hw
    let F : ExactFunctor W₁ W₂ :=
      ⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl,
        ⟨cat.id _, iso_id _⟩, fun h => hc _ h, fun h => hw _ h, fun _ hp => hp⟩
    exact ⟨F, fun _ => rfl, fun m χ h => pullback W₁ W₂ F m χ h⟩
  · exact ⟨Wsplit, Wmono, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ => Iff.rfl, ⟨show Wmono.cof monoPS from (show Function.Injective monoPS.toFun from fun _ _ h => h), show ¬ Wsplit.cof monoPS from not_split⟩, split_noextra, not_mono_add⟩
