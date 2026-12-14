import OMAStatements.S_mo_113957

-- Crux: For every X Y : Z2Groupoid and p : Z2Functor X Y, if
-- IsIsofibration p.functor and HasHomotopyFixedPointLifting p, then for every
-- A B : Z2Groupoid, i : Z2Functor A B with IsInjectiveTrivialCofib i,
-- F : Z2Functor A X, G : Z2Functor B Y with F.comp p = i.comp G,
-- there exists H : Z2Functor B X with i.comp H = F and H.comp p = G.

open CategoryTheory OMA.S_mo_113957

namespace OMA
namespace Mo113957

noncomputable section

private theorem zext {A B : Z2Groupoid} {F G : Z2Functor A B}
    (h : F.functor = G.functor) : F = G := by
  cases F
  cases G
  cases h
  rfl

private def invol (X : Z2Groupoid) (x : X.obj) : X.act.obj (X.act.obj x) = x :=
  congrArg (fun K => K.obj x) X.act_inv

private def commObj {A B : Z2Groupoid} (F : Z2Functor A B) (a : A.obj) :
    F.functor.obj (A.act.obj a) = B.act.obj (F.functor.obj a) :=
  congrArg (fun K => K.obj a) F.comm

private theorem hom_chain {C : Type} [Category.{0, 0} C] {a b c d : C}
    (h : a = b) (h' : b = c) (k : c ⟶ d) :
    eqToHom h ≫ eqToHom h' ≫ k = eqToHom (h.trans h') ≫ k := by
  rw [← Category.assoc, eqToHom_trans]

private theorem hom_square {C D : Type} [Category.{0, 0} C] [Category.{0, 0} D]
    {L R : C ⥤ D} (h : L = R) {a b : C} (k : a ⟶ b) :
    L.map k ≫ eqToHom (congrArg (fun K => K.obj b) h) =
      eqToHom (congrArg (fun K => K.obj a) h) ≫ R.map k := by
  subst R
  simp

private theorem comm_map {A B : Z2Groupoid} (F : Z2Functor A B)
    {a b : A.obj} (k : a ⟶ b) :
    F.functor.map (A.act.map k) ≫ eqToHom (commObj F b) =
      eqToHom (commObj F a) ≫ B.act.map (F.functor.map k) :=
  hom_square F.comm k

private theorem invol_map (X : Z2Groupoid) {a b : X.obj} (k : a ⟶ b) :
    X.act.map (X.act.map k) ≫ eqToHom (invol X b) = eqToHom (invol X a) ≫ k :=
  hom_square X.act_inv k

private def turn {A B : Z2Groupoid} (i : Z2Functor A B)
    {a : A.obj} {b c : B.obj} (k : i.functor.obj a ⟶ b) (h : B.act.obj b = c) :
    i.functor.obj (A.act.obj a) ⟶ c :=
  eqToHom (commObj i a) ≫ B.act.map k ≫ eqToHom h

private theorem turn_precomp {A B : Z2Groupoid} (i : Z2Functor A B)
    {a a' : A.obj} {b c : B.obj} (l : a ⟶ a') (k : i.functor.obj a' ⟶ b)
    (h : B.act.obj b = c) :
    turn i (i.functor.map l ≫ k) h = i.functor.map (A.act.map l) ≫ turn i k h := by
  simp only [turn, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (eqToHom _) (B.act.map (i.functor.map l)), ← comm_map]
  simp only [Category.assoc]

private theorem turn_twice {A B : Z2Groupoid} (i : Z2Functor A B)
    {a : A.obj} {b c : B.obj} (k : i.functor.obj a ⟶ b)
    (h : B.act.obj b = c) (h' : B.act.obj c = b) :
    turn i (turn i k h) h' = i.functor.map (eqToHom (invol A a)) ≫ k := by
  simp only [turn, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rw [show (congrArg B.act.obj h).trans h' = invol B b from Subsingleton.elim _ _]
  rw [invol_map]
  simp only [← Category.assoc, eqToHom_trans]

private def squareObj {A B X Y : Z2Groupoid} {i : Z2Functor A B}
    {F : Z2Functor A X} {G : Z2Functor B Y} {p : Z2Functor X Y}
    (s : F.comp p = i.comp G) (a : A.obj) :
    p.functor.obj (F.functor.obj a) = G.functor.obj (i.functor.obj a) :=
  congrArg (fun K => K.functor.obj a) s

private theorem square_map {A B X Y : Z2Groupoid} {i : Z2Functor A B}
    {F : Z2Functor A X} {G : Z2Functor B Y} {p : Z2Functor X Y}
    (s : F.comp p = i.comp G) {a b : A.obj} (k : a ⟶ b) :
    p.functor.map (F.functor.map k) ≫ eqToHom (squareObj s b) =
      eqToHom (squareObj s a) ≫ G.functor.map (i.functor.map k) :=
  hom_square (congrArg Z2Functor.functor s) k

-- A chart specifies a lift of one object and of every arrow to it from the image of i.
private structure Chart {A B X Y : Z2Groupoid} (i : Z2Functor A B)
    (F : Z2Functor A X) (G : Z2Functor B Y) (p : Z2Functor X Y)
    (s : F.comp p = i.comp G) (b : B.obj) where
  x : X.obj
  px : p.functor.obj x = G.functor.obj b
  leg : ∀ (a : A.obj), (i.functor.obj a ⟶ b) → (F.functor.obj a ⟶ x)
  natural : ∀ {a a' : A.obj} (l : a ⟶ a') (k : i.functor.obj a' ⟶ b),
    leg a (i.functor.map l ≫ k) = F.functor.map l ≫ leg a' k
  over : ∀ (a : A.obj) (k : i.functor.obj a ⟶ b),
    p.functor.map (leg a k) ≫ eqToHom px = eqToHom (squareObj s a) ≫ G.functor.map k

variable {A B X Y : Z2Groupoid} {i : Z2Functor A B}
  {F : Z2Functor A X} {G : Z2Functor B Y} {p : Z2Functor X Y}
  {s : F.comp p = i.comp G}

private abbrev chartAt [i.functor.Full] [i.functor.Faithful] {b : B.obj}
    (a : A.obj) (t : i.functor.obj a ⟶ b)
    (x : X.obj) (px : p.functor.obj x = G.functor.obj b) (g : F.functor.obj a ⟶ x)
    (hg : p.functor.map g ≫ eqToHom px = eqToHom (squareObj s a) ≫ G.functor.map t) :
    Chart i F G p s b where
  x := x
  px := px
  leg a' k := F.functor.map (i.functor.preimage (k ≫ inv t)) ≫ g
  natural l k := by
    rw [Category.assoc, Functor.preimage_comp, Functor.preimage_map,
      Functor.map_comp, Category.assoc]
  over a' k := by
    simp only [Functor.map_comp, Category.assoc, hg]
    rw [← Category.assoc (p.functor.map _) (eqToHom _), square_map s]
    simp only [Category.assoc, Functor.map_preimage, Functor.map_comp, Functor.map_inv, IsIso.inv_hom_id, Category.comp_id]

private theorem chartAt_leg [i.functor.Full] [i.functor.Faithful] {b : B.obj}
    (a : A.obj) (t : i.functor.obj a ⟶ b)
    (x : X.obj) (px : p.functor.obj x = G.functor.obj b) (g : F.functor.obj a ⟶ x)
    (hg : p.functor.map g ≫ eqToHom px = eqToHom (squareObj s a) ≫ G.functor.map t) :
    (chartAt (s := s) a t x px g hg).leg a t = g := by
  simp [chartAt]

private def Compatible {b c : B.obj} (L : Chart i F G p s b) (M : Chart i F G p s c)
    (hb : B.act.obj b = c) : Prop :=
  ∃ hx : X.act.obj L.x = M.x, ∀ (a : A.obj) (t : i.functor.obj a ⟶ b),
    M.leg (A.act.obj a) (turn i t hb) = turn F (L.leg a t) hx

private theorem compatible_at [i.functor.Full] {b c : B.obj}
    {L : Chart i F G p s b} {M : Chart i F G p s c} (hb : B.act.obj b = c)
    (hx : X.act.obj L.x = M.x) (a : A.obj) (t : i.functor.obj a ⟶ b)
    (h : M.leg (A.act.obj a) (turn i t hb) = turn F (L.leg a t) hx) :
    Compatible L M hb := by
  refine ⟨hx, fun a' k => ?_⟩
  let l := i.functor.preimage (k ≫ inv t)
  have hl : i.functor.map l ≫ t = k := by simp [l]
  rw [← hl, L.natural, turn_precomp, turn_precomp, M.natural, h]

private theorem compatible_symm {b c : B.obj}
    {L : Chart i F G p s b} {M : Chart i F G p s c}
    {hb : B.act.obj b = c} (hc : B.act.obj c = b) (h : Compatible L M hb) :
    Compatible M L hc := by
  obtain ⟨hx, h⟩ := h
  let hy : X.act.obj M.x = L.x := (congrArg X.act.obj hx).symm.trans (invol X L.x)
  refine ⟨hy, ?_⟩
  intro a k
  let l := turn i k hc
  have step := h (A.act.obj a) l
  rw [turn_twice, M.natural] at step
  have step' := congrArg (fun f => turn F f hy) step
  rw [turn_precomp, turn_twice] at step'
  dsimp [l] at step'
  have hnat := comm_map F (eqToHom (invol A a))
  simp only [eqToHom_map, eqToHom_trans] at hnat
  have he : F.functor.map (A.act.map (eqToHom (invol A a))) =
      F.functor.map (eqToHom (invol A (A.act.obj a))) := by
    simp only [eqToHom_map]
  rw [he] at step'
  exact ((cancel_epi (F.functor.map (eqToHom (invol A (A.act.obj a))))).mp step').symm


private theorem turn_base {a : A.obj} {b c : B.obj} (t : i.functor.obj a ⟶ b)
    (hb : B.act.obj b = c) :
    eqToHom (squareObj s (A.act.obj a)) ≫ G.functor.map (turn i t hb) =
      eqToHom ((congrArg p.functor.obj (commObj F a)).trans
        (commObj p (F.functor.obj a))) ≫
      Y.act.map (eqToHom (squareObj s a) ≫ G.functor.map t) ≫
      eqToHom ((commObj G b).symm.trans (congrArg G.functor.obj hb)) := by
  simp only [turn, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rw [← eqToHom_trans (commObj G b) ((commObj G b).symm.trans (congrArg G.functor.obj hb))]
  rw [← Category.assoc (G.functor.map (B.act.map t)), comm_map G t]
  simp only [Category.assoc, hom_chain]

private theorem turn_over {a : A.obj} {b c : B.obj} {x x' : X.obj}
    (px : p.functor.obj x = G.functor.obj b) (px' : p.functor.obj x' = G.functor.obj c)
    (t : i.functor.obj a ⟶ b) (g : F.functor.obj a ⟶ x)
    (hg : p.functor.map g ≫ eqToHom px = eqToHom (squareObj s a) ≫ G.functor.map t)
    (hb : B.act.obj b = c) (hx : X.act.obj x = x') :
    p.functor.map (turn F g hx) ≫ eqToHom px' =
      eqToHom (squareObj s (A.act.obj a)) ≫ G.functor.map (turn i t hb) := by
  rw [turn_base (s := s) t hb, ← hg]
  simp only [turn, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rw [← eqToHom_trans (commObj p x)
    ((congrArg Y.act.obj px).trans ((commObj G b).symm.trans (congrArg G.functor.obj hb)))]
  rw [← Category.assoc (p.functor.map (X.act.map g)), comm_map p g]
  simp only [Category.assoc, hom_chain]

-- Comparing an anchor arrow with its translate gives the cocycle at a fixed object.
private theorem fixed_chart [i.functor.Full] [i.functor.Faithful]
    (hp : HasHomotopyFixedPointLifting p) {b : B.obj} (hb : B.act.obj b = b)
    (a : A.obj) (t : i.functor.obj a ⟶ b) :
    ∃ L : Chart i F G p s b, Compatible L L hb := by
  let t' := turn i t hb
  let l := i.functor.preimage (t ≫ inv t')
  have hl : i.functor.map l ≫ t' = t := by simp [l]
  have hla : i.functor.map (A.act.map l) ≫ i.functor.map (eqToHom (invol A a)) ≫ t = t' := by
    have h := congrArg (fun k => turn i k hb) hl
    rw [turn_precomp] at h
    change i.functor.map (A.act.map l) ≫ turn i (turn i t hb) hb = t' at h
    simpa only [turn_twice] using h
  have hl_inv : l ≫ A.act.map l ≫ eqToHom (invol A a) = 𝟙 a := by
    apply i.functor.map_injective
    apply (cancel_mono t).mp
    simp only [Functor.map_comp, Functor.map_id, Category.assoc, Category.id_comp, hla, hl]
  let u := F.functor.map l ≫ eqToHom (commObj F a)
  have hu : u ≫ X.act.map u ≫ eqToHom (invol X (F.functor.obj a)) = 𝟙 _ := by
    dsimp [u]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    rw [← Category.assoc (eqToHom _) (X.act.map (F.functor.map l)), ← comm_map]
    simp only [Category.assoc, eqToHom_trans]
    have he :
        (commObj F (A.act.obj a)).trans
          ((congrArg X.act.obj (commObj F a)).trans (invol X (F.functor.obj a))) =
        congrArg F.functor.obj (invol A a) := Subsingleton.elim _ _
    rw [he, ← eqToHom_map F.functor (invol A a), ← F.functor.map_comp,
      ← F.functor.map_comp, hl_inv, Functor.map_id]
  let hy := (commObj G b).symm.trans (congrArg G.functor.obj hb)
  let f := eqToHom (squareObj s a) ≫ G.functor.map t
  have hf : p.functor.map u ≫ eqToHom (commObj p (F.functor.obj a)) ≫
      Y.act.map f ≫ eqToHom hy = f := by
    dsimp [u, f, hy]
    rw [Functor.map_comp, eqToHom_map, Category.assoc, hom_chain]
    rw [← turn_base (s := s) t hb, ← Category.assoc (p.functor.map _) (eqToHom _),
      square_map s l]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hl]
  obtain ⟨x, hx, px, g, hg, he⟩ := hp _ u hu _ hy f hf
  let L := chartAt (s := s) a t x px g hg
  refine ⟨L, compatible_at hb hx a t ?_⟩
  change L.leg (A.act.obj a) t' = turn F (L.leg a t) hx
  have hgL : L.leg a t = g := chartAt_leg a t x px g hg
  have hn := L.natural l t'
  rw [hl, hgL] at hn
  rw [hgL]
  apply (cancel_epi (F.functor.map l)).mp
  rw [← hn]
  simpa only [turn, u, Category.assoc] using he.symm


private theorem has_anchor [i.functor.EssSurj] (b : B.obj) :
    ∃ a : A.obj, Nonempty (i.functor.obj a ⟶ b) := by
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := i.functor) b
  exact ⟨a, ⟨e.hom⟩⟩

private def anchor [i.functor.EssSurj] (b : B.obj) : A.obj :=
  Classical.choose (has_anchor (i := i) b)

private def link [i.functor.EssSurj] (b : B.obj) : i.functor.obj (anchor (i := i) b) ⟶ b :=
  Classical.choice (Classical.choose_spec (has_anchor (i := i) b))

private abbrev imageChart [i.functor.Full] [i.functor.Faithful] (a : A.obj) :
    Chart i F G p s (i.functor.obj a) :=
  chartAt (s := s) a (𝟙 _) (F.functor.obj a) (squareObj s a) (𝟙 _) (by simp)

private theorem imageChart_leg [i.functor.Full] [i.functor.Faithful] (a : A.obj) :
    (imageChart (s := s) a).leg a (𝟙 _) = 𝟙 _ :=
  chartAt_leg a _ _ _ _ _

private theorem image_compatible [i.functor.Full] [i.functor.Faithful] (a : A.obj) :
    Compatible (imageChart (s := s) a) (imageChart (s := s) (A.act.obj a))
      (commObj i a).symm := by
  refine compatible_at (commObj i a).symm (commObj F a).symm a (𝟙 _) ?_
  rw [imageChart_leg]
  have turnId {D : Z2Groupoid} (j : Z2Functor A D) :
      turn j (𝟙 (j.functor.obj a)) (commObj j a).symm = 𝟙 _ := by
    simp [turn, eqToHom_trans]
  rw [turnId, turnId, imageChart_leg]

private abbrev shiftedChart [i.functor.IsEquivalence] {b c : B.obj} (L : Chart i F G p s b)
    (hb : B.act.obj b = c) : Chart i F G p s c :=
  let a := anchor (i := i) b
  let t := link (i := i) b
  let px := (commObj p L.x).trans ((congrArg Y.act.obj L.px).trans
    ((commObj G b).symm.trans (congrArg G.functor.obj hb)))
  chartAt (s := s) (A.act.obj a) (turn i t hb) (X.act.obj L.x) px
    (turn F (L.leg a t) rfl) (turn_over (s := s) L.px px t _ (L.over a t) hb rfl)

private theorem shifted_compatible [i.functor.IsEquivalence] {b c : B.obj}
    (L : Chart i F G p s b) (hb : B.act.obj b = c) :
    Compatible L (shiftedChart L hb) hb := by
  apply compatible_at hb rfl (anchor (i := i) b) (link (i := i) b)
  simp [shiftedChart, chartAt]

private theorem find_chart [i.functor.IsEquivalence] (hp : IsIsofibration p.functor)
    (b : B.obj) : Nonempty (Chart i F G p s b) := by
  let a := anchor (i := i) b
  let t := link (i := i) b
  obtain ⟨x, px, g, hg⟩ := hp (F.functor.obj a) (G.functor.obj b)
    (eqToHom (squareObj s a) ≫ G.functor.map t)
  exact ⟨chartAt a t x px g hg⟩

private def orbitRep (B : Z2Groupoid) (b : B.obj) : B.obj :=
  Classical.choose (show ∃ r, b = r ∨ b = B.act.obj r from ⟨b, Or.inl rfl⟩)

private theorem orbitRep_spec (b : B.obj) :
    b = orbitRep B b ∨ b = B.act.obj (orbitRep B b) :=
  Classical.choose_spec (show ∃ r, b = r ∨ b = B.act.obj r from ⟨b, Or.inl rfl⟩)

private theorem orbitRep_act (b : B.obj) : orbitRep B (B.act.obj b) = orbitRep B b := by
  unfold orbitRep
  congr 1
  apply funext
  intro r
  apply propext
  constructor
  · rintro (h | h)
    · exact Or.inr ((invol B b).symm.trans (congrArg B.act.obj h))
    · exact Or.inl ((invol B b).symm.trans ((congrArg B.act.obj h).trans (invol B r)))
  · rintro (rfl | h)
    · exact Or.inr rfl
    · exact Or.inl ((congrArg B.act.obj h).trans (invol B r))

private def onOrbit [i.functor.IsEquivalence] {r b : B.obj}
    (L : Chart i F G p s r) (h : b = r ∨ b = B.act.obj r) : Chart i F G p s b := by
  classical
  exact if hr : r = b then hr ▸ L else
    shiftedChart L ((h.resolve_left (fun e => hr e.symm)).symm)

private theorem orbit_compatible [i.functor.IsEquivalence] {r b c : B.obj}
    (L : Chart i F G p s r)
    (hL : ∀ h : B.act.obj r = r, Compatible L L h)
    (h : b = r ∨ b = B.act.obj r) (h' : c = r ∨ c = B.act.obj r)
    (hb : B.act.obj b = c) : Compatible (onOrbit L h) (onOrbit L h') hb := by
  classical
  have hr : onOrbit (b := r) L (Or.inl rfl) = L := by simp [onOrbit]
  have center {d : B.obj} (hd : B.act.obj r = d) (hm : d = r ∨ d = B.act.obj r) :
      Compatible L (onOrbit L hm) hd := by
    by_cases e : r = d
    · cases e
      rw [hr]
      exact hL hd
    · rw [onOrbit, dif_neg e]
      exact shifted_compatible L hd
  rcases h with h | h
  · subst b
    rw [hr]
    exact center hb h'
  · subst b
    have finish {d : B.obj} (e : d = r) (hd : B.act.obj (B.act.obj r) = d)
        (hm : d = r ∨ d = B.act.obj r) :
        Compatible (onOrbit L (Or.inr rfl)) (onOrbit L hm) hd := by
      cases e
      rw [hr]
      exact compatible_symm hd (center rfl (Or.inr rfl))
    exact finish (hb.symm.trans (invol B r)) hb h'


private theorem along_compatible (C : ∀ b, Chart i F G p s b) {b c : B.obj}
    (h : B.act.obj b = c) (hC : Compatible (C b) (C c) h) :
    Compatible (C b) (C (B.act.obj b)) rfl := by
  cases h
  exact hC

private theorem onOrbit_congr [i.functor.IsEquivalence] (seed : ∀ b, Chart i F G p s b)
    {r r' b : B.obj} (e : r = r') (h : b = r ∨ b = B.act.obj r)
    (h' : b = r' ∨ b = B.act.obj r') :
    onOrbit (seed r) h = onOrbit (seed r') h' := by
  subst r'
  rfl

-- Keep the canonical charts on the image and extend each remaining orbit from a representative.
private theorem chart_family [i.functor.IsEquivalence] (hi : Function.Injective i.functor.obj)
    (hp : IsIsofibration p.functor) (hfp : HasHomotopyFixedPointLifting p) :
    ∃ C : ∀ b, Chart i F G p s b,
      (∀ a, C (i.functor.obj a) = imageChart a) ∧
      ∀ b, Compatible (C b) (C (B.act.obj b)) rfl := by
  classical
  have seedSpec (b : B.obj) : ∃ L : Chart i F G p s b,
      ∀ h : B.act.obj b = b, Compatible L L h := by
    by_cases h : B.act.obj b = b
    · obtain ⟨L, hL⟩ := fixed_chart (s := s) hfp h (anchor b) (link b)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨Classical.choice (find_chart (s := s) hp b), fun e => (h e).elim⟩
  let seed (b : B.obj) := Classical.choose (seedSpec b)
  let C (b : B.obj) : Chart i F G p s b :=
    if h : ∃ a, i.functor.obj a = b then Classical.choose_spec h ▸ imageChart (Classical.choose h)
    else onOrbit (seed (orbitRep B b)) (orbitRep_spec b)
  have hC (a : A.obj) : C (i.functor.obj a) = imageChart a := by
    let h : ∃ a', i.functor.obj a' = i.functor.obj a := ⟨a, rfl⟩
    have transfer (a' : A.obj) (he : a' = a) (e : i.functor.obj a' = i.functor.obj a) :
        (e ▸ imageChart (s := s) a') = imageChart a := by
      subst a'
      rfl
    exact (dif_pos h).trans (transfer _ (hi (Classical.choose_spec h)) _)
  refine ⟨C, hC, ?_⟩
  intro b
  by_cases h : ∃ a, i.functor.obj a = b
  · obtain ⟨a, rfl⟩ := h
    have he := (commObj i a).symm
    have hC' := hC (A.act.obj a)
    have hI := image_compatible (s := s) a
    rw [← hC a, ← hC'] at hI
    exact along_compatible C he hI
  · have h' : ¬ ∃ a, i.functor.obj a = B.act.obj b := by
      rintro ⟨a, ha⟩
      exact h ⟨A.act.obj a, (commObj i a).trans ((congrArg B.act.obj ha).trans (invol B b))⟩
    dsimp only [C]
    rw [dif_neg h, dif_neg h']
    have hr := orbitRep_act (B := B) b
    have hmem : B.act.obj b = orbitRep B b ∨ B.act.obj b = B.act.obj (orbitRep B b) :=
      hr ▸ orbitRep_spec (B.act.obj b)
    rw [onOrbit_congr seed hr (orbitRep_spec (B.act.obj b)) hmem]
    exact orbit_compatible _ (Classical.choose_spec (seedSpec _)) _ _ rfl


private theorem square_ext {C D : Type} [Category.{0, 0} C] [Category.{0, 0} D]
    {L R : C ⥤ D} (ho : ∀ a, L.obj a = R.obj a)
    (hm : ∀ {a b} (k : a ⟶ b),
      L.map k ≫ eqToHom (ho b) = eqToHom (ho a) ≫ R.map k) : L = R := by
  refine Functor.ext ho (fun a b k => ?_)
  apply (cancel_mono (eqToHom (ho b))).mp
  rw [hm]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

-- A chart leg determines the extension on a morphism by cancellation.
private def extendMap [i.functor.EssSurj] (C : ∀ b, Chart i F G p s b) {b c : B.obj}
    (k : b ⟶ c) : (C b).x ⟶ (C c).x :=
  inv ((C b).leg (anchor b) (link b)) ≫ (C c).leg (anchor b) (link b ≫ k)

private theorem extendMap_leg [i.functor.EssSurj] [i.functor.Full]
    (C : ∀ b, Chart i F G p s b) {b c : B.obj} (k : b ⟶ c)
    (a : A.obj) (t : i.functor.obj a ⟶ b) :
    (C b).leg a t ≫ extendMap C k = (C c).leg a (t ≫ k) := by
  let l := i.functor.preimage (t ≫ inv (link b))
  have hl : i.functor.map l ≫ link b = t := by simp [l]
  rw [← hl, (C b).natural, Category.assoc]
  simp only [extendMap, IsIso.hom_inv_id_assoc, Category.assoc, (C c).natural]

private def extendFunctor [i.functor.IsEquivalence] (C : ∀ b, Chart i F G p s b) :
    B.obj ⥤ X.obj where
  obj b := (C b).x
  map := extendMap C
  map_id b := by
    simp [extendMap]
  map_comp {b c d} k l := by
    apply (cancel_epi ((C b).leg (anchor b) (link b))).mp
    rw [← Category.assoc, extendMap_leg, extendMap_leg, extendMap_leg, Category.assoc]

private theorem extension_comm [i.functor.IsEquivalence] (C : ∀ b, Chart i F G p s b)
    (hC : ∀ b, Compatible (C b) (C (B.act.obj b)) rfl) :
    B.act ⋙ extendFunctor C = extendFunctor C ⋙ X.act := by
  classical
  let h (b : B.obj) := Classical.choose (hC b)
  have he (b : B.obj) := Classical.choose_spec (hC b)
  symm
  refine square_ext (fun b => h b) (fun {b c} k => ?_)
  change X.act.map (extendMap C k) ≫ eqToHom (h c) =
    eqToHom (h b) ≫ extendMap C (B.act.map k)
  let a := anchor (i := i) b
  let t := link (i := i) b
  apply (cancel_epi (eqToHom (commObj F a) ≫ X.act.map ((C b).leg a t))).mp
  simp only [Category.assoc]
  rw [← Category.assoc (X.act.map _), ← Functor.map_comp, extendMap_leg]
  suffices hs : turn F ((C c).leg a (t ≫ k)) (h c) =
      turn F ((C b).leg a t) (h b) ≫ extendMap C (B.act.map k) by
    simpa only [turn, Category.assoc] using hs
  rw [← he c a (t ≫ k), ← he b a t, extendMap_leg]
  simp [turn, Category.assoc]

private theorem extension_bottom [i.functor.IsEquivalence] (C : ∀ b, Chart i F G p s b) :
    extendFunctor C ⋙ p.functor = G.functor := by
  apply square_ext (fun b => (C b).px)
  intro b c k
  change p.functor.map (extendMap C k) ≫ eqToHom (C c).px =
    eqToHom (C b).px ≫ G.functor.map k
  let a := anchor (i := i) b
  let t := link (i := i) b
  apply (cancel_epi (p.functor.map ((C b).leg a t))).mp
  rw [← Category.assoc (p.functor.map _) (p.functor.map _), ← Functor.map_comp,
    extendMap_leg, (C c).over, ← Category.assoc (p.functor.map _) (eqToHom _), (C b).over]
  simp [Category.assoc]

private theorem image_leg_normal [i.functor.IsEquivalence] (a : A.obj)
    (L : Chart i F G p s (i.functor.obj a)) (h : L = imageChart a) :
    L.leg a (𝟙 _) ≫ eqToHom (congrArg Chart.x h) = 𝟙 (F.functor.obj a) := by
  subst L
  simp [imageChart_leg]

private theorem extension_top [i.functor.IsEquivalence] (C : ∀ b, Chart i F G p s b)
    (hC : ∀ a, C (i.functor.obj a) = imageChart a) :
    i.functor ⋙ extendFunctor C = F.functor := by
  let ho (a : A.obj) := congrArg Chart.x (hC a)
  apply square_ext ho
  intro a b k
  change extendMap C (i.functor.map k) ≫ eqToHom (ho b) = eqToHom (ho a) ≫ F.functor.map k
  apply (cancel_epi ((C (i.functor.obj a)).leg a (𝟙 _))).mp
  rw [← Category.assoc, extendMap_leg, Category.id_comp,
    ← Category.comp_id (i.functor.map k), (C (i.functor.obj b)).natural]
  simp only [Category.assoc, image_leg_normal _ _ (hC b), Category.comp_id]
  rw [← Category.assoc, image_leg_normal _ _ (hC a), Category.id_comp]

private theorem injective_of_lifts (p : Z2Functor X Y) (hp : IsIsofibration p.functor)
    (hfp : HasHomotopyFixedPointLifting p) : IsInjectiveFibration p := by
  intro A B i hi F G s
  letI := hi.2
  obtain ⟨C, himage, hcompat⟩ := chart_family (s := s) hi.1 hp hfp
  exact ⟨⟨extendFunctor C, extension_comm C hcompat⟩,
    zext (extension_top C himage), zext (extension_bottom C)⟩


-- The test groupoids have one morphism between any two objects with the same key.
private structure Thin {κ : Type} (α : Type) (key : α → κ) where
  val : α

private instance {α κ : Type} {key : α → κ} : Groupoid (Thin α key) where
  Hom a b := PLift (key a.val = key b.val)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩

private instance {α κ : Type} {key : α → κ} {a b : Thin α key} :
    Subsingleton (a ⟶ b) := by
  change Subsingleton (PLift _)
  infer_instance

private def thinExt {α κ β κ₂ : Type} {key : α → κ} {key' : β → κ₂}
    {L R : Thin α key ⥤ Thin β key'} (h : ∀ a, L.obj a = R.obj a) : L = R :=
  Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

private abbrev thinMap {α κ β κ₂ : Type} {key : α → κ} {key' : β → κ₂}
    (j : α → β) (hj : ∀ {a b}, key a = key b → key' (j a) = key' (j b)) :
    Thin α key ⥤ Thin β key' where
  obj a := ⟨j a.val⟩
  map f := ⟨hj f.down⟩

private abbrev thinZ {α κ : Type} (key : α → κ) (σ : α → α)
    (hσ : Function.Involutive σ)
    (hs : ∀ {a b}, key a = key b → key (σ a) = key (σ b)) : Z2Groupoid where
  obj := Thin α key
  act := thinMap σ hs
  act_inv := thinExt (fun a => congrArg Thin.mk (hσ a.val))

-- A choice of an arrow from the base of each component determines the functor.
private abbrev thinPotential {α κ : Type} {key : α → κ} {D : Type}
    [Groupoid.{0, 0} D] (base : κ → D) (v : α → D) (t : ∀ a, base (key a) ⟶ v a) :
    Thin α key ⥤ D where
  obj a := v a.val
  map {a b} f := inv (t a.val) ≫ eqToHom (congrArg base f.down) ≫ t b.val
  map_id a := by simp
  map_comp f g := by
    simp [Category.assoc, hom_chain]

private theorem potential_leg {α κ : Type} {key : α → κ} {D : Type}
    [Groupoid.{0, 0} D] {base : κ → D} {v : α → D} {t : ∀ a, base (key a) ⟶ v a}
    {a b : Thin α key} (f : a ⟶ b) :
    t a.val ≫ (thinPotential base v t).map f =
      eqToHom (congrArg base f.down) ≫ t b.val := by
  simp

private theorem potential_comm {α κ : Type} {key : α → κ} {σ : α → α}
    (hσ : Function.Involutive σ)
    (hs : ∀ {a b}, key a = key b → key (σ a) = key (σ b))
    {D : Z2Groupoid} (base : κ → D.obj) (v : α → D.obj)
    (t : ∀ a, base (key a) ⟶ v a)
    (h : ∀ a, v (σ a) = D.act.obj (v a))
    (w : ∀ a, base (key (σ a)) ⟶ D.act.obj (base (key a)))
    (hw : ∀ {a b} (e : key a = key b),
      eqToHom (congrArg base (hs e)) ≫ w b =
        w a ≫ D.act.map (eqToHom (congrArg base e)))
    (ht : ∀ a, t (σ a) ≫ eqToHom (h a) = w a ≫ D.act.map (t a)) :
    (thinZ key σ hσ hs).act ⋙ thinPotential base v t = thinPotential base v t ⋙ D.act := by
  refine square_ext (fun a => h a.val) (fun {a b} f => ?_)
  change (thinPotential base v t).map (show (⟨σ a.val⟩ : Thin α key) ⟶ ⟨σ b.val⟩
      from ⟨hs f.down⟩) ≫ eqToHom (h b.val) =
    eqToHom (h a.val) ≫ D.act.map ((thinPotential base v t).map f)
  apply (cancel_epi (t (σ a.val))).mp
  rw [← Category.assoc, potential_leg]
  rw [Category.assoc, ht, ← Category.assoc (eqToHom _) (w _), hw f.down]
  rw [← Category.assoc (t (σ a.val)), ht]
  simp only [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id_assoc]

private theorem thinEquiv {α κ β κ₂ : Type} {key : α → κ} {key' : β → κ₂}
    {j : α → β} {hj : ∀ {a b}, key a = key b → key' (j a) = key' (j b)}
    (full : ∀ {a b}, key' (j a) = key' (j b) → key a = key b)
    (surj : ∀ b, ∃ a, key' (j a) = key' b) :
    (thinMap j hj).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨⟨full f.down⟩, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun ⟨b⟩ => by
    obtain ⟨a, e⟩ := surj b
    exact ⟨⟨a⟩, ⟨⟨⟨e⟩, ⟨e.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩

private theorem thinInjective {α κ β κ₂ : Type} {key : α → κ} {key' : β → κ₂}
    {j : α → β} {hj : ∀ {a b}, key a = key b → key' (j a) = key' (j b)}
    (h : Function.Injective j) : Function.Injective (thinMap j hj : Thin α key ⥤ Thin β key').obj :=
  fun ⟨a⟩ ⟨b⟩ e => congrArg Thin.mk (h (congrArg Thin.val e))


private abbrev freeDiscrete : Z2Groupoid :=
  thinZ (fun b : Bool => b) Bool.not Bool.not_not (fun e => congrArg Bool.not e)

private abbrev freeInterval : Z2Groupoid :=
  thinZ (Prod.fst : Bool × Bool → Bool) (fun b => (!b.1, b.2))
    (fun ⟨b, c⟩ => congrArg (fun d => (d, c)) (Bool.not_not b))
    (fun e => congrArg Bool.not e)

private abbrev discreteInclusion : Z2Functor freeDiscrete freeInterval where
  functor := thinMap (fun b => (b, false)) (fun e => e)
  comm := thinExt (fun _ => rfl)

private theorem discreteInclusion_trivial : IsInjectiveTrivialCofib discreteInclusion :=
  ⟨thinInjective (j := fun b : Bool => (b, false)) (key := id) (key' := Prod.fst) (hj := fun e => e)
      (fun _ _ e => congrArg Prod.fst e),
    thinEquiv (j := fun b : Bool => (b, false)) (key := id) (key' := Prod.fst) (hj := fun e => e)
      (fun e => e) (fun b => ⟨b.1, rfl⟩)⟩

private theorem lift_image_arrow {a : A.obj} {b : B.obj} (H : Z2Functor B X)
    (ht : i.comp H = F) (hb : H.comp p = G) (k : i.functor.obj a ⟶ b)
    (e : p.functor.obj (F.functor.obj a) = G.functor.obj (i.functor.obj a)) :
    let ha : H.functor.obj (i.functor.obj a) = F.functor.obj a :=
      congrArg (fun K => K.functor.obj a) ht
    let hp : p.functor.obj (H.functor.obj b) = G.functor.obj b :=
      congrArg (fun K => K.functor.obj b) hb
    p.functor.map (eqToHom ha.symm ≫ H.functor.map k) ≫ eqToHom hp =
      eqToHom e ≫ G.functor.map k := by
  intro ha hp
  let ho : p.functor.obj (H.functor.obj (i.functor.obj a)) = G.functor.obj (i.functor.obj a) :=
    congrArg (fun K => K.functor.obj (i.functor.obj a)) hb
  have hm := hom_square (congrArg Z2Functor.functor hb) k
  change p.functor.map (H.functor.map k) ≫ eqToHom hp = eqToHom ho ≫ G.functor.map k at hm
  rw [Functor.map_comp, Category.assoc, hm]
  rw [eqToHom_map, hom_chain]

private theorem injective_iso {X Y : Z2Groupoid} (p : Z2Functor X Y)
    (hp : IsInjectiveFibration p) : IsIsofibration p.functor := by
  intro x y f
  let vA (b : Bool) := if b then X.act.obj x else x
  have hvA (b : Bool) : vA (!b) = X.act.obj (vA b) := by
    cases b
    · rfl
    · exact (invol X x).symm
  let F : Z2Functor freeDiscrete X :=
    ⟨thinPotential vA vA (fun b => 𝟙 (vA b)),
      potential_comm (key := fun b : Bool => b) (σ := Bool.not) (D := X) Bool.not_not (fun e => congrArg Bool.not e)
        vA vA (fun b => 𝟙 (vA b)) hvA (fun b => eqToHom (hvA b))
        (fun {_ _} e => by cases e; simp) (fun _ => by simp)⟩
  let base (b : Bool) := p.functor.obj (vA b)
  have hbase (b : Bool) : base (!b) = Y.act.obj (base b) :=
    (congrArg p.functor.obj (hvA b)).trans (commObj p (vA b))
  let v : Bool × Bool → Y.obj
    | (b, false) => base b
    | (false, true) => y
    | (true, true) => Y.act.obj y
  let t : ∀ b : Bool × Bool, base b.1 ⟶ v b
    | (b, false) => 𝟙 (base b)
    | (false, true) => f
    | (true, true) => eqToHom (hbase false) ≫ Y.act.map f
  have hv (b : Bool × Bool) : v (!b.1, b.2) = Y.act.obj (v b) := by
    rcases b with ⟨b, s⟩
    cases s
    · exact hbase b
    · cases b
      · rfl
      · exact (invol Y y).symm
  have ht (b : Bool × Bool) : t (!b.1, b.2) ≫ eqToHom (hv b) =
      eqToHom (hbase b.1) ≫ Y.act.map (t b) := by
    rcases b with ⟨b, s⟩
    cases s
    · change 𝟙 _ ≫ eqToHom _ = eqToHom _ ≫ Y.act.map (𝟙 _)
      simp
    · cases b
      · change (eqToHom (hbase false) ≫ Y.act.map f) ≫ eqToHom rfl =
          eqToHom (hbase false) ≫ Y.act.map f
        exact Category.comp_id _
      · change f ≫ eqToHom (invol Y y).symm =
          eqToHom (hbase true) ≫ Y.act.map (eqToHom (hbase false) ≫ Y.act.map f)
        have hf : Y.act.map (Y.act.map f) =
            eqToHom (invol Y (base false)) ≫ f ≫ eqToHom (invol Y y).symm :=
          Functor.congr_hom Y.act_inv f
        rw [Functor.map_comp, eqToHom_map, hf]
        simp only [Category.assoc, hom_chain, eqToHom_refl, Category.id_comp]
  let G : Z2Functor freeInterval Y :=
    ⟨thinPotential base v t,
      potential_comm (key := Prod.fst) (D := Y) (fun ⟨b, c⟩ => congrArg (fun d => (d, c)) (Bool.not_not b))
        (fun e => congrArg Bool.not e) base v t hv (fun b => eqToHom (hbase b.1))
        (fun _ => by rw [eqToHom_map, eqToHom_trans, eqToHom_trans]) ht⟩
  have sq : F.comp p = discreteInclusion.comp G := by
    apply zext
    refine square_ext (fun _ => rfl) (fun {a b} k => ?_)
    have e : a = b := by
      rcases a with ⟨a⟩
      rcases b with ⟨b⟩
      exact congrArg Thin.mk k.down
    subst b
    have hk : k = 𝟙 a := Subsingleton.elim _ _
    simp [hk]
  obtain ⟨H, htop, hbot⟩ := hp discreteInclusion discreteInclusion_trivial F G sq
  let a : freeDiscrete.obj := ⟨false⟩
  let b : freeInterval.obj := ⟨(false, true)⟩
  let k : discreteInclusion.functor.obj a ⟶ b := ⟨rfl⟩
  let e : H.functor.obj (discreteInclusion.functor.obj a) = x :=
    congrArg (fun K => K.functor.obj a) htop
  let px : p.functor.obj (H.functor.obj b) = y :=
    congrArg (fun K => K.functor.obj b) hbot
  refine ⟨H.functor.obj b, px, eqToHom e.symm ≫ H.functor.map k, ?_⟩
  have h := lift_image_arrow H htop hbot k rfl
  have hG : G.functor.map k = f := by
    change inv (𝟙 (p.functor.obj x)) ≫ eqToHom rfl ≫ f = f
    simp
  rw [hG, eqToHom_refl, Category.id_comp] at h
  exact h


private abbrev freeConnected : Z2Groupoid :=
  thinZ (fun _ : Bool => ()) Bool.not Bool.not_not (fun _ => rfl)

private abbrev fixedInterval : Z2Groupoid :=
  thinZ (fun _ : Option Bool => ()) (Option.map Bool.not)
    (fun
      | none => rfl
      | some b => congrArg some (Bool.not_not b))
    (fun _ => rfl)

private abbrev fixedInclusion : Z2Functor freeConnected fixedInterval where
  functor := thinMap some (fun _ => rfl)
  comm := thinExt (fun _ => rfl)

private theorem fixedInclusion_trivial : IsInjectiveTrivialCofib fixedInclusion :=
  ⟨thinInjective (key := fun _ : Bool => ()) (key' := fun _ : Option Bool => ())
      (j := some) (hj := fun _ => rfl) (fun _ _ => Option.some.inj),
    thinEquiv (key := fun _ : Bool => ()) (key' := fun _ : Option Bool => ())
      (j := some) (hj := fun _ => rfl) (fun _ => rfl) (fun _ => ⟨false, rfl⟩)⟩

private theorem injective_fixed {X Y : Z2Groupoid} (p : Z2Functor X Y)
    (hp : IsInjectiveFibration p) : HasHomotopyFixedPointLifting p := by
  intro x u hu y hy f hf
  let vA (b : Bool) := if b then X.act.obj x else x
  let tA : ∀ b, x ⟶ vA b
    | false => 𝟙 x
    | true => u
  have hvA (b : Bool) : vA (!b) = X.act.obj (vA b) := by
    cases b
    · rfl
    · exact (invol X x).symm
  have htA (b : Bool) : tA (!b) ≫ eqToHom (hvA b) = u ≫ X.act.map (tA b) := by
    cases b
    · change u ≫ eqToHom rfl = u ≫ X.act.map (𝟙 x)
      simp
    · change 𝟙 x ≫ eqToHom (invol X x).symm = u ≫ X.act.map u
      apply (cancel_mono (eqToHom (invol X x))).mp
      simpa only [Category.id_comp, eqToHom_trans, eqToHom_refl, Category.assoc] using hu.symm
  let F : Z2Functor freeConnected X :=
    ⟨thinPotential (fun _ => x) vA tA,
      potential_comm (key := fun _ : Bool => ()) (D := X) Bool.not_not
        (fun _ => rfl) (fun _ => x) vA tA hvA (fun _ => u) (fun _ => by simp) htA⟩
  let v : Option Bool → Y.obj
    | none => y
    | some b => p.functor.obj (vA b)
  let t : ∀ b, p.functor.obj x ⟶ v b
    | none => f
    | some b => p.functor.map (tA b)
  let w := p.functor.map u ≫ eqToHom (commObj p x)
  have hv (b : Option Bool) : v (b.map Bool.not) = Y.act.obj (v b) :=
    match b with
    | none => hy.symm
    | some b => (congrArg p.functor.obj (hvA b)).trans (commObj p (vA b))
  have ht (b : Option Bool) : t (b.map Bool.not) ≫ eqToHom (hv b) =
      w ≫ Y.act.map (t b) := by
    cases b with
    | none =>
        change f ≫ eqToHom hy.symm =
          (p.functor.map u ≫ eqToHom (commObj p x)) ≫ Y.act.map f
        apply (cancel_mono (eqToHom hy)).mp
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hf.symm
    | some b =>
        change p.functor.map (tA (!b)) ≫ eqToHom (hv (some b)) =
          w ≫ Y.act.map (p.functor.map (tA b))
        calc
          _ = p.functor.map (tA (!b) ≫ eqToHom (hvA b)) ≫ eqToHom (commObj p (vA b)) := by
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
          _ = _ := by
            rw [htA]
            simp only [w, Functor.map_comp, Category.assoc]
            rw [comm_map p (tA b)]
  let G : Z2Functor fixedInterval Y :=
    ⟨thinPotential (fun _ => p.functor.obj x) v t,
      potential_comm (key := fun _ : Option Bool => ()) (D := Y)
        (fun | none => rfl | some b => congrArg some (Bool.not_not b))
        (fun _ => rfl) (fun _ => p.functor.obj x) v t hv (fun _ => w)
        (fun _ => by simp) ht⟩
  have sq : F.comp p = fixedInclusion.comp G := by
    apply zext
    refine square_ext (fun _ => rfl) (fun {a b} k => ?_)
    change p.functor.map (inv (tA a.val) ≫ eqToHom rfl ≫ tA b.val) ≫ eqToHom rfl =
      eqToHom rfl ≫ inv (p.functor.map (tA a.val)) ≫ eqToHom rfl ≫ p.functor.map (tA b.val)
    simp
  obtain ⟨H, htop, hbot⟩ := hp fixedInclusion fixedInclusion_trivial F G sq
  let a : freeConnected.obj := ⟨false⟩
  let a' : freeConnected.obj := ⟨true⟩
  let b : fixedInterval.obj := ⟨none⟩
  let j : a ⟶ a' := ⟨rfl⟩
  let z := fixedInclusion.functor.obj a
  let k : z ⟶ b := ⟨rfl⟩
  let x' := H.functor.obj b
  let e : H.functor.obj z = x := congrArg (fun K => K.functor.obj a) htop
  let e' : H.functor.obj (fixedInclusion.functor.obj a') = X.act.obj x :=
    congrArg (fun K => K.functor.obj a') htop
  let hx : X.act.obj x' = x' := (commObj H b).symm
  let px : p.functor.obj x' = y := congrArg (fun K => K.functor.obj b) hbot
  let g : x ⟶ x' := eqToHom e.symm ≫ H.functor.map k
  refine ⟨x', hx, px, g, ?_, ?_⟩
  · have h := lift_image_arrow H htop hbot k rfl
    have hG : G.functor.map k = f := by
      change inv (p.functor.map (𝟙 x)) ≫ eqToHom rfl ≫ f = f
      simp
    rw [hG, eqToHom_refl, Category.id_comp] at h
    exact h
  · have hj : H.functor.map (fixedInclusion.functor.map j) ≫ eqToHom e' =
        eqToHom e ≫ u := by
      have hm := hom_square (congrArg Z2Functor.functor htop) j
      have hF : F.functor.map j = u := by
        change inv (𝟙 x) ≫ eqToHom rfl ≫ u = u
        simp
      change H.functor.map (fixedInclusion.functor.map j) ≫ eqToHom e' =
        eqToHom e ≫ F.functor.map j at hm
      rwa [hF] at hm
    have he : eqToHom e' ≫ X.act.map (eqToHom e.symm) = eqToHom (commObj H z) := by
      rw [eqToHom_map, eqToHom_trans]
    have hk : eqToHom (commObj H z) ≫ X.act.map (H.functor.map k) ≫ eqToHom hx =
        H.functor.map (fixedInterval.act.map k) := by
      rw [← Category.assoc, ← comm_map H k]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hcomp : fixedInclusion.functor.map j ≫ fixedInterval.act.map k = k :=
      Subsingleton.elim _ _
    apply (cancel_epi (eqToHom e)).mp
    dsimp only [g]
    rw [← Category.assoc (eqToHom e) u, ← hj]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (eqToHom e') (X.act.map (eqToHom e.symm)), he, hk,
      ← H.functor.map_comp, hcomp]
    simp only [hom_chain, eqToHom_refl, Category.id_comp]


private abbrev terminalAction : Z2Groupoid :=
  thinZ (fun _ : Unit => ()) id (fun _ => rfl) (fun _ => rfl)

private abbrev collapse : Z2Functor freeConnected terminalAction where
  functor := thinMap (fun _ => ()) (fun _ => rfl)
  comm := thinExt (fun _ => rfl)

private theorem collapse_iso : IsIsofibration collapse.functor := by
  intro x y f
  have hy : collapse.functor.obj x = y := by
    cases y
    rfl
  exact ⟨x, hy, 𝟙 x, Subsingleton.elim _ _⟩

private theorem collapse_equivalence : collapse.functor.IsEquivalence :=
  thinEquiv (key := fun _ : Bool => ()) (key' := fun _ : Unit => ())
    (j := fun _ => ()) (hj := fun _ => rfl) (fun _ => rfl) (fun _ => ⟨false, rfl⟩)

private theorem collapse_not_injective : ¬ IsInjectiveFibration collapse := by
  intro hp
  let x : freeConnected.obj := ⟨false⟩
  let y : terminalAction.obj := ⟨()⟩
  let u : x ⟶ freeConnected.act.obj x := ⟨rfl⟩
  let f : collapse.functor.obj x ⟶ y := ⟨rfl⟩
  obtain ⟨x', hx', _⟩ := injective_fixed collapse hp x u (Subsingleton.elim _ _)
    y rfl f (Subsingleton.elim _ _)
  have hx : Bool.not x'.val = x'.val := congrArg Thin.val hx'
  have noFixed (c : Bool) : Bool.not c ≠ c := by cases c <;> decide
  exact noFixed x'.val hx

private theorem noReedy : IsEmpty (ReedyStructure BZ2Obj) := by
  constructor
  intro R
  let b : BZ2Obj := ⟨()⟩
  obtain ⟨⟨⟨⟩⟩, f, g, hf, hg, hfg⟩ := R.factor (x := b) (z := b) true
  have h₁ : f = 𝟙 b := by
    rcases R.inverse_deg f hf with h | h
    · exact eq_of_heq (h rfl)
    · exact False.elim (Nat.lt_irrefl _ h)
  have h₂ : g = 𝟙 b := by
    rcases R.direct_deg g hg with h | h
    · exact eq_of_heq (h rfl)
    · exact False.elim (Nat.lt_irrefl _ h)
  rw [h₁, h₂] at hfg
  exact Bool.noConfusion hfg

end

end Mo113957
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_113957.main := by
  refine ⟨Mo113957.noReedy, ?_, ?_⟩
  · intro X Y p
    constructor
    · intro hp
      exact ⟨Mo113957.injective_iso p hp, Mo113957.injective_fixed p hp⟩
    · rintro ⟨hp, hfp⟩
      exact Mo113957.injective_of_lifts p hp hfp
  · exact ⟨Mo113957.freeConnected, Mo113957.terminalAction, Mo113957.collapse,
      Mo113957.collapse_iso, Mo113957.collapse_equivalence, Mo113957.collapse_not_injective⟩

