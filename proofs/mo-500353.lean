import OMAStatements.S_mo_500353
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_500353

namespace X5

structure PSh (C : SmallCat) : Type 1 where
  obj : C.Obj → Type
  map : ∀ {x y : C.Obj}, C.Hom x y → obj y → obj x
  map_id : ∀ x (a : obj x), map (C.id x) a = a
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) (a : obj z),
    map (C.comp g f) a = map f (map g a)
  ne : ∃ c, Nonempty (obj c)
  dir : ∀ c (a : obj c) c' (a' : obj c'), ∃ k, ∃ z : obj k, ∃ f : C.Hom c k, ∃ g : C.Hom c' k,
    map f z = a ∧ map g z = a'
  eqz : ∀ c c' (a' : obj c') (u v : C.Hom c c'), map u a' = map v a' →
    ∃ k, ∃ z : obj k, ∃ w : C.Hom c' k, map w z = a' ∧ C.comp w u = C.comp w v

structure NT {C : SmallCat} (F G : PSh C) : Type where
  app : ∀ x, F.obj x → G.obj x
  nat : ∀ {x y : C.Obj} (f : C.Hom x y) (a : F.obj y), app x (F.map f a) = G.map f (app y a)

theorem NT.ext' {C : SmallCat} {F G : PSh C} {α β : NT F G} (h : ∀ x a, α.app x a = β.app x a) :
    α = β := by
  cases α; cases β; congr; funext x a; exact h x a

abbrev indCat (C : SmallCat) : Cat where
  Obj := PSh C
  Hom F G := NT F G
  id F := ⟨fun _ a => a, fun _ _ => rfl⟩
  comp g f := ⟨fun x a => g.app x (f.app x a), fun h a => by rw [f.nat, g.nat]⟩
  id_comp _ := NT.ext' (fun _ _ => rfl)
  comp_id _ := NT.ext' (fun _ _ => rfl)
  assoc _ _ _ := NT.ext' (fun _ _ => rfl)

def El {C : SmallCat} (F : PSh C) : SmallCat where
  Obj := Σ c, F.obj c
  Hom p q := {f : C.Hom p.1 q.1 // F.map f q.2 = p.2}
  id p := ⟨C.id p.1, F.map_id _ _⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [F.map_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  assoc h g f := Subtype.ext (C.assoc h.1 g.1 f.1)

theorem El_filtered {C : SmallCat} (F : PSh C) : IsFiltered (El F) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, ⟨a⟩⟩ := F.ne; exact ⟨⟨c, a⟩⟩
  · rintro ⟨c, a⟩ ⟨c', a'⟩
    obtain ⟨k, z, f, g, hf, hg⟩ := F.dir c a c' a'
    exact ⟨⟨k, z⟩, ⟨⟨f, hf⟩⟩, ⟨⟨g, hg⟩⟩⟩
  · rintro ⟨c, a⟩ ⟨c', a'⟩ u v
    obtain ⟨k, z, w, hw, he⟩ := F.eqz c c' a' u.1 v.1 (u.2.trans v.2.symm)
    exact ⟨⟨k, z⟩, ⟨w, hw⟩, Subtype.ext he⟩

abbrev ElF {C : SmallCat} (F : PSh C) : FilteredCat := ⟨El F, El_filtered F⟩

/-- the filtered colimit relation -/
def Rg {I : SmallCat} (X : I.Obj → Type) (mp : ∀ {i j : I.Obj}, I.Hom i j → X i → X j)
    (p q : Σ i : I.Obj, X i) : Prop :=
  ∃ (k : I.Obj) (u : I.Hom p.1 k) (v : I.Hom q.1 k), mp u p.2 = mp v q.2

theorem Rg_equiv (I : FilteredCat) (X : I.cat.Obj → Type)
    (mp : ∀ {i j : I.cat.Obj}, I.cat.Hom i j → X i → X j)
    (hmap : ∀ {i j k} (g : I.cat.Hom j k) (f : I.cat.Hom i j) (a : X i),
      mp (I.cat.comp g f) a = mp g (mp f a)) : Equivalence (Rg X mp) := by
  refine ⟨fun p => ⟨p.1, I.cat.id _, I.cat.id _, rfl⟩, fun ⟨k, u, v, h⟩ => ⟨k, v, u, h.symm⟩, ?_⟩
  rintro p q s ⟨k1, u1, v1, h1⟩ ⟨k2, u2, v2, h2⟩
  obtain ⟨k3, ⟨a1⟩, ⟨a2⟩⟩ := I.filtered.2.1 k1 k2
  obtain ⟨k4, w, hw⟩ := I.filtered.2.2 (I.cat.comp a1 v1) (I.cat.comp a2 u2)
  refine ⟨k4, I.cat.comp w (I.cat.comp a1 u1), I.cat.comp w (I.cat.comp a2 v2), ?_⟩
  have hw' := congrArg (fun t => mp t q.2) hw
  simp only [hmap] at hw' ⊢
  simp only at h1 h2
  rw [h1, ← h2]
  exact hw'

theorem Rg_exact (I : FilteredCat) (X : I.cat.Obj → Type)
    (mp : ∀ {i j : I.cat.Obj}, I.cat.Hom i j → X i → X j)
    (hmap : ∀ {i j k} (g : I.cat.Hom j k) (f : I.cat.Hom i j) (a : X i),
      mp (I.cat.comp g f) a = mp g (mp f a)) {p q : Σ i : I.cat.Obj, X i}
    (h : Quot.mk (Rg X mp) p = Quot.mk (Rg X mp) q) : Rg X mp p q := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel _ _ h => exact h
  | refl a => exact (Rg_equiv I X mp hmap).1 a
  | symm _ _ _ ih => exact (Rg_equiv I X mp hmap).2 ih
  | trans _ _ _ _ _ ih1 ih2 => exact (Rg_equiv I X mp hmap).3 ih1 ih2

section colim
variable {C : SmallCat} (I : FilteredCat) (G : Diagram I.cat (indCat C))

theorem gmap_id (i : I.cat.Obj) (c : C.Obj) (a : (G.obj i).obj c) :
    (G.map (I.cat.id i)).app c a = a := by
  rw [G.map_id]

theorem gmap_comp {i j k : I.cat.Obj} (g : I.cat.Hom j k) (f : I.cat.Hom i j) (c : C.Obj)
    (a : (G.obj i).obj c) :
    (G.map (I.cat.comp g f)).app c a = (G.map g).app c ((G.map f).app c a) := by
  rw [G.map_comp]

abbrev RG (c : C.Obj) := Rg (I := I.cat) (fun i => (G.obj i).obj c) (fun u => (G.map u).app c)

abbrev Lt (c : C.Obj) : Type := Quot (RG I G c)

def lmk {c : C.Obj} (i : I.cat.Obj) (a : (G.obj i).obj c) : Lt I G c := Quot.mk _ ⟨i, a⟩

theorem lmk_exact {c : C.Obj} {i j : I.cat.Obj} {a : (G.obj i).obj c} {b : (G.obj j).obj c}
    (h : lmk I G i a = lmk I G j b) :
    ∃ (k : I.cat.Obj) (u : I.cat.Hom i k) (v : I.cat.Hom j k),
      (G.map u).app c a = (G.map v).app c b :=
  Rg_exact I _ _ (fun g f a => gmap_comp I G g f c a) h

theorem lmk_sound {c : C.Obj} {i j k : I.cat.Obj} (a : (G.obj i).obj c) (b : (G.obj j).obj c)
    (u : I.cat.Hom i k) (v : I.cat.Hom j k) (h : (G.map u).app c a = (G.map v).app c b) :
    lmk I G i a = lmk I G j b := Quot.sound ⟨k, u, v, h⟩

theorem lmk_map {c : C.Obj} {i j : I.cat.Obj} (u : I.cat.Hom i j) (a : (G.obj i).obj c) :
    lmk I G j ((G.map u).app c a) = lmk I G i a :=
  lmk_sound I G _ _ (I.cat.id j) u (gmap_id I G _ _ _)

def Lmap {c c' : C.Obj} (f : C.Hom c c') : Lt I G c' → Lt I G c :=
  Quot.lift (fun p => lmk I G p.1 ((G.obj p.1).map f p.2)) (by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
    exact lmk_sound I G _ _ u v
      (((G.map u).nat f a).trans ((congrArg ((G.obj k).map f) h).trans ((G.map v).nat f b).symm)))

theorem Lmap_mk {c c' : C.Obj} (f : C.Hom c c') (i : I.cat.Obj) (a : (G.obj i).obj c') :
    Lmap I G f (lmk I G i a) = lmk I G i ((G.obj i).map f a) := rfl

theorem lmk_ind {c : C.Obj} {P : Lt I G c → Prop} (h : ∀ i a, P (lmk I G i a)) (x : Lt I G c) : P x := by
  induction x using Quot.ind with
  | _ p => exact h p.1 p.2

def LP : PSh C where
  obj c := Lt I G c
  map f := Lmap I G f
  map_id x a := by
    induction a using lmk_ind with
    | h i a => rw [Lmap_mk, (G.obj i).map_id]
  map_comp g f a := by
    induction a using lmk_ind with
    | h i a => rw [Lmap_mk, Lmap_mk, Lmap_mk, (G.obj i).map_comp]
  ne := by
    obtain ⟨⟨i⟩, -⟩ := I.filtered
    obtain ⟨c, ⟨a⟩⟩ := (G.obj i).ne
    exact ⟨c, ⟨lmk I G i a⟩⟩
  dir := by
    intro c x c' x'
    induction x using lmk_ind with | h i a => ?_
    induction x' using lmk_ind with | h j b => ?_
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := I.filtered.2.1 i j
    obtain ⟨k0, z, f, g, hf, hg⟩ := (G.obj k).dir c ((G.map u).app c a) c' ((G.map v).app c' b)
    refine ⟨k0, lmk I G k z, f, g, ?_, ?_⟩
    · rw [Lmap_mk, hf, lmk_map]
    · rw [Lmap_mk, hg, lmk_map]
  eqz := by
    intro c c' x' u v h
    induction x' using lmk_ind with | h i a' => ?_
    rw [Lmap_mk, Lmap_mk] at h
    obtain ⟨k, p, q, hpq⟩ := lmk_exact I G h
    obtain ⟨k', w, hw⟩ := I.filtered.2.2 p q
    have e1 : (G.obj k').map u ((G.map (I.cat.comp w p)).app c' a') =
        (G.obj k').map v ((G.map (I.cat.comp w p)).app c' a') := by
      rw [← (G.map _).nat, ← (G.map _).nat]
      conv_rhs => rw [hw]
      rw [gmap_comp, gmap_comp]
      exact congrArg _ hpq
    obtain ⟨k0, z, w0, hw0, he⟩ := (G.obj k').eqz c c' _ u v e1
    refine ⟨k0, lmk I G k' z, w0, ?_, he⟩
    rw [Lmap_mk, hw0, lmk_map]

def Lleg (i : I.cat.Obj) : NT (G.obj i) (LP I G) :=
  ⟨fun _ a => lmk I G i a, fun _ _ => rfl⟩

def indColim : ColimitCocone (D := indCat C) G where
  apex := LP I G
  cocone :=
    { leg := Lleg I G
      compat := fun {i j} f => NT.ext' fun c a => lmk_map I G f a }
  univ Y :=
    { toFun := fun cc => ⟨fun d => Quot.lift (fun p => (cc.leg p.1).app d p.2) (by
          rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
          have hu := congrArg (fun t : NT _ _ => t.app d a) (cc.compat u)
          have hv := congrArg (fun t : NT _ _ => t.app d b) (cc.compat v)
          simp only at hu hv
          rw [← hu, ← hv]
          exact congrArg _ h),
        fun f x => by
          induction x using Quot.ind with
          | _ p => exact (cc.leg p.1).nat f p.2⟩
      invFun := fun g =>
        { leg := fun i => (indCat C).comp g (Lleg I G i)
          compat := fun {i j} f => NT.ext' fun c a =>
            congrArg (g.app c) (lmk_map I G f a) }
      left_inv := fun cc => by
        cases cc
        rfl
      right_inv := fun g => by
        apply NT.ext'
        intro x a
        induction a using Quot.ind with
        | _ p => rfl }
  univ_leg _ _ _ := rfl

end colim

abbrev ind (C : SmallCat) : FilteredCocompleteCat := ⟨indCat C, fun I G => indColim I G⟩

end X5

namespace X5

theorem hom_ext {I : SmallCat} {D : Cat} {F : Diagram I D} (L : ColimitCocone F) {Y : D.Obj}
    (g h : D.Hom L.apex Y) (H : ∀ i, D.comp g (L.cocone.leg i) = D.comp h (L.cocone.leg i)) :
    g = h := by
  have key : ∀ g' : D.Hom L.apex Y, ∀ i,
      ((L.univ Y).symm g').leg i = D.comp g' (L.cocone.leg i) := by
    intro g' i
    have := L.univ_leg Y ((L.univ Y).symm g') i
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have : (L.univ Y).symm g = (L.univ Y).symm h := by
    have e : ∀ c c' : Cocone F Y, c.leg = c'.leg → c = c' := by
      rintro ⟨l, _⟩ ⟨l', _⟩ h; cases h; rfl
    apply e; funext i; rw [key, key, H]
  simpa using congrArg (L.univ Y) this

section yon
variable {C : SmallCat}

def yo (c : C.Obj) : PSh C where
  obj d := C.Hom d c
  map f g := C.comp g f
  map_id _ a := C.comp_id a
  map_comp g f a := C.assoc a g f
  ne := ⟨c, ⟨C.id c⟩⟩
  dir _ a _ a' := ⟨c, C.id c, a, a', C.id_comp a, C.id_comp a'⟩
  eqz _ _ a' _ _ h := ⟨c, C.id c, a', C.id_comp a', h⟩

def ymap {c c' : C.Obj} (g : C.Hom c c') : NT (yo c) (yo c') :=
  ⟨fun _ f => C.comp g f, fun f a => C.assoc g a f⟩

def yb (F : PSh C) {c : C.Obj} (a : F.obj c) : NT (yo c) F :=
  ⟨fun _ f => F.map f a, fun f g => F.map_comp g f a⟩

def yF (C : SmallCat) : Functor (liftSmallCat C) (indCat C) where
  obj x := yo x.down
  map g := ymap g
  map_id _ := NT.ext' fun _ f => C.id_comp f
  map_comp g f := NT.ext' fun _ h => (C.assoc g f h).symm

theorem yb_ymap (F : PSh C) {c c' : C.Obj} (g : C.Hom c c') (a' : F.obj c') :
    (indCat C).comp (yb F a') (ymap g) = yb F (F.map g a') :=
  NT.ext' fun _ f => F.map_comp g f a'

theorem nt_yb {F G : PSh C} (α : NT F G) {c : C.Obj} (a : F.obj c) :
    (indCat C).comp α (yb F a) = yb G (α.app c a) :=
  NT.ext' fun _ f => α.nat f a

theorem yb_id (c : C.Obj) : yb (yo c) (C.id c) = (indCat C).id (yo c) :=
  NT.ext' fun _ f => C.id_comp f

end yon

abbrev lo {C : SmallCat} (c : C.Obj) : (liftSmallCat C).Obj := ⟨c⟩
abbrev lh {C : SmallCat} {c c' : C.Obj} (f : C.Hom c c') : (liftSmallCat C).Hom (lo c) (lo c') := f

section lan
variable {C : SmallCat} (D : FilteredCocompleteCat) (Φ : Functor (liftSmallCat C) D.cat)

def elD (F : PSh C) : Diagram (El F) D.cat where
  obj p := Φ.obj (lo p.1)
  map f := Φ.map (lh f.1)
  map_id p := Φ.map_id (lo p.1)
  map_comp g f := Φ.map_comp (lh g.1) (lh f.1)

abbrev LC (F : PSh C) := D.colim (ElF F) (elD D Φ F)

abbrev lg (F : PSh C) (c : C.Obj) (a : F.obj c) : D.cat.Hom (Φ.obj (lo c)) (LC D Φ F).apex :=
  (LC D Φ F).cocone.leg ⟨c, a⟩

theorem lg_compat (F : PSh C) {c c' : C.Obj} (f : C.Hom c c') (a' : F.obj c') :
    D.cat.comp (lg D Φ F c' a') (Φ.map (lh f)) = lg D Φ F c (F.map f a') :=
  (LC D Φ F).cocone.compat (i := ⟨c, F.map f a'⟩) (j := ⟨c', a'⟩) ⟨f, rfl⟩

theorem lan_ext (F : PSh C) {Y : D.cat.Obj} (g h : D.cat.Hom (LC D Φ F).apex Y)
    (H : ∀ c a, D.cat.comp g (lg D Φ F c a) = D.cat.comp h (lg D Φ F c a)) : g = h :=
  hom_ext _ g h (fun p => H p.1 p.2)

def lanMap {F G : PSh C} (α : NT F G) : D.cat.Hom (LC D Φ F).apex (LC D Φ G).apex :=
  (LC D Φ F).univ _ ⟨fun p => lg D Φ G p.1 (α.app p.1 p.2), fun {p q} f => by
    show D.cat.comp (lg D Φ G q.1 (α.app q.1 q.2)) (Φ.map (lh f.1)) =
      lg D Φ G p.1 (α.app p.1 p.2)
    rw [lg_compat, ← α.nat, f.2]⟩

theorem lanMap_lg {F G : PSh C} (α : NT F G) (c : C.Obj) (a : F.obj c) :
    D.cat.comp (lanMap D Φ α) (lg D Φ F c a) = lg D Φ G c (α.app c a) :=
  (LC D Φ F).univ_leg _ _ _

def lanF : Functor (indCat C) D.cat where
  obj F := (LC D Φ F).apex
  map α := lanMap D Φ α
  map_id F := lan_ext D Φ F _ _ fun c a => by
    rw [lanMap_lg, D.cat.id_comp]
  map_comp g f := lan_ext D Φ _ _ _ fun c a => by
    rw [lanMap_lg, ← D.cat.assoc, lanMap_lg, lanMap_lg]

section pres
variable (I : FilteredCat) (G : Diagram I.cat (indCat C))

abbrev DC := D.colim I (Diagram.mapFunctor (lanF D Φ) G)

def sig (c : C.Obj) (i : I.cat.Obj) (a : (G.obj i).obj c) :
    D.cat.Hom (Φ.obj (lo c)) (DC D Φ I G).apex :=
  D.cat.comp ((DC D Φ I G).cocone.leg i) (lg D Φ (G.obj i) c a)

theorem sig_map (c : C.Obj) {i k : I.cat.Obj} (u : I.cat.Hom i k) (a : (G.obj i).obj c) :
    sig D Φ I G c k ((G.map u).app c a) = sig D Φ I G c i a := by
  unfold sig
  rw [← lanMap_lg]
  exact (D.cat.assoc _ _ _).trans
    (congrArg (fun t => D.cat.comp t (lg D Φ (G.obj i) c a)) ((DC D Φ I G).cocone.compat u))

def sigL (c : C.Obj) : Lt I G c → D.cat.Hom (Φ.obj (lo c)) (DC D Φ I G).apex :=
  Quot.lift (fun p => sig D Φ I G c p.1 p.2) (by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
    simp only at h
    show sig D Φ I G c i a = sig D Φ I G c j b
    rw [← sig_map D Φ I G c u, ← sig_map D Φ I G c v, h])

theorem sigL_mk (c : C.Obj) (i : I.cat.Obj) (a : (G.obj i).obj c) :
    sigL D Φ I G c (lmk I G i a) = sig D Φ I G c i a := rfl

def rho : D.cat.Hom (LC D Φ (LP I G)).apex (DC D Φ I G).apex :=
  (LC D Φ (LP I G)).univ _ ⟨fun p => sigL D Φ I G p.1 p.2, fun {p q} f => by
    rcases p with ⟨c, x⟩
    rcases q with ⟨c', x'⟩
    rcases f with ⟨f, hf⟩
    change C.Hom c c' at f
    change Lmap I G f x' = x at hf
    subst hf
    induction x' using lmk_ind with
    | h i a =>
      show D.cat.comp (sigL D Φ I G c' (lmk I G i a)) (Φ.map (lh f)) =
        sigL D Φ I G c ((LP I G).map f (lmk I G i a))
      show _ = sigL D Φ I G c (lmk I G i ((G.obj i).map f a))
      rw [sigL_mk, sigL_mk]
      unfold sig
      erw [← D.cat.assoc, lg_compat]⟩

theorem rho_lg (c : C.Obj) (x : Lt I G c) :
    D.cat.comp (rho D Φ I G) (lg D Φ (LP I G) c x) = sigL D Φ I G c x :=
  (LC D Φ (LP I G)).univ_leg _ _ _

theorem kap_leg (i : I.cat.Obj) :
    D.cat.comp (colimComparison (C := ind C) (D := D) (lanF D Φ) I G) ((DC D Φ I G).cocone.leg i) =
      lanMap D Φ (Lleg I G i) :=
  (DC D Φ I G).univ_leg _ _ _

end pres

def presLan : PreservesFilteredColimit (C := ind C) (D := D) (lanF D Φ) where
  inv I G := rho D Φ I G
  hom_inv I G := by
    apply hom_ext
    intro i
    erw [← D.cat.assoc, kap_leg, D.cat.id_comp]
    apply lan_ext
    intro c a
    erw [← D.cat.assoc, lanMap_lg]
    exact rho_lg D Φ I G c _
  inv_hom I G := by
    apply lan_ext
    intro c x
    induction x using lmk_ind with
    | h i a =>
      show D.cat.comp (D.cat.comp (colimComparison (C := ind C) (D := D) (lanF D Φ) I G) (rho D Φ I G))
        (lg D Φ (LP I G) c (lmk I G i a)) = D.cat.comp (D.cat.id _) (lg D Φ (LP I G) c (lmk I G i a))
      erw [← D.cat.assoc, rho_lg, D.cat.id_comp, sigL_mk]
      unfold sig
      erw [D.cat.assoc, kap_leg, lanMap_lg]
      rfl

def lan : FilteredFunctor (ind C) D := ⟨lanF D Φ, presLan D Φ⟩

end lan
end X5

namespace X5

theorem NatTrans.ext'' {C D : Cat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α; cases β; congr; funext x; exact h x

theorem iso_nat (K : Cat) {A B A' B' : K.Obj} (h : K.Hom A B) (i : K.Hom B A) (h' : K.Hom A' B')
    (i' : K.Hom B' A') (m : K.Hom A A') (n : K.Hom B B') (hi : K.comp h i = K.id B)
    (ih' : K.comp i' h' = K.id A') (hn : K.comp n h = K.comp h' m) :
    K.comp m i = K.comp i' n := by
  calc K.comp m i = K.comp (K.comp i' h') (K.comp m i) := by rw [ih', K.id_comp]
    _ = K.comp i' (K.comp (K.comp h' m) i) := by rw [K.assoc, K.assoc, K.assoc]
    _ = K.comp i' (K.comp (K.comp n h) i) := by rw [hn]
    _ = K.comp i' n := by rw [← K.assoc, hi, K.comp_id]

section lan2
variable {C : SmallCat} (D : FilteredCocompleteCat) (Φ : Functor (liftSmallCat C) D.cat)

def eHom (c : C.Obj) : D.cat.Hom (LC D Φ (yo c)).apex (Φ.obj (lo c)) :=
  (LC D Φ (yo c)).univ _ ⟨fun p => Φ.map (lh (C := C) (c := p.1) (c' := c) p.2), fun {p q} g => by
     show D.cat.comp (Φ.map (lh q.2)) (Φ.map (lh g.1)) = Φ.map (lh p.2)
     erw [← Φ.map_comp]; congr 1; exact g.2⟩

theorem eHom_lg (c d : C.Obj) (f : C.Hom d c) :
    D.cat.comp (eHom D Φ c) (lg D Φ (yo c) d f) = Φ.map (lh f) :=
  (LC D Φ (yo c)).univ_leg _ _ _

abbrev eInv (c : C.Obj) : D.cat.Hom (Φ.obj (lo c)) (LC D Φ (yo c)).apex := lg D Φ (yo c) c (C.id c)

theorem eHom_eInv (c : C.Obj) : D.cat.comp (eHom D Φ c) (eInv D Φ c) = D.cat.id _ :=
  (eHom_lg D Φ c c (C.id c)).trans (Φ.map_id (lo c))

theorem eInv_eHom (c : C.Obj) : D.cat.comp (eInv D Φ c) (eHom D Φ c) = D.cat.id _ := by
  apply lan_ext
  intro d f
  erw [← D.cat.assoc, eHom_lg, lg_compat, D.cat.id_comp]
  have : (yo c).map f (C.id c) = f := C.id_comp f
  erw [this]

theorem eInv_nat {c c' : C.Obj} (g : C.Hom c c') :
    D.cat.comp (lanMap D Φ (ymap g)) (eInv D Φ c) = D.cat.comp (eInv D Φ c') (Φ.map (lh g)) := by
  erw [lanMap_lg, lg_compat]
  have : (ymap g).app c (C.id c) = (yo c').map g (C.id c') := by
    show C.comp g (C.id c) = C.comp (C.id c') g
    erw [C.comp_id, C.id_comp]
  erw [this]

def isoE : FunctorIso (Functor.comp (lanF D Φ) (yF C)) Φ where
  hom := ⟨fun x => eHom D Φ x.down, fun {x y} g => by
    apply lan_ext
    intro d f
    erw [← D.cat.assoc, eHom_lg, ← D.cat.assoc, lanMap_lg, eHom_lg, ← Φ.map_comp]
    rfl⟩
  inv := ⟨fun x => eInv D Φ x.down, fun {x y} g => by
    have := (eInv_nat D Φ (c := x.down) (c' := y.down) g)
    exact this⟩
  hom_inv x := eInv_eHom D Φ x.down
  inv_hom x := eHom_eInv D Φ x.down

variable (Ψ : Functor (indCat C) D.cat)

def bApp (β : NatTrans Φ (Functor.comp Ψ (yF C))) (F : PSh C) :
    D.cat.Hom (LC D Φ F).apex (Ψ.obj F) :=
  (LC D Φ F).univ _ ⟨fun p => D.cat.comp (Ψ.map (yb F p.2)) (β.app (lo p.1)), fun {p q} g => by
    show D.cat.comp (D.cat.comp (Ψ.map (yb F q.2)) (β.app (lo q.1))) (Φ.map (lh g.1)) =
      D.cat.comp (Ψ.map (yb F p.2)) (β.app (lo p.1))
    erw [← D.cat.assoc, ← β.naturality (lh g.1), D.cat.assoc]
    have : (Functor.comp Ψ (yF C)).map (lh g.1) = Ψ.map (ymap g.1) := rfl
    erw [this, ← Ψ.map_comp]
    congr 2
    erw [yb_ymap, g.2]⟩

theorem bApp_lg (β : NatTrans Φ (Functor.comp Ψ (yF C))) (F : PSh C) (c : C.Obj) (a : F.obj c) :
    D.cat.comp (bApp D Φ Ψ β F) (lg D Φ F c a) = D.cat.comp (Ψ.map (yb F a)) (β.app (lo c)) :=
  (LC D Φ F).univ_leg _ _ _

def bNat (β : NatTrans Φ (Functor.comp Ψ (yF C))) : NatTrans (lanF D Φ) Ψ :=
  ⟨fun F => bApp D Φ Ψ β F, fun {F G} α => by
    apply lan_ext
    intro c a
    erw [← D.cat.assoc, bApp_lg, ← D.cat.assoc, lanMap_lg, bApp_lg, D.cat.assoc, ← Ψ.map_comp,
      nt_yb]⟩

def bij : NatTrans (lanF D Φ) Ψ ≃ NatTrans Φ (Functor.comp Ψ (yF C)) where
  toFun α := ⟨fun x => D.cat.comp (α.app (yo x.down)) (eInv D Φ x.down), fun {x y} g => by
    show D.cat.comp (Ψ.map (ymap g)) (D.cat.comp (α.app (yo x.down)) (eInv D Φ x.down)) =
      D.cat.comp (D.cat.comp (α.app (yo y.down)) (eInv D Φ y.down)) (Φ.map g)
    erw [D.cat.assoc, α.naturality, ← D.cat.assoc, ← D.cat.assoc]
    congr 1
    exact eInv_nat D Φ g⟩
  invFun β := bNat D Φ Ψ β
  left_inv α := by
    apply NatTrans.ext''
    intro F
    apply lan_ext
    intro c a
    show D.cat.comp (bApp D Φ Ψ _ F) (lg D Φ F c a) = _
    erw [bApp_lg]
    show D.cat.comp (Ψ.map (yb F a)) (D.cat.comp (α.app (yo c)) (eInv D Φ c)) = _
    erw [D.cat.assoc, α.naturality, ← D.cat.assoc]
    erw [lanMap_lg]
    congr 2
    exact F.map_id c a
  right_inv β := by
    apply NatTrans.ext''
    intro x
    show D.cat.comp (bApp D Φ Ψ β (yo x.down)) (lg D Φ (yo x.down) x.down (C.id x.down)) = _
    erw [bApp_lg, yb_id, Ψ.map_id, D.cat.id_comp]
    rfl

end lan2

section isoF
variable {C : SmallCat} (D : FilteredCocompleteCat)

def yD (F : PSh C) : Diagram (El F) (indCat C) where
  obj p := yo p.1
  map f := ymap f.1
  map_id p := (yF C).map_id (lo p.1)
  map_comp g f := (yF C).map_comp (lh g.1) (lh f.1)

abbrev dC (F : PSh C) := LP (ElF F) (yD F)

def ell (F : PSh C) : NT (dC F) F :=
  ⟨fun d => Quot.lift (fun p => F.map p.2 p.1.2) (by
      rintro ⟨⟨c, a⟩, f⟩ ⟨⟨c', a'⟩, f'⟩ ⟨⟨k0, z⟩, u, v, h⟩
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      change C.comp u f = C.comp v f' at h
      change F.map u z = a at hu
      change F.map v z = a' at hv
      show F.map f a = F.map f' a'
      erw [← hu, ← hv, ← F.map_comp, ← F.map_comp, h]),
    fun {x y} g q => by
      induction q using Quot.ind with
      | _ p => exact F.map_comp p.2 g p.1.2⟩

def ellInv (F : PSh C) : NT F (dC F) :=
  ⟨fun d x => lmk (ElF F) (yD F) (c := d) ⟨d, x⟩ (C.id d), fun {d' d} g x => by
    show lmk (ElF F) (yD F) ⟨d', F.map g x⟩ (C.id d') =
      lmk (ElF F) (yD F) ⟨d, x⟩ (C.comp (C.id d) g)
    apply lmk_sound (ElF F) (yD F) _ _ (k := ⟨d, x⟩) ⟨g, rfl⟩ ((ElF F).cat.id _)
    show C.comp g (C.id d') = C.comp (C.id d) (C.comp (C.id d) g)
    erw [C.comp_id, C.id_comp, C.id_comp]⟩

theorem ell_ellInv (F : PSh C) : (indCat C).comp (ell F) (ellInv F) = (indCat C).id F :=
  NT.ext' fun d x => F.map_id d x

theorem ellInv_ell (F : PSh C) : (indCat C).comp (ellInv F) (ell F) = (indCat C).id (dC F) := by
  apply NT.ext'
  intro d y
  induction y using lmk_ind with
  | h p f =>
    obtain ⟨c, a⟩ := p
    change C.Hom d c at f
    show lmk (ElF F) (yD F) ⟨d, F.map f a⟩ (C.id d) = lmk (ElF F) (yD F) ⟨c, a⟩ f
    apply lmk_sound (ElF F) (yD F) _ _ (k := ⟨c, a⟩) ⟨f, rfl⟩ ((ElF F).cat.id _)
    show C.comp f (C.id d) = C.comp (C.id c) f
    erw [C.comp_id, C.id_comp]

theorem ell_leg (F : PSh C) (c : C.Obj) (a : F.obj c) :
    (indCat C).comp (ell F) (Lleg (ElF F) (yD F) ⟨c, a⟩) = yb F a := NT.ext' fun _ _ => rfl

variable (Ψ : FilteredFunctor (ind C) D)

abbrev Φ' := Functor.comp Ψ.toFunctor (yF C)

def idNT : NatTrans (Φ' D Ψ) (Φ' D Ψ) :=
  ⟨fun _ => D.cat.id _, fun _ => by erw [D.cat.id_comp, D.cat.comp_id]⟩

abbrev fHom (F : PSh C) : D.cat.Hom (LC D (Φ' D Ψ) F).apex (Ψ.toFunctor.obj F) :=
  bApp D (Φ' D Ψ) Ψ.toFunctor (idNT D Ψ) F

abbrev fInv (F : PSh C) : D.cat.Hom (Ψ.toFunctor.obj F) (LC D (Φ' D Ψ) F).apex :=
  D.cat.comp (Ψ.preserves.inv (ElF F) (yD F)) (Ψ.toFunctor.map (ellInv F))

theorem fHom_eq (F : PSh C) : fHom D Ψ F =
    D.cat.comp (Ψ.toFunctor.map (ell F)) (colimComparison (C := ind C) (D := D) Ψ.toFunctor (ElF F) (yD F)) := by
  apply lan_ext
  intro c a
  erw [bApp_lg, D.cat.comp_id, ← D.cat.assoc]
  erw [(D.colim (ElF F) (Diagram.mapFunctor Ψ.toFunctor (yD F))).univ_leg]
  show _ = D.cat.comp (Ψ.toFunctor.map (ell F)) (Ψ.toFunctor.map (Lleg (ElF F) (yD F) ⟨c, a⟩))
  erw [← Ψ.toFunctor.map_comp]
  erw [ell_leg]
  rfl

theorem fInv_fHom (F : PSh C) : D.cat.comp (fInv D Ψ F) (fHom D Ψ F) = D.cat.id _ := by
  erw [fHom_eq]
  erw [D.cat.assoc, ← D.cat.assoc (Ψ.preserves.inv (ElF F) (yD F)), ← Ψ.toFunctor.map_comp,
    ellInv_ell, Ψ.toFunctor.map_id, D.cat.comp_id]
  exact Ψ.preserves.hom_inv (ElF F) (yD F)

theorem fHom_fInv (F : PSh C) : D.cat.comp (fHom D Ψ F) (fInv D Ψ F) = D.cat.id _ := by
  erw [fHom_eq]
  erw [D.cat.assoc, ← D.cat.assoc (Ψ.toFunctor.map (ell F)),
    Ψ.preserves.inv_hom (ElF F) (yD F), D.cat.comp_id, ← Ψ.toFunctor.map_comp, ell_ellInv,
    Ψ.toFunctor.map_id]

def isoF : FunctorIso (lanF D (Φ' D Ψ)) Ψ.toFunctor where
  hom := bNat D (Φ' D Ψ) Ψ.toFunctor (idNT D Ψ)
  inv := ⟨fun F => fInv D Ψ F, fun {F G} α =>
    (iso_nat D.cat (fHom D Ψ F) (fInv D Ψ F) (fHom D Ψ G) (fInv D Ψ G) _ _ (fHom_fInv D Ψ F)
      (fInv_fHom D Ψ G) ((bNat D (Φ' D Ψ) Ψ.toFunctor (idNT D Ψ)).naturality α))⟩
  hom_inv F := fInv_fHom D Ψ F
  inv_hom F := fHom_fInv D Ψ F

end isoF
end X5

namespace X5

section compact
variable {C : SmallCat} (c : C.Obj) (I : FilteredCat) (G : Diagram I.cat (indCat C))

theorem yb_self {F : PSh C} (β : NT (yo c) F) : yb F (β.app c (C.id c)) = β :=
  NT.ext' fun d f => (β.nat f (C.id c)).symm.trans (congrArg (β.app d) (C.id_comp f))

def cf (p : Σ i : I.cat.Obj, (G.obj i).obj c) :
    Quot (fun (p q : Σ i : I.cat.Obj, NT (yo c) (G.obj i)) =>
      ∃ (k : I.cat.Obj) (u : I.cat.Hom p.1 k) (v : I.cat.Hom q.1 k),
        (indCat C).comp (G.map u) p.2 = (indCat C).comp (G.map v) q.2) :=
  Quot.mk _ ⟨p.1, yb (G.obj p.1) p.2⟩

def cinv (α : NT (yo c) (LP I G)) :
    Quot (fun (p q : Σ i : I.cat.Obj, NT (yo c) (G.obj i)) =>
      ∃ (k : I.cat.Obj) (u : I.cat.Hom p.1 k) (v : I.cat.Hom q.1 k),
        (indCat C).comp (G.map u) p.2 = (indCat C).comp (G.map v) q.2) :=
  Quot.lift (cf c I G) (by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
    apply Quot.sound
    refine ⟨k, u, v, ?_⟩
    simp only at h
    show (indCat C).comp (G.map u) (yb _ a) = (indCat C).comp (G.map v) (yb _ b)
    rw [nt_yb, nt_yb, h]) (α.app c (C.id c))

theorem cinv_eq (α : NT (yo c) (LP I G)) (i : I.cat.Obj) (a : (G.obj i).obj c)
    (h : lmk I G i a = α.app c (C.id c)) :
    cinv c I G α = Quot.mk _ ⟨i, yb (G.obj i) a⟩ := by
  unfold cinv
  rw [← h]
  rfl

abbrev homF : Functor (ind C).cat typeCat.cat :=
  { obj := fun y => (ind C).cat.Hom ((yF C).obj ⟨c⟩) y
    map := fun f g => (ind C).cat.comp f g
    map_id := fun _ => by funext g; exact (ind C).cat.id_comp g
    map_comp := fun g f => by funext h; exact ((ind C).cat.assoc g f h).symm }

theorem compact : OMA.S_mo_500353.IsCompact (ind C) ((yF C).obj ⟨c⟩) := by
  unfold OMA.S_mo_500353.IsCompact
  exact ⟨{
    inv := fun I G => cinv c I G
    hom_inv := fun I G => by
      funext x
      induction x using Quot.ind with
      | _ p =>
        obtain ⟨i, β⟩ := p
        conv_rhs => rw [← yb_self c β]
        rfl
    inv_hom := fun I G => by
      funext α
      obtain ⟨⟨i, a⟩, hx⟩ := Quot.exists_rep (α.app c (C.id c))
      show colimComparison (C := ind C) (D := typeCat) (homF c) I G (cinv c I G α) = α
      rw [cinv_eq c I G α i a hx]
      apply NT.ext'
      intro d f
      show lmk I G i ((G.obj i).map f a) = α.app d f
      have h1 : α.app d f = (LP I G).map f (α.app c (C.id c)) :=
        (congrArg (α.app d) (C.id_comp f)).symm.trans (α.nat f (C.id c))
      rw [h1]
      erw [← hx]
      rfl }⟩

end compact

section chain
variable {n : Nat}

theorem psh_sub (F : PSh (finChain n)) (c : Fin (n + 1)) (a b : F.obj c) : a = b := by
  obtain ⟨k, z, f, g, hf, hg⟩ := F.dir c a c b
  have : f = g := by cases f; cases g; rfl
  rw [← hf, ← hg, this]

open Classical in
noncomputable def mx (F : PSh (finChain n)) : Fin (n + 1) :=
  ((Finset.univ : Finset (Fin (n + 1))).filter (fun c : Fin (n + 1) => Nonempty (F.obj c))).max'
    (by obtain ⟨c, h⟩ := F.ne; exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)

open Classical in
theorem mx_mem (F : PSh (finChain n)) : Nonempty (F.obj (mx F)) := by
  unfold mx
  exact (Finset.mem_filter.1 (Finset.max'_mem
    ((Finset.univ : Finset (Fin (n + 1))).filter (fun c : Fin (n + 1) => Nonempty (F.obj c))) _)).2

open Classical in
theorem mx_ge (F : PSh (finChain n)) (c : Fin (n + 1)) (h : Nonempty (F.obj c)) : c ≤ mx F := by
  unfold mx
  exact Finset.le_max' _ c (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

noncomputable def mF (n : Nat) : Functor (indCat (finChain n)) (liftSmallCat (finChain n)) where
  obj F := ⟨mx F⟩
  map {F G} α := ⟨by obtain ⟨a⟩ := mx_mem F; exact mx_ge G _ ⟨α.app _ a⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem plift_eq {p : Prop} (a b : PLift p) : a = b := by cases a; cases b; rfl

noncomputable def chainEquiv (n : Nat) :
    CatEquiv (liftSmallCat (finChain n)) (ind (finChain n)).cat where
  toFun := yF (finChain n)
  invFun := mF n
  unitIso :=
    { hom := ⟨fun x => ⟨by obtain ⟨h⟩ := mx_mem (yo (C := finChain n) x.down); exact h.down⟩,
        fun _ => rfl⟩
      inv := ⟨fun x => ⟨mx_ge (yo (C := finChain n) x.down) x.down ⟨⟨Nat.le_refl _⟩⟩⟩, fun _ => rfl⟩
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl }
  counitIso :=
    { hom := ⟨fun F => ⟨fun d h => F.map h (Classical.choice (mx_mem F)),
          fun _ _ => psh_sub F _ _ _⟩,
        fun _ => NT.ext' fun _ _ => psh_sub _ _ _ _⟩
      inv := ⟨fun F => ⟨fun d a => ⟨mx_ge F d ⟨a⟩⟩, fun _ _ => plift_eq _ _⟩,
        fun _ => NT.ext' fun _ _ => plift_eq _ _⟩
      hom_inv := fun _ => NT.ext' fun _ _ => plift_eq _ _
      inv_hom := fun _ => NT.ext' fun _ _ => psh_sub _ _ _ _ }

end chain

theorem notTerm : ¬ HasTerminal (liftSmallCat natChain) := by
  rintro ⟨t, ht⟩
  obtain ⟨⟨h⟩⟩ := (ht ⟨Nat.succ t.down⟩).1
  change Nat.succ t.down ≤ t.down at h
  exact Nat.not_succ_le_self _ h

def termP : PSh natChain where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  ne := ⟨(0 : ℕ), ⟨PUnit.unit⟩⟩
  dir c _ c' _ := ⟨Nat.add c c', PUnit.unit, ⟨Nat.le_add_right c c'⟩, ⟨Nat.le_add_left c' c⟩, rfl, rfl⟩
  eqz _ c' _ _ _ _ := ⟨c', PUnit.unit, ⟨Nat.le_refl c'⟩, rfl, rfl⟩

theorem term : HasTerminal (ind natChain).cat :=
  ⟨termP, fun _ => ⟨⟨⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩⟩, fun _ _ => NT.ext' fun _ _ => rfl⟩⟩

theorem fullProof : type_of% @OMA.S_mo_500353.main :=
  ⟨ind, yF, fun C D => ⟨fun Φ => lan D Φ, fun Φ Ψ => ⟨bij D Φ Ψ⟩, fun Φ => ⟨isoE D Φ⟩,
    fun Ψ => ⟨isoF D Ψ⟩⟩, fun C c => compact c, ⟨fun n => ⟨chainEquiv n⟩, notTerm, term⟩⟩

end X5

theorem OMA.solution : type_of% @OMA.S_mo_500353.main := X5.fullProof
