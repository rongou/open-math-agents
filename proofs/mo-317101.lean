import OMAStatements.S_mo_317101
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_317101

namespace OMA.P317101

theorem isOpen_of_local {X : TopSpace} (A : X.Carrier → Prop)
    (h : ∀ x, A x → ∃ W : OpenSet X, W.mem x ∧ ∀ y, W.mem y → A y) : X.IsOpen A := by
  have := X.isOpen_sUnion (I := {W : OpenSet X // ∀ y, W.mem y → A y})
    (fun i => i.1.mem) (fun i => i.1.isOpen)
  have e : (fun x => ∃ i : {W : OpenSet X // ∀ y, W.mem y → A y}, i.1.mem x) = A := by
    funext x
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact i.2 x hi
    · intro hx
      obtain ⟨W, hW, hWA⟩ := h x hx
      exact ⟨⟨W, hWA⟩, hW⟩
  rw [e] at this
  exact this

theorem openSet_ext {X : TopSpace} {U V : OpenSet X} (h : ∀ x, U.mem x ↔ V.mem x) : U = V := by
  cases U
  cases V
  congr
  funext x
  exact propext (h x)

theorem localSection_ext {X E : TopSpace} {pi : E.Carrier → X.Carrier} {U : OpenSet X}
    {s t : LocalSection E pi U} (h : ∀ x hx, s.toFun x hx = t.toFun x hx) : s = t := by
  cases s
  cases t
  congr
  funext x hx
  exact h x hx

theorem etHom_ext {X : TopSpace} {E₁ E₂ : EtSpace X} {f g : EtHom E₁ E₂}
    (h : ∀ e, f.toFun e = g.toFun e) : f = g := by
  cases f
  cases g
  congr
  funext e
  exact h e

theorem pshHom_ext {X : TopSpace} {C : Cat.{0}} {F G : Presheaf X C} {f g : PresheafHom F G}
    (h : ∀ U, f.app U = g.app U) : f = g := by
  cases f
  cases g
  congr
  funext U
  exact h U

theorem sref {X : TopSpace} (U : OpenSet X) : OpenSubset U U := fun _ h => h

theorem strans {X : TopSpace} {U V W : OpenSet X} (h1 : OpenSubset W V) (h2 : OpenSubset V U) :
    OpenSubset W U := fun x hx => h2 x (h1 x hx)

theorem sinl {X : TopSpace} (U V : OpenSet X) : OpenSubset (openInter U V) U := fun _ h => h.1

theorem sinr {X : TopSpace} (U V : OpenSet X) : OpenSubset (openInter U V) V := fun _ h => h.2

theorem sinter {X : TopSpace} {U V W : OpenSet X} (h1 : OpenSubset W U) (h2 : OpenSubset W V) :
    OpenSubset W (openInter U V) := fun x hx => ⟨h1 x hx, h2 x hx⟩

section Germs

variable {X : TopSpace} (P : Presheaf X SetCat)

abbrev PO (U : OpenSet X) : Type := P.obj U

def rs {U V : OpenSet X} (h : OpenSubset V U) (s : PO P U) : PO P V := P.res h s

theorem rs_rs {U V W : OpenSet X} (h1 : OpenSubset V U) (h2 : OpenSubset W V)
    (h3 : OpenSubset W U) (s : PO P U) : rs P h2 (rs P h1 s) = rs P h3 s := by
  have := P.res_comp h2 h1
  exact (congrFun this s).symm

theorem rs_id {U : OpenSet X} (h : OpenSubset U U) (s : PO P U) : rs P h s = s :=
  congrFun (P.res_id U) s

structure GRep (x : X.Carrier) : Type where
  U : OpenSet X
  hx : U.mem x
  s : PO P U

def GRel (x : X.Carrier) (a b : GRep P x) : Prop :=
  ∃ (W : OpenSet X) (_ : W.mem x) (h1 : OpenSubset W a.U) (h2 : OpenSubset W b.U),
    rs P h1 a.s = rs P h2 b.s

def gSetoid (x : X.Carrier) : Setoid (GRep P x) where
  r := GRel P x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨a.U, a.hx, sref _, sref _, rfl⟩
    · rintro a b ⟨W, hW, h1, h2, e⟩
      exact ⟨W, hW, h2, h1, e.symm⟩
    · rintro a b c ⟨W, hW, h1, h2, e⟩ ⟨W', hW', h1', h2', e'⟩
      refine ⟨openInter W W', ⟨hW, hW'⟩, strans (sinl W W') h1, strans (sinr W W') h2', ?_⟩
      rw [← rs_rs P h1 (sinl W W') (strans (sinl W W') h1), e,
        rs_rs P h2 (sinl W W') (strans (sinl W W') h2),
        ← rs_rs P h1' (sinr W W') (strans (sinr W W') h1'), e',
        rs_rs P h2' (sinr W W') (strans (sinr W W') h2')]

def Germ (x : X.Carrier) : Type := Quotient (gSetoid P x)

def germ {U : OpenSet X} (s : PO P U) {x : X.Carrier} (hx : U.mem x) : Germ P x :=
  Quotient.mk (gSetoid P x) ⟨U, hx, s⟩

theorem germ_eq_iff {U V : OpenSet X} (s : PO P U) (t : PO P V) {x : X.Carrier}
    (hx : U.mem x) (hx' : V.mem x) :
    germ P s hx = germ P t hx' ↔ ∃ (W : OpenSet X) (_ : W.mem x) (h1 : OpenSubset W U)
      (h2 : OpenSubset W V), rs P h1 s = rs P h2 t :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem germ_res {U V : OpenSet X} (h : OpenSubset V U) (s : PO P U) {x : X.Carrier}
    (hx : V.mem x) : germ P (rs P h s) hx = germ P s (h x hx) := by
  rw [germ_eq_iff]
  exact ⟨V, hx, sref V, h, by rw [rs_id]⟩

theorem germ_surj {x : X.Carrier} (g : Germ P x) :
    ∃ (U : OpenSet X) (s : PO P U) (hx : U.mem x), germ P s hx = g := by
  induction g using Quotient.ind with
  | _ a => exact ⟨a.U, a.s, a.hx, rfl⟩

abbrev EtC : Type := Σ x : X.Carrier, Germ P x

def EIsOpen (A : EtC P → Prop) : Prop :=
  ∀ e, A e → ∃ (U : OpenSet X) (s : PO P U) (hx : U.mem e.1),
    germ P s hx = e.2 ∧ ∀ y (hy : U.mem y), A ⟨y, germ P s hy⟩

theorem germ_eq_near {U V : OpenSet X} (s : PO P U) (t : PO P V) {x : X.Carrier}
    (hx : U.mem x) (hx' : V.mem x) (h : germ P s hx = germ P t hx') :
    ∃ (W : OpenSet X) (_ : W.mem x) (h1 : OpenSubset W U) (h2 : OpenSubset W V),
      ∀ y (hy : W.mem y), germ P s (h1 y hy) = germ P t (h2 y hy) := by
  obtain ⟨W, hW, h1, h2, e⟩ := (germ_eq_iff P s t hx hx').1 h
  refine ⟨W, hW, h1, h2, fun y hy => ?_⟩
  rw [← germ_res P h1 s hy, ← germ_res P h2 t hy, e]

abbrev EtTop : TopSpace where
  Carrier := EtC P
  IsOpen := EIsOpen P
  isOpen_univ := by
    rintro ⟨x, g⟩ _
    obtain ⟨U, s, hx, rfl⟩ := germ_surj P g
    exact ⟨U, s, hx, rfl, fun _ _ => trivial⟩
  isOpen_inter := by
    intro A B hA hB e he
    obtain ⟨U, s, hx, hs, hsA⟩ := hA e he.1
    obtain ⟨V, t, hx', ht, htB⟩ := hB e he.2
    obtain ⟨W, hW, h1, h2, hst⟩ := germ_eq_near P s t hx hx' (hs.trans ht.symm)
    refine ⟨W, rs P h1 s, hW, by rw [germ_res, hs], fun y hy => ⟨?_, ?_⟩⟩
    · rw [germ_res]
      exact hsA y _
    · rw [germ_res, hst y hy]
      exact htB y _
  isOpen_sUnion := by
    intro I S hS e ⟨i, hi⟩
    obtain ⟨U, s, hx, hs, hsA⟩ := hS i e hi
    exact ⟨U, s, hx, hs, fun y hy => ⟨i, hsA y hy⟩⟩

def sec {U : OpenSet X} (s : PO P U) : LocalSection (EtTop P) Sigma.fst U where
  toFun y hy := ⟨y, germ P s hy⟩
  is_sect _ _ := rfl
  cont V := by
    apply isOpen_of_local
    rintro y ⟨hy, hV⟩
    obtain ⟨U', t, hx', hg, hall⟩ := V.isOpen _ hV
    obtain ⟨W, hW, h1, h2, hst⟩ := germ_eq_near P t s hx' hy hg
    refine ⟨W, hW, fun z hz => ⟨h2 z hz, ?_⟩⟩
    rw [← hst z hz]
    exact hall z _

abbrev EtSp : EtSpace X where
  space := EtTop P
  pi := Sigma.fst
  pi_cont U := by
    rintro ⟨x, g⟩ hx
    obtain ⟨V, s, hxV, rfl⟩ := germ_surj P g
    refine ⟨openInter V U, rs P (sinl V U) s, ⟨hxV, hx⟩, germ_res P (sinl V U) s _, ?_⟩
    intro y hy
    exact hy.2
  local_homeo := by
    rintro ⟨x, g⟩
    obtain ⟨U, s, hx, rfl⟩ := germ_surj P g
    refine ⟨U, sec P s, hx, rfl, ?_⟩
    rintro ⟨y, g'⟩ ⟨hy, hyg⟩
    exact ⟨U, s, hy, eq_of_heq (Sigma.mk.inj_iff.1 hyg).2, fun z hz => ⟨hz, rfl⟩⟩


theorem sig_eq {U : OpenSet X} (s : PO P U) {e : EtC P} {z : X.Carrier} (h1 : e.1 = z)
    (hV : U.mem e.1) (h2 : germ P s hV = e.2) (hz : U.mem z) :
    e = ⟨z, germ P s hz⟩ := by
  obtain ⟨x, g⟩ := e
  simp only at h1
  subst h1
  have h3 : germ P s hV = g := h2
  rw [← h3]

theorem sig_snd {z : X.Carrier} {g g' : Germ P z} (h : (⟨z, g⟩ : EtC P) = ⟨z, g'⟩) :
    g = g' :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

theorem fnat {Q : Presheaf X SetCat} (f : PresheafHom P Q) {U V : OpenSet X}
    (h : OpenSubset V U) (a : PO P U) : rs Q h (f.app U a) = f.app V (rs P h a) :=
  congrFun (f.nat h) a

def eta : PresheafHom P (sectPresheaf (EtSp P)) where
  app U s := sec P s
  nat h := by
    funext s
    apply localSection_ext
    intro x hx
    show (⟨x, germ P s (h x hx)⟩ : EtC P) = ⟨x, germ P (rs P h s) hx⟩
    rw [germ_res]

theorem eta_app {U : OpenSet X} (s : PO P U) : (eta P).app U s = sec P s := rfl

structure LRep {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) : Type where
  W : OpenSet X
  sub : OpenSubset W U
  V : OpenSet X
  hWV : OpenSubset W V
  s : PO P V
  agree : ∀ z (hz : W.mem z), τ.toFun z (sub z hz) = ⟨z, germ P s (hWV z hz)⟩

def imgOpen {V : OpenSet X} (s : PO P V) : OpenSet (EtTop P) where
  mem e := ∃ he : V.mem e.1, germ P s he = e.2
  isOpen := by
    rintro e ⟨he, hg⟩
    exact ⟨V, s, he, hg, fun z hz => ⟨hz, rfl⟩⟩

theorem lrep_exists {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) (y : X.Carrier)
    (hy : U.mem y) : ∃ r : LRep P τ, r.W.mem y := by
  obtain ⟨V, s, hx, hg⟩ := germ_surj P (τ.toFun y hy).2
  let W : OpenSet X := ⟨_, τ.cont (imgOpen P s)⟩
  have hWV : OpenSubset W V := by
    rintro z ⟨hz, he, _⟩
    have := τ.is_sect z hz
    rw [this] at he
    exact he
  refine ⟨⟨W, fun z hz => hz.1, V, hWV, s, ?_⟩, ⟨hy, hx, hg⟩⟩
  rintro z ⟨hz, he, hge⟩
  exact sig_eq P s (τ.is_sect z hz) he hge _

section SheafTools

variable (H : Presheaf X SetCat) (hH : IsSheaf H)
include hH

theorem sheaf_local {U : OpenSet X} (a b : PO H U)
    (h : ∀ x, U.mem x → ∃ (W : OpenSet X) (_ : W.mem x) (hW : OpenSubset W U),
      rs H hW a = rs H hW b) : a = b := by
  let cov : OpenCover U :=
    { Idx := {W : OpenSet X // OpenSubset W U ∧ ∀ hW : OpenSubset W U, rs H hW a = rs H hW b}
      sets := fun i => i.1
      sub := fun i => i.2.1
      cover := fun x hx => by
        obtain ⟨W, hxW, hW, e⟩ := h x hx
        exact ⟨⟨W, hW, fun _ => e⟩, hxW⟩ }
  have hm : IsMatchingFamily H cov PUnit (fun i _ => rs H (cov.sub i) a) := by
    intro i j
    funext _
    show rs H (sinl _ _) (rs H (cov.sub i) a) = rs H (sinr _ _) (rs H (cov.sub j) a)
    rw [rs_rs H _ _ (strans (sinl _ _) (cov.sub i)), rs_rs H _ _ (strans (sinl _ _) (cov.sub i))]
  obtain ⟨c, _, huniq⟩ := hH U cov PUnit _ hm
  have ea := huniq (fun _ => a) (fun i => rfl)
  have eb := huniq (fun _ => b) (fun i => by
    funext _
    exact ((i.2.2 (cov.sub i)).symm))
  exact congrFun (ea.trans eb.symm) PUnit.unit

theorem sheaf_glue {U : OpenSet X} (I : Type) (W : I → OpenSet X) (hW : ∀ i, OpenSubset (W i) U)
    (hcov : ∀ x, U.mem x → ∃ i, (W i).mem x) (a : ∀ i, PO H (W i))
    (hm : ∀ i j, rs H (sinl (W i) (W j)) (a i) = rs H (sinr (W i) (W j)) (a j)) :
    ∃ c : PO H U, ∀ i, rs H (hW i) c = a i := by
  let cov : OpenCover U := { Idx := I, sets := W, sub := hW, cover := hcov }
  have hm' : IsMatchingFamily H cov PUnit (fun i _ => a i) := by
    intro i j
    funext _
    exact hm i j
  obtain ⟨c, hc, _⟩ := hH U cov PUnit _ hm'
  exact ⟨c PUnit.unit, fun i => congrFun (hc i) PUnit.unit⟩

end SheafTools

theorem f_agree (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    {V1 V2 W : OpenSet X} (s : PO P V1) (t : PO P V2) (k1 : OpenSubset W V1)
    (k2 : OpenSubset W V2) (h : ∀ z (hz : W.mem z), germ P s (k1 z hz) = germ P t (k2 z hz)) :
    f.app W (rs P k1 s) = f.app W (rs P k2 t) := by
  apply sheaf_local H hH
  intro z hz
  obtain ⟨N, hN, h1, h2, e⟩ := (germ_eq_iff P s t _ _).1 (h z hz)
  refine ⟨openInter N W, ⟨hN, hz⟩, sinr N W, ?_⟩
  rw [fnat, fnat, rs_rs P k1 (sinr N W) (strans (sinl N W) h1),
    rs_rs P k2 (sinr N W) (strans (sinl N W) h2), ← rs_rs P h1 (sinl N W), e, rs_rs]

def IsU (H : Presheaf X SetCat) (f : PresheafHom P H) {U : OpenSet X}
    (τ : LocalSection (EtTop P) Sigma.fst U) (c : PO H U) : Prop :=
  ∀ r : LRep P τ, rs H r.sub c = f.app r.W (rs P r.hWV r.s)

theorem isU_exists (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) : ∃ c, IsU P H f τ c := by
  apply sheaf_glue H hH (LRep P τ) (fun r => r.W) (fun r => r.sub)
    (fun x hx => lrep_exists P τ x hx)
  intro i j
  rw [fnat, fnat, rs_rs P i.hWV (sinl _ _) (strans (sinl _ _) i.hWV),
    rs_rs P j.hWV (sinr _ _) (strans (sinr _ _) j.hWV)]
  apply f_agree P H hH f
  intro z hz
  have e1 := i.agree z hz.1
  have e2 := j.agree z hz.2
  exact sig_snd P (e1.symm.trans e2)

theorem isU_unique (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) (c c' : PO H U)
    (hc : IsU P H f τ c) (hc' : IsU P H f τ c') : c = c' := by
  apply sheaf_local H hH
  intro z hz
  obtain ⟨r, hr⟩ := lrep_exists P τ z hz
  exact ⟨r.W, hr, r.sub, (hc r).trans (hc' r).symm⟩

theorem sec_of_lrep {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) (r : LRep P τ) :
    rs (sectPresheaf (EtSp P)) r.sub τ = sec P (rs P r.hWV r.s) := by
  apply localSection_ext
  intro z hz
  show τ.toFun z (r.sub z hz) = ⟨z, germ P (rs P r.hWV r.s) hz⟩
  rw [r.agree z hz, germ_res]

open Classical in
noncomputable def uMap (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H) :
    PresheafHom (sectPresheaf (EtSp P)) H where
  app U τ := Classical.choose (isU_exists P H hH f τ)
  nat {U V} h := by
    funext τ
    show rs H h (Classical.choose (isU_exists P H hH f τ)) =
      Classical.choose (isU_exists P H hH f (rs (sectPresheaf (EtSp P)) h τ))
    apply isU_unique P H hH f (rs (sectPresheaf (EtSp P)) h τ)
    · intro r'
      have hc := Classical.choose_spec (isU_exists P H hH f τ)
      let r : LRep P τ := ⟨r'.W, strans r'.sub h, r'.V, r'.hWV, r'.s, fun z hz => r'.agree z hz⟩
      rw [rs_rs H h r'.sub (strans r'.sub h)]
      exact hc r
    · exact Classical.choose_spec (isU_exists P H hH f _)

theorem uMap_spec (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    {U : OpenSet X} (τ : LocalSection (EtTop P) Sigma.fst U) :
    IsU P H f τ ((uMap P H hH f).app U τ) :=
  Classical.choose_spec (isU_exists P H hH f τ)

theorem uMap_eta (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    {U : OpenSet X} (s : PO P U) : (uMap P H hH f).app U (sec P s) = f.app U s := by
  apply isU_unique P H hH f (sec P s) _ _ (uMap_spec P H hH f _)
  intro r
  rw [fnat]
  apply f_agree P H hH f
  intro z hz
  have := r.agree z hz
  exact sig_snd P this

theorem uMap_unique (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H)
    (u' : PresheafHom (sectPresheaf (EtSp P)) H)
    (hu' : ∀ U : OpenSet X, SetCat.comp (u'.app U) ((eta P).app U) = f.app U) :
    u' = uMap P H hH f := by
  apply pshHom_ext
  intro U
  funext τ
  apply isU_unique P H hH f τ _ _ _ (uMap_spec P H hH f τ)
  intro r
  rw [fnat]
  refine (congrArg (u'.app r.W) (sec_of_lrep P τ r)).trans ?_
  exact congrFun (hu' r.W) _

theorem sheafify (H : Presheaf X SetCat) (hH : IsSheaf H) (f : PresheafHom P H) :
    ∃ u : PresheafHom (sectPresheaf (EtSp P)) H,
      (∀ U : OpenSet X, SetCat.comp (u.app U) ((eta P).app U) = f.app U) ∧
      (∀ u' : PresheafHom (sectPresheaf (EtSp P)) H,
        (∀ U : OpenSet X, SetCat.comp (u'.app U) ((eta P).app U) = f.app U) → u' = u) :=
  ⟨uMap P H hH f, fun U => funext fun s => uMap_eta P H hH f s, uMap_unique P H hH f⟩

end Germs

section Part1

variable {X : TopSpace}

theorem sec_congr {E : TopSpace} {pi : E.Carrier → X.Carrier} {U : OpenSet X}
    (s : LocalSection E pi U) {x y : X.Carrier} (h : x = y) (hx : U.mem x) (hy : U.mem y) :
    s.toFun x hx = s.toFun y hy := by
  subst h
  rfl

theorem sect_isSheaf (E : EtSpace X) : IsSheaf (sectPresheaf E) := by
  intro U cov T g hm
  have hpt : ∀ (t : T) (i j : cov.Idx) (x : X.Carrier) (hi : (cov.sets i).mem x)
      (hj : (cov.sets j).mem x), (g i t).toFun x hi = (g j t).toFun x hj := by
    intro t i j x hi hj
    have := congrArg (fun τ : LocalSection E.space E.pi (openInter (cov.sets i) (cov.sets j)) =>
      τ.toFun x ⟨hi, hj⟩) (congrFun (hm i j) t)
    exact this
  classical
  let gl : T → LocalSection E.space E.pi U := fun t =>
    { toFun := fun x hx => (g (Classical.choose (cov.cover x hx)) t).toFun x
        (Classical.choose_spec (cov.cover x hx))
      is_sect := fun x hx => (g _ t).is_sect x _
      cont := fun V => by
        apply isOpen_of_local
        rintro x ⟨hx, hV⟩
        obtain ⟨i, hi⟩ := cov.cover x hx
        refine ⟨⟨_, (g i t).cont V⟩, ⟨hi, ?_⟩, ?_⟩
        · rw [hpt t i (Classical.choose (cov.cover x hx)) x hi
            (Classical.choose_spec (cov.cover x hx))]
          exact hV
        · rintro y ⟨hy, hyV⟩
          refine ⟨cov.sub i y hy, ?_⟩
          rw [← hpt t i (Classical.choose (cov.cover y (cov.sub i y hy))) y hy
            (Classical.choose_spec (cov.cover y (cov.sub i y hy)))]
          exact hyV }
  have hgl : ∀ i, SetCat.comp ((sectPresheaf E).res (cov.sub i)) gl = g i := by
    intro i
    funext t
    apply localSection_ext
    intro x hx
    exact hpt t _ i x _ hx
  refine ⟨gl, hgl, ?_⟩
  intro s' hs'
  funext t
  apply localSection_ext
  intro x hx
  obtain ⟨i, hi⟩ := cov.cover x hx
  have e1 := congrArg (fun τ : LocalSection E.space E.pi (cov.sets i) => τ.toFun x hi)
    (congrFun (hs' i) t)
  have e2 := congrArg (fun τ : LocalSection E.space E.pi (cov.sets i) => τ.toFun x hi)
    (congrFun (hgl i) t)
  exact e1.trans e2.symm

variable (P Q R : Presheaf X SetCat)

def gmap (φ : PresheafHom P Q) (x : X.Carrier) : Germ P x → Germ Q x :=
  Quotient.lift (fun a : GRep P x => germ Q (φ.app a.U a.s) a.hx) (by
    rintro a b ⟨W, hW, h1, h2, e⟩
    show germ Q (φ.app a.U a.s) a.hx = germ Q (φ.app b.U b.s) b.hx
    rw [germ_eq_iff]
    exact ⟨W, hW, h1, h2, by rw [fnat, fnat, e]⟩)

theorem gmap_germ (φ : PresheafHom P Q) {U : OpenSet X} (s : PO P U) {x : X.Carrier}
    (hx : U.mem x) : gmap P Q φ x (germ P s hx) = germ Q (φ.app U s) hx := rfl

def EtMap (φ : PresheafHom P Q) : EtHom (EtSp P) (EtSp Q) where
  toFun e := ⟨e.1, gmap P Q φ e.1 e.2⟩
  «over» _ := rfl
  cont A := by
    rintro ⟨x, g⟩ hA
    obtain ⟨U, s, hx, rfl⟩ := germ_surj P g
    obtain ⟨V, t, hxV, hg, hall⟩ := A.isOpen _ hA
    obtain ⟨W, hW, h1, h2, hst⟩ := germ_eq_near Q t (φ.app U s) hxV hx hg
    refine ⟨W, rs P h2 s, hW, germ_res P h2 s hW, fun y hy => ?_⟩
    show A.mem ⟨y, germ Q (φ.app W (rs P h2 s)) hy⟩
    rw [← fnat, germ_res, ← hst y hy]
    exact hall y _

theorem etMap_pt (φ : PresheafHom P Q) {U : OpenSet X} (s : PO P U) {x : X.Carrier}
    (hx : U.mem x) : (EtMap P Q φ).toFun ⟨x, germ P s hx⟩ = ⟨x, germ Q (φ.app U s) hx⟩ := rfl

theorem etMap_id : EtMap P P ((PshCat X SetCat).id P) = (EtCat X).id (EtSp P) := by
  apply etHom_ext
  rintro ⟨x, g⟩
  obtain ⟨U, s, hx, rfl⟩ := germ_surj P g
  rfl

theorem etMap_comp (φ : PresheafHom P Q) (ψ : PresheafHom Q R) :
    EtMap P R ((PshCat X SetCat).comp ψ φ) = (EtCat X).comp (EtMap Q R ψ) (EtMap P Q φ) := by
  apply etHom_ext
  rintro ⟨x, g⟩
  obtain ⟨U, s, hx, rfl⟩ := germ_surj P g
  rfl

def EtF (X : TopSpace) : Functor (PshCat X SetCat) (EtCat X) where
  obj P := EtSp P
  map {P Q} φ := EtMap P Q φ
  map_id P := etMap_id P
  map_comp {P Q R} ψ φ := etMap_comp P Q R φ ψ

def GammaF (X : TopSpace) : Functor (EtCat X) (ShCat X SetCat) where
  obj E := ⟨sectPresheaf E, sect_isSheaf E⟩
  map f := (sectFunctor X).map f
  map_id E := (sectFunctor X).map_id E
  map_comp f g := (sectFunctor X).map_comp f g

def EtShF (X : TopSpace) : Functor (ShCat X SetCat) (EtCat X) where
  obj S := EtSp S.psh
  map {S T} φ := EtMap S.psh T.psh φ
  map_id S := etMap_id S.psh
  map_comp {S T R} ψ φ := etMap_comp S.psh T.psh R.psh φ ψ

theorem sect_agree (E : EtSpace X) {U U' : OpenSet X} (τ : LocalSection E.space E.pi U)
    (τ' : LocalSection E.space E.pi U') {x : X.Carrier} (hx : U.mem x) (hx' : U'.mem x)
    (h : τ.toFun x hx = τ'.toFun x hx') :
    germ (sectPresheaf E) τ hx = germ (sectPresheaf E) τ' hx' := by
  obtain ⟨U0, s0, h0, hs0, himg⟩ := E.local_homeo (τ.toFun x hx)
  let Img : OpenSet E.space := ⟨_, himg⟩
  let O1 : OpenSet X := ⟨_, τ.cont Img⟩
  let O2 : OpenSet X := ⟨_, τ'.cont Img⟩
  have k1 : OpenSubset (openInter O1 O2) U := fun y hy => hy.1.1
  have k2 : OpenSubset (openInter O1 O2) U' := fun y hy => hy.2.1
  have key : ∀ (σ : LocalSection E.space E.pi U) y (hy : U.mem y)
      (hI : Img.mem (σ.toFun y hy)), ∃ hy0 : U0.mem y, σ.toFun y hy = s0.toFun y hy0 := by
    intro σ y hy ⟨hy0, e⟩
    have hp := σ.is_sect y hy
    refine ⟨hp ▸ hy0, ?_⟩
    exact e.symm.trans (sec_congr s0 hp _ _)
  have key' : ∀ (σ : LocalSection E.space E.pi U') y (hy : U'.mem y)
      (hI : Img.mem (σ.toFun y hy)), ∃ hy0 : U0.mem y, σ.toFun y hy = s0.toFun y hy0 := by
    intro σ y hy ⟨hy0, e⟩
    have hp := σ.is_sect y hy
    refine ⟨hp ▸ hy0, ?_⟩
    exact e.symm.trans (sec_congr s0 hp _ _)
  have himgx : Img.mem (τ.toFun x hx) := ⟨h0, hs0⟩
  apply (germ_eq_iff (sectPresheaf E) τ τ' hx hx').2
  refine ⟨openInter O1 O2, ⟨⟨hx, himgx⟩, ⟨hx', h ▸ himgx⟩⟩, k1, k2, ?_⟩
  apply localSection_ext
  intro y hy
  show τ.toFun y (k1 y hy) = τ'.toFun y (k2 y hy)
  obtain ⟨_, e1⟩ := key τ y hy.1.1 hy.1.2
  obtain ⟨_, e2⟩ := key' τ' y hy.2.1 hy.2.2
  rw [e1, e2]

section Unit

variable (E : EtSpace X)

def ufun (x : X.Carrier) : Germ (sectPresheaf E) x → E.space.Carrier :=
  Quotient.lift (fun a : GRep (sectPresheaf E) x => a.s.toFun x a.hx) (by
    rintro a b ⟨W, hW, h1, h2, e'⟩
    have := congrArg (fun τ : LocalSection E.space E.pi W => τ.toFun x hW) e'
    exact this)

def unitFrom : EtHom (EtSp (sectPresheaf E)) E where
  toFun e := ufun E e.1 e.2
  «over» := by
    rintro ⟨x, g⟩
    obtain ⟨U, s, hx, rfl⟩ := germ_surj _ g
    exact s.is_sect x hx
  cont V := by
    rintro ⟨x, g⟩ hV
    obtain ⟨U, τ, hx, rfl⟩ := germ_surj _ g
    let O : OpenSet X := ⟨_, τ.cont V⟩
    have k : OpenSubset O U := fun y hy => hy.1
    refine ⟨O, rs (sectPresheaf E) k τ, ⟨hx, hV⟩, germ_res _ k τ _, fun y hy => ?_⟩
    exact hy.2

theorem unitFrom_pt {U : OpenSet X} (τ : LocalSection E.space E.pi U) {x : X.Carrier}
    (hx : U.mem x) : (unitFrom E).toFun ⟨x, germ (sectPresheaf E) τ hx⟩ = τ.toFun x hx := rfl

theorem lh_spec (e : E.space.Carrier) : ∃ (U : OpenSet X) (s : LocalSection E.space E.pi U)
    (hx : U.mem (E.pi e)), s.toFun (E.pi e) hx = e ∧
      E.space.IsOpen (fun y => ∃ hy : U.mem (E.pi y), s.toFun (E.pi y) hy = y) :=
  E.local_homeo e

noncomputable def lhU (e : E.space.Carrier) : OpenSet X := Classical.choose (lh_spec E e)
noncomputable def lhS (e : E.space.Carrier) : LocalSection E.space E.pi (lhU E e) :=
  Classical.choose (Classical.choose_spec (lh_spec E e))
theorem lhX (e : E.space.Carrier) : (lhU E e).mem (E.pi e) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (lh_spec E e)))
theorem lhE (e : E.space.Carrier) : (lhS E e).toFun (E.pi e) (lhX E e) = e :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (lh_spec E e)))).1
theorem lhO (e : E.space.Carrier) : E.space.IsOpen
    (fun y => ∃ hy : (lhU E e).mem (E.pi y), (lhS E e).toFun (E.pi y) hy = y) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (lh_spec E e)))).2

noncomputable def unitTo : EtHom E (EtSp (sectPresheaf E)) where
  toFun e := ⟨E.pi e, germ (sectPresheaf E) (lhS E e) (lhX E e)⟩
  «over» _ := rfl
  cont A := by
    apply isOpen_of_local
    intro e hA
    obtain ⟨V, τ, hxV, hg, hall⟩ := A.isOpen _ hA
    obtain ⟨W, hW, h1, h2, est⟩ := (germ_eq_iff _ τ (lhS E e) hxV (lhX E e)).1 hg
    have hagree : ∀ y (hy : W.mem y), τ.toFun y (h1 y hy) = (lhS E e).toFun y (h2 y hy) := by
      intro y hy
      exact congrArg (fun σ : LocalSection E.space E.pi W => σ.toFun y hy) est
    let N : OpenSet E.space := ⟨_, E.space.isOpen_inter (lhO E e) (E.pi_cont W)⟩
    refine ⟨N, ⟨⟨lhX E e, lhE E e⟩, ?_⟩, ?_⟩
    · show W.mem (E.pi e)
      exact hW
    · rintro e' ⟨⟨hy0, he'⟩, hW'⟩
      show A.mem ⟨E.pi e', germ (sectPresheaf E) (lhS E e') (lhX E e')⟩
      have : germ (sectPresheaf E) (lhS E e') (lhX E e') =
          germ (sectPresheaf E) τ (h1 _ hW') := by
        apply sect_agree
        rw [lhE, hagree _ hW', he']
      rw [this]
      exact hall _ _

theorem unit_hom_inv : (EtCat X).comp (unitFrom E) (unitTo E) = (EtCat X).id E := by
  apply etHom_ext
  intro e
  exact lhE E e

theorem unit_inv_hom :
    (EtCat X).comp (unitTo E) (unitFrom E) = (EtCat X).id (EtSp (sectPresheaf E)) := by
  apply etHom_ext
  rintro ⟨x, g⟩
  obtain ⟨U, τ, hx, rfl⟩ := germ_surj _ g
  show (⟨E.pi (τ.toFun x hx), germ (sectPresheaf E) (lhS E _) (lhX E _)⟩ : EtC _) =
    ⟨x, germ (sectPresheaf E) τ hx⟩
  apply sig_eq _ τ (τ.is_sect x hx) (by show U.mem (E.pi (τ.toFun x hx)); rw [τ.is_sect]; exact hx)
  apply sect_agree
  rw [lhE]
  exact sec_congr τ (τ.is_sect x hx) _ _

end Unit

theorem unit_nat {E₁ E₂ : EtSpace X} (f : EtHom E₁ E₂) :
    (EtCat X).comp (unitTo E₂) f =
      (EtCat X).comp (EtMap _ _ ((sectFunctor X).map f)) (unitTo E₁) := by
  apply etHom_ext
  intro e
  show (⟨E₂.pi (f.toFun e), germ (sectPresheaf E₂) (lhS E₂ (f.toFun e)) (lhX E₂ _)⟩ : EtC _) =
    ⟨E₁.pi e, germ (sectPresheaf E₂) ((sectFunctor X).map f |>.app _ (lhS E₁ e)) (lhX E₁ e)⟩
  have hV : (lhU E₂ (f.toFun e)).mem (E₁.pi e) := by rw [← f.«over» e]; exact lhX E₂ _
  have h2 : germ (sectPresheaf E₂) (lhS E₂ (f.toFun e)) hV =
      germ (sectPresheaf E₂) ((sectFunctor X).map f |>.app _ (lhS E₁ e)) (lhX E₁ e) := by
    apply sect_agree
    show (lhS E₂ (f.toFun e)).toFun _ _ = f.toFun ((lhS E₁ e).toFun _ _)
    rw [sec_congr (lhS E₂ (f.toFun e)) (f.«over» e).symm _ (lhX E₂ _)]
    simp only [lhE]
  exact (sig_eq (sectPresheaf E₂) (lhS E₂ (f.toFun e))
    (e := ⟨E₁.pi e, germ (sectPresheaf E₂) ((sectFunctor X).map f |>.app _ (lhS E₁ e)) (lhX E₁ e)⟩)
    (f.«over» e).symm hV h2 _).symm

theorem unitInv_nat {E₁ E₂ : EtSpace X} (f : EtHom E₁ E₂) :
    (EtCat X).comp (unitFrom E₂) (EtMap _ _ ((sectFunctor X).map f)) =
      (EtCat X).comp f (unitFrom E₁) := by
  apply etHom_ext
  rintro ⟨x, g⟩
  obtain ⟨U, τ, hx, rfl⟩ := germ_surj _ g
  rfl

end Part1



section Part1b

variable {X : TopSpace}

theorem sec_map (P Q : Presheaf X SetCat) (φ : PresheafHom P Q) {U : OpenSet X} (s : PO P U) :
    ((sectFunctor X).map (EtMap P Q φ)).app U (sec P s) = sec Q (φ.app U s) :=
  localSection_ext fun _ _ => rfl

noncomputable def counitHom (S : Sheaf X SetCat) : PresheafHom (sectPresheaf (EtSp S.psh)) S.psh :=
  uMap S.psh S.psh S.isSheaf ((PshCat X SetCat).id S.psh)

theorem counitHom_sec (S : Sheaf X SetCat) {U : OpenSet X} (s : PO S.psh U) :
    (counitHom S).app U (sec S.psh s) = s :=
  uMap_eta S.psh S.psh S.isSheaf _ s

theorem counit_nat (S S' : Sheaf X SetCat) (φ : PresheafHom S.psh S'.psh) :
    (PshCat X SetCat).comp (counitHom S') ((sectFunctor X).map (EtMap _ _ φ)) =
      (PshCat X SetCat).comp φ (counitHom S) :=
  (uMap_unique S.psh S'.psh S'.isSheaf φ
    ((PshCat X SetCat).comp (counitHom S') ((sectFunctor X).map (EtMap _ _ φ)))
    (fun U => funext fun s => by
      show (counitHom S').app U (((sectFunctor X).map (EtMap _ _ φ)).app U
        (sec S.psh s)) = φ.app U s
      rw [sec_map, counitHom_sec])).trans
  (uMap_unique S.psh S'.psh S'.isSheaf φ
    ((PshCat X SetCat).comp φ (counitHom S))
    (fun U => funext fun s => by
      show φ.app U ((counitHom S).app U (sec S.psh s)) = φ.app U s
      rw [counitHom_sec])).symm

theorem counit_hom_inv (S : Sheaf X SetCat) :
    (PshCat X SetCat).comp (eta S.psh) (counitHom S) =
      (PshCat X SetCat).id (sectPresheaf (EtSp S.psh)) :=
  (uMap_unique S.psh _ (sect_isSheaf _) (eta S.psh)
    ((PshCat X SetCat).comp (eta S.psh) (counitHom S))
    (fun U => funext fun s => by
      show sec S.psh ((counitHom S).app U (sec S.psh s)) = sec S.psh s
      rw [counitHom_sec])).trans
  (uMap_unique S.psh _ (sect_isSheaf _) (eta S.psh)
    ((PshCat X SetCat).id (sectPresheaf (EtSp S.psh))) (fun U => rfl)).symm

theorem counit_inv_hom (S : Sheaf X SetCat) :
    (PshCat X SetCat).comp (counitHom S) (eta S.psh) = (PshCat X SetCat).id S.psh := by
  apply pshHom_ext
  intro U
  funext s
  exact counitHom_sec S s

noncomputable def isEquivGamma (X : TopSpace) : IsEquiv (GammaF X) where
  invFun := EtShF X
  unitIso :=
    { hom := { app := fun E => unitTo E, nat := fun f => unit_nat f }
      inv := { app := fun E => unitFrom E, nat := fun f => unitInv_nat f }
      hom_inv := fun E => unit_hom_inv E
      inv_hom := fun E => unit_inv_hom E }
  counitIso :=
    { hom :=
        { app := fun S => counitHom S
          nat := fun {S S'} φ => counit_nat S S' φ }
      inv :=
        { app := fun S => eta S.psh
          nat := fun {S S'} φ => by
            apply pshHom_ext
            intro U
            funext s
            exact (sec_map S.psh S'.psh φ s).symm }
      hom_inv := fun S => counit_hom_inv S
      inv_hom := fun S => counit_inv_hom S }
theorem part1 (X : TopSpace) :
    ∃ (Et : Functor (PshCat X SetCat) (EtCat X))
      (Gamma : Functor (EtCat X) (ShCat X SetCat)),
      compFunctor Gamma (shInclusion X SetCat) = sectFunctor X ∧
      Nonempty (IsEquiv Gamma) ∧
      ∀ F : Presheaf X SetCat,
        ∃ eta : PresheafHom F (Gamma.obj (Et.obj F)).psh,
          IsSheafification F (Gamma.obj (Et.obj F)) eta :=
  ⟨EtF X, GammaF X, rfl, ⟨isEquivGamma X⟩,
    fun F => ⟨eta F, fun H f => sheafify F H.psh H.isSheaf f⟩⟩

end Part1b



section Part4

noncomputable def ofFinite (α : Type) [Finite α] : FinSetObj where
  Carrier := α
  size := Nat.card α
  toFin := Finite.equivFin α
  ofFin := (Finite.equivFin α).symm
  left_inv x := (Finite.equivFin α).symm_apply_apply x
  right_inv i := (Finite.equivFin α).apply_symm_apply i

noncomputable def finUnit : FinSetObj := ofFinite PUnit

noncomputable def skyPsh (i : Nat) : Presheaf discreteNatTop FinSetCat where
  obj U := ofFinite (U.mem i → Bool)
  res {U V} h f := fun hv => f (h i hv)
  res_id _ := rfl
  res_comp _ _ := rfl

theorem sky_isSheaf (i : Nat) : IsSheaf (skyPsh i) := by
  intro U cov T g hm
  have hpt : ∀ (t : T.Carrier) (j k : cov.Idx) (hj : (cov.sets j).mem i)
      (hk : (cov.sets k).mem i), g j t hj = g k t hk := by
    intro t j k hj hk
    have := congrFun (hm j k) t
    exact congrFun this ⟨hj, hk⟩
  classical
  let gl : T.Carrier → (U.mem i → Bool) := fun t hU =>
    g (Classical.choose (cov.cover i hU)) t (Classical.choose_spec (cov.cover i hU))
  have hgl : ∀ j, FinSetCat.comp ((skyPsh i).res (cov.sub j)) gl = g j := by
    intro j
    funext t hj
    exact hpt t _ j _ hj
  refine ⟨gl, hgl, ?_⟩
  intro s' hs'
  funext t hU
  obtain ⟨j, hj⟩ := cov.cover i hU
  have e1 := congrFun (congrFun (hs' j) t) hj
  have e2 := congrFun (congrFun (hgl j) t) hj
  exact e1.trans e2.symm

def skyMap (i : Nat) : PresheafHom constBoolFinPsh (skyPsh i) where
  app U := fun b _ => b
  nat _ := rfl

def ptOpen (i : Nat) : OpenSet discreteNatTop := ⟨fun x => x = i, trivial⟩

def univOpen : OpenSet discreteNatTop := ⟨fun _ => True, trivial⟩

theorem part4 : ¬ ∃ (G : Sheaf discreteNatTop FinSetCat)
    (eta : PresheafHom constBoolFinPsh G.psh), IsSheafification constBoolFinPsh G eta := by
  rintro ⟨G, eta, hG⟩
  -- G is subsingleton on empty opens
  have hsub : ∀ (V : OpenSet discreteNatTop), (∀ x, ¬ V.mem x) →
      ∀ a b : (G.psh.obj V).Carrier, a = b := by
    intro V hV a b
    let cov : OpenCover V :=
      { Idx := PEmpty
        sets := fun e => PEmpty.elim e
        sub := fun e => PEmpty.elim e
        cover := fun x hx => absurd hx (hV x) }
    obtain ⟨s, _, huniq⟩ := G.isSheaf V cov finUnit (fun e => PEmpty.elim e)
      (fun e => PEmpty.elim e)
    have ea := huniq (fun _ => a) (fun e => PEmpty.elim e)
    have eb := huniq (fun _ => b) (fun e => PEmpty.elim e)
    exact congrFun (ea.trans eb.symm) PUnit.unit
  -- eta is injective at points
  have hinj : ∀ (i : Nat) (b b' : Bool), eta.app (ptOpen i) b = eta.app (ptOpen i) b' →
      b = b' := by
    intro i b b' h
    obtain ⟨u, hu, _⟩ := hG ⟨skyPsh i, sky_isSheaf i⟩ (skyMap i)
    have e1 := congrFun (hu (ptOpen i)) b
    have e2 := congrFun (hu (ptOpen i)) b'
    have e3 : (skyMap i).app (ptOpen i) b = (skyMap i).app (ptOpen i) b' := by
      rw [← e1, ← e2]
      show u.app (ptOpen i) (eta.app (ptOpen i) b) = u.app (ptOpen i) (eta.app (ptOpen i) b')
      rw [h]
    exact congrFun e3 (rfl : i = i)
  -- glue
  let cov : OpenCover univOpen :=
    { Idx := Nat
      sets := ptOpen
      sub := fun _ _ _ => trivial
      cover := fun x _ => ⟨x, rfl⟩ }
  have glue : ∀ n : Nat, ∃ s : (G.psh.obj univOpen).Carrier, ∀ j : Nat,
      G.psh.res (cov.sub j) s = eta.app (ptOpen j) (decide (j = n)) := by
    intro n
    have hm : IsMatchingFamily G.psh cov finUnit
        (fun j _ => eta.app (ptOpen j) (decide (j = n))) := by
      intro j k
      funext t
      by_cases hjk : j = k
      · subst hjk
        rfl
      · apply hsub
        intro x hx
        exact hjk (hx.1.symm.trans hx.2)
    obtain ⟨s, hs, _⟩ := G.isSheaf univOpen cov finUnit _ hm
    exact ⟨s PUnit.unit, fun j => congrFun (hs j) PUnit.unit⟩
  choose F hF using glue
  have hFinj : Function.Injective F := by
    intro n m h
    have := (hF n m).symm.trans ((congrArg (G.psh.res (cov.sub m)) h).trans (hF m m))
    have := hinj m _ _ this
    have hmn : m = n := by simpa using this
    exact hmn.symm
  have : Finite (G.psh.obj univOpen).Carrier :=
    Finite.of_injective (G.psh.obj univOpen).toFin
      (fun a b h => by
        have := congrArg (G.psh.obj univOpen).ofFin h
        rwa [(G.psh.obj univOpen).left_inv, (G.psh.obj univOpen).left_inv] at this)
  have : Finite Nat := Finite.of_injective F hFinj
  exact not_finite Nat

end Part4



section AbTools

theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

theorem ab_idem (A : AbGrp) (a : A.Carrier) (h : A.add a a = a) : a = A.zero := by
  have h2 : A.add (A.add a a) (A.neg a) = A.add a (A.neg a) := by rw [h]
  rw [A.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

theorem ab_neg_unique (A : AbGrp) (y z : A.Carrier) (h : A.add z y = A.zero) :
    z = A.neg y := by
  calc z = A.add z A.zero := (ab_add_zero A z).symm
    _ = A.add z (A.add y (A.neg y)) := by rw [ab_add_neg]
    _ = A.add (A.add z y) (A.neg y) := by rw [A.add_assoc]
    _ = A.neg y := by rw [h, A.zero_add]

theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_idem
  rw [← f.map_add, A.zero_add]

theorem hom_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_neg_unique
  rw [← f.map_add, A.neg_add, hom_zero]

theorem abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr
  funext a
  exact h a

end AbTools

section Part3

variable {X : TopSpace} (F : Presheaf X AbCat)

abbrev FO (U : OpenSet X) : AbGrp := F.obj U

abbrev PA : Presheaf X SetCat where
  obj U := (FO F U).Carrier
  res h := (F.res h).toFun
  res_id U := congrArg AbHom.toFun (F.res_id U)
  res_comp h1 h2 := congrArg AbHom.toFun (F.res_comp h1 h2)

theorem rsA_add {U V : OpenSet X} (h : OpenSubset V U) (s t : (FO F U).Carrier) :
    rs (PA F) h ((FO F U).add s t) = (FO F V).add (rs (PA F) h s) (rs (PA F) h t) :=
  (F.res h).map_add s t

theorem rsA_zero {U V : OpenSet X} (h : OpenSubset V U) :
    rs (PA F) h (FO F U).zero = (FO F V).zero :=
  hom_zero (F.res h)

theorem rsA_neg {U V : OpenSet X} (h : OpenSubset V U) (s : (FO F U).Carrier) :
    rs (PA F) h ((FO F U).neg s) = (FO F V).neg (rs (PA F) h s) :=
  hom_neg (F.res h) s

def univO (X : TopSpace) : OpenSet X := ⟨fun _ => True, X.isOpen_univ⟩

def gzero (x : X.Carrier) : Germ (PA F) x :=
  germ (PA F) (FO F (univO X)).zero (trivial : (univO X).mem x)

theorem germ_restrict2 {U V : OpenSet X} (s : PO (PA F) U) (t : PO (PA F) V) {W : OpenSet X}
    (k1 : OpenSubset W U) (k2 : OpenSubset W V) {x : X.Carrier} (hW : W.mem x)
    (e : rs (PA F) k1 s = rs (PA F) k2 t) (hx : U.mem x) (hx' : V.mem x) :
    germ (PA F) s hx = germ (PA F) t hx' :=
  (germ_eq_iff _ s t hx hx').2 ⟨W, hW, k1, k2, e⟩

def gadd (x : X.Carrier) : Germ (PA F) x → Germ (PA F) x → Germ (PA F) x :=
  Quotient.lift₂ (fun a b : GRep (PA F) x =>
    germ (PA F) ((FO F (openInter a.U b.U)).add (rs (PA F) (sinl a.U b.U) a.s)
      (rs (PA F) (sinr a.U b.U) b.s)) (⟨a.hx, b.hx⟩ : (openInter a.U b.U).mem x)) (by
    rintro a1 b1 a2 b2 ⟨W1, hW1, h1, h2, e1⟩ ⟨W2, hW2, h1', h2', e2⟩
    have ka1 : OpenSubset (openInter W1 W2) a1.U := strans (sinl _ _) h1
    have ka2 : OpenSubset (openInter W1 W2) a2.U := strans (sinl _ _) h2
    have kb1 : OpenSubset (openInter W1 W2) b1.U := strans (sinr _ _) h1'
    have kb2 : OpenSubset (openInter W1 W2) b2.U := strans (sinr _ _) h2'
    apply germ_restrict2 F _ _ (W := openInter W1 W2) (sinter ka1 kb1) (sinter ka2 kb2)
      ⟨hW1, hW2⟩
    rw [rsA_add, rsA_add, rs_rs (PA F) (sinl _ _) _ ka1, rs_rs (PA F) (sinr _ _) _ kb1,
      rs_rs (PA F) (sinl _ _) _ ka2, rs_rs (PA F) (sinr _ _) _ kb2,
      ← rs_rs (PA F) h1 (sinl W1 W2) ka1, e1, rs_rs (PA F) h2 (sinl W1 W2) ka2,
      ← rs_rs (PA F) h1' (sinr W1 W2) kb1, e2, rs_rs (PA F) h2' (sinr W1 W2) kb2])

def gneg (x : X.Carrier) : Germ (PA F) x → Germ (PA F) x :=
  Quotient.lift (fun a : GRep (PA F) x => germ (PA F) ((FO F a.U).neg a.s) a.hx) (by
    rintro a b ⟨W, hW, h1, h2, e⟩
    apply germ_restrict2 F _ _ h1 h2 hW
    rw [rsA_neg, rsA_neg, e])

theorem gadd_same {U : OpenSet X} (s t : PO (PA F) U) {x : X.Carrier} (hx : U.mem x) :
    gadd F x (germ (PA F) s hx) (germ (PA F) t hx) = germ (PA F) ((FO F U).add s t) hx := by
  show germ (PA F) ((FO F (openInter U U)).add (rs (PA F) (sinl U U) s)
      (rs (PA F) (sinr U U) t)) _ = _
  rw [← rsA_add]
  exact germ_res (PA F) (sinl U U) ((FO F U).add s t) _

theorem gneg_germ {U : OpenSet X} (s : PO (PA F) U) {x : X.Carrier} (hx : U.mem x) :
    gneg F x (germ (PA F) s hx) = germ (PA F) ((FO F U).neg s) hx := rfl

theorem gzero_eq {U : OpenSet X} {x : X.Carrier} (hx : U.mem x) :
    gzero F x = germ (PA F) (FO F U).zero hx := by
  have k : OpenSubset U (univO X) := fun _ _ => trivial
  rw [← rsA_zero F k, germ_res]
  rfl

theorem common2 {x : X.Carrier} (g1 g2 : Germ (PA F) x) :
    ∃ (U : OpenSet X) (hx : U.mem x) (s t : PO (PA F) U),
      g1 = germ (PA F) s hx ∧ g2 = germ (PA F) t hx := by
  obtain ⟨U1, s1, h1, rfl⟩ := germ_surj _ g1
  obtain ⟨U2, s2, h2, rfl⟩ := germ_surj _ g2
  exact ⟨openInter U1 U2, ⟨h1, h2⟩, rs _ (sinl _ _) s1, rs _ (sinr _ _) s2,
    (germ_res (PA F) (sinl U1 U2) s1 ⟨h1, h2⟩).symm,
    (germ_res (PA F) (sinr U1 U2) s2 ⟨h1, h2⟩).symm⟩

theorem common3 {x : X.Carrier} (g1 g2 g3 : Germ (PA F) x) :
    ∃ (U : OpenSet X) (hx : U.mem x) (s t r : PO (PA F) U),
      g1 = germ (PA F) s hx ∧ g2 = germ (PA F) t hx ∧ g3 = germ (PA F) r hx := by
  obtain ⟨U1, h1, s1, t1, rfl, rfl⟩ := common2 F g1 g2
  obtain ⟨U3, s3, h3, rfl⟩ := germ_surj _ g3
  exact ⟨openInter U1 U3, ⟨h1, h3⟩, rs _ (sinl _ _) s1, rs _ (sinl _ _) t1,
    rs _ (sinr _ _) s3, (germ_res (PA F) (sinl U1 U3) s1 ⟨h1, h3⟩).symm,
    (germ_res (PA F) (sinl U1 U3) t1 ⟨h1, h3⟩).symm,
    (germ_res (PA F) (sinr U1 U3) s3 ⟨h1, h3⟩).symm⟩

theorem gadd_comm' (x : X.Carrier) (a b : Germ (PA F) x) : gadd F x a b = gadd F x b a := by
  obtain ⟨U, hx, s, t, rfl, rfl⟩ := common2 F a b
  rw [gadd_same, gadd_same, (FO F U).add_comm]

theorem gadd_assoc' (x : X.Carrier) (a b c : Germ (PA F) x) :
    gadd F x (gadd F x a b) c = gadd F x a (gadd F x b c) := by
  obtain ⟨U, hx, s, t, r, rfl, rfl, rfl⟩ := common3 F a b c
  rw [gadd_same, gadd_same, gadd_same, gadd_same, (FO F U).add_assoc]

theorem gzero_add' (x : X.Carrier) (a : Germ (PA F) x) : gadd F x (gzero F x) a = a := by
  obtain ⟨U, s, hx, rfl⟩ := germ_surj _ a
  rw [gzero_eq F hx, gadd_same, (FO F U).zero_add]

theorem gneg_add' (x : X.Carrier) (a : Germ (PA F) x) :
    gadd F x (gneg F x a) a = gzero F x := by
  obtain ⟨U, s, hx, rfl⟩ := germ_surj _ a
  rw [gneg_germ, gadd_same, (FO F U).neg_add, gzero_eq F hx]

def IsLoc {U : OpenSet X} (φ : ∀ x, U.mem x → Germ (PA F) x) : Prop :=
  ∀ x (hx : U.mem x), ∃ (W : OpenSet X) (_ : W.mem x) (k : OpenSubset W U) (s : PO (PA F) W),
    ∀ z (hz : W.mem z), φ z (k z hz) = germ (PA F) s hz

abbrev LG (U : OpenSet X) : Type := {φ : ∀ x, U.mem x → Germ (PA F) x // IsLoc F φ}

def lgZero (U : OpenSet X) : LG F U :=
  ⟨fun x _ => gzero F x, fun x hx => ⟨U, hx, sref U, (FO F U).zero,
    fun z hz => gzero_eq F hz⟩⟩

def lgAdd {U : OpenSet X} (φ ψ : LG F U) : LG F U :=
  ⟨fun x hx => gadd F x (φ.1 x hx) (ψ.1 x hx), fun x hx => by
    obtain ⟨W1, h1, k1, s1, e1⟩ := φ.2 x hx
    obtain ⟨W2, h2, k2, s2, e2⟩ := ψ.2 x hx
    refine ⟨openInter W1 W2, ⟨h1, h2⟩, strans (sinl _ _) k1,
      (FO F _).add (rs _ (sinl W1 W2) s1) (rs _ (sinr W1 W2) s2), fun z hz => ?_⟩
    rw [← gadd_same, germ_res, germ_res, ← e1 z hz.1, ← e2 z hz.2]⟩

def lgNeg {U : OpenSet X} (φ : LG F U) : LG F U :=
  ⟨fun x hx => gneg F x (φ.1 x hx), fun x hx => by
    obtain ⟨W1, h1, k1, s1, e1⟩ := φ.2 x hx
    refine ⟨W1, h1, k1, (FO F _).neg s1, fun z hz => ?_⟩
    show gneg F z (φ.1 z _) = _
    rw [e1 z hz, gneg_germ]⟩

theorem lg_ext {U : OpenSet X} {φ ψ : LG F U} (h : ∀ x hx, φ.1 x hx = ψ.1 x hx) : φ = ψ :=
  Subtype.ext (funext fun x => funext fun hx => h x hx)

def Gobj (U : OpenSet X) : AbGrp where
  Carrier := LG F U
  zero := lgZero F U
  add := lgAdd F
  neg := lgNeg F
  add_assoc a b c := lg_ext F fun x _ => gadd_assoc' F x _ _ _
  zero_add a := lg_ext F fun x _ => gzero_add' F x _
  add_comm a b := lg_ext F fun x _ => gadd_comm' F x _ _
  neg_add a := lg_ext F fun x _ => gneg_add' F x _

def lgRes {U V : OpenSet X} (h : OpenSubset V U) (φ : LG F U) : LG F V :=
  ⟨fun x hx => φ.1 x (h x hx), fun x hx => by
    obtain ⟨W, hW, k, s, e⟩ := φ.2 x (h x hx)
    refine ⟨openInter W V, ⟨hW, hx⟩, sinr W V, rs _ (sinl W V) s, fun z hz => ?_⟩
    rw [germ_res]
    exact e z hz.1⟩

def Gres {U V : OpenSet X} (h : OpenSubset V U) : AbHom (Gobj F U) (Gobj F V) where
  toFun := lgRes F h
  map_add _ _ := rfl

def Gpsh : Presheaf X AbCat where
  obj U := Gobj F U
  res h := Gres F h
  res_id _ := rfl
  res_comp _ _ := rfl

theorem G_isSheaf : IsSheaf (Gpsh F) := by
  intro U cov T g hm
  have hpt : ∀ (t : T.Carrier) (i j : cov.Idx) (x : X.Carrier) (hi : (cov.sets i).mem x)
      (hj : (cov.sets j).mem x), ((g i).toFun t).1 x hi = ((g j).toFun t).1 x hj := by
    intro t i j x hi hj
    have := congrArg (fun k : AbHom T (Gobj F (openInter (cov.sets i) (cov.sets j))) =>
      (k.toFun t).1 x ⟨hi, hj⟩) (hm i j)
    exact this
  classical
  let glf : T.Carrier → LG F U := fun t =>
    ⟨fun x hx => ((g (Classical.choose (cov.cover x hx))).toFun t).1 x
        (Classical.choose_spec (cov.cover x hx)), fun x hx => by
      obtain ⟨i, hi⟩ := cov.cover x hx
      obtain ⟨W, hW, k, s, e⟩ := ((g i).toFun t).2 x hi
      refine ⟨W, hW, strans k (cov.sub i), s, fun z hz => ?_⟩
      exact (hpt t _ i z _ (k z hz)).trans (e z hz)⟩
  let gl : AbHom T (Gobj F U) :=
    { toFun := glf
      map_add := fun a b => lg_ext F fun x hx => by
        show ((g _).toFun (T.add a b)).1 x _ = gadd F x (((g _).toFun a).1 x _)
          (((g _).toFun b).1 x _)
        rw [(g _).map_add]
        rfl }
  have hgl : ∀ i, AbCat.comp ((Gpsh F).res (cov.sub i)) gl = g i := by
    intro i
    apply abHom_ext
    intro t
    apply lg_ext
    intro x hx
    exact hpt t _ i x _ hx
  refine ⟨gl, hgl, ?_⟩
  intro s' hs'
  apply abHom_ext
  intro t
  apply lg_ext
  intro x hx
  obtain ⟨i, hi⟩ := cov.cover x hx
  have e1 := congrArg (fun k : AbHom T (Gobj F (cov.sets i)) => (k.toFun t).1 x hi) (hs' i)
  have e2 := congrArg (fun k : AbHom T (Gobj F (cov.sets i)) => (k.toFun t).1 x hi) (hgl i)
  exact e1.trans e2.symm

def GSh : Sheaf X AbCat := ⟨Gpsh F, G_isSheaf F⟩

def etaG : PresheafHom F (Gpsh F) where
  app U :=
    { toFun := fun s => ⟨fun x hx => germ (PA F) s hx, fun x hx => ⟨U, hx, sref U, s,
        fun _ _ => rfl⟩⟩
      map_add := fun s t => lg_ext F fun x hx => (gadd_same F s t hx).symm }
  nat h := by
    apply abHom_ext
    intro s
    apply lg_ext F
    intro x hx
    exact (germ_res (PA F) h s hx).symm

end Part3



section Part3b

variable {X : TopSpace}

def gat (P : Presheaf X SetCat) {x : X.Carrier} (e : EtC P) (h : e.1 = x) : Germ P x := h ▸ e.2

theorem gat_of (P : Presheaf X SetCat) {x : X.Carrier} (e : EtC P) (h : e.1 = x) (g : Germ P x)
    (he : e = ⟨x, g⟩) : gat P e h = g := by
  subst he
  rfl

theorem sig_gat (P : Presheaf X SetCat) {x : X.Carrier} (e : EtC P) (h : e.1 = x) :
    (⟨x, gat P e h⟩ : EtC P) = e := by
  subst h
  rfl

variable (F : Presheaf X AbCat)

def toSf {U : OpenSet X} (φ : LG F U) : LocalSection (EtTop (PA F)) Sigma.fst U where
  toFun x hx := ⟨x, φ.1 x hx⟩
  is_sect _ _ := rfl
  cont V := by
    apply isOpen_of_local
    rintro x ⟨hx, hV⟩
    obtain ⟨W, hW, k, s, e⟩ := φ.2 x hx
    have hV' : V.mem ⟨x, germ (PA F) s hW⟩ := by
      have := e x hW
      rw [← this]
      exact hV
    obtain ⟨V', t, hxV', hg, hall⟩ := V.isOpen _ hV'
    obtain ⟨N, hN, h1, h2, hst⟩ := germ_eq_near (PA F) t s hxV' hW hg
    refine ⟨N, hN, fun z hz => ⟨k z (h2 z hz), ?_⟩⟩
    show V.mem ⟨z, φ.1 z (k z (h2 z hz))⟩
    rw [e z (h2 z hz), ← hst z hz]
    exact hall z _

def ofSf {U : OpenSet X} (τ : LocalSection (EtTop (PA F)) Sigma.fst U) : LG F U :=
  ⟨fun x hx => gat (PA F) (τ.toFun x hx) (τ.is_sect x hx), fun x hx => by
    obtain ⟨r, hr⟩ := lrep_exists (PA F) τ x hx
    refine ⟨r.W, hr, r.sub, rs (PA F) r.hWV r.s, fun z hz => ?_⟩
    rw [germ_res]
    exact gat_of (PA F) _ _ _ (r.agree z hz)⟩

theorem toSf_eta {U : OpenSet X} (s : PO (PA F) U) :
    toSf F ((etaG F).app U |>.toFun s) = sec (PA F) s :=
  localSection_ext fun _ _ => rfl

def toS : PresheafHom (compPresheaf abForget (Gpsh F)) (sectPresheaf (EtSp (PA F))) where
  app U φ := toSf F φ
  nat _ := funext fun _ => localSection_ext fun _ _ => rfl

def ofS : PresheafHom (sectPresheaf (EtSp (PA F))) (compPresheaf abForget (Gpsh F)) where
  app U τ := ofSf F τ
  nat _ := funext fun _ => lg_ext F fun _ _ => rfl

theorem ofS_toS : (PshCat X SetCat).comp (ofS F) (toS F) =
    (PshCat X SetCat).id (compPresheaf abForget (Gpsh F)) :=
  pshHom_ext fun _ => funext fun _ => lg_ext F fun _ _ => rfl

theorem toS_ofS : (PshCat X SetCat).comp (toS F) (ofS F) =
    (PshCat X SetCat).id (sectPresheaf (EtSp (PA F))) :=
  pshHom_ext fun _ => funext fun τ => localSection_ext fun x hx => sig_gat (PA F) _ _

theorem ab_glue_elem (H : Presheaf X AbCat) (hH : IsSheaf H) {U : OpenSet X}
    (cov : OpenCover U) (a : ∀ i, (FO H (cov.sets i)).Carrier)
    (hm : ∀ i j, rs (PA H) (sinl (cov.sets i) (cov.sets j)) (a i) =
      rs (PA H) (sinr (cov.sets i) (cov.sets j)) (a j)) :
    ∃ c : (FO H U).Carrier, ∀ i, rs (PA H) (cov.sub i) c = a i := by
  let M : AbGrp :=
    { Carrier := {a : ∀ i, (FO H (cov.sets i)).Carrier // ∀ i j,
        rs (PA H) (sinl (cov.sets i) (cov.sets j)) (a i) =
          rs (PA H) (sinr (cov.sets i) (cov.sets j)) (a j)}
      zero := ⟨fun i => (FO H _).zero, fun i j => by rw [rsA_zero, rsA_zero]⟩
      add := fun a b => ⟨fun i => (FO H _).add (a.1 i) (b.1 i), fun i j => by
        rw [rsA_add, rsA_add, a.2 i j, b.2 i j]⟩
      neg := fun a => ⟨fun i => (FO H _).neg (a.1 i), fun i j => by
        rw [rsA_neg, rsA_neg, a.2 i j]⟩
      add_assoc := fun a b c => Subtype.ext (funext fun i => (FO H _).add_assoc _ _ _)
      zero_add := fun a => Subtype.ext (funext fun i => (FO H _).zero_add _)
      add_comm := fun a b => Subtype.ext (funext fun i => (FO H _).add_comm _ _)
      neg_add := fun a => Subtype.ext (funext fun i => (FO H _).neg_add _) }
  let p : ∀ i, AbCat.Hom M (H.obj (cov.sets i)) := fun i =>
    { toFun := fun a => a.1 i, map_add := fun _ _ => rfl }
  have hm' : IsMatchingFamily H cov M p := by
    intro i j
    apply abHom_ext
    intro a
    exact a.2 i j
  obtain ⟨σ, hσ, _⟩ := hH U cov M p hm'
  refine ⟨σ.toFun ⟨a, hm⟩, fun i => ?_⟩
  exact congrArg (fun k : AbHom M (H.obj (cov.sets i)) => k.toFun ⟨a, hm⟩) (hσ i)

theorem ab_unique_elem (H : Presheaf X AbCat) (hH : IsSheaf H) {U : OpenSet X}
    (cov : OpenCover U) (c c' : (FO H U).Carrier)
    (h : ∀ i, rs (PA H) (cov.sub i) c = rs (PA H) (cov.sub i) c') : c = c' := by
  let M : AbGrp :=
    { Carrier := {p : (FO H U).Carrier × (FO H U).Carrier //
        ∀ i, rs (PA H) (cov.sub i) p.1 = rs (PA H) (cov.sub i) p.2}
      zero := ⟨((FO H U).zero, (FO H U).zero), fun i => rfl⟩
      add := fun a b => ⟨((FO H U).add a.1.1 b.1.1, (FO H U).add a.1.2 b.1.2), fun i => by
        rw [rsA_add, rsA_add, a.2 i, b.2 i]⟩
      neg := fun a => ⟨((FO H U).neg a.1.1, (FO H U).neg a.1.2), fun i => by
        rw [rsA_neg, rsA_neg, a.2 i]⟩
      add_assoc := fun a b c => Subtype.ext (Prod.ext ((FO H U).add_assoc _ _ _)
        ((FO H U).add_assoc _ _ _))
      zero_add := fun a => Subtype.ext (Prod.ext ((FO H U).zero_add _) ((FO H U).zero_add _))
      add_comm := fun a b => Subtype.ext (Prod.ext ((FO H U).add_comm _ _)
        ((FO H U).add_comm _ _))
      neg_add := fun a => Subtype.ext (Prod.ext ((FO H U).neg_add _) ((FO H U).neg_add _)) }
  let q1 : AbCat.Hom M (H.obj U) := { toFun := fun a => a.1.1, map_add := fun _ _ => rfl }
  let q2 : AbCat.Hom M (H.obj U) := { toFun := fun a => a.1.2, map_add := fun _ _ => rfl }
  let g : ∀ i, AbCat.Hom M (H.obj (cov.sets i)) := fun i => AbCat.comp (H.res (cov.sub i)) q1
  have hm : IsMatchingFamily H cov M g := by
    intro i j
    apply abHom_ext
    intro a
    show rs (PA H) (sinl _ _) (rs (PA H) (cov.sub i) a.1.1) =
      rs (PA H) (sinr _ _) (rs (PA H) (cov.sub j) a.1.1)
    rw [rs_rs (PA H) _ _ (strans (sinl _ _) (cov.sub i)),
      rs_rs (PA H) _ _ (strans (sinl _ _) (cov.sub i))]
  obtain ⟨σ, _, huniq⟩ := hH U cov M g hm
  have e1 := huniq q1 (fun i => rfl)
  have e2 := huniq q2 (fun i => abHom_ext fun a => (a.2 i).symm)
  have := congrArg (fun k : AbHom M (H.obj U) => k.toFun ⟨(c, c'), h⟩) (e1.trans e2.symm)
  exact this

theorem ab_set_sheaf (H : Presheaf X AbCat) (hH : IsSheaf H) : IsSheaf (PA H) := by
  intro U cov T g hm
  have hex : ∀ t : T, ∃ c : (FO H U).Carrier, ∀ i, rs (PA H) (cov.sub i) c = g i t :=
    fun t => ab_glue_elem H hH cov (fun i => g i t) (fun i j => congrFun (hm i j) t)
  choose s hs using hex
  refine ⟨s, fun i => funext fun t => hs t i, fun s' hs' => funext fun t => ?_⟩
  apply ab_unique_elem H hH cov
  intro i
  exact (congrFun (hs' i) t).trans (hs t i).symm

def setHom {G : Presheaf X AbCat} (f : PresheafHom F G) : PresheafHom (PA F) (PA G) where
  app U := (f.app U).toFun
  nat h := congrArg AbHom.toFun (f.nat h)

end Part3b



section Part3c

variable {X : TopSpace} (F : Presheaf X AbCat) (H : Sheaf X AbCat) (f : PresheafHom F H.psh)

theorem hH' : IsSheaf (PA H.psh) := ab_set_sheaf H.psh H.isSheaf

noncomputable abbrev U0 : PresheafHom (sectPresheaf (EtSp (PA F))) (PA H.psh) :=
  uMap (PA F) (PA H.psh) (hH' H) (setHom F f)

theorem germ_lg {U : OpenSet X} (φ : LG F U) (r : LRep (PA F) (toSf F φ)) (z : X.Carrier)
    (hz : r.W.mem z) : φ.1 z (r.sub z hz) = germ (PA F) r.s (r.hWV z hz) :=
  sig_snd (PA F) (r.agree z hz)

theorem setHom_add {U : OpenSet X} (a b : (FO F U).Carrier) :
    (setHom F f).app U ((FO F U).add a b) =
      (FO H.psh U).add ((setHom F f).app U a) ((setHom F f).app U b) :=
  (f.app U).map_add a b

theorem U0_add {U : OpenSet X} (φ ψ : LG F U) :
    (U0 F H f).app U (toSf F (lgAdd F φ ψ)) =
      (FO H.psh U).add ((U0 F H f).app U (toSf F φ)) ((U0 F H f).app U (toSf F ψ)) := by
  symm
  apply isU_unique (PA F) (PA H.psh) (hH' H) (setHom F f) (toSf F (lgAdd F φ ψ)) _ _ ?_
    (uMap_spec (PA F) (PA H.psh) (hH' H) (setHom F f) _)
  intro r
  rw [rsA_add]
  apply sheaf_local (PA H.psh) (hH' H)
  intro z hz
  obtain ⟨r1, hr1⟩ := lrep_exists (PA F) (toSf F φ) z (r.sub z hz)
  obtain ⟨r2, hr2⟩ := lrep_exists (PA F) (toSf F ψ) z (r.sub z hz)
  let N := openInter r.W (openInter r1.W r2.W)
  have kN : OpenSubset N r.W := sinl _ _
  have k1 : OpenSubset N r1.W := strans (sinr _ _) (sinl _ _)
  have k2 : OpenSubset N r2.W := strans (sinr _ _) (sinr _ _)
  refine ⟨N, ⟨hz, hr1, hr2⟩, kN, ?_⟩
  have hA := uMap_spec (PA F) (PA H.psh) (hH' H) (setHom F f) (toSf F φ) r1
  have hB := uMap_spec (PA F) (PA H.psh) (hH' H) (setHom F f) (toSf F ψ) r2
  rw [rsA_add, rs_rs _ r.sub kN (strans kN r.sub), rs_rs _ r.sub kN (strans kN r.sub),
    ← rs_rs _ r1.sub k1 (strans kN r.sub), ← rs_rs _ r2.sub k2 (strans kN r.sub)]
  rw [hA, hB, fnat, fnat, fnat, rs_rs _ r1.hWV k1 (strans k1 r1.hWV),
    rs_rs _ r2.hWV k2 (strans k2 r2.hWV), rs_rs _ r.hWV kN (strans kN r.hWV), ← setHom_add]
  refine (congrArg ((setHom F f).app N) (rs_id (PA F) (sref N) _)).symm.trans ?_
  apply f_agree (PA F) (PA H.psh) (hH' H) (setHom F f)
  intro y hy
  rw [← gadd_same, germ_res, germ_res, ← germ_lg F φ r1 y (k1 y hy),
    ← germ_lg F ψ r2 y (k2 y hy), ← germ_lg F (lgAdd F φ ψ) r y (kN y hy)]
  rfl

noncomputable def uAb : PresheafHom (Gpsh F) H.psh where
  app U :=
    { toFun := fun φ => (U0 F H f).app U (toSf F φ)
      map_add := fun φ ψ => U0_add F H f φ ψ }
  nat {U V} h := abHom_ext fun φ =>
    (fnat _ (U0 F H f) h (toSf F φ)).trans
      (congrArg ((U0 F H f).app V) (localSection_ext fun _ _ => rfl))

theorem uAb_spec : IsSheafification F (GSh F) (etaG F) := by
  intro H f
  refine ⟨uAb F H f, ?_, ?_⟩
  · intro U
    apply abHom_ext
    intro s
    show (U0 F H f).app U (toSf F ((etaG F).app U |>.toFun s)) = (f.app U).toFun s
    rw [toSf_eta]
    exact uMap_eta (PA F) (PA H.psh) (hH' H) (setHom F f) s
  · intro u' hu'
    apply pshHom_ext
    intro U
    apply abHom_ext
    intro φ
    let u'' : PresheafHom (sectPresheaf (EtSp (PA F))) (PA H.psh) :=
      { app := fun U τ => (u'.app U).toFun (ofSf F τ)
        nat := fun h => funext fun τ => congrFun (congrArg AbHom.toFun (u'.nat h)) (ofSf F τ) }
    have := uMap_unique (PA F) (PA H.psh) (hH' H) (setHom F f) u''
      (fun U => funext fun s => congrFun (congrArg AbHom.toFun (hu' U)) s)
    exact congrFun (congrArg (fun k => PresheafHom.app k U) this) (toSf F φ)

theorem part3 (X : TopSpace) (F : Presheaf X AbCat) :
    ∃ (G : Sheaf X AbCat) (eta : PresheafHom F G.psh) (E : EtSpace X),
      IsSheafification F G eta ∧
      (∃ etaSet : PresheafHom (compPresheaf abForget F) (sectPresheaf E),
        (∀ (H : Sheaf X SetCat) (f : PresheafHom (compPresheaf abForget F) H.psh),
          ∃ u : PresheafHom (sectPresheaf E) H.psh,
            (∀ U : OpenSet X, SetCat.comp (u.app U) (etaSet.app U) = f.app U) ∧
            (∀ u' : PresheafHom (sectPresheaf E) H.psh,
              (∀ U : OpenSet X, SetCat.comp (u'.app U) (etaSet.app U) = f.app U) → u' = u)) ∧
        ∃ (toS : PresheafHom (compPresheaf abForget G.psh) (sectPresheaf E))
          (ofS : PresheafHom (sectPresheaf E) (compPresheaf abForget G.psh)),
          (PshCat X SetCat).comp ofS toS = (PshCat X SetCat).id (compPresheaf abForget G.psh) ∧
          (PshCat X SetCat).comp toS ofS = (PshCat X SetCat).id (sectPresheaf E) ∧
          ∀ U : OpenSet X, SetCat.comp (toS.app U) ((eta.app U).toFun) = etaSet.app U) :=
  ⟨GSh F, etaG F, EtSp (PA F), uAb_spec F,
    ⟨eta (PA F), fun H f => sheafify (PA F) H.psh H.isSheaf f, toS F, ofS F, ofS_toS F,
      toS_ofS F, fun U => funext fun s => localSection_ext fun _ _ => rfl⟩⟩

end Part3c



section Part2

variable {X : TopSpace} {C : Cat.{0}}

theorem repEtHom_ext {Φ Ψ : RepEtObj X C} {f g : RepEtHom Φ Ψ} (h : ∀ T, f.app T = g.app T) :
    f = g := by
  cases f
  cases g
  congr
  funext T
  exact h T

abbrev homPsh (S : Presheaf X C) (T : C.Obj) : Presheaf X SetCat where
  obj U := C.Hom T (S.obj U)
  res h f := C.comp (S.res h) f
  res_id U := funext fun f => by
    show C.comp (S.res _) f = f
    rw [S.res_id, C.id_comp]
  res_comp hVW hUV := funext fun f => by
    show C.comp (S.res _) f = C.comp (S.res hVW) (C.comp (S.res hUV) f)
    rw [S.res_comp, C.comp_assoc]

theorem homPsh_isSheaf {S : Presheaf X C} (hS : IsSheaf S) (T : C.Obj) :
    IsSheaf (homPsh S T) := by
  intro U cov T' g hm
  have hex : ∀ t : T', ∃ s : C.Hom T (S.obj U),
      (∀ i, C.comp (S.res (cov.sub i)) s = g i t) ∧
      (∀ s' : C.Hom T (S.obj U), (∀ i, C.comp (S.res (cov.sub i)) s' = g i t) → s' = s) :=
    fun t => hS U cov T (fun i => g i t) (fun i j => congrFun (hm i j) t)
  choose s hs huniq using hex
  exact ⟨s, fun i => funext fun t => hs t i,
    fun s' hs' => funext fun t => huniq t (s' t) (fun i => congrFun (hs' i) t)⟩

def preHom (S : Presheaf X C) {T₁ T₂ : C.Obj} (g : C.Hom T₂ T₁) :
    PresheafHom (homPsh S T₁) (homPsh S T₂) where
  app U f := C.comp f g
  nat h := funext fun f => (C.comp_assoc _ _ _).symm

def postHom {S S' : Presheaf X C} (φ : PresheafHom S S') (T : C.Obj) :
    PresheafHom (homPsh S T) (homPsh S' T) where
  app U f := C.comp (φ.app U) f
  nat h := funext fun f => by
    show C.comp (S'.res h) (C.comp (φ.app _) f) = C.comp (φ.app _) (C.comp (S.res h) f)
    rw [← C.comp_assoc, φ.nat h, C.comp_assoc]

noncomputable def cnt (P : Presheaf X SetCat) (hP : IsSheaf P) :
    PresheafHom (sectPresheaf (EtSp P)) P :=
  uMap P P hP ((PshCat X SetCat).id P)

theorem cnt_sec (P : Presheaf X SetCat) (hP : IsSheaf P) {U : OpenSet X} (s : PO P U) :
    (cnt P hP).app U (sec P s) = s :=
  counitHom_sec ⟨P, hP⟩ s

theorem sec_cnt (P : Presheaf X SetCat) (hP : IsSheaf P) {U : OpenSet X}
    (τ : LocalSection (EtTop P) Sigma.fst U) : sec P ((cnt P hP).app U τ) = τ :=
  congrFun (congrArg (fun k => PresheafHom.app k U) (counit_hom_inv ⟨P, hP⟩)) τ

theorem etMap_eq {P Q : Presheaf X SetCat} {φ ψ : PresheafHom P Q} (h : φ = ψ) :
    EtMap P Q φ = EtMap P Q ψ := by rw [h]

noncomputable def FobjR (S : Sheaf X C) : RepEtObj X C where
  etObj T := EtSp (homPsh S.psh T)
  etMap g := EtMap _ _ (preHom S.psh g)
  etMap_id T := by
    rw [← etMap_id]
    exact etMap_eq (pshHom_ext fun U => funext fun f => C.comp_id f)
  etMap_comp f g := by
    rw [← etMap_comp]
    exact etMap_eq (pshHom_ext fun U => funext fun k => (C.comp_assoc _ _ _).symm)
  repObj U := S.psh.obj U
  repToSect U T f := sec (homPsh S.psh T) f
  sectToRep U T τ := (cnt (homPsh S.psh T) (homPsh_isSheaf S.isSheaf T)).app U τ
  left_inv U T f := cnt_sec (homPsh S.psh T) (homPsh_isSheaf S.isSheaf T) f
  right_inv U T τ := sec_cnt (homPsh S.psh T) (homPsh_isSheaf S.isSheaf T) τ
  nat_T U _ _ g f x hx := rfl

noncomputable def FmapR {S S' : Sheaf X C} (φ : PresheafHom S.psh S'.psh) :
    RepEtHom (FobjR S) (FobjR S') where
  app T := EtMap _ _ (postHom φ T)
  nat {T₁ T₂} g := by
    apply etHom_ext
    rintro ⟨x, gm⟩
    obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
    show (⟨x, germ (homPsh S'.psh T₂) (C.comp (C.comp (φ.app U) f) g) hx⟩ : EtC _) =
      ⟨x, germ (homPsh S'.psh T₂) (C.comp (φ.app U) (C.comp f g)) hx⟩
    rw [C.comp_assoc]

noncomputable def FR (X : TopSpace) (C : Cat.{0}) : Functor (ShCat X C) (RepEtCat X C) where
  obj S := FobjR S
  map φ := FmapR φ
  map_id S := by
    apply repEtHom_ext
    intro T
    apply etHom_ext
    rintro ⟨x, gm⟩
    obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
    show (⟨x, germ (homPsh S.psh T) (C.comp (C.id _) f) hx⟩ : EtC _) = ⟨x, germ _ f hx⟩
    rw [C.id_comp]
  map_comp {S₁ S₂ S₃} ψ φ := by
    apply repEtHom_ext
    intro T
    apply etHom_ext
    rintro ⟨x, gm⟩
    obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
    show (⟨x, germ (homPsh S₃.psh T) (C.comp (C.comp (ψ.app U) (φ.app U)) f) hx⟩ : EtC _) =
      ⟨x, germ (homPsh S₃.psh T) (C.comp (ψ.app U) (C.comp (φ.app U) f)) hx⟩
    rw [C.comp_assoc]

end Part2



section Part2b

variable {X : TopSpace} {C : Cat.{0}}

def smap {E₁ E₂ : EtSpace X} (f : EtHom E₁ E₂) {U : OpenSet X}
    (τ : LocalSection E₁.space E₁.pi U) : LocalSection E₂.space E₂.pi U :=
  ((sectFunctor X).map f).app U τ

variable (Φ : RepEtObj X C)

theorem toS_inj {U : OpenSet X} {T : C.Obj} {a b : C.Hom T (Φ.repObj U)}
    (h : Φ.repToSect U T a = Φ.repToSect U T b) : a = b := by
  rw [← Φ.left_inv U T a, h, Φ.left_inv]

def resΦ {U V : OpenSet X} (h : OpenSubset V U) : C.Hom (Φ.repObj U) (Φ.repObj V) :=
  Φ.sectToRep V (Φ.repObj U)
    (rs (sectPresheaf (Φ.etObj (Φ.repObj U))) h (Φ.repToSect U (Φ.repObj U) (C.id _)))

theorem toS_res {U V : OpenSet X} (h : OpenSubset V U) :
    Φ.repToSect V (Φ.repObj U) (resΦ Φ h) =
      rs (sectPresheaf (Φ.etObj (Φ.repObj U))) h (Φ.repToSect U (Φ.repObj U) (C.id _)) :=
  Φ.right_inv _ _ _

theorem Y1 {U V : OpenSet X} (h : OpenSubset V U) (T : C.Obj) (f : C.Hom T (Φ.repObj U)) :
    Φ.repToSect V T (C.comp (resΦ Φ h) f) =
      rs (sectPresheaf (Φ.etObj T)) h (Φ.repToSect U T f) := by
  apply localSection_ext
  intro x hx
  rw [← Φ.nat_T V f (resΦ Φ h) x hx, toS_res]
  show (Φ.etMap f).toFun ((Φ.repToSect U (Φ.repObj U) (C.id _)).toFun x (h x hx)) =
    (Φ.repToSect U T f).toFun x (h x hx)
  rw [Φ.nat_T U f (C.id _) x (h x hx), C.id_comp]

def GpshR : Presheaf X C where
  obj U := Φ.repObj U
  res h := resΦ Φ h
  res_id U := by
    apply toS_inj Φ
    exact (toS_res Φ (sref U)).trans (rs_id _ _ _)
  res_comp {U V W} hVW hUV := by
    apply toS_inj Φ
    show Φ.repToSect W (Φ.repObj U) (resΦ Φ _) =
      Φ.repToSect W (Φ.repObj U) (C.comp (resΦ Φ hVW) (resΦ Φ hUV))
    rw [Y1, toS_res]
    exact (toS_res Φ (strans hVW hUV)).trans (rs_rs _ hUV hVW (strans hVW hUV) _).symm

theorem GpshR_isSheaf : IsSheaf (GpshR Φ) := by
  intro U cov T g hm
  let τ : ∀ i, PO (sectPresheaf (Φ.etObj T)) (cov.sets i) := fun i => Φ.repToSect _ T (g i)
  have hmτ : IsMatchingFamily (sectPresheaf (Φ.etObj T)) cov PUnit (fun i _ => τ i) := by
    intro i j
    funext _
    have := hm i j
    change C.comp (resΦ Φ _) (g i) = C.comp (resΦ Φ _) (g j) at this
    exact (Y1 Φ (sinl _ _) T (g i)).symm.trans
      ((congrArg (Φ.repToSect _ T) this).trans (Y1 Φ (sinr _ _) T (g j)))
  obtain ⟨σ, hσ, huniq⟩ := sect_isSheaf (Φ.etObj T) U cov PUnit _ hmτ
  refine ⟨Φ.sectToRep U T (σ PUnit.unit), fun i => ?_, fun s' hs' => ?_⟩
  · apply toS_inj Φ
    show Φ.repToSect _ T (C.comp (resΦ Φ _) _) = _
    rw [Y1]
    exact (congrArg (rs _ (cov.sub i)) (Φ.right_inv U T _)).trans (congrFun (hσ i) PUnit.unit)
  · have : (fun _ => Φ.repToSect U T s') = σ := huniq _ (fun i => funext fun _ => by
      exact (Y1 Φ (cov.sub i) T s').symm.trans (congrArg (Φ.repToSect _ T) (hs' i)))
    rw [← this]
    exact (Φ.left_inv U T s').symm

def GmapR {Φ Ψ : RepEtObj X C} (ψ : RepEtHom Φ Ψ) : PresheafHom (GpshR Φ) (GpshR Ψ) where
  app U := Ψ.sectToRep U (Φ.repObj U)
    (smap (ψ.app (Φ.repObj U)) (Φ.repToSect U (Φ.repObj U) (C.id _)))
  nat {U V} h := by
    apply toS_inj Ψ
    show Ψ.repToSect V (Φ.repObj U) (C.comp (resΦ Ψ h) _) =
      Ψ.repToSect V (Φ.repObj U) (C.comp _ (resΦ Φ h))
    rw [Y1, Ψ.right_inv]
    apply localSection_ext
    intro x hx
    rw [← Ψ.nat_T V (resΦ Φ h) _ x hx, Ψ.right_inv]
    show (ψ.app (Φ.repObj U)).toFun ((Φ.repToSect U (Φ.repObj U) (C.id _)).toFun x (h x hx)) =
      (Ψ.etMap (resΦ Φ h)).toFun ((ψ.app (Φ.repObj V)).toFun
        ((Φ.repToSect V (Φ.repObj V) (C.id _)).toFun x hx))
    have := congrArg (fun k => EtHom.toFun k ((Φ.repToSect V (Φ.repObj V) (C.id _)).toFun x hx))
      (ψ.nat (resΦ Φ h))
    refine Eq.trans ?_ this.symm
    show _ = (ψ.app (Φ.repObj U)).toFun ((Φ.etMap (resΦ Φ h)).toFun
      ((Φ.repToSect V (Φ.repObj V) (C.id _)).toFun x hx))
    rw [Φ.nat_T V (resΦ Φ h) (C.id _) x hx, C.id_comp, toS_res]
    rfl

theorem toS_app {Ψ : RepEtObj X C} (ψ : RepEtHom Φ Ψ) (U : OpenSet X) :
    Ψ.repToSect U (Φ.repObj U) ((GmapR ψ).app U) =
      smap (ψ.app (Φ.repObj U)) (Φ.repToSect U (Φ.repObj U) (C.id _)) :=
  Ψ.right_inv _ _ _

theorem Y2 {Ψ : RepEtObj X C} (ψ : RepEtHom Φ Ψ) (U : OpenSet X) (T : C.Obj)
    (f : C.Hom T (Φ.repObj U)) :
    Ψ.repToSect U T (C.comp ((GmapR ψ).app U) f) = smap (ψ.app T) (Φ.repToSect U T f) := by
  apply localSection_ext
  intro x hx
  refine (Ψ.nat_T U f ((GmapR ψ).app U) x hx).symm.trans ?_
  refine (congrArg (fun τ : LocalSection (Ψ.etObj (Φ.repObj U)).space (Ψ.etObj (Φ.repObj U)).pi U =>
    (Ψ.etMap f).toFun (τ.toFun x hx)) (toS_app Φ ψ U)).trans ?_
  show (Ψ.etMap f).toFun ((ψ.app (Φ.repObj U)).toFun
    ((Φ.repToSect U (Φ.repObj U) (C.id _)).toFun x hx)) = (ψ.app T).toFun
      ((Φ.repToSect U T f).toFun x hx)
  have := congrArg (fun k => EtHom.toFun k ((Φ.repToSect U (Φ.repObj U) (C.id _)).toFun x hx))
    (ψ.nat f)
  refine this.trans ?_
  show (ψ.app T).toFun ((Φ.etMap f).toFun ((Φ.repToSect U (Φ.repObj U) (C.id _)).toFun x hx)) = _
  rw [Φ.nat_T U f (C.id _) x hx, C.id_comp]

def GR (X : TopSpace) (C : Cat.{0}) : Functor (RepEtCat X C) (ShCat X C) where
  obj Φ := ⟨GpshR Φ, GpshR_isSheaf Φ⟩
  map ψ := GmapR ψ
  map_id Φ := pshHom_ext fun U => toS_inj (Φ : RepEtObj X C)
    ((toS_app (Φ : RepEtObj X C) ((RepEtCat X C).id Φ) U).trans rfl)
  map_comp {Φ₁ Φ₂ Φ₃} ψ φ := pshHom_ext fun U => toS_inj (Φ₃ : RepEtObj X C)
    ((toS_app (Φ₁ : RepEtObj X C) ((RepEtCat X C).comp ψ φ) U).trans
      (((Y2 (Φ₂ : RepEtObj X C) ψ U _ _).trans
        (congrArg (smap (ψ.app _)) (toS_app (Φ₁ : RepEtObj X C) φ U))).symm))

end Part2b



section Part2c

variable {X : TopSpace} {C : Cat.{0}}

theorem sec_rs (P : Presheaf X SetCat) {U V : OpenSet X} (h : OpenSubset V U) (s : PO P U) :
    rs (sectPresheaf (EtSp P)) h (sec P s) = sec P (rs P h s) :=
  localSection_ext fun x hx => by
    show (⟨x, germ P s (h x hx)⟩ : EtC P) = ⟨x, germ P (rs P h s) hx⟩
    rw [germ_res]

theorem resFS (S : Sheaf X C) {U V : OpenSet X} (h : OpenSubset V U) :
    resΦ (FobjR S) h = S.psh.res h := by
  show (cnt _ (homPsh_isSheaf S.isSheaf _)).app V (rs (sectPresheaf (EtSp (homPsh S.psh (S.psh.obj U)))) h
    (sec _ (C.id _))) = _
  rw [sec_rs, cnt_sec]
  exact C.comp_id _

theorem GF_map {S S' : Sheaf X C} (φ : PresheafHom S.psh S'.psh) (U : OpenSet X) :
    (GmapR (FmapR φ)).app U = φ.app U := by
  show (cnt _ (homPsh_isSheaf S'.isSheaf _)).app U (((sectFunctor X).map (EtMap _ _ (postHom φ (S.psh.obj U)))).app U
    (sec _ (C.id _))) = _
  rw [sec_map, cnt_sec]
  exact C.comp_id _

noncomputable def unitHomR (S : Sheaf X C) : PresheafHom S.psh (GpshR (FobjR S)) where
  app U := C.id _
  nat h := by
    show C.comp (resΦ (FobjR S) h) (C.id _) = C.comp (C.id _) (S.psh.res h)
    rw [resFS]
    exact (C.comp_id _).trans (C.id_comp _).symm

noncomputable def unitInvR (S : Sheaf X C) : PresheafHom (GpshR (FobjR S)) S.psh where
  app U := C.id _
  nat h := by
    show C.comp (S.psh.res h) (C.id _) = C.comp (C.id _) (resΦ (FobjR S) h)
    rw [resFS]
    exact (C.comp_id _).trans (C.id_comp _).symm

variable (Φ : RepEtObj X C)

def toSHom (T : C.Obj) : PresheafHom (homPsh (GpshR Φ) T) (sectPresheaf (Φ.etObj T)) where
  app U f := Φ.repToSect U T f
  nat h := funext fun f => (Y1 Φ h T f).symm

def ofSHom (T : C.Obj) : PresheafHom (sectPresheaf (Φ.etObj T)) (homPsh (GpshR Φ) T) where
  app U τ := Φ.sectToRep U T τ
  nat {U V} h := funext fun τ => by
    apply toS_inj Φ
    show Φ.repToSect V T (C.comp (resΦ Φ h) (Φ.sectToRep U T τ)) =
      Φ.repToSect V T (Φ.sectToRep V T (rs _ h τ))
    rw [Y1]
    exact (congrArg (rs _ h) (Φ.right_inv U T τ)).trans (Φ.right_inv V T _).symm

noncomputable def homApp (T : C.Obj) : EtHom (EtSp (homPsh (GpshR Φ) T)) (Φ.etObj T) :=
  (EtCat X).comp (unitFrom (Φ.etObj T)) (EtMap _ _ (toSHom Φ T))

noncomputable def invApp (T : C.Obj) : EtHom (Φ.etObj T) (EtSp (homPsh (GpshR Φ) T)) :=
  (EtCat X).comp (EtMap _ _ (ofSHom Φ T)) (unitTo (Φ.etObj T))

theorem hi1 (T : C.Obj) (e : (Φ.etObj T).space.Carrier) :
    (homApp Φ T).toFun ((invApp Φ T).toFun e) = e := by
  show ((Φ.repToSect _ T (Φ.sectToRep _ T (lhS (Φ.etObj T) e)))).toFun _ _ = e
  rw [Φ.right_inv]
  exact lhE _ e

theorem hi2 (T : C.Obj) (p : EtC (homPsh (GpshR Φ) T)) :
    (invApp Φ T).toFun ((homApp Φ T).toFun p) = p := by
  obtain ⟨x, gm⟩ := p
  obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
  let E := Φ.etObj T
  let e := (Φ.repToSect U T f).toFun x hx
  have hpe : E.pi e = x := (Φ.repToSect U T f).is_sect x hx
  have hV : U.mem (E.pi e) := by rw [hpe]; exact hx
  have hag : germ (sectPresheaf E) (lhS E e) (lhX E e) =
      germ (sectPresheaf E) (Φ.repToSect U T f) hV := by
    apply sect_agree
    rw [lhE]
    exact (sec_congr (Φ.repToSect U T f) hpe hV hx).symm
  have h2 : germ (homPsh (GpshR Φ) T) f hV =
      germ (homPsh (GpshR Φ) T) (Φ.sectToRep _ T (lhS E e)) (lhX E e) := by
    have := congrArg (gmap _ _ (ofSHom Φ T) _) hag
    refine Eq.trans ?_ this.symm
    show _ = germ (homPsh (GpshR Φ) T) (Φ.sectToRep U T (Φ.repToSect U T f)) hV
    exact congrArg (fun k => germ (homPsh (GpshR Φ) T) k hV) (Φ.left_inv U T f).symm
  exact sig_eq (homPsh (GpshR Φ) T) f (e := ⟨E.pi e, germ (homPsh (GpshR Φ) T)
    (Φ.sectToRep _ T (lhS E e)) (lhX E e)⟩) hpe hV h2 hx

noncomputable def homR : RepEtHom (FobjR ⟨GpshR Φ, GpshR_isSheaf Φ⟩) Φ where
  app T := homApp Φ T
  nat {T₁ T₂} g := by
    apply etHom_ext
    rintro ⟨x, gm⟩
    obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
    exact Φ.nat_T U g f x hx

theorem homR_pt {T₁ T₂ : C.Obj} (g : C.Hom T₂ T₁) (p : EtC (homPsh (GpshR Φ) T₁)) :
    (Φ.etMap g).toFun ((homApp Φ T₁).toFun p) =
      (homApp Φ T₂).toFun (((FobjR ⟨GpshR Φ, GpshR_isSheaf Φ⟩).etMap g).toFun p) :=
  congrArg (fun k : EtHom (EtSp (homPsh (GpshR Φ) T₁)) (Φ.etObj T₂) => k.toFun p)
    ((homR Φ).nat g)

noncomputable def invR : RepEtHom Φ (FobjR ⟨GpshR Φ, GpshR_isSheaf Φ⟩) where
  app T := invApp Φ T
  nat {T₁ T₂} g := by
    apply etHom_ext
    intro e
    show ((FobjR ⟨GpshR Φ, GpshR_isSheaf Φ⟩).etMap g).toFun ((invApp Φ T₁).toFun e) =
      (invApp Φ T₂).toFun ((Φ.etMap g).toFun e)
    have h1 := hi2 Φ T₂ (((FobjR ⟨GpshR Φ, GpshR_isSheaf Φ⟩).etMap g).toFun
      ((invApp Φ T₁).toFun e))
    have h2 := homR_pt Φ g ((invApp Φ T₁).toFun e)
    rw [hi1] at h2
    rw [h2]
    exact h1.symm

theorem counit_nat_pt {Φ Ψ : RepEtObj X C} (ψ : RepEtHom Φ Ψ) (T : C.Obj)
    (p : EtC (homPsh (GpshR Φ) T)) :
    (homApp Ψ T).toFun ((EtMap _ _ (postHom (GmapR ψ) T)).toFun p) =
      (ψ.app T).toFun ((homApp Φ T).toFun p) := by
  obtain ⟨x, gm⟩ := p
  obtain ⟨U, f, hx, rfl⟩ := germ_surj _ gm
  show (Ψ.repToSect U T (C.comp ((GmapR ψ).app U) f)).toFun x hx =
    (ψ.app T).toFun ((Φ.repToSect U T f).toFun x hx)
  exact congrArg (fun τ : LocalSection (Ψ.etObj T).space (Ψ.etObj T).pi U => τ.toFun x hx)
    (Y2 Φ ψ U T f)

theorem counitInv_nat_pt {Φ Ψ : RepEtObj X C} (ψ : RepEtHom Φ Ψ) (T : C.Obj)
    (e : (Φ.etObj T).space.Carrier) :
    (invApp Ψ T).toFun ((ψ.app T).toFun e) =
      (EtMap _ _ (postHom (GmapR ψ) T)).toFun ((invApp Φ T).toFun e) := by
  have h2 := counit_nat_pt ψ T ((invApp Φ T).toFun e)
  rw [hi1] at h2
  rw [← h2]
  exact hi2 Ψ T _

theorem unitR_nat (S S' : Sheaf X C) (φ : PresheafHom S.psh S'.psh) :
    (PshCat X C).comp (unitHomR S') φ = (PshCat X C).comp (GmapR (FmapR φ)) (unitHomR S) :=
  pshHom_ext fun U => by
    show C.comp (C.id _) (φ.app U) = C.comp ((GmapR (FmapR φ)).app U) (C.id _)
    rw [GF_map]
    exact (C.id_comp _).trans (C.comp_id _).symm

theorem unitInvR_nat (S S' : Sheaf X C) (φ : PresheafHom S.psh S'.psh) :
    (PshCat X C).comp (unitInvR S') (GmapR (FmapR φ)) = (PshCat X C).comp φ (unitInvR S) :=
  pshHom_ext fun U => by
    show C.comp (C.id _) ((GmapR (FmapR φ)).app U) = C.comp (φ.app U) (C.id _)
    rw [GF_map]
    exact (C.id_comp _).trans (C.comp_id _).symm

noncomputable def isEquivFR (X : TopSpace) (C : Cat.{0}) : IsEquiv (FR X C) where
  invFun := GR X C
  unitIso :=
    { hom := { app := fun S => unitHomR S
               nat := fun {S S'} φ => unitR_nat S S' φ }
      inv := { app := fun S => unitInvR S
               nat := fun {S S'} φ => unitInvR_nat S S' φ }
      hom_inv := fun S => pshHom_ext fun U => C.id_comp _
      inv_hom := fun S => pshHom_ext fun U => C.id_comp _ }
  counitIso :=
    { hom := { app := fun Φ => homR Φ
               nat := fun {Φ Ψ} ψ => repEtHom_ext fun T => etHom_ext fun p =>
                 counit_nat_pt ψ T p }
      inv := { app := fun Φ => invR Φ
               nat := fun {Φ Ψ} ψ => repEtHom_ext fun T => etHom_ext fun e =>
                 counitInv_nat_pt ψ T e }
      hom_inv := fun Φ => repEtHom_ext fun T => etHom_ext fun p => hi2 Φ T p
      inv_hom := fun Φ => repEtHom_ext fun T => etHom_ext fun e => hi1 Φ T e }

theorem part2 (X : TopSpace) (C : Cat.{0}) :
    ∃ F : Functor (ShCat X C) (RepEtCat X C),
      Nonempty (IsEquiv F) ∧
      ∀ (S : Sheaf X C) (U : OpenSet X), (F.obj S).repObj U = S.psh.obj U :=
  ⟨FR X C, ⟨isEquivFR X C⟩, fun _ _ => rfl⟩

end Part2c

end OMA.P317101

theorem OMA.solution : type_of% @OMA.S_mo_317101.main :=
  ⟨OMA.P317101.part1, OMA.P317101.part2, OMA.P317101.part3, OMA.P317101.part4⟩
