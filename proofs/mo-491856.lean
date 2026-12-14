import OMAStatements.S_mo_491856
import Mathlib.Tactic

open OMA.S_mo_491856

namespace OMA.P_mo_491856

variable (M : ModelCategory)

lemma cof_test {A B : M.Obj} (f : M.Hom A B)
    (h : ∀ {X Y : M.Obj} (p : M.Hom X Y), M.Fib p → M.W p → HasLLP M.toCat f p) :
    M.Cof f := by
  obtain ⟨Z,i,p,e,hi,hp,hw⟩ := M.factor_cof_trivFib f
  obtain ⟨r,hr,hr'⟩ := h p hp hw i (M.id B) (by rw [e, M.id_comp])
  exact M.cof_retract ⟨M.id A,M.id A,r,p,M.id_comp _,hr',by rw [M.comp_id,hr],by rw [M.comp_id,e]⟩ hi

lemma fib_test {A B : M.Obj} (f : M.Hom A B)
    (h : ∀ {X Y : M.Obj} (i : M.Hom X Y), M.Cof i → M.W i → HasLLP M.toCat i f) :
    M.Fib f := by
  obtain ⟨Z,i,p,e,hi,hw,hp⟩ := M.factor_trivCof_fib f
  obtain ⟨r,hr,hr'⟩ := h i hi hw (M.id A) p (by rw [M.comp_id,e])
  exact M.fib_retract ⟨i,r,M.id B,M.id B,hr,M.id_comp _,by rw [e,M.id_comp],by rw [hr',M.id_comp]⟩ hp

lemma middle {X Y : BifibrantObj M} {Z : M.Obj} {i : M.Hom X.1 Z} {p : M.Hom Z Y.1}
    (hi : M.Cof i) (hp : M.Fib p) : IsCofibrant M Z ∧ IsFibrant M Z := by
  constructor
  · unfold IsCofibrant
    rw [← M.initHom_uniq (M.comp i (M.initHom X.1))]
    exact M.cof_comp X.2.1 hi
  · unfold IsFibrant
    rw [← M.termHom_uniq (M.comp (M.termHom Y.1) p)]
    exact M.fib_comp hp Y.2.2

lemma cop_cof (X : BifibrantObj M) : M.Cof (M.inl (X := X.1) (Y := X.1)) ∧ M.Cof (M.inr (X := X.1) (Y := X.1)) := by
  constructor
  · apply cof_test M
    intro E B p hp hw u v huv
    obtain ⟨r,_,hr⟩ := M.lift_cof_trivFib X.2.1 hp hw (M.initHom E) (M.comp v M.inr) (by apply (M.initHom_uniq _).trans (M.initHom_uniq _).symm)
    refine ⟨M.coprodDesc u r,M.coprodDesc_inl _ _,?_⟩
    rw [M.coprodDesc_uniq (M.comp p (M.coprodDesc u r)), M.coprodDesc_uniq v]
    simp only [M.comp_assoc,M.coprodDesc_inl,M.coprodDesc_inr,huv,hr]
  · apply cof_test M
    intro E B p hp hw u v huv
    obtain ⟨r,_,hr⟩ := M.lift_cof_trivFib X.2.1 hp hw (M.initHom E) (M.comp v M.inl) (by apply (M.initHom_uniq _).trans (M.initHom_uniq _).symm)
    refine ⟨M.coprodDesc r u,M.coprodDesc_inr _ _,?_⟩
    rw [M.coprodDesc_uniq (M.comp p (M.coprodDesc r u)), M.coprodDesc_uniq v]
    simp only [M.comp_assoc,M.coprodDesc_inl,M.coprodDesc_inr,huv,hr]

lemma prod_fib (X : BifibrantObj M) : M.Fib (M.fst (X := X.1) (Y := X.1)) ∧ M.Fib (M.snd (X := X.1) (Y := X.1)) := by
  constructor
  · apply fib_test M
    intro A B i hi hw u v huv
    obtain ⟨r,hr,_⟩ := M.lift_trivCof_fib hi hw X.2.2 (M.comp M.snd u) (M.termHom B) (by apply (M.termHom_uniq _).trans (M.termHom_uniq _).symm)
    refine ⟨M.prodLift v r,?_,M.fst_prodLift _ _⟩
    rw [M.prodLift_uniq (M.comp (M.prodLift v r) i), M.prodLift_uniq u]
    simp only [← M.comp_assoc,M.fst_prodLift,M.snd_prodLift,← huv,hr]
  · apply fib_test M
    intro A B i hi hw u v huv
    obtain ⟨r,hr,_⟩ := M.lift_trivCof_fib hi hw X.2.2 (M.comp M.fst u) (M.termHom B) (by apply (M.termHom_uniq _).trans (M.termHom_uniq _).symm)
    refine ⟨M.prodLift r v,?_,M.snd_prodLift _ _⟩
    rw [M.prodLift_uniq (M.comp (M.prodLift r v) i), M.prodLift_uniq u]
    simp only [← M.comp_assoc,M.fst_prodLift,M.snd_prodLift,← huv,hr]

lemma bf : IsBifibrantCat (bifibrantSubcat M) (fun f => M.W f) (fun f => M.Cof f) (fun f => M.Fib f) := by
  refine ⟨fun X => M.w_id X.1,fun h k => M.w_comp h k,fun h k => M.w_of_comp_left h k,fun h k => M.w_of_comp_right h k,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A B X Y f g h hg
    obtain ⟨i,r,j,s,h1,h2,h3,h4⟩ := h
    exact M.w_retract ⟨i,r,j,s,h1,h2,h3,h4⟩ hg
  · exact fun hi hw hp => M.lift_trivCof_fib hi hw hp
  · intro X Y f
    obtain ⟨Z,i,p,e,hi,hp,hw⟩ := M.factor_cof_trivFib f
    exact ⟨⟨Z,middle M (X := X) (Y := Y) hi hp⟩,i,p,e,hi,hp,hw⟩
  · intro X Y f
    obtain ⟨Z,i,p,e,hi,hw,hp⟩ := M.factor_trivCof_fib f
    exact ⟨⟨Z,middle M (X := X) (Y := Y) hi hp⟩,i,p,e,hi,hw,hp⟩
  · intro X Y p hp hw
    obtain ⟨s,_,hs⟩ := M.lift_cof_trivFib Y.2.1 hp hw (M.initHom X.1) (M.id Y.1) (by apply (M.initHom_uniq _).trans (M.initHom_uniq _).symm)
    exact ⟨s,hs⟩
  · intro X Y i hi hw
    obtain ⟨r,hr,_⟩ := M.lift_trivCof_fib hi hw X.2.2 (M.id X.1) (M.termHom Y.1) (by apply (M.termHom_uniq _).trans (M.termHom_uniq _).symm)
    exact ⟨r,hr⟩
  · intro X
    change BifibrantObj M at X
    obtain ⟨Z,i,p,e,hi,hp,hw⟩ := M.factor_cof_trivFib (M.coprodDesc (M.id X.1) (M.id X.1))
    have h0 : M.comp p (M.comp i M.inl) = M.id X.1 := by rw [← M.comp_assoc,e,M.coprodDesc_inl]
    have h1 : M.comp p (M.comp i M.inr) = M.id X.1 := by rw [← M.comp_assoc,e,M.coprodDesc_inr]
    have hc0 := M.cof_comp (cop_cof M X).1 hi
    have hc1 := M.cof_comp (cop_cof M X).2 hi
    refine ⟨⟨⟨Z,middle M (X := X) (Y := X) hc0 hp⟩,M.comp i M.inl,M.comp i M.inr,p,h0,h1,hc0,M.w_of_comp_left hw (by rw [h0]; exact M.w_id _),hc1,M.w_of_comp_left hw (by rw [h1]; exact M.w_id _),hp,hw,?_⟩⟩
    intro E B q hq hqw u0 u1 v hu0 hu1
    change BifibrantObj M at E B
    change M.Hom E.1 B.1 at q
    change M.Hom X.1 E.1 at u0 u1
    change M.Hom Z B.1 at v
    change M.comp q u0 = M.comp v (M.comp i M.inl) at hu0
    change M.comp q u1 = M.comp v (M.comp i M.inr) at hu1
    have hh : M.comp q (M.coprodDesc u0 u1) = M.comp v i := by
      rw [M.coprodDesc_uniq (M.comp q (M.coprodDesc u0 u1)),M.coprodDesc_uniq (M.comp v i)]
      simp only [M.comp_assoc,M.coprodDesc_inl,M.coprodDesc_inr]
      exact congrArg₂ M.coprodDesc hu0 hu1
    obtain ⟨h,he,hv⟩ := M.lift_cof_trivFib hi hq hqw (M.coprodDesc u0 u1) v hh
    exact ⟨h,by change M.comp h (M.comp i M.inl) = u0; rw [← M.comp_assoc,he,M.coprodDesc_inl],by change M.comp h (M.comp i M.inr) = u1; rw [← M.comp_assoc,he,M.coprodDesc_inr],hv⟩
  · intro Y
    change BifibrantObj M at Y
    obtain ⟨Z,i,p,e,hi,hw,hp⟩ := M.factor_trivCof_fib (M.prodLift (M.id Y.1) (M.id Y.1))
    have h0 : M.comp (M.comp M.fst p) i = M.id Y.1 := by rw [M.comp_assoc,e,M.fst_prodLift]
    have h1 : M.comp (M.comp M.snd p) i = M.id Y.1 := by rw [M.comp_assoc,e,M.snd_prodLift]
    have hf0 := M.fib_comp hp (prod_fib M Y).1
    have hf1 := M.fib_comp hp (prod_fib M Y).2
    refine ⟨⟨⟨Z,middle M (X := Y) (Y := Y) hi hf0⟩,i,M.comp M.fst p,M.comp M.snd p,h0,h1,hi,hw,hf0,M.w_of_comp_right hw (by rw [h0]; exact M.w_id _),hf1,M.w_of_comp_right hw (by rw [h1]; exact M.w_id _),?_⟩⟩
    intro A B j hj hjw u v0 v1 hu0 hu1
    change BifibrantObj M at A B
    change M.Hom A.1 B.1 at j
    change M.Hom A.1 Z at u
    change M.Hom B.1 Y.1 at v0 v1
    change M.comp (M.comp M.fst p) u = M.comp v0 j at hu0
    change M.comp (M.comp M.snd p) u = M.comp v1 j at hu1
    have hh : M.comp p u = M.comp (M.prodLift v0 v1) j := by
      rw [M.prodLift_uniq (M.comp p u),M.prodLift_uniq (M.comp (M.prodLift v0 v1) j)]
      simp only [← M.comp_assoc,M.fst_prodLift,M.snd_prodLift]
      exact congrArg₂ M.prodLift hu0 hu1
    obtain ⟨h,he,hv⟩ := M.lift_trivCof_fib hj hjw hp u (M.prodLift v0 v1) hh
    exact ⟨h,he,by change M.comp (M.comp M.fst p) h = v0; rw [M.comp_assoc,hv,M.fst_prodLift],by change M.comp (M.comp M.snd p) h = v1; rw [M.comp_assoc,hv,M.snd_prodLift]⟩

variable {C : Cat} {W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}


lemma lr (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} {f g : C.Hom X Y} : LeftHomotopy C W Cof Fib f g → RightHomotopy C W Cof Fib f g := by
  rintro ⟨I,h,h0,h1⟩
  obtain ⟨P⟩ := B.has_path Y
  obtain ⟨k,_,k0,k1⟩ := P.joint_rlp I.i0 I.i0_cof I.i0_w (C.comp P.s f) (C.comp f I.p) h
    (by rw [← C.comp_assoc,P.d0_s,C.id_comp,C.comp_assoc,I.p_i0,C.comp_id])
    (by rw [← C.comp_assoc,P.d1_s,C.id_comp,h0])
  exact ⟨P,C.comp k I.i1,by rw [← C.comp_assoc,k0,C.comp_assoc,I.p_i1,C.comp_id],by rw [← C.comp_assoc,k1,h1]⟩

lemma rl (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} {f g : C.Hom X Y} : RightHomotopy C W Cof Fib f g → LeftHomotopy C W Cof Fib f g := by
  rintro ⟨P,k,k0,k1⟩
  obtain ⟨I⟩ := B.has_cyl X
  obtain ⟨h,h0,h1,_⟩ := I.joint_llp P.d0 P.d0_fib P.d0_w (C.comp P.s f) k (C.comp f I.p)
    (by rw [← C.comp_assoc,P.d0_s,C.id_comp,C.comp_assoc,I.p_i0,C.comp_id])
    (by rw [k0,C.comp_assoc,I.p_i1,C.comp_id])
  exact ⟨I,C.comp P.d1 h,by rw [C.comp_assoc,h0,← C.comp_assoc,P.d1_s,C.id_comp],by rw [C.comp_assoc,h1,k1]⟩

lemma lrefl (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} (f : C.Hom X Y) : LeftHomotopy C W Cof Fib f f := by
  obtain ⟨I⟩ := B.has_cyl X
  exact ⟨I,C.comp f I.p,by rw [C.comp_assoc,I.p_i0,C.comp_id],by rw [C.comp_assoc,I.p_i1,C.comp_id]⟩

lemma lsymm {X Y : C.Obj} {f g : C.Hom X Y} : LeftHomotopy C W Cof Fib f g → LeftHomotopy C W Cof Fib g f := by
  rintro ⟨I,h,a,b⟩
  exact ⟨{I with i0 := I.i1, i1 := I.i0, p_i0 := I.p_i1, p_i1 := I.p_i0, i0_cof := I.i1_cof, i0_w := I.i1_w, i1_cof := I.i0_cof, i1_w := I.i0_w, joint_llp := fun q hq hw u0 u1 v h0 h1 => by obtain ⟨k,a,b,c⟩ := I.joint_llp q hq hw u1 u0 v h1 h0; exact ⟨k,b,a,c⟩},h,b,a⟩

lemma ltrans (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} {f g h : C.Hom X Y} (a : LeftHomotopy C W Cof Fib f g) (b : LeftHomotopy C W Cof Fib g h) : LeftHomotopy C W Cof Fib f h := by
  obtain ⟨P,k,k0,k1⟩ := lr B a
  obtain ⟨I,j,j0,j1⟩ := b
  obtain ⟨u,_,u0,u1⟩ := P.joint_rlp I.i0 I.i0_cof I.i0_w k (C.comp f I.p) j
    (by rw [k0,C.comp_assoc,I.p_i0,C.comp_id]) (by rw [k1,j0])
  exact rl B ⟨P,C.comp u I.i1,by rw [← C.comp_assoc,u0,C.comp_assoc,I.p_i1,C.comp_id],by rw [← C.comp_assoc,u1,j1]⟩

lemma post {X Y Z : C.Obj} {f g : C.Hom X Y} (k : C.Hom Y Z) : LeftHomotopy C W Cof Fib f g → LeftHomotopy C W Cof Fib (C.comp k f) (C.comp k g) := by
  rintro ⟨I,h,h0,h1⟩
  exact ⟨I,C.comp k h,by rw [C.comp_assoc,h0],by rw [C.comp_assoc,h1]⟩

lemma pre (B : IsBifibrantCat C W Cof Fib) {X Y Z : C.Obj} {f g : C.Hom Y Z} (k : C.Hom X Y) (a : LeftHomotopy C W Cof Fib f g) : LeftHomotopy C W Cof Fib (C.comp f k) (C.comp g k) := by
  obtain ⟨P,h,h0,h1⟩ := lr B a
  exact rl B ⟨P,C.comp h k,by rw [← C.comp_assoc,h0],by rw [← C.comp_assoc,h1]⟩

lemma w_hom (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} {f g : C.Hom X Y} (a : LeftHomotopy C W Cof Fib f g) (hf : W f) : W g := by
  obtain ⟨I,h,h0,h1⟩ := a
  rw [← h1]
  exact B.w_comp I.i1_w (B.w_of_comp_right I.i0_w (by rwa [h0]))

lemma eqv (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} : Equivalence (@LeftHomotopy C W Cof Fib X Y) :=
  ⟨lrefl B,lsymm,ltrans B⟩

lemma qexact (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} {f g : C.Hom X Y}
    (e : Quot.mk (@LeftHomotopy C W Cof Fib X Y) f = Quot.mk _ g) : LeftHomotopy C W Cof Fib f g :=
  @Quotient.exact _ ⟨_,eqv B⟩ _ _ e

def QS (B : IsBifibrantCat C W Cof Fib) : QuotientCatStruct C W Cof Fib where
  comp g f := Quot.liftOn g (fun g => Quot.liftOn f (fun f => Quot.mk _ (C.comp g f)) (fun _ _ h => Quot.sound (post g h)))
    (fun a b h => by induction f using Quot.ind with | mk f => exact Quot.sound (pre B f h))
  comp_mk _ _ := rfl
  id_comp f := by induction f using Quot.ind with | mk f => exact congrArg (Quot.mk _) (C.id_comp f)
  comp_id f := by induction f using Quot.ind with | mk f => exact congrArg (Quot.mk _) (C.comp_id f)
  comp_assoc h g f := by
    induction h using Quot.ind with | mk h =>
      induction g using Quot.ind with | mk g =>
        induction f using Quot.ind with | mk f => exact congrArg (Quot.mk _) (C.comp_assoc h g f)

lemma inv_w (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} (f : C.Hom X Y) (hf : W f) :
    IsIso (QS B).toCat ((QS B).quotientFunctor.map f) := by
  obtain ⟨Z,i,p,e,hi,hw,hp⟩ := B.factor_trivCof_fib f
  have hpw := B.w_of_comp_right hw (by rwa [e])
  obtain ⟨s,hs⟩ := B.cofibrant_section p hp hpw
  obtain ⟨r,hr⟩ := B.fibrant_retraction i hi hw
  obtain ⟨I⟩ := B.has_cyl Z
  obtain ⟨h,h0,h1,_⟩ := I.joint_llp p hp hpw (C.comp s p) (C.id Z) (C.comp p I.p)
    (by rw [← C.comp_assoc,hs,C.id_comp,C.comp_assoc,I.p_i0,C.comp_id])
    (by rw [C.comp_id,C.comp_assoc,I.p_i1,C.comp_id])
  have hsp : LeftHomotopy C W Cof Fib (C.comp s p) (C.id Z) := ⟨I,h,h0,h1⟩
  obtain ⟨P⟩ := B.has_path Z
  obtain ⟨k,_,k0,k1⟩ := P.joint_rlp i hi hw (C.comp P.s i) (C.comp i r) (C.id Z)
    (by rw [← C.comp_assoc,P.d0_s,C.id_comp,C.comp_assoc,hr,C.comp_id])
    (by rw [← C.comp_assoc,P.d1_s,C.id_comp])
  have hir : LeftHomotopy C W Cof Fib (C.comp i r) (C.id Z) := rl B ⟨P,k,k0,k1⟩
  refine ⟨Quot.mk _ (C.comp r s),?_,?_⟩
  · change Quot.mk _ (C.comp (C.comp r s) f) = Quot.mk _ (C.id X)
    rw [← e,C.comp_assoc,← C.comp_assoc s p]
    exact Quot.sound (by have t := post r (pre B i hsp); rwa [C.id_comp,hr] at t)
  · change Quot.mk _ (C.comp f (C.comp r s)) = Quot.mk _ (C.id Y)
    rw [← e,C.comp_assoc,← C.comp_assoc i r]
    exact Quot.sound (by have t := post p (pre B s hir); rwa [C.id_comp,hs] at t)

lemma iso_w (B : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} (f : C.Hom X Y)
    (hf : IsIso (QS B).toCat ((QS B).quotientFunctor.map f)) : W f := by
  obtain ⟨q,hq,hq'⟩ := hf
  induction q using Quot.ind with | mk g =>
    change C.Hom Y X at g
    have a : LeftHomotopy C W Cof Fib (C.comp g f) (C.id X) := qexact B hq
    have b : LeftHomotopy C W Cof Fib (C.comp f g) (C.id Y) := qexact B hq'
    obtain ⟨Z,i,p,e,hi,hw,hp⟩ := B.factor_trivCof_fib f
    have c : LeftHomotopy C W Cof Fib (C.comp p (C.comp i g)) (C.id Y) := by rwa [← C.comp_assoc,e]
    obtain ⟨I,h,h0,h1⟩ := c
    obtain ⟨k,k0,k1⟩ := B.lift_trivCof_fib I.i0_cof I.i0_w hp (C.comp i g) h h0.symm
    let s := C.comp k I.i1
    have hs : C.comp p s = C.id Y := by dsimp [s]; rw [← C.comp_assoc,k1,h1]
    have d : LeftHomotopy C W Cof Fib (C.comp i g) s := ⟨I,k,k0,rfl⟩
    have wgf : W (C.comp g f) := w_hom B (lsymm a) (B.w_id _)
    have wi : W (C.comp (C.comp i g) p) := by
      have w1 := B.w_comp wgf hw
      have w2 : W (C.comp (C.comp (C.comp i g) p) i) := by rw [C.comp_assoc,C.comp_assoc,e]; exact w1
      exact B.w_of_comp_right hw w2
    have wsp : W (C.comp s p) := w_hom B (pre B p d) wi
    have wp : W p := B.w_retract ⟨C.id Z,C.id Z,s,p,C.id_comp _,hs, C.comp_id _,by rw [C.comp_id,← C.comp_assoc,hs,C.id_comp]⟩ wsp
    rw [← e]
    exact B.w_comp hw wp

lemma map_hom {D : Cat} (F : OMA.S_mo_491856.Functor C D) (hF : Inverts C W F) {X Y : C.Obj} {f g : C.Hom X Y} (a : LeftHomotopy C W Cof Fib f g) : F.map f = F.map g := by
  obtain ⟨I,h,h0,h1⟩ := a
  obtain ⟨k,hk,_⟩ := hF I.p I.p_w
  have eq : F.map I.i0 = F.map I.i1 := by
    have e0 : D.comp (F.map I.p) (F.map I.i0) = D.id (F.obj X) := by rw [← F.map_comp,I.p_i0,F.map_id]
    have e1 : D.comp (F.map I.p) (F.map I.i1) = D.id (F.obj X) := by rw [← F.map_comp,I.p_i1,F.map_id]
    have q := congrArg (D.comp k) (e0.trans e1.symm)
    rw [← D.comp_assoc,← D.comp_assoc,hk,D.id_comp,D.id_comp] at q
    exact q
  rw [← h0,← h1,F.map_comp,F.map_comp,eq]

def Fbar (B : IsBifibrantCat C W Cof Fib) {D : Cat} (F : OMA.S_mo_491856.Functor C D) (hF : Inverts C W F) : OMA.S_mo_491856.Functor (QS B).toCat D where
  obj := F.obj
  map f := Quot.liftOn f (fun g => F.map g) (fun _ _ => map_hom F hF)
  map_id := F.map_id
  map_comp g f := by
    induction g using Quot.ind with | mk g =>
      induction f using Quot.ind with | mk f => exact F.map_comp g f

lemma functor_eq {D E : Cat} (F G : OMA.S_mo_491856.Functor D E) (h : F.obj = G.obj)
    (hm : HEq (@F.map) (@G.map)) : F = G := by
  cases F
  cases G
  cases h
  cases hm
  rfl

lemma comp_inj (B : IsBifibrantCat C W Cof Fib) {D : Cat}
    (G H : OMA.S_mo_491856.Functor (QS B).toCat D)
    (hh : G.comp (QS B).quotientFunctor = H.comp (QS B).quotientFunctor) : G = H := by
  cases G with
  | mk go gm gi gc =>
    cases H with
    | mk ho hm hi hc =>
      have hobj : go = ho := congrArg (fun T : OMA.S_mo_491856.Functor C D => T.obj) hh
      subst ho
      unfold OMA.S_mo_491856.Functor.comp at hh
      injection hh with _ hmap
      have q : @gm = @hm := by
        funext X Y f
        induction f using Quot.ind with | mk f =>
          exact congrFun (congrFun (congrFun hmap X) Y) f
      cases q
      rfl

lemma loc (B : IsBifibrantCat C W Cof Fib) : OMA.S_mo_491856.IsLocalization C W (QS B).toCat (QS B).quotientFunctor := by
  refine ⟨inv_w B,?_⟩
  intro D F hF
  have hf : (Fbar B F hF).comp (QS B).quotientFunctor = F := by
    cases F
    rfl
  exact ⟨Fbar B F hF,hf,fun G hG => comp_inj B G _ (hG.trans hf.symm)⟩

end OMA.P_mo_491856

open OMA.P_mo_491856

theorem OMA.solution : type_of% @OMA.S_mo_491856.main := by
  refine ⟨bf,?_⟩
  intro C W Cof Fib B
  refine ⟨?_,⟨QS B,fun f => ⟨inv_w B f,iso_w B f⟩,loc B⟩⟩
  intro X Y
  refine ⟨eqv B,⟨?_,?_,?_⟩,fun _ _ => ⟨lr B,rl B⟩⟩
  · intro f
    exact lr B (lrefl B f)
  · intro f g h
    exact lr B (lsymm (rl B h))
  · intro f g h a b
    exact lr B (ltrans B (rl B a) (rl B b))
