import OMAStatements.S_mo_298419
namespace MO298419Proof
open OMA.S_mo_298419
abbrev cD:=CompDecompSMC
abbrev sA:=SemiAddSymMonCat
abbrev sF:=SymMonFun
abbrev sI {B C:SymMonCat} (F G:sF B C):=SymMonIso F G
abbrev kI:=CatIso
abbrev tS {B C:SymMonCat} (F:sF B C):=F.tensorIso
abbrev uS {B C:SymMonCat} (F:sF B C):=F.unitIso
abbrev eQ:=@Fin.elim0
abbrev fZ {n:Nat} {a b:Fin n} (h:a.1=b.1):=Fin.ext h
abbrev nC:=natToColor
abbrev rO (B:cD):=B.restrictObj
abbrev pT (B:cD):=B.pi0Obj_tensor
abbrev rT (B:cD):=B.restrictTensorIso
abbrev rU (B:cD):=B.restrictUnitIso
abbrev rC (B:cD):=B.restrictCompIso
abbrev rZ (B:cD):=B.restrictTrueIso
abbrev bS (B:cD):=B.toSmallCat
abbrev bZ (B:cD):=B.toSymMonCat
abbrev bF (B:cD):=B.pi0Mor_restrictTensor
abbrev sZ (B:cD):=B.srcMap_restrictTensor
abbrev bA (B:cD) {W X Y Z:B.Obj} (f:B.Hom Y Z) (g:B.Hom X Y) (h:B.Hom W X):=B.comp_assoc f g h
abbrev bI (B:cD) {X Y:B.Obj} (f:B.Hom X Y):=B.id_comp f
abbrev bJ (B:cD) {X Y:B.Obj} (f:B.Hom X Y):=B.comp_id f
abbrev bK (B:cD) {X Y Z U V W:B.Obj} (f:B.Hom Y Z) (g:B.Hom X Y) (h:B.Hom V W) (k:B.Hom U V):=B.tensor_comp f g h k
abbrev bY (B:cD) (X Y:B.Obj):=B.tensor_id X Y
abbrev bE (B:cD):=B.leftUnitor
abbrev cO (C:sA):=C.tensorObj
abbrev cU (C:sA):=C.unitObj
abbrev cS (C:sA):=C.toSmallCat
abbrev cM (C:sA):=C.toSymMonCat
abbrev cA (C:sA) {W X Y Z:C.Obj} (f:C.Hom Y Z) (g:C.Hom X Y) (h:C.Hom W X):=C.comp_assoc f g h
abbrev iC (C:sA) {X Y:C.Obj} (f:C.Hom X Y):=C.id_comp f
abbrev cI (C:sA) {X Y:C.Obj} (f:C.Hom X Y):=C.comp_id f
abbrev tC (C:sA) {X Y Z U V W:C.Obj} (f:C.Hom Y Z) (g:C.Hom X Y) (h:C.Hom V W) (k:C.Hom U V):=C.tensor_comp f g h k
abbrev aI (C:sA):=C.assocIso
abbrev lU (C:sA):=C.leftUnitor
abbrev rN (C:sA):=C.rightUnitor
abbrev cW (C:sA):=C.braiding
abbrev tI (C:sA) (X Y:C.Obj):=C.tensor_id X Y
abbrev lN (C:sA) {X Y:C.Obj} (f:C.Hom X Y):=C.leftUnitor_nat f
abbrev rK (C:sA) {X Y:C.Obj} (f:C.Hom X Y):=C.rightUnitor_nat f
abbrev cV (C:sA) {X X' Y Y':C.Obj} (f:C.Hom X X') (g:C.Hom Y Y'):=C.braiding_nat f g
abbrev cZ (C:sA) {X Y Z:C.Obj} (f:C.Hom Y Z):=C.comp_zero (X:=X) f
abbrev zC (C:sA) {X Y Z:C.Obj} (f:C.Hom X Y):=C.zero_comp (Z:=Z) f
abbrev pE (C:sA) {n:Nat} (F:Fin n->C.Obj) (i:Fin n):=C.proj_inj_eq F i
abbrev pN (C:sA) {n:Nat} (F:Fin n->C.Obj) (i j:Fin n) (h:i ≠ j):=C.proj_inj_ne F i j h
abbrev mO (C:SymMonCat):=C.tensorObj
abbrev mU (C:SymMonCat):=C.unitObj
abbrev mS (C:SymMonCat):=C.toSmallCat
abbrev mA (C:SymMonCat) {W X Y Z:C.Obj} (f:C.Hom Y Z) (g:C.Hom X Y) (h:C.Hom W X):=C.comp_assoc f g h
abbrev mD (C:SymMonCat) {X Y:C.Obj} (f:C.Hom X Y):=C.id_comp f
abbrev mE (C:SymMonCat) {X Y:C.Obj} (f:C.Hom X Y):=C.comp_id f
abbrev mT (C:SymMonCat) {X Y Z U V W:C.Obj} (f:C.Hom Y Z) (g:C.Hom X Y) (h:C.Hom V W) (k:C.Hom U V):=C.tensor_comp f g h k
abbrev mI (C:SymMonCat):=C.assocIso
abbrev mL (C:SymMonCat):=C.leftUnitor
abbrev mR (C:SymMonCat):=C.rightUnitor
abbrev mB (C:SymMonCat):=C.braiding
abbrev mK (C:SymMonCat) (X Y:C.Obj):=C.tensor_id X Y
abbrev cG:=@congrArg
abbrev cY:=@congrArg₂
abbrev cF:=@congrFun
abbrev fE:=@funext
abbrev lE:=@Nat.lt_of_lt_of_eq
theorem q1 {C:SmallCat} {X Y:C.Obj} (f:C.Hom X Y):
  homCast (C:=C) rfl rfl f=f:=rfl
theorem zz {C:SmallCat} {i h k g e j:C.Obj}
  (d:i=h) (c:h=k) (b:g=e) (a:e=j) (f:C.Hom i g):
  homCast (C:=C) c a (homCast (C:=C) d b f)=
   homCast (C:=C) (d.trans c) (b.trans a) f:=by
 subst d;subst c;subst b;subst a;rfl
theorem jc {C:SmallCat} {X b a Z:C.Obj}
  (c:b=a) (g:C.Hom b Z) (f:C.Hom X a):
  C.comp (homCast (C:=C) c rfl g) f=
   C.comp g (homCast (C:=C) rfl c.symm f):=by
 subst c;rfl
theorem j3 {C:SmallCat} {a c Y Z:C.Obj}
  (b:a=c) (g:C.Hom Y Z) (f:C.Hom a Y):
  C.comp g (homCast (C:=C) b rfl f)=
   homCast (C:=C) b rfl (C.comp g f):=by
 subst b;rfl
theorem vf {C:SmallCat} {b a Y:C.Obj}
  (c:b=a) (f:C.Hom a Y):
  C.comp f (homCast (C:=C) rfl c (C.id b))=homCast (C:=C) c.symm rfl f:=by
 subst c;exact C.comp_id f
theorem zs {C:SmallCat} {X a c:C.Obj}
  (b:a=c) (f:C.Hom X a):
  C.comp (homCast (C:=C) rfl b (C.id a)) f=homCast (C:=C) rfl b f:=by
 subst b;exact C.id_comp f
theorem jd {C:SymMonCat}
  {p o j i l k h e:C.Obj}
  (d:p=o) (b:j=i) (c:l=k) (a:h=e)
  (f:C.Hom p j) (g:C.Hom l h):
  C.tensorHom (homCast (C:=mS C) d b f) (homCast (C:=mS C) c a g)=
   homCast (C:=mS C) (cY (mO C) d c) (cY (mO C) b a)
    (C.tensorHom f g):=by
 subst d;subst b;subst c;subst a;rfl
def zg (C:SmallCat) (X:C.Obj):kI C X X where
 hom:=C.id X
 inv:=C.id X
 hom_inv:=C.id_comp (C.id X)
 inv_hom:=C.id_comp (C.id X)
def ql {C:SmallCat} {X Y:C.Obj} (e:kI C X Y):kI C Y X where
 hom:=e.inv
 inv:=e.hom
 hom_inv:=e.inv_hom
 inv_hom:=e.hom_inv
def q2 {C:SmallCat} {X Y Z:C.Obj}
  (b:kI C X Y) (a:kI C Y Z):kI C X Z where
 hom:=C.comp a.hom b.hom
 inv:=C.comp b.inv a.inv
 hom_inv:=by rw[C.comp_assoc,←C.comp_assoc a.inv,a.hom_inv,C.id_comp,b.hom_inv]
 inv_hom:=by rw[C.comp_assoc,←C.comp_assoc b.hom,b.inv_hom,C.id_comp,a.inv_hom]
def qj (C:SmallCat) {X Y:C.Obj} (h:X=Y):kI C X Y where
 hom:=homCast (C:=C) rfl h (C.id X)
 inv:=homCast (C:=C) h rfl (C.id X)
 hom_inv:=by subst h;exact C.id_comp (C.id X)
 inv_hom:=by subst h;exact C.id_comp (C.id X)
def qg (C:SymMonCat) {f d e c:C.Obj}
  (b:kI C.toSmallCat f d) (a:kI C.toSmallCat e c):
  kI C.toSmallCat (C.tensorObj f e) (C.tensorObj d c) where
 hom:=C.tensorHom b.hom a.hom
 inv:=C.tensorHom b.inv a.inv
 hom_inv:=by rw[←C.tensor_comp,b.hom_inv,a.hom_inv,C.tensor_id]
 inv_hom:=by rw[←C.tensor_comp,b.inv_hom,a.inv_hom,C.tensor_id]
def zn {B C:SymMonCat} (F:sF B C) {X Y:B.Obj}
  (e:kI B.toSmallCat X Y):kI C.toSmallCat (F.obj X) (F.obj Y) where
 hom:=F.map e.hom
 inv:=F.map e.inv
 hom_inv:=by rw[←F.map_comp,e.hom_inv,F.map_id]
 inv_hom:=by rw[←F.map_comp,e.inv_hom,F.map_id]
structure zt (m n:Nat) where
 toFun:Fin m->Fin n
 invFun:Fin n->Fin m
 left_inv:∀ i,invFun (toFun i)=i
 right_inv:∀ j,toFun (invFun j)=j
def uc (n:Nat):zt n n where
 toFun i:=i
 invFun i:=i
 left_inv _:=rfl
 right_inv _:=rfl
def wk {m n:Nat} (e:zt m n):zt n m where
 toFun:=e.invFun
 invFun:=e.toFun
 left_inv:=e.right_inv
 right_inv:=e.left_inv
def wp {m n p:Nat} (b:zt m n) (a:zt n p):zt m p where
 toFun i:=a.toFun (b.toFun i)
 invFun k:=b.invFun (a.invFun k)
 left_inv i:=by rw[a.left_inv,b.left_inv]
 right_inv k:=by rw[b.right_inv,a.right_inv]
def ud {m n:Nat} (h:m=n):zt m n where
 toFun i:=⟨i.1,h ▸ i.2⟩
 invFun j:=⟨j.1,h.symm ▸ j.2⟩
 left_inv _:=fZ rfl
 right_inv _:=fZ rfl
theorem je {a:Type} (z:a) (add:a->a->a)
  (b:∀ x,add z x=x) (c:∀ x y,add x y=add y x) (x:a):
  add x z=x:=(c x z).trans (b x)
theorem zh {a:Type} (z:a) (add:a->a->a) {n:Nat}
  {f g:Fin n->a} (h:∀ i,f i=g i):
  monFinSum z add f=monFinSum z add g:=by
 induction n with
 |zero=>rfl
 |succ n ih =>
  show add (monFinSum z add (fun i=>f i.castSucc)) (f (Fin.last n))=
   add (monFinSum z add (fun i=>g i.castSucc)) (g (Fin.last n))
  rw[ih (fun i=>h i.castSucc),h (Fin.last n)]
theorem vk {a:Type} (z:a) (add:a->a->a)
  (b:∀ x,add z x=x) {n:Nat} (f:Fin n->a) (c:∀ i,f i=z):
  monFinSum z add f=z:=by
 induction n with
 |zero=>rfl
 |succ n ih =>
  show add (monFinSum z add (fun i=>f i.castSucc)) (f (Fin.last n))=z
  rw[ih _ (fun i=>c i.castSucc),c (Fin.last n),b]
theorem ps {h:Type} (z:h) (add:h->h->h)
  (e:∀ a b c,add (add a b) c=add a (add b c))
  (j:∀ a,add z a=a) (k:∀ a b,add a b=add b a)
  {n:Nat} (f g:Fin n->h):
  monFinSum z add (fun i=>add (f i) (g i))=
   add (monFinSum z add f) (monFinSum z add g):=by
 induction n with
 |zero=>exact (j z).symm
 |succ n ih =>
  show add (monFinSum z add (fun i=>add (f i.castSucc) (g i.castSucc))) (add (f (Fin.last n)) (g (Fin.last n)))=
   add (add (monFinSum z add (fun i=>f i.castSucc)) (f (Fin.last n)))
    (add (monFinSum z add (fun i=>g i.castSucc)) (g (Fin.last n)))
  rw[ih];have h4:∀ a b c d:h,add (add a b) (add c d)=add (add a c) (add b d):=fun a b c d=>by
   rw[e a b,←e b c d,k b c,e c b d,←e a c]
  exact h4 _ _ _ _
theorem u8 {d:Type} (z:d) (add:d->d->d)
  (c:∀ a,add z a=a) (j:∀ a b,add a b=add b a)
  {n:Nat} (k:Fin n) (f:Fin n->d)
  (p:∀ i,i≠k->f i=z):
  monFinSum z add f=f k:=by
 induction n with
 |zero=>exact eQ k
 |succ n ih =>
  show add (monFinSum z add (fun i=>f i.castSucc)) (f (Fin.last n))=f k
  cases Nat.decLt k.1 n with
  |isTrue hlt =>
   have o:k=(⟨k.1,hlt⟩:Fin n).castSucc:=fZ rfl;have e:Fin.last n≠k:=fun h=>by
    have l:=cG Fin.val h;dsimp[Fin.last] at l;omega
   rw[p (Fin.last n) e,je z add c j];have q:=ih ⟨k.1,hlt⟩ (fun i=>f i.castSucc) (fun i hi=>p i.castSucc (fun h=>hi (fZ (show i.1=k.1 from cG Fin.val h))));rw[q,←o]
  |isFalse hlt =>
   have o:k=Fin.last n:=fZ (by dsimp[Fin.last];omega);have g:monFinSum z add (fun i:Fin n=>f i.castSucc)=z:=
    vk z add c _ (fun i=>p i.castSucc (fun h=>by
     have l:=cG Fin.val h;dsimp[Fin.castSucc] at l;omega))
   rw[g,c,o]
theorem kl {g:Type} (z:g) (add:g->g->g)
  (e:∀ a b c,add (add a b) c=add a (add b c))
  (d:∀ a,add z a=a) (h:∀ a b,add a b=add b a)
  {m n:Nat} (f:Fin m->Fin n->g):
  monFinSum z add (fun i=>monFinSum z add (fun j=>f i j))=
   monFinSum z add (fun j=>monFinSum z add (fun i=>f i j)):=by
 induction m with
 |zero =>exact (vk z add d _ fun _=>rfl).symm
 |succ m ih =>
  show add (monFinSum z add (fun i=>monFinSum z add (fun j=>f i.castSucc j)))
    (monFinSum z add (fun j=>f (Fin.last m) j))=
   monFinSum z add (fun j=>add (monFinSum z add (fun i=>f i.castSucc j)) (f (Fin.last m) j))
  rw[ih,ps z add e d h]
theorem yv {e g:Type} (d:e) (b:e->e->e)
  (c:g) (a:g->g->g) (φ:e->g)
  (h:φ d=c) (j:∀ x y,φ (b x y)=a (φ x) (φ y))
  {n:Nat} (f:Fin n->e):
  φ (monFinSum d b f)=monFinSum c a (fun i=>φ (f i)):=by
 induction n with
 |zero=>exact h
 |succ n ih =>
  show φ (b (monFinSum d b (fun i=>f i.castSucc)) (f (Fin.last n)))=
   a (monFinSum c a (fun i=>φ (f i.castSucc))) (φ (f (Fin.last n)))
  rw[j,ih]
theorem kr {e:Type} (z:e) (add:e->e->e)
  (d:∀ a b c,add (add a b) c=add a (add b c))
  (g:∀ a,add z a=a) (h:∀ a b,add a b=add b a)
  {m n:Nat} (f:Fin (m+n)->e):
  monFinSum z add f=
   add (monFinSum z add (fun i:Fin m=>f ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩))
    (monFinSum z add (fun j:Fin n=>f ⟨m+j.1,Nat.add_lt_add_left j.2 m⟩)):=by
 induction n with
 |zero =>exact (je z add g h _).symm
 |succ n ih =>
  show add (monFinSum z add (fun i:Fin (m+n)=>f i.castSucc)) (f (Fin.last (m+n)))=
   add (monFinSum z add (fun i:Fin m=>f ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m (n+1))⟩))
    (add (monFinSum z add (fun j:Fin n=>f ⟨m+j.1,Nat.add_lt_add_left (Nat.lt_succ_of_lt j.2) m⟩)) (f ⟨m+n,Nat.add_lt_add_left (Nat.lt_succ_self n) m⟩))
  rw[ih (fun i=>f i.castSucc),d];rfl
theorem vl {l:Type} (z:l) (add:l->l->l)
  (k:∀ a b c,add (add a b) c=add a (add b c))
  (d:∀ a,add z a=a) (g:∀ a b,add a b=add b a)
  {m n:Nat} (e:zt m n) (f:Fin n->l):
  monFinSum z add (fun i:Fin m=>f (e.toFun i))=monFinSum z add f:=by
 have t:monFinSum z add (fun i:Fin m=>f (e.toFun i))=
   monFinSum z add (fun i:Fin m=>monFinSum z add (fun j:Fin n =>
    if j.1 == (e.toFun i).1 then f j else z)):=by
  refine zh z add fun i=>?_;have p:=u8 z add d g (e.toFun i)
   (fun j=>if j.1 == (e.toFun i).1 then f j else z)
   (fun j hj=>by
    have o:(j.1 == (e.toFun i).1)=false:=by
     cases h : (j.1 == (e.toFun i).1) with
     |false=>rfl
     |true=>exact absurd (fZ (beq_iff_eq.mp h)) hj
    rw[o];rfl)
  rw[p,beq_self_eq_true];rfl
 have s:monFinSum z add f=
   monFinSum z add (fun j:Fin n=>monFinSum z add (fun i:Fin m =>
    if j.1 == (e.toFun i).1 then f j else z)):=by
  refine zh z add fun j=>?_;have p:=u8 z add d g (e.invFun j)
   (fun i=>if j.1 == (e.toFun i).1 then f j else z)
   (fun i hi=>by
    have o:(j.1 == (e.toFun i).1)=false:=by
     cases h : (j.1 == (e.toFun i).1) with
     |false=>rfl
     |true =>
      have q:j=e.toFun i:=fZ (beq_iff_eq.mp h);have r:i=e.invFun j:=by rw[q,e.left_inv]
      exact absurd r hi
    rw[o];rfl)
  rw[p,e.right_inv,beq_self_eq_true];rfl
 rw[t,kl z add k d g,←s]
def yh:∀ {n:Nat},(Fin n->Bool)->Nat
 |0,_=>0
 |n+1,a=>yh (fun i=>a i.castSucc)+(if a (Fin.last n) then 2^n else 0)
theorem ur:∀ {n:Nat} (a:Fin n->Bool),yh a<2^n
 |0,_=>Nat.lt_succ_self 0
 |n+1,a=>by
  have ih:=ur (fun i:Fin n=>a i.castSucc);have hpow:2^(n+1)=2^n+2^n:=by rw[Nat.pow_succ];omega
  show yh (fun i:Fin n=>a i.castSucc)+(if a (Fin.last n) then 2^n else 0)<2^(n+1)
  cases a (Fin.last n) <;> dsimp <;> omega
theorem ve {a b c:Nat} (d:0<c) (h:c ∣ b):
  (a+b) / c=a / c+b / c:=by
 rcases h with ⟨q,rfl⟩
 rw[Nat.mul_comm,Nat.add_mul_div_right _ _ d,Nat.mul_div_cancel _ d]
theorem kw {a b:Nat} (h:a≤b):2^a ∣ 2^b:=by
 have c:b=a+(b - a):=by omega
 rw[c,Nat.pow_add];exact Nat.dvd_mul_right _ _
theorem uv {a b:Nat} (h:a<b):2 ∣ (2^b / 2^a):=by
 have c:b=a+(b - a - 1)+1:=by omega
 have h1:2^b=2^a*(2^(b - a - 1)*2):=by
  conv=>lhs;rw[c]
  rw[Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
 have d:0<2^a:=Nat.pow_pos (by omega);rw[h1,Nat.mul_div_cancel_left _ d];exact Nat.dvd_mul_left _ _
theorem vu:∀ {n:Nat} (a:Fin n->Bool),
  nC n (yh a)=a
 |0,a=>fE fun i=>eQ i
 |n+1,a=>by
  funext i
  have ih:=vu (fun j:Fin n=>a j.castSucc)
  have g:=ur (fun j:Fin n=>a j.castSucc)
  show (((yh (fun j:Fin n=>a j.castSucc)+(if a (Fin.last n) then 2^n else 0)) / 2^i.1) % 2 == 1)=a i
  cases Nat.decLt i.1 n with
  |isTrue hi =>
   have f:2^i.1 ∣ 2^n:=kw (Nat.le_of_lt hi)
   have c:2 ∣ (2^n / 2^i.1):=uv hi
   have b:0<2^i.1:=Nat.pow_pos (by omega)
   have d:((yh (fun j:Fin n=>a j.castSucc)+(if a (Fin.last n) then 2^n else 0)) / 2^i.1) % 2=
     (yh (fun j:Fin n=>a j.castSucc) / 2^i.1) % 2:=by
    cases a (Fin.last n) with
    |false=>rw[if_neg Bool.false_ne_true,Nat.add_zero]
    |true =>
     rw[if_pos rfl];rw[ve b f]
     rcases c with ⟨q,hq⟩
     rw[hq];omega
   rw[d];have k:=cF ih ⟨i.1,hi⟩;exact k
  |isFalse hi =>
   have h:i.1=n:=by omega
   have l:i=Fin.last n:=fZ h;rw[h,l];have e:0<2^n:=Nat.pow_pos (by omega)
   cases hlast : a (Fin.last n) with
   |false =>rw[if_neg Bool.false_ne_true,Nat.add_zero,Nat.div_eq_of_lt g];rfl
   |true =>rw[if_pos rfl,Nat.add_div_right _ e,Nat.div_eq_of_lt g];rfl
theorem vt:∀(n k:Nat),k<2^n ->
  yh (nC n k)=k
 |0,k,hk=>by
  have:k=0:=by omega
  rw[this];rfl
 |n+1,k,hk=>by
  have f:0<2^n:=Nat.pow_pos (by omega);have hpow:2^(n+1)=2^n+2^n:=by rw[Nat.pow_succ];omega
  have b:k % 2^n<2^n:=Nat.mod_lt k f;have e:k / 2^n<2:=by rw[Nat.div_lt_iff_lt_mul f];omega
  have o:(fun i:Fin n=>nC (n+1) k i.castSucc)=nC n (k % 2^n):=by
   funext i
   show ((k / 2^i.1) % 2 == 1)=(((k % 2^n) / 2^i.1) % 2 == 1)
   have g:2^i.1 ∣ 2^n:=kw (Nat.le_of_lt i.2);have c:2 ∣ (2^n / 2^i.1):=uv i.2;have a:0<2^i.1:=Nat.pow_pos (by omega);have d:k=(k % 2^n)+2^n*(k / 2^n):=by
    have p:=Nat.div_add_mod k (2^n);omega
   have u:2^i.1 ∣ 2^n*(k / 2^n):=Nat.dvd_trans g (Nat.dvd_mul_right _ _);have t:2 ∣ (2^n*(k / 2^n)) / 2^i.1:=by
    rcases g with ⟨q,hq⟩
    have r:2 ∣ q:=by rw[hq,Nat.mul_div_cancel_left _ a] at c;exact c
    rw[hq,Nat.mul_assoc,Nat.mul_div_cancel_left _ a];exact Nat.dvd_trans r (Nat.dvd_mul_right _ _)
   have j:(k / 2^i.1) % 2=((k % 2^n) / 2^i.1) % 2:=by
    conv=>lhs;rw[d]
    rw[ve a u]
    rcases t with ⟨q,hq⟩
    rw[hq];omega
   rw[j]
  show yh (fun i:Fin n=>nC (n+1) k i.castSucc) +
    (if nC (n+1) k (Fin.last n) then 2^n else 0)=k
  rw[o,vt n (k % 2^n) b];have h:nC (n+1) k (Fin.last n)=((k / 2^n) == 1):=by
   show (((k / 2^n) % 2) == 1)=((k / 2^n) == 1)
   have l:(k / 2^n) % 2=k / 2^n:=Nat.mod_eq_of_lt e;rw[l]
  rw[h];have p:=Nat.div_add_mod k (2^n)
  cases hq : k / 2^n with
  |zero =>rw[hq,Nat.mul_zero,Nat.zero_add] at p;dsimp;omega
  |succ q' =>
   have s:q'=0:=by omega
   subst s;rw[hq,Nat.mul_one] at p;dsimp;omega
def wo {n:Nat} (a:Fin n->Bool):Fin (2^n):=⟨yh a,ur a⟩
theorem q0 {n:Nat} (a:Fin n->Bool):
  nC n (wo a).1=a:=
 vu a
theorem q7 {n:Nat} (k:Fin (2^n)):
  wo (nC n k.1)=k:=
 fZ (vt n k.1 k.2)
theorem jr {n:Nat} (b a:Fin n->Bool):
  wo b=wo a↔b=a:=
 ⟨fun h=>by rw[←q0 b,←q0 a,h],
 fun h=>by rw[h]⟩
def z8 {n:Nat} (b a:Fin n->Bool):Bool:=(wo b).1 == (wo a).1
theorem q3 {n:Nat} (b a:Fin n->Bool):
  z8 b a=true↔b=a:=by
 constructor
 ·intro h;exact (jr b a).mp (fZ (beq_iff_eq.mp h))
 ·intro h;subst h;exact beq_self_eq_true _
def wi {m n:Nat} (b:Fin m->Bool) (a:Fin n->Bool):Fin (m+n)->Bool:=
 fun i =>
  match Nat.decLt i.1 m with
  |isTrue h=>b ⟨i.1,h⟩
  |isFalse h=>a ⟨i.1 - m,by omega⟩
theorem jq {k m n:Nat} (h:k=m+n) (P:Fin k->Bool):
  (fun i:Fin k=>wi (splitColorCastL h P) (splitColorCastR h P) ⟨i.1,h ▸ i.2⟩)=P:=by
 funext i;dsimp only[wi,splitColorCastL,splitColorCastR]
 cases Nat.decLt i.1 m with
 |isTrue hlt=>rfl
 |isFalse hlt =>dsimp only;congr 1;exact fZ (by dsimp only;omega)
theorem kg {m n:Nat} (a:Fin m->Bool) (b:Fin n->Bool):
  splitColorCastL rfl (wi a b)=a:=by
 funext i;dsimp only[splitColorCastL,wi]
 cases Nat.decLt i.1 m with
 |isTrue _=>rfl
 |isFalse h=>exact absurd i.2 h
theorem kp {m n:Nat} (b:Fin m->Bool) (a:Fin n->Bool):
  splitColorCastR rfl (wi b a)=a:=by
 funext j;dsimp only[splitColorCastR,wi]
 cases Nat.decLt (m+j.1) m with
 |isTrue h=>omega
 |isFalse _ =>dsimp only;congr 1;exact fZ (by dsimp only;omega)
def q5 {m n:Nat} (i:Fin m) (j:Fin n):Fin (m*n):=
 ⟨i.1*n+j.1,by
  have h1:(i.1+1)*n≤m*n:=Nat.mul_le_mul_right n i.2
  rw[Nat.add_mul,Nat.one_mul] at h1
  omega⟩
def q8 {m n:Nat} (k:Fin (m*n)):Fin m:=
 ⟨k.1 / n,by
  have a:0<n:=by
   cases n with
   |zero=>simp only[Nat.mul_zero] at k;exact eQ k
   |succ _=>exact Nat.succ_pos _
  exact (Nat.div_lt_iff_lt_mul a).mpr k.2⟩
def q9 {m n:Nat} (k:Fin (m*n)):Fin n:=
 ⟨k.1 % n,by
  have a:0<n:=by
   cases n with
   |zero=>simp only[Nat.mul_zero] at k;exact eQ k
   |succ _=>exact Nat.succ_pos _
  exact Nat.mod_lt k.1 a⟩
theorem qc {m n:Nat} (i:Fin m) (j:Fin n):
  q8 (q5 i j)=i:=by
 apply fZ;have a:0<n:=Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
 show (i.1*n+j.1) / n=i.1
 rw[Nat.mul_comm,Nat.mul_add_div a,Nat.div_eq_of_lt j.2,Nat.add_zero]
theorem qb {m n:Nat} (i:Fin m) (j:Fin n):
  q9 (q5 i j)=j:=by
 apply fZ
 show (i.1*n+j.1) % n=j.1
 rw[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.2]
theorem z2 {m n:Nat} (k:Fin (m*n)):
  q5 (q8 k) (q9 k)=k:=by
 apply fZ
 show (k.1 / n)*n+k.1 % n=k.1
 rw[Nat.mul_comm];exact Nat.div_add_mod k.1 n
def yl (m n:Nat):zt (2^m*2^n) (2^(m+n)) where
 toFun k:=wo (wi (nC m (q8 k).1) (nC n (q9 k).1))
 invFun p:=q5 (wo (splitColorCastL rfl (nC (m+n) p.1)))
  (wo (splitColorCastR rfl (nC (m+n) p.1)))
 left_inv k:=by
  have h1:splitColorCastL rfl (nC (m+n) (wo (wi (nC m (q8 k).1) (nC n (q9 k).1))).1)=
    nC m (q8 k).1:=by
   rw[q0,kg]
  have h2:splitColorCastR rfl (nC (m+n) (wo (wi (nC m (q8 k).1) (nC n (q9 k).1))).1)=
    nC n (q9 k).1:=by
   rw[q0,kp]
  rw[h1,h2,q7,q7,z2]
 right_inv p:=by
  rw[qc,qb,q0,q0];have a:wi (splitColorCastL rfl (nC (m+n) p.1)) (splitColorCastR rfl (nC (m+n) p.1))=nC (m+n) p.1:=fE fun i=>cF (jq (rfl:m+n=m+n) (nC (m+n) p.1)) i
  rw[a,q7]
theorem ph {l:Type} (z:l) (add:l->l->l)
  (e:∀ a b c,add (add a b) c=add a (add b c))
  (g:∀ a,add z a=a) (h:∀ a b,add a b=add b a)
  {m n:Nat} (f:Fin m->Fin n->l):
  monFinSum z add (fun k:Fin (m*n)=>f (q8 k) (q9 k))=
   monFinSum z add (fun i:Fin m=>monFinSum z add (fun j:Fin n=>f i j)):=by
 induction m with
 |zero =>
  have h0:monFinSum z add (fun k:Fin (0*n)=>f (q8 k) (q9 k))=
    monFinSum z add (fun k:Fin 0=>f (q8 ((ud (Nat.zero_mul n).symm).toFun k)) (q9 ((ud (Nat.zero_mul n).symm).toFun k))):=
   (vl z add e g h (ud (Nat.zero_mul n).symm) _).symm
  exact h0
 |succ m ih =>
  have d:(m+1)*n=m*n+n:=Nat.succ_mul m n;have p:=vl z add e g h (ud d.symm)
   (fun k:Fin ((m+1)*n)=>f (q8 k) (q9 k))
  rw[←p,kr z add e g h]
  show add
    (monFinSum z add (fun k:Fin (m*n)=>f (q8 ⟨k.1,_⟩) (q9 ⟨k.1,_⟩)))
    (monFinSum z add (fun j:Fin n=>f (q8 ⟨m*n+j.1,_⟩) (q9 ⟨m*n+j.1,_⟩)))=
   add (monFinSum z add (fun i:Fin m=>monFinSum z add (fun j:Fin n=>f i.castSucc j)))
    (monFinSum z add (fun j:Fin n=>f (Fin.last m) j))
  have h1:monFinSum z add (fun k:Fin (m*n)=>f (q8 ⟨k.1,lE (Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)) d.symm⟩)
    (q9 ⟨k.1,lE (Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)) d.symm⟩))=
    monFinSum z add (fun i:Fin m=>monFinSum z add (fun j:Fin n=>f i.castSucc j)):=by
   rw[←ih (fun i j=>f i.castSucc j)];exact zh z add fun k=>rfl
  have h2:monFinSum z add (fun j:Fin n=>f (q8 ⟨m*n+j.1,lE (Nat.add_lt_add_left j.2 _) d.symm⟩)
    (q9 ⟨m*n+j.1,lE (Nat.add_lt_add_left j.2 _) d.symm⟩))=
    monFinSum z add (fun j:Fin n=>f (Fin.last m) j):=by
   refine zh z add fun j=>?_;have q:q8 (m:=m+1) (n:=n) ⟨m*n+j.1,lE (Nat.add_lt_add_left j.2 _) d.symm⟩=Fin.last m:=qc (Fin.last m) j
   have o:q9 (m:=m+1) (n:=n) ⟨m*n+j.1,lE (Nat.add_lt_add_left j.2 _) d.symm⟩=j:=qb (Fin.last m) j
   rw[q,o]
  rw[h1,h2]
abbrev zw (C:sA) {X Y:C.Obj} {n:Nat} (f:Fin n->C.Hom X Y):C.Hom X Y:=monFinSum (C.zeroHom X Y) C.addHom f
theorem qh (C:sA) {X Y:C.Obj} {n:Nat}
  {f g:Fin n->C.Hom X Y} (h:∀ i,f i=g i):zw C f=zw C g:=
 zh (C.zeroHom X Y) C.addHom h
theorem y0 (C:sA) {X Y:C.Obj} {n:Nat}
  (f:Fin n->C.Hom X Y) (a:∀ i,f i=C.zeroHom X Y):zw C f=C.zeroHom X Y:=
 vk (C.zeroHom X Y) C.addHom C.zero_add f a
theorem qq (C:sA) {X Y:C.Obj} {n:Nat}
  (k:Fin n) (f:Fin n->C.Hom X Y) (a:∀ i,i≠k->f i=C.zeroHom X Y):
  zw C f=f k:=
 u8 (C.zeroHom X Y) C.addHom C.zero_add C.add_comm k f a
theorem jm (C:sA) {X Y:C.Obj} {m n:Nat}
  (f:Fin m->Fin n->C.Hom X Y):
  zw C (fun k:Fin (m*n)=>f (q8 k) (q9 k))=
   zw C (fun i:Fin m=>zw C (fun j:Fin n=>f i j)):=
 ph (C.zeroHom X Y) C.addHom C.add_assoc C.zero_add C.add_comm f
theorem z5 (C:sA) {n:Nat} (X:Fin n->C.Obj):
  zw C (fun i=>C.comp (C.inj X i) (C.proj X i))=C.id (C.biproduct n X):=
 C.sum_inj_proj X
theorem ya (C:sA) {X Y Z:C.Obj} {n:Nat}
  (g:C.Hom Y Z) (f:Fin n->C.Hom X Y):
  C.comp g (zw C f)=zw C (fun i=>C.comp g (f i)):=
 yv (C.zeroHom X Y) C.addHom (C.zeroHom X Z) C.addHom (C.comp g)
  (cZ C g) (C.comp_add g) f
theorem wz (C:sA) {X Y Z:C.Obj} {n:Nat}
  (g:Fin n->C.Hom Y Z) (f:C.Hom X Y):
  C.comp (zw C g) f=zw C (fun i=>C.comp (g i) f):=
 yv (C.zeroHom Y Z) C.addHom (C.zeroHom X Z) C.addHom (fun h=>C.comp h f)
  (zC C f) (fun b a=>C.add_comp b a f) g
theorem zu (C:sA) {b a j e:C.Obj} {n:Nat}
  (f:Fin n->C.Hom b a) (g:C.Hom j e):
  C.tensorHom (zw C f) g=zw C (fun i=>C.tensorHom (f i) g):=
 yv (C.zeroHom b a) C.addHom (C.zeroHom _ _) C.addHom (fun h=>C.tensorHom h g)
  (C.tensor_zero_left g) (fun d c=>C.tensor_add_left d c g) f
theorem zb (C:sA) {j e b a:C.Obj} {n:Nat}
  (f:C.Hom j e) (g:Fin n->C.Hom b a):
  C.tensorHom f (zw C g)=zw C (fun i=>C.tensorHom f (g i)):=
 yv (C.zeroHom b a) C.addHom (C.zeroHom _ _) C.addHom (fun h=>C.tensorHom f h)
  (C.tensor_zero_right f) (fun d c=>C.tensor_add_right f d c) g
theorem yo (C:sA) {n:Nat} (X:Fin n->C.Obj)
  {i j:Fin n} (h:i=j):
  C.comp (C.proj X i) (C.inj X j)=
   homCast (C:=cS C) rfl (cG X h.symm) (C.id (X j)):=by
 subst h;exact pE C X i
def wt (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj)
  (M:∀(i:Fin m) (j:Fin n),C.Hom (X i) (Y j)):
  C.Hom (C.biproduct m X) (C.biproduct n Y):=
 zw C fun i=>zw C fun j=>C.comp (C.inj Y j) (C.comp (M i j) (C.proj X i))
theorem yd (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj)
  (M:∀(i:Fin m) (j:Fin n),C.Hom (X i) (Y j))
  (i:Fin m) (j:Fin n):
  C.comp (C.proj Y j) (C.comp (wt C X Y M) (C.inj X i))=M i j:=by
 dsimp only[wt];rw[wz,ya];have b:=qq C i
  (fun i'=>C.comp (C.proj Y j) (C.comp (zw C fun j'=>C.comp (C.inj Y j') (C.comp (M i' j') (C.proj X i'))) (C.inj X i)))
  (fun i' hi'=>by
   rw[wz,ya];refine vk _ _ C.zero_add _ fun j'=>?_
   rw[cA C,cA C,pN C X i' i hi',
    cZ C,cZ C,cZ C])
 rw[b,wz,ya];have a:=qq C j
  (fun j'=>C.comp (C.proj Y j) (C.comp (C.comp (C.inj Y j') (C.comp (M i j') (C.proj X i))) (C.inj X i)))
  (fun j' hj'=>by
   rw[←cA C (C.proj Y j),←cA C (C.proj Y j),pN C Y j j' hj'.symm,
    zC C,zC C])
 rw[a,cA C,cA C,pE C,cI C,
  ←cA C (C.proj Y j),pE C,iC C]
theorem k2 (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj)
  (f g:C.Hom (C.biproduct m X) (C.biproduct n Y))
  (h:∀(i:Fin m) (j:Fin n), C.comp (C.proj Y j) (C.comp f (C.inj X i))=C.comp (C.proj Y j) (C.comp g (C.inj X i))):
  f=g:=by
 have a:∀ u:C.Hom (C.biproduct m X) (C.biproduct n Y),
   u=wt C X Y (fun i j=>C.comp (C.proj Y j) (C.comp u (C.inj X i))):=by
  intro u
  calc u=C.comp (C.id (C.biproduct n Y)) (C.comp u (C.id (C.biproduct m X))):=by
          rw[iC C,cI C]
    _=C.comp (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j))
          (C.comp u (zw C fun i=>C.comp (C.inj X i) (C.proj X i))):=by
          rw[←z5 C Y,←z5 C X]
    _=zw C fun i=>zw C fun j =>
          C.comp (C.inj Y j) (C.comp (C.comp (C.proj Y j) (C.comp u (C.inj X i))) (C.proj X i)):=by
          rw[ya,ya];refine zh _ _ fun i=>?_;rw[wz];refine zh _ _ fun j=>?_;rw[cA C,cA C,cA C]
 rw[a f,a g];dsimp only[wt];refine zh _ _ fun i=>zh _ _ fun j=>?_;rw[h i j]
theorem kk (C:sA) {m:Nat}
  (X:Fin m->C.Obj) {Z:C.Obj} (f g:C.Hom (C.biproduct m X) Z)
  (h:∀ i:Fin m,C.comp f (C.inj X i)=C.comp g (C.inj X i)):f=g:=by
 calc f=C.comp f (C.id (C.biproduct m X)):=(cI C f).symm
   _=C.comp f (zw C fun i=>C.comp (C.inj X i) (C.proj X i)):=by rw[←z5 C X]
   _=zw C fun i=>C.comp (C.comp f (C.inj X i)) (C.proj X i):=by rw[ya];exact zh _ _ fun i=>(cA C _ _ _).symm
   _=zw C fun i=>C.comp (C.comp g (C.inj X i)) (C.proj X i):=zh _ _ fun i=>cG (fun u=>C.comp u (C.proj X i)) (h i)
   _=C.comp g (zw C fun i=>C.comp (C.inj X i) (C.proj X i)):=by rw[ya];exact zh _ _ fun i=>cA C _ _ _
   _=g:=by rw[z5 C X,cI C]
theorem vd (C:sA) {Z:C.Obj} {n:Nat}
  (Y:Fin n->C.Obj) (f g:C.Hom Z (C.biproduct n Y))
  (h:∀ j:Fin n,C.comp (C.proj Y j) f=C.comp (C.proj Y j) g):f=g:=by
 calc f=C.comp (C.id (C.biproduct n Y)) f:=(iC C f).symm
   _=C.comp (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j)) f:=by rw[←z5 C Y]
   _=zw C fun j=>C.comp (C.inj Y j) (C.comp (C.proj Y j) f):=by rw[wz];exact zh _ _ fun j=>cA C _ _ _
   _=zw C fun j=>C.comp (C.inj Y j) (C.comp (C.proj Y j) g):=zh _ _ fun j=>cG (C.comp (C.inj Y j)) (h j)
   _=C.comp (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j)) g:=by rw[wz];exact zh _ _ fun j=>(cA C _ _ _).symm
   _=g:=by rw[z5 C Y,iC C]
theorem p5 (C:sA) {m n p:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj) (Z:Fin p->C.Obj)
  (M:∀(i:Fin m) (j:Fin n),C.Hom (X i) (Y j))
  (N:∀(j:Fin n) (k:Fin p),C.Hom (Y j) (Z k)):
  C.comp (wt C Y Z N) (wt C X Y M)=
   wt C X Z (fun i k=>zw C fun j=>C.comp (N j k) (M i j)):=by
 apply k2 C X Z;intro i k;rw[yd]
 calc C.comp (C.proj Z k) (C.comp (C.comp (wt C Y Z N) (wt C X Y M)) (C.inj X i))
     = C.comp (C.proj Z k) (C.comp (wt C Y Z N) (C.comp (C.id (C.biproduct n Y)) (C.comp (wt C X Y M) (C.inj X i)))):=by rw[iC C,cA C]
   _=C.comp (C.proj Z k) (C.comp (wt C Y Z N) (C.comp (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j)) (C.comp (wt C X Y M) (C.inj X i)))):=by rw[←z5 C Y]
   _=zw C fun j=>C.comp (C.comp (C.proj Z k) (C.comp (wt C Y Z N) (C.inj Y j)))
         (C.comp (C.proj Y j) (C.comp (wt C X Y M) (C.inj X i))):=by
         rw[wz,ya,ya];refine zh _ _ fun j=>?_;rw[cA C,cA C,cA C]
   _=zw C fun j=>C.comp (N j k) (M i j):=by refine zh _ _ fun j=>?_;rw[yd,yd]
def u7 (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj):
  kI C.toSmallCat (C.tensorObj (C.biproduct m X) (C.biproduct n Y))
   (C.biproduct (m*n) (fun k=>C.tensorObj (X (q8 k)) (Y (q9 k)))) where
 hom:=zw C fun k=>C.comp (C.inj (fun k=>C.tensorObj (X (q8 k)) (Y (q9 k))) k)
  (C.tensorHom (C.proj X (q8 k)) (C.proj Y (q9 k)))
 inv:=zw C fun k=>C.comp (C.tensorHom (C.inj X (q8 k)) (C.inj Y (q9 k)))
  (C.proj (fun k=>C.tensorObj (X (q8 k)) (Y (q9 k))) k)
 hom_inv:=by
  let Z:Fin (m*n)->C.Obj:=fun k=>C.tensorObj (X (q8 k)) (Y (q9 k))
  rw[ya]
  have a:zw C (fun k:Fin (m*n) =>
    C.comp (zw C fun k':Fin (m*n) =>
     C.comp (C.tensorHom (C.inj X (q8 k')) (C.inj Y (q9 k'))) (C.proj Z k'))
     (C.comp (C.inj Z k) (C.tensorHom (C.proj X (q8 k)) (C.proj Y (q9 k)))))=
   zw C (fun k:Fin (m*n) =>
    C.tensorHom (C.comp (C.inj X (q8 k)) (C.proj X (q8 k))) (C.comp (C.inj Y (q9 k)) (C.proj Y (q9 k)))):=by
   refine qh C fun k=>?_;rw[wz]
   rw[qq C k _ (fun k' hk'=>by
    rw[C.comp_assoc,←C.comp_assoc (C.proj Z k') (C.inj Z k),
     C.proj_inj_ne Z k' k hk',C.zero_comp,C.comp_zero])]
   rw[C.comp_assoc,←C.comp_assoc (C.proj Z k) (C.inj Z k),C.proj_inj_eq Z k,C.id_comp,←C.tensor_comp]
  rw[a,jm C
   (fun i j=>C.tensorHom (C.comp (C.inj X i) (C.proj X i)) (C.comp (C.inj Y j) (C.proj Y j)))]
  have h1:zw C (fun i:Fin m=>zw C (fun j:Fin n =>
    C.tensorHom (C.comp (C.inj X i) (C.proj X i)) (C.comp (C.inj Y j) (C.proj Y j))))=
   C.tensorHom (zw C fun i=>C.comp (C.inj X i) (C.proj X i))
    (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j)):=by
   rw[zu];exact qh C fun i=>(zb C _ _).symm
  rw[h1,z5 C X,z5 C Y,C.tensor_id]
 inv_hom:=by
  let Z:Fin (m*n)->C.Obj:=fun k=>C.tensorObj (X (q8 k)) (Y (q9 k))
  apply kk C Z;intro k₁;rw[C.id_comp,C.comp_assoc]
  have h1:C.comp (zw C fun k =>
    C.comp (C.tensorHom (C.inj X (q8 k)) (C.inj Y (q9 k))) (C.proj Z k)) (C.inj Z k₁)=
    C.tensorHom (C.inj X (q8 k₁)) (C.inj Y (q9 k₁)):=by
   rw[wz]
   rw[qq C k₁ _ (fun k hk=>by
    rw[C.comp_assoc,C.proj_inj_ne Z k k₁ hk,C.comp_zero])]
   rw[C.comp_assoc,C.proj_inj_eq Z k₁,C.comp_id]
  rw[h1,wz]
  rw[qq C k₁ _ (fun k hk=>by
   rw[C.comp_assoc,←C.tensor_comp]
   cases Nat.decEq (q8 k).1 (q8 k₁).1 with
   |isFalse hf =>rw[C.proj_inj_ne X _ _ (fun h=>hf (cG Fin.val h)),C.tensor_zero_left,C.comp_zero]
   |isTrue hf =>
    have b:q9 k≠q9 k₁:=fun h=>hk (by
     rw[←z2 k,←z2 k₁,fZ hf,h])
    rw[C.proj_inj_ne Y _ _ b,C.tensor_zero_right,C.comp_zero])]
  rw[C.comp_assoc,←C.tensor_comp,C.proj_inj_eq,C.proj_inj_eq,C.tensor_id,C.comp_id]
theorem vv (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj) (i:Fin m) (j:Fin n):
  C.comp (u7 C X Y).hom (C.tensorHom (C.inj X i) (C.inj Y j))=
   C.comp (C.inj _ (q5 i j))
    (C.tensorHom (homCast (C:=cS C) rfl (cG X (qc i j).symm) (C.id (X i))) (homCast (C:=cS C) rfl (cG Y (qb i j).symm) (C.id (Y j)))):=by
 dsimp only[u7];rw[wz]
 rw[qq C (q5 i j) _ (fun k hk=>by
  rw[cA C,←tC C]
  cases Nat.decEq (q8 k).1 i.1 with
  |isFalse hf =>rw[pN C X _ _ (fun h=>hf (cG Fin.val h)),C.tensor_zero_left,cZ C]
  |isTrue hf =>
   have a:q9 k≠j:=fun h=>hk (by
    rw[←z2 k,fZ hf,h])
   rw[pN C Y _ _ a,C.tensor_zero_right,cZ C])]
 rw[cA C,←tC C,
  yo C X (qc i j),yo C Y (qb i j)]
theorem qi {C:SmallCat} {X Y Z:C.Obj}
  (e:kI C X Y) {f g:C.Hom Y Z} (h:C.comp f e.hom=C.comp g e.hom):f=g:=by
 calc f=C.comp f (C.id Y):=(C.comp_id f).symm
   _=C.comp f (C.comp e.hom e.inv):=by rw[e.inv_hom]
   _=C.comp (C.comp f e.hom) e.inv:=(C.comp_assoc _ _ _).symm
   _=C.comp (C.comp g e.hom) e.inv:=by rw[h]
   _=C.comp g (C.comp e.hom e.inv):=C.comp_assoc _ _ _
   _=g:=by rw[e.inv_hom,C.comp_id]
theorem q6 {C:SmallCat} {X Y Z:C.Obj}
  (e:kI C Y Z) {f g:C.Hom X Y} (h:C.comp e.hom f=C.comp e.hom g):f=g:=by
 calc f=C.comp (C.id Y) f:=(C.id_comp f).symm
   _=C.comp (C.comp e.inv e.hom) f:=by rw[e.hom_inv]
   _=C.comp e.inv (C.comp e.hom f):=C.comp_assoc _ _ _
   _=C.comp e.inv (C.comp e.hom g):=by rw[h]
   _=C.comp (C.comp e.inv e.hom) g:=(C.comp_assoc _ _ _).symm
   _=g:=by rw[e.hom_inv,C.id_comp]
theorem ui (C:SymMonCat) {X Y:C.Obj}
  {f g:C.Hom X Y} (h:C.tensorHom (C.id (mU C)) f=C.tensorHom (C.id (mU C)) g):
  f=g:=by
 apply qi (mL C X);rw[←C.leftUnitor_nat f,←C.leftUnitor_nat g,h]
theorem v5 (C:SymMonCat) {X Y:C.Obj}
  {f g:C.Hom X Y} (h:C.tensorHom f (C.id (mU C))=C.tensorHom g (C.id (mU C))):
  f=g:=by
 apply qi (mR C X);rw[←C.rightUnitor_nat f,←C.rightUnitor_nat g,h]
theorem zx (C:SymMonCat) (X Y:C.Obj):
  C.comp (mL C (mO C X Y)).hom (mI C (mU C) X Y).hom=
   C.tensorHom (mL C X).hom (C.id Y):=by
 apply ui C;have c:=C.pentagon (mU C) (mU C) X Y;have h1:C.comp (C.tensorHom (C.id (mU C)) (mL C (mO C X Y)).hom)
   (C.comp (mI C (mU C) (mU C) (mO C X Y)).hom (mI C (mO C (mU C) (mU C)) X Y).hom)=
   C.comp (C.tensorHom (mR C (mU C)).hom (C.id (mO C X Y)))
    (mI C (mO C (mU C) (mU C)) X Y).hom:=by
  rw[←mA C,C.triangle]
 have e:C.comp (C.tensorHom (C.id (mU C)) (C.comp (mL C (mO C X Y)).hom (mI C (mU C) X Y).hom))
   (C.comp (mI C (mU C) (mO C (mU C) X) Y).hom (C.tensorHom (mI C (mU C) (mU C) X).hom (C.id Y)))=
   C.comp (C.tensorHom (mR C (mU C)).hom (C.id (mO C X Y)))
    (mI C (mO C (mU C) (mU C)) X Y).hom:=by
  have b:C.tensorHom (C.id (mU C)) (C.comp (mL C (mO C X Y)).hom (mI C (mU C) X Y).hom)=
    C.comp (C.tensorHom (C.id (mU C)) (mL C (mO C X Y)).hom)
     (C.tensorHom (C.id (mU C)) (mI C (mU C) X Y).hom):=by
   rw[←mT C,mD C]
  rw[b,mA C,←c,h1]
 have d:C.comp (C.tensorHom (C.id (mU C)) (C.tensorHom (mL C X).hom (C.id Y)))
   (C.comp (mI C (mU C) (mO C (mU C) X) Y).hom (C.tensorHom (mI C (mU C) (mU C) X).hom (C.id Y)))=
   C.comp (C.tensorHom (mR C (mU C)).hom (C.id (mO C X Y)))
    (mI C (mO C (mU C) (mU C)) X Y).hom:=by
  rw[←mA C,←C.assoc_nat (C.id (mU C)) (mL C X).hom (C.id Y),
   mA C,←mT C,mE C,C.triangle,
   C.assoc_nat (mR C (mU C)).hom (C.id X) (C.id Y),mK C]
 let a:=q2 (qg C (mI C (mU C) (mU C) X) (zg (mS C) Y))
  (mI C (mU C) (mO C (mU C) X) Y)
 exact qi a (e.trans d.symm)
theorem za (C:SymMonCat):
  (mL C (mU C)).hom=(mR C (mU C)).hom:=by
 have c:=zx C (mU C) (mU C);have b:=C.triangle (mU C) (mU C);have a:C.tensorHom (C.id (mU C)) (mL C (mU C)).hom=
   (mL C (mO C (mU C) (mU C))).hom:=
  q6 (mL C (mU C)) (C.leftUnitor_nat (mL C (mU C)).hom)
 have d:C.tensorHom (mL C (mU C)).hom (C.id (mU C))=
   C.tensorHom (mR C (mU C)).hom (C.id (mU C)):=by
  rw[←c,←b,a]
 exact v5 C d
theorem yk (C:SymMonCat) (X:C.Obj):
  C.comp (mL C X).hom (mB C X (mU C)).hom=(mR C X).hom:=by
 apply v5 C;have a:=C.hexagon X (mU C) (mU C);have d:C.comp (mL C (mO C (mU C) X)).hom
   (C.comp (mI C (mU C) (mU C) X).hom (C.comp (mB C X (mO C (mU C) (mU C))).hom (mI C X (mU C) (mU C)).hom))=
   C.comp (mB C X (mU C)).hom (C.tensorHom (mR C X).hom (C.id (mU C))):=by
  rw[←mA C,zx C (mU C) X,
   ←mA C,←C.braiding_nat (C.id X) (mL C (mU C)).hom,
   mA C,C.triangle]
 have c:C.comp (mL C (mO C (mU C) X)).hom
   (C.comp (C.tensorHom (C.id (mU C)) (mB C X (mU C)).hom) (C.comp (mI C (mU C) X (mU C)).hom (C.tensorHom (mB C X (mU C)).hom (C.id (mU C)))))=
   C.comp (mB C X (mU C)).hom
    (C.tensorHom (C.comp (mL C X).hom (mB C X (mU C)).hom) (C.id (mU C))):=by
  rw[←mA C,C.leftUnitor_nat (mB C X (mU C)).hom,
   mA C,←mA C (mL C (mO C X (mU C))).hom,
   zx C X (mU C),←mT C,mD C]
 have b:C.comp (mB C X (mU C)).hom (C.tensorHom (mR C X).hom (C.id (mU C)))=
   C.comp (mB C X (mU C)).hom
    (C.tensorHom (C.comp (mL C X).hom (mB C X (mU C)).hom) (C.id (mU C))):=by
  rw[←d,←c,a]
 exact (q6 (mB C X (mU C)) b).symm
theorem y4 (C:SymMonCat) (X:C.Obj):
  C.comp (mR C X).hom (mB C (mU C) X).hom=(mL C X).hom:=by
 rw[←yk C X,mA C,C.braiding_inv,mE C]
theorem y9 (C:SymMonCat):
  (mB C (mU C) (mU C)).hom=C.id (mO C (mU C) (mU C)):=by
 apply q6 (mL C (mU C));rw[yk,mE C,za]
theorem uy (C:SymMonCat) (X Y:C.Obj):
  C.comp (mR C (mO C X Y)).hom (mI C X Y (mU C)).inv=
   C.tensorHom (C.id X) (mR C Y).hom:=by
 apply qi (mI C X Y (mU C));rw[mA C,(mI C X Y (mU C)).hom_inv,mE C];have a:=C.hexagon (mU C) X Y;have d:C.comp (C.tensorHom (C.id X) (mR C Y).hom)
   (C.comp (C.tensorHom (C.id X) (mB C (mU C) Y).hom) (C.comp (mI C X (mU C) Y).hom (C.tensorHom (mB C (mU C) X).hom (C.id Y))))=
   C.tensorHom (mL C X).hom (C.id Y):=by
  rw[←mA C,←mT C,mD C,y4,
   ←mA C,C.triangle,←mT C,mD C,y4]
 have e:C.comp (mR C (mO C X Y)).hom
   (C.comp (mB C (mU C) (mO C X Y)).hom (mI C (mU C) X Y).hom)=
   C.tensorHom (mL C X).hom (C.id Y):=by
  rw[←mA C,y4,zx]
 have c:C.comp (C.comp (C.tensorHom (C.id X) (mR C Y).hom) (mI C X Y (mU C)).hom)
   (C.comp (mB C (mU C) (mO C X Y)).hom (mI C (mU C) X Y).hom)=
   C.comp (mR C (mO C X Y)).hom
    (C.comp (mB C (mU C) (mO C X Y)).hom (mI C (mU C) X Y).hom):=by
  rw[mA C,a,d,←e]
 let b:=q2 (mI C (mU C) X Y) (mB C (mU C) (mO C X Y))
 exact (qi b c).symm
def qt (C:SymMonCat) (A B X Y:C.Obj):
  kI (mS C)
   (mO C (mO C A B) (mO C X Y))
   (mO C (mO C A X) (mO C B Y)):=
 q2 (mI C A B (mO C X Y))
  (q2 (qg C (zg (mS C) A) (q2 (ql (mI C B X Y)) (q2 (qg C (mB C B X) (zg (mS C) Y)) (mI C X B Y)))) (ql (mI C A X (mO C B Y))))
theorem zc (C:SymMonCat)
  {q k g c f b e a:C.Obj}
  (fA:C.Hom q k) (fB:C.Hom g c) (fX:C.Hom f b) (fY:C.Hom e a):
  C.comp (qt C k c b a).hom (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY))=
   C.comp (C.tensorHom (C.tensorHom fA fX) (C.tensorHom fB fY)) (qt C q g f e).hom:=by
 dsimp only[qt,q2,qg,zg,ql];have h1:C.comp (mI C k c (mO C b a)).hom
   (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY))=
   C.comp (C.tensorHom fA (C.tensorHom fB (C.tensorHom fX fY)))
    (mI C q g (mO C f e)).hom:=
  C.assoc_nat fA fB (C.tensorHom fX fY)
 have d:∀ {p j o i l h:C.Obj} (u:C.Hom p j) (v:C.Hom o i) (w:C.Hom l h),
   C.comp (mI C j i h).inv (C.tensorHom u (C.tensorHom v w))=
    C.comp (C.tensorHom (C.tensorHom u v) w) (mI C p o l).inv:=by
  intro p j o i l h u v w;apply q6 (mI C j i h)
  rw[←mA C,(mI C j i h).inv_hom,mD C,
   ←mA C,C.assoc_nat,mA C,(mI C p o l).inv_hom,mE C]
 have r:C.comp
   (C.comp (mI C b c a).hom (C.comp (C.tensorHom (mB C c b).hom (C.id a)) (mI C c b a).inv))
   (C.tensorHom fB (C.tensorHom fX fY))=
   C.comp (C.tensorHom fX (C.tensorHom fB fY))
    (C.comp (mI C f g e).hom (C.comp (C.tensorHom (mB C g f).hom (C.id e)) (mI C g f e).inv)):=by
  rw[mA C,mA C,d fB fX fY,
   ←mA C (C.tensorHom (mB C c b).hom (C.id a)),
   ←mT C,mD C,C.braiding_nat fB fX,←mE C fY,mT C,
   mA C (C.tensorHom (C.tensorHom fX fB) fY),←mA C (mI C b c a).hom,
   C.assoc_nat fX fB fY,mA C,mE C]
 rw[mA C,mA C,h1,←mA C (C.tensorHom (C.id k) _),
  ←mT C,mD C,mA C (mI C b c a).hom,r,
  ←mA C (mI C f g e).hom,←mE C fA,mT C,
  mA C (C.tensorHom fA _),←mA C (mI C k b (mO C c a)).inv,
  d fA fX (C.tensorHom fB fY),mE C fA,mA C,mA C,mA C]
theorem wg (C:sA) {X:C.Obj}
  (f:C.Hom X C.zeroObj):f=C.zeroHom X C.zeroObj:=
 vd C eQ f (C.zeroHom X C.zeroObj) (fun j=>eQ j)
theorem vc (C:sA) {Y:C.Obj}
  (f:C.Hom C.zeroObj Y):f=C.zeroHom C.zeroObj Y:=
 kk C eQ f (C.zeroHom C.zeroObj Y) (fun i=>eQ i)
def v8 (C:sA) (X:C.Obj):
  kI C.toSmallCat (C.tensorObj C.zeroObj X) C.zeroObj where
 hom:=C.zeroHom _ _
 inv:=C.zeroHom _ _
 hom_inv:=by rw[C.comp_zero,←C.tensor_id];have a:C.id C.zeroObj=C.zeroHom C.zeroObj C.zeroObj:=vc C _;rw[a,C.tensor_zero_left]
 inv_hom:=(wg C _).trans (wg C _).symm
def uw (C:sA) (X:C.Obj):
  kI C.toSmallCat (C.tensorObj X C.zeroObj) C.zeroObj where
 hom:=C.zeroHom _ _
 inv:=C.zeroHom _ _
 hom_inv:=by rw[C.comp_zero,←C.tensor_id];have a:C.id C.zeroObj=C.zeroHom C.zeroObj C.zeroObj:=vc C _;rw[a,C.tensor_zero_right]
 inv_hom:=(wg C _).trans (wg C _).symm
theorem vi (B:cD) {M N P:B.Obj}
  (W:B.Hom M N) (V:B.Hom N P):
  B.pi0Mor (B.comp V W)=0↔B.pi0Mor W=0∧B.pi0Mor V=0:=by
 constructor
 ·intro h;constructor
  ·cases hW:B.pi0Mor W with
   |zero=>rfl
   |succ k=>exact eQ (h ▸ B.compInL W V ⟨0,hW ▸ Nat.succ_pos k⟩)
  ·cases hV:B.pi0Mor V with
   |zero=>rfl
   |succ k=>exact eQ (h ▸ B.compInR W V ⟨0,hV ▸ Nat.succ_pos k⟩)
 ·rintro ⟨hW,hV⟩
  cases hVW : B.pi0Mor (B.comp V W) with
  |zero=>rfl
  |succ k =>
   have a:∀ j,(fun _:Fin (B.pi0Mor W)=>false) (B.tgtMap W j)=
     (fun _:Fin (B.pi0Mor V)=>false) (B.srcMap V j):=fun _=>rfl
   have e:=B.compGlueColor_uniq W V (fun _=>false) (fun _=>false) a
    (fun _=>true) (fun c=>eQ (hW ▸ c)) (fun d=>eQ (hV ▸ d))
   have f:=B.compGlueColor_uniq W V (fun _=>false) (fun _=>false) a
    (fun _=>false) (fun c=>eQ (hW ▸ c)) (fun d=>eQ (hV ▸ d))
   have b:=cF (e.trans f.symm) ⟨0,hVW ▸ Nat.succ_pos k⟩;exact Bool.noConfusion b
theorem ze (B:cD) {M N:B.Obj}
  (W:B.Hom M N) (h:B.pi0Mor W=0):B.pi0Obj M=0:=by
 cases hM : B.pi0Obj M with
 |zero=>rfl
 |succ k=>exact eQ (h ▸ B.srcMap W ⟨0,hM ▸ Nat.succ_pos k⟩)
theorem zo (B:cD) {M N:B.Obj}
  (W:B.Hom M N) (h:B.pi0Mor W=0):B.pi0Obj N=0:=by
 cases hN : B.pi0Obj N with
 |zero=>rfl
 |succ k=>exact eQ (h ▸ B.tgtMap W ⟨0,hN ▸ Nat.succ_pos k⟩)
theorem uj (B:cD)
  {b a:Fin (B.pi0Obj B.unitObj)->Bool} (h:b=a):
  (rU B a).hom=
   homCast (C:=bS B) (cG (rO B B.unitObj) h) rfl
    (rU B b).hom:=by
 subst h;rfl
theorem j5 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  {b a:Fin (B.pi0Mor W)->Bool} (h:b=a):
  B.restrictMor W a=
   homCast (C:=bS B)
    (cG (rO B M) (fE fun i=>cF h (B.srcMap W i)))
    (cG (rO B N) (fE fun j=>cF h (B.tgtMap W j)))
    (B.restrictMor W b):=by
 subst h;rfl
theorem ub (B:cD) (M N:B.Obj)
  {b a:Fin (B.pi0Obj (B.tensorObj M N))->Bool} (h:b=a):
  (rT B M N a).hom=
   homCast (C:=bS B) (cG (rO B (B.tensorObj M N)) h)
    (cY B.tensorObj (cG (rO B M) (cG (splitColorCastL (pT B M N)) h)) (cG (rO B N) (cG (splitColorCastR (pT B M N)) h)))
    (rT B M N b).hom:=by
 subst h;rfl
def z4 (B:cD) (M:B.Obj) (a:B.pi0Obj M=0):
  kI (bS B) M B.unitObj:=
 q2 (ql (rZ B M))
  (q2 (qj (bS B) (cG (rO B M) (fE fun i=>eQ (a ▸ i)))) (B.restrictFalseIso M))
theorem km (B:cD):
  (z4 B B.unitObj B.pi0Obj_unit).hom=B.id B.unitObj:=by
 dsimp only[z4,q2,ql,qj];have a:(fun _:Fin (B.pi0Obj B.unitObj)=>true)=(fun _=>false):=fE fun i=>eQ (B.pi0Obj_unit ▸ i)
 have b:(B.restrictFalseIso B.unitObj).hom=
   homCast (C:=bS B) (cG (rO B B.unitObj) a) rfl
    (rZ B B.unitObj).hom:=by
  rw[B.restrictFalse_unit,uj B a,←B.restrictTrue_unit]
 rw[b,jc,zz,q1,bJ B,
  (rZ B B.unitObj).inv_hom]
theorem ks (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (f:B.pi0Obj M=0) (e:B.pi0Obj N=0) (g:B.pi0Mor W=0):
  B.comp (z4 B N e).hom W=(z4 B M f).hom:=by
 dsimp only[z4,q2,ql,qj];have a:(fun _:Fin (B.pi0Mor W)=>true)=(fun _=>false):=fE fun c=>eQ (g ▸ c)
 have h:B.comp (rZ B N).inv W=
   B.comp (B.restrictMor W (fun _=>true)) (rZ B M).inv:=by
  apply q6 (rZ B N)
  rw[←bA B,(rZ B N).inv_hom,bI B,
   ←bA B,B.restrictTrueIso_nat W,bA B,(rZ B M).inv_hom,bJ B]
 have d:=j5 B W a
 rw[bA B,bA B,h,←bA B (homCast _ _ _),
  zs,←bA B (B.restrictFalseIso N).hom]
 have b:B.comp (B.restrictFalseIso N).hom
   (homCast (C:=bS B) rfl (cG (rO B N) (fE fun j=>eQ (e ▸ j))) (B.restrictMor W (fun _=>true)))=
   B.comp (B.restrictFalseIso M).hom
    (homCast (C:=bS B) rfl (cG (rO B M) (fE fun i=>eQ (f ▸ i))) (B.id _)):=by
  have h1:B.comp (B.restrictFalseIso N).hom (B.restrictMor W (fun _=>false))=
    (B.restrictFalseIso M).hom:=B.restrictFalseIso_nat W
  rw[d,←zz (C:=bS B) rfl
   (cG (rO B M) (fE fun i=>cF a (B.srcMap W i)))
   (cG (rO B N) (fE fun j=>cF a (B.tgtMap W j))) rfl,
   j3] at h1
  have h3:=cG (homCast (C:=bS B)
   (cG (rO B M) (fE fun i=>cF a (B.srcMap W i))).symm rfl) h1
  rw[zz,q1] at h3;rw[h3,vf]
 rw[b,bA B]
theorem k3 (B:cD) (M N:B.Obj)
  (f:B.pi0Obj M=0) (e:B.pi0Obj N=0):
  have g:B.pi0Obj (B.tensorObj M N)=0:=by rw[pT B,f,e]
  B.comp (bE B B.unitObj).hom
   (B.tensorHom (z4 B M f).hom (z4 B N e).hom)=
   (z4 B (B.tensorObj M N) g).hom:=by
 intro g;dsimp only[z4,q2,ql,qj];have a:(fun _:Fin (B.pi0Obj (B.tensorObj M N))=>true)=(fun _=>false):=fE fun i=>eQ (g ▸ i)
 apply qi (rZ B (B.tensorObj M N));rw[bA B (B.comp _ _),(rZ B (B.tensorObj M N)).hom_inv,bJ B];have b:B.comp
   (B.tensorHom (B.comp (B.comp (B.restrictFalseIso M).hom (homCast (C:=bS B) rfl (cG (rO B M) (fE fun i=>eQ (f ▸ i))) (B.id _))) (rZ B M).inv) (B.comp (B.comp (B.restrictFalseIso N).hom (homCast (C:=bS B) rfl (cG (rO B N) (fE fun i=>eQ (e ▸ i))) (B.id _))) (rZ B N).inv))
   (rZ B (B.tensorObj M N)).hom=
   B.comp
    (B.tensorHom (B.comp (B.restrictFalseIso M).hom (homCast (C:=bS B) rfl (cG (rO B M) (fE fun i=>eQ (f ▸ i))) (B.id _))) (B.comp (B.restrictFalseIso N).hom (homCast (C:=bS B) rfl (cG (rO B N) (fE fun i=>eQ (e ▸ i))) (B.id _))))
    (rT B M N (fun _=>true)).hom:=by
  rw[←B.restrictTrue_tensor M N];refine ((bA B _ _ _).symm).trans ?_;congr 1
  rw[←bK B,bA B,(rZ B M).hom_inv,bJ B,
   bA B,(rZ B N).hom_inv,bJ B];rfl
 rw[bA B,b,bK B,
  bA B (B.tensorHom (B.restrictFalseIso M).hom _)]
 have h:=ub B M N a
 have c:B.comp (B.tensorHom
    (homCast (C:=bS B) rfl (cG (rO B M) (fE fun i=>eQ (f ▸ i))) (B.id _))
    (homCast (C:=bS B) rfl (cG (rO B N) (fE fun i=>eQ (e ▸ i))) (B.id _)))
   (rT B M N (fun _=>true)).hom=
   B.comp (rT B M N (fun _=>false)).hom
    (homCast (C:=bS B) rfl (cG (rO B (B.tensorObj M N)) a) (B.id _)):=by
  rw[jd,bY B,zs,h,vf,zz]
 have d:=cG (fun u=>B.comp (bE B B.unitObj).hom
  (B.comp (B.tensorHom (B.restrictFalseIso M).hom (B.restrictFalseIso N).hom) u)) c
 refine d.trans ?_
 calc B.comp (bE B B.unitObj).hom
       (B.comp (B.tensorHom (B.restrictFalseIso M).hom (B.restrictFalseIso N).hom) (B.comp (rT B M N (fun _=>false)).hom (homCast (C:=bS B) rfl (cG (rO B (B.tensorObj M N)) a) (B.id _))))
     = B.comp (B.comp (bE B B.unitObj).hom (B.comp (B.tensorHom (B.restrictFalseIso M).hom (B.restrictFalseIso N).hom) (rT B M N (fun _=>false)).hom))
         (homCast (C:=bS B) rfl (cG (rO B (B.tensorObj M N)) a) (B.id _)):=
         (cG (B.comp (bE B B.unitObj).hom) (bA B _ _ _).symm).trans (bA B _ _ _).symm
   _=B.comp (B.restrictFalseIso (B.tensorObj M N)).hom
         (homCast (C:=bS B) rfl (cG (rO B (B.tensorObj M N)) a) (B.id _)):=by
         rw[B.restrictFalse_tensor M N]
theorem kx {C:SmallCat} {X Y:C.Obj} (h:X=Y):
  homCast (C:=C) h h (C.id X)=C.id Y:=by
 subst h;rfl
theorem kz {C:SmallCat} {X Y Z W:C.Obj}
  (c:X=W) (b:Y=W) (a:Z=W):
  C.comp (homCast (C:=C) b.symm a.symm (C.id W)) (homCast (C:=C) c.symm b.symm (C.id W))=
   homCast (C:=C) c.symm a.symm (C.id W):=by
 subst c;subst b;subst a;exact C.id_comp (C.id _)
def qy (B:cD) (C:sA) (M:B.Obj):C.Obj:=
 match B.pi0Obj M with
 |0=>(cU C)
 |_+1=>C.zeroObj
theorem q4 (B:cD) (C:sA)
  (M:B.Obj) (h:B.pi0Obj M=0):qy B C M=(cU C):=by
 unfold qy;rw[h]
theorem wa (B:cD) (C:sA)
  (M:B.Obj) (h:B.pi0Obj M≠0):qy B C M=C.zeroObj:=by
 unfold qy
 cases hM : B.pi0Obj M with
 |zero=>exact absurd hM h
 |succ _=>rfl
def wu (B:cD) (C:sA) {M N:B.Obj}
  (W:B.Hom M N):C.Hom (qy B C M) (qy B C N):=
 match hW : B.pi0Mor W with
 |0 =>
  homCast (C:=cS C)
   (q4 B C M (ze B W hW)).symm
   (q4 B C N (zo B W hW)).symm
   (C.id (cU C))
 |_+1=>C.zeroHom (qy B C M) (qy B C N)
theorem zi (B:cD) (C:sA) {M N:B.Obj}
  (W:B.Hom M N) (a:B.pi0Mor W=0):
  wu B C W=
   homCast (C:=cS C)
    (q4 B C M (ze B W a)).symm
    (q4 B C N (zo B W a)).symm
    (C.id (cU C)):=by
 unfold wu
 split
 ·rfl
 ·next k hk=>omega
theorem w3 (B:cD) (C:sA) {M N:B.Obj}
  (W:B.Hom M N) (a:B.pi0Mor W≠0):
  wu B C W=C.zeroHom (qy B C M) (qy B C N):=by
 unfold wu
 split
 ·next h0=>exact absurd h0 a
 ·rfl
def yy (B:cD) (C:sA) (M N:B.Obj):
  kI (cS C)
   (cO C (qy B C M) (qy B C N))
   (qy B C (B.tensorObj M N)):=
 match hM : B.pi0Obj M,hN : B.pi0Obj N with
 |0,0 =>
  have d:B.pi0Obj (B.tensorObj M N)=0:=by rw[pT B,hM,hN]
  q2
   (qj (cS C) (cY (cO C) (q4 B C M hM) (q4 B C N hN)))
   (q2 (lU C (cU C)) (qj (cS C) (q4 B C (B.tensorObj M N) d).symm))
 |_+1,_ =>
  have c:B.pi0Obj M≠0:=by omega
  have a:B.pi0Obj (B.tensorObj M N)≠0:=by rw[pT B];omega
  q2
   (qj (cS C) (cG (fun X=>cO C X (qy B C N)) (wa B C M c)))
   (q2 (v8 C (qy B C N)) (qj (cS C) (wa B C (B.tensorObj M N) a).symm))
 |0,_+1 =>
  have b:B.pi0Obj N≠0:=by omega
  have a:B.pi0Obj (B.tensorObj M N)≠0:=by rw[pT B];omega
  q2
   (qj (cS C) (cG (cO C (qy B C M)) (wa B C N b)))
   (q2 (uw C (qy B C M)) (qj (cS C) (wa B C (B.tensorObj M N) a).symm))
theorem z3 (B:cD) (C:sA)
  (M N:B.Obj) (b:B.pi0Obj M=0) (a:B.pi0Obj N=0):
  (yy B C M N).hom=
   homCast (C:=cS C)
    (cY (cO C) (q4 B C M b) (q4 B C N a)).symm
    (q4 B C (B.tensorObj M N) (by rw[pT B,b,a])).symm
    (lU C (cU C)).hom:=by
 unfold yy
 split <;> try omega
 dsimp only[q2,qj];rw[zs,vf,zz]
theorem w7 (B:cD) (C:sA)
  {X:C.Obj} {M:B.Obj} (a:B.pi0Obj M≠0) (f g:C.Hom X (qy B C M)):f=g:=by
 have h:=wa B C M a
 generalize qy B C M=Z at h f g
 subst h;rw[wg C f,wg C g]
theorem k5 (C:SymMonCat)
  {ZM1 ZM2 ZN1 ZN2 ZM ZN:C.Obj}
  (eM1:ZM1=(mU C)) (eM2:ZM2=(mU C))
  (eN1:ZN1=(mU C)) (eN2:ZN2=(mU C))
  (eM:ZM=(mU C)) (eN:ZN=(mU C)):
  C.comp (homCast (C:=mS C) eM.symm eN.symm (C.id (mU C)))
    (homCast (C:=mS C) (cY (mO C) eM1 eM2).symm eM.symm (mL C (mU C)).hom)=
   C.comp (homCast (C:=mS C) (cY (mO C) eN1 eN2).symm eN.symm (mL C (mU C)).hom)
    (C.tensorHom (homCast (C:=mS C) eM1.symm eN1.symm (C.id (mU C))) (homCast (C:=mS C) eM2.symm eN2.symm (C.id (mU C)))):=by
 subst eM1;subst eM2;subst eN1;subst eN2;subst eM;subst eN;simp only[q1,mK C,mD C,mE C]
theorem ky (C:SymMonCat)
  {ZX ZY ZZ ZXY ZYZ ZL ZR:C.Obj}
  (eX:ZX=(mU C)) (eY:ZY=(mU C)) (eZ:ZZ=(mU C))
  (eXY:ZXY=(mU C)) (eYZ:ZYZ=(mU C))
  (eL:ZL=(mU C)) (eR:ZR=(mU C)):
  C.comp (homCast (C:=mS C) eL.symm eR.symm (C.id (mU C)))
    (C.comp (homCast (C:=mS C) (cY (mO C) eXY eZ).symm eL.symm (mL C (mU C)).hom) (C.tensorHom (homCast (C:=mS C) (cY (mO C) eX eY).symm eXY.symm (mL C (mU C)).hom) (C.id ZZ)))=
   C.comp (homCast (C:=mS C) (cY (mO C) eX eYZ).symm eR.symm (mL C (mU C)).hom)
    (C.comp (C.tensorHom (C.id ZX) (homCast (C:=mS C) (cY (mO C) eY eZ).symm eYZ.symm (mL C (mU C)).hom)) (mI C ZX ZY ZZ).hom):=by
 subst eX;subst eY;subst eZ;subst eXY;subst eYZ;subst eL;subst eR;simp only[q1,mD C]
 rw[←mA C,C.leftUnitor_nat (mL C (mU C)).hom,
   mA C,←zx C (mU C) (mU C)]
theorem us (C:SymMonCat)
  {ZI ZX ZIX:C.Obj} (eI:ZI=(mU C)) (eX:ZX=(mU C)) (eIX:ZIX=(mU C)):
  C.comp (homCast (C:=mS C) eIX.symm eX.symm (C.id (mU C)))
    (C.comp (homCast (C:=mS C) (cY (mO C) eI eX).symm eIX.symm (mL C (mU C)).hom) (C.tensorHom (homCast (C:=mS C) rfl eI.symm (C.id (mU C))) (C.id ZX)))=
   (mL C ZX).hom:=by
 subst eI;subst eX;subst eIX;simp only[q1,mK C,mD C,mE C]
theorem uo (C:SymMonCat)
  {ZI ZX ZXI:C.Obj} (eI:ZI=(mU C)) (eX:ZX=(mU C)) (eXI:ZXI=(mU C)):
  C.comp (homCast (C:=mS C) eXI.symm eX.symm (C.id (mU C)))
    (C.comp (homCast (C:=mS C) (cY (mO C) eX eI).symm eXI.symm (mL C (mU C)).hom) (C.tensorHom (C.id ZX) (homCast (C:=mS C) rfl eI.symm (C.id (mU C)))))=
   (mR C ZX).hom:=by
 subst eI;subst eX;subst eXI;simp only[q1,mK C,mD C,mE C];exact za C
theorem ka (C:SymMonCat)
  {ZX ZY ZXY ZYX:C.Obj} (eX:ZX=(mU C)) (eY:ZY=(mU C))
  (eXY:ZXY=(mU C)) (eYX:ZYX=(mU C)):
  C.comp (homCast (C:=mS C) eXY.symm eYX.symm (C.id (mU C)))
    (homCast (C:=mS C) (cY (mO C) eX eY).symm eXY.symm (mL C (mU C)).hom)=
   C.comp (homCast (C:=mS C) (cY (mO C) eY eX).symm eYX.symm (mL C (mU C)).hom)
    (mB C ZX ZY).hom:=by
 subst eX;subst eY;subst eXY;subst eYX;simp only[q1,mD C,mE C,y9 C]
def qu (B:cD) (C:sA):
  sF B.toSymMonCat C.toSymMonCat where
 obj:=qy B C
 map:=wu B C
 map_id M:=by
  cases hM : B.pi0Obj M with
  |zero =>
   have r:B.pi0Mor (B.id M)=0:=(B.pi0Mor_id M).trans hM;rw[zi B C (B.id M) r];exact kx (q4 B C M hM).symm
  |succ k =>exact w7 B C (by omega) _ _
 map_comp {M N P} V W:=by
  cases hVW : B.pi0Mor (B.comp V W) with
  |zero =>
   have ⟨r,hV⟩:=(vi B W V).mp hVW
   rw[zi B C (B.comp V W) hVW,
     zi B C V hV,zi B C W r]
   exact (kz (q4 B C M (ze B W r)) (q4 B C N (zo B W r)) (q4 B C P (zo B V hV))).symm
  |succ k =>
   have j:B.pi0Mor (B.comp V W)≠0:=by omega
   rw[w3 B C (B.comp V W) j]
   cases Nat.decEq (B.pi0Mor W) 0 with
   |isFalse hWne =>rw[w3 B C W hWne,C.comp_zero]
   |isTrue hW0 =>
    have v:B.pi0Mor V≠0:=fun hV0 =>j ((vi B W V).mpr ⟨hW0,hV0⟩)
    rw[w3 B C V v,C.zero_comp]
 unitIso:=qj C.toSmallCat (q4 B C B.unitObj B.pi0Obj_unit).symm
 tensorIso:=yy B C
 tensorIso_nat {o d l c} f g:=by
  cases hN : B.pi0Obj (B.tensorObj d c) with
  |succ k =>exact w7 B C (by omega) _ _
  |zero =>
   have hN12:B.pi0Obj d+B.pi0Obj c=0:=(B.pi0Obj_tensor d c).symm.trans hN;have D:B.pi0Obj d=0:=by omega
   have A:B.pi0Obj c=0:=by omega
   cases hf : B.pi0Mor f with
   |succ k =>
    have u:B.pi0Mor f≠0:=by omega
    have e:B.pi0Mor (B.tensorHom f g)≠0:=by rw[B.pi0Mor_tensor];omega
    rw[w3 B C (B.tensorHom f g) e,
      w3 B C f u,
      C.zero_comp,C.tensor_zero_left,C.comp_zero]
   |zero =>
    cases hg : B.pi0Mor g with
    |succ k =>
     have t:B.pi0Mor g≠0:=by omega
     have e:B.pi0Mor (B.tensorHom f g)≠0:=by rw[B.pi0Mor_tensor];omega
     rw[w3 B C (B.tensorHom f g) e,
       w3 B C g t,
       C.zero_comp,C.tensor_zero_right,C.comp_zero]
    |zero =>
     have F:B.pi0Mor (B.tensorHom f g)=0:=by rw[B.pi0Mor_tensor,hf,hg]
     have x:=ze B f hf;have w:=ze B g hg
     rw[zi B C (B.tensorHom f g) F,
       zi B C f hf,zi B C g hg,
       z3 B C o l x w,
       z3 B C d c D A]
     exact k5 C.toSymMonCat
      (q4 B C o x) (q4 B C l w)
      (q4 B C d D) (q4 B C c A)
      (q4 B C (B.tensorObj o l) (by rw[B.pi0Obj_tensor,x,w]))
      (q4 B C (B.tensorObj d c) hN)
 map_assoc X Y Z:=by
  cases hXYZ : B.pi0Obj (B.tensorObj X (B.tensorObj Y Z)) with
  |succ k=>exact w7 B C (by omega) _ _
  |zero =>
   have s:B.pi0Obj X+(B.pi0Obj Y+B.pi0Obj Z)=0:=by rw[←B.pi0Obj_tensor Y Z,←B.pi0Obj_tensor X (B.tensorObj Y Z),hXYZ]
   have a:B.pi0Obj X=0:=by omega
   have h:B.pi0Obj Y=0:=by omega
   have q:B.pi0Obj Z=0:=by omega
   have p:B.pi0Obj (B.tensorObj X Y)=0:=by rw[B.pi0Obj_tensor,a,h]
   have y:B.pi0Obj (B.tensorObj Y Z)=0:=by rw[B.pi0Obj_tensor,h,q]
   have i:B.pi0Obj (B.tensorObj (B.tensorObj X Y) Z)=0:=by rw[B.pi0Obj_tensor,p,q]
   have b:B.pi0Mor (B.assocIso X Y Z).hom=0:=(B.pi0Mor_assoc X Y Z).trans i
   rw[zi B C (B.assocIso X Y Z).hom b,
     z3 B C (B.tensorObj X Y) Z p q,
     z3 B C X Y a h,
     z3 B C X (B.tensorObj Y Z) a y,
     z3 B C Y Z h q]
   exact ky C.toSymMonCat
    (q4 B C X a) (q4 B C Y h) (q4 B C Z q)
    (q4 B C (B.tensorObj X Y) p) (q4 B C (B.tensorObj Y Z) y)
    (q4 B C (B.tensorObj (B.tensorObj X Y) Z) i)
    (q4 B C (B.tensorObj X (B.tensorObj Y Z)) hXYZ)
 map_leftUnitor X:=by
  cases a : B.pi0Obj X with
  |succ k=>exact w7 B C (by omega) _ _
  |zero =>
   have E:B.pi0Obj (B.tensorObj B.unitObj X)=0:=by rw[B.pi0Obj_tensor,B.pi0Obj_unit,a]
   have b:B.pi0Mor (B.leftUnitor X).hom=0:=(B.pi0Mor_leftUnitor X).trans E
   rw[zi B C (B.leftUnitor X).hom b,
     z3 B C B.unitObj X B.pi0Obj_unit a]
   dsimp only[qj];exact us C.toSymMonCat
    (q4 B C B.unitObj B.pi0Obj_unit)
    (q4 B C X a)
    (q4 B C (B.tensorObj B.unitObj X) E)
 map_rightUnitor X:=by
  cases a : B.pi0Obj X with
  |succ k=>exact w7 B C (by omega) _ _
  |zero =>
   have z:B.pi0Obj (B.tensorObj X B.unitObj)=0:=by rw[B.pi0Obj_tensor,B.pi0Obj_unit,a]
   have b:B.pi0Mor (B.rightUnitor X).hom=0:=(B.pi0Mor_rightUnitor X).trans z
   rw[zi B C (B.rightUnitor X).hom b,
     z3 B C X B.unitObj a B.pi0Obj_unit]
   dsimp only[qj];exact uo C.toSymMonCat
    (q4 B C B.unitObj B.pi0Obj_unit)
    (q4 B C X a)
    (q4 B C (B.tensorObj X B.unitObj) z)
 map_braiding X Y:=by
  cases hYX : B.pi0Obj (B.tensorObj Y X) with
  |succ k=>exact w7 B C (by omega) _ _
  |zero =>
   have s:B.pi0Obj Y+B.pi0Obj X=0:=(B.pi0Obj_tensor Y X).symm.trans hYX;have a:B.pi0Obj X=0:=by omega
   have h:B.pi0Obj Y=0:=by omega
   have p:B.pi0Obj (B.tensorObj X Y)=0:=by rw[B.pi0Obj_tensor,a,h]
   have b:B.pi0Mor (B.braiding X Y).hom=0:=(B.pi0Mor_braiding X Y).trans p
   rw[zi B C (B.braiding X Y).hom b,
     z3 B C X Y a h,
     z3 B C Y X h a]
   exact ka C.toSymMonCat
    (q4 B C X a) (q4 B C Y h)
    (q4 B C (B.tensorObj X Y) p) (q4 B C (B.tensorObj Y X) hYX)
def uz (B:cD) (C:sA):
  sF B.toSymMonCat C.toSymMonCat where
 obj _:=C.unitObj
 map _:=C.id C.unitObj
 map_id _:=rfl
 map_comp _ _:=(C.id_comp _).symm
 unitIso:=zg C.toSmallCat C.unitObj
 tensorIso _ _:=C.leftUnitor C.unitObj
 tensorIso_nat _ _:=by rw[C.tensor_id,C.id_comp,C.comp_id]
 map_assoc _ _ _:=by
  rw[C.id_comp,←C.comp_assoc,C.leftUnitor_nat (C.leftUnitor C.unitObj).hom,
   C.comp_assoc,←zx C.toSymMonCat C.unitObj C.unitObj]
 map_leftUnitor _:=by dsimp only[zg];rw[C.tensor_id,C.id_comp,C.comp_id]
 map_rightUnitor _:=by dsimp only[zg];rw[C.tensor_id,C.id_comp,C.comp_id];exact za C.toSymMonCat
 map_braiding _ _:=by rw[C.id_comp,y9 C.toSymMonCat,C.comp_id]
theorem vn (C:SymMonCat)
  {f c e b d a:C.Obj}
  (i:C.Hom f c) (h:C.Hom e b) (g:C.Hom d a):
  C.comp (mI C c b a).inv (C.tensorHom i (C.tensorHom h g))=
   C.comp (C.tensorHom (C.tensorHom i h) g) (mI C f e d).inv:=by
 apply q6 (mI C c b a)
 rw[←mA C,(mI C c b a).inv_hom,mD C,
  ←mA C,C.assoc_nat,mA C,(mI C f e d).inv_hom,mE C]
theorem jg (C:SymMonCat) (W X Y Z:C.Obj):
  C.comp (mI C (mO C W X) Y Z).inv (mI C W X (mO C Y Z)).inv=
   C.comp (C.tensorHom (mI C W X Y).inv (C.id Z))
    (C.comp (mI C W (mO C X Y) Z).inv (C.tensorHom (C.id W) (mI C X Y Z).inv)):=by
 let a:=q2 (mI C (mO C W X) Y Z) (mI C W X (mO C Y Z))
 have h1:C.comp a.hom (C.comp (mI C (mO C W X) Y Z).inv (mI C W X (mO C Y Z)).inv)=
   C.id _:=a.inv_hom
 have h2:C.comp a.hom
   (C.comp (C.tensorHom (mI C W X Y).inv (C.id Z)) (C.comp (mI C W (mO C X Y) Z).inv (C.tensorHom (C.id W) (mI C X Y Z).inv)))=
   C.id _:=by
  have b:a.hom=C.comp (mI C W X (mO C Y Z)).hom (mI C (mO C W X) Y Z).hom:=rfl
  rw[b,C.pentagon W X Y Z,mA C,mA C,
   ←mA C (C.tensorHom (mI C W X Y).hom (C.id Z)),
   ←mT C,(mI C W X Y).inv_hom,mD C,mK C,mD C,
   ←mA C (mI C W (mO C X Y) Z).hom,(mI C W (mO C X Y) Z).inv_hom,mD C,
   ←mT C,mD C,(mI C X Y Z).inv_hom,mK C]
 exact q6 a (h1.trans h2.symm)
theorem k7 (C:SymMonCat) (X Y Z:C.Obj):
  C.comp (mI C Z X Y).inv
    (C.comp (mB C (mO C X Y) Z).hom (mI C X Y Z).inv)=
   C.comp (C.tensorHom (mB C X Z).hom (C.id Y))
    (C.comp (mI C X Z Y).inv (C.tensorHom (C.id X) (mB C Y Z).hom)):=by
 have h1:C.comp
   (C.comp (mI C X Y Z).hom (C.comp (mB C Z (mO C X Y)).hom (mI C Z X Y).hom))
   (C.comp (mI C Z X Y).inv (C.comp (mB C (mO C X Y) Z).hom (mI C X Y Z).inv))=
   C.id (mO C X (mO C Y Z)):=by
  rw[mA C,mA C,←mA C (mI C Z X Y).hom,
   (mI C Z X Y).inv_hom,mD C,
   ←mA C (mB C Z (mO C X Y)).hom,C.braiding_inv,mD C,
   (mI C X Y Z).inv_hom]
 have h2:C.comp
   (C.comp (C.tensorHom (C.id X) (mB C Z Y).hom) (C.comp (mI C X Z Y).hom (C.tensorHom (mB C Z X).hom (C.id Y))))
   (C.comp (C.tensorHom (mB C X Z).hom (C.id Y)) (C.comp (mI C X Z Y).inv (C.tensorHom (C.id X) (mB C Y Z).hom)))=
   C.id (mO C X (mO C Y Z)):=by
  rw[mA C,mA C,
   ←mA C (C.tensorHom (mB C Z X).hom (C.id Y)),
   ←mT C,C.braiding_inv,mD C,mK C,mD C,
   ←mA C (mI C X Z Y).hom,(mI C X Z Y).inv_hom,mD C,
   ←mT C,mD C,C.braiding_inv,mK C]
 let e:=q2 (mI C Z X Y)
  (q2 (mB C Z (mO C X Y)) (mI C X Y Z))
 have a:C.comp e.hom
   (C.comp (mI C Z X Y).inv (C.comp (mB C (mO C X Y) Z).hom (mI C X Y Z).inv))=
   C.comp e.hom
    (C.comp (C.tensorHom (mB C X Z).hom (C.id Y)) (C.comp (mI C X Z Y).inv (C.tensorHom (C.id X) (mB C Y Z).hom))):=by
  have b:e.hom=C.comp (mI C X Y Z).hom
    (C.comp (mB C Z (mO C X Y)).hom (mI C Z X Y).hom):=by
   dsimp only[e,q2];rw[mA C]
  rw[b,h1,C.hexagon Z X Y,h2]
 exact q6 e a
theorem zl (C:SymMonCat) {X c a b:C.Obj}
  (g:C.Hom a b) (f:C.Hom c a):
  C.tensorHom (C.id X) (C.comp g f)=C.comp (C.tensorHom (C.id X) g) (C.tensorHom (C.id X) f):=by
 rw[←mT C,mD C]
theorem zv (C:SymMonCat) {c a b Y:C.Obj}
  (g:C.Hom a b) (f:C.Hom c a):
  C.tensorHom (C.comp g f) (C.id Y)=C.comp (C.tensorHom g (C.id Y)) (C.tensorHom f (C.id Y)):=by
 rw[←mT C,mD C]
theorem wn (C:SymMonCat) (A B:C.Obj):
  C.comp (C.tensorHom (mL C A).hom (mL C B).hom)
    (C.comp (qt C (mU C) (mU C) A B).hom (C.tensorHom (mL C (mU C)).inv (C.id (mO C A B))))=
   (mL C (mO C A B)).hom:=by
 dsimp only[qt,q2,qg,zg,ql];have h1:C.comp (C.tensorHom (mL C A).hom (mL C B).hom)
   (mI C (mU C) A (mO C (mU C) B)).inv=
   C.comp (mL C (mO C A B)).hom
    (C.tensorHom (C.id (mU C)) (C.tensorHom (C.id A) (mL C B).hom)):=by
  apply qi (mI C (mU C) A (mO C (mU C) B))
  rw[mA C,(mI C (mU C) A (mO C (mU C) B)).hom_inv,mE C,
   mA C,←C.assoc_nat (C.id (mU C)) (C.id A) (mL C B).hom,
   ←mA C,zx,←mT C,mK C,mE C,mD C]
 have h2:C.comp (C.tensorHom (C.id A) (mL C B).hom)
   (C.comp (mI C A (mU C) B).hom (C.comp (C.tensorHom (mB C (mU C) A).hom (C.id B)) (mI C (mU C) A B).inv))=
   (mL C (mO C A B)).hom:=by
  rw[←mA C (C.tensorHom (C.id A) (mL C B).hom),
   C.triangle,←mA C,←mT C,mD C,y4]
  apply qi (mI C (mU C) A B);rw[mA C,(mI C (mU C) A B).hom_inv,mE C,zx]
 simp only[mA C];rw[←mA C (C.tensorHom (mL C A).hom (mL C B).hom),h1];simp only[mA C]
 rw[←mA C (C.tensorHom (C.id (mU C)) (C.tensorHom (C.id A) (mL C B).hom)),
  ←mT C,mD C,h2,
  ←mA C (C.tensorHom (C.id (mU C)) (mL C (mO C A B)).hom),
  C.triangle,←mT C,mD C,
  ←za C,(mL C (mU C)).inv_hom,
  mK C,mE C]
theorem va (C:SymMonCat) (A B:C.Obj):
  C.comp (C.tensorHom (mR C A).hom (mR C B).hom)
    (C.comp (qt C A B (mU C) (mU C)).hom (C.tensorHom (C.id (mO C A B)) (mL C (mU C)).inv))=
   (mR C (mO C A B)).hom:=by
 dsimp only[qt,q2,qg,zg,ql];have h1:C.comp (C.tensorHom (mR C A).hom (mR C B).hom)
   (mI C A (mU C) (mO C B (mU C))).inv=
   C.comp (C.tensorHom (C.id A) (mL C B).hom)
    (C.tensorHom (C.id A) (C.tensorHom (C.id (mU C)) (mR C B).hom)):=by
  apply qi (mI C A (mU C) (mO C B (mU C)))
  rw[mA C,(mI C A (mU C) (mO C B (mU C))).hom_inv,mE C,
   mA C,←mA C (C.tensorHom (C.id A) (mL C B).hom),
   ←mT C,mD C,C.leftUnitor_nat,zl,
   mA C,C.triangle,←mT C,mE C,mD C]
 have a:C.comp (mL C B).hom
   (C.comp (C.tensorHom (C.id (mU C)) (mR C B).hom) (C.comp (mI C (mU C) B (mU C)).hom (C.comp (C.tensorHom (mB C B (mU C)).hom (C.id (mU C))) (mI C B (mU C) (mU C)).inv)))=
   C.comp (mR C B).hom (C.tensorHom (C.id B) (mL C (mU C)).hom):=by
  apply qi (mI C B (mU C) (mU C));simp only[mA C]
  rw[(mI C B (mU C) (mU C)).hom_inv,mE C,
   ←mA C (mL C B).hom,C.leftUnitor_nat,mA C,
   ←mA C (mL C (mO C B (mU C))).hom,
   zx,←mT C,mD C,yk,
   ←mA C (mR C B).hom,C.rightUnitor_nat,mA C,
   C.triangle,←C.rightUnitor_nat]
 simp only[mA C];rw[←mA C (C.tensorHom (mR C A).hom (mR C B).hom),h1];simp only[mA C]
 rw[←mA C (C.tensorHom (C.id A) (C.tensorHom (C.id (mU C)) (mR C B).hom)),
  ←mT C,mD C,←mA C (C.tensorHom (C.id A) (mL C B).hom),
  ←mT C,mD C,a,zl,mA C,
  ←mA C (C.tensorHom (C.id A) (C.tensorHom (C.id B) (mL C (mU C)).hom)),
  ←C.assoc_nat (C.id A) (C.id B) (mL C (mU C)).hom,mK C,
  mA C,←mT C,mD C,(mL C (mU C)).inv_hom,
  mK C,mE C,←uy C A B,
  mA C,(mI C A B (mU C)).hom_inv,mE C]
theorem yn (C:SymMonCat) (A B X Y:C.Obj):
  C.comp (C.tensorHom (mB C A X).hom (mB C B Y).hom) (qt C A B X Y).hom=
   C.comp (qt C X Y A B).hom (mB C (mO C A B) (mO C X Y)).hom:=by
 have f:(mB C (mO C A B) (mO C X Y)).hom=
   C.comp (mI C (mO C X Y) A B).hom
    (C.comp (C.tensorHom (mB C A (mO C X Y)).hom (C.id B)) (C.comp (mI C A (mO C X Y) B).inv (C.comp (C.tensorHom (C.id A) (mB C B (mO C X Y)).hom) (mI C A B (mO C X Y)).hom))):=by
  have e:=k7 C A B (mO C X Y);apply q6 (ql (mI C (mO C X Y) A B));apply qi (ql (mI C A B (mO C X Y)));dsimp only[ql];simp only[mA C]
  rw[e,(mI C A B (mO C X Y)).inv_hom,mE C,
   ←mA C (mI C (mO C X Y) A B).inv,
   (mI C (mO C X Y) A B).hom_inv,mD C]
 have c:C.comp (C.tensorHom (C.id X) (mB C B Y).hom)
   (C.comp (mI C X B Y).hom (C.comp (C.tensorHom (mB C B X).hom (C.id Y)) (mI C B X Y).inv))=
   C.comp (mI C X Y B).hom (mB C B (mO C X Y)).hom:=by
  apply qi (mI C B X Y);simp only[mA C];rw[(mI C B X Y).hom_inv,mE C,←C.hexagon B X Y]
 have g:C.comp (C.tensorHom (mB C A X).hom (mB C B Y).hom) (qt C A B X Y).hom=
   C.comp (C.tensorHom (mB C A X).hom (C.id (mO C Y B)))
    (C.comp (mI C A X (mO C Y B)).inv (C.comp (C.tensorHom (C.id A) (mI C X Y B).hom) (C.comp (C.tensorHom (C.id A) (mB C B (mO C X Y)).hom) (mI C A B (mO C X Y)).hom))):=by
  dsimp only[qt,q2,qg,zg,ql];have a:C.tensorHom (mB C A X).hom (mB C B Y).hom=
    C.comp (C.tensorHom (mB C A X).hom (C.id (mO C Y B)))
     (C.tensorHom (C.id (mO C A X)) (mB C B Y).hom):=by
   rw[←mT C,mE C,mD C]
  rw[a];simp only[mA C]
  rw[←mA C (C.tensorHom (C.id (mO C A X)) (mB C B Y).hom),
   ←mK C A X,←vn C (C.id A) (C.id X) (mB C B Y).hom]
  simp only[mA C]
  rw[←mA C (C.tensorHom (C.id A) (C.tensorHom (C.id X) (mB C B Y).hom)),
   ←mT C,mD C,c,zl]
  simp only[mA C]
 rw[g,f];have b:C.comp (C.tensorHom (mB C A X).hom (C.id (mO C Y B)))
   (C.comp (mI C A X (mO C Y B)).inv (C.tensorHom (C.id A) (mI C X Y B).hom))=
   C.comp (qt C X Y A B).hom
    (C.comp (mI C (mO C X Y) A B).hom (C.comp (C.tensorHom (mB C A (mO C X Y)).hom (C.id B)) (mI C A (mO C X Y) B).inv)):=by
  apply qi (mI C A (mO C X Y) B);simp only[mA C];rw[(mI C A (mO C X Y) B).hom_inv,mE C];apply q6 (mI C X A (mO C Y B));dsimp only[qt,q2,qg,zg,ql];simp only[mA C]
  rw[←mA C (mI C X A (mO C Y B)).hom (mI C X A (mO C Y B)).inv,
   (mI C X A (mO C Y B)).inv_hom,mD C]
  rw[←mA C (mI C X Y (mO C A B)).hom (mI C (mO C X Y) A B).hom,
   C.pentagon X Y A B]
  simp only[mA C]
  rw[←mA C (C.tensorHom (C.id X) _) (C.tensorHom (C.id X) (mI C Y A B).hom),
   ←mT C,mD C,mA C,mA C,(mI C Y A B).hom_inv,mE C]
  have d:C.comp (mI C X Y A).hom (mB C A (mO C X Y)).hom=
    C.comp (C.tensorHom (C.id X) (mB C A Y).hom)
     (C.comp (mI C X A Y).hom (C.comp (C.tensorHom (mB C A X).hom (C.id Y)) (mI C A X Y).inv)):=by
   apply qi (mI C A X Y);simp only[mA C];rw[(mI C A X Y).hom_inv,mE C,C.hexagon A X Y]
  rw[←mT C,mD C,d,zv,zv,zv]
  rw[←mA C (mI C X (mO C Y A) B).hom (C.tensorHom (C.tensorHom (C.id X) (mB C A Y).hom) (C.id B)),
   C.assoc_nat (C.id X) (mB C A Y).hom (C.id B)]
  simp only[mA C]
  rw[←mA C (C.tensorHom (C.id X) _) (C.tensorHom (C.id X) _),
   ←mT C,mD C,mA C,
   ←mT C,C.braiding_inv,mD C,mK C,mE C]
  rw[←mA C (C.tensorHom (C.id X) (mI C A Y B).hom),
   ←mA C (C.comp (C.tensorHom (C.id X) (mI C A Y B).hom) _),
   mA C (C.tensorHom (C.id X) (mI C A Y B).hom),
   ←C.pentagon X A Y B]
  simp only[mA C]
  rw[←mA C (mI C (mO C X A) Y B).hom (C.tensorHom (C.tensorHom (mB C A X).hom (C.id Y)) (C.id B)),
   C.assoc_nat (mB C A X).hom (C.id Y) (C.id B),mK C,
   mA C (C.tensorHom (mB C A X).hom (C.id (mO C Y B)))]
  congr 1;congr 1;apply q6 (mI C A X (mO C Y B))
  rw[←mA C (mI C A X (mO C Y B)).hom (mI C A X (mO C Y B)).inv,
   (mI C A X (mO C Y B)).inv_hom,mD C]
  apply qi (qg C (mI C A X Y) (zg (mS C) B));dsimp only[qg,zg];simp only[mA C];rw[←mT C,(mI C A X Y).hom_inv,mD C,mK C,mE C];exact (C.pentagon A X Y B).symm
 calc C.comp (C.tensorHom (mB C A X).hom (C.id (mO C Y B)))
       (C.comp (mI C A X (mO C Y B)).inv (C.comp (C.tensorHom (C.id A) (mI C X Y B).hom) (C.comp (C.tensorHom (C.id A) (mB C B (mO C X Y)).hom) (mI C A B (mO C X Y)).hom)))
     = C.comp (C.comp (C.tensorHom (mB C A X).hom (C.id (mO C Y B))) (C.comp (mI C A X (mO C Y B)).inv (C.tensorHom (C.id A) (mI C X Y B).hom)))
         (C.comp (C.tensorHom (C.id A) (mB C B (mO C X Y)).hom) (mI C A B (mO C X Y)).hom):=by simp only[mA C]
   _=C.comp (C.comp (qt C X Y A B).hom (C.comp (mI C (mO C X Y) A B).hom (C.comp (C.tensorHom (mB C A (mO C X Y)).hom (C.id B)) (mI C A (mO C X Y) B).inv)))
         (C.comp (C.tensorHom (C.id A) (mB C B (mO C X Y)).hom) (mI C A B (mO C X Y)).hom):=by rw[b]
   _=_:=by simp only[mA C]
def vz (C:SymMonCat) (B X Y:C.Obj):
  C.Hom (mO C B (mO C X Y)) (mO C X (mO C B Y)):=
 C.comp (mI C X B Y).hom
  (C.comp (C.tensorHom (mB C B X).hom (C.id Y)) (mI C B X Y).inv)
theorem a8 (C:SymMonCat) {f c e b d a:C.Obj}
  (fB:C.Hom f c) (fX:C.Hom e b) (fY:C.Hom d a):
  C.comp (vz C c b a) (C.tensorHom fB (C.tensorHom fX fY))=
   C.comp (C.tensorHom fX (C.tensorHom fB fY)) (vz C f e d):=by
 dsimp only[vz];simp only[mA C]
 rw[vn C fB fX fY,
  ←mA C (C.tensorHom (mB C c b).hom (C.id a)),
  ←mT C,mD C,C.braiding_nat fB fX,←mE C fY,mT C,
  mA C (C.tensorHom (C.tensorHom fX fB) fY),←mA C (mI C b c a).hom,
  C.assoc_nat fX fB fY,mA C,mE C]
theorem j7 (C:SymMonCat) (B b a Y:C.Obj):
  vz C B (mO C b a) Y=
   C.comp (mI C b a (mO C B Y)).inv
    (C.comp (C.tensorHom (C.id b) (vz C B a Y)) (C.comp (vz C B b (mO C a Y)) (C.tensorHom (C.id B) (mI C b a Y).hom))):=by
 apply q6 (mI C b a (mO C B Y));apply qi (mI C B (mO C b a) Y);dsimp only[vz];simp only[mA C]
 rw[←mA C (mI C b a (mO C B Y)).hom (mI C b a (mO C B Y)).inv,
  (mI C b a (mO C B Y)).inv_hom,mD C,
  (mI C B (mO C b a) Y).hom_inv,mE C]
 rw[←mA C (mI C b a (mO C B Y)).hom (mI C (mO C b a) B Y).hom,
  C.pentagon b a B Y]
 simp only[mA C];have c:C.comp (mI C B b (mO C a Y)).inv
   (C.comp (C.tensorHom (C.id B) (mI C b a Y).hom) (mI C B (mO C b a) Y).hom)=
   C.comp (mI C (mO C B b) a Y).hom (C.tensorHom (mI C B b a).inv (C.id Y)):=by
  apply q6 (mI C B b (mO C a Y));apply qi (qg C (mI C B b a) (zg (mS C) Y));dsimp only[qg,zg];simp only[mA C]
  rw[←mA C (mI C B b (mO C a Y)).hom (mI C B b (mO C a Y)).inv,
   (mI C B b (mO C a Y)).inv_hom,mD C,
   ←mT C,(mI C B b a).hom_inv,mD C,mK C,mE C]
  exact (C.pentagon B b a Y).symm
 rw[c]
 rw[←mA C (C.tensorHom (mB C B b).hom (C.id (mO C a Y))),
  ←mK C a Y,←C.assoc_nat (mB C B b).hom (C.id a) (C.id Y)]
 simp only[mA C]
 rw[←mA C (mI C b B (mO C a Y)).hom (mI C (mO C b B) a Y).hom,
  C.pentagon b B a Y]
 simp only[mA C];rw[zl,zl];simp only[mA C]
 rw[←mA C (C.tensorHom (C.id b) (mI C B a Y).inv) (C.tensorHom (C.id b) (mI C B a Y).hom),
  ←zl,(mI C B a Y).hom_inv,mK C,mD C]
 rw[←mA C (C.tensorHom (C.id b) (C.tensorHom (mB C B a).hom (C.id Y)))
   (mI C b (mO C B a) Y).hom,
  ←C.assoc_nat (C.id b) (mB C B a).hom (C.id Y)]
 simp only[mA C];congr 1;congr 1;rw[←zv,←zv,←zv,←zv];congr 1;apply qi (mI C B b a);simp only[mA C];rw[(mI C B b a).hom_inv,mE C];exact C.hexagon B b a
theorem jf (C:SymMonCat) (b a X Y:C.Obj):
  vz C (mO C b a) X Y=
   C.comp (C.tensorHom (C.id X) (mI C b a Y).inv)
    (C.comp (vz C b X (mO C a Y)) (C.comp (C.tensorHom (C.id b) (vz C a X Y)) (mI C b a (mO C X Y)).hom)):=by
 apply qi (ql (mI C b a (mO C X Y)));dsimp only[vz,ql];simp only[mA C];rw[(mI C b a (mO C X Y)).inv_hom,mE C];apply q6 (qg C (zg (mS C) X) (mI C b a Y));dsimp only[qg,zg]
 rw[←mA C (C.tensorHom (C.id X) (mI C b a Y).hom)
   (C.tensorHom (C.id X) (mI C b a Y).inv),
  ←mT C,mD C,(mI C b a Y).inv_hom,mK C,mD C]
 have d:C.comp (C.tensorHom (C.id X) (mI C b a Y).hom)
   (mI C X (mO C b a) Y).hom=
   C.comp (mI C X b (mO C a Y)).hom
    (C.comp (mI C (mO C X b) a Y).hom (C.tensorHom (mI C X b a).inv (C.id Y))):=by
  apply qi (qg C (mI C X b a) (zg (mS C) Y));dsimp only[qg,zg];simp only[mA C];rw[←mT C,(mI C X b a).hom_inv,mD C,mK C,mE C];exact (C.pentagon X b a Y).symm
 rw[←mA C (C.tensorHom (C.id X) (mI C b a Y).hom),d];simp only[mA C];congr 1;rw[jg C b a X Y]
 rw[←mA C (C.tensorHom (mI C X b a).inv (C.id Y))
   (C.tensorHom (mB C (mO C b a) X).hom (C.id Y)),
  ←mT C,mD C,
  ←mA C (C.tensorHom (C.comp (mI C X b a).inv (mB C (mO C b a) X).hom) (C.id Y))
   (C.tensorHom (mI C b a X).inv (C.id Y)),
  ←mT C,mD C,mA C,k7 C b a X,
  zv,zv]
 simp only[mA C]
 rw[←mA C (mI C (mO C X b) a Y).hom
   (C.tensorHom (C.tensorHom (mB C b X).hom (C.id a)) (C.id Y)),
  C.assoc_nat (mB C b X).hom (C.id a) (C.id Y),mK C]
 simp only[mA C];congr 1;have c:C.comp (mI C (mO C b X) a Y).hom
   (C.tensorHom (mI C b X a).inv (C.id Y))=
   C.comp (mI C b X (mO C a Y)).inv
    (C.comp (C.tensorHom (C.id b) (mI C X a Y).hom) (mI C b (mO C X a) Y).hom):=by
  apply q6 (mI C b X (mO C a Y));apply qi (qg C (mI C b X a) (zg (mS C) Y));dsimp only[qg,zg];simp only[mA C]
  rw[←mA C (mI C b X (mO C a Y)).hom (mI C b X (mO C a Y)).inv,
   (mI C b X (mO C a Y)).inv_hom,mD C,
   ←mT C,(mI C b X a).hom_inv,mD C,mK C,mE C]
  exact C.pentagon b X a Y
 rw[←mA C (mI C (mO C b X) a Y).hom (C.tensorHom (mI C b X a).inv (C.id Y)),
  c]
 simp only[mA C]
 rw[←mA C (mI C b (mO C X a) Y).hom
   (C.tensorHom (C.tensorHom (C.id b) (mB C a X).hom) (C.id Y)),
  C.assoc_nat (C.id b) (mB C a X).hom (C.id Y)]
 simp only[mA C]
 rw[←mA C (mI C b (mO C a X) Y).hom (mI C b (mO C a X) Y).inv,
  (mI C b (mO C a X) Y).inv_hom,mD C,
  zl,zl]
theorem a7 (C:SymMonCat) (A B X Y U V:C.Obj):
  C.comp (C.tensorHom (mI C A X U).hom (mI C B Y V).hom)
    (C.comp (qt C (mO C A X) (mO C B Y) U V).hom (C.tensorHom (qt C A B X Y).hom (C.id (mO C U V))))=
   C.comp (qt C A B (mO C X U) (mO C Y V)).hom
    (C.comp (C.tensorHom (C.id (mO C A B)) (qt C X Y U V).hom) (mI C (mO C A B) (mO C X Y) (mO C U V)).hom):=by
 apply q6 (mI C A (mO C X U) (mO C B (mO C Y V)));have b:∀ P Q R S,(qt C P Q R S).hom=
   C.comp (mI C P R (mO C Q S)).inv
    (C.comp (C.tensorHom (C.id P) (vz C Q R S)) (mI C P Q (mO C R S)).hom):=by
  intro P Q R S;dsimp only[qt,q2,qg,zg,ql,vz];simp only[mA C]
 rw[b (mO C A X) (mO C B Y) U V,b A B X Y,
   b A B (mO C X U) (mO C Y V),b X Y U V]
 simp only[mA C]
 rw[←mA C (mI C A (mO C X U) (mO C B (mO C Y V))).hom
   (mI C A (mO C X U) (mO C B (mO C Y V))).inv,
  (mI C A (mO C X U) (mO C B (mO C Y V))).inv_hom,mD C]
 rw[←mA C (mI C A B (mO C (mO C X U) (mO C Y V))).hom,
  ←mK C A B,C.assoc_nat (C.id A) (C.id B)]
 simp only[mA C];rw[C.pentagon A B (mO C X Y) (mO C U V)];have f:C.comp (mI C A (mO C X U) (mO C B (mO C Y V))).hom
   (C.comp (C.tensorHom (mI C A X U).hom (mI C B Y V).hom) (mI C (mO C A X) U (mO C (mO C B Y) V)).inv)=
   C.comp (C.tensorHom (C.id A) (C.tensorHom (C.id (mO C X U)) (mI C B Y V).hom))
    (C.comp (C.tensorHom (C.id A) (mI C X U (mO C (mO C B Y) V)).inv) (mI C A X (mO C U (mO C (mO C B Y) V))).hom):=by
  have d:C.tensorHom (mI C A X U).hom (mI C B Y V).hom=
    C.comp (C.tensorHom (C.id (mO C A (mO C X U))) (mI C B Y V).hom)
     (C.tensorHom (mI C A X U).hom (C.id (mO C (mO C B Y) V))):=by
   rw[←mT C,mD C,mE C]
  rw[d];simp only[mA C]
  rw[←mA C (mI C A (mO C X U) (mO C B (mO C Y V))).hom,
   ←mK C A (mO C X U),C.assoc_nat (C.id A) (C.id (mO C X U)) (mI C B Y V).hom]
  simp only[mA C];congr 1;apply qi (mI C (mO C A X) U (mO C (mO C B Y) V));apply q6 (qg C (zg (mS C) A) (mI C X U (mO C (mO C B Y) V)));dsimp only[qg,zg];simp only[mA C]
  rw[(mI C (mO C A X) U (mO C (mO C B Y) V)).hom_inv,mE C,
   ←mA C (C.tensorHom (C.id A) (mI C X U (mO C (mO C B Y) V)).hom)
    (C.tensorHom (C.id A) (mI C X U (mO C (mO C B Y) V)).inv),
   ←mT C,mD C,(mI C X U (mO C (mO C B Y) V)).inv_hom,mK C,mD C]
  exact (C.pentagon A X U (mO C (mO C B Y) V)).symm
 rw[←mA C (mI C A (mO C X U) (mO C B (mO C Y V))).hom,
  ←mA C (C.comp (mI C A (mO C X U) (mO C B (mO C Y V))).hom _),
  mA C (mI C A (mO C X U) (mO C B (mO C Y V))).hom,
  f]
 simp only[mA C]
 rw[←mA C (mI C A X (mO C U (mO C (mO C B Y) V))).hom
   (C.tensorHom (C.id (mO C A X)) (vz C (mO C B Y) U V)),
  ←mK C A X,C.assoc_nat (C.id A) (C.id X) (vz C (mO C B Y) U V)]
 simp only[mA C];rw[zv,zv];have e:C.comp (mI C A X (mO C (mO C B Y) (mO C U V))).hom
   (C.comp (mI C (mO C A X) (mO C B Y) (mO C U V)).hom (C.tensorHom (mI C A X (mO C B Y)).inv (C.id (mO C U V))))=
   C.comp (C.tensorHom (C.id A) (mI C X (mO C B Y) (mO C U V)).hom)
    (mI C A (mO C X (mO C B Y)) (mO C U V)).hom:=by
  rw[←mA C,C.pentagon A X (mO C B Y) (mO C U V)];simp only[mA C];rw[←mT C,(mI C A X (mO C B Y)).inv_hom,mD C,mK C,mE C]
 rw[←mA C (mI C A X (mO C (mO C B Y) (mO C U V))).hom,
  ←mA C (C.comp (mI C A X (mO C (mO C B Y) (mO C U V))).hom _),
  mA C (mI C A X (mO C (mO C B Y) (mO C U V))).hom,
  e]
 simp only[mA C]
 rw[←mA C (mI C A (mO C X (mO C B Y)) (mO C U V)).hom
   (C.tensorHom (C.tensorHom (C.id A) (vz C B X Y)) (C.id (mO C U V))),
  C.assoc_nat (C.id A) (vz C B X Y) (C.id (mO C U V))]
 simp only[mA C];have a:
   C.comp (C.tensorHom (C.id (mO C X U)) (mI C B Y V).hom)
    (C.comp (mI C X U (mO C (mO C B Y) V)).inv (C.comp (C.tensorHom (C.id X) (vz C (mO C B Y) U V)) (C.comp (mI C X (mO C B Y) (mO C U V)).hom (C.tensorHom (vz C B X Y) (C.id (mO C U V))))))=
   C.comp (vz C B (mO C X U) (mO C Y V))
    (C.comp (C.tensorHom (C.id B) (C.comp (mI C X U (mO C Y V)).inv (C.comp (C.tensorHom (C.id X) (vz C Y U V)) (mI C X Y (mO C U V)).hom))) (mI C B (mO C X Y) (mO C U V)).hom):=by
  rw[jf C B Y U V,j7 C B X U (mO C Y V)];rw[zl,zl,zl];simp only[mA C]
  rw[←mA C (C.tensorHom (C.id (mO C X U)) (mI C B Y V).hom),
   ←mK C X U,←vn C (C.id X) (C.id U) (mI C B Y V).hom]
  simp only[mA C]
  rw[←mA C (C.tensorHom (C.id X) (C.tensorHom (C.id U) (mI C B Y V).hom))
    (C.tensorHom (C.id X) (C.tensorHom (C.id U) (mI C B Y V).inv)),
   ←mT C,mD C,←mT C,mD C,(mI C B Y V).inv_hom,
   mK C,mK C,mD C]
  rw[zl,zl];simp only[mA C]
  rw[←mA C (C.tensorHom (C.id B) (mI C X U (mO C Y V)).hom)
    (C.tensorHom (C.id B) (mI C X U (mO C Y V)).inv),
   ←mT C,mD C,(mI C X U (mO C Y V)).inv_hom,mK C,mD C]
  congr 1;congr 1
  rw[←mA C (vz C B X (mO C U (mO C Y V)))
    (C.tensorHom (C.id B) (C.tensorHom (C.id X) (vz C Y U V))),
   a8 C (C.id B) (C.id X) (vz C Y U V)]
  simp only[mA C];congr 1;dsimp only[vz];rw[zv,zv];simp only[mA C]
  rw[←mA C (C.tensorHom (C.id X) (mI C B Y (mO C U V)).hom),
   ←mA C (C.comp (C.tensorHom (C.id X) (mI C B Y (mO C U V)).hom) _),
   mA C (C.tensorHom (C.id X) (mI C B Y (mO C U V)).hom),
   ←C.pentagon X B Y (mO C U V)]
  simp only[mA C];congr 1
  rw[←mA C (mI C (mO C X B) Y (mO C U V)).hom
    (C.tensorHom (C.tensorHom (mB C B X).hom (C.id Y)) (C.id (mO C U V))),
   C.assoc_nat (mB C B X).hom (C.id Y) (C.id (mO C U V)),mK C]
  simp only[mA C];congr 1;apply q6 (mI C B X (mO C Y (mO C U V)));apply qi (qg C (mI C B X Y) (zg (mS C) (mO C U V)));dsimp only[qg,zg];simp only[mA C]
  rw[←mA C (mI C B X (mO C Y (mO C U V))).hom
    (mI C B X (mO C Y (mO C U V))).inv,
   (mI C B X (mO C Y (mO C U V))).inv_hom,mD C,
   ←mT C,(mI C B X Y).hom_inv,mD C,mK C,mE C]
  exact C.pentagon B X Y (mO C U V)
 have c:=cG (fun u=>C.comp (C.tensorHom (C.id A) u)
  (C.comp (mI C A (mO C B (mO C X Y)) (mO C U V)).hom
   (C.tensorHom (mI C A B (mO C X Y)).hom (C.id (mO C U V))))) a
 simp only[zl,mA C] at c ⊢;exact c
theorem wj (C:SymMonCat) (A B X Y:C.Obj):
  C.comp (qt C A X B Y).hom (qt C A B X Y).hom=
   C.id (mO C (mO C A B) (mO C X Y)):=by
 dsimp only[qt,q2,qg,zg,ql];simp only[mA C]
 rw[←mA C (mI C A X (mO C B Y)).hom (mI C A X (mO C B Y)).inv,
  (mI C A X (mO C B Y)).inv_hom,mD C,
  ←mA C (C.tensorHom (C.id A) _) (C.tensorHom (C.id A) _),
  ←mT C,mD C]
 simp only[mA C]
 rw[←mA C (mI C X B Y).inv (mI C X B Y).hom,
  (mI C X B Y).hom_inv,mD C,
  ←mA C (C.tensorHom (mB C X B).hom (C.id Y))
   (C.tensorHom (mB C B X).hom (C.id Y)),
  ←mT C,C.braiding_inv,mD C,mK C,mD C,
  (mI C B X Y).inv_hom,mK C,mD C,
  (mI C A B (mO C X Y)).hom_inv]
def wr {B C:SymMonCat} (F G:sF B C)
  (iso:∀ M,kI C.toSmallCat (F.obj M) (G.obj M))
  (c:∀ {M N} (W:B.Hom M N), C.comp (G.map W) (iso M).hom=C.comp (iso N).hom (F.map W))
  (b:C.comp (iso B.unitObj).hom (uS F).hom=(uS G).hom)
  (a:∀ M N, C.comp (iso (B.tensorObj M N)).hom ((tS F) M N).hom= C.comp ((tS G) M N).hom (C.tensorHom (iso M).hom (iso N).hom)):
  sI F G where
 hom:={ app:=fun M=>(iso M).hom,naturality:=c,app_unit:=b,app_tensor:=a }
 inv:=
  { app:=fun M=>(iso M).inv
    naturality:=fun {M N} W=>by
      apply q6 (iso N)
      apply qi (iso M)
      simp only[C.comp_assoc]
      rw[←C.comp_assoc (iso N).hom (iso N).inv,(iso N).inv_hom,C.id_comp,
        (iso M).hom_inv,C.comp_id]
      exact (c W).symm
    app_unit:=by apply q6 (iso B.unitObj);rw[←C.comp_assoc,(iso B.unitObj).inv_hom,C.id_comp,b]
    app_tensor:=fun M N=>by
      apply q6 (iso (B.tensorObj M N));apply qi (qg C (iso M) (iso N));dsimp only[qg];simp only[C.comp_assoc]
      rw[←C.comp_assoc (iso (B.tensorObj M N)).hom (iso (B.tensorObj M N)).inv,
        (iso (B.tensorObj M N)).inv_hom,C.id_comp,
        ←C.tensor_comp,(iso M).hom_inv,(iso N).hom_inv,C.tensor_id,C.comp_id]
      exact (a M N).symm }
 hom_inv:=fun M=>(iso M).hom_inv
 inv_hom:=fun M=>(iso M).inv_hom
def v2 {B C:SymMonCat} {F G H:sF B C}
  (b:sI F G) (a:sI G H):sI F H:=
 wr F H
  (fun M=>q2 { hom:=b.hom.app M,inv:=b.inv.app M,hom_inv:=b.hom_inv M,inv_hom:=b.inv_hom M } { hom:=a.hom.app M,inv:=a.inv.app M,hom_inv:=a.hom_inv M,inv_hom:=a.inv_hom M })
  (fun {M N} W=>by
   dsimp only[q2]
   rw[←C.comp_assoc,a.hom.naturality W,C.comp_assoc,b.hom.naturality W,←C.comp_assoc])
  (by
   dsimp only[q2]
   rw[C.comp_assoc,b.hom.app_unit,a.hom.app_unit])
  (fun M N=>by
   dsimp only[q2]
   rw[C.comp_assoc,b.hom.app_tensor M N,←C.comp_assoc,a.hom.app_tensor M N,
    C.comp_assoc,←C.tensor_comp])
def qk (B:cD) (C:sA)
  (F G:sF B.toSymMonCat C.toSymMonCat):
  sF B.toSymMonCat C.toSymMonCat where
 obj M:=C.tensorObj (F.obj M) (G.obj M)
 map W:=C.tensorHom (F.map W) (G.map W)
 map_id M:=by rw[F.map_id,G.map_id,C.tensor_id]
 map_comp g f:=by rw[F.map_comp,G.map_comp,C.tensor_comp]
 unitIso:=q2 (ql (C.leftUnitor C.unitObj))
  (qg C.toSymMonCat (uS F) (uS G))
 tensorIso M N:=q2
  (qt C.toSymMonCat (F.obj M) (G.obj M) (F.obj N) (G.obj N))
  (qg C.toSymMonCat ((tS F) M N) ((tS G) M N))
 tensorIso_nat f g:=by
  dsimp only[q2,qg]
  rw[←C.comp_assoc,←C.tensor_comp,F.tensorIso_nat,G.tensorIso_nat,
   C.tensor_comp,C.comp_assoc,←zc,←C.comp_assoc]
 map_assoc X Y Z:=by
  dsimp only[q2,qg];rw[zv,zl];simp only[C.comp_assoc]
  rw[←C.comp_assoc (C.tensorHom (F.map (B.assocIso X Y Z).hom) (G.map (B.assocIso X Y Z).hom)),
   ←C.tensor_comp]
  have c:=zc C.toSymMonCat ((tS F) X Y).hom ((tS G) X Y).hom
   (C.id (F.obj Z)) (C.id (G.obj Z))
  rw[C.tensor_id] at c;have b:=zc C.toSymMonCat (C.id (F.obj X)) (C.id (G.obj X))
   ((tS F) Y Z).hom ((tS G) Y Z).hom
  rw[C.tensor_id] at b
  calc C.comp (C.tensorHom (C.comp (F.map (B.assocIso X Y Z).hom) ((tS F) (B.tensorObj X Y) Z).hom) (C.comp (G.map (B.assocIso X Y Z).hom) ((tS G) (B.tensorObj X Y) Z).hom))
        (C.comp (qt C.toSymMonCat (F.obj (B.tensorObj X Y)) (G.obj (B.tensorObj X Y)) (F.obj Z) (G.obj Z)).hom (C.comp (C.tensorHom (C.tensorHom ((tS F) X Y).hom ((tS G) X Y).hom) (C.id (C.tensorObj (F.obj Z) (G.obj Z)))) (C.tensorHom (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y)).hom (C.id (C.tensorObj (F.obj Z) (G.obj Z))))))
      = C.comp (C.tensorHom (C.comp (F.map (B.assocIso X Y Z).hom) ((tS F) (B.tensorObj X Y) Z).hom) (C.comp (G.map (B.assocIso X Y Z).hom) ((tS G) (B.tensorObj X Y) Z).hom))
        (C.comp (C.tensorHom (C.tensorHom ((tS F) X Y).hom (C.id (F.obj Z))) (C.tensorHom ((tS G) X Y).hom (C.id (G.obj Z)))) (C.comp (qt C.toSymMonCat (C.tensorObj (F.obj X) (F.obj Y)) (C.tensorObj (G.obj X) (G.obj Y)) (F.obj Z) (G.obj Z)).hom (C.tensorHom (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y)).hom (C.id (C.tensorObj (F.obj Z) (G.obj Z)))))):=by
        rw[←C.comp_assoc (qt _ _ _ _ _).hom,c,C.comp_assoc]
    _=C.comp (C.tensorHom (C.comp (F.map (B.assocIso X Y Z).hom) (C.comp ((tS F) (B.tensorObj X Y) Z).hom (C.tensorHom ((tS F) X Y).hom (C.id (F.obj Z))))) (C.comp (G.map (B.assocIso X Y Z).hom) (C.comp ((tS G) (B.tensorObj X Y) Z).hom (C.tensorHom ((tS G) X Y).hom (C.id (G.obj Z))))))
        (C.comp (qt C.toSymMonCat (C.tensorObj (F.obj X) (F.obj Y)) (C.tensorObj (G.obj X) (G.obj Y)) (F.obj Z) (G.obj Z)).hom (C.tensorHom (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y)).hom (C.id (C.tensorObj (F.obj Z) (G.obj Z))))):=by
        rw[←C.comp_assoc,←C.tensor_comp,C.comp_assoc,C.comp_assoc]
    _=C.comp (C.tensorHom ((tS F) X (B.tensorObj Y Z)).hom ((tS G) X (B.tensorObj Y Z)).hom)
        (C.comp (C.tensorHom (C.tensorHom (C.id (F.obj X)) ((tS F) Y Z).hom) (C.tensorHom (C.id (G.obj X)) ((tS G) Y Z).hom)) (C.comp (C.tensorHom (C.assocIso (F.obj X) (F.obj Y) (F.obj Z)).hom (C.assocIso (G.obj X) (G.obj Y) (G.obj Z)).hom) (C.comp (qt C.toSymMonCat (C.tensorObj (F.obj X) (F.obj Y)) (C.tensorObj (G.obj X) (G.obj Y)) (F.obj Z) (G.obj Z)).hom (C.tensorHom (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y)).hom (C.id (C.tensorObj (F.obj Z) (G.obj Z))))))):=by
        rw[F.map_assoc X Y Z,G.map_assoc X Y Z,C.tensor_comp,C.tensor_comp,C.comp_assoc,C.comp_assoc]
    _=C.comp (C.tensorHom ((tS F) X (B.tensorObj Y Z)).hom ((tS G) X (B.tensorObj Y Z)).hom)
        (C.comp (C.tensorHom (C.tensorHom (C.id (F.obj X)) ((tS F) Y Z).hom) (C.tensorHom (C.id (G.obj X)) ((tS G) Y Z).hom)) (C.comp (qt C.toSymMonCat (F.obj X) (G.obj X) (C.tensorObj (F.obj Y) (F.obj Z)) (C.tensorObj (G.obj Y) (G.obj Z))).hom (C.comp (C.tensorHom (C.id (C.tensorObj (F.obj X) (G.obj X))) (qt C.toSymMonCat (F.obj Y) (G.obj Y) (F.obj Z) (G.obj Z)).hom) (C.assocIso (C.tensorObj (F.obj X) (G.obj X)) (C.tensorObj (F.obj Y) (G.obj Y)) (C.tensorObj (F.obj Z) (G.obj Z))).hom))):=by
        rw[a7 C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) (F.obj Z) (G.obj Z)]
    _=_:=by
        rw[←C.comp_assoc (C.tensorHom (C.tensorHom (C.id (F.obj X)) ((tS F) Y Z).hom) _),
          ←b]
        simp only[C.comp_assoc]
 map_leftUnitor X:=by
  dsimp only[q2,ql,qg];have a:=zc C.toSymMonCat (uS F).hom (uS G).hom (C.id (F.obj X)) (C.id (G.obj X));rw[C.tensor_id] at a
  calc C.comp (C.tensorHom (F.map (B.leftUnitor X).hom) (G.map (B.leftUnitor X).hom))
        (C.comp (C.comp (C.tensorHom ((tS F) B.unitObj X).hom ((tS G) B.unitObj X).hom) (qt C.toSymMonCat (F.obj B.unitObj) (G.obj B.unitObj) (F.obj X) (G.obj X)).hom) (C.tensorHom (C.comp (C.tensorHom (uS F).hom (uS G).hom) (C.leftUnitor C.unitObj).inv) (C.id (C.tensorObj (F.obj X) (G.obj X)))))
      = C.comp (C.tensorHom (C.comp (F.map (B.leftUnitor X).hom) ((tS F) B.unitObj X).hom) (C.comp (G.map (B.leftUnitor X).hom) ((tS G) B.unitObj X).hom))
        (C.comp (C.comp (qt C.toSymMonCat (F.obj B.unitObj) (G.obj B.unitObj) (F.obj X) (G.obj X)).hom (C.tensorHom (C.tensorHom (uS F).hom (uS G).hom) (C.id (C.tensorObj (F.obj X) (G.obj X))))) (C.tensorHom (C.leftUnitor C.unitObj).inv (C.id (C.tensorObj (F.obj X) (G.obj X))))):=by
        rw[zv];simp only[C.comp_assoc];rw[←C.comp_assoc (C.tensorHom (F.map _) (G.map _)),←C.tensor_comp]
    _=C.comp (C.tensorHom (C.comp (F.map (B.leftUnitor X).hom) (C.comp ((tS F) B.unitObj X).hom (C.tensorHom (uS F).hom (C.id (F.obj X))))) (C.comp (G.map (B.leftUnitor X).hom) (C.comp ((tS G) B.unitObj X).hom (C.tensorHom (uS G).hom (C.id (G.obj X))))))
        (C.comp (qt C.toSymMonCat C.unitObj C.unitObj (F.obj X) (G.obj X)).hom (C.tensorHom (C.leftUnitor C.unitObj).inv (C.id (C.tensorObj (F.obj X) (G.obj X))))):=by
        rw[a,C.comp_assoc,←C.comp_assoc (C.tensorHom (C.comp _ _) _),←C.tensor_comp,
          C.comp_assoc,C.comp_assoc]
    _=(C.leftUnitor (C.tensorObj (F.obj X) (G.obj X))).hom:=by rw[F.map_leftUnitor X,G.map_leftUnitor X,wn C.toSymMonCat (F.obj X) (G.obj X)]
 map_rightUnitor X:=by
  dsimp only[q2,ql,qg];have a:=zc C.toSymMonCat (C.id (F.obj X)) (C.id (G.obj X)) (uS F).hom (uS G).hom;rw[C.tensor_id] at a
  calc C.comp (C.tensorHom (F.map (B.rightUnitor X).hom) (G.map (B.rightUnitor X).hom))
        (C.comp (C.comp (C.tensorHom ((tS F) X B.unitObj).hom ((tS G) X B.unitObj).hom) (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj B.unitObj) (G.obj B.unitObj)).hom) (C.tensorHom (C.id (C.tensorObj (F.obj X) (G.obj X))) (C.comp (C.tensorHom (uS F).hom (uS G).hom) (C.leftUnitor C.unitObj).inv)))
      = C.comp (C.tensorHom (C.comp (F.map (B.rightUnitor X).hom) ((tS F) X B.unitObj).hom) (C.comp (G.map (B.rightUnitor X).hom) ((tS G) X B.unitObj).hom))
        (C.comp (C.comp (qt C.toSymMonCat (F.obj X) (G.obj X) (F.obj B.unitObj) (G.obj B.unitObj)).hom (C.tensorHom (C.id (C.tensorObj (F.obj X) (G.obj X))) (C.tensorHom (uS F).hom (uS G).hom))) (C.tensorHom (C.id (C.tensorObj (F.obj X) (G.obj X))) (C.leftUnitor C.unitObj).inv)):=by
        rw[zl];simp only[C.comp_assoc];rw[←C.comp_assoc (C.tensorHom (F.map _) (G.map _)),←C.tensor_comp]
    _=C.comp (C.tensorHom (C.comp (F.map (B.rightUnitor X).hom) (C.comp ((tS F) X B.unitObj).hom (C.tensorHom (C.id (F.obj X)) (uS F).hom))) (C.comp (G.map (B.rightUnitor X).hom) (C.comp ((tS G) X B.unitObj).hom (C.tensorHom (C.id (G.obj X)) (uS G).hom))))
        (C.comp (qt C.toSymMonCat (F.obj X) (G.obj X) C.unitObj C.unitObj).hom (C.tensorHom (C.id (C.tensorObj (F.obj X) (G.obj X))) (C.leftUnitor C.unitObj).inv)):=by
        rw[a,C.comp_assoc,←C.comp_assoc (C.tensorHom (C.comp _ _) _),←C.tensor_comp,
          C.comp_assoc,C.comp_assoc]
    _=(C.rightUnitor (C.tensorObj (F.obj X) (G.obj X))).hom:=by rw[F.map_rightUnitor X,G.map_rightUnitor X,va C.toSymMonCat (F.obj X) (G.obj X)]
 map_braiding X Y:=by
  dsimp only[q2,qg]
  rw[←C.comp_assoc,←C.tensor_comp,F.map_braiding,G.map_braiding,C.tensor_comp,
   C.comp_assoc,yn C.toSymMonCat (F.obj X) (G.obj X) (F.obj Y) (G.obj Y),
   ←C.comp_assoc]
def pp {B:cD} {C:sA}
  {d b c a:sF B.toSymMonCat C.toSymMonCat}
  (f:SymMonNat d b) (e:SymMonNat c a):
  SymMonNat (qk B C d c) (qk B C b a) where
 app M:=C.tensorHom (f.app M) (e.app M)
 naturality W:=by dsimp only[qk];rw[←C.tensor_comp,f.naturality W,e.naturality W,C.tensor_comp]
 app_unit:=by dsimp only[qk,q2,ql,qg];rw[←C.comp_assoc,←C.tensor_comp,f.app_unit,e.app_unit]
 app_tensor M N:=by
  dsimp only[qk,q2,qg]
  rw[←C.comp_assoc,←C.tensor_comp,f.app_tensor M N,e.app_tensor M N,
   C.tensor_comp,C.comp_assoc,←zc,←C.comp_assoc]
def pu (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)):
  sI (qk B C (qk B C F G) H)
   (qk B C F (qk B C G H)):=
 wr _ _
  (fun M=>aI C (F.obj M) (G.obj M) (H.obj M))
  (fun {M N} W=>by
   dsimp only[qk]
   exact (C.assoc_nat (F.map W) (G.map W) (H.map W)).symm)
  (by
   dsimp only[qk,q2,ql,qg]
   rw[←cI C (uS H).hom,tC C,cI C]
   rw[←cI C (uS F).hom,tC C,cI C]
   simp only[cA C]
   rw[←cA C (aI C (F.obj B.unitObj) (G.obj B.unitObj) (H.obj B.unitObj)).hom,
    C.assoc_nat (uS F).hom (uS G).hom (uS H).hom]
   simp only[cA C]
   congr 1
   apply qi (lU C (cU C))
   simp only[cA C]
   rw[(lU C (cU C)).hom_inv,cI C]
   apply q6 (qg (cM C) (zg (cS C) (cU C)) (lU C (cU C)))
   dsimp only[qg,zg]
   rw[←cA C (C.tensorHom (C.id (cU C)) (lU C (cU C)).hom)
     (C.tensorHom (C.id (cU C)) (lU C (cU C)).inv),
    ←tC C,iC C,(lU C (cU C)).inv_hom,tI C,iC C]
   rw[←cA C (C.tensorHom (C.id (cU C)) (lU C (cU C)).hom),
    C.triangle (cU C) (cU C),←za (cM C),
    ←tC C,(lU C (cU C)).inv_hom,iC C,tI C])
  (fun M N=>by
   dsimp only[qk,q2,qg]
   rw[←cI C ((tS H) M N).hom,tC C,cI C]
   rw[←cI C ((tS F) M N).hom,tC C,cI C]
   simp only[cA C]
   rw[←cA C (aI C (F.obj (B.tensorObj M N)) (G.obj (B.tensorObj M N)) (H.obj (B.tensorObj M N))).hom,
    C.assoc_nat ((tS F) M N).hom ((tS G) M N).hom ((tS H) M N).hom]
   simp only[cA C]
   refine cG (C.comp _) ?_
   have b:=a7 (cM C) (F.obj M) (F.obj N) (G.obj M) (G.obj N) (H.obj M) (H.obj N)
   have a:=cG (fun u =>
    C.comp (C.tensorHom (C.id (cO C (F.obj M) (F.obj N)))
      (qt (cM C) (G.obj M) (H.obj M) (G.obj N) (H.obj N)).hom)
     (C.comp (qt (cM C) (F.obj M) (cO C (G.obj M) (H.obj M)) (F.obj N) (cO C (G.obj N) (H.obj N))).hom
      (C.comp u
       (C.comp (C.tensorHom (qt (cM C) (F.obj M) (G.obj M) (F.obj N) (G.obj N)).hom
         (C.id (cO C (H.obj M) (H.obj N))))
        (qt (cM C) (cO C (F.obj M) (G.obj M)) (H.obj M) (cO C (F.obj N) (G.obj N)) (H.obj N)).hom)))) b
   simp only[cA C] at a
   rw[←cA C (C.tensorHom (qt (cM C) (F.obj M) (F.obj N) (G.obj M) (G.obj N)).hom _)
     (C.tensorHom (qt (cM C) (F.obj M) (G.obj M) (F.obj N) (G.obj N)).hom _),
    ←tC C,wj,iC C,tI C,iC C,
    wj,cI C] at a
   rw[←cA C (qt (cM C) (F.obj M) (cO C (G.obj M) (H.obj M)) (F.obj N) (cO C (G.obj N) (H.obj N))).hom
     (qt (cM C) (F.obj M) (F.obj N) (cO C (G.obj M) (H.obj M)) (cO C (G.obj N) (H.obj N))).hom,
    wj,iC C,
    ←cA C (C.tensorHom (C.id (cO C (F.obj M) (F.obj N)))
      (qt (cM C) (G.obj M) (H.obj M) (G.obj N) (H.obj N)).hom)
     (C.tensorHom (C.id (cO C (F.obj M) (F.obj N)))
      (qt (cM C) (G.obj M) (G.obj N) (H.obj M) (H.obj N)).hom),
    ←tC C,iC C,wj,tI C,iC C] at a
   exact a.symm)
def k9 (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (qk B C (uz B C) F) F:=
 wr _ _
  (fun M=>lU C (F.obj M))
  (fun {M N} W=>by
   dsimp only[qk,uz]
   exact (lN C (F.map W)).symm)
  (by
   dsimp only[qk,uz,q2,ql,qg,zg]
   rw[←cA C,lN C (uS F).hom,cA C,
    (lU C (cU C)).inv_hom,cI C])
  (fun M N=>by
   dsimp only[qk,uz,q2,ql,qg]
   rw[←iC C (lU C (cU C)).hom,←cI C ((tS F) M N).hom,
    tC C,cI C]
   simp only[cA C]
   rw[←cA C (lU C (F.obj (B.tensorObj M N))).hom,
    lN C ((tS F) M N).hom,cA C]
   congr 1
   have a:=wn (cM C) (F.obj M) (F.obj N)
   have h1:=cG (fun u =>
    C.comp u (C.comp (C.tensorHom (lU C (cU C)).hom (C.id (cO C (F.obj M) (F.obj N))))
     (qt (cM C) (cU C) (F.obj M) (cU C) (F.obj N)).hom)) a
   simp only[cA C] at h1
   rw[←cA C (C.tensorHom (lU C (cU C)).inv _)
     (C.tensorHom (lU C (cU C)).hom _),
    ←tC C,(lU C (cU C)).hom_inv,iC C,tI C,iC C,
    wj,cI C] at h1
   exact h1.symm)
def vh (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)):
  sI (qk B C F G) (qk B C G F):=
 wr _ _
  (fun M=>cW C (F.obj M) (G.obj M))
  (fun {M N} W=>by
   dsimp only[qk]
   exact (cV C (F.map W) (G.map W)).symm)
  (by
   dsimp only[qk,q2,ql,qg]
   rw[←cA C,cV C (uS F).hom (uS G).hom,cA C,
    y9 (cM C),iC C])
  (fun M N=>by
   dsimp only[qk,q2,qg]
   rw[←cA C,cV C ((tS F) M N).hom ((tS G) M N).hom]
   simp only[cA C]
   refine cG (C.comp _) ?_
   have a:=yn (cM C) (F.obj M) (F.obj N) (G.obj M) (G.obj N)
   have h1:=cG (fun u =>
    C.comp (qt (cM C) (G.obj M) (F.obj M) (G.obj N) (F.obj N)).hom
     (C.comp u (qt (cM C) (F.obj M) (G.obj M) (F.obj N) (G.obj N)).hom)) a
   simp only[cA C] at h1
   rw[wj,cI C,
    ←cA C (qt (cM C) (G.obj M) (F.obj M) (G.obj N) (F.obj N)).hom
     (qt (cM C) (G.obj M) (G.obj N) (F.obj M) (F.obj N)).hom,
    wj,iC C] at h1
   exact h1.symm)
def jh (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (qk B C F (uz B C)) F:=
 v2 (vh B C F (uz B C)) (k9 B C F)
def v0 (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)) (M:B.Obj):
  kI (cS C) (cO C (qy B C M) (F.obj M)) (qy B C M):=
 if hM:B.pi0Obj M=0 then
  q2
   (qj (cS C) (cG (fun X=>cO C X (F.obj M)) (q4 B C M hM)))
   (q2 (lU C (F.obj M)) (q2 (zn F (z4 B M hM)) (q2 (ql (uS F)) (qj (cS C) (q4 B C M hM).symm))))
 else
  q2
   (qj (cS C) (cG (fun X=>cO C X (F.obj M)) (wa B C M hM)))
   (q2 (v8 C (F.obj M)) (qj (cS C) (wa B C M hM).symm))
theorem kb (C:sA)
  {XM XN YM YN:C.Obj} (b:XM=(cU C)) (a:XN=(cU C))
  (f:C.Hom YM YN) (gM:C.Hom YM (cU C)) (gN:C.Hom YN (cU C))
  (c:C.comp gN f=gM):
  C.comp (homCast (C:=cS C) b.symm a.symm (C.id (cU C)))
    (C.comp (homCast (C:=cS C) rfl b.symm (C.id (cU C))) (C.comp gM (C.comp (lU C YM).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YM) b) (C.id (cO C XM YM))))))=
   C.comp
    (C.comp (homCast (C:=cS C) rfl a.symm (C.id (cU C))) (C.comp gN (C.comp (lU C YN).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YN) a) (C.id (cO C XN YN))))))
    (C.tensorHom (homCast (C:=cS C) b.symm a.symm (C.id (cU C))) f):=by
 subst b;subst a;dsimp only[homCast];simp only[iC C,cI C,cA C];rw[lN C f,←cA C gN,c]
theorem k4 (C:sA)
  {XU YU:C.Obj} (a:XU=(cU C)) (u:kI (cS C) (cU C) YU):
  C.comp
    (C.comp (homCast (C:=cS C) rfl a.symm (C.id (cU C))) (C.comp u.inv (C.comp (C.id YU) (C.comp (lU C YU).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YU) a) (C.id (cO C XU YU)))))))
    (C.comp (C.tensorHom (homCast (C:=cS C) rfl a.symm (C.id (cU C))) u.hom) (lU C (cU C)).inv)=
   homCast (C:=cS C) rfl a.symm (C.id (cU C)):=by
 subst a;dsimp only[homCast];simp only[iC C,cI C,cA C]
 rw[←cA C (lU C YU).hom,lN C u.hom,
  cA C,(lU C (cU C)).inv_hom,cI C,u.hom_inv]
theorem uq (C:sA)
  {XM XN XMN YM YN YMN:C.Obj}
  (d:XM=(cU C)) (c:XN=(cU C)) (a:XMN=(cU C))
  (t:C.Hom (cO C YM YN) YMN)
  (gM:C.Hom YM (cU C)) (gN:C.Hom YN (cU C)) (gMN:C.Hom YMN (cU C))
  (b:C.comp gMN t=C.comp (lU C (cU C)).hom (C.tensorHom gM gN)):
  C.comp
    (C.comp (homCast (C:=cS C) rfl a.symm (C.id (cU C))) (C.comp gMN (C.comp (lU C YMN).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YMN) a) (C.id (cO C XMN YMN))))))
    (C.comp (C.tensorHom (homCast (C:=cS C) (cY (cO C) d c).symm a.symm (lU C (cU C)).hom) t) (qt (cM C) XM YM XN YN).hom)=
   C.comp
    (homCast (C:=cS C) (cY (cO C) d c).symm a.symm (lU C (cU C)).hom)
    (C.tensorHom (C.comp (homCast (C:=cS C) rfl d.symm (C.id (cU C))) (C.comp gM (C.comp (lU C YM).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YM) d) (C.id (cO C XM YM)))))) (C.comp (homCast (C:=cS C) rfl c.symm (C.id (cU C))) (C.comp gN (C.comp (lU C YN).hom (homCast (C:=cS C) rfl (cG (fun X=>cO C X YN) c) (C.id (cO C XN YN))))))):=by
 subst d;subst c;subst a;dsimp only[homCast];simp only[iC C,cI C,cA C];rw[←iC C (lU C (cU C)).hom,←cI C t,tC C,iC C];simp only[cA C];rw[←cA C (lU C YMN).hom,lN C t];simp only[cA C];have f:=wn (cM C) YM YN;have e:C.comp (lU C (cO C YM YN)).hom
   (C.comp (C.tensorHom (lU C (cU C)).hom (C.id (cO C YM YN))) (qt (cM C) (cU C) YM (cU C) YN).hom)=
   C.tensorHom (lU C YM).hom (lU C YN).hom:=by
  have h1:=cG (fun u =>
   C.comp u (C.comp (C.tensorHom (lU C (cU C)).hom (C.id (cO C YM YN)))
    (qt (cM C) (cU C) YM (cU C) YN).hom)) f
  simp only[cA C] at h1
  rw[←cA C (C.tensorHom (lU C (cU C)).inv _)
    (C.tensorHom (lU C (cU C)).hom _),
   ←tC C,(lU C (cU C)).hom_inv,iC C,tI C,iC C,
   wj,cI C] at h1
  exact h1.symm
 rw[e,←cA C gMN t,b,cA C,←tC C]
def kf (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (qk B C (qu B C) F) (qu B C):=
 wr _ _
  (v0 B C F)
  (fun {M N} W=>by
   by_cases hW:B.pi0Mor W=0
   ·have b:=ze B W hW;have a:=zo B W hW
    dsimp only[qk,qu,v0]
    rw[dif_pos b,dif_pos a,zi B C W hW]
    dsimp only[q2,qj,zn,ql]
    have h:=kb C
     (q4 B C M b) (q4 B C N a)
     (F.map W)
     (C.comp (uS F).inv (F.map (z4 B M b).hom))
     (C.comp (uS F).inv (F.map (z4 B N a).hom))
     (by rw[cA C,←F.map_comp,ks B W b a hW])
    simp only[cA C] at h ⊢
    exact h
   ·dsimp only[qk,qu]
    rw[w3 B C W hW,zC C,C.tensor_zero_left,cZ C])
  (by
   dsimp only[qk,qu,v0]
   rw[dif_pos B.pi0Obj_unit]
   dsimp only[q2,qj,zn,ql,qg]
   rw[km B,F.map_id]
   have h:=k4 C (q4 B C B.unitObj B.pi0Obj_unit) (uS F)
   simp only[cA C] at h ⊢
   exact h)
  (fun M N=>by
   by_cases hMN:B.pi0Obj (B.tensorObj M N)=0
   ·have hsum:B.pi0Obj M+B.pi0Obj N=0:=by rw[←pT B M N,hMN]
    have b:B.pi0Obj M=0:=by omega
    have a:B.pi0Obj N=0:=by omega
    dsimp only[qk,qu,v0];rw[dif_pos hMN,dif_pos b,dif_pos a,z3 B C M N b a];dsimp only[q2,qj,zn,ql,qg];have d:C.comp (C.comp (uS F).inv (F.map (z4 B (B.tensorObj M N) hMN).hom))
      ((tS F) M N).hom=
      C.comp (lU C (cU C)).hom
       (C.tensorHom (C.comp (uS F).inv (F.map (z4 B M b).hom))
        (C.comp (uS F).inv (F.map (z4 B N a).hom))):=by
     rw[←k3 B M N b a,F.map_comp,cA C,cA C,
      F.tensorIso_nat,tC C]
     have c:C.comp (uS F).inv
       (C.comp (F.map (bE B B.unitObj).hom) ((tS F) B.unitObj B.unitObj).hom)=
       C.comp (lU C (cU C)).hom (C.tensorHom (uS F).inv (uS F).inv):=by
      apply qi (qg (cM C) (uS F) (uS F));dsimp only[qg];rw[cA C (lU C (cU C)).hom,←tC C,(uS F).hom_inv,tI C,cI C];have e:C.tensorHom (uS F).hom (uS F).hom=C.comp (C.tensorHom (uS F).hom (C.id (F.obj B.unitObj))) (C.tensorHom (C.id (cU C)) (uS F).hom):=by rw[←tC C,cI C,iC C]
      rw[e];have f:=F.map_leftUnitor B.unitObj
      calc C.comp (C.comp (uS F).inv
              (C.comp (F.map (bE B B.unitObj).hom) ((tS F) B.unitObj B.unitObj).hom))
            (C.comp (C.tensorHom (uS F).hom (C.id (F.obj B.unitObj)))
              (C.tensorHom (C.id (cU C)) (uS F).hom))
          = C.comp (uS F).inv
              (C.comp (C.comp (F.map (bE B B.unitObj).hom)
                  (C.comp ((tS F) B.unitObj B.unitObj).hom
                    (C.tensorHom (uS F).hom (C.id (F.obj B.unitObj)))))
                (C.tensorHom (C.id (cU C)) (uS F).hom)):=by simp only[cA C]
        _=C.comp (uS F).inv
              (C.comp (lU C (F.obj B.unitObj)).hom
                (C.tensorHom (C.id (cU C)) (uS F).hom)):=by rw[f]
        _=C.comp (uS F).inv (C.comp (uS F).hom (lU C (cU C)).hom):=by rw[lN C (uS F).hom]
        _=(lU C (cU C)).hom:=by rw[←cA C,(uS F).hom_inv,iC C]
     calc C.comp (uS F).inv
           (C.comp (F.map (bE B B.unitObj).hom)
             (C.comp ((tS F) B.unitObj B.unitObj).hom
               (C.tensorHom (F.map (z4 B M b).hom) (F.map (z4 B N a).hom))))
         = C.comp (C.comp (uS F).inv
             (C.comp (F.map (bE B B.unitObj).hom) ((tS F) B.unitObj B.unitObj).hom))
             (C.tensorHom (F.map (z4 B M b).hom) (F.map (z4 B N a).hom)):=by
           simp only[cA C]
       _=_:=by rw[c,cA C]
    have h:=uq C
     (q4 B C M b) (q4 B C N a)
     (q4 B C (B.tensorObj M N) hMN)
     ((tS F) M N).hom
     (C.comp (uS F).inv (F.map (z4 B M b).hom))
     (C.comp (uS F).inv (F.map (z4 B N a).hom))
     (C.comp (uS F).inv (F.map (z4 B (B.tensorObj M N) hMN).hom))
     d
    rw[z3 B C M N b a];simp only[cA C] at h ⊢;exact h
   ·exact w7 B C hMN _ _)
def p2 (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (qk B C F (qu B C)) (qu B C):=
 v2 (vh B C F (qu B C)) (kf B C F)
theorem kn (C:sA) {X Y:C.Obj} {m n:Nat}
  (e:zt m n) (f:Fin n->C.Hom X Y):
  zw C (fun i=>f (e.toFun i))=zw C f:=
 vl (C.zeroHom X Y) C.addHom C.add_assoc C.zero_add C.add_comm e f
theorem yg (C:sA) {X Y:C.Obj} {m n:Nat}
  (f:Fin m->Fin n->C.Hom X Y):
  zw C (fun i=>zw C (fun j=>f i j))=
   zw C (fun j=>zw C (fun i=>f i j)):=
 kl (C.zeroHom X Y) (C.addHom) (C.add_assoc) (C.zero_add) (C.add_comm) f
theorem qm (C:sA) {X Y Z:C.Obj} {n:Nat}
  (g:C.Hom Y Z) (f:Fin n->C.Hom X Y):
  C.comp g (zw C f)=zw C (fun i=>C.comp g (f i)):=
 yv (C.zeroHom X Y) (C.addHom) (C.zeroHom X Z) (C.addHom)
  (fun h=>C.comp g h) (cZ C g) (fun b a=>C.comp_add g b a) f
theorem qf (C:sA) {X Y Z:C.Obj} {n:Nat}
  (f:Fin n->C.Hom Y Z) (h:C.Hom X Y):
  C.comp (zw C f) h=zw C (fun i=>C.comp (f i) h):=
 yv (C.zeroHom Y Z) (C.addHom) (C.zeroHom X Z) (C.addHom)
  (fun g=>C.comp g h) (zC C h) (fun b a=>C.add_comp b a h) f
theorem jv (C:sA) {d c b a:C.Obj}
  (f:d=c) (e:b=a):
  homCast (C:=cS C) f e (C.zeroHom d b)=C.zeroHom c a:=by
 subst f;subst e;rfl
theorem u5 (C:SmallCat) {c k a j b i:C.Obj}
  (h:c=k) (e:a=j) (d:b=i)
  (g:C.Hom a b) (f:C.Hom c a):
  C.comp (homCast (C:=C) e d g) (homCast (C:=C) h e f)=
   homCast (C:=C) h d (C.comp g f):=by
 subst h;subst e;subst d;rfl
theorem y2 (C:SymMonCat) {b l a k d p c o:C.Obj}
  (h:b=l) (e:a=k) (j:d=p) (i:c=o)
  (f:C.Hom b a) (g:C.Hom d c):
  C.tensorHom (homCast (C:=mS C) h e f) (homCast (C:=mS C) j i g)=
   homCast (C:=mS C) (cY (mO C) h j) (cY (mO C) e i)
    (C.tensorHom f g):=by
 subst h;subst e;subst j;subst i;rfl
theorem zy (B C:SymMonCat) (F:sF B C) {b f a e:B.Obj}
  (d:b=f) (c:a=e) (W:B.Hom b a):
  F.map (homCast (C:=B.toSmallCat) d c W)=
   homCast (C:=C.toSmallCat) (cG F.obj d) (cG F.obj c) (F.map W):=by
 subst d;subst c;rfl
abbrev qs (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool):C.Obj:=
 cO C (F.obj (rO B M (fun i=>!(a i)))) (G.obj (rO B M a))
abbrev qo (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj):
  Fin (2^B.pi0Obj M)->C.Obj:=
 fun k=>qs B C F G M (nC (B.pi0Obj M) k.1)
abbrev w0 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj):C.Obj:=
 C.biproduct (2^B.pi0Obj M) (qo B C F G M)
def w6 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N))
  (Q:Fin (B.pi0Mor W)->Bool):
  C.Hom (qo B C F G M a) (qo B C F G N b):=
 if hs:z8 (fun i=>Q (B.srcMap W i)) (nC (B.pi0Obj M) a.1)=true then
  if ht:z8 (fun j=>Q (B.tgtMap W j)) (nC (B.pi0Obj N) b.1)=true then
   have e:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1:=(q3 _ _).mp hs
   have d:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) b.1:=(q3 _ _).mp ht
   homCast (C:=cS C)
    (cG (qs B C F G M) e)
    (cG (qs B C F G N) d)
    (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W Q)))
  else C.zeroHom _ _
 else C.zeroHom _ _
theorem zp (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N))
  (Q:Fin (B.pi0Mor W)->Bool)
  (e:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1)
  (d:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) b.1):
  w6 B C F G W a b Q=
   homCast (C:=cS C)
    (cG (qs B C F G M) e)
    (cG (qs B C F G N) d)
    (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W Q))):=by
 unfold w6
 have g:z8 (fun i=>Q (B.srcMap W i)) (nC (B.pi0Obj M) a.1)=true:=(q3 _ _).mpr e
 have f:z8 (fun j=>Q (B.tgtMap W j)) (nC (B.pi0Obj N) b.1)=true:=(q3 _ _).mpr d
 rw[dif_pos g,dif_pos f]
theorem z1 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N))
  (Q:Fin (B.pi0Mor W)->Bool)
  (d:(fun i=>Q (B.srcMap W i))≠nC (B.pi0Obj M) a.1):
  w6 B C F G W a b Q=C.zeroHom _ _:=by
 unfold w6
 have c:¬ (z8 (fun i=>Q (B.srcMap W i)) (nC (B.pi0Obj M) a.1)=true):=fun h=>d ((q3 _ _).mp h)
 rw[dif_neg c]
theorem qz (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N))
  (Q:Fin (B.pi0Mor W)->Bool)
  (d:(fun j=>Q (B.tgtMap W j))≠nC (B.pi0Obj N) b.1):
  w6 B C F G W a b Q=C.zeroHom _ _:=by
 unfold w6
 by_cases hs:z8 (fun i=>Q (B.srcMap W i)) (nC (B.pi0Obj M) a.1)=true
 ·have c:¬ (z8 (fun j=>Q (B.tgtMap W j)) (nC (B.pi0Obj N) b.1)=true):=
   fun h=>d ((q3 _ _).mp h)
  rw[dif_pos hs,dif_neg c]
 ·rw[dif_neg hs]
def zf (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N):C.Hom (w0 B C F G M) (w0 B C F G N):=
 wt C (qo B C F G M) (qo B C F G N)
  (fun a b=>zw C fun q:Fin (2^B.pi0Mor W) =>
   w6 B C F G W a b (nC (B.pi0Mor W) q.1))
theorem zm (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N)):
  C.comp (C.proj (qo B C F G N) b) (C.comp (zf B C F G W) (C.inj (qo B C F G M) a))=
   zw C fun q:Fin (2^B.pi0Mor W) =>w6 B C F G W a b (nC (B.pi0Mor W) q.1):=
 yd C _ _ _ a b
theorem w8 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N:B.Obj}
  (W:B.Hom M N) (e:B.pi0Mor W=B.pi0Obj M)
  (d:∀ i,(B.srcMap W i).1=i.1)
  (a:Fin (2^B.pi0Obj M)):
  let Q:Fin (B.pi0Mor W)->Bool:=fun c=>nC (B.pi0Obj M) a.1 ⟨c.1,e ▸ c.2⟩
  let b:Fin (2^B.pi0Obj N):=wo (fun j=>Q (B.tgtMap W j))
  let f:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1:=fE fun i=>cG (nC (B.pi0Obj M) a.1) (fZ (d i))
  let g:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) b.1:=(q0 _).symm
  C.comp (zf B C F G W) (C.inj (qo B C F G M) a)=
   C.comp (C.inj (qo B C F G N) b)
    (homCast (C:=cS C) (cG (qs B C F G M) f) (cG (qs B C F G N) g) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W Q)))):=by
 intro Q b f g;apply vd C (qo B C F G N);intro b';rw[zm B C F G W a b',←cA C];rw[qq C (wo Q)]
 ·by_cases hb:b'=b
  ·subst hb;rw[pE C,iC C,q0,zp B C F G W a b Q f g]
  ·rw[pN C _ _ _ hb,zC C,q0];apply qz;intro hEq;apply hb
   have:b'=wo (nC (B.pi0Obj N) b'.1):=(q7 b').symm
   rw[this,←hEq]
 ·intro q hq
  apply z1;intro hEq;apply hq;have h:nC (B.pi0Mor W) q.1=Q:=by funext c;have k:c=B.srcMap W ⟨c.1,e ▸ c.2⟩:=fZ (d ⟨c.1,e ▸ c.2⟩).symm;rw[k];exact (cF hEq ⟨c.1,e ▸ c.2⟩).trans (cF f ⟨c.1,e ▸ c.2⟩).symm
  have:q=wo (nC (B.pi0Mor W) q.1):=(q7 q).symm
  rw[this,h]
theorem pz (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj):
  zf B C F G (B.id M)=C.id (w0 B C F G M):=by
 apply kk C (qo B C F G M);intro a;rw[iC C];have h:=w8 B C F G (B.id M) (B.pi0Mor_id M) (B.srcMap_id M) a;dsimp only at h;rw[h]
 let Q:Fin (B.pi0Mor (B.id M))->Bool:=fun c=>nC (B.pi0Obj M) a.1 ⟨c.1,B.pi0Mor_id M ▸ c.2⟩
 have d:(fun j=>Q (B.tgtMap (B.id M) j))=nC (B.pi0Obj M) a.1:=by funext j;exact cG (nC (B.pi0Obj M) a.1) (fZ (B.tgtMap_id M j))
 have l:wo (fun j=>Q (B.tgtMap (B.id M) j))=a:=by rw[d,q7]
 have f:=B.restrictMor_id M (fun c=>!(Q c));have e:=B.restrictMor_id M Q
 rw[f,e,zy (bZ B) (cM C) F,
  zy (bZ B) (cM C) G,F.map_id,G.map_id,
  y2 (cM C),tI C,zz]
 have g:∀(b:Fin (2^B.pi0Obj M)) (k:b=a)
   (e1:cO C (F.obj (rO B M (fun i=>!(Q (B.srcMap (B.id M) i))))) (G.obj (rO B M (fun i=>Q (B.srcMap (B.id M) i))))=qo B C F G M a)
   (e2:cO C (F.obj (rO B M (fun i=>!(Q (B.srcMap (B.id M) i))))) (G.obj (rO B M (fun i=>Q (B.srcMap (B.id M) i))))=qo B C F G M b),
   C.comp (C.inj (qo B C F G M) b)
    (homCast (C:=cS C) e1 e2 (C.id _))=C.inj (qo B C F G M) a:=by
  intro b k e1 e2;subst k;rw[kx,cI C]
 exact g _ l _ _
theorem pl (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {M N P:B.Obj}
  (V:B.Hom N P) (W:B.Hom M N):
  zf B C F G (B.comp V W)=C.comp (zf B C F G V) (zf B C F G W):=by
 apply k2 C (qo B C F G M) (qo B C F G P);intro a c;rw[zm,zf,zf,p5,yd]
 let h:Fin (2^B.pi0Mor (B.comp V W))->Fin (2^B.pi0Mor W)->Fin (2^B.pi0Mor V) ->
   C.Hom (qo B C F G M a) (qo B C F G P c):=fun q g l =>
  let Q:=nC (B.pi0Mor (B.comp V W)) q.1
  let d:=nC (B.pi0Mor W) g.1
  let e:=nC (B.pi0Mor V) l.1
  if (z8 (fun x=>Q (B.compInL W V x)) d && z8 (fun y=>Q (B.compInR W V y)) e)=true then
   w6 B C F G (B.comp V W) a c Q
  else C.zeroHom _ _
 have lb:(zw C fun q:Fin (2^B.pi0Mor (B.comp V W))=>w6 B C F G (B.comp V W) a c (nC (B.pi0Mor (B.comp V W)) q.1))=
   zw C (fun q=>zw C (fun g=>zw C (fun l=>h q g l))):=by
  apply qh;intro q
  let Q:=nC (B.pi0Mor (B.comp V W)) q.1
  let I:Fin (2^B.pi0Mor W):=wo (fun x=>Q (B.compInL W V x))
  let H:Fin (2^B.pi0Mor V):=wo (fun y=>Q (B.compInR W V y))
  rw[qq C I]
  ·rw[qq C H]
   ·dsimp only[h]
    have h1:z8 (fun x=>Q (B.compInL W V x)) (nC (B.pi0Mor W) I.1)=true:=(q3 _ _).mpr (q0 _).symm
    have h2:z8 (fun y=>Q (B.compInR W V y)) (nC (B.pi0Mor V) H.1)=true:=(q3 _ _).mpr (q0 _).symm
    rw[h1,h2];rfl
   ·intro l S
    dsimp only[h];have h2:z8 (fun y=>Q (B.compInR W V y)) (nC (B.pi0Mor V) l.1)=false:=by
     cases hc2 : z8 (fun y=>Q (B.compInR W V y)) (nC (B.pi0Mor V) l.1)
     ·rfl
     ·exfalso;apply S;have v:=(q3 _ _).mp hc2
      have:l=wo (nC (B.pi0Mor V) l.1):=(q7 l).symm
      rw[this,←v]
    rw[h2,Bool.and_false];rfl
  ·intro g T
   apply y0;intro l;dsimp only[h];have h1:z8 (fun x=>Q (B.compInL W V x)) (nC (B.pi0Mor W) g.1)=false:=by
    cases hc1 : z8 (fun x=>Q (B.compInL W V x)) (nC (B.pi0Mor W) g.1)
    ·rfl
    ·exfalso;apply T;have v:=(q3 _ _).mp hc1
     have:g=wo (nC (B.pi0Mor W) g.1):=(q7 g).symm
     rw[this,←v]
   rw[h1,Bool.false_and];rfl
 have l0:zw C (fun q=>zw C (fun g=>zw C (fun l=>h q g l)))=
   zw C (fun g=>zw C (fun l=>zw C (fun q=>h q g l))):=by
  rw[yg C];apply qh;intro g;exact yg C (fun q l=>h q g l)
 have l9:(zw C fun b:Fin (2^B.pi0Obj N)=>C.comp
    (zw C fun l:Fin (2^B.pi0Mor V)=>w6 B C F G V b c (nC (B.pi0Mor V) l.1))
    (zw C fun g:Fin (2^B.pi0Mor W)=>w6 B C F G W a b (nC (B.pi0Mor W) g.1)))=
   zw C (fun g:Fin (2^B.pi0Mor W)=>zw C (fun l:Fin (2^B.pi0Mor V)=>zw C (fun b:Fin (2^B.pi0Obj N) =>
    C.comp (w6 B C F G V b c (nC (B.pi0Mor V) l.1)) (w6 B C F G W a b (nC (B.pi0Mor W) g.1))))):=by
  have h1:(zw C fun b:Fin (2^B.pi0Obj N)=>C.comp
     (zw C fun l:Fin (2^B.pi0Mor V)=>w6 B C F G V b c (nC (B.pi0Mor V) l.1))
     (zw C fun g:Fin (2^B.pi0Mor W)=>w6 B C F G W a b (nC (B.pi0Mor W) g.1)))=
    zw C (fun b:Fin (2^B.pi0Obj N)=>zw C (fun g:Fin (2^B.pi0Mor W)=>zw C (fun l:Fin (2^B.pi0Mor V) =>
     C.comp (w6 B C F G V b c (nC (B.pi0Mor V) l.1)) (w6 B C F G W a b (nC (B.pi0Mor W) g.1))))):=by
   apply qh;intro b;rw[qm];apply qh;intro g;exact qf C _ _
  rw[h1,yg C];apply qh;intro g;exact yg C _
 rw[lb,l0,l9];apply qh;intro g;apply qh;intro l
 let d:=nC (B.pi0Mor W) g.1
 let e:=nC (B.pi0Mor V) l.1
 by_cases hcompat:z8 (fun j=>d (B.tgtMap W j)) (fun j=>e (B.srcMap V j))=true
 ·have z:(fun j=>d (B.tgtMap W j))=(fun j=>e (B.srcMap V j)):=
   (q3 _ _).mp hcompat
  have o:∀ j,d (B.tgtMap W j)=e (B.srcMap V j):=fun j=>cF z j
  let Q:=B.compGlueColor W V d e o
  rw[qq C (wo Q)]
  ·dsimp only[h]
   rw[q0];have l4:z8 (fun x=>Q (B.compInL W V x)) d=true:=(q3 _ _).mpr (funext (B.compGlueColor_inL W V d e o))
   have w:z8 (fun y=>Q (B.compInR W V y)) e=true:=(q3 _ _).mpr (funext (B.compGlueColor_inR W V d e o))
   rw[l4,w,Bool.and_self,if_pos rfl]
   let E:Fin (2^B.pi0Obj N):=wo (fun j=>d (B.tgtMap W j))
   rw[qq C E]
   ·
    by_cases hS:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) a.1)=true
    ·have L:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) a.1:=
      (q3 _ _).mp hS
     have l1:(fun i=>Q (B.srcMap (B.comp V W) i))=nC (B.pi0Obj M) a.1:=by funext i;dsimp only[Q];rw[B.srcMap_comp,B.compGlueColor_inL];exact cF L i
     by_cases hT:z8 (fun k=>e (B.tgtMap V k)) (nC (B.pi0Obj P) c.1)=true
     ·have K:(fun k=>e (B.tgtMap V k))=nC (B.pi0Obj P) c.1:=
       (q3 _ _).mp hT
      have Z:(fun k=>Q (B.tgtMap (B.comp V W) k))=nC (B.pi0Obj P) c.1:=by funext k;dsimp only[Q];rw[B.tgtMap_comp,B.compGlueColor_inR];exact cF K k
      have Y:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) E.1:=(q0 _).symm
      have l8:(fun j=>e (B.srcMap V j))=nC (B.pi0Obj N) E.1:=z.symm.trans Y
      rw[zp B C F G (B.comp V W) a c Q l1 Z,
       zp B C F G V E c e l8 K,
       zp B C F G W a E d L Y]
      have l7:=B.restrictMor_comp W V (fun x=>!(Q x));have l6:=B.restrictMor_comp W V Q;have X:(fun x=>Q (B.compInL W V x))=d:=funext (B.compGlueColor_inL W V d e o);have U:(fun y=>Q (B.compInR W V y))=e:=funext (B.compGlueColor_inR W V d e o);have R:F.map (B.restrictMor (B.comp V W) (fun x=>!(Q x)))=
        homCast (C:=cS C)
         (cG (fun p=>F.obj (rO B M (fun i=>!(p i)))) (L.trans l1.symm))
         (cG (fun p=>F.obj (rO B P (fun k=>!(p k)))) (K.trans Z.symm))
         (C.comp (F.map (B.restrictMor V (fun y=>!(e y)))) (homCast (C:=cS C) rfl (cG (fun p=>F.obj (rO B N (fun j=>!(p j)))) z) (F.map (B.restrictMor W (fun x=>!(d x)))))):=by
       rw[l7,zy (bZ B) (cM C) F,F.map_comp,
        zy (bZ B) (cM C) F]
       have ld:∀(u t:Fin (B.pi0Mor W)->Bool) (l2:u=t)
         (s r:Fin (B.pi0Mor V)->Bool) (w:s=r)
         (eM:F.obj (rO B M (fun i=>u (B.srcMap W i)))=F.obj (rO B M (fun i=>!(Q (B.srcMap (B.comp V W) i)))))
         (eN:F.obj (rO B N (fun j=>u (B.tgtMap W j)))=F.obj (rO B N (fun j=>s (B.srcMap V j))))
         (eP:F.obj (rO B P (fun k=>s (B.tgtMap V k)))=F.obj (rO B P (fun k=>!(Q (B.tgtMap (B.comp V W) k)))))
         (eM':F.obj (rO B M (fun i=>t (B.srcMap W i)))=F.obj (rO B M (fun i=>!(Q (B.srcMap (B.comp V W) i)))))
         (eN':F.obj (rO B N (fun j=>t (B.tgtMap W j)))=F.obj (rO B N (fun j=>r (B.srcMap V j))))
         (eP':F.obj (rO B P (fun k=>r (B.tgtMap V k)))=F.obj (rO B P (fun k=>!(Q (B.tgtMap (B.comp V W) k))))),
         homCast (C:=cS C) eM eP
          (C.comp (F.map (B.restrictMor V s)) (homCast (C:=cS C) rfl eN (F.map (B.restrictMor W u))))=
         homCast (C:=cS C) eM' eP'
          (C.comp (F.map (B.restrictMor V r)) (homCast (C:=cS C) rfl eN' (F.map (B.restrictMor W t)))):=by
        intro u t l2 s r w;subst l2;subst w;intro _ _ _ _ _ _;rfl
       exact ld (fun x=>!(Q (B.compInL W V x))) (fun x=>!(d x)) (cG (fun f x=>!(f x)) X)
        (fun y=>!(Q (B.compInR W V y))) (fun y=>!(e y)) (cG (fun f y=>!(f y)) U)
        _ _ _ _ _ _
      have O:G.map (B.restrictMor (B.comp V W) Q)=
        homCast (C:=cS C)
         (cG (fun p=>G.obj (rO B M p)) (L.trans l1.symm))
         (cG (fun p=>G.obj (rO B P p)) (K.trans Z.symm))
         (C.comp (G.map (B.restrictMor V e)) (homCast (C:=cS C) rfl (cG (fun p=>G.obj (rO B N p)) z) (G.map (B.restrictMor W d)))):=by
       rw[l6,zy (bZ B) (cM C) G,G.map_comp,
        zy (bZ B) (cM C) G]
       have lc:∀(u t:Fin (B.pi0Mor W)->Bool) (l2:u=t)
         (s r:Fin (B.pi0Mor V)->Bool) (w:s=r)
         (eM:G.obj (rO B M (fun i=>u (B.srcMap W i)))=G.obj (rO B M (fun i=>Q (B.srcMap (B.comp V W) i))))
         (eN:G.obj (rO B N (fun j=>u (B.tgtMap W j)))=G.obj (rO B N (fun j=>s (B.srcMap V j))))
         (eP:G.obj (rO B P (fun k=>s (B.tgtMap V k)))=G.obj (rO B P (fun k=>Q (B.tgtMap (B.comp V W) k))))
         (eM':G.obj (rO B M (fun i=>t (B.srcMap W i)))=G.obj (rO B M (fun i=>Q (B.srcMap (B.comp V W) i))))
         (eN':G.obj (rO B N (fun j=>t (B.tgtMap W j)))=G.obj (rO B N (fun j=>r (B.srcMap V j))))
         (eP':G.obj (rO B P (fun k=>r (B.tgtMap V k)))=G.obj (rO B P (fun k=>Q (B.tgtMap (B.comp V W) k)))),
         homCast (C:=cS C) eM eP
          (C.comp (G.map (B.restrictMor V s)) (homCast (C:=cS C) rfl eN (G.map (B.restrictMor W u))))=
         homCast (C:=cS C) eM' eP'
          (C.comp (G.map (B.restrictMor V r)) (homCast (C:=cS C) rfl eN' (G.map (B.restrictMor W t)))):=by
        intro u t l2 s r w;subst l2;subst w;intro _ _ _ _ _ _;rfl
       exact lc (fun x=>Q (B.compInL W V x)) d X
        (fun y=>Q (B.compInR W V y)) e U _ _ _ _ _ _
      rw[R,O,y2 (cM C),zz];have J:∀(D A:Fin (B.pi0Obj N)->Bool) (l5:D=A)
        (fW:C.Hom (F.obj (rO B M (fun i=>!(d (B.srcMap W i))))) (F.obj (rO B N (fun j=>!(D j)))))
        (fV:C.Hom (F.obj (rO B N (fun j=>!(A j)))) (F.obj (rO B P (fun k=>!(e (B.tgtMap V k))))))
        (gW:C.Hom (G.obj (rO B M (fun i=>d (B.srcMap W i)))) (G.obj (rO B N D)))
        (gV:C.Hom (G.obj (rO B N A)) (G.obj (rO B P (fun k=>e (B.tgtMap V k)))))
        (eS:qs B C F G M (fun i=>d (B.srcMap W i))=qo B C F G M a)
        (eT:qs B C F G P (fun k=>e (B.tgtMap V k))=qo B C F G P c)
        (eN1:qs B C F G N D=qo B C F G N E)
        (eN2:qs B C F G N A=qo B C F G N E),
        homCast (C:=cS C) eS eT
         (C.tensorHom (C.comp fV (homCast (C:=cS C) rfl (cG (fun p=>F.obj (rO B N (fun j=>!(p j)))) l5) fW)) (C.comp gV (homCast (C:=cS C) rfl (cG (fun p=>G.obj (rO B N p)) l5) gW)))=
        C.comp
         (homCast (C:=cS C) eN2 eT (C.tensorHom fV gV))
         (homCast (C:=cS C) eS eN1 (C.tensorHom fW gW)):=by
       intro D A l5;subst l5;intro fW fV gW gV eS eT eN1 eN2;rw[u5,tC C];rfl
      exact J (fun j=>d (B.tgtMap W j)) (fun j=>e (B.srcMap V j)) z _ _ _ _ _ _ _ _
     ·have K:(fun k=>e (B.tgtMap V k))≠nC (B.pi0Obj P) c.1:=
       fun v=>hT ((q3 _ _).mpr v)
      have Z:(fun k=>Q (B.tgtMap (B.comp V W) k))≠nC (B.pi0Obj P) c.1:=by intro v;apply K;funext k;rw[←B.compGlueColor_inR W V d e o,←B.tgtMap_comp];exact cF v k
      rw[qz B C F G (B.comp V W) a c Q Z,
       qz B C F G V E c e K,zC C]
    ·have L:(fun i=>d (B.srcMap W i))≠nC (B.pi0Obj M) a.1:=
      fun v=>hS ((q3 _ _).mpr v)
     have l1:(fun i=>Q (B.srcMap (B.comp V W) i))≠nC (B.pi0Obj M) a.1:=by intro v;apply L;funext i;rw[←B.compGlueColor_inL W V d e o,←B.srcMap_comp];exact cF v i
     rw[z1 B C F G (B.comp V W) a c Q l1,
      z1 B C F G W a E d L,cZ C]
   ·intro b hb;rw[qz B C F G W a b d,cZ C];intro v;apply hb
    have:b=wo (nC (B.pi0Obj N) b.1):=(q7 b).symm
    rw[this,←v]
  ·intro q hq;dsimp only[h]
   by_cases h12:(z8 (fun x=>nC (B.pi0Mor (B.comp V W)) q.1 (B.compInL W V x)) d && z8 (fun y=>nC (B.pi0Mor (B.comp V W)) q.1 (B.compInR W V y)) e)=true
   ·exfalso;apply hq
    have ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h12;have l4:=(q3 _ _).mp h1;have w:=(q3 _ _).mp h2;have la:=B.compGlueColor_uniq W V d e o (nC (B.pi0Mor (B.comp V W)) q.1)
     (fun x=>cF l4 x) (fun y=>cF w y)
    have:q=wo (nC (B.pi0Mor (B.comp V W)) q.1):=(q7 q).symm
    rw[this,la]
   ·rw[if_neg h12]
 ·
  have l3:(fun j=>d (B.tgtMap W j))≠(fun j=>e (B.srcMap V j)):=fun v=>hcompat ((q3 _ _).mpr v)
  rw[y0 C,y0 C]
  ·intro b
   by_cases hb:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) b.1
   ·rw[z1 B C F G V b c e,zC C];intro v;exact l3 (hb.trans v.symm)
   ·rw[qz B C F G W a b d hb,cZ C]
  ·intro q;dsimp only[h];rw[if_neg];intro h12;have ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h12;have l4:=(q3 _ _).mp h1;have w:=(q3 _ _).mp h2;apply l3;funext j;dsimp only[d,e];rw[←cF l4 (B.tgtMap W j),←cF w (B.srcMap V j),B.comp_gluing W V j]
def ac (C:sA) {m n:Nat} (e:zt m n)
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj)
  (f:∀ k:Fin m,kI C.toSmallCat (X k) (Y (e.toFun k))):
  kI C.toSmallCat (C.biproduct m X) (C.biproduct n Y) where
 hom:=zw C fun k=>C.comp (C.inj Y (e.toFun k)) (C.comp (f k).hom (C.proj X k))
 inv:=zw C fun l =>
  C.comp (C.inj X (e.invFun l))
   (C.comp (homCast (C:=C.toSmallCat) (cG Y (e.right_inv l)) rfl (f (e.invFun l)).inv) (C.proj Y l))
 hom_inv:=by
  apply kk C X;intro k₀;rw[C.id_comp,C.comp_assoc];have h1:C.comp (zw C fun k=>C.comp (C.inj Y (e.toFun k)) (C.comp (f k).hom (C.proj X k))) (C.inj X k₀)=
    C.comp (C.inj Y (e.toFun k₀)) (f k₀).hom:=by
   rw[qf,qq C k₀]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro k b;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne X k k₀ b,C.comp_zero,C.comp_zero]
  rw[h1,qf,qq C (e.toFun k₀)]
  ·rw[C.comp_assoc,C.comp_assoc,←C.comp_assoc (C.proj Y (e.toFun k₀)),
    C.proj_inj_eq,C.id_comp]
   have c:∀(k₁:Fin m) (b:k₁=k₀)
     (eY:Y (e.toFun k₁)=Y (e.toFun k₀)),
     C.comp (C.inj X k₁)
      (C.comp (homCast (C:=C.toSmallCat) eY rfl (f k₁).inv) (f k₀).hom)=C.inj X k₀:=by
    intro k₁ b eY;subst b;dsimp only[homCast];rw[(f k₁).hom_inv,C.comp_id]
   exact c (e.invFun (e.toFun k₀)) (e.left_inv k₀) _
  ·intro l hl
   rw[C.comp_assoc,C.comp_assoc,←C.comp_assoc (C.proj Y l),
    C.proj_inj_ne Y l (e.toFun k₀) hl,C.zero_comp,C.comp_zero,C.comp_zero]
 inv_hom:=by
  apply kk C Y;intro l₀;rw[C.id_comp,C.comp_assoc]
  have h1:C.comp (zw C fun l =>
     C.comp (C.inj X (e.invFun l))
      (C.comp (homCast (C:=C.toSmallCat) (cG Y (e.right_inv l)) rfl (f (e.invFun l)).inv)
       (C.proj Y l))) (C.inj Y l₀)=
    C.comp (C.inj X (e.invFun l₀))
     (homCast (C:=C.toSmallCat) (cG Y (e.right_inv l₀)) rfl (f (e.invFun l₀)).inv):=by
   rw[qf,qq C l₀]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro l hl;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne Y l l₀ hl,C.comp_zero,C.comp_zero]
  rw[h1,qf,qq C (e.invFun l₀)]
  ·rw[C.comp_assoc,C.comp_assoc,←C.comp_assoc (C.proj X (e.invFun l₀)),
    C.proj_inj_eq,C.id_comp]
   have a:∀(k:Fin m) (l:Fin n) (d:e.toFun k=l),
     C.comp (C.inj Y (e.toFun k))
      (C.comp (f k).hom (homCast (C:=C.toSmallCat) (cG Y d) rfl (f k).inv))=
      C.inj Y l:=by
    intro k l d;subst d;dsimp only[homCast];rw[(f k).inv_hom,C.comp_id]
   exact a (e.invFun l₀) l₀ (e.right_inv l₀)
  ·intro k b
   rw[C.comp_assoc,C.comp_assoc,←C.comp_assoc (C.proj X k),
    C.proj_inj_ne X k (e.invFun l₀) b,C.zero_comp,C.comp_zero,C.comp_zero]
theorem w5 (C:sA) {m n:Nat} (e:zt m n)
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj)
  (f:∀ k:Fin m,kI (cS C) (X k) (Y (e.toFun k))) (k₀:Fin m):
  C.comp (ac C e X Y f).hom (C.inj X k₀)=
   C.comp (C.inj Y (e.toFun k₀)) (f k₀).hom:=by
 dsimp only[ac];rw[qf,qq C k₀]
 ·rw[cA C,cA C,pE C,cI C]
 ·intro k hk;rw[cA C,cA C,pN C X k k₀ hk,cZ C,cZ C]
theorem ab (C:sA) {m n:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj) {Z:C.Obj}
  (f g:C.Hom (cO C (C.biproduct m X) (C.biproduct n Y)) Z)
  (h:∀(a:Fin m) (b:Fin n), C.comp f (C.tensorHom (C.inj X a) (C.inj Y b))= C.comp g (C.tensorHom (C.inj X a) (C.inj Y b))):f=g:=by
 have c:C.id (cO C (C.biproduct m X) (C.biproduct n Y))=
   zw C (fun a=>zw C (fun b =>
    C.comp (C.tensorHom (C.inj X a) (C.inj Y b)) (C.tensorHom (C.proj X a) (C.proj Y b)))):=by
  rw[←tI C,←z5 C X,←z5 C Y,zu];apply qh;intro a;rw[zb];apply qh;intro b;rw[tC C]
 calc f=C.comp f (C.id _):=(cI C f).symm
   _=zw C (fun a=>zw C (fun b =>
         C.comp (C.comp f (C.tensorHom (C.inj X a) (C.inj Y b))) (C.tensorHom (C.proj X a) (C.proj Y b)))):=by
       rw[c,qm];apply qh;intro a;rw[qm];apply qh;intro b;rw[←cA C]
   _=zw C (fun a=>zw C (fun b =>
         C.comp (C.comp g (C.tensorHom (C.inj X a) (C.inj Y b))) (C.tensorHom (C.proj X a) (C.proj Y b)))):=by
       apply qh;intro a;apply qh;intro b;rw[h a b]
   _=C.comp g (C.id _):=by rw[c,qm];apply qh;intro a;rw[qm];apply qh;intro b;rw[←cA C]
   _=g:=cI C g
theorem p4 (C:sA) {m n p:Nat}
  (X:Fin m->C.Obj) (Y:Fin n->C.Obj) (Z:Fin p->C.Obj) {W:C.Obj}
  (f g:C.Hom (cO C (cO C (C.biproduct m X) (C.biproduct n Y)) (C.biproduct p Z)) W)
  (h:∀(a:Fin m) (b:Fin n) (c:Fin p), C.comp f (C.tensorHom (C.tensorHom (C.inj X a) (C.inj Y b)) (C.inj Z c))= C.comp g (C.tensorHom (C.tensorHom (C.inj X a) (C.inj Y b)) (C.inj Z c))):f=g:=by
 have d:C.id (cO C (cO C (C.biproduct m X) (C.biproduct n Y)) (C.biproduct p Z))=
   zw C (fun a=>zw C (fun b=>zw C (fun c =>
    C.comp (C.tensorHom (C.tensorHom (C.inj X a) (C.inj Y b)) (C.inj Z c)) (C.tensorHom (C.tensorHom (C.proj X a) (C.proj Y b)) (C.proj Z c))))):=by
  rw[←tI C,←tI C,←z5 C X,←z5 C Y,←z5 C Z,
   zu,zu]
  apply qh;intro a;rw[zb];rw[←yg C];apply qh;intro c;rw[zb,zu];apply qh;intro b;rw[tC C,tC C]
 calc f=C.comp f (C.id _):=(cI C f).symm
   _=zw C (fun a=>zw C (fun b=>zw C (fun c =>
         C.comp (C.comp f (C.tensorHom (C.tensorHom (C.inj X a) (C.inj Y b)) (C.inj Z c))) (C.tensorHom (C.tensorHom (C.proj X a) (C.proj Y b)) (C.proj Z c))))):=by
       rw[d,qm];apply qh;intro a;rw[qm];apply qh;intro b;rw[qm];apply qh;intro c;rw[←cA C]
   _=zw C (fun a=>zw C (fun b=>zw C (fun c =>
         C.comp (C.comp g (C.tensorHom (C.tensorHom (C.inj X a) (C.inj Y b)) (C.inj Z c))) (C.tensorHom (C.tensorHom (C.proj X a) (C.proj Y b)) (C.proj Z c))))):=by
       apply qh;intro a;apply qh;intro b;apply qh;intro c;rw[h a b c]
   _=C.comp g (C.id _):=by rw[d,qm];apply qh;intro a;rw[qm];apply qh;intro b;rw[qm];apply qh;intro c;rw[←cA C]
   _=g:=cI C g
def y5 (B:cD):Fin (2^B.pi0Obj B.unitObj):=⟨0,by rw[B.pi0Obj_unit];omega⟩
theorem v4 (B:cD) (k:Fin (2^B.pi0Obj B.unitObj)):
  k=y5 B:=by
 apply fZ;have hlt:k.1<1:=lE k.2 (by rw[B.pi0Obj_unit])
 show k.1=0
 omega
def wf (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)):
  kI (cS C) (cU C) (w0 B C F G B.unitObj):=
 let b:=y5 B
 let c:=nC (B.pi0Obj B.unitObj) b.1
 let a:kI (cS C) (qo B C F G B.unitObj b) (w0 B C F G B.unitObj):=
  { hom:=C.inj (qo B C F G B.unitObj) b
    inv:=C.proj (qo B C F G B.unitObj) b
    hom_inv:=pE C _ b
    inv_hom:=by
      apply kk C (qo B C F G B.unitObj);intro k
      rw[v4 B k,iC C,cA C,pE C,cI C] }
 q2 (ql (lU C (cU C)))
  (q2 (qg (cM C) (q2 (uS F) (ql (zn F (rU B (fun i=>!(c i)))))) (q2 (uS G) (ql (zn G (rU B c))))) a)
def yf {m n:Nat} (h:m=n):zt m n where
 toFun k:=⟨k.1,h ▸ k.2⟩
 invFun k:=⟨k.1,h.symm ▸ k.2⟩
 left_inv _:=fZ rfl
 right_inv _:=fZ rfl
def qa (B:cD) (M N:B.Obj):
  zt (2^B.pi0Obj M*2^B.pi0Obj N) (2^B.pi0Obj (B.tensorObj M N)):=
 wp (yl (B.pi0Obj M) (B.pi0Obj N))
  (yf (cG (2^·) (pT B M N).symm))
theorem qd (B:cD) (M N:B.Obj)
  (k:Fin (2^B.pi0Obj M*2^B.pi0Obj N)):
  splitColorCastL (pT B M N)
   (nC (B.pi0Obj (B.tensorObj M N)) ((qa B M N).toFun k).1)=
   nC (B.pi0Obj M) (q8 k).1:=by
 funext i;dsimp only[splitColorCastL,qa,wp,yf,yl];change nC (B.pi0Obj M+B.pi0Obj N)
  (wo (wi (nC (B.pi0Obj M) (q8 k).1) (nC (B.pi0Obj N) (q9 k).1))).1
  ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩=_
 rw[q0];dsimp only[wi]
 cases Nat.decLt i.1 (B.pi0Obj M) with
 |isTrue _=>rfl
 |isFalse h=>exact absurd i.2 h
theorem qe (B:cD) (M N:B.Obj)
  (k:Fin (2^B.pi0Obj M*2^B.pi0Obj N)):
  splitColorCastR (pT B M N)
   (nC (B.pi0Obj (B.tensorObj M N)) ((qa B M N).toFun k).1)=
   nC (B.pi0Obj N) (q9 k).1:=by
 funext j;dsimp only[splitColorCastR,qa,wp,yf,yl];change nC (B.pi0Obj M+B.pi0Obj N)
  (wo (wi (nC (B.pi0Obj M) (q8 k).1) (nC (B.pi0Obj N) (q9 k).1))).1
  ⟨B.pi0Obj M+j.1,Nat.add_lt_add_left j.2 _⟩=_
 rw[q0];dsimp only[wi]
 cases Nat.decLt (B.pi0Obj M+j.1) (B.pi0Obj M) with
 |isTrue h=>omega
 |isFalse _=>exact cG (nC (B.pi0Obj N) (q9 k).1) (fZ (Nat.add_sub_cancel_left _ _))
def qn (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj)
  (k:Fin (2^B.pi0Obj M*2^B.pi0Obj N)):
  kI (cS C)
   (cO C (qo B C F G M (q8 k)) (qo B C F G N (q9 k)))
   (qo B C F G (B.tensorObj M N) ((qa B M N).toFun k)):=
 let P:=nC (B.pi0Obj (B.tensorObj M N)) ((qa B M N).toFun k).1
 let b:splitColorCastL (pT B M N) P=nC (B.pi0Obj M) (q8 k).1:=qd B M N k
 let a:splitColorCastR (pT B M N) P=nC (B.pi0Obj N) (q9 k).1:=qe B M N k
 let d:splitColorCastL (pT B M N) (fun i=>!(P i))=
   (fun i=>!(nC (B.pi0Obj M) (q8 k).1 i)):=
  fE fun i=>cG (!·) (cF b i)
 let c:splitColorCastR (pT B M N) (fun i=>!(P i))=
   (fun j=>!(nC (B.pi0Obj N) (q9 k).1 j)):=
  fE fun j=>cG (!·) (cF a j)
 q2
  (qt (cM C) (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) (q8 k).1 i)))) (G.obj (rO B M (nC (B.pi0Obj M) (q8 k).1))) (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) (q9 k).1 j)))) (G.obj (rO B N (nC (B.pi0Obj N) (q9 k).1))))
  (qg (cM C) (q2 ((tS F) _ _) (q2 (qj (cS C) (cG F.obj (cY B.tensorObj (cG (rO B M) d.symm) (cG (rO B N) c.symm)))) (ql (zn F (rT B M N (fun i=>!(P i))))))) (q2 ((tS G) _ _) (q2 (qj (cS C) (cG G.obj (cY B.tensorObj (cG (rO B M) b.symm) (cG (rO B N) a.symm)))) (ql (zn G (rT B M N P))))))
def qr (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj):
  kI (cS C)
   (cO C (w0 B C F G M) (w0 B C F G N))
   (w0 B C F G (B.tensorObj M N)):=
 q2
  (u7 C (qo B C F G M) (qo B C F G N))
  (ac C (qa B M N) _ (qo B C F G (B.tensorObj M N)) (qn B C F G M N))
theorem qp (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj)
  (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N)):
  C.comp (qr B C F G M N).hom
    (C.tensorHom (C.inj (qo B C F G M) a) (C.inj (qo B C F G N) b))=
   C.comp (C.inj (qo B C F G (B.tensorObj M N)) ((qa B M N).toFun (q5 a b)))
    (C.comp (qn B C F G M N (q5 a b)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G M) (qc a b).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G N) (qb a b).symm) (C.id _)))):=by
 dsimp only[qr,q2];rw[cA C,vv,←cA C,w5,cA C]
theorem qv (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj)
  (a:Fin (2^B.pi0Obj M)) (b:Fin (2^B.pi0Obj N)):
  let P:=nC (B.pi0Obj (B.tensorObj M N)) ((qa B M N).toFun (q5 a b)).1
  let d:splitColorCastL (pT B M N) P=nC (B.pi0Obj M) a.1:=(qd B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc a b))
  let c:splitColorCastR (pT B M N) P=nC (B.pi0Obj N) b.1:=(qe B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb a b))
  let f:splitColorCastL (pT B M N) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj M) a.1 i)):=fE fun i=>cG (!·) (cF d i)
  let e:splitColorCastR (pT B M N) (fun i=>!(P i))=(fun j=>!(nC (B.pi0Obj N) b.1 j)):=fE fun j=>cG (!·) (cF c j)
  C.comp (qn B C F G M N (q5 a b)).hom
    (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G M) (qc a b).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G N) (qb a b).symm) (C.id _)))=
   C.comp
    (C.tensorHom (C.comp (F.map (rT B M N (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B M) f.symm) (cG (rO B N) e.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B M N P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B M) d.symm) (cG (rO B N) c.symm))) (C.id _)) ((tS G) _ _).hom)))
    (qt (cM C) (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i)))) (G.obj (rO B M (nC (B.pi0Obj M) a.1))) (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) b.1 j)))) (G.obj (rO B N (nC (B.pi0Obj N) b.1)))).hom:=by
 have g:∀(a':Fin (2^B.pi0Obj M)) (b':Fin (2^B.pi0Obj N))
   (k:a'=a) (h:b'=b)
   (P:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
   (q:splitColorCastL (pT B M N) P=nC (B.pi0Obj M) a'.1)
   (o:splitColorCastR (pT B M N) P=nC (B.pi0Obj N) b'.1)
   (d:splitColorCastL (pT B M N) P=nC (B.pi0Obj M) a.1)
   (c:splitColorCastR (pT B M N) P=nC (B.pi0Obj N) b.1),
   let p:splitColorCastL (pT B M N) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj M) a'.1 i)):=fE fun i=>cG (!·) (cF q i)
   let l:splitColorCastR (pT B M N) (fun i=>!(P i))=(fun j=>!(nC (B.pi0Obj N) b'.1 j)):=fE fun j=>cG (!·) (cF o j)
   let f:splitColorCastL (pT B M N) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj M) a.1 i)):=fE fun i=>cG (!·) (cF d i)
   let e:splitColorCastR (pT B M N) (fun i=>!(P i))=(fun j=>!(nC (B.pi0Obj N) b.1 j)):=fE fun j=>cG (!·) (cF c j)
   C.comp
    (C.comp (C.tensorHom (C.comp (F.map (rT B M N (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B M) p.symm) (cG (rO B N) l.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B M N P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B M) q.symm) (cG (rO B N) o.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (G.obj (rO B M (nC (B.pi0Obj M) a'.1))) (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) b'.1 j)))) (G.obj (rO B N (nC (B.pi0Obj N) b'.1)))).hom)
    (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G M) k.symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G N) h.symm) (C.id _)))=
   C.comp
    (C.tensorHom (C.comp (F.map (rT B M N (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B M) f.symm) (cG (rO B N) e.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B M N P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B M) d.symm) (cG (rO B N) c.symm))) (C.id _)) ((tS G) _ _).hom)))
    (qt (cM C) (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i)))) (G.obj (rO B M (nC (B.pi0Obj M) a.1))) (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) b.1 j)))) (G.obj (rO B N (nC (B.pi0Obj N) b.1)))).hom:=by
  intro a' b' k h;subst k;subst h;intro P q o d c;dsimp only[homCast];rw[tI C,cI C]
 intro P d c f e;dsimp only[qn,q2,qg,qj,ql,zn];simp only[cA C];rw[←cA C (C.tensorHom _ _)];exact g (q8 (q5 a b)) (q9 (q5 a b))
  (qc a b) (qb a b) P
  (qd B M N (q5 a b)) (qe B M N (q5 a b)) d c
theorem wm {k₁ k₂ k:Nat} (c:k=k₁+k₂) (b a:Fin k->Bool):
  b=a↔splitColorCastL c b=splitColorCastL c a∧splitColorCastR c b=splitColorCastR c a:=by
 constructor
 ·intro h;subst h;exact ⟨rfl,rfl⟩
 ·intro ⟨hL,hR⟩;funext i
  by_cases hi:i.1<k₁
  ·have:=cF hL ⟨i.1,hi⟩
   dsimp only[splitColorCastL] at this;exact this
  ·have hi1:i.1<k:=i.2;have d:i.1 - k₁<k₂:=by omega
   have:=cF hR ⟨i.1 - k₁,d⟩
   dsimp only[splitColorCastR] at this;have e:(⟨k₁+(i.1 - k₁),by omega⟩:Fin k)=i:=fZ (Nat.add_sub_of_le (Nat.le_of_not_lt hi));rw[e] at this;exact this
theorem jz (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) {o g l f:B.Obj}
  (a:B.Hom o g) (e:B.Hom l f):
  C.comp (zf B C F G (B.tensorHom a e)) (qr B C F G o l).hom=
   C.comp (qr B C F G g f).hom (C.tensorHom (zf B C F G a) (zf B C F G e)):=by
 apply ab C (qo B C F G o) (qo B C F G l);intro v t;apply vd C (qo B C F G (B.tensorObj g f));intro b
 let hf:=qa B o l
 let lb:=qa B g f
 let s:=q8 (lb.invFun b)
 let r:=q9 (lb.invFun b)
 have J:b=(qa B g f).toFun (q5 s r):=by rw[z2,lb.right_inv]
 rw[cA C (zf B C F G (B.tensorHom a e)),qp,
  ←cA C (zf B C F G (B.tensorHom a e)),←cA C (C.proj _ b),
  zm,qf]
 have hb:C.comp (zf B C F G a) (C.inj (qo B C F G o) v)=
   zw C (fun lh=>C.comp (C.inj (qo B C F G g) lh) (zw C fun L:Fin (2^B.pi0Mor a)=>w6 B C F G a v lh (nC (B.pi0Mor a) L.1))):=by
  rw[←iC C (C.comp (zf B C F G a) _),←z5 C (qo B C F G g),
   qf]
  apply qh;intro lh;rw[cA C,zm]
 have ha:C.comp (zf B C F G e) (C.inj (qo B C F G l) t)=
   zw C (fun lc=>C.comp (C.inj (qo B C F G f) lc) (zw C fun K:Fin (2^B.pi0Mor e)=>w6 B C F G e t lc (nC (B.pi0Mor e) K.1))):=by
  rw[←iC C (C.comp (zf B C F G e) _),←z5 C (qo B C F G f),
   qf]
  apply qh;intro lc;rw[cA C,zm]
 have hm:C.comp (C.proj (qo B C F G (B.tensorObj g f)) b)
   (C.comp (C.comp (qr B C F G g f).hom (C.tensorHom (zf B C F G a) (zf B C F G e))) (C.tensorHom (C.inj (qo B C F G o) v) (C.inj (qo B C F G l) t)))=
   zw C (fun L:Fin (2^B.pi0Mor a)=>zw C (fun K:Fin (2^B.pi0Mor e) =>
    C.comp (homCast (C:=cS C) rfl (cG (qo B C F G (B.tensorObj g f)) J.symm) (C.comp (qn B C F G g f (q5 s r)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G g) (qc s r).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G f) (qb s r).symm) (C.id _))))) (C.tensorHom (w6 B C F G a v s (nC (B.pi0Mor a) L.1)) (w6 B C F G e t r (nC (B.pi0Mor e) K.1))))):=by
  rw[cA C (qr B C F G g f).hom,←tC C,hb,ha,zu,
   qm,qm]
  rw[qq C s]
  ·rw[zb,qm,qm];rw[qq C r]
   ·rw[tC C,←cA C (qr B C F G g f).hom,
     qp,cA C,cA C,
     ←cA C (C.proj _ b),yo C _ J,
     ←cA C (qn B C F G g f (q5 s r)).hom,
     ←cA C (homCast (C:=cS C) rfl (cG (qo B C F G (B.tensorObj g f)) J.symm) (C.id _)),
     zs,zu,qm]
    apply qh;intro L;rw[zb,qm]
   ·intro lc ly
    rw[tC C,←cA C (qr B C F G g f).hom,
     qp,cA C,cA C,
     ←cA C (C.proj _ b),pN C]
    ·rw[zC C]
    ·intro hEq;apply ly;have h1:=cG lb.invFun (J.symm.trans hEq);rw[lb.left_inv,lb.left_inv] at h1;have h2:=cG q9 h1;rw[qb,qb] at h2;exact h2.symm
  ·intro lh lz;rw[zb,qm,qm];apply y0;intro lc
   rw[tC C,←cA C (qr B C F G g f).hom,
    qp,cA C,cA C,
    ←cA C (C.proj _ b),pN C]
   ·rw[zC C]
   ·intro hEq;apply lz;have h1:=cG lb.invFun (J.symm.trans hEq);rw[lb.left_inv,lb.left_inv] at h1;have h2:=cG q8 h1;rw[qc,qc] at h2;exact h2.symm
 rw[hm]
 let he:zt (2^B.pi0Mor a*2^B.pi0Mor e) (2^B.pi0Mor (B.tensorHom a e)):=
  wp (yl (B.pi0Mor a) (B.pi0Mor e))
   (yf (cG (2^·) (B.pi0Mor_tensor a e).symm))
 have lq:(zw C fun q:Fin (2^B.pi0Mor (B.tensorHom a e)) =>
   C.comp (w6 B C F G (B.tensorHom a e) (hf.toFun (q5 v t)) b (nC (B.pi0Mor (B.tensorHom a e)) q.1))
    (C.comp (qn B C F G o l (q5 v t)).hom
     (C.tensorHom
      (homCast (C:=cS C) rfl (cG (qo B C F G o) (qc v t).symm) (C.id _))
      (homCast (C:=cS C) rfl (cG (qo B C F G l) (qb v t).symm) (C.id _)))))=
   zw C (fun L:Fin (2^B.pi0Mor a)=>zw C (fun K:Fin (2^B.pi0Mor e) =>
    C.comp (w6 B C F G (B.tensorHom a e) (hf.toFun (q5 v t)) b (nC (B.pi0Mor (B.tensorHom a e)) (he.toFun (q5 L K)).1)) (C.comp (qn B C F G o l (q5 v t)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G o) (qc v t).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G l) (qb v t).symm) (C.id _)))))):=by
  rw[←kn C he,←jm C];apply qh;intro k;rw[z2]
 rw[lq];apply qh;intro L;apply qh;intro K
 let z:=nC (B.pi0Mor a) L.1
 let y:=nC (B.pi0Mor e) K.1
 let Q:=nC (B.pi0Mor (B.tensorHom a e)) (he.toFun (q5 L K)).1
 have hh:splitColorCastL (B.pi0Mor_tensor a e) Q=z:=by
  funext c;dsimp only[splitColorCastL,Q,z,he,wp,yf,yl];change nC (B.pi0Mor a+B.pi0Mor e)
   (wo (wi (nC (B.pi0Mor a) (q8 (q5 L K)).1) (nC (B.pi0Mor e) (q9 (q5 L K)).1))).1
   ⟨c.1,Nat.lt_of_lt_of_le c.2 (Nat.le_add_right _ _)⟩=_
  rw[q0];dsimp only[wi]
  cases Nat.decLt c.1 (B.pi0Mor a) with
  |isTrue _=>rw[qc]
  |isFalse h=>exact absurd c.2 h
 have hg:splitColorCastR (B.pi0Mor_tensor a e) Q=y:=by
  funext d;dsimp only[splitColorCastR,Q,y,he,wp,yf,yl];change nC (B.pi0Mor a+B.pi0Mor e)
   (wo (wi (nC (B.pi0Mor a) (q8 (q5 L K)).1) (nC (B.pi0Mor e) (q9 (q5 L K)).1))).1
   ⟨B.pi0Mor a+d.1,Nat.add_lt_add_left d.2 _⟩=_
  rw[q0];dsimp only[wi]
  cases Nat.decLt (B.pi0Mor a+d.1) (B.pi0Mor a) with
  |isTrue h=>omega
  |isFalse _ =>rw[qb];exact cG (nC (B.pi0Mor e) K.1) (fZ (Nat.add_sub_cancel_left _ _))
 have H:splitColorCastL (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))=
   (fun i=>z (B.srcMap a i)):=by
  funext i;have h1:=cF hh (B.srcMap a i);dsimp only[splitColorCastL] at h1 ⊢;rw[←h1];exact cG Q (fZ (B.srcMap_tensor_left a e i))
 have E:splitColorCastR (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))=
   (fun j=>y (B.srcMap e j)):=by
  funext j;have h1:=cF hg (B.srcMap e j);dsimp only[splitColorCastR] at h1 ⊢;rw[←h1];exact cG Q (fZ (B.srcMap_tensor_right a e j))
 have D:splitColorCastL (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i))=
   (fun i=>z (B.tgtMap a i)):=by
  funext i;have h1:=cF hh (B.tgtMap a i);dsimp only[splitColorCastL] at h1 ⊢;rw[←h1];exact cG Q (fZ (B.tgtMap_tensor_left a e i))
 have A:splitColorCastR (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i))=
   (fun j=>y (B.tgtMap e j)):=by
  funext j;have h1:=cF hg (B.tgtMap e j);dsimp only[splitColorCastR] at h1 ⊢;rw[←h1];exact cG Q (fZ (B.tgtMap_tensor_right a e j))
 have wm:∀ {k₁ k₂ k:Nat} (lu:k=k₁+k₂) (lj li:Fin k->Bool),
   lj=li↔(splitColorCastL lu lj=splitColorCastL lu li∧splitColorCastR lu lj=splitColorCastR lu li):=by
  intro k₁ k₂ k lu lj li;constructor
  ·intro hEq;subst hEq;exact ⟨rfl,rfl⟩
  ·intro ⟨h1,h2⟩;funext x
   cases Nat.decLt x.1 k₁ with
   |isTrue hlt =>
    have:=cF h1 ⟨x.1,hlt⟩
    dsimp only[splitColorCastL] at this;exact this
   |isFalse hge =>
    have lx:x.1 - k₁<k₂:=by omega
    have:=cF h2 ⟨x.1 - k₁,lx⟩
    dsimp only[splitColorCastR] at this;have ht:(⟨k₁+(x.1 - k₁),lE (Nat.add_lt_add_left lx k₁) lu.symm⟩:Fin k)=x:=fZ (Nat.add_sub_of_le (Nat.le_of_not_lt hge))
    rw[ht] at this;exact this
 have lf:splitColorCastL (pT B o l) (nC (B.pi0Obj (B.tensorObj o l)) (hf.toFun (q5 v t)).1)=
   nC (B.pi0Obj o) v.1:=by
  rw[qd B o l (q5 v t),qc]
 have ld:splitColorCastR (pT B o l) (nC (B.pi0Obj (B.tensorObj o l)) (hf.toFun (q5 v t)).1)=
   nC (B.pi0Obj l) t.1:=by
  rw[qe B o l (q5 v t),qb]
 have hd:splitColorCastL (pT B g f) (nC (B.pi0Obj (B.tensorObj g f)) b.1)=
   nC (B.pi0Obj g) s.1:=by
  rw[J,qd B g f (q5 s r),qc]
 have hc:splitColorCastR (pT B g f) (nC (B.pi0Obj (B.tensorObj g f)) b.1)=
   nC (B.pi0Obj f) r.1:=by
  rw[J,qe B g f (q5 s r),qb]
 by_cases hS1:(fun i=>z (B.srcMap a i))=nC (B.pi0Obj o) v.1
 ·by_cases hS2:(fun j=>y (B.srcMap e j))=nC (B.pi0Obj l) t.1
  ·by_cases hT1:(fun i=>z (B.tgtMap a i))=nC (B.pi0Obj g) s.1
   ·by_cases hT2:(fun j=>y (B.tgtMap e j))=nC (B.pi0Obj f) r.1
    ·
     have hs:(fun i=>Q (B.srcMap (B.tensorHom a e) i))=
       nC (B.pi0Obj (B.tensorObj o l)) (hf.toFun (q5 v t)).1:=
      (wm (pT B o l) _ _).mpr ⟨H.trans (hS1.trans lf.symm),E.trans (hS2.trans ld.symm)⟩
     have hr:(fun j=>Q (B.tgtMap (B.tensorHom a e) j))=
       nC (B.pi0Obj (B.tensorObj g f)) b.1:=
      (wm (pT B g f) _ _).mpr ⟨D.trans (hT1.trans hd.symm),A.trans (hT2.trans hc.symm)⟩
     rw[zp B C F G (B.tensorHom a e) _ b Q hs hr,
      zp B C F G a v s z hS1 hT1,
      zp B C F G e t r y hS2 hT2,
      qv B C F G o l v t,
      qv B C F G g f s r]
     have lv:C.comp (G.map (B.restrictMor (B.tensorHom a e) Q))
       (C.comp (G.map (rT B o l (fun i=>Q (B.srcMap (B.tensorHom a e) i))).inv) ((tS G) _ _).hom)=
       C.comp (G.map (rT B g f (fun j=>Q (B.tgtMap (B.tensorHom a e) j))).inv)
        (C.comp ((tS G) _ _).hom (C.tensorHom (homCast (C:=cS C) (cG (fun p=>G.obj (rO B o p)) H.symm) (cG (fun p=>G.obj (rO B g p)) D.symm) (G.map (B.restrictMor a z))) (homCast (C:=cS C) (cG (fun p=>G.obj (rO B l p)) E.symm) (cG (fun p=>G.obj (rO B f p)) A.symm) (G.map (B.restrictMor e y))))):=by
      have hj:=B.restrictTensorIso_nat a e Q;have ln:B.comp (rT B g f (fun j=>Q (B.tgtMap (B.tensorHom a e) j))).hom
        (B.restrictMor (B.tensorHom a e) Q)=
        B.comp (B.tensorHom (homCast (C:=bS B) (cG (rO B o) H.symm) (cG (rO B g) D.symm) (B.restrictMor a z)) (homCast (C:=bS B) (cG (rO B l) E.symm) (cG (rO B f) A.symm) (B.restrictMor e y)))
         (rT B o l (fun i=>Q (B.srcMap (B.tensorHom a e) i))).hom:=by
       have lm:∀(U T:Fin (B.pi0Mor a)->Bool) (h1:U=T)
         (S R:Fin (B.pi0Mor e)->Bool) (h2:S=R)
         (eM1:rO B o (fun i=>U (B.srcMap a i))=rO B o (splitColorCastL (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))))
         (eN1:rO B g (fun i=>U (B.tgtMap a i))=rO B g (splitColorCastL (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i))))
         (eM2:rO B l (fun j=>S (B.srcMap e j))=rO B l (splitColorCastR (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))))
         (eN2:rO B f (fun j=>S (B.tgtMap e j))=rO B f (splitColorCastR (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i))))
         (eM1':rO B o (fun i=>T (B.srcMap a i))=rO B o (splitColorCastL (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))))
         (eN1':rO B g (fun i=>T (B.tgtMap a i))=rO B g (splitColorCastL (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i))))
         (eM2':rO B l (fun j=>R (B.srcMap e j))=rO B l (splitColorCastR (pT B o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i))))
         (eN2':rO B f (fun j=>R (B.tgtMap e j))=rO B f (splitColorCastR (pT B g f) (fun i=>Q (B.tgtMap (B.tensorHom a e) i)))),
         B.tensorHom (homCast (C:=bS B) eM1 eN1 (B.restrictMor a U))
          (homCast (C:=bS B) eM2 eN2 (B.restrictMor e S))=
         B.tensorHom (homCast (C:=bS B) eM1' eN1' (B.restrictMor a T))
          (homCast (C:=bS B) eM2' eN2' (B.restrictMor e R)):=by
        intro U T h1 S R h2;subst h1;subst h2;intro _ _ _ _ _ _ _ _;rfl
       rw[hj];exact cG (fun u=>B.comp u _) (lm _ _ hh _ _ hg _ _ _ _ _ _ _ _)
      have lp:B.comp (B.restrictMor (B.tensorHom a e) Q)
        (rT B o l (fun i=>Q (B.srcMap (B.tensorHom a e) i))).inv=
        B.comp (rT B g f (fun j=>Q (B.tgtMap (B.tensorHom a e) j))).inv
         (B.tensorHom (homCast (C:=bS B) (cG (rO B o) H.symm) (cG (rO B g) D.symm) (B.restrictMor a z)) (homCast (C:=bS B) (cG (rO B l) E.symm) (cG (rO B f) A.symm) (B.restrictMor e y))):=by
       apply q6 (rT B g f _);apply qi (rT B o l _);simp only[bA B]
       rw[←bA B (rT B g f _).hom (rT B g f _).inv,
        (rT B g f _).inv_hom,bI B,
        (rT B o l _).hom_inv,bJ B]
       exact ln
      rw[←cA C (G.map _),←G.map_comp,lp,G.map_comp,cA C,
       G.tensorIso_nat,zy (bZ B) (cM C) G,
       zy (bZ B) (cM C) G]
     have ho:splitColorCastL (B.pi0Mor_tensor a e) (fun c=>!(Q c))=(fun c=>!(z c)):=fE fun c=>cG (!·) (cF hh c)
     have hn:splitColorCastR (B.pi0Mor_tensor a e) (fun c=>!(Q c))=(fun d=>!(y d)):=fE fun d=>cG (!·) (cF hg d)
     have P:splitColorCastL (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))=
       (fun i=>!(z (B.srcMap a i))):=fE fun i=>cG (!·) (cF H i)
     have O:splitColorCastR (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))=
       (fun j=>!(y (B.srcMap e j))):=fE fun j=>cG (!·) (cF E j)
     have N:splitColorCastL (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i)))=
       (fun i=>!(z (B.tgtMap a i))):=fE fun i=>cG (!·) (cF D i)
     have M:splitColorCastR (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i)))=
       (fun j=>!(y (B.tgtMap e j))):=fE fun j=>cG (!·) (cF A j)
     have lw:C.comp (F.map (B.restrictMor (B.tensorHom a e) (fun c=>!(Q c))))
       (C.comp (F.map (rT B o l (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))).inv) ((tS F) _ _).hom)=
       C.comp (F.map (rT B g f (fun j=>!(Q (B.tgtMap (B.tensorHom a e) j)))).inv)
        (C.comp ((tS F) _ _).hom (C.tensorHom (homCast (C:=cS C) (cG (fun p=>F.obj (rO B o p)) P.symm) (cG (fun p=>F.obj (rO B g p)) N.symm) (F.map (B.restrictMor a (fun c=>!(z c))))) (homCast (C:=cS C) (cG (fun p=>F.obj (rO B l p)) O.symm) (cG (fun p=>F.obj (rO B f p)) M.symm) (F.map (B.restrictMor e (fun d=>!(y d))))))):=by
      have hj:=B.restrictTensorIso_nat a e (fun c=>!(Q c));have ln:B.comp (rT B g f (fun j=>!(Q (B.tgtMap (B.tensorHom a e) j)))).hom
        (B.restrictMor (B.tensorHom a e) (fun c=>!(Q c)))=
        B.comp (B.tensorHom (homCast (C:=bS B) (cG (rO B o) P.symm) (cG (rO B g) N.symm) (B.restrictMor a (fun c=>!(z c)))) (homCast (C:=bS B) (cG (rO B l) O.symm) (cG (rO B f) M.symm) (B.restrictMor e (fun d=>!(y d)))))
         (rT B o l (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))).hom:=by
       have lm:∀(U T:Fin (B.pi0Mor a)->Bool) (h1:U=T)
         (S R:Fin (B.pi0Mor e)->Bool) (h2:S=R)
         (eM1:rO B o (fun i=>U (B.srcMap a i))=rO B o (splitColorCastL (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))))
         (eN1:rO B g (fun i=>U (B.tgtMap a i))=rO B g (splitColorCastL (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i)))))
         (eM2:rO B l (fun j=>S (B.srcMap e j))=rO B l (splitColorCastR (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))))
         (eN2:rO B f (fun j=>S (B.tgtMap e j))=rO B f (splitColorCastR (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i)))))
         (eM1':rO B o (fun i=>T (B.srcMap a i))=rO B o (splitColorCastL (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))))
         (eN1':rO B g (fun i=>T (B.tgtMap a i))=rO B g (splitColorCastL (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i)))))
         (eM2':rO B l (fun j=>R (B.srcMap e j))=rO B l (splitColorCastR (pT B o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))))
         (eN2':rO B f (fun j=>R (B.tgtMap e j))=rO B f (splitColorCastR (pT B g f) (fun i=>!(Q (B.tgtMap (B.tensorHom a e) i))))),
         B.tensorHom (homCast (C:=bS B) eM1 eN1 (B.restrictMor a U))
          (homCast (C:=bS B) eM2 eN2 (B.restrictMor e S))=
         B.tensorHom (homCast (C:=bS B) eM1' eN1' (B.restrictMor a T))
          (homCast (C:=bS B) eM2' eN2' (B.restrictMor e R)):=by
        intro U T h1 S R h2;subst h1;subst h2;intro _ _ _ _ _ _ _ _;rfl
       rw[hj];exact cG (fun u=>B.comp u _) (lm _ _ ho _ _ hn _ _ _ _ _ _ _ _)
      have lp:B.comp (B.restrictMor (B.tensorHom a e) (fun c=>!(Q c)))
        (rT B o l (fun i=>!(Q (B.srcMap (B.tensorHom a e) i)))).inv=
        B.comp (rT B g f (fun j=>!(Q (B.tgtMap (B.tensorHom a e) j)))).inv
         (B.tensorHom (homCast (C:=bS B) (cG (rO B o) P.symm) (cG (rO B g) N.symm) (B.restrictMor a (fun c=>!(z c)))) (homCast (C:=bS B) (cG (rO B l) O.symm) (cG (rO B f) M.symm) (B.restrictMor e (fun d=>!(y d))))):=by
       apply q6 (rT B g f _);apply qi (rT B o l _);simp only[bA B]
       rw[←bA B (rT B g f _).hom (rT B g f _).inv,
        (rT B g f _).inv_hom,bI B,
        (rT B o l _).hom_inv,bJ B]
       exact ln
      rw[←cA C (F.map _),←F.map_comp,lp,F.map_comp,cA C,
       F.tensorIso_nat,zy (bZ B) (cM C) F,
       zy (bZ B) (cM C) F]
     have hl:∀(PM:Fin (B.pi0Obj (B.tensorObj o l))->Bool)
       (hq:(fun i=>Q (B.srcMap (B.tensorHom a e) i))=PM)
       (PN:Fin (B.pi0Obj (B.tensorObj g f))->Bool)
       (hp:(fun j=>Q (B.tgtMap (B.tensorHom a e) j))=PN)
       (Y:Fin (B.pi0Obj o)->Bool) (l2:(fun i=>z (B.srcMap a i))=Y)
       (X:Fin (B.pi0Obj l)->Bool) (l1:(fun j=>y (B.srcMap e j))=X)
       (W:Fin (B.pi0Obj g)->Bool) (l0:(fun i=>z (B.tgtMap a i))=W)
       (V:Fin (B.pi0Obj f)->Bool) (Z:(fun j=>y (B.tgtMap e j))=V)
       (eML:splitColorCastL (pT B o l) PM=Y)
       (eMR:splitColorCastR (pT B o l) PM=X)
       (eNL:splitColorCastL (pT B g f) PN=W)
       (eNR:splitColorCastR (pT B g f) PN=V)
       (eMLn:splitColorCastL (pT B o l) (fun i=>!(PM i))=(fun i=>!(Y i)))
       (eMRn:splitColorCastR (pT B o l) (fun i=>!(PM i))=(fun j=>!(X j)))
       (eNLn:splitColorCastL (pT B g f) (fun i=>!(PN i))=(fun i=>!(W i)))
       (eNRn:splitColorCastR (pT B g f) (fun i=>!(PN i))=(fun j=>!(V j)))
       (PN':Fin (B.pi0Obj (B.tensorObj g f))->Bool) (lg:PN=PN'),
       C.comp
        (homCast (C:=cS C) (cG (qs B C F G (B.tensorObj o l)) hq) (cG (qs B C F G (B.tensorObj g f)) (hp.trans lg)) (C.tensorHom (F.map (B.restrictMor (B.tensorHom a e) (fun c=>!(Q c)))) (G.map (B.restrictMor (B.tensorHom a e) Q))))
        (C.comp (C.tensorHom (C.comp (F.map (rT B o l (fun i=>!(PM i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B o) eMLn.symm) (cG (rO B l) eMRn.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B o l PM).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B o) eML.symm) (cG (rO B l) eMR.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B o (fun i=>!(Y i)))) (G.obj (rO B o Y)) (F.obj (rO B l (fun j=>!(X j)))) (G.obj (rO B l X))).hom)=
       C.comp
        (homCast (C:=cS C) rfl (cG (qs B C F G (B.tensorObj g f)) lg) (C.comp (C.tensorHom (C.comp (F.map (rT B g f (fun i=>!(PN i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B g) eNLn.symm) (cG (rO B f) eNRn.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B g f PN).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B g) eNL.symm) (cG (rO B f) eNR.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B g (fun i=>!(W i)))) (G.obj (rO B g W)) (F.obj (rO B f (fun j=>!(V j)))) (G.obj (rO B f V))).hom))
        (C.tensorHom (homCast (C:=cS C) (cG (qs B C F G o) l2) (cG (qs B C F G g) l0) (C.tensorHom (F.map (B.restrictMor a (fun c=>!(z c)))) (G.map (B.restrictMor a z)))) (homCast (C:=cS C) (cG (qs B C F G l) l1) (cG (qs B C F G f) Z) (C.tensorHom (F.map (B.restrictMor e (fun d=>!(y d)))) (G.map (B.restrictMor e y))))):=by
      intro PM hq PN hp Y l2 X l1 W l0 V Z;subst hq;subst hp;subst l2;subst l1;subst l0;subst Z;intro eML eMR eNL eNR eMLn eMRn eNLn eNRn PN' lg;subst lg
      rw[q1,q1,q1,q1,
       ←cA C (C.tensorHom (F.map _) (G.map _)),←tC C,
       cA C,zc (cM C),
       ←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C]
      refine cG (fun u=>C.comp u _) ?_;have ls:∀(l6 l5:Fin (B.pi0Obj o)->Bool) (h1:l6=l5)
        (l4 l3:Fin (B.pi0Obj l)->Bool) (h2:l4=l3)
        (la l9:Fin (B.pi0Obj g)->Bool) (h3:la=l9)
        (l8 l7:Fin (B.pi0Obj f)->Bool) (h4:l8=l7)
        (f1:C.Hom (F.obj (rO B o l5)) (F.obj (rO B g l9)))
        (f2:C.Hom (F.obj (rO B l l3)) (F.obj (rO B f l7)))
        (gM:C.Hom (F.obj (B.tensorObj (rO B o l6) (rO B l l4))) (F.obj (rO B (B.tensorObj o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i))))))
        (gN:C.Hom (F.obj (B.tensorObj (rO B g la) (rO B f l8))) (F.obj (rO B (B.tensorObj g f) (fun j=>!(Q (B.tgtMap (B.tensorHom a e) j))))))
        (w:C.Hom (F.obj (rO B (B.tensorObj o l) (fun i=>!(Q (B.srcMap (B.tensorHom a e) i))))) (F.obj (rO B (B.tensorObj g f) (fun j=>!(Q (B.tgtMap (B.tensorHom a e) j))))))
        (I:C.comp w (C.comp gM ((tS F) _ _).hom)= C.comp gN (C.comp ((tS F) _ _).hom (C.tensorHom (homCast (C:=cS C) (cG (fun p=>F.obj (rO B o p)) h1.symm) (cG (fun p=>F.obj (rO B g p)) h3.symm) f1) (homCast (C:=cS C) (cG (fun p=>F.obj (rO B l p)) h2.symm) (cG (fun p=>F.obj (rO B f p)) h4.symm) f2)))),
        C.comp w (C.comp gM (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B o) h1.symm) (cG (rO B l) h2.symm))) (C.id _)) ((tS F) _ _).hom))=
        C.comp (C.comp gN (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B g) h3.symm) (cG (rO B f) h4.symm))) (C.id _)) ((tS F) _ _).hom))
         (C.tensorHom f1 f2):=by
       intro l6 l5 h1 l4 l3 h2 la l9 h3 l8 l7 h4;subst h1;subst h2;subst h3;subst h4;intro f1 f2 gM gN w I;dsimp only[homCast] at I ⊢;simp only[iC C,cA C] at I ⊢;exact I
      have lr:∀(l6 l5:Fin (B.pi0Obj o)->Bool) (h1:l6=l5)
        (l4 l3:Fin (B.pi0Obj l)->Bool) (h2:l4=l3)
        (la l9:Fin (B.pi0Obj g)->Bool) (h3:la=l9)
        (l8 l7:Fin (B.pi0Obj f)->Bool) (h4:l8=l7)
        (f1:C.Hom (G.obj (rO B o l5)) (G.obj (rO B g l9)))
        (f2:C.Hom (G.obj (rO B l l3)) (G.obj (rO B f l7)))
        (gM:C.Hom (G.obj (B.tensorObj (rO B o l6) (rO B l l4))) (G.obj (rO B (B.tensorObj o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i)))))
        (gN:C.Hom (G.obj (B.tensorObj (rO B g la) (rO B f l8))) (G.obj (rO B (B.tensorObj g f) (fun j=>Q (B.tgtMap (B.tensorHom a e) j)))))
        (w:C.Hom (G.obj (rO B (B.tensorObj o l) (fun i=>Q (B.srcMap (B.tensorHom a e) i)))) (G.obj (rO B (B.tensorObj g f) (fun j=>Q (B.tgtMap (B.tensorHom a e) j)))))
        (I:C.comp w (C.comp gM ((tS G) _ _).hom)= C.comp gN (C.comp ((tS G) _ _).hom (C.tensorHom (homCast (C:=cS C) (cG (fun p=>G.obj (rO B o p)) h1.symm) (cG (fun p=>G.obj (rO B g p)) h3.symm) f1) (homCast (C:=cS C) (cG (fun p=>G.obj (rO B l p)) h2.symm) (cG (fun p=>G.obj (rO B f p)) h4.symm) f2)))),
        C.comp w (C.comp gM (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B o) h1.symm) (cG (rO B l) h2.symm))) (C.id _)) ((tS G) _ _).hom))=
        C.comp (C.comp gN (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B g) h3.symm) (cG (rO B f) h4.symm))) (C.id _)) ((tS G) _ _).hom))
         (C.tensorHom f1 f2):=by
       intro l6 l5 h1 l4 l3 h2 la l9 h3 l8 l7 h4;subst h1;subst h2;subst h3;subst h4;intro f1 f2 gM gN w I;dsimp only[homCast] at I ⊢;simp only[iC C,cA C] at I ⊢;exact I
      exact cY C.tensorHom
       (ls _ _ P _ _ O _ _ N _ _ M _ _ _ _ _ lw)
       (lr _ _ H _ _ E _ _ D _ _ A _ _ _ _ _ lv)
     have ll:splitColorCastL (pT B g f) (nC (B.pi0Obj (B.tensorObj g f)) (lb.toFun (q5 s r)).1)=
       nC (B.pi0Obj g) s.1:=
      (qd B g f (q5 s r)).trans (cG (fun x:Fin (2^B.pi0Obj g)=>nC (B.pi0Obj g) x.1) (qc s r))
     have lk:splitColorCastR (pT B g f) (nC (B.pi0Obj (B.tensorObj g f)) (lb.toFun (q5 s r)).1)=
       nC (B.pi0Obj f) r.1:=
      (qe B g f (q5 s r)).trans (cG (fun x:Fin (2^B.pi0Obj f)=>nC (B.pi0Obj f) x.1) (qb s r))
     exact hl _ hs (nC (B.pi0Obj (B.tensorObj g f)) (lb.toFun (q5 s r)).1)
      (hr.trans (cG (fun x:Fin (2^B.pi0Obj (B.tensorObj g f))=>nC (B.pi0Obj (B.tensorObj g f)) x.1) J))
      _ hS1 _ hS2 _ hT1 _ hT2 lf ld ll lk
      (fE fun i=>cG (!·) (cF lf i))
      (fE fun j=>cG (!·) (cF ld j))
      (fE fun i=>cG (!·) (cF ll i))
      (fE fun j=>cG (!·) (cF lk j))
      (nC (B.pi0Obj (B.tensorObj g f)) b.1)
      (cG (fun x:Fin (2^B.pi0Obj (B.tensorObj g f))=>nC (B.pi0Obj (B.tensorObj g f)) x.1) J.symm)
    ·rw[qz B C F G e t r y hT2,C.tensor_zero_right,cZ C,
      qz B C F G (B.tensorHom a e) _ b Q,zC C]
     intro hEq;apply hT2
     have:=((wm (pT B g f) _ _).mp hEq).2
     exact A.symm.trans (this.trans hc)
   ·rw[qz B C F G a v s z hT1,C.tensor_zero_left,cZ C,
     qz B C F G (B.tensorHom a e) _ b Q,zC C]
    intro hEq;apply hT1
    have:=((wm (pT B g f) _ _).mp hEq).1
    exact D.symm.trans (this.trans hd)
  ·rw[z1 B C F G e t r y hS2,C.tensor_zero_right,cZ C,
    z1 B C F G (B.tensorHom a e) _ b Q,zC C]
   intro hEq;apply hS2
   have:=((wm (pT B o l) _ _).mp hEq).2
   exact E.symm.trans (this.trans ld)
 ·rw[z1 B C F G a v s z hS1,C.tensor_zero_left,cZ C,
   z1 B C F G (B.tensorHom a e) _ b Q,zC C]
  intro hEq;apply hS1
  have:=((wm (pT B o l) _ _).mp hEq).1
  exact H.symm.trans (this.trans lf)
theorem ad (C:sA) (U:C.Obj)
  {n:Nat} (X:Fin n->C.Obj) {Z:C.Obj}
  (f g:C.Hom (cO C U (C.biproduct n X)) Z)
  (h:∀ a,C.comp f (C.tensorHom (C.id U) (C.inj X a))= C.comp g (C.tensorHom (C.id U) (C.inj X a))):f=g:=by
 rw[←cI C f,←cI C g,←tI C,←z5 C X,
  zb,qm,qm]
 apply qh;intro a;have h1:C.tensorHom (C.id U) (C.comp (C.inj X a) (C.proj X a))=
   C.comp (C.tensorHom (C.id U) (C.inj X a)) (C.tensorHom (C.id U) (C.proj X a)):=by
  rw[←tC C,iC C]
 rw[h1,←cA C,←cA C,h a]
theorem a9 (C:sA) {m:Nat} (X:Fin m->C.Obj) (U:C.Obj)
  {Z:C.Obj} (f g:C.Hom (cO C (C.biproduct m X) U) Z)
  (h:∀ a,C.comp f (C.tensorHom (C.inj X a) (C.id U))= C.comp g (C.tensorHom (C.inj X a) (C.id U))):f=g:=by
 rw[←cI C f,←cI C g,←tI C,←z5 C X,
  zu,qm,qm]
 apply qh;intro a;have h1:C.tensorHom (C.comp (C.inj X a) (C.proj X a)) (C.id U)=
   C.comp (C.tensorHom (C.inj X a) (C.id U)) (C.tensorHom (C.proj X a) (C.id U)):=by
  rw[←tC C,iC C]
 rw[h1,←cA C,←cA C,h a]
theorem ji (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (X:B.Obj):
  C.comp (zf B C F G (bE B X).hom)
    (C.comp (qr B C F G B.unitObj X).hom (C.tensorHom (wf B C F G).hom (C.id (w0 B C F G X))))=
   (lU C (w0 B C F G X)).hom:=by
 apply ad C (cU C) (qo B C F G X);intro a;rw[lN C]
 let e:=y5 B
 let d:=nC (B.pi0Obj B.unitObj) e.1
 let s:C.Hom (cU C) (qo B C F G B.unitObj e):=
  C.comp
   (C.tensorHom (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom) (C.comp (G.map (rU B d).inv) (uS G).hom))
   (lU C (cU C)).inv
 have O:(wf B C F G).hom=C.comp (C.inj (qo B C F G B.unitObj) e) s:=by dsimp only[wf,q2,qg,ql,zn,s,e,d];simp only[cA C]
 rw[cA C,cA C,←tC C,O,cI C,iC C];have J:C.tensorHom (C.comp (C.inj (qo B C F G B.unitObj) e) s) (C.inj (qo B C F G X) a)=
   C.comp (C.tensorHom (C.inj (qo B C F G B.unitObj) e) (C.inj (qo B C F G X) a))
    (C.tensorHom s (C.id (qo B C F G X a))):=by
  rw[←tC C,cI C]
 rw[J,←cA C (qr B C F G B.unitObj X).hom,qp,
  ←cA C (zf B C F G (bE B X).hom),←cA C (zf B C F G (bE B X).hom)]
 let M:=(qa B B.unitObj X).toFun (q5 e a)
 have v:=w8 B C F G (bE B X).hom
  (B.pi0Mor_leftUnitor X) (B.srcMap_leftUnitor X) M
 dsimp only at v;rw[v,cA C,cA C,qv]
 let P:=nC (B.pi0Obj (B.tensorObj B.unitObj X)) M.1
 let Q:Fin (B.pi0Mor (bE B X).hom)->Bool:=fun c=>P ⟨c.1,B.pi0Mor_leftUnitor X ▸ c.2⟩
 have u:∀ i,Q (B.srcMap (bE B X).hom i)=P i:=fun i=>cG P (fZ (B.srcMap_leftUnitor X i))
 have K:∀ i,(!(Q (B.srcMap (bE B X).hom i)))=!(P i):=fun i=>cG (!·) (u i)
 have H:splitColorCastL (pT B B.unitObj X) P=d:=
  (qd B B.unitObj X (q5 e a)).trans
   (cG (fun x:Fin (2^B.pi0Obj B.unitObj)=>nC (B.pi0Obj B.unitObj) x.1) (qc e a))
 have t:splitColorCastR (pT B B.unitObj X) P=nC (B.pi0Obj X) a.1:=
  (qe B B.unitObj X (q5 e a)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qb e a))
 have L:splitColorCastL (pT B B.unitObj X) (fun i=>!(P i))=(fun i=>!(d i)):=fE fun i=>cG (!·) (cF H i)
 have E:splitColorCastR (pT B B.unitObj X) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF t i)
 obtain ⟨hXG,hluG⟩:=B.restrict_leftUnitor X P Q u
 obtain ⟨hXF,hluF⟩:=B.restrict_leftUnitor X (fun i=>!(P i)) (fun c=>!(Q c)) K
 have f:(fun j=>Q (B.tgtMap (bE B X).hom j))=nC (B.pi0Obj X) a.1:=hXG.symm.trans t
 have A:wo (fun j=>Q (B.tgtMap (bE B X).hom j))=a:=by rw[f,q7]
 have q:∀(P0:Fin (B.pi0Obj B.unitObj)->Bool) (h0:P0=(fun i=>!(d i)))
   (PX:Fin (B.pi0Obj X)->Bool) (D:PX=(fun i=>!(nC (B.pi0Obj X) a.1 i)))
   (g:PX=(fun j=>!(Q (B.tgtMap (bE B X).hom j))))
   (rtIso:kI (bS B) (rO B (B.tensorObj B.unitObj X) (fun i=>!(P i))) (B.tensorObj (rO B B.unitObj P0) (rO B X PX)))
   (l:(fun i=>!(Q (B.srcMap (bE B X).hom i)))=(fun i=>!(P i)))
   (z:homCast (C:=bS B) (cG (rO B (B.tensorObj B.unitObj X)) l) rfl (B.restrictMor (bE B X).hom (fun c=>!(Q c)))= B.comp (homCast (C:=bS B) rfl (cG (rO B X) g) (B.id (rO B X PX))) (B.comp (bE B (rO B X PX)).hom (B.comp (B.tensorHom (rU B P0).hom (B.id (rO B X PX))) rtIso.hom)))
   (e0:rO B B.unitObj (fun i=>!(d i))=rO B B.unitObj P0)
   (eX:rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))=rO B X PX)
   (eSrc:F.obj (rO B (B.tensorObj B.unitObj X) (fun i=>!(Q (B.srcMap (bE B X).hom i))))= F.obj (rO B (B.tensorObj B.unitObj X) (fun i=>!(P i))))
   (eTgt:F.obj (rO B X (fun j=>!(Q (B.tgtMap (bE B X).hom j))))= F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))),
   C.comp
    (homCast (C:=cS C) eSrc eTgt (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c)))))
    (C.comp (F.map rtIso.inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj e0 eX)) (C.id _)) (C.comp ((tS F) _ _).hom (C.tensorHom (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom) (C.id (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))))))))=
   (lU C (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))))).hom:=by
  intro P0 h0 PX D;subst h0;subst D;intro g rtIso l z e0 eX eSrc eTgt;have y:=cG (F.map) z
  rw[zy (bZ B) (cM C) F,F.map_comp,F.map_comp,F.map_comp,
   zy (bZ B) (cM C) F,F.map_id] at y
  have r:homCast (C:=cS C) eSrc eTgt (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c))))=
    C.comp (homCast (C:=cS C) rfl (cG F.obj (cG (rO B X) g.symm)) (C.id _))
     (homCast (C:=cS C) (cG F.obj (cG (rO B (B.tensorObj B.unitObj X)) l)) rfl (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c))))):=by
   rw[zs,zz]
  rw[r,y,q1,iC C]
  rw[←cA C (homCast (C:=cS C) rfl (cG F.obj (cG (rO B X) g.symm)) (C.id _)),
   zs,zz,q1,iC C]
  simp only[cA C]
  rw[←cA C (F.map rtIso.hom),
   ←F.map_comp,rtIso.inv_hom,F.map_id,iC C,
   ←cA C (F.map (B.tensorHom _ _)),F.tensorIso_nat,cA C,
   ←tC C,cI C,←cA C (F.map (rU B _).hom),
   ←F.map_comp,(rU B _).inv_hom,F.map_id,iC C,F.map_id,
   F.map_leftUnitor]
 have o:∀(P0:Fin (B.pi0Obj B.unitObj)->Bool) (h0:P0=d)
   (PX:Fin (B.pi0Obj X)->Bool) (D:PX=nC (B.pi0Obj X) a.1)
   (g:PX=(fun j=>Q (B.tgtMap (bE B X).hom j)))
   (rtIso:kI (bS B) (rO B (B.tensorObj B.unitObj X) P) (B.tensorObj (rO B B.unitObj P0) (rO B X PX)))
   (l:(fun i=>Q (B.srcMap (bE B X).hom i))=P)
   (z:homCast (C:=bS B) (cG (rO B (B.tensorObj B.unitObj X)) l) rfl (B.restrictMor (bE B X).hom Q)= B.comp (homCast (C:=bS B) rfl (cG (rO B X) g) (B.id (rO B X PX))) (B.comp (bE B (rO B X PX)).hom (B.comp (B.tensorHom (rU B P0).hom (B.id (rO B X PX))) rtIso.hom)))
   (e0:rO B B.unitObj d=rO B B.unitObj P0)
   (eX:rO B X (nC (B.pi0Obj X) a.1)=rO B X PX)
   (eSrc:G.obj (rO B (B.tensorObj B.unitObj X) (fun i=>Q (B.srcMap (bE B X).hom i)))= G.obj (rO B (B.tensorObj B.unitObj X) P))
   (eTgt:G.obj (rO B X (fun j=>Q (B.tgtMap (bE B X).hom j)))= G.obj (rO B X (nC (B.pi0Obj X) a.1))),
   C.comp
    (homCast (C:=cS C) eSrc eTgt (G.map (B.restrictMor (bE B X).hom Q)))
    (C.comp (G.map rtIso.inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj e0 eX)) (C.id _)) (C.comp ((tS G) _ _).hom (C.tensorHom (C.comp (G.map (rU B d).inv) (uS G).hom) (C.id (G.obj (rO B X (nC (B.pi0Obj X) a.1))))))))=
   (lU C (G.obj (rO B X (nC (B.pi0Obj X) a.1)))).hom:=by
  intro P0 h0 PX D;subst h0;subst D;intro g rtIso l z e0 eX eSrc eTgt;have w:=cG (G.map) z
  rw[zy (bZ B) (cM C) G,G.map_comp,G.map_comp,G.map_comp,
   zy (bZ B) (cM C) G,G.map_id] at w
  have r:homCast (C:=cS C) eSrc eTgt (G.map (B.restrictMor (bE B X).hom Q))=
    C.comp (homCast (C:=cS C) rfl (cG G.obj (cG (rO B X) g.symm)) (C.id _))
     (homCast (C:=cS C) (cG G.obj (cG (rO B (B.tensorObj B.unitObj X)) l)) rfl (G.map (B.restrictMor (bE B X).hom Q))):=by
   rw[zs,zz]
  rw[r,w,q1,iC C]
  rw[←cA C (homCast (C:=cS C) rfl (cG G.obj (cG (rO B X) g.symm)) (C.id _)),
   zs,zz,q1,iC C]
  simp only[cA C]
  rw[←cA C (G.map rtIso.hom),
   ←G.map_comp,rtIso.inv_hom,G.map_id,iC C,
   ←cA C (G.map (B.tensorHom _ _)),G.tensorIso_nat,cA C,
   ←tC C,cI C,←cA C (G.map (rU B _).hom),
   ←G.map_comp,(rU B _).inv_hom,G.map_id,iC C,G.map_id,
   G.map_leftUnitor]
 have k:∀(b:Fin (2^B.pi0Obj X)) (N:b=a)
   (eS:qs B C F G (B.tensorObj B.unitObj X) (fun i=>Q (B.srcMap (bE B X).hom i))=qs B C F G (B.tensorObj B.unitObj X) P)
   (eT:qs B C F G X (fun j=>Q (B.tgtMap (bE B X).hom j))=qo B C F G X b),
   C.comp (C.inj (qo B C F G X) b)
    (C.comp (homCast (C:=cS C) eS eT (C.tensorHom (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (bE B X).hom Q)))) (C.comp (C.comp (C.tensorHom (C.comp (F.map (rT B B.unitObj X (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B B.unitObj) L.symm) (cG (rO B X) E.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B B.unitObj X P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B B.unitObj) H.symm) (cG (rO B X) t.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B B.unitObj (fun i=>!(d i)))) (G.obj (rO B B.unitObj d)) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1)))).hom) (C.tensorHom s (C.id (qo B C F G X a)))))=
   C.comp (C.inj (qo B C F G X) a) (lU C (qo B C F G X a)).hom:=by
  intro b N;subst N;intro eS eT;apply cG (C.comp (C.inj (qo B C F G X) b));have h:homCast (C:=cS C) eS eT
    (C.tensorHom (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (bE B X).hom Q)))=
   C.tensorHom
    (homCast (C:=cS C) (cG (fun p=>F.obj (rO B (B.tensorObj B.unitObj X) (fun i=>!(p i)))) (funext u)) (cG (fun p=>F.obj (rO B X (fun i=>!(p i)))) f) (F.map (B.restrictMor (bE B X).hom (fun c=>!(Q c)))))
    (homCast (C:=cS C) (cG (fun p=>G.obj (rO B (B.tensorObj B.unitObj X) p)) (funext u)) (cG (fun p=>G.obj (rO B X p)) f) (G.map (B.restrictMor (bE B X).hom Q))):=by
   rw[←y2 (cM C)]
  rw[h];have I:C.tensorHom s (C.id (qo B C F G X b))=
    C.comp
     (C.tensorHom (C.tensorHom (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom) (C.comp (G.map (rU B d).inv) (uS G).hom)) (C.tensorHom (C.id _) (C.id _)))
     (C.tensorHom (lU C (cU C)).inv (C.id (qo B C F G X b))):=by
   rw[tI C,←tC C,iC C]
  rw[I,cA C (C.tensorHom _ _) (qt (cM C) _ _ _ _).hom,
   ←cA C (qt (cM C) _ _ _ _).hom,
   zc (cM C),
   ←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C,
   ←cA C (C.tensorHom _ _),←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C]
  simp only[cA C];have S:=q _ L _ E hXF (rT B B.unitObj X (fun i=>!(P i))) (funext K) hluF
   (cG (rO B B.unitObj) L.symm)
   (cG (rO B X) E.symm)
   (cG (fun p=>F.obj (rO B (B.tensorObj B.unitObj X) p)) (funext K))
   (cG (fun p=>F.obj (rO B X p)) (hXF.symm.trans E))
  have R:=o _ H _ t hXG (rT B B.unitObj X P) (funext u) hluG
   (cG (rO B B.unitObj) H.symm)
   (cG (rO B X) t.symm)
   (cG (fun p=>G.obj (rO B (B.tensorObj B.unitObj X) p)) (funext u))
   (cG (fun p=>G.obj (rO B X p)) (hXG.symm.trans t))
  rw[S,R];exact wn (cM C) _ _
 exact k _ A _ _
theorem j9 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (X:B.Obj):
  C.comp (zf B C F G (B.rightUnitor X).hom)
    (C.comp (qr B C F G X B.unitObj).hom (C.tensorHom (C.id (w0 B C F G X)) (wf B C F G).hom))=
   (rN C (w0 B C F G X)).hom:=by
 apply a9 C (qo B C F G X) (cU C);intro a;rw[rK C]
 let e:=y5 B
 let d:=nC (B.pi0Obj B.unitObj) e.1
 let s:C.Hom (cU C) (qo B C F G B.unitObj e):=
  C.comp
   (C.tensorHom (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom) (C.comp (G.map (rU B d).inv) (uS G).hom))
   (lU C (cU C)).inv
 have O:(wf B C F G).hom=C.comp (C.inj (qo B C F G B.unitObj) e) s:=by dsimp only[wf,q2,qg,ql,zn,s,e,d];simp only[cA C]
 rw[cA C,cA C,←tC C,O,cI C,iC C];have J:C.tensorHom (C.inj (qo B C F G X) a) (C.comp (C.inj (qo B C F G B.unitObj) e) s)=
   C.comp (C.tensorHom (C.inj (qo B C F G X) a) (C.inj (qo B C F G B.unitObj) e))
    (C.tensorHom (C.id (qo B C F G X a)) s):=by
  rw[←tC C,cI C]
 rw[J,←cA C (qr B C F G X B.unitObj).hom,qp,
  ←cA C (zf B C F G (B.rightUnitor X).hom),←cA C (zf B C F G (B.rightUnitor X).hom)]
 let M:=(qa B X B.unitObj).toFun (q5 a e)
 have v:=w8 B C F G (B.rightUnitor X).hom
  (B.pi0Mor_rightUnitor X) (B.srcMap_rightUnitor X) M
 dsimp only at v;rw[v,cA C,cA C,qv]
 let P:=nC (B.pi0Obj (B.tensorObj X B.unitObj)) M.1
 let Q:Fin (B.pi0Mor (B.rightUnitor X).hom)->Bool:=fun c=>P ⟨c.1,B.pi0Mor_rightUnitor X ▸ c.2⟩
 have t:∀ i,Q (B.srcMap (B.rightUnitor X).hom i)=P i:=fun i=>cG P (fZ (B.srcMap_rightUnitor X i))
 have L:∀ i,(!(Q (B.srcMap (B.rightUnitor X).hom i)))=!(P i):=fun i=>cG (!·) (t i)
 have u:splitColorCastL (pT B X B.unitObj) P=nC (B.pi0Obj X) a.1:=
  (qd B X B.unitObj (q5 a e)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qc a e))
 have E:splitColorCastR (pT B X B.unitObj) P=d:=
  (qe B X B.unitObj (q5 a e)).trans
   (cG (fun x:Fin (2^B.pi0Obj B.unitObj)=>nC (B.pi0Obj B.unitObj) x.1) (qb a e))
 have H:splitColorCastL (pT B X B.unitObj) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF u i)
 have K:splitColorCastR (pT B X B.unitObj) (fun i=>!(P i))=(fun i=>!(d i)):=fE fun i=>cG (!·) (cF E i)
 obtain ⟨hXG,hruG⟩:=B.restrict_rightUnitor X P Q t
 obtain ⟨hXF,hruF⟩:=B.restrict_rightUnitor X (fun i=>!(P i)) (fun c=>!(Q c)) L
 have f:(fun j=>Q (B.tgtMap (B.rightUnitor X).hom j))=nC (B.pi0Obj X) a.1:=hXG.symm.trans u
 have A:wo (fun j=>Q (B.tgtMap (B.rightUnitor X).hom j))=a:=by rw[f,q7]
 have q:∀(PX:Fin (B.pi0Obj X)->Bool) (D:PX=(fun i=>!(nC (B.pi0Obj X) a.1 i)))
   (P0:Fin (B.pi0Obj B.unitObj)->Bool) (h0:P0=(fun i=>!(d i)))
   (g:PX=(fun j=>!(Q (B.tgtMap (B.rightUnitor X).hom j))))
   (rtIso:kI (bS B) (rO B (B.tensorObj X B.unitObj) (fun i=>!(P i))) (B.tensorObj (rO B X PX) (rO B B.unitObj P0)))
   (l:(fun i=>!(Q (B.srcMap (B.rightUnitor X).hom i)))=(fun i=>!(P i)))
   (z:homCast (C:=bS B) (cG (rO B (B.tensorObj X B.unitObj)) l) rfl (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c)))= B.comp (homCast (C:=bS B) rfl (cG (rO B X) g) (B.id (rO B X PX))) (B.comp (B.rightUnitor (rO B X PX)).hom (B.comp (B.tensorHom (B.id (rO B X PX)) (rU B P0).hom) rtIso.hom)))
   (eX:rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))=rO B X PX)
   (e0:rO B B.unitObj (fun i=>!(d i))=rO B B.unitObj P0)
   (eSrc:F.obj (rO B (B.tensorObj X B.unitObj) (fun i=>!(Q (B.srcMap (B.rightUnitor X).hom i))))= F.obj (rO B (B.tensorObj X B.unitObj) (fun i=>!(P i))))
   (eTgt:F.obj (rO B X (fun j=>!(Q (B.tgtMap (B.rightUnitor X).hom j))))= F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))),
   C.comp
    (homCast (C:=cS C) eSrc eTgt (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c)))))
    (C.comp (F.map rtIso.inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj eX e0)) (C.id _)) (C.comp ((tS F) _ _).hom (C.tensorHom (C.id (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))))) (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom)))))=
   (rN C (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))))).hom:=by
  intro PX D P0 h0;subst D;subst h0;intro g rtIso l z eX e0 eSrc eTgt;have y:=cG (F.map) z
  rw[zy (bZ B) (cM C) F,F.map_comp,F.map_comp,F.map_comp,
   zy (bZ B) (cM C) F,F.map_id] at y
  have r:homCast (C:=cS C) eSrc eTgt (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c))))=
    C.comp (homCast (C:=cS C) rfl (cG F.obj (cG (rO B X) g.symm)) (C.id _))
     (homCast (C:=cS C) (cG F.obj (cG (rO B (B.tensorObj X B.unitObj)) l)) rfl (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c))))):=by
   rw[zs,zz]
  rw[r,y,q1,iC C]
  rw[←cA C (homCast (C:=cS C) rfl (cG F.obj (cG (rO B X) g.symm)) (C.id _)),
   zs,zz,q1,iC C]
  simp only[cA C]
  rw[←cA C (F.map rtIso.hom),
   ←F.map_comp,rtIso.inv_hom,F.map_id,iC C,
   ←cA C (F.map (B.tensorHom _ _)),F.tensorIso_nat,cA C,
   ←tC C,cI C,F.map_id,←cA C (F.map (rU B _).hom),
   ←F.map_comp,(rU B _).inv_hom,F.map_id,iC C,F.map_rightUnitor]
 have o:∀(PX:Fin (B.pi0Obj X)->Bool) (D:PX=nC (B.pi0Obj X) a.1)
   (P0:Fin (B.pi0Obj B.unitObj)->Bool) (h0:P0=d)
   (g:PX=(fun j=>Q (B.tgtMap (B.rightUnitor X).hom j)))
   (rtIso:kI (bS B) (rO B (B.tensorObj X B.unitObj) P) (B.tensorObj (rO B X PX) (rO B B.unitObj P0)))
   (l:(fun i=>Q (B.srcMap (B.rightUnitor X).hom i))=P)
   (z:homCast (C:=bS B) (cG (rO B (B.tensorObj X B.unitObj)) l) rfl (B.restrictMor (B.rightUnitor X).hom Q)= B.comp (homCast (C:=bS B) rfl (cG (rO B X) g) (B.id (rO B X PX))) (B.comp (B.rightUnitor (rO B X PX)).hom (B.comp (B.tensorHom (B.id (rO B X PX)) (rU B P0).hom) rtIso.hom)))
   (eX:rO B X (nC (B.pi0Obj X) a.1)=rO B X PX)
   (e0:rO B B.unitObj d=rO B B.unitObj P0)
   (eSrc:G.obj (rO B (B.tensorObj X B.unitObj) (fun i=>Q (B.srcMap (B.rightUnitor X).hom i)))= G.obj (rO B (B.tensorObj X B.unitObj) P))
   (eTgt:G.obj (rO B X (fun j=>Q (B.tgtMap (B.rightUnitor X).hom j)))= G.obj (rO B X (nC (B.pi0Obj X) a.1))),
   C.comp
    (homCast (C:=cS C) eSrc eTgt (G.map (B.restrictMor (B.rightUnitor X).hom Q)))
    (C.comp (G.map rtIso.inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj eX e0)) (C.id _)) (C.comp ((tS G) _ _).hom (C.tensorHom (C.id (G.obj (rO B X (nC (B.pi0Obj X) a.1)))) (C.comp (G.map (rU B d).inv) (uS G).hom)))))=
   (rN C (G.obj (rO B X (nC (B.pi0Obj X) a.1)))).hom:=by
  intro PX D P0 h0;subst D;subst h0;intro g rtIso l z eX e0 eSrc eTgt;have w:=cG (G.map) z
  rw[zy (bZ B) (cM C) G,G.map_comp,G.map_comp,G.map_comp,
   zy (bZ B) (cM C) G,G.map_id] at w
  have r:homCast (C:=cS C) eSrc eTgt (G.map (B.restrictMor (B.rightUnitor X).hom Q))=
    C.comp (homCast (C:=cS C) rfl (cG G.obj (cG (rO B X) g.symm)) (C.id _))
     (homCast (C:=cS C) (cG G.obj (cG (rO B (B.tensorObj X B.unitObj)) l)) rfl (G.map (B.restrictMor (B.rightUnitor X).hom Q))):=by
   rw[zs,zz]
  rw[r,w,q1,iC C]
  rw[←cA C (homCast (C:=cS C) rfl (cG G.obj (cG (rO B X) g.symm)) (C.id _)),
   zs,zz,q1,iC C]
  simp only[cA C]
  rw[←cA C (G.map rtIso.hom),
   ←G.map_comp,rtIso.inv_hom,G.map_id,iC C,
   ←cA C (G.map (B.tensorHom _ _)),G.tensorIso_nat,cA C,
   ←tC C,cI C,G.map_id,←cA C (G.map (rU B _).hom),
   ←G.map_comp,(rU B _).inv_hom,G.map_id,iC C,G.map_rightUnitor]
 have k:∀(b:Fin (2^B.pi0Obj X)) (N:b=a)
   (eS:qs B C F G (B.tensorObj X B.unitObj) (fun i=>Q (B.srcMap (B.rightUnitor X).hom i))=qs B C F G (B.tensorObj X B.unitObj) P)
   (eT:qs B C F G X (fun j=>Q (B.tgtMap (B.rightUnitor X).hom j))=qo B C F G X b),
   C.comp (C.inj (qo B C F G X) b)
    (C.comp (homCast (C:=cS C) eS eT (C.tensorHom (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (B.rightUnitor X).hom Q)))) (C.comp (C.comp (C.tensorHom (C.comp (F.map (rT B X B.unitObj (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) H.symm) (cG (rO B B.unitObj) K.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X B.unitObj P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) u.symm) (cG (rO B B.unitObj) E.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1))) (F.obj (rO B B.unitObj (fun i=>!(d i)))) (G.obj (rO B B.unitObj d))).hom) (C.tensorHom (C.id (qo B C F G X a)) s)))=
   C.comp (C.inj (qo B C F G X) a) (rN C (qo B C F G X a)).hom:=by
  intro b N;subst N;intro eS eT;apply cG (C.comp (C.inj (qo B C F G X) b));have h:homCast (C:=cS C) eS eT
    (C.tensorHom (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (B.rightUnitor X).hom Q)))=
   C.tensorHom
    (homCast (C:=cS C) (cG (fun p=>F.obj (rO B (B.tensorObj X B.unitObj) (fun i=>!(p i)))) (funext t)) (cG (fun p=>F.obj (rO B X (fun i=>!(p i)))) f) (F.map (B.restrictMor (B.rightUnitor X).hom (fun c=>!(Q c)))))
    (homCast (C:=cS C) (cG (fun p=>G.obj (rO B (B.tensorObj X B.unitObj) p)) (funext t)) (cG (fun p=>G.obj (rO B X p)) f) (G.map (B.restrictMor (B.rightUnitor X).hom Q))):=by
   rw[←y2 (cM C)]
  rw[h];have I:C.tensorHom (C.id (qo B C F G X b)) s=
    C.comp
     (C.tensorHom (C.tensorHom (C.id _) (C.id _)) (C.tensorHom (C.comp (F.map (rU B (fun i=>!(d i))).inv) (uS F).hom) (C.comp (G.map (rU B d).inv) (uS G).hom)))
     (C.tensorHom (C.id (qo B C F G X b)) (lU C (cU C)).inv):=by
   rw[tI C,←tC C,iC C]
  rw[I,cA C (C.tensorHom _ _) (qt (cM C) _ _ _ _).hom,
   ←cA C (qt (cM C) _ _ _ _).hom,
   zc (cM C),
   ←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C,
   ←cA C (C.tensorHom _ _),←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C]
  simp only[cA C];have S:=q _ H _ K hXF (rT B X B.unitObj (fun i=>!(P i))) (funext L) hruF
   (cG (rO B X) H.symm)
   (cG (rO B B.unitObj) K.symm)
   (cG (fun p=>F.obj (rO B (B.tensorObj X B.unitObj) p)) (funext L))
   (cG (fun p=>F.obj (rO B X p)) (hXF.symm.trans H))
  have R:=o _ u _ E hXG (rT B X B.unitObj P) (funext t) hruG
   (cG (rO B X) u.symm)
   (cG (rO B B.unitObj) E.symm)
   (cG (fun p=>G.obj (rO B (B.tensorObj X B.unitObj) p)) (funext t))
   (cG (fun p=>G.obj (rO B X p)) (hXG.symm.trans u))
  rw[S,R];exact va (cM C) _ _
 exact k _ A _ _
theorem p6 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (X Y:B.Obj):
  C.comp (zf B C F G (B.braiding X Y).hom) (qr B C F G X Y).hom=
   C.comp (qr B C F G Y X).hom (cW C (w0 B C F G X) (w0 B C F G Y)).hom:=by
 apply ab C (qo B C F G X) (qo B C F G Y);intro a b;rw[cA C,qp,←cA C (zf B C F G (B.braiding X Y).hom)]
 rw[cA C (qr B C F G Y X).hom,cV C,←cA C (qr B C F G Y X).hom,
  qp,cA C,cA C]
 let l0:=(qa B X Y).toFun (q5 a b)
 let E:=(qa B Y X).toFun (q5 b a)
 have I:=w8 B C F G (B.braiding X Y).hom
  (B.pi0Mor_braiding X Y) (B.srcMap_braiding X Y) l0
 dsimp only at I
 rw[←cA C (zf B C F G (B.braiding X Y).hom),I,cA C,
  qv,qv]
 let P:=nC (B.pi0Obj (B.tensorObj X Y)) l0.1
 let Q:Fin (B.pi0Mor (B.braiding X Y).hom)->Bool:=fun c=>P ⟨c.1,B.pi0Mor_braiding X Y ▸ c.2⟩
 have N:∀ i,Q (B.srcMap (B.braiding X Y).hom i)=P i:=fun i=>cG P (fZ (B.srcMap_braiding X Y i))
 have l6:∀ i,(!(Q (B.srcMap (B.braiding X Y).hom i)))=!(P i):=fun i=>cG (!·) (N i)
 have V:splitColorCastL (pT B X Y) P=nC (B.pi0Obj X) a.1:=
  (qd B X Y (q5 a b)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qc a b))
 have T:splitColorCastR (pT B X Y) P=nC (B.pi0Obj Y) b.1:=
  (qe B X Y (q5 a b)).trans
   (cG (fun x:Fin (2^B.pi0Obj Y)=>nC (B.pi0Obj Y) x.1) (qb a b))
 have l5:splitColorCastL (pT B X Y) (fun i=>!(P i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF V i)
 have l4:splitColorCastR (pT B X Y) (fun i=>!(P i))=(fun j=>!(nC (B.pi0Obj Y) b.1 j)):=fE fun j=>cG (!·) (cF T j)
 let r:=nC (B.pi0Obj (B.tensorObj Y X)) E.1
 have U:splitColorCastL (pT B Y X) r=nC (B.pi0Obj Y) b.1:=
  (qd B Y X (q5 b a)).trans
   (cG (fun x:Fin (2^B.pi0Obj Y)=>nC (B.pi0Obj Y) x.1) (qc b a))
 have S:splitColorCastR (pT B Y X) r=nC (B.pi0Obj X) a.1:=
  (qe B Y X (q5 b a)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qb b a))
 have O:splitColorCastL (pT B Y X) (fun i=>!(r i))=(fun j=>!(nC (B.pi0Obj Y) b.1 j)):=fE fun j=>cG (!·) (cF U j)
 have L:splitColorCastR (pT B Y X) (fun i=>!(r i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF S i)
 obtain ⟨hXG,hYG,_⟩:=B.restrict_braiding X Y P Q N
 have d:(fun j=>Q (B.tgtMap (B.braiding X Y).hom j))=r:=(wm (pT B Y X) _ _).mpr ⟨hYG.symm.trans (T.trans U.symm),hXG.symm.trans (V.trans S.symm)⟩
 have K:wo (fun j=>Q (B.tgtMap (B.braiding X Y).hom j))=E:=by rw[d,q7]
 have o:∀(H:sF (bZ B) (cM C))
   (P0:Fin (B.pi0Obj (B.tensorObj X Y))->Bool)
   (P1':Fin (B.pi0Obj (B.tensorObj Y X))->Bool)
   (Q0:Fin (B.pi0Mor (B.braiding X Y).hom)->Bool)
   (PA:Fin (B.pi0Obj X)->Bool) (PB:Fin (B.pi0Obj Y)->Bool)
   (R:splitColorCastL (pT B X Y) P0=PA)
   (M:splitColorCastR (pT B X Y) P0=PB)
   (D:splitColorCastL (pT B Y X) P1'=PB)
   (A:splitColorCastR (pT B Y X) P1'=PA)
   (g:(fun i=>Q0 (B.srcMap (B.braiding X Y).hom i))=P0)
   (e:(fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j))=P1'),
   C.comp
    (homCast (C:=cS C) (cG (fun p=>H.obj (rO B (B.tensorObj X Y) p)) g) (cG (fun p=>H.obj (rO B (B.tensorObj Y X) p)) e) (H.map (B.restrictMor (B.braiding X Y).hom Q0)))
    (C.comp (H.map (rT B X Y P0).inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B X) R.symm) (cG (rO B Y) M.symm))) (C.id _)) ((tS H) _ _).hom))=
   C.comp
    (C.comp (H.map (rT B Y X P1').inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B Y) D.symm) (cG (rO B X) A.symm))) (C.id _)) ((tS H) _ _).hom))
    (cW C (H.obj (rO B X PA)) (H.obj (rO B Y PB))).hom:=by
  intro H P0 P1' Q0 PA PB R M D A g e
  obtain ⟨hX,hY,hbr⟩:=B.restrict_braiding X Y P0 Q0 (fun i=>cF g i)
  have J:=cG H.map hbr;rw[H.map_comp,zy (bZ B) (cM C) H,H.map_comp,H.map_comp] at J;have W:∀(P1'':Fin (B.pi0Obj (B.tensorObj Y X))->Bool) (t:P1''=P1')
    (PA1 PA2:Fin (B.pi0Obj X)->Bool) (y:PA1=PA) (l:PA2=PA)
    (PB1 PB2:Fin (B.pi0Obj Y)->Bool) (w:PB1=PB) (h:PB2=PB)
    (rt1:kI (bS B) (rO B (B.tensorObj X Y) P0) (B.tensorObj (rO B X PA1) (rO B Y PB1)))
    (rt2:kI (bS B) (rO B (B.tensorObj Y X) P1'') (B.tensorObj (rO B Y PB2) (rO B X PA2)))
    (l3:PA1=PA2) (l2:PB1=PB2)
    (f:C.Hom (H.obj (rO B (B.tensorObj X Y) P0)) (H.obj (rO B (B.tensorObj Y X) P1'')))
    (Z:C.comp (H.map rt2.hom) f= C.comp (H.map (B.braiding (rO B X PA2) (rO B Y PB2)).hom) (C.comp (H.map (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B X) l3) (B.id (rO B X PA1))) (homCast (C:=bS B) rfl (cG (rO B Y) l2) (B.id (rO B Y PB1))))) (H.map rt1.hom))),
    C.comp
     (homCast (C:=cS C) rfl (cG (fun p=>H.obj (rO B (B.tensorObj Y X) p)) t) f)
     (C.comp (H.map rt1.inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B X) y.symm) (cG (rO B Y) w.symm))) (C.id _)) ((tS H) _ _).hom))=
    C.comp
     (C.comp (homCast (C:=cS C) rfl (cG (fun p=>H.obj (rO B (B.tensorObj Y X) p)) t) (H.map rt2.inv)) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B Y) h.symm) (cG (rO B X) l.symm))) (C.id _)) ((tS H) _ _).hom))
     (cW C (H.obj (rO B X PA)) (H.obj (rO B Y PB))).hom:=by
   intro P1'' t PA1 PA2 y l PB1 PB2 w h;subst t;subst y;subst l;subst w;subst h;intro rt1 rt2 l3 l2 f Z;rw[q1,q1,q1,q1,iC C,iC C];rw[q1,q1,bY B,H.map_id,iC C] at Z;apply q6 (zn H rt2);dsimp only[zn];rw[←cA C,←cA C,Z];simp only[cA C]
   rw[←cA C (H.map rt1.hom),←H.map_comp,rt1.inv_hom,H.map_id,iC C,
    H.map_braiding,←cA C (H.map rt2.hom),
    ←H.map_comp,rt2.inv_hom,H.map_id,iC C]
  have s:=W (fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j)) e
   (splitColorCastL (pT B X Y) P0) (splitColorCastR (pT B Y X) (fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j)))
   R (hX.symm.trans R)
   (splitColorCastR (pT B X Y) P0) (splitColorCastL (pT B Y X) (fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j)))
   M (hY.symm.trans M)
   (rT B X Y P0) (rT B Y X (fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j)))
   hX hY
   (homCast (C:=cS C) (cG (fun p=>H.obj (rO B (B.tensorObj X Y) p)) g) rfl (H.map (B.restrictMor (B.braiding X Y).hom Q0)))
   J
  have q:∀(P1'':Fin (B.pi0Obj (B.tensorObj Y X))->Bool) (t:P1''=P1')
    (h:splitColorCastL (pT B Y X) P1''=PB)
    (l:splitColorCastR (pT B Y X) P1''=PA),
    C.comp (homCast (C:=cS C) rfl (cG (fun p=>H.obj (rO B (B.tensorObj Y X) p)) t) (H.map (rT B Y X P1'').inv))
     (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B Y) h.symm) (cG (rO B X) l.symm))) (C.id _))=
    C.comp (H.map (rT B Y X P1').inv)
     (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B Y) D.symm) (cG (rO B X) A.symm))) (C.id _)):=by
   intro P1'' t;subst t;intro _ _;rw[q1]
  rw[←cA C (homCast (C:=cS C) rfl (cG (fun p=>H.obj (rO B (B.tensorObj Y X) p)) e) (H.map (rT B Y X (fun j=>Q0 (B.tgtMap (B.braiding X Y).hom j))).inv)),
   q _ e (hY.symm.trans M) (hX.symm.trans R),cA C (H.map (rT B Y X P1').inv),zz] at s
  exact s
 have z:∀(k:Fin (2^B.pi0Obj (B.tensorObj Y X))) (l1:k=E)
   (eS:qs B C F G (B.tensorObj X Y) (fun i=>Q (B.srcMap (B.braiding X Y).hom i))=qs B C F G (B.tensorObj X Y) P)
   (eT:qs B C F G (B.tensorObj Y X) (fun j=>Q (B.tgtMap (B.braiding X Y).hom j))=qo B C F G (B.tensorObj Y X) k),
   C.comp (C.inj (qo B C F G (B.tensorObj Y X)) k)
    (C.comp (homCast (C:=cS C) eS eT (C.tensorHom (F.map (B.restrictMor (B.braiding X Y).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (B.braiding X Y).hom Q)))) (C.comp (C.tensorHom (C.comp (F.map (rT B X Y (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) l5.symm) (cG (rO B Y) l4.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X Y P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) V.symm) (cG (rO B Y) T.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1))) (F.obj (rO B Y (fun j=>!(nC (B.pi0Obj Y) b.1 j)))) (G.obj (rO B Y (nC (B.pi0Obj Y) b.1)))).hom))=
   C.comp (C.inj (qo B C F G (B.tensorObj Y X)) E)
    (C.comp (C.comp (C.tensorHom (C.comp (F.map (rT B Y X (fun i=>!(r i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B Y) O.symm) (cG (rO B X) L.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B Y X r).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B Y) U.symm) (cG (rO B X) S.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B Y (fun j=>!(nC (B.pi0Obj Y) b.1 j)))) (G.obj (rO B Y (nC (B.pi0Obj Y) b.1))) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1)))).hom) (cW C (qo B C F G X a) (qo B C F G Y b)).hom):=by
  intro k l1;subst l1;intro eS eT;apply cG (C.comp (C.inj (qo B C F G (B.tensorObj Y X)) E));have v:homCast (C:=cS C) eS eT
    (C.tensorHom (F.map (B.restrictMor (B.braiding X Y).hom (fun c=>!(Q c)))) (G.map (B.restrictMor (B.braiding X Y).hom Q)))=
   C.tensorHom
    (homCast (C:=cS C) (cG (fun p=>F.obj (rO B (B.tensorObj X Y) (fun i=>!(p i)))) (funext N)) (cG (fun p=>F.obj (rO B (B.tensorObj Y X) (fun i=>!(p i)))) d) (F.map (B.restrictMor (B.braiding X Y).hom (fun c=>!(Q c)))))
    (homCast (C:=cS C) (cG (fun p=>G.obj (rO B (B.tensorObj X Y) p)) (funext N)) (cG (fun p=>G.obj (rO B (B.tensorObj Y X) p)) d) (G.map (B.restrictMor (B.braiding X Y).hom Q))):=by
   rw[←y2 (cM C)]
  rw[v,←cA C (C.tensorHom _ _),←tC C,
   cA C (C.tensorHom _ _),←yn (cM C),
   ←cA C (C.tensorHom _ _),←tC C]
  apply cG (fun u=>C.comp u _);have l8:=o F (fun i=>!(P i)) (fun i=>!(r i)) (fun c=>!(Q c))
   (fun i=>!(nC (B.pi0Obj X) a.1 i)) (fun j=>!(nC (B.pi0Obj Y) b.1 j))
   l5 l4 O L (funext l6) (fE fun j=>cG (!·) (cF d j))
  have l7:=o G P r Q (nC (B.pi0Obj X) a.1) (nC (B.pi0Obj Y) b.1)
   V T U S (funext N) d
  exact cY C.tensorHom l8 l7
 exact z _ K _ _
theorem pw (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (X Y Z:B.Obj):
  C.comp (zf B C F G (B.assocIso X Y Z).hom)
    (C.comp (qr B C F G (B.tensorObj X Y) Z).hom (C.tensorHom (qr B C F G X Y).hom (C.id (w0 B C F G Z))))=
   C.comp (qr B C F G X (B.tensorObj Y Z)).hom
    (C.comp (C.tensorHom (C.id (w0 B C F G X)) (qr B C F G Y Z).hom) (aI C (w0 B C F G X) (w0 B C F G Y) (w0 B C F G Z)).hom):=by
 apply p4 C (qo B C F G X) (qo B C F G Y) (qo B C F G Z);intro a b c
 let S:=(qa B X Y).toFun (q5 a b)
 let R:=(qa B Y Z).toFun (q5 b c)
 let lj:=(qa B (B.tensorObj X Y) Z).toFun (q5 S c)
 let l4:=(qa B X (B.tensorObj Y Z)).toFun (q5 a R)
 have ld:C.comp (C.tensorHom (qr B C F G X Y).hom (C.id (w0 B C F G Z)))
   (C.tensorHom (C.tensorHom (C.inj (qo B C F G X) a) (C.inj (qo B C F G Y) b)) (C.inj (qo B C F G Z) c))=
   C.comp (C.tensorHom (C.inj (qo B C F G (B.tensorObj X Y)) S) (C.inj (qo B C F G Z) c))
    (C.tensorHom (C.comp (qn B C F G X Y (q5 a b)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G X) (qc a b).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G Y) (qb a b).symm) (C.id _)))) (C.id (qo B C F G Z c))):=by
  rw[←tC C,iC C,qp,←tC C,cI C]
 have la:C.comp (C.tensorHom (C.id (w0 B C F G X)) (qr B C F G Y Z).hom)
   (C.comp (aI C (w0 B C F G X) (w0 B C F G Y) (w0 B C F G Z)).hom (C.tensorHom (C.tensorHom (C.inj (qo B C F G X) a) (C.inj (qo B C F G Y) b)) (C.inj (qo B C F G Z) c)))=
   C.comp (C.tensorHom (C.inj (qo B C F G X) a) (C.inj (qo B C F G (B.tensorObj Y Z)) R))
    (C.comp (C.tensorHom (C.id (qo B C F G X a)) (C.comp (qn B C F G Y Z (q5 b c)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G Y) (qc b c).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G Z) (qb b c).symm) (C.id _))))) (aI C (qo B C F G X a) (qo B C F G Y b) (qo B C F G Z c)).hom):=by
  rw[C.assoc_nat,←cA C,←tC C,iC C,qp];have lk:C.tensorHom (C.inj (qo B C F G X) a)
    (C.comp (C.inj (qo B C F G (B.tensorObj Y Z)) R) (C.comp (qn B C F G Y Z (q5 b c)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G Y) (qc b c).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G Z) (qb b c).symm) (C.id _)))))=
   C.comp (C.tensorHom (C.inj (qo B C F G X) a) (C.inj (qo B C F G (B.tensorObj Y Z)) R))
    (C.tensorHom (C.id (qo B C F G X a)) (C.comp (qn B C F G Y Z (q5 b c)).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G Y) (qc b c).symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G Z) (qb b c).symm) (C.id _))))):=by
   rw[←tC C,cI C]
  rw[lk,cA C]
 rw[cA C,cA C,ld,
  ←cA C (qr B C F G (B.tensorObj X Y) Z).hom,qp,
  ←cA C (zf B C F G (B.assocIso X Y Z).hom),←cA C (zf B C F G (B.assocIso X Y Z).hom)]
 rw[cA C (qr B C F G X (B.tensorObj Y Z)).hom,
  cA C (C.tensorHom (C.id (w0 B C F G X)) (qr B C F G Y Z).hom),la,
  ←cA C (qr B C F G X (B.tensorObj Y Z)).hom,qp,
  cA C,cA C]
 have l5:=w8 B C F G (B.assocIso X Y Z).hom
  (B.pi0Mor_assoc X Y Z) (B.srcMap_assoc X Y Z) lj
 dsimp only[lj] at l5
 rw[←cA C (zf B C F G (B.assocIso X Y Z).hom),l5,cA C,cA C,
  ←cA C (qn B C F G (B.tensorObj X Y) Z (q5 S c)).hom,
  qv B C F G (B.tensorObj X Y) Z S c,
  qv B C F G X Y a b,
  qv B C F G X (B.tensorObj Y Z) a R,
  qv B C F G Y Z b c]
 let P:=nC (B.pi0Obj (B.tensorObj (B.tensorObj X Y) Z)) lj.1
 let D:=nC (B.pi0Obj (B.tensorObj X Y)) S.1
 let A:=nC (B.pi0Obj (B.tensorObj Y Z)) R.1
 let N:=nC (B.pi0Obj (B.tensorObj X (B.tensorObj Y Z))) l4.1
 let Q:Fin (B.pi0Mor (B.assocIso X Y Z).hom)->Bool:=fun d=>P ⟨d.1,B.pi0Mor_assoc X Y Z ▸ d.2⟩
 have l1:∀ i,Q (B.srcMap (B.assocIso X Y Z).hom i)=P i:=fun i=>cG P (fZ (B.srcMap_assoc X Y Z i))
 have ha:∀ i,(!(Q (B.srcMap (B.assocIso X Y Z).hom i)))=!(P i):=fun i=>cG (!·) (l1 i)
 have z:splitColorCastL (pT B (B.tensorObj X Y) Z) P=D:=
  (qd B (B.tensorObj X Y) Z (q5 S c)).trans
   (cG (fun x:Fin (2^B.pi0Obj (B.tensorObj X Y))=>nC (B.pi0Obj (B.tensorObj X Y)) x.1) (qc S c))
 have M:splitColorCastR (pT B (B.tensorObj X Y) Z) P=nC (B.pi0Obj Z) c.1:=
  (qe B (B.tensorObj X Y) Z (q5 S c)).trans
   (cG (fun x:Fin (2^B.pi0Obj Z)=>nC (B.pi0Obj Z) x.1) (qb S c))
 have f:splitColorCastL (pT B X Y) D=nC (B.pi0Obj X) a.1:=
  (qd B X Y (q5 a b)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qc a b))
 have e:splitColorCastR (pT B X Y) D=nC (B.pi0Obj Y) b.1:=
  (qe B X Y (q5 a b)).trans
   (cG (fun x:Fin (2^B.pi0Obj Y)=>nC (B.pi0Obj Y) x.1) (qb a b))
 have J:splitColorCastL (pT B X (B.tensorObj Y Z)) N=nC (B.pi0Obj X) a.1:=
  (qd B X (B.tensorObj Y Z) (q5 a R)).trans
   (cG (fun x:Fin (2^B.pi0Obj X)=>nC (B.pi0Obj X) x.1) (qc a R))
 have w:splitColorCastR (pT B X (B.tensorObj Y Z)) N=A:=
  (qe B X (B.tensorObj Y Z) (q5 a R)).trans
   (cG (fun x:Fin (2^B.pi0Obj (B.tensorObj Y Z))=>nC (B.pi0Obj (B.tensorObj Y Z)) x.1) (qb a R))
 have q:splitColorCastL (pT B Y Z) A=nC (B.pi0Obj Y) b.1:=
  (qd B Y Z (q5 b c)).trans
   (cG (fun x:Fin (2^B.pi0Obj Y)=>nC (B.pi0Obj Y) x.1) (qc b c))
 have o:splitColorCastR (pT B Y Z) A=nC (B.pi0Obj Z) c.1:=
  (qe B Y Z (q5 b c)).trans
   (cG (fun x:Fin (2^B.pi0Obj Z)=>nC (B.pi0Obj Z) x.1) (qb b c))
 obtain ⟨hXG,hYG,hZG,hasG⟩:=B.restrict_assoc X Y Z P Q l1
 obtain ⟨hXF,hYF,hZF,hasF⟩:=B.restrict_assoc X Y Z (fun i=>!(P i)) (fun d=>!(Q d)) ha
 have l0:splitColorCastL (pT B X (B.tensorObj Y Z)) (fun j=>Q (B.tgtMap (B.assocIso X Y Z).hom j))=
   nC (B.pi0Obj X) a.1:=by
  rw[←hXG,z,f]
 have I:splitColorCastR (pT B X (B.tensorObj Y Z)) (fun j=>Q (B.tgtMap (B.assocIso X Y Z).hom j))=
   A:=by
  apply (wm (pT B Y Z) _ _).mpr;constructor
  ·rw[←hYG,z,e,q]
  ·rw[←hZG,M,o]
 have r:(fun j=>Q (B.tgtMap (B.assocIso X Y Z).hom j))=N:=
  (wm (pT B X (B.tensorObj Y Z)) _ _).mpr
   ⟨l0.trans J.symm,I.trans w.symm⟩
 have l7:wo (fun j=>Q (B.tgtMap (B.assocIso X Y Z).hom j))=l4:=by rw[r,q7]
 have O:∀(H:sF (bZ B) (cM C))
   (P0:Fin (B.pi0Obj (B.tensorObj (B.tensorObj X Y) Z))->Bool)
   (Q0:Fin (B.pi0Mor (B.assocIso X Y Z).hom)->Bool)
   (lp:∀ i,Q0 (B.srcMap (B.assocIso X Y Z).hom i)=P0 i)
   (PA:Fin (B.pi0Obj X)->Bool) (PB:Fin (B.pi0Obj Y)->Bool) (PC:Fin (B.pi0Obj Z)->Bool)
   (P1:Fin (B.pi0Obj (B.tensorObj X Y))->Bool) (P2:Fin (B.pi0Obj (B.tensorObj Y Z))->Bool)
   (PR0:Fin (B.pi0Obj (B.tensorObj X (B.tensorObj Y Z)))->Bool)
   (h1:P1=splitColorCastL (pT B (B.tensorObj X Y) Z) P0)
   (hb:PC=splitColorCastR (pT B (B.tensorObj X Y) Z) P0)
   (hd:PA=splitColorCastL (pT B X Y) P1)
   (hc:PB=splitColorCastR (pT B X Y) P1)
   (lz:PR0=(fun j=>Q0 (B.tgtMap (B.assocIso X Y Z).hom j)))
   (h2:P2=splitColorCastR (pT B X (B.tensorObj Y Z)) PR0)
   (e1:rO B (B.tensorObj X Y) P1=rO B (B.tensorObj X Y) (splitColorCastL (pT B (B.tensorObj X Y) Z) P0))
   (eC:rO B Z PC=rO B Z (splitColorCastR (pT B (B.tensorObj X Y) Z) P0))
   (eA:rO B X PA=rO B X (splitColorCastL (pT B X Y) P1))
   (eB:rO B Y PB=rO B Y (splitColorCastR (pT B X Y) P1))
   (eA':rO B X PA=rO B X (splitColorCastL (pT B X (B.tensorObj Y Z)) PR0))
   (e2:rO B (B.tensorObj Y Z) P2=rO B (B.tensorObj Y Z) (splitColorCastR (pT B X (B.tensorObj Y Z)) PR0))
   (eB':rO B Y PB=rO B Y (splitColorCastL (pT B Y Z) P2))
   (eC':rO B Z PC=rO B Z (splitColorCastR (pT B Y Z) P2))
   (eSrc:H.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) (fun i=>Q0 (B.srcMap (B.assocIso X Y Z).hom i)))= H.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) P0))
   (eTgt:H.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) (fun j=>Q0 (B.tgtMap (B.assocIso X Y Z).hom j)))= H.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) PR0)),
   C.comp
    (homCast (C:=cS C) eSrc eTgt (H.map (B.restrictMor (B.assocIso X Y Z).hom Q0)))
    (C.comp (C.comp (H.map (rT B (B.tensorObj X Y) Z P0).inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj e1 eC)) (C.id _)) ((tS H) _ _).hom)) (C.tensorHom (C.comp (H.map (rT B X Y P1).inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj eA eB)) (C.id _)) ((tS H) _ _).hom)) (C.id _)))=
   C.comp
    (C.comp (H.map (rT B X (B.tensorObj Y Z) PR0).inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj eA' e2)) (C.id _)) ((tS H) _ _).hom))
    (C.comp (C.tensorHom (C.id _) (C.comp (H.map (rT B Y Z P2).inv) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj eB' eC')) (C.id _)) ((tS H) _ _).hom))) (aI C (H.obj (rO B X PA)) (H.obj (rO B Y PB)) (H.obj (rO B Z PC))).hom):=by
  intro H P0 Q0 lp PA PB PC P1 P2 PR0 h1 hb hd hc lz h2;subst h1;subst hb;subst hd;subst hc;subst lz;subst h2;intro e1 eC eA eB eA' e2 eB' eC' eSrc eTgt
  obtain ⟨hX,hY,hZ,hrm⟩:=B.restrict_assoc X Y Z P0 Q0 lp
  have l6:=cG H.map hrm
  rw[H.map_comp,H.map_comp,zy (bZ B) (cM C) H,
   H.map_comp,H.map_comp,H.map_comp] at l6
  apply q6 (zn H (rT B X (B.tensorObj Y Z) _));apply q6 (zn H (qg (bZ B) (zg (bS B) _) (rT B Y Z _)));dsimp only[zn,qg,zg];rw[q1,q1,iC C,iC C];have ls:homCast (C:=cS C) eSrc eTgt (H.map (B.restrictMor (B.assocIso X Y Z).hom Q0))=
    homCast (C:=cS C) (cG H.obj (cG (rO B (B.tensorObj (B.tensorObj X Y) Z)) (funext lp))) rfl
     (H.map (B.restrictMor (B.assocIso X Y Z).hom Q0)):=rfl
  rw[ls]
  rw[←cA C (H.map (rT B X (B.tensorObj Y Z) _).hom),
   ←cA C (H.map (B.tensorHom _ _)),l6]
  simp only[cA C]
  rw[←cA C (H.map (rT B (B.tensorObj X Y) Z P0).hom),
   ←H.map_comp,(rT B (B.tensorObj X Y) Z P0).inv_hom,H.map_id,iC C,
   ←cA C (H.map (B.tensorHom (rT B X Y _).hom _)),
   H.tensorIso_nat,cA C,←tC C,H.map_id,iC C,
   ←cA C (H.map (rT B X Y _).hom),
   ←H.map_comp,(rT B X Y _).inv_hom,H.map_id,iC C]
  have l8:∀(U1 U2 V1 V2:B.Obj) (T:U1=U2) (g:B.Hom V1 V2),
    C.comp (H.map (B.tensorHom (B.id U2) g)) (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj T rfl)) (C.id _))=
    C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj T rfl)) (C.id _)) (H.map (B.tensorHom (B.id U1) g)):=by
   intro U1 U2 V1 V2 T g;subst T;rw[q1,q1,cI C,iC C]
  rw[←cA C (H.map (rT B X (B.tensorObj Y Z) _).hom),
   ←H.map_comp,(rT B X (B.tensorObj Y Z) _).inv_hom,H.map_id,iC C,
   ←cA C (H.map (B.tensorHom _ (rT B Y Z _).hom)),
   l8 _ _ _ _ eA',cA C,
   ←cA C (H.map (B.tensorHom _ (rT B Y Z _).hom)),
   H.tensorIso_nat,cA C,
   ←cA C (C.tensorHom (H.map (B.id _)) (H.map (rT B Y Z _).hom)),
   ←tC C,H.map_id,iC C,
   ←cA C (H.map (rT B Y Z _).hom),
   ←H.map_comp,(rT B Y Z _).inv_hom,H.map_id,iC C]
  have ln:∀(U1 U2 V1 V2 W1 W2:B.Obj) (T:U1=U2) (li:V1=V2) (lh:W1=W2),
    C.comp (H.map (B.assocIso U2 V2 W2).hom)
     (C.comp (H.map (B.tensorHom (B.tensorHom (homCast (C:=bS B) rfl T (B.id U1)) (homCast (C:=bS B) rfl li (B.id V1))) (homCast (C:=bS B) rfl lh (B.id W1)))) (C.comp ((tS H) (B.tensorObj U1 V1) W1).hom (C.tensorHom ((tS H) U1 V1).hom (C.id (H.obj W1)))))=
    C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj T rfl)) (C.id _))
     (C.comp ((tS H) U1 (B.tensorObj V2 W2)).hom (C.comp (C.tensorHom (C.id (H.obj U1)) (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj li lh)) (C.id _)) ((tS H) V1 W1).hom)) (aI C (H.obj U1) (H.obj V1) (H.obj W1)).hom)):=by
   intro U1 U2 V1 V2 W1 W2 T li lh;subst T;subst li;subst lh
   rw[q1,q1,q1,q1,q1,
    bY B,bY B,H.map_id,iC C,iC C,iC C]
   exact H.map_assoc U1 V1 W1
  exact ln _ _ _ _ _ _ (cG (rO B X) hX) (cG (rO B Y) hY) (cG (rO B Z) hZ)
 have E:splitColorCastL (pT B (B.tensorObj X Y) Z) (fun i=>!(P i))=(fun i=>!(D i)):=fE fun i=>cG (!·) (cF z i)
 have L:splitColorCastR (pT B (B.tensorObj X Y) Z) (fun i=>!(P i))=(fun k=>!(nC (B.pi0Obj Z) c.1 k)):=fE fun k=>cG (!·) (cF M k)
 have l:splitColorCastL (pT B X Y) (fun i=>!(D i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF f i)
 have h:splitColorCastR (pT B X Y) (fun i=>!(D i))=(fun j=>!(nC (B.pi0Obj Y) b.1 j)):=fE fun j=>cG (!·) (cF e j)
 have K:splitColorCastL (pT B X (B.tensorObj Y Z)) (fun i=>!(N i))=(fun i=>!(nC (B.pi0Obj X) a.1 i)):=fE fun i=>cG (!·) (cF J i)
 have y:splitColorCastR (pT B X (B.tensorObj Y Z)) (fun i=>!(N i))=(fun j=>!(A j)):=fE fun j=>cG (!·) (cF w j)
 have t:splitColorCastL (pT B Y Z) (fun j=>!(A j))=(fun j=>!(nC (B.pi0Obj Y) b.1 j)):=fE fun j=>cG (!·) (cF q j)
 have s:splitColorCastR (pT B Y Z) (fun j=>!(A j))=(fun k=>!(nC (B.pi0Obj Z) c.1 k)):=fE fun k=>cG (!·) (cF o k)
 have W:(fun j=>!(Q (B.tgtMap (B.assocIso X Y Z).hom j)))=(fun i=>!(N i)):=fE fun j=>cG (!·) (cF r j)
 have hQtgt_YZn:splitColorCastR (pT B X (B.tensorObj Y Z)) (fun j=>!(Q (B.tgtMap (B.assocIso X Y Z).hom j)))=(fun j=>!(A j)):=fE fun j=>cG (!·) (cF I j)
 have l3:∀(k:Fin (2^B.pi0Obj (B.tensorObj X (B.tensorObj Y Z)))) (ly:k=l4)
   (eS:qs B C F G (B.tensorObj (B.tensorObj X Y) Z) (fun i=>Q (B.srcMap (B.assocIso X Y Z).hom i))= qs B C F G (B.tensorObj (B.tensorObj X Y) Z) P)
   (eT:qs B C F G (B.tensorObj X (B.tensorObj Y Z)) (fun j=>Q (B.tgtMap (B.assocIso X Y Z).hom j))= qo B C F G (B.tensorObj X (B.tensorObj Y Z)) k),
   C.comp (C.inj (qo B C F G (B.tensorObj X (B.tensorObj Y Z))) k)
    (C.comp (homCast (C:=cS C) eS eT (C.tensorHom (F.map (B.restrictMor (B.assocIso X Y Z).hom (fun d=>!(Q d)))) (G.map (B.restrictMor (B.assocIso X Y Z).hom Q)))) (C.comp (C.comp (C.tensorHom (C.comp (F.map (rT B (B.tensorObj X Y) Z (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B (B.tensorObj X Y)) E.symm) (cG (rO B Z) L.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B (B.tensorObj X Y) Z P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B (B.tensorObj X Y)) z.symm) (cG (rO B Z) M.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B (B.tensorObj X Y) (fun i=>!(D i)))) (G.obj (rO B (B.tensorObj X Y) D)) (F.obj (rO B Z (fun k=>!(nC (B.pi0Obj Z) c.1 k)))) (G.obj (rO B Z (nC (B.pi0Obj Z) c.1)))).hom) (C.tensorHom (C.comp (C.tensorHom (C.comp (F.map (rT B X Y (fun i=>!(D i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) l.symm) (cG (rO B Y) h.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X Y D).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) f.symm) (cG (rO B Y) e.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1))) (F.obj (rO B Y (fun j=>!(nC (B.pi0Obj Y) b.1 j)))) (G.obj (rO B Y (nC (B.pi0Obj Y) b.1)))).hom) (C.id (qo B C F G Z c)))))=
   C.comp (C.inj (qo B C F G (B.tensorObj X (B.tensorObj Y Z))) l4)
    (C.comp (C.comp (C.tensorHom (C.comp (F.map (rT B X (B.tensorObj Y Z) (fun i=>!(N i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) K.symm) (cG (rO B (B.tensorObj Y Z)) y.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X (B.tensorObj Y Z) N).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) J.symm) (cG (rO B (B.tensorObj Y Z)) w.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i)))) (G.obj (rO B X (nC (B.pi0Obj X) a.1))) (F.obj (rO B (B.tensorObj Y Z) (fun j=>!(A j)))) (G.obj (rO B (B.tensorObj Y Z) A))).hom) (C.comp (C.tensorHom (C.id (qo B C F G X a)) (C.comp (C.tensorHom (C.comp (F.map (rT B Y Z (fun j=>!(A j))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B Y) t.symm) (cG (rO B Z) s.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B Y Z A).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B Y) q.symm) (cG (rO B Z) o.symm))) (C.id _)) ((tS G) _ _).hom))) (qt (cM C) (F.obj (rO B Y (fun j=>!(nC (B.pi0Obj Y) b.1 j)))) (G.obj (rO B Y (nC (B.pi0Obj Y) b.1))) (F.obj (rO B Z (fun k=>!(nC (B.pi0Obj Z) c.1 k)))) (G.obj (rO B Z (nC (B.pi0Obj Z) c.1)))).hom)) (aI C (qo B C F G X a) (qo B C F G Y b) (qo B C F G Z c)).hom)):=by
  intro k ly;subst ly;intro eS eT;apply cG (C.comp (C.inj (qo B C F G (B.tensorObj X (B.tensorObj Y Z))) l4));have l2:homCast (C:=cS C) eS eT
    (C.tensorHom (F.map (B.restrictMor (B.assocIso X Y Z).hom (fun d=>!(Q d)))) (G.map (B.restrictMor (B.assocIso X Y Z).hom Q)))=
   C.tensorHom
    (homCast (C:=cS C) (cG (fun p=>F.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) (fun i=>!(p i)))) (funext l1)) (cG (fun p=>F.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) (fun i=>!(p i)))) r) (F.map (B.restrictMor (B.assocIso X Y Z).hom (fun d=>!(Q d)))))
    (homCast (C:=cS C) (cG (fun p=>G.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) p)) (funext l1)) (cG (fun p=>G.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) p)) r) (G.map (B.restrictMor (B.assocIso X Y Z).hom Q))):=by
   rw[←y2 (cM C)]
  rw[l2];have lb:∀ {lx lg lw V:C.Obj} (u:C.Hom lg lw) (v:C.Hom lx lg),
    C.tensorHom (C.comp u v) (C.id V)=C.comp (C.tensorHom u (C.id V)) (C.tensorHom v (C.id V)):=by
   intro _ _ _ _ u v;rw[←tC C,iC C]
  have l9:∀ {U lv lf lu:C.Obj} (u:C.Hom lf lu) (v:C.Hom lv lf),
    C.tensorHom (C.id U) (C.comp u v)=C.comp (C.tensorHom (C.id U) u) (C.tensorHom (C.id U) v):=by
   intro _ _ _ _ u v;rw[←tC C,iC C]
  rw[lb,l9];have lr:C.id (qo B C F G Z c)=C.tensorHom (C.id _) (C.id _):=(tI C _ _).symm;have lq:C.id (qo B C F G X a)=C.tensorHom (C.id _) (C.id _):=(tI C _ _).symm;simp only[cA C];rw[←cA C (qt (cM C) _ _ _ _).hom (C.tensorHom (C.tensorHom _ _) _)]
  have lm:C.comp (qt (cM C)
    (F.obj (rO B (B.tensorObj X Y) (fun i=>!(D i))))
    (G.obj (rO B (B.tensorObj X Y) D))
    (F.obj (rO B Z (fun k=>!(nC (B.pi0Obj Z) c.1 k))))
    (G.obj (rO B Z (nC (B.pi0Obj Z) c.1)))).hom
    (C.tensorHom (C.tensorHom (C.comp (F.map (rT B X Y (fun i=>!(D i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) l.symm) (cG (rO B Y) h.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X Y D).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) f.symm) (cG (rO B Y) e.symm))) (C.id _)) ((tS G) _ _).hom))) (C.id (qo B C F G Z c)))=
   C.comp
    (C.tensorHom (C.tensorHom (C.comp (F.map (rT B X Y (fun i=>!(D i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) l.symm) (cG (rO B Y) h.symm))) (C.id _)) ((tS F) _ _).hom)) (C.id _)) (C.tensorHom (C.comp (G.map (rT B X Y D).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) f.symm) (cG (rO B Y) e.symm))) (C.id _)) ((tS G) _ _).hom)) (C.id _)))
    (qt (cM C) _ _ _ _).hom:=by
   rw[lr,zc (cM C)]
  have ll:C.comp (qt (cM C)
    (F.obj (rO B X (fun i=>!(nC (B.pi0Obj X) a.1 i))))
    (G.obj (rO B X (nC (B.pi0Obj X) a.1)))
    (F.obj (rO B (B.tensorObj Y Z) (fun j=>!(A j))))
    (G.obj (rO B (B.tensorObj Y Z) A))).hom
    (C.tensorHom (C.id (qo B C F G X a)) (C.tensorHom (C.comp (F.map (rT B Y Z (fun j=>!(A j))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B Y) t.symm) (cG (rO B Z) s.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B Y Z A).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B Y) q.symm) (cG (rO B Z) o.symm))) (C.id _)) ((tS G) _ _).hom))))=
   C.comp
    (C.tensorHom (C.tensorHom (C.id _) (C.comp (F.map (rT B Y Z (fun j=>!(A j))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B Y) t.symm) (cG (rO B Z) s.symm))) (C.id _)) ((tS F) _ _).hom))) (C.tensorHom (C.id _) (C.comp (G.map (rT B Y Z A).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B Y) q.symm) (cG (rO B Z) o.symm))) (C.id _)) ((tS G) _ _).hom))))
    (qt (cM C) _ _ _ _).hom:=by
   rw[lq,zc (cM C)]
  rw[lm]
  rw[cA C (C.tensorHom _ _) (qt (cM C) _ _ _ _).hom,
   ←cA C (qt (cM C) _ _ _ _).hom (C.tensorHom (C.id _) (C.tensorHom _ _)),
   ll]
  simp only[←cA C];have lc:C.comp
    (C.comp (C.comp (C.tensorHom (homCast (C:=cS C) (cG (fun p=>F.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) (fun i=>!(p i)))) (funext l1)) (cG (fun p=>F.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) (fun i=>!(p i)))) r) (F.map (B.restrictMor (B.assocIso X Y Z).hom (fun d=>!(Q d))))) (homCast (C:=cS C) (cG (fun p=>G.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) p)) (funext l1)) (cG (fun p=>G.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) p)) r) (G.map (B.restrictMor (B.assocIso X Y Z).hom Q)))) (C.tensorHom (C.comp (F.map (rT B (B.tensorObj X Y) Z (fun i=>!(P i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B (B.tensorObj X Y)) E.symm) (cG (rO B Z) L.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B (B.tensorObj X Y) Z P).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B (B.tensorObj X Y)) z.symm) (cG (rO B Z) M.symm))) (C.id _)) ((tS G) _ _).hom)))) (C.tensorHom (C.tensorHom (C.comp (F.map (rT B X Y (fun i=>!(D i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) l.symm) (cG (rO B Y) h.symm))) (C.id _)) ((tS F) _ _).hom)) (C.id _)) (C.tensorHom (C.comp (G.map (rT B X Y D).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) f.symm) (cG (rO B Y) e.symm))) (C.id _)) ((tS G) _ _).hom)) (C.id _))))
    (C.comp (qt (cM C) _ _ _ _).hom (C.tensorHom (qt (cM C) _ _ _ _).hom (C.id _)))=
   C.comp
    (C.comp (C.tensorHom (C.comp (F.map (rT B X (B.tensorObj Y Z) (fun i=>!(N i))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B X) K.symm) (cG (rO B (B.tensorObj Y Z)) y.symm))) (C.id _)) ((tS F) _ _).hom)) (C.comp (G.map (rT B X (B.tensorObj Y Z) N).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B X) J.symm) (cG (rO B (B.tensorObj Y Z)) w.symm))) (C.id _)) ((tS G) _ _).hom))) (C.tensorHom (C.tensorHom (C.id _) (C.comp (F.map (rT B Y Z (fun j=>!(A j))).inv) (C.comp (homCast (C:=cS C) rfl (cG F.obj (cY B.tensorObj (cG (rO B Y) t.symm) (cG (rO B Z) s.symm))) (C.id _)) ((tS F) _ _).hom))) (C.tensorHom (C.id _) (C.comp (G.map (rT B Y Z A).inv) (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj (cG (rO B Y) q.symm) (cG (rO B Z) o.symm))) (C.id _)) ((tS G) _ _).hom)))))
    (C.comp (qt (cM C) _ _ _ _).hom (C.comp (C.tensorHom (C.id _) (qt (cM C) _ _ _ _).hom) (aI C (qo B C F G X a) (qo B C F G Y b) (qo B C F G Z c)).hom)):=by
   rw[←a7 (cM C),←cA C,←tC C,←tC C,
    ←tC C,cA C,
    ←cA C (C.tensorHom _ _) (C.tensorHom (aI C _ _ _).hom _),←tC C]
   apply cG (fun u=>C.comp u _);apply cY C.tensorHom
   ·have hf:=O F (fun i=>!(P i)) (fun d=>!(Q d)) ha
      (fun i=>!(nC (B.pi0Obj X) a.1 i)) (fun j=>!(nC (B.pi0Obj Y) b.1 j)) (fun k=>!(nC (B.pi0Obj Z) c.1 k))
      (fun i=>!(D i)) (fun j=>!(A j)) (fun i=>!(N i))
      E.symm L.symm l.symm h.symm W.symm y.symm
      (cG (rO B (B.tensorObj X Y)) E.symm)
      (cG (rO B Z) L.symm)
      (cG (rO B X) l.symm)
      (cG (rO B Y) h.symm)
      (cG (rO B X) K.symm)
      (cG (rO B (B.tensorObj Y Z)) y.symm)
      (cG (rO B Y) t.symm)
      (cG (rO B Z) s.symm)
      (cG (fun p=>F.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) (fun i=>!(p i)))) (funext l1))
      (cG (fun p=>F.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) (fun i=>!(p i)))) r)
    simpa only [cA C] using hf
   ·have he:=O G P Q l1
      (nC (B.pi0Obj X) a.1) (nC (B.pi0Obj Y) b.1) (nC (B.pi0Obj Z) c.1)
      D A N
      z.symm M.symm f.symm e.symm r.symm w.symm
      (cG (rO B (B.tensorObj X Y)) z.symm)
      (cG (rO B Z) M.symm)
      (cG (rO B X) f.symm)
      (cG (rO B Y) e.symm)
      (cG (rO B X) J.symm)
      (cG (rO B (B.tensorObj Y Z)) w.symm)
      (cG (rO B Y) q.symm)
      (cG (rO B Z) o.symm)
      (cG (fun p=>G.obj (rO B (B.tensorObj (B.tensorObj X Y) Z) p)) (funext l1))
      (cG (fun p=>G.obj (rO B (B.tensorObj X (B.tensorObj Y Z)) p)) r)
    simpa only [cA C] using he
  simpa only [cA C] using lc
 simpa only [cA C] using l3 _ l7 _ _
def z9 (B:cD) (C:sA)
  (F G:sF B.toSymMonCat C.toSymMonCat):
  sF B.toSymMonCat C.toSymMonCat where
 obj:=w0 B C F G
 map:=zf B C F G
 map_id:=pz B C F G
 map_comp:=pl B C F G
 unitIso:=wf B C F G
 tensorIso:=qr B C F G
 tensorIso_nat:=jz B C F G
 map_assoc:=pw B C F G
 map_leftUnitor:=ji B C F G
 map_rightUnitor:=j9 B C F G
 map_braiding:=p6 B C F G
def px (B:cD) (C:sA)
  {f d e c:sF B.toSymMonCat C.toSymMonCat}
  (h:SymMonNat f d) (g:SymMonNat e c):
  SymMonNat (z9 B C f e) (z9 B C d c) where
 app M:=zw C fun k:Fin (2^B.pi0Obj M) =>
  let D:=nC (B.pi0Obj M) k.1
  C.comp (C.inj (qo B C d c M) k)
   (C.comp (C.tensorHom (h.app (B.restrictObj M (fun i=>!(D i)))) (g.app (B.restrictObj M D))) (C.proj (qo B C f e M) k))
 naturality:=by
  intro M N W;apply k2 C (qo B C f e M) (qo B C d c N);intro a b;have t:C.comp (C.proj (qo B C d c N) b)
    (C.comp (zf B C d c W) (C.comp (zw C fun k:Fin (2^B.pi0Obj M) =>
       C.comp (C.inj (qo B C d c M) k) (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e M) k))) (C.inj (qo B C f e M) a)))=
    zw C fun q:Fin (2^B.pi0Mor W) =>
     C.comp (w6 B C d c W a b (nC (B.pi0Mor W) q.1))
      (C.tensorHom (h.app _) (g.app _)):=by
   rw[qf,qq C a]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id,
     ←C.comp_assoc (zf B C d c W),←C.comp_assoc (C.proj _ b),
     zm,qf]
   ·intro k hk;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne _ k a hk,C.comp_zero,C.comp_zero]
  have y:C.comp (C.proj (qo B C d c N) b)
    (C.comp (zw C fun k:Fin (2^B.pi0Obj N) =>
      C.comp (C.inj (qo B C d c N) k) (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e N) k))) (C.comp (zf B C f e W) (C.inj (qo B C f e M) a)))=
    zw C fun q:Fin (2^B.pi0Mor W) =>
     C.comp (C.tensorHom (h.app _) (g.app _))
      (w6 B C f e W a b (nC (B.pi0Mor W) q.1)):=by
   rw[←C.comp_assoc (C.proj _ b),qm,qq C b]
   ·rw[←C.comp_assoc (C.proj _ b),C.proj_inj_eq,C.id_comp,C.comp_assoc,
     zm,qm]
   ·intro k hk;rw[←C.comp_assoc,C.proj_inj_ne _ b k (Ne.symm hk),C.zero_comp]
  dsimp only[z9];rw[C.comp_assoc,t,C.comp_assoc,y];apply qh;intro q
  let Q:=nC (B.pi0Mor W) q.1
  by_cases hS:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1
  ·by_cases hT:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) b.1
   ·rw[zp B C d c W a b Q hS hT,zp B C f e W a b Q hS hT]
    have v:∀(PM:Fin (B.pi0Obj M)->Bool) (A:PM=nC (B.pi0Obj M) a.1)
      (PN:Fin (B.pi0Obj N)->Bool) (z:PN=nC (B.pi0Obj N) b.1)
      (f1:C.Hom (f.obj (B.restrictObj M (fun i=>!(PM i)))) (f.obj (B.restrictObj N (fun j=>!(PN j)))))
      (g1:C.Hom (d.obj (B.restrictObj M (fun i=>!(PM i)))) (d.obj (B.restrictObj N (fun j=>!(PN j)))))
      (f2:C.Hom (e.obj (B.restrictObj M PM)) (e.obj (B.restrictObj N PN)))
      (g2:C.Hom (c.obj (B.restrictObj M PM)) (c.obj (B.restrictObj N PN)))
      (H:C.comp g1 (h.app _)=C.comp (h.app _) f1)
      (E:C.comp g2 (g.app _)=C.comp (g.app _) f2),
      C.comp (homCast (C:=C.toSmallCat) (cG (qs B C d c M) A) (cG (qs B C d c N) z) (C.tensorHom g1 g2))
       (C.tensorHom (h.app _) (g.app _))=
      C.comp (C.tensorHom (h.app _) (g.app _))
       (homCast (C:=C.toSmallCat) (cG (qs B C f e M) A) (cG (qs B C f e N) z) (C.tensorHom f1 f2)):=by
     intro PM A PN z;subst A;subst z;intro f1 g1 f2 g2 H E;rw[q1,q1,←C.tensor_comp,←C.tensor_comp,H,E]
    exact v _ hS _ hT _ _ _ _ (h.naturality _) (g.naturality _)
   ·rw[qz B C d c W a b Q hT,qz B C f e W a b Q hT,
     C.zero_comp,C.comp_zero]
  ·rw[z1 B C d c W a b Q hS,z1 B C f e W a b Q hS,
    C.zero_comp,C.comp_zero]
 app_unit:=by
  dsimp only[z9,wf,q2,qg,ql,zn]
  have I:C.comp (zw C fun k:Fin (2^B.pi0Obj B.unitObj) =>
    C.comp (C.inj (qo B C d c B.unitObj) k)
     (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e B.unitObj) k)))
    (C.inj (qo B C f e B.unitObj) (y5 B))=
   C.comp (C.inj (qo B C d c B.unitObj) (y5 B)) (C.tensorHom (h.app _) (g.app _)):=by
   rw[qf,qq C (y5 B)]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro k hk;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne _ k (y5 B) hk,C.comp_zero,C.comp_zero]
  rw[←C.comp_assoc (zw C _),←C.comp_assoc (zw C _),I];simp only[C.comp_assoc];apply cG (C.comp (C.inj (qo B C d c B.unitObj) (y5 B)))
  rw[←C.comp_assoc (C.tensorHom (h.app _) (g.app _)),←C.tensor_comp,
   ←C.comp_assoc (h.app _),←h.naturality,C.comp_assoc,h.app_unit,
   ←C.comp_assoc (g.app _),←g.naturality,C.comp_assoc,g.app_unit]
 app_tensor:=by
  intro M N;apply ab C (qo B C f e M) (qo B C f e N);intro a b;dsimp only[z9];rw[C.comp_assoc,qp,←C.comp_assoc]
  let p:=(qa B M N).toFun (q5 a b)
  have t:C.comp (zw C fun k:Fin (2^B.pi0Obj (B.tensorObj M N)) =>
    C.comp (C.inj (qo B C d c (B.tensorObj M N)) k)
     (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e (B.tensorObj M N)) k)))
    (C.inj (qo B C f e (B.tensorObj M N)) p)=
   C.comp (C.inj (qo B C d c (B.tensorObj M N)) p)
    (C.tensorHom (h.app _) (g.app _)):=by
   rw[qf,qq C p]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro k hk;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne _ k p hk,C.comp_zero,C.comp_zero]
  rw[t,C.comp_assoc]
  have L:C.comp (zw C fun k:Fin (2^B.pi0Obj M) =>
    C.comp (C.inj (qo B C d c M) k)
     (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e M) k)))
    (C.inj (qo B C f e M) a)=
   C.comp (C.inj (qo B C d c M) a) (C.tensorHom (h.app _) (g.app _)):=by
   rw[qf,qq C a]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro k hk;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne _ k a hk,C.comp_zero,C.comp_zero]
  have K:C.comp (zw C fun k:Fin (2^B.pi0Obj N) =>
    C.comp (C.inj (qo B C d c N) k)
     (C.comp (C.tensorHom (h.app _) (g.app _)) (C.proj (qo B C f e N) k)))
    (C.inj (qo B C f e N) b)=
   C.comp (C.inj (qo B C d c N) b) (C.tensorHom (h.app _) (g.app _)):=by
   rw[qf,qq C b]
   ·rw[C.comp_assoc,C.comp_assoc,C.proj_inj_eq,C.comp_id]
   ·intro k hk;rw[C.comp_assoc,C.comp_assoc,C.proj_inj_ne _ k b hk,C.comp_zero,C.comp_zero]
  rw[C.comp_assoc (qr B C d c M N).hom,←C.tensor_comp,L,K,
   C.tensor_comp,←C.comp_assoc (qr B C d c M N).hom,
   qp,C.comp_assoc,C.comp_assoc]
  apply cG (C.comp (C.inj (qo B C d c (B.tensorObj M N)) p))
  rw[←C.comp_assoc (qn B C d c M N (q5 a b)).hom,
   qv B C f e M N a b,qv B C d c M N a b,
   ←C.comp_assoc (C.tensorHom (h.app _) (g.app _)),←C.tensor_comp,
   C.comp_assoc (C.tensorHom _ _),zc C.toSymMonCat,
   ←C.comp_assoc (C.tensorHom _ _),←C.tensor_comp]
  apply cG (fun u=>C.comp u _);have w:∀(o l s r Z:B.Obj) (h1:o=s) (h2:l=r)
    (F G:sF B.toSymMonCat C.toSymMonCat) (η:SymMonNat F G)
    (W:B.Hom (B.tensorObj s r) Z),
    C.comp (η.app _)
     (C.comp (F.map W) (C.comp (homCast (C:=C.toSmallCat) rfl (cG F.obj (cY B.tensorObj h1 h2)) (C.id _)) ((tS F) o l).hom))=
    C.comp
     (C.comp (G.map W) (C.comp (homCast (C:=C.toSmallCat) rfl (cG G.obj (cY B.tensorObj h1 h2)) (C.id _)) ((tS G) o l).hom))
     (C.tensorHom (η.app o) (η.app l)):=by
   intro o l s r Z h1 h2;subst h1;subst h2;intro F G η W
   rw[q1,q1,C.id_comp,C.id_comp,
    ←C.comp_assoc (η.app _),←η.naturality,C.comp_assoc,η.app_tensor,←C.comp_assoc]
  have t:splitColorCastL (B.pi0Obj_tensor M N) (nC (B.pi0Obj (B.tensorObj M N)) p.1)=nC (B.pi0Obj M) a.1:=(qd B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc a b))
  have y:splitColorCastR (B.pi0Obj_tensor M N) (nC (B.pi0Obj (B.tensorObj M N)) p.1)=nC (B.pi0Obj N) b.1:=(qe B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb a b))
  have O:splitColorCastL (B.pi0Obj_tensor M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) p.1 i))=(fun i=>!(nC (B.pi0Obj M) a.1 i)):=fE fun i=>cG (!·) (cF t i)
  have J:splitColorCastR (B.pi0Obj_tensor M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) p.1 i))=(fun j=>!(nC (B.pi0Obj N) b.1 j)):=fE fun j=>cG (!·) (cF y j)
  exact cY C.tensorHom
   (w _ _ _ _ _ (cG (B.restrictObj M) O.symm) (cG (B.restrictObj N) J.symm) f d h _)
   (w _ _ _ _ _ (cG (B.restrictObj M) t.symm) (cG (B.restrictObj N) y.symm) e c g _)
def kc (B:cD) (C:sA)
  {f d e c:sF B.toSymMonCat C.toSymMonCat}
  (b:sI f d) (a:sI e c):
  sI (z9 B C f e) (z9 B C d c) where
 hom:=px B C b.hom a.hom
 inv:=px B C b.inv a.inv
 hom_inv M:=by
  apply kk C (qo B C f e M);intro k₀;dsimp only[z9,px];rw[C.id_comp,C.comp_assoc,qf,qq C k₀]
  ·rw[qf,qq C k₀]
   ·simp only[C.comp_assoc]
    rw[←C.comp_assoc (C.proj _ k₀) (C.inj _ k₀),C.proj_inj_eq,C.id_comp,
     ←C.comp_assoc (C.tensorHom _ _),←C.tensor_comp,b.hom_inv,a.hom_inv,C.tensor_id,C.id_comp,
     C.proj_inj_eq,C.comp_id]
   ·intro k hk;simp only[C.comp_assoc];rw[C.proj_inj_ne _ k k₀ hk,C.comp_zero,C.comp_zero]
  ·intro k hk;rw[qf,qq C k₀]
   ·simp only[C.comp_assoc];rw[←C.comp_assoc (C.proj _ k) (C.inj _ k₀),C.proj_inj_ne _ k k₀ hk,C.zero_comp,C.comp_zero,C.comp_zero]
   ·intro j hj;simp only[C.comp_assoc];rw[C.proj_inj_ne _ j k₀ hj,C.comp_zero,C.comp_zero]
 inv_hom M:=by
  apply kk C (qo B C d c M);intro k₀;dsimp only[z9,px];rw[C.id_comp,C.comp_assoc,qf,qq C k₀]
  ·rw[qf,qq C k₀]
   ·simp only[C.comp_assoc]
    rw[←C.comp_assoc (C.proj _ k₀) (C.inj _ k₀),C.proj_inj_eq,C.id_comp,
     ←C.comp_assoc (C.tensorHom _ _),←C.tensor_comp,b.inv_hom,a.inv_hom,C.tensor_id,C.id_comp,
     C.proj_inj_eq,C.comp_id]
   ·intro k hk;simp only[C.comp_assoc];rw[C.proj_inj_ne _ k k₀ hk,C.comp_zero,C.comp_zero]
  ·intro k hk;rw[qf,qq C k₀]
   ·simp only[C.comp_assoc];rw[←C.comp_assoc (C.proj _ k) (C.inj _ k₀),C.proj_inj_ne _ k k₀ hk,C.zero_comp,C.comp_zero,C.comp_zero]
   ·intro j hj;simp only[C.comp_assoc];rw[C.proj_inj_ne _ j k₀ hj,C.comp_zero,C.comp_zero]
def wd (n:Nat):zt (2^n) (2^n) where
 toFun k:=wo (fun i=>!(nC n k.1 i))
 invFun k:=wo (fun i=>!(nC n k.1 i))
 left_inv k:=by
  have h:(fun i=>!(nC n (wo (fun j=>!(nC n k.1 j))).1 i))=nC n k.1:=by funext i;rw[q0];exact Bool.not_not _
  rw[h,q7]
 right_inv k:=by
  have h:(fun i=>!(nC n (wo (fun j=>!(nC n k.1 j))).1 i))=nC n k.1:=by funext i;rw[q0];exact Bool.not_not _
  rw[h,q7]
theorem z0 (n:Nat) (k:Fin (2^n)):
  nC n ((wd n).toFun k).1=(fun i=>!(nC n k.1 i)):=
 q0 _
theorem yj (n:Nat) (k:Fin (2^n)):
  (fun i=>!(nC n ((wd n).toFun k).1 i))=nC n k.1:=by
 funext i;rw[z0];exact Bool.not_not _
def jn (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)):
  sI (z9 B C F G) (z9 B C G F):=
 let r:∀ M,kI (cS C) (w0 B C F G M) (w0 B C G F M):=fun M =>
  ac C (wd (B.pi0Obj M)) (qo B C F G M) (qo B C G F M) fun k =>
   q2
    (cW C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) (G.obj (rO B M (nC (B.pi0Obj M) k.1))))
    (qj (cS C) (cY (cO C) (cG G.obj (cG (rO B M) (yj (B.pi0Obj M) k).symm)) (cG F.obj (cG (rO B M) (z0 (B.pi0Obj M) k).symm))))
 wr (z9 B C F G) (z9 B C G F) r
  (by
   intro M N W
   apply k2 C (qo B C F G M) (qo B C G F N)
   intro a b
   let y:=wd (B.pi0Obj M)
   let g:=wd (B.pi0Obj N)
   let O:=y.toFun a
   let l:=g.invFun b
   have H:g.toFun l=b:=g.right_inv b
   dsimp only[z9,r]
   rw[cA C,w5,←cA C (zf B C G F W),
    ←cA C (C.proj _ b),zm,qf]
   have hd:C.comp (C.proj (qo B C G F N) b)
     (C.comp (r N).hom
      (C.comp (zf B C F G W) (C.inj (qo B C F G M) a)))=
     zw C fun q:Fin (2^B.pi0Mor W) =>
      C.comp (homCast (C:=cS C) rfl (cG (qo B C G F N) H)
        (C.comp (homCast (C:=cS C) rfl
          (cY (cO C)
           (cG G.obj (cG (rO B N) (yj (B.pi0Obj N) l).symm))
           (cG F.obj (cG (rO B N) (z0 (B.pi0Obj N) l).symm)))
          (C.id _))
         (cW C _ _).hom))
       (w6 B C F G W a l (nC (B.pi0Mor W) q.1)):=by
    dsimp only[r,ac,q2,qj];rw[←cA C (C.proj _ b),qm,qq C l]
    ·rw[←cA C (C.proj _ b),yo C _ H.symm,
      ←cA C (homCast (C:=cS C) rfl (cG (qo B C G F N) H) (C.id _)),
      zs,cA C,zm,qm]
    ·intro k l3;rw[←cA C (C.proj _ b),pN C _ b (g.toFun k)]
     ·rw[zC C]
     ·intro hEq;apply l3
      have:=cG g.invFun hEq
      rw[g.left_inv] at this;exact this.symm
   rw[cA C,hd];rw[←kn C (wd (B.pi0Mor W))];apply qh;intro q
   let Q:=nC (B.pi0Mor W) q.1
   let E:=nC (B.pi0Mor W) ((wd (B.pi0Mor W)).toFun q).1
   have U:E=(fun c=>!(Q c)):=z0 (B.pi0Mor W) q;have hQnn:(fun c=>!(E c))=Q:=yj (B.pi0Mor W) q;have D:(fun i=>E (B.srcMap W i))=nC (B.pi0Obj M) O.1 ↔
     (fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1:=by
    constructor <;> intro h <;> funext i
    ·have:=cG (!·) (cF h i)
     rw[U,Bool.not_not,z0,Bool.not_not] at this;exact this
    ·rw[U,z0];exact cG (!·) (cF h i)
   have z:(fun j=>E (B.tgtMap W j))=nC (B.pi0Obj N) b.1 ↔
     (fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) l.1:=by
    constructor <;> intro h <;> funext j
    ·have:=cG (!·) (cF h j)
     rw[U,Bool.not_not] at this;rw[this,←H,z0,Bool.not_not]
    ·rw[U,←H,z0];exact cG (!·) (cF h j)
   by_cases hS:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1
   ·by_cases hT:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) l.1
    ·rw[zp B C G F W O b E (D.mpr hS) (z.mpr hT),
      zp B C F G W a l Q hS hT]
     dsimp only[q2,qj];have f:∀(Q':Fin (B.pi0Mor W)->Bool) (lq:Q'=(fun c=>!(Q c)))
       (PA:Fin (B.pi0Obj M)->Bool) (lv:PA=nC (B.pi0Obj M) a.1)
       (PA':Fin (B.pi0Obj M)->Bool) (l1:PA'=(fun i=>!(PA i)))
       (PB':Fin (B.pi0Obj N)->Bool) (l0:PB'=nC (B.pi0Obj N) l.1)
       (PB:Fin (B.pi0Obj N)->Bool) (lu:PB=(fun j=>!(PB' j)))
       (b0:Fin (2^B.pi0Obj N)) (l7:b0=b)
       (eS1:qs B C G F M (fun i=>Q' (B.srcMap W i))=qo B C G F M O)
       (eT1:qs B C G F N (fun j=>Q' (B.tgtMap W j))=qo B C G F N b)
       (eS2:qs B C F G M (fun i=>Q (B.srcMap W i))=qo B C F G M a)
       (eT2:qs B C F G N (fun j=>Q (B.tgtMap W j))=qo B C F G N l)
       (e1:cO C (G.obj (rO B M (nC (B.pi0Obj M) a.1)))
         (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i))))=qo B C G F M O)
       (e2:cO C (G.obj (rO B N (nC (B.pi0Obj N) l.1)))
         (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) l.1 j))))=qo B C G F N b0),
       C.comp
        (homCast (C:=cS C) eS1 eT1
         (C.tensorHom (G.map (B.restrictMor W (fun c=>!(Q' c)))) (F.map (B.restrictMor W Q'))))
        (C.comp (homCast (C:=cS C) rfl e1 (C.id _)) (cW C _ _).hom)=
       C.comp
        (homCast (C:=cS C) rfl (cG (qo B C G F N) l7)
         (C.comp (homCast (C:=cS C) rfl e2 (C.id _)) (cW C _ _).hom))
        (homCast (C:=cS C) eS2 eT2
         (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W Q)))):=by
      intro Q' lq PA lv PA' l1 PB' l0 PB lu b0 l7;subst lq;subst lv;subst l1;subst l0;subst lu;subst l7;intro eS1 eT1 eS2 eT2 e1 e2;have l5:(fun c=>!(!(Q c)))=Q:=fE fun c=>Bool.not_not _;have lb:∀(P1:Fin (B.pi0Mor W)->Bool) (lg:P1=Q)
        (U1 U2 V1 V2:C.Obj)
        (ln:U1=F.obj (rO B M (fun i=>!(Q (B.srcMap W i)))))
        (lm:U2=G.obj (rO B M (fun i=>Q (B.srcMap W i))))
        (ll:V1=F.obj (rO B N (fun j=>!(Q (B.tgtMap W j)))))
        (lk:V2=G.obj (rO B N (fun j=>Q (B.tgtMap W j))))
        (X1 Y1:C.Obj) (l9:cO C U2 U1=X1) (l8:cO C V2 V1=Y1)
        (eS1':cO C (G.obj (rO B M (fun i=>P1 (B.srcMap W i))))
          (F.obj (rO B M (fun i=>!(Q (B.srcMap W i)))))=X1)
        (eT1':cO C (G.obj (rO B N (fun j=>P1 (B.tgtMap W j))))
          (F.obj (rO B N (fun j=>!(Q (B.tgtMap W j)))))=Y1)
        (eS2':cO C (F.obj (rO B M (fun i=>!(Q (B.srcMap W i)))))
          (G.obj (rO B M (fun i=>Q (B.srcMap W i))))=cO C U1 U2)
        (eT2':cO C (F.obj (rO B N (fun j=>!(Q (B.tgtMap W j)))))
          (G.obj (rO B N (fun j=>Q (B.tgtMap W j))))=cO C V1 V2),
        C.comp
         (homCast (C:=cS C) eS1' eT1'
          (C.tensorHom (G.map (B.restrictMor W P1)) (F.map (B.restrictMor W (fun c=>!(Q c))))))
         (C.comp (homCast (C:=cS C) rfl l9 (C.id (cO C U2 U1))) (cW C U1 U2).hom)=
        C.comp
         (homCast (C:=cS C) rfl rfl
          (C.comp (homCast (C:=cS C) rfl l8 (C.id (cO C V2 V1))) (cW C V1 V2).hom))
         (homCast (C:=cS C) eS2' eT2'
          (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W Q)))):=by
       intro P1 lg U1 U2 V1 V2 ln lm ll lk X1 Y1 l9 l8;subst lg;subst l9;subst l8;subst ln;subst lm;subst ll;subst lk;intro eS1' eT1' eS2' eT2';simp only[q1,iC C,cV C]
      exact lb (fun c=>!(!(Q c))) l5 _ _ _ _
       (cG (fun p=>F.obj (rO B M (fun i=>!(p i)))) hS.symm)
       (cG (fun p=>G.obj (rO B M p)) hS.symm)
       (cG (fun p=>F.obj (rO B N (fun j=>!(p j)))) hT.symm)
       (cG (fun p=>G.obj (rO B N p)) hT.symm)
       (qo B C G F M O) (qo B C G F N b0) e1 e2 eS1 eT1 eS2 eT2
     exact f E U _ rfl _ (z0 (B.pi0Obj M) a) _ rfl
      (nC (B.pi0Obj N) b.1) (by rw[←H];exact z0 (B.pi0Obj N) l)
      (g.toFun l) H _ _ _ _ _ _
    ·rw[qz B C G F W O b E (fun h=>hT (z.mp h)),
      qz B C F G W a l Q hT,zC C,cZ C]
   ·rw[z1 B C G F W O b E (fun h=>hS (D.mp h)),
     z1 B C F G W a l Q hS,zC C,cZ C])
  (by
   dsimp only[z9,wf,r,q2,qg,ql,zn,qj]
   let o:=y5 B
   have lz:(wd (B.pi0Obj B.unitObj)).toFun o=o:=v4 B _
   rw[←cA C (ac C _ _ _ _).hom,←cA C (ac C _ _ _ _).hom,
    w5]
   simp only[cA C];have f:∀(u1:Fin (2^B.pi0Obj B.unitObj)) (lf:u1=o)
     (e:cO C (G.obj (rO B B.unitObj (nC (B.pi0Obj B.unitObj) o.1)))
        (F.obj (rO B B.unitObj (fun i=>!(nC (B.pi0Obj B.unitObj) o.1 i))))=
       qo B C G F B.unitObj u1),
     C.comp (C.inj (qo B C G F B.unitObj) u1)
      (C.comp (homCast (C:=cS C) rfl e (C.id _))
       (C.comp (cW C _ _).hom
        (C.comp (C.tensorHom
          (C.comp (F.map (rU B (fun i=>!(nC (B.pi0Obj B.unitObj) o.1 i))).inv) (uS F).hom)
          (C.comp (G.map (rU B (nC (B.pi0Obj B.unitObj) o.1)).inv) (uS G).hom))
         (lU C (cU C)).inv)))=
     C.comp (C.inj (qo B C G F B.unitObj) o)
      (C.comp (C.tensorHom
        (C.comp (G.map (rU B (fun i=>!(nC (B.pi0Obj B.unitObj) o.1 i))).inv) (uS G).hom)
        (C.comp (F.map (rU B (nC (B.pi0Obj B.unitObj) o.1)).inv) (uS F).hom))
       (lU C (cU C)).inv):=by
    intro u1 lf;subst lf;intro e;apply cG (C.comp (C.inj (qo B C G F B.unitObj) o));have hc:(fun i=>!(nC (B.pi0Obj B.unitObj) o.1 i))=nC (B.pi0Obj B.unitObj) o.1:=fE fun i=>eQ (B.pi0Obj_unit ▸ i)
    have l6:∀(P1 P2:Fin (B.pi0Obj B.unitObj)->Bool) (l4:P1=P2)
      (e':cO C (G.obj (rO B B.unitObj P2)) (F.obj (rO B B.unitObj P1))=
         cO C (G.obj (rO B B.unitObj P1)) (F.obj (rO B B.unitObj P2))),
      C.comp (homCast (C:=cS C) rfl e' (C.id _))
       (C.comp (cW C _ _).hom
        (C.comp (C.tensorHom
          (C.comp (F.map (rU B P1).inv) (uS F).hom)
          (C.comp (G.map (rU B P2).inv) (uS G).hom))
         (lU C (cU C)).inv))=
      C.comp (C.tensorHom
        (C.comp (G.map (rU B P1).inv) (uS G).hom)
        (C.comp (F.map (rU B P2).inv) (uS F).hom))
       (lU C (cU C)).inv:=by
     intro P1 P2 l4;subst l4;intro e'
     rw[q1,iC C,←cA C (cW C _ _).hom,cV C,
      cA C,y9 (cM C),iC C]
    exact l6 _ _ hc e
   exact f _ lz _)
  (by
   intro M N;apply ab C (qo B C F G M) (qo B C F G N);intro a b;dsimp only[z9,r]
   let y:=wd (B.pi0Obj M)
   let g:=wd (B.pi0Obj N)
   let T:=wd (B.pi0Obj (B.tensorObj M N))
   let d:=(qa B M N).toFun (q5 a b)
   let s:=(qa B M N).toFun (q5 (y.toFun a) (g.toFun b))
   have l3:T.toFun d=s:=by
    have l4:nC (B.pi0Obj (B.tensorObj M N)) (T.toFun d).1=
      nC (B.pi0Obj (B.tensorObj M N)) s.1:=by
     apply (wm (pT B M N) _ _).mpr;constructor
     ·funext i;dsimp only[splitColorCastL,T,d,s];rw[z0];dsimp only;have h1:=cF (qd B M N (q5 a b)) i;have h2:=cF (qd B M N (q5 (y.toFun a) (g.toFun b))) i;dsimp only[splitColorCastL] at h1 h2;rw[h1,h2,qc,qc,z0]
     ·funext j;dsimp only[splitColorCastR,T,d,s];rw[z0];dsimp only;have h1:=cF (qe B M N (q5 a b)) j;have h2:=cF (qe B M N (q5 (y.toFun a) (g.toFun b))) j;dsimp only[splitColorCastR] at h1 h2;rw[h1,h2,qb,qb,z0]
    have:=cG wo l4
    rw[q7,q7] at this;exact this
   rw[cA C,qp,←cA C (ac C T _ _ _).hom,
    w5,cA C]
   rw[cA C (qr B C G F M N).hom,←tC C,
    w5,w5,tC C,
    ←cA C (qr B C G F M N).hom,qp,
    cA C,cA C,
    qv B C F G M N a b,
    ←cA C (qn B C G F M N (q5 (y.toFun a) (g.toFun b))).hom,
    qv B C G F M N (y.toFun a) (g.toFun b)]
   dsimp only[q2,qj];have f:∀(k:Fin (2^B.pi0Obj (B.tensorObj M N))) (lj:k=s)
     (PM:Fin (B.pi0Obj M)->Bool) (ls:PM=nC (B.pi0Obj M) a.1)
     (PN:Fin (B.pi0Obj N)->Bool) (lr:PN=nC (B.pi0Obj N) b.1)
     (P0:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (lw:P0=nC (B.pi0Obj (B.tensorObj M N)) d.1)
     (P1:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (R:P1=nC (B.pi0Obj (B.tensorObj M N)) s.1)
     (PM1:Fin (B.pi0Obj M)->Bool) (Z:PM1=(fun i=>!(PM i)))
     (PN1:Fin (B.pi0Obj N)->Bool) (V:PN1=(fun j=>!(PN j)))
     (L:splitColorCastL (pT B M N) P0=PM)
     (J:splitColorCastR (pT B M N) P0=PN)
     (w:splitColorCastL (pT B M N) (fun i=>!(P0 i))=(fun i=>!(PM i)))
     (u:splitColorCastR (pT B M N) (fun i=>!(P0 i))=(fun j=>!(PN j)))
     (S:splitColorCastL (pT B M N) P1=PM1)
     (P:splitColorCastR (pT B M N) P1=PN1)
     (K:splitColorCastL (pT B M N) (fun i=>!(P1 i))=(fun i=>!(PM1 i)))
     (I:splitColorCastR (pT B M N) (fun i=>!(P1 i))=(fun j=>!(PN1 j)))
     (eK:cO C (G.obj (rO B (B.tensorObj M N) P0))
        (F.obj (rO B (B.tensorObj M N) (fun i=>!(P0 i))))=
        qo B C G F (B.tensorObj M N) k)
     (eA:cO C (G.obj (rO B M PM)) (F.obj (rO B M (fun i=>!(PM i))))=
        cO C (G.obj (rO B M (fun i=>!(PM1 i)))) (F.obj (rO B M PM1)))
     (eB:cO C (G.obj (rO B N PN)) (F.obj (rO B N (fun j=>!(PN j))))=
        cO C (G.obj (rO B N (fun j=>!(PN1 j)))) (F.obj (rO B N PN1))),
     C.comp (C.inj (qo B C G F (B.tensorObj M N)) k)
      (C.comp (C.comp (homCast (C:=cS C) rfl eK (C.id _)) (cW C _ _).hom)
       (C.comp
        (C.tensorHom
         (C.comp (F.map (rT B M N (fun i=>!(P0 i))).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG F.obj (cY B.tensorObj (cG (rO B M) w.symm) (cG (rO B N) u.symm)))
            (C.id _))
           ((tS F) _ _).hom))
         (C.comp (G.map (rT B M N P0).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG G.obj (cY B.tensorObj (cG (rO B M) L.symm) (cG (rO B N) J.symm)))
            (C.id _))
           ((tS G) _ _).hom)))
        (qt (cM C) _ _ _ _).hom))=
     C.comp (C.inj (qo B C G F (B.tensorObj M N)) s)
      (C.comp
       (C.comp
        (C.tensorHom
         (C.comp (G.map (rT B M N (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) s.1 i))).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG G.obj (cY B.tensorObj
             (cG (rO B M) (by rw[←R];exact K.symm))
             (cG (rO B N) (by rw[←R];exact I.symm))))
            (C.id _))
           ((tS G) _ _).hom))
         (C.comp (F.map (rT B M N (nC (B.pi0Obj (B.tensorObj M N)) s.1)).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG F.obj (cY B.tensorObj
             (cG (rO B M) (by rw[←R];exact S.symm))
             (cG (rO B N) (by rw[←R];exact P.symm))))
            (C.id _))
           ((tS F) _ _).hom)))
        (qt (cM C) _ _ _ _).hom)
       (C.tensorHom
        (C.comp (homCast (C:=cS C) rfl eA (C.id _)) (cW C _ _).hom)
        (C.comp (homCast (C:=cS C) rfl eB (C.id _)) (cW C _ _).hom))):=by
    intro k lj PM ls PN lr P0 lw P1 R PM1 Z PN1 V;subst lj;subst ls;subst lr;subst lw;subst R;subst Z;subst V;intro L J w u S P K I eK eA eB;apply cG (C.comp (C.inj (qo B C G F (B.tensorObj M N)) s));have l5:∀(P0':Fin (B.pi0Obj (B.tensorObj M N))->Bool) (h0:P0'=nC (B.pi0Obj (B.tensorObj M N)) d.1)
      (PM':Fin (B.pi0Obj M)->Bool) (li:PM'=nC (B.pi0Obj M) a.1)
      (PN':Fin (B.pi0Obj N)->Bool) (lh:PN'=nC (B.pi0Obj N) b.1)
      (lx:splitColorCastL (pT B M N) P0'=PM')
      (lp:splitColorCastR (pT B M N) P0'=PN')
      (eK':cO C (G.obj (rO B (B.tensorObj M N) (nC (B.pi0Obj (B.tensorObj M N)) d.1)))
         (F.obj (rO B (B.tensorObj M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i))))=
         cO C (G.obj (rO B (B.tensorObj M N) P0'))
         (F.obj (rO B (B.tensorObj M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i)))))
      (eA':cO C (G.obj (rO B M (nC (B.pi0Obj M) a.1)))
         (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i))))=
         cO C (G.obj (rO B M PM'))
         (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i)))))
      (eB':cO C (G.obj (rO B N (nC (B.pi0Obj N) b.1)))
         (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) b.1 j))))=
         cO C (G.obj (rO B N PN'))
         (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) b.1 j))))),
      C.comp (C.comp (homCast (C:=cS C) rfl eK' (C.id _)) (cW C _ _).hom)
       (C.comp
        (C.tensorHom
         (C.comp (F.map (rT B M N (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i))).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG F.obj (cY B.tensorObj (cG (rO B M) w.symm) (cG (rO B N) u.symm)))
            (C.id _))
           ((tS F) _ _).hom))
         (C.comp (G.map (rT B M N (nC (B.pi0Obj (B.tensorObj M N)) d.1)).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG G.obj (cY B.tensorObj (cG (rO B M) L.symm) (cG (rO B N) J.symm)))
            (C.id _))
           ((tS G) _ _).hom)))
        (qt (cM C) _ _ _ _).hom)=
      C.comp
       (C.comp
        (C.tensorHom
         (C.comp (G.map (rT B M N P0').inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG G.obj (cY B.tensorObj (cG (rO B M) lx.symm) (cG (rO B N) lp.symm)))
            (C.id _))
           ((tS G) _ _).hom))
         (C.comp (F.map (rT B M N (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i))).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG F.obj (cY B.tensorObj (cG (rO B M) w.symm) (cG (rO B N) u.symm)))
            (C.id _))
           ((tS F) _ _).hom)))
        (qt (cM C) _ _ _ _).hom)
       (C.tensorHom
        (C.comp (homCast (C:=cS C) rfl eA' (C.id _)) (cW C _ _).hom)
        (C.comp (homCast (C:=cS C) rfl eB' (C.id _)) (cW C _ _).hom)):=by
     intro P0' h0 PM' li PN' lh;subst h0;subst li;subst lh;intro lx lp eK' eA' eB'
     rw[q1,q1,q1,iC C,iC C,iC C,
      ←cA C (cW C _ _).hom,cV C,cA C,cA C]
     apply cG (C.comp (C.tensorHom _ _));have ha:∀(A B X Y:C.Obj),
       C.comp (cW C (cO C A X) (cO C B Y)).hom (qt (cM C) A B X Y).hom=
       C.comp (qt (cM C) B A Y X).hom (C.tensorHom (cW C A B).hom (cW C X Y).hom):=by
      intro A B X Y;apply q6 (qt (cM C) B Y A X)
      rw[←cA C,←yn (cM C),
       cA C,wj (cM C),cI C,
       ←cA C (qt (cM C) B Y A X).hom,wj (cM C),iC C]
     exact ha _ _ _ _
    have l2:nC (B.pi0Obj (B.tensorObj M N)) s.1=(fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i)):=by rw[←l3,z0]
    have lc:∀(P1':Fin (B.pi0Obj (B.tensorObj M N))->Bool) (ly:P1'=(fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i)))
      (ld:splitColorCastL (pT B M N) P1'=(fun i=>!(nC (B.pi0Obj M) a.1 i)))
      (la:splitColorCastR (pT B M N) P1'=(fun j=>!(nC (B.pi0Obj N) b.1 j)))
      (v:splitColorCastL (pT B M N) (fun i=>!(P1' i))=(fun i=>!(!(nC (B.pi0Obj M) a.1 i))))
      (t:splitColorCastR (pT B M N) (fun i=>!(P1' i))=(fun j=>!(!(nC (B.pi0Obj N) b.1 j))))
      (eK'':cO C (G.obj (rO B (B.tensorObj M N) (nC (B.pi0Obj (B.tensorObj M N)) d.1)))
        (F.obj (rO B (B.tensorObj M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i))))=
        cO C (G.obj (rO B (B.tensorObj M N) (fun i=>!(P1' i)))) (F.obj (rO B (B.tensorObj M N) P1'))),
      C.comp (homCast (C:=cS C) rfl eK'' (C.id _))
       (C.comp (cW C _ _).hom
        (C.comp
         (C.tensorHom
          (C.comp (F.map (rT B M N (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i))).inv)
           (C.comp (homCast (C:=cS C) rfl
             (cG F.obj (cY B.tensorObj (cG (rO B M) w.symm) (cG (rO B N) u.symm)))
             (C.id _))
            ((tS F) _ _).hom))
          (C.comp (G.map (rT B M N (nC (B.pi0Obj (B.tensorObj M N)) d.1)).inv)
           (C.comp (homCast (C:=cS C) rfl
             (cG G.obj (cY B.tensorObj (cG (rO B M) L.symm) (cG (rO B N) J.symm)))
             (C.id _))
            ((tS G) _ _).hom)))
         (qt (cM C) _ _ _ _).hom))=
      C.comp
       (C.comp
        (C.tensorHom
         (C.comp (G.map (rT B M N (fun i=>!(P1' i))).inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG G.obj (cY B.tensorObj (cG (rO B M) v.symm) (cG (rO B N) t.symm)))
            (C.id _))
           ((tS G) _ _).hom))
         (C.comp (F.map (rT B M N P1').inv)
          (C.comp (homCast (C:=cS C) rfl
            (cG F.obj (cY B.tensorObj (cG (rO B M) ld.symm) (cG (rO B N) la.symm)))
            (C.id _))
           ((tS F) _ _).hom)))
        (qt (cM C) _ _ _ _).hom)
       (C.tensorHom
        (C.comp (homCast (C:=cS C) rfl eA (C.id _)) (cW C _ _).hom)
        (C.comp (homCast (C:=cS C) rfl eB (C.id _)) (cW C _ _).hom)):=by
     intro P1' ly;subst ly;intro _ _ v t eK'';rw[←cA C (homCast (C:=cS C) rfl eK'' (C.id _))];exact l5 (fun i=>!(!(nC (B.pi0Obj (B.tensorObj M N)) d.1 i)))
      (fE fun _=>Bool.not_not _)
      (fun i=>!(!(nC (B.pi0Obj M) a.1 i)))
      (fE fun i=>Bool.not_not _)
      (fun j=>!(!(nC (B.pi0Obj N) b.1 j)))
      (fE fun j=>Bool.not_not _)
      v t eK'' eA eB
    rw[cA C];exact lc _ l2 S P K I eK
   have L:=(qd B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc a b));have J:=(qe B M N (q5 a b)).trans (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb a b));have S:=(qd B M N (q5 (y.toFun a) (g.toFun b))).trans (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc (y.toFun a) (g.toFun b)));have P:=(qe B M N (q5 (y.toFun a) (g.toFun b))).trans (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb (y.toFun a) (g.toFun b)));exact f (T.toFun d) l3 _ rfl _ rfl _ rfl _ rfl
    _ (z0 (B.pi0Obj M) a) _ (z0 (B.pi0Obj N) b)
    L J
    (fE fun i=>cG (!·) (cF L i))
    (fE fun j=>cG (!·) (cF J j))
    S P
    (fE fun i=>cG (!·) (cF S i))
    (fE fun j=>cG (!·) (cF P j)) _ _ _)
def yp:∀(n:Nat) (P:Fin n->Bool),
  Option { i:Fin n // P i=false }
 |0,_=>none
 |n+1,P =>
  match h0 : P ⟨0,Nat.zero_lt_succ n⟩ with
  |false=>some ⟨⟨0,Nat.zero_lt_succ n⟩,h0⟩
  |true =>
   match yp n (fun i=>P ⟨i.1+1,Nat.succ_lt_succ i.2⟩) with
   |some ⟨i,hi⟩=>some ⟨⟨i.1+1,Nat.succ_lt_succ i.2⟩,hi⟩
   |none=>none
theorem ys:∀(n:Nat) (P:Fin n->Bool),
  yp n P=none->P=(fun _=>true)
 |0,P,_=>fE fun i=>eQ i
 |n+1,P,h=>by
  funext i
  match h0 : P ⟨0,Nat.zero_lt_succ n⟩ with
  |false =>
   have:yp (n+1) P=some ⟨⟨0,Nat.zero_lt_succ n⟩,h0⟩:=by
    dsimp only[yp];split
    ·rfl
    ·rename_i ht;rw[h0] at ht;cases ht
   rw[this] at h;cases h
  |true =>
   have h1:yp (n+1) P=
     match yp n (fun j=>P ⟨j.1+1,Nat.succ_lt_succ j.2⟩) with
     |some x=>some ⟨⟨x.1.1+1,Nat.succ_lt_succ x.1.2⟩,x.2⟩
     |none=>none:=by
    dsimp only[yp];split
    ·rename_i hf';rw[h0] at hf';cases hf'
    ·cases yp n (fun j=>P ⟨j.1+1,Nat.succ_lt_succ j.2⟩) <;> rfl
   rw[h1] at h
   cases hf : yp n (fun j=>P ⟨j.1+1,Nat.succ_lt_succ j.2⟩) with
   |some x=>rw[hf] at h;cases h
   |none =>
    have ih:=ys n (fun j=>P ⟨j.1+1,Nat.succ_lt_succ j.2⟩) hf
    cases i with
    |mk v hv =>
     cases v with
     |zero=>exact h0
     |succ m=>exact cF ih ⟨m,Nat.lt_of_succ_lt_succ hv⟩
theorem wl (B:cD) (M:B.Obj):
  B.pi0Obj (rO B M (fun _=>false))=0:=by
 cases h : B.pi0Obj (rO B M (fun _=>false)) with
 |zero=>rfl
 |succ k =>
  have a:=B.restrictInc_mem M (fun _=>false) ⟨0,h ▸ Nat.zero_lt_succ k⟩
  cases a
theorem u6 (B:cD) {M N:B.Obj} (W:B.Hom M N):
  B.pi0Mor (B.restrictMor W (fun _=>false))=0:=by
 cases h : B.pi0Mor (B.restrictMor W (fun _=>false)) with
 |zero=>rfl
 |succ k =>
  have a:=B.restrictMorInc_mem W (fun _=>false) ⟨0,h ▸ Nat.zero_lt_succ k⟩
  cases a
theorem zq (C:sA) {X Y:C.Obj}
  (e:kI (cS C) X C.zeroObj) (f:C.Hom X Y):f=C.zeroHom X Y:=by
 rw[←cI C f,←e.hom_inv,←cA C];have a:C.id C.zeroObj=C.zeroHom C.zeroObj C.zeroObj:=(z5 C eQ).symm;have h0:C.comp f e.inv=C.zeroHom C.zeroObj Y:=by rw[←cI C (C.comp f e.inv),a,cZ C]
 rw[h0,zC C]
def y8 (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)) (M:B.Obj)
  (k:Fin (2^B.pi0Obj M)) (e:k≠wo (fun _:Fin (B.pi0Obj M)=>true)):
  kI (cS C) (qo B C (qu B C) F M k) C.zeroObj:=by
 let P:=nC (B.pi0Obj M) k.1
 have d:P≠(fun _=>true):=by
  intro hEq;apply e
  have:k=wo P:=(q7 k).symm
  rw[this,hEq]
 cases hf : yp (B.pi0Obj M) P with
 |none=>exact absurd (ys _ P hf) d
 |some x =>
  have b:B.pi0Obj (rO B M (fun i=>!(P i)))≠0:=by
   have hi:(!(P x.1))=true:=by rw[x.2];rfl
   have c:=B.restrictPre M (fun i=>!(P i)) x.1 hi;intro h0;exact eQ (h0 ▸ c)
  have a:qy B C (rO B M (fun i=>!(P i)))=C.zeroObj:=wa B C _ b
  exact q2
   (qj (cS C) (cG (fun u=>cO C u _) a))
   (v8 C _)
def k6 (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (z9 B C (qu B C) F) F:=
 let e:∀ M,Fin (2^B.pi0Obj M):=fun M=>wo (fun _:Fin (B.pi0Obj M)=>true)
 let w:∀ M,nC (B.pi0Obj M) (e M).1=(fun _=>true):=fun M=>q0 _
 let l4:∀ M,(fun i=>!(nC (B.pi0Obj M) (e M).1 i))=(fun _=>false):=fun M=>fE fun i=>by rw[w M];rfl
 let J:∀ M,qy B C (rO B M (fun i=>!(nC (B.pi0Obj M) (e M).1 i)))=(cU C):=fun M=>q4 B C _ (by rw[l4 M];exact wl B M)
 let d:∀ M,kI (cS C) (qo B C (qu B C) F M (e M)) (F.obj M):=fun M =>
  q2
   (qj (cS C) (cY (cO C) (J M) (cG F.obj (cG (rO B M) (w M)))))
   (q2 (lU C (F.obj (rO B M (fun _=>true)))) (zn F (rZ B M)))
 let D:∀ M,kI (cS C) (w0 B C (qu B C) F M) (F.obj M):=fun M =>
  { hom:=C.comp (d M).hom (C.proj (qo B C (qu B C) F M) (e M))
    inv:=C.comp (C.inj (qo B C (qu B C) F M) (e M)) (d M).inv
    hom_inv:=by
      apply kk C (qo B C (qu B C) F M);intro k
      by_cases l2:k=e M
      ·subst l2;rw[iC C,cA C,cA C (d M).hom,pE C,cI C,cA C,(d M).hom_inv,cI C]
      ·have I:=y8 B C F M k l2;rw[zq C I (C.comp _ _),zq C I (C.comp _ _)]
    inv_hom:=by
      rw[cA C,←cA C (C.proj _ (e M)),pE C,iC C,(d M).inv_hom] }
 wr (z9 B C (qu B C) F) F D
  (by
   intro M N W;apply kk C (qo B C (qu B C) F M);intro a
   by_cases ha:a=e M
   ·subst ha;dsimp only[z9,D]
    rw[cA C (F.map W),cA C (d M).hom,pE C,cI C,
     cA C (C.comp (d N).hom _),cA C (d N).hom,
     zm,qm]
    let l8:Fin (2^B.pi0Mor W):=wo (fun _:Fin (B.pi0Mor W)=>true)
    rw[qq C l8]
    ·have ln:nC (B.pi0Mor W) l8.1=(fun _=>true):=q0 _
     have lf:(fun i=>nC (B.pi0Mor W) l8.1 (B.srcMap W i))=nC (B.pi0Obj M) (e M).1:=by rw[ln,w M]
     have ld:(fun j=>nC (B.pi0Mor W) l8.1 (B.tgtMap W j))=nC (B.pi0Obj N) (e N).1:=by rw[ln,w N]
     rw[zp B C (qu B C) F W (e M) (e N) _ lf ld];dsimp only[d,q2,qj,zn];have o:∀(Q:Fin (B.pi0Mor W)->Bool) (lr:Q=(fun _=>true))
       (PM:Fin (B.pi0Obj M)->Bool) (R:PM=(fun _=>true))
       (PN:Fin (B.pi0Obj N)->Bool) (O:PN=(fun _=>true))
       (lc:qy B C (rO B M (fun i=>!(PM i)))=(cU C))
       (lb:qy B C (rO B N (fun j=>!(PN j)))=(cU C))
       (eS:qs B C (qu B C) F M (fun i=>Q (B.srcMap W i))=
          cO C (qy B C (rO B M (fun i=>!(PM i)))) (F.obj (rO B M PM)))
       (eT:qs B C (qu B C) F N (fun j=>Q (B.tgtMap W j))=
          cO C (qy B C (rO B N (fun j=>!(PN j)))) (F.obj (rO B N PN))),
       C.comp (F.map W)
        (C.comp (C.comp (F.map (rZ B M).hom) (lU C (F.obj (rO B M (fun _=>true)))).hom)
         (homCast (C:=cS C) rfl (cY (cO C) lc (cG F.obj (cG (rO B M) R))) (C.id _)))=
       C.comp
        (C.comp (C.comp (F.map (rZ B N).hom) (lU C (F.obj (rO B N (fun _=>true)))).hom)
         (homCast (C:=cS C) rfl (cY (cO C) lb (cG F.obj (cG (rO B N) O))) (C.id _)))
        (homCast (C:=cS C) eS eT
         (C.tensorHom (wu B C (B.restrictMor W (fun c=>!(Q c)))) (F.map (B.restrictMor W Q)))):=by
      intro Q lr PM R PN O;subst lr;subst R;subst O;intro lc lb eS eT;have h0W:B.pi0Mor (B.restrictMor W (fun _=>!(true)))=0:=u6 B W;have lg:wu B C (B.restrictMor W (fun _=>!(true)))=
        homCast (C:=cS C) lc.symm lb.symm (C.id (cU C)):=by
       dsimp only[wu]
       split
       ·rfl
       ·omega
      dsimp only[qu];rw[lg];have g:∀(U1 U2:C.Obj) (h1:U1=(cU C)) (h2:U2=(cU C)),
        C.comp (F.map W)
         (C.comp (C.comp (F.map (rZ B M).hom) (lU C _).hom)
          (homCast (C:=cS C) rfl (cY (cO C) h1 rfl) (C.id _)))=
        C.comp
         (C.comp (C.comp (F.map (rZ B N).hom) (lU C _).hom)
          (homCast (C:=cS C) rfl (cY (cO C) h2 rfl) (C.id _)))
         (C.tensorHom (homCast (C:=cS C) h1.symm h2.symm (C.id (cU C)))
          (F.map (B.restrictMor W (fun _=>true)))):=by
       intro U1 U2 h1 h2;subst h1;subst h2
       rw[q1,q1,q1,cI C,
        cA C (F.map (rZ B N).hom),cI C,
        cA C (F.map (rZ B N).hom),lN C,←cA C (F.map (rZ B N).hom),
        ←F.map_comp,B.restrictTrueIso_nat,F.map_comp,cA C]
      rw[q1];exact g _ _ lc lb
     exact o _ ln _ (w M) _ (w N) (J M) (J N) _ _
    ·intro q hq
     let Q:=nC (B.pi0Mor W) q.1
     have ly:Q≠(fun _=>true):=by
      intro hEq;apply hq
      have:q=wo Q:=(q7 q).symm
      rw[this,hEq]
     cases E : yp (B.pi0Mor W) Q with
     |none=>exact absurd (ys _ Q E) ly
     |some x =>
      have hpos:B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))≠0:=by
       have hi:(!(Q x.1))=true:=by rw[x.2];rfl
       have lv:=B.restrictMorPre W (fun c=>!(Q c)) x.1 hi;intro h0;exact eQ (h0 ▸ lv)
      have lg:wu B C (B.restrictMor W (fun c=>!(Q c)))=C.zeroHom _ _:=by
       dsimp only[wu]
       split
       ·omega
       ·rfl
      by_cases lf:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) (e M).1
      ·by_cases ld:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) (e N).1
       ·rw[zp B C (qu B C) F W (e M) (e N) Q lf ld];dsimp only[qu];rw[lg,C.tensor_zero_left];exact (cG (C.comp _) (jv C _ _)).trans (cZ C _)
       ·rw[qz B C (qu B C) F W (e M) (e N) Q ld,cZ C]
      ·rw[z1 B C (qu B C) F W (e M) (e N) Q lf,cZ C]
   ·have I:=y8 B C F M a ha
    exact (zq C I _).trans (zq C I _).symm)
  (by
   dsimp only[z9,wf,D,d,q2,qg,qj,ql,zn];have lq:y5 B=e B.unitObj:=(v4 B (e B.unitObj)).symm
   rw[cA C,←cA C (C.proj _ (e B.unitObj)),
    ←cA C (C.proj _ (e B.unitObj)),yo C _ lq.symm]
   have o:∀(u1:Fin (2^B.pi0Obj B.unitObj)) (lh:u1=e B.unitObj)
     (ll:qy B C (rO B B.unitObj (fun i=>!(nC (B.pi0Obj B.unitObj) (e B.unitObj).1 i)))=(cU C))
     (l6:nC (B.pi0Obj B.unitObj) (e B.unitObj).1=(fun _=>true)),
     C.comp (C.comp (F.map (rZ B B.unitObj).hom) (lU C (F.obj (rO B B.unitObj (fun _=>true)))).hom)
      (C.comp (homCast (C:=cS C) rfl (cY (cO C) ll (cG F.obj (cG (rO B B.unitObj) l6)))
        (C.id (qo B C (qu B C) F B.unitObj (e B.unitObj))))
       (C.comp (homCast (C:=cS C) rfl (cG (qo B C (qu B C) F B.unitObj) lh)
         (C.id (qo B C (qu B C) F B.unitObj u1)))
        (C.comp (C.tensorHom
          (C.comp ((qu B C).map (B.restrictUnitIso (fun i=>!(nC (B.pi0Obj B.unitObj) u1.1 i))).inv) (qu B C).unitIso.hom)
          (C.comp (F.map (B.restrictUnitIso (nC (B.pi0Obj B.unitObj) u1.1)).inv) (uS F).hom))
         (lU C (cU C)).inv)))=(uS F).hom:=by
    intro u1 lh;subst lh;intro ll l6;rw[q1,iC C];have he:∀(P:Fin (B.pi0Obj B.unitObj)->Bool) (li:P=(fun _=>true))
      (G:qy B C (rO B B.unitObj (fun i=>!(P i)))=(cU C)),
      C.comp (C.comp (F.map (rZ B B.unitObj).hom) (lU C _).hom)
       (C.comp (homCast (C:=cS C) rfl (cY (cO C) G (cG F.obj (cG (rO B B.unitObj) li))) (C.id _))
        (C.comp (C.tensorHom
          (C.comp ((qu B C).map (B.restrictUnitIso (fun i=>!(P i))).inv) (qu B C).unitIso.hom)
          (C.comp (F.map (B.restrictUnitIso P).inv) (uS F).hom))
         (lU C (cU C)).inv))=(uS F).hom:=by
     intro P li;subst li;intro G;have z:(qu B C).map (B.restrictUnitIso (fun _=>false)).inv=
       homCast (C:=cS C) (q4 B C B.unitObj B.pi0Obj_unit).symm G.symm (C.id (cU C)):=by
      have K:(qu B C).map (B.restrictUnitIso (fun _=>false)).hom=
        homCast (C:=cS C) G.symm (q4 B C B.unitObj B.pi0Obj_unit).symm (C.id (cU C)):=by
       dsimp only[qu,wu]
       split
       ·rfl
       ·have:=B.pi0Mor_restrictUnit (fun _=>false);omega
      have p:C.comp ((qu B C).map (B.restrictUnitIso (fun _=>false)).hom)
        ((qu B C).map (B.restrictUnitIso (fun _=>false)).inv)=C.id _:=by
       rw[←(qu B C).map_comp,(B.restrictUnitIso (fun _=>false)).inv_hom,(qu B C).map_id]
      rw[K] at p;have l:∀(U V:C.Obj) (v:U=(cU C)) (H:V=(cU C))
        (f:C.Hom V U) (E:C.comp (homCast (C:=cS C) v.symm H.symm (C.id (cU C))) f=C.id V),
        f=homCast (C:=cS C) H.symm v.symm (C.id (cU C)):=by
       intro U V v H;subst v;subst H;intro f E;rw[q1,iC C] at E;rw[q1];exact E
      exact l _ _ G (q4 B C B.unitObj B.pi0Obj_unit) _ p
     have lw:(qu B C).unitIso.hom=
       homCast (C:=cS C) rfl (q4 B C B.unitObj B.pi0Obj_unit).symm (C.id (cU C)):=by
      dsimp only[qu,ql,qj]
     have s:(qu B C).map (B.restrictUnitIso (fun i=>!((fun _=>true) i))).inv=
       homCast (C:=cS C) (q4 B C B.unitObj B.pi0Obj_unit).symm G.symm (C.id (cU C)):=z
     have hd:C.comp ((qu B C).map (B.restrictUnitIso (fun i=>!((fun _=>true) i))).inv) (qu B C).unitIso.hom=
       homCast (C:=cS C) rfl G.symm (C.id (cU C)):=by
      rw[s,lw]
      exact (u5 (C:=cS C) rfl
       (q4 B C B.unitObj B.pi0Obj_unit).symm G.symm
       (C.id (cU C)) (C.id (cU C))).trans (by rw[iC C])
     refine (cG (fun u=>C.comp _ (C.comp _ (C.comp (C.tensorHom u _) _))) hd).trans ?_;have g:∀(U:C.Obj) (v:U=(cU C)),
       C.comp (C.comp (F.map (rZ B B.unitObj).hom) (lU C _).hom)
        (C.comp (homCast (C:=cS C) rfl (cY (cO C) v rfl) (C.id _))
         (C.comp (C.tensorHom (homCast (C:=cS C) rfl v.symm (C.id (cU C)))
           (C.comp (F.map (B.restrictUnitIso (fun _=>true)).inv) (uS F).hom))
          (lU C (cU C)).inv))=(uS F).hom:=by
      intro U v;subst v
      rw[q1,q1,iC C,cA C (F.map (rZ B B.unitObj).hom),
       ←cA C (lU C _).hom,lN C,cA C,
       (lU C (cU C)).inv_hom,cI C,←cA C (F.map (rZ B B.unitObj).hom),
       ←F.map_comp,B.restrictTrue_unit,(B.restrictUnitIso (fun _=>true)).inv_hom,F.map_id,iC C]
     exact g _ G
    exact he _ l6 ll
   simp only[cA C];rw[←cA C (F.map (rZ B B.unitObj).hom)]
   exact o _ lq (J B.unitObj) (w B.unitObj))
  (by
   intro M N;apply ab C (qo B C (qu B C) F M) (qo B C (qu B C) F N);intro a b
   by_cases ha:a=e M
   ·by_cases hb:b=e N
    ·subst ha;subst hb
     dsimp only[z9,D];have l1:(qa B M N).toFun (q5 (e M) (e N))=e (B.tensorObj M N):=by
      have l6:nC (B.pi0Obj (B.tensorObj M N)) ((qa B M N).toFun (q5 (e M) (e N))).1=
        (fun _=>true):=by
       apply (wm (pT B M N) _ _).mpr;constructor
       ·rw[qd,qc,w M];rfl
       ·rw[qe,qb,w N];rfl
      have:=cG wo l6
      rw[q7] at this;exact this
     rw[cA C,qp,cA C,cA C,
      ←cA C (C.proj _ (e (B.tensorObj M N))),yo C _ l1.symm,
      qv]
     rw[←tC C,
      cA C (d M).hom,pE C,cI C,
      cA C (d N).hom,pE C,cI C]
     dsimp only[d,q2,qj,zn];have hP0:=w (B.tensorObj M N);have hP0n:=l4 (B.tensorObj M N);have o:∀(k:Fin (2^B.pi0Obj (B.tensorObj M N))) (l2:k=e (B.tensorObj M N))
       (PM:Fin (B.pi0Obj M)->Bool) (R:PM=(fun _=>true))
       (PN:Fin (B.pi0Obj N)->Bool) (O:PN=(fun _=>true))
       (PMN:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (l5:PMN=(fun _=>true))
       (Y:splitColorCastL (pT B M N) PMN=PM)
       (X:splitColorCastR (pT B M N) PMN=PN)
       (lp:splitColorCastL (pT B M N) (fun i=>!(PMN i))=(fun i=>!(PM i)))
       (lm:splitColorCastR (pT B M N) (fun i=>!(PMN i))=(fun j=>!(PN j)))
       (la:qy B C (rO B M (fun i=>!(PM i)))=(cU C))
       (l9:qy B C (rO B N (fun j=>!(PN j)))=(cU C))
       (PMN0:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (r:PMN0=(fun _=>true))
       (y:qy B C (rO B (B.tensorObj M N) (fun i=>!(PMN i)))=(cU C))
       (t:qy B C (rO B (B.tensorObj M N) (fun i=>!(PMN0 i)))=(cU C))
       (eK2:cO C (qy B C (rO B (B.tensorObj M N) (fun i=>!(PMN i))))
           (F.obj (rO B (B.tensorObj M N) PMN))=
          cO C (qy B C (rO B (B.tensorObj M N) (fun i=>!(PMN0 i))))
           (F.obj (rO B (B.tensorObj M N) PMN0))),
       C.comp
        (C.comp (C.comp (F.map (rZ B (B.tensorObj M N)).hom) (lU C _).hom)
         (homCast (C:=cS C) rfl
          (cY (cO C) t (cG F.obj (cG (rO B (B.tensorObj M N)) r)))
          (C.id (cO C (qy B C (rO B (B.tensorObj M N) (fun i=>!(PMN0 i))))
           (F.obj (rO B (B.tensorObj M N) PMN0))))))
        (C.comp (homCast (C:=cS C) rfl eK2 (C.id _))
         (C.comp
          (C.tensorHom
           (C.comp ((qu B C).map (B.restrictTensorIso M N (fun i=>!(PMN i))).inv)
            (C.comp (homCast (C:=cS C) rfl
              (cG (qu B C).obj (cY B.tensorObj (cG (rO B M) lp.symm) (cG (rO B N) lm.symm)))
              (C.id _))
             ((qu B C).tensorIso _ _).hom))
           (C.comp (F.map (B.restrictTensorIso M N PMN).inv)
            (C.comp (homCast (C:=cS C) rfl
              (cG F.obj (cY B.tensorObj (cG (rO B M) Y.symm) (cG (rO B N) X.symm)))
              (C.id _))
             ((tS F) _ _).hom)))
         (qt (cM C) _ _ _ _).hom))=
       C.comp ((tS F) M N).hom
        (C.tensorHom
         (C.comp (C.comp (F.map (rZ B M).hom) (lU C _).hom)
          (homCast (C:=cS C) rfl (cY (cO C) la (cG F.obj (cG (rO B M) R))) (C.id _)))
         (C.comp (C.comp (F.map (rZ B N).hom) (lU C _).hom)
          (homCast (C:=cS C) rfl (cY (cO C) l9 (cG F.obj (cG (rO B N) O))) (C.id _)))):=by
      intro k l2 PM R PN O PMN l5;subst l2;subst R;subst O;subst l5;intro Y X lp lm la l9 PMN0 r y t eK2;subst r;have lu:B.pi0Obj (rO B M (fun _=>false))=0:=wl B M;have ls:B.pi0Obj (rO B N (fun _=>false))=0:=wl B N;have h0MN:B.pi0Obj (B.restrictObj (B.tensorObj M N) (fun _=>false))=0:=wl B (B.tensorObj M N);have hh:B.pi0Obj (B.tensorObj (rO B M (fun _=>false)) (rO B N (fun _=>false)))=0:=by rw[pT B,lu,ls]
      have T:qy B C (B.tensorObj (rO B M (fun _=>false)) (rO B N (fun _=>false)))=(cU C):=q4 B C _ hh
      have z:(qu B C).map (B.restrictTensorIso M N (fun _=>false)).inv=
        homCast (C:=cS C) T.symm y.symm (C.id (cU C)):=by
       have K:(qu B C).map (B.restrictTensorIso M N (fun _=>false)).hom=
         homCast (C:=cS C) y.symm T.symm (C.id (cU C)):=by
        dsimp only[qu,wu]
        split
        ·rfl
        ·have:=B.pi0Mor_restrictTensor M N (fun _=>false);omega
       have p:C.comp ((qu B C).map (B.restrictTensorIso M N (fun _=>false)).hom)
         ((qu B C).map (B.restrictTensorIso M N (fun _=>false)).inv)=C.id _:=by
        rw[←(qu B C).map_comp,(B.restrictTensorIso M N (fun _=>false)).inv_hom,(qu B C).map_id]
       rw[K] at p;have l:∀(U V:C.Obj) (v:U=(cU C)) (H:V=(cU C))
         (f:C.Hom V U) (E:C.comp (homCast (C:=cS C) v.symm H.symm (C.id (cU C))) f=C.id V),
         f=homCast (C:=cS C) H.symm v.symm (C.id (cU C)):=by
        intro U V v H;subst v;subst H;intro f E;rw[q1,iC C] at E;rw[q1];exact E
       exact l _ _ y T _ p
      have s:(qu B C).map (B.restrictTensorIso M N (fun _=>!(true))).inv=
        homCast (C:=cS C) T.symm y.symm (C.id (cU C)):=z
      have h0M':B.pi0Obj (rO B M (fun _=>!(true)))=0:=lu;have h0N':B.pi0Obj (rO B N (fun _=>!(true)))=0:=ls;have l3:((qu B C).tensorIso (rO B M (fun _=>!(true))) (rO B N (fun _=>!(true)))).hom=
        homCast (C:=cS C) (cY (cO C) la.symm l9.symm) T.symm (lU C (cU C)).hom:=by
       dsimp only[qu,yy]
       split
       ·dsimp only[q2,qj];rw[vf,zs];rfl
       ·omega
       ·omega
      rw[s,l3];have g:∀(U1 U2 U3 U4:C.Obj) (h1:U1=(cU C)) (h2:U2=(cU C)) (h3:U3=(cU C)) (h4:U4=(cU C))
        (eK':cO C U3 (F.obj (rO B (B.tensorObj M N) (fun _=>true)))=
           cO C U3 (F.obj (rO B (B.tensorObj M N) (fun _=>true)))),
        C.comp
         (C.comp (C.comp (F.map (rZ B (B.tensorObj M N)).hom) (lU C _).hom)
          (homCast (C:=cS C) rfl (cY (cO C) h3 rfl) (C.id _)))
         (C.comp
          (C.tensorHom
           (C.comp (homCast (C:=cS C) h4.symm h3.symm (C.id (cU C)))
            (C.comp (C.id _) (homCast (C:=cS C) (cY (cO C) h1.symm h2.symm) h4.symm (lU C (cU C)).hom)))
           (C.comp (F.map (B.restrictTensorIso M N (fun _=>true)).inv)
            (C.comp (C.id _) ((tS F) _ _).hom)))
          (qt (cM C) U1 (F.obj (rO B M (fun _=>true))) U2 (F.obj (rO B N (fun _=>true)))).hom)=
        C.comp ((tS F) M N).hom
         (C.tensorHom
          (C.comp (C.comp (F.map (rZ B M).hom) (lU C _).hom)
           (homCast (C:=cS C) rfl (cY (cO C) h1 rfl) (C.id _)))
          (C.comp (C.comp (F.map (rZ B N).hom) (lU C _).hom)
           (homCast (C:=cS C) rfl (cY (cO C) h2 rfl) (C.id _)))):=by
       intro U1 U2 U3 U4 h1 h2 h3 h4;subst h1;subst h2;subst h3;subst h4;intro _
       rw[q1,q1,q1,q1,q1,
        cI C,cI C,cI C,iC C,iC C,iC C,
        cA C (F.map (rZ B (B.tensorObj M N)).hom)]
       have lx:C.comp (F.map (rZ B (B.tensorObj M N)).hom)
         (F.map (B.restrictTensorIso M N (fun _=>true)).inv)=
         F.map (B.tensorHom (rZ B M).hom (rZ B N).hom):=by
        rw[←B.restrictTrue_tensor M N,←F.map_comp];apply cG F.map;exact (bA B _ _ _).trans
         ((cG (B.comp _) (B.restrictTensorIso M N (fun _=>true)).inv_hom).trans (bJ B _))
       have Z:C.tensorHom (lU C (cU C)).hom (C.comp (F.map (B.restrictTensorIso M N (fun _=>true)).inv) ((tS F) _ _).hom)=
         C.comp (C.tensorHom (C.id (cU C)) (C.comp (F.map (B.restrictTensorIso M N (fun _=>true)).inv) ((tS F) _ _).hom))
          (C.tensorHom (lU C (cU C)).hom (C.id _)):=by
        rw[←tC C,iC C,cI C]
       rw[Z];have hg:C.comp
         (C.comp (C.tensorHom (C.id (cU C)) (C.comp (F.map (B.restrictTensorIso M N (fun _=>true)).inv) ((tS F) _ _).hom))
          (C.tensorHom (lU C (cU C)).hom (C.id _)))
         (qt (cM C) (cU C) (F.obj (rO B M (fun _=>true))) (cU C) (F.obj (rO B N (fun _=>true)))).hom=
        C.comp (C.tensorHom (C.id (cU C)) (C.comp (F.map (B.restrictTensorIso M N (fun _=>true)).inv) ((tS F) _ _).hom))
         (C.comp (C.tensorHom (lU C (cU C)).hom (C.id _))
          (qt (cM C) (cU C) (F.obj (rO B M (fun _=>true))) (cU C) (F.obj (rO B N (fun _=>true)))).hom):=
        cA C _ _ _
       rw[hg,←cA C (lU C _).hom,lN C,
        cA C (F.map (B.restrictTensorIso M N (fun _=>true)).inv),
        cA C (F.map (B.restrictTensorIso M N (fun _=>true)).inv),
        ←cA C (F.map (rZ B (B.tensorObj M N)).hom) (F.map (B.restrictTensorIso M N (fun _=>true)).inv),
        lx,cA C ((tS F) _ _).hom]
       refine (cA C _ _ _).symm.trans ?_;refine (cG (C.comp · _) (F.tensorIso_nat (rZ B M).hom (rZ B N).hom)).trans ?_;refine (cA C _ _ _).trans ?_;apply cG (C.comp ((tS F) M N).hom);have hc:C.comp (lU C (cO C (F.obj (rO B M (fun _=>true))) (F.obj (rO B N (fun _=>true))))).hom
         (C.comp (C.tensorHom (lU C (cU C)).hom (C.id _))
          (qt (cM C) (cU C) (F.obj (rO B M (fun _=>true))) (cU C) (F.obj (rO B N (fun _=>true)))).hom)=
         C.tensorHom (lU C (F.obj (rO B M (fun _=>true)))).hom
          (lU C (F.obj (rO B N (fun _=>true)))).hom:=by
        have lz:=wn (cM C) (F.obj (rO B M (fun _=>true))) (F.obj (rO B N (fun _=>true)))
        apply qi (qt (cM C) (cU C) (cU C)
         (F.obj (rO B M (fun _=>true))) (F.obj (rO B N (fun _=>true))))
        apply qi (qg (cM C) (ql (lU C (cU C))) (zg (cS C) _));dsimp only[qg,ql,zg]
        rw[cA C,cA C,cA C,←cA C (qt (cM C) (cU C) _ (cU C) _).hom,
         wj (cM C),iC C,
         ←tC C,(lU C (cU C)).inv_hom,cI C,tI C,cI C,cA C,lz]
       exact (cG (C.comp _) hc).trans (tC C _ _ _ _).symm
      rw[q1,iC C];have lk:homCast (C:=cS C) rfl
        (cG (qu B C).obj (cY B.tensorObj (cG (rO B M) lp.symm) (cG (rO B N) lm.symm)))
        (C.id ((qu B C).obj (B.tensorObj (rO B M (fun i=>!((fun _=>true) i))) (rO B N (fun j=>!((fun _=>true) j))))))=
        C.id _:=rfl
      have lj:homCast (C:=cS C) rfl
        (cG F.obj (cY B.tensorObj (cG (rO B M) Y.symm) (cG (rO B N) X.symm)))
        (C.id (F.obj (B.tensorObj (rO B M (fun _=>true)) (rO B N (fun _=>true)))))=
        C.id _:=rfl
      rw[lk,lj];exact g _ _ _ _ la l9 y T rfl
     have Y:=(qd B M N (q5 (e M) (e N))).trans (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc (e M) (e N)));have X:=(qe B M N (q5 (e M) (e N))).trans (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb (e M) (e N)))
     let S:=(qa B M N).toFun (q5 (e M) (e N))
     have r:nC (B.pi0Obj (B.tensorObj M N)) S.1=(fun _=>true):=by rw[show S=e (B.tensorObj M N) from l1];exact w (B.tensorObj M N)
     have t:qy B C (rO B (B.tensorObj M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) S.1 i)))=(cU C):=by rw[show S=e (B.tensorObj M N) from l1];exact J (B.tensorObj M N)
     have l0:=o S l1
       _ (w M) _ (w N) (nC (B.pi0Obj (B.tensorObj M N)) S.1) r
       Y X
       (fE fun i=>cG (!·) (cF Y i))
       (fE fun j=>cG (!·) (cF X j))
       (J M) (J N) (nC (B.pi0Obj (B.tensorObj M N)) (e (B.tensorObj M N)).1) (w (B.tensorObj M N)) t (J (B.tensorObj M N)) (cG (qo B C (qu B C) F (B.tensorObj M N)) l1)
     have L:∀ {A B0:C.Obj} (h:A=B0),
       @homCast (cS C) B0 A B0 B0 h.symm rfl (C.id B0)=
       @homCast (cS C) A A A B0 rfl h (C.id A):=by
      intro A B0 h;subst h;rfl
     simp only[cA C,qo,qs] at l0 ⊢
     try rw[L]
     exact l0
    ·have I:=y8 B C F N b hb;have l7:=q2 (qg (cM C) (zg (cS C) (qo B C (qu B C) F M a)) I) (uw C _);exact (zq C l7 _).trans (zq C l7 _).symm
   ·have I:=y8 B C F M a ha;have l7:=q2 (qg (cM C) I (zg (cS C) (qo B C (qu B C) F N b))) (v8 C _)
    exact (zq C l7 _).trans (zq C l7 _).symm)
def jk (B:cD) (C:sA)
  (F:sF (bZ B) (cM C)):
  sI (z9 B C F (qu B C)) F:=
 v2 (jn B C F (qu B C)) (k6 B C F)
def ut (C:sA) (U:C.Obj) {n:Nat} (X:Fin n->C.Obj):
  kI C.toSmallCat (C.tensorObj U (C.biproduct n X)) (C.biproduct n (fun k=>C.tensorObj U (X k))) where
 hom:=zw C fun k=>C.comp (C.inj (fun j=>C.tensorObj U (X j)) k) (C.tensorHom (C.id U) (C.proj X k))
 inv:=zw C fun k=>C.comp (C.tensorHom (C.id U) (C.inj X k)) (C.proj (fun j=>C.tensorObj U (X j)) k)
 hom_inv:=by
  apply ad C U X;intro a;rw[C.id_comp,C.comp_assoc,qf,qq C a]
  ·rw[qf,qq C a]
   ·simp only[C.comp_assoc]
    rw[←C.comp_assoc (C.proj _ a) (C.inj _ a),C.proj_inj_eq,C.id_comp,
     ←C.tensor_comp,C.id_comp,C.proj_inj_eq,C.tensor_id,C.comp_id]
   ·intro k hk;simp only[C.comp_assoc];rw[←C.tensor_comp,C.proj_inj_ne X k a hk,C.tensor_zero_right,C.comp_zero]
  ·intro k hk;rw[qf,qq C a]
   ·simp only[C.comp_assoc];rw[←C.comp_assoc (C.proj _ k) (C.inj _ a),C.proj_inj_ne _ k a hk,C.zero_comp,C.comp_zero]
   ·intro j hj;simp only[C.comp_assoc];rw[←C.tensor_comp,C.proj_inj_ne X j a hj,C.tensor_zero_right,C.comp_zero]
 inv_hom:=by
  apply kk C (fun j=>C.tensorObj U (X j));intro a;rw[C.id_comp,C.comp_assoc,qf,qq C a]
  ·rw[qf,qq C a]
   ·simp only[C.comp_assoc]
    rw[←C.comp_assoc (C.tensorHom (C.id U) (C.proj X a)),←C.tensor_comp,C.id_comp,
     C.proj_inj_eq,C.tensor_id,C.id_comp,C.proj_inj_eq,C.comp_id]
   ·intro k hk;simp only[C.comp_assoc];rw[C.proj_inj_ne _ k a hk,C.comp_zero]
  ·intro k hk;rw[qf,qq C a]
   ·simp only[C.comp_assoc]
    rw[←C.comp_assoc (C.tensorHom (C.id U) (C.proj X k)),←C.tensor_comp,
     C.proj_inj_ne X k a hk,C.tensor_zero_right,C.zero_comp,C.comp_zero]
   ·intro j hj;simp only[C.comp_assoc];rw[C.proj_inj_ne _ j a hj,C.comp_zero]
theorem kt (C:sA) (U V:C.Obj)
  {m n:Nat} (X:Fin m->C.Obj) (Y:Fin n->C.Obj) {Z:C.Obj}
  {f g:C.Hom (cO C (cO C U (C.biproduct m X)) (cO C V (C.biproduct n Y))) Z}
  (h:∀ a b, C.comp f (C.tensorHom (C.tensorHom (C.id U) (C.inj X a)) (C.tensorHom (C.id V) (C.inj Y b)))= C.comp g (C.tensorHom (C.tensorHom (C.id U) (C.inj X a)) (C.tensorHom (C.id V) (C.inj Y b)))):
  f=g:=by
 have h1:∀ k:C.Hom (cO C (cO C U (C.biproduct m X)) (cO C V (C.biproduct n Y))) Z,
   k=zw C fun a=>zw C fun b =>
    C.comp (C.comp k (C.tensorHom (C.tensorHom (C.id U) (C.inj X a)) (C.tensorHom (C.id V) (C.inj Y b))))
     (C.tensorHom (C.tensorHom (C.id U) (C.proj X a)) (C.tensorHom (C.id V) (C.proj Y b))):=by
  intro k
  have h0:k=C.comp k (C.tensorHom
    (C.tensorHom (C.id U) (zw C fun a=>C.comp (C.inj X a) (C.proj X a)))
    (C.tensorHom (C.id V) (zw C fun b=>C.comp (C.inj Y b) (C.proj Y b)))):=by
   rw[z5 C X,z5 C Y,tI C,tI C,tI C,cI C]
  refine h0.trans ?_;rw[zb,zb,zu,qm];apply qh;intro a;rw[zb,qm];apply qh;intro b;rw[cA C,←tC C,←tC C,←tC C,iC C,iC C]
 rw[h1 f,h1 g];apply qh;intro a;apply qh;intro b;rw[h a b]
def ag (C:SymMonCat):SymMonCat where
 Obj:=C.Obj × C.Obj
 Hom p q:=C.Hom p.1 q.1 × C.Hom p.2 q.2
 id p:=(C.id p.1,C.id p.2)
 comp g f:=(C.comp g.1 f.1,C.comp g.2 f.2)
 id_comp f:=Prod.ext (C.id_comp f.1) (C.id_comp f.2)
 comp_id f:=Prod.ext (C.comp_id f.1) (C.comp_id f.2)
 comp_assoc h g f:=Prod.ext (C.comp_assoc h.1 g.1 f.1) (C.comp_assoc h.2 g.2 f.2)
 tensorObj p q:=(C.tensorObj p.1 q.1,C.tensorObj p.2 q.2)
 tensorHom f g:=(C.tensorHom f.1 g.1,C.tensorHom f.2 g.2)
 unitObj:=(C.unitObj,C.unitObj)
 tensor_id p q:=Prod.ext (C.tensor_id p.1 q.1) (C.tensor_id p.2 q.2)
 tensor_comp d b c a:=Prod.ext (C.tensor_comp d.1 b.1 c.1 a.1) (C.tensor_comp d.2 b.2 c.2 a.2)
 assocIso p q r:=
  { hom:=((C.assocIso p.1 q.1 r.1).hom,(C.assocIso p.2 q.2 r.2).hom)
    inv:=((C.assocIso p.1 q.1 r.1).inv,(C.assocIso p.2 q.2 r.2).inv)
    hom_inv:=Prod.ext (C.assocIso p.1 q.1 r.1).hom_inv (C.assocIso p.2 q.2 r.2).hom_inv
    inv_hom:=Prod.ext (C.assocIso p.1 q.1 r.1).inv_hom (C.assocIso p.2 q.2 r.2).inv_hom }
 assoc_nat b a e:=Prod.ext (C.assoc_nat b.1 a.1 e.1) (C.assoc_nat b.2 a.2 e.2)
 leftUnitor p:=
  { hom:=((C.leftUnitor p.1).hom,(C.leftUnitor p.2).hom)
    inv:=((C.leftUnitor p.1).inv,(C.leftUnitor p.2).inv)
    hom_inv:=Prod.ext (C.leftUnitor p.1).hom_inv (C.leftUnitor p.2).hom_inv
    inv_hom:=Prod.ext (C.leftUnitor p.1).inv_hom (C.leftUnitor p.2).inv_hom }
 leftUnitor_nat f:=Prod.ext (C.leftUnitor_nat f.1) (C.leftUnitor_nat f.2)
 rightUnitor p:=
  { hom:=((C.rightUnitor p.1).hom,(C.rightUnitor p.2).hom)
    inv:=((C.rightUnitor p.1).inv,(C.rightUnitor p.2).inv)
    hom_inv:=Prod.ext (C.rightUnitor p.1).hom_inv (C.rightUnitor p.2).hom_inv
    inv_hom:=Prod.ext (C.rightUnitor p.1).inv_hom (C.rightUnitor p.2).inv_hom }
 rightUnitor_nat f:=Prod.ext (C.rightUnitor_nat f.1) (C.rightUnitor_nat f.2)
 braiding p q:=
  { hom:=((C.braiding p.1 q.1).hom,(C.braiding p.2 q.2).hom)
    inv:=((C.braiding p.1 q.1).inv,(C.braiding p.2 q.2).inv)
    hom_inv:=Prod.ext (C.braiding p.1 q.1).hom_inv (C.braiding p.2 q.2).hom_inv
    inv_hom:=Prod.ext (C.braiding p.1 q.1).inv_hom (C.braiding p.2 q.2).inv_hom }
 braiding_nat f g:=Prod.ext (C.braiding_nat f.1 g.1) (C.braiding_nat f.2 g.2)
 braiding_inv p q:=Prod.ext (C.braiding_inv p.1 q.1) (C.braiding_inv p.2 q.2)
 triangle p q:=Prod.ext (C.triangle p.1 q.1) (C.triangle p.2 q.2)
 pentagon w x y z:=Prod.ext (C.pentagon w.1 x.1 y.1 z.1) (C.pentagon w.2 x.2 y.2 z.2)
 hexagon x y z:=Prod.ext (C.hexagon x.1 y.1 z.1) (C.hexagon x.2 y.2 z.2)
def pr (C:SymMonCat):sF (ag C) C where
 obj p:=C.tensorObj p.1 p.2
 map f:=C.tensorHom f.1 f.2
 map_id p:=C.tensor_id p.1 p.2
 map_comp g f:=C.tensor_comp g.1 f.1 g.2 f.2
 unitIso:=ql (C.leftUnitor C.unitObj)
 tensorIso p q:=qt C p.1 p.2 q.1 q.2
 tensorIso_nat f g:=(zc C f.1 f.2 g.1 g.2).symm
 map_assoc p q r:=a7 C p.1 p.2 q.1 q.2 r.1 r.2
 map_leftUnitor p:=wn C p.1 p.2
 map_rightUnitor p:=va C p.1 p.2
 map_braiding p q:=yn C p.1 p.2 q.1 q.2
theorem ul {D C:SymMonCat} (F:sF D C) (P Q R S:D.Obj):
  C.comp (F.map (qt D P Q R S).hom)
    (C.comp ((tS F) (D.tensorObj P Q) (D.tensorObj R S)).hom (C.tensorHom ((tS F) P Q).hom ((tS F) R S).hom))=
   C.comp ((tS F) (D.tensorObj P R) (D.tensorObj Q S)).hom
    (C.comp (C.tensorHom ((tS F) P R).hom ((tS F) Q S).hom) (qt C (F.obj P) (F.obj Q) (F.obj R) (F.obj S)).hom):=by
 have h1:∀(A B X:D.Obj),
   C.comp (F.map (D.assocIso A B X).inv)
    (C.comp ((tS F) A (D.tensorObj B X)).hom (C.tensorHom (C.id (F.obj A)) ((tS F) B X).hom))=
   C.comp ((tS F) (D.tensorObj A B) X).hom
    (C.comp (C.tensorHom ((tS F) A B).hom (C.id (F.obj X))) (C.assocIso (F.obj A) (F.obj B) (F.obj X)).inv):=by
  intro A B X;apply q6 (zn F (D.assocIso A B X));apply qi (C.assocIso (F.obj A) (F.obj B) (F.obj X));dsimp only[zn]
  rw[←C.comp_assoc (F.map (D.assocIso A B X).hom),←C.comp_assoc (F.map (D.assocIso A B X).hom),
   ←F.map_comp,(D.assocIso A B X).inv_hom,F.map_id,C.id_comp,
   C.comp_assoc,C.comp_assoc,C.comp_assoc,C.comp_assoc,(C.assocIso _ _ _).hom_inv,C.comp_id]
  exact (F.map_assoc A B X).symm
 dsimp only[qt,q2,qg,zg,ql];simp only[F.map_comp,C.comp_assoc];have a:C.tensorHom ((tS F) P Q).hom ((tS F) R S).hom=
   C.comp (C.tensorHom ((tS F) P Q).hom (C.id (F.obj (D.tensorObj R S))))
    (C.tensorHom (C.id (C.tensorObj (F.obj P) (F.obj Q))) ((tS F) R S).hom):=by
  rw[←C.tensor_comp,C.comp_id,C.id_comp]
 rw[a,←C.comp_assoc ((tS F) (D.tensorObj P Q) (D.tensorObj R S)).hom,
  ←C.comp_assoc (F.map (D.assocIso P Q (D.tensorObj R S)).hom),
  F.map_assoc,C.comp_assoc,C.comp_assoc,
  ←C.comp_assoc (F.map (D.tensorHom (D.id P) _)),
  F.tensorIso_nat,C.comp_assoc,
  ←C.comp_assoc (C.tensorHom (F.map (D.id P)) _),←C.tensor_comp,F.map_id,C.id_comp,
  ←C.tensor_id (F.obj P) (F.obj Q),
  C.assoc_nat (C.id (F.obj P)) (C.id (F.obj Q)) ((tS F) R S).hom,
  ←C.comp_assoc (C.tensorHom (C.id (F.obj P)) _),←C.tensor_comp,C.id_comp,
  F.map_comp,F.map_comp,C.comp_assoc,C.comp_assoc,
  h1 Q R S,C.comp_assoc (F.map (D.assocIso R Q S).hom),
  ←C.comp_assoc (F.map (D.tensorHom (D.braiding Q R).hom (D.id S))),
  F.tensorIso_nat,C.comp_assoc,←C.comp_assoc (C.tensorHom (F.map (D.braiding Q R).hom) _),
  ←C.tensor_comp,F.map_id,C.id_comp,F.map_braiding]
 have c:C.tensorHom (C.comp ((tS F) R Q).hom (C.braiding (F.obj Q) (F.obj R)).hom) (C.id (F.obj S))=
   C.comp (C.tensorHom ((tS F) R Q).hom (C.id (F.obj S)))
    (C.tensorHom (C.braiding (F.obj Q) (F.obj R)).hom (C.id (F.obj S))):=by
  rw[←C.tensor_comp,C.id_comp]
 rw[c,C.comp_assoc (C.tensorHom ((tS F) R Q).hom (C.id (F.obj S))),
  ←C.comp_assoc ((tS F) (D.tensorObj R Q) S).hom (C.tensorHom ((tS F) R Q).hom (C.id (F.obj S))),
  ←C.comp_assoc (F.map (D.assocIso R Q S).hom) (C.comp ((tS F) (D.tensorObj R Q) S).hom (C.tensorHom ((tS F) R Q).hom (C.id (F.obj S)))),
  F.map_assoc,C.comp_assoc ((tS F) R (D.tensorObj Q S)).hom]
 have b:∀ {A B0 D0:C.Obj} (g:C.Hom B0 D0) (f:C.Hom A B0),
   C.tensorHom (C.id (F.obj P)) (C.comp g f)=
   C.comp (C.tensorHom (C.id (F.obj P)) g) (C.tensorHom (C.id (F.obj P)) f):=by
  intro _ _ _ g f;rw[←C.tensor_comp,C.id_comp]
 rw[b,b,C.comp_assoc,C.comp_assoc,
  ←C.comp_assoc ((tS F) P (D.tensorObj R (D.tensorObj Q S))).hom (C.tensorHom (C.id (F.obj P)) ((tS F) R (D.tensorObj Q S)).hom),
  ←C.comp_assoc (F.map (D.assocIso P R (D.tensorObj Q S)).inv),
  h1 P R (D.tensorObj Q S),C.comp_assoc,C.comp_assoc]
 apply cG (C.comp ((tS F) (D.tensorObj P R) (D.tensorObj Q S)).hom);have h2:C.comp (C.tensorHom ((tS F) P R).hom (C.id (F.obj (D.tensorObj Q S))))
   (C.comp (C.assocIso (F.obj P) (F.obj R) (F.obj (D.tensorObj Q S))).inv (C.tensorHom (C.id (F.obj P)) (C.tensorHom (C.id (F.obj R)) ((tS F) Q S).hom)))=
   C.comp (C.tensorHom ((tS F) P R).hom ((tS F) Q S).hom)
    (C.assocIso (F.obj P) (F.obj R) (C.tensorObj (F.obj Q) (F.obj S))).inv:=by
  apply qi (C.assocIso (F.obj P) (F.obj R) (C.tensorObj (F.obj Q) (F.obj S)))
  rw[C.comp_assoc,C.comp_assoc,C.comp_assoc,(C.assocIso _ _ _).hom_inv,C.comp_id,
   ←C.assoc_nat (C.id (F.obj P)) (C.id (F.obj R)) ((tS F) Q S).hom,
   ←C.comp_assoc (C.assocIso _ _ _).inv,(C.assocIso _ _ _).hom_inv,C.id_comp,
   ←C.tensor_comp,C.tensor_id,C.comp_id,C.id_comp]
 rw[b (C.tensorHom (C.id (F.obj R)) ((tS F) Q S).hom) (C.assocIso (F.obj R) (F.obj Q) (F.obj S)).hom];simp only[C.comp_assoc]
 rw[←C.comp_assoc (C.assocIso (F.obj P) (F.obj R) (F.obj (D.tensorObj Q S))).inv
   (C.tensorHom (C.id (F.obj P)) (C.tensorHom (C.id (F.obj R)) ((tS F) Q S).hom)),
  ←C.comp_assoc (C.tensorHom ((tS F) P R).hom (C.id (F.obj (D.tensorObj Q S)))),
  h2,C.comp_assoc]
 apply cG (C.comp (C.tensorHom ((tS F) P R).hom ((tS F) Q S).hom));apply cG (C.comp (C.assocIso (F.obj P) (F.obj R) (C.tensorObj (F.obj Q) (F.obj S))).inv);rw[←C.comp_assoc (C.tensorHom (C.id (F.obj P)) _),←C.tensor_comp,C.id_comp]
theorem ak (C:SymMonCat) (A1 A2 B1 B2 C1 C2 D1 D2:C.Obj):
  C.comp (qt C (mO C A1 C1) (mO C A2 C2) (mO C B1 D1) (mO C B2 D2)).hom
    (C.comp (C.tensorHom (qt C A1 A2 C1 C2).hom (qt C B1 B2 D1 D2).hom) (qt C (mO C A1 A2) (mO C B1 B2) (mO C C1 C2) (mO C D1 D2)).hom)=
   C.comp (C.tensorHom (qt C A1 B1 C1 D1).hom (qt C A2 B2 C2 D2).hom)
    (C.comp (qt C (mO C A1 B1) (mO C A2 B2) (mO C C1 D1) (mO C C2 D2)).hom (C.tensorHom (qt C A1 A2 B1 B2).hom (qt C C1 C2 D1 D2).hom)):=
 (ul (pr C) (A1,A2) (B1,B2) (C1,C2) (D1,D2)).symm
def k8 (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)):
  sI (qk B C F (z9 B C G H))
   (z9 B C (qk B C F G) (qk B C F H)):=
 let d:∀(M:B.Obj) (k:Fin (2^B.pi0Obj M)),
   kI (cS C) (cO C (F.obj M) (qo B C G H M k))
    (qo B C (qk B C F G) (qk B C F H) M k):=fun M k =>
  let U:=nC (B.pi0Obj M) k.1
  q2
   (qg (cM C) (q2 (zn F (B.restrictSplitIso M U)) (ql ((tS F) _ _))) (zg (cS C) _))
   (qt (cM C) (F.obj (rO B M (fun i=>!(U i)))) (F.obj (rO B M U)) (G.obj (rO B M (fun i=>!(U i)))) (H.obj (rO B M U)))
 let l:∀ M,kI (cS C)
   (cO C (F.obj M) (w0 B C G H M))
   (w0 B C (qk B C F G) (qk B C F H) M):=fun M =>
  q2 (ut C (F.obj M) (qo B C G H M))
   (ac C (yf rfl) _ _ (d M))
 have e:∀(M:B.Obj) (a:Fin (2^B.pi0Obj M)),
   C.comp (l M).hom (C.tensorHom (C.id (F.obj M)) (C.inj (qo B C G H M) a))=
    C.comp (C.inj (qo B C (qk B C F G) (qk B C F H) M) a)
     (d M a).hom:=by
  intro M a;dsimp only[l,ut,q2];rw[cA C,qf,qq C a]
  ·rw[cA C,←tC C,iC C,pE C,tI C,cI C]
   exact w5 C (yf rfl) (fun k=>cO C (F.obj M) (qo B C G H M k))
    (qo B C (qk B C F G) (qk B C F H) M) (d M) a
  ·intro k hk;rw[cA C,←tC C,pN C _ k a hk,C.tensor_zero_right,cZ C]
 wr (qk B C F (z9 B C G H))
  (z9 B C (qk B C F G) (qk B C F H)) l
  (by
   intro M N W;apply ad C (F.obj M) (qo B C G H M);intro a
   apply vd C (qo B C (qk B C F G)
    (qk B C F H) N)
   intro b;change C.comp (C.proj _ b) (C.comp (C.comp (zf B C (qk B C F G) (qk B C F H) W) (l M).hom) _)=
    C.comp (C.proj _ b) (C.comp (C.comp (l N).hom (C.tensorHom (F.map W) (zf B C G H W))) _)
   rw[cA C (zf B C _ _ W),e M a,←cA C (zf B C _ _ W),
    ←cA C (C.proj _ b),zm,qf]
   have lg:C.comp (zf B C G H W) (C.inj (qo B C G H M) a)=
     zw C fun c=>C.comp (C.inj (qo B C G H N) c)
      (zw C fun q:Fin (2^B.pi0Mor W)=>w6 B C G H W a c (nC (B.pi0Mor W) q.1)):=by
    rw[←iC C (C.comp (zf B C G H W) _),←z5 C (qo B C G H N),qf];apply qh;intro c;rw[cA C,zm]
   rw[cA C (l N).hom,←tC C,cI C,lg,zb,
    qm,qm]
   rw[qq C b]
   ·have D:C.tensorHom (F.map W)
      (C.comp (C.inj (qo B C G H N) b)
       (zw C fun q:Fin (2^B.pi0Mor W)=>w6 B C G H W a b (nC (B.pi0Mor W) q.1)))=
      C.comp (C.tensorHom (C.id (F.obj N)) (C.inj (qo B C G H N) b))
       (C.tensorHom (F.map W) (zw C fun q:Fin (2^B.pi0Mor W)=>w6 B C G H W a b (nC (B.pi0Mor W) q.1))):=by
     rw[←tC C,iC C]
    rw[D,←cA C (l N).hom,e N b,cA C,
     ←cA C (C.proj _ b),pE C,iC C,zb,qm]
    apply qh;intro q
    let Q:=nC (B.pi0Mor W) q.1
    by_cases hS:(fun i=>Q (B.srcMap W i))=nC (B.pi0Obj M) a.1
    ·by_cases hT:(fun j=>Q (B.tgtMap W j))=nC (B.pi0Obj N) b.1
     ·rw[zp B C _ _ W a b Q hS hT,zp B C G H W a b Q hS hT]
      dsimp only[d,q2,qg,zn,ql,zg];have E:∀(PM:Fin (B.pi0Obj M)->Bool) (K:(fun i=>Q (B.srcMap W i))=PM)
        (PN:Fin (B.pi0Obj N)->Bool) (J:(fun j=>Q (B.tgtMap W j))=PN),
        C.comp
         (homCast (C:=cS C)
          (cG (qs B C (qk B C F G) (qk B C F H) M) K)
          (cG (qs B C (qk B C F G) (qk B C F H) N) J)
          (C.tensorHom (C.tensorHom (F.map (B.restrictMor W (fun c=>!(Q c)))) (G.map (B.restrictMor W (fun c=>!(Q c)))))
           (C.tensorHom (F.map (B.restrictMor W Q)) (H.map (B.restrictMor W Q)))))
         (C.comp (qt (cM C) _ _ _ _).hom
          (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso M PM).hom)) (C.id _)))=
        C.comp
         (C.comp (qt (cM C) _ _ _ _).hom
          (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso N PN).hom)) (C.id _)))
         (C.tensorHom (F.map W)
          (homCast (C:=cS C) (cG (qs B C G H M) K) (cG (qs B C G H N) J)
           (C.tensorHom (G.map (B.restrictMor W (fun c=>!(Q c)))) (H.map (B.restrictMor W Q))))):=by
       intro PM K PN J;subst K;subst J;dsimp only[qk,qs]
       rw[q1,q1,←SmallCat.comp_assoc (cS C),
        ←zc (cM C),cA C,cA C,
        ←tC C,←tC C,iC C,cI C]
       apply cG (C.comp (qt (cM C) _ _ _ _).hom);apply cG (fun u=>C.tensorHom u _);apply q6 ((tS F) _ _)
       rw[←cA C,←F.tensorIso_nat,cA C,←cA C ((tS F) _ _).hom,
        ((tS F) _ _).inv_hom,iC C,←F.map_comp,←B.restrictSplitIso_nat W Q,
        F.map_comp,cA C ((tS F) _ _).inv,←cA C ((tS F) _ _).hom,((tS F) _ _).inv_hom,iC C]
      exact E _ hS _ hT
     ·rw[qz B C _ _ W a b Q hT,qz B C G H W a b Q hT,
       C.tensor_zero_right,zC C,cZ C]
    ·rw[z1 B C _ _ W a b Q hS,z1 B C G H W a b Q hS,
      C.tensor_zero_right,zC C,cZ C]
   ·intro c hc
    have D:C.tensorHom (F.map W)
      (C.comp (C.inj (qo B C G H N) c)
       (zw C fun q:Fin (2^B.pi0Mor W)=>w6 B C G H W a c (nC (B.pi0Mor W) q.1)))=
      C.comp (C.tensorHom (C.id (F.obj N)) (C.inj (qo B C G H N) c))
       (C.tensorHom (F.map W) (zw C fun q:Fin (2^B.pi0Mor W)=>w6 B C G H W a c (nC (B.pi0Mor W) q.1))):=by
     rw[←tC C,iC C]
    rw[D,←cA C (l N).hom,e N c,cA C,
     ←cA C (C.proj _ b),pN C _ b c (Ne.symm hc),zC C])
  (by
   change C.comp (l B.unitObj).hom
     (C.comp (C.tensorHom (uS F).hom (wf B C G H).hom) (lU C (cU C)).inv)=
    (wf B C (qk B C F G) (qk B C F H)).hom
   dsimp only[wf,q2,qg,ql,zn]
   let T:=y5 B
   let s:=nC (B.pi0Obj B.unitObj) T.1
   have D:C.tensorHom (uS F).hom
     (C.comp (C.comp (C.inj (qo B C G H B.unitObj) T)
      (C.tensorHom (C.comp (G.map (rU B (fun i=>!(s i))).inv) (uS G).hom)
        (C.comp (H.map (rU B s).inv) (uS H).hom)))
       (lU C (cU C)).inv)=
     C.comp (C.tensorHom (C.id (F.obj B.unitObj)) (C.inj (qo B C G H B.unitObj) T))
      (C.tensorHom (uS F).hom
       (C.comp (C.tensorHom (C.comp (G.map (rU B (fun i=>!(s i))).inv) (uS G).hom)
         (C.comp (H.map (rU B s).inv) (uS H).hom))
        (lU C (cU C)).inv)):=by
    rw[cA C (C.inj _ T),←tC C,iC C]
   rw[←cA C (l B.unitObj).hom,D,
    ←cA C (l B.unitObj).hom,e B.unitObj T]
   simp only[cA C];apply cG (C.comp (C.inj _ T));dsimp only[d,q2,qg,zn,ql,zg];have lj:C.comp ((tS F) _ _).inv (C.comp (F.map (B.restrictSplitIso B.unitObj s).hom) (uS F).hom)=
     C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(s i))).inv) (uS F).hom)
       (C.comp (F.map (rU B s).inv) (uS F).hom))
      (lU C (cU C)).inv:=by
    apply q6 ((tS F) _ _);apply q6 (zn F (qg (bZ B) (rU B (fun i=>!(s i))) (rU B s)));apply q6 (zn F (bE B B.unitObj));dsimp only[zn,qg]
    rw[←cA C ((tS F) _ _).hom,
     ((tS F) _ _).inv_hom,iC C,
     ←cA C (F.map (B.tensorHom _ _)),←F.map_comp,
     ←cA C (F.map (bE B B.unitObj).hom),
     ←F.map_comp,B.restrictSplit_unit s,F.map_id,iC C]
    rw[←cA C (F.map (B.tensorHom _ _)),F.tensorIso_nat,
     cA C ((tS F) B.unitObj B.unitObj).hom,
     ←cA C (C.tensorHom (F.map (rU B _).hom) (F.map (rU B _).hom)),
     ←tC C,←cA C (F.map (rU B _).hom),←F.map_comp,
     (rU B _).inv_hom,F.map_id,iC C,
     ←cA C (F.map (rU B _).hom),←F.map_comp,
     (rU B _).inv_hom,F.map_id,iC C]
    have V:C.tensorHom (uS F).hom (uS F).hom=
      C.comp (C.tensorHom (uS F).hom (C.id (F.obj B.unitObj))) (C.tensorHom (C.id (cU C)) (uS F).hom):=by
     rw[←tC C,cI C,iC C]
    rw[V,
     cA C (C.tensorHom (uS F).hom (C.id (F.obj B.unitObj))),
     ←cA C ((tS F) B.unitObj B.unitObj).hom,
     ←cA C (F.map (bE B B.unitObj).hom),
     F.map_leftUnitor,←cA C (lU C (F.obj B.unitObj)).hom,lN C,
     cA C,(lU C (cU C)).inv_hom,cI C]
   rw[cA C,
    ←cA C (C.tensorHom _ _) (C.tensorHom _ _),←tC C,iC C,cA C,lj,
    tC C]
   have R:=zc (cM C)
    (C.comp (F.map (rU B (fun i=>!(s i))).inv) (uS F).hom)
    (C.comp (F.map (rU B s).inv) (uS F).hom)
    (C.comp (G.map (rU B (fun i=>!(s i))).inv) (uS G).hom)
    (C.comp (H.map (rU B s).inv) (uS H).hom)
   rw[cA C (C.tensorHom _ _) (C.tensorHom _ _)];refine (cA C _ _ _).symm.trans ?_;refine (cG (fun u=>C.comp u _) R).trans ?_;rw[cA C];have l3:C.comp (qt (cM C) (cU C) (cU C) (cU C) (cU C)).hom
     (C.comp (C.tensorHom (lU C (cU C)).inv (lU C (cU C)).inv)
      (lU C (cU C)).inv)=
     C.comp (C.tensorHom (lU C (cU C)).inv (lU C (cU C)).inv)
      (lU C (cU C)).inv:=by
    apply q6 (qg (cM C) (lU C (cU C)) (lU C (cU C)));dsimp only[qg]
    rw[←cA C (C.tensorHom (lU C (cU C)).hom _) (C.tensorHom (lU C (cU C)).inv _),
     ←tC C,(lU C (cU C)).inv_hom,tI C,iC C]
    have h1:C.tensorHom (lU C (cU C)).inv (lU C (cU C)).inv=
      C.comp (C.tensorHom (lU C (cU C)).inv (C.id _))
       (C.tensorHom (C.id (cU C)) (lU C (cU C)).inv):=by
     rw[←tC C,cI C,iC C]
    rw[h1,cA C (C.tensorHom (lU C (cU C)).inv _),
     ←cA C (qt (cM C) _ _ _ _).hom,
     ←cA C (C.tensorHom (lU C (cU C)).hom _),
     wn (cM C) (cU C) (cU C),
     ←cA C (lU C _).hom,lN C,
     cA C,(lU C (cU C)).inv_hom,cI C]
   rw[l3,←cA C (C.tensorHom _ _),←tC C];dsimp only[qk,q2,qg,ql]
   rw[tC C (F.map _) (uS F).hom (G.map _) (uS G).hom,
    tC C (F.map _) (uS F).hom (H.map _) (uS H).hom,
    cA C,cA C])
  (by
   intro M N;apply kt C (F.obj M) (F.obj N) (qo B C G H M) (qo B C G H N);intro a b
   change C.comp (C.comp (l (B.tensorObj M N)).hom
     (C.comp (C.tensorHom ((tS F) M N).hom (qr B C G H M N).hom)
      (qt (cM C) (F.obj M) (w0 B C G H M) (F.obj N) (w0 B C G H N)).hom))
     (C.tensorHom (C.tensorHom (C.id (F.obj M)) (C.inj (qo B C G H M) a))
      (C.tensorHom (C.id (F.obj N)) (C.inj (qo B C G H N) b)))=
    C.comp (C.comp (qr B C (qk B C F G) (qk B C F H) M N).hom
      (C.tensorHom (l M).hom (l N).hom))
     (C.tensorHom (C.tensorHom (C.id (F.obj M)) (C.inj (qo B C G H M) a))
      (C.tensorHom (C.id (F.obj N)) (C.inj (qo B C G H N) b)))
   let o:=(qa B M N).toFun (q5 a b)
   rw[cA C,cA C,
    zc (cM C) (C.id (F.obj M)) (C.inj (qo B C G H M) a)
     (C.id (F.obj N)) (C.inj (qo B C G H N) b),
    ←cA C (C.tensorHom ((tS F) M N).hom _),
    ←tC C,tI C,cI C,qp]
   have S:∀ {l0 l7 l6 Z l5:C.Obj} (f:C.Hom l0 l7) (g:C.Hom Z l5) (h:C.Hom l6 Z),
     C.tensorHom f (C.comp g h)=C.comp (C.tensorHom f g) (C.tensorHom (C.id l0) h):=by
    intro _ _ _ _ _ f g h;rw[←tC C,cI C]
   rw[S,←cA C (l (B.tensorObj M N)).hom,
    ←cA C (l (B.tensorObj M N)).hom]
   have X:C.tensorHom ((tS F) M N).hom (C.inj (qo B C G H (B.tensorObj M N)) o)=
     C.comp (C.tensorHom (C.id (F.obj (B.tensorObj M N))) (C.inj (qo B C G H (B.tensorObj M N)) o))
      (C.tensorHom ((tS F) M N).hom (C.id (qo B C G H (B.tensorObj M N) o))):=by
    rw[←tC C,iC C,cI C]
   rw[X,←cA C (l (B.tensorObj M N)).hom,e (B.tensorObj M N) o]
   rw[cA C (qr B C (qk B C F G) (qk B C F H) M N).hom,
    ←tC C,e M a,e N b,tC C,
    ←cA C (qr B C (qk B C F G) (qk B C F H) M N).hom,
    qp]
   simp only[cA C];apply cG (C.comp (C.inj (qo B C (qk B C F G) (qk B C F H) (B.tensorObj M N)) o));rw[qv B C G H M N a b]
   rw[←cA C (qn B C (qk B C F G) (qk B C F H) M N (q5 a b)).hom,
    qv B C (qk B C F G) (qk B C F H) M N a b]
   dsimp only[d,qk,q2,qg,zn,ql,zg];have lc:=(qd B M N (q5 a b)).trans
    (cG (fun x:Fin (2^B.pi0Obj M)=>nC (B.pi0Obj M) x.1) (qc a b))
   have lb:=(qe B M N (q5 a b)).trans
    (cG (fun x:Fin (2^B.pi0Obj N)=>nC (B.pi0Obj N) x.1) (qb a b))
   have li:splitColorCastL (pT B M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) o.1 i))=
     (fun i=>!(nC (B.pi0Obj M) a.1 i)):=fE fun i=>cG (!·) (cF lc i)
   have lh:splitColorCastR (pT B M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) o.1 i))=
     (fun j=>!(nC (B.pi0Obj N) b.1 j)):=fE fun j=>cG (!·) (cF lb j)
   have E:∀(PM:Fin (B.pi0Obj M)->Bool) (K:splitColorCastL (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1)=PM)
     (PN:Fin (B.pi0Obj N)->Bool) (J:splitColorCastR (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1)=PN)
     (eLn:rO B M (fun i=>!(PM i))=rO B M (splitColorCastL (pT B M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) o.1 i))))
     (eRn:rO B N (fun j=>!(PN j))=rO B N (splitColorCastR (pT B M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) o.1 i)))),
     let P:=nC (B.pi0Obj (B.tensorObj M N)) o.1
     C.comp (qt (cM C) _ _ _ _).hom
      (C.comp (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso (B.tensorObj M N) P).hom)) (C.id _))
       (C.comp (C.tensorHom ((tS F) M N).hom (C.id _))
        (C.comp (C.tensorHom (C.id _)
          (C.comp (C.tensorHom
            (C.comp (G.map (rT B M N (fun i=>!(P i))).inv)
             (C.comp (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj eLn eRn)) (C.id _)) ((tS G) _ _).hom))
            (C.comp (H.map (rT B M N P).inv)
             (C.comp (homCast (C:=cS C) rfl (cG H.obj (cY B.tensorObj (cG (rO B M) K.symm) (cG (rO B N) J.symm))) (C.id _)) ((tS H) _ _).hom)))
           (qt (cM C) _ _ _ _).hom))
         (qt (cM C) _ _ _ _).hom)))=
     C.comp
      (C.tensorHom
       (C.comp (C.tensorHom (F.map (rT B M N (fun i=>!(P i))).inv) (G.map (rT B M N (fun i=>!(P i))).inv))
        (C.comp (homCast (C:=cS C) rfl (cY (cO C) (cG F.obj (cY B.tensorObj eLn eRn)) (cG G.obj (cY B.tensorObj eLn eRn))) (C.id _))
         (C.comp (C.tensorHom ((tS F) _ _).hom ((tS G) _ _).hom) (qt (cM C) _ _ _ _).hom)))
       (C.comp (C.tensorHom (F.map (rT B M N P).inv) (H.map (rT B M N P).inv))
        (C.comp (homCast (C:=cS C) rfl (cY (cO C) (cG F.obj (cY B.tensorObj (cG (rO B M) K.symm) (cG (rO B N) J.symm))) (cG H.obj (cY B.tensorObj (cG (rO B M) K.symm) (cG (rO B N) J.symm)))) (C.id _))
         (C.comp (C.tensorHom ((tS F) _ _).hom ((tS H) _ _).hom) (qt (cM C) _ _ _ _).hom))))
      (C.comp (qt (cM C) _ _ _ _).hom
       (C.tensorHom
        (C.comp (qt (cM C) _ _ _ _).hom (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso M PM).hom)) (C.id _)))
        (C.comp (qt (cM C) _ _ _ _).hom (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso N PN).hom)) (C.id _))))):=by
    intro PM K PN J;subst K;subst J;intro eLn eRn;dsimp only;simp only[q1,iC C]
    let P:=nC (B.pi0Obj (B.tensorObj M N)) o.1
    let r:=splitColorCastL (pT B M N) P
    let p:=splitColorCastR (pT B M N) P
    let t:=rT B M N (fun i=>!(P i))
    let A:=rT B M N P
    have l4:C.comp ((tS F) _ _).inv (C.comp (F.map (B.restrictSplitIso (B.tensorObj M N) P).hom) ((tS F) M N).hom)=
      C.comp (C.tensorHom (C.comp (F.map t.inv) ((tS F) _ _).hom) (C.comp (F.map A.inv) ((tS F) _ _).hom))
       (C.comp (qt (cM C) _ _ _ _).hom
        (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso M r).hom))
         (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso N p).hom)))):=by
     apply q6 ((tS F) _ _);apply q6 (zn F (qg (bZ B) t A));dsimp only[zn,qg]
     rw[←cA C ((tS F) _ _).hom,((tS F) _ _).inv_hom,iC C,
      ←cA C (F.map (B.tensorHom t.hom A.hom)),←F.map_comp,
      B.restrictSplit_tensor M N P]
     have L:B.comp
       (B.comp (B.assocIso (rO B M (fun i=>!(r i))) (rO B N (fun j=>!(p j)))
         (B.tensorObj (rO B M r) (rO B N p))).inv
        (B.comp (B.tensorHom (B.id (rO B M (fun i=>!(r i))))
          (B.comp (B.assocIso (rO B N (fun j=>!(p j))) (rO B M r) (rO B N p)).hom
           (B.comp (B.tensorHom (B.braiding (rO B M r) (rO B N (fun j=>!(p j)))).hom (B.id (rO B N p)))
            (B.assocIso (rO B M r) (rO B N (fun j=>!(p j))) (rO B N p)).inv)))
         (B.assocIso (rO B M (fun i=>!(r i))) (rO B M r) (B.tensorObj (rO B N (fun j=>!(p j))) (rO B N p))).hom))
       (B.tensorHom (B.restrictSplitIso M r).hom (B.restrictSplitIso N p).hom)=
      B.comp (qt (bZ B) (rO B M (fun i=>!(r i))) (rO B M r)
        (rO B N (fun j=>!(p j))) (rO B N p)).hom
       (B.tensorHom (B.restrictSplitIso M r).hom (B.restrictSplitIso N p).hom):=by
      dsimp only[qt,q2,qg,zg,ql];simp only[bA B]
     have lf:=F.map_comp
      (qt (bZ B) (rO B M (fun i=>!(r i))) (rO B M r)
       (rO B N (fun j=>!(p j))) (rO B N p)).hom
      (B.tensorHom (B.restrictSplitIso M r).hom (B.restrictSplitIso N p).hom)
     refine (cG (fun u=>C.comp u _) ((cG F.map L).trans lf)).trans ?_;rw[cA C,F.tensorIso_nat]
     rw[←cA C (F.map (B.tensorHom t.hom A.hom)),F.tensorIso_nat,
      cA C ((tS F) _ _).hom,
      ←cA C (C.tensorHom (F.map t.hom) (F.map A.hom)),
      ←tC C,←cA C (F.map t.hom),←F.map_comp,t.inv_hom,F.map_id,iC C,
      ←cA C (F.map A.hom),←F.map_comp,A.inv_hom,F.map_id,iC C]
     have ld:=ul F
      (rO B M (splitColorCastL (pT B M N) (fun i=>!(P i))))
      (rO B M (splitColorCastL (pT B M N) P))
      (rO B N (splitColorCastR (pT B M N) (fun i=>!(P i))))
      (rO B N (splitColorCastR (pT B M N) P))
     rw[←cA C (C.tensorHom ((tS F) _ _).hom ((tS F) _ _).hom) (qt (cM C) _ _ _ _).hom,
      ←cA C ((tS F) _ _).hom (C.comp (C.tensorHom ((tS F) _ _).hom _) (qt (cM C) _ _ _ _).hom),
      ←ld]
     simp only[cA C];have I:C.comp (C.tensorHom ((tS F) _ _).hom ((tS F) _ _).hom)
       (C.tensorHom (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso M r).hom))
        (C.comp ((tS F) _ _).inv (F.map (B.restrictSplitIso N p).hom)))=
       C.tensorHom (F.map (B.restrictSplitIso M r).hom) (F.map (B.restrictSplitIso N p).hom):=by
      rw[←tC C,←cA C,((tS F) _ _).inv_hom,iC C,
       ←cA C,((tS F) _ _).inv_hom,iC C]
     exact (cG (C.comp _) (cG (C.comp _) I)).symm
    rw[←cA C (C.tensorHom _ _) (C.tensorHom ((tS F) M N).hom _),
     ←tC C,cI C,cA C ((tS F) _ _).inv,l4,
     ←cA C (C.tensorHom _ _) (C.tensorHom (C.id _) _),←tC C,cI C,iC C,
     tC C,tC C,tC C]
    rw[tC C];have O:=zc (cM C) (F.map t.inv) (F.map A.inv) (G.map t.inv) (H.map A.inv);dsimp only[P,r,p,t,A] at O ⊢;refine (cA C _ _ _).symm.trans ?_;refine (cG (C.comp · _) (cA C _ _ _).symm).trans ?_;refine (cG (C.comp · _) (cG (C.comp · _) (cA C _ _ _).symm)).trans ?_;rw[O];simp only[cA C]
    rw[←cA C (qt (cM C) _ _ _ _).hom (C.tensorHom (C.tensorHom _ _) (C.tensorHom _ _)),
     zc (cM C),cA C]
    have z:C.comp
      (homCast (C:=cS C) rfl (cG G.obj (cY B.tensorObj eLn eRn))
       (C.id (G.obj (B.tensorObj (rO B M (fun i=>!(splitColorCastL (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) i)))
        (rO B N (fun j=>!(splitColorCastR (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) j)))))))
      ((tS G) (rO B M (fun i=>!(splitColorCastL (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) i)))
       (rO B N (fun j=>!(splitColorCastR (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) j)))).hom=
      ((tS G) _ _).hom:=iC C _
    rw[z];have y:∀ {la l2 l9 l1 l8:C.Obj} (u:C.Hom l2 l9) (v:C.Hom la l2) (w:C.Hom l1 l8),
      C.tensorHom (C.comp u v) w=C.comp (C.tensorHom u w) (C.tensorHom v (C.id l1)):=by
     intro _ _ _ _ _ u v w;rw[←tC C,cI C]
    have Y:C.id (cO C
      (cO C (G.obj (rO B M (fun i=>!(splitColorCastL (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) i))))
       (H.obj (rO B M (splitColorCastL (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1)))))
      (cO C (G.obj (rO B N (fun j=>!(splitColorCastR (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1) j))))
       (H.obj (rO B N (splitColorCastR (pT B M N) (nC (B.pi0Obj (B.tensorObj M N)) o.1))))))=
     C.tensorHom (C.id _) (C.id _):=(tI C _ _).symm
    rw[y,cA C (C.tensorHom (qt (cM C) _ _ _ _).hom _),
     Y,←zc (cM C)]
    rw[tC C (C.tensorHom _ _) (C.comp _ _),
     tC C (qt (cM C) _ _ _ _).hom (C.tensorHom _ _),
     ←cA C (C.tensorHom _ _) (C.tensorHom _ _)]
    simp only[cA C]
    try rw[tC C (F.map t.inv) ((tS F) _ _).hom,tC C (F.map A.inv) ((tS F) _ _).hom,
     tC C (C.tensorHom (F.map t.inv) (G.map t.inv)),cA C]
    refine cG (C.comp _) ?_
    unfold splitColorCastL splitColorCastR
    dsimp only[]
    erw[q1,iC C,tC C (C.tensorHom ((tS F) _ _).hom ((tS G) _ _).hom)]
    simp only[cA C];refine cG (C.comp _) ?_
    rw[←cA C (qt (cM C) _ _ _ _).hom,
     ←cA C (C.comp (qt (cM C) _ _ _ _).hom _),
     ←cA C (C.tensorHom (qt (cM C) _ _ _ _).hom _),
     ←cA C (C.comp (C.tensorHom (qt (cM C) _ _ _ _).hom _) _)]
    apply cG (fun u=>C.comp u _);simp only[cA C];exact ak (cM C) _ _ _ _ _ _ _ _
   simp only[cA C]
   exact E _ lc _ lb (cG (rO B M) li.symm) (cG (rO B N) lh.symm))
def jl (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)):
  sI (qk B C (z9 B C F G) H)
   (z9 B C (qk B C F H) (qk B C G H)):=
 v2 (vh B C (z9 B C F G) H)
  (v2 (k8 B C H F G) (kc B C (vh B C H F) (vh B C H G)))
def wb (B:cD) (M:B.Obj)
  (P:Fin (B.pi0Obj M)->Bool) (R:Fin (B.pi0Obj (rO B M P))->Bool):
  Fin (B.pi0Obj M)->Bool:=
 fun i=>match h:P i with
  |true=>R (B.restrictPre M P i h)
  |false=>false
def vx (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  Fin (B.pi0Obj M)->Bool:=
 wb B M (fun i=>!(a i)) (fun t=>!(b t))
def p3 (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  Fin (B.pi0Obj M)->Bool:=
 wb B M (fun i=>!(a i)) b
def yi (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  Fin (B.pi0Obj M)->Bool:=
 fun i=>!(vx B M a b i)
def vj (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  Fin (B.pi0Obj (rO B M (yi B M a b)))->Bool:=
 fun t=>a (B.restrictInc M (yi B M a b) t)
def js (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M a))->Bool):
  Fin (B.pi0Obj M)->Bool:=
 wb B M a b
def a2 (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M a))->Bool):
  Fin (B.pi0Obj (rO B M (fun i=>!(js B M a b i))))->Bool:=
 fun t=>a (B.restrictInc M (fun i=>!(js B M a b i)) t)
theorem z6 (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  (fun i=>!(yi B M a b i))=vx B M a b:=
 fE fun _=>Bool.not_not _
theorem zk (B:cD) (M:B.Obj)
  (P:Fin (B.pi0Obj M)->Bool) (R:Fin (B.pi0Obj (rO B M P))->Bool)
  (i:Fin (B.pi0Obj M)) (h:P i=true):
  wb B M P R i=R (B.restrictPre M P i h):=by
 dsimp only[wb];split
 ·rfl
 ·rename_i hf;rw[h] at hf;cases hf
theorem wq (B:cD) (M:B.Obj)
  (P:Fin (B.pi0Obj M)->Bool) (R:Fin (B.pi0Obj (rO B M P))->Bool)
  (i:Fin (B.pi0Obj M)) (h:P i=false):
  wb B M P R i=false:=by
 dsimp only[wb];split
 ·rename_i ht;rw[h] at ht;cases ht
 ·rfl
theorem z7 (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  wb B M (yi B M a b) (vj B M a b)=a:=by
 funext i
 by_cases e:a i=true
 ·have d:yi B M a b i=true:=by
   dsimp only[yi,vx];rw[wq B M (fun i=>!(a i)) (fun t=>!(b t)) i (by rw[e];rfl)];rfl
  rw[zk B M _ _ i d];dsimp only[vj];rw[B.restrictInc_pre,e]
 ·have c:a i=false:=Bool.eq_false_iff.mpr e
  by_cases d:yi B M a b i=true
  ·rw[zk B M _ _ i d];dsimp only[vj];rw[B.restrictInc_pre,c]
  ·rw[wq B M _ _ i (Bool.eq_false_iff.mpr d),c]
theorem zr (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  wb B M (yi B M a b) (fun t=>!(vj B M a b t))=p3 B M a b:=by
 funext i
 by_cases g:a i=true
 ·have e:yi B M a b i=true:=by
   dsimp only[yi,vx];rw[wq B M (fun i=>!(a i)) (fun t=>!(b t)) i (by rw[g];rfl)];rfl
  rw[zk B M _ _ i e];dsimp only[vj,p3];rw[B.restrictInc_pre,g,wq B M (fun i=>!(a i)) b i (by rw[g];rfl)];rfl
 ·have d:a i=false:=Bool.eq_false_iff.mpr g;have f:(!(a i))=true:=by rw[d];rfl
  dsimp only[p3];rw[zk B M (fun i=>!(a i)) b i f]
  by_cases h:b (B.restrictPre M (fun i=>!(a i)) i f)=true
  ·have e:yi B M a b i=true:=by
    dsimp only[yi,vx];rw[zk B M (fun i=>!(a i)) (fun t=>!(b t)) i f,h];rfl
   rw[zk B M _ _ i e];dsimp only[vj];rw[B.restrictInc_pre,d,h];rfl
  ·have c:b (B.restrictPre M (fun i=>!(a i)) i f)=false:=Bool.eq_false_iff.mpr h
   have e:yi B M a b i=false:=by dsimp only[yi,vx];rw[zk B M (fun i=>!(a i)) (fun t=>!(b t)) i f,c];rfl
   rw[wq B M _ _ i e,c]
theorem uf (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M a))->Bool):
  yi B M (js B M a b) (a2 B M a b)=a:=by
 funext i;dsimp only[yi,vx]
 by_cases c:a i=true
 ·by_cases h:b (B.restrictPre M a i c)=true
  ·have e:js B M a b i=true:=by
    dsimp only[js];rw[zk B M a b i c,h]
   rw[wq B M (fun i=>!(js B M a b i)) _ i (by rw[e];rfl),c];rfl
  ·have f:b (B.restrictPre M a i c)=false:=Bool.eq_false_iff.mpr h
   have e:js B M a b i=false:=by dsimp only[js];rw[zk B M a b i c,f]
   have g:(!(js B M a b i))=true:=by rw[e];rfl
   rw[zk B M (fun i=>!(js B M a b i)) _ i g];dsimp only[a2];rw[B.restrictInc_pre,c];rfl
 ·have d:a i=false:=Bool.eq_false_iff.mpr c
  have e:js B M a b i=false:=by dsimp only[js];rw[wq B M a b i d]
  have g:(!(js B M a b i))=true:=by rw[e];rfl
  rw[zk B M (fun i=>!(js B M a b i)) _ i g];dsimp only[a2];rw[B.restrictInc_pre,d];rfl
theorem ko (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M (fun i=>!(a i))))->Bool):
  ∀(t:Fin (B.pi0Obj (rO B M (fun i=>!(js B M (yi B M a b) (vj B M a b) i)))))
   (t':Fin (B.pi0Obj (rO B M (fun i=>!(a i))))),
   B.restrictInc M _ t=B.restrictInc M _ t' ->
   a2 B M (yi B M a b) (vj B M a b) t=b t':=by
 intro t t' hinc;dsimp only[a2];rw[hinc];dsimp only[yi,vx,wb];have c:=B.restrictInc_mem M (fun i=>!(a i)) t'
 split
 ·rename_i h
  rw[B.restrictPre_inc];exact Bool.not_not _
 ·rename_i h;rw[c] at h;cases h
theorem pq (B:cD) (M:B.Obj)
  (a:Fin (B.pi0Obj M)->Bool)
  (b:Fin (B.pi0Obj (rO B M a))->Bool):
  ∀(t:Fin (B.pi0Obj (rO B M (yi B M (js B M a b) (a2 B M a b)))))
   (t':Fin (B.pi0Obj (rO B M a))),
   B.restrictInc M _ t=B.restrictInc M _ t' ->
   vj B M (js B M a b) (a2 B M a b) t=b t':=by
 intro t t' hinc;dsimp only[vj];rw[hinc];dsimp only[js,wb];have c:=B.restrictInc_mem M a t'
 split
 ·rw[B.restrictPre_inc]
 ·rename_i h;rw[c] at h;cases h
def ux (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj)
  (k:Fin (2^B.pi0Obj M))
  (j:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i))))):
  let c:=nC (B.pi0Obj M) k.1
  let q:=rO B M (fun i=>!(c i))
  let d:=nC (B.pi0Obj q) j.1
  let r:=yi B M c d
  let h:=vj B M c d
  let a:Fin (2^B.pi0Obj M):=wo r
  let e:nC (B.pi0Obj M) a.1=r:=q0 r
  let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>h ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) e))⟩)
  kI (cS C)
   (cO C (qo B C F G q j) (H.obj (rO B M c)))
   (cO C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i)))) (qo B C G H (rO B M (nC (B.pi0Obj M) a.1)) b)):=by
 intro c q d r h a e b;have s:nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))) b.1=
   (fun t=>h ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) e))⟩):=
  q0 _
 have p:wb B M (fun i=>!(c i)) (fun t=>!(d t))=(fun i=>!(nC (B.pi0Obj M) a.1 i)):=by rw[e];exact (z6 B M c d).symm
 let w:kI (bS B) (rO B q (fun t=>!(d t))) (rO B M (fun i=>!(nC (B.pi0Obj M) a.1 i))):=
  q2 (rC B M (fun i=>!(c i)) (fun t=>!(d t)))
   (qj (bS B) (cG (rO B M) p))
 have o:wb B M (nC (B.pi0Obj M) a.1) (fun t=>!(nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))) b.1 t))=
   p3 B M c d:=by
  have f:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (g:P1=P2)
    (R2:Fin (B.pi0Obj (rO B M P2))->Bool),
    wb B M P1 (fun t=>!(R2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) g))⟩))=
    wb B M P2 (fun t=>!(R2 t)):=by
   intro P1 P2 g R2;subst g;rfl
  rw[show (fun t=>!(nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))) b.1 t))=
    (fun t=>!(h ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) e))⟩)) from
   fE fun t=>cG (!·) (cF s t)]
  exact (f _ _ e h).trans (zr B M c d)
 let v:kI (bS B) (rO B q d)
   (rO B (rO B M (nC (B.pi0Obj M) a.1)) (fun t=>!(nC _ b.1 t))):=
  q2 (rC B M (fun i=>!(c i)) d)
   (q2 (qj (bS B) (cG (rO B M) o.symm)) (ql (rC B M (nC (B.pi0Obj M) a.1) (fun t=>!(nC _ b.1 t)))))
 have l:wb B M (nC (B.pi0Obj M) a.1) (nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))) b.1)=c:=by
  have f:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (g:P1=P2)
    (R2:Fin (B.pi0Obj (rO B M P2))->Bool),
    wb B M P1 (fun t=>R2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) g))⟩)=
    wb B M P2 R2:=by
   intro P1 P2 g R2;subst g;rfl
  rw[s];exact (f _ _ e h).trans (z7 B M c d)
 let u:kI (bS B) (rO B M c)
   (rO B (rO B M (nC (B.pi0Obj M) a.1)) (nC _ b.1)):=
  q2 (qj (bS B) (cG (rO B M) l.symm))
   (ql (rC B M (nC (B.pi0Obj M) a.1) (nC _ b.1)))
 exact q2 (aI C _ _ _)
  (qg (cM C) (zn F w) (qg (cM C) (zn G v) (zn H u)))
def qx (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj):
  C.Hom ((z9 B C (z9 B C F G) H).obj M)
   ((z9 B C F (z9 B C G H)).obj M):=
 zw C fun k:Fin (2^B.pi0Obj M) =>
  let c:=nC (B.pi0Obj M) k.1
  let e:=rO B M (fun i=>!(c i))
  C.comp
   (zw C fun j:Fin (2^B.pi0Obj e) =>
    let f:=nC (B.pi0Obj e) j.1
    let d:=yi B M c f
    let g:=vj B M c f
    let a:Fin (2^B.pi0Obj M):=wo d
    let h:nC (B.pi0Obj M) a.1=d:=q0 d
    let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>g ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) h))⟩)
    C.comp (C.inj (qo B C F (z9 B C G H) M) a)
     (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b))
      (C.comp (ux B C F G H M k j).hom
       (C.tensorHom (C.proj (qo B C F G e) j) (C.id _)))))
   (C.proj (qo B C (z9 B C F G) H M) k)
def v3 (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj):
  C.Hom ((z9 B C F (z9 B C G H)).obj M)
   ((z9 B C (z9 B C F G) H).obj M):=
 zw C fun k:Fin (2^B.pi0Obj M) =>
  let c:=nC (B.pi0Obj M) k.1
  let e:=rO B M (fun i=>!(c i))
  C.comp (C.inj (qo B C (z9 B C F G) H M) k)
   (zw C fun j:Fin (2^B.pi0Obj e) =>
    let f:=nC (B.pi0Obj e) j.1
    let d:=yi B M c f
    let g:=vj B M c f
    let a:Fin (2^B.pi0Obj M):=wo d
    let h:nC (B.pi0Obj M) a.1=d:=q0 d
    let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>g ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) h))⟩)
    C.comp (C.tensorHom (C.inj (qo B C F G e) j) (C.id _))
     (C.comp (ux B C F G H M k j).inv
      (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b))
       (C.proj (qo B C F (z9 B C G H) M) a))))
theorem yr (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj)
  (k:Fin (2^B.pi0Obj M))
  (j:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i))))):
  let c:=nC (B.pi0Obj M) k.1
  let f:=rO B M (fun i=>!(c i))
  let e:=nC (B.pi0Obj f) j.1
  let d:=yi B M c e
  let g:=vj B M c e
  let a:Fin (2^B.pi0Obj M):=wo d
  let h:nC (B.pi0Obj M) a.1=d:=q0 d
  let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>g ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) h))⟩)
  C.comp (qx B C F G H M)
   (C.comp (C.inj (qo B C (z9 B C F G) H M) k) (C.tensorHom (C.inj (qo B C F G f) j) (C.id _)))=
   C.comp (C.inj (qo B C F (z9 B C G H) M) a)
    (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (ux B C F G H M k j).hom):=by
 intro c f e d g a h b;dsimp only[qx,z9,w0];rw[qf,qq C k]
 ·rw[cA C,←cA C (C.proj _ k),pE C,iC C,qf,qq C j]
  ·rw[cA C,cA C,cA C,←tC C,pE C,iC C,tI C,cI C]
  ·intro j' hj'
   rw[cA C,cA C,cA C,←tC C,pN C _ j' j hj',
    C.tensor_zero_left,cZ C,cZ C,cZ C]
 ·intro k' hk';rw[cA C,←cA C (C.proj _ k'),pN C _ k' k hk',zC C,cZ C]
theorem vw (B:cD) (M:B.Obj)
  {k₁ k₂:Fin (2^B.pi0Obj M)}
  {j₁:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k₁.1 i))))}
  {j₂:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k₂.1 i))))}
  (o:wo (yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1))= wo (yi B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1)))
  (l:(wo (fun t=>vj B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1= (wo (fun t=>vj B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1):
  ∃ (_:k₁=k₂),j₁.1=j₂.1:=by
 have f:yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)=
   yi B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1):=by
  rw[←q0 (yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)),o,
   q0]
 have k:∀(a:Fin (B.pi0Obj (rO B M (yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)))))
   (b:Fin (B.pi0Obj (rO B M (yi B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1))))),
   a.1=b.1 ->
   vj B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1) a=
   vj B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1) b:=by
  intro a b ht
  have h1:=cF (q0 (fun t=>vj B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)
   ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩))
   ⟨a.1,lE a.2 (cG B.pi0Obj (cG (rO B M) (q0 _).symm))⟩
  have h2:=cF (q0 (fun t=>vj B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1)
   ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩))
   ⟨b.1,lE b.2 (cG B.pi0Obj (cG (rO B M) (q0 _).symm))⟩
  rw[←h1,←h2];exact cG (fun v=>(v / 2^a.1 % 2 == 1)) l |>.trans (cG (fun u=>((wo _).1 / 2^u % 2 == 1)) ht)
 have j:nC (B.pi0Obj M) k₁.1=nC (B.pi0Obj M) k₂.1:=by
  rw[←z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1),
   ←z7 B M (nC (B.pi0Obj M) k₂.1) (nC _ j₂.1)]
  have c:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (d:P1=P2)
    (R1:Fin (B.pi0Obj (rO B M P1))->Bool)
    (R2:Fin (B.pi0Obj (rO B M P2))->Bool),
    (∀ a b,a.1=b.1->R1 a=R2 b) ->
    wb B M P1 R1=wb B M P2 R2:=by
   intro P1 P2 d R1 R2 hR;subst d;funext i;dsimp only[wb];split
   ·exact hR _ _ rfl
   ·rfl
  exact c _ _ f _ _ k
 have g:k₁=k₂:=by rw[←q7 k₁,←q7 k₂,j]
 refine ⟨g,?_⟩;subst g;have h:nC (B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k₁.1 i)))) j₁.1=
   nC (B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k₁.1 i)))) j₂.1:=by
  funext t;have h1:=ko B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)
   ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)).symm i))))⟩ t
   (by
    have c:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (d:P1=P2) (u:Fin (B.pi0Obj (rO B M P2))),
      B.restrictInc M P1 ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) d.symm))⟩=
      B.restrictInc M P2 u:=by
     intro P1 P2 d u;subst d;rfl
    exact c _ _ (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)) i)) t)
  have h2:=ko B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)
   ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)).symm i))))⟩ t
   (by
    have c:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (d:P1=P2) (u:Fin (B.pi0Obj (rO B M P2))),
      B.restrictInc M P1 ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) d.symm))⟩=
      B.restrictInc M P2 u:=by
     intro P1 P2 d u;subst d;rfl
    exact c _ _ (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)) i)) t)
  rw[←h1,←h2];dsimp only[a2];have e:B.restrictInc M (fun i=>!(js B M (yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)) (vj B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)) i))
    ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)).symm i))))⟩=
   B.restrictInc M (fun i=>!(js B M (yi B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)) (vj B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)) i))
    ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)).symm i))))⟩:=by
   have c:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (d:P1=P2) (u:Fin (B.pi0Obj (rO B M P2))),
     B.restrictInc M P1 ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) d.symm))⟩=
     B.restrictInc M P2 u:=by
    intro P1 P2 d u;subst d;rfl
   exact (c _ _ (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₁.1)) i)) t).trans
    (c _ _ (fE fun i=>cG (!·) (cF (z7 B M (nC (B.pi0Obj M) k₁.1) (nC _ j₂.1)) i)) t).symm
  rw[e,f]
 exact cG Fin.val ((q7 j₁).symm.trans ((cG wo h).trans (q7 j₂)))
theorem j6 (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj)
  (k:Fin (2^B.pi0Obj M))
  (j:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i))))):
  let l:=nC (B.pi0Obj M) k.1
  let g:=rO B M (fun i=>!(l i))
  let q:=nC (B.pi0Obj g) j.1
  let p:=yi B M l q
  let r:=vj B M l q
  let a:Fin (2^B.pi0Obj M):=wo p
  let s:nC (B.pi0Obj M) a.1=p:=q0 p
  let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>r ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) s))⟩)
  C.comp (v3 B C F G H M)
   (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)))=
   C.comp (C.inj (qo B C (z9 B C F G) H M) k)
    (C.comp (C.tensorHom (C.inj (qo B C F G g) j) (C.id _)) (ux B C F G H M k j).inv):=by
 intro l g q p r a s b;dsimp only[v3]
 erw[qf,qq C k]
 ·erw[cA C,qf,qq C j]
  ·simp only[cA C]
   erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
    pE C,iC C,←tC C,iC C,pE C,tI C,cI C]
   rfl
  ·intro j' hj'
   by_cases c:wo (yi B M l (nC (B.pi0Obj g) j'.1))=a
   ·have f:(wo (fun t=>vj B M l (nC (B.pi0Obj g) j'.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1≠b.1:=by
     intro hbe
     have:=vw B M (k₁:=k) (k₂:=k) (j₁:=j') (j₂:=j) c hbe
     exact hj' (fZ this.2)
    have d:∀(a':Fin (2^B.pi0Obj M)) (c:a'=a)
      (b':Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a'.1))))
      (o:b'.1≠b.1)
      (u:C.Hom (cO C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1)) b')) (qo B C (z9 B C F G) H M k)),
      C.comp (C.comp u (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1))) b')) (C.proj (qo B C F (z9 B C G H) M) a')))
       (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)))=
      C.zeroHom _ _:=by
     intro a' c;subst c;intro b' o u
     erw[cA C u,cA C (C.tensorHom (C.id _) (C.proj _ b')),
      ←cA C (C.proj _ a),pE C,iC C,
      ←tC C,pN C _ b' b (fun h=>o (cG Fin.val h)),
      C.tensor_zero_right,cZ C]
    have e:=d _ c _ f
     (C.comp (C.tensorHom (C.inj (qo B C F G g) j') (C.id _)) (ux B C F G H M k j').inv)
    erw[←cA C (C.tensorHom (C.inj (qo B C F G g) j') (C.id _)) (ux B C F G H M k j').inv]
    exact e
   ·simp only[cA C]
    erw[cA C (C.tensorHom (C.id _) _),←cA C (C.proj _ _),
     pN C _ _ a c,zC C,cZ C,cZ C,cZ C]
 ·intro k' hk'
  erw[cA C,qf]
  have v:∀ j':Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))),
    C.comp
     (C.comp (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _)) (C.comp (ux B C F G H M k' j').inv (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) (wo (yi B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1))).1))) _)) (C.proj (qo B C F (z9 B C G H) M) (wo (yi B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1)))))))
     (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)))=
    C.zeroHom _ _:=by
   intro j'
   by_cases c:wo (yi B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1))=a
   ·have f:(wo (fun t=>vj B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1≠b.1:=by
     intro hbe
     have:=vw B M (k₁:=k') (k₂:=k) (j₁:=j') (j₂:=j) c hbe
     exact hk' this.1
    have d:∀(a':Fin (2^B.pi0Obj M)) (c:a'=a)
      (b':Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a'.1))))
      (o:b'.1≠b.1)
      (u:C.Hom (cO C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1)) b')) (qo B C (z9 B C F G) H M k')),
      C.comp (C.comp u (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1))) b')) (C.proj (qo B C F (z9 B C G H) M) a')))
       (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)))=
      C.zeroHom _ _:=by
     intro a' c;subst c;intro b' o u
     erw[cA C u,cA C (C.tensorHom (C.id _) (C.proj _ b')),
      ←cA C (C.proj _ a),pE C,iC C,
      ←tC C,pN C _ b' b (fun h=>o (cG Fin.val h)),
      C.tensor_zero_right,cZ C]
    have e:=d _ c _ f
     (C.comp (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _)) (ux B C F G H M k' j').inv)
    erw[←cA C (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _)) (ux B C F G H M k' j').inv]
    exact e
   ·simp only[cA C]
    erw[cA C (C.tensorHom (C.id _) _),←cA C (C.proj _ _),
     pN C _ _ a c,zC C,cZ C,cZ C,cZ C]
  exact (cG (C.comp _) ((qh C v).trans (y0 C _ (fun _=>rfl)))).trans (cZ C _)
def ke (B:cD) (C:sA)
  (F G H:sF B.toSymMonCat C.toSymMonCat) (M:B.Obj):
  kI C.toSmallCat
   ((z9 B C (z9 B C F G) H).obj M)
   ((z9 B C F (z9 B C G H)).obj M) where
 hom:=qx B C F G H M
 inv:=v3 B C F G H M
 hom_inv:=by
  apply kk C (qo B C (z9 B C F G) H M);intro k;apply a9 C (qo B C F G (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) _;intro j;refine (C.comp_assoc _ _ _).trans ((C.comp_assoc _ _ _).trans ?_)
  erw[yr,←C.comp_assoc (C.inj _ _),←C.comp_assoc (v3 B C F G H M),j6,
   C.comp_assoc,C.comp_assoc,(ux B C F G H M k j).hom_inv,C.comp_id,C.id_comp]
  rfl
 inv_hom:=by
  apply kk C (qo B C F (z9 B C G H) M);intro a;apply ad C _ (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a.1)));intro b
  let c:=nC (B.pi0Obj M) a.1
  let d:=nC (B.pi0Obj (B.restrictObj M c)) b.1
  let k:Fin (2^B.pi0Obj M):=wo (js B M c d)
  have r:nC (B.pi0Obj M) k.1=js B M c d:=q0 _
  let j:Fin (2^B.pi0Obj (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i)))):=wo (fun t=>a2 B M c d ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF r i))))⟩)
  have J:nC (B.pi0Obj (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) j.1=
    (fun t=>a2 B M c d ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF r i))))⟩):=
   q0 _
  have e:wo (yi B M (nC (B.pi0Obj M) k.1) (nC _ j.1))=a:=by
   have l:yi B M (nC (B.pi0Obj M) k.1) (nC _ j.1)=c:=by
    have p:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (g:P1=P2)
      (R2:Fin (B.pi0Obj (B.restrictObj M (fun i=>!(P2 i))))->Bool),
      yi B M P1 (fun t=>R2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF g i))))⟩)=
      yi B M P2 R2:=by
     intro P1 P2 g R2;subst g;rfl
    rw[J];exact (p _ _ r (a2 B M c d)).trans (uf B M c d)
   rw[l];exact q7 a
  have z:(wo (fun t=>vj B M (nC (B.pi0Obj M) k.1) (nC _ j.1)
    ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (q0 _)))⟩)).1=b.1:=by
   have h:∀(t:Fin (B.pi0Obj (B.restrictObj M (nC (B.pi0Obj M) (wo (yi B M (nC (B.pi0Obj M) k.1) (nC _ j.1))).1))))
     (t':Fin (B.pi0Obj (B.restrictObj M c))),t.1=t'.1 ->
     vj B M (nC (B.pi0Obj M) k.1) (nC _ j.1)
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (q0 _)))⟩=d t':=by
    intro t t' ht;have p:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (g:P1=P2)
      (R2:Fin (B.pi0Obj (B.restrictObj M (fun i=>!(P2 i))))->Bool)
      (u1:Fin (B.pi0Obj (B.restrictObj M (yi B M P1 (fun t=>R2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF g i))))⟩)))))
      (u2:Fin (B.pi0Obj (B.restrictObj M (yi B M P2 R2)))),
      u1.1=u2.1 ->
      vj B M P1 (fun t=>R2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF g i))))⟩) u1=
      vj B M P2 R2 u2:=by
     intro P1 P2 g R2 u1 u2 hu;subst g;rw[fZ hu]
    have E:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (g:P1=P2)
      (u1:Fin (B.pi0Obj (B.restrictObj M P1))) (u2:Fin (B.pi0Obj (B.restrictObj M P2))),
      u1.1=u2.1->B.restrictInc M P1 u1=B.restrictInc M P2 u2:=by
     intro P1 P2 g u1 u2 hu;subst g;rw[fZ hu]
    have N:yi B M (nC (B.pi0Obj M) k.1) (nC _ j.1)=c:=by rw[←q0 (yi B M (nC (B.pi0Obj M) k.1) (nC _ j.1)),e]
    have s:t.1<B.pi0Obj (B.restrictObj M (yi B M (js B M c d) (a2 B M c d))):=by rw[uf];exact ht ▸ t'.2
    have o:vj B M (nC (B.pi0Obj M) k.1) (nC _ j.1)
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (B.restrictObj M) (q0 _)))⟩=
     vj B M (js B M c d) (a2 B M c d) ⟨t.1,s⟩:=by
     have y:∀(R1:Fin (B.pi0Obj (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i))))->Bool)
       (L:R1=fun u=>a2 B M c d ⟨u.1,lE u.2 (cG B.pi0Obj (cG (B.restrictObj M) (fE fun i=>cG (!·) (cF r i))))⟩)
       (u1:Fin (B.pi0Obj (B.restrictObj M (yi B M (nC (B.pi0Obj M) k.1) R1)))),
       u1.1=t.1 ->
       vj B M (nC (B.pi0Obj M) k.1) R1 u1=vj B M (js B M c d) (a2 B M c d) ⟨t.1,s⟩:=by
      intro R1 L u1 hu1;subst L;exact p _ _ r (a2 B M c d) u1 ⟨t.1,s⟩ hu1
     exact y _ J _ rfl
    rw[o];exact pq B M c d ⟨t.1,s⟩ t' (E _ _ (uf B M c d) ⟨t.1,s⟩ t' ht)
   have D:∀(a':Fin (2^B.pi0Obj M)) (A:a'=a)
     (f:Fin (B.pi0Obj (B.restrictObj M (nC (B.pi0Obj M) a'.1)))->Bool),
     (∀ t t',t.1=t'.1->f t=d t')->(wo f).1=b.1:=by
    intro a' A;subst A;intro f hf;have I:f=d:=fE fun t=>hf t t rfl;rw[I];exact cG Fin.val (q7 b)
   exact D _ e _ h
  have v:∀(a':Fin (2^B.pi0Obj M)) (A:a'=a)
    (b':Fin (2^B.pi0Obj (B.restrictObj M (nC (B.pi0Obj M) a'.1)))) (K:b'.1=b.1)
    (sIso:kI C.toSmallCat (C.tensorObj (qo B C F G (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i))) j) (H.obj (B.restrictObj M (nC (B.pi0Obj M) k.1)))) (C.tensorObj (F.obj (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a'.1)) b')))
    (w:C.comp (v3 B C F G H M) (C.comp (C.inj (qo B C F (z9 B C G H) M) a') (C.tensorHom (C.id _) (C.inj (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a'.1))) b')))= C.comp (C.inj (qo B C (z9 B C F G) H M) k) (C.comp (C.tensorHom (C.inj (qo B C F G (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) j) (C.id _)) sIso.inv))
    (x:C.comp (qx B C F G H M) (C.comp (C.inj (qo B C (z9 B C F G) H M) k) (C.tensorHom (C.inj (qo B C F G (B.restrictObj M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) j) (C.id _)))= C.comp (C.inj (qo B C F (z9 B C G H) M) a') (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a'.1))) b')) sIso.hom)),
    C.comp (C.comp (qx B C F G H M) (v3 B C F G H M))
     (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a.1))) b)))=
    C.comp (C.id _)
     (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.tensorHom (C.id _) (C.inj (qo B C G H (B.restrictObj M (nC (B.pi0Obj M) a.1))) b))):=by
   intro a' A;subst A;intro b' K;have q:b'=b:=fZ K;subst q;intro sIso w x;refine (C.comp_assoc _ _ _).trans ?_
   erw[w,←C.comp_assoc (C.inj _ k),←C.comp_assoc (qx B C F G H M),x,
    C.comp_assoc,C.comp_assoc,sIso.inv_hom,C.comp_id,C.id_comp]
   rfl
  exact (C.comp_assoc _ _ _).trans ((v _ e _ z (ux B C F G H M k j) (j6 B C F G H M k j) (yr B C F G H M k j)).trans (C.comp_assoc _ _ _).symm)
theorem wc (B:cD)
  (P:Fin (B.pi0Obj B.unitObj)->Bool):
  B.pi0Obj (rO B B.unitObj P)=0:=by
 cases h : B.pi0Obj (rO B B.unitObj P) with
 |zero=>rfl
 |succ n =>
  have k:=B.restrictInc B.unitObj P ⟨0,by rw[h];exact Nat.zero_lt_succ n⟩;exact eQ (B.pi0Obj_unit ▸ k)
theorem y7 (B:cD)
  (b a:Fin (B.pi0Obj B.unitObj)->Bool):b=a:=
 fE fun i=>eQ (B.pi0Obj_unit ▸ i)
theorem u3 (C:SymMonCat):
  C.comp (mI C (mU C) (mU C) (mU C)).hom
   (C.comp (C.tensorHom (mL C (mU C)).inv (C.id (mU C))) (mL C (mU C)).inv)=
  C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).inv)
   (mL C (mU C)).inv:=by
 have a:C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).hom)
   (mI C (mU C) (mU C) (mU C)).hom=
   C.tensorHom (mR C (mU C)).hom (C.id (mU C)):=
  C.triangle (mU C) (mU C)
 have b:(mL C (mU C)).hom=(mR C (mU C)).hom:=za C
 have h1:C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).hom)
   (C.comp (mI C (mU C) (mU C) (mU C)).hom (C.tensorHom (mL C (mU C)).inv (C.id (mU C))))=
   C.id (mO C (mU C) (mU C)):=by
  rw[←mA C,a,←b,←mT C,(mL C (mU C)).inv_hom,mE C,mK C]
 have h2:C.comp (mI C (mU C) (mU C) (mU C)).hom
   (C.tensorHom (mL C (mU C)).inv (C.id (mU C)))=
   C.tensorHom (C.id (mU C)) (mL C (mU C)).inv:=by
  calc C.comp (mI C (mU C) (mU C) (mU C)).hom
        (C.tensorHom (mL C (mU C)).inv (C.id (mU C)))
      = C.comp (C.id _) (C.comp (mI C (mU C) (mU C) (mU C)).hom (C.tensorHom (mL C (mU C)).inv (C.id (mU C)))):=(mD C _).symm
    _=C.comp (C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).inv) (C.tensorHom (C.id (mU C)) (mL C (mU C)).hom))
          (C.comp (mI C (mU C) (mU C) (mU C)).hom (C.tensorHom (mL C (mU C)).inv (C.id (mU C)))):=by
        rw[←mT C,mE C (C.id (mU C)),(mL C (mU C)).hom_inv,mK C]
    _=C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).inv)
          (C.comp (C.tensorHom (C.id (mU C)) (mL C (mU C)).hom) (C.comp (mI C (mU C) (mU C) (mU C)).hom (C.tensorHom (mL C (mU C)).inv (C.id (mU C))))):=mA C _ _ _
    _=C.tensorHom (C.id (mU C)) (mL C (mU C)).inv:=by rw[h1,mE C]
 rw[←mA C,h2]
theorem vr (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (P:Fin (B.pi0Obj B.unitObj)->Bool):
  let l:=y5 B
  let e:=nC (B.pi0Obj B.unitObj) l.1
  let o:Fin (2^B.pi0Obj (rO B B.unitObj P)):=⟨0,by rw[wc B P];decide⟩
  let b:=nC (B.pi0Obj (rO B B.unitObj P)) o.1
  C.comp (zf B C F G (B.restrictUnitIso P).inv) (C.inj (qo B C F G B.unitObj) l)=
   C.comp (C.inj (qo B C F G (rO B B.unitObj P)) o)
    (C.tensorHom (F.map (B.comp (rC B B.unitObj P (fun t=>!(b t))).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P (fun t=>!(b t)))).inv (B.restrictUnitIso (fun i=>!(e i))).hom))) (G.map (B.comp (rC B B.unitObj P b).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P b)).inv (B.restrictUnitIso e).hom)))):=by
 intro l e o b;have A:B.pi0Mor (B.restrictUnitIso P).hom=B.pi0Obj (rO B B.unitObj P):=by rw[B.pi0Mor_restrictUnit P,wc B P]
 have w:∀ i:Fin (B.pi0Obj (rO B B.unitObj P)),
   (B.srcMap (B.restrictUnitIso P).hom i).1=i.1:=fun i =>
  eQ (wc B P ▸ i)
 have y:=w8 B C F G (B.restrictUnitIso P).hom A w o
 let d:Fin (B.pi0Mor (B.restrictUnitIso P).hom)->Bool:=fun c=>nC (B.pi0Obj (rO B B.unitObj P)) o.1 ⟨c.1,A ▸ c.2⟩
 have s:wo (fun j=>d (B.tgtMap (B.restrictUnitIso P).hom j))=l:=v4 B _;have hT_eq:(fun j=>d (B.tgtMap (B.restrictUnitIso P).hom j))=e:=y7 B _ _;have a:∀(R:Fin (B.pi0Obj (rO B B.unitObj P))->Bool)
   (Q:Fin (B.pi0Mor (B.restrictUnitIso P).hom)->Bool)
   (P1:Fin (B.pi0Obj B.unitObj)->Bool)
   (z:(fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k))=R)
   (f:(fun j=>Q (B.tgtMap (B.restrictUnitIso P).hom j))=P1),
   B.comp
    (homCast (C:=bS B) (cG (rO B (rO B B.unitObj P)) z) (cG (rO B B.unitObj) f) (B.restrictMor (B.restrictUnitIso P).hom Q))
    (B.comp (rC B B.unitObj P R).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P R)).inv (B.restrictUnitIso P1).hom))=
   B.id (rO B B.unitObj P1):=by
  intro R Q P1 z f;subst z;subst f;rw[q1];have J:=B.restrictComp_unit P (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k)) Q;have p:B.comp (B.restrictUnitIso (fun j=>Q (B.tgtMap (B.restrictUnitIso P).hom j))).hom
    (B.restrictMor (B.restrictUnitIso P).hom Q)=
   B.comp (B.restrictUnitIso (wb B B.unitObj P (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k)))).hom
    (rC B B.unitObj P (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k))).hom:=by
   have I:homCast (C:=bS B)
     (cG (rO B (rO B B.unitObj P)) (fE fun k=>eQ (B.pi0Obj_unit ▸ B.restrictInc B.unitObj P k))) rfl
     (B.restrictMor (B.restrictUnitIso P).hom Q)=B.restrictMor (B.restrictUnitIso P).hom Q:=by
    have:(fE fun k=>eQ (B.pi0Obj_unit ▸ B.restrictInc B.unitObj P k): (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k))=(fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k)))=rfl:=rfl
    rw[this];exact q1 _
   rw[←I];exact J.symm
  have x:B.restrictMor (B.restrictUnitIso P).hom Q=
    B.comp (B.restrictUnitIso (fun j=>Q (B.tgtMap (B.restrictUnitIso P).hom j))).inv
     (B.comp (B.restrictUnitIso (wb B B.unitObj P (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k)))).hom (rC B B.unitObj P (fun k=>Q (B.srcMap (B.restrictUnitIso P).hom k))).hom):=by
   calc B.restrictMor (B.restrictUnitIso P).hom Q
       = B.comp (B.id _) (B.restrictMor (B.restrictUnitIso P).hom Q):=(bI B _).symm
     _=B.comp (B.comp (B.restrictUnitIso _).inv (B.restrictUnitIso _).hom) (B.restrictMor (B.restrictUnitIso P).hom Q):=by rw[(B.restrictUnitIso _).hom_inv]
     _=B.comp (B.restrictUnitIso _).inv (B.comp (B.restrictUnitIso _).hom (B.restrictMor (B.restrictUnitIso P).hom Q)):=bA B _ _ _
     _=_:=by rw[p]
  rw[x];erw[bA B (B.restrictUnitIso _).inv,bA B (B.restrictUnitIso _).hom,←bA B (rC B _ _ _).hom,
   (rC B _ _ _).inv_hom,bI B,←bA B (B.restrictUnitIso _).hom,
   (B.restrictUnitIso _).inv_hom,bI B,(B.restrictUnitIso _).hom_inv]
 have h:C.comp (zf B C F G (B.restrictUnitIso P).hom)
   (C.comp (C.inj (qo B C F G (rO B B.unitObj P)) o) (C.tensorHom (F.map (B.comp (rC B B.unitObj P (fun t=>!(b t))).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P (fun t=>!(b t)))).inv (B.restrictUnitIso (fun i=>!(e i))).hom))) (G.map (B.comp (rC B B.unitObj P b).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P b)).inv (B.restrictUnitIso e).hom)))))=
   C.inj (qo B C F G B.unitObj) l:=by
  rw[←cA C,y];have r:∀(b1:Fin (2^B.pi0Obj B.unitObj)) (D:b1=l)
    (q:(fun i=>d (B.srcMap (B.restrictUnitIso P).hom i))=b)
    (f:(fun j=>d (B.tgtMap (B.restrictUnitIso P).hom j))=nC (B.pi0Obj B.unitObj) b1.1),
    C.comp
     (C.comp (C.inj (qo B C F G B.unitObj) b1) (homCast (C:=cS C) (cG (qs B C F G (rO B B.unitObj P)) q) (cG (qs B C F G B.unitObj) f) (C.tensorHom (F.map (B.restrictMor (B.restrictUnitIso P).hom (fun c=>!(d c)))) (G.map (B.restrictMor (B.restrictUnitIso P).hom d)))))
     (C.tensorHom (F.map (B.comp (rC B B.unitObj P (fun t=>!(b t))).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P (fun t=>!(b t)))).inv (B.restrictUnitIso (fun i=>!(e i))).hom))) (G.map (B.comp (rC B B.unitObj P b).inv (B.comp (B.restrictUnitIso (wb B B.unitObj P b)).inv (B.restrictUnitIso e).hom))))=
    C.inj (qo B C F G B.unitObj) l:=by
   intro b1 D;subst D;intro q f;have H:(fun k=>!(d (B.srcMap (B.restrictUnitIso P).hom k)))=(fun t=>!(b t)):=fE fun k=>cG (!·) (cF q k)
   have E:(fun j=>!(d (B.tgtMap (B.restrictUnitIso P).hom j)))=(fun i=>!(e i)):=y7 B _ _
   rw[cA C];have L:=a (fun t=>!(b t)) (fun c=>!(d c)) (fun i=>!(e i)) H E;have K:=a b d e q f;have g:homCast (C:=cS C)
     (cG (qs B C F G (rO B B.unitObj P)) q)
     (cG (qs B C F G B.unitObj) f)
     (C.tensorHom (F.map (B.restrictMor (B.restrictUnitIso P).hom (fun c=>!(d c)))) (G.map (B.restrictMor (B.restrictUnitIso P).hom d)))=
    C.tensorHom
     (F.map (homCast (C:=bS B) (cG (rO B (rO B B.unitObj P)) H) (cG (rO B B.unitObj) E) (B.restrictMor (B.restrictUnitIso P).hom (fun c=>!(d c)))))
     (G.map (homCast (C:=bS B) (cG (rO B (rO B B.unitObj P)) q) (cG (rO B B.unitObj) f) (B.restrictMor (B.restrictUnitIso P).hom d))):=by
    have h1:∀(P1 P2:Fin (B.pi0Obj (rO B B.unitObj P))->Bool) (e1:P1=P2)
      (Q1 Q2:Fin (B.pi0Obj B.unitObj)->Bool) (e2:Q1=Q2)
      (u:B.Hom (rO B (rO B B.unitObj P) (fun t=>!(P1 t))) (rO B B.unitObj (fun i=>!(Q1 i))))
      (v:B.Hom (rO B (rO B B.unitObj P) P1) (rO B B.unitObj Q1)),
      homCast (C:=cS C)
       (cG (qs B C F G (rO B B.unitObj P)) e1)
       (cG (qs B C F G B.unitObj) e2)
       (C.tensorHom (F.map u) (G.map v))=
      C.tensorHom
       (F.map (homCast (C:=bS B) (cG (rO B (rO B B.unitObj P)) (fE fun k=>cG (!·) (cF e1 k))) (cG (rO B B.unitObj) (fE fun j=>cG (!·) (cF e2 j))) u))
       (G.map (homCast (C:=bS B) (cG (rO B (rO B B.unitObj P)) e1) (cG (rO B B.unitObj) e2) v)):=by
     intro P1 P2 e1;subst e1;intro Q1 Q2 e2;subst e2;intro u v;rw[q1,q1,q1]
    exact h1 _ _ q _ _ f _ _
   rw[g,←tC C,←F.map_comp,←G.map_comp,L,K,F.map_id,G.map_id,tI C,cI C]
  exact r _ s (fE fun i=>eQ (wc B P ▸ i)) (q0 _).symm
 calc C.comp (zf B C F G (B.restrictUnitIso P).inv) (C.inj (qo B C F G B.unitObj) l)
     = C.comp (zf B C F G (B.restrictUnitIso P).inv)
         (C.comp (zf B C F G (B.restrictUnitIso P).hom) (C.comp (C.inj (qo B C F G (rO B B.unitObj P)) o) _)):=by rw[h]
   _=C.comp (C.comp (zf B C F G (B.restrictUnitIso P).inv) (zf B C F G (B.restrictUnitIso P).hom))
         (C.comp (C.inj (qo B C F G (rO B B.unitObj P)) o) _):=(cA C _ _ _).symm
   _=_:=by rw[←pl,(B.restrictUnitIso P).hom_inv,pz,iC C]
theorem po (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)):
  C.comp (qx B C F G H B.unitObj) (z9 B C (z9 B C F G) H).unitIso.hom=
   (z9 B C F (z9 B C G H)).unitIso.hom:=by
 let d:=y5 B
 let a:=nC (B.pi0Obj B.unitObj) d.1
 let s:=rO B B.unitObj (fun i=>!(a i))
 let J:Fin (2^B.pi0Obj s):=⟨0,by rw[wc B];decide⟩
 let b:=nC (B.pi0Obj s) J.1
 let k:Fin (2^B.pi0Obj (rO B B.unitObj a)):=⟨0,by rw[wc B];decide⟩
 let c:=nC (B.pi0Obj (rO B B.unitObj a)) k.1
 change C.comp (qx B C F G H B.unitObj) (wf B C (z9 B C F G) H).hom=
  (wf B C F (z9 B C G H)).hom
 dsimp only[wf,q2,qg,zn,ql];change C.comp (qx B C F G H B.unitObj)
   (C.comp (C.comp (C.inj (qo B C (z9 B C F G) H B.unitObj) d) (C.tensorHom (C.comp (zf B C F G (rU B (fun i=>!(a i))).inv) (wf B C F G).hom) (C.comp (H.map (rU B a).inv) (uS H).hom))) (lU C (cU C)).inv)=
  C.comp (C.comp (C.inj (qo B C F (z9 B C G H) B.unitObj) d) (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (zf B C G H (rU B a).inv) (wf B C G H).hom)))
   (lU C (cU C)).inv
 dsimp only[wf,q2,qg,zn,ql];simp only[cA C];have r:=vr B C F G (fun i=>!(a i));have q:=vr B C G H a;have j:C.comp
   (C.tensorHom (C.comp (zf B C F G (rU B (fun i=>!(a i))).inv) (C.inj (qo B C F G B.unitObj) d)) (C.id _))
   (C.tensorHom (C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (G.map (rU B a).inv) (uS G).hom)) (lU C (cU C)).inv) (C.comp (H.map (rU B a).inv) (uS H).hom))=
   C.tensorHom
    (C.comp (zf B C F G (rU B (fun i=>!(a i))).inv) (C.comp (C.inj (qo B C F G B.unitObj) d) (C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (G.map (rU B a).inv) (uS G).hom)) (lU C (cU C)).inv)))
    (C.comp (H.map (rU B a).inv) (uS H).hom):=by
  rw[←tC C,iC C,cA C]
 erw[←j,r,←iC C (C.id (H.obj (rO B B.unitObj a))),tC C (C.inj (qo B C F G s) J) _ (C.id _) (C.id _)]
 simp only[cA C]
 erw[←cA C (C.inj (qo B C (z9 B C F G) H B.unitObj) d),
  ←cA C (qx B C F G H B.unitObj),
  ←cA C (qx B C F G H B.unitObj),
  yr B C F G H B.unitObj d J]
 have g:C.comp
   (C.tensorHom (C.id _) (C.comp (zf B C G H (rU B a).inv) (C.inj (qo B C G H B.unitObj) d)))
   (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (C.tensorHom (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom) (C.comp (H.map (rU B a).inv) (uS H).hom)) (lU C (cU C)).inv))=
   C.tensorHom
    (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom)
    (C.comp (zf B C G H (rU B a).inv) (C.comp (C.inj (qo B C G H B.unitObj) d) (C.comp (C.tensorHom (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom) (C.comp (H.map (rU B a).inv) (uS H).hom)) (lU C (cU C)).inv))):=by
  rw[←tC C,iC C,cA C]
 erw[←g,q,←iC C (C.id (F.obj (rO B B.unitObj (fun i=>!(a i))))),tC C (C.id _) (C.id _) (C.inj (qo B C G H (rO B B.unitObj a)) k)]
 have y:wo (yi B B.unitObj a b)=d:=v4 B _;have x:(wo (fun t=>vj B B.unitObj a b ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B B.unitObj) (q0 _)))⟩)).1=k.1:=by
  have hlt:(wo (fun t=>vj B B.unitObj a b ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B B.unitObj) (q0 _)))⟩)).1<1:=lE (wo _).2 (by rw[wc B])
  dsimp only[k];omega
 have w:∀(a1:Fin (2^B.pi0Obj B.unitObj)) (L:a1=d)
   (b1:Fin (2^B.pi0Obj (rO B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1))))
   (K:b1.1=k.1),
   let v:kI (bS B) (rO B s (fun t=>!(b t))) (rO B B.unitObj (fun i=>!(nC (B.pi0Obj B.unitObj) a1.1 i))):=
    q2 (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t)))
     (qj (bS B) (cG (rO B B.unitObj) (y7 B _ _)))
   let I:kI (bS B) (rO B s b) (rO B (rO B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1)) (fun t=>!(nC _ b1.1 t))):=
    q2 (rC B B.unitObj (fun i=>!(a i)) b)
     (q2 (qj (bS B) (cG (rO B B.unitObj) (y7 B _ _))) (ql (rC B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1) (fun t=>!(nC _ b1.1 t)))))
   let E:kI (bS B) (rO B B.unitObj a) (rO B (rO B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1)) (nC _ b1.1)):=
    q2 (qj (bS B) (cG (rO B B.unitObj) (y7 B _ _)))
     (ql (rC B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1) (nC _ b1.1)))
   C.comp (C.inj (qo B C F (z9 B C G H) B.unitObj) a1)
    (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B B.unitObj (nC (B.pi0Obj B.unitObj) a1.1))) b1)) (C.comp (C.tensorHom (F.map v.hom) (C.tensorHom (G.map I.hom) (H.map E.hom))) (C.comp (aI C _ _ _).hom (C.comp (C.tensorHom (C.tensorHom (F.map (B.comp (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t))).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) (fun t=>!(b t)))).inv (rU B (fun i=>!(a i))).hom))) (G.map (B.comp (rC B B.unitObj (fun i=>!(a i)) b).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) b)).inv (rU B a).hom)))) (C.id _)) (C.comp (C.tensorHom (C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (G.map (rU B a).inv) (uS G).hom)) (lU C (cU C)).inv) (C.comp (H.map (rU B a).inv) (uS H).hom)) (lU C (cU C)).inv)))))=
   C.comp (C.inj (qo B C F (z9 B C G H) B.unitObj) d)
    (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B B.unitObj a)) k)) (C.comp (C.tensorHom (C.id _) (C.tensorHom (G.map (B.comp (rC B B.unitObj a (fun t=>!(c t))).inv (B.comp (rU B (wb B B.unitObj a (fun t=>!(c t)))).inv (rU B (fun i=>!(a i))).hom))) (H.map (B.comp (rC B B.unitObj a c).inv (B.comp (rU B (wb B B.unitObj a c)).inv (rU B a).hom))))) (C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (C.tensorHom (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom) (C.comp (H.map (rU B a).inv) (uS H).hom)) (lU C (cU C)).inv)) (lU C (cU C)).inv))):=by
  intro a1 L;subst L;intro b1 K;have p:b1=k:=fZ K;subst p;intro v I E;apply cG (C.comp (C.inj (qo B C F (z9 B C G H) B.unitObj) d));apply cG (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B B.unitObj a)) k)));have o:C.comp
    (C.tensorHom (C.tensorHom (F.map (B.comp (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t))).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) (fun t=>!(b t)))).inv (rU B (fun i=>!(a i))).hom))) (G.map (B.comp (rC B B.unitObj (fun i=>!(a i)) b).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) b)).inv (rU B a).hom)))) (C.id _))
    (C.tensorHom (C.comp (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (G.map (rU B a).inv) (uS G).hom)) (lU C (cU C)).inv) (C.comp (H.map (rU B a).inv) (uS H).hom))=
   C.comp
    (C.tensorHom (C.tensorHom (C.comp (F.map (B.comp (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t))).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) (fun t=>!(b t)))).inv (rU B (fun i=>!(a i))).hom))) (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom)) (C.comp (G.map (B.comp (rC B B.unitObj (fun i=>!(a i)) b).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) b)).inv (rU B a).hom))) (C.comp (G.map (rU B a).inv) (uS G).hom))) (C.comp (H.map (rU B a).inv) (uS H).hom))
    (C.tensorHom (lU C (cU C)).inv (C.id (cU C))):=by
   rw[←tC C,iC C,←cA C,←tC C,←tC C,cI C]
  have l:C.comp
    (C.tensorHom (C.id _) (C.tensorHom (G.map (B.comp (rC B B.unitObj a (fun t=>!(c t))).inv (B.comp (rU B (wb B B.unitObj a (fun t=>!(c t)))).inv (rU B (fun i=>!(a i))).hom))) (H.map (B.comp (rC B B.unitObj a c).inv (B.comp (rU B (wb B B.unitObj a c)).inv (rU B a).hom)))))
    (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.comp (C.tensorHom (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom) (C.comp (H.map (rU B a).inv) (uS H).hom)) (lU C (cU C)).inv))=
   C.comp
    (C.tensorHom (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom) (C.tensorHom (C.comp (G.map (B.comp (rC B B.unitObj a (fun t=>!(c t))).inv (B.comp (rU B (wb B B.unitObj a (fun t=>!(c t)))).inv (rU B (fun i=>!(a i))).hom))) (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom)) (C.comp (H.map (B.comp (rC B B.unitObj a c).inv (B.comp (rU B (wb B B.unitObj a c)).inv (rU B a).hom))) (C.comp (H.map (rU B a).inv) (uS H).hom))))
    (C.tensorHom (C.id (cU C)) (lU C (cU C)).inv):=by
   rw[←tC C,iC C,←cA C,←tC C,←tC C,cI C]
  rw[←cA C (C.tensorHom (C.tensorHom _ _) (C.id _)),o,
   ←cA C (C.tensorHom (C.id _) (C.tensorHom _ _)),l]
  simp only[cA C]
  rw[←cA C (aI C _ _ _).hom (C.tensorHom (C.tensorHom _ _) _),C.assoc_nat,
   cA C,←cA C (C.tensorHom (F.map v.hom) _),←tC C,←tC C]
  have D:C.comp (F.map v.hom)
    (C.comp (F.map (B.comp (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t))).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) (fun t=>!(b t)))).inv (rU B (fun i=>!(a i))).hom))) (C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom))=
    C.comp (F.map (rU B (fun i=>!(a i))).inv) (uS F).hom:=by
   rw[←cA C (F.map v.hom),←F.map_comp,←cA C (F.map _),←F.map_comp];apply cG (fun u=>C.comp (F.map u) (uS F).hom);dsimp only[v,q2,qj];have f:∀(P1 P2:Fin (B.pi0Obj B.unitObj)->Bool) (h:P1=P2)
     (e:kI (bS B) (rO B s (fun t=>!(b t))) (rO B B.unitObj P1)),
     B.comp (B.comp (homCast (C:=bS B) rfl (cG (rO B B.unitObj) h) (B.id _)) e.hom)
      (B.comp (B.comp e.inv (B.comp (rU B P1).inv (rU B P2).hom)) (rU B P2).inv)=
     (rU B P2).inv:=by
    intro P1 P2 h;subst h;intro e
    rw[q1,bI B,bA B,bA B,
     ←bA B e.hom,e.inv_hom,bI B,
     (rU B P1).inv_hom,bJ B]
   exact (bA B _ _ _).trans (f _ (fun i=>!(a i)) (y7 B _ _) (rC B B.unitObj (fun i=>!(a i)) (fun t=>!(b t))))
  have A:C.comp (G.map I.hom)
    (C.comp (G.map (B.comp (rC B B.unitObj (fun i=>!(a i)) b).inv (B.comp (rU B (wb B B.unitObj (fun i=>!(a i)) b)).inv (rU B a).hom))) (C.comp (G.map (rU B a).inv) (uS G).hom))=
    C.comp (G.map (B.comp (rC B B.unitObj a (fun t=>!(c t))).inv (B.comp (rU B (wb B B.unitObj a (fun t=>!(c t)))).inv (rU B (fun i=>!(a i))).hom)))
     (C.comp (G.map (rU B (fun i=>!(a i))).inv) (uS G).hom):=by
   rw[←cA C (G.map I.hom),←G.map_comp,←cA C (G.map _),←G.map_comp,
    ←cA C (G.map _),←G.map_comp]
   apply cG (fun u=>C.comp (G.map u) (uS G).hom);dsimp only[I,q2,qj,ql];have f:∀(P1 P2 P3:Fin (B.pi0Obj B.unitObj)->Bool) (h1:P1=P2) (h2:P2=P3)
     (e1:kI (bS B) (rO B s b) (rO B B.unitObj P1))
     (e2:kI (bS B) (rO B (rO B B.unitObj a) (fun t=>!(c t))) (rO B B.unitObj P2)),
     B.comp (B.comp (B.comp e2.inv (homCast (C:=bS B) rfl (cG (rO B B.unitObj) h1) (B.id _))) e1.hom)
      (B.comp (B.comp e1.inv (B.comp (rU B P1).inv (rU B a).hom)) (rU B a).inv)=
     B.comp (B.comp e2.inv (B.comp (rU B P2).inv (rU B P3).hom))
      (rU B P3).inv:=by
    intro P1 P2 P3 h1 h2;subst h1;subst h2;intro e1 e2;rw[q1,bJ B];simp only[bA B]
    rw[←bA B e1.hom,e1.inv_hom,bI B,
     (rU B a).inv_hom,bJ B,(rU B P1).inv_hom,bJ B]
   exact (bA B _ _ _).trans (f _ _ (fun i=>!(a i)) (y7 B _ _) (y7 B _ _) (rC B B.unitObj (fun i=>!(a i)) b) (rC B B.unitObj a (fun t=>!(c t))))
  have z:C.comp (H.map E.hom) (C.comp (H.map (rU B a).inv) (uS H).hom)=
    C.comp (H.map (B.comp (rC B B.unitObj a c).inv (B.comp (rU B (wb B B.unitObj a c)).inv (rU B a).hom)))
     (C.comp (H.map (rU B a).inv) (uS H).hom):=by
   rw[←cA C (H.map E.hom),←H.map_comp,←cA C (H.map _),←H.map_comp];apply cG (fun u=>C.comp (H.map u) (uS H).hom);dsimp only[E,q2,qj,ql];have f:∀(P1 P2:Fin (B.pi0Obj B.unitObj)->Bool) (h:P1=P2)
     (e:kI (bS B) (rO B (rO B B.unitObj a) c) (rO B B.unitObj P1)),
     B.comp (B.comp e.inv (homCast (C:=bS B) rfl (cG (rO B B.unitObj) h.symm) (B.id _)))
      (rU B P2).inv=
     B.comp (B.comp e.inv (B.comp (rU B P1).inv (rU B P2).hom))
      (rU B P2).inv:=by
    intro P1 P2 h;subst h;intro e;rw[q1,bJ B,bA B,bA B,(rU B P1).inv_hom,bJ B]
   exact f _ _ (y7 B _ _) (rC B B.unitObj a c)
  rw[D,A,z];exact cG (C.comp _) (u3 (cM C))
 dsimp only[ux,q2,qg,zn]
 erw[cA C,cA C,cA C,cA C,cA C,cA C,cA C]
 exact w _ y _ x
theorem jj (C:sA) {X Y:C.Obj}
  {l e:Nat} {f:Fin l->Nat} {d:Fin e->Nat}
  (o:∀ i:Fin l,Fin (f i)->C.Hom X Y)
  (c:∀ a:Fin e,Fin (d a)->C.Hom X Y)
  (toA:∀ i,Fin (f i)->Fin e)
  (toB:∀ i (j:Fin (f i)),Fin (d (toA i j)))
  (ofI:∀ a,Fin (d a)->Fin l)
  (ofJ:∀ a (b:Fin (d a)),Fin (f (ofI a b)))
  (p:∀ i j,ofI (toA i j) (toB i j)=i∧(ofJ (toA i j) (toB i j)).1=j.1)
  (k:∀ a b,toA (ofI a b) (ofJ a b)=a∧(toB (ofI a b) (ofJ a b)).1=b.1)
  (t:∀ i j,o i j=c (toA i j) (toB i j)):
  zw C (fun i=>zw C (o i))=zw C (fun a=>zw C (c a)):=by
 have h1:∀ i (j:Fin (f i)),o i j=
   zw C (fun a:Fin e=>zw C (fun b:Fin (d a) =>
    if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)):=by
  intro i j;rw[qq C (toA i j)]
  ·rw[qq C (toB i j)]
   ·rw[if_pos ⟨rfl,rfl⟩];exact t i j
   ·intro b hb;rw[if_neg (fun h=>hb (fZ h.2))]
  ·intro a ha;exact y0 C _ (fun b=>if_neg (fun h=>ha h.1))
 have h2:∀ a (b:Fin (d a)),c a b=
   zw C (fun i:Fin l=>zw C (fun j:Fin (f i) =>
    if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)):=by
  intro a b;rw[qq C (ofI a b)]
  ·rw[qq C (ofJ a b)]
   ·rw[if_pos ⟨(k a b).1.symm,(k a b).2.symm⟩]
   ·intro j hj
    rw[if_neg];intro ⟨ha,hb⟩;have s:=p (ofI a b) j;have g:∀(a':Fin e) (r:a'=a) (b':Fin (d a')) (q:b'.1=b.1),
      (ofJ a' b').1=(ofJ a b).1:=by
     intro a' r;subst r;intro b' q
     have:b'=b:=fZ q;subst this;rfl
    have:=(g (toA (ofI a b) j) ha.symm (toB (ofI a b) j) hb.symm).symm.trans s.2
    exact hj (fZ this.symm)
  ·intro i hi
   exact y0 C _ fun j=>by
    rw[if_neg];intro ⟨ha,hb⟩;have s:=p i j;have g:∀(a':Fin e) (r:a'=a) (b':Fin (d a')) (q:b'.1=b.1),
      ofI a' b'=ofI a b:=by
     intro a' r;subst r;intro b' q
     have:b'=b:=fZ q;subst this;rfl
    exact hi ((g (toA i j) ha.symm (toB i j) hb.symm).symm.trans s.1).symm
 calc zw C (fun i=>zw C (o i))
     = zw C (fun i=>zw C (fun j=>zw C (fun a=>zw C (fun b =>
         if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)))):=
       qh C fun i=>qh C fun j=>h1 i j
   _=zw C (fun i=>zw C (fun a=>zw C (fun j=>zw C (fun b =>
         if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)))):=
       qh C fun i=>yg C _
   _=zw C (fun a=>zw C (fun i=>zw C (fun j=>zw C (fun b =>
         if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)))):=
       yg C _
   _=zw C (fun a=>zw C (fun i=>zw C (fun b=>zw C (fun j =>
         if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)))):=
       qh C fun a=>qh C fun i=>yg C _
   _=zw C (fun a=>zw C (fun b=>zw C (fun i=>zw C (fun j =>
         if a=toA i j∧b.1=(toB i j).1 then c a b else C.zeroHom X Y)))):=
       qh C fun a=>yg C _
   _=zw C (fun a=>zw C (c a)):=qh C fun a=>qh C fun b=>(h2 a b).symm
theorem ku (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj)
  (k:Fin (2^B.pi0Obj M))
  (j:Fin (2^B.pi0Obj (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i))))):
  let f:=nC (B.pi0Obj M) k.1
  let e:=rO B M (fun i=>!(f i))
  let p:=nC (B.pi0Obj e) j.1
  let o:=yi B M f p
  let r:=vj B M f p
  let a:Fin (2^B.pi0Obj M):=wo o
  let s:nC (B.pi0Obj M) a.1=o:=q0 o
  let b:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a.1))):=wo (fun t=>r ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) s))⟩)
  C.comp
   (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (C.proj (qo B C F (z9 B C G H) M) a))
   (qx B C F G H M)=
   C.comp (ux B C F G H M k j).hom
    (C.comp (C.tensorHom (C.proj (qo B C F G e) j) (C.id _)) (C.proj (qo B C (z9 B C F G) H M) k)):=by
 intro f e p o r a s b;apply kk C (qo B C (z9 B C F G) H M);intro k';apply a9 C (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) _;intro j';have x:C.comp
   (C.comp (C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (C.proj (qo B C F (z9 B C G H) M) a)) (qx B C F G H M)) (C.inj (qo B C (z9 B C F G) H M) k'))
   (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _))=
  C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (C.proj (qo B C F (z9 B C G H) M) a))
   (C.comp (qx B C F G H M) (C.comp (C.inj (qo B C (z9 B C F G) H M) k') (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _)))):=by
  erw[cA C,cA C]
 erw[x,yr B C F G H M k' j']
 by_cases hk:k'=k
 ·subst hk
  by_cases hj:j'=j
  ·subst hj
   have w:C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b))
      (C.proj (qo B C F (z9 B C G H) M) a))
     (C.comp (C.inj (qo B C F (z9 B C G H) M) a) (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (ux B C F G H M k' j').hom))=
     (ux B C F G H M k' j').hom:=by
    erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
     pE C,iC C,←cA C (C.tensorHom (C.id _) (C.proj _ b)),
     ←tC C,iC C,pE C,tI C,iC C]
   have v:C.comp (C.comp (C.comp (ux B C F G H M k' j').hom
      (C.comp (C.tensorHom (C.proj (qo B C F G e) j') (C.id _)) (C.proj (qo B C (z9 B C F G) H M) k'))) (C.inj (qo B C (z9 B C F G) H M) k'))
     (C.tensorHom (C.inj (qo B C F G e) j') (C.id _))=
     (ux B C F G H M k' j').hom:=by
    simp only[cA C]
    erw[cA C (C.tensorHom (C.proj _ j') (C.id _)),←cA C (C.proj _ k'),
     pE C,iC C,←tC C,pE C,iC C,tI C,cI C]
   exact w.trans v.symm
  ·have q:C.comp (C.comp (C.comp (ux B C F G H M k' j).hom (C.comp (C.tensorHom (C.proj (qo B C F G e) j) (C.id _)) (C.proj (qo B C (z9 B C F G) H M) k'))) (C.inj (qo B C (z9 B C F G) H M) k'))
    (C.tensorHom (C.inj (qo B C F G e) j') (C.id _))=C.zeroHom _ _:=by
    simp only[cA C]
    erw[cA C (C.tensorHom (C.proj _ j) (C.id _)),←cA C (C.proj _ k'),
     pE C,iC C,←tC C,
     pN C _ j j' (fun h=>hj h.symm),C.tensor_zero_left,cZ C]
   erw[q]
   by_cases c:wo (yi B M f (nC (B.pi0Obj e) j'.1))=a
   ·have g:(wo (fun t=>vj B M f (nC (B.pi0Obj e) j'.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1≠b.1:=by
     intro hbe;exact hj (fZ (vw B M (k₁:=k') (k₂:=k') (j₁:=j') (j₂:=j) c hbe).2)
    have d:∀(a':Fin (2^B.pi0Obj M)) (c:a'=a)
      (b':Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a'.1)))) (l:b'.1≠b.1)
      (u:C.Hom (cO C (qo B C F G e j') (H.obj (rO B M f))) (cO C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1)) b'))),
      C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (C.proj (qo B C F (z9 B C G H) M) a))
       (C.comp (C.inj (qo B C F (z9 B C G H) M) a') (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1))) b')) u))=
      C.zeroHom _ _:=by
     intro a' c;subst c;intro b' l u
     erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
      pE C,iC C,←cA C (C.tensorHom (C.id _) (C.proj _ b)),
      ←tC C,pN C _ b b' (fun h=>l (cG Fin.val h).symm),
      C.tensor_zero_right,zC C]
    exact d _ c _ g (ux B C F G H M k' j').hom
   ·erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
     pN C _ a _ (fun h=>c h.symm),zC C,cZ C]
 ·have q:C.comp (C.comp (C.comp (ux B C F G H M k j).hom (C.comp (C.tensorHom (C.proj (qo B C F G e) j) (C.id _)) (C.proj (qo B C (z9 B C F G) H M) k))) (C.inj (qo B C (z9 B C F G) H M) k'))
   (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i)))) j') (C.id _))=C.zeroHom _ _:=by
   simp only[cA C]
   erw[cA C (C.tensorHom (C.proj _ j) (C.id _)),←cA C (C.proj _ k),
    pN C _ k k' (fun h=>hk h.symm),zC C,cZ C,cZ C]
  erw[q]
  by_cases c:wo (yi B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1))=a
  ·have g:(wo (fun t=>vj B M (nC (B.pi0Obj M) k'.1) (nC _ j'.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩)).1≠b.1:=by
    intro hbe;exact hk (vw B M (k₁:=k') (k₂:=k) (j₁:=j') (j₂:=j) c hbe).1
   have d:∀(a':Fin (2^B.pi0Obj M)) (c:a'=a)
     (b':Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) a'.1)))) (l:b'.1≠b.1)
     (u:C.Hom (cO C (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) k'.1 i))) j') (H.obj (rO B M (nC (B.pi0Obj M) k'.1)))) (cO C (F.obj (rO B M (fun i=>!(nC (B.pi0Obj M) a'.1 i)))) (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1)) b'))),
     C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B M (nC (B.pi0Obj M) a.1))) b)) (C.proj (qo B C F (z9 B C G H) M) a))
      (C.comp (C.inj (qo B C F (z9 B C G H) M) a') (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) a'.1))) b')) u))=
     C.zeroHom _ _:=by
    intro a' c;subst c;intro b' l u
    erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
     pE C,iC C,←cA C (C.tensorHom (C.id _) (C.proj _ b)),
     ←tC C,pN C _ b b' (fun h=>l (cG Fin.val h).symm),
     C.tensor_zero_right,zC C]
   exact d _ c _ g (ux B C F G H M k' j').hom
  ·erw[cA C (C.tensorHom (C.id _) (C.proj _ b)),←cA C (C.proj _ a),
    pN C _ a _ (fun h=>c h.symm),zC C,cZ C]
def py (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (P:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W P))->Bool)
  (c:Fin (B.pi0Mor W)):Bool:=
 match h : P c with
 |true=>R (B.restrictMorPre W P c h)
 |false=>false
theorem ww (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (P:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W P))->Bool)
  (c:Fin (B.pi0Mor W)) (h:P c=true):
  py B W P R c=R (B.restrictMorPre W P c h):=by
 dsimp only[py];split
 ·rfl
 ·rename_i hf;exact absurd (h.symm.trans hf) (by decide)
theorem v9 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (P:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W P))->Bool)
  (c:Fin (B.pi0Mor W)) (h:P c=false):
  py B W P R c=false:=by
 dsimp only[py];split
 ·rename_i ht;exact absurd (h.symm.trans ht) (by decide)
 ·rfl
def aa (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  Fin (B.pi0Mor W)->Bool:=
 py B W (fun c=>!(Q c)) (fun t=>!(R t))
def aj (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  Fin (B.pi0Mor W)->Bool:=
 py B W (fun c=>!(Q c)) R
def ue (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool)
  (c:Fin (B.pi0Mor W)):Bool:=
 !(aa B W Q R c)
def kv (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool)
  (t:Fin (B.pi0Mor (B.restrictMor W (ue B W Q R)))):Bool:=
 Q (B.restrictMorInc W (ue B W Q R) t)
def kq (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (A:Fin (B.pi0Mor W)->Bool) (D:Fin (B.pi0Mor (B.restrictMor W A))->Bool):
  Fin (B.pi0Mor W)->Bool:=
 py B W A D
def pn (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (A:Fin (B.pi0Mor W)->Bool) (D:Fin (B.pi0Mor (B.restrictMor W A))->Bool)
  (t:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W A D c))))):Bool:=
 A (B.restrictMorInc W (fun c=>!(kq B W A D c)) t)
theorem ug (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  py B W (ue B W Q R) (kv B W Q R)=Q:=by
 funext c
 by_cases hQ:Q c=true
 ·have a:ue B W Q R c=true:=by
   dsimp only[ue,aa];rw[v9 B W (fun c=>!(Q c)) (fun t=>!(R t)) c (by rw[hQ];rfl)];rfl
  rw[ww B W _ _ c a];dsimp only[kv];rw[B.restrictMorInc_pre,hQ]
 ·have b:Q c=false:=by cases h:Q c with | true=>exact absurd h hQ | false=>rfl
  by_cases a:ue B W Q R c=true
  ·rw[ww B W _ _ c a];dsimp only[kv];rw[B.restrictMorInc_pre,b]
  ·have d:ue B W Q R c=false:=by cases h:ue B W Q R c with | true=>exact absurd h a | false=>rfl
   rw[v9 B W _ _ c d,b]
theorem yu (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  py B W (ue B W Q R) (fun t=>!(kv B W Q R t))=aj B W Q R:=by
 funext c
 by_cases hQ:Q c=true
 ·have b:ue B W Q R c=true:=by
   dsimp only[ue,aa];rw[v9 B W (fun c=>!(Q c)) (fun t=>!(R t)) c (by rw[hQ];rfl)];rfl
  rw[ww B W _ _ c b];dsimp only[kv,aj];rw[B.restrictMorInc_pre,hQ,v9 B W (fun c=>!(Q c)) R c (by rw[hQ];rfl)];rfl
 ·have e:Q c=false:=by cases h:Q c with | true=>exact absurd h hQ | false=>rfl
  have a:(!(Q c))=true:=by rw[e];rfl
  by_cases hR:R (B.restrictMorPre W (fun c=>!(Q c)) c a)=true
  ·have b:ue B W Q R c=true:=by
    dsimp only[ue,aa];rw[ww B W (fun c=>!(Q c)) (fun t=>!(R t)) c a,hR];rfl
   rw[ww B W _ _ c b];dsimp only[kv,aj];rw[B.restrictMorInc_pre,e,ww B W (fun c=>!(Q c)) R c a,hR];rfl
  ·have d:R (B.restrictMorPre W (fun c=>!(Q c)) c a)=false:=by
    cases h : R (B.restrictMorPre W (fun c=>!(Q c)) c a) with | true=>exact absurd h hR | false=>rfl
   have f:ue B W Q R c=false:=by dsimp only[ue,aa];rw[ww B W (fun c=>!(Q c)) (fun t=>!(R t)) c a,d];rfl
   rw[v9 B W _ _ c f];dsimp only[aj];rw[ww B W (fun c=>!(Q c)) R c a,d]
theorem a3 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (A:Fin (B.pi0Mor W)->Bool) (D:Fin (B.pi0Mor (B.restrictMor W A))->Bool):
  ue B W (kq B W A D) (pn B W A D)=A:=by
 funext c
 by_cases hA:A c=true
 ·by_cases hD:D (B.restrictMorPre W A c hA)=true
  ·have f:kq B W A D c=true:=by dsimp only[kq];rw[ww B W A D c hA,hD]
   dsimp only[ue,aa];rw[v9 B W (fun c=>!(kq B W A D c)) _ c (by rw[f];rfl),hA];rfl
  ·have e:D (B.restrictMorPre W A c hA)=false:=by
    cases h : D (B.restrictMorPre W A c hA) with | true=>exact absurd h hD | false=>rfl
   have b:kq B W A D c=false:=by dsimp only[kq];rw[ww B W A D c hA,e]
   have a:(!(kq B W A D c))=true:=by rw[b];rfl
   dsimp only[ue,aa];rw[ww B W (fun c=>!(kq B W A D c)) _ c a];dsimp only[pn];rw[B.restrictMorInc_pre,hA];rfl
 ·have d:A c=false:=by cases h:A c with | true=>exact absurd h hA | false=>rfl
  have b:kq B W A D c=false:=by dsimp only[kq];rw[v9 B W A D c d]
  have a:(!(kq B W A D c))=true:=by rw[b];rfl
  dsimp only[ue,aa];rw[ww B W (fun c=>!(kq B W A D c)) _ c a];dsimp only[pn];rw[B.restrictMorInc_pre,d];rfl
theorem ah (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool)
  (t:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W (ue B W Q R) (kv B W Q R) c)))))
  (t':Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))))
  (h:B.restrictMorInc W (fun c=>!(kq B W (ue B W Q R) (kv B W Q R) c)) t= B.restrictMorInc W (fun c=>!(Q c)) t'):
  pn B W (ue B W Q R) (kv B W Q R) t=R t':=by
 dsimp only[pn];rw[h];have a:(!(Q (B.restrictMorInc W (fun c=>!(Q c)) t')))=true:=B.restrictMorInc_mem W (fun c=>!(Q c)) t'
 dsimp only[ue,aa];rw[ww B W (fun c=>!(Q c)) (fun u=>!(R u)) _ a,B.restrictMorPre_inc];exact Bool.not_not (R t')
theorem ai (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (A:Fin (B.pi0Mor W)->Bool) (D:Fin (B.pi0Mor (B.restrictMor W A))->Bool)
  (t:Fin (B.pi0Mor (B.restrictMor W (ue B W (kq B W A D) (pn B W A D)))))
  (t':Fin (B.pi0Mor (B.restrictMor W A)))
  (h:B.restrictMorInc W (ue B W (kq B W A D) (pn B W A D)) t=B.restrictMorInc W A t'):
  kv B W (kq B W A D) (pn B W A D) t=D t':=by
 dsimp only[kv];rw[h];dsimp only[kq];rw[ww B W A D _ (B.restrictMorInc_mem W A t'),B.restrictMorPre_inc]
theorem v1 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (P:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W P))->Bool):
  (fun i=>py B W P R (B.srcMap W i))=
   wb B M (fun i=>P (B.srcMap W i)) (fun t=>R (B.srcMap (B.restrictMor W P) t)):=by
 funext i
 by_cases h:P (B.srcMap W i)=true
 ·rw[ww B W P R (B.srcMap W i) h,zk B M (fun i=>P (B.srcMap W i)) _ i h]
  apply cG R;have b:B.restrictMorInc W P (B.restrictMorPre W P (B.srcMap W i) h)=
    B.restrictMorInc W P (B.srcMap (B.restrictMor W P) (B.restrictPre M (fun i=>P (B.srcMap W i)) i h)):=by
   rw[B.restrictMorInc_pre,B.restrictMorInc_src,B.restrictInc_pre]
  rw[←B.restrictMorPre_inc W P (B.restrictMorPre W P (B.srcMap W i) h),
   ←B.restrictMorPre_inc W P (B.srcMap (B.restrictMor W P) (B.restrictPre M (fun i=>P (B.srcMap W i)) i h))]
  have c:∀(c1 c2:Fin (B.pi0Mor W)) (a:c1=c2) (h1:P c1=true) (h2:P c2=true),
    B.restrictMorPre W P c1 h1=B.restrictMorPre W P c2 h2:=by
   intro c1 c2 a;subst a;intro _ _;rfl
  exact c _ _ b _ _
 ·have d:P (B.srcMap W i)=false:=by cases a:P (B.srcMap W i) with | true=>exact absurd a h | false=>rfl
  rw[v9 B W P R (B.srcMap W i) d,wq B M (fun i=>P (B.srcMap W i)) _ i d]
theorem yx (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (P:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W P))->Bool):
  (fun j=>py B W P R (B.tgtMap W j))=
   wb B N (fun j=>P (B.tgtMap W j)) (fun t=>R (B.tgtMap (B.restrictMor W P) t)):=by
 funext j
 by_cases h:P (B.tgtMap W j)=true
 ·rw[ww B W P R (B.tgtMap W j) h,zk B N (fun j=>P (B.tgtMap W j)) _ j h]
  apply cG R;have b:B.restrictMorInc W P (B.restrictMorPre W P (B.tgtMap W j) h)=
    B.restrictMorInc W P (B.tgtMap (B.restrictMor W P) (B.restrictPre N (fun j=>P (B.tgtMap W j)) j h)):=by
   rw[B.restrictMorInc_pre,B.restrictMorInc_tgt,B.restrictInc_pre]
  rw[←B.restrictMorPre_inc W P (B.restrictMorPre W P (B.tgtMap W j) h),
   ←B.restrictMorPre_inc W P (B.tgtMap (B.restrictMor W P) (B.restrictPre N (fun j=>P (B.tgtMap W j)) j h))]
  have c:∀(c1 c2:Fin (B.pi0Mor W)) (a:c1=c2) (h1:P c1=true) (h2:P c2=true),
    B.restrictMorPre W P c1 h1=B.restrictMorPre W P c2 h2:=by
   intro c1 c2 a;subst a;intro _ _;rfl
  exact c _ _ b _ _
 ·have d:P (B.tgtMap W j)=false:=by cases a:P (B.tgtMap W j) with | true=>exact absurd a h | false=>rfl
  rw[v9 B W P R (B.tgtMap W j) d,wq B N (fun j=>P (B.tgtMap W j)) _ j d]
theorem ja (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  (fun i=>ue B W Q R (B.srcMap W i))=
   yi B M (fun i=>Q (B.srcMap W i)) (fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t)):=by
 funext i;dsimp only[ue,aa,yi,vx];exact cG (!·) (cF (v1 B W (fun c=>!(Q c)) (fun t=>!(R t))) i)
theorem jb (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  (fun j=>ue B W Q R (B.tgtMap W j))=
   yi B N (fun j=>Q (B.tgtMap W j)) (fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t)):=by
 funext j;dsimp only[ue,aa,yi,vx];exact cG (!·) (cF (yx B W (fun c=>!(Q c)) (fun t=>!(R t))) j)
theorem ae (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  (fun t=>kv B W Q R (B.srcMap (B.restrictMor W (ue B W Q R)) t))=
   (fun t=>vj B M (fun i=>Q (B.srcMap W i)) (fun u=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) u)) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (ja B W Q R)))⟩):=by
 funext t;dsimp only[kv,vj];rw[B.restrictMorInc_src];apply cG (fun i=>Q (B.srcMap W i));have a:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (b:P1=P2) (u:Fin (B.pi0Obj (rO B M P1))),
   B.restrictInc M P1 u=B.restrictInc M P2 ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) b))⟩:=by
  intro P1 P2 b u;subst b;rfl
 exact a _ _ (ja B W Q R) t
theorem af (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  (fun t=>kv B W Q R (B.tgtMap (B.restrictMor W (ue B W Q R)) t))=
   (fun t=>vj B N (fun j=>Q (B.tgtMap W j)) (fun u=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) u)) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) (jb B W Q R)))⟩):=by
 funext t;dsimp only[kv,vj];rw[B.restrictMorInc_tgt];apply cG (fun j=>Q (B.tgtMap W j));have a:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (b:P1=P2) (u:Fin (B.pi0Obj (rO B N P1))),
   B.restrictInc N P1 u=B.restrictInc N P2 ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B N) b))⟩:=by
  intro P1 P2 b u;subst b;rfl
 exact a _ _ (jb B W Q R) t
theorem jw (B:cD) {M N:B.Obj} (W:B.Hom M N):
  let k:∀ q:Fin (2^B.pi0Mor W),Fin (2^B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) q.1 c))))->Fin (2^B.pi0Mor W):=fun q r=>wo (ue B W (nC (B.pi0Mor W) q.1) (nC _ r.1))
  let v:∀ q r,Fin (2^B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) (k q r).1))):=fun q r=>wo (fun t=>kv B W (nC (B.pi0Mor W) q.1) (nC _ r.1) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (q0 _))⟩)
  let l:∀ a:Fin (2^B.pi0Mor W),Fin (2^B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) a.1)))->Fin (2^B.pi0Mor W):=fun a b=>wo (kq B W (nC (B.pi0Mor W) a.1) (nC _ b.1))
  let w:∀ a b,Fin (2^B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) (l a b).1 c)))):=fun a b=>wo (fun t=>pn B W (nC (B.pi0Mor W) a.1) (nC _ b.1) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF (q0 (kq B W (nC (B.pi0Mor W) a.1) (nC _ b.1))) c)))⟩)
  (∀ q r,l (k q r) (v q r)=q∧(w (k q r) (v q r)).1=r.1) ∧
  (∀ a b,k (l a b) (w a b)=a∧(v (l a b) (w a b)).1=b.1):=by
 intro k v l w;constructor
 ·intro q r
  let Q:=nC (B.pi0Mor W) q.1
  let R:=nC (B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))) r.1
  have I:nC (B.pi0Mor W) (k q r).1=ue B W Q R:=q0 _;have J:nC (B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) (k q r).1))) (v q r).1=
    (fun t=>kv B W Q R ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) I)⟩):=
   q0 _
  have s:kq B W (nC (B.pi0Mor W) (k q r).1) (nC _ (v q r).1)=Q:=by
   have p:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (R2:Fin (B.pi0Mor (B.restrictMor W P2))->Bool),
     kq B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) g)⟩)=
     kq B W P2 R2:=by
    intro P1 P2 g R2;subst g;rfl
   rw[J];exact (p _ _ I (kv B W Q R)).trans (ug B W Q R)
  have F:l (k q r) (v q r)=q:=by dsimp only[l];rw[s];exact q7 q
  refine ⟨F,?_⟩;have y:∀(d:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) (l (k q r) (v q r)).1 c)))))
    (j:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))),d.1=j.1 ->
    pn B W (nC (B.pi0Mor W) (k q r).1) (nC _ (v q r).1)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF (q0 _) c)))⟩=R j:=by
   intro d j ht;have p:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (R2:Fin (B.pi0Mor (B.restrictMor W P2))->Bool)
     (f:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) g)⟩) c)))))
     (e:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W P2 R2 c))))),f.1=e.1 ->
     pn B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) g)⟩) f=
     pn B W P2 R2 e:=by
    intro P1 P2 g R2;subst g;intro f e hu;have:f=e:=fZ hu;subst this;rfl
   have h1:pn B W (nC (B.pi0Mor W) (k q r).1) (nC _ (v q r).1)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF (q0 _) c)))⟩=
    pn B W (ue B W Q R) (kv B W Q R)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF ((q0 _).trans s.symm.symm) c) |>.trans (cG (!·) (cF (ug B W Q R).symm c))))⟩:=by
    have i:∀(D1 D2:Fin (B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) (k q r).1)))->Bool) (L:D1=D2)
      (u1:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W (nC (B.pi0Mor W) (k q r).1) D1 c)))))
      (u2:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(kq B W (nC (B.pi0Mor W) (k q r).1) D2 c))))),
      u1.1=u2.1->pn B W _ D1 u1=pn B W _ D2 u2:=by
     intro D1 D2 L;subst L;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
    have h:d.1<B.pi0Mor (B.restrictMor W (fun c=>!(kq B W (nC (B.pi0Mor W) (k q r).1) (fun t=>kv B W Q R ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) I)⟩) c))):=lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF ((q0 _).trans (cG (kq B W _) J)) c)))
    exact (i _ _ J _ ⟨d.1,h⟩ rfl).trans (p _ _ I (kv B W Q R) ⟨d.1,h⟩ _ rfl)
   rw[h1];apply ah B W Q R;have o:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (f:Fin (B.pi0Mor (B.restrictMor W P1))) (e:Fin (B.pi0Mor (B.restrictMor W P2))),
     f.1=e.1->B.restrictMorInc W P1 f=B.restrictMorInc W P2 e:=by
    intro P1 P2 g;subst g;intro f e hu;have:f=e:=fZ hu;subst this;rfl
   exact o _ _ (fE fun c=>cG (!·) (cF (ug B W Q R) c)) _ j ht
  have i:∀(n1 n2:Nat) (G:n1=n2) (f1:Fin n1->Bool) (f2:Fin n2->Bool),
    (∀ x1 x2,x1.1=x2.1->f1 x1=f2 x2)->(wo f1).1=(wo f2).1:=by
   intro n1 n2 G;subst G;intro f1 f2 hf
   have:f1=f2:=fE fun x=>hf x x rfl;subst this;rfl
  exact (i _ _ (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF (cG (fun x:Fin (2^B.pi0Mor W)=>nC (B.pi0Mor W) x.1) F) c))) _ R y).trans (cG Fin.val (q7 r))
 ·intro a b
  let A:=nC (B.pi0Mor W) a.1
  let D:=nC (B.pi0Mor (B.restrictMor W A)) b.1
  have H:nC (B.pi0Mor W) (l a b).1=kq B W A D:=q0 _;have g:nC (B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) (l a b).1 c)))) (w a b).1=
    (fun t=>pn B W A D ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF H c)))⟩):=
   q0 _
  have u:ue B W (nC (B.pi0Mor W) (l a b).1) (nC _ (w a b).1)=A:=by
   have p:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (R2:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(P2 c))))->Bool),
     ue B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF g c)))⟩)=
     ue B W P2 R2:=by
    intro P1 P2 g R2;subst g;rfl
   rw[g];exact (p _ _ H (pn B W A D)).trans (a3 B W A D)
  have E:k (l a b) (w a b)=a:=by dsimp only[k];rw[u];exact q7 a
  refine ⟨E,?_⟩;have z:∀(d:Fin (B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) (k (l a b) (w a b)).1))))
    (j:Fin (B.pi0Mor (B.restrictMor W A))),d.1=j.1 ->
    kv B W (nC (B.pi0Mor W) (l a b).1) (nC _ (w a b).1)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (q0 _))⟩=D j:=by
   intro d j ht;have p:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (R2:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(P2 c))))->Bool)
     (f:Fin (B.pi0Mor (B.restrictMor W (ue B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF g c)))⟩)))))
     (e:Fin (B.pi0Mor (B.restrictMor W (ue B W P2 R2)))),f.1=e.1 ->
     kv B W P1 (fun t=>R2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF g c)))⟩) f=
     kv B W P2 R2 e:=by
    intro P1 P2 g R2;subst g;intro f e hu;have:f=e:=fZ hu;subst this;rfl
   have h1:kv B W (nC (B.pi0Mor W) (l a b).1) (nC _ (w a b).1)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (q0 _))⟩=
    kv B W (kq B W A D) (pn B W A D)
     ⟨d.1,lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) ((q0 _).trans (u.trans (a3 B W A D).symm)))⟩:=by
    have i:∀(R1 R2:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) (l a b).1 c))))->Bool) (K:R1=R2)
      (u1:Fin (B.pi0Mor (B.restrictMor W (ue B W (nC (B.pi0Mor W) (l a b).1) R1))))
      (u2:Fin (B.pi0Mor (B.restrictMor W (ue B W (nC (B.pi0Mor W) (l a b).1) R2)))),
      u1.1=u2.1->kv B W _ R1 u1=kv B W _ R2 u2:=by
     intro R1 R2 K;subst K;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
    have h:d.1<B.pi0Mor (B.restrictMor W (ue B W (nC (B.pi0Mor W) (l a b).1) (fun t=>pn B W A D ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF H c)))⟩))):=lE d.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) ((q0 _).trans (cG (ue B W _) g)))
    exact (i _ _ g _ ⟨d.1,h⟩ rfl).trans (p _ _ H (pn B W A D) ⟨d.1,h⟩ _ rfl)
   rw[h1];apply ai B W A D;have o:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (g:P1=P2)
     (f:Fin (B.pi0Mor (B.restrictMor W P1))) (e:Fin (B.pi0Mor (B.restrictMor W P2))),
     f.1=e.1->B.restrictMorInc W P1 f=B.restrictMorInc W P2 e:=by
    intro P1 P2 g;subst g;intro f e hu;have:f=e:=fZ hu;subst this;rfl
   exact o _ _ (a3 B W A D) _ j ht
  have i:∀(n1 n2:Nat) (G:n1=n2) (f1:Fin n1->Bool) (f2:Fin n2->Bool),
    (∀ x1 x2,x1.1=x2.1->f1 x1=f2 x2)->(wo f1).1=(wo f2).1:=by
   intro n1 n2 G;subst G;intro f1 f2 hf
   have:f1=f2:=fE fun x=>hf x x rfl;subst this;rfl
  exact (i _ _ (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (cG (fun x:Fin (2^B.pi0Mor W)=>nC (B.pi0Mor W) x.1) E)) _ D z).trans (cG Fin.val (q7 b))
theorem p7 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  let k:=ue B W Q R
  let e:=fun i=>Q (B.srcMap W i)
  let d:=fun j=>Q (B.tgtMap W j)
  let b:=fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t)
  let a:=fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t)
  let s:kI (bS B) (rO B (rO B M (fun i=>!(e i))) (fun t=>!(b t)))
    (rO B M (fun i=>!(k (B.srcMap W i)))):=
   q2 (rC B M (fun i=>!(e i)) (fun t=>!(b t)))
    (qj (bS B) (cG (rO B M) ((z6 B M e b).symm.trans (fE fun i=>cG (!·) (cF (ja B W Q R).symm i)))))
  let r:kI (bS B) (rO B (rO B N (fun j=>!(d j))) (fun t=>!(a t)))
    (rO B N (fun j=>!(k (B.tgtMap W j)))):=
   q2 (rC B N (fun j=>!(d j)) (fun t=>!(a t)))
    (qj (bS B) (cG (rO B N) ((z6 B N d a).symm.trans (fE fun j=>cG (!·) (cF (jb B W Q R).symm j)))))
  B.comp r.hom (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) (fun t=>!(R t)))=
   B.comp (B.restrictMor W (fun c=>!(k c))) s.hom:=by
 intro k e d b a s r
 have o:∀ i,(match h:(!(Q (B.srcMap W i))) with
   |true=>!(R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) (B.restrictPre M (fun i=>!(Q (B.srcMap W i))) i h)))
   |false=>false)=!(k (B.srcMap W i)):=by
  intro i;exact (cF (z6 B M e b).symm i).trans (cG (!·) (cF (ja B W Q R).symm i))
 have l:∀ j,(match h:(!(Q (B.tgtMap W j))) with
   |true=>!(R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) (B.restrictPre N (fun j=>!(Q (B.tgtMap W j))) j h)))
   |false=>false)=!(k (B.tgtMap W j)):=by
  intro j;exact (cF (z6 B N d a).symm j).trans (cG (!·) (cF (jb B W Q R).symm j))
 have p:=B.restrictCompIso_nat W (fun c=>!(Q c)) (fun t=>!(R t)) (fun c=>!(k c)) o l;dsimp only[s,r,q2,qj];have q:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (h1:P1=P2)
   (Q1 Q2:Fin (B.pi0Obj N)->Bool) (h2:Q1=Q2)
   (u:B.Hom (rO B M P2) (rO B N Q2))
   (f:B.Hom (rO B (rO B M (fun i=>!(e i))) (fun t=>!(b t))) (rO B M P1))
   (g:B.Hom (rO B (rO B N (fun j=>!(d j))) (fun t=>!(a t))) (rO B N Q1))
   (w:B.Hom (rO B (rO B M (fun i=>!(e i))) (fun t=>!(b t))) (rO B (rO B N (fun j=>!(d j))) (fun t=>!(a t)))),
   B.comp g w=B.comp (homCast (C:=bS B) (cG (rO B M) h1.symm) (cG (rO B N) h2.symm) u) f ->
   B.comp (B.comp (homCast (C:=bS B) rfl (cG (rO B N) h2) (B.id _)) g) w=
   B.comp u (B.comp (homCast (C:=bS B) rfl (cG (rO B M) h1) (B.id _)) f):=by
  intro P1 P2 h1;subst h1;intro Q1 Q2 h2;subst h2;intro u f g w h;rw[q1,q1,bI B,bI B];rw[q1] at h;exact h
 exact q _ _ (funext o) _ _ (funext l) _ _ _ _ p
theorem p9 (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  let a:=ue B W Q R
  let b:=kv B W Q R
  let h:=fun i=>Q (B.srcMap W i)
  let g:=fun j=>Q (B.tgtMap W j)
  let e:=fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t)
  let d:=fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t)
  let p:=fun i=>a (B.srcMap W i)
  let o:=fun j=>a (B.tgtMap W j)
  let l:=fun t=>b (B.srcMap (B.restrictMor W a) t)
  let k:=fun t=>b (B.tgtMap (B.restrictMor W a) t)
  let y:wb B M (fun i=>!(h i)) e=wb B M p (fun t=>!(l t)):=
   (v1 B W (fun c=>!(Q c)) R).symm.trans
    ((cG (fun f=>fun i=>f (B.srcMap W i)) (yu B W Q R).symm).trans (v1 B W a (fun t=>!(b t))))
  let x:wb B N (fun j=>!(g j)) d=wb B N o (fun t=>!(k t)):=
   (yx B W (fun c=>!(Q c)) R).symm.trans
    ((cG (fun f=>fun j=>f (B.tgtMap W j)) (yu B W Q R).symm).trans (yx B W a (fun t=>!(b t))))
  let w:kI (bS B) (rO B (rO B M (fun i=>!(h i))) e)
    (rO B (rO B M p) (fun t=>!(l t))):=
   q2 (rC B M (fun i=>!(h i)) e)
    (q2 (qj (bS B) (cG (rO B M) y)) (ql (rC B M p (fun t=>!(l t)))))
  let v:kI (bS B) (rO B (rO B N (fun j=>!(g j))) d)
    (rO B (rO B N o) (fun t=>!(k t))):=
   q2 (rC B N (fun j=>!(g j)) d)
    (q2 (qj (bS B) (cG (rO B N) x)) (ql (rC B N o (fun t=>!(k t)))))
  B.comp v.hom (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) R)=
   B.comp (B.restrictMor (B.restrictMor W a) (fun t=>!(b t))) w.hom:=by
 intro a b h g e d p o l k y x w v;have h1:=B.restrictCompIso_nat W (fun c=>!(Q c)) R (aj B W Q R)
  (fun i=>(cF (v1 B W (fun c=>!(Q c)) R).symm i))
  (fun j=>(cF (yx B W (fun c=>!(Q c)) R).symm j))
 have h2:=B.restrictCompIso_nat W a (fun t=>!(b t)) (aj B W Q R)
  (fun i=>(cF (v1 B W a (fun t=>!(b t))).symm i).trans (cF (yu B W Q R) (B.srcMap W i)))
  (fun j=>(cF (yx B W a (fun t=>!(b t))).symm j).trans (cF (yu B W Q R) (B.tgtMap W j)))
 dsimp only[w,v,q2,qj,ql];have s:∀(P1 P2 P3:Fin (B.pi0Obj M)->Bool) (r:P1=P3) (q:P2=P3)
   (Q1 Q2 Q3:Fin (B.pi0Obj N)->Bool) (k13:Q1=Q3) (k23:Q2=Q3)
   (u:B.Hom (rO B M P3) (rO B N Q3))
   (f1:kI (bS B) (rO B (rO B M (fun i=>!(h i))) e) (rO B M P1))
   (g1:kI (bS B) (rO B (rO B N (fun j=>!(g j))) d) (rO B N Q1))
   (f2:kI (bS B) (rO B (rO B M p) (fun t=>!(l t))) (rO B M P2))
   (g2:kI (bS B) (rO B (rO B N o) (fun t=>!(k t))) (rO B N Q2))
   (w1:B.Hom (rO B (rO B M (fun i=>!(h i))) e) (rO B (rO B N (fun j=>!(g j))) d))
   (w2:B.Hom (rO B (rO B M p) (fun t=>!(l t))) (rO B (rO B N o) (fun t=>!(k t)))),
   B.comp g1.hom w1=B.comp (homCast (C:=bS B) (cG (rO B M) r.symm) (cG (rO B N) k13.symm) u) f1.hom ->
   B.comp g2.hom w2=B.comp (homCast (C:=bS B) (cG (rO B M) q.symm) (cG (rO B N) k23.symm) u) f2.hom ->
   B.comp (B.comp (B.comp g2.inv (homCast (C:=bS B) rfl (cG (rO B N) (k13.trans k23.symm)) (B.id _))) g1.hom) w1=
   B.comp w2 (B.comp (B.comp f2.inv (homCast (C:=bS B) rfl (cG (rO B M) (r.trans q.symm)) (B.id _))) f1.hom):=by
  intro P1 P2 P3 r q;subst r;subst q;intro Q1 Q2 Q3 k13 k23;subst k13;subst k23;intro u f1 g1 f2 g2 w1 w2 hw1 hw2;rw[q1,q1,bJ B,bJ B];rw[q1] at hw1 hw2
  calc B.comp (B.comp g2.inv g1.hom) w1
      = B.comp g2.inv (B.comp g1.hom w1):=bA B _ _ _
    _=B.comp g2.inv (B.comp u f1.hom):=by rw[hw1]
    _=B.comp g2.inv (B.comp (B.comp u (B.id _)) f1.hom):=by rw[bJ B]
    _=B.comp g2.inv (B.comp (B.comp u (B.comp f2.hom f2.inv)) f1.hom):=by rw[f2.inv_hom]
    _=B.comp g2.inv (B.comp (B.comp (B.comp u f2.hom) f2.inv) f1.hom):=by rw[←bA B u]
    _=B.comp g2.inv (B.comp (B.comp (B.comp g2.hom w2) f2.inv) f1.hom):=by rw[←hw2]
    _=B.comp (B.comp g2.inv g2.hom) (B.comp w2 (B.comp f2.inv f1.hom)):=by simp only[bA B]
    _=B.comp w2 (B.comp f2.inv f1.hom):=by rw[g2.hom_inv,bI B]
 exact s _ _ _ (v1 B W (fun c=>!(Q c)) R).symm ((v1 B W a (fun t=>!(b t))).symm.trans (cG (fun f=>fun i=>f (B.srcMap W i)) (yu B W Q R))) _ _ _ (yx B W (fun c=>!(Q c)) R).symm ((yx B W a (fun t=>!(b t))).symm.trans (cG (fun f=>fun j=>f (B.tgtMap W j)) (yu B W Q R))) _ _ _ _ _ _ _ h1 h2
theorem pg (B:cD) {M N:B.Obj} (W:B.Hom M N)
  (Q:Fin (B.pi0Mor W)->Bool) (R:Fin (B.pi0Mor (B.restrictMor W (fun c=>!(Q c))))->Bool):
  let a:=ue B W Q R
  let b:=kv B W Q R
  let p:=fun i=>Q (B.srcMap W i)
  let o:=fun j=>Q (B.tgtMap W j)
  let k:=fun i=>a (B.srcMap W i)
  let h:=fun j=>a (B.tgtMap W j)
  let e:=fun t=>b (B.srcMap (B.restrictMor W a) t)
  let d:=fun t=>b (B.tgtMap (B.restrictMor W a) t)
  let s:p=wb B M k e:=(cG (fun f=>fun i=>f (B.srcMap W i)) (ug B W Q R).symm).trans (v1 B W a b)
  let r:o=wb B N h d:=(cG (fun f=>fun j=>f (B.tgtMap W j)) (ug B W Q R).symm).trans (yx B W a b)
  let x:kI (bS B) (rO B M p) (rO B (rO B M k) e):=q2 (qj (bS B) (cG (rO B M) s)) (ql (rC B M k e))
  let v:kI (bS B) (rO B N o) (rO B (rO B N h) d):=q2 (qj (bS B) (cG (rO B N) r)) (ql (rC B N h d))
  B.comp v.hom (B.restrictMor W Q)=
   B.comp (B.restrictMor (B.restrictMor W a) b) x.hom:=by
 intro a b p o k h e d s r x v;have h1:=B.restrictCompIso_nat W a b Q
  (fun i=>(cF (v1 B W a b).symm i).trans (cF (ug B W Q R) (B.srcMap W i)))
  (fun j=>(cF (yx B W a b).symm j).trans (cF (ug B W Q R) (B.tgtMap W j)))
 dsimp only[x,v,q2,qj,ql];have q:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (l:P1=P2)
   (Q1 Q2:Fin (B.pi0Obj N)->Bool) (k12:Q1=Q2)
   (u:B.Hom (rO B M P2) (rO B N Q2))
   (f:kI (bS B) (rO B (rO B M k) e) (rO B M P1))
   (g:kI (bS B) (rO B (rO B N h) d) (rO B N Q1))
   (w:B.Hom (rO B (rO B M k) e) (rO B (rO B N h) d)),
   B.comp g.hom w=B.comp (homCast (C:=bS B) (cG (rO B M) l.symm) (cG (rO B N) k12.symm) u) f.hom ->
   B.comp (B.comp g.inv (homCast (C:=bS B) rfl (cG (rO B N) k12.symm) (B.id _))) u=
   B.comp w (B.comp f.inv (homCast (C:=bS B) rfl (cG (rO B M) l.symm) (B.id _))):=by
  intro P1 P2 l;subst l;intro Q1 Q2 k12;subst k12;intro u f g w hw;rw[q1,q1,bJ B,bJ B];rw[q1] at hw
  calc B.comp g.inv u
      = B.comp g.inv (B.comp u (B.id _)):=by rw[bJ B]
    _=B.comp g.inv (B.comp u (B.comp f.hom f.inv)):=by rw[f.inv_hom]
    _=B.comp g.inv (B.comp (B.comp u f.hom) f.inv):=by rw[←bA B u]
    _=B.comp g.inv (B.comp (B.comp g.hom w) f.inv):=by rw[←hw]
    _=B.comp (B.comp g.inv g.hom) (B.comp w f.inv):=by simp only[bA B]
    _=B.comp w f.inv:=by rw[g.hom_inv,bI B]
 exact q _ _ s.symm _ _ r.symm _ _ _ _ h1
theorem kj (C:sA)
  {X B0:C.Obj} {n:Nat} (Y:Fin n->C.Obj)
  (f g:C.Hom X (cO C (C.biproduct n Y) B0))
  (h:∀ j:Fin n,C.comp (C.tensorHom (C.proj Y j) (C.id B0)) f= C.comp (C.tensorHom (C.proj Y j) (C.id B0)) g):f=g:=by
 have a:C.id (cO C (C.biproduct n Y) B0)=
   zw C fun j:Fin n=>C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.tensorHom (C.proj Y j) (C.id B0)):=by
  calc C.id (cO C (C.biproduct n Y) B0)
      = C.tensorHom (C.id (C.biproduct n Y)) (C.id B0):=(tI C _ _).symm
    _=C.tensorHom (zw C fun j=>C.comp (C.inj Y j) (C.proj Y j)) (C.id B0):=cG (fun u=>C.tensorHom u (C.id B0)) (C.sum_inj_proj Y).symm
    _=zw C fun j=>C.tensorHom (C.comp (C.inj Y j) (C.proj Y j)) (C.id B0):=zu C _ _
    _=_:=qh C fun j=>by rw[←tC C,iC C]
 calc f=C.comp (C.id _) f:=(iC C _).symm
   _=C.comp (zw C fun j=>C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.tensorHom (C.proj Y j) (C.id B0))) f:=by rw[a]
   _=zw C fun j=>C.comp (C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.tensorHom (C.proj Y j) (C.id B0))) f:=qf C _ _
   _=zw C fun j=>C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.comp (C.tensorHom (C.proj Y j) (C.id B0)) f):=qh C fun j=>cA C _ _ _
   _=zw C fun j=>C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.comp (C.tensorHom (C.proj Y j) (C.id B0)) g):=qh C fun j=>cG _ (h j)
   _=zw C fun j=>C.comp (C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.tensorHom (C.proj Y j) (C.id B0))) g:=qh C fun j=>(cA C _ _ _).symm
   _=C.comp (zw C fun j=>C.comp (C.tensorHom (C.inj Y j) (C.id B0)) (C.tensorHom (C.proj Y j) (C.id B0))) g:=(qf C _ _).symm
   _=C.comp (C.id _) g:=by rw[←a]
   _=g:=iC C _
theorem ju (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (N:B.Obj) {X:C.Obj}
  (f g:C.Hom X ((z9 B C F (z9 B C G H)).obj N))
  (h:∀(k:Fin (2^B.pi0Obj N)) (j:Fin (2^B.pi0Obj (rO B N (fun i=>!(nC (B.pi0Obj N) k.1 i))))),
   let c:=nC (B.pi0Obj N) k.1
   let p:=rO B N (fun i=>!(c i))
   let d:=nC (B.pi0Obj p) j.1
   let a:=wo (yi B N c d)
   let b:=wo (fun t=>vj B N c d ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) (q0 _)))⟩)
   C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) a.1))) b))
    (C.proj (qo B C F (z9 B C G H) N) a)) f=
   C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) a.1))) b))
    (C.proj (qo B C F (z9 B C G H) N) a)) g):f=g:=by
 apply q6 (ql (ke B C F G H N));apply vd C (qo B C (z9 B C F G) H N);intro k;apply kj C (qo B C F G (rO B N (fun i=>!(nC (B.pi0Obj N) k.1 i))));intro j;apply q6 (ux B C F G H N k j);have e:=ku B C F G H N k j;have h1:∀ u:C.Hom X ((z9 B C F (z9 B C G H)).obj N),
   C.comp (ux B C F G H N k j).hom
    (C.comp (C.tensorHom (C.proj (qo B C F G (rO B N (fun i=>!(nC (B.pi0Obj N) k.1 i)))) j) (C.id _)) (C.comp (C.proj (qo B C (z9 B C F G) H N) k) (C.comp (v3 B C F G H N) u)))=
   C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) (wo (yi B N (nC (B.pi0Obj N) k.1) (nC _ j.1))).1))) (wo (fun t=>vj B N (nC (B.pi0Obj N) k.1) (nC _ j.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) (q0 _)))⟩)))) (C.proj (qo B C F (z9 B C G H) N) (wo (yi B N (nC (B.pi0Obj N) k.1) (nC _ j.1))))) u:=by
  intro u;have o:∀ {A1 A2 A3 A4 A5:C.Obj} (f4:C.Hom A4 A5) (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2),
    C.comp f4 (C.comp f3 (C.comp f2 f1))=C.comp (C.comp f4 (C.comp f3 f2)) f1:=by
   intro _ _ _ _ _ f4 f3 f2 f1;simp only[cA C]
  have l:∀ {A1 A2 A3 A4:C.Obj} (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2) (f0:C.Hom X A1),
    C.comp (C.comp f3 f2) (C.comp f1 f0)=C.comp f3 (C.comp (C.comp f2 f1) f0):=by
   intro _ _ _ _ f3 f2 f1 f0;simp only[cA C]
  calc C.comp (ux B C F G H N k j).hom
        (C.comp (C.tensorHom (C.proj _ j) (C.id _)) (C.comp (C.proj _ k) (C.comp (v3 B C F G H N) u)))
      = C.comp (C.comp (ux B C F G H N k j).hom (C.comp (C.tensorHom (C.proj _ j) (C.id _)) (C.proj _ k)))
          (C.comp (v3 B C F G H N) u):=o _ _ _ _
    _=C.comp (C.comp (C.comp (C.tensorHom (C.id _) (C.proj _ _)) (C.proj _ _)) (qx B C F G H N))
          (C.comp (v3 B C F G H N) u):=cG (fun v=>C.comp v _) e.symm
    _=C.comp (C.comp (C.tensorHom (C.id _) (C.proj _ _)) (C.proj _ _))
          (C.comp (C.comp (qx B C F G H N) (v3 B C F G H N)) u):=l _ _ _ _
    _=C.comp (C.comp (C.tensorHom (C.id _) (C.proj _ _)) (C.proj _ _)) u:=by erw[(ke B C F G H N).inv_hom,iC C]
 exact (h1 f).trans ((h k j).trans (h1 g).symm)
theorem wy (C:sA) {d c b a:C.Obj}
  (f:d=c) (e:b=a):
  homCast (C:=cS C) f e (C.zeroHom d b)=C.zeroHom c a:=by
 subst f;subst e;rfl
theorem v7 (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj)
  {P1 P2:Fin (B.pi0Obj M)->Bool} (a:P1=P2)
  (i:Fin (2^B.pi0Obj (rO B M (fun k=>!(P2 k))))):
  qo B C F G (rO B M (fun k=>!(P1 k)))
   ⟨i.1,lE i.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun k=>!(P k)))) a.symm)⟩=
  qo B C F G (rO B M (fun k=>!(P2 k))) i:=by
 subst a;rfl
theorem ws (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M:B.Obj)
  {P1 P2:Fin (B.pi0Obj M)->Bool} (a:P1=P2)
  (i:Fin (2^B.pi0Obj (rO B M P2))):
  qo B C F G (rO B M P1)
   ⟨i.1,lE i.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) a.symm)⟩=
  qo B C F G (rO B M P2) i:=by
 subst a;rfl
theorem pt (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) {M N:B.Obj} (W:B.Hom M N):
  C.comp (qx B C F G H N) (zf B C (z9 B C F G) H W)=
   C.comp (zf B C F (z9 B C G H) W) (qx B C F G H M):=by
 apply kk C (qo B C (z9 B C F G) H M);intro kM;apply a9 C (qo B C F G (rO B M (fun i=>!(nC (B.pi0Obj M) kM.1 i)))) _;intro jM;apply ju B C F G H N;intro kN jN
 let D:=nC (B.pi0Obj M) kM.1
 let lc:=rO B M (fun i=>!(D i))
 let lb:=nC (B.pi0Obj lc) jM.1
 let l6:=yi B M D lb
 let lk:=vj B M D lb
 let E:Fin (2^B.pi0Obj M):=wo l6
 let z:Fin (2^B.pi0Obj (rO B M (nC (B.pi0Obj M) E.1))):=wo (fun t=>lk ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 l6)))⟩)
 let K:=nC (B.pi0Obj N) kN.1
 let hz:=rO B N (fun i=>!(K i))
 let la:=nC (B.pi0Obj hz) jN.1
 let l5:=yi B N K la
 let lj:=vj B N K la
 let v:Fin (2^B.pi0Obj N):=wo l5
 let s:Fin (2^B.pi0Obj (rO B N (nC (B.pi0Obj N) v.1))):=wo (fun t=>lj ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) (q0 l5)))⟩)
 let J:∀(q:Fin (2^B.pi0Mor W)),
   Fin (2^B.pi0Mor (B.restrictMor W (fun c=>!(nC (B.pi0Mor W) q.1 c)))) ->
   C.Hom (cO C (qo B C F G lc jM) (H.obj (rO B M D)))
    (cO C (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) v.1 j)))) (qo B C G H (rO B N (nC (B.pi0Obj N) v.1)) s)):=fun q r =>
  let Q:=nC (B.pi0Mor W) q.1
  let R:=nC (B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))) r.1
  if hQM:z8 (fun i=>Q (B.srcMap W i)) D=true then
   if hQN:z8 (fun j=>Q (B.tgtMap W j)) K=true then
    let p:(fun i=>Q (B.srcMap W i))=D:=(q3 _ _).mp hQM
    let o:(fun j=>Q (B.tgtMap W j))=K:=(q3 _ _).mp hQN
    let lp:Fin (2^B.pi0Obj (rO B M (fun i=>!(Q (B.srcMap W i))))):=⟨jM.1,lE jM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) p.symm)⟩
    let ln:Fin (2^B.pi0Obj (rO B N (fun j=>!(Q (B.tgtMap W j))))):=⟨jN.1,lE jN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) o.symm)⟩
    C.comp (ux B C F G H N kN jN).hom
     (homCast (C:=cS C) (cY (cO C) (v7 B C F G M p jM) (cG (fun P=>H.obj (rO B M P)) p)) (cY (cO C) (v7 B C F G N o jN) (cG (fun P=>H.obj (rO B N P)) o)) (C.tensorHom (w6 B C F G (B.restrictMor W (fun c=>!(Q c))) lp ln R) (H.map (B.restrictMor W Q))))
   else C.zeroHom _ _
  else C.zeroHom _ _
 let I:∀(a:Fin (2^B.pi0Mor W)),
   Fin (2^B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) a.1))) ->
   C.Hom (cO C (qo B C F G lc jM) (H.obj (rO B M D)))
    (cO C (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) v.1 j)))) (qo B C G H (rO B N (nC (B.pi0Obj N) v.1)) s)):=fun a b =>
  let d:=nC (B.pi0Mor W) a.1
  let e:=nC (B.pi0Mor (B.restrictMor W d)) b.1
  if x:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true then
   if y:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true then
    let p:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x
    let o:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y
    let lu:Fin (2^B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))):=⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) p.symm)⟩
    let ls:Fin (2^B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))):=⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) o.symm)⟩
    C.comp
     (homCast (C:=cS C) (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) p) (ws B C G H M p z)) (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) o) (ws B C G H N o s)) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (w6 B C G H (B.restrictMor W d) lu ls e)))
     (ux B C F G H M kM jM).hom
   else C.zeroHom _ _
  else C.zeroHom _ _
 have x2:C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) v.1))) s))
    (C.proj (qo B C F (z9 B C G H) N) v))
   (C.comp (C.comp (C.comp (qx B C F G H N) (zf B C (z9 B C F G) H W)) (C.inj (qo B C (z9 B C F G) H M) kM)) (C.tensorHom (C.inj (qo B C F G lc) jM) (C.id _)))=
   zw C fun q=>zw C fun r=>J q r:=by
  have h1:C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) v.1))) s))
     (C.proj (qo B C F (z9 B C G H) N) v))
    (C.comp (C.comp (C.comp (qx B C F G H N) (zf B C (z9 B C F G) H W)) (C.inj (qo B C (z9 B C F G) H M) kM)) (C.tensorHom (C.inj (qo B C F G lc) jM) (C.id _)))=
    C.comp (ux B C F G H N kN jN).hom
     (C.comp (C.tensorHom (C.proj (qo B C F G hz) jN) (C.id _)) (C.comp (C.comp (C.proj (qo B C (z9 B C F G) H N) kN) (C.comp (zf B C (z9 B C F G) H W) (C.inj (qo B C (z9 B C F G) H M) kM))) (C.tensorHom (C.inj (qo B C F G lc) jM) (C.id _)))):=by
   have l4:∀ {A1 A2 A3 A4 A5 A6:C.Obj} (f5:C.Hom A5 A6) (f4:C.Hom A4 A5)
     (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2),
     C.comp f5 (C.comp (C.comp (C.comp f4 f3) f2) f1)=
      C.comp (C.comp f5 f4) (C.comp (C.comp f3 f2) f1):=by
    intro _ _ _ _ _ _ f5 f4 f3 f2 f1;simp only[cA C]
   have Z:∀ {A1 A2 A3 A4 A5 A6 A7:C.Obj} (f6:C.Hom A6 A7) (f5:C.Hom A5 A6)
     (f4:C.Hom A4 A5) (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2),
     C.comp (C.comp f6 (C.comp f5 f4)) (C.comp (C.comp f3 f2) f1)=
      C.comp f6 (C.comp f5 (C.comp (C.comp f4 (C.comp f3 f2)) f1)):=by
    intro _ _ _ _ _ _ _ f6 f5 f4 f3 f2 f1;simp only[cA C]
   exact (l4 _ _ _ _ _).trans ((cG (fun u=>C.comp u _) (ku B C F G H N kN jN)).trans (Z _ _ _ _ _ _))
  erw[h1,zm,qf,qm,qm]
  apply qh C;intro q
  let Q:=nC (B.pi0Mor W) q.1
  by_cases hQM:z8 (fun i=>Q (B.srcMap W i)) D=true
  ·by_cases hQN:z8 (fun j=>Q (B.tgtMap W j)) K=true
   ·have S:(zw C fun r=>J q r)=zw C fun r =>
      let R:=nC (B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))) r.1
      let p:(fun i=>Q (B.srcMap W i))=D:=(q3 _ _).mp hQM
      let o:(fun j=>Q (B.tgtMap W j))=K:=(q3 _ _).mp hQN
      let lp:Fin (2^B.pi0Obj (rO B M (fun i=>!(Q (B.srcMap W i))))):=⟨jM.1,lE jM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) p.symm)⟩
      let ln:Fin (2^B.pi0Obj (rO B N (fun j=>!(Q (B.tgtMap W j))))):=⟨jN.1,lE jN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) o.symm)⟩
      C.comp (ux B C F G H N kN jN).hom
       (homCast (C:=cS C) (cY (cO C) (v7 B C F G M p jM) (cG (fun P=>H.obj (rO B M P)) p)) (cY (cO C) (v7 B C F G N o jN) (cG (fun P=>H.obj (rO B N P)) o)) (C.tensorHom (w6 B C F G (B.restrictMor W (fun c=>!(Q c))) lp ln R) (H.map (B.restrictMor W Q)))):=
     qh C fun r=>by dsimp only[J];rw[dif_pos hQM,dif_pos hQN]
    rw[S];have p:(fun i=>Q (B.srcMap W i))=D:=(q3 _ _).mp hQM;have o:(fun j=>Q (B.tgtMap W j))=K:=(q3 _ _).mp hQN;rw[zp B C (z9 B C F G) H W kM kN Q p o];have ld:∀(PM:Fin (B.pi0Obj M)->Bool) (X:(fun i=>Q (B.srcMap W i))=PM)
      (PN:Fin (B.pi0Obj N)->Bool) (V:(fun j=>Q (B.tgtMap W j))=PN)
      (iM:Fin (2^B.pi0Obj (rO B M (fun i=>!(PM i)))))
      (iN:Fin (2^B.pi0Obj (rO B N (fun j=>!(PN j)))))
      (g:C.Hom (cO C (qo B C F G (rO B N (fun j=>!(PN j))) iN) (H.obj (rO B N PN))) (cO C (F.obj (rO B N (fun j=>!(nC (B.pi0Obj N) v.1 j)))) (qo B C G H (rO B N (nC (B.pi0Obj N) v.1)) s))),
      C.comp g (C.comp (C.tensorHom (C.proj (qo B C F G (rO B N (fun j=>!(PN j)))) iN) (C.id _)) (C.comp (homCast (C:=cS C) (cG (qs B C (z9 B C F G) H M) X) (cG (qs B C (z9 B C F G) H N) V) (C.tensorHom (zf B C F G (B.restrictMor W (fun c=>!(Q c)))) (H.map (B.restrictMor W Q)))) (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(PM i)))) iM) (C.id _))))=
      zw C fun r:Fin (2^B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))) =>C.comp g (homCast (C:=cS C) (cY (cO C) (v7 B C F G M X iM) (cG (fun P=>H.obj (rO B M P)) X)) (cY (cO C) (v7 B C F G N V iN) (cG (fun P=>H.obj (rO B N P)) V)) (C.tensorHom (w6 B C F G (B.restrictMor W (fun c=>!(Q c))) ⟨iM.1,lE iM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) X.symm)⟩ ⟨iN.1,lE iN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) V.symm)⟩ (nC _ r.1)) (H.map (B.restrictMor W Q)))):=by
     intro PM X;subst X;intro PN V;subst V;intro iM iN g
     erw[q1,←tC C,cI C,←tC C,iC C,zm,
      zu,qm]
     exact qh C fun r=>by erw[q1]
    exact ld D p K o jM jN (ux B C F G H N kN jN).hom
   ·have S:(zw C fun r=>J q r)=C.zeroHom _ _:=
     y0 C _ fun r=>by dsimp only[J];rw[dif_pos hQM,dif_neg hQN]
    erw[S,qz B C (z9 B C F G) H W kM kN Q (fun h=>hQN ((q3 _ _).mpr h)),
     zC C,cZ C,cZ C]
  ·have S:(zw C fun r=>J q r)=C.zeroHom _ _:=
    y0 C _ fun r=>by dsimp only[J];rw[dif_neg hQM]
   erw[S,z1 B C (z9 B C F G) H W kM kN Q (fun h=>hQM ((q3 _ _).mpr h)),
    zC C,cZ C,cZ C]
 have x1:C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) v.1))) s))
    (C.proj (qo B C F (z9 B C G H) N) v))
   (C.comp (C.comp (C.comp (zf B C F (z9 B C G H) W) (qx B C F G H M)) (C.inj (qo B C (z9 B C F G) H M) kM)) (C.tensorHom (C.inj (qo B C F G lc) jM) (C.id _)))=
   zw C fun a=>zw C fun b=>I a b:=by
  have h1:C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) v.1))) s))
     (C.proj (qo B C F (z9 B C G H) N) v))
    (C.comp (C.comp (C.comp (zf B C F (z9 B C G H) W) (qx B C F G H M)) (C.inj (qo B C (z9 B C F G) H M) kM)) (C.tensorHom (C.inj (qo B C F G lc) jM) (C.id _)))=
    C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N (nC (B.pi0Obj N) v.1))) s)) (C.comp (C.comp (C.proj (qo B C F (z9 B C G H) N) v) (C.comp (zf B C F (z9 B C G H) W) (C.inj (qo B C F (z9 B C G H) M) E))) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M (nC (B.pi0Obj M) E.1))) z))))
     (ux B C F G H M kM jM).hom:=by
   have l4:∀ {A1 A2 A3 A4 A5 A6:C.Obj} (f5:C.Hom A5 A6) (f4:C.Hom A4 A5)
     (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2),
     C.comp f5 (C.comp (C.comp (C.comp f4 f3) f2) f1)=
      C.comp f5 (C.comp f4 (C.comp f3 (C.comp f2 f1))):=by
    intro _ _ _ _ _ _ f5 f4 f3 f2 f1;simp only[cA C]
   have Z:∀ {A1 A2 A3 A4 A5 A6 A7:C.Obj} (f6:C.Hom A6 A7) (f5:C.Hom A5 A6)
     (f4:C.Hom A4 A5) (f3:C.Hom A3 A4) (f2:C.Hom A2 A3) (f1:C.Hom A1 A2),
     C.comp (C.comp f6 f5) (C.comp f4 (C.comp f3 (C.comp f2 f1)))=
      C.comp (C.comp f6 (C.comp (C.comp f5 (C.comp f4 f3)) f2)) f1:=by
    intro _ _ _ _ _ _ _ f6 f5 f4 f3 f2 f1;simp only[cA C]
   exact (l4 _ _ _ _ _).trans ((cG (fun u=>C.comp _ (C.comp _ u)) (yr B C F G H M kM jM)).trans (Z _ _ _ _ _ _))
  erw[h1,zm,qf,qm,qf]
  apply qh C;intro a
  let d:=nC (B.pi0Mor W) a.1
  by_cases x:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true
  ·by_cases y:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true
   ·have O:(zw C fun b=>I a b)=zw C fun b =>
      let e:=nC (B.pi0Mor (B.restrictMor W d)) b.1
      let p:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x
      let o:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y
      let lu:Fin (2^B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))):=⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) p.symm)⟩
      let ls:Fin (2^B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))):=⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) o.symm)⟩
      C.comp
       (homCast (C:=cS C) (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) p) (ws B C G H M p z)) (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) o) (ws B C G H N o s)) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (w6 B C G H (B.restrictMor W d) lu ls e)))
       (ux B C F G H M kM jM).hom:=
     qh C fun b=>by dsimp only[I];rw[dif_pos x,dif_pos y]
    rw[O];have p:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x;have o:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y;rw[zp B C F (z9 B C G H) W E v d p o];have ld:∀(PM:Fin (B.pi0Obj M)->Bool) (X:(fun i=>d (B.srcMap W i))=PM)
      (PN:Fin (B.pi0Obj N)->Bool) (V:(fun j=>d (B.tgtMap W j))=PN)
      (iM:Fin (2^B.pi0Obj (rO B M PM)))
      (iN:Fin (2^B.pi0Obj (rO B N PN)))
      (g:C.Hom (cO C (qo B C F G lc jM) (H.obj (rO B M D))) (cO C (F.obj (rO B M (fun i=>!(PM i)))) (qo B C G H (rO B M PM) iM))),
      C.comp (C.comp (C.tensorHom (C.id _) (C.proj (qo B C G H (rO B N PN)) iN)) (C.comp (homCast (C:=cS C) (cG (qs B C F (z9 B C G H) M) X) (cG (qs B C F (z9 B C G H) N) V) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (zf B C G H (B.restrictMor W d)))) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M PM)) iM)))) g=
      zw C fun b:Fin (2^B.pi0Mor (B.restrictMor W d)) =>C.comp (homCast (C:=cS C) (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) X) (ws B C G H M X iM)) (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) V) (ws B C G H N V iN)) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (w6 B C G H (B.restrictMor W d) ⟨iM.1,lE iM.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) X.symm)⟩ ⟨iN.1,lE iN.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) V.symm)⟩ (nC _ b.1)))) g:=by
     intro PM X;subst X;intro PN V;subst V;intro iM iN g
     erw[q1,←tC C,cI C,←tC C,iC C,zm,
      zb,qf]
     exact qh C fun b=>by erw[q1]
    exact ld _ p _ o z s (ux B C F G H M kM jM).hom
   ·have O:(zw C fun b=>I a b)=C.zeroHom _ _:=
     y0 C _ fun b=>by dsimp only[I];rw[dif_pos x,dif_neg y]
    erw[O,qz B C F (z9 B C G H) W E v d (fun h=>y ((q3 _ _).mpr h)),
     zC C,cZ C,zC C]
  ·have O:(zw C fun b=>I a b)=C.zeroHom _ _:=
    y0 C _ fun b=>by dsimp only[I];rw[dif_neg x]
   erw[O,z1 B C F (z9 B C G H) W E v d (fun h=>x ((q3 _ _).mpr h)),
    zC C,cZ C,zC C]
 refine x2.trans (Eq.trans ?_ x1.symm);have hm:=jw B W;refine jj C J I
  (fun q r=>wo (ue B W (nC (B.pi0Mor W) q.1) (nC _ r.1)))
  (fun q r=>wo (fun t=>kv B W (nC (B.pi0Mor W) q.1) (nC _ r.1) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (q0 _))⟩))
  (fun a b=>wo (kq B W (nC (B.pi0Mor W) a.1) (nC _ b.1)))
  (fun a b=>wo (fun t=>pn B W (nC (B.pi0Mor W) a.1) (nC _ b.1) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (fE fun c=>cG (!·) (cF (q0 _) c)))⟩))
  hm.1 hm.2 ?_
 intro q r
 let Q:=nC (B.pi0Mor W) q.1
 let R:=nC (B.pi0Mor (B.restrictMor W (fun c=>!(Q c)))) r.1
 let d:=ue B W Q R
 let e:=kv B W Q R
 let a:=wo d
 let b:Fin (2^B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) a.1))):=wo (fun t=>e ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) (q0 d))⟩)
 have x7:nC (B.pi0Mor W) a.1=d:=q0 d;have x8:nC (B.pi0Mor (B.restrictMor W (nC (B.pi0Mor W) a.1))) b.1=
   fun t=>e ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) x7)⟩:=
  q0 _
 have ho:I a b=
   if x:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true then
    if y:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true then
     let p:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x
     let o:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y
     let lu:Fin (2^B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))):=⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) p.symm)⟩
     let ls:Fin (2^B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))):=⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) o.symm)⟩
     C.comp
      (homCast (C:=cS C) (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) p) (ws B C G H M p z)) (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) o) (ws B C G H N o s)) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (w6 B C G H (B.restrictMor W d) lu ls e)))
      (ux B C F G H M kM jM).hom
    else C.zeroHom _ _
   else C.zeroHom _ _:=by
  have x0:∀(P1 P2:Fin (B.pi0Mor W)->Bool) (w:P1=P2)
    (S1:Fin (B.pi0Mor (B.restrictMor W P1))->Bool)
    (S2:Fin (B.pi0Mor (B.restrictMor W P2))->Bool)
    (L:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Mor (B.restrictMor W P)) w)⟩),
    (if x:z8 (fun i=>P1 (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true then
     if y:z8 (fun j=>P1 (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true then
      let p:(fun i=>P1 (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x
      let o:(fun j=>P1 (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y
      let lu:Fin (2^B.pi0Obj (rO B M (fun i=>P1 (B.srcMap W i)))):=⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) p.symm)⟩
      let ls:Fin (2^B.pi0Obj (rO B N (fun j=>P1 (B.tgtMap W j)))):=⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) o.symm)⟩
      C.comp
       (homCast (C:=cS C)
        (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) p) (ws B C G H M p z))
        (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) o) (ws B C G H N o s))
        (C.tensorHom (F.map (B.restrictMor W (fun c=>!(P1 c)))) (w6 B C G H (B.restrictMor W P1) lu ls S1)))
       (ux B C F G H M kM jM).hom
     else C.zeroHom _ _
    else C.zeroHom _ _)=
    (if x:z8 (fun i=>P2 (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true then
     if y:z8 (fun j=>P2 (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true then
      let p:(fun i=>P2 (B.srcMap W i))=nC (B.pi0Obj M) E.1:=(q3 _ _).mp x
      let o:(fun j=>P2 (B.tgtMap W j))=nC (B.pi0Obj N) v.1:=(q3 _ _).mp y
      let lu:Fin (2^B.pi0Obj (rO B M (fun i=>P2 (B.srcMap W i)))):=⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) p.symm)⟩
      let ls:Fin (2^B.pi0Obj (rO B N (fun j=>P2 (B.tgtMap W j)))):=⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) o.symm)⟩
      C.comp
       (homCast (C:=cS C)
        (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) p) (ws B C G H M p z))
        (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) o) (ws B C G H N o s))
        (C.tensorHom (F.map (B.restrictMor W (fun c=>!(P2 c)))) (w6 B C G H (B.restrictMor W P2) lu ls S2)))
       (ux B C F G H M kM jM).hom
     else C.zeroHom _ _
    else C.zeroHom _ _):=by
   intro P1 P2 w;subst w;intro S1 S2 L
   have:S1=S2:=fE fun t=>L t
   subst this;rfl
  exact x0 _ d x7 _ e (fun t=>cF x8 t)
 rw[ho];have hr:∀(p:(fun i=>Q (B.srcMap W i))=D) (o:(fun j=>Q (B.tgtMap W j))=K)
   (hf:(fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))= nC _ (⟨jM.1,lE jM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) p.symm)⟩:Fin _).1)
   (he:(fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))= nC _ (⟨jN.1,lE jN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) o.symm)⟩:Fin _).1),
   ((fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1) ∧
   ((fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1) ∧
   (∀(x:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1), (fun t=>e (B.srcMap (B.restrictMor W d) t))= nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1) ∧
   (∀(y:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1), (fun t=>e (B.tgtMap (B.restrictMor W d) t))= nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1):=by
  intro p o hf he;have h1:(fun i=>d (B.srcMap W i))=l6:=by
   rw[ja B W Q R];have Y:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (w:P1=P2)
     (S1:Fin (B.pi0Obj (rO B M (fun i=>!(P1 i))))->Bool)
     (S2:Fin (B.pi0Obj (rO B M (fun i=>!(P2 i))))->Bool)
     (L:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) w)⟩),
     yi B M P1 S1=yi B M P2 S2:=by
    intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;rfl
   exact Y _ D p _ lb (fun t=>by rw[cF hf t];simp[lb,lc,nC,natToColor])
  have h2:(fun j=>d (B.tgtMap W j))=l5:=by
   rw[jb B W Q R];have Y:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (w:P1=P2)
     (S1:Fin (B.pi0Obj (rO B N (fun j=>!(P1 j))))->Bool)
     (S2:Fin (B.pi0Obj (rO B N (fun j=>!(P2 j))))->Bool)
     (L:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) w)⟩),
     yi B N P1 S1=yi B N P2 S2:=by
    intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;rfl
   exact Y _ K o _ la (fun t=>by rw[cF he t];simp[la,hz,nC,natToColor])
  refine ⟨h1.trans (q0 l6).symm,h2.trans (q0 l5).symm,?_,?_⟩
  ·intro x
   funext t;dsimp only[d,e];rw[cF (ae B W Q R) t];have h4:(fun u=>nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) E.1))) z.1 u)=
     fun u=>lk ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) (q0 l6)))⟩:=
    q0 _
   have h5:nC (B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))) z.1 t=
     lk ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) h1))⟩:=by
    have hb:nC (B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))) z.1 t=
      nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) E.1))) z.1
       ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) x))⟩:=by
     simp[nC,natToColor]
    rw[hb,cF h4]
   rw[h5];have Y:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (w:P1=P2)
     (S1:Fin (B.pi0Obj (rO B M (fun i=>!(P1 i))))->Bool)
     (S2:Fin (B.pi0Obj (rO B M (fun i=>!(P2 i))))->Bool)
     (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) w)⟩)
     (u1:Fin (B.pi0Obj (rO B M (yi B M P1 S1))))
     (u2:Fin (B.pi0Obj (rO B M (yi B M P2 S2)))),u1.1=u2.1 ->
     vj B M P1 S1 u1=vj B M P2 S2 u2:=by
    intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
   exact Y _ D p _ lb (fun u=>by rw[cF hf u];simp[lb,lc,nC,natToColor]) _ _ rfl
  ·intro y
   funext t;dsimp only[d,e];rw[cF (af B W Q R) t];have h4:(fun u=>nC (B.pi0Obj (rO B N (nC (B.pi0Obj N) v.1))) s.1 u)=
     fun u=>lj ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B N) (q0 l5)))⟩:=
    q0 _
   have h5:nC (B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))) s.1 t=
     lj ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) h2))⟩:=by
    have hb:nC (B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))) s.1 t=
      nC (B.pi0Obj (rO B N (nC (B.pi0Obj N) v.1))) s.1
       ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) y))⟩:=by
     simp[nC,natToColor]
    rw[hb,cF h4]
   rw[h5];have Y:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (w:P1=P2)
     (S1:Fin (B.pi0Obj (rO B N (fun j=>!(P1 j))))->Bool)
     (S2:Fin (B.pi0Obj (rO B N (fun j=>!(P2 j))))->Bool)
     (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) w)⟩)
     (u1:Fin (B.pi0Obj (rO B N (yi B N P1 S1))))
     (u2:Fin (B.pi0Obj (rO B N (yi B N P2 S2)))),u1.1=u2.1 ->
     vj B N P1 S1 u1=vj B N P2 S2 u2:=by
    intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
   exact Y _ K o _ la (fun u=>by rw[cF he u];simp[la,hz,nC,natToColor]) _ _ rfl
 have l7:∀(x:(fun i=>d (B.srcMap W i))=nC (B.pi0Obj M) E.1)
   (y:(fun j=>d (B.tgtMap W j))=nC (B.pi0Obj N) v.1)
   (lm:(fun t=>e (B.srcMap (B.restrictMor W d) t))= nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1)
   (ll:(fun t=>e (B.tgtMap (B.restrictMor W d) t))= nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1),
   ((fun i=>Q (B.srcMap W i))=D) ∧
   ((fun j=>Q (B.tgtMap W j))=K) ∧
   (∀(p:(fun i=>Q (B.srcMap W i))=D), (fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))= nC _ (⟨jM.1,lE jM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) p.symm)⟩:Fin _).1) ∧
   (∀(o:(fun j=>Q (B.tgtMap W j))=K), (fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))= nC _ (⟨jN.1,lE jN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) o.symm)⟩:Fin _).1):=by
  intro x y lm ll;have U:(fun i=>d (B.srcMap W i))=l6:=x.trans (q0 l6);have T:(fun j=>d (B.tgtMap W j))=l5:=y.trans (q0 l5);have l1:∀ t,e (B.srcMap (B.restrictMor W d) t)=lk ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) U))⟩:=by
   intro t;rw[cF lm t];have h4:(fun u=>nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) E.1))) z.1 u)=
     fun u=>lk ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B M) (q0 l6)))⟩:=
    q0 _
   have hb:nC (B.pi0Obj (rO B M (fun i=>d (B.srcMap W i)))) z.1 t=
     nC (B.pi0Obj (rO B M (nC (B.pi0Obj M) E.1))) z.1
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) x))⟩:=by simp[nC,natToColor]
   rw[hb,cF h4]
  have l0:∀ t,e (B.tgtMap (B.restrictMor W d) t)=lj ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) T))⟩:=by
   intro t;rw[cF ll t];have h4:(fun u=>nC (B.pi0Obj (rO B N (nC (B.pi0Obj N) v.1))) s.1 u)=
     fun u=>lj ⟨u.1,lE u.2 (cG B.pi0Obj (cG (rO B N) (q0 l5)))⟩:=
    q0 _
   have hb:nC (B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j)))) s.1 t=
     nC (B.pi0Obj (rO B N (nC (B.pi0Obj N) v.1))) s.1
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) y))⟩:=by simp[nC,natToColor]
   rw[hb,cF h4]
  have p:(fun i=>Q (B.srcMap W i))=D:=by
   calc (fun i=>Q (B.srcMap W i))
       = fun i=>py B W d e (B.srcMap W i):=cG (fun f=>fun i=>f (B.srcMap W i)) (ug B W Q R).symm
     _=wb B M (fun i=>d (B.srcMap W i)) (fun t=>e (B.srcMap (B.restrictMor W d) t)):=v1 B W d e
     _=wb B M l6 lk:=by
         have Y:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (w:P1=P2)
             (S1:Fin (B.pi0Obj (rO B M P1))->Bool) (S2:Fin (B.pi0Obj (rO B M P2))->Bool)
             (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B M P)) w)⟩),
             wb B M P1 S1=wb B M P2 S2:=by
           intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;rfl
         exact Y _ l6 U _ lk l1
     _=D:=z7 B M D lb
  have o:(fun j=>Q (B.tgtMap W j))=K:=by
   calc (fun j=>Q (B.tgtMap W j))
       = fun j=>py B W d e (B.tgtMap W j):=cG (fun f=>fun j=>f (B.tgtMap W j)) (ug B W Q R).symm
     _=wb B N (fun j=>d (B.tgtMap W j)) (fun t=>e (B.tgtMap (B.restrictMor W d) t)):=yx B W d e
     _=wb B N l5 lj:=by
         have Y:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (w:P1=P2)
             (S1:Fin (B.pi0Obj (rO B N P1))->Bool) (S2:Fin (B.pi0Obj (rO B N P2))->Bool)
             (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B N P)) w)⟩),
             wb B N P1 S1=wb B N P2 S2:=by
           intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;rfl
         exact Y _ l5 T _ lj l0
     _=K:=z7 B N K la
  refine ⟨p,o,?_,?_⟩
  ·intro hM1;funext t
   have hc:B.restrictInc M (fun i=>!(Q (B.srcMap W i))) t=B.restrictInc M (fun i=>!(D i))
     ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) hM1)⟩:=by
    have Y:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (w:P1=P2)
      (u1:Fin (B.pi0Obj (rO B M P1))) (u2:Fin (B.pi0Obj (rO B M P2))),
      u1.1=u2.1->B.restrictInc M P1 u1=B.restrictInc M P2 u2:=by
     intro P1 P2 w;subst w;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
    exact Y _ _ (fE fun i=>cG (!·) (cF hM1 i)) t _ rfl
   have hd:py B W (fun c=>!(Q c)) R (B.srcMap W (B.restrictInc M (fun i=>!(Q (B.srcMap W i))) t))=
     R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t):=by
    rw[←B.restrictMorInc_src W (fun c=>!(Q c)) t];exact (ww B W (fun c=>!(Q c)) R _ (B.restrictMorInc_mem W (fun c=>!(Q c)) _)).trans (cG R (B.restrictMorPre_inc W (fun c=>!(Q c)) _))
   have lg:py B W d (fun u=>!(e u)) (B.srcMap W (B.restrictInc M (fun i=>!(Q (B.srcMap W i))) t))=
     wb B M l6 (fun u=>!(lk u)) (B.restrictInc M (fun i=>!(D i)) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) hM1)⟩):=by
    rw[cF (v1 B W d (fun u=>!(e u))) _,hc];have Y:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (w:P1=P2)
      (S1:Fin (B.pi0Obj (rO B M P1))->Bool) (S2:Fin (B.pi0Obj (rO B M P2))->Bool)
      (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B M P)) w)⟩) i,
      wb B M P1 S1 i=wb B M P2 S2 i:=by
     intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;intro _;rfl
    exact Y _ l6 U _ (fun u=>!(lk u)) (fun u=>cG (!·) (l1 u)) _
   have lf:wb B M l6 (fun u=>!(lk u)) (B.restrictInc M (fun i=>!(D i)) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) hM1)⟩)=
     lb ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B M (fun i=>!(P i)))) hM1)⟩:=by
    rw[zr B M D lb];exact (zk B M (fun i=>!(D i)) lb _ (B.restrictInc_mem M (fun i=>!(D i)) _)).trans (cG lb (B.restrictPre_inc M (fun i=>!(D i)) _))
   refine hd.symm.trans ((cF (yu B W Q R).symm _).trans (lg.trans (lf.trans ?_)));simp[lb,lc,nC,natToColor]
  ·intro hN1;funext t
   have hc:B.restrictInc N (fun j=>!(Q (B.tgtMap W j))) t=B.restrictInc N (fun j=>!(K j))
     ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) hN1)⟩:=by
    have Y:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (w:P1=P2)
      (u1:Fin (B.pi0Obj (rO B N P1))) (u2:Fin (B.pi0Obj (rO B N P2))),
      u1.1=u2.1->B.restrictInc N P1 u1=B.restrictInc N P2 u2:=by
     intro P1 P2 w;subst w;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
    exact Y _ _ (fE fun j=>cG (!·) (cF hN1 j)) t _ rfl
   have hd:py B W (fun c=>!(Q c)) R (B.tgtMap W (B.restrictInc N (fun j=>!(Q (B.tgtMap W j))) t))=
     R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t):=by
    rw[←B.restrictMorInc_tgt W (fun c=>!(Q c)) t];exact (ww B W (fun c=>!(Q c)) R _ (B.restrictMorInc_mem W (fun c=>!(Q c)) _)).trans (cG R (B.restrictMorPre_inc W (fun c=>!(Q c)) _))
   have lg:py B W d (fun u=>!(e u)) (B.tgtMap W (B.restrictInc N (fun j=>!(Q (B.tgtMap W j))) t))=
     wb B N l5 (fun u=>!(lj u)) (B.restrictInc N (fun j=>!(K j)) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) hN1)⟩):=by
    rw[cF (yx B W d (fun u=>!(e u))) _,hc];have Y:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (w:P1=P2)
      (S1:Fin (B.pi0Obj (rO B N P1))->Bool) (S2:Fin (B.pi0Obj (rO B N P2))->Bool)
      (L:∀ u,S1 u=S2 ⟨u.1,lE u.2 (cG (fun P=>B.pi0Obj (rO B N P)) w)⟩) j,
      wb B N P1 S1 j=wb B N P2 S2 j:=by
     intro P1 P2 w;subst w;intro S1 S2 L;have:S1=S2:=funext L;subst this;intro _;rfl
    exact Y _ l5 T _ (fun u=>!(lj u)) (fun u=>cG (!·) (l0 u)) _
   have lf:wb B N l5 (fun u=>!(lj u)) (B.restrictInc N (fun j=>!(K j)) ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) hN1)⟩)=
     la ⟨t.1,lE t.2 (cG (fun P=>B.pi0Obj (rO B N (fun j=>!(P j)))) hN1)⟩:=by
    rw[zr B N K la];exact (zk B N (fun j=>!(K j)) la _ (B.restrictInc_mem N (fun j=>!(K j)) _)).trans (cG la (B.restrictPre_inc N (fun j=>!(K j)) _))
   refine hd.symm.trans ((cF (yu B W Q R).symm _).trans (lg.trans (lf.trans ?_)));simp[la,hz,nC,natToColor]
 dsimp only[J]
 by_cases hQM:z8 (fun i=>Q (B.srcMap W i)) D=true
 ·rw[dif_pos hQM]
  by_cases hQN:z8 (fun j=>Q (B.tgtMap W j)) K=true
  ·rw[dif_pos hQN];have p:(fun i=>Q (B.srcMap W i))=D:=(q3 _ _).mp hQM;have o:(fun j=>Q (B.tgtMap W j))=K:=(q3 _ _).mp hQN
   let lp:Fin (2^B.pi0Obj (rO B M (fun i=>!(Q (B.srcMap W i))))):=⟨jM.1,lE jM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) p.symm)⟩
   let ln:Fin (2^B.pi0Obj (rO B N (fun j=>!(Q (B.tgtMap W j))))):=⟨jN.1,lE jN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) o.symm)⟩
   by_cases hRM_c:z8 (fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t)) (nC _ lp.1)=true
   ·by_cases hRN_c:z8 (fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t)) (nC _ ln.1)=true
    ·have hf:(fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ lp.1:=(q3 _ _).mp hRM_c
     have he:(fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ ln.1:=(q3 _ _).mp hRN_c;have ⟨x,y,hBM_f,hBN_f⟩:=hr p o hf he;have l:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true:=(q3 _ _).mpr x;have k:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true:=(q3 _ _).mpr y;rw[dif_pos l,dif_pos k];rw[zp B C F G (B.restrictMor W (fun c=>!(Q c))) lp ln R hf he];rw[zp B C G H (B.restrictMor W d) _ _ e (hBM_f x) (hBN_f y)];have hl:∀(PM:Fin (B.pi0Obj M)->Bool) (X:(fun i=>Q (B.srcMap W i))=PM)
       (PN:Fin (B.pi0Obj N)->Bool) (V:(fun j=>Q (B.tgtMap W j))=PN)
       (iM:Fin (2^B.pi0Obj (rO B M (fun i=>!(PM i)))))
       (iN:Fin (2^B.pi0Obj (rO B N (fun j=>!(PN j)))))
       (lr:(fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ (⟨iM.1,lE iM.2 (cG (fun P=>2^B.pi0Obj (rO B M (fun i=>!(P i)))) X.symm)⟩:Fin _).1)
       (lq:(fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ (⟨iN.1,lE iN.2 (cG (fun P=>2^B.pi0Obj (rO B N (fun j=>!(P j)))) V.symm)⟩:Fin _).1)
       (AM:Fin (B.pi0Obj M)->Bool) (U:(fun i=>d (B.srcMap W i))=AM) (li:AM=yi B M PM (nC _ iM.1))
       (AN:Fin (B.pi0Obj N)->Bool) (T:(fun j=>d (B.tgtMap W j))=AN) (lh:AN=yi B N PN (nC _ iN.1))
       (bM0:Fin (2^B.pi0Obj (rO B M AM)))
       (bN0:Fin (2^B.pi0Obj (rO B N AN)))
       (l1:(fun t=>e (B.srcMap (B.restrictMor W d) t))=nC _ (⟨bM0.1,lE bM0.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) U.symm)⟩:Fin _).1)
       (l0:(fun t=>e (B.tgtMap (B.restrictMor W d) t))=nC _ (⟨bN0.1,lE bN0.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) T.symm)⟩:Fin _).1),
       let hk:=q2 (rC B M (fun i=>!(PM i)) (fun t=>!(nC _ iM.1 t)))
        (qj (bS B) (cG (rO B M) ((z6 B M PM (nC _ iM.1)).symm.trans (fE fun i=>cG (!·) (cF li.symm i)))))
       let hy:=q2 (rC B N (fun j=>!(PN j)) (fun t=>!(nC _ iN.1 t)))
        (qj (bS B) (cG (rO B N) ((z6 B N PN (nC _ iN.1)).symm.trans (fE fun j=>cG (!·) (cF lh.symm j)))))
       let x6:wb B M (fun i=>!(PM i)) (nC _ iM.1)=wb B M AM (fun t=>!(nC _ bM0.1 t)):=by subst X;subst U;have h1:nC _ iM.1=fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t):=lr.symm;have h2:nC _ bM0.1=fun t=>e (B.srcMap (B.restrictMor W d) t):=l1.symm;rw[h1,h2];exact (v1 B W (fun c=>!(Q c)) R).symm.trans ((cG (fun f=>fun i=>f (B.srcMap W i)) (yu B W Q R).symm).trans (v1 B W d (fun t=>!(e t))))
       let x5:wb B N (fun j=>!(PN j)) (nC _ iN.1)=wb B N AN (fun t=>!(nC _ bN0.1 t)):=by subst V;subst T;have h1:nC _ iN.1=fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t):=lq.symm;have h2:nC _ bN0.1=fun t=>e (B.tgtMap (B.restrictMor W d) t):=l0.symm;rw[h1,h2];exact (yx B W (fun c=>!(Q c)) R).symm.trans ((cG (fun f=>fun j=>f (B.tgtMap W j)) (yu B W Q R).symm).trans (yx B W d (fun t=>!(e t))))
       let hj:=q2 (rC B M (fun i=>!(PM i)) (nC _ iM.1))
        (q2 (qj (bS B) (cG (rO B M) x6)) (ql (rC B M AM (fun t=>!(nC _ bM0.1 t)))))
       let hx:=q2 (rC B N (fun j=>!(PN j)) (nC _ iN.1))
        (q2 (qj (bS B) (cG (rO B N) x5)) (ql (rC B N AN (fun t=>!(nC _ bN0.1 t)))))
       let x4:PM=wb B M AM (nC _ bM0.1):=by subst X;subst U;have h2:nC _ bM0.1=fun t=>e (B.srcMap (B.restrictMor W d) t):=l1.symm;rw[h2];exact (cG (fun f=>fun i=>f (B.srcMap W i)) (ug B W Q R).symm).trans (v1 B W d e)
       let x3:PN=wb B N AN (nC _ bN0.1):=by subst V;subst T;have h2:nC _ bN0.1=fun t=>e (B.tgtMap (B.restrictMor W d) t):=l0.symm;rw[h2];exact (cG (fun f=>fun j=>f (B.tgtMap W j)) (ug B W Q R).symm).trans (yx B W d e)
       let hh:=q2 (qj (bS B) (cG (rO B M) x4)) (ql (rC B M AM (nC _ bM0.1)))
       let hw:=q2 (qj (bS B) (cG (rO B N) x3)) (ql (rC B N AN (nC _ bN0.1)))
       C.comp (C.comp (C.tensorHom (F.map hy.hom) (C.tensorHom (G.map hx.hom) (H.map hw.hom))) (aI C _ _ _).hom)
        (homCast (C:=cS C) (cY (cO C) (v7 B C F G M X iM) (cG (fun P=>H.obj (rO B M P)) X)) (cY (cO C) (v7 B C F G N V iN) (cG (fun P=>H.obj (rO B N P)) V)) (C.tensorHom (homCast (C:=cS C) (cG (qs B C F G (rO B M (fun i=>!(Q (B.srcMap W i))))) lr) (cG (qs B C F G (rO B N (fun j=>!(Q (B.tgtMap W j))))) lq) (C.tensorHom (F.map (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) (fun t=>!(R t)))) (G.map (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) R)))) (H.map (B.restrictMor W Q))))=
       C.comp
        (homCast (C:=cS C) (cY (cO C) (cG (fun P=>F.obj (rO B M (fun i=>!(P i)))) U) (ws B C G H M U bM0)) (cY (cO C) (cG (fun P=>F.obj (rO B N (fun j=>!(P j)))) T) (ws B C G H N T bN0)) (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (homCast (C:=cS C) (cG (qs B C G H (rO B M (fun i=>d (B.srcMap W i)))) l1) (cG (qs B C G H (rO B N (fun j=>d (B.tgtMap W j)))) l0) (C.tensorHom (G.map (B.restrictMor (B.restrictMor W d) (fun t=>!(e t)))) (H.map (B.restrictMor (B.restrictMor W d) e))))))
        (C.comp (C.tensorHom (F.map hk.hom) (C.tensorHom (G.map hj.hom) (H.map hh.hom))) (aI C _ _ _).hom):=by
      intro PM X;subst X;intro PN V;subst V;intro iM iN lr lq AM U;subst U;intro li AN T;subst T;intro lh bM0 bN0 l1 l0 hk hy x6 x5 hj hx x4 x3 hh hw;have hq:(fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ iM.1:=lr;have hp:(fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))=nC _ iN.1:=lq;have ht:(fun t=>e (B.srcMap (B.restrictMor W d) t))=nC _ bM0.1:=l1;have hs:(fun t=>e (B.tgtMap (B.restrictMor W d) t))=nC _ bN0.1:=l0;have xb:=p7 B W Q R;have xa:=p9 B W Q R;have x9:=pg B W Q R;have hn:∀(l3:Fin (B.pi0Obj (rO B M (fun i=>!(Q (B.srcMap W i)))))->Bool) (h1:(fun t=>R (B.srcMap (B.restrictMor W (fun c=>!(Q c))) t))=l3)
        (l2:Fin (B.pi0Obj (rO B N (fun j=>!(Q (B.tgtMap W j)))))->Bool) (h2:(fun t=>R (B.tgtMap (B.restrictMor W (fun c=>!(Q c))) t))=l2)
        (l9:Fin (B.pi0Obj (rO B M (fun i=>d (B.srcMap W i))))->Bool) (h3:(fun t=>e (B.srcMap (B.restrictMor W d) t))=l9)
        (l8:Fin (B.pi0Obj (rO B N (fun j=>d (B.tgtMap W j))))->Bool) (h4:(fun t=>e (B.tgtMap (B.restrictMor W d) t))=l8)
        (ha:(fun i=>d (B.srcMap W i))=yi B M (fun i=>Q (B.srcMap W i)) l3)
        (lz:(fun j=>d (B.tgtMap W j))=yi B N (fun j=>Q (B.tgtMap W j)) l2)
        (ly:wb B M (fun i=>!(Q (B.srcMap W i))) l3=wb B M (fun i=>d (B.srcMap W i)) (fun t=>!(l9 t)))
        (lx:wb B N (fun j=>!(Q (B.tgtMap W j))) l2=wb B N (fun j=>d (B.tgtMap W j)) (fun t=>!(l8 t)))
        (lw:(fun i=>Q (B.srcMap W i))=wb B M (fun i=>d (B.srcMap W i)) l9)
        (lv:(fun j=>Q (B.tgtMap W j))=wb B N (fun j=>d (B.tgtMap W j)) l8),
        let hk:=q2 (rC B M (fun i=>!(Q (B.srcMap W i))) (fun t=>!(l3 t)))
         (qj (bS B) (cG (rO B M) ((z6 B M _ l3).symm.trans (fE fun i=>cG (!·) (cF ha.symm i)))))
        let hy:=q2 (rC B N (fun j=>!(Q (B.tgtMap W j))) (fun t=>!(l2 t)))
         (qj (bS B) (cG (rO B N) ((z6 B N _ l2).symm.trans (fE fun j=>cG (!·) (cF lz.symm j)))))
        let hj:=q2 (rC B M (fun i=>!(Q (B.srcMap W i))) l3)
         (q2 (qj (bS B) (cG (rO B M) ly)) (ql (rC B M (fun i=>d (B.srcMap W i)) (fun t=>!(l9 t)))))
        let hx:=q2 (rC B N (fun j=>!(Q (B.tgtMap W j))) l2)
         (q2 (qj (bS B) (cG (rO B N) lx)) (ql (rC B N (fun j=>d (B.tgtMap W j)) (fun t=>!(l8 t)))))
        let hh:=q2 (qj (bS B) (cG (rO B M) lw)) (ql (rC B M (fun i=>d (B.srcMap W i)) l9))
        let hw:=q2 (qj (bS B) (cG (rO B N) lv)) (ql (rC B N (fun j=>d (B.tgtMap W j)) l8))
        C.comp (C.comp (C.tensorHom (F.map hy.hom) (C.tensorHom (G.map hx.hom) (H.map hw.hom))) (aI C _ _ _).hom)
         (C.tensorHom (homCast (C:=cS C) (cG (qs B C F G _) h1) (cG (qs B C F G _) h2) (C.tensorHom (F.map (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) (fun t=>!(R t)))) (G.map (B.restrictMor (B.restrictMor W (fun c=>!(Q c))) R)))) (H.map (B.restrictMor W Q)))=
        C.comp
         (C.tensorHom (F.map (B.restrictMor W (fun c=>!(d c)))) (homCast (C:=cS C) (cG (qs B C G H _) h3) (cG (qs B C G H _) h4) (C.tensorHom (G.map (B.restrictMor (B.restrictMor W d) (fun t=>!(e t)))) (H.map (B.restrictMor (B.restrictMor W d) e)))))
         (C.comp (C.tensorHom (F.map hk.hom) (C.tensorHom (G.map hj.hom) (H.map hh.hom))) (aI C _ _ _).hom):=by
       intro l3 h1;subst h1;intro l2 h2;subst h2;intro l9 h3;subst h3;intro l8 h4;subst h4;intro ha lz ly lx lw lv hk hy hj hx hh hw;rw[q1,q1]
       calc C.comp (C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _))) (aI C _ _ _).hom)
             (C.tensorHom (C.tensorHom (F.map _) (G.map _)) (H.map _))
           = C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _)))
               (C.comp (aI C _ _ _).hom (C.tensorHom (C.tensorHom (F.map _) (G.map _)) (H.map _))):=cA C _ _ _
         _=C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _)))
               (C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _))) (aI C _ _ _).hom):=by
               rw[C.assoc_nat]
         _=C.comp (C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _))) (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _)))) (aI C _ _ _).hom:=(cA C _ _ _).symm
         _=C.comp (C.tensorHom (F.map (B.comp _ _)) (C.tensorHom (G.map (B.comp _ _)) (H.map (B.comp _ _)))) (aI C _ _ _).hom:=by rw[←tC C,←tC C,←F.map_comp,←G.map_comp,←H.map_comp]
         _=C.comp (C.tensorHom (F.map (B.comp (B.restrictMor W (fun c=>!(d c))) hk.hom)) (C.tensorHom (G.map (B.comp (B.restrictMor (B.restrictMor W d) (fun t=>!(e t))) hj.hom)) (H.map (B.comp (B.restrictMor (B.restrictMor W d) e) hh.hom)))) (aI C _ _ _).hom:=by rw[xb,xa,x9]
         _=C.comp (C.comp (C.tensorHom (F.map _) (C.tensorHom (G.map _) (H.map _))) (C.tensorHom (F.map hk.hom) (C.tensorHom (G.map hj.hom) (H.map hh.hom)))) (aI C _ _ _).hom:=by rw[F.map_comp,G.map_comp,H.map_comp,tC C,tC C]
         _=_:=cA C _ _ _
      rw[q1,q1];exact hn _ hq _ hp _ ht _ hs li lh x6 x5 x4 x3
     exact hl D p K o jM jN hf he _ x (q0 l6) _ y (q0 l5) z s (hBM_f x) (hBN_f y)
    ·rw[qz B C F G _ lp ln R (fun h=>hRN_c ((q3 _ _).mpr h))];rw[C.tensor_zero_left,wy,cZ C]
     by_cases l:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true
     ·rw[dif_pos l]
      by_cases k:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true
      ·rw[dif_pos k];have x:=(q3 _ _).mp l;have y:=(q3 _ _).mp k
       by_cases hBM_c:z8 (fun t=>e (B.srcMap (B.restrictMor W d) t)) (nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1)=true
       ·have lm:=(q3 _ _).mp hBM_c
        have A:(fun t=>e (B.tgtMap (B.restrictMor W d) t))≠nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1:=by intro ll;exact hRN_c ((q3 _ _).mpr ((l7 x y lm ll).2.2.2 o))
        rw[qz B C G H _ _ _ e A,C.tensor_zero_right,wy,zC C]
       ·rw[z1 B C G H _ _ _ e (fun h=>hBM_c ((q3 _ _).mpr h)),C.tensor_zero_right,wy,zC C]
      ·rw[dif_neg k]
     ·rw[dif_neg l]
   ·rw[z1 B C F G _ lp ln R (fun h=>hRM_c ((q3 _ _).mpr h))];rw[C.tensor_zero_left,wy,cZ C]
    by_cases l:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true
    ·rw[dif_pos l]
     by_cases k:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true
     ·rw[dif_pos k];have x:=(q3 _ _).mp l;have y:=(q3 _ _).mp k
      by_cases hBM_c:z8 (fun t=>e (B.srcMap (B.restrictMor W d) t)) (nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1)=true
      ·have lm:=(q3 _ _).mp hBM_c
       have A:(fun t=>e (B.tgtMap (B.restrictMor W d) t))≠nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1:=by intro ll;exact hRM_c ((q3 _ _).mpr ((l7 x y lm ll).2.2.1 p))
       rw[qz B C G H _ _ _ e A,C.tensor_zero_right,wy,zC C]
      ·rw[z1 B C G H _ _ _ e (fun h=>hBM_c ((q3 _ _).mpr h)),C.tensor_zero_right,wy,zC C]
     ·rw[dif_neg k]
    ·rw[dif_neg l]
  ·rw[dif_neg hQN]
   by_cases l:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true
   ·rw[dif_pos l]
    by_cases k:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true
    ·rw[dif_pos k];have x:=(q3 _ _).mp l;have y:=(q3 _ _).mp k
     by_cases hBM_c:z8 (fun t=>e (B.srcMap (B.restrictMor W d) t)) (nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1)=true
     ·have lm:=(q3 _ _).mp hBM_c
      have A:(fun t=>e (B.tgtMap (B.restrictMor W d) t))≠nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1:=by intro ll;exact hQN ((q3 _ _).mpr (l7 x y lm ll).2.1)
      rw[qz B C G H _ _ _ e A,C.tensor_zero_right,wy,zC C]
     ·rw[z1 B C G H _ _ _ e (fun h=>hBM_c ((q3 _ _).mpr h)),C.tensor_zero_right,wy,zC C]
    ·rw[dif_neg k]
   ·rw[dif_neg l]
 ·rw[dif_neg hQM]
  by_cases l:z8 (fun i=>d (B.srcMap W i)) (nC (B.pi0Obj M) E.1)=true
  ·rw[dif_pos l]
   by_cases k:z8 (fun j=>d (B.tgtMap W j)) (nC (B.pi0Obj N) v.1)=true
   ·rw[dif_pos k];have x:=(q3 _ _).mp l;have y:=(q3 _ _).mp k
    by_cases hBM_c:z8 (fun t=>e (B.srcMap (B.restrictMor W d) t)) (nC _ (⟨z.1,lE z.2 (cG (fun P=>2^B.pi0Obj (rO B M P)) x.symm)⟩:Fin _).1)=true
    ·have lm:=(q3 _ _).mp hBM_c
     have A:(fun t=>e (B.tgtMap (B.restrictMor W d) t))≠nC _ (⟨s.1,lE s.2 (cG (fun P=>2^B.pi0Obj (rO B N P)) y.symm)⟩:Fin _).1:=by intro ll;exact hQM ((q3 _ _).mpr (l7 x y lm ll).1)
     rw[qz B C G H _ _ _ e A,C.tensor_zero_right,wy,zC C]
    ·rw[z1 B C G H _ _ _ e (fun h=>hBM_c ((q3 _ _).mpr h)),C.tensor_zero_right,wy,zC C]
   ·rw[dif_neg k]
  ·rw[dif_neg l]
theorem uk (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj)
  (p:Fin (2^B.pi0Obj M*2^B.pi0Obj N)):
  C.comp (qr B C F G M N).inv (C.inj (qo B C F G (B.tensorObj M N)) ((qa B M N).toFun p))=
   C.comp (C.tensorHom (C.inj (qo B C F G M) (q8 p)) (C.inj (qo B C F G N) (q9 p)))
    (qn B C F G M N p).inv:=by
 apply q6 (qr B C F G M N)
 rw[←cA C,(qr B C F G M N).inv_hom,iC C,←cA C,
  qp B C F G M N (q8 p) (q9 p)]
 have c:q5 (q8 p) (q9 p)=p:=z2 p;have a:∀(q:Fin (2^B.pi0Obj M*2^B.pi0Obj N)) (b:q=p)
   (h1:q8 q=q8 p) (h2:q9 q=q9 p),
   C.comp (C.comp (C.inj (qo B C F G (B.tensorObj M N)) ((qa B M N).toFun q)) (C.comp (qn B C F G M N q).hom (C.tensorHom (homCast (C:=cS C) rfl (cG (qo B C F G M) h1.symm) (C.id _)) (homCast (C:=cS C) rfl (cG (qo B C F G N) h2.symm) (C.id _)))))
    (qn B C F G M N p).inv=
   C.inj (qo B C F G (B.tensorObj M N)) ((qa B M N).toFun p):=by
  intro q b;subst b;intro h1 h2
  rw[q1,q1,tI C,cI C,cA C,
   (qn B C F G M N q).inv_hom,cI C]
 exact (a _ c (qc _ _) (qb _ _)).symm
theorem vb (B:cD) (C:sA)
  (F G:sF (bZ B) (cM C)) (M N:B.Obj)
  (k:Fin (2^B.pi0Obj (B.tensorObj M N))):
  let p:=(qa B M N).invFun k
  C.comp (qr B C F G M N).inv (C.inj (qo B C F G (B.tensorObj M N)) k)=
   C.comp (C.tensorHom (C.inj (qo B C F G M) (q8 p)) (C.inj (qo B C F G N) (q9 p)))
    (C.comp (qn B C F G M N p).inv (homCast (C:=cS C) (cG (qo B C F G (B.tensorObj M N)) ((qa B M N).right_inv k)) rfl (C.id _))):=by
 intro p;have c:(qa B M N).toFun p=k:=(qa B M N).right_inv k;have b:∀(k':Fin (2^B.pi0Obj (B.tensorObj M N))) (a:(qa B M N).toFun p=k'),
   C.comp (qr B C F G M N).inv (C.inj (qo B C F G (B.tensorObj M N)) k')=
    C.comp (C.tensorHom (C.inj (qo B C F G M) (q8 p)) (C.inj (qo B C F G N) (q9 p)))
     (C.comp (qn B C F G M N p).inv (homCast (C:=cS C) (cG (qo B C F G (B.tensorObj M N)) a) rfl (C.id _))):=by
  intro k' a;subst a;rw[q1,cI C];exact uk B C F G M N p
 exact b k c
theorem ua (C:SymMonCat) {d h c g b f a e:C.Obj}
  (fA:C.Hom d h) (fB:C.Hom c g) (fX:C.Hom b f) (fY:C.Hom a e):
  C.comp (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY)) (qt C d c b a).inv=
   C.comp (qt C h g f e).inv (C.tensorHom (C.tensorHom fA fX) (C.tensorHom fB fY)):=by
 apply q6 (qt C h g f e);apply qi (qt C d c b a)
 calc C.comp (C.comp (qt C h g f e).hom (C.comp (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY)) (qt C d c b a).inv))
         (qt C d c b a).hom
     = C.comp (qt C h g f e).hom (C.comp (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY)) (C.comp (qt C d c b a).inv (qt C d c b a).hom)):=by simp only[mA C]
   _=C.comp (qt C h g f e).hom (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fY)):=by rw[(qt C d c b a).hom_inv,mE C]
   _=C.comp (C.tensorHom (C.tensorHom fA fX) (C.tensorHom fB fY)) (qt C d c b a).hom:=zc C fA fB fX fY
   _=C.comp (C.comp (C.comp (qt C h g f e).hom (qt C h g f e).inv) (C.tensorHom (C.tensorHom fA fX) (C.tensorHom fB fY))) (qt C d c b a).hom:=by rw[(qt C h g f e).inv_hom,mD C]
   _=_:=by simp only[mA C]
theorem vg (C:SymMonCat) (A B X Y:C.Obj):
  (qt C A B X Y).inv=(qt C A X B Y).hom:=by
 apply q6 (qt C A B X Y);rw[(qt C A B X Y).inv_hom];dsimp only[qt,q2,qg,zg,ql,vz];simp only[mA C];rw[←mA C (mI C A B (mO C X Y)).hom,(mI C A B (mO C X Y)).inv_hom,mD C];rw[←mA C (C.tensorHom (C.id A) _),←mT C,mD C];have a:C.comp (C.comp (mI C X B Y).hom (C.comp (C.tensorHom (mB C B X).hom (C.id Y)) (mI C B X Y).inv))
   (C.comp (mI C B X Y).hom (C.comp (C.tensorHom (mB C X B).hom (C.id Y)) (mI C X B Y).inv))=
   C.id (mO C X (mO C B Y)):=by
  simp only[mA C]
  rw[←mA C (mI C B X Y).inv,(mI C B X Y).hom_inv,mD C,
   ←mA C (C.tensorHom (mB C B X).hom (C.id Y)),←mT C,
   C.braiding_inv,mD C,mK C,mD C,(mI C X B Y).inv_hom]
 rw[a,mK C,mD C,(mI C A X (mO C B Y)).hom_inv]
theorem a5 (C:SymMonCat) (F1 F2 G1 G2 H1 H2:C.Obj):
  C.comp (qt C F1 (mO C G1 H1) F2 (mO C G2 H2)).inv
   (C.comp (C.tensorHom (C.id (mO C F1 F2)) (qt C G1 H1 G2 H2).inv) (mI C (mO C F1 F2) (mO C G1 G2) (mO C H1 H2)).hom)=
  C.comp (C.tensorHom (mI C F1 G1 H1).hom (mI C F2 G2 H2).hom)
   (C.comp (qt C (mO C F1 G1) H1 (mO C F2 G2) H2).inv (C.tensorHom (qt C F1 G1 F2 G2).inv (C.id (mO C H1 H2)))):=by
 rw[vg,vg,vg,vg];exact (a7 C F1 F2 G1 G2 H1 H2).symm
theorem y6 {B C:SymMonCat} (F:sF B C)
  {b d a c:B.Obj} (f:B.Hom b d) (g:B.Hom a c):
  C.comp (C.tensorHom (F.map f) (F.map g)) ((tS F) b a).inv=
   C.comp ((tS F) d c).inv (F.map (B.tensorHom f g)):=by
 apply q6 ((tS F) d c);apply qi ((tS F) b a)
 calc C.comp (C.comp ((tS F) d c).hom (C.comp (C.tensorHom (F.map f) (F.map g)) ((tS F) b a).inv)) ((tS F) b a).hom
     = C.comp ((tS F) d c).hom (C.comp (C.tensorHom (F.map f) (F.map g)) (C.comp ((tS F) b a).inv ((tS F) b a).hom)):=by simp only[C.comp_assoc]
   _=C.comp ((tS F) d c).hom (C.tensorHom (F.map f) (F.map g)):=by rw[((tS F) b a).hom_inv,C.comp_id]
   _=C.comp (F.map (B.tensorHom f g)) ((tS F) b a).hom:=(F.tensorIso_nat f g).symm
   _=C.comp (C.comp (C.comp ((tS F) d c).hom ((tS F) d c).inv) (F.map (B.tensorHom f g))) ((tS F) b a).hom:=by rw[((tS F) d c).inv_hom,C.id_comp]
   _=_:=by simp only[C.comp_assoc]
theorem vo (B:cD) (C:sA)
  (X Y:sF (bZ B) (cM C)) (M N:B.Obj)
  (P:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (i:Fin (2^B.pi0Obj (rO B (B.tensorObj M N) P))):
  let W:=(B.restrictTensorIso M N P).hom
  let Q:Fin (B.pi0Mor W)->Bool:=fun c=>nC (B.pi0Obj (rO B (B.tensorObj M N) P)) i.1 ⟨c.1,(bF B M N P) ▸ c.2⟩
  let b:Fin (2^B.pi0Obj (B.tensorObj (rO B M (splitColorCastL (pT B M N) P))
    (rO B N (splitColorCastR (pT B M N) P)))):=wo (fun u=>Q (B.tgtMap W u))
  let a:=(qa B _ _).invFun b
  let r:=q8 a
  let q:=q9 a
  let p:(fun u=>Q (B.srcMap W u))=nC (B.pi0Obj (rO B (B.tensorObj M N) P)) i.1:=fE fun u=>cG (nC _ i.1) (fZ (sZ B M N P u))
  let o:(fun u=>Q (B.tgtMap W u))=nC _ b.1:=(q0 _).symm
  let l:(qa B _ _).toFun a=b:=(qa B _ _).right_inv b
  let w:splitColorCastL (pT B _ _) (fun u=>Q (B.tgtMap W u))=nC _ r.1:=
   (cG (splitColorCastL (pT B _ _)) (o.trans (cG (fun x:Fin _=>nC _ x.1) l.symm))).trans
    (qd B _ _ a)
  let v:splitColorCastR (pT B _ _) (fun u=>Q (B.tgtMap W u))=nC _ q.1:=
   (cG (splitColorCastR (pT B _ _)) (o.trans (cG (fun x:Fin _=>nC _ x.1) l.symm))).trans
    (qe B _ _ a)
  let j:splitColorCastL (pT B _ _) (fun u=>!(Q (B.tgtMap W u)))=fun t=>!(nC _ r.1 t):=fE fun t=>cG (!·) (cF w t)
  let h:splitColorCastR (pT B _ _) (fun u=>!(Q (B.tgtMap W u)))=fun t=>!(nC _ q.1 t):=fE fun t=>cG (!·) (cF v t)
  C.comp (qr B C X Y (rO B M (splitColorCastL (pT B M N) P)) (rO B N (splitColorCastR (pT B M N) P))).inv
   (C.comp (zf B C X Y W) (C.inj (qo B C X Y (rO B (B.tensorObj M N) P)) i))=
  C.comp (C.tensorHom (C.inj (qo B C X Y _) r) (C.inj (qo B C X Y _) q))
   (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (X.tensorIso _ _).inv (C.comp (X.map (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) j) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) h) (B.id _)))) (C.comp (X.map (B.restrictTensorIso _ _ (fun u=>!(Q (B.tgtMap W u)))).hom) (X.map (homCast (C:=bS B) (cG (rO B _) (fE fun u=>cG (!·) (cF p u))) rfl (B.restrictMor W (fun c=>!(Q c)))))))) (C.comp (Y.tensorIso _ _).inv (C.comp (Y.map (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) w) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) v) (B.id _)))) (C.comp (Y.map (B.restrictTensorIso _ _ (fun u=>Q (B.tgtMap W u))).hom) (Y.map (homCast (C:=bS B) (cG (rO B _) p) rfl (B.restrictMor W Q)))))))):=by
 intro W Q b a r q p o l w v j h
 rw[w8 B C X Y W (bF B M N P) (sZ B M N P) i,
  ←cA C,vb B C X Y _ _ b,cA C]
 apply cG (C.comp _);dsimp only[qn,q2,qg,qj,ql,zn];rw[cA C (qt (cM C) _ _ _ _).inv,cA C (qt (cM C) _ _ _ _).inv];apply cG (C.comp (qt (cM C) _ _ _ _).inv);rw[cA C]
 have s:∀(P1 P2 P3:Fin (B.pi0Obj (B.tensorObj (rO B M (splitColorCastL (pT B M N) P))
    (rO B N (splitColorCastR (pT B M N) P))))->Bool)
   (e:P1=P2) (d:P2=P3)
   (S1 S2:Fin (B.pi0Obj (rO B (B.tensorObj M N) P))->Bool) (k:S1=S2)
   (fX:B.Hom (rO B _ (fun u=>!(S1 u))) (rO B _ (fun u=>!(P1 u))))
   (fY:B.Hom (rO B _ S1) (rO B _ P1))
   (PL1:Fin (B.pi0Obj (rO B M (splitColorCastL (pT B M N) P)))->Bool)
   (PR1:Fin (B.pi0Obj (rO B N (splitColorCastR (pT B M N) P)))->Bool)
   (g:splitColorCastL (pT B _ _) P3=PL1)
   (f:splitColorCastR (pT B _ _) P3=PR1),
   C.comp
    (C.tensorHom (C.comp (X.tensorIso _ _).inv (C.comp (homCast (C:=cS C) (cG X.obj (cY B.tensorObj (cG (rO B _) (fE fun t=>cG (!·) (cF g t)).symm) (cG (rO B _) (fE fun t=>cG (!·) (cF f t)).symm))) rfl (C.id _)) (X.map (B.restrictTensorIso _ _ (fun u=>!(P3 u))).hom))) (C.comp (Y.tensorIso _ _).inv (C.comp (homCast (C:=cS C) (cG Y.obj (cY B.tensorObj (cG (rO B _) g.symm) (cG (rO B _) f.symm))) rfl (C.id _)) (Y.map (B.restrictTensorIso _ _ P3).hom))))
    (C.comp (homCast (C:=cS C) (cG (qs B C X Y _) d.symm) rfl (C.id _)) (homCast (C:=cS C) (cG (qs B C X Y _) k) (cG (qs B C X Y _) e) (C.tensorHom (X.map fX) (Y.map fY))))=
   C.tensorHom
    (C.comp (X.tensorIso _ _).inv (C.comp (X.map (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) (fE fun t=>cG (!·) (cF (cG (splitColorCastL _) (e.trans d) |>.trans g) t))) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) (fE fun t=>cG (!·) (cF (cG (splitColorCastR _) (e.trans d) |>.trans f) t))) (B.id _)))) (C.comp (X.map (B.restrictTensorIso _ _ (fun u=>!(P1 u))).hom) (X.map (homCast (C:=bS B) (cG (rO B _) (fE fun u=>cG (!·) (cF k u))) rfl fX)))))
    (C.comp (Y.tensorIso _ _).inv (C.comp (Y.map (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) ((cG (splitColorCastL _) (e.trans d)).trans g)) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) ((cG (splitColorCastR _) (e.trans d)).trans f)) (B.id _)))) (C.comp (Y.map (B.restrictTensorIso _ _ P1).hom) (Y.map (homCast (C:=bS B) (cG (rO B _) k) rfl fY))))):=by
  intro P1 P2 P3 e d;subst e;subst d;intro S1 S2 k;subst k;intro fX fY PL1 PR1 g f;subst g;subst f
  rw[q1,q1,q1,q1,q1,q1,
   q1,q1,q1,q1,
   bY B,bY B,X.map_id,Y.map_id,iC C,iC C,iC C,iC C,iC C,
   ←tC C,cA C,cA C]
 exact s _ _ _ o (cG (fun x:Fin _=>nC _ x.1) l.symm) _ _ p _ _ _ _ (qd B _ _ a) (qe B _ _ a)
theorem p1 (C:SymMonCat)
  {b a h g f e l k U V W:C.Obj}
  (j:C.Hom (mO C b h) l) (i:C.Hom (mO C a g) k)
  (d:C.Hom f h) (c:C.Hom e g)
  (u:C.Hom U (mO C b a)) (v:C.Hom V (mO C f e)) (w:C.Hom W (mO C U V)):
  C.comp (C.tensorHom j i)
   (C.comp (qt C b h a g).inv (C.comp (C.tensorHom u (C.comp (C.tensorHom d c) v)) w))=
  C.comp (C.tensorHom (C.comp j (C.tensorHom (C.id b) d)) (C.comp i (C.tensorHom (C.id a) c)))
   (C.comp (qt C b f a e).inv (C.comp (C.tensorHom u v) w)):=by
 have h1:C.tensorHom u (C.comp (C.tensorHom d c) v)=
   C.comp (C.tensorHom (C.id (mO C b a)) (C.tensorHom d c)) (C.tensorHom u v):=by
  rw[←mT C,mD C]
 rw[h1,←mA C (qt C b h a g).inv,←mA C (qt C b h a g).inv,
  ←mK C b a,←ua C (C.id b) d (C.id a) c,
  mA C (C.tensorHom (C.tensorHom (C.id b) d) (C.tensorHom (C.id a) c)),
  mA C (C.tensorHom (C.tensorHom (C.id b) d) (C.tensorHom (C.id a) c)),
  ←mA C (C.tensorHom j i),←mT C,mA C (qt C b f a e).inv]
theorem pd (C:SymMonCat)
  {h g f e b a l k U V:C.Obj}
  (j:C.Hom (mO C h b) l) (i:C.Hom (mO C g a) k)
  (d:C.Hom f h) (c:C.Hom e g)
  (u:C.Hom U (mO C f e)) (v:C.Hom V (mO C b a)):
  C.comp (C.tensorHom j i)
   (C.comp (qt C h b g a).inv (C.tensorHom (C.comp (C.tensorHom d c) u) v))=
  C.comp (C.tensorHom (C.comp j (C.tensorHom d (C.id b))) (C.comp i (C.tensorHom c (C.id a))))
   (C.comp (qt C f b e a).inv (C.tensorHom u v)):=by
 have h1:C.tensorHom (C.comp (C.tensorHom d c) u) v=
   C.comp (C.tensorHom (C.tensorHom d c) (C.id (mO C b a))) (C.tensorHom u v):=by
  rw[←mT C,mD C]
 rw[h1,←mA C (qt C h b g a).inv,
  ←mK C b a,←ua C d (C.id b) c (C.id a),
  mA C (C.tensorHom (C.tensorHom d (C.id b)) (C.tensorHom c (C.id a))),
  ←mA C (C.tensorHom j i),←mT C]
theorem j8 (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C))
  {FA GA HA F0 G0 H0 F1 F2 G1 G2 H1 H2 G3 G4 H3 H4:B.Obj}
  (uF:B.Hom F0 (B.tensorObj F1 F2)) (f1:B.Hom FA F0)
  (gA:B.Hom G4 (B.tensorObj G1 G2)) (gB:B.Hom G3 G4) (gC:B.Hom G0 G3) (g1:B.Hom GA G0)
  (c:B.Hom H4 (B.tensorObj H1 H2)) (b:B.Hom H3 H4) (a:B.Hom H0 H3) (h1:B.Hom HA H0):
  C.comp (qt (cM C) (F.obj F1) (cO C (G.obj G1) (H.obj H1)) (F.obj F2) (cO C (G.obj G2) (H.obj H2))).inv
   (C.comp (C.tensorHom (C.comp ((tS F) F1 F2).inv (F.map uF)) (C.comp (qt (cM C) (G.obj G1) (H.obj H1) (G.obj G2) (H.obj H2)).inv (C.tensorHom (C.comp ((tS G) G1 G2).inv (C.comp (G.map gA) (C.comp (G.map gB) (G.map gC)))) (C.comp ((tS H) H1 H2).inv (C.comp (H.map c) (C.comp (H.map b) (H.map a))))))) (C.comp (C.tensorHom (F.map f1) (C.tensorHom (G.map g1) (H.map h1))) (aI C (F.obj FA) (G.obj GA) (H.obj HA)).hom))=
  C.comp (qt (cM C) (F.obj F1) (cO C (G.obj G1) (H.obj H1)) (F.obj F2) (cO C (G.obj G2) (H.obj H2))).inv
   (C.comp (C.tensorHom (C.comp ((tS F) F1 F2).inv (F.map (B.comp uF f1))) (C.comp (qt (cM C) (G.obj G1) (H.obj H1) (G.obj G2) (H.obj H2)).inv (C.tensorHom (C.comp ((tS G) G1 G2).inv (G.map (B.comp (B.comp gA (B.comp gB gC)) g1))) (C.comp ((tS H) H1 H2).inv (H.map (B.comp (B.comp c (B.comp b a)) h1)))))) (aI C (F.obj FA) (G.obj GA) (H.obj HA)).hom):=by
 apply cG (C.comp (qt (cM C) _ _ _ _).inv)
 rw[←cA C (C.tensorHom _ _),←tC C,cA C ((tS F) _ _).inv,←F.map_comp,
  cA C (qt (cM C) _ _ _ _).inv,←tC C,
  cA C ((tS G) _ _).inv,cA C ((tS H) _ _).inv]
 simp only[←G.map_comp,←H.map_comp,bA B]
theorem kh (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C))
  {FA GA HA F1 F2 G1 G2 H1 H2 F1' F2' G1' G2' H1' H2':B.Obj}
  (fL:B.Hom FA (B.tensorObj F1 F2)) (fR:B.Hom FA (B.tensorObj F1' F2'))
  (fM:B.Hom F1' F1) (fN:B.Hom F2' F2) (h:B.comp (B.tensorHom fM fN) fR=fL)
  (gL:B.Hom GA (B.tensorObj G1 G2)) (gR:B.Hom GA (B.tensorObj G1' G2'))
  (gM:B.Hom G1' G1) (gN:B.Hom G2' G2) (g:B.comp (B.tensorHom gM gN) gR=gL)
  (e:B.Hom HA (B.tensorObj H1 H2)) (a:B.Hom HA (B.tensorObj H1' H2'))
  (c:B.Hom H1' H1) (b:B.Hom H2' H2) (f:B.comp (B.tensorHom c b) a=e):
  C.comp (qt (cM C) (F.obj F1) (cO C (G.obj G1) (H.obj H1)) (F.obj F2) (cO C (G.obj G2) (H.obj H2))).inv
   (C.comp (C.tensorHom (C.comp ((tS F) F1 F2).inv (F.map fL)) (C.comp (qt (cM C) (G.obj G1) (H.obj H1) (G.obj G2) (H.obj H2)).inv (C.tensorHom (C.comp ((tS G) G1 G2).inv (G.map gL)) (C.comp ((tS H) H1 H2).inv (H.map e))))) (aI C (F.obj FA) (G.obj GA) (H.obj HA)).hom)=
  C.comp
   (C.tensorHom (C.comp (C.tensorHom (F.map fM) (C.tensorHom (G.map gM) (H.map c))) (aI C (F.obj F1') (G.obj G1') (H.obj H1')).hom) (C.comp (C.tensorHom (F.map fN) (C.tensorHom (G.map gN) (H.map b))) (aI C (F.obj F2') (G.obj G2') (H.obj H2')).hom))
   (C.comp (qt (cM C) (cO C (F.obj F1') (G.obj G1')) (H.obj H1') (cO C (F.obj F2') (G.obj G2')) (H.obj H2')).inv (C.tensorHom (C.comp (qt (cM C) (F.obj F1') (G.obj G1') (F.obj F2') (G.obj G2')).inv (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR)))) (C.comp ((tS H) H1' H2').inv (H.map a)))):=by
 have h1:C.comp (C.tensorHom (F.map fM) (F.map fN)) (C.comp ((tS F) F1' F2').inv (F.map fR))=
   C.comp ((tS F) F1 F2).inv (F.map fL):=by
  rw[←cA C,y6 F fM fN,cA C,←F.map_comp,h]
 have h2:C.comp (C.tensorHom (G.map gM) (G.map gN)) (C.comp ((tS G) G1' G2').inv (G.map gR))=
   C.comp ((tS G) G1 G2).inv (G.map gL):=by
  rw[←cA C,y6 G gM gN,cA C,←G.map_comp,g]
 have h3:C.comp (C.tensorHom (H.map c) (H.map b)) (C.comp ((tS H) H1' H2').inv (H.map a))=
   C.comp ((tS H) H1 H2).inv (H.map e):=by
  rw[←cA C,y6 H c b,cA C,←H.map_comp,f]
 symm
 calc C.comp
       (C.tensorHom (C.comp (C.tensorHom (F.map fM) (C.tensorHom (G.map gM) (H.map c))) (aI C (F.obj F1') (G.obj G1') (H.obj H1')).hom) (C.comp (C.tensorHom (F.map fN) (C.tensorHom (G.map gN) (H.map b))) (aI C (F.obj F2') (G.obj G2') (H.obj H2')).hom))
       (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR)))) (C.comp ((tS H) H1' H2').inv (H.map a))))
     = C.comp
         (C.tensorHom (C.tensorHom (F.map fM) (C.tensorHom (G.map gM) (H.map c))) (C.tensorHom (F.map fN) (C.tensorHom (G.map gN) (H.map b))))
         (C.comp (C.comp (C.tensorHom (aI C (F.obj F1') (G.obj G1') (H.obj H1')).hom (aI C (F.obj F2') (G.obj G2') (H.obj H2')).hom) (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (qt (cM C) _ _ _ _).inv (C.id _)))) (C.tensorHom (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR))) (C.comp ((tS H) H1' H2').inv (H.map a)))):=by
       have d:C.tensorHom
             (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR))))
             (C.comp ((tS H) H1' H2').inv (H.map a))=
           C.comp (C.tensorHom (qt (cM C) _ _ _ _).inv (C.id _))
             (C.tensorHom (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR))) (C.comp ((tS H) H1' H2').inv (H.map a))):=by
         rw[←tC C,iC C]
       rw[tC C (C.tensorHom (F.map fM) _) (aI C _ _ _).hom (C.tensorHom (F.map fN) _) (aI C _ _ _).hom,d];simp only[cA C]
   _=C.comp
         (C.tensorHom (C.tensorHom (F.map fM) (C.tensorHom (G.map gM) (H.map c))) (C.tensorHom (F.map fN) (C.tensorHom (G.map gN) (H.map b))))
         (C.comp (C.comp (qt (cM C) _ _ _ _).inv (C.comp (C.tensorHom (C.id _) (qt (cM C) _ _ _ _).inv) (aI C _ _ _).hom)) (C.tensorHom (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.comp ((tS G) G1' G2').inv (G.map gR))) (C.comp ((tS H) H1' H2').inv (H.map a)))):=by
       rw[←a5 (cM C) (F.obj F1') (F.obj F2') (G.obj G1') (G.obj G2') (H.obj H1') (H.obj H2')]
   _=C.comp (qt (cM C) _ _ _ _).inv
         (C.comp (C.tensorHom (C.tensorHom (F.map fM) (F.map fN)) (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.tensorHom (G.map gM) (G.map gN)) (C.tensorHom (H.map c) (H.map b))))) (C.comp (C.tensorHom (C.comp ((tS F) F1' F2').inv (F.map fR)) (C.tensorHom (C.comp ((tS G) G1' G2').inv (G.map gR)) (C.comp ((tS H) H1' H2').inv (H.map a)))) (aI C (F.obj FA) (G.obj GA) (H.obj HA)).hom)):=by
       simp only[cA C]
       rw[←cA C (C.tensorHom (C.tensorHom (F.map fM) _) _),
         ua (cM C) (F.map fM) (C.tensorHom (G.map gM) (H.map c)) (F.map fN) (C.tensorHom (G.map gN) (H.map b)),
         cA C,←cA C (C.tensorHom (C.tensorHom (F.map fM) (F.map fN)) _),
         ←tC C,cI C,
         ua (cM C) (G.map gM) (H.map c) (G.map gN) (H.map b),
         C.assoc_nat (C.comp ((tS F) F1' F2').inv (F.map fR))
           (C.comp ((tS G) G1' G2').inv (G.map gR)) (C.comp ((tS H) H1' H2').inv (H.map a))]
   _=_:=by
       rw[←cA C (C.tensorHom (C.tensorHom (F.map fM) (F.map fN)) _),
         ←tC C,h1,cA C (qt (cM C) _ _ _ _).inv,
         ←tC C,h2,h3]
theorem um (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M:B.Obj)
  (a b:Fin (B.pi0Obj M)->Bool)
  (kM aM:Fin (2^B.pi0Obj M))
  (e:a=nC (B.pi0Obj M) kM.1)
  (g:b=nC (B.pi0Obj M) aM.1)
  (jM:Fin (2^B.pi0Obj (rO B M (fun i=>!(a i)))))
  (bM:Fin (2^B.pi0Obj (rO B M b)))
  (j:b=yi B M a (nC _ jM.1))
  (k:nC _ bM.1=fun t=>vj B M a (nC _ jM.1) ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) j))⟩)
  (p:wb B M (fun i=>!(a i)) (fun t=>!(nC _ jM.1 t))=fun i=>!(b i))
  (o:wb B M (fun i=>!(a i)) (nC _ jM.1)=wb B M b (fun t=>!(nC _ bM.1 t)))
  (l:a=wb B M b (nC _ bM.1)):
  C.comp
   (homCast (C:=cS C) (cY (cO C) (cG (w0 B C F G) (cG (rO B M) (fE fun i=>cG (!·) (cF e.symm i)))) (cG H.obj (cG (rO B M) e.symm))) rfl (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) kM)))
   (C.tensorHom (C.inj (qo B C F G (rO B M (fun i=>!(a i)))) jM) (C.id _))=
  C.comp
   (C.comp (homCast (C:=cS C) (cY (cO C) (cG F.obj (cG (rO B M) (fE fun i=>cG (!·) (cF g.symm i)))) (cG (w0 B C G H) (cG (rO B M) g.symm))) rfl (C.inj (qo B C F (z9 B C G H) M) aM)) (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B M b)) bM)))
   (C.comp (C.tensorHom (F.map (homCast (C:=bS B) rfl (cG (rO B M) p) (rC B M (fun i=>!(a i)) (fun t=>!(nC _ jM.1 t))).hom)) (C.tensorHom (G.map (B.comp (rC B M b (fun t=>!(nC _ bM.1 t))).inv (homCast (C:=bS B) rfl (cG (rO B M) o) (rC B M (fun i=>!(a i)) (nC _ jM.1)).hom))) (H.map (B.comp (rC B M b (nC _ bM.1)).inv (homCast (C:=bS B) rfl (cG (rO B M) l) (B.id _)))))) (aI C _ _ _).hom):=by
 subst e;subst g;have d:aM=wo (yi B M (nC (B.pi0Obj M) kM.1) (nC _ jM.1)):=(q7 aM).symm.trans (cG wo j)
 subst d
 have c:bM=wo (fun t=>vj B M (nC (B.pi0Obj M) kM.1) (nC _ jM.1)
   ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) (q0 _)))⟩):=
  (q7 bM).symm.trans (cG wo k)
 subst c;rw[q1];erw[q1];erw[cA C];refine (yr B C F G H M kM jM).trans ?_
 erw[cA C]
 apply cG (C.comp _);apply cG (C.comp _);dsimp only[ux,q2,qg,zn,qj,ql];have h1:∀ {X Y Z:B.Obj} (h:Y=Z) (f:B.Hom X Y),
   B.comp (homCast (C:=bS B) rfl h (B.id Y)) f=homCast (C:=bS B) rfl h f:=by
  intro X Y Z h;subst h;intro f;rw[q1,q1,bI B]
 simp only[bA B,h1];rfl
theorem pm (B:cD) (M N:B.Obj)
  (a:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (P1 P2:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (d:P1=P2)
  (QL1 QL2:Fin (B.pi0Obj (rO B M (fun i=>!(splitColorCastL (pT B M N) a i))))->Bool) (c:QL1=QL2)
  (QR1 QR2:Fin (B.pi0Obj (rO B N (fun j=>!(splitColorCastR (pT B M N) a j))))->Bool) (b:QR1=QR2)
  (k:splitColorCastL (pT B M N) P1=wb B M (fun i=>!(splitColorCastL (pT B M N) a i)) QL1)
  (g:splitColorCastR (pT B M N) P1=wb B N (fun j=>!(splitColorCastR (pT B M N) a j)) QR1)
  (h:wb B M (fun i=>!(splitColorCastL (pT B M N) a i)) QL2=splitColorCastL (pT B M N) P2)
  (f:wb B N (fun j=>!(splitColorCastR (pT B M N) a j)) QR2=splitColorCastR (pT B M N) P2)
  {X0:B.Obj} (f_comp:kI (bS B) X0 (rO B (B.tensorObj M N) P1))
  (u:B.Hom X0 (B.tensorObj (rO B (rO B M (fun i=>!(splitColorCastL (pT B M N) a i))) QL1) (rO B (rO B N (fun j=>!(splitColorCastR (pT B M N) a j))) QR1)))
  (e:B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B M) k.symm) (rC B M _ QL1).hom) (homCast (C:=bS B) rfl (cG (rO B N) g.symm) (rC B N _ QR1).hom)) u= B.comp (rT B M N P1).hom f_comp.hom):
  B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B M) h) (rC B M _ QL2).hom) (homCast (C:=bS B) rfl (cG (rO B N) f) (rC B N _ QR2).hom))
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) c) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) b) (B.id _))) u)=
   B.comp (rT B M N P2).hom
    (q2 f_comp (qj (bS B) (cG (rO B (B.tensorObj M N)) d))).hom:=by
 subst d;subst c;subst b;dsimp only[q2,qj];rw[q1,q1,q1,bY B,bI B,bI B];exact e
theorem pf (B:cD) (M N:B.Obj)
  (b a:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (P1 P2:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (w:P1=P2)
  (QL1 QL2:Fin (B.pi0Obj (rO B M (fun i=>!(splitColorCastL (pT B M N) b i))))->Bool) (v:QL1=QL2)
  (QR1 QR2:Fin (B.pi0Obj (rO B N (fun j=>!(splitColorCastR (pT B M N) b j))))->Bool) (u:QR1=QR2)
  (BL1 BL2:Fin (B.pi0Obj (rO B M (splitColorCastL (pT B M N) a)))->Bool) (A:BL1=BL2)
  (BR1 BR2:Fin (B.pi0Obj (rO B N (splitColorCastR (pT B M N) a)))->Bool) (z:BR1=BR2)
  (bS1 bS2:Fin (B.pi0Obj (rO B (B.tensorObj M N) a))->Bool) (p:bS1=bS2)
  (y:splitColorCastL (pT B M N) P1=wb B M (fun i=>!(splitColorCastL (pT B M N) b i)) QL1)
  (t:splitColorCastR (pT B M N) P1=wb B N (fun j=>!(splitColorCastR (pT B M N) b j)) QR1)
  (o:splitColorCastL (pT B M N) P2=wb B M (splitColorCastL (pT B M N) a) BL1)
  (l:splitColorCastR (pT B M N) P2=wb B N (splitColorCastR (pT B M N) a) BR1)
  (k:wb B M (fun i=>!(splitColorCastL (pT B M N) b i)) QL2=wb B M (splitColorCastL (pT B M N) a) BL2)
  (g:wb B N (fun j=>!(splitColorCastR (pT B M N) b j)) QR2=wb B N (splitColorCastR (pT B M N) a) BR2)
  {X0:B.Obj} (f_comp:kI (bS B) X0 (rO B (B.tensorObj M N) P1))
  (g_comp:kI (bS B) (rO B (rO B (B.tensorObj M N) a) bS1) (rO B (B.tensorObj M N) P2))
  (uR:B.Hom X0 (B.tensorObj (rO B (rO B M (fun i=>!(splitColorCastL (pT B M N) b i))) QL1) (rO B (rO B N (fun j=>!(splitColorCastR (pT B M N) b j))) QR1)))
  (uL:B.Hom (rO B (rO B (B.tensorObj M N) a) bS1) (B.tensorObj (rO B (rO B M (splitColorCastL (pT B M N) a)) BL1) (rO B (rO B N (splitColorCastR (pT B M N) a)) BR1)))
  (E:B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B M) y.symm) (rC B M _ QL1).hom) (homCast (C:=bS B) rfl (cG (rO B N) t.symm) (rC B N _ QR1).hom)) uR= B.comp (rT B M N P1).hom f_comp.hom)
  (F:B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B M) o.symm) (rC B M _ BL1).hom) (homCast (C:=bS B) rfl (cG (rO B N) l.symm) (rC B N _ BR1).hom)) uL= B.comp (rT B M N P2).hom g_comp.hom):
  B.comp (B.tensorHom (B.comp (rC B M _ BL2).inv (homCast (C:=bS B) rfl (cG (rO B M) k) (rC B M _ QL2).hom)) (B.comp (rC B N _ BR2).inv (homCast (C:=bS B) rfl (cG (rO B N) g) (rC B N _ QR2).hom)))
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) v) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) u) (B.id _))) uR)=
   B.comp
    (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) A) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) z) (B.id _))) (B.comp uL (homCast (C:=bS B) (cG (rO B _) p) rfl (B.id _))))
    (q2 f_comp (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) w)) (q2 (ql g_comp) (qj (bS B) (cG (rO B (rO B (B.tensorObj M N) a)) p))))).hom:=by
 subst w;subst v;subst u;subst A;subst z;subst p;dsimp only[q2,qj,ql];simp only[q1,bY B,bI B,bJ B];apply q6 (qg (bZ B) (q2 (rC B M (splitColorCastL (pT B M N) a) BL1) (qj (bS B) (cG (rO B M) o.symm))) (q2 (rC B N (splitColorCastR (pT B M N) a) BR1) (qj (bS B) (cG (rO B N) l.symm))));dsimp only[qg,q2,qj];have s:∀ {X Y Z:B.Obj} (h:Y=Z) (f:B.Hom X Y),
   B.comp (homCast (C:=bS B) rfl h (B.id Y)) f=homCast (C:=bS B) rfl h f:=by
  intro X Y Z h;subst h;intro f;rw[q1,q1,bI B]
 rw[s,s]
 have d:B.comp (B.tensorHom
    (homCast (C:=bS B) rfl (cG (rO B M) o.symm) (rC B M _ BL1).hom)
    (homCast (C:=bS B) rfl (cG (rO B N) l.symm) (rC B N _ BR1).hom))
   (B.comp (B.tensorHom (B.comp (rC B M _ BL1).inv (homCast (C:=bS B) rfl (cG (rO B M) k) (rC B M _ QL1).hom)) (B.comp (rC B N _ BR1).inv (homCast (C:=bS B) rfl (cG (rO B N) g) (rC B N _ QR1).hom))) uR)=
   B.comp (rT B M N P1).hom f_comp.hom:=by
  rw[←bA B,←bK B];have c:∀(X:B.Obj) (A0 A1 A2:Fin (B.pi0Obj X)->Bool)
    (r:A0=A1) (q:A0=A2) (D:A1=A2)
    {Y Z:B.Obj} (e':kI (bS B) Y (rO B X A2))
    (f:B.Hom Z (rO B X A1)),
    B.comp (homCast (C:=bS B) rfl (cG (rO B X) q.symm) e'.hom)
     (B.comp e'.inv (homCast (C:=bS B) rfl (cG (rO B X) D) f))=
     homCast (C:=bS B) rfl (cG (rO B X) r.symm) f:=by
   intro X A0 A1 A2 r q D;subst r;subst q;intro Y Z e' f;simp only[q1,←bA B,e'.inv_hom,bI B]
  exact (cG (fun x=>B.comp x uR) (cY B.tensorHom (c M _ _ _ y o k (rC B M _ BL1) (rC B M _ QL1).hom) (c N _ _ _ t l g (rC B N _ BR1) (rC B N _ QR1).hom))).trans E
 refine d.trans (Eq.symm ?_);rw[←bA B,←bA B];refine (cG (fun x=>B.comp (B.comp x g_comp.inv) f_comp.hom) F).trans ?_;rw[bA B (rT B M N P1).hom,g_comp.inv_hom,bJ B]
theorem jo (B:cD) (M N:B.Obj)
  (b a:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (c:Fin (B.pi0Obj (rO B (B.tensorObj M N) (fun i=>!(b i))))->Bool)
  (bL_t:Fin (B.pi0Obj (rO B M (splitColorCastL (pT B M N) a)))->Bool)
  (bR_t:Fin (B.pi0Obj (rO B N (splitColorCastR (pT B M N) a)))->Bool)
  (b1' b2':Fin (B.pi0Obj (rO B (B.tensorObj M N) a))->Bool) (h:b1'=b2')
  (Q1 Q2:Fin (B.pi0Mor (rT B M N a).hom)->Bool) (l:Q1=Q2)
  (p:wb B (B.tensorObj M N) (fun i=>!(b i)) c=wb B (B.tensorObj M N) a b1')
  (o:wb B (B.tensorObj M N) (fun i=>!(b i)) c=wb B (B.tensorObj M N) a b2')
  (k:(fun i=>Q1 (B.srcMap (rT B M N a).hom i))=b1')
  (j:(fun i=>Q2 (B.srcMap (rT B M N a).hom i))=b2')
  (g:splitColorCastL (pT B _ _) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))=bL_t)
  (e:splitColorCastR (pT B _ _) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))=bR_t)
  (f:splitColorCastL (pT B _ _) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))=bL_t)
  (d:splitColorCastR (pT B _ _) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))=bR_t):
  B.comp
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) g) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) e) (B.id _))) (B.comp (B.comp (rT B (rO B M (splitColorCastL (pT B M N) a)) (rO B N (splitColorCastR (pT B M N) a)) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))).hom (homCast (C:=bS B) (cG (rO B _) k) rfl (B.restrictMor (rT B M N a).hom Q1))) (homCast (C:=bS B) (cG (rO B _) h) rfl (B.id _))))
   (q2 (rC B (B.tensorObj M N) (fun i=>!(b i)) c) (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) p)) (q2 (ql (rC B (B.tensorObj M N) a b1')) (qj (bS B) (cG (rO B (rO B (B.tensorObj M N) a)) h))))).hom=
  B.comp
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) f) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) d) (B.id _))) (B.comp (rT B (rO B M (splitColorCastL (pT B M N) a)) (rO B N (splitColorCastR (pT B M N) a)) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))).hom (homCast (C:=bS B) (cG (rO B _) j) rfl (B.restrictMor (rT B M N a).hom Q2))))
   (q2 (rC B (B.tensorObj M N) (fun i=>!(b i)) c) (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) o)) (ql (rC B (B.tensorObj M N) a b2')))).hom:=by
 subst h;subst l;dsimp only[q2,qj,ql];simp only[q1,bI B,bJ B]
theorem pi (B:cD) (M N:B.Obj)
  (a:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (P1 P2:Fin (B.pi0Obj (B.tensorObj M N))->Bool) (o:P1=P2)
  (BL1 BL2:Fin (B.pi0Obj (rO B M (splitColorCastL (pT B M N) a)))->Bool) (q:BL1=BL2)
  (BR1 BR2:Fin (B.pi0Obj (rO B N (splitColorCastR (pT B M N) a)))->Bool) (p:BR1=BR2)
  (bS1 bS2:Fin (B.pi0Obj (rO B (B.tensorObj M N) a))->Bool) (d:bS1=bS2)
  (i:splitColorCastL (pT B M N) P2=wb B M (splitColorCastL (pT B M N) a) BL1)
  (g:splitColorCastR (pT B M N) P2=wb B N (splitColorCastR (pT B M N) a) BR1)
  (k:splitColorCastL (pT B M N) P1=wb B M (splitColorCastL (pT B M N) a) BL2)
  (j:splitColorCastR (pT B M N) P1=wb B N (splitColorCastR (pT B M N) a) BR2)
  (g_comp:kI (bS B) (rO B (rO B (B.tensorObj M N) a) bS1) (rO B (B.tensorObj M N) P2))
  (uL:B.Hom (rO B (rO B (B.tensorObj M N) a) bS1) (B.tensorObj (rO B (rO B M (splitColorCastL (pT B M N) a)) BL1) (rO B (rO B N (splitColorCastR (pT B M N) a)) BR1)))
  (r:B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B M) i.symm) (rC B M _ BL1).hom) (homCast (C:=bS B) rfl (cG (rO B N) g.symm) (rC B N _ BR1).hom)) uL= B.comp (rT B M N P2).hom g_comp.hom):
  B.comp (B.tensorHom (B.comp (rC B M _ BL2).inv (homCast (C:=bS B) rfl (cG (rO B M) k) (B.id _))) (B.comp (rC B N _ BR2).inv (homCast (C:=bS B) rfl (cG (rO B N) j) (B.id _))))
   (rT B M N P1).hom=
   B.comp
    (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) q) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) p) (B.id _))) (B.comp uL (homCast (C:=bS B) (cG (rO B _) d) rfl (B.id _))))
    (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) o)) (q2 (ql g_comp) (qj (bS B) (cG (rO B (rO B (B.tensorObj M N) a)) d)))).hom:=by
 subst o;subst q;subst p;subst d;dsimp only[q2,qj,ql];simp only[q1,bY B,bI B,bJ B];apply q6 (qg (bZ B) (q2 (rC B M (splitColorCastL (pT B M N) a) BL1) (qj (bS B) (cG (rO B M) i.symm))) (q2 (rC B N (splitColorCastR (pT B M N) a) BR1) (qj (bS B) (cG (rO B N) g.symm))));dsimp only[qg,q2,qj];have l:∀ {X Y Z:B.Obj} (h:Y=Z) (f:B.Hom X Y),
   B.comp (homCast (C:=bS B) rfl h (B.id Y)) f=homCast (C:=bS B) rfl h f:=by
  intro X Y Z h;subst h;intro f;rw[q1,q1,bI B]
 rw[l,l,←bA B,←bK B];have b:∀(X:B.Obj) (A0 A2:Fin (B.pi0Obj X)->Bool) (c:A0=A2)
   {Y:B.Obj} (e':kI (bS B) Y (rO B X A2)),
   B.comp (homCast (C:=bS B) rfl (cG (rO B X) c.symm) e'.hom)
    (B.comp e'.inv (homCast (C:=bS B) rfl (cG (rO B X) c) (B.id _)))=
    B.id (rO B X A0):=by
  intro X A0 A2 c;subst c;intro Y e';rw[q1,q1,bJ B,e'.inv_hom]
 refine (cG (fun x=>B.comp x (rT B M N P1).hom) (cY B.tensorHom (b M _ _ i (rC B M _ BL1)) (b N _ _ g (rC B N _ BR1)))).trans ?_;rw[bY B,bI B];refine Eq.symm (by rw[←bA B];refine (cG (fun x=>B.comp x g_comp.inv) r).trans ?_;rw[bA B,g_comp.inv_hom,bJ B])
theorem jt (B:cD) (M N:B.Obj)
  (g a:Fin (B.pi0Obj (B.tensorObj M N))->Bool)
  (bL_t:Fin (B.pi0Obj (rO B M (splitColorCastL (pT B M N) a)))->Bool)
  (bR_t:Fin (B.pi0Obj (rO B N (splitColorCastR (pT B M N) a)))->Bool)
  (b1' b2':Fin (B.pi0Obj (rO B (B.tensorObj M N) a))->Bool) (f:b1'=b2')
  (Q1 Q2:Fin (B.pi0Mor (rT B M N a).hom)->Bool) (k:Q1=Q2)
  (o:g=wb B (B.tensorObj M N) a b1')
  (l:g=wb B (B.tensorObj M N) a b2')
  (j:(fun i=>Q1 (B.srcMap (rT B M N a).hom i))=b1')
  (h:(fun i=>Q2 (B.srcMap (rT B M N a).hom i))=b2')
  (e:splitColorCastL (pT B _ _) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))=bL_t)
  (c:splitColorCastR (pT B _ _) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))=bR_t)
  (d:splitColorCastL (pT B _ _) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))=bL_t)
  (b:splitColorCastR (pT B _ _) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))=bR_t):
  B.comp
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) e) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) c) (B.id _))) (B.comp (B.comp (rT B (rO B M (splitColorCastL (pT B M N) a)) (rO B N (splitColorCastR (pT B M N) a)) (fun u=>Q1 (B.tgtMap (rT B M N a).hom u))).hom (homCast (C:=bS B) (cG (rO B _) j) rfl (B.restrictMor (rT B M N a).hom Q1))) (homCast (C:=bS B) (cG (rO B _) f) rfl (B.id _))))
   (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) o)) (q2 (ql (rC B (B.tensorObj M N) a b1')) (qj (bS B) (cG (rO B (rO B (B.tensorObj M N) a)) f)))).hom=
  B.comp
   (B.comp (B.tensorHom (homCast (C:=bS B) rfl (cG (rO B _) d) (B.id _)) (homCast (C:=bS B) rfl (cG (rO B _) b) (B.id _))) (B.comp (rT B (rO B M (splitColorCastL (pT B M N) a)) (rO B N (splitColorCastR (pT B M N) a)) (fun u=>Q2 (B.tgtMap (rT B M N a).hom u))).hom (homCast (C:=bS B) (cG (rO B _) h) rfl (B.restrictMor (rT B M N a).hom Q2))))
   (q2 (qj (bS B) (cG (rO B (B.tensorObj M N)) l)) (ql (rC B (B.tensorObj M N) a b2'))).hom:=by
 subst f;subst k;dsimp only[q2,qj,ql];simp only[q1,bI B,bJ B,bA B]
theorem vy (B:cD) {A1 A2 X1 X2 Z:B.Obj}
  (f1:B.Hom X1 A1) (f2:B.Hom X2 A2) (u:B.Hom Z (B.tensorObj X1 X2))
  (h1:X1=X1) (h2:X2=X2) (rhs:B.Hom Z (B.tensorObj A1 A2))
  (h:B.comp (B.tensorHom f1 f2) (B.comp (B.tensorHom (homCast (C:=bS B) rfl h1 (B.id X1)) (homCast (C:=bS B) rfl h2 (B.id X2))) u)=rhs):
  B.comp (B.tensorHom f1 f2) u=rhs:=by
 simp only[q1,bY B,bI B] at h;exact h
theorem jy (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)) (M N:B.Obj):
  C.comp (qx B C F G H (B.tensorObj M N))
    (qr B C (z9 B C F G) H M N).hom=
   C.comp (qr B C F (z9 B C G H) M N).hom
    (C.tensorHom (qx B C F G H M) (qx B C F G H N)):=by
 suffices hinv:C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv (qx B C F G H (B.tensorObj M N))=
   C.comp (C.tensorHom (qx B C F G H M) (qx B C F G H N))
    ((z9 B C (z9 B C F G) H).tensorIso M N).inv by
  apply q6 (ql ((z9 B C F (z9 B C G H)).tensorIso M N));apply qi (ql ((z9 B C (z9 B C F G) H).tensorIso M N));dsimp only[ql]
  calc C.comp (C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv (C.comp (qx B C F G H (B.tensorObj M N)) ((z9 B C (z9 B C F G) H).tensorIso M N).hom))
          ((z9 B C (z9 B C F G) H).tensorIso M N).inv
      = C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv
          (C.comp (qx B C F G H (B.tensorObj M N)) (C.comp ((z9 B C (z9 B C F G) H).tensorIso M N).hom ((z9 B C (z9 B C F G) H).tensorIso M N).inv)):=by
        simp only[cA C]
    _=C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv (qx B C F G H (B.tensorObj M N)):=by rw[((z9 B C (z9 B C F G) H).tensorIso M N).inv_hom,cI C]
    _=C.comp (C.tensorHom (qx B C F G H M) (qx B C F G H N))
          ((z9 B C (z9 B C F G) H).tensorIso M N).inv:=hinv
    _=C.comp (C.comp (C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv ((z9 B C F (z9 B C G H)).tensorIso M N).hom) (C.tensorHom (qx B C F G H M) (qx B C F G H N)))
          ((z9 B C (z9 B C F G) H).tensorIso M N).inv:=by
        rw[((z9 B C F (z9 B C G H)).tensorIso M N).hom_inv,iC C]
    _=_:=by rw[cA C ((z9 B C F (z9 B C G H)).tensorIso M N).inv];rfl
 apply kk C (qo B C (z9 B C F G) H (B.tensorObj M N));intro k;apply a9 C (qo B C F G (rO B (B.tensorObj M N) (fun i=>!(nC (B.pi0Obj (B.tensorObj M N)) k.1 i)))) _;intro j
 let d:=B.tensorObj M N
 let e:=nC (B.pi0Obj d) k.1
 let ld:=rO B d (fun i=>!(e i))
 let g:=nC (B.pi0Obj ld) j.1
 let f:=yi B d e g
 let O:=vj B d e g
 let a:Fin (2^B.pi0Obj d):=wo f
 let s:nC (B.pi0Obj d) a.1=f:=q0 f
 let b:Fin (2^B.pi0Obj (rO B d (nC (B.pi0Obj d) a.1))):=wo (fun t=>O ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) s))⟩)
 let hl:=(qa B M N).invFun k
 let hn:=q8 hl
 let hm:=q9 hl
 have l1:(qa B M N).toFun hl=k:=(qa B M N).right_inv k
 let l9:=nC (B.pi0Obj M) hn.1
 let l8:=nC (B.pi0Obj N) hm.1
 have hy:splitColorCastL (pT B M N) e=l9:=
  (cG (splitColorCastL (pT B M N)) (cG (fun x:Fin _=>nC (B.pi0Obj d) x.1) l1.symm)).trans
   (qd B M N hl)
 have hx:splitColorCastR (pT B M N) e=l8:=
  (cG (splitColorCastR (pT B M N)) (cG (fun x:Fin _=>nC (B.pi0Obj d) x.1) l1.symm)).trans
   (qe B M N hl)
 have hp:splitColorCastL (pT B M N) (fun i=>!(e i))=fun i=>!(l9 i):=fE fun i=>cG (!·) (cF hy i)
 have ho:splitColorCastR (pT B M N) (fun i=>!(e i))=fun j=>!(l8 j):=fE fun j=>cG (!·) (cF hx j)
 let xt:=(B.restrictTensorIso M N (fun i=>!(e i))).hom
 let xi:Fin (B.pi0Mor xt)->Bool:=fun c=>g ⟨c.1,(bF B M N (fun i=>!(e i))) ▸ c.2⟩
 have hq:∀ i,xi (B.srcMap xt i)=g i:=fun i=>cG g (fZ (sZ B M N (fun i=>!(e i)) i))
 let jT:Fin (2^B.pi0Obj (B.tensorObj (rO B M (splitColorCastL (pT B M N) (fun i=>!(e i))))
   (rO B N (splitColorCastR (pT B M N) (fun i=>!(e i)))))):=
  wo (fun u=>xi (B.tgtMap xt u))
 let xw:=(qa B _ _).invFun jT
 let xk:=splitColorCastL (pT B _ _) (fun u=>xi (B.tgtMap xt u))
 let xj:=splitColorCastR (pT B _ _) (fun u=>xi (B.tgtMap xt u))
 let lg:Fin (B.pi0Obj (rO B M (fun i=>!(l9 i))))->Bool:=fun t=>xk ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) hp.symm))⟩
 let lf:Fin (B.pi0Obj (rO B N (fun j=>!(l8 j))))->Bool:=fun t=>xj ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) ho.symm))⟩
 have ⟨hFL,hFR,hF_mor⟩:=B.restrictComp_tensor M N (fun i=>!(e i)) (fun t=>!(g t)) (fun t=>!(xk t)) (fun t=>!(xj t))
  (fun c=>!(xi c)) (fun i=>cG (!·) (hq i)) rfl rfl
 have ⟨hGL1,hGR1,hG_mor1⟩:=B.restrictComp_tensor M N (fun i=>!(e i)) g xk xj xi hq rfl rfl
 let li:=yi B M l9 lg
 let lh:=yi B N l8 lf
 let βL:=vj B M l9 lg
 let βR:=vj B N l8 lf
 have lp:splitColorCastL (pT B M N) f=li:=by
  have h1:splitColorCastL (pT B M N) (fun i=>!(f i))=fun i=>!(li i):=by
   calc splitColorCastL (pT B M N) (fun i=>!(f i))
       = splitColorCastL (pT B M N) (wb B d (fun i=>!(e i)) (fun t=>!(g t))):=cG (splitColorCastL (pT B M N)) (z6 B d e g)
     _=wb B M (splitColorCastL (pT B M N) (fun i=>!(e i))) (fun t=>!(xk t)):=hFL
     _=wb B M (fun i=>!(l9 i)) (fun t=>!(lg t)):=by
         have J:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (h:P1=P2)
             (S1:Fin (B.pi0Obj (rO B M P1))->Bool) (S2:Fin (B.pi0Obj (rO B M P2))->Bool)
             (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) h))⟩),
             wb B M P1 S1=wb B M P2 S2:=by
           intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
         exact J _ _ hp _ _ (fun t=>rfl)
     _=fun i=>!(li i):=(z6 B M l9 lg).symm
  funext i;have hi:(!(splitColorCastL (pT B M N) f i))=(!(li i)):=cF h1 i
  cases h_a : splitColorCastL (pT B M N) f i <;> cases h_b : li i <;> rw[h_a,h_b] at hi <;> first | rfl | cases hi
 have ln:splitColorCastR (pT B M N) f=lh:=by
  have h1:splitColorCastR (pT B M N) (fun j=>!(f j))=fun j=>!(lh j):=by
   calc splitColorCastR (pT B M N) (fun j=>!(f j))
       = splitColorCastR (pT B M N) (wb B d (fun i=>!(e i)) (fun t=>!(g t))):=cG (splitColorCastR (pT B M N)) (z6 B d e g)
     _=wb B N (splitColorCastR (pT B M N) (fun i=>!(e i))) (fun t=>!(xj t)):=hFR
     _=wb B N (fun j=>!(l8 j)) (fun t=>!(lf t)):=by
         have J:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (h:P1=P2)
             (S1:Fin (B.pi0Obj (rO B N P1))->Bool) (S2:Fin (B.pi0Obj (rO B N P2))->Bool)
             (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) h))⟩),
             wb B N P1 S1=wb B N P2 S2:=by
           intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
         exact J _ _ ho _ _ (fun t=>rfl)
     _=fun j=>!(lh j):=(z6 B N l8 lf).symm
  funext j;have xn:(!(splitColorCastR (pT B M N) f j))=(!(lh j)):=cF h1 j
  cases h_a : splitColorCastR (pT B M N) f j <;> cases h_b : lh j <;> rw[h_a,h_b] at xn <;> first | rfl | cases xn
 let l0:=(B.restrictTensorIso M N f).hom
 let hk:Fin (B.pi0Mor l0)->Bool:=fun c=>O ⟨c.1,(bF B M N f) ▸ c.2⟩
 have X:∀ i,hk (B.srcMap l0 i)=O i:=fun i=>cG O (fZ (sZ B M N f i))
 let q:=splitColorCastL (pT B _ _) (fun u=>hk (B.tgtMap l0 u))
 let p:=splitColorCastR (pT B _ _) (fun u=>hk (B.tgtMap l0 u))
 obtain ⟨hHL,hHR,hH_mor⟩:=B.restrictComp_tensor M N f O q p hk X rfl rfl
 obtain ⟨hGL2,hGR2,hG_mor2⟩:=B.restrictComp_tensor M N f (fun t=>!(O t)) (fun t=>!(q t)) (fun t=>!(p t))
  (fun c=>!(hk c)) (fun i=>cG (!·) (X i)) rfl rfl
 have hβL:∀ t,q t=βL ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) lp))⟩:=by
  intro t;have h1:wb B M (splitColorCastL (pT B M N) f) q=l9:=hHL.symm.trans ((cG (splitColorCastL (pT B M N)) (z7 B d e g)).trans hy)
  have h2:q t=l9 (B.restrictInc M (splitColorCastL (pT B M N) f) t):=by rw[←h1];exact ((zk B M _ q _ (B.restrictInc_mem M _ t)).trans (cG q (B.restrictPre_inc M _ t))).symm
  rw[h2];dsimp only[βL,vj];have J:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (h:P1=P2)
    (u1:Fin (B.pi0Obj (rO B M P1))) (u2:Fin (B.pi0Obj (rO B M P2))),
    u1.1=u2.1->B.restrictInc M P1 u1=B.restrictInc M P2 u2:=by
   intro P1 P2 h;subst h;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
  exact cG l9 (J _ li lp t _ rfl)
 have hβR:∀ t,p t=βR ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) ln))⟩:=by
  intro t;have h1:wb B N (splitColorCastR (pT B M N) f) p=l8:=hHR.symm.trans ((cG (splitColorCastR (pT B M N)) (z7 B d e g)).trans hx)
  have h2:p t=l8 (B.restrictInc N (splitColorCastR (pT B M N) f) t):=by rw[←h1];exact ((zk B N _ p _ (B.restrictInc_mem N _ t)).trans (cG p (B.restrictPre_inc N _ t))).symm
  rw[h2];dsimp only[βR,vj];have J:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (h:P1=P2)
    (u1:Fin (B.pi0Obj (rO B N P1))) (u2:Fin (B.pi0Obj (rO B N P2))),
    u1.1=u2.1->B.restrictInc N P1 u1=B.restrictInc N P2 u2:=by
   intro P1 P2 h;subst h;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
  exact cG l8 (J _ lh ln t _ rfl)
 let hw:=(qa B M N).invFun a
 have lq:(qa B M N).toFun hw=a:=(qa B M N).right_inv a
 let k1:=q8 hw
 let xz:=q9 hw
 have haL_eq:k1=wo li:=by
  have h1:nC (B.pi0Obj M) k1.1=li:=
   (qd B M N hw).symm.trans
    ((cG (splitColorCastL (pT B M N)) ((cG (fun x:Fin _=>nC (B.pi0Obj d) x.1) lq).trans s)).trans lp)
  exact (q7 k1).symm.trans (cG wo h1)
 have haR_eq:xz=wo lh:=by
  have h1:nC (B.pi0Obj N) xz.1=lh:=
   (qe B M N hw).symm.trans
    ((cG (splitColorCastR (pT B M N)) ((cG (fun x:Fin _=>nC (B.pi0Obj d) x.1) lq).trans s)).trans ln)
  exact (q7 xz).symm.trans (cG wo h1)
 have hLHS:C.comp (C.comp (C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv (qx B C F G H d))
    (C.inj (qo B C (z9 B C F G) H d) k))
   (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _))=
   C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) k1) (C.inj (qo B C F (z9 B C G H) N) xz))
    (C.comp (qn B C F (z9 B C G H) M N hw).inv (C.comp (homCast (C:=cS C) (cG (qo B C F (z9 B C G H) d) lq) rfl (C.id _)) (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) a.1))) b)) (ux B C F G H d k j).hom))):=by
  calc _=C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv
          (C.comp (qx B C F G H d) (C.comp (C.inj (qo B C (z9 B C F G) H d) k) (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _)))):=by
        erw[cA C,cA C,cA C]
    _=C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv
          (C.comp (C.inj (qo B C F (z9 B C G H) d) a) (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) a.1))) b)) (ux B C F G H d k j).hom)):=by
        exact cG (C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv) (yr B C F G H d k j)
    _=C.comp (C.comp ((z9 B C F (z9 B C G H)).tensorIso M N).inv (C.inj (qo B C F (z9 B C G H) d) a))
          (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) a.1))) b)) (ux B C F G H d k j).hom):=(cA C _ _ _).symm
    _=_:=by erw[vb B C F (z9 B C G H) M N a,cA C,cA C,cA C];rfl
 have hRHS:C.comp (C.comp (C.comp (C.tensorHom (qx B C F G H M) (qx B C F G H N))
     ((z9 B C (z9 B C F G) H).tensorIso M N).inv) (C.inj (qo B C (z9 B C F G) H d) k))
   (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _))=
   C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) hn)) (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) hm)))
    (C.comp (qn B C (z9 B C F G) H M N hl).inv (C.comp (homCast (C:=cS C) (cG (qo B C (z9 B C F G) H d) l1) rfl (C.id _)) (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _)))):=by
  calc _=C.comp (C.tensorHom (qx B C F G H M) (qx B C F G H N))
          (C.comp (C.comp ((z9 B C (z9 B C F G) H).tensorIso M N).inv (C.inj (qo B C (z9 B C F G) H d) k)) (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _))):=by
        erw[cA C (C.tensorHom (qx B C F G H M) (qx B C F G H N)),
          cA C (C.tensorHom (qx B C F G H M) (qx B C F G H N))]
    _=C.comp (C.tensorHom (qx B C F G H M) (qx B C F G H N))
          (C.comp (C.tensorHom (C.inj (qo B C (z9 B C F G) H M) hn) (C.inj (qo B C (z9 B C F G) H N) hm)) (C.comp (qn B C (z9 B C F G) H M N hl).inv (C.comp (homCast (C:=cS C) (cG (qo B C (z9 B C F G) H d) l1) rfl (C.id _)) (C.tensorHom (C.inj (qo B C F G ld) j) (C.id _))))):=by
        erw[vb B C (z9 B C F G) H M N k,cA C,cA C,cA C];rfl
    _=_:=by erw[←cA C (C.tensorHom (qx _ _ _ _ _ _) _),←tC C]
 refine hLHS.trans (Eq.trans ?_ hRHS.symm);have x3:∀(a0:Fin (2^B.pi0Obj d)) (xh:nC (B.pi0Obj d) a0.1=f)
   (pa0:Fin (2^B.pi0Obj M*2^B.pi0Obj N)) (x2:(qa B M N).toFun pa0=a0)
   (k0:Fin (2^B.pi0Obj d)) (xg:nC (B.pi0Obj d) k0.1=e)
   (j0:Fin (2^B.pi0Obj (rO B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)))))
   (xy:nC _ j0.1=fun t=>g ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) (fE fun i=>cG (!·) (cF xg i))))⟩)
   (pk0:Fin (2^B.pi0Obj M*2^B.pi0Obj N)) (x1:(qa B M N).toFun pk0=k0),
   let xs:=q8 pa0
   let xr:=q9 pa0
   let xm:=q8 pk0
   let xl:=q9 pk0
   let la:Fin (2^B.pi0Obj (rO B d (nC (B.pi0Obj d) a0.1))):=wo (fun t=>O ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) xh))⟩)
   let he:C.Hom
     (cO C (qo B C F G (rO B d (fun i=>!(nC (B.pi0Obj d) k0.1 i))) j0) (H.obj (rO B d (nC (B.pi0Obj d) k0.1))))
     (cO C (F.obj (rO B d (fun i=>!(nC (B.pi0Obj d) a0.1 i)))) (qo B C G H (rO B d (nC (B.pi0Obj d) a0.1)) la)):=
    C.comp (C.tensorHom (F.map (q2 (rC B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)) (fun t=>!(nC _ j0.1 t))) (qj (bS B) (cG (rO B d) (by
         rw[xh]
         have h1:wb B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)) (fun t=>!(nC _ j0.1 t))=wb B d (fun i=>!(e i)) (fun t=>!(g t)):=by
          have J:∀(P1 P2:Fin (B.pi0Obj d)->Bool) (h:P1=P2) (S1:Fin (B.pi0Obj (rO B d P1))->Bool) (S2:Fin (B.pi0Obj (rO B d P2))->Bool) (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) h))⟩),wb B d P1 S1=wb B d P2 S2:=by intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
          exact J _ _ (fE fun i=>cG (!·) (cF xg i)) _ _ (fun t=>cG (!·) (cF xy t))
         exact h1.trans (z6 B d e g).symm)))).hom) (C.tensorHom (G.map (q2 (rC B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)) (nC _ j0.1)) (q2 (qj (bS B) (cG (rO B d) (by
          have h1:wb B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)) (nC _ j0.1)=wb B d (fun i=>!(e i)) g:=by
           have J:∀(P1 P2:Fin (B.pi0Obj d)->Bool) (h:P1=P2) (S1:Fin (B.pi0Obj (rO B d P1))->Bool) (S2:Fin (B.pi0Obj (rO B d P2))->Bool) (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) h))⟩),wb B d P1 S1=wb B d P2 S2:=by intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
           exact J _ _ (fE fun i=>cG (!·) (cF xg i)) _ _ (fun t=>cF xy t)
          have h2:wb B d (nC (B.pi0Obj d) a0.1) (fun t=>!(nC _ la.1 t))=wb B d f (fun t=>!(O t)):=by
           have J:∀(P1 P2:Fin (B.pi0Obj d)->Bool) (h:P1=P2) (S1:Fin (B.pi0Obj (rO B d P1))->Bool) (S2:Fin (B.pi0Obj (rO B d P2))->Bool) (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) h))⟩),wb B d P1 S1=wb B d P2 S2:=by intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
           exact J _ _ xh _ _ (fun t=>cG (!·) (cF (q0 _) t))
          exact h1.trans ((zr B d e g).symm.trans h2.symm)))) (ql (rC B d (nC (B.pi0Obj d) a0.1) (fun t=>!(nC _ la.1 t)))))).hom) (H.map (q2 (qj (bS B) (cG (rO B d) (by
         rw[xg]
         have h2:wb B d (nC (B.pi0Obj d) a0.1) (nC _ la.1)=wb B d f O:=by
          have J:∀(P1 P2:Fin (B.pi0Obj d)->Bool) (h:P1=P2) (S1:Fin (B.pi0Obj (rO B d P1))->Bool) (S2:Fin (B.pi0Obj (rO B d P2))->Bool) (U:∀ t,S1 t=S2 ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) h))⟩),wb B d P1 S1=wb B d P2 S2:=by intro P1 P2 h;subst h;intro S1 S2 U;have:S1=S2:=funext U;subst this;rfl
          exact J _ _ xh _ _ (fun t=>cF (q0 _) t)
         exact (z7 B d e g).symm.trans h2.symm))) (ql (rC B d (nC (B.pi0Obj d) a0.1) (nC _ la.1)))).hom)))
     (aI C _ _ _).hom
   C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) xs) (C.inj (qo B C F (z9 B C G H) N) xr))
    (C.comp (qn B C F (z9 B C G H) M N pa0).inv (C.comp (homCast (C:=cS C) (cG (qo B C F (z9 B C G H) d) x2) rfl (C.id _)) (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) a0.1))) la)) he)))=
   C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) xm)) (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) xl)))
    (C.comp (qn B C (z9 B C F G) H M N pk0).inv (C.comp (homCast (C:=cS C) (cG (qo B C (z9 B C F G) H d) x1) rfl (C.id _)) (C.tensorHom (C.inj (qo B C F G (rO B d (fun i=>!(nC (B.pi0Obj d) k0.1 i)))) j0) (C.id _)))):=by
  intro a0 xh pa0 x2;subst x2;intro k0 xg j0 xy pk0 x1;subst x1;intro xs xr xm xl la he;rw[q1,q1,iC C,iC C];have x5:C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) xs) (C.inj (qo B C F (z9 B C G H) N) xr))
    (C.comp (qn B C F (z9 B C G H) M N pa0).inv (C.comp (C.tensorHom (C.id _) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) ((qa B M N).toFun pa0).1))) la)) he))=
   C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) xs) (C.inj (qo B C F (z9 B C G H) N) xr))
    (C.comp (qt (cM C) _ _ _ _).inv (C.comp (C.tensorHom (C.comp ((tS F) _ _).inv (C.comp (homCast (C:=cS C) (cG F.obj (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF (qd B M N pa0) i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF (qe B M N pa0) j)).symm))) rfl (C.id _)) (F.map (B.restrictTensorIso M N (fun i=>!(nC (B.pi0Obj d) ((qa B M N).toFun pa0).1 i))).hom))) (C.comp (qr B C G H _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C G H) (cY B.tensorObj (cG (rO B M) (qd B M N pa0).symm) (cG (rO B N) (qe B M N pa0).symm))) rfl (C.id _)) (C.comp (zf B C G H (B.restrictTensorIso M N (nC (B.pi0Obj d) ((qa B M N).toFun pa0).1)).hom) (C.inj (qo B C G H (rO B d (nC (B.pi0Obj d) ((qa B M N).toFun pa0).1))) la))))) he)):=by
   apply cG (C.comp _);dsimp only[qn,q2,qg,qj,ql,zn,z9];rw[cA C (qt (cM C) _ _ _ _).inv];apply cG (C.comp (qt (cM C) _ _ _ _).inv);rw[←cA C (C.tensorHom _ _),←tC C,cI C];simp only[cA C];rfl
  have x4:C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) xm))
     (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) xl)))
    (C.comp (qn B C (z9 B C F G) H M N pk0).inv (C.tensorHom (C.inj (qo B C F G (rO B d (fun i=>!(nC (B.pi0Obj d) ((qa B M N).toFun pk0).1 i)))) j0) (C.id _)))=
   C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) xm)) (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) xl)))
    (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (qr B C F G _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C F G) (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF (qd B M N pk0) i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF (qe B M N pk0) j)).symm))) rfl (C.id _)) (C.comp (zf B C F G (B.restrictTensorIso M N (fun i=>!(nC (B.pi0Obj d) ((qa B M N).toFun pk0).1 i))).hom) (C.inj (qo B C F G (rO B d (fun i=>!(nC (B.pi0Obj d) ((qa B M N).toFun pk0).1 i)))) j0)))) (C.comp ((tS H) _ _).inv (C.comp (homCast (C:=cS C) (cG H.obj (cY B.tensorObj (cG (rO B M) (qd B M N pk0).symm) (cG (rO B N) (qe B M N pk0).symm))) rfl (C.id _)) (H.map (B.restrictTensorIso M N (nC (B.pi0Obj d) ((qa B M N).toFun pk0).1)).hom))))):=by
   apply cG (C.comp _);dsimp only[qn,q2,qg,qj,ql,zn,z9];rw[cA C (qt (cM C) _ _ _ _).inv];apply cG (C.comp (qt (cM C) _ _ _ _).inv);rw[←tC C,cI C];simp only[cA C];rfl
  rw[x5,x4];have T:
    ∀(lc:Fin (B.pi0Obj d)->Bool) (Z:lc=f)
     (lb:Fin (B.pi0Obj d)->Bool) (Y:lb=e)
     (aL1:Fin (2^B.pi0Obj M)) (l5:splitColorCastL (pT B M N) lc=nC (B.pi0Obj M) aL1.1)
     (aR1:Fin (2^B.pi0Obj N)) (l4:splitColorCastR (pT B M N) lc=nC (B.pi0Obj N) aR1.1)
     (kL1:Fin (2^B.pi0Obj M)) (l3:splitColorCastL (pT B M N) lb=nC (B.pi0Obj M) kL1.1)
     (kR1:Fin (2^B.pi0Obj N)) (l2:splitColorCastR (pT B M N) lb=nC (B.pi0Obj N) kR1.1)
     (b1:Fin (2^B.pi0Obj (rO B d lc)))
     (V:nC _ b1.1=fun t=>O ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) Z))⟩)
     (j1:Fin (2^B.pi0Obj (rO B d (fun i=>!(lb i)))))
     (xx:nC _ j1.1=fun t=>g ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B d) (fE fun i=>cG (!·) (cF Y i))))⟩),
    C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) aL1) (C.inj (qo B C F (z9 B C G H) N) aR1))
     (C.comp (qt (cM C) _ _ _ _).inv (C.comp (C.tensorHom (C.comp ((tS F) _ _).inv (C.comp (homCast (C:=cS C) (cG F.obj (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF l5 i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF l4 j)).symm))) rfl (C.id _)) (F.map (B.restrictTensorIso M N (fun i=>!(lc i))).hom))) (C.comp (qr B C G H _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C G H) (cY B.tensorObj (cG (rO B M) l5.symm) (cG (rO B N) l4.symm))) rfl (C.id _)) (C.comp (zf B C G H (B.restrictTensorIso M N lc).hom) (C.inj (qo B C G H (rO B d lc)) b1))))) (C.comp (C.tensorHom (F.map (q2 (rC B d (fun i=>!(lb i)) (fun t=>!(nC _ j1.1 t))) (qj (bS B) (cG (rO B d) (by subst Z;subst Y;have:nC _ j1.1=g:=xx;rw[this];exact (z6 B d e g).symm)))).hom) (C.tensorHom (G.map (q2 (rC B d (fun i=>!(lb i)) (nC _ j1.1)) (q2 (qj (bS B) (cG (rO B d) (by subst Z;subst Y;have h1:nC _ j1.1=g:=xx;have h2:nC _ b1.1=O:=V;rw[h1,h2];exact (zr B d e g).symm))) (ql (rC B d lc (fun t=>!(nC _ b1.1 t)))))).hom) (H.map (q2 (qj (bS B) (cG (rO B d) (by subst Z;subst Y;have h2:nC _ b1.1=O:=V;rw[h2];exact (z7 B d e g).symm))) (ql (rC B d lc (nC _ b1.1)))).hom))) (aI C _ _ _).hom)))=
    C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) kL1)) (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) kR1)))
     (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (qr B C F G _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C F G) (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF l3 i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF l2 j)).symm))) rfl (C.id _)) (C.comp (zf B C F G (B.restrictTensorIso M N (fun i=>!(lb i))).hom) (C.inj (qo B C F G (rO B d (fun i=>!(lb i)))) j1)))) (C.comp ((tS H) _ _).inv (C.comp (homCast (C:=cS C) (cG H.obj (cY B.tensorObj (cG (rO B M) l3.symm) (cG (rO B N) l2.symm))) rfl (C.id _)) (H.map (B.restrictTensorIso M N lb).hom))))):=by
   intro lc Z;subst Z;intro lb Y;subst Y;intro aL1 l5 aR1 l4 kL1 l3 kR1 l2 b1 V j1 xx;have h_aL1_eq:aL1=wo li:=(q7 aL1).symm.trans (cG wo (l5.symm.trans lp));have h_aR1_eq:aR1=wo lh:=(q7 aR1).symm.trans (cG wo (l4.symm.trans ln));have l7:kL1=hn:=(q7 kL1).symm.trans (cG wo (l3.symm.trans hy)) |>.trans (q7 hn);have l6:kR1=hm:=(q7 kR1).symm.trans (cG wo (l2.symm.trans hx)) |>.trans (q7 hm);subst l7;subst l6;have h_j1:j1=j:=(q7 j1).symm.trans ((cG wo xx).trans (q7 j));subst j1;have ls:
     ∀(hv:Fin (B.pi0Obj M)->Bool) (S:splitColorCastL (pT B M N) f=hv)
      (ht:Fin (B.pi0Obj N)->Bool) (R:splitColorCastR (pT B M N) f=ht)
      (hs:Fin (B.pi0Obj M)->Bool) (Q:splitColorCastL (pT B M N) e=hs)
      (hr:Fin (B.pi0Obj N)->Bool) (P:splitColorCastR (pT B M N) e=hr)
      (D:hv=nC (B.pi0Obj M) aL1.1)
      (z:ht=nC (B.pi0Obj N) aR1.1)
      (y:hs=nC (B.pi0Obj M) hn.1)
      (w:hr=nC (B.pi0Obj N) hm.1),
     C.comp (C.tensorHom (C.inj (qo B C F (z9 B C G H) M) aL1) (C.inj (qo B C F (z9 B C G H) N) aR1))
      (C.comp (qt (cM C) _ _ _ _).inv (C.comp (C.tensorHom (C.comp ((tS F) _ _).inv (C.comp (homCast (C:=cS C) (cG F.obj (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF (S.trans D) i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF (R.trans z) j)).symm))) rfl (C.id _)) (F.map (B.restrictTensorIso M N (fun i=>!(f i))).hom))) (C.comp (qr B C G H _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C G H) (cY B.tensorObj (cG (rO B M) (S.trans D).symm) (cG (rO B N) (R.trans z).symm))) rfl (C.id _)) (C.comp (zf B C G H (B.restrictTensorIso M N f).hom) (C.inj (qo B C G H (rO B d f)) b1))))) (C.comp (C.tensorHom (F.map (q2 (rC B d (fun i=>!(e i)) (fun t=>!(g t))) (qj (bS B) (cG (rO B d) (z6 B d e g).symm))).hom) (C.tensorHom (G.map (q2 (rC B d (fun i=>!(e i)) g) (q2 (qj (bS B) (cG (rO B d) (by rw[V];exact (zr B d e g).symm))) (ql (rC B d f (fun t=>!(nC _ b1.1 t)))))).hom) (H.map (q2 (qj (bS B) (cG (rO B d) ((z7 B d e g).symm.trans (cG (wb B d f) V.symm)))) (ql (rC B d f (nC _ b1.1)))).hom))) (aI C _ _ _).hom)))=
     C.comp (C.tensorHom (C.comp (qx B C F G H M) (C.inj (qo B C (z9 B C F G) H M) hn)) (C.comp (qx B C F G H N) (C.inj (qo B C (z9 B C F G) H N) hm)))
      (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (qr B C F G _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C F G) (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF (Q.trans y) i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF (P.trans w) j)).symm))) rfl (C.id _)) (C.comp (zf B C F G (B.restrictTensorIso M N (fun i=>!(e i))).hom) (C.inj (qo B C F G ld) j)))) (C.comp ((tS H) _ _).inv (C.comp (homCast (C:=cS C) (cG H.obj (cY B.tensorObj (cG (rO B M) (Q.trans y).symm) (cG (rO B N) (P.trans w).symm))) rfl (C.id _)) (H.map (B.restrictTensorIso M N e).hom))))):=by
    intro hv S ht R hs Q hr P D z y w;have x0:=vo B C G H M N f b1;have hz:=vo B C F G M N (fun i=>!(e i)) j;have v:nC (B.pi0Obj (rO B d f)) b1.1=O:=V
    let xa:=wo (fun u=>nC (B.pi0Obj (rO B d f)) b1.1 ⟨(B.tgtMap l0 u).1,(bF B M N f) ▸ (B.tgtMap l0 u).2⟩)
    let r:=(qa B _ _).invFun xa
    let lk:=q8 xw
    let lj:=q9 xw
    have xo:∀(P1:Fin (B.pi0Obj M)->Bool) (h1:splitColorCastL (pT B M N) f=P1)
      (P2:Fin (B.pi0Obj N)->Bool) (h2:splitColorCastR (pT B M N) f=P2)
      (P3:Fin (B.pi0Obj M)->Bool) (h3:splitColorCastL (pT B M N) e=P3)
      (P4:Fin (B.pi0Obj N)->Bool) (h4:splitColorCastR (pT B M N) e=P4)
      (gL:C.Hom (cO C (F.obj (rO B M (fun i=>!(P1 i)))) (w0 B C G H (rO B M P1))) ((z9 B C F (z9 B C G H)).obj M))
      (gR:C.Hom (cO C (F.obj (rO B N (fun j=>!(P2 j)))) (w0 B C G H (rO B N P2))) ((z9 B C F (z9 B C G H)).obj N))
      (fL:C.Hom (cO C (w0 B C F G (rO B M (fun i=>!(P3 i)))) (H.obj (rO B M P3))) ((z9 B C F (z9 B C G H)).obj M))
      (fR:C.Hom (cO C (w0 B C F G (rO B N (fun j=>!(P4 j)))) (H.obj (rO B N P4))) ((z9 B C F (z9 B C G H)).obj N)),
      (∀(h1':splitColorCastL (pT B M N) f=splitColorCastL (pT B M N) f) (h2':splitColorCastR (pT B M N) f=splitColorCastR (pT B M N) f) (h3':splitColorCastL (pT B M N) e=splitColorCastL (pT B M N) e) (h4':splitColorCastR (pT B M N) e=splitColorCastR (pT B M N) e),
       let gL':C.Hom (cO C (F.obj (rO B M (fun i=>!(splitColorCastL (pT B M N) f i)))) (w0 B C G H (rO B M (splitColorCastL (pT B M N) f)))) _:=homCast (C:=cS C) (cY (cO C) (cG F.obj (cG (rO B M) (fE fun i=>cG (!·) (cF h1.symm i)))) (cG (w0 B C G H) (cG (rO B M) h1.symm))) rfl gL
       let gR':C.Hom (cO C (F.obj (rO B N (fun j=>!(splitColorCastR (pT B M N) f j)))) (w0 B C G H (rO B N (splitColorCastR (pT B M N) f)))) _:=homCast (C:=cS C) (cY (cO C) (cG F.obj (cG (rO B N) (fE fun j=>cG (!·) (cF h2.symm j)))) (cG (w0 B C G H) (cG (rO B N) h2.symm))) rfl gR
       let fL':C.Hom (cO C (w0 B C F G (rO B M (fun i=>!(splitColorCastL (pT B M N) e i)))) (H.obj (rO B M (splitColorCastL (pT B M N) e)))) _:=homCast (C:=cS C) (cY (cO C) (cG (w0 B C F G) (cG (rO B M) (fE fun i=>cG (!·) (cF h3.symm i)))) (cG H.obj (cG (rO B M) h3.symm))) rfl fL
       let fR':C.Hom (cO C (w0 B C F G (rO B N (fun j=>!(splitColorCastR (pT B M N) e j)))) (H.obj (rO B N (splitColorCastR (pT B M N) e)))) _:=homCast (C:=cS C) (cY (cO C) (cG (w0 B C F G) (cG (rO B N) (fE fun j=>cG (!·) (cF h4.symm j)))) (cG H.obj (cG (rO B N) h4.symm))) rfl fR
       C.comp (C.tensorHom gL' gR')
        (C.comp (qt (cM C) _ _ _ _).inv
         (C.comp (C.tensorHom
          (C.comp ((tS F) _ _).inv (F.map (B.restrictTensorIso M N (fun i=>!(f i))).hom))
          (C.comp (qr B C G H _ _).inv (C.comp (zf B C G H (B.restrictTensorIso M N f).hom) (C.inj (qo B C G H (rO B d f)) b1))))
          (C.comp (C.tensorHom
           (F.map (q2 (rC B d (fun i=>!(e i)) (fun t=>!(g t)))
            (qj (bS B) (cG (rO B d) (z6 B d e g).symm))).hom)
           (C.tensorHom
            (G.map (q2 (rC B d (fun i=>!(e i)) g)
             (q2 (qj (bS B) (cG (rO B d) (by rw[V];exact (zr B d e g).symm)))
              (ql (rC B d f (fun t=>!(nC _ b1.1 t)))))).hom)
            (H.map (q2 (qj (bS B) (cG (rO B d) ((z7 B d e g).symm.trans (cG (wb B d f) V.symm))))
             (ql (rC B d f (nC _ b1.1)))).hom)))
           (aI C _ _ _).hom)))=
       C.comp (C.tensorHom fL' fR')
        (C.comp (qt (cM C) _ _ _ _).inv
         (C.tensorHom
          (C.comp (qr B C F G _ _).inv (C.comp (zf B C F G (B.restrictTensorIso M N (fun i=>!(e i))).hom) (C.inj (qo B C F G ld) j)))
          (C.comp ((tS H) _ _).inv (H.map (B.restrictTensorIso M N e).hom))))) ->
      C.comp (C.tensorHom gL gR)
       (C.comp (qt (cM C) _ _ _ _).inv (C.comp (C.tensorHom (C.comp ((tS F) _ _).inv (C.comp (homCast (C:=cS C) (cG F.obj (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF h1 i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF h2 j)).symm))) rfl (C.id _)) (F.map (B.restrictTensorIso M N (fun i=>!(f i))).hom))) (C.comp (qr B C G H _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C G H) (cY B.tensorObj (cG (rO B M) h1.symm) (cG (rO B N) h2.symm))) rfl (C.id _)) (C.comp (zf B C G H (B.restrictTensorIso M N f).hom) (C.inj (qo B C G H (rO B d f)) b1))))) (C.comp (C.tensorHom (F.map (q2 (rC B d (fun i=>!(e i)) (fun t=>!(g t))) (qj (bS B) (cG (rO B d) (z6 B d e g).symm))).hom) (C.tensorHom (G.map (q2 (rC B d (fun i=>!(e i)) g) (q2 (qj (bS B) (cG (rO B d) (by rw[V];exact (zr B d e g).symm))) (ql (rC B d f (fun t=>!(nC _ b1.1 t)))))).hom) (H.map (q2 (qj (bS B) (cG (rO B d) ((z7 B d e g).symm.trans (cG (wb B d f) V.symm)))) (ql (rC B d f (nC _ b1.1)))).hom))) (aI C _ _ _).hom)))=
      C.comp (C.tensorHom fL fR)
       (C.comp (qt (cM C) _ _ _ _).inv (C.tensorHom (C.comp (qr B C F G _ _).inv (C.comp (homCast (C:=cS C) (cG (w0 B C F G) (cY B.tensorObj (cG (rO B M) (fE fun i=>cG (!·) (cF h3 i)).symm) (cG (rO B N) (fE fun j=>cG (!·) (cF h4 j)).symm))) rfl (C.id _)) (C.comp (zf B C F G (B.restrictTensorIso M N (fun i=>!(e i))).hom) (C.inj (qo B C F G ld) j)))) (C.comp ((tS H) _ _).inv (C.comp (homCast (C:=cS C) (cG H.obj (cY B.tensorObj (cG (rO B M) h3.symm) (cG (rO B N) h4.symm))) rfl (C.id _)) (H.map (B.restrictTensorIso M N e).hom))))):=by
     intro P1 h1;subst h1;intro P2 h2;subst h2;intro P3 h3;subst h3;intro P4 h4;subst h4;intro gL gR fL fR hcore;have W:=hcore rfl rfl rfl rfl;dsimp only at W;rw[q1,q1,q1,q1] at W;rw[q1,q1,q1,q1,iC C,iC C,iC C,iC C];exact W
    apply xo _ (S.trans D) _ (R.trans z) _ (Q.trans y) _ (P.trans w);intro _ _ _ _;dsimp only;rw[x0];erw[hz];rw[p1 (cM C)];erw[pd (cM C)];have I:nC _ lk.1=xk:=
     (qd B _ _ xw).symm.trans
      (cG (splitColorCastL (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv jT)).trans (q0 _)))
    have E:nC _ lj.1=xj:=
     (qe B _ _ xw).symm.trans
      (cG (splitColorCastR (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv jT)).trans (q0 _)))
    have o:nC _ (q8 r).1=q:=by
     have h1:(fun u=>nC (B.pi0Obj (rO B d f)) b1.1 ⟨(B.tgtMap l0 u).1,(bF B M N f) ▸ (B.tgtMap l0 u).2⟩)=
       fun u=>hk (B.tgtMap l0 u):=fE fun u=>cF v _
     exact (qd B _ _ r).symm.trans
      (cG (splitColorCastL (pT B _ _)) (((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)).trans h1))
    have l:nC _ (q9 r).1=p:=by
     have h1:(fun u=>nC (B.pi0Obj (rO B d f)) b1.1 ⟨(B.tgtMap l0 u).1,(bF B M N f) ▸ (B.tgtMap l0 u).2⟩)=
       fun u=>hk (B.tgtMap l0 u):=fE fun u=>cF v _
     exact (qe B _ _ r).symm.trans
      (cG (splitColorCastR (pT B _ _)) (((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)).trans h1))
    have x9:wb B M (fun i=>!(splitColorCastL (pT B M N) e i)) (fun t=>!(nC _ lk.1 t))=
      fun i=>!(splitColorCastL (pT B M N) f i):=by
     erw[I];exact hFL.symm.trans (cG (splitColorCastL (pT B M N)) (z6 B d e g).symm)
    have x8:wb B N (fun j=>!(splitColorCastR (pT B M N) e j)) (fun t=>!(nC _ lj.1 t))=
      fun j=>!(splitColorCastR (pT B M N) f j):=by
     erw[E];exact hFR.symm.trans (cG (splitColorCastR (pT B M N)) (z6 B d e g).symm)
    have xq:wb B M (fun i=>!(splitColorCastL (pT B M N) e i)) (nC _ lk.1)=
      wb B M (splitColorCastL (pT B M N) f) (fun t=>!(nC _ (q8 r).1 t)):=by
     erw[I,o]
     exact hGL1.symm.trans ((cG (splitColorCastL (pT B M N)) (zr B d e g).symm).trans hGL2)
    have xp:wb B N (fun j=>!(splitColorCastR (pT B M N) e j)) (nC _ lj.1)=
      wb B N (splitColorCastR (pT B M N) f) (fun t=>!(nC _ (q9 r).1 t)):=by
     erw[E,l]
     exact hGR1.symm.trans ((cG (splitColorCastR (pT B M N)) (zr B d e g).symm).trans hGR2)
    have x7:splitColorCastL (pT B M N) e=
      wb B M (splitColorCastL (pT B M N) f) (nC _ (q8 r).1):=by
     rw[o];exact (cG (splitColorCastL (pT B M N)) (z7 B d e g).symm).trans hHL
    have x6:splitColorCastR (pT B M N) e=
      wb B N (splitColorCastR (pT B M N) f) (nC _ (q9 r).1):=by
     rw[l];exact (cG (splitColorCastR (pT B M N)) (z7 B d e g).symm).trans hHR
    have L:splitColorCastL (pT B M N) f=yi B M (splitColorCastL (pT B M N) e) (nC _ lk.1):=by
     have h1:(fun i=>!(splitColorCastL (pT B M N) f i))=
       fun i=>!(yi B M (splitColorCastL (pT B M N) e) (nC _ lk.1) i):=
      x9.symm.trans (z6 B M _ _).symm
     funext i;have hi:(!(splitColorCastL (pT B M N) f i))=(!(yi B M (splitColorCastL (pT B M N) e) (nC _ lk.1) i)):=cF h1 i
     cases ha : splitColorCastL (pT B M N) f i <;> cases hb : yi B M (splitColorCastL (pT B M N) e) (nC _ lk.1) i <;> rw[ha,hb] at hi <;> first | rfl | cases hi
    have K:splitColorCastR (pT B M N) f=yi B N (splitColorCastR (pT B M N) e) (nC _ lj.1):=by
     have h1:(fun j=>!(splitColorCastR (pT B M N) f j))=
       fun j=>!(yi B N (splitColorCastR (pT B M N) e) (nC _ lj.1) j):=
      x8.symm.trans (z6 B N _ _).symm
     funext j;have xn:(!(splitColorCastR (pT B M N) f j))=(!(yi B N (splitColorCastR (pT B M N) e) (nC _ lj.1) j)):=cF h1 j
     cases ha : splitColorCastR (pT B M N) f j <;> cases hb : yi B N (splitColorCastR (pT B M N) e) (nC _ lj.1) j <;> rw[ha,hb] at xn <;> first | rfl | cases xn
    have lv:nC _ (q8 r).1=fun t=>vj B M (splitColorCastL (pT B M N) e) (nC _ lk.1)
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B M) L))⟩:=by
     funext t;have h2:nC _ (q8 r).1 t=
       splitColorCastL (pT B M N) e (B.restrictInc M (splitColorCastL (pT B M N) f) t):=by
      rw[x7];exact ((zk B M _ _ _ (B.restrictInc_mem M _ t)).trans (cG (nC _ (q8 r).1) (B.restrictPre_inc M _ t))).symm
     rw[h2];dsimp only[vj];have J:∀(P1 P2:Fin (B.pi0Obj M)->Bool) (h:P1=P2)
       (u1:Fin (B.pi0Obj (rO B M P1))) (u2:Fin (B.pi0Obj (rO B M P2))),
       u1.1=u2.1->B.restrictInc M P1 u1=B.restrictInc M P2 u2:=by
      intro P1 P2 h;subst h;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
     exact cG (splitColorCastL (pT B M N) e) (J _ _ L t _ rfl)
    have lu:nC _ (q9 r).1=fun t=>vj B N (splitColorCastR (pT B M N) e) (nC _ lj.1)
      ⟨t.1,lE t.2 (cG B.pi0Obj (cG (rO B N) K))⟩:=by
     funext t;have h2:nC _ (q9 r).1 t=
       splitColorCastR (pT B M N) e (B.restrictInc N (splitColorCastR (pT B M N) f) t):=by
      rw[x6];exact ((zk B N _ _ _ (B.restrictInc_mem N _ t)).trans (cG (nC _ (q9 r).1) (B.restrictPre_inc N _ t))).symm
     rw[h2];dsimp only[vj];have J:∀(P1 P2:Fin (B.pi0Obj N)->Bool) (h:P1=P2)
       (u1:Fin (B.pi0Obj (rO B N P1))) (u2:Fin (B.pi0Obj (rO B N P2))),
       u1.1=u2.1->B.restrictInc N P1 u1=B.restrictInc N P2 u2:=by
      intro P1 P2 h;subst h;intro u1 u2 hu;have:u1=u2:=fZ hu;subst this;rfl
     exact cG (splitColorCastR (pT B M N) e) (J _ _ K t _ rfl)
    erw[um B C F G H M _ _ hn aL1 (Q.trans y) (S.trans D) lk (q8 r) L lv x9 xq x7,
     um B C F G H N _ _ hm aR1 (P.trans w) (R.trans z) lj (q9 r) K lu x8 xp x6]
    have lr:∀ {xd xc xb hh hf xf xe xv xu:C.Obj}
      (lz:C.Hom xc xv) (ly:C.Hom xb xu) (lm:C.Hom hh xc) (ll:C.Hom hf xb)
      (hd:C.Hom xf hh) (hc:C.Hom xe hf)
      (A:C.Hom xd (cO C hh hf)) (B:C.Hom xd (cO C xf xe)),
      A=C.comp (C.tensorHom hd hc) B ->
      C.comp (C.tensorHom (C.comp lz lm) (C.comp ly ll)) A=
       C.comp (C.tensorHom (C.comp (C.comp lz lm) hd) (C.comp (C.comp ly ll) hc)) B:=by
     intro xd xc xb hh hf xf xe xv xu lz ly lm ll hd hc A B hAB;rw[hAB,tC C (C.comp lz lm) hd (C.comp ly ll) hc,cA C]
    apply lr
    erw[j8 B C F G H]
    simp only[←F.map_comp,←G.map_comp];refine kh B C F G H _ _ _ _ ?_ _ _ _ _ ?_ _ _ _ _ ?_
    ·exact pm B M N e _ _ (z6 B d e g).symm
      _ _ (fE fun t=>cG (!·) (cF I.symm t))
      _ _ (fE fun t=>cG (!·) (cF E.symm t))
      hFL hFR x9 x8 (rC B d (fun i=>!(e i)) (fun t=>!(g t))) _
      (vy B _ _ _ _ _ _ hF_mor)
    ·have lx:=pf B M N e f _ _ (zr B d e g).symm
      _ _ I.symm _ _ E.symm
      _ _ (fE fun t=>cG (!·) (cF o.symm t))
      _ _ (fE fun t=>cG (!·) (cF l.symm t))
      _ _ (fE fun t=>cG (!·) (cF V.symm t))
      hGL1 hGR1 hGL2 hGR2 xq xp
      (rC B d (fun i=>!(e i)) g)
      (rC B d f (fun t=>!(O t))) _ _
      (vy B _ _ _ _ _ _ hG_mor1)
      (vy B _ _ _ _ _ _ hG_mor2)
     exact lx.trans (jo B M N e f g (fun t=>!(nC _ (q8 r).1 t)) (fun t=>!(nC _ (q9 r).1 t)) (fun t=>!(O t)) (fun t=>!(nC _ b1.1 t)) (fE fun t=>cG (!·) (cF V.symm t)) (fun c=>!(hk c)) (fun c=>!(nC _ b1.1 ⟨c.1,(bF B M N f) ▸ c.2⟩)) (fE fun c=>cG (!·) (cF v.symm _)) (zr B d e g).symm (by rw[V];exact (zr B d e g).symm) (fE fun i=>cG (!·) (X i)) (fE fun i=>cG (!·) (cG (nC _ b1.1) (fZ (by simp[sZ B])))) (fE fun t=>cG (!·) (cF o.symm t)) (fE fun t=>cG (!·) (cF l.symm t)) (fE fun t=>cG (!·) (cF ((qd B _ _ r).symm.trans (cG (splitColorCastL (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)))).symm t)) (fE fun t=>cG (!·) (cF ((qe B _ _ r).symm.trans (cG (splitColorCastR (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)))).symm t)))
    ·have lw:=pi B M N f _ _ (z7 B d e g).symm
      _ _ o.symm _ _ l.symm _ _ V.symm
      hHL hHR x7 x6 (rC B d f O) _
      (vy B _ _ _ _ _ _ hH_mor)
     exact lw.trans (jt B M N e f (nC _ (q8 r).1) (nC _ (q9 r).1) O (nC _ b1.1) V.symm hk (fun c=>nC _ b1.1 ⟨c.1,(bF B M N f) ▸ c.2⟩) (fE fun c=>cF v.symm _) (z7 B d e g).symm ((z7 B d e g).symm.trans (cG (wb B d f) V.symm)) (fE fun i=>X i) (fE fun i=>cG (nC _ b1.1) (fZ (by simp[sZ B]))) o.symm l.symm ((qd B _ _ r).symm.trans (cG (splitColorCastL (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)))).symm ((qe B _ _ r).symm.trans (cG (splitColorCastR (pT B _ _)) ((cG (fun x:Fin _=>nC _ x.1) ((qa B _ _).right_inv xa)).trans (q0 _)))).symm)
   exact ls _ rfl _ rfl _ rfl _ rfl l5 l4 l3 l2
  exact T _ xh _ xg xs (qd B M N pa0) xr (qe B M N pa0)
   xm (qd B M N pk0) xl (qe B M N pk0) la (q0 _) j0 xy
 exact x3 a s hw lq k rfl j rfl hl l1
def pv (B:cD) (C:sA)
  (F G H:sF (bZ B) (cM C)):
  sI (z9 B C (z9 B C F G) H) (z9 B C F (z9 B C G H)):=
 wr (z9 B C (z9 B C F G) H) (z9 B C F (z9 B C G H))
  (ke B C F G H)
  (fun W=>(pt B C F G H W).symm)
  (po B C F G H)
  (fun M N=>jy B C F G H M N)
def jx (B:cD) (C:sA)
  (M:B.Obj) (a:B.pi0Obj M=1):
  kI (cS C) ((qu B C).obj M) C.zeroObj:=
 qj (cS C) (by dsimp only[qu,qy];rw[a])
def y1 (B:cD) (C:sA)
  (M:B.Obj) (t:B.pi0Obj M=1)
  (F G:sF (bZ B) (cM C)):
  kI (cS C) ((z9 B C F G).obj M) (C.dirSum (F.obj M) (G.obj M)):=by
 have h2:2^B.pi0Obj M=2:=by rw[t]
 let b:Fin (2^B.pi0Obj M):=⟨0,by rw[h2];omega⟩
 let a:Fin (2^B.pi0Obj M):=⟨1,by rw[h2];omega⟩
 have h:nC (B.pi0Obj M) b.1=(fun _=>false):=by funext i;dsimp only[nC,natToColor,b];simp
 have f:(fun i=>!(nC (B.pi0Obj M) b.1 i))=(fun _=>true):=by rw[h];rfl
 have g:nC (B.pi0Obj M) a.1=(fun _=>true):=by
  funext i;have hi:i.1=0:=by have:=i.2;omega
  dsimp only[nC,natToColor,a];rw[hi];rfl
 have d:(fun i=>!(nC (B.pi0Obj M) a.1 i))=(fun _=>false):=by rw[g];rfl
 let o:kI (cS C) (qo B C F G M b) (F.obj M):=
  q2
   (qj (cS C) (cY (cO C) (cG F.obj (cG (rO B M) f)) (cG G.obj (cG (rO B M) h))))
   (q2 (qg (cM C) (zn F (rZ B M)) (q2 (zn G (B.restrictFalseIso M)) (ql (uS G)))) (rN C (F.obj M)))
 let l:kI (cS C) (qo B C F G M a) (G.obj M):=
  q2
   (qj (cS C) (cY (cO C) (cG F.obj (cG (rO B M) d)) (cG G.obj (cG (rO B M) g))))
   (q2 (qg (cM C) (q2 (zn F (B.restrictFalseIso M)) (ql (uS F))) (zn G (rZ B M))) (lU C (G.obj M)))
 let e:zt (2^B.pi0Obj M) 2:=
  { toFun:=fun k=>⟨k.1,lE k.2 h2⟩
    invFun:=fun j=>⟨j.1,lE j.2 h2.symm⟩
    left_inv:=fun _=>fZ rfl
    right_inv:=fun _=>fZ rfl }
 have c:∀ k:Fin (2^B.pi0Obj M),
   kI (cS C) (qo B C F G M k) (twoVec (F.obj M) (G.obj M) (e.toFun k)):=by
  intro k;have hk2:k.1<2:=lE k.2 h2
  match hkv : k.1 with
  |0 =>
   have q:k=b:=fZ hkv;have s:e.toFun k=⟨0,by omega⟩:=fZ hkv;exact q2 (qj (cS C) (cG (qo B C F G M) q))
    (q2 o (qj (cS C) (cG (twoVec (F.obj M) (G.obj M)) s.symm)))
  |1 =>
   have p:k=a:=fZ hkv;have r:e.toFun k=⟨1,by omega⟩:=fZ hkv;exact q2 (qj (cS C) (cG (qo B C F G M) p))
    (q2 l (qj (cS C) (cG (twoVec (F.obj M) (G.obj M)) r.symm)))
  |_+2=>omega
 exact ac C e (qo B C F G M) (twoVec (F.obj M) (G.obj M)) c
theorem vq {B C:SymMonCat} {F G:sF B C}
  (a:SymMonNat F G):C.comp (uS G).inv (a.app B.unitObj)=(uS F).inv:=by
 apply q6 (uS G);rw[←C.comp_assoc,(uS G).inv_hom,C.id_comp];apply qi (uS F);rw[C.comp_assoc,a.app_unit,(uS F).hom_inv,C.comp_id]
theorem j4 (B:cD) (C:sA)
  (M:B.Obj) (o:B.pi0Obj M=1)
  {b d a c:sF (bZ B) (cM C)}
  (f:SymMonNat b d) (e:SymMonNat a c):
  C.comp (y1 B C M o d c).hom ((px B C f e).app M)=
   C.comp
    (C.addHom (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩) (C.comp (f.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩))) (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩) (C.comp (e.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩))))
    (y1 B C M o b a).hom:=by
 have h2:2^B.pi0Obj M=2:=by rw[o]
 dsimp only[z9,w0];apply kk C;intro k;have g:C.comp ((px B C f e).app M) (C.inj (qo B C b a M) k)=
   C.comp (C.inj (qo B C d c M) k)
    (C.tensorHom (f.app (rO B M (fun i=>!(nC (B.pi0Obj M) k.1 i)))) (e.app (rO B M (nC (B.pi0Obj M) k.1)))):=by
  dsimp only[px,z9,w0];rw[qf];rw[qq C k]
  ·rw[cA C,cA C,pE C,cI C]
  ·intro j hj;rw[cA C,cA C,pN C _ j k hj,cZ C,cZ C]
 refine (cA C _ _ _).trans ((cG (C.comp (y1 B C M o d c).hom) g).trans ?_);dsimp only[y1,z9,w0];rw[←cA C]
 erw[w5]
 have w:C.comp (C.comp
    (C.addHom
     (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩)
      (C.comp (f.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩)))
     (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩)
      (C.comp (e.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩))))
    (y1 B C M o b a).hom) (C.inj (qo B C b a M) k)=
   C.comp
    (C.addHom (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩) (C.comp (f.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩))) (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩) (C.comp (e.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩))))
    (C.comp (y1 B C M o b a).hom (C.inj (qo B C b a M) k)):=
  cA C _ _ _
 refine Eq.trans ?_ w.symm;dsimp only[y1]
 erw[w5]
 rw[C.add_comp];have hk2:k.1<2:=lE k.2 h2;have y:nC (B.pi0Obj M) 0=(fun _=>false):=by funext i;dsimp only[nC,natToColor];simp
 have x:nC (B.pi0Obj M) 1=(fun _=>true):=by
  funext i;have hi:i.1=0:=by have:=i.2;omega
  dsimp only[nC,natToColor];rw[hi];rfl
 match k with
 |⟨0,_⟩ =>
  dsimp only[];have v:∀ {X:C.Obj} (u:C.Hom X (twoVec (b.obj M) (a.obj M) ⟨0,by omega⟩)),
    C.comp (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩) (C.comp (f.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩)))
     (C.comp (C.inj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩) u)=
    C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩) (C.comp (f.app M) u):=by
   intro _ u;erw[cA C,cA C,←cA C (C.proj _ ⟨0,by omega⟩),pE C,iC C]
  have s:∀ {X:C.Obj} (u:C.Hom X (twoVec (b.obj M) (a.obj M) ⟨0,by omega⟩)),
    C.comp (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩) (C.comp (e.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩)))
     (C.comp (C.inj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩) u)=
    C.zeroHom _ _:=by
   intro _ u;erw[cA C,cA C,←cA C (C.proj _ ⟨1,by omega⟩),
    pN C _ ⟨1,by omega⟩ ⟨0,by omega⟩ (by intro h;cases h),zC C,cZ C,cZ C]
  erw[v,s,C.add_comm,C.zero_add]
  dsimp only[q2,qj,qg,zn,ql];simp only[cA C]
  erw[q1,iC C,q1,iC C,q1,cI C,q1,cI C,
   cA C (C.inj (twoVec (d.obj M) (c.obj M)) _)]
  apply cG (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩));have l:∀(P0 P0n:Fin (B.pi0Obj M)->Bool)
    (h0:P0=(fun _=>false)) (q:P0n=(fun _=>true)),
    C.comp
     (C.comp (rN C (d.obj M)).hom (C.comp (C.tensorHom (d.map (rZ B M).hom) (C.comp c.unitIso.inv (c.map (B.restrictFalseIso M).hom))) (homCast (C:=cS C) rfl (cY (cO C) (cG d.obj (cG (rO B M) q)) (cG c.obj (cG (rO B M) h0))) (C.id _))))
     (C.tensorHom (f.app (rO B M P0n)) (e.app (rO B M P0)))=
    C.comp (f.app M)
     (C.comp (rN C (b.obj M)).hom (C.comp (C.tensorHom (b.map (rZ B M).hom) (C.comp a.unitIso.inv (a.map (B.restrictFalseIso M).hom))) (homCast (C:=cS C) rfl (cY (cO C) (cG b.obj (cG (rO B M) q)) (cG a.obj (cG (rO B M) h0))) (C.id _)))):=by
   intro P0 P0n h0 q;subst h0;subst q
   rw[q1,q1,cI C,cI C,cA C,←tC C,
    f.naturality,cA C c.unitIso.inv,e.naturality,←cA C c.unitIso.inv,
    vq e,
    ←iC C (C.comp a.unitIso.inv (a.map (B.restrictFalseIso M).hom)),
    tC C (f.app M) (b.map (rZ B M).hom) (C.id (cU C)),
    ←cA C (rN C (d.obj M)).hom,rK C,cA C,iC C]
  exact l _ _ y (by rw[y];rfl)
 |⟨1,_⟩ =>
  dsimp only[];have t:∀ {X:C.Obj} (u:C.Hom X (twoVec (b.obj M) (a.obj M) ⟨1,by omega⟩)),
    C.comp (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨0,by omega⟩) (C.comp (f.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨0,by omega⟩)))
     (C.comp (C.inj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩) u)=
    C.zeroHom _ _:=by
   intro _ u;erw[cA C,cA C,←cA C (C.proj _ ⟨0,by omega⟩),
    pN C _ ⟨0,by omega⟩ ⟨1,by omega⟩ (by intro h;cases h),zC C,cZ C,cZ C]
  have r:∀ {X:C.Obj} (u:C.Hom X (twoVec (b.obj M) (a.obj M) ⟨1,by omega⟩)),
    C.comp (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩) (C.comp (e.app M) (C.proj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩)))
     (C.comp (C.inj (twoVec (b.obj M) (a.obj M)) ⟨1,by omega⟩) u)=
    C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩) (C.comp (e.app M) u):=by
   intro _ u;erw[cA C,cA C,←cA C (C.proj _ ⟨1,by omega⟩),pE C,iC C]
  erw[t,r,C.zero_add]
  dsimp only[q2,qj,qg,zn,ql];simp only[cA C]
  erw[q1,iC C,q1,iC C,q1,cI C,q1,cI C,
   cA C (C.inj (twoVec (d.obj M) (c.obj M)) _)]
  apply cG (C.comp (C.inj (twoVec (d.obj M) (c.obj M)) ⟨1,by omega⟩));have l:∀(P1 P1n:Fin (B.pi0Obj M)->Bool)
    (h1:P1=(fun _=>true)) (p:P1n=(fun _=>false)),
    C.comp
     (C.comp (lU C (c.obj M)).hom (C.comp (C.tensorHom (C.comp d.unitIso.inv (d.map (B.restrictFalseIso M).hom)) (c.map (rZ B M).hom)) (homCast (C:=cS C) rfl (cY (cO C) (cG d.obj (cG (rO B M) p)) (cG c.obj (cG (rO B M) h1))) (C.id _))))
     (C.tensorHom (f.app (rO B M P1n)) (e.app (rO B M P1)))=
    C.comp (e.app M)
     (C.comp (lU C (a.obj M)).hom (C.comp (C.tensorHom (C.comp b.unitIso.inv (b.map (B.restrictFalseIso M).hom)) (a.map (rZ B M).hom)) (homCast (C:=cS C) rfl (cY (cO C) (cG b.obj (cG (rO B M) p)) (cG a.obj (cG (rO B M) h1))) (C.id _)))):=by
   intro P1 P1n h1 p;subst h1;subst p
   rw[q1,q1,cI C,cI C,cA C,←tC C,
    e.naturality,cA C d.unitIso.inv,f.naturality,←cA C d.unitIso.inv,
    vq f,
    ←iC C (C.comp b.unitIso.inv (b.map (B.restrictFalseIso M).hom)),
    tC C (C.id (cU C)) _ (e.app M) (a.map (rZ B M).hom),
    ←cA C (lU C (c.obj M)).hom,lN C,cA C,iC C]
  exact l _ _ x (by rw[x];rfl)
 |⟨_+2,hk⟩=>omega
def a6:cD where
 Obj:=PUnit
 Hom _ _:=PUnit
 id _:=()
 comp _ _:=()
 id_comp _:=rfl
 comp_id _:=rfl
 comp_assoc _ _ _:=rfl
 tensorObj _ _:=()
 tensorHom _ _:=()
 unitObj:=()
 tensor_id _ _:=rfl
 tensor_comp _ _ _ _:=rfl
 assocIso _ _ _:=⟨(),(),rfl,rfl⟩
 assoc_nat _ _ _:=rfl
 leftUnitor _:=⟨(),(),rfl,rfl⟩
 leftUnitor_nat _:=rfl
 rightUnitor _:=⟨(),(),rfl,rfl⟩
 rightUnitor_nat _:=rfl
 braiding _ _:=⟨(),(),rfl,rfl⟩
 braiding_nat _ _:=rfl
 braiding_inv _ _:=rfl
 triangle _ _:=rfl
 pentagon _ _ _ _:=rfl
 hexagon _ _ _:=rfl
 pi0Obj _:=0
 pi0Obj_unit:=rfl
 pi0Obj_tensor _ _:=rfl
 pi0Mor _:=0
 srcMap _ i:=eQ i
 tgtMap _ j:=eQ j
 restrictObj _ _:=()
 restrictMor _ _:=()
 pi0Mor_id _:=rfl
 srcMap_id _ i:=eQ i
 tgtMap_id _ i:=eQ i
 restrictMor_id _ _:=rfl
 compInL _ _ i:=eQ i
 compInR _ _ i:=eQ i
 comp_gluing _ _ j:=eQ j
 srcMap_comp _ _ i:=eQ i
 tgtMap_comp _ _ k:=eQ k
 compGlueColor _ _ _ _ _ i:=eQ i
 compGlueColor_inL _ _ _ _ _ c:=eQ c
 compGlueColor_inR _ _ _ _ _ d:=eQ d
 compGlueColor_uniq _ _ _ _ _ _ _ _:=fE fun i=>eQ i
 restrictMor_comp _ _ _:=rfl
 pi0Mor_tensor _ _:=rfl
 srcMap_tensor_left _ _ i:=eQ i
 srcMap_tensor_right _ _ j:=eQ j
 tgtMap_tensor_left _ _ i:=eQ i
 tgtMap_tensor_right _ _ j:=eQ j
 restrictTensorIso _ _ _:=⟨(),(),rfl,rfl⟩
 restrictTensorIso_nat _ _ _:=rfl
 restrictUnitIso _:=⟨(),(),rfl,rfl⟩
 restrictFalseIso _:=⟨(),(),rfl,rfl⟩
 restrictFalseIso_nat _:=rfl
 restrictFalse_unit:=rfl
 restrictFalse_tensor _ _:=rfl
 restrictTrueIso _:=⟨(),(),rfl,rfl⟩
 restrictTrueIso_nat _:=rfl
 restrictTrue_unit:=rfl
 restrictTrue_tensor _ _:=rfl
 restrictSplitIso _ _:=⟨(),(),rfl,rfl⟩
 restrictSplitIso_nat _ _:=rfl
 restrictSplit_unit _:=rfl
 restrictSplit_tensor _ _ _:=rfl
 restrictInc _ _ k:=eQ k
 restrictPre _ _ i _:=eQ i
 restrictInc_mem _ _ k:=eQ k
 restrictInc_pre _ _ i _:=eQ i
 restrictPre_inc _ _ k:=eQ k
 restrictMorInc _ _ k:=eQ k
 restrictMorPre _ _ c _:=eQ c
 restrictMorInc_mem _ _ k:=eQ k
 restrictMorInc_pre _ _ c _:=eQ c
 restrictMorPre_inc _ _ k:=eQ k
 restrictMorInc_src _ _ k:=eQ k
 restrictMorInc_tgt _ _ k:=eQ k
 restrictCompIso _ _ _:=⟨(),(),rfl,rfl⟩
 restrictCompIso_nat _ _ _ _ _ _:=rfl
 pi0Mor_restrictUnit _:=rfl
 pi0Mor_restrictTensor _ _ _:=rfl
 srcMap_restrictTensor _ _ _ i:=eQ i
 restrictComp_unit _ _ _:=rfl
 restrictComp_tensor _ _ _ _ _ _ _ _ _ _:=⟨fE fun i=>eQ i,fE fun j=>eQ j,rfl⟩
 pi0Mor_assoc _ _ _:=rfl
 srcMap_assoc _ _ _ i:=eQ i
 pi0Mor_leftUnitor _:=rfl
 srcMap_leftUnitor _ i:=eQ i
 pi0Mor_rightUnitor _:=rfl
 srcMap_rightUnitor _ i:=eQ i
 pi0Mor_braiding _ _:=rfl
 srcMap_braiding _ _ i:=eQ i
 restrict_assoc _ _ _ _ _ _:=⟨fE fun i=>eQ i,fE fun i=>eQ i,fE fun i=>eQ i,rfl⟩
 restrict_leftUnitor _ _ _ _:=⟨fE fun i=>eQ i,rfl⟩
 restrict_rightUnitor _ _ _ _:=⟨fE fun i=>eQ i,rfl⟩
 restrict_braiding _ _ _ _ _:=⟨fE fun i=>eQ i,fE fun i=>eQ i,rfl⟩
def qw:∀ {n:Nat},(Fin n->Nat)->Nat
 |0,_=>0
 |_+1,f=>qw (fun i=>f i.castSucc)+f (Fin.last _)
theorem yq {n:Nat}:qw (n:=n) (fun _=>0)=0:=by
 induction n with
 |zero=>rfl
 |succ k ih=>exact cG (·+0) ih
theorem un {n:Nat} (f g:Fin n->Nat):
  qw (fun i=>f i+g i)=qw f+qw g:=by
 induction n with
 |zero=>rfl
 |succ k ih=>dsimp only[qw];rw[ih];omega
theorem uh {n:Nat} (c:Nat) (f:Fin n->Nat):
  qw (fun i=>c*f i)=c*qw f:=by
 induction n with
 |zero=>simp[qw]
 |succ k ih=>dsimp only[qw];rw[ih,Nat.mul_add]
theorem u9 {n:Nat} (f:Fin n->Nat) (c:Nat):
  qw (fun i=>f i*c)=qw f*c:=by
 induction n with
 |zero=>simp[qw]
 |succ k ih=>dsimp only[qw];rw[ih,Nat.add_mul]
theorem pc {m n:Nat} (f:Fin m->Fin n->Nat):
  qw (fun i=>qw (fun j=>f i j))=
   qw (fun j=>qw (fun i=>f i j)):=by
 induction m with
 |zero=>exact yq.symm
 |succ k ih=>dsimp only[qw];rw[ih,←un]
theorem wx {n:Nat} (k:Fin n) (f:Fin n->Nat)
  (h:∀ i,i≠k->f i=0):qw f=f k:=by
 induction n with
 |zero=>exact eQ k
 |succ m ih =>
  dsimp only[qw]
  by_cases hk:k.1=m
  ·have d:k=Fin.last m:=fZ hk
   subst d;have c:qw (fun i:Fin m=>f i.castSucc)=0:=by
    have e:(fun i:Fin m=>f i.castSucc)=(fun _=>0):=fE fun i=>h i.castSucc (fun he=>by have:=cG Fin.val he;simp at this;omega)
    rw[e];exact yq
   rw[c,Nat.zero_add]
  ·have b:k.1<m:=by omega
   have a:f (Fin.last m)=0:=h (Fin.last m) (fun he=>hk (cG Fin.val he).symm);rw[a,Nat.add_zero]
   exact ih ⟨k.1,b⟩ (fun i=>f i.castSucc) (fun i hi =>
    h i.castSucc (fun he=>hi (fZ (by have:=cG Fin.val he;exact this))))
theorem kd {a b:Nat} (c:a=b) (g:Fin a->Nat):
  qw g=qw (fun i:Fin b=>g ⟨i.1,lE i.2 c.symm⟩):=by
 subst c;rfl
theorem jp (a b:Nat) (g:Fin (a+b)->Nat):
  qw g=qw (fun i:Fin a=>g ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) +
   qw (fun j:Fin b=>g ⟨a+j.1,Nat.add_lt_add_left j.2 a⟩):=by
 induction b with
 |zero=>exact (Nat.add_zero _).symm
 |succ b' ihb =>dsimp only[qw];rw[←Nat.add_assoc];exact cG (·+g (Fin.last (a+b'))) (ihb (fun x=>g x.castSucc))
theorem p8 {m n:Nat} (f:Fin (m*n)->Nat):
  qw f=qw (fun i:Fin m=>qw (fun j:Fin n=>f (q5 i j))):=by
 induction m with
 |zero =>rw[kd (Nat.zero_mul n) f];rfl
 |succ k ih =>rw[kd (Nat.succ_mul k n) f,jp (k*n) n,ih];rfl
def wv {m n p:Nat} (g:Fin n->Fin p->Nat) (f:Fin m->Fin n->Nat):
  Fin m->Fin p->Nat:=
 fun i k=>qw (fun j=>f i j*g j k)
def vp (n:Nat):Fin n->Fin n->Nat:=fun i j=>if i=j then 1 else 0
def w9 {m n:Nat} (e:zt m n):Fin m->Fin n->Nat:=fun i j=>if e.toFun i=j then 1 else 0
theorem yz {m n p:Nat} (e:zt n p) (f:Fin m->Fin n->Nat):
  wv (w9 e) f=fun i k=>f i (e.invFun k):=by
 funext i k;dsimp only[wv,w9];rw[wx (e.invFun k)]
 ·rw[if_pos (e.right_inv k),Nat.mul_one]
 ·intro j hj;rw[if_neg (fun he=>hj (by rw[←e.left_inv j,he])),Nat.mul_zero]
theorem zd {m n p:Nat} (g:Fin n->Fin p->Nat) (e:zt m n):
  wv g (w9 e)=fun i k=>g (e.toFun i) k:=by
 funext i k;dsimp only[wv,w9];rw[wx (e.toFun i)]
 ·rw[if_pos rfl,Nat.one_mul]
 ·intro j hj;rw[if_neg (Ne.symm hj),Nat.zero_mul]
def vm {f d e c:Nat} (b:zt f d) (a:zt e c):
  zt (f*e) (d*c) where
 toFun x:=q5 (b.toFun (q8 x)) (a.toFun (q9 x))
 invFun y:=q5 (b.invFun (q8 y)) (a.invFun (q9 y))
 left_inv x:=by simp only[qc,qb,b.left_inv,a.left_inv,z2]
 right_inv y:=by simp only[qc,qb,b.right_inv,a.right_inv,z2]
theorem wh {m n p:Nat} (a:zt n p) (b:zt m n):
  wv (w9 a) (w9 b)=w9 (wp b a):=by
 rw[zd];rfl
theorem yw (n:Nat):vp n=w9 (uc n):=rfl
def ye {h d e c:Nat}
  (f:Fin h->Fin d->Nat) (g:Fin e->Fin c->Nat):
  Fin (h*e)->Fin (d*c)->Nat:=
 fun a b=>f (q8 a) (q8 b)*g (q9 a) (q9 b)
theorem ym {h f g e:Nat} (d:zt h f) (c:zt g e):
  ye (w9 d) (w9 c)=w9 (vm d c):=by
 funext a b;dsimp only[ye,w9,vm]
 by_cases h1:d.toFun (q8 a)=q8 b
 ·by_cases h2:c.toFun (q9 a)=q9 b
  ·rw[if_pos h1,if_pos h2,if_pos (by rw[←z2 b,←h1,←h2])]
  ·rw[if_pos h1,if_neg h2,if_neg (fun he=>h2 (by rw[←he,qb]))]
 ·rw[if_neg h1,Nat.zero_mul,if_neg (fun he=>h1 (by rw[←he,qc]))]
theorem pe {p f l o e k:Nat}
  (b:Fin f->Fin l->Nat) (h:Fin p->Fin f->Nat)
  (g:Fin e->Fin k->Nat) (d:Fin o->Fin e->Nat):
  ye (wv b h) (wv g d)=wv (ye b g) (ye h d):=by
 funext a c;dsimp only[ye,wv];rw[p8,←u9];congr 1;funext i;rw[←uh];congr 1;funext j;rw[qc,qb]
 rw[Nat.mul_assoc,←Nat.mul_assoc (b i (q8 c)),Nat.mul_comm (b i (q8 c)),
  Nat.mul_assoc (d (q9 a) j),←Nat.mul_assoc]
def zj {n:Nat} (X:Fin n->Nat):(k:Nat)->k≤n->Nat
 |0,_=>0
 |k+1,hk=>zj X k (Nat.le_of_succ_le hk)+X ⟨k,hk⟩
def w4 {n:Nat} (X:Fin n->Nat) (i:Fin n):Nat:=zj X i.1 (Nat.le_of_lt i.2)
theorem v6 {m:Nat} (X:Fin (m+1)->Nat) (k:Nat) (a:k≤m):
  zj X k (Nat.le_succ_of_le a)=zj (fun t:Fin m=>X t.castSucc) k a:=by
 induction k with
 |zero=>rfl
 |succ k' ih=>exact cG (·+X ⟨k',Nat.lt_succ_of_lt a⟩) (ih (Nat.le_of_succ_le a))
theorem u4 {n:Nat} (X:Fin n->Nat):
  zj X n (Nat.le_refl n)=qw X:=by
 induction n with
 |zero=>rfl
 |succ m ih =>dsimp only[zj,qw];rw[v6 X m (Nat.le_refl m),ih (fun t:Fin m=>X t.castSucc)];rfl
theorem p0 {n:Nat} (X:Fin n->Nat) (i:Fin n) (x:Fin (X i)):
  w4 X i+x.1<qw X:=by
 have c:∀(a b:Nat) (e:a≤b) (d:b≤n),
   zj X a (Nat.le_trans e d)≤zj X b d:=by
  intro a b e d
  induction b with
  |zero =>
   have:a=0:=by omega
   subst this;exact Nat.le_refl _
  |succ b' ih =>
   by_cases hab:a=b'+1
   ·subst hab;exact Nat.le_refl _
   ·exact Nat.le_trans (ih (by omega) (Nat.le_of_succ_le d)) (Nat.le_add_right _ _)
 have h1:zj X (i.1+1) i.2≤zj X n (Nat.le_refl n):=c (i.1+1) n i.2 (Nat.le_refl n)
 rw[u4] at h1;dsimp only[w4];dsimp only[zj] at h1;have f:X ⟨i.1,i.2⟩=X i:=rfl;rw[f] at h1;have hx:=x.2;omega
theorem vs {n:Nat} (X:Fin n->Nat) {i j:Fin n} (f:i≠j)
  (x:Fin (X i)) (y:Fin (X j)):w4 X i+x.1≠w4 X j+y.1:=by
 have c:∀(a b:Nat) (e:a≤b) (d:b≤n),
   zj X a (Nat.le_trans e d)≤zj X b d:=by
  intro a b e d
  induction b with
  |zero =>
   have:a=0:=by omega
   subst this;exact Nat.le_refl _
  |succ b' ih =>
   by_cases hab:a=b'+1
   ·subst hab;exact Nat.le_refl _
   ·exact Nat.le_trans (ih (by omega) (Nat.le_of_succ_le d)) (Nat.le_add_right _ _)
 by_cases hlt:i.1<j.1
 ·have h1:=c (i.1+1) j.1 hlt (Nat.le_of_lt j.2);dsimp only[w4];dsimp only[zj] at h1;have l:X ⟨i.1,i.2⟩=X i:=rfl;rw[l] at h1
  have:=x.2;omega
 ·have g:j.1<i.1:=by have:i.1≠j.1:=fun h=>f (fZ h);omega
  have h1:=c (j.1+1) i.1 g (Nat.le_of_lt i.2);dsimp only[w4];dsimp only[zj] at h1;have k:X ⟨j.1,j.2⟩=X j:=rfl;rw[k] at h1
  have:=y.2;omega
theorem j2 {n:Nat} (X:Fin n->Nat) (a:Fin (qw X)):
  ∃ (i:Fin n) (x:Fin (X i)),w4 X i+x.1=a.1:=by
 induction n with
 |zero=>exact eQ a
 |succ m ih =>
  by_cases hlt:a.1<qw (fun t:Fin m=>X t.castSucc)
  ·obtain ⟨i,x,hx⟩:=ih (fun t:Fin m=>X t.castSucc) ⟨a.1,hlt⟩
   refine ⟨i.castSucc,x,?_⟩;change zj X i.1 (Nat.le_succ_of_le (Nat.le_of_lt i.2))+x.1=a.1;rw[v6 X i.1 (Nat.le_of_lt i.2)];exact hx
  ·refine ⟨Fin.last m,⟨a.1 - qw (fun t:Fin m=>X t.castSucc),by have:=a.2;dsimp only[qw] at this;omega⟩,?_⟩;dsimp only[w4,Fin.last];rw[v6 X m (Nat.le_refl m),u4];omega
def yb (a b c:Nat):zt ((a*b)*c) (a*(b*c)) where
 toFun x:=q5 (q8 (q8 x)) (q5 (q9 (q8 x)) (q9 x))
 invFun y:=q5 (q5 (q8 y) (q8 (q9 y))) (q9 (q9 y))
 left_inv x:=by simp only[qc,qb,z2]
 right_inv y:=by simp only[qc,qb,z2]
def yc (a:Nat):zt (1*a) a where
 toFun x:=q9 x
 invFun y:=q5 ⟨0,by omega⟩ y
 left_inv x:=by
  have h0:q8 x=⟨0,by omega⟩:=fZ (by have:=(q8 x).2;omega);rw[←h0];exact z2 x
 right_inv y:=qb ⟨0,by omega⟩ y
def y3 (a:Nat):zt (a*1) a where
 toFun x:=q8 x
 invFun y:=q5 y ⟨0,by omega⟩
 left_inv x:=by
  have h0:q9 x=⟨0,by omega⟩:=fZ (by have:=(q9 x).2;omega);rw[←h0];exact z2 x
 right_inv y:=qc y ⟨0,by omega⟩
def yt (a b:Nat):zt (a*b) (b*a) where
 toFun x:=q5 (q9 x) (q8 x)
 invFun y:=q5 (q9 y) (q8 y)
 left_inv x:=by simp only[qc,qb,z2]
 right_inv y:=by simp only[qc,qb,z2]
def ki:sA where
 Obj:=Nat
 Hom m n:=Fin m->Fin n->Nat
 id:=vp
 comp:=wv
 id_comp f:=by
  funext i k;dsimp only[wv,vp];rw[wx k]
  ·simp
  ·intro j hj;rw[if_neg hj,Nat.mul_zero]
 comp_id f:=by
  funext i k;dsimp only[wv,vp];rw[wx i]
  ·simp
  ·intro j hj;rw[if_neg (Ne.symm hj),Nat.zero_mul]
 comp_assoc h g f:=by
  funext i l;dsimp only[wv];have h1:∀ j,f i j*qw (fun k=>g j k*h k l)=qw (fun k=>(f i j*g j k)*h k l):=by intro j;rw[←uh];congr 1;funext k;exact (Nat.mul_assoc _ _ _).symm
  have h2:∀ k,qw (fun j=>f i j*g j k)*h k l=qw (fun j=>(f i j*g j k)*h k l):=by intro k;rw[←u9]
  have s:(fun j=>f i j*qw (fun k=>g j k*h k l))=(fun j=>qw (fun k=>(f i j*g j k)*h k l)):=funext h1;have r:(fun k=>qw (fun j=>f i j*g j k)*h k l)=(fun k=>qw (fun j=>(f i j*g j k)*h k l)):=funext h2;rw[s,r];exact pc _
 tensorObj m n:=m*n
 tensorHom:=ye
 unitObj:=1
 tensor_id m n:=by
  funext a b;dsimp only[ye,vp]
  by_cases hab:a=b
  ·subst hab;simp
  ·have q:q8 a≠q8 b ∨ q9 a≠q9 b:=by
    by_cases h1:q8 a=q8 b
    ·right;intro h2;apply hab
     rw[←z2 a,←z2 b,h1,h2]
    ·left;exact h1
   rw[if_neg hab]
   cases q with
   |inl h1=>rw[if_neg h1,Nat.zero_mul]
   |inr h2=>rw[if_neg h2,Nat.mul_zero]
 tensor_comp:=pe
 assocIso a b c:=
  { hom:=w9 (yb a b c)
    inv:=w9 (wk (yb a b c))
    hom_inv:=by dsimp only[];rw[zd];funext i j;dsimp only[w9,wk,vp];simp only[(yb a b c).left_inv]
    inv_hom:=by
      dsimp only[];rw[zd];funext i j
      dsimp only[w9,wk,vp];simp only[(yb a b c).right_inv] }
 assoc_nat v u t:=by rw[yz,zd];funext a b;dsimp only[ye,yb];simp only[qc,qb,Nat.mul_assoc]
 leftUnitor a:=
  { hom:=w9 (yc a)
    inv:=w9 (wk (yc a))
    hom_inv:=by dsimp only[];rw[zd];funext i j;dsimp only[w9,wk,vp];simp only[(yc a).left_inv]
    inv_hom:=by
      dsimp only[];rw[zd];funext i j
      dsimp only[w9,wk,vp];simp only[(yc a).right_inv] }
 leftUnitor_nat f:=by rw[yz,zd];funext a b;dsimp only[ye,vp,yc];have h0:q8 a=⟨0,by omega⟩:=fZ (by have:=(q8 a).2;omega);rw[qc,qb,h0,if_pos rfl,Nat.one_mul]
 rightUnitor a:=
  { hom:=w9 (y3 a)
    inv:=w9 (wk (y3 a))
    hom_inv:=by dsimp only[];rw[zd];funext i j;dsimp only[w9,wk,vp];simp only[(y3 a).left_inv]
    inv_hom:=by
      dsimp only[];rw[zd];funext i j
      dsimp only[w9,wk,vp];simp only[(y3 a).right_inv] }
 rightUnitor_nat f:=by rw[yz,zd];funext a b;dsimp only[ye,vp,y3];have h0:q9 a=⟨0,by omega⟩:=fZ (by have:=(q9 a).2;omega);rw[qc,qb,h0,if_pos rfl,Nat.mul_one]
 braiding a b:=
  { hom:=w9 (yt a b)
    inv:=w9 (wk (yt a b))
    hom_inv:=by dsimp only[];rw[zd];funext i j;dsimp only[w9,wk,vp];simp only[(yt a b).left_inv]
    inv_hom:=by
      dsimp only[];rw[zd];funext i j
      dsimp only[w9,wk,vp];simp only[(yt a b).right_inv] }
 braiding_nat f g:=by rw[yz,zd];funext a b;dsimp only[ye,yt];simp only[qc,qb,Nat.mul_comm]
 braiding_inv a b:=by rw[zd];funext i j;dsimp only[w9,yt,vp];simp only[qc,qb,z2]
 triangle a b:=by dsimp only[];rw[yw,yw,ym,ym,wh];funext x y;dsimp only[w9,wp,vm,uc,yb,yc,y3];simp only[qc,qb]
 pentagon w x y z:=by
  dsimp only[]
  rw[yw,yw,ym,ym,
   wh,wh,wh]
  funext a b;dsimp only[w9,wp,vm,uc,yb];simp only[qc,qb]
 hexagon x y z:=by
  dsimp only[]
  rw[yw,yw,ym,ym,
   wh,wh,wh,wh]
  funext a b;dsimp only[w9,wp,vm,uc,yb,yt];simp only[qc,qb]
 zeroHom _ _ _ _:=0
 addHom f g i j:=f i j+g i j
 add_assoc _ _ _:=fE fun _=>fE fun _=>Nat.add_assoc _ _ _
 zero_add _:=fE fun _=>fE fun _=>Nat.zero_add _
 add_comm _ _:=fE fun _=>fE fun _=>Nat.add_comm _ _
 comp_zero g:=fE fun i=>fE fun k=>by
  dsimp only[wv];rw[show (fun j=>0*g j k)=(fun _=>0) from fE fun _=>Nat.zero_mul _];exact yq
 zero_comp f:=fE fun i=>fE fun k=>by
  dsimp only[wv];rw[show (fun j=>f i j*0)=(fun _=>0) from fE fun _=>Nat.mul_zero _];exact yq
 comp_add h f g:=fE fun i=>fE fun k=>by
  dsimp only[wv];rw[show (fun j=>(f i j+g i j)*h j k)=(fun j=>f i j*h j k+g i j*h j k) from fE fun _=>Nat.add_mul _ _ _];exact un _ _
 add_comp o e f:=fE fun i=>fE fun k=>by
  dsimp only[wv];rw[show (fun j=>f i j*(o j k+e j k))=(fun j=>f i j*o j k+f i j*e j k) from fE fun _=>Nat.mul_add _ _ _];exact un _ _
 tensor_zero_left _:=fE fun _=>fE fun _=>Nat.zero_mul _
 tensor_zero_right _:=fE fun _=>fE fun _=>Nat.mul_zero _
 tensor_add_left _ _ _:=fE fun _=>fE fun _=>Nat.add_mul _ _ _
 tensor_add_right _ _ _:=fE fun _=>fE fun _=>Nat.mul_add _ _ _
 biproduct _ X:=qw X
 inj X i x a:=if w4 X i+x.1=a.1 then 1 else 0
 proj X i a x:=if w4 X i+x.1=a.1 then 1 else 0
 proj_inj_eq X i:=by
  funext x y;dsimp only[wv,vp]
  let a:Fin (qw X):=⟨w4 X i+x.1,p0 X i x⟩
  rw[wx a]
  ·dsimp only[a];rw[if_pos rfl,Nat.one_mul]
   by_cases hxy:x=y
   ·subst hxy;rw[if_pos rfl,if_pos rfl]
   ·rw[if_neg (fun he=>hxy (fZ (Nat.add_left_cancel he).symm)),if_neg hxy]
  ·intro b hb;rw[if_neg (fun he=>hb (fZ he.symm)),Nat.zero_mul]
 proj_inj_ne X i j hij:=by
  funext x y;dsimp only[wv];have p:∀(a:Fin (qw X)),
    (if w4 X j+x.1=a.1 then 1 else 0)*(if w4 X i+y.1=a.1 then 1 else 0)=0:=by
   intro a
   by_cases h1:w4 X j+x.1=a.1
   ·rw[if_pos h1,Nat.one_mul,if_neg (fun h2=>vs X hij y x (h2.trans h1.symm))]
   ·rw[if_neg h1,Nat.zero_mul]
  rw[funext p];exact yq
 sum_inj_proj X:=by
  funext a b;have d:∀(m:Nat) (F:Fin m->Fin (qw X)->Fin (qw X)->Nat),
    monFinSum (fun _ _=>0) (fun f g x y=>f x y+g x y) F a b=qw (fun i=>F i a b):=by
   intro m
   induction m with
   |zero=>intro _;rfl
   |succ k ih=>intro F;dsimp only[monFinSum,qw];rw[ih]
  rw[d]
  obtain ⟨i0,x0,hx0⟩:=j2 X a
  rw[wx i0]
  ·dsimp only[wv,vp];rw[wx x0]
   ·rw[if_pos hx0,Nat.one_mul]
    by_cases hab:a=b
    ·subst hab;rw[if_pos hx0,if_pos rfl]
    ·rw[if_neg (fun he=>hab (fZ (hx0.symm.trans he))),if_neg hab]
   ·intro y hy;rw[if_neg (fun he=>hy (fZ (Nat.add_left_cancel (he.trans hx0.symm)))),Nat.zero_mul]
  ·intro i hi
   dsimp only[wv];have p:∀(y:Fin (X i)),
     (if w4 X i+y.1=a.1 then 1 else 0)*(if w4 X i+y.1=b.1 then 1 else 0)=0:=by
    intro y;rw[if_neg (fun h1=>vs X hi y x0 (h1.trans hx0.symm)),Nat.zero_mul]
   rw[funext p];exact yq
theorem uu:
  ∀(R:RigStructOnTQFT a6 ki),
   kI ki.toSmallCat (R.zeroTQFT.obj a6.unitObj) ki.zeroObj->False:=by
 intro R e;have a:kI ki.toSmallCat ki.unitObj ki.zeroObj:=q2 R.zeroTQFT.unitIso e;have h:=cF (cF a.hom_inv ⟨0,Nat.zero_lt_one⟩) ⟨0,Nat.zero_lt_one⟩;dsimp only[ki,wv,vp,qw] at h;exact Nat.zero_ne_one h
def a4 (B:cD) (C:sA):RigStructOnTQFT B C where
 zeroTQFT:=qu B C
 addTQFT:=z9 B C
 addTQFT_map:=fun b a=>px B C b a
 oneTQFT:=uz B C
 mulTQFT:=qk B C
 mulTQFT_map:=fun b a=>pp b a
 addTQFT_obj_iso:=fun _ _ _=>zg C.toSmallCat _
 mulTQFT_obj_iso:=fun _ _ _=>zg C.toSmallCat _
 oneTQFT_obj_iso:=fun _=>zg C.toSmallCat _
 add_assoc:=pv B C
 add_left_unit:=k6 B C
 add_right_unit:=jk B C
 add_comm:=jn B C
 mul_assoc:=pu B C
 mul_left_unit:=k9 B C
 mul_right_unit:=jh B C
 mul_comm:=vh B C
 distrib_left:=k8 B C
 distrib_right:=jl B C
 absorb_left:=kf B C
 absorb_right:=p2 B C
 ev_connected_zero:=jx B C
 ev_connected_add:=y1 B C
 ev_connected_add_nat:=fun M hM {_ _ _ _} b a=>j4 B C M hM b a
 ev_mul_nat:=fun _ {_ _ _ _} _ _=>(C.id_comp _).trans (C.comp_id _).symm
end MO298419Proof
theorem OMA.solution : type_of% @OMA.S_mo_298419.main :=
  ⟨fun B C => ⟨MO298419Proof.a4 B C⟩,
    ⟨MO298419Proof.a6, MO298419Proof.ki, MO298419Proof.uu⟩⟩
