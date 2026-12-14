import OMAReductions.R_opg_universal_steiner_triple_systems_R1
import Mathlib
abbrev ZA:=Finset
abbrev ZB:=Fintype
abbrev ZC:=DecidableEq
abbrev SG:=SimpleGraph
abbrev ZE:=@Subtype.ext
abbrev ZF:=@Subtype.val_injective
abbrev ZG:=@congrArg
abbrev ZI:=@Or.inl
abbrev ZJ:=@Or.inr
abbrev ZK:=@absurd
noncomputable abbrev ZL:=@Classical.choose
abbrev ZM:=@Classical.choose_spec
abbrev ZN:=@Function.Injective
abbrev ZO:=@Relation.ReflTransGen.single
abbrev ZP:=@Relation.ReflTransGen.refl
abbrev ZR:=@SimpleGraph.Adj.reachable
abbrev Z0:=@Finset.mem_filter
abbrev Z1:=@Finset.mem_univ
abbrev Z2:=@Finset.mem_image
abbrev Z3:=@Finset.mem_singleton
abbrev Z4:=@Finset.mem_insert
abbrev Z5:=@Finset.mem_erase
abbrev Z6:=@Finset.mem_inter
abbrev Z7:=@Finset.mem_union
abbrev Z8:=@Finset.mem_sdiff
abbrev Z9:=@Finset.mem_compl
abbrev Za:=@Finset.mem_range
abbrev Zb:=@Finset.card_insert_of_notMem
abbrev Zc:=@Finset.card_image_of_injective
abbrev Zd:=@Finset.card_singleton
abbrev Ze:=@Finset.card_le_card
abbrev Zf:=@Finset.card_univ
abbrev Zg:=@Finset.card_empty
abbrev Zh:=@Finset.card_erase_of_mem
abbrev Zi:=@Finset.card_eq_one
abbrev Zj:=@Finset.card_eq_two
abbrev Zk:=@Finset.card_pos
abbrev Zl:=@Finset.disjoint_left
abbrev Zm:=@Finset.disjoint_right
abbrev Zn:=@Finset.notMem_empty
abbrev Zo:=@Finset.mem_singleton_self
abbrev Zp:=@Finset.card_union_of_disjoint
abbrev Zq:=@Finset.eq_of_subset_of_card_le
abbrev Zr:=@Finset.eq_univ_of_card
abbrev Zs:=@Finset.card_pair
abbrev Zt:=@Sym2.eq_iff
abbrev Zu:=@Sym2.eq_swap
abbrev Zv:=@Sym2.mem_iff
abbrev Zw:=@Nat.mod_eq_of_lt
abbrev Zx:=@if_pos
abbrev Zy:=@if_neg
abbrev Zz:=@List.mem_cons
abbrev Q0:=@Finset.mem_insert_self
abbrev Q1:=@Finset.mem_insert_of_mem
abbrev Q2:=@Finset.erase_insert
abbrev Q3:=@Finset.card_filter
abbrev Q4:=@Finset.nonempty_iff_ne_empty
abbrev Q5:=@List.not_mem_nil
abbrev Q6:=@Finset.card_le_univ
abbrev Q7:=@Finset.mem_biUnion
abbrev Qb:=@Finset.univ_inter
abbrev Qc:=@Finset.filter_subset
abbrev Qd:=@Finset.erase_subset
abbrev Qe:=@Finset.subset_univ
abbrev Qk:=@Finset.card_sdiff_of_subset
abbrev Qm:=@Fintype.card_fin
abbrev Qn:=@List.nodup_cons
abbrev Qo:=@Set.mem_toFinset
abbrev Qp:=@Set.mem_singleton_iff
abbrev Qq:=@Nat.add_mod_right
abbrev Qr:=@Nat.mod_add_mod
abbrev Qs:=@Bool.and_eq_true
abbrev Qt:=@Bool.or_eq_true
abbrev Qu:=@Option.some.injEq
abbrev U0:=@SimpleGraph.Reachable.rfl
abbrev U1:=@Nat.mod_lt
abbrev U2:=@Fin.ext
abbrev U3:=@CharTwo.add_self_eq_zero
abbrev U4:=@Finset.card_bij
abbrev U5:=@Finset.card_insert_le
abbrev U6:=@Option.some_ne_none
abbrev U7:=@Finset.sum_congr
abbrev U8:=@Finset.mem_union_left
abbrev U9:=@Finset.mem_union_right
abbrev Ua:=@Finset.sum_add_distrib
abbrev Ub:=@Finset.sum_le_sum
abbrev Ud:=@Finset.mem_coe
abbrev Uh:=@Finset.inter_subset_left
abbrev Ui:=@Finset.inter_subset_right
abbrev Ul:=@Finset.erase_eq_of_notMem
abbrev Up:=@Nat.lt_succ_iff
abbrev Uq:=@Finset.card_le_one
abbrev Ut:=@Finset.sum_const
abbrev Uv:=@Finset.card_biUnion
abbrev Ux:=@Finset.card_filter_add_card_filter_not
abbrev Uz:=@SimpleGraph.ConnectedComponent.eq
abbrev Td:=@Equiv.symm_apply_apply
abbrev Tg:=@SimpleGraph.deleteEdges_adj
abbrev Tj:=@Set.ncard_eq_toFinset_card'
abbrev Tx:=@Finset.sum_pair
abbrev Ty:=@Finset.sum_insert
abbrev D1:=@true_and
abbrev D2:=@dif_pos
abbrev D3:=@dif_neg
abbrev D4:=@not_or
abbrev D5:=@Finset.sum_singleton
abbrev D6:=@Finset.subset_insert
noncomputable abbrev D7:=@Equiv.ofBijective
abbrev D8:=@List.nodup_iff_injective_get
abbrev D9:=@Finite.injective_iff_bijective
abbrev Da:=@Finset.mem_offDiag
abbrev Dc:=@or_false
abbrev Dd:=@Finset.mem_of_mem_erase
abbrev De:=@Finset.sum_eq_zero
abbrev Df:=@Finset.sum_filter
abbrev IS{n}:=OMA.S_opg_universal_steiner_triple_systems.IsSteinerTripleSystem (n:=n)
abbrev Qf{α}{s:ZA α}{p:α->Prop}[DecidablePred p]{a}(h:a∈s.filter p):=Z0.mp h
abbrev Qg{α}{s:ZA α}{p:α->Prop}[DecidablePred p]{a}(h:a∈s/\p a):=Z0.mpr h
abbrev Qh{α β}[ZC β]{s:ZA α}{f:α->β}{b}(h:b∈s.image f):=Z2.mp h
abbrev Qi{α β}[ZC β]{s:ZA α}{f:α->β}{b}(h:∃a∈s,f a=b):=Z2.mpr h
abbrev Qj{α}[ZC α]{a b:α}(h:a∈({b}:ZA α)):=Z3.mp h
abbrev Qv{α}[ZC α]{s:ZA α}{a b:α}(h:a∈insert b s):=Z4.mp h
abbrev Qw{α}[ZC α]{s:ZA α}{a b:α}(h:a∈s.erase b):=Z5.mp h
abbrev Qz{α}[ZC α]{s:ZA α}{a b:α}(h:a≠b/\a∈s):=Z5.mpr h
abbrev Qx{α}[ZC α]{s t:ZA α}{a:α}(h:a∈s∩t):=Z6.mp h
abbrev Qx0{α}[ZC α]{s t:ZA α}{a:α}(h:a∈s/\a∈t):=Z6.mpr h
abbrev Qy{α}[ZC α]{s t:ZA α}{a:α}(h:a∈s\t):=Z8.mp h
abbrev Ql0{α}[ZC α]{s t:ZA α}(h:Disjoint s t):=Zl.mp h
abbrev Qs0{α}[ZC α]{s t:ZA α}{a:α}(h:a∈s/\a∉t):=Z8.mpr h
namespace N1
open Finset (univ)
open OMA.S_opg_universal_steiner_triple_systems
section BasicSTS
variable {n:ℕ} {blocks:ZA (ZA (Fin n))}
noncomputable def J4 (h:IS blocks) (x y:Fin n):Fin n:=
  if hxy:x=y then x
  else
    let b:=ZL (h.2 x y hxy).exists
    let hb:b∈blocks/\x∈b/\y∈b:=ZM (h.2 x y hxy).exists
    have hcard:(b\{x,y}).card=1:=by
      have hsub:({x,y}:ZA (Fin n))⊆b:=by
        intro z hz
        simp only[Z4,Z3] at hz
        rcases hz with rfl|rfl
        · exact hb.2.1
        · exact hb.2.2
      rw[Qk hsub,h.1 b hb.1,Zs hxy]
    ZL (Zi.mp hcard)
lemma Xd (h:IS blocks) (x:Fin n) : J4 h x x=x:=by simp[J4]
lemma J1 (h:IS blocks) {x y:Fin n} (g:x≠y) : ({x,y,J4 h x y}:ZA (Fin n))∈blocks/\J4 h x y≠x/\J4 h x y≠y:=by{unfold J4;rw[D3 g];set b:=ZL (h.2 x y g).exists;have j:b∈blocks/\x∈b/\y∈b:=ZM (h.2 x y g).exists;have s:({x,y}:ZA (Fin n))⊆b:=by{intro z m;simp only[Z4,Z3] at m;rcases m with rfl|rfl;{exact j.2.1};{exact j.2.2}};have d:(b\{x,y}).card=1:=by{rw[Qk s,h.1 b j.1,Zs g]};set z:=ZL (Zi.mp d);have m:b\{x,y}={z}:=ZM (Zi.mp d);have a:z∈b\{x,y}:=by{rw[m];exact Zo z};have l:z≠x:=by{intro i;rw[Finset.mem_sdiff] at a;exact a.2 (by simp[i])};have k:z≠y:=by{intro i;rw[Finset.mem_sdiff] at a;exact a.2 (by simp[i])};have t:b={x,y,z}:=by{ext w;constructor;{intro hw;by_cases q:w=x;{simp[q]};{by_cases p:w=y;{simp[p]};{have r:w∈b\{x,y}:=Qs0 ⟨hw,by simp[q,p]⟩;rw[m,Z3] at r;simp[r]}}};{intro hw;simp only[Z4,Z3] at hw;rcases hw with rfl|rfl|rfl;{exact j.2.1};{exact j.2.2};{exact (Qy a).1}}};rw[<-t];exact ⟨j.1,l,k⟩}
lemma Kn (h:IS blocks) {b:ZA (Fin n)} (i:b∈blocks) {x y:Fin n} (a:x≠y) (g:x∈b) (d:y∈b) : b={x,y,J4 h x y}:=by{have j:=J1 h a;exact (h.2 x y a).unique ⟨i,g,d⟩ ⟨j.1,by simp,by simp⟩}
lemma Kb (h:IS blocks) {b:ZA (Fin n)} (p:b∈blocks) {x y z:Fin n} (j:x≠y) (i:x≠z) (g:y≠z) (m:x∈b) (l:y∈b) (d:z∈b) : J4 h x y=z:=by{have a:=Kn h p j m l;rw[a] at d;simp only[Z4,Z3] at d;rcases d with rfl|rfl|k;{exact ZK rfl i};{exact ZK rfl g};{exact k.symm}}
lemma Wu (h:IS blocks) (x y:Fin n) : J4 h x y=J4 h y x:=by{by_cases a:x=y;{subst a;rfl};{have d:=J1 h a;exact (Kb h d.1 (Ne.symm a) d.2.2.symm d.2.1.symm (by simp) (by simp) (by simp)).symm}}
lemma Vw (h:IS blocks) (x y:Fin n) : J4 h x (J4 h x y)=y:=by{by_cases a:x=y;{subst a;simp[Xd]};{have d:=J1 h a;exact Kb h d.1 d.2.1.symm a d.2.2 (by simp) (by simp) (by simp)}}
lemma VI (h:IS blocks) {x y z:Fin n} (a:J4 h x y=J4 h x z):y=z:=by{have:=ZG (J4 h x) a;simpa[Vw] using this}
lemma Vd (h:IS blocks) {x y z:Fin n} (d:x≠y) : ({x,y,z}:ZA (Fin n))∈blocks↔z=J4 h x y:=by{constructor;{intro g;have a:({x,y,z}:ZA (Fin n)).card=3:=h.1 _ g;have k:x≠z:=by{intro i;subst i;have:({x,y,x}:ZA (Fin n))={x,y}:=by{ext w;simp[or_comm]};rw[this,Zs d] at a;omega};have j:y≠z:=by{intro i;subst i;have:({x,y,y}:ZA (Fin n))={x,y}:=by{ext w;simp};rw[this,Zs d] at a;omega};exact (Kb h g d k j (by simp) (by simp) (by simp)).symm};{rintro rfl;exact (J1 h d).1}}
lemma Vy (h:IS blocks) (hn:1<=n) : 2 ∣ (n - 1)/\6 ∣ n*(n - 1):=by
 let l:Fin n:=⟨0,by omega⟩
 have h2:2 ∣ (n - 1):=by
  let j:=blocks.filter (fun b=>l∈b);have h7:(univ.erase l:ZA (Fin n))=j.biUnion (fun b=>b.erase l):=by{ext y;simp only[Z5,Z1,and_true,Q7,Z0,j];constructor;{intro hy;have h1:=J1 h (Ne.symm hy);exact ⟨{l,y,J4 h l y},⟨h1.1,by simp⟩,hy,by simp⟩};{rintro ⟨b,⟨_,_⟩,hy,_⟩;exact hy}};have z:(j:Set (ZA (Fin n))).PairwiseDisjoint (fun b=>b.erase l):=by{intro b1 i b2 g w;dsimp only[Function.onFun];rw[Zl];intro y s h0;simp only[Ud,Z0,j] at i g;simp only[Z5] at s h0;have:=(h.2 l y (Ne.symm s.1)).unique ⟨i.1,i.2,s.2⟩ ⟨g.1,g.2,h0.2⟩;exact w this};have a:=ZG Finset.card h7;rw[Zh (Z1 l),Zf,Qm,Uv z] at a
  have d:∑ b∈j,(b.erase l).card=j.card*2:=by
   calc ∑ b∈j,(b.erase l).card=∑ _b∈j,2:=by{apply U7 rfl;intro b hb;simp only[Z0,j] at hb;rw[Zh hb.2,h.1 b hb.1]}
    _=j.card*2:=by simp
  rw[d] at a;exact ⟨j.card,by omega⟩
 have h6:6 ∣ n*(n - 1):=by
  let P:=(univ:ZA (Fin n)).offDiag;have r:P.card=n*(n - 1):=by{rw[Finset.offDiag_card,Zf,Qm];cases n with | zero=>{simp}| succ k=>{simp[Nat.mul_succ,Nat.succ_mul]}};have h4:P=blocks.biUnion Finset.offDiag:=by{ext ⟨x,y⟩;simp only[P,Da,Z1,D1,Q7];constructor;{intro m;have h1:=J1 h m;exact ⟨{x,y,J4 h x y},h1.1,by simp,by simp,m⟩};{rintro ⟨_,_,_,_,m⟩;exact m}};have q:(blocks:Set (ZA (Fin n))).PairwiseDisjoint Finset.offDiag:=by{intro b1 i b2 g w;dsimp only[Function.onFun];rw[Zl];intro ⟨x,y⟩ p t;simp only[Da] at p t;exact w ((h.2 x y p.2.2).unique ⟨i,p.1,p.2.1⟩ ⟨g,t.1,t.2.1⟩)};have a:=ZG Finset.card h4;rw[r,Uv q] at a
  have d:∑ b∈blocks,b.offDiag.card=blocks.card*6:=by
   calc ∑ b∈blocks,b.offDiag.card=∑ _b∈blocks,6:=by{apply U7 rfl;intro b hb;rw[Finset.offDiag_card,h.1 b hb]}
    _=blocks.card*6:=by simp
  rw[d] at a;exact ⟨blocks.card,by omega⟩
 exact ⟨h2,h6⟩
lemma Wn (h:IS blocks) (d:n < 13) : n=0\/n=1\/n=3\/n=7\/n=9:=by{by_cases g:n=0;{exact ZI g};{have a:=Vy h (by omega);rcases a with ⟨j,i⟩;interval_cases n<;>simp_all}}
end BasicSTS
section SmallCases
def K4:SG (Fin 4) where
 Adj u v:=u≠v
 symm:=⟨fun _ _ h=>h.symm⟩
 loopless:=⟨fun _ h=>h rfl⟩
lemma Xr:∀v:Fin 4,(K4.neighborSet v).ncard=3:=by{intro v;have a:K4.neighborSet v=(univ.erase v:Set (Fin 4)):=by{ext w;simp[K4,eq_comm]};rw[a,Set.ncard_coe_finset,Zh (Z1 v),Zf,Qm]}
lemma Vm {n:ℕ} (k:n < 3):¬HasUniversalSystem n:=by
 rintro ⟨blocks,d,a⟩;obtain ⟨color,g⟩:=a 4 K4 Xr;obtain ⟨b,j,_⟩:=g 0;have i:b.card=3:=d.1 b j
 have h:b.card<=n:=by
  calc b.card<=(univ:ZA (Fin n)).card:=Q6 b
   _=n:=Qm n
 omega
def VX (u v:Fin 10):Bool:=(0x64260981a07020c04c130340e>>>(u.1*10+v.1)) &&& 1 == 1
lemma X5:∀u v:Fin 10,VX u v=VX v u:=by decide
lemma Wz:∀u:Fin 10,VX u u=false:=by decide
def XL:SG (Fin 10) where
 Adj u v:=VX u v=true
 symm:=⟨fun u v h=>by rw[X5];exact h⟩
 loopless:=⟨fun u h=>by rw[Wz] at h;exact Bool.false_ne_true h⟩
instance:DecidableRel XL.Adj:=fun u v=>inferInstanceAs (Decidable (VX u v=true))
lemma V9:∀v:Fin 10,(XL.neighborSet v).ncard=3:=by{have a:∀v:Fin 10,(univ.filter (fun w:Fin 10=>VX v w=true)).card=3:=by{decide};intro v;have d:XL.neighborSet v=↑(univ.filter (fun w:Fin 10=>VX v w=true)):=by{ext w;simp[XL]};rw[d,Set.ncard_coe_finset];exact a v}
def VV (u v:Fin 14):Bool:=(0x49021800e00380b001c007002024010c007001c05800e0038>>>(u.1*14+v.1)) &&& 1 == 1
lemma WZ:∀u v:Fin 14,VV u v=VV v u:=by decide
lemma Wy:∀u:Fin 14,VV u u=false:=by decide
def XM:SG (Fin 14) where
 Adj u v:=VV u v=true
 symm:=⟨fun u v h=>by rw[WZ];exact h⟩
 loopless:=⟨fun u h=>by rw[Wy] at h;exact Bool.false_ne_true h⟩
instance:DecidableRel XM.Adj:=fun u v=>inferInstanceAs (Decidable (VV u v=true))
lemma KA:∀v:Fin 14,(XM.neighborSet v).ncard=3:=by{have a:∀v:Fin 14,(univ.filter (fun w:Fin 14=>VV v w=true)).card=3:=by{decide};intro v;have d:XM.neighborSet v=↑(univ.filter (fun w:Fin 14=>VV v w=true)):=by{ext w;simp[XM]};rw[d,Set.ncard_coe_finset];exact a v}
lemma J8 {n m:ℕ} {i:ZA (ZA (Fin n))} {G:SG (Fin m)} [DecidableRel G.Adj] (r:IS i) (d:G.edgeSet->Fin n) (y:∀v,∃b∈i,d '' {e:G.edgeSet|(e:Sym2 (Fin m))∈G.incidenceSet v}=(↑b:Set (Fin n))) (v a b c:Fin m) (hf:a≠b) (hd:a≠c) (h8:b≠c) (ha:G.Adj v a) (hb:G.Adj v b) (hc:G.Adj v c) (t:(G.neighborSet v).ncard=3) : let l:G.edgeSet:=⟨s(v,a),ha⟩;let j:G.edgeSet:=⟨s(v,b),hb⟩;let h:G.edgeSet:=⟨s(v,c),hc⟩;({d l,d j,d h}:ZA (Fin n))∈i/\d l≠d j/\d l≠d h/\d j≠d h:=by{intro l j h;have hj:G.neighborSet v=({a,b,c}:ZA (Fin m)):=by{have h0:(↑({a,b,c}:ZA (Fin m)):Set (Fin m))⊆G.neighborSet v:=by{intro x hx;simp only[Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Qp] at hx;rcases hx with rfl|rfl|rfl;{exact ha};{exact hb};{exact hc}};have g:({a,b,c}:ZA (Fin m)).card=3:=by{rw[Zb,Zs h8];simp[hf,hd]};exact (Set.eq_of_subset_of_ncard_le h0 (by rw[Set.ncard_coe_finset,g,t])).symm};have h4:{e:G.edgeSet|(e:Sym2 (Fin m))∈G.incidenceSet v}={l,j,h}:=by{ext e;simp only[Set.mem_ofPred_eq,Set.mem_insert_iff,Qp];constructor;{intro he;obtain ⟨hn,hi⟩:=he;rcases e with ⟨e0,hl⟩;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hi;subst hw;have hh:G.Adj v w:=hl;have k:w∈G.neighborSet v:=hh;rw[hj] at k;simp only[Ud,Z4,Z3] at k;rcases k with rfl|rfl|rfl;{left;exact ZE rfl};{right;left;exact ZE rfl};{right;right;exact ZE rfl}};{rintro (rfl|rfl|rfl);{exact ⟨ha,Sym2.mem_mk_left v a⟩};{exact ⟨hb,Sym2.mem_mk_left v b⟩};{exact ⟨hc,Sym2.mem_mk_left v c⟩}}};obtain ⟨blk,q,h5⟩:=y v;rw[h4] at h5;have p:({d l,d j,d h}:ZA (Fin n))=blk:=by{apply Finset.coe_injective;simpa[Set.image_insert_eq,Set.image_singleton] using h5};rw[p];have g:({d l,d j,d h}:ZA (Fin n)).card=3:=by{rw[p];exact r.1 blk q};have h1:d l≠d j:=by{intro hE;rw[hE] at g;have:({d j,d j,d h}:ZA (Fin n))={d j,d h}:=by{ext z;simp};rw[this] at g;have:=Finset.card_le_two (a:=d j) (b:=d h);omega};have h2:d l≠d h:=by{intro hE;rw[hE] at g;have:({d h,d j,d h}:ZA (Fin n))={d h,d j}:=by{ext z;simp[or_comm]};rw[this] at g;have:=Finset.card_le_two (a:=d h) (b:=d j);omega};have h3:d j≠d h:=by{intro hE;rw[hE] at g;have:({d l,d h,d h}:ZA (Fin n))={d l,d h}:=by{ext z;simp};rw[this] at g;have:=Finset.card_le_two (a:=d l) (b:=d h);omega};exact ⟨q,h1,h2,h3⟩}
lemma Kc {n:ℕ} {j:ZA (ZA (Fin n))} (k:IS j) {A:Type} [AddCommGroup A] (h2:∀x:A,x+x=0) (d:Fin n->A) (h1:∀x:Fin n,d x≠0) (a:∀x y z:Fin n,x≠y->x≠z->y≠z->({x,y,z}:ZA (Fin n))∈j->d x+d y+d z=0) : ¬IsUniversal j:=by
 intro h7;obtain ⟨color,l⟩:=h7 10 XL V9;let c:(u v:Fin 10)->XL.Adj u v->A:=fun u v h4=>d (color ⟨s(u,v),h4⟩);have g:∀u v (h4:XL.Adj u v),c u v h4=c v u h4.symm:=by{intro u v h4;dsimp[c];congr 2;exact ZE Zu};have hc:c 0 1 (by decide)+c 0 2 (by decide)+c 0 3 (by decide)=0:=by{have h:=J8 k color l 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (V9 0);exact a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1};have hb:c 0 1 (by decide)+c 1 2 (by decide)+c 1 3 (by decide)=0:=by{have h:=J8 k color l 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (V9 1);have i:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show d (color ⟨s(1,0),_⟩)=c 0 1 (by decide) from g 1 0 (by decide)] at i;exact i};have ha:c 0 2 (by decide)+c 1 2 (by decide)+c 2 4 (by decide)=0:=by{have h:=J8 k color l 2 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (V9 2);have i:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show d (color ⟨s(2,0),_⟩)=c 0 2 (by decide) from g 2 0 (by decide),show d (color ⟨s(2,1),_⟩)=c 1 2 (by decide) from g 2 1 (by decide)] at i;exact i};have h9:c 0 3 (by decide)+c 1 3 (by decide)+c 3 4 (by decide)=0:=by{have h:=J8 k color l 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (V9 3);have i:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show d (color ⟨s(3,0),_⟩)=c 0 3 (by decide) from g 3 0 (by decide),show d (color ⟨s(3,1),_⟩)=c 1 3 (by decide) from g 3 1 (by decide)] at i;exact i};have h8:c 2 4 (by decide)+c 3 4 (by decide)+c 4 9 (by decide)=0:=by{have h:=J8 k color l 4 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (V9 4);have i:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show d (color ⟨s(4,2),_⟩)=c 2 4 (by decide) from g 4 2 (by decide),show d (color ⟨s(4,3),_⟩)=c 3 4 (by decide) from g 4 3 (by decide)] at i;exact i};set h0:=c 0 1 (by decide);set w:=c 0 2 (by decide);set t:=c 0 3 (by decide);set r:=c 1 2 (by decide);set q:=c 1 3 (by decide);set p:=c 2 4 (by decide);set m:=c 3 4 (by decide);set h3:=c 4 9 (by decide);have h6:(h0+w+t)+(h0+r+q)+(w+r+p)+(t+q+m)+(p+m+h3)=0:=by{rw[hc,hb,ha,h9,h8];simp}
 have h5:(h0+w+t)+(h0+r+q)+(w+r+p)+(t+q+m)+(p+m+h3)=h3:=by
  calc (h0+w+t)+(h0+r+q)+(w+r+p)+
   (t+q+m)+(p+m+h3)=(h0+h0)+(w+w)+(t+t)+(r+r)+
   (q+q)+(p+p)+(m+m)+h3:=by abel
   _=h3:=by simp[h2]
 rw[h5] at h6;exact h1 (color ⟨s(4,9),by decide⟩) h6
lemma Wk:¬HasUniversalSystem 3:=by
 rintro ⟨blocks,h,d⟩
 let g:Fin 3->ZMod 2×ZMod 2:=fun x=>
   match x.val with
   | 0=>(1,0)
   | 1=>(0,1)
   | _=>(1,1)
 refine Kc h ?_ g ?_ ?_ d;{intro ⟨a,b⟩;ext<;>dsimp<;>exact U3 _};{intro x;fin_cases x<;>decide};{intro x y z k j i _;fin_cases x<;>fin_cases y<;>fin_cases z<;>simp_all [g]<;>decide}
lemma Wi:¬HasUniversalSystem 7:=by
 rintro ⟨blocks,a,pg⟩;have j:∀x y:Fin 7,J4 a x y=J4 a y x:=Wu a;have g:∀x y:Fin 7,J4 a x (J4 a x y)=y:=Vw a;have h0:∀{x y z:Fin 7},J4 a x y=J4 a x z->y=z:=fun h=>VI a h;have hw:(1:Fin 7)≠0:=by{decide};set s:Fin 7:=J4 a 0 1;have hl:s≠0:=(J1 a hw.symm).2.1;have hu:s≠1:=(J1 a hw.symm).2.2;have pd:∃b1:Fin 7,b1∉({0,1,s}:ZA (Fin 7)):=by{by_contra h;push Not at h;have po:(univ:ZA (Fin 7))⊆{0,1,s}:=fun x _=>h x;have hc:=Ze po;rw[Zf,Qm] at hc;have h3:({0,1,s}:ZA (Fin 7)).card<=3:=(U5 _ _).trans (Nat.succ_le_succ Finset.card_le_two);omega};rcases pd with ⟨b1,pe⟩;simp only[Z4,Z3,D4] at pe;have h5:b1≠0:=pe.1;have h4:b1≠1:=pe.2.1;have m:b1≠s:=pe.2.2;set b2:Fin 7:=J4 a 0 b1;have ht:b2≠0:=(J1 a h5.symm).2.1;have hh:b2≠b1:=(J1 a h5.symm).2.2;have hb:b2≠1:=by{intro l;have h':=ZG (J4 a 0) l;rw[g 0 b1] at h';exact m h'};have h1:b2≠s:=fun l=>h4 (h0 l);set c1:Fin 7:=J4 a 1 b1;have p1:c1≠1:=(J1 a h4.symm).2.1;have hr:c1≠b1:=(J1 a h4.symm).2.2;have hj:c1≠0:=by{intro l;have h':=ZG (J4 a 1) l;rw[g 1 b1,j 1 0] at h';exact m h'};have hs:c1≠s:=by{intro l;exact h5 (h0 (x:=1) (l.trans (j 0 1)))};have hg:c1≠b2:=by{intro l;have h':J4 a b1 1=J4 a b1 0:=by{rw[j b1 1,j b1 0];exact l};exact hw (h0 h')};set c2:Fin 7:=J4 a 0 c1;have pb:c2≠0:=(J1 a hj.symm).2.1;have p2:c2≠c1:=(J1 a hj.symm).2.2;have pa:c2≠1:=by{intro l;have h':=ZG (J4 a 0) l;rw[g 0 c1] at h';exact hs h'};have p5:c2≠s:=fun l=>p1 (h0 l);have p4:c2≠b1:=by{intro l;have h':=ZG (J4 a 0) l;rw[g 0 c1] at h';exact hg h'};have p3:c2≠b2:=fun l=>hr (h0 l);let S7:ZA (Fin 7):={0,1,s,b1,b2,c1,c2};have p8:S7.card=7:=by{(repeat rw[Zb]);{simp};(all_goals simp[hw.symm,hl.symm,hu.symm,h5.symm,h4.symm,m.symm,ht.symm,hb.symm,h1.symm,hh.symm,hj.symm,p1.symm,hs.symm,hr.symm,hg.symm,pb.symm,pa.symm,p5.symm,p4.symm,p3.symm,p2.symm])};have k:∀x:Fin 7,x=0\/x=1\/x=s\/x=b1\/x=b2\/x=c1\/x=c2:=by{have l:S7=univ:=Zr S7 (by rw[p8,Qm]);intro x;have hx:x∈S7:=by{rw[l];exact Z1 x};simpa[S7] using hx};have pk:J4 a 1 s=0:=Kb a (J1 a hw.symm).1 hu.symm hw hl (by simp) (by simp[s]) (by simp);have hm:J4 a s 1=0:=(j s 1).trans pk;have hn:J4 a s 0=1:=(j s 0).trans (g 0 1);have p7:J4 a 1 b2=c2:=by{rcases k (J4 a 1 b2) with h|h|h|h|h|h|h;{exfalso;have h':=ZG (J4 a 1) h;rw[g 1 b2,j 1 0] at h';exact h1 h'};{exact ZK h (J1 a hb.symm).2.1};{exfalso;exact ht (h0 (h.trans (j 0 1)))};{exfalso;have h':=ZG (J4 a 1) h;rw[g 1 b2] at h';exact hg h'.symm};{exact ZK h (J1 a hb.symm).2.2};{exfalso;exact hh (h0 h)};{exact h}};have hi:J4 a s b1=c2:=by{rcases k (J4 a s b1) with h|h|h|h|h|h|h;{exfalso;have h':=ZG (J4 a s) h;rw[g s b1,hn] at h';exact h4 h'};{exfalso;have h':=ZG (J4 a s) h;rw[g s b1,hm] at h';exact h5 h'};{exact ZK h (J1 a m.symm).2.1};{exact ZK h (J1 a m.symm).2.2};{exfalso;exact hl (h0 (x:=b1) ((j b1 s).trans (h.trans (j 0 b1))))};{exfalso;exact hu (h0 (x:=b1) ((j b1 s).trans (h.trans (j 1 b1))))};{exact h}};have p0:J4 a s b2=c1:=by{rcases k (J4 a s b2) with h|h|h|h|h|h|h;{exfalso;have h':=ZG (J4 a s) h;rw[g s b2,hn] at h';exact hb h'};{exfalso;have h':=ZG (J4 a s) h;rw[g s b2,hm] at h';exact ht h'};{exact ZK h (J1 a h1.symm).2.1};{exfalso;have h':J4 a b2 s=J4 a b2 0:=by{rw[j b2 s,h,j b2 0,g 0 b1]};exact hl (h0 h')};{exact ZK h (J1 a h1.symm).2.2};{exact h};{exfalso;exact hh (h0 (h.trans hi.symm))}};let V:=ZMod 2×ZMod 2×ZMod 2;let i:Fin 7->V:=fun x=> if x=0 then (1,0,0) else if x=1 then (0,1,0) else if x=s then (1,1,0) else if x=b1 then (0,0,1) else if x=b2 then (1,0,1) else if x=c1 then (0,1,1) else (1,1,1);have hf:i 0=(1,0,0):=by{simp[i]};have he:i 1=(0,1,0):=by{simp[i,hw]};have ha:i s=(1,1,0):=by{simp[i,hl,hu]};have h9:i b1=(0,0,1):=by{simp[i,h5,h4,m]};have h8:i b2=(1,0,1):=by{simp[i,ht,hb,h1,hh]};have h7:i c1=(0,1,1):=by{simp[i,hj,p1,hs,hr,hg]};have h6:i c2=(1,1,1):=by simp[i,pb,pa,p5,p4,p3,p2]
 have d:∀u v w:Fin 7,u≠v->J4 a u v=w->i u+i v+i w=0->∀p q:Fin 7,p≠q->p∈({u,v,w}:ZA (Fin 7))->q∈({u,v,w}:ZA (Fin 7))->i p+i q+i (J4 a p q)=0:=by
  intro u v w pc pi pj p q ph hp hq;have p9:({u,v,w}:ZA (Fin 7))∈blocks:=by{rw[<-pi];exact (J1 a pc).1};have h3:({p,q,J4 a p q}:ZA (Fin 7))={u,v,w}:=(Kn a p9 ph hp hq).symm;have hv:∑ t∈({p,q,J4 a p q}:ZA (Fin 7)),i t=∑ t∈({u,v,w}:ZA (Fin 7)),i t:=by{rw[h3]};have pf:=J1 a ph;have pn:u≠w:=by{rw[<-pi];exact (J1 a pc).2.1.symm};have pm:v≠w:=by{rw[<-pi];exact (J1 a pc).2.2.symm};rw[Ty (by simp[ph,pf.2.1.symm]),Ty (by simp[pf.2.2.symm]),D5,Ty (by simp[pc,pn]),Ty (by simp[pm]),D5] at hv
  calc i p+i q+i (J4 a p q)=i p+(i q+i (J4 a p q)):=by abel
   _=i u+(i v+i w):=hv
   _=i u+i v+i w:=by abel
   _=0:=pj
 have pv:=d 0 1 s hw.symm rfl (by rw[hf,he,ha];decide);have pu:=d 0 b1 b2 h5.symm rfl (by rw[hf,h9,h8];decide);have pt:=d 0 c1 c2 hj.symm rfl (by rw[hf,h7,h6];decide);have ps:=d 1 b1 c1 h4.symm rfl (by rw[he,h9,h7];decide);have pr:=d 1 b2 c2 hb.symm p7 (by rw[he,h8,h6];decide);have pq:=d s b1 c2 m.symm hi (by rw[ha,h9,h6];decide);have pp:=d s b2 c1 h1.symm p0 (by rw[ha,h8,h7];decide);refine Kc a ?_ i ?_ ?_ pg;{intro ⟨p,q,r⟩;ext<;>dsimp<;>exact U3 _};{intro x;rcases k x with rfl|rfl|rfl|rfl|rfl|rfl|rfl;{rw[hf];decide};{rw[he];decide};{rw[ha];decide};{rw[h9];decide};{rw[h8];decide};{rw[h7];decide};{rw[h6];decide}}
 · intro x y z ho _ _ p9;have hz:z=J4 a x y:=(Vd a ho).mp p9;rw[hz];rcases k x with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rcases k y with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   all_goals first
     | exact ZK rfl ho
     | solve|(refine pv _ _ ho ?_ ?_<;>simp)
     | solve|(refine pu _ _ ho ?_ ?_<;>simp)
     | solve|(refine pt _ _ ho ?_ ?_<;>simp)
     | solve|(refine ps _ _ ho ?_ ?_<;>simp)
     | solve|(refine pr _ _ ho ?_ ?_<;>simp)
     | solve|(refine pq _ _ ho ?_ ?_<;>simp)
     | solve|(refine pp _ _ ho ?_ ?_<;>simp)
lemma V1 {n:ℕ} {k:ZA (ZA (Fin n))} (i:IS k) {A:Type} [AddCommGroup A] (g:Fin n->A) (m:ZN g) (a:∀x y z:Fin n,x≠y->x≠z->y≠z->({x,y,z}:ZA (Fin n))∈k->g x+g y+g z=0) : ¬IsUniversal k:=by{intro r;obtain ⟨color,j⟩:=r 14 XM KA;let c:(u v:Fin 14)->XM.Adj u v->A:=fun u v p=>g (color ⟨s(u,v),p⟩);have d:∀u v (p:XM.Adj u v),c u v p=c v u p.symm:=by{intro u v p;dsimp[c];congr 2;exact ZE Zu};have h7:c 0 3 (by decide)+c 0 4 (by decide)+c 0 5 (by decide)=0:=by{have h:=J8 i color j 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 0);exact a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1};have h6:c 1 3 (by decide)+c 1 4 (by decide)+c 1 5 (by decide)=0:=by{have h:=J8 i color j 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 1);exact a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1};have h5:c 2 3 (by decide)+c 2 4 (by decide)+c 2 6 (by decide)=0:=by{have h:=J8 i color j 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 2);exact a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1};have h4:c 0 3 (by decide)+c 1 3 (by decide)+c 2 3 (by decide)=0:=by{have h:=J8 i color j 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 3);have l:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show g (color ⟨s(3,0),_⟩)=c 0 3 (by decide) from d 3 0 (by decide),show g (color ⟨s(3,1),_⟩)=c 1 3 (by decide) from d 3 1 (by decide),show g (color ⟨s(3,2),_⟩)=c 2 3 (by decide) from d 3 2 (by decide)] at l;exact l};have h3:c 0 4 (by decide)+c 1 4 (by decide)+c 2 4 (by decide)=0:=by{have h:=J8 i color j 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 4);have l:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show g (color ⟨s(4,0),_⟩)=c 0 4 (by decide) from d 4 0 (by decide),show g (color ⟨s(4,1),_⟩)=c 1 4 (by decide) from d 4 1 (by decide),show g (color ⟨s(4,2),_⟩)=c 2 4 (by decide) from d 4 2 (by decide)] at l;exact l};have h2:c 0 5 (by decide)+c 1 5 (by decide)+c 5 6 (by decide)=0:=by{have h:=J8 i color j 5 0 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 5);have l:=a _ _ _ h.2.1 h.2.2.1 h.2.2.2 h.1;rw[show g (color ⟨s(5,0),_⟩)=c 0 5 (by decide) from d 5 0 (by decide),show g (color ⟨s(5,1),_⟩)=c 1 5 (by decide) from d 5 1 (by decide)] at l;exact l};have t:c 2 6 (by decide)=c 5 6 (by decide):=by{have h0:(c 0 3 (by decide)+c 0 4 (by decide)+c 0 5 (by decide))+(c 1 3 (by decide)+c 1 4 (by decide)+c 1 5 (by decide))+(c 2 3 (by decide)+c 2 4 (by decide)+c 2 6 (by decide)) - ((c 0 3 (by decide)+c 1 3 (by decide)+c 2 3 (by decide))+(c 0 4 (by decide)+c 1 4 (by decide)+c 2 4 (by decide))+(c 0 5 (by decide)+c 1 5 (by decide)+c 5 6 (by decide)))=0:=by{rw[h7,h6,h5,h4,h3,h2];simp};have h1:(c 0 3 (by decide)+c 0 4 (by decide)+c 0 5 (by decide))+(c 1 3 (by decide)+c 1 4 (by decide)+c 1 5 (by decide))+(c 2 3 (by decide)+c 2 4 (by decide)+c 2 6 (by decide)) - ((c 0 3 (by decide)+c 1 3 (by decide)+c 2 3 (by decide))+(c 0 4 (by decide)+c 1 4 (by decide)+c 2 4 (by decide))+(c 0 5 (by decide)+c 1 5 (by decide)+c 5 6 (by decide)))=c 2 6 (by decide) - c 5 6 (by decide):=by{abel};rw[h1] at h0;exact sub_eq_zero.mp h0};have w:=J8 i color j 6 2 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (KA 6);have q:color ⟨s(6,2),by decide⟩=color ⟨s(6,5),by decide⟩:=by{apply m;have h9:c 6 2 (by decide)=c 2 6 (by decide):=d 6 2 (by decide);have h8:c 6 5 (by decide)=c 5 6 (by decide):=d 6 5 (by decide);exact h9.trans (t.trans h8.symm)};exact w.2.1 q}
lemma W7 (u v:ZMod 3×ZMod 3) (a:u≠v) : (u.2=0/\v.2=0)\/(u.1=0/\v.1=0)\/(u.1=u.2/\v.1=v.2)\/(u.1+u.2=0/\v.1+v.2=0)\/(u.1+u.2=1/\v.1+v.2=1)\/(u.1+2*u.2=1/\v.1+2*v.2=1)\/(u.1=1/\v.1=1)\/(u.1+2*u.2=2/\v.1+2*v.2=2)\/(u.1+u.2=2/\v.1+v.2=2)\/(u.1=2/\v.1=2)\/(u.2=1/\v.2=1)\/(u.2=2/\v.2=2):=by{rcases u with ⟨u1,u2⟩;rcases v with ⟨v1,v2⟩;fin_cases u1<;>fin_cases u2<;>fin_cases v1<;>fin_cases v2<;> first|exact ZK rfl a|decide}
lemma VW {α:Type} (g d q m l k j i h:α) : let a:ZMod 3×ZMod 3->α:=fun p=>match p.1.val,p.2.val with | 0,0=>g|1,0=>d|2,0=>q | 0,1=>m|0,2=>l|2,2=>k | 1,1=>j|2,1=>i|_,_=>h;(∀p,p.2=0->a p=g\/a p=d\/a p=q)/\(∀p,p.1=0->a p=g\/a p=m\/a p=l)/\(∀p,p.1=p.2->a p=g\/a p=k\/a p=j)/\(∀p,p.1+p.2=0->a p=g\/a p=i\/a p=h)/\(∀p,p.1+p.2=1->a p=d\/a p=m\/a p=k)/\(∀p,p.1+2*p.2=1->a p=d\/a p=l\/a p=i)/\(∀p,p.1=1->a p=d\/a p=j\/a p=h)/\(∀p,p.1+2*p.2=2->a p=q\/a p=m\/a p=h)/\(∀p,p.1+p.2=2->a p=q\/a p=l\/a p=j)/\(∀p,p.1=2->a p=q\/a p=k\/a p=i)/\(∀p,p.2=1->a p=m\/a p=j\/a p=i)/\(∀p,p.2=2->a p=l\/a p=k\/a p=h):=by{intro a;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;> (rintro ⟨p1,p2⟩ r;fin_cases p1<;>fin_cases p2<;> first|(exfalso;revert r;decide)|(left;rfl)|(right;left;rfl)|(right;right;rfl))}
lemma Wh {qc:ZA (ZA (Fin 9))} (a:IS qc) : ∃(e:Fin 9 ≃ (ZMod 3×ZMod 3)),∀x y:Fin 9,x≠y->e x+e y+e (J4 a x y)=0:=by
 have g:∀x y:Fin 9,J4 a x y=J4 a y x:=Wu a;have d:∀x y:Fin 9,J4 a x (J4 a x y)=y:=Vw a;have i:∀{x y z:Fin 9},J4 a x y=J4 a x z->y=z:=fun h=>VI a h;have px:(1:Fin 9)≠0:=by{decide};set a2:Fin 9:=J4 a 0 1;have p9:a2≠0:=(J1 a px.symm).2.1;have p8:a2≠1:=(J1 a px.symm).2.2;have qu:∃b1:Fin 9,b1∉({0,1,a2}:ZA (Fin 9)):=by{by_contra h;push Not at h;have hc:=Ze (show (univ:ZA (Fin 9))⊆{0,1,a2} from fun x _=>h x);rw[Zf,Qm] at hc;have h3:({0,1,a2}:ZA (Fin 9)).card<=3:=(U5 _ _).trans (Nat.succ_le_succ Finset.card_le_two);omega};rcases qu with ⟨b1,qv⟩;simp only[Z4,Z3,D4] at qv;have hr:b1≠0:=qv.1;have ho:b1≠1:=qv.2.1;have hj:b1≠a2:=qv.2.2;set b2:Fin 9:=J4 a 0 b1;have p7:b2≠0:=(J1 a hr.symm).2.1;have p2:b2≠b1:=(J1 a hr.symm).2.2;have hw:b2≠1:=fun l=>hj (by have r:=ZG (J4 a 0) l;rwa[d 0 b1] at r);have hi:b2≠a2:=fun l=>ho (i l);set c1:Fin 9:=J4 a 1 b1;have pv:c1≠1:=(J1 a ho.symm).2.1;have p1:c1≠b1:=(J1 a ho.symm).2.2;have ht:c1≠0:=fun l=>hj (by{have r:=ZG (J4 a 1) l;rw[d 1 b1,g 1 0] at r;exact r});have hn:c1≠a2:=fun l=>hr (i (l.trans (g 0 1)));have hh:c1≠b2:=fun l=>px (i (x:=b1) ((g b1 1).trans (l.trans (g 0 b1))));set c2:Fin 9:=J4 a 0 c1;have ph:c2≠0:=(J1 a ht.symm).2.1;have hf:c2≠c1:=(J1 a ht.symm).2.2;have p6:c2≠1:=fun l=>hn (by have r:=ZG (J4 a 0) l;rwa[d 0 c1] at r);have pd:c2≠a2:=fun l=>pv (i l);have hg:c2≠b1:=fun l=>hh (by have r:=ZG (J4 a 0) l;rwa[d 0 c1] at r);have hm:c2≠b2:=fun l=>p1 (i l);set d1:Fin 9:=J4 a 1 b2;have q6:d1≠1:=(J1 a hw.symm).2.1;have po:d1≠b2:=(J1 a hw.symm).2.2;have pg:d1≠0:=fun l=>hi (by{have r:=ZG (J4 a 1) l;rw[d 1 b2,g 1 0] at r;exact r});have pc:d1≠a2:=fun l=>p7 (i (l.trans (g 0 1)));have pb:d1≠b1:=fun l=>hh (by{have r:=ZG (J4 a 1) l;rw[d 1 b2] at r;exact r.symm});have pa:d1≠c1:=fun l=>p2 (i l);have qs:J4 a 1 a2=0:=Kb a (J1 a px.symm).1 p8.symm px p9 (by simp) (by simp[a2]) (by simp);have p0:d1≠c2:=by{intro l;let S7:ZA (Fin 9):={0,1,a2,b1,b2,c1,c2};have q9:S7.card=7:=by{(repeat rw[Zb]);{simp};(all_goals simp[px.symm,p9.symm,p8.symm,hr.symm,ho.symm,hj.symm,p7.symm,hw.symm,hi.symm,p2.symm,ht.symm,pv.symm,hn.symm,p1.symm,hh.symm,ph.symm,p6.symm,pd.symm,hg.symm,hm.symm,hf.symm])};have r0:∃x:Fin 9,x∉S7:=by{by_contra h;push Not at h;have hc:=Ze (show (univ:ZA (Fin 9))⊆S7 from fun z _=>h z);rw[Zf,Qm,q9] at hc;omega};rcases r0 with ⟨x,hx⟩;have r3:x≠0:=fun h0=>hx (by simp[S7,h0]);set y:Fin 9:=J4 a 0 x;have r9:y≠x:=(J1 a r3.symm).2.2;have hy:y∉S7:=by{intro pu;simp only[S7,Z4,Z3] at pu;have pn:J4 a 0 y=x:=d 0 x;rcases pu with h|h|h|h|h|h|h;{exact (J1 a r3.symm).2.1 h};{rw[h] at pn;exact hx (by rw[<-pn];simp[S7,a2])};{rw[h,d 0 1] at pn;exact hx (by rw[<-pn];simp[S7])};{rw[h] at pn;exact hx (by rw[<-pn];simp[S7,b2])};{rw[h,d 0 b1] at pn;exact hx (by rw[<-pn];simp[S7])};{rw[h] at pn;exact hx (by rw[<-pn];simp[S7,c2])};{rw[h,d 0 c1] at pn;exact hx (by rw[<-pn];simp[S7])}};have r2:x≠1:=fun h1=>hx (by simp[S7,h1]);have qb:J4 a 1 x∉S7:=by{intro pu;simp only[S7,Z4,Z3] at pu;have pm:J4 a 1 (J4 a 1 x)=x:=d 1 x;rcases pu with h|h|h|h|h|h|h;{rw[h,g 1 0] at pm;exact hx (by rw[<-pm];simp[S7,a2])};{exact (J1 a r2.symm).2.1 h};{rw[h,qs] at pm;exact hx (by rw[<-pm];simp[S7])};{rw[h] at pm;exact hx (by rw[<-pm];simp[S7,c1])};{rw[h] at pm;exact hx (by rw[<-pm,show J4 a 1 b2=c2 from l];simp[S7])};{rw[h,d 1 b1] at pm;exact hx (by rw[<-pm];simp[S7])};{rw[h,<-l,d 1 b2] at pm;exact hx (by rw[<-pm];simp[S7])}};have qz:insert x (insert y S7)=univ:=by{apply Zr;rw[Zb (by simp[r9.symm,hx]),Zb hy,q9,Qm]};have pt:J4 a 1 x∈insert x (insert y S7):=by{rw[qz];exact Z1 _};simp only[Z4] at pt;rcases pt with h|h|h;{exact (J1 a r2.symm).2.2 h};{exact px (i (x:=x) ((g x 1).trans (h.trans (g 0 x))))};{exact qb h}};set d2:Fin 9:=J4 a 0 d1;have qr:d2≠0:=(J1 a pg.symm).2.1;have qd:d2≠d1:=(J1 a pg.symm).2.2;have qq:d2≠1:=fun l=>pc (by have r:=ZG (J4 a 0) l;rwa[d 0 d1] at r);have qi:d2≠a2:=fun l=>q6 (i l);have qh:d2≠b1:=fun l=>po (by have r:=ZG (J4 a 0) l;rwa[d 0 d1] at r);have qg:d2≠b2:=fun l=>pb (i l);have qf:d2≠c1:=fun l=>p0 (by have r:=ZG (J4 a 0) l;rwa[d 0 d1] at r);have qe:d2≠c2:=fun l=>pa (i l);let S9:ZA (Fin 9):={0,1,a2,b1,b2,c1,c2,d1,d2};have qn:S9.card=9:=by{(repeat rw[Zb]);{simp};(all_goals simp[px.symm,p9.symm,p8.symm,hr.symm,ho.symm,hj.symm,p7.symm,hw.symm,hi.symm,p2.symm,ht.symm,pv.symm,hn.symm,p1.symm,hh.symm,ph.symm,p6.symm,pd.symm,hg.symm,hm.symm,hf.symm,pg.symm,q6.symm,pc.symm,pb.symm,po.symm,pa.symm,p0.symm,qr.symm,qq.symm,qi.symm,qh.symm,qg.symm,qf.symm,qe.symm,qd.symm])};have s:∀x:Fin 9,x=0\/x=1\/x=a2\/x=b1\/x=b2\/x=c1\/x=c2\/x=d1\/x=d2:=by{have l:S9=univ:=Zr S9 (by rw[qn,Qm]);intro x;have hx:x∈S9:=by{rw[l];exact Z1 x};simpa[S9] using hx};have pi:J4 a a2 1=0:=(g a2 1).trans qs;have pj:J4 a a2 0=1:=(g a2 0).trans (d 0 1);have pf:J4 a 1 c2=d2:=by{rcases s (J4 a 1 c2) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a 1) h;rw[d 1 c2,g 1 0] at r;exact pd r};{exact ZK h (J1 a p6.symm).2.1};{exfalso;have r:=ZG (J4 a 1) h;rw[d 1 c2,qs] at r;exact ph r};{exfalso;have r:=ZG (J4 a 1) h;rw[d 1 c2] at r;exact hf r};{exfalso;have r:=ZG (J4 a 1) h;rw[d 1 c2] at r;exact p0 r.symm};{exfalso;exact hg (i h)};{exact ZK h (J1 a p6.symm).2.2};{exfalso;exact hm (i h)};{exact h}};have hl:J4 a b1 c2=d1:=by{have qm:J4 a b1 c2≠a2:=by{intro l;rcases s (J4 a b1 d1) with h|h|h|h|h|h|h|h|h;{exact po (by have r:=ZG (J4 a b1) h;rw[d b1 d1,g b1 0] at r;exact r)};{exact pa (by have r:=ZG (J4 a b1) h;rw[d b1 d1,g b1 1] at r;exact r)};{exact p0 (i (h.trans l.symm))};{exact (J1 a pb.symm).2.1 h};{exact pg (i (h.trans (g 0 b1)))};{exact q6 (i (h.trans (g 1 b1)))};{have r:=ZG (J4 a b1) h;rw[d b1 d1,l] at r;exact pc r};{exact (J1 a pb.symm).2.2 h};{exact hr (i (x:=d1) ((g d1 b1).trans (h.trans (g 0 d1))))}};have ql:J4 a b1 c2≠d2:=by{intro l;have r:J4 a c2 b1=J4 a c2 1:=by{rw[g c2 b1,g c2 1,l,pf]};exact ho (i r)};rcases s (J4 a b1 c2) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a b1) h;rw[d b1 c2,g b1 0] at r;exact hm r};{exfalso;have r:=ZG (J4 a b1) h;rw[d b1 c2,g b1 1] at r;exact hf r};{exact ZK h qm};{exact ZK h (J1 a hg.symm).2.1};{exfalso;exact ph (i (h.trans (g 0 b1)))};{exfalso;exact p6 (i (h.trans (g 1 b1)))};{exact ZK h (J1 a hg.symm).2.2};{exact h};{exact ZK h ql}};have p5:J4 a a2 b1=d2:=by{rcases s (J4 a a2 b1) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 b1,pj] at r;exact ho r};{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 b1,pi] at r;exact hr r};{exact ZK h (J1 a hj.symm).2.1};{exact ZK h (J1 a hj.symm).2.2};{exfalso;exact p9 (i (x:=b1) ((g b1 a2).trans (h.trans (g 0 b1))))};{exfalso;exact p8 (i (x:=b1) ((g b1 a2).trans (h.trans (g 1 b1))))};{exfalso;have r:J4 a b1 a2=J4 a b1 d1:=by{rw[g b1 a2,h];have h2:=ZG (J4 a b1) hl;rw[d b1 c2] at h2;exact h2};exact pc (i r).symm};{exfalso;have r:J4 a b1 a2=J4 a b1 c2:=by{rw[g b1 a2,h,hl]};exact pd (i r).symm};{exact h}};have p4:J4 a a2 b2=c2:=by{rcases s (J4 a a2 b2) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 b2,pj] at r;exact hw r};{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 b2,pi] at r;exact p7 r};{exact ZK h (J1 a hi.symm).2.1};{exfalso;have r:J4 a b2 a2=J4 a b2 0:=by{rw[g b2 a2,h,g b2 0,d 0 b1]};exact p9 (i r)};{exact ZK h (J1 a hi.symm).2.2};{exfalso;rcases s (J4 a b2 c2) with k|k|k|k|k|k|k|k|k;{have k':=ZG (J4 a b2) k;rw[d b2 c2,g b2 0,d 0 b1] at k';exact hg k'};{have k':=ZG (J4 a b2) k;rw[d b2 c2,g b2 1] at k';exact p0 k'.symm};{have k':=ZG (J4 a b2) k;rw[d b2 c2,g b2 a2,h] at k';exact hf k'};{exact ph (i (x:=b2) (k.trans (by rw[g b2 0,d 0 b1])))};{exact (J1 a hm.symm).2.1 k};{exact p7 (i (x:=c2) ((g c2 b2).trans (k.trans (by rw[g c2 0,d 0 c1]))))};{exact (J1 a hm.symm).2.2 k};{exact p2 (i (x:=c2) ((g c2 b2).trans (k.trans (by rw[g c2 b1,hl]))))};{exact hw (i (x:=c2) ((g c2 b2).trans (k.trans (by rw[g c2 1,pf]))))}};{exact h};{exfalso;exact p8 (i (x:=b2) ((g b2 a2).trans (h.trans (g 1 b2))))};{exfalso;exact p2 (i (h.trans p5.symm))}};have ps:J4 a a2 c1=d1:=by{rcases s (J4 a a2 c1) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 c1,pj] at r;exact pv r};{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 c1,pi] at r;exact ht r};{exact ZK h (J1 a hn.symm).2.1};{exfalso;exact p8 (i (x:=c1) ((g c1 a2).trans (h.trans (by rw[g c1 1,d 1 b1]))))};{exfalso;have r:=ZG (J4 a a2) h;rw[d a2 c1,p4] at r;exact hf r.symm};{exact ZK h (J1 a hn.symm).2.2};{exfalso;exact p9 (i (x:=c1) ((g c1 a2).trans (h.trans (g 0 c1))))};{exact h};{exfalso;exact p1 (i (h.trans p5.symm))}};have qa:J4 a b2 c1=d2:=by{rcases s (J4 a b2 c1) with h|h|h|h|h|h|h|h|h;{exfalso;have r:=ZG (J4 a b2) h;rw[d b2 c1,g b2 0,d 0 b1] at r;exact p1 r};{exfalso;have r:=ZG (J4 a b2) h;rw[d b2 c1,g b2 1] at r;exact pa r.symm};{exfalso;have r:=ZG (J4 a b2) h;rw[d b2 c1,g b2 a2,p4] at r;exact hf r.symm};{exfalso;exact ht (i (x:=b2) (h.trans (by rw[g b2 0,d 0 b1])))};{exact ZK h (J1 a hh.symm).2.1};{exact ZK h (J1 a hh.symm).2.2};{exfalso;exact p7 (i (x:=c1) ((g c1 b2).trans (h.trans (g 0 c1))))};{exfalso;exact hi (i (x:=c1) ((g c1 b2).trans (h.trans (by rw[g c1 a2,ps]))))};{exact h}}
 let qo:(ZMod 3×ZMod 3)->Fin 9:=fun p=>
   match p.1.val,p.2.val with
   | 0,0=>0
   | 1,0=>1
   | 2,0=>a2
   | 0,1=>b1
   | 0,2=>b2
   | 2,2=>c1
   | 1,1=>c2
   | 2,1=>d1
   | _,_=>d2
 let m:Fin 9->(ZMod 3×ZMod 3):=fun x=> if x=0 then (0,0) else if x=1 then (1,0) else if x=a2 then (2,0) else if x=b1 then (0,1) else if x=b2 then (0,2) else if x=c1 then (2,2) else if x=c2 then (1,1) else if x=d1 then (2,1) else (1,2);have qk:m 0=(0,0):=by{simp[m]};have qj:m 1=(1,0):=by{simp[m,px]};have q5:m a2=(2,0):=by{simp[m,p9,p8]};have q4:m b1=(0,1):=by{simp[m,hr,ho,hj]};have q3:m b2=(0,2):=by{simp[m,p7,hw,hi,p2]};have q2:m c1=(2,2):=by{simp[m,ht,pv,hn,p1,hh]};have q1:m c2=(1,1):=by{simp[m,ph,p6,pd,hg,hm,hf]};have q0:m d1=(2,1):=by{simp[m,pg,q6,pc,pb,po,pa,p0]};have pz:m d2=(1,2):=by{simp[m,qr,qq,qi,qh,qg,qf,qe,qd]};have qp:Function.LeftInverse qo m:=by{intro x;rcases s x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;{rw[qk];rfl};{rw[qj];rfl};{rw[q5];rfl};{rw[q4];rfl};{rw[q3];rfl};{rw[q2];rfl};{rw[q1];rfl};{rw[q0];rfl};{rw[pz];rfl}};have rc:Function.RightInverse qo m:=by{intro ⟨u,v⟩;fin_cases u<;>fin_cases v;{exact qk};{exact q4};{exact q3};{exact qj};{exact q1};{exact pz};{exact q5};{exact q0};{exact q2}};refine ⟨⟨m,qo,qp,rc⟩,?_⟩
 have hs:∀u v w:Fin 9,u≠v->J4 a u v=w->m u+m v+m w=0->∀p q:Fin 9,p≠q->p∈({u,v,w}:ZA (Fin 9))->q∈({u,v,w}:ZA (Fin 9))->m p+m q+m (J4 a p q)=0:=by
  intro u v w qt r1 r4 p q qy hp hq;have pu:({u,v,w}:ZA (Fin 9))∈qc:=by{rw[<-r1];exact (J1 a qt).1};have h3:({p,q,J4 a p q}:ZA (Fin 9))={u,v,w}:=(Kn a pu qy hp hq).symm;have q8:∑ t∈({p,q,J4 a p q}:ZA (Fin 9)),m t=∑ t∈({u,v,w}:ZA (Fin 9)),m t:=by{rw[h3]};have qx:=J1 a qy;have rb:u≠w:=by{rw[<-r1];exact (J1 a qt).2.1.symm};have ra:v≠w:=by{rw[<-r1];exact (J1 a qt).2.2.symm};rw[Ty (by simp[qy,qx.2.1.symm]),Ty (by simp[qx.2.2.symm]),D5,Ty (by simp[qt,rb]),Ty (by simp[ra]),D5] at q8
  calc m p+m q+m (J4 a p q)=m p+(m q+m (J4 a p q)):=by abel
   _=m u+(m v+m w):=q8
   _=m u+m v+m w:=by abel
   _=0:=r4
 have h1:=hs 0 1 a2 px.symm rfl (by rw[qk,qj,q5];decide);have h2:=hs 0 b1 b2 hr.symm rfl (by rw[qk,q4,q3];decide);have h3:=hs 0 c1 c2 ht.symm rfl (by rw[qk,q2,q1];decide);have h4:=hs 0 d1 d2 pg.symm rfl (by rw[qk,q0,pz];decide);have h5:=hs 1 b1 c1 ho.symm rfl (by rw[qj,q4,q2];decide);have h6:=hs 1 b2 d1 hw.symm rfl (by rw[qj,q3,q0];decide);have h7:=hs 1 c2 d2 p6.symm pf (by rw[qj,q1,pz];decide);have h8:=hs a2 b1 d2 hj.symm p5 (by rw[q5,q4,pz];decide);have h9:=hs a2 b2 c2 hi.symm p4 (by rw[q5,q3,q1];decide);have r5:=hs a2 c1 d1 hn.symm ps (by rw[q5,q2,q0];decide);have rh:=hs b1 c2 d1 hg.symm hl (by rw[q4,q1,q0];decide);have rg:=hs b2 c1 d2 hh.symm qa (by rw[q3,q2,pz];decide);intro x y pe;have hL:=VW (0:Fin 9) 1 a2 b1 b2 c1 c2 d1 d2;have j:∀{u v w z:Fin 9},(z=u\/z=v\/z=w)->z∈({u,v,w}:ZA (Fin 9)):=by{intro u v w z hz;simpa using hz};have rd:m x≠m y:=fun l=>pe (by rw[<-qp x,<-qp y,l]);have pl:qo (m x)=x:=qp x;have pk:qo (m y)=y:=qp y
 rcases W7 (m x) (m y) rd with
   ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩ |
   ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
 {exact h1 x y pe (by rw[<-pl];exact j (hL.1 _ hu)) (by rw[<-pk];exact j (hL.1 _ hv))};{exact h2 x y pe (by rw[<-pl];exact j (hL.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.1 _ hv))};{exact h3 x y pe (by rw[<-pl];exact j (hL.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.1 _ hv))};{exact h4 x y pe (by rw[<-pl];exact j (hL.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.1 _ hv))};{exact h5 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.1 _ hv))};{exact h6 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.1 _ hv))};{exact h7 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.1 _ hv))};{exact h8 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.2.1 _ hv))};{exact h9 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.2.2.1 _ hv))};{exact r5 x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.2.2.2.1 _ hv))};{exact rh x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.2.2.2.2.1 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.2.2.2.2.1 _ hv))};{exact rg x y pe (by rw[<-pl];exact j (hL.2.2.2.2.2.2.2.2.2.2.2 _ hu)) (by rw[<-pk];exact j (hL.2.2.2.2.2.2.2.2.2.2.2 _ hv))}
lemma Wm:¬HasUniversalSystem 9:=by{rintro ⟨blocks,a,d⟩;obtain ⟨e,i⟩:=Wh a;refine V1 a e e.injective ?_ d;intro x y z g _ _ h;rw[(Vd a g).mp h];exact i x y g}
lemma W8 {n:ℕ} (g:n < 13):¬HasUniversalSystem n:=by{intro h;rcases h with ⟨blocks,d,a⟩;rcases Wn d g with rfl|rfl|rfl|rfl|rfl;{exact Vm (by omega) ⟨blocks,d,a⟩};{exact Vm (by omega) ⟨blocks,d,a⟩};{exact Wk ⟨blocks,d,a⟩};{exact Wi ⟨blocks,d,a⟩};{exact Wm ⟨blocks,d,a⟩}}
end SmallCases
end N1

theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H2 := by
  intro n hn
  by_contra hlt
  exact N1.W8 (Nat.lt_of_not_ge hlt) hn
