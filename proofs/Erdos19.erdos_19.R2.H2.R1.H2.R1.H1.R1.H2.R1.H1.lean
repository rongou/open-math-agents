import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Logic.Relation

/-
Ported direct proof of Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H2 (d=2; near-block + Konig edge coloring +
small-n catalog by @zarnab222-dev; credits @sanchan's R1 decomposition).
-/
section
open Finset
section
variable {α:Type*}
abbrev I {s:Finset α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):=mem_filter.mp h
abbrev J {s:Finset α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s∧p a):=mem_filter.mpr h
abbrev Q8 {s t:Finset α} (h:Disjoint s t):=disjoint_left.mp h
abbrev Qb {s:Finset α} (h:0<s.card):=card_pos.mp h
abbrev Qr {s:Finset α} (h:s.card=1):=card_eq_one.mp h
abbrev Qx {a b:α} (h:a∈({b}:Finset α)):=mem_singleton.mp h
abbrev Qy {s:Finset α} (h:s.Nonempty):=card_pos.mpr h
abbrev QA {s t:Finset α} (h:∀⦃a⦄,a∈s->a∉t):=disjoint_left.mpr h
abbrev Z9 {a:α} {s:Finset α} (h:a∈s):=singleton_subset_iff.mpr h
abbrev Zh {s:Finset α} (h:s≠∅):=nonempty_iff_ne_empty.mpr h
abbrev Zs {s:Finset α} (h:∀x,x∉s):=eq_empty_iff_forall_notMem.mpr h
abbrev ZC {s:Finset α} (h:s.card=0):=card_eq_zero.mp h
abbrev W1 {a b:α} (h:a=b):=mem_singleton.mpr h
end
section
variable {α:Type*} [DecidableEq α]
abbrev K {a} {s t:Finset α} (h:a∈s∩t):=mem_inter.mp h
abbrev O {a b} {s:Finset α} (h:a∈s.erase b):=mem_erase.mp h
abbrev R {a} {s t:Finset α} (h:a∈s∧a∈t):=mem_inter.mpr h
abbrev Q3 {a} {s t:Finset α} (h:a∈s\t):=mem_sdiff.mp h
abbrev Qf {a b} {s:Finset α} (h:a≠b∧a∈s):=mem_erase.mpr h
abbrev Qg {a} {s t:Finset α} (h:a∈s∧a∉t):=mem_sdiff.mpr h
abbrev QM {a b:α} {s:Finset α} (h:a∈insert b s):=mem_insert.mp h
abbrev QX {s:Finset α} (h:s.card=2):=card_eq_two.mp h
abbrev Zq {a} {s t:Finset α} (h:a∈s∪t):=mem_union.mp h
abbrev Zr {s t:Finset α} (h:¬Disjoint s t):=not_disjoint_iff_nonempty_inter.mp h
abbrev ZH {s t:Finset α} (h:s∩t=∅):=disjoint_iff_inter_eq_empty.mpr h
abbrev ZN {s t:Finset α} (h:Disjoint s t):=disjoint_iff_inter_eq_empty.mp h
end
section
variable {α β:Type*}
abbrev Qs {s:Finset α} {t:Finset β} {p:α×β} (h:p∈s×ˢt):=mem_product.mp h
abbrev Zc {s:Finset α} {t:Finset β} {p:α×β} (h:p.1∈s∧p.2∈t):=mem_product.mpr h
end
section
variable {α β:Type*} [DecidableEq β]
abbrev Q2 {f:α->β} {s:Finset α} {b} (h:b∈s.image f):=mem_image.mp h
abbrev Qw {f:α->β} {s:Finset α} {b} (h:∃a∈s,f a=b):=mem_image.mpr h
abbrev Z0 {s:Finset α} {t:α->Finset β} {b} (h:b∈s.biUnion t):=mem_biUnion.mp h
abbrev Z1 {s:Finset α} {t:α->Finset β} {b} (h:∃a∈s,b∈t a):=mem_biUnion.mpr h
abbrev Z6 {s:Finset α} {t:α->Finset β} {u:Finset β} (h:∀x∈s,t x⊆u):=biUnion_subset.mpr h
end
abbrev Q:=@Finset.mem_singleton
abbrev Q0:=@Finset.mem_insert
abbrev Q1:=@Finset.card_le_card
abbrev Q4:=@Subtype.ext
abbrev Q5:=@Finset.mem_of_mem_erase
abbrev Q6:=@Finset.card_pair
abbrev Q7:=@congrArg
abbrev Q9:=@Finset.card_erase_of_mem
abbrev Qa:=@Prod.mk.inj
abbrev Qc:=@Finset.filter_subset
abbrev Qd:=@Finset.mem_univ
abbrev Qe:=@Finset.mem_singleton_self
abbrev Qh:=@Finset.card_sdiff_of_subset
abbrev Qi:=@Finset.sum_const
abbrev Qj:=@smul_eq_mul
abbrev Qk:=@dif_pos
abbrev Ql:=@Finset.notMem_empty
abbrev Qm:=@Finset.disjoint_left
abbrev Qn:=@mul_comm
abbrev Qo:=@Prod.ext
abbrev Qp:=@Finset.mem_filter
abbrev Qq:=@Prod.fst
abbrev Qt:=@Finset.inter_subset_right
abbrev Qu:=@Finset.sum_congr
abbrev Qv:=@Prod.snd
abbrev Qz:=@Finset.mem_insert_self
abbrev QB:=@Finset.sum_le_sum
abbrev QC:=@Finset.eq_of_subset_of_card_le
abbrev QD:=@dif_neg
abbrev QE:=@if_neg
abbrev QF:=@Finset.card_image_of_injOn
abbrev QG:=@Finset.mem_insert_of_mem
abbrev QH:=@Finset.mem_attach
abbrev QI:=@Finset.card_biUnion
abbrev QJ:=@Finset.card_image_of_injective
abbrev QK:=@if_pos
abbrev QL:=@Finset.disjoint_sdiff
abbrev QN:=@Finset.card_union_of_disjoint
abbrev QO:=@Finset.card_univ
abbrev QP:=@Function.Injective
abbrev QQ:=@Finset.card_insert_of_notMem
abbrev QR:=@Set.InjOn
abbrev QS:=@Finset.subset_univ
abbrev QT:=@Finset.mem_union
abbrev QU:=@Finset.mem_union_left
abbrev QV:=@Finset.mem_inter
abbrev QW:=@Finset.filter_subset_filter
abbrev QY:=@Finset.union_subset
abbrev QZ:=@Fintype.card_fin
abbrev Z2:=@true_and
abbrev Z3:=@Finset.mem_union_right
abbrev Z4:=@Finset.mem_image
abbrev Z5:=@le_of_eq
abbrev Z7:=@Finset.erase_subset
abbrev Z8:=@Fintype.card_coe
abbrev Za:=@Finset.mem_biUnion
abbrev Zb:=@Finset.empty_subset
abbrev Zd:=@Finset.card_singleton
abbrev Ze:=@Finset.subset_union_left
abbrev Zf:=@Finset.sdiff_empty
abbrev Zg:=@Finset.insert_subset
abbrev Zi:=@Finset.mem_erase
abbrev Zj:=@Finset.mem_sdiff
abbrev Zk:=@Finset.card_union_le
abbrev Zl:=@Finset.subset_union_right
abbrev Zm:=@Finset.card_attach
abbrev Zn:=@Finset.sum_union
abbrev Zo:=@Finset.sdiff_subset
abbrev Zp:=@Finset.card_le_one
abbrev Zt:=@Finset.add_sum_erase
abbrev Zu:=@Finset.inter_subset_left
abbrev Zv:=@Finset.sum_sdiff
abbrev Zw:=@Finset.card_sdiff_add_card_eq_card
abbrev Zx:=@Finset.disjoint_right
abbrev Zy:=@Finset.card_image_le
abbrev Zz:=@Finset.card_biUnion_le
abbrev ZA:=@decide_eq_true_eq
abbrev ZB:=@List.all_eq_true
abbrev ZD:=@Finset.mem_product
abbrev ZE:=@Finset.mem_image_of_mem
abbrev ZF:=@Finset.mem_coe
abbrev ZG:=@Finset.mem_powerset
abbrev ZI:=@Finset.card_empty
abbrev ZJ:=@Finset.mem_powersetCard
abbrev ZK:=@Finset.card_filter_add_card_filter_not
abbrev ZL:=@List.mem_toFinset
abbrev ZM:=@one_ne_zero
abbrev ZO:=@Finset.not_nonempty_empty
abbrev ZP:=@Finset.subset_insert
abbrev ZQ:=@Finset.single_le_sum
abbrev ZR:=@Subset.rfl
abbrev ZS:=@Finset.sum_singleton
abbrev ZT:=@Finset.not_disjoint_iff_nonempty_inter
abbrev ZU:=@Finset.eq_empty_iff_forall_notMem
abbrev ZV:=@Finset.card_eq_zero
abbrev ZW:=@Prod.ext_iff
abbrev ZX:=@Finset.not_nonempty_iff_eq_empty
abbrev ZY:=@Finset.card_union_add_card_inter
abbrev ZZ:=@Finset.exists_subset_card_eq
abbrev W0:=@Finset.card_erase_add_one
abbrev W2:=@Finset.card_filter
abbrev W3:=@Finset.exists_mem_notMem_of_card_lt_card
abbrev W4:=@and_iff_left_iff_imp
abbrev W5:=@Finset.singleton_injective
abbrev W6:=@Finset.disjoint_iff_inter_eq_empty
abbrev W7:=@disjoint_sdiff_self_left
abbrev W8:=@Finset.card_sdiff_add_card_inter
open scoped Classical
namespace NB
open Finset
lemma W9 {γ:Type*} {r:γ->γ->Prop} {u v:γ} (h:Relation.ReflTransGen r u v) : ∃(k:ℕ) (p:ℕ->γ),p 0=u/\p k=v/\∀i < k,r (p i) (p (i+1)):=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>exact⟨0,λ_=>v,rfl,rfl,λ_ d=>by omega⟩
 | @head a' c' hab _ ih=>
  obtain⟨k,p,b,a,c⟩:=ih;refine⟨k+1,λi=>if i=0 then a' else p (i - 1),by simp,by simp [a],?_⟩;intro i d;rcases i with _|i
  {simpa [b] using hab};{simpa using c i (by omega)}
lemma Wa {D:ℕ} (γ₁ γ₂:Fin D) : QP (λ γ:Fin D=>if γ=γ₁ then γ₂ else if γ=γ₂ then γ₁ else γ):=by
 intro x y c
 by_cases e:x=γ₁<;>by_cases d:x=γ₂<;>
  by_cases b:y=γ₁<;>by_cases a:y=γ₂<;>simp_all
lemma Wb {D:ℕ} (γ₁ γ₂ x:Fin D) : (if x=γ₁\/x=γ₂ then (if x=γ₁ then γ₂ else if x=γ₂ then γ₁ else x) else x) =(if x=γ₁ then γ₂ else if x=γ₂ then γ₁ else x):=by
 by_cases b:x=γ₁<;>by_cases a:x=γ₂<;>simp [b,a]
theorem Wc {α β:Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (E:Finset (α×β)) (D:ℕ) (f:∀a:α,#(E.filter (λe=>e.1=a))<=D) (d:∀b:β,#(E.filter (λe=>e.2=b))<=D) : ∃c:E->Fin D,(∀e₁ e₂:E,e₁≠e₂->e₁.1.1=e₂.1.1->c e₁≠c e₂)/\(∀e₁ e₂:E,e₁≠e₂->e₁.1.2=e₂.1.2->c e₁≠c e₂):=by
 induction E using Finset.induction_on with
 | empty=>
  exact⟨λe=>(Ql _ e.2).elim,λe=>(Ql _ e.2).elim,λe=>(Ql _ e.2).elim⟩
 | @insert ab E' hab ih=>
  rcases ab with ⟨a,b⟩;have hn:∀x:α,#(E'.filter (λe=>e.1=x))<=D:=λx=>(Q1 (QW _ (ZP _ _))).trans (f x);have hl:∀y:β,#(E'.filter (λe=>e.2=y))<=D:=λy=>(Q1 (QW _ (ZP _ _))).trans (d y);obtain⟨q,vl,vk⟩:=ih hn hl;let o:α×β->Option (Fin D):=λe=>if h:e∈E' then some (q ⟨e,h⟩) else none;have vg:∀x y₁ y₂ γ,o (x,y₁)=some γ->o (x,y₂)=some γ->y₁=y₂:=by
   intro x y₁ y₂ γ h₁ h₂;dsimp only [o] at h₁ h₂
   split_ifs at h₁ h₂ with n m
   have t:q ⟨(x,y₁),n⟩=q ⟨(x,y₂),m⟩:=Option.some.inj (h₁.trans h₂.symm);by_contra A;exact vl ⟨(x,y₁),n⟩ ⟨(x,y₂),m⟩ (λh=>A (by simpa using Q7 (λz:E'=>z.1.2) h)) rfl t
  have vf:∀x₁ x₂ y γ,o (x₁,y)=some γ->o (x₂,y)=some γ->x₁=x₂:=by
   intro x₁ x₂ y γ h₁ h₂;dsimp only [o] at h₁ h₂
   split_ifs at h₁ h₂ with n m
   have t:q ⟨(x₁,y),n⟩=q ⟨(x₂,y),m⟩:=Option.some.inj (h₁.trans h₂.symm);by_contra A;exact vk ⟨(x₁,y),n⟩ ⟨(x₂,y),m⟩ (λh=>A (by simpa using Q7 (λz:E'=>z.1.1) h)) rfl t
  have vr:#(E'.filter (λe=>e.1=a)) < D:=(by have P:=f a;rw [filter_insert,QK rfl,QQ (by simp [hab])] at P;omega);have vq:#(E'.filter (λe=>e.2=b)) < D:=(by have P:=d b;rw [filter_insert,QK rfl,QQ (by simp [hab])] at P;omega);have hex_γ₁:∃ γ₁:Fin D,∀y:β,o (a,y)≠some γ₁:=by
   let vn:Finset (Fin D):=(E'.filter (λe=>e.1=a)).attach.image
    (λe=>q ⟨e.1,(I e.2).1⟩)
   have Z:#vn<#(univ:Finset (Fin D)):=(by rw [QO,QZ];exact(Zy.trans (by rw [Zm])).trans_lt vr);obtain⟨γ₁,_,hγ₁⟩:=W3 Z;refine⟨γ₁,λy hy=>hγ₁ ?_⟩;dsimp only [o] at hy
   split_ifs at hy with hm
   rw [Z4];refine⟨⟨(a,y),J ⟨hm,rfl⟩⟩,QH _ _,Option.some.inj hy⟩
  have hex_γ₂:∃ γ₂:Fin D,∀x:α,o (x,b)≠some γ₂:=by
   let vm:Finset (Fin D):=(E'.filter (λe=>e.2=b)).attach.image
    (λe=>q ⟨e.1,(I e.2).1⟩)
   have Z:#vm<#(univ:Finset (Fin D)):=(by rw [QO,QZ];exact(Zy.trans (by rw [Zm])).trans_lt vq);obtain⟨γ₂,_,hγ₂⟩:=W3 Z;refine⟨γ₂,λx hx=>hγ₂ ?_⟩;dsimp only [o] at hx
   split_ifs at hx with hm
   rw [Z4];refine⟨⟨(x,b),J ⟨hm,rfl⟩⟩,QH _ _,Option.some.inj hx⟩
  obtain⟨γ₁,hγ₁⟩:=hex_γ₁;obtain⟨γ₂,hγ₂⟩:=hex_γ₂;let N:(α ⊕ β)->(α ⊕ β)->Prop:=λu v=>
   match u,v with
   | Sum.inl x,Sum.inr y=>o (x,y)=some γ₁\/o (x,y)=some γ₂
   | Sum.inr y,Sum.inl x=>o (x,y)=some γ₁\/o (x,y)=some γ₂
   | _,_=>False
  have vj:∀u v,N u v->N v u:=(by rintro (x|y) (x'|y') h<;>exact h);let r:α ⊕ β->Prop:=Relation.ReflTransGen N (Sum.inr b);have S:γ₁≠γ₂->¬r (Sum.inl a):=by
   intro A v9;have vs:∃k:ℕ,∃p:ℕ->α ⊕ β,p 0=Sum.inr b/\p k=Sum.inl a/\∀i < k,N (p i) (p (i+1)):=W9 v9;let k:=Nat.find vs;obtain⟨p,vp,vb,hp⟩:=Nat.find_spec vs;have V:∀i,i+2<=k->p (i+2)≠p i:=by
    intro i hi t;have hd:k - 2 < k:=(by omega);apply Nat.find_min vs hd;refine⟨λj=>if j<=i then p j else p (j+2),?_,?_,?_⟩
    {simp [vp]}
    {
 dsimp only
 split_ifs with hji;{have he:k - 2=i:=(by omega);have hf:i+2=k:=(by omega);rw [he,<- t,hf,vb]}
 {have:k - 2+2=k:=(by omega);rw [this,vb]}}
    {
 intro j hj
 by_cases P:j < i;{simp [show j<=i by omega,show j+1<=i by omega,hp j (by omega)]}
 {
 by_cases Y:j=i;{subst Y;have v6:¬j+1<=j:=(by omega);simp only [le_refl,↓reduceIte,v6];rw [<- t];exact hp (j+2) (by omega)}
 {have h3:¬j<=i:=(by omega);have v6:¬j+1<=i:=(by omega);simp only [h3,v6,↓reduceIte];have:j+1+2=(j+2)+1:=(by omega);rw [this];exact hp (j+2) (by omega)}}}
   have h4:∀i ≤ k,(i % 2=0->(∃y,p i=Sum.inr y)/\∀(hi:0 < i),∃x y,p (i - 1)=Sum.inl x/\p i=Sum.inr y/\o (x,y)=some γ₂)/\(i % 2=1->(∃x,p i=Sum.inl x)/\∃x y,p (i - 1)=Sum.inr y/\p i=Sum.inl x/\o (x,y)=some γ₁):=by
    intro i
    induction i with
    | zero=>
     intro _;refine⟨λ_=>⟨⟨b,vp⟩,λh0=>(Nat.lt_irrefl 0 h0).elim⟩,λP=>by omega⟩
    | succ i ihi=>
     intro ho;obtain⟨vt,vw⟩:=ihi (by omega);have s:=hp i (by omega);constructor
     {
 intro vz;have vd:i % 2=1:=(by omega);obtain⟨⟨x,v4⟩,T,U,v5,hpx₀,H⟩:=vw vd;have v3:T=x:=Sum.inl.inj (hpx₀.symm.trans v4);subst T;rw [v4] at s
 cases hpi1:p (i+1) with
 | inl x'=>rw [hpi1] at s;exact s.elim
 | inr y=>
  rw [hpi1] at s;have C:o (x,y)=some γ₂:=by
   rcases s with P|Y
   {
 exfalso;have v2:y=U:=vg x y U γ₁ P H;have v0:p (i - 1+2)=p (i - 1):=by
  have:i - 1+2=i+1:=(by omega);rw [this,hpi1,v5,v2]
 exact V (i - 1) (by omega) v0}
   {exact Y}
  exact⟨⟨y,rfl⟩,λ_=>⟨x,y,by simpa using v4,rfl,C⟩⟩}
     {
 intro vz;have v8:i % 2=0:=(by omega);obtain⟨⟨y,v1⟩,hprev⟩:=vt v8;rw [v1] at s
 cases hpi1:p (i+1) with
 | inr y'=>rw [hpi1] at s;exact s.elim
 | inl x=>
  rw [hpi1] at s;have C:o (x,y)=some γ₁:=by
   rcases s with P|Y;{exact P}
   {
 exfalso;rcases i with _|i'
 {have h6:y=b:=Sum.inr.inj (v1.symm.trans vp);subst h6;exact hγ₂ x Y}
 {
 obtain⟨T,U,v5,va,H⟩:=hprev (Nat.succ_pos i');have v2:U=y:=Sum.inr.inj (va.symm.trans v1);subst U;have v3:x=T:=vf x T y γ₂ Y H;have vo:p i'=Sum.inl T:=(by simpa using v5);have v0:p (i'+2)=p i':=by
  have:i'+2=i'+1+1:=(by omega);rw [this,hpi1,vo,v3]
 exact V i' (by omega) v0}}
  exact⟨⟨x,rfl⟩,x,y,by simpa using v1,rfl,C⟩}
   obtain⟨v7,vc⟩:=h4 k le_rfl;rcases Nat.mod_two_eq_zero_or_one k with hh|hg
   {obtain⟨⟨y,v1⟩,_⟩:=v7 hh;have:=vb.symm.trans v1;cases this};{obtain⟨_,x,y,_,v4,g⟩:=vc hg;have h7:x=a:=Sum.inl.inj (v4.symm.trans vb);subst h7;exact hγ₁ y g}
  let l:Fin D->Fin D:=λ γ=>if γ=γ₁ then γ₂ else if γ=γ₂ then γ₁ else γ;have F:QP l:=Wa γ₁ γ₂;let B:E'->Fin D:=λe=>if r (Sum.inl e.1.1)/\(q e=γ₁\/q e=γ₂) then l (q e) else q e;have w:∀e:E',(q e=γ₁\/q e=γ₂)->(r (Sum.inl e.1.1)↔r (Sum.inr e.1.2)):=by
   intro e g;have ve:o e.1=some γ₁\/o e.1=some γ₂:=(by dsimp only [o];rw [Qk e.2];rcases g with h|h<;>simp [h]);have vv:N (Sum.inl e.1.1) (Sum.inr e.1.2):=ve;exact⟨λh=>h.tail vv,λh=>h.tail (vj (Sum.inl e.1.1) (Sum.inr e.1.2) vv)⟩
  have vi:∀e₁ e₂:E',e₁≠e₂->e₁.1.1=e₂.1.1->B e₁≠B e₂:=by
   intro e₁ e₂ A t g;have G:=vl e₁ e₂ A t;dsimp only [B] at g;rw [<- t] at g
   by_cases hr:r (Sum.inl e₁.1.1);{simp only [hr,Z2] at g;have P:(if q e₁=γ₁\/q e₁=γ₂ then l (q e₁) else q e₁)=l (q e₁):=Wb γ₁ γ₂ (q e₁);have Y:(if q e₂=γ₁\/q e₂=γ₂ then l (q e₂) else q e₂)=l (q e₂):=Wb γ₁ γ₂ (q e₂);rw [P,Y] at g;exact G (F g)};{simp only [hr,false_and,↓reduceIte] at g;exact G g}
  have vh:∀e₁ e₂:E',e₁≠e₂->e₁.1.2=e₂.1.2->B e₁≠B e₂:=by
   intro e₁ e₂ A t g;have G:=vk e₁ e₂ A t;have hb:B e₁=if r (Sum.inr e₁.1.2)/\(q e₁=γ₁\/q e₁=γ₂) then l (q e₁) else q e₁:=by
    dsimp only [B]
    by_cases P:q e₁=γ₁\/q e₁=γ₂;{simp [P,w e₁ P]};{simp [P]}
   have ha:B e₂=if r (Sum.inr e₂.1.2)/\(q e₂=γ₁\/q e₂=γ₂) then l (q e₂) else q e₂:=by
    dsimp only [B]
    by_cases Y:q e₂=γ₁\/q e₂=γ₂;{simp [Y,w e₂ Y]};{simp [Y]}
   rw [hb,ha,<- t] at g
   by_cases hr:r (Sum.inr e₁.1.2);{simp only [hr,Z2] at g;have P:(if q e₁=γ₁\/q e₁=γ₂ then l (q e₁) else q e₁)=l (q e₁):=Wb γ₁ γ₂ (q e₁);have Y:(if q e₂=γ₁\/q e₂=γ₂ then l (q e₂) else q e₂)=l (q e₂):=Wb γ₁ γ₂ (q e₂);rw [P,Y] at g;exact G (F g)};{simp only [hr,false_and,↓reduceIte] at g;exact G g}
  have X:∀e:E',e.1.1=a->B e≠γ₁:=by
   intro e vu g;dsimp only [B] at g
   by_cases A:γ₁=γ₂
   {
 subst A;have hk:q e=γ₁:=by
  split_ifs at g with h;{exact h.2.elim id id};{exact g}
 have:o (a,e.1.2)=some γ₁:=by
  dsimp only [o];rw [<- vu,Qk e.2,hk]
 exact hγ₁ e.1.2 this}
   {
 have hc:¬r (Sum.inl e.1.1):=(by rw [vu];exact S A);simp only [hc,false_and,↓reduceIte] at g;have:o (a,e.1.2)=some γ₁:=by
  dsimp only [o];rw [<- vu,Qk e.2,g]
 exact hγ₁ e.1.2 this}
  have W:∀e:E',e.1.2=b->B e≠γ₁:=by
   intro e h5 g;have h8:r (Sum.inr e.1.2):=(by rw [h5]);have vy:q e≠γ₂:=by
    intro Y;have:o (e.1.1,b)=some γ₂:=by
     dsimp only [o];rw [<- h5,Qk e.2,Y]
    exact hγ₂ e.1.1 this
   dsimp only [B] at g
   by_cases P:q e=γ₁;{have h9:r (Sum.inl e.1.1):=(w e (Or.inl P)).mpr h8;simp only [h9,P,true_or,and_self,↓reduceIte,l] at g;exact vy (P.trans g.symm)};{have vx:¬(q e=γ₁\/q e=γ₂):=(by tauto);simp only [vx,and_false,↓reduceIte] at g;exact P g}
  let c:↑(insert (a,b) E')->Fin D:=λe=>if h:e.1∈E' then B ⟨e.1,h⟩ else γ₁;refine⟨c,?_,?_⟩
  {
 intro e₁ e₂ A t;dsimp only [c]
 by_cases n:e₁.1∈E'<;>by_cases m:e₂.1∈E';{rw [Qk n,Qk m];exact vi ⟨e₁.1,n⟩ ⟨e₂.1,m⟩ (λh=>A (Q4 (Q7 (λz:E'=>z.1) h))) t};{rw [Qk n,QD m];have L:e₂.1=(a,b):=(QM e₂.2).resolve_right m;exact X ⟨e₁.1,n⟩ (by rw [t,L])};{rw [QD n,Qk m];have M:e₁.1=(a,b):=(QM e₁.2).resolve_right n;exact(X ⟨e₂.1,m⟩ (by rw [<- t,M])).symm}
 {exfalso;have M:e₁.1=(a,b):=(QM e₁.2).resolve_right n;have L:e₂.1=(a,b):=(QM e₂.2).resolve_right m;exact A (Q4 (M.trans L.symm))}}
  {
 intro e₁ e₂ A t;dsimp only [c]
 by_cases n:e₁.1∈E'<;>by_cases m:e₂.1∈E';{rw [Qk n,Qk m];exact vh ⟨e₁.1,n⟩ ⟨e₂.1,m⟩ (λh=>A (Q4 (Q7 (λz:E'=>z.1) h))) t};{rw [Qk n,QD m];have L:e₂.1=(a,b):=(QM e₂.2).resolve_right m;exact W ⟨e₁.1,n⟩ (by rw [t,L])};{rw [QD n,Qk m];have M:e₁.1=(a,b):=(QM e₁.2).resolve_right n;exact(W ⟨e₂.1,m⟩ (by rw [<- t,M])).symm}
 {exfalso;have M:e₁.1=(a,b):=(QM e₁.2).resolve_right n;have L:e₂.1=(a,b):=(QM e₂.2).resolve_right m;exact A (Q4 (M.trans L.symm))}}
theorem Wd {α:Type*} [DecidableEq α] (F:Finset (Finset α)) (D:ℕ) (d:∀a∈F,#((F.erase a).filter (λb=>(a∩b).Nonempty))<=D) : ∃c:F->Fin (D+1),∀A B:F,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 have go:∀S:Finset (Finset α),S⊆F->∃c:S->Fin (D+1),∀A B:S,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro S
  induction S using Finset.induction_on with
  | empty=>
   intro _;exact⟨λa=>(Ql _ a.2).elim,λa=>(Ql _ a.2).elim⟩
  | @insert a S' ha ih=>
   intro m;have w:a∈F:=m (Qz a S');have o:S'⊆F:=(ZP a S').trans m;obtain⟨x,v⟩:=ih o;let i:=S'.filter (λb=>(a∩b).Nonempty);have g:i⊆(F.erase a).filter (λb=>(a∩b).Nonempty):=(by intro b y;obtain⟨u,e⟩:=I y;exact J ⟨Qf ⟨λh=>ha (h▸u),o u⟩,e⟩);have n:#i<=D:=(Q1 g).trans (d a w);let l:Finset (Fin (D+1)):=i.attach.image (λb=>x ⟨b.1,(I b.2).1⟩);have j:#l<#(univ:Finset (Fin (D+1))):=(by rw [QO,QZ];have:#l<=#i:=Zy.trans (by rw [Zm]);omega);obtain⟨γ,_,hγ⟩:=W3 j;let c:↑(insert a S')->Fin (D+1):=λA=>if h:A.1∈S' then x ⟨A.1,h⟩ else γ;refine⟨c,λA B hne e=>?_⟩;dsimp only [c]
   by_cases q:A.1∈S'<;>by_cases p:B.1∈S';{rw [Qk q,Qk p];exact v ⟨A.1,q⟩ ⟨B.1,p⟩ (λh=>hne (Q4 (Q7 (λz:S'=>z.1) h))) e};{rw [Qk q,QD p];have s:B.1=a:=(QM B.2).resolve_right p;have f:(a∩A.1).Nonempty:=(by obtain⟨z,r⟩:=e;rw [QV] at r;exact⟨z,R ⟨s▸r.2,r.1⟩⟩);intro k;apply hγ;rw [Z4];exact⟨⟨A.1,J ⟨q,f⟩⟩,QH _ _,k⟩};{rw [QD q,Qk p];have t:A.1=a:=(QM A.2).resolve_right q;have f:(a∩B.1).Nonempty:=(by obtain⟨z,r⟩:=e;rw [QV] at r;exact⟨z,R ⟨t▸r.1,r.2⟩⟩);intro k;apply hγ;rw [Z4];exact⟨⟨B.1,J ⟨p,f⟩⟩,QH _ _,k.symm⟩};{exfalso;have t:A.1=a:=(QM A.2).resolve_right q;have s:B.1=a:=(QM B.2).resolve_right p;exact hne (Q4 (t.trans s.symm))}
 exact go F (Subset.refl F)
lemma We {a b q:ℕ} (c:0 < q) (e:a<2*q) (d:b<2*q) (h:a % q=b % q):a=b\/a=b+q\/b=a+q:=by
 have j:=Nat.div_add_mod a q;have i:=Nat.div_add_mod b q;have g:a / q<=1:=Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul c).mpr (by omega));have f:b / q<=1:=Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul c).mpr (by omega));rcases Nat.le_one_iff_eq_zero_or_eq_one.mp g with hda|hda<;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp f with hdb|hdb<;>
  (rw [hda] at j;rw [hdb] at i;omega)
lemma Wf {n:ℕ} (b:2<=n) (a:n % 2=0) : ∃f:Fin n->Fin n->Fin n,(∀i j,f i j=f j i)/\(∀i j,i≠j->(f i j).1≠0)/\(∀i j k,i≠j->i≠k->j≠k->f i j≠f i k):=by
 let q:=n - 1;have c:0 < q:=(by omega);have o:q % 2=1:=(by omega);let f:Fin n->Fin n->Fin n:=λi j=>if i.1 < q/\j.1 < q then ⟨(i.1+j.1) % q+1,by have:=Nat.mod_lt (i.1+j.1) c;omega⟩
  else if i.1 < q then ⟨(2*i.1) % q+1,by have:=Nat.mod_lt (2*i.1) c;omega⟩
  else ⟨(2*j.1) % q+1,by have:=Nat.mod_lt (2*j.1) c;omega⟩
 refine⟨f,?_,?_,?_⟩
 {
 intro i j;dsimp only [f]
 by_cases l:i.1 < q<;>by_cases g:j.1 < q;{simp only [l,g,and_self,↓reduceIte,add_comm]};{simp only [l,g,and_true,and_false,↓reduceIte]};{simp only [l,g,and_true,and_false,↓reduceIte]}
 {have:i.1=q/\j.1=q:=(by omega);simp only [this.1,this.2]}}
 {
 intro i j _;dsimp only [f]
 split_ifs<;>simp}
 {
 intro i j k w v u m;have e:=Q7 Fin.val m;have s:i.1≠j.1:=λh=>w (Fin.ext h);have r:i.1≠k.1:=λh=>v (Fin.ext h);have p:j.1≠k.1:=λh=>u (Fin.ext h);dsimp only [f] at e
 by_cases l:i.1 < q
 {
 by_cases g:j.1 < q<;>by_cases t:k.1 < q;{simp only [l,g,t,and_self,↓reduceIte] at e;have d:(i.1+j.1) % q=(i.1+k.1) % q:=(by omega);have:=We c (by omega) (by omega) d;omega};{simp only [l,g,t,and_true,and_false,↓reduceIte] at e;have d:(i.1+j.1) % q=(2*i.1) % q:=(by omega);have:=We c (by omega) (by omega) d;omega};{simp only [l,g,t,and_true,and_false,↓reduceIte] at e;have d:(2*i.1) % q=(i.1+k.1) % q:=(by omega);have:=We c (by omega) (by omega) d;omega}
 {omega}}
 {have g:j.1 < q:=(by omega);have t:k.1 < q:=(by omega);simp only [l,false_and,↓reduceIte] at e;have d:(2*j.1) % q=(2*k.1) % q:=(by omega);have:=We c (by omega) (by omega) d;omega}}
theorem Wg {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (i:b∈L) (g:∀a∈L,2<=#a) (e:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (d:∀a∈L,a≠b->#a=2) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 have h9:2<=n:=(g b i).trans (by simpa using card_le_univ b);rcases Nat.mod_two_eq_zero_or_one n with vm|hc
 {
 obtain⟨f,vh,vs,vk⟩:=Wf h9 vm;let c:L->Fin n:=λA=>if hA:A.1=b then ⟨0,by omega⟩
  else
   let Y:=d A.1 A.2 hA;let X:=QX Y
   f X.choose X.choose_spec.choose
 have l:∀(A:L) (x y:Fin n),A.1≠b->x≠y->A.1={x,y}->c A=f x y:=by
  intro A x y p j o;dsimp only [c];rw [QD p];set X:=QX (d A.1 A.2 p);obtain⟨G,m⟩:=X.choose_spec.choose_spec;have M:({X.choose,X.choose_spec.choose}:Finset (Fin n))={x,y}:=m.symm.trans o;have v6:X.choose∈({x,y}:Finset (Fin n)):=M▸by simp
  have v5:X.choose_spec.choose∈({x,y}:Finset (Fin n)):=M▸by simp
  simp only [Q0,Q] at v6 v5;rcases v6 with h1|h1<;>rcases v5 with Y|Y
  {exact(G (h1.trans Y.symm)).elim};{exact congrArg₂ f h1 Y};{exact(congrArg₂ f h1 Y).trans (vh _ _)};{exact(G (h1.trans Y.symm)).elim}
 refine⟨c,λA B G hmeet=>?_⟩
 by_cases p:A.1=b;{have t:B.1≠b:=λh=>G (Q4 (p.trans h.symm));obtain⟨x,y,j,q⟩:=QX (d B.1 B.2 t);rw [show c A=⟨0,by omega⟩ by dsimp only [c];rw [Qk p],l B x y t j q];intro h0;exact vs x y j (Q7 Fin.val h0).symm}
 {
 by_cases t:B.1=b;{obtain⟨x,y,j,o⟩:=QX (d A.1 A.2 p);rw [show c B=⟨0,by omega⟩ by dsimp only [c];rw [Qk t],l A x y p j o];intro h0;exact vs x y j (Q7 Fin.val h0)}
 {
 obtain⟨x,hx⟩:=hmeet;obtain⟨vf,ve⟩:=K hx;obtain⟨y,hd,j,o⟩:∃y,y∈A.1/\x≠y/\A.1={x,y}:=by
  obtain⟨u,v,H,m⟩:=QX (d A.1 A.2 p);have Z:x=u\/x=v:=(by simpa [m] using vf);rcases Z with rfl|rfl
  {exact⟨v,by simp [m],H,m⟩};{exact⟨u,by simp [m],H.symm,by rw [m,pair_comm]⟩}
 obtain⟨z,S,v9,q⟩:∃z,z∈B.1/\x≠z/\B.1={x,z}:=by
  obtain⟨u,v,H,m⟩:=QX (d B.1 B.2 t);have Z:x=u\/x=v:=(by simpa [m] using ve);rcases Z with rfl|rfl
  {exact⟨v,by simp [m],H,m⟩};{exact⟨u,by simp [m],H.symm,by rw [m,pair_comm]⟩}
 have vd:y≠z:=λh=>G (Q4 (by rw [o,q,h]));rw [l A x y p j o,l B x z t v9 q];exact vk x y z j v9 vd}}}
 {
 let k:=#b;have ha:k<=n:=(by simpa [k] using card_le_univ b);let N:=k / 2;have vz:2*N < n:=(by omega);let D:Finset (Fin n):=(Icc 1 N).biUnion
  (λr=>if hr:r < n/\n - r < n then {⟨r,hr.1⟩,⟨n - r,hr.2⟩} else ∅)
 let C:Finset (Fin n):=if k % 2=1 then insert ⟨0,by omega⟩ D else D;have s:∀z:Fin n,z∈D↔(1<=z.1/\z.1<=N)\/(n - N<=z.1/\z.1 < n):=by
  intro z;simp only [D,Za,mem_Icc];constructor
  {
 rintro⟨r,⟨h8,h7⟩,hz⟩;have vr:r < n/\n - r < n:=⟨by omega,by omega⟩;rw [Qk vr,Q0,Q] at hz;rcases hz with rfl|rfl
 {exact Or.inl ⟨h8,h7⟩}
 {exact Or.inr ⟨by dsimp only;omega,by dsimp only;omega⟩}}
  {
 rintro (⟨h1,Y⟩|⟨h1,Y⟩)
 {refine⟨z.1,⟨h1,Y⟩,?_⟩;rw [Qk ⟨by omega,by omega⟩];simp}
 {refine⟨n - z.1,⟨by omega,by omega⟩,?_⟩;have vl:n - z.1 < n/\n - (n - z.1) < n:=⟨by omega,by omega⟩;rw [Qk vl];have v1:n - (n - z.1)=z.1:=(by omega);simp [Fin.ext_iff,v1]}}
 have v0:(⟨0,by omega⟩:Fin n)∉D:=(by rw [s];dsimp only;omega);have E:#D=2*N:=by
  have vn:((Icc 1 N):Set ℕ).PairwiseDisjoint
    (λr=>if hr:r < n/\n - r < n then ({⟨r,hr.1⟩,⟨n - r,hr.2⟩}:Finset (Fin n)) else ∅):=by
   intro vb vj va vi G;simp only [ZF,mem_Icc] at vj vi;have vv:vb < n/\n - vb < n:=⟨by omega,by omega⟩;have vu:va < n/\n - va < n:=⟨by omega,by omega⟩;dsimp only [Function.onFun];rw [Qk vv,Qk vu,Qm];intro z v3 v2;simp only [Q0,Q] at v3 v2;rcases v3 with rfl|rfl<;>rcases v2 with h|h<;>have hv:=Q7 Fin.val h<;>dsimp only at hv<;>omega
  rw [QI vn];have vg:∀r∈Icc 1 N,#(if hr:r < n/\n - r < n then ({⟨r,hr.1⟩,⟨n - r,hr.2⟩}:Finset (Fin n)) else ∅)=2:=(by intro r hr;simp only [mem_Icc] at hr;have vl:r < n/\n - r < n:=⟨by omega,by omega⟩;rw [Qk vl];exact Q6 (λh=>by have hv:=Q7 Fin.val h;dsimp only at hv;omega));rw [Qu rfl vg,Qi,Nat.card_Icc,Qj];omega
 have F:#C=#b:=by
  dsimp only [C]
  split_ifs with h1;{rw [QQ v0,E];omega};{rw [E];omega}
 have P:∀x y:Fin n,x≠y->(x.1+y.1) % n=0->(x∈C↔y∈C):=by
  intro x y j vq;have vt:x.1≠y.1:=λh=>j (Fin.ext h);have h5:x.1+y.1=n:=by
   have V:(x.1+y.1) % n=0 % n:=(by simpa using vq);have:=We (by omega:0 < n) (by omega) (by omega) V;omega
  have h6:x.1≠0:=(by omega);have h4:y.1≠0:=(by omega);have vc:∀z:Fin n,z.1≠0->(z∈C↔z∈D):=by
   intro z h3;dsimp only [C]
   split_ifs;{simp [Q0,Fin.ext_iff,h3]};{rfl}
  rw [vc x h6,vc y h4,s,s];omega
 have T:#(univ\b)=#(univ\C):=(by rw [Qh (QS _),Qh (QS _),F]);let v8:{x:Fin n // x∈b}≃{x:Fin n // x∈C}:=Fintype.equivOfCardEq (by simp only [Z8];exact F.symm);let v7:{x:Fin n // x∈univ\b}≃{x:Fin n // x∈univ\C}:=Fintype.equivOfCardEq (by simp only [Z8];exact T);let σfun:Fin n->Fin n:=λx=>if h:x∈b then (v8 ⟨x,h⟩).1 else (v7 ⟨x,Qg ⟨Qd _,h⟩⟩).1;have hσ_mem:∀x,σfun x∈C↔x∈b:=by
  intro x;dsimp only [σfun]
  split_ifs with h;{exact⟨λ_=>h,λ_=>(v8 ⟨x,h⟩).2⟩};{have hm:=(Q3 (v7 ⟨x,Qg ⟨Qd _,h⟩⟩).2).2;exact⟨λhB=>(hm hB).elim,λhb'=>(h hb').elim⟩}
 have hσ_inj:QP σfun:=by
  intro x y j
  by_cases hx:x∈b<;>by_cases hy:y∈b;{dsimp only [σfun] at j;rw [Qk hx,Qk hy] at j;exact Q7 Subtype.val (v8.injective (Q4 j))};{exfalso;have:=(hσ_mem x).mpr hx;rw [j,hσ_mem] at this;exact hy this};{exfalso;have:=(hσ_mem y).mpr hy;rw [<- j,hσ_mem] at this;exact hx this};{dsimp only [σfun] at j;rw [QD hx,QD hy] at j;exact Q7 Subtype.val (v7.injective (Q4 j))}
 let f:Fin n->Fin n->Fin n:=λx y=>⟨((σfun x).1+(σfun y).1) % n,Nat.mod_lt _ (by omega)⟩;let c:L->Fin n:=λA=>if hA:A.1=b then ⟨0,by omega⟩
  else
   let X:=QX (d A.1 A.2 hA)
   f X.choose X.choose_spec.choose
 have l:∀(A:L) (x y:Fin n),A.1≠b->x≠y->A.1={x,y}->c A=f x y:=by
  intro A x y p j o;dsimp only [c];rw [QD p];set X:=QX (d A.1 A.2 p);obtain⟨G,m⟩:=X.choose_spec.choose_spec;have M:({X.choose,X.choose_spec.choose}:Finset (Fin n))={x,y}:=m.symm.trans o;have v6:X.choose∈({x,y}:Finset (Fin n)):=M▸by simp
  have v5:X.choose_spec.choose∈({x,y}:Finset (Fin n)):=M▸by simp
  simp only [Q0,Q] at v6 v5;rcases v6 with h1|h1<;>rcases v5 with Y|Y
  {exact(G (h1.trans Y.symm)).elim};{exact congrArg₂ f h1 Y};{exact(congrArg₂ f h1 Y).trans (Fin.ext (by dsimp only [f];rw [add_comm]))};{exact(G (h1.trans Y.symm)).elim}
 refine⟨c,λA B G hmeet=>?_⟩
 by_cases p:A.1=b
 {
 have t:B.1≠b:=λh=>G (Q4 (p.trans h.symm));obtain⟨x,y,j,q⟩:=QX (d B.1 B.2 t);rw [show c A=⟨0,by omega⟩ by dsimp only [c];rw [Qk p],l B x y t j q];intro h0;have V:((σfun x).1+(σfun y).1) % n=0:=(Q7 Fin.val h0).symm;have W:x∈b↔y∈b:=(by rw [<- hσ_mem x,<- hσ_mem y];exact P (σfun x) (σfun y) (λh=>j (hσ_inj h)) V);obtain⟨z,hz⟩:=hmeet;obtain⟨U,S⟩:=K hz;rw [p] at U;rw [q,Q0,Q] at S;have vo:x∈b/\y∈b:=by
  rcases S with rfl|rfl;{exact⟨U,W.mp U⟩};{exact⟨W.mpr U,U⟩}
 have v4:B.1⊆B.1∩b:=(by intro w hw;rw [q,Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R ⟨by simp [q],by tauto⟩);have vy:2<=#(B.1∩b):=(by rw [<- d B.1 B.2 t];exact Q1 v4);have vw:=e B.1 B.2 b i t;omega}
 {
 by_cases t:B.1=b
 {
 obtain⟨x,y,j,o⟩:=QX (d A.1 A.2 p);rw [show c B=⟨0,by omega⟩ by dsimp only [c];rw [Qk t],l A x y p j o];intro h0;have V:((σfun x).1+(σfun y).1) % n=0:=Q7 Fin.val h0;have W:x∈b↔y∈b:=(by rw [<- hσ_mem x,<- hσ_mem y];exact P (σfun x) (σfun y) (λh=>j (hσ_inj h)) V);obtain⟨z,hz⟩:=hmeet;obtain⟨U,S⟩:=K hz;rw [t] at S;rw [o,Q0,Q] at U;have vo:x∈b/\y∈b:=by
  rcases U with rfl|rfl;{exact⟨S,W.mp S⟩};{exact⟨W.mpr S,S⟩}
 have v4:A.1⊆A.1∩b:=(by intro w hw;rw [o,Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R ⟨by simp [o],by tauto⟩);have vy:2<=#(A.1∩b):=(by rw [<- d A.1 A.2 p];exact Q1 v4);have vw:=e A.1 A.2 b i p;omega}
 {
 obtain⟨x,hx⟩:=hmeet;obtain⟨vf,ve⟩:=K hx;obtain⟨y,_,j,o⟩:∃y,y∈A.1/\x≠y/\A.1={x,y}:=by
  obtain⟨u,v,H,m⟩:=QX (d A.1 A.2 p);have Z:x=u\/x=v:=(by simpa [m] using vf);rcases Z with rfl|rfl
  {exact⟨v,by simp [m],H,m⟩};{exact⟨u,by simp [m],H.symm,by rw [m,pair_comm]⟩}
 obtain⟨z,_,v9,q⟩:∃z,z∈B.1/\x≠z/\B.1={x,z}:=by
  obtain⟨u,v,H,m⟩:=QX (d B.1 B.2 t);have Z:x=u\/x=v:=(by simpa [m] using ve);rcases Z with rfl|rfl
  {exact⟨v,by simp [m],H,m⟩};{exact⟨u,by simp [m],H.symm,by rw [m,pair_comm]⟩}
 have vd:y≠z:=λh=>G (Q4 (by rw [o,q,h]));rw [l A x y p j o,l B x z t v9 q];intro vx;have v1:=Q7 Fin.val vx;dsimp only [f] at v1;have:=We (by omega:0 < n) (by omega) (by omega) v1;have vp:(σfun y).1=(σfun z).1:=(by omega);exact vd (hσ_inj (Fin.ext vp))}}}
theorem Wh {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (w:b∈L) (o:∀a∈L,2<=#a) (t:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:Finset (Finset (Fin n))) (q:f⊆(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (d:∀a∈f,Disjoint a b) (i:∀a₁∈f,∀a₂∈f,a₁≠a₂->Disjoint a₁ a₂) (m:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\f)->Fin k) (g:∀A B,A≠B->(A.1∩B.1).Nonempty->m A≠m B) (v:k+1<=n) (M:Fin k->Finset (Fin n×Fin n)) (C:∀c,M c⊆(b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)) (j:∀c,∀e₁∈M c,∀e₂∈M c,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2) (l:∀c,∀e∈M c,(∀A,m A=c->e.1∉A.1)/\(∀A,m A=c->e.2∉A.1)) (u:∀c₁ c₂,c₁≠c₂->Disjoint (M c₁) (M c₂)) (s:∀x∈b,#((((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)) \ univ.biUnion M).filter (λe=>e.1=x))<=n - 1 - k) (r:∀y∈univ\b,#((((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)) \ univ.biUnion M).filter (λe=>e.2=y))<=n - 1 - k) :
 ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:Finset (Fin n):=univ\b;let LU:Finset (Finset (Fin n)):=(L.erase b).filter (λa=>2<=#(a∩U));let vg:Finset (Finset (Fin n)):=LU\f;let F:ℕ:=n - 1 - k;have hk:1+k+F=n:=(by omega);let G:Finset (Fin n×Fin n):=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);have N:∀p,p∈G↔p.1∈b/\p.2∈U/\({p.1,p.2}:Finset (Fin n))∈L:=(by intro p;simp [G,ZD,and_assoc]);have W:Disjoint b U:=QL;have H:∀x∈b,∀y∈U,x≠y:=λx hx y hy h=>Q8 W hx (h▸hy);have vk:∀a∈L,a≠b->a∉LU->∃x∈b,∃y∈U,a={x,y}:=by
  intro a ha vl vc;have hj:#(a∩U)<=1:=(by have:¬2<=#(a∩U):=λh2=>vc (J ⟨Qf ⟨vl,ha⟩,h2⟩);omega);have hg:#(a∩b)<=1:=t a ha b w vl;have hf:#(a∩b)+#(a∩U)=#a:=by
   have v1:(a∩b)∪(a∩U)=a:=by
    ext z;simp only [QT,QV,U,Zj,Qd,Z2]
    by_cases h8:z∈b<;>tauto
   have vt:Disjoint (a∩b) (a∩U):=QA λz h1 h2=>Q8 W (K h1).2 (K h2).2;rw [<- QN vt,v1]
  have hl:=o a ha;obtain⟨x,hx⟩:=Qr (by omega:#(a∩b)=1);obtain⟨y,hy⟩:=Qr (by omega:#(a∩U)=1);refine⟨x,(K (hx▸Qe x)).2,y,(K (hy▸Qe y)).2,?_⟩;ext z;have v1:z∈a↔z∈a∩b\/z∈a∩U:=by
   simp only [QV,U,Zj,Qd,Z2]
   by_cases h8:z∈b<;>tauto
  rw [v1,hx,hy];simp
 let h7:Finset (Fin n×Fin n):=univ.biUnion M;let G':Finset (Fin n×Fin n):=G\h7;have v9:∀x:Fin n,#(G'.filter (λe=>e.1=x))<=F:=by
  intro x
  by_cases vi:x∈b;{exact s x vi}
  {
 have v3:G'.filter (λe=>e.1=x)=∅:=by
  ext e;simp only [G',Qp,Zj,Ql,iff_false];rintro⟨⟨vs,_⟩,rfl⟩;exact vi ((N e).mp vs).1
 rw [v3];simp}
 have v8:∀y:Fin n,#(G'.filter (λe=>e.2=y))<=F:=by
  intro y
  by_cases vh:y∈U;{exact r y vh}
  {
 have v3:G'.filter (λe=>e.2=y)=∅:=by
  ext e;simp only [G',Qp,Zj,Ql,iff_false];rintro⟨⟨vs,_⟩,rfl⟩;exact vh ((N e).mp vs).2.1
 rw [v3];simp}
 obtain⟨vf,vv,vu⟩:=Wc G' F v9 v8;have E:∀a∈L,a≠b->a∉LU->∃p∈G,a={p.1,p.2}:=(by intro a ha vl vc;obtain⟨x,vi,y,vh,vz⟩:=vk a ha vl vc;exact⟨(x,y),(N (x,y)).mpr ⟨vi,vh,vz▸ha⟩,vz⟩);let c:L->Fin n:=λA=>if h1:A.1=b\/A.1∈f then ⟨0,by omega⟩
  else if h2:A.1∈vg then ⟨1+(m ⟨A.1,h2⟩).1,by have:=(m ⟨A.1,h2⟩).isLt;omega⟩
  else
   have v5:A.1≠b:=λh=>h1 (Or.inl h);have v0:A.1∉LU:=λh=>h2 (Qg ⟨h,λhI=>h1 (Or.inr hI)⟩);let p:=(E A.1 A.2 v5 v0).choose;let vj:=(E A.1 A.2 v5 v0).choose_spec.1
   if h3:∃D:Fin k,p∈M D then ⟨1+h3.choose.1,by have:=h3.choose.isLt;omega⟩
   else
    let V:p∈G':=Qg ⟨vj,λhM=>by
     obtain⟨D,_,vb⟩:=Z0 hM;exact h3 ⟨D,vb⟩⟩
    ⟨1+k+(vf ⟨p,V⟩).1,by have:=(vf ⟨p,V⟩).isLt;omega⟩
 have v7:∀A:L,((A.1=b\/A.1∈f)/\(c A).1=0)\/(∃h2:A.1∈vg,(c A).1=1+(m ⟨A.1,h2⟩).1/\(c A).1<=k)\/(∃p∈G,A.1={p.1,p.2}/\∃D:Fin k,p∈M D/\(c A).1=1+D.1/\(c A).1<=k)\/(∃p,∃V:p∈G',A.1={p.1,p.2}/\(c A).1=1+k+(vf ⟨p,V⟩).1):=by
  intro A
  by_cases h1:A.1=b\/A.1∈f;{exact Or.inl ⟨h1,by dsimp only [c];rw [Qk h1]⟩}
  {
 by_cases h2:A.1∈vg
 {
 refine Or.inr (Or.inl ⟨h2,?_,?_⟩)
 {dsimp only [c];rw [QD h1,Qk h2]}
 {dsimp only [c];rw [QD h1,Qk h2];dsimp only;have:=(m ⟨A.1,h2⟩).isLt;omega}}
 {
 have v5:A.1≠b:=λh=>h1 (Or.inl h);have v0:A.1∉LU:=λh=>h2 (Qg ⟨h,λhI=>h1 (Or.inr hI)⟩);set p:=(E A.1 A.2 v5 v0).choose;have vj:p∈G:=(E A.1 A.2 v5 v0).choose_spec.1;have vn:A.1={p.1,p.2}:=(E A.1 A.2 v5 v0).choose_spec.2
 by_cases h3:∃D:Fin k,p∈M D
 {
 refine Or.inr (Or.inr (Or.inl ⟨p,vj,vn,h3.choose,h3.choose_spec,?_,?_⟩))
 {dsimp only [c];rw [QD h1,QD h2,Qk h3]}
 {dsimp only [c];rw [QD h1,QD h2,Qk h3];dsimp only;have:=h3.choose.isLt;omega}}
 {
 have V:p∈G':=Qg ⟨vj,λhM=>by
  obtain⟨D,_,vb⟩:=Z0 hM;exact h3 ⟨D,vb⟩⟩
 refine Or.inr (Or.inr (Or.inr ⟨p,V,vn,?_⟩));dsimp only [c];rw [QD h1,QD h2,QD h3]}}}
 have T:∀(X Y:L) (hX:X.1∈vg) (p:Fin n×Fin n) (_hpG:p∈G)
   (vr:Y.1={p.1,p.2}) (D:Fin k) (vb:p∈M D),
   m ⟨X.1,hX⟩=D->(X.1∩Y.1).Nonempty->False:=by
  intro X Y hX p _ vr D vb v4 hm;have vm:=l D p vb;obtain⟨z,hz⟩:=hm;obtain⟨vy,vx⟩:=K hz;rw [vr,Q0,Q] at vx;rcases vx with hc|h9
  {exact vm.1 ⟨X.1,hX⟩ v4 (hc▸vy)};{exact vm.2 ⟨X.1,hX⟩ v4 (h9▸vy)}
 refine⟨c,λA B hne hmeet hcol=>?_⟩;have hi:=Q7 Fin.val hcol;rcases v7 A with ⟨hA1,hAv⟩|⟨hA2,hAv,hAle⟩|⟨pA,hpAG,hAeq,cA,hpAM,hAv,hAle⟩|⟨pA,hpAG',hAeq,hAv⟩<;>
  rcases v7 B with ⟨hh,vw⟩|⟨h6,vw,h0⟩|⟨pB,vp,Z,cB,vo,vw,h0⟩|⟨pB,v2,Z,vw⟩
 {
 rcases hA1 with v5|hAI<;>rcases hh with h4|h5;{exact hne (Q4 (v5.trans h4.symm))};{have hd:=ZN (d B.1 h5);rw [v5,inter_comm,hd] at hmeet;exact ZO hmeet};{have hd:=ZN (d A.1 hAI);rw [h4,hd] at hmeet;exact ZO hmeet}
 {have hd:=ZN (i A.1 hAI B.1 h5 (λh=>hne (Q4 h)));rw [hd] at hmeet;exact ZO hmeet}}
 {omega};{omega};{omega};{omega};{exact g ⟨A.1,hA2⟩ ⟨B.1,h6⟩ (λh=>hne (Q4 (Q7 (λz:vg=>z.1) h))) hmeet (Fin.ext (by omega))};{exact T A B hA2 pB vp Z cB vo (Fin.ext (by omega)) hmeet};{omega};{omega};{exact T B A h6 pA hpAG hAeq cA hpAM (Fin.ext (by omega)) (by rw [inter_comm];exact hmeet)}
 {
 have v4:cA=cB:=Fin.ext (by omega);have va:pA≠pB:=λh=>hne (Q4 (hAeq.trans (h▸Z.symm)));have v6:=j cA pA hpAM pB (v4▸vo) va;obtain⟨z,hz⟩:=hmeet;obtain⟨S,P⟩:=K hz;rw [hAeq,Q0,Q] at S;rw [Z,Q0,Q] at P;have ve:=(N pA).mp hpAG;have vd:=(N pB).mp vp;rcases S with S|S<;>rcases P with P|P
 {exact v6.1 (S.symm.trans P)};{exact H pA.1 ve.1 pB.2 vd.2.1 (S.symm.trans P)};{exact H pB.1 vd.1 pA.2 ve.2.1 (P.symm.trans S)}
 {exact v6.2 (S.symm.trans P)}}
 {omega};{omega};{omega};{omega}
 {
 have va:pA≠pB:=λh=>hne (Q4 (hAeq.trans (h▸Z.symm)));have vq:vf ⟨pA,hpAG'⟩=vf ⟨pB,v2⟩:=Fin.ext (by omega);obtain⟨z,hz⟩:=hmeet;obtain⟨S,P⟩:=K hz;rw [hAeq,Q0,Q] at S;rw [Z,Q0,Q] at P;have ve:=(N pA).mp (Q3 hpAG').1;have vd:=(N pB).mp (Q3 v2).1;rcases S with S|S<;>rcases P with P|P
 {exact vv ⟨pA,hpAG'⟩ ⟨pB,v2⟩ (λhe=>va (Q7 Subtype.val he)) (S.symm.trans P) vq};{exact H pA.1 ve.1 pB.2 vd.2.1 (S.symm.trans P)};{exact H pB.1 vd.1 pA.2 ve.2.1 (P.symm.trans S)}
 {exact vu ⟨pA,hpAG'⟩ ⟨pB,v2⟩ (λhe=>va (Q7 Subtype.val he)) (S.symm.trans P) vq}}
theorem Wi {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (V:b∈L) (C:∀a∈L,2<=#a) (o:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (S:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (g:Finset (Finset (Fin n))) (q:g⊆(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (d:∀a∈g,Disjoint a b) (v:∀a₁∈g,∀a₂∈g,a₁≠a₂->Disjoint a₁ a₂) (r:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\g)->Fin k) (t:∀A B,A≠B->(A.1∩B.1).Nonempty->r A≠r B) (T:k+1<=n) (P:Fin k->Finset (Fin n×Fin n)) (N:∀c,P c⊆(b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)) (l:∀c,∀e₁∈P c,∀e₂∈P c,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2) (m:∀c,∀e∈P c,(∀A,r A=c->e.1∉A.1)/\(∀A,r A=c->e.2∉A.1)) (H:∀c₁ c₂,c₁≠c₂->Disjoint (P c₁) (P c₂)) (D:∀x∈b,#((((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)) \ univ.biUnion P).filter (λe=>e.1=x))<=n - 1 - k) (E:∀c:Fin k,
 let U:=univ\b;
 let LU':=((L.erase b).filter (λa=>2<=#(a∩U)))\g;
 let classC:=(LU'.attach.filter (λA=>r A=c)).image Subtype.val;
 k+#(classC.biUnion (λa=>a∩b))<#b+#(classC.biUnion (λa=>a∩U))+1) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:Finset (Fin n):=univ\b;let u:ℕ:=#U;let LU:Finset (Finset (Fin n)):=(L.erase b).filter (λa=>2<=#(a∩U));let LU':Finset (Finset (Fin n)):=LU\g;have p0:#b+u=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U,u];omega);let F:ℕ:=n - 1 - k;let G:Finset (Fin n×Fin n):=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);have vn:∀p,p∈G↔p.1∈b/\p.2∈U/\({p.1,p.2}:Finset (Fin n))∈L:=(by intro p;simp [G,ZD,and_assoc]);have vd:Disjoint b U:=QL;have v2:∀x∈b,∀y∈U,x≠y:=λx hx y hy h=>Q8 vd hx (h▸hy);have gi:∀a∈L,a≠b->a∉LU->∃x∈b,∃y∈U,a={x,y}:=by
  intro a ha gj tw;have ss:#(a∩U)<=1:=(by have:¬2<=#(a∩U):=λh2=>tw (J ⟨Qf ⟨gj,ha⟩,h2⟩);omega);have sh:#(a∩b)<=1:=o a ha b V gj;have vq:#(a∩b)+#(a∩U)=#a:=by
   have hj:(a∩b)∪(a∩U)=a:=by
    ext z;simp only [QT,QV,U,Zj,Qd,Z2]
    by_cases s4:z∈b<;>tauto
   have t4:Disjoint (a∩b) (a∩U):=QA λz h1 h2=>Q8 vd (K h1).2 (K h2).2;rw [<- QN t4,hj]
  have ty:=C a ha;obtain⟨x,hx⟩:=Qr (by omega:#(a∩b)=1);obtain⟨y,hy⟩:=Qr (by omega:#(a∩U)=1);refine⟨x,(K (hx▸Qe x)).2,y,(K (hy▸Qe y)).2,?_⟩;ext z;have hj:z∈a↔z∈a∩b\/z∈a∩U:=by
   simp only [QV,U,Zj,Qd,Z2]
   by_cases s4:z∈b<;>tauto
  rw [hj,hx,hy];simp
 let Ty:Fin n->Finset (Finset (Fin n)):=λy=>LU'.filter (λa=>y∈a/\(a∩b).Nonempty);let Sy:Fin n->Finset (Finset (Fin n)):=λy=>LU'.filter (λa=>y∈a/\Disjoint a b);have hv:∀y∈U,#(Ty y)+#(Sy y)<=u - 1:=by
  intro y v4;have vr:Disjoint (Ty y) (Sy y):=QA λa h1 h2=>ZT.mpr (I h1).2.2 (I h2).2.2;rw [<- QN vr];have vk:∀a∈Ty y∪Sy y,∃w∈U.erase y,w∈a:=by
   intro a ha;have vs:a∈LU'/\y∈a:=(by rcases Zq ha with h|h<;>exact⟨(I h).1,(I h).2.1⟩);have h2:2<=#(a∩U):=(I (Q3 vs.1).1).2;have gt:y∈a∩U:=R ⟨vs.2,v4⟩;have tm:0<#((a∩U).erase y):=(by rw [Q9 gt];omega);obtain⟨w,hw⟩:=Qb tm;obtain⟨gx,gy⟩:=O hw;obtain⟨sc,sd⟩:=K gy;exact⟨w,Qf ⟨gx,sd⟩,sc⟩
  let kc:Finset (Fin n)->Fin n:=λa=>if h:a∈Ty y∪Sy y then (vk a h).choose else y;have kw:QR kc ((Ty y∪Sy y:Finset _):Set _):=by
   intro a₁ vg a₂ vf v9;have v1:a₁∈Ty y∪Sy y:=ZF.mp vg;have v6:a₂∈Ty y∪Sy y:=ZF.mp vf;by_contra v8;dsimp only [kc] at v9;rw [Qk v1,Qk v6] at v9;set w:=(vk a₁ v1).choose;have tl:=(vk a₁ v1).choose_spec;have se:=(vk a₂ v6).choose_spec;have sr:w∈a₁:=tl.2;have sq:w∈a₂:=v9▸se.2;have gx:w≠y:=(O tl.1).1;have sw:y∈a₁:=(by rcases Zq v1 with h|h<;>exact(I h).2.1);have sv:y∈a₂:=(by rcases Zq v6 with h|h<;>exact(I h).2.1);have tz:a₁∈L:=by
    rcases Zq v1 with h|h<;>
     exact(O (I (Q3 (I h).1).1).1).2
   have tx:a₂∈L:=by
    rcases Zq v6 with h|h<;>
     exact(O (I (Q3 (I h).1).1).1).2
   have v5:({w,y}:Finset (Fin n))⊆a₁∩a₂:=(by intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact R (by tauto));have g3:2<=#(a₁∩a₂):=(Q6 gx).symm▸Q1 v5;have kv:=o a₁ tz a₂ tx v8;omega
  calc #(Ty y∪Sy y)=#((Ty y∪Sy y).image kc):=(QF kw).symm
    _<=#(U.erase y):=Q1 (λw hw=>by
        obtain⟨a,ha,rfl⟩:=Q2 hw
        dsimp only [kc];rw [Qk ha];exact(vk a ha).choose_spec.1)
    _=u - 1:=Q9 v4
 have hd:∀y∈U,#(G.filter (λp=>p.2=y))+#(Ty y)=#b:=by
  intro y v4;let vc:=b.filter (λx=>(x,y)∉G);let kb:=b.filter (λx=>(x,y)∈G);have vq:=ZK (s:=b) (λx=>(x,y)∈G);have tc:#kb=#(G.filter (λp=>p.2=y)):=by
   rw [<- QF (f:=λx=>(x,y)) (λ_ _ _ _ h=>(Qa h).1)]
   congr 1;ext ⟨x,y'⟩
   simp only [kb,Z4,Qp,vn];constructor
   {rintro⟨x',⟨h3,_,_,hL⟩,hpair⟩;rcases Qa hpair with ⟨rfl,rfl⟩;exact⟨⟨h3,v4,hL⟩,rfl⟩};{rintro⟨⟨h3,gu,hL⟩,rfl⟩;exact⟨x,⟨h3,h3,gu,hL⟩,rfl⟩}
  have tv:#vc=#(Ty y):=by
   have v3:∀x∈vc,∃a∈Ty y,x∈a:=by
    intro x hx;have vb:x∈b:=(I hx).1;have gz:(x,y)∉G:=(I hx).2;have sb:x≠y:=v2 x vb y v4;obtain⟨e,sl,ga,gs⟩:=S x y sb;have sk:e≠b:=λh=>Q8 vd (h▸gs) v4;have ts:e∈LU:=by
     by_contra gf;obtain⟨x',tk,y',tf,v9⟩:=gi e sl sk gf;have ti:x=x':=(by have:x∈({x',y'}:Finset (Fin n)):=v9▸ga;simp only [Q0,Q] at this;exact this.resolve_right (v2 x vb y' tf));have td:y=y':=(by have:y∈({x',y'}:Finset (Fin n)):=v9▸gs;simp only [Q0,Q] at this;exact this.resolve_left (v2 x' tk y v4).symm);exact gz ((vn (x,y)).mpr ⟨vb,v4,by rwa [ti,td,<- v9]⟩)
    have gh:e∉g:=λhI0=>Q8 (d e hI0) ga vb;refine⟨e,J ⟨Qg ⟨ts,gh⟩,gs,⟨x,R ⟨ga,vb⟩⟩⟩,ga⟩
   let vv:Fin n->Finset (Fin n):=λx=>if h:x∈vc then (v3 x h).choose else ∅;apply card_bij (λx _=>vv x)
   {intro x hx;dsimp only [vv];rw [Qk hx];exact(v3 x hx).choose_spec.1}
   {
 intro kq hg gm k4 v9;dsimp only [vv] at v9;rw [Qk hg,Qk k4] at v9;set a:=(v3 kq hg).choose;have t7:=(v3 kq hg).choose_spec;have ty:=(v3 gm k4).choose_spec;have g1:a∈L:=(O (I (Q3 (I t7.1).1).1).1).2;have gj:a≠b:=(O (I (Q3 (I t7.1).1).1).1).1;by_contra v8;have v5:({kq,gm}:Finset (Fin n))⊆a∩b:=by
  intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
  {exact R ⟨t7.2,(I hg).1⟩};{exact R ⟨v9▸ty.2,(I k4).1⟩}
 have g3:2<=#(a∩b):=(Q6 v8).symm▸Q1 v5;have kv:=o a g1 b V gj;omega}
   {
 intro a ha;obtain⟨vs,s9,⟨x,kt⟩⟩:=I ha;obtain⟨tj,vb⟩:=K kt;have vw:x∈vc:=by
  refine J ⟨vb,λhxG=>?_⟩;have ge:({x,y}:Finset (Fin n))∈L:=((vn (x,y)).mp hxG).2.2;have g1:a∈L:=(O (I (Q3 vs).1).1).2;have g0:3<=#a:=(by have h2:=(I (Q3 vs).1).2;have gv:x∉a∩U:=λhxU=>Q8 vd vb (K hxU).2;have v5:insert x (a∩U)⊆a:=Zg tj Zu;have:=Q1 v5;rw [QQ gv] at this;omega);have v8:a≠{x,y}:=λh=>by rw [h,Q6 (v2 x vb y v4)] at g0;omega
  have v5:({x,y}:Finset (Fin n))⊆a∩{x,y}:=(by intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact R (by simp [tj,s9]));have g3:2<=#(a∩{x,y}):=(Q6 (v2 x vb y v4)).symm▸Q1 v5;have kv:=o a g1 {x,y} ge v8;omega
 refine⟨x,vw,?_⟩;dsimp only [vv];rw [Qk vw];set a':=(v3 x vw).choose;have gr:=(v3 x vw).choose_spec;have sn:y∈a':=(I gr.1).2.1;have s0:a'∈L:=(O (I (Q3 (I gr.1).1).1).1).2;have g1:a∈L:=(O (I (Q3 vs).1).1).2;by_contra v8;have v5:({x,y}:Finset (Fin n))⊆a'∩a:=(by intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact R (by tauto));have g3:2<=#(a'∩a):=(Q6 (v2 x vb y v4)).symm▸Q1 v5;have kv:=o a' s0 a g1 v8;omega}
  change #kb+#vc=#b at vq;omega
 let classC:Fin k->Finset (Finset (Fin n)):=λc=>(LU'.attach.filter (λA=>r A=c)).image Subtype.val;let Y:Fin k->Finset (Fin n):=λc=>(classC c).biUnion (λa=>a∩U);let k3:Fin k->Finset (Fin n):=λc=>(classC c).biUnion (λa=>a∩b);have k9:∀c:Fin k,Y c⊆U:=λc z hz=>by
  obtain⟨_,_,h2⟩:=Z0 hz;exact(K h2).2
 have k5:∀(c:Fin k) (x:Fin n),x∈b->(x∈k3 c↔∃A:LU',r A=c/\x∈A.1):=by
  intro c x vb;constructor
  {intro hx;obtain⟨a,ha,kt⟩:=Z0 hx;obtain⟨A,hA,rfl⟩:=Q2 ha;exact⟨A,(I hA).2,(K kt).1⟩};{rintro⟨A,h7,gw⟩;exact Z1 ⟨A.1,Qw ⟨A,J ⟨QH _ _,h7⟩,rfl⟩,R ⟨gw,vb⟩⟩}
 have vi:∀(c:Fin k) (y:Fin n),y∈U->(y∈Y c↔∃A:LU',r A=c/\y∈A.1):=by
  intro c y v4;constructor
  {intro hy;obtain⟨a,ha,te⟩:=Z0 hy;obtain⟨A,hA,rfl⟩:=Q2 ha;exact⟨A,(I hA).2,(K te).1⟩};{rintro⟨A,h7,kh⟩;exact Z1 ⟨A.1,Qw ⟨A,J ⟨QH _ _,h7⟩,rfl⟩,R ⟨kh,v4⟩⟩}
 let v7:Fin n->ℕ:=λy=>(#b - #(Ty y)) - F;have t3:∀j ≤ k,∃M:Fin k->Finset (Fin n×Fin n),(∀c,P c⊆M c)/\(∀c,M c⊆G)/\(∀c,j<=c.1->M c=P c)/\(∀c,∀e₁∈M c,∀e₂∈M c,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2)/\(∀c,∀e∈M c,(∀A,r A=c->e.1∉A.1)/\(∀A,r A=c->e.2∉A.1))/\(∀c₁ c₂,c₁≠c₂->Disjoint (M c₁) (M c₂))/\(∀y∈U,min (v7 y) (#(univ.filter (λc:Fin k=>(c.1 < j/\y∉Y c)\/(j<=c.1/\∃x,(x,y)∈P c))))<=#(univ.filter (λc:Fin k=>∃x,(x,y)∈M c))):=by
  intro j
  induction j with
  | zero=>
   intro _;refine⟨P,λ_=>Subset.refl _,N,λ_ _=>rfl,l,m,H,?_⟩;intro y _;have v9:univ.filter (λc:Fin k=>(c.1<0/\y∉Y c)\/(0<=c.1/\∃x,(x,y)∈P c)) =
     univ.filter (λc:Fin k=>∃x,(x,y)∈P c):=by
    ext c;simp
   rw [v9];exact Nat.min_le_right _ _
  | succ j ih=>
   intro sz;obtain⟨M,t8,gl,ke,vl,h6,vm,ho⟩:=ih (by omega);let X:Fin k:=⟨j,by omega⟩;have hq:M X=P X:=ke X (le_refl j);let kd:Finset (Fin k):=univ.erase X;let hf:Finset (Fin n×Fin n):=kd.biUnion M;let Z:Fin n->ℕ:=λy=>#(univ.filter (λc:Fin k=>∃x,(x,y)∈M c));let kf:Finset (Fin n):=(U\Y X).filter (λy=>(∀x,(x,y)∉P X)/\Z y < v7 y);have kk:∀W⊆kf,∃v0:Finset (Fin n×Fin n),P X⊆v0/\v0⊆G/\Disjoint v0 hf/\(∀e₁∈v0,∀e₂∈v0,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2)/\(∀e∈v0,(∀A,r A=X->e.1∉A.1)/\(∀A,r A=X->e.2∉A.1))/\(∀y∈W,∃x,(x,y)∈v0)/\v0.image Qv=(P X).image Qv∪W/\#v0=#(P X)+#W:=by
    intro W
    induction W using Finset.induction_on with
    | empty=>
     intro _;have ky:Disjoint (P X) hf:=(by rw [disjoint_biUnion_right];intro c hc;have v8:X≠c:=(O hc).1.symm;exact hq▸vm X c v8);exact⟨P X,Subset.refl _,N X,ky,l X,m X,λ_ h=>(Ql _ h).elim,by simp,by simp⟩
    | @insert y W' hyW' ihW=>
     intro hl;obtain⟨v0,vy,hn,ve,hm,h5,vt,h9,h4⟩:=ihW ((ZP y W').trans hl);have g8:y∈kf:=hl (Qz y W');obtain⟨g9,g7,sp⟩:=I g8;obtain⟨v4,kg⟩:=Q3 g9;let vc:Finset (Fin n):=b.filter (λx=>(x,y)∉G);let vp:Finset (Fin n):=kd.biUnion (λc=>((M c).filter (λe=>e.2=y)).image Qq);let g4:Finset (Fin n):=vc∪vp∪k3 X∪v0.image Qq;have t5:#vc=#(Ty y):=by
      have vq:=ZK (s:=b) (λx=>(x,y)∈G);have si:#(b.filter (λx=>(x,y)∈G))=#(G.filter (λp=>p.2=y)):=by
       rw [<- QF (f:=λx=>(x,y)) (λ_ _ _ _ h=>(Qa h).1)]
       congr 1;ext ⟨x,y'⟩
       simp only [Z4,Qp,vn];constructor
       {rintro⟨x',⟨h3,_,_,hL⟩,hpair⟩;rcases Qa hpair with ⟨rfl,rfl⟩;exact⟨⟨h3,v4,hL⟩,rfl⟩};{rintro⟨⟨h3,gu,hL⟩,rfl⟩;exact⟨x,⟨h3,h3,gu,hL⟩,rfl⟩}
      have su:=hd y v4;change #(b.filter (λx=>(x,y)∈G))+#vc=#b at vq;omega
     have gp:#vp<=Z y:=by
      have gb:vp⊆(univ.filter (λc:Fin k=>∃x,(x,y)∈M c)).biUnion
        (λc=>((M c).filter (λe=>e.2=y)).image Qq):=by
       intro x hx;obtain⟨c,_,gn⟩:=Z0 hx;obtain⟨e,he,rfl⟩:=Q2 gn;obtain⟨tr,sj⟩:=I he;exact Z1 ⟨c,J ⟨Qd _,⟨e.1,by rwa [<- sj]⟩⟩,gn⟩
      calc #vp
          <=∑c∈univ.filter (λc:Fin k=>∃x,(x,y)∈M c),
              #(((M c).filter (λe=>e.2=y)).image Qq):=
            (Q1 gb).trans Zz
        _<=∑_c∈univ.filter (λc:Fin k=>∃x,(x,y)∈M c),1:=by
            refine QB λc _=>?_;refine Zy.trans (Zp.mpr λe₁ vg e₂ vf=>?_);by_contra v8;exact(vl c e₁ (I vg).1 e₂ (I vf).1 v8).2
              ((I vg).2.trans (I vf).2.symm)
        _=Z y:=by simp [Z]
     have ka:(P X).image Qv⊆U\Y X:=(by intro z hz;obtain⟨e,kl,rfl⟩:=Q2 hz;have tt:=(vn e).mp (N X kl);refine Qg ⟨tt.2.1,λhzUcov=>?_⟩;obtain⟨A,h7,s7⟩:=(vi X e.2 tt.2.1).mp hzUcov;exact(m X e kl).2 A h7 s7);have k0:Disjoint ((P X).image Qv) (insert y W'):=(by rw [Qm];intro z s6 s5;obtain⟨e,kl,rfl⟩:=Q2 s6;have g6:=hl s5;exact(I g6).2.1 e.1 kl);have k1:#((P X).image Qv)=#(P X):=(by rw [QF];intro e₁ vg e₂ vf v9;by_contra v8;exact(l X e₁ vg e₂ vf v8).2 v9);have ko:#(P X)+#W'+1<=#(U\Y X):=(by have kj:(P X).image Qv∪insert y W'⊆U\Y X:=QY ka (λz hz=>(I (hl hz)).1);have kz:=Q1 kj;rw [QN k0,k1,QQ hyW'] at kz;omega);have gk:#(U\Y X)+#(Y X)=u:=Zw (k9 X);have kp:#g4<#b:=by
      have h1:#g4<=#vc+#vp+#(k3 X)+#(v0.image Qq):=(by dsimp only [g4];exact(Zk _ _).trans (Nat.add_le_add_right ((Zk _ _).trans (Nat.add_le_add_right (Zk _ _) _)) _));have h2:#(v0.image Qq)<=#(P X)+#W':=Zy.trans (Z5 h4);have sy:=E X;have t0:0 < v7 y:=(by omega);have tb:v7 y=k+1 - u - #(Ty y):=(by dsimp only [v7,F];omega);dsimp only [k3,Y,classC,LU',LU,U] at h1 gk ko ⊢;omega
     obtain⟨x,vb,vx⟩:=W3 kp;have hu:x∉vc:=λh=>vx (QU _ (QU _ (QU _ h)));have hh:x∉vp:=λh=>vx (QU _ (QU _ (Z3 _ h)));have hi:x∉k3 X:=λh=>vx (QU _ (Z3 _ h));have vh:x∉v0.image Qq:=λh=>vx (Z3 _ h);have th:(x,y)∈G:=(by by_contra tn;exact hu (J ⟨vb,tn⟩));have ki:(x,y)∉hf:=(by intro tq;obtain⟨c,hc,tg⟩:=Z0 tq;apply hh;exact Z1 ⟨c,hc,Qw ⟨(x,y),J ⟨tg,rfl⟩,rfl⟩⟩);have ks:(x,y)∉v0:=λh=>vh (Qw ⟨(x,y),h,rfl⟩);have h0:y∉v0.image Qv:=by
      rw [h9,QT];rintro (hp|hw)
      {obtain⟨e,kl,rfl⟩:=Q2 hp;exact g7 e.1 kl};{exact hyW' hw}
     refine⟨insert (x,y) v0,vy.trans (ZP _ _),Zg th hn,disjoint_insert_left.mpr ⟨ki,ve⟩,?_,?_,?_,?_,?_⟩
     {
 intro e₁ vg e₂ vf v8;rcases QM vg with rfl|v1<;>rcases QM vf with rfl|v6
 {exact(v8 rfl).elim};{exact⟨λh=>vh (Qw ⟨e₂,v6,h.symm⟩),λh=>h0 (Qw ⟨e₂,v6,h.symm⟩)⟩};{exact⟨λh=>vh (Qw ⟨e₁,v1,h⟩),λh=>h0 (Qw ⟨e₁,v1,h⟩)⟩}
 {exact hm e₁ v1 e₂ v6 v8}}
     {
 intro e he;rcases QM he with rfl|sm
 {exact⟨λA h7 gw=>hi ((k5 X x vb).mpr ⟨A,h7,gw⟩),λA h7 kh=>kg ((vi X y v4).mpr ⟨A,h7,kh⟩)⟩}
 {exact h5 e sm}}
     {
 intro z hz;rcases QM hz with rfl|s8
 {exact⟨x,Qz _ _⟩}
 {obtain⟨x',h3⟩:=vt z s8;exact⟨x',QG h3⟩}}
     {rw [image_insert,h9];ext z;simp};{rw [QQ ks,QQ hyW',h4];omega}
   obtain⟨v0,vy,hn,ve,hm,h5,vt,_,_⟩:=kk kf (Subset.refl _);let M':Fin k->Finset (Fin n×Fin n):=λc=>if c=X then v0 else M c;refine⟨M',?_,?_,?_,?_,?_,?_,?_⟩
   {
 intro c;dsimp only [M'];split_ifs with hc
 {subst hc;exact vy}
 {exact t8 c}}
   {intro c;dsimp only [M'];split_ifs<;>[exact hn;exact gl c]};{intro c hc;dsimp only [M'];rw [QE (λh=>by rw [h] at hc;dsimp only [X] at hc;omega)];exact ke c (by omega)};{intro c;dsimp only [M'];split_ifs<;>[exact hm;exact vl c]}
   {
 intro c e he;dsimp only [M'] at he;split_ifs at he with hc
 {subst hc;exact h5 e he}
 {exact h6 c e he}}
   {
 intro c₁ c₂ v8;dsimp only [M']
 by_cases h1:c₁=X<;>by_cases h2:c₂=X;{exact(v8 (h1.trans h2.symm)).elim};{rw [QK h1,QE h2];exact disjoint_of_subset_right (subset_biUnion_of_mem M (Qf ⟨h2,Qd _⟩)) ve};{rw [QE h1,QK h2];exact(disjoint_of_subset_right (subset_biUnion_of_mem M (Qf ⟨h1,Qd _⟩)) ve).symm}
 {rw [QE h1,QE h2];exact vm c₁ c₂ v8}}
   {
 intro y v4;have ku:=ho y v4;set ht:=univ.filter (λc:Fin k=>(c.1 < j/\y∉Y c)\/(j<=c.1/\∃x,(x,y)∈P c));set g5:=univ.filter (λc:Fin k=>(c.1 < j+1/\y∉Y c)\/(j+1<=c.1/\∃x,(x,y)∈P c));set vj:=univ.filter (λc:Fin k=>∃x,(x,y)∈M c);set hs:=univ.filter (λc:Fin k=>∃x,(x,y)∈M' c);have hr:vj⊆hs:=by
  intro c hc;obtain⟨_,x,hx⟩:=I hc;refine J ⟨Qd _,x,?_⟩;dsimp only [M'];split_ifs with k7
  {subst k7;rw [hq] at hx;exact vy hx};{exact hx}
 have k2:#g5<=#ht+(if y∉Y X/\∀x,(x,y)∉P X then 1 else 0):=by
  by_cases va:y∉Y X/\∀x,(x,y)∉P X
  {
 rw [QK va];have v5:g5⊆insert X ht:=by
  intro c hc
  by_cases k7:c=X;{exact k7▸Qz _ _}
  {
 refine QG (J ⟨Qd _,?_⟩);have t1:c.1≠j:=λh=>k7 (Fin.ext h);rcases (I hc).2 with ⟨gg,kr⟩|⟨t2,kx⟩
 {exact Or.inl ⟨by omega,kr⟩}
 {exact Or.inr ⟨by omega,kx⟩}}
 exact(Q1 v5).trans (card_insert_le _ _)}
  {
 rw [QE va,add_zero];refine Q1 λc hc=>J ⟨Qd _,?_⟩
 by_cases k7:c=X
 {
 subst k7;rcases (I hc).2 with ⟨_,kr⟩|⟨t2,_⟩
 {
 have kx:∃x,(x,y)∈P X:=by
  by_contra tp;push Not at tp;exact va ⟨kr,tp⟩
 exact Or.inr ⟨le_refl j,kx⟩}
 {dsimp only [X] at t2;omega}}
 {
 have t1:c.1≠j:=λh=>k7 (Fin.ext h);rcases (I hc).2 with ⟨gg,kr⟩|⟨t2,kx⟩
 {exact Or.inl ⟨by omega,kr⟩}
 {exact Or.inr ⟨by omega,kx⟩}}}
 by_cases gg:Z y < v7 y
 {
 by_cases va:y∉Y X/\∀x,(x,y)∉P X
 {
 have sa:y∈kf:=J ⟨Qg ⟨v4,va.1⟩,va.2,gg⟩
 have km:X∈hs:=J ⟨Qd _,by
  obtain⟨x,hx⟩:=vt y sa;exact⟨x,by dsimp only [M'];rw [QK rfl];exact hx⟩⟩
 have k6:X∉vj:=(by intro h;obtain⟨_,x,hx⟩:=I h;rw [hq] at hx;exact va.2 x hx);have g2:#vj+1<=#hs:=(by have v5:insert X vj⊆hs:=Zg km hr;have:=Q1 v5;rwa [QQ k6] at this);rw [QK va] at k2;change min (v7 y) #ht<=#vj at ku;omega}
 {rw [QE va,add_zero] at k2;have g2:=Q1 hr;change min (v7 y) #ht<=#vj at ku;omega}}
 {have g2:=Q1 hr;change ¬ #vj < v7 y at gg;omega}}
 obtain⟨M,t8,gl,_,vl,h6,vm,ho⟩:=t3 k le_rfl;let vo:Finset (Fin n×Fin n):=univ.biUnion M;let s2:Finset (Fin n×Fin n):=univ.biUnion P;have k8:s2⊆vo:=Z6 λc _=>(t8 c).trans (subset_biUnion_of_mem M (Qd c));have ta:∀x∈b,#((G\vo).filter (λe=>e.1=x))<=F:=(by intro x vb;exact(Q1 (QW _ (sdiff_subset_sdiff (Subset.refl _) k8))).trans (D x vb));have t9:∀y∈U,#((G\vo).filter (λe=>e.2=y))<=F:=by
  intro y v4;have t6:k - (#(Ty y)+#(Sy y))<=#(univ.filter (λc:Fin k=>(c.1 < k/\y∉Y c)\/(k<=c.1/\∃x,(x,y)∈P c))):=by
   have vq:=ZK (s:=(univ:Finset (Fin k))) (λc=>y∈Y c);rw [QO,QZ] at vq;have tu:#(univ.filter (λc:Fin k=>y∈Y c))<=#(Ty y)+#(Sy y):=by
    have v5:univ.filter (λc:Fin k=>y∈Y c)⊆((Ty y∪Sy y).attach.image (λA=>r ⟨A.1,by
       rcases Zq A.2 with h|h<;>exact(I h).1⟩)):=by
     intro c hc;obtain⟨A,h7,kh⟩:=(vi c y v4).mp (I hc).2;have s1:A.1∈Ty y∪Sy y:=by
      by_cases gq:(A.1∩b).Nonempty;{exact QU _ (J ⟨A.2,kh,gq⟩)};{exact Z3 _ (J ⟨A.2,kh,ZH (ZX.mp gq)⟩)}
     exact Qw ⟨⟨A.1,s1⟩,QH _ _,h7⟩
    have vr:Disjoint (Ty y) (Sy y):=QA λa h1 h2=>ZT.mpr (I h1).2.2 (I h2).2.2
    calc #(univ.filter (λc:Fin k=>y∈Y c))
        <=#((Ty y∪Sy y).attach.image _):=Q1 v5
      _<=#(Ty y∪Sy y):=Zy.trans (by rw [Zm])
      _=#(Ty y)+#(Sy y):=QN vr
   have v9:univ.filter (λc:Fin k=>(c.1 < k/\y∉Y c)\/(k<=c.1/\∃x,(x,y)∈P c)) =
     univ.filter (λc:Fin k=>¬y∈Y c):=by
    ext c;simp only [Qp,Qd,Z2];have hc:=c.isLt;constructor<;>intro h
    {
 rcases h with ⟨_,h1⟩|⟨h2,_⟩;{exact h1}
 {omega}}
    {exact Or.inl ⟨hc,h⟩}
   rw [v9];omega
  have p1:=hv y v4;have s3:=hd y v4;have sx:1<=u:=Qy ⟨y,v4⟩;have vu:v7 y<=#(univ.filter (λc:Fin k=>(c.1 < k/\y∉Y c)\/(k<=c.1/\∃x,(x,y)∈P c))):=(by dsimp only [v7,F];omega);have hk:v7 y<=#(univ.filter (λc:Fin k=>∃x,(x,y)∈M c)):=(by have h:=ho y v4;rwa [min_eq_left vu] at h);have kn:v7 y<=#(vo.filter (λe=>e.2=y)):=by
   let h8:=univ.filter (λc:Fin k=>∃x,(x,y)∈M c);let vz:Fin k->Fin n×Fin n:=λc=>if h:c∈h8 then ((I h).2.choose,y) else (y,y);have kw:QR vz h8:=(by intro c₁ vg c₂ vf v9;have v1:c₁∈h8:=ZF.mp vg;have v6:c₂∈h8:=ZF.mp vf;by_contra v8;dsimp only [vz] at v9;rw [Qk v1,Qk v6] at v9;have sg:((I v1).2.choose,y)∈M c₁:=(I v1).2.choose_spec;have sf:((I v6).2.choose,y)∈M c₂:=(I v6).2.choose_spec;exact Q8 (vm c₁ c₂ v8) sg (v9▸sf));have v5:h8.image vz⊆vo.filter (λe=>e.2=y):=(by intro e he;obtain⟨c,hc,rfl⟩:=Q2 he;dsimp only [vz];rw [Qk hc];exact J ⟨Z1 ⟨c,Qd _,(I hc).2.choose_spec⟩,rfl⟩)
   calc v7 y<=#h8:=hk
     _=#(h8.image vz):=(QF kw).symm
     _<=#(vo.filter (λe=>e.2=y)):=Q1 v5
  have gc:vo.filter (λe=>e.2=y)⊆G.filter (λe=>e.2=y):=(by intro e he;obtain⟨h1,h2⟩:=I he;obtain⟨c,_,tr⟩:=Z0 h1;exact J ⟨gl c tr,h2⟩);have gd:(G\vo).filter (λe=>e.2=y)=G.filter (λe=>e.2=y)\vo.filter (λe=>e.2=y):=(by ext e;simp only [Qp,Zj];tauto);rw [gd,Qh gc];dsimp only [v7] at kn;omega
 exact Wh L b V C o g q d v r t T
  M gl vl h6 vm ta t9
theorem Wj {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (s:b∈L) (o:∀a∈L,2<=#a) (m:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (q:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (d:Finset (Finset (Fin n))) (g:d⊆(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (f:∀a∈d,Disjoint a b) (l:∀a₁∈d,∀a₂∈d,a₁≠a₂->Disjoint a₁ a₂) (r:∃cU:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\d)->Fin k,∀A B,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B) (t:k+1<=#b) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 obtain⟨cU,v⟩:=r;let U:Finset (Fin n):=univ\b;have S:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega);refine Wi L b s o m q d g f l cU v
  (by omega) (λ_=>∅) (λ_=>Zb _)
  (λ_ _ h=>(Ql _ h).elim) (λ_ _ h=>(Ql _ h).elim)
  (λ_ _ _=>disjoint_empty_left _) ?_ ?_
 {
 intro x _;have P:#((((b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L))\univ.biUnion (λ_:Fin k=>(∅:Finset (Fin n×Fin n)))).filter (λe=>e.1=x))<=#U:=by
  have h1:((((b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L))\univ.biUnion (λ_:Fin k=>(∅:Finset (Fin n×Fin n)))).filter (λe=>e.1=x))⊆(b×ˢU).filter (λe=>e.1=x):=QW _ (Zo.trans (Qc _ _))
  calc _<=#((b×ˢU).filter (λe=>e.1=x)):=Q1 h1
    _=#(((b×ˢU).filter (λe=>e.1=x)).image Qv):=by
        rw [QF];intro Y C X w W;exact Qo ((I C).2.trans (I w).2.symm) W
    _<=#U:=Q1 λy hy=>by
        obtain⟨p,hp,rfl⟩:=Q2 hy;exact(Qs (I hp).1).2
 dsimp only [U] at S P;omega}
 {
 intro c;dsimp only;let T:=((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\d;let u:=(T.attach.filter (λA=>cU A=c)).image Subtype.val;have hB:#(u.biUnion (λa=>a∩b))<=#u:=by
  calc #(u.biUnion (λa=>a∩b))<=∑a∈u,#(a∩b):=Zz
    _<=∑_a∈u,1:=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;have Z:=(I (Q3 A.2).1).1;exact m A.1 (O Z).2 b s (O Z).1
    _=#u:=by simp
 have hU:2*#u<=#(u.biUnion (λa=>a∩(univ\b))):=by
  have H:(u:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩(univ\b)):=by
   intro a₁ C a₂ w V;obtain⟨G,N,rfl⟩:=Q2 C;obtain⟨F,M,rfl⟩:=Q2 w
   have E:Disjoint G.1 F.1:=ZH (by
    by_contra D;exact v G F (λh=>V (Q7 Subtype.val h))
     (Zh D)
     ((I N).2.trans (I M).2.symm))
   exact QA λz hz₁ hz₂=>Q8 E (K hz₁).1 (K hz₂).1
  rw [QI H]
  calc 2*#u=∑_a∈u,2:=by rw [Qi,Qj,Qn]
    _<=∑a∈u,#(a∩(univ\b)):=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;exact(I (Q3 A.2).1).2
 dsimp only [u,T,U] at hB hU S ⊢;omega}
theorem Wk {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (g:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) {a:Finset (Fin n)} (f:a∈(L.erase b).filter (λe=>2<=#(e∩(univ\b)))) :
 let U:=univ\b;
 let LU:=(L.erase b).filter (λe=>2<=#(e∩U));
 #((LU.erase a).filter (λe=>(a∩e).Nonempty))<=#(a∩U)*(#U - #(a∩U))+(#U - #(a∩U)) / 2:=by
 intro U LU;have vq:a∈L:=(O (I f).1).2;have vy:a≠b:=(O (I f).1).1;have vr:U\a⊆U:=Zo;have P:#(U\a)=#U - #(a∩U):=by
  have:U\a=U\(a∩U):=(by ext z;simp);rw [this,Qh Qt]
 let o:=(LU.erase a).filter (λe=>(a∩e).Nonempty);let v2:=o.filter (λe=>(a∩U∩e).Nonempty);let l:=o.filter (λe=>¬(a∩U∩e).Nonempty);have F:=ZK (s:=o) (λe=>(a∩U∩e).Nonempty);have v1:#v2<=#(a∩U)*#(U\a):=by
  have p:v2⊆(a∩U).biUnion (λy=>(LU.erase a).filter (λe=>y∈e)):=(by intro e A;obtain⟨h1,⟨y,hy⟩⟩:=I A;obtain⟨vg,v5⟩:=K hy;exact Z1 ⟨y,vg,J ⟨(I h1).1,v5⟩⟩)
  calc #v2
      <=∑y∈a∩U,#((LU.erase a).filter (λe=>y∈e)):=
        (Q1 p).trans Zz
    _<=∑_y∈a∩U,#(U\a):=by
        refine QB λy hy=>?_;let Fy:=(LU.erase a).filter (λe=>y∈e);have H:∀e∈Fy,∃w∈U\a,w∈e:=by
          intro e A;obtain⟨ve,v5⟩:=I A;obtain⟨vw,v4⟩:=O ve;have vx:e∈L:=(O (I v4).1).2;have h2:2<=#(e∩U):=(I v4).2;have v6:y∈e∩U:=R ⟨v5,(K hy).2⟩;have vn:0<#((e∩U).erase y):=by rw [Q9 v6];omega
          obtain⟨w,hw⟩:=Qb vn;obtain⟨v9,D⟩:=O hw;obtain⟨va,X⟩:=K D;have W:w∉a:=by
            intro W;have h3:y∈a:=(K hy).1;have q:({w,y}:Finset (Fin n))⊆a∩e:=by
              intro z B;simp only [Q0,Q] at B;rcases B with rfl|rfl<;>exact R (by tauto)
            have S:2<=#(a∩e):=(Q6 v9).symm▸Q1 q;have G:=d a vq e vx vw.symm;omega
          exact⟨w,Qg ⟨X,W⟩,va⟩
        let t:Finset (Fin n)->Fin n:=λe=>if h:e∈Fy then (H e h).choose else y;have vp:QR t Fy:=by
          intro i v j u vc;have k:i∈Fy:=ZF.mp v;have m:j∈Fy:=ZF.mp u;by_contra Y;dsimp only [t] at vc;rw [Qk k,Qk m] at vc;set w:=(H i k).choose;have vm:=(H i k).choose_spec;have vv:=(H j m).choose_spec;have v9:w≠y:=λh=>(Q3 vm.1).2 (by change w∈a;rw [h];exact(K hy).1);have N:i∈L:=(O (I (O (I k).1).2).1).2;have M:j∈L:=(O (I (O (I m).1).2).1).2;have q:({w,y}:Finset (Fin n))⊆i∩j:=by
            intro z B;simp only [Q0,Q] at B;rcases B with rfl|rfl
            · exact R ⟨vm.2,vc▸vv.2⟩
            · exact R ⟨(I k).2,(I m).2⟩
          have S:2<=#(i∩j):=(Q6 v9).symm▸Q1 q;have G:=d i N j M Y;omega
        calc #Fy=#(Fy.image t):=(QF vp).symm
          _<=#(U\a):=Q1 λw hw=>by
              obtain⟨e,A,rfl⟩:=Q2 hw;dsimp only [t];rw [Qk A];exact(H e A).choose_spec.1
    _=#(a∩U)*#(U\a):=by rw [Qi,Qj]
 have v0:2*#l<=#(U\a):=by
  by_cases Y:l.Nonempty
  {
 have V:∃x∈a∩b,∀e∈l,x∈e:=by
  obtain⟨h0,vb⟩:=Y;obtain⟨h1,vo⟩:=I vb;obtain⟨x,hx⟩:=(I h1).2;obtain⟨vj,T⟩:=K hx;have vs:x∈b:=(by by_contra vi;exact vo ⟨x,R ⟨R ⟨vj,Qg ⟨Qd _,vi⟩⟩,T⟩⟩);refine⟨x,R ⟨vj,vs⟩,λe A=>?_⟩;obtain⟨ve,vd⟩:=I A;obtain⟨x',vt⟩:=(I ve).2;obtain⟨vk,v3⟩:=K vt;have vz:x'∈b:=(by by_contra v8;exact vd ⟨x',R ⟨R ⟨vk,Qg ⟨Qd _,v8⟩⟩,v3⟩⟩);have vh:x'=x:=by
   by_contra r;have p:({x,x'}:Finset (Fin n))⊆a∩b:=(by intro z B;simp only [Q0,Q] at B;rcases B with rfl|rfl<;>exact R (by tauto));have S:2<=#(a∩b):=(Q6 (Ne.symm r)).symm▸Q1 p;have G:=d a vq b g vy;omega
  exact vh▸v3
 obtain⟨x,v7,C⟩:=V;have vf:(l:Set (Finset (Fin n))).PairwiseDisjoint (λe=>e∩U):=by
  intro i v j u r;refine QA λw hw₁ hw₂=>?_;have vu:w≠x:=λh=>Q8 (QL:Disjoint b U) (K v7).2 (h▸(K hw₁).2);have N:i∈L:=(O (I (O (I (I v).1).1).2).1).2;have M:j∈L:=(O (I (O (I (I u).1).1).2).1).2;have p:({w,x}:Finset (Fin n))⊆i∩j:=by
   intro z B;simp only [Q0,Q] at B;rcases B with rfl|rfl
   {exact R ⟨(K hw₁).1,(K hw₂).1⟩};{exact R ⟨C i v,C j u⟩}
  have S:2<=#(i∩j):=(Q6 vu).symm▸Q1 p;have G:=d i N j M r;omega
 have E:l.biUnion (λe=>e∩U)⊆U\a:=(by intro w hw;obtain⟨e,A,D⟩:=Z0 hw;obtain⟨va,X⟩:=K D;have vl:w∉a:=λW=>(I A).2 ⟨w,R ⟨R ⟨W,X⟩,va⟩⟩;exact Qg ⟨X,vl⟩)
 calc 2*#l=∑_e∈l,2:=by rw [Qi,Qj,Qn]
   _<=∑e∈l,#(e∩U):=QB λe A=>
       (I (O (I (I A).1).1).2).2
   _=#(l.biUnion (λe=>e∩U)):=(QI vf).symm
   _<=#(U\a):=Q1 E}
  {have Z:l=∅:=ZX.mp Y;rw [Z];simp}
 change #v2+#l=#o at F;rw [P] at v1 v0;dsimp only [o] at F;omega
lemma Wl {n D:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (k:b∈L) (f:∀a∈L,2<=#a) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (m:∀s,2<=s->s<=#(univ\b)->s*(#(univ\b) - s)+(#(univ\b) - s) / 2<=D) (l:D+2<=#b) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;let p:=(L.erase b).filter (λe=>2<=#(e∩U));have q:∀a∈p,#((p.erase a).filter (λe=>(a∩e).Nonempty))<=D:=(by intro a v;have w:=Wk L b k d v;have t:2<=#(a∩U):=(I v).2;have r:#(a∩U)<=#U:=Q1 Qt;exact w.trans (m #(a∩U) t r));obtain⟨x,u⟩:=Wd p D q;have o:p\∅=p:=Zf;refine Wj L b k f d g ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) ?_ (by omega)
 exact⟨λA=>x ⟨A.1,o▸A.2⟩,λA B hne hmeet=>u ⟨A.1,o▸A.2⟩ ⟨B.1,o▸B.2⟩ (λh=>hne (Q4 (Q7 (λz:p=>z.1) h))) hmeet⟩
theorem Wm {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (k:b∈L) (f:∀a∈L,2<=#a) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:∀a∈L,#a<=#b) (m:#(univ\b)<=3) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;have g6:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega);have g9:2<=#b:=f b k
 by_cases g2:#b=2;{exact Wg L b k f d λa ha _=>by have:=f a ha;have:=l a ha;omega};have g8:3<=#b:=(by omega)
 by_cases kh:#U<=2
 {
 exact Wl L b k f d g (D:=0)
  (λs k6 hh=>by have kg:#(univ\b)<=2:=kh;have kw:s<=2:=hh.trans kg;interval_cases s<;>omega) (by omega)}
 have S:#U=3:=(by dsimp only [U] at kh ⊢;omega)
 by_cases g7:4<=#b
 {
 exact Wl L b k f d g (D:=2)
  (λs k6 hh=>by rw [show #(univ\b)=3 from S] at hh ⊢;interval_cases s<;>omega) (by omega)}
 have h0:#b=3:=(by omega);have g4:n=6:=(by omega);let H:=(L.erase b).filter (λe=>2<=#(e∩U));have kp:#H<=3:=by
  by_cases V:H.Nonempty
  {
 obtain⟨u,v0⟩:=V;have kk:=Wk L b k d v0;have k6:2<=#(u∩U):=(I v0).2;have hh:#(u∩U)<=3:=S▸Q1 Qt;have G:H.erase u⊆(H.erase u).filter (λe=>(u∩e).Nonempty):=by
  intro e he;refine J ⟨he,?_⟩;have hk:=(O he).2;have g5:2<=#(e∩U):=(I hk).2;by_contra hj;have v7:Disjoint (u∩U) (e∩U):=QA λz h1 h2=>hj ⟨z,R ⟨(K h1).1,(K h2).1⟩⟩;have hg:(u∩U)∪(e∩U)⊆U:=QY Qt Qt;have h4:=Q1 hg;rw [QN v7] at h4;omega
 have h1:#(H.erase u)<=2:=by
  have h4:=(Q1 G).trans kk;dsimp only [U,H] at h4 k6 hh S ⊢;rw [S] at h4;set s:=#(u∩(univ\b))
  interval_cases s<;>omega
 have h2:=W0 v0;omega}
  {simp [ZX.mp V]}
 by_cases g3:#H<=2
 {
 have vq:∃cU:↑(H\∅)->Fin 2,∀A B,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
  let e:↑(H\∅)≃Fin #(H\∅):=(H\∅).equivFin
  refine⟨λA=>⟨(e A).1,by have:=(e A).isLt;simp at this ⊢;omega⟩,λA B V _ h=>?_⟩;exact V (e.injective (Fin.ext (by simpa using Q7 Fin.val h)))
 exact Wj L b k f d g ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) vq (by omega)}
 have hm:#H=3:=(by omega)
 by_cases vd:∃u∈H,Disjoint u b
 {
 obtain⟨u,v0,vr⟩:=vd;have ht:#(H\{u})=2:=(by rw [Qh (Z9 v0),Zd,hm]);have vq:∃cU:↑(H\{u})->Fin 2,∀A B,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
  let e:↑(H\{u})≃Fin #(H\{u}):=(H\{u}).equivFin
  refine⟨λA=>⟨(e A).1,by rw [<- ht];exact(e A).isLt⟩,λA B V _ h=>?_⟩;exact V (e.injective (Fin.ext (by simpa using Q7 Fin.val h)))
 exact Wj L b k f d g {u} (Z9 v0)
  (λa ha=>by rw [Qx ha];exact vr)
  (λp v2 r v1 V=>(V ((Qx v2).trans (Qx v1).symm)).elim)
  vq (by omega)}
 push Not at vd;have E:∀a∈H,∃x,x∈a∩b:=λa ha=>Zr (vd a ha);have vs:∀p∈H,∀r∈H,(p∩U∩r).Nonempty:=(by intro p v2 r v1;have c1:2<=#(p∩U):=(I v2).2;have c2:2<=#(r∩U):=(I v1).2;by_contra hj;have v7:Disjoint (p∩U) (r∩U):=QA λz hz₁ N=>hj ⟨z,R ⟨hz₁,(K N).1⟩⟩;have h4:=Q1 (QY (s:=p∩U) (t:=r∩U) Qt Qt);rw [QN v7] at h4;omega);have M:∀a∈H,#(a∩U)=2:=by
  intro a ha;have h2:2<=#(a∩U):=(I ha).2;have h3:#(a∩U)<=3:=S▸Q1 Qt;by_contra V;have g0:a∩U=U:=QC Qt (by omega);have g1:1<#H:=(by omega);obtain⟨a',ko,vp⟩:=exists_mem_ne g1 a;have kn:a'∩U⊆a∩a':=λz hz=>R ⟨(K (g0.symm▸(K hz).2)).1,(K hz).1⟩;have vz:=d a (O (I ha).1).2
   a' (O (I ko).1).2 vp.symm
  have ki:2<=#(a'∩U):=(I ko).2;have:=Q1 kn;omega
 let W:Finset (Fin n)->Fin n:=λa=>if h:a∈H then (E a h).choose else ⟨0,by omega⟩;have v3:QR W H:=by
  intro p v2 r v1 ve;have v5:p∈H:=ZF.mp v2;have va:r∈H:=ZF.mp v1;by_contra V;dsimp only [W] at ve;rw [Qk v5,Qk va] at ve;set x:=(E p v5).choose;have kf:=(E p v5).choose_spec;have ku:=(E r va).choose_spec;obtain⟨y,hy⟩:=vs p v5 r va;obtain⟨kc,kr⟩:=K hy;obtain⟨ks,k2⟩:=K kc;have kt:x≠y:=λh=>Q8 (QL:Disjoint b U) (K kf).2 (by change x∈U;rw [h];exact k2);have G:({x,y}:Finset (Fin n))⊆p∩r:=by
   intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨(K kf).1,(K (by rw [ve];exact ku)).1⟩};{exact R ⟨ks,kr⟩}
  have vz:=d p (O (I v5).1).2
   r (O (I va).1).2 V
  have hr:2<=#(p∩r):=(Q6 kt).symm▸Q1 G;omega
 have Y:H.image W=b:=by
  apply QC
  {intro x hx;obtain⟨a,ha,rfl⟩:=Q2 hx;dsimp only [W];rw [Qk ha];exact(K (E a ha).choose_spec).2};{rw [QF v3,hm,h0]}
 have hn:∀v9∈L,∀v8∈L,v9≠b->v8≠b->v9∉H->v8∉H->v9≠v8->Disjoint v9 v8:=by
  intro v9 vx v8 vw k9 k8 k0 hu V;have hi:∀e∈L,e≠b->e∉H->∃x∈b,∃y∈U,e={x,y}:=by
   intro e he kj hk;have h1:#(e∩U)<=1:=(by have:¬2<=#(e∩U):=λh=>hk (J ⟨Qf ⟨kj,he⟩,h⟩);omega);have h2:#(e∩b)<=1:=d e he b k kj;have kx:#(e∩b)+#(e∩U)=#e:=by
    have hg:(e∩b)∪(e∩U)=e:=by
     ext z;simp only [QT,QV,U,Zj,Qd,Z2]
     by_cases kq:z∈b<;>tauto
    have ky:Disjoint (e∩b) (e∩U):=QA λz h1 h2=>Q8 (QL:Disjoint b U) (K h1).2 (K h2).2;rw [<- QN ky,hg]
   have ki:=f e he;obtain⟨x,hx⟩:=Qr (by omega:#(e∩b)=1);obtain⟨y,hy⟩:=Qr (by omega:#(e∩U)=1);refine⟨x,(K (hx▸Qe x)).2,y,(K (hy▸Qe y)).2,?_⟩;ext z;have hg:z∈e↔z∈e∩b\/z∈e∩U:=by
    simp only [QV,U,Zj,Qd,Z2]
    by_cases kq:z∈b<;>tauto
   rw [hg,hx,hy];simp
  obtain⟨F,X,o,P,Z⟩:=hi v9 vx k9 k0;obtain⟨vj,vc,vi,vb,T⟩:=hi v8 vw k8 hu;refine QA λz hz₁ N=>?_;rw [Z,Q0,Q] at hz₁;rw [T,Q0,Q] at N;have C:∀x∈b,∀y∈U,x≠y:=λx hx y hy h=>Q8 (QL:Disjoint b U) hx (h▸hy);rcases hz₁ with hz₁|hz₁<;>rcases N with N|N
  {
 have hc:vj=F:=N.symm.trans hz₁;rw [hc] at T;have k4:F∈H.image W:=Y.symm▸X;obtain⟨a,ha,vv⟩:=Q2 k4;have k3:F∈a:=(by dsimp only [W] at vv;rw [Qk ha] at vv;exact(K (vv▸(E a ha).choose_spec)).1);have hl:a∈L:=(O (I ha).1).2;have v6:∀y∈U,{F,y}∈L->y∉a∩U:=by
  intro y k2 kb h8;have vp:a≠{F,y}:=λve=>by
   have h2:#(a∩U)=2:=M a ha;have G:a∩U⊆{y}:=(by intro w hw;rw [ve] at hw;obtain⟨hf,vu⟩:=K hw;simp only [Q0,Q] at hf;exact W1 (hf.resolve_left (λh=>C F X w vu h.symm)));have:=Q1 G;simp at this;omega
  have G:({F,y}:Finset (Fin n))⊆a∩{F,y}:=(by intro w hw;simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R ⟨by first|exact k3|exact(K h8).1,by simp⟩);have hr:2<=#(a∩{F,y}):=(Q6 (C F X y k2)).symm▸Q1 G;have vz:=d a hl {F,y} kb vp;omega
 have vl:o∈U\(a∩U):=Qg ⟨P,v6 o P (Z▸vx)⟩;have vk:vi∈U\(a∩U):=Qg ⟨vb,v6 vi vb (T▸vw)⟩;have vf:#(U\(a∩U))=1:=(by rw [Qh Qt,S,M a ha]);obtain⟨w,hw⟩:=Qr vf;have h9:o=vi:=(by rw [hw,Q] at vl vk;exact vl.trans vk.symm);exact V (by rw [Z,T,h9])}
  {exact C F X vi vb (hz₁.symm.trans N)};{exact C vj vc o P (N.symm.trans hz₁)}
  {
 have h9:vi=o:=N.symm.trans hz₁;rw [h9] at T;have ka:#(H.filter (λa=>o∈a))=2:=by
  have h5:#(U.erase o)=2:=(by rw [Q9 P,S]);have k1:∑a∈H.filter (λa=>o∈a),#((a∩U).erase o)=2:=by
   have v7:((H.filter (λa=>o∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase o):=by
    intro p v2 r v1 k7;refine QA λw hw₁ hw₂=>?_;have vt:w≠o:=(O hw₁).1;have km:p∈L:=(O (I (I v2).1).1).2;have kl:r∈L:=(O (I (I v1).1).1).2;have G:({w,o}:Finset (Fin n))⊆p∩r:=by
     intro v hv;simp only [Q0,Q] at hv;rcases hv with rfl|rfl
     {exact R ⟨(K (O hw₁).2).1,(K (O hw₂).2).1⟩};{exact R ⟨(I v2).2,(I v1).2⟩}
    have hr:2<=#(p∩r):=(Q6 vt).symm▸Q1 G;have vz:=d p km r kl k7;omega
   rw [<- QI v7];have ve:(H.filter (λa=>o∈a)).biUnion (λa=>(a∩U).erase o)=U.erase o:=by
    ext w;simp only [Za,Qp,Zi,QV];constructor
    {rintro⟨a,_,vt,_,vu⟩;exact⟨vt,vu⟩}
    {
 rintro⟨vt,vu⟩;obtain⟨a,hl,kv,hs⟩:=g w o vt;have kz:a≠b:=λh=>C o (h▸hs) o P rfl;have h2:2<=#(a∩U):=by
  have G:({w,o}:Finset (Fin n))⊆a∩U:=(by intro v hv;simp only [Q0,Q] at hv;rcases hv with rfl|rfl<;>exact R (by tauto));exact(Q6 vt).symm▸Q1 G
 have v4:a∈H:=J ⟨Qf ⟨kz,hl⟩,h2⟩;exact⟨a,⟨v4,hs⟩,vt,kv,vu⟩}
   rw [ve,h5]
  have k5:∀a∈H.filter (λa=>o∈a),#((a∩U).erase o)=1:=(by intro a ha;have v4:=(I ha).1;have h8:o∈a∩U:=R ⟨(I ha).2,P⟩;rw [Q9 h8,M a v4]);rw [Qu rfl k5,Qi,Qj,mul_one] at k1;exact k1
 let h7:=(H.filter (λa=>o∈a)).image W;have ho:h7⊆b:=(image_subset_image (Qc _ _)).trans Y.subset;have h6:#h7=2:=(by rw [QF (v3.mono (Qc _ _)),ka]);have vo:∀x∈b,{x,o}∈L->x∉h7:=by
  intro x kd kb ke;obtain⟨a,ha,vv⟩:=Q2 ke;obtain⟨v4,hs⟩:=I ha;have k3:x∈a:=(by dsimp only [W] at vv;rw [Qk v4] at vv;exact(K (vv▸(E a v4).choose_spec)).1);have hl:a∈L:=(O (I v4).1).2;have vp:a≠{x,o}:=λve=>by
   have h2:=M a v4;have G:a∩U⊆{o}:=(by intro w hw;rw [ve] at hw;obtain⟨hf,vu⟩:=K hw;simp only [Q0,Q] at hf;exact W1 (hf.resolve_left (λh=>C x kd w vu h.symm)));have:=Q1 G;simp at this;omega
  have G:({x,o}:Finset (Fin n))⊆a∩{x,o}:=(by intro w hw;simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R ⟨by first|exact k3|exact hs,by simp⟩);have hr:2<=#(a∩{x,o}):=(Q6 (C x kd o P)).symm▸Q1 G;have vz:=d a hl {x,o} kb vp;omega
 have vn:F∈b\h7:=Qg ⟨X,vo F X (Z▸vx)⟩;have vm:vj∈b\h7:=Qg ⟨vc,vo vj vc (T▸vw)⟩;have vf:#(b\h7)=1:=(by rw [Qh ho,h0,h6]);obtain⟨w,hw⟩:=Qr vf;have hc:F=vj:=(by rw [hw,Q] at vn vm;exact vn.trans vm.symm);exact V (by rw [Z,T,hc])}
 let vy:H≃Fin 3:=Fintype.equivOfCardEq (by simp [hm]);let c:L->Fin n:=λA=>if h1:A.1=b then ⟨0,by omega⟩
  else if h2:A.1∈H then ⟨1+(vy ⟨A.1,h2⟩).1,by have:=(vy ⟨A.1,h2⟩).isLt;omega⟩
  else ⟨4,by omega⟩
 refine⟨c,λA B V hmeet vq=>?_⟩;have q:=Q7 Fin.val vq;dsimp only [c] at q
 by_cases hq:A.1=b<;>by_cases hp:B.1=b;{exact V (Q4 (hq.trans hp.symm))}
 {
 rw [Qk hq,QD hp] at q
 by_cases vg:B.1∈H;{rw [Qk vg] at q;dsimp only at q;omega}
 {rw [QD vg] at q;dsimp only at q;omega}}
 {
 rw [QD hq,Qk hp] at q
 by_cases vh:A.1∈H;{rw [Qk vh] at q;dsimp only at q;omega}
 {rw [QD vh] at q;dsimp only at q;omega}}
 {
 rw [QD hq,QD hp] at q
 by_cases vh:A.1∈H<;>by_cases vg:B.1∈H;{rw [Qk vh,Qk vg] at q;dsimp only at q;have:=vy.injective (Fin.ext (by omega:(vy ⟨A.1,vh⟩).1=(vy ⟨B.1,vg⟩).1));exact V (Q4 (Q7 (λz:H=>z.1) this))};{rw [Qk vh,QD vg] at q;dsimp only at q;have:=(vy ⟨A.1,vh⟩).isLt;omega};{rw [QD vh,Qk vg] at q;dsimp only at q;have:=(vy ⟨B.1,vg⟩).isLt;omega}
 {
 have hd:=ZN
  (hn A.1 A.2 B.1 B.2 hq hp vh vg (λh=>V (Q4 h)))
 rw [hd] at hmeet;exact ZO hmeet}}
end NB
end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n L hsize hlin hcov hcrit hnear hcase
  obtain ⟨b, jb, cmax, hc⟩ := hcase
  rcases hc with o | q
  · exact NB.Wg L b jb hsize hlin
      (λ a ha _ => le_antisymm ((cmax a ha).trans (le_of_eq o)) (hsize a ha))
  · exact NB.Wm L b jb hsize hlin hcov cmax q
