import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1
import Mathlib.Logic.Relation

-- LTS wiki reuse of proofs/Erdos19.erdos_19.R1.H1.R1.H2.lean at 9ebf30eb.
-- Adapted to the equivalent assigned branch by @Deldor14.

/-
Direct proof of Erdos19.erdos_19.R1.H1.R1.H2 (d=2; near-block + Konig edge coloring +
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
namespace PM
open Finset
open Finset
open scoped Classical
theorem Wn {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (g:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) :
 let U:=univ\b;
 let LU:=(L.erase b).filter (λa=>2<=#(a∩U));
 ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1):=by
 intro U LU;have E:(LU:Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).powersetCard 2):=by
  intro r G q F N;change Disjoint _ _;rw [Qm];intro p C B;obtain⟨v,s⟩:=ZJ.mp C;obtain⟨u,_⟩:=ZJ.mp B;have A:r∈L:=(O (I G).1).2;have y:q∈L:=(O (I F).1).2;have k:p⊆r∩q:=λz H=>R ⟨(K (v H)).1,(K (u H)).1⟩;have W:2<=#(r∩q):=s▸Q1 k;have Z:=d r A q y N;omega
 have x:LU.biUnion (λa=>(a∩U).powersetCard 2)=U.powersetCard 2:=by
  ext p;simp only [Za,ZJ];constructor
  {rintro⟨a,_,k,l⟩;exact⟨k.trans Qt,l⟩};{rintro⟨k,l⟩;obtain⟨i,j,D,rfl⟩:=QX l;have S:i∈U:=k (by simp);have Y:j∈U:=k (by simp);obtain⟨e,V,P,X⟩:=f i j D;have T:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸P) S;have o:({i,j}:Finset (Fin n))⊆e∩U:=(by intro z H;simp only [Q0,Q] at H;rcases H with rfl|rfl<;>exact R (by tauto));have W:2<=#(e∩U):=(Q6 D).symm▸Q1 o;exact⟨e,J ⟨Qf ⟨T,V⟩,W⟩,o,Q6 D⟩}
 have t:∑a∈LU,#((a∩U).powersetCard 2)=#(U.powersetCard 2):=(by rw [<- QI E,x]);have w:∀m:ℕ,2*m.choose 2=m*(m - 1):=(by intro m;rw [Nat.choose_two_right];exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd);have M:∑a∈LU,2*(a∩U).card.choose 2=2*U.card.choose 2:=(by rw [<- mul_sum];simpa only [card_powersetCard] using Q7 (2*·) t);simpa only [w] using M
theorem Wo {α β:Type*} [DecidableEq α] [DecidableEq β] : ∀(d:ℕ) (S:Finset (α×β)) (r:ℕ),#S=2*r+d->(∀a,#(S.filter (λp=>p.1=a))<=#S - r)->(∀b,#(S.filter (λp=>p.2=b))<=#S - r)->∃T⊆S,#T=2*r/\(∀a,#(T.filter (λp=>p.1=a))<=r)/\(∀b,#(T.filter (λp=>p.2=b))<=r):=by
 intro d
 induction d with
 | zero=>
  intro S r D m o;refine⟨S,Subset.refl _,by omega,λa=>by have:=m a;omega,λb=>by have:=o b;omega⟩
 | succ d ih=>
  intro S r D m o;have v1:2*r<#S:=(by omega);have c:∀k j,#(S.filter (·.1=k))=#S - r->#(S.filter (·.1=j))=#S - r->k=j:=(by intro k j G N;by_contra y;have e:Disjoint (S.filter (·.1=k)) (S.filter (·.1=j)):=QA λp p1 p2=>y ((I p1).2.symm.trans (I p2).2);have n:=Q1 (QY (Qc (·.1=k) S) (Qc (·.1=j) S));rw [QN e,G,N] at n;omega);have f:∀i h,#(S.filter (·.2=i))=#S - r->#(S.filter (·.2=h))=#S - r->i=h:=(by intro i h G N;by_contra y;have e:Disjoint (S.filter (·.2=i)) (S.filter (·.2=h)):=QA λp p1 p2=>y ((I p1).2.symm.trans (I p2).2);have n:=Q1 (QY (Qc (·.2=i) S) (Qc (·.2=h) S));rw [QN e,G,N] at n;omega);have A:∃z∈S,(∀a,#(S.filter (·.1=a))=#S - r->z.1=a)/\(∀b,#(S.filter (·.2=b))=#S - r->z.2=b):=by
   by_cases s:∃a,#(S.filter (·.1=a))=#S - r
   {
 obtain⟨a,Z⟩:=s
 by_cases l:∃b,#(S.filter (·.2=b))=#S - r
 {
 obtain⟨b,P⟩:=l;have q:(a,b)∈S:=by
  by_contra M;have e:Disjoint (S.filter (·.1=a)) (S.filter (·.2=b)):=QA λp p1 p2=>by
   have G:=(I p1).2;have N:=(I p2).2;have:p=(a,b):=Qo G N;exact M (this▸(I p1).1)
  have n:=Q1 (QY (Qc (·.1=a) S) (Qc (·.2=b) S));rw [QN e,Z,P] at n;omega
 exact⟨(a,b),q,λa' ha'=>c a a' Z ha',λb' hb'=>f b b' P hb'⟩}
 {push Not at l;have g:0<#(S.filter (·.1=a)):=(by omega);obtain⟨z,w⟩:=Qb g;exact⟨z,(I w).1,λa' ha'=>(I w).2.trans (c a a' Z ha'),λb' hb'=>(l b' hb').elim⟩}}
   {
 push Not at s
 by_cases l:∃b,#(S.filter (·.2=b))=#S - r;{obtain⟨b,P⟩:=l;have g:0<#(S.filter (·.2=b)):=(by omega);obtain⟨z,w⟩:=Qb g;exact⟨z,(I w).1,λa' ha'=>(s a' ha').elim,λb' hb'=>(I w).2.trans (f b b' P hb')⟩}
 {push Not at l;have g:0<#S:=(by omega);obtain⟨z,w⟩:=Qb g;exact⟨z,w,λa' ha'=>(s a' ha').elim,λb' hb'=>(l b' hb').elim⟩}}
  obtain⟨z,v,U,V⟩:=A;have t:#(S.erase z)=2*r+d:=(by rw [Q9 v];omega);have x:∀a,#((S.erase z).filter (·.1=a))<=#(S.erase z) - r:=by
   intro a
   by_cases L:#(S.filter (·.1=a))=#S - r;{have X:z∈S.filter (·.1=a):=J ⟨v,U a L⟩;have B:(S.erase z).filter (·.1=a)=(S.filter (·.1=a)).erase z:=(by ext p;simp only [Qp,Zi];tauto);rw [B,Q9 X];omega};{have n:=(Q1 (QW _ (Z7 z S))).trans (m a);have Y:#(S.filter (·.1=a))<#S - r:=Nat.lt_of_le_of_ne (m a) L;have G:=Q1 (QW (·.1=a) (Z7 z S));omega}
  have C:∀b,#((S.erase z).filter (·.2=b))<=#(S.erase z) - r:=by
   intro b
   by_cases H:#(S.filter (·.2=b))=#S - r;{have W:z∈S.filter (·.2=b):=J ⟨v,V b H⟩;have B:(S.erase z).filter (·.2=b)=(S.filter (·.2=b)).erase z:=(by ext p;simp only [Qp,Zi];tauto);rw [B,Q9 W];omega};{have Y:#(S.filter (·.2=b))<#S - r:=Nat.lt_of_le_of_ne (o b) H;have G:=Q1 (QW (·.2=b) (Z7 z S));omega}
  obtain⟨T,v0,u,E,F⟩:=ih (S.erase z) r t x C;exact⟨T,v0.trans (Z7 z S),u,E,F⟩
theorem Wp {α β:Type*} [DecidableEq α] [DecidableEq β] : ∀(r:ℕ) (S:Finset (α×β)),#S=2*r->(∀a,#(S.filter (·.1=a))<=r)->(∀b,#(S.filter (·.2=b))<=r)->∃f:Fin r->(α×β)×(α×β),(∀i,(f i).1∈S/\(f i).2∈S/\(f i).1.1≠(f i).2.1/\(f i).1.2≠(f i).2.2)/\(∀i j,i≠j->(f i).1≠(f j).1/\(f i).1≠(f j).2/\(f i).2≠(f j).1/\(f i).2≠(f j).2):=by
 intro r
 induction r with
 | zero=>
  intro S _ _ _;exact⟨λi=>(Fin.elim0 i),λi=>(Fin.elim0 i),λi=>(Fin.elim0 i)⟩
 | succ r ih=>
  intro S vm ve v9;have e:∀p q:α×β,p∈S->q∈S->p.1≠q.1->p.2≠q.2->(∀a,#((S.erase p |>.erase q).filter (·.1=a))<=r)->(∀b,#((S.erase p |>.erase q).filter (·.2=b))<=r)->∃f:Fin (r+1)->(α×β)×(α×β),(∀i,(f i).1∈S/\(f i).2∈S/\(f i).1.1≠(f i).2.1/\(f i).1.2≠(f i).2.2)/\(∀i j,i≠j->(f i).1≠(f j).1/\(f i).1≠(f j).2/\(f i).2≠(f j).1/\(f i).2≠(f j).2):=by
   intro p q d c H v0 vu h0;have vi:p≠q:=λh=>H (Q7 Qq h);have T:q∈S.erase p:=Qf ⟨vi.symm,c⟩;have vp:#((S.erase p).erase q)=2*r:=(by rw [Q9 T,Q9 d];omega);obtain⟨f',vl,hh⟩:=ih ((S.erase p).erase q) vp vu h0;let f:Fin (r+1)->(α×β)×(α×β):=λi=>if h:i.1 < r then f' ⟨i.1,h⟩ else (p,q);refine⟨f,?_,?_⟩
   {
 intro i;dsimp only [f];split_ifs with hi
 {have h:=vl ⟨i.1,hi⟩;exact⟨Q5 (Q5 h.1),Q5 (Q5 h.2.1),h.2.2.1,h.2.2.2⟩}
 {exact⟨d,c,H,v0⟩}}
   {
 intro i j vk;dsimp only [f]
 by_cases hi:i.1 < r<;>by_cases hj:j.1 < r;{rw [Qk hi,Qk hj];exact hh ⟨i.1,hi⟩ ⟨j.1,hj⟩ (λh=>vk (Fin.ext (Q7 (Fin.val:Fin r->ℕ) h)))};{rw [Qk hi,QD hj];have h:=vl ⟨i.1,hi⟩;have h7:(f' ⟨i.1,hi⟩).1≠q:=(O h.1).1;have h8:(f' ⟨i.1,hi⟩).1≠p:=(O (O h.1).2).1;have h5:(f' ⟨i.1,hi⟩).2≠q:=(O h.2.1).1;have h6:(f' ⟨i.1,hi⟩).2≠p:=(O (O h.2.1).2).1;exact⟨h8,h7,h6,h5⟩};{rw [QD hi,Qk hj];have h:=vl ⟨j.1,hj⟩;have h7:(f' ⟨j.1,hj⟩).1≠q:=(O h.1).1;have h8:(f' ⟨j.1,hj⟩).1≠p:=(O (O h.1).2).1;have h5:(f' ⟨j.1,hj⟩).2≠q:=(O h.2.1).1;have h6:(f' ⟨j.1,hj⟩).2≠p:=(O (O h.2.1).2).1;exact⟨h8.symm,h6.symm,h7.symm,h5.symm⟩}
 {exfalso;exact vk (Fin.ext (by omega))}}
  have g:∀p q:α×β,p∈S->q∈S->p≠q->∀a,#((S.erase p |>.erase q).filter (·.1=a)) =
    #(S.filter (·.1=a)) - (if p.1=a then 1 else 0) - (if q.1=a then 1 else 0):=by
   intro p q d c vi a;have w:(S.erase p).filter (·.1=a)=if p.1=a then (S.filter (·.1=a)).erase p else S.filter (·.1=a):=by
    split_ifs with m;{ext z;simp only [Qp,Zi];tauto};{ext z;simp only [Qp,Zi];exact⟨λ⟨⟨_,A⟩,N⟩=>⟨A,N⟩,λ⟨A,N⟩=>⟨⟨λh=>m (h▸N),A⟩,N⟩⟩}
   have L:((S.erase p).erase q).filter (·.1=a) =
     if q.1=a then ((S.erase p).filter (·.1=a)).erase q else (S.erase p).filter (·.1=a):=by
    split_ifs with o;{ext z;simp only [Qp,Zi];tauto};{ext z;simp only [Qp,Zi];exact⟨λ⟨⟨_,A⟩,N⟩=>⟨A,N⟩,λ⟨A,N⟩=>⟨⟨λh=>o (h▸N),A⟩,N⟩⟩}
   rw [L]
   by_cases m:p.1=a<;>by_cases o:q.1=a;{rw [QK o,QK m,QK o,w,QK m];have v6:p∈S.filter (·.1=a):=J ⟨d,m⟩;have T:q∈(S.filter (·.1=a)).erase p:=Qf ⟨vi.symm,J ⟨c,o⟩⟩;rw [Q9 T,Q9 v6]};{rw [QE o,QK m,QE o,w,QK m];rw [Q9 (J ⟨d,m⟩),Nat.sub_zero]};{rw [QK o,QE m,QK o,w,QE m];rw [Q9 (J ⟨c,o⟩),Nat.sub_zero]};{rw [QE o,QE m,QE o,w,QE m];simp}
  have k:∀p q:α×β,p∈S->q∈S->p≠q->∀b,#((S.erase p |>.erase q).filter (·.2=b)) =
    #(S.filter (·.2=b)) - (if p.2=b then 1 else 0) - (if q.2=b then 1 else 0):=by
   intro p q d c vi b;have w:(S.erase p).filter (·.2=b)=if p.2=b then (S.filter (·.2=b)).erase p else S.filter (·.2=b):=by
    split_ifs with l;{ext z;simp only [Qp,Zi];tauto};{ext z;simp only [Qp,Zi];exact⟨λ⟨⟨_,A⟩,M⟩=>⟨A,M⟩,λ⟨A,M⟩=>⟨⟨λh=>l (h▸M),A⟩,M⟩⟩}
   have L:((S.erase p).erase q).filter (·.2=b) =
     if q.2=b then ((S.erase p).filter (·.2=b)).erase q else (S.erase p).filter (·.2=b):=by
    split_ifs with B;{ext z;simp only [Qp,Zi];tauto};{ext z;simp only [Qp,Zi];exact⟨λ⟨⟨_,A⟩,M⟩=>⟨A,M⟩,λ⟨A,M⟩=>⟨⟨λh=>B (h▸M),A⟩,M⟩⟩}
   rw [L]
   by_cases l:p.2=b<;>by_cases B:q.2=b;{rw [QK B,QK l,QK B,w,QK l];have v6:p∈S.filter (·.2=b):=J ⟨d,l⟩;have T:q∈(S.filter (·.2=b)).erase p:=Qf ⟨vi.symm,J ⟨c,B⟩⟩;rw [Q9 T,Q9 v6]};{rw [QE B,QK l,QE B,w,QK l];rw [Q9 (J ⟨d,l⟩),Nat.sub_zero]};{rw [QK B,QE l,QK B,w,QE l];rw [Q9 (J ⟨c,B⟩),Nat.sub_zero]};{rw [QE B,QE l,QE B,w,QE l];simp}
  by_cases vs:∃a,#(S.filter (·.1=a))=r+1
  {
 obtain⟨a,ha⟩:=vs
 by_cases v4:∃b,#(S.filter (·.2=b))=r+1
 {
 obtain⟨b,hb⟩:=v4
 by_cases v1:(a,b)∈S
 {
 let vq:=S.filter (·.1=a)∪S.filter (·.2=b);have vo:S.filter (·.1=a)∩S.filter (·.2=b)={(a,b)}:=(by ext z;simp only [QV,Qp,Q,ZW];exact⟨λ⟨⟨_,w⟩,⟨_,L⟩⟩=>⟨w,L⟩,λ⟨w,L⟩=>by have h9:z=(a,b):=Qo w L;exact⟨⟨h9▸v1,w⟩,⟨h9▸v1,L⟩⟩⟩);have hl:#vq=2*r+1:=(by have:=ZY (S.filter (·.1=a)) (S.filter (·.2=b));rw [vo,Zd,ha,hb] at this;dsimp only [vq];omega);have h3:vq⊆S:=QY (Qc _ S) (Qc _ S);have E:0<#(S\vq):=(by rw [Qh h3];omega);obtain⟨q,hq⟩:=Qb E;obtain⟨c,hg⟩:=Q3 hq;have o:q.1≠a:=λh=>hg (QU _ (J ⟨c,h⟩));have B:q.2≠b:=λh=>hg (Z3 _ (J ⟨c,h⟩));refine e (a,b) q v1 c o.symm B.symm ?_ ?_
 {
 intro a';rw [g (a,b) q v1 c (λh=>o (Q7 Qq h).symm) a']
 by_cases v8:a'=a;{subst v8;simp [ha]}
 {
 by_cases F:#(S.filter (·.1=a'))=r+1
 {
 have t:Disjoint (S.filter (·.1=a)) (S.filter (·.1=a')):=QA λz z1 z2=>v8 ((I z2).2.symm.trans (I z1).2);have v3:S.filter (·.1=a)∪S.filter (·.1=a')=S:=QC (QY (Qc _ S) (Qc _ S))
   (by rw [QN t,ha,F];omega)
 have V:q.1=a':=by
  have vv:q∈S.filter (·.1=a)∪S.filter (·.1=a'):=v3.symm▸c;rcases Zq vv with w|L
  {exact(o (I w).2).elim};{exact(I L).2}
 rw [QE (Ne.symm v8),QK V,F];omega}
 {have:=ve a';omega}}}
 {
 intro b';rw [k (a,b) q v1 c (λh=>o (Q7 Qq h).symm) b']
 by_cases v7:b'=b;{subst v7;simp [hb]}
 {
 by_cases F:#(S.filter (·.2=b'))=r+1
 {
 have t:Disjoint (S.filter (·.2=b)) (S.filter (·.2=b')):=QA λz z1 z2=>v7 ((I z2).2.symm.trans (I z1).2);have v3:S.filter (·.2=b)∪S.filter (·.2=b')=S:=QC (QY (Qc _ S) (Qc _ S))
   (by rw [QN t,hb,F];omega)
 have U:q.2=b':=by
  have vv:q∈S.filter (·.2=b)∪S.filter (·.2=b'):=v3.symm▸c;rcases Zq vv with w|L
  {exact(B (I w).2).elim};{exact(I L).2}
 rw [QE (Ne.symm v7),QK U,F];omega}
 {have:=v9 b';omega}}}}
 {
 let vR:=S.filter (·.1=a);let C:=S.filter (·.2=b);have t:Disjoint vR C:=QA λz z1 z2=>by
  have hz:z=(a,b):=Qo (I z1).2 (I z2).2;exact v1 (hz▸(I z1).1)
 let eR:Fin (r+1)≃vR:=(Fintype.equivFinOfCardEq (by simp [vR,ha])).symm;let eC:Fin (r+1)≃C:=(Fintype.equivFinOfCardEq (by simp [C,hb])).symm;refine⟨λi=>((eR i).1,(eC i).1),?_,?_⟩
 {
 intro i;have w:=I (eR i).2;have L:=I (eC i).2;have H:(eR i).1.1≠(eC i).1.1:=λh=>by
  have h4:(eC i).1=(a,b):=Qo (h.symm.trans w.2) L.2;exact v1 (h4▸L.1)
 have v0:(eR i).1.2≠(eC i).1.2:=λh=>by
  have h4:(eR i).1=(a,b):=Qo w.2 (h.trans L.2);exact v1 (h4▸w.1)
 exact⟨w.1,L.1,H,v0⟩}
 {intro i j vk;refine⟨λh=>vk (eR.injective (Q4 h)),λh=>Q8 t (eR i).2 (by dsimp only at h;exact h.symm▸(eC j).2),λh=>Q8 t (by dsimp only at h;exact h.symm▸(eR j).2) (eC i).2,λh=>vk (eC.injective (Q4 h))⟩}}}
 {
 push Not at v4;have n:∀b,#(S.filter (·.2=b))<=r:=λb=>Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (v9 b) (v4 b))
 by_cases vc:∃a',a'≠a/\#(S.filter (·.1=a'))=r+1
 {
 obtain⟨a',Z,v8⟩:=vc;have G:0<#(S.filter (·.1=a)):=(by omega);obtain⟨p,hp⟩:=Qb G;obtain⟨d,m⟩:=I hp;have vn:1<=r:=(by have w:1<=#(S.filter (·.2=p.2)):=Qy ⟨p,J ⟨d,rfl⟩⟩;have L:=n p.2;omega);have v5:∃q∈S.filter (·.1=a'),q.2≠p.2:=by
  by_contra vj;push Not at vj;have P:S.filter (·.1=a')⊆{(a',p.2)}:=λz hz=>by
   rw [Q];exact Qo (I hz).2 (vj z hz)
  have:=Q1 P;rw [v8,Zd] at this;omega
 obtain⟨q,hq,vf⟩:=v5;obtain⟨c,V⟩:=I hq;refine e p q d c (by rw [m,V];exact Z.symm) vf.symm ?_ ?_
 {
 intro x;rw [g p q d c (λh=>Z (by rw [<- V,<- h,m])) x]
 by_cases w:x=a;{subst w;rw [QK m,ha];omega}
 {
 by_cases L:x=a';{subst L;rw [QE (by rw [m];exact Ne.symm w),QK V,v8];omega}
 {
 have t:Disjoint (S.filter (·.1=a)) (S.filter (·.1=a')):=QA λz z1 z2=>Z ((I z2).2.symm.trans (I z1).2);have v3:S.filter (·.1=a)∪S.filter (·.1=a')=S:=QC (QY (Qc _ S) (Qc _ S))
   (by rw [QN t,ha,v8];omega)
 have X:S.filter (·.1=x)=∅:=by
  ext z;simp only [Qp,Ql,iff_false];rintro⟨A,rfl⟩;rcases Zq (v3.symm▸A) with N|hd
  {exact w (I N).2};{exact L (I hd).2}
 rw [X];simp}}}
 {intro y;rw [k p q d c (λh=>Z (by rw [<- V,<- h,m])) y];have:=n y;omega}}
 {
 push Not at vc;have G:0<#(S.filter (·.1=a)):=(by omega);obtain⟨p,hp⟩:=Qb G;obtain⟨d,m⟩:=I hp;let v:=S\S.filter (·.1=a);have v2:#v=r+1:=(by rw [Qh (Qc _ S),vm,ha];omega);have vz:#(v.filter (·.2=p.2))<=r - 1:=by
  have P:insert p (v.filter (·.2=p.2))⊆S.filter (·.2=p.2):=(by refine Zg (J ⟨d,rfl⟩) λz hz=>?_;exact J ⟨(Q3 (I hz).1).1,(I hz).2⟩);have W:p∉v.filter (·.2=p.2):=λh=>(Q3 (I h).1).2 hp;have vy:=Q1 P;rw [QQ W] at vy;have:=n p.2;omega
 have D:0<#(v.filter (λz=>¬z.2=p.2)):=(by have vx:=ZK (s:=v) (λz=>z.2=p.2);omega);obtain⟨q,hq⟩:=Qb D;obtain⟨vw,vf⟩:=I hq;obtain⟨c,hf⟩:=Q3 vw;have o:q.1≠a:=λh=>hf (J ⟨c,h⟩);refine e p q d c (by rw [m];exact o.symm) (Ne.symm vf) ?_ ?_
 {
 intro x;rw [g p q d c (λh=>o (h▸m)) x]
 by_cases w:x=a;{subst w;rw [QK m,ha];omega}
 {have hm:#(S.filter (·.1=x))<=r:=Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (ve x) (vc x w));omega}}
 {intro y;rw [k p q d c (λh=>o (h▸m)) y];have:=n y;omega}}}}
  {
 push Not at vs;have u:∀a,#(S.filter (·.1=a))<=r:=λa=>Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (ve a) (vs a))
 by_cases v4:∃b,#(S.filter (·.2=b))=r+1
 {
 obtain⟨b,hb⟩:=v4
 by_cases vd:∃b',b'≠b/\#(S.filter (·.2=b'))=r+1
 {
 obtain⟨b',Y,v7⟩:=vd;have G:0<#(S.filter (·.2=b)):=(by omega);obtain⟨p,hp⟩:=Qb G;obtain⟨d,l⟩:=I hp;have vn:1<=r:=(by have w:1<=#(S.filter (·.1=p.1)):=Qy ⟨p,J ⟨d,rfl⟩⟩;have L:=u p.1;omega);have v5:∃q∈S.filter (·.2=b'),q.1≠p.1:=by
  by_contra vj;push Not at vj;have P:S.filter (·.2=b')⊆{(p.1,b')}:=λz hz=>by
   rw [Q];exact Qo (vj z hz) (I hz).2
  have:=Q1 P;rw [v7,Zd] at this;omega
 obtain⟨q,hq,vg⟩:=v5;obtain⟨c,U⟩:=I hq;refine e p q d c vg.symm (by rw [l,U];exact Y.symm) ?_ ?_
 {intro x;rw [g p q d c (λh=>Y (by rw [<- U,<- h,l])) x];have:=u x;omega}
 {
 intro y;rw [k p q d c (λh=>Y (by rw [<- U,<- h,l])) y]
 by_cases w:y=b;{subst w;rw [QK l,hb];omega}
 {
 by_cases L:y=b';{subst L;rw [QE (by rw [l];exact Ne.symm w),QK U,v7];omega}
 {
 have t:Disjoint (S.filter (·.2=b)) (S.filter (·.2=b')):=QA λz z1 z2=>Y ((I z2).2.symm.trans (I z1).2);have v3:S.filter (·.2=b)∪S.filter (·.2=b')=S:=QC (QY (Qc _ S) (Qc _ S))
   (by rw [QN t,hb,v7];omega)
 have X:S.filter (·.2=y)=∅:=by
  ext z;simp only [Qp,Ql,iff_false];rintro⟨A,rfl⟩;rcases Zq (v3.symm▸A) with M|hc
  {exact w (I M).2};{exact L (I hc).2}
 rw [X];simp}}}}
 {
 push Not at vd;have G:0<#(S.filter (·.2=b)):=(by omega);obtain⟨p,hp⟩:=Qb G;obtain⟨d,l⟩:=I hp;let v:=S\S.filter (·.2=b);have v2:#v=r+1:=(by rw [Qh (Qc _ S),vm,hb];omega);have vt:#(v.filter (·.1=p.1))<=r - 1:=by
  have P:insert p (v.filter (·.1=p.1))⊆S.filter (·.1=p.1):=(by refine Zg (J ⟨d,rfl⟩) λz hz=>?_;exact J ⟨(Q3 (I hz).1).1,(I hz).2⟩);have W:p∉v.filter (·.1=p.1):=λh=>(Q3 (I h).1).2 hp;have vy:=Q1 P;rw [QQ W] at vy;have:=u p.1;omega
 have D:0<#(v.filter (λz=>¬z.1=p.1)):=(by have vx:=ZK (s:=v) (λz=>z.1=p.1);omega);obtain⟨q,hq⟩:=Qb D;obtain⟨vw,vg⟩:=I hq;obtain⟨c,he⟩:=Q3 vw;have B:q.2≠b:=λh=>he (J ⟨c,h⟩);refine e p q d c (Ne.symm vg) (by rw [l];exact B.symm) ?_ ?_
 {intro x;rw [g p q d c (λh=>B (h▸l)) x];have:=u x;omega}
 {
 intro y;rw [k p q d c (λh=>B (h▸l)) y]
 by_cases w:y=b;{subst w;rw [QK l,hb];omega}
 {have hm:#(S.filter (·.2=y))<=r:=Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (v9 y) (vd y w));omega}}}}
 {
 push Not at v4;have n:∀b,#(S.filter (·.2=b))<=r:=λb=>Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (v9 b) (v4 b));have G:0<#S:=(by omega);obtain⟨p,d⟩:=Qb G;let vr:=S.filter (·.1=p.1)∪S.filter (·.2=p.2);have va:p∈S.filter (·.1=p.1)∩S.filter (·.2=p.2):=R ⟨J ⟨d,rfl⟩,J ⟨d,rfl⟩⟩;have hk:#vr<#S:=(by have w:=ZY (S.filter (·.1=p.1)) (S.filter (·.2=p.2));have L:1<=#(S.filter (·.1=p.1)∩S.filter (·.2=p.2)):=Qy ⟨p,va⟩;have hn:=u p.1;have ho:=n p.2;dsimp only [vr];omega);have vb:vr⊆S:=QY (Qc _ S) (Qc _ S);have E:0<#(S\vr):=(by rw [Qh vb];omega);obtain⟨q,hq⟩:=Qb E;obtain⟨c,vh⟩:=Q3 hq;have H:p.1≠q.1:=λh=>vh (QU _ (J ⟨c,h.symm⟩));have v0:p.2≠q.2:=λh=>vh (Z3 _ (J ⟨c,h.symm⟩));refine e p q d c H v0 ?_ ?_
 {intro x;rw [g p q d c (λh=>H (Q7 Qq h)) x];have:=u x;omega}
 {intro y;rw [k p q d c (λh=>H (Q7 Qq h)) y];have:=n y;omega}}}
theorem Wq {α β:Type*} [DecidableEq α] [DecidableEq β] (S:Finset (α×β)) (r:ℕ) (e:2*r<=#S) (c:∀a,#(S.filter (·.1=a))<=#S - r) (d:∀b,#(S.filter (·.2=b))<=#S - r) : ∃f:Fin r->(α×β)×(α×β),(∀i,(f i).1∈S/\(f i).2∈S/\(f i).1.1≠(f i).2.1/\(f i).1.2≠(f i).2.2)/\(∀i j,i≠j->(f i).1≠(f j).1/\(f i).1≠(f j).2/\(f i).2≠(f j).1/\(f i).2≠(f j).2):=by
 obtain⟨T,m,h,k,l⟩:=Wo (#S - 2*r) S r (by omega) c d;obtain⟨f,g,n⟩:=Wp r T h k l;exact⟨f,λi=>⟨m (g i).1,m (g i).2.1,(g i).2.2.1,(g i).2.2.2⟩,n⟩
lemma Wr {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (m:b∈L) (k:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (l:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) {x y:Fin n} (f:x∈b) (d:y∈univ\b) (g:∀a∈(L.erase b).filter (λe=>2<=#(e∩(univ\b))),x∉a) : ({x,y}:Finset (Fin n))∈L:=by
 let U:=univ\b;have F:x≠y:=λh=>Q8 (QL:Disjoint b U) f (h▸d);obtain⟨e,D,v,u⟩:=l x y F;have B:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸u) d;have C:#(e∩U)<=1:=by
  by_contra G;have w:2<=#(e∩U):=(by omega);exact g e (J ⟨Qf ⟨B,D⟩,w⟩) v
 have A:#(e∩b)<=1:=k e D b m B;have r:e={x,y}:=by
  ext z;simp only [Q0,Q];constructor
  {
 intro s
 by_cases t:z∈b;{left;have o:z∈e∩b:=R ⟨s,t⟩;have q:x∈e∩b:=R ⟨v,f⟩;exact Zp.mp A z o x q}
 {right;have E:z∈U:=Qg ⟨Qd _,t⟩;have o:z∈e∩U:=R ⟨s,E⟩;have p:y∈e∩U:=R ⟨u,d⟩;exact Zp.mp C z o y p}}
  {rintro (rfl|rfl)<;>assumption}
 rwa [<- r]
lemma Ws {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) {x:Fin n} (d:x∈b) (g:∃a∈(L.erase b).filter (λe=>2<=#(e∩(univ\b))),x∈a) : (#(((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)).filter (λe=>e.1=x)))<=#(univ\b) - 2:=by
 let U:=univ\b;let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);obtain⟨a,k,t⟩:=g;have F:a∈L:=(O (I k).1).2;have S:2<=#(a∩U):=(I k).2;have u:(G.filter (λe=>e.1=x)).image Qv⊆U\(a∩U):=by
  intro y V;obtain⟨p,W,rfl⟩:=Q2 V;obtain⟨C,A⟩:=I W;obtain⟨i,B⟩:=I C;have r:p.2∈U:=(Qs i).2;refine Qg ⟨r,λhyaU=>?_⟩;have w:p.2∈a:=(K hyaU).1;have s:x≠p.2:=λh=>Q8 (QL:Disjoint b U) d (h▸r);have H:3<=#a:=(by have l:x∉a∩U:=λhxU=>Q8 (QL:Disjoint b U) d (K hxU).2;have:=Q1 (Zg t (Zu (s₁:=a) (s₂:=U)));rw [QQ l] at this;omega);have D:a≠{x,p.2}:=λh=>by rw [h,Q6 s] at H;omega
  have j:({x,p.2}:Finset (Fin n))∈L:=A▸B;have m:({x,p.2}:Finset (Fin n))⊆a∩{x,p.2}:=(by intro z P;simp only [Q0,Q] at P;rcases P with rfl|rfl<;>exact R (by simp [t,w]));have T:2<=#(a∩{x,p.2}):=(Q6 s).symm▸Q1 m;have X:=f a F {x,p.2} j D;omega
 have v:QR Qv ((G.filter (λe=>e.1=x)):Set (Fin n×Fin n)):=(by intro N q M o E;exact Qo ((I q).2.trans (I o).2.symm) E)
 calc #(G.filter (λe=>e.1=x))
     = #((G.filter (λe=>e.1=x)).image Qv):=(QF v).symm
   _<=#(U\(a∩U)):=Q1 u
   _=#U - #(a∩U):=Qh Qt
   _<=#U - 2:=by omega
lemma Wt {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (g:Finset (Finset (Fin n))) (e:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\g)->Fin k) (d:∀A B,A≠B->(A.1∩B.1).Nonempty->e A≠e B) :
 let U:=univ\b;
 let LU':=((L.erase b).filter (λa=>2<=#(a∩U)))\g;
 let Slots:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∀A:LU',e A=cy.1->cy.2∉A.1);
 #Slots+∑a∈LU',#(a∩U)=k*#U:=by
 intro U LU' Slots;let i:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∃A:LU',e A=cy.1/\cy.2∈A.1);have M:#Slots+#i=k*#U:=by
  have W:=ZK (s:=(univ:Finset (Fin k))×ˢU)
   (λcy=>∀A:LU',e A=cy.1->cy.2∉A.1)
  rw [card_product,QO,QZ] at W;have j:((univ:Finset (Fin k))×ˢU).filter (λcy=>¬ ∀A:LU',e A=cy.1->cy.2∉A.1)=i:=(by ext cy;simp only [Qp,i];push Not;rfl);rwa [j] at W
 have l:#i=∑a∈LU',#(a∩U):=by
  let F:Finset (Finset (Fin n))->Finset (Fin k×Fin n):=λ_=>∅;have S:i=LU'.attach.biUnion (λA=>(A.1∩U).image (λy=>(e A,y))):=by
   ext ⟨c,y⟩;simp only [i,Qp,ZD,Qd,Z2,Za,QH,Z4,QV,ZW];constructor
   {rintro⟨G,A,T,H⟩;exact⟨A,y,⟨H,G⟩,T,rfl⟩};{rintro⟨A,X,⟨C,z⟩,rfl,rfl⟩;exact⟨z,A,rfl,C⟩}
  have v:(LU'.attach:Set LU').PairwiseDisjoint (λA=>(A.1∩U).image (λy=>(e A,y))):=(by intro E _ D _ N;change Disjoint _ _;rw [Qm];intro p u t;obtain⟨x,o,rfl⟩:=Q2 u;obtain⟨V,m,P⟩:=Q2 t;rcases Qa P with ⟨w,q⟩;exact d E D N ⟨x,R ⟨(K o).1,q▸(K m).1⟩⟩ w.symm);rw [S,QI v];have r:∀A∈LU'.attach,#((A.1∩U).image (λy=>(e A,y)))=#(A.1∩U):=(by intro A _;exact QJ _ (λ_ _ h=>(Qa h).2));rw [Qu rfl r,sum_attach (s:=LU') (f:=λa=>#(a∩U))]
 omega
theorem Wu {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (C:b∈L) (v:∀a∈L,2<=#a) (q:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (u:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:Finset (Finset (Fin n))) (o:l⊆(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (d:∀a∈l,Disjoint a b) (r:∀a₁∈l,∀a₂∈l,a₁≠a₂->Disjoint a₁ a₂) (w:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\l)->Fin k) (m:∀A B,A≠B->(A.1∩B.1).Nonempty->w A≠w B) (E:k=#b) (D:1<=#(univ\b)) (hB0_le :
 let U:=univ\b;
 let LU:=(L.erase b).filter (λa=>2<=#(a∩U));
 let LU':=LU\l;
 let B₀:=b.filter (λx=>∀a∈LU,x∉a);
 let Slots:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∀A:LU',w A=cy.1->cy.2∉A.1);
 #B₀<=#Slots) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;let LU:=(L.erase b).filter (λa=>2<=#(a∩U));let LU':=LU\l;let B₀:=b.filter (λx=>∀a∈LU,x∉a);let Slots:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∀A:LU',w A=cy.1->cy.2∉A.1);have vn:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega)
 by_cases X:∃H:Fin k,∀A:LU',w A≠H
 {
 obtain⟨H,v4⟩:=X;have vw:1<=k:=(by have:0 < k:=Fin.pos H;omega);let f:(c:Fin k)->c≠H->Fin (k - 1):=λc W=>if h:c.1 < H.1 then ⟨c.1,by have:=H.isLt;omega⟩
  else ⟨c.1 - 1,by have:=c.isLt;have vx:c.1≠H.1:=λhe=>W (Fin.ext he);omega⟩
 have vc:∀T (h1:T≠H) S (h2:S≠H),f T h1=f S h2->T=S:=by
  intro T h1 S h2 v3;have hv:=Q7 Fin.val v3;have h8:T.1≠H.1:=λh=>h1 (Fin.ext h);have h7:S.1≠H.1:=λh=>h2 (Fin.ext h);dsimp only [f] at hv
  by_cases a1:T.1 < H.1<;>by_cases a2:S.1 < H.1<;>simp only [a1,a2,↓reduceDIte] at hv<;>exact Fin.ext (by omega)
 refine NB.Wj L b C v q u l o
  d r ⟨λA=>f (w A) (v4 A),λA B W hmeet v3=>m A B W hmeet (vc (w A) (v4 A) (w B) (v4 B) v3)⟩ (by omega)}
 {
 push Not at X;let eB:B₀≃Fin #B₀:=B₀.equivFin
 let eS:Slots≃Fin #Slots:=Slots.equivFin
 let g:B₀->Slots:=λx=>eS.symm (Fin.castLE hB0_le (eB x));have vb:QP g:=λZ Y h=>eB.injective (Fin.ext (by simpa using Q7 Fin.val (eS.symm.injective h)));let P:Fin k->Finset (Fin n×Fin n):=λc=>(B₀.attach.filter (λx=>(g x).1.1=c)).image (λx=>(x.1,(g x).1.2));let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);refine NB.Wi L b C v q u l o d r
  w m (by dsimp only [U] at vn;omega) P ?_ ?_ ?_ ?_ ?_ ?_
 {intro c e he;obtain⟨x,hx,rfl⟩:=Q2 he;have V:=I x.2;have v0:(g x).1.2∈U:=(Qs (I (g x).2).1).2;exact J ⟨Zc ⟨V.1,v0⟩,Wr L b C q u V.1 v0 V.2⟩};{intro c hc N h9 M W;obtain⟨Z,v2,rfl⟩:=Q2 N;obtain⟨Y,v1,rfl⟩:=Q2 M;have vg:Z≠Y:=λh=>W (by rw [h]);refine⟨λh=>vg (Q4 h),λh=>?_⟩;have h4:(g Z).1.1=c:=(I v2).2;have h3:(g Y).1.1=c:=(I v1).2;exact vg (vb (Q4 (Qo (h4.trans h3.symm) h)))};{intro c e he;obtain⟨x,hx,rfl⟩:=Q2 he;have V:=I x.2;have vy:(g x).1.1=c:=(I hx).2;have vv:=(I (g x).2).2;refine⟨λA _ hxA=>V.2 A.1 (Q3 A.2).1 hxA,λA hAc=>vv A (hAc.trans vy.symm)⟩};{intro T S W;rw [Qm];intro e N M;obtain⟨Z,v2,rfl⟩:=Q2 N;obtain⟨Y,v1,v3⟩:=Q2 M;have vs:Y=Z:=Q4 (Qa v3).1;subst vs;exact W ((I v2).2.symm.trans (I v1).2)}
 {
 intro x vr
 by_cases v5:x∈B₀
 {
 have v8:#(G.filter (λe=>e.1=x))<=#U:=by
  have v6:G.filter (λe=>e.1=x)⊆(b×ˢU).filter (λe=>e.1=x):=QW _ (Qc _ _)
  calc #(G.filter (λe=>e.1=x))
      <=#((b×ˢU).filter (λe=>e.1=x)):=Q1 v6
    _=#(((b×ˢU).filter (λe=>e.1=x)).image Qv):=by
        rw [QF];intro h6 N h5 M v3;exact Qo ((I N).2.trans (I M).2.symm) v3
    _<=#U:=Q1 λy hy=>by
        obtain⟨p,hp,rfl⟩:=Q2 hy;exact(Qs (I hp).1).2
 let x':B₀:=⟨x,v5⟩;have v9:(x,(g x').1.2)∈univ.biUnion P:=Z1 ⟨(g x').1.1,Qd _,Qw ⟨x',J ⟨QH _ _,rfl⟩,rfl⟩⟩;have va:(x,(g x').1.2)∈G:=(by have V:=I v5;have v0:(g x').1.2∈U:=(Qs (I (g x').2).1).2;exact J ⟨Zc ⟨V.1,v0⟩,Wr L b C q u V.1 v0 V.2⟩);have v6:((G\univ.biUnion P).filter (λe=>e.1=x))⊆(G.filter (λe=>e.1=x)).erase (x,(g x').1.2):=(by intro e he;obtain⟨vd,vl⟩:=I he;obtain⟨h0,vz⟩:=Q3 vd;exact Qf ⟨λh=>vz (h▸v9),J ⟨h0,vl⟩⟩);have vu:=Q1 v6;have vo:(x,(g x').1.2)∈G.filter (λe=>e.1=x):=J ⟨va,rfl⟩;rw [Q9 vo] at vu;dsimp only [G,U] at vu v8 vn ⊢;omega}
 {
 have vl:∃a∈LU,x∈a:=by
  by_contra vt;push Not at vt;exact v5 (J ⟨vr,vt⟩)
 have h1:=Ws L b q vr vl;have h2:=Q1 (QW (λe:Fin n×Fin n=>e.1=x) (Zo (s:=G) (t:=univ.biUnion P)));dsimp only [G,U] at h2 vn ⊢;omega}}
 {
 intro c;dsimp only;obtain⟨vk,vf⟩:=X c;let F:=(LU'.attach.filter (λA=>w A=c)).image Subtype.val;have vh:1<=#F:=Qy ⟨vk.1,Qw ⟨vk,J ⟨QH _ _,vf⟩,rfl⟩⟩;have hB:#(F.biUnion (λa=>a∩b))<=#F:=by
  calc #(F.biUnion (λa=>a∩b))<=∑a∈F,#(a∩b):=Zz
    _<=∑_a∈F,1:=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;have hm:=(I (Q3 A.2).1).1;exact q A.1 (O hm).2 b C (O hm).1
    _=#F:=by simp
 have hU:2*#F<=#(F.biUnion (λa=>a∩U)):=by
  have vm:(F:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=by
   intro a₁ N a₂ M W;obtain⟨vj,vq,rfl⟩:=Q2 N;obtain⟨vi,vp,rfl⟩:=Q2 M
   have ve:Disjoint vj.1 vi.1:=ZH (by
    by_contra v7;exact m vj vi (λh=>W (Q7 Subtype.val h))
     (Zh v7)
     ((I vq).2.trans (I vp).2.symm))
   exact QA λz hz₁ hz₂=>Q8 ve (K hz₁).1 (K hz₂).1
  rw [QI vm]
  calc 2*#F=∑_a∈F,2:=by rw [Qi,Qj,Qn]
    _<=∑a∈F,#(a∩U):=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;exact(I (Q3 A.2).1).2
 dsimp only [F,LU',LU,U] at hB hU ⊢;omega}}
theorem Wv {n k:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (C:b∈L) (v:∀a∈L,2<=#a) (g:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (o:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (d:Finset (Finset (Fin n))) (q:d⊆(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (l:∀a∈d,Disjoint a b) (r:∀a₁∈d,∀a₂∈d,a₁≠a₂->Disjoint a₁ a₂) (w:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\d)->Fin k) (m:∀A B,A≠B->(A.1∩B.1).Nonempty->w A≠w B) (D:k=#b+1) (E:2<=#(univ\b)) (u:∀c:Fin k,∃A:↑(((L.erase b).filter (λa=>2<=#(a∩(univ\b))))\d),w A=c) (hSlots :
 let U:=univ\b;
 let LU:=(L.erase b).filter (λa=>2<=#(a∩U));
 let LU':=LU\d;
 let B₀:=b.filter (λx=>∀a∈LU,x∉a);
 let Slots:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∀A:LU',w A=cy.1->cy.2∉A.1);
 2*#B₀<=#Slots/\(∀c,#(Slots.filter (·.1=c))<=#Slots - #B₀)/\(∀y,#(Slots.filter (·.2=y))<=#Slots - #B₀)) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;let LU:=(L.erase b).filter (λa=>2<=#(a∩U));let LU':=LU\d;let B₀:=b.filter (λx=>∀a∈LU,x∉a);let Slots:=((univ:Finset (Fin k))×ˢU).filter (λcy=>∀A:LU',w A=cy.1->cy.2∉A.1);have vf:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega);obtain⟨f,W,vc⟩:=Wq Slots #B₀ hSlots.1 hSlots.2.1 hSlots.2.2;let T:B₀≃Fin #B₀:=B₀.equivFin
 let P:Fin k->Finset (Fin n×Fin n):=λc=>(B₀.attach.filter (λx=>(f (T x)).1.1=c)).image (λx=>(x.1,(f (T x)).1.2))∪(B₀.attach.filter (λx=>(f (T x)).2.1=c)).image (λx=>(x.1,(f (T x)).2.2));let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);refine NB.Wi L b C v g o d q l r
  w m (by dsimp only [U] at vf;omega) P ?_ ?_ ?_ ?_ ?_ ?_
 {
 intro c e he;rcases Zq he with h1|h2
 {obtain⟨x,_,rfl⟩:=Q2 h1;have V:=I x.2;have v7:(f (T x)).1.2∈U:=(Qs (I (W (T x)).1).1).2;exact J ⟨Zc ⟨V.1,v7⟩,Wr L b C g o V.1 v7 V.2⟩}
 {obtain⟨x,_,rfl⟩:=Q2 h2;have V:=I x.2;have v7:(f (T x)).2.2∈U:=(Qs (I (W (T x)).2.1).1).2;exact J ⟨Zc ⟨V.1,v7⟩,Wr L b C g o V.1 v7 V.2⟩}}
 {
 intro c v2 Y v3 X v6;rcases Zq Y with a₁|a₁<;>rcases Zq X with a₂|a₂
 {obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,rfl⟩:=Q2 a₂;have v4:F≠M:=λh=>v6 (by rw [h]);have v0:T F≠T M:=λh=>v4 (T.injective h);refine⟨λh=>v4 (Q4 h),λh=>?_⟩;exact(vc (T F) (T M) v0).1 (Qo ((I S).2.trans (I N).2.symm) h)}
 {
 obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,rfl⟩:=Q2 a₂
 by_cases hx:F=M;{subst hx;exfalso;exact(W (T F)).2.2.1 ((I S).2.trans (I N).2.symm)}
 {have v0:T F≠T M:=λh=>hx (T.injective h);refine⟨λh=>hx (Q4 h),λh=>?_⟩;exact(vc (T F) (T M) v0).2.1 (Qo ((I S).2.trans (I N).2.symm) h)}}
 {
 obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,rfl⟩:=Q2 a₂
 by_cases hx:F=M;{subst hx;exfalso;exact(W (T F)).2.2.1 ((I N).2.trans (I S).2.symm)}
 {have v0:T F≠T M:=λh=>hx (T.injective h);refine⟨λh=>hx (Q4 h),λh=>?_⟩;exact(vc (T F) (T M) v0).2.2.1 (Qo ((I S).2.trans (I N).2.symm) h)}}
 {obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,rfl⟩:=Q2 a₂;have v4:F≠M:=λh=>v6 (by rw [h]);have v0:T F≠T M:=λh=>v4 (T.injective h);refine⟨λh=>v4 (Q4 h),λh=>?_⟩;exact(vc (T F) (T M) v0).2.2.2 (Qo ((I S).2.trans (I N).2.symm) h)}}
 {
 intro c e he;rcases Zq he with h1|h2
 {obtain⟨x,hx,rfl⟩:=Q2 h1;have V:=I x.2;have vm:=(I hx).2;have vp:=(I (W (T x)).1).2;exact⟨λA _ hxA=>V.2 A.1 (Q3 A.2).1 hxA,λA hAc=>vp A (hAc.trans vm.symm)⟩}
 {obtain⟨x,hx,rfl⟩:=Q2 h2;have V:=I x.2;have vm:=(I hx).2;have vp:=(I (W (T x)).2.1).2;exact⟨λA _ hxA=>V.2 A.1 (Q3 A.2).1 hxA,λA hAc=>vp A (hAc.trans vm.symm)⟩}}
 {
 intro h7 h6 v6;rw [Qm];intro e Y X;rcases Zq Y with a₁|a₁<;>rcases Zq X with a₂|a₂
 {obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,v1⟩:=Q2 a₂;have Z:M=F:=Q4 (Qa v1).1;subst Z;exact v6 ((I S).2.symm.trans (I N).2)};{obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,v1⟩:=Q2 a₂;have Z:M=F:=Q4 (Qa v1).1;have h2:=(Qa v1).2;rw [Z] at h2;exact(W (T F)).2.2.2 h2.symm};{obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,v1⟩:=Q2 a₂;have Z:M=F:=Q4 (Qa v1).1;have h2:=(Qa v1).2;rw [Z] at h2;exact(W (T F)).2.2.2 h2}
 {obtain⟨F,S,rfl⟩:=Q2 a₁;obtain⟨M,N,v1⟩:=Q2 a₂;have Z:M=F:=Q4 (Qa v1).1;subst Z;exact v6 ((I S).2.symm.trans (I N).2)}}
 {
 intro x vs
 by_cases v8:x∈B₀
 {
 have vb:#(G.filter (λe=>e.1=x))<=#U:=by
  have v9:G.filter (λe=>e.1=x)⊆(b×ˢU).filter (λe=>e.1=x):=QW _ (Qc _ _)
  calc #(G.filter (λe=>e.1=x))
      <=#((b×ˢU).filter (λe=>e.1=x)):=Q1 v9
    _=#(((b×ˢU).filter (λe=>e.1=x)).image Qv):=by
        rw [QF];intro h5 Y h4 X v1;exact Qo ((I Y).2.trans (I X).2.symm) v1
    _<=#U:=Q1 λy hy=>by
        obtain⟨p,hp,rfl⟩:=Q2 hy;exact(Qs (I hp).1).2
 let x':B₀:=⟨x,v8⟩;let v2:Fin n×Fin n:=(x,(f (T x')).1.2);let v3:Fin n×Fin n:=(x,(f (T x')).2.2);have vw:v2≠v3:=λh=>(W (T x')).2.2.2 (Qa h).2;have vl:v2∈univ.biUnion P:=Z1 ⟨(f (T x')).1.1,Qd _,QU _ (Qw ⟨x',J ⟨QH _ _,rfl⟩,rfl⟩)⟩;have vk:v3∈univ.biUnion P:=Z1 ⟨(f (T x')).2.1,Qd _,Z3 _ (Qw ⟨x',J ⟨QH _ _,rfl⟩,rfl⟩)⟩;have V:=I v8;have h3:v2∈G:=J ⟨Zc ⟨V.1,(Qs (I (W (T x')).1).1).2⟩,Wr L b C g o V.1 (Qs (I (W (T x')).1).1).2 V.2⟩;have h0:v3∈G:=J ⟨Zc ⟨V.1,(Qs (I (W (T x')).2.1).1).2⟩,Wr L b C g o V.1 (Qs (I (W (T x')).2.1).1).2 V.2⟩;have v9:((G\univ.biUnion P).filter (λe=>e.1=x))⊆((G.filter (λe=>e.1=x)).erase v2).erase v3:=(by intro e he;obtain⟨vd,vn⟩:=I he;obtain⟨vz,vv⟩:=Q3 vd;exact Qf ⟨λh=>vv (h▸vk),Qf ⟨λh=>vv (h▸vl),J ⟨vz,vn⟩⟩⟩);have vu:=Q1 v9;have vy:v2∈G.filter (λe=>e.1=x):=J ⟨h3,rfl⟩;have vx:v3∈(G.filter (λe=>e.1=x)).erase v2:=Qf ⟨vw.symm,J ⟨h0,rfl⟩⟩;rw [Q9 vx,Q9 vy] at vu;dsimp only [G,U] at vu vb vf ⊢;omega}
 {
 have vn:∃a∈LU,x∈a:=by
  by_contra vt;push Not at vt;exact v8 (J ⟨vs,vt⟩)
 have h1:=Ws L b g vs vn;have h2:=Q1 (QW (λe:Fin n×Fin n=>e.1=x) (Zo (s:=G) (t:=univ.biUnion P)));dsimp only [G,U] at h2 vf ⊢;omega}}
 {
 intro c;dsimp only;obtain⟨vj,vg⟩:=u c;let H:=(LU'.attach.filter (λA=>w A=c)).image Subtype.val;have v5:1<=#H:=Qy ⟨vj.1,Qw ⟨vj,J ⟨QH _ _,vg⟩,rfl⟩⟩;have hB:#(H.biUnion (λa=>a∩b))<=#H:=by
  calc #(H.biUnion (λa=>a∩b))<=∑a∈H,#(a∩b):=Zz
    _<=∑_a∈H,1:=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;have hm:=(I (Q3 A.2).1).1;exact g A.1 (O hm).2 b C (O hm).1
    _=#H:=by simp
 have hU:2*#H<=#(H.biUnion (λa=>a∩U)):=by
  have vo:(H:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=by
   intro a₁ Y a₂ X v6;obtain⟨vi,vr,rfl⟩:=Q2 Y;obtain⟨vh,vq,rfl⟩:=Q2 X
   have ve:Disjoint vi.1 vh.1:=ZH (by
    by_contra va;exact m vi vh (λh=>v6 (Q7 Subtype.val h))
     (Zh va)
     ((I vr).2.trans (I vq).2.symm))
   exact QA λz hz₁ hz₂=>Q8 ve (K hz₁).1 (K hz₂).1
  rw [QI vo]
  calc 2*#H=∑_a∈H,2:=by rw [Qi,Qj,Qn]
    _<=∑a∈H,#(a∩U):=QB λa ha=>by
        obtain⟨A,_,rfl⟩:=Q2 ha;exact(I (Q3 A.2).1).2
 dsimp only [H,LU',LU,U] at v5 hB hU vf ⊢;omega}
end PM
namespace CL
open Finset
open Finset
open scoped Classical
theorem Ww {n r k:ℕ} (F:Finset (Finset (Fin n))) (C:Fin r->Finset (Finset (Fin n))) (d:∀i,C i⊆F) (e:∀i j,i≠j->Disjoint (C i) (C j)) (b:∀i,∀a∈C i,∀c∈C i,a≠c->Disjoint a c) (f:r+#(F\univ.biUnion C)<=k) : ∃cU:F->Fin k,∀A B:F,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
 let m:=F\univ.biUnion C;let l:m≃Fin #m:=m.equivFin
 let cU:F->Fin k:=λA=>if h:∃i:Fin r,A.1∈C i then ⟨h.choose.1,by have:=h.choose.isLt;omega⟩
  else
   have s:A.1∈m:=Qg ⟨A.2,λhm=>by
    obtain⟨i,_,u⟩:=Z0 hm;exact h ⟨i,u⟩⟩
   ⟨r+(l ⟨A.1,s⟩).1,by have:=(l ⟨A.1,s⟩).isLt;dsimp only [m] at this;omega⟩
 refine⟨cU,λA B hne hmeet hcol=>?_⟩;have g:=Q7 Fin.val hcol;dsimp only [cU] at g
 by_cases q:∃i:Fin r,A.1∈C i<;>by_cases t:∃i:Fin r,B.1∈C i;{rw [Qk q,Qk t] at g;dsimp only at g;have u:q.choose=t.choose:=Fin.ext g;have v:=b q.choose A.1 q.choose_spec B.1 (u▸t.choose_spec) (λh=>hne (Q4 h));rw [ZN v] at hmeet;exact ZO hmeet};{rw [Qk q,QD t] at g;dsimp only at g;have:=q.choose.isLt;omega};{rw [QD q,Qk t] at g;dsimp only at g;have:=t.choose.isLt;omega};{rw [QD q,QD t] at g;dsimp only at g;have p:A.1∈m:=Qg ⟨A.2,λhm=>by obtain⟨i,_,u⟩:=Z0 hm;exact q ⟨i,u⟩⟩;have o:B.1∈m:=Qg ⟨B.2,λhm=>by obtain⟨i,_,u⟩:=Z0 hm;exact t ⟨i,u⟩⟩;have w:=l.injective (Fin.ext (by omega:(l ⟨A.1,p⟩).1=(l ⟨B.1,o⟩).1));exact hne (Q4 (Q7 (Subtype.val:m->Finset (Fin n)) w))}
theorem Wx {α:Type*} [DecidableEq α] (V:Finset α) (a:α->α->Prop) (c:#V=6) (b:∀x y,a x y->a y x) (e:∀x,¬a x x) (d:∀v∈V,1<=#(V.filter (a v))) (f:∀v∈V,#(V.filter (a v))<=2) : ∃a₁∈V,∃b₁∈V,∃a₂∈V,∃b₂∈V,a a₁ b₁/\a a₂ b₂/\a₁≠a₂/\a₁≠b₂/\b₁≠a₂/\b₁≠b₂:=by
 have F:0<#V:=(by omega);obtain⟨a₁,i⟩:=Qb F;obtain⟨b₁,m⟩:=Qb (Nat.lt_of_lt_of_le Nat.zero_lt_one (d a₁ i));obtain⟨j,g⟩:=I m;have o:a₁≠b₁:=λh=>e a₁ (h▸g);let W:=(V.erase a₁).erase b₁;have H:#W=4:=(by rw [Q9 (Qf ⟨o.symm,j⟩),Q9 i,c]);by_contra G;push Not at G;have r:∀u∈W,∀v∈W,¬a u v:=(by intro u Z v U X;have Y:u∈V:=Q5 (Q5 Z);have T:v∈V:=Q5 (Q5 U);have D:u≠b₁:=(O Z).1;have E:u≠a₁:=(O (O Z).2).1;have B:v≠b₁:=(O U).1;have C:v≠a₁:=(O (O U).2).1;exact B.symm (G a₁ i b₁ j u Y v T g X E.symm C.symm D.symm));have q:W⊆W.filter (a a₁)∪W.filter (a b₁):=by
  intro w l;have S:w∈V:=Q5 (Q5 l);obtain⟨x,N⟩:=Qb (Nat.lt_of_lt_of_le Nat.zero_lt_one (d w S));obtain⟨P,s⟩:=I N
  by_cases A:x=a₁;{exact QU _ (J ⟨l,b w a₁ (A▸s)⟩)}
  {
 by_cases z:x=b₁;{exact Z3 _ (J ⟨l,b w b₁ (z▸s)⟩)}
 {exact(r w l x (Qf ⟨z,Qf ⟨A,P⟩⟩) s).elim}}
 have M:#(W.filter (a a₁))<=1:=(by have k:insert b₁ (W.filter (a a₁))⊆V.filter (a a₁):=Zg (J ⟨j,g⟩) λw l=>J ⟨Q5 (Q5 (I l).1),(I l).2⟩;have n:b₁∉W.filter (a a₁):=λh=>(O (I h).1).1 rfl;have t:=Q1 k;rw [QQ n] at t;have:=f a₁ i;omega);have L:#(W.filter (a b₁))<=1:=(by have k:insert a₁ (W.filter (a b₁))⊆V.filter (a b₁):=Zg (J ⟨i,b a₁ b₁ g⟩) λw l=>J ⟨Q5 (Q5 (I l).1),(I l).2⟩;have p:a₁∉W.filter (a b₁):=λh=>(O (O (I h).1).2).1 rfl;have t:=Q1 k;rw [QQ p] at t;have:=f b₁ j;omega);have:=(Q1 q).trans (Zk _ _);omega
theorem Wy {α:Type*} [DecidableEq α] (V:Finset α) (c:α->α->Prop) (g:#V=10) (d:∀x y,c x y->c y x) (f:∀x,¬c x x) (j:∀v∈V,2<=#(V.filter (c v))) (i:∀v∈V,#(V.filter (c v))<=3) : ∃M:Finset (Finset α),#M=4/\(∀e∈M,e⊆V/\#e=2/\∀x∈e,∀y∈e,x≠y->c x y)/\(∀e₁∈M,∀e₂∈M,e₁≠e₂->Disjoint e₁ e₂):=by
 let v3:Finset (Finset α):=(V.powersetCard 2).filter (λe=>∀x∈e,∀y∈e,x≠y->c x y);let r:Finset (Finset (Finset α)):=v3.powerset.filter
  (λM=>∀e₁∈M,∀e₂∈M,e₁≠e₂->Disjoint e₁ e₂)
 have v8:(∅:Finset (Finset α))∈r:=J ⟨ZG.mpr (Zb _),λ_ h=>(Ql _ h).elim⟩;obtain⟨M,hi,v9⟩:=exists_max_image r card ⟨∅,v8⟩;obtain⟨vz,m⟩:=I hi;have v1:M⊆v3:=ZG.mp vz;have C:∀e∈M,e⊆V/\#e=2/\∀x∈e,∀y∈e,x≠y->c x y:=λe N=>by
  obtain⟨hp,k⟩:=I (v1 N);obtain⟨T,k9⟩:=ZJ.mp hp;exact⟨T,k9,k⟩
 have h0:4<=#M:=by
  by_contra ke;let UM:=M.biUnion id;have vq:UM⊆V:=λz hz=>by
   obtain⟨e,N,vr⟩:=Z0 hz;exact(C e N).1 vr
  have vc:#UM=2*#M:=(by have k6:(M:Set (Finset α)).PairwiseDisjoint id:=λe₁ S e₂ P v5=>m e₁ S e₂ P v5;rw [QI k6];have ht:∀e∈M,#(id e)=2:=λe N=>(C e N).2.1;rw [Qu rfl ht,Qi,Qj,Qn]);let W:=V\UM;have k3:#W=10 - 2*#M:=(by rw [Qh vq,g,vc]);have vy:∀u∈W,∀v∈W,¬c u v:=by
   intro u hu v hv va;have L:u≠v:=λh=>f u (h▸va);have vb:({u,v}:Finset α)∈v3:=by
    refine J ⟨ZJ.mpr ⟨?_,Q6 L⟩,?_⟩
    {intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact(Q3 (by assumption)).1}
    {
 intro x hx y hy Y;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl
 {exact(Y rfl).elim};{exact va};{exact d _ _ va}
 {exact(Y rfl).elim}}
   have H:∀e∈M,Disjoint ({u,v}:Finset α) e:=λe N=>by
    rw [Qm];intro z hz vr;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
    {exact(Q3 hu).2 (Z1 ⟨e,N,vr⟩)};{exact(Q3 hv).2 (Z1 ⟨e,N,vr⟩)}
   have v7:({u,v}:Finset α)∉M:=λhm=>(Q3 hu).2 (Z1 ⟨{u,v},hm,by simp⟩);have v2:insert ({u,v}:Finset α) M∈r:=by
    refine J ⟨ZG.mpr (Zg vb v1),?_⟩;intro e₁ S e₂ P v5;rcases QM S with rfl|h₁'<;>rcases QM P with rfl|ve
    {exact(v5 rfl).elim};{exact H e₂ ve};{exact(H e₁ h₁').symm};{exact m e₁ h₁' e₂ ve v5}
   have:=v9 _ v2;rw [QQ v7] at this;omega
  let G:=(W×ˢUM).filter (λp=>c p.1 p.2);have hj:2*#W<=#G:=by
   have hh:G=W.biUnion (λw=>(UM.filter (c w)).image (λu=>(w,u))):=by
    ext ⟨w,u⟩;simp only [G,Qp,ZD,Za,Z4,ZW];constructor
    {rintro⟨⟨hw,hu⟩,k⟩;exact⟨w,hw,u,⟨hu,k⟩,rfl,rfl⟩};{rintro⟨w',vh,u',⟨k5,k⟩,rfl,rfl⟩;exact⟨⟨vh,k5⟩,k⟩}
   have F:(W:Set α).PairwiseDisjoint (λw=>(UM.filter (c w)).image (λu=>(w,u))):=(by intro n _ l _ v5;change Disjoint _ _;rw [Qm];intro p p1 p2;obtain⟨kd,_,rfl⟩:=Q2 p1;obtain⟨kc,_,hf⟩:=Q2 p2;exact v5 (Qa hf).1.symm);rw [hh,QI F]
   calc 2*#W=∑_w∈W,2:=by rw [Qi,Qj,Qn]
     _<=∑w∈W,#((UM.filter (c w)).image (λu=>(w,u))):=by
         refine QB λw hw=>?_;rw [QJ _ (λ_ _ h=>(Qa h).2)];have T:V.filter (c w)⊆UM.filter (c w):=by
           intro u hu;obtain⟨vk,ho⟩:=I hu;refine J ⟨?_,ho⟩;by_contra k4;exact vy w hw u (Qg ⟨vk,k4⟩) ho
         exact(j w (Q3 hw).1).trans (Q1 T)
  have hk:#G<=2*#M:=by
   have hh:G=M.biUnion (λe=>(W×ˢe).filter (λp=>c p.1 p.2)):=by
    ext ⟨w,u⟩;simp only [G,UM,Qp,ZD,Za,id_eq];constructor
    {rintro⟨⟨hw,⟨e,N,h6⟩⟩,k⟩;exact⟨e,N,⟨hw,h6⟩,k⟩};{rintro⟨e,N,⟨hw,h6⟩,k⟩;exact⟨⟨hw,⟨e,N,h6⟩⟩,k⟩}
   have F:(M:Set (Finset α)).PairwiseDisjoint (λe=>(W×ˢe).filter (λp=>c p.1 p.2)):=by
    intro e₁ S e₂ P v5;change Disjoint _ _;rw [Qm];intro p p1 p2;exact Q8 (m e₁ S e₂ P v5)
     (Qs (I p1).1).2
     (Qs (I p2).1).2
   rw [hh,QI F]
   calc ∑e∈M,#((W×ˢe).filter (λp=>c p.1 p.2))
       <=∑_e∈M,2:=by
         refine QB λe N=>?_;obtain⟨k2,k7,hg⟩:=C e N;obtain⟨u,v,L,rfl⟩:=QX k7;have vk:u∈V:=k2 (by simp);have h4:v∈V:=k2 (by simp);have va:c u v:=hg u (by simp) v (by simp) L;have h9:#((W×ˢ({u,v}:Finset α)).filter (λp=>c p.1 p.2)) =
             #(W.filter (c u))+#(W.filter (c v)):=by
           have h1:(W×ˢ({u,v}:Finset α)).filter (λp=>c p.1 p.2) =
               (W.filter (c u)).image (λw=>(w,u))∪(W.filter (c v)).image (λw=>(w,v)):=by
             ext ⟨w,z⟩
             simp only [Qp,ZD,Q0,Q,
               QT,Z4,ZW]
             constructor
             · rintro⟨⟨hw,rfl|rfl⟩,k⟩
               · exact Or.inl ⟨w,⟨hw,d _ _ k⟩,rfl,rfl⟩
               · exact Or.inr ⟨w,⟨hw,d _ _ k⟩,rfl,rfl⟩
             · rintro (⟨w',⟨vh,k⟩,rfl,rfl⟩|⟨w',⟨vh,k⟩,rfl,rfl⟩)
               · exact⟨⟨vh,Or.inl rfl⟩,d u w' k⟩
               · exact⟨⟨vh,Or.inr rfl⟩,d v w' k⟩
           have k8:Disjoint ((W.filter (c u)).image (λw=>(w,u))) ((W.filter (c v)).image (λw=>(w,v))):=by
             rw [Qm];intro p p1 p2;obtain⟨_,_,rfl⟩:=Q2 p1;obtain⟨_,_,hf⟩:=Q2 p2;exact L (Qa hf).2.symm
           rw [h1,QN k8,
             QJ _ (λ_ _ h=>(Qa h).1),
             QJ _ (λ_ _ h=>(Qa h).1)]
         rw [h9];have k1:#(W.filter (c u))<=2:=by
           have T:insert v (W.filter (c u))⊆V.filter (c u):=
             Zg (J ⟨h4,va⟩) λw hw=>
               J ⟨(Q3 (I hw).1).1,(I hw).2⟩
           have vw:v∉W.filter (c u):=λh=>
             (Q3 (I h).1).2 (Z1 ⟨{u,v},N,by simp⟩)
           have hd:=Q1 T;rw [QQ vw] at hd;have:=i u vk;omega
         have hs:#(W.filter (c v))<=2:=by
           have T:insert u (W.filter (c v))⊆V.filter (c v):=
             Zg (J ⟨vk,d u v va⟩) λw hw=>
               J ⟨(Q3 (I hw).1).1,(I hw).2⟩
           have vx:u∉W.filter (c v):=λh=>
             (Q3 (I h).1).2 (Z1 ⟨{u,v},N,by simp⟩)
           have hd:=Q1 T;rw [QQ vx] at hd;have:=i v h4;omega
         by_contra kf;have vn:∃n∈W,∃l∈W,n≠l/\c u n/\c v l:=by
           by_cases kh:2<=#(W.filter (c u))
           · have kg:1<=#(W.filter (c v)):=by omega
             obtain⟨l,Z⟩:=Qb (by omega:0<#(W.filter (c v)));obtain⟨o,t⟩:=I Z;have h8:0<#((W.filter (c u)).erase l):=by
               have:=card_erase_le (s:=W.filter (c u)) (a:=l)
               by_cases hm:l∈W.filter (c u)
               · rw [Q9 hm];omega
               · rw [erase_eq_of_notMem hm];omega
             obtain⟨n,v0⟩:=Qb h8;obtain⟨h2,vv⟩:=O v0;obtain⟨q,A⟩:=I vv;exact⟨n,q,l,o,h2,A,t⟩
           · have h5:2<=#(W.filter (c v)):=by omega
             have vl:1<=#(W.filter (c u)):=by omega
             obtain⟨n,v0⟩:=Qb (by omega:0<#(W.filter (c u)));obtain⟨q,A⟩:=I v0;have h7:0<#((W.filter (c v)).erase n):=by
               by_cases hm:n∈W.filter (c v)
               · rw [Q9 hm];omega
               · rw [erase_eq_of_notMem hm];omega
             obtain⟨l,Z⟩:=Qb h7;obtain⟨hq,vu⟩:=O Z;obtain⟨o,t⟩:=I vu;exact⟨n,q,l,o,hq.symm,A,t⟩
         obtain⟨n,q,l,o,h2,A,t⟩:=vn;have vj:u≠n:=λh=>f u (h▸A);have vi:v≠l:=λh=>f v (h▸t);have k0:u≠l:=λh=>(Q3 o).2 (Z1 ⟨{u,v},N,by simp [h]⟩);have hr:v≠n:=λh=>(Q3 q).2 (Z1 ⟨{u,v},N,by simp [h]⟩);have h3:∀a b,a∈V->b∈V->a≠b->c a b->({a,b}:Finset α)∈v3:=by
           intro a b ha hb ka k;refine J ⟨ZJ.mpr ⟨?_,Q6 ka⟩,?_⟩
           · intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption
           · intro x hx y hy Y;simp only [Q0,Q] at hx hy
             rcases hx with rfl|rfl<;>rcases hy with rfl|rfl
             · exact(Y rfl).elim
             · exact k
             · exact d _ _ k
             · exact(Y rfl).elim
         let e₁:Finset α:={u,n};let e₂:Finset α:={v,l};let M':Finset (Finset α):=insert e₁ (insert e₂ (M.erase {u,v}));have B:Disjoint e₁ e₂:=by
           rw [Qm];intro z vg vf;simp only [e₁,e₂,Q0,Q] at vg vf;rcases vg with rfl|rfl<;>rcases vf with h|h<;>tauto
         have E:∀e'∈M.erase {u,v},Disjoint e₁ e':=λe' he'=>by
           obtain⟨vm,v6⟩:=O he';have U:=m {u,v} N e' v6 vm.symm;rw [Qm];intro z vg v4;simp only [e₁,Q0,Q] at vg;rcases vg with rfl|rfl
           · exact Q8 U (by simp) v4
           · exact(Q3 q).2 (Z1 ⟨e',v6,v4⟩)
         have D:∀e'∈M.erase {u,v},Disjoint e₂ e':=λe' he'=>by
           obtain⟨vm,v6⟩:=O he';have U:=m {u,v} N e' v6 vm.symm;rw [Qm];intro z vf v4;simp only [e₂,Q0,Q] at vf;rcases vf with rfl|rfl
           · exact Q8 U (by simp) v4
           · exact(Q3 o).2 (Z1 ⟨e',v6,v4⟩)
         have v2:M'∈r:=by
           refine J ⟨ZG.mpr ?_,?_⟩
           · exact Zg (h3 u n vk (Q3 q).1 vj A)
               (Zg (h3 v l h4 (Q3 o).1 vi t)
                 ((Z7 _ M).trans v1))
           · intro x hx y hy Y
             rcases QM hx with rfl|hx1<;>rcases QM hy with rfl|hn
             · exact(Y rfl).elim
             · rcases QM hn with rfl|vs
               · exact B
               · exact E y vs
             · rcases QM hx1 with rfl|vt
               · exact B.symm
               · exact(E x vt).symm
             · rcases QM hx1 with rfl|vt<;>rcases QM hn with rfl|vs
               · exact(Y rfl).elim
               · exact D y vs
               · exact(D x vt).symm
               · exact m x (Q5 vt) y (Q5 vs) Y
         have vl:u∈e₁:=by simp [e₁]
         have h5:v∈e₂:=by simp [e₂]
         have vp:e₁∉insert e₂ (M.erase {u,v}):=by
           intro hm;rcases QM hm with kb|hc
           · exact Q8 B vl (kb▸vl)
           · exact Q8 (E e₁ hc) vl vl
         have vo:e₂∉M.erase {u,v}:=λhc=>
           Q8 (D e₂ hc) h5 h5
         have hl:#M'=#M+1:=by
           dsimp only [M'];rw [QQ vp,QQ vo,Q9 N];have:1<=#M:=Qy ⟨{u,v},N⟩;omega
         have:=v9 M' v2;omega
     _=2*#M:=by rw [Qi,Qj,Qn]
  omega
 obtain⟨M4,X,vd⟩:=ZZ h0;exact⟨M4,vd,λe N=>C e (X N),λe₁ S e₂ P=>m e₁ (X S) e₂ (X P)⟩
theorem Wz {α:Type*} [DecidableEq α] (A B:Finset α) (c:α->α->Prop) (i:#A=4) (g:#B=4) (f:∀a∈A,2<=#(B.filter (c a))) (d:∀b∈B,2<=#(A.filter (λa=>c a b))) : ∃M:Finset (α×α),#M=4/\M⊆(A×ˢB).filter (λp=>c p.1 p.2)/\(∀e₁∈M,∀e₂∈M,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2):=by
 let E:=(A×ˢB).filter (λp=>c p.1 p.2);let o:=E.powerset.filter (λM=>∀e₁∈M,∀e₂∈M,e₁≠e₂->e₁.1≠e₂.1/\e₁.2≠e₂.2);have U:(∅:Finset (α×α))∈o:=J ⟨ZG.mpr (Zb _),λ_ h=>(Ql _ h).elim⟩;obtain⟨M,vi,N⟩:=exists_max_image o card ⟨∅,U⟩;obtain⟨v8,C⟩:=I vi;have q:M⊆E:=ZG.mp v8;have ve:#(M.image Qq)=#M:=(by rw [QF];intro e₁ u e₂ t vf;by_contra w;exact(C e₁ u e₂ t w).1 vf);have vc:#(M.image Qv)=#M:=(by rw [QF];intro e₁ u e₂ t vf;by_contra w;exact(C e₁ u e₂ t w).2 vf);have D:M.image Qq⊆A:=λa ha=>by
  obtain⟨e,he,rfl⟩:=Q2 ha;exact(Qs (I (q he)).1).1
 have Z:M.image Qv⊆B:=λb hb=>by
  obtain⟨e,he,rfl⟩:=Q2 hb;exact(Qs (I (q he)).1).2
 have vo:#M<=4:=(by have:=Q1 D;omega);have vp:4<=#M:=by
  by_contra vu;have v7:0<#(A\M.image Qq):=(by rw [Qh D];omega);have v6:0<#(B\M.image Qv):=(by rw [Qh Z];omega);obtain⟨r,vh⟩:=Qb v7;obtain⟨n,vg⟩:=Qb v6;obtain⟨H,j⟩:=Q3 vh;obtain⟨G,m⟩:=Q3 vg;have T:B.filter (c r)⊆M.image Qv:=by
   intro b hb;by_contra X;obtain⟨vq,v2⟩:=I hb;have F:(r,b)∉M:=λhm=>j (Qw ⟨(r,b),hm,rfl⟩);have v:insert (r,b) M∈o:=by
    refine J ⟨ZG.mpr (Zg (J ⟨Zc ⟨H,vq⟩,v2⟩) q),?_⟩;intro e₁ u e₂ t w;rcases QM u with rfl|h₁'<;>rcases QM t with rfl|s
    {exact(w rfl).elim};{exact⟨λh=>j (Qw ⟨e₂,s,h.symm⟩),λh=>X (Qw ⟨e₂,s,h.symm⟩)⟩};{exact⟨λh=>j (Qw ⟨e₁,h₁',h⟩),λh=>X (Qw ⟨e₁,h₁',h⟩)⟩};{exact C e₁ h₁' e₂ s w}
   have:=N _ v;rw [QQ F] at this;omega
  have S:A.filter (λa=>c a n)⊆M.image Qq:=by
   intro a ha;by_contra L;obtain⟨vr,v2⟩:=I ha;have F:(a,n)∉M:=λhm=>L (Qw ⟨(a,n),hm,rfl⟩);have v:insert (a,n) M∈o:=by
    refine J ⟨ZG.mpr (Zg (J ⟨Zc ⟨vr,G⟩,v2⟩) q),?_⟩;intro e₁ u e₂ t w;rcases QM u with rfl|h₁'<;>rcases QM t with rfl|s
    {exact(w rfl).elim};{exact⟨λh=>L (Qw ⟨e₂,s,h.symm⟩),λh=>m (Qw ⟨e₂,s,h.symm⟩)⟩};{exact⟨λh=>L (Qw ⟨e₁,h₁',h⟩),λh=>m (Qw ⟨e₁,h₁',h⟩)⟩};{exact C e₁ h₁' e₂ s w}
   have:=N _ v;rw [QQ F] at this;omega
  let Ma:=M.filter (λe=>c r e.2);let Mb:=M.filter (λe=>c e.1 n);have v5:2<=#Ma:=by
   have v0:B.filter (c r)⊆Ma.image Qv:=(by intro b hb;obtain⟨e,z,rfl⟩:=Q2 (T hb);exact Qw ⟨e,J ⟨z,(I hb).2⟩,rfl⟩);exact(f r H).trans ((Q1 v0).trans Zy)
  have v4:2<=#Mb:=by
   have v0:A.filter (λa=>c a n)⊆Mb.image Qq:=(by intro a ha;obtain⟨e,z,rfl⟩:=Q2 (S ha);exact Qw ⟨e,J ⟨z,(I ha).2⟩,rfl⟩);exact(d n G).trans ((Q1 v0).trans Zy)
  have P:0<#(Ma∩Mb):=(by have h1:=ZY Ma Mb;have h2:=Q1 (QY (Qc (λe:α×α=>c r e.2) M) (Qc (λe:α×α=>c e.1 n) M));dsimp only [Ma,Mb] at h1 v5 v4 ⊢;omega);obtain⟨⟨k,l⟩,hab₁⟩:=Qb P;obtain⟨vn,vs⟩:=K hab₁;have z:(k,l)∈M:=(I vn).1;have W:c r l:=(I vn).2;have V:c k n:=(I vs).2;have vm:k∈A:=(Qs (I (q z)).1).1;have vl:l∈B:=(Qs (I (q z)).1).2;have v3:r≠k:=λh=>j (Qw ⟨(k,l),z,h.symm⟩);have vb:n≠l:=λh=>m (Qw ⟨(k,l),z,h.symm⟩);let M':=insert (r,l) (insert (k,n) (M.erase (k,l)));have v:M'∈o:=by
   refine J ⟨ZG.mpr (Zg (J ⟨Zc ⟨H,vl⟩,W⟩) (Zg (J ⟨Zc ⟨vm,G⟩,V⟩) ((Z7 _ M).trans q))),?_⟩;intro e₁ u e₂ t w;have Y:∀e∈M.erase (k,l),e.1≠r/\e.1≠k/\e.2≠n/\e.2≠l:=λe he=>by
    obtain⟨vk,v1⟩:=O he;have hm:=C e v1 (k,l) z vk;exact⟨λh=>j (Qw ⟨e,v1,h⟩),hm.1,λh=>m (Qw ⟨e,v1,h⟩),hm.2⟩
   rcases QM u with rfl|h₁'<;>rcases QM t with rfl|s;{exact(w rfl).elim}
   {
 rcases QM s with rfl|x;{exact⟨v3,vb.symm⟩}
 {have:=Y e₂ x;exact⟨this.1.symm,this.2.2.2.symm⟩}}
   {
 rcases QM h₁' with rfl|y;{exact⟨v3.symm,vb⟩}
 {have:=Y e₁ y;exact⟨this.1,this.2.2.2⟩}}
   {
 rcases QM h₁' with rfl|y<;>rcases QM s with rfl|x;{exact(w rfl).elim};{have:=Y e₂ x;exact⟨this.2.1.symm,this.2.2.1.symm⟩};{have:=Y e₁ y;exact⟨this.2.1,this.2.2.1⟩}
 {exact C e₁ (Q5 y) e₂ (Q5 x) w}}
  have va:(r,l)∉insert (k,n) (M.erase (k,l)):=by
   intro hm;rcases QM hm with vt|vd
   {exact v3 (Qa vt).1};{exact j (Qw ⟨(r,l),Q5 vd,rfl⟩)}
  have v9:(k,n)∉M.erase (k,l):=λvd=>m (Qw ⟨(k,n),Q5 vd,rfl⟩);have vj:#M'=#M+1:=(by dsimp only [M'];rw [QQ va,QQ v9,Q9 z];have:1<=#M:=Qy ⟨(k,l),z⟩;omega);have:=N M' v;omega
 exact⟨M,by omega,q,C⟩
theorem WA {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (h:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (g:#(univ\b)=4) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,∀A B:LU,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
 intro LU;have k:=PM.Wn L b h d f;dsimp only at k;rw [g] at k;have l:#LU<=6:=by
  have o:2*#LU<=∑a∈LU,#(a∩(univ\b))*(#(a∩(univ\b)) - 1):=by
   calc 2*#LU=∑_a∈LU,2:=by rw [Qi,Qj,Qn]
     _<=∑a∈LU,#(a∩(univ\b))*(#(a∩(univ\b)) - 1):=by
         refine QB λa ha=>?_;have m:2<=#(a∩(univ\b)):=(I ha).2;set s:=#(a∩(univ\b));have:1<=s - 1:=by omega
         calc 2=2*1:=by omega
           _<=s*(s - 1):=Nat.mul_le_mul m this
  dsimp only [LU] at o ⊢;omega
 let e:LU≃Fin #LU:=LU.equivFin
 refine⟨λA=>Fin.castLE l (e A),λA B hne _ heq=>?_⟩;exact hne (e.injective (Fin.ext (by simpa using Q7 Fin.val heq)))
theorem WB {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (k:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (g:#(univ\b)=5) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,∀A B:LU,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
 intro LU;let U:=univ\b
 by_cases kl:#LU<=6
 {
 let e:LU≃Fin #LU:=LU.equivFin
 exact⟨λA=>Fin.castLE kl (e A),λA B D _ v1=>D (e.injective (Fin.ext (by simpa using Q7 Fin.val v1)))⟩}
 have h7:=PM.Wn L b k d f;dsimp only at h7;rw [g] at h7;have vq:∀a∈LU,#(a∩U)<=3:=by
  intro a G;by_contra td;have ta:4<=#(a∩U):=(by omega);have gs:12<=#(a∩U)*(#(a∩U) - 1):=by
   have:3<=#(a∩U) - 1:=(by omega)
   calc 12=4*3:=by norm_num
     _<=#(a∩U)*(#(a∩U) - 1):=Nat.mul_le_mul ta this
  have ku:2*#(LU.erase a)<=∑e∈LU.erase a,#(e∩U)*(#(e∩U) - 1):=by
   calc 2*#(LU.erase a)=∑_e∈LU.erase a,2:=by rw [Qi,Qj,Qn]
     _<=∑e∈LU.erase a,#(e∩U)*(#(e∩U) - 1):=by
         refine QB λe he=>?_;have h2:2<=#(e∩U):=(I (O he).2).2;have:1<=#(e∩U) - 1:=by omega
         calc 2=2*1:=by omega
           _<=#(e∩U)*(#(e∩U) - 1):=Nat.mul_le_mul h2 this
  have kg:=Zt LU (λe=>#(e∩U)*(#(e∩U) - 1)) G;have t5:=W0 G;dsimp only [U,LU] at kg ku gs t5 kl ⊢;omega
 have F:∀a∈LU,∀l∈LU,∀o∈LU,Disjoint (a∩U) (l∩U)->Disjoint (a∩U) (o∩U)->¬Disjoint a l->¬Disjoint a o->l=o:=by
  intro a G l k3 o k2 gr gq t2 t1;obtain⟨E,vj⟩:=not_disjoint_iff.mp t2;obtain⟨hq,vi⟩:=not_disjoint_iff.mp t1;have kk:E∈b:=by
   by_contra k1;exact Q8 gr (R ⟨vj.1,Qg ⟨Qd _,k1⟩⟩)
    (R ⟨vj.2,Qg ⟨Qd _,k1⟩⟩)
  have gg:hq∈b:=by
   by_contra k1;exact Q8 gq (R ⟨vi.1,Qg ⟨Qd _,k1⟩⟩)
    (R ⟨vi.2,Qg ⟨Qd _,k1⟩⟩)
  have gh:E=hq:=(by have t9:a∈L:=(O (I G).1).2;have t8:a≠b:=(O (I G).1).1;exact Zp.mp (d a t9 b k t8) E (R ⟨vj.1,kk⟩) hq (R ⟨vi.1,gg⟩));subst gh;by_contra D;have hk:Disjoint (l∩U) (o∩U):=by
   rw [Qm];intro y w hu;have gy:y≠E:=λh=>Q8 (QL:Disjoint b U) kk (h▸(K w).2);have k7:l∈L:=(O (I k3).1).2;have k6:o∈L:=(O (I k2).1).2;have u:({E,y}:Finset (Fin n))⊆l∩o:=by
    intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl
    {exact R ⟨vj.2,vi.2⟩};{exact R ⟨(K w).1,(K hu).1⟩}
   have kd:2<=#(l∩o):=(Q6 gy.symm).symm▸Q1 u;have h1:=d l k7 o k6 D;omega
  have hl:#((a∩U)∪(l∩U)∪(o∩U))<=5:=(by rw [<- g];exact Q1 (QY (QY Qt Qt) Qt));have ka:Disjoint ((a∩U)∪(l∩U)) (o∩U):=disjoint_union_left.mpr ⟨gq,hk⟩;rw [QN ka,QN gr] at hl;have c0:2<=#(a∩U):=(I G).2;have c1:2<=#(l∩U):=(I k3).2;have c2:2<=#(o∩U):=(I k2).2;omega
 let L3:=LU.filter (λa=>#(a∩U)=3);let L2:=LU.filter (λa=>#(a∩U)=2);have vd:LU=L3∪L2:=by
  ext a;simp only [L3,L2,QT,Qp];constructor
  {
 intro G;have h2:2<=#(a∩U):=(I G).2;have h3:=vq a G;have tc:#(a∩U)=3\/#(a∩U)=2:=(by dsimp only [U] at h2 h3 ⊢;omega);rcases tc with h|h
 {exact Or.inl ⟨G,h⟩}
 {exact Or.inr ⟨G,h⟩}}
  {rintro (⟨G,_⟩|⟨G,_⟩)<;>exact G}
 have vf:Disjoint L3 L2:=QA λa h1 h2=>by
  have c1:=(I h1).2;have c2:=(I h2).2;omega
 have g9:#LU=#L3+#L2:=(by rw [vd,QN vf]);have gi:6*#L3+2*#L2=20:=by
  change ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=5*(5 - 1) at h7;rw [vd,Zn vf] at h7;have s3:∑a∈L3,#(a∩U)*(#(a∩U) - 1)=6*#L3:=by
   have ht:∀a∈L3,#(a∩U)*(#(a∩U) - 1)=6:=λa G=>by
    rw [(I G).2]
   rw [Qu rfl ht,Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)*(#(a∩U) - 1)=2*#L2:=by
   have ht:∀a∈L2,#(a∩U)*(#(a∩U) - 1)=2:=λa G=>by
    rw [(I G).2]
   rw [Qu rfl ht,Qi,Qj,Qn]
  omega
 have kc:#L3<=1:=(by omega);rcases Nat.le_one_iff_eq_zero_or_eq_one.mp kc with g4|g3
 {
 have kb:#LU=10:=(by omega);have vo:∀a∈LU,#(a∩U)=2:=λa G=>by
  have:a∉L3:=(by rw [ZC g4];exact Ql _);have h2:2<=#(a∩U):=(I G).2;have h3:=vq a G;by_contra ve;exact this (J ⟨G,by omega⟩)
 have Z:∀a∈LU,#(LU.filter (λe=>Disjoint (a∩U) (e∩U)))=3:=by
  intro a G;let Ua:=U\(a∩U);have ho:#Ua=3:=(by rw [Qh Qt,g,vo a G]);have vr:#(LU.filter (λe=>Disjoint (a∩U) (e∩U)))=#(Ua.powersetCard 2):=by
   apply card_bij (λe _=>e∩U)
   {intro e he;obtain⟨r,vn⟩:=I he;refine ZJ.mpr ⟨λz v=>Qg ⟨(K v).2,λhza=>Q8 vn hza v⟩,vo e r⟩};{intro l T o W v1;have k7:l∈L:=(O (I (I T).1).1).2;have k6:o∈L:=(O (I (I W).1).1).2;by_contra D;have u:l∩U⊆l∩o:=λz v=>R ⟨(K v).1,(K (v1▸v)).1⟩;have kd:2<=#(l∩o):=(vo l (I T).1)▸Q1 u;have h1:=d l k7 o k6 D;omega}
   {
 intro p hp;obtain⟨h8,t0⟩:=ZJ.mp hp;obtain⟨i,j,va,rfl⟩:=QX t0;have ko:i∈Ua:=h8 (by simp);have km:j∈Ua:=h8 (by simp);obtain⟨e,kw,t3,te⟩:=f i j va;have t4:i∈U:=(Q3 ko).1;have tf:j∈U:=(Q3 km).1;have k4:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸t3) t4;have N:({i,j}:Finset (Fin n))⊆e∩U:=(by intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl<;>exact R (by tauto));have r:e∈LU:=J ⟨Qf ⟨k4,kw⟩,(Q6 va).symm▸Q1 N⟩;have t:e∩U={i,j}:=(QC N (by rw [vo e r,Q6 va])).symm;have hj:Disjoint (a∩U) (e∩U):=by
  rw [t,Zx];intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl
  {exact(Q3 ko).2};{exact(Q3 km).2}
 exact⟨e,J ⟨r,hj⟩,t⟩}
  rw [vr,card_powersetCard,ho];rfl
 have q:∀a∈LU,2<=#(LU.filter (Disjoint a))/\#(LU.filter (Disjoint a))<=3:=by
  intro a G;have u:LU.filter (Disjoint a)⊆LU.filter (λe=>Disjoint (a∩U) (e∩U)):=λe he=>by
   obtain⟨r,hd⟩:=I he;exact J ⟨r,QA λz h1 h2=>Q8 hd (K h1).1 (K h2).1⟩
  have kv:#(LU.filter (Disjoint a))<=3:=(Q1 u).trans (Z5 (Z a G));have h0:#(LU.filter (λe=>Disjoint (a∩U) (e∩U))\LU.filter (Disjoint a))<=1:=by
   refine Zp.mpr λl T o W=>?_;obtain⟨h6,g8⟩:=Q3 T;obtain⟨h5,g5⟩:=Q3 W;exact F a G l (I h6).1 o (I h5).1
    (I h6).2 (I h5).2
    (λhd=>g8 (J ⟨(I h6).1,hd⟩))
    (λhd=>g5 (J ⟨(I h5).1,hd⟩))
  have vk:=Zw u;rw [Z a G] at vk;exact⟨by omega,kv⟩
 have kn:∀a:Finset (Fin n),a∈LU->¬Disjoint a a:=λa G hd=>by
  have gj:0<#a:=(by have h2:2<=#(a∩U):=(I G).2;have:=Q1 (Zu (s₁:=a) (s₂:=U));omega);obtain⟨z,v⟩:=Qb gj;exact Q8 hd v v
 obtain⟨M,tb,v0,vs⟩:=Wy LU (λa c=>a≠c/\Disjoint a c)
  kb (λ_ _ ⟨D,hd⟩=>⟨D.symm,hd.symm⟩) (λ_ ⟨D,_⟩=>D rfl)
  (λa G=>by
   have v1:LU.filter (λc=>a≠c/\Disjoint a c)=LU.filter (Disjoint a):=(by ext c;simp only [Qp];exact⟨λ⟨hc,_,hd⟩=>⟨hc,hd⟩,λ⟨hc,hd⟩=>⟨hc,λh=>kn a G (h▸hd),hd⟩⟩)
   convert (q a G).1 using 1
   exact Q7 card (by convert v1))
  (λa G=>by
   have v1:LU.filter (λc=>a≠c/\Disjoint a c)=LU.filter (Disjoint a):=(by ext c;simp only [Qp];exact⟨λ⟨hc,_,hd⟩=>⟨hc,hd⟩,λ⟨hc,hd⟩=>⟨hc,λh=>kn a G (h▸hd),hd⟩⟩)
   convert (q a G).2 using 1
   exact Q7 card (by convert v1))
 let eM:Fin 4≃M:=(Fintype.equivFinOfCardEq (by simp [tb])).symm;refine Ww LU (λi:Fin 4=>(eM i).1)
  (λi=>(v0 (eM i).1 (eM i).2).1)
  (λi j va=>vs (eM i).1 (eM i).2 (eM j).1 (eM j).2 (λh=>va (eM.injective (Q4 h))))
  (λi a G c hc D=>((v0 (eM i).1 (eM i).2).2.2 a G c hc D).2) ?_
 have hn:#(univ.biUnion (λi:Fin 4=>(eM i).1))=8:=(by have gz:((univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint (λi=>(eM i).1):=λi _ j _ va=>vs (eM i).1 (eM i).2 (eM j).1 (eM j).2 (λh=>va (eM.injective (Q4 h)));rw [QI gz];have ht:∀i∈(univ:Finset (Fin 4)),(eM i).1.card=2:=λi _=>(v0 (eM i).1 (eM i).2).2.1;rw [Qu rfl ht];simp);have v7:univ.biUnion (λi:Fin 4=>(eM i).1)⊆LU:=Z6 λi _=>(v0 (eM i).1 (eM i).2).1;rw [Qh v7,kb,hn]}
 {
 have gt:#LU=8:=(by omega);obtain⟨v8,S⟩:=Qr g3;have vg:v8∈L3:=S▸Qe v8;have ga:v8∈LU:=(I vg).1;have v2:#(v8∩U)=3:=(I vg).2;let U0:=v8∩U;let U1:=U\U0;have vh:#U1=2:=(by rw [Qh Qt,g,v2]);let m:=LU.filter (λe=>#(e∩U0)=1/\#(e∩U1)=1);have vb:#m=6:=by
  have vr:#m=#(U0×ˢU1):=by
   apply card_bij (λe he=>((Qr (I he).2.1).choose,(Qr (I he).2.2).choose))
   {intro e he;obtain⟨_,h1,h2⟩:=I he;have hx:=(Qr h1).choose_spec;have hy:=(Qr h2).choose_spec;exact Zc ⟨(K (hx▸Qe _)).2,(K (hy▸Qe _)).2⟩}
   {
 intro l T o W v1;obtain⟨vy,kf,ke⟩:=I T;obtain⟨vx,g7,g6⟩:=I W;set E:=(Qr kf).choose;set v3:=(Qr ke).choose;have hw:=(Qr kf).choose_spec;have w:=(Qr ke).choose_spec;have kt:=(Qr g7).choose_spec;have hu:=(Qr g6).choose_spec;rcases Qa v1 with ⟨vv,vu⟩;have H:E≠v3:=λh=>(Q3 (K (w▸Qe v3)).2).2
   (h▸(K (hw▸Qe E)).2)
 have u:({E,v3}:Finset (Fin n))⊆l∩o:=by
  intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl
  {exact R ⟨(K (hw▸Qe _)).1,(K (vv▸kt▸Qe _)).1⟩};{exact R ⟨(K (w▸Qe _)).1,(K (vu▸hu▸Qe _)).1⟩}
 by_contra D;have kd:2<=#(l∩o):=(Q6 H).symm▸Q1 u;have h1:=d l (O (I vy).1).2
  o (O (I vx).1).2 D;omega}
   {
 intro ⟨x,y⟩ hxy_p;obtain⟨v9,w⟩:=Qs hxy_p;have ks:x∈U:=(K v9).2;have kr:y∈U:=(Q3 w).1;have H:x≠y:=λh=>(Q3 w).2 (h▸v9);obtain⟨e,kw,gf,gd⟩:=f x y H;have k4:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸gf) ks;have N:({x,y}:Finset (Fin n))⊆e∩U:=(by intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl<;>exact R (by tauto));have r:e∈LU:=J ⟨Qf ⟨k4,kw⟩,(Q6 H).symm▸Q1 N⟩;have gl:e≠v8:=λh=>(Q3 w).2 (R ⟨h▸gd,kr⟩);have k5:#(e∩U)=2:=(by have h2:=(I r).2;have h3:=vq e r;by_contra ve;have:e∈L3:=J ⟨r,by dsimp only [U] at h2 h3 ve ⊢;omega⟩;rw [S,Q] at this;exact gl this);have t:e∩U={x,y}:=(QC N (by rw [k5,Q6 H])).symm;have k9:e∩U0={x}:=by
  ext z;simp only [QV,Q];constructor
  {rintro⟨kq,hs⟩;have v5:z∈e∩U:=R ⟨kq,(K hs).2⟩;rw [t,Q0,Q] at v5;exact v5.resolve_right (λh=>(Q3 w).2 (h▸hs))};{rintro rfl;exact⟨gf,v9⟩}
 have k8:e∩U1={y}:=by
  ext z;simp only [QV,Q];constructor
  {rintro⟨kq,vp⟩;have v5:z∈e∩U:=R ⟨kq,(Q3 vp).1⟩;rw [t,Q0,Q] at v5;exact v5.resolve_left (λh=>(Q3 vp).2 (h▸v9))};{rintro rfl;exact⟨gd,w⟩}
 have vw:e∈m:=J ⟨r,by rw [k9];simp,by rw [k8];simp⟩;refine⟨e,vw,Qo ?_ ?_⟩
 {have V:=(Qr (I vw).2.1).choose_spec;exact W5 (by rw [<- V,k9])}
 {have V:=(Qr (I vw).2.2).choose_spec;exact W5 (by rw [<- V,k8])}}
  rw [vr,card_product,v2,vh]
 have P:∀e∈m,#(m.filter (λs=>Disjoint (e∩U) (s∩U)))=2:=by
  intro e he;obtain⟨r,gm,h9⟩:=I he;obtain⟨vc,hv⟩:=Qr gm;obtain⟨v4,vt⟩:=Qr h9;have Y:vc∈U0:=(K (hv▸Qe vc)).2;have X:v4∈U1:=(K (vt▸Qe v4)).2;have k5:#(e∩U)=2:=(by have h2:=(I r).2;have h3:=vq e r;by_contra ve;have hm:e∈L3:=J ⟨r,by dsimp only [U] at h2 h3 ve ⊢;omega⟩;rw [S,Q] at hm;have:=(K (vt▸Qe v4));exact(Q3 this.2).2 (R ⟨hm▸this.1,(Q3 this.2).1⟩));have t:e∩U={vc,v4}:=by
   have H:vc≠v4:=λh=>(Q3 X).2 (h▸Y);have u:({vc,v4}:Finset (Fin n))⊆e∩U:=by
    intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl
    {exact R ⟨(K (hv▸Qe _)).1,(K Y).2⟩};{exact R ⟨(K (vt▸Qe _)).1,(Q3 X).1⟩}
   exact(QC u (by rw [k5,Q6 H])).symm
  have vr:#(m.filter (λs=>Disjoint (e∩U) (s∩U)))=#((U0.erase vc)×ˢ(U1.erase v4)):=by
   apply card_bij (λs h'=>((Qr (I (I h').1).2.1).choose,(Qr (I (I h').1).2.2).choose))
   {
 intro s h';obtain⟨gn,vn⟩:=I h';obtain⟨_,h1,h2⟩:=I gn;set x:=(Qr h1).choose;set y:=(Qr h2).choose;have hx:=K ((Qr h1).choose_spec▸Qe x);have hy:=K ((Qr h2).choose_spec▸Qe y);refine Zc ⟨Qf ⟨λh=>?_,hx.2⟩,Qf ⟨λh=>?_,hy.2⟩⟩
 {exact Q8 vn (by rw [t];simp) (R ⟨h▸hx.1,(K Y).2⟩)}
 {exact Q8 vn (by rw [t];simp) (R ⟨h▸hy.1,(Q3 X).1⟩)}}
   {
 intro l T o W v1;obtain⟨vy,kf,ke⟩:=I (I T).1;obtain⟨vx,g7,g6⟩:=I (I W).1;set E:=(Qr kf).choose;set v3:=(Qr ke).choose;have hw:=(Qr kf).choose_spec;have w:=(Qr ke).choose_spec;have kt:=(Qr g7).choose_spec;have hu:=(Qr g6).choose_spec;rcases Qa v1 with ⟨vv,vu⟩;have H:E≠v3:=λh=>(Q3 (K (w▸Qe v3)).2).2
   (h▸(K (hw▸Qe E)).2)
 have u:({E,v3}:Finset (Fin n))⊆l∩o:=by
  intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl
  {exact R ⟨(K (hw▸Qe _)).1,(K (vv▸kt▸Qe _)).1⟩};{exact R ⟨(K (w▸Qe _)).1,(K (vu▸hu▸Qe _)).1⟩}
 by_contra D;have kd:2<=#(l∩o):=(Q6 H).symm▸Q1 u;have h1:=d l (O (I vy).1).2
  o (O (I vx).1).2 D;omega}
   {
 intro ⟨x,y⟩ hp;obtain⟨hx,hy⟩:=Qs hp;obtain⟨ge,v9⟩:=O hx;obtain⟨gc,w⟩:=O hy;have ks:x∈U:=(K v9).2;have kr:y∈U:=(Q3 w).1;have H:x≠y:=λh=>(Q3 w).2 (h▸v9);obtain⟨s,gp,kj,ki⟩:=f x y H;have k4:s≠b:=λh=>Q8 (QL:Disjoint b U) (h▸kj) ks;have N:({x,y}:Finset (Fin n))⊆s∩U:=(by intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl<;>exact R (by tauto));have vm:s∈LU:=J ⟨Qf ⟨k4,gp⟩,(Q6 H).symm▸Q1 N⟩;have kx:s≠v8:=λh=>(Q3 w).2 (R ⟨h▸ki,kr⟩);have ky:#(s∩U)=2:=(by have h2:=(I vm).2;have h3:=vq s vm;by_contra ve;have hm:s∈L3:=J ⟨vm,by dsimp only [U] at h2 h3 ve ⊢;omega⟩;rw [S,Q] at hm;exact kx hm);have v6:s∩U={x,y}:=(QC N (by rw [ky,Q6 H])).symm;have k9:s∩U0={x}:=by
  ext z;simp only [QV,Q];constructor
  {rintro⟨hr,hs⟩;have v5:z∈s∩U:=R ⟨hr,(K hs).2⟩;rw [v6,Q0,Q] at v5;exact v5.resolve_right (λh=>(Q3 w).2 (h▸hs))};{rintro rfl;exact⟨kj,v9⟩}
 have k8:s∩U1={y}:=by
  ext z;simp only [QV,Q];constructor
  {rintro⟨hr,vp⟩;have v5:z∈s∩U:=R ⟨hr,(Q3 vp).1⟩;rw [v6,Q0,Q] at v5;exact v5.resolve_left (λh=>(Q3 vp).2 (h▸v9))};{rintro rfl;exact⟨ki,w⟩}
 have vz:Disjoint (e∩U) (s∩U):=by
  rw [t,v6,Qm];intro z vp gb;simp only [Q0,Q] at vp gb;rcases vp with rfl|rfl<;>rcases gb with h|h
  {exact ge h.symm};{exact(Q3 w).2 (h▸Y)};{exact(Q3 X).2 (h▸v9)};{exact gc h.symm}
 have vl:s∈m.filter (λs=>Disjoint (e∩U) (s∩U)):=J ⟨J ⟨vm,by rw [k9];simp,by rw [k8];simp⟩,vz⟩;refine⟨s,vl,Qo ?_ ?_⟩
 {have V:=(Qr (I (I vl).1).2.1).choose_spec;exact W5 (by rw [<- V,k9])}
 {have V:=(Qr (I (I vl).1).2.2).choose_spec;exact W5 (by rw [<- V,k8])}}
  rw [vr,card_product,Q9 Y,Q9 X,v2,vh]
 have q:∀e∈m,1<=#(m.filter (λs=>e≠s/\Disjoint e s))/\#(m.filter (λs=>e≠s/\Disjoint e s))<=2:=by
  intro e he;have r:e∈LU:=(I he).1;have u:m.filter (λs=>e≠s/\Disjoint e s)⊆m.filter (λs=>Disjoint (e∩U) (s∩U)):=λs h'=>J ⟨(I h').1,QA λz h1 h2=>Q8 (I h').2.2 (K h1).1 (K h2).1⟩;have kv:#(m.filter (λs=>e≠s/\Disjoint e s))<=2:=(Q1 u).trans (Z5 (P e he));have h0:#(m.filter (λs=>Disjoint (e∩U) (s∩U)) \m.filter (λs=>e≠s/\Disjoint e s))<=1:=by
   refine Zp.mpr λl T o W=>?_;obtain⟨h6,g8⟩:=Q3 T;obtain⟨h5,g5⟩:=Q3 W;have h9:=(I h6).1;have kp:=(I h5).1;have k0:∀s,s∈m->Disjoint (e∩U) (s∩U)->s∉m.filter (λx=>e≠x/\Disjoint e x)->¬Disjoint e s:=by
    intro s t6 t7 gk hd;have D:e≠s:=λv1=>by
     have h2:2<=#(e∩U):=(I r).2;obtain⟨z,v⟩:=Qb (by omega:0<#(e∩U));exact Q8 t7 v (v1▸v)
    exact gk (J ⟨t6,D,hd⟩)
   exact F e r l (I h9).1 o (I kp).1
    (I h6).2 (I h5).2
    (k0 l h9 (I h6).2 g8)
    (k0 o kp (I h5).2 g5)
  have vk:=Zw u;rw [P e he] at vk;exact⟨by omega,kv⟩
 obtain⟨hi,g2,hg,g0,hh,g1,hf,kz,h1,h2,gx,gw,gv,gu⟩:=Wx m (λx y=>x≠y/\Disjoint x y) vb
   (λ_ _ ⟨D,hd⟩=>⟨D.symm,hd.symm⟩) (λ_ ⟨D,_⟩=>D rfl)
   (λe he=>by convert (q e he).1) (λe he=>by convert (q e he).2)
 let C:Fin 2->Finset (Finset (Fin n)):=λi=>if i.1=0 then {hi,hg} else {hh,hf};refine Ww LU C ?_ ?_ ?_ ?_
 {
 intro i z v;dsimp only [C] at v;split_ifs at v<;>simp only [Q0,Q] at v
 {rcases v with rfl|rfl<;>exact(I (by assumption)).1}
 {rcases v with rfl|rfl<;>exact(I (by assumption)).1}}
 {
 intro i j va
 fin_cases i<;>fin_cases j
 {exact(va rfl).elim};{dsimp only [C];simp only [↓reduceIte,ZM];rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>tauto};{dsimp only [C];simp only [↓reduceIte,ZM];rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>tauto}
 {exact(va rfl).elim}}
 {
 intro i x hx y hy H
 fin_cases i<;>dsimp only [C] at hx hy<;>simp only [↓reduceIte,ZM,Q0,Q] at hx hy
 {
 rcases hx with rfl|rfl<;>rcases hy with rfl|rfl;{exact(H rfl).elim};{exact h1.2};{exact h1.2.symm}
 {exact(H rfl).elim}}
 {
 rcases hx with rfl|rfl<;>rcases hy with rfl|rfl;{exact(H rfl).elim};{exact h2.2};{exact h2.2.symm}
 {exact(H rfl).elim}}}
 {
 have kh:univ.biUnion C={hi,hg,hh,hf}:=by
  ext z;simp only [Za,Qd,Z2,Fin.exists_fin_two,C,Fin.val_zero,↓reduceIte,Fin.val_one,ZM,Q0,Q];tauto
 have v7:({hi,hg,hh,hf}:Finset (Finset (Fin n)))⊆LU:=by
  intro z v;simp only [Q0,Q] at v;rcases v with rfl|rfl|rfl|rfl
  {exact(I g2).1};{exact(I g0).1};{exact(I g1).1};{exact(I kz).1}
 have h4:#({hi,hg,hh,hf}:Finset (Finset (Fin n)))=4:=(by rw [QQ (by simp [h1.1,gx,gw]),QQ (by simp [gv,gu]),Q6 h2.1]);rw [kh,Qh v7,gt,h4]}}
def WC {n:ℕ} (b e₁ e₂:Finset (Fin n)):Prop:=
  ∃x∈b,x∈e₁/\x∈e₂
lemma WD {n:ℕ} {b e₁ e₂:Finset (Fin n)} (h:WC b e₁ e₂) :
    WC b e₂ e₁:=
  let ⟨x,hxb,h1,h2⟩:=h;⟨x,hxb,h2,h1⟩
lemma WE {n:ℕ} {L:Finset (Finset (Fin n))} {b e₁ e₂ e₃:Finset (Fin n)} (h:b∈L) (e:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (d:e₂∈L.erase b) (g:WC b e₁ e₂) (f:WC b e₂ e₃) : WC b e₁ e₃:=by
 obtain⟨i,k,q,p⟩:=g;obtain⟨j,l,o,m⟩:=f;have s:#(e₂∩b)<=1:=e e₂ (O d).2 b h (O d).1;have r:i=j:=Zp.mp s i (R ⟨p,k⟩) j (R ⟨o,l⟩);exact⟨i,k,q,r▸m⟩
lemma WF {n:ℕ} {L:Finset (Finset (Fin n))} {b e₁ e₂:Finset (Fin n)} (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (e:e₁∈L) (d:e₂∈L) (i:e₁≠e₂) {y:Fin n} (g:y∈univ\b) (k:y∈e₁) (j:y∈e₂) : ¬WC b e₁ e₂:=by
 rintro⟨x,o,r,q⟩;have m:x≠y:=λh=>(Q3 g).2 (h▸o);have l:({x,y}:Finset (Fin n))⊆e₁∩e₂:=(by intro z p;simp only [Q0,Q] at p;rcases p with rfl|rfl<;>exact R (by tauto));have s:2<=#(e₁∩e₂):=(Q6 m).symm▸Q1 l;have t:=f e₁ e e₂ d i;omega
lemma WG {n:ℕ} {b e₁ e₂:Finset (Fin n)} (a:Disjoint (e₁∩(univ\b)) (e₂∩(univ\b))) (c:¬WC b e₁ e₂):Disjoint e₁ e₂:=by
 rw [Qm];intro z f e
 by_cases d:z∈b;{exact c ⟨z,d,f,e⟩}
 {
 exact Q8 a
  (R ⟨f,Qg ⟨Qd _,d⟩⟩)
  (R ⟨e,Qg ⟨Qd _,d⟩⟩)}
lemma WH {n:ℕ} {L:Finset (Finset (Fin n))} {b:Finset (Fin n)} (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) {i j:Fin n} (k:i∈univ\b) (l:j∈univ\b) (d:i≠j) : ∃e∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),i∈e/\j∈e/\∀e'∈L,i∈e'->j∈e'->e'=e:=by
 obtain⟨e,r,q,u⟩:=g i j d;have v:e≠b:=λh=>(Q3 k).2 (h▸q);have p:({i,j}:Finset (Fin n))⊆e∩(univ\b):=(by intro z o;simp only [Q0,Q] at o;rcases o with rfl|rfl<;>exact R (by tauto));refine⟨e,J ⟨Qf ⟨v,r⟩,(Q6 d).symm▸Q1 p⟩,q,u,?_⟩;intro e' s x w;by_contra t;have m:({i,j}:Finset (Fin n))⊆e'∩e:=(by intro z o;simp only [Q0,Q] at o;rcases o with rfl|rfl<;>exact R (by tauto));have y:2<=#(e'∩e):=(Q6 d).symm▸Q1 m;have A:=f e' s e r t;omega
lemma WI {α:Type*} {eq:α->α->Prop} {a m c:α} (b:eq a m->eq m c->eq a c) (d:¬eq a c) : ¬eq a m\/¬eq m c:=by
 by_cases h:eq a m;{exact Or.inr λhmc=>d (b h hmc)};{exact Or.inl h}
lemma WJ {α:Type*} {eq:α->α->Prop} {e₁ e₂ f₁ f₂:α} (b:∀x y,eq x y->eq y x) (a:∀x y z,eq x y->eq y z->eq x z) (d:¬eq e₁ e₂) (c:¬eq f₁ f₂) : (¬eq e₁ f₁/\¬eq e₂ f₂)\/(¬eq e₁ f₂/\¬eq e₂ f₁):=by
 by_cases f:eq e₁ f₁;{exact Or.inr ⟨λh=>c (a f₁ e₁ f₂ (b _ _ f) h),λh=>d (a e₁ f₁ e₂ f (b _ _ h))⟩}
 {
 by_cases e:eq e₂ f₂;{exact Or.inr ⟨λh=>d (a e₁ f₂ e₂ h (b _ _ e)),λh=>c (a f₁ e₂ f₂ (b _ _ h) e)⟩}
 {exact Or.inl ⟨f,e⟩}}
lemma WK (e:Fin 6->Fin 6->Prop) (a:∀i j,e i j->e j i) (b:∀i j k,e i j->e j k->e i k) (f:∀i:Fin 6,¬e i ⟨(i.1+1) % 6,Nat.mod_lt _ (by omega)⟩) : ∃c:Fin 6->Fin 3,(∀i j:Fin 6,i≠j->c i=c j->(i.1+1) % 6≠j.1/\(j.1+1) % 6≠i.1/\¬e i j)/\((∀d:Fin 3,#(univ.filter (λi=>c i=d))=2)\/(∀i,c i≠2)):=by
 have W:¬e 0 1:=f 0;have D:¬e 1 2:=f 1;have C:¬e 2 3:=f 2;have o:¬e 3 4:=f 3;have n:¬e 4 5:=f 4;have B:¬e 5 0:=f 5;have l:∀(c:Fin 6->Fin 3) (M G L F H E:Fin 6),(∀i j:Fin 6,i≠j->c i=c j->(i.1+1) % 6≠j.1/\(j.1+1) % 6≠i.1/\((i=M/\j=G)\/(i=G/\j=M)\/(i=L/\j=F)\/(i=F/\j=L)\/(i=H/\j=E)\/(i=E/\j=H)))->(∀d:Fin 3,#(univ.filter (λi=>c i=d))=2)->¬e M G->¬e L F->¬e H E->∃c:Fin 6->Fin 3,(∀i j:Fin 6,i≠j->c i=c j->(i.1+1) % 6≠j.1/\(j.1+1) % 6≠i.1/\¬e i j)/\((∀d:Fin 3,#(univ.filter (λi=>c i=d))=2)\/(∀i,c i≠2)):=by
  intro c M G L F H E v x U T S;refine⟨c,λi j hij hcij=>?_,Or.inl x⟩;obtain⟨P,N,w⟩:=v i j hij hcij;refine⟨P,N,?_⟩;rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  {exact U};{exact λh=>U (a _ _ h)};{exact T};{exact λh=>T (a _ _ h)};{exact S};{exact λh=>S (a _ _ h)}
 by_cases g:e 0 3
 {
 by_cases m:e 1 4
 {
 by_cases A:e 2 5
 {
 have u:¬e 0 2:=λh=>C (b 2 0 3 (a _ _ h) g);have t:¬e 0 4:=λh=>o (b 3 0 4 (a _ _ g) h);have q:¬e 2 4:=λh=>n (b 4 2 5 (a _ _ h) A);have s:¬e 1 3:=λh=>o (b 3 1 4 (a _ _ h) m);have r:¬e 1 5:=λh=>n (b 4 1 5 (a _ _ m) h);have p:¬e 3 5:=λh=>B (b 5 3 0 (a _ _ h) (a _ _ g));let c:Fin 6->Fin 3:=![0,1,0,1,0,1];have v:∀i j:Fin 6,i≠j->c i=c j->(i.1+1) % 6≠j.1/\(j.1+1) % 6≠i.1/\((i=0/\j=2)\/(i=2/\j=0)\/(i=0/\j=4)\/(i=4/\j=0)\/(i=2/\j=4)\/(i=4/\j=2)\/(i=1/\j=3)\/(i=3/\j=1)\/(i=1/\j=5)\/(i=5/\j=1)\/(i=3/\j=5)\/(i=5/\j=3)):=(by decide);refine⟨c,λi j hij hcij=>?_,Or.inr (by decide)⟩;obtain⟨P,N,V⟩:=v i j hij hcij;refine⟨P,N,?_⟩;rcases V with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
  ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 {exact u};{exact λh=>u (a _ _ h)};{exact t};{exact λh=>t (a _ _ h)};{exact q};{exact λh=>q (a _ _ h)};{exact s};{exact λh=>s (a _ _ h)};{exact r};{exact λh=>r (a _ _ h)};{exact p}
 {exact λh=>p (a _ _ h)}}
 {
 exact l ![1,2,0,2,1,0] 2 5 0 4 1 3 (by decide) (by decide) A
  (λh=>o (b 3 0 4 (a _ _ g) h))
  (λh=>o (b 3 1 4 (a _ _ h) m))}}
 {
 exact l ![1,0,1,2,0,2] 1 4 0 2 3 5 (by decide) (by decide) m
  (λh=>C (b 2 0 3 (a _ _ h) g))
  (λh=>B (b 5 3 0 (a _ _ h) (a _ _ g)))}}
 {
 by_cases z:e 1 5
 {
 exact l ![0,1,2,0,1,2] 0 3 1 4 2 5 (by decide) (by decide) g
  (λh=>n (b 4 1 5 (a _ _ h) z))
  (λh=>D (b 1 5 2 z (a _ _ h)))}
 {
 by_cases y:e 2 4
 {
 exact l ![0,1,2,0,1,2] 0 3 1 4 2 5 (by decide) (by decide) g
  (λh=>D (b 1 4 2 h (a _ _ y)))
  (λh=>n (b 4 2 5 (a _ _ y) h))}
 {exact l ![0,1,2,0,2,1] 0 3 1 5 2 4 (by decide) (by decide) g z y}}}
def WL (i j:Fin 7):Prop:=
  (i=0/\(j=3\/j=4\/j=5\/j=6))\/
  (j=0/\(i=3\/i=4\/i=5\/i=6))\/
  (i=1/\(j=3\/j=4))\/(j=1/\(i=3\/i=4))\/
  (i=2/\(j=3\/j=5))\/(j=2/\(i=3\/i=5))\/
  (i=3/\j=6)\/(i=6/\j=3)\/
  (i=4/\j=5)\/(i=5/\j=4)
instance:DecidableRel WL:=λi j=>by unfold WL;infer_instance
lemma WM (d:Fin 7->Fin 7->Prop) (a:∀i j,d i j->d j i) (b:∀i j k,d i j->d j k->d i k) (f:¬d 0 1) (e:¬d 0 2) (n:¬d 1 5) (m:¬d 3 4) (l:¬d 3 5) (g:¬d 4 6) : ∃c:Fin 7->Fin 4,∀i j:Fin 7,i≠j->c i=c j->WL i j/\¬d i j:=by
 have r:∀(c:Fin 7->Fin 4) (D A C z B y:Fin 7),(∀i j:Fin 7,i≠j->c i=c j->WL i j/\((i=D/\j=A)\/(i=A/\j=D)\/(i=C/\j=z)\/(i=z/\j=C)\/(i=B/\j=y)\/(i=y/\j=B)))->¬d D A->¬d C z->¬d B y->∃c:Fin 7->Fin 4,∀i j:Fin 7,i≠j->c i=c j->WL i j/\¬d i j:=by
  intro c D A C z B y v L H G;refine⟨c,λi j hij hcij=>?_⟩;obtain⟨E,F⟩:=v i j hij hcij;refine⟨E,?_⟩;rcases F with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  {exact L};{exact λh=>L (a _ _ h)};{exact H};{exact λh=>H (a _ _ h)};{exact G};{exact λh=>G (a _ _ h)}
 by_cases q:d 1 4
 {
 have o:¬d 0 4:=λh=>f (b 0 4 1 h (a _ _ q));have s:¬d 1 3:=λh=>m (b 3 1 4 (a _ _ h) q);have t:¬d 4 5:=λh=>n (b 1 4 5 q h)
 by_cases p:d 2 5
 {
 have u:¬d 0 5:=λh=>e (b 0 5 2 h (a _ _ p));let c:Fin 7->Fin 4:=![0,1,2,1,0,0,3];have v:∀i j:Fin 7,i≠j->c i=c j->WL i j/\((i=0/\j=4)\/(i=4/\j=0)\/(i=0/\j=5)\/(i=5/\j=0)\/(i=4/\j=5)\/(i=5/\j=4)\/(i=1/\j=3)\/(i=3/\j=1)):=(by decide);refine⟨c,λi j hij hcij=>?_⟩;obtain⟨E,F⟩:=v i j hij hcij;refine⟨E,?_⟩;rcases F with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 {exact o};{exact λh=>o (a _ _ h)};{exact u};{exact λh=>u (a _ _ h)};{exact t};{exact λh=>t (a _ _ h)};{exact s}
 {exact λh=>s (a _ _ h)}}
 {exact r ![0,1,2,1,0,2,3] 0 4 1 3 2 5 (by decide) o s p}}
 {
 by_cases p:d 2 5
 {
 exact r ![0,1,2,2,1,0,3] 0 5 1 4 2 3 (by decide)
  (λh=>e (b 0 5 2 h (a _ _ p))) q
  (λh=>l (b 3 2 5 (a _ _ h) p))}
 {
 by_cases w:d 0 6
 {
 have o:¬d 0 4:=λh=>g (b 4 0 6 (a _ _ h) w)
 by_cases x:d 0 3
 {
 exact r ![0,1,2,1,0,2,3] 0 4 1 3 2 5 (by decide) o
  (λh=>f (b 0 3 1 x (a _ _ h))) p}
 {exact r ![0,1,2,0,1,2,3] 0 3 1 4 2 5 (by decide) x q p}}
 {exact r ![0,1,2,3,1,2,0] 0 6 1 4 2 5 (by decide) w q p}}}
lemma WN {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (r:b∈L) (o:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (x y:Fin 3->Fin n) (l:QP x) (g:QP y) (q:∀i j,x i≠y j) (E:Fin 3->Fin 3->Finset (Fin n)) (m:∀i j,E i j∈L.erase b) (e:∀i j,E i j∩(univ\b)={x i,y j}) : ∃ σ:Equiv.Perm (Fin 3),∀i j:Fin 3,i≠j->Disjoint (E i (σ i)) (E j (σ j)):=by
 let U:=univ\b;have v4:∀t v s u:Fin 3,t≠s->v≠u->Disjoint (E t v∩U) (E s u∩U):=by
  intro t v s u hi hj;rw [e t v,e s u,Qm];intro z vb va;simp only [Q0,Q] at vb va;rcases vb with rfl|rfl<;>rcases va with h|h
  {exact hi (l h)};{exact q t u h};{exact q s v h.symm};{exact hj (g h)}
 have T:∀t v s u:Fin 3,E t v=E s u->t=s/\v=u:=by
  intro t v s u v8;have h1:({x t,y v}:Finset (Fin n))={x s,y u}:=(by rw [<- e t v,<- e s u,v8]);have vh:x t∈({x s,y u}:Finset (Fin n)):=h1▸by simp
  have ve:y v∈({x s,y u}:Finset (Fin n)):=h1▸by simp
  simp only [Q0,Q] at vh ve;exact⟨l (vh.resolve_right (q t u)),g (ve.resolve_left (λh=>q s v h.symm))⟩
 by_contra vl;push Not at vl;have H:∀ σ:Equiv.Perm (Fin 3),∃p∈b,∃t s:Fin 3,t≠s/\p∈E t (σ t)/\p∈E s (σ s):=by
  intro σ;obtain⟨t,s,Y,vw⟩:=vl σ;have vv:WC b (E t (σ t)) (E s (σ s)):=(by by_contra v7;exact vw (WG (v4 t (σ t) s (σ s) Y (λh=>Y (σ.injective h))) v7));obtain⟨p,W,V,M⟩:=vv;exact⟨p,W,t,s,Y,V,M⟩
 let f:Equiv.Perm (Fin 3)->Fin n:=λ σ=>(H σ).choose;have v3:QP f:=by
  intro σ₁ σ₂ v8;set p:=f σ₁;obtain⟨W,t,s,v1,vu,vt⟩:=(H σ₁).choose_spec;obtain⟨_,v,u,vp,vs,vr⟩:=(H σ₂).choose_spec;change p∈b at W;change p∈E t (σ₁ t) at vu;change p∈E s (σ₁ s) at vt;change f σ₂∈E v (σ₂ v) at vs;change f σ₂∈E u (σ₂ u) at vr;rw [<- v8] at vs vr;have C:∀A w G F:Fin 3,p∈E A w->p∈E G F->(A=G↔w=F):=by
   intro A w G F V M;constructor
   {
 intro ha;subst ha;by_contra v7;have X:E A w≠E A F:=λh=>v7 (T A w A F h).2;have vg:x A∈E A w∩U:=(by rw [e];simp);have vf:x A∈E A F∩U:=(by rw [e];simp);exact WF o (O (m A w)).2
  (O (m A F)).2 X (K vg).2
  (K vg).1 (K vf).1 ⟨p,W,V,M⟩}
   {
 intro h9;subst h9;by_contra vx;have X:E A w≠E G w:=λh=>vx (T A w G w h).1;have vd:y w∈E A w∩U:=(by rw [e];simp);have vc:y w∈E G w∩U:=(by rw [e];simp);exact WF o (O (m A w)).2
  (O (m G w)).2 X (K vd).2
  (K vd).1 (K vc).1 ⟨p,W,V,M⟩}
  have vq:∀i:Fin 3,(i=t\/i=s)->(i=v\/i=u)->σ₁ i=σ₂ i:=by
   intro i hi hj;have V:p∈E i (σ₁ i):=(by rcases hi with rfl|rfl<;>assumption);have M:p∈E i (σ₂ i):=(by rcases hj with rfl|rfl<;>assumption);exact(C i (σ₁ i) i (σ₂ i) V M).mp rfl
  have v2:∀k:Fin 3,σ₁ k=σ₂ k:=by
   have N:∀k:Fin 3,(k=v\/k=u)->σ₁ k=σ₂ k:=by
    intro k hk
    by_cases v0:k=t\/k=s;{exact vq k v0 hk};{have M:p∈E k (σ₂ k):=(by rcases hk with rfl|rfl<;>assumption);have vn:σ₂ k≠σ₁ t:=λh=>v0 (Or.inl ((C k (σ₂ k) t (σ₁ t) M vu).mpr h));have vm:σ₂ k≠σ₁ s:=λh=>v0 (Or.inr ((C k (σ₂ k) s (σ₁ s) M vt).mpr h));have h5:σ₁ k≠σ₁ t:=λh=>v0 (Or.inl (σ₁.injective h));have h0:σ₁ k≠σ₁ s:=λh=>v0 (Or.inr (σ₁.injective h));have v9:σ₁ t≠σ₁ s:=λh=>v1 (σ₁.injective h);have P:∀a b c d:Fin 3,a≠b->c≠a->c≠b->d≠a->d≠b->c=d:=(by decide);exact P (σ₁ t) (σ₁ s) (σ₁ k) (σ₂ k) v9 h5 h0 vn vm}
   intro k
   by_cases Z:k=v\/k=u;{exact N k Z};{have h8:=N v (Or.inl rfl);have h7:=N u (Or.inr rfl);have h1:σ₁ k≠σ₁ v:=λh=>Z (Or.inl (σ₁.injective h));have h2:σ₁ k≠σ₁ u:=λh=>Z (Or.inr (σ₁.injective h));have h3:σ₂ k≠σ₁ v:=λh=>Z (Or.inl (σ₂.injective (h.trans h8)));have h4:σ₂ k≠σ₁ u:=λh=>Z (Or.inr (σ₂.injective (h.trans h7)));have v9:σ₁ v≠σ₁ u:=λh=>vp (σ₁.injective h);have P:∀a b c d:Fin 3,a≠b->c≠a->c≠b->d≠a->d≠b->c=d:=(by decide);exact P (σ₁ v) (σ₁ u) (σ₁ k) (σ₂ k) v9 h1 h2 h3 h4}
  exact Equiv.ext v2
 let B:Finset (Fin 3×Fin 3):=univ;have S:((univ:Finset (Equiv.Perm (Fin 3))):Set (Equiv.Perm (Fin 3))).PairwiseDisjoint
   (λ σ=>B.filter (λD=>f σ∈E D.1 D.2)):=by
  intro σ₁ _ σ₂ _ Y;change Disjoint _ _;rw [Qm];intro D h1 h2;have vz:=(I h1).2;have vy:=(I h2).2;have vk:f σ₁∈b:=(H σ₁).choose_spec.1;have vj:f σ₂∈b:=(H σ₂).choose_spec.1;have v5:#(E D.1 D.2∩b)<=1:=o (E D.1 D.2) (O (m D.1 D.2)).2 b r (O (m D.1 D.2)).1;exact Y (v3 (Zp.mp v5 (f σ₁) (R ⟨vz,vk⟩) (f σ₂) (R ⟨vy,vj⟩)))
 have vo:#(univ.biUnion (λ σ:Equiv.Perm (Fin 3)=>B.filter (λD=>f σ∈E D.1 D.2)))<=9:=by
  calc _<=#B:=Q1 (Z6 λ_ _=>Qc _ _)
    _=9:=by decide
 rw [QI S] at vo;have h6:12<=∑ σ:Equiv.Perm (Fin 3),#(B.filter (λD=>f σ∈E D.1 D.2)):=by
  calc 12=∑_σ:Equiv.Perm (Fin 3),2:=by decide
    _<=∑ σ:Equiv.Perm (Fin 3),#(B.filter (λD=>f σ∈E D.1 D.2)):=by
        refine QB λ σ _=>?_;obtain⟨_,t,s,v1,h1,h2⟩:=(H σ).choose_spec;have vi:({(t,σ t),(s,σ s)}:Finset (Fin 3×Fin 3))⊆B.filter (λD=>f σ∈E D.1 D.2):=by
          intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact J ⟨Qd _,by assumption⟩
        have v6:(t,σ t)≠(s,σ s):=λh=>v1 (Qa h).1;exact(Q6 v6).symm▸Q1 vi
 omega
def pm6:Fin 15->Fin 3->Fin 6×Fin 6
  | ⟨0,_⟩=>![ (0,1),(2,3),(4,5) ]
  | ⟨1,_⟩=>![ (0,1),(2,4),(3,5) ]
  | ⟨2,_⟩=>![ (0,1),(2,5),(3,4) ]
  | ⟨3,_⟩=>![ (0,2),(1,3),(4,5) ]
  | ⟨4,_⟩=>![ (0,2),(1,4),(3,5) ]
  | ⟨5,_⟩=>![ (0,2),(1,5),(3,4) ]
  | ⟨6,_⟩=>![ (0,3),(1,2),(4,5) ]
  | ⟨7,_⟩=>![ (0,3),(1,4),(2,5) ]
  | ⟨8,_⟩=>![ (0,3),(1,5),(2,4) ]
  | ⟨9,_⟩=>![ (0,4),(1,2),(3,5) ]
  | ⟨10,_⟩=>![ (0,4),(1,3),(2,5) ]
  | ⟨11,_⟩=>![ (0,4),(1,5),(2,3) ]
  | ⟨12,_⟩=>![ (0,5),(1,2),(3,4) ]
  | ⟨13,_⟩=>![ (0,5),(1,3),(2,4) ]
  | ⟨14,_⟩=>![ (0,5),(1,4),(2,3) ]
def WO:Fin 6->Fin 5->Fin 15
  | ⟨0,_⟩=>![0,4,8,10,12]
  | ⟨1,_⟩=>![0,5,7,9,13]
  | ⟨2,_⟩=>![1,3,7,11,12]
  | ⟨3,_⟩=>![1,5,6,10,14]
  | ⟨4,_⟩=>![2,3,8,9,14]
  | ⟨5,_⟩=>![2,4,6,11,13]
def WP (p:Fin 15) (v:Fin 6):Fin 6:=
  if (pm6 p 0).1=v then (pm6 p 0).2
  else if (pm6 p 0).2=v then (pm6 p 0).1
  else if (pm6 p 1).1=v then (pm6 p 1).2
  else if (pm6 p 1).2=v then (pm6 p 1).1
  else if (pm6 p 2).1=v then (pm6 p 2).2
  else (pm6 p 2).1
def WQ (u v:Fin 6):Fin 6×Fin 6:=
  if u.1 < v.1 then (u,v) else (v,u)
def WR (p₁ p₂:Fin 15):Fin 6->Fin 6×Fin 6:=
  let v0:Fin 6:=0
  let v1:=WP p₁ v0
  let v2:=WP p₂ v1
  let v3:=WP p₁ v2
  let v4:=WP p₂ v3
  let v5:=WP p₁ v4
  ![WQ v0 v1,WQ v1 v2,WQ v2 v3,WQ v3 v4,WQ v4 v5,WQ v5 v0]
lemma WS (p:Fin 15) (i:Fin 3):(pm6 p i).1.1<(pm6 p i).2.1:=by decide +revert
lemma WT (p:Fin 15) (i j:Fin 3) (h:i≠j) :
    (pm6 p i).1≠(pm6 p j).1/\(pm6 p i).1≠(pm6 p j).2/\
    (pm6 p i).2≠(pm6 p j).1/\(pm6 p i).2≠(pm6 p j).2:=by decide +revert
lemma WU (p₁ p₂:Fin 15) (i₁ i₂ j₁ j₂:Fin 3)
    (a:i₁≠i₂) (c:pm6 p₁ i₁=pm6 p₂ j₁) (b:pm6 p₁ i₂=pm6 p₂ j₂):p₁=p₂:=by decide +revert
lemma WV (p:Fin 15) :
    #((univ:Finset (Fin 6×Fin 5)).filter (λfj=>WO fj.1 fj.2=p))=2:=by decide +revert
lemma WW (f:Fin 6) (u v:Fin 6) (a:u.1 < v.1) :
    ∃j:Fin 5,∃i:Fin 3,pm6 (WO f j) i=(u,v):=by decide +revert
end CL
namespace CL
open Finset
def WX (k:Fin 6):Fin 6:=⟨(k.1+1) % 6,Nat.mod_lt _ (by decide)⟩
lemma WY (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (k:Fin 6) :
    (WR (WO f j₁) (WO f j₂) k).1.1<(WR (WO f j₁) (WO f j₂) k).2.1:=by decide +revert
lemma WZ (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (k:Fin 6) :
    (∃i:Fin 3,pm6 (WO f j₁) i=WR (WO f j₁) (WO f j₂) k)\/
    (∃i:Fin 3,pm6 (WO f j₂) i=WR (WO f j₁) (WO f j₂) k):=by decide +revert
lemma J0 (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (i:Fin 3) :
    ∃k:Fin 6,WR (WO f j₁) (WO f j₂) k=pm6 (WO f j₁) i:=by decide +revert
lemma J1 (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (i:Fin 3) :
    ∃k:Fin 6,WR (WO f j₁) (WO f j₂) k=pm6 (WO f j₂) i:=by decide +revert
lemma J2 (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (k₁ k₂:Fin 6)
    (h:WR (WO f j₁) (WO f j₂) k₁=WR (WO f j₁) (WO f j₂) k₂):k₁=k₂:=by decide +revert
lemma J3 (f:Fin 6) (j₁ j₂:Fin 5) (a:j₁≠j₂) (k:Fin 6) :
    (WR (WO f j₁) (WO f j₂) k).1=(WR (WO f j₁) (WO f j₂) (WX k)).1\/
    (WR (WO f j₁) (WO f j₂) k).1=(WR (WO f j₁) (WO f j₂) (WX k)).2\/
    (WR (WO f j₁) (WO f j₂) k).2=(WR (WO f j₁) (WO f j₂) (WX k)).1\/
    (WR (WO f j₁) (WO f j₂) k).2=(WR (WO f j₁) (WO f j₂) (WX k)).2:=by decide +revert
def J4:Bool:=
  (List.finRange 6).all λf=>
  (List.finRange 5).all λj₁=>
  (List.finRange 5).all λj₂=>
  (List.finRange 6).all λk₁=>
  (List.finRange 6).all λk₂=>
    if j₁ != j₂ && k₁ != k₂ && (k₁.1+1) % 6 != k₂.1 && (k₂.1+1) % 6 != k₁.1 then
      let e1:=WR (WO f j₁) (WO f j₂) k₁
      let e2:=WR (WO f j₁) (WO f j₂) k₂
      e1.1 != e2.1 && e1.1 != e2.2 && e1.2 != e2.1 && e1.2 != e2.2
    else true
lemma J5:J4=true:=by decide
lemma J6 (f:Fin 6) (j₁ j₂:Fin 5) (k₁ k₂:Fin 6) (a:j₁≠j₂) (d:k₁≠k₂) (c:(k₁.1+1) % 6≠k₂.1) (b:(k₂.1+1) % 6≠k₁.1) : (WR (WO f j₁) (WO f j₂) k₁).1≠(WR (WO f j₁) (WO f j₂) k₂).1/\(WR (WO f j₁) (WO f j₂) k₁).1≠(WR (WO f j₁) (WO f j₂) k₂).2/\(WR (WO f j₁) (WO f j₂) k₁).2≠(WR (WO f j₁) (WO f j₂) k₂).1/\(WR (WO f j₁) (WO f j₂) k₁).2≠(WR (WO f j₁) (WO f j₂) k₂).2:=by
 have e:=J5;simp only [J4,ZB,List.mem_finRange,forall_true_left] at e;have h:=e f j₁ j₂ k₁ k₂;have g:(j₁ != j₂ && k₁ != k₂ && (k₁.1+1) % 6 != k₂.1 && (k₂.1+1) % 6 != k₁.1)=true:=(by simp [a,d,c,b]);rw [QK g] at h;simp only [Bool.and_eq_true,bne_iff_ne,ne_eq] at h;exact⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
end CL
namespace CL
open Finset
open Finset
open scoped Classical
theorem J7 {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (s:b∈L) (l:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (o:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (r:#(univ\b)=6) (m:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))=2) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,(∀A B:LU,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B)/\((∀A:LU,cU A≠5)\/(∀d:Fin 3,#(LU.attach.filter (λA=>cU A=⟨3+d.1,by omega⟩))=2)):=by
 intro LU;let U:=univ\b;let eU:Fin 6≃U:=(Fintype.equivFinOfCardEq (by rw [Z8];exact r)).symm;have k0:∀p:Fin 6×Fin 6,p.1.1 < p.2.1->∃e∈LU,e∩U={(eU p.1).1,(eU p.2).1}:=by
  intro ⟨u,v⟩ huv;dsimp only at huv;have v6:(eU u).1≠(eU v).1:=λh=>by
   have:=eU.injective (Q4 h);subst this;omega
  obtain⟨e,kl,ko,kn,_⟩:=WH l o (eU u).2 (eU v).2 v6;have vi:({(eU u).1,(eU v).1}:Finset (Fin n))⊆e∩U:=by
   intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨ko,(eU u).2⟩};{exact R ⟨kn,(eU v).2⟩}
  exact⟨e,kl,(QC vi (by rw [m e kl,Q6 v6])).symm⟩
 let P:Fin 6×Fin 6->Finset (Fin n):=λp=>if h:p.1.1 < p.2.1 then (k0 p h).choose else ∅;have Z:∀p:Fin 6×Fin 6,p.1.1 < p.2.1->P p∈LU:=λp h=>by
  dsimp only [P];rw [Qk h];exact(k0 p h).choose_spec.1
 have Y:∀p:Fin 6×Fin 6,p.1.1 < p.2.1->P p∩U={(eU p.1).1,(eU p.2).1}:=λp h=>by
  dsimp only [P];rw [Qk h];exact(k0 p h).choose_spec.2
 have vb:∀p q:Fin 6×Fin 6,p.1.1 < p.2.1->q.1.1 < q.2.1->P p=P q->p=q:=by
  intro ⟨u1,v1⟩ ⟨u2,v2⟩ h1 h2 v9;dsimp only at h1 h2;have kg:({(eU u1).1,(eU v1).1}:Finset (Fin n))={(eU u2).1,(eU v2).1}:=(by rw [<- Y (u1,v1) h1,<- Y (u2,v2) h2,v9]);have kb:(eU u1).1∈({(eU u2).1,(eU v2).1}:Finset (Fin n)):=kg▸by simp
  have ka:(eU v1).1∈({(eU u2).1,(eU v2).1}:Finset (Fin n)):=kg▸by simp
  simp only [Q0,Q] at kb ka;rcases kb with h|h<;>rcases ka with h'|h'
  {have a:=eU.injective (Q4 h);have c:=eU.injective (Q4 h');subst a;subst c;omega};{exact Qo (eU.injective (Q4 h)) (eU.injective (Q4 h'))};{have a:=eU.injective (Q4 h);have c:=eU.injective (Q4 h');subst a;subst c;omega};{have a:=eU.injective (Q4 h);have c:=eU.injective (Q4 h');subst a;subst c;omega}
 have vl:∀p q:Fin 6×Fin 6,p.1.1 < p.2.1->q.1.1 < q.2.1->p.1≠q.1->p.1≠q.2->p.2≠q.1->p.2≠q.2->Disjoint (P p∩U) (P q∩U):=by
  intro p q hp hq h1 h2 h3 h4;rw [Y p hp,Y q hq,Qm];intro z g9 g8;simp only [Q0,Q] at g9 g8;rcases g9 with rfl|rfl<;>rcases g8 with h|h
  {exact h1 (eU.injective (Q4 h))};{exact h2 (eU.injective (Q4 h))};{exact h3 (eU.injective (Q4 h))};{exact h4 (eU.injective (Q4 h))}
 have h7:∀a∈LU,∃p:Fin 6×Fin 6,p.1.1 < p.2.1/\P p=a:=by
  intro a ha;obtain⟨x,y,gs,v9⟩:=QX (m a ha);have gt:x∈U:=(K (v9▸Qz x {y})).2;have gr:y∈U:=(K (v9▸QG (Qe y))).2;set u:=eU.symm ⟨x,gt⟩;set v:=eU.symm ⟨y,gr⟩;have k5:u≠v:=λh=>gs (Q7 Subtype.val (eU.symm.injective h));have g3:u.1 < v.1\/v.1 < u.1:=(by have:u.1≠v.1:=λh=>k5 (Fin.ext h);omega);have hu:∀p:Fin 6×Fin 6,p.1.1 < p.2.1->P p∩U=a∩U->P p=a:=by
   intro p hp gm;have vi:P p∩U⊆P p∩a:=λz hz=>R ⟨(K hz).1,(K (gm▸hz)).1⟩;have h2:2<=#(P p∩a):=(by have:=m (P p) (Z p hp);exact this▸Q1 vi);by_contra v6;have h1:=l (P p) (O (I (Z p hp)).1).2
    a (O (I ha).1).2 v6
   omega
  rcases g3 with h6|h6;{refine⟨(u,v),h6,hu (u,v) h6 ?_⟩;rw [Y (u,v) h6,v9];simp [u,v]};{refine⟨(v,u),h6,hu (v,u) h6 ?_⟩;rw [Y (v,u) h6,v9,pair_comm];simp [u,v]}
 let v0:Finset (Fin 15):=univ.filter (λp=>∀i j:Fin 3,i≠j->Disjoint (P (pm6 p i)) (P (pm6 p j)));let vj:Finset (Fin 15):=univ\v0;have hr:#vj<=7:=by
  have vo:∀p∈vj,∃x∈b,∃C w:Fin 3,C≠w/\x∈P (pm6 p C)/\x∈P (pm6 p w):=by
   intro p hp;have kp:p∉v0:=(Q3 hp).2;simp only [v0,Qp,Qd,Z2] at kp;push Not at kp;obtain⟨C,w,v6,gx⟩:=kp;have hd:=WT p C w v6;have gw:WC b (P (pm6 p C)) (P (pm6 p w)):=(by by_contra kr;exact gx (WG (vl _ _ (WS p C) (WS p w) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2) kr));obtain⟨x,k4,h1,h2⟩:=gw;exact⟨x,k4,C,w,v6,h1,h2⟩
  let g:vj->Fin n:=λp=>(vo p.1 p.2).choose;have kc:QP g:=by
   intro v5 v3 v9;set x:=g v5;obtain⟨k4,C,w,hy,gq,gp⟩:=(vo v5.1 v5.2).choose_spec;obtain⟨_,V,T,gd,g7,g6⟩:=(vo v3.1 v3.2).choose_spec;change x∈b at k4;change x∈P (pm6 v5.1 C) at gq;change x∈P (pm6 v5.1 w) at gp;change g v3∈P (pm6 v3.1 V) at g7;change g v3∈P (pm6 v3.1 T) at g6;rw [<- v9] at g7 g6;have vv:∀M W:Fin 6×Fin 6,M.1.1 < M.2.1->W.1.1 < W.2.1->x∈P M->x∈P W->M≠W->M.1≠W.1/\M.1≠W.2/\M.2≠W.1/\M.2≠W.2:=by
    intro M W k8 k7 gv gu v6;have vm:P M≠P W:=λh=>v6 (vb M W k8 k7 h);have hn:=(O (I (Z M k8)).1).2;have hm:=(O (I (Z W k7)).1).2;have v7:∀v:Fin 6,(eU v).1∈P M->(eU v).1∈P W->False:=λv hv1 hv2=>WF l hn hm vm (eU v).2 hv1 hv2 ⟨x,k4,gv,gu⟩;have h0:(eU M.1).1∈P M:=(K (by rw [Y M k8];simp)).1;have vz:(eU M.2).1∈P M:=(K (by rw [Y M k8];simp)).1;have vy:(eU W.1).1∈P W:=(K (by rw [Y W k7];simp)).1;have vx:(eU W.2).1∈P W:=(K (by rw [Y W k7];simp)).1;exact⟨λh=>v7 M.1 h0 (h▸vy),λh=>v7 M.1 h0 (h▸vx),λh=>v7 M.2 vz (h▸vy),λh=>v7 M.2 vz (h▸vx)⟩
   have hf:∀(a b:Fin 15) (C w V T:Fin 3),C≠w->V≠T->(∀e₁∈({pm6 a C,pm6 a w,pm6 b V,pm6 b T}:Finset (Fin 6×Fin 6)),∀e₂∈({pm6 a C,pm6 a w,pm6 b V,pm6 b T}:Finset (Fin 6×Fin 6)),e₁≠e₂->e₁.1≠e₂.1/\e₁.1≠e₂.2/\e₁.2≠e₂.1/\e₁.2≠e₂.2)->a=b:=by
    intro a b C w V T hi hj ga;let S:Finset (Fin 6×Fin 6):={pm6 a C,pm6 a w,pm6 b V,pm6 b T};have vi:∀p:Fin 15,∀G F:Fin 3,G≠F->pm6 p G∈S->pm6 p F∈S->∀e∈S,∃k:Fin 3,pm6 p k=e:=by
     intro p G F hc kb ka e kd
     by_cases h1:e=pm6 p G;{exact⟨G,h1.symm⟩}
     {
 by_cases h2:e=pm6 p F;{exact⟨F,h2.symm⟩}
 {
 have t5:=ga e kd (pm6 p G) kb h1;have t4:=ga e kd (pm6 p F) ka h2;have gi:∃v8:Fin 3,v8≠G/\v8≠F:=by
  have:∀x y:Fin 3,x≠y->∃z:Fin 3,z≠x/\z≠y:=(by decide);exact this G F hc
 obtain⟨v8,ki,kh⟩:=gi;refine⟨v8,?_⟩;have ks:e.1.1 < e.2.1:=(by simp only [S,Q0,Q] at kd;rcases kd with rfl|rfl|rfl|rfl<;>exact WS _ _);have gy:=WS p v8;have tc:=WT p v8 G ki;have tb:=WT p v8 F kh;have k6:∀(p:Fin 15) (G F v8:Fin 3) (e:Fin 6×Fin 6),G≠F->v8≠G->v8≠F->e.1.1 < e.2.1->(e.1≠(pm6 p G).1/\e.1≠(pm6 p G).2/\e.2≠(pm6 p G).1/\e.2≠(pm6 p G).2)->(e.1≠(pm6 p F).1/\e.1≠(pm6 p F).2/\e.2≠(pm6 p F).1/\e.2≠(pm6 p F).2)->pm6 p v8=e:=(by decide);exact k6 p G F v8 e hc ki kh ks t5 t4}}
    obtain⟨G,hx⟩:=vi a C w hi (by simp [S]) (by simp [S]) (pm6 b V) (by simp [S]);obtain⟨F,hw⟩:=vi a C w hi (by simp [S]) (by simp [S]) (pm6 b T) (by simp [S]);have hc:G≠F:=λh=>by
     have:pm6 b V=pm6 b T:=(by rw [<- hx,<- hw,h]);exact(WT b V T hj).1 (Q7 Qq this)
    exact WU a b G F V T hc hx hw
   refine Q4 (hf v5.1 v3.1 C w V T hy gd λe₁ he₁ e₂ he₂ v6=>?_);have vr:∀e∈({pm6 v5.1 C,pm6 v5.1 w,pm6 v3.1 V,pm6 v3.1 T}:Finset (Fin 6×Fin 6)),e.1.1 < e.2.1/\x∈P e:=by
    intro e he;simp only [Q0,Q] at he;rcases he with rfl|rfl|rfl|rfl
    {exact⟨WS _ _,gq⟩};{exact⟨WS _ _,gp⟩};{exact⟨WS _ _,g7⟩};{exact⟨WS _ _,g6⟩}
   exact vv e₁ e₂ (vr e₁ he₁).1 (vr e₂ he₂).1 (vr e₁ he₁).2 (vr e₂ he₂).2 v6
  let vc:Finset (Fin 6×Fin 6):=univ.filter (λp=>p.1.1 < p.2.1);have ho:#vc=15:=(by decide);have h8:(vj.attach:Set vj).PairwiseDisjoint (λp=>vc.filter (λe=>g p∈P e)):=by
   intro v5 _ v3 _ v6;change Disjoint _ _;rw [Qm];intro e h1 h2;have k1:e.1.1 < e.2.1:=(I (I h1).1).2;have kf:#(P e∩b)<=1:=l (P e)
    (O (I (Z e k1)).1).2 b s
    (O (I (Z e k1)).1).1
   exact v6 (kc (Zp.mp kf (g v5) (R ⟨(I h1).2,(vo v5.1 v5.2).choose_spec.1⟩) (g v3) (R ⟨(I h2).2,(vo v3.1 v3.2).choose_spec.1⟩)))
  have kt:#(vj.attach.biUnion (λp=>vc.filter (λe=>g p∈P e)))<=15:=(Q1 (Z6 λ_ _=>Qc _ _)).trans (Z5 ho);rw [QI h8] at kt;have ta:2*#vj<=∑p∈vj.attach,#(vc.filter (λe=>g p∈P e)):=by
   calc 2*#vj=∑_p∈vj.attach,2:=by rw [Qi,Zm,Qj,Qn]
     _<=∑p∈vj.attach,#(vc.filter (λe=>g p∈P e)):=by
         refine QB λp _=>?_;obtain⟨_,C,w,hy,h1,h2⟩:=(vo p.1 p.2).choose_spec;have kq:pm6 p.1 C≠pm6 p.1 w:=λh=>(WT p.1 C w hy).1 (Q7 Qq h);have vi:({pm6 p.1 C,pm6 p.1 w}:Finset (Fin 6×Fin 6))⊆vc.filter (λe=>g p∈P e):=by
           intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
           · exact J ⟨J ⟨Qd _,WS _ _⟩,h1⟩
           · exact J ⟨J ⟨Qd _,WS _ _⟩,h2⟩
         exact(Q6 kq).symm▸Q1 vi
  omega
 have g5:8<=#v0:=(by have h1:=Zw (QS v0);rw [QO,QZ] at h1;dsimp only [vj] at hr;omega);have kz:∃f:Fin 6,3<=#((univ:Finset (Fin 5)).filter (λj=>WO f j∈v0)):=by
  let vh:=(univ:Finset (Fin 6×Fin 5)).filter (λfj=>WO fj.1 fj.2∈v0);have h1:#vh=2*#v0:=by
   have g4:vh=v0.biUnion (λp=>(univ:Finset (Fin 6×Fin 5)).filter (λfj=>WO fj.1 fj.2=p)):=(by ext fj;simp only [vh,Qp,Qd,Z2,Za];exact⟨λh=>⟨WO fj.1 fj.2,h,rfl⟩,λ⟨p,hp,v9⟩=>v9▸hp⟩);have g0:(v0:Set (Fin 15)).PairwiseDisjoint (λp=>(univ:Finset (Fin 6×Fin 5)).filter (λfj=>WO fj.1 fj.2=p)):=(by intro v5 _ v3 _ v6;change Disjoint _ _;rw [Qm];intro fj h1 h2;exact v6 ((I h1).2.symm.trans (I h2).2));rw [g4,QI g0];have ht:∀p∈v0,#((univ:Finset (Fin 6×Fin 5)).filter (λfj=>WO fj.1 fj.2=p))=2:=λp _=>WV p;rw [Qu rfl ht,Qi,Qj,Qn]
  have h2:#vh=∑f:Fin 6,#((univ:Finset (Fin 5)).filter (λj=>WO f j∈v0)):=by
   have g4:vh=univ.biUnion (λf:Fin 6=>((univ:Finset (Fin 5)).filter (λj=>WO f j∈v0)).image (λj=>(f,j))):=(by ext ⟨f,j⟩;simp only [vh,Qp,Qd,Z2,Za,Z4,ZW];exact⟨λh=>⟨f,j,h,rfl,rfl⟩,λ⟨f',j',h,h1,h2⟩=>h1▸h2▸h⟩);have g0:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint (λf=>((univ:Finset (Fin 5)).filter (λj=>WO f j∈v0)).image (λj=>(f,j))):=(by intro te _ td _ v6;change Disjoint _ _;rw [Qm];intro fj h1 h2;obtain⟨_,_,rfl⟩:=Q2 h1;obtain⟨_,_,v9⟩:=Q2 h2;exact v6 (Qa v9).1.symm);rw [g4,QI g0];refine Qu rfl λf _=>QJ _ (λ_ _ h=>(Qa h).2)
  by_contra gc;push Not at gc;have gz:∑f:Fin 6,#((univ:Finset (Fin 5)).filter (λj=>WO f j∈v0))<=12:=by
   calc _<=∑_f:Fin 6,2:=QB λf _=>Nat.lt_succ_iff.mp (gc f)
     _=12:=by decide
  omega
 obtain⟨f,t3⟩:=kz;obtain⟨G3,k3,vp⟩:=ZZ t3;let R2:Finset (Fin 5):=univ\G3;have hl:#R2=2:=(by rw [Qh (QS G3),QO,QZ,vp]);obtain⟨N,H,X,v4⟩:=QX hl;let h9:G3≃Fin 3:=(Fintype.equivFinOfCardEq (by simp [vp]));let c6:Fin 6->Fin 6×Fin 6:=WR (WO f N) (WO f H);have E:∀k:Fin 6,(c6 k).1.1<(c6 k).2.1:=λk=>WY f N H X k;obtain⟨vd,hh,vw⟩:=WK
  (λG F=>WC b (P (c6 G)) (P (c6 F)))
  (λ_ _ h=>WD h)
  (λ_ F _ h12 h23=>WE s l (I (Z (c6 F) (E F))).1 h12 h23)
  (λk=>by
   have gl:=J3 f N H X k;have vs:k≠WX k:=(by decide:∀x:Fin 6,x≠WX x) k;have vm:P (c6 k)≠P (c6 (WX k)):=λh=>vs (J2 f N H X k (WX k) (vb _ _ (E k) (E (WX k)) h));have hn:=(O (I (Z (c6 k) (E k))).1).2;have hm:=(O (I (Z (c6 (WX k)) (E (WX k)))).1).2;have h0:(eU (c6 k).1).1∈P (c6 k):=(K (by rw [Y _ (E k)];simp)).1;have vz:(eU (c6 k).2).1∈P (c6 k):=(K (by rw [Y _ (E k)];simp)).1;have vy:(eU (c6 (WX k)).1).1∈P (c6 (WX k)):=(K (by rw [Y _ (E (WX k))];simp)).1;have vx:(eU (c6 (WX k)).2).1∈P (c6 (WX k)):=(K (by rw [Y _ (E (WX k))];simp)).1;rcases gl with h|h|h|h
   {exact WF l hn hm vm (eU (c6 k).1).2 h0 (h▸vy)};{exact WF l hn hm vm (eU (c6 k).1).2 h0 (h▸vx)};{exact WF l hn hm vm (eU (c6 k).2).2 vz (h▸vy)}
   {exact WF l hn hm vm (eU (c6 k).2).2 vz (h▸vx)})
 have t:∀A:LU,∃j:Fin 5,∃i:Fin 3,P (pm6 (WO f j) i)=A.1:=(by intro A;obtain⟨⟨u,v⟩,huv,v9⟩:=h7 A.1 A.2;obtain⟨j,i,t2⟩:=WW f u v huv;exact⟨j,i,by rw [t2,v9]⟩);have ve:∀V T:Fin 5,∀C w:Fin 3,P (pm6 (WO f V) C)=P (pm6 (WO f T) w)->V=T/\C=w:=by
  intro V T C w v9;have hp:=vb _ _ (WS _ _) (WS _ _) v9;have gj:∀(f:Fin 6) (V T:Fin 5) (C w:Fin 3),pm6 (WO f V) C=pm6 (WO f T) w->V=T/\C=w:=(by decide);exact gj f V T C w hp
 let cU:LU->Fin 6:=λA=>
  let j:=(t A).choose
  if hj:j∈G3 then ⟨(h9 ⟨j,hj⟩).1,by have:=(h9 ⟨j,hj⟩).isLt;omega⟩
  else
   have vg:∃k:Fin 6,P (c6 k)=A.1:=by
    have va:j∈R2:=Qg ⟨Qd _,hj⟩;rw [v4,Q0,Q] at va;obtain⟨i,hi⟩:=(t A).choose_spec;rcases va with D|D
    {obtain⟨k,hk⟩:=J0 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩};{obtain⟨k,hk⟩:=J1 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩}
   ⟨3+(vd vg.choose).1,by have:=(vd vg.choose).isLt;omega⟩
 have vf:∀k:Fin 6,∀A:LU,P (c6 k)=A.1->cU A=⟨3+(vd k).1,by have:=(vd k).isLt;omega⟩:=by
  intro k A ku;set j:=(t A).choose;obtain⟨i,hi⟩:=(t A).choose_spec;have vn:j∉G3:=by
   intro kj;rcases WZ f N H X k with ⟨i',kx⟩|⟨i',kx⟩
   {have t1:=(ve j N i i' (by rw [hi,<- ku];exact Q7 P kx.symm)).1;have:N∈R2:=v4▸Qz N {H};exact(Q3 this).2 (t1▸kj)};{have t0:=(ve j H i i' (by rw [hi,<- ku];exact Q7 P kx.symm)).1;have:H∈R2:=v4▸QG (Qe H);exact(Q3 this).2 (t0▸kj)}
  dsimp only [cU];rw [QD vn];apply Fin.ext;dsimp only
  congr 1;congr 1
  have t9:=J2 f N H X _ k (vb _ _ (E _) (E k) (by
   have hs:=(by
    have va:j∈R2:=Qg ⟨Qd _,vn⟩;rw [v4,Q0,Q] at va;rcases va with D|D
    {obtain⟨k',kv⟩:=J0 f N H X i;exact⟨k',by dsimp only [c6];rw [kv,<- D,hi]⟩}
    · obtain⟨k',kv⟩:=J1 f N H X i;exact⟨k',by dsimp only [c6];rw [kv,<- D,hi]⟩:∃k',P (c6 k')=A.1).choose_spec
   exact hs.trans ku.symm))
  exact Q7 vd t9
 refine⟨cU,?_,?_⟩
 {
 intro A B v6 vq km;have hv:=Q7 Fin.val km;dsimp only [cU] at hv
 by_cases hA:(t A).choose∈G3<;>by_cases hB:(t B).choose∈G3;{rw [Qk hA,Qk hB] at hv;dsimp only at hv;have kk:(t A).choose=(t B).choose:=Q7 Subtype.val (h9.injective (Fin.ext hv));obtain⟨iA,gf⟩:=(t A).choose_spec;obtain⟨iB,ge⟩:=(t B).choose_spec;have kw:iA≠iB:=λh=>v6 (Q4 (by rw [<- gf,<- ge,kk,h]));have ky:WO f (t A).choose∈v0:=(I (k3 hA)).2;have vk:=(I ky).2 iA iB kw;rw [gf,kk,ge] at vk;rw [ZN vk] at vq;exact ZO vq};{rw [Qk hA,QD hB] at hv;dsimp only at hv;have:=(h9 ⟨(t A).choose,hA⟩).isLt;omega};{rw [QD hA,Qk hB] at hv;dsimp only at hv;have:=(h9 ⟨(t B).choose,hB⟩).isLt;omega}
 {
 rw [QD hA,QD hB] at hv;dsimp only at hv;have gh:∃k:Fin 6,P (c6 k)=A.1:=by
  have va:(t A).choose∈R2:=Qg ⟨Qd _,hA⟩;rw [v4,Q0,Q] at va;obtain⟨i,hi⟩:=(t A).choose_spec;rcases va with D|D
  {obtain⟨k,hk⟩:=J0 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩};{obtain⟨k,hk⟩:=J1 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩}
 have gg:∃k:Fin 6,P (c6 k)=B.1:=by
  have va:(t B).choose∈R2:=Qg ⟨Qd _,hB⟩;rw [v4,Q0,Q] at va;obtain⟨i,hi⟩:=(t B).choose_spec;rcases va with D|D
  {obtain⟨k,hk⟩:=J0 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩};{obtain⟨k,hk⟩:=J1 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩}
 obtain⟨kA,vu⟩:=gh;obtain⟨kB,vt⟩:=gg;have vs:kA≠kB:=λh=>v6 (Q4 (by rw [<- vu,<- vt,h]));have ke:=vf kA A vu;have t6:=vf kB B vt;have k2:vd kA=vd kB:=Fin.ext (by have:=Q7 Fin.val (ke.symm.trans (km.trans t6));dsimp only at this;omega);obtain⟨t8,t7,kr⟩:=hh kA kB vs k2;have hd:=J6 f N H kA kB X vs t8 t7;have vk:=WG (vl _ _ (E kA) (E kB) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2) kr;rw [vu,vt] at vk;rw [ZN vk] at vq;exact ZO vq}}
 {
 rcases vw with gn|gb
 {
 right;intro d;have gk:#(LU.attach.filter (λA=>cU A=⟨3+d.1,by omega⟩)) =
   #(univ.filter (λk:Fin 6=>vd k=d)):=by
  refine (card_bij (λk _=>(⟨P (c6 k),Z (c6 k) (E k)⟩:LU)) ?_ ?_ ?_).symm
  {intro k hk;refine J ⟨QH _ _,?_⟩;rw [vf k ⟨P (c6 k),Z (c6 k) (E k)⟩ rfl];exact Fin.ext (by dsimp only;rw [(I hk).2])};{intro G _ F _ v9;exact J2 f N H X G F (vb _ _ (E G) (E F) (Q7 Subtype.val v9))}
  {
 intro A hA;have ke:=(I hA).2;have k9:(t A).choose∉G3:=λhg=>by
  have:=Q7 Fin.val ke;dsimp only [cU] at this;rw [Qk hg] at this;dsimp only at this;have:=(h9 ⟨(t A).choose,hg⟩).isLt;omega
 have vg:∃k:Fin 6,P (c6 k)=A.1:=by
  have va:(t A).choose∈R2:=Qg ⟨Qd _,k9⟩;rw [v4,Q0,Q] at va;obtain⟨i,hi⟩:=(t A).choose_spec;rcases va with D|D
  {obtain⟨k,hk⟩:=J0 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩};{obtain⟨k,hk⟩:=J1 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩}
 obtain⟨k,hk⟩:=vg;have g2:=vf k A hk;have g1:vd k=d:=Fin.ext (by have:=Q7 Fin.val (g2.symm.trans ke);dsimp only at this;omega);exact⟨k,J ⟨Qd _,g1⟩,Q4 hk⟩}
 rw [gk,gn d]}
 {
 left;intro A h5;have hv:=Q7 Fin.val h5;dsimp only [cU] at hv
 by_cases hA:(t A).choose∈G3;{rw [Qk hA] at hv;dsimp only at hv;have:=(h9 ⟨(t A).choose,hA⟩).isLt;omega}
 {
 rw [QD hA] at hv;dsimp only at hv;have vg:∃k:Fin 6,P (c6 k)=A.1:=by
  have va:(t A).choose∈R2:=Qg ⟨Qd _,hA⟩;rw [v4,Q0,Q] at va;obtain⟨i,hi⟩:=(t A).choose_spec;rcases va with D|D
  {obtain⟨k,hk⟩:=J0 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩};{obtain⟨k,hk⟩:=J1 f N H X i;exact⟨k,by dsimp only [c6];rw [hk,<- D,hi]⟩}
 obtain⟨k,hk⟩:=vg;have g2:=vf k A hk;have h2:vd k=2:=Fin.ext (by have:=Q7 Fin.val (g2.symm.trans h5);dsimp only at this;omega);exact gb k h2}}}
lemma J8 {n:ℕ} {L:Finset (Finset (Fin n))} {b:Finset (Fin n)} (g:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (k:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (h:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) {p q:Fin n} (m:p∈univ\b) (l:q∈univ\b) (d:p≠q) (f:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))=3->¬(p∈a/\q∈a)) : ∃e∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),e∩(univ\b)={p,q}:=by
 obtain⟨e,o,t,s,_⟩:=WH g k m l d;have r:({p,q}:Finset (Fin n))⊆e∩(univ\b):=(by intro z u;simp only [Q0,Q] at u;rcases u with rfl|rfl<;>exact R (by tauto));have y:#(e∩(univ\b))=2:=(by have x:=(I o).2;have w:=h e o;by_contra v;exact f e o (by omega) ⟨t,s⟩);exact⟨e,o,(QC r (by rw [y,Q6 d])).symm⟩
theorem J9 {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (q:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (k:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (o:#(univ\b)=6) (g:Finset (Fin n)) (m:g∈(L.erase b).filter (λa=>2<=#(a∩(univ\b)))) (l:#(g∩(univ\b))=4) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:↑(LU.erase g)->Fin 5,∀A B:↑(LU.erase g),A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
 intro LU;let U:=univ\b;let U0:=g∩U;let U1:=U\U0;have vo:#U1=2:=(by rw [Qh Qt,o,l]);obtain⟨T,H,va,u⟩:=QX vo;have ky:T∈U:=(Q3 (u▸Qz T {H})).1;have gh:H∈U:=(Q3 (u▸QG (Qe H))).1;have kn:T∉U0:=(Q3 (u▸Qz T {H})).2;have t0:H∉U0:=(Q3 (u▸QG (Qe H))).2;obtain⟨r,v,hk,km,_⟩:=WH d k ky gh va;have v0:r≠g:=λh=>kn (R ⟨h▸hk,ky⟩);have vs:#(r∩U0)<=1:=(Q1 (λz hz=>R ⟨(K hz).1,(K (K hz).2).1⟩)).trans
   (d r (O (I v).1).2 g (O (I m).1).2 v0)
 have D:∀e∈LU,e≠g->e≠r->#(e∩U)=2/\#(e∩U0)=1/\#(e∩U1)=1:=by
  intro e he t6 g4;have tk:#(e∩U0)<=1:=(Q1 (λz hz=>R ⟨(K hz).1,(K (K hz).2).1⟩)).trans
    (d e (O (I he).1).2 g (O (I m).1).2 t6)
  have tj:#(e∩U1)<=1:=by
   have Z:e∩U1⊆e∩r:=λz hz=>by
    have vk:=(K hz).2;rw [u,Q0,Q] at vk;exact R ⟨(K hz).1,by rcases vk with rfl|rfl<;>assumption⟩
   exact(Q1 Z).trans (d e (O (I he).1).2 r (O (I v).1).2 g4)
  have vd:e∩U=(e∩U0)∪(e∩U1):=(by ext z;simp only [U0,U1,QV,QT,Zj];tauto);have vm:Disjoint (e∩U0) (e∩U1):=QA λz h1 h2=>(Q3 (K h2).2).2 (K h1).2;have t1:#(e∩U)=#(e∩U0)+#(e∩U1):=(by rw [vd,QN vm]);have h2:2<=#(e∩U):=(I he).2;exact⟨by omega,by omega,by omega⟩
 have k6:=PM.Wn L b q d k;dsimp only at k6;rw [o] at k6;change ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=6*(6 - 1) at k6;rcases Nat.le_one_iff_eq_zero_or_eq_one.mp vs with h0|h1
 {
 have kh:#(r∩U)=2:=by
  have vd:r∩U=(r∩U0)∪(r∩U1):=(by ext z;simp only [U0,U1,QV,QT,Zj];tauto);have vm:Disjoint (r∩U0) (r∩U1):=QA λz h1 h2=>(Q3 (K h2).2).2 (K h1).2;have hc:#(r∩U)=#(r∩U0)+#(r∩U1):=(by rw [vd,QN vm]);have k2:#(r∩U1)<=2:=(Q1 Qt).trans (Z5 vo);have tl:2<=#(r∩U):=(I v).2;omega
 let t:=(LU.erase g).erase r;have S:#t=8:=by
  have h1:=Zt LU (λa=>#(a∩U)*(#(a∩U) - 1)) m;have P:r∈LU.erase g:=Qf ⟨v0,v⟩;have h2:=Zt (LU.erase g) (λa=>#(a∩U)*(#(a∩U) - 1)) P;have ht:∀a∈t,#(a∩U)*(#(a∩U) - 1)=2:=λa ha=>by
   rw [(D a (Q5 (Q5 ha)) (O (Q5 ha)).1 (O ha).1).1]
  rw [Qu rfl ht,Qi,Qj,Qn] at h2;rw [l] at h1;rw [kh] at h2;dsimp only [t] at h2 ⊢;omega
 have vt:#(LU.erase g)=9:=(by have P:r∈LU.erase g:=Qf ⟨v0,v⟩;have:=W0 P;dsimp only [t] at S;omega);let A:=t.filter (λe=>T∈e);let B:=t.filter (λe=>H∈e);have E:Disjoint A B:=QA λe h1 h2=>by
  have V:=Q5 (Q5 (I h1).1);have kv:=(O (I h1).1).1;have Z:({T,H}:Finset (Fin n))⊆e∩r:=by
   intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨(I h1).2,hk⟩};{exact R ⟨(I h2).2,km⟩}
  have h2:=(Q6 va).symm▸Q1 Z;have t7:=d e (O (I V).1).2 r (O (I v).1).2 kv;omega
 have v7:∀y∈U1,#(t.filter (λe=>y∈e))=4:=by
  intro y hy;have vl:y∈U:=(Q3 hy).1;have v4:y∉U0:=(Q3 hy).2;have t4:y∈r:=(by rw [u,Q0,Q] at hy;rcases hy with rfl|rfl<;>assumption);have ki:#(t.filter (λe=>y∈e))=#U0:=by
   refine (card_bij (λx _=>(WH d k (K ‹_›).2 vl (λh=>v4 (h▸‹_›))).choose) ?_ ?_ ?_).symm
   {
 intro x hx;have v5:x≠y:=λh=>v4 (h▸hx);set e:=(WH d k (K hx).2 vl v5).choose;obtain⟨V,kr,h5,_⟩:=(WH d k (K hx).2 vl v5).choose_spec;have vz:e≠g:=λh=>v4 (R ⟨h▸h5,vl⟩);have hi:e≠r:=λh=>by
  have:x∈r∩U0:=R ⟨h▸kr,hx⟩;rw [ZC h0] at this;exact Ql _ this
 exact J ⟨Qf ⟨hi,Qf ⟨vz,V⟩⟩,h5⟩}
   {
 intro vw h9 vv k4 g7;have k5:vw≠y:=λh=>v4 (h▸h9);have gi:vv≠y:=λh=>v4 (h▸k4);set g1:=(WH d k (K h9).2 vl k5).choose;obtain⟨g8,gm,_,_⟩:=(WH d k (K h9).2 vl k5).choose_spec;obtain⟨_,gk,_,_⟩:=(WH d k (K k4).2 vl gi).choose_spec;have vz:g1≠g:=λh=>v4 (R ⟨h▸(WH d k (K h9).2 vl k5).choose_spec.2.2.1,vl⟩);have gr:=d g1 (O (I g8).1).2 g (O (I m).1).2 vz;exact Zp.mp gr vw (R ⟨gm,(K h9).1⟩)
  vv (R ⟨g7.symm▸gk,(K k4).1⟩)}
   {
 intro e he;obtain⟨v9,h5⟩:=I he;have V:=Q5 (Q5 v9);have vz:=(O (Q5 v9)).1;have hi:=(O v9).1;obtain⟨x,hx⟩:=Qr (D e V vz hi).2.1;have vq:=K (hx▸Qe x);have v5:x≠y:=λh=>v4 (h▸vq.2);refine⟨x,vq.2,?_⟩;exact(WH d k (K vq.2).2 vl v5).choose_spec.2.2.2
  e (O (I V).1).2 vq.1 h5 |>.symm}
  rw [ki];exact l
 have gv:#A=4:=v7 T (u▸Qz T {H});have gu:#B=4:=v7 H (u▸QG (Qe H));have h3:∀(X Y:Finset (Finset (Fin n))) (yY:Fin n),yY∈U1->X⊆t->Y⊆t->#Y=4->(∀f∈Y,yY∈f)->(∀e∈X,yY∉e)->∀e∈X,2<=#(Y.filter (Disjoint e)):=by
  intro X Y yY g3 te kj tm vh gc e gs;have v9:=te gs;have V:=Q5 (Q5 v9);have hq:=D e V (O (Q5 v9)).1 (O v9).1;obtain⟨G,gn⟩:=Qr hq.2.1;have W:=K (gn▸Qe G);have ga:#(Y.filter (λf=>G∈f))<=1:=Zp.mpr λv1 h1 f₂ h2=>by
   by_contra v6;have v5:G≠yY:=λh=>(Q3 g3).2 (h▸W.2);have Z:({G,yY}:Finset (Fin n))⊆v1∩f₂:=by
    intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
    {exact R ⟨(I h1).2,(I h2).2⟩};{exact R ⟨vh v1 (I h1).1,vh f₂ (I h2).1⟩}
   have g0:=(Q6 v5).symm▸Q1 Z;have kf:=(O (I (Q5 (Q5 (kj (I h1).1)))).1).2;have kd:=(O (I (Q5 (Q5 (kj (I h2).1)))).1).2;have:=d v1 kf f₂ kd v6;omega
  have gb:#(Y.filter (λf=>WC b e f))<=1:=Zp.mpr λv1 h1 f₂ h2=>by
   by_contra v6;have kf:=(O (I (Q5 (Q5 (kj (I h1).1)))).1).2;have kd:=(O (I (Q5 (Q5 (kj (I h2).1)))).1).2;have k2:=WE q d (I V).1 (WD (I h1).2) (I h2).2;exact WF d kf kd v6 (Q3 g3).1 (vh v1 (I h1).1) (vh f₂ (I h2).1) k2
  have kw:Y⊆Y.filter (Disjoint e)∪Y.filter (λf=>G∈f)∪Y.filter (λf=>WC b e f):=by
   intro f kb
   by_cases hd:Disjoint e f;{exact QU _ (QU _ (J ⟨kb,hd⟩))}
   {
 by_cases hx:G∈f;{exact QU _ (Z3 _ (J ⟨kb,hx⟩))}
 {
 refine Z3 _ (J ⟨kb,?_⟩);by_contra g5;apply hd;refine WG ?_ g5;rw [Qm];intro z vk k3;have t3:=(K vk).2
 by_cases hw:z∈U0;{have:z=G:=Qx (gn▸R ⟨(K vk).1,hw⟩);exact hx (this▸(K k3).1)}
 {
 have hj:z∈U1:=Qg ⟨t3,hw⟩;have hg:=kj kb;have v3:=Q5 (Q5 hg);have t9:=(D f v3 (O (Q5 hg)).1 (O hg).1).2.2;have t2:z=yY:=Zp.mp (Z5 t9) z (R ⟨(K k3).1,hj⟩)
  yY (R ⟨vh f kb,g3⟩)
 exact gc e gs (t2▸(K vk).1)}}}
  have:=(Q1 kw).trans ((Zk _ _).trans (Nat.add_le_add_right (Zk _ _) _));omega
 obtain⟨M,tg,gd,gt⟩:=Wz A B Disjoint gv gu
  (λe he=>by
   convert h3 A B H (u▸QG (Qe H))
    (Qc _ _) (Qc _ _) gu
    (λf hf=>(I hf).2)
    (λe' he' hy2e=>Q8 E he' (J ⟨(I he').1,hy2e⟩)) e he)
  (λf hf=>by
   have h:=h3 B A T (u▸Qz T {H})
    (Qc _ _) (Qc _ _) gv
    (λe he=>(I he).2)
    (λf' hf' hy1f=>Q8 E (J ⟨(I hf').1,hy1f⟩) hf') f hf
   convert h using 1;apply Q7 card;ext e;simp only [Qp]
   exact⟨λ⟨he,hd⟩=>⟨he,hd.symm⟩,λ⟨he,hd⟩=>⟨he,hd.symm⟩⟩)
 have v8:∀p∈M,p.1∈A/\p.2∈B/\Disjoint p.1 p.2:=λp hp=>by
  have h:=gd hp;simp only [Qp,ZD] at h;exact⟨h.1.1,h.1.2,h.2⟩
 let eM:Fin 4≃M:=(Fintype.equivFinOfCardEq (by rw [Z8];exact tg)).symm;let C:Fin 4->Finset (Finset (Fin n)):=λi=>{(eM i).1.1,(eM i).1.2};refine Ww (LU.erase g) C ?_ ?_ ?_ ?_
 {
 intro i z hz;simp only [C,Q0,Q] at hz;have hp:=v8 (eM i).1 (eM i).2;rcases hz with rfl|rfl
 {exact Q5 (I hp.1).1}
 {exact Q5 (I hp.2.1).1}}
 {
 intro i j k0;rw [Qm];intro z z1 z2;simp only [C,Q0,Q] at z1 z2;have k9:(eM i).1≠(eM j).1:=λh=>k0 (eM.injective (Q4 h));have hm:=gt (eM i).1 (eM i).2 (eM j).1 (eM j).2 k9;have k8:=v8 (eM i).1 (eM i).2;have k7:=v8 (eM j).1 (eM j).2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
 {exact hm.1 h};{exact Q8 E k8.1 (h▸k7.2.1)};{exact Q8 E (h▸k7.1) k8.2.1}
 {exact hm.2 h}}
 {
 intro i x hx y hy v5;simp only [C,Q0,Q] at hx hy;have hd:=(v8 (eM i).1 (eM i).2).2.2;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl
 {exact(v5 rfl).elim};{exact hd};{exact hd.symm}
 {exact(v5 rfl).elim}}
 {
 have t5:((univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint C:=λi _ j _ k0=>by
  change Disjoint _ _;rw [Qm];intro z z1 z2;simp only [C,Q0,Q] at z1 z2;have k9:(eM i).1≠(eM j).1:=λh=>k0 (eM.injective (Q4 h));have hm:=gt (eM i).1 (eM i).2 (eM j).1 (eM j).2 k9;have k8:=v8 (eM i).1 (eM i).2;have k7:=v8 (eM j).1 (eM j).2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
  {exact hm.1 h};{exact Q8 E k8.1 (h▸k7.2.1)};{exact Q8 E (h▸k7.1) k8.2.1};{exact hm.2 h}
 have vg:univ.biUnion C⊆LU.erase g:=Z6 λi _ z hz=>by
  simp only [C,Q0,Q] at hz;have hp:=v8 (eM i).1 (eM i).2;rcases hz with rfl|rfl
  {exact Q5 (I hp.1).1};{exact Q5 (I hp.2.1).1}
 have k1:#(univ.biUnion C)=8:=by
  rw [QI t5];have ht:∀i∈(univ:Finset (Fin 4)),#(C i)=2:=λi _=>by
   have hp:=v8 (eM i).1 (eM i).2;exact Q6 (λh=>Q8 E hp.1 (h▸hp.2.1))
  rw [Qu rfl ht];simp
 rw [Qh vg,vt,k1]}}
 {
 have kg:#(r∩U)=3:=by
  have vd:r∩U=(r∩U0)∪(r∩U1):=(by ext z;simp only [U0,U1,QV,QT,Zj];tauto);have vm:Disjoint (r∩U0) (r∩U1):=QA λz h1 h2=>(Q3 (K h2).2).2 (K h1).2;have k2:r∩U1={T,H}:=(by ext z;rw [u];simp only [QV,Q0,Q];exact⟨λh=>h.2,λh=>⟨by rcases h with rfl|rfl<;>assumption,h⟩⟩);rw [vd,QN vm,h1,k2,Q6 va]
 let t:=(LU.erase g).erase r;have S:#t=6:=by
  have h1:=Zt LU (λa=>#(a∩U)*(#(a∩U) - 1)) m;have P:r∈LU.erase g:=Qf ⟨v0,v⟩;have h2:=Zt (LU.erase g) (λa=>#(a∩U)*(#(a∩U) - 1)) P;have ht:∀a∈t,#(a∩U)*(#(a∩U) - 1)=2:=λa ha=>by
   rw [(D a (Q5 (Q5 ha)) (O (Q5 ha)).1 (O ha).1).1]
  rw [Qu rfl ht,Qi,Qj,Qn] at h2;rw [l] at h1;rw [kg] at h2;dsimp only [t] at h2 ⊢;omega
 have vt:#(LU.erase g)=7:=(by have P:r∈LU.erase g:=Qf ⟨v0,v⟩;have:=W0 P;dsimp only [t] at S;omega);obtain⟨G,hn⟩:=Qr h1;have W:=K (hn▸Qe G);have vj:∀y∈U1,y∈r:=λy hy=>by
  rw [u,Q0,Q] at hy;rcases hy with rfl|rfl<;>assumption
 have vf:∀e∈t,1<=#(t.filter (λf=>e≠f/\Disjoint e f))/\#(t.filter (λf=>e≠f/\Disjoint e f))<=2:=by
  intro e v9;have V:=Q5 (Q5 v9);have hq:=D e V (O (Q5 v9)).1 (O v9).1;obtain⟨xe,kr⟩:=Qr hq.2.1;obtain⟨ye,h5⟩:=Qr hq.2.2;have N:=K (kr▸Qe xe);have w:=K (h5▸Qe ye);have kl:ye∈r:=vj ye w.2;have kq:xe≠G:=λh=>by
   have Z:({G,ye}:Finset (Fin n))⊆e∩r:=by
    intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
    {exact R ⟨h▸N.1,W.1⟩};{exact R ⟨w.1,kl⟩}
   have vr:G≠ye:=λh'=>(Q3 w.2).2 (h'▸W.2);have g0:=(Q6 vr).symm▸Q1 Z;have:=d e (O (I V).1).2 r (O (I v).1).2 (O v9).1;omega
  let y':Fin n:=if ye=T then H else T;have s:y'∈U1:=(by dsimp only [y'];split_ifs<;>(rw [u];simp));have ko:y'≠ye:=by
   have:=w.2;rw [u,Q0,Q] at this;dsimp only [y'];rcases this with rfl|rfl
   {rw [QK rfl];exact va.symm};{rw [QE va.symm];exact va}
  have vb:∀y∈U1,y≠ye->y=y':=λy hy v6=>by
   have h2:=w.2;rw [u,Q0,Q] at hy h2;dsimp only [y'];rcases h2 with vu|vu
   {
 rw [QK vu];rcases hy with rfl|rfl
 {exact(v6 vu.symm).elim}
 {rfl}}
   {
 rw [QE (by rw [vu];exact va.symm)];rcases hy with rfl|rfl
 {rfl}
 {exact(v6 vu.symm).elim}}
  have vi:#(t.filter (λf=>Disjoint (e∩U) (f∩U)))=2:=by
   let X:=(U0.erase G).erase xe;have tf:#X=2:=(by rw [Q9 (Qf ⟨kq,N.2⟩),Q9 W.2,l]);have ki:#(t.filter (λf=>Disjoint (e∩U) (f∩U)))=#X:=by
    refine (card_bij (λx hx=>(WH d k (K (Q5 (Q5 hx))).2 (Q3 s).1 (λh=>(Q3 s).2 (h▸Q5 (Q5 hx)))).choose) ?_ ?_ ?_).symm
    {
 intro x hx;have vx:x∈U0:=Q5 (Q5 hx);have ks:x≠xe:=(O hx).1;have kt:x≠G:=(O (O hx).2).1;have kz:x≠y':=λh=>(Q3 s).2 (h▸vx);set f:=(WH d k (K vx).2 (Q3 s).1 kz).choose;obtain⟨v3,kp,hl,_⟩:=(WH d k (K vx).2 (Q3 s).1 kz).choose_spec;have vn:f≠g:=λh=>(Q3 s).2 (R ⟨h▸hl,(Q3 s).1⟩);have ve:f≠r:=λh=>kt (Qx (hn▸R ⟨h▸kp,vx⟩));have ho:Disjoint (e∩U) (f∩U):=by
  have ka:=D f v3 vn ve;rw [Qm];intro z vk k3
  by_cases hw:z∈U0;{have z1:z=xe:=Qx (kr▸R ⟨(K vk).1,hw⟩);have z2:z=x:=Zp.mp (Z5 ka.2.1) z (R ⟨(K k3).1,hw⟩) x (R ⟨kp,vx⟩);exact ks (z2.symm.trans z1)};{have hj:z∈U1:=Qg ⟨(K vk).2,hw⟩;have z1:z=ye:=Qx (h5▸R ⟨(K vk).1,hj⟩);have z2:z=y':=Zp.mp (Z5 ka.2.2) z (R ⟨(K k3).1,hj⟩) y' (R ⟨hl,s⟩);exact ko (z2.symm.trans z1)}
 exact J ⟨Qf ⟨ve,Qf ⟨vn,v3⟩⟩,ho⟩}
    {
 intro vw h9 vv k4 g7;have vc:vw∈U0:=Q5 (Q5 h9);have h8:vv∈U0:=Q5 (Q5 k4);set v1:=(WH d k (K vc).2 (Q3 s).1 (λh=>(Q3 s).2 (h▸vc))).choose;obtain⟨hh,gl,hl,_⟩:=(WH d k (K vc).2 (Q3 s).1 (λh=>(Q3 s).2 (h▸vc))).choose_spec;obtain⟨_,gj,_,_⟩:=(WH d k (K h8).2 (Q3 s).1 (λh=>(Q3 s).2 (h▸h8))).choose_spec;have vn:v1≠g:=λh=>(Q3 s).2 (R ⟨h▸hl,(Q3 s).1⟩);exact Zp.mp (d v1 (O (I hh).1).2 g (O (I m).1).2 vn)
  vw (R ⟨gl,(K vc).1⟩) vv (R ⟨g7.symm▸gj,(K h8).1⟩)}
    {
 intro f hf;obtain⟨hg,ho⟩:=I hf;have v3:=Q5 (Q5 hg);have vn:=(O (Q5 hg)).1;have ve:=(O hg).1;have ka:=D f v3 vn ve;obtain⟨xf,kp⟩:=Qr ka.2.1;obtain⟨yf,g2⟩:=Qr ka.2.2;have v2:=K (kp▸Qe xf);have F:=K (g2▸Qe yf);have kk:yf∈r:=vj yf F.2;have vp:yf=y':=vb yf F.2 (λh=>Q8 ho (R ⟨w.1,(Q3 w.2).1⟩) (R ⟨h▸F.1,(Q3 w.2).1⟩));have h6:xf≠xe:=λh=>Q8 ho
  (R ⟨N.1,(K N.2).2⟩)
  (R ⟨h▸v2.1,(K N.2).2⟩)
 have h7:xf≠G:=λh=>by
  have Z:({G,yf}:Finset (Fin n))⊆f∩r:=by
   intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨h▸v2.1,W.1⟩};{exact R ⟨F.1,kk⟩}
  have vr:G≠yf:=λh'=>(Q3 F.2).2 (h'▸W.2);have g0:=(Q6 vr).symm▸Q1 Z;have:=d f (O (I v3).1).2 r (O (I v).1).2 ve;omega
 refine⟨xf,Qf ⟨h6,Qf ⟨h7,v2.2⟩⟩,?_⟩;exact((WH d k (K v2.2).2 (Q3 s).1 (λh=>(Q3 s).2 (h▸v2.2))).choose_spec.2.2.2 f (O (I v3).1).2 v2.1 (vp▸F.1)).symm}
   rw [ki,tf]
  have Z:t.filter (λf=>e≠f/\Disjoint e f)⊆t.filter (λf=>Disjoint (e∩U) (f∩U)):=λf hf=>J ⟨(I hf).1,QA λz h1 h2=>Q8 (I hf).2.2 (K h1).1 (K h2).1⟩;have t8:#(t.filter (λf=>e≠f/\Disjoint e f))<=2:=(Q1 Z).trans (Z5 vi);have g9:#(t.filter (λf=>Disjoint (e∩U) (f∩U))\t.filter (λf=>e≠f/\Disjoint e f))<=1:=by
   refine Zp.mpr λv1 h1 f₂ h2=>?_;obtain⟨gf,ti⟩:=Q3 h1;obtain⟨ge,th⟩:=Q3 h2;have ke:=(I gf).1;have kc:=(I ge).1;have hh:=Q5 (Q5 ke);have g6:=Q5 (Q5 kc);have vy:∀f∈t,Disjoint (e∩U) (f∩U)->y'∈f:=λf hf vm=>by
    have v3:=Q5 (Q5 hf);obtain⟨yf,g2⟩:=Qr (D f v3 (O (Q5 hf)).1 (O hf).1).2.2;have F:=K (g2▸Qe yf);have vp:=vb yf F.2 (λh=>Q8 vm (R ⟨w.1,(Q3 w.2).1⟩) (R ⟨h▸F.1,(Q3 w.2).1⟩));exact vp▸F.1
   have gp:∀f∈t,Disjoint (e∩U) (f∩U)->f∉t.filter (λx=>e≠x/\Disjoint e x)->WC b e f:=by
    intro f hf vm gq;by_contra g5;have v6:e≠f:=λh=>by
     have:=Q8 vm (R ⟨N.1,(K N.2).2⟩)
      (R ⟨h▸N.1,(K N.2).2⟩);exact this
    exact gq (J ⟨hf,v6,WG vm g5⟩)
   have k2:=WE q d (I V).1
    (WD (gp v1 ke (I gf).2 ti))
    (gp f₂ kc (I ge).2 th)
   by_contra v6;exact WF d (O (I hh).1).2
    (O (I g6).1).2 v6 (Q3 s).1
    (vy v1 ke (I gf).2) (vy f₂ kc (I ge).2) k2
  have ku:=Zw Z;rw [vi] at ku;exact⟨by omega,t8⟩
 obtain⟨hv,td,hs,tb,hu,tc,hr,ta,gg,vu,gz,gy,gx,gw⟩:=Wx t (λx y=>x≠y/\Disjoint x y) S
   (λ_ _ ⟨v6,hd⟩=>⟨v6.symm,hd.symm⟩) (λ_ ⟨v6,_⟩=>v6 rfl)
   (λe he=>by convert (vf e he).1) (λe he=>by convert (vf e he).2)
 let C:Fin 2->Finset (Finset (Fin n)):=λi=>if i.1=0 then {hv,hs} else {hu,hr};refine Ww (LU.erase g) C ?_ ?_ ?_ ?_
 {
 intro i z hz;dsimp only [C] at hz;split_ifs at hz<;>simp only [Q0,Q] at hz
 {rcases hz with rfl|rfl<;>exact Q5 (by assumption)}
 {rcases hz with rfl|rfl<;>exact Q5 (by assumption)}}
 {
 intro i j k0
 fin_cases i<;>fin_cases j
 {exact(k0 rfl).elim};{dsimp only [C];simp only [↓reduceIte,ZM];rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>tauto};{dsimp only [C];simp only [↓reduceIte,ZM];rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>tauto}
 {exact(k0 rfl).elim}}
 {
 intro i x hx y hy v5
 fin_cases i<;>dsimp only [C] at hx hy<;>simp only [↓reduceIte,ZM,Q0,Q] at hx hy
 {
 rcases hx with rfl|rfl<;>rcases hy with rfl|rfl;{exact(v5 rfl).elim};{exact gg.2};{exact gg.2.symm}
 {exact(v5 rfl).elim}}
 {
 rcases hx with rfl|rfl<;>rcases hy with rfl|rfl;{exact(v5 rfl).elim};{exact vu.2};{exact vu.2.symm}
 {exact(v5 rfl).elim}}}
 {
 have kx:univ.biUnion C={hv,hs,hu,hr}:=by
  ext z;simp only [Za,Qd,Z2,Fin.exists_fin_two,C,Fin.val_zero,Fin.val_one,↓reduceIte,ZM,Q0,Q];tauto
 have vg:({hv,hs,hu,hr}:Finset (Finset (Fin n)))⊆LU.erase g:=λz hz=>by
  simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl|rfl<;>exact Q5 (by assumption)
 have h4:#({hv,hs,hu,hr}:Finset (Finset (Fin n)))=4:=(by rw [QQ (by simp [gg.1,gz,gy]),QQ (by simp [gx,gw]),Q6 vu.1]);rw [kx,Qh vg,vt,h4]}}
theorem Ja {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (s:b∈L) (g:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (r:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (m:#(univ\b)=6) (o:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (l:#(((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3))=3) (k:#((L.erase b).filter (λa=>2<=#(a∩(univ\b))))=9) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,∀A B:LU,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B:=by
 intro LU;let U:=univ\b;let L3:=LU.filter (λa=>#(a∩U)=3);change #L3=3 at l;change #LU=9 at k;obtain⟨E,D,v,ks,kr,kq,vw⟩:=card_eq_three.mp l;have V:E∈L3:=vw▸by simp
 have T:D∈L3:=vw▸by simp
 have S:v∈L3:=vw▸by simp
 have u:∀A∈L3,A∈LU/\#(A∩U)=3:=λA hA=>I hA;have vx:∀X∈L3,∀Y∈L3,X≠Y->#((X∩U)∩(Y∩U))=1:=by
  intro X hX Y hY ka;have g4:=(u X hX).2;have g3:=(u Y hY).2;have gb:#((X∩U)∩(Y∩U))<=1:=(Q1 (λz hz=>R ⟨(K (K hz).1).1,(K (K hz).2).1⟩)).trans
    (g X (O (I (u X hX).1).1).2 Y (O (I (u Y hY).1).1).2 ka)
  have ke:0<#((X∩U)∩(Y∩U)):=by
   by_contra h0;have k0:Disjoint (X∩U) (Y∩U):=ZH (ZC (by omega));have ky:(X∩U)∪(Y∩U)=U:=QC
    (QY Qt Qt)
    (by rw [QN k0,g4,g3,m])
   have kx:∃Z∈L3,Z≠X/\Z≠Y:=by
    have kn:0<#((L3.erase X).erase Y):=(by rw [Q9 (Qf ⟨ka.symm,hY⟩),Q9 hX,l];decide);obtain⟨Z,hZ⟩:=Qb kn;exact⟨Z,Q5 (Q5 hZ),(O (O hZ).2).1,(O hZ).1⟩
   obtain⟨Z,hZ,g2,g1⟩:=kx;have k9:Z∩U⊆(Z∩X)∪(Z∩Y):=λz hz=>by
    have hd:=(K hz).2;rw [<- ky,QT] at hd;rcases hd with h|h
    {exact QU _ (R ⟨(K hz).1,(K h).1⟩)};{exact Z3 _ (R ⟨(K hz).1,(K h).1⟩)}
   have h1:=g Z (O (I (u Z hZ).1).1).2 X (O (I (u X hX).1).1).2 g2;have h2:=g Z (O (I (u Z hZ).1).1).2 Y (O (I (u Y hY).1).1).2 g1;have h3:=(Q1 k9).trans (Zk _ _);have gd:=(u Z hZ).2;omega
  omega
 obtain⟨v7,kh⟩:=Qr (vx E V D T ks);obtain⟨v5,ki⟩:=Qr (vx E V v S kr);obtain⟨v3,kj⟩:=Qr (vx D T v S kq);have v6:=K (kh▸Qe v7);have v2:=K (ki▸Qe v5);have N:=K (kj▸Qe v3);have v1:∀z∈U,¬(z∈E/\z∈D/\z∈v):=by
  rintro z hd ⟨h0,h1,h2⟩;have k0:∀X Y:Finset (Fin n),X∈L3->Y∈L3->X≠Y->z∈X->z∈Y->Disjoint ((X∩U).erase z) ((Y∩U).erase z):=λX Y hX hY ka hzX hzY=>QA λt ht1 ht2=>by
    have kz:t≠z:=(O ht1).1;have hv:({t,z}:Finset (Fin n))⊆X∩Y:=by
     intro q hq;simp only [Q0,Q] at hq;rcases hq with rfl|rfl
     {exact R ⟨(K (O ht1).2).1,(K (O ht2).2).1⟩};{exact R ⟨hzX,hzY⟩}
    have gc:=(Q6 kz).symm▸Q1 hv;have:=g X (O (I (u X hX).1).1).2 Y (O (I (u Y hY).1).1).2 ka;omega
  let S0:=(E∩U).erase z;let S1:=(D∩U).erase z;let S2:=(v∩U).erase z;have hv:insert z (S0∪S1∪S2)⊆U:=Zg hd
   (QY (QY ((Z7 _ _).trans Qt) ((Z7 _ _).trans Qt)) ((Z7 _ _).trans Qt))
  have kg:z∉S0∪S1∪S2:=(by simp [S0,S1,S2]);have hc:=Q1 hv;rw [QQ kg,QN (disjoint_union_left.mpr ⟨k0 E v V S kr h0 h2,k0 D v T S kq h1 h2⟩),QN (k0 E D V T ks h0 h1),Q9 (R ⟨h0,hd⟩),Q9 (R ⟨h1,hd⟩),Q9 (R ⟨h2,hd⟩),(u E V).2,(u D T).2,(u v S).2,m] at hc;omega
 have kv:v3≠v5:=λh=>v1 v3 (K N.1).2 ⟨(K (h▸v2.1)).1,(K N.1).1,(K N.2).1⟩;have ku:v3≠v7:=λh=>v1 v3 (K N.1).2 ⟨(K (h▸v6.1)).1,(K N.1).1,(K N.2).1⟩;have kt:v5≠v7:=λh=>v1 v5 (K v2.1).2 ⟨(K v2.1).1,(K (h▸v6.2)).1,(K v2.2).1⟩;have km:#(((E∩U).erase v5).erase v7)=1:=(by rw [Q9 (Qf ⟨kt.symm,v6.1⟩),Q9 v2.1,(u E V).2]);have kl:#(((D∩U).erase v3).erase v7)=1:=(by rw [Q9 (Qf ⟨ku.symm,v6.2⟩),Q9 N.1,(u D T).2]);have kk:#(((v∩U).erase v3).erase v5)=1:=(by rw [Q9 (Qf ⟨kv.symm,v2.2⟩),Q9 N.2,(u v S).2]);obtain⟨M,k7⟩:=Qr km;obtain⟨H,k6⟩:=Qr kl;obtain⟨G,k5⟩:=Qr kk;have va:M∈((E∩U).erase v5).erase v7:=k7▸Qe M;have vi:H∈((D∩U).erase v3).erase v7:=k6▸Qe H;have vp:G∈((v∩U).erase v3).erase v5:=k5▸Qe G;have vb:M∈E∩U:=Q5 (Q5 va);have v4:H∈D∩U:=Q5 (Q5 vi);have v0:G∈v∩U:=Q5 (Q5 vp);have v8:M∉D:=λh=>(O va).1 (Qx (kh▸R ⟨vb,R ⟨h,(K vb).2⟩⟩));have v9:M∉v:=λh=>(O (O va).2).1 (Qx (ki▸R ⟨vb,R ⟨h,(K vb).2⟩⟩));have vs:H∉E:=λh=>(O vi).1 (Qx (kh▸R ⟨R ⟨h,(K v4).2⟩,v4⟩))
 have vm:H∉v:=λh=>(O (O vi).2).1 (Qx (kj▸R ⟨v4,R ⟨h,(K v4).2⟩⟩));have vv:G∉E:=λh=>(O vp).1 (Qx (ki▸R ⟨R ⟨h,(K v0).2⟩,v0⟩));have h7:G∉D:=λh=>(O (O vp).2).1 (Qx (kj▸R ⟨R ⟨h,(K v0).2⟩,v0⟩));have k4:v3∉E:=λh=>v1 v3 (K N.1).2 ⟨h,(K N.1).1,(K N.2).1⟩;have k3:v5∉D:=λh=>v1 v5 (K v2.1).2 ⟨(K v2.1).1,h,(K v2.2).1⟩;have k2:v7∉v:=λh=>v1 v7 (K v6.1).2 ⟨(K v6.1).1,(K v6.2).1,h⟩;have h6:∀p q:Fin n,p∈U->q∈U->p≠q->¬(p∈E/\q∈E)->¬(p∈D/\q∈D)->¬(p∈v/\q∈v)->∃e∈LU,e∩U={p,q}:=λp q hp hq hpq hn0 hn1 hn2=>J8 g r o hp hq hpq λa ha ha3=>by
   have kf:a∈L3:=J ⟨ha,ha3⟩;rw [vw,Q0,Q0,Q] at kf;rcases kf with rfl|rfl|rfl<;>assumption
 have vn:M≠v3:=λh=>v8 (h.symm▸(K N.1).1);have vr:H≠v5:=λh=>vs (h.symm▸(K v2.1).1);have vu:G≠v7:=λh=>vv (h.symm▸(K v6.1).1);have h5:M≠H:=λh=>v8 (h▸(K v4).1);have vt:M≠G:=λh=>v9 (h▸(K v0).1);have vo:H≠G:=λh=>vm (h▸(K v0).1);obtain⟨e0,hl,vh⟩:=h6 H G (K v4).2 (K v0).2 vo (λh=>vs h.1) (λh=>h7 h.2) (λh=>vm h.1);obtain⟨f0,hi,ve⟩:=h6 M v3 (K vb).2 (K N.1).2 vn (λh=>k4 h.2) (λh=>v8 h.1) (λh=>v9 h.1);obtain⟨e1,hk,vg⟩:=h6 M G (K vb).2 (K v0).2 vt (λh=>vv h.2) (λh=>v8 h.1) (λh=>v9 h.1);obtain⟨f1,hh,vd⟩:=h6 H v5 (K v4).2 (K v2.1).2 vr (λh=>vs h.1) (λh=>k3 h.2) (λh=>vm h.1);obtain⟨e2,hj,vf⟩:=h6 M H (K vb).2 (K v4).2 h5 (λh=>vs h.2) (λh=>v8 h.1) (λh=>v9 h.1);obtain⟨f2,hg,vc⟩:=h6 G v7 (K v0).2 (K v6.1).2 vu (λh=>vv h.1) (λh=>h7 h.1) (λh=>k2 h.2)
 have kp:∀A e f:Finset (Fin n),A∈LU->e∈LU->f∈LU->#(A∩U)=3->#(e∩U)=2->#(f∩U)=2->Disjoint (A∩U) (e∩U)->Disjoint (e∩U) (f∩U)->(∃w∈U,w∈A/\w∈f)->∃P:Finset (Finset (Fin n)),P⊆{A,e,f}/\#P=2/\∀x∈P,∀y∈P,x≠y->Disjoint x y:=by
  intro A e f hA he hf hA3 he2 hf2 hdAe hdef ⟨w,hwU,hwA,hwf⟩;have kb:A≠f:=λh=>by rw [h] at hA3;omega
  have kw:¬WC b A f:=WF g (O (I hA).1).2
   (O (I hf).1).2 kb hwU hwA hwf
  rcases WI (WE s g (I he).1) kw with h1|h2
  {
 have kc:A≠e:=λh=>by rw [h] at hA3;omega
 have vq:=WG hdAe h1;refine⟨{A,e},by simp,Q6 kc,λx hx y hy hxy=>?_⟩;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(hxy rfl).elim|exact vq|exact vq.symm}
  {
 have k8:e≠f:=λh=>by
  have ke:0<#(e∩U):=(by omega);obtain⟨z,hz⟩:=Qb ke;exact Q8 hdef hz (h▸hz)
 have vq:=WG hdef h2;refine⟨{e,f},by simp,Q6 k8,λx hx y hy hxy=>?_⟩;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(hxy rfl).elim|exact vq|exact vq.symm}
 have hu:Disjoint (E∩U) (e0∩U):=(by rw [vh,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact vs (K h).1|exact vv (K h).1);have hr:Disjoint (e0∩U) (f0∩U):=(by rw [vh,ve,Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>first|exact v8 (h▸(K v4).1)|exact v9 (h▸(K v0).1)|exact(O (O vi).2).1 h|exact(O (O vp).2).1 h);have ht:Disjoint (D∩U) (e1∩U):=(by rw [vg,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact v8 (K h).1|exact h7 (K h).1);have ho:Disjoint (e1∩U) (f1∩U):=(by rw [vg,vd,Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>first|exact v8 (h▸(K v4).1)|exact vm (h▸(K v0).1)|exact(O (O va).2).1 h|exact(O vp).1 h);have hs:Disjoint (v∩U) (e2∩U):=(by rw [vf,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact v9 (K h).1|exact vm (K h).1)
 have hn:Disjoint (e2∩U) (f2∩U):=(by rw [vf,vc,Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h<;>first|exact v9 (h▸(K v0).1)|exact vm (h▸(K v0).1)|exact(O va).1 h|exact(O vi).1 h);obtain⟨P0,vl,ga,g9⟩:=kp E e0 f0 (u E V).1 hl hi (u E V).2 (by rw [vh,Q6 vo]) (by rw [ve,Q6 vn]) hu hr ⟨M,(K vb).2,(K vb).1,(K (by rw [ve];simp:M∈f0∩U)).1⟩;obtain⟨P1,vk,g8,g7⟩:=kp D e1 f1 (u D T).1 hk hh (u D T).2 (by rw [vg,Q6 vt]) (by rw [vd,Q6 vr]) ht ho ⟨H,(K v4).2,(K v4).1,(K (by rw [vd];simp:H∈f1∩U)).1⟩;obtain⟨P2,vj,g6,g5⟩:=kp v e2 f2 (u v S).1 hj hg (u v S).2 (by rw [vf,Q6 h5]) (by rw [vc,Q6 vu]) hs hn ⟨G,(K v0).2,(K v0).1,(K (by rw [vc];simp:G∈f2∩U)).1⟩;have F:∀X Y:Finset (Fin n),∀a b c d:Fin n,X∩U={a,b}->Y∩U={c,d}->(a≠c/\a≠d)\/(b≠c/\b≠d)->X≠Y:=λX Y a b c d hX hY vq hEq=>by
  have kd:({a,b}:Finset (Fin n))={c,d}:=(by rw [<- hX,<- hY,hEq]);rcases vq with ⟨h1,h2⟩|⟨h1,h2⟩
  {
 have:a∈({c,d}:Finset (Fin n)):=kd▸by simp
 simp only [Q0,Q] at this;rcases this with rfl|rfl<;>contradiction}
  {
 have:b∈({c,d}:Finset (Fin n)):=kd▸by simp
 simp only [Q0,Q] at this;rcases this with rfl|rfl<;>contradiction}
 have W:∀A e:Finset (Fin n),#(A∩U)=3->#(e∩U)=2->A≠e:=λA e h3 h2 h=>by rw [h] at h3;omega
 have h4:Disjoint ({E,e0,f0}:Finset (Finset (Fin n))) {D,e1,f1}:=by
  rw [Qm];intro X h9 h8;simp only [Q0,Q] at h9 h8;rcases h9 with h1|h1|h1<;>rcases h8 with h2|h2|h2
  {exact ks (h1.symm.trans h2)};{exact W E e1 (u E V).2 (by rw [vg,Q6 vt]) (h1.symm.trans h2)};{exact W E f1 (u E V).2 (by rw [vd,Q6 vr]) (h1.symm.trans h2)};{exact W D e0 (u D T).2 (by rw [vh,Q6 vo]) (h2.symm.trans h1)};{exact F e0 e1 H G M G vh vg (Or.inl ⟨h5.symm,vo⟩) (h1.symm.trans h2)};{exact F e0 f1 H G H v5 vh vd (Or.inr ⟨vo.symm,(O vp).1⟩) (h1.symm.trans h2)};{exact W D f0 (u D T).2 (by rw [ve,Q6 vn]) (h2.symm.trans h1)};{exact F f0 e1 M v3 M G ve vg (Or.inr ⟨vn.symm,λh'=>(O (O vp).2).1 h'.symm⟩) (h1.symm.trans h2)};{exact F f0 f1 M v3 H v5 ve vd (Or.inl ⟨h5,(O (O va).2).1⟩) (h1.symm.trans h2)}
 have vz:Disjoint ({E,e0,f0}:Finset (Finset (Fin n))) {v,e2,f2}:=by
  rw [Qm];intro X h9 h8;simp only [Q0,Q] at h9 h8;rcases h9 with h1|h1|h1<;>rcases h8 with h2|h2|h2
  {exact kr (h1.symm.trans h2)};{exact W E e2 (u E V).2 (by rw [vf,Q6 h5]) (h1.symm.trans h2)};{exact W E f2 (u E V).2 (by rw [vc,Q6 vu]) (h1.symm.trans h2)};{exact W v e0 (u v S).2 (by rw [vh,Q6 vo]) (h2.symm.trans h1)};{exact F e0 e2 H G M H vh vf (Or.inr ⟨vt.symm,vo.symm⟩) (h1.symm.trans h2)};{exact F e0 f2 H G G v7 vh vc (Or.inl ⟨vo,(O vi).1⟩) (h1.symm.trans h2)};{exact W v f0 (u v S).2 (by rw [ve,Q6 vn]) (h2.symm.trans h1)};{exact F f0 e2 M v3 M H ve vf (Or.inr ⟨vn.symm,λh'=>(O (O vi).2).1 h'.symm⟩) (h1.symm.trans h2)};{exact F f0 f2 M v3 G v7 ve vc (Or.inl ⟨vt,(O va).1⟩) (h1.symm.trans h2)}
 have vy:Disjoint ({D,e1,f1}:Finset (Finset (Fin n))) {v,e2,f2}:=by
  rw [Qm];intro X h9 h8;simp only [Q0,Q] at h9 h8;rcases h9 with h1|h1|h1<;>rcases h8 with h2|h2|h2
  {exact kq (h1.symm.trans h2)};{exact W D e2 (u D T).2 (by rw [vf,Q6 h5]) (h1.symm.trans h2)};{exact W D f2 (u D T).2 (by rw [vc,Q6 vu]) (h1.symm.trans h2)};{exact W v e1 (u v S).2 (by rw [vg,Q6 vt]) (h2.symm.trans h1)};{exact F e1 e2 M G M H vg vf (Or.inr ⟨vt.symm,vo.symm⟩) (h1.symm.trans h2)};{exact F e1 f2 M G G v7 vg vc (Or.inl ⟨vt,(O va).1⟩) (h1.symm.trans h2)};{exact W v f1 (u v S).2 (by rw [vd,Q6 vr]) (h2.symm.trans h1)};{exact F f1 e2 H v5 M H vd vf (Or.inr ⟨λh'=>(O (O va).2).1 h'.symm,vr.symm⟩) (h1.symm.trans h2)};{exact F f1 f2 H v5 G v7 vd vc (Or.inl ⟨vo,(O vi).1⟩) (h1.symm.trans h2)}
 let C:Fin 3->Finset (Finset (Fin n)):=![P0,P1,P2];have hm:∀i:Fin 3,C i⊆LU:=by
  intro i;fin_cases i
  {exact vl.trans (by intro z hz;simp only [Q0,Q] at hz;rcases hz with h|h|h<;>rw [h];exact(u E V).1;exact hl;exact hi)};{exact vk.trans (by intro z hz;simp only [Q0,Q] at hz;rcases hz with h|h|h<;>rw [h];exact(u D T).1;exact hk;exact hh)};{exact vj.trans (by intro z hz;simp only [Q0,Q] at hz;rcases hz with h|h|h<;>rw [h];exact(u v S).1;exact hj;exact hg)}
 have k1:∀i j:Fin 3,i≠j->Disjoint (C i) (C j):=by
  intro i j hw;fin_cases i<;>fin_cases j
  {exact(hw rfl).elim};{exact h4.mono vl vk};{exact vz.mono vl vj};{exact h4.symm.mono vk vl};{exact(hw rfl).elim};{exact vy.mono vk vj};{exact vz.symm.mono vj vl};{exact vy.symm.mono vj vk};{exact(hw rfl).elim}
 refine Ww LU C hm k1 ?_ ?_
 {intro i;fin_cases i<;>assumption};{have g0:((univ:Finset (Fin 3)):Set (Fin 3)).PairwiseDisjoint C:=λi _ j _ hw=>k1 i j hw;have ko:#(univ.biUnion C)=6:=(by rw [QI g0,Fin.sum_univ_three];change #P0+#P1+#P2=6;omega);rw [Qh (Z6 λi _=>hm i),k,ko]}
theorem Jb {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (s:b∈L) (l:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (p:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (u:#(univ\b)=6) (o:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (A B:Finset (Fin n)) (g:((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3)={A,B}) (q:A≠B) (f:Disjoint (A∩(univ\b)) (B∩(univ\b))) (m:#((L.erase b).filter (λa=>2<=#(a∩(univ\b))))=11) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,∀X Y:LU,X≠Y->(X.1∩Y.1).Nonempty->cU X≠cU Y:=by
 intro LU;let U:=univ\b;let L3:=LU.filter (λa=>#(a∩U)=3);change L3={A,B} at g;change #LU=11 at m;have vk:A∈L3:=g▸Qz A {B};have vj:B∈L3:=g▸QG (Qe B);have h5:#(A∩U)=3:=(I vk).2;have h4:#(B∩U)=3:=(I vj).2;let eX:Fin 3≃↑(A∩U):=(Fintype.equivFinOfCardEq (by rw [Z8];exact h5)).symm;let eY:Fin 3≃↑(B∩U):=(Fintype.equivFinOfCardEq (by rw [Z8];exact h4)).symm;let x:Fin 3->Fin n:=λi=>(eX i).1;let y:Fin 3->Fin n:=λj=>(eY j).1;have V:QP x:=λi j h=>eX.injective (Q4 h);have T:QP y:=λi j h=>eY.injective (Q4 h);have v3:∀i j,x i≠y j:=λi j h=>Q8 f (eX i).2 (by dsimp only [x,y] at h;rw [h];exact(eY j).2);have v7:∀i j:Fin 3,∃e∈LU,e∩U={x i,y j}:=λi j=>J8 l p o (K (eX i).2).2 (K (eY j).2).2 (v3 i j)
   λa ha ha3=>by
    have hm:a∈L3:=J ⟨ha,ha3⟩;rw [g,Q0,Q] at hm;rintro⟨vf,vd⟩;rcases hm with rfl|rfl
    {exact Q8 f (R ⟨vd,(K (eY j).2).2⟩) (eY j).2};{exact Q8 f (eX i).2 (R ⟨vf,(K (eX i).2).2⟩)}
 let E:Fin 3->Fin 3->Finset (Fin n):=λi j=>(v7 i j).choose;have M:∀i j,E i j∈LU:=λi j=>(v7 i j).choose_spec.1;have F:∀i j,E i j∩U={x i,y j}:=λi j=>(v7 i j).choose_spec.2;have N:∀i₁ j₁ i₂ j₂,E i₁ j₁=E i₂ j₂->i₁=i₂/\j₁=j₂:=λi₁ j₁ i₂ j₂ H=>by
  have vb:({x i₁,y j₁}:Finset (Fin n))={x i₂,y j₂}:=(by rw [<- F i₁ j₁,<- F i₂ j₂,H]);have vo:x i₁∈({x i₂,y j₂}:Finset (Fin n)):=vb▸by simp
  have vn:y j₁∈({x i₂,y j₂}:Finset (Fin n)):=vb▸by simp
  simp only [Q0,Q] at vo vn;exact⟨V (vo.resolve_right (v3 i₁ j₂)),T (vn.resolve_left (λh=>v3 i₂ j₁ h.symm))⟩
 obtain⟨σ,hσ⟩:=WN L b s l x y V T v3 E
  (λi j=>(I (M i j)).1) F
 let v:Fin 6->Fin 3×Fin 3:=![(0,1),(2,1),(2,0),(1,0),(1,2),(0,2)];let c6:Fin 6->Finset (Fin n):=λk=>E (v k).1 (σ (v k).2);have S:QP c6:=λD w H=>by
  have h:=N _ _ _ _ H;have h2:(v D).2=(v w).2:=σ.injective h.2;have vq:∀a b:Fin 6,(v a).1=(v b).1->(v a).2=(v b).2->a=b:=(by decide);exact vq D w h.1 h2
 obtain⟨G,v4,_⟩:=WK (λD w=>WC b (c6 D) (c6 w))
  (λ_ _ h=>WD h)
  (λ_ w _ h12 h23=>WE s l (I (M _ _)).1 h12 h23)
  (λk=>by
   have W:k≠WX k:=(by decide:∀t:Fin 6,t≠WX t) k;have vc:c6 k≠c6 (WX k):=λh=>W (S h);have vu:=(O (I (M (v k).1 (σ (v k).2))).1).2;have vt:=(O (I (M (v (WX k)).1 (σ (v (WX k)).2))).1).2;have vv:(v k).1=(v (WX k)).1\/(v k).2=(v (WX k)).2:=(by decide:∀t:Fin 6,(v t).1=(v (WX t)).1\/(v t).2=(v (WX t)).2) k;rcases vv with vg|ve
   {
 have h1:x (v k).1∈c6 k∩U:=(by dsimp only [c6];rw [F];simp);have h2:x (v k).1∈c6 (WX k)∩U:=(by dsimp only [c6];rw [F,<- vg];simp);exact WF l vu vt vc (K (eX (v k).1).2).2
  (K h1).1 (K h2).1}
   {
 have h1:y (σ (v k).2)∈c6 k∩U:=(by dsimp only [c6];rw [F];simp);have h2:y (σ (v k).2)∈c6 (WX k)∩U:=(by dsimp only [c6];rw [F,<- ve];simp);exact WF l vu vt vc (K (eY (σ (v k).2)).2).2
  (K h1).1 (K h2).1})
 let C:Fin 4->Finset (Finset (Fin n)):=λd=>if d.1=0 then (univ:Finset (Fin 3)).image (λi=>E i (σ i))
  else ((univ:Finset (Fin 6)).filter (λk=>G k=⟨d.1 - 1,by omega⟩)).image c6
 have v0:∀d:Fin 4,C d⊆LU:=λd=>by
  dsimp only [C];split_ifs
  {intro z hz;obtain⟨i,_,rfl⟩:=Q2 hz;exact M i (σ i)};{intro z hz;obtain⟨k,_,rfl⟩:=Q2 hz;exact M _ _}
 have v9:∀v2 v1:Fin 4,v2≠v1->Disjoint (C v2) (C v1):=by
  intro v2 v1 va;rw [Qm];intro z h1 h2;dsimp only [C] at h1 h2
  by_cases z1:v2.1=0<;>by_cases z2:v1.1=0;{exact va (Fin.ext (z1.trans z2.symm))};{rw [QK z1] at h1;rw [QE z2] at h2;obtain⟨i,_,rfl⟩:=Q2 h1;obtain⟨k,_,H⟩:=Q2 h2;have h:=N _ _ _ _ H;have P:(v k).1≠(v k).2:=(by decide:∀t:Fin 6,(v t).1≠(v t).2) k;exact P (h.1.trans (σ.injective h.2).symm)};{rw [QE z1] at h1;rw [QK z2] at h2;obtain⟨k,_,rfl⟩:=Q2 h1;obtain⟨i,_,H⟩:=Q2 h2;have h:=N _ _ _ _ H.symm;have P:(v k).1≠(v k).2:=(by decide:∀t:Fin 6,(v t).1≠(v t).2) k;exact P (h.1.trans (σ.injective h.2).symm)};{rw [QE z1] at h1;rw [QE z2] at h2;obtain⟨D,v6,rfl⟩:=Q2 h1;obtain⟨w,v5,H⟩:=Q2 h2;have vp:=S H;have vy:=(I v6).2;have vr:=(I v5).2;rw [vp] at vr;have hv:=Q7 Fin.val (vy.symm.trans vr);dsimp only at hv;exact va (Fin.ext (by omega))}
 refine Ww LU C v0 v9 ?_ ?_
 {
 intro d a ha c hc vs;dsimp only [C] at ha hc;split_ifs at ha hc with hd0
 {obtain⟨i,_,rfl⟩:=Q2 ha;obtain⟨j,_,rfl⟩:=Q2 hc;exact hσ i j (λh=>vs (by rw [h]))}
 {
 obtain⟨D,v6,rfl⟩:=Q2 ha;obtain⟨w,v5,rfl⟩:=Q2 hc;have W:D≠w:=λh=>vs (by rw [h]);have v8:G D=G w:=(I v6).2.trans (I v5).2.symm;obtain⟨h3,vz,vx⟩:=v4 D w W v8
 have Z:(v D).1≠(v w).1/\(v D).2≠(v w).2:=(by decide:∀a b:Fin 6,a≠b->(a.1+1) % 6≠b.1->(b.1+1) % 6≠a.1->
  (v a).1≠(v b).1/\(v a).2≠(v b).2) D w W h3 vz
 refine WG ?_ vx;dsimp only [c6];rw [F,F,Qm];intro z vm vl;simp only [Q0,Q] at vm vl;rcases vm with rfl|rfl<;>rcases vl with h|h
 {exact Z.1 (V h)};{exact v3 _ _ h};{exact v3 _ _ h.symm}
 {exact Z.2 (σ.injective (T h))}}}
 {
 have vw:((univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint C:=λi _ j _ hij=>v9 i j hij;have vi:#(univ.biUnion C)=9:=by
  rw [QI vw,Fin.sum_univ_four];have h0:#(C 0)=3:=(by dsimp only [C];simp only [Fin.val_zero,↓reduceIte];rw [QJ _ (λi j h=>(N i (σ i) j (σ j) h).1)];decide);have h6:#(C 1)+#(C 2)+#(C 3)=6:=by
   have H:∀r:Fin 3,#(C ⟨r.1+1,by omega⟩)=#(univ.filter (λk:Fin 6=>G k=r)):=λr=>by
    dsimp only [C];rw [QE (by omega),QJ _ S];apply Q7 card;ext k;simp [Fin.ext_iff]
   have vh:∑r:Fin 3,#(univ.filter (λk:Fin 6=>G k=r))=6:=by
    rw [<- QI (λr₁ _ r₂ _ va=>by
     change Disjoint _ _;rw [Qm];intro k v6 v5
     exact va ((I v6).2.symm.trans (I v5).2))]
    have:(univ.biUnion (λr:Fin 3=>univ.filter (λk:Fin 6=>G k=r)))=univ:=by
     ext k;simp
    rw [this];decide
   have e1:#(C 1)=#(univ.filter (λk:Fin 6=>G k=0)):=H 0;have e2:#(C 2)=#(univ.filter (λk:Fin 6=>G k=1)):=H 1;have e3:#(C 3)=#(univ.filter (λk:Fin 6=>G k=2)):=H 2;rw [Fin.sum_univ_three] at vh;omega
  omega
 rw [Qh (Z6 λd _=>v0 d),m,vi]}
theorem Jc {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (E:b∈L) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (u:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (D:#(univ\b)=6) (s:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (A B:Finset (Fin n)) (g:((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3)={A,B}) (l:A≠B) (m:((A∩(univ\b))∩(B∩(univ\b))).Nonempty) (o:#((L.erase b).filter (λa=>2<=#(a∩(univ\b))))=11) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,∀X Y:LU,X≠Y->(X.1∩Y.1).Nonempty->cU X≠cU Y:=by
 intro LU;let U:=univ\b;let L3:=LU.filter (λa=>#(a∩U)=3);change L3={A,B} at g;change #LU=11 at o;have k5:A∈L3:=g▸Qz A {B};have k1:B∈L3:=g▸QG (Qe B);have k6:A∈LU:=(I k5).1;have k2:B∈LU:=(I k1).1;have ki:#(A∩U)=3:=(I k5).2;have kh:#(B∩U)=3:=(I k1).2;have hr:#((A∩U)∩(B∩U))=1:=by
  have gs:#((A∩U)∩(B∩U))<=1:=(Q1 (λz hz=>R ⟨(K (K hz).1).1,(K (K hz).2).1⟩)).trans
    (f A (O (I k6).1).2 B (O (I k2).1).2 l)
  have gr:0<#((A∩U)∩(B∩U)):=Qy m;omega
 obtain⟨v7,vt⟩:=Qr hr;have vh:=K (vt▸Qe v7);have kt:v7∈U:=(K vh.1).2;have g5:#((A∩U).erase v7)=2:=(by rw [Q9 vh.1,ki]);have g3:#((B∩U).erase v7)=2:=(by rw [Q9 vh.2,kh]);obtain⟨vf,ve,hu,g6⟩:=QX g5;obtain⟨vd,vc,ht,g4⟩:=QX g3;have kr:#((A∩U)∪(B∩U))=5:=(by have:=ZY (A∩U) (B∩U);omega);have ks:#(U\((A∩U)∪(B∩U)))=1:=(by rw [Qh (QY Qt Qt),D,kr]);obtain⟨H,kc⟩:=Qr ks;have vs:=Q3 (kc▸Qe H);have v2:H∈U:=vs.1;have S:H∉A:=λh=>vs.2 (QU _ (R ⟨h,v2⟩));have T:H∉B:=λh=>vs.2 (Z3 _ (R ⟨h,v2⟩));have kg:∀z∈({vf,ve}:Finset (Fin n)),z∈A/\z∈U/\z≠v7/\z∉B/\z≠H:=λz hz=>by
  have W:z∈(A∩U).erase v7:=g6▸hz;have vw:=(O W).1;have k7:=(O W).2;refine⟨(K k7).1,(K k7).2,vw,λhB=>vw (Qx (vt▸R ⟨k7,R ⟨hB,(K k7).2⟩⟩)),λh5=>S (h5▸(K k7).1)⟩
 have kf:∀z∈({vd,vc}:Finset (Fin n)),z∈B/\z∈U/\z≠v7/\z∉A/\z≠H:=λz hz=>by
  have W:z∈(B∩U).erase v7:=g4▸hz;have vw:=(O W).1;have k3:=(O W).2;refine⟨(K k3).1,(K k3).2,vw,λhA=>vw (Qx (vt▸R ⟨R ⟨hA,(K k3).2⟩,k3⟩)),λh5=>T (h5▸(K k3).1)⟩
 have vx:∀p q:Fin n,p∈U->q∈U->p≠q->¬(p∈A/\q∈A)->¬(p∈B/\q∈B)->∃e∈LU,e∩U={p,q}:=λp q hp hq hpq hnA hnB=>J8 f u s hp hq hpq λa ha ha3=>by
   have hm:a∈L3:=J ⟨ha,ha3⟩;rw [g,Q0,Q] at hm;rcases hm with rfl|rfl<;>assumption
 have h8:=kf vd (by simp);have hh:=kf vc (by simp);have h9:=kg vf (by simp);have hl:=kg ve (by simp);obtain⟨k8,h3,vj⟩:=vx vd H h8.2.1 v2 h8.2.2.2.2 (λh=>h8.2.2.2.1 h.1) (λh=>T h.2);obtain⟨kk,vz,vi⟩:=vx vc H hh.2.1 v2 hh.2.2.2.2 (λh=>hh.2.2.2.1 h.1) (λh=>T h.2);obtain⟨k9,h6,vl⟩:=vx vf H h9.2.1 v2 h9.2.2.2.2 (λh=>S h.2) (λh=>h9.2.2.2.1 h.1);obtain⟨kl,h4,vk⟩:=vx ve H hl.2.1 v2 hl.2.2.2.2 (λh=>S h.2) (λh=>hl.2.2.2.1 h.1);have kw:¬WC b k8 kk:=WF f
  (O (I h3).1).2 (O (I vz).1).2
  (λh=>by
   have V:({vd,H}:Finset (Fin n))={vc,H}:=(by rw [<- vj,<- vi,h]);have hm:vd∈({vc,H}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm
   exact ht (hm.resolve_right h8.2.2.2.2))
  v2 (K (by rw [vj];simp:H∈k8∩U)).1 (K (by rw [vi];simp:H∈kk∩U)).1
 have kx:¬WC b k9 kl:=WF f
  (O (I h6).1).2 (O (I h4).1).2
  (λh=>by
   have V:({vf,H}:Finset (Fin n))={ve,H}:=(by rw [<- vl,<- vk,h]);have hm:vf∈({ve,H}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm
   exact hu (hm.resolve_right h9.2.2.2.2))
  v2 (K (by rw [vl];simp:H∈k9∩U)).1 (K (by rw [vk];simp:H∈kl∩U)).1
 have kd:∃v5 vm eA,v5≠vm/\v5∈({vd,vc}:Finset (Fin n))/\vm∈({vd,vc}:Finset (Fin n))/\eA∈LU/\eA∩U={v5,H}/\Disjoint A eA:=by
  have kv:¬WC b A k8\/¬WC b A kk:=by
   by_cases W:WC b A k8;{right;intro h2;exact kw (WE E f (I k6).1 (WD W) h2)};{left;exact W}
  rcases kv with W|h2
  {
 refine⟨vd,vc,k8,ht,by simp,by simp,h3,vj,WG ?_ W⟩;rw [vj,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact h8.2.2.2.1 (K h).1|exact S (K h).1}
  {
 refine⟨vc,vd,kk,ht.symm,by simp,by simp,vz,vi,WG ?_ h2⟩;rw [vi,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact hh.2.2.2.1 (K h).1|exact S (K h).1}
 have ke:∃v6 vn eB,v6≠vn/\v6∈({vf,ve}:Finset (Fin n))/\vn∈({vf,ve}:Finset (Fin n))/\eB∈LU/\eB∩U={v6,H}/\Disjoint B eB:=by
  have kv:¬WC b B k9\/¬WC b B kl:=by
   by_cases W:WC b B k9;{right;intro h2;exact kx (WE E f (I k2).1 (WD W) h2)};{left;exact W}
  rcases kv with W|h2
  {
 refine⟨vf,ve,k9,hu,by simp,by simp,h6,vl,WG ?_ W⟩;rw [vl,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact h9.2.2.2.1 (K h).1|exact T (K h).1}
  {
 refine⟨ve,vf,kl,hu.symm,by simp,by simp,h4,vk,WG ?_ h2⟩;rw [vk,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact λh=>by first|exact hl.2.2.2.1 (K h).1|exact T (K h).1}
 obtain⟨v5,vm,eA,km,gb,ga,gk,vv,kp⟩:=kd;obtain⟨v6,vn,eB,kn,gd,gc,gj,vu,ko⟩:=ke;have v3:=kg v6 gd;have va:=kg vn gc;have v0:=kf v5 gb;have v9:=kf vm ga;let Z:Fin 6->Fin n:=![v7,v6,vn,v5,vm,H];have hf:∀i:Fin 6,Z i∈U:=λi=>by fin_cases i;exact kt;exact v3.2.1;exact va.2.1;exact v0.2.1;exact v9.2.1;exact v2
 have G:QP Z:=by
  have gi:v7≠H:=λh=>S (h▸(K vh.1).1);have gh:v6≠v5:=λh=>v0.2.2.2.1 (h▸v3.1);have gg:v6≠vm:=λh=>v9.2.2.2.1 (h▸v3.1);have gf:vn≠v5:=λh=>v0.2.2.2.1 (h▸va.1);have ge:vn≠vm:=λh=>v9.2.2.2.1 (h▸va.1);intro i j M
  fin_cases i<;>fin_cases j<;>simp only [Z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val] at M
  all_goals first|rfl|exact(v3.2.2.1 M.symm).elim|exact(va.2.2.1 M.symm).elim|exact(v0.2.2.1 M.symm).elim |
   exact(v9.2.2.1 M.symm).elim|exact(gi M).elim|exact(v3.2.2.1 M).elim|exact(va.2.2.1 M).elim |
   exact(v0.2.2.1 M).elim|exact(v9.2.2.1 M).elim|exact(gi M.symm).elim |
   exact(kn M).elim|exact(kn M.symm).elim|exact(km M).elim|exact(km M.symm).elim |
   exact(gh M).elim|exact(gh M.symm).elim|exact(gg M).elim|exact(gg M.symm).elim |
   exact(gf M).elim|exact(gf M.symm).elim|exact(ge M).elim|exact(ge M.symm).elim |
   exact(v3.2.2.2.2 M).elim|exact(v3.2.2.2.2 M.symm).elim|exact(va.2.2.2.2 M).elim|exact(va.2.2.2.2 M.symm).elim |
   exact(v0.2.2.2.2 M).elim|exact(v0.2.2.2.2 M.symm).elim|exact(v9.2.2.2.2 M).elim|exact(v9.2.2.2.2 M.symm).elim
 let F:Fin 7->Fin 6×Fin 6:=![(0,5),(2,5),(4,5),(1,3),(1,4),(2,3),(2,4)];have hs:∀k:Fin 7,∃e∈LU,e∩U={Z (F k).1,Z (F k).2}:=λk=>by
  have hg:Z (F k).1≠Z (F k).2:=λh=>(by decide:∀t:Fin 7,(F t).1≠(F t).2) k (G h);refine vx _ _ (hf _) (hf _) hg ?_ ?_
  {
 fin_cases k<;>simp only [F,Z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val]
 {exact λh=>S h.2};{exact λh=>S h.2};{exact λh=>S h.2};{exact λh=>v0.2.2.2.1 h.2};{exact λh=>v9.2.2.2.1 h.2};{exact λh=>v0.2.2.2.1 h.2}
 {exact λh=>v9.2.2.2.1 h.2}}
  {
 fin_cases k<;>simp only [F,Z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val]
 {exact λh=>T h.2};{exact λh=>T h.2};{exact λh=>T h.2};{exact λh=>v3.2.2.2.1 h.1};{exact λh=>v3.2.2.2.1 h.1};{exact λh=>va.2.2.2.1 h.1}
 {exact λh=>va.2.2.2.1 h.1}}
 let v:Fin 7->Finset (Fin n):=λk=>(hs k).choose;have vr:∀k,v k∈LU:=λk=>(hs k).choose_spec.1;have v8:∀k,v k∩U={Z (F k).1,Z (F k).2}:=λk=>(hs k).choose_spec.2;have vq:QP v:=λP N M=>by
  have V:({Z (F P).1,Z (F P).2}:Finset (Fin n))={Z (F N).1,Z (F N).2}:=(by rw [<- v8 P,<- v8 N,M]);have W:Z (F P).1∈({Z (F N).1,Z (F N).2}:Finset (Fin n)):=V▸by simp
  have h2:Z (F P).2∈({Z (F N).1,Z (F N).2}:Finset (Fin n)):=V▸by simp
  simp only [Q0,Q] at W h2;have g7:(F P).1=(F N).1\/(F P).1=(F N).2:=W.imp (λh=>G h) (λh=>G h);have kj:(F P).2=(F N).1\/(F P).2=(F N).2:=h2.imp (λh=>G h) (λh=>G h);have h7:∀a b:Fin 7,((F a).1=(F b).1\/(F a).1=(F b).2)->((F a).2=(F b).1\/(F a).2=(F b).2)->a=b:=(by decide);exact h7 P N g7 kj
 have vg:∀i j:Fin 7,∀w:Fin 6,i≠j->(w=(F i).1\/w=(F i).2)->(w=(F j).1\/w=(F j).2)->¬WC b (v i) (v j):=by
  intro i j w kz hi hj;refine WF f (O (I (vr i)).1).2
   (O (I (vr j)).1).2 (λh=>kz (vq h)) (hf w) ?_ ?_
  {exact(K (by rw [v8 i];rcases hi with rfl|rfl<;>simp)).1};{exact(K (by rw [v8 j];rcases hj with rfl|rfl<;>simp)).1}
 obtain⟨vp,g0⟩:=WM (λi j=>WC b (v i) (v j))
  (λ_ _ h=>WD h) (λ_ j _ W h2=>WE E f (I (vr j)).1 W h2)
  (vg 0 1 5 (by decide) (by decide) (by decide))
  (vg 0 2 5 (by decide) (by decide) (by decide))
  (vg 1 5 2 (by decide) (by decide) (by decide))
  (vg 3 4 1 (by decide) (by decide) (by decide))
  (vg 3 5 3 (by decide) (by decide) (by decide))
  (vg 4 6 4 (by decide) (by decide) (by decide))
 have v4:∀k:Fin 7,v k≠A/\v k≠B:=λk=>by
  have vy:#(v k∩U)=2:=(by rw [v8 k,Q6 (λh=>(by decide:∀t:Fin 7,(F t).1≠(F t).2) k (G h))]);exact⟨λh=>by rw [h,ki] at vy;omega,λh=>by rw [h,kh] at vy;omega⟩
 have v1:∀k:Fin 7,v k≠eA/\v k≠eB:=λk=>by
  have gq:∀(p q:Fin 6),(p=3/\q=5)\/(p=1/\q=5)->∀k:Fin 7,(F k).1≠p\/(F k).2≠q:=(by decide);constructor
  {
 intro h;have V:({Z (F k).1,Z (F k).2}:Finset (Fin n))={Z 3,Z 5}:=(by rw [<- v8 k,h,vv];rfl);have W:Z (F k).1∈({Z 3,Z 5}:Finset (Fin n)):=V▸by simp
 have h2:Z (F k).2∈({Z 3,Z 5}:Finset (Fin n)):=V▸by simp
 simp only [Q0,Q] at W h2;have h7:∀t:Fin 7,¬(((F t).1=3\/(F t).1=5)/\((F t).2=3\/(F t).2=5)):=(by decide);exact h7 k ⟨W.imp (λh=>G h) (λh=>G h),h2.imp (λh=>G h) (λh=>G h)⟩}
  {
 intro h;have V:({Z (F k).1,Z (F k).2}:Finset (Fin n))={Z 1,Z 5}:=(by rw [<- v8 k,h,vu];rfl);have W:Z (F k).1∈({Z 1,Z 5}:Finset (Fin n)):=V▸by simp
 have h2:Z (F k).2∈({Z 1,Z 5}:Finset (Fin n)):=V▸by simp
 simp only [Q0,Q] at W h2;have h7:∀t:Fin 7,¬(((F t).1=1\/(F t).1=5)/\((F t).2=1\/(F t).2=5)):=(by decide);exact h7 k ⟨W.imp (λh=>G h) (λh=>G h),h2.imp (λh=>G h) (λh=>G h)⟩}
 have vo:eA≠eB:=λh=>by
  have V:({v5,H}:Finset (Fin n))={v6,H}:=(by rw [<- vv,<- vu,h]);have hm:v5∈({v6,H}:Finset (Fin n)):=V▸by simp
  simp only [Q0,Q] at hm;rcases hm with W|h2
  {exact v0.2.2.2.1 (W▸v3.1)};{exact v0.2.2.2.2 h2}
 have k4:A≠eA:=λh=>by have hc:#(eA∩U)=2:=(by rw [vv,Q6 v0.2.2.2.2]);rw [<- h,ki] at hc;omega
 have k0:B≠eB:=λh=>by have hc:#(eB∩U)=2:=(by rw [vu,Q6 v3.2.2.2.2]);rw [<- h,kh] at hc;omega
 have he:A≠eB:=λh=>by have hc:#(eB∩U)=2:=(by rw [vu,Q6 v3.2.2.2.2]);rw [<- h,ki] at hc;omega
 have hd:B≠eA:=λh=>by have hc:#(eA∩U)=2:=(by rw [vv,Q6 v0.2.2.2.2]);rw [<- h,kh] at hc;omega
 let C:Fin 6->Finset (Finset (Fin n)):=λd=>if d.1=0 then {A,eA}
  else if d.1=1 then {B,eB}
  else ((univ:Finset (Fin 7)).filter (λk=>vp k=⟨d.1 - 2,by omega⟩)).image v
 have hn:∀d:Fin 6,C d⊆LU:=λd=>by
  dsimp only [C];split_ifs
  {intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption};{intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption};{intro z hz;obtain⟨k,_,rfl⟩:=Q2 hz;exact vr k}
 have hw:∀kb ka:Fin 6,kb≠ka->Disjoint (C kb) (C ka):=by
  intro kb ka hg;rw [Qm];intro z W h2;dsimp only [C] at W h2
  split_ifs at W<;>split_ifs at h2;{exact hg (Fin.ext (by omega))};{simp only [Q0,Q] at W h2;rcases W with rfl|rfl<;>rcases h2 with h|h<;>first|exact l h|exact he h|exact hd h.symm|exact vo h};{obtain⟨k,_,rfl⟩:=Q2 h2;simp only [Q0,Q] at W;rcases W with h|h;exact(v4 k).1 h;exact(v1 k).1 h};{simp only [Q0,Q] at W h2;rcases W with rfl|rfl<;>rcases h2 with h|h<;>first|exact l h.symm|exact hd h|exact he h.symm|exact vo h.symm};{exact hg (Fin.ext (by omega))};{obtain⟨k,_,rfl⟩:=Q2 h2;simp only [Q0,Q] at W;rcases W with h|h;exact(v4 k).2 h;exact(v1 k).2 h};{obtain⟨k,_,rfl⟩:=Q2 W;simp only [Q0,Q] at h2;rcases h2 with h|h;exact(v4 k).1 h;exact(v1 k).1 h};{obtain⟨k,_,rfl⟩:=Q2 W;simp only [Q0,Q] at h2;rcases h2 with h|h;exact(v4 k).2 h;exact(v1 k).2 h};{obtain⟨P,ho,rfl⟩:=Q2 W;obtain⟨N,vy,M⟩:=Q2 h2;have hk:=vq M;have g7:=(I ho).2;have kj:=(I vy).2;rw [hk] at kj;have hv:=Q7 Fin.val (g7.symm.trans kj);dsimp only at hv;exact hg (Fin.ext (by omega))}
 refine Ww LU C hn hw ?_ ?_
 {
 intro d x hx y hy kq;dsimp only [C] at hx hy;split_ifs at hx hy
 {simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(kq rfl).elim|exact kp|exact kp.symm};{simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(kq rfl).elim|exact ko|exact ko.symm}
 {
 obtain⟨P,ho,rfl⟩:=Q2 hx;obtain⟨N,vy,rfl⟩:=Q2 hy;have ky:P≠N:=λh=>kq (by rw [h]);have g1:vp P=vp N:=(I ho).2.trans (I vy).2.symm;obtain⟨gl,gp⟩:=g0 P N ky g1
 have vb:(F P).1≠(F N).1/\(F P).1≠(F N).2/\(F P).2≠(F N).1/\(F P).2≠(F N).2:=(by decide:∀a b:Fin 7,WL a b->(F a).1≠(F b).1/\(F a).1≠(F b).2/\
  (F a).2≠(F b).1/\(F a).2≠(F b).2) P N gl
 refine WG ?_ gp;rw [v8 P,v8 N,Qm];intro z g9 g8;simp only [Q0,Q] at g9 g8;rcases g9 with rfl|rfl<;>rcases g8 with h|h
 {exact vb.1 (G h)};{exact vb.2.1 (G h)};{exact vb.2.2.1 (G h)}
 {exact vb.2.2.2 (G h)}}}
 {
 have gn:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint C:=λi _ j _ kz=>hw i j kz;have g2:#(univ.biUnion C)=11:=by
  rw [QI gn,Fin.sum_univ_six];have h0:#(C 0)=2:=(by dsimp only [C];simp only [Fin.val_zero,↓reduceIte];exact Q6 k4);have W:#(C 1)=2:=(by dsimp only [C];simp only [Fin.val_one,OfNat.one_ne_ofNat,↓reduceIte];exact Q6 k0);have gm:#(C 2)+#(C 3)+#(C 4)+#(C 5)=7:=by
   have M:∀r:Fin 4,#(C ⟨r.1+2,by omega⟩)=#(univ.filter (λk:Fin 7=>vp k=r)):=λr=>by
    dsimp only [C];rw [QE (by omega),QE (by omega),QJ _ vq];apply Q7 card;ext k;simp [Fin.ext_iff]
   have ku:∑r:Fin 4,#(univ.filter (λk:Fin 7=>vp k=r))=7:=by
    rw [<- QI (λr₁ _ r₂ _ hg=>by
     change Disjoint _ _;rw [Qm];intro k ho vy
     exact hg ((I ho).2.symm.trans (I vy).2))]
    have:(univ.biUnion (λr:Fin 4=>univ.filter (λk:Fin 7=>vp k=r)))=univ:=(by ext k;simp);rw [this];decide
   have e0:=M 0;have e1:=M 1;have e2:=M 2;have e3:=M 3;change #(C 2)=_ at e0;change #(C 3)=_ at e1;change #(C 4)=_ at e2;change #(C 5)=_ at e3;rw [Fin.sum_univ_four] at ku;omega
  omega
 rw [Qh (Z6 λd _=>hn d),o,g2]}
theorem Jd {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (B:b∈L) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (o:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (t:#(univ\b)=6) (l:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (A:Finset (Fin n)) (g:((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3)={A}) (k:#((L.erase b).filter (λa=>2<=#(a∩(univ\b))))=13) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 ∃cU:LU->Fin 6,(∀X Y:LU,X≠Y->(X.1∩Y.1).Nonempty->cU X≠cU Y)/\(∀d:Fin 6,4<=∑X∈LU.attach.filter (λX=>cU X=d),#(X.1∩(univ\b)))/\(6<=∑X∈LU.attach.filter (λX=>cU X=0),#(X.1∩(univ\b))):=by
 intro LU;let U:=univ\b;let L3:=LU.filter (λa=>#(a∩U)=3);change L3={A} at g;change #LU=13 at k;have k6:A∈L3:=g▸Qe A;have kt:A∈LU:=(I k6).1;have ku:#(A∩U)=3:=(I k6).2;let U1:=A∩U;let U0:=U\U1;have k3:#U0=3:=(by rw [Qh Qt,t,ku]);let M:Fin 3≃U0:=(Fintype.equivFinOfCardEq (by rw [Z8];exact k3)).symm;let k8:Fin 3≃U1:=(Fintype.equivFinOfCardEq (by rw [Z8];exact ku)).symm;let x':Fin 3->Fin n:=λi=>(M i).1;let y':Fin 3->Fin n:=λj=>(k8 j).1;have H:QP x':=λi j h=>M.injective (Q4 h);have vw:QP y':=λi j h=>k8.injective (Q4 h);have vx:∀i j,x' i≠y' j:=λi j h=>(Q3 (M i).2).2 (by dsimp only [x',y'] at h;rw [h];exact(k8 j).2);have hh:∀p q:Fin n,p∈U->q∈U->p≠q->¬(p∈A/\q∈A)->∃e∈LU,e∩U={p,q}:=λp q hp hq v9 hnA=>J8 f o l hp hq v9 λa ha ha3=>by
   have hm:a∈L3:=J ⟨ha,ha3⟩;rw [g,Q] at hm;rw [hm];exact hnA
 have v5:∀i j:Fin 3,∃e∈LU,e∩U={x' i,y' j}:=λi j=>hh (x' i) (y' j) (Q3 (M i).2).1 (K (k8 j).2).2 (vx i j)
   λh=>(Q3 (M i).2).2 (R ⟨h.1,(Q3 (M i).2).1⟩)
 let E':Fin 3->Fin 3->Finset (Fin n):=λi j=>(v5 i j).choose;obtain⟨σ,hσ⟩:=WN L b B f x' y' H vw vx E'
  (λi j=>(I (v5 i j).choose_spec.1).1) (λi j=>(v5 i j).choose_spec.2)
 have kq:∃e∈LU,e∩U={x' 0,x' 1}:=hh (x' 0) (x' 1) (Q3 (M 0).2).1 (Q3 (M 1).2).1 (λh=>by have:=H h;omega) (λh=>(Q3 (M 0).2).2 (R ⟨h.1,(Q3 (M 0).2).1⟩));have kp:∃e∈LU,e∩U={x' 0,x' 2}:=hh (x' 0) (x' 2) (Q3 (M 0).2).1 (Q3 (M 2).2).1 (λh=>by have:=H h;omega) (λh=>(Q3 (M 0).2).2 (R ⟨h.1,(Q3 (M 0).2).1⟩));obtain⟨k9,h0,vf⟩:=kq;obtain⟨ki,vz,ve⟩:=kp;have gd:¬WC b k9 ki:=WF f
  (O (I h0).1).2 (O (I vz).1).2
  (λh=>by
   have V:({x' 0,x' 1}:Finset (Fin n))={x' 0,x' 2}:=(by rw [<- vf,<- ve,h]);have hm:x' 1∈({x' 0,x' 2}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm
   rcases hm with W|h2<;>[exact(by decide:(1:Fin 3)≠0) (H W);exact(by decide:(1:Fin 3)≠2) (H h2)])
  (Q3 (M 0).2).1 (K (by rw [vf];simp:x' 0∈k9∩U)).1 (K (by rw [ve];simp:x' 0∈ki∩U)).1
 have h7:∃ τ:Equiv.Perm (Fin 3),∃eA∈LU,eA∩U={x' (τ 1),x' (τ 2)}/\Disjoint A eA:=by
  have gb:¬WC b A k9\/¬WC b A ki:=by
   by_cases W:WC b A k9;{right;intro h2;exact gd (WE B f (I kt).1 (WD W) h2)};{left;exact W}
  rcases gb with W|h2
  {
 let τ:Equiv.Perm (Fin 3):=⟨![2,0,1],![1,2,0],by intro a;fin_cases a<;>decide,by intro a;fin_cases a<;>decide⟩;refine⟨τ,k9,h0,vf,WG ?_ W⟩;rw [vf,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
 {exact(Q3 (M 0).2).2}
 {exact(Q3 (M 1).2).2}}
  {
 let τ:Equiv.Perm (Fin 3):=⟨![1,0,2],![1,0,2],by intro a;fin_cases a<;>decide,by intro a;fin_cases a<;>decide⟩;refine⟨τ,ki,vz,ve,WG ?_ h2⟩;rw [ve,Zx];intro z hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl
 {exact(Q3 (M 0).2).2}
 {exact(Q3 (M 2).2).2}}
 obtain⟨τ,eA,g0,vu,ko⟩:=h7;let G:Fin 6->Fin n:=λi=>if h:i.1<3 then x' (τ ⟨i.1,h⟩) else y' (σ (τ ⟨i.1 - 3,by omega⟩));have vr:∀i:Fin 6,G i∈U:=λi=>by
  dsimp only [G];split_ifs with h
  {exact(Q3 (M (τ ⟨i.1,h⟩)).2).1};{exact(K (k8 (σ (τ ⟨i.1 - 3,by omega⟩))).2).2}
 have D:QP G:=λi j v6=>by
  dsimp only [G] at v6
  split_ifs at v6 with hi hj;{have h:=Q7 Fin.val (τ.injective (H v6));exact Fin.ext h};{exact(vx _ _ v6).elim};{exact(vx _ _ v6.symm).elim};{have h:=Q7 Fin.val (τ.injective (σ.injective (vw v6)));dsimp only at h;exact Fin.ext (by omega)}
 have hc:∀i j:Fin 6,i.1<3->i≠j->∃e∈LU,e∩U={G i,G j}:=λi j hi hij=>hh (G i) (G j) (vr i) (vr j) (λh=>hij (D h)) λh=>by
   have gc:G i∉A:=(by dsimp only [G];rw [Qk hi];exact λha=>(Q3 (M (τ ⟨i.1,hi⟩)).2).2 (R ⟨ha,(Q3 (M (τ ⟨i.1,hi⟩)).2).1⟩));exact gc h.1
 let L2 (i j:Fin 6) (hi:i.1<3) (hij:i≠j):Finset (Fin n):=(hc i j hi hij).choose;have F:∀i j hi hij,L2 i j hi hij∈LU:=λi j hi hij=>(hc i j hi hij).choose_spec.1;have E:∀i j hi hij,L2 i j hi hij∩U={G i,G j}:=λi j hi hij=>(hc i j hi hij).choose_spec.2;have kn:∀(i1 j1 i2 j2 a1 b1 a2 b2:Fin 6) (vj:i1.1<3) (vi:i2.1<3) (vm:a1.1<3) (vl:a2.1<3)
   (W:i1≠j1) (h2:i2≠j2) (h3:a1≠b1) (h4:a2≠b2),
   i1=i2->a1=a2->j1≠j2->b1≠b2->
   ({i1,j1,j2}:Finset (Fin 6))∩{a1,b1,b2}=∅->
   ∃P vQ:Finset (Finset (Fin n)),P∪vQ={L2 i1 j1 vj W,L2 i2 j2 vi h2,L2 a1 b1 vm h3,L2 a2 b2 vl h4}/\Disjoint P vQ/\#P=2/\#vQ=2/\(∀x∈P,∀y∈P,x≠y->Disjoint x y)/\(∀x∈vQ,∀y∈vQ,x≠y->Disjoint x y):=by
  intro i1 j1 i2 j2 a1 b1 a2 b2 vj vi vm vl W h2 h3 h4 k1 k2 kx kz ky;set e1:=L2 i1 j1 vj W;set e2:=L2 i2 j2 vi h2;set f1:=L2 a1 b1 vm h3;set f2:=L2 a2 b2 vl h4;have ka:∀p q r s:Fin 6,p≠r->p≠s->q≠r->q≠s->Disjoint ({G p,G q}:Finset (Fin n)) {G r,G s}:=λp q r s hpr hps hqr hqs=>by
   rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
   {exact hpr (D h)};{exact hps (D h)};{exact hqr (D h)};{exact hqs (D h)}
  have vq:∀u∈({i1,j1,j2}:Finset (Fin 6)),∀w∈({a1,b1,b2}:Finset (Fin 6)),u≠w:=λu hu w hw h=>by
   have:u∈({i1,j1,j2}:Finset (Fin 6))∩{a1,b1,b2}:=R ⟨hu,h▸hw⟩;rw [ky] at this;exact Ql _ this
  have h9:e1≠e2:=λh=>by
   have V:({G i1,G j1}:Finset (Fin n))={G i2,G j2}:=(by rw [<- E i1 j1 vj W,<- E i2 j2 vi h2];exact Q7 (·∩U) h);have hm:G j1∈({G i2,G j2}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm;rcases hm with ha|ks
   {exact W (k1.trans (D ha).symm)};{exact kx (D ks)}
  have h8:f1≠f2:=λh=>by
   have V:({G a1,G b1}:Finset (Fin n))={G a2,G b2}:=(by rw [<- E a1 b1 vm h3,<- E a2 b2 vl h4];exact Q7 (·∩U) h);have hm:G b1∈({G a2,G b2}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm;rcases hm with ha|ks
   {exact h3 (k2.trans (D ha).symm)};{exact kz (D ks)}
  have kw:¬WC b e1 e2:=WF f
   (O (I (F i1 j1 vj W)).1).2
   (O (I (F i2 j2 vi h2)).1).2 h9 (vr i1)
   (K (by rw [E i1 j1 vj W];simp:G i1∈e1∩U)).1
   (K (by rw [E i2 j2 vi h2,<- k1];simp:G i1∈e2∩U)).1
  have kv:¬WC b f1 f2:=WF f
   (O (I (F a1 b1 vm h3)).1).2
   (O (I (F a2 b2 vl h4)).1).2 h8 (vr a1)
   (K (by rw [E a1 b1 vm h3];simp:G a1∈f1∩U)).1
   (K (by rw [E a2 b2 vl h4,<- k2];simp:G a1∈f2∩U)).1
  have N:∀p∈({e1,e2}:Finset (Finset (Fin n))),∀q∈({f1,f2}:Finset (Finset (Fin n))),p≠q:=by
   intro p hp q hq v6;simp only [Q0,Q] at hp hq;have hu:∀X Y:Finset (Fin n),∀u₁ u₂ w₁ w₂,X∩U={G u₁,G u₂}->Y∩U={G w₁,G w₂}->u₁∈({i1,j1,j2}:Finset (Fin 6))->w₁∈({a1,b1,b2}:Finset (Fin 6))->w₂∈({a1,b1,b2}:Finset (Fin 6))->X≠Y:=λX Y u₁ u₂ w₁ w₂ hX hY hu1 hw1 hw2 hXY=>by
     have hm:G u₁∈({G w₁,G w₂}:Finset (Fin n)):=(by rw [<- hY,<- hXY,hX];simp);simp only [Q0,Q] at hm;rcases hm with h'|h'
     {exact vq u₁ hu1 w₁ hw1 (D h')};{exact vq u₁ hu1 w₂ hw2 (D h')}
   rcases hp with rfl|rfl<;>rcases hq with rfl|rfl;{exact hu e1 f1 i1 j1 a1 b1 (E i1 j1 vj W) (E a1 b1 vm h3) (by simp) (by simp) (by simp) v6};{exact hu e1 f2 i1 j1 a2 b2 (E i1 j1 vj W) (E a2 b2 vl h4) (by simp) (by simp [<- k2]) (by simp) v6};{exact hu e2 f1 i2 j2 a1 b1 (E i2 j2 vi h2) (E a1 b1 vm h3) (by simp [<- k1]) (by simp) (by simp) v6};{exact hu e2 f2 i2 j2 a2 b2 (E i2 j2 vi h2) (E a2 b2 vl h4) (by simp [<- k1]) (by simp [<- k2]) (by simp) v6}
  have hK:(¬WC b e1 f1/\¬WC b e2 f2)\/(¬WC b e1 f2/\¬WC b e2 f1):=by
   let S:Fin 4->LU:=![⟨e1,F i1 j1 vj W⟩,⟨e2,F i2 j2 vi h2⟩,⟨f1,F a1 b1 vm h3⟩,⟨f2,F a2 b2 vl h4⟩];exact WJ (eq:=λu v:Fin 4=>WC b (S u).1 (S v).1)
    (λ_ _ h=>WD h)
    (λ_ m _ h1' h2'=>WE B f (I (S m).2).1 h1' h2')
    (e₁:=0) (e₂:=1) (f₁:=2) (f₂:=3) kw kv
  have v0:∀(u1 v1 u2 v2:Fin 6) (hu:u1.1<3) (ha':u2.1<3) (huv:u1≠v1) (hab':u2≠v2),u1∈({i1,j1,j2}:Finset (Fin 6))->v1∈({i1,j1,j2}:Finset (Fin 6))->u2∈({a1,b1,b2}:Finset (Fin 6))->v2∈({a1,b1,b2}:Finset (Fin 6))->¬WC b (L2 u1 v1 hu huv) (L2 u2 v2 ha' hab')->Disjoint (L2 u1 v1 hu huv) (L2 u2 v2 ha' hab'):=λu1 v1 u2 v2 hu ha' huv hab' hu1 hv1 hu2 hv2 hnb=>WG (by
     rw [E u1 v1 hu huv,E u2 v2 ha' hab']
     exact ka u1 v1 u2 v2 (vq u1 hu1 u2 hu2) (vq u1 hu1 v2 hv2) (vq v1 hv1 u2 hu2) (vq v1 hv1 v2 hv2)) hnb
  rcases hK with ⟨gi,gf⟩|⟨gh,gg⟩
  {
 have d1:=v0 i1 j1 a1 b1 vj vm W h3 (by simp) (by simp) (by simp) (by simp) gi;have d2:=v0 i2 j2 a2 b2 vi vl h2 h4 (by simp [<- k1]) (by simp) (by simp [<- k2]) (by simp) gf;refine⟨{e1,f1},{e2,f2},?_,?_,Q6 (N e1 (by simp) f1 (by simp)),Q6 (N e2 (by simp) f2 (by simp)),?_,?_⟩
 {ext z;simp only [QT,Q0,Q];tauto}
 {
 rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
 {exact h9 h};{exact N e1 (by simp) f2 (by simp) h};{exact(N e2 (by simp) f1 (by simp)) h.symm}
 {exact h8 h}}
 {intro x hx y hy v7;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(v7 rfl).elim|exact d1|exact d1.symm}
 {intro x hx y hy v7;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(v7 rfl).elim|exact d2|exact d2.symm}}
  {
 have d1:=v0 i1 j1 a2 b2 vj vl W h4 (by simp) (by simp) (by simp [<- k2]) (by simp) gh;have d2:=v0 i2 j2 a1 b1 vi vm h2 h3 (by simp [<- k1]) (by simp) (by simp) (by simp) gg;refine⟨{e1,f2},{e2,f1},?_,?_,Q6 (N e1 (by simp) f2 (by simp)),Q6 (N e2 (by simp) f1 (by simp)),?_,?_⟩
 {ext z;simp only [QT,Q0,Q];tauto}
 {
 rw [Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
 {exact h9 h};{exact N e1 (by simp) f1 (by simp) h};{exact(N e2 (by simp) f2 (by simp)) h.symm}
 {exact h8 h.symm}}
 {intro x hx y hy v7;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(v7 rfl).elim|exact d1|exact d1.symm}
 {intro x hx y hy v7;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(v7 rfl).elim|exact d2|exact d2.symm}}
 obtain⟨km,kl,ho,ht,g5,g4,kg,kf⟩:=kn 0 1 0 5 2 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide);obtain⟨kk,kj,hl,hn,g3,g2,ke,kd⟩:=kn 0 2 0 4 1 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide);let vp:Finset (Finset (Fin n)):=(univ:Finset (Fin 3)).image (λi=>E' (τ i) (σ (τ i)));let hg:Finset (Finset (Fin n)):=km∪kl;let hf:Finset (Finset (Fin n)):=kk∪kj;let vo:Finset (Finset (Fin n)):={A,eA};have v3:∀X:Finset (Fin n),∀p q:Fin 6,X∩U={G p,G q}->∀Y:Finset (Fin n),∀r s:Fin 6,Y∩U={G r,G s}->¬((p=r/\q=s)\/(p=s/\q=r))->X≠Y:=λX p q hX Y r s hY Z hEq=>by
  have V:({G p,G q}:Finset (Fin n))={G r,G s}:=(by rw [<- hX,<- hY,hEq]);have hp:G p∈({G r,G s}:Finset (Fin n)):=V▸by simp
  have hq:G q∈({G r,G s}:Finset (Fin n)):=V▸by simp
  have hr:G r∈({G p,G q}:Finset (Fin n)):=V.symm▸by simp
  have hs:G s∈({G p,G q}:Finset (Fin n)):=V.symm▸by simp
  simp only [Q0,Q] at hp hq hr hs;have ga:=hp.imp (λh=>D h) (λh=>D h);have g8:=hq.imp (λh=>D h) (λh=>D h);have g7:=hr.imp (λh=>D h) (λh=>D h);have g6:=hs.imp (λh=>D h) (λh=>D h);rcases ga with rfl|rfl<;>rcases g8 with W|h2
  {
 rcases g6 with h3|h4;{exact Z (Or.inl ⟨rfl,W.trans h3.symm⟩)}
 {exact Z (Or.inl ⟨rfl,h4.symm⟩)}}
  {exact Z (Or.inl ⟨rfl,h2⟩)};{exact Z (Or.inr ⟨rfl,W⟩)}
  {
 rcases g7 with h3|h4;{exact Z (Or.inr ⟨rfl,h2.trans h3.symm⟩)}
 {exact Z (Or.inr ⟨rfl,h4.symm⟩)}}
 have v4:∀X∈vp,∃p q:Fin 6,X∩U={G p,G q}/\((p=0/\q=3)\/(p=1/\q=4)\/(p=2/\q=5)):=by
  intro X hX;obtain⟨i,_,rfl⟩:=Q2 hX;have hU:=(v5 (τ i) (σ (τ i))).choose_spec.2
  fin_cases i
  {exact⟨0,3,hU,Or.inl ⟨rfl,rfl⟩⟩};{exact⟨1,4,hU,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩};{exact⟨2,5,hU,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩}
 have vt:∀X∈hg,∃p q:Fin 6,X∩U={G p,G q}/\((p=0/\q=1)\/(p=0/\q=5)\/(p=2/\q=3)\/(p=2/\q=4)):=by
  intro X hX;dsimp only [hg] at hX;rw [ho] at hX;simp only [Q0,Q] at hX;rcases hX with rfl|rfl|rfl|rfl
  {exact⟨0,1,E 0 1 (by decide) (by decide),Or.inl ⟨rfl,rfl⟩⟩};{exact⟨0,5,E 0 5 (by decide) (by decide),Or.inr (Or.inl ⟨rfl,rfl⟩)⟩};{exact⟨2,3,E 2 3 (by decide) (by decide),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩};{exact⟨2,4,E 2 4 (by decide) (by decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩}
 have vs:∀X∈hf,∃p q:Fin 6,X∩U={G p,G q}/\((p=0/\q=2)\/(p=0/\q=4)\/(p=1/\q=3)\/(p=1/\q=5)):=by
  intro X hX;dsimp only [hf] at hX;rw [hl] at hX;simp only [Q0,Q] at hX;rcases hX with rfl|rfl|rfl|rfl
  {exact⟨0,2,E 0 2 (by decide) (by decide),Or.inl ⟨rfl,rfl⟩⟩};{exact⟨0,4,E 0 4 (by decide) (by decide),Or.inr (Or.inl ⟨rfl,rfl⟩)⟩};{exact⟨1,3,E 1 3 (by decide) (by decide),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩};{exact⟨1,5,E 1 5 (by decide) (by decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩}
 have vg:∀X:Finset (Fin n),∀p q:Fin 6,p≠q->X∩U={G p,G q}->A≠X:=λX p q v9 kc h=>by
  have:#(X∩U)=2:=(by rw [kc,Q6 (λh'=>v9 (D h'))]);rw [<- h,ku] at this;omega
 have hk:Disjoint vp vo:=by
  rw [Qm];intro X W h2;obtain⟨p,q,kc,v9⟩:=v4 X W;simp only [vo,Q0,Q] at h2;rcases h2 with k7|vy
  {exact vg X p q (by rcases v9 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) kc k7.symm};{exact v3 X p q kc eA 1 2 vu (by rcases v9 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) vy}
 have vd:Disjoint vp hg:=(by rw [Qm];intro X W h2;obtain⟨p,q,k4,v9⟩:=v4 X W;obtain⟨r,s,vn,vh⟩:=vt X h2;exact v3 X p q k4 X r s vn (by rcases v9 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) rfl);have vc:Disjoint vp hf:=(by rw [Qm];intro X W h2;obtain⟨p,q,k4,v9⟩:=v4 X W;obtain⟨r,s,vn,vh⟩:=vs X h2;exact v3 X p q k4 X r s vn (by rcases v9 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) rfl);have vb:Disjoint vo hg:=by
  rw [Qm];intro X W h2;obtain⟨r,s,vn,vh⟩:=vt X h2;simp only [vo,Q0,Q] at W;rcases W with k7|vy
  {exact vg X r s (by rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) vn k7.symm};{exact v3 eA 1 2 vu X r s vn (by rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) vy.symm}
 have va:Disjoint vo hf:=by
  rw [Qm];intro X W h2;obtain⟨r,s,vn,vh⟩:=vs X h2;simp only [vo,Q0,Q] at W;rcases W with k7|vy
  {exact vg X r s (by rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) vn k7.symm};{exact v3 eA 1 2 vu X r s vn (by rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) vy.symm}
 have T:Disjoint hg hf:=(by rw [Qm];intro X W h2;obtain⟨p,q,k4,v9⟩:=vt X W;obtain⟨r,s,vn,vh⟩:=vs X h2;exact v3 X p q k4 X r s vn (by rcases v9 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases vh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>decide) rfl);let C:Fin 6->Finset (Finset (Fin n)):=λd=>
  match d.1 with
  | 0=>vp|1=>vo|2=>km|3=>kl|4=>kk|_=>kj
 have vv:∀d:Fin 6,C d⊆LU:=by
  have h6:hg⊆LU:=by
   intro z hz;dsimp only [hg] at hz;rw [ho] at hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl|rfl
   {exact F 0 1 (by decide) (by decide)};{exact F 0 5 (by decide) (by decide)};{exact F 2 3 (by decide) (by decide)};{exact F 2 4 (by decide) (by decide)}
  have h5:hf⊆LU:=by
   intro z hz;dsimp only [hf] at hz;rw [hl] at hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl|rfl
   {exact F 0 2 (by decide) (by decide)};{exact F 0 4 (by decide) (by decide)};{exact F 1 3 (by decide) (by decide)};{exact F 1 5 (by decide) (by decide)}
  intro d;fin_cases d
  {intro z hz;obtain⟨i,_,rfl⟩:=Q2 hz;exact(v5 _ _).choose_spec.1};{intro z hz;change z∈({A,eA}:Finset (Finset (Fin n))) at hz;simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption};{exact Ze.trans h6};{exact Zl.trans h6};{exact Ze.trans h5};{exact Zl.trans h5}
 have k5:∀k0 hv:Fin 6,k0≠hv->Disjoint (C k0) (C hv):=by
  intro k0 hv Z
  fin_cases k0<;>fin_cases hv
  {exact(Z rfl).elim};{exact hk};{exact vd.mono_right Ze};{exact vd.mono_right Zl};{exact vc.mono_right Ze};{exact vc.mono_right Zl};{exact hk.symm};{exact(Z rfl).elim};{exact vb.mono_right Ze};{exact vb.mono_right Zl};{exact va.mono_right Ze};{exact va.mono_right Zl};{exact vd.symm.mono_left Ze};{exact vb.symm.mono_left Ze};{exact(Z rfl).elim};{exact ht};{exact T.mono Ze Ze};{exact T.mono Ze Zl};{exact vd.symm.mono_left Zl};{exact vb.symm.mono_left Zl};{exact ht.symm};{exact(Z rfl).elim};{exact T.mono Zl Ze};{exact T.mono Zl Zl};{exact vc.symm.mono_left Ze};{exact va.symm.mono_left Ze};{exact T.symm.mono Ze Ze};{exact T.symm.mono Ze Zl};{exact(Z rfl).elim};{exact hn};{exact vc.symm.mono_left Zl};{exact va.symm.mono_left Zl};{exact T.symm.mono Zl Ze};{exact T.symm.mono Zl Zl};{exact hn.symm};{exact(Z rfl).elim}
 have kh:∀d:Fin 6,∀x∈C d,∀y∈C d,x≠y->Disjoint x y:=by
  intro d x hx y hy v7;fin_cases d
  {obtain⟨i,_,rfl⟩:=Q2 hx;obtain⟨j,_,rfl⟩:=Q2 hy;exact hσ (τ i) (τ j) (λh=>v7 (by rw [τ.injective h]))};{change x∈({A,eA}:Finset (Finset (Fin n))) at hx;change y∈({A,eA}:Finset (Finset (Fin n))) at hy;simp only [Q0,Q] at hx hy;rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(v7 rfl).elim|exact ko|exact ko.symm};{exact kg x hx y hy v7};{exact kf x hx y hy v7};{exact ke x hx y hy v7};{exact kd x hx y hy v7}
 have g9:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint C:=λi _ j _ hij=>k5 i j hij;have g1:#vp=3:=by
  dsimp only [vp]
  rw [QJ _ (λi j v6=>by
   have W:=(v5 (τ i) (σ (τ i))).choose_spec.2;have h2:=(v5 (τ j) (σ (τ j))).choose_spec.2;have V:({x' (τ i),y' (σ (τ i))}:Finset (Fin n))={x' (τ j),y' (σ (τ j))}:=(by rw [<- W,<- h2];exact Q7 (·∩U) v6);have hm:x' (τ i)∈({x' (τ j),y' (σ (τ j))}:Finset (Fin n)):=V▸by simp
   simp only [Q0,Q] at hm
   exact τ.injective (H (hm.resolve_right (vx _ _))))]
  decide
 have ge:#vo=2:=Q6 (vg eA 1 2 (by decide) vu);have kr:#(univ.biUnion C)=13:=(by rw [QI g9,Fin.sum_univ_six];change #vp+#vo+#km+#kl+#kk+#kj=13;omega);have kb:univ.biUnion C=LU:=QC (Z6 λd _=>vv d) (by rw [kr,k]);have he:∀X:LU,∃d:Fin 6,X.1∈C d:=λX=>by
  have hX:X.1∈univ.biUnion C:=(by rw [kb];exact X.2);obtain⟨d,_,hd⟩:=Z0 hX;exact⟨d,hd⟩
 let cU:LU->Fin 6:=λX=>(he X).choose
 have v8:∀X:LU,∀d:Fin 6,cU X=d↔X.1∈C d:=λX d=>⟨λh=>h▸(he X).choose_spec,λh=>by
   by_contra Z;exact Q8 (k5 (cU X) d Z) (he X).choose_spec h⟩
 have vk:∀d:Fin 6,#(LU.attach.filter (λX=>cU X=d))=#(C d):=λd=>by
  have v6:(LU.attach.filter (λX=>cU X=d)).image Subtype.val=C d:=(by ext a;simp only [Z4,Qp,QH,Z2];exact⟨λ⟨X,hX,hEq⟩=>hEq▸(v8 X d).mp hX,λha=>⟨⟨a,vv d ha⟩,(v8 ⟨a,vv d ha⟩ d).mpr ha,rfl⟩⟩);rw [<- v6,QJ _ Subtype.val_injective]
 refine⟨cU,λX Y Z hmeet hcol=>?_,λd=>?_,?_⟩
 {exact ZT.mpr hmeet (kh (cU X) X.1 ((v8 X (cU X)).mp rfl) Y.1 ((v8 Y (cU X)).mp hcol.symm) (λh=>Z (Q4 h)))}
 {
 have gj:2<=#(C d):=by
  fin_cases d
  {change 2<=#vp;omega};{change 2<=#vo;omega};{change 2<=#km;omega};{change 2<=#kl;omega};{change 2<=#kk;omega};{change 2<=#kj;omega}
 calc 4<=2*#(LU.attach.filter (λX=>cU X=d)):=by rw [vk d];omega
   _=∑_X∈LU.attach.filter (λX=>cU X=d),2:=by rw [Qi,Qj,Qn]
   _<=_:=QB λX _=>(I X.2).2}
 {
 calc 6=2*#(LU.attach.filter (λX=>cU X=0)):=by rw [vk 0];change 6=2*#vp;omega
   _=∑_X∈LU.attach.filter (λX=>cU X=0),2:=by rw [Qi,Qj,Qn]
   _<=_:=QB λX _=>(I X.2).2}
theorem Je {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (k:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (g:#(univ\b)=6) :
 let LU:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));
 (∃cU:LU->Fin 6,∀A B:LU,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B)\/(#LU=7/\(∀a∈LU,#(a∩(univ\b))<=3)/\∀a₁∈LU,∀a₂∈LU,(a₁∩a₂).Nonempty):=by
 intro LU;let U:=univ\b
 by_cases v1:#LU<=6
 {
 left;let e:LU≃Fin #LU:=LU.equivFin
 exact⟨λA=>Fin.castLE v1 (e A),λA B D _ E=>D (e.injective (Fin.ext (by simpa using Q7 Fin.val E)))⟩}
 have s:=PM.Wn L b k d f;dsimp only at s;rw [g] at s;change ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=6*(6 - 1) at s;have v2:∀a∈LU,#(a∩U)<=4:=by
  intro a p;by_contra ve;have vb:5<=#(a∩U):=(by omega);have vf:20<=#(a∩U)*(#(a∩U) - 1):=by
   have:4<=#(a∩U) - 1:=(by omega)
   calc 20=5*4:=by norm_num
     _<=#(a∩U)*(#(a∩U) - 1):=Nat.mul_le_mul vb this
  have v7:2*#(LU.erase a)<=∑e∈LU.erase a,#(e∩U)*(#(e∩U) - 1):=by
   calc 2*#(LU.erase a)=∑_e∈LU.erase a,2:=by rw [Qi,Qj,Qn]
     _<=∑e∈LU.erase a,#(e∩U)*(#(e∩U) - 1):=QB λe he=>by
         have N:2<=#(e∩U):=(I (O he).2).2;have:1<=#(e∩U) - 1:=by omega
         calc 2=2*1:=by omega
           _<=#(e∩U)*(#(e∩U) - 1):=Nat.mul_le_mul N this
  have vg:=Zt LU (λe=>#(e∩U)*(#(e∩U) - 1)) p;have vh:=W0 p;omega
 by_cases w:∃q∈LU,#(q∩U)=4
 {
 left;obtain⟨q,V,F⟩:=w;obtain⟨c5,v9⟩:=J9 L b k d f g q V F;refine⟨λA=>if h:A.1=q then 5 else ⟨(c5 ⟨A.1,Qf ⟨h,A.2⟩⟩).1,by have:=(c5 ⟨A.1,Qf ⟨h,A.2⟩⟩).isLt;omega⟩,?_⟩;intro A B D T o;dsimp only at o
 by_cases hA:A.1=q<;>by_cases Z:B.1=q;{exact D (Q4 (hA.trans Z.symm))};{rw [Qk hA,QD Z] at o;have hv:=Q7 Fin.val o;dsimp only at hv;have:=(c5 ⟨B.1,Qf ⟨Z,B.2⟩⟩).isLt;omega};{rw [QD hA,Qk Z] at o;have hv:=Q7 Fin.val o;dsimp only at hv;have:=(c5 ⟨A.1,Qf ⟨hA,A.2⟩⟩).isLt;omega}
 {
 rw [QD hA,QD Z] at o;exact v9 ⟨A.1,Qf ⟨hA,A.2⟩⟩ ⟨B.1,Qf ⟨Z,B.2⟩⟩
  (λh=>D (Q4 (by injection h))) T
  (Fin.ext (by have:=Q7 Fin.val o;dsimp only at this;exact this))}}
 push Not at w;have m:∀a∈LU,#(a∩U)<=3:=λa p=>by have:=v2 a p;have:=w a p;omega
 let u:=LU.filter (λa=>#(a∩U)=3);let P:=LU.filter (λa=>#(a∩U)=2);have v:LU=u∪P:=by
  ext a;simp only [u,P,QT,Qp];constructor
  {intro p;have N:2<=#(a∩U):=(I p).2;have h3:=m a p;have vc:#(a∩U)=3\/#(a∩U)=2:=(by omega);rcases vc with h|h<;>[exact Or.inl ⟨p,h⟩;exact Or.inr ⟨p,h⟩]};{rintro (⟨p,_⟩|⟨p,_⟩)<;>exact p}
 have C:Disjoint u P:=QA λa h1 N=>by
  have c1:=(I h1).2;have c2:=(I N).2;omega
 have l:#LU=#u+#P:=(by rw [v,QN C]);have v6:6*#u+2*#P=30:=by
  rw [v,Zn C] at s;have s3:∑a∈u,#(a∩U)*(#(a∩U) - 1)=6*#u:=by
   have ht:∀a∈u,#(a∩U)*(#(a∩U) - 1)=6:=λa p=>by rw [(I p).2]
   rw [Qu rfl ht,Qi,Qj,Qn]
  have s2:∑a∈P,#(a∩U)*(#(a∩U) - 1)=2*#P:=by
   have ht:∀a∈P,#(a∩U)*(#(a∩U) - 1)=2:=λa p=>by rw [(I p).2]
   rw [Qu rfl ht,Qi,Qj,Qn]
  omega
 have v4:#u<=4:=(by omega)
 by_cases h0:#u=0
 {
 left;have W:∀a∈LU,#(a∩U)=2:=λa p=>by
  have v8:a∉u:=(by rw [ZC h0];exact Ql _);have N:2<=#(a∩U):=(I p).2;have h3:=m a p;by_contra vd;exact v8 (J ⟨p,by omega⟩)
 exact(J7 L b k d f g W).imp λcU hc=>hc.1}
 {
 by_cases h1:#u=1;{left;obtain⟨A,Y⟩:=Qr h1;exact(Jd L b k d f g m A Y (by dsimp only [LU] at l;omega)).imp λcU hc=>hc.1}
 {
 by_cases N:#u=2
 {
 left;obtain⟨A,B,v5,t⟩:=QX N
 by_cases hd:Disjoint (A∩U) (B∩U);{exact Jb L b k d f g m A B t v5 hd (by dsimp only [LU] at l;omega)}
 {
 exact Jc L b k d f g m A B t v5
  (Zr hd) (by dsimp only [LU] at l;omega)}}
 {
 by_cases h3:#u=3;{left;exact Ja L b k d f g m h3 (by dsimp only [LU] at l;omega)}
 {
 have M:#LU=7:=(by omega)
 by_cases r:∃a₁∈LU,∃a₂∈LU,a₁≠a₂/\Disjoint a₁ a₂
 {
 left;obtain⟨a₁,X,a₂,v3,S,H⟩:=r;refine Ww LU (λ_:Fin 1=>{a₁,a₂})
  (λ_ z G=>by simp only [Q0,Q] at G;rcases G with rfl|rfl<;>assumption)
  (λi j hij=>(hij (Subsingleton.elim i j)).elim)
  (λ_ x hx y hy hxy=>by
   simp only [Q0,Q] at hx hy
   rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>first|exact(hxy rfl).elim|exact H|exact H.symm)
  ?_
 have va:(univ.biUnion (λ_:Fin 1=>({a₁,a₂}:Finset (Finset (Fin n)))))={a₁,a₂}:=(by ext z;simp);have v0:({a₁,a₂}:Finset (Finset (Fin n)))⊆LU:=λz G=>by
  simp only [Q0,Q] at G;rcases G with rfl|rfl<;>assumption
 rw [va,Qh v0,M,Q6 S]}
 {
 right;refine⟨M,m,λa₁ X a₂ v3=>?_⟩
 by_cases E:a₁=a₂;{subst E;have N:2<=#(a₁∩U):=(I X).2;obtain⟨z,G⟩:=Qb (by omega:0<#(a₁∩U));exact⟨z,R ⟨(K G).1,(K G).1⟩⟩}
 {push Not at r;exact Zr (r a₁ X a₂ v3 E)}}}}}}
theorem Jf {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (o:b∈L) (k:∀a∈L,2<=#a) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (l:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (g:#(univ\b)=6) (v:4<=#b) (m:#((L.erase b).filter (λa=>2<=#(a∩(univ\b))))=7) (r:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (u:∀a₁∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),∀a₂∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),(a₁∩a₂).Nonempty) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;let LU:=(L.erase b).filter (λa=>2<=#(a∩U));change #LU=7 at m;change ∀a∈LU,#(a∩U)<=3 at r;change ∀a₁∈LU,∀a₂∈LU,(a₁∩a₂).Nonempty at u;have tj:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega);have tc:#b+6=n:=(by rw [<- g];exact tj);let L3:=LU.filter (λa=>#(a∩U)=3);let L2:=LU.filter (λa=>#(a∩U)=2);have vk:LU=L3∪L2:=by
  ext a;simp only [L3,L2,QT,Qp];refine⟨λha=>?_,λh=>by rcases h with ⟨ha,_⟩|⟨ha,_⟩<;>exact ha⟩;have Y:=(I ha).2;have h3:=r a ha;dsimp only [U] at Y h3 ⊢
  by_cases he:#(a∩(univ\b))=3;{exact Or.inl ⟨ha,he⟩};{exact Or.inr ⟨ha,by omega⟩}
 have vl:Disjoint L3 L2:=QA λa h1 Y=>by
  have:=(I h1).2;have:=(I Y).2;omega
 have v3:=PM.Wn L b o d l;dsimp only at v3;rw [g] at v3;change ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=6*(6 - 1) at v3;have hh:#L3=4/\#L2=3:=by
  have hc:#L3+#L2=7:=(by rw [<- QN vl,<- vk];exact m);have hs:6*#L3+2*#L2=30:=by
   rw [vk,Zn vl] at v3;have s3:∑a∈L3,#(a∩U)*(#(a∩U) - 1)=6*#L3:=by
    calc _=∑_a∈L3,6:=Qu rfl λa ha=>by rw [(I ha).2]
      _=6*#L3:=by rw [Qi,Qj,Qn]
   have s2:∑a∈L2,#(a∩U)*(#(a∩U) - 1)=2*#L2:=by
    calc _=∑_a∈L2,2:=Qu rfl λa ha=>by rw [(I ha).2]
      _=2*#L2:=by rw [Qi,Qj,Qn]
   omega
  omega
 have vi:∑a∈LU,#(a∩U)=18:=by
  rw [vk,Zn vl];have s3:∑a∈L3,#(a∩U)=3*#L3:=by
   calc _=∑_a∈L3,3:=Qu rfl λa ha=>(I ha).2
     _=3*#L3:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa ha=>(I ha).2
     _=2*#L2:=by rw [Qi,Qj,Qn]
  omega
 have hg:∀y∈U,2*#(L3.filter (λa=>y∈a))+#(L2.filter (λa=>y∈a))=5:=by
  intro y hy;let Sy:=LU.filter (λa=>y∈a);have kg:Sy.biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Sy,Za,Qp,Zi,QV];constructor
   {rintro⟨a,_,hi,_,hu⟩;exact⟨hi,hu⟩}
   {
 rintro⟨hi,hu⟩;obtain⟨e,th,gn,t2⟩:=l y z hi.symm;have tg:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸gn) hy;have C:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
  simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
 exact⟨e,⟨J ⟨Qf ⟨tg,th⟩,(Q6 hi.symm).symm▸Q1 C⟩,gn⟩,hi,t2,hu⟩}
  have gd:(Sy:Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a₁ h1 a₂ Y H;change Disjoint _ _;rw [Qm];intro z gm t3;have hi:=(O gm).1;have C:({y,z}:Finset (Fin n))⊆a₁∩a₂:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I Y).2⟩};{exact R ⟨(K (O gm).2).1,(K (O t3).2).1⟩}
   have tv:=d a₁ (O (I (I h1).1).1).2
    a₂ (O (I (I Y).1).1).2 H
   have kw:2<=#(a₁∩a₂):=(Q6 hi.symm).symm▸Q1 C;omega
  have kf:#(U.erase y)=∑a∈Sy,#((a∩U).erase y):=(by rw [<- kg,QI gd]);rw [Q9 hy,g] at kf;have kt:Sy=L3.filter (λa=>y∈a)∪L2.filter (λa=>y∈a):=(by dsimp only [Sy];rw [vk,filter_union]);have ku:Disjoint (L3.filter (λa=>y∈a)) (L2.filter (λa=>y∈a)):=vl.mono (Qc _ _) (Qc _ _);rw [kt,Zn ku] at kf;have s3:∑a∈L3.filter (λa=>y∈a),#((a∩U).erase y)=2*#(L3.filter (λa=>y∈a)):=by
   calc _=∑_a∈L3.filter (λa=>y∈a),2:=Qu rfl λa ha=>by
         rw [Q9 (R ⟨(I ha).2,hy⟩),
           (I (I ha).1).2]
     _=2*#(L3.filter (λa=>y∈a)):=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2.filter (λa=>y∈a),#((a∩U).erase y)=#(L2.filter (λa=>y∈a)):=by
   calc _=∑_a∈L2.filter (λa=>y∈a),1:=Qu rfl λa ha=>by
         rw [Q9 (R ⟨(I ha).2,hy⟩),
           (I (I ha).1).2]
     _=#(L2.filter (λa=>y∈a)):=by simp
  omega
 have gu:∑y∈U,#(L3.filter (λa=>y∈a))=12:=by
  have h1:∑y∈U,#(L3.filter (λa=>y∈a))=∑y∈U,∑a∈L3,if y∈a then 1 else 0:=Qu rfl λy _=>by rw [W2]
  rw [h1,sum_comm]
  calc ∑a∈L3,∑y∈U,(if y∈a then 1 else 0)
      = ∑a∈L3,#(a∩U):=Qu rfl λa _=>by
          rw [<- W2];apply Q7 card;ext y;simp [and_comm]
    _=∑_a∈L3,3:=Qu rfl λa ha=>(I ha).2
    _=12:=by rw [Qi,Qj,hh.1]
 have X:∀y∈U,#(L3.filter (λa=>y∈a))=2/\#(L2.filter (λa=>y∈a))=1:=by
  intro y hy;have vn:∀z∈U,#(L3.filter (λa=>z∈a))<=2:=λz hz=>by have:=hg z hz;omega
  have Y:#(L3.filter (λa=>y∈a))=2:=by
   by_contra H;have td:#(L3.filter (λa=>y∈a))<2:=(by have:=vn y hy;omega);have k6:∑z∈U,#(L3.filter (λa=>z∈a)) < ∑_z∈U,2:=sum_lt_sum vn ⟨y,hy,td⟩;rw [Qi,Qj,g] at k6;omega
  have:=hg y hy;exact⟨Y,by omega⟩
 have vr:∀P∈L2,∀vQ∈L2,P≠vQ->Disjoint (P∩U) (vQ∩U):=by
  intro P hP vQ hQ H;rw [Qm];intro y gq t4;have v8:=(K gq).2;have C:({P,vQ}:Finset (Finset (Fin n)))⊆L2.filter (λa=>y∈a):=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact J ⟨hP,(K gq).1⟩};{exact J ⟨hQ,(K t4).1⟩}
  have kw:2<=#(L2.filter (λa=>y∈a)):=(Q6 H).symm▸Q1 C;have:=(X y v8).2;omega
 obtain⟨v4,vu,vx,kj,gy⟩:∃v4∈L2,∃vx∈L2,v4≠vx:=by
  obtain⟨v4,vu⟩:=Qb (by omega:0<#L2);obtain⟨vx,kj⟩:=Qb (by rw [Q9 vu,hh.2];decide:0<#(L2.erase v4));exact⟨v4,vu,vx,Q5 kj,(O kj).1.symm⟩
 obtain⟨S,vd⟩:=u v4 (I vu).1 vx (I kj).1;have vb:S∈b:=by
  by_contra gb;have ky:S∈U:=Qg ⟨Qd _,gb⟩;exact Q8 (vr v4 vu vx kj gy)
   (R ⟨(K vd).1,ky⟩)
   (R ⟨(K vd).2,ky⟩)
 have h4:∀P∈L2,S∈P:=by
  intro P hP
  by_cases h0:P=v4;{exact h0▸(K vd).1}
  {
 obtain⟨h9,vh⟩:=u v4 (I vu).1 P (I hP).1;have vz:h9∈b:=by
  by_contra gb;have kx:h9∈U:=Qg ⟨Qd _,gb⟩;exact Q8 (vr v4 vu P hP (Ne.symm h0))
   (R ⟨(K vh).1,kx⟩)
   (R ⟨(K vh).2,kx⟩)
 have C:({S,h9}:Finset (Fin n))⊆v4∩b:=λz hz=>by
  simp only [Q0,Q] at hz;rcases hz with rfl|rfl
  {exact R ⟨(K vd).1,vb⟩};{exact R ⟨(K vh).1,vz⟩}
 have k9:=d v4 (O (I (I vu).1).1).2
  b o (O (I (I vu).1).1).1
 have v6:S=h9:=(by by_contra H;have:2<=#(v4∩b):=(Q6 H).symm▸Q1 C;omega);exact v6▸(K vh).2}
 have hr:∀D∈L3,∀V∈L3,D≠V->(D∩U∩(V∩U)).Nonempty:=by
  intro D h1 V Y H;by_contra hk;have ti:Disjoint (D∩U) (V∩U):=ZH (ZX.mp hk);have g7:(D∩U)∪(V∩U)=U:=QC
   (QY Qt Qt)
   (by rw [QN ti,(I h1).2,(I Y).2,g])
  obtain⟨vs,hm⟩:=Qb (by
   rw [Q9 (Qf ⟨H.symm,Y⟩),Q9 h1,hh.1];decide :
   0<#((L3.erase D).erase V))
  have h6:=Q5 (Q5 hm);have tr:vs≠D:=(O (O hm).2).1;have tq:vs≠V:=(O hm).1;have C:vs∩U⊆(vs∩D)∪(vs∩V):=λz hz=>by
   have hu:=(K hz).2;rw [<- g7,QT] at hu;rcases hu with h|h
   {exact QU _ (R ⟨(K hz).1,(K h).1⟩)};{exact Z3 _ (R ⟨(K hz).1,(K h).1⟩)}
  have gf:=d vs (O (I (I h6).1).1).2
   D (O (I (I h1).1).1).2 tr
  have ge:=d vs (O (I (I h6).1).1).2
   V (O (I (I Y).1).1).2 tq
  have vn:=(Q1 C).trans (Zk _ _);rw [(I h6).2] at vn;omega
 have vm:∀T∈L3,S∉T:=by
  intro T hT gt;obtain⟨y,hy⟩:=Qb (by rw [(I hT).2];decide:0<#(T∩U));have v8:=(K hy).2;obtain⟨P,hP⟩:=Qb (by rw [(X y v8).2];decide:0<#(L2.filter (λa=>y∈a)));have k1:=(I hP).1;have tm:T≠P:=λh=>Q8 vl hT (h▸k1);have kq:S≠y:=λh=>Q8 (QL:Disjoint b U) vb (h▸v8);have C:({S,y}:Finset (Fin n))⊆T∩P:=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨gt,h4 P k1⟩};{exact R ⟨(K hy).1,(I hP).2⟩}
  have h1:=d T (O (I (I hT).1).1).2
   P (O (I (I k1).1).1).2 tm
  have Y:2<=#(T∩P):=(Q6 kq).symm▸Q1 C;omega
 have vq:∀D∈L3,∀V∈L3,D≠V->Disjoint (D∩b) (V∩b):=by
  intro D h1 V Y H;rw [Qm];intro x gs t5;obtain⟨y,hy⟩:=hr D h1 V Y H;have v8:=(K (K hy).1).2;have g3:x≠y:=λh=>Q8 (QL:Disjoint b U) (K gs).2 (h▸v8);have C:({x,y}:Finset (Fin n))⊆D∩V:=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨(K gs).1,(K t5).1⟩};{exact R ⟨(K (K hy).1).1,(K (K hy).2).1⟩}
  have k9:=d D (O (I (I h1).1).1).2
   V (O (I (I Y).1).1).2 H
  have kw:2<=#(D∩V):=(Q6 g3).symm▸Q1 C;omega
 let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);have v5:∀a∈LU,∀x∈a∩b,∀y∈a∩U,(x,y)∉G:=by
  intro a ha x hx y hy hG;have g3:x≠y:=λh=>Q8 (QL:Disjoint b U)
   (K hx).2 (h▸(K hy).2)
  have C:({x,y}:Finset (Fin n))⊆a∩{x,y}:=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨(K hx).1,by simp⟩};{exact R ⟨(K hy).1,by simp⟩}
  have H:a≠({x,y}:Finset (Fin n)):=by
   intro v6;have Y:=(I ha).2;have g9:a∩U⊆{y}:=λz hz=>by
    rw [v6] at hz;simp only [QV,Q0,Q] at hz;rcases hz.1 with rfl|rfl
    {exact(Q8 (QL:Disjoint b U) (K hx).2 hz.2).elim};{exact Qe z}
   have:=Q1 g9;rw [Zd] at this;omega
  have k9:=d a (O (I ha).1).2 {x,y} (I hG).2 H;have kw:2<=#(a∩{x,y}):=(Q6 g3).symm▸Q1 C;omega
 have va:∀y∈U,(S,y)∉G:=λy hy=>by
  obtain⟨P,hP⟩:=Qb (by rw [(X y hy).2];decide:0<#(L2.filter (λa=>y∈a)));have k1:=(I hP).1;exact v5 P (I k1).1 S (R ⟨h4 P k1,vb⟩)
   y (R ⟨(I hP).2,hy⟩)
 let v0:=b.filter (λx=>∀a∈LU,x∉a);have km:v0⊆b.erase S:=λx hx=>Qf ⟨λh=>(I hx).2 v4 (I vu).1 (h▸(K vd).1),(I hx).1⟩;have gl:#v0<=#b - 1:=by
  calc #v0<=#(b.erase S):=Q1 km
    _=#b - 1:=Q9 vb
 have hd:∀x∈b,x≠S->x∉v0->∃T∈L3,x∈T:=by
  intro x ve H vy;have te:∃a∈LU,x∈a:=(by by_contra hk;push Not at hk;exact vy (J ⟨ve,hk⟩));obtain⟨a,g1,gr⟩:=te;rw [vk,QT] at g1;rcases g1 with h3|Y
  {exact⟨a,h3,gr⟩}
  {
 exfalso;have C:({x,S}:Finset (Fin n))⊆a∩b:=λz hz=>by
  simp only [Q0,Q] at hz;rcases hz with rfl|rfl
  {exact R ⟨gr,ve⟩};{exact R ⟨h4 a Y,vb⟩}
 have k9:=d a (O (I (I Y).1).1).2
  b o (O (I (I Y).1).1).1
 have kw:2<=#(a∩b):=(Q6 H).symm▸Q1 C;omega}
 have vw:∀x∈b,∀T∈L3,x∈T->#(G.filter (λe=>e.1=x))<=3:=by
  intro x ve T hT g6;have C:(G.filter (λe=>e.1=x)).image Qv⊆U\(T∩U):=λy hy=>by
   obtain⟨e,he,rfl⟩:=Q2 hy;obtain⟨vf,rfl⟩:=I he;have v8:=(Qs (I vf).1).2;exact Qg ⟨v8,λg2=>v5 T (I hT).1 e.1 (R ⟨g6,ve⟩) e.2 g2 vf⟩
  have W:QR Qv (G.filter (λe=>e.1=x):Set (Fin n×Fin n)):=λp1 h1 p2 Y h=>Qo ((I h1).2.trans (I Y).2.symm) h
  calc #(G.filter (λe=>e.1=x))
      = #((G.filter (λe=>e.1=x)).image Qv):=(QF W).symm
    _<=#(U\(T∩U)):=Q1 C
    _=3:=by rw [Qh Qt,g,(I hT).2]
 have kc:∀y∈U,#(G.filter (λe=>e.2=y))<=#b - 1:=by
  intro y hy;have C:(G.filter (λe=>e.2=y)).image Qq⊆b.erase S:=λx hx=>by
   obtain⟨e,he,rfl⟩:=Q2 hx;obtain⟨vf,rfl⟩:=I he;have ve:=(Qs (I vf).1).1;exact Qf ⟨λh=>va e.2 hy (by rw [<- h];exact vf),ve⟩
  have W:QR Qq (G.filter (λe=>e.2=y):Set (Fin n×Fin n)):=λp1 h1 p2 Y h=>Qo h ((I h1).2.trans (I Y).2.symm)
  calc #(G.filter (λe=>e.2=y))
      = #((G.filter (λe=>e.2=y)).image Qq):=(QF W).symm
    _<=#(b.erase S):=Q1 C
    _=#b - 1:=Q9 vb
 have kl:#(LU\∅)=7:=(by simp [m]);let e7:↑(LU\∅)≃Fin 7:=Fintype.equivFinOfCardEq (by rw [Z8];exact kl);have v2:∀A B:↑(LU\∅),A≠B->(A.1∩B.1).Nonempty->e7 A≠e7 B:=λA B H _ v6=>H (e7.injective v6)
 by_cases tk:8<=#b
 {
 exact NB.Wj L b o k d l ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ⟨e7,v2⟩ tk}
 by_cases tl:#b=7
 {
 refine PM.Wu L b o k d l ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  e7 v2 tl.symm (by omega) ?_
 dsimp only;have vg:=PM.Wt L b ∅ e7 v2;dsimp only at vg;rw [g] at vg;have t6:∑a∈LU\∅,#(a∩U)=18:=(by rw [Zf];exact vi);change _+∑a∈LU\∅,#(a∩U)=7*6 at vg;change #v0<=_;omega}
 by_cases tu:#b=6
 {
 refine PM.Wv L b o k d l ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  e7 v2 (by omega) (by omega) (λc=>⟨e7.symm c,e7.apply_symm_apply c⟩) ?_
 dsimp only;have vg:=PM.Wt L b ∅ e7 v2;dsimp only at vg;rw [g] at vg;have t6:∑a∈LU\∅,#(a∩U)=18:=(by rw [Zf];exact vi);let Sl:=((univ:Finset (Fin 7))×ˢU).filter (λcy=>∀A:↑(LU\∅),e7 A=cy.1->cy.2∉A.1);have tn:#Sl=24:=(by change #Sl+∑a∈LU\∅,#(a∩U)=7*6 at vg;omega);refine⟨by change 2*#v0<=#Sl;omega,λc=>?_,λy=>?_⟩
 {
 change #(Sl.filter (·.1=c))<=#Sl - #v0;have vn:#(Sl.filter (·.1=c))<=6:=by
  have W:QR Qv (Sl.filter (·.1=c):Set (Fin 7×Fin n)):=λp1 h1 p2 Y h=>Qo ((I h1).2.trans (I Y).2.symm) h
  calc _=#((Sl.filter (·.1=c)).image Qv):=(QF W).symm
    _<=#U:=Q1 λz hz=>by
        obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).2
    _=6:=g
 omega}
 {
 change #(Sl.filter (·.2=y))<=#Sl - #v0;have vn:#(Sl.filter (·.2=y))<=7:=by
  have W:QR Qq (Sl.filter (·.2=y):Set (Fin 7×Fin n)):=λp1 h1 p2 Y h=>Qo h ((I h1).2.trans (I Y).2.symm)
  calc _=#((Sl.filter (·.2=y)).image Qq):=(QF W).symm
    _<=#(univ:Finset (Fin 7)):=Q1 (QS _)
    _=7:=by decide
 omega}}
 by_cases gx:#b=5
 {
 by_cases hf:∃E∈L3,Disjoint E b
 {
 obtain⟨E,kh,hn⟩:=hf;have vc:E∈LU:=(I kh).1;have ho:#(LU\{E})=6:=(by rw [Qh (Z9 vc),m,Zd]);let e6:↑(LU\{E})≃Fin 6:=Fintype.equivFinOfCardEq (by rw [Z8];exact ho);have v9:∀A B:↑(LU\{E}),A≠B->(A.1∩B.1).Nonempty->e6 A≠e6 B:=λA B H _ v6=>H (e6.injective v6);refine PM.Wv L b o k d l {E}
  (Z9 vc)
  (λa ha=>(Qx ha)▸hn)
  (λa1 h1 a2 Y H=>(H ((Qx h1).trans (Qx Y).symm)).elim)
  e6 v9 (by omega) (by omega) (λc=>⟨e6.symm c,e6.apply_symm_apply c⟩) ?_
 dsimp only;have vg:=PM.Wt L b {E} e6 v9;dsimp only at vg;rw [g] at vg;have g8:∑a∈LU\{E},#(a∩U)=15:=(by have ga:=Zv (Z9 vc) (f:=λa=>#(a∩U));rw [ZS,(I kh).2,vi] at ga;omega);let Sl:=((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:↑(LU\{E}),e6 A=cy.1->cy.2∉A.1);have ki:#Sl=21:=(by change #Sl+∑a∈LU\{E},#(a∩U)=6*6 at vg;omega);refine⟨by change 2*#v0<=#Sl;omega,λc=>?_,λy=>?_⟩
 {
 change #(Sl.filter (·.1=c))<=#Sl - #v0;have vn:#(Sl.filter (·.1=c))<=6:=by
  have W:QR Qv (Sl.filter (·.1=c):Set (Fin 6×Fin n)):=λp1 h1 p2 Y h=>Qo ((I h1).2.trans (I Y).2.symm) h
  calc _=#((Sl.filter (·.1=c)).image Qv):=(QF W).symm
    _<=#U:=Q1 λz hz=>by
        obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).2
    _=6:=g
 omega}
 {
 change #(Sl.filter (·.2=y))<=#Sl - #v0;have vn:#(Sl.filter (·.2=y))<=6:=by
  have W:QR Qq (Sl.filter (·.2=y):Set (Fin 6×Fin n)):=λp1 h1 p2 Y h=>Qo h ((I h1).2.trans (I Y).2.symm)
  calc _=#((Sl.filter (·.2=y)).image Qq):=(QF W).symm
    _<=#(univ:Finset (Fin 6)):=Q1 (QS _)
    _=6:=by decide
 omega}}
 {
 push Not at hf;have vp:∀T∈L3,∃x∈b.erase S,x∈T:=λT hT=>by
  obtain⟨x,hx⟩:=Zr (hf T hT);exact⟨x,Qf ⟨λh=>vm T hT (h▸(K hx).1),(K hx).2⟩,(K hx).1⟩
 let f:L3->Fin n:=λT=>(vp T.1 T.2).choose;have v1:∀T:L3,f T∈b.erase S/\f T∈T.1:=λT=>(vp T.1 T.2).choose_spec;have h5:QP f:=λD V v6=>by
  by_contra H;exact Q8 (vq D.1 D.2 V.1 V.2 (λh=>H (Q4 h)))
   (R ⟨(v1 D).2,(O (v1 D).1).2⟩)
   (R ⟨v6▸(v1 V).2,(O (v1 D).1).2⟩)
 have kr:univ.image f=b.erase S:=QC
  (λx hx=>by obtain⟨T,_,rfl⟩:=Q2 hx;exact(v1 T).1)
  (by rw [QJ _ h5,QO,Z8,hh.1,Q9 vb,gx])
 refine NB.Wh L b o k d ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  e7 v2 (by omega) (λ_=>∅) (λ_=>Zb _)
  (λ_ _ h=>(Ql _ h).elim) (λ_ _ h=>(Ql _ h).elim)
  (λ_ _ _=>disjoint_empty_left _) ?_ ?_
 {
 intro x ve;have kg:(univ.biUnion (λ_:Fin 7=>(∅:Finset (Fin n×Fin n))))=∅:=Zs λe he=>by obtain⟨_,_,h⟩:=Z0 he;exact Ql _ h
 rw [kg,Zf];change #(G.filter (λe=>e.1=x))<=n - 1 - 7
 by_cases k5:x=S
 {
 subst k5;have h0:G.filter (λe=>e.1=x)=∅:=Zs λe he=>by
  obtain⟨vf,rfl⟩:=I he;exact va e.2 (Qs (I vf).1).2 vf
 rw [h0,ZI];omega}
 {have g4:x∈univ.image f:=kr.symm▸Qf ⟨k5,ve⟩;obtain⟨T,_,rfl⟩:=Q2 g4;have:=vw (f T) ve T.1 T.2 (v1 T).2;omega}}
 {
 intro y hy;have kg:(univ.biUnion (λ_:Fin 7=>(∅:Finset (Fin n×Fin n))))=∅:=Zs λe he=>by obtain⟨_,_,h⟩:=Z0 he;exact Ql _ h
 rw [kg,Zf];change #(G.filter (λe=>e.2=y))<=n - 1 - 7;obtain⟨T,hT⟩:=Qb (by rw [(X y hy).1];decide:0<#(L3.filter (λa=>y∈a)));have h6:=(I hT).1;have g2:=(I hT).2;let x1:=f ⟨T,h6⟩;have ko:x1≠S:=(O (v1 ⟨T,h6⟩).1).1;have vz:x1∈b:=(O (v1 ⟨T,h6⟩).1).2;have kp:(x1,y)∉G:=v5 T (I h6).1 x1
  (R ⟨(v1 ⟨T,h6⟩).2,vz⟩) y (R ⟨g2,hy⟩)
 have C:(G.filter (λe=>e.2=y)).image Qq⊆(b.erase S).erase x1:=λx hx=>by
  obtain⟨e,he,rfl⟩:=Q2 hx;obtain⟨vf,rfl⟩:=I he;have ve:=(Qs (I vf).1).1;exact Qf ⟨λh=>kp (by rw [<- h];exact vf),Qf ⟨λh=>va e.2 hy (by rw [<- h];exact vf),ve⟩⟩
 have W:QR Qq (G.filter (λe=>e.2=y):Set (Fin n×Fin n)):=λp1 h1 p2 Y h=>Qo h ((I h1).2.trans (I Y).2.symm)
 calc #(G.filter (λe=>e.2=y))
     = #((G.filter (λe=>e.2=y)).image Qq):=(QF W).symm
   _<=#((b.erase S).erase x1):=Q1 C
   _=3:=by rw [Q9 (Qf ⟨ko,vz⟩),Q9 vb,gx]
   _<=n - 1 - 7:=by omega}}}
 have ks:#b=4:=(by omega);have hf:∃E∈L3,Disjoint E b:=by
  by_contra hk;push Not at hk;have vp:∀T∈L3,∃x∈b.erase S,x∈T:=λT hT=>by
   obtain⟨x,hx⟩:=Zr (hk T hT);exact⟨x,Qf ⟨λh=>vm T hT (h▸(K hx).1),(K hx).2⟩,(K hx).1⟩
  let f:L3->Fin n:=λT=>(vp T.1 T.2).choose;have h5:QP f:=λD V v6=>by
   by_contra H;have h1:=(vp D.1 D.2).choose_spec;have Y:=(vp V.1 V.2).choose_spec;exact Q8 (vq D.1 D.2 V.1 V.2 (λh=>H (Q4 h)))
    (R ⟨h1.2,(O h1.1).2⟩)
    (R ⟨by dsimp only [f] at v6;rw [v6];exact Y.2,(O h1.1).2⟩)
  have vn:=Q1 (s:=univ.image f) (t:=b.erase S)
   (λx hx=>by obtain⟨T,_,rfl⟩:=Q2 hx;exact(vp T.1 T.2).choose_spec.1)
  rw [QJ _ h5,QO,Z8,hh.1,Q9 vb,ks] at vn;omega
 obtain⟨E,kh,hn⟩:=hf;have vc:E∈LU:=(I kh).1;have ho:#(LU\{E})=6:=(by rw [Qh (Z9 vc),m,Zd]);let e6:↑(LU\{E})≃Fin 6:=Fintype.equivFinOfCardEq (by rw [Z8];exact ho);have v9:∀A B:↑(LU\{E}),A≠B->(A.1∩B.1).Nonempty->e6 A≠e6 B:=λA B H _ v6=>H (e6.injective v6);let F:=((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:↑(LU\{E}),e6 A=cy.1->cy.2∉A.1);have ki:#F=21:=by
  have vg:=PM.Wt L b {E} e6 v9;dsimp only at vg;rw [g] at vg;have g8:∑a∈LU\{E},#(a∩U)=15:=(by have ga:=Zv (Z9 vc) (f:=λa=>#(a∩U));rw [ZS,(I kh).2,vi] at ga;omega);change #F+∑a∈LU\{E},#(a∩U)=6*6 at vg;omega
 have gj:∀c:Fin 6,#(F.filter (λe=>e.1=c))<=4:=by
  intro c;have C:(F.filter (λe=>e.1=c)).image Qv⊆U\((e6.symm c).1∩U):=λy hy=>by
   obtain⟨e,he,rfl⟩:=Q2 hy;obtain⟨vt,hc⟩:=I he;have v8:=(Qs (I vt).1).2;exact Qg ⟨v8,λhyA=>(I vt).2 (e6.symm c) ((e6.apply_symm_apply c).trans hc.symm) (K hyA).1⟩
  have W:QR Qv (F.filter (λe=>e.1=c):Set (Fin 6×Fin n)):=λp1 h1 p2 Y h=>Qo ((I h1).2.trans (I Y).2.symm) h;have ts:2<=#((e6.symm c).1∩U):=(I (Q3 (e6.symm c).2).1).2
  calc #(F.filter (λe=>e.1=c))
      = #((F.filter (λe=>e.1=c)).image Qv):=(QF W).symm
    _<=#(U\((e6.symm c).1∩U)):=Q1 C
    _=6 - #((e6.symm c).1∩U):=by rw [Qh Qt,g]
    _<=4:=by omega
 have gi:∀y:Fin n,#(F.filter (λe=>e.2=y))<=4:=by
  intro y
  by_cases v8:y∈U
  {
 let kn:=(LU\{E}).filter (λa=>y∈a);have k0:2<=#kn:=by
  have h3:#(LU.filter (λa=>y∈a))=3:=by
   have v6:LU.filter (λa=>y∈a)=L3.filter (λa=>y∈a)∪L2.filter (λa=>y∈a):=(by rw [vk,filter_union]);rw [v6,QN (vl.mono (Qc _ _) (Qc _ _)),(X y v8).1,(X y v8).2]
  have C:(LU.filter (λa=>y∈a))\{E}⊆kn:=λa ha=>by
   obtain⟨h1,Y⟩:=Q3 ha;exact J ⟨Qg ⟨(I h1).1,Y⟩,(I h1).2⟩
  calc 2=3 - 1:=rfl
    _<=#((LU.filter (λa=>y∈a))\{E}):=by
        have:=le_card_sdiff {E} (LU.filter (λa=>y∈a));rw [h3,Zd] at this;exact this
    _<=#kn:=Q1 C
 let ht:Finset (Fin 6):=kn.attach.image (λa=>e6 ⟨a.1,(I a.2).1⟩);have gk:2<=#ht:=(by have W:QP (λa:kn=>e6 ⟨a.1,(I a.2).1⟩):=λa₁ a₂ h=>Q4 (by have h':=e6.injective h;injection h');rw [QJ _ W,Zm];exact k0);have C:(F.filter (λe=>e.2=y)).image Qq⊆univ\ht:=λc hc=>by
  obtain⟨e,he,rfl⟩:=Q2 hc;obtain⟨vt,vj⟩:=I he;refine Qg ⟨Qd _,λhF=>?_⟩;obtain⟨a,_,gg⟩:=Q2 hF;exact(I vt).2 ⟨a.1,(I a.2).1⟩ gg (vj.symm▸(I a.2).2)
 have W:QR Qq (F.filter (λe=>e.2=y):Set (Fin 6×Fin n)):=λp1 h1 p2 Y h=>Qo h ((I h1).2.trans (I Y).2.symm)
 calc #(F.filter (λe=>e.2=y))
     = #((F.filter (λe=>e.2=y)).image Qq):=(QF W).symm
   _<=#(univ\ht):=Q1 C
   _=6 - #ht:=by rw [Qh (QS _),QO,QZ]
   _<=4:=by omega}
  {have tf:F.filter (λe=>e.2=y)=∅:=Zs λe he=>v8 ((I he).2▸(Qs (I (I he).1).1).2);rw [tf,ZI];omega}
 obtain⟨t0,ke,kd⟩:=NB.Wc F 4 gj gi;let N:Fin 4->Finset (Fin 6×Fin n):=λi=>(F.attach.filter (λe=>t0 e=i)).image Subtype.val;have h7:∀i,N i⊆F:=λi e he=>by obtain⟨p,_,rfl⟩:=Q2 he;exact p.2
 have kk:∀i₁ i₂:Fin 4,i₁≠i₂->Disjoint (N i₁) (N i₂):=λi₁ i₂ H=>QA λe h1 Y=>by
   obtain⟨p1,vo,rfl⟩:=Q2 h1;obtain⟨p2,hj,v6⟩:=Q2 Y;have:p1=p2:=Q4 v6.symm;subst this;exact H ((I vo).2.symm.trans (I hj).2)
 have kv:∀i,#(N i)<=6:=λi=>by
  have W:QR Qq (N i:Set (Fin 6×Fin n)):=λe1 h1 e2 Y h=>by
   by_contra H;obtain⟨p1,vo,rfl⟩:=Q2 h1;obtain⟨p2,hj,rfl⟩:=Q2 Y;exact ke p1 p2 (λhp=>H (Q7 Subtype.val hp)) h
    ((I vo).2.trans (I hj).2.symm)
  calc #(N i)=#((N i).image Qq):=(QF W).symm
    _<=#(univ:Finset (Fin 6)):=Q1 (QS _)
    _=6:=by decide
 have t1:∑i:Fin 4,#(N i)=21:=by
  have gw:((univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint N:=λi _ j _ hij=>kk i j hij;rw [<- QI gw];have g7:univ.biUnion N=F:=(by ext e;simp only [N,Za,Qd,Z2,Z4,Qp,QH];exact⟨λ⟨_,p,_,hp⟩=>hp▸p.2,λhe=>⟨t0 ⟨e,he⟩,⟨e,he⟩,rfl,rfl⟩⟩);rw [g7,ki]
 have h8:∀i:Fin 4,3<=#(N i):=λi=>by
  have t7:∑j∈(univ:Finset (Fin 4)).erase i,#(N j)<=18:=by
   calc _<=∑_j∈(univ:Finset (Fin 4)).erase i,6:=QB λj _=>kv j
     _=18:=by rw [Qi,Qj,Q9 (Qd i)];decide
  have tt:=Zt (univ:Finset (Fin 4)) (λj=>#(N j)) (Qd i);omega
 let eB:v0≃Fin #v0:=v0.equivFin
 let v7:v0->Fin 4:=λx=>⟨(eB x).1,by have:=(eB x).isLt;omega⟩;have hl:QP v7:=λh9 x₂ h=>eB.injective (Fin.ext (by have hv:=Q7 Fin.val h;dsimp only [v7] at hv;exact hv));let Sx:v0->Finset (Fin 6×Fin n):=λx=>(ZZ (h8 (v7 x))).choose;have Z:∀x,Sx x⊆N (v7 x):=λx=>(ZZ (h8 (v7 x))).choose_spec.1;have gh:∀x,#(Sx x)=3:=λx=>(ZZ (h8 (v7 x))).choose_spec.2;let M:Fin 6->Finset (Fin n×Fin n):=λc=>v0.attach.biUnion λx=>((Sx x).filter (λe=>e.1=c)).image (λe=>(x.1,e.2));refine NB.Wh L b o k d {E}
  (Z9 vc)
  (λa ha=>(Qx ha)▸hn)
  (λa1 h1 a2 Y H=>(H ((Qx h1).trans (Qx Y).symm)).elim)
  e6 v9 (by omega) M ?_ ?_ ?_ ?_ ?_ ?_
 {intro c p hp;obtain⟨x,_,vo⟩:=Z0 hp;obtain⟨e,he,rfl⟩:=Q2 vo;have vt:e∈F:=h7 (v7 x) (Z x (I he).1);have vy:=I x.2;have v8:=(Qs (I vt).1).2;exact J ⟨Zc ⟨vy.1,v8⟩,PM.Wr L b o d l vy.1 v8 vy.2⟩}
 {
 intro c p1 vo p2 hj H;obtain⟨x1,_,h1⟩:=Z0 vo;obtain⟨e1,kb,rfl⟩:=Q2 h1;obtain⟨x2,_,Y⟩:=Z0 hj;obtain⟨e2,ka,rfl⟩:=Q2 Y;have g0:e1∈N (v7 x1):=Z x1 (I kb).1;have kz:e2∈N (v7 x2):=Z x2 (I ka).1;have gf:e1.1=c:=(I kb).2;have ge:e2.1=c:=(I ka).2;constructor
 {
 intro g5;have vv:x1=x2:=Q4 g5;subst vv;obtain⟨q1,k8,rfl⟩:=Q2 g0;obtain⟨q2,k7,rfl⟩:=Q2 kz
 by_cases hq:q1=q2;{exact H (by rw [hq])}
 {exact ke q1 q2 hq (gf.trans ge.symm) ((I k8).2.trans (I k7).2.symm)}}
 {
 intro vj;have gc:e1=e2:=Qo (gf.trans ge.symm) vj
 by_cases vv:x1=x2;{subst vv;exact H (Qo rfl vj)}
 {exact Q8 (kk (v7 x1) (v7 x2) (λh=>vv (hl h))) g0 (gc▸kz)}}}
 {intro c p hp;obtain⟨x,_,vo⟩:=Z0 hp;obtain⟨e,he,rfl⟩:=Q2 vo;have vt:e∈F:=h7 (v7 x) (Z x (I he).1);have hc:e.1=c:=(I he).2;exact⟨λA _ hxA=>(I x.2).2 A.1 (Q3 A.2).1 hxA,λA hAc=>(I vt).2 A (hAc.trans hc.symm)⟩};{intro c1 c2 H;rw [Qm];intro p vo hj;obtain⟨x1,_,h1⟩:=Z0 vo;obtain⟨e1,kb,rfl⟩:=Q2 h1;obtain⟨x2,_,Y⟩:=Z0 hj;obtain⟨e2,ka,v6⟩:=Q2 Y;have vv:x2=x1:=Q4 (Qa v6).1;have gp:e2.2=e1.2:=(Qa v6).2;subst vv;obtain⟨q1,k8,rfl⟩:=Q2 (Z x2 (I kb).1);obtain⟨q2,k7,rfl⟩:=Q2 (Z x2 (I ka).1);have gv:q1≠q2:=λh=>H ((I kb).2.symm.trans ((Q7 (λq:F=>q.1.1) h).trans (I ka).2));exact kd q1 q2 gv gp.symm ((I k8).2.trans (I k7).2.symm)}
 {
 intro x ve;change #((G\univ.biUnion M).filter (λe=>e.1=x))<=n - 1 - 6
 by_cases k5:x=S
 {
 subst k5;have h0:G.filter (λe=>e.1=x)=∅:=Zs λe he=>by
  obtain⟨vf,rfl⟩:=I he;exact va e.2 (Qs (I vf).1).2 vf
 have vn:=Q1 (QW (λe:Fin n×Fin n=>e.1=x) (Zo (s:=G) (t:=univ.biUnion M)));rw [h0,ZI] at vn;omega}
 {
 by_cases vy:x∈v0
 {
 let x':v0:=⟨x,vy⟩;let k4:=(Sx x').image (λe=>(x,e.2));have tp:#k4=3:=by
  have W:QR (λe:Fin 6×Fin n=>(x,e.2)) (Sx x':Set (Fin 6×Fin n)):=λe1 h1 e2 Y h=>by
   have vj:e1.2=e2.2:=(Qa h).2;by_contra H;obtain⟨q1,k8,rfl⟩:=Q2 (Z x' h1);obtain⟨q2,k7,rfl⟩:=Q2 (Z x' Y);exact kd q1 q2 (λhq=>H (Q7 Subtype.val hq)) vj
    ((I k8).2.trans (I k7).2.symm)
  rw [QF W,gh x']
 have k3:k4⊆G.filter (λe=>e.1=x):=λp hp=>by
  obtain⟨e,he,rfl⟩:=Q2 hp;have vt:=h7 (v7 x') (Z x' he);have v8:=(Qs (I vt).1).2;exact J ⟨J ⟨Zc ⟨ve,v8⟩,PM.Wr L b o d l ve v8 (I vy).2⟩,rfl⟩
 have k2:k4⊆univ.biUnion M:=λp hp=>by
  obtain⟨e,he,rfl⟩:=Q2 hp;exact Z1 ⟨e.1,Qd _,Z1 ⟨x',QH _ _,Qw ⟨e,J ⟨he,rfl⟩,rfl⟩⟩⟩
 have C:(G\univ.biUnion M).filter (λe=>e.1=x)⊆(G.filter (λe=>e.1=x))\k4:=λp hp=>by
  obtain⟨tb,t8⟩:=I hp;obtain⟨ta,t9⟩:=Q3 tb;exact Qg ⟨J ⟨ta,t8⟩,λh=>t9 (k2 h)⟩
 have gz:#(G.filter (λe=>e.1=x))<=6:=by
  have W:QR Qv (G.filter (λe=>e.1=x):Set (Fin n×Fin n)):=λp1 h1 p2 Y h=>Qo ((I h1).2.trans (I Y).2.symm) h
  calc _=#((G.filter (λe=>e.1=x)).image Qv):=(QF W).symm
    _<=#U:=Q1 λz hz=>by
        obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).2
    _=6:=g
 calc #((G\univ.biUnion M).filter (λe=>e.1=x))
     <=#((G.filter (λe=>e.1=x))\k4):=Q1 C
   _=#(G.filter (λe=>e.1=x)) - #k4:=Qh k3
   _<=3:=by omega
   _<=n - 1 - 6:=by omega}
 {obtain⟨T,hT,g6⟩:=hd x ve k5 vy;have h1:=vw x ve T hT g6;have Y:=Q1 (QW (λe:Fin n×Fin n=>e.1=x) (Zo (s:=G) (t:=univ.biUnion M)));omega}}}
 {intro y hy;change #((G\univ.biUnion M).filter (λe=>e.2=y))<=n - 1 - 6;have h1:=kc y hy;have Y:=Q1 (QW (λe:Fin n×Fin n=>e.2=y) (Zo (s:=G) (t:=univ.biUnion M)));omega}
end CL
namespace LN
open Finset
lemma Jg {α:Type*} [DecidableEq α] {k:ℕ} (S:Finset (Finset α)) (g:k<=#S) (c:S->Fin k) (e:∀A B:S,A≠B->(A.1∩B.1).Nonempty->c A≠c B) : ∃c':S->Fin k,(∀A B:S,A≠B->(A.1∩B.1).Nonempty->c' A≠c' B)/\∀d:Fin k,∃A:S,c' A=d:=by
 classical
 let i:(S->Fin k)->ℕ:=λf=>#(univ.filter λd:Fin k=>∀A:S,f A≠d)
 suffices h:∀m:ℕ,∀f:S->Fin k,i f=m->(∀A B:S,A≠B->(A.1∩B.1).Nonempty->f A≠f B)->∃c':S->Fin k,(∀A B:S,A≠B->(A.1∩B.1).Nonempty->c' A≠c' B)/\∀d:Fin k,∃A:S,c' A=d from h (i c) c rfl e
 intro m;induction m with
 | zero=>
  intro f M T;refine⟨f,T,λd=>?_⟩;by_contra z;push Not at z;have p:0 < i f:=Qy ⟨d,J ⟨Qd _,z⟩⟩;omega
 | succ m ih=>
  intro f M T;have p:0 < i f:=(by omega);obtain⟨x,F⟩:=Qb p;have j:∀A:S,f A≠x:=(I F).2;have C:∃y L:S,y≠L/\f y=f L:=by
   by_contra q;push Not at q
   have u:=Q1 (s:=univ.image f) (t:=univ.erase x) (λd hd=>by
    obtain⟨A,_,rfl⟩:=Q2 hd
    exact Qf ⟨j A,Qd _⟩)
   rw [QJ _ (λa b h=>by by_contra n;exact q a b n h),QO,Z8,Q9 (Qd x),QO,QZ] at u;have N:0 < k:=Fin.pos x;omega
  obtain⟨y,L,U,D⟩:=C;let w:S->Fin k:=λA=>if A=y then x else f A;have P:∀A B:S,A≠B->(A.1∩B.1).Nonempty->w A≠w B:=by
   intro A B n r l;dsimp only [w] at l
   split_ifs at l with hA hB;{exact n (hA.trans hB.symm)};{exact j B l.symm};{exact j A l};{exact T A B n r l}
  have o:univ.filter (λd:Fin k=>∀A:S,w A≠d) =
    (univ.filter (λd:Fin k=>∀A:S,f A≠d)).erase x:=by
   ext d;simp only [Qp,Qd,Z2,Zi,w];constructor
   {
 intro h;refine⟨λl=>h y (by rw [QK rfl,l]),λA hA=>?_⟩
 by_cases v:A=y;{subst v;exact h L (by rw [QE U.symm,<- D,hA])}
 {exact h A (by rw [QE v,hA])}}
   {
 rintro⟨E,H⟩ A
 split_ifs with v;{exact E.symm}
 {exact H A}}
  have G:i w=m:=(by dsimp only [i] at M ⊢;rw [o,Q9 F,M];omega);exact ih w G P
lemma Jh {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (g:b∈L) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) :
 let U:=univ\b;
 let LU:=(L.erase b).filter (λa=>2<=#(a∩U));
 (∑a∈LU,#(a∩U)<=#U*(#U - 1))/\((∃a₀∈LU,3<=#(a₀∩U))->∑a∈LU,#(a∩U)+3<=#U*(#U - 1)):=by
 intro U LU;have h:=PM.Wn L b g d f;change ∑a∈LU,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at h;have o:∀a∈LU,#(a∩U)<=#(a∩U)*(#(a∩U) - 1):=λa ha=>by
  have t:2<=#(a∩U):=(I ha).2
  calc #(a∩U)=#(a∩U)*1:=(mul_one _).symm
    _<=#(a∩U)*(#(a∩U) - 1):=Nat.mul_le_mul_left _ (by omega)
 refine⟨by rw [<- h];exact QB o,?_⟩;rintro⟨a₀,k,m⟩;have s:#(a₀∩U)+3<=#(a₀∩U)*(#(a₀∩U) - 1):=by
  have:2<=#(a₀∩U) - 1:=(by omega);have r:=Nat.mul_le_mul_left #(a₀∩U) this;omega
 have l:∑a∈LU.erase a₀,#(a∩U)<=∑a∈LU.erase a₀,#(a∩U)*(#(a∩U) - 1):=QB λa ha=>o a (Q5 ha);have q:=Zt LU (λa=>#(a∩U)) k;have p:=Zt LU (λa=>#(a∩U)*(#(a∩U) - 1)) k;omega
lemma Ji {α:Type*} [DecidableEq α] {S:Finset α} (c:S->Fin 6) (a:Fin 6) (e:Finset α) (b:∀A:S,A.1∉e->c A≠a) : ∃c':↑(S\e)->Fin 5,∀A B:↑(S\e),c' A=c' B->c ⟨A.1,(Q3 A.2).1⟩=c ⟨B.1,(Q3 B.2).1⟩:=by
 let f:(d:Fin 6)->d≠a->Fin 5:=λd hne=>if h:d.1 < a.1 then ⟨d.1,by have:=a.isLt;omega⟩
  else ⟨d.1 - 1,by have:=d.isLt;have:d.1≠a.1:=λhe=>hne (Fin.ext he);omega⟩
 refine⟨λA=>f (c ⟨A.1,(Q3 A.2).1⟩) (b ⟨A.1,(Q3 A.2).1⟩ (Q3 A.2).2),?_⟩;intro A B i;have g:=Q7 Fin.val i;set m:=c ⟨A.1,(Q3 A.2).1⟩;set l:=c ⟨B.1,(Q3 B.2).1⟩;have k:m.1≠a.1:=λh=>b ⟨A.1,(Q3 A.2).1⟩ (Q3 A.2).2 (Fin.ext h);have j:l.1≠a.1:=λh=>b ⟨B.1,(Q3 B.2).1⟩ (Q3 B.2).2 (Fin.ext h);dsimp only [f] at g
 split_ifs at g<;>simp only at g<;>exact Fin.ext (by omega)
lemma Jj {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (k:b∈L) (g:∀a∈L,2<=#a) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (f:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (o:4<=#(univ\b)) (m:#(univ\b)<=6) (l:4<=#b) : (∃cU:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b))))->Fin 6,∀A B,A≠B->(A.1∩B.1).Nonempty->cU A≠cU B)\/(∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B):=by
 by_cases u:#(univ\b)=4;{exact Or.inl (CL.WA L b k d f u)}
 by_cases t:#(univ\b)=5;{exact Or.inl (CL.WB L b k d f t)};have r:#(univ\b)=6:=(by omega);rcases CL.Je L b k d f r with h|⟨s,p,q⟩
 {exact Or.inl h};{exact Or.inr (CL.Jf L b k g d f r l s p q)}
lemma Jk {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (o:b∈L) (d:∀a∈L,2<=#a) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:4<=#(univ\b)) (k:#(univ\b)<=6) (m:7<=#b) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 rcases Jj L b o d f g l k (by omega) with ⟨r,q⟩|p
 {
 let s:=(L.erase b).filter (λa=>2<=#(a∩(univ\b)));exact NB.Wj L b o d f g ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ⟨λA=>r ⟨A.1,(Q3 A.2).1⟩,λA B hne hmeet=>q ⟨A.1,(Q3 A.2).1⟩ ⟨B.1,(Q3 B.2).1⟩ (λh=>hne (Q4 (by injection h))) hmeet⟩ m}
 {exact p}
lemma Jl {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (o:b∈L) (d:∀a∈L,2<=#a) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:4<=#(univ\b)) (k:#(univ\b)<=6) (m:#b=6) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 rcases Jj L b o d f g l k (by omega) with ⟨C,v⟩|s
 {
 let U:=univ\b;let r:=(L.erase b).filter (λa=>2<=#(a∩U));let p:↑(r\∅)->Fin 6:=λA=>C ⟨A.1,(Q3 A.2).1⟩;have q:∀A B:↑(r\∅),A≠B->(A.1∩B.1).Nonempty->p A≠p B:=λA B hne hmeet=>v ⟨A.1,(Q3 A.2).1⟩ ⟨B.1,(Q3 B.2).1⟩
   (λh=>hne (Q4 (by injection h))) hmeet
 refine PM.Wu L b o d f g ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  p q m.symm (by omega) ?_
 dsimp only;have u:=PM.Wt L b ∅ p q;dsimp only at u;have w:∑a∈r\∅,#(a∩U)=∑a∈r,#(a∩U):=(by rw [Zf]);have t:=(Jh L b o f g).1;change ∑a∈r,#(a∩U)<=#U*(#U - 1) at t;have y:#(b.filter (λx=>∀a∈r,x∉a))<=6:=(Q1 (Qc _ _)).trans (Z5 m);have z:6<=6*#U - #U*(#U - 1):=(by change 4<=#U at l;change #U<=6 at k;rcases (by omega:#U=4\/#U=5\/#U=6) with h|h|h<;>rw [h]<;>decide);change #(b.filter (λx=>∀a∈r,x∉a))<=_;change _+∑a∈r\∅,#(a∩U)=6*#U at u;omega}
 {exact s}
lemma Jm {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (q:b∈L) (k:∀a∈L,2<=#a) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (o:4<=#(univ\b)) (m:#(univ\b)<=6) (l:#b=5) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 rcases Jj L b q k d g o m (by omega) with ⟨cU,hm⟩|km
 swap;· exact km
 let U:=univ\b;let u:=(L.erase b).filter (λa=>2<=#(a∩U));let s:=b.filter (λx=>∀a∈u,x∉a);have gj:#s<=5:=(Q1 (Qc _ _)).trans (Z5 l);have E:=Jh L b q d g;change (∑a∈u,#(a∩U)<=#U*(#U - 1))/\((∃a₀∈u,3<=#(a₀∩U))->∑a∈u,#(a∩U)+3<=#U*(#U - 1)) at E;change 4<=#U at o;change #U<=6 at m;have C:∀(r:Finset (Finset (Fin n))),r⊆u->(∀a∈r,Disjoint a b)->(∀a₁∈r,∀a₂∈r,a₁≠a₂->Disjoint a₁ a₂)->#s+∑a∈u\r,#(a∩U)<=5*#U->2*#s+∑a∈u\r,#(a∩U)<=6*#U->(#U - 2)+#s+∑a∈u\r,#(a∩U)<=6*#U->(∀y∈U,(6 - #((u\r).filter (λa=>y∈a)))+#s+∑a∈u\r,#(a∩U)<=6*#U)->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro r P k3 vt gt tm td gd;let vd:↑(u\r)->Fin 6:=λA=>cU ⟨A.1,(Q3 A.2).1⟩;have vs:∀A B:↑(u\r),A≠B->(A.1∩B.1).Nonempty->vd A≠vd B:=λA B D hmeet=>hm ⟨A.1,(Q3 A.2).1⟩ ⟨B.1,(Q3 B.2).1⟩
    (λh=>D (Q4 (by injection h))) hmeet
  by_cases vn:∃T:Fin 6,∀A:↑(u\r),vd A≠T;{obtain⟨T,t5⟩:=vn;obtain⟨c5,ko⟩:=Ji vd T ∅ (λA _=>t5 A);let k8:↑(u\r)->Fin 5:=λA=>c5 ⟨A.1,Qg ⟨A.2,Ql _⟩⟩;have kc:∀A B:↑(u\r),A≠B->(A.1∩B.1).Nonempty->k8 A≠k8 B:=λA B D hmeet v0=>vs A B D hmeet (ko _ _ v0);refine PM.Wu L b q k d g r P k3 vt k8 kc l.symm (by change 1<=#U;omega) ?_;dsimp only;have v7:=PM.Wt L b r k8 kc;dsimp only at v7;change #s<=_;change _+∑a∈u\r,#(a∩U)=5*#U at v7;omega}
  {
 push Not at vn;refine PM.Wv L b q k d g r P k3 vt vd vs
  (by omega) (by change 2<=#U;omega) vn ?_
 dsimp only;have v7:=PM.Wt L b r vd vs;dsimp only at v7;let Sl:=((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:↑(u\r),vd A=cy.1->cy.2∉A.1);have ti:#Sl+∑a∈u\r,#(a∩U)=6*#U:=v7;refine⟨by change 2*#s<=#Sl;omega,λc=>?_,λy=>?_⟩
 {
 change #(Sl.filter (·.1=c))<=#Sl - #s;obtain⟨v9,tb⟩:=vn c;have t:(Sl.filter (·.1=c)).image Qv⊆U\(v9.1∩U):=λz hz=>by
  obtain⟨p,hp,rfl⟩:=Q2 hz;obtain⟨hu,t0⟩:=I hp;exact Qg ⟨(Qs (I hu).1).2,λhA=>(I hu).2 v9 (tb.trans t0.symm) (K hA).1⟩
 have vh:QR Qv (Sl.filter (·.1=c):Set (Fin 6×Fin n)):=λp1 S p2 X h=>Qo ((I S).2.trans (I X).2.symm) h;have ki:#(Sl.filter (·.1=c))<=#U - 2:=by
  have X:2<=#(v9.1∩U):=(I (Q3 v9.2).1).2
  calc _=#((Sl.filter (·.1=c)).image Qv):=(QF vh).symm
    _<=#(U\(v9.1∩U)):=Q1 t
    _=#U - #(v9.1∩U):=Qh Qt
    _<=#U - 2:=by omega
 omega}
 {
 change #(Sl.filter (·.2=y))<=#Sl - #s
 by_cases g0:y∈U
 {
 let Sy:=(u\r).filter (λa=>y∈a);let vu:=Sy.attach.image (λa=>vd ⟨a.1,(I a.2).1⟩);have ku:#vu=#Sy:=by
  have vh:QP (λa:Sy=>vd ⟨a.1,(I a.2).1⟩):=by
   intro a1 a2 v0;by_contra D;exact vs ⟨a1.1,(I a1.2).1⟩ ⟨a2.1,(I a2.2).1⟩
    (λh=>D (Q4 (by injection h)))
    ⟨y,R ⟨(I a1.2).2,(I a2.2).2⟩⟩ v0
  rw [QJ _ vh,Zm]
 have t:(Sl.filter (·.2=y)).image Qq⊆univ\vu:=λc hc=>by
  obtain⟨p,hp,rfl⟩:=Q2 hc;obtain⟨hu,gz⟩:=I hp;refine Qg ⟨Qd _,λhF=>?_⟩;obtain⟨a,_,V⟩:=Q2 hF;exact(I hu).2 ⟨a.1,(I a.2).1⟩ V (gz.symm▸(I a.2).2)
 have vh:QR Qq (Sl.filter (·.2=y):Set (Fin 6×Fin n)):=λp1 S p2 X h=>Qo h ((I S).2.trans (I X).2.symm);have ki:#(Sl.filter (·.2=y))<=6 - #Sy:=by
  calc _=#((Sl.filter (·.2=y)).image Qq):=(QF vh).symm
    _<=#(univ\vu):=Q1 t
    _=6 - #vu:=by rw [Qh (QS _),QO,QZ]
    _=6 - #Sy:=by rw [ku]
 have:=gd y g0;dsimp only [Sy] at ki;omega}
 {have ga:Sl.filter (·.2=y)=∅:=Zs λp hp=>g0 ((I hp).2▸(Qs (I (I hp).1).1).2);rw [ga,ZI];omega}}}
 by_cases h4:#U=4
 {
 refine C ∅ (Zb _) (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ?_ ?_ ?_ (λy _=>?_)
 all_goals rw [Zf];rw [h4] at E ⊢;omega}
 have vx:4<=#s->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro gi;have ky:#(b\s)<=1:=(by have:=Qh (Qc (λx=>∀a∈u,x∉a) b);change #(b\s)=#b - #s at this;omega);let H:Finset (Fin 6):=univ.filter (λc=>∃A:u,cU A=c/\¬Disjoint A.1 b);let F:Finset (Fin 6):=univ\H;have kt:2*#H<=#U:=by
   by_cases k5:#H=0;{omega};obtain⟨c1,kp⟩:=Qb (by omega:0<#H);obtain⟨A1,_,hq⟩:=(I kp).2;obtain⟨x0,vw⟩:=Zr hq;have v2:x0∈b\s:=Qg ⟨(K vw).2,λh=>(I h).2 A1.1 A1.2 (K vw).1⟩;have kq:b\s={x0}:=(QC (Z9 v2) (by rw [Zd];omega)).symm;have v5:∀c∈H,∃A:u,cU A=c/\x0∈A.1:=λc hc=>by
    obtain⟨A,t9,ta⟩:=(I hc).2;obtain⟨x,hx⟩:=Zr ta;have h0:x∈b\s:=Qg ⟨(K hx).2,λh=>(I h).2 A.1 A.2 (K hx).1⟩;rw [kq,Q] at h0;exact⟨A,t9,h0▸(K hx).1⟩
   let fA:H->u:=λc=>(v5 c.1 c.2).choose;have hj:QP fA:=λc1 c2 v0=>by
    have S:=(v5 c1.1 c1.2).choose_spec.1;have X:=(v5 c2.1 c2.2).choose_spec.1;exact Q4 (S.symm.trans ((Q7 cU v0).trans X))
   have k0:((univ:Finset H):Set H).PairwiseDisjoint (λc:H=>(fA c).1∩U):=by
    intro c1 _ c2 _ D;change Disjoint _ _;rw [Qm];intro z ve vv;have g1:x0≠z:=λh=>Q8 (QL:Disjoint b U)
     (K vw).2 (h▸(K ve).2)
    have t:({x0,z}:Finset (Fin n))⊆(fA c1).1∩(fA c2).1:=λw hw=>by
     simp only [Q0,Q] at hw;rcases hw with rfl|rfl
     {exact R ⟨(v5 c1.1 c1.2).choose_spec.2,(v5 c2.1 c2.2).choose_spec.2⟩};{exact R ⟨(K ve).1,(K vv).1⟩}
    have g6:(fA c1).1≠(fA c2).1:=λh=>D (hj (Q4 h));have vg:=d (fA c1).1 (O (I (fA c1).2).1).2
     (fA c2).1 (O (I (fA c2).2).1).2 g6
    have X:2<=#((fA c1).1∩(fA c2).1):=(Q6 g1).symm▸Q1 t;omega
   calc 2*#H=∑_c:H,2:=by rw [Qi,Qj,QO,Z8,Qn]
     _<=∑c:H,#((fA c).1∩U):=QB λc _=>(I (fA c).2).2
     _=#(univ.biUnion λc:H=>(fA c).1∩U):=(QI k0).symm
     _<=#U:=Q1 (Z6 λ_ _=>Qt)
  have vk:#F=6 - #H:=(by rw [Qh (QS _),QO,QZ]);have kv:F.Nonempty:=Qb (by omega);let vq:Fin 6->Finset (Finset (Fin n)):=λc=>(u.attach.filter (λA=>cU A=c)).image Subtype.val;let wt:Fin 6->ℕ:=λc=>∑a∈vq c,#(a∩U);have ht:∀c:Fin 6,wt c<=#U:=λc=>by
   have hh:(vq c:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=by
    intro a1 S a2 X D;obtain⟨A1,hr,rfl⟩:=Q2 S;obtain⟨A2,ho,rfl⟩:=Q2 X
    have t4:Disjoint A1.1 A2.1:=ZH (by
     by_contra kg;exact hm A1 A2 (λh=>D (Q7 Subtype.val h))
      (Zh kg) ((I hr).2.trans (I ho).2.symm))
    exact QA λz z1 z2=>Q8 t4 (K z1).1 (K z2).1
   dsimp only [wt];rw [<- QI hh];exact Q1 (Z6 λ_ _=>Qt)
  have h7:∑c:Fin 6,wt c=∑a∈u,#(a∩U):=by
   have hh:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint vq:=(by intro c1 _ c2 _ D;change Disjoint _ _;rw [Qm];intro a S X;obtain⟨A1,hr,rfl⟩:=Q2 S;obtain⟨A2,ho,v0⟩:=Q2 X;have:A1=A2:=Q4 v0.symm;subst this;exact D ((I hr).2.symm.trans (I ho).2));rw [<- sum_biUnion hh];have gx:univ.biUnion vq=u:=(by ext a;simp only [vq,Za,Qd,Z2,Z4,Qp,QH];exact⟨λ⟨_,A,_,hA⟩=>hA▸A.2,λV=>⟨cU ⟨a,V⟩,⟨a,V⟩,rfl,rfl⟩⟩);rw [gx]
  obtain⟨T,gf,vj⟩:=exists_max_image F wt kv
  by_cases gw:wt T=0
  {
 have vc:∀A:u,cU A∈H:=λA=>by
  by_contra hi;have kw:cU A∈F:=Qg ⟨Qd _,hi⟩;have ki:=vj (cU A) kw;have g7:A.1∈vq (cU A):=Qw ⟨A,J ⟨QH _ _,rfl⟩,rfl⟩;have X:2<=#(A.1∩U):=(I A.2).2;have th:#(A.1∩U)<=wt (cU A):=ZQ (f:=λa=>#(a∩U)) (λ_ _=>Nat.zero_le _) g7;omega
 have ks:#H<=4:=(by omega);let eH:H≃Fin #H:=H.equivFin
 exact NB.Wj L b q k d g ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ⟨λA=>Fin.castLE ks (eH ⟨cU ⟨A.1,(Q3 A.2).1⟩,vc ⟨A.1,(Q3 A.2).1⟩⟩),λA B D hmeet v0=>by
   have hv:eH ⟨cU ⟨A.1,(Q3 A.2).1⟩,vc _⟩=eH ⟨cU ⟨B.1,(Q3 B.2).1⟩,vc _⟩:=Fin.ext (by simpa using Q7 Fin.val v0);have ge:cU ⟨A.1,(Q3 A.2).1⟩=cU ⟨B.1,(Q3 B.2).1⟩:=Q7 Subtype.val (eH.injective hv)
   exact hm _ _ (λh=>D (Q4 (by injection h))) hmeet ge⟩ (by omega)}
  {
 let r:=vq T;have P:r⊆u:=λa V=>by obtain⟨A,_,rfl⟩:=Q2 V;exact A.2
 have k3:∀a∈r,Disjoint a b:=λa V=>by
  obtain⟨A,hA,rfl⟩:=Q2 V;by_contra kh;exact(Q3 gf).2 (J ⟨Qd _,⟨A,(I hA).2,kh⟩⟩)
 have vt:∀a₁∈r,∀a₂∈r,a₁≠a₂->Disjoint a₁ a₂:=λa1 S a2 X D=>by
  obtain⟨A1,hr,rfl⟩:=Q2 S;obtain⟨A2,ho,rfl⟩:=Q2 X
  exact ZH (by
   by_contra kg;exact hm A1 A2 (λh=>D (Q7 Subtype.val h))
    (Zh kg) ((I hr).2.trans (I ho).2.symm))
 obtain⟨c5,ko⟩:=Ji cU T r (λA hi hEq=>hi (Qw ⟨A,J ⟨QH _ _,hEq⟩,rfl⟩));have kb:∀A B:↑(u\r),A≠B->(A.1∩B.1).Nonempty->c5 A≠c5 B:=λA B D hmeet v0=>hm _ _ (λh=>D (Q4 (by injection h))) hmeet (ko A B v0);refine PM.Wu L b q k d g r P k3 vt c5 kb l.symm (by change 1<=#U;omega) ?_;dsimp only;have v7:=PM.Wt L b r c5 kb;dsimp only at v7;have va:=Zv P (f:=λa=>#(a∩U));have gm:2<=wt T:=by
  obtain⟨a,V⟩:r.Nonempty:=by
   by_contra vn;rw [ZX] at vn;exact gw (by dsimp only [wt];change ∑x∈r,#(x∩U)=0;rw [vn];simp)
  exact((I (P V)).2).trans (ZQ (f:=λx=>#(x∩U)) (λ_ _=>Nat.zero_le _) V)
 have gn:∑c∈F,wt c+∑c∈H,wt c=∑a∈u,#(a∩U):=(by rw [<- Zn W7,sdiff_union_of_subset (QS H)];exact h7);have v3:∑c∈H,wt c<=#H*#U:=by
  calc _<=∑_c∈H,#U:=QB λc _=>ht c
    _=#H*#U:=by rw [Qi,Qj]
 have v4:∑c∈F,wt c<=#F*wt T:=by
  calc _<=∑_c∈F,wt T:=QB λc hc=>vj c hc
    _=#F*wt T:=by rw [Qi,Qj]
 have k4:#H=0\/#s<=4:=by
  by_cases k5:#H=0;{exact Or.inl k5}
  {
 right;obtain⟨c1,kp⟩:=Qb (by omega:0<#H);obtain⟨A1,_,hq⟩:=(I kp).2;obtain⟨x0,vw⟩:=Zr hq;have v2:x0∉s:=λh=>(I h).2 A1.1 A1.2 (K vw).1;have t:s⊆b.erase x0:=λx hx=>Qf ⟨λh=>v2 (h▸hx),(I hx).1⟩
 calc #s<=#(b.erase x0):=Q1 t
   _=4:=by rw [Q9 (K vw).2,l]}
 change #s<=_;change _+∑a∈u\r,#(a∩U)=5*#U at v7;change ∑a∈u\r,#(a∩U)+wt T=∑a∈u,#(a∩U) at va;have kx:#U=5\/#U=6:=(by change 4<=#U at o;change #U<=6 at m;omega);rcases kx with h5|h6
 {rw [h5] at E v7;omega}
 {
 rw [h6] at E v7 kt v3;rcases k4 with k5|tf
 {rw [k5] at vk v3;rw [vk] at v4;omega}
 {rcases (by omega:#F=3\/#F=4\/#F=5\/#F=6) with hFc|hFc|hFc|hFc<;>rw [hFc] at v4<;>omega}}}
 by_cases gi:4<=#s;{exact vx gi}
 by_cases h5:#U=5
 {
 refine C ∅ (Zb _) (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ?_ ?_ ?_ (λy _=>?_)
 all_goals rw [Zf];rw [h5] at E ⊢;omega}
 have h6:#U=6:=(by change 4<=#U at o;change #U<=6 at m;omega)
 by_cases gp:∑a∈u,#(a∩U)<=27
 {
 refine C ∅ (Zb _) (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ?_ ?_ ?_ (λy _=>?_)
 all_goals rw [Zf];rw [h6] at ⊢;omega}
 have M:∀a∈u,#(a∩U)=2:=λa V=>by
  by_contra D;have h3:3<=#(a∩U):=(by have:=(I V).2;omega);have:=E.2 ⟨a,V,h3⟩;rw [h6] at this;omega
 have W:∑a∈u,#(a∩U)=30:=by
  have va:=PM.Wn L b q d g;change ∑a∈u,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at va;have v0:∑a∈u,#(a∩U)*(#(a∩U) - 1)=∑a∈u,#(a∩U):=Qu rfl λa V=>by rw [M a V]
  rw [v0,h6] at va;exact va
 have t8:#u=15:=by
  have:∑a∈u,#(a∩U)=2*#u:=by
   calc _=∑_a∈u,2:=Qu rfl λa V=>M a V
     _=2*#u:=by rw [Qi,Qj,Qn]
  omega
 have v6:∀y∈U,#(u.filter (λa=>y∈a))=5:=λy hy=>by
  have t6:(u.filter (λa=>y∈a)).biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Za,Qp,Zi,QV];refine⟨λ⟨_,_,vl,_,vm⟩=>⟨vl,vm⟩,λ⟨vl,vm⟩=>?_⟩;obtain⟨e,t2,kz,gu⟩:=g y z vl.symm;have t1:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸kz) hy;have t:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
   exact⟨e,⟨J ⟨Qf ⟨t1,t2⟩,(Q6 vl.symm).symm▸Q1 t⟩,kz⟩,vl,gu,vm⟩
  have kn:((u.filter (λa=>y∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a1 S a2 X D;change Disjoint _ _;rw [Qm];intro z ve vv;have vl:=(O ve).1;have t:({y,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I S).2,(I X).2⟩};{exact R ⟨(K (O ve).2).1,(K (O vv).2).1⟩}
   have vg:=d a1 (O (I (I S).1).1).2
    a2 (O (I (I X).1).1).2 D
   have k7:2<=#(a1∩a2):=(Q6 vl.symm).symm▸Q1 t;omega
  have hc:=Q7 Finset.card t6;rw [QI kn,Q9 hy,h6] at hc;have hs:∑a∈u.filter (λa=>y∈a),#((a∩U).erase y)=#(u.filter (λa=>y∈a)):=by
   calc _=∑_a∈u.filter (λa=>y∈a),1:=Qu rfl λa V=>by
         rw [Q9 (R ⟨(I V).2,hy⟩),M a (I V).1]
     _=_:=by simp
  omega
 let G:=u.filter (λa=>Disjoint a b);have kd:15<=#G+3*#(b\s):=by
  have te:#(u\G)<=3*#(b\s):=by
   have t:u\G⊆(b\s).biUnion (λx=>u.filter (λa=>x∈a)):=λa V=>by
    obtain⟨hn,gh⟩:=Q3 V;have kh:¬Disjoint a b:=λhd=>gh (J ⟨hn,hd⟩);obtain⟨x,hx⟩:=Zr kh;exact Z1 ⟨x,Qg ⟨(K hx).2,λh=>(I h).2 a hn (K hx).1⟩,J ⟨hn,(K hx).1⟩⟩
   calc #(u\G)<=#((b\s).biUnion (λx=>u.filter (λa=>x∈a))):=Q1 t
     _<=∑x∈b\s,#(u.filter (λa=>x∈a)):=Zz
     _<=∑_x∈b\s,3:=QB λx hx=>by
         have hh:((u.filter (λa=>x∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=by
           intro a1 S a2 X D;change Disjoint _ _;rw [Qm];intro z z1 z2;have gv:x≠z:=λh=>Q8 (QL:Disjoint b U) (Q3 hx).1 (h▸(K z1).2);have ke:({x,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
             simp only [Q0,Q] at hw;rcases hw with rfl|rfl
             · exact R ⟨(I S).2,(I X).2⟩
             · exact R ⟨(K z1).1,(K z2).1⟩
           have vg:=d a1 (O (I (I S).1).1).2
             a2 (O (I (I X).1).1).2 D
           have k7:2<=#(a1∩a2):=(Q6 gv).symm▸Q1 ke;omega
         have tl:2*#(u.filter (λa=>x∈a))<=#U:=by
           calc _=∑_a∈u.filter (λa=>x∈a),2:=by rw [Qi,Qj,Qn]
             _=∑a∈u.filter (λa=>x∈a),#(a∩U):=Qu rfl λa V=>(M a (I V).1).symm
             _=#((u.filter (λa=>x∈a)).biUnion (λa=>a∩U)):=(QI hh).symm
             _<=#U:=Q1 (Z6 λ_ _=>Qt)
         omega
     _=3*#(b\s):=by rw [Qi,Qj,Qn]
  have gy:=Qh (Qc (λa=>Disjoint a b) u);change #(u\G)=#u - #G at gy;omega
 have gg:#(b\s)=5 - #s:=(by have:=Qh (Qc (λx=>∀a∈u,x∉a) b);rw [l] at this;exact this)
 by_cases k6:#s=0
 {
 refine C ∅ (Zb _) (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim)
  ?_ ?_ ?_ (λy hy=>?_)
 {rw [Zf,W,h6,k6]};{rw [Zf,W,h6,k6];omega};{rw [Zf,W,h6,k6];omega}
 {rw [Zf,W,h6,k6,v6 y hy];omega}}
 by_cases tk:#s<=2
 {
 obtain⟨e0,gc⟩:=Qb (by omega:0<#G);have vp:=(I gc).1;have gb:=(I gc).2;have N:∑a∈u\{e0},#(a∩U)=28:=(by have va:=Zv (Z9 vp) (f:=λa=>#(a∩U));rw [ZS,M e0 vp,W] at va;omega);refine C {e0} (Z9 vp) (λa V=>(Qx V)▸gb)
  (λa1 S a2 X D=>(D ((Qx S).trans (Qx X).symm)).elim)
  (by rw [N,h6];omega) (by rw [N,h6];omega) (by rw [N,h6];omega) (λy hy=>?_)
 have t3:4<=#((u\{e0}).filter (λa=>y∈a)):=by
  have t:(u.filter (λa=>y∈a))\{e0}⊆(u\{e0}).filter (λa=>y∈a):=λa V=>by
   obtain⟨S,X⟩:=Q3 V;exact J ⟨Qg ⟨(I S).1,X⟩,(I S).2⟩
  have S:=le_card_sdiff {e0} (u.filter (λa=>y∈a));rw [v6 y hy,Zd] at S;exact S.trans (Q1 t)
 rw [N,h6];omega}
 have tj:#s=3:=(by omega);have gs:9<=#G:=(by omega);have g8:∃Z∈G,∃e2∈G,Z≠e2/\Disjoint Z e2:=by
  by_contra kf;push Not at kf;obtain⟨Z,v1⟩:=Qb (by omega:0<#G);have gk:#(Z∩U)=2:=M Z (I v1).1;obtain⟨u1,u2,k9,Y⟩:=QX gk;let S1:=(G.erase Z).filter (λe=>u1∈e);let S2:=(G.erase Z).filter (λe=>u2∈e);have k2:G.erase Z⊆S1∪S2:=λe he=>by
   have k1:=Q5 he;have g9:=(O he).1;obtain⟨z,hz⟩:=Zr (kf Z v1 e k1 g9.symm);have vm:z∈U:=Qg ⟨Qd _,λhzb=>Q8 (I v1).2 (K hz).1 hzb⟩;have ve:z∈Z∩U:=R ⟨(K hz).1,vm⟩;rw [Y,Q0,Q] at ve;rcases ve with S|X
   {exact QU _ (J ⟨he,S▸(K hz).2⟩)};{exact Z3 _ (J ⟨he,X▸(K hz).2⟩)}
  have gr:#S1<=4:=(by have t:S1⊆(u.filter (λa=>u1∈a)).erase Z:=λe he=>Qf ⟨(O (I he).1).1,J ⟨(I (Q5 (I he).1)).1,(I he).2⟩⟩;have hg:u1∈U:=(K (Y.symm▸Qz u1 {u2})).2;have vb:Z∈u.filter (λa=>u1∈a):=J ⟨(I v1).1,(K (Y.symm▸Qz u1 {u2})).1⟩;exact(Q1 t).trans (by rw [Q9 vb,v6 u1 hg]));have gq:#S2<=4:=(by have t:S2⊆(u.filter (λa=>u2∈a)).erase Z:=λe he=>Qf ⟨(O (I he).1).1,J ⟨(I (Q5 (I he).1)).1,(I he).2⟩⟩;have g5:u2∈U:=(K (Y.symm▸QG (Qe u2))).2;have vb:Z∈u.filter (λa=>u2∈a):=J ⟨(I v1).1,(K (Y.symm▸QG (Qe u2))).1⟩;exact(Q1 t).trans (by rw [Q9 vb,v6 u2 g5]));have h8:8<=#(S1∪S2):=(by have:=Q1 k2;rw [Q9 v1] at this;omega);have t7:#S1=4:=(by have:=Zk S1 S2;omega);have kr:#S2=4:=(by have:=Zk S1 S2;omega);obtain⟨e2,vo⟩:=Qb (by omega:0<#S1);have vi:=Q5 (I vo).1;have hk:=(O (I vo).1).1;have vr:u1∈e2:=(I vo).2;have vf:u2∉e2:=λhu2_in=>by
   have t:({u1,u2}:Finset (Fin n))⊆Z∩e2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with hf|h9
    {exact R ⟨hf▸(K (Y.symm▸Qz u1 {u2})).1,hf▸vr⟩};{exact R ⟨h9▸(K (Y.symm▸QG (Qe u2))).1,h9▸hu2_in⟩}
   have vg:=d Z (O (I (I v1).1).1).2
    e2 (O (I (I vi).1).1).2 hk.symm
   have k7:2<=#(Z∩e2):=(Q6 k9).symm▸Q1 t;omega
  have hg:u1∈U:=(K (Y.symm▸Qz u1 {u2})).2;obtain⟨v,hv⟩:=Qb (by rw [Q9 (R ⟨vr,hg⟩),M e2 (I vi).1];decide:0<#((e2∩U).erase u1));have g3:v≠u1:=(O hv).1;have g4:v∈e2:=(K (O hv).2).1;have tg:v∈U:=(K (O hv).2).2;have g2:v≠u2:=λh=>vf (h▸g4);have hl:e2∩U={u1,v}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact R (by tauto)) (by rw [M e2 (I vi).1,Q6 g3.symm])).symm;obtain⟨e3,vz,e4,vy,tc⟩:∃e3∈S2,∃e4∈S2,e3≠e4:=by
   obtain⟨e3,vz⟩:=Qb (by omega:0<#S2);obtain⟨e4,vy⟩:=Qb (by rw [Q9 vz,kr];decide:0<#(S2.erase e3));exact⟨e3,vz,e4,Q5 vy,(O vy).1.symm⟩
  have v8:∀e∈S2,v∈e:=λe he=>by
   have k1:=Q5 (I he).1;have kk:=(O (I he).1).1;have kj:e≠e2:=λh=>vf (h▸(I he).2);obtain⟨z,hz⟩:=Zr (kf e2 vi e k1 kj.symm);have vm:z∈U:=Qg ⟨Qd _,λhzb=>Q8 (I vi).2 (K hz).1 hzb⟩;have vv:z∈e2∩U:=R ⟨(K hz).1,vm⟩;rw [hl,Q0,Q] at vv;rcases vv with S|X
   {
 exfalso;have t:({u1,u2}:Finset (Fin n))⊆Z∩e:=λw hw=>by
  simp only [Q0,Q] at hw;rcases hw with hf|h9
  {exact R ⟨hf▸(K (Y.symm▸Qz u1 {u2})).1,hf▸(S▸(K hz).2)⟩};{exact R ⟨h9▸(K (Y.symm▸QG (Qe u2))).1,h9▸(I he).2⟩}
 have vg:=d Z (O (I (I v1).1).1).2
  e (O (I (I k1).1).1).2 kk.symm
 have k7:2<=#(Z∩e):=(Q6 k9).symm▸Q1 t;omega}
   {exact X▸(K hz).2}
  have t:({u2,v}:Finset (Fin n))⊆e3∩e4:=λw hw=>by
   simp only [Q0,Q] at hw;rcases hw with rfl|rfl
   {exact R ⟨(I vz).2,(I vy).2⟩};{exact R ⟨v8 e3 vz,v8 e4 vy⟩}
  have vg:=d e3 (O (I (I (Q5 (I vz).1)).1).1).2
   e4 (O (I (I (Q5 (I vy).1)).1).1).2 tc
  have k7:2<=#(e3∩e4):=(Q6 g2.symm).symm▸Q1 t;omega
 obtain⟨Z,v1,e2,kl,gl,ka⟩:=g8;have P:({Z,e2}:Finset (Finset (Fin n)))⊆u:=λa V=>by
  simp only [Q0,Q] at V;rcases V with rfl|rfl
  {exact(I v1).1};{exact(I kl).1}
 have N:∑a∈u\{Z,e2},#(a∩U)=26:=(by have va:=Zv P (f:=λa=>#(a∩U));rw [sum_pair gl,M Z (I v1).1,M e2 (I kl).1,W] at va;omega);refine C {Z,e2} P
  (λa V=>by simp only [Q0,Q] at V;rcases V with rfl|rfl;exact(I v1).2;exact(I kl).2)
  (λa1 S a2 X D=>by simp only [Q0,Q] at S X;rcases S with rfl|rfl<;>rcases X with rfl|rfl<;>first|exact(D rfl).elim|exact ka|exact ka.symm)
  (by rw [N,h6];omega) (by rw [N,h6];omega) (by rw [N,h6];omega) (λy hy=>?_)
 have t3:3<=#((u\{Z,e2}).filter (λa=>y∈a)):=by
  have t:(u.filter (λa=>y∈a))\{Z,e2}⊆(u\{Z,e2}).filter (λa=>y∈a):=λa V=>by
   obtain⟨S,X⟩:=Q3 V;exact J ⟨Qg ⟨(I S).1,X⟩,(I S).2⟩
  have S:=le_card_sdiff {Z,e2} (u.filter (λa=>y∈a));rw [v6 y hy,Q6 gl] at S;exact S.trans (Q1 t)
 rw [N,h6];omega
lemma Jn (u v:Fin 6) (a:u.1 < v.1) : #(univ.filter (λp:Fin 15=>∃i:Fin 3,CL.pm6 p i=(u,v)))=3:=by
 decide +revert
lemma Jo (a b c d:Fin 6) (f:a.1 < b.1) (e:c.1 < d.1) (l:a≠c) (k:a≠d) (h:b≠c) (g:b≠d) : ∃p:Fin 15,(∃i:Fin 3,CL.pm6 p i=(a,b))/\(∃j:Fin 3,CL.pm6 p j=(c,d)):=by
 decide +revert
lemma Jp (p1 p2:Fin 15) (h:(univ.image (CL.pm6 p1))=univ.image (CL.pm6 p2)):p1=p2:=by
 decide +revert
lemma Jq {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (r:b∈L) (i:∀a∈L,2<=#a) (j:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (q:n=10) (k:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b))))->Fin 6) (l:∀A B:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b)))),A≠B->(A.1∩B.1).Nonempty->k A≠k B) (g:∀y∈univ\b,#(((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)).filter (·.2=y))<=4) (T:Finset (Fin 6×Fin n×Fin n)) (f:∀t∈T,t.2∈(b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)/\∀A:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b)))),k A=t.1->t.2.1∉A.1/\t.2.2∉A.1) (d:∀t1∈T,∀t2∈T,t1≠t2->(t1.1=t2.1->t1.2.1≠t2.2.1/\t1.2.2≠t2.2.2)/\(t1.1≠t2.1->t1.2≠t2.2)) (o:∀x∈b,#(((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)).filter (·.1=x)) - #(T.filter (·.2.1=x))<=3) (m:∀y∈(univ\b).filter (λy=>4<=#(((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)).filter (·.2=y))),1<=#(T.filter (·.2.2=y))) :
 ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 let U:=univ\b;let LU:=(L.erase b).filter (λa=>2<=#(a∩U));let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);let W:=U.filter (λy=>4<=#(G.filter (·.2=y)));let c6:↑(LU\∅)->Fin 6:=λA=>k ⟨A.1,(Q3 A.2).1⟩;have v2:∀A B:↑(LU\∅),A≠B->(A.1∩B.1).Nonempty->c6 A≠c6 B:=λA B u hmeet=>l _ _ (λh=>u (Q4 (by injection h))) hmeet;let M:Fin 6->Finset (Fin n×Fin n):=λc=>(T.filter (·.1=c)).image Qv;refine NB.Wh L b r i j ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) c6 v2 (by omega) M ?_ ?_ ?_ ?_ ?_ ?_
 {intro c p v;obtain⟨t,C,rfl⟩:=Q2 v;exact(f t (I C).1).1};{intro c p1 S p2 P u;obtain⟨t1,E,rfl⟩:=Q2 S;obtain⟨t2,D,rfl⟩:=Q2 P;exact(d t1 (I E).1 t2 (I D).1 (λh=>u (by rw [h]))).1 ((I E).2.trans (I D).2.symm)};{intro c p v;obtain⟨t,C,rfl⟩:=Q2 v;obtain⟨Z,Y⟩:=I C;exact⟨λA hAc=>((f t Z).2 ⟨A.1,(Q3 A.2).1⟩ (hAc.trans Y.symm)).1,λA hAc=>((f t Z).2 ⟨A.1,(Q3 A.2).1⟩ (hAc.trans Y.symm)).2⟩};{intro c1 c2 u;rw [Qm];intro p S P;obtain⟨t1,E,rfl⟩:=Q2 S;obtain⟨t2,D,v1⟩:=Q2 P;have V:t1.1≠t2.1:=λh=>u ((I E).2.symm.trans (h.trans (I D).2));exact(d t1 (I E).1 t2 (I D).1 (λh=>V (Q7 Qq h))).2 V v1.symm}
 {
 intro x v0;change #((G\univ.biUnion M).filter (·.1=x))<=n - 1 - 6;have F:(T.filter (·.2.1=x)).image Qv⊆G.filter (·.1=x):=λp v=>by
  obtain⟨t,C,rfl⟩:=Q2 v;exact J ⟨(f t (I C).1).1,(I C).2⟩
 have w:(T.filter (·.2.1=x)).image Qv⊆univ.biUnion M:=λp v=>by
  obtain⟨t,C,rfl⟩:=Q2 v;exact Z1 ⟨t.1,Qd _,Qw ⟨t,J ⟨(I C).1,rfl⟩,rfl⟩⟩
 have H:QR Qv (T.filter (·.2.1=x):Set (Fin 6×Fin n×Fin n)):=λt1 S t2 P h=>by
  by_contra u
  by_cases N:t1.1=t2.1;{exact((d t1 (I S).1 t2 (I P).1 u).1 N).1 (Q7 Qq h)};{exact(d t1 (I S).1 t2 (I P).1 u).2 N h}
 have z:(G\univ.biUnion M).filter (·.1=x)⊆(G.filter (·.1=x))\(T.filter (·.2.1=x)).image Qv:=λp v=>Qg ⟨J ⟨(Q3 (I v).1).1,(I v).2⟩,λhm=>(Q3 (I v).1).2 (w hm)⟩;have N:=Q1 z;rw [Qh F,QF H] at N;dsimp only [G,U] at N ⊢;have:=o x v0;omega}
 {
 intro y hy;change #((G\univ.biUnion M).filter (·.2=y))<=n - 1 - 6
 by_cases X:y∈W
 {
 have F:(T.filter (·.2.2=y)).image Qv⊆G.filter (·.2=y):=λp v=>by
  obtain⟨t,C,rfl⟩:=Q2 v;exact J ⟨(f t (I C).1).1,(I C).2⟩
 have w:(T.filter (·.2.2=y)).image Qv⊆univ.biUnion M:=λp v=>by
  obtain⟨t,C,rfl⟩:=Q2 v;exact Z1 ⟨t.1,Qd _,Qw ⟨t,J ⟨(I C).1,rfl⟩,rfl⟩⟩
 have H:QR Qv (T.filter (·.2.2=y):Set (Fin 6×Fin n×Fin n)):=λt1 S t2 P h=>by
  by_contra u
  by_cases N:t1.1=t2.1;{exact((d t1 (I S).1 t2 (I P).1 u).1 N).2 (Q7 Qv h)};{exact(d t1 (I S).1 t2 (I P).1 u).2 N h}
 have z:(G\univ.biUnion M).filter (·.2=y)⊆(G.filter (·.2=y))\(T.filter (·.2.2=y)).image Qv:=λp v=>Qg ⟨J ⟨(Q3 (I v).1).1,(I v).2⟩,λhm=>(Q3 (I v).1).2 (w hm)⟩;have N:=Q1 z;rw [Qh F,QF H] at N;dsimp only [G,U] at N ⊢;have:=g y hy;have:=m y X;omega}
 {have v3:#(G.filter (·.2=y))<=3:=(by by_contra h4;exact X (J ⟨hy,by omega⟩));have P:=Q1 (QW (λe:Fin n×Fin n=>e.2=y) (Zo (s:=G) (t:=univ.biUnion M)));omega}}
lemma Jr {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n))
    (hlin:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1)
    {a:Finset (Fin n)} (ha:a∈(L.erase b).filter (λe=>2<=#(e∩(univ\b))))
    {x y:Fin n} (hx:x∈a∩b) (hy:y∈a∩(univ\b)) :
    (x,y)∉(b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L):=λhG=>by
  have hxy:x≠y:=λh=>Q8 (QL:Disjoint b (univ\b)) (K hx).2 (h▸(K hy).2)
  have haL:=(O (I ha).1).2
  have hne:a≠{x,y}:=λheq=>by
    have hsub:(a∩(univ\b))⊆{y}:=λz hz=>by
      have hz1:z∈({x,y}:Finset (Fin n)):=heq▸(K hz).1
      rw [Q0,Q] at hz1
      exact W1 (hz1.resolve_left λh=>Q8 (QL:Disjoint b (univ\b)) (K hx).2 (h▸(K hz).2))
    have h2:=(I ha).2;have:=Q1 hsub;rw [Zd] at this;omega
  have hsub:({x,y}:Finset (Fin n))⊆a∩{x,y}:=λz hz=>by
    simp only [Q0,Q] at hz;rcases hz with rfl|rfl
    · exact R ⟨(K hx).1,Qz _ _⟩
    · exact R ⟨(K hy).1,QG (Qe _)⟩
  have hle1:=hlin a haL {x,y} (I hG).2 hne
  have h2':2<=#(a∩{x,y}):=(Q6 hxy).symm▸Q1 hsub;omega
lemma Js {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (d:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:#(univ\b)=6) {x:Fin n} (f:x∈b) : #(((b×ˢ(univ\b)).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L)).filter (·.1=x)) +∑a∈((L.erase b).filter (λe=>2<=#(e∩(univ\b)))).filter (λa=>x∈a),#(a∩(univ\b))<=6:=by
 let U:=univ\b;let u:=(L.erase b).filter (λe=>2<=#(e∩U));let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);let t:=(G.filter (·.1=x)).image Qv;let s:=(u.filter (λa=>x∈a)).biUnion (λa=>a∩U);have r:#t=#(G.filter (·.1=x)):=QF λp1 h1 p2 h2 h=>Qo ((I h1).2.trans (I h2).2.symm) h;have m:(u.filter (λa=>x∈a):Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 h1 a2 h2 hne=>QA λy hy1 hy2=>by
   have l:x≠y:=λh=>Q8 (QL:Disjoint b U) f (h▸(K hy1).2);have i:({x,y}:Finset (Fin n))⊆a1∩a2:=λz hz=>by
    simp only [Q0,Q] at hz;rcases hz with rfl|rfl
    {exact R ⟨(I h1).2,(I h2).2⟩};{exact R ⟨(K hy1).1,(K hy2).1⟩}
   have v:=d a1 (O (I (I h1).1).1).2 a2 (O (I (I h2).1).1).2 hne;have B:2<=#(a1∩a2):=(Q6 l).symm▸Q1 i;omega
 have q:#s=∑a∈u.filter (λa=>x∈a),#(a∩U):=QI m;have o:Disjoint t s:=QA λy hy1 hy2=>by
  obtain⟨p,j,rfl⟩:=Q2 hy1;obtain⟨a,A,k⟩:=Z0 hy2;exact Jr L b d (I A).1 (R ⟨(I A).2,f⟩) k
   (by have:(x,p.2)=p:=Qo (I j).2.symm rfl;rw [this];exact(I j).1)
 have i:t∪s⊆U:=QY
  (λy hy=>by obtain⟨p,j,rfl⟩:=Q2 hy;exact(Qs (I (I j).1).1).2)
  (Z6 λ_ _=>Qt)
 have w:=Q1 i;rw [QN o,r,q,g] at w;exact w
set_option maxHeartbeats 600000 in
lemma Jt {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (D:b∈L) (m:∀a∈L,2<=#a) (k:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (o:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:#(univ\b)=6) (C:#b=4) (E:n=10) (g:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))=2) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 let U:=univ\b;change #U=6 at l;let M:=(L.erase b).filter (λa=>2<=#(a∩U));let v5:=b.filter (λx=>∀a∈M,x∉a);let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);change ∀a∈M,#(a∩U)=2 at g;have te:#M=15:=by
  have r6:=PM.Wn L b D k o;change ∑a∈M,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at r6;have hs:∑a∈M,#(a∩U)*(#(a∩U) - 1)=2*#M:=by
   calc _=∑_a∈M,2:=Qu rfl λa ha=>by rw [g a ha]
     _=2*#M:=by rw [Qi,Qj,Qn]
  rw [hs,l] at r6;omega
 have pm:∑a∈M,#(a∩U)=30:=by
  calc _=∑_a∈M,2:=Qu rfl λa ha=>g a ha
    _=30:=by rw [Qi,Qj,te]
 have kv:∀y∈U,#(M.filter (λa=>y∈a))=5:=λy hy=>by
  have rj:(M.filter (λa=>y∈a)).biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Za,Qp,Zi,QV];refine⟨λ⟨_,_,t4,_,k4⟩=>⟨t4,k4⟩,λ⟨t4,k4⟩=>?_⟩;obtain⟨e,sc,si,hze⟩:=o y z t4.symm;have pz:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸si) hy;have H:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
   exact⟨e,⟨J ⟨Qf ⟨pz,sc⟩,(Q6 t4.symm).symm▸Q1 H⟩,si⟩,t4,hze,k4⟩
  have rf:((M.filter (λa=>y∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a1 Z a2 h2 F;change Disjoint _ _;rw [Qm];intro z u8 hz2;have t4:=(O u8).1;have H:({y,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I Z).2,(I h2).2⟩};{exact R ⟨(K (O u8).2).1,(K (O hz2).2).1⟩}
   have hk:=k a1 (O (I (I Z).1).1).2
    a2 (O (I (I h2).1).1).2 F
   have vp:2<=#(a1∩a2):=(Q6 t4.symm).symm▸Q1 H;omega
  have hc:=Q7 Finset.card rj;rw [QI rf,Q9 hy,l] at hc;have Z:∑a∈M.filter (λa=>y∈a),#((a∩U).erase y)=#(M.filter (λa=>y∈a)):=by
   calc _=∑_a∈M.filter (λa=>y∈a),1:=Qu rfl λa ha=>by
         rw [Q9 (R ⟨(I ha).2,hy⟩),g a (I ha).1]
     _=_:=by simp
  omega
 have t9:∀a∈M,∀x∈a∩b,∀y∈a∩U,(x,y)∉G:=λa ha x hx y hy=>Jr L b k ha hx hy;have vn:∀x∈b,#(G.filter (·.1=x))+2*#(M.filter (λa=>x∈a))<=6:=λx vr=>by
  have Z:=Js L b k l vr;have h2:∑a∈M.filter (λa=>x∈a),#(a∩U)=2*#(M.filter (λa=>x∈a)):=(by rw [Qu rfl λa ha=>g a (I ha).1,Qi,Qj,Qn]);change #(G.filter (·.1=x))+∑a∈M.filter (λa=>x∈a),#(a∩U)<=6 at Z;omega
 let eU:Fin 6≃U:=(Fintype.equivFinOfCardEq (by rw [Z8];exact l)).symm;have p4:∀p:Fin 6×Fin 6,p.1.1 < p.2.1->∃e∈M,e∩U={(eU p.1).1,(eU p.2).1}:=λ⟨u,v⟩ gr=>by
  dsimp only at gr;have F:(eU u).1≠(eU v).1:=λh=>by have h':=eU.injective (Q4 h);rw [h'] at gr;omega
  obtain⟨e,tx,qz,qx,_⟩:=CL.WH k o (eU u).2 (eU v).2 F;have H:({(eU u).1,(eU v).1}:Finset (Fin n))⊆e∩U:=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl
   {exact R ⟨qz,(eU u).2⟩};{exact R ⟨qx,(eU v).2⟩}
  exact⟨e,tx,(QC H (by rw [g e tx,Q6 F])).symm⟩
 have tr:∀a∈M,∃u v:Fin 6,u.1 < v.1/\a∩U={(eU u).1,(eU v).1}:=λa ha=>by
  obtain⟨y1,y2,vk,q5⟩:=QX (g a ha);have h1U:=(K (q5.symm▸Qz y1 {y2})).2;have h2U:=(K (q5.symm▸QG (Qe y2))).2;let i1:=eU.symm ⟨y1,h1U⟩;let i2:=eU.symm ⟨y2,h2U⟩;have sz:i1≠i2:=λh=>vk (Q7 Subtype.val (eU.symm.injective h))
  by_cases ra:i1.1 < i2.1;{exact⟨i1,i2,ra,by rw [q5];simp [i1,i2]⟩};{exact⟨i2,i1,by have:i1.1≠i2.1:=λh=>sz (Fin.ext h);omega,by rw [q5,pair_comm];simp [i1,i2]⟩}
 have vf:∀(r s u' v':Fin 6),r.1 < s.1->u'.1 < v'.1->({(eU r).1,(eU s).1}:Finset (Fin n))={(eU u').1,(eU v').1}->r=u'/\s=v':=λr s u' v' hrs huv' hset=>by
  have Z:(eU r).1∈({(eU u').1,(eU v').1}:Finset (Fin n)):=hset▸by simp
  have h2:(eU s).1∈({(eU u').1,(eU v').1}:Finset (Fin n)):=hset▸by simp
  simp only [Q0,Q] at Z h2;rcases Z with h1'|h1'<;>rcases h2 with vp|vp
  {have:=Q7 Fin.val (eU.injective (Q4 h1'));have:=Q7 Fin.val (eU.injective (Q4 vp));omega};{exact⟨eU.injective (Q4 h1'),eU.injective (Q4 vp)⟩};{have:=Q7 Fin.val (eU.injective (Q4 h1'));have:=Q7 Fin.val (eU.injective (Q4 vp));omega};{have:=Q7 Fin.val (eU.injective (Q4 h1'));have:=Q7 Fin.val (eU.injective (Q4 vp));omega}
 have gz:∀a1∈M,∀a2∈M,a1∩U=a2∩U->a1=a2:=λa1 Z a2 h2 W=>by
  by_contra F;have H:a1∩U⊆a1∩a2:=λz hz=>R ⟨(K hz).1,(K (W▸hz)).1⟩;have hk:=k a1 (O (I Z).1).2 a2 (O (I h2).1).2 F;have:=Q1 H;rw [g a1 Z] at this;omega
 by_cases h5:∃c5:M->Fin 5,∀A B:M,A≠B->(A.1∩B.1).Nonempty->c5 A≠c5 B
 {
 obtain⟨c5,g2⟩:=h5;have g8:∀d:Fin 5,#(M.attach.filter (λA=>c5 A=d))<=3:=λd=>by
  let S:=(M.attach.filter (λA=>c5 A=d)).image Subtype.val;have k7:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 Z a2 h2 F=>by
   obtain⟨A1,kz,rfl⟩:=Q2 Z;obtain⟨A2,g3,rfl⟩:=Q2 h2;exact QA λz z1 z2=>g2 A1 A2 (λh=>F (Q7 Subtype.val h))
    ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I kz).2.trans (I g3).2.symm)
  have ro:2*#S<=6:=by
   calc _=∑_a∈S,2:=by rw [Qi,Qj,Qn]
     _=∑a∈S,#(a∩U):=Qu rfl λa ha=>by obtain⟨A,_,rfl⟩:=Q2 ha;exact(g A.1 A.2).symm
     _=#(S.biUnion (λa=>a∩U)):=(QI k7).symm
     _<=#U:=Q1 (Z6 λ_ _=>Qt)
     _=6:=l
  rw [QJ _ Subtype.val_injective] at ro;omega
 have kb:∀d:Fin 5,#(M.attach.filter (λA=>c5 A=d))=3:=λd=>by
  have hsum5:∑j:Fin 5,#(M.attach.filter (λA=>c5 A=j))=15:=by
   have k7:((univ:Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint (λj=>M.attach.filter (λA=>c5 A=j)):=λj1 _ j2 _ F=>by change Disjoint _ _;rw [Qm];intro A Z h2;exact F ((I Z).2.symm.trans (I h2).2)
   rw [<- QI k7];have qy:univ.biUnion (λj:Fin 5=>M.attach.filter (λA=>c5 A=j))=M.attach:=(by ext A;simp);rw [qy,Zm,te]
  have hrest:∑j∈(univ:Finset (Fin 5)).erase d,#(M.attach.filter (λA=>c5 A=j))<=12:=by
   calc _<=∑_j∈(univ:Finset (Fin 5)).erase d,3:=QB λj _=>g8 j
     _=12:=by rw [Qi,Qj,Q9 (Qd d)];decide
  have ql:=Zt (univ:Finset (Fin 5)) (λj=>#(M.attach.filter (λA=>c5 A=j))) (Qd d);have:=g8 d;omega
 by_cases hB4:#v5=4
 {
 have qa:v5=b:=QC (Qc _ _) (by rw [hB4,C]);have q4:∀a∈L.erase b,#a=2:=λa ha=>by
  have haL:=(O ha).2;have F:=(O ha).1;have H:a⊆(a∩b)∪(a∩U):=λz hz=>by
   by_cases g1:z∈b;exact QU _ (R ⟨hz,g1⟩)
   exact Z3 _ (R ⟨hz,Qg ⟨Qd _,g1⟩⟩)
  by_cases pa:a∈M
  {
 have h7:Disjoint a b:=Zx.mpr λx vr=>by have pk:x∈v5:=qa.symm▸vr;exact(I pk).2 a pa
 have W:a∩U=a:=QC Zu (by
  have:a⊆a∩U:=λz hz=>R ⟨hz,Qg ⟨Qd _,λg1=>Q8 h7 hz g1⟩⟩
  exact Q1 this)
 rw [<- W];exact g a pa}
  {have hle1U:#(a∩U)<=1:=(by by_contra h2;exact pa (J ⟨ha,by omega⟩));have rb:=k a haL b D F;have:=m a haL;have:=(Q1 H).trans (Zk _ _);omega}
 exact NB.Wg L b D m k λa ha F=>q4 a (Qf ⟨F,ha⟩)}
 by_cases hB0:#v5=0
 {
 let h9:↑(M\∅)->Fin 5:=λA=>c5 ⟨A.1,(Q3 A.2).1⟩;have g9:∀A B:↑(M\∅),A≠B->(A.1∩B.1).Nonempty->h9 A≠h9 B:=λA B F kr=>g2 _ _ (λh=>F (Q4 (by injection h))) kr;have t7:∀d:Fin 5,∃A:↑(M\∅),h9 A=d:=λd=>by
  obtain⟨A,hA⟩:=Qb (by rw [kb d];decide:0<#(M.attach.filter (λA=>c5 A=d)));exact⟨⟨A.1,Qg ⟨A.2,Ql _⟩⟩,(I hA).2⟩
 refine PM.Wv L b D m k o ∅ (Zb _)
  (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) h9 g9 (by omega) (by change 2<=#U;omega) t7 ?_
 dsimp only;have tc:=PM.Wt L b ∅ h9 g9;dsimp only at tc;have hse:∑a∈M\∅,#(a∩U)=30:=(by rw [Zf];exact pm);let Sl:=((univ:Finset (Fin 5))×ˢU).filter (λcy=>∀A:↑(M\∅),h9 A=cy.1->cy.2∉A.1);have hSl0:#Sl=0:=(by change #Sl+∑a∈M\∅,#(a∩U)=5*#U at tc;rw [l,hse] at tc;omega)
 refine⟨by change 2*#v5<=#Sl;omega,λc=>by change #(Sl.filter (·.1=c))<=#Sl - #v5;have:=Q1 (Qc (·.1=c) Sl);omega,
  λy=>by change #(Sl.filter (·.2=y))<=#Sl - #v5;have:=Q1 (Qc (·.2=y) Sl);omega⟩}
 have kg:∀v0:Finset (Finset (Fin n)),v0⊆M->(∀a∈v0,Disjoint a b)->(∀a1∈v0,∀a2∈v0,a1≠a2->Disjoint a1 a2)->(2*#v5<=2*#v0)->(∀d:Fin 5,#((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∉v0)) ≥ 2)->2<=2*#v0 - #v5->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro v0 gl hIb qn h2B kc h2le;let h9:↑(M\v0)->Fin 5:=λA=>c5 ⟨A.1,(Q3 A.2).1⟩;have g9:∀A B:↑(M\v0),A≠B->(A.1∩B.1).Nonempty->h9 A≠h9 B:=λA B F kr=>g2 _ _ (λh=>F (Q4 (by injection h))) kr;have t7:∀d:Fin 5,∃A:↑(M\v0),h9 A=d:=λd=>by
   obtain⟨A,hA⟩:=Qb (by have:=kc d;omega:0<#((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∉v0)));exact⟨⟨A.1,Qg ⟨A.2,(I hA).2⟩⟩,(I (I hA).1).2⟩
  refine PM.Wv L b D m k o v0 gl hIb qn h9 g9 (by omega) (by change 2<=#U;omega) t7 ?_;dsimp only;have tc:=PM.Wt L b v0 h9 g9;dsimp only at tc;have hI_sum:∑a∈v0,#(a∩U)=2*#v0:=by
   calc _=∑_a∈v0,2:=Qu rfl λa ha=>g a (gl ha)
     _=2*#v0:=by rw [Qi,Qj,Qn]
  have r6:=Zv gl (f:=λa=>#(a∩U));let Sl:=((univ:Finset (Fin 5))×ˢU).filter (λcy=>∀A:↑(M\v0),h9 A=cy.1->cy.2∉A.1);have hSl_eq:#Sl=2*#v0:=(by change #Sl+∑a∈M\v0,#(a∩U)=5*#U at tc;rw [l] at tc;omega);refine⟨by change 2*#v5<=#Sl;omega,λc=>?_,λy=>?_⟩
  {
 change #(Sl.filter (·.1=c))<=#Sl - #v5;let S:=((M.attach.filter (λA=>c5 A=c)).filter (λA=>A.1∉v0)).image Subtype.val;have k7:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 Z a2 h2 F=>by
  obtain⟨A1,kz,rfl⟩:=Q2 Z;obtain⟨A2,g3,rfl⟩:=Q2 h2;exact QA λz z1 z2=>g2 A1 A2 (λh=>F (Q7 Subtype.val h))
   ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩
   ((I (I kz).1).2.trans (I (I g3).1).2.symm)
 have rh:4<=#(S.biUnion (λa=>a∩U)):=by
  rw [QI k7]
  calc 4<=2*#S:=by rw [QJ _ Subtype.val_injective];have:=kc c;omega
    _=∑_a∈S,2:=by rw [Qi,Qj,Qn]
    _=_:=Qu rfl λa ha=>by obtain⟨A,_,rfl⟩:=Q2 ha;exact(g A.1 A.2).symm
 have H:(Sl.filter (·.1=c)).image Qv⊆U\S.biUnion (λa=>a∩U):=λz hz=>by
  obtain⟨p,hp,rfl⟩:=Q2 hz;obtain⟨pn,hpc⟩:=I hp;refine Qg ⟨(Qs (I pn).1).2,λhU'=>?_⟩;obtain⟨a,q6,hza⟩:=Z0 hU';obtain⟨A,hA,rfl⟩:=Q2 q6;exact(I pn).2 ⟨A.1,Qg ⟨A.2,(I hA).2⟩⟩
   ((I (I hA).1).2.trans hpc.symm) (K hza).1
 have vh:QR Qv (Sl.filter (·.1=c):Set (Fin 5×Fin n)):=λp1 Z p2 h2 h=>Qo ((I Z).2.trans (I h2).2.symm) h;have hle2:#(Sl.filter (·.1=c))<=2:=(by rw [<- QF vh];exact(Q1 H).trans (by rw [Qh (Z6 λ_ _=>Qt),l];omega));omega}
  {
 change #(Sl.filter (·.2=y))<=#Sl - #v5
 by_cases pi:y∈U
 {
 have hI0_y:#(v0.filter (λa=>y∈a))<=1:=by
  by_contra uo;have h2:2<=#(v0.filter (λa=>y∈a)):=(by omega);obtain⟨a1,Z⟩:=Qb (by omega:0<#(v0.filter (λa=>y∈a)));obtain⟨a2,rn⟩:=Qb (by rw [Q9 Z];omega:0<#((v0.filter (λa=>y∈a)).erase a1));exact Q8 (qn a1 (I Z).1 a2 (I (Q5 rn)).1 (O rn).1.symm)
   (I Z).2 (I (Q5 rn)).2
 let Sy:=(M\v0).filter (λa=>y∈a);have hSy4:4<=#Sy:=by
  have W:Sy=(M.filter (λa=>y∈a))\(v0.filter (λa=>y∈a)):=(by ext a;simp [Sy];tauto);have H:v0.filter (λa=>y∈a)⊆M.filter (λa=>y∈a):=QW _ gl;rw [W,Qh H,kv y pi];omega
 let s4:=Sy.attach.image (λa=>h9 ⟨a.1,(I a.2).1⟩);have hForb:4<=#s4:=by
  have vh:QP (λa:Sy=>h9 ⟨a.1,(I a.2).1⟩):=by
   intro a1 a2 W;by_contra F;exact g9 ⟨a1.1,(I a1.2).1⟩ ⟨a2.1,(I a2.2).1⟩
    (λh=>F (Q4 (by injection h)))
    ⟨y,R ⟨(I a1.2).2,(I a2.2).2⟩⟩ W
  rw [QJ _ vh,Zm];exact hSy4
 have H:(Sl.filter (·.2=y)).image Qq⊆univ\s4:=λc hc=>by
  obtain⟨p,hp,rfl⟩:=Q2 hc;obtain⟨pn,hpy⟩:=I hp;refine Qg ⟨Qd _,λhF=>?_⟩;obtain⟨a,_,ha⟩:=Q2 hF;exact(I pn).2 ⟨a.1,(I a.2).1⟩ ha (hpy.symm▸(I a.2).2)
 have vh:QR Qq (Sl.filter (·.2=y):Set (Fin 5×Fin n)):=λp1 Z p2 h2 h=>Qo h ((I Z).2.trans (I h2).2.symm);have hk:#(Sl.filter (·.2=y))<=1:=by
  calc _=#((Sl.filter (·.2=y)).image Qq):=(QF vh).symm
    _<=#(univ\s4):=Q1 H
    _=5 - #s4:=by rw [Qh (QS _),QO,QZ]
    _<=1:=by omega
 omega}
 {have ut:Sl.filter (·.2=y)=∅:=Zs λp hp=>pi ((I hp).2▸(Qs (I (I hp).1).1).2);rw [ut,ZI];omega}}
 by_cases hB3:#v5=3
 {
 have q3:#(b\v5)=1:=(by rw [Qh (Qc _ _)];change #b - #v5=1;omega);obtain⟨x0,vv⟩:=Qr q3;have vc:x0∈b:=(Q3 (vv▸Qe x0)).1;let tg:=M.filter (λa=>x0∈a);have rr:#tg<=3:=(by have:=vn x0 vc;change #(G.filter (·.1=x0))+2*#tg<=6 at this;omega);let vb:Fin 15->Fin 3->Finset (Fin n):=λp i=>(p4 (CL.pm6 p i) (CL.WS p i)).choose;have k8:∀p i,vb p i∈M:=λp i=>(p4 (CL.pm6 p i) (CL.WS p i)).choose_spec.1;have vd:∀p i,vb p i∩U={(eU (CL.pm6 p i).1).1,(eU (CL.pm6 p i).2).1}:=λp i=>(p4 (CL.pm6 p i) (CL.WS p i)).choose_spec.2;let PM:Fin 15->Finset (Finset (Fin n)):=λp=>univ.image (vb p);have gf:∀p,QP (vb p):=λp i1 i2 W=>by
  by_contra F;have h7:=CL.WT p i1 i2 F;have Z:(eU (CL.pm6 p i1).1).1∈({(eU (CL.pm6 p i2).1).1,(eU (CL.pm6 p i2).2).1}:Finset (Fin n)):=(by rw [<- vd p i2,<- W,vd p i1];simp);simp only [Q0,Q] at Z;rcases Z with h|h
  {exact h7.1 (eU.injective (Q4 h))};{exact h7.2.1 (eU.injective (Q4 h))}
 have vx:∀p,#(PM p)=3:=λp=>by rw [QJ _ (gf p)];decide
 let vy:Finset (Fin 15):=univ.filter (λp=>∃i:Fin 3,vb p i∈tg);have rz:#vy<=9:=by
  have H:vy⊆tg.attach.biUnion (λe=>univ.filter (λp:Fin 15=>∃i:Fin 3,vb p i=e.1)):=λp hp=>by
   obtain⟨i,hi⟩:=(I hp).2;exact Z1 ⟨⟨vb p i,hi⟩,QH _ _,J ⟨Qd _,⟨i,rfl⟩⟩⟩
  calc #vy<=∑e∈tg.attach,#(univ.filter (λp:Fin 15=>∃i:Fin 3,vb p i=e.1)):=(Q1 H).trans Zz
    _<=∑_e∈tg.attach,3:=QB λe _=>by
        obtain⟨u,v,gr,heU⟩:=tr e.1 (I e.2).1;have r5:univ.filter (λp:Fin 15=>∃i:Fin 3,vb p i=e.1)⊆
            univ.filter (λp:Fin 15=>∃i:Fin 3,CL.pm6 p i=(u,v)):=λp hp=>by
          obtain⟨i,hi⟩:=(I hp).2;have kq:=vf _ _ u v (CL.WS p i) gr ((vd p i).symm.trans (by rw [hi,heU]));exact J ⟨Qd _,⟨i,Qo kq.1 kq.2⟩⟩
        exact(Q1 r5).trans (Z5 (Jn u v gr))
    _=3*#tg:=by rw [Qi,Qj,Zm,Qn]
    _<=9:=by omega
 let ke:Finset (Fin 15):=univ.filter (λp=>∃d:Fin 5,PM p=(M.attach.filter (λA=>c5 A=d)).image Subtype.val)
 have pc:QP PM:=λp1 p2 W=>Jp p1 p2 (by
  ext uv;simp only [Z4,Qd,Z2];constructor
  {rintro⟨i,rfl⟩;have hm:vb p1 i∈PM p2:=W▸ZE _ (Qd i);obtain⟨j,_,hj⟩:=Q2 hm;have kq:=vf _ _ _ _ (CL.WS p2 j) (CL.WS p1 i) ((vd p2 j).symm.trans (hj.symm▸vd p1 i));exact⟨j,Qo kq.1 kq.2⟩}
  {
 rintro⟨j,rfl⟩;have hm:vb p2 j∈PM p1:=W.symm▸ZE _ (Qd j);obtain⟨i,_,hi⟩:=Q2 hm;have kq:=vf _ _ _ _ (CL.WS p1 i) (CL.WS p2 j) ((vd p1 i).symm.trans (hi.symm▸vd p2 j))
 exact⟨i,Qo kq.1 kq.2⟩})
 have ry:#ke<=5:=by
  let f:ke->Fin 5:=λp=>(I p.2).2.choose;have ps:QP f:=λp1 p2 W=>by
   change (I p1.2).2.choose=(I p2.2).2.choose at W;exact Q4 (pc ((I p1.2).2.choose_spec.trans (W▸(I p2.2).2.choose_spec.symm)))
  have hc:=QJ (univ:Finset ke) ps;have pq:=(Q1 (QS (univ.image f))).trans (by decide:#(univ:Finset (Fin 5))<=5);rw [hc,QO,Z8] at pq;exact pq
 obtain⟨p0,tq⟩:=Qb (by
  have hle14:#(vy∪ke)<=14:=(Zk _ _).trans (by omega)
  rw [Qh (QS _),QO,QZ];omega:0<#(univ\(vy∪ke)))
 have s8:p0∉vy:=λh=>(Q3 tq).2 (QU _ h);have s7:p0∉ke:=λh=>(Q3 tq).2 (Z3 _ h);have vu:PM p0⊆M:=λa ha=>by obtain⟨i,_,rfl⟩:=Q2 ha;exact k8 p0 i
 have kh:∀a∈PM p0,Disjoint a b:=λa ha=>by
  obtain⟨i,_,rfl⟩:=Q2 ha;rw [Qm];intro x u9 vr
  by_cases pk:x∈v5;{exact(I pk).2 _ (k8 p0 i) u9};{have sl:x∈b\v5:=Qg ⟨vr,pk⟩;rw [vv,Q] at sl;exact s8 (J ⟨Qd _,⟨i,J ⟨k8 p0 i,sl▸u9⟩⟩⟩)}
 have gm:∀a1∈PM p0,∀a2∈PM p0,a1≠a2->Disjoint a1 a2:=λa1 Z a2 h2 F=>by
  obtain⟨i1,_,rfl⟩:=Q2 Z;obtain⟨i2,_,rfl⟩:=Q2 h2;have hi:i1≠i2:=λh=>F (by rw [h]);have h7:=CL.WT p0 i1 i2 hi;refine CL.WG ?_ (λ⟨x,vr,hx1,_⟩=>Q8 (kh _ Z) hx1 vr);rw [vd p0 i1,vd p0 i2,Qm];intro z z1 z2;simp only [Q0,Q] at z1 z2;rcases z1 with rfl|rfl<;>rcases z2 with h|h
  {exact h7.1 (eU.injective (Q4 h))};{exact h7.2.1 (eU.injective (Q4 h))};{exact h7.2.2.1 (eU.injective (Q4 h))};{exact h7.2.2.2 (eU.injective (Q4 h))}
 refine kg (PM p0) vu kh gm (by rw [vx p0];omega) (λd=>?_) (by rw [vx p0];omega);let Cd:=(M.attach.filter (λA=>c5 A=d)).image Subtype.val;have kd:#Cd=3:=(by rw [QJ _ Subtype.val_injective];exact kb d);have pf:#(Cd∩PM p0)<=1:=by
  by_contra uo;have tv:2<=#(Cd∩PM p0):=(by omega);obtain⟨a1,vs⟩:=Qb (by omega:0<#(Cd∩PM p0));obtain⟨a2,gy⟩:=Qb (by rw [Q9 vs];omega:0<#((Cd∩PM p0).erase a1));have h8:=Q5 gy;have g0:a1≠a2:=(O gy).1.symm
  obtain⟨a3,sg⟩:=Qb (by
   rw [Qh (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl;exact(K vs).1;exact(K h8).1),kd,Q6 g0];decide:0<#(Cd\{a1,a2}))
  obtain⟨b3,sf⟩:=Qb (by
   rw [Qh (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl;exact(K vs).2;exact(K h8).2),vx p0,Q6 g0];decide:0<#(PM p0\{a1,a2}))
  have gn:∀x∈Cd,∀y∈Cd,x≠y->Disjoint (x∩U) (y∩U):=λx hx y hy qu=>by
   obtain⟨X,hX,rfl⟩:=Q2 hx;obtain⟨Y,hY,rfl⟩:=Q2 hy;exact QA λz z1 z2=>g2 X Y (λh=>qu (Q7 Subtype.val h))
    ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I hX).2.trans (I hY).2.symm)
  have vw:a3≠a1/\a3≠a2:=(by have h:=(Q3 sg).2;simp only [Q0,Q] at h;tauto);have tz:b3≠a1/\b3≠a2:=(by have h:=(Q3 sf).2;simp only [Q0,Q] at h;tauto);have sw:a3∩U=b3∩U:=by
   have pb:a3∩U⊆U\((a1∩U)∪(a2∩U)):=λz hz=>Qg ⟨(K hz).2,λhu=>by
    rw [QT] at hu;rcases hu with h|h
    {exact Q8 (gn a3 (Q3 sg).1 a1 (K vs).1 vw.1) hz h}
    {exact Q8 (gn a3 (Q3 sg).1 a2 (K h8).1 vw.2) hz h}⟩
   have p9:b3∩U⊆U\((a1∩U)∪(a2∩U)):=λz hz=>Qg ⟨(K hz).2,λhu=>by
    rw [QT] at hu;rcases hu with h|h
    {exact Q8 ((gm b3 (Q3 sf).1 a1 (K vs).2 tz.1).mono Zu Zu) hz h}
    {exact Q8 ((gm b3 (Q3 sf).1 a2 (K h8).2 tz.2).mono Zu Zu) hz h}⟩
   have gs:#((a1∩U)∪(a2∩U))=4:=(by rw [QN (gn a1 (K vs).1 a2 (K h8).1 g0),g a1 (vu (K vs).2),g a2 (vu (K h8).2)]);have ko:#(U\((a1∩U)∪(a2∩U)))=2:=(by rw [Qh (QY Qt Qt),l,gs]);have rk:a3∈M:=(by obtain⟨A3,_,rfl⟩:=Q2 (Q3 sg).1;exact A3.2);exact(QC pb (by rw [ko,g a3 rk])).trans
    (QC p9 (by rw [ko,g b3 (vu (Q3 sf).1)])).symm
  have uz:a3=b3:=gz a3 (by obtain⟨A3,_,rfl⟩:=Q2 (Q3 sg).1;exact A3.2) b3 (vu (Q3 sf).1) sw;have q9:Cd={a1,a2,a3}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl;exact(K vs).1;exact(K h8).1;exact(Q3 sg).1) (by rw [QQ (by simp [g0,vw.1.symm]),Q6 vw.2.symm,kd])).symm;have q8:PM p0={a1,a2,a3}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl;exact(K vs).2;exact(K h8).2;exact uz▸(Q3 sf).1) (by rw [QQ (by simp [g0,vw.1.symm]),Q6 vw.2.symm,vx p0])).symm;exact s7 (J ⟨Qd _,⟨d,q8.trans q9.symm⟩⟩)
 have rd:((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∉PM p0)).image Subtype.val=Cd\(Cd∩PM p0):=by
  ext a;simp only [Z4,Qp,QH,Z2,Zj,QV,Cd];constructor
  {rintro⟨A,⟨qc,hAn⟩,rfl⟩;exact⟨⟨A,qc,rfl⟩,λh=>hAn h.2⟩};{rintro⟨⟨A,qc,rfl⟩,hnot⟩;exact⟨A,⟨qc,λh=>hnot ⟨⟨A,qc,rfl⟩,h⟩⟩,rfl⟩}
 rw [<- QJ _ Subtype.val_injective,rd,Qh Zu,kd];omega}
 have hB12:1<=#v5/\#v5<=2:=(by have un:#v5<=4:=(Q1 (Qc _ _)).trans (Z5 C);omega);let v6:=M.filter (λa=>Disjoint a b);have ky:∀y∈U,2<=#(v6.filter (λa=>y∈a)):=λy hy=>by
  let k3:=(M.filter (λa=>y∈a)).filter (λa=>¬Disjoint a b);have rt:#k3<=3:=by
   have kp:∀a∈k3,∃x∈b\v5,x∈a:=λa ha=>by
    obtain⟨x,hx⟩:=Zr (I ha).2;exact⟨x,Qg ⟨(K hx).2,λhB=>(I hB).2 a (I (I ha).1).1 (K hx).1⟩,(K hx).1⟩
   let fx:k3->Fin n:=λa=>(kp a.1 a.2).choose;have p3:QP fx:=λa1 a2 W=>by
    by_contra F;have qu:fx a1≠y:=λh=>Q8 (QL:Disjoint b U) (h▸(Q3 (kp a1.1 a1.2).choose_spec.1).1) hy;have H:({fx a1,y}:Finset (Fin n))⊆a1.1∩a2.1:=λz hz=>by
     simp only [Q0,Q] at hz;rcases hz with rfl|rfl
     {exact R ⟨(kp a1.1 a1.2).choose_spec.2,W▸(kp a2.1 a2.2).choose_spec.2⟩};{exact R ⟨(I (I a1.2).1).2,(I (I a2.2).1).2⟩}
    have hk:=k a1.1 (O (I (I (I a1.2).1).1).1).2
     a2.1 (O (I (I (I a2.2).1).1).1).2 (λh=>F (Q4 h))
    have vp:2<=#(a1.1∩a2.1):=(Q6 qu).symm▸Q1 H;omega
   have H:(univ:Finset k3).image fx⊆b\v5:=λx hx=>by
    obtain⟨a,_,rfl⟩:=Q2 hx;exact(kp a.1 a.2).choose_spec.1
   have rg:#(b\v5)<=3:=(by rw [Qh (Qc _ _)];change #b - #v5<=3;omega)
   calc #k3=#((univ:Finset k3).image fx):=by rw [QJ _ p3,QO,Z8]
     _<=#(b\v5):=Q1 H
     _<=3:=rg
  have sx:M.filter (λa=>y∈a)=v6.filter (λa=>y∈a)∪k3:=(by ext a;simp only [v6,k3,QT,Qp];tauto);have re:Disjoint (v6.filter (λa=>y∈a)) k3:=QA λa Z h2=>(I h2).2 (I (I Z).1).2;have hc:=Q7 Finset.card sx;rw [QN re,kv y hy] at hc;omega
 have rl:6<=#v6:=by
  have hdc:∑y∈U,#(v6.filter (λa=>y∈a))=∑a∈v6,#(a∩U):=by
   calc ∑y∈U,#(v6.filter (λa=>y∈a))
       = ∑y∈U,∑a∈v6,if y∈a then 1 else 0:=Qu rfl λy _=>by rw [W2]
     _=∑a∈v6,∑y∈U,if y∈a then 1 else 0:=sum_comm
     _=∑a∈v6,#(a∩U):=Qu rfl λa _=>by
         rw [<- W2];apply Q7 card;ext y;simp [QV,and_comm]
  have g0:12<=∑y∈U,#(v6.filter (λa=>y∈a)):=by
   calc 12=∑_y∈U,2:=by rw [Qi,Qj,l]
     _<=_:=QB λy hy=>ky y hy
  have hs2:∑a∈v6,#(a∩U)=2*#v6:=by
   calc _=∑_a∈v6,2:=Qu rfl λa ha=>g a (I ha).1
     _=2*#v6:=by rw [Qi,Qj,Qn]
  omega
 have sb:∃e1:v6,∃e2:v6,e1≠e2/\c5 ⟨e1.1,(I e1.2).1⟩=c5 ⟨e2.1,(I e2.2).1⟩:=by
  by_contra gt;push Not at gt;have vh:QP (λA:v6=>c5 ⟨A.1,(I A.2).1⟩):=λA1 A2 W=>by
   by_contra F;exact gt A1 A2 F W
  have hc:=QJ (univ:Finset v6) vh;have pq:=(Q1 (QS ((univ:Finset v6).image (λA=>c5 ⟨A.1,(I A.2).1⟩)))).trans
   (by decide:#(univ:Finset (Fin 5))<=5)
  rw [hc,QO,Z8] at pq;omega
 obtain⟨⟨e1,qg⟩,⟨e2,he2F⟩,he12_s,hcol12⟩:=sb;have uu:e1≠e2:=λh=>he12_s (Q4 h);have kt:=(I qg).1;have p6:=(I he2F).1;have ku:Disjoint e1 e2:=(by rw [W6];by_contra hni;exact g2 ⟨e1,kt⟩ ⟨e2,p6⟩ (λh=>uu (Q7 Subtype.val h)) (Zh hni) hcol12);have gs:#((e1∩U)∪(e2∩U))=4:=(by rw [QN (ku.mono Zu Zu),g e1 kt,g e2 p6])
 obtain⟨z,t5⟩:=Qb (by
  rw [Qh (QY Qt Qt),l,gs];decide:0<#(U\((e1∩U)∪(e2∩U))))
 have k4:=(Q3 t5).1;have qq:z∉e1:=λh=>(Q3 t5).2 (QU _ (R ⟨h,k4⟩));have qp:z∉e2:=λh=>(Q3 t5).2 (Z3 _ (R ⟨h,k4⟩));obtain⟨⟨f,uq⟩,hzf,hcf⟩:∃f:v6,z∈f.1/\c5 ⟨f.1,(I f.2).1⟩≠c5 ⟨e1,kt⟩:=by
  obtain⟨f1,sa⟩:=Qb (by have:=ky z k4;omega:0<#(v6.filter (λa=>z∈a)));obtain⟨f2,qf⟩:=Qb (by rw [Q9 sa];have:=ky z k4;omega:0<#((v6.filter (λa=>z∈a)).erase f1));have pu:=Q5 qf;have ur:f1≠f2:=(O qf).1.symm
  by_cases Z:c5 ⟨f1,(I (I sa).1).1⟩≠c5 ⟨e1,kt⟩;{exact⟨⟨f1,(I sa).1⟩,(I sa).2,Z⟩}
  {
 push Not at Z;refine⟨⟨f2,(I pu).1⟩,(I pu).2,λh2=>?_⟩;exact g2 ⟨f1,(I (I sa).1).1⟩ ⟨f2,(I (I pu).1).1⟩
  (λh=>ur (Q7 Subtype.val h)) ⟨z,R ⟨(I sa).2,(I pu).2⟩⟩ (Z.trans h2.symm)}
 have gv:=(I uq).1;obtain⟨w,sq⟩:=Qr (by rw [Q9 (R ⟨hzf,k4⟩),g f gv]:#((f∩U).erase z)=1);have hw_in:w∈(f∩U).erase z:=sq▸Qe w;have pt:f∩U={z,w}:=(by have:=insert_erase (R ⟨hzf,k4⟩);rw [sq] at this;exact this.symm);obtain⟨⟨eg,p5⟩,hceg,hw_neg,hz_neg⟩:∃eg:v6,c5 ⟨eg.1,(I eg.2).1⟩=c5 ⟨e1,kt⟩/\w∉eg.1/\z∉eg.1:=by
  by_cases qw:w∉e1;{exact⟨⟨e1,qg⟩,rfl,qw,qq⟩};{push Not at qw;exact⟨⟨e2,he2F⟩,hcol12.symm,λhw2=>Q8 ku qw hw2,qp⟩}
 have gg:=(I p5).1;have gw:Disjoint eg f:=CL.WG
  (by rw [pt,Zx];intro q hq;simp only [Q0,Q] at hq;rcases hq with rfl|rfl<;>exact λhm=>by first|exact hz_neg (K hm).1|exact hw_neg (K hm).1)
  (λ⟨x,vr,hx1,_⟩=>Q8 (I p5).2 hx1 vr)
 have g7:eg≠f:=λh=>hz_neg (h▸hzf);refine kg {eg,f}
  (λa ha=>by simp only [Q0,Q] at ha;rcases ha with rfl|rfl<;>assumption)
  (λa ha=>by simp only [Q0,Q] at ha;rcases ha with rfl|rfl;exact(I p5).2;exact(I uq).2)
  (λa1 Z a2 h2 F=>by
   simp only [Q0,Q] at Z h2
   rcases Z with rfl|rfl<;>rcases h2 with rfl|rfl<;>first|exact(F rfl).elim|exact gw|exact gw.symm)
  (by rw [Q6 g7];omega) (λd=>?_) (by rw [Q6 g7];omega)
 have hk:#((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∈({eg,f}:Finset _)))<=1:=by
  by_contra uo;have tv:2<=#((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∈({eg,f}:Finset _))):=(by omega);obtain⟨A1,kz⟩:=Qb (by omega:0<#((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∈({eg,f}:Finset _))));obtain⟨A2,qo⟩:=Qb (by rw [Q9 kz];omega:0<#(((M.attach.filter (λA=>c5 A=d)).filter (λA=>A.1∈({eg,f}:Finset _))).erase A1));have g3:=Q5 qo;have g0:A1≠A2:=(O qo).1.symm;have um:=(I kz).2;have ul:=(I g3).2;have ux:=(I (I kz).1).2;have uw:=(I (I g3).1).2;simp only [Q0,Q] at um ul;rcases um with h1'|h1'<;>rcases ul with vp|vp
  {exact g0 (Q4 (h1'.trans vp.symm))}
  {
 have:c5 ⟨eg,gg⟩=c5 ⟨f,gv⟩:=by
  have rq:A1=⟨eg,gg⟩:=Q4 h1';have rp:A2=⟨f,gv⟩:=Q4 vp;rw [<- rq,<- rp,ux,uw]
 exact hcf (this.symm.trans hceg)}
  {
 have:c5 ⟨eg,gg⟩=c5 ⟨f,gv⟩:=by
  have rq:A1=⟨f,gv⟩:=Q4 h1';have rp:A2=⟨eg,gg⟩:=Q4 vp;rw [<- rq,<- rp,ux,uw]
 exact hcf (this.symm.trans hceg)}
  {exact g0 (Q4 (h1'.trans vp.symm))}
 have ql:=ZK (s:=M.attach.filter (λA=>c5 A=d)) (p:=λA=>A.1∈({eg,f}:Finset _));rw [kb d] at ql;omega}
 obtain⟨cU,gi,tf⟩:=CL.J7 L b D k o l g;have k2:∀d:Fin 3,#(M.attach.filter (λA=>cU A=⟨3+d.1,by omega⟩))=2:=by
  rcases tf with uj|hok;{exfalso;refine h5 ⟨λA=>⟨(cU A).1,by have:=(cU A).isLt;have hn:(cU A).1≠5:=λh=>uj A (Fin.ext h);omega⟩,?_⟩;intro A B F kr W;exact gi A B F kr (Fin.ext (by simpa using Q7 Fin.val W))};{exact hok}
 let v8:=b.filter (λx=>2<=#(M.filter (λa=>x∈a)));have hH3:3<=#v8:=by
  by_contra ra;have hH2:#v8<=2:=(by omega);have vi:∀x∈v8,∃p:Fin 15,∀a1∈M,∀a2∈M,a1≠a2->x∈a1->x∈a2->∀u1 v1 u2 v2:Fin 6,u1.1 < v1.1->u2.1 < v2.1->a1∩U={(eU u1).1,(eU v1).1}->a2∩U={(eU u2).1,(eU v2).1}->(∃i:Fin 3,CL.pm6 p i=(u1,v1))/\(∃j:Fin 3,CL.pm6 p j=(u2,v2)):=λx hx=>by
   have vr:=(I hx).1;have tv:=(I hx).2;obtain⟨a1,vs⟩:=Qb (by omega:0<#(M.filter (λa=>x∈a)));obtain⟨a2,gy⟩:=Qb (by rw [Q9 vs];omega:0<#((M.filter (λa=>x∈a)).erase a1));have h8:=Q5 gy;have g0:=(O gy).1.symm;obtain⟨u1,v1,tk,s3⟩:=tr a1 (I vs).1;obtain⟨u2,v2,tj,s0⟩:=tr a2 (I h8).1;have k9:∀b1∈M,∀b2∈M,b1≠b2->x∈b1->x∈b2->Disjoint (b1∩U) (b2∩U):=λb1 hb1 b2 hb2 F hx1 hx2=>QA λz z1 z2=>by
     have qt:x≠z:=λh=>Q8 (QL:Disjoint b U) vr (h▸(K z1).2);have H:({x,z}:Finset (Fin n))⊆b1∩b2:=λw hw=>by
      simp only [Q0,Q] at hw;rcases hw with rfl|rfl
      {exact R ⟨hx1,hx2⟩};{exact R ⟨(K z1).1,(K z2).1⟩}
     have hk:=k b1 (O (I hb1).1).2 b2 (O (I hb2).1).2 F;have vp:2<=#(b1∩b2):=(Q6 qt).symm▸Q1 H;omega
   have ku:=k9 a1 (I vs).1 a2 (I h8).1 g0 (I vs).2 (I h8).2;have gu:∀r∈({u1,v1}:Finset (Fin 6)),∀s∈({u2,v2}:Finset (Fin 6)),r≠s:=λr hr s hs W=>Q8 ku
     (by rw [s3];simp only [Q0,Q] at hr ⊢;rcases hr with rfl|rfl<;>simp:(eU r).1∈a1∩U)
     (by rw [s0,W];simp only [Q0,Q] at hs ⊢;rcases hs with rfl|rfl<;>simp:(eU r).1∈a2∩U)
   obtain⟨p,ui,s6⟩:=Jo u1 v1 u2 v2 tk tj
    (gu u1 (by simp) u2 (by simp)) (gu u1 (by simp) v2 (by simp)) (gu v1 (by simp) u2 (by simp)) (gu v1 (by simp) v2 (by simp))
   have sy:∀c∈M,x∈c->∀r s:Fin 6,r.1 < s.1->c∩U={(eU r).1,(eU s).1}->∃i:Fin 3,CL.pm6 p i=(r,s):=λc hc hxc r s hrs gi=>by
    by_cases qi:c=a1;{obtain⟨rfl,rfl⟩:=vf r s u1 v1 hrs tk (gi.symm.trans (qi▸s3));exact ui}
    {
 by_cases qh:c=a2;{obtain⟨rfl,rfl⟩:=vf r s u2 v2 hrs tj (gi.symm.trans (qh▸s0));exact s6}
 {
 obtain⟨i1,s9⟩:=ui;obtain⟨i2,ta⟩:=s6;have sz:i1≠i2:=λh=>(gu u1 (by simp) u2 (by simp)) (Qa (s9.symm.trans (h▸ta))).1;obtain⟨i3,pr⟩:=Qb (by rw [Qh (QS ({i1,i2}:Finset (Fin 3))),QO,QZ,Q6 sz];decide:0<#((univ:Finset (Fin 3))\{i1,i2}));have tu:i3≠i1/\i3≠i2:=(by have h:=(Q3 pr).2;simp only [Q0,Q] at h;tauto);have q2:=k9 c hc a1 (I vs).1 qi hxc (I vs).2;have q1:=k9 c hc a2 (I h8).1 qh hxc (I h8).2;have ho:=CL.WT p i3 i1 tu.1;rw [s9] at ho;have hl:=CL.WT p i3 i2 tu.2;rw [ta] at hl;have r4:({(eU r).1,(eU s).1}:Finset (Fin n))⊆U\((a1∩U)∪(a2∩U)):=λz hz=>by
  rw [<- gi] at hz;refine Qg ⟨(K hz).2,λhu=>?_⟩;rw [QT] at hu;rcases hu with h|h
  {exact Q8 q2 hz h};{exact Q8 q1 hz h}
 have t8:({(eU (CL.pm6 p i3).1).1,(eU (CL.pm6 p i3).2).1}:Finset (Fin n))⊆U\((a1∩U)∪(a2∩U)):=λz hz=>by
  simp only [Q0,Q] at hz;rcases hz with rfl|rfl
  {
 refine Qg ⟨(eU _).2,λhu=>?_⟩;rw [QT,s3,s0] at hu;simp only [Q0,Q] at hu;rcases hu with (h|h)|(h|h)
 {exact ho.1 (eU.injective (Q4 h))};{exact ho.2.1 (eU.injective (Q4 h))};{exact hl.1 (eU.injective (Q4 h))}
 {exact hl.2.1 (eU.injective (Q4 h))}}
  {
 refine Qg ⟨(eU _).2,λhu=>?_⟩;rw [QT,s3,s0] at hu;simp only [Q0,Q] at hu;rcases hu with (h|h)|(h|h)
 {exact ho.2.2.1 (eU.injective (Q4 h))};{exact ho.2.2.2 (eU.injective (Q4 h))};{exact hl.2.2.1 (eU.injective (Q4 h))}
 {exact hl.2.2.2 (eU.injective (Q4 h))}}
 have gs:#((a1∩U)∪(a2∩U))=4:=(by rw [QN ku,g a1 (I vs).1,g a2 (I h8).1]);have ko:#(U\((a1∩U)∪(a2∩U)))=2:=(by rw [Qh (QY Qt Qt),l,gs]);have pp:(eU r).1≠(eU s).1:=λh=>by have h':=eU.injective (Q4 h);rw [h'] at hrs;omega
 have qe:=CL.WS p i3;have r9:(eU (CL.pm6 p i3).1).1≠(eU (CL.pm6 p i3).2).1:=λh=>by have h':=eU.injective (Q4 h);rw [h'] at qe;omega
 have sv:({(eU (CL.pm6 p i3).1).1,(eU (CL.pm6 p i3).2).1}:Finset (Fin n))={(eU r).1,(eU s).1}:=(QC t8 (by rw [ko,Q6 r9])).trans
   (QC r4 (by rw [ko,Q6 pp])).symm
 have kq:=vf _ _ r s qe hrs sv;exact⟨i3,Qo kq.1 kq.2⟩}}
   exact⟨p,λb1 hb1 b2 hb2 _ hx1 hx2 r1 s1 r2 s2 hrs1 hrs2 hb1U hb2U=>⟨sy b1 hb1 hx1 r1 s1 hrs1 hb1U,sy b2 hb2 hx2 r2 s2 hrs2 hb2U⟩⟩
  let t3:Finset (Fin 6):=v8.attach.biUnion λx=>univ.filter (λf:Fin 6=>∃j:Fin 5,CL.WO f j=(vi x.1 x.2).choose);have u0:#t3<=4:=by
   calc #t3<=∑x∈v8.attach,#(univ.filter (λf:Fin 6=>∃j:Fin 5,CL.WO f j=(vi x.1 x.2).choose)):=Zz
     _<=∑_x∈v8.attach,2:=QB λx _=>by
         let p:=(vi x.1 x.2).choose;have H:(univ.filter (λf:Fin 6=>∃j:Fin 5,CL.WO f j=p))⊆
             ((univ:Finset (Fin 6×Fin 5)).filter (λfj=>CL.WO fj.1 fj.2=p)).image Qq:=λf hf=>by
           obtain⟨j,hj⟩:=(I hf).2;exact Qw ⟨(f,j),J ⟨Qd _,hj⟩,rfl⟩
         exact(Q1 H).trans (Zy.trans (Z5 (CL.WV p)))
     _=2*#v8:=by rw [Qi,Qj,Zm,Qn]
     _<=4:=by omega
  obtain⟨f0,pv⟩:=Qb (by rw [Qh (QS t3),QO,QZ];omega:0<#(univ\t3));have pw:f0∉t3:=(Q3 pv).2;have vg:∀A:M,∃j:Fin 5,∃u v:Fin 6,u.1 < v.1/\A.1∩U={(eU u).1,(eU v).1}/\∃i:Fin 3,CL.pm6 (CL.WO f0 j) i=(u,v):=λA=>by
   obtain⟨u,v,gr,pg⟩:=tr A.1 A.2;obtain⟨j,i,hij⟩:=CL.WW f0 u v gr;exact⟨j,u,v,gr,pg,i,hij⟩
  refine h5 ⟨λA=>(vg A).choose,λA B F ⟨z,hz⟩ hcol=>?_⟩;obtain⟨u1,v1,tk,pg,i1,s9⟩:=(vg A).choose_spec;obtain⟨u2,v2,tj,rm,i2,ta⟩:=(vg B).choose_spec;dsimp only at hcol;rw [<- hcol] at ta;have tp:i1≠i2:=λh=>by
   have W:=s9.symm.trans (h▸ta);have hu:u1=u2:=(Qa W).1;have hv:v1=v2:=(Qa W).2;exact F (Q4 (gz A.1 A.2 B.1 B.2 (pg.trans (by rw [hu,hv,rm]))))
  have h7:=CL.WT (CL.WO f0 (vg A).choose) i1 i2 tp;rw [s9,ta] at h7
  by_cases g1:z∈b;{have qr:z∈v8:=J ⟨g1,(Q6 (λh=>F (Q4 h))).symm▸Q1 (λw hw=>by simp only [Q0,Q] at hw;rcases hw with rfl|rfl;exact J ⟨A.2,(K hz).1⟩;exact J ⟨B.2,(K hz).2⟩)⟩;obtain⟨⟨j1,hj1⟩,⟨j2,hj2⟩⟩:=(vi z qr).choose_spec A.1 A.2 B.1 B.2 (λh=>F (Q4 h)) (K hz).1 (K hz).2 u1 v1 u2 v2 tk tj pg rm;have r7:=CL.WU (CL.WO f0 (vg A).choose) (vi z qr).choose i1 i2 j1 j2 tp (s9.trans hj1.symm) (ta.trans hj2.symm);exact pw (Z1 ⟨⟨z,qr⟩,QH _ _,J ⟨Qd _,⟨(vg A).choose,r7⟩⟩⟩)}
  {
 have k4:z∈U:=Qg ⟨Qd _,g1⟩;have u7:z∈({(eU u1).1,(eU v1).1}:Finset (Fin n)):=pg▸R ⟨(K hz).1,k4⟩;have u6:z∈({(eU u2).1,(eU v2).1}:Finset (Fin n)):=rm▸R ⟨(K hz).2,k4⟩;simp only [Q0,Q] at u7 u6;rcases u7 with rfl|rfl<;>rcases u6 with h|h
 {exact h7.1 (eU.injective (Q4 h))};{exact h7.2.1 (eU.injective (Q4 h))};{exact h7.2.2.1 (eU.injective (Q4 h))}
 {exact h7.2.2.2 (eU.injective (Q4 h))}}
 obtain⟨x0,vc,kx⟩:∃x0∈b,b.erase x0⊆v8:=by
  by_cases h4:#v8=4;{have pe:v8=b:=QC (Qc _ _) (by rw [h4,C]);obtain⟨x0,vc⟩:=Qb (by omega:0<#b);exact⟨x0,vc,pe.symm▸Z7 x0 b⟩}
  {
 have hHle4:#v8<=4:=(Q1 (Qc _ _)).trans (Z5 C);have Z:#(b\v8)=1:=(by rw [Qh (Qc _ _)];change #b - #v8=1;omega);obtain⟨x0,sn⟩:=Qr Z;have qv:x0∈b\v8:=sn▸Qe x0
 exact⟨x0,(Q3 qv).1,λx hx=>by
  by_contra hnH;have hm:x∈b\v8:=Qg ⟨Q5 hx,hnH⟩
  rw [sn,Q] at hm;exact(O hx).1 hm⟩}
 have k1:∀x∈v8,#(G.filter (·.1=x))<=2:=λx hx=>by
  have vr:=(I hx).1;have tv:=(I hx).2;have:=vn x vr;omega
 let vq:Fin n->Finset (Fin 6):=λy=>univ.filter (λc:Fin 6=>∀A:M,cU A=c->y∉A.1);have ts:∀y∈U,#(vq y)=1:=λy hy=>by
  let Sy:=M.filter (λa=>y∈a);let ph:=Sy.attach.image (λa=>cU ⟨a.1,(I a.2).1⟩);have q7:#ph=5:=by
   have vh:QP (λa:Sy=>cU ⟨a.1,(I a.2).1⟩):=λa1 a2 W=>by
    by_contra F;exact gi ⟨a1.1,(I a1.2).1⟩ ⟨a2.1,(I a2.2).1⟩ (λh=>F (Q4 (by injection h)))
     ⟨y,R ⟨(I a1.2).2,(I a2.2).2⟩⟩ W
   rw [QJ _ vh,Zm];exact kv y hy
  have W:vq y=univ\ph:=(by ext c;simp only [vq,ph,Sy,Qp,Zj,Qd,Z4,QH,Z2,not_exists];refine⟨λh a ha=>h ⟨a.1,(I a.2).1⟩ ha (I a.2).2,λh A hAc hyA=>h ⟨A.1,J ⟨A.2,hyA⟩⟩ hAc⟩);rw [W,Qh (QS _),QO,QZ,q7]
 have k0:∀d:Fin 3,#(M.attach.filter (λA=>cU A=⟨d.1,by omega⟩))=3:=λd=>by
  have tt:∀c:Fin 6,#(M.attach.filter (λA=>cU A=c))<=3:=λc=>by
   let S:=(M.attach.filter (λA=>cU A=c)).image Subtype.val;have k7:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 Z a2 h2 F=>by
    obtain⟨A1,kz,rfl⟩:=Q2 Z;obtain⟨A2,g3,rfl⟩:=Q2 h2;exact QA λz z1 z2=>gi A1 A2 (λh=>F (Q7 Subtype.val h))
     ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I kz).2.trans (I g3).2.symm)
   have ro:2*#S<=6:=by
    calc _=∑_a∈S,2:=by rw [Qi,Qj,Qn]
      _=∑a∈S,#(a∩U):=Qu rfl λa ha=>by obtain⟨A,_,rfl⟩:=Q2 ha;exact(g A.1 A.2).symm
      _=#(S.biUnion (λa=>a∩U)):=(QI k7).symm
      _<=#U:=Q1 (Z6 λ_ _=>Qt)
      _=6:=l
   rw [QJ _ Subtype.val_injective] at ro;omega
  have r0:∑c:Fin 6,#(M.attach.filter (λA=>cU A=c))=15:=by
   have k7:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint (λc=>M.attach.filter (λA=>cU A=c)):=λc1 _ c2 _ F=>by change Disjoint _ _;rw [Qm];intro A Z h2;exact F ((I Z).2.symm.trans (I h2).2)
   rw [<- QI k7];have qy:univ.biUnion (λc:Fin 6=>M.attach.filter (λA=>cU A=c))=M.attach:=(by ext A;simp);rw [qy,Zm,te]
  rw [Fin.sum_univ_six] at r0;have e3:#(M.attach.filter (λA=>cU A=3))=2:=(by simpa using k2 0);have e4:#(M.attach.filter (λA=>cU A=4))=2:=(by simpa using k2 1);have e5:#(M.attach.filter (λA=>cU A=5))=2:=(by simpa using k2 2);have l0:=tt 0;have l1:=tt 1;have l2:=tt 2
  fin_cases d
  {change #(M.attach.filter (λA=>cU A=0))=3;omega};{change #(M.attach.filter (λA=>cU A=1))=3;omega};{change #(M.attach.filter (λA=>cU A=2))=3;omega}
 let P:Fin 6->Finset (Fin n):=λc=>U.filter (λy=>c∈vq y);have vt:∀c:Fin 6,#(P c)=6 - 2*#(M.attach.filter (λA=>cU A=c)):=λc=>by
  let S:=(M.attach.filter (λA=>cU A=c)).image Subtype.val;have k7:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 Z a2 h2 F=>by
   obtain⟨A1,kz,rfl⟩:=Q2 Z;obtain⟨A2,g3,rfl⟩:=Q2 h2;exact QA λz z1 z2=>gi A1 A2 (λh=>F (Q7 Subtype.val h))
    ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I kz).2.trans (I g3).2.symm)
  have W:P c=U\S.biUnion (λa=>a∩U):=by
   ext y;simp only [P,vq,S,Qp,Zj,Za,Z4,QV,QH,Qd,Z2];constructor
   {rintro⟨hy,hm⟩;refine⟨hy,λ⟨a,⟨A,hAc,pe⟩,qs⟩=>hm A hAc (pe▸qs.1)⟩};{rintro⟨hy,hn⟩;exact⟨hy,λA hAc hyA=>hn ⟨A.1,⟨A,hAc,rfl⟩,⟨hyA,hy⟩⟩⟩}
  rw [W,Qh (Z6 λ_ _=>Qt),QI k7,l];have hs:∑a∈S,#(a∩U)=2*#(M.attach.filter (λA=>cU A=c)):=by
   calc _=∑_a∈S,2:=Qu rfl λa ha=>by obtain⟨A,_,rfl⟩:=Q2 ha;exact g A.1 A.2
     _=2*#S:=by rw [Qi,Qj,Qn]
     _=_:=by rw [QJ _ Subtype.val_injective]
  omega
 have td:#(P 3)=2/\#(P 4)=2/\#(P 5)=2:=by
  refine⟨?_,?_,?_⟩
  {rw [vt 3];have:#(M.attach.filter (λA=>cU A=3))=2:=(by simpa using k2 0);omega};{rw [vt 4];have:#(M.attach.filter (λA=>cU A=4))=2:=(by simpa using k2 1);omega};{rw [vt 5];have:#(M.attach.filter (λA=>cU A=5))=2:=(by simpa using k2 2);omega}
 have ty:∀y∈U,∃c:Fin 6,c∈vq y:=λy hy=>Qb (by rw [ts y hy];decide);let cy:Fin n->Fin 6:=λy=>if h:y∈U then (ty y h).choose else 0;have V:∀y∈U,cy y∈vq y:=λy hy=>by dsimp only [cy];rw [Qk hy];exact(ty y hy).choose_spec
 have ka:∀y∈U,∀c:Fin 6,c∈vq y->c=cy y:=λy hy c hc=>by
  obtain⟨c',uy⟩:=Qr (ts y hy);have Z:=Qx (uy▸hc);have h2:=Qx (uy▸V y hy);exact Z.trans h2.symm
 have vl:∀y∈U,3<=(cy y).1:=λy hy=>by
  by_contra ra;have hd:(cy y).1<3:=(by omega);have h0:#(P (cy y))=0:=(by rw [vt (cy y)];have:=k0 ⟨(cy y).1,hd⟩;have W:(⟨(cy y).1,by omega⟩:Fin 6)=cy y:=Fin.ext rfl;rw [W] at this;omega);exact Ql y ((ZC h0)▸J ⟨hy,V y hy⟩)
 have kj:∀S:Finset (Fin n),S⊆b->3<=#S->∀c:Fin 6,3<=c.1->∃x∈S,∀A:M,cU A=c->x∉A.1:=λS hSb hS3 c se=>by
  have kc:#(M.attach.filter (λA=>cU A=c))=2:=(by have:=k2 ⟨c.1 - 3,by have:=c.isLt;omega⟩;have W:(⟨3+(c.1 - 3),by omega⟩:Fin 6)=c:=Fin.ext (by dsimp only;omega);rwa [W] at this);let vz:=S.filter (λx=>∃A:M,cU A=c/\x∈A.1);have ru:#vz<=2:=by
   let fA:vz->M:=λx=>(I x.2).2.choose;have ks:QP fA:=λx1 x2 W=>by
    by_contra F;have H:({x1.1,x2.1}:Finset (Fin n))⊆(fA x1).1∩b:=λz hz=>by
     simp only [Q0,Q] at hz;rcases hz with rfl|rfl
     {exact R ⟨(I x1.2).2.choose_spec.2,hSb (I x1.2).1⟩};{exact R ⟨W▸(I x2.2).2.choose_spec.2,hSb (I x2.2).1⟩}
    have hk:=k (fA x1).1 (O (I (fA x1).2).1).2 b D (O (I (fA x1).2).1).1;have vp:2<=#((fA x1).1∩b):=(Q6 (λh=>F (Q4 h))).symm▸Q1 H;omega
   have H:(univ:Finset vz).image fA⊆M.attach.filter (λA=>cU A=c):=λA hA=>by
    obtain⟨x,_,rfl⟩:=Q2 hA;exact J ⟨QH _ _,(I x.2).2.choose_spec.1⟩
   calc #vz=#((univ:Finset vz).image fA):=by rw [QJ _ ks,QO,Z8]
     _<=#(M.attach.filter (λA=>cU A=c)):=Q1 H
     _=2:=kc
  obtain⟨x,hx⟩:=Qb (by rw [Qh (Qc _ _)];change 0<#S - #vz;omega:0<#(S\vz));refine⟨x,(Q3 hx).1,λA hAc hxA=>(Q3 hx).2 (J ⟨(Q3 hx).1,⟨A,hAc,hxA⟩⟩)⟩
 let v4:=U.filter (λy=>4<=#(G.filter (·.2=y)));have qm:#v4<=2:=by
  obtain⟨x1,qd⟩:=Qb (by rw [Q9 vc,C];decide:0<#(b.erase x0));have ua:=kx qd;have sm:=Q5 qd;let S1:=M.filter (λa=>x1∈a);have k7:(S1:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 Z a2 h2 F=>by
   change Disjoint _ _;rw [Qm];intro z z1 z2;have qt:x1≠z:=λh=>Q8 (QL:Disjoint b U) sm (h▸(K z1).2);have H:({x1,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I Z).2,(I h2).2⟩};{exact R ⟨(K z1).1,(K z2).1⟩}
   have hk:=k a1 (O (I (I Z).1).1).2
    a2 (O (I (I h2).1).1).2 F
   have vp:2<=#(a1∩a2):=(Q6 qt).symm▸Q1 H;omega
  have rh:4<=#(S1.biUnion (λa=>a∩U)):=by
   rw [QI k7]
   calc 4<=2*#S1:=by have:=(I ua).2;change 2<=#S1 at this;omega
     _=∑_a∈S1,2:=by rw [Qi,Qj,Qn]
     _=_:=Qu rfl λa ha=>(g a (I ha).1).symm
  have H:v4⊆U\S1.biUnion (λa=>a∩U):=λy hy=>by
   have pi:=(I hy).1;have hy4:=(I hy).2;refine Qg ⟨pi,λrj=>?_⟩;obtain⟨a,q6,qs⟩:=Z0 rj;have r8:(x1,y)∉G:=t9 a (I q6).1 x1 (R ⟨(I q6).2,sm⟩) y qs;have r3:(G.filter (·.2=y)).image Qq⊆b.erase x1:=λx hx=>by
    obtain⟨p,hp,rfl⟩:=Q2 hx;obtain⟨po,s6⟩:=I hp;exact Qf ⟨λh=>r8 (h▸s6▸po),(Qs (I po).1).1⟩
   have vh:QR Qq (G.filter (·.2=y):Set (Fin n×Fin n)):=λp1 Z p2 h2 h=>Qo h ((I Z).2.trans (I h2).2.symm);have tt:#(G.filter (·.2=y))<=3:=(by rw [<- QF vh];exact(Q1 r3).trans (by rw [Q9 sm,C]));omega
  exact(Q1 H).trans (by rw [Qh (Z6 λ_ _=>Qt),l];omega)
 have v7:∀y∈v4,∀x∈b,(x,y)∈G:=λy hy x vr=>by
  have hy4:=(I hy).2;have H:(G.filter (·.2=y)).image Qq⊆b:=λz hz=>by
   obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).1
  have vh:QR Qq (G.filter (·.2=y):Set (Fin n×Fin n)):=λp1 Z p2 h2 h=>Qo h ((I Z).2.trans (I h2).2.symm);have W:(G.filter (·.2=y)).image Qq=b:=QC H (by rw [QF vh,C];omega);obtain⟨p,hp,rfl⟩:=Q2 (W.symm▸vr);obtain⟨po,s6⟩:=I hp;rw [<- s6];exact po
 have tb:∀y∈U,#(G.filter (·.2=y))<=4:=λy _=>by
  have vh:QR Qq (G.filter (·.2=y):Set (Fin n×Fin n)):=λp1 Z p2 h2 h=>Qo h ((I Z).2.trans (I h2).2.symm);rw [<- QF vh];exact(Q1 λz hz=>by obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).1).trans (Z5 C)
 have v3:∀T:Finset (Fin 6×Fin n×Fin n),(∀t∈T,t.2∈G/\∀A:M,cU A=t.1->t.2.1∉A.1/\t.2.2∉A.1)->(∀t1∈T,∀t2∈T,t1≠t2->(t1.1=t2.1->t1.2.1≠t2.2.1/\t1.2.2≠t2.2.2)/\(t1.1≠t2.1->t1.2≠t2.2))->(#(G.filter (·.1=x0)) - #(T.filter (·.2.1=x0))<=3)->(∀y∈v4,1<=#(T.filter (·.2.2=y)))->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=λT Z h2 h3 h4=>Jq L b D m k E cU gi tb T Z h2 (λx vr=>by
   by_cases hx:x=x0;{subst hx;exact h3}
   · have:=k1 x (kx (Qf ⟨hx,vr⟩));dsimp only [G,U] at this;omega) h4
 by_cases uc:#(G.filter (·.1=x0))<=3
 {
 by_cases pd:v4=∅;{exact v3 ∅ (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) (by omega) (λy hy=>(Ql y (pd▸hy)).elim)};obtain⟨y1,vo⟩:=Zh pd;have h6:=(I vo).1;obtain⟨xa,vj,ve⟩:=kj b ZR (by omega) (cy y1) (vl y1 h6)
 by_cases t0:v4.erase y1=∅
 {
 refine v3 {(cy y1,xa,y1)} ?_ ?_ (by omega) ?_
 {intro t ht;rw [Qx ht];exact⟨v7 y1 vo xa vj,λA hA=>⟨ve A hA,(I (V y1 h6)).2 A hA⟩⟩};{intro t1 Z t2 h2 F;exact(F ((Qx Z).trans (Qx h2).symm)).elim}
 {intro y hy;have kl:y=y1:=(by by_contra F;exact Ql y (t0▸Qf ⟨F,hy⟩));subst kl;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩}}
 obtain⟨y2,kf⟩:=Zh t0;have hg:=Q5 kf;have km:=(I hg).1;have vk:y1≠y2:=(O kf).1.symm;obtain⟨xb,ti,gb⟩:=kj (b.erase xa) (Z7 _ _) (by rw [Q9 vj,C]) (cy y2) (vl y2 km);have t6:=Q5 ti;have kn:xa≠xb:=(O ti).1.symm;have kw:v4={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 vk];omega)).symm;refine v3 {(cy y1,xa,y1),(cy y2,xb,y2)} ?_ ?_ (by omega) ?_
 {
 intro t ht;simp only [Q0,Q] at ht;rcases ht with rfl|rfl
 {exact⟨v7 y1 vo xa vj,λA hA=>⟨ve A hA,(I (V y1 h6)).2 A hA⟩⟩}
 {exact⟨v7 y2 hg xb t6,λA hA=>⟨gb A hA,(I (V y2 km)).2 A hA⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [Q0,Q] at Z h2;rcases Z with rfl|rfl<;>rcases h2 with rfl|rfl
 {exact(F rfl).elim};{exact⟨λ_=>⟨kn,vk⟩,λ_ h=>kn (Qa h).1⟩};{exact⟨λ_=>⟨kn.symm,vk.symm⟩,λ_ h=>kn.symm (Qa h).1⟩}
 {exact(F rfl).elim}}
 {
 intro y hy;rw [kw,Q0,Q] at hy;rcases hy with rfl|rfl
 {exact Qy ⟨_,J ⟨Qz _ _,rfl⟩⟩}
 {exact Qy ⟨_,J ⟨QG (Qe _),rfl⟩⟩}}}
 have ud:#(M.filter (λa=>x0∈a))<=1:=(by by_contra tv;have:=k1 x0 (J ⟨vc,by omega⟩);omega)
 by_cases gd:x0∈v5
 {
 have k6:∀y∈U,(x0,y)∈G:=λy hy=>J ⟨Zc ⟨vc,hy⟩,PM.Wr L b D k o vc hy (I gd).2⟩;have va:∀A:M,x0∉A.1:=λA=>(I gd).2 A.1 A.2;have ge:∀c:Fin 6,3<=c.1->∃u∈P c,(∃y∈P c∩v4,True)->u∈v4:=λc se=>by
  by_cases py:(P c∩v4).Nonempty;{obtain⟨u,hu⟩:=py;exact⟨u,(K hu).1,λ_=>(K hu).2⟩}
  {
 have hPc2:#(P c)=2:=by
  rcases (by have:=c.isLt;omega:c.1=3\/c.1=4\/c.1=5) with h|h|h;{rw [show c=3 from Fin.ext h];exact td.1};{rw [show c=4 from Fin.ext h];exact td.2.1};{rw [show c=5 from Fin.ext h];exact td.2.2}
 obtain⟨u,hu⟩:=Qb (by omega:0<#(P c));exact⟨u,hu,λ⟨y,hy,_⟩=>(py ⟨y,hy⟩).elim⟩}
 obtain⟨u3,tn,uh⟩:=ge 3 (by decide);obtain⟨u4,tm,ug⟩:=ge 4 (by decide);obtain⟨u5,tl,uf⟩:=ge 5 (by decide);have su:=(I tn).1;have ss:=(I tm).1;have sr:=(I tl).1;have se:cy u3=3:=(ka u3 su 3 (I tn).2).symm;have ri:cy u4=4:=(ka u4 ss 4 (I tm).2).symm;have g2:cy u5=5:=(ka u5 sr 5 (I tl).2).symm;have g6:u3≠u4:=λh=>by rw [h,ri] at se;exact absurd se (by decide)
 have g5:u3≠u5:=λh=>by rw [h,g2] at se;exact absurd se (by decide)
 have g4:u4≠u5:=λh=>by rw [h,g2] at ri;exact absurd ri (by decide)
 have rx:#(G.filter (·.1=x0))<=6:=(by have:=vn x0 vc;omega)
 by_cases p7:v4⊆{u3,u4,u5}
 {
 let T3:Finset (Fin 6×Fin n×Fin n):={(3,x0,u3),(4,x0,u4),(5,x0,u5)};refine v3 T3 ?_ ?_ ?_ ?_
 {
 intro t ht;simp only [T3,Q0,Q] at ht;rcases ht with rfl|rfl|rfl
 {exact⟨k6 u3 su,λA hA=>⟨va A,(I (I tn).2).2 A hA⟩⟩};{exact⟨k6 u4 ss,λA hA=>⟨va A,(I (I tm).2).2 A hA⟩⟩}
 {exact⟨k6 u5 sr,λA hA=>⟨va A,(I (I tl).2).2 A hA⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [T3,Q0,Q] at Z h2;rcases Z with rfl|rfl|rfl<;>rcases h2 with rfl|rfl|rfl
 all_goals try exact(F rfl).elim
 all_goals refine⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>?_⟩
 all_goals first|exact g6 (Qa hp).2|exact g6.symm (Qa hp).2|exact g5 (Qa hp).2|exact g5.symm (Qa hp).2|exact g4 (Qa hp).2|exact g4.symm (Qa hp).2}
 {have rc:T3.filter (·.2.1=x0)=T3:=(by ext t;simp only [T3,Qp,Q0,Q,W4];rintro (rfl|rfl|rfl)<;>rfl);have qj:#T3=3:=(by rw [QQ (by simp [g6,g5]),Q6 (λh=>g4 (Qa (Qa h).2).2)]);rw [rc,qj];omega}
 {
 intro y hy;have hm:=p7 hy;simp only [Q0,Q] at hm;rcases hm with rfl|rfl|rfl
 {exact Qy ⟨(3,x0,y),J ⟨Qz _ _,rfl⟩⟩};{exact Qy ⟨(4,x0,y),J ⟨QG (Qz _ _),rfl⟩⟩}
 {exact Qy ⟨(5,x0,y),J ⟨QG (QG (Qe _)),rfl⟩⟩}}}
 {
 have px:∃y'∈v4,y'∉({u3,u4,u5}:Finset (Fin n)):=(by by_contra gt;push Not at gt;exact p7 gt);obtain⟨y',gq,pj⟩:=px;have gp:=(I gq).1;have vm:y'≠u3/\y'≠u4/\y'≠u5:=(by simp only [Q0,Q] at pj;tauto);have gk:v4⊆{u3,u4,u5,y'}:=by
  have hcy':=vl y' gp;have ue:(if cy y'=3 then u3 else if cy y'=4 then u4 else u5)∈v4:=by
   have sj:y'∈P (cy y'):=J ⟨gp,V y' gp⟩;have sd:cy y'=3\/cy y'=4\/cy y'=5:=by
    have:=(cy y').isLt;rcases (by omega:(cy y').1=3\/(cy y').1=4\/(cy y').1=5) with h|h|h
    {exact Or.inl (Fin.ext h)};{exact Or.inr (Or.inl (Fin.ext h))};{exact Or.inr (Or.inr (Fin.ext h))}
   rcases sd with h|h|h;{rw [QK h];exact uh ⟨y',R ⟨h▸sj,gq⟩,trivial⟩};{rw [QE (by rw [h];decide),QK h];exact ug ⟨y',R ⟨h▸sj,gq⟩,trivial⟩};{rw [QE (by rw [h];decide),QE (by rw [h];decide)];exact uf ⟨y',R ⟨h▸sj,gq⟩,trivial⟩}
  let us:=if cy y'=3 then u3 else if cy y'=4 then u4 else u5;have pl:us≠y':=(by dsimp only [us];split_ifs<;>first|exact vm.1.symm|exact vm.2.1.symm|exact vm.2.2.symm);have kw:v4={us,y'}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 pl];omega)).symm;intro z hz;rw [kw,Q0,Q] at hz;rcases hz with rfl|rfl
  {dsimp only [us];split_ifs<;>simp};{simp}
 obtain⟨xa,hh,ve⟩:=kj (b.erase x0) (Z7 _ _) (by rw [Q9 vc,C]) (cy y') (vl y' gp);have vj:=Q5 hh;have N:xa≠x0:=(O hh).1;let T4:Finset (Fin 6×Fin n×Fin n):={(3,x0,u3),(4,x0,u4),(5,x0,u5),(cy y',xa,y')};refine v3 T4 ?_ ?_ ?_ ?_
 {
 intro t ht;simp only [T4,Q0,Q] at ht;rcases ht with rfl|rfl|rfl|rfl
 {exact⟨k6 u3 su,λA hA=>⟨va A,(I (I tn).2).2 A hA⟩⟩};{exact⟨k6 u4 ss,λA hA=>⟨va A,(I (I tm).2).2 A hA⟩⟩};{exact⟨k6 u5 sr,λA hA=>⟨va A,(I (I tl).2).2 A hA⟩⟩}
 {exact⟨v7 y' gq xa vj,λA hA=>⟨ve A hA,(I (V y' gp)).2 A hA⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [T4,Q0,Q] at Z h2;rcases Z with rfl|rfl|rfl|rfl<;>rcases h2 with rfl|rfl|rfl|rfl
 all_goals try exact(F rfl).elim
 {exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g6 (Qa hp).2⟩};{exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g5 (Qa hp).2⟩};{exact⟨λ_=>⟨N.symm,vm.1.symm⟩,λ_ hp=>N.symm (Qa hp).1⟩};{exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g6.symm (Qa hp).2⟩};{exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g4 (Qa hp).2⟩};{exact⟨λ_=>⟨N.symm,vm.2.1.symm⟩,λ_ hp=>N.symm (Qa hp).1⟩};{exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g5.symm (Qa hp).2⟩};{exact⟨λhc=>by dsimp only at hc;exact absurd hc (by decide),λ_ hp=>g4.symm (Qa hp).2⟩};{exact⟨λ_=>⟨N.symm,vm.2.2.symm⟩,λ_ hp=>N.symm (Qa hp).1⟩};{exact⟨λ_=>⟨N,vm.1⟩,λ_ hp=>N (Qa hp).1⟩};{exact⟨λ_=>⟨N,vm.2.1⟩,λ_ hp=>N (Qa hp).1⟩}
 {exact⟨λ_=>⟨N,vm.2.2⟩,λ_ hp=>N (Qa hp).1⟩}}
 {
 have H:({(3,x0,u3),(4,x0,u4),(5,x0,u5)}:Finset _)⊆T4.filter (·.2.1=x0):=λt ht=>by
  simp only [Q0,Q] at ht;rcases ht with rfl|rfl|rfl
  {exact J ⟨Qz _ _,rfl⟩};{exact J ⟨QG (Qz _ _),rfl⟩};{exact J ⟨QG (QG (Qz _ _)),rfl⟩}
 have qj:#({(3,x0,u3),(4,x0,u4),(5,x0,u5)}:Finset (Fin 6×Fin n×Fin n))=3:=(by rw [QQ (by simp [g6,g5]),Q6 (λh=>g4 (Qa (Qa h).2).2)]);have:=Q1 H;omega}
 {
 intro y hy;have hm:=gk hy;simp only [Q0,Q] at hm;rcases hm with rfl|rfl|rfl|rfl
 {exact Qy ⟨(3,x0,y),J ⟨Qz _ _,rfl⟩⟩};{exact Qy ⟨(4,x0,y),J ⟨QG (Qz _ _),rfl⟩⟩};{exact Qy ⟨(5,x0,y),J ⟨QG (QG (Qz _ _)),rfl⟩⟩}
 {exact Qy ⟨(cy y,xa,y),J ⟨QG (QG (QG (Qe _))),rfl⟩⟩}}}}
 {
 have py:∃a∈M,x0∈a:=(by by_contra gt;push Not at gt;exact gd (J ⟨vc,gt⟩));obtain⟨e0,gh,sp⟩:=py;have vv:M.filter (λa=>x0∈a)={e0}:=(QC (Z9 (J ⟨gh,sp⟩)) (by rw [Zd];omega)).symm;have hGx0_4:#(G.filter (·.1=x0))=4:=(by have:=vn x0 vc;rw [vv,Zd] at this;omega);let c0:=cU ⟨e0,gh⟩;have va:∀A:M,cU A≠c0->x0∉A.1:=λA F hxA=>by
  have hm:A.1∈M.filter (λa=>x0∈a):=J ⟨A.2,hxA⟩;rw [vv,Q] at hm;exact F (Q7 cU (Q4 hm))
 have k5:∀y∈U,y∉e0->(x0,y)∈G:=λy hy hyne=>by
  have F:x0≠y:=λh=>Q8 (QL:Disjoint b U) vc (h▸hy);obtain⟨e,sc,ub,si⟩:=o x0 y F;have pz:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸si) hy;have q0:e∉M:=λtx=>by
   have hm:e∈M.filter (λa=>x0∈a):=J ⟨tx,ub⟩;rw [vv,Q] at hm;exact hyne (hm▸si)
  have hlt2:#(e∩U)<=1:=(by by_contra h2;exact q0 (J ⟨Qf ⟨pz,sc⟩,by omega⟩));have rb:=k e sc b D pz;have H:e⊆(e∩b)∪(e∩U):=λz hz=>by
   by_cases g1:z∈b;exact QU _ (R ⟨hz,g1⟩)
   exact Z3 _ (R ⟨hz,Qg ⟨Qd _,g1⟩⟩)
  have he2:#e=2:=(by have:=m e sc;have:=(Q1 H).trans (Zk _ _);omega);have W:({x0,y}:Finset (Fin n))=e:=QC
   (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [he2,Q6 F])
  exact J ⟨Zc ⟨vc,hy⟩,W.symm▸sc⟩
 by_cases tw:∃y1∈v4,cy y1≠c0
 {
 obtain⟨y1,vo,gx⟩:=tw;have h6:=(I vo).1
 by_cases t0:v4.erase y1=∅
 {
 refine v3 {(cy y1,x0,y1)} ?_ ?_ ?_ ?_
 {intro t ht;rw [Qx ht];exact⟨v7 y1 vo x0 vc,λA hA=>⟨va A (hA.symm▸gx),(I (V y1 h6)).2 A hA⟩⟩};{intro t1 Z t2 h2 F;exact(F ((Qx Z).trans (Qx h2).symm)).elim};{have Z:(cy y1,x0,y1)∈({(cy y1,x0,y1)}:Finset _).filter (·.2.1=x0):=J ⟨Qe _,rfl⟩;have:=Qy ⟨_,Z⟩;omega}
 {intro y hy;have kl:y=y1:=(by by_contra F;exact Ql y (t0▸Qf ⟨F,hy⟩));subst kl;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩}}
 {
 obtain⟨y2,kf⟩:=Zh t0;have hg:=Q5 kf;have km:=(I hg).1;have vk:y1≠y2:=(O kf).1.symm;obtain⟨xa,hh,ve⟩:=kj (b.erase x0) (Z7 _ _) (by rw [Q9 vc,C]) (cy y2) (vl y2 km);have vj:=Q5 hh;have N:xa≠x0:=(O hh).1;have kw:v4={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 vk];omega)).symm;refine v3 {(cy y1,x0,y1),(cy y2,xa,y2)} ?_ ?_ ?_ ?_
 {
 intro t ht;simp only [Q0,Q] at ht;rcases ht with rfl|rfl
 {exact⟨v7 y1 vo x0 vc,λA hA=>⟨va A (hA.symm▸gx),(I (V y1 h6)).2 A hA⟩⟩}
 {exact⟨v7 y2 hg xa vj,λA hA=>⟨ve A hA,(I (V y2 km)).2 A hA⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [Q0,Q] at Z h2;rcases Z with rfl|rfl<;>rcases h2 with rfl|rfl
 {exact(F rfl).elim};{exact⟨λ_=>⟨N.symm,vk⟩,λ_ h=>N.symm (Qa h).1⟩};{exact⟨λ_=>⟨N,vk.symm⟩,λ_ h=>N (Qa h).1⟩}
 {exact(F rfl).elim}}
 {have Z:(cy y1,x0,y1)∈({(cy y1,x0,y1),(cy y2,xa,y2)}:Finset _).filter (·.2.1=x0):=J ⟨Qz _ _,rfl⟩;have:=Qy ⟨_,Z⟩;omega}
 {
 intro y hy;rw [kw,Q0,Q] at hy;rcases hy with rfl|rfl
 {exact Qy ⟨_,J ⟨Qz _ _,rfl⟩⟩}
 {exact Qy ⟨_,J ⟨QG (Qe _),rfl⟩⟩}}}}
 {
 push Not at tw;have rs:#(P c0)<=2:=by
  rw [vt c0];by_cases h3:3<=c0.1
  {have:=k2 ⟨c0.1 - 3,by have:=c0.isLt;omega⟩;have W:(⟨3+(c0.1 - 3),by omega⟩:Fin 6)=c0:=Fin.ext (by dsimp only;omega);rw [W] at this;omega};{have:=k0 ⟨c0.1,by omega⟩;have W:(⟨c0.1,by omega⟩:Fin 6)=c0:=Fin.ext rfl;rw [W] at this;omega}
 obtain⟨ys,ga⟩:=Qb (by
  have un:#((e0∩U)∪P c0)<=4:=(Zk _ _).trans (by rw [g e0 gh];omega);have H:(e0∩U)∪P c0⊆U:=QY Qt (Qc _ _)
  rw [Qh H,l];omega:0<#(U\((e0∩U)∪P c0)))
 have he:=(Q3 ga).1;have kk:ys∉e0:=λh=>(Q3 ga).2 (QU _ (R ⟨h,he⟩));have v9:cy ys≠c0:=λh=>(Q3 ga).2 (Z3 _ (J ⟨he,h▸V ys he⟩))
 by_cases pd:v4=∅
 {
 refine v3 {(cy ys,x0,ys)} ?_ ?_ ?_ (λy hy=>(Ql y (pd▸hy)).elim)
 {intro t ht;rw [Qx ht];exact⟨k5 ys he kk,λA hA=>⟨va A (hA.symm▸v9),(I (V ys he)).2 A hA⟩⟩};{intro t1 Z t2 h2 F;exact(F ((Qx Z).trans (Qx h2).symm)).elim}
 {have Z:(cy ys,x0,ys)∈({(cy ys,x0,ys)}:Finset _).filter (·.2.1=x0):=J ⟨Qe _,rfl⟩;have:=Qy ⟨_,Z⟩;omega}}
 obtain⟨y1,vo⟩:=Zh pd;have h6:=(I vo).1;have gj:c0=cy y1:=(tw y1 vo).symm;have qb:2<=#((b.erase x0).filter (λx=>∀A:M,cU A=c0->x∉A.1)):=by
  have kc:#(M.attach.filter (λA=>cU A=c0))=2:=(by have hc03:3<=c0.1:=gj▸vl y1 h6;have:=k2 ⟨c0.1 - 3,by have:=c0.isLt;omega⟩;have W:(⟨3+(c0.1 - 3),by omega⟩:Fin 6)=c0:=Fin.ext (by dsimp only;omega);rwa [W] at this);let vz:=(b.erase x0).filter (λx=>∃A:M,cU A=c0/\x∈A.1);have rv:#vz<=1:=by
   let fA:vz->M:=λx=>(I x.2).2.choose;have ks:QP fA:=λx1 x2 W=>by
    by_contra F;have H:({x1.1,x2.1}:Finset (Fin n))⊆(fA x1).1∩b:=λz hz=>by
     simp only [Q0,Q] at hz;rcases hz with rfl|rfl
     {exact R ⟨(I x1.2).2.choose_spec.2,Q5 (I x1.2).1⟩};{exact R ⟨W▸(I x2.2).2.choose_spec.2,Q5 (I x2.2).1⟩}
    have hk:=k (fA x1).1 (O (I (fA x1).2).1).2 b D (O (I (fA x1).2).1).1;have vp:2<=#((fA x1).1∩b):=(Q6 (λh=>F (Q4 h))).symm▸Q1 H;omega
   have H:(univ:Finset vz).image fA⊆(M.attach.filter (λA=>cU A=c0)).erase ⟨e0,gh⟩:=λA hA=>by
    obtain⟨x,_,rfl⟩:=Q2 hA;refine Qf ⟨λpe=>?_,J ⟨QH _ _,(I x.2).2.choose_spec.1⟩⟩;have s5:x.1∈e0:=(by have Z:=(I x.2).2.choose_spec.2;rw [show (fA x).1=e0 from Q7 Subtype.val pe] at Z;exact Z);have t8:({x.1,x0}:Finset (Fin n))⊆e0∩b:=λz hz=>by
     simp only [Q0,Q] at hz;rcases hz with rfl|rfl
     {exact R ⟨s5,Q5 (I x.2).1⟩};{exact R ⟨sp,vc⟩}
    have hk:=k e0 (O (I gh).1).2 b D (O (I gh).1).1;have vp:2<=#(e0∩b):=(Q6 (O (I x.2).1).1).symm▸Q1 t8;omega
   calc #vz=#((univ:Finset vz).image fA):=by rw [QJ _ ks,QO,Z8]
     _<=#((M.attach.filter (λA=>cU A=c0)).erase ⟨e0,gh⟩):=Q1 H
     _=1:=by
       have uk:⟨e0,gh⟩∈M.attach.filter (λA=>cU A=c0):=J ⟨QH M ⟨e0,gh⟩,rfl⟩;rw [Q9 uk,kc]
  have W:(b.erase x0).filter (λx=>∀A:M,cU A=c0->x∉A.1)=(b.erase x0)\vz:=(by ext x;simp only [vz,Qp,Zj];exact⟨λ⟨Z,h2⟩=>⟨Z,λ⟨_,A,hAc,hxA⟩=>h2 A hAc hxA⟩,λ⟨Z,h2⟩=>⟨Z,λA hAc hxA=>h2 ⟨Z,A,hAc,hxA⟩⟩⟩);have sh:vz⊆b.erase x0:=Qc _ _;rw [W,Qh sh,Q9 vc,C];omega
 let Av:=(b.erase x0).filter (λx=>∀A:M,cU A=c0->x∉A.1);change 2<=#Av at qb;obtain⟨xa,ki⟩:=Qb (by omega:0<#Av);have vj:=Q5 (I ki).1;have N:xa≠x0:=(O (I ki).1).1;have ve:=(I ki).2
 by_cases t0:v4.erase y1=∅
 {
 refine v3 {(cy ys,x0,ys),(c0,xa,y1)} ?_ ?_ ?_ ?_
 {
 intro t ht;simp only [Q0,Q] at ht;rcases ht with rfl|rfl
 {exact⟨k5 ys he kk,λA hA=>⟨va A (hA.symm▸v9),(I (V ys he)).2 A hA⟩⟩}
 {exact⟨v7 y1 vo xa vj,λA hA=>⟨ve A hA,(I (V y1 h6)).2 A (hA.trans gj)⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [Q0,Q] at Z h2;rcases Z with rfl|rfl<;>rcases h2 with rfl|rfl
 {exact(F rfl).elim};{exact⟨λh=>(v9 h).elim,λ_ h=>N.symm (Qa h).1⟩};{exact⟨λh=>(v9 h.symm).elim,λ_ h=>N (Qa h).1⟩}
 {exact(F rfl).elim}}
 {have Z:(cy ys,x0,ys)∈({(cy ys,x0,ys),(c0,xa,y1)}:Finset _).filter (·.2.1=x0):=J ⟨Qz _ _,rfl⟩;have:=Qy ⟨_,Z⟩;omega}
 {intro y hy;have kl:y=y1:=(by by_contra F;exact Ql y (t0▸Qf ⟨F,hy⟩));subst kl;exact Qy ⟨_,J ⟨QG (Qe _),rfl⟩⟩}}
 {
 obtain⟨y2,kf⟩:=Zh t0;have hg:=Q5 kf;have km:=(I hg).1;have vk:y1≠y2:=(O kf).1.symm;have p8:c0=cy y2:=(tw y2 hg).symm;obtain⟨xb,sk⟩:=Qb (by rw [Q9 ki];omega:0<#(Av.erase xa));have gc:=Q5 sk;have kn:xa≠xb:=(O sk).1.symm;have t6:=Q5 (I gc).1;have th:xb≠x0:=(O (I gc).1).1;have gb:=(I gc).2;have kw:v4={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 vk];omega)).symm;refine v3 {(cy ys,x0,ys),(c0,xa,y1),(c0,xb,y2)} ?_ ?_ ?_ ?_
 {
 intro t ht;simp only [Q0,Q] at ht;rcases ht with rfl|rfl|rfl
 {exact⟨k5 ys he kk,λA hA=>⟨va A (hA.symm▸v9),(I (V ys he)).2 A hA⟩⟩};{exact⟨v7 y1 vo xa vj,λA hA=>⟨ve A hA,(I (V y1 h6)).2 A (hA.trans gj)⟩⟩}
 {exact⟨v7 y2 hg xb t6,λA hA=>⟨gb A hA,(I (V y2 km)).2 A (hA.trans p8)⟩⟩}}
 {
 intro t1 Z t2 h2 F;simp only [Q0,Q] at Z h2;rcases Z with rfl|rfl|rfl<;>rcases h2 with rfl|rfl|rfl
 all_goals try exact(F rfl).elim
 {exact⟨λh=>(v9 h).elim,λ_ h=>N.symm (Qa h).1⟩};{exact⟨λh=>(v9 h).elim,λ_ h=>th.symm (Qa h).1⟩};{exact⟨λh=>(v9 h.symm).elim,λ_ h=>N (Qa h).1⟩};{exact⟨λ_=>⟨kn,vk⟩,λh _=>(h rfl).elim⟩};{exact⟨λh=>(v9 h.symm).elim,λ_ h=>th (Qa h).1⟩}
 {exact⟨λ_=>⟨kn.symm,vk.symm⟩,λh _=>(h rfl).elim⟩}}
 {have Z:(cy ys,x0,ys)∈({(cy ys,x0,ys),(c0,xa,y1),(c0,xb,y2)}:Finset _).filter (·.2.1=x0):=J ⟨Qz _ _,rfl⟩;have:=Qy ⟨_,Z⟩;omega}
 {
 intro y hy;rw [kw,Q0,Q] at hy;rcases hy with rfl|rfl
 {exact Qy ⟨_,J ⟨QG (Qz _ _),rfl⟩⟩}
 {exact Qy ⟨_,J ⟨QG (QG (Qe _)),rfl⟩⟩}}}}}
set_option maxHeartbeats 400000 in
lemma Ju {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (C:b∈L) (q:∀a∈L,2<=#a) (k:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (m:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (l:#(univ\b)=6) (v:#b=4) (D:n=10) (r:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (t:1<=#(((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3))) (g:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b))))->Fin 6) (o:∀A B,A≠B->(A.1∩B.1).Nonempty->g A≠g B) (u:#(((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3))=1->(∀d:Fin 6,4<=∑X∈((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).attach.filter (λX=>g X=d),#(X.1∩(univ\b)))/\(6<=∑X∈((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).attach.filter (λX=>g X=0),#(X.1∩(univ\b)))) (s:(∃c0:Fin 6,∀A,g A≠c0)\/(∃c0:Fin 6,(∃A,g A=c0)/\∀A,g A=c0->Disjoint A.1 b)) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 let U:=univ\b;change #U=6 at l;let F:=(L.erase b).filter (λa=>2<=#(a∩U));let G:=b.filter (λx=>∀a∈F,x∉a);let Z:=F.filter (λa=>#(a∩U)=3);let L2:=F.filter (λa=>#(a∩U)=2);change ∀a∈F,#(a∩U)<=3 at r;change 1<=#Z at t;have v8:F=Z∪L2:=by
  ext a;simp only [Z,L2,QT,Qp];refine⟨λP=>?_,λh=>by rcases h with ⟨P,_⟩|⟨P,_⟩<;>exact P⟩;have W:=(I P).2;have h3:=r a P
  by_cases h:#(a∩U)=3;exact Or.inl ⟨P,h⟩;exact Or.inr ⟨P,by omega⟩
 have vc:Disjoint Z L2:=QA λa h1 W=>by have:=(I h1).2;have:=(I W).2;omega
 have g9:6*#Z+2*#L2=30:=by
  have vp:=PM.Wn L b C k m;change ∑a∈F,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at vp;rw [v8,Zn vc,l] at vp;have s3:∑a∈Z,#(a∩U)*(#(a∩U) - 1)=6*#Z:=by
   calc _=∑_a∈Z,6:=Qu rfl λa P=>by rw [(I P).2]
     _=6*#Z:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)*(#(a∩U) - 1)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa P=>by rw [(I P).2]
     _=2*#L2:=by rw [Qi,Qj,Qn]
  omega
 have kl:#F=#Z+#L2:=(by rw [v8,QN vc]);have kq:∑a∈F,#(a∩U)=3*#Z+2*#L2:=by
  rw [v8,Zn vc];have s3:∑a∈Z,#(a∩U)=3*#Z:=by
   calc _=∑_a∈Z,3:=Qu rfl λa P=>(I P).2
     _=3*#Z:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa P=>(I P).2
     _=2*#L2:=by rw [Qi,Qj,Qn]
  omega
 have g1:#Z<=4:=by
  by_contra gj;have h5:#Z=5:=(by omega);have g3:#L2=0:=(by omega);obtain⟨A,hA⟩:=Qb (by omega:0<#Z);obtain⟨B,g4⟩:=Qb (by rw [Q9 hA];omega:0<#(Z.erase A));have hB:=Q5 g4;have gx:=(O g4).1;have gr:=(I hA).2;have gq:=(I hB).2;obtain⟨y,hy⟩:=Qb (by rw [l];decide:0<#U);have kg:(F.filter (λa=>y∈a)).biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Za,Qp,Zi,QV];refine⟨λ⟨_,_,v1,_,hzU⟩=>⟨v1,hzU⟩,λ⟨v1,hzU⟩=>?_⟩;obtain⟨e,kd,vv,k0⟩:=m y z v1.symm;have kc:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸vv) hy;have N:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
   exact⟨e,⟨J ⟨Qf ⟨kc,kd⟩,(Q6 v1.symm).symm▸Q1 N⟩,vv⟩,v1,k0,hzU⟩
  have vj:((F.filter (λa=>y∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a1 h1 a2 W M;change Disjoint _ _;rw [Qm];intro z vu k1;have v1:=(O vu).1;have N:({y,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I W).2⟩};{exact R ⟨(K (O vu).2).1,(K (O k1).2).1⟩}
   have ht:=k a1 (O (I (I h1).1).1).2
    a2 (O (I (I W).1).1).2 M
   have g7:2<=#(a1∩a2):=(Q6 v1.symm).symm▸Q1 N;omega
  have hc:=Q7 Finset.card kg;rw [QI vj,Q9 hy,l] at hc;have W:∑a∈F.filter (λa=>y∈a),#((a∩U).erase y)=2*#(F.filter (λa=>y∈a)):=by
   calc _=∑_a∈F.filter (λa=>y∈a),2:=Qu rfl λa P=>by
         have kx:a∈Z:=by
           have hm:a∈Z∪L2:=v8▸(I P).1;rw [QT] at hm;exact hm.resolve_right λh=>Ql a ((ZC g3)▸h)
         rw [Q9 (R ⟨(I P).2,hy⟩),(I kx).2]
     _=2*_:=by rw [Qi,Qj,Qn]
  omega
 have hk:∀y∈U,3<=#(F.filter (λa=>y∈a))/\(#Z=1->4<=#(F.filter (λa=>y∈a))):=λy hy=>by
  have kg:(F.filter (λa=>y∈a)).biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Za,Qp,Zi,QV];refine⟨λ⟨_,_,v1,_,hzU⟩=>⟨v1,hzU⟩,λ⟨v1,hzU⟩=>?_⟩;obtain⟨e,kd,vv,k0⟩:=m y z v1.symm;have kc:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸vv) hy;have N:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
   exact⟨e,⟨J ⟨Qf ⟨kc,kd⟩,(Q6 v1.symm).symm▸Q1 N⟩,vv⟩,v1,k0,hzU⟩
  have vj:((F.filter (λa=>y∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a1 h1 a2 W M;change Disjoint _ _;rw [Qm];intro z vu k1;have v1:=(O vu).1;have N:({y,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I W).2⟩};{exact R ⟨(K (O vu).2).1,(K (O k1).2).1⟩}
   have ht:=k a1 (O (I (I h1).1).1).2
    a2 (O (I (I W).1).1).2 M
   have g7:2<=#(a1∩a2):=(Q6 v1.symm).symm▸Q1 N;omega
  have hc:=Q7 Finset.card kg;rw [QI vj,Q9 hy,l] at hc;have vd:F.filter (λa=>y∈a)=Z.filter (λa=>y∈a)∪L2.filter (λa=>y∈a):=(by rw [v8,filter_union]);have vz:Disjoint (Z.filter (λa=>y∈a)) (L2.filter (λa=>y∈a)):=vc.mono (Qc _ _) (Qc _ _);rw [vd,Zn vz] at hc;have s3:∑a∈Z.filter (λa=>y∈a),#((a∩U).erase y)=2*#(Z.filter (λa=>y∈a)):=by
   calc _=∑_a∈Z.filter (λa=>y∈a),2:=Qu rfl λa P=>by
         rw [Q9 (R ⟨(I P).2,hy⟩),(I (I P).1).2]
     _=2*_:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2.filter (λa=>y∈a),#((a∩U).erase y)=#(L2.filter (λa=>y∈a)):=by
   calc _=∑_a∈L2.filter (λa=>y∈a),1:=Qu rfl λa P=>by
         rw [Q9 (R ⟨(I P).2,hy⟩),(I (I P).1).2]
     _=_:=by simp
  have kv:#(F.filter (λa=>y∈a))=#(Z.filter (λa=>y∈a))+#(L2.filter (λa=>y∈a)):=(by rw [vd,QN vz]);have gs:#(Z.filter (λa=>y∈a))<=#Z:=Q1 (Qc _ _);refine⟨by omega,λh1=>by omega⟩
 have g5:#G<=4:=(Q1 (Qc _ _)).trans (Z5 v);have V:∀(E:Finset (Finset (Fin n))) (T:E⊆F) (vl:∀a∈E,Disjoint a b)
   (v6:∀a1∈E,∀a2∈E,a1≠a2->Disjoint a1 a2)
   (c5:↑(F\E)->Fin 5) (v5:∀A B,A≠B->(A.1∩B.1).Nonempty->c5 A≠c5 B)
   (H:∀d:Fin 5,∃A:↑(F\E),c5 A=d)
   (vx:∀d:Fin 5,6 - (∑A∈(F\E).attach.filter (λA=>c5 A=d),#(A.1∩U))<=30 - ∑a∈F\E,#(a∩U) - #G)
   (kf:5 - ((if #Z=1 then 4 else 3) - (if E=∅ then 0 else 1))<=30 - ∑a∈F\E,#(a∩U) - #G)
   (gp:2*#G<=30 - ∑a∈F\E,#(a∩U)),
   ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro E T vl v6 c5 v5 H vx kf gp;refine PM.Wv L b C q k m E T vl v6 c5 v5 (by omega) (by change 2<=#U;omega) H ?_;dsimp only;have vk:=PM.Wt L b E c5 v5;dsimp only at vk;let Sl:=((univ:Finset (Fin 5))×ˢU).filter (λcy=>∀A:↑(F\E),c5 A=cy.1->cy.2∉A.1);have ga:#Sl=30 - ∑a∈F\E,#(a∩U):=(by change #Sl+∑a∈F\E,#(a∩U)=5*#U at vk;rw [l] at vk;omega);refine⟨by change 2*#G<=#Sl;omega,λc=>?_,λy=>?_⟩
  {
 change #(Sl.filter (·.1=c))<=#Sl - #G;let S:=((F\E).attach.filter (λA=>c5 A=c)).image Subtype.val;have k8:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 h1 a2 W M=>by
  obtain⟨A1,hg,rfl⟩:=Q2 h1;obtain⟨A2,hf,rfl⟩:=Q2 W;exact QA λz z1 z2=>v5 A1 A2 (λh=>M (Q7 Subtype.val h))
   ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I hg).2.trans (I hf).2.symm)
 have h6:#(S.biUnion (λa=>a∩U))=∑A∈(F\E).attach.filter (λA=>c5 A=c),#(A.1∩U):=(by rw [QI k8,sum_image (λA1 _ A2 _ h=>Q4 h)]);have N:(Sl.filter (·.1=c)).image Qv⊆U\S.biUnion (λa=>a∩U):=λz hz=>by
  obtain⟨p,hp,rfl⟩:=Q2 hz;obtain⟨hj,gf⟩:=I hp;refine Qg ⟨(Qs (I hj).1).2,λhU'=>?_⟩;obtain⟨a,gl,gb⟩:=Z0 hU';obtain⟨A,hA,rfl⟩:=Q2 gl;exact(I hj).2 A ((I hA).2.trans gf.symm) (K gb).1
 have ve:QR Qv (Sl.filter (·.1=c):Set (Fin 5×Fin n)):=λp1 h1 p2 W h=>Qo ((I h1).2.trans (I W).2.symm) h;have gi:#(Sl.filter (·.1=c))<=6 - ∑A∈(F\E).attach.filter (λA=>c5 A=c),#(A.1∩U):=(by rw [<- QF ve];exact(Q1 N).trans (by rw [Qh (Z6 λ_ _=>Qt),l,h6]));have:=vx c;omega}
  {
 change #(Sl.filter (·.2=y))<=#Sl - #G
 by_cases ko:y∈U
 {
 have kj:#(E.filter (λa=>y∈a))<=if E=∅ then 0 else 1:=by
  split_ifs with h0;{subst h0;simp}
  {
 by_contra gj;have W:2<=#(E.filter (λa=>y∈a)):=(by omega);obtain⟨a1,h1⟩:=Qb (by omega:0<#(E.filter (λa=>y∈a)));obtain⟨a2,kk⟩:=Qb (by rw [Q9 h1];omega:0<#((E.filter (λa=>y∈a)).erase a1));exact Q8 (v6 a1 (I h1).1 a2 (I (Q5 kk)).1 (O kk).1.symm)
  (I h1).2 (I (Q5 kk)).2}
 let Sy:=(F\E).filter (λa=>y∈a);have hn:(if #Z=1 then 4 else 3) - (if E=∅ then 0 else 1)<=#Sy:=by
  have v2:Sy=(F.filter (λa=>y∈a))\(E.filter (λa=>y∈a)):=(by ext a;simp [Sy];tauto);have N:E.filter (λa=>y∈a)⊆F.filter (λa=>y∈a):=QW _ T;rw [v2,Qh N];have hd:=hk y ko
  by_cases h1:#Z=1<;>by_cases W:E=∅<;>simp only [h1,W,↓reduceIte] at kj ⊢;{have:=hd.2 h1;omega};{have:=hd.2 h1;omega};{have:=hd.1;omega};{have:=hd.1;omega}
 let hh:=Sy.attach.image (λa=>c5 ⟨a.1,(I a.2).1⟩);have gm:(if #Z=1 then 4 else 3) - (if E=∅ then 0 else 1)<=#hh:=by
  have ve:QP (λa:Sy=>c5 ⟨a.1,(I a.2).1⟩):=λa1 a2 v2=>by
   by_contra M;exact v5 ⟨a1.1,(I a1.2).1⟩ ⟨a2.1,(I a2.2).1⟩
    (λh=>M (Q4 (by injection h))) ⟨y,R ⟨(I a1.2).2,(I a2.2).2⟩⟩ v2
  rw [QJ _ ve,Zm];exact hn
 have N:(Sl.filter (·.2=y)).image Qq⊆univ\hh:=λc hc=>by
  obtain⟨p,hp,rfl⟩:=Q2 hc;obtain⟨hj,ge⟩:=I hp;refine Qg ⟨Qd _,λhF=>?_⟩;obtain⟨a,_,P⟩:=Q2 hF;exact(I hj).2 ⟨a.1,(I a.2).1⟩ P (ge.symm▸(I a.2).2)
 have ve:QR Qq (Sl.filter (·.2=y):Set (Fin 5×Fin n)):=λp1 h1 p2 W h=>Qo h ((I h1).2.trans (I W).2.symm);have gi:#(Sl.filter (·.2=y))<=5 - #hh:=(by rw [<- QF ve];exact(Q1 N).trans (by rw [Qh (QS _),QO,QZ]));omega}
 {have kt:Sl.filter (·.2=y)=∅:=Zs λp hp=>ko ((I hp).2▸(Qs (I (I hp).1).1).2);rw [kt,ZI];omega}}
 by_cases g8:#Z=1
 {
 obtain⟨vh,k5⟩:=u g8;have vi:∃c_drop:Fin 6,(∀A:F,g A=c_drop->Disjoint A.1 b)/\(#G=4->c_drop=0):=by
  by_cases hq:#G=4;{have hr:G=b:=QC (Qc _ _) (by rw [hq,v]);refine⟨0,λA _=>Zx.mpr λx hxb=>?_,λ_=>rfl⟩;have gd:x∈G:=hr.symm▸hxb;exact(I gd).2 A.1 A.2}
  {
 rcases s with ⟨c0,gk⟩|⟨c0,_,kw⟩;{exfalso;have h0:=vh c0;have kb:F.attach.filter (λX=>g X=c0)=∅:=Zs λX hX=>gk X (I hX).2;rw [kb,sum_empty] at h0;omega}
 {exact⟨c0,kw,λh=>(hq h).elim⟩}}
 obtain⟨cd,vr,ku⟩:=vi;let E:=(F.attach.filter (λA=>g A=cd)).image Subtype.val;have T:E⊆F:=λa P=>by obtain⟨A,_,rfl⟩:=Q2 P;exact A.2
 have vl:∀a∈E,Disjoint a b:=λa P=>by obtain⟨A,hA,rfl⟩:=Q2 P;exact vr A (I hA).2
 have v6:∀a1∈E,∀a2∈E,a1≠a2->Disjoint a1 a2:=λa1 h1 a2 W M=>by
  obtain⟨A1,hg,rfl⟩:=Q2 h1;obtain⟨A2,hf,rfl⟩:=Q2 W;rw [W6];by_contra k9;exact o A1 A2 (λh=>M (Q7 Subtype.val h)) (Zh k9) ((I hg).2.trans (I hf).2.symm)
 let f5:(d:Fin 6)->d≠cd->Fin 5:=λd M=>if h:d.1 < cd.1 then ⟨d.1,by have:=cd.isLt;omega⟩
  else ⟨d.1 - 1,by have:=d.isLt;have:d.1≠cd.1:=λhe=>M (Fin.ext he);omega⟩
 have v7:∀A:↑(F\E),g ⟨A.1,(Q3 A.2).1⟩≠cd:=λA h8=>(Q3 A.2).2 (Qw ⟨⟨A.1,(Q3 A.2).1⟩,J ⟨QH _ _,h8⟩,rfl⟩);let c5:↑(F\E)->Fin 5:=λA=>f5 (g ⟨A.1,(Q3 A.2).1⟩) (v7 A);have vf:∀d1 h1 d2 W,f5 d1 h1=f5 d2 W->d1=d2:=λd1 h1 d2 W v2=>by
  have hv:=Q7 Fin.val v2;dsimp only [f5] at hv;have gv:d1.1≠cd.1:=λh=>h1 (Fin.ext h);have gu:d2.1≠cd.1:=λh=>W (Fin.ext h)
  split_ifs at hv<;>simp only at hv<;>exact Fin.ext (by omega)
 have v5:∀A B:↑(F\E),A≠B->(A.1∩B.1).Nonempty->c5 A≠c5 B:=λA B M hmeet v2=>o _ _ (λh=>M (Q4 (by injection h))) hmeet (vf _ (v7 A) _ (v7 B) v2);have kr:∀d:Fin 5,∃d6:Fin 6,∃h4:d6≠cd,f5 d6 h4=d:=λd=>by
  by_cases gh:d.1 < cd.1;{refine⟨⟨d.1,by omega⟩,λh=>by have:=Q7 Fin.val h;simp only at this;omega,?_⟩;dsimp only [f5];rw [Qk gh]};{refine⟨⟨d.1+1,by omega⟩,λh=>by have:=Q7 Fin.val h;simp only at this;omega,?_⟩;dsimp only [f5];rw [QD (by omega)];exact Fin.ext (by simp)}
 have va:∀d:Fin 5,4<=∑A∈(F\E).attach.filter (λA=>c5 A=d),#(A.1∩U):=λd=>by
  obtain⟨d6,h4,vm⟩:=kr d;have vy:((F\E).attach.filter (λA=>c5 A=d)).image Subtype.val=(F.attach.filter (λX=>g X=d6)).image Subtype.val:=by
   ext a;simp only [Z4,Qp,QH,Z2];constructor
   {rintro⟨A,gn,rfl⟩;exact⟨⟨A.1,(Q3 A.2).1⟩,vf _ (v7 A) d6 h4 (gn.trans vm.symm),rfl⟩}
   {
 rintro⟨X,ki,rfl⟩;have kz:X.1∉E:=λhm=>by
  obtain⟨Y,hY,h8⟩:=Q2 hm;exact h4 (ki.symm.trans ((Q7 g (Q4 h8.symm)).trans (I hY).2))
 refine⟨⟨X.1,Qg ⟨X.2,kz⟩⟩,?_,rfl⟩;have kp:∀h:g X≠cd,f5 (g X) h=d:=(by rw [ki];intro _;exact vm);exact kp (λh=>h4 (ki.symm.trans h))}
  have h1:∑A∈(F\E).attach.filter (λA=>c5 A=d),#(A.1∩U)=∑a∈((F\E).attach.filter (λA=>c5 A=d)).image Subtype.val,#(a∩U):=(sum_image (f:=λa=>#(a∩U)) (λA1 _ A2 _ h=>Q4 h)).symm;have W:∑X∈F.attach.filter (λX=>g X=d6),#(X.1∩U)=∑a∈(F.attach.filter (λX=>g X=d6)).image Subtype.val,#(a∩U):=(sum_image (f:=λa=>#(a∩U)) (λX1 _ X2 _ h=>Q4 h)).symm;rw [h1,vy,<- W];exact vh d6
 have H:∀d:Fin 5,∃A:↑(F\E),c5 A=d:=λd=>by
  by_contra ks;push Not at ks;have kb:(F\E).attach.filter (λA=>c5 A=d)=∅:=Zs λA hA=>ks A (I hA).2;have:=va d;rw [kb,sum_empty] at this;omega
 have h7:(if #G=4 then 6 else 4)<=∑a∈E,#(a∩U):=by
  have W:∑a∈E,#(a∩U)=∑X∈F.attach.filter (λX=>g X=cd),#(X.1∩U):=sum_image (λX1 _ X2 _ h=>Q4 h);rw [W];split_ifs with hq;· rw [ku hq];exact k5
  {exact vh cd}
 have v4:∑a∈F\E,#(a∩U)<=if #G=4 then 21 else 23:=(by have vp:=Zv T (f:=λa=>#(a∩U));split_ifs at h7 ⊢<;>omega);refine V E T vl v6 c5 v5 H ?_ ?_ ?_
 {intro d;have:=va d;split_ifs at v4<;>omega};{rw [QK g8];split_ifs at v4 ⊢<;>omega}
 {split_ifs at v4<;>omega}}
 have g2:2<=#Z:=(by omega);have k3:∑a∈F,#(a∩U)<=24:=(by omega);have g0:7<=#F:=(by omega);rcases s with ⟨c0,vo⟩|⟨c0,⟨A0,g6⟩,vs⟩
 {
 by_cases gy:#G<=2
 {
 obtain⟨v0,vb⟩:=Ji g c0 ∅ (λA _=>vo A);have v3:∀A B:↑(F\∅),A≠B->(A.1∩B.1).Nonempty->v0 A≠v0 B:=λA B M hmeet v2=>o _ _ (λh=>M (Q4 (by injection h))) hmeet (vb A B v2);obtain⟨c5,v5,H⟩:=Jg (F\∅) (by rw [Zf];omega) v0 v3;refine V ∅ (Zb _) (λ_ h=>(Ql _ h).elim) (λ_ h=>(Ql _ h).elim) c5 v5 H ?_ ?_ ?_
 {
 intro d;obtain⟨Ad,h9⟩:=H d;have W:2<=∑A∈(F\∅).attach.filter (λA=>c5 A=d),#(A.1∩U):=by
  calc 2<=#(Ad.1∩U):=(I (Q3 Ad.2).1).2
    _<=_:=ZQ (f:=λA:↑(F\∅)=>#(A.1∩U)) (λ_ _=>Nat.zero_le _) (J ⟨QH _ _,h9⟩)
 have gt:∑a∈F\∅,#(a∩U)=∑a∈F,#(a∩U):=(by rw [Zf]);omega}
 {rw [Zf,QE (by omega:#Z≠1),QK rfl];omega}
 {rw [Zf];omega}}
 {
 have ke:#(b\G)<=1:=(by rw [Qh (Qc _ _)];change #b - #G<=1;omega);let vt:=F.filter (λa=>¬Disjoint a b);have kn:#vt<=3:=by
  by_cases gw:#vt=0;omega
  obtain⟨a1,ky⟩:=Qb (by omega:0<#vt);obtain⟨x0,k2⟩:=Zr (I ky).2;have hi:x0∈b\G:=Qg ⟨(K k2).2,λhB=>(I hB).2 a1 (I ky).1 (K k2).1⟩;have kh:b\G={x0}:=(QC (Z9 hi) (by rw [Zd];omega)).symm;have N:vt⊆F.filter (λa=>x0∈a):=λa P=>by
   obtain⟨x,hx⟩:=Zr (I P).2;have vw:x∈b\G:=Qg ⟨(K hx).2,λhB=>(I hB).2 a (I P).1 (K hx).1⟩;rw [kh,Q] at vw;exact J ⟨(I P).1,vw▸(K hx).1⟩
  have k8:((F.filter (λa=>x0∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 h1 a2 W M=>by
   change Disjoint _ _;rw [Qm];intro z z1 z2;have gc:x0≠z:=λh=>Q8 (QL:Disjoint b U) (K k2).2 (h▸(K z1).2);have k6:({x0,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I W).2⟩};{exact R ⟨(K z1).1,(K z2).1⟩}
   have ht:=k a1 (O (I (I h1).1).1).2
    a2 (O (I (I W).1).1).2 M
   have g7:2<=#(a1∩a2):=(Q6 gc).symm▸Q1 k6;omega
  have ka:#(F.filter (λa=>x0∈a))<=3:=by
   have W:2*#(F.filter (λa=>x0∈a))<=6:=by
    calc _=∑_a∈F.filter (λa=>x0∈a),2:=by rw [Qi,Qj,Qn]
      _<=∑a∈F.filter (λa=>x0∈a),#(a∩U):=QB λa P=>(I (I P).1).2
      _=#((F.filter (λa=>x0∈a)).biUnion (λa=>a∩U)):=(QI k8).symm
      _<=#U:=Q1 (Z6 λ_ _=>Qt)
      _=6:=l
   omega
  exact(Q1 N).trans ka
 obtain⟨e0,vn⟩:=Qb (by rw [Qh (Qc _ _)];change 0<#F - #vt;omega:0<#(F\vt));have v9:=(Q3 vn).1;have vq:Disjoint e0 b:=(by by_contra gg;exact(Q3 vn).2 (J ⟨v9,gg⟩));obtain⟨v0,vb⟩:=Ji g c0 {e0} (λA _=>vo A);have v3:∀A B:↑(F\{e0}),A≠B->(A.1∩B.1).Nonempty->v0 A≠v0 B:=λA B M hmeet v2=>o _ _ (λh=>M (Q4 (by injection h))) hmeet (vb A B v2);have hl:5<=#(F\{e0}):=(by rw [Qh (Z9 v9),Zd];omega);obtain⟨c5,v5,H⟩:=Jg (F\{e0}) hl v0 v3;have vg:∑a∈F\{e0},#(a∩U)<=22:=(by have vp:=Zv (Z9 v9) (f:=λa=>#(a∩U));rw [ZS] at vp;have:=(I v9).2;omega);refine V {e0} (Z9 v9) (λa P=>(Qx P)▸vq)
  (λa1 h1 a2 W M=>(M ((Qx h1).trans (Qx W).symm)).elim) c5 v5 H ?_ ?_ ?_
 {
 intro d;obtain⟨Ad,h9⟩:=H d;have W:2<=∑A∈(F\{e0}).attach.filter (λA=>c5 A=d),#(A.1∩U):=by
  calc 2<=#(Ad.1∩U):=(I (Q3 Ad.2).1).2
    _<=_:=ZQ (f:=λA:↑(F\{e0})=>#(A.1∩U)) (λ_ _=>Nat.zero_le _) (J ⟨QH _ _,h9⟩)
 omega}
 {rw [QE (by omega:#Z≠1),QE (singleton_ne_empty e0)];omega}
 {omega}}}
 {
 let E:=(F.attach.filter (λA=>g A=c0)).image Subtype.val;have T:E⊆F:=λa P=>by obtain⟨A,_,rfl⟩:=Q2 P;exact A.2
 have vl:∀a∈E,Disjoint a b:=λa P=>by obtain⟨A,hA,rfl⟩:=Q2 P;exact vs A (I hA).2
 have v6:∀a1∈E,∀a2∈E,a1≠a2->Disjoint a1 a2:=λa1 h1 a2 W M=>by
  obtain⟨A1,hg,rfl⟩:=Q2 h1;obtain⟨A2,hf,rfl⟩:=Q2 W;rw [W6];by_contra k9;exact o A1 A2 (λh=>M (Q7 Subtype.val h)) (Zh k9) ((I hg).2.trans (I hf).2.symm)
 have ho:E≠∅:=nonempty_iff_ne_empty.mp ⟨A0.1,Qw ⟨A0,J ⟨QH _ _,g6⟩,rfl⟩⟩;have km:2<=∑a∈E,#(a∩U):=by
  have hs:A0.1∈E:=Qw ⟨A0,J ⟨QH _ _,g6⟩,rfl⟩
  calc 2<=#(A0.1∩U):=(I A0.2).2
    _<=_:=ZQ (f:=λa:Finset (Fin n)=>#(a∩U)) (λ_ _=>Nat.zero_le _) hs
 have vg:∑a∈F\E,#(a∩U)<=22:=(by have vp:=Zv T (f:=λa=>#(a∩U));omega)
 by_cases k7:#(F\E)<=4
 {
 let e4:↑(F\E)->Fin 4:=λA=>Fin.castLE k7 ((F\E).equivFin A);have hu:∀A B:↑(F\E),A≠B->(A.1∩B.1).Nonempty->e4 A≠e4 B:=λA B M _ v2=>M ((F\E).equivFin.injective (Fin.ext (by simpa [e4] using Q7 Fin.val v2)));refine PM.Wu L b C q k m E T vl v6 e4 hu v.symm (by change 1<=#U;omega) ?_;dsimp only;have vk:=PM.Wt L b E e4 hu;dsimp only at vk;have k4:∑a∈F\E,#(a∩U)<=12:=by
  calc _<=∑_a∈F\E,3:=QB λa P=>r a (Q3 P).1
    _=3*#(F\E):=by rw [Qi,Qj,Qn]
    _<=12:=by omega
 change #G<=_;change _+∑a∈F\E,#(a∩U)=4*#U at vk;rw [l] at vk;omega}
 {
 obtain⟨v0,vb⟩:=Ji g c0 E (λA hAn h8=>hAn (Qw ⟨A,J ⟨QH _ _,h8⟩,rfl⟩));have v3:∀A B:↑(F\E),A≠B->(A.1∩B.1).Nonempty->v0 A≠v0 B:=λA B M hmeet v2=>o _ _ (λh=>M (Q4 (by injection h))) hmeet (vb A B v2);obtain⟨c5,v5,H⟩:=Jg (F\E) (by omega) v0 v3;refine V E T vl v6 c5 v5 H ?_ ?_ ?_
 {
 intro d;obtain⟨Ad,h9⟩:=H d;have W:2<=∑A∈(F\E).attach.filter (λA=>c5 A=d),#(A.1∩U):=by
  calc 2<=#(Ad.1∩U):=(I (Q3 Ad.2).1).2
    _<=_:=ZQ (f:=λA:↑(F\E)=>#(A.1∩U)) (λ_ _=>Nat.zero_le _) (J ⟨QH _ _,h9⟩)
 omega}
 {rw [QE (by omega:#Z≠1),QE ho];omega}
 {omega}}}
set_option maxHeartbeats 600000 in
lemma Jv {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (F:b∈L) (s:∀a∈L,2<=#a) (l:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (q:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (r:#(univ\b)=6) (o:#b=4) (H:n=10) (m:∀a∈(L.erase b).filter (λa=>2<=#(a∩(univ\b))),#(a∩(univ\b))<=3) (u:1<=#(((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3))) (g:↑((L.erase b).filter (λa=>2<=#(a∩(univ\b))))->Fin 6) (v:∀A B,A≠B->(A.1∩B.1).Nonempty->g A≠g B) (C:#(((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).filter (λa=>#(a∩(univ\b))=3))=1->(∀d:Fin 6,4<=∑X∈((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).attach.filter (λX=>g X=d),#(X.1∩(univ\b)))/\(6<=∑X∈((L.erase b).filter (λa=>2<=#(a∩(univ\b)))).attach.filter (λX=>g X=0),#(X.1∩(univ\b)))) (k:∀c:Fin 6,∃A,g A=c/\¬Disjoint A.1 b) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 let U:=univ\b;change #U=6 at r;let W:=(L.erase b).filter (λa=>2<=#(a∩U));let v2:=b.filter (λx=>∀a∈W,x∉a);let G:=(b×ˢU).filter (λp=>({p.1,p.2}:Finset (Fin n))∈L);let L3:=W.filter (λa=>#(a∩U)=3);let L2:=W.filter (λa=>#(a∩U)=2);change ∀a∈W,#(a∩U)<=3 at m;change 1<=#L3 at u;have gt:W=L3∪L2:=by
  ext a;simp only [L3,L2,QT,Qp];refine⟨λha=>?_,λh=>by rcases h with ⟨ha,_⟩|⟨ha,_⟩<;>exact ha⟩;have h2:=(I ha).2;have h3:=m a ha
  by_cases h:#(a∩U)=3;exact Or.inl ⟨ha,h⟩;exact Or.inr ⟨ha,by omega⟩
 have gx:Disjoint L3 L2:=QA λa h1 h2=>by have:=(I h1).2;have:=(I h2).2;omega
 have u7:6*#L3+2*#L2=30:=by
  have kc:=PM.Wn L b F l q;change ∑a∈W,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at kc;rw [gt,Zn gx,r] at kc;have s3:∑a∈L3,#(a∩U)*(#(a∩U) - 1)=6*#L3:=by
   calc _=∑_a∈L3,6:=Qu rfl λa ha=>by rw [(I ha).2]
     _=6*#L3:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)*(#(a∩U) - 1)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa ha=>by rw [(I ha).2]
     _=2*#L2:=by rw [Qi,Qj,Qn]
  omega
 have g3:∑a∈W,#(a∩U)=30 - 3*#L3:=by
  rw [gt,Zn gx];have s3:∑a∈L3,#(a∩U)=3*#L3:=by
   calc _=∑_a∈L3,3:=Qu rfl λa ha=>(I ha).2
     _=3*#L3:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa ha=>(I ha).2
     _=2*#L2:=by rw [Qi,Qj,Qn]
  omega
 have gu:∀a∈W,∀x∈a∩b,∀y∈a∩U,(x,y)∉G:=λa ha x hx y hy=>Jr L b l ha hx hy;have vh:∀x∈b,#(G.filter (·.1=x))+∑a∈W.filter (λa=>x∈a),#(a∩U)<=6:=λx Y=>Js L b l r Y;have he:∀x∈b,#(W.filter (λa=>x∈a))<=3:=λx Y=>by
  have hq:=vh x Y;have h2:2*#(W.filter (λa=>x∈a))<=∑a∈W.filter (λa=>x∈a),#(a∩U):=by
   calc _=∑_a∈W.filter (λa=>x∈a),2:=by rw [Qi,Qj,Qn]
     _<=_:=QB λa ha=>(I (I ha).1).2
  omega
 have v3:∀x∈b,2<=#(W.filter (λa=>x∈a))->#(G.filter (·.1=x))<=2:=λx Y h2=>by
  have hq:=vh x Y;have h4:4<=∑a∈W.filter (λa=>x∈a),#(a∩U):=by
   calc 4<=2*#(W.filter (λa=>x∈a)):=by omega
     _=∑_a∈W.filter (λa=>x∈a),2:=by rw [Qi,Qj,Qn]
     _<=_:=QB λa ha=>(I (I ha).1).2
  omega
 have vp:∀x∈b,#(W.filter (λa=>x∈a))=3->∀y∈U,(x,y)∉G:=λx Y h3 y hy hG=>by
  have hq:=vh x Y;have h6:6<=∑a∈W.filter (λa=>x∈a),#(a∩U):=by
   calc 6=2*#(W.filter (λa=>x∈a)):=by omega
     _=∑_a∈W.filter (λa=>x∈a),2:=by rw [Qi,Qj,Qn]
     _<=_:=QB λa ha=>(I (I ha).1).2
  have ps:1<=#(G.filter (·.1=x)):=Qy ⟨(x,y),J ⟨hG,rfl⟩⟩;omega
 have tl:6<=∑x∈b,#(W.filter (λa=>x∈a)):=by
  let fA:Fin 6->W:=λc=>(k c).choose;have kh:QP fA:=λc1 c2 vd=>(k c1).choose_spec.1.symm.trans ((Q7 g vd).trans (k c2).choose_spec.1);let S6:=(univ:Finset (Fin 6)).image (λc=>(fA c).1);have qt:#S6=6:=(by rw [QJ _ (λc1 c2 h=>kh (Q4 h))];decide);have sp:∀a∈S6,∃x∈b,x∈a:=λa ha=>by
   obtain⟨c,_,rfl⟩:=Q2 ha;obtain⟨x,hx⟩:=Zr (k c).choose_spec.2;exact⟨x,(K hx).2,(K hx).1⟩
  have v0:S6⊆b.biUnion (λx=>W.filter (λa=>x∈a)):=λa ha=>by
   obtain⟨c,_,rfl⟩:=Q2 ha;obtain⟨x,Y,gq⟩:=sp (fA c).1 ha;exact Z1 ⟨x,Y,J ⟨(fA c).2,gq⟩⟩
  calc 6=#S6:=qt.symm
    _<=#(b.biUnion (λx=>W.filter (λa=>x∈a))):=Q1 v0
    _<=∑x∈b,#(W.filter (λa=>x∈a)):=Zz
 have u0:#v2<=2:=by
  have tk:∑x∈b,#(W.filter (λa=>x∈a))=∑x∈b\v2,#(W.filter (λa=>x∈a)):=by
   have kc:=Zv (Qc (λx=>∀a∈W,x∉a) b) (f:=λx=>#(W.filter (λa=>x∈a)));have h0:∑x∈v2,#(W.filter (λa=>x∈a))=0:=sum_eq_zero λx hx=>by
    rw [ZV,ZU];intro a ha;exact(I hx).2 a (I ha).1 (I ha).2
   change ∑x∈b\v2,_+∑x∈v2,_=_ at kc;omega
  have m:∑x∈b\v2,#(W.filter (λa=>x∈a))<=3*#(b\v2):=by
   calc _<=∑_x∈b\v2,3:=QB λx hx=>he x (Q3 hx).1
     _=3*#(b\v2):=by rw [Qi,Qj,Qn]
  have ql:#(b\v2)=4 - #v2:=(by rw [Qh (Qc _ _)];change #b - #v2=4 - #v2;omega);omega
 let M:Finset (Fin 6×Fin n):=((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:W,g A=cy.1->cy.2∉A.1);have h5:#M=6+3*#L3:=by
  let c6:↑(W\∅)->Fin 6:=λA=>g ⟨A.1,(Q3 A.2).1⟩;have uy:∀A B:↑(W\∅),A≠B->(A.1∩B.1).Nonempty->c6 A≠c6 B:=λA B V hmeet=>v _ _ (λh=>V (Q4 (by injection h))) hmeet;have qn:=PM.Wt L b ∅ c6 uy;dsimp only at qn;have ry:((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:↑(W\∅),c6 A=cy.1->cy.2∉A.1)=M:=(by ext cy;simp only [M,Qp];refine and_congr_right λ_=>⟨λh A hA=>h ⟨A.1,Qg ⟨A.2,Ql _⟩⟩ hA,λh A hA=>h ⟨A.1,(Q3 A.2).1⟩ hA⟩);change #(((univ:Finset (Fin 6))×ˢU).filter (λcy=>∀A:↑(W\∅),c6 A=cy.1->cy.2∉A.1))+∑a∈W\∅,#(a∩U)=6*#U at qn;rw [ry,Zf,r,g3] at qn;have ru:3*#L3<=30:=(by omega);omega
 have vj:∀c:Fin 6,#(M.filter (·.1=c))+∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)=6:=λc=>by
  let S:=(W.attach.filter (λX=>g X=c)).image Subtype.val;have gs:(S:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 h1 a2 h2 V=>by
   obtain⟨A1,hA1,rfl⟩:=Q2 h1;obtain⟨A2,hA2,rfl⟩:=Q2 h2;exact QA λz z1 z2=>v A1 A2 (λh=>V (Q7 Subtype.val h))
    ⟨z,R ⟨(K z1).1,(K z2).1⟩⟩ ((I hA1).2.trans (I hA2).2.symm)
  have gf:#(S.biUnion (λa=>a∩U))=∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U):=(by rw [QI gs,sum_image (λX1 _ X2 _ h=>Q4 h)]);have vd:(M.filter (·.1=c)).image Qv=U\S.biUnion (λa=>a∩U):=by
   ext y;simp only [M,S,Z4,Qp,ZD,Qd,Z2,Zj,Za,QV,QH];constructor
   {rintro⟨⟨c',y'⟩,⟨⟨hy',hfor⟩,hc'⟩,rfl⟩;refine⟨hy',λ⟨a,⟨A,vw,kj⟩,pz⟩=>hfor A (vw.trans hc'.symm) (kj▸pz.1)⟩};{rintro⟨hy,sb⟩;exact⟨(c,y),⟨⟨hy,λA vw hyA=>sb ⟨A.1,⟨A,vw,rfl⟩,⟨hyA,hy⟩⟩⟩,rfl⟩,rfl⟩}
  have vv:QR Qv (M.filter (·.1=c):Set (Fin 6×Fin n)):=λp1 h1 p2 h2 h=>Qo ((I h1).2.trans (I h2).2.symm) h;have hc:=Q7 Finset.card vd;rw [QF vv,Qh (Z6 λ_ _=>Qt),r,gf] at hc;have ga:∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=6:=(by rw [<- gf];exact(Q1 (Z6 λ_ _=>Qt)).trans (Z5 r));omega
 have vf:∀c:Fin 6,#(M.filter (·.1=c))<=4:=λc=>by
  obtain⟨A,vw,_⟩:=k c;have h2:2<=∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U):=((I A.2).2).trans (ZQ (f:=λX:W=>#(X.1∩U)) (λ_ _=>Nat.zero_le _) (J ⟨QH _ _,vw⟩));have:=vj c;omega
 have v9:#L3=1->∀c:Fin 6,#(M.filter (·.1=c))<=2:=λh1 c=>by
  have h4:=(C h1).1 c;change 4<=∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U) at h4;have:=vj c;omega
 have vo:∀y∈U,3<=#(W.filter (λa=>y∈a))/\#(W.filter (λa=>y∈a))<=5/\(#(W.filter (λa=>y∈a))=3↔#(L3.filter (λa=>y∈a))=2):=λy hy=>by
  have qq:(W.filter (λa=>y∈a)).biUnion (λa=>(a∩U).erase y)=U.erase y:=by
   ext z;simp only [Za,Qp,Zi,QV];refine⟨λ⟨_,_,gm,_,hzU⟩=>⟨gm,hzU⟩,λ⟨gm,hzU⟩=>?_⟩;obtain⟨e,tp,gn,ue⟩:=q y z gm.symm;have pf:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸gn) hy;have v0:({y,z}:Finset (Fin n))⊆e∩U:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl<;>exact R (by tauto)
   exact⟨e,⟨J ⟨Qf ⟨pf,tp⟩,(Q6 gm.symm).symm▸Q1 v0⟩,gn⟩,gm,ue,hzU⟩
  have qj:((W.filter (λa=>y∈a)):Set (Finset (Fin n))).PairwiseDisjoint (λa=>(a∩U).erase y):=by
   intro a1 h1 a2 h2 V;change Disjoint _ _;rw [Qm];intro z r4 uf;have gm:=(O r4).1;have v0:({y,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I h2).2⟩};{exact R ⟨(K (O r4).2).1,(K (O uf).2).1⟩}
   have gb:=l a1 (O (I (I h1).1).1).2
    a2 (O (I (I h2).1).1).2 V
   have h8:2<=#(a1∩a2):=(Q6 gm.symm).symm▸Q1 v0;omega
  have hc:=Q7 Finset.card qq;rw [QI qj,Q9 hy,r] at hc;have g5:W.filter (λa=>y∈a)=L3.filter (λa=>y∈a)∪L2.filter (λa=>y∈a):=(by rw [gt,filter_union]);have sj:Disjoint (L3.filter (λa=>y∈a)) (L2.filter (λa=>y∈a)):=gx.mono (Qc _ _) (Qc _ _);rw [g5,Zn sj] at hc;have s3:∑a∈L3.filter (λa=>y∈a),#((a∩U).erase y)=2*#(L3.filter (λa=>y∈a)):=by
   calc _=∑_a∈L3.filter (λa=>y∈a),2:=Qu rfl λa ha=>by
         rw [Q9 (R ⟨(I ha).2,hy⟩),(I (I ha).1).2]
     _=2*_:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2.filter (λa=>y∈a),#((a∩U).erase y)=#(L2.filter (λa=>y∈a)):=by
   calc _=∑_a∈L2.filter (λa=>y∈a),1:=Qu rfl λa ha=>by
         rw [Q9 (R ⟨(I ha).2,hy⟩),(I (I ha).1).2]
     _=_:=by simp
  have rj:#(W.filter (λa=>y∈a))=#(L3.filter (λa=>y∈a))+#(L2.filter (λa=>y∈a)):=(by rw [g5,QN sj]);exact⟨by omega,by omega,by omega⟩
 have ki:∀y∈U,#(M.filter (·.2=y))+#(W.filter (λa=>y∈a))=6:=λy hy=>by
  let Sy:=W.filter (λa=>y∈a);let vl:=Sy.attach.image (λa=>g ⟨a.1,(I a.2).1⟩);have sw:#vl=#Sy:=by
   have vv:QP (λa:Sy=>g ⟨a.1,(I a.2).1⟩):=λa1 a2 vd=>by
    by_contra V;exact v ⟨a1.1,(I a1.2).1⟩ ⟨a2.1,(I a2.2).1⟩ (λh=>V (Q4 (by injection h)))
     ⟨y,R ⟨(I a1.2).2,(I a2.2).2⟩⟩ vd
   rw [QJ _ vv,Zm]
  have vd:(M.filter (·.2=y)).image Qq=univ\vl:=by
   ext c;simp only [M,vl,Sy,Z4,Qp,ZD,Qd,Z2,Zj,QH];constructor
   {rintro⟨⟨c',y'⟩,⟨⟨_,hfor⟩,hy'⟩,rfl⟩ ⟨a,kj⟩;exact hfor ⟨a.1,(I a.2).1⟩ kj (hy'.symm▸(I a.2).2)};{intro sb;refine⟨(c,y),⟨⟨hy,λA vw hyA=>sb ⟨⟨A.1,J ⟨A.2,hyA⟩⟩,vw⟩⟩,rfl⟩,rfl⟩}
  have vv:QR Qq (M.filter (·.2=y):Set (Fin 6×Fin n)):=λp1 h1 p2 h2 h=>Qo h ((I h1).2.trans (I h2).2.symm);have hc:=Q7 Finset.card vd;rw [QF vv,Qh (QS _),QO,QZ,sw] at hc;have rg:#Sy<=5:=(vo y hy).2.1;change #(M.filter (·.2=y))+#Sy=6;omega
 have v1:∀y∈U,1<=#(M.filter (·.2=y))/\#(M.filter (·.2=y))<=3:=λy hy=>by
  have:=ki y hy;have:=vo y hy;omega
 have vi:∀y:Fin n,#(M.filter (·.2=y))<=3:=λy=>by
  by_cases hy:y∈U;exact(v1 y hy).2
  have qi:M.filter (·.2=y)=∅:=Zs λp hp=>hy ((I hp).2▸(Qs (I (I hp).1).1).2);rw [qi,ZI];decide
 have v5:#L3=1->∀y:Fin n,#(M.filter (·.2=y))<=2:=λh1 y=>by
  by_cases hy:y∈U
  {
 have hc:=ki y hy;have hd:=vo y hy;have h3le1:#(L3.filter (λa=>y∈a))<=1:=(Q1 (Qc _ _)).trans (Z5 h1);have hne3:#(W.filter (λa=>y∈a))≠3:=λh=>by have:=hd.2.2.mp h;omega
 omega}
  {have qi:M.filter (·.2=y)=∅:=Zs λp hp=>hy ((I hp).2▸(Qs (I (I hp).1).1).2);rw [qi,ZI];decide}
 have kk:#L3=2->#(U.filter (λy=>#(M.filter (·.2=y))=3))<=1:=λh2=>by
  obtain⟨A,B,hAB,ti⟩:=QX h2;have hA:A∈L3:=ti▸Qz A {B};have hB:B∈L3:=ti▸QG (Qe B);have v0:U.filter (λy=>#(M.filter (·.2=y))=3)⊆A∩B:=λy hy=>by
   have r6:=(I hy).1;have hc3:=(I hy).2;have qm:#(W.filter (λa=>y∈a))=3:=(by have:=ki y r6;omega);have qu:#(L3.filter (λa=>y∈a))=2:=(vo y r6).2.2.mp qm;have vd:L3.filter (λa=>y∈a)=L3:=QC (Qc _ _) (by rw [qu,h2]);have hA':A∈L3.filter (λa=>y∈a):=vd.symm▸hA;have hB':B∈L3.filter (λa=>y∈a):=vd.symm▸hB;exact R ⟨(I hA').2,(I hB').2⟩
  exact(Q1 v0).trans (l A (O (I (I hA).1).1).2 B (O (I (I hB).1).1).2 hAB)
 have vn:∀S:Finset (Fin n),S⊆b->3<=#S->∀c y,(c,y)∈M->∃x∈S,∀A:W,g A=c->x∉A.1:=λS hSb gi c y hcy=>by
  have ps:1<=#(M.filter (·.1=c)):=Qy ⟨(c,y),J ⟨hcy,rfl⟩⟩;have tr:#(W.attach.filter (λX=>g X=c))<=2:=by
   have qz:∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=5:=(by have:=vj c;omega);have h2:2*#(W.attach.filter (λX=>g X=c))<=∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U):=by
    calc _=∑_X∈W.attach.filter (λX=>g X=c),2:=by rw [Qi,Qj,Qn]
      _<=_:=QB λX _=>(I X.2).2
   omega
  let t4:=S.filter (λx=>∃A:W,g A=c/\x∈A.1);have r1:#t4<=2:=by
   let fA:t4->W:=λx=>(I x.2).2.choose;have kh:QP fA:=λx1 x2 vd=>by
    by_contra V;have v0:({x1.1,x2.1}:Finset (Fin n))⊆(fA x1).1∩b:=λz hz=>by
     simp only [Q0,Q] at hz;rcases hz with rfl|rfl
     {exact R ⟨(I x1.2).2.choose_spec.2,hSb (I x1.2).1⟩};{exact R ⟨vd▸(I x2.2).2.choose_spec.2,hSb (I x2.2).1⟩}
    have gb:=l (fA x1).1 (O (I (fA x1).2).1).2 b F (O (I (fA x1).2).1).1;have h8:2<=#((fA x1).1∩b):=(Q6 (λh=>V (Q4 h))).symm▸Q1 v0;omega
   have v0:(univ:Finset t4).image fA⊆W.attach.filter (λA=>g A=c):=λA hA=>by
    obtain⟨x,_,rfl⟩:=Q2 hA;exact J ⟨QH _ _,(I x.2).2.choose_spec.1⟩
   calc #t4=#((univ:Finset t4).image fA):=by rw [QJ _ kh,QO,Z8]
     _<=#(W.attach.filter (λA=>g A=c)):=Q1 v0
     _<=2:=tr
  obtain⟨x,hx⟩:=Qb (by rw [Qh (Qc _ _)];change 0<#S - #t4;omega:0<#(S\t4));exact⟨x,(Q3 hx).1,λA vw hxA=>(Q3 hx).2 (J ⟨(Q3 hx).1,⟨A,vw,hxA⟩⟩)⟩
 let v8:=U.filter (λy=>4<=#(G.filter (·.2=y)));have v4:∀y∈v8,∀x∈b,(x,y)∈G:=λy hy x Y=>by
  have hy4:=(I hy).2;have v0:(G.filter (·.2=y)).image Qq⊆b:=λz hz=>by
   obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).1
  have vv:QR Qq (G.filter (·.2=y):Set (Fin n×Fin n)):=λp1 h1 p2 h2 h=>Qo h ((I h1).2.trans (I h2).2.symm);have vd:(G.filter (·.2=y)).image Qq=b:=QC v0 (by rw [QF vv,o];omega);obtain⟨p,hp,rfl⟩:=Q2 (vd.symm▸Y);obtain⟨ur,hf⟩:=I hp;rw [<- hf];exact ur
 have ho:∀x∈b,2<=#(W.filter (λa=>x∈a))->#v8<=2:=λx Y h2=>by
  let Sx:=W.filter (λa=>x∈a);have gs:(Sx:Set (Finset (Fin n))).PairwiseDisjoint (λa=>a∩U):=λa1 h1 a2 h8 V=>by
   change Disjoint _ _;rw [Qm];intro z z1 z2;have ug:x≠z:=λh=>Q8 (QL:Disjoint b U) Y (h▸(K z1).2);have v0:({x,z}:Finset (Fin n))⊆a1∩a2:=λw hw=>by
    simp only [Q0,Q] at hw;rcases hw with rfl|rfl
    {exact R ⟨(I h1).2,(I h8).2⟩};{exact R ⟨(K z1).1,(K z2).1⟩}
   have gb:=l a1 (O (I (I h1).1).1).2
    a2 (O (I (I h8).1).1).2 V
   have h2'':2<=#(a1∩a2):=(Q6 ug).symm▸Q1 v0;omega
  have ux:4<=#(Sx.biUnion (λa=>a∩U)):=by
   rw [QI gs]
   calc 4<=2*#Sx:=by change 2<=#Sx at h2;omega
     _=∑_a∈Sx,2:=by rw [Qi,Qj,Qn]
     _<=_:=QB λa ha=>(I (I ha).1).2
  have v0:v8⊆U\Sx.biUnion (λa=>a∩U):=λy hy=>by
   refine Qg ⟨(I hy).1,λqq=>?_⟩;obtain⟨a,rm,pz⟩:=Z0 qq;exact gu a (I rm).1 x (R ⟨(I rm).2,Y⟩) y pz (v4 y hy x Y)
  exact(Q1 v0).trans (by rw [Qh (Z6 λ_ _=>Qt),r];omega)
 have gy:∀y∈U,#(G.filter (·.2=y))<=4:=λy _=>by
  have vv:QR Qq (G.filter (·.2=y):Set (Fin n×Fin n)):=λp1 h1 p2 h2 h=>Qo h ((I h1).2.trans (I h2).2.symm);rw [<- QF vv];exact(Q1 λz hz=>by obtain⟨p,hp,rfl⟩:=Q2 hz;exact(Qs (I (I hp).1).1).1).trans (Z5 o)
 have vq:∀x∈b,x∉v2->4<=#(G.filter (·.1=x))->∃ex:W,W.filter (λa=>x∈a)={ex.1}/\#(ex.1∩U)=2/\#(G.filter (·.1=x))=4/\(∀y∈U,y∉ex.1->(x,y)∈G)/\3<=#(M.filter (λcy=>cy.1≠g ex/\cy.2∉ex.1)):=λx Y hx_nB hdeg4=>by
  have ut:∃a∈W,x∈a:=(by by_contra g9;push Not at g9;exact hx_nB (J ⟨Y,g9⟩));obtain⟨ex,ks,r7⟩:=ut;have hq:=vh x Y;have gb:#(W.filter (λa=>x∈a))<=1:=(by by_contra h2;have:=v3 x Y (by omega);omega);have k3:W.filter (λa=>x∈a)={ex}:=(QC (Z9 (J ⟨ks,r7⟩)) (by rw [Zd];omega)).symm;have gd:#(ex∩U)=2:=(by rw [k3,ZS] at hq;have:=(I ks).2;omega);have tq:#(G.filter (·.1=x))=4:=(by rw [k3,ZS,gd] at hq;omega);have q6:∀y∈U,y∉ex->(x,y)∈G:=λy hy hyne=>by
   have V:x≠y:=λh=>Q8 (QL:Disjoint b U) Y (h▸hy);obtain⟨e,tp,uh,gn⟩:=q x y V;have pf:e≠b:=λh=>Q8 (QL:Disjoint b U) (h▸gn) hy;have pg:e∉W:=λheLU=>by
    have hm:e∈W.filter (λa=>x∈a):=J ⟨heLU,uh⟩;rw [k3,Q] at hm;exact hyne (hm▸gn)
   have hlt2:#(e∩U)<=1:=(by by_contra h2;exact pg (J ⟨Qf ⟨pf,tp⟩,by omega⟩));have us:=l e tp b F pf;have v0:e⊆(e∩b)∪(e∩U):=λz hz=>by
    by_cases r3:z∈b;exact QU _ (R ⟨hz,r3⟩)
    exact Z3 _ (R ⟨hz,Qg ⟨Qd _,r3⟩⟩)
   have gw:#e=2:=(by have:=s e tp;have:=(Q1 v0).trans (Zk _ _);omega);have vd:({x,y}:Finset (Fin n))=e:=QC
    (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [gw,Q6 V])
   exact J ⟨Zc ⟨Y,hy⟩,vd.symm▸tp⟩
  refine⟨⟨ex,ks⟩,k3,gd,tq,q6,?_⟩;obtain⟨ya,yb,r5,sf⟩:=QX gd;have pp:=(K (sf.symm▸Qz ya {yb})).2;have po:=(K (sf.symm▸QG (Qe yb))).2;let cx:=g ⟨ex,ks⟩;let tx:=M.filter (·.1=cx)∪M.filter (·.2=ya)∪M.filter (·.2=yb);have pb:M\tx⊆M.filter (λcy=>cy.1≠cx/\cy.2∉ex):=λp hp=>by
   obtain⟨ve,qg⟩:=Q3 hp;refine J ⟨ve,λhc=>qg (QU _ (QU _ (J ⟨ve,hc⟩))),λgn=>?_⟩;have hm:p.2∈({ya,yb}:Finset (Fin n)):=sf▸R ⟨gn,(Qs (I ve).1).2⟩;simp only [Q0,Q] at hm;rcases hm with h|h
   {exact qg (QU _ (Z3 _ (J ⟨ve,h⟩)))};{exact qg (Z3 _ (J ⟨ve,h⟩))}
  have rz:#tx<=#(M.filter (·.1=cx))+#(M.filter (·.2=ya))+#(M.filter (·.2=yb)):=(Zk _ _).trans (Nat.add_le_add_right (Zk _ _) _);have u2:3<=#M - #tx:=by
   by_cases h1:#L3=1;{have:=v9 h1 cx;have:=v5 h1 ya;have:=v5 h1 yb;omega}
   {
 by_cases h2:#L3=2
 {
 have h1max:=kk h2;have qb:#(M.filter (·.2=ya))+#(M.filter (·.2=yb))<=5:=by
  have la:=(v1 ya pp).2;have lb:=(v1 yb po).2;by_contra h6;have ha3:#(M.filter (·.2=ya))=3:=(by omega);have hb3:#(M.filter (·.2=yb))=3:=(by omega);have qc:({ya,yb}:Finset (Fin n))⊆U.filter (λy=>#(M.filter (·.2=y))=3):=λz hz=>by
   simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact J ⟨by assumption,by assumption⟩
  have:=Q1 qc;rw [Q6 r5] at this;omega
 have:=vf cx;omega}
 {have:=vf cx;have:=(v1 ya pp).2;have:=(v1 yb po).2;omega}}
  have tu:tx⊆M:=QY (QY (Qc _ _) (Qc _ _)) (Qc _ _)
  calc 3<=#M - #tx:=u2
    _=#(M\tx):=(Qh tu).symm
    _<=_:=Q1 pb
 have vk:∀(E:Finset (Fin 6×Fin n)) (D:ℕ),E⊆M->(∀c:Fin 6,#(E.filter (·.1=c))<=D)->(∀y:Fin n,#(E.filter (·.2=y))<=D)->∃N:Fin D->Finset (Fin 6×Fin n),(∀d,N d⊆E)/\(∀d,∀p1∈N d,∀p2∈N d,p1≠p2->p1.1≠p2.1/\p1.2≠p2.2)/\(∀d1 d2,d1≠d2->Disjoint (N d1) (N d2))/\∑d:Fin D,#(N d)=#E:=λE D _ hr hc=>by
  obtain⟨tv,qp,qo⟩:=NB.Wc E D hr hc;let N:Fin D->Finset (Fin 6×Fin n):=λd=>(E.attach.filter (λe=>tv e=d)).image Subtype.val;refine⟨N,λd p hp=>by obtain⟨e,_,rfl⟩:=Q2 hp;exact e.2,λd p1 h1 p2 h2 V=>?_,λd1 d2 V=>?_,?_⟩
  {obtain⟨e1,si,rfl⟩:=Q2 h1;obtain⟨e2,gw,rfl⟩:=Q2 h2;have pt:e1≠e2:=λh=>V (Q7 Subtype.val h);have th:tv e1=tv e2:=(I si).2.trans (I gw).2.symm;exact⟨λh=>qp e1 e2 pt h th,λh=>qo e1 e2 pt h th⟩};{rw [Qm];intro p h1 h2;obtain⟨e1,si,rfl⟩:=Q2 h1;obtain⟨e2,gw,kj⟩:=Q2 h2;have:e1=e2:=Q4 kj.symm;exact V ((I si).2.symm.trans ((Q7 tv this).trans (I gw).2))}
  {
 have gs:((univ:Finset (Fin D)):Set (Fin D)).PairwiseDisjoint N:=λd1 _ d2 _ V=>by
  change Disjoint _ _;rw [Qm];intro p h1 h2;obtain⟨e1,si,rfl⟩:=Q2 h1;obtain⟨e2,gw,kj⟩:=Q2 h2;exact V ((I si).2.symm.trans ((Q7 tv (Q4 kj.symm)).trans (I gw).2))
 rw [<- QI gs];have qa:univ.biUnion N=E:=(by ext p;simp only [N,Za,Qd,Z2,Z4,Qp,QH];exact⟨λ⟨_,e,_,kj⟩=>kj▸e.2,λhp=>⟨tv ⟨p,hp⟩,⟨p,hp⟩,rfl,rfl⟩⟩);rw [qa]}
 have v6:∀T:Finset (Fin 6×Fin n×Fin n),(∀t∈T,t.2∈G/\∀A:W,g A=t.1->t.2.1∉A.1/\t.2.2∉A.1)->(∀t1∈T,∀t2∈T,t1≠t2->(t1.1=t2.1->t1.2.1≠t2.2.1/\t1.2.2≠t2.2.2)/\(t1.1≠t2.1->t1.2≠t2.2))->(∀x∈b,#(G.filter (·.1=x)) - #(T.filter (·.2.1=x))<=3)->(∀y∈v8,1<=#(T.filter (·.2.2=y)))->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=Jq L b F s l H g v gy
 by_cases hB2:#v2=2
 {
 obtain⟨xa,xb,vr,hk⟩:=QX hB2;have s0:xa∈v2:=hk▸Qz xa {xb};have tz:xb∈v2:=hk▸QG (Qe xb);have vt:xa∈b/\xb∈b:=⟨(I s0).1,(I tz).1⟩;have g4:∀x∈b\v2,#(W.filter (λa=>x∈a))=3:=λx hx=>by
  have pj:#(b\v2)=2:=(by rw [Qh (Qc _ _)];change #b - #v2=2;omega);have tk:∑z∈b\v2,#(W.filter (λa=>z∈a))=∑z∈b,#(W.filter (λa=>z∈a)):=by
   have kc:=Zv (Qc (λx=>∀a∈W,x∉a) b) (f:=λz=>#(W.filter (λa=>z∈a)));have h0:∑z∈v2,#(W.filter (λa=>z∈a))=0:=sum_eq_zero λz hz=>by
    rw [ZV,ZU];intro a ha;exact(I hz).2 a (I ha).1 (I ha).2
   change ∑z∈b\v2,_+∑z∈v2,_=_ at kc;omega
  have hadd:=Zt (b\v2) (λz=>#(W.filter (λa=>z∈a))) hx;have qd:∑z∈(b\v2).erase x,#(W.filter (λa=>z∈a))<=3:=by
   calc _<=∑_z∈(b\v2).erase x,3:=QB λz hz=>he z (Q3 (Q5 hz)).1
     _=3*#((b\v2).erase x):=by rw [Qi,Qj,Qn]
     _=3:=by rw [Q9 hx,pj]
  have:=he x (Q3 hx).1;omega
 have k0:v8=∅:=Zs λy hy=>by
  obtain⟨x1,q8⟩:=Qb (by rw [Qh (Qc _ _)];change 0<#b - #v2;omega:0<#(b\v2));exact vp x1 (Q3 q8).1 (g4 x1 q8) y (I hy).1 (v4 y hy x1 (Q3 q8).1)
 have qh:∃S1 S2:Finset (Fin 6×Fin n),S1⊆M/\S2⊆M/\Disjoint S1 S2/\3<=#S1/\3<=#S2/\(∀p1∈S1,∀p2∈S1,p1≠p2->p1.1≠p2.1/\p1.2≠p2.2)/\(∀p1∈S2,∀p2∈S2,p1≠p2->p1.1≠p2.1/\p1.2≠p2.2):=by
  by_cases h1:#L3=1
  {
 obtain⟨N,vu,v7,gl,vb⟩:=vk M 2 ZR (v9 h1) (v5 h1);have ga:∀d:Fin 2,#(N d)<=6:=λd=>by
  have vv:QR Qq (N d:Set (Fin 6×Fin n)):=λp1 k6 p2 h8 h=>by
   by_contra V;exact(v7 d p1 k6 p2 h8 V).1 h
  rw [<- QF vv];exact(Q1 (QS _)).trans (by decide)
 rw [Fin.sum_univ_two,h5,h1] at vb;have:=ga 0;have:=ga 1;exact⟨N 0,N 1,vu 0,vu 1,gl 0 1 (by decide),by omega,by omega,v7 0,v7 1⟩}
  {
 have rv:2<=#L3:=(by omega);let K4:=(univ:Finset (Fin 6)).filter (λc=>#(M.filter (·.1=c))=4);let Z:=(univ:Finset (Fin 6)).filter (λc=>#(M.filter (·.1=c))=0);let K5:=((univ:Finset (Fin 6))\(Z∪K4)).filter (λc=>#(M.filter (·.1=c))=1);have u9:#K5<=#L3:=by
  have kp:∀c∈K5,∃a∈L3,∃hLU:a∈W,g ⟨a,hLU⟩=c:=λc hc=>by
   have qb:∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)=5:=(by have:=vj c;have:=(I hc).2;omega);by_contra g9;push Not at g9;have uu:∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)=2*#(W.attach.filter (λX=>g X=c)):=by
    calc _=∑_X∈W.attach.filter (λX=>g X=c),2:=Qu rfl λX hX=>by
          have h2:2<=#(X.1∩U):=(I X.2).2;have h3:=m X.1 X.2;by_contra hne2;exact g9 X.1 (J ⟨X.2,by omega⟩) X.2 (I hX).2
      _=2*_:=by rw [Qi,Qj,Qn]
   omega
  let f3:K5->Finset (Fin n):=λc=>(kp c.1 c.2).choose;have sd:QP f3:=λc1 c2 vd=>by
   obtain⟨_,u4,hc1⟩:=(kp c1.1 c1.2).choose_spec;obtain⟨_,u3,uz⟩:=(kp c2.1 c2.2).choose_spec;have ri:(⟨f3 c1,u4⟩:W)=⟨f3 c2,u3⟩:=Q4 vd;exact Q4 (hc1.symm.trans ((Q7 g ri).trans uz))
  have v0:(univ:Finset K5).image f3⊆L3:=λa ha=>by
   obtain⟨c,_,rfl⟩:=Q2 ha;exact(kp c.1 c.2).choose_spec.1
  calc #K5=#((univ:Finset K5).image f3):=by rw [QJ _ sd,QO,Z8]
    _<=#L3:=Q1 v0
 have tg:Disjoint Z K4:=QA λc h1 h2=>by have:=(I h1).2;have:=(I h2).2;omega
 have r0:∑c:Fin 6,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)=30 - 3*#L3:=by
  have gs:((univ:Finset (Fin 6)):Set (Fin 6)).PairwiseDisjoint (λc=>W.attach.filter (λX=>g X=c)):=λc1 _ c2 _ V=>by change Disjoint _ _;rw [Qm];intro X k6 h8;exact V ((I k6).2.symm.trans (I h8).2)
  rw [<- sum_biUnion gs];have qa:univ.biUnion (λc:Fin 6=>W.attach.filter (λX=>g X=c))=W.attach:=(by ext X;simp);rw [qa,sum_attach W (λa=>#(a∩U)),g3]
 have ra:∑c:Fin 6,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=6*#Z+2*#K4+5*#K5+4*#((univ\(Z∪K4))\K5):=by
  let vR:=(univ:Finset (Fin 6))\(Z∪K4);have um:(univ:Finset (Fin 6))=(Z∪K4)∪vR:=(union_sdiff_of_subset (QS _)).symm;have uw:Disjoint (Z∪K4) vR:=QL;have ul:vR=K5∪(vR\K5):=(union_sdiff_of_subset (Qc _ _)).symm;have uv:Disjoint K5 (vR\K5):=QL
  conv_lhs=>rw [um,Zn uw,Zn tg,ul,Zn uv]
  have sZ:∑c∈Z,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=6*#Z:=by
   calc _<=∑_c∈Z,6:=QB λc hc=>by have:=vj c;omega
     _=6*#Z:=by rw [Qi,Qj,Qn]
  have sK4:∑c∈K4,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=2*#K4:=by
   calc _<=∑_c∈K4,2:=QB λc hc=>by have:=vj c;have:=(I hc).2;omega
     _=2*#K4:=by rw [Qi,Qj,Qn]
  have sK5:∑c∈K5,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=5*#K5:=by
   calc _<=∑_c∈K5,5:=QB λc hc=>by have:=vj c;have:=(I hc).2;omega
     _=5*#K5:=by rw [Qi,Qj,Qn]
  have sO:∑c∈vR\K5,∑X∈W.attach.filter (λX=>g X=c),#(X.1∩U)<=4*#(vR\K5):=by
   calc _<=∑_c∈vR\K5,4:=QB λc hc=>by
         have rk:=(Q3 hc).1;have rf:=(Q3 hc).2;have hne0:#(M.filter (·.1=c))≠0:=λh=>(Q3 rk).2 (QU _ (J ⟨Qd _,h⟩));have hne1:#(M.filter (·.1=c))≠1:=λh=>rf (J ⟨rk,h⟩);have:=vj c;omega
     _=4*#(vR\K5):=by rw [Qi,Qj,Qn]
  change _<=6*#Z+2*#K4+5*#K5+4*#(vR\K5);omega
 have u8:#Z+#K4+#K5+#((univ\(Z∪K4))\K5)=6:=by
  have k6:#(Z∪K4)=#Z+#K4:=QN tg;have h8:#((univ:Finset (Fin 6))\(Z∪K4))=6 - #(Z∪K4):=(by rw [Qh (QS _),QO,QZ]);have h3':#(((univ:Finset (Fin 6))\(Z∪K4))\K5)=#((univ:Finset (Fin 6))\(Z∪K4)) - #K5:=Qh (Qc _ _);have ga:#(Z∪K4)<=6:=(Q1 (QS _)).trans (by decide);have rx:#K5<=#((univ:Finset (Fin 6))\(Z∪K4)):=Q1 (Qc _ _);omega
 have ub:11<=#M - #K4+#Z:=(by omega);have vg:∀c∈K4,∃p∈M,p.1=c:=λc hc=>by
  obtain⟨p,hp⟩:=Qb (by rw [(I hc).2];decide:0<#(M.filter (·.1=c)));exact⟨p,(I hp).1,(I hp).2⟩
 let tj:=K4.attach.image λc=>(vg c.1 c.2).choose;have t3:tj⊆M:=λp hp=>by obtain⟨c,_,rfl⟩:=Q2 hp;exact(vg c.1 c.2).choose_spec.1
 have sz:#tj=#K4:=(by rw [QJ _ (λc1 c2 h=>Q4 ((vg c1.1 c1.2).choose_spec.2.symm.trans ((Q7 Qq h).trans (vg c2.1 c2.2).choose_spec.2))),Zm]);let E':=M\tj;have qx:#E'=#M - #K4:=(by rw [Qh t3,sz]);have sx:∀c:Fin 6,#(E'.filter (·.1=c))<=3:=λc=>by
  by_cases rl:#(M.filter (·.1=c))=4;{have pl:c∈K4:=J ⟨Qd _,rl⟩;let pc:=(vg c pl).choose;have pd:pc∈M.filter (·.1=c):=J ⟨(vg c pl).choose_spec.1,(vg c pl).choose_spec.2⟩;have tn:pc∈tj:=Qw ⟨⟨c,pl⟩,QH _ _,rfl⟩;have v0:E'.filter (·.1=c)⊆(M.filter (·.1=c)).erase pc:=λp hp=>Qf ⟨λh=>(Q3 (I hp).1).2 (h▸tn),J ⟨(Q3 (I hp).1).1,(I hp).2⟩⟩;exact(Q1 v0).trans (by rw [Q9 pd,rl])};{have:=vf c;exact(Q1 (QW _ Zo)).trans (by omega)}
 have sy:∀y:Fin n,#(E'.filter (·.2=y))<=3:=λy=>(Q1 (QW _ Zo)).trans (vi y);obtain⟨N,vu,v7,gl,vb⟩:=vk E' 3 Zo sx sy;have sr:∀d:Fin 3,#(N d)<=6 - #Z:=λd=>by
  have vv:QR Qq (N d:Set (Fin 6×Fin n)):=λp1 k6 p2 h8 h=>by
   by_contra V;exact(v7 d p1 k6 p2 h8 V).1 h
  have v0:(N d).image Qq⊆univ\Z:=λc hc=>by
   obtain⟨p,hp,rfl⟩:=Q2 hc;refine Qg ⟨Qd _,λhZ=>?_⟩;have h0:=(I hZ).2;exact Ql p ((ZC h0)▸J ⟨(Q3 (vu d hp)).1,rfl⟩)
  rw [<- QF vv];exact(Q1 v0).trans (by rw [Qh (QS _),QO,QZ])
 rw [Fin.sum_univ_three,qx] at vb;have l0:=sr 0;have l1:=sr 1;have l2:=sr 2;have hZle6:#Z<=6:=(Q1 (QS _)).trans (by decide)
 by_cases u6:3<=#(N 0)/\3<=#(N 1);{exact⟨N 0,N 1,(vu 0).trans Zo,(vu 1).trans Zo,gl 0 1 (by decide),u6.1,u6.2,v7 0,v7 1⟩}
 {
 by_cases u5:3<=#(N 0)/\3<=#(N 2);{exact⟨N 0,N 2,(vu 0).trans Zo,(vu 2).trans Zo,gl 0 2 (by decide),u5.1,u5.2,v7 0,v7 2⟩}
 {exact⟨N 1,N 2,(vu 1).trans Zo,(vu 2).trans Zo,gl 1 2 (by decide),by omega,by omega,v7 1,v7 2⟩}}}
 obtain⟨S1,S2,hS1,gj,sk,h1c,h2c,h1m,h2m⟩:=qh;let T:Finset (Fin 6×Fin n×Fin n):=S1.image (λp=>(p.1,xa,p.2))∪S2.image (λp=>(p.1,xb,p.2));refine v6 T ?_ ?_ ?_ (λy hy=>(Ql y (k0▸hy)).elim)
 {
 intro t ht;rw [QT] at ht;rcases ht with h|h
 {obtain⟨p,hp,rfl⟩:=Q2 h;have ve:=hS1 hp;have s6:=(Qs (I ve).1).2;exact⟨J ⟨Zc ⟨vt.1,s6⟩,PM.Wr L b F l q vt.1 s6 (I s0).2⟩,λA hA=>⟨(I s0).2 A.1 A.2,(I ve).2 A hA⟩⟩}
 {obtain⟨p,hp,rfl⟩:=Q2 h;have ve:=gj hp;have s6:=(Qs (I ve).1).2;exact⟨J ⟨Zc ⟨vt.2,s6⟩,PM.Wr L b F l q vt.2 s6 (I tz).2⟩,λA hA=>⟨(I tz).2 A.1 A.2,(I ve).2 A hA⟩⟩}}
 {
 intro t1 h1 t2 h2 V;rw [QT] at h1 h2;rcases h1 with h1|h1<;>rcases h2 with h2|h2
 {obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have kd:p1≠p2:=λh=>V (by rw [h]);have hm:=h1m p1 hg p2 hf kd;exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩};{obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;refine⟨λhc=>⟨vr,λhy=>by dsimp only at hc hy;exact Q8 sk hg ((Qo hc hy)▸hf)⟩,λ_ hp=>vr (Qa hp).1⟩};{obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;refine⟨λhc=>⟨vr.symm,λhy=>by dsimp only at hc hy;exact Q8 sk ((Qo hc hy).symm▸hf) hg⟩,λ_ hp=>vr.symm (Qa hp).1⟩}
 {obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have kd:p1≠p2:=λh=>V (by rw [h]);have hm:=h2m p1 hg p2 hf kd;exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}}
 {
 intro x Y;by_cases q7:x∈v2
 {
 have ga:#(G.filter (·.1=x))<=6:=(by have:=vh x Y;omega);rw [hk,Q0,Q] at q7;rcases q7 with rfl|rfl
 {have v0:S1.image (λp=>(p.1,x,p.2))⊆T.filter (·.2.1=x):=λt ht=>J ⟨QU _ ht,by obtain⟨p,_,rfl⟩:=Q2 ht;rfl⟩;have hc:#(S1.image (λp=>(p.1,x,p.2)))=#S1:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;have:=Q1 v0;omega}
 {have v0:S2.image (λp=>(p.1,x,p.2))⊆T.filter (·.2.1=x):=λt ht=>J ⟨Z3 _ ht,by obtain⟨p,_,rfl⟩:=Q2 ht;rfl⟩;have hc:#(S2.image (λp=>(p.1,x,p.2)))=#S2:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;have:=Q1 v0;omega}}
 {
 have h0:#(G.filter (·.1=x))=0:=by
  rw [ZV,ZU];intro p hp;exact vp x Y (g4 x (Qg ⟨Y,q7⟩)) p.2 (Qs (I (I hp).1).1).2 ((I hp).2▸(I hp).1)
 omega}}}
 by_cases hB1:#v2=1
 {
 obtain⟨x0,hk⟩:=Qr hB1;have s4:x0∈v2:=hk▸Qe x0;have k4:x0∈b:=(I s4).1;have kb:∀y∈U,(x0,y)∈G:=λy hy=>J ⟨Zc ⟨k4,hy⟩,PM.Wr L b F l q k4 hy (I s4).2⟩;have vy:∀A:W,x0∉A.1:=λA=>(I s4).2 A.1 A.2;have r2:#(G.filter (·.1=x0))<=6:=(by have:=vh x0 k4;omega)
 by_cases sg:∃x1∈b.erase x0,#(W.filter (λa=>x1∈a))=3
 {
 obtain⟨x1,ka,gr⟩:=sg;have k0:v8=∅:=Zs λy hy=>vp x1 (Q5 ka) gr y (I hy).1 (v4 y hy x1 (Q5 ka));let P:=(b.erase x0).filter (λx=>4<=#(G.filter (·.1=x)));have pv:#P<=1:=by
  by_contra h2;have hge2:2<=#P:=(by omega);obtain⟨xa,gq⟩:=Qb (by omega:0<#P);obtain⟨xb,pq⟩:=Qb (by rw [Q9 gq];omega:0<#(P.erase xa));have Y:=Q5 pq;have vr:xa≠xb:=(O pq).1.symm;have p6:#(W.filter (λa=>xa∈a))<=1:=(by by_contra h';have:=v3 xa (Q5 (I gq).1) (by omega);have:=(I gq).2;omega);have p4:#(W.filter (λa=>xb∈a))<=1:=(by by_contra h';have:=v3 xb (Q5 (I Y).1) (by omega);have:=(I Y).2;omega);have kz:xa≠x1:=λh=>by rw [h,gr] at p6;omega
  have kx:xb≠x1:=λh=>by rw [h,gr] at p4;omega
  have g0:xa≠x0:=(O (I gq).1).1;have ky:xb≠x0:=(O (I Y).1).1;have g2:x1≠x0:=(O ka).1;have qr:b={x0,x1,xa,xb}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl|rfl|rfl;exact k4;exact Q5 ka;exact Q5 (I gq).1;exact Q5 (I Y).1) (by rw [QQ (by simp [g2.symm,g0.symm,ky.symm]),QQ (by simp [kz.symm,kx.symm]),Q6 vr,o])).symm;rw [qr,sum_insert (by simp [g2.symm,g0.symm,ky.symm]),sum_insert (by simp [kz.symm,kx.symm]),sum_pair vr] at tl;have pa:#(W.filter (λa=>x0∈a))=0:=(by rw [ZV,ZU];intro a ha;exact vy ⟨a,(I ha).1⟩ (I ha).2);omega
 have tf:∀E:Finset (Fin 6×Fin n),E⊆M->#M - 1<=#E->∃S3:Finset (Fin 6×Fin n),S3⊆E/\3<=#S3/\(∀p1∈S3,∀p2∈S3,p1≠p2->p1.1≠p2.1/\p1.2≠p2.2):=λE hES hEc=>by
  by_cases h1:#L3=1
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk E 2 hES (λc=>(Q1 (QW _ hES)).trans (v9 h1 c))
  (λy=>(Q1 (QW _ hES)).trans (v5 h1 y))
 rw [Fin.sum_univ_two] at vb
 by_cases h0:3<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩;exact⟨N 1,vs 1,by omega,v7 1⟩}
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk E 4 hES (λc=>(Q1 (QW _ hES)).trans (vf c))
  (λy=>(Q1 (QW _ hES)).trans ((vi y).trans (by decide)))
 rw [Fin.sum_univ_four] at vb
 by_cases h0:3<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩
 by_cases k6:3<=#(N 1);exact⟨N 1,vs 1,k6,v7 1⟩
 by_cases h8:3<=#(N 2);exact⟨N 2,vs 2,h8,v7 2⟩
 exact⟨N 3,vs 3,by omega,v7 3⟩}
 by_cases pw:P=∅
 {
 obtain⟨S3,gi,pu,gg⟩:=tf M ZR (by omega);let T:=S3.image (λp=>(p.1,x0,p.2));refine v6 T ?_ ?_ ?_ (λy hy=>(Ql y (k0▸hy)).elim)
 {intro t ht;obtain⟨p,hp,rfl⟩:=Q2 ht;have ve:=gi hp;exact⟨kb p.2 (Qs (I ve).1).2,λA hA=>⟨vy A,(I ve).2 A hA⟩⟩};{intro t1 h1 t2 h2 V;obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have hm:=gg p1 hg p2 hf (λh=>V (by rw [h]));exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}
 {
 intro x Y;by_cases hx:x=x0
 {subst hx;have kf:T.filter (·.2.1=x)=T:=(by ext t;simp only [T,Qp,Z4,W4];rintro⟨p,_,rfl⟩;rfl);have hc:#T=#S3:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;rw [kf,hc];omega}
 {have m:#(G.filter (·.1=x))<=3:=(by by_contra h4;exact Ql x (pw▸J ⟨Qf ⟨hx,Y⟩,by omega⟩));omega}}}
 {
 obtain⟨x2,hu⟩:=Zh pw;have g1:=Q5 (I hu).1;have h9:x2≠x0:=(O (I hu).1).1;have p8:x2∉v2:=λh=>h9 (Qx (hk▸h));obtain⟨ex,q0,_,ua,r9,q9⟩:=vq x2 g1 p8 (I hu).2;obtain⟨p0,qf⟩:=Qb (by omega:0<#(M.filter (λcy=>cy.1≠g ex/\cy.2∉ex.1)));have sa:=(I qf).1;have rd:=(I qf).2.1;have rc:=(I qf).2.2;have re:=(Qs (I sa).1).2;have p9:∀A:W,g A=p0.1->x2∉A.1:=λA vw hxA=>by
  have hm:A.1∈W.filter (λa=>x2∈a):=J ⟨A.2,hxA⟩;rw [q0,Q] at hm;exact rd (vw.symm.trans (Q7 g (Q4 hm)))
 obtain⟨S3,gi,pu,gg⟩:=tf (M.erase p0) (Z7 _ _) (by rw [Q9 sa]);have h7:P={x2}:=(QC (Z9 hu) (by rw [Zd];omega)).symm;let T:=insert (p0.1,x2,p0.2) (S3.image (λp=>(p.1,x0,p.2)));refine v6 T ?_ ?_ ?_ (λy hy=>(Ql y (k0▸hy)).elim)
 {
 intro t ht;rw [Q0] at ht;rcases ht with rfl|ht
 {exact⟨r9 p0.2 re rc,λA hA=>⟨p9 A hA,(I sa).2 A hA⟩⟩}
 {obtain⟨p,hp,rfl⟩:=Q2 ht;have ve:=Q5 (gi hp);exact⟨kb p.2 (Qs (I ve).1).2,λA hA=>⟨vy A,(I ve).2 A hA⟩⟩}}
 {
 intro t1 h1 t2 h2 V;rw [Q0] at h1 h2;rcases h1 with rfl|h1<;>rcases h2 with rfl|h2
 {exact(V rfl).elim};{obtain⟨p,hp,rfl⟩:=Q2 h2;have kd:p≠p0:=(O (gi hp)).1;exact⟨λhc=>⟨h9,λhy=>kd (Qo hc.symm hy.symm)⟩,λ_ hp'=>h9 (Qa hp').1⟩};{obtain⟨p,hp,rfl⟩:=Q2 h1;have kd:p≠p0:=(O (gi hp)).1;exact⟨λhc=>⟨h9.symm,λhy=>kd (Qo hc hy)⟩,λ_ hp'=>h9.symm (Qa hp').1⟩}
 {obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have hm:=gg p1 hg p2 hf (λh=>V (by rw [h]));exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}}
 {
 intro x Y;by_cases hx:x=x0
 {subst hx;have v0:S3.image (λp=>(p.1,x,p.2))⊆T.filter (·.2.1=x):=λt ht=>J ⟨QG ht,by obtain⟨p,_,rfl⟩:=Q2 ht;rfl⟩;have hc:#(S3.image (λp=>(p.1,x,p.2)))=#S3:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;have:=Q1 v0;omega}
 {
 by_cases pr:x=x2;{subst pr;have h1:(p0.1,x,p0.2)∈T.filter (·.2.1=x):=J ⟨Qz _ _,rfl⟩;have:=Qy ⟨_,h1⟩;omega}
 {
 have m:#(G.filter (·.1=x))<=3:=by
  by_contra h4;have hm:x∈P:=J ⟨Qf ⟨hx,Y⟩,by omega⟩;rw [h7,Q] at hm;exact pr hm
 omega}}}}}
 {
 push Not at sg;have hv:∀x∈b.erase x0,#(W.filter (λa=>x∈a))=2:=λx hx=>by
  have te:∀z∈b.erase x0,#(W.filter (λa=>z∈a))<=2:=λz hz=>by
   have:=he z (Q5 hz);have:=sg z hz;omega
  have pa:#(W.filter (λa=>x0∈a))=0:=(by rw [ZV,ZU];intro a ha;exact vy ⟨a,(I ha).1⟩ (I ha).2);have hadd1:=Zt b (λz=>#(W.filter (λa=>z∈a))) k4;have hadd2:=Zt (b.erase x0) (λz=>#(W.filter (λa=>z∈a))) hx;have qd:∑z∈(b.erase x0).erase x,#(W.filter (λa=>z∈a))<=4:=by
   calc _<=∑_z∈(b.erase x0).erase x,2:=QB λz hz=>te z (Q5 hz)
     _=2*#((b.erase x0).erase x):=by rw [Qi,Qj,Qn]
     _=4:=by rw [Q9 hx,Q9 k4,o]
  have:=te x hx;omega
 have gk:#v8<=2:=(by obtain⟨x1,ka⟩:=Qb (by rw [Q9 k4,o];decide:0<#(b.erase x0));exact ho x1 (Q5 ka) (by rw [hv x1 ka]));have gc:∃S3:Finset (Fin 6×Fin n),S3⊆M/\3<=#S3/\(∀p1∈S3,∀p2∈S3,p1≠p2->p1.1≠p2.1/\p1.2≠p2.2):=by
  by_cases h1:#L3=1
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk M 2 ZR (v9 h1) (v5 h1);rw [Fin.sum_univ_two,h5,h1] at vb
 by_cases h0:3<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩;exact⟨N 1,vs 1,by omega,v7 1⟩}
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk M 4 ZR vf (λy=>(vi y).trans (by decide));rw [Fin.sum_univ_four,h5] at vb
 by_cases h0:3<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩
 by_cases k6:3<=#(N 1);exact⟨N 1,vs 1,k6,v7 1⟩
 by_cases h8:3<=#(N 2);exact⟨N 2,vs 2,h8,v7 2⟩
 exact⟨N 3,vs 3,by omega,v7 3⟩}
 by_cases sv:v8=∅
 {
 obtain⟨S3,gi,pu,gg⟩:=gc;let T:=S3.image (λp=>(p.1,x0,p.2));refine v6 T ?_ ?_ ?_ (λy hy=>(Ql y (sv▸hy)).elim)
 {intro t ht;obtain⟨p,hp,rfl⟩:=Q2 ht;have ve:=gi hp;exact⟨kb p.2 (Qs (I ve).1).2,λA hA=>⟨vy A,(I ve).2 A hA⟩⟩};{intro t1 h1 t2 h2 V;obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have hm:=gg p1 hg p2 hf (λh=>V (by rw [h]));exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}
 {
 intro x Y;by_cases hx:x=x0
 {subst hx;have kf:T.filter (·.2.1=x)=T:=(by ext t;simp only [T,Qp,Z4,W4];rintro⟨p,_,rfl⟩;rfl);have hc:#T=#S3:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;rw [kf,hc];omega}
 {have:=v3 x Y (by rw [hv x (Qf ⟨hx,Y⟩)]);omega}}}
 {
 obtain⟨y1,k2⟩:=Zh sv;have kv:=(I k2).1;obtain⟨p1,g8⟩:=Qb (by have:=(v1 y1 kv).1;omega:0<#(M.filter (·.2=y1)));have s9:=(I g8).1;have s7:p1.2=y1:=(I g8).2;let c1:=p1.1;have vz:(c1,y1)∈M:=(by rw [<- s7];exact s9);let km:=M.filter (λp=>p.1≠c1/\p.2≠y1);have qw:6<=#km:=by
  let tw:=M.filter (·.1=c1)∪M.filter (·.2=y1);have v0:M\tw⊆km:=λp hp=>J ⟨(Q3 hp).1,λh=>(Q3 hp).2 (QU _ (J ⟨(Q3 hp).1,h⟩)),λh=>(Q3 hp).2 (Z3 _ (J ⟨(Q3 hp).1,h⟩))⟩;have tt:tw⊆M:=QY (Qc _ _) (Qc _ _);have px:1<=#(M.filter (·.1=c1)∩M.filter (·.2=y1)):=Qy ⟨(c1,y1),R ⟨J ⟨vz,rfl⟩,J ⟨vz,rfl⟩⟩⟩;have uc:#tw+#(M.filter (·.1=c1)∩M.filter (·.2=y1)) =
    #(M.filter (·.1=c1))+#(M.filter (·.2=y1)):=ZY _ _
  have rh:6<=#M - #tw:=by
   by_cases h1:#L3=1;{have:=v9 h1 c1;have:=v5 h1 y1;omega};{have:=vf c1;have:=(v1 y1 kv).2;omega}
  calc 6<=#M - #tw:=rh
    _=#(M\tw):=(Qh tt).symm
    _<=#km:=Q1 v0
 have pe:∃S2:Finset (Fin 6×Fin n),S2⊆km/\2<=#S2/\(∀q1∈S2,∀q2∈S2,q1≠q2->q1.1≠q2.1/\q1.2≠q2.2):=by
  by_cases h1:#L3=1
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk km 2 (Qc _ _)
  (λc=>(Q1 (QW _ (Qc _ _))).trans (v9 h1 c))
  (λy=>(Q1 (QW _ (Qc _ _))).trans (v5 h1 y))
 rw [Fin.sum_univ_two] at vb
 by_cases h0:2<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩;exact⟨N 1,vs 1,by omega,v7 1⟩}
  {
 obtain⟨N,vs,v7,_,vb⟩:=vk km 4 (Qc _ _)
  (λc=>(Q1 (QW _ (Qc _ _))).trans (vf c))
  (λy=>(Q1 (QW _ (Qc _ _))).trans ((vi y).trans (by decide)))
 rw [Fin.sum_univ_four] at vb
 by_cases h0:2<=#(N 0);exact⟨N 0,vs 0,h0,v7 0⟩
 by_cases k6:2<=#(N 1);exact⟨N 1,vs 1,k6,v7 1⟩
 by_cases h8:2<=#(N 2);exact⟨N 2,vs 2,h8,v7 2⟩
 exact⟨N 3,vs 3,by omega,v7 3⟩}
 obtain⟨S2,gj,hS2c,rn⟩:=pe;have s8:(c1,y1)∉S2:=λh=>(I (gj h)).2.1 rfl;let S3:=insert (c1,y1) S2;have gh:S3⊆M:=Zg vz (gj.trans (Qc _ _));have hS3_c:3<=#S3:=(by rw [QQ s8];omega);have sq:∀q1∈S3,∀q2∈S3,q1≠q2->q1.1≠q2.1/\q1.2≠q2.2:=λq1 h1 q2 h2 V=>by
  rw [Q0] at h1 h2;rcases h1 with rfl|h1<;>rcases h2 with rfl|h2
  {exact(V rfl).elim};{exact⟨(I (gj h2)).2.1.symm,(I (gj h2)).2.2.symm⟩};{exact⟨(I (gj h1)).2.1,(I (gj h1)).2.2⟩};{exact rn q1 h1 q2 h2 V}
 by_cases gz:∀y∈v8,y∈S3.image Qv
 {
 let T:=S3.image (λp=>(p.1,x0,p.2));refine v6 T ?_ ?_ ?_ ?_
 {intro t ht;obtain⟨p,hp,rfl⟩:=Q2 ht;have ve:=gh hp;exact⟨kb p.2 (Qs (I ve).1).2,λA hA=>⟨vy A,(I ve).2 A hA⟩⟩};{intro t1 h1 t2 h2 V;obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨p2,hf,rfl⟩:=Q2 h2;have hm:=sq p1 hg p2 hf (λh=>V (by rw [h]));exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}
 {
 intro x Y;by_cases hx:x=x0
 {subst hx;have kf:T.filter (·.2.1=x)=T:=(by ext t;simp only [T,Qp,Z4,W4];rintro⟨p,_,rfl⟩;rfl);have hc:#T=#S3:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;rw [kf,hc];omega}
 {have:=v3 x Y (by rw [hv x (Qf ⟨hx,Y⟩)]);omega}}
 {intro y hy;obtain⟨p,hp,rfl⟩:=Q2 (gz y hy);exact Qy ⟨(p.1,x0,p.2),J ⟨ZE _ hp,rfl⟩⟩}}
 {
 push Not at gz;obtain⟨y2,k1,k8⟩:=gz;have ku:=(I k1).1;have hs:y1≠y2:=λh=>k8 (h▸Qw ⟨(c1,y1),Qz _ _,rfl⟩);have ro:v8={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 hs];omega)).symm;obtain⟨p2,k5⟩:=Qb (by have:=(v1 y2 ku).1;omega:0<#(M.filter (·.2=y2)));have g7:=(I k5).1;have g6:p2.2=y2:=(I k5).2;let c2:=p2.1;have hj:(c2,y2)∈M:=(by rw [<- g6];exact g7);obtain⟨xa,t8,vx⟩:=vn (b.erase x0) (Z7 _ _) (by rw [Q9 k4,o]) c2 y2 hj;have k9:=Q5 t8;have k7:xa≠x0:=(O t8).1;let T:=insert (c2,xa,y2) (S3.image (λp=>(p.1,x0,p.2)));refine v6 T ?_ ?_ ?_ ?_
 {
 intro t ht;rw [Q0] at ht;rcases ht with rfl|ht
 {exact⟨v4 y2 k1 xa k9,λA hA=>⟨vx A hA,(I hj).2 A hA⟩⟩}
 {obtain⟨p,hp,rfl⟩:=Q2 ht;have ve:=gh hp;exact⟨kb p.2 (Qs (I ve).1).2,λA hA=>⟨vy A,(I ve).2 A hA⟩⟩}}
 {
 intro t1 h1 t2 h2 V;rw [Q0] at h1 h2;rcases h1 with rfl|h1<;>rcases h2 with rfl|h2
 {exact(V rfl).elim};{obtain⟨p,hp,rfl⟩:=Q2 h2;have gv:y2≠p.2:=λh=>k8 (h▸ZE Qv hp);exact⟨λ_=>⟨k7,gv⟩,λ_ hp'=>k7 (Qa hp').1⟩};{obtain⟨p,hp,rfl⟩:=Q2 h1;have gv:p.2≠y2:=λh=>k8 (h.symm▸ZE Qv hp);exact⟨λ_=>⟨k7.symm,gv⟩,λ_ hp'=>k7.symm (Qa hp').1⟩}
 {obtain⟨p1,hg,rfl⟩:=Q2 h1;obtain⟨ud,rb,rfl⟩:=Q2 h2;have hm:=sq p1 hg ud rb (λh=>V (by rw [h]));exact⟨λhc=>(hm.1 hc).elim,λ_ hp=>hm.2 (Qa hp).2⟩}}
 {
 intro x Y;by_cases hx:x=x0
 {subst hx;have v0:S3.image (λp=>(p.1,x,p.2))⊆T.filter (·.2.1=x):=λt ht=>J ⟨QG ht,by obtain⟨p,_,rfl⟩:=Q2 ht;rfl⟩;have hc:#(S3.image (λp=>(p.1,x,p.2)))=#S3:=QJ _ λp1 p2 h=>Qo (Qa h).1 (Qa (Qa h).2).2;have:=Q1 v0;omega}
 {have:=v3 x Y (by rw [hv x (Qf ⟨hx,Y⟩)]);omega}}
 {
 intro y hy;rw [ro,Q0,Q] at hy;rcases hy with rfl|rfl
 {exact Qy ⟨(c1,x0,y),J ⟨QG (Qw ⟨(c1,y),Qz _ _,rfl⟩),rfl⟩⟩}
 {exact Qy ⟨(c2,xa,y),J ⟨Qz _ _,rfl⟩⟩}}}}}}
 have qy:#v2=0:=(by omega);have hh:∀x∈b,x∉v2:=λx _ h=>Ql x ((ZC qy)▸h);let P:=b.filter (λx=>4<=#(G.filter (·.1=x)));have kl:∀(X:Finset (Fin n)) (vl:Finset (Fin 6×Fin n)),X⊆P->#X+#vl<=3->∃f:X->Fin 6×Fin n,QP f/\(∀x:X,f x∈M/\f x∉vl/\(x.1,(f x).2)∈G/\∀A:W,g A=(f x).1->x.1∉A.1):=by
  intro X
  induction X using Finset.induction_on with
  | empty=>intro vl _ _;exact⟨λx=>(Ql _ x.2).elim,λx=>(Ql _ x.2).elim,λx=>(Ql _ x.2).elim⟩
  | @insert x X' hxX ih=>
   intro vl sn sl;have vm:x∈P:=sn (Qz _ _);have Y:=(I vm).1;obtain⟨ex,k3,_,_,q6,q9⟩:=vq x Y (hh x Y) (I vm).2;have qv:#vl<=2:=(by rw [QQ hxX] at sl;omega)
   obtain⟨p,hp⟩:=Qb (by
    have hle:=Q1 (Qt (s₁:=M.filter (λcy=>cy.1≠g ex/\cy.2∉ex.1)) (s₂:=vl));have kc:=W8 (M.filter (λcy=>cy.1≠g ex/\cy.2∉ex.1)) vl
    omega:0<#((M.filter (λcy=>cy.1≠g ex/\cy.2∉ex.1))\vl))
   have qe:=(Q3 hp).1;have s5:=(Q3 hp).2;have ve:=(I qe).1;have uq:=(I qe).2.1;have uo:=(I qe).2.2;have q5:∀A:W,g A=p.1->x∉A.1:=λA vw hxA=>by
    have hm:A.1∈W.filter (λa=>x∈a):=J ⟨A.2,hxA⟩;rw [k3,Q] at hm;exact uq (vw.symm.trans (Q7 g (Q4 hm)))
   obtain⟨f',se,kr⟩:=ih (insert p vl) (ZP x X' |>.trans sn) (by
    rw [QQ s5];rw [QQ hxX] at sl;omega)
   refine⟨λz=>if h:z.1=x then p else f' ⟨z.1,(QM z.2).resolve_left h⟩,?_,?_⟩
   {
 intro z1 z2 vd;dsimp only at vd
 by_cases h1:z1.1=x<;>by_cases h2:z2.1=x;{exact Q4 (h1.trans h2.symm)};{rw [Qk h1,QD h2] at vd;exact((kr ⟨z2.1,(QM z2.2).resolve_left h2⟩).2.1 (vd▸Qz _ _)).elim};{rw [QD h1,Qk h2] at vd;exact((kr ⟨z1.1,(QM z1.2).resolve_left h1⟩).2.1 (vd.symm▸Qz _ _)).elim}
 {rw [QD h1,QD h2] at vd;exact Q4 (Q7 (Subtype.val:X'->Fin n) (se vd))}}
   {
 intro z;dsimp only;by_cases h1:z.1=x
 {rw [Qk h1,h1];exact⟨ve,s5,q6 p.2 (Qs (I ve).1).2 uo,q5⟩}
 {rw [QD h1];have hn:=kr ⟨z.1,(QM z.2).resolve_left h1⟩;exact⟨hn.1,λh=>hn.2.1 (QG h),hn.2.2.1,hn.2.2.2⟩}}
 by_cases sv:v8=∅
 {
 have rq:#P<=3:=by
  by_contra h4;have kj:P=b:=QC (Qc _ _) (by rw [o];omega);have un:∑x∈b,#(W.filter (λa=>x∈a))<=4:=by
   calc _<=∑_x∈b,1:=QB λx Y=>by
         have vm:x∈P:=kj.symm▸Y;by_contra h2;have:=v3 x Y (by omega);have:=(I vm).2;omega
     _=4:=by rw [Qi,Qj,o]
  omega
 obtain⟨f,kq,kg⟩:=kl P ∅ ZR (by simp;omega);let T:=P.attach.image λx=>((f x).1,x.1,(f x).2);refine v6 T ?_ ?_ ?_ (λy hy=>(Ql y (sv▸hy)).elim)
 {intro t ht;obtain⟨x,_,rfl⟩:=Q2 ht;have hn:=kg x;exact⟨hn.2.2.1,λA hA=>⟨hn.2.2.2 A hA,(I hn.1).2 A hA⟩⟩};{intro t1 h1 t2 h2 V;obtain⟨x1,_,rfl⟩:=Q2 h1;obtain⟨x2,_,rfl⟩:=Q2 h2;have kw:x1≠x2:=λh=>V (by rw [h]);have hi:x1.1≠x2.1:=λh=>kw (Q4 h);have sc:f x1≠f x2:=λh=>kw (kq h);exact⟨λhc=>⟨hi,λhy=>sc (Qo hc hy)⟩,λ_ hp=>hi (Qa hp).1⟩}
 {
 intro x Y;by_cases vm:x∈P
 {have h1:((f ⟨x,vm⟩).1,x,(f ⟨x,vm⟩).2)∈T.filter (·.2.1=x):=J ⟨Qw ⟨⟨x,vm⟩,QH _ _,rfl⟩,rfl⟩;have ps:=Qy ⟨_,h1⟩;have h4:=(vq x Y (hh x Y) (I vm).2).choose_spec.2.2.1;omega}
 {have m:#(G.filter (·.1=x))<=3:=(by by_contra h4;exact vm (J ⟨Y,by omega⟩));omega}}}
 {
 obtain⟨y1,k2⟩:=Zh sv;have kv:=(I k2).1;have td:∀x∈b,#(W.filter (λa=>x∈a))<=2:=λx Y=>by
  have m:=he x Y;by_contra h3;exact vp x Y (by omega) y1 kv (v4 y1 k2 x Y)
 have rr:#P<=2:=by
  have kc:=Zv (Qc (λx=>4<=#(G.filter (·.1=x))) b) (f:=λx=>#(W.filter (λa=>x∈a)));have h1:∑x∈P,#(W.filter (λa=>x∈a))<=#P:=by
   calc _<=∑_x∈P,1:=QB λx hx=>by
         by_contra h2;have:=v3 x (I hx).1 (by omega);have:=(I hx).2;omega
     _=#P:=by simp
  have h2:∑x∈b\P,#(W.filter (λa=>x∈a))<=2*#(b\P):=by
   calc _<=∑_x∈b\P,2:=QB λx hx=>td x (Q3 hx).1
     _=2*_:=by rw [Qi,Qj,Qn]
  have rp:#P<=4:=(Q1 (Qc _ _)).trans (Z5 o);have ql:#(b\P)=4 - #P:=(by rw [Qh (Qc _ _)];change #b - #P=4 - #P;omega);change ∑x∈b\P,_+∑x∈P,_=_ at kc;omega
 have gk:#v8<=2:=by
  have gd:∃x∈b,2<=#(W.filter (λa=>x∈a)):=by
   by_contra g9;push Not at g9;have h4:∑x∈b,#(W.filter (λa=>x∈a))<=4:=by
    calc _<=∑_x∈b,1:=QB λx Y=>by have:=g9 x Y;omega
      _=4:=by rw [Qi,Qj,o]
   omega
  obtain⟨x,Y,uj⟩:=gd;exact ho x Y uj
 obtain⟨p1,g8⟩:=Qb (by have:=(v1 y1 kv).1;omega:0<#(M.filter (·.2=y1)));have s9:=(I g8).1;have s7:p1.2=y1:=(I g8).2;let c1:=p1.1;have vz:(c1,y1)∈M:=(by rw [<- s7];exact s9);have va:∀(TY:Finset (Fin 6×Fin n×Fin n)) (vc:Finset (Fin n)),vc⊆P->#vc+#TY<=3->(∀x∈P,x∉vc->1<=#(TY.filter (·.2.1=x)))->(∀x∈vc,∀t∈TY,t.2.1≠x)->(∀t∈TY,t.2∈G/\∀A:W,g A=t.1->t.2.1∉A.1/\t.2.2∉A.1)->(∀t1∈TY,∀t2∈TY,t1≠t2->(t1.1=t2.1->t1.2.1≠t2.2.1/\t1.2.2≠t2.2.2)/\(t1.1≠t2.1->t1.2≠t2.2))->(∀y∈v8,1<=#(TY.filter (·.2.2=y)))->∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
  intro TY vc pm hXr_c pk ge pn ts qs;let vl:=TY.image (λt=>(t.1,t.2.2));have hF_le:#vl<=#TY:=Zy;obtain⟨f,kq,kg⟩:=kl vc vl pm (by omega);let TX:=vc.attach.image λx=>((f x).1,x.1,(f x).2);refine v6 (TY∪TX) ?_ ?_ ?_ ?_
  {
 intro t ht;rw [QT] at ht;rcases ht with ht|ht
 {exact pn t ht}
 {obtain⟨x,_,rfl⟩:=Q2 ht;have hn:=kg x;exact⟨hn.2.2.1,λA hA=>⟨hn.2.2.2 A hA,(I hn.1).2 A hA⟩⟩}}
  {
 intro t1 h1 t2 h2 V;rw [QT] at h1 h2;rcases h1 with h1|h1<;>rcases h2 with h2|h2
 {exact ts t1 h1 t2 h2 V};{obtain⟨x,_,rfl⟩:=Q2 h2;have hn:=kg x;have ke:t1.2.1≠x.1:=ge x.1 x.2 t1 h1;exact⟨λhc=>⟨ke,λhy=>hn.2.1 (Qw ⟨t1,h1,Qo hc hy⟩)⟩,λ_ hp=>ke (Qa hp).1⟩};{obtain⟨x,_,rfl⟩:=Q2 h1;have hn:=kg x;have ke:x.1≠t2.2.1:=(ge x.1 x.2 t2 h2).symm;exact⟨λhc=>⟨ke,λhy=>hn.2.1 (Qw ⟨t2,h2,Qo hc.symm hy.symm⟩)⟩,λ_ hp=>ke (Qa hp).1⟩}
 {obtain⟨x1,_,rfl⟩:=Q2 h1;obtain⟨x2,_,rfl⟩:=Q2 h2;have kw:x1≠x2:=λh=>V (by rw [h]);have hi:x1.1≠x2.1:=λh=>kw (Q4 h);have sc:f x1≠f x2:=λh=>kw (kq h);exact⟨λhc=>⟨hi,λhy=>sc (Qo hc hy)⟩,λ_ hp=>hi (Qa hp).1⟩}}
  {
 intro x Y;by_cases vm:x∈P
 {
 have h4:=(vq x Y (hh x Y) (I vm).2).choose_spec.2.2.1
 by_cases p7:x∈vc;{have h1:((f ⟨x,p7⟩).1,x,(f ⟨x,p7⟩).2)∈(TY∪TX).filter (·.2.1=x):=J ⟨Z3 _ (Qw ⟨⟨x,p7⟩,QH _ _,rfl⟩),rfl⟩;have:=Qy ⟨_,h1⟩;omega}
 {have v0:TY.filter (·.2.1=x)⊆(TY∪TX).filter (·.2.1=x):=QW _ Ze;have:=Q1 v0;have:=pk x vm p7;omega}}
 {have m:#(G.filter (·.1=x))<=3:=(by by_contra h4;exact vm (J ⟨Y,by omega⟩));omega}}
  {intro y hy;have v0:TY.filter (·.2.2=y)⊆(TY∪TX).filter (·.2.2=y):=QW _ Ze;exact(qs y hy).trans (Q1 v0)}
 by_cases rt:#P=2
 {
 obtain⟨x1,x2,tc,h7⟩:=QX rt;have tb:x1∈P:=h7▸Qz x1 {x2};have hu:x2∈P:=h7▸QG (Qe x2);have s1:=(I tb).1;have g1:=(I hu).1;obtain⟨e1,ko,_,_,_,_⟩:=vq x1 s1 (hh x1 s1) (I tb).2;obtain⟨e2,kn,_,_,_,_⟩:=vq x2 g1 (hh x2 g1) (I hu).2;have sm:g e1≠g e2:=by
  intro th;have tm:∑x∈b,#(W.filter (λa=>x∈a))=6:=by
   have kc:=Zv (Qc (λx=>4<=#(G.filter (·.1=x))) b) (f:=λx=>#(W.filter (λa=>x∈a)));have h1:∑x∈P,#(W.filter (λa=>x∈a))=2:=(by rw [h7,sum_pair tc,ko,kn,Zd,Zd]);have h2:∑x∈b\P,#(W.filter (λa=>x∈a))<=4:=by
    calc _<=∑_x∈b\P,2:=QB λx hx=>td x (Q3 hx).1
      _=2*#(b\P):=by rw [Qi,Qj,Qn]
      _=4:=by rw [Qh (Qc _ _)];change 2*(#b - #P)=4;omega
   change ∑x∈b\P,_+∑x∈P,_=_ at kc;omega
  let hl:=W.filter (λa=>¬Disjoint a b);have u1:#hl<=6:=by
   have v0:hl⊆b.biUnion (λx=>W.filter (λa=>x∈a)):=λa ha=>by
    obtain⟨x,hx⟩:=Zr (I ha).2;exact Z1 ⟨x,(K hx).2,J ⟨(I ha).1,(K hx).1⟩⟩
   exact(Q1 v0).trans (Zz.trans (Z5 tm))
  have ta:x1∈e1.1:=(I (by rw [ko];exact Qe e1.1:e1.1∈W.filter (λa=>x1∈a))).2;have t9:x2∈e2.1:=(I (by rw [kn];exact Qe e2.1:e2.1∈W.filter (λa=>x2∈a))).2;have pi:e1.1∈hl:=J ⟨e1.2,ZT.mpr ⟨x1,R ⟨ta,s1⟩⟩⟩;have ph:e2.1∈hl:=J ⟨e2.2,ZT.mpr ⟨x2,R ⟨t9,g1⟩⟩⟩;have sh:e1.1≠e2.1:=λh=>by
   have uk:x1∈e2.1:=h▸ta;have ui:x2∈e2.1:=t9;have v0:({x1,x2}:Finset (Fin n))⊆e2.1∩b:=λz hz=>by
    simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>exact R ⟨by assumption,by assumption⟩
   have gb:=l e2.1 (O (I e2.2).1).2 b F (O (I e2.2).1).1;have h8:2<=#(e2.1∩b):=(Q6 tc).symm▸Q1 v0;omega
  have hq:(univ:Finset (Fin 6))⊆(hl.erase e2.1).attach.image (λa=>g ⟨a.1,(I (Q5 a.2)).1⟩):=λc _=>by
   obtain⟨A,vw,hAb⟩:=k c
   by_cases py:A.1=e2.1;{refine Qw ⟨⟨e1.1,Qf ⟨sh,pi⟩⟩,QH _ _,?_⟩;exact th.trans ((Q7 g (Q4 py.symm)).trans vw)};{exact Qw ⟨⟨A.1,Qf ⟨py,J ⟨A.2,hAb⟩⟩⟩,QH _ _,vw⟩}
  have hc:=Q1 hq;rw [QO,QZ] at hc;have rg:#((hl.erase e2.1).attach.image (λa=>g ⟨a.1,(I (Q5 a.2)).1⟩))<=5:=Zy.trans (by rw [Zm,Q9 ph];omega);omega
 obtain⟨xa,r8,vx,xb,ty,vr,ss⟩ :
   ∃xa∈P,(∀A:W,g A=c1->xa∉A.1)/\∃xb∈P,xa≠xb/\P={xa,xb}:=by
  by_cases h:g e1≠c1;{refine⟨x1,tb,λA vw hxA=>?_,x2,hu,tc,h7⟩;have hm:A.1∈W.filter (λa=>x1∈a):=J ⟨A.2,hxA⟩;rw [ko,Q] at hm;exact h ((Q7 g (Q4 hm.symm)).trans vw)};{push Not at h;refine⟨x2,hu,λA vw hxA=>?_,x1,tb,tc.symm,by rw [h7,pair_comm]⟩;have hm:A.1∈W.filter (λa=>x2∈a):=J ⟨A.2,hxA⟩;rw [kn,Q] at hm;exact sm (h.trans ((Q7 g (Q4 hm.symm)).trans vw).symm)}
 have vt:xa∈b/\xb∈b:=⟨(I r8).1,(I ty).1⟩
 by_cases su:v8.erase y1=∅
 {
 refine va {(c1,xa,y1)} {xb} (Z9 ty) (by simp)
  (λx vm hnx=>by rw [ss,Q0,Q] at vm;rcases vm with rfl|rfl;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩;exact(hnx (Qe _)).elim)
  (λx hx t ht=>by rw [Qx hx,Qx ht];exact vr)
  (λt ht=>by rw [Qx ht];exact⟨v4 y1 k2 xa vt.1,λA hA=>⟨vx A hA,(I vz).2 A hA⟩⟩)
  (λt1 h1 t2 h2 V=>(V ((Qx h1).trans (Qx h2).symm)).elim)
  (λy hy=>by have gp:y=y1:=(by by_contra V;exact Ql y (su▸Qf ⟨V,hy⟩));subst gp;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩)}
 {
 obtain⟨y2,kt⟩:=Zh su;have k1:=Q5 kt;have ku:=(I k1).1;have hs:y1≠y2:=(O kt).1.symm;have t0:v8={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 hs];omega)).symm;obtain⟨p2,k5⟩:=Qb (by have:=(v1 y2 ku).1;omega:0<#(M.filter (·.2=y2)));have g7:=(I k5).1;have g6:p2.2=y2:=(I k5).2;let c2:=p2.1;have hj:(c2,y2)∈M:=(by rw [<- g6];exact g7);obtain⟨xc,t5,p3⟩:=vn (b.erase xa) (Z7 _ _) (by rw [Q9 vt.1,o]) c2 y2 hj;have q3:=Q5 t5;have t7:xa≠xc:=(O t5).1.symm;let vc:Finset (Fin n):=if xc=xb then ∅ else {xb};refine va {(c1,xa,y1),(c2,xc,y2)} vc
  (by dsimp only [vc];split_ifs;exact Zb _;exact Z9 ty)
  (by have te:#({(c1,xa,y1),(c2,xc,y2)}:Finset _)<=2:=card_le_two;dsimp only [vc];split_ifs<;>simp<;>omega)
  (λx vm hnx=>by
   rw [ss,Q0,Q] at vm;rcases vm with rfl|rfl
   {exact Qy ⟨(c1,x,y1),J ⟨Qz _ _,rfl⟩⟩}
   {
 dsimp only [vc] at hnx;split_ifs at hnx with vd
 {subst vd;exact Qy ⟨(c2,xc,y2),J ⟨QG (Qe _),rfl⟩⟩}
 {exact(hnx (Qe _)).elim}})
  (λx hx t ht=>by
   dsimp only [vc] at hx;split_ifs at hx with vd;exact(Ql _ hx).elim
   rw [Qx hx];simp only [Q0,Q] at ht;rcases ht with rfl|rfl;exact vr;exact vd)
  (λt ht=>by
   simp only [Q0,Q] at ht;rcases ht with rfl|rfl
   {exact⟨v4 y1 k2 xa vt.1,λA hA=>⟨vx A hA,(I vz).2 A hA⟩⟩}
   {exact⟨v4 y2 k1 xc q3,λA hA=>⟨p3 A hA,(I hj).2 A hA⟩⟩})
  (λt1 h1 t2 h2 V=>by
   simp only [Q0,Q] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
   {exact(V rfl).elim};{exact⟨λ_=>⟨t7,hs⟩,λ_ hp=>t7 (Qa hp).1⟩};{exact⟨λ_=>⟨t7.symm,hs.symm⟩,λ_ hp=>t7.symm (Qa hp).1⟩}
   {exact(V rfl).elim})
  (λy hy=>by
   rw [t0,Q0,Q] at hy;rcases hy with rfl|rfl
   {exact Qy ⟨(c1,xa,y),J ⟨Qz _ _,rfl⟩⟩}
   {exact Qy ⟨(c2,xc,y),J ⟨QG (Qe _),rfl⟩⟩})}}
 {
 have rs:#P<=1:=(by omega);obtain⟨xa,k9,vx⟩:=vn b ZR (by omega) c1 y1 vz
 by_cases su:v8.erase y1=∅
 {
 let vc:=P.erase xa;refine va {(c1,xa,y1)} vc (Z7 _ _) (by have:#vc<=#P:=Q1 (Z7 xa P);simp only [Zd];omega)
  (λx vm hnx=>by
   have k3:x=xa:=(by by_contra V;exact hnx (Qf ⟨V,vm⟩))
   subst k3;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩)
  (λx hx t ht=>by rw [Qx ht];exact(O hx).1.symm)
  (λt ht=>by rw [Qx ht];exact⟨v4 y1 k2 xa k9,λA hA=>⟨vx A hA,(I vz).2 A hA⟩⟩)
  (λt1 h1 t2 h2 V=>(V ((Qx h1).trans (Qx h2).symm)).elim)
  (λy hy=>by have gp:y=y1:=(by by_contra V;exact Ql y (su▸Qf ⟨V,hy⟩));subst gp;exact Qy ⟨_,J ⟨Qe _,rfl⟩⟩)}
 {
 obtain⟨y2,kt⟩:=Zh su;have k1:=Q5 kt;have ku:=(I k1).1;have hs:y1≠y2:=(O kt).1.symm;have t0:v8={y1,y2}:=(QC (λz hz=>by simp only [Q0,Q] at hz;rcases hz with rfl|rfl<;>assumption) (by rw [Q6 hs];omega)).symm;obtain⟨p2,k5⟩:=Qb (by have:=(v1 y2 ku).1;omega:0<#(M.filter (·.2=y2)));have g7:=(I k5).1;have g6:p2.2=y2:=(I k5).2;let c2:=p2.1;have hj:(c2,y2)∈M:=(by rw [<- g6];exact g7);obtain⟨xb,t6,p5⟩:=vn (b.erase xa) (Z7 _ _) (by rw [Q9 k9,o]) c2 y2 hj;have q4:=Q5 t6;have vr:xa≠xb:=(O t6).1.symm;let vc:=(P.erase xa).erase xb;refine va {(c1,xa,y1),(c2,xb,y2)} vc ((Z7 _ _).trans (Z7 _ _))
  (by have gb:#vc<=#P:=Q1 ((Z7 xb (P.erase xa)).trans (Z7 xa P));have te:#({(c1,xa,y1),(c2,xb,y2)}:Finset _)<=2:=card_le_two;omega)
  (λx vm hnx=>by
   by_cases h1:x=xa;{subst h1;exact Qy ⟨(c1,x,y1),J ⟨Qz _ _,rfl⟩⟩}
   {
 have h2:x=xb:=(by by_contra V;exact hnx (Qf ⟨V,Qf ⟨h1,vm⟩⟩))
 subst h2;exact Qy ⟨(c2,x,y2),J ⟨QG (Qe _),rfl⟩⟩})
  (λx hx t ht=>by
   simp only [Q0,Q] at ht;rcases ht with rfl|rfl
   {exact(O (Q5 hx)).1.symm}
   {exact(O hx).1.symm})
  (λt ht=>by
   simp only [Q0,Q] at ht;rcases ht with rfl|rfl
   {exact⟨v4 y1 k2 xa k9,λA hA=>⟨vx A hA,(I vz).2 A hA⟩⟩}
   {exact⟨v4 y2 k1 xb q4,λA hA=>⟨p5 A hA,(I hj).2 A hA⟩⟩})
  (λt1 h1 t2 h2 V=>by
   simp only [Q0,Q] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
   {exact(V rfl).elim};{exact⟨λ_=>⟨vr,hs⟩,λ_ hp=>vr (Qa hp).1⟩};{exact⟨λ_=>⟨vr.symm,hs.symm⟩,λ_ hp=>vr.symm (Qa hp).1⟩}
   {exact(V rfl).elim})
  (λy hy=>by
   rw [t0,Q0,Q] at hy;rcases hy with rfl|rfl
   {exact Qy ⟨(c1,xa,y),J ⟨Qz _ _,rfl⟩⟩}
   {exact Qy ⟨(c2,xb,y),J ⟨QG (Qe _),rfl⟩⟩})}}}
lemma Jw {n:ℕ} (L:Finset (Finset (Fin n))) (b:Finset (Fin n)) (m:b∈L) (l:∀a∈L,2<=#a) (f:∀a∈L,∀c∈L,a≠c->#(a∩c)<=1) (g:∀i j:Fin n,i≠j->∃e∈L,i∈e/\j∈e) (q:∀a∈L,#a<=4) (k:#(univ\b)=6) (o:#b=4) : ∃c:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 let U:=univ\b;change #U=6 at k;let s:=(L.erase b).filter (λa=>2<=#(a∩U));let S:=b.filter (λx=>∀a∈s,x∉a);have hh:#b+#U=n:=(by have:=Zw (QS b);rw [QO,QZ] at this;dsimp only [U];omega);have v1:n=10:=(by omega);have vo:∀a∈s,#(a∩U)<=4:=λa ha=>(Q1 Zu).trans (q a (O (I ha).1).2)
 by_cases va:∃r∈s,#(r∩U)=4
 {
 obtain⟨r,Y,H⟩:=va;have vi:Disjoint r b:=(by have hg:=q r (O (I Y).1).2;have v4:r∩U=r:=QC Zu (by omega);rw [<- v4];exact W7.mono_left Qt);obtain⟨vl,v8⟩:=CL.J9 L b m f g k r Y H;have D:∀a∈s.erase r,#(a∩U)<=3:=λa ha=>by
  have P:=f a (O (I (Q5 ha)).1).2 r (O (I Y).1).2 (O ha).1;have Z:a∩U⊆(a∩r)∪(U\(r∩U)):=λz T=>by
   by_cases vm:z∈r;{exact QU _ (R ⟨(K T).1,vm⟩)};{exact Z3 _ (Qg ⟨(K T).2,λh=>vm (K h).1⟩)}
  have hc:=(Q1 Z).trans (Zk _ _);rw [Qh Qt,k,H] at hc;omega
 have v0:=PM.Wn L b m f g;change ∑a∈s,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at v0;have vq:=Zt s (λa=>#(a∩U)*(#(a∩U) - 1)) Y;rw [k] at v0;rw [H] at vq;have t:∑a∈s.erase r,#(a∩U)*(#(a∩U) - 1)=18:=(by omega);have vc:∑a∈s\{r},#(a∩U)<=18:=by
  have v4:s\{r}=s.erase r:=(by ext x;simp [sdiff_singleton_eq_erase]);rw [v4]
  calc ∑a∈s.erase r,#(a∩U)<=∑a∈s.erase r,#(a∩U)*(#(a∩U) - 1):=QB λa ha=>by
        have M:=(I (Q5 ha)).2;have:1<=#(a∩U) - 1:=by omega
        exact(mul_one _).symm.le.trans (Nat.mul_le_mul_left _ this)
    _=18:=t
 have v9:#((s.erase r).filter (λa=>#(a∩U)=3))<=1:=by
  by_contra M;have hf:2<=#((s.erase r).filter (λa=>#(a∩U)=3)):=(by omega);obtain⟨a1,P⟩:=Qb (by omega:0<#((s.erase r).filter (λa=>#(a∩U)=3)));obtain⟨a2,vu⟩:=Qb (by rw [Q9 P];omega:0<#(((s.erase r).filter (λa=>#(a∩U)=3)).erase a1));have vv:=Q5 vu;have h5:a1≠a2:=(O vu).1.symm;have vy:#(U\(r∩U))=2:=(by rw [Qh Qt,k,H]);have v:∀a∈(s.erase r).filter (λa=>#(a∩U)=3),U\(r∩U)⊆a:=λa ha=>by
   have h8:=f a (O (I (Q5 (I ha).1)).1).2 r (O (I Y).1).2 (O (I ha).1).1;have Z:(a∩U)\(a∩r)⊆U\(r∩U):=λz T=>Qg ⟨(K (Q3 T).1).2,λh=>(Q3 T).2 (R ⟨(K (Q3 T).1).1,(K h).1⟩)⟩;have ve:#((a∩U)∩(a∩r))<=1:=(Q1 Qt).trans h8
   have v3:(a∩U)\(a∩r)=U\(r∩U):=QC Z (by
    have vn:=W8 (a∩U) (a∩r)
    rw [(I ha).2] at vn;omega)
   intro z T;exact(K (Q3 (v3.symm▸T)).1).1
  have v6:U\(r∩U)⊆a1∩a2:=λz T=>R ⟨v a1 P T,v a2 vv T⟩;have vx:=f a1 (O (I (Q5 (I P).1)).1).2
   a2 (O (I (Q5 (I vv).1)).1).2 h5
  have:=Q1 v6;omega
 have E:5<=#(s\{r}):=by
  have v4:s\{r}=s.erase r:=(by ext x;simp [sdiff_singleton_eq_erase]);rw [v4];let R3:=(s.erase r).filter (λa=>#(a∩U)=3);let R2:=(s.erase r).filter (λa=>#(a∩U)=2);have hp:s.erase r=R3∪R2:=by
   ext a;simp only [R3,R2,QT,Qp];refine⟨λha=>?_,λh=>by rcases h with ⟨ha,_⟩|⟨ha,_⟩<;>exact ha⟩;have M:=(I (Q5 ha)).2;have h3:=D a ha
   by_cases h:#(a∩U)=3;exact Or.inl ⟨ha,h⟩;exact Or.inr ⟨ha,by omega⟩
  have hd:Disjoint R3 R2:=QA λa P M=>by have:=(I P).2;have:=(I M).2;omega
  rw [hp,Zn hd] at t;have s3:∑a∈R3,#(a∩U)*(#(a∩U) - 1)=6*#R3:=by
   calc _=∑_a∈R3,6:=Qu rfl λa ha=>by rw [(I ha).2]
     _=6*#R3:=by rw [Qi,Qj,Qn]
  have s2:∑a∈R2,#(a∩U)*(#(a∩U) - 1)=2*#R2:=by
   calc _=∑_a∈R2,2:=Qu rfl λa ha=>by rw [(I ha).2]
     _=2*#R2:=by rw [Qi,Qj,Qn]
  have hc:#(s.erase r)=#R3+#R2:=(by rw [hp,QN hd]);rw [s3,s2] at t;change #R3<=1 at v9;omega
 let v5:↑(s\{r})->Fin 5:=λA=>vl ⟨A.1,Qf ⟨λh=>(Q3 A.2).2 (W1 h),(Q3 A.2).1⟩⟩;have vg:∀A B:↑(s\{r}),A≠B->(A.1∩B.1).Nonempty->v5 A≠v5 B:=λA B v7 hmeet=>v8 _ _ (λh=>v7 (Q4 (by injection h))) hmeet;obtain⟨c5,vp,vb⟩:=Jg (s\{r}) E v5 vg;refine PM.Wv L b m l f g {r} (Z9 Y)
  (λa ha=>(Qx ha)▸vi) (λa1 P a2 M v7=>(v7 ((Qx P).trans (Qx M).symm)).elim)
  c5 vp (by omega) (by change 2<=#U;omega) vb ?_
 dsimp only;have vf:=PM.Wt L b {r} c5 vp;dsimp only at vf;let Sl:=((univ:Finset (Fin 5))×ˢU).filter (λcy=>∀A:↑(s\{r}),c5 A=cy.1->cy.2∉A.1);have vz:12<=#Sl:=(by change #Sl+∑a∈s\{r},#(a∩U)=5*#U at vf;rw [k] at vf;omega);have vt:#S<=4:=(Q1 (Qc _ _)).trans (Z5 o);refine⟨by change 2*#S<=#Sl;omega,λc=>?_,λy=>?_⟩
 {change #(Sl.filter (·.1=c))<=#Sl - #S;have v2:QR Qv (Sl.filter (·.1=c):Set (Fin 5×Fin n)):=λp1 P p2 M h=>Qo ((I P).2.trans (I M).2.symm) h;have h9:#(Sl.filter (·.1=c))<=6:=(by rw [<- QF v2];exact(Q1 λz T=>by obtain⟨p,hp,rfl⟩:=Q2 T;exact(Qs (I (I hp).1).1).2).trans (Z5 k));omega}
 {change #(Sl.filter (·.2=y))<=#Sl - #S;have v2:QR Qq (Sl.filter (·.2=y):Set (Fin 5×Fin n)):=λp1 P p2 M h=>Qo h ((I P).2.trans (I M).2.symm);have he:#(Sl.filter (·.2=y))<=5:=(by rw [<- QF v2];exact(Q1 (QS _)).trans (by decide));omega}}
 have u:∀a∈s,#(a∩U)<=3:=λa ha=>by have:=vo a ha;have:#(a∩U)≠4:=λh=>va ⟨a,ha,h⟩;omega
 let L3:=s.filter (λa=>#(a∩U)=3)
 by_cases vs:#L3=0
 {
 have vh:∀a∈s,#(a∩U)=2:=λa ha=>by
  have M:=(I ha).2;have h3:=u a ha;by_contra v7;exact Ql a ((ZC vs)▸J ⟨ha,by omega⟩)
 exact Jt L b m l f g k o v1 vh}
 have C:1<=#L3:=(by omega);have F:(∃G:s->Fin 6,(∀A B:s,A≠B->(A.1∩B.1).Nonempty->G A≠G B)/\(#L3=1->(∀d:Fin 6,4<=∑X∈s.attach.filter (λX=>G X=d),#(X.1∩U))/\(6<=∑X∈s.attach.filter (λX=>G X=0),#(X.1∩U))))\/(#s=7/\∀a1∈s,∀a2∈s,(a1∩a2).Nonempty):=by
  by_cases vw:#L3=1
  {
 left;obtain⟨A,vk⟩:=Qr vw;have vj:#s=13:=by
  let L2:=s.filter (λa=>#(a∩U)=2);have hp:s=L3∪L2:=by
   ext a;simp only [L3,L2,QT,Qp];refine⟨λha=>?_,λh=>by rcases h with ⟨ha,_⟩|⟨ha,_⟩<;>exact ha⟩;have M:=(I ha).2;have h3:=u a ha
   by_cases h:#(a∩U)=3;exact Or.inl ⟨ha,h⟩;exact Or.inr ⟨ha,by omega⟩
  have hd:Disjoint L3 L2:=QA λa P M=>by have:=(I P).2;have:=(I M).2;omega
  have v0:=PM.Wn L b m f g;change ∑a∈s,#(a∩U)*(#(a∩U) - 1)=#U*(#U - 1) at v0;rw [hp,Zn hd,k] at v0;have s3:∑a∈L3,#(a∩U)*(#(a∩U) - 1)=6*#L3:=by
   calc _=∑_a∈L3,6:=Qu rfl λa ha=>by rw [(I ha).2]
     _=6*#L3:=by rw [Qi,Qj,Qn]
  have s2:∑a∈L2,#(a∩U)*(#(a∩U) - 1)=2*#L2:=by
   calc _=∑_a∈L2,2:=Qu rfl λa ha=>by rw [(I ha).2]
     _=2*#L2:=by rw [Qi,Qj,Qn]
  rw [hp,QN hd];omega
 obtain⟨G,V,h4,h6⟩:=CL.Jd L b m f g k u A vk vj;exact⟨G,V,λ_=>⟨h4,h6⟩⟩}
  {
 rcases CL.Je L b m f g k with ⟨G,V⟩|⟨h7,_,vd⟩;{exact Or.inl ⟨G,V,λh=>(vw h).elim⟩}
 {exact Or.inr ⟨h7,vd⟩}}
 rcases F with ⟨G,V,N⟩|⟨vr,vd⟩
 {
 by_cases w:(∃c0:Fin 6,∀A:s,G A≠c0)\/(∃c0:Fin 6,(∃A:s,G A=c0)/\∀A:s,G A=c0->Disjoint A.1 b);{exact Ju L b m l f g k o v1 u C G V N w}
 {
 push Not at w;have W:∀c:Fin 6,∃A:s,G A=c/\¬Disjoint A.1 b:=λc=>by
  obtain⟨A0,h0⟩:=w.1 c;exact w.2 c ⟨A0,h0⟩
 exact Jv L b m l f g k o v1 u C G V N W}}
 {exact CL.Jf L b m l f g k (by omega) vr u vd}
end LN
namespace SN
open Finset
def Jx {n:ℕ} (F:Finset (Finset (Fin n))) (A:Finset (Fin n)):Prop:=
  A∈F\/(#A=2/\∀U∈F,#(A∩U)<=1)
theorem Jy {n cap:ℕ} {ι:Type*} (a:ι->Finset (Finset (Fin n))) (d:∃i,a i=∅) (l:∀(i:ι) (B:Finset (Fin n)),3<=#B->#B<=cap->(∀U∈a i,#(B∩U)<=1)->∃(j:ι) (e:Fin n≃Fin n),a j=(insert B (a i)).image (Finset.map e.toEmbedding)) (f:Finset (Finset (Fin n))) (c:∀B∈f,3<=#B) (k:∀B∈f,#B<=cap) (b:∀A∈f,∀B∈f,A≠B->#(A∩B)<=1) : ∃(i:ι) (e:Fin n≃Fin n),a i=f.image (Finset.map e.toEmbedding):=by
 classical
 induction f using Finset.induction_on with
 | empty=>obtain⟨i,r⟩:=d;exact⟨i,Equiv.refl _,by simpa using r⟩
 | @insert B f hBJ ih=>
  have m:f⊆insert B f:=ZP _ _;obtain⟨i,e,r⟩:=ih (λU hU=>c U (m hU)) (λU hU=>k U (m hU))
   (λU hU V s=>b U (m hU) V (m s))
  have o:3<=#(B.map e.toEmbedding):=(by simpa using c B (Qz ..));have q:#(B.map e.toEmbedding)<=cap:=(by simpa using k B (Qz ..));have p:∀U∈a i,#(B.map e.toEmbedding∩U)<=1:=λU hU=>by
   rw [r] at hU;obtain⟨V,s,rfl⟩:=Q2 hU;rw [<- map_inter,card_map];exact b B (Qz ..) V (m s) (λh=>hBJ (h▸s))
  obtain⟨j,g,t⟩:=l i (B.map e.toEmbedding) o q p;refine⟨j,e.trans g,?_⟩;rw [t,r,<- image_insert,image_image];simp only [Function.comp_def,map_map];rfl
theorem Jz {n cap:ℕ} {ι:Type*} (a:ι->Finset (Finset (Fin n))) (d:∃i,a i=∅) (g:∀(i:ι) (B:Finset (Fin n)),3<=#B->#B<=cap->(∀U∈a i,#(B∩U)<=1)->∃(j:ι) (e:Fin n≃Fin n),a j=(insert B (a i)).image (Finset.map e.toEmbedding)) (f:∀i,∃c:Finset (Fin n)->Fin n,∀A B,Jx (a i) A->Jx (a i) B->A≠B->(A∩B).Nonempty->c A≠c B) (H:Finset (Finset (Fin n))) (k:∀A∈H,2<=#A) (l:∀A∈H,#A<=cap) (b:∀A∈H,∀B∈H,A≠B->#(A∩B)<=1) : ∃c:H->Fin n,∀A B:H,A≠B->(A.1∩B.1).Nonempty->c A≠c B:=by
 classical
 let s:=H.filter (λA=>3<=#A);obtain⟨i,e,t⟩:=Jy a d g s
  (λB p=>(I p).2) (λB p=>l B (I p).1)
  (λA hA B p=>b A (I hA).1 B (I p).1)
 obtain⟨c,o⟩:=f i;have m (A:H):Jx (a i) (A.1.map e.toEmbedding):=by
  rw [t]
  by_cases h:3<=A.1.card;{exact Or.inl (ZE _ (J ⟨A.property,h⟩))};{refine Or.inr ⟨by rw [card_map];have:=k _ A.property;omega,λU hU=>?_⟩;obtain⟨B,p,rfl⟩:=Q2 hU;obtain⟨r,q⟩:=I p;rw [<- map_inter,card_map];exact b _ A.property B r (λhe=>h (he▸q))}
 exact⟨λA=>c (A.1.map e.toEmbedding),λA B hne hmeet=>o _ _ (m A) (m B) (λh=>hne (Q4 (map_injective _ h))) (by rw [<- map_inter];exact hmeet.map)⟩
def JA {n:ℕ} (A:Finset (Fin n)):ℕ:=A.fold (· ||| ·) 0 (λi=>2 ^ i.1)
def JB (n mask:ℕ):Finset (Fin n):=univ.filter (λi=>mask.testBit i.1)
def JC (mask:ℕ):ℕ:=mask.bitIndices.length
theorem JD {n:ℕ} (A:Finset (Fin n)) (j:ℕ) : (JA A).testBit j=true↔∃i∈A,i.1=j:=by
 induction A using Finset.induction_on with
 | empty=>simp [JA]
 | @insert a A ha ih=>
  rw [show JA (insert a A)=2 ^ a.1 ||| JA A from fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ZA,ih];simp
theorem JE {n:ℕ} (A:Finset (Fin n)) (i:Fin n) : (JA A).testBit i.1=true↔i∈A:=by
 rw [JD];exact⟨λ⟨j,hj,e⟩=>(Fin.ext e:j=i)▸hj,λhi=>⟨i,hi,rfl⟩⟩
theorem JF {n:ℕ} (A:Finset (Fin n)):JA A<2 ^ n:=by
 induction A using Finset.induction_on with
 | empty=>simp [JA]
 | @insert a A ha ih=>
  rw [show JA (insert a A)=2 ^ a.1 ||| JA A from fold_insert ha];exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih
theorem JG {n:ℕ} (A:Finset (Fin n)):JB n (JA A)=A:=by
 ext i;simp [JB,JE]
theorem JH {n:ℕ}:QP (@JA n):=λ_ _ eq=>by
  simpa only [JG] using Q7 (JB n) eq
theorem JI {n mask:ℕ} (a:mask<2 ^ n):JA (JB n mask)=mask:=by
 apply Nat.eq_of_testBit_eq;intro j;apply Bool.eq_iff_iff.mpr;rw [JD]
 by_cases b:j < n;{exact⟨λ⟨_,hi,e⟩=>e▸(I hi).2,λhb=>⟨⟨j,b⟩,J ⟨Qd _,hb⟩,rfl⟩⟩};{have h:=Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right (by decide) (by omega:n<=j)));rw [h];simp only [Bool.false_eq_true,iff_false,not_exists];rintro i ⟨_,he⟩;have:=i.isLt;omega}
theorem JJ {n:ℕ} (A B:Finset (Fin n)):JA (A∩B)=JA A &&& JA B:=by
 apply Nat.eq_of_testBit_eq;intro j;apply Bool.eq_iff_iff.mpr;rw [Nat.testBit_and,Bool.and_eq_true,JD,JD,JD];exact⟨λ⟨i,hi,e⟩=>⟨⟨i,(K hi).1,e⟩,⟨i,(K hi).2,e⟩⟩,λ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩=>⟨i,R ⟨hi,(Fin.ext (e.trans f.symm):i=k)▸hk⟩,e⟩⟩
theorem JK {n:ℕ} (A:Finset (Fin n)):JC (JA A)=#A:=by
 have a:(JA A).bitIndices.toFinset=A.image Fin.val:=(by ext j;simp only [ZL,Nat.mem_bitIndices,JD,Z4]);simpa only [JC,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,QJ _ Fin.val_injective] using Q7 Finset.card a
theorem JL {n:ℕ} (A B:Finset (Fin n)) : (JA A &&& JA B)≠0↔(A∩B).Nonempty:=by
 rw [<- JJ,ne_eq,show (0:ℕ)=JA (∅:Finset (Fin n)) from rfl,JH.eq_iff,nonempty_iff_ne_empty]
theorem JM {n:ℕ} (i j:Fin n) (a:i≠j):JA {i,j}=2 ^ i.1 ||| 2 ^ j.1:=by
 simp [JA,fold_insert,a]
theorem JN {n:ℕ} (A:Finset (Fin n)) : #A=2↔∃i j:Fin n,i < j/\JA A=2 ^ i.1 ||| 2 ^ j.1:=by
 constructor
 {
 intro h;obtain⟨i,j,b,rfl⟩:=QX h;rcases lt_or_gt_of_ne b with a|c
 {exact⟨i,j,a,JM i j b⟩}
 {exact⟨j,i,c,(JM i j b).trans (Nat.or_comm _ _)⟩}}
 {rintro⟨i,j,a,e⟩;rw [JH (e.trans (JM i j a.ne).symm),Q6 a.ne]}
def JO (n:ℕ) (pos:ℕ->ℕ) (mask:ℕ):ℕ:=
  (JB n mask).fold (· ||| ·) 0 (λi=>2 ^ pos i.1)
theorem JP {n:ℕ} (A:Finset (Fin n)) (e:Fin n≃Fin n) (a:ℕ->ℕ) (b:∀i:Fin n,a i.1=(e i).1) : JA (A.map e.toEmbedding)=JO n a (JA A):=by
 rw [JA,fold_map,JO,JG];exact fold_congr λi _=>by simp [b]
def JQ (n:ℕ) (pos:ℕ->ℕ) (m:ℕ):ℕ:=
  match n with
  | 0=>0
  | k+1=>let lower:=JQ k pos m;if m.testBit k then lower ||| (1 <<< pos k) else lower
theorem JR (n:ℕ) (a:ℕ->ℕ) (m j:ℕ) : (JQ n a m).testBit j=true↔∃i < n,m.testBit i=true/\a i=j:=by
 induction n with
 | zero=>simp [JQ]
 | succ k ih=>
  rw [JQ]
  by_cases h:m.testBit k=true;{simp only [QK h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,ZA,ih];exact⟨λh'=>h'.elim (λ⟨i,hi,h1,h2⟩=>⟨i,by omega,h1,h2⟩) (λhk=>⟨k,by omega,h,hk⟩),λ⟨i,hi,h1,h2⟩=>(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (λhi=>Or.inl ⟨i,hi,h1,h2⟩) (λhe=>Or.inr (he▸h2))⟩};{rw [QE h,ih];exact⟨λ⟨i,hi,h1,h2⟩=>⟨i,by omega,h1,h2⟩,λ⟨i,hi,h1,h2⟩=>⟨i,by have:i≠k:=λeq=>h (eq▸h1);omega,h1,h2⟩⟩}
theorem JS (n:ℕ) (c:ℕ->ℕ) (m:ℕ):JQ n c m=JO n c m:=by
 apply Nat.eq_of_testBit_eq;intro j;apply Bool.eq_iff_iff.mpr;have d (A:Finset (Fin n)) :
   (A.fold (λa b:ℕ=>a ||| b) 0 (λi:Fin n=>2 ^ c i.1)).testBit j=true↔
    ∃i∈A,c i.1=j:=by
  induction A using Finset.induction_on with
  | empty=>simp
  | @insert a A ha ih=>
   rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ZA,ih];simp
 rw [JR,JO,d];exact⟨λ⟨i,hi,h1,h2⟩=>⟨⟨i,hi⟩,J ⟨Qd _,h1⟩,h2⟩,λ⟨i,hi,h2⟩=>⟨i.1,i.isLt,(I hi).2,h2⟩⟩
def JT (m:ℕ):ℕ:=m &&& (m - 1)
def JU:ℕ->ℕ->ℕ
  | 0,m=>m
  | k+1,m=>JU k (JT m)
theorem JV (m:ℕ):JC (JT m)=JC m - 1:=by
 induction m using Nat.binaryRec with
 | zero=>simp [JC,JT]
 | bit b m ih=>
  cases b
  {
 by_cases h:m=0;{subst m;simp [JC,JT]}
 have a:Nat.bit false m - 1=Nat.bit true (m - 1):=(by change 2*m - 1=2*(m - 1)+1;omega);have c:JT (Nat.bit false m)=Nat.bit false (JT m):=(by simp only [JT,a,Nat.land_bit,Bool.false_and]);simpa only [c,JC,Nat.bitIndices_bit_false,List.length_map] using ih}
  {have a:Nat.bit true m - 1=Nat.bit false m:=(by change 2*m+1 - 1=2*m;omega);have c:JT (Nat.bit true m)=Nat.bit false m:=(by simp only [JT,a,Nat.land_bit,Bool.true_and,Nat.and_self]);rw [c];simp only [JC,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,List.length_map,Nat.add_sub_cancel]}
theorem JW (k m:ℕ):JC (JU k m)=JC m - k:=by
 induction k generalizing m with
 | zero=>simp [JU]
 | succ k ih=>rw [JU,ih,JV];omega
theorem JX (m:ℕ):JC m=0↔m=0:=by
 constructor;{intro h;have empty:m.bitIndices=[]:=List.length_eq_zero_iff.mp h;simpa only [empty,List.map_nil,List.sum_nil] using (Nat.sum_map_two_pow_bitIndices m).symm};{rintro rfl;simp [JC]}
theorem JY (m:ℕ):(JT m == 0)=decide (JC m<=1):=by
 apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,ZA,<- JX,JV];omega
theorem JZ (m:ℕ):(JT (JT m) != 0)=decide (3<=JC m):=by
 apply Bool.eq_iff_iff.mpr;rw [bne_iff_ne,ZA,ne_eq,<- JX,JV,JV];omega
theorem K0 (k m:ℕ):(JU k m == 0)=decide (JC m<=k):=by
 apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,ZA,<- JX,JW];omega
def uG:ℕ->ℕ->List ℕ->List (List ℕ)×ℕ
| 0,v,u=>(if u.isEmpty then [] else [u.reverse],v)
| k+1,v,u=>
 let t:=v&&&1023
 if t==0 then (if u.isEmpty then [] else [u.reverse],v>>>10) else
  let m:=t&&&511
  if t>=512 then let p:=uG k (v>>>10) [];((m::u).reverse::p.1,p.2) else uG k (v>>>10) (m::u)
def rG (r:ℕ):List (List ℕ):=(uG 37 r []).1
def rX (r:ℕ):ℕ:=(uG 37 r []).2
def rB (r:ℕ):List ℕ:=(rG r).flatten.filter (λm=>JT (JT m) != 0)
def uE (b:ℕ):ℕ->ℕ->List ℕ
| 0,_=>[]
| k+1,v=>(v&&&((1<<<b)-1))::uE b k (v>>>b)
theorem uEl (b k v:ℕ):(uE b k v).length=k:=by induction k generalizing v with|zero=>rfl|succ k h=>simp [uE,h]
def st (n r:ℕ):Finset (Finset (Fin n)):=(rB r).toFinset.image (JB n)
def bd (n r:ℕ):Bool:=(rB r).all (·<2^n)
def lG:ℕ->ℕ->List ℕ->List ℕ
| 0,_,_=>[]
| k+1,w,a=>let i:=w%(k+1);a.getD i 0::lG k (w/(k+1)) (a.eraseIdx i)
def lP (n w:ℕ):List ℕ:=lG n w (List.range n)
def lp (p:List ℕ) (i:ℕ):ℕ:=p.getD i 0
def pK (n:ℕ) (p:ℕ->ℕ):Bool:=(List.range n).all λi=>p i<n&&(List.range n).all (λj=>i==j||p i != p j)
def ft (s:List Nat) (b:Nat):Bool:=s.all (λu=>JC (b&&&u)<=1)
def cd (n c r:ℕ):List Nat:=(List.range (2^n)).filter (λb=>3<=JC b&&JC b<=c&&ft (rB r) b)
def eK (n bs:ℕ) (rs:Array ℕ) (r:ℕ) (t:Nat×Nat):Bool:=
 let (b,cw):=t;let j:=cw%bs;let w:=cw/bs
 match rs[j]? with
 | none=>false
 | some d=>let p:=lP n w;let mp:=(b::rB r).map (JO n (lp p));let db:=rB d;pK n (lp p)&&mp.all db.contains&&db.all mp.contains
def tK (n c bs bt:ℕ) (rs:Array ℕ) (r:ℕ):Bool:=let cs:=cd n c r;(cs.zip (uE bt cs.length (rX r))).all (eK n bs rs r)
def cK (n r:ℕ):Bool:=
 let gr:=rG r;let bl:=rB r;let g (a:ℕ):=gr.any λx=>x.contains a
 decide (gr.length<=n)&&gr.all (λx=>x.all λa=>x.all λb=>a==b||(a&&&b)==0)&&bl.all g&&
  (List.range n).all (λj=>(List.range j).all λi=>let pr:=2^i|||2^j;!(ft bl pr)||g pr)
theorem rC {n:ℕ} (e:0<n) (r:ℕ) (f:bd n r=true) (d:cK n r=true): ∃c:Finset (Fin n)->Fin n,∀A B,Jx (st n r) A->Jx (st n r) B->A≠B->(A∩B).Nonempty->c A≠c B:=by
 classical
 simp only [cK,Bool.and_eq_true,ZA,ZB] at d;obtain⟨⟨⟨y,N⟩,bk⟩,ps⟩:=d;have w:∀u∈rB r,u<2^n:=(by simpa only [bd,ZB,ZA] using f);have L (A:Finset (Fin n)) (hA:Jx (st n r) A):∃g∈rG r,JA A∈g:=by
  have M:((rG r).any λg=>g.contains (JA A))=true:=by
   rcases hA with P|⟨D,C⟩;{obtain⟨u,l,rfl⟩:=Q2 P;have p:=ZL.mp l;rw [JI (w u p)];exact bk u p}
   {obtain⟨i,j,z,k⟩:=(JN A).mp D
    have H:ft (rB r) (JA A)=true:=(by simp only [ft,ZB,ZA];intro u l;have s:=C _ (ZE _ (ZL.mpr l));rw [<-JK,JJ,JI (w u l)] at s;exact s)
    have t:=ps j.1 (List.mem_range.mpr j.isLt) i.1 (List.mem_range.mpr z);rw [<-k,H] at t;simpa using t}
  simpa only [List.any_eq_true,List.contains_iff_mem] using M
 let x (A:Finset (Fin n)) (i:Fin n):=∃h:i.1<(rG r).length,JA A∈(rG r)[i.1]'h;have v (A) (hA:Jx (st n r) A):∃i,x A i:=(by obtain⟨g,E,m⟩:=L A hA;obtain⟨j,q,k⟩:=List.mem_iff_getElem.mp E;exact⟨⟨j,q.trans_le y⟩,q,k▸m⟩);let c (A:Finset (Fin n)):Fin n:=if h:Jx (st n r) A then (v A h).choose else ⟨0,e⟩;have as (A) (h:Jx (st n r) A):x A (c A):=(by simpa only [c,Qk h] using (v A h).choose_spec);refine⟨c,λA B a b ne mt k=>?_⟩;obtain⟨m,G⟩:=as A a;obtain⟨_,F⟩:=k▸as B b;have o:=N _ (List.getElem_mem m) _ G _ F;rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at o;exact o.elim (λh=>ne (JH h)) ((JL A B).mpr mt)
theorem wE {n:ℕ} {p:ℕ->ℕ} (a:pK n p=true):∃e:Fin n≃Fin n,∀i:Fin n,p i.1=(e i).1:=by
 simp only [pK,ZB,List.mem_range,Bool.and_eq_true,ZA,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at a;let f (i:Fin n):Fin n:=⟨p i.1,(a _ i.isLt).1⟩;have b:QP f:=λi j he=>Fin.ext (((a _ i.isLt).2 _ j.isLt).resolve_right (λh=>h (Q7 Fin.val he)));exact⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp b),λ_=>rfl⟩
theorem rS {n c bs bt:ℕ} (f:Array ℕ) (i:Fin f.size) (p:bd n f[i]=true) (k:tK n c bs bt f f[i]=true) (B:Finset (Fin n)) (o:3<=#B) (g:#B<=c) (l:∀U∈st n f[i],#(B∩U)<=1): ∃(j:Fin f.size) (e:Fin n≃Fin n),st n f[j]=(insert B (st n f[i])).image (Finset.map e.toEmbedding):=by
 classical
 let r:=f[i];have G (u) (q:u∈rB r):u<2^n:=of_decide_eq_true (ZB.mp p u q);have W:ft (rB r) (JA B)=true:=ZB.mpr λu q=>by
  have E:=l _ (ZE _ (ZL.mpr q));rw [<-JK,JJ,JI (G u q)] at E;exact decide_eq_true E
 have F:JA B∈cd n c r:=List.mem_filter.mpr ⟨List.mem_range.mpr (JF B),Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [JK] using o),decide_eq_true (by simpa only [JK] using g)⟩,W⟩⟩;have M:((cd n c r).zip (uE bt (cd n c r).length (rX r))).map Qq=cd n c r:=List.map_fst_zip (Z5 (uEl bt _ _).symm);rw [<-M] at F;obtain⟨⟨b,y⟩,he,v⟩:=List.mem_map.mp F;change b=JA B at v;subst b;have z:=ZB.mp k _ he;dsimp only [eK] at z
 split at z
 {contradiction}
 {rename_i d hd;obtain⟨S,t⟩:=Array.getElem?_eq_some_iff.mp hd
  let C:Fin f.size:=⟨y%bs,S⟩;have X:f[C]=d:=t;obtain⟨a,Y⟩:=Bool.and_eq_true_iff.mp z;obtain⟨L,V⟩:=Bool.and_eq_true_iff.mp a;obtain⟨e,N⟩:=wE L;refine⟨C,e,?_⟩;rw [X];have D (u:ℕ) (q:u∈JA B::rB r):JB n (JO n (lp (lP n (y/bs))) u)=(JB n u).map e.toEmbedding:=(by have w:u<2^n:=(List.mem_cons.mp q).elim (λh=>h▸JF B) (G u);have v:=JP (JB n u) e (lp (lP n (y/bs))) N;rw [JI w] at v;rw [<-v,JG]);have H:insert B (st n r)=(JA B::rB r).toFinset.image (JB n):=(by simp [st,JG]);change st n d=(insert B (st n r)).image (Finset.map e.toEmbedding);rw [H];ext A;constructor
  {rintro x;obtain⟨m,P,rfl⟩:=Q2 x
   obtain⟨u,q,rfl⟩:=List.mem_map.mp (List.contains_iff_mem.mp (ZB.mp Y m (ZL.mp P)))
   exact Qw ⟨_,ZE _ (ZL.mpr q),(D u q).symm⟩}
  {intro x;obtain⟨U,T,rfl⟩:=Q2 x;obtain⟨u,q,rfl⟩:=Q2 T;have s:=ZL.mp q
   exact Qw ⟨_,ZL.mpr (List.contains_iff_mem.mp (ZB.mp V _ (List.mem_map_of_mem s))),D u s⟩}}
def qF (bs:List ℕ) (b:ℕ):Bool:=bs.all (λu=>JT (b&&&u)==0)
def qC (n c:ℕ) (bl:List ℕ):List ℕ:=(List.range (1<<<n)).filter (λb=>JT (JT b) != 0&&(JU c b==0)&&qF bl b)
def qE (n bs:ℕ) (bA:Array (List ℕ)) (bl:List ℕ) (t:ℕ×ℕ):Bool:=
 let (b,cw):=t;let j:=cw%bs;let w:=cw/bs
 match bA[j]? with
 | none=>false
 | some d=>let p:=lP n w;let mp:=(b::bl).map (JQ n (lp p));pK n (lp p)&&mp.all d.contains&&d.all mp.contains
def qK (n:ℕ) (gr:List (List ℕ)) (bl:List ℕ):Bool:=
 let g (a:ℕ):=gr.any λx=>x.contains a
 decide (gr.length<=n)&&gr.all (λx=>x.all λa=>x.all λb=>a==b||(a&&&b)==0)&&bl.all g&&
  (List.range n).all (λj=>(List.range j).all λi=>let pr:=(1<<<i)|||(1<<<j);!(qF bl pr)||g pr)
def qk (n c bs bt:ℕ) (bA:Array (List ℕ)) (r:ℕ):Bool:=
 let p:=uG 37 r [];let gr:=p.1;let bl:=gr.flatten.filter (λm=>JT (JT m) != 0)
 let bn:=bl.all (·<(1<<<n));let cs:=qC n c bl
 let tr:=(cs.zip (uE bt cs.length p.2)).all (qE n bs bA bl)
 (bn&&tr)&&qK n gr bl
theorem qFe (a:List ℕ) (b:ℕ):qF a b=ft a b:=by simp only [qF,ft,JY]
theorem qCe (n c r:ℕ):qC n c (rB r)=cd n c r:=by simp only [qC,cd,Nat.shiftLeft_eq,one_mul,JZ,K0,qFe]
theorem qEe (n bs:ℕ) (a:Array ℕ) (r:ℕ) (t:ℕ×ℕ):qE n bs (a.map rB) (rB r) t=eK n bs a r t:=by
 rcases t with ⟨b,c⟩;have d:JQ n (lp (lP n (c/bs)))=JO n (lp (lP n (c/bs))):=funext (JS n _);simp only [qE,eK,Array.getElem?_map];cases h:a[c%bs]?<;>simp only [Option.map_none,Option.map_some,d]
theorem qKe (n r:ℕ):qK n (rG r) (rB r)=cK n r:=by simp only [qK,cK,qFe,Nat.shiftLeft_eq,one_mul]
theorem qke (n c bs bt:ℕ) (a:Array ℕ) (r:ℕ):qk n c bs bt (a.map rB) r=((bd n r&&tK n c bs bt a r)&&cK n r):=by
 have b:qE n bs (a.map rB) (rB r)=eK n bs a r:=funext (qEe n bs a r);change (((rB r).all (·<(1<<<n))&&((qC n c (rB r)).zip (uE bt (qC n c (rB r)).length (rX r))).all (qE n bs (a.map rB) (rB r)))&&qK n (rG r) (rB r))=_;simp only [bd,tK,qCe,b,qKe,Nat.shiftLeft_eq,one_mul]
def cf (n c bs bt:ℕ) (rs:Array ℕ):Bool:=rs.all (λr=>bd n r&&tK n c bs bt rs r&&cK n r)
theorem cfQ (n c bs bt:ℕ) (rs:Array ℕ) (qc:rs.all (qk n c bs bt (rs.map rB))=true):cf n c bs bt rs=true:=
 Array.all_eq_true.mpr λi hi=>(qke n c bs bt rs rs[i])▸(Array.all_eq_true.mp qc i hi)
theorem sC {n c bs bt:ℕ} (j:0<n) (b:Array ℕ) (e:Fin b.size) (m:rB b[e]=[]) (g:cf n c bs bt b=true) (L:Finset (Finset (Fin n))) (h:∀a∈L,2<=#a) (l:∀a∈L,#a<=c) (k:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1): ∃f:L->Fin n,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=by
 have o (i:Fin b.size):=Array.all_eq_true.mp g i.1 i.isLt;simp only [Bool.and_eq_true] at o;refine Jz (λi:Fin b.size=>st n b[i]) ?_ (λi=>rS b i (o i).1.1 (o i).1.2)
  (λi=>rC j b[i] (o i).1.1 (o i).2) L h l k
 exact⟨e,by change (rB b[e]).toFinset.image (JB n)=∅;rw [m];simp⟩
def d7:Array ℕ:=#[
0xaaa4c82a74293bcd9e0d5240aa21952c5a98957222bc835e8eb0d9d8802c589041a8612437761c5517a08cacc669a39971d188eee402a204c302ae82e9c18820dc9001580314049a0001002500900a9043003242084149202204660024068a0120164406003,0x44ee5be339a51cba0e5b489d3509d283614194b8325be82df080006176a0b8405be85cc42e0016f9001c8002000020024492022052420a01190430032500840a890120266006007,0x10de02b1001a0000c00054ad925541146c89d405f102e0000cc0004002410c2480881498012032440840a90824066500a007,0x742e3bd01e0e9443ca59053152e4597910bd22002219801402a500880c9101202642090119043892007,0x1efc5c0e32ba00048159000100007002420c2480901294021032410a8149101998007,0x5110296497230bc8a0c2806f085e9032ba002480c24209212032610500a91022066500a007,
0x50a0ae0e42ee22e690024104a440c00a9202105262032500a00789019,0xe64817d0000a00260942210480c908349042a9101992007,0x5970191478000a00241980149302104a500aa42090198c007,0x32bd002410c00c9202104a4209019980079502a,0x5c14000c0024c08412908349042a9801994007,0x24c084129042a05242090199c007,
0xd00252930218d2410aa1998007,0x26194a4c8d22a86607]
theorem k7:d7.all (qk 7 3 14 17 (d7.map rB))=true:=by decide +kernel
def d8:Array ℕ:=#[
0x171ae1315f857a2e16661859e22167b48c556e342878d297634b848d2ec23ca0b8f47863d3088f4cd23eeeb8fc04a3f03e8fd4923f5508fd8414988b9316de4cd8d933ad24cee09534ee555119558e25566495c86e5734295cdba5785495e20257940583b4e616a9985f42617fc98cece634da98d41a639ec98e86263ad859b71e66eee99bc6a6740099d0b2674ec5a03a2681149a075168422403bee03c27810ff6045248115420c3ab832e060cca88333520e88b83a6ca0e9de83bb120eef083bec11854386346618e408639b21aa2386ad2a1ab7686c1721b08886c5211e43787957a1e58a87a9c21ea9c87ad711f75887de121f84447ea49002138027a600b10802cf2026f380a06a0284680b4b202d5880b861061078188ba0625a819d020676c81a0b10742881d1520751441dd890003b80058a0018e8019d2006a0801d810135c804e2201448405a59000008000b2000ec400ce900000400a04500900aa08410c00ca204208414a104808811a406002406b002804805a804406003,0x4d7184899615cfe05722015c794571e4306618d03e8340840d01d5340750f21f83c8080f1fe53c7f90fbcd63eebf8fbac3489919310a84c3b4130e954c3a5152eb854b38152ca554b2915c996571ef95c78360d4618334060cc1583304633fd98ce1e63378d9b84666d9b99b6330000180ea6803a2400e85503a150308780c1a80306650c19903a3560e85f83a143183b6060d0018331460cc41aa6d86a7de1a9e8c792061e40b878ff300086000040000014000040273d809b1e026b8c18546060db8183330008580003e00000c00a128814022a804804682104280528110830032901102102ac0090120266006007,0x812624848baa12274848997167b5cc2882306e68c19c230661cd2ec73d3358fc0fe3f5518fd84548d5092285a489a09226474cee1d559965736f95e20657941585ff66350798e86663ad9400f020008680004200001c115470ccd583a77e0eef183bec518e6d86adde1b08986c52500b3d80a11e02d5980b8650029010828a04500928418018a084808414a804104a8811022046c00c00f,0x1abfc01d8f00079c0000f0000380000d31a350c66fc3211ecc1b64306630c370b306d8cc198b3066292759449cef12913b48a0912264c490f2d2282348992d2264a6209458807960d38583309013d5004d7c01abec001e400003001d8b00078c0000b00002865c111968e460ea118332404f510135e4001e10000240089012a404108a8814021a8048052821800ca04440c00aa1042066c00a007,0x74b0c1d0eb0742c021b94013e4c04dbb0136000986400088c0004b00004004af43ef380fbb083eeb355cdc45788315e50b6350918e86c63adad9bc746742f19d3bb0e9e103bbcc0efb2c6ade41b08b06c52b1e58d07aa7c1eb5ec00a1060046a01400aa044808814a204408412a404209009a0841032c00e007,0x74a241d0b115c7c004f59013604d01e00007a4000113c7fc0fbce23eec28fbace57267d5c7c7633ffd8ce2766e13d9b6770e8d7c3a1871aa6fc6a7e71e483c79037002a010412a04420528814024b0022032841800aa404801e8211039,
0x3f0420fd5503f613d5cdc85788415e50f6350a18e87063adbd9bc786743019d3bf0028408a8211011b00210500aa80410480ca404209009a2007a0478,0x3d3388fc10a3f5549559a25737295e2126180098d42a63a1c800a0448a2042092a011018b0022052840a012a0871a400f,0xa044408818a08410a014a104808412a204209011bc00f,0xaaf01838406772419dc800006401d9800765c0001800aae400017060e0400016489955250f74ea6fd3c404489951243d348994c0001500aadc1837f0677100001400764c000130000480092021a0442a08500928418012a4041032c00a814a8044066880c007,0x65c221969286a406183ac860cda195a58b808e2dfad804f62013628097460007c80001a012758573ce15c7d98825e620219834ee60cc586adec1b08d07963c1eaa100a12c02d5d01897c06771000b0022032a01400aa404809281108280528418412a0844066880c007,0x65a4c19692c60cdc18336cb7f2d462dd804d8c01362c0001c00006c5726d5e60d98825f6338c5834ef66da046a9c71e485c09d0706155c00a0850a40440840aa204109012a8048052810c00cb002801e8418819,
0x60cdd321230c1b743066680001d4a45312283448996988261627821834f019707404f5d00288a08440c29010424b00210480ca1019a805001e811a814,0x18d43063a1e19bc806743206adf01b08e0796401eaa200a13002d5e01898006772000a2050a084808414a04420c00ca102804a901042402a4408819b8007,0x6350c58e87966f2059d0c91ab7c46c2391e59047aa890284c40b57906260419dc900290a128212030a20420921203244088199402801ee10500a,0x6340319b85c1aa7307921c0274301855c0024104a810a014a10480c2901102102a240668814007b880c,0x5737555e21d6350d58e87d0e9e543bbdd1ab7d46c23d00221a0811032600500aa404408a8410838a805001ec909012,0x15c9b06340403a3701aa74000a104108a8109012a4060032a014007b281491039,
0x744d81ed8e013da006efa00008002ac20274481838a00007d3f77449d6992265e0744d004f6600007800a4060a2050b00210480ca04420d2841042aa0844066a012007,0x94306fa0c1be460ebc183aec915901e48940002400008c306f8060e3460eba000088000210c1bd060eb600007800a0688108210528214024a804c04a901042aa1060066c00c007,0xa00002719e6b865c2e32eaf001da60000993c4147a3549834fa06774800a428212024a10410c2c008412032a010819a206001e811502a,0xab30183940000a53c415490f9122664002a01068410821a0412032c00aa820669012007a2074,0x4899a52600455eab1ee0fc62acd59b8650000a4039c40d51b0cbabc1a13d47922500007c00a0821a106004a8811030a80500324209019a404801ec10a814,0x494429594b462784c02aca0db9d0677d302744800a8048a046004a901082103282140249042a052880c007b1019,
0x12510b5652d589e1400ab2c36e7519df50000200028218014a4041092811402aa80420663001ecc08412,0x4f105819dd60028810830a04600480c9042aa0824066a012007b5021,0xa86a4192e0285882711ab7f86dfc5259bb40a13d0024894024a044404a901840ca1042066c00c007aa814,0xadbd1de2e6e591c524628809906421aa7689672a0284fc008840ab002404a8412030a40410328118814a0844066a814007,0x19696d18b896339106a9db00282b0030a40440840aa04480525001e62066ac10412,0x3066a800b00210480ca08440668814007ad041a046a,
0x1839a0902540002f02f4a8183990000b8183980000b4183970000b000a2282a10419302104ac00d2811402aa80420669018007,0x1275b64899b804f760000b80084a841428212034a40420840ca80440668818007b042a,0x4fde15275b707451404f770028110834a40410aa8218019a805001ecc08412,0x9159e1e48cc30706060e6c60ec80000c000a42a01068410821a044c04ac00a814a0824066881c007,0x320000c5f0411576d1d25e340000c0307040000b400a10420c2a010414a04500aac009019a206001e9213021,0x9159f1e48d03ce241b4c88009428410821a20410928113012b002a0528218019ac007,
0x245680792350c1c1460ec70028814021a044c04a410aa8218019b0007ad042,0x2881042404a8213021a042a0528410819bc007,0xce41c1041dcf1c35772235a400832901228810821a904104ac00c007a04540aa8218019,0x1e8d6160d42400a40420840ca10480c28810412a0824066811502ab8007,0x7a35898350a002901228410a8209019a203001e540aae10480c,0x62ad159b8750029012021a80120328410819a2007b042aa0874,
0xa06610480c90824066480c007b52aa,0x2811202404a821043003262066a801ed40840a,0xd81fac7196994000350000d000a4060a2052a084c086810d2841042aa8019b0007,0xe01eda60000dd2c368060e8000a2060a04420d2841042ab0019a805001e9213021,0x3719699400a2050086820d2a013012a10420669018007b042a,0x60e8c183a10024ca0434a10410aaa00668818007b4821,
0x1e48f0000394978f400a8042a1041a042a052c009019a484c086881c007,0x7b69800a1050a20410c24209019a042a0529213021b8007,0x38002841402a90824066880c007a484cb8414,0x1e8d69135dd000a08410c00cb202104a811502aa90420669018007,0xa2061a8052a404ca0834a042aa1019b0007,0xa2052b0034a10410aa820669018007a844c,
0x252932880d2840aa820669001ee1,0xa20420d28418019a805001e9213021b042a,0x2348aa8410819a205001e92132e1,0xe800b02819042a0529213021a9042066881c007,0xa484c086c10a814a9042066881c007]
theorem k8:d8.all (qk 8 4 59 22 (d8.map rB))=true:=by decide +kernel
def d90:Array ℕ:=#[
0x9797843e999088fb7e1125dc8224d9cc449bb5289378a8a8739c25588684acac00959d0f12b3c0ca56789a2c6d7f0990e641322be62645ba94c8b85459ccde133a8da26755914ceac2459f5af133ed4ca67db1a2cfdc8099fbb04b3f8a317895f84fa6e509f813013f117e27e26d94fc4eb462c6ae145f42828c068c51814d2a302ba8c7711c28f007451e08a2a3c1348c7c2be28f895951f13b463e740147cec098fa00633de430a7efec14feef629fe1c953fc49468ae661516bea2a2dbb1545b86468d737151b05caa3613a346e8c0a8dd384d1bbb31a8ad685519748aa33e055468011a950ac552a912aa55428d4b4182a968b1352d66c6aa8d31555394aaaa7aa35575a0aaaed44d55eeb1aaf748555ef926abe938d581b010189b840c55d081be201038b5e2071a9940e363445039e10a6e08214fa4c429fc52853faa88beafc217f43442ff02285fe2488c3c9e2187d19430fb3446243010c48a091893c624fcbb08a2cdc11468d6228d589451ac144aeb56115e5ca22bcf714579fe44b14271162a3ca2c54fa258d0408b1a284963593131a1284637ec88c70d0518e1e1132446c46490928c92328992df82325c71264bdec4ce5c3119cd74a339b6a2675d208cebc4499d8cb133eb08467d7124cfb83899fb90100371840209608048bb1009364a01274a207fd308107351021058a04213220943b881296e502531d104b96040973c2412f19884f93420a10a441429028285408854ad620a9989415341442ab4c10556d890ab036217d09882fb0a505f65510bffd041800a24300b58861e2420c3cc92187e9c431218080035c20024f440051a2800a5488054fe200add94015cb44030601006100900c486203f93880801e501007d102142040429424085c9881284c2025119204a73c40972c080005620004894000a1440060c1000c589001b36200a95080154a4802bd710060c0200000080002048001831000c182000000400d00a00500ac04901800cc088114024c208210430c108810821a104808811c40c002406e002804805c804406003,0x2509830f8ad8623b6e0c496d0d492d40e925a6c524b4d88a1604195545432b287b5564f73aac9e915593d22319a706643486ac86607590cb62b2196c4672e6eace59d759cb302b39660467d7be6cfac76d9f5841bc2f7067d0010cfbff6d5f7f8cebeff0457dfe08915c741a2f8d1ac5f0e1d8be198b17c33123b74bac76dd5d8edb80b1db70123e19f9c7c27db8f84d073d7601a7eea9acfdc91d9fb8f8b3f71f128ad23ad15985da2b2e0b4565c128d7779d1ae2dba35c3075150bd6a29b6ed453585a8a6b0952a35cea540add4a8003aaa44e7554596eaa8a8180a950605f3d0c0de6ed41bc7ce8378e4506f1c8827aec18535c1a8a6ac1d14d558a29aab105f43ba8be7b5d17cf40a2f9e81061e8f98c3c5db18789064f5d818a2b99a945671d28acb8a5159710aea13a95d365d2ba6a0a574d410b1467996280db2c4ff0663383d4c66a6e98cd385319a708648adccc90fad9921e0333980e6672d16cce5981800000600ffa6a01fc47403f7e2807efc403f98ea07f01740fdf8281fbf0404a2de60942b6c1284c184f6af509ebdba13d761427aec2054b5730a952b6152a00c2fa53985f3e5b0be7a0600035d40000ae800000500000080155fcc02a5ed8054a8301fd9e603f836c07efc18000d7300002b6000000c00c0844c208414022c808810414c10a012011c04c00a012a04420c00cd00900840ac408209009e006006007,0xfdf820770c4411e253723b88ee476e17c8edb83926f1564f5d810aabe2dd554bfbaaa8bdf555150eacf13598d0a9bb19b47763350bec669c1d9170ab33ab09567db1aacfdd8359fc51abb862087d0dd6efa037ddf400efbe800877e275ad15e2cde2b953bc571e5f8ae3a0f1815d5a3c134ac7c4ed58f9d81b1f400d67b231bcf5e5779ebb2bf3d7601e7f892b516e195a3613ab46e9c368ddd9ad468015a9550ab52d1636a5acda8000008060196e0beafdc17cfef82f9e87071b1ac27ca4dc4f643b89ebc5f13d760e29fd5585fe24a8c3ecd5189141a31278d49ef21b93d837727aeebe4f5d81ca3582b15e7f952c54faa58d1434b1ac9a98e1e153248caa64b8e34c97bda8006e370001aee000057c0000038093a56042132a094c75412e786825e3350a1502a15341542ab6c685581b5002952a015cb540308068062435003080931028042d0090087042045008b02210600630120848053801042804b2022044046c00c00f,0x101e32efe3bbc8fc7712538ee188f1dc311c3b862353f357fa7bc5bf4f5f04e9ebb03d3d760727aec0d638b0c8c7131318e92fdb19b3246334e18c6a02ed8cd991b19a70b6334e14eef83fddc9ddfbb86e27770c41eee18839dc3106c59ce648b3849916a6fee2b94924571d0c8afed7715ca48e2b8e85c571d0a9f112c93e1f5327cab7dcf5e4249ebb0193dac6ee7af211cf5d80b9ebb01551f9b86a3ed64d4541a1a8a6b1200dfbfc006cdf8000c27000001e00000380000068a16c64142c098288e7ec4f639209ebb0c13f297627b1c8c4f5d8589ebb0a2804ec85006d30a07a7d93d822427aec184f93eec9ec11193d760b27aec1463e1384c7bc6498cdfa1319a71200ac5900152a60037efb00018480000030006cdd8000c230000016000002829077085202c909ed34213d76240158b0802a5490001842000002400853042404108b0820850087402202404b8012030c08811800cc04a01100ac808410819c40c00a007,0x13cf63007dfc60052a8c0006c1800016b0000026000004946bf20a8d722951ae1a2a3e5ef53ecf60a7d92a94fb22a29fee0f53d7cc0a7aed694f5d8229f44bf59f5efeb3eb1e567d611af2bd105e57414bcae6d179a1b7aeec5305dd8454bbb075177a5c7aee1be05dc31b4bb8621177511fb1f0cff63e13f2c7c268da3613b746e9c4e8ddd9dd4aa85ba968b2752d66eeaa9eadd55da93aabdd7604a490409431481284d1029577a00acb04015354802a551009987a00036040000b480000110044dfa30f47f461e2f28c3c48d2c54fb658d144cb1ac9d992465b325c72664bdeecce6dad99d789333b1976094c76c12e789825e33b0a9a0b6155b64c2ac0dd85f655b0c005261805aec00c08210538018012c80811400cc40a0123402102202708208440470122042093042404102ac00e007,0x1284d70054aae000005c0006170000016000002a4969b4d46be7628d70d4564f4a29f675b13ec8aa32196d14f5f0589ebb0519cb308b3ebdff67d63cecfac239e579763cae6d47dfe0a2eec4db1dd83aa45f0cd1770dc58ee188523b6e08c7c33ff8f84fcf1f09a3a8d777e51ae2e4a951af952a0592aa913e555166402521d804a13501bc728802b16c0054aa829aab44000616000001417cf42230f47fc61e2f38c3c48e2c519f858a0390c915be1921f6433980f8672d190128b7e0250ae40a96af8152a5902fa53e05f3e640030108b1020442c10a0143082404109302220600532030012033402100ae004801e8211039,
0x496d11c92d417925a6d724de2c6aca1f1d593dd7ab27a5756789c6c86911d90cc17b2196d7645c2c6ce5ce1d9cb3b7b3966176756146cfaf8019f58f433eb0908f89dbf1f3b05e3e801fd1b09dfa374e2f46eecfea5542fd4b4597a96b37f554f57eaaed4bd55eebf187d9be312285c624f1f962a7df2c68a2e58d64fcc9232f992e397325ef7e6736d7ccebc4b99d8cbf0034021022c4082087082042404b2030011033012804402b04240420270222041053801e007,0xbf53e017d24c02f9e8c12d159702098e003faec007efcc2b9e917000d9e000030c000000c3290597675614ecfb639d9fbb0fb3f8a458f04d491f13b923e760e516e1a4a3613c946e9c72a3401254aa864a968b382ff129061f6720c48a1c2bcff4858a9f90b1a28e18e1e243248cc864b8e7000d0081c0488c408212024e004408818c20a010814c10c00a012c08841c7202400f,0x19d585333ed8e667eec3ccfe291a3c135347c4ee68f9d83d1f4011a8b70d351b09e6a374e3d46eed1aa3401354aa866a968b3d52d671800e0041d008809012c808211018c204208414c108112022c08840a011c04f0c400f,0x4294ac006ce98013bea000004603f83e800001100000214f84fd0a2b33e145c893a8b91264f5d8409ef173d3de2e727aec1f4f84fca9ebb07945667aa7aec1d7733bd0f210be1e48393bc90726770c440ee4ef3ddc9de73b8621f7733bcaee18879e4217abb8621d9ebb0393dc4f8e82dc79d067d229ebb0373dac72a7aec0d0013be801fc1f0042949c0852930000020001b39e003673800000f8013be5000003c03f83d400000e93d761c27d63c65355bcca70d9113d761b27c9f944f5d86800000e0013be301fc1e6042948800000d800d9ca0000034000006400c0a9010b8010424c10a012012c208414021c40811800cc04c00a814c808211019d00880c007,0x53b6470a2220e1d1ccfc3a339387540d6008b18e006ce1c128adf82509a704bc6ac00ac5fc0152b38037f16000187e000009c006ceb0000c3e000004c000009605387e40a64e48190a2b01f2ef203dfd2409dfd587eb3eb0fd3775dd89be3bb076477a4f2aee1b8f1dc31123ba82557dff8eafbfc176a3f37ad47dadda8a836b514d67429077e05202e40a8462a13da6f027aed20517dd510defea21baf740158be002a5640098b2a00030f0000012002205506f34ea0de3974c7c27a98f78dd319bf6a6334e742a68350556da20becad41800a8802b97500610220200fd4042948800c40c008b042805002b4021028c04901080cc208109012c088818414c808211019e00480c007,0x5202ee09ebb5c1d1a2143a344207468830054adc00000b81285828250b0404a160600a95b40152b6002a56b000005a00000b0000015800002a09428fcc669c9a053274c0a64e880f7f5301efea21fa84748eab5d7760ed2eec1da1dc3114bb862287dfe61d4b59976a3f37b54a8175a8a836d55459d429017485202e809ebb5213d76a04377470d6495d0054ad200a95a0000014800002806f221c5d41174c7c27b1921f75319bf6c672d1d42a5ac585f4a8b00ab01603fb42c00c0841c04a0143801103002b4022024c10c00a012c808112014c40820840cc209001e8418819,
0xa06ec813d76d027aed984f5db2001b3c800000d00000198000032000006200367818e930e800003063501b8c66cd158cd396319a72780f7f5f16a70662b94a0c571d24770c45f3e55c667af220cf5d824a8fcdf1522d23ea2a0db84f5daf144743227b1d044f5d92000002f281ea324f609049ebb1218f84f8320a51e6337edc29077a002b174003012230224044d008109012c108214021c40a01040cc8084067083003001f801a814,0x31c588a63898e4c78048d8cd9a5319a732636b7c6cfaf86d9f5901b3f8a568b39d1516709ca2dbb91c57294a8ae3a65163478e3e1a0dc7c28038fa00ad3e2262a7c3eb94fa32239ebc8953d760ca7bc671d1aef1ba35c60746eed5aa3f37cd47dae1a8a8373514d684c92337192e3a6339b6dc675e2982a68370556da60becadc1800a9802b97700610260200fdc042949800c048408b101102102b0820450093042204104b80108280534020830033202404801f0238019,0x638b116c7131cd8f0092319b34b6334e66c6d6f919f5f0e33eb2048b39d1716709ce2dbb92457294b8ae3a6716347923e1a0e47c28049f113173e1f5ce7d19124f5e44b9ebb0673de33928d778e51ae304a8fcdf551f6b8aa2a0dd54535a23248cde64b8e9cce6db799d78a70a9a0de155b69c2fb2b786002a700ae5de018409c0803f7810a527003801234024022033202105002b10208440a3012202404b0410819c203001f0238414,0x638b118c7498798cd9a631a80de67d7c3acfac29e2ce74645a9c1e8ae529915fdb7a3e1a0ec7c26a79f113193e55c7a7af2264f6b1dea35de3b46b869ea3f37dd4a817aa8a837755459e8c915c819cc0900a96b2017d2a4002ac0800fed10003022078012014d00900840cc80841400ac048811030c204109012c402801f0438819,0xa9550e752d16aeaa9eb9d55daab3248ce664b8eacce6db999d78ab0a9a0e6155b6ac2fb2b986002ab00ae5e601840ac0803f9810a52b0030820850c408811302120210530110830033042042804a901042402a8408819f8007,0x29ac39a53556d548025d13d824d27aec6aa0094e9cefd9139def0a01fd79a03f7ed5e6bd5d0000c4d000006aef66cea6db8914db650aa3613fd46e9cda8e4b3254aa87ea968b6d530d392aa9ebe555dab42c54ff258d14c4c9233c992e3b104a63f20973cc42a683c8556db100380c232020811033042406002b02210500871011022c04a010814d003801ec909012,
0x51b09faa374e6546eed6aa5543d54b45b2a96b3b5554f5eaaaed59555eeda2c54ff458d14c8b1acad192467a325c76464bdf68ce6dbd19d78b233b19b4094c7e812e799025e35a0a9a0f4155b6c82ac0ed05f657a0c005641805b6800c08a0053082046004b012205009304208480872010811033102104102a9011022027c00e007,0x28d84fed1ba735a9550fb52d16d6aa9ebed55dab52c54ffa58d14d4c9233e992e3b5339b6fa675e2d41298fe825cf350a9a0fa155b6d42fb2be86002b50030208414c1082026841801102a500880cc20a011012c408810824c809012007f0438,0x53556d9593d3a93d76366432deae77f1f1cef6d980fdfb67dfe0ea00000da2f867acdb727c9b6c76746bbc928d7185d4a8da4a9503175548a80b1468f9922b9f04a2e3e152d67c00c230221050c049011022d008109012c40a01040ce006001f2032814c1039,0xa36140146e9ce2a5544054b45b8aaa7b015576ae0b1540016345383248d0064b8ee0ce6dc019d78b804a64000973ce02a68400556db80becb001800ae000c40a0c08841430820844a2022052600480cc809012007f042402b0410839,0x146bbc86a546d0d5522a12c51a42648ae84ce605082517210a96b4217d2a8400c108118012c208414022c408810424c04a00500af080cc80901200791039,0x28d850251ba73ca95510952d16f0b15402163453c3248d0864b8ef0129902025cf3c0a9a108155b6f000c8081033102800ac08901124109012a0860053012105008b0410839f2007,
0x8f04d8d1f13c1a8b70e351b0a0617f898c30fb418af3fe3162a80600242c108808b202044406301300280539212024c20841c7402800f,0x13594b0073166004f00c02ac1580fe113000007600000e946b9d4a8e45484fb3b229fa12c13d761ca7c28005008850a2b34413d761c3cae9a97977690eec4e45ddfd583b862397733c00ef6e8a1e421883b86238a10bf4f3e2263e7aec1b81287a9026b29000ac64401cc580000039002780001560a007f088000003829ffb4e5009e3c9ebb1b81287a7005631e00000dc00c434020b0420460c2084142c00841203301220420d3801042ac08a011019c809012007,0x3f83ea13da7743795c605f4ab40be956600001140fe0fa00fe11c01fc23613da7700000220000043000008417d2ac407f08c8000041770c480f608fbdec11f7407cbd780f97ad09e36160bd656bb8623f770c47cf608fb5e4218ac07cbd5770c47a00001000fe0f781fc1ee09ed3ae13da7583795c285f4aad000007e00000f80fe0f680fe11509ed3aa00000f400001e01fc1e709ed39e00000dc00c2081c04a010814c80821431030024e004c08412c10901042ac088418019d00880c007,0x13c29746b0520f260a41e4a1483c90006cff000004e000009a0000130290791852e8d2000009600367e8290791000004a0000092ee18921dc3123c0b4ace814e23d1724039dc9dfb3b86246a0cfa8d65ce1f6a2a0ea8000048000008e14ba33829078f0a42e0e001b3ec0000118a70da31ded67d319bfaa042951000c230224310220420938010430033012106004b04208480874028019c80c001e811502a,0x13c1d01fc25a000015400002a010a55b0214ab4003680c006d0100000530027832000014807f09480000517733c30f210ca1dc31285067d479ed63df3d760fc009e0c00fe12800000a05386d1c9f27f793d763f0032024310207082104104b4020821033013002ac10a010819e004801f0222074,0x9f280593d765b27aecb44f5d9649f280413e500727aecb04f940189ebb2b93d7656001b416000016c00002d0000059001b410003681c00002c000da0600000ae000015a7aec28cf71412a0b7245419f52a7aec24cf6b1f19ebb0824f5d9409f901f15fdd363c3481c642d314ce60568000050003547c0899cd85217070533ec50be955a00000e000c07022834021012c209011021c408810824c80500330420860067801203001ec10a814,
0x27aecbc5355cd4a6ab9a13d765d27aecb89f0a089456697a7aec5700000bc03f84d407f09a000005d00000b8ee67889e42197bb862579ebb0a53dc50528c1f9d5067d4ba8fce453dac7ceaa915893eb20f2c1400c6414ab8009e078232a060a5b95c01560a000c23022404808780180120331020841093012804205304204500ab402203001f2031019,0x4f5d980a6ab9ba8b916527aecbe9ef183545669827aec5800000c003f84dde483b2800005f772781af210cc1dc312c4f5d8539ee282b416e48e833ea64f5d84b9ed63e84fac840b0500399052af002782008ca81c296e57800003900308e004208414c089010424c04a0143102042ac108218019d003001f2033012,0x28b916851722cc9f0a08d456699a7aec597920ed0f241d99dccf11bc84333770c4b33dc505a82dc935067d4da9169695150770a70da4010a5480030404b4022030c2042087102044809320208410330228019e006001f013502a,0x9ebb0a93de09128c1f9e5196ee3a8fce495245b2eaa915993d765427e408857f74f0b0867198f8524321699667302cc00002a001aa44044ce7808e5b8c2907920533ecb0be956600000e800c23202104804a88108210531020841093012406003304204500ab0228044067c00c007,0x13d761567bc1235183f3ea8fce4b5245b32aa915a13d765527e408c57f74f8c7c292990b4cc3398168000015400d523022673e0a41e4a14cfb302fa55a000003b00302c80901080cc10a0143082106004b102204408682090199203001fc10a814,0x27b8a0bd19020da91696a4fac85cb0500699052b5002782e08ca834296e5a805582b00320223082804104b1020860a40420840cc088114024c042a052480c007f1019,
0x3678c094279812f1ca8000066001b42a00001940000320000063003678503215441284f142ee99087eb4631009f200000313bd27d07dff96151f9cc6a45a6454541f000000c21508d20437c1418f85280a9a1201591ddc38f527805730f0032014302113082404209304204480c380184120334021019c40c001f012a814,0x205389e40a65248c33c3501f2ff203dff24796d5a942b125287d729dd89de3bb07a4a00b234ee1b9f1dc3132518285aa802725502c32b6bbe096d8194adc42225b8ab92829079e0520324152783413da7f027aef20c10b5a1d1ed243a64f280158de002a5a428fee3400031f000003215fc65a30f63246213b298f8d0931fb74a6535e24ca931282a68490556dca0becb241800b2802b989006104a0201024042952800c2050c80c0c08a011304220420c31020848093810480c9841402a8408819d00900a007,0x205389ec0c855280f97fb027804a509edd3bb13bd77a4fa4ee1b9f5dd414953ff8badaec275b87d8e829079e854235209ed3fa145f848746ddd002b1bd0098ba400031f401104918796ba63dfe74ca650e82a68498556dc90becb261800b2402b9898061049020102604295240084b102204408b402402402b012804805304204500a32021042067083003001f821840c,0x814e27d032154e1fad19bbb13be77a4fa6fbff2cf6a5d548520f3e0a846a621be0cc0158df004c5d306f3566c7162a42a684a855daa40becb28015cc54033e9201008140030410830d00840a012c049011022c80811400cb0024067102804801f8a18414,0x57d36481ad7790367f38092e4384f940689f95902cc6cc427ca03212ffca98de3c9000006a00000d20942d00bfbeb143f50cc91d573400001a14fec25400a46aa5c808d51f9cd2a540d96839f12aabb5bc000019cd8af7b887c0571afe6fc641b0fcc9df6b054b5b70e3d75c015cc5800c2082107801402402b202104804b02204440c340240210330118814c10c0067102a007,0x6e04a168a0942d10000036800006c0942c2ac66cdf4000035c0a652a85995810fd43364755cdbbb07a8a5acd3151f9cd6a540d9d5516b00a4064e3592640c90fd4054b5b800308c048212030c089011021c1081143201041402b1030007e0062067402b012,
0x22d4e2cc57f71994260933e55d667b590cd3feb49daeaa43b87a884511d2c89f95191d19c92503d5649f280c987894963de642ca620842a5adc85f4ab900ab07203fb4e400c070824041093022205008720208480534028012032811103002b103002801f8418819,0x20532965e8b90491d74c923e151ddd83d66877404a5aeac94b9011f6ad0e26d8862a0a406588c15c106b2c320d723470054b58b3c4810ba89b2175de4763a7f88c8090a82a5ade05f659a00ab07804020680082b402402103304204500a3202104104b01208440c30230024067102804801f8818814,0x2053296c5b776091d74cb23e1521dd83d6cfa3260a5aeacb4b901236a5d55052032d1462ac035961946b91a4002a5ad283a0c05d44d94baef2431c58aa0a96b7c17d2aec02ac1f00fed3b002a0c10480c3402102104b01240440a310204620332014007b00240678a10414,0x8b538b523aae667cabad52d6699daeaa52288e9686b24cc940f55a2ea0932c7bcca42a5ade805583d00224c40a0123402402102b02204500a30118814b003001f20208440678c10412,0x102994ba3092a943f50ce91f0a9751f9cdaa5a2f1852032e15186a421bbb386b91a598f8536325c7c6152d6fc38f5db005731e003041202104b022045003301208440c3103002402b4024007a1062067a810414,0x38000006f6351a6ac7132b58e2c5f45a9c5d8ae530b15c759a7aec31685511fa8a83ee27aed8400c83021431020821c04c00480ce00440674022007c20b4107042046a,
0x22d4e2dc7c26e29f2aeb746b878b6ac4218a23a5b18789c4503d56cb13ff131d26430a5d1b600e2d6c00c80820531030021a04500930228044067400c007e304104b012406a,0x22b8eb1cf5d86313d76c64f5d98c00c088811030c04821400cc204109012e5021c80c00674028007a046a,0x80f7fdf16ddd923e1a2e47d0095d103d5da24a2f74959d684f5def1462ac830f4970624f4aacfbcae5a18d7ab6946b4290796005732200288c20840c30224041093042085008740204120331030007e8044067011a814,0x80f7fe116ddd963e1a2ee881eb0a922dcf5548b3c27aef80a31565187a4bab3ef2c0c85a7399cc0cf0a41e5a015cc8c00c0b0824024c10c00c310208410334021019a205001fa1110129a814,0x45a9c5e8f84dcd522d340511d2f0c3c4e6320a5a0152d71400d00880c30130012c40821040cc089011021c205001e811a814e9019,0xe2a40193dd0504fd1db0d6a3e77cb554fc54b1541f16415bd3248d7a094c8ec00c0422053042406002b202080cc20a011011e003801f5221021b2424,
0x564f562e824cc28ec4441628d600038010422c80810480cc209018007d50a0c04ca0930221039,0x16231200c847403f854800003d000007901fc2a00588c3800003c006423600716fe00001dc07f0a70000076790869af3a1431dc313abbea4347908698ee189d1e421a5bb8627301fc29a0588c3000003a806423401fc29800001d007f0a5800007301fc29400001c800c4088c80821430221041e004c08412c04c00d3402042ac10a010819c209018007,0x4f5d9f4a013ea141018327aecf84f940aca013e993d767b00000fa00ac75001c5c1800007c001b45600ac74c00003dd085fe79f1139d3d761d8a013e613d7674005639800001d000c4088c08a011380143400841203301208480d32021042067082406001f043042a,0xa6abab2910f1427aecfca04b8f14566aa27aec7c01fc2acf3a145000003f3bea43c79086a8ee189f2842ff44f889d029ffbca5009f340943f2802b1cd00308e0060d0090c108110b0210434c04500ab2020819c40a001ecc08412]
def d91:Array ℕ:=#[
0x14217fa67c44e8cf5d87929ffbd25009f449ebb3c81287e900563a200001e4008870824060c80821400cc048412012c40811102ac10a010819c088810434f0007,0x27c44e94f5d87a2804fa44f5d9e80158e9000007a00320c10821431021048a20420d2210480cc08a011019c209018007f042a,0x1bcaf282fa579068f37003f846403f85680cc4ec04f6a1a0000104026a40000004085f4af001fc2b0000020213c6e3c17acef7b0485ef210d5e03e60bbb8627f0de578e17d2bbc0fe11780fe15709ed42e00001fc00c8310303022134020414c208210424e004c08412c04900ab0428042066881c007,0x48000008f000011c4f940f49f281e13e503b27ca0724f940e9671587800008d0000118000022c000045000008982f59ee00002209f281b8000087000010c000021400004200000833c55cbe58c2efc9f8a2a000007f03f844800001cc00c2302e00500930420460c40a0107013002a0532021042067402203001e9213021,0x3f85bc00004b8000096000012a000025007f0b5800009301fc2d403f85a4000049000009184f1ba705eb3edec121d5067d8f80f98453dac8dc3795e585f4af304ca658157a11000c232020450c408410b0222041093801302104b013002a0530420860067402c007,0x7f0ba000009c0000136000026807f0b8800009901fc2e0f60910800004c407cc2a84f1ba905eb3f1e421b03b862880de579817d2bd00fe11284f6a0d00304c40881830820442e004c08412c04500ab4020819c80c001f022d041,
0x4f05f4b0d01fc2ea000027613c6eac17acfd7b0487af210d9603e612bb8628d00340c4024c80821070122042053801302104b042042ac0884067083c007,0x1dc314ebd8244480f986301f30ae1bc4193b86299770c526fa31faaf3c4bfe868d0f000013a07f091027b51884f6a2b0fe4c64000026400004983065ea45e4efeb38ac3c00004001fc22709ed41c00001d800a0b4009012c80c005308210410c3022404c0870428042067102206001f811402a,0x770c53cf609129ec1222c07cc3280f985b0de20c63392acbb8629a770c52afa31fa6833ec8c5803519ed647200002780fe12501fc24509ed46413da8b43f93188aec359000013400002541832f494e1b9113f42a24f940e40000408232a3f0a5b9ce00e2dfc00c1042a80410531020860d0090087202044c04b01210500ab0230024067880c007,0x1ec1225bd8244684f1bad19c956dec121f5067d9303f849607f09183795eb0aec35b03f847c5386e4c04d48001fc2290abd08c01908d800c808810b0828041053043002104b01210500ab022044c0c340208240679018007,0x3d8244c7b0488f19c9575ec121fd067d9403f849807f091c5761ae81fc23f29c372800002080fe115000007800301220420c32021041d00a005304204500aac009019c206001f9213021,0x213c6ec417ad000de57b017d2c00132999055e84a00260c1050c208410821c08881068113012c04c00a814d008209019ec007,
0xa729aaefc000029800005294d577c29aaef65355de957ff9d94d57790000148000028c00005100000a18b920c600002832b3c29548b4faa8a8442000027d0b9ca98ca02bb36a1cfe19f099c00c130124060c408212021c80811080cc20a410412d00880c007e00540ab0230019,0x1483e0829749880000aa001b4b21483e0400005480000a88169657029c5ee2e48323b93c53770c547419f672cb9c6754542263bdad86633806c00c071020848d00810c00cc089010424c108808412c808410819e00540ab0838007,0x2907c2052e9330000158003696c2907c180000ab8169659029c5f1dc9e2a3b862a4b2e719f515089cef6b6218ce01c00301c43402202404b08210420c30420819c809012007e00540ab023840c,0x3b862a88b56c33171d6467b8a34d05b979b2e718d51508780000540a2541914827224fac9a4a6abbc9ded6c6319c03c042962400c4041a404208704208480c30821060d00a00480cc08c009019c808801f811502a,0xee18aaddc3154c5ab61b8b920c39133acb34309de56e52ba8a843e00002ac0000548a2541b1485cc2a31b2c957ff9da9e832b319c03e042962000c82901800cc04a012012c208110824c40841042ad00880c007c10c00678215021,0xee18ab1dc315545c75948b9fa753dc51b2833ecd59738c8000015800002a85209ca0a49b3a27d64d85386e68ef6b640553daa00290c08a01230118012c408210424c80c0067400c007a04540ab8c10821,
0x40b4b2d814e2fb172419aa45a7dd4542230a5d25a1483df452173319052fb319c04608e5c80008330122042c088112030d008209019c10c008412c209018007c40841042ae8054,0x816965d029c5faa45a7e54542240a5d25c1483df8c8297e18ce02400310c0884183402202404b08208410c30430019a404801e540aba11080c,0x40b4b2f8b8eb2d172419ea45a7e852e92f148272c290b99cc8297e867c26a00308d0021c048818012c08c00c310208410329012007a04540aba410819,0xb2e71a151508a0ef6b6818ce0280030212030c04901080cc208408412c408810424c1082066811502af8007,0x58800da60001b4be00002c0006d2f00000af000015c0036974000056d067da29ed64933d76264c85a8619cc0f400310d00a0c0482123800841203320210420670824007c10c10ab0222074,0x7733cecf210e1b43468a69298fc00278ec03f861967158a2da36fc00310a804104b0821042d00820840cc10c0067202404801f810ab0222074,
0x1dccf3cbc84387770c55f959e16b4315810013c7901fc30e00002bd4f0b2d2cdc9020031028041c20c008412d00810ab012080cc809012007e10420670222074,0x1e421c43b862b0a0cfb413dac92007f0c400000b029c37404f9412000c830224048087402042aa80420671030007e304104b0120874,0x2833ed1cf6b24b9ebb1365386e8c9f282593d769b0031022041c108212021c04a00480cc209001f2021042067c00ab0220474,0x27b59264f5d89c27ca0984f5da7000c8088c109010a210480cc0884067102804801f0820874f042a,0x1653c23e1b1803659284cae4cfb2e64969db493a8ac125a73ba0b730d429802e95759cd2bfd51b33d7235d3f8c89ebb5714232b33a89ea27869184f157349ec395a000015a006aa6227abb9106109a0be95ea00001ec00c04821430828044c108808412c4084183202400ce00480c007b042a0534209019,0x1664e47d84942c63929ae0d24e119698c74ee7b8a38d19025da916a064f5dabc9f904ea272a5b487e6e678ab9ad274437801aa9b14a70ce00ac74c00c208414021c048218014c408810824c80c10480ce00480c007c08a0067442402a,
0x16c00002d400005a23060bf4c63adb3dc51ce8c8131548b50927aed604fc8278b937361e2113a3c55cda006aa70299f88000007c00288a08500938018014c048410830c08a00672024007c40c10ab4c08412,0x16e8b6edf932e1575067da6284656c5c9b9b8f157361ec395c003082106004b8010824c04820c00cc08a0067202404801ec10ab5422021,0x9ebb5b93e50654b0e3224f5dad7b45ba9a769561edaf9973d762a27bbb3a5159a4427aed62508cac8b937351e1a4663216a2c67303f85217320533f120be95f400001f400c230420850c408811021c04a00480cc088412030e004209019b042a0536024007,0x9f283313e506327ca0c4ecc661a7b592693f209f3c348ce642d460ce607f8533f150030128014c20821428410819c08900840ce00480c007c40c10ab6422012,0x2e400005c745fe7174819f2e9268368c1fccd07574eaaa46064fc8284b0502f190b51b0472e62015cd2c00922120330424060c04880c320208410530231021e004209019c20a001f502042a,0x2e8a6abc8e348a7d746898f460fe6e83aba9d55230929ded74582817c11cb99005586c0038012030c04821800ca202105304240410ab0828007c80c40675220424,
0x31a453fa8acd8b4f5d9675548c34b0869b990b51f003022228212021053042804104b0824007e004209019c04c40ab702040c,0x2ed45c8e127aecb4a0b730941d5d50a77b5e160a0640472e7000001f800a0860c2081093801042a0530428019c809001f520870133030,0x14566c727aecb62c21a78642d49000a4042e00410930820821053042042ac08a00670133012dc007,0xbc813d909107ced1de94163effd0cb2e71e9515093000e034004b1020448093021840cc1042067080c007c80d4c04aa,0x5eb19a7bc85dec0110b35803c9694087d23884183701c95e00009438012012c08901840cd00840670830007cd08110b012a844,0x2f800c20c009012d5081c08901840cc808410819e00480c007c04aa,
0xbe0051b9918679d82509de49e7732942b1dd28b3f498cd3de68d2cf2d99ced5b5df1bb6c79a96f4962a00001782a4f1c8747b7531f1a6a0a9a1dc1591f4838f555005736a00302240480932011012e0442053101840cd0084067083003001f042a850,0x6d0760642d7c2ee9ed9426406ef4a0b76baac185423a90a9a1da1591f4c38f554805736900224c80c0053402400cc208110830c08440671012007e106104b012a850,0x21774f744028260ac8fa81c7aab000c80c004a8110830c08610334009019c205001f012a844e5048,0x26006eb1bd4052fefe2b24544d54ff25ec034a05a5c81456677e37697e76d55db3a00340c1082c808102b011202404b02104300338018819c40a801f0835021,0x17e125c9e5b2d3eeb1bd4019324c2b24544c6aaed9aa08adf21ae87b435fcf7cc9df9a071ec0c003402400cc208111012c088412021c04c002b8018819aa05001f3420841,0x3002630c831c34b87e6d4f15c831c6cac3705b9508910f817084e73c4c836501a6fc0982f8fe2015cdc400c0430c8090113800900ac108112012c208210414c08c00840ca1062067502a007,
0x26006fb1bd407a61cbbd694e2d86bf9ef193bf3600224b000cc208208702210410c3012a012e0062067202404801f542040a,0x973d9ac6d9cd69806185a474881ac93e0648802000c20c008412c04820c3202404801f8018819d508102b022b041,0x1798508648b000c922ae3d590e7fb8c6e2c6b91cf854d0fb00214c10c00840ac044804b0820450c808211019d003001f9018b022b041,0x859962f0fd44aa49157352d66f41ae4740152d8700092340207201041402b083003001f0418819e4844087012b050,0xa5acded5545c3800c808111012c048212014c203001f0418819c08ac107d00840a,0x4f5d8bde4eee857cfe42800c40881130420821c205001f2020412033c0067022d041c046a,
0x342a8bdd4542530031020821c0844067202205001fc10480cc20b4c106a,0x301208440e3082406001fa40440ad4821032c908814,0x13bbee0a4070c195725000006301359d40cad40a04d9d1427b52e80000c50000188ee18b0de60ef540a6582770c584000030c09ddf505203820000184000030400c8090c10880870121052c208210434c40c00ab4028019c08811338018007,0x1359de000019c0000334a014121513cb22a27966500a08ca0141100000cc026b3b40588d8c00006580000ca0000192000032009aceb80000c72859d6403f866800c4308c808410b0420450c088810434c04c00ab8018019d00a001e9213021]
def d92:Array ℕ:=#[
0x1aa000035001c5ed0038bdb00001a6000034800006880000d000717ae000033de421d1bb862ca000018e1480e0800c230128042c08841434022034e004c08412c108218019c809001f103042a,0x36409acf381359e800001b0000035c00006b3cbbbe0770c5a0f210e9007f0d000fe19b00310c0884c80811330122034e00410ab0418019d00a001f0834821,0x1e742b6bb862d7777f694f210eaa7c4511016236d00001ae00e652807f0d5140282201fc33a000031000c208418012d0090c408213021c088810434c10a010819c80c001f811402a,0x7908760f3a15addc316c3bea4937908756ee18b4e84301dcf88a2301fc3600588dac00006c006429301fc356000034ca7ff1d940282303f84ea13da97400c428814021c08a0107013002ac808113012d00820d3082406001f8410819,0x3c843b179777c8ee18b5284301e00fe1b1026b3c80000350a7ff1e00fe19e003041430122060c208110834a10410ab4028019c80c001f9213021,0x790874aee18b3407f0d280000cd0eab5f8195725000c808804b1020460c04841402ac10a010819c208210434c089013021f0007,
0xee18b380000670520386002841431020821c08880d32013012c10a010819c209018007f042a,0x790876a000037400006e00000db00001b5421810e82dcd5140282b27aeda4000033c00c40a01230420860e00210480cc808814007c04901102ad08840670830434,0x1be0000378a080f213d76dca10c0913e228bca01416002b22800288c808410b801430120834c08a00669018007c40c10ab4c08412,0xa0141ba7e855527aedbe9f0a295402266a8acdb5a133d7b42fedb4a0141693d76d50056452000034400c04901080cc108804b0221050087102804801f801102ad80820670830434,0x1c0a3917b93d766f50b11a129ffc9204a211800c20821838010434c042ac10a00672024007d4881b3021,0xcc5208198a3e00001d200003a00cc51e80000e700001cc00003940cc51d417ad5400001c8000038c00007105f4b5100001c24fc529c00c430222024c20c00870428041d00810a814c808410819c0492133801c007,
0x213c7173d8249680f98faee18b9437961701fc29609ed4fa000039400c23202430422042c08a0052841042a9302104b40208240671030007e0470,0x213c717c17ad577b0492ef210efe03e63fbb862e70de585e17d2d5c0fe14b80fe1bf09ed4fe000039c00c1090c408410821c08a0107202044c04b013002a0534020824067881c007,0x20bd6acc3136b1790878017d2d643c6a5880fe1c0003402232021041c04a010814c10810aac009019c207001f9213021,0x9f284f93e50a027ca13c00003c000007780000ee00001da4f9427000007600000eb00001d404d675c00c830220450e002105304220420c34009019c40841042ac04921330838007,0x13e50a427ca14a00003d400007a00000f327ca14400003c800007880000c800380d0014c408810b01210500ab0209019c203001f202484cc10e1,0xf6e483193c9063098e2698b1c4d2a6389a44c8668fe03e644c07cc828b0075516079de833ef580000f100001d42bb0ecc9f284913f14af00001c407f09fc00c2084c08c00c32020450c048810824d00a00678018007a484c087141042a,
0xf7cb4c38e9f0a2cde421e1d2bfdafa0cfbd600003acf1576393e509300001c6000032400c0a8410b04220410c31030024d00810a814e0060067082805001f212484c,0x3e400007c2ce8d8f59c56e8f609279f47189be8c84500001e400003b05761da94ef58700001c8f6091e800a131028041e0060c088814021d00810a814c20c00c007c9042067012484c,0x3ec00007d2ce8d9459c56f509e38f20bd6b100000f300001da78abb209f8a5801fc2800030221050c208110b013002ad00a00678018007a484c0873422041,0x4278e4600001fc00003f400007e61c53ff7040e1f09e38f213c71bbe8e313a57fb5f1600ea800007a00000ef15d876458c309ca77ac58198a3a84f1c26000032c00c231030024c10811830121030e00410a814c808814007a484c0874228019,0x10200002020000403a2f94f80000ff704e7c8f609279e421e180000f500001e0913f7709f284b13f14b203f85020588d8c00b030420460c08880870824824e00410a814c808410819c044c0c35028007,0x9f285693e50b059c570101f32085761db1630c2529deb1404d676800c40c00870228014c208410430e004209019c10811402ac04921336022007,
0x13e50ae27ca16301f32249f284c00000cc0030830030c088805304204500ab80108240671028007a484cd8484,0x16746cf13e50b259c57022bb0ee49f284c93f14b4002c0087042830820442093801042a0530221019c04921337022007,0x1f44f942a000007c00000f7e48318458c30989f8a5a8198a3e03f850a000033400c08880870128042053082045009310210410ab0418019c8092133c00c007,0x3ec9f285480000f9e48319258c30a40cc52080000ce00221c408418304220420c30209019c20a014007c8092133c10a814,0x7b01359de002840c31022041c204208414c082406704204500ab012484cf8007,0xcfa801603e64e00001040000206f609282833efa06f2c3815d87780994e1c00c10821830130014c088810424c808410819e004c08412d40810ab082c007,
0x41c00008300001057b0494b419f7e82fa5ae82653880030420860c04c0053202044ca10410ab8009019c20b001f5222021,0x1fc3b80000414000081c3788a87b0495fbab6cb32291ce87f269804ca71614cfd6800c20410934020814c10c008412c808410819e04500ab102206001f022c04c,0x7f0ef3d824b4000020d01f32724ce67c4c974e0c899b4d8d3b3383f934b0aec3be04ca71a157a29400c205008701220420531020860c808113012c08c009019e10410ab402c007,0x1fc3bed39d874000083b3ea00586f114b19c9735a70aa7e38144b67c7e6f91efd8c3f934b8aec3bf0472ee614cfd6c00c10500871020841d008109012c04c00a814c808410819c08b01338818007,0x7b04961419f80203e64c4f6b2a804ca714157a28800a0b0820450c102104b0210424c808410819c408818007c04b0133c00a814,0x7b0496501f32667b59548533f5c0030820821053041402ac408818007c808410819c08b0133c109012,
0x4240000843c843cb0be96c607f0a1800c0482133042042ac80c00678018007d4888087082d041,0x7b0496c000042203e64ec3788a9d0d1af41fc9a740fe14404f6a6f003043030818012c408213021c80420674022007e04500ab022d041,0x1fc3c2f6092dc000084c07cc9f86f114d19c973b2ba936686ef940fe4d382bb0f10392be00626ed80030230021c808110b0113012c40410ab04208600678814007d00b4,0x79087a4ee18be83ade93865c97f0030420821c408110b0218019c808814007c044c04bc00ab082d041,0x770c5f613da9c400c108214021c804c04b02067102206001f082d042f042a,0x86f1154fa3218af3c4f8e868d8100340c8082053042204208710210410ab0209019e044c04b083c007,
0x24d178b4c9e1bea71bbfd95d49daf3cbb3686ef9e003202131020b402070213021c042a0530410819e204109012bc007,0x29aafc641c213d5f23ff8a509e200002167558c9cb9acfd4aa8ce70000215996505ecb9c9fd4542943bdae420c917e400c2081d0021c108210430c809010b8018012033011502ac08a40671032007,0x27b8a6a14d57e40000218173a4ef833ba83526df06aa79e56e4ace2415a4548038d8abd97a400004290b9ce00ca032836a1dc419f0b2800c04821830224048087042204104b3020442033801502ad00a40670830007,0x814e3cc0000438000086c82b48aa57fb676e9c6dcb9acfd0ca032336a1dce08caaac00c130830012e00410c301208600331022021c809012007a04540ab4229019,0x10f9956418ac18710a6abf35b92b38a33b8cd65ce498e277380b72056320a6ad038339000c1302220410c31030021c04901080cc8082066811502ae006001f4829012,0x1101588d7ad765091b126c029d53fea916ac15150a1ceab193a1739ba194064c6d43b9800c108112301220420c30224021033082904104b801502ac40c001f6020819,
0x11129aafd05355f9d57ffd6d48b565a8a8518000042d0b9cde9b50ee90028110b103000cc108212030c209001f801502ac08a40676122012,0xb9d277959e322a45ab8545429536a1dca19f0b34008330112012c108210430c209010821c408818007c08a40672020454f002a,0x219522d5c6a2a14b190535800290183200480cc108810830c404801f08208540870229019f042a,0x4f714d4cacf195522d5c8c829ac8232ab100241c809010b042046004b1020821033011502ac08a4067c80c007,0x255411b4be5996c69f20d956d7facb9c9bd45428f3bdae56633820c00d008804b100840cc108210430c089012024c808410819c20e001f811502a,0x537af8597ce629c3a5e138d57c06cbb818a8a8520633821000d0088c408410821c208109012e08410c00cc809012007c04540ab0438019,
0x20538f445cfdae7727981419f83acb9c9d1ded72d002821234020430c089010424c8042067011502ac40e001f8c08412,0x45ab6889ee29af9a186b6a2a14898ce08a0032024048c400cc208410b402203001f8209019c04540ab0438412,0x20538f4bb93cc1b2e727677b5ccc00c809090830d008209019c404801f011502ae3012c08e1,0x63007384cfb3c0000044893a8e2125a79ca57fb795d3fa74f1576a1ec39c5003102830124048e00210480cc808801f043042ad08840670820874]
def d93:Array ℕ:=#[
0x24f7d399a5cf1b593a5499cc1610034024304220420872030412033102804801f012102ae0819c2074,0x2647f3824b4f39c72c8bf4315ba9e2aed200340c20820870128012033202404801f8410819c40c10ab0222074,0x895067e119ed6570642d5ec00a830120848c80420674024007c40c10ab8c08412c0874,0x315a0e06300738c69d9cd94c42d8c85abe99cc16500290d0082c404203302067082102104b043042ae804801f0122074,0x574feaa3d873a513d5fa883088905f4b660030420860c04841230814007a204408412b042a0534209019ec00c,0x12744708a538d90030121060c20420530222050086c10480ca0824067440abb012007,
0x28cb7d495fde0100356120000378009830128050c808410819a203001ec10a814e4824d3021,0x34377d31e211ae3216b14012f47c299fc100000df003102229010821c048418012c0824066c10a814e805001f4c20830,0x14cfe0c00c048410b02220500928218019b042a0534c08412ec007,0xc85ac499cc171002120330122030c209010824c088418019b042ae804801f5420821,0x2aa91b9990b58b0472f46015cea8009830120830c109012021c208110824e8012032410a814c08c40675022007,0x15548dd4c85ac680573ac00260c108212030c209010824c08c406750220079042a053a10480c,
0xaaa46f0015633800c209010424c108218019a203001ec40aba112014d480c,0xe0002410ab0420819c209018007e8414d4824b3030,0xc31a4f38c770a74fd910ecd54b1e74d253bd40dc400d0012e04420c3101840cc08240672012007c20d4c10aa,0x84184501c95fc000a43021400c90819c208418412f0007cd081123012a844,0xe044809012c08901840cc808410819c20c00c007d50aa,0x555db9a3277f421c7b1e400c2302a40440840aa1062066a814007f04120333420848,
0xa86d5fbcc8325474d45eb1fb81582f90ba015cf7400c0821c209010424c808212014c04c00480ca04440c00ae1062067502a007,0x78491b04c8cb614cfe6c009e6d85f4b8301fc3d6000044c00c40c0c10a014b202404cc0888187012102ad00820670820434e0007,0x116007183a0036b140159368000115026b448000045000c432024041c04880d3402102ac108218019c20c001f8014b022844c,0xa5bb0e0036b1c27b557800011700310c2007c108814b402102ac80901330120834e0019c08e1,0x3cc1e3e027787c000044c00c10901830821052c088810434c408213021d00a00672030007e042a,0xee18c5de60f1ec0a65d5770c62a000045c09de1e85203d5000022a03f87ac00c4304243202044ca20410d30821052087013002ad00a001f8218019,
0x30422052c08c00d310210410ab4020819c209018007e844c,0x140287227ca192500a1c400008d0038c210000232000046000c4308e03402830110834c088418019c808814007a484c087043042a,0x27ca196500a1cc01c611800011b00320e034022034c40840ab0410819c205001f012484cc08e1,0x11c4f851c0a011421ddfdc83c843f0026b450000046000c230428042d0081c08c00d310210410ab8018019a205001f212484c,0x47801c612800011d026b45450b3c1400c20c00870428050c08810d38010819c408818007c8092133412102a,0x1202a27a0a04d68bc00008f940287579087e0000046c09ad1480001192a55fba03f87b000c23102130420460c04c00d3801042ac808814007a484c0874228019,
0x9f286814028780030820450e0034c10c00aa8410819c408801f022804cd8492,0x11c2859e0c03f87b800c40880870128050c208110834c088418019c10410ab202484cf0007,0x310210420870222034c1060067082805001f202484cf042a,0x79087f6000048c000091000012179087e2000046400c8084c0482143801302104b102206001f042402ad08a00670830434,0x24a00e30b00000923c843f30030820860e0034c0490132a00672022007c10c10ab5221021,0x940038c2e007185e000049c0000933cbbc2a0000234195739000c20a0c108804b01210500ab8010819c408213021d809001f0230434,
0x930038c2ba10c11a1480f5400d008404b0428042c404c087012402ac808814007c20c10d38218019,0x93800012400718540000485e421fbbb8631d28050e213daab400c2050d00a0c04821824c08412c809001f0222034e1042067103042a,0x943c843f800250d00a0c04880d320210420670818007c10c10ab9213021,0x24aeefee6de421fdbb8631e28050e41480f5800c2084c108214021c408818007c044c04b402402ac08c10d3a010819,0x7186200004a4009330220434e002ac10a00671022007d8484c20d2,0x1e5de1a80fe1ef00310283400d3041042ac088418019c808801f811330834821,
0x94bce85bc770c6494218240a7ff4581fc2c700302c40410ab012804cd00810d32022007e10600670834821,0xd00880d3101042ac08840670818007c10d2e844c,0x508609128050f2000048400c0482143082804488412033202404801f4222034c40c10ab8418019,0x5067e2a27ca1a4000048800c0448c40a0113202085088412033042402ad08840678818007b0434,0x284304a140287c003101132020848a406001f011402ad08a0066c10d38c08412,0x284304bd05b9fe2820456000048c00c070820860c8084142210480ca80440679012007d08880d3043042a,
0x1421826400c04880d32021042066a014007b042ae4860d3021,0x191c5434a01440002b27d00288a4042c04820d30221060067a014007c40c10ab4c08412,0x2349042ac1082067082406001fa1d4acc,0x4b8d2edd69a5dbac27ca1ba1cb2930000096800012c000025600004a800c4308303201070422042087402042a053012484cc08a4067801c007,0x203e664c07ccc8000026200004c0000097b219a9280f99871607b05e4220205f4b9c00002564fc53e4008930821042d00880870228041c80c0067012484cc50810ab801c007,0x3c20bb2000026600004c9de8f9e3c84404029112800004b000c4088c10a010b0821041d00810a814c08c009019e007001f212484c,
0x9b43136fc000026a00004d1f49cacbd824dd0be973a53bd74400a8288c4084d0081c08c0087801042a0532410819c207001f012484c,0xcc544000013464335244f9437400c40a010b0430021c088810424d0084067202484cc207001f810a814,0xf8735820bd6d200001323eb414a4fc53e800c430820442c8088107010a814c08c009019a484c0874028007e1070,0xd214fc17ada5000026a00004cc000097a05ea4c34bb7584fc53e000c43202130420442c08a0107013002a0534009019a484c087881c007]
def d94:Array ℕ:=#[
0xcc54480001310031022340213041042ac08c009019a484cc207001fa110814,0xf8735860bd6d305f4b9e0031030021c0888107402042a053012484cc207001fa410819,0xc7135c190cd49c5803f88b03d97419f8e800c0850d038010430c808406701220420929213021c50810ab0838007,0xd741a8a4f9439c00009bd8e4255a0cfc7404d68a000e0042c208414304220410c30209019d00810a814c40e001f212484c,0x1128d77d6715e000001387f185bafa3225000e0030d008808414c088114310210410ab0838007c04921332410819,0x27ca1d44f943a400009d000013900302210500878010819d00810ab012484cc20e001f3422041,
0x13bc58c04000004e60bd6d43e8c8948b03d9604d68a800c2081c088414021c408810824e003001f410a814c10e0067202484c,0x1107bdfb4b7fc13e50eb0000274b67abfdfc616ed8e42558b007f004d68a400c40881078008414c10810c301210500ab202484cc20e001f4209019,0xc01e12000004f3a719a40000138000026e0588ec400c0b80c108810430d40810929213021c042a05320210420670838007,0x18e26b8c5803f900380c2042c0824067402203001f202484cc04841402ac50e1,0xb3a3769ec1274be8e3640034021030c4088e002ac205001f2410819c04921330238414,0x27ca1da00004f400e002ad00840670814007c04921333422042c08e1,
0x4fb0e2a25000013d84f1d04fa38d922c01fc800011b003801430122014c40840ab080c007c80921334209019c10e1,0xe8be5d400004fdec12748038c2300301c08840c3040ab8010824067202484cd408801f0838414,0x3082105008702220410c24209019c0492133142042af8007,0x3440fc12a0205a7841764000047000c408810824c20a010414c088418019c10811402ac8492133c00c007,0x29ef09b8626df8f60933800c20a010b0220460052880c007c404c08701210500ab2424841f0019,0x1360031022060c08840c3082805001f2410819a484c087c10a814,
0x9f8a8281fc2d500301212a010819c08811430818007a484c087c00ab3422041,0xc088418019c20a014007a484c0873422042f042a,0x109e3a1b241643d39341fa57fbefc90640c00009f0441ef7240d5b658c31bd4fa34b81a429f7b7f37e04d68bc00c40811830428050c8084107013002a0529213021d0824067880c007,0x179df2e088532005f0b127d7cd5a544f41400c2084c408118304220410c3013002a0534209019a484c087a014007,0x179df2e40cc544800012000310a2050092410a814c20c00c007c10921834221019e844c,0x5067e3f000027e00004f122123a93f150603f85ac54cb37c00c2030c048818320204420529213021c08c009019d40a001f841042a,
0x244fe2c85c3eec54cb37400c202105304204420c2841042ac08c009019c04921835022007e804c,0x38c280030222041093083003001f0418019a484cd40840aba110814,0x1227f1701fc2d800214c048810830c08c00670818007a484c087502042ae9041,0x3d824ec0de59080994f6400c230430021e0412c80821041490824067022c04cd40840aa8818007,0x1aac0d4635589415d88100994f6c00c80420530130024c108810412d40810aa8418019e084c087082c007,0x1ec127782653dc0032020841a1021c10c0067810a814c206001eb01335222024,
0x191337c457620482653dd00301220600528213021c80c0067841042ac20b001f5220424,0x69c2b358e0527057620502397c40032020841053042042ab0024067012c04ce206001f5221021,0x7f0b6400c8082133043001998007e042ad4888087082d041,0x5067e4515d881a08cabc400c0482133042042ac80c00678818007d4821ad041,0x352c43729ab030000050240524fd5e863f2c2265814dc05000c20811830410821c08901040cc04a404b801502ad00820673032007,0xa091502f7581472f65ce5fea2a16b1ded76e00281c209010b0420830e00540ab0229019c40c801f610480c,
0x2af66109b50f310030222060c10900ab0820854086a410819cc04801fc10480c,0x13dc5422cabcfd8a254b8320a74608cabec00c808810412c109012021c40821800cc20c00c007e04540ab4229019,0x1c0f1e5f3c0bd91061147541c91a08cabe80084b01208480c3102046003304240410ab2030007e20540874229019,0x146772c45b90508232afe00304303011832022041a04540ab480c007a9042067920840c,0x15150b491168878ca03710030830021c108112030c04540ab6022007a9042067921040c,0xa8a85aa000050400c1088c20c00c007a04540aaa410819e4848d840c,
0xa57fc0a78abc7400c809012007c40c10ab4228019e302104b0120874,0xc808814b102804cd00820d30424061c08840670830007e042a,0x2059fd9000daf280f99b4000050800c20901832022007c40840ab0430019e0052d04820d3022844c,0x26b4a4000050800c232021052c04c00d304240410ab4022007c40a11338218019,0xc4088c206001f04240410ab2021052c04820d3022844cf0019,0x3201330122034c2052c40840ab4024007e0819c10e1,
0x9f2879940289b0071896000050c00c230221060d00880d304280420678014007c40c10ab212484c,0xa300001450000288000050c00c4304c04841832022007a484c087801402ad08a00670830434,0x27ca1ec500a27800c23020870122034e005001e8410819c40a0133043042ad8092,0x9ad2b800014700320223800d3100ab0814007c04921334221019c10e1,0xc231021060a04500ab042804206702220410d3212484cf0007,0x2a65a0c50b3cc800c4088c808110b0230034c20a014007a484c0878418019d042a,
0xc4021a205001f08204420d30221060067043002ae804cd0492,0xa10c166000051c09ad2a80001442a56014f6093c800c232020450c408818007a484c0870130034e10410ab4228019,0x30810434c40c00aa8814007c10921834221019e844c,0x7908838000051000c20a0c04821424c08412c809001f4222034c40c10ab8418019]
def d95:Array ℕ:=#[
0x790883a000051400c132021310208609302104b012402ad08a00678814007b0434,0xf21107800c0484c1082183202205001e4c08412d08a00670830434e402a,0x3c8441f003202404cc20a001f0120834e1060066c10ab5222021,0x2880d3082406001f012084cc10c10aba00675221021,0x195744800c228814007c109010821c04a013012d8084067103042ae0834,0x50b8f06280513c189bd0800c0488c08a01424c08412c20820d36024007c40c10ab8410819,
0x301220420d3082805001f6021019c10c10ab9213021,0x8aa4cc08810d31028007e1019d8488c20d2,0x51c6ec21671e003f85f0000052000e0310d0021c808810814c0492133043042ac08a4067081c007,0xa516b2495541c942c866ad5ecb3bcc67ac750000292000052000c20c0c08880872020442c0492133141042ad00a4067801c007,0x5309f287d800014b000029207f0be000c430820442c088810414c10c00ab4029019e007001f212484c,0x36ae2c919eb1d400c40c0c10880870820442c80921330229019e007001f410a814,
0x14a00304c408810821c80921330229019c207001fc10a814,0x998ce131607bae833f298aec41b541c9424fc548c00c0884c808110b0130024d00a00669213021c50410ab881c007,0x486121d8b03ddc17d2ef000a2284d00810930230021c0492133081c007c50410aba010819,0x407cce200302d0088a10420669210424c50c00ab081c007e844c,0x77a3eb805222d000c40a0c208110b0230024066410a814d008801f212484ce1070,0x2e70be1d067e5340bd4d64f943ec00c08c00931021041d00810a814c10a010819c8492133881c007,
0xfa4e61800c40a010b402132422041c08c0067081c007a484c087810a814,0x1f4c7c1dcd233440bd4d853bd7ec00c408410821c08a0107402042a0532430019c0492133881c007,0x310c20a0c0884c9042066881c007a484c087c10a814,0xee09ac000029aefa940c00c088109308210420c3801042a0530438019c84921335022007,0x75ad85c000053800a138010430c088808414d40810ab012484cc90420670838007,0x14f0030222050e0019d04840ab0838007a484c0873420442,
0x220f8f93e50ff00380086811402ac04921330838007d08840673422041,0x53f836c33496ece6bcf2f5c544f4b800c088414021c408110824d042a0530438019c8092133880c007,0x29a54cb41000c0888d40810938410430a484c087010a814c80420670838007,0x540008ab8014007c04921334221019cd088c20e1,0x150c90595f4e4d11f920c910135a5700301c4084c10500ab202484cd0824067880c007b8414,0x1532d070030110830c80921330209019d408801f840ab0838414,
0xa8c6f88132c2269608cac4c00c0490033042046004b0820854087801042ad08a40673032007,0x15150ba000c10c8a04540aaa410819c203001f92d840c,0xc80c0c1052a102ac209001f4122034c40a11338218019,0x2a6000054800c10a0c408818007e00500ab4221019c84921330830434,0x54800c23012832014007a484c0874222034c40c10ab8418019,0x54c00c4304c829213021c04841402ad08a00678818007b0434,
0xc208414021c406001f012484cc10c10ab4222034e8019,0x32022007c0492133080d3841402ad0819c40e1,0x81f48c3ed5058000055000e03400872022042c04921330229019c207001f143042a,0x3481bd9eecd0cc7908858000055000c208110b0222041c50c00ab4029019e007001f212484c,0x31422042087202484cc08a4067081c007f042a,0x1557908858859c7b000c40881070830014c10810ab801c007c84921334229019,
0x1a40decc00c408110b0422041c08a4067081c007c8492133c00a814,0x18e3088800c20810938410830c8492132410a814c08e00675022007,0xc208410430c08e0a484c087810a814c90420675022007,0x3412102ac08e00669213021e205001f3420442,0x8ab012484cd08840678814007cd2e1,0x54542ed3bdaf2a0c919b400c10c808412cc0821040ce04540ab4229019c209018007,
0xc20a014007c84921334222034c40c10ab8418019,0xc40a0c10500ab4221019e206001f212484cb0434,0x27ca20c000055800e0042d0088c08a4067081c007c8492133143042a,0xa0cfcbc852997800c40c0c10819042a053212484cd08a4067881c007,0x55c00e0308a207001f212484cc50c10ab4229019,0xc8492133143042ad08a4067881c007]
def d9:Array ℕ:=d90++d91++d92++d93++d94++d95
def b9:Array (List ℕ):=d9.map rB
theorem kd90:d90.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kd91:d91.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kd92:d92.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kd93:d93.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kd94:d94.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kd95:d95.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem k9:d9.all (qk 9 4 344 27 (d9.map rB))=true:=by change d9.all (qk 9 4 344 27 b9)=true;simp only [d9,Array.all_append,kd90,kd91,kd92,kd93,kd94,kd95,Bool.true_and]
theorem p7:0<d7.size:=by decide +kernel
theorem z7:rB d7[(⟨0,p7⟩:Fin d7.size)]=[]:=by decide +kernel
theorem p8:0<d8.size:=by decide +kernel
theorem z8:rB d8[(⟨0,p8⟩:Fin d8.size)]=[]:=by decide +kernel
theorem p9:0<d9.size:=by decide +kernel
theorem z9:rB d9[(⟨0,p9⟩:Fin d9.size)]=[]:=by decide +kernel
theorem s7 (L:Finset (Finset (Fin 7))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=3) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 7,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d7 ⟨0,p7⟩ z7 (cfQ 7 3 14 17 d7 k7) L hs hc hl
theorem s8 (L:Finset (Finset (Fin 8))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=4) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 8,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d8 ⟨0,p8⟩ z8 (cfQ 8 4 59 22 d8 k8) L hs hc hl
theorem s9 (L:Finset (Finset (Fin 9))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=4) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 9,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d9 ⟨0,p9⟩ z9 (cfQ 9 4 344 27 d9 k9) L hs hc hl
end SN
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1.H2 := by
 intro n L hsize hlin hcov _ ⟨b₀,hb₀,hnear⟩;obtain⟨b,j,c⟩:=L.exists_max_image Finset.card ⟨b₀,hb₀⟩;have w:b.card+(Finset.univ\b).card=n:=(by have:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b);rw [Finset.card_univ,Fintype.card_fin] at this;omega);have f:(Finset.univ\b).card<=6:=(by have:=c b₀ hb₀;omega);have x:2<=b.card:=hsize b j
 by_cases o:b.card=2
 {
 exact NB.Wg L b j hsize hlin
  (λa ha _=>le_antisymm ((c a ha).trans (le_of_eq o)) (hsize a ha))}
 by_cases q:(Finset.univ\b).card<=3;{exact NB.Wm L b j hsize hlin hcov c q};have g:4<=(Finset.univ\b).card:=(by omega)
 by_cases s:7<=b.card;{exact LN.Jk L b j hsize hlin hcov g f s}
 by_cases t:b.card=6;{exact LN.Jl L b j hsize hlin hcov g f t}
 by_cases u:b.card=5;{exact LN.Jm L b j hsize hlin hcov g f u}
 by_cases p:b.card=4
 {
 have d:∀a∈L,a.card<=4:=λa ha=>(c a ha).trans (le_of_eq p)
 by_cases m:(Finset.univ\b).card=4;{have i:n=8:=(by omega);subst i;exact SN.s8 L hsize d hlin}
 by_cases l:(Finset.univ\b).card=5;{have h:n=9:=(by omega);subst h;exact SN.s9 L hsize d hlin}
 {have k:(Finset.univ\b).card=6:=(by omega);exact LN.Jw L b j hsize hlin hcov d k p}}
 {
 have v:b.card=3:=(by omega);have e:∀a∈L,a.card<=3:=λa ha=>(c a ha).trans (le_of_eq v)
 by_cases m:(Finset.univ\b).card=4;{have r:n=7:=(by omega);subst r;exact SN.s7 L hsize e hlin}
 by_cases l:(Finset.univ\b).card=5;{have i:n=8:=(by omega);subst i;exact SN.s8 L hsize (λa ha=>(e a ha).trans (by decide)) hlin}
 {have h:n=9:=(by omega);subst h;exact SN.s9 L hsize (λa ha=>(e a ha).trans (by decide)) hlin}}
