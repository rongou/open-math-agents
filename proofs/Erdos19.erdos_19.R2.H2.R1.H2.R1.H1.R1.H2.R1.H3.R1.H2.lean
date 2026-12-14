import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
theorem p8:0<d8.size:=by decide +kernel
theorem z8:rB d8[(⟨0,p8⟩:Fin d8.size)]=[]:=by decide +kernel
theorem s8 (L:Finset (Finset (Fin 8))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=4) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 8,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d8 ⟨0,p8⟩ z8 (cfQ 8 4 59 22 d8 k8) L hs hc hl
end SN

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro L hs hc hl
  exact SN.s8 L hs (λ a ha => (hc a ha).trans (by decide)) hl
