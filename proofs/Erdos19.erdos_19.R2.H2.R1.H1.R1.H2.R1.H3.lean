import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1

/-!
# Reduction `R1` of `Erdos19.erdos_19.R2.H2.R1.H1.R1.H2.R1.H3`

Splits the finite near-block residue into the four possible small orders.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1

/-- The unique seven-vertex case. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 7))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 3) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 7, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The eight-vertex case with maximum block size three. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 8))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 3) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 8, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The eight-vertex case with maximum block size four. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 8))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 8, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The unique nine-vertex case. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 9))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 9, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h7 h83 h84 h9 n L hsize hlin hcov hcrit hnear hcase
  obtain ⟨b₀, hb₀, hb₀near⟩ := hnear
  obtain ⟨b, jb, cmax, g, hc⟩ := hcase
  have w : b.card + (Finset.univ \ b).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have f : (Finset.univ \ b).card ≤ 6 := by
    have hbmax := cmax b₀ hb₀
    omega
  rcases hc with hb3 | h4
  · have d : ∀ a ∈ L, a.card ≤ 3 := λ a ha => (cmax a ha).trans (le_of_eq hb3)
    by_cases m : (Finset.univ \ b).card = 4
    · have r : n = 7 := by omega
      subst r
      exact h7 L hsize d hlin
    · by_cases l : (Finset.univ \ b).card = 5
      · have i : n = 8 := by omega
        subst i
        exact h83 L hsize d hlin
      · have o6 : (Finset.univ \ b).card = 6 := by omega
        have i : n = 9 := by omega
        subst i
        exact h9 L hsize (λ a ha => (d a ha).trans (by decide)) hlin
  · obtain ⟨hb4, outle⟩ := h4
    have d : ∀ a ∈ L, a.card ≤ 4 := λ a ha => (cmax a ha).trans (le_of_eq hb4)
    by_cases m : (Finset.univ \ b).card = 4
    · have i : n = 8 := by omega
      subst i
      exact h84 L hsize d hlin
    · have o5 : (Finset.univ \ b).card = 5 := by omega
      have i : n = 9 := by omega
      subst i
      exact h9 L hsize d hlin

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1

end

/-
Ported direct proof of Erdos19.erdos_19.R2.H2.R1.H1.R1.H2 (d=2; near-block + Konig edge coloring +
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
namespace SN1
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
theorem p7:0<d7.size:=by decide +kernel
theorem z7:rB d7[(⟨0,p7⟩:Fin d7.size)]=[]:=by decide +kernel
theorem s7 (L:Finset (Finset (Fin 7))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=3) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 7,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d7 ⟨0,p7⟩ z7 (cfQ 7 3 14 17 d7 k7) L hs hc hl
end SN1

theorem hyp1 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro L hs hc hl
  exact SN1.s7 L hs hc hl

namespace SN2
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
end SN2

theorem hyp2 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro L hs hc hl
  exact SN2.s8 L hs (λ a ha => (hc a ha).trans (by decide)) hl

namespace SN3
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
end SN3

theorem hyp3 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro L hs hc hl
  exact SN3.s8 L hs hc hl

namespace SN4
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
def g0:Array ℕ:=#[
0x9797843e999088fb7e1125dc8224d9cc449bb5289378a8a8739c25588684acac00959d0f12b3c0ca56789a2c6d7f0990e641322be62645ba94c8b85459ccde133a8da26755914ceac2459f5af133ed4ca67db1a2cfdc8099fbb04b3f8a317895f84fa6e509f813013f117e27e26d94fc4eb462c6ae145f42828c068c51814d2a302ba8c7711c28f007451e08a2a3c1348c7c2be28f895951f13b463e740147cec098fa00633de430a7efec14feef629fe1c953fc49468ae661516bea2a2dbb1545b86468d737151b05caa3613a346e8c0a8dd384d1bbb31a8ad685519748aa33e055468011a950ac552a912aa55428d4b4182a968b1352d66c6aa8d31555394aaaa7aa35575a0aaaed44d55eeb1aaf748555ef926abe938d581b010189b840c55d081be201038b5e2071a9940e363445039e10a6e08214fa4c429fc52853faa88beafc217f43442ff02285fe2488c3c9e2187d19430fb3446243010c48a091893c624fcbb08a2cdc11468d6228d589451ac144aeb56115e5ca22bcf714579fe44b14271162a3ca2c54fa258d0408b1a284963593131a1284637ec88c70d0518e1e1132446c46490928c92328992df82325c71264bdec4ce5c3119cd74a339b6a2675d208cebc4499d8cb133eb08467d7124cfb83899fb90100371840209608048bb1009364a01274a207fd308107351021058a04213220943b881296e502531d104b96040973c2412f19884f93420a10a441429028285408854ad620a9989415341442ab4c10556d890ab036217d09882fb0a505f65510bffd041800a24300b58861e2420c3cc92187e9c431218080035c20024f440051a2800a5488054fe200add94015cb44030601006100900c486203f93880801e501007d102142040429424085c9881284c2025119204a73c40972c080005620004894000a1440060c1000c589001b36200a95080154a4802bd710060c0200000080002048001831000c182000000400d00a00500ac04901800cc088114024c208210430c108810821a104808811c40c002406e002804805c804406003,
0x2509830f8ad8623b6e0c496d0d492d40e925a6c524b4d88a1604195545432b287b5564f73aac9e915593d22319a706643486ac86607590cb62b2196c4672e6eace59d759cb302b39660467d7be6cfac76d9f5841bc2f7067d0010cfbff6d5f7f8cebeff0457dfe08915c741a2f8d1ac5f0e1d8be198b17c33123b74bac76dd5d8edb80b1db70123e19f9c7c27db8f84d073d7601a7eea9acfdc91d9fb8f8b3f71f128ad23ad15985da2b2e0b4565c128d7779d1ae2dba35c3075150bd6a29b6ed453585a8a6b0952a35cea540add4a8003aaa44e7554596eaa8a8180a950605f3d0c0de6ed41bc7ce8378e4506f1c8827aec18535c1a8a6ac1d14d558a29aab105f43ba8be7b5d17cf40a2f9e81061e8f98c3c5db18789064f5d818a2b99a945671d28acb8a5159710aea13a95d365d2ba6a0a574d410b1467996280db2c4ff0663383d4c66a6e98cd385319a708648adccc90fad9921e0333980e6672d16cce5981800000600ffa6a01fc47403f7e2807efc403f98ea07f01740fdf8281fbf0404a2de60942b6c1284c184f6af509ebdba13d761427aec2054b5730a952b6152a00c2fa53985f3e5b0be7a0600035d40000ae800000500000080155fcc02a5ed8054a8301fd9e603f836c07efc18000d7300002b6000000c00c0844c208414022c808810414c10a012011c04c00a012a04420c00cd00900840ac408209009e006006007,
0xfdf820770c4411e253723b88ee476e17c8edb83926f1564f5d810aabe2dd554bfbaaa8bdf555150eacf13598d0a9bb19b47763350bec669c1d9170ab33ab09567db1aacfdd8359fc51abb862087d0dd6efa037ddf400efbe800877e275ad15e2cde2b953bc571e5f8ae3a0f1815d5a3c134ac7c4ed58f9d81b1f400d67b231bcf5e5779ebb2bf3d7601e7f892b516e195a3613ab46e9c368ddd9ad468015a9550ab52d1636a5acda8000008060196e0beafdc17cfef82f9e87071b1ac27ca4dc4f643b89ebc5f13d760e29fd5585fe24a8c3ecd5189141a31278d49ef21b93d837727aeebe4f5d81ca3582b15e7f952c54faa58d1434b1ac9a98e1e153248caa64b8e34c97bda8006e370001aee000057c0000038093a56042132a094c75412e786825e3350a1502a15341542ab6c685581b5002952a015cb540308068062435003080931028042d0090087042045008b02210600630120848053801042804b2022044046c00c00f,
0x101e32efe3bbc8fc7712538ee188f1dc311c3b862353f357fa7bc5bf4f5f04e9ebb03d3d760727aec0d638b0c8c7131318e92fdb19b3246334e18c6a02ed8cd991b19a70b6334e14eef83fddc9ddfbb86e27770c41eee18839dc3106c59ce648b3849916a6fee2b94924571d0c8afed7715ca48e2b8e85c571d0a9f112c93e1f5327cab7dcf5e4249ebb0193dac6ee7af211cf5d80b9ebb01551f9b86a3ed64d4541a1a8a6b1200dfbfc006cdf8000c27000001e00000380000068a16c64142c098288e7ec4f639209ebb0c13f297627b1c8c4f5d8589ebb0a2804ec85006d30a07a7d93d822427aec184f93eec9ec11193d760b27aec1463e1384c7bc6498cdfa1319a71200ac5900152a60037efb00018480000030006cdd8000c230000016000002829077085202c909ed34213d76240158b0802a5490001842000002400853042404108b0820850087402202404b8012030c08811800cc04a01100ac808410819c40c00a007,
0x13cf63007dfc60052a8c0006c1800016b0000026000004946bf20a8d722951ae1a2a3e5ef53ecf60a7d92a94fb22a29fee0f53d7cc0a7aed694f5d8229f44bf59f5efeb3eb1e567d611af2bd105e57414bcae6d179a1b7aeec5305dd8454bbb075177a5c7aee1be05dc31b4bb8621177511fb1f0cff63e13f2c7c268da3613b746e9c4e8ddd9dd4aa85ba968b2752d66eeaa9eadd55da93aabdd7604a490409431481284d1029577a00acb04015354802a551009987a00036040000b480000110044dfa30f47f461e2f28c3c48d2c54fb658d144cb1ac9d992465b325c72664bdeecce6dad99d789333b1976094c76c12e789825e33b0a9a0b6155b64c2ac0dd85f655b0c005261805aec00c08210538018012c80811400cc40a0123402102202708208440470122042093042404102ac00e007,
0x1284d70054aae000005c0006170000016000002a4969b4d46be7628d70d4564f4a29f675b13ec8aa32196d14f5f0589ebb0519cb308b3ebdff67d63cecfac239e579763cae6d47dfe0a2eec4db1dd83aa45f0cd1770dc58ee188523b6e08c7c33ff8f84fcf1f09a3a8d777e51ae2e4a951af952a0592aa913e555166402521d804a13501bc728802b16c0054aa829aab44000616000001417cf42230f47fc61e2f38c3c48e2c519f858a0390c915be1921f6433980f8672d190128b7e0250ae40a96af8152a5902fa53e05f3e640030108b1020442c10a0143082404109302220600532030012033402100ae004801e8211039,
0x496d11c92d417925a6d724de2c6aca1f1d593dd7ab27a5756789c6c86911d90cc17b2196d7645c2c6ce5ce1d9cb3b7b3966176756146cfaf8019f58f433eb0908f89dbf1f3b05e3e801fd1b09dfa374e2f46eecfea5542fd4b4597a96b37f554f57eaaed4bd55eebf187d9be312285c624f1f962a7df2c68a2e58d64fcc9232f992e397325ef7e6736d7ccebc4b99d8cbf0034021022c4082087082042404b2030011033012804402b04240420270222041053801e007,
0xbf53e017d24c02f9e8c12d159702098e003faec007efcc2b9e917000d9e000030c000000c3290597675614ecfb639d9fbb0fb3f8a458f04d491f13b923e760e516e1a4a3613c946e9c72a3401254aa864a968b382ff129061f6720c48a1c2bcff4858a9f90b1a28e18e1e243248cc864b8e7000d0081c0488c408212024e004408818c20a010814c10c00a012c08841c7202400f]
def g1:Array ℕ:=#[
0x19d585333ed8e667eec3ccfe291a3c135347c4ee68f9d83d1f4011a8b70d351b09e6a374e3d46eed1aa3401354aa866a968b3d52d671800e0041d008809012c808211018c204208414c108112022c08840a011c04f0c400f,
0x4294ac006ce98013bea000004603f83e800001100000214f84fd0a2b33e145c893a8b91264f5d8409ef173d3de2e727aec1f4f84fca9ebb07945667aa7aec1d7733bd0f210be1e48393bc90726770c440ee4ef3ddc9de73b8621f7733bcaee18879e4217abb8621d9ebb0393dc4f8e82dc79d067d229ebb0373dac72a7aec0d0013be801fc1f0042949c0852930000020001b39e003673800000f8013be5000003c03f83d400000e93d761c27d63c65355bcca70d9113d761b27c9f944f5d86800000e0013be301fc1e6042948800000d800d9ca0000034000006400c0a9010b8010424c10a012012c208414021c40811800cc04c00a814c808211019d00880c007,
0x53b6470a2220e1d1ccfc3a339387540d6008b18e006ce1c128adf82509a704bc6ac00ac5fc0152b38037f16000187e000009c006ceb0000c3e000004c000009605387e40a64e48190a2b01f2ef203dfd2409dfd587eb3eb0fd3775dd89be3bb076477a4f2aee1b8f1dc31123ba82557dff8eafbfc176a3f37ad47dadda8a836b514d67429077e05202e40a8462a13da6f027aed20517dd510defea21baf740158be002a5640098b2a00030f0000012002205506f34ea0de3974c7c27a98f78dd319bf6a6334e742a68350556da20becad41800a8802b97500610220200fd4042948800c40c008b042805002b4021028c04901080cc208109012c088818414c808211019e00480c007,
0x5202ee09ebb5c1d1a2143a344207468830054adc00000b81285828250b0404a160600a95b40152b6002a56b000005a00000b0000015800002a09428fcc669c9a053274c0a64e880f7f5301efea21fa84748eab5d7760ed2eec1da1dc3114bb862287dfe61d4b59976a3f37b54a8175a8a836d55459d429017485202e809ebb5213d76a04377470d6495d0054ad200a95a0000014800002806f221c5d41174c7c27b1921f75319bf6c672d1d42a5ac585f4a8b00ab01603fb42c00c0841c04a0143801103002b4022024c10c00a012c808112014c40820840cc209001e8418819,
0xa06ec813d76d027aed984f5db2001b3c800000d00000198000032000006200367818e930e800003063501b8c66cd158cd396319a72780f7f5f16a70662b94a0c571d24770c45f3e55c667af220cf5d824a8fcdf1522d23ea2a0db84f5daf144743227b1d044f5d92000002f281ea324f609049ebb1218f84f8320a51e6337edc29077a002b174003012230224044d008109012c108214021c40a01040cc8084067083003001f801a814,
0x31c588a63898e4c78048d8cd9a5319a732636b7c6cfaf86d9f5901b3f8a568b39d1516709ca2dbb91c57294a8ae3a65163478e3e1a0dc7c28038fa00ad3e2262a7c3eb94fa32239ebc8953d760ca7bc671d1aef1ba35c60746eed5aa3f37cd47dae1a8a8373514d684c92337192e3a6339b6dc675e2982a68370556da60becadc1800a9802b97700610260200fdc042949800c048408b101102102b0820450093042204104b80108280534020830033202404801f0238019,
0x638b116c7131cd8f0092319b34b6334e66c6d6f919f5f0e33eb2048b39d1716709ce2dbb92457294b8ae3a6716347923e1a0e47c28049f113173e1f5ce7d19124f5e44b9ebb0673de33928d778e51ae304a8fcdf551f6b8aa2a0dd54535a23248cde64b8e9cce6db799d78a70a9a0de155b69c2fb2b786002a700ae5de018409c0803f7810a527003801234024022033202105002b10208440a3012202404b0410819c203001f0238414,
0x638b118c7498798cd9a631a80de67d7c3acfac29e2ce74645a9c1e8ae529915fdb7a3e1a0ec7c26a79f113193e55c7a7af2264f6b1dea35de3b46b869ea3f37dd4a817aa8a837755459e8c915c819cc0900a96b2017d2a4002ac0800fed10003022078012014d00900840cc80841400ac048811030c204109012c402801f0438819]
def g2:Array ℕ:=#[
0xa9550e752d16aeaa9eb9d55daab3248ce664b8eacce6db999d78ab0a9a0e6155b6ac2fb2b986002ab00ae5e601840ac0803f9810a52b0030820850c408811302120210530110830033042042804a901042402a8408819f8007,
0x29ac39a53556d548025d13d824d27aec6aa0094e9cefd9139def0a01fd79a03f7ed5e6bd5d0000c4d000006aef66cea6db8914db650aa3613fd46e9cda8e4b3254aa87ea968b6d530d392aa9ebe555dab42c54ff258d14c4c9233c992e3b104a63f20973cc42a683c8556db100380c232020811033042406002b02210500871011022c04a010814d003801ec909012,
0x51b09faa374e6546eed6aa5543d54b45b2a96b3b5554f5eaaaed59555eeda2c54ff458d14c8b1acad192467a325c76464bdf68ce6dbd19d78b233b19b4094c7e812e799025e35a0a9a0f4155b6c82ac0ed05f657a0c005641805b6800c08a0053082046004b012205009304208480872010811033102104102a9011022027c00e007,
0x28d84fed1ba735a9550fb52d16d6aa9ebed55dab52c54ffa58d14d4c9233e992e3b5339b6fa675e2d41298fe825cf350a9a0fa155b6d42fb2be86002b50030208414c1082026841801102a500880cc20a011012c408810824c809012007f0438,
0x53556d9593d3a93d76366432deae77f1f1cef6d980fdfb67dfe0ea00000da2f867acdb727c9b6c76746bbc928d7185d4a8da4a9503175548a80b1468f9922b9f04a2e3e152d67c00c230221050c049011022d008109012c40a01040ce006001f2032814c1039,
0xa36140146e9ce2a5544054b45b8aaa7b015576ae0b1540016345383248d0064b8ee0ce6dc019d78b804a64000973ce02a68400556db80becb001800ae000c40a0c08841430820844a2022052600480cc809012007f042402b0410839,
0x146bbc86a546d0d5522a12c51a42648ae84ce605082517210a96b4217d2a8400c108118012c208414022c408810424c04a00500af080cc80901200791039,
0x28d850251ba73ca95510952d16f0b15402163453c3248d0864b8ef0129902025cf3c0a9a108155b6f000c8081033102800ac08901124109012a0860053012105008b0410839f2007]
def g3:Array ℕ:=#[
0x8f04d8d1f13c1a8b70e351b0a0617f898c30fb418af3fe3162a80600242c108808b202044406301300280539212024c20841c7402800f,
0x13594b0073166004f00c02ac1580fe113000007600000e946b9d4a8e45484fb3b229fa12c13d761ca7c28005008850a2b34413d761c3cae9a97977690eec4e45ddfd583b862397733c00ef6e8a1e421883b86238a10bf4f3e2263e7aec1b81287a9026b29000ac64401cc580000039002780001560a007f088000003829ffb4e5009e3c9ebb1b81287a7005631e00000dc00c434020b0420460c2084142c00841203301220420d3801042ac08a011019c809012007,
0x3f83ea13da7743795c605f4ab40be956600001140fe0fa00fe11c01fc23613da7700000220000043000008417d2ac407f08c8000041770c480f608fbdec11f7407cbd780f97ad09e36160bd656bb8623f770c47cf608fb5e4218ac07cbd5770c47a00001000fe0f781fc1ee09ed3ae13da7583795c285f4aad000007e00000f80fe0f680fe11509ed3aa00000f400001e01fc1e709ed39e00000dc00c2081c04a010814c80821431030024e004c08412c10901042ac088418019d00880c007,
0x13c29746b0520f260a41e4a1483c90006cff000004e000009a0000130290791852e8d2000009600367e8290791000004a0000092ee18921dc3123c0b4ace814e23d1724039dc9dfb3b86246a0cfa8d65ce1f6a2a0ea8000048000008e14ba33829078f0a42e0e001b3ec0000118a70da31ded67d319bfaa042951000c230224310220420938010430033012106004b04208480874028019c80c001e811502a,
0x13c1d01fc25a000015400002a010a55b0214ab4003680c006d0100000530027832000014807f09480000517733c30f210ca1dc31285067d479ed63df3d760fc009e0c00fe12800000a05386d1c9f27f793d763f0032024310207082104104b4020821033013002ac10a010819e004801f0222074,
0x9f280593d765b27aecb44f5d9649f280413e500727aecb04f940189ebb2b93d7656001b416000016c00002d0000059001b410003681c00002c000da0600000ae000015a7aec28cf71412a0b7245419f52a7aec24cf6b1f19ebb0824f5d9409f901f15fdd363c3481c642d314ce60568000050003547c0899cd85217070533ec50be955a00000e000c07022834021012c209011021c408810824c80500330420860067801203001ec10a814,
0x27aecbc5355cd4a6ab9a13d765d27aecb89f0a089456697a7aec5700000bc03f84d407f09a000005d00000b8ee67889e42197bb862579ebb0a53dc50528c1f9d5067d4ba8fce453dac7ceaa915893eb20f2c1400c6414ab8009e078232a060a5b95c01560a000c23022404808780180120331020841093012804205304204500ab402203001f2031019,
0x4f5d980a6ab9ba8b916527aecbe9ef183545669827aec5800000c003f84dde483b2800005f772781af210cc1dc312c4f5d8539ee282b416e48e833ea64f5d84b9ed63e84fac840b0500399052af002782008ca81c296e57800003900308e004208414c089010424c04a0143102042ac108218019d003001f2033012]
def g4:Array ℕ:=#[
0x28b916851722cc9f0a08d456699a7aec597920ed0f241d99dccf11bc84333770c4b33dc505a82dc935067d4da9169695150770a70da4010a5480030404b4022030c2042087102044809320208410330228019e006001f013502a,
0x9ebb0a93de09128c1f9e5196ee3a8fce495245b2eaa915993d765427e408857f74f0b0867198f8524321699667302cc00002a001aa44044ce7808e5b8c2907920533ecb0be956600000e800c23202104804a88108210531020841093012406003304204500ab0228044067c00c007,
0x13d761567bc1235183f3ea8fce4b5245b32aa915a13d765527e408c57f74f8c7c292990b4cc3398168000015400d523022673e0a41e4a14cfb302fa55a000003b00302c80901080cc10a0143082106004b102204408682090199203001fc10a814,
0x27b8a0bd19020da91696a4fac85cb0500699052b5002782e08ca834296e5a805582b00320223082804104b1020860a40420840cc088114024c042a052480c007f1019,
0x3678c094279812f1ca8000066001b42a00001940000320000063003678503215441284f142ee99087eb4631009f200000313bd27d07dff96151f9cc6a45a6454541f000000c21508d20437c1418f85280a9a1201591ddc38f527805730f0032014302113082404209304204480c380184120334021019c40c001f012a814,
0x205389e40a65248c33c3501f2ff203dff24796d5a942b125287d729dd89de3bb07a4a00b234ee1b9f1dc3132518285aa802725502c32b6bbe096d8194adc42225b8ab92829079e0520324152783413da7f027aef20c10b5a1d1ed243a64f280158de002a5a428fee3400031f000003215fc65a30f63246213b298f8d0931fb74a6535e24ca931282a68490556dca0becb241800b2802b989006104a0201024042952800c2050c80c0c08a011304220420c31020848093810480c9841402a8408819d00900a007,
0x205389ec0c855280f97fb027804a509edd3bb13bd77a4fa4ee1b9f5dd414953ff8badaec275b87d8e829079e854235209ed3fa145f848746ddd002b1bd0098ba400031f401104918796ba63dfe74ca650e82a68498556dc90becb261800b2402b9898061049020102604295240084b102204408b402402402b012804805304204500a32021042067083003001f821840c,
0x814e27d032154e1fad19bbb13be77a4fa6fbff2cf6a5d548520f3e0a846a621be0cc0158df004c5d306f3566c7162a42a684a855daa40becb28015cc54033e9201008140030410830d00840a012c049011022c80811400cb0024067102804801f8a18414]
def g5:Array ℕ:=#[
0x57d36481ad7790367f38092e4384f940689f95902cc6cc427ca03212ffca98de3c9000006a00000d20942d00bfbeb143f50cc91d573400001a14fec25400a46aa5c808d51f9cd2a540d96839f12aabb5bc000019cd8af7b887c0571afe6fc641b0fcc9df6b054b5b70e3d75c015cc5800c2082107801402402b202104804b02204440c340240210330118814c10c0067102a007,
0x6e04a168a0942d10000036800006c0942c2ac66cdf4000035c0a652a85995810fd43364755cdbbb07a8a5acd3151f9cd6a540d9d5516b00a4064e3592640c90fd4054b5b800308c048212030c089011021c1081143201041402b1030007e0062067402b012,
0x22d4e2cc57f71994260933e55d667b590cd3feb49daeaa43b87a884511d2c89f95191d19c92503d5649f280c987894963de642ca620842a5adc85f4ab900ab07203fb4e400c070824041093022205008720208480534028012032811103002b103002801f8418819,
0x20532965e8b90491d74c923e151ddd83d66877404a5aeac94b9011f6ad0e26d8862a0a406588c15c106b2c320d723470054b58b3c4810ba89b2175de4763a7f88c8090a82a5ade05f659a00ab07804020680082b402402103304204500a3202104104b01208440c30230024067102804801f8818814,
0x2053296c5b776091d74cb23e1521dd83d6cfa3260a5aeacb4b901236a5d55052032d1462ac035961946b91a4002a5ad283a0c05d44d94baef2431c58aa0a96b7c17d2aec02ac1f00fed3b002a0c10480c3402102104b01240440a310204620332014007b00240678a10414,
0x8b538b523aae667cabad52d6699daeaa52288e9686b24cc940f55a2ea0932c7bcca42a5ade805583d00224c40a0123402402102b02204500a30118814b003001f20208440678c10412,
0x102994ba3092a943f50ce91f0a9751f9cdaa5a2f1852032e15186a421bbb386b91a598f8536325c7c6152d6fc38f5db005731e003041202104b022045003301208440c3103002402b4024007a1062067a810414,
0x38000006f6351a6ac7132b58e2c5f45a9c5d8ae530b15c759a7aec31685511fa8a83ee27aed8400c83021431020821c04c00480ce00440674022007c20b4107042046a]
def g6:Array ℕ:=#[
0x22d4e2dc7c26e29f2aeb746b878b6ac4218a23a5b18789c4503d56cb13ff131d26430a5d1b600e2d6c00c80820531030021a04500930228044067400c007e304104b012406a,
0x22b8eb1cf5d86313d76c64f5d98c00c088811030c04821400cc204109012e5021c80c00674028007a046a,
0x80f7fdf16ddd923e1a2e47d0095d103d5da24a2f74959d684f5def1462ac830f4970624f4aacfbcae5a18d7ab6946b4290796005732200288c20840c30224041093042085008740204120331030007e8044067011a814,
0x80f7fe116ddd963e1a2ee881eb0a922dcf5548b3c27aef80a31565187a4bab3ef2c0c85a7399cc0cf0a41e5a015cc8c00c0b0824024c10c00c310208410334021019a205001fa1110129a814,
0x45a9c5e8f84dcd522d340511d2f0c3c4e6320a5a0152d71400d00880c30130012c40821040cc089011021c205001e811a814e9019,
0xe2a40193dd0504fd1db0d6a3e77cb554fc54b1541f16415bd3248d7a094c8ec00c0422053042406002b202080cc20a011011e003801f5221021b2424,
0x564f562e824cc28ec4441628d600038010422c80810480cc209018007d50a0c04ca0930221039,
0x16231200c847403f854800003d000007901fc2a00588c3800003c006423600716fe00001dc07f0a70000076790869af3a1431dc313abbea4347908698ee189d1e421a5bb8627301fc29a0588c3000003a806423401fc29800001d007f0a5800007301fc29400001c800c4088c80821430221041e004c08412c04c00d3402042ac10a010819c209018007]
def g7:Array ℕ:=#[
0x4f5d9f4a013ea141018327aecf84f940aca013e993d767b00000fa00ac75001c5c1800007c001b45600ac74c00003dd085fe79f1139d3d761d8a013e613d7674005639800001d000c4088c08a011380143400841203301208480d32021042067082406001f043042a,
0xa6abab2910f1427aecfca04b8f14566aa27aec7c01fc2acf3a145000003f3bea43c79086a8ee189f2842ff44f889d029ffbca5009f340943f2802b1cd00308e0060d0090c108110b0210434c04500ab2020819c40a001ecc08412,
0x14217fa67c44e8cf5d87929ffbd25009f449ebb3c81287e900563a200001e4008870824060c80821400cc048412012c40811102ac10a010819c088810434f0007,
0x27c44e94f5d87a2804fa44f5d9e80158e9000007a00320c10821431021048a20420d2210480cc08a011019c209018007f042a,
0x1bcaf282fa579068f37003f846403f85680cc4ec04f6a1a0000104026a40000004085f4af001fc2b0000020213c6e3c17acef7b0485ef210d5e03e60bbb8627f0de578e17d2bbc0fe11780fe15709ed42e00001fc00c8310303022134020414c208210424e004c08412c04900ab0428042066881c007,
0x48000008f000011c4f940f49f281e13e503b27ca0724f940e9671587800008d0000118000022c000045000008982f59ee00002209f281b8000087000010c000021400004200000833c55cbe58c2efc9f8a2a000007f03f844800001cc00c2302e00500930420460c40a0107013002a0532021042067402203001e9213021,
0x3f85bc00004b8000096000012a000025007f0b5800009301fc2d403f85a4000049000009184f1ba705eb3edec121d5067d8f80f98453dac8dc3795e585f4af304ca658157a11000c232020450c408410b0222041093801302104b013002a0530420860067402c007,
0x7f0ba000009c0000136000026807f0b8800009901fc2e0f60910800004c407cc2a84f1ba905eb3f1e421b03b862880de579817d2bd00fe11284f6a0d00304c40881830820442e004c08412c04500ab4020819c80c001f022d041]
def g8:Array ℕ:=#[
0x4f05f4b0d01fc2ea000027613c6eac17acfd7b0487af210d9603e612bb8628d00340c4024c80821070122042053801302104b042042ac0884067083c007,
0x1dc314ebd8244480f986301f30ae1bc4193b86299770c526fa31faaf3c4bfe868d0f000013a07f091027b51884f6a2b0fe4c64000026400004983065ea45e4efeb38ac3c00004001fc22709ed41c00001d800a0b4009012c80c005308210410c3022404c0870428042067102206001f811402a,
0x770c53cf609129ec1222c07cc3280f985b0de20c63392acbb8629a770c52afa31fa6833ec8c5803519ed647200002780fe12501fc24509ed46413da8b43f93188aec359000013400002541832f494e1b9113f42a24f940e40000408232a3f0a5b9ce00e2dfc00c1042a80410531020860d0090087202044c04b01210500ab0230024067880c007,
0x1ec1225bd8244684f1bad19c956dec121f5067d9303f849607f09183795eb0aec35b03f847c5386e4c04d48001fc2290abd08c01908d800c808810b0828041053043002104b01210500ab022044c0c340208240679018007,
0x3d8244c7b0488f19c9575ec121fd067d9403f849807f091c5761ae81fc23f29c372800002080fe115000007800301220420c32021041d00a005304204500aac009019c206001f9213021,
0x213c6ec417ad000de57b017d2c00132999055e84a00260c1050c208410821c08881068113012c04c00a814d008209019ec007,
0xa729aaefc000029800005294d577c29aaef65355de957ff9d94d57790000148000028c00005100000a18b920c600002832b3c29548b4faa8a8442000027d0b9ca98ca02bb36a1cfe19f099c00c130124060c408212021c80811080cc20a410412d00880c007e00540ab0230019,
0x1483e0829749880000aa001b4b21483e0400005480000a88169657029c5ee2e48323b93c53770c547419f672cb9c6754542263bdad86633806c00c071020848d00810c00cc089010424c108808412c808410819e00540ab0838007]
def g9:Array ℕ:=#[
0x2907c2052e9330000158003696c2907c180000ab8169659029c5f1dc9e2a3b862a4b2e719f515089cef6b6218ce01c00301c43402202404b08210420c30420819c809012007e00540ab023840c,
0x3b862a88b56c33171d6467b8a34d05b979b2e718d51508780000540a2541914827224fac9a4a6abbc9ded6c6319c03c042962400c4041a404208704208480c30821060d00a00480cc08c009019c808801f811502a,
0xee18aaddc3154c5ab61b8b920c39133acb34309de56e52ba8a843e00002ac0000548a2541b1485cc2a31b2c957ff9da9e832b319c03e042962000c82901800cc04a012012c208110824c40841042ad00880c007c10c00678215021,
0xee18ab1dc315545c75948b9fa753dc51b2833ecd59738c8000015800002a85209ca0a49b3a27d64d85386e68ef6b640553daa00290c08a01230118012c408210424c80c0067400c007a04540ab8c10821,
0x40b4b2d814e2fb172419aa45a7dd4542230a5d25a1483df452173319052fb319c04608e5c80008330122042c088112030d008209019c10c008412c209018007c40841042ae8054,
0x816965d029c5faa45a7e54542240a5d25c1483df8c8297e18ce02400310c0884183402202404b08208410c30430019a404801e540aba11080c,
0x40b4b2f8b8eb2d172419ea45a7e852e92f148272c290b99cc8297e867c26a00308d0021c048818012c08c00c310208410329012007a04540aba410819,
0xb2e71a151508a0ef6b6818ce0280030212030c04901080cc208408412c408810424c1082066811502af8007]
def g10:Array ℕ:=#[
0x58800da60001b4be00002c0006d2f00000af000015c0036974000056d067da29ed64933d76264c85a8619cc0f400310d00a0c0482123800841203320210420670824007c10c10ab0222074,
0x7733cecf210e1b43468a69298fc00278ec03f861967158a2da36fc00310a804104b0821042d00820840cc10c0067202404801f810ab0222074,
0x1dccf3cbc84387770c55f959e16b4315810013c7901fc30e00002bd4f0b2d2cdc9020031028041c20c008412d00810ab012080cc809012007e10420670222074,
0x1e421c43b862b0a0cfb413dac92007f0c400000b029c37404f9412000c830224048087402042aa80420671030007e304104b0120874,
0x2833ed1cf6b24b9ebb1365386e8c9f282593d769b0031022041c108212021c04a00480cc209001f2021042067c00ab0220474,
0x27b59264f5d89c27ca0984f5da7000c8088c109010a210480cc0884067102804801f0820874f042a,
0x1653c23e1b1803659284cae4cfb2e64969db493a8ac125a73ba0b730d429802e95759cd2bfd51b33d7235d3f8c89ebb5714232b33a89ea27869184f157349ec395a000015a006aa6227abb9106109a0be95ea00001ec00c04821430828044c108808412c4084183202400ce00480c007b042a0534209019,
0x1664e47d84942c63929ae0d24e119698c74ee7b8a38d19025da916a064f5dabc9f904ea272a5b487e6e678ab9ad274437801aa9b14a70ce00ac74c00c208414021c048218014c408810824c80c10480ce00480c007c08a0067442402a]
def g11:Array ℕ:=#[
0x16c00002d400005a23060bf4c63adb3dc51ce8c8131548b50927aed604fc8278b937361e2113a3c55cda006aa70299f88000007c00288a08500938018014c048410830c08a00672024007c40c10ab4c08412,
0x16e8b6edf932e1575067da6284656c5c9b9b8f157361ec395c003082106004b8010824c04820c00cc08a0067202404801ec10ab5422021,
0x9ebb5b93e50654b0e3224f5dad7b45ba9a769561edaf9973d762a27bbb3a5159a4427aed62508cac8b937351e1a4663216a2c67303f85217320533f120be95f400001f400c230420850c408811021c04a00480cc088412030e004209019b042a0536024007,
0x9f283313e506327ca0c4ecc661a7b592693f209f3c348ce642d460ce607f8533f150030128014c20821428410819c08900840ce00480c007c40c10ab6422012,
0x2e400005c745fe7174819f2e9268368c1fccd07574eaaa46064fc8284b0502f190b51b0472e62015cd2c00922120330424060c04880c320208410530231021e004209019c20a001f502042a,
0x2e8a6abc8e348a7d746898f460fe6e83aba9d55230929ded74582817c11cb99005586c0038012030c04821800ca202105304240410ab0828007c80c40675220424,
0x31a453fa8acd8b4f5d9675548c34b0869b990b51f003022228212021053042804104b0824007e004209019c04c40ab702040c,
0x2ed45c8e127aecb4a0b730941d5d50a77b5e160a0640472e7000001f800a0860c2081093801042a0530428019c809001f520870133030]
def g12:Array ℕ:=#[
0x14566c727aecb62c21a78642d49000a4042e00410930820821053042042ac08a00670133012dc007,
0xbc813d909107ced1de94163effd0cb2e71e9515093000e034004b1020448093021840cc1042067080c007c80d4c04aa,
0x5eb19a7bc85dec0110b35803c9694087d23884183701c95e00009438012012c08901840cd00840670830007cd08110b012a844,
0x2f800c20c009012d5081c08901840cc808410819e00480c007c04aa,
0xbe0051b9918679d82509de49e7732942b1dd28b3f498cd3de68d2cf2d99ced5b5df1bb6c79a96f4962a00001782a4f1c8747b7531f1a6a0a9a1dc1591f4838f555005736a00302240480932011012e0442053101840cd0084067083003001f042a850,
0x6d0760642d7c2ee9ed9426406ef4a0b76baac185423a90a9a1da1591f4c38f554805736900224c80c0053402400cc208110830c08440671012007e106104b012a850,
0x21774f744028260ac8fa81c7aab000c80c004a8110830c08610334009019c205001f012a844e5048,
0x26006eb1bd4052fefe2b24544d54ff25ec034a05a5c81456677e37697e76d55db3a00340c1082c808102b011202404b02104300338018819c40a801f0835021]
def g13:Array ℕ:=#[
0x17e125c9e5b2d3eeb1bd4019324c2b24544c6aaed9aa08adf21ae87b435fcf7cc9df9a071ec0c003402400cc208111012c088412021c04c002b8018819aa05001f3420841,
0x3002630c831c34b87e6d4f15c831c6cac3705b9508910f817084e73c4c836501a6fc0982f8fe2015cdc400c0430c8090113800900ac108112012c208210414c08c00840ca1062067502a007,
0x26006fb1bd407a61cbbd694e2d86bf9ef193bf3600224b000cc208208702210410c3012a012e0062067202404801f542040a,
0x973d9ac6d9cd69806185a474881ac93e0648802000c20c008412c04820c3202404801f8018819d508102b022b041,
0x1798508648b000c922ae3d590e7fb8c6e2c6b91cf854d0fb00214c10c00840ac044804b0820450c808211019d003001f9018b022b041,
0x859962f0fd44aa49157352d66f41ae4740152d8700092340207201041402b083003001f0418819e4844087012b050,
0xa5acded5545c3800c808111012c048212014c203001f0418819c08ac107d00840a,
0x4f5d8bde4eee857cfe42800c40881130420821c205001f2020412033c0067022d041c046a]
def g14:Array ℕ:=#[
0x342a8bdd4542530031020821c0844067202205001fc10480cc20b4c106a,
0x301208440e3082406001fa40440ad4821032c908814,
0x13bbee0a4070c195725000006301359d40cad40a04d9d1427b52e80000c50000188ee18b0de60ef540a6582770c584000030c09ddf505203820000184000030400c8090c10880870121052c208210434c40c00ab4028019c08811338018007,
0x1359de000019c0000334a014121513cb22a27966500a08ca0141100000cc026b3b40588d8c00006580000ca0000192000032009aceb80000c72859d6403f866800c4308c808410b0420450c088810434c04c00ab8018019d00a001e9213021,
0x1aa000035001c5ed0038bdb00001a6000034800006880000d000717ae000033de421d1bb862ca000018e1480e0800c230128042c08841434022034e004c08412c108218019c809001f103042a,
0x36409acf381359e800001b0000035c00006b3cbbbe0770c5a0f210e9007f0d000fe19b00310c0884c80811330122034e00410ab0418019d00a001f0834821,
0x1e742b6bb862d7777f694f210eaa7c4511016236d00001ae00e652807f0d5140282201fc33a000031000c208418012d0090c408213021c088810434c10a010819c80c001f811402a,
0x7908760f3a15addc316c3bea4937908756ee18b4e84301dcf88a2301fc3600588dac00006c006429301fc356000034ca7ff1d940282303f84ea13da97400c428814021c08a0107013002ac808113012d00820d3082406001f8410819]
def g15:Array ℕ:=#[
0x3c843b179777c8ee18b5284301e00fe1b1026b3c80000350a7ff1e00fe19e003041430122060c208110834a10410ab4028019c80c001f9213021,
0x790874aee18b3407f0d280000cd0eab5f8195725000c808804b1020460c04841402ac10a010819c208210434c089013021f0007,
0xee18b380000670520386002841431020821c08880d32013012c10a010819c209018007f042a,
0x790876a000037400006e00000db00001b5421810e82dcd5140282b27aeda4000033c00c40a01230420860e00210480cc808814007c04901102ad08840670830434,
0x1be0000378a080f213d76dca10c0913e228bca01416002b22800288c808410b801430120834c08a00669018007c40c10ab4c08412,
0xa0141ba7e855527aedbe9f0a295402266a8acdb5a133d7b42fedb4a0141693d76d50056452000034400c04901080cc108804b0221050087102804801f801102ad80820670830434,
0x1c0a3917b93d766f50b11a129ffc9204a211800c20821838010434c042ac10a00672024007d4881b3021,
0xcc5208198a3e00001d200003a00cc51e80000e700001cc00003940cc51d417ad5400001c8000038c00007105f4b5100001c24fc529c00c430222024c20c00870428041d00810a814c808410819c0492133801c007]
def g16:Array ℕ:=#[
0x213c7173d8249680f98faee18b9437961701fc29609ed4fa000039400c23202430422042c08a0052841042a9302104b40208240671030007e0470,
0x213c717c17ad577b0492ef210efe03e63fbb862e70de585e17d2d5c0fe14b80fe1bf09ed4fe000039c00c1090c408410821c08a0107202044c04b013002a0534020824067881c007,
0x20bd6acc3136b1790878017d2d643c6a5880fe1c0003402232021041c04a010814c10810aac009019c207001f9213021,
0x9f284f93e50a027ca13c00003c000007780000ee00001da4f9427000007600000eb00001d404d675c00c830220450e002105304220420c34009019c40841042ac04921330838007,
0x13e50a427ca14a00003d400007a00000f327ca14400003c800007880000c800380d0014c408810b01210500ab0209019c203001f202484cc10e1,
0xf6e483193c9063098e2698b1c4d2a6389a44c8668fe03e644c07cc828b0075516079de833ef580000f100001d42bb0ecc9f284913f14af00001c407f09fc00c2084c08c00c32020450c048810824d00a00678018007a484c087141042a,
0xf7cb4c38e9f0a2cde421e1d2bfdafa0cfbd600003acf1576393e509300001c6000032400c0a8410b04220410c31030024d00810a814e0060067082805001f212484c,
0x3e400007c2ce8d8f59c56e8f609279f47189be8c84500001e400003b05761da94ef58700001c8f6091e800a131028041e0060c088814021d00810a814c20c00c007c9042067012484c]
def g17:Array ℕ:=#[
0x3ec00007d2ce8d9459c56f509e38f20bd6b100000f300001da78abb209f8a5801fc2800030221050c208110b013002ad00a00678018007a484c0873422041,
0x4278e4600001fc00003f400007e61c53ff7040e1f09e38f213c71bbe8e313a57fb5f1600ea800007a00000ef15d876458c309ca77ac58198a3a84f1c26000032c00c231030024c10811830121030e00410a814c808814007a484c0874228019,
0x10200002020000403a2f94f80000ff704e7c8f609279e421e180000f500001e0913f7709f284b13f14b203f85020588d8c00b030420460c08880870824824e00410a814c808410819c044c0c35028007,
0x9f285693e50b059c570101f32085761db1630c2529deb1404d676800c40c00870228014c208410430e004209019c10811402ac04921336022007,
0x13e50ae27ca16301f32249f284c00000cc0030830030c088805304204500ab80108240671028007a484cd8484,
0x16746cf13e50b259c57022bb0ee49f284c93f14b4002c0087042830820442093801042a0530221019c04921337022007,
0x1f44f942a000007c00000f7e48318458c30989f8a5a8198a3e03f850a000033400c08880870128042053082045009310210410ab0418019c8092133c00c007,
0x3ec9f285480000f9e48319258c30a40cc52080000ce00221c408418304220420c30209019c20a014007c8092133c10a814]
def g18:Array ℕ:=#[
0x7b01359de002840c31022041c204208414c082406704204500ab012484cf8007,
0xcfa801603e64e00001040000206f609282833efa06f2c3815d87780994e1c00c10821830130014c088810424c808410819e004c08412d40810ab082c007,
0x41c00008300001057b0494b419f7e82fa5ae82653880030420860c04c0053202044ca10410ab8009019c20b001f5222021,
0x1fc3b80000414000081c3788a87b0495fbab6cb32291ce87f269804ca71614cfd6800c20410934020814c10c008412c808410819e04500ab102206001f022c04c,
0x7f0ef3d824b4000020d01f32724ce67c4c974e0c899b4d8d3b3383f934b0aec3be04ca71a157a29400c205008701220420531020860c808113012c08c009019e10410ab402c007,
0x1fc3bed39d874000083b3ea00586f114b19c9735a70aa7e38144b67c7e6f91efd8c3f934b8aec3bf0472ee614cfd6c00c10500871020841d008109012c04c00a814c808410819c08b01338818007,
0x7b04961419f80203e64c4f6b2a804ca714157a28800a0b0820450c102104b0210424c808410819c408818007c04b0133c00a814,
0x7b0496501f32667b59548533f5c0030820821053041402ac408818007c808410819c08b0133c109012]
def g19:Array ℕ:=#[
0x4240000843c843cb0be96c607f0a1800c0482133042042ac80c00678018007d4888087082d041,
0x7b0496c000042203e64ec3788a9d0d1af41fc9a740fe14404f6a6f003043030818012c408213021c80420674022007e04500ab022d041,
0x1fc3c2f6092dc000084c07cc9f86f114d19c973b2ba936686ef940fe4d382bb0f10392be00626ed80030230021c808110b0113012c40410ab04208600678814007d00b4,
0x79087a4ee18be83ade93865c97f0030420821c408110b0218019c808814007c044c04bc00ab082d041,
0x770c5f613da9c400c108214021c804c04b02067102206001f082d042f042a,
0x86f1154fa3218af3c4f8e868d8100340c8082053042204208710210410ab0209019e044c04b083c007,
0x24d178b4c9e1bea71bbfd95d49daf3cbb3686ef9e003202131020b402070213021c042a0530410819e204109012bc007,
0x29aafc641c213d5f23ff8a509e200002167558c9cb9acfd4aa8ce70000215996505ecb9c9fd4542943bdae420c917e400c2081d0021c108210430c809010b8018012033011502ac08a40671032007]
def g20:Array ℕ:=#[
0x27b8a6a14d57e40000218173a4ef833ba83526df06aa79e56e4ace2415a4548038d8abd97a400004290b9ce00ca032836a1dc419f0b2800c04821830224048087042204104b3020442033801502ad00a40670830007,
0x814e3cc0000438000086c82b48aa57fb676e9c6dcb9acfd0ca032336a1dce08caaac00c130830012e00410c301208600331022021c809012007a04540ab4229019,
0x10f9956418ac18710a6abf35b92b38a33b8cd65ce498e277380b72056320a6ad038339000c1302220410c31030021c04901080cc8082066811502ae006001f4829012,
0x1101588d7ad765091b126c029d53fea916ac15150a1ceab193a1739ba194064c6d43b9800c108112301220420c30224021033082904104b801502ac40c001f6020819,
0x11129aafd05355f9d57ffd6d48b565a8a8518000042d0b9cde9b50ee90028110b103000cc108212030c209001f801502ac08a40676122012,
0xb9d277959e322a45ab8545429536a1dca19f0b34008330112012c108210430c209010821c408818007c08a40672020454f002a,
0x219522d5c6a2a14b190535800290183200480cc108810830c404801f08208540870229019f042a,
0x4f714d4cacf195522d5c8c829ac8232ab100241c809010b042046004b1020821033011502ac08a4067c80c007]
def g21:Array ℕ:=#[
0x255411b4be5996c69f20d956d7facb9c9bd45428f3bdae56633820c00d008804b100840cc108210430c089012024c808410819c20e001f811502a,
0x537af8597ce629c3a5e138d57c06cbb818a8a8520633821000d0088c408410821c208109012e08410c00cc809012007c04540ab0438019,
0x20538f445cfdae7727981419f83acb9c9d1ded72d002821234020430c089010424c8042067011502ac40e001f8c08412,
0x45ab6889ee29af9a186b6a2a14898ce08a0032024048c400cc208410b402203001f8209019c04540ab0438412,
0x20538f4bb93cc1b2e727677b5ccc00c809090830d008209019c404801f011502ae3012c08e1,
0x63007384cfb3c0000044893a8e2125a79ca57fb795d3fa74f1576a1ec39c5003102830124048e00210480cc808801f043042ad08840670820874,
0x24f7d399a5cf1b593a5499cc1610034024304220420872030412033102804801f012102ae0819c2074,
0x2647f3824b4f39c72c8bf4315ba9e2aed200340c20820870128012033202404801f8410819c40c10ab0222074]
def g22:Array ℕ:=#[
0x895067e119ed6570642d5ec00a830120848c80420674024007c40c10ab8c08412c0874,
0x315a0e06300738c69d9cd94c42d8c85abe99cc16500290d0082c404203302067082102104b043042ae804801f0122074,
0x574feaa3d873a513d5fa883088905f4b660030420860c04841230814007a204408412b042a0534209019ec00c,
0x12744708a538d90030121060c20420530222050086c10480ca0824067440abb012007,
0x28cb7d495fde0100356120000378009830128050c808410819a203001ec10a814e4824d3021,
0x34377d31e211ae3216b14012f47c299fc100000df003102229010821c048418012c0824066c10a814e805001f4c20830,
0x14cfe0c00c048410b02220500928218019b042a0534c08412ec007,
0xc85ac499cc171002120330122030c209010824c088418019b042ae804801f5420821]
def g23:Array ℕ:=#[
0x2aa91b9990b58b0472f46015cea8009830120830c109012021c208110824e8012032410a814c08c40675022007,
0x15548dd4c85ac680573ac00260c108212030c209010824c08c406750220079042a053a10480c,
0xaaa46f0015633800c209010424c108218019a203001ec40aba112014d480c,
0xe0002410ab0420819c209018007e8414d4824b3030,
0xc31a4f38c770a74fd910ecd54b1e74d253bd40dc400d0012e04420c3101840cc08240672012007c20d4c10aa,
0x84184501c95fc000a43021400c90819c208418412f0007cd081123012a844,
0xe044809012c08901840cc808410819c20c00c007d50aa,
0x555db9a3277f421c7b1e400c2302a40440840aa1062066a814007f04120333420848]
def g24:Array ℕ:=#[
0xa86d5fbcc8325474d45eb1fb81582f90ba015cf7400c0821c209010424c808212014c04c00480ca04440c00ae1062067502a007,
0x78491b04c8cb614cfe6c009e6d85f4b8301fc3d6000044c00c40c0c10a014b202404cc0888187012102ad00820670820434e0007,
0x116007183a0036b140159368000115026b448000045000c432024041c04880d3402102ac108218019c20c001f8014b022844c,
0xa5bb0e0036b1c27b557800011700310c2007c108814b402102ac80901330120834e0019c08e1,
0x3cc1e3e027787c000044c00c10901830821052c088810434c408213021d00a00672030007e042a,
0xee18c5de60f1ec0a65d5770c62a000045c09de1e85203d5000022a03f87ac00c4304243202044ca20410d30821052087013002ad00a001f8218019,
0x30422052c08c00d310210410ab4020819c209018007e844c,
0x140287227ca192500a1c400008d0038c210000232000046000c4308e03402830110834c088418019c808814007a484c087043042a]
def g25:Array ℕ:=#[
0x27ca196500a1cc01c611800011b00320e034022034c40840ab0410819c205001f012484cc08e1,
0x11c4f851c0a011421ddfdc83c843f0026b450000046000c230428042d0081c08c00d310210410ab8018019a205001f212484c,
0x47801c612800011d026b45450b3c1400c20c00870428050c08810d38010819c408818007c8092133412102a,
0x1202a27a0a04d68bc00008f940287579087e0000046c09ad1480001192a55fba03f87b000c23102130420460c04c00d3801042ac808814007a484c0874228019,
0x9f286814028780030820450e0034c10c00aa8410819c408801f022804cd8492,
0x11c2859e0c03f87b800c40880870128050c208110834c088418019c10410ab202484cf0007,
0x310210420870222034c1060067082805001f202484cf042a,
0x79087f6000048c000091000012179087e2000046400c8084c0482143801302104b102206001f042402ad08a00670830434]
def g26:Array ℕ:=#[
0x24a00e30b00000923c843f30030820860e0034c0490132a00672022007c10c10ab5221021,
0x940038c2e007185e000049c0000933cbbc2a0000234195739000c20a0c108804b01210500ab8010819c408213021d809001f0230434,
0x930038c2ba10c11a1480f5400d008404b0428042c404c087012402ac808814007c20c10d38218019,
0x93800012400718540000485e421fbbb8631d28050e213daab400c2050d00a0c04821824c08412c809001f0222034e1042067103042a,
0x943c843f800250d00a0c04880d320210420670818007c10c10ab9213021,
0x24aeefee6de421fdbb8631e28050e41480f5800c2084c108214021c408818007c044c04b402402ac08c10d3a010819,
0x7186200004a4009330220434e002ac10a00671022007d8484c20d2,
0x1e5de1a80fe1ef00310283400d3041042ac088418019c808801f811330834821]
def g27:Array ℕ:=#[
0x94bce85bc770c6494218240a7ff4581fc2c700302c40410ab012804cd00810d32022007e10600670834821,
0xd00880d3101042ac08840670818007c10d2e844c,
0x508609128050f2000048400c0482143082804488412033202404801f4222034c40c10ab8418019,
0x5067e2a27ca1a4000048800c0448c40a0113202085088412033042402ad08840678818007b0434,
0x284304a140287c003101132020848a406001f011402ad08a0066c10d38c08412,
0x284304bd05b9fe2820456000048c00c070820860c8084142210480ca80440679012007d08880d3043042a,
0x1421826400c04880d32021042066a014007b042ae4860d3021,
0x191c5434a01440002b27d00288a4042c04820d30221060067a014007c40c10ab4c08412]
def g28:Array ℕ:=#[
0x2349042ac1082067082406001fa1d4acc,
0x4b8d2edd69a5dbac27ca1ba1cb2930000096800012c000025600004a800c4308303201070422042087402042a053012484cc08a4067801c007,
0x203e664c07ccc8000026200004c0000097b219a9280f99871607b05e4220205f4b9c00002564fc53e4008930821042d00880870228041c80c0067012484cc50810ab801c007,
0x3c20bb2000026600004c9de8f9e3c84404029112800004b000c4088c10a010b0821041d00810a814c08c009019e007001f212484c,
0x9b43136fc000026a00004d1f49cacbd824dd0be973a53bd74400a8288c4084d0081c08c0087801042a0532410819c207001f012484c,
0xcc544000013464335244f9437400c40a010b0430021c088810424d0084067202484cc207001f810a814,
0xf8735820bd6d200001323eb414a4fc53e800c430820442c8088107010a814c08c009019a484c0874028007e1070,
0xd214fc17ada5000026a00004cc000097a05ea4c34bb7584fc53e000c43202130420442c08a0107013002a0534009019a484c087881c007]
def g29:Array ℕ:=#[
0xcc54480001310031022340213041042ac08c009019a484cc207001fa110814,
0xf8735860bd6d305f4b9e0031030021c0888107402042a053012484cc207001fa410819,
0xc7135c190cd49c5803f88b03d97419f8e800c0850d038010430c808406701220420929213021c50810ab0838007,
0xd741a8a4f9439c00009bd8e4255a0cfc7404d68a000e0042c208414304220410c30209019d00810a814c40e001f212484c,
0x1128d77d6715e000001387f185bafa3225000e0030d008808414c088114310210410ab0838007c04921332410819,
0x27ca1d44f943a400009d000013900302210500878010819d00810ab012484cc20e001f3422041,
0x13bc58c04000004e60bd6d43e8c8948b03d9604d68a800c2081c088414021c408810824e003001f410a814c10e0067202484c,
0x1107bdfb4b7fc13e50eb0000274b67abfdfc616ed8e42558b007f004d68a400c40881078008414c10810c301210500ab202484cc20e001f4209019]
def g30:Array ℕ:=#[
0xc01e12000004f3a719a40000138000026e0588ec400c0b80c108810430d40810929213021c042a05320210420670838007,
0x18e26b8c5803f900380c2042c0824067402203001f202484cc04841402ac50e1,
0xb3a3769ec1274be8e3640034021030c4088e002ac205001f2410819c04921330238414,
0x27ca1da00004f400e002ad00840670814007c04921333422042c08e1,
0x4fb0e2a25000013d84f1d04fa38d922c01fc800011b003801430122014c40840ab080c007c80921334209019c10e1,
0xe8be5d400004fdec12748038c2300301c08840c3040ab8010824067202484cd408801f0838414,
0x3082105008702220410c24209019c0492133142042af8007,
0x3440fc12a0205a7841764000047000c408810824c20a010414c088418019c10811402ac8492133c00c007]
def g31:Array ℕ:=#[
0x29ef09b8626df8f60933800c20a010b0220460052880c007c404c08701210500ab2424841f0019,
0x1360031022060c08840c3082805001f2410819a484c087c10a814,
0x9f8a8281fc2d500301212a010819c08811430818007a484c087c00ab3422041,
0xc088418019c20a014007a484c0873422042f042a,
0x109e3a1b241643d39341fa57fbefc90640c00009f0441ef7240d5b658c31bd4fa34b81a429f7b7f37e04d68bc00c40811830428050c8084107013002a0529213021d0824067880c007,
0x179df2e088532005f0b127d7cd5a544f41400c2084c408118304220410c3013002a0534209019a484c087a014007,
0x179df2e40cc544800012000310a2050092410a814c20c00c007c10921834221019e844c,
0x5067e3f000027e00004f122123a93f150603f85ac54cb37c00c2030c048818320204420529213021c08c009019d40a001f841042a]
def g32:Array ℕ:=#[
0x244fe2c85c3eec54cb37400c202105304204420c2841042ac08c009019c04921835022007e804c,
0x38c280030222041093083003001f0418019a484cd40840aba110814,
0x1227f1701fc2d800214c048810830c08c00670818007a484c087502042ae9041,
0x3d824ec0de59080994f6400c230430021e0412c80821041490824067022c04cd40840aa8818007,
0x1aac0d4635589415d88100994f6c00c80420530130024c108810412d40810aa8418019e084c087082c007,
0x1ec127782653dc0032020841a1021c10c0067810a814c206001eb01335222024,
0x191337c457620482653dd00301220600528213021c80c0067841042ac20b001f5220424,
0x69c2b358e0527057620502397c40032020841053042042ab0024067012c04ce206001f5221021]
def g33:Array ℕ:=#[
0x7f0b6400c8082133043001998007e042ad4888087082d041,
0x5067e4515d881a08cabc400c0482133042042ac80c00678818007d4821ad041,
0x352c43729ab030000050240524fd5e863f2c2265814dc05000c20811830410821c08901040cc04a404b801502ad00820673032007,
0xa091502f7581472f65ce5fea2a16b1ded76e00281c209010b0420830e00540ab0229019c40c801f610480c,
0x2af66109b50f310030222060c10900ab0820854086a410819cc04801fc10480c,
0x13dc5422cabcfd8a254b8320a74608cabec00c808810412c109012021c40821800cc20c00c007e04540ab4229019,
0x1c0f1e5f3c0bd91061147541c91a08cabe80084b01208480c3102046003304240410ab2030007e20540874229019,
0x146772c45b90508232afe00304303011832022041a04540ab480c007a9042067920840c]
def g34:Array ℕ:=#[
0x15150b491168878ca03710030830021c108112030c04540ab6022007a9042067921040c,
0xa8a85aa000050400c1088c20c00c007a04540aaa410819e4848d840c,
0xa57fc0a78abc7400c809012007c40c10ab4228019e302104b0120874,
0xc808814b102804cd00820d30424061c08840670830007e042a,
0x2059fd9000daf280f99b4000050800c20901832022007c40840ab0430019e0052d04820d3022844c,
0x26b4a4000050800c232021052c04c00d304240410ab4022007c40a11338218019,
0xc4088c206001f04240410ab2021052c04820d3022844cf0019,
0x3201330122034c2052c40840ab4024007e0819c10e1]
def g35:Array ℕ:=#[
0x9f2879940289b0071896000050c00c230221060d00880d304280420678014007c40c10ab212484c,
0xa300001450000288000050c00c4304c04841832022007a484c087801402ad08a00670830434,
0x27ca1ec500a27800c23020870122034e005001e8410819c40a0133043042ad8092,
0x9ad2b800014700320223800d3100ab0814007c04921334221019c10e1,
0xc231021060a04500ab042804206702220410d3212484cf0007,
0x2a65a0c50b3cc800c4088c808110b0230034c20a014007a484c0878418019d042a,
0xc4021a205001f08204420d30221060067043002ae804cd0492,
0xa10c166000051c09ad2a80001442a56014f6093c800c232020450c408818007a484c0870130034e10410ab4228019]
def g36:Array ℕ:=#[
0x30810434c40c00aa8814007c10921834221019e844c,
0x7908838000051000c20a0c04821424c08412c809001f4222034c40c10ab8418019,
0x790883a000051400c132021310208609302104b012402ad08a00678814007b0434,
0xf21107800c0484c1082183202205001e4c08412d08a00670830434e402a,
0x3c8441f003202404cc20a001f0120834e1060066c10ab5222021,
0x2880d3082406001f012084cc10c10aba00675221021,
0x195744800c228814007c109010821c04a013012d8084067103042ae0834,
0x50b8f06280513c189bd0800c0488c08a01424c08412c20820d36024007c40c10ab8410819]
def g37:Array ℕ:=#[
0x301220420d3082805001f6021019c10c10ab9213021,
0x8aa4cc08810d31028007e1019d8488c20d2,
0x51c6ec21671e003f85f0000052000e0310d0021c808810814c0492133043042ac08a4067081c007,
0xa516b2495541c942c866ad5ecb3bcc67ac750000292000052000c20c0c08880872020442c0492133141042ad00a4067801c007,
0x5309f287d800014b000029207f0be000c430820442c088810414c10c00ab4029019e007001f212484c,
0x36ae2c919eb1d400c40c0c10880870820442c80921330229019e007001f410a814,
0x14a00304c408810821c80921330229019c207001fc10a814,
0x998ce131607bae833f298aec41b541c9424fc548c00c0884c808110b0130024d00a00669213021c50410ab881c007]
def g38:Array ℕ:=#[
0x486121d8b03ddc17d2ef000a2284d00810930230021c0492133081c007c50410aba010819,
0x407cce200302d0088a10420669210424c50c00ab081c007e844c,
0x77a3eb805222d000c40a0c208110b0230024066410a814d008801f212484ce1070,
0x2e70be1d067e5340bd4d64f943ec00c08c00931021041d00810a814c10a010819c8492133881c007,
0xfa4e61800c40a010b402132422041c08c0067081c007a484c087810a814,
0x1f4c7c1dcd233440bd4d853bd7ec00c408410821c08a0107402042a0532430019c0492133881c007,
0x310c20a0c0884c9042066881c007a484c087c10a814,
0xee09ac000029aefa940c00c088109308210420c3801042a0530438019c84921335022007]
def g39:Array ℕ:=#[
0x75ad85c000053800a138010430c088808414d40810ab012484cc90420670838007,
0x14f0030222050e0019d04840ab0838007a484c0873420442,
0x220f8f93e50ff00380086811402ac04921330838007d08840673422041,
0x53f836c33496ece6bcf2f5c544f4b800c088414021c408110824d042a0530438019c8092133880c007,
0x29a54cb41000c0888d40810938410430a484c087010a814c80420670838007,
0x540008ab8014007c04921334221019cd088c20e1,
0x150c90595f4e4d11f920c910135a5700301c4084c10500ab202484cd0824067880c007b8414,
0x1532d070030110830c80921330209019d408801f840ab0838414]
def g40:Array ℕ:=#[
0xa8c6f88132c2269608cac4c00c0490033042046004b0820854087801042ad08a40673032007,
0x15150ba000c10c8a04540aaa410819c203001f92d840c,
0xc80c0c1052a102ac209001f4122034c40a11338218019,
0x2a6000054800c10a0c408818007e00500ab4221019c84921330830434,
0x54800c23012832014007a484c0874222034c40c10ab8418019,
0x54c00c4304c829213021c04841402ad08a00678818007b0434,
0xc208414021c406001f012484cc10c10ab4222034e8019,
0x32022007c0492133080d3841402ad0819c40e1]
def g41:Array ℕ:=#[
0x81f48c3ed5058000055000e03400872022042c04921330229019c207001f143042a,
0x3481bd9eecd0cc7908858000055000c208110b0222041c50c00ab4029019e007001f212484c,
0x31422042087202484cc08a4067081c007f042a,
0x1557908858859c7b000c40881070830014c10810ab801c007c84921334229019,
0x1a40decc00c408110b0422041c08a4067081c007c8492133c00a814,
0x18e3088800c20810938410830c8492132410a814c08e00675022007,
0xc208410430c08e0a484c087810a814c90420675022007,
0x3412102ac08e00669213021e205001f3420442]
def g42:Array ℕ:=#[
0x8ab012484cd08840678814007cd2e1,
0x54542ed3bdaf2a0c919b400c10c808412cc0821040ce04540ab4229019c209018007,
0xc20a014007c84921334222034c40c10ab8418019,
0xc40a0c10500ab4221019e206001f212484cb0434,
0x27ca20c000055800e0042d0088c08a4067081c007c8492133143042a,
0xa0cfcbc852997800c40c0c10819042a053212484cd08a4067881c007,
0x55c00e0308a207001f212484cc50c10ab4229019,
0xc8492133143042ad08a4067881c007]
def d9:Array ℕ:=g0++g1++g2++g3++g4++g5++g6++g7++g8++g9++g10++g11++g12++g13++g14++g15++g16++g17++g18++g19++g20++g21++g22++g23++g24++g25++g26++g27++g28++g29++g30++g31++g32++g33++g34++g35++g36++g37++g38++g39++g40++g41++g42
def b9:Array (List ℕ):=d9.map rB
theorem kg0:g0.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg1:g1.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg2:g2.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg3:g3.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg4:g4.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg5:g5.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg6:g6.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg7:g7.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg8:g8.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg9:g9.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg10:g10.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg11:g11.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg12:g12.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg13:g13.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg14:g14.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg15:g15.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg16:g16.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg17:g17.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg18:g18.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg19:g19.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg20:g20.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg21:g21.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg22:g22.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg23:g23.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg24:g24.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg25:g25.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg26:g26.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg27:g27.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg28:g28.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg29:g29.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg30:g30.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg31:g31.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg32:g32.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg33:g33.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg34:g34.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg35:g35.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg36:g36.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg37:g37.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg38:g38.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg39:g39.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg40:g40.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg41:g41.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem kg42:g42.all (qk 9 4 344 27 b9)=true:=by decide +kernel
theorem k9:d9.all (qk 9 4 344 27 (d9.map rB))=true:=by change d9.all (qk 9 4 344 27 b9)=true;simp only [d9,Array.all_append,kg0,kg1,kg2,kg3,kg4,kg5,kg6,kg7,kg8,kg9,kg10,kg11,kg12,kg13,kg14,kg15,kg16,kg17,kg18,kg19,kg20,kg21,kg22,kg23,kg24,kg25,kg26,kg27,kg28,kg29,kg30,kg31,kg32,kg33,kg34,kg35,kg36,kg37,kg38,kg39,kg40,kg41,kg42,Bool.true_and]
theorem p9:0<d9.size:=by decide +kernel
theorem z9:rB d9[(⟨0,p9⟩:Fin d9.size)]=[]:=by decide +kernel
theorem s9 (L:Finset (Finset (Fin 9))) (hs:∀a∈L,2<=#a) (hc:∀a∈L,#a<=4) (hl:∀a∈L,∀d∈L,a≠d->#(a∩d)<=1):
 ∃f:L->Fin 9,∀A B:L,A≠B->(A.1∩B.1).Nonempty->f A≠f B:=sC (by decide) d9 ⟨0,p9⟩ z9 (cfQ 9 4 344 27 d9 k9) L hs hc hl
end SN4

theorem hyp4 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro L hs hc hl
  exact SN4.s9 L hs hc hl

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H2_R1_H3_R1.main hyp1 hyp2 hyp3 hyp4
