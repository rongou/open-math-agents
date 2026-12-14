import OMAStatements.S_oeis_a344717
-- Credit: @FahadSirafy
-- AI assistance: OpenAI ChatGPT and Codex
-- Builds on A344228 by Fahad Sirafy. Statement by SpicyTrading.
open _root_ renaming And.intro->zA,And.right->zB,Bool->zC,CoxeterMatrix.B->zX,Decidable->z3,DecidableEq->z4,Derivation.leibniz->z5,Disjoint->z6,Eq.trans->z7,Equiv.Perm.mul_apply->z9,False->wJ,False.elim->wK,Fin->wL,Finite->wU,Finite.injective_iff_surjective->wV,Finite.of_injective->wW,Finset->wX,Finset.Nat.sum_antidiagonal_eq_sum_range_succ->w1,Fintype->jE,Iff.rfl->jR,Iff.trans->jS,IsEmpty->jT,List->jU,List.Nodup.getEquiv->jV,Nat->vK,Nat.succ.inj->yE,Ne.symm->yM,Nonempty->yN,Or.inl->yO,Or.inr->yP,PartialOrder->yQ,PartialOrder.lift->yR,Prod.ext->y2,Prod.fst->y3,Prod.mk.inj->y4,Prod.mk.injEq->y5,Prod.snd->y6,Rat->y7,Relation.ReflTransGen->y8,Relation.TransGen->y9,Set->xA,Set.Subset.antisymm->xB,StrictMono->xJ,Subsingleton->xK,True->xO
open _root_ renaming Unique->xP,Unit->xQ,add_assoc->xR,add_comm->xS,add_mul->xT,add_right_cancel->xU,add_sub_add_right_eq_sub->xV,add_zero->xW,and_comm->xX,and_congr->xY,and_congr_left->xZ,and_congr_right->x0,and_iff_right->x1,and_true->x2,apply_covBy_apply_iff->x3,catalan->x4,congrArg->x5,congrArg₂->x6,congrFun->x7,decide_eq_true_eq->x8,dif_neg->x9,dif_pos->tA,eq_div_iff->tB,eq_or_lt_of_le->tC,exists_congr->tD,false_or->tE,forall_congr'->tF,if_false->tG,if_neg->tH,if_pos->tI,if_true->tJ,iff_false_left->tK,iff_of_eq->tL,iff_of_false->tM,iff_of_true->tN,imp_congr_right->tO,imp_self->tP,inv_mul_eq_one->tQ,le_antisymm->tR,le_min_iff->tS,le_of_not_gt->tT,le_or_gt->tU,le_refl->tV,le_rfl->tW,le_total->tX
open _root_ renaming le_trans->tY,lt_irrefl->tZ,lt_of_le_of_lt->t0,lt_of_le_of_ne->t1,lt_of_lt_of_le->t2,lt_of_not_ge->t3,lt_or_ge->t4,lt_or_gt_of_ne->t5,lt_trans->t6,lt_trichotomy->t7,map_add->t8,map_inv->t9,map_mul->fA,map_one->fB,max_comm->fC,max_eq_left->fD,max_eq_right->fE,min_comm->fF,min_eq_left->fG,min_eq_right->fH,mul_add->fI,mul_assoc->fJ,mul_comm->fK,mul_inv_rev->fL,mul_left_comm->fM,mul_one->fN,not_le->fO,not_lt->fP,nsmul_eq_mul->fQ,of_decide_eq_true->fR,or_comm->fS,or_congr->fT,or_false->fU,or_left_comm->fV,or_true->fW,pow_succ->fX,smul_eq_mul->fY,sub_left_inj->fZ,succ_mul_catalan_eq_centralBinom->f0,true_and->f1,true_or->f2,zero_add->f3
open Bool renaming and_eq_true->zD,eq_false_iff->zE,eq_iff_iff->zF,eq_true_of_not_eq_false->zG,false->zH,false_eq_true->zI,false_ne_true->zJ,noConfusion->zK,not->zL,not_eq_false->zM,not_eq_true'->zN,not_false->zO,not_not->zP,not_true->zQ,or_eq_true->zR,true->zS,true_eq_false->zT
open Classical renaming byContradiction->zU,choose->zV,choose_spec->zW
open CoxeterSystem renaming braidWord->zY,inv_simple->zZ,simple_mul_simple_cancel_left->z0,simple_mul_simple_self->z1,wordProd_cons->z2
open Equiv renaming Perm->z8,apply_symm_apply->wA,ext->wB,ofBijective->wC,permCongrHom->wD,piSplitAt->wE,refl->wF,subtypeEquivRight->wG,sumCompl->wH,symm_apply_apply->wI
open Fin renaming ext->wM,forall_iff->wN,isLt->wO,lt_def->wP,sum_univ_castSucc->wQ,sum_univ_eq_sum_range->wR,val->wS,val_sub->wT
open Finset renaming Icc->wY,Iic->wZ,Ioo->w0,card_bij->w2,card_empty->w3,card_eq_zero->w4,card_image_of_injOn->w5,card_image_of_injective->w6,card_le_card->w7,card_le_card_of_injOn->w8,card_lt_card->w9,card_pos->kA,card_range->kB,card_sdiff_add_card_inter->kC,card_sdiff_of_subset->kD,card_singleton->kE,card_union_add_card_inter->kF,card_union_of_disjoint->kG,disjoint_left->kH,eq_of_subset_of_card_le->kI,ext_iff->kJ,inter_comm->kK,mem_Icc->kL,mem_Iic->kM,mem_Ioo->kN,mem_erase->kO,mem_filter->kP,mem_image->kQ,mem_image_of_mem->kR,mem_insert->kS,mem_inter->kT,mem_product->kU,mem_range->kV,mem_sdiff->kW,mem_singleton->kX,mem_symmDiff->kY,mem_union->kZ,mem_univ->k0,mul_sum->k1,range->k2,sdiff_eq_empty_iff_subset->k3,sdiff_self->k4,ssubset_iff_exists_subset_erase->k5,subset_univ->k6,sum_add_distrib->k7
open Finset renaming sum_congr->k8,sum_const->k9,sum_eq_single_of_mem->jA,sum_eq_zero->jB,sum_range_succ->jC,sum_range_succ'->jD
open Fintype renaming bijective_iff_injective_and_card->jF,card->jG,ofFinite->jH,sum_prod_type->jI
open Function renaming Bijective->jJ,Injective->jK,Surjective->jL,comp_apply->jM,update->jO,update_eq_self->jP,update_of_ne->jQ
open List renaming all_eq_true->jW,append_assoc->jX,filter_congr->jY,getD_eq_getElem->jZ,getElem_mem->j0,idxOf_append_of_mem->j1,idxOf_append_of_notMem->j2,idxOf_cons_ne->j3,idxOf_lt_length_iff->j4,idxOf_lt_length_of_mem->j5,length_map->j6,map_congr_left->j7,mem_append_left->j8,mem_cons->j9,mem_cons_self->vA,mem_filter->vB,mem_filterMap->vC,mem_flatMap->vD,mem_map->vE,mem_range->vF,mem_toFinset->vG,nodup_cons->vH,nodup_range->vI,range->vJ
open Nat renaming add_assoc->vL,add_comm->vM,add_left_cancel->vN,add_lt_add_iff_left->vO,add_mod_right->vP,add_right_cancel->vQ,add_sub_add_right->vR,add_sub_cancel->vS,add_sub_cancel_left->vT,add_zero->vU,card->vV,card_Icc->vW,card_coe_set_eq->vX,card_congr->vY,card_eq_fintype_card->vZ,card_eq_one_iff_unique->v0,card_eq_two_iff'->v1,card_fin->v2,card_le_card_of_injective->v3,card_of_isEmpty->v4,card_prod->v5,card_sigma->v6,card_subtype_true->v7,card_sum->v8,cast_add->v9,cast_sub->qA,centralBinom->qB,choose->qC,choose_eq_zero_of_lt->qD,choose_mul_succ_eq->qE,choose_succ_right_eq->qF,choose_succ_succ->qG,choose_symm_of_eq_add->qH,eq_of_mul_eq_mul_left->qI,eq_zero_of_le_zero->qJ,eq_zero_or_pos->qK,exists_eq_succ_of_ne_zero->qL,find->qM,findGreatest->qN,findGreatest_is_greatest->qO,findGreatest_le->qP,findGreatest_spec->qQ,find_min->qR,find_min'->qS,find_spec->qT
open Nat renaming le_add_right->qU,le_induction->qV,le_of_lt_succ->qW,lt_succ_iff->qX,lt_succ_of_le->qY,lt_succ_self->qZ,min_le_left->q0,min_le_right->q1,mod_eq_of_lt->q2,mul_assoc->q3,mul_comm->q4,mul_left_comm->q5,mul_right_inj->q6,mul_zero->q7,strong_induction_on->q8,sub_add_cancel->q9,sub_le->yA,sub_le_sub_left->yB,sub_self->yC,sub_zero->yD,succ_lt_succ->yF,succ_lt_succ_iff->yG,succ_pos->yH,testBit_two_pow->yI,zero_add->yJ,zero_le->yK,zero_lt_succ->yL
open PowerSeries renaming catalanSeries->yS,catalanSeries_coeff->yT,catalanSeries_sq_mul_X_add_one->yU,coeff->yV,coeff_derivative->yW,coeff_mul_X_pow'->yX,coeff_succ_mul_X->yY,coeff_zero_eq_constantCoeff_apply->yZ,derivative->y0,derivative_pow->y1
open Set renaming Subsingleton->xC,mem_insert_iff->xD,mem_setOf_eq->xE,mem_singleton_iff->xF,ncard_congr'->xG,ncard_pair->xH,ofPred->xI
open Subtype renaming ext->xL,val->xM,val_injective->xN
noncomputable section
namespace AE
open Relation(ReflTransGen)
open Finset(mem_insert mem_singleton)
open Nat(add_sub_cancel sub_le)
open Nat(zero_le)
open Equiv.Perm(inv_def)
open scoped Classical
abbrev AF:=vK->zC
abbrev CQ:AF:=λ _=>zH
abbrev An(n:vK):=jU (wL n)
namespace AL
def Aw(a b c d:vK):Prop:=(a<c/\c<b/\b<d)\/(a<d/\d<b/\b<c)\/(b<c/\c<a/\a<d)\/(b<d/\d<a/\a<c)\/(c<a/\a<d/\d<b)\/(c<b/\b<d/\d<a)\/(d<a/\a<c/\c<b)\/(d<b/\b<c/\c<a)
def Aq(M:vK)(AW:AF)(x:vK):vK:=if AW x then 2*M+1-x else x
abbrev AQ:=vK×vK
def A8(M:vK)(AW:AF)(e f:AQ):Prop:=Aw (Aq M AW e.1) (Aq M AW e.2) (Aq M AW f.1) (Aq M AW f.2)
structure AV(M:vK)where
 a:vK
 i:vK
 j:vK
 c:vK
 ai:a< i
 ij:i<j
 jc:j<c
 AO:c<=M
set_option maxHeartbeats 1000000 in
lemma Ff{M a b x y}(u:AF)(Q:a<b)(S:b<=M)(P:x<y)(R:y<=M):A8 M u (a,b) (x,y)↔(a<x/\x<b/\((b<y/\u x=u b)\/(y<b/\u x≠u y)))\/(x<a/\a<y/\((y<b/\u a=u y)\/(b<y/\u a≠u b))):=by have Z(r:vK)(Y:r<=M):2*M+1-r+r=2*M+1:=q9 (by omega);have X:=Z a (by omega);have V:=Z b S;have U:=Z x (by omega);have T:=Z y R;by_cases O:a=x<;>by_cases N:a=y<;>by_cases L:b=x<;>by_cases K:b=y;(all_goals try(subst_vars;simp[A8,Aw]<;>omega));all_goals cases ua:u a<;>cases ub:u b<;>cases ux:u x<;>cases uy:u y<;>simp[A8,Aq,Aw,ua,ub,ux,uy]<;>omega
set_option maxHeartbeats 4000000 in
lemma Ja{M:vK}(u:AF)(q:AV M):¬A8 M u (q.a,q.i) (q.j,q.c)/\(A8 M u (q.a,q.j) (q.i,q.c)↔u q.i=u q.j)/\(A8 M u (q.a,q.c) (q.i,q.j)↔u q.i≠u q.j):=by obtain⟨a,i,j,c,Y,Z,X,V⟩:=q;dsimp;rw[Ff u Y (by omega) X V,Ff u (Y.trans Z) (by omega) (Z.trans X) V,Ff u (by omega) V Z (by omega)];grind
set_option maxHeartbeats 8000000 in
lemma LS{a b c d x y:vK}(Z:Aw a c b d)(Y:Aw a b x y):Aw a c x y\/Aw b d x y:=by grind(splits:=24)only[Aw]
def AR(M:vK)(e:AQ):Prop:=e.1<e.2/\e.2<=M
structure AJ(M:vK)(u:AF)where
 AA:xA AQ
 AG:∀e∈AA,AR M e
 Aj:∀e∈AA,∀f∈AA,¬A8 M u e f
 BX:∀e,AR M e->(∀f∈AA,¬A8 M u e f)->e∈AA
lemma AJ.CW{M u}{S T:AJ M u}(h:S.AA⊆T.AA):S=T:=by have Au e(Z:e∈T.AA):=S.BX e (T.AG _ Z) (λ f Y=>T.Aj _ Z _ (h Y));cases S;cases T;congr 1;exact xB h Au
lemma AJ.SR{M u}{S T:AJ M u}(ne:S≠T):∃e,e∈S.AA/\e∉T.AA:=by by_contra! h;exact ne (AJ.CW (λ _=>h _))
def AJ.M8{M N u v}(T:AJ M u)(f:AQ->AQ)(AG:∀{e},AR M e->AR N (f e))(Dv:∀{e},AR N e->∃d,AR M d/\f d=e)(Av:∀{e d},AR M e->AR M d->(A8 N v (f e) (f d)↔A8 M u e d)):AJ N v where
 AA:=f '' T.AA
 AG:=by rintro _⟨e,Z,rfl⟩;exact AG (T.AG e Z)
 Aj:=by rintro _⟨e,Z,rfl⟩_⟨d,Y,rfl⟩;exact(Av (T.AG _ Z) (T.AG _ Y)).not.mpr (T.Aj _ Z _ Y)
 BX:=by intro e U CA;obtain⟨d,X,rfl⟩:=Dv U;refine⟨d,T.BX d X ?_,rfl⟩;exact λ a V h=>CA _ ⟨a,V,rfl⟩ ((Av X (T.AG _ V)).mpr h)
def BA(M:vK)(u:AF)(e:AQ):Prop:=AR M e/\∀f,AR M f->¬A8 M u e f
lemma E9{M a b}(u:AF)(V:a<b)(U:b<=M):BA M u (a,b)↔∃s:zC,(0<a->u a=s)/\(b<M->u b=s)/\∀z,a<z->z<b->u z≠s:=by constructor;{intro CD;have X{x y:vK}(Z:x<y)(Y:y<=M):=(Ff u V U Z Y).not.mp (CD.2 _ ⟨Z,Y⟩);by_cases l:0<a;{refine⟨u a,by simp,λ h=>?_,λ z T S=>?_⟩;{have:=X (by omega:0<M) tW;grind};{have:=X (by omega:0<z) (by omega:z<=M);grind}};by_cases r:b<M;{refine⟨u b,by grind,by simp,λ z T S=>?_⟩;have:=X (by omega:z<M) tW;grind};refine⟨!(u 1),by grind,by grind,λ z T S=>?_⟩;by_cases k:1<z;{have:=X k (by omega:z<=M);grind};{(have:z=1:=by omega);subst z;cases u 1<;>decide}};{rintro⟨s,Q,P,R⟩;refine⟨⟨V,U⟩,?_⟩;rintro⟨x,y⟩⟨Z,Y⟩c;change x<y at Z;change y<=M at Y;have h:=(Ff u V U Z Y).mp c;cases s<;>grind}
section
variable{M}(q:AV M)(u:AF)
include q u
def AV.r:=if u q.i=u q.j then q.j else q.c
def AV.s:=if u q.i=u q.j then q.c else q.j
lemma AV.Av:A8 M u (q.a,q.r u) (q.i,q.s u):=by obtain⟨_,h,k⟩:=Ja u q;by_cases Z:u q.i=u q.j<;>simp[r,s,Z,h,k]
lemma AV.FK:q.a<q.i/\q.i<q.r u/\q.i<q.s u/\q.r u<=M/\q.s u<=M:=by obtain⟨a,i,j,c,Z,Y,X,V⟩:=q;simp only[r,s];split<;>omega
end
structure Bz{M u}(q:AV M)(T U:AJ M u):Prop where
 JQ:(((q.a,q.r u)∈T.AA/\(q.i,q.s u)∈U.AA)\/((q.i,q.s u)∈T.AA/\(q.a,q.r u)∈U.AA))
 Ec:∀e,e≠(q.a,q.r u)->e≠(q.i,q.s u)->(e∈T.AA↔e∈U.AA)
lemma Bz.symm{M u}{q:AV M}{T U:AJ M u}(f:Bz q T U):Bz q U T where
 JQ:=by rcases f.JQ with⟨h,k⟩|⟨h,k⟩;exact yP ⟨k,h⟩;exact yO ⟨k,h⟩
 Ec e h k:=(f.Ec e h k).symm
lemma Fe{a b c d}:Aw a b c d->Aw b a c d:=by simp only[Aw,fV,fS,tP]
lemma Hc{a b c d}:Aw a b c d->Aw a b d c:=by simp only[Aw,fV,fS,tP]
lemma Dk{a b c d}:Aw a b c d->Aw c d a b:=by simp only[Aw,or_assoc,fV,fS,tP]
section
variable{M u}{q:AV M}{T U:AJ M u}(f:Bz q T U)
include f
set_option maxHeartbeats 1000000 in
lemma Bz.KC{e:AQ}{x y:vK}(X:AR M e)(S:x=q.a\/x=q.r u)(R:y=q.i\/y=q.s u)(G0:e=(x,y)\/e=(y,x)):e∈T.AA/\e∈U.AA:=by suffices Z:∀{V W:AJ M u},Bz q V W->e∈V.AA from⟨Z f,Z f.symm⟩;intro V W g;apply V.BX _ X;intro d h c;(have Y:A8 M u (x,y) d:=by rcases G0 with rfl|rfl;exact c;exact Fe c);(have left:d≠(q.a,q.r u):=by grind[A8,Aw]);(have right:d≠(q.i,q.s u):=by grind[A8,Aw]);have w:=(g.Ec d left right).mp h;have Av:=q.Av u;(have G0:A8 M u (q.a,q.r u) d\/A8 M u (q.i,q.s u) d:=by unfold A8 at*;rcases S with rfl|rfl<;>rcases R with rfl|rfl;{exact LS Av Y};{exact(LS (Hc Av) Y).imp id Fe};{exact(LS (Fe Av) Y).imp Fe id};{exact(LS (Fe (Hc Av)) Y).imp Fe Fe});rcases g.JQ with⟨a,b⟩|⟨b,a⟩;{exact G0.elim (V.Aj _ a _ h) (W.Aj _ b _ w)};{exact G0.elim (W.Aj _ a _ w) (V.Aj _ b _ h)}
lemma Bz.Mf:((q.i,q.r u)∈T.AA/\(q.i,q.r u)∈U.AA)/\((q.a,q.s u)∈T.AA/\(q.a,q.s u)∈U.AA):=by have b:=q.FK u;exact⟨f.KC ⟨b.2.1,b.2.2.2.1⟩ (yP rfl) (yO rfl) (yP rfl),f.KC ⟨b.1.trans b.2.2.1,b.2.2.2.2⟩ (yO rfl) (yP rfl) (yO rfl)⟩
lemma Bz.PG{R:AQ->Prop}(h:∀e∈T.AA,R e)(Z:R (q.i,q.r u)->R (q.a,q.s u)->R (q.a,q.r u)/\R (q.i,q.s u)):∀e∈U.AA,R e:=by have z:=Z (h _ f.Mf.1.1) (h _ f.Mf.2.1);intro e m;by_cases a:e=(q.a,q.r u);{exact a▸z.1};by_cases b:e=(q.i,q.s u);{exact b▸z.2};exact h _ ((f.Ec e a b).mpr m)
end
def AV.AZ{M}(q:AV M):AV M where
 a:=M-q.c
 i:=M-q.j
 j:=M-q.i
 c:=M-q.a
 ai:=by have:=q.AO;have:=q.jc;omega
 ij:=by have:=q.AO;have:=q.jc;have:=q.ij;omega
 jc:=by have:=q.AO;have:=q.jc;have:=q.ij;have:=q.ai;omega
 AO:=sub_le ..
inductive IA{M u}(q:AV M)(T U:AJ M u):Prop|single(f:Bz q T U)|paired{W:AJ M u}(f:Bz q T W)(g:Bz q.AZ W U)
def Dq{M u}(p:vK)(T U:AJ M u):Prop:=∃q:AV M,q.i=p/\IA q T U
lemma IA.Tv {M u}{q:AV M}{T U:AJ M u}
  (f:IA q T U)(X:q.i < M -q.i){e:AQ}(Y:e.2≤q.i):
  e∈T.AA↔e∈U.AA:=by
 have h:=q.FK u
 have left:=λ {V W:AJ M u} (s:Bz q V W)=>
  s.Ec e (by rintro rfl;dsimp at Y;omega) (by rintro rfl;dsimp at Y;omega)
 cases f with
 |single s=>exact left s
 |paired s t=>
  apply (left s).trans
  apply t.Ec
  all_goals
   rintro rfl
   simp only [AV.r,AV.s,AV.AZ] at Y
   by_cases Z:u (M-q.j)=u (M-q.i)<;>simp [Z] at Y<;>(have:=q.ai;omega)
lemma N9 {M u p}{T U:AJ M u}(Z:p < M-p)
  (h:y8 (Dq p) T U){e:AQ}(Y:e.2≤p):
  e∈T.AA↔e∈U.AA:=by
 induction h with
 |refl=>rfl
 |tail _ h X=>
  obtain ⟨q,rfl,f⟩:=h
  exact X.trans (f.Tv Z Y)
def B3{M u}(T U:AJ M u):Prop:=∀e∈T.AA,e∈U.AA->BA M u e
lemma IA.JBE {M u}{q:AV M}{T U:AJ M u}
  (f:IA q T U):(q.a,q.i)∈T.AA:=by
 have v:AR M (q.a,q.i):=
  ⟨q.ai,tY (Nat.le_of_lt (t6 q.ij q.jc)) q.AO⟩
 cases f with
 |single s=>exact (s.KC v (yO rfl) (yO rfl) (yO rfl)).1
 |paired s _=>exact (s.KC v (yO rfl) (yO rfl) (yO rfl)).1
lemma QO{M u p}{S T U V:AJ M u}{q:AV M}(Z:p<M-p)(R:y8 (Dq p) S T)(Y:IA q T U)(O:q.i=p)(Q:y8 (Dq p) U V)(P:B3 S V):BA M u (q.a,p):=by subst p;have X:=Y.JBE;exact P _ ((N9 Z R (by exact tW:(q.a,q.i).2<=q.i)).mpr X) ((N9 Z Q (by exact tW:(q.a,q.i).2<=q.i)).mp ((Y.Tv Z (by exact tW:(q.a,q.i).2<=q.i)).mp X))
lemma PY{M p a b:vK}{u:AF}(X:p<M)(Z:BA M u (a,p))(Y:BA M u (b,p)):a=b:=by obtain⟨s,S,V,U⟩:=(E9 u Z.1.1 Z.1.2).mp Z;obtain⟨t,lt,T,gt⟩:=(E9 u Y.1.1 Y.1.2).mp Y;have R:a<p:=Z.1.1;have Q:b<p:=Y.1.1;have:=U b;have:=gt a;have:=V X;have:=T X;grind
def Ag(Z:vK->vK)(e:AQ):AQ:=(min (Z e.1) (Z e.2),max (Z e.1) (Z e.2))
def GZ(M a p x:vK):Prop:=x≠a/\x≠p/\x≠M-a/\x≠M-p
abbrev Ba(M:vK):=AJ M CQ
lemma EK{M a b x y:vK}(Z:a<b)(Y:x<y):A8 M CQ (a,b) (x,y)↔a<x/\x<b/\b<y\/x<a/\a<y/\y<b:=by simp only[A8,Aq,zI,tG,Aw];omega
lemma O6{M:vK}(Z:0<M)(T:Ba M):(0,M)∈T.AA:=by apply T.BX _ ⟨Z,tW⟩;rintro⟨x,y⟩Y;obtain⟨lt,X⟩:=T.AG _ Y;change y<=M at X;rw[EK Z lt];omega
end AL
namespace AT
open AL
def HF(M:vK):jU AQ:=(vJ (M+1)).flatMap λ a=>((vJ (M+1)).filter (λ b=>decide (a<b))).map (λ b=>(a,b))
lemma Hn{M:vK}(e:AQ):e∈HF M↔AR M e:=by obtain⟨a,b⟩:=e;simp[HF,AR];omega
def AK{M u}(T:AJ M u):wX AQ:=by exact(HF M).toFinset.filter λ e=>e∈T.AA
@[simp]theorem Ao{M u}(T:AJ M u)(e:AQ):e∈AK T↔e∈T.AA:=by simp only[AK,kP,vG,Hn];exact⟨zB,λ h=>⟨T.AG _ h,h⟩⟩
end AT
namespace AL
def BD(h v:vK):=if v<h then v+h else v-h
def Ak(x y:vK):AQ:=(min x y,max x y)
lemma GK(f:vK->vK)(x y:vK):Ag f (Ak x y)=Ak (f x) (f y):=by grind[Ag,Ak]
lemma I2{M N e}(f g:vK->vK)(v:AR M e)(Z:∀x,x<=M->f x<=N)(Y:∀x,x<=M->g (f x)=x):AR N (Ag f e):=by grind[AR,Ag]
lemma HB{M e}(f g:vK->vK)(v:AR M e)(Z:∀x,x<=M->g (f x)=x):Ag g (Ag f e)=e:=by change Ag _ (Ak _ _)=_;rw[GK,Z _ (v.1.le.trans v.2),Z _ v.2];exact y2 (fG v.1.le) (fE v.1.le)
lemma Hb{M u a b x y}:A8 M u (Ak a b) (Ak x y)↔A8 M u (a,b) (x,y):=by grind[Ak,A8,Fe,Hc]
def Df{h:vK}(T:AJ (2*h-1) CQ):Prop:=∀e∈T.AA,Ak (BD h e.1) (BD h e.2)∈T.AA
def Ce(h:vK):=Ag (BD h)
lemma OE{h}(Z:0<h){e:AQ}(v:AR (2*h-1) e):Ce h (Ce h e)=e:=by apply HB _ _ v;intro x Y;unfold BD;split_ifs<;>omega
lemma VJ{h a b}(Y:0<h)(X:a<b)(V:b<2*h)(Z:Ce h (a,b)=(a,b)):a<h/\b=a+h:=by dsimp[Ce,Ag,BD]at Z;split_ifs at Z<;>simp only[y5]at Z<;>omega
def Dd(h:vK)(e:AQ):AQ:=if e.2=h then(0,h+e.1)else(h+e.1,h+e.2)
lemma Rc{h a b:vK}(Z:a<b)(Y:b<=h):AR (2*h-1) (Dd h (a,b)):=by dsimp[AR,Dd];split<;>dsimp<;>omega
section
variable{h a b x y:vK}(Z:a<b)(bh:b<=h)(Y:x<y)(X:y<=h)
include Z bh Y X
lemma Rb:A8 (2*h-1) CQ (Dd h (a,b)) (Dd h (x,y))↔A8 h CQ (a,b) (x,y):=by rw[EK Z Y];dsimp[Dd];split<;>split<;>rw[EK (by omega) (by omega)]<;>omega
lemma Rr:¬A8 (2*h-1) CQ (a,b) (Dd h (x,y)):=by dsimp[Dd];split<;>rw[EK Z (by omega)]<;>omega
end
section
variable{h a b:vK}
lemma Jt(Z:a<b)(Y:b<=h):Ak (BD h a) (BD h b)=Dd h (a,b):=by dsimp[Ak,BD,Dd];split_ifs<;>ext<;>dsimp<;>omega
lemma N7(Z:a<b)(Y:b<=h):Ak (BD h (Dd h (a,b)).1) (BD h (Dd h (a,b)).2)=(a,b):=by dsimp[Ak,BD,Dd];split_ifs<;>ext<;>dsimp<;>omega
lemma X7(Y:0<h)(X:a<b)(U:b<2*h)(V:¬A8 (2*h-1) CQ (a,b) (0,h)):b<=h\/∃x y,x<y/\y<=h/\Dd h (x,y)=(a,b):=by rw[EK X Y]at V;by_cases Z:b<=h;{exact yO Z};right;by_cases B1:a=0;{exact⟨b-h,h,by omega,tW,by simp[Dd,B1];omega⟩};{exact⟨a-h,b-h,by omega,by omega,by simp[Dd,show b-h≠h by omega];omega⟩}
end
def Fr{h:vK}(P:0<h)(T:Ba h):Ba (2*h-1)where
 AA:=T.AA∪Dd h '' T.AA
 AG:=by rintro⟨a,b⟩(Z|⟨⟨x,y⟩,Y,Z⟩);{obtain⟨U,S⟩:=T.AG _ Z;change b<=h at S;exact⟨U,by change b<=2*h-1;omega⟩};{rw[<-Z];exact Rc (T.AG _ Y).1 (T.AG _ Y).2}
 Aj:=by rintro e(Z|⟨⟨a,b⟩,Z,rfl⟩)f(Y|⟨⟨x,y⟩,Y,rfl⟩);{exact T.Aj _ Z _ Y};{exact Rr (T.AG _ Z).1 (T.AG _ Z).2 (T.AG _ Y).1 (T.AG _ Y).2};{exact λ R=>Rr (T.AG _ Y).1 (T.AG _ Y).2 (T.AG _ Z).1 (T.AG _ Z).2 (Dk R)};{exact(Rb (T.AG _ Z).1 (T.AG _ Z).2 (T.AG _ Y).1 (T.AG _ Y).2).not.mpr (T.Aj _ Z _ Y)}
 BX:=by rintro⟨a,b⟩⟨U,S⟩Q;change b<=2*h-1 at S;have X:=Q _ (yO (O6 P T));rcases X7 P U (by omega) X with V|⟨x,y,O,N,M⟩;{exact yO (T.BX _ ⟨U,V⟩ (λ f Y=>Q _ (yO Y)))};{refine yP ⟨(x,y),T.BX _ ⟨O,N⟩ ?_,M⟩;rintro⟨s,t⟩Z Av;apply Q _ (yP ⟨_,Z,rfl⟩);rw[<-M];exact(Rb O N (T.AG _ Z).1 (T.AG _ Z).2).mpr Av}
lemma RK{h}(X:0<h)(T:Ba h):Df (Fr X T):=by rintro⟨a,b⟩(Z|⟨⟨x,y⟩,Y,V⟩);{exact yP ⟨_,Z,(Jt (T.AG _ Z).1 (T.AG _ Z).2).symm⟩};{have:=N7 (T.AG _ Y).1 (T.AG _ Y).2;rw[V]at this;rw[this];exact yO Y}
lemma NV{h a b:vK}(Z:0<h)(T:Ba h)(X:b<=h):(a,b)∈(Fr Z T).AA↔(a,b)∈T.AA:=by refine⟨λ Y=>T.BX _ ⟨((Fr Z T).AG _ Y).1,X⟩ ?_,yO⟩;exact λ f V=>(Fr Z T).Aj _ Y f (yO V)
def Oy{h}(V:0<h)(U:Ba (2*h-1))(d:(0,h)∈U.AA):Ba h where
 AA:={e|e.2<=h/\e∈U.AA}
 AG _ e:=⟨(U.AG _ e.2).1,e.1⟩
 Aj _ e _ f:=U.Aj _ e.2 _ f.2
 BX:=by rintro⟨a,b⟩⟨Z,Y⟩CA;change a<b at Z;change b<=h at Y;refine⟨Y,U.BX _ ⟨Z,by change b<=2*h-1;omega⟩ ?_⟩;rintro⟨x,y⟩e;by_cases T:y<=h;{exact CA _ ⟨T,e⟩};{have X:x<y:=(U.AG _ e).1;have S:=(EK V X).not.mp (U.Aj _ d _ e);rw[EK Z X];omega}
lemma JBX{h}(Y:0<h)(U:Ba (2*h-1))(d:(0,h)∈U.AA)(X:Df U):Fr Y (Oy Y U d)=U:=by apply AJ.CW;rintro e(Z|⟨⟨a,b⟩,Z,rfl⟩);{exact Z.2};{have v:=(Oy Y U d).AG _ Z;simpa only[Jt v.1 v.2]using X _ Z.2}
end AL
namespace AL.DN
def A5(N s x:vK):=if x+s<N then x+s else x+s-N
def Tm(f:vK->vK)(e:AQ):=Ak (f e.1) (f e.2)
def HT(a b c:vK):=a<b/\b<c\/b<c/\c<a\/c<a/\a<b
lemma LM{N s a b c:vK}(Z:s<=N)(Y:a<N)(X:b<N)(V:c<N):HT (A5 N s a) (A5 N s b) (A5 N s c)↔HT a b c:=by dsimp[A5];split_ifs<;>unfold HT<;>omega
lemma QE(a b c d:vK):Aw a b c d↔(HT a c b/\HT b d a\/HT a d b/\HT b c a):=by unfold Aw HT;omega
lemma O9{N s a b c d:vK}(Z:s<=N)(Y:a<N)(X:b<N)(V:c<N)(U:d<N):A8 (N-1) CQ (Tm (A5 N s) (a,b)) (Tm (A5 N s) (c,d))↔A8 (N-1) CQ (a,b) (c,d):=by change A8 _ _ (Ak _ _) (Ak _ _)↔Aw a b c d;rw[Hb];change Aw (A5 N s a) (A5 N s b) (A5 N s c) (A5 N s d)↔Aw a b c d;rw[QE,QE,LM Z Y V X,LM Z X U Y,LM Z Y U X,LM Z X V Y]
end AL.DN
namespace Cz
abbrev Ad(n:vK):=(zX n).Group
abbrev Ap(n:vK):=(zX n).toCoxeterSystem
abbrev simple{n}(i:wL n):=(Ap n).simple i
abbrev EV(n:vK):={p:vK×zC//p.1<n}
def AY(n i:vK)(p:vK×zC):vK×zC:=if i+1<n then if p.1=i then(i+1,p.2)else if p.1=i+1 then(i,p.2)else p else if p.1=i then(i,!p.2)else p
lemma SH{n i:vK}(Z:i<n){p:vK×zC}(Y:p.1<n):(AY n i p).1<n:=by unfold AY;split_ifs<;>simp_all
lemma Qw(n i:vK)(p:vK×zC):AY n i (AY n i p)=p:=by rcases p with⟨k,b⟩;by_cases Y:i+1<n<;>by_cases X:k=i<;>by_cases Z:k=i+1<;>simp(disch:=omega)[AY, *]
def EN{n:vK}(i:wL n):z8 (EV n)where
 toFun p:=⟨AY n i p.1,SH i.2 p.2⟩
 invFun p:=⟨AY n i p.1,SH i.2 p.2⟩
 left_inv p:=xL (Qw n i p.1)
 right_inv p:=xL (Qw n i p.1)
@[simp]theorem X2{n:vK}(i:wL n)(x:EV n):(EN i x).1=AY n i x.1:=rfl
@[simp]theorem X1{n:vK}(i:wL n):(EN i)⁻¹=EN i:=rfl
section
variable{n i k:vK}{b:zC}
lemma PA(Z:i+1<n)(h:k=i):AY n i (k,b)=(i+1,b):=by simp[AY,Z,h]
lemma Od(Z:i+1<n)(h:k=i+1):AY n i (k,b)=(i,b):=by simp[AY,Z,h]
lemma Ou(h:k≠i)(Z:k≠i+1):AY n i (k,b)=(k,b):=by simp[AY,h,Z]
lemma PV(Z:¬i+1<n)(h:k=i):AY n i (k,b)=(i,!b):=by simp[AY,Z,h]
end
section
variable{n:vK}{i j:wL n}
include n
lemma Ya(h:i.1+1<j.1):(EN i*EN j)^2=1:=by apply wB;rintro⟨⟨k,b⟩,T⟩;apply xL;change AY n i (AY n j (AY n i (AY n j (k,b))))=(k,b);have S:=i.2;have R:=j.2;by_cases Z:j.1+1<n<;>by_cases Y:k=i.1<;>by_cases X:k=i.1+1<;>by_cases V:k=j.1<;>by_cases U:k=j.1+1<;>first|omega|(simp(disch:=omega)only[PA,Od,Ou,PV,zP]<;>congr 1<;>omega)
lemma XI(V:i.1+1=j.1)(U:j.1+1<n):(EN i*EN j)^3=1:=by apply wB;rintro⟨⟨k,b⟩,T⟩;apply xL;change AY n i (AY n j (AY n i (AY n j (AY n i (AY n j (k,b))))))=(k,b);by_cases Z:k=i.1<;>by_cases Y:k=j.1<;>by_cases X:k=j.1+1<;>first|omega|(simp(disch:=omega)only[PA,Od,Ou]<;>congr 1<;>omega)
lemma X0(X:i.1+1=j.1)(V:j.1+1=n):(EN i*EN j)^4=1:=by apply wB;rintro⟨⟨k,b⟩,U⟩;apply xL;change AY n i (AY n j (AY n i (AY n j (AY n i (AY n j (AY n i (AY n j (k,b))))))))=(k,b);by_cases Z:k=i.1<;>by_cases Y:k=j.1<;>first|omega|(simp(disch:=omega)only[PA,Od,Ou,PV,zP]<;>congr 1<;>omega)
lemma Td(h:i<j):(EN i*EN j)^((zX n) i j)=1:=by have V:=i.2;have U:=j.2;have Y:i.1<j.1:=h;change(_*_)^(if i=j then 1 else if(i.1=n-1/\j.1=n-2\/j.1=n-1/\i.1=n-2)then 4 else if j.1+1=i.1\/i.1+1=j.1 then 3 else 2)=1;rw[tH h.ne];split_ifs with X Z;{exact X0 (by lia) (by lia)};{exact XI (by lia) (by lia)};{exact Ya (by lia)}
end
lemma VK(n:vK):(zX n).IsLiftable (@EN n):=by intro i j;rcases t7 i j with h|h|h;{exact Td h};{subst j;rw[(zX n).diagonal,pow_one];exact inv_mul_cancel (EN i)};{rw[(zX n).symmetric];have Z:=x5 Inv.inv (Td h);simpa only[<-inv_pow,fL,X1,inv_one]using Z}
def If(n:vK):Ad n→*z8 (EV n):=(Ap n).lift ⟨EN,VK n⟩
@[simp]theorem P5{n:vK}(i:wL n):If n (simple i)=EN i:=(Ap n).lift_apply_simple _ i
def AZ{n:vK}(p:EV n):EV n:=⟨(p.1.1,!p.1.2),p.2⟩
def Ds(n:vK):Subgroup (z8 (EV n))where
 carrier:={p|∀x,p (AZ x)=AZ (p x)}
 one_mem' _:=rfl
 mul_mem'{p q}hp hq x:=by change p (q (AZ x))=AZ (p (q x));rw[hq,hp]
 inv_mem'{p}hp x:=by apply p.injective;rw[hp (p⁻¹ x)];simp
lemma WD{n:vK}(i:wL n):EN i∈Ds n:=by rintro⟨⟨k,b⟩,Z⟩;apply xL;change AY n i (k,!b)=((AY n i (k,b)).1,!(AY n i (k,b)).2);by_cases Y:i.1+1<n<;>by_cases h:k=i.1<;>by_cases X:k=i.1+1<;>simp[AY, *]
lemma P4{n:vK}(w:Ad n):If n w∈Ds n:=by apply(Ap n).simple_induction w;{intro i;rw[P5];exact WD i};{simp};{intro x y Z Y;rw[fA];exact(Ds n).mul_mem Z Y}
def Cg(n:vK):Ad n→*Ds n:=(If n).codRestrict _ P4
end Cz
namespace AN
section
open AL
def Am(M:vK)(u:AF)(AM:vK->vK)(t x:vK):Prop:=x=0\/x=M\/(u x=zS↔AM x<=t)
def Dz(P:vK->Prop)(a b:vK):Prop:=P a/\P b/\∀x,a<x->x<b->¬P x
def Cw(M:vK)(u:AF)(AM:vK->vK):xA AQ:={e|AR M e/\∃t,Dz (Am M u AM t) e.1 e.2}
lemma Km{M t s k}{u:AF}{v:vK->vK}(Z:¬Am M u v t k)(Y:Am M u v s k):(u k=zS/\t< s)\/(u k=zH/\s<t):=by unfold Am at*;cases e:u k<;>simp[e]at*<;>omega
lemma PT{M a b c d}{u:AF}{v:vK->vK}(S:(a,b)∈Cw M u v)(R:(c,d)∈Cw M u v)(h:a<=c):¬A8 M u (a,b) (c,d):=by obtain⟨⟨Q,P⟩,t,O,N,Y⟩:=S;obtain⟨⟨V,L⟩,s,U,K,J⟩:=R;change c<d at V;rw[Ff u Q P V L];rintro(⟨T,X,⟨H,Z⟩|⟨G,Z⟩⟩|z);{have:=Km (Y c T X) U;have:=Km (J b X H) N;grind};{have:=Km (Y c T X) U;have:=Km (Y d (by omega) G) K;grind};{omega}
lemma Q6{M:vK}{u:AF}{v:vK->vK}(e:AQ)(Z:e∈Cw M u v)(f:AQ)(Y:f∈Cw M u v):¬A8 M u e f:=by obtain⟨a,b⟩:=e;obtain⟨c,d⟩:=f;rcases tX a c with h|h;{exact PT Z Y h};{exact λ X=>PT Y Z h (Dk X)}
def Bn(M:vK)(u:AF)(a b k:vK):=((k=a\/k=b)/\0<k/\k<M/\u k=zS)\/(a<k/\k<b/\u k=zH)
def CO(M:vK)(u:AF)(a b k:vK):=((k=a\/k=b)/\0<k/\k<M/\u k=zH)\/(a<k/\k<b/\u k=zS)
lemma PE{M s}(P:vK->Prop)(U:P 0)(Y:P M)(X:s<M):∃l r,l<=s/\s<r/\r<=M/\Dz P l r:=by let l:=qN P s;have Z:∃r,s<r/\P r:=⟨M,X,Y⟩;obtain⟨T,S⟩:=qT Z;refine⟨l,qM Z,qP s,T,qS Z ⟨X,Y⟩,qQ (zero_le s) U,S,?_⟩;intro i R Q V;by_cases k:i<=s;{exact(qO R k) V};{exact(qR Z Q) ⟨by omega,V⟩}
def BO(u:AF)(e:AQ)(k:vK):zC:=if k<=e.1 then u e.1 else if e.2<=k then u e.2 else !(u k)
section
variable{M:vK}{u:AF}{a b k:vK}(Z:a<b)
include Z
lemma Sv(h:Bn M u a b k):BO u (a,b) k=zS:=by unfold BO;rcases h with⟨rfl|rfl,Z,X,Y⟩|⟨V,U,Y⟩<;>dsimp only<;>split_ifs<;>grind
lemma TW(h:CO M u a b k):BO u (a,b) k=zH:=by unfold BO;rcases h with⟨rfl|rfl,Z,X,Y⟩|⟨V,U,Y⟩<;>dsimp only<;>split_ifs<;>grind
end
set_option maxHeartbeats 8000000 in
lemma Oj{M a b l r p q:vK}{u:AF}(V:a<b)(P:b<=M)(U:l<r)(O:r<=M)(Z:¬A8 M u (a,b) (l,r))(N:Bn M u a b p)(L:CO M u a b q)(h:BO u (l,r) p=zH):BO u (l,r) q=zH:=by by_contra! T;unfold BO at h T;simp only[zM]at T;rw[Ff u V P U O]at Z;rcases N with⟨rfl|rfl,S,H,Y⟩|⟨G,K,Y⟩<;>rcases L with⟨rfl|rfl,R,F,X⟩|⟨J,Q,X⟩<;>split_ifs at h T<;>simp_all only[zO,zQ,zI,zT]<;>grind(splits:=16)
lemma UB{M u v x y t}(Q:0<x/\x<M)(O:0<y/\y<M)(C:x<y)(S:decide (v x<=t)≠decide (v y<=t)):∃e∈Cw M u v,BO u e x=decide (v x<=t)/\BO u e y=decide (v y<=t):=by let P:=Am M u v t;let G k:=k=x\/x<k/\P k/\u k=decide (v x<=t);let s:=qN G (y-1);have BS:G x:=yO rfl;have N:G s:=qQ (by omega:x<=y-1) BS;have B:x<=s:=Nat.le_findGreatest (by omega:x<=y-1) BS;have A:s<=y-1:=qP _;obtain⟨l,r,w,R,L,Z⟩:=PE P (yO rfl) (yP (yO rfl)) (by omega:s<M);refine⟨(l,r),⟨⟨by omega,L⟩,t,Z⟩,?_⟩;obtain⟨p,K,X⟩:=Z;(have Y{k}(q:0<k/\k<M)(b:l<=k)(c:k<=r):BO u (l,r) k=decide (v k<=t):=by(have U:P k↔k=l\/k=r:=by constructor;{intro J;by_contra! n;exact X k (by omega) (by omega) J};{rintro(rfl|rfl)<;>assumption});dsimp only[P,Am]at U;unfold BO;dsimp only;split_ifs<;>grind);constructor;{obtain z|⟨H,F,T⟩:=N;{exact Y Q (by omega) (by omega)};{(have V:s=l:=by by_contra n;exact X s (by omega) R F);simp[BO,<-V,T,H.le]}};{by_cases E:y<=r;{exact Y O (by omega) E};{have D:¬G r:=qO R (by omega:r<=y-1);have h:u r≠decide (v x<=t):=λ e=>D (yP ⟨by omega,K,e⟩);simp only[BO,fO.mpr (show l<y by omega),show r<=y by omega,tJ,tG];grind only}}
lemma Lf{M u v x y}(Y:0<x/\x<M)(X:0<y/\y<M)(V:v y<v x):∃e∈Cw M u v,BO u e x=zH/\BO u e y=zS:=by have Z:=fO.mpr V;rcases t7 x y with U|rfl|yx;{simpa[Z]using UB (u:=u) (v:=v) (t:=v y) Y X U (by simp[Z])};{exact wK ((tZ _) V)};{obtain⟨e,T,h,d⟩:=UB (u:=u) (v:=v) (t:=v y) X Y yx (by simp[Z]);exact⟨e,T,by simpa[Z]using d,by simpa using h⟩}
lemma Ps{M a b p q:vK}{u:AF}{v:vK->vK}(Z:a<b)(S:b<=M)(inj:∀i j,0< i->i<M->0<j->j<M->v i=v j->i=j)(CA:∀f∈Cw M u v,¬A8 M u (a,b) f)(Y:Bn M u a b p)(X:CO M u a b q):v p<v q:=by(have V:0<p/\p<M:=by unfold Bn at Y;omega);(have U:0<q/\q<M:=by unfold CO at X;omega);rcases t7 (v p) (v q)with lt|eq|gt;{exact lt};{obtain rfl:=inj p q V.1 V.2 U.1 U.2 eq;have h:=Sv Z Y;have k:=TW Z X;grind};{obtain⟨⟨l,r⟩,T,R,Q⟩:=Lf (u:=u) V U gt;have h:=Oj Z S T.1.1 T.1.2 (CA _ T) Y X R;rw[h]at Q;contradiction}
lemma Py{M a b:vK}{u:AF}{v:vK->vK}(Y:∀k,0<k->k<M->0<v k)(V:a<b)(U:b<=M)(X:∀p q,Bn M u a b p->CO M u a b q->v p<v q):(a,b)∈Cw M u v:=by let F:=(k2 (M+1)).filter (Bn M u a b);let t:=F.sup v;(have S{k}(h:Bn M u a b k):v k<=t:=by apply Finset.le_sup (f:=v);exact kP.mpr ⟨kV.mpr (by unfold Bn at h;omega),h⟩);(have R{k}(h:CO M u a b k):t<v k:=by apply(Finset.sup_lt_iff (Y _ (by unfold CO at h;omega) (by unfold CO at h;omega))).mpr;exact λ z T=>X z k (kP.mp T).2 h);(have Z(k)(e:k=a\/k=b):Am M u v t k:=by unfold Am;cases z:u k<;>grind only[Bn,CO]);refine⟨⟨V,U⟩,t,Z a (yO rfl),Z b (yP rfl),?_⟩;intro k Q P;unfold Am;cases z:u k<;>grind only[Bn,CO]
lemma Xv{M:vK}{u:AF}{v:vK->vK}(Z:∀k,0<k->k<M->0<v k)(Y:∀i j,0< i->i<M->0<j->j<M->v i=v j->i=j)(e:AQ)(X:AR M e)(V:∀f∈Cw M u v,¬A8 M u e f):e∈Cw M u v:=Py Z X.1 X.2 (λ _ _=>Ps X.1 X.2 Y V)
lemma H4{M a b:vK}{u:AF}{v:vK->vK}(Z:∀k,0<k->k<M->0<v k)(Y:∀i j,0< i->i<M->0<j->j<M->v i=v j->i=j)(X:a<b)(V:b<=M):(a,b)∈Cw M u v↔∀p q,Bn M u a b p->CO M u a b q->v p<v q:=⟨λ h _ _=>Ps X V Y (Q6 _ h),Py Z X V⟩
def I6{M:vK}(u:AF)(v:vK->vK)(Z:∀k,0<k->k<M->0<v k)(Y:∀i j,0< i->i<M->0<j->j<M->v i=v j->i=j):AJ M u where
 AA:=Cw M u v
 AG _ he:=he.1
 Aj:=Q6
 BX:=Xv Z Y
lemma OD{M:vK}{u:AF}{v:vK->vK}(Y:∀k,0<k->k<M->0<v k)(X:∀i j,0< i->i<M->0<j->j<M->v i=v j->i=j)(T:AJ M u):T=I6 u v Y X↔∀e∈T.AA,∀p q,Bn M u e.1 e.2 p->CO M u e.1 e.2 q->v p<v q:=by constructor;{rintro rfl e Z;exact(H4 Y X Z.1.1 Z.1.2).mp Z};{intro h;apply AJ.CW;intro e Z;exact(H4 Y X (T.AG e Z).1 (T.AG e Z).2).mpr (h e Z)}
end
section
open AL Cz
def Dw{n:vK}(x:EV n):vK:=if x.1.2 then x.1.1+1 else 2*n-x.1.1
section
variable{n:vK}(x:EV n)
lemma Ke:0<Dw x/\Dw x<2*n+1:=by unfold Dw;have h:=x.2;split<;>omega
lemma Jj:Dw (AZ x)=2*n+1-Dw x:=by grind[Dw,AZ]
end
def Gb{n:vK}(k:vK)(Z:0<k)(Y:k<2*n+1):EV n:=if h:k<=n then⟨(k-1,zS),by dsimp;omega⟩else⟨(2*n-k,zH),by dsimp;omega⟩
@[simp]theorem Je{n:vK}(k:vK)(Z:0<k)(h:k<2*n+1):Dw (Gb k Z h)=k:=by unfold Gb;split<;>simp[Dw]<;>omega
@[simp]theorem Mu{n:vK}(x:EV n):Gb (Dw x) (Ke x).1 (Ke x).2=x:=by grind[xL,Dw,Gb]
lemma Tw{n:vK}:jK (@Dw n):=by intro x y h;rw[<-Mu x,<-Mu y];congr 1
def CL{n:vK}(p:Ds n)(k:vK):vK:=if h:0<k/\k<2*n+1 then Dw (p.1.symm (Gb k h.1 h.2))else 0
section
variable{n:vK}(p:Ds n)
lemma Kl(k:vK)(Z:0<k)(Y:k<2*n+1):0<CL p k/\CL p k<2*n+1:=by rw[CL,tA ⟨Z,Y⟩];exact Ke _
lemma LL{i j:vK}(Z:0< i/\i<2*n+1)(Y:0<j/\j<2*n+1)(h:CL p i=CL p j):i=j:=by simp only[CL,tA Z,tA Y]at h;simpa only[Je]using x5 Dw (p.1.symm.injective (Tw h))
lemma QD{i:vK}(Y:0< i/\i<2*n+1):CL p (2*n+1-i)=2*n+1-CL p i:=by(have X:0<2*n+1-i/\2*n+1-i<2*n+1:=by omega);(have V:Gb (2*n+1-i) X.1 X.2=AZ (Gb i Y.1 Y.2):=by apply Tw;rw[Je,Jj,Je]);have Z:=(p⁻¹:Ds n).2 (Gb i Y.1 Y.2);simp only[CL,tA Y,tA X,V];change Dw (((p⁻¹:Ds n).1) (AZ _))=_;rw[Z,Jj];rfl
end
section
variable{n:vK}(ω:An n)
include ω
def MQ(k:vK):zC:=decide (1<k/\(ω.map wS).idxOf (k-1)<(ω.map wS).idxOf (k-2))
def AW(k:vK):zC:=if k=0\/2*n+1<=k then zH else if k<=n then MQ ω k else !(MQ ω (2*n+1-k))
lemma Ig{i:vK}(Z:0< i/\i<2*n+1):AW ω (2*n+1-i)=!(AW ω i):=by grind[AW]
def eta(p:Ds n):AJ (2*n+1) (AW ω):=I6 (AW ω) (CL p) (λ k Z Y=>(Kl p k Z Y).1) (λ _ _ Z Y X V=>LL p ⟨Z,Y⟩ ⟨X,V⟩)
end
@[simp]theorem Pt{n:vK}(p:Ds n)(x:EV n):CL p (Dw x)=Dw (p.1.symm x):=by rw[CL,tA (Ke x),Mu]
def A1(M:vK)(u:AF):=∀i,0< i->i<M->u (M-i)=!(u i)
section
variable{n:vK}{u:AF}(Z:A1 (2*n+1) u)(p:Ds n)
include Z p
lemma NL(t k:vK)(X:k<=2*n+1):Am (2*n+1) u (CL p) t k↔Am (2*n+1) u (CL p) (2*n-t) (2*n+1-k):=by rcases qK k with rfl|h₀;{simp[Am]};rcases tC X with rfl|hh;{simp[Am]};(have V:0<2*n+1-k/\2*n+1-k<2*n+1:=by omega);have Y:=Kl p k h₀ hh;simp only[Am,QD p ⟨h₀,hh⟩,Z k h₀ hh];cases u k<;>simp<;>omega
lemma Pe{a b:vK}(T:(a,b)∈Cw (2*n+1) u (CL p)):(2*n+1-b,2*n+1-a)∈Cw (2*n+1) u (CL p):=by obtain⟨⟨Y,U⟩,t,S,R,Q⟩:=T;change a<b at Y;change b<=2*n+1 at U;refine⟨⟨by dsimp;lia,by dsimp;lia⟩,2*n-t,(NL Z p t b U).mp R,(NL Z p t a (by lia)).mp S,?_⟩;intro k P O N;(have X:a<2*n+1-k:=by lia);(have V:2*n+1-k<b:=by lia);apply Q (2*n+1-k) X V;apply(NL Z p t (2*n+1-k) (by lia)).mpr;rwa[show 2*n+1-(2*n+1-k)=k by lia]
end
lemma Mp{n:vK}(Z:An n)(p:Ds n){a b:vK}(Y:(a,b)∈(eta Z p).AA):(2*n+1-b,2*n+1-a)∈(eta Z p).AA:=Pe (u:=AW Z) (λ _ a b=>Ig Z ⟨a,b⟩) p Y
end
section
open AL Cz
def ET(M:vK)(u:AF)(v:vK->vK):Prop:=∀a k b,0<a->a<k->k<b->b<M->v b<v a->(u k=zS->v b<v k)/\(u k=zH->v k<v a)
set_option maxHeartbeats 800000 in
lemma NG{M u v x y}(U:ET M u v)(N:0<x/\x<M)(L:0<y/\y<M)(K:x<y)(T:v y<v x){e}(mem:e∈Cw M u v):BO u e y=zH->BO u e x=zH:=by obtain⟨a,b⟩:=e;obtain⟨⟨S,R⟩,t,X,V,Y⟩:=mem;change a<b at S;change b<=M at R;unfold ET at U;intro Z;by_contra! A6;simp only[zM]at A6;unfold BO at Z A6;dsimp only at Z A6;have Q(k)(P:a<k)(O:k<b):=Y k P O;simp only[Am]at X V Q;cases ca:u a<;>cases cb:u b<;>cases cx:u x<;>cases cy:u y<;>simp only[ca,cb,cx,cy,zQ,zO]at Z A6 X V<;>split_ifs at Z A6<;>grind(splits:=10)only
lemma Ls{M u v w}(T:ET M u v)(S:Cw M u v=Cw M u w)(inj:∀x y,0<x->x<M->0<y->y<M->w x=w y->x=y){a b}(Y:0<a/\a<M)(X:0<b/\b<M)(U:a<b)(V:v b<v a):w b<w a:=by by_contra! Z;have lt:=Z.lt_of_ne (λ e=>U.ne (inj a b Y.1 Y.2 X.1 X.2 e));obtain⟨e,mem,R,Q⟩:=Lf (u:=u) X Y lt;rw[<-S]at mem;rw[NG T Y X U V mem R]at Q;contradiction
end
open AL
section
variable{M u}(T:AJ M u)
include T
def Gk(p q:vK):Prop:=∃e∈T.AA,Bn M u e.1 e.2 p/\CO M u e.1 e.2 q
def CF:vK->vK->Prop:=y9 (Gk T)
def JI(k:vK):xA AQ:={e|e∈T.AA/\BO u e k=zH}
end
lemma Qn{M u}{T:AJ M u}{p q:vK}(h:Gk T p q):JI T p⊂JI T q:=by obtain⟨⟨a,b⟩,V,R,Q⟩:=h;have Z:=T.AG _ V;refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩;{rintro⟨l,r⟩⟨U,X⟩;have Y:=T.AG _ U;exact⟨U,Oj Z.1 Z.2 Y.1 Y.2 (T.Aj _ V _ U) R Q X⟩};{intro S;have P:(a,b)∈JI T q:=⟨V,TW Z.1 Q⟩;rw[<-S]at P;have O:=P.2;rw[Sv Z.1 R]at O;contradiction}
lemma R6 {M u}(T:AJ M u):∀x,¬CF T x x:=by
 have Z {x y}(h:CF T x y):JI T x ⊂ JI T y:=by
  induction h with
  |single e=>exact Qn e
  |tail _ e Y=>exact t6 Y (Qn e)
 exact λ x h=>(tZ (JI T x)) (Z h)
section
variable{M u}{T:AJ M u}{x y k:vK}
lemma Nw(h:Gk T x y)(U:y<k)(S:k<x):(u k=zS->Gk T x k)/\(u k=zH->Gk T k y):=by obtain⟨⟨a,b⟩,Z,Y,X⟩:=h;have P:a<b:=(T.AG _ Z).1;(have R:a<k:=by unfold CO at X;dsimp at X;grind);(have Q:k<b:=by unfold Bn at Y;dsimp at Y;grind);exact⟨λ V=>⟨_,Z,Y,yP ⟨R,Q,V⟩⟩,λ V=>⟨_,Z,yP ⟨R,Q,V⟩,X⟩⟩
lemma Rt (h:CF T x y)
    (Z:y < k) (Y:k < x):
    (u k=zS→CF T x k)∧(u k=zH→CF T k y):=by
  induction h with
  | single e =>
    exact ⟨λ h => .single ((Nw e Z Y).1 h),λ h => .single ((Nw e Z Y).2 h)⟩
  | @tail m y hprev e ih =>
    rcases t7 m k with hm|rfl|hm
    · obtain ⟨X,V⟩:=ih hm
      exact ⟨X,λ h => .tail (V h) e⟩
    · exact ⟨λ _ => hprev,λ _ => .single e⟩
    · obtain ⟨X,V⟩:=Nw e Z hm
      exact ⟨λ h => .tail hprev (X h),λ h => .single (V h)⟩
end
section
variable{M u}(T:AJ M u)
include T
def EG(x y:vK):Prop:=CF T x y\/(x<y/\¬CF T y x)
lemma QP(x):¬EG T x x:=by simp[EG,R6]
lemma Qa{x y:vK}(h:x≠y):EG T x y\/EG T y x:=by unfold EG;rcases t5 h with h|h<;>tauto
end
lemma WP{M u}{T:AJ M u}{x y z:vK}(h:EG T x y)(g:EG T y z):EG T x z:=by(have split{a b k:vK}(h:CF T a b)(V:b<k)(Z:k<a):CF T a k\/CF T k b:=by have Y:=Rt h V Z;cases hu:u k;{exact yP (Y.2 hu)};{exact yO (Y.1 hu)});have U{a b c:vK}:CF T a b->CF T b c->CF T a c:=Relation.TransGen.trans;unfold EG at*;by_contra! X;rcases t7 x y with xy|xy|yx<;>rcases t7 y z with yz|yz|zy<;>rcases t7 x z with xz|xz|zx<;>grind[R6]
section
variable{M u}(T:AJ M u)
include T
open scoped Classical in
def Rz(k:vK):wX vK:=(w0 0 M).filter λ i=>EG T i k
def Bq(k:vK):vK:=(Rz T k).card+1
lemma Kd(k:vK):0<Bq T k:=yL _
lemma E5{x y:vK}(Z:0<x/\x<M)(h:EG T x y):Bq T x<Bq T y:=by apply yF;apply w9;rw[k5];refine⟨x,kP.mpr ⟨kN.mpr Z,h⟩,?_⟩;intro i Y;obtain⟨mem,lt⟩:=kP.mp Y;exact kO.mpr ⟨λ e=>QP T x (e▸lt),kP.mpr ⟨mem,WP lt h⟩⟩
lemma GG{x y:vK}(Y:0<x/\x<M)(X:0<y/\y<M):Bq T x<Bq T y↔EG T x y:=by refine⟨λ V=>?_,E5 T Y⟩;(have Z:x≠y:=by rintro rfl;omega);exact(Qa T Z).resolve_right (λ h=>(Nat.not_le_of_gt V) (E5 T X h).le)
lemma Jb{x y:vK}(Z:0<x/\x<M)(Y:0<y/\y<M)(h:Bq T x=Bq T y):x=y:=by by_contra ne;rcases Qa T ne with hl|hl;{exact(E5 T Z hl).ne h};{exact(E5 T Y hl).ne h.symm}
lemma EH{x:vK}(Y:0<x/\x<M):0<Bq T x/\Bq T x<M:=by(have Z:Rz T x⊂w0 0 M:=by rw[k5];refine⟨x,kN.mpr Y,λ i X=>?_⟩;obtain⟨mem,lt⟩:=kP.mp X;exact kO.mpr ⟨λ e=>QP T x (e▸lt),mem⟩);have h:=w9 Z;rw[Nat.card_Ioo]at h;exact⟨Kd _ _,by unfold Bq;omega⟩
lemma P6:ET M u (Bq T):=by intro a k b V U S Q X;have h:=(GG T (by lia:0<b/\b<M) (by lia:0<a/\a<M)).mp X;have R:CF T b a:=h.resolve_right (by lia);obtain⟨Z,Y⟩:=Rt R U S;exact⟨λ h=>E5 T (by lia) (yO (Z h)),λ h=>E5 T (by lia) (yO (Y h))⟩
lemma Mr:T=I6 u (Bq T) (λ k _ _=>Kd T k) (λ _ _ Y X V U=>Jb T ⟨Y,X⟩ ⟨V,U⟩):=by apply(OD ..).mpr;intro e S i j R Q;have P:=T.AG e S;(have Z:0< i/\i<M:=by unfold Bn at R;unfold AR at P;grind);exact E5 T Z (yO (.single ⟨e,S,R,Q⟩))
end
end AN
namespace Cz
abbrev Ae(n:vK):=wL (2*n)
def Co(n:vK):EV n≃Ae n where
 toFun x:=⟨if x.1.2 then x.1.1 else 2*n-1-x.1.1,by have:=x.2;split<;>omega⟩
 invFun x:=⟨if x.1<n then(x.1,zS)else(2*n-1-x.1,zH),by have:=x.2;split<;>simp<;>omega⟩
 left_inv:=by grind
 right_inv:=by grind
def BU{n:vK}(x:Ae n):Ae n:=⟨2*n-1-x.1,by have:=x.2;omega⟩
@[simp]theorem PZ{n:vK}(x:Ae n):BU (BU x)=x:=by apply wM;dsimp[BU];omega
@[simp]theorem Ia{n:vK}(x y:Ae n):BU x<BU y↔y<x:=by change 2*n-1-x.1<2*n-1-y.1↔y.1<x.1;have:=x.2;have:=y.2;omega
lemma Jp{n:vK}(x:EV n):Co n (AZ x)=BU (Co n x):=by grind[Co,BU,AZ]
def A7(n:vK):Ad n→*z8 (Ae n):=(wD (Co n)).toMonoidHom.comp (If n)
lemma LK{n:vK}(w:Ad n)(x:EV n):A7 n w (Co n x)=Co n (If n w x):=by simp[A7,wD]
@[simp]theorem FR{n:vK}(w:Ad n)(x:Ae n):A7 n w (BU x)=BU (A7 n w x):=by obtain⟨x,rfl⟩:=(Co n).surjective x;rw[<-Jp,LK,LK,P4 w x,Jp]
def BM{n:vK}(i:wL n):Ae n:=⟨i.1,by omega⟩
def BT{n:vK}(i:wL n):Ae n:=⟨i.1+1,by omega⟩
lemma Fg{n:vK}(i:wL n)(x:Ae n):(A7 n (simple i) x).1=if x.1=i.1\/x.1=2*n-2-i.1 then x.1+1 else if x.1=i.1+1\/x.1=2*n-1-i.1 then x.1-1 else x.1:=by obtain⟨⟨⟨k,b⟩,Z⟩,rfl⟩:=(Co n).surjective x;rw[LK,P5];have Y:=i.2;cases b<;>simp only[Co,Equiv.coe_fn_mk,X2,zI,tG,tJ]<;>unfold AY<;>split_ifs<;>simp_all<;>omega
section
open scoped symmDiff
def CC{n:vK}(x y:Ae n):wX (Ae n×Ae n):={(x,y),(y,x),(BU x,BU y),(BU y,BU x)}
@[simp]theorem Ti{n:vK}(x y:Ae n):CC y x=CC x y:=by ext t;simp only[CC,kS,kX];tauto
@[simp]theorem X_{n:vK}(x y:Ae n):CC (BU x) (BU y)=CC x y:=by ext t;simp only[CC,kS,kX,PZ];tauto
lemma Sm{n:vK}(x y a b:Ae n):CC x y=CC a b↔(x,y)∈CC a b:=by constructor;{intro h;rw[<-h];simp[CC]};{simp only[CC,kS,kX,y5];rintro(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)<;>change CC _ _=CC _ _<;>simp only[Ti,X_]<;>rfl}
def Bf{n:vK}(u:Ad n)(x y:Ae n):Prop:=A7 n u⁻¹ x<A7 n u⁻¹ y
def Dg{n:vK}(u v:Ad n)(x y:Ae n):Prop:=¬(Bf u x y↔Bf v x y)
section
variable{n:vK}(u v:Ad n)(x y:Ae n)
include n
lemma NZ:Dg u v y x↔Dg u v x y:=by by_cases Y:x=y;{subst y;rfl};have Z(w:Ad n):A7 n w⁻¹ x≠A7 n w⁻¹ y:=(A7 n w⁻¹).injective.ne Y;unfold Dg Bf;rcases(Z u).lt_or_gt with h|h<;>rcases(Z v).lt_or_gt with X|X<;>grind
lemma QB:Dg u v (BU x) (BU y)↔Dg u v x y:=by simpa only[Dg,Bf,FR,Ia]using NZ u v x y
end
def DD{n:vK}(u v:Ad n):wX (wX (Ae n×Ae n)):=by exact(Finset.univ.filter (λ p:Ae n×Ae n=>Dg u v p.1 p.2)).image (λ p=>CC p.1 p.2)
lemma H5{n:vK}(u v:Ad n)(x y:Ae n):CC x y∈DD u v↔Dg u v x y:=by constructor;{intro h;obtain⟨⟨a,b⟩,X,V⟩:=kQ.mp h;have Y:Dg u v a b:=(kP.mp X).2;have Z:=(Sm a b x y).mp V;simp only[CC,kS,kX,y5]at Z;rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact Y};{exact(NZ ..).mp Y};{exact(QB ..).mp Y};{exact(NZ ..).mp ((QB ..).mp Y)}};{intro h;exact kQ.mpr ⟨(x,y),kP.mpr ⟨k0 _,h⟩,rfl⟩}
set_option maxHeartbeats 3000000 in
lemma ZP{n:vK}(i:wL n)(x y:Ae n):(¬(A7 n (simple i) x<A7 n (simple i) y↔x<y))↔(x,y)∈CC (BM i) (BT i):=by simp only[CC,kS,kX,y5,<-Fin.val_inj,wP,BM,BT,BU,Fg];have:=x.2;have:=y.2;have:=i.2;split_ifs<;>omega
section
variable{n:vK}(w:Ad n)
lemma Xm(x y a b:Ae n):(A7 n w⁻¹ x,A7 n w⁻¹ y)∈CC a b↔(x,y)∈CC (A7 n w a) (A7 n w b):=by(have h(s t:Ae n):A7 n w⁻¹ s=t↔s=A7 n w t:=by rw[t9];exact(A7 n w).symm_apply_eq);simp only[CC,kS,kX,y5,h,FR]
lemma JBK(i:wL n)(x y:Ae n):Dg (w*simple i) w x y↔CC x y=CC (A7 n w (BM i)) (A7 n w (BT i)):=by unfold Dg Bf;rw[fL,zZ,fA];simp only[z9];rw[ZP,Xm,Sm]
end
end
section
open scoped symmDiff
lemma Yp{n:vK}{w:wX (Ae n×Ae n)}{a b:Ad n}(h:w∈DD a b):∃x y,w=CC x y:=by obtain⟨⟨x,y⟩,_,rfl⟩:=kQ.mp h;exact⟨x,y,rfl⟩
def Iv{n:vK}(u:Ad n)(i:wL n):=CC (A7 n u (BM i)) (A7 n u (BT i))
lemma OT{n:vK}(u v:Ad n)(i:wL n):DD (u*simple i) v=DD u v∆{Iv u i}:=by ext z;by_cases Z:∃x y,z=CC x y;{obtain⟨x,y,rfl⟩:=Z;rw[kY,H5,H5];simp only[kX,Iv,<-JBK,Dg];tauto};{have X(a b:Ad n):z∉DD a b:=λ h=>Z (Yp h);have Y:z≠Iv u i:=λ h=>Z ⟨_,_,h⟩;simp[kY,X,Y]}
lemma JCB {N:vK}{p:wL N→wL N}
  (h:∀x y:wL N,y.1=x.1+1→p x < p y):xJ p:=by
 cases N with
 |zero=>intro x;exact x.elim0
 |succ N=>exact Fin.strictMono_iff_lt_succ.mpr λ i=>h _ _ rfl
lemma YS{n i j:vK}(X:i<j)(Z:j<n):(zX n) ⟨i,by lia⟩ ⟨j,Z⟩=(if i+1=j then if j+1=n then 4 else 3 else 2):=by change(if(⟨i,by lia⟩:wL n)=⟨j,Z⟩then 1 else if(i=n-1/\j=n-2\/j=n-1/\i=n-2)then 4 else if j+1=i\/i+1=j then 3 else 2)=_;(have Y:(⟨i,by lia⟩:wL n)≠⟨j,Z⟩:=by intro e;have h:i=j:=x5 wS e;lia);rw[tH Y];split_ifs<;>lia
lemma Wc {Z:Type*} [z4 Z] (s:wX Z) (a:Z):
    (s ∆ {a}).card < s.card↔a∈s:=by
  by_cases h:a∈s
  · have Y:s ∆ {a}=s.erase a:=by
      ext x; by_cases X:x=a <;> simp_all [kY,xX]
    simp only [Y,h,iff_true]; exact Finset.card_erase_lt_of_mem h
  · have Y:s ∆ {a}=insert a s:=by
      ext x; by_cases X:x=a <;> simp_all [kY]
    simp [Y,h]
namespace Gc
open Relation
lemma ON{α}(R:α->α->Prop)(h:α->vK)(lt:∀{x y},R x y->h y<h x)(x:α):∃t,y8 R x t/\∀y,¬R t y:=by by_cases AY:∃y,R x y;{obtain⟨y,Z⟩:=AY;obtain⟨t,p,q⟩:=ON R h lt y;exact⟨t,p.head Z,q⟩};{exact⟨x,.refl,λ y r=>AY ⟨y,r⟩⟩}termination_by h x decreasing_by exact lt Z
lemma Nk{α}(R:α->α->Prop)(h:α->vK)(lt:∀{x y},R x y->h y<h x)(DU:∀{x y z},R x y->R x z->∃t,y8 R y t/\y8 R z t)(x a b:α)(S:y8 R x a)(Q:y8 R x b)(Z:∀y,¬R a y)(Y:∀y,¬R b y):a=b:=by rcases S.cases_head with rfl|⟨y,X,P⟩<;>rcases Q.cases_head with rfl|⟨z,V,O⟩;{rfl};{exact(Z _ V).elim};{exact(Y _ X).elim};{obtain⟨t,N,M⟩:=DU X V;obtain⟨s,U,T⟩:=ON R h lt t;exact(Nk R h lt DU y a s P (N.trans U) Z T).trans (Nk R h lt DU z b s O (M.trans U) Y T).symm}termination_by h x decreasing_by all_goals apply lt;assumption
def D2{n}(g:Ad n)(x:vK):=if e:x<2*n then(A7 n g ⟨x,e⟩).1 else 0
lemma M0{n}(g:Ad n)(i:wL n)(x:vK)(h:x<2*n):D2 (g*simple i) x=D2 g (if x=i.1\/x=2*n-2-i.1 then x+1 else if x=i.1+1\/x=2*n-1-i.1 then x-1 else x):=by let t:Ae n:=⟨x,h⟩;have e:=Fg i t;change(A7 n (simple i) t).1=_ at e;rw[<-show t.1=x from rfl]at*;rw[<-e,D2,tA t.2,fA,z9,D2,tA (wO _)]
def DH{n}(g:Ad n)(i:wL n):=D2 g (i.1+1)<D2 g i.1
def DS{n}(x y:Ad n):=∃i:wL n,DH x i/\y=x*simple i
lemma U3{n}(g:Ad n){x}(Z:x<2*n):D2 g (2*n-1-x)=2*n-1-D2 g x:=by let z:Ae n:=⟨x,Z⟩;change D2 g (BU z).1=2*n-1-D2 g z.1;rw[D2,tA (wO _),D2,tA (wO _)];exact x5 wS (FR g z)
def IV {n} (g:Ad n):An n→Prop
 | [] => xO
 | i::l => DH g i∧IV (g*simple i) l
lemma Bk {n}(g:Ad n)(l:An n)(Z:IV g l):
  y8 DS g (g*(Ap n).wordProd l):=by
 induction l generalizing g with
 |nil=>simpa using (ReflTransGen.refl:y8 DS g g)
 |cons i l Y=>
  rw [z2,←fJ]
  exact (Y _ Z.2).head ⟨i,Z.1,rfl⟩
lemma PO{n}{g:Ad n}{i j:wL n}(l k:An n)(Z:IV (g*simple i) l)(Y:IV (g*simple j) k)(X:(Ap n).wordProd (i::l)=(Ap n).wordProd (j::k)):∃t,y8 DS (g*simple i) t/\y8 DS (g*simple j) t:=by refine⟨_,Bk _ _ Z,?_⟩;rw[fJ,<-z2,X,z2,<-fJ];exact Bk _ _ Y
lemma S2{n}{g:Ad n}{i j:wL n}(T:i<j)(a:DH g i)(b:DH g j):∃t,y8 DS (g*simple i) t/\y8 DS (g*simple j) t:=by have V:=@YS n i.1 j.1 T j.2;(have Z(m:vK)(h:(zX n) i j=m):=by have e:=(Ap n).wordProd_braidWord_eq i j;rw[zY,zY,(zX n).symmetric j i,h]at e;exact e);have:=i.2;have:=j.2;by_cases X:i.1+1=j.1;{rw[tI X]at V;unfold DH at a b;rw[<-X]at b;by_cases Y:j.1+1=n;{rw[tI Y]at V;have S:=U3 g (x:=i.1) (by omega);have R:=U3 g (x:=j.1) (by omega);rw[show 2*n-1-i.1=i.1+3 by omega]at S;rw[show 2*n-1-j.1=i.1+2 by omega,<-X]at R;(have U:D2 g i.1<2*n:=by rw[D2,tA (by omega)];exact wO _);(have o:D2 g (i.1+1+1+1)<D2 g (i.1+1+1):=by change D2 g (i.1+3)<D2 g (i.1+2);omega);refine PO [j,i,j] [i,j,i] ?_ ?_ (Z 4 V);(all_goals simp(disch:=omega)only[IV,DH,M0,<-X,tI,tH,tJ,tG,fW,f2,fU,tE,add_sub_cancel,x2]);{exact⟨o.trans (b.trans a),o.trans b,b⟩};{exact⟨b.trans a,o.trans (b.trans a),o⟩}};{rw[tH Y]at V;refine PO [j,i] [i,j] ?_ ?_ (Z 3 V).symm;(all_goals simp(disch:=omega)only[IV,DH,M0,<-X,tI,tH,tJ,tG,fW,f2,fU,tE,add_sub_cancel,x2]);all_goals omega}};{rw[tH X]at V;change i.1<j.1 at T;refine PO [j] [i] ?_ ?_ (Z 2 V);all_goals simp(disch:=omega)only[IV,DH,M0,tH,x2]at*<;>assumption}
lemma JCH{n}{g y z:Ad n}(a:DS g y)(b:DS g z):∃t,y8 DS y t/\y8 DS z t:=by obtain⟨i,Z,rfl⟩:=a;obtain⟨j,Y,rfl⟩:=b;rcases t7 i j with h|rfl|h;{exact S2 h Z Y};{exact⟨_,.refl,.refl⟩};{simpa only[xX]using S2 h Y Z}
lemma TX{n}(g:Ad n)(i:wL n):DH g i↔A7 n g (BT i)<A7 n g (BM i):=by have:=i.2;simp only[DH,D2,tA (by omega:i.1+1<2*n),tA (by omega:i.1<2*n)];rfl
lemma U9{n}(g:Ad n)(i:wL n):(DD (g*simple i) 1).card<(DD g 1).card↔A7 n g (BT i)<A7 n g (BM i):=by rw[OT,Wc,Iv,H5];(have first:Bf g (A7 n g (BM i)) (A7 n g (BT i)):=by simpa[Bf]using(show BM i<BT i from qZ _));unfold Dg;simp only[first,true_iff];simp only[Bf,inv_one,fB,Equiv.Perm.one_apply,fP];exact le_iff_lt_or_eq.trans (or_iff_left ((A7 n g).injective.ne (Fin.ne_of_gt (qZ _))))
lemma SV{n}{x y:Ad n}(e:DS x y):(DD y 1).card<(DD x 1).card:=by obtain⟨i,h,rfl⟩:=e;exact(U9 x i).mpr ((TX x i).mp h)
lemma DZ{n}(x:Ad n)(i:wL n):DS x (x*simple i)\/DS (x*simple i) x:=by by_cases h:DH x i;{exact yO ⟨i,h,rfl⟩};refine yP ⟨i,?_,((Ap n).simple_mul_simple_cancel_right i).symm⟩;have X:=i.2;(have ne:D2 x (i.1+1)≠D2 x i.1:=by intro Y;apply(show BT i≠BM i by intro Z;have:=x5 wS Z;dsimp[BT,BM]at this;lia);apply(A7 n x).injective;apply wM;simpa only[BT,BM,D2,tA (by lia:i.1+1<2*n),tA (by lia:i.1<2*n)]using Y);unfold DH at*;simp(disch:=lia)only[M0,tJ,tG,tI,tH,fW,f2,fU,tE,add_sub_cancel];lia
lemma Tq(n:vK):jK (A7 n):=by apply(injective_iff_map_eq_one _).2;intro g T;choose f moves Aa using ON (@DS n) (λ x=>(DD x 1).card) SV;have Z:=Nk (@DS n) _ SV JCH;have Y{x y:Ad n}(e:DS x y):f x=f y:=Z x _ _ (moves x) ((moves y).head e) (Aa _) (Aa _);(have U(x:Ad n):f x=f 1:=by apply(Ap n).simple_induction_right (p:=λ y=>f y=f 1) x rfl;intro v i h;rcases DZ v i with a|b;{exact(Y a).symm.trans h};{exact(Y b).trans h});(have X(x:Ad n)(h:A7 n x=1):x=f x:=by refine Z x _ _ .refl (moves x) ?_ (Aa x);rintro y⟨i,s,_⟩;have V:=(TX x i).mp s;rw[h]at V;exact(Nat.not_lt_of_ge (Nat.le_succ i.1)) V);exact(X g T).trans ((U g).trans (X 1 (fB _)).symm)
lemma U6{n}(p:z8 (Ae n))(Y:∀x,p (BU x)=BU (p x))(X:∀i:wL n,p (BM i)<p (BT i)):p=1:=by apply wB;(have Z:xJ p:=by apply JCB;intro x y V;by_cases BK:x.1<n;{exact(show y=BT ⟨x.1,BK⟩from wM V)▸X ⟨x.1,BK⟩};{let i:wL n:=⟨2*n-1-y.1,by have:=y.2;omega⟩;have a:x=BU (BT i):=wM (by dsimp[BU,BT,i];omega);have b:y=BU (BM i):=wM (by dsimp[BU,BM,i];omega);rw[a,b,Y,Y,Ia];exact X i});exact λ x=>tR (Z.le_id x) (Z.id_le x)
lemma Dv(n:vK):jL (Cg n):=by intro Y;let Z:=wD (Co n);let q:=Z (Y⁻¹).1;(have U(x:Ae n):q (BU x)=BU (q x):=by obtain⟨x,rfl⟩:=(Co n).surjective x;(have v(k:EV n):q (Co n k)=Co n ((Y⁻¹).1 k):=by simp[q,Z,wD]);rw[<-Jp,v,v,(Y⁻¹).2 x,Jp]);let F(g:Ad n):=q*(A7 n g);let f(g:Ad n):Lex (Ae n->Ae n):=toLex (F g);obtain⟨_,⟨g,rfl⟩,V⟩:=(Set.toFinite (Set.range f)).exists_minimal (Set.range_nonempty f);have X:=U6 (F g) (λ x=>by simp[F,FR,U]) (by intro i;apply t3;intro T;have ne:=(F g).injective.ne (show BM i≠BT i from Fin.ne_of_lt (qZ _));(have lt:f (g*simple i)<f g:=by refine⟨BM i,?_,?_⟩;{intro y S;change q (A7 n (g*simple i) y)=q (A7 n g y);rw[fA,z9];congr 2;apply wM;have:=i.2;change y.1< i.1 at S;rw[Fg i y];split_ifs<;>omega};{change q (A7 n (g*simple i) (BM i))<_;rw[fA,z9];(have R:A7 n (simple i) (BM i)=BT i:=by apply wM;rw[Fg i (BM i)];simp[BM,BT]);rw[R];exact t1 T ne.symm});exact lt.not_ge (V ⟨_,rfl⟩ lt.le));refine⟨g,xL (Z.injective ?_)⟩;change A7 n g=Z Y.1;change Z (Y⁻¹).1*A7 n g=1 at X;change Z (Y.1)⁻¹*A7 n g=1 at X;rw[t9,tQ]at X;exact X.symm
end Gc
def H8(n:vK):Ad n≃*Ds n:=MulEquiv.ofBijective (Cg n) ⟨λ _ _ h=>Gc.Tq n (x5 (λ z:Ds n=>(wD (Co n)) z.1) h),Gc.Dv n⟩
lemma Wl{n:vK}{u v:Ad n}(Y:u≠v):∃i:wL n,Iv u i∈DD u v:=by by_contra! h;let w:=v⁻¹*u;(have Z(i:wL n):A7 n w (BM i)<A7 n w (BT i):=by(have X:Bf u (A7 n u (BM i)) (A7 n u (BT i)):=by simpa[Bf]using(show BM i<BT i from qZ _));have V:=λ e=>h i ((H5 _ _ _ _).mpr e);change¬Dg u v _ _ at V;unfold Dg at V;simpa only[w,fA,z9,Bf]using(Classical.not_not.mp V).mp X);have U:=Gc.U6 (A7 n w) (FR w) Z;have T:w=1:=(Gc.Tq n) (U.trans (fB _).symm);exact Y (tQ.mp T).symm
lemma JAG{n:vK}(u:Ad n):DD u u=∅:=by simp[DD,Dg]
lemma JAQ {Z:Type*} [z4 Z] (a:Z) (s:wX Z):
  s.card≤(s ∆ {a}).card + 1:=by
 have Y:s ⊆ insert a (s ∆ {a}):=by intro b X; by_cases h:b=a <;> simp_all [kY]
 exact (w7 Y).trans (Finset.card_insert_le _ _)
lemma Wb {Z:Type*} [z4 Z] {a:Z} {s:wX Z} (Y:a∈s):
  (s ∆ {a}).card + 1=s.card:=by
 have X:s ∆ {a}=s.erase a:=by
  ext b
  by_cases h:b=a <;> simp_all [kY,xX]
 rw [X,Finset.card_erase_add_one Y]
lemma YD {n:vK}(u:Ad n)(l:An n):
  (DD u (u*(Ap n).wordProd l)).card≤l.length:=by
 induction l generalizing u with
 |nil=>simp [JAG]
 |cons i l Y=>
  rw [z2,←fJ]
  let v:=u*simple i*(Ap n).wordProd l
  have Z:=JAQ (Iv u i) (DD u v)
  rw [← OT] at Z
  exact Z.trans (Nat.succ_le_succ (Y _))
lemma Qm{n:vK}(u v:Ad n):(Ap n).length (u⁻¹*v)<=(DD u v).card:=by by_cases U:u=v;{subst v;simp};obtain⟨i,T⟩:=Wl U;let Z:=u*simple i;(have S:(DD Z v).card+1=(DD u v).card:=by rw[show Z=_ from rfl,OT];exact Wb T);have V:=Qm Z v;have Y:=(Ap n).length_mul_le (simple i) (Z⁻¹*v);(have X:simple i*(Z⁻¹*v)=u⁻¹*v:=by simp only[Z,fL,zZ,fJ,z0]);rw[X,CoxeterSystem.length_simple]at Y;omega termination_by(DD u v).card decreasing_by change(DD Z v).card<_;omega
lemma Mm{n:vK}(u v:Ad n):(Ap n).length (u⁻¹*v)=(DD u v).card:=by apply Nat.le_antisymm (Qm _ _);obtain⟨l,Y,Z⟩:=(Ap n).exists_isReduced (u⁻¹*v);(have X:u*(Ap n).wordProd l=v:=by rw[<-Z];simp);have V:=YD u l;rwa[X,<-Y.eq,<-Z]at V
end
open scoped symmDiff
lemma Gc.TM{n}(g:Ad n)(i:wL n):(Ap n).length (g*simple i)<(Ap n).length g↔A7 n g (BT i)<A7 n g (BM i):=by simpa only[<-Mm,fN,CoxeterSystem.length_inv]using Gc.U9 g i
def Fo{n:vK}(w:Ad n):=DD 1 w
lemma P8{n:vK}(w:Ad n):(Ap n).length w=(Fo w).card:=by simpa[Fo]using Mm 1 w
lemma Uo{n:vK}(u v:Ad n):DD u v=Fo u∆Fo v:=by ext z;by_cases Z:∃x y,z=CC x y;{obtain⟨x,y,rfl⟩:=Z;simp only[kY,Fo,H5,Dg];tauto};{(have Y(a b:Ad n):z∉DD a b:=by intro h;obtain⟨⟨x,y⟩,_,rfl⟩:=kQ.mp h;exact Z ⟨x,y,rfl⟩);simp[kY,Y,Fo]}
lemma VH{Z:Type*}[z4 Z](A B:wX Z):A.card+(A∆B).card=B.card↔A⊆B:=by rw[Finset.symmDiff_def,kG];{have T:=kC A B;have Y:=kC B A;rw[kK B A]at Y;constructor;{intro h;(have X:(A\B).card=0:=by omega);exact k3.mp (w4.mp X)};{grind(splits:=3)only[k3.mpr,Finset.card_sdiff_add_card_eq_card]}};{apply kH.mpr;intro a V U;exact(kW.mp V).2 (kW.mp U).1}
lemma Uf{n:vK}(u v:Ad n):(Ap n).length u+(Ap n).length (u⁻¹*v)=(Ap n).length v↔Fo u⊆Fo v:=by rw[P8 u,P8 v,Mm,Uo,VH]
lemma I5{n:vK}{x y:Ae n}(Z:x<y)(w:Ad n):CC x y∈Fo w↔Bf w y x:=by rw[Fo,H5];have Y:A7 n w⁻¹ x≠A7 n w⁻¹ y:=(A7 n w⁻¹).injective.ne Z.ne;simp[Dg,Bf,Z,fP,le_iff_lt_or_eq,Z.ne.symm]
lemma NK{n:vK}(u v:Ad n):(Ap n).length u+(Ap n).length (u⁻¹*v)=(Ap n).length v↔∀x y:Ae n,x<y->Bf u y x->Bf v y x:=by rw[Uf];constructor;{intro h x y Z U;exact(I5 Z _).mp (h ((I5 Z _).mpr U))};{intro h z X;obtain⟨⟨x,y⟩,V,rfl⟩:=kQ.mp X;have Y:CC x y∈Fo u:=X;rcases t7 x y with Z|rfl|hyx;{exact(I5 Z _).mpr (h _ _ Z ((I5 Z _).mp Y))};{have:Dg 1 u x x:=(H5 ..).mp Y;simp[Dg,Bf]at this};{rw[Ti]at Y⊢;exact(I5 hyx _).mpr (h _ _ hyx ((I5 hyx _).mp Y))}}
end Cz
namespace AN
section
open AL Cz
def BW{M u}(T:AJ M u):Prop:=∀a b,(a,b)∈T.AA->(M-b,M-a)∈T.AA
abbrev Cn{n:vK}(Z:An n):={T:AJ (2*n+1) (AW Z)//BW T}
lemma Kf{n:vK}(x:EV n):Dw x=(Co n x).1+1:=by grind[Dw,Co]
namespace CX
abbrev FL{n:vK}(u:AF):={T:AJ (2*n+1) u//BW T}
section
variable{n:vK}{u:AF}(Z:A1 (2*n+1) u)
include Z
lemma Qr{T:@FL n u}{i j:vK}(h:Gk T.1 i j):Gk T.1 (2*n+1-j) (2*n+1-i):=by obtain⟨⟨a,b⟩,e,X,V⟩:=h;obtain⟨U,S⟩:=T.1.AG _ e;change a<b at U;change b<=2*n+1 at S;refine⟨_,T.2 a b e,?_,?_⟩;{dsimp[Bn,CO]at V⊢;rw[Z j (by omega) (by omega)];rcases V with⟨eq|eq,_,_,Y⟩|⟨R,Q,Y⟩<;>simp[Y]<;>omega};{dsimp[Bn,CO]at X⊢;rw[Z i (by omega) (by omega)];rcases X with⟨eq|eq,_,_,Y⟩|⟨R,Q,Y⟩<;>simp[Y]<;>omega}
lemma Q3 {T:@FL n u}{i j:vK}
  (h:CF T.1 i j):CF T.1 (2*n+1-j) (2*n+1-i):=by
 induction h with
 |single h=>exact .single (Qr Z h)
 |tail _ h Y=>exact (Relation.TransGen.single (Qr Z h)).trans Y
lemma Pm(T:@FL n u){x y:vK}(V:x<=2*n+1)(U:y<=2*n+1)(h:EG T.1 x y):EG T.1 (2*n+1-y) (2*n+1-x):=by rcases h with Y|⟨S,X⟩;{exact yO (Q3 Z Y)};{refine yP ⟨by lia,λ f=>X ?_⟩;simpa only[show 2*n+1-(2*n+1-x)=x by lia,show 2*n+1-(2*n+1-y)=y by lia]using Q3 Z f}
end
section
variable{n:vK}{u:AF}(T:@FL n u)
include T
def O_(x:Ae n):Ae n:=⟨Bq T.1 (x.1+1)-1,by have h:=x.2;have Z:=EH T.1 (x:=x.1+1) (by omega:0<x.1+1/\x.1+1<2*n+1);omega⟩
lemma TK(x y:Ae n):O_ T x<O_ T y↔EG T.1 (x.1+1) (y.1+1):=by have Y:=x.2;have X:=y.2;have V:=EH T.1 (x:=x.1+1) (by lia);have Z:=EH T.1 (x:=y.1+1) (by lia);rw[<-GG T.1 (by lia) (by lia)];change Bq T.1 (x.1+1)-1<Bq T.1 (y.1+1)-1↔_;lia
def KK:z8 (Ae n):=by(have inj:jK (O_ T):=by intro i j e;have h:=x5 wS e;change Bq T.1 (i.1+1)-1=Bq T.1 (j.1+1)-1 at h;have Z:=Jb T.1 (x:=i.1+1) (y:=j.1+1) (by grind) (by grind);have:=Kd T.1 (i.1+1);have:=Kd T.1 (j.1+1);exact wM (by omega));exact wC _ ⟨inj,wV.mp inj⟩
end
section
variable{n:vK}{u:AF}(Z:A1 (2*n+1) u)(T:@FL n u)
include Z T
lemma V3(x:Ae n):KK T (BU x)=BU (KK T x):=by let Q:=KK T;(have X(i j:Ae n)(h:Q i<Q j):Q (BU j)<Q (BU i):=by apply(TK T _ _).mpr;have R:=Pm Z T (x:=i.1+1) (y:=j.1+1) (by have:=i.2;lia) (by have:=j.2;lia) ((TK T _ _).mp h);(have V(k:Ae n):(BU k).1+1=2*n+1-(k.1+1):=by change(2*n-1-k.1)+1=_;have P:=k.2;lia);simpa only[V]using R);(have Y:xJ (λ k:Ae n=>BU (Q (BU (Q.symm k)))):=by intro i j U;apply(Ia _ _).mpr;apply X;simpa using U);have S:=x7 Y.eq_id (Q x);change BU (Q (BU (Q.symm (Q x))))=Q x at S;rw[Q.symm_apply_apply]at S;change Q (BU x)=BU (Q x);rw[<-S,PZ]
def Et:Ds n:=(⟨(Co n).trans ((KK T).trans (Co n).symm),by intro x;apply(Co n).injective;simp[Jp,V3 Z]⟩:Ds n)⁻¹
lemma FS{k:vK}(Y:0<k/\k<2*n+1):CL (Et Z T) k=Bq T.1 k:=by let x:=Gb k Y.1 Y.2;have X:(Co n x).1+1=k:=(Kf x).symm.trans (Je ..);have V:=Pt (Et Z T) x;rw[Je]at V;rw[V,Kf];change(Co n ((Co n).symm (KK T (Co n x)))).1+1=_;rw[wA];change Bq T.1 ((Co n x).1+1)-1+1=_;rw[X];have U:=EH T.1 Y;omega
end
end CX
lemma Qp{n u}(Z:A1 (2*n+1) u)(T:CX.FL (n:=n) u):I6 u (CL (CX.Et Z T)) (λ k a b=>(Kl _ k a b).1) (λ _ _ a b c d=>LL _ ⟨a,b⟩ ⟨c,d⟩)=T.1:=by symm;apply(OD ..).mpr;intro e Y i j s t;have:=T.1.AG e Y;rw[CX.FS Z T (by unfold Bn at s;unfold AR at*;grind),CX.FS Z T (by unfold CO at t;unfold AR at*;grind)];exact E5 T.1 (by unfold Bn at s;unfold AR at*;grind) (yO (.single ⟨e,Y,s,t⟩))
def Et{n:vK}{Z:An n}(T:Cn Z):Ds n:=CX.Et (λ _ a b=>Ig Z ⟨a,b⟩) T
lemma FS{n:vK}{Z:An n}(T:Cn Z){k:vK}(Y:0<k/\k<2*n+1):CL (Et T) k=Bq T.1 k:=CX.FS (λ _ a b=>Ig Z ⟨a,b⟩) T Y
section
variable{n:vK}{ω:An n}(T:Cn ω)
include n
lemma L4:eta ω (Et T)=T.1:=Qp (λ _ a b=>Ig ω ⟨a,b⟩) T
lemma Kw:ET (2*n+1) (AW ω) (CL (Et T)):=by intro a k b Z Y X V;rw[FS T (by lia:0<a/\a<2*n+1),FS T (by lia:0<k/\k<2*n+1),FS T (by lia:0<b/\b<2*n+1)];exact P6 T.1 a k b Z Y X V
end
lemma Fd{n:vK}(w:Ad n)(k:Ae n):CL (Cg n w) (k.1+1)=(A7 n w⁻¹ k).1+1:=by obtain⟨x,rfl⟩:=(Co n).surjective k;rw[<-Kf,Pt,LK,Kf];change(Co n ((If n w)⁻¹ x)).1+1=_;rw[t9]
section
variable{n:vK}(ω:An n)
lemma PX{v w:Ad n}(Y:ET (2*n+1) (AW ω) (CL (Cg n v)))(h:eta ω (Cg n v)=eta ω (Cg n w)):(Ap n).length v+(Ap n).length (v⁻¹*w)=(Ap n).length w:=by apply(NK v w).mpr;intro a b Z X;have V:=a.2;have U:=b.2;have H:=Ls Y (x5 AJ.AA h) (λ _ _ x y z k=>LL (Cg n w) ⟨x,y⟩ ⟨z,k⟩) (a:=a.1+1) (b:=b.1+1) ⟨by lia,by lia⟩ ⟨by lia,by lia⟩ (yF Z) (by rw[Fd,Fd];exact yF X);rw[Fd,Fd]at H;exact Nat.lt_of_succ_lt_succ H
lemma Mq{p q:Ds n}(T:ET (2*n+1) (AW ω) (CL p))(S:ET (2*n+1) (AW ω) (CL q))(Y:eta ω p=eta ω q):p=q:=by obtain⟨v,rfl⟩:=(H8 n).surjective p;obtain⟨w,rfl⟩:=(H8 n).surjective q;have X:=PX (v:=v) (w:=w) ω T Y;have V:=PX (v:=w) (w:=v) ω S Y.symm;(have U:(Ap n).length (v⁻¹*w)=(Ap n).length (w⁻¹*v):=by rw[<-(Ap n).length_inv (v⁻¹*w),fL,inv_inv]);have Z:=(Ap n).length_eq_zero_iff.mp (show(Ap n).length (v⁻¹*w)=0 by omega);exact x5 (H8 n) (tQ.mp Z)
end
def Vt{n:vK}(Z:An n):{p:Ds n//ET (2*n+1) (AW Z) (CL p)}≃Cn Z where
 toFun p:=⟨eta Z p.1,λ _ _=>Mp Z p.1⟩
 invFun T:=⟨Et T,Kw T⟩
 left_inv p:=by apply xL;apply Mq Z (Kw _) p.2;exact L4 _
 right_inv T:=xL (L4 T)
end
open AL
def A2(M x:vK):=0<x/\x<M
structure Bd(M:vK)where
 AM:vK->vK
 Dc:∀x,0<x->x<M->0<AM x
 inj:∀i j,0< i->i<M->0<j->j<M->AM i=AM j->i=j
def Bd.Al{M}(v:Bd M)(u:AF):=I6 u v.AM v.Dc v.inj
structure ES{M}(v w:Bd M)(i j:vK):Prop where
 Bf:v.AM i+1=v.AM j
 TT:w.AM j+1=w.AM i
 C2:∀p q,A2 M p->A2 M q->v.AM p<v.AM q->¬w.AM p<w.AM q->p=i/\q=j
 F_:∀p q,A2 M p->A2 M q->w.AM p<w.AM q->¬v.AM p<v.AM q->p=j/\q=i
lemma ES.symm{M v w i j}(h:@ES M v w i j):ES w v j i:=⟨h.TT,h.Bf,h.F_,h.C2⟩
lemma LU{M a b x}{u:AF}(Z:a<b)(Y:b<=M)(X:Bn M u a b x\/CO M u a b x):A2 M x/\a<=x/\x<=b:=by unfold A2 Bn CO at*;omega
lemma Ns{M v w i j a b u}(S:@ES M v w i j)(A6:(a,b)∈(v.Al u).AA)(Z:(a,b)∉(w.Al u).AA):Bn M u a b i/\CO M u a b j:=by have Y:=((v.Al u).AG _ A6).1;have X:=((v.Al u).AG _ A6).2;change a<b at Y;change b<=M at X;change(a,b)∈Cw M u v.AM at A6;change(a,b)∉Cw M u w.AM at Z;rw[H4 w.Dc w.inj Y X]at Z;push Not at Z;obtain⟨p,q,V,U,t⟩:=Z;have T:=(H4 v.Dc v.inj Y X).mp A6 p q V U;obtain⟨rfl,rfl⟩:=S.C2 p q (LU Y X (yO V)).1 (LU Y X (yP U)).1 T (by omega);exact⟨V,U⟩
lemma Yo{M t a b i j u}{v:vK->vK}(Z:Bn M u a b i)(Y:CO M u a b j)(X:Dz (Am M u v t) a b):v i<=t/\t<v j:=by obtain⟨U,T,V⟩:=X;unfold Am at U T V;unfold Bn at Z;unfold CO at Y;rcases Z with⟨_,_,_,_⟩|⟨_,_,_⟩<;>rcases Y with⟨_,_,_,_⟩|⟨_,_,_⟩<;>grind(splits:=24)only
lemma M3{M v w i j a b u}(V:@ES M v w i j)(A6:(a,b)∈(v.Al u).AA)(Z:(a,b)∉(w.Al u).AA):Dz (Am M u v.AM (v.AM i)) a b/\(a<=i/\i<=b)/\(a<=j/\j<=b):=by obtain⟨U,T⟩:=Ns V A6 Z;obtain⟨⟨S,R⟩,t,Y⟩:=A6;have X:=Yo (v:=v.AM) U T Y;have next:=V.Bf;(obtain rfl:t=v.AM i:=by omega);exact⟨Y,(LU S R (yO U)).2,(LU S R (yP T)).2⟩
lemma M6{P:vK->Prop}{i j a b c d:vK}(ne:i≠j)(p:Dz P a b)(q:Dz P c d)(Z:a<=i/\i<=b)(Y:a<=j/\j<=b)(X:c<=i/\i<=d)(V:c<=j/\j<=d):(a,b)=(c,d):=by(have l:a=c:=by rcases t7 a c with h|h|h;{exact wK (p.2.2 c h (by lia) q.1)};{exact h};{exact wK (q.2.2 a h (by lia) p.1)});(have r:b=d:=by rcases t7 b d with h|h|h;{exact wK (q.2.2 b (by lia) h p.2.1)};{exact h};{exact wK (p.2.2 d (by lia) h q.2.1)});exact y2 l r
lemma SZ{M v w i j u}(Y:@ES M v w i j)(ne:i≠j){e f:AQ}(X:e∈(v.Al u).AA)(V:e∉(w.Al u).AA)(U:f∈(v.Al u).AA)(T:f∉(w.Al u).AA):e=f:=by obtain⟨a,b⟩:=e;obtain⟨c,d⟩:=f;obtain⟨S,R,Q⟩:=M3 Y X V;obtain⟨P,Z,O⟩:=M3 Y U T;exact M6 ne S P R Q Z O
lemma Zn{M v w i j a b u}(U:i<j)(Y:@ES M v w i j)(A6:(a,b)∈(v.Al u).AA)(Z:(a,b)∉(w.Al u).AA):(if u i then a=i else a< i)/\(if u j then j<b else b=j):=by obtain⟨X,V⟩:=Ns Y A6 Z;obtain⟨_,T,S⟩:=M3 Y A6 Z;cases hi:u i<;>cases hj:u j<;>simp[Bn,CO,hi,hj]at X V⊢<;>omega
lemma YO{M v w i j c d u}(T:i<j)(X:@ES M v w i j)(Y:(c,d)∈(w.Al u).AA)(Z:(c,d)∉(v.Al u).AA):(if u i then c< i else c=i)/\(if u j then d=j else j<d):=by obtain⟨V,U⟩:=Ns X.symm Y Z;obtain⟨_,S,R⟩:=M3 X.symm Y Z;cases hi:u i<;>cases hj:u j<;>simp[Bn,CO,hi,hj]at V U⊢<;>omega
lemma XM{M v w i j u}(U:i<j)(T:@ES M v w i j):v.Al u=w.Al u\/∃q:AV M,q.i=i/\q.j=j/\Bz q (v.Al u) (w.Al u)/\(if u i then(q.a,q.r u)∈(w.Al u).AA else(q.i,q.s u)∈(w.Al u).AA):=by by_cases S:v.Al u=w.Al u;{exact yO S};right;obtain⟨⟨a,b⟩,A6,N⟩:=AJ.SR S;obtain⟨⟨c,d⟩,Z,P⟩:=AJ.SR (yM S);have R:=Zn U T A6 N;have Q:=YO U T Z P;let l:=min a c;let r:=max b d;(have L:l< i:=by cases hi:u i<;>simp[hi]at R Q<;>dsimp[l]<;>omega);(have K:j<r:=by cases hj:u j<;>simp[hj]at R Q<;>dsimp[r]<;>omega);have J:=((v.Al u).AG _ A6).2;have H:=((w.Al u).AG _ Z).2;change b<=M at J;change d<=M at H;let q:AV M:=⟨l,i,j,r,L,U,K,by dsimp[r];omega⟩;(have Y:((a,b)=(q.a,q.r u)/\(c,d)=(q.i,q.s u)/\u i=zH)\/((a,b)=(q.i,q.s u)/\(c,d)=(q.a,q.r u)/\u i=zS):=by cases hi:u i<;>cases hj:u j<;>simp[hi,hj]at R Q;all_goals simp[AV.r,AV.s,q,l,r,hi,hj]<;>omega);refine⟨q,rfl,rfl,⟨?_,?_⟩,?_⟩;{grind only};{intro e X V;constructor;{grind(splits:=3)only[SZ]};{intro G;by_contra h;have O:=SZ T.symm U.ne.symm G h Z P;rcases Y with f|f;{exact V (O.trans f.2.1)};{exact X (O.trans f.2.1)}}};{rcases Y with⟨_,h,k⟩|⟨_,h,k⟩<;>simpa[k,h]using Z}
def DY(k t:vK):=if t=k then k+1 else if t=k+1 then k else t
lemma XG(k t:vK):DY k (DY k t)=t:=by unfold DY;split_ifs<;>omega
def Bd.swap{M}(v:Bd M)(k:vK)(Z:0<k):Bd M where
 AM x:=DY k (v.AM x)
 Dc x l h:=by have:=v.Dc x l h;unfold DY;split_ifs<;>omega
 inj i j l h l' h' e:=by have Au:=x5 (DY k) e;simp only[XG]at Au;exact v.inj i j l h l' h' Au
lemma N1{M}(v:Bd M){i j:vK}(V:A2 M i)(R:A2 M j)(next:v.AM i+1=v.AM j):ES v (v.swap (v.AM i) (v.Dc i V.1 V.2)) i j:=by constructor;{exact next};{simp[Bd.swap,DY,<-next]};{intro p q U T Z S;change¬DY _ (v.AM p)<DY _ (v.AM q)at S;unfold DY at S;(have Y:v.AM p=v.AM i:=by split_ifs at S<;>lia);(have X:v.AM q=v.AM j:=by split_ifs at S<;>lia);exact⟨v.inj p i U.1 U.2 V.1 V.2 Y,v.inj q j T.1 T.2 R.1 R.2 X⟩};{intro p q U T Z S;change DY _ (v.AM p)<DY _ (v.AM q)at Z;unfold DY at Z;(have Y:v.AM p=v.AM j:=by split_ifs at Z<;>lia);(have X:v.AM q=v.AM i:=by split_ifs at Z<;>lia);exact⟨v.inj p j U.1 U.2 R.1 R.2 Y,v.inj q i T.1 T.2 V.1 V.2 X⟩}
end AN
namespace AL
section
variable{M}(q:AV M)(u:AF)
include q u
def EM:AQ:=if u q.i then(q.i,q.s u)else(q.a,q.r u)
def Dy:AQ:=if u q.i then(q.a,q.r u)else(q.i,q.s u)
lemma J8:A8 M u (EM q u) (Dy q u):=by cases h:u q.i<;>simp only[EM,Dy,h,tJ,tG,reduceCtorEq];{exact q.Av u};{exact Dk (q.Av u)}
end
def ER{M:vK}(u:AF)(q:AV M)(E F:xA AQ):Prop:=EM q u∈E/\Dy q u∈F/\∀e,e≠EM q u->e≠Dy q u->(e∈E↔e∈F)
lemma Ts{M u}{T U:AJ M u}{q}(f:Bz q T U)(Z:Dy q u∈U.AA):ER u q T.AA U.AA:=by have Y:=λ X V=>U.Aj _ X _ V (q.Av u);rcases f.JQ with⟨a,b⟩|⟨a,b⟩<;>cases k:u q.i<;>simp only[ER,EM,Dy,k,tJ,tG,zI]at Z⊢;{exact⟨a,b,f.Ec⟩};{exact wK (Y Z b)};{exact wK (Y b Z)};{exact⟨a,b,λ e n m=>f.Ec e m n⟩}
lemma Zb{M u}{T U:AJ M u}{q}(s:ER u q T.AA U.AA):Bz q T U:=by cases k:u q.i<;>simp only[ER,EM,Dy,k,tJ,tG,zI]at s;{exact⟨yO ⟨s.1,s.2.1⟩,s.2.2⟩};{exact⟨yP ⟨s.1,s.2.1⟩,λ e n m=>s.2.2 e m n⟩}
def Ck{M u}(T U:AJ M u):Prop:=∃q,Bz q T U/\Dy q u∈U.AA
abbrev As{M u}:=y8 (@Ck M u)
end AL
namespace AN
open AL
lemma ND{M u i j}{v w:Bd M}(Y:i<j)(X:ES v w i j):v.Al u=w.Al u\/Ck (v.Al u) (w.Al u):=by rcases XM (u:=u) Y X with V|⟨q,rfl,_,f,Z⟩;{exact yO V};{exact yP ⟨q,f,by cases flag:u q.i<;>simpa[Dy,flag]using Z⟩}
end AN
namespace AN
open AL Cz
namespace HK
lemma Hv {M u} (T:AJ M u) {x y} (X:A2 M y) (V:A2 M x) (U:y < x):
    CF T x y↔∀ e∈T.AA,BO u e x=zH→BO u e y=zH:=by
  constructor
  · intro f e Z
    have AY {a b} (n:Gk T a b):BO u e a=zH→BO u e b=zH:=by
      obtain ⟨⟨l,r⟩,d,S,R⟩:=n
      exact Oj (T.AG _ d).1 (T.AG _ d).2 (T.AG _ Z).1 (T.AG _ Z).2 (T.Aj _ d _ Z) S R
    clear X V U
    induction f with
    | single n => exact AY n
    | tail _ n Q => exact (AY n) ∘ Q
  · intro Y
    by_contra P
    have O:=E5 T X (yP ⟨U,P⟩)
    obtain ⟨e,Z,h,k⟩:=Lf (u:=u) V X O
    have mem:e∈T.AA:=by rw [Mr T];exact Z
    rw [Y _ mem h] at k;contradiction
def CA(u:AF)(x y a b:vK):=BO u (a,b) x=zH->BO u (a,b) y=zH
set_option maxHeartbeats 1200000 in
lemma JC3{M u x y}(q:AV M)(Z:y<x):let R:=CA u x y;R q.i (q.r u)->R q.a (q.s u)->(if u q.i then R q.a (q.r u)else R q.i (q.s u)):=by obtain⟨a,i,j,c,Y,X,V,U⟩:=q;dsimp only;cases hi:u i<;>cases hj:u j<;>simp[AV.r,AV.s,hi,hj,CA,BO];all_goals grind(splits:=48)
lemma IS {M u x y}{T:AJ M u}(h:CF T x y):A2 M x∧A2 M y:=by
 have AY {x y}(n:Gk T x y):A2 M x∧A2 M y:=by
  obtain ⟨⟨a,b⟩,X,Z,Y⟩:=n
  have V:=(T.AG _ X).2
  change b≤M at V
  unfold Bn at Z;unfold CO at Y;unfold A2;dsimp only at Z Y;omega
 induction h with
 |single n=>exact AY n
 |tail _ n U=>exact ⟨U.1,(AY n).2⟩
end HK
open HK in
lemma Xy{M u}{T U:AJ M u}(f:Ck T U){b a:vK}(Z:a<b)(h:CF T b a):CF U b a:=by obtain⟨q,F,DZ⟩:=f;obtain⟨X,V⟩:=IS h;rw[Hv U V X Z];have Y:=(Hv T V X Z).mp h;apply F.PG Y;intro s t;have H:=JC3 (u:=u) q Z s t;have o:=Y _ (Ts F DZ).1;cases c:u q.i<;>simp only[EM,c,zI,tG,tJ]at H o;{exact⟨o,H⟩};{exact⟨H,o⟩}
end AN
section
variable{I G:Type*}[Group G]{M:CoxeterMatrix I}(Z:CoxeterSystem M G)
def FO(x y:G):Prop:=Z.length x+Z.length (x⁻¹*y)=Z.length y
lemma YR(x z:G):Z.length z<=Z.length x+Z.length (x⁻¹*z):=by simpa using Z.length_mul_le x (x⁻¹*z)
lemma QH{x y:G}(h:FO Z x y)(ne:x≠y):∃i:I,Z.length (x*Z.simple i)=Z.length x+1/\FO Z x (x*Z.simple i)/\FO Z (x*Z.simple i) y:=by have X:x⁻¹*y≠1:=λ e=>ne (tQ.mp e);obtain⟨i,V⟩:=Z.exists_leftDescent_of_ne_one X;have DH:=(Z.isLeftDescent_iff).mp V;(have Y:(x*Z.simple i)⁻¹*y=Z.simple i*(x⁻¹*y):=by simp[fJ,Z.inv_simple]);have U:=YR Z (x*Z.simple i) y;rw[Y]at U;have T:=Z.length_mul_le x (Z.simple i);rw[Z.length_simple]at T;unfold FO at h⊢;refine⟨i,by lia,?_,?_⟩;{simp only[inv_mul_cancel_left,Z.length_simple];lia};{rw[Y];lia}
end
namespace AN
open AL Cz
def C7{n:vK}(g:Ad n):Bd (2*n+1)where
 AM:=CL (H8 n g)
 Dc x a b:=(Kl _ x a b).1
 inj p q a b c d eq:=LL _ ⟨a,b⟩ ⟨c,d⟩ eq
section
variable{n:vK}(g:Ad n)
lemma OH(x:Ae n):(C7 g).AM (x.1+1)=(A7 n g⁻¹ x).1+1:=Fd g x
lemma MJ(x:Ae n):(C7 g).AM ((A7 n g x).1+1)=x.1+1:=by simp[OH]
lemma SN{x:vK}(h:¬A2 (2*n+1) x):(C7 g).AM x=0:=by change CL _ _=_;exact x9 h
end
lemma JAR{M:vK}{v w:Bd M}(Z:∀x,v.AM x=w.AM x):v=w:=by cases v;cases w;congr 1;exact funext Z
lemma YF{n:vK}(g:Ad n)(i:wL n):let k:=i.1+1;let l:=2*n-1-i.1;C7 (g*simple i)=if k=l then(C7 g).swap k (by omega)else((C7 g).swap k (by omega)).swap l (by have:=i.2;omega):=by dsimp only;have X:=i.2;split;all_goals apply JAR;intro x;by_cases Z:A2 (2*n+1) x;{obtain⟨V,B_⟩:=Z;let y:Ae n:=⟨x-1,by omega⟩;(have Y:x=y.1+1:=by dsimp[y];omega);rw[Y,OH,fL,(Ap n).inv_simple,fA,z9,Fg];simp only[Bd.swap,OH,DY];split_ifs<;>omega};{rw[SN _ Z];simp only[Bd.swap,SN g Z,DY];split_ifs<;>omega}
lemma Vk{n}{g:Ad n}{i:wL n}(Z:(Ap n).length (g*simple i)=(Ap n).length g+1):A7 n g (BM i)<A7 n g (BT i):=by apply t1 _ ((A7 n g).injective.ne (Fin.ne_of_lt (qZ _)));exact tT (λ h=>by have:=(Gc.TM g i).mpr h;omega)
def Bv{M}(v w:Bd M):=∀a b,A2 M a->A2 M b->a<b->v.AM b<v.AM a->w.AM b<w.AM a
lemma ES.UF{M v w a b}(e:@ES M v w a b)(V:a<b):Bv v w:=by intro x y Y X U f;by_contra Z;obtain⟨rfl,rfl⟩:=e.C2 _ _ X Y f Z;omega
lemma LQ{M}{v w z:Bd M}(u:AF)(h:Bv v w)(Q:Bv w z):(v.Al u).AA∩(z.Al u).AA⊆(w.Al u).AA:=by rintro⟨a,b⟩⟨V,P⟩;have O:a<b:=((v.Al u).AG _ V).1;have N:b<=M:=((v.Al u).AG _ V).2;have Z(v:Bd M):=H4 (u:=u) v.Dc v.inj O N;apply(Z w).mpr;intro p q U T;have S:=(Z v).mp V p q U T;have L:=(Z z).mp P p q U T;(have Y:A2 M p:=by unfold Bn at U;unfold A2;omega);(have X:A2 M q:=by unfold CO at T;unfold A2;omega);rcases t7 p q with R|rfl|qp;{by_contra! K;have ne:=w.inj p q Y.1 Y.2 X.1 X.2;have J:w.AM q<w.AM p:=t1 K (λ t=>R.ne (ne t.symm));exact L.not_gt (Q _ _ Y X R J)};{exact wK (S.ne rfl)};{exact h _ _ X Y qp S}
lemma SJ{M k t x}(v:Bd M)(u:AF)(Y:0<k)(Z:t≠k):Am M u (v.swap k Y).AM t x↔Am M u v.AM t x:=by(have b:DY k (v.AM x)<=t↔v.AM x<=t:=by unfold DY;split_ifs<;>omega);simp only[Am,Bd.swap,b]
lemma YX{M k l}(v:Bd M)(u:AF)(V:0<k)(Q:0<l)(ne:k≠l):let w:=v.swap k V;(w.Al u).AA⊆(v.Al u).AA∪((w.swap l Q).Al u).AA:=by dsimp only;rintro⟨a,b⟩⟨Y,t,P,O,X⟩;by_cases U:t=k;{(have T:t≠l:=by omega);have Z:=λ x=>SJ (x:=x) (v.swap k V) u Q T;exact yP ⟨Y,t,(Z a).mpr P,(Z b).mpr O,λ x S R h=>X x S R ((Z x).mp h)⟩};{have Z:=λ x=>SJ (x:=x) v u V U;exact yO ⟨Y,t,(Z a).mp P,(Z b).mp O,λ x S R h=>X x S R ((Z x).mpr h)⟩}
section
variable{n:vK}(g:Ad n)(i:wL n)(u:AF)(Z:(Ap n).length (g*simple i)=(Ap n).length g+1)
include Z
lemma PQ:∃T,((C7 g).Al u=T\/Ck ((C7 g).Al u) T)/\(T=(C7 (g*simple i)).Al u\/Ck T ((C7 (g*simple i)).Al u))/\((C7 g).Al u).AA∩((C7 (g*simple i)).Al u).AA⊆T.AA/\T.AA⊆((C7 g).Al u).AA∪((C7 (g*simple i)).Al u).AA:=by let v:=C7 g;let a:=A7 n g (BM i);let b:=A7 n g (BT i);let k:=i.1+1;let l:=2*n-1-i.1;have L:=i.2;have Q:a.1<b.1:=Vk Z;have S(x:Ae n):A2 (2*n+1) (x.1+1):=⟨by omega,by have:=x.2;omega⟩;have P:v.AM (a.1+1)=k:=MJ g (BM i);have K:v.AM (b.1+1)=k+1:=MJ g (BT i);have O:=N1 v (S a) (S b) (show v.AM (a.1+1)+1=v.AM (b.1+1)by omega);let Y:=v.swap k (by dsimp[k];omega);(have R:ES v Y (a.1+1) (b.1+1):=by simpa only[P]using O);have f:=ND (u:=u) (by omega:a.1+1<b.1+1) R;have simple:C7 (g*simple i)=if k=l then Y else Y.swap l (by dsimp[l];omega):=YF g i;refine⟨Y.Al u,f,?_⟩;by_cases X:k=l;{simp only[simple,tI X];exact⟨yO trivial,by intro e V;exact V.2,by intro e V;exact yP V⟩};{simp only[simple,tH X];let c:=BU b;let d:=BU a;have J:c.1<d.1:=(Ia b a).mpr Q;(have N:v.AM (c.1+1)=l:=by change(C7 g).AM ((BU (A7 n g (BT i))).1+1)=l;rw[<-FR,MJ];dsimp[l,BU,BT];omega);(have dt:v.AM (d.1+1)=l+1:=by change(C7 g).AM ((BU (A7 n g (BM i))).1+1)=l+1;rw[<-FR,MJ];dsimp[l,BU,BM]);(have H:k+1<l:=by dsimp[k,l]at*;omega);(have M:Y.AM (c.1+1)=l:=by change DY k _=l;rw[N];unfold DY;split_ifs<;>omega);(have G:Y.AM (d.1+1)=l+1:=by change DY k _=l+1;rw[dt];unfold DY;split_ifs<;>omega);have e:=N1 Y (S c) (S d) (show Y.AM (c.1+1)+1=Y.AM (d.1+1)by omega);(have U:ES Y (Y.swap l (by omega)) (c.1+1) (d.1+1):=by simpa only[M]using e);exact⟨ND (u:=u) (by omega:c.1+1<d.1+1) U,LQ u (R.UF (by omega)) (U.UF (by omega)),YX (k:=k) (l:=l) v u (by dsimp[k];omega) (by dsimp[l];omega) X⟩}
end
end AN
namespace Cz
section
open scoped symmDiff
lemma Kj{n}(w:Ad n)(i:wL n):(Ap n).length (simple i*w)<(Ap n).length w↔Bf w (BT i) (BM i):=by rw[<-(Ap n).length_inv (simple i*w),fL,zZ,<-(Ap n).length_inv w];exact Gc.TM w⁻¹ i
def EE{n:vK}(i:wL n)(w:Ad n):Prop:=∀x:Ae n,(A7 n w x).1<=i.1↔x.1<=i.1
section
variable{n:vK}
lemma Q2(i:wL n){u v:Ad n}(Z:EE i u)(Y:EE i v):EE i (u*v):=by intro x;rw[fA,z9,Z,Y]
lemma Pl{i j:wL n}(h:j≠i):EE i (simple j):=by intro x;rw[Fg];have Z:=i.2;have Y:=j.2;have X:=x.2;have V:j.1≠i.1:=λ e=>h (wM e);split_ifs<;>omega
lemma NC (i:wL n)(l:An n)(h:i∉l):
  EE i ((Ap n).wordProd l):=by
 induction l with
 |nil=>intro x;simp
 |cons j l Z=>
  rw [z2]
  exact Q2 i (Pl (by grind)) (Z (by grind))
lemma RG{i:wL n}{w:Ad n}(h:EE i w):¬Bf w (BT i) (BM i):=by have Z:(A7 n w⁻¹ (BM i)).1<=i.1:=(h _).mp (by simp[BM]);(have Y:¬(A7 n w⁻¹ (BT i)).1<=i.1:=by intro X;have:=(h _).mpr X;simpa[BT]using this);exact λ e=>Y (tY (Nat.le_of_lt (wP.mp e)) Z)
end
end
def Cr{N:vK}(AW:wL N->Prop)(AM:z8 (wL N)):Prop:=∀a b c,a<b->b<c->AM c<AM a->(AW b->AM c<AM b)/\(¬AW b->AM b<AM a)
lemma RA{N:vK}(U V:wL N->Prop)(p g:z8 (wL N))(R:∀a b c,a<b->b<c->g a<g b->g b<g c->(U b↔V (g b)))(J:∀a b,a<b->g b<g a->(0<a.1->(U a↔p b<p a))/\(b.1+1<N->(U b↔p a<p b)))(O:Cr V (p*g⁻¹)):Cr U p:=by intro a b c X T S;rcases(g.injective.ne X.ne).lt_or_gt with Z|Q;{rcases(g.injective.ne T.ne).lt_or_gt with Y|P;{have h:=O (g a) (g b) (g c) Z Y;simp only[z9,inv_def,wI]at h;exact⟨λ M=>(h S).1 ((R _ _ _ X T Z Y).mp M),λ L=>(h S).2 (λ K=>L ((R _ _ _ X T Z Y).mpr K))⟩};{grind(splits:=3)only[wP.mp,p.injective.ne]}};{grind(splits:=3)only[wP.mp,c.2,p.injective.ne]}
lemma Uy{N:vK}{U:wL N->Prop}{p:z8 (wL N)}{l h:wL N}(O:h.1=l.1+1)(R:0<l.1->U l)(Y:h.1+1<N->¬U h)(M:Cr U p)(Z:p l<p h){a c:wL N}(L:a<=l)(Q:h<=c):p a<p c:=by have X:l<h:=wP.mpr (by lia);have P:a<c:=t0 L (t2 X Q);rcases(p.injective.ne P.ne).lt_or_gt with h|hca;{exact h};exfalso;(have V:p c<p l:=by rcases L.lt_or_eq with T|rfl;{exact(M a l c T (t2 X Q) hca).1 (R (by have:=wP.mp T;lia))};{exact hca});rcases Q.lt_or_eq with S|rfl;{exact Z.not_gt ((M l h c X S V).2 (Y (by have:=wP.mp S;have:=c.2;lia)))};{exact Z.not_gt V}
lemma KQ{N:vK}(p:z8 (wL N))(l:wL N)(Q:∀x y,x<=l->l<y->p x<p y):∀x,p x<=l↔x<=l:=by let S:=wZ l;(have X(x:wL N)(T:l<x):l<p x:=by by_contra! R;(have Z:S.image p⊆S:=by grind);have V:S.image p=S:=kI Z (w6 S p.injective).ge;(have mem:p x∈S.image p:=by rw[V];exact kM.mpr R);obtain⟨a,U,Y⟩:=kQ.mp mem;exact T.not_ge (p.injective Y▸kM.mp U));(have Z:S.image p.symm⊆S:=by grind[wA]);have V:S.image p.symm=S:=kI Z (w6 S p.symm.injective).ge;intro x;constructor;{intro h;exact tT λ e=>(X _ e).not_ge h};{intro h;obtain⟨a,U,Y⟩:=kQ.mp (show x∈S.image p.symm by rw[V];exact kM.mpr h);rw[<-Y,wA];exact kM.mp U}
lemma XV{n:vK}(w:Ad n)(i:wL n)(U:Ae n->Prop)(Y:0< i.1->U (BM i))(X:(BT i).1+1<2*n->¬U (BT i))(V:Cr U (A7 n w⁻¹))(T:¬Bf w (BT i) (BM i)):EE i w:=by have Z:A7 n w⁻¹ (BM i)≠A7 n w⁻¹ (BT i):=(A7 n w⁻¹).injective.ne (show BM i<BT i from qZ _).ne;have S:=t1 (tT T) Z;have h:=KQ (A7 n w⁻¹) (BM i) (λ x y R Q=>Uy (l:=BM i) (h:=BT i) rfl Y X V S R (show(BT i).1<=y.1 from wP.mp Q));intro x;have P:=h (A7 n w x);change A7 n w x<=BM i↔x<=BM i;simpa only[t9,inv_def,wI]using P.symm
def DX{n:vK}(Z:An n):Prop:=Z.Nodup/\∀i,i∈Z
lemma SU{n:vK}{i:wL n}{t:An n}(Y:DX (i::t)):DX (t++[i]):=by rcases Y with⟨Z,X⟩;exact⟨by simp[List.nodup_append,List.disjoint_left]at Z⊢;exact⟨Z.2,λ x V e=>Z.1 (e▸V)⟩,by intro j;simpa[fS]using X j⟩
def En(n k:vK):=min k (2*n-2-k)
def D8{n:vK}(Z:An n)(x:Ae n):Prop:=(Z.map wS).idxOf (En n x.1)<(Z.map wS).idxOf (En n (x.1-1))
abbrev S{n:vK}(i:wL n):=A7 n (simple i)
section
variable{n:vK}(i:wL n)
include i
lemma RW(a b:Ae n)(Z:a<b)(Y:S i b<S i a):(a=BM i/\b=BT i)\/(a=BU (BT i)/\b=BU (BM i)):=by have h(z:Ae n):=Fg i z;change(S i b).1<(S i a).1 at Y;change a.1<b.1 at Z;rw[h,h]at Y;simp only[<-Fin.val_inj,BM,BT,BU];have:=a.2;have:=b.2;have:=i.2;split_ifs at Y<;>omega
lemma Vo{a b:Ae n}(Z:a<b)(V:S i b<S i a):S i a=b/\S i b=a:=by(have Y:S i (BM i)=BT i:=by apply wM;rw[Fg];simp[BM,BT]);(have X:S i (BT i)=BM i:=by rw[<-Y,<-z9,<-fA,z1,fB];rfl);rcases RW i a b Z V with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨Y,X⟩};{exact⟨(FR ..).trans (x5 _ X),(FR ..).trans (x5 _ Y)⟩}
lemma Z5(x:Ae n)(Z:0<x.1)(Y:x.1+1<2*n):let r:=En n x.1;let l:=En n (x.1-1);r<n/\l<n/\r≠l/\((S i x).1>x.1↔r=i.1)/\((S i x).1<x.1↔l=i.1):=by simp only[En,Fg];have:=i.2;simp only[min_def];split_ifs<;>omega
end
section
variable{n:vK}{i:wL n}{t:An n}(Z:DX (i::t))
include Z i t
lemma Ko(k:vK)(X:k<n):(t.map wS).idxOf k<t.length↔k≠i.1:=by have V:i∉t:=(vH.mp Z.1).1;have Y:=Z.2 ⟨k,X⟩;rw[<-j6 (f:=wS),j4];simp only[vE];constructor;{rintro⟨j,U,rfl⟩h;exact V (wM h▸U)};{intro h;exact⟨⟨k,X⟩,(j9.mp Y).resolve_left (λ e=>h (x5 wS e)),rfl⟩}
lemma JB5{a b:vK}(P:a<n)(U:b<n)(X:a≠b):let BR:=t.map wS;let A6:=(i::t).map wS;let Az:=(t++[i]).map wS;(A6.idxOf a<A6.idxOf b↔if a=i.1 then xO else if b=i.1 then wJ else BR.idxOf a<BR.idxOf b)/\(Az.idxOf a<Az.idxOf b↔if a=i.1 then wJ else if b=i.1 then xO else BR.idxOf a<BR.idxOf b):=by have T:=Ko Z a P;have S:=Ko Z b U;(have O:i.1∉t.map wS:=by intro N;have:=j5 N;simp only[j6]at this;exact(Ko Z _ i.2).mp this rfl);have mem(k:vK)(M:k<n)(R:k≠i.1):k∈t.map wS:=j4.mp (by simpa only[j6]using(Ko Z _ M).mpr R);by_cases Q:a=i.1;{subst a;have V:b≠i.1:=X.symm;have L:=S.mpr V;simp[j3 _ X,j2 O,j1 (mem b U V),L.le]};{by_cases Y:b=i.1;{simp_all[T.mpr,j3,yM,j2,j1]<;>omega};{simp[j3 _ (yM Q),j3 _ (yM Y),j1 (mem a P Q),j1 (mem b U Y),Q,Y]}}
lemma Gt(x:Ae n)(Y:0<x.1)(Q:x.1+1<2*n):(S i x≠x->(D8 (i::t) x↔x<S i x)/\(D8 (t++[i]) x↔S i x<x))/\(S i x=x->(D8 (i::t) x↔D8 (t++[i]) x)):=by obtain⟨P,O,U,T,R⟩:=Z5 i x Y Q;obtain⟨N,M⟩:=JB5 Z P O U;unfold D8;rw[N,M];rcases t7 x (S i x)with h|h|h;{simp[T.mp h,show En n (x.1-1)≠i.1 from λ e=>(R.mpr e).not_gt h,h,h.not_gt,h.ne.symm]};{have X:En n x.1≠i.1:=λ e=>(T.mpr e).ne (x5 wS h);have V:En n (x.1-1)≠i.1:=λ e=>(R.mpr e).ne (x5 wS h.symm);simp only[tH X,tH V];exact⟨λ L=>(L h.symm).elim,λ _=>trivial⟩};{simp[R.mp h,show En n x.1≠i.1 from λ e=>(T.mpr e).not_gt h,h,h.not_gt,h.ne]}
end
abbrev G{n:vK}(i:wL n):=A7 n (simple i)
lemma gi{n:vK}(i:wL n):(G i)⁻¹=G i:=by rw[<-t9,zZ]
lemma gg{n:vK}(i:wL n)(x:Ae n):G i (G i x)=x:=by rw[<-z9,<-fA,z1,fB];rfl
section
variable{n:vK}{i:wL n}
lemma XK{t:An n}(T:DX (i::t))(x:Ae n)(Z:0<x.1)(Y:x.1+1<2*n)(X:0<(G i x).1)(V:(G i x).1+1<2*n):D8 (i::t) x↔D8 (t++[i]) (G i x):=by by_cases U:G i x=x;{rw[U];exact(Gt T x Z Y).2 U};have S:G i (G i x)≠G i x:=(G i).injective.ne U;rw[((Gt T x Z Y).1 U).1,((Gt T (G i x) X V).1 S).2,gg]
lemma Y9{w:Ad n}(h:Bf w (BT i) (BM i))(a b:Ae n)(Z:a<b)(Y:G i b<G i a):Bf w b a:=by rcases RW i a b Z Y with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact h};{simpa only[Bf,FR,Ia]using! h}
lemma SL{t:An n}(N:DX (i::t))(w:Ad n)(h:Bf w (BT i) (BM i)):Cr (D8 (i::t)) (A7 n w⁻¹)↔Cr (D8 (t++[i])) (A7 n ((simple i*w)⁻¹)):=by let p:=A7 n w⁻¹;let g:=G i;let U:=D8 (i::t);let V:=D8 (t++[i]);have X(a b c:Ae n)(T:a<b)(S:b<c)(R:g a<g b)(Q:g b<g c):U b↔V (g b):=XK N b (by have:=wP.mp T;omega) (by have:=wP.mp S;have:=c.2;omega) (by change 0<(g b).1;have:=wP.mp R;omega) (by change(g b).1+1<2*n;have:=wP.mp Q;have:=(g c).2;omega);(have P(a b c:Ae n)(T:a<b)(S:b<c)(R:g a<g b)(Q:g b<g c):V b↔U (g b):=by have:=X (g a) (g b) (g c) R Q;simpa only[g,gg]using!(this (by simpa only[g,gg]using T) (by simpa only[g,gg]using S)).symm);(have Z(a b:Ae n)(Y:a<b)(O:g b<g a):((0<a.1->(U a↔p b<p a))/\(b.1+1<2*n->(U b↔p a<p b)))/\((0<a.1->(V a↔(p*g) b<(p*g) a))/\(b.1+1<2*n->(V b↔(p*g) a<(p*g) b))):=by have J:p b<p a:=Y9 h _ _ Y O;obtain⟨H,F⟩:=Vo i Y O;have A(z:0<a.1):=(Gt N a z (by have:=b.2;have:=wP.mp Y;omega)).1 (H.trans_ne Y.ne.symm);have B(z:b.1+1<2*n):=(Gt N b (by have:=wP.mp Y;omega) z).1 (F.trans_ne Y.ne);dsimp only[U,V,g,p]at*;simp only[z9,H,F]at A B⊢;grind);rw[fL,zZ,fA];change Cr U p↔Cr V (p*g);have M:g⁻¹=g:=gi i;constructor;{intro L;apply RA V U (p*g) g P (λ a b Y K=>(Z a b Y K).2);simpa[fJ]using L};{intro L;apply RA U V p g X (λ a b Y K=>(Z a b Y K).1);simpa only[M]using L}
lemma Lx{w:Ad n}(h:EE i w)(a b:Ae n)(X:a.1<=i.1)(V:i.1<b.1):Bf w a b:=by have Z:=h (A7 n w⁻¹ a);have Y:=h (A7 n w⁻¹ b);simp only[t9,inv_def,wA]at Z Y;have U:=Z.mp X;have T:=Y.not.mp V.not_ge;change(A7 n w⁻¹ a).1<(A7 n w⁻¹ b).1;rw[t9];exact Nat.lt_of_le_of_lt U (Nat.lt_of_not_ge T)
lemma SK{t:An n}(M:DX (i::t))(w:Ad n)(V:EE i w):Cr (D8 (i::t)) (A7 n w⁻¹)↔Cr (D8 (t++[i])) (A7 n w⁻¹):=by(have U(a b c:Ae n)(Z:a<b)(Y:b<c)(X:Bf w c a):G i b=b:=by have T:¬(a.1<=i.1/\i.1<c.1):=λ⟨S,R⟩=>X.not_gt (Lx V _ _ S R);(have L:Bf w (BU a) (BU c):=by simpa only[Bf,FR,Ia]using! X);have A0:¬((BU c).1<=i.1/\i.1<(BU a).1):=λ⟨R,S⟩=>L.not_gt (Lx V _ _ R S);change¬(2*n-1-c.1<=i.1/\i.1<2*n-1-a.1)at A0;have Q:=wP.mp Z;have P:=wP.mp Y;apply wM;rw[Fg];split_ifs<;>omega);have O(a b c:Ae n)(Z:a<b)(Y:b<c)(X:Bf w c a):D8 (i::t) b↔D8 (t++[i]) b:=(Gt M b (by have:=wP.mp Z;omega) (by have:=wP.mp Y;have:=c.2;omega)).2 (U _ _ _ Z Y X);constructor<;>intro N a b c Z Y X;{rw[<-O _ _ _ Z Y X];exact N _ _ _ Z Y X};{rw[O _ _ _ Z Y X];exact N _ _ _ Z Y X}
end
end Cz
namespace IJ
abbrev U0:=Cz.Ap
abbrev W:=Cz.Ad
def JS{n:vK}(Z:An n)(w:W n):Prop:=∃K:jU (wX (wL n)),K.Pairwise (λ A B=>B⊆A)/\(U0 n).IsReduced (K.flatMap (λ A=>Z.filter (λ i=>decide (i∈A))))/\(U0 n).wordProd (K.flatMap (λ A=>Z.filter (λ i=>decide (i∈A))))=w
end IJ
namespace Cz
namespace JT
variable{n:vK}
abbrev FI(n:vK):=wL n->vK
def E3(Z:An n)(H:FI n)(z:vK):=Z.filter (λ i=>decide (z<H i))
def DO (Z:An n) (H:FI n) (z:vK):vK→An n
 | 0 => []
 | m+1 => E3 Z H z ++ DO Z H (z+1) m
def Ex(s:wL n)(H:FI n)(z:vK):An n:=if z<H s then[s]else[]
abbrev A5(s:wL n)(H:FI n):=jO H s (H s-1)
lemma K3 (s:wL n)(tail:An n)(Y:s∉tail)(H:FI n)(z m:vK):
  Ex s H z++DO (tail++[s]) (A5 s H) z m=
  DO (s::tail) H z m++Ex s H (z+m):=by
 induction m generalizing z with
 |zero=>simp [DO]
 |succ m X=>
  have Z:E3 tail (A5 s H) z=E3 tail H z:=
   jY (λ t V=>by simp [A5,jQ (λ U=>Y (U ▸ V):t≠s)])
  have next:E3 [s] (A5 s H) z=Ex s H (z+1):=by
   by_cases q:z+1<H s
   ·simp [E3,A5,Ex,q,show z<H s-1 by omega]
   ·simp [E3,A5,Ex,q,show ¬z<H s-1 by omega]
  have head:E3 (s::tail) H z=Ex s H z++E3 tail H z:=by by_cases p:z<H s<;>simp [E3,Ex,p]
  have split:E3 (tail++[s]) (A5 s H) z=E3 tail H z++Ex s H (z+1):=by
   change (tail++[s]).filter _=_
   rw [List.filter_append];exact x6 (·++·) Z next
  simp only [DO,head,split,jX,X,show z+1+m=z+(m+1) by omega]
def Bs(K:jU (wX (wL n))):FI n:=λ i=>(K.filter (λ A=>decide (i∈A))).length
lemma JCI {K:jU (wX (wL n))}(U:K.Pairwise (λ A B=>B⊆A))(V:An n):
  DO V (Bs K) 0 K.length=K.flatMap (λ A=>V.filter (λ s=>decide (s∈A))):=by
 induction K with
 |nil=>rfl
 |cons A K T=>
  obtain ⟨X,S⟩:=List.pairwise_cons.mp U
  have Z {s}(Y:s∉A):Bs K s=0:=by
   simpa [Bs] using (λ B (R:B∈K) h=>Y (X B R h):∀B∈K,s∉B)
  have Q (s:wL n):(0<Bs (A::K) s)↔s∈A:=by
   by_cases Y:s∈A
   ·simp [Bs,Y]
   ·have h:=Z Y;unfold Bs at h ⊢;simp [Y,h]
  have next (z i):z+1<Bs (A::K) i↔z<Bs K i:=by
   by_cases Y:i∈A
   ·simp [Bs,Y]
   ·have:=Z Y;unfold Bs at*;simp [Y,this]
  have E2 (z m):DO V (Bs (A::K)) (z+1) m=DO V (Bs K) z m:=by
   induction m generalizing z with
   |zero=>rfl
   |succ m t=>
    exact x6 (·++·) (jY (λ i _=>by simp [next])) (t (z+1))
  exact x6 (·++·) (jY (λ i _=>by simp [Q])) ((E2 0 K.length).trans (T S))
lemma Ee (X:An n)(H:FI n)(b:vK):
  ∃K:jU (wX (wL n)),K.Pairwise (λ A B=>B⊆A)∧
   K.flatMap (λ A=>X.filter (λ s=>decide (s∈A)))=DO X H 0 b:=by
 let Z (j:vK):=Finset.univ.filter (λ i=>j<H i)
 have Y:((List.range' 0 b).map Z).Pairwise (λ A B=>B⊆A):=by
  apply List.pairwise_map.mpr ((List.pairwise_lt_range' 1).imp ?_)
  intro a b lt i m;simp [Z] at m ⊢;omega
 refine ⟨_,Y,?_⟩
 clear Y
 generalize 0=z
 induction b generalizing z with
 |zero=>rfl
 |succ b V=>simp [List.range'_succ,DO,E3,Z,←V (z+1)]
abbrev DH(w:Ad n)(s:wL n):=Bf w (BT s) (BM s)
abbrev E1(Z:An n)(w:Ad n):=Cr (D8 Z) (A7 n w⁻¹)
lemma first{s:wL n}{l}(h:(Ap n).IsReduced (s::l)):DH ((Ap n).wordProd (s::l)) s:=by have r:(Ap n).IsReduced l:=h.drop 1;apply(Kj ..).mp;rw[z2,z0,r.eq,<-z2,h.eq];simp
lemma Rs {s:wL n}{l}(r:(Ap n).IsReduced l)(c:EE s ((Ap n).wordProd l)):s∉l:=by
 induction l with
 |nil=>simp
 |cons i l Z=>
  have ne:i≠s:=by rintro rfl;exact (RG c) (first r)
  have De:=Q2 s (Pl ne) c
  rw [z2,z0] at De
  simpa [ne.symm] using Z (r.drop 1) De
lemma L6 {s:wL n} {H:FI n} {ω b} (Y:H s≤b) (mem:s∈ω):
    s∉DO ω H 0 b↔H s=0:=by
  constructor
  · intro Z
    by_contra! X
    obtain ⟨m,rfl⟩:∃ m,b=m+1:=⟨b-1,by omega⟩
    exact Z (j8 _ (vB.mpr ⟨mem,by simpa using (Nat.zero_lt_of_ne_zero X)⟩))
  · intro e
    have V (z b):s∉DO ω H z b:=by
      induction b generalizing z with
      | zero => simp [DO]
      | succ b U => simp [DO,E3,e,U]
    exact V 0 b
def KX(Z:An n)(H:FI n)(b:vK)(w:Ad n):=(∀s,H s<=b)/\(Ap n).IsReduced (DO Z H 0 b)/\(Ap n).wordProd (DO Z H 0 b)=w
lemma Jx(Z:An n)(w:Ad n):IJ.JS Z w↔∃H b,KX Z H b w:=by constructor;{rintro⟨K,Y,X,V⟩;refine⟨Bs K,K.length,λ s=>(List.length_filter_le ..),?_⟩;simpa[JCI Y]using zA X V};{rintro⟨H,b,_,X,V⟩;obtain⟨K,Y,e⟩:=Ee Z H b;exact⟨K,Y,e.symm▸X,e.symm▸V⟩}
lemma pad {H:FI n}{ω}{z b}(Z:∀s,H s≤z+b):
  DO ω H z (b+1)=DO ω H z b:=by
 induction b generalizing z with
 |zero=>simpa [DO,E3] using (λ i (_:i∈ω)=>not_lt_of_ge (Z i):∀i∈ω,¬z<H i)
 |succ b Y=>exact x5 (_++·) (Y (z:=z+1) (λ i=>by have:=Z i;omega))
lemma PJ{s:wL n}{t H b}(Y:s∉t)(Z:H s<=b):DO (s::t) H 0 b=Ex s H 0++DO (t++[s]) (A5 s H) 0 b:=by simpa only[yJ,Ex,tH (not_lt_of_ge Z),List.append_nil]using(K3 s t Y H 0 b).symm
lemma JCY{s:wL n}(H:FI n)(w:Ad n)(b:vK){t}(T:s∉t)(c:KX (s::t) H b w):(H s>0↔DH w s)/\KX (t++[s]) (A5 s H) b (if H s>0 then simple s*w else w):=by obtain⟨Z,V,Y⟩:=c;(have R(i):A5 s H i<=b:=by by_cases e:i=s<;>simp[A5,e,jQ]<;>first|exact Z _|have:=Z s;omega);have a:=PJ T (Z s);by_cases X:H s>0;{simp[Ex,X]at a;rw[a]at V Y;have d:=Y▸first V;refine⟨tN X d,R,?_,?_⟩;{simpa[X]using V.drop 1};{rw[tI X,<-Y,z2,z0]}};{(have B1:H s=0:=by omega);have U:=(L6 (H:=H) (Z s) (vA (a:=s) (l:=t))).mpr B1;have S:=RG (Y▸NC s _ U);simp[Ex,X]at a;exact⟨tM X S,R,a▸V,by simpa[X]using a▸Y⟩}
lemma JCM {s:wL n}{t w}(S:s∉t)(H:FI n)(b)(Y:zC)
  (c:KX (t++[s]) H b (if Y then simple s*w else w))
  (AY:if Y then DH w s else EE s w):IJ.JS (s::t) w:=by
 obtain ⟨Z,U,X⟩:=c
 apply (Jx ..).mpr
 cases Y with
 |false=>
  have De:EE s ((Ap n).wordProd (DO (t++[s]) H 0 b)):=X ▸ AY
  have B1:=(L6 (Z s) (List.mem_append_right t (List.mem_singleton_self s))).mp (Rs U De)
  have T:A5 s H=H:=by simp [A5,show H s-1=H s by omega,jP]
  have a:=PJ (H:=H) S (Z s)
  simp [Ex,B1,T] at a
  exact ⟨H,b,Z,a.symm ▸ U,a.symm ▸ X⟩
 |true=>
  change (Ap n).wordProd _=simple s*w at X
  let J:=jO H s (H s+1)
  have R (i):J i≤b+1:=by by_cases e:i=s<;>simp [J,e,jQ]<;>first|exact Z _|have:=Z i;omega
  have T:A5 s J=H:=by simp [J,A5,Function.update_idem,jP]
  have a:=PJ S (R s)
  simp only [T,Ex,show 0<J s by simp [J],tJ,List.singleton_append,pad (z:=0) (by simpa using Z)] at a
  have V:(Ap n).wordProd (DO (s::t) J 0 (b+1))=w:=by
   rw [a,z2,X,z0]
  refine ⟨J,b+1,R,?_,V⟩
  change (Ap n).length _=_
  rw [V,a,List.length_cons,←U.eq,X]
  have d:=(Kj w s).mpr AY
  have:=(Ap n).length_simple_mul w s
  simp only [simple] at*
  omega
lemma Yj{n:vK}{i:wL n}{t:An n}(U:DX (i::t)){w:Ad n}(T:Cr (D8 (i::t)) (A7 n w⁻¹))(S:¬Bf w (BT i) (BM i)):EE i w:=by(have Y:A7 n (simple i) (BM i)=BT i:=by apply wM;rw[Fg];simp[BM,BT]);(have X:A7 n (simple i) (BT i)=BM i:=by rw[<-Y,<-z9,<-fA,z1,fB];rfl);have Z:BM i<BT i:=qZ _;apply XV w i _ _ _ T S;{intro h;have V:=((Gt U (BM i) h (BT i).2).1 (Y.trans_ne Z.ne.symm)).1;exact V.mpr (Y▸Z)};{intro h;have V:=((Gt U (BT i) (yL _) h).1 (X.trans_ne Z.ne)).1;exact λ R=>Z.not_gt (X▸V.mp R)}
abbrev J4(Z:An n)(w:Ad n):=IJ.JS Z w↔E1 Z w
lemma AY {s:wL n} {t:An n} (Y:DX (s::t)) (w:Ad n)
    (b:zC) (Z:b=zS↔DH w s)
    (V:J4 (t++[s]) (if b then simple s*w else w)):J4 (s::t) w:=by
  have X:=(vH.mp Y.1).1
  constructor
  · intro H
    obtain ⟨F,c,W⟩:=(Jx ..).mp H
    obtain ⟨v,K⟩:=JCY (s:=s) F w c X W
    cases b with
    | true =>
      have d:=Z.mp rfl
      have g:=V.mp ((Jx ..).mpr ⟨_,_,by simpa [v.mpr d] using K⟩)
      exact (SL Y w d).mpr g
    | false =>
      have T:¬DH w s:=by simpa using Z.symm.not
      have z:F s=0:=by have:=v.not.mpr T;omega
      have De:=W.2.2 ▸ NC s _ ((L6 (W.1 s) vA).mpr z)
      exact (SK Y w De).mpr (V.mp ((Jx ..).mpr ⟨_,_,by simpa [z] using K⟩))
  · intro G
    have f:if b then DH w s else EE s w:=by
      cases b with
      | true => exact Z.mp rfl
      | false => apply Yj Y G; intro d; exact zK (Z.mpr d)
    have U:E1 (t++[s]) (if b then simple s*w else w):=by
      cases b with
      | false => exact (SK Y w f).mp G
      | true => exact (SL Y w f).mp G
    obtain ⟨F,c,W⟩:=(Jx ..).mp (V.mpr U)
    exact JCM X F c b W f
lemma YN (Y:An n) (U:DX Y) (w:Ad n):J4 Y w:=by
  induction k:(Ap n).length w using q8 generalizing Y w with
  | h k P =>
    by_cases X:w=1
    · subst w
      refine tN ⟨[],by simp,by simp [CoxeterSystem.IsReduced],by simp⟩ ?_
      intro a b c O N S
      simp only [inv_one,fB,Equiv.Perm.one_apply] at S
      exact ((O.trans N).not_gt S).elim
    obtain ⟨s,d⟩:=(Ap n).exists_leftDescent_of_ne_one X
    have Z {i:wL n} {T:An n} (v:DX (i::T)) (g:DH w i):J4 (i::T) w:=
      AY v w zS (tN rfl g) (P _ (k ▸ (Kj w i).mpr g) _ (SU v) _ rfl)
    obtain ⟨L,R,Q⟩:=List.mem_iff_append.mp (U.2 s)
    have V (L R:An n) (v:DX (L++s::R)):J4 (L++s::R) w:=by
      induction L generalizing R with
      | nil => exact Z v ((Kj w s).mp d)
      | cons i L M =>
        by_cases g:DH w i
        · exact Z v g
        · apply AY v w zH (tM zJ g)
          have g:DX ((L++s::R)++[i]):=SU v
          change J4 ((L++s::R)++[i]) w
          simpa only [jX,List.cons_append] using M (R++[i]) (by simpa only [jX,List.cons_append] using g)
    exact Q.symm ▸ V L R (Q ▸ U)
end JT
lemma VQ{n:vK}(Z:An n)(Y:DX Z)(w:Ad n):IJ.JS Z w↔Cr (D8 Z) (A7 n w⁻¹):=JT.YN Z Y w
lemma Mn{n:vK}{Z:An n}(Y:Z.Nodup)(X:Z.length=n):DX Z:=by have V:Z.toFinset=Finset.univ:=kI (k6 _) (by simp[List.toFinset_card_of_nodup Y,X]);exact⟨Y,λ i=>vG.mp (by rw[V];exact k0 i)⟩
end Cz
namespace AN
section
open Cz
lemma Q8{n:vK}{U:An n}(S:DX U)(b:Ae n)(P:0<b.1)(O:b.1+1<2*n):AW U (b.1+1)=zS↔D8 U b:=by let Z:=U.map wS;have mem(k:vK)(T:k<n):k∈Z:=vE.mpr ⟨⟨k,T⟩,S.2 _,rfl⟩;rw[AW,tH (by omega:¬(b.1+1=0\/2*n+1<=b.1+1))];by_cases N:b.1<n;{rw[tI (by omega:b.1+1<=n)];simp only[MQ,x8,D8,En,show min b.1 (2*n-2-b.1)=b.1 from fG (by omega),show min (b.1-1) (2*n-2-(b.1-1))=b.1-1 from fG (by omega)];simp[show 1<b.1+1 by omega]};{rw[tH (by omega:¬b.1+1<=n)];let k:=2*n-1-b.1;(have T:k<n:=by dsimp[k];omega);(have R:0<k:=by dsimp[k];omega);have Q:Z.idxOf k≠Z.idxOf (k-1):=λ h=>(show k≠k-1 by omega) ((List.idxOf_inj (mem _ T)).mp h);(have Y:2*n+1-(b.1+1)=k+1:=by dsimp[k];omega);(have X:En n b.1=k-1:=by unfold En k;omega);(have V:En n (b.1-1)=k:=by unfold En k;omega);rw[Y,D8,X,V];simp only[MQ,zN,decide_eq_false_iff_not,show 1<k+1 by omega,f1,add_sub_cancel,vR];change¬Z.idxOf k<Z.idxOf (k-1)↔Z.idxOf (k-1)<Z.idxOf k;omega}
lemma Ml{n:vK}(T:An n)(U:DX T)(w:Ad n):IJ.JS T w↔ET (2*n+1) (AW T) (CL (Cg n w)):=by rw[VQ T U w];let p:=A7 n w⁻¹;(have Z(a b:Ae n):CL (Cg n w) (a.1+1)<CL (Cg n w) (b.1+1)↔p a<p b:=by rw[Fd,Fd];exact yG);constructor;{intro S a b c R X V O;let A:Ae n:=⟨a-1,by omega⟩;let B:Ae n:=⟨b-1,by omega⟩;let C:Ae n:=⟨c-1,by omega⟩;(have N:A.1+1=a:=by dsimp[A];omega);(have M:B.1+1=b:=by dsimp[B];omega);(have L:C.1+1=c:=by dsimp[C];omega);have H:=S A B C (by change a-1<b-1;omega) (by change b-1<c-1;omega);have Y:=Q8 U B (by dsimp[B];omega) (by dsimp[B];omega);rw[<-N,<-M,<-L,Z,Z,Z];intro h;exact⟨λ Q=>(H h).1 (Y.mp Q),λ U=>(H h).2 (λ P=>zK (U.symm.trans (Y.mpr P)))⟩};{intro S a b c X V;have H:=S (a.1+1) (b.1+1) (c.1+1) (by omega) (yF X) (yF V) (by have:=c.2;omega);rw[Z,Z,Z]at H;have Y:=Q8 U b (by have:=wP.mp X;omega) (by have:=wP.mp V;have:=c.2;omega);intro h;exact⟨λ P=>(H h).1 (Y.mpr P),λ K=>(H h).2 (zE.mpr (λ Q=>K (Y.mp Q)))⟩}
def Kk{n:vK}(Z:An n)(Y:Z.Nodup)(X:Z.length=n):{w:Ad n//IJ.JS Z w}≃Cn Z:=((H8 n).toEquiv.subtypeEquiv (λ w=>Ml Z (Mn Y X) w)).trans (Vt Z)
end
open AL Cz
lemma La {M u}{T U:AJ M u}(h:As T U)
  {a b:vK}(Z:a < b)(Y:CF T b a):CF U b a:=by
 induction h with
 |refl=>exact Y
 |tail _ f X=>exact Xy f Z X
end AN
namespace AT.CI
open AL AN
def Bp{M u}(T:AJ M u):Bd M:=⟨Bq T,λ _ Z Y=>(EH T ⟨Z,Y⟩).1,λ _ _ i j x y=>Jb T ⟨i,j⟩ ⟨x,y⟩⟩
lemma Gw{M u}(T:AJ M u):(Bp T).Al u=T:=(Mr T).symm
lemma EF{M u}{T U:AJ M u}(Z:As T U):Bv (Bp T) (Bp U):=by intro x y S X V Y;have f:=(GG T X S).mp Y;exact E5 U X (yO (La Z V (f.resolve_right (λ z=>(not_lt_of_gt V) z.1))))
end AT.CI
namespace AN.Iy
open AE.AL
def Ih{M}(v w:Bd M):=((k2 M)×ˢ(k2 M)).filter (λ z:vK×vK=>0<z.1/\0<z.2/\v.AM z.1<v.AM z.2/\w.AM z.2<w.AM z.1)
lemma mem{M a b}{v w:Bd M}:(a,b)∈Ih v w↔A2 M a/\A2 M b/\v.AM a<v.AM b/\w.AM b<w.AM a:=by simp[Ih,A2];tauto
lemma JC2{M}(v:Bd M)(Z:∀x,A2 M x->v.AM x<M){t}(V:A2 M t):∃x,A2 M x/\v.AM x=t:=by let X:={x:vK//A2 M x};letI:wU X:=wW (λ x:X=>(⟨x.1,x.2.2⟩:wL M)) (λ x y Y=>xL (x5 wS Y));let f(x:X):X:=⟨v.AM x,v.Dc x x.2.1 x.2.2,Z _ x.2⟩;have h:jK f:=λ x y Y=>xL (v.inj _ _ x.2.1 x.2.2 y.2.1 y.2.2 (x5 xM Y));obtain⟨x,U⟩:=Finite.surjective_of_injective h (⟨t,V⟩:X);exact⟨x,x.2,x5 xM U⟩
lemma Uc{M}(v w:Bd M)(Z:∀x,A2 M x->v.AM x<M)(a b:vK)(V:A2 M a)(X:A2 M b)(R:v.AM a<v.AM b)(T:w.AM b<w.AM a):∃i j,A2 M i/\A2 M j/\v.AM i+1=v.AM j/\w.AM j<w.AM i:=by by_cases next:v.AM a+1=v.AM b;{exact⟨a,b,V,X,next,T⟩};obtain⟨c,U,S⟩:=JC2 v Z (t:=v.AM a+1) ⟨by lia,by have:=Z b X;lia⟩;by_cases Y:w.AM c<w.AM a;{exact⟨a,c,V,U,S.symm,Y⟩};exact Uc v w Z c b U X (by lia) (by lia)termination_by v.AM b-v.AM a decreasing_by lia
lemma Ej{M}(u:AF)(v w:Bd M)(Z:∀x,A2 M x->v.AM x<M)(le:Bv v w):As (v.Al u) (w.Al u):=by by_cases R:(Ih v w).Nonempty;{obtain⟨⟨a,b⟩,h⟩:=R;obtain⟨D,C,t,s⟩:=mem.mp h;obtain⟨i,j,X,U,B,E⟩:=Uc v w Z a b D C t s;let z:=v.swap (v.AM i) (v.Dc i X.1 X.2);have e:ES v z i j:=N1 v X U B;(have P:i<j:=by rcases t7 i j with h|rfl|h;{exact h};{omega};{have:=le j i U X h (by omega);omega});(have A(x)(T:A2 M x):z.AM x<M:=by have:=Z x T;have:=Z j U;dsimp[z,Bd.swap,DY];split_ifs<;>omega);(have q:Bv z w:=by intro x y T Q k O;by_cases Y:v.AM y<v.AM x;{exact le _ _ T Q k Y};obtain⟨rfl,rfl⟩:=e.F_ _ _ Q T O Y;exact E);(have N:Ih z w⊂Ih v w:=by refine Finset.ssubset_iff_of_subset ?_|>.mpr ?_;{intro p c;rcases p with⟨x,y⟩;obtain⟨T,Q,L,K⟩:=mem.mp c;apply mem.mpr ⟨T,Q,?_,K⟩;by_contra A6;obtain⟨rfl,rfl⟩:=e.F_ _ _ T Q L A6;omega};{exact⟨(i,j),mem.mpr ⟨X,U,by omega,E⟩,λ h=>by have:=(mem.mp h).2.2.1;have:=e.TT;omega⟩});have By:=Ej u z w A q;rcases ND (u:=u) P e with J|AY;{rwa[J]};{exact By.head AY}};{(suffices J:v.Al u=w.Al u by rw[J]);apply AJ.CW;rintro⟨a,b⟩V;have S:=(v.Al u).AG _ V;have d:a<b:=S.1;have l:b<=M:=S.2;have H:=(H4 (u:=u) v.Dc v.inj S.1 S.2).mp V;apply(H4 w.Dc w.inj S.1 S.2).mpr;intro i j X U;(have G:A2 M i:=by unfold Bn at X;unfold A2;omega);(have F:A2 M j:=by unfold CO at U;unfold A2;omega);have lt:=H i j X U;by_contra! n;have ne:w.AM i≠w.AM j:=λ h=>lt.ne (x5 v.AM (w.inj _ _ G.1 G.2 F.1 F.2 h));exact R ⟨(i,j),mem.mpr ⟨G,F,lt,by omega⟩⟩}termination_by(Ih v w).card decreasing_by exact w9 N
end AN.Iy
namespace AN
open AL
structure EU{M u}(S T:AJ M u)(A6 new_:AQ):Prop where
 Ei:A6∈S.AA
 Gl:A6∉T.AA
 HX:new_∉S.AA
 Eu:new_∈T.AA
 By:∀e,e≠A6->e≠new_->(e∈S.AA↔e∈T.AA)
def F9{M}(u:AF)(q:AV M)(A6 new_:AQ):=(A6=(q.a,q.r u)/\new_=(q.i,q.s u))\/(A6=(q.i,q.s u)/\new_=(q.a,q.r u))
lemma Gx{M u}{q:AV M}{S T:AJ M u}(f:Bz q S T):∃o g,EU S T o g/\F9 u q o g:=by have Z(V:AJ M u)(Y:(q.a,q.r u)∈V.AA)(X:(q.i,q.s u)∈V.AA):=V.Aj _ Y _ X (q.Av u);rcases f.JQ with⟨h,g⟩|⟨h,g⟩;{exact⟨_,_,⟨h,λ v=>Z _ v g,Z _ h,g,f.Ec⟩,yO ⟨rfl,rfl⟩⟩};{exact⟨_,_,⟨h,Z _ g,λ v=>Z _ v h,g,λ e b a=>f.Ec e a b⟩,yP ⟨rfl,rfl⟩⟩}
section
variable{M u}{S T:AJ M u}
lemma Im{a b}(f:EU S T a b){e}(A6:e∈S.AA)(Z:e∉T.AA):e=a:=by by_contra ne;exact Z ((f.By e ne (λ h=>f.HX (h▸A6))).mp A6)
lemma Iw{a b}(f:EU S T a b){e}(Z:e∉S.AA)(Y:e∈T.AA):e=b:=by by_contra ne;exact Z ((f.By e (λ h=>f.Gl (h▸Y)) ne).mpr Y)
lemma G3{o g:AQ}:EU S T o g↔(∀e,(e∈S.AA/\e∉T.AA)↔e=o)/\(∀e,(e∈T.AA/\e∉S.AA)↔e=g):=by constructor;{intro c;exact⟨λ _=>⟨λ z=>Im c z.1 z.2,λ e=>e▸⟨c.Ei,c.Gl⟩⟩,λ _=>⟨λ z=>Iw c z.2 z.1,λ e=>e▸⟨c.Eu,c.HX⟩⟩⟩};{rintro⟨a,b⟩;obtain⟨h,j⟩:=(a _).mpr rfl;obtain⟨k,l⟩:=(b _).mpr rfl;exact⟨h,j,l,k,λ e x y=>by grind only⟩}
end
end AN
namespace AL
section
open AE.AT AE.AN
lemma Ro(M lo n:vK)(Y:2<=lo)(C:wX AQ)(mem:∀a b,(a,b)∈C↔b=a+1/\a<M\/a=0/\lo<=b/\b<lo+n):C.card=M+n:=by let A:=(k2 M).image (λ i:vK=>(i,i+1));let B:=(k2 n).image (λ i:vK=>(0,i+lo));(have X:C=A∪B:=by ext⟨a,b⟩;simp only[mem,A,B,kZ,kQ,kV,y5];constructor;{rintro(⟨Z,T⟩|⟨S,R,Q⟩);{exact yO ⟨a,by lia,rfl,Z.symm⟩};{exact yP ⟨b-lo,by lia,by lia,by lia⟩}};{rintro(⟨i,V,rfl,rfl⟩|⟨i,V,rfl,rfl⟩)<;>lia});(have U:z6 A B:=by rw[kH];rintro⟨a,b⟩;simp[A,B];lia);rw[X,kG U,w6 _ (λ _ _ e=>x5 y3 e),w6 _ (λ _ _ e=>by have h:=x5 y6 e;simp at h;exact h)];simp
lemma Yd(m:vK)(v:Bd (m+1))(X:v.AM=id):(AK (v.Al CQ)).card=2*m+1:=by(have FQ(a b:vK):(a,b)∈(v.Al CQ).AA↔a<b/\b<=m+1/\(a=0\/b=a+1):=by change(a<b/\b<=m+1)/\(∃t,Dz (Am (m+1) CQ v.AM t) a b)↔_;simp only[X,Dz,Am,zI,false_iff,fO,id_eq];constructor;{rintro⟨⟨Z,Y⟩,t,U,T,V⟩;have h:=V (a+1) (by lia);lia};{rintro⟨Z,Y,h|h⟩;{exact⟨⟨Z,Y⟩,b-1,by lia,by lia,λ _ _ _=>by lia⟩};{exact⟨⟨Z,Y⟩,0,by lia,by lia,λ _ _ _=>by lia⟩}});convert Ro (m+1) 2 m (by decide) (AK (v.Al CQ)) _ using 1;{lia};{intro a b;rw[Ao,FQ];lia}
lemma QQ (m:vK) (T:Ba (m+1)):(AK T).card=2*m+1:=by
 let v:Bd (m+1):=⟨id,λ _ h _=>h,λ _ _ _ _ _ _ e=>e⟩
 have h:=Iy.Ej CQ v (CI.Bp T) (λ x h=>h.2)
  (λ a b _ _ Y X=>wK (Y.asymm X))
 rw [CI.Gw] at h
 induction h with
 | refl => exact Yd m _ rfl
 | tail _ f V =>
  obtain ⟨q,f,_⟩:=f
  obtain ⟨a,b,h,_⟩:=Gx f
  obtain ⟨x,y⟩:=G3.mp h
  have Z {S U:Ba (m+1)} {e:AQ}
    (h:∀ k,(k∈S.AA∧k∉U.AA)↔k=e):AK S \ AK U={e}:=by
   ext k; simpa only [kW,Ao,kX] using h k
  exact (Finset.card_sdiff_eq_card_sdiff_iff.mp (by rw [Z y,Z x];simp)).trans V
open AT in
lemma Qy{h:vK}(N:0<h)(T:AJ (2*h-1) CQ)(L:Df T):∃! x,x<h/\(x,x+h)∈T.AA:=by(have CB(m:vK)(U:Ba (m+1)):(∑_∈AK U,(1:ZMod 2))=1:=by simp[QQ,show(2:ZMod 2)=0 by decide]);(have Z(M:vK)(P:0<M)(U:Ba M):(∑_∈AK U,(1:ZMod 2))=1:=by obtain⟨m,rfl⟩:=qL P.ne';exact CB m U);have Y:=Z (2*h-1) (by omega) T;(have K:∃x,x<h/\(x,x+h)∈T.AA:=by by_contra! S;(have B1:(∑_∈AK T,(1:ZMod 2))=0:=by apply Finset.sum_involution (g:=λ e _=>Ce h e);{intro _ _;decide};{intro e R _;rcases e with⟨a,b⟩;have X:=(Ao _ _).mp R;have v:=T.AG _ X;intro V;have⟨ah,eq⟩:=VJ N v.1 (by have:=v.2;change b<=2*h-1 at this;omega) V;exact S a ah (eq▸X)};{intro e R;exact(Ao _ _).mpr (L _ ((Ao _ _).mp R))};{intro e R;exact OE N (T.AG _ ((Ao _ _).mp R))});exact one_ne_zero (Y.symm.trans B1));obtain⟨x,J,Q⟩:=K;refine⟨x,⟨J,Q⟩,?_⟩;rintro y⟨H,O⟩;by_contra ne;apply T.Aj _ Q _ O;change Aw x (x+h) y (y+h);unfold Aw;omega
end
end AL
namespace AL
section
open AN
structure Bh(M:vK)(u:AF)(V:vK->Prop)where
 AA:xA AQ
 AG:∀e∈AA,AR M e/\V e.1/\V e.2
 Aj:∀e∈AA,∀f∈AA,¬A8 M u e f
 BX:∀e,AR M e->V e.1->V e.2->(∀f∈AA,¬A8 M u e f)->e∈AA
lemma Bh.ext{M u V}{A B:Bh M u V}(h:A.AA=B.AA):A=B:=by cases A;cases B;congr
lemma Bh.CW{M u V}{A B:Bh M u V}(h:A.AA⊆B.AA):A=B:=by apply Bh.ext;refine xB h (λ e Z=>?_);obtain⟨v,a,b⟩:=B.AG _ Z;exact A.BX e v a b (λ f Y=>B.Aj _ Z _ (h Y))
def A_(M:vK)(u:AF)(d:AQ)(IS:zC)(k:vK):Prop:=let p:=Aq M u d.1;let q:=Aq M u d.2;let t:=Aq M u k;if IS then min p q<=t/\t<=max p q else t<=min p q\/max p q<=t
def Bx{M u d}(b:zC)(e:AQ):=A_ M u d b e.1/\A_ M u d b e.2
lemma Gq{M u d e f}(Z:@Bx M u d zS e)(Y:@Bx M u d zH f):¬A8 M u e f:=by grind[Bx,A_,A8,Aw]
lemma I_{M u d e}(h:¬A8 M u d e):@Bx M u d zS e\/@Bx M u d zH e:=by unfold Bx A_;simp only[tJ,tG,reduceCtorEq];unfold A8 Aw at h;omega
lemma SO{M u}(d:AQ)(b:zC):@Bx M u d b d:=by cases b<;>simp[Bx,A_];omega
lemma Ok{M u}{d e:AQ}(b:zC)(Z:@Bx M u d b e):¬A8 M u d e:=by cases b;{exact Gq (SO d zS) Z};{exact λ h=>Gq Z (SO d zH) (Dk h)}
lemma Pv{M u d k}(Y:AR M d)(S:k<=M)(V:A_ M u d zS k)(U:A_ M u d zH k):k=d.1\/k=d.2:=by unfold A_ at V U;simp only[tJ,tG,reduceCtorEq]at V U;have X:d.1<=M:=Y.1.le.trans Y.2;(have T:Aq M u k=Aq M u d.1\/Aq M u k=Aq M u d.2:=by omega);(have Z{y}(R:y<=M)(p:Aq M u k=Aq M u y):k=y:=by unfold Aq at p;split_ifs at p<;>omega);exact T.imp (Z X) (Z Y.2)
lemma Nb{M u}{d e:AQ}(V:AR M d)(X:AR M e)(Z:@Bx M u d zS e)(Y:@Bx M u d zH e):e=d:=by have U:=Pv V (X.1.le.trans X.2) Z.1 Y.1;have T:=Pv V X.2 Z.2 Y.2;unfold AR at*;exact y2 (by omega) (by omega)
def BP{M u}(d:AQ)(b:zC)(T:AJ M u)(Y:d∈T.AA):Bh M u (A_ M u d b)where
 AA:={e|e∈T.AA/\@Bx M u d b e}
 AG e he:=⟨T.AG e he.1,he.2⟩
 Aj _ he _ hf:=T.Aj _ he.1 _ hf.1
 BX e hval h₁ h₂ CA:=by refine⟨T.BX _ hval (λ f hf=>?_),h₁,h₂⟩;have Z:=I_ (T.Aj d Y f hf);cases b;{exact Z.elim (λ h=>λ X=>Gq h ⟨h₁,h₂⟩ (Dk X)) (λ h=>CA _ ⟨hf,h⟩)};{exact Z.elim (λ h=>CA _ ⟨hf,h⟩) (λ h=>Gq ⟨h₁,h₂⟩ h)}
lemma Ez{M u}{T V U:AJ M u}(p:As T V)(q:As V U){d:AQ}(Z:d∈T.AA)(Y:d∈U.AA):d∈V.AA:=by have h:=LQ u (AT.CI.EF p) (AT.CI.EF q);simp only[AT.CI.Gw]at h;exact h ⟨Z,Y⟩
lemma H7{M u}(T U:AJ M u):Ck T U↔∃q:AV M,ER u q T.AA U.AA:=⟨λ⟨q,f,Z⟩=>⟨q,Ts f Z⟩,λ⟨q,s⟩=>⟨q,Zb s,s.2.1⟩⟩
def Fy{M u V}(A B:Bh M u V):Prop:=∃q:AV M,ER u q A.AA B.AA
abbrev Cp{M u V}:=y8 (@Fy M u V)
lemma LY {M u d e}{T:AJ M u}
  (Z:d∈T.AA)(Y:e∈T.AA)(b:zC):@Bx M u d b e∨@Bx M u d (!b) e:=by
 have H:=I_ (T.Aj _ Z _ Y)
 cases b with
 |false=>exact H.symm
 |true=>exact H
lemma T9 {M u d e f}(b:zC)(Z:@Bx M u d b e)
  (Y:@Bx M u d (!b) f):¬A8 M u e f:=by
 cases b with
 |true=>exact Gq Z Y
 |false=>exact λ h=>Gq Y Z (Dk h)
end
structure AS(M:vK)(V:vK->Prop)(m:vK)where
 AH:vK->vK
 C0:vK->vK
 AG:∀i,i<=m->AH i<=M/\V (AH i)
 AO:∀x,x<=M->V x->C0 x<=m
 leftInv:∀i,i<=m->C0 (AH i)=i
 F7:∀x,x<=M->V x->AH (C0 x)=x
 BG:∀i j,i<j->j<=m->AH i<AH j
namespace AS
def Dr(M:vK)(V:vK->Prop):wX vK:=by classical exact(k2 (M+1)).filter V
@[simp]theorem Cv{M V x}:x∈Dr M V↔x<=M/\V x:=by classical simp[Dr]
def FY{M V m}(T:(Dr M V).card=m+1):AS M V m:=by let E:=(Dr M V).orderIsoOfFin T;let l(i:vK):=if hi:i<=m then(E ⟨i,by omega⟩).1 else 0;let k(x:vK):=if hx:x∈Dr M V then(E.symm ⟨x,hx⟩).1 else 0;refine⟨l,k,?_,?_,?_,?_,?_⟩;{intro i hi;simp only[l,tA hi];exact Cv.mp (E ⟨i,by omega⟩).2};{intro x Z Y;have mem:=Cv.mpr ⟨Z,Y⟩;simp only[k,tA mem];exact qW (E.symm ⟨x,mem⟩).2};{intro i hi;simp only[l,tA hi,k,tA (E ⟨i,by omega⟩).2,Subtype.coe_eta,E.symm_apply_apply]};{intro x Z Y;have mem:=Cv.mpr ⟨Z,Y⟩;have S:=qW (E.symm ⟨x,mem⟩).2;simp only[k,tA mem,l,tA S,Fin.eta,E.apply_symm_apply]};{intro i j X U;simp only[l,tA U,tA (X.le.trans U)];exact E.strictMono (show(⟨i,by omega⟩:wL (m+1))<⟨j,by omega⟩from X)}
lemma Ip{M V m}(C:AS M V m){i j}(Z:i<=m)(Y:j<=m):C.AH i<C.AH j↔i<j:=by refine⟨λ h=>?_,λ lt=>C.BG i j lt Y⟩;rcases t7 i j with lt|rfl|lt;{exact lt};{omega};{have:=C.BG j i lt Z;omega}
lemma KS{M V m}(C:AS M V m){x y}(Y:x<y)(Z:y<=M)(X:V x)(U:V y):C.C0 x<C.C0 y:=by apply(C.Ip (C.AO x (Y.le.trans Z) X) (C.AO y Z U)).mp;rwa[C.F7 _ (Y.le.trans Z) X,C.F7 _ Z U]
def Bm(f:vK->vK)(d:AQ):AQ:=(f d.1,f d.2)
section
variable{M V m}(C:AS M V m)
include C
lemma Ix{d}(Z:AR m d):AR M (Bm C.AH d)/\V (C.AH d.1)/\V (C.AH d.2):=⟨⟨C.BG _ _ Z.1 Z.2,(C.AG _ Z.2).1⟩,(C.AG _ (Z.1.le.trans Z.2)).2,(C.AG _ Z.2).2⟩
lemma KB{e}(X:AR M e)(Y:V e.1)(Z:V e.2):AR m (Bm C.C0 e):=⟨C.KS X.1 X.2 Y Z,C.AO _ X.2 Z⟩
lemma PK{d}(Z:AR m d):Bm C.C0 (Bm C.AH d)=d:=y2 (C.leftInv _ (Z.1.le.trans Z.2)) (C.leftInv _ Z.2)
lemma HY{e}(X:AR M e)(Z:V e.1)(Y:V e.2):Bm C.AH (Bm C.C0 e)=e:=y2 (C.F7 _ (X.1.le.trans X.2) Z) (C.F7 _ X.2 Y)
lemma HU(u:AF){i j}(Z:i<=m)(Y:j<=m):Aq M u (C.AH i)<Aq M u (C.AH j)↔Aq m (u∘C.AH) i<Aq m (u∘C.AH) j:=by have X:=(C.AG _ Z).1;have V:=(C.AG _ Y).1;have U:=C.Ip Z Y;have T:=C.Ip Y Z;dsimp[Aq,Function.comp_def];split_ifs<;>omega
lemma Ik(u:AF){d e}(X:AR m d)(V:AR m e):A8 M u (Bm C.AH d) (Bm C.AH e)↔A8 m (u∘C.AH) d e:=by have Z:=X.1.le.trans X.2;have Y:=V.1.le.trans V.2;simp only[A8,Bm,Aw,C.HU u Z V.2,C.HU u V.2 Z,C.HU u Z Y,C.HU u Y Z,C.HU u X.2 Y,C.HU u Y X.2,C.HU u X.2 V.2,C.HU u V.2 X.2]
def A3{u}(A:Bh M u V):AJ m (u∘C.AH)where
 AA:={e|AR m e/\Bm C.AH e∈A.AA}
 AG _ h:=h.1
 Aj _ hd _ he:=λ U=>A.Aj _ hd.2 _ he.2 ((C.Ik u hd.1 he.1).mpr U)
 BX e v CA:=by refine⟨v,A.BX _ (C.Ix v).1 (C.Ix v).2.1 (C.Ix v).2.2 ?_⟩;intro f T U;obtain⟨X,Z,Y⟩:=A.AG f T;have w:=C.KB X Z Y;apply CA _ ⟨w,by rwa[C.HY X Z Y]⟩;exact(C.Ik u v w).mp (by rwa[C.HY X Z Y])
def JCU{u}(T:AJ m (u∘C.AH)):Bh M u V where
 AA:=Bm C.AH '' T.AA
 AG:=by rintro _⟨e,h,rfl⟩;exact C.Ix (T.AG e h)
 Aj:=by rintro _⟨e,X,rfl⟩_⟨f,Z,rfl⟩;exact(C.Ik u (T.AG e X) (T.AG f Z)).not.mpr (T.Aj _ X _ Z)
 BX e v v₁ v₂ CA:=by have w:=C.KB v v₁ v₂;refine⟨_,T.BX _ w ?_,C.HY v v₁ v₂⟩;intro f Z U;have Y:=CA _ ⟨f,Z,rfl⟩;apply Y;rw[<-C.HY v v₁ v₂];exact(C.Ik u w (T.AG f Z)).mpr U
def BH(u:AF):Bh M u V≃AJ m (u∘C.AH)where
 toFun:=C.A3
 invFun:=C.JCU
 left_inv A:=by apply Bh.CW;rintro _⟨d,⟨_,h⟩,rfl⟩;exact h
 right_inv T:=by symm;apply AJ.CW;exact λ e Z=>⟨T.AG _ Z,e,Z,rfl⟩
def D_(q:AV m):AV M where
 a:=C.AH q.a
 i:=C.AH q.i
 j:=C.AH q.j
 c:=C.AH q.c
 ai:=C.BG _ _ q.ai ((q.ij.le.trans q.jc.le).trans q.AO)
 ij:=C.BG _ _ q.ij (q.jc.le.trans q.AO)
 jc:=C.BG _ _ q.jc q.AO
 AO:=(C.AG _ q.AO).1
end
lemma XT{m u}(q:AV m):AR m (EM q u)/\AR m (Dy q u):=by obtain⟨a,i,j,c,Z,Y,X,V⟩:=q;dsimp[EM,Dy,AV.r,AV.s];split_ifs<;>dsimp[AR]<;>omega
lemma Yf{M V m}(C:AS M V m)(q:AV m)(u:AF):Bm C.AH (EM q (u∘C.AH))=EM (C.D_ q) u/\Bm C.AH (Dy q (u∘C.AH))=Dy (C.D_ q) u:=by grind[EM,Dy,D_,AV.r,AV.s,Bm]
lemma UI{M V m}(C:AS M V m){e d}(Y:AR m e)(X:AR m d)(Z:Bm C.AH e=Bm C.AH d):e=d:=by have r:=x5 (Bm C.C0) Z;rwa[C.PK Y,C.PK X]at r
lemma Ng{M V m u}(C:AS M V m)(q:AV m)(A B:Bh M u V):ER u (C.D_ q) A.AA B.AA↔ER (u∘C.AH) q (C.A3 A).AA (C.A3 B).AA:=by obtain⟨L,K⟩:=C.Yf q u;obtain⟨T,S⟩:=XT (u:=u∘C.AH) q;unfold ER;rw[<-L,<-K];constructor;{rintro⟨J,H,P⟩;refine⟨⟨T,J⟩,⟨S,H⟩,?_⟩;intro e X U;change(AR m e/\_)↔AR m e/\_;apply x0;intro v;exact P _ (λ O=>X (C.UI v T O)) (λ O=>U (C.UI v S O))};{rintro⟨J,H,P⟩;refine⟨J.2,H.2,?_⟩;intro e X U;by_cases E1:AR M e/\V e.1/\V e.2;{obtain⟨v,R,Q⟩:=E1;have w:=C.KB v R Q;have O:=C.HY v R Q;have Z{d}(h:e≠Bm C.AH d):Bm C.C0 e≠d:=λ N=>h (O.symm.trans (x5 (Bm C.AH) N));have Y:=P _ (Z X) (Z U);change(AR m _/\_∈A.AA)↔AR m _/\_∈B.AA at Y;simpa only[w,f1,O]using Y};{exact⟨λ N=>wK (E1 (A.AG _ N)),λ N=>wK (E1 (B.AG _ N))⟩}}
section
variable{M V m u}(C:AS M V m)(A B:Bh M u V)
include C A B
lemma SB{q:AV M}(Cd:ER u q A.AA B.AA):∃t:AV m,C.D_ t=q:=by obtain⟨a,i,j,c,O,N,L,X⟩:=q;have Z:=(A.AG _ Cd.1).2;have Y:=(B.AG _ Cd.2.1).2;dsimp[EM,Dy,AV.r,AV.s]at Z Y;(have U:V a/\V i/\V j/\V c:=by split_ifs at Z Y<;>exact⟨by tauto,by tauto,by tauto,by tauto⟩);obtain⟨K,T,S,R⟩:=U;have Q:=L.le.trans X;have P:=N.le.trans Q;have J:=O.le.trans P;let t:AV m:=⟨C.C0 a,C.C0 i,C.C0 j,C.C0 c,C.KS O P K T,C.KS N Q T S,C.KS L X S R,C.AO _ X R⟩;exact⟨t,by simp[t,D_,C.F7 _ J K,C.F7 _ P T,C.F7 _ Q S,C.F7 _ X R]⟩
lemma Sq:Fy A B↔Ck (C.A3 A) (C.A3 B):=by rw[H7];constructor;{rintro⟨q,AY⟩;obtain⟨t,Z⟩:=C.SB A B AY;exact⟨t,(C.Ng t A B).mp (Z▸AY)⟩};{rintro⟨t,AY⟩;exact⟨C.D_ t,(C.Ng t A B).mpr AY⟩}
lemma Db:Cp A B↔As (C.A3 A) (C.A3 B):=by constructor;{exact ReflTransGen.lift C.A3 (λ X Y=>(C.Sq X Y).mp) A B};{intro Z;let E:=C.BH u;(have V(S T:AJ m (u∘C.AH))(U:Ck S T):Fy (E.symm S) (E.symm T):=by apply(C.Sq _ _).mpr;change Ck (E (E.symm S)) (E (E.symm T));simpa using U);have h:=ReflTransGen.lift E.symm V (E A) (E B) Z;change Cp (E.symm (E A)) (E.symm (E B))at h;simpa using h}
end
end AS
def CT{Z:Type*}(M:vK)(u:AF)(D:Z->AQ)(s:Z->zC)(x:vK):Prop:=∀i,A_ M u (D i) (s i) x
structure CV(ι:Type*)(M:vK)(u:AF)where
 BC:ι->AQ
 AG:∀i,AR M (BC i)
 Aj:∀i j,¬A8 M u (BC i) (BC j)
namespace CV
section
variable{ι M u}(D:CV ι M u)
include D
abbrev At:={T:AJ M u//∀i,D.BC i∈T.AA}
abbrev CY(s:ι->zC):=Bh M u (CT M u D.BC s)
lemma EZ{e}(CA:∀i,¬A8 M u (D.BC i) e):∃s:ι->zC,∀i,@Bx M u (D.BC i) (s i) e:=by refine⟨λ i=>if@Bx M u (D.BC i) zS e then zS else zH,?_⟩;intro i;dsimp only;split;{assumption};{exact(I_ (CA i)).resolve_left (by assumption)}
lemma HN{e f:AQ}{s t:ι->zC}(ne:s≠t)(Z:∀i,@Bx M u (D.BC i) (s i) e)(Y:∀i,@Bx M u (D.BC i) (t i) f):¬A8 M u e f:=by obtain⟨i,V⟩:=Function.ne_iff.mp ne;(have X:t i=!(s i):=by cases a:s i<;>cases b:t i<;>simp_all);exact T9 (s i) (Z i) (X▸Y i)
def A3(T:D.At)(s:ι->zC):D.CY s where
 AA:={e|e∈T.1.AA/\∀i,@Bx M u (D.BC i) (s i) e}
 AG e he:=⟨T.1.AG e he.1,λ i=>(he.2 i).1,λ i=>(he.2 i).2⟩
 Aj e he f hf:=T.1.Aj e he.1 f hf.1
 BX e v v₁ v₂ CA:=by refine⟨T.1.BX _ v ?_,λ i=>⟨v₁ i,v₂ i⟩⟩;intro f hf;obtain⟨t,Z⟩:=D.EZ (λ i=>T.1.Aj _ (T.2 i) _ hf);by_cases Y:s=t;{exact CA f ⟨hf,Y▸Z⟩};{exact D.HN Y (λ i=>⟨v₁ i,v₂ i⟩) Z}
lemma T5{s:ι->zC}(X:D.CY s)(j:ι)(Z:∀i,@Bx M u (D.BC i) (s i) (D.BC j)):D.BC j∈X.AA:=by apply X.BX _ (D.AG j) (λ i=>(Z i).1) (λ i=>(Z i).2);intro e U;obtain⟨_,Y,V⟩:=X.AG e U;exact Ok (s j) ⟨Y j,V j⟩
def DU (X:∀ s,D.CY s):D.At:=by
  let T:AJ M u:={
    AA:={e | ∃ s,e∈(X s).AA}
    AG:=by rintro e ⟨s,R⟩; exact ((X s).AG _ R).1
    Aj:=by
      rintro e ⟨s,R⟩ f ⟨t,Q⟩
      by_cases P:s=t
      · subst t; exact (X s).Aj _ R _ Q
      · obtain ⟨_,Z,Y⟩:=(X s).AG _ R
        obtain ⟨_,V,U⟩:=(X t).AG _ Q
        exact D.HN P (λ i => ⟨Z i,Y i⟩) (λ i => ⟨V i,U i⟩)
    BX:=by
      intro e v CA
      have O (i:ι):¬A8 M u (D.BC i) e:=by
        obtain ⟨s,S⟩:=D.EZ (λ j => D.Aj j i)
        exact λ h => CA _ ⟨s,D.T5 _ _ S⟩ (Dk h)
      obtain ⟨s,S⟩:=D.EZ O
      exact ⟨s,(X s).BX _ v (λ i => (S i).1) (λ i => (S i).2)
        (λ f Q => CA _ ⟨s,Q⟩)⟩ }
  refine ⟨T,λ i => ?_⟩
  obtain ⟨s,S⟩:=D.EZ (λ j => D.Aj j i)
  exact ⟨s,D.T5 _ _ S⟩
def BH:D.At≃(∀s,D.CY s)where
 toFun:=D.A3
 invFun:=D.DU
 left_inv T:=by apply xL;apply AJ.CW;rintro e⟨s,h,_⟩;exact h
 right_inv X:=by funext s;symm;apply Bh.CW;intro e Z;obtain⟨_,Y,V⟩:=(X s).AG _ Z;exact⟨⟨s,Z⟩,λ i=>⟨Y i,V i⟩⟩
end
def HP{V:Type*}{Z:V->Type*}(r:∀i,Z i->Z i->Prop)(X Y:∀i,Z i):=∃i,r i (X i) (Y i)/\∀j,j≠i->X j=Y j
lemma TF{ι M u}(D:CV ι M u)(T U:D.At){q:AV M}(BF:ER u q T.1.AA U.1.AA):∃s,ER u q (D.A3 T s).AA (D.A3 U s).AA/\∀t,t≠s->D.A3 T t=D.A3 U t:=by obtain⟨Z,Y,X⟩:=BF;obtain⟨s,Q⟩:=D.EZ (λ i=>T.1.Aj _ (T.2 i) _ Z);obtain⟨t,P⟩:=D.EZ (λ i=>U.1.Aj _ (U.2 i) _ Y);(have N:s=t:=by by_contra L;exact D.HN L Q P (J8 q u));subst t;refine⟨s,⟨⟨Z,Q⟩,⟨Y,P⟩,λ e V S=>xZ λ _=>X e V S⟩,?_⟩;intro t ne;apply Bh.ext;ext e;apply xZ;intro R;apply X;{intro O;exact D.HN ne (O▸R) P (J8 q u)};{intro O;exact D.HN ne (O▸R) Q (Dk (J8 q u))}
lemma KR{ι M u}(D:CV ι M u)(T U:D.At):Ck T.1 U.1↔HP (λ _=>Fy) (D.BH T) (D.BH U):=by constructor;{intro f;obtain⟨q,BF⟩:=(H7 _ _).mp f;obtain⟨s,z,By⟩:=D.TF T U BF;exact⟨s,⟨q,z⟩,By⟩};{rintro⟨s,⟨q,X,V,S⟩,R⟩;apply(H7 _ _).mpr;refine⟨q,X.1,V.1,?_⟩;intro e Z Y;(have mem(A:D.At):e∈A.1.AA↔∃t,e∈(D.BH A t).AA:=by constructor;{intro P;obtain⟨t,Q⟩:=D.EZ (λ i=>A.1.Aj _ (A.2 i) _ P);exact⟨t,P,Q⟩};{rintro⟨t,Q⟩;exact Q.1});rw[mem T,mem U];apply tD;intro t;by_cases O:t=s;{subst t;exact S e Z Y};{rw[R t O]}}
lemma R_ {Z:Type*} [wU Z] {V:Z→Type*} (r:∀ i,V i→V i→Prop)
    (X Y:∀ i,V i):
    y8 (HP r) X Y↔∀ i,y8 (r i) (X i) (Y i):=by
  constructor
  · intro p j
    induction p with
    | refl => exact .refl
    | tail _ edge U =>
      obtain ⟨i,s,h⟩:=edge
      by_cases e:j=i
      · subst j;exact U.tail s
      · exact h j e ▸ U
  · intro p
    let _:=jH Z
    have H1 (S:wX Z):y8 (HP r) X (S.piecewise Y X):=by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.piecewise_empty] using (ReflTransGen.refl (r:=HP r) (a:=X))
      | @insert i S hi U =>
        let f:=jO (S.piecewise Y X) i
        have AY (v w:V i) (h:r i v w):HP r (f v) (f w):=
          ⟨i,by simpa [f] using h,λ j n=>by simp [f,jQ n]⟩
        have q:=ReflTransGen.lift f AY _ _ (p i)
        change y8 (HP r) (f (X i)) (f (Y i)) at q
        rw [show f (X i)=S.piecewise Y X by simp [f,Finset.update_piecewise_of_notMem _ _ _ hi]] at q
        rw [Finset.piecewise_insert];exact U.trans q
    simpa using H1 Finset.univ
lemma Db {ι M u} [wU ι] (D:CV ι M u) (T U:D.At):
    As T.1 U.1↔
      ∀ s,Cp (D.A3 T s) (D.A3 U s):=by
  constructor
  · intro Y
    let A:=T.1
    let B:=U.1
    have R {S V:AJ M u} (P:∀ i,D.BC i∈S.AA)
        (Q:∀ i,D.BC i∈V.AA) (p:As S V):
        y8 (HP (λ _ => Fy)) (D.BH ⟨S,P⟩) (D.BH ⟨V,Q⟩):=by
      induction p with
      | refl => exact .refl
      | @tail W Z tail st ih =>
        have O:=λ i => Ez tail (.single st) (P i) (Q i)
        exact (ih O).tail ((D.KR ⟨W,O⟩ ⟨Z,Q⟩).mp st)
    exact (R_ _ _ _).mp (R T.2 U.2 Y)
  · intro X
    have Y:=(R_ (λ _ => Fy) (D.BH T) (D.BH U)).mpr X
    let F (z:∀ s,D.CY s):=(D.BH.symm z).1
    have st (z w:∀ s,D.CY s) (p:HP (λ _ => Fy) z w):Ck (F z) (F w):=by
      apply (D.KR (D.BH.symm z) (D.BH.symm w)).mpr
      simpa using p
    have p:=ReflTransGen.lift F st _ _ Y
    change As (D.BH.symm (D.BH T)).1 (D.BH.symm (D.BH U)).1 at p
    simpa using p
end CV
def Sr{M u}{V W:vK->Prop}(Z:V=W)(A:Bh M u V):Bh M u W:=Z▸A
lemma Vx{M u}{V W:vK->Prop}(Z:V=W)(A:Bh M u V):(Sr Z A).AA=A.AA:=by cases Z;rfl
lemma Lc{M u d b}{T U:AJ M u}{dt:d∈T.AA}{du:d∈U.AA}(X:BP d b T dt=BP d b U du){e}(Z:@Bx M u d b e):e∈T.AA↔e∈U.AA:=by have Y:=Set.ext_iff.mp (x5 Bh.AA X) e;simpa only[BP,xE,and_iff_left Z]using Y
def MK{M u}(d:AQ)(R:AR M d):{T:AJ M u//d∈T.AA}≃Bh M u (A_ M u d zS)×Bh M u (A_ M u d zH):=by let g(T:{T:AJ M u//d∈T.AA}):=(BP d zS T.1 T.2,BP d zH T.1 T.2);refine wC g ⟨?_,?_⟩;{intro X Y S;apply xL;apply AJ.CW;intro e U;rcases I_ (X.1.Aj _ X.2 _ U)with t|f;{exact(Lc (dt:=X.2) (du:=Y.2) (x5 y3 S) t).mp U};{exact(Lc (dt:=X.2) (du:=Y.2) (x5 y6 S) f).mp U}};{rintro⟨A,B⟩;let D:CV xQ M u:=⟨λ _=>d,λ _=>R,λ _ _=>by unfold A8 Aw;omega⟩;let Z(b:zC):Bh M u (A_ M u d b):=match b with|true=>A|false=>B;(have EZ(s:xQ->zC):A_ M u d (s ())=CT M u D.BC s:=by funext z;exact propext ⟨λ h i=>by cases i;exact h,λ h=>h ()⟩);let F(s:xQ->zC):D.CY s:=Sr (EZ s) (Z (s ()));let X:=D.BH.symm F;(have V(b:zC):BP d b X.1 (X.2 ())=Z b:=by have S:=x5 Bh.AA (x7 (D.BH.apply_symm_apply F) (λ _=>b));rw[show(F λ _=>b).AA=(Z b).AA from Vx _ _]at S;apply Bh.CW;intro e U;exact S▸(show e∈(D.BH X (λ _=>b)).AA from⟨U.1,λ _=>U.2⟩));exact⟨⟨X.1,X.2 ()⟩,y2 (V zS) (V zH)⟩}
lemma XC{M u V W}{A B:Bh M u V}{C E:Bh M u W}(v:V=W)(a:A.AA=C.AA)(b:B.AA=E.AA):Cp A B↔Cp C E:=by subst W;rw[Bh.ext a,Bh.ext b]
lemma Lx{M u d}{T U:AJ M u}(V:d∈T.AA)(R:d∈U.AA):As T U↔Cp (BP d zS T V) (BP d zS U R)/\Cp (BP d zH T V) (BP d zH U R):=by let D:CV xQ M u:=⟨λ _=>d,λ _=>T.AG _ V,λ _ _=>T.Aj _ V _ V⟩;let X:D.At:=⟨T,λ _=>V⟩;let Y:D.At:=⟨U,λ _=>R⟩;(have Z(s:xQ->zC):Cp (D.A3 X s) (D.A3 Y s)↔Cp (BP d (s ()) T V) (BP d (s ()) U R):=by apply XC;{funext z;exact propext ⟨λ h=>h (),λ h i=>by cases i;exact h⟩};all_goals ext e;exact x0 λ _=>⟨λ h=>h (),λ h i=>by cases i;exact h⟩);refine(D.Db X Y).trans ⟨λ S=>⟨(Z λ _=>zS).mp (S _),(Z λ _=>zH).mp (S _)⟩,?_⟩;rintro⟨a,b⟩s;apply(Z s).mpr;cases e:s ()<;>simpa[e]using(by first|exact a|exact b:_)
end AL
def Rm(n k:vK):=(2*n-k).choose n
def JDB(n k:vK):=(n+1)*(2*n-k).choose (n+1)
def Ac{Z:Type*}(r:Z->Z->Prop):xA (Z×Z):={p|r p.1 p.2/\∀x y,r p.1 x->r x p.2->r p.1 y->r y p.2->r x y\/r y x}
lemma C6{α β:Type*}{r:α->α->Prop}{s:β->β->Prop}(E:α≃β)(Z:∀x y,r x y↔s (E x) (E y))(X Y:α):(X,Y)∈Ac r↔(E X,E Y)∈Ac s:=by apply xY (Z X Y);exact E.forall_congr λ _=>E.forall_congr λ _=>by simp only[<-Z]
namespace AN
open AL Cz
def Gs{n:vK}{Z:An n}(T U:Cn Z):Prop:=As T.1 U.1
end AN
namespace AL
def DA(M k x:vK):=if x<=k then k-x else M+1+k-x
lemma Xo{M k x}(Z:k<=M)(Y:x<=M):DA M k x<=M:=by unfold DA;split<;>omega
lemma Rf{M k x}(Z:k<=M)(Y:x<=M):DA M k (DA M k x)=x:=by unfold DA;split_ifs<;>omega
lemma TQ(a b x y:vK):Aw (min a b) (max a b) (min x y) (max x y)↔Aw a b x y:=by exact Hb (M:=0) (u:=λ _=>zH)
set_option maxHeartbeats 4000000 in
lemma WN{M k a b x y:vK}(Z:k<=M)(Y:a<=M)(X:b<=M)(V:x<=M)(U:y<=M)(h:Aw a b x y):Aw (DA M k a) (DA M k b) (DA M k x) (DA M k y):=by unfold DA Aw at*;split_ifs<;>rcases h with h|h|h|h|h|h|h|h<;>omega
abbrev Dm(M k:vK):=Ag (DA M k)
lemma G5{M k}(Z:k<=M){e:AQ}(Y:AR M e):AR M (Dm M k e):=by exact I2 _ _ Y (λ _=>Xo Z) (λ _=>Rf Z)
lemma GH{M k}(Z:k<=M){e:AQ}(v:AR M e):Dm M k (Dm M k e)=e:=by exact HB _ _ v (λ _=>Rf Z)
lemma NQ{M k}(X:k<=M){e f:AQ}(Z:AR M e)(Y:AR M f):A8 M CQ e f->A8 M CQ (Dm M k e) (Dm M k f):=by intro V;exact(TQ _ _ _ _).mpr (WN X (tY Z.1.le Z.2) Z.2 (tY Y.1.le Y.2) Y.2 V)
def Dp{M}(k:vK)(Z:k<=M)(T:Ba M):Ba M:=by apply T.M8 (Dm M k) (G5 Z) (λ v=>⟨_,G5 Z v,GH Z v⟩);intro e f Y X;refine⟨λ h=>?_,NQ Z Y X⟩;simpa only[GH Z Y,GH Z X]using NQ Z (G5 Z Y) (G5 Z X) h
lemma VE{M}(k:vK)(Z:k<=M)(T:Ba M):Dp k Z (Dp k Z T)=T:=by apply AJ.CW;rintro _⟨_,⟨f,Y,rfl⟩,rfl⟩;rwa[GH Z (T.AG _ Y)]
lemma QW{h k x}(Z:0<h)(Y:k<2*h)(X:x<2*h):BD h (DA (2*h-1) k x)=DA (2*h-1) k (BD h x):=by unfold BD DA;split_ifs<;>omega
lemma Mz{h k}(Z:0<h)(V:k<=2*h-1){e:AQ}(v:AR (2*h-1) e):Dm (2*h-1) k (Ce h e)=Ce h (Dm (2*h-1) k e):=by obtain⟨a,b⟩:=e;have Y:=v.1;have X:=v.2;change a<b at Y;change b<=2*h-1 at X;change Ag _ (Ak _ _)=Ag _ (Ak _ _);rw[GK,GK,QW Z (by lia) (by lia:a<2*h),QW Z (by lia) (by lia:b<2*h)]
lemma Pn{h k:vK}(Y:0<h)(Z:k<=2*h-1)(T:Ba (2*h-1))(X:Df T):Df (Dp k Z T):=by rintro _⟨e,mem,rfl⟩;exact⟨_,X _ mem,Mz Y Z (T.AG _ mem)⟩
abbrev BB(h j b:vK):=2<=b/\(b<=j\/b=h)
def C8(h j k a b:vK):=a<b/\b<=h/\((a=0/\b=1)\/(2<=a/\(b=a+1\/(b=h/\j<=a)))\/(BB h j b/\((a=0/\k<=b)\/(a=1/\b<=k))))
def FW{h j:vK}(S:2<=j)(R:j<h)(k:vK)(U:BB h j k):Ba h where
 AA:={e|C8 h j k e.1 e.2}
 AG e mem:=⟨mem.1,mem.2.1⟩
 Aj:=by rintro⟨a,b⟩Y⟨c,d⟩X;change C8 h j k a b at Y;change C8 h j k c d at X;rw[EK Y.1 X.1];unfold C8 BB at*;omega
 BX:=by rintro⟨a,b⟩⟨lt,V⟩CA;change a<b at lt;change b<=h at V;change C8 h j k a b;have Cu(x y:vK)(s:C8 h j k x y):=(EK (M:=h) lt s.1).not.mp (CA (x,y) s);have Q:=Cu 0 k (by unfold C8 BB at*;omega);have P:=Cu 1 k (by unfold C8 BB at*;omega);have K6:=Cu j h (by unfold C8;omega);by_cases Z:2<=a;{refine⟨lt,V,yP (yO ⟨Z,?_⟩)⟩;by_contra! T;by_cases O:a+1<=j;{by_cases N:k<=a+1;{have:=Cu 0 (a+1) (by unfold C8 BB;omega);omega};{have:=Cu 1 (a+1) (by unfold C8 BB;omega);omega}};{have:=Cu (a+1) h (by unfold C8;omega);omega}};{unfold C8 BB at*;omega}
def Cy{h j}(Y:2<=j)(X:j<h)(k:vK)(Z:BB h j k):Ba (2*h-1):=Fr (by omega) (FW Y X k Z)
lemma HH{h j:vK}(Z:j<h):2<=h+1-j:=by omega
lemma HG{h j:vK}(Z:2<=j)(Y:j<h):h+1-j<h:=by omega
def DW{h j}(X:2<=j)(Y:j<h)(k:vK)(Z:2<=k/\(k<=h+1-j\/k=h)):Ba (2*h-1):=Dp (h+1) (by omega) (Cy (HH Y) (HG X Y) k Z)
section
variable{h j k}(lo:2<=j)(hi:j<h)
include lo hi
lemma Pz(Z:2<=k/\(k<=j\/k=h)):Df (Cy lo hi k Z):=RK _ _
lemma I7(Z:2<=k/\(k<=j\/k=h)):(0,h)∈(Cy lo hi k Z).AA:=yO (O6 (by omega) _)
lemma H6(Z:2<=k/\(k<=h+1-j\/k=h)):Df (DW lo hi k Z):=Pn (by omega) _ _ (Pz _ _ _)
end
lemma TL{h:vK}(Z:2<=h):Dm (2*h-1) (h+1) (1,h+1)=(0,h):=by simp[Dm,Ag,DA]
def Di{M}(T U:Ba M)(e:AQ):=e∈T.AA/\e∉U.AA
def IE{h}(T U:Ba (2*h-1)):=∃e,Di T U e/\∀g,Di T U g->g=e\/g=Ce h e
def Hl{h}(T U:Ba (2*h-1)):=IE T U/\IE U T
lemma Xg{h}(S:0<h){T U:Ba (2*h-1)}(Y:IE T U){e f}(X:Di T U e)(V:Di T U f):f=e\/f=Ce h e:=by obtain⟨w,R,Z⟩:=Y;rcases Z e X with rfl|rfl<;>rcases Z f V with rfl|rfl;{exact yO rfl};{exact yP rfl};{exact yP (OE S (T.AG _ R.1)).symm};{exact yO rfl}
lemma Zl{h}(Y:0<h)(T U:Ba h)(f:AQ):Di (Fr Y T) (Fr Y U) f↔∃e,Di T U e/\(f=e\/f=Dd h e):=by constructor;{rintro⟨Z,X⟩;rcases Z with e|⟨x,V,rfl⟩;{exact⟨_,⟨e,λ mem=>X (yO mem)⟩,yO rfl⟩};{exact⟨_,⟨V,λ mem=>X (yP ⟨_,mem,rfl⟩)⟩,yP rfl⟩}};{rintro⟨⟨a,b⟩,⟨Z,X⟩,rfl|rfl⟩;{exact⟨yO Z,λ z=>X ((NV Y U (T.AG _ Z).2).mp z)⟩};{refine⟨yP ⟨_,Z,rfl⟩,?_⟩;intro mem;have z:=RK Y U _ mem;rw[N7 (T.AG _ Z).1 (T.AG _ Z).2]at z;exact X ((NV Y U (T.AG _ Z).2).mp z)}}
lemma R1{h j k l a b}(Z:2<=j)(Y:j<h)(X:BB h j k)(V:BB h j l):Di (FW Z Y k X) (FW Z Y l V) (a,b)↔BB h j b/\((a=0/\k<=b/\b<l)\/(a=1/\b<=k/\l<b)):=by change(C8 h j k a b/\¬C8 h j l a b)↔_;unfold C8 BB at*;omega
lemma T4{h j k l}(Z:2<=j)(Y:j<h)(X:BB h j k)(V:BB h j l)(f:AQ):Di (Cy Z Y k X) (Cy Z Y l V) f↔∃a b,(BB h j b/\((a=0/\k<=b/\b<l)\/(a=1/\b<=k/\l<b)))/\(f=(a,b)\/f=Dd h (a,b)):=by unfold Cy;rw[Zl];constructor;{rintro⟨⟨a,b⟩,U,T⟩;exact⟨a,b,(R1 Z Y X V).mp U,T⟩};{rintro⟨a,b,U,T⟩;exact⟨(a,b),(R1 Z Y X V).mpr U,T⟩}
section
variable{h j k l:vK}(lo:2<=j)(hi:j<h)(Z:BB h j k)(Y:BB h j l)
include lo hi Z Y
lemma KH(ne:k≠l):Di (Cy lo hi k Z) (Cy lo hi l Y) (if k<l then 0 else 1,k):=by apply(T4 lo hi Z Y _).mpr;refine⟨_,k,⟨Z,?_⟩,yO rfl⟩;split<;>omega
lemma Se(ne:k≠l)(EB:∀b,BB h j b->¬(k<b/\b<l)/\¬(l<b/\b<k)):IE (Cy lo hi k Z) (Cy lo hi l Y):=by let p:=if k<l then 0 else 1;refine⟨(p,k),KH lo hi Z Y ne,?_⟩;intro f C2;obtain⟨a,b,⟨T,P⟩,X⟩:=(T4 lo hi Z Y _).mp C2;have:=EB b T;(have V:a=p:=by unfold p;split<;>lia);(have U:b=k:=by lia);(have S:p<k:=by have:=Z.1;unfold p;split<;>lia);(have R:k<=h:=by rcases Z.2 with Q|Q<;>lia);simpa only[V,U,Ce,show Ag (BD h) (p,k)=Dd h (p,k)from Jt S R]using X
end
section
variable{h j k l}(lo:2<=j)(hi:j<h)(Z:BB h j k)(Y:BB h j l)
include lo hi Z Y
lemma QY(V:k<l):(∀m,BB h j m->¬(k< m/\m<l))->Hl (Cy lo hi k Z) (Cy lo hi l Y):=by intro EB;exact⟨Se lo hi Z Y V.ne (λ b X=>⟨EB b X,by omega⟩),Se lo hi Y Z V.ne' (λ b X=>⟨by omega,EB b X⟩)⟩
end
lemma H9{h j k}(Y:2<=j)(X:j<h)(V:BB h (h+1-j) k):(1,h+1)∈(DW Y X k V).AA:=by have Z:=GH (k:=h+1) (by lia:h+1<=2*h-1) (show AR (2*h-1) (1,h+1)from⟨by change 1<h+1;lia,by change h+1<=2*h-1;lia⟩);rw[TL (by lia)]at Z;exact⟨_,I7 _ _ _,Z⟩
lemma Px{h}(Z:2<=h):A8 (2*h-1) CQ (0,h) (1,h+1):=(EK (by lia:0<h) (by lia:1<h+1)).mpr (by lia)
def Bj(h j t:vK):=if t+2<=j then t+2 else h
lemma G9{h j}(Z:2<=j)(Y:j<h)(t:wL j):BB h j (Bj h j t):=by unfold BB Bj;split<;>omega
lemma YP{h j k}(Y:2<=j)(X:j<h)(Z:BB h j k):∃t:wL j,Bj h j t=k:=by rcases Z with⟨_,CG|Dj⟩;{exact⟨⟨k-2,by lia⟩,by simp only[Bj];split<;>lia⟩};{exact⟨⟨j-1,by lia⟩,by simp only[Bj];split<;>lia⟩}
lemma Mv{M k}(Z:k<=M)(T:Ba M){e:AQ}(v:AR M e):Dm M k e∈(Dp k Z T).AA↔e∈T.AA:=by constructor;{rintro⟨g,Y,X⟩;have z:=x5 (Dm M k) X;rw[GH Z (T.AG _ Y),GH Z v]at z;rwa[<-z]};{exact λ h=>⟨_,h,rfl⟩}
lemma Qs{h k}(S:0<h)(Y:k<=2*h-1){T U:Ba (2*h-1)}(V:IE T U):IE (Dp k Y T) (Dp k Y U):=by obtain⟨e,X,Z⟩:=V;refine⟨Dm _ k e,⟨⟨_,X.1,rfl⟩,λ BS=>X.2 ((Mv Y U (T.AG _ X.1)).mp BS)⟩,?_⟩;rintro _⟨⟨f,R,rfl⟩,Q⟩;rcases Z f ⟨R,λ BS=>Q ⟨_,BS,rfl⟩⟩with rfl|rfl;{exact yO rfl};{exact yP (Mz S Y (T.AG _ X.1))}
lemma Vn{h j k l}(Y:2<=j)(Z:j<h)(X:BB h (h+1-j) k)(V:BB h (h+1-j) l)(U:k<l)(EB:∀m,BB h (h+1-j) m->¬(k< m/\m<l)):Hl (DW Y Z k X) (DW Y Z l V):=by obtain⟨f,g⟩:=QY (HH Z) (HG Y Z) X V U EB;exact⟨Qs (by omega) _ f,Qs (by omega) _ g⟩
lemma E6{M a b}(Y:a<b)(X:b<=M):BA M CQ (a,b)↔b=a+1\/a=0/\b=M:=by rw[E9 _ Y X];constructor;{rintro⟨s,l,r,g⟩;by_cases h:b=a+1;{exact yO h};have Z:=g (a+1) (by lia) (by lia);have T:¬0<a:=λ V=>Z (l V);have S:¬b<M:=λ U=>Z (r U);lia};{rintro(rfl|⟨rfl,rfl⟩);{exact⟨zH,by simp,by simp,by lia⟩};{exact⟨zS,by simp,by simp,by simp⟩}}
section
variable{h j k a b}(lo:2<=j)(hi:j<h)
include lo hi
lemma Fm(Z:BB h j k):(a,b)∈(FW lo hi k Z).AA↔a<b/\b<=h/\((a=0/\b=1)\/(2<=a/\(b=a+1\/(b=h/\j<=a)))\/(BB h j b/\((a=0/\k<=b)\/(a=1/\b<=k)))):=jR
lemma OM(Z:BB h j k)(Y:b<=h):(a,b)∈(Cy lo hi k Z).AA↔(a,b)∈(FW lo hi k Z).AA:=NV _ _ Y
lemma Ld(Y:BB h (h+1-j) k)(U:1<=a)(X:a<b)(T:b<=h):(a,b)∈(DW lo hi k Y).AA↔(h+1-b,h+1-a)∈(FW (HH hi) (HG lo hi) k Y).AA:=by have v:AR (2*h-1) (a,b):=⟨X,by change b<=2*h-1;omega⟩;(have V:Dm (2*h-1) (h+1) (a,b)=(h+1-b,h+1-a):=by simp[Dm,Ag,DA,show a<=h+1 by omega,show b<=h+1 by omega,fH (yB X.le _),fD (yB X.le _)]);have Z:=Mv (by omega:h+1<=2*h-1) (Cy (HH hi) (HG lo hi) k Y) (G5 (by omega:h+1<=2*h-1) v);rw[GH (by omega) v,V]at Z;exact Z.trans (OM _ _ _ (by omega))
end
lemma RY{h j}(V:2<=j)(U:j<h){e}(X:e∈(Cy V U h ⟨by omega,yP rfl⟩).AA):e=(0,h)\/e∈(DW V U h ⟨by omega,yP rfl⟩).AA:=by let R:=DW V U h ⟨by omega,yP rfl⟩;(have Z{a b}(e:(a,b)∈(FW V U h ⟨by omega,yP rfl⟩).AA):(a,b)=(0,h)\/(a,b)∈R.AA:=by rw[Fm]at e;by_cases S:a=0;{subst a;rcases(show b=h\/b=1 by unfold BB at e;omega)with rfl|rfl;{exact yO rfl};{apply yP;apply R.BX _ ⟨by decide,by change 1<=2*h-1;omega⟩;rintro⟨c,k⟩X;rw[EK (by decide:0<1) (R.AG _ X).1];omega}};{apply yP;rw[show R=DW V U h _ from rfl,Ld _ _ _ (by omega) e.1 e.2.1,Fm];unfold BB at*;omega});rcases X with X|⟨⟨a,b⟩,X,rfl⟩;{rcases e with⟨a,b⟩;exact Z X};{rcases Z X with T|member;{cases T;exact yO (by simp[Dd])};{have v:=(FW V U h ⟨by omega,yP rfl⟩).AG _ X;have Y:=H6 V U ⟨by omega,yP rfl⟩ _ member;exact yP ((Jt v.1 v.2)▸Y)}}
lemma Vq{h j}(Y:2<=j)(Z:j<h):Hl (Cy Y Z h ⟨by lia,yP rfl⟩) (DW Y Z h ⟨by lia,yP rfl⟩):=by let L:=Cy Y Z h ⟨by lia,yP rfl⟩;let R:=DW Y Z h ⟨by lia,yP rfl⟩;have U:(0,h)∈L.AA:=I7 _ _ _;have T:(1,h+1)∈R.AA:=H9 _ _ _;have BS:=Px (h:=h) (by lia);constructor;{refine⟨(0,h),⟨U,λ z=>R.Aj _ z _ T BS⟩,?_⟩;exact λ e⟨mem,V⟩=>yO ((RY Y Z mem).resolve_right V)};{refine⟨(1,h+1),⟨T,λ z=>L.Aj _ U _ z BS⟩,?_⟩;rintro e⟨⟨g,mem,rfl⟩,V⟩;rcases RY (HH Z) (HG Y Z) mem with rfl|other;{exact yO (by simp[Dm,Ag,DA,show 0<=h+1 by lia])};{exfalso;apply V;unfold DW at other;simp only[show h+1-(h+1-j)=j by lia]at other;obtain⟨c,X,rfl⟩:=other;simpa only[GH (by lia:h+1<=2*h-1) (L.AG _ X)]using X}}
lemma VR{h}(P:2<=h)(T:Ba h)(U:Ba (2*h-1))(S:Df U):B3 (Fr (by lia) T) U↔∀a b,(a,b)∈T.AA->(a,b)∈U.AA->b=a+1:=by constructor;{intro R a b Z V;have v:=T.AG _ Z;have Y:=v.2;change b<=h at Y;have Q:=R _ (yO Z) V;have e:=(E6 v.1 (by lia)).mp Q;lia};{rintro X _(Z|⟨⟨a,b⟩,Z,rfl⟩)V;{rename_i e;obtain⟨a,b⟩:=e;have v:=T.AG _ Z;have Y:=v.2;change b<=h at Y;exact(E6 v.1 (by lia)).mpr (yO (X _ _ Z V))};{have v:=T.AG _ Z;have z:=S _ V;rw[N7 v.1 v.2]at z;have AY:=X a b Z z;have Y:=v.2;change b<=h at Y;have val:=Rc v.1 v.2;apply(E6 val.1 val.2).mpr;dsimp[Dd];split<;>dsimp<;>lia}}
set_option maxHeartbeats 800000 in
lemma V4{h j k l}(Z:2<=j)(Y:j<h)(V:BB h j k)(X:BB h (h+1-j) l):B3 (Cy Z Y k V) (DW Z Y l X)↔(k=2\/j=2)/\(l=2\/h+1-j=2)/\(k≠h\/l≠h):=by change B3 (Fr _ (FW Z Y k V)) _↔_;rw[VR (by omega) _ _ (H6 Z Y X)];(have R:2<=h+1-j:=by omega);(have Q:h+1-j<h:=by omega);have H:=V.1;have G:=X.1;constructor;{intro T;have Ee{a b}(S:1<=a)(O:a<b)(N:b<=h)(x:(a,b)∈(FW Z Y k V).AA)(y:(h+1-b,h+1-a)∈(FW R Q l X).AA):=T _ _ x ((Ld Z Y X S O N).mpr y);refine⟨?_,?_,?_⟩<;>by_contra! M;{have z:=Ee (a:=1) (b:=3) (by omega) (by omega) (by omega);apply(show 3≠1+1 by decide);apply z<;>rw[Fm]<;>unfold BB<;>omega};{have z:=Ee (a:=h-2) (b:=h) (by omega) (by omega) (by omega);apply(show h≠h-2+1 by omega);apply z<;>rw[Fm]<;>unfold BB<;>omega};{have z:=Ee (a:=1) (b:=h) (by omega) (by omega) (by omega);apply(show h≠1+1 by omega);apply z<;>rw[Fm]<;>unfold BB<;>omega}};{rintro⟨left,right,U⟩a b L P;have BF:=(Fm Z Y V).mp L;by_cases F:a=0;{have K:=(DW Z Y l X).Aj _ P _ (H9 Z Y X);rw[EK BF.1 (by omega:1<h+1)]at K;omega};{have J:=(Fm R Q X).mp ((Ld Z Y X (by omega) BF.1 BF.2.1).mp P);unfold BB at*;omega}}
def CM{h j}(Y:2<=j)(Z:j<h)(t:vK)(X:t<=h):Ba (2*h-1):=if z:t<j then Cy Y Z _ (G9 Y Z ⟨t,z⟩)else DW Y Z _ (G9 (HH Z) (HG Y Z) ⟨h-t,by omega⟩)
lemma Kt{h j a b}(Z:j<h)(Y:a<b)(X:b<j):Bj h j a<Bj h j b:=by unfold Bj;split_ifs<;>omega
lemma VS{h j t}(Y:2<=j)(Z:j<h)(X:t+1<=h):Hl (CM Y Z t (by lia)) (CM Y Z (t+1) X):=by unfold CM;split<;>split;{apply QY _ _ _ _ (Kt Z (by lia:t<t+1) (by lia));unfold BB Bj;split_ifs<;>lia};{(have a:Bj h j t=h:=by unfold Bj;split<;>lia);(have b:Bj h (h+1-j) (h-(t+1))=h:=by unfold Bj;split<;>lia);convert Vq Y Z using 1<;>congr 2};{lia};{rw[show∀(T U:Ba (2*h-1)),Hl T U↔Hl U T from λ _ _=>xX];apply Vn _ _ _ _ (Kt (j:=h+1-j) (by lia) (by lia:h-(t+1)<h-t) (by lia));unfold BB Bj;split_ifs<;>lia}
lemma Po{M}{T U:Ba M}{e:AQ}(Y:e∈T.AA)(X:e∈U.AA)(Z:¬BA M CQ e):¬B3 T U:=λ V=>Z (V _ Y X)
lemma QI{h j t s}(X:2<=j)(V:j<h)(T:t< s)(U:s<=h):B3 (CM X V t (by omega)) (CM X V s U)↔(t=0/\s=h)\/(j=2/\t=1/\s=h)\/(j=h-1/\t=0/\s=h-1):=by(have Z:¬BA (2*h-1) CQ (0,h):=by rw[E6 (by omega) (by omega)];omega);(have Y:¬BA (2*h-1) CQ (1,h+1):=by rw[E6 (by omega) (by omega)];omega);unfold CM;split<;>split;{rw[tK (Po (I7 _ _ _) (I7 _ _ _) Z)];omega};{rw[V4];dsimp[Bj];split_ifs<;>omega};{omega};{rw[tK (Po (H9 _ _ _) (H9 _ _ _) Y)];omega}
end AL
namespace AL
namespace Cx
structure HE(N:vK)where
 AB:vK->vK
 AW:AF
 AO:∀x,x<N->AB x<N
 inj:∀x y,x<N->y<N->AB x=AB y->x=y
 Dv:∀r,r<N->∃x,x<N/\AB x=r
 Eo:∀{a b x y},a<N->b<N->x<N->y<N->(Aw a b x y↔A8 (N-1) AW (AB a,AB b) (AB x,AB y))
def HE.Bo{N}(P:HE N)(r:vK):=if hr:r<N then zV (P.Dv r hr)else 0
lemma HE.FU{N}(P:HE N){r}(Z:r<N):P.Bo r<N/\P.AB (P.Bo r)=r:=by grind[HE.Bo]
lemma HE.Le{N}(P:HE N){t}(Z:t<N):P.Bo (P.AB t)=t:=P.inj _ _ (P.FU (P.AO t Z)).1 Z (P.FU (P.AO t Z)).2
end Cx
structure B2(h:vK)extends Cx.HE (2*h)where
 F0:∀x,x<h->AB (x+h)=2*h-1-AB x
lemma B2.JB1{h}(P:B2 h){a b x y}(X:a<2*h)(V:b<2*h)(Z:x<2*h)(Y:y<2*h)(T:P.AB a<P.AB x)(S:P.AB a<P.AB y)(R:P.AB b<P.AB x)(U:P.AB b<P.AB y):¬Aw a b x y:=by rw[P.Eo X V Z Y];have:=P.AO x Z;have:=P.AO y Y;unfold A8 Aw Aq;dsimp only;split_ifs<;>omega
lemma Hq{h}(N:3<=h)(P:B2 h)(Bt:P.AB 0<P.AB 1)(first:P.AB 1<h):(∀x,2<=x->x<=h+1->P.AB 1<P.AB x)/\(1<P.AB 1->P.AB (2*h-1)<P.AB 1):=by have Z:=P.F0 0 (by omega);have Y:=P.F0 1 (by omega);simp only[yJ]at Z;rw[xS 1 h]at Y;have HN{x t}(X:1<x)(T:x<t)(U:t<2*h)(S:P.AB x<P.AB 1)(R:P.AB 0<P.AB t)(V:P.AB x<P.AB t):wJ:=P.JB1 (a:=0) (b:=x) (x:=1) (y:=t) (by omega) (by omega) (by omega) U Bt R S V (yO ⟨by omega,X,T⟩);constructor;{intro x M L;have Q:P.AB x≠P.AB 1:=λ e=>(show x≠1 by omega) (P.inj _ _ (by omega) (by omega) e);by_contra O;exact HN (x:=x) (t:=h) (by omega) (by by_contra k;rcases(show x=h\/x=h+1 by omega)with rfl|rfl<;>omega) (by omega) (by omega) (by omega) (by omega)};{intro p;let v:=if P.AB 0=0 then 1 else 0;(have CG:v<P.AB 1/\v≠P.AB 0:=by dsimp[v];split<;>omega);obtain⟨t,U,K⟩:=P.Dv v (by omega);by_contra O;(have BK:1<t:=by by_contra k;rcases(show t=0\/t=1 by omega)with rfl|rfl<;>omega);exact HN (x:=t) (t:=2*h-1) BK (by by_contra k;(obtain rfl:t=2*h-1:=by omega);omega) (by omega:2*h-1<2*h) (by omega) (by omega) (by omega)}
def Do(h j t:vK):AQ:=if t+1<j then(Bj h j t,Bj h j (t+1))else if t<j then(h,h+1)else(2*h+1-Bj h (h+1-j) (h-t),2*h+1-Bj h (h+1-j) (h-(t+1)))
lemma Rx{h j t}(Z:2<=j)(Y:j<h)(X:t<h):2<=(Do h j t).1/\(Do h j t).1<(Do h j t).2/\(Do h j t).2<2*h:=by dsimp[Do,Bj];split_ifs<;>dsimp<;>omega
lemma Xl{h j t}(Z:2<=j)(Y:j<h)(X:t<j):(Do h j t).2<=h+1:=by dsimp[Do,Bj];split_ifs<;>dsimp<;>omega
lemma Zv{h j}(Z:2<=j)(Y:j<h):(Do h j (h-1)).2=2*h-1:=by dsimp[Do,Bj];split_ifs<;>dsimp<;>omega
lemma SA{h j a b}(V:2<=j)(U:j<h)(P:B2 h)(S:P.AB 0<P.AB 1)(R:P.AB 1<h)(T:(a=0/\b=h)\/(j=2/\a=1/\b=h)\/(j=h-1/\a=0/\b=h-1))(AB:P.AB 1=1\/b<h){z}(M:z<b):P.AB 1<P.AB (Do h j z).1/\P.AB 1<P.AB (Do h j z).2:=by have X:=Rx V U (by lia:z<h);rcases AB with Q|short;{(have Z(x)(L:2<=x)(O:x<2*h):P.AB 1<P.AB x:=by have Y{k}(K:k<=1):P.AB x≠P.AB k:=λ N=>(show x≠k by lia) (P.inj _ _ O (by lia) N);have:=Y (show 0<=1 by decide);have:=Y tW;lia);exact⟨Z _ X.1 (by lia),Z _ (by lia) X.2.2⟩};{have BK:=(Hq (by lia) P S R).1;have Dj:=Xl V U (by lia:z<j);exact⟨BK _ X.1 (by lia),BK _ (by lia) Dj⟩}
lemma RO{M k}(Z:k<=M){T U:Ba M}{e}(C2:Di T U e):Di (Dp k Z T) (Dp k Z U) (Dm M k e):=⟨⟨_,C2.1,rfl⟩,λ g=>C2.2 ((Mv Z U (T.AG _ C2.1)).mp g)⟩
lemma N4{h}(Y:0<h){T U:Ba (2*h-1)}(X:Df T)(V:Df U){e}(C2:Di T U e):Di T U (Ce h e):=by refine⟨X _ C2.1,?_⟩;intro Z;have Bf:=V _ Z;change Ce h (Ce h e)∈U.AA at Bf;rw[OE Y (T.AG _ C2.1)]at Bf;exact C2.2 Bf
lemma P_{h k a:vK}(BK:2<=k)(B_:k<=h)(Z:a<=1):Ce h (Dm (2*h-1) (h+1) (a,k))=(1-a,2*h+1-k):=by change Ag _ (Ak _ _)=_;rw[GK];dsimp[DA,BD,Ak];split_ifs<;>ext<;>dsimp<;>omega
lemma Kv{h j z}(V:2<=j)(X:j<h)(D:z<h):let H:=Do h j z;let T:=CM V X z (by omega);let U:=CM V X (z+1) (by omega);Di T U (0,H.1)/\Di U T (1,H.2):=by dsimp only;by_cases Y:z+1<j;{(have G:z<j:=by omega);let k:=Bj h j z;let l:=Bj h j (z+1);have S:BB h j k:=G9 V X ⟨z,G⟩;have R:BB h j l:=G9 V X ⟨z+1,Y⟩;have L:k<l:=Kt X (by omega) Y;simp only[CM,Do,tA G,tA Y,tI Y];exact⟨by simpa[L]using KH V X S R L.ne,by simpa[L.not_gt]using KH V X R S L.ne'⟩};by_cases Z:z<j;{simp only[CM,Do,tA Z,x9 Y,tI Z,tH Y];have Av:=Px (h:=h) (by omega);exact⟨⟨I7 _ _ _,λ mem=>(DW V X _ _).Aj _ mem _ (H9 _ _ _) Av⟩,⟨H9 _ _ _,λ mem=>(Cy V X _ _).Aj _ (I7 _ _ _) _ mem Av⟩⟩};{let r:=h+1-j;(have K:2<=r:=by dsimp[r];omega);(have O:r<h:=by dsimp[r];omega);let k:=Bj h r (h-z);let l:=Bj h r (h-(z+1));have S:BB h r k:=G9 K O ⟨h-z,by dsimp[r];omega⟩;have R:BB h r l:=G9 K O ⟨h-(z+1),by dsimp[r];omega⟩;have J:l<k:=Kt O (by omega) (by dsimp[r];omega);have A6:=KH K O S R J.ne';have Az:=KH K O R S J.ne;simp only[tH J.not_gt,tI J]at A6 Az;have N:Di (DW V X k S) (DW V X l R) _:=RO (by omega) A6;have M:Di (DW V X l R) (DW V X k S) _:=RO (by omega) Az;have Q:=N4 (by omega) (H6 _ _ S) (H6 _ _ R) N;have P:=N4 (by omega) (H6 _ _ R) (H6 _ _ S) M;(have F:k<=h:=by rcases S.2 with q|q<;>omega);(have E:l<=h:=by rcases R.2 with q|q<;>omega);rw[P_ S.1 F (by decide:1<=1)]at Q;rw[P_ R.1 E (by decide:0<=1)]at P;simp only[CM,Do,x9 Z,x9 Y,tH Z,tH Y];exact⟨Q,P⟩}
def ED(h x:vK):Prop:=x≠0/\x≠1/\x≠h/\x≠h+1
def I9{h}(T:Ba (2*h-1)):Prop:=∀a b,(a,b)∈T.AA->ED h a->ED h b->BA (2*h-1) CQ (a,b)
lemma XF{h}(V:3<=h)(T:Ba (2*h-1))(Z:Df T)(Y:I9 T):(0,h)∈T.AA\/(1,h+1)∈T.AA:=by obtain⟨x,⟨U,d⟩,_⟩:=Qy (by lia) T Z;by_cases S:x=0;{subst x;exact yO (by simpa using d)};by_cases R:x=1;{subst x;exact yP (by simpa[vM]using d)};have X:=Y _ _ d (by unfold ED;lia) (by unfold ED;lia);rw[E6 (by lia) (by lia)]at X;lia
lemma Kn{M a b}:AR M (Ak a b)↔a≠b/\a<=M/\b<=M:=by dsimp[AR,Ak];omega
section
variable{h:vK}(Z:0<h)(P:B2 h)
include Z
lemma Hd{e:AQ}(v:AR (2*h-1) e):AR (2*h-1) (Ag P.AB e):=by apply I2 P.AB P.Bo v;{intro x Z;have:=P.AO x (by lia);lia};{exact λ _ Z=>P.Le (by lia)}
lemma Kc{e:AQ}(v:AR (2*h-1) e):AR (2*h-1) (Ag P.Bo e):=by apply I2 P.Bo P.AB v;{intro x Z;have:=(P.FU (by lia:x<2*h)).1;lia};{exact λ x Z=>(P.FU (by lia:x<2*h)).2}
lemma QN{e}(v:AR (2*h-1) e):Ag P.Bo (Ag P.AB e)=e:=by exact HB _ _ v (λ _ Z=>P.Le (by omega))
lemma Kh{e}(v:AR (2*h-1) e):Ag P.AB (Ag P.Bo e)=e:=by exact HB _ _ v (λ x Z=>(P.FU (by omega:x<2*h)).2)
lemma Jd{e f}(Z:AR (2*h-1) e)(Y:AR (2*h-1) f):A8 (2*h-1) CQ e f↔A8 (2*h-1) P.AW (Ag P.AB e) (Ag P.AB f):=by obtain⟨a,b⟩:=e;obtain⟨x,y⟩:=f;obtain⟨X,V⟩:=Z;obtain⟨U,T⟩:=Y;change a<b at X;change b<=2*h-1 at V;change x<y at U;change y<=2*h-1 at T;exact(P.Eo (a:=a) (b:=b) (x:=x) (y:=y) (by lia) (by lia) (by lia) (by lia)).trans Hb.symm
def Fw(T:AJ (2*h-1) P.AW):Ba (2*h-1)where
 AA:={e|AR (2*h-1) e/\Ag P.AB e∈T.AA}
 AG _ he:=he.1
 Aj _ he _ hf:=λ Y=>T.Aj _ he.2 _ hf.2 ((Jd Z P he.1 hf.1).mp Y)
 BX:=by intro e v U;refine⟨v,T.BX _ (Hd Z P v) ?_⟩;intro f hf Av;have X:=T.AG _ hf;have uv:=Kc Z P X;have V:=Kh Z P X;apply U _ ⟨uv,by rwa[V]⟩;apply(Jd Z P v uv).mpr;rwa[V]
def Ed(T:Ba (2*h-1)):AJ (2*h-1) P.AW:=T.M8 (Ag P.AB) (Hd Z P) (λ v=>⟨_,Kc Z P v,Kh Z P v⟩) (λ Y X=>(Jd Z P Y X).symm)
lemma O7(T:Ba (2*h-1)):Fw Z P (Ed Z P T)=T:=by symm;apply AJ.CW;exact λ e Y=>⟨T.AG _ Y,e,Y,rfl⟩
lemma JBB(T:AJ (2*h-1) P.AW):Ed Z P (Fw Z P T)=T:=by apply AJ.CW;rintro _⟨f,Y,rfl⟩;exact Y.2
lemma Go{e}(v:AR (2*h-1) e):BA (2*h-1) CQ e↔BA (2*h-1) P.AW (Ag P.AB e):=by constructor;{intro g;refine⟨Hd Z P v,?_⟩;intro f Y X;have V:=Kc Z P Y;apply g.2 _ V;apply(Jd Z P v V).mpr;rwa[Kh Z P Y]};{intro g;exact⟨v,λ f Y U=>g.2 _ (Hd Z P Y) ((Jd Z P v Y).mp U)⟩}
end
def I3{M u}(T:AJ M u):=∀e∈T.AA,Ag (λ x=>M-x) e∈T.AA
lemma B2.AZ{h}(P:B2 h){x}(X:x<2*h):P.AB (BD h x)=2*h-1-P.AB x:=by by_cases CG:x<h;{simpa[BD,CG]using P.F0 x CG};{have Y:=P.F0 (x-h) (by lia);rw[show x-h+h=x by lia]at Y;have Z:=P.AO (x-h) (by lia);simp only[BD,tH CG];lia}
lemma RT{h}(Y:0<h)(P:B2 h)(T:AJ (2*h-1) P.AW)(symm:I3 T):Df (Fw Y P T):=by rintro⟨a,b⟩⟨v,X⟩;have V:=v.1;have U:=v.2;change a<b at V;change b<=2*h-1 at U;(have S:a<2*h:=by omega);(have R:b<2*h:=by omega);(have Z:AR (2*h-1) (Ce h (a,b)):=by apply Kn.mpr;dsimp[BD];split_ifs<;>omega);refine⟨Z,?_⟩;have Az:=symm _ X;change Ag _ (Ak _ _)∈_ at Az⊢;rw[GK]at Az⊢;change Ak (P.AB (BD h a)) (P.AB (BD h b))∈T.AA;rw[P.AZ S,P.AZ R];exact Az
section
open AN
namespace Cx
def FV(N:vK)(u:AF)(i:wL N):=Aq (N-1) u i
lemma UR{N u}:jK (FV N u):=by intro i j Z;have:=i.2;have:=j.2;apply wM;unfold FV Aq at Z;split_ifs at Z<;>omega
section
variable{N}(u:AF)
include u
def Gj:wL N≃o{z//z∈Finset.univ.image (FV N u)}:=(Finset.univ.image (FV N u)).orderIsoOfFin (by simp[w6 _ UR])
def U8:wL N≃{z//z∈Finset.univ.image (FV N u)}:=wC (λ i=>⟨FV N u i,kQ.mpr ⟨i,k0 _,rfl⟩⟩) ⟨λ _ _ e=>UR (x5 xM e),by intro z;obtain⟨i,_,Z⟩:=kQ.mp z.2;exact⟨i,xL Z⟩⟩
def Lz:wL N≃wL N:=(Gj u).toEquiv.trans (U8 u).symm
lemma Z6(a b:wL N):a<b↔FV N u (Lz u a)<FV N u (Lz u b):=by have Z(x:wL N):FV N u (Lz u x)=(Gj u x).1:=x5 xM ((U8 u).apply_symm_apply (Gj u x));rw[Z,Z];exact(Gj u).lt_iff_lt.symm
end
end Cx
structure C_(M:vK)(u:AF)where
 AB:vK->vK
 Bo:vK->vK
 AO:∀x,x<=M->AB x<=M
 IR:∀x,x<=M->Bo x<=M
 right:∀x,x<=M->AB (Bo x)=x
 left:∀x,x<=M->Bo (AB x)=x
 GA:∀x y,x<=M->y<=M->(AB x<AB y↔Aq M u x<Aq M u y)
def E4(M:vK)(u:AF):C_ M u:=by let p:=@Cx.Lz (M+1) u;let f(q:z8 (wL (M+1)))(x:vK):=if h:x<=M then(q ⟨x,by omega⟩).1 else 0;(have Y(q)(x:vK)(Z:x<=M):f q x<=M:=by simp only[f,tA Z];exact qW (q _).2);(have Au(q)(x:vK)(Z:x<=M):f q.symm (f q x)=x:=by dsimp only[f];rw[tA Z,tA (qW (q _).2)];simp);refine⟨f p.symm,f p,Y p.symm,Y p,Au p,Au p.symm,?_⟩;intro x y Z X;let a:wL (M+1):=⟨x,by omega⟩;let b:wL (M+1):=⟨y,by omega⟩;have h:=Cx.Z6 u (p.symm a) (p.symm b);change p.symm a<p.symm b↔Cx.FV _ u (p (p.symm a))<Cx.FV _ u (p (p.symm b))at h;simpa[f,Z,X,Cx.FV,a,b]using h
structure AX(h:vK)(u:AF):Prop where
 B1:u 0=zH
 last:u (2*h-1)=zH
 AZ:∀x,0<x->x<2*h-1->u (2*h-1-x)=!(u x)
def FX(h:vK)(u:AF)(i:vK):=Aq (h-1) u ((E4 (h-1) u).Bo i)
lemma TC{h u i j}(Z:i<j)(Y:j<h):FX h u i<FX h u j:=by let P:=E4 (h-1) u;exact(P.GA _ _ (P.IR i (by lia)) (P.IR j (by lia))).mp (by rwa[P.right i (by lia),P.right j (by lia)])
lemma MO{h u i}(Z:AX h u)(X:i<h):let x:=FX h u i;x<2*h-1/\u x=zH/\(x=0\/u (2*h-1-x)=zS):=by let t:=(E4 (h-1) u).Bo i;have V:t<=h-1:=(E4 _ _).IR i (by omega);change let x:=Aq (h-1) u t;x<2*h-1/\u x=zH/\(x=0\/u (2*h-1-x)=zS);by_cases Y:t=0;{simp[Y,Aq,Z.B1];omega};have z:=Z.AZ t (by omega) (by omega);cases et:u t<;>simp only[Aq,et,zI,tJ,tG];{simp[et,z];omega};{rw[show 2*(h-1)+1=2*h-1 by omega];simp[z,et,show 2*h-1-(2*h-1-t)=t by omega];omega}
def Ek(h:vK)(u:AF)(i:vK):=if i<h then FX h u i else 2*h-1-FX h u (i-h)
lemma Zh{h u}(Z:AX h u){i}(Y:i<2*h):Ek h u i<2*h:=by unfold Ek;split;{have:=(MO Z (by assumption)).1;omega};{omega}
lemma JAX{h u r}(X:r<2*h):∃i,i<2*h/\Ek h u i=r:=by let P:=E4 (h-1) u;let x:=min r (2*h-1-r);(have Z:x<=h-1:=by dsimp[x];lia);let i:=P.AB x;(have Y:i<h:=by have:=P.AO x Z;dsimp only[i];lia);have e:FX h u i=Aq (h-1) u x:=x5 _ (P.left x Z);(have z:FX h u i=r\/2*h-1-FX h u i=r:=by rw[e];unfold Aq;dsimp only[x];split<;>lia);rcases z with eq|eq;{exact⟨i,by lia,by simpa[Ek,Y]⟩};{exact⟨i+h,by lia,by simpa[Ek,show¬i+h<h by lia]⟩}
section
variable{h u}(Z:AX h u)
include Z
lemma PR{i j}(Y:i<j)(X:j<2*h):Aq (2*h-1) u (Ek h u i)<Aq (2*h-1) u (Ek h u j):=by(have v(k)(U:k<2*h):Aq (2*h-1) u (Ek h u k)=if k<h then FX h u k else if FX h u (k-h)=0 then 2*h-1 else 2*h+FX h u (k-h):=by unfold Ek;split;{simp[Aq,(MO Z (by assumption)).2.1]};{obtain⟨T,_,V⟩:=MO Z (by omega:k-h<h);by_cases z:FX h u (k-h)=0;{simp[z,Aq,Z.last]};{simp[z,Aq,V.resolve_left z];omega}});rw[v i (by omega),v j X];by_cases a:i<h<;>by_cases b:j<h<;>simp only[a,b,tJ,tG];{exact TC Y b};{have:=(MO Z a).1;split<;>omega};{omega};{have:=TC (u:=u) (by omega:i-h<j-h) (by omega:j-h<h);split_ifs<;>omega}
lemma NJ:StrictMonoOn (λ i=>Aq (2*h-1) u (Ek h u i)) (Set.Iio (2*h)):=λ _ _ _ Y X=>PR Z X Y
def D3:B2 h where
 AB:=Ek h u
 AW:=u
 AO _:=Zh Z
 inj _ _ ah bh eq:=(NJ Z).injOn ah bh (x5 _ eq)
 Dv _:=JAX
 Eo:=by intro a b x y X V U T;let f z:=Aq (2*h-1) u (Ek h u z);have Y{i j}(S:i<2*h)(R:j<2*h):f i<f j↔i<j:=(NJ Z).lt_iff_lt S R;change Aw a b x y↔Aw (f a) (f b) (f x) (f y);simp only[Aw,Y X V,Y X U,Y X T,Y V X,Y V U,Y V T,Y U X,Y U V,Y U T,Y T X,Y T V,Y T U]
 F0 i hi:=by simp[Ek,hi,show¬i+h<h by omega]
end
section
variable{h}(P:B2 h)
include P
def UN(f:vK->vK)(DM:∀i,i<2*h->f i<2*h)(inj:∀i j,i<2*h->j<2*h->f i=f j->i=j)(Dv:∀i,i<2*h->∃j,j<2*h/\f j=i)(Z:∀a b x y,a<2*h->b<2*h->x<2*h->y<2*h->(Aw a b x y↔Aw (f a) (f b) (f x) (f y)))(Y:∀i,i<h->f (i+h)=BD h (f i)):B2 h where
 AB i:=P.AB (f i)
 AW:=P.AW
 AO i hi:=P.AO _ (DM i hi)
 inj i j hi hj eq:=inj i j hi hj (P.inj _ _ (DM i hi) (DM j hj) eq)
 Dv r hr:=by obtain⟨i,hi,eq⟩:=P.Dv r hr;obtain⟨j,hj,X⟩:=Dv i hi;exact⟨j,hj,X▸eq⟩
 Eo{a b x y}ha hb hx hy:=(Z a b x y ha hb hx hy).trans (P.Eo (DM _ ha) (DM _ hb) (DM _ hx) (DM _ hy))
 F0 i hi:=(x5 P.AB (Y _ hi)).trans (P.AZ (DM i (by omega)))
def B2.JX(s:vK)(X:s<=2*h):B2 h:=UN P (DN.A5 (2*h) s) (by intro i Z;unfold DN.A5;split<;>omega) (by intro i j Z R Y;unfold DN.A5 at Y;split_ifs at Y<;>omega) (by intro i Z;refine⟨DN.A5 (2*h) (2*h-s) i,?_,?_⟩<;>unfold DN.A5<;>split_ifs<;>omega) (by intro a b x y V U T S;exact(DN.O9 X V U T S).symm.trans (Hb (u:=λ _=>zH))) (by intro i Z;unfold DN.A5 BD;split_ifs<;>omega)
def B2.Tx:B2 h:=UN P (λ i=>2*h-1-i) (by intro i X;omega) (by intro i j X S R;omega) (by intro i X;exact⟨2*h-1-i,by omega,by omega⟩) (by(have Z{a b x y:vK}(V:a<2*h)(U:b<2*h)(Y:x<2*h)(T:y<2*h)(p:Aw a b x y):Aw (2*h-1-a) (2*h-1-b) (2*h-1-x) (2*h-1-y):=by unfold Aw at*;rcases p with g|g|g|g|g|g|g|g<;>omega);intro a b x y V U Y T;refine⟨Z V U Y T,λ p=>?_⟩;(have Au(x)(Y:x<2*h):2*h-1-(2*h-1-x)=x:=by omega);simpa only[Au _ V,Au _ U,Au _ Y,Au _ T]using Z (by omega) (by omega) (by omega) (by omega) p) (by intro i X;unfold BD;split<;>omega)
end
def Gd(N t:vK):=if t=0 then N-1 else t-1
section
variable{h}(P:B2 h){t:vK}(Z:t<2*h)
include P Z
def Lo:B2 h:=P.JX (Gd (2*h) t) (by unfold Gd;split<;>omega)
lemma Qt:(Lo P Z).AB 0=P.AB (Gd (2*h) t):=by change P.AB (DN.A5 _ _ 0)=_;congr 1;unfold DN.A5 Gd;split_ifs<;>omega
lemma Kx:(Lo P Z).AB 1=P.AB t:=by change P.AB (DN.A5 _ _ 1)=_;congr 1;unfold DN.A5 Gd;split_ifs<;>omega
end
lemma Pk {h u}(X:AX h u){p:vK}(Q:0<p)(E:p<h):
  ∃P:B2 h,P.AW=u∧P.AB 1=p∧P.AB 0<P.AB 1:=by
 let B:=D3 X
 obtain ⟨i,T,U⟩:=B.Dv p (by omega)
 have Z {a b}(O:a<b)(N:b<2*h):
   Aq (2*h-1) u (B.AB a)<Aq (2*h-1) u (B.AB b):=PR X O N
 have B1:B.AB 0=0:=by
  obtain ⟨j,M,L⟩:=B.Dv 0 (by omega)
  by_contra ne
  have K:0<j:=by grind
  have le:=Z K M
  simp [L,Aq,X.B1] at le
 have Bf {a}(J:a < i)(dec:u p=zH):B.AB a<p:=by
  have w:=Z J T
  have H:=B.AO a (by omega)
  simp only [U,Aq,dec,zI,tG,tJ] at w
  split at w<;>omega
 have V {a}(G:i<a)(S:a<2*h)(dec:u p=zS):B.AB a<p:=by
  have w:=Z G S
  have H:=B.AO a S
  simp only [U,Aq,dec,zI,tG,tJ] at w
  split at w<;>omega
 cases dec:u p with
 |false=>
  refine ⟨Lo B T,rfl,(Kx _ _).trans U,?_⟩
  rw [Qt,Kx,U]
  apply Bf (dec:=dec)
  have:i≠0:=by grind
  simp [Gd,this];omega
 |true=>
  let t:=2*h-1-i
  have F:t<2*h:=by dsimp [t];omega
  have Y:B.Tx.AB t=p:=by
   change B.AB (2*h-1-t)=p
   rwa [show 2*h-1-t=i by dsimp [t];omega]
  refine ⟨Lo B.Tx F,rfl,(Kx _ _).trans Y,?_⟩
  rw [Qt,Kx,Y]
  change B.AB (2*h-1-Gd (2*h) t)<p
  by_cases R:t=0
  ·simpa [Gd,R,B1] using Q
  ·apply V (dec:=dec)<;>simp only [Gd,tH R]<;>dsimp [t] at*<;>omega
end
lemma O8{h}(U:3<=h)(P:B2 h){x}(Y:x<2*h)(a:ED h x):GZ (2*h-1) (P.AB 0) (P.AB 1) (P.AB x):=by have X:=P.F0 0 (by lia);have V:=P.F0 1 (by lia);simp only[yJ]at X;rw[vM 1 h]at V;rw[GZ,<-X,<-V];exact⟨λ Z=>a.1 (P.inj _ _ Y (by lia) Z),λ Z=>a.2.1 (P.inj _ _ Y (by lia) Z),λ Z=>a.2.2.1 (P.inj _ _ Y (by lia) Z),λ Z=>a.2.2.2 (P.inj _ _ Y (by lia) Z)⟩
lemma W3{h}(X:3<=h)(P:B2 h)(T:AJ (2*h-1) P.AW)(Z:∀e∈T.AA,GZ (2*h-1) (P.AB 0) (P.AB 1) e.1->GZ (2*h-1) (P.AB 0) (P.AB 1) e.2->BA (2*h-1) P.AW e):I9 (Fw (by lia) P T):=by rintro a b⟨v,Y⟩f g;have V:=v.1;have U:=v.2;change a<b at V;change b<=2*h-1 at U;have S:=O8 X P (by lia) f;have R:=O8 X P (by lia) g;apply(Go (by lia) P v).mpr;apply Z _ Y;{change GZ _ _ _ (min (P.AB a) (P.AB b));rcases tX (P.AB a) (P.AB b)with le|ge;{rwa[fG le]};{rwa[fH ge]}};{change GZ _ _ _ (max (P.AB a) (P.AB b));rcases tX (P.AB a) (P.AB b)with le|ge;{rwa[fE le]};{rwa[fD ge]}}
lemma Tc{h}(X:0<h)(P:B2 h){e}(v:AR (2*h-1) e):Ag P.AB (Ce h e)=Ag (λ x=>2*h-1-x) (Ag P.AB e):=by obtain⟨a,b⟩:=e;obtain⟨Z,Y⟩:=v;change a<b at Z;change b<=2*h-1 at Y;change Ag _ (Ak _ _)=Ag _ (Ak _ _);rw[GK,GK,P.AZ (by omega:a<2*h),P.AZ (by omega:b<2*h)]
lemma NX{h}(Z:0<h)(P:B2 h)(T:Ba (2*h-1))(X:Df T):I3 (Ed Z P T):=by rintro _⟨e,Y,rfl⟩;exact⟨_,X _ Y,Tc Z P (T.AG _ Y)⟩
end AL
namespace AN
open AL
lemma J9{M u}(T:AJ M u):BW T↔I3 T:=by constructor;{rintro Z⟨a,b⟩e;have v:=T.AG _ e;change a<b/\b<=M at v;have Y:Ag (λ x=>M-x) (a,b)=(M-b,M-a):=y2 (fH (by dsimp;lia)) (fD (by dsimp;lia));exact Y▸Z a b e};{intro Z a b e;have v:=T.AG _ e;change a<b/\b<=M at v;have Y:Ag (λ x=>M-x) (a,b)=(M-b,M-a):=y2 (fH (by dsimp;lia)) (fD (by dsimp;lia));exact Y▸Z (a,b) e}
end AN
namespace AL
def JU{M u}(T U:AJ M u)(e:AQ):=e∈T.AA/\e∉U.AA
end AL
namespace AN
section
open AL Cz
def A0(M:vK)(e:AQ):AQ:=(M-e.2,M-e.1)
lemma CP{M}{e:AQ}(Z:AR M e):A0 M (A0 M e)=e:=by obtain⟨a,b⟩:=e;obtain⟨Y,X⟩:=Z;change a<b at Y;change b<=M at X;apply y2<;>dsimp[A0]<;>omega
lemma Em{M}{e:AQ}(Z:AR M e):AR M (A0 M e):=by obtain⟨a,b⟩:=e;obtain⟨Y,X⟩:=Z;change a<b at Y;change b<=M at X;constructor<;>dsimp[A0]<;>omega
lemma Ge{M u}{T:AJ M u}(Z:BW T){e:AQ}(h:AR M e):A0 M e∈T.AA↔e∈T.AA:=by constructor;{intro Y;have Au:=Z _ _ Y;change A0 M (A0 M e)∈T.AA at Au;rwa[CP h]at Au};{exact Z _ _}
lemma P7{M u}(Z:A1 M u){d e:AQ}(Y:AR M d)(X:AR M e)(V:A0 M d=d)(U:A0 M e=e)(ne:d≠e):A8 M u d e:=by(have Av{a c:vK}(ac:a<c)(T:c<M-c):A8 M u (a,M-a) (c,M-c):=by let q:AV M:=⟨a,c,M-c,M-a,ac,T,by lia,by lia⟩;apply(Ja u q).2.2.mpr;change u c≠u (M-c);rw[Z c (by lia) (by lia)];cases u c<;>decide);obtain⟨a,b⟩:=d;obtain⟨c,z⟩:=e;have S:M-a=b:=x5 y6 V;have R:M-c=z:=x5 y6 U;subst b;subst z;rcases t7 a c with ac|rfl|ac;{exact Av ac X.1};{exact(ne rfl).elim};{exact Dk (Av ac Y.1)}
lemma Jr{M u}{T:AJ M u}(Z:A1 M u){e f:AQ}(Y:e∈T.AA)(X:f∈T.AA)(V:A0 M e=e)(U:A0 M f=f):e=f:=by_contra λ ne=>T.Aj _ Y _ X (P7 Z (T.AG _ Y) (T.AG _ X) V U ne)
lemma SM{M u}{q:AV M}{S T:AJ M u}{o g}(h:EU S T o g)(Z:F9 u q o g):Bz q S T:=by rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨yO ⟨h.Ei,h.Eu⟩,h.By⟩};{exact⟨yP ⟨h.Ei,h.Eu⟩,λ e a b=>h.By e b a⟩}
lemma X8{M u}(Z:A1 M u){q:AV M}{a b}(p:F9 u q a b):F9 u q.AZ (A0 M a) (A0 M b):=by have V:=q.ai;have U:=q.ij;have T:=q.jc;have S:=q.AO;have Y:=Z q.i (by omega) (by omega);have X:=Z q.j (by omega) (by omega);rcases p with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>cases ei:u q.i<;>cases ej:u q.j<;>simp[F9,A0,AV.AZ,AV.r,AV.s,Y,X,ei,ej]
lemma Re{M u}{S W T:AJ M u}{o g x y:AQ}(b:EU S W o g)(c:EU W T x y)(Z:o≠y)(Y:g≠x):(∀e,(e∈S.AA/\e∉T.AA)↔e=o\/e=x)/\(∀e,(e∈T.AA/\e∉S.AA)↔e=g\/e=y):=by have h:=G3.mp b;have k:=G3.mp c;constructor<;>intro e<;>grind only
lemma RC{M u}{S T:AJ M u}(X:BW S)(V:BW T)(Z:A1 M u){a b}(h:∀e,(e∈S.AA/\e∉T.AA)↔e=a\/e=b):A0 M a=b:=by(have perm{e}(z:e=a\/e=b):A0 M e=a\/A0 M e=b:=by obtain⟨s,t⟩:=(h _).mpr z;have v:=S.AG _ s;exact(h _).mp ⟨(Ge X v).mpr s,(Ge V v).not.mpr t⟩);have U:=((h _).mpr (yO rfl)).1;have Y:=((h _).mpr (yP rfl)).1;rcases perm (yO rfl)with f|x;{rcases perm (yP rfl)with t|g;{exact(x5 (A0 M) t.symm).trans (CP (S.AG _ Y))};{exact f.trans (Jr Z U Y f g)}};{exact x}
lemma Un{M u}(Z:A1 M u){S W T:AJ M u}(U:BW S)(R:BW T)(X:S.AA∩T.AA⊆W.AA)(Q:W.AA⊆S.AA∪T.AA){q r:AV M}(first:Bz q S W)(Y:Bz r W T):Bz q.AZ W T:=by obtain⟨a,b,f,V⟩:=Gx first;obtain⟨c,d,g,_⟩:=Gx Y;have P:a≠d:=λ e=>f.Gl (X ⟨f.Ei,e▸g.Eu⟩);have O:b≠c:=λ e=>(Q f.Eu).elim f.HX (e▸g.Gl);obtain⟨o,n⟩:=Re f g P O;apply SM g;simpa only[RC U R Z o,RC R U Z n]using X8 Z V
end
open AL Cz
def Dx{M u}(S T:AJ M u):Prop:=BW S/\BW T/\(Ck S T\/∃(q:AV M)(W:AJ M u),Bz q S W/\Bz q.AZ W T/\Ck S W/\Ck W T)
lemma Jl{M u}{S T:AJ M u}(AY:Dx S T):As S T:=by rcases AY.2.2 with Y|⟨q,W,_,_,first,Z⟩;{exact .single Y};{exact(ReflTransGen.single first).tail Z}
namespace CX
lemma Qc{n:vK}{u:AF}(Z:A1 (2*n+1) u)(g:Ad n):BW ((C7 g).Al u):=λ _ _ Y=>Pe Z (H8 n g) Y
lemma Sd{M u}{A B:AJ M u}(a:BW A)(b:BW B)(e:Ck A B):Dx A B:=⟨a,b,yO e⟩
lemma VP{n:vK}(g:Ad n)(i:wL n){u:AF}(U:A1 (2*n+1) u)(O:(Ap n).length (g*simple i)=(Ap n).length g+1):(C7 g).Al u=(C7 (g*simple i)).Al u\/Dx ((C7 g).Al u) ((C7 (g*simple i)).Al u):=by obtain⟨T,first,V,S,R⟩:=PQ g i u O;have s:=Qc U g;have t:=Qc U (g*simple i);rcases first with Y|f;{rw[Y];exact V.imp_right (Sd (by simpa only[Y]using s) t)};rcases V with Y|e;{rw[<-Y];exact yP (Sd s (by simpa only[Y]using t) f)};obtain⟨q,Z,Q⟩:=f;obtain⟨r,X,P⟩:=e;have AZ:=Un U s t S R Z X;exact yP ⟨s,t,yP ⟨q,T,Z,AZ,⟨q,Z,Q⟩,⟨r,X,P⟩⟩⟩
lemma Qz{n:vK}(g h:Ad n){u:AF}(Z:A1 (2*n+1) u)(V:FO (Ap n) g h):y8 Dx ((C7 g).Al u) ((C7 h).Al u):=by by_cases U:g=h;{subst h;exact .refl};obtain⟨i,X,_,tail⟩:=QH (Ap n) V U;have By:=Qz _ h Z tail;rcases VP g i Z X with Y|AY;{exact Y▸By};{exact(ReflTransGen.single AY).trans By}termination_by(Ap n).length h-(Ap n).length g decreasing_by unfold FO at tail;omega
end CX
lemma NP{n u}(Y:A1 (2*n+1) u)(T:CX.FL (n:=n) u){g:Ad n}(h:CX.Et Y T=Cg n g)(a b:Ae n)(V:a<b):Bf g b a↔CF T.1 (b.1+1) (a.1+1):=by(have BV(i:Ae n):0< i.1+1/\i.1+1<2*n+1:=by have:=i.2;omega);have Z(i:Ae n):=(CX.FS Y T (BV i)).symm;simp only[h,Fd]at Z;have X:=GG T.1 (BV b) (BV a);rw[Z,Z,yG]at X;exact X.trans ⟨λ s=>s.resolve_right (by have:=yF V;omega),yO⟩
end AN
namespace AL
open AN
def Fn(a b:vK)(s:zC)(x:vK):Prop:=if s then min a b<=x/\x<=max a b else x<=min a b\/max a b<=x
lemma WU(a b x:vK)(s:zC):Fn a b s x↔Fn b a s x:=by simp[Fn,fF,fC]
lemma V6{h a b x:vK}(V:a<2*h)(U:b<2*h)(T:x<2*h)(s:zC):Fn (BD h a) (BD h b) (if(a<h↔b<h)then s else !s) (BD h x)↔Fn a b s x:=by by_cases Z:a<h<;>by_cases Y:b<h<;>by_cases X:x<h<;>cases s<;>simp[BD,Fn,Z,Y,X]<;>omega
lemma OW{h u}(Y:AX h u){a b x:vK}(V:a<2*h)(U:b<2*h)(X:x<2*h)(s:zC):let B:=D3 Y;A_ (2*h-1) u (B.AB a,B.AB b) s (B.AB x)↔Fn a b s x:=by let f j:=Aq (2*h-1) u (Ek h u j);have Z{i j}(T:i<2*h)(S:j<2*h):f i<=f j↔i<=j:=(NJ Y).le_iff_le T S;change Fn (f a) (f b) s (f x)↔Fn a b s x;have i:=Z V X;have j:=Z U X;have k:=Z X V;have l:=Z X U;cases s<;>simp only[Fn,tJ,tG,reduceCtorEq]<;>omega
def Ft{h u}(Z:AX h u)(e:AQ)(s:zC):=let B:=D3 Z;if(B.Bo e.1<h↔B.Bo e.2<h)then s else !s
lemma Lu{h u}(T:0<h)(Y:AX h u){e:AQ}(X:AR (2*h-1) e){x:vK}(U:x<2*h)(s:zC):A_ (2*h-1) u (A0 (2*h-1) e) (Ft Y e s) (2*h-1-x)↔A_ (2*h-1) u e s x:=by let B:=D3 Y;have S:=X.1.le.trans X.2;have Q:=X.2;have⟨ha,ea⟩:=B.FU (by omega:e.1<2*h);have⟨hb,eb⟩:=B.FU (by omega:e.2<2*h);have⟨hz,ez⟩:=B.FU U;(have Z{i}(P:i<2*h):BD h i<2*h:=by unfold BD;split<;>omega);let a:=B.Bo e.1;let b:=B.Bo e.2;let z:=B.Bo x;have V:=V6 ha hb hz s;let t:=Ft Y e s;have L:=OW Y (Z hb) (Z ha) (Z hz) t;have R:=OW Y ha hb hz s;change A_ _ u (B.AB (BD h b),B.AB (BD h a)) t (B.AB (BD h z))↔_ at L;change A_ _ u (B.AB a,B.AB b) s (B.AB z)↔_ at R;rw[B.AZ hb,B.AZ ha,B.AZ hz,eb,ea,ez]at L;rw[ea,eb,ez]at R;exact L.trans ((WU _ _ _ _).trans (V.trans R.symm))
lemma B2.NR{h}(B:B2 h){x}(X:x<2*h):B.Bo (2*h-1-x)=BD h (B.Bo x):=by obtain⟨Y,V⟩:=B.FU X;(have Z:BD h (B.Bo x)<2*h:=by unfold BD;split<;>omega);rw[<-V,B.Le Y,<-B.AZ Y,B.Le Z]
namespace CH
def CN(h:vK)(i:wL h):AQ:=(i.1,2*h-1-i.1)
lemma LF{h}{d:AQ}(Z:AR (2*h-1) d)(Y:A0 (2*h-1) d=d):∃! i:wL h,CN h i=d:=by obtain⟨a,b⟩:=d;have X:=Z.1;change a<b at X;have e:2*h-1-a=b:=x5 y6 Y;let i:wL h:=⟨a,by omega⟩;exact⟨i,y2 rfl e,λ j V=>wM (x5 y3 V)⟩
lemma Rk{h u}(Z:AX h u)(i:wL h)(b:zC):Ft Z (CN h i) b=!b:=by let P:=D3 Z;have Y:=i.2;have X:=(P.FU (by lia:i.1<2*h)).1;change(if P.Bo i.1<h↔P.Bo (2*h-1-i.1)<h then b else !b)=!b;rw[P.NR (by lia)];apply tH;unfold BD;split<;>lia
end CH
end AL
namespace AT
section
open AL
instance{M u e f}:z3 (A8 M u e f):=by unfold A8 Aw;infer_instance
def CD(M:vK)(u:AF):wX AQ:=(HF M).toFinset.filter (λ e=>(HF M).all λ f=>!(decide (A8 M u e f)))
lemma Fu{M u}(e:AQ):e∈CD M u↔BA M u e:=by simp[CD,BA,Hn]
def Dp(M:vK)(e:AQ):AQ:=(M-e.2,M-e.1)
def DQ (M:vK) (Z:zC) (e:AQ):wX AQ:=
 if Z then {e,Dp M e} else {e}
def IY(M:vK)(u:AF)(Z:zC)(E:wX AQ):Prop:=(∀e∈E,e∈HF M)/\(∀e∈E,∀f∈E,¬A8 M u e f)/\(∀e∈HF M,e∈E\/∃f∈E,A8 M u e f)/\(∀e∈E,DQ M Z e⊆E)
instance{M u c E}:z3 (IY M u c E):=by unfold IY;infer_instance
def U4{M u c E}(h:IY M u c E):AJ M u where
 AA:=E
 AG e he:=(Hn e).mp (h.1 _ he)
 Aj:=h.2.1
 BX e ve CA:=(h.2.2.1 _ ((Hn e).mpr ve)).resolve_right λ⟨f,Z,Y⟩=>CA _ Z Y
def JA0{M u}(c:zC)(T:AJ M u):Prop:=c=zS->∀e∈T.AA,Dp M e∈T.AA
lemma Wf{M u}:jK (@AK M u):=by intro a b h;(have Z:a.AA=b.AA:=by ext e;simp only[<-Ao,h]);cases a;cases b;congr
end
open AL
section
variable{M}(u:AF)(q:AV M)
include u q
def A6:AQ:=if u q.i then(q.i,q.s u)else(q.a,q.r u)
def Az:AQ:=if u q.i then(q.a,q.r u)else(q.i,q.s u)
lemma LG:A8 M u (A6 u q) (Az u q):=J8 q u
end
def Nf(u:AF)(i:vK):ℤ:=if u i then-(i:ℤ)else i
lemma TH{M u}(q:AV M):Nf u (A6 u q).1<Nf u (Az u q).1:=by have Z:=q.ai;cases fi:u q.i<;>cases fa:u q.a<;>simp[Nf,A6,Az,fi,fa]<;>omega
def Bg{M u}(Z:zC)(q:AV M)(T U:AJ M u):Prop:=(∀e,(e∈T.AA/\e∉U.AA)↔e∈DQ M Z (A6 u q))/\(∀e,(e∈U.AA/\e∉T.AA)↔e∈DQ M Z (Az u q))
lemma Hh{M u}(q:AV M)(T U:AJ M u):ER u q T.AA U.AA↔Bg zH q T U:=by have Z:=LG u q;simp only[Bg,DQ,zI,tG,kX,<-AN.G3];change(A6 u q∈T.AA/\Az u q∈U.AA/\_)↔_;refine⟨λ⟨a,b,f⟩=>⟨a,λ m=>U.Aj _ m _ b Z,λ m=>T.Aj _ a _ m Z,b,f⟩,λ h=>⟨h.Ei,h.Eu,h.By⟩⟩
lemma Ju{M u}(T U:AJ M u):Ck T U↔∃q:AV M,Bg zH q T U:=by rw[H7];exact tD λ q=>Hh q T U
def TZ{M}(u:AF)(c:zC)(q:AV M)(E F:wX AQ):Prop:=E\F=DQ M c (A6 u q)/\F\E=DQ M c (Az u q)
lemma M_{M u}(c:zC)(q:AV M)(T U:AJ M u):Bg c q T U↔TZ u c q (AK T) (AK U):=by simp only[Bg,TZ,kJ,kW,Ao]
def Oo(M:vK):jU (AV M):=(vJ (M+1)).flatMap λ a=>(vJ (M+1)).flatMap λ i=>(vJ (M+1)).flatMap λ j=>(vJ (M+1)).filterMap λ c=>if h:a< i/\i<j/\j<c/\c<=M then some ⟨a,i,j,c,h.1,h.2.1,h.2.2.1,h.2.2.2⟩else none
@[simp]theorem YU{M}(q:AV M):q∈Oo M:=by obtain⟨a,i,j,c,Z,Y,X,V⟩:=q;simp only[Oo,vD,vF,vC];refine⟨a,by omega,i,by omega,j,by omega,c,by omega,?_⟩;simp[Z,Y,X,V]
def Bc{M}(c:zC)(q:AV M):wX vK:={q.i,if c then M-q.j else M+1+q.j}
end AT
namespace AN
section
open AL AT
lemma LZ{M:vK}{u:AF}{x y}(Y:x<=M)(X:y<=M)(Z:Aq M u x=Aq M u y):x=y:=by unfold Aq at Z;split_ifs at Z<;>omega
lemma Q7{a b c x y:vK}(h:Aw a c x y)(l:¬Aw a b x y)(r:¬Aw b c x y):b=x\/b=y:=by grind[Aw]
def Gy{M u}(T:AJ M u)(o g:AQ):=∀x,(x=o.1\/x=o.2)->∀y,(y=g.1\/y=g.2)->Ak x y∈T.AA
lemma Qj{M u}(T:AJ M u){o g:AQ}(P:AR M o)(X:AR M g)(EZ:Gy T o g):o∈T.AA\/g∈T.AA:=by by_cases mem:o∈T.AA;{exact yO mem};right;by_contra O;(obtain⟨e,V,Av⟩:∃e∈T.AA,A8 M u o e:=by by_contra! none;exact mem (T.BX _ P none));have Z:=T.AG _ V;have N:Ak e.1 e.2=e:=y2 (fG Z.1.le) (fE Z.1.le);(have BS(y:vK)(U:y=g.1\/y=g.2):y=e.1\/y=e.2:=by(have CA(x:vK)(L:x=o.1\/x=o.2):¬A8 M u (x,y) e:=by intro c;exact T.Aj _ (EZ x L y U) _ V (N▸Hb.mpr c));have S:y<=M:=U.elim (λ h=>h▸X.1.le.trans X.2) (λ h=>h▸X.2);have h:=Q7 Av (CA _ (yO rfl)) (λ h=>CA _ (yP rfl) (Fe h));exact h.imp (LZ S (Z.1.le.trans Z.2)) (LZ S Z.2));have R:=BS _ (yO rfl);have Q:=BS _ (yP rfl);have Y:g=e:=y2 (by have:=X.1;have:=Z.1;omega) (by have:=X.1;have:=Z.1;omega);exact O (Y▸V)
lemma F2{M u}(Z:A1 M u)(q:AV M):A6 u q.AZ=A0 M (A6 u q)/\Az u q.AZ=A0 M (Az u q):=by have V:=q.ai;have U:=q.ij;have T:=q.jc;have S:=q.AO;have Y:=Z q.i (by lia) (by lia);have X:=Z q.j (by lia) (by lia);cases ei:u q.i<;>cases ej:u q.j<;>simp[A6,Az,A0,AV.AZ,AV.r,AV.s,Y,X,ei,ej]
lemma Ie{M u}{S T:AJ M u}{q:AV M}(f:Bz q S T)(V:Ck S T):EU S T (A6 u q) (Az u q):=by obtain⟨r,h⟩:=(Ju _ _).mp V;simp only[Bg,DQ,zI,tG,kX,<-G3]at h;obtain⟨o,g,Y,Z⟩:=Gx f;have U:=Im h Y.Ei Y.Gl;have R:=Iw h Y.HX Y.Eu;have lt:=TH (u:=u) r;rw[<-U,<-R]at lt;have X:=TH (u:=u) q;rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>cases uq:u q.i<;>simp[A6,Az,uq]at X⊢<;>first|exact Y|exact(lt_asymm lt X).elim
lemma Cj{M}{e d:AQ}:e∈DQ M zS d↔e=d\/e=A0 M d:=by simp[DQ,A0,AT.Dp]
lemma JD{M u}{S T:AJ M u}{q:AV M}(f:Bz q S T){o g}(U:F9 u q o g):Gy S o g:=by(have Z(x y)(X:x=q.a\/x=q.r u)(V:y=q.i\/y=q.s u):Ak x y∈S.AA:=by have b:=q.FK u;have Q:=q.ai;have P:=q.ij;have O:=q.jc;have N:=q.AO;(have R:q.r u≠q.s u:=by unfold AV.r AV.s;split_ifs<;>omega);(have Y:AR M (Ak x y):=by rw[Kn];rcases X with rfl|rfl<;>rcases V with rfl|rfl<;>omega);apply(f.KC Y X V ?_).1;rcases tX x y with h|h;{exact yO (y2 (fG h) (fE h))};{exact yP (y2 (fH h) (fD h))});rcases U with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact λ x X y V=>Z x y X V};{intro y V x X;simpa[Ak,fF,fC]using Z x y X V}
lemma Ks{M}(u:AF)(q:AV M):F9 u q (A6 u q) (Az u q):=by cases e:u q.i<;>simp[F9,A6,Az,e]
lemma YV{M u}{T:AJ M u}(symm:BW T){o g}(Z:AR M o)(Y:AR M g)(s:Gy T (A0 M o) (A0 M g)):Gy T o g:=by intro x X y V;have BS{e:AQ}{z}(h:z=e.1\/z=e.2):M-z=(A0 M e).1\/M-z=(A0 M e).2:=h.symm.imp (x5 _) (x5 _);have h:=s _ (BS X) _ (BS V);have Au:=(Ge symm (T.AG _ h)).mpr h;have R:x<=M:=X.elim (λ e=>e▸Z.1.le.trans Z.2) (λ e=>e▸Z.2);have U:y<=M:=V.elim (λ e=>e▸Y.1.le.trans Y.2) (λ e=>e▸Y.2);(have S:A0 M (Ak (M-x) (M-y))=Ak x y:=by apply y2<;>dsimp[A0,Ak]<;>omega);exact S▸Au
lemma NB{M u}(Z:A1 M u){S T:AJ M u}(AY:Dx S T):∃q:AV M,(Gy S (A6 u q) (Az u q)/\Gy T (A6 u q) (Az u q))/\Bg zS q S T:=by obtain⟨Q,P,K|⟨q,W,Y,X,V,U⟩⟩:=AY;{obtain⟨q,f,O⟩:=K;have N:=Ie f ⟨q,f,O⟩;(have R{A B:AJ M u}(J:BW A)(H:BW B){x}(d:∀e,(e∈A.AA/\e∉B.AA)↔e=x)(e):(e∈A.AA/\e∉B.AA)↔e∈AT.DQ M zS x:=by obtain⟨a,b⟩:=(d x).mpr rfl;have v:=A.AG _ a;rw[d,Cj,(d _).mp ⟨(Ge J v).mpr a,(Ge H v).not.mpr b⟩,or_self]);exact⟨q,⟨JD f (Ks _ _),JD f.symm (Ks _ _)⟩,R Q P (G3.mp N).1,R P Q (G3.mp N).2⟩};{have a:=Ie Y V;have b:=Ie X U;rw[(F2 Z q).1,(F2 Z q).2]at b;have L:Az u q≠A0 M (A6 u q):=λ e=>a.HX (e▸(Ge Q (S.AG _ a.Ei)).mpr a.Ei);have G:A6 u q≠A0 M (Az u q):=λ e=>L (((x5 (A0 M) e).trans (CP (W.AG _ a.Eu))).symm);obtain⟨o,g⟩:=Re a b G L;have m:=JD X.symm (Ks _ _);rw[(F2 Z q).1,(F2 Z q).2]at m;exact⟨q,⟨JD Y (Ks _ _),YV P (S.AG _ a.Ei) (W.AG _ a.Eu) m⟩,λ e=>(o e).trans Cj.symm,λ e=>(g e).trans Cj.symm⟩}
lemma Wu{M u}{S T V:AJ M u}(U:A1 M u)(AY:Dx S T)(Y:BW V)(Z:S.AA∩T.AA⊆V.AA):V=S\/V=T:=by obtain⟨q,⟨a,b⟩,P⟩:=NB U AY;let o:=A6 u q;let g:=Az u q;have H:o∈S.AA/\o∉T.AA:=(P.1 o).mpr (Cj.mpr (yO rfl));have G:g∈T.AA/\g∉S.AA:=(P.2 g).mpr (Cj.mpr (yO rfl));have O:=S.AG _ H.1;have N:=T.AG _ G.1;have X:Gy V o g:=λ x L y K=>Z ⟨a _ L _ K,b _ L _ K⟩;rcases Qj V O N X with J|hg;{left;symm;apply AJ.CW;intro e R;by_cases Q:e∈T.AA;{exact Z ⟨R,Q⟩};{rcases Cj.mp ((P.1 e).mp ⟨R,Q⟩)with rfl|rfl;{exact J};{exact(Ge Y O).mpr J}}};{right;symm;apply AJ.CW;intro e Q;by_cases R:e∈S.AA;{exact Z ⟨R,Q⟩};{rcases Cj.mp ((P.2 e).mp ⟨Q,R⟩)with rfl|rfl;{exact hg};{exact(Ge Y N).mpr hg}}}
end
open AL AT
lemma Ic{h u}(Z:AX h u)(Y:0<h)(S:AJ (2*h-1) u)(X:BW S):∃d∈S.AA,A0 (2*h-1) d=d:=by let P:=D3 Z;let C:=Fw Y P S;have U:=RT Y P S ((J9 S).mp X);obtain⟨x,⟨T,R⟩,_⟩:=Qy Y C U;let d:=Ag P.AB (x,x+h);have mem:d∈S.AA:=R.2;refine⟨d,mem,?_⟩;have Q:=P.F0 x T;have V:=P.AO x (by omega);change A0 _ (Ak (P.AB x) (P.AB (x+h)))=Ak (P.AB x) (P.AB (x+h));rw[Q];apply y2<;>dsimp[Ak,A0]<;>omega
lemma Nu{h u}(T:0<h)(Y:AX h u){d e}(X:AR (2*h-1) d)(V:AR (2*h-1) e)(U:A0 (2*h-1) d=d)(b:zC):@Bx (2*h-1) u d (!b) (A0 (2*h-1) e)↔@Bx (2*h-1) u d b e:=by obtain⟨i,S,_⟩:=CH.LF X U;have C3:Ft Y d b=!b:=S▸CH.Rk Y i b;have Z(a)(R:a<2*h):=Lu T Y X R b;simp only[U,C3]at Z;have Q:=V.1;have P:=V.2;change(A_ _ u d (!b) (2*h-1-e.2)/\A_ _ u d (!b) (2*h-1-e.1))↔_;exact(xY (Z _ (by omega)) (Z _ (by omega))).trans xX
lemma JAV{h u}(U:0<h)(Y:AX h u){S T:AJ (2*h-1) u}(R:BW T){q}(X:Bg zS q S T)(Z:A0 (2*h-1) (A6 u q)=A6 u q):A0 (2*h-1) (Az u q)=Az u q:=by obtain⟨d,dt,Q⟩:=Ic Y U T R;have V:=(X.1 _).mpr (Cj.mpr (yO rfl));have P:d∉S.AA:=λ e=>V.2 ((Jr Y.AZ e V.1 Q Z)▸dt);have O:=Cj.mp ((X.2 _).mp ⟨dt,P⟩);have v:=T.AG _ (((X.2 _).mpr (Cj.mpr (yO rfl))).1);grind only[CP]
lemma Zq{M u}{S T:AJ M u}{d}(V:d∈S.AA)(dt:d∈T.AA)(b:zC):∃W:AJ M u,d∈W.AA/\(∀e,@Bx M u d b e->(e∈W.AA↔e∈T.AA))/\(∀e,@Bx M u d (!b) e->(e∈W.AA↔e∈S.AA)):=by let D:=S.AG _ V;(have Z(X Y:AJ M u)(U:d∈X.AA)(R:d∈Y.AA):∃W:AJ M u,d∈W.AA/\(∀e,@Bx M u d zS e->(e∈W.AA↔e∈X.AA))/\(∀e,@Bx M u d zH e->(e∈W.AA↔e∈Y.AA)):=by let A:=BP d zS X U;let B:=BP d zH Y R;let E:=MK (u:=u) d D;let W:=E.symm (A,B);have Q:=E.apply_symm_apply (A,B);exact⟨W.1,W.2,λ _ h=>Lc (dt:=W.2) (du:=U) (x5 y3 Q) h,λ _ h=>Lc (dt:=W.2) (du:=R) (x5 y6 Q) h⟩);cases b;{obtain⟨w,P,s,t⟩:=Z S T V dt;exact⟨w,P,t,s⟩};{exact Z T S dt V}
lemma KI{M u}{S T:AJ M u}{q:AV M}(Z:EU S T (A6 u q) (Az u q)):Bz q S T/\Ck S T:=by(have Y:F9 u q (A6 u q) (Az u q):=by cases h:u q.i<;>simp[F9,A6,Az,h]);exact⟨SM Z Y,(H7 _ _).mpr ⟨q,Z.Ei,Z.Eu,Z.By⟩⟩
def JAH{M u}(q:AV M)(S T:AJ M u):Prop:=(Bz q S T/\Ck S T)\/∃W,Bz q S W/\Bz q.AZ W T/\Ck S W/\Ck W T
section
variable{h u}(Y:0<h)(Z:AX h u){S T:AJ (2*h-1) u}(X:BW S)(V:BW T)
include Y Z X V
lemma Hh{q}(G:Bg zS q S T):JAH q S T:=by let M:=2*h-1;let o:=A6 u q;let g:=Az u q;have N:A1 M u:=Z.AZ;have C2(e):(e∈S.AA/\e∉T.AA)↔e=o\/e=A0 M o:=(G.1 e).trans Cj;have R(e):(e∈T.AA/\e∉S.AA)↔e=g\/e=A0 M g:=(G.2 e).trans Cj;have O:=(C2 o).mpr (yO rfl);have gt:=(R g).mpr (yO rfl);have F:=(C2 _).mpr (yP rfl);have E:=(R _).mpr (yP rfl);have x:=S.AG _ O.1;have r:=T.AG _ gt.1;have m:=S.AG _ F.1;have i:=T.AG _ E.1;by_cases U:A0 M o=o;{have fg:=JAV Y Z V G U;apply yO;apply KI;exact⟨O.1,O.2,gt.2,gt.1,λ e c n=>by constructor;{intro s;by_contra L;exact((C2 e).mp ⟨s,L⟩).elim c (λ z=>c (z.trans U))};{intro t;by_contra L;exact((R e).mp ⟨t,L⟩).elim n (λ z=>n (z.trans fg))}⟩};{obtain⟨d,K,H⟩:=Ic Z Y S X;(have dt:d∈T.AA:=by by_contra L;rcases(C2 d).mp ⟨K,L⟩with e|e;{exact U (e▸H)};{have k:=x5 (A0 M) e;rw[H,CP x]at k;exact U (e.symm.trans k)});have l:=S.AG _ K;have cr:A8 M u o g:=LG u q;(obtain⟨b,D⟩:∃b,@Bx M u d b o:=by rcases I_ (S.Aj _ K _ O.1)with a|a;{exact⟨zS,a⟩};{exact⟨zH,a⟩});have f:=(LY dt gt.1 b).resolve_right (λ z=>T9 b D z cr);have C:=(Nu Y Z l x H b).mpr D;have B:=(Nu Y Z l r H b).mpr f;obtain⟨W,dw,j,Q⟩:=Zq K dt b;(have A(e)(v:e≠o)(y:e≠g):e∈S.AA↔e∈W.AA:=by constructor;{intro s;rcases LY K s b with a|a;{grind only};{exact(Q e a).mpr s}};{intro w;rcases LY dw w b with a|a;{grind only};{exact(Q e a).mp w}});(have J(e)(v:e≠A0 M o)(y:e≠A0 M g):e∈W.AA↔e∈T.AA:=by grind);have p:EU S W o g:=⟨O.1,(j _ D).not.mpr O.2,gt.2,(j _ f).mpr gt.1,A⟩;have t:EU W T (A0 M o) (A0 M g):=⟨(Q _ C).mpr F.1,F.2,(Q _ B).not.mpr E.2,E.1,J⟩;have P:=F2 N q;rw[<-P.1,<-P.2]at t;exact yP ⟨W,(KI p).1,(KI t).1,(KI p).2,(KI t).2⟩}
lemma Ii:Dx S T↔∃q,Bg zS q S T:=by constructor;{intro AY;obtain⟨q,_,U⟩:=NB Z.AZ AY;exact⟨q,U⟩};{rintro⟨q,U⟩;refine⟨X,V,?_⟩;rcases Hh Y Z X V U with R|two;{exact yO R.2};{exact yP ⟨q,two⟩}}
end
end AN
namespace AL
section
open AN AT
section
variable{h}(Z:0<h)(P:B2 h)
include Z P
lemma RU{T U:Ba (2*h-1)}{e}(Ch:Di T U e):JU (Ed Z P T) (Ed Z P U) (Ag P.AB e):=by refine⟨⟨_,Ch.1,rfl⟩,?_⟩;intro mem;have Y:e∈(Fw Z P (Ed Z P U)).AA:=⟨T.AG _ Ch.1,mem⟩;rw[O7]at Y;exact Ch.2 Y
lemma He{e}(v:AR (2*h-1) e):Ag P.AB (Ce h e)=A0 (2*h-1) (Ag P.AB e):=by rw[Tc Z P v];have Gj:=(Hd Z P v).1;generalize Ag P.AB e=c at Gj⊢;obtain⟨a,b⟩:=c;change a<b at Gj;exact y2 (fH (yB Gj.le _)) (fD (yB Gj.le _))
lemma Pc{T U:Ba (2*h-1)}(Y:IE T U)(X:Df T)(V:Df U){e}(Ch:Di T U e)(g:AQ):JU (Ed Z P T) (Ed Z P U) g↔g∈DQ (2*h-1) zS (Ag P.AB e):=by rw[Cj];constructor;{rintro⟨⟨f,S,rfl⟩,R⟩;rcases Xg Z Y Ch (show Di T U f from⟨S,λ h=>R ⟨_,h,rfl⟩⟩)with rfl|rfl;{exact yO rfl};{exact yP (He Z P (T.AG _ Ch.1))}};{rintro(rfl|rfl);{exact RU Z P Ch};{rw[<-He Z P (T.AG _ Ch.1)];exact RU Z P (N4 Z X V Ch)}}
end
lemma Mw{h j z}(Z:2<=j)(Y:j<h)(X:z<=h):Df (CM Z Y z X):=by grind[CM,Pz,H6]
def Iz{M}(u:AF)(p:vK)(S T:AJ M u):Prop:=BW S/\BW T/\∃q,q.i=p/\Bg zS q S T
lemma Iz.JBS{h u p}(X:0<h)(Z:AX h u){S T:AJ (2*h-1) u}(AY:Iz u p S T):Dq p S T:=by obtain⟨V,U,q,R,Q⟩:=AY;refine⟨q,R,?_⟩;rcases Hh X Z V U Q with Y|⟨W,x,y,_,_⟩;{exact .single Y.1};{exact .paired x y}
lemma JBL{M a p x y}(u:AF)(ap:a<p)(px:p<x)(py:p<y)(xm:x<=M)(ym:y<=M)(Av:A8 M u (a,x) (p,y)):∃q:AV M,q.i=p/\(u p=zH->A6 u q=(a,x)/\Az u q=(p,y))/\(u p=zS->A6 u q=(p,y)/\Az u q=(a,x)):=by rcases t7 x y with Y|same|yx;{let q:AV M:=⟨a,p,x,y,ap,px,Y,ym⟩;have A_:u p=u x:=(Ja u q).2.1.mp Av;refine⟨q,rfl,?_,?_⟩<;>intro Z<;>simp[A6,Az,AV.r,AV.s,q,A_,Z]<;>simp_all};{subst y;unfold A8 Aw at Av;simp at Av;omega};{let q:AV M:=⟨a,p,y,x,ap,py,yx,xm⟩;have A_:u p≠u y:=(Ja u q).2.2.mp Av;refine⟨q,rfl,?_,?_⟩<;>intro Z<;>simp[A6,Az,AV.r,AV.s,q,A_,Z]<;>simp_all}
lemma Uz {h j z}(X:2≤j)(V:j<h)(K:z<h)(P:B2 h)
  (Bt:P.AB 0<P.AB 1)(O:P.AB 1<P.AB (Do h j z).1)
  (Q:P.AB 1<P.AB (Do h j z).2):
  let S:=Ed (by omega) P (CM X V z (by omega))
  let T:=Ed (by omega) P (CM X V (z+1) (by omega))
  if P.AW (P.AB 1) then Iz P.AW (P.AB 1) T S else Iz P.AW (P.AB 1) S T:=by
 dsimp only
 let a:=(Do h j z).1
 let b:=(Do h j z).2
 have FK:=Rx X V K
 change 2≤a∧a<b∧b<2*h at FK
 have Av:=(P.Eo (a:=0) (b:=a) (x:=1) (y:=b) (by omega) (by omega) (by omega) (by omega)).mp (yO ⟨by omega,by omega,by omega⟩)
 change P.AB 1<P.AB a at O
 change P.AB 1<P.AB b at Q
 have E:=P.AO a (by omega)
 have D:=P.AO b (by omega)
 obtain ⟨q,J,DS,H⟩:=JBL P.AW Bt O Q (by omega) (by omega) Av
 let L:=CM X V z (by omega)
 let R:=CM X V (z+1) (by omega)
 have N:Df L:=Mw _ _ _
 have M:Df R:=Mw _ _ _
 have G:=(J9 _).mpr (NX (by omega) P L N)
 have F:=(J9 _).mpr (NX (by omega) P R M)
 have U:Hl L R:=VS X V (by omega)
 have BS:=Kv X V K
 have Z (g):=Pc (by omega) P U.1 N M BS.1 g
 have Y (g):=Pc (by omega) P U.2 M N BS.2 g
 have e:Ag P.AB (0,a)=(P.AB 0,P.AB a):=by
  have le:=(t6 Bt O).le
  exact y2 (fG le) (fE le)
 have f:Ag P.AB (1,b)=(P.AB 1,P.AB b):=
  y2 (fG Q.le) (fE Q.le)
 cases flag:P.AW (P.AB 1) with
 |false=>
  refine ⟨G,F,q,J,?_,?_⟩
  ·intro g;rw [(DS flag).1,←e];exact Z g
  ·intro g;rw [(DS flag).2,←f];exact Y g
 |true=>
  refine ⟨F,G,q,J,?_,?_⟩
  ·intro g;rw [(H flag).1,←f];exact Y g
  ·intro g;rw [(H flag).2,←e];exact Z g
end
end AL
namespace AL.Cx
lemma Lk{M}(Z:1<=M)(u:AF):BA M u (0,1):=by exact(E9 u (by decide) Z).mpr ⟨u 1,by simp,by simp,by omega⟩
open AN AT
def Og (M:vK)(u v:AF):=∀x≤M,v (M-x)=!(u x)
def M2(M:vK)(u:AF)(x:vK):=!(u (M-x))
lemma JAT(M)(u):Og M u (M2 M u):=by intro x Z;simp[M2,show M-(M-x)=x by omega]
lemma K_{M u v}(Z:Og M u v){x}(Y:x<=M):Aq M v (M-x)=DN.A5 (2*M+2) (M+1) (Aq M u x):=by unfold Aq DN.A5;rw[Z x Y];cases u x<;>simp<;>split<;>omega
lemma Z4{M u v}(Z:Og M u v){e f}(U:AR M e)(T:AR M f):A8 M v (A0 M e) (A0 M f)↔A8 M u e f:=by obtain⟨a,b⟩:=e;obtain⟨x,y⟩:=f;obtain⟨S,X⟩:=U;obtain⟨R,V⟩:=T;change a<b at S;change b<=M at X;change x<y at R;change y<=M at V;(have Y(r:vK)(Q:r<=M):Aq M u r<2*M+2:=by unfold Aq;split<;>lia);have A5:=(DN.O9 (s:=M+1) (by lia) (Y a (by lia)) (Y b X) (Y x (by lia)) (Y y V)).symm.trans Hb;change Aw (Aq M v (M-b)) (Aq M v (M-a)) (Aq M v (M-y)) (Aq M v (M-x))↔_;rw[K_ Z X,K_ Z (by lia:a<=M),K_ Z V,K_ Z (by lia:x<=M)];exact⟨λ z=>A5.mpr (Fe (Hc z)),λ z=>Fe (Hc (A5.mp z))⟩
end AL.Cx
namespace AT
open AL
def H0:jU vK→vK
 | [] => 0
 | i::r => 2^i ||| H0 r
@[simp] theorem OX (r:jU vK)(i:vK):(H0 r).testBit i=zS↔i∈r:=by
 induction r with
 |nil=>simp [H0]
 |cons a r Z=>
  simp only [H0,Nat.testBit_lor,yI,zR,x8,Z,j9]
  exact fT eq_comm jR
abbrev DP:=wX AQ
structure Fb where
 C2:DP
 F_:DP
 AH:vK deriving Inhabited
def IZ{M}(u:AF)(c:zC)(q:AV M):Fb:=⟨DQ M c (A6 u q),DQ M c (Az u q),2^q.i|||2^(if c then M-q.j else M+1+q.j)⟩
def HZ(M:vK)(u)(c):=(Oo M).map (IZ u c)
lemma Zx{M u c}(q:AV M)(k:vK):(IZ u c q).AH.testBit k=zS↔k∈Bc c q:=by grind[IZ,Bc]
end AT
namespace AN
open AL AT
lemma Uh{h u}(U:0<h)(Y:AX h u){S T:AJ (2*h-1) u}(R:BW S)(Q:BW T){q:AV (2*h-1)}(e:Bg zS q S T):(A0 (2*h-1) (A6 u q)=A6 u q/\A0 (2*h-1) (Az u q)=Az u q)\/¬A8 (2*h-1) u (A0 (2*h-1) (A6 u q)) (Az u q):=by rcases Hh U Y R Q e with⟨X,P⟩|⟨W,f,g,first,Z⟩;{left;have V:=Ie X P;have o:=(e.1 _).mpr (Cj.mpr (yP rfl));have n:=(e.2 _).mpr (Cj.mpr (yP rfl));exact⟨Im V o.1 o.2,Iw V n.2 n.1⟩};{have a:=Ie f first;have b:=Ie g Z;rw[(F2 Y.AZ q).1,(F2 Y.AZ q).2]at b;exact yP (W.Aj _ b.Ei _ a.Eu)}
lemma TI{M}(u:AF)(q:AV M):Bc zS q={max (A6 u q).1 (Az u q).1,M-min (A6 u q).2 (Az u q).2}:=by have Z:=q.ai.le;have Y:=q.jc.le;cases a:u q.i<;>cases b:u q.j<;>simp[A6,Az,AV.r,AV.s,Bc,a,b,Z,Y]
lemma W0{M}(q:AV M):Bc zS q.AZ=Bc zS q:=by have a:=q.ij;have b:=q.jc;have c:=q.AO;ext p;simp[Bc,AV.AZ,show M-(M-q.i)=q.i by omega,fS]
lemma V2{h u}(U:0<h)(Z:AX h u){S T:AJ (2*h-1) u}(R:BW S)(Q:BW T){q r:AV (2*h-1)}(a:Bg zS q S T)(Ch:JU S T (A6 u r))(Y:JU T S (Az u r)):Bc zS r=Bc zS q:=by have o:=Cj.mp ((a.1 _).mp Ch);have n:=Cj.mp ((a.2 _).mp Y);have v:=T.AG _ (((a.2 _).mpr (Cj.mpr (yO rfl))).1);have Av:=LG u r;have V:=LG u r.AZ;rw[(F2 Z.AZ r).1,(F2 Z.AZ r).2]at V;have FN:=CP v;have P:=Uh U Z R Q a;(have X{t:AV (2*h-1)}(x:A6 u r=A6 u t)(y:Az u r=Az u t):Bc zS r=Bc zS t:=by rw[TI u r,TI u t,x,y]);have DR:=F2 Z.AZ q;have z:=W0 q;rcases o with e|e<;>rcases n with f|f;{exact X e f};{exact X e (by grind only)};{exact X (by grind only) f};{exact(X (e.trans DR.1.symm) (f.trans DR.2.symm)).trans z}
end AN
namespace AL
section
open AN AT
lemma Ri{h}(Z:0<h)(P:B2 h)(T U:Ba (2*h-1)):B3 (Ed Z P T) (Ed Z P U)↔B3 T U:=by constructor;{intro X e Y V;exact(Go Z P (T.AG _ Y)).mpr (X _ ⟨e,Y,rfl⟩ ⟨e,V,rfl⟩)};{rintro X _⟨e,Y,rfl⟩S;have mem:e∈(Fw Z P (Ed Z P U)).AA:=⟨T.AG _ Y,S⟩;rw[O7]at mem;exact(Go Z P (T.AG _ Y)).mp (X _ Y mem)}
abbrev Eg{h j}(P:B2 h)(Z:2<=j)(Y:j<h)(i:vK)(X:i<=h):=Ed (by omega) P (CM Z Y i X)
end
section
open AN AT
lemma V9{M u}(Z:A1 M u){q:AV M}{S T:AJ M u}(Y:Bg zS q S T):Bg zS q.AZ S T:=by have DZ:=F2 Z q;have a:=(Y.1 _).mpr (Cj.mpr (yO rfl));have b:=(Y.2 _).mpr (Cj.mpr (yO rfl));constructor<;>intro e;{rw[Y.1,DZ.1,Cj,Cj,CP (S.AG _ a.1),fS]};{rw[Y.2,DZ.2,Cj,Cj,CP (T.AG _ b.1),fS]}
def Q9{M}(u:AF)(p:vK)(S T:AJ M u):Prop:=BW S/\BW T/\∃q,p∈Bc zS q/\Bg zS q S T
lemma NO{M u p}(Y:A1 M u){S T:AJ M u}:Q9 u p S T↔Iz u p S T:=by constructor;{rintro⟨X,V,q,Z,U⟩;simp only[Bc,tJ,kS,kX]at Z;rcases Z with h|h;{exact⟨X,V,q,h.symm,U⟩};{exact⟨X,V,q.AZ,h.symm,V9 Y U⟩}};{rintro⟨X,V,q,rfl,U⟩;exact⟨X,V,q,by simp[Bc],U⟩}
end
open AN AT
lemma EJ(M:vK)(u:AF):wU (AJ M u):=by let f(T:AJ M u):xA (wL (M+1)×wL (M+1)):={z|(z.1.1,z.2.1)∈T.AA};apply wW f;intro S T Y;apply AJ.CW;rintro⟨a,b⟩Z;have v:=S.AG _ Z;let x:wL (M+1):=⟨a,qY (v.1.le.trans v.2)⟩;let y:wL (M+1):=⟨b,qY v.2⟩;have h:(x,y)∈f S:=Z;rwa[Y]at h
end AL
namespace AT
section
abbrev PM:=vK×vK
section
open AL
def IF(R:jU Fb)(V:jU DP)(E:DP):jU PM:=let Z:=R.filter λ q=>decide (q.C2⊆E);((vJ V.length).flatMap λ j=>let F:=V.getD j ∅;let d:=E\F;let a:=F\E;Z.filterMap λ q=>if q.C2=d/\q.F_=a then some (j,q.AH)else none).eraseDups
lemma YT{R V E j AH}:(j,AH)∈IF R V E↔j<V.length/\∃q∈R,E\(V.getD j ∅)=q.C2/\(V.getD j ∅)\E=q.F_/\q.AH=AH:=by simp only[IF,List.mem_eraseDups,vD,vF,vC,vB];constructor;{rintro⟨k,T,q,⟨X,_⟩,h⟩;split at h;{grind only};{cases h}};{rintro⟨U,q,X,Z,Y,rfl⟩;exact⟨j,U,q,⟨X,by simpa only[x8,<-Z]using Finset.sdiff_subset⟩,by rw[tI ⟨Z.symm,Y.symm⟩]⟩}
def MB(m:vK):vK:=if m=0 then 0 else if m&&&(m-1)=0 then 1 else 2
def IU(n:vK):=(vJ n).product (vJ n)
end
section
open AL
def A9(M:vK)(u:AF)(c:zC):={T:AJ M u//JA0 c T}
def Tt{M u c E}(h:IY M u c E):A9 M u c:=⟨U4 h,by rintro rfl e Z;exact h.2.2.2 e Z (by simp[DQ])⟩
@[simp]theorem XU{M u c E}(h:IY M u c E):AK (Tt h).1=E:=by ext e;exact Ao (U4 h) e
def Fp(V:jU DP)(M:vK)(u:AF)(c:zC):Prop:=V.Nodup/\∀k,k∈V↔∃T:A9 M u c,k=AK T.1
lemma YG{M u c V}(h:Fp V M u c)(k:DP):k∈V↔∃T:A9 M u c,k=AK T.1:=h.2 k
lemma JBJ{M u c}:jK (λ T:A9 M u c=>AK T.1):=λ _ _ h=>xL (Wf h)
def DB{M u c V}(h:Fp V M u c):A9 M u c≃wL V.length:=(Equiv.ofInjective _ (JBJ (M:=M) (u:=u) (c:=c))).trans ((wG (λ k=>by simpa[Set.mem_range,eq_comm]using(h.2 k).symm)).trans (jV V h.1).symm)
end
open AL
lemma J_{M u c V}(h:Fp V M u c)(T:A9 M u c):V.getD (DB h T).1 ∅=AK T.1:=by let k:=AK T.1;have Z:=(YG h k).mpr ⟨T,rfl⟩;change V.getD (V.idxOf k) ∅=k;rw[jZ _ _ (j5 Z)];apply List.idxOf_get
lemma JBF{M u}(T U:AJ M u):B3 T U↔AK T∩AK U=CD M u:=by rw[kJ];simp only[kT,Ao,Fu];have BV(A:AJ M u){e}(h:BA M u e):=A.BX e h.1 (λ f m=>h.2 _ (A.AG f m));exact⟨λ h e=>⟨λ⟨a,b⟩=>h e a b,λ m=>⟨BV T m,BV U m⟩⟩,λ h e a b=>(h e).mp ⟨a,b⟩⟩
lemma Xn{m}:MB m=1↔∃! i,m.testBit i=zS:=by(have h:MB m=1↔m.isPowerOfTwo:=by rw[<-Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo];unfold MB;split_ifs<;>simp_all);rw[h];constructor;{rintro⟨k,rfl⟩;exact⟨k,by simp[yI],by intro j Y;exact(fR (yI▸Y)).symm⟩};{rintro⟨k,X,Z⟩;refine⟨k,Nat.eq_of_testBit_eq λ i=>?_⟩;rw[yI];apply zF.mpr;exact⟨λ V=>by simp[(Z i V)],λ z=>by simpa[fR z]using X⟩}
end
open AL
def K0{M u c}(T U:A9 M u c):=∃q,Bg c q T.1 U.1
end AT
namespace AL
open AN
lemma N0{h u}(V:0<h)(Z:AX h u){e:AQ}(X:AR (2*h-1) e)(s:zC):Ft Z (A0 (2*h-1) e) (Ft Z e s)=s:=by let B:=D3 Z;have U:=X.1.le.trans X.2;have T:=X.2;change(if B.Bo (2*h-1-e.2)<h↔B.Bo (2*h-1-e.1)<h then _ else _)=_;rw[B.NR (by omega),B.NR (by omega)];(have Y{i:vK}(S:i<2*h):BD h i<h↔¬i<h:=by unfold BD;split<;>omega);simp only[Y (B.FU (by omega:e.2<2*h)).1,Y (B.FU (by omega:e.1<2*h)).1];unfold Ft;change(if _ then(if B.Bo e.1<h↔B.Bo e.2<h then s else !s)else !(if B.Bo e.1<h↔B.Bo e.2<h then s else !s))=s;split_ifs<;>simp_all;omega
structure Bl(M:vK)(u v:AF):Prop where
 BV:∀i,0< i->i<M->u i=v i
namespace Bl
lemma Eo{M u v}(D:Bl M u v){e f:AQ}(Z:AR M e)(Y:AR M f):A8 M u e f↔A8 M v e f:=by obtain⟨a,b⟩:=e;obtain⟨x,y⟩:=f;rw[Ff u Z.1 Z.2 Y.1 Y.2,Ff v Z.1 Z.2 Y.1 Y.2];change a<b/\b<=M at Z;change x<y/\y<=M at Y;apply fT<;>apply x0<;>intro h<;>apply x0<;>intro k<;>apply fT<;>apply x0<;>intro q<;>simp(disch:=omega)only[D.BV]
end Bl
lemma Nj{h u}(V:0<h)(Z:AX h u){e f:AQ}(Y:AR (2*h-1) e)(X:AR (2*h-1) f):A8 (2*h-1) u (A0 (2*h-1) e) (A0 (2*h-1) f)↔A8 (2*h-1) u e f:=by have D:Bl (2*h-1) u (Cx.M2 (2*h-1) u):=⟨λ i a b=>by simp[Cx.M2,Z.AZ i a b]⟩;exact(D.Eo (Em Y) (Em X)).trans (Cx.Z4 (Cx.JAT _ _) Y X)
structure AU{ι M u}(D:CV ι M u)where
 F1:ι->ι
 IT:∀i,F1 (F1 i)=i
 Hs:∀i,D.BC (F1 i)=A0 M (D.BC i)
 HW:ι->zC:=λ _=>zH
namespace AU
section
variable{ι h u}{D:CV ι (2*h-1) u}(S:AU D)
include S
def B9(Z:AX h u)(s:ι->zC)(i:ι):zC:=Ft Z (D.BC (S.F1 i)) (s (S.F1 i))
lemma Fi(Y:0<h)(Z:AX h u)(s:ι->zC):S.B9 Z (S.B9 Z s)=s:=by grind[B9,S.IT,S.Hs,N0,D.AG]
lemma Hy(Y:0<h)(Z:AX h u)(s:ι->zC){x}(X:x<2*h):CT (2*h-1) u D.BC (S.B9 Z s) (2*h-1-x)↔CT (2*h-1) u D.BC s x:=by constructor;{intro H i;have V:=(Lu Y Z (D.AG i) X (s i)).mp;exact V (by simpa only[B9,S.IT,S.Hs]using H (S.F1 i))};{intro H i;have z:=(Lu Y Z (D.AG (S.F1 i)) X (s (S.F1 i))).mpr (H _);rw[<-S.Hs,S.IT]at z;exact z}
def KN(Z:AX h u)(X:∀s,D.CY s):Prop:=∀s e,e∈(X s).AA->A0 (2*h-1) e∈(X (S.B9 Z s)).AA
end
section
variable{ι h u}{D:CV ι (2*h-1) u}(S:AU D)(Y:0<h)(Z:AX h u)
include S Y Z
lemma LR(T:D.At):S.KN Z (D.BH T)↔BW T.1:=by constructor;{intro H a b V;have Au:=x5 (λ U:D.At=>U.1.AA) (D.BH.symm_apply_apply T);(have X:(a,b)∈(D.DU (D.BH T)).1.AA:=by rw[<-Au]at V;exact V);obtain⟨s,R⟩:=X;exact(H s (a,b) R).1};{intro H s e R;have Q:=T.1.AG e R.1;have N:=Q.1.le.trans Q.2;have M:=Q.2;have P:=(S.Hy Y Z s (by omega:e.1<2*h)).mpr (λ i=>(R.2 i).1);have O:=(S.Hy Y Z s (by omega:e.2<2*h)).mpr (λ i=>(R.2 i).2);exact⟨H _ _ R.1,λ i=>⟨O i,P i⟩⟩}
def Za:{T:D.At//BW T.1}≃{X:∀s,D.CY s//S.KN Z X}:=D.BH.subtypeEquiv (λ T=>(S.LR Y Z T).symm)
def Fj{s:ι->zC}(A:D.CY s):D.CY (S.B9 Z s)where
 AA:=A0 (2*h-1)'' A.AA
 AG:=by rintro _⟨e,T,rfl⟩;obtain⟨v,R,Q⟩:=A.AG _ T;have a:=v.1.le.trans v.2;have b:=v.2;exact⟨Em v,(S.Hy Y Z s (by omega:e.2<2*h)).mpr Q,(S.Hy Y Z s (by omega:e.1<2*h)).mpr R⟩
 Aj:=by rintro _⟨e,T,rfl⟩_⟨f,U,rfl⟩;exact(Nj Y Z (A.AG _ T).1 (A.AG _ U).1).not.mpr (A.Aj _ T _ U)
 BX e v R Q CA:=by have a:=v.1.le.trans v.2;have b:=v.2;(have Au(x:vK)(P:x<2*h)(V:CT (2*h-1) u D.BC (S.B9 Z s) x):CT (2*h-1) u D.BC s (2*h-1-x):=by have z:=(S.Hy Y Z (S.B9 Z s) P).mpr V;rwa[S.Fi Y Z]at z);refine⟨_,A.BX (A0 _ e) (Em v) (Au _ (by omega) Q) (Au _ (by omega) R) ?_,CP v⟩;intro f U c;have X:=(Nj Y Z (Em v) (A.AG _ U).1).mpr c;rw[CP v]at X;exact CA _ ⟨f,U,rfl⟩ X
lemma Qd(X:∀s,D.CY s):S.KN Z X↔∀s,S.Fj Y Z (X s)=X (S.B9 Z s):=by constructor;{intro C s;apply Bh.ext;ext e;constructor;{rintro⟨f,U,rfl⟩;exact C s f U};{intro V;have v:=((X (S.B9 Z s)).AG _ V).1;have b:=C (S.B9 Z s) e V;rw[S.Fi Y Z]at b;exact⟨_,b,CP v⟩}};{rintro H s e V;rw[<-H s];exact⟨e,V,rfl⟩}
end
end AU
end AL
namespace AL.AU
open AN
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}
lemma Xk(Z:AX h u)(q:AV (2*h-1)):EM q.AZ u=A0 (2*h-1) (EM q u)/\Dy q.AZ u=A0 (2*h-1) (Dy q u):=F2 Z.AZ q
section
variable(S:AU D)(Y:0<h)(Z:AX h u){s:ι->zC}
lemma TE(A:D.CY s){e:AQ}(v:AR (2*h-1) e):e∈(S.Fj Y Z A).AA↔A0 (2*h-1) e∈A.AA:=by constructor;{rintro⟨f,X,rfl⟩;rwa[CP (A.AG _ X).1]};{intro V;exact⟨_,V,CP v⟩}
lemma Wo(A B:D.CY s)(AY:Fy A B):Fy (S.Fj Y Z A) (S.Fj Y Z B):=by obtain⟨q,U,T,R⟩:=AY;obtain⟨O,N⟩:=Xk Z q;refine⟨q.AZ,by rw[O];exact⟨_,U,rfl⟩,by rw[N];exact⟨_,T,rfl⟩,?_⟩;intro e X V;by_cases v:AR (2*h-1) e;{rw[S.TE Y Z A v,S.TE Y Z B v];apply R;{intro Q;exact X ((CP v).symm.trans ((x5 (A0 _) Q).trans O.symm))};{intro Q;exact V ((CP v).symm.trans ((x5 (A0 _) Q).trans N.symm))}};{exact⟨λ P=>wK (v ((S.Fj Y Z A).AG _ P).1),λ P=>wK (v ((S.Fj Y Z B).AG _ P).1)⟩}
lemma WF{A B:D.CY s}(p:Cp A B):Cp (S.Fj Y Z A) (S.Fj Y Z B):=ReflTransGen.lift (S.Fj Y Z) (S.Wo Y Z) A B p
end
variable[wU ι]
def Oa(HW:ι->zC):(ι->zC)↪vK:=by let _:=jH (ι->zC);let f:=(Fintype.equivFin (ι->zC)).toEmbedding.trans Fin.valEmbedding;exact f.trans (Equiv.swap (f HW) 0).toEmbedding
section
variable(S:AU D)(Z:AX h u)
include S Z
def DL(s:ι->zC):Prop:=Oa S.HW s<=Oa S.HW (S.B9 Z s)
lemma N2:S.DL Z S.HW:=by simp[DL,Oa]
abbrev Ct:={s:ι->zC//S.DL Z s}
def DF(r:S.Ct Z):={A:D.CY r.1//S.B9 Z r.1=r.1->∀e,e∈A.AA->A0 (2*h-1) e∈A.AA}
end
section
variable(S:AU D)(Y:0<h)(Z:AX h u)
include Y
lemma Jm{s}(X:¬S.DL Z s):S.DL Z (S.B9 Z s):=by unfold DL at*;rw[S.Fi Y Z];omega
lemma Ki{s}(Y:S.DL Z s)(X:S.DL Z (S.B9 Z s)):S.B9 Z s=s:=by grind[DL,S.Fi]
end
section
variable(S:AU D)(X:0<h)(Z:AX h u)
include S X Z
def OO{s t:ι->zC}(Y:S.B9 Z s=t)(A:D.CY s):D.CY t:=Y▸S.Fj X Z A
omit[wU ι]in
lemma Q0{s t:ι->zC}(Y:S.B9 Z s=t)(A:D.CY s):(S.OO X Z Y A).AA=A0 (2*h-1)'' A.AA:=by cases Y;rfl
def H1(Y:∀r,S.DF Z r)(s:ι->zC):D.CY s:=by exact if hs:S.DL Z s then(Y ⟨s,hs⟩).1 else S.OO X Z (S.Fi X Z s) (Y ⟨_,S.Jm X Z hs⟩).1
end
section
variable(S:AU D)(X:0<h)(Z:AX h u)(Y:∀r,S.DF Z r)
lemma Jy{s:ι->zC}(V:S.DL Z s):S.H1 X Z Y s=(Y ⟨s,V⟩).1:=by simp[H1,V]
lemma OJ{s:ι->zC}(V:¬S.DL Z s):(S.H1 X Z Y s).AA=A0 (2*h-1)''(Y ⟨_,S.Jm X Z V⟩).1.AA:=by simp[H1,V,Q0]
lemma XZ:S.KN Z (S.H1 X Z Y):=by intro s e U;by_cases V:S.DL Z s;{rw[S.Jy X Z Y V]at U;by_cases R:S.DL Z (S.B9 Z s);{have T:=S.Ki X Z V R;rw[T,S.Jy X Z Y V];exact(Y ⟨s,V⟩).2 T _ U};{rw[S.OJ X Z Y R];have P:(⟨_,S.Jm X Z R⟩:S.Ct Z)=⟨s,V⟩:=xL (S.Fi X Z s);rw[P];exact⟨e,U,rfl⟩}};{rw[S.OJ X Z Y V]at U;obtain⟨f,Q,rfl⟩:=U;rw[S.Jy X Z Y (S.Jm X Z V),CP ((Y _).1.AG _ Q).1];exact Q}
end
def JC0(S:AU D)(Z:AX h u)(X:{X:∀s,D.CY s//S.KN Z X})(r:S.Ct Z):S.DF Z r:=⟨X.1 r.1,λ Y e V=>Eq.mp (x5 (λ s=>A0 (2*h-1) e∈(X.1 s).AA) Y) (X.2 r.1 e V)⟩
section
variable(S:AU D)(V:0<h)(Z:AX h u)
include S V Z
def Cm:{T:D.At//BW T.1}≃(∀r,S.DF Z r):=by apply(S.Za V Z).trans;refine⟨S.JC0 Z,λ Y=>⟨S.H1 V Z Y,S.XZ V Z Y⟩,?_,?_⟩;{intro X;apply xL;funext s;by_cases U:S.DL Z s;{exact S.Jy V Z _ U};{apply Bh.ext;rw[S.OJ V Z _ U];have R:=(S.Qd V Z X.1).mp X.2 (S.B9 Z s);have AA:=x5 Bh.AA R;change A0 (2*h-1)''(X.1 (S.B9 Z s)).AA=(X.1 (S.B9 Z (S.B9 Z s))).AA at AA;rwa[S.Fi V Z]at AA}};{intro Y;funext r;apply xL;exact S.Jy V Z Y r.2}
lemma KE(T U:{T:D.At//BW T.1}):As T.1.1 U.1.1↔∀r,Cp ((S.Cm V Z T r).1) ((S.Cm V Z U r).1):=by rw[D.Db];constructor;{exact λ p r=>p r.1};{intro p s;by_cases Q:S.DL Z s;{exact p ⟨s,Q⟩};{let t:=S.B9 Z s;have R:Cp (D.A3 T.1 t) (D.A3 U.1 t):=p ⟨t,S.Jm V Z Q⟩;have Y:=S.WF V Z R;have X(A:{T:D.At//BW T.1}):S.Fj V Z (D.A3 A.1 t)=D.A3 A.1 (S.B9 Z t):=(S.Qd V Z (D.BH A.1)).mp ((S.LR V Z A.1).mpr A.2) t;rw[X T,X U]at Y;exact Eq.mp (x5 (λ z=>Cp (D.A3 T.1 z) (D.A3 U.1 z)) (S.Fi V Z s)) Y}}
end
end AL.AU
namespace AL
open AN
lemma NS{M u}{T U:AJ M u}(a:As T U)(b:As U T):T=U:=AJ.CW (λ _ Z=>Ez a b Z Z)
namespace AS
lemma K9{M u V}{A B:Bh M u V}(Y:A≠B):∃n,(Dr M V).card=n+1:=by let k:=(Dr M V).card;suffices k≠0 from⟨k-1,by omega⟩;intro e;(have Z(T:Bh M u V)(a)(mem:a∈T.AA):wJ:=by obtain⟨v,_,right⟩:=T.AG a mem;exact(kA.mpr ⟨a.2,Cv.mpr ⟨v.2,right⟩⟩).ne' e);exact Y (Bh.ext (by ext a;exact tM (Z _ a) (Z _ a)))
end AS
lemma Ha{M u V}{A B:Bh M u V}(p:Cp A B)(q:Cp B A):A=B:=by by_contra ne;obtain⟨n,CB⟩:=AS.K9 ne;let C:=AS.FY CB;exact ne ((C.BH u).injective (NS ((C.Db A B).mp p) ((C.Db B A).mp q)))
end AL
lemma Mx{z:Type*}{Q:z->Type*}(r:∀i,Q i->Q i->Prop)(refl:∀i x,r i x x)(T:∀i{x y},r i x y->r i y x->x=y)(X Y:∀i,Q i):(X,Y)∈Ac (λ A B=>∀i,r i (A i) (B i))↔(∀i,(X i,Y i)∈Ac (r i))/\xC {i|X i≠Y i}:=by constructor;{rintro⟨P,S⟩;(have Z{i}{v:Q i}(a:r i (X i) v)(b:r i v (Y i)):(∀j,r j (X j) (jO X i v j))/\(∀j,r j (jO X i v j) (Y j)):=by constructor<;>intro j<;>by_cases e:j=i<;>subst_vars<;>simp_all[jQ]);constructor;{intro i;refine⟨P i,?_⟩;intro v w J H E D;rcases S _ _ (Z J H).1 (Z J H).2 (Z E D).1 (Z E D).2 with h|h;{exact yO (by simpa using h i)};{exact yP (by simpa using h i)}};{intro i O j N;change X i≠Y i at O;change X j≠Y j at N;by_contra U;have C:=Z (P i) (refl i (Y i));have t:=Z (P j) (refl j (Y j));rcases S _ _ C.1 C.2 t.1 t.2 with a|b;{exact O (T i (P i) (by simpa[jQ U]using a i))};{exact N (T j (P j) (by simpa[jQ (yM U)]using b j))}}};{rintro⟨V,R⟩;refine⟨λ i=>(V i).1,?_⟩;intro F G L p K q;by_contra! M;obtain⟨i,O⟩:=M.1;obtain⟨j,N⟩:=M.2;(have U{i}{a b:Q i}(k:r i (X i) a)(c:r i a (Y i))(n:r i (X i) b)(d:¬r i a b):X i≠Y i:=by intro e;exact d ((T i k (e▸c))▸n));obtain rfl:i=j:=R (U (L i) (p i) (K i) O) (U (K j) (q j) (L j) N);exact((V i).2 _ _ (L i) (p i) (K i) (q i)).elim O N}
namespace AL.AU
open AN
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
abbrev CZ(M:vK)(u:AF):={T:AJ M u//BW T}
abbrev DG(D:CV ι (2*h-1) u):={T:D.At//BW T.1}
def C9{M u}(T U:CZ M u):Prop:=As T.1 U.1
def B5(T:DG D):CZ (2*h-1) u:=⟨T.1.1,T.2⟩
omit[wU ι]in
lemma Mt(T U:DG D):(B5 T,B5 U)∈Ac C9↔(T,U)∈Ac (λ A B:DG D=>C9 (B5 A) (B5 B)):=by constructor;{rintro⟨a,Z⟩;exact⟨a,λ x y=>Z (B5 x) (B5 y)⟩};{rintro⟨a,Z⟩;refine⟨a,?_⟩;intro x y X S R Q;let Y(V:CZ (2*h-1) u)(p:C9 (B5 T) V)(q:C9 V (B5 U)):DG D:=⟨⟨V.1,λ i=>Ez p q (T.1.2 i) (U.1.2 i)⟩,V.2⟩;exact Z (Y x X S) (Y y R Q) X S R Q}
def GN(S:AU D)(Z:AX h u)(r:S.Ct Z)(X Y:S.DF Z r):=Cp X.1 Y.1
lemma OY(S:AU D)(V:0<h)(Z:AX h u)(T U:DG D):let E:=S.Cm V Z;(B5 T,B5 U)∈Ac C9↔(∀r,(E T r,E U r)∈Ac (S.GN Z r))/\xC {r|E T r≠E U r}:=by dsimp only;rw[Mt T U];exact(C6 (r:=λ A B:DG D=>C9 (B5 A) (B5 B)) (s:=λ(X Y:∀r:S.Ct Z,S.DF Z r)=>∀r,S.GN Z r (X r) (Y r)) (S.Cm V Z) (S.KE V Z) T U).trans (Mx (S.GN Z) (λ _ _=> .refl) (λ _ _ _ a b=>xL (Ha a b)) _ _)
end AL.AU
namespace AL
section
open AN
abbrev Common{M u}(T U:AJ M u):={e:AQ//e∈T.AA/\e∈U.AA}
instance{M u}(T U:AJ M u):wU (Common T U):=by let f(e:Common T U):wL (M+1)×wL (M+1):=let v:=T.AG _ e.2.1;(⟨e.1.1,qY (v.1.le.trans v.2)⟩,⟨e.1.2,qY v.2⟩);apply wW f;intro e d eq;exact xL (y2 (x5 (λ z=>z.1.1) eq) (x5 (λ z=>z.2.1) eq))
section
variable{M u}(T U:AJ M u)
include T U
def FT:CV (Common T U) M u where
 BC:=xM
 AG i:=T.AG i.1 i.2.1
 Aj i j:=T.Aj i.1 i.2.1 j.1 j.2.1
def OI:(FT T U).At:=⟨T,λ i=>i.2.1⟩
def Nq:(FT T U).At:=⟨U,λ i=>i.2.2⟩
lemma Qe(s:Common T U->zC){m:vK}(C:AS M (CT M u (FT T U).BC s) m):B3 (C.A3 ((FT T U).A3 (OI T U) s)) (C.A3 ((FT T U).A3 (Nq T U) s)):=by rintro e⟨Y,V,_⟩⟨_,S,_⟩;let i:Common T U:=⟨AS.Bm C.AH e,V,S⟩;refine⟨Y,?_⟩;intro d X Av;have DR:=C.Ix X;have Z:=Ok (d:=(FT T U).BC i) (s i) (e:=AS.Bm C.AH d) ⟨DR.2.1 i,DR.2.2 i⟩;exact Z ((C.Ik u Y X).mpr Av)
end
section
variable{M u}(T U:AU.CZ M u)
include T U
def NU:AU (FT T.1 U.1)where
 F1 i:=⟨A0 M i.1,T.2 _ _ i.2.1,U.2 _ _ i.2.2⟩
 IT i:=xL (CP (T.1.AG _ i.2.1))
 Hs _:=rfl
def Vy:{W:(FT T.1 U.1).At//BW W.1}:=⟨OI T.1 U.1,T.2⟩
def V7:{W:(FT T.1 U.1).At//BW W.1}:=⟨Nq T.1 U.1,U.2⟩
end
end
section
open AN
namespace Bl
section
variable{M u v}(D:Bl M u v)
include D
def Cd(T:AJ M u):AJ M v where
 AA:=T.AA
 AG:=T.AG
 Aj e he f hf:=(D.Eo (T.AG e he) (T.AG f hf)).not.mp (T.Aj _ he _ hf)
 BX e ve CA:=T.BX e ve (λ _ hf=>(D.Eo ve (T.AG _ hf)).not.mpr (CA _ hf))
def BH:AJ M u≃AJ M v where
 toFun:=D.Cd
 invFun:=(⟨λ i Z Y=>(D.BV i Z Y).symm⟩:Bl M v u).Cd
 left_inv _:=rfl
 right_inv _:=rfl
lemma KR(T U:AJ M u):Ck T U↔Ck (D.Cd T) (D.Cd U):=by rw[H7,H7];apply tD;intro q;have a:=q.ai;have i:=q.ij;have j:=q.jc;have c:=q.AO;have Z:=D.BV q.i (by lia) (by lia);have Y:=D.BV q.j (by lia) (by lia);simp only[ER,EM,Dy,AV.r,AV.s,Z,Y,Cd]
lemma Db(T U:AJ M u):As T U↔As (D.Cd T) (D.Cd U):=by constructor;{exact ReflTransGen.lift D.Cd (λ X Y=>(D.KR X Y).mp) T U};{let B:Bl M v u:=⟨λ i Z V=>(D.BV i Z V).symm⟩;exact ReflTransGen.lift B.Cd (λ X Y=>(B.KR X Y).mp) (D.Cd T) (D.Cd U)}
end
end Bl
namespace AS
lemma Hj{M V m}(C:AS M V m)(Z:∀x,x<=M->V x->V (M-x)){i:vK}(R:i<=m):C.AH (m-i)=M-C.AH i:=by let f(k:wL (m+1)):wL (m+1):=let t:=C.AG (m-k.1) (sub_le ..);⟨C.C0 (M-C.AH (m-k)),qY (C.AO _ (sub_le ..) (Z _ t.1 t.2))⟩;(have T:xJ f:=by intro j k P;have L:=j.2;have K:=k.2;have O:j.1<k.1:=P;have g:=C.BG (m-k.1) (m-j.1) (by omega) (sub_le ..);have X:=C.AG (m-k.1) (sub_le ..);have U:=C.AG (m-j.1) (sub_le ..);exact C.KS (by omega:M-C.AH (m-j.1)<M-C.AH (m-k.1)) (sub_le ..) (Z _ U.1 U.2) (Z _ X.1 X.2));have S:=x5 wS (x7 T.eq_id ⟨i,qY R⟩);change C.C0 (M-C.AH (m-i))=i at S;have Q:=C.AG (m-i) (sub_le ..);have N:=C.AG i R;have Y:=C.F7 (M-C.AH (m-i)) (sub_le ..) (Z _ Q.1 Q.2);rw[S]at Y;omega
lemma Rn{h V m}(U:0<h)(C:AS (2*h-1) V m)(Z:∀x,x<=2*h-1->V x->V (2*h-1-x)):∃k>0,m=2*k-1:=by have Y:=C.Hj Z (i:=m/2) (by lia);have X:=(C.AG (m/2) (by lia)).1;by_cases IW:m%2=0;{rw[show m-m/2=m/2 by lia]at Y;lia};{exact⟨(m+1)/2,by lia,by lia⟩}
def Br(m:vK)(v:AF)(i:vK):zC:=if i=0\/m<=i then zH else v i
lemma G2(m:vK)(v:AF):Bl m v (Br m v):=⟨λ i Z Y=>by simp[Br,show¬(i=0\/m<=i)by omega]⟩
lemma LV{h V k u}(X:AX h u)(C:AS (2*h-1) V (2*k-1))(Z:∀x,x<=2*h-1->V x->V (2*h-1-x)):AX k (Br (2*k-1) (u∘C.AH)):=by refine⟨by simp[Br],by simp[Br],?_⟩;intro x R U;have T:=C.BG 0 x R U.le;have AW:=C.BG x (2*k-1) U tW;have S:=(C.AG (2*k-1) tW).1;have Y:=X.AZ (C.AH x) (by omega) (by omega);have DR:=C.Hj Z U.le;simp only[Br,tH (show¬(x=0\/2*k-1<=x)by omega),tH (show¬(2*k-1-x=0\/2*k-1<=2*k-1-x)by omega),jM,DR,Y]
lemma NH{M V m}(C:AS M V m)(Z:∀x,x<=M->V x->V (M-x)){e}(Y:AR m e):Bm C.AH (A0 m e)=A0 M (Bm C.AH e):=y2 (C.Hj Z Y.2) (C.Hj Z (Y.1.le.trans Y.2))
lemma Xw{M V m u}(C:AS M V m)(Z:∀x,x<=M->V x->V (M-x))(A:Bh M u V):(∀e,e∈A.AA->A0 M e∈A.AA)↔BW (C.A3 A):=by constructor;{rintro U a b⟨R,S⟩;refine⟨Em R,?_⟩;change Bm C.AH (A0 m (a,b))∈A.AA;rw[C.NH Z R];exact U _ S};{intro U e S;obtain⟨v,Y,X⟩:=A.AG _ S;let f:=Bm C.C0 e;have Q:=C.KB v Y X;have Au:=C.HY v Y X;have mem:f∈(C.A3 A).AA:=⟨Q,by rwa[Au]⟩;have T:=(U f.1 f.2 mem).2;change Bm C.AH (A0 m f)∈A.AA at T;rwa[C.NH Z Q,Au]at T}
end AS
namespace AU
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}
section
variable(S:AU D)(Y:0<h)(Z:AX h u)
include Y
lemma In{s:ι->zC}(X:S.B9 Z s=s){x:vK}(V:x<=2*h-1)(v:CT (2*h-1) u D.BC s x):CT (2*h-1) u D.BC s (2*h-1-x):=by have r:=(S.Hy Y Z s (by omega:x<2*h)).mpr v;rwa[X]at r
end
variable[wU ι]
section
variable(S:AU D)(Z:AX h u)(r:S.Ct Z)(ne:S.B9 Z r.1≠r.1){m:vK}(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m)
include S Z r ne C
def Kb:S.DF Z r≃AJ m (AS.Br m (u∘C.AH)):=by apply Equiv.trans _ ((C.BH u).trans (AS.G2 m (u∘C.AH)).BH);exact⟨xM,λ A=>⟨A,λ h=>(ne h).elim⟩,λ _=>rfl,λ _=>rfl⟩
lemma VD(A B:S.DF Z r):S.GN Z r A B↔As (S.Kb Z r ne C A) (S.Kb Z r ne C B):=(C.Db A.1 B.1).trans ((AS.G2 m (u∘C.AH)).Db _ _)
end
section
variable(S:AU D)(X:0<h)(Z:AX h u)(r:S.Ct Z)(Y:S.B9 Z r.1=r.1){m:vK}(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m)
include S X Z r Y C
def G1:S.DF Z r≃CZ m (AS.Br m (u∘C.AH)):=by let U:=AS.G2 m (u∘C.AH);apply((C.BH u).trans U.BH).subtypeEquiv;intro A;have V:=C.Xw (λ _=>S.In X Z Y) A;exact⟨λ E1=>V.mp (E1 Y),λ E1 _=>V.mpr E1⟩
lemma Pf(A B:S.DF Z r):S.GN Z r A B↔C9 (S.G1 X Z r Y C A) (S.G1 X Z r Y C B):=(C.Db A.1 B.1).trans ((AS.G2 m (u∘C.AH)).Db _ _)
end
end AU
end
section
open AT AN
namespace C_
variable{M:vK}{u:AF}(P:C_ M u)
section
variable{e}(v:AR M e)
include v
lemma rv:AR M (Ag P.AB e):=I2 _ _ v P.AO P.left
lemma uv:AR M (Ag P.Bo e):=I2 _ _ v P.IR P.right
lemma Au:Ag P.Bo (Ag P.AB e)=e:=HB _ _ v P.left
lemma J7:Ag P.AB (Ag P.Bo e)=e:=HB _ _ v P.right
end
lemma Av{e f}(U:AR M e)(T:AR M f):A8 M CQ (Ag P.AB e) (Ag P.AB f)↔A8 M u e f:=by obtain⟨a,b⟩:=e;obtain⟨x,y⟩:=f;change Aw (min _ _) (max _ _) (min _ _) (max _ _)↔_;rw[TQ];have Z:=U.1.le.trans U.2;have Y:=U.2;have X:=T.1.le.trans T.2;have V:=T.2;change a<=M at Z;change b<=M at Y;change x<=M at X;change y<=M at V;simp only[A8,Aw,P.GA _ _ Z X,P.GA _ _ Z V,P.GA _ _ Y X,P.GA _ _ Y V,P.GA _ _ X Z,P.GA _ _ V Z,P.GA _ _ X Y,P.GA _ _ V Y]
def UT(T:AJ M u):Ba M:=T.M8 (Ag P.AB) (λ v=>P.rv v) (λ v=>⟨_,P.uv v,P.J7 v⟩) (λ Z Y=>P.Av Z Y)
lemma LN{e}(v:AR M e):BA M u e↔BA M CQ (Ag P.AB e):=by refine⟨λ b=>⟨P.rv v,?_⟩,λ b=>⟨v,?_⟩⟩;{intro f Z;rw[<-P.J7 Z];exact(P.Av v (P.uv Z)).not.mpr (b.2 _ (P.uv Z))};{intro f Z;exact(P.Av v Z).not.mp (b.2 _ (P.rv Z))}
lemma JCD(T:AJ M u):(AK (P.UT T)).card=(AK T).card:=by(have e:AK (P.UT T)=(AK T).image (Ag P.AB):=by ext f;simp only[Ao,kQ];rfl);rw[e,w5];intro a m b k Z;have Y:=P.Au (T.AG a ((Ao T _).mp m));have X:=P.Au (T.AG b ((Ao T _).mp k));exact Y.symm.trans ((x5 _ Z).trans X)
include P in
lemma JCZ:(CD M CQ).card=(CD M u).card:=by(have e:CD M CQ=(CD M u).image (Ag P.AB):=by ext f;simp only[kQ,Fu];constructor;{intro b;exact⟨_,(P.LN (P.uv b.1)).mpr ((P.J7 b.1).symm▸b),P.J7 b.1⟩};{rintro⟨e,b,rfl⟩;exact(P.LN b.1).mp b});rw[e,w5];intro a m b k Z;have Y:=P.Au ((Fu a).mp m).1;have X:=P.Au ((Fu b).mp k).1;exact Y.symm.trans ((x5 _ Z).trans X)
end C_
lemma Kq{m u}(T:AJ (m+1) u):(AK T).card=2*m+1:=(C_.JCD (E4 _ _) T).symm.trans (QQ _ _)
lemma JB8{M:vK}(u:AF)(Z:2<=M):(CD M u).card=M+1:=by rw[<-C_.JCZ (E4 M u)];apply Ro M M 1 Z;intro a b;rw[Fu];constructor;{intro h;have j:=(E6 h.1.1 h.1.2).mp h;have v:=h.1;change a<b/\b<=M at v;lia};{intro h;exact(E6 (by lia) (by lia)).mpr (by lia)}
lemma N_{M u}(T:AJ M u):CD M u⊆AK T:=by intro e Z;obtain⟨v,b⟩:=(Fu e).mp Z;exact(Ao T e).mpr (T.BX e v (λ f Y=>b f (T.AG f Y)))
lemma LB(k:vK)(u:AF)(T:AJ (k+2) u):(AK T\CD (k+2) u).card=k:=by rw[kD (N_ T),Kq,JB8 _ (by omega)];omega
end
section
open AN AT
lemma N5(A B C:wX AQ):(A\C).card<=(A\B).card+(B\C).card:=by(have Z:A\C⊆(A\B)∪(B\C):=by intro e h;rcases kW.mp h with⟨a,c⟩;by_cases b:e∈B;{exact Finset.mem_union_right _ (kW.mpr ⟨b,c⟩)};{exact Finset.mem_union_left _ (kW.mpr ⟨a,b⟩)});exact(w7 Z).trans (Finset.card_union_le ..)
lemma Ta {Y:Type*}(E:Y→wX AQ)(p:vK→Y)(m cap:vK)
  (X:∀i < m,(E (p i) \ E (p (i+1))).card≤cap):
  (E (p 0) \ E (p m)).card≤cap*m:=by
 induction m with
 |zero=>simp
 |succ m V=>
  have Z:=V (λ i U=>X i (by omega))
  exact (N5 _ (E (p m)) _).trans (by rw [Nat.mul_succ];exact Nat.add_le_add Z (X _ (by omega)))
lemma OA{M u}{S T:AJ M u}(a:A1 M u)(f:Dx S T):(AK S\AK T).card<=2:=by obtain⟨q,_,Z⟩:=NB a f;have Y:=((M_ zS q S T).mp Z).1;rw[Y];exact Finset.card_le_two
end
open AN AT
end AL
namespace AN.CX
open Cz AL
section
variable{n:vK}{u:AF}(Z:A1 (2*n+1) u)
include Z
lemma UM(T:@FL n u):∃g:Ad n,(C7 g).Al u=T.1/\∀(a b:Ae n),a<b->(Bf g b a↔CF T.1 (b.1+1) (a.1+1)):=by obtain⟨g,Y⟩:=(H8 n).surjective (CX.Et Z T);refine⟨g,?_,NP Z T Y.symm⟩;simpa only[C7,Bd.Al,Y]using Qp Z T
lemma JCX
    {T U:AJ (2*n+1) u} (Y:BW T) (X:BW U):
    As T U↔y8 Dx T U:=by
  constructor
  · intro path
    obtain ⟨g,R,gi⟩:=UM Z ⟨T,Y⟩
    obtain ⟨w,Q,P⟩:=UM Z ⟨U,X⟩
    have FO:FO (Ap n) g w:=(NK g w).mpr (by
      intro a b S V
      exact (P a b S).mpr (La path (yF S) ((gi a b S).mp V)))
    simpa only [R,Q] using Qz g w Z FO
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ AY O => exact (O AY.1).trans (Jl AY)
end
lemma QF{h u}(Q:0<h)(S:AX h u){T U:AJ (2*h-1) u}(Y:BW T)(X:BW U):As T U↔y8 Dx T U:=by(have Z{M:vK}(R:M=2*(h-1)+1)(V:A1 M u){A B:AJ M u}(a:BW A)(b:BW B):As A B↔y8 Dx A B:=by subst M;exact JCX V a b);exact Z (by omega) S.AZ Y X
end AN.CX
namespace AL
open AN
abbrev Ln (M:ℕ) (u:AF):PartialOrder (AJ M u) where
 le:=As
 le_refl _:=.refl
 le_trans _ _ _:=ReflTransGen.trans
 le_antisymm _ _:=NS
abbrev KA (M:ℕ) (u:AF):PartialOrder (AU.CZ M u) where
 le:=AU.C9
 le_refl _:=.refl
 le_trans _ _ _:=ReflTransGen.trans
 le_antisymm _ _ l r:=Subtype.ext (NS l r)
lemma Vh{M u}{S T V:AJ M u}{q:AV M}(f:Bz q S T)(Z:S.AA∩T.AA⊆V.AA):V=S\/V=T:=by obtain⟨o,g,Q,X⟩:=Gx f;have Y:Gy V o g:=λ x P y O=>Z ⟨JD f X x P y O,JD f.symm X x P y O⟩;rcases Qj V (S.AG _ Q.Ei) (T.AG _ Q.Eu) Y with a|b;{left;symm;apply AJ.CW;intro e U;by_cases R:e∈T.AA;{exact Z ⟨U,R⟩};{exact Im Q U R▸a}};{right;symm;apply AJ.CW;intro e R;by_cases U:e∈S.AA;{exact Z ⟨U,R⟩};{exact Iw Q U R▸b}}
lemma Su{Y:Type*}[yQ Y](r:Y->Y->Prop){x y:Y}(first:x<y->∃z,r x z/\z<=y)(strict:∀z,r x z->x<z)(Z:r x y->∀z,x<z->z<y->wJ):x⋖y↔r x y:=by refine⟨λ c=>?_,λ X=>⟨strict _ X,λ{_}=>Z X _⟩⟩;obtain⟨z,s,le⟩:=first c.1;(obtain rfl:z=y:=by by_contra ne;exact c.2 (strict _ s) (t1 le ne));exact s
lemma VY{M u}(S T:AJ M u):letI:=Ln M u;S⋖T↔Ck S T:=by letI:=Ln M u;apply Su Ck;{intro h;exact h.le.cases_head.resolve_left h.ne};{intro Z f;apply t1 (ReflTransGen.single f);rintro rfl;obtain⟨q,g,_⟩:=f;obtain⟨_,_,c,_⟩:=Gx g;exact c.Gl c.Ei};{rintro⟨q,f,_⟩V Y X;exact(Vh f (λ _ h=>Ez Y.le X.le h.1 h.2)).elim (λ e=>Y.ne e.symm) X.ne}
lemma Pu{h u}(Q:0<h)(Y:AX h u)(S T:AU.CZ (2*h-1) u):letI:=KA (2*h-1) u;S⋖T↔Dx S.1 T.1:=by letI:=KA (2*h-1) u;apply Su (λ A B:AU.CZ (2*h-1) u=>Dx A.1 B.1);{intro lt;have U:=(CX.QF Q Y S.2 T.2).mp lt.le;obtain⟨W,X,By⟩:=U.cases_head.resolve_left (λ e=>lt.ne (xL e));exact⟨⟨W,X.2.1⟩,X,(CX.QF Q Y X.2.1 T.2).mpr By⟩};{intro Z X;apply t1 (show S<=Z from Jl X);rintro rfl;obtain⟨q,N⟩:=(Ii Q Y S.2 S.2).mp X;have R:=(N.1 _).mpr (Cj.mpr (yO rfl));exact R.2 R.1};{intro X V P O;exact(Wu Y.AZ X V.2 (λ _ b=>Ez P.le O.le b.1 b.2)).elim (λ e=>P.ne (xL e.symm)) (λ e=>O.ne (xL e))}
end AL
namespace AL.Ci
section
open AT AS
def Dl(n:vK)(u:AF):wX AQ:=(HF (n+2)).toFinset\CD (n+2) u
abbrev Hf(n:vK):={d:AQ//d.1+2<=d.2/\d.2<=n+2/\d.2-d.1<=n+1}
lemma Qg{n}(d:AQ)(v:AR (n+2) d):¬BA (n+2) CQ d↔d.1+2<=d.2/\d.2<=n+2/\d.2-d.1<=n+1:=by rcases d with⟨x,y⟩;change x<y/\y<=n+2 at v;rw[E6 v.1 v.2];dsimp;omega
lemma LW{n u}(d:AQ):d∈Dl n u↔AR (n+2) d/\¬BA (n+2) u d:=by simp only[Dl,kW,vG,Hn,Fu]
def Gn{n u}(P:C_ (n+2) u):↥(Dl n u)≃Hf n where
 toFun d:=by have h:=(LW _).mp d.2;exact⟨Ag P.AB d.1,(Qg _ (P.rv h.1)).mp ((P.LN h.1).not.mp h.2)⟩
 invFun e:=by have v:AR (n+2) e.1:=⟨by have:=e.2.1;omega,e.2.2.1⟩;have Y:=P.uv v;refine⟨Ag P.Bo e.1,(LW _).mpr ⟨Y,?_⟩⟩;intro X;have Z:=(P.LN Y).mp X;rw[P.J7 v]at Z;exact(Qg _ v).mpr e.2 Z
 left_inv d:=xL (P.Au ((LW _).mp d.2).1)
 right_inv e:=xL (P.J7 (show AR (n+2) e.1 from⟨by have:=e.2.1;omega,e.2.2.1⟩))
def E8{n}(d:Hf n)(b:zC):wL n:=if b then⟨d.1.2-d.1.1-2,by have:=d.2;omega⟩else⟨n+1-(d.1.2-d.1.1),by have:=d.2;omega⟩
def MH{n}(d:Hf n)(b:zC):wL (n+3):=if b then⟨d.1.1,by have:=d.2;omega⟩else⟨d.1.2,by have:=d.2;omega⟩
def Lh{n}(z:wL n×wL (n+3)):Hf n×zC:=let j:=z.2.1+z.1.1+2;if h:j<n+3 then(⟨(z.2.1,j),by have:=z.1.2;dsimp[j]at*;omega⟩,zS)else(⟨(j-(n+3),z.2.1),by have:=z.1.2;have:=z.2.2;dsimp[j]at*;omega⟩,zH)
def Xq(n:vK):Hf n×zC≃wL n×wL (n+3)where
 toFun z:=(E8 z.1 z.2,MH z.1 z.2)
 invFun:=Lh
 left_inv z:=by rcases z with⟨⟨⟨x,y⟩,h⟩,b⟩;change x+2<=y/\y<=n+2/\y-x<=n+1 at h;(have Y:y+(n+1-(y-x))+2=x+(n+3):=by omega);(have Z:x+(y-x-2)+2=y:=by omega);cases b;{simp only[E8,MH,Lh,zI,tG,Y,x9 (show¬x+(n+3)<n+3 by omega),Nat.add_sub_cancel_right]};{simp only[E8,MH,Lh,tJ,Z,tA (show y<n+3 by omega)]}
 right_inv z:=by rcases z with⟨⟨a,X⟩,⟨s,V⟩⟩;unfold Lh;dsimp only;split_ifs<;>simp only[E8,MH,zI,tG,tJ,y5,Fin.mk.injEq,f1,x2]<;>omega
def Pa{n u}(P:C_ (n+2) u):↥(Dl n u)×zC≃wL n×wL (n+3):=((Gn P).prodCongr (wF zC)).trans (Xq n)
lemma Jj{n}(d:Hf n)(b:zC):(E8 d (!b)).1=n-1-(E8 d b).1:=by have h:=d.2;cases b<;>simp only[E8,zQ,zO,zI,tG,tJ]<;>omega
end
section
open AT AS
def Ht(n:vK)(d:AQ)(b:zC):=if b then wY d.1 d.2 else wY 0 d.1∪wY d.2 (n+2)
lemma Tb{n u}(P:C_ (n+2) u){d}(v:AR (n+2) d)(b:zC){x}(Y:x<=n+2):A_ (n+2) u d b x↔P.AB x∈Ht n (Ag P.AB d) b:=by(have Z(i j:vK)(X:i<=n+2)(V:j<=n+2):Aq (n+2) u i<=Aq (n+2) u j↔P.AB i<=P.AB j:=by simpa only[fP]using((P.GA j i V X).not.symm));have l:=v.1.le.trans v.2;have r:=v.2;have U:=P.AO x Y;cases b<;>simp[A_,Ht,Ag,min_le_iff,le_max_iff,tS,max_le_iff,Z d.1 x l Y,Z d.2 x r Y,Z x d.1 Y l,Z x d.2 Y r,U]
lemma V8{n d b x}(v:AR (n+2) d)(m:x∈Ht n d b):x<=n+2:=by have:=v.1;have:=v.2;cases b<;>simp only[Ht,zI,tG,tJ,kZ,kL]at m<;>omega
lemma Z0{n u}(P:C_ (n+2) u){d}(v:AR (n+2) d)(b:zC):(Dr (n+2) (A_ (n+2) u d b)).image P.AB=Ht n (Ag P.AB d) b:=by ext x;constructor;{intro h;obtain⟨y,V,rfl⟩:=kQ.mp h;obtain⟨Z,U⟩:=Cv.mp V;exact(Tb P v b Z).mp U};{intro h;have Y:=V8 (P.rv v) h;have Z:=P.IR x Y;have X:=P.right x Y;exact kQ.mpr ⟨_,Cv.mpr ⟨Z,(Tb P v b Z).mpr (X.symm▸h)⟩,X⟩}
lemma V_{n}(d:Hf n)(b:zC):(Ht n d.1 b).card=(E8 d b).1+3:=by have g:=d.2;(have Z:z6 (wY 0 d.1.1) (wY d.1.2 (n+2)):=by rw[kH];intro x l r;have Y:=(kL.mp l).2;have X:=(kL.mp r).1;omega);cases b<;>simp only[Ht,E8,zI,tG,tJ,kG Z,vW]<;>omega
section
variable{n u}(P:C_ (n+2) u)(d:↥(Dl n u))(b:zC)
include P d b
lemma JAL:(Dr (n+2) (A_ (n+2) u d.1 b)).card=(E8 (Gn P d) b).1+3:=by have v:=((LW _).mp d.2).1;have Z:((Dr (n+2) (A_ (n+2) u d.1 b)).image P.AB).card=(Dr (n+2) (A_ (n+2) u d.1 b)).card:=w5 (λ x Y y X V=>(P.left x (Cv.mp Y).1).symm.trans ((x5 P.Bo V).trans (P.left y (Cv.mp X).1)));rw[<-Z,Z0 P v b];exact V_ (Gn P d) b
def Gp:AS (n+2) (A_ (n+2) u d.1 b) ((E8 (Gn P d) b).1+2):=FY (JAL P d b)
end
end
section
open AT
abbrev At{n u}(d:↥(Dl n u)):={T:AJ (n+2) u//d.1∈T.AA}
lemma BV{n u}(d:↥(Dl n u)):AR (n+2) d.1/\d.1∉CD (n+2) u:=by have p:=kW.mp d.2;exact⟨(Hn _).mp (vG.mp p.1),p.2⟩
lemma No{A B C:Type*}[jE A] [jE B] [jE C]{m}(C0:A×B≃C×wL m)(EY:C->vK):(∑a,∑b,EY (C0 (a,b)).1)=m*∑c,EY c:=by rw[<-jI (f:=λ p:A×B=>EY (C0 p).1),C0.sum_comp (λ p:C×wL m=>EY p.1),jI,k1];simp
section
variable{n u}(P:C_ (n+2) u)(d:↥(Dl n u))(b:zC)
include P d b
abbrev FG:=E8 (Gn P d) b
abbrev M9:=u∘(Gp P d b).AH
abbrev PL:=AJ ((FG P d b).1+2) (M9 P d b)
def Nn:At d ≃ PL P d b×PL P d (!b):=by
 let E:=MK (u:=u) d.1 (BV d).1
 cases b with
 |true=>exact E.trans (((Gp P d zS).BH u).prodCongr ((Gp P d zH).BH u))
 |false=>
  exact (E.trans (Equiv.prodComm _ _)).trans
   (((Gp P d zH).BH u).prodCongr ((Gp P d zS).BH u))
end
lemma Wn(n:vK):2*n*x4 (n+1)=(n+3)*∑i:wL n,x4 (i.1+1)*x4 (n-i.1):=by(have split:x4 (n+2)=x4 (n+1)+x4 (n+1)+∑i:wL n,x4 (i.1+1)*x4 (n-i.1):=by rw[catalan_succ (n+1),Fin.sum_univ_succ,wQ];simp[Fin.val_last,Fin.val_succ,vM,Nat.add_left_comm,vL]);have h:=Nat.succ_mul_centralBinom_succ (n+1);rw[<-f0,<-f0]at h;(have Z:(n+3)*x4 (n+2)=2*(2*n+3)*x4 (n+1):=by apply qI (by omega:0<n+2);convert h using 1<;>ring);rw[split]at Z;linarith
lemma Qf {α β:Type*} [wU α] (D:wX β) (S:α→wX β)
    (P:↥D→α→Prop) (Z:∀ x,S x⊆D) (mem:∀ d x,P d x↔d.1∈S x)
    (k:vK) (CB:∀ x,(S x).card=k):
    (∑ d:↥D,vV {x // P d x})=k*vV α:=by
  let E:((x:α)×↥(S x)) ≃ ((d:↥D)×{x // P d x}):=
    { toFun:=λ ⟨x,e⟩=>⟨⟨e.1,Z x e.2⟩,⟨x,(mem _ _).mpr e.2⟩⟩
      invFun:=λ ⟨d,x⟩=>⟨x.1,⟨d.1,(mem _ _).mp x.2⟩⟩
      left_inv:=λ _=>rfl
      right_inv:=λ _=>rfl }
  letI:=jH α
  have e:=(vY E).symm
  rw [v6,v6] at e
  simpa [vZ,CB,q4] using e
lemma T6{n u}(T:AJ (n+2) u):AK T\CD (n+2) u⊆Dl n u:=by intro e h;obtain⟨Z,Y⟩:=kW.mp h;exact kW.mpr ⟨vG.mpr ((Hn _).mpr (T.AG _ ((Ao T _).mp Z))),Y⟩
lemma JBP(n:vK)(u:AF):n*vV (AJ (n+2) u)=∑d:↥(Dl n u),vV {T:AJ (n+2) u//d.1∈T.AA}:=by let _:=EJ (n+2) u;symm;apply Qf _ _ _ T6 _ _ (LB n u);intro d T;simp[Ao,(kW.mp d.2).2]
lemma My{M}(u:AF)(S:M<=2):vV (AJ M u)=1:=by let _:yN (AJ M u):=⟨AN.I6 u id (λ _ h _=>h) (λ _ _ _ _ _ _ e=>e)⟩;let _:xK (AJ M u):=⟨λ T U=>AJ.CW (by rintro⟨a,b⟩h;obtain⟨Y,Z⟩:=T.AG _ h;apply U.BX _ ⟨Y,Z⟩;rintro⟨x,y⟩e;obtain⟨V,X⟩:=U.AG _ e;rw[Ff u Y Z V X];change b<=M at Z;change y<=M at X;omega)⟩;exact Nat.card_unique
lemma K8 (n:vK)(u:AF):vV (AJ (n+2) u)=x4 (n+1):=by
 letI:∀m v,wU (AJ m v):=EJ
 induction n using Nat.caseStrongRecOn generalizing u with
 |zero=>rw [yJ,yJ,catalan_one];exact My u (by decide:2≤2)
 |ind m X=>
  let n:=m+1
  let P:=E4 (n+2) u
  let f (a:wL n):=x4 (a.1+1)*x4 (n-a.1)
  have Y (d:↥(Dl n u))(b:zC):vV (At d)=f (FG P d b):=by
   rw [vY (Nn P d b),v5]
   rw [X _ (by have:=(FG P d b).2;lia),X _ (by have:=(FG P d (!b)).2;lia)]
   simp only [f,FG,Jj]
   congr 2
   have:=(E8 (Gn P d) b).2
   lia
  have e:=No (Pa P) f
  change (∑d:↥(Dl n u),∑b:zC,f (FG P d b))=_ at e
  simp_rw [←Y] at e
  simp only [k9,Finset.card_univ,Fintype.card_bool,fQ,←k1,←JBP] at e
  have Z:=Wn n
  change 2*n*x4 (n+1)=(n+3)*∑a:wL n,f a at Z
  exact qI (by dsimp [n];lia:0<2*n) (by simpa [q3] using e.trans Z.symm)
end
end AL.Ci
namespace AL
lemma Na (n:vK)(u:AF):vV (AJ (n+1) u)=x4 n:=by
 cases n with
 |zero=>rw [yJ,catalan_zero];exact Ci.My u (by decide:1≤2)
 |succ n=>exact Ci.K8 n u
end AL
namespace AT
section
open AL
def Cq(r:vK)(Z:zC):=if Z then 2*r+1 else r+2
def FE(r:vK)(Z:zC)(d:vK)(i:vK):=let Y:=if Z then H0 ((vJ r).map λ j=>if d.testBit j then j+1 else 2*r-j)else 2*d;Y.testBit i
end
section
def S4 (M:vK) (c:zC) (Z:jU vK):jU DP:=
 let Y:=λ a b=>DQ M c (min a b,max a b)
 let rec tris:vK→jU vK→jU DP
  | 0,_ => [∅]
  | _+1,[] => [∅]
  | n+1,x::xs =>
   if xs.length < 2 then [∅] else
    let y:=xs.getLastD 0
    (vJ (xs.length-1)).flatMap λ k =>
     let z:=xs.getD k 0
     let EZ:=Y x z ∪ Y z y ∪ Y x y
     let right:=tris n (xs.drop k)
     (tris n (x::xs.take (k+1))).flatMap λ l =>
      right.map λ h=>l∪h∪EZ
 tris Z.length Z
def XO (r:vK) (c:zC) (u:AF):jU DP:=
 let M:=Cq r c
 let Z:=(vJ (M-1)).map (·+1)
 let Y:=[0] ++ Z.filter (λ x=>!u x) ++ [M] ++ (Z.filter u).reverse
 let V:=if c then
  (vJ (r+1)).flatMap λ i=>S4 M c ((Y.drop i).take (r+2))
  else S4 M c Y
 let y:vK→ℤ:=λ j => if u j then (j*(M-j):vK) else -((j*(M-j):vK):ℤ)
 let X:=V.map λ E=>(E,E.sum λ e=>((y e.2-y e.1)*2520) / (e.2-e.1:ℤ))
 let rec insert (p:DP×ℤ):jU (DP×ℤ)→jU (DP×ℤ)
  | [] => [p]
  | q::qs => if p.2≤q.2 then p::q::qs else q::insert p qs
 (X.foldr insert []).map y3
open AL AN
lemma JCK{V:jU DP}{M u c}(X:V.Nodup)(Y:∀k∈V,IY M u c k)(CB:vV (A9 M u c)=V.length):Fp V M u c:=by let f(i:wL V.length):A9 M u c:=Tt (Y V[i] (j0 _));have Z(i:wL V.length):AK (f i).1=V[i]:=XU _;have inj:jK f:=λ i j S=>wM (X.getElem_inj_iff.mp ((Z i).symm.trans ((x5 (λ T:A9 M u c=>AK T.1) S).trans (Z j))));letI:=EJ M u;(haveI:wU (A9 M u c):=by unfold A9;infer_instance);letI:=jH (A9 M u c);have Dv:=((jF f).mpr ⟨inj,by simpa[vZ]using CB.symm⟩).2;refine⟨X,λ k=>⟨λ R=>?_,?_⟩⟩;{obtain⟨i,U,BS⟩:=List.mem_iff_getElem.mp R;exact⟨f ⟨i,U⟩,BS.symm.trans (Z ⟨i,U⟩).symm⟩};{rintro⟨T,rfl⟩;obtain⟨i,rfl⟩:=Dv T;rw[Z];exact j0 _}
def Bs(r:vK)(c:zC):=if c then(2*r).choose r else x4 (r+1)
def MV(r:vK)(u:AF):Prop:=u 0=zH/\u (2*r+1)=zH/\∀i:wL (2*r+1),(0< i.1)->u (2*r+1-i.1)=!(u i.1)
instance{r u}:z3 (MV r u):=by unfold MV;infer_instance
def El{M u}:A9 M u zH≃AJ M u:=⟨xM,λ x=>⟨x,by intro h;contradiction⟩,λ _=>rfl,λ _=>rfl⟩
end
def Qh(r:vK)(Z:zC):=if Z then 2^r else 2^(r+1)
section
open AL
def Ho(M:vK)(u v:AF):=∀k,0<k->k<M->u k=v k
lemma Ur{M u v}(Z:Ho M u v){e f:AQ}(Y:AR M e)(X:AR M f):A8 M u e f↔A8 M v e f:=by exact Bl.Eo ⟨Z⟩ Y X
lemma Fp.Cd{M u v c V}(h:Fp V M u c)(Z:Ho M u v):Fp V M v c:=by(have Y{a b:AF}(D:Bl M a b){k}(w:∃T:A9 M a c,k=AK T.1):∃T:A9 M b c,k=AK T.1:=by obtain⟨T,rfl⟩:=w;refine⟨⟨D.Cd T.1,T.2⟩,?_⟩;ext e;simp only[Ao];rfl);exact⟨h.1,λ k=>(h.2 k).trans ⟨Y ⟨Z⟩,Y ⟨λ x l r=>(Z x l r).symm⟩⟩⟩
lemma ZH{M u v c}(Z:Ho M u v):HZ M u c=HZ M v c:=by unfold HZ;apply j7;intro q _;have Y:=q.ai;have X:=q.ij;have V:=q.jc;have U:=q.AO;simp[IZ,A6,Az,AV.r,AV.s,Z q.i (by lia) (by lia),Z q.j (by lia) (by lia)]
lemma JBC{M u v}(Z:Ho M u v):CD M u=CD M v:=by ext e;rw[Fu,Fu];apply x0;intro Y;exact tF λ f=>tF λ X=>(Ur Z Y X).not
def MS(k:vK)(u:AF):wL (2^k):=⟨H0 ((vJ k).filter λ j=>u (j+1))%2^k,Nat.mod_lt _ (by positivity)⟩
lemma S6{k}(u:AF){j}(Z:j<k):(MS k u).1.testBit j=u (j+1):=by apply zF.mpr;simp[MS,Nat.testBit_mod_two_pow,Z]
end
section
open AL AN
def B8{M u c}(x y:A9 M u c):=As x.1 y.1
abbrev GV(M:vK)(u:AF)(c:zC):yQ (A9 M u c):=by letI:=Ln M u;exact yR (λ x:A9 M u c=>x.1) xN
lemma RF{α β:Type*}[yQ α] [yQ β](e:α≃β)(le:∀x y,x<=y↔e x<=e y)(x y:α):x⋖y↔e x⋖e y:=by exact(x3 (⟨e,λ{a b}=>(le a b).symm⟩:α≃o β)).symm
def D4{M u}:A9 M u zS≃AU.CZ M u:=wG λ T=>⟨λ h a b Z=>h rfl (a,b) Z,λ h _ e m=>h e.1 e.2 m⟩
lemma RE{M u}(X Y:A9 M u zH):letI:=GV M u zH;K0 X Y↔X⋖Y:=by letI:=GV M u zH;letI:=Ln M u;exact(Ju X.1 Y.1).symm.trans ((VY X.1 Y.1).symm.trans (RF El (λ _ _=>jR) X Y).symm)
lemma R4{h u}(V:0<h)(Z:AX h u)(X Y:A9 (2*h-1) u zS):letI:=GV (2*h-1) u zS;K0 X Y↔X⋖Y:=by letI:=GV (2*h-1) u zS;letI:=KA (2*h-1) u;let E:=D4 (M:=2*h-1) (u:=u);exact(Ii V Z (E X).2 (E Y).2).symm.trans ((Pu V Z (E X) (E Y)).symm.trans (RF E (λ _ _=>jR) X Y).symm)
lemma Wq {M u c}(Z:c=zS→∃z>0,M=2*z-1∧AX z u)
  (X Y:A9 M u c):letI:=GV M u c;X ⋖ Y→K0 X Y:=by
 cases c with
 |false=>exact (RE X Y).mpr
 |true=>
  obtain ⟨z,U,rfl,V⟩:=Z rfl
  exact (R4 U V X Y).mpr
lemma QG {M u c} [wU (A9 M u c)]
  (V:letI:=GV M u c;∀x y:A9 M u c,K0 x y↔x ⋖ y)
  {X Y:A9 M u c}(ne:X≠Y)(U:B8 X Y):
  ∃(m:vK) (F:vK→A9 M u c) (Q:vK→AV M),F 0=X∧F m=Y∧
   ∀i < m,Bg c (Q i) (F i).1 (F (i+1)).1:=by
 letI:=GV M u c
 letI:=LocallyFiniteOrder.ofFiniteIcc (λ a b:A9 M u c=>Set.toFinite (Set.Icc a b))
 have chain:=lt_iff_transGen_covBy.mp ((show X≤Y from U).lt_of_ne ne)
 clear ne U
 induction chain using Relation.TransGen.head_induction_on with
 |@single A e=>
  obtain ⟨q,AY⟩:=(V _ _).mpr e
  refine ⟨1,λ i=>if i=0 then A else Y,λ _=>q,by simp,by simp,?_⟩
  intro i T
  obtain rfl:i=0:=by omega
  simpa using AY
 |@head A B edge _ ih=>
  obtain ⟨q,AY⟩:=(V _ _).mpr edge
  obtain ⟨m,F,Q,S,R,Z⟩:=ih
  refine ⟨m+1,(λ i=>Nat.casesOn i A F),
   (λ i=>Nat.casesOn i q Q),rfl,R,?_⟩
  intro i T
  cases i with
  |zero=>change Bg c q A.1 (F 0).1;rwa [S]
  |succ i=>exact Z i (by omega)
end
open AL AN
def FD{M u c}(p:vK)(X Y:A9 M u c):=∃q,p∈Bc c q/\Bg c q X.1 Y.1
end AT
namespace AL
open AN AT
section
variable{u}(Z:AX 2 u)
include Z
lemma Y8:u 1≠u 2:=by have Y:=Z.AZ 1 (by decide) (by decide);change u 2=!(u 1)at Y;rw[Y];cases u 1<;>decide
lemma Ui{e}(v:AR 3 e):A0 3 e=e\/BA 3 u e:=by obtain⟨a,b⟩:=e;by_cases Y:A0 3 (a,b)=(a,b);{exact yO Y};right;refine⟨v,?_⟩;rintro⟨x,y⟩S Av;have Q:a<b:=v.1;have P:b<=3:=v.2;have O:x<y:=S.1;have N:y<=3:=S.2;(have X{i j k l}(c:A8 3 u (i,j) (k,l)):i≠k/\i≠l/\j≠k/\j≠l:=by unfold A8 Aw at c;refine⟨?_,?_,?_,?_⟩<;>rintro rfl<;>dsimp at c<;>omega);have V:=X Av;let q:AV 3:=⟨0,1,2,3,by decide,by decide,by decide,by decide⟩;obtain⟨T,R,_⟩:=Ja u q;change¬A8 3 u (0,1) (2,3)at T;change A8 3 u (0,2) (1,3)↔u 1=u 2 at R;have U:¬A8 3 u (0,2) (1,3):=λ h=>Y8 Z (R.mp h);(have cases:((a=0/\b=1/\x=2/\y=3)\/(a=2/\b=3/\x=0/\y=1))\/((a=0/\b=2/\x=1/\y=3)\/(a=1/\b=3/\x=0/\y=2))\/((a=0/\b=3)\/(a=1/\b=2)):=by omega);rcases cases with(⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩);{exact T Av};{exact T (Dk Av)};{exact U Av};{exact U (Dk Av)};{exact Y rfl};{exact Y rfl}
lemma Q5(T:AJ 3 u):BW T:=by intro a b Y;change A0 3 (a,b)∈T.AA;have X:=Em (T.AG _ Y);rcases Ui Z X with f|bd;{rw[CP (T.AG _ Y)]at f;rwa[<-f]};{exact T.BX _ X (λ f V=>bd.2 _ (T.AG _ V))}
end
end AL
namespace AT
open AL AN
lemma Js(M:vK)(u:AF)(c:zC):wU (A9 M u c):=by letI:=EJ M u;unfold A9;infer_instance
end AT
namespace AL
open AT AN
lemma AS.S0{M V m}(C:AS M V m)(q:AV m)(u:AF):AS.Bm C.AH (A6 (u∘C.AH) q)=A6 u (C.D_ q)/\AS.Bm C.AH (Az (u∘C.AH) q)=Az u (C.D_ q):=by dsimp[A6,Az,AS.D_,AV.r,AV.s,AS.Bm,Function.comp_def];split_ifs<;>exact⟨rfl,rfl⟩
lemma QA{ι M u}{D:CV ι M u}{s:ι->zC}{m}(C:AS M (CT M u D.BC s) m)(X Y:D.At){e}(Ch:JU (C.A3 (D.A3 X s)) (C.A3 (D.A3 Y s)) e):JU X.1 Y.1 (AS.Bm C.AH e):=⟨Ch.1.2.1,λ Z=>Ch.2 ⟨Ch.1.1,Z,Ch.1.2.2⟩⟩
lemma Vl{ι h m u}{D:CV ι (2*h-1) u}{s:ι->zC}(C:AS (2*h-1) (CT (2*h-1) u D.BC s) m)(T:0<h)(U:AX h u){X Y:D.At}{q:AV m}{r:AV (2*h-1)}{c:zC}(S:BW X.1)(R:BW Y.1)(Q:Bg zS r X.1 Y.1)(Z:Bg c q (C.A3 (D.A3 X s)) (C.A3 (D.A3 Y s))):Bc zS r=Bc zS (C.D_ q):=by(have V(e:AQ):e∈DQ m c e:=by cases c<;>simp[DQ]);have C2:=QA C X Y ((Z.1 _).mpr (V (A6 (u∘C.AH) q)));have F_:=QA C Y X ((Z.2 _).mpr (V (Az (u∘C.AH) q)));rw[(C.S0 q u).1]at C2;rw[(C.S0 q u).2]at F_;exact(V2 T U S R Q C2 F_).symm
end AL
namespace AL.AU
open AN
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
abbrev HL (S:AU D) (Z:AX h u) (r:S.Ct Z):
  PartialOrder (S.DF Z r) where
 le:=S.GN Z r
 le_refl _:=.refl
 le_trans _ _ _:=ReflTransGen.trans
 le_antisymm _ _ l r:=Subtype.ext (Ha l r)
abbrev PD(D:CV ι (2*h-1) u):yQ (DG D):=by letI:=KA (2*h-1) u;exact yR B5 (λ _ _ Z=>xL (xL (x5 (λ W:CZ (2*h-1) u=>W.1) Z)))
section
variable(S:AU D)(U:0<h)(V:AX h u)
include S U V
def YK:letI:=PD D;letI:=S.HL V;DG D≃o(∀r,S.DF V r):=by letI:=PD D;letI:=S.HL V;exact⟨S.Cm U V,by intro x y;exact(S.KE U V x y).symm⟩
lemma Vz(X Y:DG D)(R:Dx X.1.1 Y.1.1):letI:=S.HL V;∃r,S.Cm U V X r⋖S.Cm U V Y r/\∀t,t≠r->S.Cm U V X t=S.Cm U V Y t:=by letI:=KA (2*h-1) u;letI:=PD D;letI:=S.HL V;have T:B5 X⋖B5 Y:=(Pu U V _ _).mpr R;have Q:X⋖Y:=⟨T.lt,λ Z P O=>T.2 P O⟩;exact Pi.covBy_iff.mp ((x3 (S.YK U V)).mpr Q)
end
end AL.AU
namespace AL
section
open AN AT
lemma Bl.ZE{m u v}(c:Bl m u v)(q:AV m):A6 u q=A6 v q/\Az u q=Az v q:=by have a:=q.ai;have i:=q.ij;have j:=q.jc;have t:=q.AO;simp only[A6,Az,AV.r,AV.s,c.BV q.i (by lia) (by lia),c.BV q.j (by lia) (by lia),and_self]
lemma Bl.JA4{m u v}(D:Bl m u v){q:AV m}{c}(X Y:AJ m u):Bg c q (D.Cd X) (D.Cd Y)↔Bg c q X Y:=by have z:=D.ZE q;unfold Bg;rw[z.1,z.2];rfl
namespace AU
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
def Jw(S:AU D)(Z:AX h u)(r:S.Ct Z):zC:=by exact decide (S.B9 Z r.1=r.1)
end AU
end
open AN AT
section
variable{α:Type*}{R:α->α->Prop}
lemma Hx {p:vK→α}{m}(AY:∀i < m,R (p i) (p (i+1)))
  {i j}(Z:i≤j)(X:j≤ m):y8 R (p i) (p j):=by
 induction j,Z using qV with
 |base=>exact .refl
 |succ j h Y=>exact (Y (by omega)).tail (AY j (by omega))
lemma ZF[Std.Refl R] [IsTrans α R]{p:vK->α}{m i j}(AY:∀z< m,R (p z) (p (z+1)))(Z:i<=j)(Y:j<=m):R (p i) (p j):=by simpa only[Relation.reflTransGen_eq_self]using Hx AY Z Y
end
lemma L9{M u m i j}{p:vK->AJ M u}(AY:∀z< m,Dx (p z) (p (z+1)))(Z:i<=j)(Y:j<=m):As (p i) (p j):=ZF (λ z X=>Jl (AY z X)) Z Y
lemma RD{S:Type*}{R:S->Type*}[∀r,yQ (R r)]{m}(F:vK->(r:S)->R r)(U:0< m){P:vK->S->Prop}(AY:∀i< m,∃r,P i r/\F i r<F (i+1) r)(V:∀i j,i<=j->j<=m->∀r,F i r<=F j r)(Y:∀⦃a⦄,F 0 a≠F m a->∀⦃b⦄,F 0 b≠F m b->a=b):∃r,(∀i< m,P i r)/\F 0 r≠F m r/\∀t,t≠r->F 0 t=F m t:=by have Am{i r}(T:i< m)(h:F i r<F (i+1) r):F 0 r≠F m r:=λ Q=>h.not_ge ((V (i+1) m (by omega) tW r).trans (Q▸V 0 i (by omega) T.le r));obtain⟨r,_,X⟩:=AY 0 U;have Z:=Am U X;refine⟨r,λ i T=>?_,Z,λ t ne=>zU (λ d=>ne (Y d Z))⟩;obtain⟨t,O,X⟩:=AY i T;exact Y (Am T X) Z▸O
namespace AU
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
lemma Vs(S:AU D)(T:0<h)(Z:AX h u){m}(Y:0< m)(p:vK->DG D)(Bk:∀i< m,Dx (p i).1.1 (p (i+1)).1.1)(R:(B5 (p 0),B5 (p m))∈Ac C9):letI:=S.HL Z;let E:=S.Cm T Z;∃r,(E (p 0) r,E (p m) r)∈Ac (S.GN Z r)/\(∀i< m,E (p i) r⋖E (p (i+1)) r)/\E (p 0) r≠E (p m) r/\∀t,t≠r->E (p 0) t=E (p m) t:=by letI:=S.HL Z;let E:=S.Cm T Z;(have Q(i j:vK)(N:i<=j)(M:j<=m)(r):E (p i) r<=E (p j) r:=by exact(S.KE T Z _ _).mp (L9 (p:=λ i=>(p i).1.1) Bk N M) r);obtain⟨V,X⟩:=(S.OY T Z _ _).mp R;have AY i(O:i< m):=S.Vz T Z _ _ (Bk i O);obtain⟨r,U,ne,By⟩:=RD (λ i=>E (p i)) Y (P:=λ i r=>E (p i) r⋖E (p (i+1)) r) (λ i O=>by obtain⟨t,c,_⟩:=AY i O;exact⟨t,c,c.lt⟩) Q X;exact⟨r,V r,U,ne,By⟩
end AU
section
variable{h u}{p:vK->AU.CZ (2*h-1) u}{m}(Bk:∀i< m,Dx (p i).1 (p (i+1)).1)
include Bk
def FF(i:vK):AU.DG (FT (p 0).1 (p m).1):=by let j:=min i m;have left:=L9 (p:=λ i=>(p i).1) Bk (show 0<=j by omega) (show j<=m from q1 ..);have right:=L9 (p:=λ i=>(p i).1) Bk (show j<=m from q1 ..) tW;exact⟨⟨(p j).1,λ c=>Ez left right c.2.1 c.2.2⟩,(p j).2⟩
lemma GJ{i}(Z:i<=m):(FF Bk i).1.1=(p i).1:=by change(p (min i m)).1=(p i).1;rw[fG Z]
end
lemma XL{h u}(Y:0<h)(Z:AX h u){m}(X:0< m){p:vK->AU.CZ (2*h-1) u}(Bk:∀i< m,Dx (p i).1 (p (i+1)).1)(V:(p 0,p m)∈Ac AU.C9):let S:=NU (p 0) (p m);letI:=S.HL Z;let E:=S.Cm Y Z;∃r,(E (FF Bk 0) r,E (FF Bk m) r)∈Ac (S.GN Z r)/\(∀i< m,E (FF Bk i) r⋖E (FF Bk (i+1)) r)/\E (FF Bk 0) r≠E (FF Bk m) r/\∀t,t≠r->E (FF Bk 0) t=E (FF Bk m) t:=by let S:=NU (p 0) (p m);apply S.Vs Y Z X (FF Bk);{intro i U;rw[GJ Bk (by omega:i<=m),GJ Bk (by omega:i+1<=m)];exact Bk i U};{have l:AU.B5 (FF Bk 0)=p 0:=xL (GJ Bk (by omega));have r:AU.B5 (FF Bk m)=p m:=xL (GJ Bk tW);rwa[l,r]}
end AL
namespace AT
open AL AN
section
variable{M u c}{F:vK->A9 M u c}{Q:vK->AV M}
lemma XN(e:∀i<2,Bg c (Q i) (F i).1 (F (i+1)).1):3<M:=by by_contra! CG;(have Y:Q 0=Q 1:=by let x:=Q 0;let y:=Q 1;have a:=x.ai;have b:=x.ij;have d:=x.jc;have f:=x.AO;have g:=y.ai;have j:=y.ij;have l:=y.jc;have z:=y.AO;(have ext{q r:AV M}(a:q.a=r.a)(i:q.i=r.i)(j:q.j=r.j)(c:q.c=r.c):q=r:=by cases q;cases r;dsimp at*;congr);exact ext (q:=x) (r:=y) (by lia) (by lia) (by lia) (by lia));have first:=e 0 (by decide);have Z:=e 1 (by decide);rw[<-Y]at Z;(have mem:A6 u (Q 0)∈DQ M c (A6 u (Q 0)):=by cases c<;>simp[DQ]);exact((first.1 _).mpr mem).2 ((Z.1 _).mpr mem).1
lemma QL{m}(Z:2<=m)(e:∀i< m,Bg c (Q i) (F i).1 (F (i+1)).1):4<=M:=XN (λ i Y=>e i (by omega))
end
end AT
namespace AL.AU
open AT AN
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
def Hu (S:AU D)(X:0 < h)(Z:AX h u)(r:S.Ct Z)
  {m c}(Y:c=zS↔S.B9 Z r.1=r.1)
  (C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m):
  S.DF Z r ≃ A9 m (AS.Br m (u ∘ C.AH)) c:=by
 cases c with
 |false=>exact (S.Kb Z r (λ V=>zK (Y.mpr V)) C).trans El.symm
 |true=>exact (S.G1 X Z r (Y.mp rfl) C).trans D4.symm
section
variable(S:AU D)(Y:0<h)(Z:AX h u)(r:S.Ct Z)
section
variable{m c}(X:c=zS↔S.B9 Z r.1=r.1)(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m)
include X C
lemma QT(A:S.DF Z r):(S.Hu Y Z r X C A).1.AA=(C.A3 A.1).AA:=by cases c<;>rfl
lemma NN(A B:S.DF Z r):S.GN Z r A B↔B8 (S.Hu Y Z r X C A) (S.Hu Y Z r X C B):=by cases c;{exact S.VD Z r (λ V=>zK (X.mpr V)) C A B};{exact S.Pf Y Z r (X.mp rfl) C A B}
end
end
end AL.AU
namespace AT
open AL
lemma PW(r:vK)(c:zC)(u:AF)(R:c=zS->∀k,0<k->k<2*r+1->u (2*r+1-k)=!(u k)):∃d:wL (Qh r c),Ho (Cq r c) (FE r c d.1) u:=by cases c;{let d:=MS (r+1) u;refine⟨d,?_⟩;intro k Q U;obtain⟨j,rfl⟩:=qL (by omega:k≠0);change(2*d.1).testBit (j+1)=u (j+1);(have T:j<r+1:=by change j+1<r+2 at U;omega);rw[show 2*d.1=2^1*d.1 by simp];rw[Nat.testBit_two_pow_mul];simpa using S6 u T};{let d:=MS r u;refine⟨d,?_⟩;intro k Q U;change k<2*r+1 at U;apply zF.mpr;simp only[FE,tJ,OX,vE,vF];have Z(j)(S:j<r):d.1.testBit j=u (j+1):=S6 u S;constructor;{rintro⟨j,S,V⟩;rw[Z j S]at V;split at V;{rename_i Y;exact V▸Y};{rename_i Y;have X:=R rfl (j+1) (by omega) (by omega);rw[show 2*r+1-(j+1)=k by omega]at X;simp[X,zE.mpr Y]}};{intro P;by_cases CG:k<=r;{refine⟨k-1,by omega,?_⟩;rw[Z _ (by omega),show k-1+1=k by omega,P,tI rfl]};{let j:=2*r-k;(have T:j<r:=by dsimp[j];omega);refine⟨j,T,?_⟩;(have V:j+1=2*r+1-k:=by dsimp[j];omega);rw[Z j T,V,R rfl k Q U,P];simp[j];omega}}}
end AT
namespace AL.AU
open AN AT
variable{ι:Type*}{h:vK}{u:AF}{D:CV ι (2*h-1) u}[wU ι]
section
variable(S:AU D)(Z:AX h u)(r:S.Ct Z)
lemma Uq{A B:S.DF Z r}(ne:A≠B):∃m,(AS.Dr (2*h-1) (CT (2*h-1) u D.BC r.1)).card=m+1:=AS.K9 (A:=A.1) (B:=B.1) (ne∘xL)
end
end AL.AU
namespace AT
open AN AL
lemma OV{M u v}(a:Bl M u v)(T U:AJ M u):B3 T U->B3 (a.Cd T) (a.Cd U):=by intro X e V S;obtain⟨Z,b⟩:=X e V S;exact⟨Z,λ d Y=>((a.Eo Z Y).not).mp (b d Y)⟩
end AT
namespace AL
open AN AT
end AL
namespace AL.Cx
open AT AN
lemma NA{M u}(X:3<=M)(S:AJ M u):¬B3 S S:=by intro Bb;let q:AV M:=⟨0,1,2,3,by decide,by decide,by decide,X⟩;have Z(e)(v:AR M e):=S.BX e v (λ f Y Av=>(Bb _ Y Y).2 _ v (Dk Av));have b:=q.FK u;exact S.Aj _ (Z (q.a,q.r u) ⟨b.1.trans b.2.1,b.2.2.2.1⟩) _ (Z (q.i,q.s u) ⟨b.2.2.1,b.2.2.2.2⟩) (q.Av u)
end AL.Cx
namespace AL.Yb
open AE.AT AE.AN AE.AL.DN
end AL.Yb
namespace AT
open AL AN
def BZ(M:vK)(u:AF)(c:zC):xA (A9 M u c×A9 M u c):={z|z.1≠z.2/\z∈Ac B8/\B3 z.1.1 z.2.1}
end AT
namespace AL
section
open AN
variable{h:vK}{u:AF}
lemma AU.TJ{ι}[wU ι]{D:CV ι (2*h-1) u}(S:AU D)(Y:0<h)(Z:AX h u)(s:ι->zC):S.DL Z s\/S.DL Z (S.B9 Z s):=by unfold AU.DL;rw[S.Fi Y Z];exact tX ..
end
open AN
def G4{h}(P:B2 h)(V:vK->Prop):wX vK:=by exact(k2 (2*h)).filter (λ x=>V (P.AB x))
lemma I4{h}(P:B2 h)(V:vK->Prop)(x:vK):x∈G4 P V↔x<2*h/\V (P.AB x):=by simp[G4]
lemma Ph{h}(T:0<h)(P:B2 h)(V:vK->Prop):(G4 P V).card=(AS.Dr (2*h-1) V).card:=by apply w2 (λ x _=>P.AB x);{intro x Y;obtain⟨Z,v⟩:=(I4 P V x).mp Y;exact AS.Cv.mpr ⟨by have:=P.AO x Z;omega,v⟩};{intro x Y y X;exact P.inj _ _ ((I4 _ _ _).mp Y).1 ((I4 _ _ _).mp X).1};{intro y X;obtain⟨Z,v⟩:=AS.Cv.mp X;obtain⟨x,b,U⟩:=P.Dv y (by omega);exact⟨x,(I4 _ _ _).mpr ⟨b,U▸v⟩,U⟩}
end AL
namespace AL.CH
section
open AN
def GI{M u}(X Y:AU.CZ M u):Prop:=∀d∈X.1.AA,A0 M d=d->d∉Y.1.AA
lemma Gr{h}(i:wL h):AR (2*h-1) (CN h i):=by have Z:=i.2;constructor<;>dsimp[CN]<;>omega
lemma Kr{h}(i:wL h):A0 (2*h-1) (CN h i)=CN h i:=by have Z:=i.2;apply y2<;>dsimp[CN,A0]<;>omega
def JW(M:vK)(u:AF)(d:AQ)(v:AR M d):CV xQ M u where
 BC _:=d
 AG _:=v
 Aj _ _:=by unfold A8 Aw;omega
def JBD{M u d}(v:AR M d)(Z:A0 M d=d):AU (JW M u d v)where
 HW:=λ _=>zS
 F1:=id
 IT _:=rfl
 Hs _:=Z.symm
lemma Pj {h u}(Z:AX h u)(i:wL h):let D:=JW (2*h-1) u (CN h i) (Gr i);∃E:AU.DG D ≃ D.CY (λ _=>zS),(∀X,E X=D.A3 X.1 (λ _=>zS))∧∀X Y,AU.C9 (AU.B5 X) (AU.B5 Y)↔Cp (E X) (E Y):=by let D:=JW (2*h-1) u (CN h i) (Gr i);let S:=JBD (u:=u) (Gr i) (Kr i);(have P:0<h:=by have:=i.2;omega);have T (s:xQ→zC)(z:xQ):S.B9 Z s z=!(s z):=Rk Z i (s z);(have R (s t:xQ→zC)(ne:s≠t):S.B9 Z s=t:=by grind only);let r:S.Ct Z:=⟨λ _=>zS,S.N2 Z⟩;(have only (t:S.Ct Z):t=r:=by apply xL;by_contra ne;have Q:=R _ _ ne;have O:=S.Ki P Z t.2 (Q ▸ r.2);exact ne (O.symm.trans Q));(have U (Q:S.B9 Z r.1=r.1):wJ:=by have b:=x7 Q ();rw [T] at b;contradiction);letI:xP (S.Ct Z):=⟨⟨r⟩,only⟩;let V:S.DF Z r ≃ D.CY r.1:=⟨xM,λ A=>⟨A,λ f=>(U f).elim⟩,λ _=>rfl,λ _=>rfl⟩;let E:=((S.Cm P Z).trans (Equiv.piUnique (S.DF Z))).trans V;refine ⟨E,λ _=>rfl,?_⟩;intro X Y;refine (S.KE P Z X Y).trans ?_;constructor;{exact λ N=>N r};{intro p t;obtain rfl:=only t;exact p}
end
open AN
section
variable{h u}(Z:AX h u)
include Z
def Cf(a:wL h)(l:vK):AQ:=let P:=D3 Z;Ak (P.AB a.1) (P.AB (a.1+l))
lemma KP(a:wL h){l}(X:l<=h)(b:zC){x:vK}(V:x<2*h):let P:=(D3 Z).JX a.1 (by have:=a.2;omega);A_ (2*h-1) u (Cf Z a l) b (P.AB x)↔(if b then x<=l else x=0\/l<=x):=by let B:=D3 Z;let z:=DN.A5 (2*h) a.1 x;have U:=a.2;(have Y:z<2*h:=by dsimp[z,DN.A5];split<;>omega);have DH:=OW Z (by omega:a.1<2*h) (by omega:a.1+l<2*h) Y b;(have Gi(j k y:vK):A_ (2*h-1) u (Ak j k) b y↔A_ (2*h-1) u (j,k) b y:=by rcases tX j k with le|le;{simp[Ak,fG le,fE le]};{simp[Ak,fH le,fD le,A_,fF,fC]});refine(Gi _ _ _).trans (DH.trans ?_);cases b<;>simp only[Fn,zI,tJ,tG,fG (qU _ _),fE (qU _ _)]<;>dsimp[z,DN.A5]<;>split_ifs<;>omega
lemma YB(i:wL h):∃a:wL h,Cf Z a h=CN h i:=by let P:=D3 Z;have X:=i.2;obtain⟨x,V,Y⟩:=P.Dv i.1 (by lia);let a:wL h:=⟨if x<h then x else x-h,by split<;>lia⟩;(have j:x=a.1\/x=a.1+h:=by dsimp[a];split_ifs<;>lia);have m:=P.F0 a.1 a.2;refine⟨a,?_⟩;change Ak (P.AB a.1) (P.AB (a.1+h))=(i.1,2*h-1-i.1);rw[m];rcases j with e|e<;>rw[e]at Y;{simp[Y,Ak,fG (by lia:i.1<=2*h-1-i.1),fE (by lia:i.1<=2*h-1-i.1)]};{rw[m]at Y;have U:=P.AO a.1 (by lia);apply y2<;>dsimp[Ak]<;>lia}
lemma R7(i:wL h):(AS.Dr (2*h-1) (CT (2*h-1) u (λ _:xQ=>CN h i) (λ _=>zS))).card=h+1:=by obtain⟨a,X⟩:=YB Z i;have U:=a.2;let B:=(D3 Z).JX a.1 (by lia);let V:=CT (2*h-1) u (λ _:xQ=>CN h i) (λ _=>zS);change(AS.Dr (2*h-1) V).card=_;rw[<-Ph (by lia) B V];(have Y:G4 B V=wY 0 h:=by ext x;rw[I4,kL];constructor;{rintro⟨b,BV⟩;exact⟨zero_le _,(KP Z a tW zS b).mp (X▸BV ())⟩};{rintro⟨_,le⟩;(have b:x<2*h:=by lia);exact⟨b,λ _=>X▸(KP Z a tW zS b).mpr le⟩});rw[Y,vW];lia
lemma Vd(i:wL h){X Y:AU.CZ (2*h-1) u}(Q:CN h i∈X.1.AA)(P:CN h i∈Y.1.AA){e:AQ}(S:e∈X.1.AA)(O:e∉Y.1.AA)(b:zC):@Bx (2*h-1) u (CN h i) b (A0 (2*h-1) e)↔¬@Bx (2*h-1) u (CN h i) b e:=by let M:=2*h-1;let d:=CN h i;(have N:0<h:=by have:=i.2;omega);have R:=X.1.AG _ S;have T:=I_ (X.1.Aj _ Q _ S);have V(p:@Bx M u d zS e)(q:@Bx M u d zH e):wJ:=O ((Nb (Gr i) R p q).symm▸P);have C3:=Nu N Z (Gr i) R (Kr i);cases b;{exact(C3 zS).trans ⟨λ p q=>V p q,λ U=>T.resolve_right U⟩};{exact(C3 zH).trans ⟨λ p q=>V q p,λ U=>T.resolve_left U⟩}
end
end AL.CH
namespace TS
def OU{α β:Type*}(r:α->α->Prop)(s:β->β->Prop)(x y:α×β):=r x.1 y.1/\s x.2 y.2
lemma Vu{α β:Type*}(r:α->α->Prop)(s:β->β->Prop)(R:∀a,r a a)(Q:∀b,s b b)(T:∀{a b},r a b->r b a->a=b)(S:∀{a b},s a b->s b a->a=b)(X Y:α×β):(X,Y)∈Ac (OU r s)↔(((X.1,Y.1)∈Ac r/\X.2=Y.2)\/(X.1=Y.1/\(X.2,Y.2)∈Ac s)):=by rcases X with⟨a,b⟩;rcases Y with⟨c,d⟩;simp only[Ac,xE,Prod.forall,OU];constructor;{grind only};{rintro(⟨⟨P,Z⟩,rfl⟩|⟨rfl,O,Z⟩)<;>constructor;{exact⟨P,Q _⟩};{rintro x z y t⟨N,M⟩⟨L,K⟩⟨J,H⟩⟨G,F⟩;grind[Z x y N L J G,S M K,S H F]};{exact⟨R _,O⟩};{rintro z x t y⟨E,D⟩⟨C,B⟩⟨V,U⟩⟨A,v⟩;grind[Z x y D B U v,T E C,T V A]}}
end TS
namespace AL
open TS
lemma P9{M u d}(T U:AJ M u)(t:d∈T.AA)(v:d∈U.AA):(T,U)∈Ac (As)↔(((BP d zS T t,BP d zS U v)∈Ac (Cp)/\BP d zH T t=BP d zH U v)\/(BP d zS T t=BP d zS U v/\(BP d zH T t,BP d zH U v)∈Ac (Cp))):=by let F:={V:AJ M u//d∈V.AA};let r(X Y:F):=As X.1 Y.1;let X:F:=⟨T,t⟩;let Y:F:=⟨U,v⟩;(have S:(T,U)∈Ac (As)↔(X,Y)∈Ac r:=by constructor;{intro h;exact⟨h.1,λ p q=>h.2 p.1 q.1⟩};{rintro⟨R,Z⟩;refine⟨R,?_⟩;intro p q Q P O N;exact Z ⟨p,Ez Q P t v⟩ ⟨q,Ez O N t v⟩ Q P O N});let E:=MK (u:=u) d (T.AG _ t);let l:=@y8 (Bh M u (A_ M u d zS)) Fy;let s:=@y8 (Bh M u (A_ M u d zH)) Fy;exact S.trans ((C6 (r:=r) (s:=OU l s) E (λ x y=>Lx x.2 y.2) X Y).trans (Vu l s (λ _=> .refl) (λ _=> .refl) (λ p q=>Ha p q) (λ p q=>Ha p q) (E X) (E Y)))
end AL
namespace AL.Ci
open AT AL.AS
def Jf{n u}(T U:AJ (n+2) u):wX AQ:=(AK T\CD (n+2) u)∩AK U
lemma Pg{n u}(T U:AJ (n+2) u):(Jf T U).card=n-(AK T\AK U).card:=by(have Z:(AK T\CD (n+2) u)\AK U=AK T\AK U:=by ext e;simp only[kW];have:=@N_ _ _ U e;tauto);have Y:=kC (AK T\CD (n+2) u) (AK U);rw[Z,LB]at Y;unfold Jf;omega
abbrev EL(n k:vK)(u:AF):={p:AJ (n+2) u×AJ (n+2) u//p∈Ac (As)/\(AK p.1\AK p.2).card=k}
abbrev KV(n k:vK)(u:AF)(d:AQ):={p:EL n k u//d∈Jf p.1.1 p.1.2}
lemma V0(n k:vK)(u:AF):(∑d:↥(Dl n u),vV (KV n k u d.1))=(n-k)*vV (EL n k u):=by let _:=EJ (n+2) u;apply Qf _ (λ p:EL n k u=>Jf p.1.1 p.1.2) _ _ (λ _ _=>jR);{intro p;rw[Pg,p.2.2]};{intro p;exact Finset.Subset.trans Finset.inter_subset_left (T6 _)}
lemma VL{M u d}(T U:AJ M u)(t:d∈T.AA)(v:d∈U.AA)(b:zC)(V:BP d (!b) T t=BP d (!b) U v):T.AA\U.AA=(BP d b T t).AA\(BP d b U v).AA:=by ext e;constructor;{rintro⟨Y,Z⟩;rcases LY t Y b with left|right;{exact⟨⟨Y,left⟩,λ h=>Z h.1⟩};{have X:e∈(BP d (!b) T t).AA:=⟨Y,right⟩;rw[V]at X;exact(Z X.1).elim}};{rintro⟨⟨Y,S⟩,Z⟩;exact⟨Y,λ R=>Z ⟨R,S⟩⟩}
def Ka{M V m u}(C:AS M V m)(A B:Bh M u V):↥(A.AA\B.AA)≃↥((C.A3 A).AA\(C.A3 B).AA)where
 toFun z:=by have h:=A.AG z.1 z.2.1;have Z:=C.HY h.1 h.2.1 h.2.2;refine⟨Bm C.C0 z.1,⟨C.KB h.1 h.2.1 h.2.2,?_⟩,?_⟩;{simpa only[Z]using z.2.1};{intro e;exact z.2.2 (Z▸e.2)}
 invFun z:=⟨Bm C.AH z.1,z.2.1.2,λ h=>z.2.2 ⟨z.2.1.1,h⟩⟩
 left_inv z:=by obtain⟨v,Y,X⟩:=A.AG z.1 z.2.1;exact xL (C.HY v Y X)
 right_inv z:=xL (C.PK z.2.1.1)
lemma Hm{M u}(T U:AJ M u):vV ↥(T.AA\U.AA)=(AK T\AK U).card:=by(have e:T.AA\U.AA=((AK T\AK U:wX AQ):xA AQ):=by ext d;simp only[Set.mem_diff,Finset.mem_coe,kW,Ao]);rw[e,vX,Set.ncard_coe_finset]
lemma Lv{M V m u}(C:AS M V m)(A B:Bh M u V):vV ↥(A.AA\B.AA)=(AK (C.A3 A)\AK (C.A3 B)).card:=(vY (Ka C A B)).trans (Hm _ _)
lemma Mo{M u d m}(T U:AJ M u)(t:d∈T.AA)(v:d∈U.AA)(b:zC)(C:AS M (A_ M u d b) m)(Z:BP d (!b) T t=BP d (!b) U v):(AK T\AK U).card=(AK (C.A3 (BP d b T t))\AK (C.A3 (BP d b U v))).card:=by rw[<-Hm,VL T U t v b Z];exact Lv C _ _
section
variable{M u d k}(T U:AJ M u)(t:d∈T.AA)(v:d∈U.AA)
include T U t v
lemma Ut (m:zC→vK)
    (C:∀ b,AS M (A_ M u d b) (m b)):
    ((T,U)∈Ac (As)∧
      (AK T \ AK U).card=k)↔
    ∃ b:zC,BP d (!b) T t=BP d (!b) U v∧
      ((C b).A3 (BP d b T t),(C b).A3 (BP d b U v))∈
        Ac (As)∧
      (AK ((C b).A3 (BP d b T t)) \
        AK ((C b).A3 (BP d b U v))).card=k:=by
  have Z (b:zC):
      (BP d b T t,BP d b U v)∈
        Ac (Cp)↔
      ((C b).A3 (BP d b T t),(C b).A3 (BP d b U v))∈
        Ac (As):=
    C6 ((C b).BH u) (λ x y => (C b).Db x y) _ _
  constructor
  · rintro ⟨Y,AB⟩
    rcases (P9 T U t v).mp Y with ⟨l,f⟩ | ⟨f,l⟩
    · exact ⟨zS,f,(Z zS).mp l,(Mo T U t v zS (C zS) f).symm.trans AB⟩
    · exact ⟨zH,f,(Z zH).mp l,(Mo T U t v zH (C zH) f).symm.trans AB⟩
  · rintro ⟨b,f,l,AB⟩
    refine ⟨(P9 T U t v).mpr ?_,(Mo T U t v b (C b) f).trans AB⟩
    cases b with
    | false => exact yP ⟨f,(Z zH).mpr l⟩
    | true => exact yO ⟨(Z zS).mpr l,f⟩
lemma Us(AB:(AK T\AK U).card=k)(S:0<k){b c:zC}(X:BP d (!b) T t=BP d (!b) U v)(V:BP d (!c) T t=BP d (!c) U v):b=c:=by(have Y:T≠U:=by rintro rfl;simp at AB;omega);(have Z(l:BP d zS T t=BP d zS U v)(r:BP d zH T t=BP d zH U v):wJ:=by let E:=MK (u:=u) d (T.AG _ t);have e:E ⟨T,t⟩=E ⟨U,v⟩:=y2 l r;exact Y (x5 xM (E.injective e)));cases b<;>cases c;{rfl};{exact(Z X V).elim};{exact(Z V X).elim};{rfl}
end
end AL.Ci
namespace AL.CH
section
open AN AT AL.Ci
def W5 {α:Type*}(swap:α→α)
  (V:∀a,swap (swap a)=a)(Z:α→Prop)
  (Y:∀a,Z (swap a)↔¬Z a):
  α ≃ zC×Subtype Z:=by
 exact {
  toFun:=λ a=>if h:Z a then (zH,⟨a,h⟩) else (zS,⟨swap a,(Y a).mpr h⟩)
  invFun:=λ z=>if z.1 then swap z.2.1 else z.2.1
  left_inv:=by intro a;by_cases h:Z a<;>simp [h,V]
  right_inv:=by
   rintro ⟨b,⟨a,h⟩⟩
   have X:¬Z (swap a):=λ m=>((Y a).mp m) h
   cases b<;>simp [h,X,V]}
lemma R5 {h u}(T:AX h u)(i:wL h)
  (s:xQ→zC):
  let D:=JW (2*h-1) u (CN h i) (Gr i)
  ∀X Y:AU.DG D,
   (AK X.1.1 \ AK Y.1.1).card=
    2*vV ↥((D.A3 X.1 s).AA \ (D.A3 Y.1 s).AA):=by
 let D:=JW (2*h-1) u (CN h i) (Gr i)
 dsimp only
 intro X Y
 let L:=X.1.1.AA \ Y.1.1.AA
 let Z (a:↥L):=@Bx (2*h-1) u (CN h i) (s ()) a.1
 let swap (a:↥L):↥L:=⟨A0 (2*h-1) a.1,
  X.2 _ _ a.2.1,λ V=>a.2.2
   (CP (X.1.1.AG _ a.2.1) ▸ Y.2 _ _ V)⟩
 have R (a:↥L):swap (swap a)=a:=xL (CP (X.1.1.AG _ a.2.1))
 have U (a:↥L):Z (swap a)↔¬Z a:=
  Vd T i (X:=AU.B5 X) (Y:=AU.B5 Y)
   (X.1.2 ()) (Y.1.2 ()) a.2.1 a.2.2 (s ())
 let A:=D.A3 X.1 s
 let B:=D.A3 Y.1 s
 let f:Subtype Z ≃ ↥(A.AA \ B.AA):={
  toFun:=λ a=>⟨a.1.1,⟨a.1.2.1,λ t=>by cases t;exact a.2⟩,
   λ m=>a.1.2.2 m.1⟩
  invFun:=λ a=>⟨⟨a.1,a.2.1.1,λ V=>a.2.2 ⟨V,a.2.1.2⟩⟩,
   a.2.1.2 ()⟩
  left_inv:=λ _=>rfl
  right_inv:=λ _=>rfl}
 rw [←Hm]
 have S:=vY (W5 swap R Z U)
 rw [v5,vY f] at S
 simpa using S
abbrev GM{h:vK}(u:AF)(i:wL h):=AU.DG (JW (2*h-1) u (CN h i) (Gr i))
abbrev Mc{h:vK}(u:AF)(i:wL h)(k:vK):={p:GM u i×GM u i//(AU.B5 p.1,AU.B5 p.2)∈Ac AU.C9/\(AK p.1.1.1\AK p.2.1.1).card=2*k}
abbrev I8(h:vK)(u:AF)(k:vK):={p:AU.CZ (2*h-1) u×AU.CZ (2*h-1) u//(∃i:wL h,CN h i∈p.1.1.AA/\CN h i∈p.2.1.AA)/\p∈Ac AU.C9/\(AK p.1.1\AK p.2.1).card=2*k}
lemma WB{n u}(V:AX (n+2) u)(i:wL (n+2))(k:vK):∃v:AF,yN (Mc u i k≃EL n k v):=by obtain⟨F,Z,T⟩:=Pj V i;let C:=AS.FY (R7 V i);let E:=F.trans (C.BH u);have U(X Y:GM u i):AU.C9 (AU.B5 X) (AU.B5 Y)↔As (E X) (E Y):=(T X Y).trans (C.Db _ _);(have Ch(X Y:GM u i):(AK X.1.1\AK Y.1.1).card=2*(AK (E X)\AK (E Y)).card:=by change _=2*(AK (C.A3 (F X))\AK (C.A3 (F Y))).card;rw[Z,Z];exact(R5 V i (λ _=>zS) X Y).trans (x5 (2*·) (Lv C _ _)));refine⟨_,⟨(E.prodCongr E).subtypeEquiv (λ p=>?_)⟩⟩;change(_/\(AK p.1.1.1\AK p.2.1.1).card=2*k)↔((E p.1,E p.2)∈Ac (As)/\(AK (E p.1)\AK (E p.2)).card=k);rw[AU.Mt,C6 E U,Ch];constructor<;>rintro⟨l,e⟩<;>exact⟨l,by omega⟩
lemma Sl{h u}(Z:AX h u)(T:AJ (2*h-1) u){i j:wL h}(Y:CN h i∈T.AA)(X:CN h j∈T.AA):i=j:=wM (x5 y3 (Jr Z.AZ Y X (Kr i) (Kr j)))
lemma RR{n u}(Z:AX (n+1) u):vV (AU.CZ (2*(n+1)-1) u)=(2*n).choose n:=by let X:=AU.CZ (2*(n+1)-1) u;let U(z:Σ i:wL (n+1),GM u i):X:=AU.B5 z.2;(have Y:jJ U:=by constructor;{rintro⟨i,S⟩⟨j,T⟩O;have R:S.1.1=T.1.1:=x5 xM O;have Q:=Sl Z S.1.1 (S.1.2 ()) (i:=i) (j:=j) (show CN _ j∈S.1.1.AA by rw[R];exact T.1.2 ());subst j;exact x5 (Sigma.mk i) (xL (xL R))};{intro T;obtain⟨d,P,V⟩:=Ic Z (by omega) T.1 T.2;obtain⟨i,rfl,_⟩:=LF (T.1.AG _ P) V;exact⟨⟨i,⟨⟨T.1,λ _=>P⟩,T.2⟩⟩,rfl⟩});(have card(i:wL (n+1)):vV (GM u i)=x4 n:=by obtain⟨F,_,_⟩:=Pj Z i;let C:=AS.FY (R7 Z i);exact(vY (F.trans (C.BH u))).trans (Na n _));letI:wU (AJ (2*(n+1)-1) u):=EJ ..;rw[<-vY (wC U Y),v6];simp only[card,k9,Finset.card_univ,Fintype.card_fin,fQ,catalan_eq_centralBinom_div];exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
def WA{h u}(S:AX h u)(k:vK):(Σ i:wL h,Mc u i k)≃I8 h u k:=by let Z(t:Σ i:wL h,Mc u i k):I8 h u k:=⟨(AU.B5 t.2.1.1,AU.B5 t.2.1.2),⟨t.1,t.2.1.1.1.2 (),t.2.1.2.1.2 ()⟩,t.2.2⟩;apply wC Z;constructor;{rintro⟨i,⟨⟨X,Y⟩,P⟩⟩⟨j,⟨⟨U,V⟩,Q⟩⟩O;have N:X.1.1=U.1.1:=x5 (λ p:I8 h u k=>p.1.1.1) O;have M:Y.1.1=V.1.1:=x5 (λ p:I8 h u k=>p.1.2.1) O;(have L:CN h j∈X.1.1.AA:=by rw[N];exact U.1.2 ());have R:=Sl S X.1.1 (X.1.2 ()) L;subst j;have K:X=U:=xL (xL N);have J:Y=V:=xL (xL M);cases K;cases J;rfl};{rintro⟨⟨T,U⟩,⟨i,H,G⟩,p⟩;let X:GM u i:=⟨⟨T.1,λ _=>H⟩,T.2⟩;let Y:GM u i:=⟨⟨U.1,λ _=>G⟩,U.2⟩;exact⟨⟨i,⟨(X,Y),p⟩⟩,rfl⟩}
lemma VA{n u}(Z:AX (n+2) u)(k a:vK)(Da:∀v,vV (EL n k v)=a):vV (I8 (n+2) u k)=(n+2)*a:=by letI:=EJ (2*(n+2)-1) u;(have Y(i:wL (n+2)):vV (Mc u i k)=a:=by obtain⟨v,⟨E⟩⟩:=WB Z i k;exact(vY E).trans (Da v));rw[<-vY (WA Z k),v6];simp_rw[Y];simp
end
open AN AT AL.Ci
def Hk{M u}(T U:AJ M u):wX AQ:=(AK T\CD M u)∩AK U
lemma Nm{M u}(Z:2<=M)(T U:AJ M u):(Hk T U).card=M-2-(AK T\AK U).card:=by obtain⟨t,rfl⟩:∃t,M=t+2:=⟨M-2,by omega⟩;simpa only[Hk,Jf,add_sub_cancel]using Pg T U
lemma JE{M u}(T U:AJ M u)(e:AQ):e∈Hk T U↔(e∈T.AA/\¬BA M u e)/\e∈U.AA:=by simp[Hk,Ao,Fu]
lemma Ms{h u}(X:0<h)(Z:AX h u){e}(v:AR (2*h-1) e):BA (2*h-1) u (A0 (2*h-1) e)↔BA (2*h-1) u e:=by(have C3{e:AQ}(b:BA (2*h-1) u e):BA (2*h-1) u (A0 (2*h-1) e):=by refine⟨Em b.1,?_⟩;intro f Y V;have q:=(Nj X Z b.1 (Em Y)).mp;rw[CP Y]at q;exact b.2 _ (Em Y) (q V));exact⟨λ b=>CP v▸C3 b,C3⟩
lemma IB{h u}(Z:AX h u)(a:wL h){l}(X:0<l)(V:l<h):AR (2*h-1) (Cf Z a l):=by let P:=D3 Z;have U:=a.2;(have p:a.1<2*h:=by lia);(have q:a.1+l<2*h:=by lia);change AR _ (Ak (P.AB a.1) (P.AB (a.1+l)));exact Kn.mpr ⟨λ Y=>(by lia:a.1≠a.1+l) (P.inj _ _ p q Y),by have:=P.AO _ p;lia,by have:=P.AO _ q;lia⟩
abbrev BJ(h:vK):={l:vK//2<=l/\l<h}
abbrev Gm(h:vK):=BJ h×wL h
def GS(h:vK)(e:AQ):vK×vK:=let Z:=e.2-e.1<h;let Bt:=if Z then e.1 else e.2;(if Z then e.2-e.1 else 2*h-(e.2-e.1),if Bt<h then Bt else Bt-h)
def BF(h l a:vK):AQ:=(a,a+l)
lemma MC{h l a}(X:a<h)(U:2<=l)(V:l<h):AR (2*h-1) (BF h l a)/\AR (2*h-1) (Ce h (BF h l a))/\GS h (BF h l a)=(l,a)/\GS h (Ce h (BF h l a))=(l,a)/\Ce h (BF h l a)≠BF h l a:=by by_cases BK:a+l<h;{(have Z:a+h<=a+l+h:=by omega);(have Y:a+l+h-(a+h)=l:=by omega);simp[BF,GS,AR,X,V,Y,Ce,Ag,BD,BK,fG Z,fE Z];omega};{(have Z:a+l-h<=a+h:=by omega);(have Y:a+h-(a+l-h)=2*h-l:=by omega);simp[BF,GS,AR,X,V,Y,Ce,Ag,BD,BK,fH Z,fD Z,show¬2*h-l<h by omega];omega}
lemma Y1{h l a}(Z:a<h)(Y:2<=l)(X:l<h):¬BA (2*h-1) CQ (BF h l a):=by have v:=(MC Z Y X).1;rw[E6 v.1 v.2];dsimp[BF];omega
lemma Zw{h}{x y:vK}(Z:x<y)(Y:y<2*h)(BV:¬(y=x+1\/x=0/\y=2*h-1))(X:y≠x+h):let t:=GS h (x,y);2<=t.1/\t.1<h/\t.2<h/\((x,y)=BF h t.1 t.2\/(x,y)=Ce h (BF h t.1 t.2)):=by simp only[BF,Ce,Ag,BD,GS,y5];split_ifs;all_goals omega
section
variable{h u}(Z:AX h u)
include Z
def ZC(d:AQ):vK×vK:=GS h (Ag (D3 Z).Bo d)
def JF(d:AQ)(g:Gm h):=d=Cf Z g.2 g.1.1\/d=A0 (2*h-1) (Cf Z g.2 g.1.1)
lemma T8(g:Gm h){d}(Y:JF Z d g):ZC Z d=(g.1.1,g.2.1):=by let P:=D3 Z;let e:=BF h g.1.1 g.2.1;obtain⟨v,w,X,C3,_⟩:=MC g.2.2 g.1.2.1 g.1.2.2;(have V:0<h:=by have:=g.2.2;omega);have Dj:Ag P.AB e=Cf Z g.2 g.1.1:=rfl;rcases Y with eq|eq;{rw[eq,<-Dj];exact(x5 (GS h) (QN V P v)).trans X};{rw[eq,<-Dj,<-He V P v];exact(x5 (GS h) (QN V P w)).trans C3}
lemma YW{d}{g f:Gm h}(a:JF Z d g)(b:JF Z d f):g=f:=by have Y:=(T8 Z g a).symm.trans (T8 Z f b);exact y2 (xL (x5 y3 Y)) (wM (x5 y6 Y))
end
lemma JBW{h u d}(V:0<h)(Z:AX h u)(v:AR (2*h-1) d)(BV:¬BA (2*h-1) u d)(O:A0 (2*h-1) d≠d):∃g:Gm h,JF Z d g:=by let P:=D3 Z;let e:=Ag P.Bo d;have w:AR (2*h-1) e:=Kc V P v;have Au:Ag P.AB e=d:=Kh V P v;have U:¬BA (2*h-1) CQ e:=λ T=>BV (Au▸(Go V P w).mp T);(have Y:Ce h e≠e:=by intro R;apply O;rw[<-Au,<-He V P w,R]);obtain⟨x,y⟩:=e;have S:=w.1;have Q:=w.2;change x<y at S;change y<=2*h-1 at Q;(have X:y≠x+h:=by intro R;apply Y;change(min (BD h x) (BD h y),max (BD h x) (BD h y))=(x,y);simp only[BD,y5];split_ifs<;>omega);have AA:=Zw S (by omega) (λ T=>U ((E6 S Q).mpr T)) X;let t:=GS h (x,y);let g:Gm h:=(⟨t.1,AA.1,AA.2.1⟩,⟨t.2,AA.2.2.1⟩);have rv:=(MC g.2.2 g.1.2.1 g.1.2.2).1;have Dj:Ag P.AB (BF h t.1 t.2)=Cf Z g.2 g.1.1:=rfl;refine⟨g,?_⟩;rcases AA.2.2.2 with a|a;{exact yO (Au.symm.trans ((x5 (Ag P.AB) a).trans Dj))};{exact yP (Au.symm.trans ((x5 (Ag P.AB) a).trans ((He V P rv).trans (x5 (A0 (2*h-1)) Dj))))}
lemma Wp{h u}(Z:AX h u)(g:Gm h):¬BA (2*h-1) u (Cf Z g.2 g.1.1):=by(have Y:0<h:=by have:=g.2.2;omega);have b:=Y1 g.2.2 g.1.2.1 g.1.2.2;exact(Go Y (D3 Z) (MC g.2.2 g.1.2.1 g.1.2.2).1).not.mp b
def HD(h:vK):BJ h≃wL (h-2)where
 toFun g:=⟨h-g.1-1,by have:=g.2;omega⟩
 invFun i:=⟨h-1-i.1,by have:=i.2;omega⟩
 left_inv g:=xL (by have:=g.2;dsimp;omega)
 right_inv i:=wM (by have:=i.2;dsimp;omega)
noncomputable instance(h:vK):jE (BJ h):=Fintype.ofEquiv (wL (h-2)) (HD h).symm
abbrev Gz{h u}(Z:AX h u)(X Y:AU.CZ (2*h-1) u):={g:Gm h//Cf Z g.2 g.1.1∈X.1.AA/\Cf Z g.2 g.1.1∈Y.1.AA}
lemma Pw {h u}(L:2<=h)(Z:AX h u)(X Y:AU.CZ (2*h-1) u)(P:GI X Y):(Hk X.1 Y.1).card=2*vV (Gz Z X Y):=by let M:=2*h-1;let F:=Hk X.1 Y.1;let d (g:Gm h):=Cf Z g.2 g.1.1;(have C3 {e}(m:e∈F):A0 M e∈F:=by obtain ⟨⟨x,b⟩,y⟩:=(JE _ _ _).mp m;exact (JE _ _ _).mpr ⟨⟨X.2 _ _ x,λ z=>b ((Ms (by omega) Z (X.1.AG _ x)).mp z)⟩,Y.2 _ _ y⟩);have mem (g:Gz Z X Y):d g.1∈F:=(JE _ _ _).mpr ⟨⟨g.2.1,Wp Z g.1⟩,g.2.2⟩;let choose:zC×Gz Z X Y->↥F:=λ z=>if z.1 then ⟨A0 M (d z.2.1),C3 (mem z.2)⟩ else ⟨d z.2.1,mem z.2⟩;(have T (b:zC)(g:Gz Z X Y):JF Z (choose (b,g)).1 g.1:=by cases b<;>simp [choose,JF,d,M]);(have R:jJ choose:=by constructor;{rintro ⟨i,g⟩ ⟨j,t⟩ eq;have V:=T i g;rw [eq] at V;have O:g=t:=xL (YW Z V (T j t));subst t;have U:=x5 xM eq;have N:=P _ g.2.1;cases i<;>cases j<;>first|rfl|exact (N U g.2.2).elim|exact (N U.symm g.2.2).elim};{intro e;obtain ⟨⟨x,Q⟩,y⟩:=(JE _ _ _).mp e.2;obtain ⟨g,eq|eq⟩:=JBW (by omega) Z (X.1.AG _ x) Q (λ f=>P _ x f y);{exact ⟨(zH,⟨g,eq ▸ x,eq ▸ y⟩),xL eq.symm⟩};{have S:=C3 e.2;rw [eq,CP (IB Z g.2 (by have:=g.1.2.1;omega) g.1.2.2)] at S;have p:=(JE _ _ _).mp S;exact ⟨(zS,⟨g,p.1.1,p.2⟩),xL eq.symm⟩}});simpa [F,v5] using vY (wC choose R).symm
abbrev D6(h:vK)(u:AF)(k:vK):={p:AU.CZ (2*h-1) u×AU.CZ (2*h-1) u//GI p.1 p.2/\p∈Ac AU.C9/\(AK p.1.1\AK p.2.1).card=2*k-1}
lemma VM{h u}(X:2<=h)(Z:AX h u){k}(V:0<k):vV ((p:D6 h u k)×Gz Z p.1.1 p.1.2)=(h-1-k)*vV (D6 h u k):=by letI:=EJ (2*h-1) u;letI:=jH (D6 h u k);(have Y(p:D6 h u k):vV (Gz Z p.1.1 p.1.2)=h-1-k:=by have DR:=Pw X Z p.1.1 p.1.2 p.2.1;rw[Nm (by omega),p.2.2.2]at DR;omega);rw[v6];simp_rw[Y];simp[vZ,q4]
end AL.CH
namespace AN
open AE.AL
end AN
namespace AT
open AE.AL
lemma Zz(r:vK)(c:zC)(u:AF)(h:c=zS->MV r u):vV (A9 (Cq r c) u c)=Bs r c:=by cases c;{exact(vY El).trans (Ci.K8 r u)};{obtain⟨l,V,U⟩:=h rfl;(have Z:2*(r+1)-1=2*r+1:=by omega);have Y:AX (r+1) u:=⟨l,Z▸V,λ i T X=>by rw[Z]at X⊢;exact U ⟨i,X⟩ T⟩;have v:=CH.RR Y;rw[Z]at v;exact(vY D4).trans v}
end AT
namespace G6
section
open PowerSeries
def CS(p m:vK):=(2*m+p).choose m
def CK:vK⟦X⟧:=yS+y0 vK yS*X
lemma Iq (m:vK):yV m CK=CS 0 m:=by
 have Z (S:vK⟦X⟧):yV m (y0 vK S*X)=yV m S*m:=by
  cases m with
  |zero=>simp
  |succ m=>rw [yY,yW];simp
 rw [CK,t8,Z,yT]
 change x4 m+x4 m*m=(2*m+0).choose m
 rw [vU]
 change x4 m+x4 m*m=qB m
 rw [←f0]
 ring
section
variable(p m:vK)
lemma Fh:yV m (CK*yS ^p)=CS p m:=by
 induction m generalizing p with
 |zero=>simp [CS,yZ,CK]
 |succ m Z=>
  induction p with
  |zero=>simpa only [pow_zero,fN] using Iq (m+1)
  |succ p Y=>
   have split:CK*yS^(p+1)=
     CK*yS^p+(CK*yS^(p+2))*X:=by
    calc
     _=(CK*yS^p)*(yS^2*X+1):=by
      rw [yU,fX];ring
     _=_:=by ring
   rw [split,t8,yY,Y,Z]
   unfold CS
   rw [show 2*(m+1)+(p+1)=(2*m+(p+2))+1 by omega,
    show 2*(m+1)+p=2*m+(p+2) by omega,
    qG]
   simp only [Nat.succ_eq_add_one]
   omega
lemma ZZ:∑i∈k2 (m+1),CS p i*x4 (m+1-i)=(2*(m+1)+p).choose m:=by(have Z:CS (p+1) (m+1)=∑i∈k2 (m+1+1),CS p i*x4 (m+1-i):=by rw[<-Fh,fX,<-fJ,coeff_mul,w1 (f:=λ i j=>yV i (CK*yS^p)*yV j yS)];apply k8 rfl;intro i _;rw[Fh,yT]);rw[jC,yC,catalan_zero,fN]at Z;change(2*(m+1)+(p+1)).choose (m+1)=_+(2*(m+1)+p).choose (m+1)at Z;rw[show 2*(m+1)+(p+1)=(2*(m+1)+p)+1 by omega,qG]at Z;simp only[Nat.succ_eq_add_one]at Z;omega
lemma XP:(m+1)*CS p (m+1)=(m+p+2)*∑i∈k2 (m+1),CS p i*x4 (m+1-i):=by rw[ZZ];have e:=qF (2*(m+1)+p) m;rw[show 2*(m+1)+p-m=m+p+2 by omega]at e;simpa only[CS,q4]using e
end
end
def Ay(k:vK):=if k=1 then 1 else 2
def BI(k:vK):=Ay k*k+(if k=2 then 1 else 0)
lemma Wd{n k:vK}(Z:k<=n):CS k (n-k)=Rm n k:=by unfold CS Rm;rw[show 2*(n-k)+k=2*n-k by omega];exact qH (by omega:2*n-k=(n-k)+n)
end G6
namespace AL.CH
section
open AN AT AL.Ci G6
abbrev W(n:vK)(u:AF):=AU.CZ (2*(n+1)-1) u
lemma LX{M u}(Z:2<=M)(X Y:AJ M u):(AK X\AK Y).card<=M-2:=by obtain⟨r,rfl⟩:∃r,M=r+2:=⟨M-2,by omega⟩;simpa only[LB,add_sub_cancel]using(w7 (Finset.sdiff_subset_sdiff_right (u:=AK X) (N_ Y)))
lemma Ni{M u}{X Y:AJ M u}(B1:(AK X\AK Y).card=0):X=Y:=by have Z:AK X⊆AK Y:=k3.mp (w4.mp B1);exact AJ.CW (λ e V=>(Ao _ e).mp (Z ((Ao _ e).mpr V)))
section
variable{n u}(V:0<n)(Z:AX (n+1) u)(X Y:W n u)
include V Z X Y
lemma Oi(ne:X≠Y):∃j:wL n,((∃i:wL (n+1),CN (n+1) i∈X.1.AA/\CN (n+1) i∈Y.1.AA)/\(AK X.1\AK Y.1).card=2*(j.1+1))\/(GI X Y/\(AK X.1\AK Y.1).card=2*(j.1+1)-1):=by let L:=(AK X.1\AK Y.1).card;have Dc:0<L:=Nat.pos_of_ne_zero (λ B1=>ne (xL (Ni B1)));have T:L<=2*(n+1)-1-2:=LX (by omega) X.1 Y.1;by_cases S:∃i:wL (n+1),CN (n+1) i∈X.1.AA/\CN (n+1) i∈Y.1.AA;{obtain⟨i,t,v⟩:=S;let A:GM u i:=⟨⟨X.1,λ _=>t⟩,X.2⟩;let B:GM u i:=⟨⟨Y.1,λ _=>v⟩,Y.2⟩;have IW:=R5 Z i (λ _=>zH) A B;change L=2*_ at IW;refine⟨⟨L/2-1,by omega⟩,yO ⟨⟨i,t,v⟩,?_⟩⟩;change L=2*(L/2-1+1);omega};{(have R:GI X Y:=by intro d Q U P;obtain⟨i,r,_⟩:=LF (X.1.AG _ Q) U;exact S ⟨i,by simpa only[r]using Q,by simpa only[r]using P⟩);have V:=Pw (by omega) Z X Y R;rw[Nm (by omega)]at V;change 2*(n+1)-1-2-L=2*_ at V;refine⟨⟨L/2,by omega⟩,yP ⟨R,?_⟩⟩;change L=2*(L/2+1)-1;omega}
lemma RQ(e:(AK X.1\AK Y.1).card=2*n-1):GI X Y:=by(have ne:X≠Y:=by rintro rfl;rw[k4,w3]at e;omega);obtain⟨j,BS|BS⟩:=Oi V Z X Y ne;{have:=BS.2;omega};{exact BS.1}
end
end
open AN AT AL.Ci G6
lemma Ij{M u}(V:2<=M)(X Y:AJ M u):(AK X\AK Y).card=M-2↔B3 X Y:=by have Z:=LX V X Y;have Bs:=Nm V X Y;rw[show(AK X\AK Y).card=M-2↔(Hk X Y).card=0 by omega,w4,Finset.eq_empty_iff_forall_notMem];simp only[JE,B3];grind only
lemma LI{M u c}(Y:2<M)(p:A9 M u c×A9 M u c):p∈BZ M u c↔p∈Ac B8/\(AK p.1.1\AK p.2.1).card=M-2:=by change(_/\_/\B3 _ _)↔_;rw[<-Ij Y.le];constructor;{exact zB};{rintro⟨l,e⟩;refine⟨λ Z=>?_,l,e⟩;rw[Z,k4,w3]at e;omega}
lemma Um{k u}(Y:0<k)(BR:(BZ (k+2) u zH).ncard=Ay k):vV (EL k k u)=Ay k:=by let E:=@El (k+2) u;have Z:↥(BZ (k+2) u zH)≃EL k k u:=(E.prodCongr E).subtypeEquiv (λ p=>by rw[LI (by omega)];exact xY (C6 (r:=B8) (s:=As) E (λ _ _=>jR) p.1 p.2) (by change _=k+2-2↔(AK p.1.1\AK p.2.1).card=k;simp only[add_sub_cancel]));rw[<-vX]at BR;exact(vY Z).symm.trans BR
lemma Up{k u}(T:0<k)(U:AX (k+1) u)(BR:(BZ (2*k+1) u zS).ncard=BI k):vV (D6 (k+1) u k)=BI k:=by let M:=2*(k+1)-1;let E:=@D4 M u;(have CB:M-2=2*k-1:=by dsimp[M];omega);have X:↥(BZ M u zS)≃D6 (k+1) u k:=(E.prodCongr E).subtypeEquiv (λ p=>by rw[LI (by dsimp[M];omega),CB];have Z:=C6 (r:=B8) (s:=AU.C9) E (λ _ _=>jR) p.1 p.2;change _↔GI (E p.1) (E p.2)/\_/\_;constructor;{rintro⟨l,e⟩;exact⟨RQ T U (E p.1) (E p.2) e,Z.mp l,e⟩};{rintro⟨_,l,e⟩;exact⟨Z.mpr l,e⟩});(have V:M=2*k+1:=by dsimp[M];omega);(have Y:vV ↥(BZ M u zS)=BI k:=by rw[vX,V];exact BR);exact(vY X).symm.trans Y
end AL.CH
namespace AT.Is
open AL AN
def GP(M:vK)(u:AF)(E:DP):wX (vK×vK):=((k2 M)×ˢ(k2 M)).filter λ p=>0<p.1/\p.1<p.2/\∀e∈E,BO u e p.2=zH->BO u e p.1=zH
def Ea(M:vK)(u:AF)(V:jU DP):jU (jU zC):=let L:=V.map (GP M u);L.map λ s=>L.map λ t=>decide (s⊆t)
def DM(A:jU (jU zC))(i j:vK):=(A.getD i []).getD j zH
def Hp(A:jU (jU zC))(s t:vK):=(vJ A.length).filter λ i=>DM A s i&&DM A i t
def PF(V:jU DP)(b:DP)(A:jU (jU zC))(s t:vK):zC:=s !=t&&decide (V.getD s ∅∩V.getD t ∅=b)&&DM A s t&&let I:=Hp A s t;I.all λ x=>I.all λ y=>DM A x y||DM A y x
def F3(Dj:vK)(E2:jU (jU PM))(I:jU vK)(v:vK):vK×vK:=let Z:=I.flatMap λ x=>(E2.getD x []).filter λ e=>I.contains e.1&&decide (e.1<=v);(I.idxOf v,Z.foldl (λ m e=>m&&&e.2) Dj)
def Ov(r:vK)(c:zC)(A:jU (jU zC))(E2:jU (jU PM))(s t:vK):zC:=let I:=Hp A s t;let Dj:=H0 (vJ (2*Cq r c+2));let P:=F3 Dj E2 I;P s==(0,Dj)&&(MB (P t).2==1||(c&&r==2&&(P t).1==3))&&I.all λ x=>(E2.getD x []).all λ e=>!I.contains e.1||P e.1==((P x).1+1,(P x).2&&&e.2)
def JK(V:jU DP)(b:DP)(A:jU (jU zC)):=(IU V.length).filter λ p=>PF V b A p.1 p.2
def KJ(r:vK)(c:zC)(u:AF)(V:jU DP):zC:=let M:=Cq r c;let A:=Ea M u V;let E2:=V.map (IF (HZ M u c) V);let K:=JK V (CD M u) A;K.all (λ p=>Ov r c A E2 p.1 p.2)&&(!(c&&r==2)||K.length==5)
structure FJ(r:vK)(c:zC)(u:AF)where
 V:jU DP
 DT:Fp V (Cq r c) u c
 PC:KJ r c u V=zS
def OZ(r:vK)(c:zC)(d:vK):Prop:=let u:=FE r c d;let V:=XO r c u;V.Nodup/\(∀k∈V,IY (Cq r c) u c k)/\V.length=Bs r c/\(c=zS->MV r u)/\KJ r c u V=zS
instance(r c d):z3 (OZ r c d):=by unfold OZ;dsimp only;infer_instance
def IX{r c d}(h:OZ r c d):FJ r c (FE r c d):=⟨_,JCK h.1 h.2.1 ((Zz _ _ _ h.2.2.2.1).trans h.2.2.1.symm),h.2.2.2.2⟩
lemma W4{M u v E}(Z:∀e∈E,AR M e)(Y:Ho M u v):GP M u E=GP M v E:=by(have U{e:AQ}(R:AR M e){k}(V:0<k)(Q:k<M):BO u e k=BO v e k:=by have O:e.1<e.2:=R.1;have N:e.2<=M:=R.2;unfold BO;(split<;>first|apply Y<;>lia|skip);split<;>first|apply Y<;>lia|rw[Y k V Q]);ext⟨a,b⟩;simp only[GP,kP,kU,kV];constructor<;>rintro⟨⟨T,S⟩,V,P,h⟩<;>refine⟨⟨T,S⟩,V,P,λ e X=>?_⟩;{rw[<-U (Z e X) V T,<-U (Z e X) (by lia:0<b) S];exact h e X};{rw[U (Z e X) V T,U (Z e X) (by lia:0<b) S];exact h e X}
def FJ.Cd{r c u v}(t:FJ r c u)(Y:Ho (Cq r c) u v):FJ r c v:=by(have U:Ea (Cq r c) u t.V=Ea (Cq r c) v t.V:=by(have X:t.V.map (GP (Cq r c) u)=t.V.map (GP (Cq r c) v):=by apply j7;intro E T;obtain⟨Z,rfl⟩:=(t.DT.2 E).mp T;exact W4 (λ e m=>Z.1.AG e ((Ao _ _).mp m)) Y);simp only[Ea,X]);refine⟨t.V,t.DT.Cd Y,?_⟩;simpa only[KJ,<-U,<-JBC Y,<-ZH (c:=c) Y]using t.PC
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a2(d:wL 8):FJ 2 zH (FE 2 zH d.1):=IX (by fin_cases d<;>decide+kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a3(d:wL 16):FJ 3 zH (FE 3 zH d.1):=IX (by fin_cases d<;>decide+kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b2(d:wL 4):FJ 2 zS (FE 2 zS d.1):=IX (by fin_cases d<;>decide+kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b3(d:wL 8):FJ 3 zS (FE 3 zS d.1):=IX (by fin_cases d<;>decide+kernel)
lemma Ma{M u}(T:AJ M u)(a b:vK):(a,b)∈GP M u (AK T)↔A2 M a/\A2 M b/\a<b/\(CI.Bp T).AM b<(CI.Bp T).AM a:=by rw[GP,kP,kU];simp only[kV,Ao];(have X(Y:A2 M a)(V:A2 M b)(Z:a<b):(CI.Bp T).AM b<(CI.Bp T).AM a↔∀e∈T.AA,BO u e b=zH->BO u e a=zH:=by exact((GG T V Y).trans (by simp[EG,Z.not_gt])).trans (HK.Hv T Y V Z));unfold A2 at*;constructor;{rintro⟨⟨U,S⟩,R,Z,Q⟩;exact⟨⟨R,U⟩,⟨by omega,S⟩,Z,(X ⟨R,U⟩ ⟨by omega,S⟩ Z).mpr Q⟩};{rintro⟨Y,V,Z,h⟩;exact⟨⟨Y.2,V.2⟩,Y.1,Z,(X Y V Z).mp h⟩}
lemma JA8{M u c}(X Y:A9 M u c):B8 X Y↔GP M u (AK X.1)⊆GP M u (AK Y.1):=by(have S:B8 X Y↔Bv (CI.Bp X.1) (CI.Bp Y.1):=by refine⟨CI.EF,λ le=>?_⟩;simpa only[B8,CI.Gw]using Iy.Ej u (CI.Bp X.1) (CI.Bp Y.1) (λ a V=>(EH X.1 V).2) le);rw[S];constructor;{intro le p Q;obtain⟨V,U,T,Z⟩:=(Ma _ p.1 p.2).mp Q;exact(Ma _ p.1 p.2).mpr ⟨V,U,T,le _ _ V U T Z⟩};{intro R a b V U T Z;exact((Ma _ a b).mp (R ((Ma _ a b).mpr ⟨V,U,T,Z⟩))).2.2.2}
section
variable{M u c V}(h:Fp V M u c)
include h
lemma It(X Y:A9 M u c):DM (Ea M u V) (DB h X).1 (DB h Y).1=zS↔B8 X Y:=by have U(Z:A9 M u c):V[(DB h Z).1]=AK Z.1:=(jZ _ _ (DB h Z).2).symm.trans (J_ h Z);simp[DM,Ea,jZ,(DB h X).2,(DB h Y).2,U,JA8]
lemma Jz(X Y Z:A9 M u c):(DB h Z).1∈Hp (Ea M u V) (DB h X).1 (DB h Y).1↔B8 X Z/\B8 Z Y:=by simp[Hp,Ea,vB,<-It h,(DB h Z).2,DM]
lemma ZD(X Y:A9 M u c):PF V (CD M u) (Ea M u V) (DB h X).1 (DB h Y).1=zS↔(X,Y)∈BZ M u c:=by let E:=DB h;let A:=Ea M u V;let I:=Hp A (E X).1 (E Y).1;(have R{i}(P:i∈I):i<V.length:=by simpa[I,Hp,A,Ea]using(vB.mp P).1);have U(i)(P:i∈I):∃Z:A9 M u c,(E Z).1=i:=⟨E.symm ⟨i,R P⟩,by simp⟩;have n:(E X).1≠(E Y).1↔X≠Y:=not_congr ⟨λ z=>E.injective (wM z),λ z=>z▸rfl⟩;simp only[PF,zD,bne_iff_ne,x8,jW,zR,J_ h,<-JBF,It h];change(((E X).1≠(E Y).1/\_)/\_)/\(∀a∈I,∀b∈I,_)↔_;rw[n];constructor;{rintro⟨⟨⟨ne,O⟩,N⟩,Q⟩;refine⟨ne,⟨N,λ A B J H G L=>?_⟩,O⟩;exact(Q _ ((Jz h X Y A).mpr ⟨J,H⟩) _ ((Jz h X Y B).mpr ⟨G,L⟩)).imp (It h A B).mp (It h B A).mp};{rintro⟨ne,⟨N,Q⟩,O⟩;refine⟨⟨⟨ne,O⟩,N⟩,?_⟩;intro i P j K;obtain⟨S,rfl⟩:=U i P;obtain⟨T,rfl⟩:=U j K;obtain⟨F,D⟩:=(Jz h X Y S).mp P;obtain⟨C,v⟩:=(Jz h X Y T).mp K;exact(Q S T F D C v).imp (It h S T).mpr (It h T S).mpr}
lemma MR(X Y:A9 M u c):((DB h X).1,(DB h Y).1)∈JK V (CD M u) (Ea M u V)↔(X,Y)∈BZ M u c:=by simp[JK,IU,ZD h,(DB h X).2,(DB h Y).2]
end
lemma JC7{u}(t:FJ 2 zS u):(BZ 5 u zS).ncard=5:=by let E:=DB t.DT;let S:=JK t.V (CD 5 u) (Ea 5 u t.V);have n:S.Nodup:=(List.nodup_range.product vI).filter _;let f(z:BZ 5 u zS):{p//p∈S}:=⟨((E z.1.1).1,(E z.1.2).1),(MR t.DT _ _).mpr z.2⟩;(have inj:jK f:=by intro a b h;obtain⟨x,y⟩:=y4 (x5 xM h);exact xL (y2 (E.injective (wM x)) (E.injective (wM y))));(have Y:jL f:=by rintro⟨⟨i,j⟩,h⟩;(obtain⟨X,U⟩:i<t.V.length/\j<t.V.length:=by simpa[S,JK,IU]using(vB.mp h).1);let x:=E.symm ⟨i,X⟩;let y:=E.symm ⟨j,U⟩;(have BS:((E x).1,(E y).1)=(i,j):=by simp[x,y]);exact⟨⟨(x,y),(MR t.DT _ _).mp (BS▸h)⟩,xL BS⟩);change vV ↥(BZ 5 u zS)=_;rw[vY (wC f ⟨inj,Y⟩),<-vY (jV S n),v2];have Z:=t.PC;simp only[KJ,zD]at Z;simpa[S,Cq]using Z.2
lemma JCP{M u c V}(DT:Fp V M u c)(S T:A9 M u c)(q:AV M)(Y:Bg c q S.1 T.1):((DB DT T).1,(IZ u c q).AH)∈(V.map (IF (HZ M u c) V)).getD (DB DT S).1 []:=by let E:=DB DT;have Z:V[(E S).1]=AK S.1:=(jZ _ _ (E S).2).symm.trans (J_ DT S);change((E T).1,_)∈(V.map (IF (HZ M u c) V)).getD (E S).1 [];rw[jZ _ _ (by simpa using(E S).2:(E S).1<(V.map (IF (HZ M u c) V)).length),List.getElem_map,Z,YT,J_ DT T];obtain⟨X,U⟩:=(M_ c q S.1 T.1).mp Y;exact⟨(E T).2,IZ u c q,vE.mpr ⟨q,YU q,rfl⟩,X,U,rfl⟩
lemma JAB {k c u}(Z:c=zS→AX (k+1) u)
  {S T:A9 (Cq k c) u c}{q}(V:Bg c q S.1 T.1):B8 S T:=by
 cases c with
 |false=>exact .single ((Ju _ _).mpr ⟨q,V⟩)
 |true=>
  have Mg {j}(h:j=2*(k+1)-1){X Y:A9 j u zS}{l}(e:Bg zS l X.1 Y.1):B8 X Y:=by
   subst j
   exact Jl ((Ii (by omega) (Z rfl) (D4 X).2 (D4 Y).2).mpr ⟨l,e⟩)
  exact Mg (by change 2*k+1=_;omega) V
lemma JC1 {k c u m} (t:FJ k c u) (N:c=zS→AX (k+1) u) (H:0 < m)
    (F:vK→A9 (Cq k c) u c) (Q:vK→AV (Cq k c))
    (C:∀ i < m,Bg c (Q i) (F i).1 (F (i+1)).1)
    (v:(F 0,F m)∈BZ (Cq k c) u c):
    (∃! p,∀ i < m,p∈Bc c (Q i))∨(c=zS∧k=2∧m=3):=by
  let M:=Cq k c
  let A:=Ea M u t.V
  let E2:=t.V.map (IF (HZ M u c) t.V)
  let f i:=(DB t.DT (F i)).1
  let I:=Hp A (f 0) (f m)
  let Dj:=H0 (vJ (2*M+2))
  let P:=F3 Dj E2 I
  have val:=t.PC
  simp only [KJ,zD,jW] at val
  have Cu:Ov k c A E2 (f 0) (f m)=zS:=
    val.1 _ ((MR t.DT _ _).mpr v)
  simp only [Ov,zD,zR,jW,zN,
    beq_iff_eq] at Cu
  obtain ⟨⟨L,R⟩,AY⟩:=Cu
  have S (i j) (w:i≤j) (y:j≤ m):B8 (F i) (F j):=by
    induction j,w using qV with
    | base => exact .refl
    | succ j h G => exact (G (by omega)).trans (JAB N (C j (by omega)))
  have K (i) (O:i≤ m):f i∈I:=(Jz t.DT _ _ _).mpr ⟨S _ _ (by omega) O,S _ _ O tW⟩
  have J (i) (O:i < m):P (f (i+1))=((P (f i)).1+1,(P (f i)).2 &&& (IZ u c (Q i)).AH):=by
    have z:=AY _ (K i O.le) _ (JCP t.DT _ _ _ (C i O))
    exact z.resolve_left (by simpa using K (i+1) (by omega))
  have E (i) (O:i≤ m):(P (f i)).1=i∧∀ p,(P (f i)).2.testBit p=zS↔
      Dj.testBit p=zS∧∀ j < i,p∈Bc c (Q j):=by
    induction i with
    | zero => simp [show P (f 0)=(0,Dj) from L]
    | succ i G =>
      obtain ⟨Z,U⟩:=G (by omega)
      rw [J i (by omega)]
      simp only [Z,f1,Nat.testBit_land,zD,U,Zx]
      intro p
      constructor
      · rintro ⟨⟨Y,X⟩,last⟩
        refine ⟨Y,λ j q=>?_⟩
        rcases Nat.lt_or_eq_of_le (qW q) with h|rfl
        · exact X j h
        · exact last
      · rintro ⟨Y,T⟩
        exact ⟨⟨Y,λ j h=>T j (by omega)⟩,T i (by omega)⟩
  obtain ⟨Z,U⟩:=E m tW
  rcases R with D|rare
  · left
    apply (existsUnique_congr (λ p => ?_)).mp (Xn.mp D)
    rw [U]
    refine ⟨zB,λ T=>⟨?_,T⟩⟩
    have B:=T 0 H
    have i:=(Q 0).ij; have j:=(Q 0).jc; have b:=(Q 0).AO
    simp only [Bc,kS,kX] at B
    rw [OX,vF]
    change p < 2 * Cq k c +2
    split at B <;> omega
  · exact yP ⟨rare.1.1,rare.1.2,Z ▸ rare.2⟩
lemma U1(r:vK)(T:2<=r/\r<=3)(c:zC)(u:AF)(V:c=zS->∀k,0<k->k<2*r+1->u (2*r+1-k)=!(u k)):yN (FJ r c u):=by(have Z(z:zC)(d:wL (Qh r z)):FJ r z (FE r z d.1):=by by_cases U:r=2;{subst r;cases z;{exact a2 d};{exact b2 d}};{(have X:r=3:=by omega);subst r;cases z;{exact a3 d};{exact b3 d}});obtain⟨d,Y⟩:=PW r c u V;exact⟨(Z c d).Cd Y⟩
end AT.Is
namespace AT.FB
open AL AN
lemma SY{M k c u m}(CB:M=Cq k c)(U:2<=k/\k<=3)(Z:c=zS->AX (k+1) u)(X:0< m)(F:vK->A9 M u c)(Q:vK->AV M)(T:∀i< m,Bg c (Q i) (F i).1 (F (i+1)).1)(ne:F 0≠F m)(S:B3 (F 0).1 (F m).1)(V:(F 0,F m)∈Ac B8):(∃! p,∀i< m,p∈Bc c (Q i))\/(c=zS/\k=2/\m=3):=by subst M;obtain⟨A⟩:=Is.U1 k U c u (λ Y=>by simpa only[show 2*(k+1)-1=2*k+1 by omega]using(Z Y).AZ);exact Is.JC1 A Z X F Q T ⟨ne,V,S⟩
end AT.FB
namespace AT.Gu
open AL AN
lemma Lb{M u c m p}{F:vK->A9 M u c}{Q:vK->AV M}(AY:∀i< m,Bg c (Q i) (F i).1 (F (i+1)).1)(Z:∀i< m,p∈Bc c (Q i)):y8 (FD p) (F 0) (F m):=Hx (λ i Y=>⟨Q i,Z i Y,AY i Y⟩) (zero_le _) tW
section
variable{α:Type*}(P:vK->α->Prop)
include α
lemma Ru {m width:vK}(R:3≤width)(T:width≤ m)
  (Z:∀a b,a+b≤ m→(b=2∨b=width)→∃! p,∀i<b,P (a+i) p):
  ∃! p,∀i < m,P i p:=by
 have S (k)(M:width≤k)(Q:k≤ m):∃! p,∀i<k,P i p:=by
  induction k with
  |zero=>omega
  |succ k O=>
   by_cases first:k+1=width
   ·simpa [first] using Z 0 width (by omega) (yP rfl)
   obtain ⟨p,V,X⟩:=O (by omega) (by omega)
   let a:=k+1-width
   have Dj:a+width=k+1:=by dsimp [a];omega
   obtain ⟨q,tail,_⟩:=Z a width (by omega) (yP rfl)
   obtain ⟨t,_,Y⟩:=Z a 2 (by omega) (yO rfl)
   have U:=(Y q (λ i h=>tail i (by omega))).trans
    (Y p (λ i h=>V (a+i) (by omega))).symm
   refine ⟨p,?_,λ z N=>X z (λ i h=>N i (by omega))⟩
   intro i Q
   by_cases Cc:i<k
   ·exact V i Cc
   ·simpa only [U,show a+(width-1)=i by omega] using tail (width-1) (by omega)
 exact S m T tW
end
end AT.Gu
namespace AL.CH
section
open AN
section
variable{h u}(Z:AX h u)
include Z
lemma Q_(a:wL h){l}(V:l<h):¬A8 (2*h-1) u (Cf Z a l) (A0 (2*h-1) (Cf Z a l)):=by let P:=D3 Z;have U:=a.2;(have q:a.1+l<2*h:=by omega);(have r:a.1<2*h:=by omega);(have Y{x}(v:x<2*h):BD h x<2*h:=by unfold BD;split<;>omega);(have X:A0 (2*h-1) (Cf Z a l)=Ak (P.AB (BD h a.1)) (P.AB (BD h (a.1+l))):=by rw[P.AZ r,P.AZ q];apply y2<;>dsimp[A0,Cf,Ak,P]<;>omega);rw[X];intro Av;have BF:=(P.Eo r q (Y r) (Y q)).mpr (Hb.mp Av);unfold BD Aw at BF;split_ifs at BF<;>omega
def HA(a:wL h){l}(X:0<l)(Y:l<h):CV zC (2*h-1) u where
 BC b:=if b then A0 (2*h-1) (Cf Z a l)else Cf Z a l
 AG b:=by cases b;exact IB Z a X Y;exact Em (IB Z a X Y)
 Aj b c:=by cases b<;>cases c<;>simp only[tG,tJ,reduceCtorEq];{unfold A8 Aw;omega};{exact Q_ Z a Y};{exact λ p=>Q_ Z a Y (Dk p)};{unfold A8 Aw;omega}
def G_(d:AQ)(b c:zC)(j:zC):zC:=if j then Ft Z d c else b
end
section
variable{h u}(Z:AX h u)(a:wL h){l}(lo:0<l)(hi:l<h)
include Z a lo hi
def Ir:AU (HA Z a lo hi)where
 HW:=G_ Z (Cf Z a l) zS zH
 F1:=zL
 IT b:=by cases b<;>rfl
 Hs b:=by cases b;rfl;exact(CP (IB Z a lo hi)).symm
lemma L3(b c:zC):let S:=Ir Z a lo hi;let Y:=G_ Z (Cf Z a l);S.B9 Z (Y b c)=Y c b:=by funext j;cases j;{exact N0 (by have:=a.2;omega) Z (IB Z a lo hi) c};{rfl}
lemma XX(b c:zC){x}(U:x<2*h):let P:=(D3 Z).JX a.1 (by have:=a.2;omega);let D:=HA Z a lo hi;CT (2*h-1) u D.BC (G_ Z (Cf Z a l) b c) (P.AB x)↔(if b then x<=l else x=0\/l<=x)/\(if c then h<=x/\x<=h+l else x<=h\/h+l<=x):=by let P:=(D3 Z).JX a.1 (by have:=a.2;omega);let d:=Cf Z a l;(have T:0<h:=by omega);(have X:BD h x<2*h:=by unfold BD;split<;>omega);(have V:BD h (BD h x)=x:=by unfold BD;split_ifs<;>omega);have Y:=Lu T Z (IB Z a lo hi) (P.AO _ X) c;rw[<-P.AZ X,V]at Y;have q:=(Y.trans (KP Z a hi.le c X));(have FN:A_ (2*h-1) u (A0 (2*h-1) d) (Ft Z d c) (P.AB x)↔(if c then h<=x/\x<=h+l else x<=h\/h+l<=x):=by apply q.trans;cases c<;>simp only[tG,tJ,reduceCtorEq]<;>unfold BD<;>split_ifs<;>omega);constructor;{intro mem;exact⟨(KP Z a hi.le b U).mp (mem zH),FN.mp (mem zS)⟩};{rintro⟨z,w⟩j;cases j;{exact(KP Z a hi.le b U).mpr z};{exact FN.mpr w}}
lemma Nd(b c:zC):let D:=HA Z a lo hi;let s:=G_ Z (Cf Z a l) b c;(AS.Dr (2*h-1) (CT (2*h-1) u D.BC s)).card=if b then(if c then 0 else l+1)else(if c then l+1 else 2*(h-l+1)):=by let P:=(D3 Z).JX a.1 (by have:=a.2;omega);let D:=HA Z a lo hi;let s:=G_ Z (Cf Z a l) b c;let V:=CT (2*h-1) u D.BC s;change(AS.Dr (2*h-1) V).card=_;rw[<-Ph (by omega:0<h) P V];(have mem(x):x∈G4 P V↔x<2*h/\(if b then x<=l else x=0\/l<=x)/\(if c then h<=x/\x<=h+l else x<=h\/h+l<=x):=by rw[I4];exact x0 (λ X=>XX Z a lo hi b c X));cases b<;>cases c<;>simp only[tG,tJ,reduceCtorEq]at mem⊢;{let L:=w0 0 l;let R:=w0 h (h+l);(have Y:G4 P V=k2 (2*h)\(L∪R):=by ext x;rw[mem];simp only[L,R,kW,kV,kZ,kN];omega);(have U:L∪R⊆k2 (2*h):=by intro x;simp only[L,R,kZ,kN,kV];omega);have T:z6 L R:=kH.mpr (λ x X S=>by have a:=(kN.mp X).2;have b:=(kN.mp S).1;omega);rw[Y,kD U,kG T,kB];simp only[L,R,Nat.card_Ioo];omega};{(have Y:G4 P V=wY h (h+l):=by ext x;rw[mem,kL];omega);rw[Y,vW];omega};{(have Y:G4 P V=wY 0 l:=by ext x;rw[mem,kL];omega);rw[Y,vW];omega};{(have Y:G4 P V=∅:=by ext x;rw[mem];simp only[Finset.notMem_empty,iff_false];omega);simp[Y]}
end
lemma WW{h u}(Z:AX h u){d}(X:0<h)(v:AR (2*h-1) d)(s:zC->zC):∃b c,s=G_ Z d b c:=by refine⟨s zH,Ft Z (A0 (2*h-1) d) (s zS),?_⟩;funext j;cases j;{rfl};{have Y:=N0 X Z (Em v) (s zS);rw[CP v]at Y;exact Y.symm}
end
open AN AT AL.Ci
def LH{M u}(k:vK)(X Y:AU.CZ M u):Prop:=GI X Y/\(X,Y)∈Ac AU.C9/\(AK X.1\AK Y.1).card=2*k-1
variable{ι:Type*}[wU ι]{h u}{D:CV ι (2*h-1) u}
section
variable{S:AU D}(T:0<h)(V:AX h u)(X Y:AU.DG D)(r:S.Ct V)(U:S.B9 V r.1=r.1)
include U S T V X Y
lemma X9(P:∀t,t≠r->S.Cm T V X t=S.Cm T V Y t):X.1.1.AA\Y.1.1.AA=(D.A3 X.1 r.1).AA\(D.A3 Y.1 r.1).AA:=by(have R(q:S.Ct V)(ne:q.1≠r.1){e}(Q:e∈(D.A3 X.1 q.1).AA):e∈Y.1.1.AA:=by have O:D.A3 X.1 q.1=D.A3 Y.1 q.1:=x5 xM (P q (ne∘x5 xM));rw[O]at Q;exact Q.1);ext e;constructor;{rintro⟨N,M⟩;obtain⟨s,Q⟩:∃s,e∈(D.A3 X.1 s).AA:=(x5 (λ Z:D.At=>e∈Z.1.AA) (D.BH.symm_apply_apply X.1)).mpr N;by_cases O:s=r.1;{exact⟨O▸Q,λ m=>M m.1⟩};exfalso;apply M;rcases S.TJ T V s with p|p;{exact R ⟨s,p⟩ O Q};{apply(Ge Y.2 (X.1.1.AG _ N)).mp;apply R ⟨_,p⟩ (λ z=>O (by simpa only[S.Fi T V,U]using x5 (S.B9 V) z));exact(S.LR T V X.1).mpr X.2 s e Q}};{rintro⟨⟨N,b⟩,M⟩;exact⟨N,λ m=>M ⟨m,b⟩⟩}
lemma NM(Z:∀t,t≠r->S.Cm T V X t=S.Cm T V Y t){m}(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m):let E:=S.G1 T V r U C;let F:=S.Cm T V;(AK X.1.1\AK Y.1.1).card=(AK (E (F X r)).1\AK (E (F Y r)).1).card:=by dsimp only;rw[<-Hm,<-Hm,X9 T V X Y r U Z];exact vY (Ka C _ _)
section
variable{j}(R:0<j)(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) (2*j-1))
include R C
lemma U_:let E:=S.G1 T V r U C;let F:=S.Cm T V;GI (AU.B5 X) (AU.B5 Y)↔GI (E (F X r)) (E (F Y r)):=by let E:=S.G1 T V r U C;let F:=S.Cm T V;let P(x:vK)(G:x<=2*h-1)(m:CT (2*h-1) u D.BC r.1 x):CT (2*h-1) u D.BC r.1 (2*h-1-x):=S.In T V U G m;have Q{Z:AU.DG D}{d}(z:d∈(E (F Z r)).1.AA):AR (2*j-1) d:=(E (F Z r)).1.AG _ z;(have M{Z:AU.DG D}{d}(z:d∈(E (F Z r)).1.AA):AS.Bm C.AH d∈Z.1.1.AA:=by change AR (2*j-1) d/\_∈(D.A3 Z.1 r.1).AA at z;exact z.2.1);(have C3{d}(v:AR (2*j-1) d)(m:A0 (2*j-1) d=d):A0 (2*h-1) (AS.Bm C.AH d)=AS.Bm C.AH d:=by rw[<-C.NH P v,m]);constructor;{intro L d N K J;exact L _ (M N) (C3 (Q N) K) (M J)};{intro L d N K J;obtain⟨e,O,H⟩:=Ic (C.LV V P) R (E (F X r)).1 (E (F X r)).2;have B:=Jr V.AZ (M O) N (C3 (Q O) H) K;exact L e O H ⟨Q O,B.symm▸J,O.2.2⟩}
lemma XS(k:vK):let F:=S.Cm T V;let E:=S.G1 T V r U C;LH k (AU.B5 X) (AU.B5 Y)↔LH k (E (F X r)) (E (F Y r))/\∀t,t≠r->F X t=F Y t:=by let F:=S.Cm T V;let E:=S.G1 T V r U C;have O:=U_ T V X Y r U R C;have Q:=C6 E (S.Pf T V r U C) (F X r) (F Y r);have Z:=S.OY T V X Y;constructor;{rintro⟨n,l,s⟩;(have N:F X r≠F Y r:=by intro e;obtain⟨d,m,f⟩:=Ic (C.LV V (λ _=>S.In T V U)) R (E (F X r)).1 (E (F X r)).2;exact O.mp n d m f (e▸m));have L:=Z.mp l;(have By t(ne:t≠r):F X t=F Y t:=by by_contra d;exact ne (L.2 d N));exact⟨⟨O.mp n,Q.mp (L.1 r),(NM T V X Y r U By C).symm.trans s⟩,By⟩};{rintro⟨⟨n,l,s⟩,By⟩;refine⟨O.mpr n,Z.mpr ⟨λ t=>?_,?_⟩,(NM T V X Y r U By C).trans s⟩;{by_cases e:t=r;{subst t;exact Q.mpr l};change(F X t,F Y t)∈Ac _;rw[By t e];exact⟨.refl,λ _ _ _ a b _=>yO (a.trans b)⟩};{intro a M b K;(have P t(d:F X t≠F Y t):t=r:=by by_contra e;exact d (By t e));exact(P a M).trans (P b K).symm}}
end
end
end AL.CH
namespace AL.FB
open AE.AN AE.AT
lemma UZ{T:Type*}(z:T)(a b A B:T->vK){p}(V:p=a z)(X:∀i j,a i≠b j)(left:∀i j,A i=A j↔a i=a j)(right:∀i j,B i=B j↔b i=b j)(mem:∀i,p=a i\/p=b i)(Y:∀q,(∀i,q=a i\/q=b i)->q=p):∃! v,∀i,v=A i\/v=B i:=by have U(i):=(mem i).resolve_right (λ h=>X z i (V.symm.trans h));have f(i):=(left z i).mpr (V.symm.trans (U i));refine⟨A z,λ i=>yO (f i),?_⟩;intro v S;by_contra ne;have Z(i):=(S i).resolve_left (λ h=>ne (h.trans (f i).symm));exact X z z (V.symm.trans (Y (b z) (λ i=>yP ((right z i).mp ((Z z).symm.trans (Z i))))).symm)
lemma SD{V:Type*}(z:V){a b A B:V->vK}(X:∀i j,a i≠b j)(left:∀i j,A i=A j↔a i=a j)(right:∀i j,B i=B j↔b i=b j)(Z:∃! p,∀i,p=a i\/p=b i):∃! v,∀i,v=A i\/v=B i:=by obtain⟨p,mem,Y⟩:=Z;rcases mem z with h|h;{exact UZ z a b A B h X left right mem Y};{simpa only[fS]using UZ z b a B A h (λ i j=>(X j i).symm) right left (λ i=>(mem i).symm) (λ q h=>Y q (λ i=>(h i).symm))}
lemma Vc{ι τ:Type*}[wU ι]{h u m}{D:CV ι (2*h-1) u}(S:AU D)(T:0<h)(X:AX h u)(r:S.Ct X)(C:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m)(Q:τ->AV m)(z:τ)(Z:∃! p,∀i,p∈Bc (S.Jw X r) (Q i)):∃! v,∀i,v∈Bc zS (C.D_ (Q i)):=by have j i:=(Q i).jc.le.trans (Q i).AO;have l i:=(Q i).ij.le.trans (j i);have inj{x y}(V:x<=m)(R:y<=m)(e:C.AH x=C.AH y):x=y:=(C.leftInv x V).symm.trans ((x5 C.C0 e).trans (C.leftInv y R));by_cases Y:S.B9 X r.1=r.1;{have AZ i:=C.Hj (λ x V=>S.In T X Y V) (j i);simp only[Bc,AU.Jw,Y,tJ,kS,kX,AS.D_,<-AZ]at Z⊢;obtain⟨p,E1,only⟩:=Z;refine⟨C.AH p,λ i=>(E1 i).imp (x5 C.AH) (x5 C.AH),?_⟩;intro y U;(have dec i:C.C0 y=(Q i).i\/C.C0 y=m-(Q i).j:=by rcases U i with e|e;{exact yO (e▸C.leftInv _ (l i))};{exact yP (e▸C.leftInv _ (sub_le ..))});have P:=only _ dec;rw[<-P];rcases U z with e|e<;>rw[e,C.leftInv _ (by first|exact l z|exact sub_le ..)]};{simp only[Bc,AU.Jw,Y,tG,zI,tJ,kS,kX,AS.D_]at Z⊢;apply SD z (a:=λ i=>(Q i).i) (b:=λ i=>m+1+(Q i).j) (λ i k=>by have:=l i;omega) _ _ Z;{intro i k;exact⟨inj (l i) (l k),x5 C.AH⟩};{intro i k;have v:=(C.AG _ (j i)).1;have w:=(C.AG _ (j k)).1;constructor;{intro e;have t:=inj (j i) (j k) (by omega);omega};{intro e;rw[show(Q i).j=(Q k).j by omega]}}}
end AL.FB
namespace AL.Hg
open AE.AT AE.AN AE.AL.CH
lemma Rv {M u m} (q:2≤ m) (c:m≤3) (p:ℕ→AJ M u) (b:ℕ→AV M)
    (d:∀ i < m,Bg false (b i) (p i) (p (i+1)))
    (L:(p 0,p m)∈Ac (As)):∃! v,∀ i < m,v∈Bc false (b i):=by
  have V:0 < m:=by omega
  have Bk i (Z:i < m):=(Ju _ _).mpr ⟨b i,d i Z⟩
  let D:=FT (p 0) (p m)
  let w (i:ℕ):D.At:=⟨p (min i m),fun j => Ez
    (Hx Bk (show 0≤ min i m by omega) (Nat.min_le_right ..))
    (Hx Bk (Nat.min_le_right ..) le_rfl) j.2.1 j.2.2⟩
  have val i (Z:i≤ m):(w i).1=p i:=congrArg p (min_eq_left Z)
  have first:w 0=OI (p 0) (p m):=Subtype.ext (val _ (by omega))
  have last:w m=Nq (p 0) (p m):=Subtype.ext (val _ le_rfl)
  let f i:=D.BH (w i)
  have P:(w 0,w m)∈Ac (fun x y:D.At => As x.1 y.1):=by
    refine ⟨?_,?_⟩
    · dsimp only; rw [val 0 (by omega),val m le_rfl]; exact L.1
    · intro x y; dsimp only; rw [val 0 (by omega),val m le_rfl]; exact L.2 x.1 y.1
  have ll:=(C6 (s:=fun a b:∀ t,D.CY t => ∀ t,Cp (a t) (b t)) D.BH (D.Db) _ _).mp P
  have Y:=(Mx (fun s (A B:D.CY s) => Cp A B)
    (fun _ _ => .refl) (fun _ _ _ a b => Ha a b) (f 0) (f m)).mp ll
  letI:∀ s,PartialOrder (D.CY s):=fun _=>{le:=Cp,le_refl:=fun _=>.refl,le_trans:=fun _ _ _=>ReflTransGen.trans,le_antisymm:=fun _ _=>Ha}
  have K i j (r:i≤j) (h:j≤ m):=(D.Db (w i) (w j)).mp
    (show As (w i).1 (w j).1 by rw [val _ (r.trans h),val _ h];exact Hx Bk r h)
  let G i s:=ER u (b i) (f i s).AA (f (i+1) s).AA
  have AY i (Z:i < m):∃ s,G i s∧f i s<f (i+1) s:=by
    have e:ER u (b i) (w i).1.AA (w (i+1)).1.AA:=by
      rw [val _ Z.le,val _ (by omega)];exact (AT.Hh _ _ _).mpr (d i Z)
    obtain ⟨s,z,_⟩:=D.TF _ _ e
    refine ⟨s,z,lt_of_le_of_ne (.single ⟨b i,z⟩) (fun J=>?_)⟩
    exact (f (i+1) s).Aj _ (J ▸ z.1) _ z.2.1 (J8 (b i) u)
  obtain ⟨s,Cd,U,_⟩:=RD f V AY K Y.2
  obtain ⟨N,card⟩:=AS.K9 U
  let C:=AS.FY (m:=N) card
  let v:=u ∘ C.AH
  let E:=(C.BH u).trans El.symm
  let F (i):=E (f i s)
  have O i (Z:i < m):∃ t:AV N,C.D_ t=b i:=C.SB (f i s) (f (i+1) s) (Cd i Z)
  let Q i:=if Z:i < m then (O i Z).choose else (O 0 V).choose
  have S i (Z:i < m):C.D_ (Q i)=b i:=by simpa [Q,Z] using (O i Z).choose_spec
  have X i (Z:i < m):Bg false (Q i) (F i).1 (F (i+1)).1:=
    (AT.Hh _ _ _).mp ((C.Ng _ _ _).mp (S i Z ▸ Cd i Z))
  have ne:F 0≠F m:=fun e => U (E.injective e)
  have sp:B3 (F 0).1 (F m).1:=by
    dsimp only [F,E,f,Equiv.trans_apply]; rw [first,last]; exact Qe _ _ _ C
  have H:(F 0,F m)∈Ac B8:=
    (C6 E (fun A B => C.Db A B) _ _).mp (Y.1 s)
  have big:=QL (by omega:2≤ m) X
  let k:=N-2
  have ks:N=k+2:=by dsimp [k]; omega
  have cap:=Ta (fun T:A9 N v false=>AK T.1) F m 1 (fun i Z=>by
    have J:=((M_ false (Q i) _ _).mp (X i Z)).1
    rw [J];simp [DQ])
  have rk:2≤k∧k≤3:=by
    have DT:=(Ij (by omega:2≤N) (F 0).1 (F m).1).mpr sp
    dsimp [k] at *;omega
  have only:=(AT.FB.SY (k:=k) (by simpa [Cq] using ks:N=Cq k false)
    rk (by simp) V F Q X ne sp H).resolve_right (by simp)
  have inj {a b} (ha:a≤N) (hb:b≤N):C.AH a=C.AH b↔a=b:=
    ⟨fun J=>(C.leftInv _ ha).symm.trans ((congrArg C.C0 J).trans (C.leftInv _ hb)),congrArg C.AH⟩
  apply (show (∃! v,∀ i:Fin m,v∈Bc false (b i))→_ from fun n=>by simpa [Fin.forall_iff] using n)
  have R:∃! p,∀ i:Fin m,p∈Bc false (Q i):=by simpa [Fin.forall_iff] using only
  simp_rw [fun i:Fin m=>(S i i.2).symm]
  simp only [Bc,if_false,Bool.false_eq_true,mem_insert,mem_singleton,AS.D_] at R ⊢
  have j (i:Fin m):=(Q i).jc.le.trans (Q i).AO
  have l (i:Fin m):=(Q i).ij.le.trans (j i)
  exact FB.SD ⟨0,V⟩ (fun i k=>by have:=l i;omega)
    (fun i k=>inj (l i) (l k)) (fun i k=>by simpa using inj (j i) (j k)) R
lemma Pb{M u m}(X:2<=m)(p:vK->AJ M u)(b:vK->AV M)(V:∀i< m,Bg zH (b i) (p i) (p (i+1)))(Z:(p 0,p m)∈Ac (As)):∃! v,∀i< m,v∈Bc zH (b i):=by by_cases Y:3<=m;{apply AT.Gu.Ru (λ i v=>v∈Bc zH (b i)) (width:=3) (by decide) Y;intro a k B_ T;have AY i(S:i< m):Ck (p i) (p (i+1)):=(Ju _ _).mpr ⟨b i,V i S⟩;have Ej{i j}(R:i<=j)(Q:j<=m):As (p i) (p j):=Hx AY R Q;apply Rv (by lia) (by lia) (λ j=>p (a+j)) (λ j=>b (a+j)) (λ i L=>V _ (by lia));simp only[vU];refine⟨Ej (by lia) B_,?_⟩;intro A B P O N U;exact Z.2 A B ((Ej (zero_le a) (by lia)).trans P) (O.trans (Ej B_ tW)) ((Ej (zero_le a) (by lia)).trans N) (U.trans (Ej B_ tW))};{exact Rv X (by lia) p b V Z}
end AL.Hg
namespace AL.FB
section
open AN AT
lemma V1{N u c m}(V:c=zH)(Y:2<=m)(F:vK->A9 N u c)(Q:vK->AV N)(X:∀i< m,Bg c (Q i) (F i).1 (F (i+1)).1)(Z:(F 0,F m)∈Ac B8):∃! p,∀i< m,p∈Bc c (Q i):=by subst c;exact Hg.Pb Y (λ i=>(F i).1) Q X ⟨Z.1,λ x y=>Z.2 (El.symm x) (El.symm y)⟩
lemma Ux{h u m}(R:0<h)(Z:AX h u)(q:2<=m)(p:vK->AU.CZ (2*h-1) u)(b:vK->AV (2*h-1))(ex:∀i< m,Bg zS (b i) (p i).1 (p (i+1)).1)(a:(p 0,p m)∈Ac AU.C9)(K:m<=3\/(AK (p 0).1\AK (p m).1).card<=5):(∃! v,∀i< m,v∈Bc zS (b i))\/(m=3/\(AK (p 0).1\AK (p m).1).card<=3):=by(have N:0< m:=by omega);let D:=FT (p 0).1 (p m).1;let S:=NU (p 0) (p m);letI:=S.HL Z;have Bk i(O:i< m):=(Ii R Z (p i).2 (p (i+1)).2).mpr ⟨b i,ex i O⟩;let w:=FF Bk;let E:=S.Cm R Z;obtain⟨r,B,T,Am,y⟩:=XL R Z N Bk a;let f i:=E (w i) r;change(f 0,f m)∈Ac (S.GN Z r)at B;change∀i< m,f i⋖f (i+1)at T;obtain⟨M,card⟩:=S.Uq Z r (T 0 N).ne;let C:=AS.FY (m:=M) card;let c:=S.Jw Z r;(have A:c=zS↔S.B9 Z r.1=r.1:=by simp[c,AU.Jw]);let v:=AS.Br M (u∘C.AH);let F(i):A9 M v c:=S.Hu R Z r A C (f i);let V:=AS.G2 M (u∘C.AH);have val(i):(F i).1=V.Cd (C.A3 (f i).1):=AJ.CW (le_of_eq (S.QT R Z r A C (f i)));(have U(X:c=zS):∃z>0,M=2*z-1/\AX z v:=by have P(x)(b:x<=2*h-1):=S.In R Z (A.mp X) (x:=x) b;obtain⟨z,hz,CB⟩:=C.Rn R P;refine⟨z,hz,CB,?_⟩;exact(show∀(m')(s:AS (2*h-1) (CT (2*h-1) u D.BC r.1) m'),m'=2*z-1->AX z (AS.Br m' (u∘s.AH))from λ m' s e=>by subst m';exact s.LV Z P) M C CB);letI:=GV M v c;let iso:S.DF Z r≃o A9 M v c:=⟨S.Hu R Z r A C,λ{i j}=>(S.NN R Z r A C i j).symm⟩;have t i(O:i< m):K0 (F i) (F (i+1)):=Wq U _ _ ((x3 iso).mpr (T i O));let Q i:=if O:i< m then(t i O).choose else(t 0 N).choose;(have J i(O:i< m):Bg c (Q i) (F i).1 (F (i+1)).1:=by simpa only[Q,tA O]using(t i O).choose_spec);have n i(O:i< m):Bg c (Q i) (C.A3 (f i).1) (C.A3 (f (i+1)).1):=(V.JA4 _ _).mp (by simpa only[val]using J i O);have big:=QL q J;have first:w 0=Vy (p 0) (p m):=xL (xL (GJ Bk (by omega)));have last:w m=V7 (p 0) (p m):=xL (xL (GJ Bk tW));(have sp:B3 (F 0).1 (F m).1:=by rw[val,val];apply OV V;dsimp only[f];rw[first,last];exact Qe _ _ _ C);have l':(F 0,F m)∈Ac B8:=(C6 _ (S.NN R Z r A C) _ _).mp B;have ne:F 0≠F m:=λ z=>Am ((S.Hu R Z r A C).injective z);(have Ch:(AK (p 0).1\AK (p m).1).card<=6:=by rcases K with short|CG;{have cap:=Ta (λ x:AU.CZ (2*h-1) u=>AK x.1) p m 2 (λ i O=>OA Z.AZ (Bk i O));omega};{omega});(have H:(∃! v,∀i< m,v∈Bc c (Q i))\/(m=3/\(AK (p 0).1\AK (p m).1).card<=3):=by by_cases X:c=zS;swap;{have neg:c=zH:=zE.mpr X;apply yO;exact V1 neg q F Q J l'};have fix:=A.mp X;have Y:=CH.NM R Z (w 0) (w m) r fix y C;change(AK (w 0).1.1\AK (w m).1.1).card=(AK (V.Cd (C.A3 (f 0).1))\AK (V.Cd (C.A3 (f m).1))).card at Y;rw[GJ Bk (by omega:0<=m),GJ Bk tW,<-val,<-val]at Y;rw[(CH.Ij (by omega:2<=M) (F 0).1 (F m).1).mpr sp]at Y;obtain⟨z,zp,sz,d⟩:=U X;let k:=z-1;(have CB:M=Cq k c:=by simp[Cq,X,k];omega);(have K2:2<=k/\k<=3:=by dsimp[k];omega);(have l:c=zS->AX (k+1) v:=λ _=>by simpa only[show k+1=z by dsimp[k];omega]using d);rcases AT.FB.SY CB K2 l N F Q J ne sp l' with ok|⟨_,rk,len⟩;{exact yO ok};{exact yP ⟨len,by dsimp[k]at rk;omega⟩});rcases H with G|exc;swap;{exact yP exc};left;(have eqp(i:wL m):Bc zS (b i)=Bc zS (C.D_ (Q i)):=by(have exw:Bg zS (b i) (w i).1.1 (w ((i:vK)+1)).1.1:=by rw[GJ Bk i.2.le,GJ Bk (by omega:(i:vK)+1<=m)];exact ex i i.2);exact Vl C R Z (w i).2 (w (i+1:vK)).2 exw (n i i.2));(have CG:∃! p,∀i:wL m,p∈Bc c (Q i):=by simpa[wN]using G);have L:=Vc S R Z r C (λ i:wL m=>Q i) ⟨0,N⟩ CG;simp_rw[<-eqp]at L;simpa[wN]using L
end
open AT AN
lemma VF{h u m}(c:0<h)(K:AX h u)(w:2<=m)(X:vK->AU.CZ (2*h-1) u)(Q:vK->AV (2*h-1))(O:∀i< m,Bg zS (Q i) (X i).1 (X (i+1)).1)(y:(X 0,X m)∈Ac AU.C9):(∃! p,∀i< m,p∈Bc zS (Q i))\/(m=3/\(AK (X 0).1\AK (X m).1).card<=3):=by let E i:=AK (X i).1;let AH i p:=p∈Bc zS (Q i);have N i(C:i< m):=(Ii c K (X i).2 (X (i+1)).2).mpr ⟨Q i,O i C⟩;have S i j(n:i<=j)(d:j<=m):AU.C9 (X i) (X j):=L9 (p:=λ i=>(X i).1) N n d;(have M(a k)(T:a+k<=m):(X a,X (a+k))∈Ac AU.C9:=by refine⟨S a _ (by omega) T,?_⟩;intro U V f r av vb;exact y.2 U V ((S 0 a (by omega) (by omega)).trans f) (r.trans (S _ m T tW)) ((S 0 a (by omega) (by omega)).trans av) (vb.trans (S _ m T tW)));(have Z(a k)(lo:2<=k)(T:a+k<=m)(J:k<=3\/(E a\E (a+k)).card<=5):(∃! p,∀i<k,AH (a+i) p)\/(k=3/\(E a\E (a+k)).card<=3):=by let Y i:=X (a+i);let P i:=Q (a+i);have ex i(C:i<k):Bg zS (P i) (Y i).1 (Y (i+1)).1:=O (a+i) (by omega);(have l:(Y 0,Y k)∈Ac AU.C9:=by simpa[Y]using M a k T);simpa only[Y,P,AH,E,vU]using Ux c K lo Y P ex l (by simpa only[Y,E,vU]using J));by_cases z:m<=3;{simpa only[AH,E,yJ]using Z 0 m w (by omega) (yO z)};(have IU(a)(R:a+2<=m):∃! p,∀i<2,AH (a+i) p:=by rcases Z a 2 (by decide) R (yO (by decide))with E1|bad;{exact E1};{omega});(have H(a)(R:a+4<=m)(first:∃! p,∀i<3,AH (a+i) p)(last:∃! p,∀i<3,AH ((a+1)+i) p):∃! p,∀i<4,AH (a+i) p:=by obtain⟨p,left,x⟩:=first;obtain⟨q,right,_⟩:=last;obtain⟨t,_,L⟩:=IU (a+1) (by omega);have B:p=q:=(L p (λ i C=>by simpa[vL,vM 1 i]using left (i+1) (by omega))).trans (L q (λ i C=>right i (by omega))).symm;refine⟨p,?_,λ t ht=>x t (λ i C=>ht i (by omega))⟩;intro i C;by_cases F:i<3;{exact left i F};{(have e:(a+1)+2=a+i:=by omega);simpa only[<-B,e]using right 2 (by decide)});(have D(a)(R:a+4<=m):∃! p,∀i<4,AH (a+i) p:=by(have A(CG:(E a\E (a+4)).card<=5):∃! p,∀i<4,AH (a+i) p:=by rcases Z a 4 (by decide) R (yP CG)with G|bad;{exact G};{omega});rcases Z a 3 (by decide) (by omega) (yO (by decide))with left|three;{rcases Z (a+1) 3 (by decide) (by omega) (yO (by decide))with right|three;{exact H a R left right};{have s:=OA K.AZ (N a (by omega));change(E a\E (a+1)).card<=2 at s;have b:=three.2;rw[show(a+1)+3=a+4 by omega]at b;have Cl:=N5 (E a) (E (a+1)) (E (a+4));exact A (by omega)}};{have s:=OA K.AZ (N (a+3) (by omega));change(E (a+3)\E (a+4)).card<=2 at s;have Cl:=N5 (E a) (E (a+3)) (E (a+4));have Ch:=three.2;exact A (by omega)});left;apply AT.Gu.Ru AH (width:=4) (by decide) (by omega);intro a k R v;rcases v with rfl|rfl;{exact IU a R};{exact D a R}
end AL.FB
namespace AL.Hg
open AN AT
lemma Tp{M}(Z:1<=M)(u:AF):BA M u (M-1,M):=by exact(E9 u (by omega) tW).mpr ⟨u (M-1),by simp,by simp,by omega⟩
open Cx
end AL.Hg
namespace AT.Gu
open AL AN
lemma Wy{M u}{X Y:A9 M u zH}(ne:X≠Y)(Z:(X,Y)∈Ac B8):∃p,y8 (FD p) X Y:=by letI:=Js M u zH;obtain⟨m,F,Q,U,T,V⟩:=QG RE ne Z.1;rw[<-U,<-T]at Z⊢;by_cases S:m<2;{refine⟨(Q 0).i,Lb V ?_⟩;intro i R;(obtain rfl:i=0:=by omega);simp[Bc]};have l:((F 0).1,(F m).1)∈Ac (As):=⟨Z.1,λ A B=>Z.2 (El.symm A) (El.symm B)⟩;exact(Hg.Pb (by omega) (λ i=>(F i).1) Q V l).exists.imp (λ _=>Lb V)
end AT.Gu
namespace AT.FH
section
open AL AN
def Bi{M u}(T:AJ M u)(v:vK):=∀e∈T.AA,¬BA M u e->e.1=v\/e.2=v
lemma JC{M u v}{T:AJ M u}(FQ:Bi T v){e:AQ}(V:AR M e)(Y:e.1=v\/e.2=v):e∈T.AA:=by apply T.BX _ V;intro f U Av;by_cases X:BA M u f;{exact X.2 e V (Dk Av)};obtain⟨a,b⟩:=e;obtain⟨c,d⟩:=f;have Z:=FQ (c,d) U X;change a=v\/b=v at Y;change c=v\/d=v at Z;unfold A8 Aw at Av;rcases Y with rfl|rfl<;>rcases Z with equal|equal<;>simp_all<;>omega
lemma Sx{M u v}{T U:AJ M u}(t:Bi T v)(w:Bi U v):T=U:=by apply AJ.CW;intro e Z;by_cases b:BA M u e;{exact U.BX e b.1 (λ f Y=>b.2 f (U.AG f Y))};exact JC w (T.AG e Z) (t e Z b)
lemma Wa{M p a b:vK}{u:AF}(X:0<p)(Z:BA M u (p,a))(Y:BA M u (p,b)):a=b:=by obtain⟨s,V,T,U⟩:=(E9 u Z.1.1 Z.1.2).mp Z;obtain⟨t,lt,S,gt⟩:=(E9 u Y.1.1 Y.1.2).mp Y;have R:p<a/\a<=M:=Z.1;have Q:p<b/\b<=M:=Y.1;have:=U b;have:=gt a;have:=V X;have:=lt X;grind
def J3{M u}(T:AJ M u)(f:AQ->Prop):=∀e∈T.AA,¬BA M u e->f e
section
variable{M u p}(T:AJ M u)(Z:0<p)(hi:p<M)
include T Z hi
lemma Xa(X:J3 T (λ e=>e.1=p)):p=1:=by have FQ:Bi T p:=λ e R U=>yO (X e R U);(have Y(a)(S:a<p):BA M u (a,p):=by by_contra U;have V:=JC FQ (e:=(a,p)) ⟨S,hi.le⟩ (yP rfl);exact S.ne (X _ V U));by_contra ne;have Q:=PY hi (Y 0 Z) (Y 1 (by omega));omega
lemma Xz(V:J3 T (λ e=>e.2=p)):p=M-1:=by have FQ:Bi T p:=λ e Q S=>yP (V e Q S);(have Y(a)(R:p<a)(X:a<=M):BA M u (p,a):=by by_contra S;have U:=JC FQ (e:=(p,a)) ⟨R,X⟩ (yO rfl);exact R.ne' (V _ U S));by_contra ne;have P:=Wa Z (Y M hi tW) (Y (M-1) (by lia) (by lia));lia
end
lemma Tz {M u p}{X Y : A9 M u zH}{out input : AQ→Prop}
  (tag : ∀q : AV M,p∈Bc zH q → out (A6 u q) ∧ input (Az u q))
  (path : y8 (FD p) X Y)(Bb : B3 X.1 Y.1) :
  J3 X.1 out ∧ J3 Y.1 input := by
 have Z {A B : A9 M u zH}(s : y8 (FD p) A B)(e : AQ) :
   (¬out e → e∈A.1.AA → e∈B.1.AA) ∧ (¬input e → e∈B.1.AA → e∈A.1.AA) := by
  induction s with
  |refl=>exact ⟨λ _ h=>h,λ _ h=>h⟩
  |tail _ st T=>
   obtain ⟨q,V,f⟩:=st
   have C2:=(f.1 e).mp;have F_:=(f.2 e).mp;have DR:=tag q V
   simp only [DQ,zI,tG,kX] at C2 F_
   grind only
 constructor<;>intro e h U
 ·by_contra no;exact U (Bb e h ((Z path e).1 no h))
 ·by_contra no;exact U (Bb e ((Z path e).2 no h) h)
def R0{M u}(X Y:AJ M u):Prop:=(if u 1 then Bi X 1/\Bi Y 0 else Bi X 0/\Bi Y 1)\/(if u (M-1)then Bi X M/\Bi Y (M-1)else Bi X (M-1)/\Bi Y M)
lemma VT{M u p}{X Y:A9 M u zH}(V:y8 (FD p) X Y)(Bb:B3 X.1 Y.1)(ne:X≠Y):R0 X.1 Y.1:=by obtain⟨_,⟨q,h,_⟩,_⟩:=V.cases_head.resolve_left ne;(have U(t:AV M)(m:p∈Bc zH t):p=t.i\/p=M+1+t.j:=by simpa[Bc]using m);(have DZ(s:zC)(f g:AQ->Prop)(S:∀t:AV M,p∈Bc zH t->if s then g (A6 u t)/\f (Az u t)else f (A6 u t)/\g (Az u t)):J3 (if s then Y.1 else X.1) f/\J3 (if s then X.1 else Y.1) g:=by cases s;{exact Tz S V Bb};{exact(Tz S V Bb).symm});have Q:=q.ai;have P:=q.ij;have O:=q.jc;have N:=q.AO;rcases U q h with e|e;{left;obtain⟨A,B⟩:=DZ (u p) (λ d=>d.1<p) (λ d=>d.1=p) (λ t m=>by have:=U t m;have:=t.ai;have:=t.ij;have:=t.jc;have:=t.AO;(have v:t.i=p:=by omega);cases f:u p<;>simp[A6,Az,v,f]<;>omega);have k:=Xa _ (by omega) (by omega) B;rw[k]at A B;have L:Bi _ 0:=λ d h T=>yO (by have:=A d h T;omega);have R:Bi _ 1:=λ d h T=>yO (B d h T);cases f:u 1<;>simp_all};{right;let j:=q.j;obtain⟨A,B⟩:=DZ (u j) (λ d=>d.2=j) (λ d=>j<d.2) (λ t m=>by have:=U t m;have:=t.ij;have:=t.jc;have:=t.AO;(have v:t.j=j:=by dsimp[j];omega);cases b:u t.i<;>cases f:u j<;>simp[A6,Az,AV.r,AV.s,v,b,f]<;>omega);have k:=Xz _ (by dsimp[j];omega) (by dsimp[j];omega) A;have L:Bi _ j:=λ d h T=>yP (A d h T);let Z:=if u j then X.1 else Y.1;have R:Bi Z M:=λ d h T=>yP (by have:=B d h T;have:=(Z.AG _ h).2;omega);rw[<-k];cases f:u j<;>simp_all[Z]}
lemma RS{M u}{X Y:A9 M u zH}(ne:X≠Y)(Z:(X,Y)∈Ac B8)(Bb:B3 X.1 Y.1):R0 X.1 Y.1:=by obtain⟨p,V⟩:=Gu.Wy ne Z;exact VT V Bb ne
end
open AL AN
abbrev EX{M u}(Z:zC)(p q:vK)(X Y:A9 M u zH):Prop:=if Z then Bi X.1 p/\Bi Y.1 q else Bi X.1 q/\Bi Y.1 p
lemma MD{M u p q}{Z:zC}{A B C D:A9 M u zH}(left:EX Z p q A B)(right:EX Z p q C D):(A,B)=(C,D):=by cases Z<;>simp only[EX,zI,tG,tJ]at left right<;>exact y2 (xL (Sx left.1 right.1)) (xL (Sx left.2 right.2))
lemma Wi{M u p q}(V:4<=M)(lt:p<q){T:AJ M u}(left:Bi T p)(right:Bi T q):wJ:=by obtain⟨k,rfl⟩:∃k,M=k+2:=⟨M-2,by lia⟩;(have U:AK T\CD (k+2) u⊆({(p,q)}:wX AQ):=by rintro⟨a,b⟩BS;obtain⟨R,Q⟩:=kW.mp BS;have Y:=(Ao T (a,b)).mp R;have Z:=λ P=>Q ((Fu (a,b)).mpr P);have l:=left (a,b) Y Z;have r:=right (a,b) Y Z;have S:a<b:=(T.AG _ Y).1;change a=p\/b=p at l;change a=q\/b=q at r;apply kX.mpr;exact y2 (by dsimp;lia) (by dsimp;lia));have X:=w7 U;rw[LB,kE]at X;lia
lemma Qk{M u}(Z:4<=M){A B C D:A9 M u zH}(left:EX (u 1) 1 0 A B)(right:EX (u (M-1)) M (M-1) C D):(A,B)≠(C,D):=by rintro Y;obtain⟨rfl,rfl⟩:=y4 Y;cases l:u 1<;>cases r:u (M-1)<;>simp only[EX,l,r,zI,tG,tJ]at left right<;>exact Wi Z (by omega) left.1 right.1
lemma W9{u}{A B C D:A9 3 u zH}(ne:A≠B)(T:(A,B)∈Ac B8)(Y:C≠D)(X:(C,D)∈Ac B8):(A,B)=(C,D):=by letI:=GV 3 u zH;letI:=Js 3 u zH;have CB:vV (A9 3 u zH)=2:=(vY El).trans ((Ci.K8 1 u).trans catalan_two);have Z(z:A9 3 u zH):z=A\/z=B:=or_iff_not_imp_left.mpr (λ h=>((v1 A).mp CB).unique h ne.symm);rcases Z C with V|cb<;>rcases Z D with U|db;{exact(Y (V.trans U.symm)).elim};{exact y2 V.symm db.symm};{(have Au:B<=A:=by rw[cb,U]at X;exact X.1);exact(ne (tR (show A<=B from T.1) Au)).elim};{exact(Y (cb.trans db.symm)).elim}
lemma JAU{M}(Q:3<=M)(u:AF)(left:∃X Y:A9 M u zH,X≠Y/\(X,Y)∈Ac B8/\B3 X.1 Y.1/\EX (u 1) 1 0 X Y)(right:∃X Y:A9 M u zH,X≠Y/\(X,Y)∈Ac B8/\B3 X.1 Y.1/\EX (u (M-1)) M (M-1) X Y):({z:A9 M u zH×A9 M u zH|z.1≠z.2/\z∈Ac B8/\B3 z.1.1 z.2.1}).ncard=if M=3 then 1 else 2:=by obtain⟨A,B,U,T,P,l⟩:=left;obtain⟨C,D,ne,S,O,r⟩:=right;(have Z:{z:A9 M u zH×A9 M u zH|z.1≠z.2/\z∈Ac B8/\B3 z.1.1 z.2.1}={(A,B),(C,D)}:=by ext⟨X,Y⟩;simp only[xE,xD,xF];constructor;{rintro⟨R,V,Bb⟩;rcases RS R V Bb with BK|B_;{exact yO (MD BK l)};{exact yP (MD B_ r)}};{grind only});rw[Z];by_cases CG:M=3;{subst M;rw[W9 U T ne S];simp};{rw[tH CG,xH (Qk (by omega) l r)]}
end AT.FH
namespace AT.CI
section
open AE.AL AN FH
def K5{M:vK}(u:AF)(p:vK)(b:p<=M):AJ M u where
 AA:={e|AR M e/\(e.1=p\/e.2=p\/BA M u e)}
 AG _ h:=h.1
 Aj:=by rintro⟨a,c⟩⟨v,Y|pc|bd⟩⟨x,y⟩⟨w,U|py|be⟩Z;(all_goals first|exact bd.2 _ w Z|exact be.2 _ v (Dk Z)|skip);all_goals dsimp at*;subst_vars;unfold A8 Aw at Z;dsimp at Z;omega
 BX:=by rintro⟨a,c⟩v CA;refine⟨v,?_⟩;by_cases Y:a=p;{exact yO Y};by_cases pc:c=p;{exact yP (yO pc)};refine yP (yP ⟨v,?_⟩);rintro⟨x,y⟩w Z;(have X(x:vK)(V:x<=M):¬A8 M u (a,c) (p,x):=by rcases t7 p x with h|rfl|h;{exact CA (p,x) ⟨⟨h,V⟩,yO rfl⟩};{simp[A8,Aw]<;>omega};{exact λ s=>CA (x,p) ⟨⟨h,b⟩,yP (yO rfl)⟩ (Hc s)});have BS:=AN.Q7 (Dk Z) (λ h=>X x (w.1.le.trans w.2) (Hc (Dk h))) (λ h=>X y w.2 (Dk h));exact BS.elim (λ e=>Y (AN.LZ (v.1.le.trans v.2) b e.symm)) (λ e=>pc (AN.LZ v.2 b e.symm))
lemma UX{M u p}(b:p<=M):Bi (K5 u p b) p:=λ _ m Z=>m.2.elim yO (λ s=>yP (s.resolve_right Z))
lemma JBI{M u a p}(Z:a<=M)(Y:p<=M)(bd:BA M u (a,p)):B3 (K5 u a Z) (K5 u p Y):=by rintro⟨x,y⟩⟨v,A⟩⟨_,P⟩;(rcases A with Eq|Eq|bd<;>first|exact bd|rcases P with Ep|Ep|bd<;>first|exact bd|skip);all_goals have X:=v.1;have V:=bd.1.1;dsimp at Eq Ep X V;subst_vars;first|exact bd|omega
lemma JBV{M u}(T:AJ M u)(p:vK)(FQ:Bi T p){a b i j:vK}(v:AR M (a,b))(Z:a=p\/b=p)(l:Bn M u a b i)(r:CO M u a b j):CF T i j:= .single ⟨(a,b),JC FQ v Z,l,r⟩
end
open AE.AL AE.AN FH
lemma JB7{M u}(T:AJ M u){x y}(Z:A2 M x)(Y:A2 M y)(b:zC)(c:if b then CF T y x else CF T x y):((Bp T).AM y<(Bp T).AM x↔b=zS):=by change Bq T y<Bq T x↔_;cases b<;>simp only[zI,tG,tJ,iff_false,iff_true]at c⊢;{have:=E5 T Z (yO c);omega};{exact E5 T Y (yO c)}
def Gi{Z:Type*}(b:zC)(A B:Z):Z×Z:=if b then(B,A)else(A,B)
def Li{M u}(p:vK)(T:AJ M u×AJ M u):Prop:=Bv (Bp T.1) (Bp T.2)/\∀x y,A2 M x->A2 M y->x<y->x≠p->y≠p->((Bp T.1).AM y<(Bp T.1).AM x↔(Bp T.2).AM y<(Bp T.2).AM x)
lemma SQ{M u p x y}{T:AJ M u}(F:Bi T p)(Y:p<=M)(X:A2 M x)(V:A2 M y)(S:x<y)(Z:p<=x\/y<=p):(Bp T).AM y<(Bp T).AM x↔p<x/\u x=zS\/p=x/\u x=zH\/y<p/\u y=zH\/p=y/\u y=zS:=by let H:=p<x/\u x=zS\/p=x/\u x=zH\/y<p/\u y=zH\/p=y/\u y=zS;change _↔H;rw[<-x8 (p:=H)];apply JB7 T X V;have E:=@JBV M u T p F;obtain⟨R,Q⟩:=X;obtain⟨P,O⟩:=V;split<;>rename_i c;(all_goals simp only[x8,H]at c);all_goals rcases Z with a|a<;>rcases a.eq_or_lt with e|e<;>by_cases N:u x=zS<;>by_cases U:u y=zS<;>first|exfalso;grind|apply E (a:=p) (b:=y) ⟨by omega,by omega⟩ (yO rfl)<;>simp only[Bn,CO]<;>grind|apply E (a:=p) (b:=M) ⟨by omega,tW⟩ (yO rfl)<;>simp only[Bn,CO]<;>grind|apply E (a:=x) (b:=p) ⟨by omega,Y⟩ (yP rfl)<;>simp only[Bn,CO]<;>grind|apply E (a:=0) (b:=p) ⟨by omega,Y⟩ (yP rfl)<;>simp only[Bn,CO]<;>grind
lemma JAM{M}(u:AF)(Z:zC)(U:3<=M){L R:AJ M u}(l:Bi L (if Z then M-1 else 0))(r:Bi R (if Z then M else 1)):let p:=if Z then M-1 else 1;Li p (Gi (u p) L R):=by cases Z<;>simp only[zI,tJ,tG]at l r⊢;all_goals unfold Li Gi;split<;>rename_i f<;>constructor<;>intro x y Y X V;all_goals have T:=Y.1;have S:=Y.2;have Q:=X.2;have a:=SQ l (by omega) Y X V (by omega);have b:=SQ r (by omega) Y X V (by omega);dsimp only;grind
end AT.CI
namespace AN
open AE.AL
namespace Insert
variable{M:vK}
lemma TU{v w:Bd M}(h:Bv v w){a b}(Y:A2 M a)(X:A2 M b)(T:a<b)(Z:w.AM a<w.AM b):v.AM a<v.AM b:=by by_contra! V;rcases V.eq_or_lt with U|rev;{exact T.ne (v.inj _ _ Y.1 Y.2 X.1 X.2 U.symm)};{exact Z.asymm (h a b Y X T rev)}
lemma Ee{v w:Bd M}(Z:¬Bv v w):∃a b,A2 M a/\A2 M b/\a<b/\v.AM b<v.AM a/\w.AM a<w.AM b:=by unfold Bv at Z;push Not at Z;obtain⟨a,b,Y,X,T,V,U⟩:=Z;exact⟨a,b,Y,X,T,V,U.lt_of_ne (λ S=>T.ne (w.inj _ _ Y.1 Y.2 X.1 X.2 S))⟩
def GQ{M}(v:Bd M):=∀a b,A2 M a->A2 M b->v.AM a<v.AM b->v.AM (M-b)<v.AM (M-a)
lemma R9{M p q}{lo hi x y:Bd M}(Q:A2 M q->q=M-p/\A2 M p)(off:∀a b,A2 M a->A2 M b->a<b->a≠p->b≠p->a≠q->b≠q->(lo.AM b<lo.AM a↔hi.AM b<hi.AM a))(sl:A2 M q->GQ lo)(sh:A2 M q->GQ hi)(e:A2 M q->GQ x)(r:A2 M q->GQ y)(k:Bv lo x)(n:Bv x hi)(m:Bv lo y)(s:Bv y hi):Bv x y\/Bv y x:=by(have FK{i}(h:A2 M i):A2 M (M-i):=by unfold A2 at*;omega);(have hc{v w:Bd M}(D:Bv lo v)(C:Bv w hi){i j}(X:A2 M i)(V:A2 M j)(lt:i<j)(vij:v.AM i<v.AM j)(wji:w.AM j<w.AM i):i=p\/j=p\/i=q\/j=q:=by by_contra! S;have Au:=(off _ _ X V lt S.1 S.2.1 S.2.2.1 S.2.2.2).mpr (C _ _ X V lt wji);exact vij.asymm (D _ _ X V lt Au));(have G{v w:Bd M}(sv:A2 M q->GQ v)(sw:A2 M q->GQ w)(B:Bv lo w)(A:Bv v hi)(N:¬Bv v w):∃a b,A2 M a/\A2 M b/\a<b/\v.AM b<v.AM a/\w.AM a<w.AM b/\(a=p\/b=p):=by obtain⟨a,b,T,U,R,L,K⟩:=Ee N;rcases hc B A T U R K L with h|h|h|h;{exact⟨a,b,T,U,R,L,K,yO h⟩};{exact⟨a,b,T,U,R,L,K,yP h⟩};all_goals(have qi:A2 M q:=by first|exact h▸T|exact h▸U);obtain⟨rfl,J⟩:=Q qi;refine⟨M-b,M-a,FK U,FK T,by have:=U.2;omega,sv qi _ _ U T L,sw qi _ _ T U K,?_⟩;have:=J.2;omega);(have Z{v w:Bd M}(D:Bv lo v)(A:Bv v hi)(B:Bv lo w)(C:Bv w hi){i j}(X:A2 M i)(V:A2 M j)(ip:i≠p)(jp:j≠p)(ir:i≠q)(jr:j≠q)(vw:v.AM i<v.AM j)(wv:w.AM j<w.AM i):wJ:=by rcases t7 i j with ij|rfl|ji;{rcases hc D C X V ij vw wv with h|h|h|h<;>contradiction};{exact vw.false};{rcases hc B A V X ji wv vw with h|h|h|h<;>contradiction});(have split{v w:Bd M}(sv:A2 M q->GQ v)(sw:A2 M q->GQ w)(D:Bv lo v)(A:Bv v hi)(B:Bv lo w)(C:Bv w hi){i j}(X:A2 M i)(V:A2 M j)(ip:i≠p)(jp:j≠p)(l:v.AM i<v.AM p)(u:v.AM p<v.AM j)(wj:w.AM j<w.AM p)(wi:w.AM p<w.AM i):wJ:=by by_cases ir:i=q;{subst i;obtain⟨rfl,J⟩:=Q X;have jr:j≠M-p:=(l.trans u).ne.symm∘x5 v.AM;have:=J.2;have:=V.2;exact Z D A B C (FK V) V (by omega) jp (by omega) jr ((sv X _ _ J V u).trans (l.trans u)) ((wj.trans wi).trans (sw X _ _ V J wj))};by_cases jr:j=q;{subst j;obtain⟨rfl,J⟩:=Q V;have:=J.2;have:=X.2;exact Z D A B C X (FK X) ip (by omega) ir (by omega) ((l.trans u).trans (sv V _ _ X J l)) ((sw V _ _ J X wi).trans (wj.trans wi))};exact Z D A B C X V ip jp ir jr (l.trans u) (wj.trans wi));by_contra! N;obtain⟨a,b,T,U,R,xb,ya,one⟩:=G e r m n N.1;obtain⟨c,d,H,hd,t,yd,xc,two⟩:=G r e k s N.2;have F:=TU m T U R ya;have E:=TU k H hd t xc;have P:=n _ _ T U R xb;have O:=s _ _ H hd t yd;have refl(z:Bd M):Bv z z:=λ _ _ _ _ _ f=>f;have Y:Bv lo hi:=λ a b T U R f=>n _ _ T U R (k a b T U R f);rcases one with ap|bp<;>rcases two with cp|dp;{subst a;subst c;exact split e r k n m s U hd R.ne' t.ne' xb xc yd ya};{subst a;subst d;exact split sl sh (refl lo) Y Y (refl hi) H U t.ne R.ne' E F P O};{subst b;subst c;exact split sl sh (refl lo) Y Y (refl hi) T hd R.ne t.ne' F E O P};{subst b;subst d;exact split e r k n m s H T t.ne R.ne xc xb ya yd}
lemma JB0{lo hi:Bd M}{p:vK}(X:∀a b,A2 M a->A2 M b->a<b->a≠p->b≠p->(lo.AM b<lo.AM a↔hi.AM b<hi.AM a))(Z:Bv lo hi):(lo,hi)∈Ac Bv:=by refine⟨Z,?_⟩;intro x y V U T S;have Y(z:A2 M 0):wJ:=(Nat.lt_irrefl 0 z.1).elim;exact R9 (q:=0) (λ z=>(Y z).elim) (λ a b R Q P O N _ _=>X a b R Q P O N) (λ z=>(Y z).elim) (λ z=>(Y z).elim) (λ z=>(Y z).elim) (λ z=>(Y z).elim) V U T S
end Insert
end AN
namespace AT.CI
open AE.AL AE.AN FH
lemma XB{M u p}{T U:AJ M u}(Y:Li p (T,U)):(T,U)∈Ac (As):=by(have Z(A B:AJ M u)(le:Bv (Bp A) (Bp B)):As A B:=by simpa only[Gw]using Iy.Ej u (Bp A) (Bp B) (λ x V=>(EH A V).2) le);have X:=Insert.JB0 Y.2 Y.1;refine⟨Z T U Y.1,?_⟩;intro A B S R Q P;exact(X.2 (Bp A) (Bp B) (EF S) (EF R) (EF Q) (EF P)).imp (Z A B) (Z B A)
lemma ME{M}(N:3<=M)(u:AF)(Z:zC):let a:=if Z then M-1 else 0;let b:=if Z then M else 1;∃X Y:A9 M u zH,X≠Y/\(X,Y)∈Ac B8/\B3 X.1 Y.1/\(if u (if Z then M-1 else 1)then Bi X.1 b/\Bi Y.1 a else Bi X.1 a/\Bi Y.1 b):=by let a:=if Z then M-1 else 0;let b:=if Z then M else 1;let p:=if Z then M-1 else 1;let A:AJ M u:=K5 u a (by dsimp[a];split<;>omega);let B:AJ M u:=K5 u b (by dsimp[b];split<;>omega);let C:=Gi (u p) A B;have S:Bi A a:=UX _;have R:Bi B b:=UX _;(have K:BA M u (a,b):=by cases Z;{exact Cx.Lk (by omega) u};{exact Hg.Tp (by omega) u});have P:B3 A B:=JBI _ _ K;have O:Li p C:=JAM u Z N S R;have Q:=XB (T:=C.1) (U:=C.2) O;(have L:B3 C.1 C.2:=by dsimp only[C,Gi];split;{exact λ e x y=>P e y x};{exact P});have V:C.1≠C.2:=λ J=>Cx.NA N _ (J▸L);refine⟨El.symm C.1,El.symm C.2,λ e=>V (El.symm.injective e),⟨Q.1,λ X Y=>Q.2 X.1 Y.1⟩,L,?_⟩;change if u p then Bi C.1 b/\Bi C.2 a else Bi C.1 a/\Bi C.2 b;cases e:u p<;>simp[C,Gi,e,S,R]
end AT.CI
namespace AT.FH
open AL AN
lemma Jc{r:vK}(Z:0<r)(u:AF):({z:A9 (r+2) u zH×A9 (r+2) u zH|z.1≠z.2/\z∈Ac B8/\B3 z.1.1 z.2.1}).ncard=if r=1 then 1 else 2:=by simpa only[show r+2=3↔r=1 by lia]using JAU (M:=r+2) (by lia) u (CI.ME (by lia) u zH) (CI.ME (by lia) u zS)
end AT.FH
namespace AL.CH
open AT AL.Ci G6
lemma WH{k u}(Z:0<k):vV (EL k k u)=Ay k:=Um Z (FH.Jc Z u)
open AN
lemma Sk{u}(Z:AX 2 u):(BZ 3 u zS).ncard=1:=by let E:A9 3 u zS≃A9 3 u zH:=wG (λ T=>by constructor;{intro _ h;cases h};{intro _ _ e Y;exact Q5 Z T e.1 e.2 Y});let I:↥(BZ 3 u zS)≃↥(BZ 3 u zH):=(E.prodCongr E).subtypeEquiv (λ z=>by change(z.1≠z.2/\(z.1,z.2)∈Ac B8/\B3 z.1.1 z.2.1)↔(E z.1≠E z.2/\(E z.1,E z.2)∈Ac B8/\B3 z.1.1 z.2.1);rw[E.injective.ne_iff,<-C6 (r:=B8) (s:=B8) E (λ _ _=>jR) z.1 z.2]);rw[<-vX,vY I,vX];exact FH.Jc (r:=1) (by decide) u
end AL.CH
namespace AT.FB
open AL AN
lemma PU{r u}(P:2<=r)(U:AX (r+1) u){X Y:A9 (2*(r+1)-1) u zS}(ne:X≠Y)(S:B3 X.1 Y.1)(V:(X,Y)∈Ac B8):(∃p,y8 (FD p) X Y)\/r=2:=by letI:=Js (2*(r+1)-1) u zS;obtain⟨m,F,Q,first,last,Z⟩:=QG (R4 (by omega) U) ne V.1;rw[<-first,<-last]at S V⊢;by_cases R:m<2;{left;refine⟨(Q 0).i,Gu.Lb Z ?_⟩;intro i O;(obtain rfl:i=0:=by omega);simp[Bc]};let G i:=D4 (F i);have T:(G 0,G m)∈Ac AU.C9:=(C6 (r:=B8) (s:=AU.C9) D4 (λ _ _=>jR) _ _).mp V;rcases AL.FB.VF (by omega) U (by omega) G Q Z T with J1|CG;{exact yO (J1.exists.imp λ _=>Gu.Lb Z)};{have Cl:=CG.2;change(AK (F 0).1\AK (F m).1).card<=3 at Cl;rw[(CH.Ij (by omega) _ _).mpr S]at Cl;exact yP (by omega)}
end AT.FB
namespace AL.OF
section
open AE.AN AE.AT
lemma Zj{h}(w:3<=h)(U:Ba (2*h-1))(G:Df U)(E:I9 U)(N:(0,h)∈U.AA):∃j,∃(M:2<=j)(O:j<h)(k:vK)(L:BB h j k),U=Cy M O k L:=by let T:=Oy (by omega:0<h) U N;(have K{a b}(D:b<=h)(succ:b=a+1):(a,b)∈T.AA:=by apply T.BX _ ⟨by change a<b;omega,D⟩;rintro⟨x,y⟩m;rw[EK (by omega:a<b) (T.AG _ m).1];omega);let Y(x:vK):=2<=x/\(x,h)∈T.AA;have S:∃x,Y x:=⟨h-1,by omega,K tW (by omega)⟩;let j:=qM S;obtain⟨M,K6⟩:=qT S;have O:j<h:=(T.AG _ K6).1;(have X{a b}(mem:(a,b)∈T.AA)(H:2<=a)(J:b<h):b=a+1:=by have F:a<b:=(T.AG _ mem).1;have R:=E _ _ (by simpa using mem.2) (by dsimp[ED];omega) (by dsimp[ED];omega);have:=(E6 F (by omega)).mp R;omega);let Q k:=2<=k/\(0,k)∈T.AA;have Z:∃k,Q k:=⟨h,by omega,O6 (by omega) T⟩;let k:=qM Z;obtain⟨C,left⟩:=qT Z;(have P{b}(V:2<=b/\((0,b)∈T.AA\/(1,b)∈T.AA)):BB h j b:=by refine⟨V.1,?_⟩;rcases V.2 with e|e<;>have J:=(T.AG _ e).2<;>have B:=(EK (T.AG _ e).1 O).not.mp (T.Aj _ e _ K6)<;>dsimp only at J<;>omega);have L:=P ⟨C,yO left⟩;refine⟨j,M,O,k,L,?_⟩;(have A:T=FW M O k L:=by apply AJ.CW;rintro⟨a,b⟩e;have F:a<b:=(T.AG _ e).1;have J:b<=h:=(T.AG _ e).2;apply(Fm M O L).mpr;refine⟨F,J,?_⟩;by_cases v:b=1;{exact yO ⟨by omega,v⟩};(have b2:2<=b:=by omega);by_cases t:a=0;{subst a;exact yP (yP ⟨P ⟨b2,yO e⟩,yO ⟨rfl,qS Z ⟨b2,e⟩⟩⟩)};by_cases p:a=1;{subst a;have B:=(EK (by omega:0<k) (by omega:1<b)).not.mp (T.Aj _ left _ e);exact yP (yP ⟨P ⟨b2,yP e⟩,yP ⟨rfl,by omega⟩⟩)};(have H:2<=a:=by omega);refine yP (yO ⟨H,?_⟩);rcases J.eq_or_lt with rfl|bl;{exact yP ⟨rfl,qS S ⟨H,e⟩⟩};{exact yO (X e H bl)});exact(JBX (by omega) U N G).symm.trans (x5 (Fr (by omega:0<h)) A)
end
abbrev JZ{h}(T:Ba (2*h-1))(b:vK):=(0,b)∈T.AA\/(1,b)∈T.AA
lemma Tr{h j t b}(Z:2<=j)(Y:j<h)(U:t<=h)(T:2<=b)(X:b<h):JZ (CM Z Y t U) b↔b<=j:=by unfold CM;split;{exact(show JZ (Cy _ _ _ _) b↔_ by unfold JZ;rw[OM _ _ _ X.le,OM _ _ _ X.le,Fm,Fm];unfold BB;omega)};{rename_i S;let k:=Bj h (h+1-j) (h-t);have V:BB h (h+1-j) k:=G9 (by omega) (by omega) ⟨h-t,by omega⟩;let R:=DW Z Y k V;have B1:(0,b)∉R.AA:=λ e=>R.Aj _ e _ (H9 _ _ _) ((EK (by omega:0<b) (by omega:1<h+1)).mpr (by omega));change((0,b)∈R.AA\/(1,b)∈R.AA)↔_;rw[or_iff_right B1];change(1,b)∈(DW Z Y k V).AA↔_;rw[Ld Z Y V tW (by omega) X.le,Fm];unfold BB;omega}
lemma QX{h j k a b}(X:2<=j)(V:j<h)(U:2<=k)(T:k<h)(Q:a<=h)(P:b<=h)(Z:∀x,2<=x->x<h->(JZ (CM X V a Q) x↔JZ (CM U T b P) x)):j=k:=by have Y(x)(S:2<=x)(R:x<h):x<=j↔x<=k:=((Tr X V Q S R).symm.trans (Z x S R)).trans (Tr U T P S R);exact tR ((Y j X V).mp tW) ((Y k U T).mpr tW)
section
open AE.AN
lemma WJ{h}(O:3<=h)(U:Ba (2*h-1))(Q:I9 U):I9 (Dp (h+1) (by lia) U):=by rintro a b⟨⟨x,y⟩,mem,X⟩V T;let k:=h+1;let M:=2*h-1;have Z:=U.AG _ mem;have N:x<y:=Z.1;have S:y<=M:=Z.2;(have perm(v)(L:v<=M):ED h (DA M k v)↔ED h v:=by dsimp[DA,ED,M,k]at*;split_ifs<;>lia);(have⟨ax,ay⟩:ED h x/\ED h y:=by let f:=DA M k;change(min (f x) (f y),max (f x) (f y))=(a,b)at X;rcases tX (f x) (f y)with z|z;{rw[fG z,fE z,y5]at X;exact⟨(perm x (by lia)).mp (show ED h (f x)by rwa[X.1]),(perm y S).mp (show ED h (f y)by rwa[X.2])⟩};{rw[fH z,fD z,y5]at X;exact⟨(perm x (by lia)).mp (show ED h (f x)by rwa[X.2]),(perm y S).mp (show ED h (f y)by rwa[X.1])⟩});have P:=Q x y mem ax ay;rw[<-X];(have Y:k<=M:=by dsimp[M,k];lia);refine⟨G5 Y Z,?_⟩;intro g R Av;have Au:=NQ Y (G5 Y Z) R Av;rw[GH Y Z]at Au;exact P.2 _ (G5 Y R) Au
section
variable{h}(Y:3<=h)(U:Ba (2*h-1))(Z:Df U)(X:I9 U)
include Y U Z X
lemma UK(S:(0,h)∈U.AA):∃j,∃(V:2<=j)(T:j<h)(t:vK)(Q:t<j),CM V T t (by omega)=U:=by obtain⟨j,V,T,k,R,rfl⟩:=Zj Y U Z X S;obtain⟨a,rfl⟩:=YP V T R;exact⟨j,V,T,a.1,a.2,by simp only[CM,tA a.2]⟩
lemma W6:∃j,∃(V:2<=j)(T:j<h)(t:vK)(P:t<=h),CM V T t P=U:=by rcases XF Y U Z X with dia|dia;{obtain⟨j,V,T,t,Q,S⟩:=UK Y U Z X dia;exact⟨j,V,T,t,by lia,S⟩};{let R:=Dp (h+1) (by lia) U;have d:(0,h)∈R.AA:=⟨_,dia,TL (by lia)⟩;obtain⟨j,V,T,t,Q,S⟩:=UK Y R (Pn (by lia) _ _ Z) (WJ Y U X) d;have Au:=x5 (Dp (h+1) (by lia:h+1<=2*h-1)) S;change Dp _ _ _=Dp _ _ (Dp _ _ U)at Au;rw[VE]at Au;refine⟨h+1-j,by lia,by lia,h-t,by lia,?_⟩;simpa only[CM,tA Q,x9 (by lia:¬h-t<h+1-j),DW,show h+1-(h+1-j)=j by lia,show h-(h-t)=t by lia]using Au}
end
end
open AE.AN
def EB{M u}(T:AJ M u)(a p x:vK):Prop:=Ak a x∈T.AA\/Ak p x∈T.AA
section
variable{M u}{q:AV M}{T U:AJ M u}
lemma T1(f:Bz q T U)(x:vK):EB T q.a q.i x↔EB U q.a q.i x:=by obtain⟨Y,X,V,S,R⟩:=q.FK u;by_cases Q:x=q.r u;{subst x;have t:=f.Mf.1;simp only[EB,Ak,fG X.le,fE X.le,t.1,t.2,fW]};by_cases P:x=q.s u;{subst x;have le:=Y.le.trans V.le;have t:=f.Mf.2;simp only[EB,Ak,fG le,fE le,t.1,t.2,f2]};have Z(b)(O:b<=q.i):=f.Ec (Ak b x) (by simp[Ak,y5];omega) (by simp[Ak,y5];omega);exact fT (Z _ Y.le) (Z _ tW)
lemma S1(f:Bz q.AZ T U){e:AQ}(Z:e.2≠M-q.a)(Y:e.2≠M-q.i):e∈T.AA↔e∈U.AA:=by apply f.Ec<;>rintro rfl<;>simp only[AV.r,AV.s,AV.AZ]at Z Y<;>by_cases X:u (M-q.j)=u (M-q.i)<;>simp_all
end
def UQ{M u}(a p:vK)(T U:AJ M u):=(∀e:AQ,GZ M a p e.1->GZ M a p e.2->(e∈T.AA↔e∈U.AA))/\∀x,GZ M a p x->(EB T a p x↔EB U a p x)
lemma ZT {M u}{q:AV M}{T U:AJ M u}(f:IA q T U)(BK:q.i<M-q.i):
  UQ q.a q.i T U:=by
 have a:=q.ai
 have Z {V W:AJ M u}(s:Bz q V W)(e:AQ)(h:GZ M q.a q.i e.1):=
  s.Ec e (λ Y=>h.1 (x5 y3 Y)) (λ Y=>h.2.1 (x5 y3 Y))
 cases f with
 |single s=>exact ⟨λ e h _=>Z s e h,λ x _=>T1 s x⟩
 |paired s t=>
  refine ⟨λ e l r=>(Z s e l).trans (S1 t r.2.2.1 r.2.2.2),?_⟩
  intro x h
  obtain ⟨_,_,A,P⟩:=h
  have AW (b)(X:b≤q.i):Ak b x∈_↔_:=
   S1 t (by change max b x≠M-q.a;omega) (by change max b x≠M-q.i;omega)
  exact (T1 s x).trans (fT (AW _ a.le) (AW _ tW))
lemma ZA {M u a p}{S V:AJ M u}(Y:p<M-p)(U:BA M u (a,p))
  (Bb:B3 S V){T}(st:y8 (Dq p) S T)(X:y8 (Dq p) T V):
  UQ a p S T:=by
 induction st with
 |refl=>exact ⟨λ _ _ _=>jR,λ _ _=>jR⟩
 |tail st last R=>
  obtain ⟨q,rfl,f⟩:=last
  have e:=QO Y st f rfl X Bb
  obtain rfl:=PY (by omega:q.i<M) e U
  have Z:=R ((ReflTransGen.single ⟨q,rfl,f⟩).trans X)
  have next:=ZT f Y
  exact ⟨λ e l r=>(Z.1 e l r).trans (next.1 e l r),λ x h=>(Z.2 x h).trans (next.2 x h)⟩
lemma S7{h}(X:3<=h)(P:B2 h)(T:AJ (2*h-1) P.AW){b:vK}(V:2<=b)(U:b<h):JZ (Fw (by lia) P T) b↔EB T (P.AB 0) (P.AB 1) (P.AB b):=by have Z(a)(Y:a<b):(a,b)∈(Fw (by lia) P T).AA↔Ak (P.AB a) (P.AB b)∈T.AA:=x1 (show AR (2*h-1) (a,b)from⟨Y,by change b<=2*h-1;lia⟩);exact fT (Z 0 (by lia)) (Z 1 (by lia))
open AE.AN
lemma WY{h}(O:3<=h)(P:B2 h)(Bt:P.AB 0<P.AB 1)(BK:P.AB 1<h){S V:AJ (2*h-1) P.AW}(Z:y9 (Dq (P.AB 1)) S V)(H:B3 S V)(L:I3 S):∃j,∃(N:2<=j)(M:j<h),∀{T},I3 T->y8 (Dq (P.AB 1)) S T->y8 (Dq (P.AB 1)) T V->∃t,∃ht:t<=h,Ed (by omega) P (CM N M t ht)=T:=by have K:AR (2*h-1) (0,1):=⟨by decide,by change 1<=2*h-1;omega⟩;have J:=(Go (by omega) P K).mp ((E6 K.1 K.2).mpr (yO rfl));change BA _ _ (min (P.AB 0) (P.AB 1),max (P.AB 0) (P.AB 1))at J;rw[fG Bt.le,fE Bt.le]at J;have X{T}(R:y8 (Dq (P.AB 1)) S T)(Q:y8 (Dq (P.AB 1)) T V):=ZA (by omega) J H R Q;have Bu:=X Z.to_reflTransGen .refl;have FM{T}(U:I3 T)(R:y8 (Dq (P.AB 1)) S T)(Q:y8 (Dq (P.AB 1)) T V):=W6 O (Fw (by omega) P T) (RT (by omega) P T U) (W3 O P T (λ e C l r=>by have G:=((X R Q).1 e l r).mpr C;exact H e G ((Bu.1 e l r).mp G)));obtain⟨j,N,M,t,B,CK⟩:=FM L .refl Z.to_reflTransGen;refine⟨j,N,M,?_⟩;intro T U R Q;obtain⟨k,A,v,s,F,Y⟩:=FM U R Q;obtain rfl:j=k:=QX N M A v B F (λ b E D=>by rw[CK,Y,S7 O P S E D,S7 O P T E D];exact(X R Q).2 _ (O8 O P (by omega) (by dsimp[ED];omega)));exact⟨s,F,by rw[Y,JBB]⟩
end AL.OF
namespace AL
open AE.AN
lemma WI{h j}(L:3<=h)(P:B2 h)(K:P.AB 0<P.AB 1)(J:P.AB 1<h)(S:2<=j)(R:j<h){X Y:AJ (2*h-1) P.AW}(Q:y8 (Dq (P.AB 1)) X Y)(Bb:B3 X Y)(last:X=Eg P S R h tW\/Y=Eg P S R h tW):P.AB 1=1:=by by_contra N;let e:AQ:=(1,2*h-1);let c:=Ag P.AB e;have Cq:=(Hq L P K J).2 (by omega);have le:c.2<=P.AB 1:=max_le tW Cq.le;have O:=(Kv S R (by omega:h-1<h)).2.1;(have Z:e∈(CM S R h tW).AA:=by simpa only[Zv S R,show h-1+1=h by omega,e]using O);have V:c∈(Eg P S R h tW).AA:=⟨e,Z,rfl⟩;have T:=N9 (by omega:P.AB 1<2*h-1-P.AB 1) Q le;have U:c∈X.AA:=last.elim (λ M=>M▸V) (λ M=>T.mpr (M▸V));have H:=(Go (by omega) P ((CM S R h tW).AG _ Z)).mpr (Bb c U (T.mp U));have G:=(E6 (by omega:1<2*h-1) tW).mp H;omega
end AL
namespace AL.FA
open AE.AN AE.AT
structure Du(h p:vK)where
 j:vK
 a:vK
 b:vK
 lo:2<=j
 hi:j<h
 lt:a<b
 bh:b<=h
 Fq:(a=0/\b=h)\/(j=2/\a=1/\b=h)\/(j=h-1/\a=0/\b=h-1)
 M7:p=1\/b<h
lemma Ob{h p}{v w:Du h p}(j:v.j=w.j)(a:v.a=w.a)(b:v.b=w.b):v=w:=by cases v;cases w;cases j;cases a;cases b;rfl
def JAW{h}(Y:3<=h):wL h≃Du h 1 where
 toFun i:=if main:i.1<h-2 then⟨i+2,0,h,by omega,by omega,by omega,tW,yO ⟨rfl,rfl⟩,yO rfl⟩else if i.1=h-2 then⟨2,1,h,by omega,by omega,by omega,tW,yP (yO ⟨rfl,rfl,rfl⟩),yO rfl⟩else⟨h-1,0,h-1,by omega,by omega,by omega,by omega,yP (yP ⟨rfl,rfl,rfl⟩),yO rfl⟩
 invFun w:=⟨if w.a=1 then h-2 else if w.b=h then w.j-2 else h-1,by have:=w.hi;split_ifs<;>omega⟩
 left_inv i:=by apply wM;have:=i.2;dsimp only;split_ifs<;>dsimp at*<;>omega
 right_inv w:=by obtain⟨j,a,b,X,V,lt,U,Z,AB⟩:=w;apply Ob<;>dsimp<;>split_ifs<;>dsimp at*<;>omega
lemma KG{h p}(Z:3<=h):vV (Du h p)=if p=1 then h else 1:=by split_ifs with AH;{subst p;exact(vY (JAW Z).symm).trans (v2 _)};{let w:Du h p:=⟨h-1,0,h-1,by lia,by lia,by lia,by lia,yP (yP ⟨rfl,rfl,rfl⟩),yP (by lia)⟩;(have only(v:Du h p):v=w:=by have:=v.Fq;have:=v.M7;apply Ob<;>dsimp[w]<;>lia);exact v0.mpr ⟨⟨λ a b=>(only a).trans (only b).symm⟩,⟨w⟩⟩}
abbrev GY{h}(P:B2 h):=A9 (2*h-1) P.AW zS
def E0{h j}(P:B2 h)(Z:2<=j)(Y:j<h)(i:vK):GY P:=let q:=min i h;let T:=Eg P Z Y q (min_le_right _ _);D4.symm ⟨T,(J9 _).mpr (NX _ _ _ (Mw Z Y _))⟩
lemma Fs{h j i}(P:B2 h)(Z:2<=j)(Y:j<h)(X:i<=h):(E0 P Z Y i).1=Eg P Z Y i X:=by simp only[E0,D4,fG X];rfl
def IK{α}(Z:zC)(a b:α):α×α:=if Z then(b,a)else(a,b)
def D9{h}(P:B2 h)(w:Du h (P.AB 1)):GY P×GY P:=IK (P.AW (P.AB 1)) (E0 P w.lo w.hi w.a) (E0 P w.lo w.hi w.b)
def EW{M}(u:AF)(p:vK):xA (A9 M u zS×A9 M u zS):={z|z∈BZ M u zS/\y8 (FD p) z.1 z.2}
end AL.FA
namespace AN.CX
open AE.AL
open AE.AN.Insert
lemma Vm{n u}(Z:A1 (2*n+1) u)(T:CX.FL (n:=n) u)(v:Bd (2*n+1))(AM:∀i,A2 (2*n+1) i->v.AM i=Bq T.1 i):GQ v:=by intro a b X Y V;(have IS{i}(U:A2 (2*n+1) i):A2 (2*n+1) (2*n+1-i):=by unfold A2 at*;omega);rw[AM a X,AM b Y]at V;rw[AM _ (IS Y),AM _ (IS X)];exact E5 _ (IS Y) (Pm Z T X.2.le Y.2.le ((GG _ X Y).mp V))
end AN.CX
namespace AT.CI
open AE.AL AE.AN
lemma XD{h u p}(E:0<h)(O:AX h u)(L:A2 (2*h-1) p){X Y:A9 (2*h-1) u zS}(K:B8 X Y)(N:∀a b,A2 (2*h-1) a->A2 (2*h-1) b->a<b->a≠p->b≠p->a≠2*h-1-p->b≠2*h-1-p->(CF X.1 b a↔CF Y.1 b a)):(X,Y)∈Ac B8:=by(have U(Z:A9 (2*h-1) u zS):Insert.GQ (Bp Z.1):=by obtain⟨n,rfl⟩:∃n,h=n+1:=⟨h-1,by omega⟩;exact CX.Vm O.AZ ⟨Z.1,(D4 Z).2⟩ (Bp Z.1) (λ _ _=>rfl));(have S(T:AJ (2*h-1) u){a b}(R:A2 (2*h-1) a)(Q:A2 (2*h-1) b)(P:a<b):(Bp T).AM b<(Bp T).AM a↔CF T b a:=by exact(GG T Q R).trans (by simp[EG,P.not_gt]));(have V(A B:A9 (2*h-1) u zS)(le:Bv (Bp A.1) (Bp B.1)):B8 A B:=by simpa only[B8,Gw]using Iy.Ej u (Bp A.1) (Bp B.1) (λ x J=>(EH A.1 J).2) le);refine⟨K,?_⟩;intro A B H G F M;have AB a b R Q P ap bp ar br:=(S X.1 R Q P).trans ((N a b R Q P ap bp ar br).trans (S Y.1 R Q P).symm);exact(Insert.R9 (λ _=>⟨rfl,L⟩) AB (λ _=>U X) (λ _=>U Y) (λ _=>U A) (λ _=>U B) (EF H) (EF G) (EF F) (EF M)).imp (V A B) (V B A)
end AT.CI
namespace AN.HK
open AE.AL
lemma K3{M u l r z}(w:BA M u (l,r))(Z:A2 M z):(∀t,r<t->t<=M->z≠r->BO u (l,t) z=BO u (r,t) z)/\(∀t,t<l->z≠l->BO u (t,l) z=BO u (t,r) z):=by obtain⟨s,L,R,G⟩:=(E9 u w.1.1 w.1.2).mp w;have Y:l<r:=w.1.1;obtain⟨_,_⟩:=Z;have:=G z;constructor<;>intros<;>dsimp[BO]<;>split_ifs<;>first|rfl|(cases s<;>cases hz:u z<;>grind)
lemma Tn{M u}{S T:AJ M u}{q:AV M}(f:Bz q S T){x y}(X:A2 M x)(V:A2 M y)(CC:(BA M u (q.a,q.i)/\x≠q.i/\y≠q.i)\/(BA M u (q.j,q.c)/\x≠q.j/\y≠q.j)):(∀e∈S.AA,BO u e x=zH->BO u e y=zH)↔(∀e∈T.AA,BO u e x=zH->BO u e y=zH):=by let R(e:AQ):=BO u e x=zH->BO u e y=zH;suffices Y:R (q.i,q.r u)->R (q.a,q.s u)->R (q.a,q.r u)/\R (q.i,q.s u)from⟨λ p=>f.PG p Y,λ p=>f.symm.PG p Y⟩;intro A B;dsimp only[R]at*;have d:=q.FK u;rcases CC with⟨w,a,b⟩|⟨w,a,b⟩;{have Z{t z}(it:q.i<t)(P:t<=M)(U:A2 M z)(ne:z≠q.i):=(K3 w U).1 t it P ne;simpa only[Z d.2.1 d.2.2.2.1 X a,Z d.2.1 d.2.2.2.1 V b,Z d.2.2.1 d.2.2.2.2 X a,Z d.2.2.1 d.2.2.2.2 V b]using zA A B};{(have Z{t z}(Q:t<q.j)(U:A2 M z)(ne:z≠q.j):BO u (t,q.r u) z=BO u (t,q.s u) z:=by unfold AV.r AV.s;split;{exact(K3 w U).2 t Q ne};{exact((K3 w U).2 t Q ne).symm});simpa only[Z (q.ai.trans q.ij) X a,Z (q.ai.trans q.ij) V b,Z q.ij X a,Z q.ij V b]using zA B A}
lemma WC {h u}(N:0<h)(P:AX h u){p}(M:p<2*h-1-p)
  {S T:AJ (2*h-1) u}(X:y8 (Dq p) S T)(L:B3 S T)
  {x y}(R:A2 (2*h-1) x)(Q:A2 (2*h-1) y)(O:y<x)
  (K:x≠p)(J:y≠p)(H:x≠2*h-1-p)(G:y≠2*h-1-p):CF S x y↔CF T x y:=by
 let cuts (V:AJ (2*h-1) u):=∀e∈V.AA,BO u e x=zH→BO u e y=zH
 have U {V}(pre:y8 (Dq p) S V)(Z:y8 (Dq p) V T):
   cuts S↔cuts V:=by
  induction pre with
  |refl=>rfl
  |tail pre AY F=>
   obtain ⟨q,Y,f⟩:=AY
   have CC:=QO M pre f Y Z L
   rw [←Y] at CC
   apply (F ((ReflTransGen.single ⟨q,Y,f⟩).trans Z)).trans
   have BK {A B}(g:Bz q A B):=Tn g R Q (yO ⟨CC,Y ▸ K,Y ▸ J⟩)
   cases f with
   |single g=>exact BK g
   |paired g k=>
    have E:=(CH.Ms N P CC.1).mpr CC
    exact (BK g).trans (Tn k R Q (yP ⟨E,by simpa [AV.AZ,Y] using H,
     by simpa [AV.AZ,Y] using G⟩))
 exact (Hv _ Q R O).trans ((U X .refl).trans (Hv _ Q R O).symm)
end AN.HK
namespace AL.FA
section
open AE.AN AE.AT
lemma Qx {h u p}(S:0<h)(Z:AX h u){X Y:A9 (2*h-1) u zS}
  (path:y8 (FD p) X Y):y8 (Dq p) X.1 Y.1:=by
 induction path with
 |refl=>exact .refl
 |@tail T U _ edge ih=>
  obtain ⟨q,V,R⟩:=edge
  exact ih.tail (((NO Z.AZ).mp
   ⟨(D4 T).2,(D4 U).2,q,V,R⟩).JBS S Z)
lemma J2{h}(y:3<=h)(P:B2 h)(V:AX h P.AW)(O:P.AB 0<P.AB 1)(K:P.AB 1<h)(w:Du h (P.AB 1)):D9 P w∈EW P.AW (P.AB 1):=by let f:=E0 P w.lo w.hi;let p:=P.AB 1;have N:=w.lt;have M:=w.bh;have AY{z}(J:z<w.b):=Uz w.lo w.hi (by omega:z<h) P O (SA w.lo w.hi P O K w.Fq w.M7 J).1 (SA w.lo w.hi P O K w.Fq w.M7 J).2;have S{X Y:GY P}(BS:Iz P.AW p X.1 Y.1):FD p X Y:=((NO V.AZ).mpr BS).2.2;let Z:=D9 P w;(have U:y8 (FD p) Z.1 Z.2:=by let R(X Y:GY P):=if P.AW p then FD p Y X else FD p X Y;(have L{z}(H:z<w.b):R (f z) (f (z+1)):=by have Q:=AY H;cases flag:P.AW (P.AB 1)<;>simp only[p,R,flag,zI,tG,tJ]<;>apply S<;>simpa only[flag,zI,tG,tJ,f,Fs P _ _ (by omega:z<=h),Fs P _ _ (by omega:z+1<=h)]using Q);have Ej:=Hx (p:=f) (m:=w.b) (R:=R) (λ _=>L) N.le tW;cases flag:P.AW (P.AB 1)<;>simp only[Z,D9,IK,flag,zI,tG,tJ];{simpa only[R,p,flag,zI,tG]using Ej};{exact Relation.reflTransGen_swap.mp (by simpa only[R,p,flag,tJ]using Ej)});(have Bb:B3 Z.1.1 Z.2.1:=by have T:=(Ri (by omega) P _ _).mpr ((QI w.lo w.hi N M).mpr w.Fq);cases flag:P.AW (P.AB 1)<;>simp[Z,D9,IK,flag,Fs P _ _ (N.le.trans M),Fs P _ _ M];{exact T};{exact λ e a b=>T e b a});(have G:B8 Z.1 Z.2:=by apply U.lift' (λ X=>X.1);intro X Y⟨q,_,F⟩;exact Jl ((Ii (by omega) V (D4 X).2 (D4 Y).2).mpr ⟨q,F⟩));refine⟨⟨λ E=>Cx.NA (by omega) _ (E▸Bb),CI.XD (h:=h) (p:=p) (by omega) V ⟨by dsimp[p];omega,by dsimp[p];omega⟩ G ?_,Bb⟩,U⟩;intro a b D C r B A v t;exact HK.WC (by omega) V (by dsimp[p];omega) (Qx (by omega) V U) Bb C D r A B t v
end
section
open AE.AN AE.AT
lemma UU{h}(G:3<=h)(P:B2 h)(J:AX h P.AW)(F:P.AB 0<P.AB 1)(E:P.AB 1<h){z:GY P×GY P}(mem:z∈EW P.AW (P.AB 1)):∃w,D9 P w=z:=by letI:=GV (2*h-1) P.AW zS;obtain⟨X,Y⟩:=z;obtain⟨⟨ne,D,Bb⟩,C⟩:=mem;have S:=Qx (by omega) J C;(have strict:y9 (Dq (P.AB 1)) X.1 Y.1:=by rcases S.cases_head with same|⟨Z,first,H⟩;{exact(ne (xL same)).elim};{exact .head' first H});have L(T:GY P):=(J9 T.1).mp (D4 T).2;obtain⟨j,V,U,Q⟩:=OF.WY G P F E strict Bb (L X);obtain⟨a,A,p⟩:=Q (L X) .refl S;obtain⟨b,O,q⟩:=Q (L Y) S .refl;have N{k}(t:k<=h)(T:GY P)(c:Eg P V U k t=T.1):T=E0 P V U k:=xL (c.symm.trans (Fs P _ _ t).symm);have first:=N A X p;have last:=N O Y q;(have M(a b)(K:a<b)(O:b<=h)(R:(X=E0 P V U a/\Y=E0 P V U b)\/(Y=E0 P V U a/\X=E0 P V U b)):∃v,D9 P v=(X,Y):=by(have G0:(X.1=Eg P V U a (K.le.trans O)/\Y.1=Eg P V U b O)\/(Y.1=Eg P V U a (K.le.trans O)/\X.1=Eg P V U b O):=by rcases R with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp[Fs P _ _ (K.le.trans O),Fs P _ _ O]);let v:Du h (P.AB 1):=⟨j,a,b,V,U,K,O,by apply(QI V U K O).mp;apply(Ri (by omega) P _ _).mp;change B3 (Eg P V U a _) (Eg P V U b _);rcases G0 with⟨x,y⟩|⟨y,x⟩<;>rw[<-x,<-y];{exact Bb};{exact λ e h k=>Bb e k h},by by_cases last:b=h;{subst b;exact yO (WI G P F E V U S Bb (G0.elim (λ z=>yP z.2) (λ z=>yO z.2)))};{exact yP (by omega)}⟩;(have n:D9 P v=(X,Y)\/D9 P v=(Y,X):=by rcases R with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>cases flag:P.AW (P.AB 1)<;>simp[D9,IK,v,flag]);refine⟨v,n.elim id (λ B=>?_)⟩;have Au:=(J2 G P J F E v).1.2.1;rw[B]at Au;exact(ne (tR (show X<=Y from D.1) (show Y<=X from Au.1))).elim);rcases t7 a b with K|same|ba;{exact M a b K O (yO ⟨first,last⟩)};{subst b;exact(ne (first.trans last.symm)).elim};{exact M b a ba A (yP ⟨last,first⟩)}
lemma UW{h}(P:B2 h):jK (D9 P):=by(have Z{j k a b}(Y:2<=j)(V:j<h)(S:2<=k)(R:k<h)(Q:a<=h)(O:b<=h)(M:a<=b+1)(L:b<=a+1)(T:E0 P Y V a=E0 P S R b):j=k/\a=b:=by have v:=x5 (λ X:GY P=>Fw (by omega:0<h) P X.1) T;simp only[Fs P _ _ Q,Fs P _ _ O,Eg,O7]at v;obtain rfl:=OF.QX Y V S R Q O (λ _ _ _=>v▸jR);refine⟨rfl,?_⟩;have EB{t}(N:t<h):CM Y V t (by omega)≠CM Y V (t+1) (by omega):=λ U=>(Kv Y V N).1.2 (U▸(Kv Y V N).1.1);by_contra ne;rcases(show b=a+1\/a=b+1 by omega)with rfl|rfl;{exact EB (by omega) v};{exact EB (by omega) v.symm});intro x y T;(have EZ:E0 P x.lo x.hi x.a=E0 P y.lo y.hi y.a/\E0 P x.lo x.hi x.b=E0 P y.lo y.hi y.b:=by cases flag:P.AW (P.AB 1)<;>simpa[D9,IK,flag,xX]using T);have:=x.Fq;have:=y.Fq;obtain⟨j,a⟩:=Z _ _ _ _ (x.lt.le.trans x.bh) (y.lt.le.trans y.bh) (by omega) (by omega) EZ.1;have b:=(Z _ _ _ _ x.bh y.bh (by omega) (by omega) EZ.2).2;cases x;cases y;dsimp at*;simp_all
lemma Yz{h}(Y:3<=h)(P:B2 h)(Z:AX h P.AW)(V:P.AB 0<P.AB 1)(U:P.AB 1<h):(EW (M:=2*h-1) P.AW (P.AB 1)).ncard=if P.AB 1=1 then h else 1:=by let E:=wC (λ w=>(⟨D9 P w,J2 Y P Z V U w⟩:↥(EW P.AW (P.AB 1)))) ⟨λ _ _ X=>UW P (x5 xM X),λ z=>by obtain⟨w,X⟩:=UU Y P Z V U z.2;exact⟨w,xL X⟩⟩;exact(vY E.symm).trans (KG Y)
end
open AE.AN AE.AT
lemma Ys{M}{e f:AQ}(v:AR M f)(h:e∈DQ M zS f)(Z:A0 M e=e):e=f:=by rcases Cj.mp h with Y|rfl;{exact Y};{exact(CP v).symm.trans Z|>.symm}
lemma Kg {n u}(t:2≤n)(Q:AX (n+1) u)
  {z:A9 (2*(n+1)-1) u zS×_}{p}(mem:z∈EW u p):
  0<p∧p≤n∧∀q,z∈EW u q→q=p:=by
 obtain ⟨X,Y⟩:=z
 let M:=2*(n+1)-1
 let A:=A9 M u zS
 have L (T:A):=Ic Q (by omega) T.1 (D4 T).2
 let d (T:A):=(L T).choose
 have Z (T:A):d T∈T.1.AA∧A0 M (d T)=d T:=(L T).choose_spec
 have S (T:A):(d T).1≤n:=by
  obtain ⟨i,G,_⟩:=CH.LF (T.1.AG _ (Z T).1) (Z T).2
  rw [←G];exact qW i.2
 let change (r:vK)(T U:A):=if u r then (d T).1=r∧(d U).1< r else (d T).1< r∧(d U).1=r
 have C2 {T U:A}{e}(ne:d T≠d U)
   (H:∀g,(g∈T.1.AA∧g∉U.1.AA)↔g∈DQ M zS e):d T=e:=by
  have B:d T∉U.1.AA:=λ v=>ne (Jr Q.AZ v (Z U).1 (Z T).2 (Z U).2)
  exact Ys (T.1.AG _ ((H _).mpr (Cj.mpr (yO rfl))).1)
   ((H _).mp ⟨(Z T).1,B⟩) (Z T).2
 have P {T U:A}{r}(path:y8 (FD r) T U):
   d T=d U∨change r T U:=by
  induction path using ReflTransGen.head_induction_on with
  |refl=>exact yO rfl
  |@head T V edge _ later=>
   by_cases F:d T=d V
   ·simpa only [change,F] using later
   obtain ⟨q,E,H⟩:=edge
   obtain ⟨_,_,q,rfl,BS⟩:=(NO Q.AZ).mp
    (show Q9 u _ T.1 V.1 from ⟨(D4 T).2,(D4 V).2,q,E,H⟩)
   have G:=C2 F BS.1;have D:=C2 (yM F) BS.2
   have w:=q.ai
   have N:change q.i T V:=by
    unfold change;rw [G,D];cases flag:u q.i<;>simp [A6,Az,flag,w]
   rcases later with R|next
   ·right;simpa only [change,←R] using N
   unfold change at N next
   split at N<;>simp_all
 have K:d X≠d Y:=by
  have DT:=(CH.Ij (by omega:2≤M) X.1 Y.1).mpr mem.1.2.2
  intro R
  apply CH.RQ (by omega) Q (D4 X) (D4 Y) ?_
   (d X) (Z X).1 (Z X).2 (R ▸ (Z Y).1)
  change (AK X.1 \ AK Y.1).card=2*n-1
  dsimp [M] at DT;omega
 have J {r}(O:(X,Y)∈EW u r):0< r∧r=max (d X).1 (d Y).1:=by
  have N:=(P O.2).resolve_left K
  dsimp only [change,y3,y6] at N
  split at N<;>omega
 have:=S X;have:=S Y
 have C:=J mem
 exact ⟨C.1,by omega,λ q O=>(J O).2.trans C.2.symm⟩
lemma Cl{n u}(C:3<=n)(V:AX (n+1) u):(BZ (2*(n+1)-1) u zS).ncard=2*n:=by letI:=Js (2*(n+1)-1) u zS;let Z(z:Σ i:wL n,↥(EW (M:=2*(n+1)-1) u (i.1+1))):↥(BZ (2*(n+1)-1) u zS):=⟨z.2.1,z.2.2.1⟩;(have O:jJ Z:=by constructor;{rintro⟨i,⟨x,J⟩⟩⟨j,⟨y,H⟩⟩G;obtain rfl:x=y:=x5 xM G;have N:=(Kg (by omega) V J).2.2 _ H;obtain rfl:i=j:=wM (by omega);rfl};{rintro⟨⟨X,Y⟩,ne,U,Bb⟩;obtain T|CG:=FB.PU (by omega) V ne Bb U;{obtain⟨p,S⟩:=T;have L:(X,Y)∈EW u p:=⟨⟨ne,U,Bb⟩,S⟩;obtain⟨F,B,_⟩:=Kg (by omega) V L;exact⟨⟨⟨p-1,by omega⟩,⟨(X,Y),by simpa only[show p-1+1=p by omega]using L⟩⟩,rfl⟩};{omega}});(have R(i:vK)(K:i<n):(EW (M:=2*(n+1)-1) u (i+1)).ncard=if i=0 then n+1 else 1:=by obtain⟨P,A_,Q,E⟩:=Pk V (by omega:0< i+1) (by omega:i+1<n+1);(have D:AX (n+1) P.AW:=by rwa[A_]);have Bs:=Yz (by omega) P D E (by rw[Q];omega);rw[A_,Q]at Bs;simpa using Bs);change vV ↥(BZ (2*(n+1)-1) u zS)=2*n;rw[<-vY (wC Z O),v6];change(∑i:wL n,(EW (M:=2*(n+1)-1) u (i.1+1)).ncard)=2*n;rw[wR (λ i=>(EW (M:=2*(n+1)-1) u (i+1)).ncard) n,k8 rfl (λ i K=>R i (kV.mp K))];obtain⟨m,rfl⟩:∃m,n=m+1:=⟨n-1,by omega⟩;rw[jD];simp;omega
end AL.FA
namespace AL.CH
section
open AN AT AL.Ci G6
lemma R8{u}(Z:AX 3 u):(BZ 5 u zS).ncard=5:=by obtain⟨t⟩:=Is.U1 2 ⟨by decide,by decide⟩ zS u (λ _=>Z.AZ);exact Is.JC7 t
lemma Sz{k u}(Y:3<=k)(Z:AX (k+1) u):(BZ (2*k+1) u zS).ncard=2*k:=by rw[<-show 2*(k+1)-1=2*k+1 by omega];exact FA.Cl Y Z
lemma WS{k u}(V:0<k)(Z:AX (k+1) u):vV (D6 (k+1) u k)=BI k:=by apply Up V Z;change(BZ (2*k+1) u zS).ncard=BI k;by_cases Y:k=1;{subst k;exact Sk Z};by_cases X:k=2;{subst k;exact R8 Z};rw[Sz (by omega) Z];simp[BI,Ay,Y,X]
end
open AN AT AL.Ci G6
lemma Wv{r k}(h:r<k)(u:AF):vV (EL r k u)=0:=by letI:jT (EL r k u):=⟨λ p=>by have b:=LX (by omega:2<=r+2) p.1.1 p.1.2;have e:=p.2.2;omega⟩;simp
end AL.CH
namespace AL.Ci
section
open AT
abbrev K4{M u}(k:vK)(X Y:AJ M u):=(X,Y)∈Ac (As)/\(AK X\AK Y).card=k
def JA3{n u k}(d:↥(Dl n u)):KV n k u d.1≃{z:At d×At d//K4 k z.1.1 z.2.1}where
 toFun p:=by have Z:=kT.mp p.2;exact⟨(⟨p.1.1.1,(Ao _ _).mp (kW.mp Z.1).1⟩,⟨p.1.1.2,(Ao _ _).mp Z.2⟩),p.1.2⟩
 invFun p:=⟨⟨(p.1.1.1,p.1.2.1),p.2⟩,kT.mpr ⟨kW.mpr ⟨(Ao _ _).mpr p.1.1.2,(BV d).2⟩,(Ao _ _).mpr p.1.2.2⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
def Ry{α β:Type*}(P:α->α->Prop):{p:(α×β)×(α×β)//P p.1.1 p.2.1/\p.1.2=p.2.2}≃{p:α×α//P p.1 p.2}×β where
 toFun p:=(⟨(p.1.1.1,p.1.2.1),p.2.1⟩,p.1.1.2)
 invFun z:=⟨((z.1.1.1,z.2),(z.1.1.2,z.2)),z.1.2,rfl⟩
 left_inv:=by rintro⟨⟨⟨x,a⟩,⟨y,b⟩⟩,p,e⟩;cases e;rfl
 right_inv _:=rfl
def JAA{X I:Type*}(g:X->Prop)(q:I->X->Prop)(Y:∀x,g x↔∃i,q i x)(Z:∀{x i j},q i x->q j x->i=j):{x//g x}≃((i:I)×{x//q i x}):=by let f(z:(i:I)×{x//q i x}):{x//g x}:=⟨z.2.1,(Y _).mpr ⟨z.1,z.2.2⟩⟩;refine(wC f ⟨?_,?_⟩).symm;{rintro⟨i,⟨x,p⟩⟩⟨j,⟨y,r⟩⟩U;have V:x=y:=x5 xM U;subst y;cases Z p r;rfl};{rintro⟨x,h⟩;obtain⟨i,T⟩:=(Y x).mp h;exact⟨⟨i,⟨x,T⟩⟩,rfl⟩}
def OR{X A B:Type*}(E:X≃A×B)(q:A->A->Prop):{z:X×X//(E z.1).2=(E z.2).2/\q (E z.1).1 (E z.2).1}≃{z:A×A//q z.1 z.2}×B:=((E.prodCongr E).subtypeEquiv (λ _=>xX)).trans (Ry q)
lemma Th{n u}(P:C_ (n+2) u)(d:↥(Dl n u))(b:zC)(X:At d):Nn P d b X=((Gp P d b).A3 (BP d.1 b X.1 X.2),(Gp P d (!b)).A3 (BP d.1 (!b) X.1 X.2)):=by cases b<;>rfl
def WG{n k u}(X:0<k)(P:C_ (n+2) u)(d:↥(Dl n u)):KV n k u d.1≃(b:zC)×(EL (FG P d b).1 k (M9 P d b)×PL P d (!b)):=by let C:=Gp P d;let E:=Nn P d;let g(z:At d×At d):=K4 k z.1.1 z.2.1;let q(b:zC)(z:At d×At d):=(E b z.1).2=(E b z.2).2/\K4 k (E b z.1).1 (E b z.2).1;(have BF(b:zC)(z:At d×At d):q b z↔BP d.1 (!b) z.1.1 z.1.2=BP d.1 (!b) z.2.1 z.2.2/\K4 k ((C b).A3 (BP d.1 b z.1.1 z.1.2)) ((C b).A3 (BP d.1 b z.2.1 z.2.2)):=by dsimp only[q,E];rw[Th,Th];change((C (!b)).BH u _=(C (!b)).BH u _/\_)↔_;exact xZ (λ _=>((C (!b)).BH u).injective.eq_iff));(have Y(z:At d×At d):g z↔∃b,q b z:=by exact(Ut z.1.1 z.2.1 z.1.2 z.2.2 (λ b=>(FG P d b).1+2) C).trans (tD (λ b=>(BF b z).symm)));(have Z{z:At d×At d}{b c:zC}(s:q b z)(t:q c z):b=c:=by have h:=(Y z).mpr ⟨b,s⟩;exact Us z.1.1 z.2.1 z.1.2 z.2.2 h.2 X ((BF b z).mp s).1 ((BF c z).mp t).1);exact(JA3 d).trans ((JAA g q Y (λ a b=>Z a b)).trans (Equiv.sigmaCongrRight (λ b=>OR (E b) (K4 k))))
end
open AT
lemma Ue {n k:vK}(Y:0<k)(u:AF)(A:vK→vK)
  (X:∀a:wL n,∀v:AF,vV (EL a.1 k v)=A a.1):
  (n-k)*vV (EL n k u)=
   (n+3)*∑a:wL n,A a.1*x4 (n-a.1):=by
 let P:=E4 (n+2) u
 let f (a:wL n):=A a.1*x4 (n-a.1)
 letI:∀m v,wU (AJ m v):=EJ
 have Z (d:↥(Dl n u)):
   vV (KV n k u d.1)=∑b:zC,f (FG P d b):=by
  rw [vY (WG Y P d),v6]
  apply k8 rfl
  intro b _
  change vV (EL (FG P d b).1 k (M9 P d b)×
    AJ ((FG P d (!b)).1+2) (M9 P d (!b)))=_
  rw [v5,X,K8]
  change A _*x4 ((E8 (Gn P d) (!b)).1+1)=_
  rw [Jj]
  dsimp only [f,FG];congr 2
  have:=(E8 (Gn P d) b).2;omega
 calc
  _=∑d:↥(Dl n u),vV (KV n k u d.1):=(V0 n k u).symm
  _=∑d:↥(Dl n u),∑b:zC,f (FG P d b):=k8 rfl (λ d _=>Z d)
  _=_:=No (Pa P) f
end AL.Ci
namespace AL.CH
section
open Ci G6
def F8(q:vK)(f:vK->vK)(a:vK):=if q<=a then f (a-q)else 0
lemma Yg{n q m:vK}(Y:n=q+m)(f:vK->vK):(∑a:wL n,F8 q f a*x4 (n-a))=∑i∈k2 m,f i*x4 (m-i):=by subst n;rw[wR (λ i=>F8 q f i*x4 (q+m-i)) _,Finset.sum_range_add];(have left:∑i∈k2 q,F8 q f i*x4 (q+m-i)=0:=by exact jB (λ i Z=>by simp[F8,fO.mpr (kV.mp Z)]));rw[left,f3];apply k8 rfl;intro i Z;simp[F8,show q+m-(q+i)=m-i by omega]
lemma T2{B:vK->Type*}(q s BR:vK)(F:(r:vK)->B r->vK)(X:∀r,r<q->∀b,F r b=0)(Z:∀b,F q b=BR)(De:∀r,q<r->∀b(H:vK->vK),(∀i:wL r,∀v,F i v=H i)->(r-q)*F r b=(r+s+1)*∑i:wL r,H i*x4 (r-i))(r)(b:B r):F r b=F8 q (λ i=>BR*CS (q+s) i) r:=by induction r using q8 with|h r U=>by_cases V:r<q;{simp[F8,fO.mpr V,X r V b]};obtain rfl|hi:=tC (Nat.le_of_not_lt V);{simp[F8,CS,Z]};obtain⟨m,rfl⟩:∃m,r=q+(m+1):=⟨r-q-1,by omega⟩;let G i:=BR*CS (q+s) i;have AY:=De _ hi b (F8 q G) (λ i=>U i i.2);rw[Yg rfl]at AY;(have Y:(∑i∈k2 (m+1),G i*x4 (m+1-i))=BR*∑i∈k2 (m+1),CS (q+s) i*x4 (m+1-i):=by simp[G,q3,k1]);rw[Y,show q+(m+1)+s+1=m+(q+s)+2 by omega,q5,<-XP]at AY;simp only[F8,show q<=q+(m+1)by omega,tI,vT];rw[vT,q5]at AY;exact qI (by omega:0< m+1) AY
end
section
open AN AT AL.Ci
def JCQ{I:Type*}(F:I->Type*)(r:I):(∀t,F t)≃F r×((t:{i:I//i≠r})->F t.1):=by exact wE r F
section
variable{h u}(Z:AX h u)(a:wL h){l}(lo:0<l)(hi:l<h)
include Z a lo hi
abbrev KO(k:vK):=let D:=HA Z a lo hi;{p:AU.DG D×AU.DG D//LH k (AU.B5 p.1) (AU.B5 p.2)}
def K7:(Ir Z a lo hi).Ct Z:=⟨G_ Z (Cf Z a l) zH zH,by unfold AU.DL;rw[L3]⟩
def KD:AS (2*h-1) (CT (2*h-1) u (HA Z a lo hi).BC (K7 Z a lo hi).1) (2*(h-l+1)-1):=AS.FY (by have z:=Nd Z a lo hi zH zH;simp only[tG,reduceCtorEq]at z;change _=2*(h-l+1)-1+1;rw[show 2*(h-l+1)-1+1=2*(h-l+1)by omega];exact z)
abbrev Mb:=let S:=Ir Z a lo hi;let r:=K7 Z a lo hi;(t:{q:S.Ct Z//q≠r})->S.DF Z t.1
def WR(k:vK):let C:=KD Z a lo hi;let v:=AS.Br (2*(h-l+1)-1) (u∘C.AH);KO Z a lo hi k≃D6 (h-l+1) v k×Mb Z a lo hi:=by let D:=HA Z a lo hi;let S:=Ir Z a lo hi;let r:=K7 Z a lo hi;(have T:0<h:=by omega);have V:S.B9 Z r.1=r.1:=L3 Z a lo hi zH zH;let C:=KD Z a lo hi;let F:=S.Cm T Z;let E:=S.G1 T Z r V C;let W:=F.trans ((JCQ (S.DF Z) r).trans (E.prodCongr (wF (Mb Z a lo hi))));have U(X Y:AU.DG D):=XS T Z X Y r V (by omega:0<h-l+1) C k;have OR(X Y:AU.DG D):(W X).2=(W Y).2↔∀t,t≠r->F X t=F Y t:=⟨λ e t ne=>x7 e ⟨t,ne⟩,λ f=>funext λ t=>f t.1 t.2⟩;exact((W.prodCongr W).subtypeEquiv (λ p=>(U p.1 p.2).trans (x0 λ _=>(OR p.1 p.2).symm))).trans (Ci.Ry (LH k))
end
end
section
open AN AT
def WE{I:Type*}(F:I->Type*)(r:I)(Z:∀i,i≠r->xP (F i)):(∀i,F i)≃F r:=by letI:∀i:{t:I//t≠r},xP (F i.1):=λ i=>Z i.1 i.2;exact(wE r F).trans (Equiv.prodUnique _ _)
def Ym {ι h u} [wU ι] {D:CV ι (2*h-1) u}
    (S:AU D) (Z:AX h u) (t:S.Ct Z)
    (X:(AS.Dr (2*h-1) (CT (2*h-1) u D.BC t.1)).card=0):
    xP (S.DF Z t):=by
  have V {x} (Y:x≤2*h-1) (BV:CT (2*h-1) u D.BC t.1 x):wJ:=by
    have T:=kA.mpr ⟨x,AS.Cv.mpr ⟨Y,BV⟩⟩
    omega
  let A:D.CY t.1:=
    { AA:=∅
      AG:=by simp
      Aj:=by simp
      BX:=λ _ v _ y _ => (V v.2 y).elim }
  exact { default:=⟨A,by simp [A]⟩,uniq:=λ B => xL (Bh.ext
    (Set.eq_empty_iff_forall_notMem.mpr (λ e U => V (B.1.AG e U).1.2 (B.1.AG e U).2.2))) }
section
variable{h u}(Z:AX h u)(a:wL h){l}(lo:0<l)(hi:l<h)
include Z a lo hi
lemma JAP:∃v,yN (Mb Z a lo hi≃AJ l v):=by let S:=Ir Z a lo hi;let Y:=G_ Z (Cf Z a l);let r:=K7 Z a lo hi;let t:S.Ct Z:=⟨Y zS zH,S.N2 Z⟩;(have Q:0<h:=by omega);have P(b c:zC):S.B9 Z (Y b c)=Y c b:=L3 Z a lo hi b c;have V:Y zH zS≠Y zS zH:=λ e=>zJ (x7 e zH);(have X:S.B9 Z t.1≠t.1:=by change S.B9 Z (Y zS zH)≠_;rw[P];exact V);let I:={q:S.Ct Z//q≠r};let R:I:=⟨t,λ e=>zJ (x7 (x5 xM e) zH).symm⟩;(have U(w:I)(T:w≠R):w.1.1=Y zS zS:=by obtain⟨b,c,e⟩:=WW Z Q (IB Z a lo hi) w.1.1;change w.1.1=Y b c at e;cases b<;>cases c;{exact(w.2 (xL e)).elim};{(have m:S.DL Z (S.B9 Z t.1):=by change S.DL Z (S.B9 Z (Y zS zH));rw[P,<-e];exact w.1.2);exact(X (S.Ki Q Z t.2 m)).elim};{exact(T (xL (xL e))).elim};{exact e});let E:=WE (λ w:I=>S.DF Z w.1) R (λ w T=>Ym S Z w.1 (by rw[U w T];exact Nd Z a lo hi zS zS));let C:=AS.FY (Nd Z a lo hi zS zH);exact⟨_,⟨E.trans (S.Kb Z t X C)⟩⟩
lemma JAO:vV (Mb Z a lo hi)=x4 (l-1):=by obtain⟨v,⟨E⟩⟩:=JAP Z a lo hi;rw[vY E];simpa only[q9 lo]using Na (l-1) v
lemma Ve(k:vK):let C:=KD Z a lo hi;let v:=AS.Br (2*(h-l+1)-1) (u∘C.AH);AX (h-l+1) v/\vV (KO Z a lo hi k)=vV (D6 (h-l+1) v k)*x4 (l-1):=by let C:=KD Z a lo hi;let S:=Ir Z a lo hi;have Y:=L3 Z a lo hi zH zH;refine⟨C.LV Z (λ _=>S.In (by omega) Z Y),?_⟩;rw[vY (WR Z a lo hi k),v5,JAO]
end
end
section
open AN AT
def Wt {h u}(Z:AX h u)(k:vK):
  ((p:D6 h u k)×Gz Z p.1.1 p.1.2) ≃
   ((g:BJ h)×(a:wL h)×KO Z a (by have:=g.2.1;omega) g.2.2 k):=by
 let J2 (g:Gm h)(p:D6 h u k)(V:Cf Z g.2 g.1.1∈p.1.1.1.AA∧Cf Z g.2 g.1.1∈p.1.2.1.AA):
   KO Z g.2 (by have:=g.1.2.1;omega) g.1.2.2 k:=by
  let D:=HA Z g.2 (by have:=g.1.2.1;omega:0< g.1.1) g.1.2.2
  have BV (T:AU.CZ (2*h-1) u)(mem:Cf Z g.2 g.1.1∈T.1.AA):
    ∀j,D.BC j∈T.1.AA:=by
   intro j;cases j
   ·exact mem
   ·exact T.2 _ _ mem
  let X:AU.DG D:=⟨⟨p.1.1.1,BV _ V.1⟩,p.1.1.2⟩
  let Y:AU.DG D:=⟨⟨p.1.2.1,BV _ V.2⟩,p.1.2.2⟩
  exact ⟨(X,Y),p.2⟩
 exact {
  toFun:=λ z=>⟨z.2.1.1,z.2.1.2,J2 z.2.1 z.1 z.2.2⟩
  invFun:=λ z=>
   let d:=z.2.2
   let p:D6 h u k:=⟨(AU.B5 d.1.1,AU.B5 d.1.2),d.2⟩
   ⟨p,⟨(z.1,z.2.1),d.1.1.1.2 zH,d.1.2.1.2 zH⟩⟩
  left_inv:=by rintro ⟨p,⟨⟨g,a⟩,h⟩⟩;rfl
  right_inv:=by rintro ⟨g,a,d⟩;rfl}
end
open AN AT AL.Ci G6
lemma We {h u k}(T:2≤h)(S:0<k)(Z:AX h u)
  (H:vK→vK)
  (R:∀i:wL (h-2),∀v,AX (i.1+2) v→vV (D6 (i.1+2) v k)=H i.1):
  (h-1-k)*vV (D6 h u k)=
   h*∑i:wL (h-2),H i.1*x4 (h-2-i.1):=by
 letI:∀M v,wU (AJ M v):=EJ
 let summand (i:wL (h-2)):=H i.1*x4 (h-2-i.1)
 have X (g:BJ h)(a:wL h):
   vV (KO Z a (by have:=g.2.1;omega:0< g.1) g.2.2 k)=
    summand (HD h g):=by
  have P:=g.2.1;have V:=g.2.2
  have U:0< g.1:=by omega
  let C:=KD Z a U V
  let v:=AS.Br (2*(h-g.1+1)-1) (u ∘ C.AH)
  have succ:(HD h g).1+2=h-g.1+1:=by dsimp [HD];omega
  obtain ⟨Q,Bs⟩:=Ve Z a U V k
  have Y:=R (HD h g) v
  rw [succ] at Y
  rw [Bs,Y Q]
  dsimp [summand,HD]
  rw [show h-2-(h-g.1-1)=g.1-1 by omega]
 calc
  _=vV ((p:D6 h u k)×Gz Z p.1.1 p.1.2):=(VM T Z S).symm
  _=_:=vY (Wt Z k)
  _=∑g:BJ h,∑a:wL h,summand (HD h g):=by simp_rw [v6,X]
  _=_:=No ((HD h).prodCongr (wF (wL h))) summand
lemma XQ{r k}(Z:0<r)(CG:r<k)(u:AF):vV (D6 (r+1) u k)=0:=by letI:jT (D6 (r+1) u k):=⟨λ p=>by have b:=LX (by omega:2<=2*(r+1)-1) p.1.1.1 p.1.2.1;have e:=p.2.2.2;omega⟩;simp only[v4]
end AL.CH
end AE
namespace AP.MF
open Finset
open scoped Classical
variable{m:vK}[NeZero m]
def BS(S:wX (wL m))(Bt:vK->wL m)(i:vK):Prop:=∃a∈S,∃b∈S,((b-a).1>0)/\(S.filter (λ v=>(v-a).1<(b-a).1)).card=i+1/\a=Bt ((b-a).1-1)
def Fv(S:wX (wL m))(Bt:vK->wL m)(i:vK)(a:wL m):Prop:=a∈S/\∃b∈S,((b-a).1>0)/\(S.filter (λ v=>(v-a).1<(b-a).1)).card=i+1/\a=Bt ((b-a).1-1)
def C3(S:wX (wL m))(d:wL m):=S.image (λ a=>a+d)
lemma K2(S:wX (wL m))(a:wL m)(i:vK)(lt:i+1<S.card):∃! b,b∈S/\0<(b-a).1/\(S.filter (λ v=>(v-a).1<(b-a).1)).card=i+1:=by let f:=λ v:wL m=>(v-a).1;let C:=λ b=>S.filter (λ v=>f v<f b);(have Y(b)(Z:b∈S):(C b).card<S.card:=by apply w9;exact⟨filter_subset _ _,λ h=>(tZ _) (kP.mp (h Z)).2⟩);let AB:↥S->wL S.card:=λ b=>⟨(C b.1).card,Y _ b.2⟩;(have AY(x y:↥S)(h:f x.1<f y.1):(AB x).1<(AB y).1:=by change(C x.1).card<(C y.1).card;apply w9;constructor;{intro z V;obtain⟨V,Z⟩:=kP.mp V;exact kP.mpr ⟨V,Z.trans h⟩};{intro U;have P:x.1∈C y.1:=kP.mpr ⟨x.2,h⟩;exact(tZ _) (kP.mp (U P)).2});(have inj:jK AB:=by intro x y X;rcases t7 (f x.1) (f y.1)with h|h|h;{have:=AY x y h;rw[X]at this;exact(tZ _ this).elim};{have t:x.1-a=y.1-a:=wM h;apply xL;simpa using x5 (·+a) t};{have:=AY y x h;rw[X]at this;exact(tZ _ this).elim});have T:=(jF AB).mpr ⟨inj,by simp⟩;obtain⟨⟨b,Z⟩,X⟩:=T.2 ⟨i+1,lt⟩;have Q:(C b).card=i+1:=x5 wS X;(have R:0<f b:=by obtain⟨v,O⟩:=kA.mp (show 0<(C b).card by omega);exact(yK _).trans_lt (kP.mp O).2);refine⟨b,⟨Z,R,Q⟩,?_⟩;intro v h;have e:AB ⟨v,h.1⟩=AB ⟨b,Z⟩:=wM (h.2.2.trans Q.symm);exact x5 xM (inj e)
lemma SE(S:wX (wL m))(a b d:wL m):((C3 S d).filter (λ v=>(v-(a+d)).1<((b+d)-(a+d)).1)).card=(S.filter (λ v=>(v-a).1<(b-a).1)).card:=by rw[C3,filter_image,w6 _ (λ _ _ h=>xU h)];simp[xV]
lemma JAY(S:wX (wL m))(Bt:vK->wL m)(i:vK)(lt:i+1<S.card)(X:∀d a b,Fv (C3 S d) Bt i a->Fv (C3 S d) Bt i b->a=b):(univ.filter (λ d=>BS (C3 S d) Bt i)).card=S.card:=by let next(a):=zV (K2 S a i lt);have Y(a):next a∈S/\0<(next a-a).1/\(S.filter (λ v=>(v-a).1<(next a-a).1)).card=i+1:=(zW (K2 S a i lt)).1;let B6(a:wL m):=Bt ((next a-a).1-1)-a;(have Z(a)(V:a∈S):Fv (C3 S (B6 a)) Bt i (a+B6 a):=by refine⟨kR _ V,next a+B6 a,kR _ (Y a).1,?_,(SE S a (next a) (B6 a)).trans (Y a).2.2,?_⟩;{rw[xV];exact(Y a).2.1};{rw[xV];simp[B6]});symm;apply w2 (λ a _=>B6 a);{intro a V;exact kP.mpr ⟨k0 _,a+B6 a,Z a V⟩};{intro a V b U e;have q:=Z a V;change B6 a=B6 b at e;rw[e]at q;exact xU (X _ _ _ q (Z b U))};{intro d T;obtain⟨A,R,B,Q,p,r,t⟩:=(kP.mp T).2;obtain⟨a,V,rfl⟩:=kQ.mp R;obtain⟨b,U,rfl⟩:=kQ.mp Q;rw[SE]at r;rw[xV]at p t;have P:b=next a:=(zW (K2 S a i lt)).2 b ⟨U,p,r⟩;refine⟨a,V,?_⟩;rw[P]at t;simp[B6,<-t]}
lemma Rq{Z:Type*}[jE Z](p:Z->Prop):(univ.filter p).card=∑z,if p z then 1 else 0:=by rw[<-sum_filter];simp
lemma JCC {F:Type*} [jE F](V:F→wX (wL m))
  (Bt:vK→wL m)(i q:vK)(lt:i+1<q)
  (CB:∀z,(V z).card=q)(Y:wL m→z8 F)
  (X:∀d z,V (Y d z)=C3 (V z) d)
  (Z:∀z a b,Fv (V z) Bt i a→Fv (V z) Bt i b→a=b):
  m*(univ.filter (λ z=>BS (V z) Bt i)).card=q*jG F:=by
 let w:=λ z d=>if BS (C3 (V z) d) Bt i then (1:vK) else 0
 have E3 (z):∑d,w z d=q:=by
  have u:∀d a b,Fv (C3 (V z) d) Bt i a→
    Fv (C3 (V z) d) Bt i b→a=b:=by
   intro d
   rw [← X d z]
   exact Z _
  have h:=JAY (V z) Bt i (by rw [CB];exact lt) u
  rw [Rq,CB] at h
  exact h
 have U (d):∑z,w z d=(univ.filter (λ z=>BS (V z) Bt i)).card:=by
  rw [Rq]
  apply Fintype.sum_equiv (Y d)
  intro z
  simp only [w,X]
 calc
  _=∑d,∑z,w z d:=by simp [U]
  _=∑z,∑d,w z d:=sum_comm
  _=_:=by simp [E3,fK]
end AP.MF
namespace AP.Ah
open AE
structure Perm(N:vK)(u:AF)where
 val:vK->vK
 AO:∀i,i<N->val i<N
 B0:∀i,N<=i->val i=i
 inj:∀i j,i<N->j<N->val i=val j->i=j
 Cr:∀a k b,a<k->k<b->b<N->val b<val a->(u (k+1)=zS->val b<val k)/\(u (k+1)=zH->val k<val a)
variable{N n:vK}{u:AF}
lemma Perm.ext{p q:Perm N u}(h:∀i,i<N->p.1 i=q.1 i):p=q:=by(have e:p.1=q.1:=by funext i;rcases t4 i N with a|a;{exact h i a};{rw[p.B0 i a,q.B0 i a]});cases p;cases q;congr
def J6(p:Perm N u):=∀i,i<N->p.1 (N-1-i)+p.1 i=N-1
abbrev BQ(n:vK)(u:AF):={p:Perm (2*n) u//J6 p}
def Ax(p:Perm N u)(t:vK):=∀i,i<N->(p.1 i<t↔i<t)
def BL(p:Perm N u):=∀t,0<t->t<N->¬Ax p t
def Cs(p:Perm N u)(t:vK):=Ax p t/\∀s,0< s->s<t->¬Ax p s
def A5(u:AF)(t:vK):AF:=λ i=>u (t+i)
end AP.Ah
namespace AP.E_
open PowerSeries Finset
def CS(p m:vK):=(2*m+p).choose m
def CK:vK⟦X⟧:=yS+y0 vK yS*X
lemma Iq (m:vK):yV m CK=CS 0 m:=by
 have Z (S:vK⟦X⟧):yV m (y0 vK S*X)=yV m S*m:=by
  cases m with
  |zero=>simp
  |succ m=>rw [yY,yW];simp
 rw [CK,t8,Z,yT]
 change x4 m+x4 m*m=(2*m+0).choose m
 rw [vU]
 change x4 m+x4 m*m=qB m
 rw [←f0]
 ring
section
variable(p m:vK)
lemma Fh:yV m (CK*yS ^p)=CS p m:=by
 induction m generalizing p with
 |zero=>simp [CS,yZ,CK]
 |succ m Z=>
  induction p with
  |zero=>simpa only [pow_zero,fN] using Iq (m+1)
  |succ p Y=>
   have split:CK*yS^(p+1)=
     CK*yS^p+(CK*yS^(p+2))*X:=by
    calc
     _=(CK*yS^p)*(yS^2*X+1):=by
      rw [yU,fX];ring
     _=_:=by ring
   rw [split,t8,yY,Y,Z]
   unfold CS
   rw [show 2*(m+1)+(p+1)=(2*m+(p+2))+1 by omega,
    show 2*(m+1)+p=2*m+(p+2) by omega,
    qG]
   simp only [Nat.succ_eq_add_one]
   omega
end
lemma XW:y0 vK yS=CK*yS ^2:=by
 have Z:=x5 (y0 vK) yU
 rw [t8,derivative_one,xW,z5,derivative_X,fY,
  fY,fN,y1] at Z
 let D:=y0 vK yS
 have GF:D*yS=CK*yS ^2+
   D*yS ^2*X:=by
  calc
   D*yS=(yS ^2+X*(2*yS*D))*
     yS:=by
    have V:D=yS ^2+X*(2*yS*D):=by
     simpa [D,fY,two_mul,xT,fI] using Z.symm
    exact x5 (·*yS) V
   _=_:=by unfold CK D;ring
 have Y:D*yS=D+D*yS ^2*X:=by
  calc
   _=D*(yS ^2*X+1):=by rw [yU]
   _=_:=by ring
 ext i
 have h:=x5 (yV i) (Y.symm.trans GF)
 simp only [t8] at h
 exact vQ h
lemma Z1 (p r:vK):
  yV r (yS ^(p+1))+(2*r+p).choose (r+p+1)=CS p r:=by
 have Z:CK*yS ^p=
   yS ^(p+1)+(CK*yS ^(p+2))*X:=by
  calc
   _=(yS+(CK*yS ^2)*X)*yS ^p:=by
    rw [← XW];rfl
   _=_:=by ring
 rw [←Fh,Z,t8]
 congr 1
 cases r with
 |zero=>simp
 |succ r=>
  rw [yY,Fh,CS,show 2*(r+1)+p=2*r+(p+2) by omega]
  apply qH
  omega
def E7(U:vK->vK)(r:vK):vK:=U r-∑i∈k2 r,x4 i*U (r-1-i)
lemma De (F:vK⟦X⟧)(r:vK):
  E7 (λ a=>yV a (F*yS)) r=yV r F:=by
 have Z:F*yS=F+(yS*(F*yS))*X:=by
  calc
   _=F*(yS^2*X+1):=by rw [yU]
   _=_:=by ring
 unfold E7
 cases r with
 |zero=>simp [yZ]
 |succ r=>
  conv_lhs=>lhs;dsimp only;rw [Z,t8,yY,coeff_mul,
   w1
    (f:=λ i j=>yV i yS*yV j (F*yS))]
  simp
def Cl(k r:vK):=(2*r+k).choose r
def EO(k r:vK):=yV r (yS^(k+1))
lemma JBN{m k:vK}(Z:1<=k)(Y:k<=m):E7 (Cl k) (m-k)=(2*m-k-1).choose (m-1):=by obtain⟨p,rfl⟩:=qL (show k≠0 by omega);(have E:Cl (p+1)=λ a=>yV a ((CK*yS^p)*yS):=by funext a;rw[fJ,<-fX,Fh];rfl);rw[E,De,Fh,CS,show 2*(m-(p+1))+p=2*m-(p+1)-1 by omega];apply qH;omega
lemma X3{m k:vK}(Z:1<=k)(Y:k<=m):E7 (EO k) (m-k)+(2*m-k-1).choose m=(2*m-k-1).choose (m-1):=by(have E:EO k=λ a=>yV a (yS^k*yS):=by funext a;rw[EO,fX]);rw[E,De];obtain⟨p,rfl⟩:=qL (show k≠0 by lia);have h:=Z1 p (m-(p+1));unfold CS at h;rw[show 2*(m-(p+1))+p=2*m-(p+1)-1 by lia,show m-(p+1)+p+1=m by lia]at h;rw[h];apply qH;lia
lemma YI(m:vK)(h:0< m):E7 (Cl 0) m=(2*m-1).choose (m-1):=by obtain⟨r,rfl⟩:=qL (show m≠0 by lia);(have Z:(∑i∈k2 (r+1),x4 i*Cl 0 (r-i))=(2*r+1).choose r:=by change _=CS 1 r;rw[<-Fh,pow_one,fK,coeff_mul,w1 (f:=λ i j=>yV i yS*yV j CK)];apply k8 rfl;intro i _;rw[yT,Iq];rfl);unfold E7;rw[show r+1-1=r by lia,Z,Cl,vU];rw[show 2*(r+1)-1=2*r+1 by lia,show 2*(r+1)=2*r+1+1 by lia,qG];simp only[Nat.succ_eq_add_one,Nat.choose_symm_half];lia
end AP.E_
namespace AP.Ah
open AE
open scoped Classical
open Finset
variable{N n:vK}{u:AF}
instance JDC(N:vK)(u:AF):wU (Perm N u):=by let f:Perm N u->(wL N->wL N):=λ p i=>⟨p.1 i.1,p.AO i.1 i.2⟩;apply wW f;intro p q e;exact Perm.ext λ i Z=>x5 wS (x7 e ⟨i,Z⟩)
lemma JCF{p:Perm N u}(Z:J6 p){t:vK}(h:Ax p t):Ax p (N-t):=by intro i Y;have r:=Z i Y;have s:=h (N-1-i) (by omega);omega
lemma YL{p:Perm N u}{s t:vK}(Z:0< s)(Y:0<t)(h:Cs p s)(g:Cs p t):s=t:=by rcases t7 s t with a|a|a;{exact(g.2 s Z a h.1).elim};{exact a};{exact(h.2 t Y a g.1).elim}
lemma Oe{T:Type}[wU T](f:T->Perm N u)(b:vK)(lt:b<N)(V:∀x,¬BL (f x)->∃t,0<t/\t<=b/\Ax (f x) t):vV T=vV {x//BL (f x)}+∑i:wL b,vV {x//Cs (f x) (i.1+1)}:=by let Z:={x//BL (f x)};let Y(i:wL b):={x//Cs (f x) (i.1+1)};let X:Z⊕(Σ i,Y i)->T:=Sum.elim xM (λ p=>p.2.1);(have R(a:Z)(i:wL b)(y:Y i)(h:a.1=y.1):wJ:=by have e:=a.2;change BL (f a.1)at e;rw[h]at e;exact e (i.1+1) (by omega) (by have:=i.2;omega) y.2.1);(have S:jJ X:=by constructor;{rintro(a|⟨i,y⟩)(P|⟨j,z⟩)e;{exact x5 Sum.inl (xL e)};{exact(R a j z e).elim};{exact(R P i y e.symm).elim};{change y.1=z.1 at e;have g:Cs (f y.1) (i.1+1):=y.2;rw[e]at g;have Q:i=j:=wM (yE (YL (by omega) (by omega) g z.2));subst j;obtain rfl:y=z:=xL e;rfl}};{intro x;by_cases h:BL (f x);{exact⟨.inl ⟨x,h⟩,rfl⟩};let U:=V x h;obtain⟨p,l,c⟩:=qT U;let i:wL b:=⟨qM U-1,by omega⟩;(have g:Cs (f x) (qM U):=by refine⟨c,?_⟩;intro s O M L;exact qR U M ⟨O,by omega,L⟩);have Q:i.1+1=qM U:=q9 p;exact⟨.inr ⟨i,⟨x,Q.symm▸g⟩⟩,rfl⟩});rw[<-vY (wC X S),v8,v6]
lemma Ww(N:vK)(u:AF):vV (Perm (N+1) u)=vV {p:Perm (N+1) u//BL p}+∑i:wL N,vV {p:Perm (N+1) u//Cs p (i.1+1)}:=by apply Oe (λ p=>p) N (by omega);intro p h;unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;exact⟨t,a,by omega,v⟩
lemma Y5(Z:0<n)(u:AF):vV (BQ n u)=vV {p:BQ n u//BL p.1}+∑i:wL n,vV {p:BQ n u//Cs p.1 (i.1+1)}:=by apply Oe (λ p:BQ n u=>p.1) n (by lia);intro p h;unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;rcases tU t n with l|l;{exact⟨t,a,l,v⟩};{exact⟨2*n-t,by lia,by lia,JCF p.2 v⟩}
lemma Hz(Z:AN.A1 (2*n+1) u){t}(Y:t<=n):AN.A1 (2*(n-t)+1) (A5 u t):=by intro i X V;unfold A5;rw[show t+(2*(n-t)+1-i)=2*n+1-(t+i)by lia];exact Z _ (by lia) (by lia)
lemma JBU(n:vK):x4 (n+1)=x4 n+∑i:wL n,x4 i.1*x4 (n-i.1):=by rw[catalan_succ,wQ];simp[vM]
end AP.Ah
namespace AP
open AE AE.Cz AE.AL AE.AN
open OMA.S_oeis_a344717
open scoped Classical
variable{n:vK}{x y:W n}{c:jU (wL n)}
lemma L8(i:wL n){l:An n}(Z:(cox n).IsReduced l)(Y:(cox n).wordProd l=x):i∉l↔EE i x:=by subst x;exact⟨NC i l,JT.Rs Z⟩
lemma OB:FullSupport x↔∀i:wL n,¬EE i x:=by constructor;{intro h i X;obtain⟨l,Z,Y⟩:=(cox n).exists_isReduced x;exact(L8 i Z Y.symm).mpr X (h l Z Y.symm i)};{intro h l Z Y i;exact zU λ X=>h i ((L8 i Z Y).mp X)}
lemma OS(h:WeakLE x y)(V:FullSupport x):FullSupport y:=by obtain⟨p,Y,Z⟩:=(cox n).exists_isReduced x;obtain⟨q,U,X⟩:=(cox n).exists_isReduced (x⁻¹*y);(have e:(cox n).wordProd (p++q)=y:=by rw[CoxeterSystem.wordProd_append,<-Z,<-X,mul_inv_cancel_left]);(have r:(cox n).IsReduced (p++q):=by change(cox n).length ((cox n).wordProd (p++q))=(p++q).length;rw[e,List.length_append,<-Y.eq,<-U.eq,<-Z,<-X];exact Eq.symm h);exact OB.mpr λ i T=>(L8 i r e).mpr T (j8 _ (V p Y Z.symm i))
def UC(c:An n)(x y:W n):Prop:=Sortable c x/\Sortable c y/\WeakLE x y/\∀u v:W n,Sortable c u->Sortable c v->WeakLE x u->WeakLE u y->WeakLE x v->WeakLE v y->WeakLE u v\/WeakLE v u
lemma YQ:LinearInterval c x y↔UC c x y/\FullSupport x:=by constructor;{rintro⟨⟨Y,Z⟩,⟨X,_⟩,h,r⟩;exact⟨⟨Y,X,h,λ u v V U T R S Q=>r u v ⟨V,OS T Z⟩ ⟨U,OS S Z⟩ T R S Q⟩,Z⟩};{rintro⟨⟨Y,X,h,r⟩,Z⟩;exact⟨⟨Y,Z⟩,⟨X,OS h Z⟩,h,λ u v V U=>r u v V.1 U.1⟩}
lemma JC9(Z:DX c){H:JT.FI n}{b:vK}(w:JT.KX c H b x):FullSupport x↔∀i,0<H i:=by rw[OB];exact tF λ i=>by rw[<-L8 i w.2.1 w.2.2,JT.L6 (w.1 i) (Z.2 i),Nat.pos_iff_ne_zero]
def HV(w:W n)(t:vK):Prop:=∀a:Ae n,(A7 n w⁻¹ a).1<t↔a.1<t
lemma O0(i:wL n):HV x (i.1+1)↔EE i x:=by constructor;{intro Z a;have b:=Z (A7 n x a);simpa only[t9,Equiv.Perm.inv_def,wI,qX]using b.symm};{intro Z a;have b:=Z (A7 n x⁻¹ a);simpa only[t9,Equiv.Perm.inv_def,wA,qX]using b.symm}
lemma Zp{t:vK}(h:HV x t):HV x (2*n-t):=by intro a;have b:=h (BU a);rw[FR]at b;simp only[BU]at b;have Z:=a.2;have Y:=(A7 n x⁻¹ a).2;omega
lemma QM:FullSupport x↔∀t:vK,0<t->t<2*n->¬HV x t:=by rw[OB];constructor;{intro h t X Y Z;by_cases l:t<=n;{let i:wL n:=⟨t-1,by lia⟩;apply h i;rw[<-O0,show i.1+1=t by dsimp[i];lia];exact Z};{let i:wL n:=⟨2*n-t-1,by lia⟩;apply h i;rw[<-O0,show i.1+1=2*n-t by dsimp[i];lia];exact Zp Z}};{intro h i e;exact h (i.1+1) (by lia) (by have:=i.2;lia) ((O0 i).mpr e)}
section
variable{M t a b:vK}{u:AF}
lemma Ol(S:a<b)(R:b<=M)(X:Dz (Am M u id t) a b):BA M u (a,b)↔¬(0<t/\t+1<M/\a<=t/\t<b):=by rw[E9 u S R];rcases X with⟨Q,P,Z⟩;simp only[Am,id_eq]at Q P Z;constructor;{rintro⟨s,O,N,Y⟩⟨L,K,J,T⟩;(have F:s=zS:=by by_cases h:a=t;{subst a;have:=O L;grind};{have H:=Z t (by omega) T;have G:=Y t (by omega) T;cases s<;>grind});subst s;by_cases h:b=t+1;{subst b;have:=N K;grind};{have H:=Z (t+1) (by omega) (by omega);have G:=Y (t+1) (by omega) (by omega);grind}};{intro h;by_cases E:t=0\/t<a;{refine⟨zH,?_,?_,?_⟩;{intro _;grind};{intro _;grind};{intro z V U;have:=Z z V U;grind}};{refine⟨zS,?_,?_,?_⟩;{intro _;grind};{intro _;grind};{intro z V U;have:=Z z V U;grind}}}
lemma KM(T:a<b)(S:b<=M)(Z:Dz (Am M u id t) a b)(R:a<=t)(Q:t<b){z}(U:A2 M z):BO u (a,b) z=zS↔z<=t:=by rcases Z with⟨Y,X,V⟩;simp only[Am,id_eq]at Y X V;unfold A2 at U;simp only[BO];split_ifs<;>grind
end
lemma MI(c:An n)(w:W n)(t:vK)(h:HV w t){a b:vK}(U:a<b)(Y:b<=2*n+1):Dz (Am (2*n+1) (AW c) (CL (Cg n w)) t) a b↔Dz (Am (2*n+1) (AW c) id t) a b:=by(have Z(j:vK)(le:j<=2*n+1):Am (2*n+1) (AW c) (CL (Cg n w)) t j↔Am (2*n+1) (AW c) id t j:=by by_cases e:j=0\/j=2*n+1;{rcases e with e|e<;>simp[Am,e]};let i:Ae n:=⟨j-1,by omega⟩;(have X:i.1+1=j:=by dsimp[i];omega);(have V:CL (Cg n w) j<=t↔j<=t:=by rw[<-X,Fd];exact h i);simp only[Am,V,id_eq]);unfold Dz;rw[Z a (by omega),Z b Y];apply x0;intro _;apply x0;intro _;exact tF λ j=>tO λ _=>tO λ _=>not_congr (Z j (by omega))
open Finset(mem_Iic mem_image)
open Nat(succ_lt_succ zero_le)
lemma PE{M s}(P:vK->Prop)(U:P 0)(Y:P M)(X:s<M):∃l r,l<=s/\s<r/\r<=M/\Dz P l r:=by let l:=qN P s;have Z:∃r,s<r/\P r:=⟨M,X,Y⟩;obtain⟨T,S⟩:=qT Z;refine⟨l,qM Z,qP s,T,qS Z ⟨X,Y⟩,qQ (zero_le s) U,S,?_⟩;intro i R Q V;by_cases k:i<=s;{exact(qO R k) V};{exact(qR Z Q) ⟨by omega,V⟩}
lemma KQ{N:vK}(p:z8 (wL N))(l:wL N)(Q:∀x y,x<=l->l<y->p x<p y):∀x,p x<=l↔x<=l:=by let S:=wZ l;(have X(x:wL N)(T:l<x):l<p x:=by by_contra! R;(have Z:S.image p⊆S:=by grind);have V:S.image p=S:=kI Z (w6 S p.injective).ge;(have mem:p x∈S.image p:=by rw[V];exact kM.mpr R);obtain⟨a,U,Y⟩:=kQ.mp mem;exact T.not_ge (p.injective Y▸kM.mp U));(have Z:S.image p.symm⊆S:=by grind[wA]);have V:S.image p.symm=S:=kI Z (w6 S p.symm.injective).ge;intro x;constructor;{intro h;exact tT λ e=>(X _ e).not_ge h};{intro h;obtain⟨a,U,Y⟩:=kQ.mp (show x∈S.image p.symm by rw[V];exact kM.mpr h);rw[<-Y,wA];exact kM.mp U}
lemma NP{n u}(Y:A1 (2*n+1) u)(T:CX.FL (n:=n) u){g:Ad n}(h:CX.Et Y T=Cg n g)(a b:Ae n)(V:a<b):Bf g b a↔CF T.1 (b.1+1) (a.1+1):=by(have BV(i:Ae n):0< i.1+1/\i.1+1<2*n+1:=by have:=i.2;omega);have Z(i:Ae n):=(CX.FS Y T (BV i)).symm;simp only[h,Fd]at Z;have X:=GG T.1 (BV b) (BV a);rw[Z,Z,yG]at X;exact X.trans ⟨λ s=>s.resolve_right (by have:=yF V;omega),yO⟩
lemma N3(Y:DX c)(X:Sortable c x)(a b:Ae n)(V:a<b):Bf x b a↔CF (eta c (Cg n x)) (b.1+1) (a.1+1):=by let Z:A1 (2*n+1) (AW c):=λ _ h k=>Ig c ⟨h,k⟩;let T:Cn c:=⟨eta c (Cg n x),λ _ _=>Mp c _⟩;exact NP Z T (g:=x) (Mq c (Kw T) ((Ml c Y x).mp X) (L4 T)) a b V
lemma QS (K:DX c)(J:Sortable c x){a b t:vK}(F:0 < t)(E:t < 2*n)(V:a≤t)(U:t < b)(Y:b≤2*n+1)(Z:Dz (Am (2*n+1) (AW c) id t) a b):(a,b)∈(eta c (Cg n x)).AA↔HV x t:=by have X:=t0 V U;constructor;{intro H;let l:Ae n:=⟨t-1,by omega⟩;(have T (p q:Ae n)(O:p≤l)(N:l < q):A7 n x⁻¹ p < A7 n x⁻¹ q:=by have S:=t0 O N;rcases t5 ((A7 n x⁻¹).injective.ne S.ne) with h|h;{exact h};(have M:A2 (2*n+1) (p.1+1):=by have:=p.2;unfold A2;omega);(have L:A2 (2*n+1) (q.1+1):=by have:=q.2;unfold A2;omega);have R:=(N3 K J p q S).mp h;have Q:=(HK.Hv _ M L (yF S)).mp R (a,b) H;change p.1≤t-1 at O;change t-1 < q.1 at N;have P:=(KM X Y Z V U M).mpr (by omega);have G:=zE.mpr (mt (KM X Y Z V U L).mp (by omega));exact wK (zK (P.symm.trans (Q G))));intro p;have De:=KQ (A7 n x⁻¹) l T p;change (A7 n x⁻¹ p).1≤t-1↔p.1≤t-1 at De;omega};{intro h;exact ⟨⟨X,Y⟩,t,(MI c x t h X Y).mpr Z⟩}
lemma Pd(Q:DX c)(P:Sortable c x):FullSupport x↔B3 (eta c 1) (eta c (Cg n x)):=by(have V(t:vK):HV (1:W n) t:=by intro p;simp);rw[<-fB (Cg n),QM];constructor;{rintro h⟨a,b⟩⟨⟨Y,Z⟩,t,U⟩N;have X:=(MI c 1 t (V t) Y Z).mp U;apply(Ol Y Z X).mpr;rintro⟨T,O,S,R⟩;exact h t T (by omega) ((QS Q P T (by omega) S R Z X).mp N)};{intro h t T O De;obtain⟨a,b,S,R,Z,X⟩:=PE (M:=2*n+1) (s:=t) (Am _ (AW c) id t) (yO rfl) (yP (yO rfl)) (by omega);have Y:=t0 S R;have CD:=h (a,b) ⟨⟨Y,Z⟩,t,(MI c 1 t (V t) Y Z).mpr X⟩ ((QS Q P T O S R Z X).mpr De);exact(Ol Y Z X).mp CD ⟨T,by omega,S,R⟩}
end AP
namespace AP
open AE AE.Cz AE.AL AE.AN
open OMA.S_oeis_a344717
open scoped Classical
variable{n:vK}{x y:W n}{c:jU (wL n)}
def Ac{Z:Type*}(r:Z->Z->Prop):xA (Z×Z):={p|r p.1 p.2/\∀x y,r p.1 x->r x p.2->r p.1 y->r y p.2->r x y\/r y x}
lemma C6{α β:Type*}{r:α->α->Prop}{s:β->β->Prop}(E:α≃β)(Z:∀x y,r x y↔s (E x) (E y))(X Y:α):(X,Y)∈Ac r↔(E X,E Y)∈Ac s:=by apply xY (Z X Y);exact E.forall_congr λ _=>E.forall_congr λ _=>by simp only[<-Z]
def Gs{n:vK}{Z:An n}(T U:Cn Z):Prop:=As T.1 U.1
lemma L2(g h:Ad n)(u:AF)(S:FO (Ap n) g h):As ((C7 g).Al u) ((C7 h).Al u):=by by_cases R:g=h;{subst h;exact .refl};obtain⟨i,U,_,tail⟩:=QH (Ap n) S R;have By:=L2 _ h u tail;obtain⟨T,first,Z,_⟩:=PQ g i u U;(have V{X Y:AJ (2*n+1) u}(e:X=Y\/Ck X Y):As X Y:=by rcases e with rfl|f;{exact .refl};{exact .single f});exact(V first).trans ((V Z).trans By)termination_by(Ap n).length h-(Ap n).length g decreasing_by unfold FO at tail;omega
lemma JA7(Y:DX c)(X:Sortable c x)(V:Sortable c y):WeakLE x y↔As (eta c (Cg n x)) (eta c (Cg n y)):=by constructor;{exact L2 x y (AW c)};{intro h;exact(NK x y).mpr (λ a b Z U=>(N3 Y V a b Z).mpr (La h (yF Z) ((N3 Y X a b Z).mp U)))}
def MG(c:An n):xA (Cn c×Cn c):={p|p∈Ac (@Gs n c)/\B3 (eta c 1) p.1.1}
lemma Wm(T:c.Nodup)(Y:c.length=n):{p:W n×W n|LinearInterval c p.1 p.2}.ncard=(MG c).ncard:=by let A:={w:W n//Sortable c w};let r:A->A->Prop:=λ a b=>WeakLE a.1 b.1;let E:A≃Cn c:=Kk c T Y;have S:=Mn T Y;have X(a b:A):r a b↔Gs (E a) (E b):=JA7 S a.2 b.2;have R:{p:W n×W n|LinearInterval c p.1 p.2}={p|UC c p.1 p.2/\FullSupport p.1}:=Set.ext λ _=>YQ;rw[R];trans{p:A×A|p∈Ac r/\FullSupport p.1.1}.ncard;{apply xG;refine{toFun:=?_,invFun:=?_,left_inv:=?_,right_inv:=?_};{rintro⟨⟨x,y⟩,⟨V,U,h,Z⟩,f⟩;exact⟨(⟨x,V⟩,⟨y,U⟩),⟨h,λ a b=>Z a b a.2 b.2⟩,f⟩};{rintro⟨⟨⟨x,V⟩,⟨y,U⟩⟩,⟨h,Z⟩,f⟩;exact⟨(x,y),⟨V,U,h,λ a b Q P=>Z ⟨a,Q⟩ ⟨b,P⟩⟩,f⟩};{rintro⟨⟨x,y⟩,⟨V,U,h,Z⟩,f⟩;rfl};{rintro⟨⟨⟨x,V⟩,⟨y,U⟩⟩,⟨h,Z⟩,f⟩;rfl}};{apply xG;exact(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E X p.1 p.2) (Pd S p.1.2)}
end AP
namespace AP
open AE AE.Cz AE.AL AE.AN
open OMA.S_oeis_a344717
open scoped Classical
variable{n:vK}{x y:W n}{c:jU (wL n)}
open AE.AT
open AL
structure EU{M u}(S T:AJ M u)(A6 new_:AQ):Prop where
 Ei:A6∈S.AA
 Gl:A6∉T.AA
 HX:new_∉S.AA
 Eu:new_∈T.AA
 By:∀e,e≠A6->e≠new_->(e∈S.AA↔e∈T.AA)
def F9{M}(u:AF)(q:AV M)(A6 new_:AQ):=(A6=(q.a,q.r u)/\new_=(q.i,q.s u))\/(A6=(q.i,q.s u)/\new_=(q.a,q.r u))
lemma Gx{M u}{q:AV M}{S T:AJ M u}(f:Bz q S T):∃o g,EU S T o g/\F9 u q o g:=by have Z(V:AJ M u)(Y:(q.a,q.r u)∈V.AA)(X:(q.i,q.s u)∈V.AA):=V.Aj _ Y _ X (q.Av u);rcases f.JQ with⟨h,g⟩|⟨h,g⟩;{exact⟨_,_,⟨h,λ v=>Z _ v g,Z _ h,g,f.Ec⟩,yO ⟨rfl,rfl⟩⟩};{exact⟨_,_,⟨h,Z _ g,λ v=>Z _ v h,g,λ e b a=>f.Ec e a b⟩,yP ⟨rfl,rfl⟩⟩}
section
variable{M u}{S T:AJ M u}
lemma Im{a b}(f:EU S T a b){e}(A6:e∈S.AA)(Z:e∉T.AA):e=a:=by by_contra ne;exact Z ((f.By e ne (λ h=>f.HX (h▸A6))).mp A6)
lemma Iw{a b}(f:EU S T a b){e}(Z:e∉S.AA)(Y:e∈T.AA):e=b:=by by_contra ne;exact Z ((f.By e (λ h=>f.Gl (h▸Y)) ne).mpr Y)
lemma G3{o g:AQ}:EU S T o g↔(∀e,(e∈S.AA/\e∉T.AA)↔e=o)/\(∀e,(e∈T.AA/\e∉S.AA)↔e=g):=by constructor;{intro c;exact⟨λ _=>⟨λ z=>Im c z.1 z.2,λ e=>e▸⟨c.Ei,c.Gl⟩⟩,λ _=>⟨λ z=>Iw c z.2 z.1,λ e=>e▸⟨c.Eu,c.HX⟩⟩⟩};{rintro⟨a,b⟩;obtain⟨h,j⟩:=(a _).mpr rfl;obtain⟨k,l⟩:=(b _).mpr rfl;exact⟨h,j,l,k,λ e x y=>by grind only⟩}
end
lemma EJ(M:vK)(u:AF):wU (AJ M u):=by let f(T:AJ M u):xA (wL (M+1)×wL (M+1)):={z|(z.1.1,z.2.1)∈T.AA};apply wW f;intro S T Y;apply AJ.CW;rintro⟨a,b⟩Z;have v:=S.AG _ Z;let x:wL (M+1):=⟨a,qY (v.1.le.trans v.2)⟩;let y:wL (M+1):=⟨b,qY v.2⟩;have h:(x,y)∈f S:=Z;rwa[Y]at h
lemma Wz {M u} {X Y:AJ M u} (h:As X Y):
  (AK X).card=(AK Y).card:=by
 induction h with
 | refl => rfl
 | @tail T U h AY ih =>
  obtain ⟨q,Z,_⟩:=AY
  obtain ⟨o,g,V,_⟩:=Gx Z
  obtain ⟨a,b⟩:=G3.mp V
  have e:AK T \ AK U={o}:=by
   ext x; simp only [kW,Ao,kX]; exact a x
  have f:AK U \ AK T={g}:=by
   ext x; simp only [kW,Ao,kX]; exact b x
  have s:=kC (AK T) (AK U)
  have t:=kC (AK U) (AK T)
  rw [e,kE] at s
  rw [f,kE,kK] at t
  exact ih.trans (s.symm.trans t)
lemma ZB{P:vK->Prop}{t a b d e}(l:a<=t)(r:t<b)(Q:d<=t)(O:t<e)(Z:Dz P a b)(Y:Dz P d e):(a,b)=(d,e):=by rcases Z with⟨X,V,h⟩;rcases Y with⟨U,T,g⟩;(have S:a=d:=by rcases t7 a d with lt|eq|gt;{exact wK (h d lt (by lia) U)};{exact eq};{exact wK (g a gt (by lia) X)});(have R:b=e:=by rcases t7 b e with lt|eq|gt;{exact wK (g b (by lia) lt V)};{exact eq};{exact wK (h e (by lia) gt T)});exact y2 S R
def Ch(p:Cn c×Cn c):vK:=(AK p.1.1\AK p.2.1).card
lemma Zm (K:c.Nodup) (P:c.length=n) (p:Cn c×Cn c):
    Ch p≤2*n:=by
  let B:=eta c (Cg n 1)
  let CD:=(AK B).filter (BA (2*n+1) (AW c))
  have Z (T:AJ (2*n+1) (AW c)):CD ⊆ AK T:=by
    intro e V
    have h:=(kP.mp V).2
    exact (Ao T e).mpr (T.BX e h.1 (λ f R=>h.2 f (T.AG f R)))
  have card:(AK B).card=(AK p.1.1).card:=by
    obtain ⟨w,J⟩:=(Kk c K P).surjective p.1
    rw [← J]
    apply Wz
    exact L2 1 w.1 (AW c) (by simp [FO])
  have O:AK p.1.1 \ AK p.2.1 ⊆ AK p.1.1 \ CD:=by
    intro e V
    exact kW.mpr ⟨(kW.mp V).1,
      λ a => (kW.mp V).2 (Z _ a)⟩
  apply (w7 O).trans
  rw [kD (Z _),← card,← kD (Z B)]
  have H (e:AQ) (V:e∈AK B \ CD):
      ∃ t:vK,t < 2*n∧e.1≤t∧t < e.2∧
        Dz (Am (2*n+1) (AW c) id t) e.1 e.2:=by
    obtain ⟨a,b⟩:=e
    obtain ⟨N,G⟩:=kW.mp V
    have F:¬BA (2*n+1) (AW c) (a,b):=λ h => G (kP.mpr ⟨N,h⟩)
    obtain ⟨⟨M,L⟩,t,Q⟩:=(Ao B (a,b)).mp N
    have U:=(MI c 1 t (by intro i; simp) M L).mp Q
    have S:=not_not.mp (mt (Ol M L U).mpr F)
    exact ⟨t,by have:=S.2.1; omega,S.2.2.1,S.2.2.2,U⟩
  choose! f R using H
  conv_rhs => rw [← kB (2*n)]
  apply w8 f
  · exact λ e V => kV.mpr (R e V).1
  · intro e V d E h
    have Y:=(R e V).2
    rw [h] at Y
    have X:=(R d E).2
    exact ZB Y.1 Y.2.1 X.1 X.2.1 Y.2.2 X.2.2
end AP
namespace AP.CE
open Finset
def L(n j:vK):y7:=(qC (2*n-2-j) (n-1):y7)
def R(n j:vK):y7:=(qC (2*n-2-j) n:y7)
def K1(n j:vK):y7:=((j:y7)*L n j+2*(n:y7)*R n j)-(if j=0 then(n:y7)*R n j else 0)+(if j=1 then R n j else 0)
def F3(n j:vK):y7:=(2*(n:y7)+1)*(qC (2*n-1-j) (n+1):y7)+(j:y7)*(qC (2*n-1-j) n:y7)
lemma XA{n j:vK}(Z:2<=n)(Y:j<n):(j:y7)*L n j+2*(n:y7)*R n j=F3 n j-F3 n (j+1):=by unfold L R F3;rw[show 2*n-1-(j+1)=2*n-2-j by omega,show 2*n-1-j=2*n-2-j+1 by omega,Nat.choose_succ_succ' (2*n-2-j) n,Nat.choose_succ_left (2*n-2-j) n (by omega)];simp only[v9,Nat.cast_one];ring
lemma JBT {n:vK}(Z:2≤n):
  (∑j∈k2 n,((j:y7)*L n j+2*(n:y7)*R n j))=
   (2*(n:y7)+1)*(qC (2*n-1) (n+1):y7):=by
 calc
  _=∑j∈k2 n,(F3 n j -F3 n (j+1)):=by
   refine k8 rfl ?_
   intro j Y
   exact XA Z (kV.mp Y)
  _=F3 n 0 -F3 n n:=sum_range_sub' (F3 n) n
  _=_:=by
   simp only [F3,yD,
    qD (show 2*n-1-n < n+1 by omega),
    qD (show 2*n-1-n < n by omega),
    Nat.cast_zero,zero_mul,mul_zero,xW,sub_zero]
lemma Sf{n j:vK}(f:vK->y7)(Y:j<n):(∑i∈k2 n,if i=j then f i else 0)=f j:=by have h:=jA (f:=λ i=>if i=j then f i else(0:y7)) j (kV.mpr Y) (λ _ _ Z=>tH Z);exact h.trans (tI rfl)
lemma JAC{n:vK}(Z:2<=n):(qC (2*n-1) (n-1):y7)+(∑j∈k2 n,K1 n j)=(qC (2*n-1) (n-1):y7)+(2*(n:y7)+1)*(qC (2*n-1) (n+1):y7)-(n:y7)*(qC (2*n-2) n:y7)+(qC (2*n-3) n:y7):=by unfold K1;rw[k7,sum_sub_distrib,JBT Z,Sf (λ i=>(n:y7)*R n i) (show 0<n by omega),Sf (R n) (show 1<n by omega)];simp only[R,yD,show 2*n-2-1=2*n-3 by omega];ring
lemma Yi{n:vK}(V:2<=n):(qC (2*n-1) (n-1):y7)+(2*(n:y7)+1)*(qC (2*n-1) (n+1):y7)-(n:y7)*(qC (2*n-2) n:y7)+(qC (2*n-3) n:y7)=(3*(n:y7)-9/2-1/(n:y7)+6/((n:y7)+1))*(qC (2*n-2) (n-1):y7):=by have A:=qE (2*n-2) (n-1);have B:=Nat.add_one_mul_choose_eq (2*n-2) n;have C:=qF (2*n-2) (n-1);have D:=qE (2*n-3) n;rw[show 2*n-2+1=2*n-1 by omega,show 2*n-1-(n-1)=n by omega]at A;rw[show 2*n-2+1=2*n-1 by omega]at B;rw[show n-1+1=n by omega,show 2*n-2-(n-1)=n-1 by omega]at C;rw[show 2*n-3+1=2*n-2 by omega,show 2*n-2-n=n-2 by omega]at D;have a:=x5 (λ x:vK=>(x:y7)) A;have b:=x5 (λ x:vK=>(x:y7)) B;have c:=x5 (λ x:vK=>(x:y7)) C;have d:=x5 (λ x:vK=>(x:y7)) D;simp only[Nat.cast_mul,v9,qA (show 1<=2*n by omega),qA (show 2<=2*n by omega),qA (show 1<=n by omega),qA V,Nat.cast_ofNat,Nat.cast_one]at a b c d;(have T:(2:y7)<=(n:y7):=by exact_mod_cast V);(have Z:(n:y7)≠0:=by linarith);(have Y:(n:y7)+1≠0:=by linarith);(have U:2*(n:y7)-2≠0:=by linarith);(have X:(n:y7)-1≠0:=by linarith);rw[(tB Z).mpr a.symm,(tB Y).mpr b.symm,(tB U).mpr d,(tB Z).mpr c];field_simp[X];ring
lemma W7{n:vK}(Y:2<=n)(Bs:vK)(Z:(Bs:y7)=(qC (2*n-1) (n-1):y7)+(∑j∈k2 n,K1 n j)):(Bs:y7)=(3*(n:y7)-9/2-1/(n:y7)+6/((n:y7)+1))*(qC (2*n-2) (n-1):y7):=Z.trans ((JAC Y).trans (Yi Y))
def Ay(k:vK):vK:=if k=1 then 1 else 2
def BI(k:vK):vK:=Ay k*k+(if k=2 then 1 else 0)
lemma JCE{n j s t:vK}(S:2<=n)(Q:j<n)(Y:2*s=Ay (j+1)*(2*n-(j+1)-1)*qC (2*n-(j+1)-1) n)(X:t=((j+1)-1)*qC (2*n-(j+1)-1) (n-1)+(BI (j+1)+1-(j+1))*qC (2*n-(j+1)-1) n):((s+t:vK):y7)=K1 n j:=by(have V:2*n-(j+1)-1=2*n-2-j:=by omega);(have U:Ay (j+1)=if j=0 then(1:vK)else 2:=by simp[Ay]);(have T:BI (j+1)+1-(j+1)=if j=0 then 1 else if j=1 then 4 else j+2:=by unfold BI;rw[U];split_ifs<;>omega);rw[U,V]at Y;rw[T,V,vS]at X;(have Z:((2*n-2-j:vK):y7)=2*(n:y7)-2-j:=by rw[qA (show j<=2*n-2 by omega),qA (show 2<=2*n by omega)];push_cast;rfl);have a:=x5 (λ x:vK=>(x:y7)) Y;have b:=x5 (λ x:vK=>(x:y7)) X;simp only[Nat.cast_mul,v9,Z,Nat.cast_ofNat]at a b;unfold K1 L R;rw[v9];apply mul_left_cancel₀ (show(2:y7)≠0 by decide);rw[fI,a,b];rcases j with _|(_|j)<;>simp<;>ring
lemma W8{n:vK}(Y:2<=n)(Bs:vK)(shared central:vK->vK)(Z:Bs=qC (2*n-1) (n-1)+∑j∈k2 n,(shared (j+1)+central (j+1)))(J1:∀k,1<=k->k<=n->2*shared k=Ay k*(2*n-k-1)*qC (2*n-k-1) n)(Mj:∀k,1<=k->k<=n->central k=(k-1)*qC (2*n-k-1) (n-1)+(BI k+1-k)*qC (2*n-k-1) n):(Bs:y7)=(3*(n:y7)-9/2-1/(n:y7)+6/((n:y7)+1))*(qC (2*n-2) (n-1):y7):=by apply W7 Y Bs;rw[Z,v9,Nat.cast_sum];congr 1;refine k8 rfl ?_;intro j X;have lt:=kV.mp X;exact JCE Y lt (J1 (j+1) (by omega) lt) (Mj (j+1) (by omega) lt)
end AP.CE
namespace AP
lemma YH {Z:Type*} [wU Z] (f:Z→vK) (n:vK)
    (h:∀ x,f x≤2 * n):
    vV Z=vV {x:Z // f x=0} +
      ∑ j∈k2 n,(vV {x:Z // f x=2 * (j + 1)} +
        vV {x:Z // f x=2 * (j + 1) - 1}):=by
  classical
  let _:=jH Z
  have AY (i:vK):vV {x:Z // f x≤ i + 1}=
      vV {x:Z // f x≤ i} + vV {x:Z // f x=i + 1}:=by
    simp only [vZ,Fintype.card_subtype]
    rw [← kG]
    · congr 1
      ext x
      simp only [kP,kZ,k0,f1]
      omega
    · apply kH.mpr
      intro x X V
      have:=(kP.mp X).2
      have:=(kP.mp V).2
      omega
  have Y (m:vK):vV {x:Z // f x≤2 * m}=
      vV {x:Z // f x=0} +
        ∑ j∈k2 m,(vV {x:Z // f x=2 * (j + 1)} +
          vV {x:Z // f x=2 * (j + 1) - 1}):=by
    induction m with
    | zero => simp
    | succ m U =>
      rw [jC,show 2 * (m + 1)=2 * m + 1 + 1 by omega,
        AY,AY,U,vS]
      omega
  simpa only [h,v7] using Y n
end AP
namespace AP
open AE AE.AL AE.AN
open OMA.S_oeis_a344717 CE
open scoped Classical
variable{n:vK}{c:An n}
def Er(c:An n)(s:vK):vK:=vV {p:MG c//Ch p.1=s}
lemma Yx(Y:c.Nodup)(Z:c.length=n):{p:W n×W n|LinearInterval c p.1 p.2}.ncard=Er c 0+∑j∈k2 n,(Er c (2*(j+1))+Er c (2*(j+1)-1)):=by let _:=EJ (2*n+1) (AW c);rw[Wm Y Z,<-vX];exact YH (λ p:MG c=>Ch p.1) n (λ p=>Zm Y Z p.1)
structure PB(c:An n):Prop where
 diagonal:Er c 0=qC (2*n-1) (n-1)
 J1:∀k,1<=k->k<=n->2*Er c (2*k)=Ay k*(2*n-k-1)*qC (2*n-k-1) n
 Mj:∀k,1<=k->k<=n->Er c (2*k-1)=(k-1)*qC (2*n-k-1) (n-1)+(BI k+1-k)*qC (2*n-k-1) n
lemma WL(counted:∀(n:vK),2<=n->∀c:jU (wL n),c.Nodup->c.length=n->PB c):∀(n:vK),2<=n->∀c:jU (wL n),c.Nodup->c.length=n->(({p:W n×W n|LinearInterval c p.1 p.2}.ncard:vK):y7)=(3*(n:y7)-9/2-1/(n:y7)+6/((n:y7)+1))*(qC (2*n-2) (n-1):y7):=by intro n Y c X Z;have H:=counted n Y c X Z;exact W8 Y _ (λ k=>Er c (2*k)) (λ k=>Er c (2*k-1)) (by rw[Yx X Z,H.diagonal]) H.J1 H.Mj
end AP
namespace AP
open AE AE.Cz AE.AL AE.AN
open OMA.S_oeis_a344717
open scoped Classical
variable{n:vK}{x y:W n}{c:jU (wL n)}
open AE.AT
namespace AT.CI
open AL AN
def Bp{M u}(T:AJ M u):Bd M:=⟨Bq T,λ _ Z Y=>(EH T ⟨Z,Y⟩).1,λ _ _ i j x y=>Jb T ⟨i,j⟩ ⟨x,y⟩⟩
lemma Gw{M u}(T:AJ M u):(Bp T).Al u=T:=(Mr T).symm
lemma EF{M u}{T U:AJ M u}(Z:As T U):Bv (Bp T) (Bp U):=by intro x y S X V Y;have f:=(GG T X S).mp Y;exact E5 U X (yO (La Z V (f.resolve_right (λ z=>(not_lt_of_gt V) z.1))))
end AT.CI
lemma Ez{M u}{T V U:AJ M u}(p:As T V)(q:As V U){d:AQ}(Z:d∈T.AA)(Y:d∈U.AA):d∈V.AA:=by have h:=LQ u (AT.CI.EF p) (AT.CI.EF q);simp only[AT.CI.Gw]at h;exact h ⟨Z,Y⟩
lemma Ni{M u}{X Y:AJ M u}(B1:(AK X\AK Y).card=0):X=Y:=by have Z:AK X⊆AK Y:=k3.mp (w4.mp B1);exact AJ.CW (λ e V=>(Ao _ e).mp (Z ((Ao _ e).mpr V)))
def F6(X:Cn c):Prop:=B3 (eta c 1) X.1
lemma JAN(Y:c.Nodup)(Z:c.length=n)(X:Cn c):As (eta c 1) X.1:=by obtain⟨w,rfl⟩:=(Kk c Y Z).surjective X;rw[<-fB (Cg n)];exact L2 1 w.1 (AW c) (by simp[FO])
lemma JAF(V:c.Nodup)(Z:c.length=n){X Y:Cn c}(le:Gs X Y):F6 Y↔∀e∈(eta c 1).AA,e∈X.1.AA->e∈Y.1.AA->BA (2*n+1) (AW c) e:=by exact⟨λ U e b _ y=>U e b y,λ h e b y=>h e b (Ez (JAN V Z X) le b y) y⟩
lemma Zo(T:c.Nodup)(U:c.length=n){X Y:Cn c}(le:Gs X Y):F6 X↔F6 Y/\∀e∈AK X.1\AK Y.1,e∉(eta c 1).AA:=by constructor;{intro Z;refine⟨(JAF T U le).mpr (λ e b x _=>Z e b x),?_⟩;intro e S V;obtain⟨x,y⟩:=kW.mp S;have CD:=Z e V ((Ao X.1 e).mp x);exact y ((Ao Y.1 e).mpr (Y.1.BX e CD.1 (λ f R=>CD.2 f (Y.1.AG f R))))};{rintro⟨Q,By⟩e V Z;by_cases h:e∈Y.1.AA;{exact Q e V h};{exact(By e (kW.mpr ⟨(Ao X.1 e).mpr Z,λ g=>h ((Ao Y.1 e).mp g)⟩) V).elim}}
lemma Yl:Er c 0=vV {X:Cn c//F6 X}:=by apply vY;let Z(X:Cn c)(Y:F6 X):MG c:=⟨(X,X),⟨Relation.ReflTransGen.refl,λ _ _ _ a b _=>yO (Relation.ReflTransGen.trans a b)⟩,Y⟩;refine{toFun:=λ p=>⟨p.1.1.1,p.1.2.2⟩,invFun:=λ X=>⟨Z X.1 X.2,?_⟩,left_inv:=?_,right_inv:=?_};{simp[Ch,Z]};{rintro⟨⟨⟨x,y⟩,h⟩,e⟩;have V:x=y:=xL (Ni e);subst y;rfl};{intro X;rfl}
end AP
namespace AP.Ah
open AE AE.Cz AE.AN
open OMA.S_oeis_a344717
variable{n:vK}{c:An n}
lemma ZU(Z:DX c){w:Ad n}(Y:Sortable c w)(i:Ae n):Bq (eta c (Cg n w)) (i.1+1)-1=(A7 n w⁻¹ i).1:=by let T:Cn c:=⟨eta c (Cg n w),λ _ _=>Mp c _⟩;have X:Et T=Cg n w:=Mq c (Kw T) ((Ml c Z w).mp Y) (L4 T);have h:=FS T (k:=i.1+1) ⟨by omega,by have:=i.2;omega⟩;rw[X,Fd]at h;change Bq T.1 (i.1+1)-1=_;rw[<-h,vS]
lemma DZ(c:An n):A1 (2*n+1) (AW c):=λ _ a b=>Ig c ⟨a,b⟩
lemma QU(Y:c.Nodup)(X:c.length=n)(T:Cn c)(p:BQ n (AW c))(Z:∀i:vK,i<2*n->p.1.1 i=Bq T.1 (i+1)-1):BL p.1↔F6 T:=by obtain⟨⟨w,V⟩,rfl⟩:=(Kk c Y X).surjective T;have U:=Mn Y X;have S(i:Ae n):p.1.1 i.1=(A7 n w⁻¹ i).1:=(Z i.1 i.2).trans (ZU U V i);(have Cu(t:vK):Ax p.1 t↔HV w t:=by constructor;{intro h i;rw[<-S i];exact h i.1 i.2};{intro h i R;rw[S ⟨i,R⟩];exact h ⟨i,R⟩});change BL p.1↔AL.B3 (eta c 1) (eta c (Cg n w));rw[<-Pd U V,QM];simp only[BL,Cu]
end AP.Ah
namespace AP.Ah
open AE
variable{N n t L:vK}{u:AF}
lemma Nz{p:Perm N u}(Z:J6 p)(h:Ax p t):Ax p (N-t):=by intro i Y;have f:=Z i Y;have g:=h (N-1-i) (by omega);omega
namespace F4
def Cc(p:Perm N u)(Z:t<=N)(h:Ax p t):Perm t u where
 val i:=if i<t then p.1 i else i
 AO i hi:=by rw[tI hi];exact(h i (by omega)).mpr hi
 B0 i hi:=tH (fP.mpr hi)
 inj i j hi hj:=by rw[tI hi,tI hj];exact p.inj i j (by omega) (by omega)
 Cr a k b ak kb bt:=by rw[tI bt,tI (show a<t by omega),tI (show k<t by omega)];exact p.Cr a k b ak kb (by omega)
lemma Eb(p:Perm N u)(Z:t<=N)(h:Ax p t){i}(Y:i<t):(Cc p Z h).1 i=p.1 i:=tI Y
lemma Ny(p:Perm N u)(Z:t<=N)(h:Cs p t):BL (Cc p Z h.1):=by intro s Y X De;apply h.2 s Y X;intro i V;by_cases it:i<t;{simpa only[Eb p Z h.1 it]using De i it};{have:=h.1 i V;omega}
def Dt(p:Perm N u)(t:vK)(h:Ax p t):Perm (N-t) (A5 u t)where
 val i:=p.1 (t+i)-t
 AO i hi:=by have:=p.AO (t+i) (by omega);omega
 B0 i hi:=by rw[p.B0 _ (by omega)];omega
 inj i j hi hj e:=by have a:=h (t+i) (by omega);have b:=h (t+j) (by omega);have:=p.inj (t+i) (t+j) (by omega) (by omega) (by omega);omega
 Cr a k b ak kb bt inv:=by have Z:=h (t+a) (by omega);have Y:=h (t+k) (by omega);have X:=h (t+b) (by omega);have w:=p.Cr (t+a) (t+k) (t+b) (by omega) (by omega) (by omega) (by omega);rw[vL t k 1]at w;unfold A5;exact⟨λ e=>by have:=w.1 e;omega,λ e=>by have:=w.2 e;omega⟩
lemma HI(p:Perm N u)(h:Ax p t)(i:vK)(Z:i<N-t):t+(Dt p t h).1 i=p.1 (t+i):=by change t+(p.1 (t+i)-t)=_;have:=h (t+i) (by omega);omega
def DU(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t)):Perm N u where
 val i:=if i<t then a.1 i else t+b.1 (i-t)
 AO i hi:=by split;{have:=a.AO i (by omega);omega};{have:=b.AO (i-t) (by omega);omega}
 B0 i hi:=by rw[tH (by omega),b.B0 _ (by omega)];omega
 inj i j hi hj e:=by split_ifs at e;{exact a.inj _ _ (by omega) (by omega) e};{have:=a.AO i (by omega);omega};{have:=a.AO j (by omega);omega};{have:=b.inj (i-t) (j-t) (by omega) (by omega) (by omega);omega}
 Cr i k j ik kj jn inv:=by by_cases Z:j<t;{simp only[tI Z,tI (show i<t by omega),tI (show k<t by omega)]at inv⊢;exact a.Cr _ _ _ ik kj Z inv};(have it:¬i<t:=by intro it;rw[tH Z,tI it]at inv;have:=a.AO i it;omega);simp only[tH Z,tH it,tH (show¬k<t by omega),vO]at inv⊢;have q:=b.Cr (i-t) (k-t) (j-t) (by omega) (by omega) (by omega) inv;unfold A5 at q;rw[show t+(k-t+1)=k+1 by omega]at q;exact q
lemma D7(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t)){i}(Z:i<t):(DU d a b).1 i=a.1 i:=tI Z
lemma Dn(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t)){i}(Z:t<=i):(DU d a b).1 i=t+b.1 (i-t):=tH (fP.mpr Z)
lemma JR(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t)):Ax (DU d a b) t:=by intro i Z;by_cases it:i<t;{rw[D7 d a b it];exact tN (a.AO i it) it};{rw[Dn d a b (by omega)];omega}
lemma S_(d:N=t+L)(a:Perm t u)(Z:BL a)(b:Perm L (A5 u t)):Cs (DU d a b) t:=by refine⟨JR d a b,?_⟩;intro s Y X h;apply Z s Y X;intro i V;simpa only[D7 d a b V]using h i (by omega)
end F4
open F4
def Xj{N t:vK}(u:AF)(Y:t<=N):{p:Perm N u//Cs p t}≃({p:Perm t u//BL p}×Perm (N-t) (A5 u t))where
 toFun p:=(⟨Cc p.1 Y p.2.1,Ny p.1 Y p.2⟩,Dt p.1 t p.2.1)
 invFun q:=⟨DU (by omega:N=t+(N-t)) q.1.1 q.2,S_ _ q.1.1 q.1.2 q.2⟩
 left_inv p:=by apply xL;apply Perm.ext;intro i Z;dsimp only;by_cases it:i<t;{rw[D7 _ _ _ it,Eb _ _ _ it]};{rw[Dn _ _ _ (by omega),HI _ _ _ (by omega),show t+(i-t)=i by omega]}
 right_inv q:=by apply y2;{apply xL;apply Perm.ext;intro i Z;dsimp only;rw[Eb _ _ _ Z,D7 _ _ _ Z]};{apply Perm.ext;intro i Z;dsimp only;apply vN (n:=t);rw[HI _ _ _ Z,Dn _ _ _ (by omega),show t+i-t=i by omega]}
section SignedSplit
namespace F4
lemma JCJ(p:BQ n u)(h:Ax p.1 t)(Y:t<=n):Ax (Dt p.1 t h) (2*(n-t)):=by intro i Z;have e:=HI p.1 h i Z;have a:=Nz p.2 h (t+i) (by omega);omega
def GB(p:BQ n u)(h:Ax p.1 t)(Z:t<=n):Perm (2*(n-t)) (A5 u t):=Cc (Dt p.1 t h) (by omega) (JCJ p h Z)
lemma JL(p:BQ n u)(h:Ax p.1 t)(Z:t<=n){i}(Y:i<2*(n-t)):t+(GB p h Z).1 i=p.1.1 (t+i):=by rw[GB,Eb _ _ _ Y];exact HI _ _ _ (by omega)
lemma UJ(p:BQ n u)(h:Ax p.1 t)(Z:t<=n):J6 (GB p h Z):=by intro i Y;have a:=JL p h Z Y;have b:=JL p h Z (show 2*(n-t)-1-i<2*(n-t)by lia);rw[show t+(2*(n-t)-1-i)=2*n-1-(t+i)by lia]at b;have:=p.2 (t+i) (by lia);lia
def AZ(Z:AN.A1 (2*n+1) u)(V:t<=n)(a:Perm t u):Perm t (A5 (A5 u t) (2*(n-t)))where
 val i:=if i<t then t-1-a.1 (t-1-i)else i
 AO i hi:=by rw[tI hi];omega
 B0 i hi:=tH (fP.mpr hi)
 inj i j hi hj e:=by rw[tI hi,tI hj]at e;have x:=a.AO (t-1-i) (by omega);have y:=a.AO (t-1-j) (by omega);have:=a.inj (t-1-i) (t-1-j) (by omega) (by omega) (by omega);omega
 Cr i k j ik kj jt inv:=by simp only[tI (show i<t by omega),tI (show k<t by omega),tI jt]at inv⊢;have x:=a.AO (t-1-i) (by omega);have y:=a.AO (t-1-j) (by omega);have z:=a.AO (t-1-k) (by omega);have X:=a.Cr (t-1-j) (t-1-k) (t-1-i) (by omega) (by omega) (by omega) (by omega);have Y:=Z (t-1-k+1) (by omega) (by omega);rw[show 2*n+1-(t-1-k+1)=t+(2*(n-t)+(k+1))by omega]at Y;simp only[A5,Y,zN,Bool.not_eq_false'];constructor;{intro h;have:=X.2 h;omega};{intro h;have:=X.1 h;omega}
lemma Hr(Z:AN.A1 (2*n+1) u)(Y:t<=n)(a:Perm t u){i}(X:i<t):(AZ Z Y a).1 i=t-1-a.1 (t-1-i):=tI X
def Bu(Z:AN.A1 (2*n+1) u)(Y:t<=n)(a:Perm t u)(m:BQ (n-t) (A5 u t)):Perm (2*n) u:=DU (show 2*n=t+(2*n-t)by omega) a (DU (show 2*n-t=2*(n-t)+t by omega) m.1 (AZ Z Y a))
section
variable(Z:AN.A1 (2*n+1) u)(Y:t<=n)(a:Perm t u)(m:BQ (n-t) (A5 u t))
lemma JJ{i}(X:i<t):(Bu Z Y a m).1 i=a.1 i:=D7 _ _ _ X
lemma JV{i}(X:i<2*(n-t)):(Bu Z Y a m).1 (t+i)=t+m.1.1 i:=by rw[Bu,Dn _ _ _ (by omega),show t+i-t=i by omega,D7 _ _ _ X]
lemma MN{i}(X:i<t):(Bu Z Y a m).1 (2*n-1-i)=2*n-1-a.1 i:=by rw[Bu,Dn _ _ _ (by lia),Dn _ _ _ (by lia),Hr _ _ _ (by lia),show t-1-(2*n-1-i-t-2*(n-t))=i by lia];have:=a.AO i X;lia
lemma Tk:J6 (Bu Z Y a m):=by intro i X;by_cases h:i<t;{rw[MN _ _ _ _ h,JJ _ _ _ _ h];have:=a.AO i h;omega};by_cases g:2*n-1-i<t;{have e:=MN Z Y a m g;rw[show 2*n-1-(2*n-1-i)=i by omega]at e;rw[JJ _ _ _ _ g,e];have:=a.AO _ g;omega};obtain⟨j,rfl⟩:∃j,i=t+j:=⟨i-t,by omega⟩;rw[show 2*n-1-(t+j)=t+(2*(n-t)-1-j)by omega,JV _ _ _ _ (by omega),JV _ _ _ _ (by omega)];have:=m.2 j (by omega);omega
lemma ZY(h:BL a):Cs (Bu Z Y a m) t:=S_ _ _ h _
end
def IQ(Z:t<=n)(p:{p:BQ n u//Cs p.1 t}):{p:Perm t u//BL p}×BQ (n-t) (A5 u t):=(⟨Cc p.1.1 (by omega:t<=2*n) p.2.1,Ny _ _ p.2⟩,⟨GB p.1 p.2.1 Z,UJ p.1 p.2.1 Z⟩)
def PI(Z:AN.A1 (2*n+1) u)(Y:t<=n)(q:{p:Perm t u//BL p}×BQ (n-t) (A5 u t)):{p:BQ n u//Cs p.1 t}:=⟨⟨Bu Z Y q.1.1 q.2,Tk Z Y q.1.1 q.2⟩,ZY Z Y q.1.1 q.2 q.1.2⟩
end F4
def ZJ{n t:vK}{u:AF}(Z:AN.A1 (2*n+1) u)(X:t<=n):{p:BQ n u//Cs p.1 t}≃({p:Perm t u//BL p}×BQ (n-t) (A5 u t))where
 toFun:=IQ X
 invFun:=PI Z X
 left_inv p:=by apply xL;apply xL;apply Perm.ext;intro i Y;dsimp only[PI,IQ];by_cases h:i<t;{rw[JJ _ _ _ _ h,Eb _ _ _ h]};by_cases g:2*n-1-i<t;{have e:=MN Z X (IQ X p).1.1 (IQ X p).2 g;dsimp only[IQ]at e;rw[show 2*n-1-(2*n-1-i)=i by omega,Eb _ _ _ g]at e;rw[e];have:=p.1.2 i Y;omega};obtain⟨j,rfl⟩:∃j,i=t+j:=⟨i-t,by omega⟩;rw[JV _ _ _ _ (by omega)];exact JL p.1 p.2.1 X (by omega)
 right_inv q:=by apply y2;{apply xL;apply Perm.ext;intro i Y;dsimp only[IQ,PI];rw[Eb _ _ _ Y,JJ _ _ _ _ Y]};{apply xL;apply Perm.ext;intro i Y;dsimp only[IQ];apply vN (n:=t);rw[JL _ _ _ Y];exact JV _ _ _ _ Y}
end SignedSplit
end AP.Ah
namespace AP.Sp
open AE AE.AL AE.AN
set_option maxHeartbeats 800000 in
lemma NG{M u v x y}(U:ET M u v)(N:0<x/\x<M)(L:0<y/\y<M)(K:x<y)(T:v y<v x){e}(mem:e∈Cw M u v):BO u e y=zH->BO u e x=zH:=by obtain⟨a,b⟩:=e;obtain⟨⟨S,R⟩,t,X,V,Y⟩:=mem;change a<b at S;change b<=M at R;unfold ET at U;intro Z;by_contra! A6;simp only[zM]at A6;unfold BO at Z A6;dsimp only at Z A6;have Q(k)(P:a<k)(O:k<b):=Y k P O;simp only[Am]at X V Q;cases ca:u a<;>cases cb:u b<;>cases cx:u x<;>cases cy:u y<;>simp only[ca,cb,cx,cy,zQ,zO]at Z A6 X V<;>split_ifs at Z A6<;>grind(splits:=10)only
lemma Ls{M u v w}(T:ET M u v)(S:Cw M u v=Cw M u w)(inj:∀x y,0<x->x<M->0<y->y<M->w x=w y->x=y){a b}(Y:0<a/\a<M)(X:0<b/\b<M)(U:a<b)(V:v b<v a):w b<w a:=by by_contra! Z;have lt:=Z.lt_of_ne (λ e=>U.ne (inj a b Y.1 Y.2 X.1 X.2 e));obtain⟨e,mem,R,Q⟩:=Lf (u:=u) X Y lt;rw[<-S]at mem;rw[NG T Y X U V mem R]at Q;contradiction
variable{n:vK}{u:AF}
def DM(v:Bd (n+1)):=∀i,i<n->v.AM (i+1)<=n
def IM(v:Bd (n+1))(h:DM v):z8 (wL n):=by let f:wL n->wL n:=λ i=>⟨v.AM (i.1+1)-1,by have:=h i.1 i.2;have:=i.2;omega⟩;(have inj:jK f:=by intro i j e;have Z:=i.2;have Y:=j.2;have X:=x5 wS e;dsimp only[f]at X;have V:=v.Dc (i.1+1) (by omega) (by omega);have U:=v.Dc (j.1+1) (by omega) (by omega);apply wM;exact yE (v.inj _ _ (by omega) (by omega) (by omega) (by omega) (by omega:v.AM (i.1+1)=v.AM (j.1+1))));exact wC f ⟨inj,wV.mp inj⟩
lemma JM(v:Bd (n+1))(h:DM v)(i:wL n):(IM v h i).1+1=v.AM (i.1+1):=by change v.AM (i.1+1)-1+1=_;exact q9 (v.Dc _ (by omega) (by have:=i.2;omega))
lemma Yh{v w:Bd (n+1)}(Z:DM v)(Y:DM w)(S:ET (n+1) u v.AM)(R:ET (n+1) u w.AM)(O:v.Al u=w.Al u)(i:vK)(N:i<n):v.AM (i+1)=w.AM (i+1):=by let P:=IM v Z;let Q:=IM w Y;(have X(a b:wL n)(h:P a<P b):Q a<Q b:=by have x:=a.2;have y:=b.2;have H:=yF (wP.mp h);change(IM v Z a).1+1<(IM v Z b).1+1 at H;rw[JM,JM]at H;apply wP.mpr;apply yG.mp;change(IM w Y a).1+1<(IM w Y b).1+1;rw[JM,JM];have T:Cw (n+1) u v.AM=Cw (n+1) u w.AM:=x5 AJ.AA O;rcases t5 (show a.1≠b.1 from λ e=>h.ne (x5 P (wM e)))with lt|lt;{by_contra! V;(have ne:w.AM (b.1+1)≠w.AM (a.1+1):=λ e=>by have:=w.inj _ _ (by omega) (by omega) (by omega) (by omega) e;omega);exact H.not_ge (Ls R T.symm v.inj (by omega) (by omega) (by omega) (V.lt_of_ne ne)).le};{exact Ls S T w.inj (by omega) (by omega) (by omega) H});(have U:xJ (λ a=>Q (P.symm a)):=by intro a b lt;apply X;simpa using lt);let j:wL n:=⟨i,N⟩;have e:=x7 U.eq_id (P j);change Q (P.symm (P j))=P j at e;rw[P.symm_apply_apply]at e;exact(JM v Z j).symm.trans ((x5 (λ a:wL n=>a.1+1) e.symm).trans (JM w Y j))
end AP.Sp
namespace AP.Ah
open AE AE.AL AE.AN AP.Sp
variable{N n:vK}{u:AF}
def Perm.CJ(p:Perm N u):Bd (N+1)where
 AM k:=p.1 (k-1)+1
 Dc _ _ _:=yH _
 inj i j hi iN hj jN e:=by have:=p.inj (i-1) (j-1) (by omega) (by omega) (yE e);omega
@[simp]theorem Perm.JCA(p:Perm N u)(i:vK):p.CJ.AM (i+1)=p.1 i+1:=rfl
lemma Perm.St(p:Perm N u):DM p.CJ:=λ i Z=>p.AO i Z
lemma Perm.Ss(p:Perm N u):ET (N+1) u p.CJ.AM:=by intro a k b Y X V U Z;have h:=p.Cr (a-1) (k-1) (b-1) (by lia) (by lia) (by lia) (yG.mp Z);rw[show k-1+1=k by lia]at h;exact⟨λ c=>yF (h.1 c),λ c=>yF (h.2 c)⟩
def GR(T:AJ (N+1) u):Perm N u where
 val i:=if i<N then Bq T (i+1)-1 else i
 AO i hi:=by rw[tI hi];have:=EH T (x:=i+1) (by omega);omega
 B0 i hi:=tH (by omega)
 inj i j hi hj e:=by rw[tI hi,tI hj]at e;have a:=EH T (x:=i+1) (by omega);have b:=EH T (x:=j+1) (by omega);exact yE (Jb T (x:=i+1) (y:=j+1) (by omega) (by omega) (by omega))
 Cr a k b ak kb bN inv:=by(have Z:a<N:=by omega);(have Y:k<N:=by omega);simp only[tI Z,tI Y,tI bN]at inv⊢;have A:=EH T (x:=a+1) (by omega);have K:=EH T (x:=k+1) (by omega);have B:=EH T (x:=b+1) (by omega);have h:=P6 T (a+1) (k+1) (b+1) (by omega) (by omega) (by omega) (by omega) (by omega);exact⟨λ c=>by have:=h.1 c;omega,λ c=>by have:=h.2 c;omega⟩
lemma L7(T:AJ (N+1) u)(i:vK)(Z:i<N):(GR T).1 i=Bq T (i+1)-1:=tI Z
lemma NT(T:AJ (N+1) u)(i:vK)(Z:0< i/\i<N+1):(GR T).CJ.AM i=Bq T i:=by change(GR T).1 (i-1)+1=_;rw[L7 T _ (by omega),show i-1+1=i by omega];exact q9 (EH T Z).1
lemma N6(T:AJ (N+1) u):(GR T).CJ.Al u=T:=by symm;apply(OD ..).mpr;intro e Z i j Y X;have v:=T.AG e Z;(have V:0< i/\i<N+1:=by unfold Bn at Y;unfold AR at v;omega);(have U:0<j/\j<N+1:=by unfold CO at X;unfold AR at v;omega);rw[NT T _ V,NT T _ U];exact E5 T V (yO (.single ⟨e,Z,Y,X⟩))
def C1(N:vK)(u:AF):Perm N u≃AJ (N+1) u where
 toFun p:=p.CJ.Al u
 invFun:=GR
 left_inv p:=by apply Perm.ext;intro i Z;exact yE (Yh (GR (p.CJ.Al u)).St p.St (GR (p.CJ.Al u)).Ss p.Ss (N6 _) i Z)
 right_inv:=N6
section
variable(Z:A1 (2*n+1) u)(p:BQ n u)
include Z
lemma NY(t k:vK)(X:k<=2*n+1):Am (2*n+1) u p.1.CJ.AM t k↔Am (2*n+1) u p.1.CJ.AM (2*n-t) (2*n+1-k):=by rcases qK k with rfl|h₀;{simp[Am]};rcases tC X with rfl|hh;{simp[Am]};(have V:p.1.CJ.AM (2*n+1-k)+p.1.CJ.AM k=2*n+1:=by change p.1.1 (2*n+1-k-1)+1+(p.1.1 (k-1)+1)=_;rw[show 2*n+1-k-1=2*n-1-(k-1)by omega];have:=p.2 (k-1) (by omega);omega);have Y:=p.1.AO (k-1) (by omega);have U:p.1.CJ.AM k=p.1.1 (k-1)+1:=rfl;simp only[Am,Z k h₀ hh];cases u k<;>simp<;>omega
lemma JBM:BW ((C1 (2*n) u) p.1):=by intro a b T;obtain⟨⟨Y,U⟩,t,S,R,Q⟩:=T;change a<b at Y;change b<=2*n+1 at U;refine⟨⟨by dsimp;omega,by dsimp;omega⟩,2*n-t,(NY Z p t b U).mp R,(NY Z p t a (by omega)).mp S,?_⟩;intro k P O N;(have X:a<2*n+1-k:=by omega);(have V:2*n+1-k<b:=by omega);apply Q (2*n+1-k) X V;apply(NY Z p t (2*n+1-k) (by omega)).mpr;rwa[show 2*n+1-(2*n+1-k)=k by omega]
lemma Xd(T:CX.FL (n:=n) u):J6 (GR T.1):=by intro i X;rw[L7 T.1 _ (by lia),L7 T.1 i X];(have b:0< i+1/\i+1<2*n+1:=by lia);(have c:0<2*n+1-(i+1)/\2*n+1-(i+1)<2*n+1:=by lia);have Y:=QD (CX.Et Z T) b;rw[CX.FS Z T c,CX.FS Z T b]at Y;rw[show 2*n-1-i+1=2*n+1-(i+1)by lia,Y];have:=EH T.1 b;lia
end
def Fk(Z:A1 (2*n+1) u):BQ n u≃CX.FL (n:=n) u where
 toFun p:=⟨C1 (2*n) u p.1,JBM Z p⟩
 invFun T:=⟨GR T.1,Xd Z T⟩
 left_inv p:=xL ((C1 (2*n) u).left_inv p.1)
 right_inv T:=xL (N6 T.1)
lemma ZM(Z:A1 (2*n+1) u)(T:CX.FL (n:=n) u)(i:vK)(Y:i<2*n):((Fk Z).symm T).1.1 i=Bq T.1 (i+1)-1:=L7 T.1 i Y
end AP.Ah
namespace AP
open AE AE.AL AE.AN
lemma Ul{n u}(Z:AX (n+1) u):vV {T:AJ (2*n+1) u//BW T}=(2*n).choose n:=by have c:=CH.RR Z;rwa[show 2*(n+1)-1=2*n+1 by omega]at c
lemma ZK{n u}(Z:A1 (2*n+1) u):vV {T:AJ (2*n+1) u//BW T}=(2*n).choose n:=by let v(i:vK):=if 0< i/\i<2*n+1 then u i else zH;(have Y:AX (n+1) v:=by(have V:2*(n+1)-1=2*n+1:=by omega);refine⟨by simp[v],by simp[v,V],?_⟩;intro i U X;rw[V]at X⊢;simp only[v,tI (zA U X),tI (by omega:0<2*n+1-i/\2*n+1-i<2*n+1)];exact Z i U X);have D:Bl (2*n+1) u v:=⟨λ i a b=>(tI ⟨a,b⟩).symm⟩;let E:AU.CZ (2*n+1) u≃AU.CZ (2*n+1) v:=D.BH.subtypeEquiv λ _=>jR;exact(vY E).trans (Ul Y)
end AP
namespace AP.Ah
open AE AE.AN
variable{n:vK}{u:AF}
lemma Lr(N:vK)(u:AF):vV (Perm N u)=x4 N:=(vY (C1 N u)).trans (AL.Na N u)
lemma Lg(Z:A1 (2*n+1) u):vV (BQ n u)=(2*n).choose n:=(vY (Fk Z)).trans (ZK Z)
lemma Ji(N:vK)(u:AF):vV {p:Perm (N+1) u//BL p}=x4 N:=by induction N using q8 with|h N Z=>have e:=Ww N u;rw[Lr,JBU]at e;(have Y(i:wL N):vV {p:Perm (N+1) u//Cs p (i.1+1)}=x4 i.1*x4 (N-i.1):=by rw[vY (Xj (N:=N+1) (t:=i.1+1) u (by have:=i.2;omega)),v5,Z _ i.2,Lr,vR]);simp_rw[Y]at e;exact vQ e.symm
lemma Va(c:An n)(Y:c.Nodup)(Z:c.length=n):vV {T:Cn c//F6 T}=vV {p:BQ n (AW c)//BL p.1}:=by apply vY;exact(Fk (DZ c)).symm.subtypeEquiv (λ T=>(QU Y Z T _ (ZM (DZ c) T)).symm)
end AP.Ah
namespace AP
open AE AE.AL AE.AN
open OMA.S_oeis_a344717 CE E_
open scoped Classical
variable{n k:vK}{c:An n}
def GU(c:An n)(s:vK):xA (Cn c×Cn c):={p|p∈Ac (@Gs n c)/\F6 p.2/\Ch p=s}
def Fx(c:An n)(s:vK):vK:=vV {p:GU c s//¬F6 p.1.1}
lemma N8(Y:c.Nodup)(Z:c.length=n)(s:vK):Er c s+Fx c s=vV (GU c s):=by let _:=EJ (2*n+1) (AW c);(have X:Er c s=vV {p:GU c s//F6 p.1.1}:=by apply vY;refine{toFun:=λ p=>⟨⟨p.1.1,p.1.2.1,((Zo Y Z p.1.2.1.1).mp p.1.2.2).1,p.2⟩,p.1.2.2⟩,invFun:=λ p=>⟨⟨p.1.1,p.1.2.1,p.2⟩,p.1.2.2.2⟩,left_inv:=λ _=>rfl,right_inv:=λ _=>rfl});rw[X,Fx,<-v8];exact vY (wH (λ p:GU c s=>F6 p.1.1))
structure JBR(c:An n)(k:vK):Prop where
 Dj:vV (GU c (2*k))=Ay k*n*qC (2*n-k-1) n
 JCV:2*Fx c (2*k)=Ay k*(k+1)*qC (2*n-k-1) n
lemma Z7(Y:c.Nodup)(Z:c.length=n)(X:1<=k)(h:k<=n)(e:JBR c k):2*Er c (2*k)=Ay k*(2*n-k-1)*qC (2*n-k-1) n:=by have q:=x5 (2*·) ((N8 Y Z (2*k)).trans e.Dj);rw[fI,e.JCV]at q;apply vQ (m:=Ay k*(k+1)*qC (2*n-k-1) n);rw[q,<-xT,<-fI,show 2*n-k-1+(k+1)=2*n by omega];ring
end AP
namespace AP
open AE AE.AN E_
namespace Ah
variable{n:vK}{u:AF}
lemma Yr(Z:A1 (2*n+1) u)(i:wL n):vV {p:BQ n u//Cs p.1 (i.1+1)}=x4 i.1*Cl 0 (n-1-i.1):=by have Y:i.1+1<=n:=i.2;rw[vY (ZJ Z Y),v5,Ji,Lg (Hz Z Y),Cl,vU,show n-(i.1+1)=n-1-i.1 by omega,vU]
lemma Zg(Y:0<n)(Z:A1 (2*n+1) u):vV {p:BQ n u//BL p.1}=E7 (Cl 0) n:=by have split:=Y5 Y u;rw[Lg Z]at split;simp_rw[Yr Z]at split;rw[wR (λ i=>x4 i*Cl 0 (n-1-i))]at split;unfold E7;rw[show Cl 0 n=(2*n).choose n by simp[Cl],split,vS]
lemma Yt(Y:0<n)(Z:A1 (2*n+1) u):vV {p:BQ n u//BL p.1}=qC (2*n-1) (n-1):=(Zg Y Z).trans (YI n Y)
end Ah
open Ah
variable{n:vK}{c:An n}
lemma Wh(Y:0<n)(X:c.Nodup)(Z:c.length=n):Er c 0=qC (2*n-1) (n-1):=Yl.trans ((Va c X Z).trans (Yt Y (DZ c)))
end AP
namespace AP.HR
open scoped Classical
variable{A B D:Type}{k:vK}
abbrev Fc(A:Type):=A->A->Prop
abbrev GX(A:Type):=A->A->vK
abbrev Cb(r:Fc A)(w:GX A)(P:A->Prop)(k:vK):={z:A×A//z∈Ac r/\P z.2/\w z.1 z.2=k}
def DR(r:Fc A)(s:Fc B):Fc (A×B):=λ x y=>r x.1 y.1/\s x.2 y.2
def H2(f:GX A)(g:GX B):GX (A×B):=λ x y=>f x.1 y.1+g x.2 y.2
structure MX(r:Fc A):Prop where
 refl:∀x,r x x
 AD:∀x y,r x y->r y x->x=y
variable{r:Fc A}{s:Fc B}{d:Fc D}{f:GX A}{g:GX B}{w:GX D}{P:A->Prop}{Q:D->Prop}(X:MX r)(V:MX s)
include X V in
lemma Jn(a a':A)(b b':B):((a,b),(a',b'))∈Ac (DR r s)↔((a,a')∈Ac r/\b=b')\/((b,b')∈Ac s/\a=a'):=by constructor;{rintro⟨⟨Z,Y⟩,U⟩;rcases U (a,b') (a',b) ⟨X.refl a,Y⟩ ⟨Z,V.refl b'⟩ ⟨Z,V.refl b⟩ ⟨X.refl a',Y⟩with h|h;{left;refine⟨⟨Z,?_⟩,V.AD b b' Y h.2⟩;intro x y p q u v;exact(U (x,b) (y,b) ⟨p,V.refl b⟩ ⟨q,Y⟩ ⟨u,V.refl b⟩ ⟨v,Y⟩).imp And.left And.left};{right;refine⟨⟨Y,?_⟩,X.AD a a' Z h.1⟩;intro x y p q u v;exact(U (a,x) (a,y) ⟨X.refl a,p⟩ ⟨Z,q⟩ ⟨X.refl a,u⟩ ⟨Z,v⟩).imp zB zB}};{rintro(⟨⟨Z,U⟩,rfl⟩|⟨⟨Y,U⟩,rfl⟩);{refine⟨⟨Z,V.refl b⟩,?_⟩;rintro⟨x,u⟩⟨y,v⟩⟨p,i⟩⟨q,j⟩⟨T,S⟩⟨R,l⟩;obtain rfl:b=u:=V.AD b u i j;obtain rfl:b=v:=V.AD b v S l;exact(U x y p q T R).imp (λ h=>⟨h,V.refl b⟩) (λ h=>⟨h,V.refl b⟩)};{refine⟨⟨X.refl a,Y⟩,?_⟩;rintro⟨u,x⟩⟨v,y⟩⟨i,p⟩⟨j,q⟩⟨S,T⟩⟨l,R⟩;obtain rfl:a=u:=X.AD a u i j;obtain rfl:a=v:=X.AD a v S l;exact(U x y p q T R).imp (λ h=>⟨X.refl a,h⟩) (λ h=>⟨X.refl a,h⟩)}}
include X V in
lemma LJ[wU A] [wU B](K:0<k)(T:∀x,f x x=0)(O:∀x,g x x=0)(P:A->Prop):vV (Cb (DR r s) (H2 f g) (λ p=>P p.1) k)=vV (Cb r f P k)*vV B+vV {a//P a}*vV (Cb s g (λ _=>xO) k):=by let Y:=Cb (DR r s) (H2 f g) (λ p=>P p.1) k;let left(z:Cb r f P k×B):Y:=⟨((z.1.1.1,z.2),(z.1.1.2,z.2)),(Jn X V ..).mpr (yO ⟨z.1.2.1,rfl⟩),z.1.2.2.1,by simp only[H2,O,vU,z.1.2.2.2]⟩;let right(z:{a//P a}×Cb s g (λ _=>xO) k):Y:=⟨((z.1.1,z.2.1.1),(z.1.1,z.2.1.2)),(Jn X V ..).mpr (yP ⟨z.2.2.1,rfl⟩),z.1.2,by simp only[H2,T,yJ,z.2.2.2.2]⟩;(have Z(x:Cb r f P k×B)(y:{a//P a}×Cb s g (λ _=>xO) k)(e:left x=right y):wJ:=by have h:x.1.1.1=x.1.1.2:=(x5 (λ z:Y=>z.1.1.1) e).trans (x5 (λ z:Y=>z.1.2.1) e).symm;have M:=x.1.2.2.2;rw[h,T]at M;omega);(have S:jJ (Sum.elim left right):=by constructor;{rintro(x|x)(y|y)e;{exact x5 Sum.inl (y2 (xL (x5 (λ z:Y=>(z.1.1.1,z.1.2.1)) e)) (x5 (λ z:Y=>z.1.1.2) e))};{exact(Z x y e).elim};{exact(Z y x e.symm).elim};{exact x5 Sum.inr (y2 (xL (x5 (λ z:Y=>z.1.1.1) e)) (xL (x5 (λ z:Y=>(z.1.1.2,z.1.2.2)) e)))}};{rintro⟨⟨⟨a,b⟩,⟨R,Q⟩⟩,L,N,U⟩;change f a R+g b Q=k at U;rcases(Jn X V a R b Q).mp L with⟨h,rfl⟩|⟨h,rfl⟩;{rw[O,vU]at U;exact⟨.inl (⟨(a,R),h,N,U⟩,b),rfl⟩};{rw[T,yJ]at U;exact⟨.inr (⟨a,N⟩,⟨(b,Q),h,trivial,U⟩),rfl⟩}});rw[<-vY (wC _ S),v8,v5,v5]
lemma SS(E:D≃A)(Z:∀x y,d x y↔r (E x) (E y))(Cu:∀y,Q y↔P (E y))(Y:∀x y,w x y=f (E x) (E y)):vV (Cb d w Q k)=vV (Cb r f P k):=by apply vY;exact(E.prodCongr E).subtypeEquiv (λ p=>xY (C6 E Z p.1 p.2) (xY (Cu p.2) (tL (x5 (·=k) (Y p.1 p.2)))))
lemma L_(C:D->Prop)(DS:∀{x y},d x y->C y->C x)(Z:∀x,Q x->C x):vV (Cb d w Q k)=vV (Cb (λ x y:Subtype C=>d x.1 y.1) (λ x y=>w x.1 y.1) (λ y=>Q y.1) k):=by apply vY;refine{toFun:=?_,invFun:=?_,left_inv:=?_,right_inv:=?_};{rintro⟨⟨x,y⟩,⟨h,Y⟩,t,z⟩;exact⟨(⟨x,DS h (Z _ t)⟩,⟨y,Z _ t⟩),⟨h,λ a b=>Y a.1 b.1⟩,t,z⟩};{rintro⟨⟨⟨x,V⟩,⟨y,X⟩⟩,⟨h,Y⟩,t,z⟩;exact⟨(x,y),⟨h,λ a b i j l m=>Y ⟨a,DS j X⟩ ⟨b,DS m X⟩ i j l m⟩,t,z⟩};{rintro⟨⟨x,y⟩,⟨h,Y⟩,t,z⟩;rfl};{rintro⟨⟨⟨x,V⟩,⟨y,X⟩⟩,⟨h,Y⟩,t,z⟩;rfl}
open AE Ah
lemma L5{N b:vK}{u:AF}[wU D](d:Fc D)(w:GX D)(k:vK)(x:D->Perm N u)(lt:b<N)(Y:∀z,¬BL (x z)->∃t,0<t/\t<=b/\Ax (x z) t):vV (Cb d w (λ _=>xO) k)=vV (Cb d w (λ z=>BL (x z)) k)+∑i:wL b,vV (Cb d w (λ z=>Cs (x z) (i.1+1)) k):=by let Z:=Cb d w (λ _=>xO) k;(have e(q:Perm N u->Prop):vV {p:Z//q (x p.1.2)}=vV (Cb d w (λ z=>q (x z)) k):=by apply vY;exact{toFun:=λ p=>⟨p.1.1,p.1.2.1,p.2,p.1.2.2.2⟩,invFun:=λ p=>⟨⟨p.1,p.2.1,trivial,p.2.2.2⟩,p.2.2.1⟩,left_inv:=λ _=>rfl,right_inv:=λ _=>rfl});have a:=Oe (λ p:Z=>x p.1.2) b lt (λ z=>Y z.1.2);refine a.trans (x6 (·+·) (e BL) ?_);exact k8 rfl λ i _=>e (λ p=>Cs p (i.1+1))
end AP.HR
namespace AP.Ah
open AE
variable{N:vK}{u:AF}{p q r:Perm N u}
def Ar(p q:Perm N u):Prop:=∀i j,i<j->j<N->p.1 j<p.1 i->q.1 j<q.1 i
lemma Ar.refl(p:Perm N u):Ar p p:=λ _ _ _ _ h=>h
lemma Ar.trans(h:Ar p q)(g:Ar q r):Ar p r:=λ i j a b c=>g i j a b (h i j a b c)
end AP.Ah
namespace AP.Ah
open AE AE.AL AE.AN AE.AT.CI
variable{N n:vK}{u:AF}{p q r:Perm N u}
lemma H_(p:Perm N u)(i:vK)(Z:i<N):Bq (C1 N u p) (i+1)=p.1 i+1:=by have h:GR (C1 N u p)=p:=(C1 N u).left_inv p;rw[<-NT (C1 N u p) (i+1) (by omega),h,Perm.JCA]
lemma Jg(p q:Perm N u):Ar p q↔As (C1 N u p) (C1 N u q):=by constructor;{intro h;apply Iy.Ej u p.CJ q.CJ;{intro i V;change p.1 (i-1)+1<N+1;exact yF (p.AO _ (by unfold A2 at V;lia))};{intro i j V X U Z;unfold A2 at V X;exact yF (h (i-1) (j-1) (by lia) (by lia) (yG.mp Z))}};{intro Y i j U X Z;have f:=EF Y (i+1) (j+1) ⟨by lia,by lia⟩ ⟨by lia,by lia⟩ (by lia);change Bq _ _<Bq _ _->Bq _ _<Bq _ _ at f;rw[H_ p j X,H_ p i (by lia),H_ q j X,H_ q i (by lia)]at f;exact yG.mp (f (yF Z))}
lemma L0(Z:A1 (2*n+1) u)(p q:BQ n u):Ar p.1 q.1↔As (Fk Z p).1 (Fk Z q).1:=Jg p.1 q.1
lemma KQ{N:vK}(p:z8 (wL N))(l:wL N)(Q:∀x y,x<=l->l<y->p x<p y):∀x,p x<=l↔x<=l:=by let S:=wZ l;(have X(x:wL N)(T:l<x):l<p x:=by by_contra! R;(have Z:S.image p⊆S:=by grind);have V:S.image p=S:=kI Z (w6 S p.injective).ge;(have mem:p x∈S.image p:=by rw[V];exact kM.mpr R);obtain⟨a,U,Y⟩:=kQ.mp mem;exact T.not_ge (p.injective Y▸kM.mp U));(have Z:S.image p.symm⊆S:=by grind[wA]);have V:S.image p.symm=S:=kI Z (w6 S p.symm.injective).ge;intro x;constructor;{intro h;exact tT λ e=>(X _ e).not_ge h};{intro h;obtain⟨a,U,Y⟩:=kQ.mp (show x∈S.image p.symm by rw[V];exact kM.mpr h);rw[<-Y,wA];exact kM.mp U}
lemma Ar.JP(h:Ar p q){t}(Y:Ax q t):Ax p t:=by by_cases BK:t=0;{intro i V;lia};by_cases B_:N<=t;{intro i V;have:=p.AO i V;lia};let f:wL N->wL N:=λ i=>⟨p.1 i.1,p.AO _ i.2⟩;(have U:jK f:=by intro i j e;exact wM (p.inj _ _ i.2 j.2 (x5 wS e)));let P:z8 (wL N):=wC f ⟨U,wV.mp U⟩;let l:wL N:=⟨t-1,by lia⟩;(have GF(x y:wL N)(a:x<=l)(b:l<y):P x<P y:=by have X:=x.2;have Z:=y.2;have T:=wP.mp (t0 a b);change x.1<=t-1 at a;change t-1<y.1 at b;change p.1 x.1<p.1 y.1;have R:=Y x.1 X;have Q:=Y y.1 Z;have ne:=mt (p.inj x.1 y.1 X Z) T.ne;have S:=h _ _ T Z;lia);intro i V;have w:=KQ P l GF ⟨i,V⟩;change p.1 i<=t-1↔i<=t-1 at w;lia
lemma Ar.JDE(h:Ar p q)(Z:BL p):BL q:=λ t a b c=>Z t a b (h.JP c)
end AP.Ah
namespace AP.Ah
open AE AE.AL AE.AN AE.AT.CI
lemma Ar.antisymm{N:vK}{u:AF}{p q:Perm N u}(h:Ar p q)(g:Ar q p):p=q:=by apply(C1 N u).injective;apply AJ.CW;have Z:=LQ u (EF ((Jg p q).mp h)) (EF ((Jg q p).mp g));simp only[Gw]at Z;exact λ _ h=>Z ⟨h,h⟩
end AP.Ah
namespace AP.Ah
open AE AE.AT
variable{N:vK}{u:AF}
def B6(p q:Perm N u):vK:=(AK (C1 N u p)\AK (C1 N u q)).card
end AP.Ah
namespace AP.Ah
open AE
abbrev HS(N:vK)(u:AF)(P:Perm N u->Prop)(k:vK):=HR.Cb Ar B6 P k
abbrev GW(n:vK)(u:AF)(P:BQ n u->Prop)(k:vK):=HR.Cb (λ p q:BQ n u=>Ar p.1 q.1) (λ p q=>B6 p.1 q.1) P k
end AP.Ah
namespace AP.Be
open AE AE.AL AE.AN AE.AT
abbrev Da(N:vK)(u:AF)(k:vK):={p:AJ (N+1) u×AJ (N+1) u//p∈AP.Ac As/\(AK p.1\AK p.2).card=k}
abbrev Bu(M:vK)(u:AF):={T:AJ M u//BW T}
def GF{M:vK}{u:AF}(T U:Bu M u):Prop:=As T.1 U.1
abbrev J0(M:vK)(u:AF)(s:vK):={p:Bu M u×Bu M u//p∈AP.Ac GF/\(AK p.1.1\AK p.2.1).card=s}
abbrev B7(n:vK)(u:AF)(s:vK):=J0 (2*n+1) u s
end AP.Be
namespace AP.Ah
open AE AE.AL AE.AN
variable{n:vK}{u:AF}{c:An n}
lemma Vj(N:vK)(u:AF)(k:vK):vV (HS N u (λ _=>xO) k)=vV (Be.Da N u k):=by let E:=C1 N u;apply vY;exact(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=Ar) (s:=As) Jg p.1 p.2) (x1 trivial)
lemma Qv(Z:A1 (2*n+1) u)(k:vK):vV (GW n u (λ _=>xO) k)=vV (Be.B7 n u k):=by let E:=Fk Z;apply vY;exact(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=λ x y=>Ar x.1 y.1) (s:=Be.GF) (L0 Z) p.1 p.2) (x1 trivial)
lemma OK(Z:c.Nodup)(Y:c.length=n)(p:BQ n (AW c)):BL p.1↔F6 (Fk (DZ c) p):=by apply QU Z Y;intro i X;change p.1.1 i=Bq (C1 _ _ p.1) (i+1)-1;rw[H_ _ i X,vS]
lemma SI(Z:c.Nodup)(Y:c.length=n)(k:vK):vV (GU c k)=vV (GW n (AW c) (λ z=>BL z.1) k):=by symm;apply vY;let E:=Fk (DZ c);exact(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=λ x y=>Ar x.1 y.1) (s:=Gs) (L0 (DZ c)) p.1 p.2) (xY (OK Z Y p.2) jR)
end AP.Ah
namespace AP.Ah
open AE F4
variable{N n t L:vK}{u:AF}
lemma RJ(p:Perm N u)(Z:t<=N)(h:Ax p t):Cs p t↔BL (Cc p Z h):=by refine⟨λ f=>Ny p Z f,λ f=>⟨h,?_⟩⟩;intro i Y it e;apply f i Y it;intro j X;rw[Eb _ _ _ X];exact e j (by omega)
def Ca{N t:vK}(u:AF)(Y:t<=N):{p:Perm N u//Ax p t}≃(Perm t u×Perm (N-t) (A5 u t))where
 toFun p:=(Cc p.1 Y p.2,Dt p.1 t p.2)
 invFun q:=⟨DU (by omega:N=t+(N-t)) q.1 q.2,JR _ q.1 q.2⟩
 left_inv p:=by apply xL;apply Perm.ext;intro i Z;dsimp only;by_cases it:i<t;{rw[D7 _ _ _ it,Eb _ _ _ it]};{rw[Dn _ _ _ (by omega),HI _ _ _ (by omega),show t+(i-t)=i by omega]}
 right_inv q:=by apply y2;{apply Perm.ext;intro i Z;dsimp only;rw[Eb _ _ _ Z,D7 _ _ _ Z]};{apply Perm.ext;intro i Z;dsimp only;apply vN (n:=t);rw[HI _ _ _ Z,Dn _ _ _ (by omega),show t+i-t=i by omega]}
lemma P2(u:AF)(Z:t<=N)(x:{p:Perm N u//Ax p t}):Cs x.1 t↔BL (Ca u Z x).1:=RJ x.1 Z x.2
lemma OL(d:N=t+L)(a a':Perm t u)(b b':Perm L (A5 u t)):Ar (DU d a b) (DU d a' b')↔Ar a a'/\Ar b b':=by constructor;{intro h;constructor;{intro i j V Y Z;(have it:i<t:=by lia);have f:=h i j V (by lia);rw[D7 _ _ _ it,D7 _ _ _ Y,D7 _ _ _ it,D7 _ _ _ Y]at f;exact f Z};{intro i j V Y Z;have f:=h (t+i) (t+j) (by lia) (by lia);simp only[Dn _ _ _ (qU t i),Dn _ _ _ (qU t j),vT,vO]at f;exact f Z}};{rintro⟨f,g⟩i j V T Z;by_cases Y:j<t;{(have it:i<t:=by lia);rw[D7 _ _ _ it,D7 _ _ _ Y]at Z⊢;exact f _ _ V Y Z};(have U:t<=i:=by by_contra! X;rw[D7 _ _ _ X,Dn _ _ _ (by lia)]at Z;have:=a.AO i X;lia);rw[Dn _ _ _ U,Dn _ _ _ (by lia)]at Z⊢;exact Nat.add_lt_add_left (g (i-t) (j-t) (by lia) (by lia) (by lia)) _}
lemma P0(u:AF)(Z:t<=N)(x y:{p:Perm N u//Ax p t}):Ar x.1 y.1↔Ar (Ca u Z x).1 (Ca u Z y).1/\Ar (Ca u Z x).2 (Ca u Z y).2:=by obtain⟨p,rfl⟩:=(Ca u Z).symm.surjective x;obtain⟨q,rfl⟩:=(Ca u Z).symm.surjective y;rw[wA,wA];exact OL (show N=t+(N-t)by omega) p.1 q.1 p.2 q.2
def IP(Z:t<=n)(p:{p:BQ n u//Ax p.1 t}):Perm t u×BQ (n-t) (A5 u t):=(Cc p.1.1 (by omega:t<=2*n) p.2,⟨GB p.1 p.2 Z,UJ p.1 p.2 Z⟩)
def PH(Z:AN.A1 (2*n+1) u)(Y:t<=n)(q:Perm t u×BQ (n-t) (A5 u t)):{p:BQ n u//Ax p.1 t}:=⟨⟨Bu Z Y q.1 q.2,Tk Z Y q.1 q.2⟩,JR (show 2*n=t+(2*n-t)by omega) _ _⟩
def CU{n t:vK}{u:AF}(Z:AN.A1 (2*n+1) u)(X:t<=n):{p:BQ n u//Ax p.1 t}≃(Perm t u×BQ (n-t) (A5 u t))where
 toFun:=IP X
 invFun:=PH Z X
 left_inv p:=by apply xL;apply xL;apply Perm.ext;intro i Y;dsimp only[PH,IP];by_cases h:i<t;{rw[JJ _ _ _ _ h,Eb _ _ _ h]};by_cases g:2*n-1-i<t;{have e:=MN Z X (IP X p).1 (IP X p).2 g;dsimp only[IP]at e;rw[show 2*n-1-(2*n-1-i)=i by omega,Eb _ _ _ g]at e;rw[e];have:=p.1.2 i Y;omega};obtain⟨j,rfl⟩:∃j,i=t+j:=⟨i-t,by omega⟩;rw[JV _ _ _ _ (by omega)];exact JL p.1 p.2 X (by omega)
 right_inv q:=by apply y2;{apply Perm.ext;intro i Y;dsimp only[IP,PH];rw[Eb _ _ _ Y,JJ _ _ _ _ Y]};{apply xL;apply Perm.ext;intro i Y;dsimp only[IP];apply vN (n:=t);rw[JL _ _ _ Y];exact JV _ _ _ _ Y}
lemma Pr(Z:AN.A1 (2*n+1) u)(Y:t<=n)(x:{p:BQ n u//Ax p.1 t}):Cs x.1.1 t↔BL (CU Z Y x).1:=RJ x.1.1 (by omega:t<=2*n) x.2
lemma Ws(Z:AN.A1 (2*n+1) u)(X:t<=n)(x y:Perm t u)(h:Ar x y):Ar (AZ Z X x) (AZ Z X y):=by intro i j Q R Y;(have it:i<t:=by lia);rw[Hr _ _ _ it,Hr _ _ _ R]at Y⊢;have V:=x.AO (t-1-j) (by lia);have U:=x.AO (t-1-i) (by lia);have T:=y.AO (t-1-j) (by lia);have S:=y.AO (t-1-i) (by lia);have:=h (t-1-j) (t-1-i) (by lia) (by lia) (by lia);lia
lemma ZX(Z:AN.A1 (2*n+1) u)(Y:t<=n)(x y:Perm t u)(a b:BQ (n-t) (A5 u t)):Ar (Bu Z Y x a) (Bu Z Y y b)↔Ar x y/\Ar a.1 b.1:=by rw[Bu,Bu,OL,OL];exact⟨λ⟨h,k,_⟩=>⟨h,k⟩,λ⟨h,k⟩=>⟨h,k,Ws Z Y x y h⟩⟩
lemma Pp(Z:AN.A1 (2*n+1) u)(Y:t<=n)(x y:{p:BQ n u//Ax p.1 t}):Ar x.1.1 y.1.1↔Ar (CU Z Y x).1 (CU Z Y y).1/\Ar (CU Z Y x).2.1 (CU Z Y y).2.1:=by obtain⟨p,rfl⟩:=(CU Z Y).symm.surjective x;obtain⟨q,rfl⟩:=(CU Z Y).symm.surjective y;rw[wA,wA];exact ZX Z Y p.1 q.1 p.2 q.2
end AP.Ah
namespace AP.Ah
open AE AE.AL AE.AT AE.AN F4
variable{t n:vK}{u v:AF}
lemma Xb(x:Perm t u)(y:Perm t v)(Z:∀i,0< i->i<=t->v (t+1-i)=!(u i))(Y:∀i,i<t->y.1 (t-1-i)+x.1 i=t-1)(s k:vK)(V:k<=t+1):Am (t+1) u x.CJ.AM s k↔Am (t+1) v y.CJ.AM (t-s) (t+1-k):=by rcases qK k with rfl|h₀;{simp[Am]};rcases tC V with rfl|hh;{simp[Am]};(have U:y.CJ.AM (t+1-k)+x.CJ.AM k=t+1:=by change y.1 (t+1-k-1)+1+(x.1 (k-1)+1)=_;rw[show t+1-k-1=t-1-(k-1)by omega];have:=Y (k-1) (by omega);omega);have X:=x.AO (k-1) (by omega);have T:x.CJ.AM k=x.1 (k-1)+1:=rfl;simp only[Am,Z k h₀ (by omega)];cases u k<;>simp<;>omega
def HM(t:vK)(e:AQ):AQ:=(t+1-e.2,t+1-e.1)
lemma O3{e:AQ}(Z:AR (t+1) e):HM t (HM t e)=e:=by unfold AR at Z;apply y2<;>dsimp only[HM]<;>omega
lemma S8(x:Perm t u)(y:Perm t v)(Z:∀i,0< i->i<=t->v (t+1-i)=!(u i))(Y:∀i,i<t->y.1 (t-1-i)+x.1 i=t-1)(e:AQ)(S:e∈(C1 _ _ x).AA):HM t e∈(C1 _ _ y).AA:=by obtain⟨a,b⟩:=e;obtain⟨⟨X,T⟩,s,R,Q,P⟩:=S;change a<b at X;change b<=t+1 at T;have F:=Xb x y Z Y;refine⟨⟨by dsimp[HM];omega,by dsimp[HM];omega⟩,t-s,(F s b T).mp Q,(F s a (by omega)).mp R,?_⟩;intro k O N M;change t+1-b<k at O;change k<t+1-a at N;(have V:a<t+1-k:=by omega);(have U:t+1-k<b:=by omega);apply P (t+1-k) V U;apply(F s (t+1-k) (by omega)).mpr;rwa[show t+1-(t+1-k)=k by omega]
lemma QR(x z:Perm t u)(y w:Perm t v)(V:∀i,0< i->i<=t->v (t+1-i)=!(u i))(U:∀i,i<t->y.1 (t-1-i)+x.1 i=t-1)(Y:∀i,0< i->i<=t->u (t+1-i)=!(v i))(X:∀i,i<t->z.1 (t-1-i)+w.1 i=t-1):B6 x z<=B6 y w:=by apply w8 (HM t);{intro e T;obtain⟨a,b⟩:=kW.mp T;have f:=(Ao _ _).mp a;refine kW.mpr ⟨(Ao _ _).mpr (S8 x y V U e f),?_⟩;intro g;apply b;rw[Ao];have H:=S8 w z Y X _ ((Ao _ _).mp g);rwa[O3 ((C1 _ _ x).AG _ f)]at H};{intro e T f S R;have Z(d)(H:d∈AK (C1 t u x)\AK (C1 t u z)):AR (t+1) d:=(C1 t u x).AG _ ((Ao _ _).mp (kW.mp H).1);simpa only[O3 (Z e T),O3 (Z f S)]using x5 (HM t) R}
lemma Wg(Z:A1 (2*n+1) u)(T:t<=n)(x z:Perm t u):B6 (AZ Z T x) (AZ Z T z)=B6 x z:=by let v:=A5 (A5 u t) (2*(n-t));(have X(i)(V:0< i)(it:i<=t):v (t+1-i)=!(u i):=by unfold v A5;rw[show t+(2*(n-t)+(t+1-i))=2*n+1-i by lia];exact Z i V (by lia));(have Y(i)(V:0< i)(it:i<=t):u (t+1-i)=!(v i):=by have c:=X (t+1-i) (by lia) (by lia);rw[show t+1-(t+1-i)=i by lia]at c;rw[c,zP]);(have S(a:Perm t u)(i)(V:i<t):(AZ Z T a).1 (t-1-i)+a.1 i=t-1:=by rw[Hr _ _ _ (by lia),show t-1-(t-1-i)=i by lia];have:=a.AO i V;lia);(have U(a:Perm t u)(i)(V:i<t):a.1 (t-1-i)+(AZ Z T a).1 i=t-1:=by rw[Hr _ _ _ V];have:=a.AO (t-1-i) (by lia);lia);exact tR (QR _ _ _ _ Y (U x) X (S z)) (QR _ _ _ _ X (S x) Y (U z))
end AP.Ah
namespace AP.Ah.DC
open AE AE.AT AE.AL AE.AN F4
open scoped Classical
variable{N t A B:vK}{u:AF}
structure BJ(N t:vK)(u:AF)(A B:vK):Prop where
 left:A<=t
 right:t<B
 AO:B<=N+1
 EI:A=0\/u A=zS
 Ew:B=N+1\/u B=zH
 BK:∀i,A< i->i<=t->u i=zH
 B_:∀i,t< i->i<B->u i=zS
lemma GO(u:AF)(Y:t<=N):∃A B,BJ N t u A B:=by let A:=qN (λ i=>i=0\/u i=zS) t;have Z:∃j,t<j/\(j=N+1\/u j=zH):=⟨N+1,by omega,yO rfl⟩;let B:=qM Z;have s:=qT Z;refine⟨A,B,qP _,s.1,qS Z ⟨by omega,yO rfl⟩,qQ (P:=λ i=>i=0\/u i=zS) (yK t) (yO rfl),s.2,?_,?_⟩;{intro i l h;exact zE.mpr (λ a=>qO l h (yP a))};{intro i l h;exact zG (λ a=>qR Z h ⟨l,yP a⟩)}
def Fa(t B:vK)(e:AQ):AQ:=(e.1,if e.2<=t then e.2 else B+(e.2-(t+1)))
def Fz(t A:vK)(e:AQ):AQ:=(if e.1=0 then A else t+e.1,t+e.2)
lemma Ua(g:BJ N t u A B):jK (Fa t B):=by rintro⟨i,j⟩⟨a,b⟩e;have:=g.right;simp only[Fa,y5]at e;apply y2<;>dsimp only<;>split_ifs at e<;>omega
lemma Ub(g:BJ N t u A B):jK (Fz t A):=by rintro⟨i,j⟩⟨a,b⟩e;have:=g.left;simp only[Fz,y5]at e;apply y2<;>dsimp only<;>split_ifs at e<;>omega
def AA(p:Perm N u):=AK (C1 N u p)
lemma ML(p:Perm N u)(e:AQ):e∈AA p↔e∈Cw (N+1) u p.CJ.AM:=Ao (C1 N u p) e
lemma JB(p:Perm N u){e}(Z:e∈AA p):AR (N+1) e:=((ML p e).mp Z).1
section
variable(g:BJ N t u A B)(p:Perm N u)(Y:t<=N)(Z:Ax p t)
include g Z Y
lemma Zk:(AA (Cc p Y Z)).image (Fa t B)⊆AA p:=by intro e L;obtain⟨⟨a,b⟩,T,rfl⟩:=kQ.mp L;rw[ML]at T⊢;obtain⟨⟨Q,K⟩,s,P,J,U⟩:=T;change a<b at Q;change b<=t+1 at K;have x:=g.left;have y:=g.right;have z:=g.AO;(have X(j:vK)(D:j<=t):Am (t+1) u (Cc p Y Z).CJ.AM s j↔Am (N+1) u p.CJ.AM (min s t) j:=by by_cases H:j=0;{simp[Am,H]};have G:=(Z (j-1) (by omega)).mpr (show j-1<t by omega);simp only[Am,Perm.CJ,Eb p Y Z (show j-1<t by omega),tS,show p.1 (j-1)+1<=t by omega,x2,show j≠t+1 by omega,show j≠N+1 by omega]);(have V(j:vK)(C:t<j)(A:j<=N):Am (N+1) u p.CJ.AM (min s t) j↔u j=zH:=by have G:=Z (j-1) (by omega);(have F:¬p.1 (j-1)+1<=min s t:=by omega);simp[Am,Perm.CJ,F,show j≠0 by omega,show j≠N+1 by omega]);by_cases O:b<=t;{simp only[Fa,tI O];refine⟨⟨Q,by dsimp;omega⟩,min s t,(X a (by omega)).mp P,(X b O).mp J,?_⟩;intro i R S h;exact U i R S ((X i (by omega)).mpr h)};{(have E:b=t+1:=by omega);simp only[Fa,tH (show¬t+1<=t by omega),E,yC,vU];refine⟨⟨by dsimp;omega,by dsimp;omega⟩,min s t,(X a (by omega)).mp P,?_,?_⟩;{by_cases M:B=N+1;{exact yP (yO M)};exact(V B y (by omega)).mpr (g.Ew.resolve_left M)};{intro i R S h;change i<B at S;by_cases it:i<=t;{exact U i R (by change i<b;omega) ((X i it).mpr h)};{have m:=(V i (by omega) (by omega)).mp h;exact zK (m.symm.trans (g.B_ i (by omega) S))}}}
lemma ZG:(AA (Dt p t Z)).image (Fz t A)⊆AA p:=by intro e K;obtain⟨⟨a,b⟩,U,rfl⟩:=kQ.mp K;rw[ML]at U⊢;obtain⟨⟨J,P⟩,s,H,M,T⟩:=U;change a<b at J;change b<=N-t+1 at P;have x:=g.left;(have Y(j:vK)(G:0<j)(F:j<=N-t+1):Am (N-t+1) (A5 u t) (Dt p t Z).CJ.AM s j↔Am (N+1) u p.CJ.AM (t+s) (t+j):=by by_cases e:j=N-t+1;{exact tN (yP (yO e)) (yP (yO (by omega)))};have E:=HI p Z (j-1) (by omega);(have S:p.1 (t+j-1)+1<=t+s↔(Dt p t Z).1 (j-1)+1<=s:=by rw[show t+j-1=t+(j-1)by omega];omega);simp only[Am,A5,Perm.CJ,S,e,show t+j≠N+1 by omega,show j≠0 by omega,show t+j≠0 by omega]);(have X(j:vK)(G:0<j)(D:j<=t):Am (N+1) u p.CJ.AM (t+s) j↔u j=zS:=by have C:=(Z (j-1) (by omega)).mpr (show j-1<t by omega);(have O:p.1 (j-1)+1<=t+s:=by omega);simp[Am,Perm.CJ,O,show j≠0 by omega,show j≠N+1 by omega]);(have R(i:vK)(B:t< i)(V:a< i-t)(Q:i<t+b)(h:Am (N+1) u p.CJ.AM (t+s) i):wJ:=by have m:=Y (i-t) (by omega) (by omega);rw[show t+(i-t)=i by omega]at m;exact T (i-t) V (by change i-t<b;omega) (m.mpr h));by_cases L:a=0;{simp only[Fz,tI L];refine⟨⟨by dsimp;omega,by dsimp;omega⟩,t+s,?_,(Y b (by omega) P).mp M,?_⟩;{by_cases BK:A=0;{exact yO BK};exact(X A (by omega) x).mpr (g.EI.resolve_left BK)};{intro i V Q h;change A< i at V;change i<t+b at Q;by_cases it:i<=t;{have m:=(X i (by omega) it).mp h;exact zK ((g.BK i V it).symm.trans m)};exact R i (by omega) (by omega) Q h}};{simp only[Fz,tH L];refine⟨⟨by dsimp;omega,by dsimp;omega⟩,t+s,(Y a (by omega) (by omega)).mp H,(Y b (by omega) P).mp M,?_⟩;intro i V Q h;change t+a< i at V;exact R i (by omega) (by omega) Q h}
end
end AP.Ah.DC
namespace AP.Ah
open AE AE.AL AE.AT F4
open Finset
variable{N t A B:vK}{u:AF}
namespace DC
lemma CB(p:Perm N u):(AA p).card=2*N+1:=Kq (C1 N u p)
lemma M6(g:BJ N t u A B){P Q:wX AQ}(Z:∀e∈P,AR (t+1) e)(Y:∀e∈Q,AR (N-t+1) e):((P.image (Fa t B))∩(Q.image (Fz t A))).card<=1:=by(suffices h:(P.image (Fa t B))∩(Q.image (Fz t A))⊆{(A,B)}by exact(w7 h).trans (by simp));intro e X;obtain⟨l,r⟩:=kT.mp X;obtain⟨⟨a,b⟩,V,rfl⟩:=kQ.mp l;obtain⟨⟨d,f⟩,U,T⟩:=kQ.mp r;have x:=Z _ V;have y:=Y _ U;have:=g.left;have:=g.right;simp only[AR]at x y;simp only[Fa,Fz,y5]at T;simp only[kX,Fa,y5];split_ifs at*<;>omega
lemma Bu(g:BJ N t u A B)(p:Perm N u)(Y:t<=N)(Z:Ax p t):let L:=(AA (Cc p Y Z)).image (Fa t B);let R:=(AA (Dt p t Z)).image (Fz t A);AA p=L∪R/\(L∩R).card=1:=by let L:=(AA (Cc p Y Z)).image (Fa t B);let R:=(AA (Dt p t Z)).image (Fz t A);have X:L∪R⊆AA p:=union_subset (Zk g p Y Z) (ZG g p Y Z);have le:=w7 X;rw[CB]at le;have l:L.card=2*t+1:=(w6 _ (Ua g)).trans (CB _);have r:R.card=2*(N-t)+1:=(w6 _ (Ub g)).trans (CB _);have AW:(L∩R).card<=1:=M6 g (λ _ h=>JB (Cc p Y Z) h) (λ _ h=>JB (Dt p t Z) h);have Bs:=kF L R;change AA p=L∪R/\(L∩R).card=1;exact⟨(kI X (by rw[CB];omega)).symm,by omega⟩
lemma JA9(g:BJ N t u A B)(p q:Perm N u)(Z:t<=N)(V:Ax p t)(U:Ax q t):(AA p∪AA q).card+1=(AA (Cc p Z V)∪AA (Cc q Z U)).card+(AA (Dt p t V)∪AA (Dt q t U)).card:=by let X:=AA (Cc p Z V);let S:=AA (Cc q Z U);let Y:=AA (Dt p t V);let Q:=AA (Dt q t U);let L:=(X∪S).image (Fa t B);let R:=(Y∪Q).image (Fz t A);(have a:∀e∈X∪S,AR (t+1) e:=by intro e P;rcases kZ.mp P with h|h;{exact JB (Cc p Z V) h};{exact JB (Cc q Z U) h});(have b:∀e∈Y∪Q,AR (N-t+1) e:=by intro e P;rcases kZ.mp P with h|h;{exact JB (Dt p t V) h};{exact JB (Dt q t U) h});(have O:1<=(L∩R).card:=by rw[<-(Bu g p Z V).2];exact w7 (inter_subset_inter (image_mono _ subset_union_left) (image_mono _ subset_union_left)));have T:(L∩R).card=1:=tR (M6 g a b) O;(have M:AA p∪AA q=L∪R:=by rw[(Bu g p Z V).1,(Bu g q Z U).1];unfold L R X S Y Q;rw[image_union,image_union];ac_rfl);have Bs:=kF L R;rw[T,show L.card=(X∪S).card from w6 _ (Ua g),show R.card=(Y∪Q).card from w6 _ (Ub g)]at Bs;rw[M];exact Bs
lemma IH(p q:Perm N u):B6 p q+(2*N+1)=(AA p∪AA q).card:=by(have e:(AA p\AA q)∪AA q=AA p∪AA q:=by ext i;simp only[kZ,kW];tauto);rw[<-e,kG sdiff_disjoint,CB];rfl
end DC
open DC
lemma SP(p q:Perm N u)(Z:t<=N)(Y:Ax p t)(X:Ax q t):B6 p q=B6 (Cc p Z Y) (Cc q Z X)+B6 (Dt p t Y) (Dt q t X):=by obtain⟨a,b,g⟩:=GO u Z;have w:=JA9 g p q Z Y X;rw[<-IH,<-IH,<-IH]at w;omega
end AP.Ah
namespace AP.Ah
open AE AE.AN F4
variable{N L t n:vK}{u:AF}
section
lemma Qi{L M:vK}(d:L=M)(a b:Perm L u)(x y:Perm M u)(e:∀i,i<L->a.1 i=x.1 i)(f:∀i,i<L->b.1 i=y.1 i):B6 a b=B6 x y:=by subst M;rw[Perm.ext e,Perm.ext f]
lemma P1(u:AF)(Z:t<=N)(x y:{p:Perm N u//Ax p t}):B6 x.1 y.1=B6 (Ca u Z x).1 (Ca u Z y).1+B6 (Ca u Z x).2 (Ca u Z y).2:=SP x.1 y.1 Z x.2 y.2
lemma Sw(d:N=t+L)(a b:Perm t u)(x y:Perm L (A5 u t)):B6 (DU d a x) (DU d b y)=B6 a b+B6 x y:=by(have Y:t<=N:=by lia);rw[SP _ _ Y (JR d a x) (JR d b y)];congr 1;{apply Qi rfl<;>intro i Z<;>rw[Eb _ _ _ Z,D7 _ _ _ Z]};{apply Qi (by lia:N-t=L)<;>intro i Z<;>apply vN (n:=t)<;>rw[HI _ _ _ Z,Dn _ _ _ (by lia),show t+i-t=i by lia]}
lemma Yk(Z:A1 (2*n+1) u)(Y:t<=n)(x y:Perm t u)(a b:BQ (n-t) (A5 u t)):B6 (Bu Z Y x a) (Bu Z Y y b)=2*B6 x y+B6 a.1 b.1:=by rw[Bu,Bu,Sw,Sw,Wg];omega
lemma Pq(Z:A1 (2*n+1) u)(Y:t<=n)(x y:{p:BQ n u//Ax p.1 t}):B6 x.1.1 y.1.1=2*B6 (CU Z Y x).1 (CU Z Y y).1+B6 (CU Z Y x).2.1 (CU Z Y y).2.1:=by obtain⟨p,rfl⟩:=(CU Z Y).symm.surjective x;obtain⟨q,rfl⟩:=(CU Z Y).symm.surjective y;rw[wA,wA];exact Yk Z Y p.1 q.1 p.2 q.2
end
end AP.Ah
namespace AP.Ah
open AE AE.AN AP.HR
variable{N n k t:vK}{u:AF}
lemma Gh:MX (@Ar N u):=⟨Ar.refl,λ _ _ a b=>a.antisymm b⟩
lemma Oq:MX (λ p q:BQ n u=>Ar p.1 q.1):=⟨λ _=>Ar.refl _,λ _ _ a b=>xL (a.antisymm b)⟩
lemma G8(p:Perm N u):B6 p p=0:=by simp[B6]
noncomputable section
def O(N:vK)(u:AF)(k:vK):=vV (HS N u (λ _=>xO) k)
def F(N:vK)(u:AF)(k:vK):=vV (HS N u BL k)
def B(n:vK)(u:AF)(k:vK):=vV (GW n u (λ _=>xO) k)
def G(n:vK)(u:AF)(k:vK):=vV (GW n u (λ p=>BL p.1) k)
def H3(N:vK)(u:AF)(k:vK):=vV (Cb (@Ar N u) (λ p q=>2*B6 p q) BL k)
end
lemma JAD(N:vK)(u:AF)(k:vK):H3 N u (2*k)=F N u k:=by apply vY;exact(wF _).subtypeEquiv λ p=>xY jR (xY jR (q6 (by decide:2≠0)))
lemma JBQ(N:vK)(u:AF)(Z:0<k):H3 N u (2*k-1)=0:=by unfold H3;haveI:jT (Cb (@Ar N u) (λ p q=>2*B6 p q) BL (2*k-1)):=⟨λ x=>by have h:2*B6 x.1.1 x.1.2=2*k-1:=x.2.2.2;omega⟩;exact v4
lemma Wx(Y:0<k)(u:AF)(Z:t+1<=N):vV (HS N u (λ p=>Cs p (t+1)) k)=F (t+1) u k*x4 (N-(t+1))+x4 t*O (N-(t+1)) (A5 u (t+1)) k:=by unfold HS;rw[L_ (λ p=>Ax p (t+1)) (λ h c=>h.JP c) (λ _ h=>h.1)];let a:=@Ar (t+1) u;let b:=@Ar (N-(t+1)) (A5 u (t+1));refine(SS (r:=DR a b) (P:=λ z=>BL z.1) (f:=H2 B6 B6) (Ca u Z) (P0 u Z) (P2 u Z) (P1 u Z)).trans ?_;rw[LJ (r:=a) (s:=b) Gh Gh Y G8 G8,Lr,Ji];rfl
lemma Y7(X:0<k)(Z:A1 (2*n+1) u)(Y:t+1<=n):vV (GW n u (λ p=>Cs p.1 (t+1)) k)=H3 (t+1) u k*(2*(n-(t+1))).choose (n-(t+1))+x4 t*B (n-(t+1)) (A5 u (t+1)) k:=by unfold GW;rw[L_ (λ p:BQ n u=>Ax p.1 (t+1)) (λ h c=>h.JP c) (λ _ h=>h.1)];let a:=@Ar (t+1) u;let b:=λ p q:BQ (n-(t+1)) (A5 u (t+1))=>Ar p.1 q.1;refine(SS (r:=DR a b) (P:=λ z=>BL z.1) (f:=H2 (λ p q=>2*B6 p q) (λ p q=>B6 p.1 q.1)) (CU Z Y) (Pp Z Y) (Pr Z Y) (Pq Z Y)).trans ?_;rw[LJ (r:=a) (s:=b) Gh Oq X (λ x=>by simp only[G8,mul_zero]) (λ x=>G8 x.1),Lg (Hz Z Y),Ji];rfl
lemma VN(Y:0<k)(N:vK)(u:AF):O (N+1) u k=F (N+1) u k+∑i∈k2 N,(F (i+1) u k*x4 (N-i)+x4 i*O (N-i) (A5 u (i+1)) k):=by(have Z(p:Perm (N+1) u)(h:¬BL p):∃t,0<t/\t<=N/\Ax p t:=by unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;exact⟨t,a,by omega,v⟩);have e:=L5 Ar B6 k id (qZ N) Z;rw[<-wR (λ i=>F (i+1) u k*x4 (N-i)+x4 i*O (N-i) (A5 u (i+1)) k)];refine e.trans (x6 (·+·) rfl (k8 rfl λ i _=>?_));simpa only[vR,id_eq,HS]using Wx Y u (show i.1+1<=N+1 by have:=i.2;omega)
lemma QK(X:0<k)(V:0<n)(Y:A1 (2*n+1) u):B n u k=G n u k+∑i∈k2 n,(H3 (i+1) u k*(2*(n-1-i)).choose (n-1-i)+x4 i*B (n-1-i) (A5 u (i+1)) k):=by(have Z(p:BQ n u)(h:¬BL p.1):∃t,0<t/\t<=n/\Ax p.1 t:=by unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;rcases tU t n with l|l;{exact⟨t,a,l,v⟩};{exact⟨2*n-t,by lia,by lia,Nz p.2 v⟩});have e:=L5 (λ x y:BQ n u=>Ar x.1 y.1) (λ p q=>B6 p.1 q.1) k xM (by lia:n<2*n) Z;rw[<-wR (λ i=>H3 (i+1) u k*(2*(n-1-i)).choose (n-1-i)+x4 i*B (n-1-i) (A5 u (i+1)) k)];refine e.trans (x6 (·+·) rfl (k8 rfl λ i _=>?_));have w:=Y7 X Y (show i.1+1<=n from i.2);rw[show n-(i.1+1)=n-1-i.1 by lia]at w;exact w
end AP.Ah
namespace AP.Ah
open Finset E_
lemma P3{n k b:vK}{U V:vK->vK}(T:k<=n)(BK:∀j,j<k->U j=0)(B_:∀j,k<=j->U j=b*V (j-k)):E7 U n=b*E7 V (n-k):=by unfold E7;rw[B_ n T,Nat.mul_sub,k1];congr 1;(have Z:(∑i∈k2 (n-k),x4 i*U (n-1-i))=∑i∈k2 n,x4 i*U (n-1-i):=by apply sum_subset (range_mono (yA n k));intro i Y X;simp only[kV]at Y X;rw[BK _ (by omega),mul_zero]);rw[<-Z];apply k8 rfl;intro i Y;have S:=kV.mp Y;rw[B_ _ (by omega),show n-1-i-k=n-k-1-i by omega,fM]
lemma Zu{n k b:vK}{U:vK->vK}(Y:1<=k)(Z:k<=n)(X:U 0=0)(h:∀j,0<j->U j=b*qC (2*j-k) j):E7 U n=b*qC (2*n-k-1) (n-1):=by(have BK(j)(V:j<k):U j=0:=by rcases qK j with rfl|hp;{exact X};{rw[h j hp,qD (by lia:2*j-k<j),mul_zero]});(have B_(j)(V:k<=j):U j=b*Cl k (j-k):=by rw[h j (by lia),Cl,show 2*(j-k)+k=2*j-k by lia];congr 1;apply qH;lia);rw[P3 Z BK B_,JBN Y Z]
end AP.Ah
namespace AP.DV
open E_ PowerSeries
open Finset
noncomputable section
abbrev C5:=yS
abbrev H:=CK
def V(k:vK):vK⟦X⟧:=H*C5^k*X^(k+1)
def T (k:vK):vK⟦X⟧:=V k*C5
def U(k:vK):vK⟦X⟧:=T k*C5
def D(F:vK⟦X⟧):=y0 vK F*X
lemma EY (F:vK⟦X⟧)(m:vK):yV m (D F)=m*yV m F:=by
 cases m with
 |zero=>simp [D]
 |succ m=>rw [D,yY,yW];simp [fK]
lemma M1 (G:vK⟦X⟧):G*C5=G+(C5*(G*C5))*X:=by
 calc
  _=G*(C5^2*X+1):=by rw [yU]
  _=_:=by ring
lemma JBO(k:vK):U k+D (U k)=(D (T k)+V k*H)*C5:=by unfold D U;rw[z5,fY,fY];unfold T H CK C5;ring
lemma JY(k m:vK):yV m (U k)=(2*m-k).choose (m+1):=by(have e:U k=CK*yS^(k+2)*X^(k+1):=by unfold U T V H C5;ring);rw[e,yX];split_ifs with h;{rw[Fh,CS,show 2*(m-(k+1))+(k+2)=2*m-k by omega];exact qH (by omega)};{exact(qD (by omega:2*m-k< m+1)).symm}
lemma UO(k m:vK):yV m (T k)=if k+1<=m then(2*m-k-1).choose m else 0:=by(have e:T k=CK*yS^(k+1)*X^(k+1):=by unfold T V H C5;ring);rw[e,yX];split_ifs with h;{rw[Fh,CS,show 2*(m-(k+1))+(k+1)=2*m-k-1 by omega];exact qH (by omega)};{rfl}
lemma U2(k:vK):yV 0 (V k)=0:=by simp[V,yX]
lemma JCG(k m:vK):yV m (D (T k))=m*(2*m-k-1).choose m:=by rw[EY,UO];split_ifs with h;{rfl};{by_cases e:m=0;{simp[e]};{rw[qD (by omega:2*m-k-1< m)]}}
lemma KF(F G:vK⟦X⟧)(m:vK):yV m (F*G)=∑i∈k2 (m+1),yV i F*yV (m-i) G:=by rw[coeff_mul,w1 (f:=λ i j=>yV i F*yV j G)]
lemma Lj (F:vK⟦X⟧)(m:vK):
  yV m (C5*F*X)=∑i∈k2 m,x4 i*yV (m-1-i) F:=by
 cases m with
 |zero=>simp
 |succ m=>rw [yY,KF];simp [C5]
def Cc(k m:vK):=yV m (V k)
def BF(k m:vK):=(2*m-k).choose (m+1)
def B7(k m:vK):=(m+1)*BF k m
lemma YZ(k m:vK):BF k (m+1)=Cc k (m+1)+∑i∈k2 m,(Cc k (i+1)*x4 (m-i)+x4 i*BF k (m-i)):=by have a:=x5 (yV (m+1)) (M1 (T k));change yV (m+1) (U k)=yV (m+1) (T k+C5*U k*X)at a;rw[t8,Lj,JY]at a;(have t:yV (m+1) (T k)=yV (m+1) (V k)+∑i∈k2 m,yV (i+1) (V k)*x4 (m-i):=by rw[T,KF,jD,jC];simp[U2,C5,xS]);rw[t,jC]at a;simp only[JY,vS,yC,show(0-k).choose (0+1)=0 by simp,mul_zero,xW]at a;rw[k7,<-xR];exact a
lemma Zy(k m:vK):B7 k m=m*(2*m-k-1).choose m+∑i∈k2 m,(Cc k (i+1)*(2*(m-1-i)).choose (m-1-i)+x4 i*B7 k (m-1-i)):=by(have Z:U k+D (U k)=D (T k)+V k*H+C5*(U k+D (U k))*X:=by rw[JBO,<-M1]);have a:=x5 (yV m) Z;(have val(i:vK):yV i (U k+D (U k))=B7 k i:=by rw[t8,EY,JY,B7,BF];ring);rw[val,t8,t8,JCG,Lj,KF,jD]at a;simp only[val,U2,zero_mul,xW,H,Iq,CS]at a;rw[k7,<-xR,a];congr 2;apply k8 rfl;intro i _;rw[show m-(i+1)=m-1-i by omega];rfl
end
end AP.DV
namespace AP.Ah
open AE AE.AN CE
open Finset
variable{k n:vK}{u:AF}
structure I1(k:vK):Prop where
 Da:∀N u,O N u k=Ay k*DV.BF k N
 IW:∀{n u},A1 (2*n+1) u->B n u (2*k)=Ay k*DV.B7 k n
 PP:∀{n u},0<n->A1 (2*n+1) u->B n u (2*k-1)=BI k*(2*n-k).choose n
lemma Yu(Y:0<k)(Z:I1 k)(N:vK)(u:AF):F (N+1) u k=Ay k*DV.Cc k (N+1):=by induction N using q8 with|h N X=>have e:=VN Y N u;rw[Z.Da,DV.YZ,fI,k1]at e;apply vQ (m:=∑i∈k2 N,(F (i+1) u k*x4 (N-i)+x4 i*O (N-i) (A5 u (i+1)) k));rw[<-e];congr 1;apply k8 rfl;intro i V;rw[X i (kV.mp V),Z.Da];ring
lemma JCW (V:0 < k)(Z:I1 k)(U:0 < n)(Y:A1 (2*n+1) u):G n u (2*k)=Ay k*n*(2*n-k-1).choose n:=by have e:=QK (k:=2*k) (by omega) U Y;rw [Z.IW Y,DV.Zy,fI,k1] at e;(have T (i:vK)(S:i∈k2 n):H3 (i+1) u (2*k)*(2*(n-1-i)).choose (n-1-i)+x4 i*B (n-1-i) (A5 u (i+1)) (2*k)=Ay k*(DV.Cc k (i+1)*(2*(n-1-i)).choose (n-1-i)+x4 i*DV.B7 k (n-1-i)):=by have h:=kV.mp S;have X:=Hz Y (show i+1<=n by omega);rw [show n-(i+1)=n-1-i by omega] at X;rw [JAD,Yu V Z,Z.IW X];ring);rw [k8 rfl T] at e;exact (vQ e.symm).trans (fJ _ _ _).symm
lemma US(Y:0<k)(u:AF):B 0 u k=0:=by have Z(a b:BQ 0 u):a=b:=xL (Perm.ext λ i X=>by omega);(have _:jT (GW 0 u (λ _=>xO) k):=by refine⟨λ x=>?_⟩;have h:B6 x.1.1.1 x.1.2.1=k:=x.2.2.2;rw[Z x.1.1 x.1.2,G8]at h;omega);exact v4
lemma JC4(X:0<k)(Y:I1 k)(T:k<=n)(Z:A1 (2*n+1) u):G n u (2*k-1)=BI k*(2*n-k-1).choose (n-1):=by let U(m:vK):=if m=0 then 0 else BI k*(2*m-k).choose m;(have BF{m v}(h:A1 (2*m+1) v):B m v (2*k-1)=U m:=by rcases qK m with rfl|pos;{exact US (by omega) v};{rw[Y.PP pos h];exact(tH pos.ne').symm});have e:=QK (k:=2*k-1) (by omega) (by omega) Z;(have S(i:vK)(R:i∈k2 n):H3 (i+1) u (2*k-1)*(2*(n-1-i)).choose (n-1-i)+x4 i*B (n-1-i) (A5 u (i+1)) (2*k-1)=x4 i*U (n-1-i):=by have h:=kV.mp R;have V:=Hz Z (show i+1<=n by omega);rw[show n-(i+1)=n-1-i by omega]at V;rw[JBQ _ _ X,zero_mul,f3,BF V]);rw[k8 rfl S,BF Z]at e;rw[<-Zu (U:=U) X T (by simp[U]) (λ j h=>tH h.ne'),E_.E7,e,vS]
lemma T_(X:0<k)(Z:I1 k)(V:0<n){c:An n}(U:c.Nodup)(Y:c.length=n):vV (GU c (2*k))=Ay k*n*(2*n-k-1).choose n:=by rw[SI U Y];exact JCW X Z V (DZ c)
lemma JCR(X:0<k)(Z:I1 k)(V:k<=n){c:An n}(U:c.Nodup)(Y:c.length=n):vV (GU c (2*k-1))=BI k*(2*n-k-1).choose (n-1):=by rw[SI U Y];exact JC4 X Z V (DZ c)
end AP.Ah
namespace AP
open AE AE.AN OMA.S_oeis_a344717 CE Ah
variable{n k:vK}{c:An n}
def Kp(c:An n)(k:vK):=2*Fx c (2*k)=Ay k*(k+1)*qC (2*n-k-1) n
def Ky(c:An n)(k:vK):=Fx c (2*k-1)+(BI k+1-k)*qC (2*n-k-1) n=(BI k+1-k)*qC (2*n-k-1) (n-1)
lemma Ug(U:0<n)(V:c.Nodup)(Z:c.length=n)(Y:∀k,0<k->I1 k)(S:∀k,1<=k->k<=n->Kp c k)(R:∀k,1<=k->k<=n->Ky c k):PB c where
 diagonal:=Wh U V Z
 J1 k hk kn:=Z7 V Z hk kn ⟨T_ hk (Y k hk) U V Z,S k hk kn⟩
 Mj k hk kn:=by have T:=(N8 V Z (2*k-1)).trans (JCR hk (Y k hk) kn V Z);have d:=R k hk kn;unfold Ky at d;(have X:(k-1)+(BI k+1-k)=BI k:=by unfold BI Ay;split_ifs<;>omega);have Q:=x5 (·*qC (2*n-k-1) (n-1)) X;rw[xT]at Q;omega
end AP
namespace AP.Be
open AE AE.AL AE.AN AE.AT
open AE.AL.Ci AE.AL.CH
open AE.G6
open scoped Classical
variable{k n:vK}{u:AF}
lemma TY(X Y:AJ 1 u):X=Y:=by apply AJ.CW;intro e Z;apply Y.BX e (X.AG _ Z);intro f V;have U:=X.AG _ Z;have T:=Y.AG _ V;have S:f=e:=y2 (by unfold AR at*;omega) (by unfold AR at*;omega);subst f;exact X.Aj _ Z _ Z
lemma Rd(r k:vK)(Z:0<k)(v:AF):vV (EL r k v)=Ay k*(2*(r+1)-k).choose (r+2):=by have H:=T2 (B:=λ _=>AF) k 2 (Ay k) (λ n x=>vV (EL n k x)) (λ i Y x=>Wv Y x) (λ _=>WH Z) (λ n _ x A X=>Ue Z x A X) r v;rw[H,F8];split;{unfold CS;rw[show 2*(r-k)+(k+2)=2*(r+1)-k by omega];congr 1;exact qH (by omega:2*(r+1)-k=(r-k)+(r+2))};{rw[qD (by omega:2*(r+1)-k<r+2),q7]}
lemma Il (N:vK)(u:AF)(Z:0<k):
  vV (Da N u k)=CE.Ay k*(2*N-k).choose (N+1):=by
 cases N with
 |zero=>
  letI:jT (Da 0 u k):=⟨λ p=>by
   have e:=p.2.2
   rw [TY p.1.1 p.1.2,k4,w3] at e
   omega⟩
  simp only [v4,qD (by omega:2*0-k<0+1),q7]
 |succ r=>exact Rd r k Z u
lemma YE(r k:vK)(Y:AX (r+2) u):vV (D6 (r+2) u (k+1))=BI (k+1)*(2*(r+1)-(k+1)).choose (r+1):=by let B i:={v:AF//AX (i+2) v};let F(i:vK)(v:B i):=vV (D6 (i+2) v.1 (k+1));(have AY i(h:k< i)(v:B i)(A:vK->vK)(Z:∀j:wL i,∀b,F j b=A j):(i-k)*F i v=(i+1+1)*∑j:wL i,A j*x4 (i-j):=by have a:=We (h:=i+2) (k:=k+1) (by omega) (by omega) v.2 A;rw[show i+2-2=i by omega,show i+2-1-(k+1)=i-k by omega]at a;exact a (λ j w X=>Z j ⟨w,X⟩));have H:=T2 k 1 (BI (k+1)) F (λ i V v=>XQ (r:=i+1) (by omega) (by omega) v.1) (λ v=>WS (by omega) v.2) AY r ⟨u,Y⟩;change vV (D6 (r+2) u (k+1))=_ at H;rw[H,F8];split;{rw[<-show r+1-(k+1)=r-k by omega,Wd (n:=r+1) (k:=k+1) (by omega)];rfl};{rw[qD (by omega:2*(r+1)-(k+1)<r+1),q7]}
lemma Z9(Y:0<n)(Z:AX (n+1) u)(V:0<k):vV (J0 (2*(n+1)-1) u (2*k))=vV (I8 (n+1) u k):=by apply vY;apply(wF _).subtypeEquiv;intro p;change(_/\_)↔((∃i:wL (n+1),CN (n+1) i∈p.1.1.AA/\CN (n+1) i∈p.2.1.AA)/\_);refine⟨λ h=>⟨?_,h⟩,zB⟩;have e:=h.2;(have ne:p.1≠p.2:=by intro X;rw[X,k4,w3]at e;omega);obtain⟨j,⟨d,_⟩|⟨_,w⟩⟩:=Oi Y Z p.1 p.2 ne;{exact d};{omega}
lemma JA5(Y:0<n)(Z:AX (n+1) u)(V:0<k):vV (J0 (2*(n+1)-1) u (2*k-1))=vV (D6 (n+1) u k):=by apply vY;apply(wF _).subtypeEquiv;intro p;change(_/\_)↔(GI p.1 p.2/\_);refine⟨λ h=>⟨?_,h⟩,zB⟩;have e:=h.2;(have ne:p.1≠p.2:=by intro X;rw[X,k4,w3]at e;omega);obtain⟨j,⟨_,w⟩|⟨d,_⟩⟩:=Oi Y Z p.1 p.2 ne;{omega};{exact d}
lemma JCO{M:vK}{v:AF}(D:Bl M u v)(s:vK):vV (J0 M u s)=vV (J0 M v s):=by let E:Bu M u≃Bu M v:=D.BH.subtypeEquiv λ _=>jR;have V(X Y:Bu M u):GF X Y↔GF (E X) (E Y):=D.Db _ _;(have Z(X:Bu M u):AK (E X).1=AK X.1:=by ext e;rw[Ao,Ao];rfl);apply vY;apply(E.prodCongr E).subtypeEquiv;intro p;refine xY (AP.C6 E V p.1 p.2) ?_;change(_=s)↔((AK (E p.1).1\AK (E p.2).1).card=s);rw[Z,Z]
lemma TG(Z:A1 (2*n+1) u)(s:vK):∃v,AX (n+1) v/\vV (B7 n u s)=vV (J0 (2*(n+1)-1) v s):=by let v(i:vK):=if 0< i/\i<2*n+1 then u i else zH;(have Y:2*(n+1)-1=2*n+1:=by omega);refine⟨v,?_,?_⟩;{refine⟨by simp[v],by simp[v,Y],?_⟩;intro i V X;rw[Y]at X⊢;simp only[v,tI (zA V X),tI (by omega:0<2*n+1-i/\2*n+1-i<2*n+1)];exact Z i V X};{rw[Y];exact JCO (u:=u) (v:=v) (M:=2*n+1) ⟨λ i a b=>(tI ⟨a,b⟩).symm⟩ s}
lemma ZO(s:vK)(Z:0< s):vV (B7 0 u s)=0:=by letI:jT (B7 0 u s):=⟨λ p=>by have e:=p.2.2;rw[TY p.1.1.1 p.1.2.1,k4,w3]at e;omega⟩;exact v4
lemma Sa (Z:A1 (2*n+1) u)(X:0<k):
  vV (B7 n u (2*k))=CE.Ay k*(n+1)*(2*n-k).choose (n+1):=by
 cases n with
 |zero=>
  rw [ZO _ (by omega),qD (by omega:2*0-k<0+1),q7]
 |succ r=>
  obtain ⟨v,Y,V⟩:=TG Z (2*k)
  rw [V,Z9 (by omega) Y X,VA (n:=r) Y k _ (Rd r k X)]
  change (r+2)*(CE.Ay k*_)=_
  ring
lemma TO(U:0<n)(Z:A1 (2*n+1) u)(X:0<k):vV (B7 n u (2*k-1))=CE.BI k*(2*n-k).choose n:=by obtain⟨r,rfl⟩:∃r,n=r+1:=⟨n-1,by lia⟩;obtain⟨i,rfl⟩:∃i,k=i+1:=⟨k-1,by lia⟩;obtain⟨v,Y,V⟩:=TG Z (2*(i+1)-1);rw[V,JA5 (by lia) Y X];exact YE r i Y
end AP.Be
namespace AP
open AE AE.AN OMA.S_oeis_a344717 CE Ah
variable{n k:vK}{c:An n}
lemma Jq(Z:0<k):I1 k where
 Da N u:=(Vj N u k).trans (Be.Il N u Z)
 IW{n u}AD:=by unfold B;rw[Qv AD,Be.Sa AD Z,DV.B7,DV.BF,fJ]
 PP{n u}hn AD:=(Qv AD _).trans (Be.TO hn AD Z)
lemma XJ(Y:0<k)(X:0<n)(V:c.Nodup)(Z:c.length=n):vV (GU c (2*k))=Ay k*n*(2*n-k-1).choose n:=T_ Y (Jq Y) X V Z
lemma WZ(Y:0<n)(X:c.Nodup)(Z:c.length=n):Er c (2*n)=0/\Fx c (2*n)=0:=by have h:=(N8 X Z _).trans (XJ Y Y X Z);rw[qD (by omega:2*n-n-1<n),q7]at h;omega
lemma VB(X:0<n)(V:c.Nodup)(Z:c.length=n)(U:∀k,1<=k->k<n->Kp c k)(T:∀k,1<=k->k<=n->Ky c k):PB c:=by refine Ug X V Z (λ _ Y=>Jq Y) ?_ T;intro k Y S;rcases S.eq_or_lt with rfl|lt;{unfold Kp;rw[(WZ X V Z).2,qD (by omega:2*k-k-1<k)];simp};{exact U _ Y lt}
lemma VG(V:∀(n:vK),2<=n->∀c:An n,c.Nodup->c.length=n->∀k,1<=k->k<n->Kp c k)(U:∀(n:vK),2<=n->∀c:An n,c.Nodup->c.length=n->∀k,1<=k->k<=n->Ky c k):∀(n:vK),2<=n->∀c:jU (wL n),c.Nodup->c.length=n->(({p:W n×W n|LinearInterval c p.1 p.2}.ncard:vK):y7)=(3*(n:y7)-9/2-1/(n:y7)+6/((n:y7)+1))*(qC (2*n-2) (n-1):y7):=by apply WL;intro n X c Y Z;exact VB (by omega) Y Z (V n X c Y Z) (U n X c Y Z)
end AP
namespace AP.Ah
open AE AE.AN AP.HR F4
open scoped Classical
variable{N L n k t s:vK}{u:AF}
def Dh(x y:Perm N u):Prop:=∃s,Ax x s/\¬Ax y s
def DE(x y:Perm N u):=if Dh x y then B6 x y else 0
lemma Kz{p:Perm N u}(Z:¬Ax p s):0< s/\s<N:=by by_contra! h;apply Z;intro i Y;have:=p.AO i Y;by_cases X:0< s;{have:=h X;omega};{omega}
lemma WT{p q:Perm N u}(X:BL q):Dh p q↔¬BL p:=by constructor;{rintro⟨s,Z,Y⟩V;obtain⟨a,b⟩:=Kz Y;exact V s a b Z};{intro h;unfold BL at h;push Not at h;obtain⟨s,a,b,Z⟩:=h;exact⟨s,Z,X s a b⟩}
lemma LC(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t))(Y:s<=t):Ax (DU d a b) s↔Ax a s:=by constructor;{intro h i Z;simpa only[D7 _ _ _ Z]using h i (by omega)};{intro h i Z;rcases t4 i t with it|it;{rw[D7 _ _ _ it];exact h i it};{rw[Dn _ _ _ it];omega}}
lemma Ku(d:N=t+L)(a:Perm t u)(b:Perm L (A5 u t))(s:vK):Ax (DU d a b) (t+s)↔Ax b s:=by constructor;{intro h i Z;have e:=h (t+i) (by lia);rw[Dn _ _ _ (by lia),vT]at e;lia};{intro h i Z;rcases t4 i t with it|it;{rw[D7 _ _ _ it];have:=a.AO i it;lia};{rw[Dn _ _ _ it];have:=h (i-t) (by lia);lia}}
lemma Nh(d:N=t+L)(a b:Perm t u)(x y:Perm L (A5 u t)):Dh (DU d a x) (DU d b y)↔Dh a b\/Dh x y:=by constructor;{rintro⟨s,v,w⟩;rcases tU s t with h|h;{exact yO ⟨s,(LC _ _ _ h).mp v,(LC _ _ _ h).not.mp w⟩};{obtain⟨j,rfl⟩:∃j,s=t+j:=⟨s-t,by omega⟩;exact yP ⟨j,(Ku _ _ _ _).mp v,(Ku _ _ _ _).not.mp w⟩}};{rintro(⟨s,v,w⟩|⟨s,v,w⟩);{have h:=(Kz w).2.le;exact⟨s,(LC _ _ _ h).mpr v,(LC _ _ _ h).not.mpr w⟩};{exact⟨t+s,(Ku _ _ _ _).mpr v,(Ku _ _ _ _).not.mpr w⟩}}
lemma Rw(Z:A1 (2*n+1) u)(X:t<=n)(a:Perm t u)(V:s<=t):Ax (AZ Z X a) s↔Ax a (t-s):=by constructor;{intro h i Y;have e:=h (t-1-i) (by lia);rw[Hr _ _ _ (by lia),show t-1-(t-1-i)=i by lia]at e;have:=a.AO i Y;lia};{intro h i Y;rw[Hr _ _ _ Y];have e:=h (t-1-i) (by lia);have:=a.AO (t-1-i) (by lia);lia}
lemma YA(Z:A1 (2*n+1) u)(Y:t<=n)(x y:Perm t u)(a b:BQ (n-t) (A5 u t)):Dh (Bu Z Y x a) (Bu Z Y y b)↔Dh x y\/Dh a.1 b.1:=by rw[Bu,Bu,Nh,Nh];constructor;{rintro(h|h|⟨s,v,w⟩);{exact yO h};{exact yP h};{have h:=(Kz w).2.le;exact yO ⟨t-s,(Rw _ _ _ h).mp v,(Rw _ _ _ h).not.mp w⟩}};{exact Or.imp_right yO}
lemma Uk(u:AF)(Z:t<=N)(x y:{p:Perm N u//Ax p t}):Dh x.1 y.1↔Dh (Ca u Z x).1 (Ca u Z y).1\/Dh (Ca u Z x).2 (Ca u Z y).2:=by obtain⟨p,rfl⟩:=(Ca u Z).symm.surjective x;obtain⟨q,rfl⟩:=(Ca u Z).symm.surjective y;rw[wA,wA];exact Nh (by omega:N=t+(N-t)) p.1 q.1 p.2 q.2
lemma Uw(Z:A1 (2*n+1) u)(Y:t<=n)(x y:{p:BQ n u//Ax p.1 t}):Dh x.1.1 y.1.1↔Dh (CU Z Y x).1 (CU Z Y y).1\/Dh (CU Z Y x).2.1 (CU Z Y y).2.1:=by obtain⟨p,rfl⟩:=(CU Z Y).symm.surjective x;obtain⟨q,rfl⟩:=(CU Z Y).symm.surjective y;rw[wA,wA];exact YA Z Y p.1 q.1 p.2 q.2
lemma NI(p:Perm N u):¬Dh p p:=by rintro⟨s,v,w⟩;exact w v
lemma LP(p:Perm N u):DE p p=0:=by simp[DE,G8]
lemma Uj(u:AF)(Z:t<=N)(x y:{p:Perm N u//Ax p t})(Y:(Ca u Z x,Ca u Z y)∈Ac (DR Ar Ar)):DE x.1 y.1=DE (Ca u Z x).1 (Ca u Z y).1+DE (Ca u Z x).2 (Ca u Z y).2:=by unfold DE;rw[Uk u Z,P1 u Z];rcases(Jn Gh Gh (Ca u Z x).1 (Ca u Z y).1 (Ca u Z x).2 (Ca u Z y).2).mp Y with⟨_,e⟩|⟨_,e⟩<;>rw[e]<;>simp[G8,NI]
lemma Uv(Z:A1 (2*n+1) u)(Y:t<=n)(x y:{p:BQ n u//Ax p.1 t})(X:(CU Z Y x,CU Z Y y)∈Ac (DR Ar (λ p q=>Ar p.1 q.1))):DE x.1.1 y.1.1=2*DE (CU Z Y x).1 (CU Z Y y).1+DE (CU Z Y x).2.1 (CU Z Y y).2.1:=by unfold DE;rw[Uw Z Y,Pq Z Y];rcases(Jn Gh Oq (CU Z Y x).1 (CU Z Y y).1 (CU Z Y x).2 (CU Z Y y).2).mp X with⟨_,e⟩|⟨_,e⟩;{rw[e];simp[G8,NI]};{rw[e];simp[G8,NI]}
lemma RH{A D:Type}{r:Fc A}{d:Fc D}{f:GX A}{w:GX D}{P:A->Prop}{Q:D->Prop}(E:D≃A)(Z:∀x y,d x y↔r (E x) (E y))(Cu:∀y,Q y↔P (E y))(Y:∀x y,(E x,E y)∈Ac r->w x y=f (E x) (E y)):vV (Cb d w Q k)=vV (Cb r f P k):=by apply vY;refine(E.prodCongr E).subtypeEquiv (λ p=>?_);change(_/\_/\_)↔((E p.1,E p.2)∈Ac r/\P (E p.2)/\f (E p.1) (E p.2)=k);rw[C6 E Z p.1 p.2];exact x0 λ h=>xY (Cu p.2) (tL (x5 (·=k) (Y p.1 p.2 h)))
abbrev KW(N:vK)(u:AF)(P:Perm N u->Prop)(k:vK):=HR.Cb Ar DE P k
abbrev MY(n:vK)(u:AF)(P:BQ n u->Prop)(k:vK):=HR.Cb (λ p q:BQ n u=>Ar p.1 q.1) (λ p q=>DE p.1 q.1) P k
noncomputable section
def OC(N:vK)(u:AF)(k:vK):=vV (KW N u (λ _=>xO) k)
def FC(N:vK)(u:AF)(k:vK):=vV (KW N u BL k)
def SC(n:vK)(u:AF)(k:vK):=vV (MY n u (λ _=>xO) k)
def GC(n:vK)(u:AF)(k:vK):=vV (MY n u (λ p=>BL p.1) k)
def I0(N:vK)(u:AF)(k:vK):=vV (Cb (@Ar N u) (λ p q=>2*DE p q) BL k)
end
lemma Vr(N:vK)(u:AF)(k:vK):I0 N u (2*k)=FC N u k:=by apply vY;exact(wF _).subtypeEquiv λ p=>xY jR (xY jR (q6 (by decide:2≠0)))
lemma WM(N:vK)(u:AF)(Z:0<k):I0 N u (2*k-1)=0:=by unfold I0;have:jT (Cb (@Ar N u) (λ p q=>2*DE p q) BL (2*k-1)):=⟨λ x=>by have h:2*DE x.1.1 x.1.2=2*k-1:=x.2.2.2;omega⟩;exact v4
lemma Uu(Y:0<k)(u:AF)(Z:t+1<=N):vV (KW N u (λ p=>Cs p (t+1)) k)=FC (t+1) u k*x4 (N-(t+1))+x4 t*OC (N-(t+1)) (A5 u (t+1)) k:=by unfold KW;rw[L_ (λ p=>Ax p (t+1)) (λ h c=>h.JP c) (λ _ h=>h.1)];let a:=@Ar (t+1) u;let b:=@Ar (N-(t+1)) (A5 u (t+1));refine(RH (r:=DR a b) (P:=λ z=>BL z.1) (f:=H2 DE DE) (Ca u Z) (P0 u Z) (P2 u Z) (Uj u Z)).trans ?_;rw[LJ (r:=a) (s:=b) Gh Gh Y LP LP,Lr,Ji];rfl
lemma VO(X:0<k)(Z:A1 (2*n+1) u)(Y:t+1<=n):vV (MY n u (λ p=>Cs p.1 (t+1)) k)=I0 (t+1) u k*(2*(n-(t+1))).choose (n-(t+1))+x4 t*SC (n-(t+1)) (A5 u (t+1)) k:=by unfold MY;rw[L_ (λ p:BQ n u=>Ax p.1 (t+1)) (λ h c=>h.JP c) (λ _ h=>h.1)];let a:=@Ar (t+1) u;let b:=λ p q:BQ (n-(t+1)) (A5 u (t+1))=>Ar p.1 q.1;refine(RH (r:=DR a b) (P:=λ z=>BL z.1) (f:=H2 (λ p q=>2*DE p q) (λ p q=>DE p.1 q.1)) (CU Z Y) (Pp Z Y) (Pr Z Y) (Uv Z Y)).trans ?_;rw[LJ (r:=a) (s:=b) Gh Oq X (λ x=>by simp only[LP,mul_zero]) (λ x=>LP x.1),Lg (Hz Z Y),Ji];rfl
lemma Ud(Y:0<k)(N:vK)(u:AF):OC (N+1) u k=FC (N+1) u k+∑i∈k2 N,(FC (i+1) u k*x4 (N-i)+x4 i*OC (N-i) (A5 u (i+1)) k):=by(have Z(p:Perm (N+1) u)(h:¬BL p):∃t,0<t/\t<=N/\Ax p t:=by unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;exact⟨t,a,by omega,v⟩);have e:=L5 Ar DE k id (qZ N) Z;rw[<-wR (λ i=>FC (i+1) u k*x4 (N-i)+x4 i*OC (N-i) (A5 u (i+1)) k)];refine e.trans (x6 (·+·) rfl (k8 rfl λ i _=>?_));simpa only[vR,id_eq,KW]using Uu Y u (show i.1+1<=N+1 by have:=i.2;omega)
lemma PS(X:0<k)(V:0<n)(Y:A1 (2*n+1) u):SC n u k=GC n u k+∑i∈k2 n,(I0 (i+1) u k*(2*(n-1-i)).choose (n-1-i)+x4 i*SC (n-1-i) (A5 u (i+1)) k):=by(have Z(p:BQ n u)(h:¬BL p.1):∃t,0<t/\t<=n/\Ax p.1 t:=by unfold BL at h;push Not at h;obtain⟨t,a,b,v⟩:=h;rcases tU t n with l|l;{exact⟨t,a,l,v⟩};{exact⟨2*n-t,by lia,by lia,Nz p.2 v⟩});have e:=L5 (λ x y:BQ n u=>Ar x.1 y.1) (λ p q=>DE p.1 q.1) k xM (by lia:n<2*n) Z;rw[<-wR (λ i=>I0 (i+1) u k*(2*(n-1-i)).choose (n-1-i)+x4 i*SC (n-1-i) (A5 u (i+1)) k)];refine e.trans (x6 (·+·) rfl (k8 rfl λ i _=>?_));have w:=VO X Y (show i.1+1<=n from i.2);rw[show n-(i.1+1)=n-1-i.1 by lia]at w;exact w
end AP.Ah
namespace AP.Ah
open AE AE.AL AE.AN AP.HR
open CE E_
variable{N n k s:vK}{u:AF}{c:An n}
lemma Np{x y:Perm N u}(Z:0< s):DE x y=s↔B6 x y=s/\Dh x y:=by unfold DE;split<;>simp_all[Nat.ne_of_lt Z]
def Nc{D:Type}(d:Fc D)(Z:D->Perm N u)(P:D->Prop)(Y:0< s):Cb d (λ x y=>DE (Z x) (Z y)) P s≃{p:Cb d (λ x y=>B6 (Z x) (Z y)) P s//Dh (Z p.1.1) (Z p.1.2)}where
 toFun p:=⟨⟨p.1,p.2.1,p.2.2.1,((Np Y).mp p.2.2.2).1⟩,((Np Y).mp p.2.2.2).2⟩
 invFun p:=⟨p.1.1,p.1.2.1,p.1.2.2.1,(Np Y).mpr ⟨p.1.2.2.2,p.2⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
lemma UD(N:vK)(u:AF)(Z:0< s):OC N u s=vV {p:HS N u (λ _=>xO) s//Dh p.1.1 p.1.2}:=vY (Nc Ar id _ Z)
lemma UE(n:vK)(u:AF)(Z:0< s):SC n u s=vV {p:GW n u (λ _=>xO) s//Dh p.1.1.1 p.1.2.1}:=vY (Nc (λ p q=>Ar p.1 q.1) xM _ Z)
lemma QJ(Z:c.Nodup)(Y:c.length=n)(X:0< s):Fx c s=GC n (AW c) s:=by symm;apply vY;let E:=Fk (DZ c);let e:GW n (AW c) (λ z=>BL z.1) s≃GU c s:=(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=λ x y=>Ar x.1 y.1) (s:=Gs) (L0 (DZ c)) p.1 p.2) (xY (OK Z Y p.2) jR);refine(Nc (λ p q=>Ar p.1 q.1) xM _ X).trans ?_;exact e.subtypeEquiv λ p=>(WT p.2.2.1).trans (OK Z Y p.1.1).not
lemma Wr{U:vK->vK}(Z:A1 (2*n+1) u)(Y:1<=k)(X:0<n)(BF:∀(m:vK)(v:AF),A1 (2*m+1) v->SC m v (2*k-1)=U m):GC n u (2*k-1)=E7 U n:=by have e:=PS (k:=2*k-1) (by omega) X Z;rw[BF n u Z]at e;simp_rw[WM _ _ Y,zero_mul,f3]at e;(have w:(∑i∈k2 n,x4 i*SC (n-1-i) (A5 u (i+1)) (2*k-1))=∑i∈k2 n,x4 i*U (n-1-i):=by apply k8 rfl;intro i V;have a:=Hz Z (show i+1<=n from kV.mp V);rw[show n-(i+1)=n-1-i by omega]at a;rw[BF _ _ a]);rw[w]at e;rw[E7,e,vS]
lemma Y_(V:c.Nodup)(T:c.length=n)(Y:1<=k)(X:k<=n)(BF:∀(m:vK)(u:AF),A1 (2*m+1) u->SC m u (2*k-1)=(BI k+1-k)*(if k<=m then EO k (m-k)else 0)):Fx c (2*k-1)+(BI k+1-k)*qC (2*n-k-1) n=(BI k+1-k)*qC (2*n-k-1) (n-1):=by let U:=λ m=>(BI k+1-k)*(if k<=m then EO k (m-k)else 0);(have S(j)(Z:j<k):U j=0:=by simp[U,fO.mpr Z]);(have R(j)(Z:k<=j):U j=(BI k+1-k)*EO k (j-k):=by simp[U,Z]);rw[QJ V T (by omega:0<2*k-1),Wr (U:=U) (DZ c) Y (by omega) BF,P3 X S R,<-Nat.mul_add,X3 Y X]
end AP.Ah
namespace AP.Gv
open PowerSeries E_ DV Finset
noncomputable section
def J(k:vK):vK⟦X⟧:=C5^(k+1)*X^(k+1)
def JH(k m:vK):=if k+1<=m then EO (k+2) (m-(k+1))else 0
lemma UY(k:vK):yV 0 (J k)=0:=by simp[J,yX]
lemma So(k m:vK):yV m (J k*C5*C5)=JH k m:=by(have e:J k*C5*C5=C5^(k+3)*X^(k+1):=by unfold J;ring);rw[e,yX];rfl
lemma W1(k m:vK):JH k (m+1)=yV (m+1) (J k)+∑i∈k2 m,(yV (i+1) (J k)*x4 (m-i)+x4 i*JH k (m-i)):=by have a:=x5 (yV (m+1)) (M1 (J k*C5));rw[t8,Lj,So]at a;(have t:yV (m+1) (J k*C5)=yV (m+1) (J k)+∑i∈k2 m,yV (i+1) (J k)*x4 (m-i):=by rw[KF,jD,jC];simp[UY,C5,xS]);rw[t,jC]at a;(have w:JH k 0=0:=by simp[JH]);simp only[So,vS,yC,w,mul_zero,xW]at a;rw[k7,<-xR];exact a
lemma Xr(k m:vK)(Y:0< m):(k+3)*(2*m-k).choose (m+1)=(k+1)*(2*m-k-1).choose m+∑i∈k2 m,(2*yV (i+1) (J k)*(2*(m-1-i)).choose (m-1-i)+x4 i*((k+3)*(2*(m-1-i)-k).choose ((m-1-i)+1))):=by have AY:=x5 (yV m) (M1 (T k));change yV m (U k)=yV m (T k+C5*U k*X)at AY;rw[t8,JY,Lj]at AY;(have t:yV m (T k)=(2*m-k-1).choose m:=by rw[UO];split_ifs with h;{rfl};{exact(qD (by omega:2*m-k-1< m)).symm});(have Z:yV m (T k)=∑i∈k2 m,yV (i+1) (J k)*(2*(m-1-i)).choose (m-1-i):=by(have e:T k=J k*H:=by unfold T J V;ring);rw[e,KF,jD];simp only[UY,zero_mul,xW,H,Iq,CS];apply k8 rfl;intro i _;rw[show m-(i+1)=m-1-i by omega]);simp only[JY]at AY;rw[AY,<-t,k7,<-xR,fI];congr 1;{rw[Z,show k+3=(k+1)+2 by omega,xT];congr 1;rw[k1];apply k8 rfl;intro i _;rw[fJ]};{rw[k1];apply k8 rfl;intro i _;rw[fM]}
end
end AP.Gv
namespace AP.Ah
open AE AE.AN CE PowerSeries E_ Gv Finset
variable{n k:vK}{c:An n}
lemma VW(Y:0<k)(Z:∀(N:vK)(u:AF),OC N u k=Ay k*(if k+1<=N then EO (k+2) (N-(k+1))else 0))(N:vK)(u:AF):FC (N+1) u k=Ay k*yV (N+1) (J k):=by have o(m:vK)(v:AF):OC m v k=Ay k*JH k m:=Z m v;induction N using q8 with|h N X=>have e:=Ud Y N u;rw[o,W1,fI,k1]at e;apply vQ (m:=∑i∈k2 N,(FC (i+1) u k*x4 (N-i)+x4 i*OC (N-i) (A5 u (i+1)) k));rw[<-e];congr 1;apply k8 rfl;intro i V;rw[X i (kV.mp V),o];ring
lemma YJ(V:c.Nodup)(U:c.length=n)(T:1<=k)(Q:k<=n)(Y:∀(N:vK)(u:AF),OC N u k=Ay k*(if k+1<=N then EO (k+2) (N-(k+1))else 0))(BF:∀(m:vK)(u:AF),A1 (2*m+1) u->2*SC m u (2*k)=Ay k*(k+3)*(2*m-k).choose (m+1)):2*Fx c (2*k)=Ay k*(k+1)*(2*n-k-1).choose n:=by have Z:=DZ c;have e:=x5 (2*·) (PS (k:=2*k) (by omega) (by omega) Z);rw[BF _ _ Z,fJ,Xr k n (by omega),fI,k1,fI,k1]at e;(have S(i:vK)(R:i∈k2 n):2*(I0 (i+1) (AW c) (2*k)*(2*(n-1-i)).choose (n-1-i)+x4 i*SC (n-1-i) (A5 (AW c) (i+1)) (2*k))=Ay k*(2*yV (i+1) (J k)*(2*(n-1-i)).choose (n-1-i)+x4 i*((k+3)*(2*(n-1-i)-k).choose ((n-1-i)+1))):=by have h:=kV.mp R;have X:=Hz Z (show i+1<=n by omega);rw[show n-(i+1)=n-1-i by omega]at X;rw[Vr,VW T Y,fI,fM 2 (x4 i),BF _ _ X];ring);rw[k8 rfl S]at e;rw[QJ V U (by omega:0<2*k),fJ];exact vQ e.symm
end AP.Ah
namespace AP.Ah
open AE AE.AN CE E_
variable{n k s N:vK}{u:AF}{c:An n}
lemma JC5(N:vK)(u:AF)(Z:0< s):OC N u s<=O N u s:=by rw[UD N u Z];exact v3 xM xN
lemma U7(n:vK)(u:AF)(Z:0< s):SC n u s<=B n u s:=by rw[UE n u Z];exact v3 xM xN
lemma JB2(Z:0<k)(Y:N<=k)(u:AF):OC N u k=0:=by have h:=JC5 N u Z;rw[(Jq Z).Da,DV.BF,qD (by omega:2*N-k<N+1),mul_zero]at h;exact qJ h
lemma Xp(Y:0<k)(X:n<=k)(Z:A1 (2*n+1) u):SC n u (2*k)=0:=by have h:=U7 n u (by omega:0<2*k);rw[(Jq Y).IW Z,DV.B7,DV.BF,qD (by omega:2*n-k<n+1),mul_zero,mul_zero]at h;exact qJ h
lemma Y4(Y:0<k)(X:n<k)(Z:A1 (2*n+1) u):SC n u (2*k-1)=0:=by have h:=U7 n u (by lia:0<2*k-1);rcases qK n with rfl|pos;{rw[US (by lia:0<2*k-1)]at h;exact qJ h};{rw[(Jq Y).PP pos Z,qD (by lia:2*n-k<n),mul_zero]at h;exact qJ h}
lemma VU(X:c.Nodup)(V:c.length=n)(Z:1<=k)(U:k<=n)(Y:∀(N:vK)(u:AF),k<N->OC N u k=Ay k*(if k+1<=N then EO (k+2) (N-(k+1))else 0))(BF:∀(m:vK)(u:AF),k< m->A1 (2*m+1) u->2*SC m u (2*k)=Ay k*(k+3)*(2*m-k).choose (m+1)):2*Fx c (2*k)=Ay k*(k+1)*(2*n-k-1).choose n:=by apply YJ X V Z U;{intro N v;rcases t4 k N with lt|le;{exact Y N v lt};{rw[JB2 Z le,tH (by omega),mul_zero]}};{intro m v a;rcases t4 k m with lt|le;{exact BF m v lt a};{rw[Xp Z le a,qD (by omega:2*m-k< m+1),mul_zero,mul_zero]}}
lemma Vg(Y:c.Nodup)(X:c.length=n)(Z:1<=k)(V:k<=n)(BF:∀(m:vK)(u:AF),k<=m->A1 (2*m+1) u->SC m u (2*k-1)=(BI k+1-k)*(if k<=m then EO k (m-k)else 0)):Fx c (2*k-1)+(BI k+1-k)*qC (2*n-k-1) n=(BI k+1-k)*qC (2*n-k-1) (n-1):=by apply Y_ Y X Z V;intro m v a;rcases tU k m with le|lt;{exact BF m v le a};{rw[Y4 Z lt a,tH (fO.mpr lt),mul_zero]}
end AP.Ah
namespace AP.Gv
open PowerSeries Finset E_ DV
noncomputable section
def Q(k:vK):vK⟦X⟧:=C5^(k+1)*X^k
def q(k m:vK):=if k<=m then EO k (m-k)else 0
lemma JDF{k:vK}(Z:0<k):q k 0=0:=by simp[q,fO.mpr Z]
lemma JCN(k m:vK):yV m (Q k)=q k m:=by rw[Q,yX];rfl
lemma UL(k m:vK):yV m (Q k+D (Q k))=(m+1)*q k m:=by rw[t8,EY,JCN];ring
lemma Sb (k:vK):Q k+D (Q k)=(k+1) • (H*C5^k*X^k):=by
 have A5:y0 vK ((X:vK⟦X⟧)^k)*X=(k:vK⟦X⟧)*X^k:=by
  cases k with
  |zero=>simp
  |succ k=>rw [y1,derivative_X,vS];ring
 rw [Q,D,z5,fY,fY,xT,
  fJ _ (y0 vK ((X:vK⟦X⟧)^k)),A5,y1,vS,fQ]
 unfold H CK C5
 push_cast
 ring
end
end AP.Gv
namespace AP.Ah
open AE AE.AL AE.AN AE.AT F4 DC
variable{N t A B n:vK}{u:AF}
lemma DC.BJ.KM(g:BJ N t u A B){z}(Z:A2 (N+1) z):BO u (A,B) z=zS↔z<=t:=by obtain⟨a,b,m,c,d,L,R⟩:=g;unfold A2 at Z;simp only[BO];split_ifs<;>grind
def JA(N:vK)(u:AF):Perm N u where
 val i:=if i<N then N-1-i else i
 AO i h:=by rw[tI h];omega
 B0 i h:=tH (fP.mpr h)
 inj i j hi hj h:=by rw[tI hi,tI hj]at h;omega
 Cr a k b ak kb bm _:=by rw[tI bm,tI (show k<N by omega),tI (show a<N by omega)];exact⟨λ _=>by omega,λ _=>by omega⟩
lemma VI(p:Perm N u)(R:t<=N)(U:∀i j,i<t->t<=j->j<N->¬p.1 j<p.1 i):Ax p t:=by(let d:N=t+(N-t):=by lia);let X:=JA t u;let Y:=JA (N-t) (A5 u t);apply Ar.JP _ (JR d X Y);intro i j Q T Z;by_cases V:j<t;{rw[D7 d X Y V,D7 d X Y (by lia)];simp only[X,JA,tI V,tI (show i<t by lia)];lia};(have S:t<=i:=by by_contra! it;exact U i j it (by lia) T Z);rw[Dn d X Y S,Dn d X Y (by lia)];simp only[Y,JA,tI (show i-t<N-t by lia),tI (show j-t<N-t by lia)];lia
lemma Io(p:Perm N u)(g:BJ N t u A B):(A,B)∈AA p↔Ax p t:=by(have M:t<=N:=by have:=g.right;have:=g.AO;omega);constructor;{intro K;apply VI p M;intro i j it D J H;let X:=C1 N u p;(have U:A2 (N+1) (i+1):=by unfold A2;omega);(have T:A2 (N+1) (j+1):=by unfold A2;omega);(have le:Bq X (j+1)<Bq X (i+1):=by unfold X;rw[H_ p j J,H_ p i (by omega)];omega);have Z:CF X (j+1) (i+1):=((GG X T U).mp le).resolve_right (by omega);have mem:=(Ao X (A,B)).mp K;have S:=(HK.Hv X U T (by omega)).mp Z (A,B) mem;have Q:=(g.KM U).mpr it;have G:=zE.mpr (mt (g.KM T).mp (by omega));exact zK (Q.symm.trans (S G))};{intro De;rw[ML];obtain⟨a,b,m,c,d,L,R⟩:=g;(have Y(k:vK)(C:k<=N+1):Am (N+1) u p.CJ.AM t k↔Am (N+1) u id t k:=by by_cases e:k=0\/k=N+1;{rcases e with e|e<;>simp[Am,e]};(have V:p.1 (k-1)+1<=t↔k<=t:=by have:=De (k-1) (by omega);omega);simp only[Am,Perm.CJ,id_eq,V]);refine⟨⟨by dsimp;omega,m⟩,t,(Y A (by omega)).mpr ?_,(Y B m).mpr ?_,?_⟩;{unfold Am;simp only[id_eq];grind};{unfold Am;simp only[id_eq];grind};{intro z P O h;change A<z at P;change z<B at O;have F:=(Y z (by omega)).mp h;simp only[Am,id_eq]at F;by_cases E:z<=t;{have:=L z P E;grind};{have:=R z (by omega) O;grind}}}
lemma JDA(Z:A1 (2*n+1) u)(p:BQ n u)(g:BJ (2*n) t u A B):(A,B)∈(Fk Z p).1.AA↔Ax p.1 t:=(Ao _ _).symm.trans (Io p.1 g)
lemma QV(g:BJ N t u A B)(Z:0<t)(Y:t<N):¬BA (N+1) u (A,B):=by intro b;let P:=JA N u;have e:=(C1 N u P).BX _ b.1 (λ f h=>b.2 _ ((C1 N u P).AG f h));have De:=(Io P g).mp ((Ao _ _).mpr e);have h:=(De 0 (by lia)).mpr Z;simp only[P,JA,tI (show 0<N by lia)]at h;lia
end AP.Ah
namespace AP.Ah.DC
open AE AE.AL AE.AN AE.AT F4
open Finset
variable{N t A B n:vK}{u:AF}
lemma Hw(g:BJ N t u A B){C D}(h:BJ N t u C D):(A,B)=(C,D):=by obtain⟨a,b,m,c,d,L,R⟩:=g;obtain⟨Z,Y,U,T,S,X,V⟩:=h;apply y2;{dsimp;rcases t7 A C with lt|eq|gt;{have:=L C lt Z;grind};{exact eq};{have:=X A gt a;grind}};{dsimp;rcases t7 B D with lt|eq|gt;{have:=V B b lt;grind};{exact eq};{have:=R D Y gt;grind}}
end AP.Ah.DC
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC
variable{N m i t a b:vK}{V:vK->Prop}{u:AF}
def C4(N:vK)(u:AF)(a b:vK):=∃t,0<t/\t<N/\BJ N t u a b
def B4(C:AS (N+1) V (m+1))(u:AF)(i:vK):=∃a b,BJ m i (u∘C.AH) a b/\C4 N u (C.AH a) (C.AH b)
def D0(C:AS (N+1) V (m+1))(u:AF)(X Y:xA AQ):=∃e:AQ,e∈X/\e∉Y/\C4 N u (C.AH e.1) (C.AH e.2)
lemma O4(h:C4 N u a b){i j:vK}(Z:a< i)(V:i<j)(Y:j<b)(X:u i=zS):u j=zS:=by obtain⟨t,_,_,g⟩:=h;rcases tU i t with it|ti;{exact wK (zK (X.symm.trans (g.BK i Z it)))};{exact g.B_ j (by omega) Y}
lemma UA(h:C4 N u a b){r:vK}(V:a<r)(Z:r<b)(U:1<r)(BK:u r=zH):C4 N u a r:=by obtain⟨t,T,S,g⟩:=h;(have R:r<=t:=by by_contra! e;have:=g.B_ r e Z;grind);exact⟨r-1,by lia,by lia,by lia,by lia,by lia,g.EI,yP BK,λ i Y X=>g.BK i Y (by lia),λ i X Q=>by lia⟩
lemma YM{n:vK}(Z:A1 (2*n+1) u)(h:C4 (2*n) u a b)(U:a<=n)(T:2*n+1-a<=b):C4 (2*n) u a (2*n+1-a):=by(have Y(i:vK)(S:a< i)(R:i<=n):u i=zH:=by by_contra! Q;have V:=zG Q;have X:=O4 h S (show i<2*n+1-i by lia) (by lia) V;rw[Z i (by lia) (by lia),V]at X;contradiction);obtain⟨t,O,N,g⟩:=h;refine⟨n,by lia,by lia,U,by lia,by lia,g.EI,?_,Y,?_⟩;{by_cases P:a=0;{exact yO (by lia)};{exact yP (by rw[Z a (by lia) (by lia),g.EI.resolve_left P];rfl)}};{intro i R M;have f:=Z i (by lia) (by lia);rw[Y _ (by lia) (by lia)]at f;simpa using f.symm}
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AT AE.AN Ah Ah.DC
open E_ CE PowerSeries Gv
variable{N n k:vK}{u:AF}
def CR(X Y:AJ (N+1) u):Prop:=∃e:AQ,e∈X.AA/\e∉Y.AA/\C4 N u e.1 e.2
lemma R3(p q:Perm N u):Dh p q↔CR (C1 N u p) (C1 N u q):=by constructor;{rintro⟨t,Y,Z⟩;obtain⟨a,b⟩:=Kz Z;obtain⟨r,s,g⟩:=GO u b.le;exact⟨(r,s),(Ao _ _).mp ((Io p g).mpr Y),λ e=>Z ((Io q g).mp ((Ao _ _).mpr e)),t,a,b,g⟩};{rintro⟨⟨r,s⟩,Y,Z,t,_,_,g⟩;exact⟨t,(Io p g).mp ((Ao _ _).mpr Y),λ h=>Z ((Ao _ _).mp ((Io q g).mpr h))⟩}
lemma JCS(N:vK)(u:AF)(Z:0<k):OC N u k=vV {p:Be.Da N u k//CR p.1.1 p.1.2}:=by rw[UD N u Z];let E:=C1 N u;let e:HS N u (λ _=>xO) k≃Be.Da N u k:=(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=Ar) (s:=As) Jg p.1 p.2) (x1 trivial);exact vY (e.subtypeEquiv λ p=>R3 p.1.1 p.1.2)
lemma UP(Z:A1 (2*n+1) u)(Y:0<k):SC n u k=vV {p:Be.B7 n u k//CR p.1.1.1 p.1.2.1}:=by rw[UE n u Y];let E:=Fk Z;let e:GW n u (λ _=>xO) k≃Be.B7 n u k:=(E.prodCongr E).subtypeEquiv λ p=>xY (C6 E (r:=λ x y=>Ar x.1 y.1) (s:=Be.GF) (L0 Z) p.1 p.2) (x1 trivial);exact vY (e.subtypeEquiv λ p=>R3 p.1.1.1 p.1.2.1)
lemma VX(h:k<N):(N+2)*EO (k+2) (N-(k+1))=(k+3)*(2*N-k).choose (N+1):=by have Y:=x5 (yV (N+1)) (Sb (k+2));(have Z:DV.H*DV.C5^(k+2)*X^(k+2)=DV.U k*X:=by unfold DV.U DV.T DV.V;ring);rw[UL,q,tI (by omega),show N+1-(k+2)=N-(k+1)by omega,Z,map_nsmul,yY,DV.JY,fY]at Y;exact Y
lemma W2(Y:1<=k)(h:k<N)(Z:(N+2)*OC N u k=(k+3)*vV (Be.Da N u k)):OC N u k=Ay k*EO (k+2) (N-(k+1)):=by apply qI (by omega:0<N+2);rw[Z,Be.Il _ _ (by omega),fM (N+2),VX h];ring
lemma Xt(X:1<=k)(Y:A1 (2*n+1) u)(Z:(2*n+2)*SC n u (2*k)=(k+3)*vV (Be.B7 n u (2*k))):2*SC n u (2*k)=Ay k*(k+3)*(2*n-k).choose (n+1):=by apply qI (by omega:0<2*n+2);rw[fM (2*n+2),Z,Be.Sa Y (by omega)];ring
end AP.Ai
namespace AP
open AE AE.AN CE Ah Ai E_
open OMA.S_oeis_a344717
variable{k m:vK}{u:AF}
lemma Ai.Vw(Y:k<=m):(m+1)*EO k (m-k)=(k+1)*(2*m-k).choose m:=by have Z:=x5 (yV m) (Gv.Sb k);rw[Gv.UL,Gv.q,tI Y,map_nsmul,yX,tI Y,fY]at Z;change _=(k+1)*yV (m-k) (CK*yS^k)at Z;rw[Fh,CS,show 2*(m-k)+k=2*m-k by omega,qH (by omega:2*m-k=(m-k)+m)]at Z;exact Z
lemma Ai.Zt (U:1≤k)(X:k≤ m)(V:A1 (2*m+1) u)
  (Z:(2*m+2)*(BI k*SC m u (2*k-1))=
   (BI k+1 -k)*(2*k+2)*vV (Be.B7 m u (2*k-1))):
  SC m u (2*k-1)=(BI k+1 -k)*EO k (m-k):=by
 have Y:0 < BI k:=by
  rw [BI,Ay]
  split<;>omega
 rw [Be.TO (by omega) V (by omega)] at Z
 apply qI Y
 apply qI (by omega:0 < 2*m+2)
 rw [Z]
 calc
  _=2*(BI k+1 -k)*BI k*((k+1)*(2*m-k).choose m):=by ring
  _=_:=by rw [← Vw X];ring
end AP
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC Finset
open scoped Classical
variable{N t a b x:vK}{u:AF}
def Aa(P:C_ (N+1) u)(i:vK):wL (N+2):=if h:i<=N+1 then⟨P.AB i,qY (P.AO i h)⟩else 0
variable(P:C_ (N+1) u)
lemma M4{x y:vK}(Z:x<=N+1)(Y:y<=N+1):(Aa P x).1<(Aa P y).1↔Aq (N+1) u x<Aq (N+1) u y:=by simpa only[Aa,tA Z,tA Y]using P.GA x y Z Y
lemma IG{x y:vK}(Z:x<=N+1)(Y:y<=N+1)(X:Aa P x=Aa P y):x=y:=by(have h:P.AB x=P.AB y:=by simpa only[Aa,tA Z,tA Y]using x5 wS X);exact(P.left x Z).symm.trans ((x5 P.Bo h).trans (P.left y Y))
def Op:z8 (wL (N+2))where
 toFun z:=Aa P z.1
 invFun z:=⟨P.Bo z.1,qY (P.IR z.1 (qW z.2))⟩
 left_inv z:=by have Z:=qW z.2;apply wM;simp only[Aa,tA Z,P.left z.1 Z]
 right_inv z:=by have Z:=qW z.2;apply wM;simp only[Aa,tA (P.IR _ Z),P.right _ Z]
lemma JAS{a b x:wL (N+2)}:(x-a).1<(b-a).1↔(a.1<=x.1/\x.1<b.1)\/(b.1<a.1/\(a.1<=x.1\/x.1<b.1)):=by rw[wT,wT];(have h(x:wL (N+2)):(N+2-a.1+x.1)%(N+2)=if x.1<a.1 then N+2-a.1+x.1 else x.1-a.1:=by split;{rw[q2 (by omega)]};{rw[show N+2-a.1+x.1=x.1-a.1+(N+2)by omega,vP,q2 (by omega)]});simp only[h];split_ifs<;>omega
set_option maxHeartbeats 1500000 in
lemma Me(g:BJ N t u a b)(Y:x<=N+1):(Aa P x-Aa P a).1<(Aa P b-Aa P a).1↔x<=t:=by have T:=g.left;have S:=g.right;have X:=g.AO;(have Z:a<=N+1:=by omega);rw[JAS,<-fP,M4 P Y Z,M4 P Y X,M4 P X Z];have V:u a=zS\/a=0:=g.EI.symm;have U:u b=zH\/b=N+1:=g.Ew.symm;have m:=g.BK x;have r:=g.B_ x;by_cases e:x=a;{subst x;cases aa:u a<;>cases bb:u b<;>simp only[Aq,aa,bb,zI,tG,tJ]<;>omega};by_cases f:x=b;{subst x;cases aa:u a<;>cases bb:u b<;>simp only[Aq,aa,bb,zI,tG,tJ]<;>omega};cases aa:u a<;>cases bb:u b<;>cases xx:u x<;>simp only[Aq,aa,bb,xx,zI,tG,tJ,f2,tE,zT,imp_false]at V U m r⊢<;>omega
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC Finset
open scoped Classical
variable{N m i t a b:vK}{V:vK->Prop}{u:AF}
variable(P:C_ (N+1) u)
lemma MM(g:BJ N t u a b):(Aa P b-Aa P a).1=t+1:=by let f(z:vK):=(Aa P z-Aa P a).1;have lt:t<N+1:=g.right.trans_le g.AO;rw[<-kB (Aa P b-Aa P a).1,<-kB (t+1)];symm;apply w2 (λ z _=>f z);{intro z Z;have e:=kV.mp Z;exact kV.mpr ((Me P g (by lia:z<=N+1)).mpr (by lia))};{intro y Y z Z e;have h:=kV.mp Y;have k:=kV.mp Z;exact IG P (by lia:y<=N+1) (by lia:z<=N+1) (fZ.mp (show Aa P y-Aa P a=Aa P z-Aa P a from wM e))};{intro y Y;have r:=kV.mp Y;let w:wL (N+2):=⟨y,r.trans (Aa P b-Aa P a).2⟩;obtain⟨z,Z⟩:=(Op P).surjective (w+Aa P a);change Aa P z.1=_ at Z;(have e:f z.1=y:=by unfold f;rw[Z,add_sub_cancel_right]);have X:=(Me P g (qW z.2)).mp (show f z.1<_ by rwa[e]);exact⟨z.1,kV.mpr (by lia),e⟩}
def Bt(t:vK):wL (N+2):=Aa P (zV (GO (N:=N) u (q0 N t)))
lemma Ty(g:BJ N t u a b):Bt P t=Aa P a:=by(have h:t<=N:=by have:=g.right;have:=g.AO;omega);obtain⟨d,Z⟩:=zW (GO (N:=N) u (q0 N t));have r:=Hw Z (show BJ N (min N t) u a b by rwa[fH h]);exact x5 (Aa P) (y4 r).1
lemma Yc{y z:wL (N+2)}(Dc:0<(z-y).1)(e:y=Bt P ((z-y).1-1)):∃a b,BJ N ((z-y).1-1) u a b/\y=Aa P a/\z=Aa P b:=by have h:=(z-y).2;obtain⟨a,b,g⟩:=GO u (by omega:(z-y).1-1<=N);have Y:=e.trans (Ty P g);have Z:=MM P g;rw[q9 Dc,<-Y]at Z;exact⟨a,b,g,Y,fZ.mp (show z-y=Aa P b-y from wM Z.symm)⟩
variable(C:AS (N+1) V (m+1))
def EP:wX (wL (N+2)):=(k2 (m+2)).image (λ z=>Aa P (C.AH z))
lemma TV{x y:vK}(Y:x< m+2)(X:y< m+2)(h:Aa P (C.AH x)=Aa P (C.AH y)):x=y:=by have Z:=IG P (C.AG x (by lia)).1 (C.AG y (by lia)).1 h;exact(C.leftInv x (by lia)).symm.trans ((x5 C.C0 Z).trans (C.leftInv y (by lia)))
lemma NW:(EP P C).card=m+2:=by rw[EP,w5,kB];exact λ _ Z _ Y e=>TV P C (kV.mp Z) (kV.mp Y) e
lemma JAJ(g:BJ N t u a b):((EP P C).filter (λ y=>(y-Aa P a).1<(Aa P b-Aa P a).1)).card=((k2 (m+2)).filter (λ j=>C.AH j<=t)).card:=by symm;apply w2 (λ j _=>Aa P (C.AH j));{intro j Y;obtain⟨r,e⟩:=kP.mp Y;have:=kV.mp r;exact kP.mpr ⟨kQ.mpr ⟨j,r,rfl⟩,(Me P g (C.AG j (by omega)).1).mpr e⟩};{intro x X y Z;exact TV P C (kV.mp (kP.mp X).1) (kV.mp (kP.mp Z).1)};{intro y Z;obtain⟨h,z⟩:=kP.mp Z;obtain⟨j,r,rfl⟩:=kQ.mp h;have:=kV.mp r;exact⟨j,kP.mpr ⟨r,(Me P g (C.AG j (by omega)).1).mp z⟩,rfl⟩}
lemma Yv (V:i≤ m):((k2 (m+2)).filter (λ j=>C.AH j≤t)).card=i+1↔C.AH i≤t∧t < C.AH (i+1):=by let S:=(k2 (m+2)).filter (λ j=>C.AH j≤t);constructor;{intro Y;constructor;{by_contra! ne;(have Z:S ⊆ k2 i:=by intro j X;obtain ⟨r,e⟩:=kP.mp X;have:=kV.mp r;exact kV.mpr ((C.Ip (by omega:j≤ m+1) (by omega:i≤ m+1)).mp (by omega)));have h:=w7 Z;rw [kB] at h;change S.card=i+1 at Y;omega};{by_contra! ne;(have Z:k2 (i+2) ⊆ S:=by intro j X;have:=kV.mp X;refine kP.mpr ⟨kV.mpr (by omega),?_⟩;rcases tC (by omega:j≤ i+1) with rfl|lt;{exact ne};{exact (C.BG _ _ lt (by omega)).le.trans ne});have h:=w7 Z;rw [kB] at h;change S.card=i+1 at Y;omega}};{rintro ⟨x,y⟩;(have Y:S=k2 (i+1):=by ext j;simp only [S,kP,kV];constructor;{rintro ⟨r,e⟩;exact (C.Ip (by omega:j≤ m+1) (by omega:i+1≤ m+1)).mp (by omega)};{intro r;refine ⟨by omega,?_⟩;rcases tC (by omega:j≤ i) with rfl|lt;{exact x};{exact (C.BG _ _ lt (by omega)).le.trans x}});exact x5 Finset.card Y|>.trans (kB _)}
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC Finset
open scoped Classical
variable{N m i t a b:vK}{V:vK->Prop}{u:AF}
variable(C:AS (N+1) V (m+1))
lemma Om{a b}(Z:a<=b)(Y:b<=m+1):C.AH a<=C.AH b:=by rcases Z.eq_or_lt with rfl|lt;{exact tW};{exact(C.BG a b lt Y).le}
lemma SX {a}(Z:a≤ m+1):a≤C.AH a:=by
 induction a with
 |zero=>exact yK _
 |succ a Y=>exact Nat.succ_le_of_lt (t0 (Y (by omega)) (C.BG _ _ (by omega) Z))
lemma Y3(S:i<=m)(Y:a<=m+1)(Z:b<=m+1)(g:BJ N t u (C.AH a) (C.AH b))(h:C.AH i<=t/\t<C.AH (i+1)):BJ m i (u∘C.AH) a b:=by(have l:a<=i:=by by_contra! ne;have:=Om C (by lia:i+1<=a) Y;have:=g.left;lia);have r:i<b:=(C.Ip (by lia) Z).mp (h.1.trans_lt g.right);refine⟨l,r,Z,?_,?_,?_,?_⟩;{rcases g.EI with z|col;{have:=SX C Y;exact .inl (by lia)};{exact .inr col}};{rcases g.Ew with z|col;{left;by_contra ne;have:=C.BG b (m+1) (by lia) tW;have:=(C.AG (m+1) tW).1;lia};{exact .inr col}};{intro j X V;exact g.BK _ (C.BG _ _ X (by lia)) ((Om C V (by lia)).trans h.1)};{intro j U T;exact g.B_ _ (h.2.trans_le (Om C U (by lia))) (C.BG _ _ T Z)}
lemma V5(S:i<=m)(g:BJ N t u (C.AH a) (C.AH b))(Z:BJ m i (u∘C.AH) a b):C.AH i<=t/\t<C.AH (i+1):=by have U:=g.left;have T:=g.right;have l:=Z.left;have r:=Z.right;have z:=Z.AO;constructor;{by_contra! X;(have Y:a< i:=by by_contra! e;have V:a=i:=tR l e;rw[V]at U;lia);exact zK ((g.B_ _ X (C.BG _ _ r z)).symm.trans (Z.BK i Y tW))};{by_contra! X;(have next:i+1<b:=by by_contra! e;have V:b=i+1:=tR e r;rw[V]at T;lia);exact zK ((g.BK _ (C.BG a (i+1) (by lia) (by lia)) X).symm.trans (Z.B_ (i+1) (by lia) next))}
lemma X6(Z:0< i)(Y:i< m)(h:C.AH i<=t/\t<C.AH (i+1)):0<t/\t<N:=by have l:=SX C (by lia:i<=m+1);have r:=C.BG (i+1) (m+1) (by lia) tW;have:=(C.AG _ tW).1;lia
lemma Qo(P:C_ (N+1) u)(Z:i<=m)(g:BJ N t u a b):((EP P C).filter (λ y=>(y-Aa P a).1<(Aa P b-Aa P a).1)).card=i+1↔C.AH i<=t/\t<C.AH (i+1):=by rw[JAJ P C g,Yv C Z]
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC Finset MF
open scoped Classical
variable{N m i t a b:vK}{V:vK->Prop}{u:AF}
variable(P:C_ (N+1) u)(C:AS (N+1) V (m+1))
lemma Nx(T:0< i)(Y:i< m)(y:wL (N+2)):Fv (EP P C) (Bt P) i y↔∃a b,BJ m i (u∘C.AH) a b/\C4 N u (C.AH a) (C.AH b)/\y=Aa P (C.AH a):=by constructor;{rintro⟨S,z,R,Dc,Bs,e⟩;obtain⟨a,Q,rfl⟩:=kQ.mp S;obtain⟨b,O,rfl⟩:=kQ.mp R;have X:a<=m+1:=qW (kV.mp Q);have V:b<=m+1:=qW (kV.mp O);obtain⟨A,B,g,M,L⟩:=Yc P Dc e;have K:=IG P (C.AG _ X).1 (g.left.trans (g.right.le.trans g.AO)) M;have J:=IG P (C.AG _ V).1 g.AO L;subst A B;have h:=(Qo C P Y.le g).mp Bs;obtain⟨lt,gt⟩:=X6 C T Y h;exact⟨a,b,Y3 C Y.le X V g h,⟨_,lt,gt,g⟩,rfl⟩};{rintro⟨a,b,Z,⟨t,_,_,g⟩,rfl⟩;have U:=MM P g;have H:=Z.left;have G:=Z.AO;refine⟨kQ.mpr ⟨a,kV.mpr (by lia),rfl⟩,Aa P (C.AH b),kQ.mpr ⟨b,kV.mpr (by lia),rfl⟩,by lia,(Qo C P Y.le g).mpr (V5 C Y.le g Z),?_⟩;rw[U,vS,Ty P g]}
lemma Oz(Z:0< i)(Y:i< m):BS (EP P C) (Bt P) i↔B4 C u i:=by change(∃y,Fv (EP P C) (Bt P) i y)↔_;simp only[Nx P C Z Y];unfold B4;exact⟨λ⟨_,a,b,f,h,_⟩=>⟨a,b,f,h⟩,λ⟨a,b,f,h⟩=>⟨_,a,b,f,h,rfl⟩⟩
lemma W_(Z:0< i)(Y:i< m)(y z:wL (N+2))(X:Fv (EP P C) (Bt P) i y)(V:Fv (EP P C) (Bt P) i z):y=z:=by obtain⟨a,b,f,_,rfl⟩:=(Nx P C Z Y y).mp X;obtain⟨c,d,g,_,rfl⟩:=(Nx P C Z Y z).mp V;rw[(y4 (Hw f g)).1]
lemma Vb{F:Type*}[jE F]{W:F->vK->Prop}(Z:∀f,AS (N+1) (W f) (m+1))(Y:wL (N+2)->z8 F)(X:∀d f,EP P (Z (Y d f))=C3 (EP P (Z f)) d)(V:0< i)(U:i< m):(N+2)*(∑f,if B4 (Z f) u i then 1 else 0)=(m+2)*jG F:=by have h:=JCC (λ f=>EP P (Z f)) (Bt P) i (m+2) (by omega) (λ f=>NW P (Z f)) Y X (λ f=>W_ P (Z f) V U);simp only[Oz P _ V U]at h;rw[<-sum_filter];simpa using h
end AP.Ai
namespace AP.Ai
open AE AE.AT AE.AN AE.AL Finset
open scoped Classical
structure Af(N l:vK)(u:AF)where
 BR:wX AQ
 Ee:∃T U:AJ (N+1) u,AK T∩AK U=BR
 CB:BR.card+l=2*N+1
namespace Af
variable{N l:vK}{u:AF}(D:Af N l u)
lemma ext{D E:Af N l u}(Z:D.BR=E.BR):D=E:=by cases D;cases E;simp_all
instance:wU (Af N l u):=by let:=EJ (N+1) u;let f(a:AJ (N+1) u×AJ (N+1) u):=AK a.1∩AK a.2;exact wW (λ D:Af N l u=>(⟨D.BR,by obtain⟨T,U,h⟩:=D.Ee;exact⟨(T,U),h⟩⟩:Set.range f)) λ _ _ h=>ext (x5 xM h)
def A4:CV (↥D.BR) (N+1) u where
 BC:=xM
 AG i:=by obtain⟨T,U,h⟩:=D.Ee;exact T.AG _ ((Ao _ _).mp (kT.mp (h.symm▸i.2:i.1∈AK T∩AK U)).1)
 Aj i j:=by obtain⟨T,U,h⟩:=D.Ee;have x(a:↥D.BR):a.1∈T.AA:=(Ao _ _).mp (kT.mp (h.symm▸a.2:a.1∈AK T∩AK U)).1;exact T.Aj _ (x i) _ (x j)
abbrev Bw:=↥D.BR->zC
def EC(s:D.Bw):=CT (N+1) u D.A4.BC s
def BY(s:D.Bw):=(AS.Dr (N+1) (D.EC s)).card
end Af
end AP.Ai
namespace AP.Ai.Af
open AE AE.AN
def Ef{N l:vK}{u:AF}(D:Af N l u):Prop:=∀e∈D.BR,A0 (N+1) e∈D.BR
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AT AE.AL AE.AN Ci CH Finset
open scoped Classical
variable{N l:vK}{u:AF}
def IX(T U:AJ (N+1) u)(h:(AK T\AK U).card=l):Af N l u where
 BR:=AK T∩AK U
 Ee:=⟨T,U,rfl⟩
 CB:=by rw[<-h,xS,kC,Kq]
variable(D:Af N l u)
lemma CG(s:D.Bw)(h:D.BY s<4)(A B:D.A4.CY s):A=B:=by by_contra ne;obtain⟨m,r⟩:=AS.K9 ne;have Y:D.BY s=m+1:=r;let C:=AS.FY r;have Z:=(v0.mp (My (u∘C.AH) (by omega:m<=2))).1;exact ne ((C.BH u).injective (Z.elim _ _))
def left(T U:AJ (N+1) u)(e:AK T∩AK U=D.BR):D.A4.At:=⟨T,λ i=>(Ao _ _).mp (kT.mp (e.symm▸i.2:i.1∈AK T∩AK U)).1⟩
def right(T U:AJ (N+1) u)(e:AK T∩AK U=D.BR):D.A4.At:=⟨U,λ i=>(Ao _ _).mp (kT.mp (e.symm▸i.2:i.1∈AK T∩AK U)).2⟩
lemma Of:∃X Y:D.A4.At,AK X.1∩AK Y.1=D.BR:=by obtain⟨T,U,e⟩:=D.Ee;exact⟨D.left T U e,D.right T U e,e⟩
variable(X Y:D.A4.At)
lemma Jh:AK X.1∩AK Y.1=D.BR↔(AK X.1\AK Y.1).card=l:=by have Z:D.BR⊆AK X.1∩AK Y.1:=λ e h=>kT.mpr ⟨(Ao _ _).mpr (X.2 ⟨e,h⟩),(Ao _ _).mpr (Y.2 ⟨e,h⟩)⟩;have q:=kC (AK X.1) (AK Y.1);rw[Kq]at q;have r:=D.CB;constructor;{intro h;rw[h]at q;omega};{intro h;exact(kI Z (by omega)).symm}
lemma Bb(h:AK X.1∩AK Y.1=D.BR)(s:D.Bw){m}(C:AS (N+1) (D.EC s) m):B3 (C.A3 (D.A4.A3 X s)) (C.A3 (D.A4.A3 Y s)):=by rintro e⟨V,T,_⟩⟨_,S,_⟩;let i:↥D.BR:=⟨AS.Bm C.AH e,h▸kT.mpr ⟨(Ao _ _).mpr T,(Ao _ _).mpr S⟩⟩;refine⟨V,?_⟩;intro d U Av;have DR:=C.Ix U;have Z:=Ok (d:=D.A4.BC i) (s i) (e:=AS.Bm C.AH d) ⟨DR.2.1 i,DR.2.2 i⟩;exact Z ((C.Ik u V U).mpr Av)
lemma OG(h:AK X.1∩AK Y.1=D.BR)(s:D.Bw):4<=D.BY s↔D.A4.A3 X s≠D.A4.A3 Y s:=by refine⟨λ Z U=>?_,λ ne=>zU λ T=>ne (D.CG s (t3 T) _ _)⟩;let C:=AS.FY (M:=N+1) (V:=D.EC s) (m:=D.BY s-1) (show D.BY s=_ by omega);have q:=D.Bb X Y h s C;rw[U]at q;exact Cx.NA (by omega:3<=D.BY s-1) _ q
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT AE.AL.AU
open scoped Classical
variable{n l:vK}{u:AF}
def symmetry(D:Af (2*n) l u)(Z:D.Ef):AU D.A4 where
 F1 i:=⟨A0 (2*n+1) i.1,Z _ i.2⟩
 IT i:=xL (CP (D.A4.AG i))
 Hs _:=rfl
variable(D:Af (2*n) l u)(Y:D.Ef)(Z:AX (n+1) u)
abbrev SF:=AU.DG (h:=n+1) D.A4
def D5:xA (D.SF×D.SF):={z|AK z.1.1.1∩AK z.2.1.1=D.BR/\(B5 z.1,B5 z.2)∈AE.Ac AU.C9}
def AZ(s:D.Bw):D.Bw:=(D.symmetry Y).B9 Z s
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AT AE.AL AE.AN Ci CH Finset
open scoped Classical
variable{N l:vK}{u:AF}(D:Af N l u)(X Y:D.A4.At)
abbrev D1(s:D.Bw):=(D.A4.A3 X s).AA\(D.A4.A3 Y s).AA
lemma KT{s:D.Bw}{e:AQ}(h:e∈D.D1 X Y s):e∈X.1.AA\Y.1.AA:=⟨h.1.1,λ Z=>h.2 ⟨Z,h.1.2⟩⟩
lemma OP{e:AQ}(h:e∈X.1.AA\Y.1.AA):∃s,e∈D.D1 X Y s:=by obtain⟨s,V⟩:∃s,e∈(D.A4.A3 X s).AA:=(x5 (λ Z:D.A4.At=>e∈Z.1.AA) (D.A4.BH.symm_apply_apply X)).mpr h.1;exact⟨s,V,λ v=>h.2 v.1⟩
lemma ZI{s t:D.Bw}{e:AQ}(h:e∈D.D1 X Y s)(g:e∈D.D1 X Y t):s=t:=by funext i;have Z:=h.1.2 i;have V:=g.1.2 i;have v:=X.1.AG _ h.1.1;have ne:e≠D.A4.BC i:=λ U=>(D.KT X Y h).2 (U.symm▸Y.2 i);cases a:s i<;>cases b:t i;{rfl};{rw[a]at Z;rw[b]at V;exact wK (ne (Nb (D.A4.AG i) v V Z))};{rw[a]at Z;rw[b]at V;exact wK (ne (Nb (D.A4.AG i) v Z V))};{rfl}
lemma IH:(AK X.1\AK Y.1).card=∑s:D.Bw,vV ↥(D.D1 X Y s):=by let f(a:Σ s,↥(D.D1 X Y s)):↥(X.1.AA\Y.1.AA):=⟨a.2.1,D.KT X Y a.2.2⟩;(have Z:jJ f:=by constructor;{rintro⟨s,⟨x,h⟩⟩⟨t,⟨y,g⟩⟩V;obtain rfl:x=y:=x5 xM V;obtain rfl:=D.ZI X Y h g;rfl};{intro z;obtain⟨s,h⟩:=D.OP X Y z.2;exact⟨⟨s,⟨z.1,h⟩⟩,rfl⟩});(have U(s:D.Bw):wU ↥(D.D1 X Y s):=by exact wW (λ e:↥(D.D1 X Y s)=>(⟨e.1,(Ao X.1 _).mpr e.2.1.1⟩:↥(AK X.1))) λ _ _ h=>xL (x5 (λ e:↥(AK X.1)=>e.1) h));rw[<-Hm,<-vY (wC f Z),v6]
lemma OQ(s:D.Bw)(Z:D.BY s<4):vV ↥(D.D1 X Y s)=0:=by unfold D1;rw[D.CG s Z (D.A4.A3 X s) (D.A4.A3 Y s)];simp
lemma S9(h:AK X.1∩AK Y.1=D.BR)(s:D.Bw):vV ↥(D.D1 X Y s)=D.BY s-3:=by by_cases Z:4<=D.BY s;{let C:=AS.FY (M:=N+1) (V:=D.EC s) (m:=D.BY s-1) (show D.BY s=_ by lia);refine(Lv C (D.A4.A3 X s) (D.A4.A3 Y s)).trans ?_;rw[(Ij (by lia:2<=D.BY s-1) _ _).mpr (D.Bb X Y h s C)];lia};{rw[OQ _ _ _ s (by lia)];lia}
lemma Cl:l=∑s:D.Bw,(D.BY s-3):=by obtain⟨A,B,h⟩:=D.Of;refine((D.Jh A B).mp h).symm.trans ((D.IH A B).trans ?_);exact k8 rfl λ s _=>D.S9 A B h s
lemma RN(s:D.Bw){m:vK}(C:AS (N+1) (D.EC s) (m+1)):(∃e∈D.D1 X Y s,C4 N u e.1 e.2)↔D0 C u (C.A3 (D.A4.A3 X s)).AA (C.A3 (D.A4.A3 Y s)).AA:=by constructor;{rintro⟨e,h,b⟩;let f:=Ka C (D.A4.A3 X s) (D.A4.A3 Y s);obtain⟨z,Z⟩:=f.symm.surjective ⟨e,h⟩;obtain rfl:AS.Bm C.AH z.1=e:=x5 xM Z;exact⟨z.1,z.2.1,z.2.2,b⟩};{rintro⟨e,x,y,b⟩;exact⟨AS.Bm C.AH e,⟨x.2,λ h=>y ⟨x.1,h⟩⟩,b⟩}
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AT AE.AL AE.AN AU Finset
open scoped Classical
variable{n l N:vK}{u:AF}
lemma TR{I A:Type}[jE I]{Z:I->Type}(B:∀i,xA (Z i))[∀i,wU (Z i)](f:∀i,↥(B i)->A)(Y:∀i j x y,f i x=f j y->i=j)(inj:∀i,jK (f i))(Dv:∀x,∃i y,f i y=x):vV A=∑i,(B i).ncard:=by let g(z:Σ i,↥(B i)):=f z.1 z.2;(have b:jJ g:=by constructor;{rintro⟨i,x⟩⟨j,y⟩h;obtain rfl:=Y i j x y h;obtain rfl:=inj i h;rfl};{intro x;obtain⟨i,y,h⟩:=Dv x;exact⟨⟨i,y⟩,h⟩});rw[<-vY (wC g b),v6];exact k8 rfl λ i _=>vX _
lemma JBH{D:Af (2*n) l u}{z:D.SF×D.SF}(h:z∈D.D5):D.Ef:=by intro e Z;have r:=kT.mp (h.1.symm▸Z:e∈AK z.1.1.1∩AK z.2.1.1);rw[<-h.1];exact kT.mpr ⟨(Ao _ _).mpr (z.1.2 _ _ ((Ao _ _).mp r.1)),(Ao _ _).mpr (z.2.2 _ _ ((Ao _ _).mp r.2))⟩
section
variable(F:Af (2*n) l u->Prop)(Z:∀D:Af (2*n) l u,D.Ef->∀z∈D.D5,F D)
include Z
lemma RX(P:AJ (2*n+1) u->AJ (2*n+1) u->Prop):letI:=jH ↥(xI F);vV {p:Be.B7 n u l//P p.1.1.1 p.1.2.1}=∑D:↥(xI F),{z|z∈D.1.D5/\P z.1.1.1 z.2.1.1}.ncard:=by let:=jH ↥(xI F);let:=EJ (2*(n+1)-1) u;let B(D:↥(xI F)):={z|z∈D.1.D5/\P z.1.1.1 z.2.1.1};let A:={p:Be.B7 n u l//P p.1.1.1 p.1.2.1};let f(D:↥(xI F))(z:↥(B D)):A:=⟨⟨(B5 z.1.1,B5 z.1.2),z.2.1.2,(D.1.Jh z.1.1.1 z.1.2.1).mp z.2.1.1⟩,z.2.2⟩;(have U:∀i:↥(xI F),wU (i.1.SF×i.1.SF):=by intro i;exact wW (λ a:i.1.SF×i.1.SF=>(a.1.1.1,a.2.1.1)) λ _ _ h=>y2 (xL (xL (x5 y3 h))) (xL (xL (x5 y6 h))));refine@TR _ _ _ _ B U f ?_ ?_ ?_;{intro i j x y V;apply xL;apply Af.ext;let g(a:A):=AK a.1.1.1.1∩AK a.1.1.2.1;exact x.2.1.1.symm.trans ((x5 g V).trans y.2.1.1)};{intro i x y V;apply xL;exact y2 (xL (xL (x5 (λ a:A=>a.1.1.1.1) V))) (xL (xL (x5 (λ a:A=>a.1.1.2.1) V)))};{rintro⟨⟨⟨X,Y⟩,T,h⟩,p⟩;let D:=IX X.1 Y.1 h;let z:D.SF×D.SF:=(⟨D.left X.1 Y.1 rfl,X.2⟩,⟨D.right X.1 Y.1 rfl,Y.2⟩);have S:z∈D.D5:=⟨rfl,T⟩;exact⟨⟨D,Z D (JBH S) z S⟩,⟨z,S,p⟩,rfl⟩}
lemma TP:letI:=jH ↥(xI F);vV (Be.B7 n u l)=∑D:↥(xI F),D.1.D5.ncard:=by let:=jH ↥(xI F);let E:{p:Be.B7 n u l//xO}≃Be.B7 n u l:=⟨xM,λ x=>⟨x,trivial⟩,λ _=>rfl,λ _=>rfl⟩;refine(vY E).symm.trans ?_;simpa using RX F Z (λ _ _=>xO)
lemma Qu:letI:=jH ↥(xI F);vV {p:Be.B7 n u l//CR p.1.1.1 p.1.2.1}=∑D:↥(xI F),{z|z∈D.1.D5/\CR z.1.1.1 z.2.1.1}.ncard:=RX F Z CR
end
end AP.Ai.Af
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Finset MF
open scoped Classical
variable{N m x:vK}{u:AF}{e f:AQ}
variable(P:C_ (N+1) u)(d:wL (N+2))
noncomputable section
def DI(x:vK):=((Op P).symm (Aa P x+d)).1
lemma FZ(x:vK):DI P d x<=N+1:=qW (wO _)
lemma JN(x:vK):Aa P (DI P d x)=Aa P x+d:=(Op P).apply_symm_apply _
lemma IC(Z:x<=N+1):DI P (-d) (DI P d x)=x:=by apply IG P (FZ _ _ _) Z;rw[JN,JN,add_neg_cancel_right]
lemma Ot(Z:x<=N+1):DI P d (DI P (-d) x)=x:=by simpa using IC P (-d) Z
lemma Tg(Z:x<=N+1):P.AB (DI P d x)=DN.A5 (N+2) d.1 (P.AB x):=by have h:=x5 wS (JN P d x);simp only[Fin.val_add,Aa,tA (FZ P d x),tA Z]at h;rw[h,DN.A5];have:=P.AO x Z;split;{exact q2 (by lia)};{rw[Nat.mod_eq_sub_mod (by lia),q2 (by lia)]}
def DJ:=Ag (DI P d)
lemma Lp(v:AR (N+1) e):AR (N+1) (DJ P d e):=I2 _ (DI P (-d)) v (λ y _=>FZ P d y) (λ _=>IC P d)
lemma KL(v:AR (N+1) e):DJ P (-d) (DJ P d e)=e:=HB _ _ v (λ _=>IC P d)
lemma JBG(v:AR (N+1) e):DJ P d (DJ P (-d) e)=e:=HB _ _ v (λ _=>Ot P d)
lemma MU(Z:AR (N+1) e)(Y:AR (N+1) f)(X:DJ P d e=DJ P d f):e=f:=(KL P d Z).symm.trans ((x5 _ X).trans (KL P d Y))
lemma Tf(v:AR (N+1) e):Ag P.AB (DJ P d e)=Ag (DN.A5 (N+2) d.1) (Ag P.AB e):=by change Ag _ (Ak _ _)=Ag _ (Ak _ _);rw[GK,GK,Tg P d (v.1.le.trans v.2),Tg P d v.2]
lemma Z_ (Z:AR (N+1) e)(Y:AR (N+1) f):A8 (N+1) u (DJ P d e) (DJ P d f)↔A8 (N+1) u e f:=by rw [← P.Av (Lp P d Z) (Lp P d Y),← P.Av Z Y,Tf P d Z,Tf P d Y];have r:=P.rv Z;have s:=P.rv Y;exact DN.O9 d.2.le (r.1.trans_le r.2|>.trans (qZ _)) (qY r.2) (s.1.trans_le s.2|>.trans (qZ _)) (qY s.2)
def M5(X:AJ (N+1) u):AJ (N+1) u:=X.M8 (DJ P d) (λ h=>Lp P d h) (λ h=>⟨_,Lp P (-d) h,JBG P d h⟩) (λ v w=>Z_ P d v w)
lemma T7(X:AJ (N+1) u):M5 P (-d) (M5 P d X)=X:=by apply AJ.CW;rintro _⟨_,⟨e,Z,rfl⟩,rfl⟩;rwa[KL P d (X.AG _ Z)]
def KZ:z8 (AJ (N+1) u)where
 toFun:=M5 P d
 invFun:=M5 P (-d)
 left_inv:=T7 P d
 right_inv X:=by simpa using T7 P (-d) X
lemma JB9(X:AJ (N+1) u)(v:AR (N+1) e):DJ P d e∈(KZ P d X).AA↔e∈X.AA:=by constructor;{rintro⟨f,Z,Y⟩;rwa[<-MU P d (X.AG _ Z) v Y]};{exact λ h=>⟨e,h,rfl⟩}
lemma ZR(X Y:AJ (N+1) u):(KZ P d X).AA∩(KZ P d Y).AA=DJ P d ''(X.AA∩Y.AA):=by ext e;constructor;{rintro⟨⟨f,Z,rfl⟩,V⟩;exact⟨f,⟨Z,(JB9 P d Y (X.AG _ Z)).mp V⟩,rfl⟩};{rintro⟨f,⟨Z,V⟩,rfl⟩;exact⟨⟨f,Z,rfl⟩,⟨f,V,rfl⟩⟩}
lemma XE{V W:vK->Prop}(C:AS (N+1) V (m+1))(D:AS (N+1) W (m+1))(Z:∀x,x<=N+1->V x->W (DI P d x)):EP P D=C3 (EP P C) d:=by symm;apply kI;{intro y Y;obtain⟨_,X,rfl⟩:=kQ.mp Y;obtain⟨x,U,rfl⟩:=kQ.mp X;have h:=C.AG _ (qW (kV.mp U));have k:=FZ P d (C.AH x);have w:=Z _ h.1 h.2;exact kQ.mpr ⟨D.C0 _,kV.mpr (qY (D.AO _ k w)),by rw[D.F7 _ k w,JN]⟩};{rw[NW,C3,w6 _ (λ _ _ h=>xU h),NW]}
end
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN AE.AT AE.AT.FH Ah.DC
open scoped Classical
variable{N m a b:vK}{V:vK->Prop}{u:AF}{C:AS (N+1) V (m+1)}
lemma Xx(h:C4 N u a b){r:vK}(Z:a<r)(Y:r<b)(X:r<N)(V:u r=zS):C4 N u r b:=by obtain⟨t,S,R,g⟩:=h;(have Q:t<r:=by by_contra! e;have:=g.BK r Z e;grind);exact⟨r,by lia,X,tW,Y,g.AO,yP V,g.Ew,λ i U P=>by lia,λ i U T=>g.B_ i (by lia) T⟩
variable{X Y:A9 (m+1) (u∘C.AH) zH}
lemma TB(Z:EX ((u∘C.AH) 1) 1 0 X Y)(g:BJ m 1 (u∘C.AH) a b):Bi X.1 a:=by by_cases e:a=0;{subst a;have BK:=g.BK 1 (by omega) tW;simp only[EX,BK,zI,tG]at Z;exact Z.1};{have V:=g.EI.resolve_left e;(have:a=1:=by have:=g.left;omega);subst a;simp only[EX,V,tJ]at Z;exact Z.1}
lemma SW(U:2<=m)(Z:EX ((u∘C.AH) m) (m+1) m X Y)(g:BJ m (m-1) (u∘C.AH) a b):Bi X.1 b:=by have T:=g.right;by_cases e:b=m+1;{subst b;have V:=g.B_ m (by lia) (by lia);simp only[EX,V,tJ]at Z;exact Z.1};{have BK:=g.Ew.resolve_left e;(have:b=m:=by have:=g.AO;lia);subst b;simp only[EX,BK,zI,tG]at Z;exact Z.1}
lemma QZ{i:vK}(U:0< i)(T:i< m)(Bb:B3 X.1 Y.1)(Z:∀a b,BJ m i (u∘C.AH) a b->Bi X.1 a\/Bi X.1 b)(h:B4 C u i):D0 C u X.1.AA Y.1.AA:=by obtain⟨a,b,g,V⟩:=h;have val:AR (m+1) (a,b):=⟨t0 g.left g.right,g.AO⟩;(have mem:(a,b)∈X.1.AA:=by rcases Z a b g with l|r;{exact JC l val (.inl rfl)};{exact JC r val (.inr rfl)});exact⟨(a,b),mem,λ h=>Ah.QV g U T (Bb _ mem h),V⟩
lemma UH(M:2<=m)(Bb:B3 X.1 Y.1)(V:EX ((u∘C.AH) 1) 1 0 X Y):D0 C u X.1.AA Y.1.AA↔B4 C u 1:=by refine⟨?_,QZ (by omega) (by omega) Bb (λ _ _ g=> .inl (TB V g))⟩;rintro⟨⟨x,y⟩,mem,U,Z⟩;obtain⟨a,b,g⟩:=GO (u∘C.AH) (show 1<=m by omega);have val:x<y/\y<=m+1:=X.1.AG _ mem;have S:¬BA (m+1) (u∘C.AH) (x,y):=λ R=>U (Y.1.BX _ R.1 λ f h=>R.2 f (Y.1.AG f h));(have Q:1<y:=by by_contra! Q;(have:x=0:=by omega);(have:y=1:=by omega);subst x y;exact S (Cx.Lk (by omega) _));have O:x=a\/y=a:=TB V g _ mem S;(have L:x=a:=by have:=g.left;omega);subst x;change C4 N u (C.AH a) (C.AH y)at Z;refine⟨a,b,g,?_⟩;rcases t7 y b with P|rfl|T;{have B_:u (C.AH y)=zS:=g.B_ y Q P;have h:=C.BG y b P g.AO;have K:=(C.AG b g.AO).1;obtain⟨_,_,_,q⟩:=Z;have:=q.Ew;grind};{exact Z};{have q:=C.BG 1 b g.right g.AO;have J:=C.BG 0 1 (by omega) (by omega);exact UA Z (C.BG a b (t0 g.left g.right) g.AO) (C.BG b y T val.2) (by omega) (g.Ew.resolve_left (by omega))}
lemma JBZ(T:2<=m)(Bb:B3 X.1 Y.1)(V:EX ((u∘C.AH) m) (m+1) m X Y):D0 C u X.1.AA Y.1.AA↔B4 C u (m-1):=by refine⟨?_,QZ (by omega) (by omega) Bb (λ _ _ g=> .inr (SW T V g))⟩;rintro⟨⟨x,y⟩,mem,U,Z⟩;obtain⟨a,b,g⟩:=GO (u∘C.AH) (yA m 1);have val:x<y/\y<=m+1:=X.1.AG _ mem;have S:¬BA (m+1) (u∘C.AH) (x,y):=λ R=>U (Y.1.BX _ R.1 λ f h=>R.2 f (Y.1.AG f h));(have Q:x< m:=by by_contra! Q;(have:x=m:=by omega);(have:y=m+1:=by omega);subst x y;exact S (Hg.Tp (M:=m+1) (by omega) _));have P:x=b\/y=b:=SW T V g _ mem S;(have L:y=b:=by have:=g.right;omega);subst y;change C4 N u (C.AH x) (C.AH b)at Z;refine⟨a,b,g,?_⟩;rcases t7 x a with O|rfl|ax;{have q:=C.BG a m (by have:=g.left;omega) (by omega);have K:=C.BG m (m+1) (by omega) tW;have h:=(C.AG (m+1) tW).1;exact Xx Z (C.BG x a O (by have:=g.left;omega)) (C.BG a b (t0 g.left g.right) g.AO) (by omega) (g.EI.resolve_left (by omega))};{exact Z};{have BK:u (C.AH x)=zH:=g.BK x ax (by omega);have h:=C.BG a x ax (by omega);obtain⟨_,_,_,q⟩:=Z;have:=q.EI;grind}
lemma JAE {Z:Type} {l r:Z} (ne:l≠r) (P:Z→Prop):
    {z:Z | z∈({l,r}:xA Z)∧P z}.ncard=
      (if P l then 1 else 0) + (if P r then 1 else 0):=by
  by_cases a:P l <;> by_cases b:P r
  · have e:{z:Z | z∈({l,r}:xA Z)∧P z}={l,r}:=by ext z; simp; grind
    rw [e]; simp [xH ne,a,b]
  · have e:{z:Z | z∈({l,r}:xA Z)∧P z}={l}:=by ext z; simp; grind
    rw [e]; simp [a,b]
  · have e:{z:Z | z∈({l,r}:xA Z)∧P z}={r}:=by ext z; simp; grind
    rw [e]; simp [a,b]
  · have e:{z:Z | z∈({l,r}:xA Z)∧P z}=∅:=by ext z; simp; grind
    rw [e]; simp [a,b]
lemma Il{k:vK}(hk:1<=k)(C:AS (N+1) V (k+2))(u:AF):2*{z|z∈BZ (k+2) (u∘C.AH) zH/\D0 C u z.1.1.AA z.2.1.AA}.ncard=CE.Ay k*((if B4 C u 1 then 1 else 0)+(if B4 C u k then 1 else 0)):=by obtain⟨A,B,T,S,Z,l⟩:=CI.ME (M:=k+2) (by omega) (u∘C.AH) zH;rcases hk.eq_or_lt with O|hk;{subst k;(have e:BZ (1+2) (u∘C.AH) zH={(A,B)}:=by have h:(BZ (1+2) (u∘C.AH) zH).ncard=1:=FH.Jc (r:=1) (by decide) _;obtain⟨z,R⟩:=Set.ncard_eq_one.mp h;have m:(A,B)∈BZ (1+2) (u∘C.AH) zH:=⟨T,S,Z⟩;rw[R,xF]at m;rwa[m]);have q:=UH (C:=C) (u:=u) (by omega) Z l;rw[e];simp only[xF,Set.ofPred_and,Set.ofPred_eq_eq_singleton];by_cases a:B4 C u 1<;>simp[q,a,CE.Ay]};obtain⟨D,E,ne,L,Q,r⟩:=CI.ME (M:=k+2) (by omega) (u∘C.AH) zS;(have e:BZ (k+2) (u∘C.AH) zH={(A,B),(D,E)}:=by ext⟨X,Y⟩;simp only[BZ,Set.mem_ofPred_eq,xD,xF];constructor;{rintro⟨P,U,Bb⟩;rcases RS P U Bb with BK|B_;{exact yO (MD BK l)};{exact yP (MD B_ r)}};{grind only});rw[CE.Ay,tH (by omega),e,JAE (Qk (by omega) l r)];dsimp;rw[UH (C:=C) (u:=u) (by omega) Z l,JBZ (C:=C) (u:=u) (by omega) Q r];rfl
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN AE.AT AE.AT.FH Ah.DC
open scoped Classical
variable{N m a b i:vK}{V W:vK->Prop}{u v:AF}{C:AS (N+1) V (m+1)}{D:AS (N+1) W (m+1)}
lemma KU(Z:∀j,0<j->j< m+1->v (m+1-j)=!(u j))(g:BJ m i u a b):BJ m (m-i) v (m+1-b) (m+1-a):=by obtain⟨T,S,R,X,V,BK,B_⟩:=g;refine⟨by omega,by omega,by omega,?_,?_,?_,?_⟩;{rcases V with h|h;{exact .inl (by omega)};{by_cases U:b=m+1;{exact .inl (by omega)};{exact .inr (by rw[Z b (by omega) (by omega),h];rfl)}}};{rcases X with h|h;{exact .inl (by omega)};{by_cases U:a=0;{exact .inl (by omega)};{exact .inr (by rw[Z a (by omega) (by omega),h];rfl)}}};{intro j Q P;have Y:=Z (m+1-j) (by omega) (by omega);rw[show m+1-(m+1-j)=j by omega,B_ _ (by omega) (by omega)]at Y;exact Y};{intro j O N;have Y:=Z (m+1-j) (by omega) (by omega);rw[show m+1-(m+1-j)=j by omega,BK _ (by omega) (by omega)]at Y;exact Y}
lemma Ow(Z:A1 (N+1) u)(Y:C4 N u a b):C4 N u (N+1-b) (N+1-a):=by obtain⟨t,X,V,g⟩:=Y;exact⟨N-t,by omega,by omega,KU Z g⟩
lemma RZ(Z:A1 (N+1) u)(Y:∀j,j<=m+1->D.AH (m+1-j)=N+1-C.AH j)(X:B4 C u i):B4 D u (m-i):=by obtain⟨a,b,g,V⟩:=X;have O:=g.left;have M:=g.right;have Q:=g.AO;refine⟨m+1-b,m+1-a,KU ?_ g,?_⟩;{intro j P U;have T:=C.BG 0 j P U.le;have S:=C.BG j (m+1) U tW;have R:=(C.AG (m+1) tW).1;simp only[jM,Y j U.le];exact Z _ (by lia) (by lia)};{rw[Y b Q,Y a (by lia)];exact Ow Z V}
lemma Ox(Z:A1 (N+1) u)(Y:∀j,j<=m+1->D.AH (m+1-j)=N+1-C.AH j)(V:i<=m):B4 C u i↔B4 D u (m-i):=by refine⟨RZ Z Y,λ h=>?_⟩;(have Au:∀j,j<=m+1->C.AH (m+1-j)=N+1-D.AH j:=by intro j U;have X:=Y (m+1-j) (by lia);rw[show m+1-(m+1-j)=j by lia]at X;have:=(C.AG (m+1-j) (by lia)).1;lia);have X:=RZ Z Au h;rwa[show m-(m-i)=i by lia]at X
lemma Vv (f:vK→vK)(V:∀j,j≤ m→f j≤ m)
  (X:∀i j,i < j→j≤ m→f i < f j)(j)(U:j≤ m):f j=j:=by
 have T:∀i,i≤ m→ i≤f i:=by
  intro i Z
  induction i with
  |zero=>lia
  |succ i Y=>
   have:=Y (by lia)
   have:=X i (i+1) (by lia) Z
   lia
 have Z:∀i,i≤ m→f (m-i)≤ m-i:=by
  intro i Z
  induction i with
  |zero=>exact V m tW
  |succ i Y=>
   have:=Y (by lia)
   have:=X (m-(i+1)) (m-i) (by lia) (by lia)
   lia
 have:=Z (m-j) (by lia)
 rw [show m-(m-j)=j by lia] at this
 exact tR this (T _ U)
lemma ZV(C:AS (N+1) V (m+1))(D:AS (N+1) W (m+1))(Z:∀j,j<=N+1->V j->W (N+1-j)):∀j,j<=m+1->D.AH (m+1-j)=N+1-C.AH j:=by let f:=λ i=>D.C0 (N+1-C.AH (m+1-i));have Y(i):=C.AG (m+1-i) (by omega);have U(i)(_:i<=m+1):f i<=m+1:=D.AO _ (by omega) (Z _ (Y i).1 (Y i).2);have X(i):D.AH (f i)=N+1-C.AH (m+1-i):=D.F7 _ (by omega) (Z _ (Y i).1 (Y i).2);(have T:∀i j,i<j->j<=m+1->f i<f j:=by intro i j S R;(have strict:D.AH (f i)<D.AH (f j):=by rw[X,X];have:=C.BG (m+1-j) (m+1-i) (by omega) (by omega);have:=(Y i).1;omega);rcases t7 (f i) (f j)with h|h|h;{exact h};{rw[h]at strict;omega};{have:=D.BG _ _ h (U i (by omega));omega});intro j Q;have:=X (m+1-j);rwa[Vv f U T _ (by omega),show m+1-(m+1-j)=j by omega]at this
lemma Xh{k:vK}(X:1<=k)(C:AS (N+1) V (k+2))(D:AS (N+1) W (k+2))(Z:A1 (N+1) u)(Y:∀j,j<=N+1->V j->W (N+1-j)):2*{z|z∈BZ (k+2) (u∘C.AH) zH/\D0 C u z.1.1.AA z.2.1.AA}.ncard=CE.Ay k*((if B4 C u 1 then 1 else 0)+(if B4 D u 1 then 1 else 0)):=by have e:=Ox Z (ZV C D Y) (show k<=k+1 by omega);rw[show k+1-k=1 by omega]at e;rw[Il X,e]
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN Ah.DC
variable{N i x a b:vK}{u:AF}{e:AQ}
variable(P:C_ (N+1) u)(d:wL (N+2))
lemma TD(Z:A1 (N+1) u)(g:BJ N i u a b):Aa P (N+1-a)-Aa P a=Aa P (N+1-b)-Aa P b:=by have Y:=MM P (KU Z g);have h:=MM P g;(have ne:Aa P b-Aa P a≠0:=by intro z;rw[z,Fin.val_zero]at h;omega);(have j:Aa P (N+1-a)-Aa P (N+1-b)=-(Aa P b-Aa P a):=by apply wM;rw[Fin.val_neg,tH ne,h,Y];have:=g.right;have:=g.AO;omega);rw[neg_sub]at j;rw[<-sub_eq_zero,sub_sub_sub_comm,j,sub_self]
lemma Ra(Z:A1 (N+1) u)(V:x<=N+1):Aa P (N+1-x)-Aa P x=Aa P (N+1)-Aa P 0:=by induction x using q8 with|h x Y=>by_cases z:x=0;{simp[z]};obtain⟨a,b,g⟩:=GO u (by omega:x-1<=N);have l:=g.left;have r:=g.right;have h:=(TD P Z g).symm.trans (Y a (by omega) (by omega));rcases tC (by omega:x<=b)with rfl|lt;{exact h};{have X:BJ N x u x b:=⟨tW,lt,g.AO,.inr (g.B_ x (by omega) lt),g.Ew,λ _ _ _=>by omega,λ y U=>g.B_ y (by omega)⟩;exact(TD P Z X).trans h}
lemma Rj(Z:A1 (N+1) u)(Y:x<=N+1):DI P d (N+1-x)=N+1-DI P d x:=by apply IG P (FZ _ _ _) (yA _ _);have h:=(Ra P Z (FZ P d x)).trans (Ra P Z Y).symm;rw[JN]at h⊢;exact fZ.mp (show Aa P (N+1-x)+d-(Aa P x+d)=Aa P (N+1-DI P d x)-(Aa P x+d)by rw[xV,h])
lemma Si(Y:A1 (N+1) u)(Z:AR (N+1) e):DJ P d (A0 (N+1) e)=A0 (N+1) (DJ P d e):=by simp only[DJ,A0,Ag,Rj P d Y Z.2,Rj P d Y (Z.1.le.trans Z.2)];apply y2<;>dsimp<;>omega
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN AE.AT
variable{N a b x:vK}{u:AF}{e:AQ}
variable(P:C_ (N+1) u)(d:wL (N+2))
lemma To(x a:wL (N+2)):(x-a).1=if x.1<a.1 then N+2-a.1+x.1 else x.1-a.1:=by rw[wT];split;{rw[q2 (by omega)]};{rw[show N+2-a.1+x.1=x.1-a.1+(N+2)by omega,vP,q2 (by omega)]}
lemma JCT(a b x:wL (N+2)):(x-a).1<=(b-a).1↔if a.1<=b.1 then a.1<=x.1/\x.1<=b.1 else x.1<=b.1\/a.1<=x.1:=by rw[To,To];split_ifs<;>omega
lemma UG(Y:a<=N+1)(X:b<=N+1)(ne:a≠b)(i:zC)(Z:x<=N+1):A_ (N+1) u (a,b) i x↔if i=decide ((Aa P a).1<(Aa P b).1)then(Aa P x-Aa P a).1<=(Aa P b-Aa P a).1 else(Aa P x-Aa P b).1<=(Aa P a-Aa P b).1:=by have V:(Aa P a).1≠(Aa P b).1:=λ h=>ne (IG P Y X (wM h));have le{r t:vK}(U:r<=N+1)(T:t<=N+1):Aq (N+1) u r<=Aq (N+1) u t↔(Aa P r).1<=(Aa P t).1:=le_iff_le_iff_lt_iff_lt.mpr (M4 P T U).symm;by_cases h:(Aa P a).1<(Aa P b).1<;>cases i<;>simp only[A_,zI,tG,tJ,min_le_iff,le_max_iff,tS,max_le_iff,le Y Z,le Z Y,le X Z,le Z X,JCT,h,decide_true,decide_false,zT]<;>split_ifs<;>omega
lemma ZQ(M:vK)(u:AF)(i:zC)(x a b:vK):A_ M u (Ak a b) i x↔A_ M u (a,b) i x:=by rcases tX a b with h|h;{simp only[Ak,fG h,fE h]};{simp only[Ak,fH h,fD h,A_,fF (Aq M u b),fC (Aq M u b)]}
lemma JAI(i j:zC):∃p:z8 zC,∀k,(p k=j↔k=i):=by by_cases h:i=j;{subst j;exact⟨wF _,λ _=>jR⟩};{refine⟨⟨zL,zL,zP,zP⟩,?_⟩;intro k;cases i<;>cases j<;>cases k<;>simp_all}
lemma Te(v:AR (N+1) e):∃p:z8 zC,∀i x,x<=N+1->(A_ (N+1) u e i x↔A_ (N+1) u (DJ P d e) (p i) (DI P d x)):=by obtain⟨a,b⟩:=e;obtain⟨Z,Y⟩:=v;change a<b at Z;change b<=N+1 at Y;have V:=Z.le.trans Y;(have X:DI P d a≠DI P d b:=by intro U;exact Z.ne ((IC P d V).symm.trans ((x5 _ U).trans (IC P d Y))));obtain⟨p,T⟩:=JAI (decide ((Aa P a).1<(Aa P b).1)) (decide ((Aa P (DI P d a)).1<(Aa P (DI P d b)).1));refine⟨p,?_⟩;intro i x S;change _↔A_ _ _ (Ak (DI P d a) (DI P d b)) _ _;rw[ZQ,UG P V Y Z.ne i S,UG P (FZ P d a) (FZ P d b) X (p i) (FZ P d x)];simp only[T];simp only[JN,xV]
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Finset
open scoped Classical
variable{N l x:vK}{u:AF}{e:AQ}
variable(P:C_ (N+1) u)(d:wL (N+2))(D:Af N l u)
noncomputable section
lemma Af.Fl(Z:e∈D.BR):AR (N+1) e:=D.A4.AG ⟨e,Z⟩
def MA:Af N l u where
 BR:=D.BR.image (DJ P d)
 Ee:=by obtain⟨X,Y,h⟩:=D.Ee;refine⟨KZ P d X,KZ P d Y,?_⟩;rw[<-h];ext f;simp only[kT,Ao,kQ];exact Set.ext_iff.mp (ZR P d X Y) f
 CB:=by rw[w5];{exact D.CB};{exact λ _ h _ k=>MU P d (D.Fl h) (D.Fl k)}
lemma RP:MA P (-d) (MA P d D)=D:=by apply Af.ext;ext e;change e∈(D.BR.image (DJ P d)).image (DJ P (-d))↔_;simp only[kQ];constructor;{rintro⟨_,⟨f,h,rfl⟩,rfl⟩;rwa[KL P d (D.Fl h)]};{intro h;exact⟨_,⟨e,h,rfl⟩,KL P d (D.Fl h)⟩}
def EQ:z8 (Af N l u)where
 toFun:=MA P d
 invFun:=MA P (-d)
 left_inv:=RP P d
 right_inv X:=by simpa using RP P (-d) X
lemma JDD:(EQ P d D).BR=D.BR.image (DJ P d):=rfl
lemma Sh(v:AR (N+1) e):DJ P d e∈(EQ P d D).BR↔e∈D.BR:=by constructor;{intro h;obtain⟨f,Z,Y⟩:=kQ.mp h;rwa[<-MU P d (D.Fl Z) v Y]};{exact λ h=>kR _ h}
def II:↥D.BR≃↥(EQ P d D).BR:=wC (λ f=>⟨DJ P d f.1,kR _ f.2⟩) (by constructor;{intro f g h;exact xL (MU P d (D.Fl f.2) (D.Fl g.2) (x5 xM h))};{rintro⟨g,Z⟩;obtain⟨f,Y,rfl⟩:=kQ.mp Z;exact⟨⟨f,Y⟩,rfl⟩})
def Os(f:↥D.BR):z8 zC:=zV (Te P d (D.Fl f.2))
def JG:D.Bw≃(EQ P d D).Bw where
 toFun s f:=Os P d D ((II P d D).symm f) (s ((II P d D).symm f))
 invFun t e:=(Os P d D e).symm (t (II P d D e))
 left_inv s:=by funext e;simp
 right_inv t:=by funext f;simp
lemma WK(s:D.Bw)(e:↥D.BR):JG P d D s (II P d D e)=Os P d D e (s e):=by simp[JG]
lemma Oc(s:D.Bw)(Z:x<=N+1):D.EC s x↔(EQ P d D).EC (JG P d D s) (DI P d x):=by(have AY(e:↥D.BR):A_ (N+1) u (D.A4.BC e) (s e) x↔A_ (N+1) u ((EQ P d D).A4.BC (II P d D e)) (JG P d D s (II P d D e)) (DI P d x):=by rw[WK];exact zW (Te P d (D.Fl e.2)) (s e) x Z);constructor;{intro h f;obtain⟨e,rfl⟩:=(II P d D).surjective f;exact(AY e).mp (h e)};{exact λ h e=>(AY e).mpr (h _)}
lemma ZS(s:D.Bw):(EQ P d D).BY (JG P d D s)=D.BY s:=by unfold Af.BY;symm;apply w2 (λ x _=>DI P d x);{intro x h;obtain⟨Y,v⟩:=AS.Cv.mp h;exact AS.Cv.mpr ⟨FZ _ _ _,(Oc P d D s Y).mp v⟩};{intro x Y y Z e;exact(IC P d (AS.Cv.mp Y).1).symm.trans ((x5 _ e).trans (IC P d (AS.Cv.mp Z).1))};{intro y h;obtain⟨Z,v⟩:=AS.Cv.mp h;refine⟨DI P (-d) y,AS.Cv.mpr ⟨FZ _ _ _,?_⟩,Ot P d Z⟩;apply(Oc P d D s (FZ P (-d) y)).mpr;rwa[Ot P d Z]}
lemma Sj(Y:A1 (N+1) u):(EQ P d D).Ef↔D.Ef:=by constructor;{intro h e Z;have v:=D.Fl Z;apply(Sh P d D (Em v)).mp;rw[Si P d Y v];exact h _ ((Sh P d D v).mpr Z)};{intro h f X;obtain⟨e,Z,rfl⟩:=kQ.mp X;rw[<-Si P d Y (D.Fl Z)];exact kR _ (h _ Z)}
end
end AP.Ai
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT Finset MF
open scoped Classical
variable{N l:vK}{u:AF}
noncomputable section
abbrev BN(D:Af N l u):={s:D.Bw//4<=D.BY s}
def FM(D:Af N l u)(s:D.Bw){m:vK}(h:D.BY s=m+2):AS (N+1) (D.EC s) (m+1):=AS.FY h
def TA(P:C_ (N+1) u)(d:wL (N+2))(D:Af N l u):D.BN≃(EQ P d D).BN:=(JG P d D).subtypeEquiv λ s=>by rw[ZS]
lemma Nr(P:C_ (N+1) u)(d:wL (N+2))(D:Af N l u):jG (EQ P d D).BN=jG D.BN:=(Fintype.card_congr (TA P d D)).symm
lemma PN {m i:vK}(F:Af N l u→Prop)(X:∀d D,F (EQ (E4 (N+1) u) d D)↔F D)(CB:∀D:↥(xI F),∀s:D.1.BN,D.1.BY s.1=m+2)(U:0 < i)(S:i < m):letI:=jH ↥(xI F);(N+2)*(∑D:↥(xI F),∑s:D.1.BN,if B4 (FM D.1 s.1 (CB D s)) u i then 1 else 0)=(m+2)*(∑D:↥(xI F),jG D.1.BN):=by let _:=jH ↥(xI F);let P:=E4 (N+1) u;let Z:=Σ D:↥(xI F),D.1.BN;let Y (z:Z):=FM z.1.1 z.2.1 (CB z.1 z.2);let T (d:wL (N+2)):z8 ↥(xI F):=(EQ P d).subtypeEquiv λ D=>(X d D).symm;let R (d:wL (N+2)):z8 Z:=Equiv.sigmaCongr (T d) (λ D=>TA P d D.1);have V (d:wL (N+2))(z:Z):EP P (Y (R d z))=C3 (EP P (Y z)) d:=XE P d (Y z) (Y (R d z)) (λ _ Q=>(Oc P d z.1.1 z.2.1 Q).mp);have h:=Vb (F:=Z) (W:=λ z=>z.1.1.EC z.2.1) P Y R V U S;unfold Z at h;rw [Fintype.sum_sigma,Fintype.card_sigma] at h;exact h
end
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT Ci CH Finset
open scoped Classical
variable{N k:vK}{u:AF}(D:Af N k u)
def Es:xA (D.A4.At×D.A4.At):={z|AK z.1.1∩AK z.2.1=D.BR/\(z.1.1,z.2.1)∈AP.Ac As}
def single:Prop:=jG D.BN=1
lemma KY:D.single↔yN D.BN/\xK D.BN:=by unfold single;rw[<-vZ,v0,xX]
lemma JBY(X:0<k):yN D.BN:=by by_contra Z;have z:k=0:=D.Cl.trans (jB λ s _=>by have h:¬4<=D.BY s:=λ Y=>Z ⟨⟨s,Y⟩⟩;omega);omega
variable(X Y:D.A4.At)
lemma T0:(X.1,Y.1)∈AP.Ac As↔(X,Y)∈AP.Ac (λ A B:D.A4.At=>As A.1 B.1):=by constructor;{intro h;exact⟨h.1,λ p q=>h.2 p.1 q.1⟩};{rintro⟨V,Z⟩;refine⟨V,?_⟩;intro p q U T S R;exact Z ⟨p,λ i=>Ez U T (X.2 i) (Y.2 i)⟩ ⟨q,λ i=>Ez S R (X.2 i) (Y.2 i)⟩ U T S R}
lemma JA6(X:0<k){z:D.A4.At×D.A4.At}(h:z∈D.Es):D.single:=by obtain⟨A,B⟩:=z;have Z:=(D.T0 A B).mp h.2;let r:=λ(s:D.Bw)(x y:D.A4.CY s)=>Cp x y;have p:=(AP.C6 (r:=λ a b:D.A4.At=>As a.1 b.1) (s:=λ x y=>∀s:D.Bw,r s (x s) (y s)) D.A4.BH D.A4.Db A B).mp Z;have Y:=((AE.Mx r (λ _ _=> .refl) (λ _ _ _=>Ha) (D.A4.BH A) (D.A4.BH B)).mp p).2;refine D.KY.mpr ⟨D.JBY X,⟨λ x y=>xL ?_⟩⟩;exact Y ((D.OG A B h.1 x.1).mp x.2) ((D.OG A B h.1 y.1).mp y.2)
variable(Z:D.single)(s:D.BN)
include Z in
lemma By(t:D.Bw)(ne:t≠s.1):D.BY t<4:=t3 λ h=>ne (x5 xM ((D.KY.mp Z).2.elim (⟨t,h⟩:D.BN) s))
include Z in
lemma Ly:D.BY s.1=(k+1)+2:=by have v:=D.Cl;rw[sum_eq_single s.1 (λ t _ ne=>by have:=D.By Z s t ne;omega) (λ h=>wK (h (k0 _)))]at v;have:=s.2;omega
include Z in
lemma Zd:(AK X.1\AK Y.1).card=vV ↥(D.D1 X Y s.1):=by rw[D.IH];exact sum_eq_single s.1 (λ t _ ne=>D.OQ X Y t (D.By Z s t ne)) (λ h=>wK (h (k0 _)))
include Z in
lemma Ze:CR X.1 Y.1↔∃e∈D.D1 X Y s.1,C4 N u e.1 e.2:=by constructor;{rintro⟨e,x,y,b⟩;obtain⟨t,h⟩:=D.OP X Y (e:=e) ⟨x,y⟩;(have V:t=s.1:=by by_contra ne;have V:=D.CG t (D.By Z s t ne) (D.A4.A3 X t) (D.A4.A3 Y t);exact h.2 (V▸h.1));exact⟨e,V▸h,b⟩};{rintro⟨e,h,b⟩;have m:=D.KT X Y h;exact⟨e,m.1,m.2,b⟩}
def Zc(h:D.single)(a:D.BN):D.A4.At≃D.A4.CY a.1:=by let f:=λ X:D.A4.At=>D.A4.A3 X a.1;refine wC f ⟨?_,?_⟩;{intro A B Z;apply D.A4.BH.injective;funext t;by_cases Y:t=a.1;{subst t;exact Z};{exact D.CG t (D.By h a t Y) _ _}};{intro z;obtain⟨A,_,_⟩:=D.Of;let p:=jO (D.A4.BH A) a.1 z;exact⟨D.A4.BH.symm p,(x7 (D.A4.BH.apply_symm_apply p) a.1).trans (Function.update_self _ _ _)⟩}
include Z in
lemma Zf:As X.1 Y.1↔Cp (D.A4.A3 X s.1) (D.A4.A3 Y s.1):=by rw[D.A4.Db X Y];refine⟨λ h=>h _,λ q t=>?_⟩;by_cases V:t=s.1;{subst t;exact q};{rw[D.CG t (D.By Z s t V) (D.A4.A3 X t) (D.A4.A3 Y t)]}
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT Ci CH Finset
open scoped Classical
variable{N k:vK}{u:AF}(D:Af N k u)(h:D.single)(s:D.BN)(C:AS (N+1) (D.EC s.1) (k+2))
def Gg(h:D.single):D.A4.At≃A9 (k+2) (u∘C.AH) zH:=((D.Zc h s).trans (C.BH u)).trans El.symm
lemma S5(U:1<=k)(X Y:D.A4.At):(X,Y)∈D.Es↔(D.Gg s C h X,D.Gg s C h Y)∈BZ (k+2) (u∘C.AH) zH:=by have Z:∀A B,As A.1 B.1↔B8 (D.Gg s C h A) (D.Gg s C h B):=λ A B=>(D.Zf A B h s).trans (C.Db _ _);have V:=(D.T0 X Y).trans (AP.C6 (r:=λ A B:D.A4.At=>As A.1 B.1) (s:=B8) (D.Gg s C h) Z X Y);rw[LI (by omega)];change(_/\_)↔_;rw[D.Jh X Y,V,xX,D.Zd X Y h s];exact x0 λ _=>by have e:=Lv C (D.A4.A3 X s.1) (D.A4.A3 Y s.1);rw[show k+2-2=k by omega];exact tL (x5 (λ a=>a=k) e)
lemma JA1(X Y:D.A4.At):CR X.1 Y.1↔D0 C u (D.Gg s C h X).1.AA (D.Gg s C h Y).1.AA:=(D.Ze X Y h s).trans (D.RN X Y s.1 C)
lemma JCL(Z:1<=k)(h:D.single):D.Es.ncard=CE.Ay k:=by obtain⟨a⟩:=(D.KY.mp h).1;let C:=D.FM a.1 (D.Ly h a);let E:=D.Gg a C h;(have q:D.Es.ncard=(BZ (k+2) (u∘C.AH) zH).ncard:=by rw[<-vX,<-vX];exact vY ((E.prodCongr E).subtypeEquiv (λ p=>D.S5 h a C Z p.1 p.2)));exact q.trans (FH.Jc (by omega:0<k) (u∘C.AH))
include h in
lemma JB3(Z:1<=k):2*{p|p∈D.Es/\CR p.1.1 p.2.1}.ncard=CE.Ay k*((if B4 C u 1 then 1 else 0)+(if B4 C u k then 1 else 0)):=by let E:=D.Gg s C h;refine z7 (x5 (2*·) ?_) (Ai.Il Z C u);rw[<-vX,<-vX];exact vY ((E.prodCongr E).subtypeEquiv (λ p=>xY (D.S5 h s C Z p.1 p.2) (D.JA1 h s C p.1 p.2)))
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AT AE.AL AE.AN AU Finset
open scoped Classical
variable{n l N:vK}{u:AF}
section
variable(F:Af N l u->Prop)(Z:∀D:Af N l u,∀z∈D.Es,F D)
include Z
lemma Q1(P:AJ (N+1) u->AJ (N+1) u->Prop):letI:=jH ↥(xI F);vV {p:Be.Da N u l//P p.1.1 p.1.2}=∑D:↥(xI F),{z|z∈D.1.Es/\P z.1.1 z.2.1}.ncard:=by let:=jH ↥(xI F);let:=EJ (N+1) u;let B(D:↥(xI F)):={z|z∈D.1.Es/\P z.1.1 z.2.1};let A:={p:Be.Da N u l//P p.1.1 p.1.2};let f(D:↥(xI F))(z:↥(B D)):A:=⟨⟨(z.1.1.1,z.1.2.1),z.2.1.2,(D.1.Jh z.1.1 z.1.2).mp z.2.1.1⟩,z.2.2⟩;(have U:∀i:↥(xI F),wU (i.1.A4.At×i.1.A4.At):=by intro i;exact wW (λ a:i.1.A4.At×i.1.A4.At=>(a.1.1,a.2.1)) λ _ _ h=>y2 (xL (x5 y3 h)) (xL (x5 y6 h)));refine@TR _ _ _ _ B U f ?_ ?_ ?_;{intro i j x y V;apply xL;apply Af.ext;let g(a:A):=AK a.1.1.1∩AK a.1.1.2;exact x.2.1.1.symm.trans ((x5 g V).trans y.2.1.1)};{intro i x y V;apply xL;exact y2 (xL (x5 (λ a:A=>a.1.1.1) V)) (xL (x5 (λ a:A=>a.1.1.2) V))};{rintro⟨⟨⟨X,Y⟩,T,h⟩,p⟩;let D:=IX X Y h;let z:D.A4.At×D.A4.At:=(D.left X Y rfl,D.right X Y rfl);have S:z∈D.Es:=⟨rfl,T⟩;exact⟨⟨D,Z D z S⟩,⟨z,S,p⟩,rfl⟩}
lemma Y0:letI:=jH ↥(xI F);vV (Be.Da N u l)=∑D:↥(xI F),D.1.Es.ncard:=by let:=jH ↥(xI F);let E:{p:Be.Da N u l//xO}≃Be.Da N u l:=⟨xM,λ x=>⟨x,trivial⟩,λ _=>rfl,λ _=>rfl⟩;refine(vY E).symm.trans ?_;simpa using Q1 F Z (λ _ _=>xO)
lemma Vi:letI:=jH ↥(xI F);vV {p:Be.Da N u l//CR p.1.1 p.1.2}=∑D:↥(xI F),{z|z∈D.1.Es/\CR z.1.1 z.2.1}.ncard:=Q1 F Z CR
end
end AP.Ai.Af
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Finset
open scoped Classical
namespace Af
variable{N k:vK}{u:AF}
noncomputable section
abbrev HQ(N k:vK)(u:AF):=↥(xI (single (N:=N) (k:=k) (u:=u)))
lemma Xu(d:wL (N+2))(D:Af N k u):(EQ (E4 (N+1) u) d D).single↔D.single:=by unfold single;rw[Nr]
def Jv(D:HQ N k u)(i:vK):vK:=∑s:D.1.BN,if B4 (D.1.FM s.1 (D.1.Ly D.2 s)) u i then 1 else 0
lemma Q4(D:HQ N k u)(s:D.1.BN)(i:vK):Jv D i=if B4 (D.1.FM s.1 (D.1.Ly D.2 s)) u i then 1 else 0:=by unfold Jv;rw[jA s (k0 s) (λ t _ ne=>wK (ne ((D.1.KY.mp D.2).2.elim t s)))]
lemma QC{i}(Z:0< i)(Y:i<k+1):letI:=jH (HQ N k u);(N+2)*(∑D:HQ N k u,Jv D i)=(k+3)*(∑D:HQ N k u,jG D.1.BN):=PN single Xu (λ D s=>D.1.Ly D.2 s) Z Y
lemma Vp(Z:1<=k)(D:HQ N k u):2*{p|p∈D.1.Es/\CR p.1.1 p.2.1}.ncard=CE.Ay k*(Jv D 1+Jv D k):=by obtain⟨s⟩:=(D.1.KY.mp D.2).1;rw[Q4 D s,Q4 D s];exact D.1.JB3 D.2 s _ Z
end
end Af
open Af
lemma VZ{N k:vK}{u:AF}(Y:1<=k):(N+2)*vV {p:Be.Da N u k//CR p.1.1 p.1.2}=(k+3)*vV (Be.Da N u k):=by letI:=jH (HQ N k u);have Z:∀D:Af N k u,∀z∈D.Es,D.single:=λ D _ h=>D.JA6 (by lia) h;(have card(D:HQ N k u):D.1.Es.ncard=CE.Ay k*jG D.1.BN:=by rw[D.1.JCL Y D.2,show jG D.1.BN=1 from D.2,fN]);have a:=QC (N:=N) (u:=u) (k:=k) (by lia:0<1) (by lia);have b:=QC (N:=N) (u:=u) (k:=k) (by lia:0<k) (by lia);rw[Vi Af.single Z,Y0 Af.single Z];apply qI (by decide:0<2);rw[fM 2 (N+2),k1,k8 rfl (λ D _=>Vp Y D),k8 rfl (λ D _=>card D),<-k1,<-k1,k7,fM (N+2) (CE.Ay k),fI (N+2),a,b];ring
end AP.Ai
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT AE.AL.AU
open scoped Classical
variable{n l:vK}{u:AF}
variable(D:Af (2*n) l u)(V:D.Ef)(Z:AX (n+1) u)
lemma Hi(s:D.Bw):D.AZ V Z (D.AZ V Z s)=s:=AU.Fi (h:=n+1) (D:=D.A4) (D.symmetry V) (yH n) Z s
lemma Jk(s:D.Bw){x:vK}(Y:x<=2*n+1):D.EC (D.AZ V Z s) (2*n+1-x)↔D.EC s x:=AU.Hy (h:=n+1) (D:=D.A4) (D.symmetry V) (yH n) Z s (by omega:x<2*(n+1))
lemma Ib(s:D.Bw):D.BY (D.AZ V Z s)=D.BY s:=by symm;apply w2 (λ x _=>2*n+1-x);{intro x X;obtain⟨Y,z⟩:=AS.Cv.mp X;exact AS.Cv.mpr ⟨by lia,(D.Jk V Z s Y).mpr z⟩};{intro x X y U e;have:=(AS.Cv.mp X).1;have:=(AS.Cv.mp U).1;lia};{intro y U;obtain⟨Y,z⟩:=AS.Cv.mp U;have Au:=(D.Jk V Z _ Y).mpr z;rw[D.Hi V Z]at Au;exact⟨2*n+1-y,AS.Cv.mpr ⟨by lia,Au⟩,by lia⟩}
lemma Y6 (X Y:D.SF)(h:AK X.1.1 ∩ AK Y.1.1=D.BR)(R:(B5 X,B5 Y)∈AE.Ac AU.C9)(s:D.Bw)(N:4≤D.BY s):∀t,4≤D.BY t↔t=s∨t=D.AZ V Z s:=by let S:=D.symmetry V;let E:=S.Cm (h:=n+1) (D:=D.A4) (yH n) Z;have Q:xC {r|E X r≠E Y r}:=((S.OY (h:=n+1) (D:=D.A4) (yH n) Z X Y).mp R).2;have U (r:S.Ct (h:=n+1) (D:=D.A4) Z)(P:4≤D.BY r.1):E X r≠E Y r:=λ L=>(D.OG X.1 Y.1 h _).mp P (x5 xM L);(have T (x:D.Bw)(M:4≤D.BY x):∃r:S.Ct (h:=n+1) (D:=D.A4) Z,E X r≠E Y r∧(r.1=x∨r.1=D.AZ V Z x):=by rcases S.TJ (h:=n+1) (D:=D.A4) (yH n) Z x with p|q;{exact ⟨⟨x,p⟩,U _ M,yO rfl⟩};{refine ⟨⟨D.AZ V Z x,q⟩,U _ ?_,yP rfl⟩;exact (D.Ib V Z x).symm ▸ M});intro t;constructor;{intro K;obtain ⟨r,P,J⟩:=T s N;obtain ⟨H,O,G⟩:=T t K;obtain rfl:r=H:=Q P O;rcases J with es|es<;>rcases G with et|et;{exact .inl (et.symm.trans es)};{exact .inr (by rw [←es,et,D.Hi V Z])};{exact .inr (et.symm.trans es)};{exact .inl (by rw [←D.Hi V Z t,←et,es,D.Hi V Z])}};{rintro (rfl|rfl);{exact N};{rwa [D.Ib V Z]}}
lemma Sc(s:D.Bw)(X:∀t,4<=D.BY t↔t=s\/t=D.AZ V Z s):if D.AZ V Z s=s then l=D.BY s-3 else l=2*(D.BY s-3):=by let F:wX D.Bw:={s,D.AZ V Z s};(have Y:l=∑t∈F,(D.BY t-3):=by refine D.Cl.trans (Finset.sum_subset (k6 F) ?_).symm;intro t _ U;have CG:¬4<=D.BY t:=λ h=>U (by simpa[F]using(X t).mp h);omega);split;{rename_i e;simpa[F,e]using Y};{rename_i e;simpa[F,yM e,D.Ib V Z,two_mul]using Y}
lemma Rg(X Y:D.SF)(h:AK X.1.1∩AK Y.1.1=D.BR)(T:(B5 X,B5 Y)∈AE.Ac AU.C9)(P:0<l):∃s,(∀t,4<=D.BY t↔t=s\/t=D.AZ V Z s)/\(if D.AZ V Z s=s then l=D.BY s-3 else l=2*(D.BY s-3)):=by(have S:∃s,4<=D.BY s:=by by_contra! R;have z:=D.Cl;rw[jB (λ s _=>Nat.sub_eq_zero_of_le (by have:=R s;omega))]at z;omega);obtain⟨s,Q⟩:=S;have U:=D.Y6 V Z X Y h T s Q;exact⟨s,U,D.Sc V Z s U⟩
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT
open scoped Classical
variable{n k l:vK}{u:AF}
variable(D:Af (2*n) l u)(Y:D.Ef)(Z:AX (n+1) u)
lemma RI(s:D.Bw)(X:D.AZ Y Z s=s):∀x,x<=2*n+1->D.EC s x->D.EC s (2*n+1-x):=by intro x V U;have h:=(D.Jk Y Z s V).mpr U;rwa[X]at h
lemma Ql(s:D.BN)(V:D.AZ Y Z s.1=s.1):∀y,∃x,x≠y/\x<2*n+1-x/\D.EC s.1 x/\D.EC s.1 (2*n+1-x):=by have S:=s.2;let C:=D.FM s.1 (m:=D.BY s.1-2) (by lia);have X:=D.RI Y Z s.1 V;intro y;have ne:C.AH 0≠C.AH 1:=(C.BG 0 1 (by lia) (by lia)).ne;(obtain⟨i,R,U⟩:∃i,i<=1/\C.AH i≠y:=by by_cases T:C.AH 0=y;{exact⟨1,tW,λ e=>ne (T.trans e.symm)⟩};{exact⟨0,by lia,T⟩});obtain⟨b,z⟩:=C.AG i (by lia);refine⟨C.AH i,U,?_,z,X _ b z⟩;rw[<-C.Hj X (by lia)];exact C.BG _ _ (by lia) (by lia)
lemma VV(s t:D.BN)(U:D.AZ Y Z s.1=s.1)(T:D.AZ Y Z t.1=t.1):s=t:=by obtain⟨x,_,S,R,X⟩:=D.Ql Y Z s U 0;obtain⟨y,ne,Q,P,V⟩:=D.Ql Y Z t T x;have Av:A8 (2*n+1) u (x,2*n+1-x) (y,2*n+1-y):=P7 (show A1 (2*n+1) u from Z.AZ) ⟨S,yA _ _⟩ ⟨Q,yA _ _⟩ (y2 (by dsimp[A0];omega) rfl) (y2 (by dsimp[A0];omega) rfl) (λ e=>ne (x5 y3 e).symm);apply xL;funext i;have a:@Bx (2*n+1) u (D.A4.BC i) (s.1 i) (x,2*n+1-x):=⟨R i,X i⟩;have b:@Bx (2*n+1) u (D.A4.BC i) (t.1 i) (y,2*n+1-y):=⟨P i,V i⟩;cases h:s.1 i<;>cases j:t.1 i;{rfl};{rw[h]at a;rw[j]at b;exact wK (Gq b a (Dk Av))};{rw[h]at a;rw[j]at b;exact wK (Gq a b Av)};{rfl}
def FN(s:D.BN):D.BN:=⟨D.AZ Y Z s.1,by rw[D.Ib Y Z];exact s.2⟩
lemma JA2(s:D.BN):D.FN Y Z (D.FN Y Z s)=s:=xL (D.Hi Y Z s.1)
lemma LD(T:jG D.BN=2)(s:D.BN):D.FN Y Z s≠s:=by intro U;obtain⟨t,ne,X⟩:=(v1 s).mp ((vZ).trans T);(have V:D.FN Y Z t≠s:=by intro e;apply ne;rw[<-D.JA2 Y Z t,e,U]);exact ne (D.VV Y Z t s (x5 xM (X _ V)) (x5 xM U))
lemma Nl(V:jG D.BN=2)(s:D.BN):∀t,4<=D.BY t↔t=s.1\/t=D.AZ Y Z s.1:=by have ne:=D.LD Y Z V s;have X:=(v1 s).mp ((vZ).trans V);intro t;constructor;{intro T;by_cases U:(⟨t,T⟩:D.BN)=s;{exact .inl (x5 xM U)};{exact .inr (x5 xM (X.unique U ne))}};{rintro(rfl|rfl);{exact s.2};{exact(D.FN Y Z s).2}}
def G7:Prop:=D.Ef/\jG D.BN=2
include Z in
lemma Yn(d:wL (2*n+2)):(EQ (E4 (2*n+1) u) d D).G7↔D.G7:=by unfold G7;rw[Nr,Sj _ _ _ (show A1 (2*n+1) u from Z.AZ)]
variable(E:Af (2*n) (2*k) u)
include Z in
lemma Z8(Q:1<=k)(Y:E.Ef)(z:E.SF×E.SF)(S:z∈E.D5):E.G7:=by obtain⟨s,X,T⟩:=E.Rg Y Z z.1 z.2 S.1 S.2 (by omega);have V:=(X s).mpr (.inl rfl);(have ne:E.AZ Y Z s≠s:=by intro U;rw[tI U]at T;let C:=E.FM s (m:=E.BY s-2) (by omega);obtain⟨r,P,O⟩:=AS.Rn (h:=n+1) (yH n) C (E.RI Y Z s U);omega);refine⟨Y,?_⟩;rw[<-vZ];apply(v1 (⟨s,V⟩:E.BN)).mpr;refine⟨E.FN Y Z ⟨s,V⟩,λ e=>ne (x5 xM e),?_⟩;intro t R;exact xL (((X t.1).mp t.2).resolve_left (λ e=>R (xL e)))
include Z in
lemma O1(h:E.G7)(s:E.BN):E.BY s.1=k+3:=by have ne:E.AZ h.1 Z s.1≠s.1:=λ e=>E.LD h.1 Z h.2 s (xL e);have e:=E.Sc h.1 Z s.1 (E.Nl h.1 Z h.2 s);rw[tH ne]at e;have:=s.2;omega
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT Finset
open scoped Classical
variable{n k:vK}{u:AF}
lemma sum_pair (D:Af (2*n) (2*k) u) (h:D.G7)
    (Z:AX (n+1) u) (s:D.BN) (f:D.BN→ℕ):
    (∑ t,f t)=f s + f (D.FN h.1 Z s):=by
  have ne:=D.LD h.1 Z h.2 s
  have Y:(Finset.univ:Finset D.BN)={s,D.FN h.1 Z s}:=by
    ext t
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact ((D.Nl h.1 Z h.2 s t.1).mp t.2).imp
      (fun X => Subtype.ext X) (fun X => Subtype.ext X)
  rw [Y,Finset.sum_pair ne.symm]
lemma Wj(V:1<=k)(Y:AX (n+1) u)(Md:∀(D:Af (2*n) (2*k) u)(h:D.G7),D.D5.ncard=CE.Ay k/\2*{z|z∈D.D5/\CR z.1.1.1 z.2.1.1}.ncard=CE.Ay k*∑s:D.BN,if B4 (D.FM s.1 (D.O1 Y h s)) u 1 then 1 else 0):(2*n+2)*vV {p:Be.B7 n u (2*k)//CR p.1.1.1 p.1.2.1}=(k+3)*vV (Be.B7 n u (2*k)):=by let F:=λ D:Af (2*n) (2*k) u=>D.G7;let _:=jH ↥(xI F);have Z(D:Af (2*n) (2*k) u)(U:D.Ef)(z)(T:z∈D.D5):F D:=Z8 Y D V U z T;have X(d)(D):F (EQ (E4 (2*n+1) u) d D)↔F D:=D.Yn Y d;let CB:=λ D:↥(xI F)=>D.1.O1 Y D.2;have h:=PN (m:=k+1) F X CB (show 0<1 by omega) (by omega);rw[Qu F Z,TP F Z];(have card(D:↥(xI F)):2*D.1.D5.ncard=CE.Ay k*jG D.1.BN:=by rw[(Md D.1 D.2).1,(show D.1.G7 from D.2).2,fK]);apply qI (by decide:0<2);rw[fM 2 (2*n+2),fM 2 (k+3),k1,k1 _ _ 2,k8 rfl (λ D _=>(Md D.1 D.2).2),k8 rfl (λ D _=>card D),<-k1,<-k1,fM (2*n+2) (CE.Ay k),fM (k+3) (CE.Ay k)];exact x5 (CE.Ay k*·) h
end AP.Ai.Af
namespace AP.Ai
open AE AE.AL AE.AN AE.AT
open scoped Classical
lemma Sg{M:vK}{u v:AF}(D:Bl M u v)(c:zC)(P:xA AQ->xA AQ->Prop):{z|z∈BZ M u c/\P z.1.1.AA z.2.1.AA}.ncard={z|z∈BZ M v c/\P z.1.1.AA z.2.1.AA}.ncard:=by let E:A9 M u c≃A9 M v c:=D.BH.subtypeEquiv λ _=>jR;have Z(X Y:A9 M u c):B8 X Y↔B8 (E X) (E Y):=D.Db X.1 Y.1;have V:Bl M v u:=⟨λ i l r=>(D.BV i l r).symm⟩;apply xG;refine(E.prodCongr E).subtypeEquiv ?_;intro z;exact xY (xY E.injective.ne_iff.symm (xY (AP.C6 E Z z.1 z.2) ⟨OV D z.1.1 z.2.1,OV V (E z.1).1 (E z.2).1⟩)) jR
lemma VC{N k:vK}{V W:vK->Prop}{u:AF}(X:1<=k)(C:AS (N+1) V (k+2))(D:AS (N+1) W (k+2))(Z:A1 (N+1) u)(Y:∀j,j<=N+1->V j->W (N+1-j)):2*{z|z∈BZ (k+2) (AS.Br (k+2) (u∘C.AH)) zH/\D0 C u z.1.1.AA z.2.1.AA}.ncard=CE.Ay k*((if B4 C u 1 then 1 else 0)+(if B4 D u 1 then 1 else 0)):=by rw[<-Sg (AS.G2 _ _) zH (D0 C u),Xh X C D Z Y]
end AP.Ai
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT AE.AL.AU
open scoped Classical
lemma JB4{Y:Type}(P:Y->Type)(r:Y)(CG:∀t,t≠r->xK (P t))(Z:∀t,t≠r->yN (P t)):jJ (λ f:∀t,P t=>f r):=by constructor;{intro f g X;funext t;by_cases e:t=r;{subst t;exact X};{exact(CG t e).elim _ _}};{intro x;let f(t:Y):P t:=if e:t=r then e.symm▸x else Classical.choice (Z t e);exact⟨f,by simp[f]⟩}
variable{n l m:vK}{u:AF}{c:zC}
variable(D:Af (2*n) l u)(Q:D.Ef)(V:AX (n+1) u)(s:D.Bw)(Z:∀t,4<=D.BY t↔t=s\/t=D.AZ Q V s)(U:c=zS↔D.AZ Q V s=s)(C:AS (2*n+1) (D.EC s) (m+1))
include Z U in
lemma ZN:∃E:D.SF≃A9 (m+1) (AS.Br (m+1) (u∘C.AH)) c,(∀X,(E X).1.AA=(C.A3 (D.A4.A3 X.1 s)).AA)/\∀X Y,AU.C9 (B5 X) (B5 Y)↔B8 (E X) (E Y):=by let S:AU D.A4:={D.symmetry Q with HW:=s};let R:=S.Ct (h:=n+1) (D:=D.A4) V;let r:R:=⟨s,S.N2 (h:=n+1) (D:=D.A4) V⟩;let P:=S.DF (h:=n+1) (D:=D.A4) V;let O:=S.Cm (h:=n+1) (D:=D.A4) (yH n) V;(have CG(t:R)(ne:t≠r):D.BY t.1<4:=by by_contra! H;rcases(Z _).mp H with eq|eq;{exact ne (xL eq)};{have G:S.DL (h:=n+1) (D:=D.A4) V (D.AZ Q V s):=eq▸t.2;have N:D.AZ Q V s=s:=S.Ki (h:=n+1) (D:=D.A4) (yH n) V r.2 G;exact ne (xL (eq.trans N))});have M(t:R)(ne:t≠r):xK (P t):=⟨λ _ _=>xL (D.CG t.1 (CG t ne) _ _)⟩;(have F(t:R)(ne:t≠r):yN (P t):=by obtain⟨X,_⟩:=D.Of;let A:=D.A4.A3 X t.1;refine⟨⟨A,λ N e v=>?_⟩⟩;let B:=S.OO (h:=n+1) (D:=D.A4) (yH n) V N A;have eq:B.AA=A0 (2*n+1)'' A.AA:=S.Q0 (h:=n+1) (D:=D.A4) (yH n) V N A;rw[D.CG t.1 (CG t ne) B A]at eq;exact eq.symm▸(show A0 (2*n+1) e∈A0 (2*n+1)'' A.AA from⟨e,v,rfl⟩));let T:=wC _ (JB4 P r M F);let L:=S.Hu (h:=n+1) (D:=D.A4) (yH n) V r U C;refine⟨(O.trans T).trans L,λ X=>?_,λ X Y=>?_⟩;{exact S.QT (h:=n+1) (D:=D.A4) (yH n) V r U C (O X r)};{refine(S.KE (h:=n+1) (D:=D.A4) (yH n) V X Y).trans ?_;refine jS ?_ (S.NN (h:=n+1) (D:=D.A4) (yH n) V r U C (O X r) (O Y r));constructor;{exact λ J=>J r};{intro K t;by_cases e:t=r;{subst t;exact K};{have eq:O X t=O Y t:=(M t e).elim _ _;rw[eq]}}}
lemma Nv(X Y:D.SF){e:AQ}(h:e∈D.D1 X.1 Y.1 s):A0 (2*n+1) e∈D.D1 X.1 Y.1 (D.AZ Q V s):=by refine⟨((D.symmetry Q).LR (h:=n+1) (D:=D.A4) (yH n) V X.1).mpr X.2 s e h.1,λ g=>?_⟩;have Z:=(D.KT X.1 Y.1 h).2;have Au:A0 (2*n+1) (A0 (2*n+1) e)∈Y.1.1.AA:=Y.2 _ _ g.1;rw[CP (M:=2*n+1) (X.1.1.AG _ h.1.1)]at Au;exact Z Au
lemma Xi(X Y:D.SF):vV ↥(D.D1 X.1 Y.1 (D.AZ Q V s))=vV ↥(D.D1 X.1 Y.1 s):=by let f(e:↥(D.D1 X.1 Y.1 s)):↥(D.D1 X.1 Y.1 (D.AZ Q V s)):=⟨_,D.Nv Q V s X Y e.2⟩;symm;apply vY;refine wC f ⟨?_,?_⟩;{intro x y Z;have U:A0 (2*n+1) x.1=A0 (2*n+1) y.1:=x5 xM Z;apply xL;have Au:=x5 (A0 (2*n+1)) U;rwa[CP (M:=2*n+1) (X.1.1.AG _ x.2.1.1),CP (M:=2*n+1) (X.1.1.AG _ y.2.1.1)]at Au};{intro y;have Au:=D.Nv Q V _ X Y y.2;rw[D.Hi Q V]at Au;exact⟨⟨_,Au⟩,xL (CP (M:=2*n+1) (X.1.1.AG _ y.2.1.1))⟩}
include Z in
lemma ZL(X Y:D.SF):CR X.1.1 Y.1.1↔D0 C u (C.A3 (D.A4.A3 X.1 s)).AA (C.A3 (D.A4.A3 Y.1 s)).AA:=by rw[<-D.RN];constructor;{rintro⟨e,x,y,U⟩;obtain⟨t,h⟩:=D.OP X.1 Y.1 (e:=e) ⟨x,y⟩;(have T:4<=D.BY t:=by by_contra! S;exact h.2 ((D.CG t S (D.A4.A3 X.1 t) (D.A4.A3 Y.1 t))▸h.1));rcases(Z t).mp T with rfl|eq;{exact⟨e,h,U⟩};{subst t;have Au:=D.Nv Q V _ X Y h;rw[D.Hi Q V]at Au;exact⟨_,Au,Ow (N:=2*n) V.AZ U⟩}};{rintro⟨e,h,U⟩;obtain⟨x,y⟩:=D.KT X.1 Y.1 h;exact⟨e,x,y,U⟩}
include Z in
lemma Xs(X Y:D.SF):AK X.1.1∩AK Y.1.1=D.BR↔vV ↥(D.D1 X.1 Y.1 s)=D.BY s-3:=by refine⟨λ h=>D.S9 X.1 Y.1 h s,λ h=>?_⟩;rw[D.Jh,D.IH];refine z7 ?_ D.Cl.symm;apply k8 rfl;intro t _;by_cases U:4<=D.BY t;{rcases(Z t).mp U with rfl|rfl;{exact h};{rw[D.Xi Q V,D.Ib Q V,h]}};{rw[D.OQ _ _ _ (by omega)];omega}
end AP.Ai.Af
namespace AP.Ai.Af
open AE AE.AL AE.AN AE.AT AE.AL.AU
open AE.AL.CH AE.AL.Ci
open scoped Classical
variable{n l m:vK}{u:AF}{c:zC}
variable(D:Af (2*n) l u)(T:D.Ef)(V:AX (n+1) u)(s:D.Bw)(Z:∀t,4<=D.BY t↔t=s\/t=D.AZ T V s)(U:c=zS↔D.AZ T V s=s)(C:AS (2*n+1) (D.EC s) (m+1))
include C in
lemma WV:D.BY s=m+2:=by refine z7 ?_ (kB (m+2));symm;apply w2 (λ i _=>C.AH i);{exact λ i Z=>AS.Cv.mpr (C.AG i (qW (kV.mp Z)))};{intro i Z j Y X;have a:=C.leftInv i (qW (kV.mp Z));have b:=C.leftInv j (qW (kV.mp Y));rw[X,b]at a;exact a.symm};{intro x V;obtain⟨b,h⟩:=AS.Cv.mp V;exact⟨C.C0 x,kV.mpr (qY (C.AO x b h)),C.F7 x b h⟩}
include Z U
lemma Rh:∃E:D.SF≃A9 (m+1) (AS.Br (m+1) (u∘C.AH)) c,(∀X Y,(X,Y)∈D.D5↔(E X,E Y)∈BZ (m+1) (AS.Br (m+1) (u∘C.AH)) c)/\∀X Y,CR X.1.1 Y.1.1↔D0 C u (E X).1.AA (E Y).1.AA:=by obtain⟨E,AA,S⟩:=D.ZN T V s Z U C;refine⟨E,λ X Y=>?_,λ X Y=>?_⟩;{have Q:=D.WV s C;have P:=(Z s).mpr (.inl rfl);(have Ch:vV ↥(D.D1 X.1 Y.1 s)=(AK (E X).1\AK (E Y).1).card:=by rw[<-Hm,AA,AA];exact vY (Ka C (D.A4.A3 X.1 s) (D.A4.A3 Y.1 s)));have R:(B5 X,B5 Y)∈AE.Ac AU.C9↔(E X,E Y)∈AE.Ac B8:=(Mt X Y).trans (C6 E S X Y);rw[LI (by omega)];change(_/\_)↔(_/\_);rw[R,D.Xs T V s Z X Y,Ch,Q,show m+2-3=m+1-2 by omega];exact xX};{rw[AA,AA];exact D.ZL T V s Z C X Y}
lemma TN:D.D5.ncard=(BZ (m+1) (AS.Br (m+1) (u∘C.AH)) c).ncard:=by obtain⟨E,h,_⟩:=D.Rh T V s Z U C;apply xG;exact(E.prodCongr E).subtypeEquiv (λ z=>h z.1 z.2)
lemma SG:{z|z∈D.D5/\CR z.1.1.1 z.2.1.1}.ncard={z|z∈BZ (m+1) (AS.Br (m+1) (u∘C.AH)) c/\D0 C u z.1.1.AA z.2.1.AA}.ncard:=by obtain⟨E,h,q⟩:=D.Rh T V s Z U C;apply xG;exact(E.prodCongr E).subtypeEquiv (λ z=>xY (h z.1 z.2) (q z.1 z.2))
end AP.Ai.Af
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Finset
open scoped Classical
lemma Wk {n k:vK}{u:AF}(X:1≤k)(Z:AX (n+1) u):(2*n+2)*vV {p:Be.B7 n u (2*k) //CR p.1.1.1 p.1.2.1}=(k+3)*vV (Be.B7 n u (2*k)):=by apply Af.Wj X Z;intro D h;obtain ⟨s⟩:=Fintype.card_pos_iff.mp (show 0 < jG D.BN by rw [h.2];omega);have Y:=D.Nl h.1 Z h.2 s;have V:zH=zS↔D.AZ h.1 Z s.1=s.1:=⟨λ e=>wK (zK e),λ e=>wK (D.LD h.1 Z h.2 s (xL e))⟩;let C (t:D.BN):=D.FM t.1 (D.O1 Z h t);constructor;{rw [D.TN h.1 Z s.1 Y V (C s)];exact FH.Jc (r:=k) (by omega) _};{rw [D.SG h.1 Z s.1 Y V (C s),D.sum_pair h Z s];exact VC X (C s) (C (D.FN h.1 Z s)) Z.AZ (λ _ U=>(D.Jk h.1 Z s.1 U).mpr)}
end AP.Ai
namespace AP.F5
open AE AE.AN AE.AT AE.AL
open AE.AL.FA
open scoped Classical
variable{k h p:vK}{u:AF}
def Gf(Z:zC)(w:Du h p):Prop:=p=1/\(if Z then w.b=h else w.a=0)
lemma RM(Y:3<=h)(p:vK)(Z:zC):vV {w:Du h p//¬Gf Z w}=1:=by by_cases X:p=1;{subst p;apply v0.mpr;constructor;{constructor;rintro⟨v,V⟩⟨w,U⟩;have:=v.Fq;have:=w.Fq;apply xL;cases Z<;>simp[Gf]at V U<;>apply Ob<;>dsimp<;>lia};{cases Z;{exact⟨⟨⟨2,1,h,by lia,by lia,by lia,tW,yP (yO ⟨rfl,rfl,rfl⟩),yO rfl⟩,by simp[Gf]⟩⟩};{exact⟨⟨⟨h-1,0,h-1,by lia,by lia,by lia,by lia,yP (yP ⟨rfl,rfl,rfl⟩),yO rfl⟩,by simp[Gf];lia⟩⟩}}};{simpa[Gf,X,v7]using(KG (p:=p) Y)}
lemma Y2(Y:3<=h)(p:vK)(Z:zC):vV {w:Du h p//Gf Z w}=if p=1 then h-1 else 0:=by have:wU (Du h p):=Nat.finite_of_card_ne_zero (by rw[KG Y];split<;>omega);have X:=vY (wH (Gf (p:=p) (h:=h) Z));rw[v8,RM Y,KG Y]at X;split_ifs at*<;>omega
def Fb(F G:Prop)(s:vK)(Z:zC)(w:Du h p):=if Gf Z w then F else p=s/\G
lemma Z3(Y:3<=h)(p s:vK)(Z:zC)(F G:Prop):vV {w:Du h p//Fb F G s Z w}=(if p=1 then(h-1)*(if F then 1 else 0)else 0)+(if p=s then(if G then 1 else 0)else 0):=by by_cases f:F<;>by_cases g:p=s/\G;{obtain⟨rfl,g⟩:=g;simp[Fb,f,g,v7,KG Y];split_ifs at*<;>omega};{(have ne:(if p=s then(if G then 1 else 0)else 0)=0:=by split_ifs<;>tauto);rw[ne];simpa[Fb,f,g]using(Y2 Y p Z)};{obtain⟨rfl,g⟩:=g;simpa[Fb,f,g]using(RM Y p Z)};{(have ne:(if p=s then(if G then 1 else 0)else 0)=0:=by split_ifs<;>tauto);rw[ne];simp[Fb,f,g]}
abbrev Ev{M}{v:AF}(T:xA AQ->xA AQ->Prop)(S:xA (A9 M v zS×A9 M v zS)):={z:↥S//T z.1.1.1.AA z.1.2.1.AA}
lemma Bs(b:3<=k)(V:AX (k+1) u)(F G:Prop)(s:vK)(c:0< s)(h:s<=k)(T:xA AQ->xA AQ->Prop)(Cu:∀(P:B2 (k+1)),P.AW=u->P.AB 0<P.AB 1->P.AB 1<k+1->∀w:Du (k+1) (P.AB 1),T (D9 P w).1.1.AA (D9 P w).2.1.AA↔Fb F G s (P.AW (P.AB 1)) w):vV (Ev T (BZ (2*(k+1)-1) u zS))=k*(if F then 1 else 0)+(if G then 1 else 0):=by let:=Js (2*(k+1)-1) u zS;let A4 p:=FA.EW (M:=2*(k+1)-1) u p;let Z(z:Σ i:wL k,Ev T (A4 (i.1+1))):Ev T (BZ (2*(k+1)-1) u zS):=⟨⟨z.2.1.1,z.2.1.2.1⟩,z.2.2⟩;(have N:jJ Z:=by constructor;{rintro⟨i,⟨⟨x,v⟩,H⟩⟩⟨j,⟨⟨y,t⟩,n⟩⟩U;obtain rfl:x=y:=x5 (λ z=>z.1.1) U;have D:=(Kg (by omega) V v).2.2 _ t;obtain rfl:i=j:=wM (by omega);rfl};{rintro⟨⟨⟨X,Y⟩,ne,S,Bb⟩,H⟩;obtain R|CG:=FB.PU (by omega) V ne Bb S;{obtain⟨p,Q⟩:=R;have C:(X,Y)∈FA.EW u p:=⟨⟨ne,S,Bb⟩,Q⟩;obtain⟨q,d,_⟩:=Kg (by omega) V C;exact⟨⟨⟨p-1,by omega⟩,⟨⟨(X,Y),by simpa only[A4,show p-1+1=p by omega]using C⟩,H⟩⟩,rfl⟩};{omega}});(have O(i:vK)(B:i<k):vV (Ev T (A4 (i+1)))=(if i=0 then k*(if F then 1 else 0)else 0)+(if i=s-1 then(if G then 1 else 0)else 0):=by obtain⟨P,A_,L,K⟩:=Pk V (by omega:0< i+1) (by omega:i+1<k+1);(have A:AX (k+1) P.AW:=by rwa[A_]);(have J:P.AB 1<k+1:=by omega);let E:=wC (λ w=>(⟨D9 P w,J2 (by omega) P A K J w⟩:↥(FA.EW P.AW (P.AB 1)))) ⟨λ _ _ U=>UW P (x5 xM U),λ z=>by obtain⟨w,U⟩:=UU (by omega) P A K J z.2;exact⟨w,xL U⟩⟩;(have U:vV (Ev T (FA.EW (M:=2*(k+1)-1) P.AW (P.AB 1)))=vV {w:Du (k+1) (P.AB 1)//Fb F G s (P.AW (P.AB 1)) w}:=by exact(vY (E.subtypeEquiv (λ w=>(Cu P A_ K J w).symm))).symm);rw[Z3 (by omega),A_,L]at U;simpa only[A4,vS,show i+1=1↔i=0 by omega,show i+1=s↔i=s-1 by omega]using U);rw[<-vY (wC Z N),v6];rw[wR (λ i=>vV (Ev T (A4 (i+1)))) k,k8 rfl (λ i B=>O i (kV.mp B)),k7];simp[show s-1<k by omega,show 0<k by omega]
end AP.F5
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Ah.DC
variable{N m a b i:vK}{V:vK->Prop}{u v:AF}{C:AS (N+1) V (m+1)}
lemma JAK(T:a<b)(V:b<=m+1)(h:C4 N u (C.AH a) (C.AH b)):∃i,BJ m i (u∘C.AH) a b:=by obtain⟨t,K,J,g⟩:=h;let i:=qN (λ j=>C.AH j<=t) (m+1);have U:i<=m+1:=qP _;have it:C.AH i<=t:=qQ (P:=λ j=>C.AH j<=t) (show a<=m+1 by omega) g.left;have Z(j)(Y:i<j)(S:j<=m+1):t<C.AH j:=t3 (qO (P:=λ l=>C.AH l<=t) Y S);have R:a<=i:=tT (λ l=>(Z a l (by omega)).not_ge g.left);(have Q:i<b:=by have H:=g.right;rcases t7 i b with X|rfl|X;{exact X};{omega};{have:=C.BG b i X U;omega});refine⟨i,R,Q,V,?_,?_,?_,?_⟩;{by_cases e:a=0;{exact .inl e};{have:=C.BG 0 a (by omega) (by omega);exact .inr (g.EI.resolve_left (by omega))}};{by_cases e:b=m+1;{exact .inl e};{have:=C.BG b (m+1) (by omega) tW;have:=(C.AG (m+1) tW).1;exact .inr (g.Ew.resolve_left (by omega))}};{intro j O M;apply g.BK _ (C.BG a j O (by omega));rcases lt_or_eq_of_le M with l|rfl;{exact(C.BG _ _ l U).le.trans it};{exact it}};{intro j Y L;exact g.B_ _ (Z j Y (by omega)) (C.BG _ _ L V)}
lemma MP(D:Bl (m+1) u v)(g:BJ m i u a b):BJ m i v a b:=by obtain⟨Z,Y,X,V,U,T,S⟩:=g;refine⟨Z,Y,X,?_,?_,?_,?_⟩;{by_cases e:a=0;{exact .inl e};{exact .inr ((D.BV a (by lia) (by lia)).symm.trans (V.resolve_left e))}};{by_cases e:b=m+1;{exact .inl e};{exact .inr ((D.BV b (by lia) (by lia)).symm.trans (U.resolve_left e))}};{intro j R Q;exact(D.BV j (by lia) (by lia)).symm.trans (T j R Q)};{intro j P O;exact(D.BV j (by lia) (by lia)).symm.trans (S j P O)}
lemma WO(D:Bl (m+1) (u∘C.AH) v)(Z:a<b)(V:b<=m+1)(h:C4 N u (C.AH a) (C.AH b))(Y:¬BA (m+1) v (a,b)):∃i,0< i/\i< m/\BJ m i (u∘C.AH) a b:=by obtain⟨i,g⟩:=JAK (C:=C) Z V h;have X:=MP D g;have S:=g.left;have R:=g.right;refine⟨i,?_,?_,g⟩;{by_contra! e;apply Y;apply(E9 v Z V).mpr;refine⟨zH,by lia,λ lt=>X.Ew.resolve_left (by lia),?_⟩;intro j U T;rw[X.B_ j (by lia) T];decide};{by_contra! e;apply Y;apply(E9 v Z V).mpr;refine⟨zS,λ lt=>X.EI.resolve_left (by lia),by lia,?_⟩;intro j U T;rw[X.BK j U (by lia)];decide}
end AP.Ai
namespace AP.Mk
open AE AE.AL AE.AN AE.AT AE.AT.Is
open F5
open scoped Classical
variable{v:AF}
def Eh(v:AF):vK:=if v 1 then 1 else 0
def GD(v:AF):vK:=if v 2 then 3 else 2
def Ey(v:AF):vK:=if v 2 then 2 else Eh v
def first(v:AF):AQ:=(Eh v,GD v)
def last(v:AF):AQ:=(5-GD v,5-Eh v)
def GB(v:AF):AQ:=(Ey v,5-Ey v)
def U5(v:AF)(F G:zC)(X:DP):zC:=(F&&(decide (first v∈X)||decide (last v∈X)))||(G&&decide (GB v∈X))
def E2(V:jU DP)(v:AF)(F G:zC):jU (vK×vK):=(JK V (CD 5 v) (Ea 5 v V)).filter (λ p=>U5 v F G (V.getD p.1 ∅))
def Cu(v:AF)(F G:zC):xA AQ->xA AQ->Prop:=λ X _=>(F=zS/\(first v∈X\/last v∈X))\/(G=zS/\GB v∈X)
lemma Yq(t:FJ 2 zS v)(F G:zC):vV (Ev (Cu v F G) (BZ 5 v zS))=(E2 t.V v F G).length:=by let h:Fp t.V 5 v zS:=t.DT;let E:=DB h;let S:=E2 t.V v F G;have n:S.Nodup:=((List.nodup_range.product vI).filter _).filter _;(have mem(X Y:A9 5 v zS):((E X).1,(E Y).1)∈S↔(X,Y)∈BZ 5 v zS/\Cu v F G X.1.AA Y.1.AA:=by simp only[S,E2,vB,MR h,E,J_ h,U5,Cu,zR,zD,x8,Ao]);let f(z:Ev (Cu v F G) (BZ 5 v zS)):{p//p∈S}:=⟨((E z.1.1.1).1,(E z.1.1.2).1),(mem _ _).mpr ⟨z.1.2,z.2⟩⟩;(have inj:jK f:=by intro a b h;obtain⟨x,y⟩:=y4 (x5 xM h);exact xL (xL (y2 (E.injective (wM x)) (E.injective (wM y)))));(have U:jL f:=by rintro⟨⟨i,j⟩,h⟩;have T:=(vB.mp (vB.mp h).1).1;(obtain⟨R,Q⟩:i<t.V.length/\j<t.V.length:=by simpa[IU]using T);let x:=E.symm ⟨i,R⟩;let y:=E.symm ⟨j,Q⟩;(have BS:((E x).1,(E y).1)=(i,j):=by simp[x,y]);obtain⟨E1,Z⟩:=(mem x y).mp (BS▸h);exact⟨⟨⟨(x,y),E1⟩,Z⟩,xL BS⟩);rw[vY (wC f ⟨inj,U⟩),<-vY (jV S n),v2]
def Mg(d:wL 4):=let v:=FE 2 zS d.1;let c:=λ F G=>(E2 (b2 d).V v F G).length;(c zH zH,c zS zH,c zH zS,c zS zS)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Md(d:wL 4):Mg d=if(FE 2 zS d.1) 2 then(0,4,2,4)else(0,2,4,4):=by fin_cases d<;>decide+kernel
lemma Vf(w:AF)(Y:A1 5 (AS.Br 5 w)):∃d:wL 4,FE 2 zS d.1=AS.Br 5 w:=by obtain⟨d,X⟩:=PW 2 zS (AS.Br 5 w) (λ _=>Y);refine⟨d,?_⟩;funext i;by_cases V:0< i/\i<5;{exact X i V.1 V.2};{(have Z:i=0\/5<=i:=by omega);simp only[AS.Br,tI Z,FE,tJ];apply zE.mpr;intro U;rw[OX,vE]at U;obtain⟨j,T,rfl⟩:=U;rw[vF]at T;split_ifs at Z<;>rcases Z with e|e<;>first|contradiction|omega}
lemma JC6(w:AF)(F G:zC)(Z:A1 5 (AS.Br 5 w))(Y:if AS.Br 5 w 2 then F=zS->G=zS else G=zS->F=zS):let v:=AS.Br 5 w;vV (Ev (Cu v F G) (BZ 5 v zS))=2*(if F then 1 else 0)+2*(if G then 1 else 0):=by obtain⟨d,e⟩:=Vf w Z;dsimp only;rw[<-e]at Y⊢;rw[Yq (b2 d)];have h:=Md d;unfold Mg at h;split at h<;>rename_i c<;>cases F<;>cases G<;>simp only[c,zI,tJ,tG,y5]at h Y⊢<;>grind
end AP.Mk
namespace AP.F5
open AE AE.AN AE.AT AE.AL
open AE.AL.FA
open Ai Ah Ah.DC
open scoped Classical
variable{h j k:vK}{R:AQ->Prop}{v:vK->vK}
def J5(R:AQ->Prop)(X:xA AQ):=∃e∈X,R e
def IL(R:AQ->Prop)(v:vK->vK)(h j k:vK):=∃a b,C8 h j k a b/\a+1<b/\R (Ak (v a) (v b))
def Lq(h:vK)(R:AQ->Prop):=∀e,AR (2*h-1) e->(R (A0 (2*h-1) e)↔R e)
lemma T3(U:2<=j)(T:j<h)(Y:BB h j k)(F:AQ->Prop)(X:∀e,AR (2*h-1) e->(F (Ce h e)↔F e))(V:∀a b,a<b->b<=h->F (a,b)->b≠a+1):J5 F (Cy U T k Y).AA↔∃a b,C8 h j k a b/\a+1<b/\F (a,b):=by constructor;{rintro⟨e,S,BS⟩;have AY(a b:vK)(BF:C8 h j k a b)(Z:F (a,b)):=show∃i l,C8 h j k i l/\i+1<l/\F (i,l)from⟨a,b,BF,by have:=BF.1;have:=V a b BF.1 BF.2.1 Z;omega,Z⟩;rcases S with g|⟨⟨a,b⟩,g,rfl⟩;{exact AY _ _ g BS};change C8 h j k a b at g;rw[<-Jt g.1 g.2.1]at BS;exact AY a b g ((X (a,b) ⟨g.1,by change b<=2*h-1;have:=g.2.1;omega⟩).mp BS)};{rintro⟨a,b,g,_,BS⟩;exact⟨(a,b),yO g,BS⟩}
lemma Jo(Y:3<=h)(P:B2 h){a b}(Z:b=a+1)(X:b<2*h):BA (2*h-1) P.AW (Ak (P.AB a) (P.AB b)):=by exact(Go (by lia) P (e:=(a,b)) ⟨by change a<b;lia,by change b<=2*h-1;lia⟩).mp ((E6 (by lia) (by lia)).mpr (yO Z))
lemma JAZ(P:B2 h)(w:Du h (P.AB 1))(Y:P.AW (P.AB 1)=zH)(X:Lq h R)(V:∀e,R e->¬BA (2*h-1) P.AW e):J5 R (D9 P w).1.1.AA↔IL R P.AB h w.j (Bj h w.j w.a):=by have:=w.Fq;have:=w.lo;have:=w.hi;(have Q:w.a<w.j:=by lia);let F e:=R (Ag P.AB e);(have U(e)(v:AR (2*h-1) e):F (Ce h e)↔F e:=by dsimp only[F];rw[He (by lia) P v,X _ (Hd (by lia) P v)]);have T a b(N:a<b)(M:b<=h)(Z:F (a,b))(O:b=a+1):wJ:=V _ Z (Jo (by lia) P O (by lia));simp only[D9,IK,Y,zI,tG,Fs P w.lo w.hi (show w.a<=h by lia)];unfold Eg CM;rw[tA Q];refine jS (b:=J5 F (Cy w.lo w.hi _ (G9 w.lo w.hi ⟨w.a,Q⟩)).AA) ?_ (T3 w.lo w.hi _ F U T);exact⟨by rintro⟨_,⟨e,S,rfl⟩,Z⟩;exact⟨e,S,Z⟩,by rintro⟨e,S,Z⟩;exact⟨_,⟨e,S,rfl⟩,Z⟩⟩
lemma Zi (P:B2 h)(w:Du h (P.AB 1))(X:P.AW (P.AB 1)=zS)(V:Lq h R)(U:∀e,R e→¬BA (2*h-1) P.AW e):J5 R (D9 P w).1.1.AA↔IL R (λ i=>P.AB (h+1-i)) h (h+1-w.j) (Bj h (h+1-w.j) (h-w.b)):=by have:=w.Fq;have:=w.lo;have:=w.hi;(have K:¬w.b<w.j:=by omega);let F e:=R (Ag P.AB (Dm (2*h-1) (h+1) e));(have T (e)(v:AR (2*h-1) e):F (Ce h e)↔F e:=by dsimp only [F];have N:=G5 (by omega:h+1≤2*h-1) v;rw [Mz (by omega) (by omega) v,He (by omega) P N,V _ (Hd (by omega) P N)]);(have Z a b(M:a<b)(L:b≤h):F (a,b)↔R (Ak (P.AB (h+1-a)) (P.AB (h+1-b))):=by change R (Ag P.AB (Ak (DA _ _ a) (DA _ _ b)))↔_;rw [GK];simp [DA,show a≤h+1 by omega,show b≤h+1 by omega]);(have S a b(M:a<b)(L:b≤h)(Y:F (a,b))(J:b=a+1):wJ:=by apply U _ ((Z a b M L).mp Y);rw [show Ak (P.AB (h+1-a)) (P.AB (h+1-b))=Ak (P.AB (h+1-b)) (P.AB (h+1-a)) by simp [Ak,fF,fC]];exact Jo (by omega) P (by omega) (by omega));simp only [D9,IK,X,tJ,Fs P w.lo w.hi w.bh];unfold Eg CM;rw [x9 K];let Q:=G9 (HH w.hi) (HG w.lo w.hi) ⟨h-w.b,by omega⟩;refine jS (b:=J5 F (Cy (HH w.hi) (HG w.lo w.hi) _ Q).AA) ?_ ?_;{exact ⟨by rintro ⟨_,⟨_,⟨e,O,rfl⟩,rfl⟩,Y⟩;exact ⟨e,O,Y⟩,by rintro ⟨e,O,Y⟩;exact ⟨_,⟨_,⟨e,O,rfl⟩,rfl⟩,Y⟩⟩};rw [T3 _ _ _ F T S];exact ⟨by rintro ⟨a,b,s,d,x⟩;exact ⟨a,b,s,d,(Z _ _ s.1 s.2.1).mp x⟩,by rintro ⟨a,b,s,d,x⟩;exact ⟨a,b,s,d,(Z _ _ s.1 s.2.1).mpr x⟩⟩
lemma Xc(X:Lq h R)(Z:∀a,a<=h->v a<2*h)(inj:∀a b,a<b->b<=h->v a≠v b):IL R v h j k↔IL R (λ i=>2*h-1-v i) h j k:=by(have Y a b(s:C8 h j k a b):R (Ak (v a) (v b))↔R (Ak (2*h-1-v a) (2*h-1-v b)):=by have x:=Z a (s.1.le.trans s.2.1);have y:=Z b s.2.1;(have V:A0 (2*h-1) (Ak (v a) (v b))=Ak (2*h-1-v a) (2*h-1-v b):=by ext<;>dsimp[A0,Ak]<;>omega);rw[<-V,X _ (Kn.mpr ⟨inj _ _ s.1 s.2.1,by omega,by omega⟩)]);exact⟨by rintro⟨a,b,s,d,x⟩;exact⟨a,b,s,d,(Y a b s).mp x⟩,by rintro⟨a,b,s,d,x⟩;exact⟨a,b,s,d,(Y a b s).mpr x⟩⟩
end AP.F5
namespace AP.F5
open AE AE.AN AE.AT AE.AL
open AE.AL.FA
open Ai Ah Ah.DC
open scoped Classical
variable{N m i n k a b:vK}{V:vK->Prop}{u v:AF}
lemma MP(D:Bl (m+1) u v)(g:BJ m i v a b)(P:i<=m):BJ m i u a b:=by obtain⟨Z,Y,X,V,U,BK,B_⟩:=g;refine⟨Z,Y,X,?_,?_,?_,?_⟩;{by_cases z:a=0;{exact .inl z};exact .inr ((D.BV _ (by lia) (by lia)).trans (V.resolve_left z))};{by_cases z:b=m+1;{exact .inl z};exact .inr ((D.BV _ (by lia) (by lia)).trans (U.resolve_left z))};{exact λ j T S=>(D.BV _ (by lia) (by lia)).trans (BK _ T S)};{exact λ j R Q=>(D.BV _ (by lia) (by lia)).trans (B_ _ R Q)}
section
variable{C:AS (N+1) V (m+1)}
def EA(C:AS (N+1) V (m+1))(u v:AF)(e:AQ):=¬BA (m+1) v e/\C4 N u (C.AH e.1) (C.AH e.2)
lemma Tu{X Y:AJ (m+1) v}(Bb:B3 X Y):D0 C u X.AA Y.AA↔J5 (EA C u v) X.AA:=by constructor;{rintro⟨e,mem,Z,h⟩;exact⟨e,mem,λ b=>Z (Y.BX e b.1 (λ f V=>b.2 f (Y.AG f V))),h⟩};{rintro⟨e,mem,Z,h⟩;exact⟨e,mem,λ y=>Z (Bb _ mem y),h⟩}
lemma LA(D:Bl (m+1) (u∘C.AH) v)(g:BJ m i v a b):B4 C u i↔C4 N u (C.AH a) (C.AH b):=by have f:=MP D g (by have:=g.AO;have:=g.right;omega);refine⟨?_,λ x=>⟨a,b,f,x⟩⟩;rintro⟨r,s,h,x⟩;obtain⟨rfl,rfl⟩:=y4 (Hw h f);exact x
lemma HO(D:Bl (m+1) (u∘C.AH) v)(g:BJ m i v a b)(Z:0< i)(Y:i< m):EA C u v (a,b)↔B4 C u i:=by exact⟨λ t=>(LA D g).mpr t.2,λ x=>⟨QV g Z Y,(LA D g).mp x⟩⟩
lemma Bn(D:Bl (m+1) (u∘C.AH) v)(X:a<b)(V:b<=m+1)(t:EA C u v (a,b)):(a=0/\v 1=zH)\/(0<a/\v a=zS):=by have Z:C4 N u (C.AH a) (C.AH b):=t.2;by_cases R:a=0;{subst a;left;refine⟨rfl,?_⟩;by_contra! h;(have Q:1<b:=by by_contra! Y;(obtain rfl:b=1:=by omega);exact t.1 (Cx.Lk (by omega) _));have U:u (C.AH 1)=zS:=(D.BV _ (by omega) (by omega)).trans (zG h);apply t.1;refine(E9 _ X V).mpr ⟨zH,by omega,?_,?_⟩;{intro Y;have x:=C.BG b (m+1) Y tW;have y:=(C.AG (m+1) tW).1;obtain⟨_,_,_,g⟩:=Z;exact(D.BV b X Y).symm.trans (g.Ew.resolve_left (by omega))};{intro j T S BK;(have P:u (C.AH j)=zS:=by by_cases e:j=1;{rwa[e]};exact O4 Z (C.BG 0 1 (by omega) (by omega)) (C.BG 1 j (by omega) (by omega)) (C.BG j b S V) U);have w:u (C.AH j)=zH:=(D.BV j T (by omega)).trans BK;grind}};{have x:=C.BG 0 a (by omega) (by omega);obtain⟨_,_,_,g⟩:=Z;exact .inr ⟨by omega,(D.BV a (by omega) (by omega)).symm.trans (g.EI.resolve_left (by omega))⟩}
lemma G0(D:Bl (m+1) (u∘C.AH) v)(X:a<b)(Y:b< m+1)(t:EA C u v (a,b)):v b=zH:=by have x:=C.BG b (m+1) Y tW;have y:=(C.AG (m+1) tW).1;have Z:C4 N u (C.AH a) (C.AH b):=t.2;obtain⟨_,_,_,g⟩:=Z;exact(D.BV b (by omega) Y).symm.trans (g.Ew.resolve_left (by omega))
lemma Sy(D:Bl (m+1) (u∘C.AH) v)(Y:a<b)(X:b<=m+1)(V:a<=1)(t:EA C u v (a,b)):B4 C u 1:=by(have y:1<b:=by by_contra! S;(obtain rfl:b=1:=by lia);(obtain rfl:a=0:=by lia);exact t.1 (Cx.Lk (by lia) _));obtain⟨r,s,g⟩:=GO v (show 1<=m by lia);(have R:a=r:=by have:=g.left;rcases Bn D Y X t with⟨z,f⟩|⟨p,f⟩;{have:=g.EI;by_contra U;(have e:r=1:=by lia);rw[e]at this;grind};{by_contra U;have:=g.BK a (by lia) V;grind});subst r;apply(LA D g).mpr;have Z:C4 N u (C.AH a) (C.AH b):=t.2;have:=g.right;have:=g.AO;rcases t7 b s with T|rfl|sb;{have:=g.B_ _ y T;have:=G0 D Y (by lia) t;grind};{exact Z};{have z:=C.BG 0 1 (by lia) (by lia);have o:=C.BG 1 s g.right g.AO;exact UA Z (C.BG a s (by lia) g.AO) (C.BG s b sb X) (by lia) ((D.BV s (by lia) (by lia)).trans (g.Ew.resolve_left (by lia)))}
end
section
variable{C:AS (2*n+1) V (2*k+1)}
lemma JB6(Z:A1 (2*n+1) u)(Y:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i):A1 (2*k+1) (u∘C.AH):=by intro i V X;have:=C.BG 0 i V X.le;have:=C.BG i (2*k+1) X tW;have:=(C.AG (2*k+1) tW).1;simp only[jM,Y _ X.le];exact Z _ (by omega) (by omega)
lemma Lw(Z:A1 (2*n+1) u)(Y:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i):AX (k+1) (AS.Br (2*k+1) (u∘C.AH)):=by(have X:2*(k+1)-1=2*k+1:=by lia);refine⟨by simp[AS.Br],by simp[AS.Br,X],?_⟩;rw[X];intro x V U;simp only[AS.Br,tH (show¬(x=0\/2*k+1<=x)by lia),tH (show¬(2*k+1-x=0\/2*k+1<=2*k+1-x)by lia)];exact JB6 Z Y _ V U
lemma XH(Y:A1 (2*n+1) u)(U:AX (k+1) v)(X:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i):Lq (k+1) (EA C u v):=by change∀e,AR (2*k+1) e->(EA C u v (A0 (2*k+1) e)↔EA C u v e);intro e Z;(have AY(e:AQ)(Z:AR (2*k+1) e)(V:EA C u v e):EA C u v (A0 (2*k+1) e):=by refine⟨(CH.Ms (by omega) U Z).not.mpr V.1,?_⟩;simp only[A0,X _ Z.2,X _ (Z.1.le.trans Z.2)];exact Ow Y V.2);exact⟨λ y=>CP Z▸AY _ (Em Z) y,AY e Z⟩
lemma Nt(Y:A1 (2*n+1) u)(V:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i)(D:Bl (2*k+1) (u∘C.AH) v){r:vK}(g:BJ (2*k) k v r (2*k+1-r))(Q:a<=k)(U:2*k+1-a<=b)(S:b<=2*k+1)(t:EA C u v (a,b)):a=r/\B4 C u k:=by have T:C4 (2*n) u (C.AH a) (C.AH b):=t.2;have strict:=C.BG a (2*k+1-a) (by omega) (by omega);(have Z:C.AH (2*k+1-a)<=C.AH b:=by rcases U.eq_or_lt with e|lt;{rw[e]};exact(C.BG _ _ lt S).le);(have X:C4 (2*n) u (C.AH a) (C.AH (2*k+1-a)):=by rw[V _ (by omega:a<=2*k+1)]at strict Z⊢;exact YM Y T (by omega) Z);(have R:a=r:=by have O:=g.left;rcases t7 a r with ar|ar|ar;{have P:u (C.AH r)=zS:=(D.BV _ (by omega) (by omega)).trans (g.EI.resolve_left (by omega));have N:=O4 X (C.BG a r ar (by omega)) (C.BG r (2*k+1-r) (by omega) (by omega)) (C.BG (2*k+1-r) (2*k+1-a) (by omega) (by omega)) P;have M:u (C.AH (2*k+1-r))=zH:=(D.BV _ (by omega) (by omega)).trans (g.Ew.resolve_left (by omega));grind};{exact ar};{have:=Bn D (by omega) S t;have:=g.BK _ ar Q;grind});exact⟨R,(LA D g).mpr (R▸X)⟩
end
end AP.F5
namespace AP.Mk
open AE AE.AL AE.AN AE.AT Ah.DC Ai F5
open scoped Classical
variable{n:vK}{V:vK->Prop}{u v:AF}
lemma Oh(v:AF):Eh v<=1:=by unfold Eh;split<;>omega
lemma O2(Z:A1 5 v):BJ 4 1 v (Eh v) (GD v):=by have Y:=Oh v;(have U:GD v=2\/GD v=3:=by unfold GD;split<;>lia);refine⟨Y,by lia,by lia,?_,?_,?_,?_⟩;{cases e:v 1<;>simp[Eh,e]};{have c:v 3=!(v 2):=Z 2 (by decide) (by decide);cases e:v 2<;>simp[GD,c,e]};{intro j X T;(have:j=1:=by lia);subst j;cases e:v 1<;>simp[Eh,e]at X⊢};{intro j S V;(have:j=2:=by lia);subst j;cases e:v 2<;>simp[GD,e]at V⊢}
lemma Lm(Z:A1 5 v):BJ 4 2 v (Ey v) (5-Ey v):=by(have r:Ey v<=2:=by have:=Oh v;unfold Ey;split<;>lia);(have c:Ey v=0\/v (Ey v)=zS:=by cases f:v 1<;>cases g:v 2<;>simp[Ey,Eh,f,g]);(have Y:∀j,Ey v<j->j<=2->v j=zH:=by intro j V U;(obtain rfl|rfl:j=1\/j=2:=by lia);all_goals cases f:v 1<;>cases g:v 2<;>simp[Ey,Eh,f,g]at V⊢);refine⟨r,by lia,by lia,c,?_,Y,?_⟩;{by_cases e:Ey v=0;{exact .inl (by lia)};{exact .inr (by rw[Z _ (by lia) (by lia),c.resolve_left e];rfl)}};{intro j T S;have X:=Z (5-j) (by lia) (by lia);rw[show 5-(5-j)=j by lia,Y (5-j) (by lia) (by lia)]at X;exact X}
lemma On(Z:A1 5 v):BJ 4 3 v (5-GD v) (5-Eh v):=KU Z (O2 Z)
variable{C:AS (2*n+1) V 5}
lemma Oz(V:A1 (2*n+1) u)(Z:A1 5 v)(U:∀i,i<=5->C.AH (5-i)=2*n+1-C.AH i)(D:Bl 5 (u∘C.AH) v){X Y:AJ 5 v}(Bb:B3 X Y):D0 C u X.AA Y.AA↔Cu v (decide (B4 C u 1)) (decide (B4 C u 2)) X.AA Y.AA:=by have f:EA C u v (first v)↔B4 C u 1:=HO D (O2 Z) (by decide) (by decide);have g:EA C u v (GB v)↔B4 C u 2:=HO D (Lm Z) (by decide) (by decide);have l:EA C u v (last v)↔B4 C u 1:=(HO D (On Z) (by decide) (by decide)).trans (Ox (C:=C) (D:=C) (i:=1) V U (by decide)).symm;rw[Tu Bb];simp only[Cu,x8];constructor;{rintro⟨⟨a,b⟩,mem,t⟩;have val:a<b/\b<=5:=X.AG _ mem;obtain⟨i,Q,P,r⟩:=WO (C:=C) (u:=u) D val.1 val.2 t.2 t.1;have T:=Ai.MP D r;(obtain rfl|rfl|rfl:i=1\/i=2\/i=3:=by omega);{have e:(a,b)=first v:=Hw T (O2 Z);rw[e]at mem t;exact .inl ⟨f.mp t,.inl mem⟩};{have e:(a,b)=GB v:=Hw T (Lm Z);rw[e]at mem t;exact .inr ⟨g.mp t,mem⟩};{have e:(a,b)=last v:=Hw T (On Z);rw[e]at mem t;exact .inl ⟨l.mp t,.inr mem⟩}};{rintro(⟨h,S|hl⟩|⟨h,R⟩);{exact⟨first v,S,f.mpr h⟩};{exact⟨last v,hl,l.mpr h⟩};{exact⟨GB v,R,g.mpr h⟩}}
lemma Gi(Y:A1 (2*n+1) u)(U:A1 5 v)(V:∀i,i<=5->C.AH (5-i)=2*n+1-C.AH i)(D:Bl 5 (u∘C.AH) v):if v 2 then B4 C u 1->B4 C u 2 else B4 C u 2->B4 C u 1:=by have a:=Oh v;split;{rename_i Z;intro X;have h:=(Ox (C:=C) (D:=C) (i:=1) Y V (by decide)).mp X;have t:=(HO D (On U) (by decide) (by decide)).mpr h;(have b:GD v=3:=by simp[GD,Z]);rw[b]at t;exact(Nt (k:=2) (C:=C) Y V D (Lm U) (a:=5-3) (b:=5-Eh v) (by lia) (by lia) (by lia) t).2};{rename_i Z;intro X;have t:=(HO D (Lm U) (by decide) (by decide)).mpr X;(have r:Ey v=Eh v:=by simp[Ey,Z]);rw[r]at t;exact Sy (C:=C) D (a:=Eh v) (b:=5-Eh v) (by lia) (by lia) a t}
lemma Bs(C:AS (2*n+1) V 5)(Z:A1 (2*n+1) u)(Y:∀i,i<=5->C.AH (5-i)=2*n+1-C.AH i):vV (Ev (D0 C u) (BZ 5 (AS.Br 5 (u∘C.AH)) zS))=2*(if B4 C u 1 then 1 else 0)+2*(if B4 C u 2 then 1 else 0):=by let v:=AS.Br 5 (u∘C.AH);let F:=decide (B4 C u 1);let G:=decide (B4 C u 2);have D:=AS.G2 5 (u∘C.AH);have X:A1 5 v:=(Lw (k:=2) (C:=C) Z Y).AZ;(have U:if v 2 then F=zS->G=zS else G=zS->F=zS:=by simpa only[F,G,x8]using Gi (C:=C) Z X Y D);have e:vV (Ev (D0 C u) (BZ 5 v zS))=vV (Ev (Cu v F G) (BZ 5 v zS)):=vY ((wF ↥(BZ 5 v zS)).subtypeEquiv (λ z=>Oz (C:=C) Z X Y D z.2.2.2));refine e.trans ?_;simpa only[F,G,x8]using JC6 (u∘C.AH) F G X U
end AP.Mk
namespace AP.F5
open AE AE.AN AE.AT AE.AL
open AE.AL.FA
open Ai Ah Ah.DC
open scoped Classical
variable{h k:vK}{P:B2 h}
def JO(u:AF)(x:vK):=(x=0/\u 1=zH)\/(0<x/\u x=zS)
structure MW(k:vK)(u:AF)(v:vK->vK):Prop where
 first:BJ (2*k) 1 u (v 0) (v 2)
 Mi:v (k+1)=2*k+1-v 0
 FQ:∀i,2<=i->i<=k+1->v 0<v i/\v i<=2*k+1
 K6:∀i,1<=i->i<k+1->v i<v (k+1)/\¬JO u (v i)
lemma HC{x y:vK}(Z:x<y):Ak x y=(x,y):=y2 (fG Z.le) (fE Z.le)
lemma S3{x y:vK}(Z:x<y):Ak y x=(x,y):=y2 (fH Z.le) (fD Z.le)
lemma Mh(Z:3<=h)(P:B2 h):P.AB h=2*h-1-P.AB 0:=by simpa using P.F0 0 (by omega)
lemma MZ(Z:3<=h)(P:B2 h):P.AB (h+1)=2*h-1-P.AB 1:=by simpa only[xS 1 h]using P.F0 1 (by omega)
lemma Rp(Z:3<=h)(Y:P.AB 0<P.AB 1)(X:P.AB 1<h){i:vK}(V:2<=i)(U:i<h)(val:P.AB i<P.AB h):P.AW (P.AB i)=P.AW (P.AB 1):=by have Av:=(P.Eo (a:=0) (b:=i) (x:=1) (y:=h) (by lia) (by lia) (by lia) (by lia)).mp (yO ⟨by lia,by lia,U⟩);have:=(Hq Z P Y X).1 i V (by lia);have:=P.AO h (by lia);rw[Ff _ (by lia) (by lia) (by lia) (by lia)]at Av;grind
lemma WX(V:3<=h)(Y:P.AB 0<P.AB 1)(U:P.AB 1<h)(Z:1<P.AB 1)(X:P.AW (P.AB 1)=zH):¬JO P.AW (P.AB 0):=by have b:=Jo V P (by decide:1=0+1) (by lia);rw[HC Y]at b;obtain⟨s,L,R,f⟩:=(E9 _ Y (by lia:P.AB 1<=2*h-1)).mp b;have:=R (by lia);rintro(⟨z,v⟩|⟨p,v⟩);{have:=f 1 (by lia) Z;grind};{have:=L p;grind}
lemma Yw(Y:3<=h)(X:P.AB 0<P.AB 1)(V:P.AB 1<h)(Z:P.AW (P.AB 1)=zS){i:vK}(U:2<=i)(S:i<=h+1)(lt:P.AB i<2*h-1-P.AB 1):P.AW (P.AB i)=zS:=by have:=Mh Y P;have:=MZ Y P;(have T:i<h:=by by_contra R;rcases(show i=h\/i=h+1 by omega)with rfl|rfl<;>omega);exact(Rp Y X V U T (by omega)).trans Z
lemma Ll(Z:3<=h)(X:P.AB 0<P.AB 1)(p:P.AB 1=1){i:vK}(V:2<=i)(U:i<h):1<P.AB i/\P.AB i<2*h-1-1/\P.AW (P.AB i)=P.AW 1:=by(have T:P.AB 1<h:=by lia);have:=(Hq Z P X T).1 i V (by lia);have:=Mh Z P;have:=MZ Z P;have:=P.AO i (by lia);have S:P.AB i≠P.AB h:=λ Y=>U.ne (P.inj _ _ (by lia) (by lia) Y);have R:P.AB i≠P.AB (h+1):=λ Y=>(show i≠h+1 by lia) (P.inj _ _ (by lia) (by lia) Y);exact⟨by lia,by lia,(Rp Z X T V U (by lia)).trans (x5 _ p)⟩
section
variable{Q:B2 (k+1)}
lemma X4(O:3<=k)(T:Q.AB 0<Q.AB 1)(p:Q.AB 1=1)(Z:Q.AW (Q.AB 1)=zH):MW k Q.AW Q.AB:=by(have Y:3<=k+1:=by omega);(have z:Q.AB 0=0:=by omega);have N:=Mh Y Q;(have X:Q.AW 1=zH:=by rwa[p]at Z);obtain⟨a,b,c⟩:=Ll Y T p (show 2<=2 by omega) (by omega);constructor;{rw[z];refine⟨by omega,a,by omega,.inl rfl,.inr (c.trans X),?_,?_⟩;{intro i V U;rwa[show i=1 by omega]};{intro i V U;have P:=Jo Y Q (by decide:2=1+1) (by omega);rw[p,HC a]at P;obtain⟨s,L,R,f⟩:=(E9 _ a (by omega:Q.AB 2<=2*(k+1)-1)).mp P;have:=L (by omega);have:=f i V U;grind}};{omega};{intro i V U;have:=(Hq Y Q T (by omega)).1 i V (by omega);have:=Q.AO i (by omega);omega};{intro i V U;by_cases S:i=1;{rw[S,p];exact⟨by omega,by simp[JO,X]⟩};obtain⟨l,r,v⟩:=Ll Y T p (by omega:2<=i) U;exact⟨by omega,by unfold JO;grind⟩}
lemma X5(J:3<=k)(X:AX (k+1) Q.AW)(O:Q.AB 0<Q.AB 1)(p:Q.AB 1=1)(V:Q.AW (Q.AB 1)=zS):MW k Q.AW (λ i=>2*(k+1)-1-Q.AB ((k+1)+1-i)):=by(have U:3<=k+1:=by omega);(have z:Q.AB 0=0:=by omega);have H:=Mh U Q;have last:=MZ U Q;(have Y:Q.AW 1=zS:=by rwa[p]at V);let v:=λ i=>2*(k+1)-1-Q.AB ((k+1)+1-i);(have M:v 0=1:=by dsimp[v];omega);(have K:v 1=0:=by dsimp[v];omega);(have G:v (k+1)=2*k:=by dsimp[v];rw[show k+1+1-(k+1)=1 by omega];omega);(have Z(i)(S:2<=i)(T:i<k+1):1<v i/\v i<2*k/\Q.AW (v i)=zH:=by obtain⟨l,r,c⟩:=Ll U O p (by omega:2<=k+1+1-i) (by omega);dsimp[v];rw[X.AZ _ (by omega) (by omega),c,Y];exact⟨by omega,by omega,rfl⟩);change MW k Q.AW v;constructor;{obtain⟨a,b,c⟩:=Z 2 tW (by omega);rw[M];refine⟨tW,a,by omega,.inr Y,.inr c,by intros;omega,?_⟩;intro i S T;have N:=Jo U Q (rfl:k+1=k+1) (by omega);obtain⟨l,r,f⟩:=Ll U O p (by omega:2<=k) (by omega);(have lt:Q.AB k<Q.AB (k+1):=by omega);rw[HC lt]at N;obtain⟨s,L,R,g⟩:=(E9 _ lt (by omega:Q.AB (k+1)<=2*(k+1)-1)).mp N;have:=L (by omega);(have F:v 2=2*(k+1)-1-Q.AB k:=by dsimp[v];rw[show k+1+1-2=k by omega]);have y:=g (2*(k+1)-1-i) (by omega) (by omega);rw[X.AZ i (by omega) (by omega)]at y;grind};{omega};{intro i S T;rcases T.eq_or_lt with e|lt;{rw[e];omega};have:=Z i S lt;omega};{intro i S T;by_cases P:i=1;{rw[P,K];exact⟨by omega,by simp[JO,Y]⟩};obtain⟨l,r,c⟩:=Z i (by omega) T;exact⟨by omega,by unfold JO;grind⟩}
end
end AP.F5
namespace AP.F5
open AE AE.AN AE.AT AE.AL
open AE.AL.FA
open Ai Ah Ah.DC
open scoped Classical
variable{n k r:vK}{V:vK->Prop}{u v:AF}{C:AS (2*n+1) V (2*k+1)}{P:B2 (k+1)}
lemma RL(N:3<=k)(V:A1 (2*n+1) u)(T:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i)(D:Bl (2*k+1) (u∘C.AH) v)(g:BJ (2*k) k v r (2*k+1-r)){z:vK->vK}(Z:MW k v z){j l:vK}(M:2<=j)(L:j<k+1)(P:l=2\/j=2/\l=k+1):IL (EA C u v) z (k+1) j l↔if l=2 then B4 C u 1 else 1=max 1 r/\B4 C u k:=by have left:=Z.first.left;have Mi:=Z.Mi;constructor;{rintro⟨a,b,Y,S,t⟩;have O:=Y.2.1;(have U:a=0\/b=k+1:=by unfold C8 BB at Y;omega);by_cases B1:a=0;{subst a;obtain⟨lt,R⟩:=Z.FQ b (by omega) O;rw[HC lt]at t;split_ifs with DT;{exact Sy D lt R left t};(have e:b=k+1:=by unfold C8 BB at Y;omega);subst b;obtain⟨Q,y⟩:=Nt V T D g (by omega) Mi.ge R t;exact⟨by omega,y⟩};{obtain rfl:=U.resolve_left B1;obtain⟨lt,X⟩:=Z.K6 a (by omega) (by omega);rw[HC lt]at t;exact wK (X (Bn D lt (by omega) t))}};{split_ifs with DT;{intro f;refine⟨0,2,by unfold C8 BB;omega,by omega,?_⟩;rw[HC (Z.FQ 2 (by omega) (by omega)).1];exact(HO D Z.first (by omega) (by omega)).mpr f};rintro⟨CG,y⟩;(have Q:z 0=r:=by rcases t7 (z 0) r with l|e|l;{have:=Z.first.BK r l (by omega);have:=g.EI.resolve_left (by omega);grind};{exact e};{have:=g.BK _ l (by omega);have:=Z.first.EI.resolve_left (by omega);grind});refine⟨0,k+1,by unfold C8 BB;omega,by omega,?_⟩;rw[HC (Z.FQ _ (by omega) tW).1,Mi,Q];exact(HO D g (by omega) (by omega)).mpr y}
lemma Yy(S:3<=k)(D:Bl (2*k+1) (u∘C.AH) P.AW)(V:P.AB 0<P.AB 1)(U:P.AB 1<k+1)(X:1<P.AB 1)(Y:P.AW (P.AB 1)=zH):¬IL (EA C u P.AW) P.AB (k+1) k 2:=by rintro⟨a,b,Z,T,t⟩;have R:=Z.2.1;(have B1:a=0:=by unfold C8 BB at Z;lia);subst a;have:=(Hq (by lia) P V U).1 b (by lia) (by lia);have:=P.AO b (by lia);(have lt:P.AB 0<P.AB b:=by lia);rw[HC lt]at t;exact WX (by lia) V U X Y (Bn D lt (by lia) t)
lemma ZW(N:3<=k)(Z:A1 (2*n+1) u)(V:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i)(D:Bl (2*k+1) (u∘C.AH) P.AW)(T:P.AB 0<P.AB 1)(S:P.AB 1<k+1)(O:1<P.AB 1)(Y:P.AW (P.AB 1)=zS)(g:BJ (2*k) k P.AW r (2*k+1-r)):IL (EA C u P.AW) (λ i=>P.AB (k+1+1-i)) (k+1) 2 (k+1)↔P.AB 1=max 1 r/\B4 C u k:=by constructor;{rintro⟨a,b,X,R,t⟩;(have Q:b=k+1:=by unfold C8 BB at X;omega);subst b;dsimp only at t;rw[show k+1+1-(k+1)=1 by omega]at t;have lt:=(Hq (by omega) P T S).1 (k+1+1-a) (by omega) (by omega);rw[S3 lt]at t;have:=P.AO (k+1+1-a) (by omega);(have U:2*k+1-P.AB 1<=P.AB (k+1+1-a):=by by_contra! EB;have:=G0 D lt (by omega) t;have:=Yw (by omega) T S Y (by omega:2<=k+1+1-a) (by omega) (by omega);grind);obtain⟨e,y⟩:=Nt Z V D g (by omega) U (by omega) t;exact⟨by omega,y⟩};{rintro⟨e,y⟩;refine⟨0,k+1,by unfold C8 BB;omega,by omega,?_⟩;dsimp only;rw[yD,show k+1+1-(k+1)=1 by omega,MZ (by omega),show 2*(k+1)-1=2*k+1 by omega,show P.AB 1=r by omega,S3 (by omega)];exact(HO D g (by omega) (by omega)).mpr y}
lemma JBA(R:3<=k)(Z:A1 (2*n+1) u)(X:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i)(D:Bl (2*k+1) (u∘C.AH) P.AW)(V:AX (k+1) P.AW)(Q:P.AB 0<P.AB 1)(N:P.AB 1<k+1)(g:BJ (2*k) k P.AW r (2*k+1-r))(w:Du (k+1) (P.AB 1)):D0 C u (D9 P w).1.1.AA (D9 P w).2.1.AA↔Fb (B4 C u 1) (B4 C u k) (max 1 r) (P.AW (P.AB 1)) w:=by have Bb:=(J2 (by omega) P V Q N w).1.2.2;have U:=XH Z V X;have O(e)(L:EA C u P.AW e):=L.1;rw[Tu Bb];have:=w.Fq;have:=w.M7;have:=w.lo;have:=w.hi;unfold Fb Gf;cases flag:P.AW (P.AB 1);{rw[JAZ P w flag U O];by_cases Y:P.AB 1=1;{(have T:Bj (k+1) w.j w.a=2\/w.j=2/\Bj (k+1) w.j w.a=k+1:=by unfold Bj;split_ifs<;>omega);rw[RL R Z X D g (X4 R Q Y flag) w.lo w.hi T];simp only[zI,tG];unfold Bj;split_ifs<;>first|rfl|omega|simp only[Y]};{(have j:w.j=k:=by omega);(have a:w.a=0:=by omega);rw[j,a,show Bj (k+1) k 0=2 by unfold Bj;split<;>omega];have S:=Yy R D Q N (by omega) flag;(have ne:P.AB 1≠max 1 r:=by intro M;(have e:r=P.AB 1:=by omega);have K:=g.EI.resolve_left (by omega);rw[e]at K;grind);simp[Y,S,ne]}};{rw[Zi P w flag U O];by_cases Y:P.AB 1=1;{rw[Xc U (λ i J=>P.AO _ (by omega)) (λ a b H G M=>(show k+1+1-a≠k+1+1-b by omega) (P.inj _ _ (by omega) (by omega) M))];(have T:Bj (k+1) (k+1+1-w.j) (k+1-w.b)=2\/k+1+1-w.j=2/\Bj (k+1) (k+1+1-w.j) (k+1-w.b)=k+1:=by unfold Bj;split_ifs<;>omega);rw[RL R Z X D g (X5 R V Q Y flag) (by omega) (by omega) T];simp only[tJ];unfold Bj;split_ifs<;>first|rfl|omega|simp only[Y]};{(have j:k+1+1-w.j=2:=by omega);(have b:k+1-w.b=1:=by omega);rw[j,b,show Bj (k+1) 2 1=k+1 by unfold Bj;split<;>omega,tH (by tauto:¬(P.AB 1=1/\_))];exact ZW R Z X D Q N (by omega) flag g}}
lemma XR(U:3<=k)(C:AS (2*n+1) V (2*k+1))(Z:A1 (2*n+1) u)(X:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i):vV (Ev (D0 C u) (BZ (2*k+1) (AS.Br (2*k+1) (u∘C.AH)) zS))=k*(if B4 C u 1 then 1 else 0)+(if B4 C u k then 1 else 0):=by let v:=AS.Br (2*k+1) (u∘C.AH);have Y:=Lw Z X;obtain⟨r,t,g⟩:=GO v (show k<=2*k by lia);have f:=KU (show A1 (2*k+1) v from Y.AZ) g;rw[show 2*k-k=k by lia]at f;obtain⟨_,T⟩:=y4 (Hw g f);have O:=g.left;rw[T]at g;refine Bs U Y _ _ (max 1 r) (by lia) (by lia) _ ?_;intro Q A_ S R w;(have P:AX (k+1) Q.AW:=by rw[A_];exact Y);have a:Q.AW=v:=A_;(have D:Bl (2*k+1) (u∘C.AH) Q.AW:=by rw[a];exact AS.G2 _ _);exact JBA U Z X D P S R (by rw[a];exact g) w
end AP.F5
namespace AP.Ai
open AE AE.AN AE.AT AE.AL AE.AL.CH
open CE F5 Finset
open scoped Classical
noncomputable section
namespace Af
variable{n k N l:vK}{u:AF}
def HJ(D:Af N l u):Prop:=D.Ef/\jG D.BN=1
abbrev DK(n k:vK)(u:AF):=↥(xI (HJ (N:=2*n) (l:=2*k-1) (u:=u)))
lemma WQ(Z:A1 (N+1) u)(d:wL (N+2))(D:Af N l u):(EQ (E4 (N+1) u) d D).HJ↔D.HJ:=by unfold HJ;rw[Nr,Sj _ _ _ Z]
lemma L1(D:DK n k u):xK D.1.BN/\yN D.1.BN:=v0.mp ((vZ).trans D.2.2)
lemma O5(D:DK n k u)(s:D.1.BN)(t:D.1.Bw):4<=D.1.BY t↔t=s.1:=⟨λ h=>x5 xM ((L1 D).1.elim ⟨t,h⟩ s),λ e=>e.symm▸s.2⟩
lemma R2(D:DK n k u)(s:D.1.BN):D.1.BY s.1=2*k+2:=by have h:=D.1.Cl;rw[jA s.1 (k0 s.1) (λ t _ ne=>by have:=(O5 D s t).not.mpr ne;omega)]at h;have:=s.2;by_cases Z:k=0<;>omega
def Iu(D:DK n k u)(s:D.1.BN):=FM D.1 s.1 (R2 D s)
def EY(D:DK n k u)(i:vK):vK:=∑s:D.1.BN,if B4 (Iu D s) u i then 1 else 0
lemma Tj(D:DK n k u)(s:D.1.BN)(i:vK):EY D i=if B4 (Iu D s) u i then 1 else 0:=by unfold EY;rw[jA s (k0 s) (λ t _ ne=>wK (ne ((L1 D).1.elim t s)))]
lemma Sn(Z:A1 (2*n+1) u){i}(Y:0< i)(X:i<2*k):letI:=jH (DK n k u);(2*n+2)*(∑D:DK n k u,EY D i)=(2*k+2)*(∑D:DK n k u,jG D.1.BN):=PN HJ (WQ Z) (R2 (k:=k)) Y X
def Ga(k:vK):=if k=1 then 0 else if k=2 then 2 else 1
lemma Zr(Z:1<=k):BI k+1-k=k+Ga k:=by unfold BI Ay Ga;split_ifs<;>omega
section
variable{V:vK->Prop}(X:1<=k)(C:AS (2*n+1) V (2*k+1))(Z:A1 (2*n+1) u)(Y:∀i,i<=2*k+1->C.AH (2*k+1-i)=2*n+1-C.AH i)
include X Z Y
lemma Z2:(BZ (2*k+1) (AS.Br (2*k+1) (u∘C.AH)) zS).ncard=BI k:=by have V:=Lw Z Y;rcases X.eq_or_lt with e|X;{subst k;exact Sk V};rcases(show 2<=k from X).eq_or_lt with e|big;{subst k;exact R8 V};rw[Sz big V,BI,Ay,tH (by omega),tH (by omega),xW]
lemma Ye:
    {z | z∈BZ (2*k+1) (AS.Br (2*k+1) (u ∘ C.AH)) zS∧
      D0 C u z.1.1.AA z.2.1.AA}.ncard=
      k*(if B4 C u 1 then 1 else 0) + Ga k*(if B4 C u k then 1 else 0):=by
  rcases X.eq_or_lt with e|X
  · subst k
    let v:=AS.Br 3 (u ∘ C.AH)
    have V:AX 2 v:=Lw Z Y
    let E:A9 3 v zS ≃ A9 3 v zH:=wG
      (λ T => by
        constructor
        · intro _ h; cases h
        · intro _ _ e U
          exact Q5 V T e.1 e.2 U)
    refine z7 (b:={z | z∈BZ 3 v zH∧D0 C u z.1.1.AA z.2.1.AA}.ncard) ?_ ?_
    · apply xG
      refine (E.prodCongr E).subtypeEquiv ?_
      intro z
      exact xY (xY E.injective.ne_iff.symm
        (xY (AP.C6 (r:=B8) (s:=B8) E
          (λ _ _ => jR) z.1 z.2) jR)) jR
    refine z7 (Sg (AS.G2 _ _) zH (D0 C u)).symm ?_
    have h:=Ai.Il (k:=1) (by decide) C u
    simp only [Ga,CE.Ay,tJ,zero_mul,one_mul,xW] at h ⊢
    exact qI (by decide:0<2) (h.trans (two_mul _).symm)
  refine z7 (b:=vV (Ev (D0 C u) (BZ (2*k+1)
    (AS.Br (2*k+1) (u ∘ C.AH)) zS))) ?_ ?_
  · apply vY
    exact { toFun:=λ z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
            invFun:=λ z => ⟨z.1.1,z.1.2,z.2⟩
            left_inv:=λ _ => rfl,right_inv:=λ _ => rfl }
  rcases (show 2≤k from X).eq_or_lt with e|big
  · subst k
    exact Mk.Bs C Z Y
  rw [Ga,tH (by omega:k≠1),tH (by omega:k≠2),one_mul]
  exact XR big C Z Y
end
abbrev MT(D:Af (2*n) l u):xA (D.SF×D.SF):={z|z∈D.D5/\CR z.1.1.1 z.2.1.1}
lemma Xf(V:1<=k)(Z:A1 (2*n+1) u)(X:∀D:DK n k u,D.1.D5.ncard=BI k)(BS:∀D:DK n k u,D.1.MT.ncard=k*EY D 1+Ga k*EY D k):letI:=jH (DK n k u);(2*n+2)*(BI k*∑D:DK n k u,D.1.MT.ncard)=(BI k+1-k)*(2*k+2)*∑D:DK n k u,D.1.D5.ncard:=by let:=jH (DK n k u);let S:=∑D:DK n k u,jG D.1.BN;(have DT:(∑D:DK n k u,D.1.D5.ncard)=BI k*S:=by dsimp only[S];rw[k1];apply k8 rfl;intro D _;rw[X,D.2.2,fN]);(have Y:(2*n+2)*(∑D:DK n k u,D.1.MT.ncard)=(k+Ga k)*((2*k+2)*S):=by rw[k8 rfl (λ D _=>BS D),k7,<-k1,<-k1,fI,fM (2*n+2) k,fM (2*n+2) (Ga k),Sn Z (by omega) (by omega),Sn Z (by omega) (by omega),<-xT]);rw[fM,Y,DT,Zr V];ring
lemma RB(P:1<=k)(Z:AX (n+1) u)(D:Af (2*n) (2*k-1) u)(V:D.Ef)(z)(S:z∈D.D5):D.HJ:=by obtain⟨s,U,Q⟩:=D.Rg V Z z.1 z.2 S.1 S.2 (by omega);(have T:D.AZ V Z s=s:=by split at Q<;>first|assumption|omega);(have Y:∀t,4<=D.BY t↔t=s:=by simpa only[T,or_self]using U);let R:D.BN:=⟨s,(Y s).mpr rfl⟩;have X(t:D.BN):t=R:=xL ((Y t.1).mp t.2);exact⟨V,Nat.card_eq_fintype_card.symm.trans (v0.mpr ⟨⟨λ x y=>(X x).trans (X y).symm⟩,⟨R⟩⟩)⟩
lemma LO(Z:AX (n+1) u)(D:DK n k u)(s:D.1.BN):D.1.AZ D.2.1 Z s.1=s.1:=by apply(O5 D s _).mp;rw[D.1.Ib];exact s.2
lemma Qb(Z:AX (n+1) u)(D:DK n k u)(s:D.1.BN):∀t,4<=D.1.BY t↔t=s.1\/t=D.1.AZ D.2.1 Z s.1:=by simpa only[LO Z D s,or_self]using O5 D s
lemma Rl(Z:AX (n+1) u)(D:DK n k u)(s:D.1.BN):∀i,i<=2*k+1->(Iu D s).AH (2*k+1-i)=2*n+1-(Iu D s).AH i:=by apply AS.Hj;intro x Y h;have m:=(D.1.Jk D.2.1 Z s.1 Y).mpr h;rwa[LO Z D s]at m
lemma Zs(Y:1<=k)(Z:AX (n+1) u)(X:∀D:DK n k u,D.1.D5.ncard=BI k)(BS:∀D:DK n k u,D.1.MT.ncard=k*EY D 1+Ga k*EY D k):(2*n+2)*(BI k*vV {p:Be.B7 n u (2*k-1)//CR p.1.1.1 p.1.2.1})=(BI k+1-k)*(2*k+2)*vV (Be.B7 n u (2*k-1)):=by rw[Qu HJ (RB Y Z),TP HJ (RB Y Z)];exact Xf Y Z.AZ X BS
end Af
end
end AP.Ai
namespace AP.Ai
open AE AE.AN AE.AL CE AP.Ai.Af
open scoped Classical
lemma Xe{n k:vK}{u:AF}(Y:1<=k)(Z:AX (n+1) u):(2*n+2)*(BI k*vV {p:Be.B7 n u (2*k-1)//CR p.1.1.1 p.1.2.1})=(BI k+1-k)*(2*k+2)*vV (Be.B7 n u (2*k-1)):=by apply Zs Y Z;{intro D;obtain⟨s⟩:=(L1 D).2;have X:zS=zS↔D.1.AZ D.2.1 Z s.1=s.1:=tN rfl (LO Z D s);exact(D.1.TN D.2.1 Z s.1 (Qb Z D s) X (Iu D s)).trans (Z2 Y _ Z.AZ (Rl Z D s))};{intro D;obtain⟨s⟩:=(L1 D).2;have X:zS=zS↔D.1.AZ D.2.1 Z s.1=s.1:=tN rfl (LO Z D s);rw[Tj D s,Tj D s];exact(D.1.SG D.2.1 Z s.1 (Qb Z D s) X (Iu D s)).trans (Ye Y _ Z.AZ (Rl Z D s))}
end AP.Ai
namespace AP.Ai
open AE AE.AL AE.AN AE.AT Ah.DC Be CE
variable{N n k a b:vK}{u v:AF}
lemma Tl(D:Bl (N+1) u v)(h:C4 N u a b):C4 N v a b:=by obtain⟨i,Z,Y,g⟩:=h;obtain⟨X,V,U,c,d,l,r⟩:=g;refine⟨i,Z,Y,X,V,U,?_,?_,?_,?_⟩;{by_cases z:a=0;{exact .inl z};{exact .inr ((D.BV _ (by lia) (by lia)).symm.trans (c.resolve_left z))}};{by_cases z:b=N+1;{exact .inl z};{exact .inr ((D.BV _ (by lia) (by lia)).symm.trans (d.resolve_left z))}};{intro j T S;rw[<-D.BV j (by lia) (by lia),l j T S]};{intro j R Q;rw[<-D.BV j (by lia) (by lia),r j R Q]}
lemma YC(D:Bl (N+1) u v):C4 N u a b↔C4 N v a b:=⟨Tl D,Tl ⟨λ i l r=>(D.BV i l r).symm⟩⟩
lemma RV (P:A1 (2*n+1) u)(s:vK)(Q:vK→vK→Prop)(h:∀v,AX (n+1) v→Q (vV {p:B7 n v s //CR p.1.1.1 p.1.2.1}) (vV (B7 n v s))):Q (vV {p:B7 n u s //CR p.1.1.1 p.1.2.1}) (vV (B7 n u s)):=by let v (i:vK):=if 0 < i∧i<2*n+1 then u i else zH;(have V:AX (n+1) v:=by(have S:2*(n+1)-1=2*n+1:=by omega);refine ⟨by simp [v],by simp [v,S],?_⟩;intro i R U;rw [S] at U ⊢;simp only [v,tI (zA R U),tI (by omega:0<2*n+1-i∧2*n+1-i<2*n+1)];exact P i R U);have D:Bl (2*n+1) u v:=⟨λ i l r=>(tI ⟨l,r⟩).symm⟩;let E:Bu (2*n+1) u ≃ Bu (2*n+1) v:=D.BH.subtypeEquiv λ _=>jR;have T (X Y:Bu (2*n+1) u):GF X Y↔GF (E X) (E Y):=D.Db _ _;(have Z (X:Bu (2*n+1) u):AK (E X).1=AK X.1:=by ext e;rw [Ao,Ao];rfl);let e:B7 n u s ≃ B7 n v s:=(E.prodCongr E).subtypeEquiv λ p=>xY (AP.C6 E T p.1 p.2) (by change (_=s)↔((AK (E p.1).1 \ AK (E p.2).1).card=s);rw [Z,Z]);(let w:{p:B7 n u s //CR p.1.1.1 p.1.2.1} ≃{p:B7 n v s //CR p.1.1.1 p.1.2.1}:=e.subtypeEquiv λ p=>by unfold CR;simp only [YC D];rfl);rw [vY w,vY e];exact h v V
lemma XY(Z:A1 (2*n+1) u)(h:∀v,AX (n+1) v->(2*n+2)*vV {p:B7 n v (2*k)//CR p.1.1.1 p.1.2.1}=(k+3)*vV (B7 n v (2*k))):(2*n+2)*vV {p:B7 n u (2*k)//CR p.1.1.1 p.1.2.1}=(k+3)*vV (B7 n u (2*k)):=RV Z (2*k) (λ x y=>(2*n+2)*x=(k+3)*y) h
lemma YY(Z:A1 (2*n+1) u)(h:∀v,AX (n+1) v->(2*n+2)*(BI k*vV {p:B7 n v (2*k-1)//CR p.1.1.1 p.1.2.1})=(BI k+1-k)*(2*k+2)*vV (B7 n v (2*k-1))):(2*n+2)*(BI k*vV {p:B7 n u (2*k-1)//CR p.1.1.1 p.1.2.1})=(BI k+1-k)*(2*k+2)*vV (B7 n u (2*k-1)):=RV Z (2*k-1) (λ x y=>(2*n+2)*(BI k*x)=(BI k+1-k)*(2*k+2)*y) h
end AP.Ai
open AP AP.Ai AP.Ah OMA.S_oeis_a344717 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344717.main :=by apply VG;{intro n T c V Y k Z U;apply VU V Y Z U.le;{intro N v lt;rw[tI (by omega)];apply W2 Z lt;rw[JCS N v Z];exact VZ Z};{intro m v lt X;apply Xt Z X;rw[UP X (by omega)];exact XY X (λ _ a=>Wk Z a)}};{intro n T c V Y k Z U;apply Vg V Y Z U;intro m v le X;rw[tI le];apply Zt Z le X;rw[UP X (by omega)];exact YY X (λ _ a=>Xe Z a)}
end
