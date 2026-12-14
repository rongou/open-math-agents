import FormalConjectures.ErdosProblems.«104»
/-! Three-rich unit circles, Erdős 104 -/
lemma xF{p q:Prop}(h:p)(f:p->q:=by intro u;exact_mod_cast u):q:=f h
lemma xJ{p q:Prop}(h:p)(f:p->q:=by intro u;simpa using u):q:=f h
lemma xK{p q:Prop}(h:p)(f:p->q:=by intro u;linarith only[u]):q:=f h
lemma xS{p q:Prop}(h:p)(f:p->q:=by intro u;grind):q:=f h
lemma zG{p:Prop}(h:p:=by bound):p:=h
lemma zP{p:Prop}(h:p:=by grind):p:=h
lemma zR{p:Prop}(h:p:=by positivity):p:=h
lemma zO{p:Prop}(h:p:=by ring):p:=h
lemma zB{p:Prop}(h:p:=by simp):p:=h
lemma zW{p:Prop}(h:p:=by fun_prop):p:=h
lemma zb{p:Prop}(h:p:=by order):p:=h
lemma zA{p:Prop}(h:p:=by norm_num):p:=h
lemma zQ{p:Prop}(h:p:=by aesop):p:=h
lemma zX{p:Prop}(h:p:=by omega):p:=h
lemma ze{p:Prop}(h:p:=by simp_all):p:=h
lemma zD{p:Prop}(h:p:=by linarith):p:=h
lemma zg{p:Prop}(h:p:=by nlinarith):p:=h
section
variable{α:Type*}{f:Filter α}{p q r s t:α->Prop}
abbrev f1 (a:∀ᶠ i in f,p i)h:=(a.mono h:∀ᶠ i in f,t i)
lemma f2(a:∀ᶠ i in f,p i)(b:∀ᶠ i in f,q i)(h:∀i,p i->q i->t i):∀ᶠ i in f,t i:=(a.and b).mono zP
abbrev f3 a (b:∀ᶠ i in f,q i)(c:∀ᶠ i in f,r i)(h:∀i,p i->q i->r i->t i):=(f2 a (b.and c) λi u v=>h i u v.1 v.2:∀ᶠ i in f,t i)
abbrev f4 a b (c:∀ᶠ i in f,r i)(d:∀ᶠ i in f,s i)(h:∀i,p i->q i->r i->s i->t i):=f3 a b (c.and d) λi u v w=>h i u v w.1 w.2
end
noncomputable section
alias Filter.Eventually.ah:=Filter.Eventually.exists
alias Filter.Tendsto.ai:=Filter.Tendsto.const_div_atTop
alias Finset.al:=Finset.eq_empty_or_nonempty
alias LinearMap.an:=LinearMap.continuous_of_finiteDimensional
alias Finset.aq:=Finset.exists_max_image
alias Or.au:=Or.resolve_left
alias Filter.Tendsto.ay:=Filter.Tendsto.fst_nhds
alias Continuous.aE:=Continuous.continuousAt
alias Continuous.aI:=Continuous.tendsto
alias Filter.Tendsto.aK:=Filter.Tendsto.congr'
alias Filter.Tendsto.aO:=Filter.Tendsto.snd_nhds
alias Finset.aS:=Finset.exists_min_image
alias Filter.Tendsto.a0:=Filter.Tendsto.prodMk_nhds
alias Filter.Tendsto.a1:=Filter.Tendsto.mono_left
alias Submodule.a2:=Submodule.closed_of_finiteDimensional
alias Function.Commute.a3:=Function.Commute.iterate_left
alias Filter.Eventually.a4:=Filter.Eventually.and
alias Real.a5:=Real.norm_eq_abs
alias Finset.a6:=Finset.finite_toSet
alias HasDerivAt.a7:=HasDerivAt.comp_sub_const
alias IsOpen.a8:=IsOpen.eventually_mem
alias LT.lt.a9:=LT.lt.ne'
alias Or.bf:=Or.resolve_right
alias IsCompact.bh:=IsCompact.ultrafilter_le_nhds'
alias Exists.bl:=Exists.choose_spec
alias IsAlgebraic.bn:=IsAlgebraic.isIntegral
alias Filter.Tendsto.bo:=Filter.Tendsto.sub
alias Eq.bt:=Eq.trans_ne
alias Or.bD:=Or.elim
open _root_ renaming Finset->bJ,dist_triangle_right->bK,sub_nonneg->bR,norm_add_le->bW,smul_inv_smul₀->b1,inv_mul_le_iff₀->b2,inv_pos->b3,ProperSpace->b4,NormedSpace->b5,DecidableEq->b6,add_zero->b7,CompleteSpace->b8,TopologicalSpace->b9,ContDiffAt->ca,Polynomial->cw,ContinuousAt->cy,Set->cz,MvPolynomial->cC,funext->cK,Fintype->cP,map_mul->cU,dist_nonneg->cY,max_le->c0,mem_nhds_prod_iff->c1,Continuous->c2,IsOpen->c3,nhdsWithin_le_nhds->c4,self_mem_nhdsWithin->c5,Fin->c6,Submodule->c7,funext_iff->c8,pow_zero->c9,if_false->da,if_true->dg,Nonempty->dk,pos_of_mul_pos_left->dn,mul_lt_mul_of_pos_right->dq,Field->ds,Filter->dA,one_pow->dC,CharZero->dF,IsAlgClosed->dO,Countable->dW,isAlgebraic_natCast->d3,eq_div_iff->d5,TrivSqZeroExt->d6,exists_isTranscendenceBasis->d7,nonZeroDivisors->d8,Derivation->d9,AlgebraicIndependent->ea,minpoly->eb,sub_eq_zero->ek,add_assoc->ew,algebraicClosure->ey,Subfield->eA,mem_algebraicClosure_iff->eB,Uncountable->eG,Subring->eH,smul_zero->eN,map_zero->eW,map_sum->eY,map_add->eZ,one_add_one_eq_two->e3,map_ofNat->e4,map_ne_zero->e5,neg_ne_zero->e6,map_neg->e7,mul_eq_zero->e8,Algebra->e9,transcendental_iff_injective->fb,IsFractionRing->fk,div_ne_zero->fo,pow_add->fp,inv_pow->fC,left_ne_zero_of_mul_eq_one->fE,map_inv₀->fF,two_mul->fI,neg_neg->fN,zero_sub->fS,IsCompact->fT,T2Space->fX,sub_lt_self->fY,exists_lt_of_lt_csSup->fZ,abs_le->f0,lt_min->f5,exists_nat_one_div_lt->f6,sub_le_iff_le_add->f7,ContinuousOn->f8,intermediate_value_Icc->f9,add_le_add_right->gd,add_sub_add_comm->gj,not_lt->gk,zero_lt_one->gr,abs_eq_zero->gv,abs_neg->gy,neg_div->gG,hasDerivAt_id'->gH,sub_le_self->gK,Bool->gM,neg_le_abs->gP,add_div->gR,div_le_self->gS,abs_pos->gU,abs_abs_sub_abs_le_abs_sub->gW,if_pos->gX,decide_eq_false->g1,neg_sub->g2,exists_nat_gt->g3,mul_min_of_nonneg->g4,abs_nonpos_iff->g5,zero_pow->g6,tendsto_pi_nhds->g7,continuous_snd->g8,continuous_fst->g9,add_sub_cancel->hF,mul_neg->hO,continuous_pi->h9,sub_sub_cancel->iy,div_le_one->iH,mul_div_cancel_right₀->iN,div_ne_zero_iff->iO,mul_mul_mul_comm->iY,mul_self_pos->i0,div_mul_eq_mul_div->i1,abs_lt->i2,exists_surjective_nat->i3,zpow_sub_one->i4,lt_add_of_pos_right->i5,sub_nonpos->i6,lt_add_one->i7,ge_mem_nhds->i8,le_rfl->i9,congrArg->jd,inv_mul_cancel₀->je,div_eq_inv_mul->jt,inv_nonneg->ju,norm_sub_le->jE,sub_left_inj->jG,le_of_tendsto'->jH,SecondCountableTopology->jO,CompactSpace->jS,mul_assoc->jV,AddCommGroup->j0,continuous_finsetSum->j1,sq_le_sq->j2,PseudoMetricSpace->j3,norm_le_pi_norm->j4,lt_of_mul_lt_mul_right->j5,isCompact_univ->j6,isOpen_ne_fun->j7,Finite->j8,sub_add_cancel->j9,fwdDiff_iter_eq_sum_shift->kb,shift_eq_sum_fwdDiff_iter->kc,add_right_comm->kh,IsPreconnected->kl,MapClusterPt->kp,inf_le_left->ku,max_lt->kx,inf_le_right->kz,inferInstance->kH,add_lt_add->kJ,mapClusterPt_iff_frequently->kO,isClosed_le->kQ,max_lt_iff->kR
open Finset renaming card_pos->kT,strongInductionOn->kU,card_empty->k3,filter_false_of_mem->k4,card_mul_le_card_mul->k5,mem_product->k6,card_le_one->k7,range->k8,empty_subset->k9,erase_union_distrib->lf,mem_union->lh,disjoint_left->lv,erase_subset->lx,univ_nonempty->ly,univ->lz,exists_max_image->lF,card_image_of_injOn->lG,card_univ->lI,forall_mem_image->lJ,mem_range->lN,mem_powerset->lP,image_union->lR,union_right_comm->lS,mem_insert->lY,union_comm->l0,insert_comm->l2,disjoint_union_left->l3,card_insert_le->l4,card_singleton->l5,union_insert->l6,union_subset_union_right->l7,union_singleton->l8,union_assoc->l9,sum_eq_zero->me,subset_insert->mq,mem_insert_of_mem->mr,sum_div->my,sum_erase_add->mC,forall_mem_insert->mG,insert_subset->mI,singleton_subset_iff->mL,expect_le->mS,expect_const->mU,expect_comm->mV,sum_range_succ'->mY,nonempty_range_iff->m0,expect_mul->m1,sum_range_succ->m2,sum_nonneg->m3,card_image_le->m4,card_union_le->m5,card_filter_add_card_filter_not->m6,sum_comm->m7,union_subset->m8,mem_Icc->m9,filter_true_of_mem->nc,card_biUnion->nd,sum_le_card_nsmul->nv,card_biUnion_le->nB,mem_biUnion->nC,mem_univ->nE,sum_subset->nG,monotone_filter_right->nH,sum_product->nI,le_max'->nK,mem_bipartiteBelow->nO,mem_bipartiteAbove->nQ,mem_subtype->nR,mem_sdiff->n1,subtype->n2,card_image_of_injective->n3,sum_product'->n4,mul_sum->n5
open Polynomial renaming natDegree_derivative_lt->n6,derivative_eq_zero->n7,natDegree_pos_of_eval₂_root->n8,eval_zero->n9,eval₂_at_apply->oc,map_surjective->oe,aeval->og,basisMonomials->oh,aeval_algHom_apply->oq,map_sum->os,aevalAeval->oA,natDegree_map_eq_of_injective->oB,map_mul->oC,mapEquiv->oD,induction_on'->oG,eval_X->oH,eval_pow->oJ,eval_mul->oK,taylor_eval->oN,eval_finsetSum->oO,eval->oQ,leadingCoeff_ne_zero->oU,coeff_zero_eq_eval_zero->oV,natTrailingDegree_mul_X_pow->oW,eval₂_id->oX,card_rootSet_eq_natDegree->oY,map_map->oZ,map_comp->o0,mem_roots->o1,rootMultiplicity->o2,natDegree_le_of_dvd->o3,irreducible_iff_roots_eq_zero_of_degree_le_three->o4,evalRingHom->o5,derivative_mul->o6,derivative->o7,eval_eq_sum_range'->o8,C_mul'->o9,natDegree_add_le->pa,coeff_smul->pb,natDegree_smul_le->pc,coeff_derivative->pg,funext->pk,natDegree_quadratic->pn,natDegree_pow->pr,natDegree->px,fwdDiff_iter_eq_zero_of_degree_lt->pB,natDegree_lt_iff_degree_lt->pC,degree_le_natDegree->pE,mem_degreeLT->pG,iterate_derivative_eq_zero->pJ,natDegree_sub_le->pL,eval_sub->pM,eval_smul->pP
open Prod renaming snd->pQ,dist_eq->pR,ext->pV,fst->pY,smul_snd->p3,smul_fst->p4,fst_add->p5,norm_def->p6,snd_sub->p7,fst_sub->p8,snd_neg->p9,fst_neg->qa
open Ultrafilter renaming of->qb,of_le->qe,eventually_or->qf,eventually_not->qg
open Fintype renaming card->qh,card_sum->qi,expect_equiv->qj,orderIsoFinOfCardEq->qk,expect_eq_sum_div_card->qm,card_le_of_injective->qn,card_bool->qo
open Metric renaming mem_ball->qr,tendsto_nhds->qu,eventually_nhds_iff->qw,ball_mem_nhds->qx
open Subtype renaming ext->qy,val->qA,val_injective->qB
open Set renaming mem_iUnion->qC,InjOn->qE,countable_range->qF,Countable->qG,not_countable_univ->qH,range->qI,Icc->qJ,mem_uIcc->qK,uIcc->qL
open MvPolynomial renaming eval->qO,eval₂Hom->qP,induction_on->qQ,aeval->qS,basisMonomials->qT,aeval_X->qV,renameEquiv->qW,mapEquiv->qX,pderiv->qY,C_mul'->qZ,continuous_eval->q0,funext->q3,aeval_eq_eval->q4
open Equiv.Perm renaming one_apply->q5,mul_apply->q6
open IsAlgebraic renaming adjoin_of_forall_isAlgebraic->q7,of_pow->q8,sub->q9,inv->rb,extendScalars->rg,ringHom_of_comp_eq->rn,add->ro,neg->rp
open Submodule renaming mem_map->rt,mul_le->ry,mul_mem_mul->rC,coe_smul_of_tower->rG,coe_sum->rL,add_mem->rQ,smul_mem->rT,sum_mem->rU,sub_mem->rW,mem_bot->rX,exists_dual_map_eq_bot_of_notMem->r0
open Filter renaming inter_mem->r2,eventually_all_finset->r3,Tendsto->r4,tendsto_atTop->r5,tendsto_id->r6,tendsto_atTop_mono->r7,tendsto_def->r8,eventually_congr->r9,tendsto_iff_comap->sf
open Classical renaming choice->si,arbitrary->sj,byContradiction->sn,not_not->su,epsilon_spec->sy,epsilon->sC,not_forall->sL,not_imp->sM
open Filter.Tendsto renaming add->sP,div_const->sS,limUnder_eq->sW,pow->s0,const_mul->s3,const_add->s4,eventually->s5,smul->s6,sub->s7,fst_nhds->s8,mul->s9,snd_nhds->tg,mono_left->tp,prodMk_nhds->tu,sub_const->tw
open MulZeroClass renaming mul_zero->tB,zero_mul->tC
open Algebra renaming adjoin->tD,adjoin_eq_range->tF,FormallySmooth->tG,adjoin_induction->tI,algebraMap->tP
open Pi renaming add_apply->tQ,smul_apply->tS,mul_apply->tW,sub_apply->tX
open Real renaming norm_of_nonneg->t3,sqrt->t4,sqrt_le_one->t5,sqrt_sq_eq_abs->t6,sqrt_zero->t7
open Bool renaming true->t8,false_eq_true->t9,false->uc,noConfusion->ud
open Nat renaming pow_le_pow_left->ue,floor_le->uf,add_sub_of_le->uh,eq_zero_or_pos->uj,findGreatest_spec->uk,findGreatest->uo,cast_one->uq,mul_le_mul->ur,cast_pos->uw,lt_succ_self->uz,lt_succ_iff->uA
open LinearMap renaming pi->uB,congr_fun->uG,id->uH,toContinuousLinearMap->uJ,sub_apply->uK,id_apply->uL,comp_apply->uN,add_apply->uO,mem_ker->uQ,injective_iff_surjective->uS,smul_apply->uT,IsSymm->uU,isClosedEmbedding_of_injective->uV,proj->uW,mem_range->uX,range->uZ
open Derivation renaming mk'->u0,commutator_apply->u1,add_apply->u2,leibniz->u3
open AlgebraicIndependent renaming matroid->u4,matroid_closure_eq->u5,matroid_indep_iff->u6
open IsAlgClosed renaming exists_root->u7,of_exists_root->u8,isAlgClosure_of_transcendence_basis->u9,cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'->vc,splits->vd,exists_pow_nat_eq->vg
open IntermediateField renaming adjoin->vh,adjoin_induction->vi,mem_adjoin_simple_iff->vk,mem_adjoin_simple_self->vo
open Equiv renaming addRight->vr,Perm->vs,sigmaCongrRight->vu
open Insert renaming insert->vv
open RingEquiv renaming symm_apply_apply->vx,trans_apply->vB,refl->vC
open Dist renaming dist->vE
open Polynomial.Bivariate renaming swap->vF,swap_apply->vG,aevalAeval_swap->vH
open Int renaming card_Icc->vJ,floor_mono->vK,eq_zero_of_dvd_of_natAbs_lt_natAbs->vN,cast_natCast->vO,ofNat_inj->vQ,natAbs->vS
open Function renaming invFunOn->vT,ne_iff->vU,invFun->vV,leftInverse_invFun->vX,injective_id->vZ,Injective->v3,iterate_succ_apply->v5,Commute->v7,iterate_add_apply->v8,comp_apply->v9
open Filter.Germ renaming coe_eq->wb,map->wj,inductionOn->wq
open RingHom renaming id->wv,ker->wz,map_det->wA,ext->wC,id_apply->wD
open Prod.mk renaming inj->wF,injEq->wH,eta->wJ
open ContinuousLinearEquiv renaming unitsEquivAut->wK,apply_symm_apply->wN,symm_apply_apply->wO,prodComm->wQ
open minpoly renaming aeval->wS,irreducible->wT,dvd_iff->wU,eq_zero->wV,ne_zero->wW,natDegree_pos->wX
open ENat renaming toNat_le_toNat->wY,toNat_add->wZ
open Function.Embedding renaming nonempty_of_card_le->w0,subtype->w2
open CompactIccSpace renaming isCompact_Icc->w3
open QuadraticAlgebra renaming im_mul->w4,re_mul->w5
open Subfield renaming inclusion->w6,mul_mem->w7,add_mem->w8,coe_mul->w9,coe_sub->xb,coe_div->xc
open FaithfulSMul renaming algebraMap_injective->xd
open Module renaming finrank->xo,finBasis->xr
open Or renaming inr->xt,inl->xw
open Countable renaming of_equiv->xB
open DFunLike renaming congr_fun->xD
open Max renaming max->xL
open EuclideanSpace renaming dist_sq_eq->xM
open Subring renaming mul_mem->xT,add_mem->x0,zero_mem->x1,coe_mul->x2
open Matrix renaming exists_mulVec_eq_zero_iff->x3
open Multiset renaming mem_toFinset->x4,toFinset_sum_count_eq->x5,exists_mem_of_ne_zero->x6
open Fin renaming sum_univ_succ->x7,sum_univ_two->x8
open False renaming elim->x9
open Finset Filter Topology EuclideanGeometry
open scoped Classical BigOperators
alias Continuous.cp:=Continuous.comp
alias Eq.s:=Eq.symm
alias Eq.t:=Eq.trans
alias Filter.Eventually.fa:=Filter.Eventually.of_forall
alias Filter.Eventually.fm:=Filter.Eventually.filter_mono
alias Filter.Eventually.m:=Filter.Eventually.mono
alias Filter.Tendsto.cm:=Filter.Tendsto.const_mul
alias Filter.Tendsto.cp:=Filter.Tendsto.comp
alias Filter.Tendsto.ev:=Filter.Tendsto.eventually
alias Filter.Tendsto.sc:=Filter.Tendsto.sub_const
alias LE.le.t:=LE.le.trans
alias LE.le.tl:=LE.le.trans_lt
alias LE.le.tq:=LE.le.trans_eq
alias LT.lt.neG:=LT.lt.not_ge
alias LT.lt.te:=LT.lt.trans_le
alias Ne.s:=Ne.symm
alias RingEquiv.inj:=RingEquiv.injective
open _root_ renaming Real->R0,Real->O,Nat->N0,Rat->QQ,Int->ZZ,nhds->Y5,Real->R,Nat->N,abs_sub_comm->aB,abs_sub_le->Al,Transcendental->TN,mul_div_cancel₀->MD,sub_zero->Sz,mul_comm->mc,le_mul_of_one_le_left->Lu,mul_div_assoc->mD,one_mul->om,mul_pos->Mp,sub_self->sZ,IsAlgebraic->Ib,pow_le_pow_left₀->pW,le_rfl->LR,sub_add_cancel->aC,dist_zero_right->dz,le_of_mul_le_mul_right->lu,lt_of_lt_of_le->Lo,continuous_const->Cc,le_abs_self->LA,le_of_tendsto->ot,tendsto_nhds_unique->lU,div_eq_mul_inv->dm,abs_zero->Az,abs_div->av,abs_add_le->Aa,zero_add->za,mul_ne_zero->Mz,mul_le_of_le_one_right->mO,dist_eq_norm->DQ,ge_of_tendsto->Ge,congrFun->cF,le_of_mul_le_mul_left->LO,add_sub_cancel_left->aL,le_total->Lt,le_of_sq_le_sq->lQ,min_le_right->ml,pow_ne_zero->pZ,mul_one->mo,dist_comm->dc,abs_sub->As,pi_norm_le_iff_of_nonneg->ni,if_pos->ip,if_neg->In,tendsto_finsetSum->tf,min_le_left->Mn,le_of_eq->lq,inv_mul_eq_div->ie,map_smul->Mm,zero_lt_one->zL,sub_div->Sd,one_ne_zero->oz,add_mul->AM,smul_sub->Ss,mul_sub->mb,div_lt_iff₀->Di,dif_pos->Df,add_sub_cancel_right->Ad,squeeze_zero->SQ,lt_of_not_ge->ln,le_of_not_ge->lg,one_pos->oP,Disjoint->Dj,isAlgebraic_algebraMap->Ia,div_le_div_iff₀->DD,sq_abs->sQ,le_of_tendsto_of_tendsto'->oo,le_of_lt->Ll,abs_of_nonpos->ao,le_of_tendsto_of_tendsto->lO,add_pos_of_pos_of_nonneg->Ap,add_comm->aD,zero_ne_one->zN,map_sub->Ms,le_antisymm->lA,continuous_apply->nt,pos_of_mul_pos_right->ou,norm_smul->Ns,mul_add->Ma,exists_nat_gt->eg,mul_right_comm->ui,add_nonneg->dd,pow_succ'->ps,div_pos->Dp,add_left_cancel->AF,tendsto_nhdsWithin_of_tendsto_nhds->lW,div_nonneg->dN,half_lt_self->Hl,pow_succ->pw,sq_pos_of_ne_zero->qN,mul_self_nonneg->MN,mul_pow->mw,map_ne_zero_iff->mz,squeeze_zero'->Sq,sq_pos_of_pos->So,dist_triangle->Dt,norm_sub_norm_le->nn,inv_smul_smul₀->iV,sub_eq_add_neg->se,mul_inv_cancel->Ic,HasDerivAt->HA,le_mul_of_one_le_right->Lm,abs_sub_abs_le_abs_sub->bb,zero_div->zd,mul_left_cancel₀->Ul,mul_div_right_comm->mh,le_of_max_le_right->Lx,zpow_natCast->zn,norm_nonneg->Nn,max_eq_left->mQ,mul_inv_cancel₀->mZ,le_of_max_le_left->lM,nonneg_of_mul_nonneg_right->No,smul_smul->uu,mul_div_cancel_left₀->uD,sub_mul->sm,div_self->Ds,div_eq_iff->eQ
open _root_.Nat renaming mul_le_mul_right->nM,cast_mul->CM,mul_le_mul_left->NM,le_of_lt_succ->nL,le_ceil->Li,lt_succ_of_le->nS,add_le_add_right->aa,zero_le->zr,le_mul_of_pos_left->np,cast_add->Ca,add_le_add->nA,succ_pos->uP,cast_zero->Cz,add_le_add_left->NA
open Real renaming dist_eq->de,sq_sqrt->qs
open Metric renaming mem_closedBall->Mb,closedBall->cB
open Finset renaming mul_sum->MS,mem_insert_self->MI,expect_add_distrib->Ea,abs_sum_le_sum_abs->AA,card_le_mul_card_image_of_maps_to->CI,expect_sub_distrib->Ed,sum_apply->sa,card_product->Pr,induction_on->Io,card_insert_of_notMem->IM,sum_filter->sF,expect_congr->Ec,sum_mul->Su,card_eq_sum_card_fiberwise->Cq,card_range->cr,sum_card_fiberwise_eq_card_filter->Ff,exists_le_card_fiber_of_nsmul_le_card_of_maps_to->Ef,mem_product->mP,single_le_sum->oS,expect_nonneg->En,abs_expect_le->Ae,card_filter->Cf,card_le_card_of_surjOn->CJ,mul_expect->mx
open Function renaming Involutive->IV,comp_apply->Cy,iterate_succ_apply'->Iy,iterate_succ_apply->iu,comp_def->cD,invFunOn_injOn_image->IF,uncurry->uy
open Set renaming mem_univ->MU,finite_Iic->fi,indicator_of_notMem->iM
open Fintype renaming card_fin->cf,expect_const->eK,card_prod->dD,card_coe->rD,sum_prod_type->uM
open MeasureTheory renaming integral_pos_of_integrable_nonneg_nonzero->Ii,setIntegral_eq_integral_of_forall_compl_eq_zero->IZ
open Filter renaming tendsto_atTop_mono'->ta
open _root_ renaming mul_le_mul_of_nonneg_right->Y7,mul_le_mul_of_nonneg_left->Y6,abs_nonneg->AN,add_le_add->aA,tendsto_const_nhds->Tn,smul_eq_mul->sE,mul_nonneg->mn,div_le_div_of_nonneg_right->DO,le_trans->Ln,sq_nonneg->Sn,div_le_iff₀->DI,le_div_iff₀->LI,le_add_of_nonneg_right->lH,le_add_of_nonneg_left->La,nsmul_eq_mul->nm,div_mul_cancel₀->Y8,tendsto_order->To,abs_of_nonneg->bF,tendsto_nhds_unique_of_eventuallyEq->tU,congrArg->cA,tendsto_natCast_atTop_atTop->TA,NormedAddCommGroup->Nc,le_max_left->LX,le_max_right->lr,sub_sub_sub_cancel_right->Sb,half_pos->Hp,abs_mul->Am,mul_assoc->ma,FiniteDimensional->FD,zero_le_one->zo,abs_of_pos->af,lt_of_le_of_lt->oL,mul_le_of_le_one_left->ML,le_of_not_gt->LN,div_mul_eq_mul_div->vq,sub_ne_zero->nZ,gt_mem_nhds->gm,mul_left_comm->Mc,isCompact_closedBall->iB,mul_le_mul->Ml
open Function renaming Injective->IJ,Surjective->Sj,Bijective->Bj
open Real renaming norm_eq_abs->na
open _root_.Nat renaming cast_nonneg->cn,cast_le->CL
open Finset renaming mem_filter->mf,mem_image->mi,mem_image_of_mem->Mo,mem_union_left->mm,mem_union_right->Mu,subset_union_left->SU,subset_union_right->sU,card_le_card->Cl,card_le_card_of_injOn->cO,sum_congr->um,sum_le_sum->ss,expect_le_expect->eL,expect_eq_sum_div_card->eD,sum_const->sK,sum_sub_distrib->SD,sum_add_distrib->Sa,sum_le_sum_of_subset_of_nonneg->SO,filter_subset->fu
open Filter renaming eventually_gt_atTop->Eg,eventually_ge_atTop->ET,eventually_all_finite->eF,eventually_all->EA,atTop->aT
open MeasureTheory renaming Integrable->iG
namespace RC.Net
section
open Metric
variable{V:Type*}[Nc V]
def S{A:Type}(P:bJ A)(v:A->V)(r:A->R):=∀i∈P,∀j∈P,i≠j->r i<=vE (v i) (v j)
def F V[Nc V]D K:=∀{A:Type}(P:bJ A)(v:A->V)(r:A->R)(x:V)(t:R),0<=t->S P v r->(∀i∈P,0<r i/\t<=r i/\vE (v i) x<=r i+D*t)->#P<=K
theorem K(V)[Nc V][b5 O V][b4 V]{D}(p:0<=D):∃K:N,F V D K:=by
  let d:=(1+D)⁻¹;let e:0<d:=zG;let⟨B,_,b,Q⟩:=finite_cover_balls_of_compact (iB (0:V) 1)<|Hp e;refine⟨b.toFinset.card,?_⟩;intro A P v r x t T s h;let R (i:A):=r i+D*t;let H (i)(hi:i∈P):0<R i:=Ap zP<|zG;let w (i:A):=(R i)⁻¹•(v i-x);let W (i)(hi:i∈P):‖w i‖<=1:=by rw[Ns,na,af<|b3.2<|H i hi,b2<|H i hi,mo,<-DQ];grind
  let X (i)(hi:i∈P):R i•w i=v i-x:=b1 (H i hi).a9 _;let bound (i)(hi:i∈P)(j)(J:j∈P)(hne:i≠j)(hle:R j<=R i):d<=vE (w i) (w j):=by
    let u:v i-v j=(R i-R j)•w i+R j•(w i-w j):=by rw[sub_smul,Ss,X i hi,X j J];abel
    let a:=s i hi j J hne;rw[DQ,u] at a;let U:=a.t<|bW _ _;rw[Ns (R j)<|w i-w j,Ns (R i-R j)<|w i,na<|R j,na,bF<|bR.2 hle,af<|H j J,<-DQ] at U;let q:=mO (bR.2 hle)<|W i hi;let h2:r j<=R j*vE (w i) (w j):=zP;let h3:R j<=(1+D)*r j:=by unfold R;nlinarith only[Y6 (h j J).2.1 p]
    apply(inv_le_iff_one_le_mul₀ (zR:0<1+D)).2;apply LO _<|H j J;nlinarith
  let c (i)(hi:i∈P):∃y∈b.toFinset,vE (w i) y<d/2:=by simpa[qC] using Q<|by simpa[Mb] using W i hi
  choose! f hf hf' using c;refine cO f hf ?_;intro i hi j J heq;by_contra hn;let l:vE (w i) (w j)<d:=by let q:=hf' i hi;rw[heq] at q;linarith[hf' j J,bK (w i) (w j)<|f j]
  have:=dc (w i)<|w j;grind
variable{A:Type}
theorem d(P:bJ A)(v:A->V){M}(Q:∀j∈P,#(P.filter λa=>v a=v j)<M)(u:M<=#P)(i)(q:i∈P):∃r:R,0<r/\M<=#(P.filter λa=>vE (v a) (v i)<=r)/\#(P.filter λa=>vE (v a) (v i)<r)<M:=by
  let d a:=vE (v a)<|v i;let S:=P.filter λa=>M<=#(P.filter λb=>d b<=d a);let⟨j,J,hmax⟩:=P.aq d zP;let⟨k,K,hmin⟩:=S.aS d ⟨j,mf.2 ⟨J,u.t<|Cl zP⟩⟩;let B:=(mf.1 K).2;refine⟨d k,by by_contra! h;exact (Q i q).neG<|B.t<|Cl<|by intro a H;grind[dist_le_zero],B,?_⟩;by_contra! h;let⟨l,L,hmax'⟩:=(P.filter λa=>d a<d k).aq d<|kT.1 zP;let hl':l∈S:=mf.2 ⟨zP,h.t<|Cl zP⟩;grind
theorem g(P)(v:A->V)(r)(p:∀i∈P,0<r i):∃T⊆P,S T v r/\∀i∈P,∃j∈T,vE (v i) (v j)<r j:=by induction P using kU with |_ P ih=>
    rcases P.al with u|u;·simp_all[S]
    let⟨i,H,hmax⟩:=P.aq r u;let Q:=P.filter λj=>r i<=vE (v j) (v i);let q:Q⊂P:=⟨fu ..,λh=>(p i H).neG<|(mf.1<|h H).2.t (dist_self _).le⟩;let⟨T,t,hs,hc⟩:=ih Q q zP;use vv i T,zP,?_,?_
    .intro a U b B n;let e:=dc (v a)<|v b;grind[S]
    .grind
variable[b6 A]
structure Cover(P:bJ A)(v:A->V)(M K:N) where
  T:bJ A
  r:A->R
  c:A->A
  k:M*#T<=K*#P s:S T v r
  pos:∀i∈T,0<r i
  t:∀i∈P,c i∈T
  J:∀i∈P,vE (v i) (v<|c i)<r (c i)
  W:∀j,#(P.filter λi=>c i=j)<=M
abbrev G{D}{M K}(H:F V D K)P (v:A->V)p q:=(by
  choose! r hr hm' hm'' using d P v p q;let⟨T,t,s,C⟩:=g P v r hr;choose! c hc hc' using C;let Q (i)(hi:i∈T):=hr i<|t hi;use T,r,c,?_,s,Q,hc,hc',?_
  . let o (a:A):#(T.filter λi=>vE (v a) (v i)<=r i)<=K:=by
      apply H _ v r (v a) 0 LR;·exact λi hi j J=>s i zP j zP
      .grind[tB,b7,dc]
    rw[mc M,mc K];exact k5 (λi a=>vE (v a) (v i)<=r i) (λi h=>hm' i<|t h)<|λa _=>o a
  . intro j;by_cases J:j∈T;.apply Ln _ (hm'' j<|t J).le;apply Cl;grind
    .rw[k4 zP,k3];omega:Nonempty<|Cover P v M K)
def u (p:V->V->V->Prop)(b:N):=∀x y z u v w,p x y z->p u v w->vE x u<=(b:R)*(vE y v+vE z w)/\vE y v<=(b:R)*(vE z w+vE x u)/\vE z w<=(b:R)*(vE x u+vE y v)
namespace Cover
variable{P:bJ A}{v:A->V}{M K b:N}(C:Cover P v M K){B:Type}
def x (S:bJ B)(x y z:B->A):bJ<|A×A×A:=(S.filter λi=>xL (C.r<|C.c<|y i) (C.r<|C.c<|z i)<=C.r (C.c<|x i)).image λi=>(C.c<|x i,C.c<|y i,C.c<|z i)
abbrev Cls{a e j}H (p:e∈P)(h:C.c a=j)(q:C.c e=j):=(by let A:=C.J a H;grind[C.J e p,bK (v a) (v e)<|v j]:dist (v a) (v e)<=2*C.r j)
theorem d (H:F V (4*b) K)(S)(x y z:B->A)(W:∀i∈S,x i∈P)(k:∀i∈S,y i∈P)(t:∀i∈S,z i∈P)(h:∀i∈S,∀j∈S,vE (v<|x i) (v<|x j)<=(b:R)*(vE (v<|y i) (v<|y j)+vE (v<|z i) (v<|z j))):#(C.x S x y z)<=K*#C.T^2:=by
  rw[sq,<-Pr];apply CI (f:=pQ) _ K
  · intro j _;let U:=(C.x S x y z).filter λa=>a.2=j;rcases U.al with T|T;·grind
    let d (q)(m:q∈U):∃i∈S,C.c (x i)=q.1/\C.c (y i)=j.1/\C.c (z i)=j.2/\xL (C.r j.1) (C.r j.2)<=C.r q.1:=by grind[mi.1 (mf.1 m).1]
    let mem (q)(m:q∈U):q.1∈C.T:=by grind[C.t]
    let⟨q,m⟩:=T;let⟨i,p,_,u,J,_⟩:=d q m;let c:0<=xL (C.r j.1) (C.r j.2):=le_max_of_le_left<|u▸(C.pos _ zP).le;apply H U (λq=>v q.1) (λq=>C.r q.1) (v<|x i) _ c;·exact λa Q e E hn=>C.s _ (mem _ Q) _ (mem _ E)<|by grind
    · intro a Q;let⟨l,L,X,Y,Z,w⟩:=d a Q;use C.pos _<|mem _ Q,w;apply Ln<|Dt _ (v<|x l) _;apply aA;·rw[dc,<-X];exact(C.J _<|W _ L).le
      ·apply Ln<|h l L i p;rw[mc 4,ma];apply Y6 _<|cn _;grind[C.Cls (k _ L) (k _ p) Y u,C.Cls (t _ L) (t _ p) Z J]
  ·intro a Q;obtain⟨i,p,rfl⟩:=mi.1 Q;exact k6.2 ⟨C.t _ zP,C.t _ zP⟩
abbrev e H (S:bJ B)(x y z:B->A)X Y Z{p}(Q:u p b)(h:∀i∈S,p (v<|x i) (v<|y i)<|v<|z i):=(by
  let f:A×A×A->A×A×A:=fun⟨a,b,c⟩=>(c,a,b);let hc:=C.d H S x y z X Y Z λi q j J=>(Q _ _ _ _ _ _ zP<|zP).1;let hd:=C.d H S y z x Y Z X λi q j J=>(Q _ _ _ _ _ _ zP<|zP).2.1;let he:=C.d H S z x y Z X Y λi q j J=>(Q _ _ _ _ _ _ zP<|zP).2.2;let U:=(C.x S y z x).image f;let W:=(C.x S z x y).image<|f∘f;let hu:#U<=K*#C.T^2:=zP;let hw:#W<=K*#C.T^2:=zP;apply Ln (b:=#(C.x S x y z∪U∪W))
  .apply Cl;intro a k;obtain⟨i,q,rfl⟩:=mi.1 k;let d (X Y Z:B->A)(w:xL (C.r<|C.c<|Y i) (C.r<|C.c<|Z i)<=C.r (C.c<|X i)):(C.c<|X i,C.c<|Y i,C.c<|Z i)∈C.x S X Y Z:=Mo _ zP;have:=d x y z;have:=d y z x;have:=d z x y;grind
  .grind:#(S.image λi=>(C.c<|x i,C.c<|y i,C.c<|z i))<=3*K*#C.T^2)
end Cover
abbrev P[Inhabited A]{b M K n:N}(H:F V (4*b) K)(w:M<=n)(P:bJ A)(v:A->V)W (k:#P<=n){B:Type}(S:bJ B)(x y z:B->A)X Y Z{p:V->V->V->Prop}(t:u p b)h:=(by
  by_cases m:M<=#P
  .let⟨C⟩:=G H P v W m;refine⟨C.c,C.W,?_⟩;.apply (NM (M^2)<|C.e H S x y z X Y Z t h).t;calc _=3*K*(M*#C.T)^2:=zO
        _<=3*K*(K*n)^2:=NM _<|ue (C.k.t<|NM K k) _
        _=3*K^3*n^2:=zO
        _<=_:=by gcongr;omega
  .use λ_:A=>(default:A),zP;apply(NM (M^2)<|k7.2 zP).t;rw[mo];exact(ue w 2).t zP:∃T:A->A,(∀a,#(P.filter λi=>T i=a)<=M)/\M^2*#(S.image λi=>(T<|x i,T<|y i,T<|z i))<=(3*K^3+1)*n^2)
end
theorem inv{L:R→L[R] R}(h:L 1≠0):L.IsInvertible:=by use! wK R<|Units.mk0 _ h;ext;simp
variable{T E:Type}[b9 T][Nc E][b5 O E][b8 E]
theorem root{S:cz T}(u:T->E×R)(U:∀i∈S,cy u i)(a:T)(A:a∈S)(q:cw R)(P:q≠0)(F:E×R->R)(f:ContDiff R ⊤ F)(Z:∀i∈S,F (u i)=0)(m:∀t,F ((u a).1,t)=q.eval t):∃i∈S,∃g:E->R,ca R 1 g ((u i).1)/\∀ᶠ j in Y5 i,j∈S->g ((u j).1)=(u j).2:=by
  let G (x:E×R):=fderiv R F x (0,1);by_cases h:∃i∈S,G (u i)≠0
  .let⟨i,H,n⟩:=h;let c:ca R 1 F<|u i:=(f.of_le zB).contDiffAt;let e:(fderiv R F (u i)∘L ContinuousLinearMap.inr R E R).IsInvertible:=inv n;refine⟨i,H,_,c.contDiffAt_implicitFunction oz e,?_⟩;filter_upwards[(U i H).ev<|c.eventually_apply_eq_iff_implicitFunction oz e] with j hj hj';grind
  .push Not at h;let p:q.natDegree≠0:=(n8 P (wv _) ((m (u a).2).s.t<|Z _ A)<|λ_=>id).a9;apply root u U a A _ (mt n7.1 p) G ((f.fderiv_right le_top).clm_apply contDiff_const) h;intro t;let l:=((f.differentiable zB) ((u a).1,t)).hasFDerivAt;apply(l.comp_hasDerivAt t<|(hasDerivAt_const t (u a).1).prodMk<|hasDerivAt_id t).unique;change HA (λz=>F ((u a).1,z)) ..;simp_rw[m];exact q.hasDerivAt t
termination_by q.natDegree
decreasing_by exact n6 p
variable{σ:Type}
open MvPolynomial
abbrev V (σ:Type):=σ->R
def line (x y:V σ)(t:R):=x+t•(y-x)
def EH j (x y z:V σ):=(z j-x j)/(y j-x j)
def Trp p j (x y z:V σ):=x j≠y j/\y j≠z j/\z j≠x j/\qO x p=0/\qO y p=0/\qO z p=0/\z=line x y (EH j x y z)/\∃t,qO (line x y t) p≠0
def Hh (j:σ)x y z u v w:=w=u+EH j x y z*(v-u)
variable{j:σ}{x y z:V σ}{p:cC σ O}
theorem Trp.next(h:Trp p j x y z){u v w}(s:Hh j x y z u v w):Hh j y z x v w u:=by let⟨h1,h2,_⟩:=h;grind[Hh,EH]
theorem Trp.c(h:Trp p j x y z):Trp p j y z x:=by
  let⟨X,Y,Z,P,q,Q,e,t,ht⟩:=h;let J (i:σ):Hh j x y z _ _ _:=cF e i;use Y,Z,X,q,Q,P,cK<|λi=>h.next<|J i;let s:=(t-1)*(y j-x j)/(z j-y j);let he':line y z s=line x y t:=by funext i;change y i+s*(z i-y i)=x i+t*(y i-x i);rw[J i];unfold EH s;grind
  grind
def tv p (w:(V σ×V σ)×R):=qO (line w.1.1 w.1.2 w.2) p
def LS p (x y:V σ):=qP Polynomial.C (λi=>Polynomial.C (x i)+Polynomial.X*Polynomial.C (y i-x i)) p
theorem Tc[cP σ](p:cC σ R):ContDiff R ⊤<|tv p:=by unfold tv;induction p using qQ with
  |C a=>simp;fun_prop |add q r h k=>grind[h.add k]
  |mul_X q i h=>simp[line,tQ];fun_prop
abbrev pU p (x y:V σ)t:=(by unfold tv LS;induction p using qQ with |C a=>simp |add q r h k=>simp_all |mul_X q i h=>simp[cU,h];simp[line]:tv p ((x,y),t)=(LS p x y).eval t)
variable[cP σ]{S:cz T}{X Y Z:T->V σ}
abbrev Pd σ:=V σ×R
def GD (S:cz T)(X Y Z:T->V σ)j (W:cz R)(b:N):=∀i∈S,∀k∈S,∀a∈W,∀c∈W,∀d∈W,∀e∈W,∀f g:R,Hh j (X i) (Y i) (Z i) a c f->Hh j (X k) (Y k) (Z k) d e g->vE (Z i,f) (Z k,g)<=(b:R)*(vE (X i,a) (X k,d)+vE (Y i,c) (Y k,e))
theorem MJ(hS:S.Nonempty)(hx:c2 X)(hy:c2 Y)(hz:c2 Z)(h:∀i∈S,Trp p j (X i) (Y i)<|Z i):∃U:cz T,c3 U/\(S∩U).Nonempty/\∃W∈Y5 (0:O),∃b,GD (S∩U) X Y Z j W b:=by
  let⟨m,I⟩:=hS;let u:=λi=>((X i,Y i),EH j (X i) (Y i)<|Z i);let hu:∀i∈S,cy u i:=λi P=>let hn:=nZ.2 (h i P).1.s;by unfold u EH;fun_prop (disch:=simp)
  let E:∀i∈S,tv p (u i)=0:=λi P=>let⟨_,_,_,_,_,hp,l,_⟩:=h i P;by unfold u tv;rw[<-l,hp]
  let⟨i,P,g,hg,heq⟩:=root u hu m I _ (let⟨_,_,_,_,_,_,_,t,J⟩:=h m I;λQ=>J ((pU ..).t (by rw[Q,n9]))) _ (Tc p) E<|pU _ _ _;let A (t:T)(w:O×O):Pd σ×Pd σ:=((X t,w.1),(Y t,w.2));let D (v:Pd σ×Pd σ):=v.1+g (v.1.1,v.2.1)•(v.2-v.1);let C:ca O 1 D<|A i (0,0):=zW;let⟨K,B,hB,H⟩:=C.exists_lipschitzOnWith;let⟨b,hb⟩:=exists_nat_ge (K:O);let F:c2<|uy A:=zW
  obtain⟨R,hR,V,hV,G⟩:=c1.1<|F.aE (x:=(i,(0,0))).preimage_mem_nhds hB;let⟨V1,h1,V2,h2,q⟩:=c1.1 hV;let⟨U,hU,o,L⟩:=mem_nhds_iff.1<|r2 hR heq;refine⟨U,o,⟨i,P,L⟩,_,r2 h1 h2,b,?_⟩;let ha (k)(H:k∈S∩U)(x y)(hx:x∈V1∩V2)(hy:y∈V1∩V2):A k (x,y)∈B:=G (a:=(k,(x,y))) ⟨(hU H.2).1,q ⟨hx.1,hy.2⟩⟩;let hd (k)(H:k∈S∩U)(x y z)(F:Hh j (X k) (Y k) (Z k) x y z):D (A k (x,y))=(Z k,z):=by unfold D A;rw[(hU H.2).2 H.1];exact pV (h k H.1).2.2.2.2.2.2.1.s F.s
  intro r hr s hs a M c C d n e E f g hf hg;let l:=H.dist_le_mul _ (ha _ hr _ _ M C) _<|ha _ hs _ _ n E;rw[hd _ hr _ _ _ hf,hd _ hs _ _ _ hg] at l;refine l.t<|Ml hb ?_ cY zB;rw[pR];exact c0 (lH cY)<|La cY
abbrev c hS J D E (h:∀i∈S,Trp p j (X i) (Y i)<|Z i):=(by
  let⟨U,G,I,A,Q,l,P⟩:=MJ hS J D E h;let⟨V,q,v,B,w,m,o⟩:=MJ I D E J λi H=>(h i H.1).c;let⟨W,hw,h3,C,K,n,hn⟩:=MJ v E J D λi H=>(h i H.1.1).c.c;let F:=A∩B∩C;let r (x y z:Pd σ):=∃i∈S∩(U∩V∩W),∃a∈F,∃c∈F,∃f∈F,Hh j (X i) (Y i) (Z i) a c f/\x=(X i,a)/\y=(Y i,c)/\z=(Z i,f);refine⟨_,(G.inter q).inter hw,?_,_,r2 (r2 Q w) K,l+m+n,r,?_,zP⟩;.grind
  .rintro _ _ _ _ _ _⟨i,H,a,Q,c,L,f,hf,ht,rfl,rfl,rfl⟩⟨k,M,d,hd,e,he,g,hg,hs,rfl,rfl,rfl⟩;let t:=(h i H.1).next ht;let s:=(h k M.1).next hs;refine⟨(o i zP k zP c zP f zP e zP g zP a d t s).t ?_,(hn i zP k zP f zP a zP g zP d zP c e ((h i H.1).c.next t)<|(h k M.1).c.next s).t ?_,(P i zP k zP a zP c zP d zP e zP f g ht hs).t ?_⟩<;>gcongr<;>omega:∃U:Set T,IsOpen U/\(S∩U).Nonempty/\∃W∈Y5 (0:R),∃(b:N)(r:Pd σ->Pd σ->Pd σ->Prop),u r b/\∀i∈S∩U,∀a∈W,∀c∈W,∀f∈W,Hh j (X i) (Y i) (Z i) a c f->r (X i,a) (Y i,c) (Z i,f))
abbrev r{A}P (v:A->R){W}(h:W∈Y5 (0:R)):=let e:∀ᶠ t:R in Y5 0,∀i∈P,t*v i∈W:=(r3 P).2 λi hi=>((continuous_id.mul<|Cc).aI _).ev<|xJ h;let n:∀ᶠ t:R in 𝓝[≠] 0,t≠0:=c5;(n.a4<|e.fm c4).ah
end RC.Net
open scoped EuclideanGeometry in
private abbrev E2:=ℝ²
private abbrev F3:=c6 3
private abbrev R2:=R×R
private abbrev RP:=cw R
private abbrev MR (σ:Type*):=cC σ R
private abbrev FS:=bJ
private abbrev FT:=cP
private abbrev Lf:=@r4
private abbrev CT:=@c2
private abbrev Ij:=@IJ
section
open MvPolynomial
namespace RC
variable{T σ:Type*}
def EO (x:T->σ->R)(D:N):=(restrictTotalDegree σ R D).map<|uB λt=>(qS<|x t).toLinearMap
lemma mE{x}{D}{f:T->R}:f∈EO x D↔∃p:MR σ,p.totalDegree<=D/\(λt=>qO (x t) p)=f:=by simp[EO,mem_restrictTotalDegree,c8]
lemma eO(x:T->σ->R){D E}(h:D<=E):EO x D<=EO x E:=λf F=>by grind[mE]
lemma vn(x:T->σ->R)(D):(1:T->R)∈EO x D:=mE.2 ⟨1,zB,zG⟩
lemma VD(x:T->σ->R)(i):(λt=>x t i)∈EO x 1:=mE.2 ⟨X i,zB,zB⟩
lemma kM(x:T->σ->R)(D E):EO x D*EO x E<=EO x (D+E):=ry.2 λf F g G=>by obtain⟨p,P,rfl⟩:=mE.1 F;obtain⟨q,Q,rfl⟩:=mE.1 G;exact mE.2 ⟨p*q,(totalDegree_mul p q).t<|nA P Q,cK zB⟩
lemma eM{x:T->σ->R}{D E:N}{f g}(F:f∈EO x D)(G:g∈EO x E):f*g∈EO x (D+E):=kM x D E<|rC F G
abbrev eP{x:T->σ->R}{D}{f}(F:f∈EO x D)n:=(by induction n with
 |zero=>exact vn ..
 |succ n ih=>grind[eM ih F]:f^n∈EO x (n*D))
end RC
open Module
namespace RC
variable{σ:Type*}
def jn x y (u:R):=(x+u•(y-x):σ->R)
end RC
end
namespace RC
def CS (k:N):cz<|FS N×FS N:={p|p.1⊆k8 k/\p.2⊆k8 k/\Dj p.1 p.2}
structure HY(k:N) where
 a:FS N->E2
 b:FS N->E2
 c:FS N->E2
 z:FS N×FS N->E2
 l:qE a {I|I⊆k8 k}
 d:qE b {I|I⊆k8 k}
 g:qE c {I|I⊆k8 k}
 m:qE z<|CS k
 i:∀p∈CS k,a p.1≠b p.2/\a p.1≠c (p.1∪p.2)/\b p.2≠c (p.1∪p.2)/\vE (a p.1) (z p)=1/\vE (b p.2) (z p)=1/\vE (c<|p.1∪p.2) (z p)=1
end RC
section
open Asymptotics
namespace RC
structure Fm where
 Pn:FS E2
 CN:FS E2
 a:E2->E2
 b:E2->E2
 c:E2->E2
 K:∀x∈CN,a x∈Pn/\b x∈Pn/\c x∈Pn/\a x≠b x/\a x≠c x/\b x≠c x/\vE (a x) x=1/\vE (b x) x=1/\vE (c x) x=1
abbrev cd{p q}n r (T:FS E2):=(by by_contra! h;let⟨x,X,y,Y,z,Z,H,hxz,hyz⟩:=Finset.two_lt_card.1 h;simp at X Y Z;exact(eq_of_dist_eq_of_dist_eq_of_finrank_eq_two zB n H zP zP Z.2.1 zP zP Z.2.2).bD zP zP:#(T.filter λx=>dist x p=r/\dist x q=r)<=2)
lemma KG(P):∃F:Fm,F.Pn=P/\Erdos104.unitCircleCount P<=#F.CN:=by
 let S:={s:Sphere E2|s.radius=1/\3<={p∈(P:cz E2)|p∈s}.ncard};let f:qE Sphere.center S:=λs x t y e=>Sphere.ext e<|x.1.t y.1.s;change∃F:Fm,F.Pn=P/\S.ncard<=#F.CN;rw[<-f.ncard_image];rcases (Sphere.center '' S).infinite_or_finite with h|h;·exact⟨⟨P,∅,id,id,id,zB⟩,rfl,by rw[h.ncard];exact zr _⟩
 have H(x)(X:x∈h.toFinset):∃a b c:E2,a∈P/\b∈P/\c∈P/\a≠b/\a≠c/\b≠c/\vE a x=1/\vE b x=1/\vE c x=1:=by obtain⟨s,⟨u,v⟩,rfl⟩:=h.mem_toFinset.1 X;obtain⟨a,b,c,w⟩:=(Set.two_lt_ncard_iff (P.a6.subset (Set.sep_subset _ (·∈s)))).1 v;simp[mem_sphere,u] at w;exact⟨a,b,c,by tauto⟩
 choose! a b c e using H;exact⟨⟨P,h.toFinset,a,b,c,e⟩,rfl,(Set.ncard_eq_toFinset_card _ h).le⟩
lemma YX(s:∀E:R,0<E->∃N:N0,∀F:Fm,N<=#F.Pn->(#F.CN:R)<=E*(#F.Pn:R)^2):type_of%@Erdos104.erdos_104:=by apply IsLittleO.of_bound;intro E e;let⟨N,h⟩:=s E e;apply f1<|ET N;intro n H;rw[t3<|zG,t3<|zG];exact(CL.2<|csSup_le'<|by rintro k⟨P,hP,rfl⟩;obtain⟨F,rfl,c⟩:=KG P;subst n;grind[Nat.le_floor<|h F H]).t<|uf zG
def Opp (P:FS E2)x:=∃p∈P,∃q∈P,vE p q=2/\vE p x=1/\vE q x=1
def Fm.ke (F:Fm)(S:E2->Prop)[DecidablePred S]:Fm:=
  { F with CN:=F.CN.filter S
           K:=λx X=>F.K x ze}
def Fm.l (F:Fm):Prop:=∀x∈F.CN,¬Opp F.Pn x
end RC
end
namespace RC
structure SF(G F:Fm):Prop where
 Pn:G.Pn⊆F.Pn
 CN:G.CN⊆F.CN
 a:G.a=F.a
 b:G.b=F.b
 c:G.c=F.c
lemma SF.trans{G H F}(h:SF G H)(p:SF H F):SF G F:=⟨h.Pn.t p.Pn,h.CN.t p.CN,h.a.t p.a,h.b.t p.b,h.c.t p.c⟩
lemma SF.l{G F}(h:SF G F)(s:F.l):G.l:=λw W=>by rintro⟨p,P,q,Q,d⟩;exact s w (h.CN W) ⟨p,h.Pn P,q,h.Pn Q,d⟩
def Fm.P (F:Fm)S (hs:S⊆F.CN):=({F with CN:=S,K:=λz Z=>F.K z<|zQ}:Fm)
lemma Fm.p(F)(S)(s):SF (F.P S s) F:=⟨zG,s,rfl,rfl,rfl⟩
namespace Ag
def Par (F:Fm)(u v:E2->E2):Prop:=∀w∈F.CN,u w∈F.Pn/\v w∈F.Pn/\u w≠v w/\vE (u w) w=1/\vE (v w) w=1
variable{F:Fm}{u v b:E2->E2}
lemma Par.f(h:Par F u v):Par F v u:=λw W=>let⟨hu,hv,he,hd,hd'⟩:=h w W;by tauto
lemma pA(F):Par F F.a F.b:=λw W=>by simp_all[F.K w W]
lemma V(F):Par F F.a F.c:=λw W=>by simp_all[F.K w W]
lemma BC(F):Par F F.b F.c:=λw W=>by simp_all[F.K w W]
def row (F:Fm)(b:E2->E2)p:=F.CN.filter λw=>b w=p
@[simp] lemma mR{p w}:w∈row F b p↔w∈F.CN/\b w=p:=mf
lemma Par.W(h:Par F b u)(p q):#((row F b p).filter λz=>u z=q)<=2:=by
 by_cases r:p=q;·rw[k4<|λw W=>let⟨W,B⟩:=mR.1 W;by grind[(h w W).2.2.1]];simp
 apply Ln _<|cd r 1 F.CN;apply Cl;intro z Z;let⟨W,V⟩:=mf.1 Z;let⟨W,U⟩:=mR.1 W;exact mf.2 ⟨W,by grind[h z W,dc p z],by grind[h z W,dc q z]⟩
lemma Par.c(h:Par F u v)(T A B)(hs:T⊆F.CN)(m:∀w∈T,u w∈A/\v w∈B):#T<=2*#A*#B:=by
 rw[ma,<-Pr];apply CI (f:=λz=>(u z,v z))
 <|ze;rintro⟨p,q⟩ _;apply Ln _<|h.W p q;exact Cl λz Z=>zQ
end Ag
namespace Y4
structure Prt(S:FS E2) where
 a:E2->E2
 i:qE a S
 M:∀x∈S,∀y∈S,x≠a y
structure Lift(F:Fm)(S:FS E2) where
 sub:S⊆F.CN
 A:Prt<|S.image F.a
 B:Prt<|S.image F.b
 C:Prt<|S.image F.c
 first:∀z∈S,∃w∈F.CN,F.a w=A.a (F.a z)/\F.b w=F.b z/\F.c w=C.a (F.c z)
 scn:∀z∈S,∃w∈F.CN,F.a w=F.a z/\F.b w=B.a (F.b z)/\F.c w=C.a (F.c z)
structure Pattern(k:N)(u v w:E2->E2)(S:FS E2) where
 a:FS N->E2
 b:FS N->E2
 c:FS N->E2
 i:qE a {I|I⊆k8 k}
 d:qE b {I|I⊆k8 k}
 s:qE c {I|I⊆k8 k}
 H:∀p∈CS k,∃z∈S,u z=a p.1/\v z=b p.2/\w z=c (p.1∪p.2)
section
variable{k:N}
section
variable{S:FS E2}
section
variable{F:Fm}{u v w:E2->E2}
def stt{z}hz u v w:=(let i (x:E2):qE (λ_=>x) ..:=zB;⟨λ_=>u z,λ_=>v z,λ_=>w z,i _,i _,i _,zQ ⟩:Pattern 0 u v w S)
section
variable(T:Pattern k u v w S){I:FS N}(t:I⊆k8 k)
include T I t
lemma Pattern.left:T.a I∈S.image u/\T.c I∈S.image w:=let⟨z,hz,ha,_,hc⟩:=T.H (I,∅) ⟨t,k9 _,zB⟩;zQ
lemma Pattern.right:T.b I∈S.image v:=let⟨z,Z,_,b,_⟩:=T.H (∅,I) ⟨k9 _,t,zB⟩;zQ
end
def m (k:N)(f:FS N->E2)(g:E2->E2)(I:FS N):E2:=if k∈I then g<|f<|I.erase k else f<|I.erase k
private lemma D{I:FS N}(hI:I⊆k8 (k+1)):I.erase k⊆k8 k:=zP
lemma Prt.e(P:Prt S)(f:FS N->E2)(i:qE f {I|I⊆k8 k})(F:∀I,I⊆k8 k->f I∈S):qE (m k f P.a) {I|I⊆k8 (k+1)}:=by intro I p J j e;let a:=D p;let b:=D j;have:=i a b;have:=P.i (F _ a)<|F _ b;have:=P.M;grind[m,insert_erase,erase_eq_of_notMem]
def Lift.e (L:Lift F S)(T:Pattern k F.a F.b F.c S):Pattern (k+1) F.a F.b F.c F.CN:=by
 use m k T.a L.A.a,m k T.b L.B.a,m k T.c L.C.a,L.A.e _ T.i<|λ_ h=>(T.left h).1,L.B.e _ T.d<|λ_ h=>T.right h,L.C.e _ T.s<|λ_ h=>(T.left h).2;rintro⟨I,J⟩⟨H,p,d⟩;let⟨z,Z,a,b,c⟩:=T.H (I.erase k,J.erase k) ⟨D H,D p,(Disjoint.mono zP zP d)⟩;by_cases i:k∈I;·simpa[m,i,lv.1 d i,true_or,dg,da,lf,a,b,c] using L.first z Z
 ·by_cases j:k∈J;·simpa[m,i,j,dg,da,lf,a,b,c] using L.scn z Z
  ·use z,L.sub Z;simp only[m,lh,i,j,or_self,da,lf,a,b,c,and_self]
def Pattern.t (T:Pattern k F.a F.b F.c F.CN):HY k:=by
 choose! z Z using T.H;use T.a,T.b,T.c,z,T.i,T.d,T.s
 ·intro p P q Q E;let e:=(Z p P).2;rw[E] at e;exact pV (T.i P.1 Q.1<|zP)
  <|T.d P.2.1 Q.2.1<|zP
 ·intro p P;let⟨m,a,b,c⟩:=Z p P;rw[<-a,<-b,<-c];exact(F.K _ m).2.2.2
abbrev K α:=α×α×α
end
def g{α:Type*}(F:Fm)(f:E2->α)(z:E2):K α:=(f<|F.a z,f<|F.b z,f<|F.c z)
abbrev y m:=K (c6 m)×K (c6 m)
def G{m}(T:FS ..)(s:y m):=s.1∈T/\(s.2.1,s.1.2.1,s.2.2.2)∈T/\(s.1.1,s.2.2.1,s.2.2.2)∈T/\s.1.1≠s.2.1/\s.1.2.1≠s.2.2.1/\s.1.2.2≠s.2.2.2
end
variable{α β:Type*}
section
variable{m:N}
lemma po[FT β][dk β][b6 β](S)(f:α->β):∃b:β,#S<=qh β*#(S.filter λx=>f x=b):=let⟨b,_,B⟩:=lF lz λj=>#(S.filter λx=>f x=j) ly;⟨b,by calc _=∑j:β,#(S.filter ..):=by simp[Ff]
  _<=∑_:β,#(S.filter ..):=ss B
  _=_:=zB⟩
lemma nF[b6 β](S:FS α)(f:α->β)(M:0< m)(h:∀i,#(S.filter λx=>f x=i)<=m):∃r:α->c6 m,∀x∈S,∀y∈S,f x=f y->r x=r y->x=y:=by
 let E (i:β):∃e:α->c6 m,qE e ↑(S.filter λx=>f x=i):=by
  let T:=S.filter λx=>f x=i;let⟨u⟩:=w0 (α:=T) (β:=c6 m)
   (zQ);use λx=>if hx:x∈T then u ⟨x,hx⟩ else⟨0,M⟩,?_;intro x hx y hy heq;aesop
 choose e E using E;use λx=>e (f x) x;aesop
variable{F:Fm}{S:FS E2}
structure Lnr(F:Fm)(S:FS E2):Prop where
 a:qE (λz=>(F.a z,F.b z)) S
 A:qE (λz=>(F.a z,F.c z)) S
 b:qE (λz=>(F.b z,F.c z)) S
private lemma l{u v}(h:Ag.Par F u v):∃r:E2->c6 2,∀x∈F.CN,∀y∈F.CN,(u x,v x)=(u y,v y)->r x=r y->x=y:=by apply nF F.CN (λz=>(u z,v z)) (by decide);rintro⟨a,b⟩;simpa[Ag.row,filter_filter] using h.W a b
lemma Iz(F:Fm):∃T⊆F.CN,#F.CN<=8*#T/\Lnr F T:=by
 let⟨r,P⟩:=l<|Ag.pA F;let⟨s,p⟩:=l<|Ag.V F;let⟨t,q⟩:=l<|Ag.BC F;let⟨i,Q⟩:=po F.CN λz=>(r z,s z,t z);use F.CN.filter<|λz=>(r z,s z,t z)=i,fu ..,?_,?_,?_,?_;·simpa using Q
 all_goals intro x h y k E;obtain⟨a,b⟩:=mf.1 h;obtain⟨c,d⟩:=mf.1 k;grind
abbrev B:=K E2
structure Z8(F:Fm)(S:FS E2)(m:N) where
 P:FS E2
 c:E2->E2
 pos:E2->c6 m
 sub:S⊆F.CN
 M:∀z∈S,F.a z∈P/\F.b z∈P/\F.c z∈P
 u:∀x∈P,∀y∈P,c x=c y->pos x=pos y->x=y
 i:Lnr F S
namespace Z8
variable(R:Z8 F S m)
def Y9:=g F R.c
def n:=g F R.pos
def f (i:B):=S.filter λz=>R.Y9 z=i
def x i:=(R.f i).image R.n
lemma d{i}{j}:j∈R.x i↔∃z∈S,R.Y9 z=i/\R.n z=j:=by grind[x,f]
lemma v{x y}(X:x∈S)(Y:y∈S)(h:R.Y9 x=R.Y9 y):(R.pos (F.a x)=R.pos (F.a y)->F.a x=F.a y)/\(R.pos (F.b x)=R.pos (F.b y)->F.b x=F.b y)/\(R.pos (F.c x)=R.pos (F.c y)->F.c x=F.c y):=by have:=R.M _ X;have:=R.M _ Y;simp[Y9,g] at h;grind[R.u]
lemma Zj(i):#(R.x i)=#(R.f i):=by apply lG;intro x h y H E;obtain⟨X,P⟩:=mf.1 h;obtain⟨Y,Q⟩:=mf.1 H;have:=R.v X Y zP;simp[n,g] at E;grind[R.i.a X Y zP]
def a i x:=vT (λz=>(R.c z,R.pos z)) R.P (R.c x,i)
def J i j x y:=x∈R.P/\R.pos x=i/\y∈R.P/\R.c y=R.c x/\R.pos y=j
lemma A{i j}{x y}(h:R.J i j x y):y=R.a j x:=by
 let A:qE (λz=>(R.c z,R.pos z)) R.P:=by intro u U v V w;apply R.u _ U _ V<;>grind
 obtain⟨_,_,Y,c,rfl⟩:=h;unfold a;rw[<-c];exact(A.leftInvOn_invFunOn Y).s
lemma s{i}{x y}(h:R.J i i x y):y=x:=by grind[J,R.u]
def q (U:FS E2)i j (h:∀x∈U,i≠j/\∃y,R.J i j x y):Prt U:=by
 let w (x)(H:x∈U):R.J i j x<|R.a j x:=by let⟨y,e⟩:=(h x H).2;rw[<-R.A e];exact e
 use R.a j
 ·intro x X y Y e;let a:=w x X;let b:=w y Y;apply R.u _ a.1 _ b.1<;>grind[J]
 ·intro x X y Y e;grind[J]
end Z8
end
open SimpleGraph SimpleGraph.TripartiteFromTriangles
variable{m:N}
private lemma Qu(T:FS<|K<|c6 m)[ExplicitDisjoint T]:#T<=m^2:=by
 have h:#T<=#(lz:FS<|c6 m×c6 m):=by apply cO (λt=>(t.1,t.2.1)) zB;rintro⟨a,b,c⟩ H⟨x,y,z⟩ h2 h;obtain⟨rfl,rfl⟩:=wF h;exact pV rfl<|pV rfl<|ExplicitDisjoint.inj₂ H h2
 simpa[lI,dD,cf,sq] using h
lemma S(d)(hδ:0<d):∃N:N0,∀m:N0,N<=m->∀T:FS<|K<|c6 m,ExplicitDisjoint T->d*(m:R)^2<=#T->∃s:y m,G T s:=by
 let c:=triangleRemovalBound<|d/9;let C:0<c:=zR;let⟨N,n⟩:=eg<|1/c;use N;intro m M T hd hT;let t:=(Di C).1<|n.te<|CL.2 M;by_contra H;let:NoAccidental T:=by constructor;intro a A b p c P q Q u;by_contra! h;exact H ⟨((a,b,P),(A,p,c)),u,q,Q,h.1,zP,zP ⟩
 let B:=(show (graph T).FarFromTriangleFree<|d/9 by apply farFromTriangleFree;simp;grind).le_card_cliqueFinset;rw[card_triangles] at B;apply(B.t<|show (#T:R)<=(m:R)^2 by exact_mod_cast Qu T).not_gt;calc _<(m:R)*c*(m:R)^2:=by simpa using dq t<|So<|dn zP C.le
  _=c*(m:R)^3:=zO
  _<=_:=by gcongr;simp only[qi,cf];omega
namespace Z8
variable{F:Fm}{S:FS E2}(R:Z8 F S m)
lemma D(i):ExplicitDisjoint<|R.x i:=by
 constructor<;>intro a b c a' H h<;>obtain⟨x,X,P,E⟩:=R.d.1 H<;>obtain⟨y,Y,q,p⟩:=R.d.1 h<;>obtain⟨A,B,C⟩:=R.v X Y zP<;>simp[n,g] at E p;·grind[R.i.b X Y zP]
 ·grind[R.i.A X Y zP]
 ·grind[R.i.a X Y zP]
def b:=S.image R.Y9
def Lg δ:=R.b.filter λi=>δ*(m:O)^2<=#(R.x i)
end Z8
end
open SimpleGraph SimpleGraph.TripartiteFromTriangles
variable{m:N}
namespace Z8
variable{F:Fm}{S:FS E2}(R:Z8 F S m)
lemma V(M:0< m)(d)(hδ:0<d)(t:∀T:FS<|K<|c6 m,ExplicitDisjoint T->d*(m:O)^2<=#T->∃s:y m,G T s):∃U:FS E2,dk (Lift F U)/\(#S:O)<=d*(m:O)^2*#R.b+(m:O)^8*#U:=by
 let:NeZero m:=⟨M.a9⟩;let Q:∀i∈R.Lg d,∃s:y m,G (R.x i) s:=λi H=>t _ (R.D i) (mf.1 H).2;choose! sh hsh using Q;let⟨s,P⟩:=po (R.Lg d) sh;let T:=(R.Lg d).filter λi=>sh i=s;let f (i)(H:i∈T):G (R.x i) s:=(mf.1 H).2▸hsh i (mf.1 H).1;let⟨U,j,l⟩:∃U:FS E2,#T<=#U/\Nonempty (Lift F U):=by
  let U:=S.filter λz=>R.Y9 z∈T/\R.n z=s.1;let u(z)(Z:z∈U):z∈S/\R.Y9 z∈T/\R.n z=s.1:=mf.1 Z;let e(z)(Z:z∈U)(r:K<|c6 m)(V:r∈R.x (R.Y9 z)):∃w∈F.CN,R.J s.1.1 r.1 (F.a z) (F.a w)/\R.J s.1.2.1 r.2.1 (F.b z) (F.b w)/\R.J s.1.2.2 r.2.2 (F.c z) (F.c w):=by let⟨P,_,E⟩:=u z Z;let⟨w,W,c,H⟩:=R.d.1 V;rw[<-E,<-H];use w,R.sub W;have:=R.M _ P;have:=R.M _ W;simp[Y9,g,J,n] at c⊢;tauto
  let r(z)(Z:z∈U):=f _ (u _ Z).2.1;let p(z)(Z:z∈U):=e z Z _ (r z Z).2.1;let q(z)(Z:z∈U):=e z Z _ (r z Z).2.2.1;let A:=R.q (U.image F.a) s.1.1 s.2.1<|lJ.2 λz hz=>let⟨w,_,v⟩:=p z hz;⟨(r z hz).2.2.2.1,_,v.1⟩;let B:=R.q (U.image F.b) s.1.2.1 s.2.2.1<|lJ.2 λz hz=>let⟨w,_,v⟩:=q z hz;⟨(r z hz).2.2.2.2.1,_,v.2.1⟩;let C:=R.q (U.image F.c) s.1.2.2 s.2.2.2<|lJ.2 λz hz=>let⟨w,_,v⟩:=p z hz;⟨(r z hz).2.2.2.2.2,_,v.2.2⟩;refine⟨U,?_,⟨⟨λz hz=>R.sub (u z hz).1,A,B,C,?_,?_⟩⟩⟩
  ·exact CJ R.Y9 λi H=>let⟨z,hz,e,D⟩:=R.d.1 (f i H).1;⟨z,mf.2 ⟨hz,e.s▸H,D⟩,e⟩
  ·intro z hz;obtain⟨w,W,Q,e,k⟩:=p z hz;exact⟨w,W,R.A Q,R.s e,R.A k⟩
  ·intro z hz;obtain⟨w,W,e,Q,k⟩:=q z hz;exact⟨w,W,R.s e,R.A Q,R.A k⟩
 have c:qh (y m)=m^6:=by simp;ring
 rw[c] at P;have h:(#(R.Lg d):O)<=(m:O)^6*#U:=by exact_mod_cast P.t<|NM _ j
 refine⟨U,l,(show (#S:O)<=d*(m:O)^2*#R.b+(m:O)^2*#(R.Lg d) from by
  have e:∑i∈R.b,#(R.x i)=#S:=by simp_rw[Zj];exact(Cq (f:=R.Y9) λ_ x=>Mo R.Y9 x).s
  calc _=∑i∈R.b,(#(R.x i):O):=by exact_mod_cast e.s
   _<=∑i∈R.b,(d*(m:O)^2+if d*(m:O)^2<=#(R.x i) then(m:O)^2 else 0):=by
    refine ss λi _=>?_;split_ifs with h
    ·apply le_add_of_nonneg_of_le zR;have:=R.D i;exact_mod_cast Qu<|R.x i
    ·grind
   _=_:=by rw[Sa,<-sF,sK,sK,nm];unfold Lg;ring).t<|aA LR ?_⟩;nlinarith
end RC.Y4.Z8
section
open scoped ComplexConjugate
namespace RC
def On{K}[ds K](τ:K≃+*K)x u:=(x-u)*(τ x-τ u)=1
structure Hg(K:Type*)[ds K](τ:K≃+*K) where
 a:FS R->K
 b:FS R->K
 c:FS R->K
 z:FS R->FS R->K
 ia:Ij a
 ib:Ij b
 ic:Ij c
 W:∀{I J I' J'},Dj I J->Dj I' J'->z I J=z I' J'->I=I'/\J=J'
 l:∀I J,Dj I J->(a I≠b J/\a I≠c (I∪J)/\b J≠c (I∪J))/\On τ (a I) (z I J)/\On τ (b J) (z I J)/\On τ (c<|I∪J) (z I J)
namespace Lift
def pt:=Complex.orthonormalBasisOneI.repr.symm
lemma T:Ij pt:=pt.injective
def n S (x:R):=if h:x∈S then(S.equivFin ⟨x,h⟩).1 else#S
lemma v(S):qE (n S) S:=λx X y Y e=>by change x∈S at X;change y∈S at Y;rw[n,n,Df X,Df Y] at e;grind[S.equivFin.injective<|Fin.ext e]
def M (S I:FS R):=I.image<|n S
lemma c{S I}(h:I⊆S):M S I⊆k8 #S:=image_subset_iff.2 λx X=>lN.2<|by simp[n,Df<|h X]
lemma G{S I J}(i:I⊆S)(j:J⊆S)(E:M S I=M S J):I=J:=image_injOn_powerset_of_injOn (v S) zP zP E
lemma B{S I J}(i:I⊆S)(j:J⊆S)(d:Dj I J):(M S I,M S J)∈CS #S:=by use c i,c j,lv.2 ?_;intro k h K;obtain⟨x,X,rfl⟩:=mi.1 h;let⟨y,Y,e⟩:=mi.1 K;grind[disjoint_left,v S _ zP e▸Y]
def U:Ultrafilter<|FS R:=qb aT
abbrev K:=Germ (U:dA<|FS R) ℂ
lemma A(I):∀ᶠ S in (U:dA<|FS R),I⊆S:=(ET I).fm<|qe aT
def t (f:FS R->ℂ):K:=(f:K)
def j:K≃+*K:=by
 refine{toFun:=wj conj,invFun:=wj conj,left_inv:=?_,right_inv:=?_,map_mul':=?_,map_add':=?_};all_goals rintro⟨x⟩;try rintro⟨y⟩
 all_goals exact wb.2<|Eventually.of_forall λS=>by simp
lemma m{f g:FS R->E2}(h:∀ᶠ S in (U:dA<|FS R),vE (f S) (g S)=1):On j (t λS=>pt<|f S)<|t λS=>pt<|g S:=wb.2<|h.m λS s=>(by rw[<-Ms conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,<-DQ,pt.isometry.dist_eq,s,dC,Complex.ofReal_one]:(pt (f S)-pt (g S))*(conj _-conj (pt<|g S))=1)
def r (g:N->FS N->E2)I:=t λS=>pt<|g #S (M S I)
lemma y(g)(h:∀k,qE (g k) {I|I⊆k8 k}):Ij<|r g:=by exact λI J e=>let⟨S,i,j,E⟩:=((A I).a4<|(A J).a4<|wb.1 e).ah;G i j<|h _ (c i) (c j)<|T E
def d (H:∀k,HY k):Hg K j where
 a:=r λk=>(H k).a;b:=r λk=>(H k).b;c:=r λk=>(H k).c;z I J:=t λS=>pt<|(H #S).z (M S I,M S J);ia:=y _ λk=>(H k).l;ib:=y _ λk=>(H k).d;ic:=y _ λk=>(H k).g;W:=by intro I J U v d D e;let⟨S,p,P,q,Q,V⟩:=((A I).a4<|(A J).a4<|(A U).a4<|(A v).a4<|wb.1 e).ah;let⟨E,u⟩:=wF<|(H _).m (B p P d) (B q Q D)<|T V;use G p q E,G P Q u
 l I J d:=by let h:=((A I).a4<|A J).m<|λS s=>(H #S).i _<|B s.1 s.2 d;let n{f g:FS R->E2}(p:∀ᶠ S in (U:dA<|FS R),f S≠g S):t (λS=>pt<|f S)≠t (λS=>pt<|g S):=λe=>let⟨S,P,E⟩:=(p.a4<|wb.1 e).ah;P<|T E;exact⟨⟨n<|h.m λ_ x=>x.1,n<|f1 h<|λS w=>by grind[M,lR],n<|f1 h<|λS w=>by grind[M,lR]⟩,m<|h.m λ_ x=>x.2.2.2.1,m<|h.m λ_ x=>x.2.2.2.2.1,m<|f1 h<|λS w=>by grind[M,lR]⟩
open Polynomial
def S:ℂ→+*K where toFun:=Germ.const;map_zero':=rfl;map_one':=rfl;map_add' _ _:=rfl;map_mul' _ _:=rfl
instance i:dF K:=charZero_of_injective_ringHom S.injective
lemma f(i:∀(L:Type)[ds L][dF L][dO L](τ:L≃+*L),IV τ->Hg L τ->False):∃k:N,IsEmpty<|HY k:=by by_contra! h;let:=(by
 let H:(FS R->ℂ)→+*K:=Germ.coeRingHom _;apply u8;intro p m i;obtain⟨f,rfl⟩:=oe H (λy=>wq y zG) p;let n:=(f.map H).natDegree;let F:=Pi.evalRingHom<|λ_:FS R=>ℂ;let Q (S:FS R)(h:f.coeff n S=1):∃r:ℂ,(f.map<|F S).eval r=0:=u7 (f.map<|F S)
   <|degree_ne_of_natDegree_ne ((m.natDegree_pos_of_not_isUnit i.not_isUnit).te<|le_natDegree_of_ne_zero<|by rw[coeff_map];exact h.bt oz).a9;choose! r P using Q;use H r;rw[eval_map,oc];apply wb.2;apply f1<|wb.1 (show H (f.coeff n)=1 by rw[<-coeff_map];exact m);intro S s;let e:=P S s;rw[eval_map] at e;change F S (f.eval r)=0;rwa[<-oc]:IsAlgClosed K);exact i K j (λz=>j.left_inv z)<|d λk=>si<|h k
end RC.Lift
end
namespace RC
section
variable{L:Type*}[ds L][dF L]
def An (S:FS L)(x:L):=Ib (tD QQ (S:cz L)) x
def o (S:FS L):N:=((u4 QQ L).eRk (S:cz L)).toNat
lemma aQ(S):{x|An S x}=(u4 QQ L).closure S:=by rw[u5];rfl
lemma aM{S}{x:L}(h:x∈S):An S x:=by grind[aQ,(AlgebraicIndependent.matroid QQ L).subset_closure S zB h]
lemma An.trn{S T}{x:L}(h:An S x)(g:∀y∈S,An T y):An T x:=q7 (λy Y=>g y Y.1) h
abbrev An.mono{S T}{x:L}(h:An S x)(hST:S⊆T):=h.trn λ_ y=>aM<|hST y
lemma QK(S:FS L):qG {x|An S x}:=by
 let hc:dW<|tD QQ (S:cz L):=by let:dW<|cC ↥(S:cz L) QQ:=xB _ (qT _ QQ).repr.toEquiv.symm;rw[tF];exact qF _
 exact Algebraic.countable _ L
lemma rK(S:FS L):(u4 QQ L).eRk (S:cz L)≠⊤:=zB
lemma Nb(S:FS L):o S<=#S:=by simpa[o] using wY ((u4 QQ L).eRk_le_encard S) zB
lemma Dm{S T:FS L}(h:∀x∈S,An T x):o S<=o T:=let M:=u4 QQ L;wY ((M.eRk_mono<|by grind[aQ]).tq<|M.eRk_closure_eq T)<|zB
abbrev dM{S T:FS L}(h:S⊆T):=Dm λ_ x=>aM<|h x
lemma Db(S T:FS L):o (S∩T)+o (S∪T)<=o S+o T:=by let e:=(u4 QQ L).eRk_inter_add_eRk_union_le S T;rw[<-coe_inter,<-coe_union] at e;let h:=wY e zB;rwa[wZ (rK _)<|rK _,wZ (rK _)<|rK _] at h
lemma Tu(S T:FS L):o (S∪T)<=o S+o T:=(Nat.le_add_left ..).t<|Db S T
lemma dI{S}{x:L}(h:¬An S x):o (vv x S)=o S+1:=by unfold o;rw[coe_insert,Matroid.eRk_insert_eq_add_one<|by rw[<-aQ];trivial,wZ zB zB];simp
variable{T:L≃+*L}
omit[dF L] in
lemma On.symm{x u}(h:On T x u):On T u x:=by grind[On]
lemma OU{S}{x y u w z v:L}(X:x≠y)(H:An S x)(Y:An S y)(p:An S w)(P:An S z)(h:(x-u)*(w-v)=1)(k:(y-u)*(z-v)=1):An S u:=by
 unfold An at*;let he:=(d5<|nZ.2<|show w≠z by grind).2 (by grind:(x-u)*(y-u)*(w-z)=y-x);let q:(u-(x+y)/2)^2=(x-y)^2/4+(y-x)/(w-z):=zP;let c:=by simpa using d3 (R:=tD QQ (S:cz L)) (A:=L) 2
 let C:=by simpa using d3 (R:=tD QQ (S:cz L)) (A:=L) 4
 grind[dm,aC,(q8 (n:=2) zB (by rw[q,dm,dm<|y-x];exact(((H.sub Y).pow _).mul C.inv).add<|(Y.sub H).mul (p.sub P).inv)).add<|(H.add Y).mul c.inv]
def Kn (T:L≃+*L)S x:=An S x/\An S (T x)
lemma Kn.o{S}{x y u}(X:Kn T S x)(Y:Kn T S y)(H:x≠y)(h:On T x u)(k:On T y u):Kn T S u:=let U:=OU H X.1 Y.1 X.2 Y.2 h k;⟨U,by rw[show T u=T x-(x-u)⁻¹ by grind[eq_inv_of_mul_eq_one_right h]];exact q9 X.2<|rb<|q9 X.1 U⟩
end
variable{L:Type*}[ds L][dF L]
lemma DG{K K'}(h:K⊆K')(X:FS L):o (K'∪X)+o K<=o K'+o (K∪X):=by let H:=Db K'<|K∪X;rw[show K'∪(K∪X)=K'∪X by grind] at H;rw[aD];exact(add_le_add_left (dM zP) _).t H
lemma dG{K K' X:FS L}{d}(h:K⊆K')(hk:o (K∪X)<=o K+d):o (K'∪X)<=o K'+d:=by grind[DG h X]
def Stb (τ:L≃+*L)(K:FS L):=∀x∈K,τ x∈K
omit[dF L] in
lemma Stb.u{t}{K V:FS L}(h:Stb t K)(h':Stb t V):Stb t<|K∪V:=λx hx=>zQ
def CV (X S:FS L):=∀x∈X,An S x
namespace CV
variable{X Y S T:FS L}
lemma o(h:X⊆S):CV X S:=λ_ x=>aM<|h x
lemma mono(h:CV X S)(p:S⊆T):CV X T:=λx H=>(h x H).mono p
lemma u(h:CV X S)(p:CV Y S):CV (X∪Y) S:=λx H=>(lh.1 H).bD (h x)<|p x
end CV
structure Td(K X Y P:FS L):Prop where
 x:CV P<|K∪X∪Y
 p:CV Y<|K∪X∪P
 y:CV X<|K∪Y∪P
namespace Td
variable{K X Y P:FS L}(h:Td K X Y P)
include h
lemma symm:Td K Y X P:=⟨by grind[lS,h.x],h.y,h.p⟩
end Td
namespace Hg
section
variable{k:L≃+*L}(T:Hg L k){I J R:FS O}{S:FS L}
def w (I:FS O):FS L:={T.a I,k<|T.a I,T.b I,k<|T.b I,T.c I,k<|T.c I}
omit[dF L] in
lemma u(ht:IV k)(I:FS O):Stb k<|T.w I:=by intro x hx;simp[w,lY] at*;bound
lemma K:CV (T.w I) S↔ Kn k S (T.a I)/\Kn k S (T.b I)/\Kn k S (T.c I):=by simp[w,CV,Kn,and_assoc]
lemma H(h:Dj I J)(ne:I≠J) {S:FS L}(i:Kn k S<|T.a I)(j:Kn k S<|T.b I) (r:Kn k S<|T.a J)(s:Kn k S<|T.b J):Kn k S<|T.c<|I∪J:=by
 let⟨p,a,b,c⟩:=T.l I J h;let⟨P,d,e,f⟩:=T.l J I h.symm;rw[l0 J I] at f;exact(i.o s p.1 a b).o (r.o j P.1 d e) (λt=>ne (T.W h h.symm t).1) c.symm f.symm
lemma d(h:Dj I J)(ne:I≠J) (i:CV (T.w I) S)(j:CV (T.w J) S):Kn k S<|T.c<|I∪J:=T.H h ne (T.K.1 i).1 (T.K.1 i).2.1 (T.K.1 j).1 (T.K.1 j).2.1
def Pin S I J:=Dj I J/\CV (T.w J) S/\Kn k S (T.c<|I∪J)
lemma B(h:T.Pin S I J)(g:T.Pin S I R)(ne:J≠R) (e:CV (T.w ∅) S)(i:I.Nonempty):CV (T.w I) S:=by
 let H (U:FS O)(u:T.Pin S I U):Kn k S (T.z I U)/\Kn k S (T.z U I):=by let⟨P,_,b,c⟩:=T.l I U u.1;let⟨p,d,_,f⟩:=T.l U I u.1.symm;rw[l0 U I] at p f;let⟨x,y,_⟩:=T.K.1 u.2.1;exact⟨y.o u.2.2 P.2.2 b c,x.o u.2.2 p.2.1 d f⟩
 let a:=(H J h).1.o (H R g).1 (λt=>ne (T.W h.1 g.1 t).2) (T.l _ _ h.1).2.1.symm (T.l _ _ g.1).2.1.symm;let b:=(H J h).2.o (H R g).2 (λt=>ne (T.W h.1.symm g.1.symm t).1) (T.l _ _ h.1.symm).2.2.1.symm (T.l _ _ g.1.symm).2.2.1.symm;let⟨x,y,_⟩:=T.K.1 e;exact T.K.2 ⟨a,b,by simpa using T.H (disjoint_empty_right _) i.ne_empty a b x y⟩
def s:=T.w ∅∪T.w {0}∪T.w {1}∪T.w {0,1}
def F (I:FS O):=I.Nonempty/\0∉I/\1∉I
lemma A(h:T.s⊆S):CV (T.w ∅) S/\CV (T.w {0}) S/\ CV (T.w {1}) S/\CV (T.w {0,1}) S:=by simp only[s,union_subset_iff] at h;exact⟨.o zG,.o zP,.o zG,.o h.2⟩
lemma shf (h:T.s⊆S) (i:F I) (a:CV (T.w I) S):CV (T.w<|vv 0 I) S:=by
 let⟨e,z,o,d⟩:=T.A h;let⟨_,u,v⟩:=i;refine T.B ⟨zB,e,?_⟩ ⟨by simp[v],o,?_⟩ (zB) e (zB);·simpa using T.d (by simp[u]) (zP) a z
 ·simpa[l2] using T.d (by simp[u,v]) (zP) a d
lemma g (h:T.s⊆S) (i:F I) (j:F J) (e:Dj I J) (a:CV (T.w I) S) (b:CV (T.w J) S):CV (T.w<|I∪J) S:=by
 let E:=(T.A h).1;refine T.B (R:={0}) ⟨zB,E,?_⟩ ⟨by simp[i.2.1,j.2.1],(T.A h).2.1,?_⟩ (zB) E<|i.1.mono SU;·simpa using T.d e (by grind[i.1.ne_empty]) a b
 ·simpa using T.d (by simp[e,j.2.1]) (by grind[j.2.1]) (T.shf h i a) b
lemma r (h:T.s⊆S) (H:F I) (p:F J) (e:Dj I J) (a:CV (T.w J) S) (b:CV (T.w<|I∪J) S):CV (T.w I) S:=by
 let i:=H.2.1;let j:=p.2.1;refine T.B ⟨e,a,(T.K.1 b).2.2⟩ (R:=vv 0 J) ⟨by simp[e,i],T.shf h p a,?_⟩ (by grind) (T.A h).1 H.1;simpa using T.d (by simp[i,j]) (by let h:0∉I∪J:=(by simp[i,j]);grind) b (T.A h).2.1
lemma t{K}(h:T.s⊆K) (i:F I) (j:F J) (e:Dj I J):Td K (T.w I) (T.w J)<|T.w<|I∪J:=by refine⟨T.g zP i j e (.o<|zP) (.o sU),T.r zP j i zP (.o<|zP) ?_,T.r zP i j e (.o<|zP) (.o sU)⟩;rw[l0 J I];exact .o sU
end
variable{t:L≃+*L}(T:Hg L t)
def AV (B:cz R)(I:FS R):=I.Nonempty/\∀x∈I,x∉B
lemma AV.mono{B b}{I}(h:AV B I)(H:b⊆B):AV b I:=⟨h.1,λx X m=>h.2 x X<|H m⟩
lemma AV.d{B}{D I:FS R}(h:AV B I)(d:(D:cz R)⊆B):Dj D I:=lv.2 fun{x}hx hi=>h.2 x hi<|d hx
lemma AV.u{B}{I J}(i:AV B I)(j:AV B J):AV B<|I∪J:=⟨i.1.mono SU,λx X=>(lh.1 X).bD (i.2 x)<|j.2 x⟩
lemma G{α:Type*}(K)(f:α->L)(g:α->FS R)(h:Ij f):∃B:cz R,B.Countable/\∀i,An K (f i)->(g i:cz R)⊆B:=by use⋃i∈f⁻¹'{x|An K x},(g i:cz R),((QK K).preimage h).biUnion<|λi _=>(g i).countable_toSet,λi H x X=>zQ
def V K B (d:N):=∀I,AV B I->o (K∪T.w I)<=o K+d
def n (d:N):=∃(K:FS L)(B:cz R),Stb t K/\T.s⊆K/\B.Countable/\({0,1}:cz R)⊆B/\T.V K B d
end Hg
structure Z9(L:Type*)[ds L][dF L](τ:L≃+*L) where
 K:FS L
 X:FS L
 Y:FS L
 Z:FS L
 P:FS L
 V:FS L
 W:FS L
 Q:FS L
 d:N
 x:L
 y:L
 p:L
 u:L
 KS:Stb τ K
 zS:Stb τ Z
 e:x∈X
 M:y∈Y
 m:p∈P
 XE:τ x∈X
 ye:τ y∈Y
 Cr:τ p∈P
 HX:¬An K x
 FY:¬An K y
 kA:¬An K p
 Cx:¬An K u
 D:x≠y/\x≠p/\y≠p
 H:On τ x u/\On τ y u/\On τ p u
 z:Td K X Y P
 S:Td K X Z V
 T:Td K Y Z W
 pz:Td K P Z Q
 vy:Td K V Y Q
 wx:Td K W X Q
 w:o (K∪X)<=o K+d
 n:o (K∪Y)<=o K+d
 i:o (K∪Z)<=o K+d
 J:o (K∪P)<=o K+d
 h:o (K∪V)<=o K+d
 PW:o (K∪W)<=o K+d
 t:o (K∪Q)<=o K+d
 F:o (K∪X∪Y∪Z)=o K+3*d
namespace Hg
variable{τ:L≃+*L}{T:Hg L τ}{I J H:FS O}{K:FS L}{B:cz O}{d:N}
lemma AV.o{J}(h:AV B I)(j:I⊆J):¬(J:cz R)⊆B:=let⟨x,X⟩:=h.1;λs=>h.2 x X<|zP
set_option maxHeartbeats 600000 in
lemma q(T:Hg L τ)(ht:IV τ):dk<|Z9 L τ:=by
 let e:∃d,T.n d:=let hs:=T.u ht;⟨6,T.s,{0,1},(((hs _).u<|hs _).u<|hs _).u<|hs _,Subset.rfl,zB,Set.Subset.rfl,λI _=>(Tu _ _).t<|NA ((Nb _).t (by unfold w;repeat first|exact LR|exact l5 _|apply(l4 _ _).t;apply Nat.succ_le_succ)) _⟩
 let⟨K,b,k,l,r,hr,c⟩:=Nat.find_spec e;let⟨A,H,a⟩:=G K T.a id T.ia;let⟨Y,P,y⟩:=G K T.b id T.ib;let⟨C,Q,g⟩:=G K T.c id T.ic;let f:{p:FS R×FS R//Dj p.1 p.2}->L:=λp=>T.z p.1.1 p.1.2;let⟨Z,u,z⟩:=G K f (λp=>p.1.1∪p.1.2) (λp q e=>let⟨U,J⟩:=T.W p.2 q.2 e;zP);let B:=b∪A∪Y∪C∪Z;let E:({0,1}:cz R)⊆B:=hr.t zP;let d:=Nat.find e;let D:T.V K B d:=λI h=>c I<|h.mono zP;have p{K'}(m:K⊆K')(s:Stb τ K')(J:FS R):∃I,AV B I/\Dj J I/\o (K'∪T.w I)=o K'+d:=by
  let W:=B∪(J:cz R);let h:W.Countable:=((((r.union H).union P).union Q).union u).union J.countable_toSet;by_contra! hne;have n(I)(hi:AV W I):o (K'∪T.w I)<o K'+d:=lt_of_le_of_ne (dG m<|D I<|hi.mono zP)<|hne I (hi.mono zP)<|hi.d zP;let t:d<=d-1:=Nat.find_min' e ⟨K',W,s,l.t m,h,zP,λI i=>zP⟩;let⟨x,X⟩:∃x:R,x∉W:=by by_contra! H;exact qH<|h.mono λx _=>H x
  let H:=n {x} ⟨zB,by simpa using X⟩;grind[dM<|show K'⊆K'∪T.w {x}from SU]
 let⟨I,i,_,h1⟩:=p Subset.rfl k ∅;let S:=k.u<|T.u ht I;let⟨J,j,M,h2⟩:=p SU S I;let⟨H,t,v,h3⟩:=p (SU.t SU) (S.u<|T.u ht J)<|I∪J;let hk:=i.u j;let hxz:=i.u t;let hyz:=j.u t;let hl:=l3.1 v;let V{U}(t:AV B U):F U:=⟨t.1,λv=>t.2 _ v<|E<|by simp,λv=>t.2 _ v<|E<|by simp⟩;let hix:Dj (I∪H) J:=l3.2 ⟨M,hl.2.symm⟩;let hjy:Dj (J∪H) I:=l3.2 ⟨M.symm,hl.1.symm⟩;refine⟨K,T.w I,T.w J,T.w H,T.w<|I∪J,T.w<|I∪H,T.w<|J∪H,T.w<|I∪J∪H,d,T.a I,T.b J,T.c<|I∪J,T.z I J,k,T.u ht H,?_,?_,?_,?_,?_,?_,λe=>i.o Subset.rfl<|(a I e).t zP,λe=>j.o Subset.rfl<|(y J e).t zP,λe=>hk.o Subset.rfl<|(g _ e).t zP,λe=>hk.o Subset.rfl<|(z ⟨(I,J),M⟩ e).t zP,(T.l _ _ M).1,(T.l _ _ M).2,T.t l (V i) (V j) M,T.t l (V i) (V t) hl.1,T.t l (V j) (V t) hl.2,T.t l (V hk) (V t) v,?_,?_,D _ i,D _ j,D _ t,D _ hk,D _ hxz,D _ hyz,D _<|hk.u t,zX⟩;all_goals try solve|simp[w]
 ·rw[lS I J H];exact T.t l (V hxz) (V j) hix
 ·rw[l0 I J,lS J I H];exact T.t l (V hyz) (V i) hjy
end RC.Hg
section
open scoped IntermediateField.algebraAdjoinAdjoin
namespace RC
variable{L:Type*}[ds L][dF L]
open TrivSqZeroExt in
lemma ed{ι}{v}(h:ea QQ v)(f:ι->L):∃D:d9 QQ L L,∀i,D (v i)=f i:=by
 let R:=tD QQ<|qI v;let K:=vh QQ<|qI v;let:tG R K:=.of_isLocalization<|d8 R;let:tG K L:=let⟨B,b⟩:=d7 K L;by have:=b.isAlgebraic_field;exact .of_algebraicIndependent_of_isSeparable b.1
 have:tG R L:=.comp R K L;let M:ι->d6 L L:=λi=>⟨v i,f i⟩;let H:cC ι QQ→ₐ[QQ] d6 L L:=qS M;let t:=H.comp h.aevalEquiv.symm.toAlgHom;have hX (i:ι):H _=M i:=qV M i;have S:(TrivSqZeroExt.fstHom QQ L L).comp H=qS v:=zQ;have s (a:R):(t a).fst=(a:L):=by obtain⟨p,rfl⟩:=h.aevalEquiv.surjective a;change(H<|h.aevalEquiv.symm<|h.aevalEquiv p).fst=_;simpa using xD S p
 let _:=t.toRingHom.toAlgebra;let g:d6 L L→ₐ[R] L:={(fstHom QQ L L).toRingHom with commutes':=s};let H:=AlgHom.id R L;have G:Sj g:=λx=>⟨inl x,rfl⟩;have k:IsNilpotent<|wz g:=⟨2,kerIdeal_sq L L⟩;let F:=Algebra.FormallySmooth.liftOfSurjective H g G k;have T (x:L):(F x).fst=x:=Algebra.FormallySmooth.liftOfSurjective_apply H g G k x;refine⟨u0 ((sndHom L L).toAddMonoidHom.comp F.toRingHom.toAddMonoidHom).toRatLinearMap ?_,?_⟩;·intro x y;change(F<|x*y).snd=x•(F y).snd+y•(F x).snd;rw[cU,snd_mul,T,T,op_smul_eq_smul]
 ·intro i;change(F<|v i).snd=_;have J (a:R):F a=t a:=F.commutes a;have:=J<|h.aevalEquiv<|MvPolynomial.X i;aesop
lemma ED{S}(h:o S=#S)(f:L->L):∃D:d9 QQ L L,∀x∈S,D x=f x:=by let⟨D,hD⟩:=ed (u6.1<|by rw[Matroid.indep_iff_eRk_eq_encard_of_finite zB];let H:=cA (Nat.cast:N->ℕ∞) h;unfold o at H;rw[ENat.natCast_toNat<|zB] at H;exact ze:ea QQ ((↑):↥(S:cz L)->L))<|λx=>f x;aesop
open Polynomial in
lemma DZ(D:d9 QQ L L){S}{x}(s:∀y∈S,D y=0)(X:An S x):D x=0:=by
 let F:=vh QQ (S:cz L);have k:D.compAlgebraMap F=0:=by ext⟨y,h⟩;change D y=0;induction h using vi with
  |mem=>exact s _<|by assumption |algebraMap=>exact D.map_algebraMap _
  |add _ _ _ _ a b=>simp[a,b] |inv _ _ a=>simp[a,D.leibniz_inv] |mul _ _ _ _ a b=>simp[D.leibniz,a,b]
 let q:Ib F x:=rg (xd ..) X;let h:=D.apply_aeval_eq x<|eb F x;have v:(D.compAlgebraMap F).mapCoeffs (eb F x)=0:=by ext;simp[k]
 simpa[v,(wT q.bn).separable.aeval_derivative_ne_zero<|wS F x] using h.s
lemma DE(D d:d9 QQ L L){S}{x}(s:∀y∈S,D y=d y)(X:An S x):D x=d x:=ek.1<|DZ (D-d) (λy Y=>ek.2<|s y Y) X
end RC
end
namespace RC
variable{L:Type*}[ds L][dF L]{K X Y S T:FS L}{x:L}
abbrev dH (X Y:FS L)(h:CV X Y)j:=lA (Dm h)<|Dm j
structure BA(K X S:FS L):Prop where
 sub:S⊆X
 c:CV X<|K∪S
 i:o (K∪S)=o K+#S
lemma bE(K X:FS L):∃S,BA K X S:=by induction X using Io with
 |empty=>exact⟨∅,zG,by tauto,zB⟩
 |@insert x X hx ih=>
  let⟨S,s⟩:=ih;by_cases h:An (K∪S) x
  ·use S,s.sub.t zB,?_,s.i;intro y Y;rcases lY.1 Y with rfl|Y;·grind
   ·exact s.c y Y
  ·use vv x S,insert_subset_insert x s.sub
   ·rw[l6];intro y Y;rcases lY.1 Y with rfl|Y;·exact aM zP
    ·exact(s.c y Y).mono zB
   ·rw[l6,dI h,s.i,IM<|λe=>hx<|s.sub e,ew]
lemma BA.r(h:BA K X S):o (K∪X)=o K+#S:=by
 rw[<-h.i];exact dH _ _ ((CV.o SU).u h.c)
 <|CV.o<|l7 h.sub
lemma BA.J(h:BA K X S):Dj K S:=by let e:=Tu K<|S\K;rw[l0,sdiff_union_self_eq_union,l0,h.i] at e;grind[Nb,_root_.sdiff_eq_self_iff_disjoint,Finset.eq_of_subset_of_card_le,sdiff_subset]
def Fre (K X Y:FS L):=o (K∪X∪Y)+o K=o (K∪X)+o (K∪Y)
lemma Fre.symm(h:Fre K X Y):Fre K Y X:=by grind[Fre]
lemma Fre.b(h:Fre K X Y)(y:BA K Y T):BA (K∪X) Y T:=by
 let s:K∪T⊆K∪X∪T:=zP;use y.sub,y.c.mono s;let he:=dH _ _ ((CV.o SU).u<|y.c.mono s)
 <|CV.o<|l7 y.sub;grind[Fre,y.r]
lemma BA.e(h:BA K X S)(D:d9 QQ L L)(v:L->L):∃d:d9 QQ L L,(∀x∈K,d x=D x)/\∀x∈S,d x=v x:=by
 let⟨B,b⟩:=bE ∅ K;let c:=xJ b.c;let k:=by simpa[(Nat.eq_zero_of_le_zero<|Nb _:o (∅:FS L)=0),za] using b.r
 let s:o (B∪S)=#(B∪S):=by rw[dH _ (K∪S) (CV.o<|union_subset_union_left b.sub)
  <|(c.mono SU).u<|CV.o sU,h.i,k,card_union_of_disjoint<|Disjoint.mono_left b.sub h.J]
 let⟨d,g⟩:=ED s<|λx=>if x∈S then v x else D x;use d,λx H=>DE d D ?_<|zQ,λx H=>?_
 ·intro y Y;rw[g y<|zP,In<|lv.1 h.J<|b.sub Y]
 ·grind
abbrev Ol h:=(by let s:BA K {x} {x}:=⟨zG,CV.o sU,by rw[l8,dI h,l5]⟩;let⟨D,h1,h2⟩:=s.e 0<|λ_=>1;tauto:∃D:Derivation QQ L L,(∀y∈K,D y=0)/\D x=1)
lemma Fre.mov(h:Fre K X Y)(F:d9 QQ L L)(hk:∀x∈K,F x=0):∃D:d9 QQ L L,(∀x∈K∪X,D x=0)/\∀x∈Y,D x=F x:=let⟨S,s⟩:=bE K Y;let⟨d,H,h2⟩:=(h.b s).e 0 F;⟨d,H,λx p=>DE d F (zQ)<|s.c x p⟩
lemma Fre.f(h:Fre K X Y)(P:An (K∪Y) x)(H:¬An K x):¬An (K∪X) x:=λa=>by let⟨F,f,p⟩:=Ol H;grind[h.mov F f,DE,DZ]
lemma FO(h:o (K∪X)+o (K∪Y)<=o (K∪X∪Y)+o K):Fre K X Y:=lA (DG SU Y) h
structure Jn(K X Y Z:FS L)(d:N):Prop where
 f:o (K∪X)<=o K+d
 m:o (K∪Y)<=o K+d
 g:o (K∪Z)<=o K+d
 j:o (K∪X∪Y∪Z)=o K+3*d
namespace Jn
variable{Z P:FS L}{d:N}(h:Jn K X Y Z d)
include h
lemma s:Jn K Y X Z d:=⟨h.m,h.f,h.g,by grind[h.j]⟩
lemma r:Jn K X Z Y d:=⟨h.f,h.g,h.m,by grind[h.j]⟩
abbrev change (r:Td K X Y P)p:=(by
 use h.f,p,h.g;rw[<-h.j];apply dH;·exact(((CV.o SU).u r.x).mono SU).u<|CV.o sU
 ·exact(((CV.o SU).u r.p).mono SU).u<|CV.o sU:Jn K X P Z d)
lemma o:Fre K (X∪Y) Z:=FO<|by rw[<-l9,h.j];grind[dG SU h.m (K':=K∪X),h.f,h.g]
lemma p:Fre K X Y:=by let e:=dG zG h.g (K':=K∪X∪Y);grind[h.j,FO,h.f,h.m]
lemma i:Fre (K∪X) Y Z:=FO<|by rw[h.j];let h1:=dG SU h.m (K':=K∪X);let h2:=dG SU h.g (K':=K∪X);grind[h.f]
end Jn
namespace Z9
variable{τ:L≃+*L}(F:Z9 L τ)
lemma o:Jn F.K F.X F.Y F.Z F.d:=⟨F.w,F.n,F.i,F.F⟩
abbrev xZ:=F.o.change F.z F.J
abbrev jk:=F.o.s.change F.z.symm F.J
abbrev ji:=F.o.r.change F.S F.h
abbrev jl:=F.o.s.r.change F.T F.PW
abbrev G:=F.o.r.s.change F.S.symm F.h
abbrev jr:=F.o.s.r.s.change F.T.symm F.PW
abbrev k:=F.xZ.s.r.change F.pz F.t
abbrev q:=F.o.r.s.p.f (aM<|Mu _ F.e) F.HX
abbrev j:=F.o.s.r.s.p.f (aM<|Mu _ F.M) F.FY
abbrev b:=F.xZ.s.r.s.p.f (aM<|Mu _ F.m) F.kA
end RC.Z9
section
open scoped IntermediateField.algebraAdjoinAdjoin
namespace RC
variable{L:Type*}[ds L][dF L]
def fO (S:FS L):=(ey (vh QQ (S:cz L)) L).toSubfield
variable{S T:FS L}{x:L}
lemma MF:x∈fO S↔An S x:=by change x∈ey _ L↔_;rw[eB];exact⟨λh=>h.restrictScalars<|tD ..,λh=>rg (xd ..) h⟩
lemma vm(D:d9 QQ L L)(T:FS L){S}{x}(s:∀y∈S,y∈fO T)(H:∀y∈S,D y∈fO T)(P:An S x)(X:x∈fO T):D x∈fO T:=by by_contra q;let⟨E,e,h⟩:=Ol<|mt MF.2 q;let r (z) (Y:z∈fO T):E z=0:=DZ E e<|MF.1 Y;have p:=DZ ⁅E,D⁆ λz m=>by simp[u1,r _<|H _ m,r _<|s _ m] P;simp[u1,r _ X,h] at p
abbrev iF (h:x∈S):=MF.2<|aM h
lemma Fo(h:S⊆T):fO S<=fO T:=λ_ x=>MF.2<|(MF.1 x).trn<|CV.o h
lemma An.g(h:An S x)(E:eA L)(H:∀y∈S,y∈E):Ib E x:=rn ((tD QQ _).val.toRingHom.codRestrict E (by rintro⟨y,p⟩;change y∈E;induction p using tI with
  |mem a h=>exact zP
  |algebraMap r=>simp |add _ _ _ _ ha hb=>exact zG
  |mul _ _ _ _ ha hb=>bound)) (wv L) h (λa b e=>qy<|cA (λz:E=>(z:L)) e) rfl
abbrev An.o E (j:E<=fO S)u:=let f:=w6 j;let h:=rn f (wv L) u f.injective rfl;by change Ib (ey (vh QQ (S:cz L)) L) x at h;exact MF.1<|eB.2<|h.restrictScalars<|vh QQ (S:cz L)
lemma oI(S)(x:L):Ib (fO S) x↔An S x:=⟨An.o _ LR,λh=>h.g _<|λ_=>iF⟩
end RC
end
namespace RC
variable{L:Type*}[ds L]
section
variable[dO L][eG L]
open Cardinal in
lemma EC{R S:eH L}[dW R][dW S] (e:R≃+*S):∃f:L≃+*L,∀x:R,f (x:L)=(e x:L):=by
 let⟨U,u⟩:=d7 R L;let⟨V,v⟩:=d7 S L;let E:=vc _ v mk_le_aleph0 ze;let⟨i⟩:=Cardinal.eq.1<|(vc _ u ze aleph0_lt_mk).s.t E;let B:=tD R<|qI ((↑):U->L);let g:=u.1.aevalEquiv.symm.toRingEquiv.trans
 <|(qX U e).trans
  <|(qW S i).toRingEquiv.trans v.1.aevalEquiv.toRingEquiv;let:=u9 _ u;let:=u9 _ v;let G (x:R):g (tP R B x)=tP S _ (e x):=zQ
 refine⟨IsAlgClosure.equivOfEquiv L L g,λx=>?_⟩;let h:=IsAlgClosure.equivOfEquiv_algebraMap L L g<|tP R B x;rwa[G] at h
open Polynomial in
lemma vM(E:eA L)[dW E]{x y} (h:eb E x=eb E y):∃f:L≃+*L,(∀a∈E,f a=a)/\f x=y:=by
 let p:E[X]→+*L:=(og x).toRingHom;let q:E[X]→+*L:=(og y).toRingHom;let e:=p.quotientKerEquivRange.symm.trans
 <|(Ideal.quotEquivOfEq (by ext z;change og x z=0↔og y z=0;grind[wU])).trans q.quotientKerEquivRange;let:dW E[X]:=xB _ (oh E).repr.toEquiv.symm;let hc:dW p.range:=qF p;let hc':dW q.range:=qF q;let⟨f,F⟩:=EC e;let P (z:E[X]):f (og x z)=og y z:=let H:=F<|p.quotientKerEquivRange<|Ideal.Quotient.mk _ z;by rw[vB,vx] at H;exact H
 refine⟨f,λa A=>?_,?_⟩
 ·have:=P<|C ⟨a,A⟩;aesop
 ·simpa using P X
lemma vf(E:eA L)[dW E]{x y}(X:TN E x)(Y:TN E y):∃f:L≃+*L,(∀a∈E,f a=a)/\f x=y:=vM E<|(wV<|λh=>X h.isAlgebraic).t (wV<|λh=>Y h.isAlgebraic).s
instance JY[dF L](S:FS L):dW<|fO S:=by change qG (fO S:cz L);exact(QK S).mono<|λ_ hx=>MF.1 hx
open Polynomial IntermediateField in
instance Hf(E:eA L)[dW E](x:L):dW (E⟮x⟯:IntermediateField E L).toSubfield:=by have:dW E[X]:=xB _ (oh E).repr.toEquiv.symm;exact (qF<|λp:E[X]×E[X]=>og x p.1/og x p.2).mono λy Y=>let⟨p,q,h⟩:=(vk E y).1 Y;by tauto
end
section
variable[dF L]
def Kl (D:d9 QQ L L)(S:FS L):=∀x∈S,D x=0
def Eo (D D':d9 QQ L L)(S:FS L):=∀x∈S,D x=D' x
section
variable{K X Y Z V S T:FS L}
section
variable{D C:d9 QQ L L}
lemma Kl.sub(h:Kl D S)(H:T⊆S):Kl D T:=λx X=>h x<|H X
lemma Kl.u(h:Kl D S)(H:Kl D T):Kl D<|S∪T:=λx X=>(lh.1 X).bD (h x)<|H x
lemma Kl.s (h:Kl D S)(H:Kl C S):Eo D C S:=λx X=>(h x X).t (H x X).s
lemma Eo.o(h:Eo D C S)(c:CV T S):Eo D C T:=λx X=>DE D C h<|c x X
lemma Eo.u(h:Eo D C S)(H:Eo D C T):Eo D C<|S∪T:=λx X=>(lh.1 X).bD (h x)<|H x
lemma du(f:L->d9 QQ L L)(T)(x):(∑i∈T,f i) x=∑i∈T,f i x:=by induction T using Io with
 |empty=>simp |insert i s hi ih=>simp_all
abbrev NH (rel:Td K X Z V)(fre:Fre K X V)(b:BA K Z T)(D A:L->d9 QQ L L)(kill:∀i,Kl (D i)<|K∪X)(delta:∀i,∀z∈T,D i z=if i=z then 1 else 0)(zero:∀i,Kl (A i)<|K∪Z)(matchV:∀i,Eo (A i) (D i) V){x}u (hn:¬An (K∪Z) x):=(by
 by_contra! h;let⟨G,t,hxG⟩:=Ol hn;let⟨H,S,s⟩:=fre.mov G zP;let J:=∑i∈T,H i•D i;let j:=∑i∈T,H i•A i;let k (y):J y=∑i∈T,H i*D i y:=by simp[J,du]
 let l (y):j y=∑i∈T,H i*A i y:=by simp[j,du]
 let a:Eo J H<|K∪X:=λy hy=>by rw[k,S y hy];exact me λi _=>by rw[kill i y hy,tB]
 let B:Eo j G<|K∪Z:=λy hy=>by rw[l,t y hy];exact me λi _=>by rw[zero i y hy,tB]
 have hh:=((B.u (λy hy=>by rw[<-s y hy,<-((a.u (by
  apply Eo.o _ b.c;intro y hy;rcases lh.1 hy with hy|hy;·exact a y<|zP
  simp_all)).o rel.x) y hy,l,k];exact um rfl λi _=>by rw[matchV i y hy])).o rel.y) x u;simp_all:∃i∈T,A i x≠0)
namespace Z9
variable{τ:L≃+*L}(F:Z9 L τ)
structure Dv where
 d0:d9 QQ L L
 l:d9 QQ L L
 g:d9 QQ L L
 f:Kl d0<|F.K∪(F.X∪F.Y)
 s:Kl l<|F.K∪F.Z∪F.Y
 v:Kl g<|F.K∪F.Z∪F.X
 A:Eo l d0 F.V
 a:Eo g d0 F.W
 GV:∀z∈F.Z,d0 z∈fO (F.K∪F.Z)
namespace Dv
variable{F}(G:F.Dv)
abbrev c:=G.f.sub SU
abbrev B:=G.f.sub<|SU.t sU
abbrev kY:=G.f.sub<|sU.t sU
lemma P:Kl G.d0 F.P:=λx X=>DZ G.d0 (Kl.u (Kl.u (c G)<|B G)<|kY G)<|F.z.x x X
abbrev z:=G.s.sub SU
abbrev o:=G.v.sub SU
abbrev q:=((((G.z.sub SU).s G.c).u G.A).u<|(G.s.sub sU).s G.kY).o F.vy.x
abbrev d:=((((G.o.sub SU).s G.c).u G.a).u<|(G.v.sub sU).s G.B).o F.wx.x
abbrev p:=((G.z.s G.o).u<|λx X=>(G.q x X).t (G.d x X).s).o F.pz.y
def k (H:F.Dv)(n:N):F.Dv where
 d0:=G.d0+(n:L)•H.d0;l:=G.l+(n:L)•H.l;g:=G.g+(n:L)•H.g;f x h:=by simp[G.f x h,H.f x h]
 s x h:=by simp[G.s x h,H.s x h]
 v x h:=by simp[G.v x h,H.v x h]
 A x h:=by simp[G.A x h,H.A x h]
 a x h:=by simp[G.a x h,H.a x h]
 GV x h:=w8 _ (G.GV x h) (w7 _ zB<|H.GV x h)
end Dv
lemma r(a b)(h:a≠0\/b≠0):{n:N|a+(n:L)*b=0}.Finite:=by apply Set.Subsingleton.finite;intro m M n H;grind[Nat.cast_inj,AF<|M.t H.s]
lemma xv:∃G:F.Dv,G.l F.x≠0/\G.g F.y≠0/\G.l F.p≠0:=by
 let⟨T,t⟩:=bE F.K F.Z;choose G hG usingλi=>(by let⟨D,d,v⟩:=(F.o.o.b t).e 0<|λz=>if i=z then 1 else 0;let h:Kl D _:=d;let k:=h.sub SU;let⟨A,a,V⟩:=F.G.r.o.mov D k;let⟨B,b,w⟩:=F.jr.r.o.mov D k;rw[<-l9] at a b;exact⟨⟨D,A,B,h,a,b,V,w,λz Z=>vm D _ (λ_ x=>iF<|l7 t.sub x) (zQ) (t.c z Z)<|iF<|Mu _ Z⟩,v⟩:∃G:F.Dv,∀z∈T,G.d0 z=if i=z then 1 else 0);let⟨i,_,P⟩:=NH F.S F.ji.p t (λi=>(G i).d0) (λi=>(G i).l) (λi=>(G i).c.u (G i).B) hG (λi=>(G i).z) (λi=>(G i).A) F.e F.q;let⟨j,_,J⟩:=NH F.T F.jl.p t (λi=>(G i).d0) (λi=>(G i).g) (λi=>(G i).c.u (G i).kY) hG (λi=>(G i).o) (λi=>(G i).a) F.M F.j;let⟨k,_,K⟩:=NH F.pz F.k.p t (λi=>(G i).d0) (λi=>(G i).l) (λi=>(G i).c.u (G i).P) hG (λi=>(G i).z) (λi=>(G i).q) F.m F.b;let⟨m,M⟩:=((r _ ((G j).l F.x)<|xw P).union<|r ((G i).g F.y) _<|xt J).exists_notMem;let H:=(G i).k (G j) m;let⟨n,p⟩:=(((r _ ((G k).l F.x)<|xw<|λh=>M (.inl h)).union<|r _ ((G k).g F.y)<|xw<|λh=>M (.inr h)).union<|r (H.l F.p) _<|xt K).exists_notMem;exact⟨H.k (G k) n,λh=>p (.inl (.inl h)),λh=>p (.inl (.inr h)),λh=>p (.inr h)⟩
end Z9
end
def PR (D:d9 QQ L L)(A:eA L):=∀x∈A,D x∈A
end
lemma PR.neg{D}{A:eA L}(h:PR D A):PR (-D) A:=λx X=>A.neg_mem<|h x X
lemma Kl.fld{D}{S:FS L}(h:Kl D S):∀x∈fO S,D x=0:=λ_ X=>DZ D h<|MF.1 X
lemma PR.sub{D d}{A:eA L}(h:PR D A)(H:PR d A):PR (D-d) A:=λx X=>A.sub_mem (h x X)<|H x X
lemma Kl.P{D}{S:FS L}(h:Kl D S):PR D<|fO S:=λx X=>by simp[h.fld x X]
lemma pF{D}{V S:FS L}(v:CV S V)(h:∀x∈V,x∈fO S/\D x∈fO S):PR D<|fO S:=λx X=>vm D _ zP zP ((MF.1 X).trn v) X
lemma pS{K X Z V:FS L}{D A}(t:Td K X Z V)(k:Kl D K)(p:Kl D X)(P:∀z∈Z,D z∈fO (K∪Z))(a:Kl A<|K∪Z)(e:Eo A D V):PR A<|fO<|K∪Z∪X:=by
 let E:=fO<|K∪Z∪X;let c:fO _<=E:=Fo SU;refine pF ((CV.o SU).u t.y) ?_;intro x h;rcases lh.1 h with h|h;·grind[a x h,c<|iF h,E.zero_mem]
 ·let H:=MF.2<|t.symm.x x h;rw[e x h];exact⟨H,(show PR D E by
  apply pF<|CV.o Subset.rfl;intro x h;use iF h;rcases lh.1 h with h|h
  ·rcases lh.1 h with h|h;·rw[k x h];simp
   ·exact c<|zP
  ·rw[p x h];simp) x H⟩
structure Ct(S:FS L)(τ:L≃+*L)(u:L) where
 v:FS L
 x:L
 pd:L
 e:x∈v
 W:τ x∈v
 h:¬An S x
 H:On τ x u
 m:pd≠0
section
variable{S:FS L}{T:L≃+*L}{u:L}
def Ct.f (A:Ct S T u):=fO<|S∪A.v
lemma Ct.o(A:Ct S T u):A.x∈A.f:=iF<|Mu _ A.e
lemma Ct.w(A:Ct S T u):T A.x∈A.f:=iF<|Mu _ A.W
lemma Ct.c(A:Ct S T u):fO S<=A.f:=Fo SU
structure LK(A B C:Ct S T u):Prop where
 f:Fre S A.v B.v
 c:CV C.v<|S∪A.v∪B.v
 ne:A.x≠B.x
 v:∃D:d9 QQ L L,PR D A.f/\PR D B.f/\(∀x∈C.f,D x=0)/\D A.x=A.pd/\D B.x=-B.pd
structure TR(A B C:Ct S T u):Prop where
 v:Stb T S
 f:¬An S u
 b:LK A B C
 d:LK A C B
 k:LK B C A
variable{A B C:Ct S T u}
lemma LK.r(h:LK A B C):LK B A C:=by
 use! h.f.symm,?_,h.ne.s,?_;·grind[lS,h.c]
 ·let⟨D,H,p,h3,P,h5⟩:=h.v;grind[p.neg,H.neg,Derivation.neg_apply]
lemma TR.w(h:TR A B C):TR B A C:=⟨h.v,h.f,h.b.r,h.k,h.d⟩
lemma TR.z(h:TR A B C):TR A C B:=⟨h.v,h.f,h.d,h.b,h.k.r⟩
lemma CV.e{K X Y Z V:FS L}(h:CV V<|K∪X∪Y):CV V<|K∪Z∪X∪Y:=h.mono zP
end
def FX S (f:L≃+*L):=∀a∈fO S,f a=a
variable{S T:FS L}{f g:L≃+*L}{x:L}
lemma FX.o(h:FX S f):∀a∈S,f a=a:=λ_ x=>h _<|iF x
lemma FX.sub(h:FX T f)(H:S⊆T):FX S f:=λ_ x=>h _<|Fo H x
lemma FX.trans(h:FX S f)(k:FX S g):FX S<|f.trans g:=λa A=>(cA g<|h a A).t<|k a A
lemma FX.symm(h:FX S f):FX S f.symm:=λa A=>f.symm_apply_eq.2 (h a A).s
abbrev FX.image (h:FX S f):=(image_congr h.o).t image_id
lemma fH[eG L](S:FS L):∃x,¬An S x:=by by_contra! h;exact qH<|(QK S).mono zP
end
variable[dF L]
section
variable{S X Y:FS L}
abbrev Fre.s (h:Fre S X Y){z}q (Z:z∉fO S):=(by
 let⟨F,f,p⟩:=Ol<|mt MF.2 Z;let⟨T,t⟩:=bE (vv z S) X;let⟨G,Q,hGT⟩:=t.e F<|λ_=>0;let g (a:L)(j:a∈S):=(Q a<|mr j).t<|f a j;let⟨D,d,hDX⟩:=h.symm.mov G g;let e (a:L)(j:a∈fO (S∪X)):D a=G a:=by grind[DE,MF.1 j]
 refine⟨D,(e z q).t ((Q z (MI ..)).t p),?_,λb B=>DZ D d<|MF.1 B⟩;intro a j;rw[e a j];apply vm G _ _ _ ((MF.1 j).trn ((CV.o zP).u t.c)) j
 ·intro x H;rcases lh.1 H with H|H
  ·rcases lY.1 H with rfl|H;·grind
   ·exact iF<|zP
  ·exact iF<|Mu _<|t.sub H
 ·aesop:∃D:Derivation QQ L L,D z=1/\(∀a∈fO<|S∪X,D a∈fO (S∪X))/\∀b∈fO<|S∪Y,D b=0)
variable(T t:L≃+*L)
abbrev Fre.V (h:Fre S X Y)(hfix:∀a∈fO S,T a=t a){W}(s:FS W)(a:W->fO (S∪X))(b:W->fO (S∪Y))(r:∑i∈s,(a i:L)*(b i:L)=0):=(by induction s using kU generalizing a with |_ s ih=>
  let w (c:W->fO (S∪X))(j:W)(l:j∈s)(hj0:(c j:L)=0)(J:∑i∈s,(c i:L)*(b i:L)=0):∑i∈s,T (c i)*t (b i)=0:=by rw[<-mC _ _ l,hj0,tC,b7] at J;rw[<-mC _ _ l,hj0,eW,tC,b7];solve_by_elim[erase_ssubset]
  by_cases z:∀j∈s,(a j:L)=0;·simp_all
  push Not at z;let⟨j,l,hj0⟩:=z;let c:=λi=>a i/a j;let p:(c j:L)=1:=Ds hj0;let J:∑i∈s,(c i:L)*(b i:L)=0:=by simp[c,vq,<-my,r]
  suffices he:∑i∈s,T (c i)*t (b i)=0 by simp only[c,xc,map_div₀,vq,<-my] at he;exact(div_eq_zero_iff.1 he).bf<|(mz T T.inj).2 hj0
  by_cases C:∀i∈s,(c i:L)∈fO S;·calc _=∑i∈s,t ((c i:L)*(b i:L)):=ze
    _=0:=by rw[<-eY,J,eW]
  push Not at C;let⟨k,v,K⟩:=C;let⟨D,P,V,q⟩:=h.s zB K;let d:W->fO (S∪X):=λi=>⟨D<|c i,ze ⟩;let u:∑i∈s,(d i:L)*(b i:L)=0:=by let U:=cA D J;rw[eY,eW] at U;refine Eq.trans (um rfl λi _=>?_) U;rw[D.leibniz,q _ (b i).2,eN,za,sE,mc]
  simpa only[xb,w9,Ms,cU,sm,ma,SD,<-MS,w d j l (by change D (c j)=0;rw[p,D.map_one_eq_zero]) u,tB,Sz] using(w (λi=>c i-c k*d i) k v (by change(c k:L)-c k*D (c k)=0;rw[P,mo,sZ])<|by simp only[xb,w9,sm,ma,SD,<-MS,J,u,tB,Sz]):∑i∈s,T (a i)*t (b i)=0)
end
section
variable{S:FS L}{T:L≃+*L}
variable{u z:L}{A B:Ct S T u}{f g:L≃+*L}
def Ct.F (A:Ct S T u)(z:L):cz L:={w|∃f:L≃+*L,FX S f/\f A.x=z/\f (T A.x)=w}
lemma Ct.s (A:Ct S T u):T A.x∈A.F A.x:=⟨vC _,λ_ _=>rfl,rfl,rfl⟩
lemma Ct.b{w}(a:w∈A.F z)(b:w∈B.F z):A.F=B.F:=by
 let⟨f,F,x,W⟩:=a;let⟨g,G,y,v⟩:=b;funext t;ext s;constructor
 ·rintro⟨r,h,rfl,rfl⟩;use (g.trans f.symm).trans r,(G.trans F.symm).trans h,cA r<|by simp[y,<-x],cA r<|by simp[v,<-W]
 ·rintro⟨r,h,rfl,rfl⟩;use (f.trans g.symm).trans r,(F.trans G.symm).trans h,cA r<|by simp[x,<-y],cA r<|by simp[W,<-v]
variable[dO L][eG L]
lemma Ct.r(A:Ct S T u)(Z:¬An S z):(A.F z).Nonempty:=let⟨f,F,h⟩:=vf _ (λh=>A.h ((oI ..).1 h)) (λh=>Z ((oI ..).1 h));⟨_,f,F,h,rfl⟩
end
section
open Finset
open scoped Classical TensorProduct
namespace Mixed
variable{A B:eA L}{S X Y:bJ L}
def M (A B : eA L)(f g : L ≃+* L) : (A ⊗[ℚ] B) →+* L :=
 (Algebra.TensorProduct.lift (f.toRingHom.comp A.subtype).toRatAlgHom
  (g.toRingHom.comp B.subtype).toRatAlgHom (λ_ _ => Commute.all _ _)).toRingHom
abbrev n (A B:eA L):=M A B (.refl _) (.refl _)
abbrev join (A B:eA L):=(n A B).range
abbrev left{x}h:=(⟨(⟨x,h⟩:A)⊗ₜ[ℚ](1:B),mo _⟩:x∈join A B)
abbrev right{x}h:=(⟨(1:A)⊗ₜ[ℚ](⟨x,h⟩:B),om _⟩:x∈join A B)
abbrev p D (ha:PR D A)(hb:PR D B):=(by rintro _⟨y,rfl⟩;induction y using TensorProduct.induction_on with
 |zero=>simp_all | add _ _ h k=>rw[eZ,eZ];exact x0 _ h k | tmul a b=>
  change D ((a:L)*(b:L))∈join A B;rw[D.leibniz,sE];exact x0 _ (xT _ (left a.2)<|right<|zQ)
  <|xT _ (right b.2)<|left<|zQ:∀x∈join A B,D x∈join A B)
lemma l(h:Fre S X Y)(f g)(u:FX S f)(hg:FX S g):let A:=fO<|S∪X
  let B:=fO<|S∪Y
  ∃φ:join A B→+*L,(∀a ha,φ ⟨a,left ha⟩=f a)/\∀b hb,φ ⟨b,right hb⟩=g b:=by
 intro A B;let m:=(n A B).rangeRestrict;let k:=M A B f g;let T:wz m<=wz k:=by intro z t;have J:n A B z=0:=cA qA t;change k z=0;obtain⟨s,rfl⟩:=TensorProduct.exists_finset z;rw[eY] at J⊢;exact h.V f g (λa ha=>(u a ha).t (hg a ha).s) s pY pQ J
 let j:=(n A B).rangeRestrict_surjective;let φ:=m.liftOfSurjective j ⟨k,T⟩;let K (a:A)(b:B):φ (m<|a⊗ₜ[ℚ] b)=f a*g b:=m.liftOfSurjective_comp_apply j ⟨k,T⟩ _;refine⟨φ,λa ha=>?_,λb hb=>?_⟩
 ·rw[show(⟨a,left ha⟩:join A B)=m ((⟨a,ha⟩:A)⊗ₜ[ℚ](1:B)) from qy (mo _).s,K];simp
 ·rw[show(⟨b,right hb⟩:join A B)=m ((1:A)⊗ₜ[ℚ](⟨b,hb⟩:B)) from qy (om _).s,K];simp
end Mixed
end
section
open Finset Matrix
namespace Ram
variable{R:eH L}{D:d9 ℚ L L}
structure Specializes(D:d9 ℚ L L)(R:eH L) where
 S:R→+*L
 s:∀a∈R,D a∈R
open RC.Ram.Specializes
variable{t:L}{r:R}(e:Specializes D R)
abbrev Q r:=QuadraticAlgebra R r 0
def eval (h:t*t=r.1):Q r→+*L where
 toFun z:=z.re.1+t*z.im.1
 map_zero':=by simp
 map_one':=by change(↑(1:R):L)+t*(↑(0:R):L)=1;simp
 map_add' x y:=by simp;ring
 map_mul' x y:=by simp;linear_combination-x.im.1*y.im.1*h
def p (h:S e r=0):Q r→+*L where
 toFun z:=S e z.re
 map_zero':=by simp
 map_one':=map_one<|S e
 map_add' x y:=by simp
 map_mul' x y:=by simp[h]
def d:d9 ℤ R R:=⟨(show R→+R from⟨⟨λx=>⟨D x,e.s _ x.2⟩,qy<|eW D⟩,λx y=>qy<|eZ D (x:L) y⟩).toIntLinearMap,qy D.map_one_eq_zero,λa b=>qy<|D.leibniz a b⟩
lemma V(x:R):(d e x).1=D x:=rfl
def jm (z:Q r):Q r:=⟨d e r*z.im+2*r*d e z.im,2*d e z.re⟩
abbrev W h z:=(by
 let b:2*t*D t=D r.1:=by rw[<-h];simp;ring
 change(d e r*z.im+2*r*d e z.im:R).1+t*(2*d e z.re:R).1=2*t*D (z.re.1+t*z.im.1);rw[<-e3 (R:=R)];simp[V,eZ];linear_combination-z.im.1*b-2*D z.im.1*h:eval h (jm e z)=2*t*D (eval h z))
lemma F (m:t*t=r.1) (h:S e r=0) (hn:S e (d e r)≠0) (a b:c6 4->R) (x:c6 4->L) (xn:x≠0) (dx:∀i,D (x i)=0) (C:∑i,((a i).1+t*(b i).1)*x i=0):∃y:c6 4->L,y≠0/\ ∑i,S e (a i)*y i=0/\∑i,S e (b i)*y i=0/\ ∑i,S e (d e<|a i)*y i=0/\∑i,S e (d e<|b i)*y i=0:=by
 let z (i):Q r:=⟨a i,b i⟩;let M:Matrix (c6 4) (c6 4)<|Q r:=Matrix.of λj i=>(jm e)^[j.val]<|z i;have T (k:N):∑i,eval m ((jm e)^[k]<|z i)*x i=0:=by induction k with |zero=>exact C | succ k ih=>apply_fun D at ih;simp[eY,eW,u3,dx,sE,tB,za] at ih;simp[Iy,W,ma];rw[<-MS,<-MS];grind+ring
 have s:((eval m).mapMatrix M).det=0:=x3.1 ⟨x,xn,cK λj=>T j.val⟩;rw[<-wA] at s;have J:=(let c:=M.det;show p e h c=0 by
  have K:c.re*c.re=r*(c.im*c.im):=by apply qy;change c.re.1+t*c.im.1=0 at s;simp only[x2,<-m,eq_neg_of_add_eq_zero_left s];ring
  have a:=cA (S e) K;simp[h] at a;exact a);rw[wA] at J;obtain⟨y,l,A⟩:=x3.2 J;have Y (k:c6 4):∑i,S e (((jm e)^[k.val]<|z i).re)*y i=0:=cF A k;have B:∑i,S e (b i)*y i=0:=by simpa[Iy,jm,z,h,e4,ma,<-MS,hn] using Y 1
 refine⟨y,l,Y 0,B,?_,?_⟩;·simpa[Iy,jm,z,h,e4,ma,<-MS,hn] using Y 2
 have u:∑i,S e (jm e<|jm e<|jm e<|z i).re*y i=0:=Y 3;have v (i):S e (jm e<|jm e<|jm e<|z i).re=2*S e (d e r)*(S e (d e<|d e r)*S e (b i)+3*S e (d e r)*S e (d e<|b i)):=by simp[jm,z,u3,sE,h,e4];ring
 simp only[v,ma,AM,Sa,<-MS,B,tB,za] at u;simpa[hn] using u
lemma o(u v w z)(x X y Y) (U:(x.1-u)*(X.1-v)=1)(Z:(y.1-u)*(Y.1-v)=1)(hz:(w-u)*(z-v)=1) (hw:D w=0)(hw':D z=0) (hxy:S e x=S e y)(hXY:S e X≠S e Y) (hx':S e (d e x)≠0)(hy':S e (d e y)≠0):S e (d e x)=S e (d e y):=by
 have T:(↑(4:R):L)=4:=e4 R.subtype 4;by_contra J;let p:=x-y;let f:=X-Y;let q:=p*f;let s:=x+y;let l:=X+Y;let m:=q-4;let t:=(2*u-s.1)*f.1;have j:t*t=(q*m).1:=by simp[t,p,s,m,q,f,T];linear_combination 4*(X.1-Y.1)*((y.1-u)*U-(x.1-u)*Z)
 let a:c6 4->R:=![f*m,-(p*m),0,m*(p*l-f*s)];let b:c6 4->R:=![-l,-s,1,s*l-q];let c:c6 4->L:=![2*w,2*z,2*w*(2*z),1];have H:∑i,((a i).1+t*(b i).1)*c i=0:=by simp[a,b,c,t,p,q,m,l,s,f,T,x7];linear_combination 4*((2*u-x.1-y.1)*(X.1-Y.1)*hz+(2*z-X.1-Y.1)*((y.1-u)*U-(x.1-u)*Z)+(X.1-Y.1)*(w-u)*(U+Z))
 have K:c≠0:=λh=>oz<|show(1:L)=0 from cF h 3;have k (i):D (c i)=0:=by fin_cases i<;>simp[c,u3,hw,hw',show D 2=0 by rw[<-e3];simp]
 have G:S e p=0:=by simp[p,hxy]
 have g:S e f≠0:=by simp[f,hXY,nZ]
 have I:S e (d e<|q*m)≠0:=by simp[u3,sE,q,m,G,e4,g];simpa[p,ek] using J
 have M:S e (q*m)=0:=by simp[q,G]
 obtain⟨P,Q,A,B,C,E⟩:=F e j M I a b c K k H;have V:d e 4=0:=by simpa using (d e).map_natCast 4
 simp[a,b,x7,m,q,u3,sE,V,e4,G] at A B C E;have W:P 0=S e s*P 3:=by apply Ul g;linear_combination-A/4
 rw[W] at C E B;have H:P 0=0/\P 1=0/\P 2=0/\P 3=0:=by grind
 apply Q;funext i;fin_cases i<;>simp[H]
end Ram
end
variable{S:bJ L}{d:L≃+*L}{u z:L}{A B C:Ct S d u}{f g:L≃+*L}
set_option maxHeartbeats 600000 in
abbrev TR.Opp (h:TR A B C)m hg (M:f A.x=z)b (hw:_≠_):=(by
 let⟨D,T,t,S,s,J⟩:=h.b.v;let⟨σ,j,K⟩:=Mixed.l h.b.f f g m hg;let R:=Mixed.join A.f B.f;let k:Ram.Specializes D R:=⟨σ,Mixed.p D T t⟩;let x:R:=⟨A.x,Mixed.left A.o⟩;let y:R:=⟨B.x,Mixed.right B.o⟩;let L:k.S (Ram.d k x)=f A.pd:=(j _<|T _ A.o).t<|cA f s;let l:k.S (Ram.d k y)=-g B.pd:=(K _<|t _ B.o).t<|(cA g J).t<|e7 g _;let a:=Ram.o k u (d u) C.x (d C.x) x ⟨d A.x,Mixed.left A.w⟩ y ⟨d B.x,Mixed.right B.w⟩ A.H B.H C.H (S _ C.o) (S _ C.w) ((j _ A.o).t<|M.t ((K _ B.o).t b).s)
 <|(j _ A.w).bt<|hw.trans_eq (K _ B.w).s;rw[L,l] at a;exact a ((e5 f).2 A.m)<|e6.2<|(e5 g).2 B.m:f A.pd=-g B.pd)
lemma TR.n(h:TR A B C){a b c}(Q:a∈A.F z)(u:b∈B.F z)(U:c∈C.F z)(H:a≠b)(p:a≠c)(P:b≠c):False:=by
 obtain⟨f,F,x,rfl⟩:=Q;obtain⟨g,G,y,rfl⟩:=u;obtain⟨r,q,Z,rfl⟩:=U;let w:=h.z.Opp F q x Z p;grind[h.Opp F G x y H,h.w.z.Opp G q y Z P,((e5 f).2 A.m),e8]
abbrev TR.m{a b}(h:TR A B C)(P:TR a b C)q G x (W:_=_)(Q:∃w∈C.F<|g a.x,g (d a.x)≠w):=(by obtain⟨w,⟨r,F,z,rfl⟩,n⟩:=Q;exact (h.z.Opp q F x z<|W.bt n).t (P.z.Opp G F rfl z n).s:f A.pd=g a.pd)
end RC
section
open Polynomial IntermediateField
open scoped Polynomial.Bivariate
namespace RC.Cv
section
variable{K L:Type*}[ds K][ds L][e9 K L]{x w:L}
def a K[ds K][e9 K L](x : L):=
  (og (R := K) (AdjoinSimple.gen K x)).toRingHom
lemma F (x) (r) : (a K x r : L) = og x r := (oq K⟮x⟯.val (AdjoinSimple.gen K x) r).s
lemma A(X:TN K x):Ij<|a K x:=λr s h=>fb.1 X<|by rw[<-F,<-F,h]
lemma u (H : TN K x) :
    letI := (a K x).toAlgebra
    fk K[X] K⟮x⟯ := by
  let := (a K x).toAlgebra
  have : FaithfulSMul K[X] K⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (A H)
  apply IsFractionRing.of_field
  intro z
  let⟨r,s,h⟩ := (vk K (z : L)).1 z.2
  refine⟨r,s,qy ?_⟩
  change (z : L) = (a K x r : L) / (a K x s : L)
  rw [F,F,h]
lemma V(x w:L)(p):og w (p.map<|a K x)=oA x w p:=by rw[p.as_sum_range_C_mul_X_pow];simp[os,<-F (K:=K) x]
structure Equation (x w : L) (p : K[X][Y]) : Prop where
  h : TN K x
  ne : p ≠ 0
  d : p.natDegree = (eb K⟮x⟯ w).natDegree
  v : oA x w p = 0
  s : ∀ q : K[X][Y], oA x w q = 0 → p ∣ q
  r : ∀ b : L, oA x b p = 0 → eb K⟮x⟯ w = eb K⟮x⟯ b
abbrev qt h (W:Ib K⟮x⟯ w):=(by
  let := (a K x).toAlgebra
  have : fk K[X] K⟮x⟯ := u h
  let f:=a K x;let m:=eb K⟮x⟯ w;let p:=IsLocalization.integerNormalization (d8 K[X]) m
  let i:=W.bn;let r:=A h
  let d:f p.content≠0:=(mz f r).2 (mt content_eq_zero_iff.1 (mt (IsLocalization.integerNormalization_eq_zero_iff LR m).1 (wW i)))
  let⟨b,B,D⟩:=IsLocalization.integerNormalization_spec (d8 K[X]) m
  let H:=fo ((mz f r).2 (nonZeroDivisors.ne_zero B)) d
  let e:p.primPart.map (a K x)=C (f b/f p.content)*eb K⟮x⟯ w:=by
   change p.map f=b•m at D;rw[<-algebraMap_smul K⟮x⟯,smul_eq_C_mul,p.eq_C_content_mul_primPart,oC,map_C] at D
   apply Ul (C_ne_zero.2 d);rw[<-ma,<-C_mul,MD _ d];exact D
  refine⟨p.primPart,h,p.primPart_ne_zero,?_,?_,?_,?_⟩
  · rw [← oB (A h),e,natDegree_C_mul H]
  · rw [← V,e,cU,wS,tB]
  · intro q Q
    rw [← V,← wU] at Q
    apply(p.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K⟮x⟯).2
    change p.primPart.map (a K x) ∣ q.map (a K x)
    rw[e];simpa[H] using Q
  · intro b B
    rw [← V,e,cU,aeval_C] at B
    exact isConjRoot_of_aeval_eq_zero W.bn ((e8.1 B).au ((mz (tP K⟮x⟯ L) (tP K⟮x⟯ L).injective).2 H)):∃ p : K[X][Y], Equation x w p)
def W (e:K≃+*K):=vF.toRingEquiv.trans<|oD<|oD e
lemma Nm{e:K≃+*K}(E:IV e):IV<|W e:=by
 have h:((W e).trans<|W e).toRingHom=wv _:=by ext:3<;>simp[W,vG,E _]
 exact xD h
lemma y(e)(t:L≃+*L)(he:∀a:K,tP K L (e a)=t (tP K L a))(x w)(p):oA (t x) (t w) (oD (oD e) p)=t (oA x w p):=by induction p using oG with |add p q hp hq=>grind |monomial n r=>induction r using oG with |add p q hp hq=>grind |monomial m a=>simp_all
end
section
variable{L:Type*}[ds L]{K:eA L}{T:L≃+*L}{x:L}
def cJ (hτ:IV T)(hK:∀a∈K,T a∈K):K≃+*K where toFun a:=⟨T a,zP ⟩;invFun a:=⟨T a,zP ⟩;left_inv _:=qy<|hτ _;right_inv _:=qy<|hτ _;map_mul' _ _:=qy (cU T ..);map_add' _ _:=qy (eZ T ..)
lemma Bs(t)(k:∀a∈K,T a∈K)(a b)(p:K[X][Y]):oA (T b) (T a) (W (cJ t k) p)=T (oA a b p):=(by rw[y _ T<|λ_=>rfl,vH]:oA (T b) (T a) (oD _<|vF p)=_)
variable{p:K[X][Y]}(h:Equation x (T x) p)(S:IV T)(s:∀a∈K,T a∈K)
include h S s
abbrev Equation.t:=by apply h.s;let H:=Bs S s x (T x) p;rwa[S,h.v,eW] at H
end
variable{K L:Type*}[ds K][ds L][e9 K L]
def g v n i:=((C v*X+1)^i*X^(n-i):L[X])
def c (p:K[X][Y])(u v:L):L[X]:=∑i∈k8<|p.natDegree+1,taylor u ((p.coeff i).map<|tP K L)*g v p.natDegree i
abbrev J{t v w:L}(T:t*(w-v)=1){n i}h:=(by rw[g,oK,oJ,eval_add,oK,eval_C,oH,eval_one,show v*t+1=w*t by grind,oJ,oH,mw,ma,<-fp,uh h,mc]:eval t (g v n i)=t^n*w^i)
lemma x(p:K[X][Y])(x w:L):oA x w p=∑i∈k8<|p.natDegree+1,og x (p.coeff i)*w^i:=by
 conv_lhs=>rw[p.as_sum_range_C_mul_X_pow]
 simp
abbrev Ua (p:K[X][Y])(u:L){t v w}T:=(by rw[c,oO,x,MS];refine um rfl λi hi=>?_;rw[oK,oN,eval_map_algebraMap,J T zP,Mc]:eval t (c p u v)=t^p.natDegree*aevalAeval (t+u) w p)
lemma q(p:K[X][Y])(u v:L):oQ 0 (c p u v)=og u p.leadingCoeff:=by
 rw[c,oO,Finset.sum_eq_single p.natDegree];·simp[g,oN]
 ·simp_all[g];grind
 ·grind
abbrev cZ{p:K[X][Y]}P{u:L}U v:=(by rw[q];exact λe=>oU.2 P<|fb.1 U<|e.t zB:eval 0 (c p u v)≠0)
lemma ug[Infinite L]{p:K[X][Y]}(P:p≠0)(u){v:L}(V:TN K v)(n:c p u v≠0):(c p u v).natDegree=(vF p).natDegree+p.natDegree:=by
 let s:=vF p;let a:=c p u v;let b:=c s v u;let m:=s.natDegree+p.natDegree;have w:oQ 0 b≠0:=cZ ((mz _ vF.injective).2 P) V u;have h:a.reverse*X^m=b*X^a.natDegree:=by apply eq_of_infinite_eval_eq;refine(Set.finite_singleton (0:L)).infinite_compl.mono ?_;intro t (j:t≠0);let _:Invertible t⁻¹:=invertibleOfNonzero<|inv_ne_zero j;let r:=eval₂_reverse_mul_pow (wv _) t⁻¹ a;rw[invOf_eq_inv,inv_inv,oX,oX,fC,<-dm,div_eq_iff<|pZ _ j] at r;simp only[Set.mem_ofPred,oK,oJ,oH,r];rw[Ua p u<|show t⁻¹*(t+v-v)=1 by simp[j],Ua s v<|show t*(t⁻¹+u-u)=1 by simp[j]];unfold m s;rw[vH,fp,fC];field_simp
 let e:=cA natTrailingDegree h;rw[oW<|mt reverse_eq_zero.1 n,natTrailingDegree_reverse,oW<|show b≠0 by aesop,(natTrailingDegree_eq_zero (p:=b)).2 (.inr<|by simpa[oV] using w),za,za] at e;exact e.s
end RC.Cv
end
section
open IntermediateField
namespace RC
variable{L:Type*}[ds L][dF L]{S:FS L}{M:L≃+*L}
section
variable{u z:L}{A B C:Ct S M u}{f g:L≃+*L}{x y:L}
lemma Ct.trans(A:Ct S M u):TN (fO S) A.x:=λh=>A.h ((oI ..).1 h)
def Ct.i (A:Ct S M u):=An (vv A.x S)<|M A.x
def Ct.d (A : Ct S M u) :=
  (eb (fO S)⟮A.x⟯ (M A.x)).natDegree
lemma Ct.G (a : A.i) :
    Ib (fO S)⟮A.x⟯ (M A.x) := An.g a (fO S)⟮A.x⟯.toSubfield (by rw[mG];exact⟨vo (fO S) A.x,λx h=>(fO S)⟮A.x⟯.algebraMap_mem ⟨x,iF h⟩⟩)
lemma Ct.P(a:A.i):0<A.d:=wX (Ct.G a).bn
variable[dO L][eG L]
def Oh (C A:Ct S M u):=∃w∈C.F A.x,M A.x≠w
lemma Ct.l(P:A.i)(H:(A.F A.x).Finite):A.d≤(A.F A.x).ncard:=by
 let E:=(fO S)⟮A.x⟯
 let i:=Ct.G P
 let p:=eb E.toSubfield (M A.x)
 have d:(p.rootSet L).ncard=A.d:=by
  change Nat.card (p.rootSet L)=_
  rw[Nat.card_eq_fintype_card]
  exact oY (wT i.bn).separable (vd _)
 rw[←d];apply Set.ncard_le_ncard _ H
 intro y Y
 let⟨f,F,x⟩:=vM E.toSubfield ((isConjRoot_iff_mem_minpoly_rootSet i.bn).2 Y)
 exact⟨f,λa h => F _ (E.algebraMap_mem ⟨a,h⟩),F _ (vo _ _),x⟩
lemma TR.t(h:TR A B C):∃P Q R:Ct S M u,TR P Q R/\P.F=Q.F:=by let⟨b,U⟩:=B.r A.h;let⟨c,H⟩:=C.r A.h;by_contra! p;exact h.n A.s U H (λe=>p _ _ _ h<|Ct.b (e▸A.s) U) (λe=>p _ _ _ h.z<|Ct.b (e▸A.s) H)<|λe=>p _ _ _ h.w.z<|Ct.b (e▸U) H
lemma TR.s (h:TR A B C)(e:A.F=B.F):A.i/\A.d<=2/\(¬Oh A A∨A.F≠C.F->A.d=1):=by let⟨f,n,H⟩:=((λE=>(by
 let a:=A.s;by_cases s:∀b∈A.F A.x,b=M A.x;·rw[Set.eq_singleton_iff_unique_mem.2 ⟨a,s⟩];simp
 push Not at s;let⟨b,q,H⟩:=s;let p:=E▸q;let⟨c,P⟩:=C.r A.h;let e:A.F=C.F:=by
  by_cases Q:M A.x=c;·exact Ct.b (zP) P
  by_cases u:b=c;·exact Ct.b (zP) P
  exact(h.n a p P H.s Q u).elim
 rw[show A.F A.x={M A.x,b}by ext d;refine⟨λD=>?_,zP⟩;grind[n,e▸D],Set.ncard_pair H.s];exact⟨zB,LR,λh=>(h.bD (λk=>k ⟨b,q,H.s⟩) (· e)).elim⟩:(A.F A.x).Finite/\(A.F A.x).ncard<=2/\(¬Oh A A∨A.F≠C.F->(A.F A.x).ncard<=1))) e);let a:=(λh=>show A.i by
 by_contra n;let⟨w,W⟩:=fH<|vv A.x S∪h.toFinset;let⟨f,F,X⟩:=vf (fO<|vv A.x S) (λh=>n<|(oI _ _).1 h)<|λh=>(λH=>W<|H.mono SU)<|(oI _ _).1 h;let g:FX (vv A.x S) f:=F;exact W<|aM<|Mu _<|h.mem_toFinset.2<|⟨f,g.sub zB,g.o _<|MI _ _,X⟩) f;let g:=Ct.l a f;grind[lA,Ct.P]
end
variable{u:L}{A B C:Ct S M u}{f g:L≃+*L}{x y v w:L}
def ct S (M:L≃+*L)u:=(vv u<|vv (M u) S:FS L)
omit[dF L] in
lemma Tb(S:FS L)(t)(u:L):S⊆ct S t u:=(mq ..).t (mq ..)
lemma LK.F(h:LK A B C):¬An (ct S M A.x) B.x:=λa=>h.f.f (aM<|Mu _ B.e) B.h<|a.mono<|mI (Mu _ A.e)
  <|mI (Mu _ A.W) SU
omit[dF L] in
lemma BU(HT:(x-u)*(w-v)=1):v=w-(x-u)⁻¹:=zP
omit[dF L] in
lemma Po(HT:(x-u)*(w-v)=1):w=v+(x-u)⁻¹:=zP
lemma Ct.n(h:An (ct S M u) A.x):An (ct S M u)<|M A.x:=by rw[Po A.H];exact ro (aM (mr (MI ..))) (rb (q9 h (aM (MI ..))))
structure Fx(S:FS L)(M:L≃+*L)(u:L)(f:L≃+*L):Prop where
 i:FX S f
 first:f u=u
 scn:f (M u)=M u
section
variable(h:Fx S M u f)
include h
lemma Fx.HT(A:Ct S M u):(f A.x-u)*(f (M A.x)-M u)=1:=by let e:=cA f A.H;rwa[cU,Ms,Ms,h.first,h.scn,map_one] at e
end
def Qx (f:L≃+*L)(D:d9 QQ L L):d9 QQ L L:=by
 refine⟨(f.toAddMonoidHom.comp<|D.toLinearMap.toAddMonoidHom.comp f.symm.toAddMonoidHom).toRatLinearMap,?_,?_⟩
 ·simp
 ·simp_all
lemma DA(f:L≃+*L)(D)(x):Qx f D (f x)=f (D x):=(zB:f _=_)
lemma XT(D:d9 QQ L L)(X:D x=0)(W:D w=0)(U:(x-u)*(w-v)=1):D u+(x-u)^2*D v=0:=by let e:=cA D U;rw[D.leibniz,Ms,Ms,X,W,D.map_one_eq_zero,sE,sE] at e;grind
lemma Kl.o{D}(h:Kl D S)(U:D u=0)(hv:D (M u)=0):Kl D<|ct S M u:=λx X=>by
 rcases lY.1 X with rfl|X;·grind
 aesop
lemma An.m{T:FS L}(q:An S x)(F:∀a∈S,f a∈fO T):An T<|f x:=let E:=(fO T).comap f.toRingHom;let e:E→+*fO T:=(f.toRingHom.comp E.subtype).codRestrict (fO T)<|λx=>x.2;(oI ..).1<|rn e f (q.g E F) e.injective rfl
lemma An.p(h:An (vv x S) w)(F:FX S f):An (vv (f x) S)<|f w:=h.m λa p=>iF (by grind[F.o])
lemma Hw{S:FS L}(X:¬An S x)(Y:¬An (vv x S) y)(U:An (vv w S) x)(V:An (vv w S) y):False:=by let D:=Dm (S:=vv y<|vv x S) (T:=vv w S) (by simp only[mG];exact⟨V,U,CV.o (mq ..)⟩);rw[dI Y,dI X] at D;let H:=Tu S {w};rw[l8] at H;let h:=Nb ({w}:FS L);rw[l5] at h;omega
variable[dO L][eG L]
abbrev Hm (X:¬An S x)(Y:¬An S y):=show∃f:L≃+*L,FX S f/\f x=y from vf _ (λh=>X ((oI ..).1 h)) (λh=>Y ((oI ..).1 h))
abbrev NI (X:¬An (ct S M u) x)(Y:¬An (ct S M u) y):=(by let⟨f,F,h⟩:=Hm X Y;exact⟨f,⟨F.sub (Tb ..),F.o _ (MI ..),F.o _ (mr (MI ..))⟩,h⟩:∃f,Fx S M u f/\f x=y)
lemma Ct.a(a:A.i)(U:¬An S u):An (ct S M u) A.x:=by by_contra q;let⟨y,Y⟩:=fH<|vv A.x<|ct S M u;let⟨f,G,h⟩:=NI q<|λe=>Y<|e.mono zB;let X:¬An (vv A.x S) u:=λa=>Hw U λe=>q<|e.mono<|by grind[ct] a (aM (MI ..));let z:¬An (vv u<|vv A.x S) (f A.x):=λe=>Y<|h▸e.mono (by grind[ct]);exact Hw X z (OU (show A.x≠f A.x from λe=>Y (e.t h▸aM (MI ..))) (aM (mr (MI ..))) (aM (MI ..)) (An.mono a zB) ((An.p a G.i).mono zP) A.H<|G.HT A) (aM (MI ..))
abbrev TR.l{P Q R:Ct S M u}(h:TR A B C)(g:TR P Q R)(a:A.i)(b:B.i)(F:Fx S M u f)(t:f P.x=A.x)(T:f Q.x=B.x)(r:f R.x≠C.x)(j:f P.pd=A.pd)(s:f Q.pd=B.pd):=(by
 let⟨D,_,_,U,p,v⟩:=h.b.v;let⟨H,_,_,d,J,z⟩:=g.b.v;let E:=Qx f H;let k:Kl D S:=λx X=>U x<|C.c<|iF X;let l:Kl E S:=λx X=>let e:=DA f H x;by rwa[F.i.o x X,d _<|R.c<|iF X,eW] at e
 let I:=vv A.x<|vv B.x S;let e:Eo D E<|ct S M u:=by
  have K:Eo D E I:=by
   simp only[Eo,I,mG];refine⟨?_,?_,k.s l⟩;·grind[DA f H _]
   ·rw[v,<-T,DA f H _,z,e7,s]
  apply K.o;have w (P:Ct S M u)(p:P.i)(m:P.x∈I):Kn M I P.x:=⟨aM m,An.mono p<|mI m zP⟩;let c:=(w A a zP).o zP h.b.ne A.H B.H;simp only[CV,ct,mG];exact⟨c.1,c.2,CV.o zP⟩
 let c:E (f R.x)=0:=by rw[DA f H _,d _ R.o,eW]
 let q:E _=0:=by rw[DA f H _,d _ R.w,eW]
 let W:=U _ C.o;let H:=XT D W (U _ C.w) C.H;let Z:=XT E c q<|F.HT R;rw[<-e u (MI ..),<-e (M u) (mr (MI ..))] at Z;let n:=λV w=>A.m<|p.s.t<|DZ D (k.o V w)<|Ct.a a h.f;have P:f R.x+C.x=u+u:=by grind
 refine⟨P,λm=>?_⟩;let X:An (ct S M u) u:=aM (MI ..);let Y:An (ct S M u)<|f R.x:=by rw[eq_sub_of_add_eq P];exact q9 (ro X X) m
 let L:=cA D P;rw[eZ,eZ,DE D E e Y,c,W] at L;grind[fE C.H]:f R.x+C.x=u+u/\¬An (ct S M u) C.x)
end RC
end
section
open Polynomial IntermediateField
open scoped Polynomial.Bivariate
namespace RC.Cv
variable{L:Type*}[ds L]{K:eA L}{f:L≃+*L}{x w a b u v:L}[dO L][eG L][dW K]{p:K[X][Y]}
lemma Equation.l (h : Equation x w p)
    (q : TN K a) (A : oA a b p = 0) :
    ∃ f : L ≃+* L, (∀ z ∈ K, f z = z) ∧ f x = a ∧ f w = b := by
  let⟨j,H,J⟩ := vf K h.h q
  let e : oA x (j.symm b) p = 0 := by
    apply j.inj
    rw [← (λa b p=>(by let e:=vC K;let t:=y e j (λa=>(H _ a.2).s) a b p;rwa[(show oD (oD e) p=p by aesop)] at t:aevalAeval (j a) (j b) p=j (aevalAeval a b p))),J,j.apply_symm_apply,A,eW]
  let E := K⟮x⟯
  let⟨k,P,hkw⟩ := vM E.toSubfield (h.r _ e)
  refine⟨k.trans j,?_,?_,?_⟩
  · intro z Z
    rw [vB,P z (E.algebraMap_mem ⟨z,Z⟩),H z Z]
  · rw [vB,P x (vo K x),J]
  · simp_all
omit[dO L][eG L][dW K] in
lemma Bv(p:K[X][Y])(F:∀z∈K,f z=z)(hu:f u=u)(hv:f v=v):(c p u v).map f.toRingHom=c p u v:=by have e:(f:L→+*L).comp (tP K L)=tP K L:=wC λa=>F _ a.2;simp[c,g,taylor_apply,e,hu,hv,os,o0,oZ]
end RC.Cv
end
namespace RC
section
variable{L:Type*}[ds L][dF L]{S:FS L}{τ:L≃+*L}{u:L}
variable{A B C P Q R:Ct S τ u}{f g:L≃+*L}{s:FS L}
open Polynomial IntermediateField Cv
variable{x y w a b:L}
lemma Fz(A:Ct S τ u)(a:A.i)(X:¬An S u)(Y:¬An (vv u S) (τ u))(F:FX S f) (i:(f A.x-u)*(f (τ A.x)-τ u)=1):¬An (vv (f A.x) S) u:=λh=>Hw X Y h (by rw[BU i];exact q9 (An.p a F) (rb (q9 (aM (MI ..)) h)))
variable[dO L][eG L]
lemma TR.j(h:TR A B C)(a:A.i)(b:B.i):¬An (vv u S) (τ u):=by
 intro H;let p:CV (ct S τ u)<|vv u S:=by simp only[CV,ct,mG];grind[aM,MI ..,CV.o,mq ..]
 exact Hw A.h λq=>h.b.F<|An.mono q<|by grind[ct] ((Ct.a a h.f).trn p)<|(Ct.a b h.f).trn p
structure RtL(A:Ct S τ u)(s:FS L):Prop where
 i:#s∣2*A.d
 m:∀a,a∈s↔∃g:L≃+*L,Fx S τ u g/\g A.x=a
lemma RtL.root(S:RtL A s):A.x∈s:=(S.m _).2 ⟨vC _,⟨λ_ _=>rfl,rfl,rfl⟩,rfl⟩
abbrev RtL.image (h:RtL A s)(F:Fx S τ u f){x}X:=(by obtain⟨g,G,rfl⟩:=(h.m x).1 X;exact(h.m _).2 ⟨g.trans f,⟨G.i.trans F.i,(cA f G.first).t F.first,(cA f G.scn).t F.scn⟩,rfl⟩:f x∈s)
lemma TR.M(h:TR A B C){R}(q:TR P R C)(F:Fx S τ u f)(p:f A.x=P.x)(c:Oh C P):f A.pd=P.pd:=h.m q F.i (g:=vC _) (λ_ _=>rfl) p (by let H:=F.HT A;rw[p] at H;exact(Po H).t (Po P.H).s) c
lemma oE{P Q:Ct S τ u}(h:Oh P P)(e:P.F=Q.F):Oh Q P:=by simp_all[Oh]
omit[dF L] in
private lemma RI{q:L[X]}{t:L}(h:q.map f.toRingHom=q):oQ (f t) q=f (oQ t q):=let e:=eval_map_apply (p:=q) f.toRingHom t;by rwa[h] at e
lemma HV(a:A.i)(X:¬An S u)(Y:¬An (vv u S) (τ u))(F:FX S f) (i:(f A.x-u)*(f (τ A.x)-τ u)=1):∃g,Fx S τ u g/\g A.x=f A.x:=by
 let n:=Fz A a X Y F i;let d:=Fz A a X Y (f:=vC _) (λ_ _=>rfl) A.H;let W:=An.p a F;let E:=vv (f A.x) S;let⟨j,J,U⟩:=Hm (x:=f u) (S:=E) (λh=>d<|by simpa using An.p h F.symm) n;let l:=J.o _ (MI ..);let r:=J _<|MF.2 W;refine⟨f.trans j,⟨F.trans<|J.sub zP,U,?_⟩,l⟩;change j (f<|τ u)=τ u;conv_lhs=>rw[BU A.H]
 rw[Ms,fF,Ms,Ms,fF,Ms,r,l,U];exact(BU i).s
omit[dO L][eG L] in
lemma LC(h:Stb τ S):∀x∈fO S,τ x∈fO S:=λ_ X=>MF.2<|(MF.1 X).m λa A=>iF<|h a A
abbrev Hv (h:Stb τ S)(t:IV τ)H (X:¬An S u)Y:=(by
 let x:=A.x;let w:=τ x;let⟨f,F,a⟩:=Hm A.h X;let D:=Fz A H X Y (f:=vC _) (λ_ _=>rfl) A.H;let E:=vv x S;let J:(x-u)*(w-τ u)=1:=A.H;let P:An E x:=aM (MI ..);let Q:x≠u:=λh=>D<|zP;let n:w-f w≠0:=by
  intro j;let e:An (vv w S) x:=by
   conv_rhs=>rw[<-t x]
   exact An.m H λy m=>iF (by rcases lY.1 m with rfl|e;exact MI ..;exact mr<|h y e)
  let W:=An.p e F;rw[a,<-ek.1 j] at W;exact D<|W.trn<|by rw[mG];exact⟨H,CV.o zP⟩
 let p:=(u-x)/(w-f w);let⟨t,T⟩:=vg ((u-x)^2+4*p) (by decide:0<2);let⟨z,s,Z⟩:∃z,¬An E z/\(x-z)*(u-z)=p:=by
  by_cases q:An E<|(x+u+t)/2
  ·refine⟨(x+u-t)/2,λH=>D ?_,by linear_combination T/4⟩;conv_rhs=>rw[show u=(x+u+t)/2+(x+u-t)/2-x by ring]
   exact q9 (ro q H) P
  ·exact⟨_,q,by linear_combination T/4⟩
 let⟨g,G,B⟩:=Hm s D;let l:=G.o _ (MI ..);let e:=cA g<|(d5 n).1 Z;rw[cU,cU,Ms,Ms,Ms,Ms,l,(G _<|MF.2 H),B] at e;have i:(g u-u)*(g (f w)-τ u)=1:=by apply Ul<|fE J;linear_combination-e+(g u-u)*J
 let⟨j,L,b⟩:=HV H X Y (F.trans<|G.sub zP) (by simp[vB,a];exact i);exact⟨j,L,by rw[b,vB,a];exact(g.inj.ne Q.s).trans_eq l⟩:∃j,Fx S τ u j/\j A.x≠A.x)
abbrev TR.r (r:TR A B C)(H:IV τ)a b:=(by
  let k:=LC r.v
  let T:=τ;let x:=A.x;let v:=τ u;let K:=fO S
  let J:(x-u)*(τ x-v)=1:=A.H
  let e:=r.j a b
  let⟨p,h⟩:=qt A.trans (Ct.G a)
  let q:TN K u:=λh=>r.f ((oI ..).1 h)
  let j:TN K v:=λh=>e (((oI ..).1 h).mono zP)
  let n:c p u v≠0:=λZ=>cZ h.ne q v (by rw[Z,n9])
  let I:=a
  have y (a b:L)(M:oA a b p=0)(i:(a-u)*(b-v)=1):∃g,Fx S τ u g/\g A.x=a:=by
   obtain⟨f,F,g,l⟩:∃f:L≃+*L,FX S f/\f x=a/\f (τ x)=b:=by
    by_cases Q:An S a
    ·let X:TN K (τ b):=λq=>e (by
       let Y:=An.m ((oI ..).1 q) (T:=S) (f:=τ) λz m=>iF (r.v z m);rw[H] at Y
       change An _ v;rw[BU i];exact q9 (Y.mono zP) (rb (q9 (Q.mono zP) (aM (MI ..)))))
     let⟨f,P,F,G⟩:=h.l X (show oA (τ b) (τ a) p=0 by let d:=map_dvd (oA a b) (h.t H k);rw[M,zero_dvd_iff] at d;let l:=Bs H k (τ b) (τ a) p;rw[H,H,d] at l;exact τ.inj (l.s.t (eW τ).s))
     have L:=P _ (k _ (MF.2 Q))
     exact(A.h ((τ.inj (f.inj (G.t L.s))).s ▸ Q)).elim
    ·exact h.l (λz=>Q ((oI ..).1 z)) M
   obtain⟨t,P,O⟩:=HV I r.f e F (by rw[g,l];exact i)
   exact⟨t,P,O.t g⟩
  have U {t}(L:oQ t (c p u v)=0):∃g,Fx S τ u g/\g A.x=t+u:=by
    let H:t≠0:=λz=>by rw[z] at L;exact cZ h.ne q v L
    let i:t*((t⁻¹+v)-v)=1:=zP
    rw[Ua p u i] at L
    exact y _ _ ((e8.1 L).au (pZ _ H)) zP
  refine⟨(c p u v).roots.toFinset.map ((vr u).toEmbedding),?_,?_⟩
  · have z:(c p u v).roots.card=2*(eb K⟮x⟯ (T x)).natDegree:=by rw[
      ← (vd (c p u v)).natDegree_eq_card_roots,
      ug h.ne u j n,(show (vF p).natDegree=p.natDegree by
       let e:=cJ H k;let E:IV e:=λ_=>qy (H _);let D:=h.t H k;let d:=map_dvd (W e) D;rw[Nm E p] at d
       rw[<-(λp=>oB (f:=(oD e).toRingHom) (oD e).inj _)];exact lA (o3 d h.ne) (o3 D ((mz (W e) (W e).inj).2 h.ne))),h.d,fI]
    unfold Ct.d;rw[Finset.card_map,←z,←x5]
    use o2 (x-u) (c p u v)
    conv_rhs=>rw [←smul_eq_mul,←sK]
    refine um rfl λt ht=>?_
    obtain⟨g,⟨V,G,P⟩,w⟩:=U ((o1 n).1 (x4.1 ht))
    rw[count_roots,eq_rootMultiplicity_map (f:=g.toRingHom) g.inj (x-u),Bv p V G P]
    change _=o2 (g _) _
    rw [Ms,w,G,Ad]
  · intro a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t,Q,rfl⟩
      exact U ((o1 n).1 (by grind))
    · rintro ⟨g,⟨V,G,P⟩,rfl⟩
      refine⟨g (x-u),x4.2 ((o1 n).2 ?_),?_⟩
      · rw [IsRoot.def,RI (Bv p V G P),Ua p u J,
          aC,h.v,tB,eW]
      · simp[G,x]:∃s,RtL A s)
lemma TR.i(h:TR A B C)(a:A.i)(b:B.i)(H:RtL A s)(e:A.F=P.F):P.x∈s:=by let w:=e.symm▸P.s;let⟨f,F,x,w⟩:=w;let⟨g,G,q⟩:=HV a h.f (h.j a b) F (by rw[x,w];exact P.H);exact(H.m _).2 zP
abbrev Uj (e:_≠_):=(let⟨w,W⟩:=C.r A.h;⟨w,W,λh=>e<|Ct.b A.s<|h.s▸W⟩:Oh C A)
section
variable(h:TR A B C)(t:IV τ)(J:A.F=B.F)
include h t J
abbrev TR.e (d:¬Oh A A∨A.F≠C.F):=(by
 let⟨P,_,v⟩:=h.s J;let Q:=(h.w.s J.s).1;let⟨s,p⟩:=h.r t P Q;convert p using 1;apply eq_of_subset_of_card_le;·exact mI p.root<|mL.2<|h.i P Q p J
 apply (N.le_of_dvd (N.mul_pos (by decide)<|Ct.P P) p.i).t;rw[v d,IM (by simpa using h.b.ne:A.x∉({B.x}:FS L)),l5]:RtL A {A.x,B.x})
lemma TR.o(e:A.F=C.F):Oh A A:=by by_contra n;let p:=h.e t J (.inl n);simpa[h.d.ne.s,h.k.ne.s] using h.i (h.s J).1 (h.w.s J.s).1 p e
lemma TR.T (d:A.F≠C.F):False:=by
 let P:=(h.s J).1;let Q:=(h.w.s J.s).1;let p:=h.e t J (.inr d);let⟨f,F,x,hm⟩:∃f,Fx S τ u f/\f C.x≠C.x/\(f C.x+C.x≠u+u\/An (ct S τ u) C.x):=(by
  by_cases q:An (ct S τ u) C.x
  ·let c:=(show C.i from by
   by_contra n;let D:=Dm (S:=vv A.x<|ct S τ C.x) (T:=ct S τ u)
    (by simp only[mG,ct];exact⟨Ct.a P h.f,q,Ct.n q,CV.o (Tb ..)⟩);rw[dI h.d.r.F,ct,l2,dI n,dI C.h,ct,l2,dI<|h.j P Q,dI h.f] at D;omega);grind[Hv h.v t c h.f<|h.j P Q]
  let⟨f,G,H⟩:=NI q (y:=-C.x)<|λe=>q (by simpa[An] using rp e);have:C.x≠0:=λe=>C.h (by rw[e];exact MF.1 zB);have:u≠0:=λe=>h.f (by rw[e];exact MF.1 zB);exact⟨f,G,zP,zP⟩);let q:=p.image F p.root;let H:=p.image F<|mr<|mem_singleton_self B.x;let U:=Uj d;let o:Oh C B:=Uj zb;let n:=f.inj.ne h.b.ne;suffices hh:f C.x+C.x=u+u/\¬An (ct S τ u) C.x from zP;simp at q H;rcases q with a|a
 ·let b:f B.x=B.x:=zP;exact h.l h P Q F a b x (h.M h F a U)
  <|h.w.M h.w F b o
 ·let b:f B.x=A.x:=zP;exact h.l h.w P Q F b a x (h.w.M h F b U)
  <|h.M h.w F a o
end
abbrev TR.p (h:TR A B C)t (E:A.F=B.F)(e:A.F=C.F)F (p:f A.x=P.x)(m:P=A\/P=B\/P=C):=(by
 rcases m with rfl|rfl|rfl;·exact h.M h F p<|oE (h.o t E e) e
 ·let H:=E.s.t e;exact h.M h.w F p<|oE (h.w.o t E.s H) H
 ·let H:=e.s.t E;exact h.z.M h.z.w F p<|oE (h.z.w.o t e.s H) H:f A.pd=P.pd)
set_option maxHeartbeats 600000 in
lemma TR.h(h:TR A B C)(T:IV τ) (E:A.F=B.F)(e:A.F=C.F):False:=by
 let a:=(h.s E).1;let hb:=(h.w.s E.s).1;let c:=h.z.w;let⟨q,d,_⟩:=c.s e.s;let⟨s,H⟩:=c.r T q a;let K:=c.i q a H e.s;let j:=c.i q a H<|e.s.t E;let t:FS L:={A.x,B.x,C.x};let G:=mI K<|mI j<|mL.2 H.root;have hn:A.x∉({B.x,C.x}:FS L):=by simp[h.b.ne,h.d.ne]
 have hn':B.x∉({C.x}:FS L):=by simp[h.k.ne]
 have hh':#t=3:=zP;have hs':#s=4:=by
  let l:=H.i;have ht:#t<=#s:=Cl G;have:=N.le_of_dvd (N.mul_pos (by decide)<|Ct.P q) l;have h:#s≠3:=by intro e;rw[e] at l;have:=Ct.P q;interval_cases C.d<;>norm_num at l
  omega
 let⟨v,Z,hv'⟩:=exists_mem_notMem_of_card_lt_card
  (show#t<#s by omega);obtain⟨f,F,rfl⟩:=(H.m _).1 Z;have heq:s.erase (f C.x)=t:=(eq_of_subset_of_card_le zP<|by grind).s;have V:f A.x∈t:=heq▸(mem_erase.2 ⟨f.inj.ne h.d.ne,H.image F K⟩);have b:f B.x∈t:=heq▸(mem_erase.2 ⟨f.inj.ne h.k.ne,H.image F j⟩);obtain⟨P,Q,R,D,J,z,p,w,I⟩:∃P Q R,TR P Q R/\f A.x=P.x/\f B.x=Q.x/\(P=A∨P=B∨P=C)/\(Q=A∨Q=B∨Q=C)/\(R=A∨R=B∨R=C):=by have:=f.inj.ne h.b.ne;have:=h.z;have:=h.w;have:=h.w.z;have:=h.w.z.w;grind
 have g (U:Ct S τ u)(hu:U=A∨U=B∨U=C):U.i/\U.x∈t:=zP;let k:=h.w.p T E.s (E.s.t e) F z
  (by tauto);exact(D.l h (g P p).1 (g Q w).1 F J z zP (h.p T E e F J p) k).2
 <|Ct.a (g R I).1 h.f
abbrev gD:=by
 apply Lift.f;intro L hL h0 halg U t T;let:eG L:=IJ.uncountable (f:=λx:O=>T.a {x})<|λx y h=>singleton_injective<|T.ia h;let⟨F⟩:=T.q t;let⟨S,u,A,B,C,h⟩:∃S u,∃A B C:Ct S U u,TR A B C:=(by
  let⟨G,X,y,P⟩:=F.xv;let S:=F.K∪F.Z;let a:=pS F.S G.c G.B G.GV G.z G.A;let p:=pS F.T G.c G.kY G.GV G.o G.a;let q:=pS F.pz G.c G.P G.GV G.z G.q;let H:=pS F.pz G.c G.P G.GV G.o G.d;refine⟨S,F.u,⟨F.X,F.x,G.l F.x,F.e,F.XE,F.q,F.H.1,X⟩,⟨F.Y,F.y,G.g F.y,F.M,F.ye,F.j,F.H.2.1,y⟩,⟨F.P,F.p,-G.l F.p,F.m,F.Cr,F.b,F.H.2.2,ze ⟩,F.KS.u F.zS,by apply F.o.o.symm.f _ F.Cx;let y:F.Y⊆F.K∪(F.X∪F.Y):=sU.t sU;exact OU F.D.1 (aM<|(SU.t sU) F.e) (aM<|y F.M) (aM<|(SU.t sU) F.XE) (aM<|y F.ye) F.H.1 F.H.2.1,⟨F.o.r.s.i,F.z.x.e,F.D.1,?_⟩,⟨F.xZ.r.s.i,F.z.p.e,F.D.2.1,?_⟩,⟨F.jk.r.s.i,F.z.y.e,F.D.2.2,?_⟩⟩
  ·let Q:Kl (G.l-G.g)<|S∪F.P:=λx h=>ek.2<|((G.z.s G.o).u G.p) x h;refine⟨G.l-G.g,a.sub G.v.P,G.s.P.sub p,Q.fld,?_,?_⟩
   ·change G.l F.x-G.g F.x=G.l F.x;rw[G.v _<|Mu _ F.e,Sz]
   ·change G.l F.y-G.g F.y=-G.g F.y;rw[G.s _<|Mu _ F.M,fS]
  ·exact⟨G.l,a,q,G.s.fld,rfl,zB ⟩
  ·exact⟨G.g,p,H,G.v.fld,rfl,(G.p F.p F.m).s.t zB ⟩);let⟨P,Q,R,H,e⟩:=h.t;by_cases d:P.F=R.F;·exact H.h t e d
 ·exact H.T t e d
end
namespace Y4
lemma P{σ}[Nc σ][b5 R0 σ][b4 σ]{b}(j:N)(k)(e)(E:0<e):∃N:N0,∀n:N0,N<=n->∀(F:Fm)(v:E2->σ)(p:σ->σ->σ->Prop),#F.Pn<=n->(∀i∈F.Pn,#(F.Pn.filter λa=>v a=v i)<=j)->Net.u p b->(∀z∈F.CN,p (v<|F.a z) (v<|F.b z)<|v<|F.c z)->e*(n:R0)^2<=#F.CN->dk (Pattern k F.a F.b F.c F.CN):=by induction k generalizing e with
 |zero=>use 1;intro n Q F v p H V u Z D;let c:=Lo zR D;let⟨z,Z⟩:=kT.1 (xF c:0<F.CN.card);exact⟨stt Z F.a F.b F.c⟩
 |succ k ih=>
  let⟨K,U⟩:=Net.K σ (D:=4*b) zB;let C:=3*K^3+1;let d:=e/16/(C:R0);let X:(0:R)<C:=by positivity
  let D:0<d:=zR;let⟨M,Y⟩:=S d D;let m:=M+j+1;let q:0< m:=zP;let⟨N,O⟩:=ih (e/16/(m:R)^8) zR;refine⟨xL m N,?_⟩;intro n Q F v p H V u Z E;let⟨T,g,t,l⟩:=Iz F;let h z y:=F.K z<|g y;let⟨w,c,a⟩:=Net.P U (lM Q) F.Pn v (λi h=>(V i h).tl zX) H T F.a F.b F.c (λz y=>(h z y).1) (λz y=>(h z y).2.1) (λz y=>(h z y).2.2.1) u<|λz y=>Z z<|g y;let⟨r,J⟩:=nF _ w q c;let A:Z8 F T m:=⟨F.Pn,w,r,g,λz y=>⟨(h z y).1,(h z y).2.1,(h z y).2.2.1⟩,J,l⟩;let⟨W,⟨P⟩,B⟩:=A.V q d D<|Y m zX;let b:(m:R0)^2*#A.b<=(C:R0)*n^2:=by exact xF a
  have f:d*(m:R0)^2*#A.b<=e/16*(n:R0)^2:=by rw[ma];apply(Y6 b D.le).t;rw[<-ma,show d*C=e/16 from Y8 _ X.a9]
  have L:(#F.CN:R0)<=(8:R0)*(#T:R0):=xF t;let G:Fm:=⟨F.Pn,W,F.a,F.b,F.c,λz h=>F.K z<|P.sub h⟩;let⟨T⟩:=O n (Lx Q) G v p H V u (λz h=>Z z<|P.sub h) (by change _<=(#W:R0);rw[vq,DI<|zR];linarith! only[E,B,f,L]);exact⟨P.e T⟩
end RC.Y4
section
open MvPolynomial
namespace RC
lemma Kr(σ)[Nc σ][b5 R σ][b4 σ](b)(j:N):∀E:R,0<E->∃N:N0,∀n:N0,N<=n->∀(F:Fm)(v:E2->σ)(p:σ->σ->σ->Prop),#F.Pn<=n->(∀i∈F.Pn,#(F.Pn.filter λa=>v a=v i)<=j)->Net.u p b->(∀z∈F.CN,p (v<|F.a z) (v<|F.b z)<|v<|F.c z)->(#F.CN:R)<E*(n:R)^2:=by intro E e;let⟨k,Q⟩:=gD;let⟨N,u⟩:=Y4.P (σ:=σ) (b:=b) j k E e;refine⟨N,?_⟩;intro n H F v p q V P Z;by_contra! d;let⟨T⟩:=u n H F v p q V P Z d;exact Q.false T.t
end RC
end
namespace RC.FR.Y3
variable{α:Type*}
def shf (π:vs α)m (f:α->R)x:=(𝔼 k∈k8 m,f ((π^k) x):R)
abbrev k h m (f:α->R)x:=show shf h m f x=(∑k∈k8 m,_)/m by rw[shf,eD,cr]
@[simp] lemma hZ(h)(f:α->R)(x):shf h 0 f x=0:=by simp[k]
section
variable(π:vs α)(m:N)
include π m
lemma Hb(f)(x):|shf π m f x|<=shf π m (λy=>|f y|) x:=Ae ..
lemma Hu(f g)(x):shf π m (λy=>f y-g y) x=shf π m f x-shf π m g x:=Ed ..
lemma Hi{f g}(h:∀x,f x<=g x)(x):shf π m f x<=shf π m g x:=eL zP
lemma S{f}{M}(H:0<=M)(h:∀x,f x<=M)(x):shf π m f x<=M:=by
 rcases uj m with rfl|hm;·exact xJ H
 ·exact mS zP<|zP
lemma HB{f}{M}(H:0<=M)(h:∀x,|f x|<=M)(x):|shf π m f x|<=M:=(Hb ..).t<|by grind[S]
end
lemma J[FT α](h:vs α)(f:α->R):𝔼 x,f (h x)=𝔼 x,f x:=qj h _ _<|zP
lemma n[FT α](h){m}(hm:0< m)(f:α->R):𝔼 x,shf h m f x=𝔼 x,f x:=by unfold shf;rw[mV];simp[J];exact mU zP _
lemma G[FT α](h){m}(M:0< m)(f:α->R):𝔼 x,|shf h m f x|<=𝔼 x,|f x|:=(eL (λ_ _=>Hb ..)).tq<|n _ M _
def z (p:R2)(s t:R):R2:=(xL p.1<|p.2+s,xL p.2<|p.1-t)
def w (c:R)(p:R2):R2:=(xL c 0+p.1,xL (-c) 0+p.2)
lemma A(c)(p)(s t):w c (z p s t)=z (w c p) (s+c) (t+c):=by grind[w,z]
def P (d:R)(p q:R2):Prop:=0<=q.2-p.2/\q.2-p.2<=q.1-p.1/\q.1-p.1<=q.2-p.2+d/\(p.2<p.1->d<=q.1-p.1)
def vz (d:R)(p q:R2):=if p.2<p.1 then q.1-p.1 else q.2-p.2+d/2
lemma Nf{d p q}(s t)(H:P d p q):let u:=z p s t;let v:=z q (s+d) t
 P d u v/\q.1-p.1<=v.1-u.1/\vz d p q<=vz d u v/\((p.2<p.1↔u.2<u.1)\/vz d p q+d/2<=vz d u v):=by simp only[P,vz,z] at*;grind
section
variable(h:vs α)(f:α->R)(a b:R)
def bb (c:R)(n:N)x:=∑j∈k8 n,f ((h^j) x)-c*n
def pp:N->α->R2 | 0,_=>(0,0) | n+1,x=>z (pp n x) (bb h f b (n+1) x)<|bb h f a (n+1) x
def qq n x:=w (f x-a)<|pp h f a b n<|h x
lemma Nk(c n x):bb h f c (n+1) x=bb h f c n (h x)+f x-c:=by simp[bb,mY,pw];ring
lemma NY(n x):qq h f a b (n+1) x=z (qq h f a b n x) (bb h f b (n+2) x+(b-a)) (bb h f a (n+2) x):=by grind[qq,pp,A,Nk]
def vz'(n:N)x:=vz (b-a) (pp h f a b (n+1) x)<|qq h f a b n x
variable{a b}(e:a<b)
include e
lemma ou(n)(x):P (b-a) (pp h f a b (n+1) x)<|qq h f a b n x:=by induction n with
 |zero=>simp[pp,qq,w,z,P,bb];grind |succ n ih=>rw[NY,pp];grind[Nf]
lemma zm(n k)(x)(l:n<=k):let p:=pp h f a b (n+1) x;let u:=pp h f a b (k+1) x
 (qq h f a b n x).1-p.1<=(qq h f a b k x).1-u.1/\vz' h f a b n x<=vz' h f a b k x/\((p.2<p.1↔u.2<u.1)\/vz' h f a b n x+(b-a)/2<=vz' h f a b k x):=by induction k,l using Nat.le_induction with
 |base=>simp |succ k _ ih=>grind[vz',NY,show pp h f a b (k+2) x=_ from pp.eq_2 _ _ _ _ _ _,Nf,ou,pp.eq_2]
lemma posG{n}{x}(g:b<shf h (n+1) f x):(pp h f a b (n+1) x).2<(pp h f a b (n+1) x).1:=by rw[k,lt_div_iff₀<|zR] at g;let w:=Y7 e.le (cn<|n+1:(0:R)<=_);rw[pp];simp only[z,bb];grind
lemma Mr{n}{x}(g:shf h (n+1) f x<a):¬(pp h f a b (n+1) x).2<(pp h f a b (n+1) x).1:=by rw[k,Di<|zR] at g;let w:=Y7 e.le (cn<|n+1:(0:R)<=_);rw[pp];simp only[z,bb];grind
lemma MZ[FT α](n:N):𝔼 x,((qq h f a b n x).1-(pp h f a b (n+1) x).1)<=𝔼 x,xL (f x-a) 0:=by
 apply Ln (b:=𝔼 x,(xL (f x-a) 0+(pp h f a b n<|h x).1-(pp h f a b n x).1));·exact eL λx _=>by rw[pp,qq];simp[z,w];grind
 ·rw[Ed,Ea,J h<|λx=>(pp h f a b n x).1,Ad]
end
def xi π K f (x:α):=((k8<|K+1).sup' zP<|λm=>shf π m f x:R)
lemma Xm(h){m K}(hm:m<=K)(f:α->R)(x):shf h m f x<=xi h K f x:=le_sup' (λl=>shf h l f x) zP
lemma mW[FT α](H)(K){f:α->R}(p:∀x,0<=f x){t}(T:0<t):(𝔼 x,if t<xi H K f x then t else 0)<=𝔼 x,f x:=by
 rw[show 𝔼 x,f x=𝔼 x,xL (f x-0) 0 by simp[max_eq_left<|p _]];apply Ln _<|MZ H f T K;apply eL;intro x _;let G:=ou H f T K x;split
 ·rename_i u;let⟨m,M,e⟩:=exists_mem_eq_sup' (s:=k8<|K+1) zB<|λm=>shf H m f x;change t<(k8<|K+1).sup' _ _ at u;rw[e] at u;rcases m with _|m;·simp at u;grind
  ·exact (show t<=_ from by simpa using (ou H f T m x).2.2.2<|posG H f T u).t (zm H f T m K x zP).1
 ·grind[P]
abbrev b H m (f:α->R)x:=show shf H⁻¹ m f x=shf H m f _ by rw[k,k,<-sum_range_reflect (λj=>f _) m];exact cA (./(m:R))<|um rfl<|λi hi=>let h:m-1=i+(m-1-i):=zP;by calc f _
  _=f (H^i<|(H⁻¹^(i+(m-1-i))) x):=by simp[fp]
  _=_:=by rw[<-h]
lemma jP[FT α](H:vs α)(j:N)(g:α->R):𝔼 x,|g ((H^j) x)-g x|<=j*𝔼 x,|g (H x)-g x|:=by induction j with
 |zero=>simp |succ j ih=>simp[ps];let h:=eL (s:=lz) λx _=>Al (g<|H<|(H^j) x) (g<|(H^j) x)<|g x;rw[Ea,J (H^j)<|λx=>|g (H x)-g x|] at h;grind
lemma jI[FT α](h:vs α)(g:α->R):𝔼 x,|g (h⁻¹ x)-g x|=𝔼 x,|g (h x)-g x|:=by apply qj h⁻¹;simp[aB]
lemma Ep[FT α]{f:α->R}(g h:α->R){M}(b:∀x,|f x|<=M):|𝔼 x,f x*g x-𝔼 x,f x*h x|<=M*𝔼 x,|g x-h x|:=by rw[<-Ed,mx];apply(Ae ..).t;apply eL;intro x _;rw[<-mb,Am];exact zG
end Y3
namespace Ay
abbrev U:dA N:=↑(qb (aT:dA N))
abbrev Uq p:=(Filter.Eventually p U:Prop)
lemma UL:U<=aT:=qe _
def lim{X}[b9 X][dk X]f:=(U.limUnder f:X)
abbrev lC{X}[b9 X][fX X][dk X]{f}{s:cz X}(S:fT s)(h:Uq ..):=(by let⟨x,_,H⟩:=S.bh ((qb aT).map f) h;let t:Lf f U _:=H;rwa[lim,t.limUnder_eq]:Lf f U<|Y5<|lim f)
lemma lB{f}{M:R}(h:Uq λn=>|f n|<=M):Lf f U<|Y5<|lim f:=lC (w3 (a:=-M) (b:=M)) zP
lemma Im{f}{M:R}(h:∀n,0<=f n)(hb:∀n,f n<=M):Lf f U<|Y5<|lim f:=lC (w3 (a:=0) (b:=M)) ze
lemma sw(p:N->N->Prop)(h:∀j,Uq λn=>p j n):∃P:N->N,Lf P U aT/\Uq λn=>∀j≤P n,p j n:=by
 let q:=λn k=>∀j≤k,p j n;let Q k:Uq λn=>q n k:=(eF<|fi k).2 zP;use λn=>uo (q n) n,r5.2 ?_,?_;·exact λk=>by grind[f2,Q k,(ET k).fm UL,Nat.le_findGreatest]
 ·exact f1 (Q 0) λn H=>uk zG H
section
variable{Ω:N->Type*}[∀n,FT<|Ω n]
abbrev Vs (Ω:N->Type*):=∀n,Ω n->R
abbrev Pm (Ω:N->Type*):=∀n,vs<|Ω n
def BD (f:Vs Ω)M:=∀n x,|f n x|<=M
def men (f:Vs Ω)(n:N):R:=𝔼 x,f n x
def BL (f:Vs Ω)(n:N):R:=𝔼 x,|f n x|
def Av (f g:Vs Ω)(n:N):R:=𝔼 x,|f n x-g n x|
def Na (f g:Vs Ω):=Lf (Av f g) U<|Y5 0
def Ar (F:N->Vs Ω)g:=∀e:R,0<e->∀ᶠ j in aT,Uq λn=>Av (F j) g n<=e
lemma Tz(f:Vs Ω)(n):0<=BL f n:=En λ_ _=>AN _
lemma DN(f g:Vs Ω)(n):0<=Av f g n:=En λ_ _=>AN _
lemma Do(f g:Vs Ω)(n):Av f g n=Av g f n:=Ec rfl zP
lemma df(f g h:Vs Ω)(n):Av f h n<=Av f g n+Av g h n:=by unfold Av;rw[<-Ea];exact eL zP
variable[∀n,dk<|Ω n] in
lemma BD.M{f:Vs Ω}{M}(F:BD f M):Lf (men f) U<|Y5<|lim<|men f:=lB (.fa λn=>(Ae ..).t<|mS ly λx _=>F n x)
lemma Na.r(f:Vs Ω):Na f f:=by rw[Na,show Av f f=λ_=>0 by funext n;simp[Av]];exact Tn
lemma Na.symm{f g:Vs Ω}(h:Na f g):Na g f:=by rwa[Na,show Av g f=_ by funext n;exact Do ..]
lemma Na.trans{f g h:Vs Ω}(F:Na f g)(G:Na g h):Na f h:=by let H:=sP F G;rw[b7] at H;exact SQ (DN f h) (df f g h) H
lemma Na.eventually{f g:Vs Ω}(h:Na f g){E}(e:0<E):Uq λn=>Av f g n<=E:=(To.1 h).2 E e|>.m zP
lemma Na.V{f g:Vs Ω}(h:∀e:R,0<e->Uq λn=>Av f g n<=e):Na f g:=To.2 ⟨λa A=>.fa λn=>A.te<|(DN _ _) n,λe hε=>(h (e/2) zD).m zP⟩
end
open Y3
variable{Ω:N->Type*}[∀n,FT<|Ω n]
def BQ (π:Pm Ω)(f:Vs Ω):=λn x=>f n<|π n x
def EK (π:Pm Ω):=λn=>(π n)⁻¹
def Pw (π:Pm Ω)(k:N):=λn=>π n^k
def sH (π:Pm Ω)(f:Vs Ω)(m:N):=λn=>shf (π n) m<|f n
def Inv π (f:Vs Ω):=Na (BQ π f) f
def PJ π (f g:Vs Ω):=Ar (sH π f) g
omit[∀n,FT<|Ω n] in
lemma BD.a{f}{M}(F:BD f M)(H:0<=M) (h:Pm Ω)(m:N):BD (sH h f m) M:=λn=>HB _ m H<|F n
section
variable[∀n,dk<|Ω n]{f:Vs Ω}{M:O}
omit[∀n,FT<|Ω n] in
lemma BD.l(F:BD f M):0<=M:=(AN _).t<|F 0<|sj _
end
section
variable{f g h:Vs Ω}{π σ:Pm Ω}
lemma OH(h:Pm Ω)(f g)(n):Av (BQ h f) (BQ h g) n=Av f g n:=J (h n)<|λx=>|f n x-g n x|
lemma Na.m(h:Na f g)(H):Na (BQ H f)<|BQ H g:=by rwa[Na,show Av _ _=_ by funext n;exact OH ..]
lemma Na.s{r}(h:Na f g):Lf (λn=>r*Av f g n) U<|Y5 0:=xS<|Filter.Tendsto.const_mul r h
lemma Inv.i(h:Inv π f):Inv (EK π) f:=by rwa[Inv,Na,show Av _ f=_ by funext n;exact jI (π n)<|f n]
lemma Inv.t(h:Inv π f)(j):Inv (Pw π j) f:=SQ (DN _ _) (λn=>jP (π n) j<|f n)<|Na.s h
lemma Ar.i{F}(h:Ar F g)(i:∀j,Inv π<|F j):Inv π g:=Na.V<|λE hε=>let e:0<E/3:=zD;let⟨j,J⟩:=(h _ e).ah;f2 J (Na.eventually (i j) e)<|λn p H=>let b:=BQ π<|F j;let a:=df (BQ π g) b g n;by grind[OH,Do g,df b (F j) g n]
abbrev dh (h:Pm Ω)f g{m}M n:=(by simpa[Av,sH,Hu] using G (h n) M<|λx=>f n x-g n x:Av (sH h f m) (sH h g m) n<=Av f g n)
lemma MQ{E}(e:0<E)(M):∃t:R,0<t/\M*t<E:=⟨E/(|M|+1),zR,by rw[<-mD,Di zP];grind[Y7 (LA M) e.le]⟩
lemma PJ.t(p:PJ π f g)(i:Inv σ f)(c:∀n,Commute (π n)<|σ n):Inv σ g:=by
 apply Ar.i p;intro j;rcases uj j with rfl|hj;·exact Na.r _
 rw[Inv,show BQ σ (sH π f j)=sH π (BQ σ f) j by funext n x;exact Ec rfl<|λk _=>cA (f n)<|cA (λt:vs<|Ω n=>t x) ((c n).pow_left k).eq];solve_by_elim[SQ,DN,dh]
abbrev PJ.q{z}(p:PJ π f g)(q:PJ σ g z):=show Ar _ z from λε e=>f3 (p _<|Hp e) (q _<|Hp e) zQ λj P J h=>f2 P J λn Q H=>(df _ (sH σ g j) _ n).t<|(aA ((dh _ _ _ h _).t Q) H).t zD
end
def Cn (F:N->Vs Ω)(g:Vs Ω):=∀e:R,0<e->∃m:N,∀k:N,Uq λn=>∃E:Ω n->R,(∀x,0<=E x)/\𝔼 x,E x<=e/\∀j:N,m<=j->j<=k->∀x,|F j n x-g n x|<=E x
variable{π:Pm Ω}{f g h:Vs Ω}{M:O}
def AI p:=(if p then 1 else 0:R)
def Fq{α}[FT α](p:α->Prop):=(𝔼 x,AI (p x):R)
lemma gN(p):0<=AI p:=by grind[AI]
lemma gL(p):AI p<=1:=by grind[AI]
lemma GE{p}(P:p):AI p=1:=ip P
lemma gO{p}(P:¬p):AI p=0:=In P
lemma ga{p q}(h:p->q):AI p<=AI q:=by
 by_cases P:p;·grind
 ·grind[gO P,gN _]
variable{α o:Type*}
section
variable[FT α]{p q:α->Prop}
lemma fQ(p:α->Prop):0<=Fq p:=En λ_ _=>gN _
lemma rq(h:∀x,p x->q x):Fq p<=Fq q:=eL λx _=>ga<|h x
lemma fq(p q:α->Prop):Fq (λx=>p x\/q x)<=Fq p+Fq q:=by
 unfold Fq;rw[<-Ea];apply eL;intro x _;by_cases h:p x\/q x;·grind[lH,gN]
 ·grind[gO h]
lemma Qd(S)(p:o->α->Prop):Fq (λx=>∃j∈S,p j x)<=∑j∈S,Fq (p j):=by induction S using Io with |empty=>simp[Fq,AI] |insert j S hj ih=>grind[Ln _<|aA LR ih,Ln _ (fq ..)]
lemma fv{f:α->R}{t}(T:0<t)(F:∀x,0<=f x)(h:∀x,p x->t<=f x):Fq p<=(𝔼 x,f x)/t:=by
 rw[LI T,Fq,m1];apply eL;intro x _;by_cases P:p x
 ·rw[GE P,om];exact zG
 ·rw[gO P,tC];exact F x
lemma ZQ(h)(K){f:α->R}{t}(T:0<t)(F:∀x,0<=f x):Fq (λx=>t<xi h K f x)<=(𝔼 x,f x)/t:=by rw[LI T,Fq,m1];simpa[AI,ite_mul,om,tC] using mW h K F T
end
def Prf (F:N->Vs Ω)(g:Vs Ω):=∀e:R,0<e->∀d:R,0<d->∃m:N,∀k:N,Uq λn=>Fq (λx=>∃j:N,m<=j/\j<=k/\e< |F j n x-g n x|)<=d
lemma Bn(h:Pm Ω)(f)(m n):BL (sH h f m) n<=BL f n:=by
 rcases uj m with rfl|hm
 ·simp only[BL,sH,hZ,Az];exact eL zP
 ·exact G _ hm _
lemma qD(f g:Vs Ω)(n){E}(e:0<E):Fq (λx=>E< |f n x-g n x|)<=Av f g n/E:=fv e zP zP
lemma fP{α:Type*}[FT α](h:vs α)(p):Fq (λx=>p<|h x)=Fq p:=J h<|λx=>AI<|p x
lemma Prf.u{F}(h:Prf F g){E d:R}(e:0<E)(D:0<d):∃m:N,∀π,Inv π g->∀k:N,Uq λn=>Fq (λx=>∃j:N,m<=j/\j<=k/\E< |BQ π (F j) n x-g n x|)<=d:=by
 let⟨m,M⟩:=h _ (Hp e) _<|Hp D;use m;intro π i k;apply f2 (M k)<|Na.eventually i (show 0<d/2*(E/2) by bound);intro n p H;let a:=λx=>∃j,m<=j/\j<=k/\E/2< |F j n x-g n x|;let b:=λx=>E/2< |BQ π g n x-g n x|;apply Ln _ (show Fq (λx=>a _\/b x)<=d from(fq ..).t<|(aA (show Fq (λx=>a<|π n x)<=d/2 by rw[fP];exact p)<|(qD _ _ _<|zG).t<|(DI<|zG).2 H).t zD);apply rq;intro x⟨j,u,J,l⟩;by_cases B:b x;·exact zP
 ·refine .inl ⟨j,u,J,?_⟩;let q:=Al (BQ π (F j) n x) (BQ π g n x)<|g n x;unfold b at B;unfold BQ at l q B;linarith
structure Spd(π:Pm Ω)(f w:Vs Ω):Prop where
 c:Inv π w
 F:Prf (sH π f) w
 r:Prf (sH (EK π) f) w
lemma Spd.W(h:Spd π f g):Prf (λj=>BQ (EK π)<|sH (EK π) f j) g:=λε e d D=>let⟨m,X⟩:=h.r.u e D;⟨m,X _ h.c.i⟩
variable[∀n,dk<|Ω n]
def KB (F:N->R)(m k:N)(a b:R):=∃i j:N,m< i/\i<=k/\m<j/\j<=k/\F i<a/\b<F j
lemma FC(F:N->N->R){M t}(e:0<t)(h:∀j n,0<=F j n)(b:∀j n,F j n<=M):∃j,∀k,Uq λn=>F k n-F j n<t:=by let T j:=Im (h j)<|b j;let r:=qI<|λj=>lim<|F j;let H:BddAbove r:=⟨M,by rintro _⟨j,rfl⟩;exact ot (T j) (.fa<|b j)⟩;let⟨_,⟨j,rfl⟩,A⟩:=fZ (Set.range_nonempty _)<|fY (sSup r) e;exact⟨j,λk=>(To.1<|(T k).bo<|T j).2 _<|by linarith[le_csSup H<|show lim (F k)∈r from⟨k,rfl⟩]⟩
lemma KC(h)(F:∀n,BL f n<=M){a b p}(e:a<b)(w:0<p):∀ᶠ m:N in aT,∀k≥m,Uq λn=>Fq (λx=>KB (λj=>sH h f j n x) m k a b)<=p:=by
 let Z:=λj n x=>vz' (h n) (f n) a b j x;let E:=λj n=>𝔼 x,Z j n x;let d:=(b-a)/2;let D:0<d:=zP;let W (j n x):0<=Z j n x/\Z j n x<=(qq (h n) (f n) a b j x).1-(pp (h n) (f n) a b (j+1) x).1+d:=by let G:=ou (h n) (f n) e j x;unfold Z vz' vz;grind[P]
 let B (j n):E j n<=M+|a|+d:=by
  apply Ln<|eL<|λx _=>(W j n x).2;rw[Ea,eK];apply aA ((MZ _ _ e _).t _) LR;apply Ln (b:=𝔼 x,(|f n x|+|a|));·exact eL zP
  ·rw[Ea,eK];exact aA (F n) LR
 let⟨j,A⟩:=FC E (Mp w D) (λj n=>En λx _=>(W j n x).1) B;apply f1<|ET j;intro m l k L;apply f1<|A k;intro n q;apply Ln _<|(DI D).2 q.le;unfold E;rw[<-Ed];apply fv D<|λx=>bR.2 (zm (h n) (f n) e j k x<|l.t L).2.1;rintro x⟨_|i,_|u,I,J,H,K,y,z⟩<;>try omega
 let U:=Mr (h n) (f n) e y;let V:=posG (h n) (f n) e z;let V r s (L:r<=s):=(zm (h n) (f n) e r s x L).2;grind[V j i zX,V j u zX,V i k zX,V u k zX]
def Ig (F:N->R)(m k:N)(e:R):=∃i j:N,m< i/\i<=k/\m<j/\j<=k/\e< |F i-F j|
lemma LL(h)(F:∀n,BL f n<=M){e P}(E:0<e)(D:0<P):∀ᶠ m:N in aT,∀k≥m,Uq λn=>Fq (λx=>Ig (λj=>sH h f j n x) m k e)<=P:=by
 let T:=|M|/(P/2)+1;let p:0<T:=zR;let L:M/T<=P/2:=by rw[DI p];grind[Ma,mul_div_cancel₀ _ (Hp D).a9]
 let⟨s,_,S,H⟩:=(w3 (a:=-T) (b:=T)).finite_cover_balls (show 0<e/4 by bound);let⟨t,Q,ta⟩:=MQ (Hp D) (S.toFinset.card:R);simp only[Set.subset_def,Set.mem_Icc,qC,qr,de] at H;let R:=λc j k n x=>KB (λi=>sH h f i n x) j k (c+e/4)<|c+e/2;apply f1 (p:=λm=>∀c∈S.toFinset,∀k≥m,Uq λn=>Fq (R c m k n)<=t)<|(r3 _).2<|λc _=>KC h F zP Q;intro m q k v;apply f1<|(r3 _).2<|λc u=>q c u k v;intro n W;let A:=λx=>T<xi (h n) k (λy=>|f n y|) x;apply Ln _<|show Fq (λx=>A x\/∃c∈S.toFinset,R c m k n x)<=P from ?_
 ·apply rq;rintro x⟨i,j,I,J,K,L',d⟩;by_cases a:A x;·grind
  let B (i:N)(l:i<=k):|sH h f i n x|<=T:=(Hb ..).t<|(Xm _ l _ _).t<|LN a;have C (i j:N)(I:m< i)(J:i<=k)(K:m<j)(L:j<=k)(d:e<sH h f j n x-sH h f i n x):∃c∈S.toFinset,R c m k n x:=by let⟨c,U,A⟩:=H _<|f0.1<|B i J;exact⟨c,S.mem_toFinset.2 U,i,j,I,J,K,L,zP,zP⟩
  grind
 ·apply(fq ..).t;apply(aA ((ZQ _ _ p<|λx=>AN<|f n x).t<|(DO (F n) p.le).t L)<|(Qd _ _).t<|ss W).t;rw[sK,nm];grind
lemma Nz(h)(F:∀n,BL f n<=M):∃u:N->N,Lf u U aT/\Prf (sH h f) (λn=>sH h f (u n) n):=by
 let r:=λi:N=>(1/(i+1):R);choose m B using λi=>eventually_atTop.1<|LL h F (zG:0<r i) (zG:0<r i);let Q (k:N):Uq λn=>∀i≤k,m i<=k->Fq (λx=>Ig (λj=>sH h f j n x) (m i) k<|r i)<=r i:=by
  refine(eF<|fi k).2 λi _=>?_;by_cases L:m i<=k;·grind
  ·exact .fa zP
 let⟨u,T,v⟩:=sw _ Q;refine⟨u,T,?_⟩;intro e E δ D;let⟨i,X⟩:=f6<|f5 E D;let⟨A,C⟩:=lt_min_iff.1 X;use m i+1;intro k;apply f2 v<|T.ev<|ET<|xL k<|xL i<|m i+1;intro n q H;apply Ln _<|(q _ LR _ zX zX).t C.le;apply rq;rintro x⟨j,J,K,Y⟩;exact⟨j,u n,zX,zX,zX,LR,A.trans Y⟩
lemma OK(h)(F:∀n,BL f n<=M){u}(T:Lf u U aT):Inv h<|λn=>sH h f (u n) n:=by
 let t:Lf (λn=>2*M/u n) U<|Y5 (0:R):=(TA.cp T).ai _;apply SQ (DN _ _) _ t;intro n;let m:=u n;let h:=h n;let f:=f n;apply Ln (b:=𝔼 x,(|f<|(h^m) x|+|f x|)/m)
 ·apply eL;intro x _;let E:∑j∈k8 m,f (h^j<|h x)-∑j∈k8 m,f ((h^j) x)=f ((h^m) x)-f x:=let e:=(mY (λj=>f _) m).s.t<|m2 (λj=>f<|(h^j) x) m;by grind[pw,q6,c9,q5]
  change|shf h m f (h x)-shf h m f x|<=_;rw[k,k,<-Sd,E,av,Nat.abs_cast];exact DO (As ..) zB
 ·simp only[dm,<-m1,Ea,J (h^m)<|λx=>|f x|];apply Y7 _ zG;exact (aA (F n)<|F n).t zP
lemma Ly(π:Pm Ω)(f)(j):sH (EK π) f j=BQ (Pw (EK π)<|j-1) (sH π f j):=by funext n x;exact b (π n) j (f n) x
lemma NB(h)(F:∀n,BL f n<=M):∃u:N->N,Spd h f<|λn=>sH h f (u n) n:=by
 let⟨u,T,P⟩:=Nz h F;let I:=OK h F T;let g:=λn=>sH h f (u n) n;refine⟨u,I,P,?_⟩;intro e E p D;let r:=e/2;let d:=p/2;let R:=Hp E;let Q:=Hp D;let⟨l,L⟩:=P.u R Q;let⟨m,M,H⟩:=((LL (EK h) F R Q).a4<|ET l).ah;let a:=m+1;let b:=Pw (EK h) m;use a;intro k;apply f2 (L b (I.i.t m) a)<|M (xL a k) zX;intro n A B;let Y:=λx=>Ig (λj=>sH (EK h) f j n x) m (xL a k) r;let W:=λx=>∃j,l<=j/\j<=a/\r< |BQ b (sH h f j) n x-g n x|;apply Ln _ (show Fq (λx=>W x\/Y x)<=p from (fq ..).t<|(aA A B).t zD);apply rq;rintro x⟨j,J,K,U⟩;by_cases Z:W x;·grind
 refine .inr ⟨j,a,zX,zX,zX,zX,?_⟩;have V:|sH h f a n (b n x)-g n x|<=r:=LN<|λq=>Z ⟨a,zX,LR,q⟩;dsimp;rw[Ly h f a];change r< |_-sH h f a n (b n x)|;grind
lemma Dx(h)(F:∀n,BL f n<=M):∃w:Vs Ω,Spd h f w/\∀n,BL w n<=M:=let⟨u,T⟩:=NB h F;⟨_,T,λn=>(Bn h f (u n) n).t<|F n⟩
lemma BD.v(F:BD f M)(n):BL f n<=M:=mS ly λx _=>F n x
lemma Prf.c(P:Prf (sH π f) g){u}(q:Cn u f):Prf (λi=>sH π (u i) i) g:=by
 intro e E d D;let⟨m,A⟩:=P _ (Hp E) _<|Hp D;let⟨a,L⟩:=q _<|Mp (Hp D)<|Hp E;use xL m a;intro k;apply f2 (A k)<|L k;rintro n H⟨Z,h,B,w⟩;apply Ln _<|(fq _<|λx=>e/2<xi (π n) k Z x).t<|(aA H<|(ZQ _ _ (Hp E) h).t<|(DI<|Hp E).2 B).t zD;apply rq;rintro x⟨j,J,K,R⟩;refine or_iff_not_imp_right.2 λa=>⟨j,zP,K,?_⟩;have W:|sH π (u j) j n x-sH π f j n x|<=e/2:=by unfold sH;rw[<-Hu];exact (Hb ..).t ((Hi _ _ (w j zP K) x).t ((Xm _ K ..).t<|LN a))
 grind[Al (sH π (u j) j n x) (sH π f j n x)<|g n x]
lemma Prf.left(P:Prf (sH π f) g)(q:Na f h):Prf (sH π h) g:=P.c (u:=λ_=>h) λ_ E=>⟨0,λ_=>f1 (q.symm.eventually E) λ_ a=>⟨_,λ_=>AN _,a,λ_ _ _ _=>LR⟩⟩
lemma Spd.left(p:Spd π f g)(Q:Na f h):Spd π h g:=⟨p.c,p.F.left Q,p.r.left Q⟩
lemma nr(P:Prf (sH π f) g)(F:BD f M)(G:BD g M):Cn (sH π f) g:=by
  intro e E;let m:=F.l;let⟨t,W,q⟩:=MQ (Hp E)<|2*M;let⟨a,A⟩:=P _ (Hp E) t W;use a;intro k;apply f1<|A k;intro n B;let b:=λx=>∃j,a<=j/\j<=k/\e/2< |sH π f j n x-g n x|;use λx=>e/2+2*M*AI (b x),λx=>dd zG<|mn zR<|gN _,?_,?_;·rw[Ea,eK,<-mx];exact(aA LR<|Y6 B zR).t zP
  ·intro j J K x;by_cases V:b x;·rw[GE V,mo];exact (As ..).t<|(aA (F.a m π j n x)<|G n x).t zP
   ·rw[gO V,tB,b7];exact zP
lemma BD.p(F:BD f M)(h):∃g:Vs Ω,BD g M/\PJ h f g/\Spd h f g:=by let⟨u,A⟩:=NB h F.v;let T:BD (λn=>sH h f (u n) n) M:=λn=>F.a F.l h (u n) n;let H:=nr A.F F T;refine⟨_,T,?_,A⟩;intro e E;let⟨a,A⟩:=H _ E;exact f1 (ET a) λj J=>f1 (A j) λn⟨_,_,p,B⟩=>(eL λx _=>B j J LR x).t p
lemma tA{α}(S:FS α){f:α->N->R}{a:α->R}(h:∀i,Lf (f i) U<|Y5<|a i):Lf (λn=>𝔼 i∈S,f i n) U<|Y5<|𝔼 i∈S,a i:=by simp[eD];exact(tf S<|zP).div_const _
abbrev PJ.T{z}{K}(p:PJ π f g)(F:BD f M)(Z:BD z K)(i:Inv π z):=(by
 apply qu.2;intro ε E;let⟨t,T,k⟩:=MQ (Hp E) K;let⟨m,P,h⟩:=((p t T).a4<|Eg 0).ah;let c (j:N):Lf (λn=>𝔼 x,z n x*f n ((π n^j) x)-𝔼 x,z n x*f n x) U<|Y5 0:=by apply squeeze_zero_norm' _<|Na.s (r:=M)<|i.t j;refine .fa λn=>?_;rw[na,<-J (π n^j)<|λx=>z n x*f n x,aB];simp only[mc<|z n _];exact Ep _ _<|zQ
 let c:=tA (k8 m) c;simp[Ed,mU<|m0.2 h.a9] at c;apply f2 P<|(To.1 c.abs).2 (ε/2) (by rw[Az];exact Hp E);intro n q H;rw[de,Sz];apply oL<|Al _ (𝔼 x,z n x*sH π f m n x) _;rw[mV] at H;simp[<-mx] at H;rw[aB<|𝔼 x,z n x*g n x];exact (aA ((Ep _ _<|Z n).t<|Y6 q Z.l) H.le).tl zD:Lf (λn=>𝔼 x,z n x*g n x-𝔼 x,z n x*f n x) U<|Y5 0)
end Ay
def AH (F:Fm)(r:F3)z:=(![F.a z,F.b z,F.c z] r:E2)
structure Gh(F:Fm)(L a:R) where
 k:1<=L
 pos:0<a
 Uf:a<=1
 m:FS E2
 JG:m⊆F.Pn
 loc:E2->R2
 Jm:qE loc ↑F.CN
 W:∀z∈F.CN,|(loc z).1|<=1
 l:E2->R->R
 Sl:E2->R->R
 LH:∀{z},z∈F.CN->|(loc z).2|<=L
 sB:∀i∈m,∀x:R,|x|<=1->|Sl i x|<=L
 JR:∀i∈m,∀x y:R,|x|<=1->|y|<=1->|Sl i y-Sl i x|<=L*|y-x|
 f:∀i∈m,∀x y:R,|x|<=1->|y|<=1->|l i y-l i x-Sl i x*(y-x)|<=L*(y-x)^2
 tH:∀z∈F.CN,∀r:F3,AH F r z∈m/\l (AH F r z) (loc z).1=(loc z).2
 tN:∀z∈F.CN,∀w∈F.CN,∀r s:F3,r≠s->a<=|Sl (AH F r z) (loc z).1-Sl (AH F s w) (loc w).1|
 KV:∀i∈m,∀j∈m,i≠j->∀T:FS R,(∀x∈T,|x|<=1/\l i x=l j x)->#T<=2
def By (x:R):R:=if x<0 then 0 else if x=0 then 1/2 else 1
@[simp] lemma tz:By 0=1/2:=by simp[By]
lemma tb(x):0<=By x/\By x<=1:=by unfold By;bound
lemma tM:Monotone By:=by intro x y h;unfold By;split_ifs<;>grind
def cH (u v p q:R2):R:=(v.1-u.1)*(q.1-p.1)+(v.2-u.2)*(q.2-p.2)
def gp (p q:R2):R:=|q.1-p.1|+|q.2-p.2|
lemma Ga(p q):0<=gp p q:=by grind[gp]
lemma GA{p q}(h:p≠q):0<gp p q:=by grind[gp]
lemma XI(u v p q):cH u v p q<=gp u v*gp p q:=by unfold cH gp;let o:=LA<|(v.1-u.1)*(q.1-p.1);let t:=LA<|(v.2-u.2)*(q.2-p.2);rw[Am] at o t;linarith[mn (AN<|v.1-u.1)<|AN<|q.2-p.2,mn (AN<|v.2-u.2)<|AN<|q.1-p.1]
def B (L:R):R:=5*(L+1)^2
def sep (L a:R):R:=a/(4*(L+2))
namespace Gh
variable{F:Fm}{L a:O}(P:Gh F L a)
def n:R:=#P.m
lemma g:0<=P.n:=cn _
include P in
lemma V:0<L:=Lo zL P.k
include P in
lemma e:0<sep L a:=by let:=P.pos;let:=P.V;unfold sep;bound
def w i (p:R2):=p.2-P.l i p.1
def A i p:=By<|P.w i p
def r p:=(B L*P.n*p.1-∑i∈P.m,P.A i p*P.Sl i p.1,P.n*p.2+∑i∈P.m,P.A i p)
def D i (p q:R2):=if P.l i p.1=p.2 then|q.2-p.2-P.Sl i p.1*(q.1-p.1)|/2 else 0
lemma Yl(i)(p q):0<=P.D i p q:=by grind[D]
def Ko i p q:=((P.A i q-P.A i p)*(q.2-p.2)-(P.A i q*P.Sl i q.1-P.A i p*P.Sl i p.1)*(q.1-p.1):R)
lemma QM(i)(p):|P.A i p|<=1:=by grind[A,bF,tb<|P.w i p,tb]
section
variable(p q:R2)(T:|p.1|<=1)(t:|q.1|<=1)
include p q T t
lemma Yu:(B L-3*L)*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2+∑i∈P.m,P.D i p q<=cH (P.r p) (P.r q) p q:=by
 rw[λp q=>(by simp[cH,r,Ko,<-Su];ring:cH (P.r p) (P.r q) p q=B L*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2+∑i∈P.m,P.Ko i p q)];let S:=ss (s:=P.m) (λi h=>(show P.D i p q-3*L*(q.1-p.1)^2<=P.Ko i p q from by
  let Y:=P.f i h _ _ T t;have X:=P.f i h _ _ t T;rw[f0] at X Y;unfold Ko D A w;split
  ·rename_i e;rw[<-e,sZ,tz,f7,DI zA,f0,By];split_ifs<;>constructor<;>linarith
  ·unfold By;split_ifs<;>linarith));rw[SD,sK] at S;unfold n;grind
lemma Yw:P.n*((q.1-p.1)^2+(q.2-p.2)^2)<=cH (P.r p) (P.r q) p q:=by apply Ln _<|P.Yu p q T t;grind[mn (mn (show 0<=B L-3*L-1 by unfold B;nlinarith) P.g)<|Sn<|q.1-p.1,m3 (s:=P.m) λi _=>P.Yl i p q]
lemma Nv:P.n*gp p q<=2*gp (P.r p) (P.r q):=by
 by_cases e:p=q
 ·simp_all[gp]
 apply lu _<|GA e;linarith[(P.Yw p q T t).t (XI ..),Y6 (show gp p q*gp p q<=2*((q.1-p.1)^2+(q.2-p.2)^2) by unfold gp;nlinarith[sQ<|q.1-p.1,sQ<|q.2-p.2,Sn<||q.1-p.1|-|q.2-p.2|]) P.g]
end
abbrev NN{z}Z:=(by unfold n;exact xF<|card_pos.2<|show P.m.Nonempty from⟨_,(P.tH z Z 0).1⟩:1<=P.n)
include P in
lemma Lr{s t x y b}(S:a<=|s-t|)(hs:|s|<=L) (B:|y-s*x|<=b)(hc:|y-t*x|<=b):sep L a*(|x|+|y|)<=b/2:=by
 let d:a*|x|<=2*b:=by apply(Y7 S<|zG).t;rw[<-Am,show (s-t)*x=y-t*x-(y-s*x) by ring];grind
 let Y:|y|<=b+L*|x|:=by let h:=Al y (s*x) 0;rw[Sz,Sz,Am] at h;exact h.t<|zG
 let hby:=Y6 Y P.pos.le;let hdx:=Y6 d P.V.le;let hba:=ML ((AN _).t B) P.Uf;unfold sep;rw[vq,DI zP];grind
section
variable{z:E2}(T:z∈F.CN)(q:R2)(t:|q.1|<=1)
include z T q t
lemma kS:sep L a*gp (P.loc z) q+(B L-3*L)*P.n*(q.1-(P.loc z).1)^2<=cH (P.r<|P.loc z) (P.r q) (P.loc z) q:=by
 apply Ln _<|P.Yu _ q (P.W z T) t;let p:=P.loc z;let h r:|q.2-p.2-P.Sl (AH F r z) p.1*(q.1-p.1)|<=2*∑i∈P.m,P.D i p q:=by let⟨H,h⟩:=P.tH z T r;let m:=oS (s:=P.m) (λi _=>P.Yl i p q) H;rw[D,ip h] at m;linarith
 let u:=P.Lr (by grind[tN]) (by grind[sB,tH,W]) (h 0)<|h 1;unfold gp;linarith[mn P.g<|Sn<|q.2-(P.loc z).2]
end
lemma sD{z w}(Z:z∈F.CN)(W:w∈F.CN)(n:z≠w):sep L a<=gp (P.r<|P.loc z) (P.r<|P.loc w):=by apply lu _<|GA<|λe=>n<|P.Jm Z W e;exact(lH<|mn (mn (by unfold B;nlinarith) P.g) zG).t ((P.kS Z _<|P.W w W).t (XI ..))
lemma T{p}(h:|p.2|<=L):|(P.r p).2|<=(L+1)*P.n:=by apply(Aa ..).t;rw[Am,bF P.g];apply(aA (Y6 h P.g) ((AA ..).t<|ss λi _=>P.QM i p)).t;simp[n];grind
lemma RX{p}(h:|p.1|<=1):|(P.r p).1|<=(B L+L)*P.n:=by let d:=mn (show 0<=B L by unfold B;bound) P.g;apply(As ..).t;rw[Am,bF d];apply(aA (mO d h) ((AA ..).t<|ss λi H=>show|P.A i p*P.Sl i p.1|<=L from by rw[Am];exact(ML zG<|P.QM i p).t<|P.sB i H _ h)).t;simp[n];grind
end Gh
lemma Tg{a b}(h:By a≠By b):a<=0/\0<=b\/b<=0/\0<=a:=by grind[By]
namespace Gh
variable{F:Fm}{L a:O}(P:Gh F L a)
def sit i (x:R):=(x,P.l i x)
def p i x:=P.r<|P.sit i x
lemma Gr(i)(h:i∈P.m){x y}(X:|x|<=1)(Y:|y|<=1):|P.l i y-P.l i x|<=3*L*|y-x|:=by let H:=Al (P.l i y-P.l i x) (P.Sl i x*(y-x)) 0;rw[Sz,Sz] at H;linarith[P.f i h _ _ X Y,H,show|P.Sl i x*(y-x)|<=L*|y-x|by simp_all[Am,Y7,sB],Y6 (show(y-x)^2<=2*|y-x|by grind[sQ,sq,Y7]) P.V.le]
abbrev Yn i h:=show f8 (P.l i) _ by let hl:=P.V;suffices LipschitzOnWith ⟨3*L,zP⟩ _ _ from this.continuousOn;exact LipschitzOnWith.of_dist_le_mul<|λx X y Y=>P.Gr i h (f0.2 Y)<|f0.2 X
def Yj i j:=({x:R| |x|<=1/\P.l i x=P.l j x}:cz R)
abbrev cS{i j}h J n:=(by by_contra f;let⟨T,t,he⟩:=(Set.not_finite.1 f).exists_subset_card_eq 3;let hb:=P.KV i h j J n T<|λ_ x=>t x;omega:(P.Yj i j).Finite)
def u i j:=(if h:i∈P.m/\j∈P.m/\i≠j then(P.cS h.1 ze h.2.2).toFinset else∅:FS R)
def c i j x:=(∑r∈P.u i j,2*By (x-r):R)
lemma Yr(i j)(x):0<=P.c i j x/\P.c i j x<=4:=by
 constructor;·exact m3<|by grind[tb]
 ·calc _<=∑_r∈P.u i j,(2:R):=ss λr _=>mO zB (tb _).2
   _=(#(P.u i j):R)*2:=zB
   _<=_:=by
    let h:(#(P.u i j):R)<=2:=by exact_mod_cast(by
     unfold u;split;next h=>apply P.KV i h.1 j ze zP;aesop
     next=>simp)
    linarith
section
variable{i j:E2}(J:i∈P.m)(K:j∈P.m){x y:O}(k:|x|<=1)(l:|y|<=1)(B:x<=y)
include i j J K x y k l B
lemma Yg:|P.A j (P.sit i y)-P.A j (P.sit i x)|<=P.c i j y-P.c i j x:=by
 let s (r:R):0<=2*By (y-r)-2*By (x-r):=by let:=tM (show x-r<=y-r by linarith);linarith
 rw[c,c,<-SD];by_cases e:P.A j (P.sit i x)=P.A j (P.sit i y);·grind[sZ,Az,sum_nonneg]
 let⟨r,H,p,q⟩:∃r∈P.u i j,x<=r/\r<=y:=by let S:=Set.Icc_subset_Icc (f0.1 k).1 (f0.1 l).2;let T:=((P.Yn i J).sub<|P.Yn j K).mono S;let⟨r,H,p⟩:=(show 0∈(P.l i-P.l j) '' qJ x y by
   rcases Tg e with h|h;·exact f9 B T h
   ·exact intermediate_value_Icc' B T h);refine⟨r,?_,H⟩;rw[u,Df ⟨J,K,by grind[A,w,sit]⟩,Set.Finite.mem_toFinset];exact⟨f0.2<|S H,ek.1 p⟩
 apply Ln _<|oS (f:=λt=>2*By (y-t)-2*By (x-t)) (λt _=>s t) H;have hlt:x<y:=zP;apply Ln _ (show 1<=2*By (y-r)-2*By (x-r) by unfold By;split_ifs<;>linarith+splitNe);unfold A;grind[tb]
lemma kN:|P.A j (P.sit i y)*P.Sl j y-P.A j (P.sit i x)*P.Sl j x|<=L*(P.c i j y-P.c i j x)+L*(y-x):=by
 apply(Al _ ..).t;rw[<-sm,<-mb,Am,Am,mc];apply aA
 ·exact Ml (P.sB _ K _ l) (P.Yg J K k l B) zG P.V.le
 ·let s:=P.JR j K _ _ k l;rw[bF<|bR.2 B] at s;exact(ML (AN _) (P.QM ..)).t s
end
def j i x:=(∑j∈P.m,P.c i j x:R)
lemma Yi(i)(x):0<=P.j i x/\P.j i x<=4*P.n:=⟨m3<|λj _=>(P.Yr i j x).1,(ss<|λj _=>(P.Yr i j x).2).t<|by simp[n,mc]⟩
def z i x:=((B L+4*L)*P.n*x+(L+1)*P.j i x:R)
lemma tV{i}(h:i∈P.m){x y}(H:|x|<=1)(Y:|y|<=1)(X:x<=y):gp (P.p i x) (P.p i y)<=P.z i y-P.z i x:=by dsimp only[gp,p,r,sit];rw[sub_sub_sub_comm,gj,<-mb,<-mb,<-SD,<-SD];apply(aA (As ..) (Aa ..)).t;rw[bF<|mn (mn (by unfold B;bound) P.g) zP,Am,bF P.g];let g:=P.Gr i h H Y;rw[bF<|bR.2 X] at g;apply(aA (gd ((AA ..).t<|ss λ_ J=>P.kN h J H Y X) _) (aA (Y6 g P.g) ((AA ..).t<|ss λ_ J=>P.Yg h J H Y X))).t;rw[Sa,<-MS,SD,sK,nm];unfold z j n;ring_nf;exact LR
end Gh
abbrev Idx:=ZZ×ZZ
def Y9 (p:Idx)(k:N):=Icc (p.1-k) (p.1+k)×ˢ Icc (p.2-k) (p.2+k)
lemma Mx{p q}{k}:q∈Y9 p k↔(p.1-↑k<=q.1/\q.1<=p.1+↑k)/\p.2-↑k<=q.2/\q.2<=p.2+↑k:=by simp[Y9]
lemma Bc{p q}{k}:p∈Y9 q k↔q∈Y9 p k:=by grind[Mx]
lemma mA{p q r}{j k}(h:p∈Y9 q j)(H:q∈Y9 r k):p∈Y9 r (j+k):=by grind[Mx]
lemma bx{p}{j k}(h:j<=k):Y9 p j⊆Y9 p k:=by grind[Mx]
lemma rx(p)(k):#(Y9 p k)=(2*k+1)^2:=by rw[Y9,Pr,vJ,vJ,sq];grind
lemma Gc(p q):gp p q=gp q p:=by simp[gp,aB]
lemma Gg(p q r):gp p r<=gp p q+gp q r:=by grind[gp]
lemma GF(p q):|q.1-p.1|<=gp p q:=lH<|AN _
lemma Gs(p q):|q.2-p.2|<=gp p q:=La<|AN _
def la (h:R)(p:Idx):R2:=(h*p.1,h*p.2)
def Ik (h:R)(p:R2):Idx:=(⌊p.1/h⌋,⌊p.2/h⌋)
lemma Fc{h}(H:0<h){x y:R}(e:⌊x/h⌋=⌊y/h⌋):|y-x|<h:=by let t:|y/h-x/h|<1:=(by grind[Int.floor_le<|x/h,Int.lt_floor_add_one<|x/h,abs_lt,Int.floor_le<|y/h,Int.lt_floor_add_one<|y/h]);rwa[<-Sd,av,af H,Di H,om] at t
lemma cG{h}(H:0<h){p q}(e:Ik h p=Ik h q):gp p q<2*h:=by unfold gp;grind[Fc H (wF e).1,Fc H (wF e).2]
abbrev eE{h}H p:=(cG H<|by simp[la,Ik,uD _ H.a9]:gp (la h<|Ik h p) p<2*h)
abbrev MG{h}u{p q}{r}(hn:gp (la h p) (la h q)<=r):=by
 let a (i j:ZZ)(J:|h*j-h*i|<=r):i-(⌈r/h⌉₊:ZZ)<=j/\j<=i+(⌈r/h⌉₊:ZZ):=by rw[<-mb,Am,af u] at J;let⟨h₁,h₂⟩:=f0.1<|((le_div_iff₀' u).2 J).t<|Li _;use xF<|show(i:R)-↑⌈r/h⌉₊<=↑j by linarith,xF<|show(j:R)<=↑i+↑⌈r/h⌉₊by linarith
 exact Mx.2 ⟨a _ _ ((GF ..).t hn),a _ _ ((Gs ..).t hn)⟩
namespace Gh
variable{F:Fm}{L a:O}(P:Gh F L a)
def S z:=(Ik (sep L a/2)<|P.r<|P.loc z:Idx)
lemma tj:qE P.S ↑F.CN:=λx X y Y e=>by by_contra n;grind[cG (Hp P.e) e,P.sD X Y n]
def t (L a:R):N:=⌈(B L+2*L+1)/(sep L a/2)⌉₊+2
lemma q{z}(Z:z∈F.CN):P.S z∈Y9 (0,0) (t L a*#P.m):=by let h:=sep L a/2;let H:0<h:=Hp P.e;let u:=P.r<|P.loc z;let e:=eE H u;rw[Gc] at e;apply bx _<|MG H (show gp (la h (0,0)) (la h<|P.S z)<=(B L+2*L+1)*P.n+2*h by rw[show la h (0,0)=(0,0) by simp[la]];exact(Gg _ u _).t<|aA (by simp[gp];grind[P.RX<|P.W z Z,P.T (p:=P.loc z)<|P.LH Z]) e.le);apply Nat.ceil_le.2;rw[DI H];let h2:=Y7 ((DI H).1<|Li<|(B L+2*L+1)/h) P.g;let h3:=Y7 (P.NN Z) H.le;unfold t;push_cast;change _<=(↑⌈(B L+2*L+1)/h⌉₊+2)*P.n*h;grind
end Gh
abbrev H (F:Fm):=↥F.CN×F3
def lb{F}(f:H F):=(AH F f.2 f.1:E2)
namespace Gh
variable{F:Fm}{L a:O}(P:Gh F L a)
def AX (f:H F):R:=(P.loc f.1).1
def M (f:H F):R2:=P.r<|P.loc f.1
lemma h(f:H F):lb f∈P.m:=(P.tH _ f.1.2 f.2).1
lemma FH(f):P.l (lb f) (P.AX f)=(P.loc f.1).2:=(P.tH _ zP _).2
lemma x(f):|P.AX f|<=1:=P.W _ zP
lemma Yk(f):P.p (lb f) (P.AX f)=P.M f:=by change P.r (P.sit (AH F f.2 f.1) (P.loc f.1).1)=_;rw[(λz Z=>λr=>(pV rfl (P.tH z Z r).2:P.sit ..=P.loc z)) ↑f.1 zP];rfl
lemma FE{f g}(e:lb f=lb g)(x:P.AX f=P.AX g):f=g:=by let t:=P.FH f;apply pV<|qy<|P.Jm zP zP<|pV x (by grind[FH]);by_contra n;let h:=P.tN _ f.1.2 _ g.1.2 f.2 g.2 n;change a<=|P.Sl (lb f) (P.AX f)-P.Sl (lb g) (P.AX g)|at h;rw[e,x,sZ,Az] at h;exact P.pos.neG h
abbrev b (F:Fm)(i:E2):={f:H F//lb f=i}
abbrev y (F:Fm)(i:E2):=qh<|b F i
abbrev Q i:LinearOrder<|b F i:=LinearOrder.lift' (λf=>P.AX f.1) λs t e=>qy<|P.FE zP e
abbrev ow i:b F i≃c6 (y F i):=by letI:=P.Q i;exact (qk _ rfl).symm.toEquiv
abbrev K (F:Fm):=Σi:E2,c6<|y F i
def J:H F≃K F:=(Equiv.sigmaFiberEquiv lb).symm.trans<|vu P.ow
def Hs (F:Fm):vs<|K F:=vu<|λi:E2=>finRotate<|y F i
def s:vs<|H F:=P.J.trans<|(Hs F).trans P.J.symm
lemma Yq(f):P.J (P.s f)=Hs F (P.J f):=P.J.apply_symm_apply _
lemma ua(f):lb (P.s f)=lb f:=cA Sigma.fst<|P.Yq f
def d f:=((P.J f).2.1:N)
lemma Oi{f g}(e:lb f=lb g):P.d f<P.d g↔P.AX f<P.AX g:=by
 have w (i) (X:lb f=i):P.d f=(P.ow i ⟨f,X⟩).val:=by subst i;rfl
 rw[w _ e];letI:=P.Q<|lb g;change P.ow _ ⟨f,e⟩<P.ow _ ⟨g,rfl⟩↔(⟨f,e⟩:b F<|lb g)<⟨g,rfl⟩;exact (qk (b F<|lb g) rfl).symm.lt_iff_lt
lemma OI{f g}(e:lb f=lb g)(hx:P.d f=P.d g):f=g:=by grind[P.FE e,lA (gk.1<|((P.Oi e.s).not).1 zX)<|gk.1<|((P.Oi e).not).1 zX]
def G:FS<|H F:=lz.filter λf=>P.d f+1=y F (lb f)
lemma MC{f}:f∈P.G↔P.d f+1=y F (lb f):=by simp[G]
abbrev ZB:=cO lb (λf _=>P.h f)<|λf F g G e=>let h:=P.MC.1 F;let h₂:=P.MC.1 G;by rw[e] at h;grind[OI]
private lemma xx{n:N}(i:c6 n)(h:i.1+1≠n):(finRotate n i).1=i.1+1:=by cases n with |zero=>omega |succ n=>rw[finRotate_apply,Fin.val_add_one,In<|λH=>by apply h;rw[H];rfl]
lemma NO{f}(h:f∉P.G):P.d (P.s f)=P.d f+1:=by rw[P.MC] at h;unfold d;rw[P.Yq];exact xx _ h
abbrev NX{f}h:=show _<_ by rw[<-P.Oi (P.ua f).s,P.NO h];omega
def i f:=(P.z (lb f)<|P.AX f:R)
lemma o(f):|P.i f|<=(B L+8*L+4)*P.n:=by
 let hl:=P.V;let h0:0<=B L:=by unfold B;positivity
 let hn:=P.g;apply(Aa ..).t;rw[Am,bF zG,bF<|mn zR (P.Yi (lb f)<|P.AX f).1];grind[mO (show 0<=(B L+4*L)*P.n by positivity)<|P.x f,Y6 (P.Yi (lb f)<|P.AX f).2<|show 0<=L+1 by grind]
abbrev fG{f g}(e:lb f=lb g)x:=(by rw[<-P.Yk f,<-P.Yk g,i,i,e];exact P.tV (P.h g) (P.x _) (P.x _) x:gp (P.M f) (P.M g)<=P.i g-P.i f)
lemma Fa{f g}(e:lb f=lb g):gp (P.M f) (P.M g)<=2*(B L+8*L+4)*P.n:=by
 rcases Lt _<|P.AX g with h|h;·linarith[(P.fG e h).t<|LA _,As (P.i g)<|P.i f,P.o g,P.o f]
 ·grind[Gc,(P.fG e.s h).t<|LA _,P.o f,P.o g]
def NK f:=(gp (P.M f)<|P.M<|P.s f:R)
lemma ko:∑f:H F,P.NK f<=4*(B L+8*L+4)*P.n^2:=by
 apply(ss<|λf _=>(by unfold NK;split;linarith[P.Fa (P.ua f).s,(abs_le.1<|P.o f).2,(abs_le.1<|P.o<|P.s f).1];next h=>rw[b7];exact P.fG (P.ua f).s (P.NX h).le:P.NK f<=P.i (P.s f)-P.i f+if f∈P.G then 4*(B L+8*L+4)*P.n else 0)).t;rw[Sa,SD,Equiv.sum_comp P.s P.i,sZ,za];simp;let hl:=P.V;let hd:0<=B L:=by unfold B;bound
 let hn:=P.g;let c:#P.G<=P.n:=CL.2 P.ZB;exact(Y7 c zR).t zP
variable{f g:H F}(T:lb f=lb g)
include f g T
lemma kB(x:P.AX f<P.AX g):sep L a<=(P.M g).1-(P.M f).1+P.Sl (lb f) (P.AX f)*((P.M g).2-(P.M f).2):=by
 let m:=P.kS f.1.2 _<|P.W _ g.1.2;let q:|(P.M g).2-(P.M f).2|<=2*((L+1)*P.n):=(As ..).t (by unfold M;grind[P.T<|P.LH f.1.2,P.T<|P.LH g.1.2]);let t:=by let H:=P.FH g;rw[<-T] at H;let b:=P.f _ (P.h f) _ _ (P.x f)<|P.x g;rwa[P.FH f,H] at b
 let h:=Ml q t (AN _) zP;rw[<-Am] at h;let e:=mn (mn (show 0<=B L-3*L-2*(L+1)*L by unfold B;nlinarith) P.g)<|Sn<|P.AX g-P.AX f;apply lu _<|sub_pos.2 x;unfold cH at m;unfold M AX at h e⊢;linarith[m,(f0.1 h).2,Y6 ((LA _).t<|GF (P.loc f.1)<|P.loc g.1) P.e.le,e]
end Gh
namespace Ay
open Y3
variable{Ω:N->Type*}[∀n,FT<|Ω n]{π:Pm Ω}
def increment (π:Pm Ω)(u:Vs Ω):=λn x=>u n (π n x)-u n x
def fW (π:Pm Ω)(u:Vs Ω)(j:N):=λn x=>(u n ((π n^j) x)-u n x)/j
def Bk (π:Pm Ω)(u:Vs Ω)(j:N):=λn x=>(u n x-u n (((π n)⁻¹^j) x))/j
lemma Spd.p{u w}(h:Spd π (increment π u) w):Prf (fW π u) w:=by rw[<-(λh u=>(by funext j n x;rw[sH,k];apply cA (./(j:R));simpa[ps,c9,q5,increment] using(Finset.sum_range_sub (λi=>u n<|(h n^i) x) j):sH h (increment h u)=fW h u))];exact h.F
lemma Spd.m{u w}(h:Spd π (increment π u) w):Prf (Bk π u) w:=by rw[<-(λH u=>(by funext j n x;rw[BQ,sH,k];exact cA (./(j:R)) (Eq.trans (um rfl (λi _=>by unfold increment EK;rw[ps,q6,<-q6 _<|(H n)⁻¹,<-pw,ps,q6,<-q6 (H n) _,Ic,q5]))<|Finset.sum_range_sub' (λi=>u n<|((H n)⁻¹^i) x) j):(λj=>BQ (EK H)<|sH (EK H) (increment H u) j)=Bk H u))];exact h.W
end Ay
open Ay
section
variable{F:Fm}
section
variable{L a K:O}
lemma Gh.P(P:Gh F L a):#F.CN<=(2*(Gh.t L a*#P.m)+1)^2:=by rw[<-rx _];exact cO P.S (λ_ x=>P.q x) P.tj
structure PH(L a K:R) where
 f:N->Fm
 p:∀n,Gh (f n) L a
 ZC:∀n,K*(p n).n^2<=#(f n).CN e:∀n,(f n).CN.Nonempty
 z:0<K
 S:Lf λn=>#(p n).m aT aT
namespace PH
variable(S:PH L a K)
abbrev g n:=H<|S.f n
abbrev t n:=↥(S.f n).CN
instance i(n:N):dk<|S.t n:=(S.e n).to_subtype
instance ZF(n:N):dk<|S.g n:=⟨(sj<|S.t n,0)⟩
def shf:Pm S.g:=λn=>(S.p n).s
def first:Vs S.g:=λn f=>((S.p n).M f).1
def scn:Vs S.g:=λn f=>((S.p n).M f).2
def Sl:Vs S.g:=λn f=>(S.p n).Sl (lb f)<|(S.p n).AX f
def lnh:Vs S.g:=λn f=>(S.p n).NK f
def b L K:=4*(B L+8*L+4)/K
lemma Zn(n):1<=(S.p n).n:=by let⟨x,X⟩:=S.e n;exact(S.p n).NN X
lemma n(n):0<(S.p n).n:=gr.te<|S.Zn n
lemma s:Lf (λn=>(S.p n).n) U aT:=(TA.cp S.S).a1 UL
abbrev D n:=show K*_^2<=qh (S.g n) by apply(S.ZC n).t;rw[λF=>(zB:qh (H F)=#F.CN*3)];grind
lemma y(n):(0:R)<qh (S.g n):=zR
lemma P(n):men S.lnh n<=b L K:=by
 let hL:=(S.p n).V;let hd:0<=B L:=by unfold B;bound
 rw[men,eD,lI,b,DD (S.y n) S.z];apply (Y7 (S.p n).ko S.z.le).t<|Ln zP<|Y6 (S.D n) zP
lemma w(n):BL (increment S.shf S.first) n<=b L K:=by apply Ln _<|S.P n;exact eL λf _=>GF ..
lemma sB:BD S.Sl L:=λn f=>(S.p n).sB _ ((S.p n).h f) _<|(S.p n).x f
end PH
variable{A C:Type*}
def My (o:R2)(s:R)(x:R2):R2:=((x.1-o.1)/s,(x.2-o.2)/s)
structure Bp(S:PH L a K)(rA:A->F3->C) (X:A->R2)(m:C->R) where
 b:N->R
 j:∀n,0<b n
 V:Lf b U<|Y5 0
 org:N->R2
 z:A->N->E2
 i:C->N->E2
 sit:∀s,Uq λn=>z s n∈(S.f n).CN
 JT:∀s t,s≠t->Uq λn=>z s n≠z t n
 JS:∀l k,l≠k->Uq λn=>i l n≠i k n
 tH:∀s r,Uq λn=>AH (S.f n) r (z s n)=i (rA s r) n
 loc:∀s,Lf (λn=>My (org n) (b n)<|(S.p n).loc<|z s n) U<|Y5<|X s
 Sl:∀s r,Lf (λn=>(S.p n).Sl (i (rA s r) n) ((S.p n).loc<|z s n).1) U<|Y5<|m<|rA s r
namespace Bp
variable{S:PH L a K}{k:A->F3->C}{X:A->R2}{m:C->O}
section
variable(B:Bp S k X m)
include B
lemma d(s):Lf (λn=>(((S.p n).loc<|B.z s n).1-(B.org n).1)/B.b n) U<|Y5 (X s).1:=(B.loc s).ay
lemma J(s):Lf (λn=>(((S.p n).loc<|B.z s n).2-(B.org n).2)/B.b n) U<|Y5 (X s).2:=(B.loc s).aO
lemma t(s t){r q}(H:r≠q):a<=|m (k s r)-m (k t q)|:=Ge ((B.Sl s r).bo<|B.Sl t q).abs<|f4 (B.sit s) (B.sit t) (B.tH s r) (B.tH t q) λn p P h T=>by grind[(S.p n).tN _ p _ ..]
lemma W{s t}{r q}(h:k s r=k t q):(X t).2-(X s).2=m (k s r)*((X t).1-(X s).1):=by have x:=(B.d t).bo<|B.d s;have y:=(B.J t).bo<|B.J s;simp only[<-Sd,Sb] at x y;let b:=(B.V.cm L).mul<|x.pow 2;rw[tB,tC] at b;apply ek.1;apply gv.1;apply lA _<|AN _;apply lO (y.bo<|(B.Sl s r).mul x).abs b;filter_upwards[B.sit s,B.sit t,B.tH s r,B.tH t q] with n v V P Q;have⟨l,H⟩:=(S.p n).tH _ v r;have J:=((S.p n).tH _ V q).2;rw[P,h] at l H;rw[Q] at J;have e:=(S.p n).f _ l _ _ ((S.p n).W _ v)<|(S.p n).W _ V;rw[J,H] at e;let w:=B.j n;rw[h,<-mD,<-Sd,av,af w];exact(DO e w.le).t<|lq<|by field_simp
end
def r (B:Bp S k X m){Site' Label':Type*}(u:Site'↪A)(v:Label'↪C)(atRole':Site'->F3->Label')(huv:∀s r,k (u s) r=v (atRole' s r)):Bp S atRole' (X∘u)<|m∘v where
 b:=B.b;j:=B.j;V:=B.V;org:=B.org;z:=B.z∘u;i:=B.i∘v;sit s:=B.sit<|u s;JT _ _ h:=B.JT _ _<|zP;JS _ _ h:=B.JS _ _<|zP;tH s r:=by simpa[huv] using B.tH (u s) r
 loc s:=B.loc<|u s;Sl s r:=by grind[B.Sl (u s) r]
end Bp
def DT (u:F3->R):(F3->R)→ₗ[R] R where
 toFun w:=(u 1-u 2)*w 0+(u 2-u 0)*w 1+(u 0-u 1)*w 2;map_add' _ _:=by simp;ring
 map_smul' _ _:=by simp;ring
lemma dT(u w):DT u w=(u 1-u 2)*w 0+(u 2-u 0)*w 1+(u 0-u 1)*w 2:=rfl
end
namespace Z3
variable{L S b:R}
def trn (L S b:O):=S*b/(4*L)
variable(J:0<L)(K:0<S)(k:0<=b)
include J K k
lemma m{u v w x y z}(hu:S<=|u|)(h:|v|<=2*L)(hw:|w|<=2*L)(hx:b<=|x|)(j:u*x+v*y+w*z=0):trn L S b<=|y|\/trn L S b<=|z|:=by
 by_contra! hh;let T (l f:O)(M:|l|<=2*L)(c:|f|<trn L S b):|l*f|<S*b/2:=by rw[Am];apply oL<|Y7 M<|AN _;apply lt_of_lt_of_eq<|mul_lt_mul_of_pos_left c zR;unfold trn;field_simp;ring
 let t:S*b<=|u*x|:=by rw[Am];bound
 rw[show u*x=-(v*y+w*z) by linarith[j],gy] at t;grind[t.t (Aa ..),T v y h zG,T w z hw zG]
lemma bz{u w}(U:∀j,|u j|<=L)(g:∀i j,i≠j->S<=|u i-u j|)(e:DT u w=0)(r)(H:b<=|w r|):∃j,r≠j/\trn L S b<=|w j|:=by
 let d(i j:F3):|u i-u j|<=2*L:=zP;rw[dT] at e;let s:=r+1;let t:=r+2;have⟨a,B,c⟩:s≠t/\r≠s/\r≠t:=by fin_cases r<;>decide
 rcases m J K k (g s t a) (d t r) (d r s) (y:=w s) (z:=w t) H<|by fin_cases r<;>linarith![e] with h|h;·exact⟨s,B,h⟩
 ·exact⟨t,c,h⟩
end Z3
section
variable{T t:Type*}
lemma Rz(u)(a b):DT u (λr=>a+b*u r)=0:=by rw[dT];ring
lemma dJ{u w}(h:DT u w=0)(hu:u 0≠u 1):w 2=w 0+(u 2-u 0)/(u 1-u 0)*(w 1-w 0):=by grind[dT]
variable(S:T->F3->t)(X:T->R2)(m h:t->O)
def KU (S:T->F3->t)m (w:T->F3->R):=∀e,DT (m∘S e) (w e)=0
def dw (S:T->F3->t)(m:t->R):c7 R<|t->R where
 carrier:={f|∀e,DT (m∘S e) (f∘S e)=0};zero_mem':=λ_=>eW _;add_mem':=fun{_ _}hf hg e=>(eZ ..).t ((congrArg₂ (.+.) (hf e)<|hg e).t<|za _)
 smul_mem':=λr _ hf e=>(Mm _ r _).t<|(cA _<|hf e).t<|eN _
lemma rI{a:T->F3->t}{u f}:f∈dw a u↔∀e,DT (u∘a e) (f∘a e)=0:=Iff.rfl
lemma el:m∈dw S m:=λe=>by rw[dT];ring
def Inc (S:T->F3->t)(X:T->R2)(m h:t->R):=∀e r,(X e).2=m (S e r)*(X e).1+h (S e r)
lemma Wf(i:Inc S X m h):h∈dw S m:=λe=>by rw[show h∘S e=λr=>(X e).2+-(X e).1*(m∘S e) r by funext r;grind[i e r],Rz]
def OT S (X:T->R2)(m f g:t->R):=KU S m λe r=>f (S e r)+g (S e r)*(X e).1
def QS S (X:T->R2)(m f g φ:t->R):=KU S m λe r=>f (S e r)+g (S e r)*(X e).1+φ (S e r)*(X e).1^2
def Go S (X:T->R2)(m h:t->R):=∀f g,OT S X m f g->∃u∈dw S m,∃v∈dw S m,∃w∈dw S m,f=u+h*w/\g=v+m*w
inductive es (S:T->F3->t)(m h φ:t->R):Prop | finite (a b c d:R)(ha:a≠0) (j:∀i,(d*φ i+3/2*((a+b*m i)*(c*m i^2))+(a+b*m i)^3)^2=((a+b*m i)^2+c*m i^2)^3) (hc:0<c∨c=0/\d≠0/\∃e,(∃r,φ (S e r)≠0)/\∃s,φ (S e s)=0/\a+b*m (S e s)≠0) |UP (α β:R)(hn:α≠0\/β≠0\/φ≠0) (j:∀i,m i≠1->(1-m i)*φ i=α*m i^4+β*(1-m i)^2*h i^2)
end
variable{Si Lb:Type*}{L a δ:O}{S:PH L a δ}{J:Si->F3->Lb}{X:Si->R2}{m:Lb->O}
lemma ej{A B}(T:FS A)(f:A->N->B)(h:∀i j,i≠j->Uq λn=>f i n≠f j n):Uq λn=>qE (λi=>f i n) (↑T:cz A):=by
 let hh:Uq λn=>∀i∈T,∀j∈T,f i n=f j n->i=j:=by
  refine(eF zB).2 λi _=>(eF zB).2 λj _=>?_;by_cases e:i=j;·exact ze
  aesop
 tauto
variable(B:Bp S J X m)
include B
lemma Bp.s (s t){r q}(h:r≠q):m (J s r)≠m (J t q):=xS<|(S.p 0).pos.te<|B.t s t h
lemma Bp.l(e):Ij<|m∘J e:=λ_ _ E=>sn λn=>B.s e e n E
end
section
variable{Y o σ:Type*}{L a δ:O}{S:PH L a δ}{rA:Y->F3->o}{X:Y->R2}{m:o->O}
def MY (I:FS o)(m h:o->R)M:=∀i∈I,#(I.filter λl=>m l=m i/\h l=h i)<=M
lemma ZI(σ:Type*)[Nc σ][b5 O σ][b4 σ](b M C)(E)(hε:0<E):∃l:N0,∀R:N0,l<=R->∀{Y o:Type*}{L a δ:O}{S:PH L a δ}{rA:Y->F3->o}{X:Y->R2}{m:o->O},Bp S rA X m->∀(W:FS Y)(I:FS o)(h:o->O)(v:o->σ) (p:σ->σ->σ->Prop),#I<=C*R->(∀e∈W,∀r,rA e r∈I)->MY I m h M->(∀i∈I,∀j∈I,v i=v j->m i=m j/\h i=h j)->Net.u p b->(∀e∈W,p (v<|rA e 0) (v<|rA e 1)<|v<|rA e 2)->(#W:O)<E*(R:O)^2:=by
 let D:=((C:O)+1)^2;let d:0<D:=zR;let⟨N,A⟩:=Kr σ b M (E/D) zR;refine⟨N,?_⟩;intro R hR Y o L a δ S rA X m B W I h v p s V q y J k;let⟨n,G,Q,Z⟩:=((ej W B.z B.JT).a4<|(ej I B.i B.JS).a4<|(eF W.a6).2 λe _=>(B.sit e).a4<|EA.2<|B.tH e).ah;let f:=λi=>B.i i n;let g:=λe=>B.z e n;let T:=S.f n;let c:=AH T;have P (e)(he:e∈W)(r):c r (g e)=f (rA e r):=(Z e he).2 r;let w (u:E2):=if h:u∈I.image f then v (mi.1 h).choose else 0;have t (i)(hi:i∈I):w (f i)=v i:=by let H:=Mo f hi;unfold w;rw[Df H,Q (mi.1 H).bl.1 hi (mi.1 H).bl.2]
 let F:Fm:={T with Pn:=I.image f,CN:=W.image g,K:=λz d=>by obtain⟨e,he,rfl⟩:=mi.1 d;let H r:c r (g e)∈I.image f:=(P e he r).s▸zP;exact⟨H 0,H 1,H 2,(T.K _ (Z e he).1).2.2.2⟩};let U:=A ((C+1)*R) zP F w p<|((m4 (f:=f)).t s).t zP;have e:#F.CN=#W:=lG G;rw[e,CM,Ca,uq,mw,<-ma,Y8 _ d.a9] at U;refine U ?_ J ?_
 ·intro x X;obtain⟨i,hi,rfl⟩:=mi.1 X;apply Ln _<|m4 (f:=f)|>.t (q i hi);apply Cl;intro u a;let⟨a,n⟩:=mf.1 a;obtain⟨l,H,rfl⟩:=mi.1 a;rw[t _ hi,t _ H] at n;exact Mo f<|mf.2 ⟨H,y l H i hi n⟩
 ·intro z j;obtain⟨e,he,rfl⟩:=mi.1 j;have E r:w (c r<|g e)=v (rA e r):=by rw[P _ he,t _<|V _ he r]
  exact (E 0).s▸(E 1).s▸(E 2).s▸k e he
end
variable{L a T:O}
def fL (S:PH L a T):=∀{Si Lb:Type}[FT Si][FT Lb][dk Si]{rA:Si->F3->Lb}{X:Si->R2}{m h:Lb->R},Bp S rA X m->Inc rA X m h->Go rA X m h->(∀i,∃e r,rA e r=i)->∃f g F,QS rA X m f g F/\es rA m h F
def WI (S:PH L a T):=¬fL S
end RC.FR
section
open MvPolynomial
namespace RC.FR.Forms
open Filter in
private lemma o(f:RP)(d:f.natDegree=3):∃t,f.eval t=0:=by
 have h:f.roots≠0:=by intro z;have:=((o4 (show 2<=f.natDegree from zX) d.le).2 z).natDegree_le_two;omega
 let⟨t,T⟩:=x6 h;exact⟨t,(o1<|by grind).1 T⟩
end RC.FR.Forms
end
namespace RC.FR
variable{L a δ:O}{S:PH L a δ}
lemma ij(c:fL S)(H:WI S):False:=H c
end FR
section
open Ag
def Fm.F (F:Fm)(ℓ:E2->ZZ)(i:ZZ):FS E2:=F.Pn.filter λp=>ℓ p=i
def Fm.S (F:Fm)ℓ i j:=#(F.F ℓ i∪(F.F ℓ j∪F.F ℓ (i+j)))
def Fm.M (F:Fm)(ℓ:E2->ZZ)(i j:ZZ):FS E2:=F.CN.filter λz=>(ℓ<|F.a z,ℓ<|F.b z)=(i,j)
private lemma Nj{F:Fm}{n:N}(h:E2->ZZ)(D:FS<|ZZ×ZZ)(u v:ZZ×ZZ->ZZ)(H:Ij λp=>(u p,v p))(P:#F.Pn<=n):∑p∈D,(#(F.F h<|u p):R)*#(F.F h<|v p)<=(n:R)^2:=by
 let m:=λp:E2×E2=>(h p.1,h p.2);let S:=F.Pn×ˢF.Pn;have Y(q:ZZ×ZZ):#(S.filter λp=>m p=q)=#(F.F h q.1)*#(F.F h q.2):=by rw[<-Pr,show S.filter _=F.F h q.1×ˢF.F h q.2 by ext;simp[S,m,Fm.F];grind]
 exact_mod_cast (show∑p∈D,#(F.F h<|u p)*#(F.F h<|v p)<=n^2 by rw[<-sum_image (f:=λp:ZZ×ZZ=>#(F.F h p.1)*#(F.F h p.2)) H.injOn];simp_rw[<-Y];rw[Ff];apply (Cl (fu ..)).t;rw[Pr,sq];exact ur P P)
private lemma BW{a b c d e r:R}(A:0<=a)(B:0<=b)(C:0<=c)(D:0<=d)(E:0<=e)(H:0<r)(p:e<=2*a*b)(P:e<=2*a*c)(q:e<=2*b*c)(s:e<=r^2*d^2)(L:d<=a+(b+c)):e<=2*r*(a*b+a*c+b*c):=by
 have Y:d^2<=3*(a^2+b^2+c^2):=by linarith only[pW D L 2,Sn<|a-b,Sn<|a-c,Sn<|b-c]
 have Z:e*d^2<=3*(a*b+a*c+b*c)^2:=by linarith only[Y6 Y E,Y6 q<|Sn a,Y6 P<|Sn b,Y6 p<|Sn c,Sn<|a*b,Sn<|b*c,Sn<|a*c]
 apply lQ _ (by bound);linarith only[Y6 s E,Y6 Z<|Sn r,Sn<|r*(a*b+a*c+b*c)]
private lemma Bx{F:Fm}{k:E2->ZZ}{r:R}(W:0<r)(h:∀z∈F.CN,k (F.a z)+k (F.b z)=k (F.c z))(i j:ZZ)(s:(#(F.M k i j):R)<=r^2*(F.S k i j:R)^2):let a:=(#(F.F k i):R);let b:=(#(F.F k j):R);let c:=(#(F.F k<|i+j):R);(#(F.M k i j):R)<=2*r*(a*b+a*c+b*c):=by
 let A:=F.F k i;let B:=F.F k j;let C:=F.F k<|i+j;let S:=F.M k i j;have m (z)(u:z∈S):F.a z∈A/\F.b z∈B/\F.c z∈C:=by let⟨Z,e⟩:=mf.1 u;let⟨w,J⟩:=wF e;let⟨p,q,r,_⟩:=F.K z Z;exact⟨mf.2 ⟨p,w⟩,mf.2 ⟨q,J⟩,mf.2 ⟨r,by rw[<-h z Z,w,J]⟩⟩
 apply BW zR zR zR _ zR W;·exact_mod_cast (pA F).c S A B (fu ..)<|λz Z=>⟨(m z Z).1,(m z Z).2.1⟩
 ·exact_mod_cast (V F).c S A C (fu ..)<|λz Z=>⟨(m z Z).1,(m z Z).2.2⟩
 ·exact_mod_cast (BC F).c S B C (fu ..)<|λz Z=>(m z Z).2
 ·exact s
 ·exact_mod_cast (m5 A _).t<|nA LR<|m5 B C
 ·positivity
set_option maxHeartbeats 650000 in
lemma ZJ(d)(P:0<d):∃E:R,0<E/\∀K:N0,∃N:N0,∀n:N0,N<=n->∀(F:Fm)(ℓ:E2->ZZ),#F.Pn<=n->(∀z∈F.CN,ℓ (F.a z)+ℓ (F.b z)=ℓ (F.c z))->d*(n:R)^2<=#F.CN->∃i j:ZZ,K<F.S ℓ i j/\E*(F.S ℓ i j:R)^2<=#(F.M ℓ i j):=by
 let r:=d/24;let V:0<r:=zP;refine⟨r^2,zR,λK=>?_⟩;let⟨N,v⟩:=Kr R 1 K (d/2) zR;refine⟨xL 1 N,λn u F ℓ q A hd=>?_⟩;let hn':=lM u;let S:=F.CN.filter λz=>F.S ℓ (ℓ<|F.a z) (ℓ<|F.b z)<=K;have H:(#S:R)<=d/2*n^2:=by
  let D:=F.Pn.filter λi=>#(F.F ℓ<|ℓ i)<=K;let G:Fm:=⟨D,S,F.a,F.b,F.c,by intro z Z;let⟨Z,h⟩:=mf.1 Z;let⟨a,b,c,t⟩:=F.K z Z;rw[Fm.S,A z Z] at h;exact⟨mf.2 ⟨a,(Cl SU).t h⟩,mf.2 ⟨b,(Cl<|SU.t sU).t h⟩,mf.2 ⟨c,(Cl<|sU.t sU).t h⟩,t⟩⟩;refine (v n (Lx u) G (λi=>(ℓ i:R)) (λx y z=>x+y=z) ((Cl (fu ..)).t q) ?_ ?_ ?_).le
  ·intro i U;apply Ln _ (mf.1 U).2;exact Cl λa h=>mf.2 ⟨(mf.1 (mf.1 h).1).1,ze ⟩
  ·intro x y z u v w a b;simp[N0.cast_one,om,de];grind
  ·intro z Z;exact_mod_cast A z (mf.1 Z).1
 by_contra! h;let l:(#(F.CN.filter λz=>¬F.S ℓ (ℓ<|F.a z) (ℓ<|F.b z)<=K):R)<=6*r*n^2:=by
  let T:=F.CN.filter λz=>¬F.S ℓ (ℓ<|F.a z) (ℓ<|F.b z)<=K;let H:=λz=>(ℓ<|F.a z,ℓ<|F.b z);let D:=T.image H;let a:=λp:ZZ×ZZ=>(#(F.F ℓ p.1):R);let b:=λp:ZZ×ZZ=>(#(F.F ℓ p.2):R);let c:=λp:ZZ×ZZ=>(#(F.F ℓ<|p.1+p.2):R);let e (p:ZZ×ZZ)(q:p∈D):(#(T.filter λz=>H z=p):R)<=2*r*(a p*b p+a p*c p+b p*c p):=(CL.2<|Cl<|λz Z=>let⟨t,e⟩:=mf.1 Z;mf.2 ⟨(mf.1 t).1,e⟩).t<|Bx V A p.1 p.2 (h _ _ zP).le
  let Q:∑p∈D,a p*c p<=n^2:=by apply Nj ℓ D pY (λp=>p.1+p.2) _ q;intro x y e;grind
  calc _=∑p∈D,(#(T.filter λz=>H z=p):R):=by exact_mod_cast card_eq_sum_card_image H T
   _<=∑p∈D,2*r*(a p*b p+a p*c p+b p*c p):=ss e
   _<=2*r*(n^2+n^2+n^2):=by rw[<-MS,Sa,Sa];exact Y6 (aA (aA (Nj ℓ D pY pQ (λ_ _ h=>h) q) Q)<|by apply Nj ℓ D pQ (λp=>p.1+p.2) _ q;intro x y e;grind) zR
   _=_:=zO
 let t:=aA H l;unfold S at t;rw[<-Ca,m6] at t;unfold r at t;let hpos:0<d*n^2:=zR;grind
private lemma Mg{F:Fm}(X Y Z:E2->ZZ):∃(ℓ:E2->ZZ)(S:FS E2),S⊆F.CN/\#F.CN<=#S*27/\∀w∈S,ℓ (F.a w)=X (F.a w)/\ℓ (F.b w)=Y (F.b w)/\ℓ (F.c w)=Z (F.c w):=by
  let U:=@lz (↥F.Pn->F3) _;let f (g:↥F.Pn->F3) (a:E2):=if h:a∈F.Pn then g ⟨a,h⟩ else 0;let P g w:=f g (F.a w)=0/\f g (F.b w)=1/\f g (F.c w)=2;have H (w:E2) (hw:w∈F.CN):U.card<=#(U.filter<|λg=>P g w)*27:=by
    obtain⟨T,J,j,K,k,l,_⟩:=F.K w hw;let V:=U.filter<|λg=>P g w;let L (g:↥F.Pn->F3) (a:↥F.Pn):=if a.1=F.a w then (0:F3) else if a.1=F.b w then 1 else if a.1=F.c w then 2 else g a;let E g:=(L g,g ⟨F.a w,T⟩,g ⟨F.b w,J⟩,g ⟨F.c w,j⟩);let W:=V×ˢ (lz:FS<|F3×F3×F3);suffices qE E U from by simpa[W,V] using cO E (s:=U) (t:=W) λg _=>by simp[E,W,V,U,P,f,L,T,J,j,K.s,k.s,l.s] this
    intro g _ h _ b;simp only[E,wH,c8] at b;funext a;let A:=b.1 a;grind
  have h:∑_∈U,F.CN.card<=∑g∈U,#(F.CN.filter<|P g)*27:=by simp only[Cf,Su];rw[m7];have c:=ss H;simpa only[Cf,Su,sK,nm,N.cast_id,mc,MS] using c
  obtain⟨g,_,D⟩:=exists_le_of_sum_le (show U.Nonempty from ly) h;refine⟨λa=>![X a,Y a,Z a]<|f g a,_,fu ..,D,λw W=>?_⟩;let⟨A,B,C⟩:=(mf.1 W).2;simp[A,B,C]
private def gx (x:R):ZZ:=⌊Real.logb 2 x⌋
private lemma dR{x:R}(X:0<x):(2:R)^gx x<=x/\x<2*(2:R)^gx x:=by
 let b:1<(2:N):=by decide
 have e:gx x=Int.log 2 x:=by simpa[gx] using Real.floor_logb_natCast (b:=2) X.le
 simpa[e,zpow_add₀ (by norm_num:(2:R)≠0),mc] using And.intro (Int.zpow_log_le_self b X)<|Int.lt_zpow_succ_log_self b x
end
def Fm.r (F:Fm):Fm where Pn:=F.Pn;CN:=F.CN;a:=F.b;b:=F.c;c:=F.a;K w hw:=let⟨H,p,C,A,h,B,d,e,f⟩:=F.K w hw;zQ
def Fm.f (F:Fm):Fm where Pn:=F.Pn;CN:=F.CN;a:=F.b;b:=F.a;c:=F.c;K w hw:=let⟨H,p,C,A,h,B,d,e,f⟩:=F.K w hw;zQ
lemma SF.F{G F}(h:SF G F):SF G.f F.f:=⟨h.Pn,h.CN,h.b,h.a,h.c⟩
namespace Ag
def Dn (F:Fm)δ:=δ*(#F.Pn:R)^2<=#F.CN
structure SL(F G:Fm)(η:R)(K:N):Prop extends SF G F where i:K<#G.Pn d:Dn G η
section
variable{F G H:Fm}{η:O}{K:N}
abbrev SL.m (h:SL G H η K)s:=(⟨h.toSF.trans s,h.i,h.d⟩:SL F H η K)
lemma SL.r(h:SL F G η K):SL F.r G.r η K:=⟨⟨h.toSF.Pn,h.toSF.CN,h.toSF.b,h.toSF.c,h.toSF.a⟩,h.i,h.d⟩
lemma SL.f(h:SL F G η K):SL F.f G.f η K:=⟨h.toSF.F,h.i,h.d⟩
def Gu (C x y:R):Prop:=x<=C*y/\y<=C*x
lemma KK(B)(hδ:0<B)(C)(v:1<=C):∃z:R,0<z/\∀K:N0,∃N:N0,∀(F:Fm)(X d Z:E2->R),N<=#F.Pn->Dn F B->(∀w∈F.CN,0<X (F.a w)/\0<d (F.b w)/\0<Z (F.c w)/\Gu C (X<|F.a w) (d (F.b w)*Z (F.c w)))->∃(G:Fm)(r:ZZ),SL F G z K/\∀w∈G.CN,gx (d<|F.b w)=r:=by
  let L:=gx C+2;let D:=Icc (-L) L;have h:(1:R)<2:=zA;let hL:0<=L:=dd (Int.floor_nonneg.2<|Real.logb_nonneg h v) zA;let E:D.Nonempty:=⟨0,zP⟩;let M:0<(#D:R):=zR;let⟨f,e,q⟩:=ZJ (B/#D/27) zR;refine⟨f,e,λK=>?_⟩;let⟨N,n⟩:=q K;refine⟨N,λF X Y Z hn hd Q=>?_⟩;let d:=λw=>gx (Y<|F.b w)+gx (Z<|F.c w)-gx (X<|F.a w);let m(w:E2)(hw:w∈F.CN):d w∈D:=by
   let⟨J,U,T,g,I⟩:=Q w hw;have p{x y:R}(X:0<x)(Y:0<y):gx x+gx y<=gx (x*y)/\gx (x*y)<=gx x+gx y+1:=by unfold gx;rw[Real.logb_mul X.a9 Y.a9];exact⟨Int.le_floor_add ..,f7.1 (Int.le_floor_add_floor ..)⟩
   have m{x y:R}(X:0<x)(l:x<=y):gx x<=gx y:=vK<|Real.logb_le_logb_of_le h X l;let r:=zL.te v;rw[m9];grind[m J g,m (Mp U T) I,p U T,p r J,p r<|Mp U T]
  let c:#D•(B/#D*(#F.Pn:R)^2)<=(#F.CN:R):=by rwa[nm,<-ma,MD _ M.a9]
  let⟨k,_,o⟩:=Ef m E c;let T:=F.ke λw=>d w=k;let⟨P,U,s,u,b⟩:=Mg (F:=T) (λp=>-gx (X p)) (λp=>gx<|Y p)<|λp=>k-gx (Z p);let H:=T.P U s;let S:H.CN⊆F.CN:=s.t (fu ..);have L:B/#D/27*(#F.Pn:R)^2<=(#H.CN:R):=by
   have h:(#T.CN:R)<=(#H.CN:R)*27:=by exact_mod_cast u
   change _<=(#T.CN:R) at o;linarith
  let a (w:E2)(hw:w∈H.CN):P (H.a w)+P (H.b w)=P (H.c w):=by change P (T.a w)+P (T.b w)=P (T.c w);let⟨U,T,J⟩:=b w hw;rw[U,T,J,<-show d w=k from(mf.1<|s hw).2];unfold d;change-gx (X<|F.a w)+gx (Y<|F.b w)=_;change _=_-gx (Z<|F.c w);abel
  let⟨i,j,hK,V⟩:=n _ hn H P LR a L;let G:Fm:=⟨H.F P i∪(H.F P j∪H.F P (i+j)),H.M P i j,H.a,H.b,H.c,by intro w h;let⟨W,t⟩:=mf.1 h;let⟨A,q⟩:=wF t;let⟨X,Y,Z,p⟩:=H.K w W;exact⟨mm _<|mf.2 ⟨X,A⟩,Mu _<|mm _<|mf.2 ⟨Y,q⟩,Mu _<|Mu _<|mf.2 ⟨Z,by rw[<-a w W,A,q]⟩,p⟩⟩;refine⟨G,j,⟨⟨m8 (fu ..) (m8 (fu ..) (fu ..)),(fu ..).t S,rfl,rfl,rfl⟩,hK,V⟩,λw W=>?_⟩;let⟨h,t⟩:=mf.1 W;exact (b w h).2.1.s.t (wF t).2
def sG x:=1-t4 (1-x^2)
def Sl x:=x/t4 (1-x^2)
def B x:=1/t4 (1-x^2)^3
def IS (x:R):=|x|<=199/200
def GR:R:=10000
lemma Vh:1<=GR:=by norm_num[GR]
lemma Gp:0<GR:=gr.te Vh
variable{x y z a b:O}
@[simp] lemma gg(x):sG (-x)=sG x:=by simp[sG]
@[simp] lemma WZ(x):Sl (-x)=-Sl x:=by simp[Sl,gG]
lemma IS.neg(X:IS x):IS<|-x:=by grind[IS]
lemma IS.B(X:IS x)(Y:IS y)(Z:z∈qL x y):IS z:=by grind[IS,qK]
lemma IS.A(X:IS<|x-a)(Y:IS<|y-a)(Z:z∈qL x y):IS<|z-a:=X.B Y<|by grind[qK]
section
variable(T:IS x)
include T
lemma IS.q:x^2<=(199/200:R)^2:=sQ x▸zG
lemma IS.r:0<1-x^2:=by grind[T.q]
lemma IS.v:1/20<=t4 (1-x^2):=Real.le_sqrt_of_sq_le<|by grind[T.q]
abbrev IS.s:=Real.sqrt_pos.2 T.r
lemma GI:HA sG (Sl x) x:=by unfold sG Sl;convert! (((((gH x).fun_pow 2).const_sub 1).sqrt T.r.a9).const_sub 1) using 1;ring
lemma Dr:HA Sl (B x) x:=by unfold Sl B;grind[(gH x).fun_div ((((gH x).fun_pow 2).const_sub 1).sqrt T.r.ne') T.s.ne']
end
lemma vt(f g:R->R)(x y)(h:∀z∈qL x y,HA f (g z) z):∃z∈qL x y,f y-f x=g z*(y-x):=by
 rcases lt_trichotomy x y with q|rfl|q;case inr.inl=>simp
 all_goals
  have a:=q.le;first|rw[Set.uIcc_of_le a] at h⊢| rw[Set.uIcc_of_ge a] at h⊢
  let⟨z,Z,e⟩:=exists_hasDerivAt_eq_slope f g q (λz Z=>(h z Z).continuousAt.continuousWithinAt) zP;grind
def ld aU mdl:=∃q:R,1<=q/\q<=GR/\aU=q*mdl
section
variable(h:ld x y)
include h
lemma ld.B:|y|<=|x|/\|x|<=GR*|y|:=by obtain⟨θ,l,u,rfl⟩:=h;simp_all[Am,bF,zo.t l,Lu,Y7]
end
lemma ld.q(h:ld x<|y*z):|y| *|z|<=|x|/\|x|<=GR*|y| *|z|:=by simpa[ma] using h.B
abbrev KZ X (Y:IS y):=show ld _ _ by let⟨z,Z,e⟩:=vt Sl B y x<|λ_ Z=>Dr<|Y.B X Z;let⟨l,u⟩:1<=B z/\B z<=GR:=(by let h:=IS.B Y X Z;let hl:=pW zG h.v 3;let hu':=pW h.s.le (t5.2<|gK _<|zG) 3;rw[B,GR,LI zP,DI zP];grind);exact⟨_,l,u,e⟩
section
variable(T:IS<|x-a)(t:IS<|x-b)(S:IS<|y-a)(s:IS<|y-b)
include T t S s
lemma KW:ld (sG (y-a)-sG (y-b)-(sG (x-a)-sG (x-b)))
  <|(b-a)*(y-x):=let⟨z,Z,e⟩:=vt (λz=>sG (z-a)-sG (z-b)) _ x y λz Z=>((GI<|T.A S Z).a7 z a).sub<|(GI<|t.A s Z).a7 z b;let⟨k,l,m,E⟩:=KZ (T.A S Z)<|t.A s Z;⟨k,l,m,by grind⟩
end
structure AR where
 a:R
 h:R
 UP:gM
namespace AR
def eval (g:AR)(x:R):R:=g.h+if g.UP then sG<|x-g.a else-sG (x-g.a)
def ax (g:AR)(x:R):R:=if g.UP then x-g.a else g.a-x
def S (g:AR)x:=IS<|x-g.a
def l (g h:AR)(x:R):R:=g.ax x-h.ax x
def r (p:R):AR:=⟨p,0,t8⟩
@[simp] lemma e(p x):(r p).eval x=sG (x-p):=by simp[r,eval]
@[simp] lemma t(p x):(r p).ax x=x-p:=rfl
end AR
end
section
variable{x y z a b:O}
namespace AR
section
variable{g h:AR}
lemma f(G:g.S x):IS<|g.ax x:=by
 unfold ax;split;·exact G
 ·simpa using IS.neg G
lemma D(G:g.S x):HA g.eval (Sl<|g.ax x) x:=by
 let e:=(GI G).a7 x g.a;unfold eval;by_cases u:g.UP=t8;·simpa[ax,u] using e.const_add g.h
 ·rw[show g.ax x=-(x-g.a) by simp[ax,u],WZ];simpa[u,t9,da] using e.neg.const_add g.h
abbrev V G H:=show ld _<|g.l h x from KZ (f G)<|f H
lemma M(he:g.UP=h.UP)(x):|g.l h x|=|g.a-h.a|:=by unfold l ax;grind
lemma A(e:g.UP≠h.UP)(x):|g.l h x|=|2*x-g.a-h.a|:=by grind[l,ax]
lemma c(G:g.S x)(H:h.S x)(p:g.S y)(P:h.S y):ld (g.eval y-h.eval y-(g.eval x-h.eval x))
  <|(g.l h x+g.l h y)/2*(y-x):=by
 have m (a:AR) (x₀:a.S x) (y₀:a.S y):∃c,IS (x-c)/\IS (y-c)/\a.eval y-a.eval x=sG (y-c)-sG (x-c)/\a.ax x+a.ax y=x+y-2*c:=by
  by_cases e:a.UP=t8;·exact⟨a.a,x₀,y₀,by grind[eval],by grind[ax]⟩
  refine⟨x+y-a.a,?_⟩;grind[IS.neg x₀,IS.neg y₀,gg<|x-a.a,gg<|y-a.a,eval,ax]
 let⟨a,A,B,C,D⟩:=m _ G p;let⟨b,U,V,E,F⟩:=m _ H P;grind[l,KW A U B V]
abbrev o (j:g.UP=h.UP)hgx (hhx:h.S x)(hgy:g.S y)hhy:=by let t:=(c hgx hhx hgy hhy).q;rwa[show g.l h y=g.l h x from by grind[l,ax],add_self_div_two,M j] at t
end
def v (g h:AR)(x:R):c6 2:=if g.l h x<0 then 0 else 1
variable{g h:AR}
private def m (g h:AR)(X:FS R)(k:c6 2):=X.filter λx=>g.v h x=k
def d (g h:AR)X k:=(if j:(g.m h X k).Nonempty then((g.m h X k).aS (λz=>|g.eval z-h.eval z|) j).choose else 0:R)
lemma p{X}(P:x∈X)(p:∀t∈X,g.S t/\h.S t):∃k:c6 2,g.d h X k∈X/\|g.l h x| *|g.d h X k-x|<=4*|g.eval x-h.eval x|:=by
 let k:=g.v h x;let S:=g.m h X k;let y:=g.d h X k;let H:x∈S:=mf.2 ⟨P,rfl⟩;let m:y∈S/\∀z∈S,|g.eval y-h.eval y|<=|g.eval z-h.eval z|:=by unfold y d;grind
 let⟨Y,s⟩:=mf.1 m.1;let e:=(c zP (p x P).2 (p y Y).1 zP).q.1;rw[(let e:g.v h x=g.v h y:=s.s;by unfold v at e;grind:|(g.l h x+g.l h y)/2|=(|g.l h x|+|g.l h y|)/2)] at e;use k,Y;change|g.l h x| *|y-x|<=_;linarith[(e.t (As ..)),m.2 x H,mn (AN<|g.l h y)<|AN<|y-x]
end AR
structure Z0 where
 c:R
 s:R
 m:R
 v:R
 u:c^2+s^2=1
end
namespace Z0
def x (T:Z0)(p:E2):R:=T.c*p 0+T.s*p 1-T.m
def y (T:Z0)(p:E2):R:=T.c*p 1-T.s*p 0-T.v
def d (T:Z0):Z0:=⟨-T.c,-T.s,-T.m,-T.v,xJ T.u⟩
@[simp] lemma j(T:Z0)(p):T.d.x p=-T.x p:=by simp[x,d];ring
@[simp] lemma w(T:Z0)(p):T.d.y p=-T.y p:=by simp[y,d];ring
def shf (T:Z0)(a b:R):Z0:={T with m:=T.m+a,v:=T.v+b}
@[simp] lemma K(T:Z0)(a b)(p):(T.shf a b).x p=T.x p-a:=by simp[x,shf];ring
@[simp] lemma h(T:Z0)(a b)(p:E2):(T.shf a b).y p=T.y p-b:=by simp[y,shf];ring
lemma e(T:Z0)(p q):(T.x p-T.x q)^2+(T.y p-T.y q)^2=vE p q^2:=by rw[xM,x8,de,de,sQ,sQ];grind[x,y,T.u]
lemma i(T:Z0){p q}(x:T.x p=T.x q)(y:T.y p=T.y q):p=q:=let e:=T.e p q;dist_eq_zero.1 zg
lemma l(T:Z0){p w}(h:vE p w=1):(T.x p-T.x w)^2+(T.y p-T.y w)^2=1:=by rw[e,h,dC]
def ax:c6 4->Z0:=![⟨1,0,0,0,zB⟩,⟨0,1,0,0,zB⟩,⟨3/5,4/5,0,0,zA⟩,⟨4/5,-3/5,0,0,zA⟩]
private def ba (p w:E2):=lz.filter λi:c6 4=>|(ax i).y p-(ax i).y w|<1/5
private lemma W{p w:E2}(h:vE p w=1):#(ba p w)<=1:=by
 apply k7.2;intro i H j J;let X:=p 0-w 0;let Y:=p 1-w 1;have d:X^2+Y^2=1:=by let r:=xM p w;rw[h,dC,x8,de,de,sQ,sQ] at r;exact r.s
 have B:7/10< |X|∨7/10< |Y|:=by by_contra! h;have a:=pW (AN _) h.1 2;have b:=pW (AN _) h.2 2;rw[sQ] at a b;linarith
 have U k (h:k∈ba p w):|(ax k).c*Y-(ax k).s*X|<1/5:=by convert (mf.1 h).2 using 2;unfold X Y y;ring
 have a:=U i H;have b:=U j J;clear*-a b B;fin_cases i<;>fin_cases j<;>norm_num[ax] at*<;>grind
lemma G{w a b c}(A:vE a w=1)(B:vE b w=1)(C:vE c w=1):∃i:c6 4,1/5<=|(ax i).y a-(ax i).y w|/\1/5<=|(ax i).y b-(ax i).y w|/\1/5<=|(ax i).y c-(ax i).y w|:=by by_contra! h;let e:=(Cl (s:=lz)<|by intro i _;simp[ba];grind[h i]).t ((m5 ..).t (nA (W A) ((m5 ..).t<|nA (W B)<|W C)));simp at e
def carrier (T:Z0)p:=(⟨T.x p,if 0<=T.y p then T.y p-1 else T.y p+1,decide<|0<=T.y p⟩:AR)
@[simp] lemma M(T:Z0)(p):(T.carrier p).a=T.x p:=rfl
def pt (T:Z0)(X Y:R):E2:=!₂[T.c*(X+T.m)-T.s*(Y+T.v),T.s*(X+T.m)+T.c*(Y+T.v)]
@[simp] lemma P(T:Z0)(X Y):T.x (T.pt X Y)=X:=by simp[x,pt];linear_combination (X+T.m)*T.u
@[simp] lemma n(T:Z0)(X Y):T.y (T.pt X Y)=Y:=by simp[y,pt];linear_combination (Y+T.v)*T.u
abbrev q (T:Z0)p{t}(h:(T.carrier p).S t):=show vE _ p=1 by let e:=T.e (T.pt t<|(T.carrier p).eval t) p;rw[P,n,show(t-T.x p)^2+((T.carrier p).eval t-T.y p)^2=1 from let e:=qs (IS.r h).le;by grind[carrier,AR.eval,sG]] at e;nlinarith[cY (x:=T.pt t<|(T.carrier p).eval t) (y:=p)]
end Z0
def Wi (T:Z0)w:=|T.x w|<=1/1000/\|T.y w|<=1/1000
structure Ht(T:Z0)(p w:E2):Prop where
 u:vE p w=1
 W:Wi T w
 v:1/5<=|T.y p-T.y w|
section
variable{T:Z0}{p w z:E2}
lemma Ht.H(h:Ht T p w):|T.x p|<=99/100:=by
 let hx:|T.x p-T.x w|<=989/1000:=by grind[lQ,pW zG h.v 2,sQ,T.l h.u]
 grind[abs_le,h.W.1]
lemma OW(hx:|T.x p|<=99/100){s}(hs:|s|<=1/200):(T.carrier p).S s:=(As s<|T.x p).t zD
section
variable(h:Ht T p w)
include h
abbrev Ht.S (j:Wi T z):=OW h.H<|j.1.t zA
lemma Ht.o(u:(T.carrier p).UP=t8):1/5<=T.y p-T.y w:=by grind[Z0.carrier,h.W.2,h.v]
lemma Ht.r:(T.carrier p).eval (T.x w)=T.y w/\Sl ((T.carrier p).ax<|T.x w)*(T.y p-T.y w)=-(T.x p-T.x w):=by
 let r:t4 (1-(T.x w-T.x p)^2)=|T.y p-T.y w|:=by rw[show 1-(T.x w-T.x p)^2=(T.y p-T.y w)^2 by linarith[T.l h.u],t6]
 have H:=h.v;by_cases P:0<=T.y p
 ·have f:=h.o (by simp[Z0.carrier,P]);grind[Z0.carrier,AR.eval,sG,AR.ax,Sl]
 have f:T.y p-T.y w<0:=by grind[h.W.2]
 have d:=ao f.le;simp[Z0.carrier,AR.ax,AR.eval,P,sG,Sl,r,d];field_simp;grind
abbrev Ht.eval:=h.r.1
abbrev Ht.s:=h.r.2
end
structure Pc(F:Fm)(T:Z0):Prop where
 a:∀w∈F.CN,Ht T (F.a w) w
 b:∀w∈F.CN,Ht T (F.b w) w
 c:∀w∈F.CN,Ht T (F.c w) w
variable{F G:Fm}
abbrev Pc.W (h:Pc F T){z}j:=(h.a z j).W
lemma Pc.sub(h:Pc F T)(g:SF G F):Pc G T:=⟨by rw[g.a];exact λw W=>h.a w<|g.CN W,by rw[g.b];exact λw W=>h.b w<|g.CN W,by rw[g.c];exact λw W=>h.c w<|g.CN W⟩
lemma Pc.r(h:Pc F T):Pc F.r T:=⟨h.b,h.c,h.a⟩
lemma Pc.f(h:Pc F T):Pc F.f T:=⟨h.b,h.a,h.c⟩
lemma Ht.i(h:Ht T p w):Ht T.d p w:=by
 use h.u;·simpa[Wi,Z0.j,gy] using h.W
 ·grind[Z0.w,neg_sub_neg,aB,h.v]
lemma Pc.i(h:Pc F T):Pc F T.d:=⟨λz Z=>(h.a z Z).i,λz Z=>(h.b z Z).i,λz Z=>(h.c z Z).i⟩
lemma Ht.V(h:Ht T p w):(T.d.carrier p).UP=!(T.carrier p).UP:=by
 let n:T.y p≠0:=(by grind[h.v,zero_sub,abs_neg,h.W.2])
 simp_all[Z0.carrier];grind
end
section
variable{F G:Fm}
section
variable{T:Z0}
structure Cut(F:Fm) where
 CN:FS E2
 u:CN⊆F.CN
instance:CoeOut (Cut F) Fm:=⟨λG=>F.P G.CN G.u⟩
abbrev Cut.g (G:Cut F):SF G F:=F.p G.CN G.u
abbrev Cut.e (G:Cut F)(H:Cut G):Cut F:=⟨H.CN,H.u.t G.u⟩
lemma Cs{α:Type}[FT α][dk α][b6 α](F:Fm)(f:E2->α){D:R}(d:Dn F D):∃(G:Cut F)(c:α),Dn G (D/qh α)/\∀w∈G.CN,f w=c:=let p:(0:R)<qh α:=zR;let⟨c,_,h⟩:=Ef (f:=f) zB ly (show#(lz:FS α)•(D/qh α*(#F.Pn:R)^2)<=(#F.CN:R) by rwa[lI,nm,<-ma,MD _ zP]);⟨⟨F.CN.filter<|λw=>f w=c,fu ..⟩,c,h,λ_ W=>(mf.1 W).2⟩
structure SG(F:Fm)(T:Z0)(a b c:gM):Prop where
 first:∀w∈F.CN,(T.carrier<|F.a w).UP=a
 scn:∀w∈F.CN,(T.carrier<|F.b w).UP=b
 t:∀w∈F.CN,(T.carrier<|F.c w).UP=c
variable{a b c:gM}
section
variable(h:SG F T a b c)
include h
lemma SG.r:SG F.r T b c a:=⟨h.scn,h.t,h.first⟩
lemma SG.f:SG F.f T b a c:=⟨h.scn,h.first,h.t⟩
lemma SG.sub(g:SF G F):SG G T a b c:=by
 constructor;·rw[g.a];exact λw W=>h.first w<|g.CN W
 ·rw[g.b];exact λw W=>h.scn w<|g.CN W
 ·rw[g.c];exact λw W=>h.t w<|g.CN W
lemma SG.i(p:Pc F T):SG F T.d (!a) !b<|!c:=by
 constructor;·intro w W;rw[(p.a _ W).V,h.first w W]
 ·intro w W;rw[(p.b _ W).V,h.scn w W]
 ·intro w W;rw[(p.c _ W).V,h.t w W]
end
def Oe (x:E2->R)i j t:=|x i-x j|<=|x t-x i|/\|x i-x j|<=|x t-x j|
end
def Z0.g (T:Z0)p q w:=((T.carrier p).l (T.carrier q)<|T.x w:R)
def Z0.a (T:Z0)p:=(T.carrier p).eval
variable{T:Z0}{p q z w t:E2}
lemma gE(T:Z0)(p q w)(s:(T.carrier p).UP=(T.carrier q).UP):|T.g p q w|=|T.x p-T.x q|:=AR.M s _
lemma GO(T:Z0)(p q w)(s:(T.carrier p).UP≠(T.carrier q).UP):|T.g p q w|=|2*T.x w-T.x p-T.x q|:=AR.A s _
lemma gw(T:Z0)(p q w):T.g p q w=-T.g q p w:=by simp[Z0.g,AR.l]
lemma Gg(T:Z0)(p q z w):T.g p z w=T.g p q w+T.g q z w:=by simp[Z0.g,AR.l]
lemma gC(T:Z0)(p q z w)(s:(T.carrier p).UP=(T.carrier q).UP):|T.g p z w-T.g q z w|=|T.x p-T.x q|:=by rw[Gg T p q z w,Ad,gE T p q w s]
variable{d:E2->O}
def Fs (F:Fm)(T:Z0)p q:=((T.carrier p).d (T.carrier q)<|F.CN.image T.x:c6 2->R)
lemma UH(h:Pc F T)(W:w∈F.CN){a:E2}{d ε:O}(A:|T.x a|<=99/100) (j:(T.carrier a).UP=(T.carrier<|F.a w).UP)(D:0<d) (hf:d+|T.x a-T.x (F.a w)|<=|T.g (F.a w) (F.c w) w|) (E:4*|T.a a (T.x w)-T.y w|<=d*ε):∃k:c6 2,Fs F T a (F.c w) k∈F.CN.image T.x/\|Fs F T a (F.c w) k-T.x w|<=ε:=by
 let H:=h.c w W;let⟨k,p,q⟩:=AR.p (g:=T.carrier a) (h:=T.carrier<|F.c w) (Mo T.x W)
 <|λs j=>let⟨z,Z,e⟩:=mi.1 j;e▸⟨OW A<|(h.W Z).1.t zA,H.S<|h.W Z⟩;rw[H.eval] at q;let u:=bb (T.g (F.a w) (F.c w) w)<|T.g a (F.c w) w;rw[aB<|T.g (F.a w) _ _,gC _ _ _ _ _ j] at u;exact⟨k,p,LO ((Y7 (by linarith:d<=|T.g a (F.c w) w|)<|AN _).t<|q.t E) D⟩
end
namespace Z0
def t (T:Z0)p a w:=((T.carrier a).l (AR.r p)<|T.x w:R)
def Lvl (T:Z0)p w:=(T.y w-sG (T.x w-p):R)
lemma k(T:Z0)(p)(a b w:E2):T.g a b w=T.t p a w-T.t p b w:=by simp[t,g,AR.l]
lemma V(T:Z0)(p)(a w:E2)(A:(T.carrier a).UP=t8):T.t p a w=p-T.x a:=by simp[t,AR.l,AR.r,AR.ax,A]
lemma z(T:Z0)(p)(a w:E2)(A:(T.carrier a).UP=uc):T.t p a w=T.x a+p-2*T.x w:=by simp only[t,AR.l,AR.r,AR.ax,A,t9,da,dg,M];ring
end Z0
section
variable{F G:Fm}
section
variable{T:Z0}
section
variable{p R S M:O}{a b w z:E2}
lemma Rf(P:|p|<=99/100)(W:Wi T w):(AR.r p).S<|T.x w:=(As _ p).t<|by linarith[W.1]
section
variable(t:|p|<=99/100)(s:Ht T a w)(J:Ht T a z)
include t s J
lemma Vc:ld (T.Lvl p z-T.Lvl p w)
  <|(T.t p a w+T.t p a z)/2*(T.x z-T.x w):=by
 let e:=AR.c (s.S s.W) (Rf t s.W) (J.S J.W)<|Rf t J.W;rwa[s.eval,J.eval,AR.e,AR.e] at e
abbrev UJ (h1:|T.t p a w|<=M*R)(h2:|T.t p a z|<=M*R):=show|T.Lvl p z-T.Lvl p w|<=GR*(M*R)*|_|by apply (Vc t s J).q.2.t<|Y7 (Y6 zP Gp.le)<|zG
end
def FF:O:=10^60
def pT:=FF+1
lemma Lj:2<=pT:=by unfold pT FF;norm_num
private lemma EY:1<=pT:=by linarith only[Lj]
def NL:O:=10^210
lemma JU:1<=NL:=by norm_num[NL]
lemma pN:pT<=NL:=by norm_num[NL,pT,FF]
structure Ax(T:Z0)(p R:O)(a b c w:E2):Prop where
 first:|T.t p a w|<=pT*R
 scn:|T.t p b w|<=pT*R
 g:R<=pT*|T.g a b w|
 d:R<=pT*|T.g a c w|
 s:R<=pT*|T.g b c w|
 top:(T.carrier a).UP=t8∨(T.carrier b).UP=t8
structure AG(F:Fm)(T:Z0)(p R:O):Prop where
 P:Pc F T
 m:|p|<=99/100
 pos:0<R
 ax:∀w∈F.CN,Ax T p R (F.a w) (F.b w) (F.c w) w
lemma AG.sub(h:AG F T p R)(G:Cut F):AG G T p R:=⟨h.P.sub G.g,h.m,h.pos,λ_ W=>h.ax _<|G.u W⟩
def Ez (T:Z0)p R S a w:=(T.carrier a).UP=uc->R*S<=NL*xL R |T.t p a w|^2
structure Normal(F:Fm)(T:Z0)(p R S:O):Prop extends AG F T p R where
 s:0<S
 k:S<=1
 t:∀w∈F.CN,Ez T p R S (F.a w) w/\Ez T p R S (F.b w) w/\Ez T p R S (F.c w) w
 d:∀w∈F.CN,∀z∈F.CN,|T.x z-T.x w|<=NL*S/\|T.Lvl p z-T.Lvl p w|<=NL*R*S
abbrev Normal.sub (h:Normal F T p R S)(G:Cut F):Normal G T p R S:=⟨h.toAG.sub G,h.s,h.k,λw W=>h.t w<|G.u W,λ_ W _ Z=>h.d _ (G.u W) _<|G.u Z⟩
abbrev Dn.n{δ}(h:Dn F δ)(hδ:0<δ)(hp:0<#F.Pn):=kT.1<|(uw (α:=O)).1<|Lo zG h
lemma AG.B(h:AG F T p R)(n:F.CN.Nonempty):R<=NL*2:=let⟨w,W⟩:=n;(((h.ax w W).g).t<|Y7 pN<|AN _).t (Y6 ((λA B=>by let x:=AR.f<|A.S A.W;let y:=AR.f<|B.S B.W;unfold IS at x y;exact(As ..).t zD) (h.P.a w W)<|h.P.b w W)<|zo.t JU)
def Lz η K:=∃(G:Fm)(T:Z0)(p R S:O),K<#G.Pn/\Dn G η/\Normal G T p R S
end
section
variable{p R M:O}{a b w z:E2}
lemma xW(W:Wi T w)(Z:Wi T z):|T.x z-T.x w|<=1:=(by grind[W.1,Z.1])
structure rO(F:Fm)(T:Z0)(p R:O):Prop extends AG F T p R where
 s:SG F T t8 t8 uc
 W:∀w∈F.CN,∀z∈F.CN,R<=|T.x (F.a w)-T.x (F.b z)|
abbrev rO.sub (h:rO F T p R)(G:Cut F):rO G T p R:=⟨h.toAG.sub G,h.s.sub G.g,λ_ w _ z=>h.W _ (G.u w) _<|G.u z⟩
namespace Z0
def A (T:Z0)p a w:=(T.a a (T.x w)-sG (T.x w-p):O)
end Z0
lemma aJ(h:Ht T a w)(p):T.A p a w=T.Lvl p w:=by rw[Z0.A,Z0.a,Z0.Lvl,h.eval]
structure SW(T:Z0)(p R:O)(a:E2):Prop where
 H:|T.x a|<=99/100
 UP:(T.carrier a).UP=t8
 Sl:|p-T.x a|<=pT*R
lemma rO.k(h:rO F T p R)(W:w∈F.CN):SW T p R<|F.a w:=by let H:=(h.ax _ W).first;let b:=h.s.first _ W;rw[T.V _ _ _<|b] at H;use (h.P.a _ W).H,b
lemma rO.V(h:rO F T p R)(W:w∈F.CN):SW T p R<|F.b w:=by let H:=(h.ax _ W).scn;let a:=h.s.scn _ W;rw[T.V _ _ _<|a] at H;use (h.P.b _ W).H,a
abbrev SW.s (h:SW T p R a)(hw:Wi T w):=OW h.H<|hw.1.t zA
abbrev SW.l (h:SW T p R a)P (W:Wi T w)(Z:Wi T z):=(let e:=(AR.o h.UP (h.s W) (Rf P W) (h.s Z)<|Rf P Z).2;by rw[AR.e,AR.e,Z0.M,aB<|T.x a] at e;apply e.t;rw[ma GR pT R];exact Y7 (Y6 h.Sl Gp.le)<|zG:|T.A p a z-T.A p a w|<=GR*pT*R*|T.x z-T.x w|)
end
section
variable{p R:O}{w:E2}
def wd (F:Fm)(T:Z0)p R w:=(xL R |T.t p (F.c w) w|:O)
lemma wP(r:0<R):0<wd F T p R w:=r.te (LX ..)
end
variable{t:O}{w:E2} in
lemma ik(F)(P:E2->Prop)(D:Dn F t):∃G:Cut F,Dn G (t/2)/\((∀w∈G.CN,P w)\/∀w∈G.CN,¬P w):=by
 let⟨G,c,d,hc⟩:=Cs F (λw=>decide<|P w) D;use G;cases c;·aesop
 ·aesop
lemma Ov{x y z C}(h:Gu C (x*y) z)(Y:0<y):Gu C x<|z*y⁻¹:=by
 rw[<-dm];constructor
 ·rw[<-mD,LI Y];exact h.1
 ·grind[DI Y,ma,h.2]
section
variable{a b w:E2}
def gZ (F:Fm)(T:Z0)w:=|T.g (F.a w) (F.b w) w|
lemma gz(g:SF G F)(T):gZ G T=gZ F T:=by grind[gZ,g.a,g.b]
lemma gF(F)(T):gZ F.f T=gZ F T:=by funext w;change|T.g _ _ w|=_;rw[gw,gy];rfl
end
section
def SH:=10^8*NL
def rH:R:=1/(8*SH)
def J:=rH/8
def GB:=100*SH^2
def aP:=1/(8*SH*NL)
lemma eR:0<SH:=by norm_num[SH,NL]
lemma Ho:1<=SH:=by norm_num[SH,NL]
lemma Eh:0<rH:=by norm_num[rH,SH,NL]
lemma SK:0<J:=Dp Eh zB
lemma VK:J<=1:=by norm_num[J,rH,SH,NL]
def A (b s:R):R:=s/(b+s)
variable{b s t u v:O}
lemma VY(hs:0<b+s)(ht:0<b+t):A b t-A b s=b*(t-s)/((b+s)*(b+t)):=by grind[A]
lemma Ro{D}(hd:0<D):A (b/D) (s/D)=A b s:=by grind[A]
structure Cv where
 b:R
 Y:R->R
 d:R->R
 org:R
 c:0<=b/\b<=SH
 Vp:|org|<=J
 lo:1<=b+d 0
 H:∀u,|u|<=rH->HA Y (d u) u
 PI:∀u v,|u|<=rH->|v|<=rH->|d v-d u|<=SH*|v-u|
namespace Cv
variable(C:Cv)
def X u:=C.org+C.b*u+(C.Y u-C.Y 0)
def r u:=A C.b<|C.d u
include C in
lemma zero:|(0:R)|<=rH:=by rw[Az];exact Eh.le
end Cv
end
variable{b s t x y u v:O}
namespace Cv
variable(C:Cv)
section
variable(S:|u|<=rH)
include S
lemma l:1/2<=C.b+C.d u:=by let e:=C.PI 0 u C.zero S;have:=Ho;have p:=Y6 S<|zo.t Ho;rw[Sz] at e;unfold rH at p;grind[C.lo]
lemma SP:0<C.b+C.d u:=Lo zB<|C.l S
lemma B:|C.r u|<=4*SH:=by rw[r,A,av,af<|C.SP S,DI<|C.SP S];grind[C.l S,Lu (C.SP S).le Ho,C.c,Y6 (C.l S)<|zo.t Ho]
end
section
variable(J:|u|<=rH)(j:|v|<=rH)
include J j
abbrev S:=show∃t,|t|<=rH/\|t-u|<=|v-u|/\_=C.d t*(v-u)/\C.X v-C.X u=(C.b+C.d t)*(v-u) from let s{w:R}(W:w∈qL u v):|w|<=rH/\|w-u|<=|v-u|:=by grind[qK]
 let⟨t,h,e⟩:=vt C.Y C.d u v<|λz Z=>C.H z (s Z).1;let⟨T,H⟩:=s h;⟨t,T,H,e,by grind[X]⟩
lemma z:|v-u|<=2*|C.X v-C.X u|:=by let⟨t,T,_,_,e⟩:=C.S J j;rw[e,Am,af<|C.SP T];grind[Y7 (C.l T)<|AN<|v-u]
lemma M(l:u<=v):(v-u)/2<=C.X v-C.X u:=let⟨t,T,_,_,e⟩:=C.S J j;xS<|Y7 (C.l T)<|sub_nonneg.2 l
end
lemma i(h:|x|<=1):∃u,|u|<=rH/\C.X u=J*x:=by let p:=Eh.le;let U:|-rH|<=rH:=zP;let c:f8 C.Y<|qJ (-rH)<|rH:=λu U=>(C.H u<|f0.2 U).continuousAt.continuousWithinAt;let m:=C.M U C.zero zP;let n:=C.M zP (by rw[bF p]) p;rw[(by simp[X]:C.X 0=C.org)] at m n;let⟨hl,hh⟩:=f0.1 (show|J*x|<=J by rw[Am,af SK];exact mO SK.le h);let⟨hl',hh'⟩:=f0.1 C.Vp;let⟨u,hu',he⟩:=f9 zG (by unfold X;fun_prop:ContinuousOn C.X _) (show J*x∈qJ (C.X<|-rH) (C.X<|rH) by unfold J at*;grind);grind
def p (x:R):R:=if hx:|x|<=1 then(C.i hx).choose else 0
def g (x:R):R:=C.Y (C.p x)/J
def tan (x:R):R:=C.r<|C.p x
variable(S:|x|<=1)
include S
lemma m:|C.p x|<=rH/\C.X (C.p x)=J*x:=by rw[p];grind
lemma w(U:|u|<=rH)(he:C.X u=J*x):C.p x=u:=by let⟨b,hq⟩:=C.m S;grind[C.z U b]
lemma k(H:|y|<=1)(U:|u|<=rH)(h:|u-C.p x|<=|C.p y-C.p x|):|C.r u-C.tan x|<=GB*|y-x|:=by let⟨X,E⟩:=C.m S;let⟨Y,e⟩:=C.m H;let J:=C.z X Y;rw[E,e,<-mb,Am,af SK] at J;let A:=C.SP X;let B:=C.SP U;rw[tan,r,r,VY A B,av,af<|Mp A B,DI<|Mp A B,Am,bF C.c.1];apply(Ml C.c.2 (C.PI _ _ X U) zG<|zo.t Ho).t;let w:=h.t<|J.t<|Y6 (ML (AN _) VK) zA;unfold GB;linarith[Y6 (Ml (C.l X) (C.l U) zB zG)<|show 0<=100*SH^2*|y-x|by bound,Y6 w<|Sn SH,mn (Sn SH)<|AN<|y-x]
lemma o(h:|y|<=1):|C.g y-C.g x-C.tan x*(y-x)|<=GB*(y-x)^2:=by let⟨X,E⟩:=C.m S;let⟨Y,e⟩:=C.m h;let⟨u,U,H,v,w⟩:=C.S X Y;rw[show C.g y-C.g x=C.r u*(y-x) by unfold g r A;rw[<-Sd,eQ SK.a9,v];grind[C.SP U],<-sm,Am,<-sQ<|y-x,sq,<-ma];exact Y7 (C.k S h U H)<|AN _
end Cv
end
variable{x y z p:O}
def br x:=(3*x/t4 (1-x^2)^5:O)
abbrev en X Y:=(let⟨z,Z,e⟩:=vt B br x y<|λz Z=>(by let X:=IS.B X Y Z;let p:=X.s;unfold B br;simp;convert! ((((((gH z).fun_pow 2).const_sub 1).sqrt zP).fun_pow 3).inv zR) using 1;grind);by rw[e,Am];exact Y7 ((λX=>by let hl:=pW zG X.v 5;let p:=X.s;unfold br;rw[av,af (zG:0<t4 (1-z^2)^5),DI zG,Am,af zG];unfold IS at X;linarith)<|X.B Y Z)<|zG:|B y-B x|<=10^8*|y-x|)
namespace AR
def W (g:AR)p x:=Sl (g.ax x)-Sl (x-p)
end AR
end
section
variable{x y z p S:O}{a:E2}
namespace AR
variable{g:AR}
lemma q(G:g.UP=t8)(h:g.S x)(H:g.S y)(P:(r p).S x)(q:(r p).S y):|g.W p y-g.W p x|<=10^8*|p-g.a| *|y-x|:=let f:=λt=>Sl (t-g.a)-Sl (t-p);let d:=λt=>B (t-g.a)-B (t-p);let e (z)(j:z∈qL x y):=((Dr<|IS.A h H j).a7 z g.a).sub<|(Dr<|IS.A P q j).a7 z p;let⟨z,j,Q⟩:=vt f d x y e;let b:=en (IS.A P q j)<|IS.A h H j;by change|d z|<=10^8*|z-g.a-(z-p)|at b;rw[show z-g.a-(z-p)=p-g.a by ring] at b;simp[W,ax,G];rw[Q,Am];exact zG
lemma b(h:g.S x)(H:g.S y)(P:(r p).S x)(q:(r p).S y):|g.W p y-g.W p x|<=2*GR*|y-x|:=by let a:=(KZ (f H)<|f h).B.2;let b:=(KZ (f q)<|f P).B.2;rw[λ(g:AR) x y=>(by grind[ax]:|g.ax y-g.ax x|=|y-x|)] at a b;grind[W,t]
end AR
lemma OL(hp:|p|<=99/100)(hx:|x|<=1/200):(AR.r p).S x:=(As x p).t zD
end
section
open FR
variable{B s t:O}{a b w z:E2}
lemma Oq(hs:|s|<=SH/4):|A SH s|<=1/3:=by have b:=eR;let p:0<SH+s:=zP;rw[A,av,af p,DI p];grind
def Z4 (s:R):Prop:=|s|<=SH/4\/0<=s
lemma Z4.lo(h:Z4 s):0<SH+s:=by unfold Z4 at h;grind[eR]
abbrev Z4.bd (h:Z4 s):|A SH s|<=1:=by rw[A,av,af h.lo,DI h.lo];unfold Z4 at h;grind[eR]
lemma PP(p:|s|<=SH/4)(P:Z4 t)(g:1<=NL*|s-t|):aP<=|A SH s-A SH t|:=by
 let h:=Z4.lo<|xw p;let H:=P.lo;have b:=eR;have m:=JU;rcases Lt t SH with u|u;·rw[aP,VY H h,av,af<|Mp H h,Am,af b,DD zG<|zG];linarith[Ml (show SH+t<=2*SH by linarith[u]) (show SH+s<=2*SH by grind) zG zP,Y6 g<|Sn SH,Sn SH]
 ·apply(show aP<=1/6 by norm_num[aP,SH,NL]).t;apply Ln _<|gP _;linarith[show 1/2<=A SH t by rw[A,LI H];linarith,(f0.1<|Oq p).2]
structure Ch where
 T:Z0
 p:O
 R:O
 S:O
 σ:O
 o:E2
 f:|p|<=99/100
 pos:0<R
 k:0<S
 u:S<=1
 W:|σ|=1
namespace Ch
variable(C:Ch)
def P w:=((C.T.x w-C.T.x C.o)/C.S:O)
def Q w:=(C.σ*(C.T.Lvl C.p w-C.T.Lvl C.p C.o)/(C.R*C.S):O)
def U w:=(SH*C.P w+C.Q w:O)
def loc w:=(C.U w/J,C.Q w/J)
def raw a w:=(C.σ*(C.T.carrier a).W C.p (C.T.x w)/C.R:O)
def tan a w:=(A SH<|C.raw a w:O)
lemma σSq:C.σ^2=1:=by grind[C.W,dC]
lemma m:Ij C.loc:=by intro w z e;have:=SK.a9;have:=eR.a9;have:=C.k.a9;have:=(Mp C.pos C.k).a9;have:=C.σSq;apply C.T.i<;>grind[loc,U,P,Q,Z0.Lvl]
abbrev v (h:Ht ..):=(by rw[raw,av,af C.pos,Y8 _ C.pos.a9,Am,C.W,om];exact(AR.V (h.S h.W)<|Rf C.f h.W).B:|C.T.t C.p a w|<=|C.raw a w| *C.R/\|C.raw a w| *C.R<=GR*|C.T.t C.p a w|)
lemma q(h:Ht C.T a w)(t:|C.T.t C.p a w|<=pT*C.R):|C.raw a w|<=SH/4:=by apply lu _ C.pos;unfold SH;let T:=(C.v h).2.t<|Y6 (t.t<|Y7 pN C.pos.le) Gp.le;unfold GR at T;linarith[T,mn (zo.t JU) C.pos.le]
abbrev d (A B:Ht ..)(g:C.R<=pT*|C.T.g a b w|):=(by rw[raw,raw,<-Sd,<-mb,av,af C.pos,Am,C.W,om,AR.W,AR.W,Sb,<-mD,LI C.pos,om];exact (g.t<|Y7 pN<|AN _).t<|Y6 (AR.V (A.S A.W)<|B.S B.W).B.1<|zo.t JU:1<=NL*|C.raw a w-C.raw b w|)
structure Ac(a w:E2):Prop where
 h:Ht C.T a w
 n:Ez C.T C.p C.R C.S a w
 c:Z4<|C.raw a w
end Ch
end
section
variable{M u v:O}{a w z:E2}
namespace Ch
variable(C:Ch)
def D a w:=(xL C.R |C.T.t C.p a w|/C.R:O)
def AX a w u:=(C.T.x w+C.S/C.D a w*u:O)
def e a x:=(C.σ*((C.T.carrier a).eval x-sG (x-C.p)-C.T.Lvl C.p C.o)/(C.R*C.S):O)
def F a w u:=(C.e a<|C.AX a w u:O)
def t a w u:=(C.σ*(C.T.carrier a).W C.p (C.AX a w u)/(C.R*C.D a w):O)
lemma YQ(a w):1<=C.D a w:=by simp[D,LI C.pos]
lemma V(a w):0<C.D a w:=gr.te<|C.YQ a w
abbrev K a w:=show C.R*C.D a w=xL C.R |C.T.t C.p a w|from MD _ C.pos.a9
lemma g(h:Ht C.T a w)(U:|u|<=rH):|C.AX a w u|<=1/200:=by
 let p:=C.V a w;let e:rH<=1/1000:=by norm_num[rH,SH,NL]
 apply(Aa ..).t;linarith[h.W.1,show|C.S/C.D a w*u|<=rH by rw[Am,af<|Dp C.k p];exact(ML zG<|by grind[DI p,om,u,YQ]).t U,e]
lemma i(a w):C.AX a w 0=C.T.x w:=by simp[AX]
abbrev j (h:Ht ..)(U:C.AX a w u=C.T.x z):=(by rw[F,U,e,h.eval];rfl:C.F a w u=C.Q z)
lemma b(U:C.AX a w u=C.T.x z):C.t a w u=C.raw a z/C.D a w:=by rw[t,U,raw,div_div]
lemma jY(h:Ht C.T a w)(U:|u|<=rH):HA (C.F a w) (C.t a w u) u:=by
 let x:=C.g h U;unfold F e t AR.W;let hs:=C.k;convert! ((((((AR.D<|OW h.H x).sub
 <|AR.D<|OL C.f x).sub_const<|C.T.Lvl C.p C.o).const_mul C.σ).div_const<|C.R*C.S).comp u<|((gH u).const_mul<|C.S/C.D a w).const_add<|C.T.x w) using 1;all_goals simp[cD]
 grind
lemma l(h:Ht C.T a w)(f:Ez C.T C.p C.R C.S a w)(U:|u|<=rH)(W:|v|<=rH):|C.t a w v-C.t a w u|<=SH*|v-u|:=by
 let r:=C.pos;let s:=C.k;let d:=C.V a w;let e:=by
  let x:=C.AX a w u;let y:=C.AX a w v;let X:=g C h U;let Y:=g C h W;let D:=C.D a w;let d:=C.YQ a w;let e:=C.K a w;let p:=OW h.H X;let P:=OW h.H Y;let q:=OL C.f X;let Q:=OL C.f Y;cases U:(C.T.carrier a).UP
  ·let V:=f U;rw[<-e] at V;let H:C.S<=NL*C.R*D^2:=zg;let m:=zo.t JU;apply(Ml (AR.b p P q Q) H s.le<|by let:=Gp;positivity).t;change _<=SH*C.R*D^2*|y-x|;unfold SH GR;linarith only[mn (mn (mn m r.le)<|Sn D)<|AN<|y-x]
  ·let V:|C.p-C.T.x a|<=C.R*D:=by grind[C.T.V _ _ _ U]
   let l:=AR.q U p P q Q;rw[Z0.M] at l;let hh':C.R*D<=NL*C.R*D^2:=by linarith only[Y7 JU<|show 0<=C.R*D^2 by positivity,Y6 (Y7 d (gr.te d).le) r.le]
   apply(mO (AN _) C.u).t;apply l.t;apply Y7 _<|AN _;change _<=SH*C.R*D^2;unfold SH;grind
 rw[show C.AX a w v-C.AX a w u=C.S/C.D a w*(v-u) by unfold AX;ring,Am _,af<|Dp s d] at e;rw[t,t,<-Sd,<-mb,av,af<|Mp r d,Am,C.W,om,DI<|Mp r d];apply lu _ s;apply e.t;field_simp;exact LR
structure Sma(w:E2):Prop where
 H:|C.U w|<=J
 r:|C.Q w|<=J
lemma YR(h:C.Sma w):|(C.loc w).1|<=1:=by let p:=SK;change|C.U w/J|<=1;rw[av,af p,DI p,om];exact h.H
lemma Ac.Lo{C:Ch}(h:C.Ac a w):C.D a w<=SH+C.raw a w:=by
 apply(show C.D a w<=xL 1 |C.raw a w|from by apply LO _ C.pos;rw[C.K,mul_max_of_nonneg _ _ C.pos.le,mo,mc C.R];exact max_le_max LR (C.v h.h).1).t;let hb:4<=SH:=(by norm_num[SH,NL]);rcases h.c with u|u;·grind
 ·grind
lemma Ac.d{C:Ch}(h:C.Ac a w):0<1+C.raw a w/SH:=by have:=h.c.lo;have:=eR;field_simp;linarith
def y (a w:E2)(h:C.Ac a w)(j:C.Sma w):Cv where
 b:=SH/C.D a w;Y:=C.F a w;d:=C.t a w;org:=C.U w;c:=⟨(Dp eR<|C.V a w).le,gS eR.le<|C.YQ a w⟩;Vp:=j.H
 lo:=(by rw[C.b<|C.i a w,<-gR,LI<|C.V a w,om];exact h.Lo);H:=λ_ u=>C.jY h.h u;PI:=λ_ _ u v=>C.l h.h h.n u v
lemma Ac.l{C:Ch}(h:C.Ac a w):-SH*C.R/4<=C.σ*C.T.t C.p a w:=by obtain⟨k,K,_,E⟩:=AR.V (h.h.S h.h.W)<|Rf C.f h.h.W;apply LO _<|zL.te K;have v:=Y7 (show-(SH/4)<=C.raw a w by rcases h.c with b|b<;>grind[eR]) C.pos.le;rw[AR.t] at E;rw[raw,Y8 _ C.pos.a9,AR.W,E] at v;unfold Z0.t;linarith only[v,Y7 K (Mp eR C.pos).le]
variable(h:C.Ac a w)(S:C.Sma w)
include h S
lemma B(u):(C.y a w h S).X u=SH*((C.AX a w u-C.T.x C.o)/C.S)+C.F a w u:=by change C.U w+SH/C.D a w*u+(C.F a w u-C.F a w 0)=_;grind[C.j,U,P,AX,C.j h.h<|C.i a w,C.k]
abbrev jU (j:C.Ac a z)(l:C.Sma z):=by
 let k:=J;let r:=C.pos;let v:=C.k;let q:|C.Q z-C.Q w|<=2*k:=(As ..).t (by grind[l.r,S.r]);let p:SH*|C.P z-C.P w|<=4*k:=by rw[<-af eR,<-Am];grind[S.H,l.H,U]
 rw[P,P,<-Sd,Sb,av,af v,<-mD,DI v] at p;rw[Q,Q,<-Sd,<-mb,Sb,av,af<|Mp r v,Am,C.W,om,DI<|Mp r v] at q;let u:=C.D a w*(C.T.x z-C.T.x w)/C.S;let d:=C.V a w;let H:|u|<=rH:=by
  rw[show rH=8*k by unfold k J;ring];unfold u;rw[av,af v,DI v,Am,af d];apply LO _ r;rw[<-ma,C.K,max_mul_of_nonneg _ _<|AN _];let V:=Mp SK<|Mp r v;let B:=C.T.t C.p a;have E:|B w|<=2*|(B w+B z)/2|+SH*C.R/4:=by have x:=h.l;have y:=j.l;unfold B;rcases (abs_eq zo).1 C.W with e|e<;>rw[e] at x y<;>grind
  have I:=Y6 p r.le;exact c0 (by linarith only[I,V,Y6 (Y7 Ho<|AN<|C.T.x z-C.T.x w) r.le])
  <|by linarith only[Y7 E<|AN<|C.T.x z-C.T.x w,(Vc C.f h.h j.h).q.1,I,q,V]
 have e:C.AX a w u=C.T.x z:=by unfold AX u;grind
 have g:=C.j j.h e;exact (by rw[Cv.g,Cv.tan,(C.y a w h S).w (C.YR l) H (by rw[C.B h S u,e,g];exact (MD _ SK.a9).s)];exact⟨cA (·/J) g,by change A (SH/C.D a w) (C.t a w u)=_;rw[C.b e,Ro<|C.V a w];rfl⟩:(C.y a w h S).g (C.loc z).1=(C.loc z).2/\(C.y a w h S).tan (C.loc z).1=C.tan a z)
lemma G{x}(X:|x|<=1):∃z:E2,C.loc z=(x,(C.y a w h S).g x)/\vE z a=1:=by
 let g:=C.y a w h S;let u:=g.p x;let t:=C.AX a w u;let z:=C.T.pt t<|(C.T.carrier a).eval t;let e:=g.m X;let T:=C.g h.h e.1;let H:C.T.x z=t:=Z0.P ..;let q:C.Q z=C.F a w u:=by unfold Q Z0.Lvl;rw[H,(Z0.n ..)];rfl
 refine⟨z,?_,C.T.q a<|OW h.h.H T⟩;rw[loc,show C.U z=g.X u by rw[U,P,q,H];exact(C.B h S u).s,e.2,uD _ SK.a9,q];rfl
end Ch
end
section
open FR
variable{F G:Fm}
section
variable{T:Z0}
section
variable{p R S:O}{a w:E2}
abbrev Pc.P (h:Pc F T)W r:=(by
 fin_cases r;·exact h.a w W
 ·exact h.b w W
 ·exact h.c w W:Ht T (AH F r w) w)
structure Y0(F:Fm)(C:Ch):Prop where
 n:Normal F C.T C.p C.R C.S
 l:∀w∈F.CN,0<=C.raw (F.c w) w
namespace Y0
variable{C:Ch}(h:Y0 F C)
include h
abbrev sub (G:Cut F):Y0 G C:=⟨h.n.sub G,λ_ W=>h.l _<|G.u W⟩
abbrev first hw:=C.q (h.n.P.a w hw)<|(h.n.ax w hw).first
abbrev scn hw:=C.q (h.n.P.b w hw)<|(h.n.ax w hw).scn
abbrev A W r:=show C.Ac _ w by
 use h.n.P.P W r,(by
  fin_cases r;·exact(h.n.t w W).1
  ·exact(h.n.t w W).2.1
  ·exact(h.n.t w W).2.2),?_;fin_cases r;·exact xw<|h.first W
 ·exact xw<|h.scn W
 ·exact xt<|h.l w W
lemma bd(W:w∈F.CN)(r):|C.tan (AH F r w) w|<=1:=(h.A W r).c.bd
abbrev o W r s (hne:r≠s):=(by
 let H:=h.n.P.a w W;let B:=h.n.P.b w W;let c:=h.n.P.c w W;let a:=PP (h.first W) (xw<|h.scn W)
 <|C.d H B<|(h.n.ax w W).g;let A:=PP (h.first W) (xt<|h.l w W)
 <|C.d H c<|(h.n.ax w W).d;let b:=PP (h.scn W) (xt<|h.l w W)
 <|C.d B c<|(h.n.ax w W).s;fin_cases r<;>fin_cases s;·grind
 ·exact a
 ·exact A
 ·rwa[aB]
 ·grind
 ·exact b
 ·rwa[aB]
 ·rwa[aB]
 ·grind:aP<=|C.tan (AH F r w) w-C.tan (AH F s w) w|)
end Y0
end
variable{x y:O}{w z:E2}{C:Ch}
def Cw:R:=1/(10^225)^2
private def El:=⌊2*NL/Cw⌋₊+1
private def Hd (x:R):c6 El:=⟨min ⌊(x+NL)/Cw⌋₊ ⌊2*NL/Cw⌋₊,nS<|ml _ _⟩
private lemma YU(X:|x|<=NL):((Hd x).1:R)*Cw<=x+NL/\x+NL<(((Hd x).1:R)+1)*Cw:=by
 let p:0<Cw:=by norm_num[Cw]
 let⟨hl,hh⟩:=f0.1 X;have e:(Hd x).1=⌊(x+NL)/Cw⌋₊:=min_eq_left zG;rw[e,<-LI p,<-Di p];exact⟨uf<|dN zD p.le,Nat.lt_floor_add_one _⟩
private lemma NU(X:|x|<=NL)(Y:|y|<=NL)(e:Hd x=Hd y):|x-y|<=Cw:=by let⟨l,h⟩:=YU X;rw[e] at l h;let⟨hl',hh'⟩:=YU Y;grind
abbrev Y0.P (h:Y0 F C)o W:=(by rw[Ch.P,av,af C.k,DI C.k];exact(h.n.d _ o _ W).1:|C.P w|<=NL)
abbrev Y0.q (h:Y0 F C)o W:=(by let a:=Mp C.pos C.k;rw[Ch.Q,av,af a,DI a,Am,C.W,om,<-ma];exact(h.n.d _ o _ W).2:|C.Q w|<=NL)
structure Pe(F:Fm)(C:Ch):Prop extends Y0 F C where
 d:C.o∈F.CN
 S:∀w∈F.CN,C.Sma w
 t:∀w∈F.CN,∀z∈F.CN,∀r s:F3,r≠s->aP/2<=|C.tan (AH F r w) w-C.tan (AH F s z) z|
private abbrev CS:=c6 El×c6 El×(F3->c6 El)
private instance:dk<|c6 El:=⟨⟨0,uP _⟩⟩
private def aW (F:Fm)(C:Ch)(w:E2):CS:=(Hd<|C.P w,Hd<|C.Q w,λr=>Hd<|C.tan (AH F r w) w)
end
variable{x:O}{w z:E2}{C:Ch} in
set_option maxHeartbeats 1100000 in
lemma Qb(Q)(v:0<Q):∃L:R,0<L/\∀{F:Fm}{T:Z0}{p R S:O},Normal F T p R S->Dn F Q->0<#F.Pn->∃(G:Cut F)(D:Ch),Dn G L/\Pe G D:=by
 let c:0<(qh<|CS:R):=zR;let p:=Dp (show 0<Q/2 from zG) c;refine⟨_,p,λ{F T t R S}h D K=>?_⟩;let f w:=(T.carrier<|F.c w).W t<|T.x w;let⟨G,d,K'⟩:=ik F (λw=>0<=f w) D;obtain⟨s,m,j⟩:∃s:O,|s|=1/\∀w∈G.CN,0<= s*f w:=by
  rcases K' with i|i;·exact⟨1,by simp,λw W=>by simpa using i w W⟩
  exact⟨-1,by simp,λw W=>by simp;grind⟩
 let⟨o,q⟩:=d.n zP K;let C:Ch:=⟨T,t,R,S,s,o,h.m,h.pos,h.s,h.k,m⟩;have h:Y0 G C:=⟨h.sub G,λw W=>dN (j w W) h.pos.le⟩;let⟨A,_,l,V⟩:=Cs G (aW G C) d;let⟨z,Z⟩:=l.n p K;let L:Ch:={C with o:=z};refine⟨G.e A,L,l,?_⟩;let X:=h.sub A;refine⟨⟨X.n,X.l⟩,Z,?_,?_⟩
 ·intro w W;let V:=(V w W).t (V z Z).s;have B:=NU (h.P q<|A.u W) (h.P q<|A.u Z)<|cA pY V;have D:=NU (h.q q<|A.u W) (h.q q<|A.u Z)<|cA (λq=>q.2.1) V;rw[<-show L.P w=C.P w-C.P z by unfold Ch.P L;ring] at B;rw[<-show L.Q w=C.Q w-C.Q z by unfold Ch.Q L;ring] at D;refine⟨(Aa ..).t ?_,D.t<|by norm_num[SH,Cw,J,rH,NL]⟩;rw[Am,af eR];exact(aA (Y6 B eR.le) D).t<|by norm_num[SH,Cw,J,rH,NL]
 ·intro w W u U r s n;let P:=A.u W;let c:=NU ((h.bd (A.u U) s).t JU) ((h.bd P s).t JU)<|cA (λq=>q.2.2 s)<|(V u U).t (V w W).s;change aP/2<=|C.tan (AH G r w) w-C.tan (AH G s u) u|;have l:Cw<=aP/2:=by norm_num[Cw,aP,SH,NL]
  grind[h.o P r s n]
variable{L α:O}{a b w z:E2}{C:Ch}
def Ud (F:Fm):=F.Pn.filter λa=>∃w∈F.CN,∃r:F3,AH F r w=a
lemma VG(F)(W:w∈F.CN)(r):AH F r w∈Ud F:=mf.2 ⟨(by
 let⟨a,b,c,_⟩:=F.K w W;fin_cases r;·exact a
 ·exact b
 ·exact c),w,W,r,rfl⟩
lemma Pe.r(h:Pe F C)(u:a∈Ud F):∃g:Cv,(∀w∈F.CN,∀r:F3,AH F r w=a->g.g (C.loc w).1=(C.loc w).2/\g.tan (C.loc w).1=C.tan a w)/\∀x:R,|x|<=1->∃z,C.loc z=(x,g.g x)/\vE z a=1:=by
 obtain⟨_,w,T,r,rfl⟩:=mf.1 u;let t:=h.A T r;let S:=h.S w T;use C.y _ _ t S,?_,?_
 ·intro z J s j;let K:=h.A J s;rw[j] at K;exact C.jU t S K<|h.S z J
 ·exact λ_ hx=>C.G t S hx
structure dY(C:Ch)(P:Gh F L α):Prop where
 p:Pe F C
 l:P.loc=C.loc
 t:∀w∈F.CN,∀r:F3,P.Sl (AH F r w) (P.loc w).1=C.tan (AH F r w) w
abbrev Pe.y (h:Pe F C):=(by let:dk _:=⟨C.y _ _ (h.A h.d 0)<|h.S _ h.d⟩;choose! g hg using λa A=>h.r (a:=a) A;let e (w)(hw:w∈F.CN)(r:F3):=(hg _<|VG F hw r).1 w hw r rfl;exact⟨({
  k:=by norm_num[GB,SH,NL]
  pos:=by norm_num[aP,SH,NL]
  Uf:=by norm_num[aP,SH,NL]
  m:=Ud F
  JG:=fu ..
  loc:=C.loc
  Jm:=C.m.injOn
  W:=λ_ hw=>C.YR<|h.S _ hw
  l:=λa=>(g a).g
  Sl:=λa=>(g a).tan
  LH:=λ{z}hz=>by let p:=SK;change|C.Q z/J|<=_;rw[av,af p,DI p];apply(h.S _ hz).r.t;exact Lu p.le<|by norm_num[GB,SH,NL]
  sB:=λa _ _ X=>let C:=g a;(C.B (C.m X).1).t<|by norm_num[GB,SH,NL]
  JR:=λa _ _ _ X Y=>(g a).k X Y ((g a).m Y).1 LR
  f:=λa _ _ _ X Y=>(g a).o X Y
  tH:=λw hw r=>⟨VG F hw r,(e w hw r).1⟩
  tN:=λw hw z Z r s H=>xS<|h.t w hw z Z r s H
  KV:=λa A b B=>λn S p=>by
   choose! q hq using λx X=>(hg a A).2 x (p x X).1;let B (x)(X:x∈S):vE (q x) b=1:=by let⟨z,e,u⟩:=(hg b B).2 x (p x X).1;rw[<-(p x X).2] at e;exact(C.m<|(hq x X).1.t e.s)▸u
   let t:=cd n 1<|S.image q;rwa[nc (by grind),lG<|λx X y Y e=>zP] at t}),h,rfl,ze ⟩:∃P:Gh F GB<|aP/2,dY C P)
end
section
variable{F:Fm}
section
variable{b u v:E2->E2}
structure OR(F:Fm)(b:E2->E2)(i j t:E2):Prop where
 g:i∈F.CN
 H:j∈F.CN
 ht:t∈F.CN
 l:b i=b t
 d:b j=b t
variable{i j t:E2}
lemma OR.r(h:OR F b i j t):OR F b j t i:=⟨h.H,h.ht,h.g,h.d.t h.l.s,h.l.s⟩
def Kz F b (P:E2->E2->E2->Prop):=∀i j t,OR F b i j t->P i j t∨P j t i∨P t i j
variable{P:E2->E2->E2->Prop}
def IH (F:Fm)(b u v:E2->E2)(P:E2->E2->E2->Prop)(q:E2×E2):bJ E2:=F.CN.filter λt=>∃i j,OR F b i j t/\u i=q.1/\v j=q.2/\P i j t
lemma Wl (D:Par F b u) (s:Par F b v) (o:Kz F b P){d}(E:0<d) (k:0<F.Pn.card) (L:d*(F.Pn.card:O)^2<=F.CN.card):∃q,d^3/12*(F.Pn.card:O)^2<=(IH F b u v P q).card:=by
 let Q:=F.Pn×ˢ F.Pn;let R:=row F b;let T p:=R p×ˢ R p×ˢ R p;let S:=F.Pn.biUnion T;let U (q:E2×E2)(t:E2):=((R<|b t).filter λi=>u i=q.1)×ˢ ((R<|b t).filter λj=>v j=q.2);let V (t:E2)(p:E2×E2):FS<|E2×E2×E2:={(p.1,p.2,t),(p.2,t,p.1),(t,p.1,p.2)};let W:=IH F b u v P;let B:=Q.biUnion λq=>(W q).biUnion λt=>(U q t).biUnion<|V t;let h{i j t}(a:OR F b i j t)(p:P i j t):V t (i,j)⊆B:=λ_ e=>nC.2 ⟨(u i,v j),mP.2 ⟨(D _ a.g).2.1,(s _ a.H).2.1⟩,nC.2 ⟨t,mf.2 ⟨a.ht,i,j,a,rfl,rfl,p⟩,nC.2 ⟨(i,j),mP.2 ⟨mf.2 ⟨mR.2 ⟨a.g,a.l⟩,rfl⟩,mf.2 ⟨mR.2 ⟨a.H,a.d⟩,rfl⟩⟩,e⟩⟩⟩;have g:S⊆B:=by
  intro⟨i,j,t⟩ H;let⟨p,_,x⟩:=nC.1 H;simp only[T,R,mP,mR] at x;obtain⟨⟨l,r⟩,⟨m,s⟩,n,u⟩:=x;have a:OR F b i j t:=⟨l,m,n,r.t u.s,s.t u.s⟩;rcases o i j t a with e|e|e;·exact h a e<|by simp[V]
  ·exact h a.r e<|by simp[V]
  exact h a.r.r e<|by simp[V]
 obtain⟨q,_,K⟩:=Q.aq (λq=>#(W q))<|(kT.1 k).product<|kT.1 k;have e:#S<=#Q*(#(W q)*12):=by refine (Cl g).t<|nB.t<|nv _ _ _ λi I=>nB.t ?_;refine (nv _ _ 12 ?_).t<|nM _<|K i I;intro t _;apply nB.t;apply (nv _ _ 3 (λp _=>by exact(l4 ..).t (aa (l4 ..) _|>.t (zB)))).t;rw[Pr];exact (nM _<|N.mul_le_mul (D.W _ _)<|s.W _ _).t<|by decide
 let r:S.card=∑p∈F.Pn,(R p).card^3:=by
  unfold S;rw[nd];·simp[T,ps]
  exact λp _ q _ hn=>disjoint_left.mpr<|λw B A=>hn<|(mR.mp (mP.mp B).1).2.symm.trans (mR.mp (mP.mp A).1).2
 rw[r] at e;let n:=(F.Pn.card:O);have J:=ss (s:=F.Pn) (λp _=>show (d*n)^2*(3*(#(R p):O)-2*d*n)<=(#(R p):O)^3 by nlinarith[mn (Sn<|(#(R p):O)-d*n)<|show (0:O)<=#(R p)+2*d*n by unfold n;positivity]);rw[<-MS,SD,<-MS,sK,nm,<-N.cast_sum,show∑p∈F.Pn,#(R p)=#F.CN from (Cq (f:=b)<|λz Z=>(D z Z).1).s] at J;rw[show#Q=#F.Pn*#F.Pn from Pr ..] at e;have h:∑p∈F.Pn,(#(R p):O)^3<=n*n*((#(W q):O)*12):=by unfold n;exact_mod_cast e
 refine⟨q,LO ?_<|show 0<n^2 by unfold n;positivity⟩;unfold W at h;unfold n at*;linarith only[h,J,Y6 L<|Sn<|d*F.Pn.card]
lemma QT(F)(b)(h:E2->O):Kz F b<|λi j t=>h i<=h t/\h j<=h t:=λi j t _=>zP
end
variable{u v:E2->E2}
abbrev AC (h:Par F v u)(g:E2->O){d}D p (P:Dn F d):=(by let⟨q,Q⟩:=Wl h h (QT F v g) D p P;exact⟨q.1,_,fu ..,Q,λw hw=>let⟨_,i,j,H,U,_,e,_⟩:=mf.1 hw;⟨i,H.g,U,H.l,e⟩⟩:∃(a:E2)(T:Finset E2),T⊆F.CN/\d^3/12*(F.Pn.card:O)^2<=T.card/\∀w∈T,∃z∈F.CN,u z=a/\v z=v w/\g z<=g w)
end
section
variable{F:Fm}{T:Z0}
variable{q z:E2}
private lemma bY{x y z u v:O}(Y:|x-y|<=|z-x|)(Z:|x-y|<=|z-y|) (U:|u-y|<=1/1000*|x-y|)(V:|v-z|<=1/1000*|z-x|):|z-u|<=3*|z-x|/\|z-x|/4<=|v-u|/\|v-u|<=4*|z-x|:=by grind
namespace wg
private def K (F:Fm)(T:Z0)(q:E2×E2)(m:c6 2×c6 2)(a:E2):=|T.a a (Fs F T q.1 q.2 m.1)-T.a q.1 (Fs F T q.1 q.2 m.1)|
private def l (F:Fm)(T:Z0)(q:E2×E2)(m:c6 2×c6 2)(c:E2):=|Fs F T q.1 c m.2-Fs F T q.1 q.2 m.1|
end wg
open wg
end
lemma Qa(F)(b)(x):Kz F b<|Oe x:=λi j t _=>by grind[Oe]
end RC.Ag
section
section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
lemma SF.o{G F}(h:SF G F):SF G.r F.r:=⟨h.Pn,h.CN,h.b,h.c,h.a⟩
end RC
namespace RC.Ag
section
variable{T:Z0}{p q w z:E2}
lemma Ht.M(h:Ht T p w)(H:Ht T p z)(n:w≠z):T.x w≠T.x z:=λj=>n<|T.i j<|h.eval.s.t<|(cA _ j).t H.eval
lemma Ht.G (h:Ht T p w) (H:Ht T q w) (n:p≠q) (o:vE p q≠2):0< |(T.carrier p).l (T.carrier q)<|T.x w|:=by
 apply gU.2;intro e;have c:=ek.1 e;have a:=h.s;have b:=H.s;rw[c] at a;have r:=T.l h.u;have s:=T.l H.u;have d:=T.e p q;have x:=dist_pos.2 n;have h:vE p q^2*(4-vE p q^2)=0:=by grind
 have g:4-vE p q^2=0:=(e8.1 h).au (So x).a9;exact o<|by nlinarith
variable{F G:Fm}
lemma Par.n{u v:E2->E2}(h:Par F u v) (c:F.l) (W:w∈F.CN):vE (u w) (v w)≠2:=λj=>c w W ⟨u w,(h w W).1,v w,(h w W).2.1,j,(h w W).2.2.2⟩
abbrev Par.g{u v:E2->E2}(h:Par F u v)(j:F.l)(J:Ht T (u w) w)(l:Ht T (v w) w)(hw:w∈F.CN):=J.G l (h w hw).2.2.1<|h.n j hw
end
section
variable{F G:Fm}{T:Z0}{p q w i t:E2}
structure wg (F:Fm) (T:Z0) (d:E2->O):Prop where
 P:Pc F T
 pos:∀t∈F.CN,0<d (F.b t)
 S:∀i∈F.CN,∀t∈F.CN,(T.carrier<|F.a i).UP=(T.carrier<|F.a t).UP/\(T.g (F.a i) (F.b i) i<0↔T.g (F.a t) (F.b t) t<0)
 M:∀t∈F.CN,1/1000*d (F.b t)<=|T.g (F.a t) (F.b t) t|/\ |T.g (F.a t) (F.b t) t|<=2000*d (F.b t)
 f:∀t∈F.CN,10^14*d (F.b t)<=|T.g (F.a t) (F.c t) t|
 W:∀i∈F.CN,∀t∈F.CN,F.b i=F.b t-> |T.x (F.a i)-T.x (F.a t)|<=d (F.b t)/10^10
variable{d:E2->O}
namespace wg
variable(h:wg F T d)
include h in
private lemma n (hi:i∈F.CN) (m:t∈F.CN) (M:F.b i=F.b t):1/2000*d (F.b t)*|T.x t-T.x i|<=|T.y t-T.a (F.a i) (T.x t)|/\ |T.y t-T.a (F.a i) (T.x t)|<=30000000*d (F.b t)*|T.x t-T.x i|:=by
 have S:=h.M i hi;have s:=(h.S i hi t m).2;rw[M] at S s;have J:=h.W i hi t m M;rw[<-gC T _ _ (F.b t) t (h.S _ hi _ m).1] at J;have j{a b c u:O}(S:1/1000*u<=|a|/\|a|<=2000*u) (M:1/1000*u<=|b|/\|b|<=2000*u) (hu:0<u) (hs:a<0↔b<0) (J:|c-b|<=u/10^10):1/2000*u<=|(a+c)/2|/\|(a+c)/2|<=3000*u:=by exact zP
 obtain⟨K,k⟩:=j S (h.M _ m) (h.pos _ m) s J;have L:=h.P.a _ hi;have l:=h.P.b _ m;have A:=(h.P.b _ hi).eval;rw[M] at A;have B:=(AR.c (L.S L.W) (l.S L.W) (L.S l.W)<|l.S l.W).q;rw[L.eval,A,l.eval,sZ,Sz,aB _<|T.y t] at B;refine⟨(Y7 K<|AN _).t B.1,B.2.t ?_⟩;apply Y7 _<|AN _;unfold Z0.g at k;unfold GR;linarith only[k]
include h in
lemma pt (p:i∈F.CN) (H:t∈F.CN) (b:F.b i=F.b t):∃k:c6 2,Fs F T (F.a i) (F.c t) k∈F.CN.image T.x/\ |Fs F T (F.a i) (F.c t) k-T.x t|<=1/1000*|T.x t-T.x i|:=by
 have d:=h.pos t H;refine UH h.P H (h.P.a i p).H (h.S _ p _ H).1 (Mp (by norm_num:0<(10:O)^13) d) ?_ ?_;·linarith only[h.f t H,h.W _ p _ H b,d]
 rw[aB];linarith only[(n h p H b).2,mn d.le<|AN<|T.x t-T.x i]
private def r (F:Fm)(T:Z0)(d:E2->O)(q:E2×E2)(m:Option<|c6 2×c6 2)(t:E2):Prop:=match m with |none=>F.a t=q.1 | some m=>0<K F T q m (F.a t)/\0<d (F.b t)/\0<l F T q m (F.c t)/\ Gu (10^70) (K F T q m<|F.a t) (d (F.b t)*l F T q m (F.c t))
include h in
private lemma o (q:E2×E2) (t:E2) (u:t∈IH F F.b F.a F.c (Oe T.x) q):∃m,r F T d q m t:=by
 by_cases S:F.a t=q.1;·exact⟨none,S⟩
 obtain⟨_,i,j,s,J,L,A⟩:=mf.1 u;obtain⟨k,a,B⟩:=h.pt s.g s.H<|s.l.t s.d.s;obtain⟨m,_,b⟩:=h.pt s.g s.ht s.l;rw[aB<|T.x j] at B;obtain⟨C,c,D⟩:=bY A.1 A.2 B b;obtain⟨w,E,f⟩:=mi.1 a;have H:=h.P.a t s.ht;have G:=h.P.a i s.g;have g:=h.P.b i s.g;rw[s.l] at g;have I:=gU.2<|nZ.2 (g.M (h.P.b t s.ht)<|λe=>S<|e▸J).s;have M:=(AR.o (h.S _ s.ht _ s.g).1 (H.S H.W) (G.S H.W) (H.S<|h.P.W E)<|G.S<|h.P.W E).2;rw[H.eval,f,aB _<|T.x t] at M;have P:=h.W _ s.g _ s.ht s.l;rw[aB] at P;have p:=M.t<|Ml (Y6 P Gp.le) C (AN _) (by have:=h.pos _ s.ht;have:=Gp;positivity);have Q:=h.pos _ s.ht;have V:=h.n s.g s.ht s.l;have v:=f0.1<|gW (T.a (F.a t) (Fs F T (F.a i) (F.c j) k)-T.a (F.a i) (Fs F T (F.a i) (F.c j) k))
 <|T.y t-T.a (F.a i) (T.x t);unfold GR at p;unfold Z0.a at v V;refine⟨some (k,m),?_⟩;simp only[r,K,l,Z0.a];rw[<-J,<-L];refine⟨?_,Q,?_,?_,?_⟩;·linarith only[Mp Q I,p,v,V]
 ·linarith only[c,I]
 ·linarith only[Mp Q I,p,v,V,Y6 c Q.le]
 ·linarith only[Mp Q I,p,v,V,Y6 D Q.le]
end wg
open wg
end
variable{T:Z0}{p R S:O}{a w:E2} in
lemma x(ht:S<=R)(hr:0<R):Ez T p R S a w:=by intro _;calc _<=R*R:=zG
  _<=xL R _^2:=by rw[<-sq];gcongr;simp
  _<=_:=Lu (Sn _) JU
variable{T:Z0}{p R:O}{a b w z:E2}
lemma SW.split (A:SW T p R a) (B:SW T p R b) (h:R<=|T.x a-T.x b|) (W:Wi T w) (Z:Wi T z):R*|T.x z-T.x w|<= |T.A p a z-T.A p b z|+|T.A p a w-T.A p b w|:=by have e:=(AR.o (A.UP.t B.UP.s) (A.s W) (B.s W) (A.s Z)<|B.s Z).1;unfold Z0.A Z0.a;rw[Sb,Sb];exact (Y7 h<|AN _).t<|e.t<|As _ _
end RC.Ag
namespace RC.Ag
def UU (X Y:E2->O)(a b:E2)(r:O):Prop:=0<X a/\0<Y b/\Gu 1000 (X a*Y b) r
namespace Z5
variable{u v:E2->E2}
def l (m:E2->E2->O)(x y:E2->O)a b c d:=let v:=|m a b-m a d-(m c b-m c d)|
 let u:=|x a-x c| *|y b-y d|
 u<=2*v/\v<=10^4*u
end RC.Ag.Z5
end
open Finset EuclideanGeometry
open scoped Classical
namespace RC.Ag.Z5
variable{T:Z0}{a b c d w:E2}
def h (T:Z0)(a:E2):O:=if (T.carrier a).UP then (T.carrier a).h else-(T.carrier a).h
def M T (s:gM)(a b:E2):=(if s then 0 else h T a+h T b)+2*sG (T.x a/2-T.x b/2)
private lemma W(ha:|T.x a|<=99/100)(hb:|T.x b|<=99/100):IS<|T.x a/2-T.x b/2:=by grind[IS]
lemma G (A:|T.x a|<=99/100) (B:Ht T b w) (e:(T.carrier a).UP≠(T.carrier b).UP):∃v:O,|v|=|M T uc a b|/\ |T.g a b w|^2<=4*|v-(T.a a (T.x w)-T.y w)|/\ |v-(T.a a (T.x w)-T.y w)|<=10^4*|T.g a b w|^2:=by
 let m:=(T.x a+T.x b)/2;have x:m-T.x a=-(T.x a/2-T.x b/2):=by unfold m;ring
 have y:m-T.x b=T.x a/2-T.x b/2:=by unfold m;ring
 have u:=W A B.H;have H:(T.carrier a).S m:=by rw[AR.S,Z0.M,x];exact u.neg
 have p:(T.carrier b).S m:=by rw[AR.S,Z0.M,y];exact u
 have z:(T.carrier a).l (T.carrier b) m=0:=by grind[AR.l,AR.ax,Z0.M]
 have i:|(T.carrier a).eval m-(T.carrier b).eval m|=|M T uc a b|:=by simp only[M,h,AR.eval,Z0.M,x,y,gg,t9,da];grind
 have P:=(AR.c (OW A<|B.W.1.t zA) (B.S B.W) H p).q;have d:|m-T.x w|=|T.g a b w|/2:=by rw[GO _ _ _ _ e];grind
 rw[B.eval,z,b7,av,af (zA:(0:R)<2),d] at P;refine⟨_,i,?_⟩;unfold Z0.a Z0.g;unfold Z0.g GR at P;constructor<;>linarith only[P,Sn |(T.carrier a).l (T.carrier b)<|T.x w|]
lemma e{s:gM}(h:Ht T a w)(j:Ht T b w) (u:(T.carrier a).UP=(T.carrier b).UP↔s=t8):|T.g a b w|^2<=4*|M T s a b|/\|M T s a b|<=10^4*|T.g a b w|^2:=by
 cases s
 ·obtain⟨v,t,S⟩:=G h.H j zP;rw[Z0.a,h.eval,sZ,Sz,t] at S;exact S
 have H:=W h.H j.H;rw[gE _ _ _ _<|u.2 rfl,sQ,M,gX rfl,za];have L:=t5.2<|gK 1<|Sn<|T.x a/2-T.x b/2;unfold sG;have q:=qs H.r.le;rw[bF<|mn (zA:(0:R)<=2)<|bR.2 L];constructor<;>nlinarith[H.s]
lemma k (s) (A:|T.x a|<=99/100) (B:|T.x b|<=99/100) (C:|T.x c|<=99/100) (D:|T.x d|<=99/100):l (M T s) T.x T.x a b c d:=by
 let h:=(KW (W C B) (W C D) (W A B)<|W A D).q;rw[<-Sd,<-Sd,av,av,aB<|T.x d,af (zA:(0:O)<2)] at h;have hid:M T s a b-M T s a d-(M T s c b-M T s c d)=2*(sG (T.x a/2-T.x b/2)-sG (T.x a/2-T.x d/2)-(sG (T.x c/2-T.x b/2)-sG (T.x c/2-T.x d/2))):=by simp[M];cases s<;>simp<;>ring
 unfold l;unfold GR at h;constructor<;>grind
end RC.Ag.Z5
namespace RC.Ag
variable{F G:Fm}{T:Z0}{w a₀:E2}{δ R:O}
structure Route (F:Fm) (T:Z0):Prop where
 l:F.l
 p:Pc F T
 S:∃s t u,SG F T s t u/\(s=t8∨t=t8)
 gap:∀w∈F.CN,let a:=|T.g (F.a w) (F.c w) w|;let b:=|T.g (F.b w) (F.c w) w|;let q:=gZ F T w
  q<=pT*a/\q<=pT*b/\((T.carrier<|F.a w).UP≠(T.carrier<|F.b w).UP->FF*q<=a/\FF*q<=b)
lemma Route.pos(h:Route F T)(w)(W:w∈F.CN):0<gZ F T w:=(pA F).g h.l (h.p.a w W) (h.p.b w W) W
lemma Route.sub (h:Route F T) (g:SF G F):Route G T:=by let⟨a,b,c,t,p⟩:=h.S;refine⟨g.l h.l,h.p.sub g,⟨a,b,c,t.sub g,p⟩,?_⟩;rw[gz g,g.a,g.b,g.c];exact λ_ W=>h.gap _<|g.CN W
lemma Route.f (h:Route F T):Route F.f T:=by let⟨a,b,c,t,p⟩:=h.S;refine⟨h.l,h.p.f,⟨b,a,c,t.f,p.symm⟩,?_⟩;rw[gF];intro w W;let⟨x,y,z⟩:=h.gap w W;exact⟨y,x,λn=>(z n.s).symm⟩
namespace Z5
open scoped Classical
variable{u v:E2->E2}
def f (T:Z0)(a:E2)(i:gM):=|T.x a|<=99/100/\(T.carrier a).UP=i
set_option maxHeartbeats 850000 in
lemma p (h:Par F u v) (i j:gM) (hδ:0<δ) (hp:0<F.Pn.card) (hd:Dn F δ) (ha:∀w∈F.CN,Ht T (u w) w/\(T.carrier<|u w).UP=i) (hb:∀w∈F.CN,Ht T (v w) w/\(T.carrier<|v w).UP=j):let m:=M T<|decide<|i=j
  ∃G:Cut F,∃c d,Dn G ((δ^3/12)^3/12)/\ f T c i/\f T d j/\∀w∈G.CN,let a:=u w
   let b:=v w
   let r:=|T.g a b w|
   let p:=|T.x a-T.x c| *|T.x b-T.x d|
   |m a d|+|m c d|<=2*10^4*r^2/\|m c b|<=10^4*r^2/\p<=8*10^4*r^2/\ r^2<=4*(|m a d|+|m c d|+|m c b|+10^4*p):=by intro m;let g w:=|m (u w)<|v w|;let⟨c,A,P,Q,E⟩:=AC h.f g hδ hp hd;let J:Par (F.P A P) u v:=λw hw=>h w<|P hw;let⟨d,S,Y,C,V⟩:=AC J g zR hp Q;let D:=Y.t P;let G:=F.P S D;have H:Dn G<|(δ^3/12)^3/12:=C;obtain⟨t,q⟩:=H.n (by positivity) hp;obtain⟨x,I,rfl,_⟩:=E t<|Y q;obtain⟨y,L,rfl,_⟩:=V t q;let o:=ha x I;let n:=hb y<|P L;refine⟨⟨S,D⟩,_,_,H,⟨o.1.H,o.2⟩,⟨n.1.H,n.2⟩,λw hw=>?_⟩;have hx:=ha w<|D hw;have hy:=hb w<|D hw;let⟨z,K,H,U,Z⟩:=V w hw;let⟨_,_,X,t,W⟩:=E w<|Y hw;let⟨_,_,B,R,Q⟩:=E z K;unfold g at W Q Z;rw[U,H] at Z;rw[X,t] at W;rw[B,R,H] at Q;obtain⟨hl,hu⟩:=e (s:=decide<|i=j) hx.1 hy.1 (by simp[hx.2,hy.2]);have hh:l m T.x T.x (u w) (v w) (u x)<|v y:=k _ hx.1.H hy.1.H o.1.H n.1.H;unfold l at hh;grind
end Z5
structure Na(F:Fm)(T:Z0)(a₀:E2):Prop extends Route F T where
 c:∀w∈F.CN,(T.carrier a₀).UP=(T.carrier<|F.a w).UP/\ |T.x a₀|<=99/100/\|T.x (F.a w)-T.x a₀|<=300*gZ F T w
 k:∀w∈F.CN,(T.carrier a₀).UP≠(T.carrier<|F.b w).UP->|Z5.M T uc a₀<|F.b w|<=2*10^4*gZ F T w^2
lemma q (h:Route F T) (hδ:0<δ) (m:0<F.Pn.card) (C:Dn F δ):∃G a₀,G.Pn=F.Pn/\Dn G ((δ^3/12)^3/12/2)/\ Na G T a₀:=by
 obtain⟨a,b,c,S,_⟩:=h.S;obtain⟨H,u,v,s,J,j,m⟩:=Z5.p (pA F) a b hδ m C (λz M=>⟨h.p.a z M,S.first z M⟩)<|λz M=>⟨h.p.b z M,S.scn z M⟩;obtain⟨G,d,t⟩:=ik H (λw=>|T.x (F.a w)-T.x u|<=300*gZ F T w) s;have K:=G.g.trans H.g;rcases t with t|t
 ·refine⟨G,u,rfl,d,h.sub K,?_,?_⟩;·exact λw hw=>⟨J.2.t (S.first _<|K.CN hw).s,J.1,t w hw⟩
  rw[K.b,gz K];intro w hw k;rw[J.2,S.scn _<|K.CN hw] at k;rw[<-g1 k];linarith! only[(m w<|G.u hw).2.1,Sn<|gZ F T w]
 refine⟨(G:Fm).f,v,rfl,d,(h.sub K).f,?_,?_⟩
 ·rw[gF];intro w hw;refine⟨j.2.t (S.scn _<|K.CN hw).s,j.1,?_⟩;change|T.x (F.b w)-T.x v|<=_;have L:=Y7 (lg<|t _ hw)<|AN<|T.x (F.b w)-T.x v;apply LO _<|h.pos w<|K.CN hw;linarith! only[(m w<|G.u hw).2.2.1,L,Sn<|gZ F T w]
 rw[gF];intro w hw k;change (T.carrier v).UP≠(T.carrier<|F.a w).UP at k;rw[j.2,S.first _<|K.CN hw] at k;change|Z5.M T uc v<|F.a w|<=_;have l:Z5.M T uc v (F.a w)=Z5.M T uc (F.a w) v:=by simp only[Z5.M,t9,da];rw[aD _<|Z5.h T<|F.a w,<-g2,gg]
 rw[l,<-g1 k.s];exact (lH<|AN _).t (m w<|G.u hw).1
private lemma ti{x y r:O}(X:0<=x) (Y:0<=y) (H:0<r) (l:r^2<=10^6*(x*y)) (hu:x*y<=10^5*r^2):0<O.sqrt x/\0<O.sqrt y/\Gu 1000 (O.sqrt x*O.sqrt y) r:=by have h:0<x*y:=ou ((So H).te l) (by norm_num);refine⟨O.sqrt_pos.2<|dn h Y,O.sqrt_pos.2<|ou h X,?_,?_⟩;all_goals apply lQ _ (by positivity);rw[mw,mw,qs X,qs Y];grind
lemma Ew (hδ:0<δ) (u:0<F.Pn.card) (e:Dn F δ) (f:F.l) (h:Pc F T){i j k:gM}(D:SG F T i k j):∃(G:Cut F) (X Y:E2->O),Dn G ((δ^3/12)^3/12/3)/\ ∀w∈G.CN,UU X Y (F.a w) (F.c w) |T.g (F.a w) (F.c w) w|:=by
 obtain⟨H,c,d,S,_,_,u⟩:=Z5.p (V F) i j hδ u e (λz M=>⟨h.a z M,D.first z M⟩)<|λz M=>⟨h.c z M,D.t z M⟩;let m:=Z5.M T<|decide<|i=j;let x (a):F3->O:=![|m a d|+|m c d|,1,|T.x a-T.x c|];let y (b):F3->O:=![1,|m c b|,|T.x b-T.x d|];let X (l:F3) (a:E2):=O.sqrt<|x a l;let Y (l:F3) (b:E2):=O.sqrt<|y b l;have P (w) (hw:w∈H.CN):∃l,UU (X l) (Y l) (F.a w) (F.c w) |T.g (F.a w) (F.c w) w|:=by
  obtain⟨s,D,J,K⟩:=u w hw;have L:=(V F).g f (h.a _<|H.u hw) (h.c _<|H.u hw)<|H.u hw;let a:=F.a w;let b:=F.c w;let r:=|T.g a b w|;have A (l:F3) (E:0<=x a l) (g:0<=y b l) (u:r^2<=10^6*(x a l*y b l)) (v:x a l*y b l<=10^5*r^2):∃l,UU (X l) (Y l) a b r:=⟨l,ti E g L u v⟩;by_cases B:r^2<=10^6*(|m a d|+|m c d|)
  ·refine A 0 (dd (AN _)<|AN _) zo ?_ ?_<;>simp[x,y]<;>linarith only[B,s,Sn r]
  by_cases C:r^2<=10^6*|m c b|;·refine A 1 zo (AN _) ?_ ?_<;>simp[x,y]<;>linarith only[C,D,Sn r]
  refine A 2 (AN _) (AN _) ?_ ?_<;>simp[x,y]<;>linarith only[B,C,K,J,Sn r]
 choose! l K using P;obtain⟨G,t,d,f⟩:=Cs H l S;refine⟨H.e G,X t,Y t,by norm_num at d;exact d,λw hw=>?_⟩;rw[<-f w hw];exact K _<|G.u hw
end RC.Ag
section
open Finset EuclideanGeometry
open scoped Classical
namespace RC.Ag
variable{F G:Fm}{T:Z0}{w a₀:E2}{δ R:O}
private lemma It{x y:O}(X:|x|<=10^20)(Y:|y|<=10^20)(e:Hd x=Hd y):|x-y|<=1/10^16:=let h:(10:O)^20<=NL:=by norm_num[NL]
 (NU (X.t h) (Y.t h) e).t<|by norm_num[Cw]
def FW (F:Fm)(T:Z0)(u:O)(r:E2->O):=∀w∈F.CN,|T.x (F.a w)-u|<=604*r w
structure Jn(F:Fm)(T:Z0):Prop extends Route F T where
 a:∃u,FW F T u<|gZ F T
 b:∃v,FW F.f T v<|gZ F T
def Ih (F:Fm)(r:E2->O):=∃d:E2->O,∀w∈F.CN,r w/4<=d (F.b w)/\d (F.b w)<=604*r w
set_option maxHeartbeats 920000 in
lemma Js (h:Na F T a₀) (hδ:0<δ) (hp:0<F.Pn.card) (hd:Dn F δ):∃G,G.Pn=F.Pn/\Dn G ((δ/2)^3/12/4)/\ Jn G T/\(Ih G (gZ G T)∨Ih G.f.r (gZ G T)):=by
 let⟨s,t,u,g,_⟩:=h.S;let q:=gZ F T;let f(j:c6 2)(c):=if s=t then T.x a₀ else 2*Fs F T a₀ c j-T.x a₀;have V w (W:w∈F.CN):∃j,|(|T.x (F.b w)-f j (F.c w)|)-q w|<=q w/5+|T.x (F.a w)-T.x a₀|:=by
  by_cases B:s=t
  ·use 0;unfold f;rw[show q w=|T.x (F.a w)-T.x (F.b w)|from gE _ _ _ _<|(g.first w W).t<|B.t (g.scn w W).s,gX B];grind
  have r:(T.carrier<|F.a w).UP≠(T.carrier<|F.b w).UP:=by rwa[g.first w W,g.scn w W]
  let⟨p,P,b⟩:=h.c w W;let d:=h.pos w W;obtain⟨j,_,J⟩:=UH h.p W P p (Mp (by norm_num:0<(10:O)^50) d) (by have g:=((h.gap w W).2.2 r).1;unfold FF at g;grind) (ε:=gZ F T w/10) (by
     let⟨v,e,_,t⟩:=Z5.G P (h.p.b w W)<|p.bt<|r;have x:|T.g a₀ (F.b w) w|<=301*gZ F T w:=by rw[aB,<-gC T _ _ (F.b w) w p] at b;unfold gZ at*;grind
     have H:=h.k w W<|p.bt r;rw[<-e] at H;have X:=bb (T.a a₀ (T.x w)-T.y w) v;rw[aB _ v] at X;linarith only[t,Y6 (pW (AN _) x 2)<|show (0:O)<=10^4 by norm_num,H,X,Sn<|gZ F T w]);use j;unfold f;rw[if_neg B];have e:q w=_:=GO _ _ _ _<|r;change|_-_|<=q w/10 at J;grind
 choose! k L using V;obtain⟨H,j,K,l⟩:=Cs F k hd;let A:=f j;have C w (W:w∈H.CN):=show|(|T.x (F.b w)-A (F.c w)|)-q w|<=q w/5+|T.x (F.a w)-T.x a₀|from by simpa only[l w W,A] using L w<|H.u W
 norm_num at K;have E (w) (hw:w∈H.CN):|T.x (F.b w)-A (F.c w)|<=302*q w:=by linarith only[(f0.1<|C w hw).2,(h.c w<|H.u hw).2.2,h.pos w<|H.u hw]
 obtain⟨c,S,I,e,M⟩:=AC (BC H) q (Hp hδ) hp K;let x (w):=|T.x (F.a w)-T.x a₀|;let y (w):=|T.x (F.b w)-A c|;let P (w):=q w/4<=x w;let Q (w):=q w/4<=y w;obtain⟨G,⟨i,j⟩,d,m⟩:=Cs ((H:Fm).P S I) (λw=>(decide<|P w,decide<|Q w)) e;let Y:Cut H:=⟨G.CN,G.u.t I⟩;let Z:=(H.e Y).g;have B w (hw:w∈G.CN):x w<=604*q w/\y w<=604*q w:=by obtain⟨z,U,o,n,hq⟩:=M w<|G.u hw;change F.b z=F.b w at n;change F.c z=c at o;have hv:=E z U;rw[n,o] at hv;refine⟨?_,?_⟩<;>linarith only[hv,hq,(h.c w<|Z.CN hw).2.2,h.pos w<|Z.CN hw]
 have J:Jn G T:=by exact⟨h.toRoute.sub Z,⟨T.x a₀,λw W=>(B w W).1⟩,⟨A c,λw W=>(B w W).2⟩⟩
 have p w (hw:w∈G.CN):(P w↔i=t8)/\(Q w↔j=t8):=by have:=m w hw;grind
 norm_num at d;by_cases hi:i=t8
 ·have jf:Jn (G:Fm).f T:=by
   refine⟨J.toRoute.f,?_,?_⟩<;>rw[gF];·exact J.b
   exact J.a
  refine⟨(G:Fm).f,rfl,d,jf,.inl ⟨λa=>|T.x a-T.x a₀|,?_⟩⟩;rw[gF];exact λw hw=>⟨(p w hw).1.2 hi,(B w hw).1⟩
 refine⟨G,rfl,d,J,?_⟩;by_cases hj:j=t8
 ·refine .inl ⟨λb=>|T.x b-A c|,?_⟩;exact λw hw=>⟨(p w hw).2.2 hj,(B w hw).2⟩
 refine .inr ⟨λt=>|A t-A c|,?_⟩;intro w hw;change _<=|A (F.c w)-A c|/\|A (F.c w)-A c|<=_;have a:=mt (p w hw).1.1 hi;have b:=mt (p w hw).2.1 hj;simp only[P,Q,x,y] at a b;have D:=C w<|Y.u hw;change q w/4<=_/\_<=604*q w;clear*-a b D;grind
structure Range(F:Fm)(T:Z0)(q:E2->O)(R:O):Prop where
 pos:0<R
 l:∀w∈F.CN,R<=q w
 H:∀w∈F.CN,q w<=10^7*R
 c:∀w∈F.CN,∀z∈F.CN,|T.x (F.a w)-T.x (F.a z)|<=R/10^10
lemma wG (δ:O) (hδ:0<δ):∃η:O,0<η/\∀K:N0,∃N:N0,∀(F:Fm) (T:Z0) (q:E2->O),N<=F.Pn.card->Dn F δ->F.l->Pc F T-> (∃a b c,SG F T a b c)->(∃u,FW F T u q)->Ih F q-> (∀w∈F.CN,0<q w/\q w<=pT*|T.g (F.a w) (F.c w) w|/\ (q w=gZ F T w∨q w=|T.g (F.a w) (F.c w) w|))-> ∃G R,SL F G η K/\Range G T q R:=by
 let s:=δ/qh (c6 El×Bool);have k:0<s:=zR;let α:=(s^3/12)^3/12/3;have hα:0<α:=by unfold α;positivity
 let b:=(α/2)^3/12/5;have h:0<b:=by unfold b;positivity
 obtain⟨η,l,y⟩:=KK (min (α/2) b) (by positivity) (10^70) (by norm_num);refine⟨η,l,λK=>?_⟩;obtain⟨N,C⟩:=y K;obtain⟨M,E⟩:=g3<|2/b;refine⟨xL 1<|xL N M,λF T q hn hd hc hp⟨v,t,w,sg⟩ ⟨u,hu⟩ ⟨d,hx⟩ hq=>?_⟩;have f z (hz:z∈F.CN):0<d (F.b z):=by grind[(hq z hz).1,(hx z hz).1]
 let B w:=(2:O)^gx (d<|F.b w);let x w:=(T.x (F.a w)-u)/B w;have g z (hz:z∈F.CN):B z<=d (F.b z)/\d (F.b z)<2*B z:=dR<|f z hz;have X w (hw:w∈F.CN):|x w|<=10^20:=by unfold x;have q:0<B w:=zR;rw[av,af q,DI q];linarith only[q,(hx w hw).1,(g w hw).2,hu w hw]
 obtain⟨G,_,P,H⟩:=Cs F (λw=>(Hd<|x w,decide<|T.g (F.a w) (F.b w) w<0)) hd;have Q i (I:i∈G.CN) j (J:j∈G.CN) (e:B i=B j):|T.x (F.a i)-T.x (F.a j)|<=B j/10^16:=by have t:=It (X i<|G.u I) (X j<|G.u J)<|cA Prod.fst<|(H i I).t (H j J).s;unfold x at t;have q:0<B j:=zR;rw[e,<-Sd,Sb,av,af q,DI q] at t;linarith
 obtain⟨J,X,Y,U,o⟩:=Ew (F:=G) k (lM hn) P (G.g.l hc) (hp.sub G.g)<|sg.sub G.g;obtain⟨V,D,n⟩:=ik J (λz=>10^14*d (F.b z)<=|T.g (F.a z) (F.c z) z|) U;let hQ:=(G.e<|J.e V).g;have hw:∃(H:Fm) (r:ZZ),SL F H η K/\H.CN⊆G.CN/\∀z∈H.CN,gx (d<|F.b z)=r:=by
  have hn':N<=#F.Pn:=by omega
  rcases n with n|n
  ·have hrow:wg V T d:=by
    let m:=J.e V;refine⟨hp.sub hQ,?_,?_,?_,?_,?_⟩;·exact λ_ hz=>f _<|hQ.CN hz
    ·intro i hi t ht;exact⟨(sg.first i<|hQ.CN hi).t (sg.first t<|hQ.CN ht).s,by simpa using! cA Prod.snd<|(H i<|m.u hi).t (H t<|m.u ht).s⟩
    ·intro z hz;obtain⟨hl,hh⟩:=hx z<|hQ.CN hz;obtain⟨hp,_,he⟩:=hq z<|hQ.CN hz;have hu':=he.resolve_right (by intro ht;linarith! only[hp,hl,ht,n z hz]);change _<=gZ F T z/\gZ F T z<=_;rw[<-hu'];constructor<;>linarith! only[hp,hl,hh]
    ·exact λ_ hz=>n _ hz
    intro i hi t ht he;linarith! only[Q i (m.u hi) t (m.u ht)<|by change F.b i=F.b t at he;unfold B;rw[he],(g t<|hQ.CN ht).1,f t<|hQ.CN ht]
   have hh:2<b*F.Pn.card:=by rw[mc,<-Di h];exact E.te<|N0.cast_le.2<|Lx<|Lx hn
   have hp:=N0.cast_pos.1<|ou (lt_trans (by norm_num) hh) h.le;obtain⟨q,hq⟩:=Wl (pA V).f (BC V) (Qa V F.b T.x) (by positivity) hp D;let W:=IH V F.b F.a F.c (Oe T.x) q;let A:=(V:Fm).P W (fu ..);choose! m hm using λt ht=>hrow.o q t ht;obtain⟨S,j,D',c⟩:=Cs A m hq;have hD:Dn S b:=by simpa[b] using D'
   let R:Cut V:=⟨S.CN,S.u.t (fu ..)⟩;have p t (ht:t∈S.CN):wg.r V T d q j t:=by rw[<-c t ht];exact hm _<|S.u ht
   cases j with
   |none=>
    have h:=(pA V).c S.CN {q.1} F.Pn R.u
    <|λt ht=>⟨mem_singleton.2<|p t ht,(pA V _<|R.u ht).2.1⟩;rw[l5,mo] at h;have H:(#S.CN:O)<=2*#F.Pn:=by exact_mod_cast h
    change b*(#F.Pn:O)^2<=_ at hD;linarith! only[hD,H,dq hh<|N0.cast_pos.2 hp] |some m=>have r:=R.g.trans hQ;obtain⟨G,r',g',p⟩:=C S (wg.K V T q m) d (wg.l V T q m) hn' ((Y7 (ml _ _)<|Sn _).t hD) p;exact⟨G,r',g'.m r,g'.CN.t<|R.u.t<|V.u.t J.u,p⟩
  obtain⟨H,r,hh,hb⟩:=C V X d (λc=>(Y c)⁻¹) hn' ((Y7 (Mn _ _)<|Sn _).t D) (by
   intro z hz;obtain⟨hX,hy,he⟩:=o z<|V.u hz;refine⟨hX,f _<|hQ.CN hz,b3.2 hy,Ov ?_ hy⟩;have hh:=(hq z<|hQ.CN hz).2.1;unfold pT FF at hh;constructor<;>linarith! only[hh,(hx z<|hQ.CN hz).1,(hx z<|hQ.CN hz).2,he.1,he.2,n z hz,AN<|T.g (F.a z) (F.c z) z]);exact⟨H,r,hh.m hQ,hh.CN.t<|V.u.t J.u,hb⟩
 obtain⟨H,j,sub,L,hbin⟩:=hw;have h z (Z:z∈H.CN):B z=2^j:=by rw[show B z=(2:O)^gx (d<|F.b z) by rfl,hbin z Z]
 refine⟨H,2^j/1000,sub,zR,?_,?_,?_⟩;·intro z Z;linarith only[h z Z,(g z<|sub.CN Z).1,(hx z<|sub.CN Z).2,f z<|sub.CN Z]
 ·intro z Z;linarith only[h z Z,(g z<|sub.CN Z).2,(hx z<|sub.CN Z).1,f z<|sub.CN Z]
 rw[sub.a];intro w W z Z;linarith only[Q w (L W) z (L Z)<|(h w W).t (h z Z).s,h z Z,show 0<B z from zR]
section
variable{p d:O}
def Me F T R:=∃S:O,0<S/\S<=1/\(S<=R∨SG F T t8 t8 t8)/\ ∀w∈F.CN,∀z∈F.CN,|T.x z-T.x w|<=10^20*S
lemma jA (H:Jn G T)(g:SF F G)(m:Range F T (gZ G T) R)(hne:F.CN.Nonempty):∃p,AG F T p (R/2)/\ (Me F T (R/2)∨rO F T p (R/2)):=by
 obtain⟨i,S⟩:=hne;rw[<-gz g] at m;have h:=H.toRoute.sub g;obtain⟨b,J⟩:=H.b;have k w (W:w∈F.CN) z (Z:z∈F.CN):|T.x (F.b w)-T.x (F.b z)|<=10^11*R:=by rw[g.b];apply (Al _ b _).t;rw[aB b];have u:=m.H w W;have v:=m.H z Z;rw[gz g] at u v;linarith! only[J _<|g.CN W,J _<|g.CN Z,u,v,m.pos]
 obtain⟨s,t,u,L,l⟩:=h.S;obtain⟨p,A,a⟩:∃p,|p|<=99/100/\∀w∈F.CN,|T.t p (F.a w) w|<=10^11*R∨|T.t p (F.b w) w|<=10^11*R:=by
  rcases l with rfl|rfl
  ·refine⟨_,(h.p.a i S).H,λw hw=>.inl ?_⟩;rw[T.V _ _ _<|L.first w hw];linarith only[m.c i S w hw,m.pos]
  refine⟨_,(h.p.b i S).H,λw hw=>.inr ?_⟩;rw[T.V _ _ _<|L.scn w hw];exact k i S w hw
 have B w (hw:w∈F.CN):|T.t p (F.a w) w|<=pT*(R/2)/\ |T.t p (F.b w) w|<=pT*(R/2):=by have C:=m.H w hw;rw[gZ,T.k p] at C;have c:=(gW _ _).t C;unfold pT FF;rcases a w hw with D|D<;>constructor<;>linarith only[D,(f0.1 c).1,(f0.1 c).2,m.pos]
 have E:AG F T p<|R/2:=⟨h.p,A,Hp m.pos,λw W=>let K:=(half_le_self m.pos.le).t<|m.l _ W
   ⟨(B w W).1,(B w W).2,K.t<|Lu (AN _) EY,K.t (h.gap _ W).1,K.t (h.gap _ W).2.1,by rw[L.first w W,L.scn w W];exact l⟩⟩;refine⟨p,E,?_⟩;by_cases ho:s=t
 ·subst t;have j:=l.bD id id;subst s;cases u
  ·refine .inr ⟨E,L,λw hw z y=>?_⟩;have C:=m.l z y;rw[gZ,gE _ _ _ _<|(L.first z y).t (L.scn z y).s] at C;linarith only[C,m.c z y w hw,Al (T.x<|F.a z) (T.x<|F.a w)<|T.x<|F.b z,m.pos]
  exact .inl ⟨1,oP,LR,.inr L,λw hw z y=>(xW (h.p.W hw)<|h.p.W y).t<|by norm_num⟩
 refine .inl ⟨min (R/2) 1,f5 E.pos oP,ml _ _,.inl<|Mn _ _,λw hw z y=>?_⟩;rw[g4 _ _<|by norm_num];refine le_min ?_<|(xW (h.p.W hw)<|h.p.W y).t (by norm_num);have e w (hw:w∈F.CN):=m.H w hw;have f:=e w hw;have I:=e z y;have d w (W:w∈F.CN):(T.carrier<|F.a w).UP≠(T.carrier<|F.b w).UP:=by rwa[L.first w W,L.scn w W]
 rw[gZ,GO _ _ _ _<|d w hw] at f;rw[gZ,GO _ _ _ _<|d z y] at I;grind[m.c w hw z y,k w hw z y,m.pos]
end
lemma Iw (δ:O) (hδ:0<δ):∃η:O,0<η/\∀F:Fm,0<F.Pn.card->Dn F δ-> ∃(G:Cut F) (T:Z0),Dn G η/\Pc G T:=by
 let L:=c6 El;let d:=δ^3/12/4/qh (L×L);let c:0<d:=by unfold d;positivity
 refine⟨d,c,λF hn m=>?_⟩;obtain⟨q,S,t,s,J⟩:=AC (pA F).f (λ_=>0) hδ hn m;have K (w:E2) (hw:w∈S):vE w q<=3:=by obtain⟨i,l,A,hv,_⟩:=J w hw;obtain⟨h₀,h₁⟩:=(pA F _ l).2.2.2;grind[(pA F _<|t hw).2.2.2.2,Dt q i<|F.b w,Dt q (F.b w) w,dc w q,dc i<|F.b w]
 choose! j hj using λw (hw:w∈F.CN)=>Z0.G (pA F w hw).2.2.2.1 (pA F w hw).2.2.2.2 (V F w hw).2.2.2.2;obtain⟨H,i,B,l⟩:=Cs (F.P S t) j s;let T:=Z0.ax i;have b w (hw:w∈H.CN):|T.x w-T.x q|<=10^20/\|T.y w-T.y q|<=10^20:=by have C:=pW cY (K w<|H.u hw) 2;constructor<;>apply lQ _ (by norm_num)<;>rw[sQ]<;>linarith only[T.e w q,C,Sn<|T.x w-T.x q,Sn<|T.y w-T.y q]
 let k:=Hd;norm_num at B;let⟨P,_,D,p⟩:=Cs H (λw=>(k<|T.x w-T.x q,k<|T.y w-T.y q)) B;let A:Cut F:=⟨P.CN,(H.e P).u.t t⟩;obtain⟨z,E⟩:=D.n c hn;refine⟨A,T.shf (T.x z)<|T.y z,D,?_⟩;have H (w:E2) (hw:w∈P.CN):=hj w<|A.u hw;have e{w a:E2}(hw:w∈P.CN) (M:vE a w=1) (u:1/5<=|(Z0.ax<|j w).y a-(Z0.ax<|j w).y w|):Ht (T.shf (T.x z)<|T.y z) a w:=by rw[l w<|P.u hw] at u;have f:=(p w hw).t (p z E).s;have g:=It (b w<|P.u hw).1 (b z<|P.u E).1<|cA pY f;have h:=It (b w<|P.u hw).2 (b z<|P.u E).2<|cA pQ f;simp only[Sb] at g h;refine⟨M,?_,by simpa only[Z0.h,Sb] using u⟩;simp only[Wi,Z0.K,Z0.h];constructor<;>linarith only[g,h]
 constructor<;>intro w hw;·exact e hw (pA F w<|A.u hw).2.2.2.1 (H w hw).1
 ·exact e hw (pA F w<|A.u hw).2.2.2.2 (H w hw).2.1
 exact e hw (V F w<|A.u hw).2.2.2.2 (H w hw).2.2
private lemma Uh{s:gM}(h:Pc F T) (S:SG F T t8 s t8) (c:F.l) (u:∀w∈F.CN,pT*gZ F T w<=|T.g (F.a w) (F.c w) w|):Route F T:=by refine⟨c,h,⟨_,_,_,S,.inl rfl⟩,λw W=>?_⟩;have n:=Aa (T.g (F.a w) (F.b w) w)<|T.g (F.b w) (F.c w) w;rw[<-Gg] at n;have x:=u w W;unfold gZ pT FF at*;grind
lemma Xf{s:gM}(h:Pc F T) (u:F.l) (m:SG F T t8 t8 s) (M:Dn F δ):∃(G:Fm),G.Pn=F.Pn/\Dn G (δ/4)/\ Route G T:=by
 let p (a:E2->E2) w:=pT*|T.g (a w) (F.c w) w|<gZ F T w;obtain⟨G,⟨a,b⟩,t,S⟩:=Cs F (λw=>(decide<|p F.a w,decide<|p F.b w)) M;have J:Dn G<|δ/4:=by simpa using t
 have K w (hw:w∈G.CN):(p F.a w↔a=t8)/\(p F.b w↔b=t8):=by have:=S w hw;grind
 let k:=G.g;have L:=k.l u;have l:=m.sub k;have A:=h.sub k;by_cases h:a=t8;·exact⟨(G:Fm).f.r,rfl,J,Uh A.f.r l.f.r L
  <|λw hw=>((K w hw).1.2 h).le⟩
 by_cases j:b=t8
 ·refine⟨(G:Fm).r,rfl,J,Uh A.r l.r L<|λw hw=>?_⟩;rw[gw,gy];exact ((K w hw).2.2 j).le
 exact⟨G,rfl,J,L,A,⟨_,_,_,l,.inl rfl⟩,λw W=>⟨LN<|λe=>h<|(K w W).1.1 e,LN<|λe=>j<|(K w W).2.1 e,λn=>x9<|n<|(l.first w W).t (l.scn w W).s⟩⟩
lemma ky{a b c:gM}{D:O}(p:Pc F T)(h:SG F T a b c)(v:F.l) (d:Dn F D):∃(G:Fm)(U:Z0)(s:gM),G.l/\G.Pn=F.Pn/\ Dn G D/\Pc G U/\SG G U t8 t8 s:=by
 cases a<;>cases b<;>cases c;·exact⟨F,_,_,v,rfl,d,p.i,h.i p⟩
 ·exact⟨F,_,_,v,rfl,d,p.i,h.i p⟩
 ·exact⟨F.r.r,_,_,v,rfl,d,p.i.r.r,(h.i p).r.r⟩
 ·exact⟨F.r,_,_,v,rfl,d,p.r,h.r⟩
 ·exact⟨F.r,_,_,v,rfl,d,p.i.r,(h.i p).r⟩
 ·exact⟨F.r.r,_,_,v,rfl,d,p.r.r,h.r.r⟩
 ·exact⟨F,_,_,v,rfl,d,p,h⟩
 ·exact⟨F,_,_,v,rfl,d,p,h⟩
end RC.Ag
end
namespace RC.Ag
variable{F G:Fm}{T:Z0}{w z i j o a b:E2}{δ p R M:O}
namespace Harbor
def D (T:Z0)(p R:O)(o w:E2):=GR*pT*R*|T.x w-T.x o|+|T.Lvl p w-T.Lvl p o|
def A (T:Z0)(p:O)(o a:E2):=|T.A p a o-T.Lvl p o|
lemma UP(h:SW T p R a)(P:|p|<=99/100)(H:Wi T o)(W:Ht T a w):A T p o a<=D T p R o w/\|T.Lvl p w-T.Lvl p o|<=A T p o a+GR*pT*R*|T.x w-T.x o|:=by
 have e:=h.l P H W.W;rw[aJ W] at e;refine⟨?_,?_⟩
 ·rw[aB] at e;exact(Al _ _ _).t<|aA e LR
 rw[aD];exact(Al _ _ _).t<|aA e LR
lemma ag(h:rO F T p R)(V:i∈F.CN)(W:w∈F.CN)(c:F.c i=F.c w):let d:=wd F T p R w
  (wd F T p R i<=d->D T p R w i<=10^66*d^2)/\ 3*(GR*pT)*R*|T.x i-T.x w|-|T.Lvl p i-T.Lvl p w|<=10^132*d^2:=by
 intro d;have Q:R<=d:=LX _ _;have U:0<=d:=h.pos.le.t Q;have P:|T.t p (F.c w) w|<=d:=lr _ _;let u:=T.t p (F.c w) w;let y:=T.t p (F.c w) i;let v:=(u+y)/2;let x:=|T.x i-T.x w|;have X:0<=x:=AN _;have H:=(Vc h.m (h.P.c w W)<|show Ht T (F.c w) i by rw[<-c];exact h.P.c _ V).q;change|v| *x<=_/\_<=GR*|v| *x at H;have e:T.x i-T.x w=u-v:=by unfold v y u;rw[T.z _ _ _<|h.s.t _ W,T.z _ _ _<|h.s.t _ W];ring
 have E:x<=d+|v|:=by unfold x;rw[e];exact (As _ _).t<|aA P LR
 constructor
 ·intro m;have q:|y|<=d:=by unfold y;rw[<-c];exact(lr _ _).t m
  have k:|v|<=d:=by unfold v;rw[av,af (by norm_num:(0:O)<2)];linarith only[P,q,Aa u y]
  have t:x<=d:=by unfold x;rw[e,f0];unfold v;grind
  unfold D GR pT FF at*;linarith only[H.2,Ml k t X U,Ml Q t X U,Sn d]
 unfold GR pT FF;linarith only[H.1,Y7 E X,Y7 Q X,Sn<|x-10^65*d,mn U X,Sn d]
lemma W(p)(T)(a b o):|T.A p a o-T.A p b o|<=A T p o a+A T p o b:=by unfold A;rw[aB<|T.A p b o];exact zP
lemma P (h:rO F T p R) (hδ:0<δ) (m:0<F.Pn.card) (u:Dn F δ):∃G:Cut F,∃o,Dn G (δ^3/12)/\o∈G.CN/\ ∀w∈G.CN,D T p R o w<=10^132*wd G T p R w^2:=by
 obtain⟨q,s⟩:=Wl (V F).f (BC F).f (QT F F.c<|wd F T p R) hδ m u;let S:=IH F F.c F.a F.b (λi j t=>wd F T p R i<=wd F T p R t/\ wd F T p R j<=wd F T p R t) q;have J (w) (hw:w∈S):w∈F.CN/\SW T p R q.1/\SW T p R q.2/\R<=|T.x q.1-T.x q.2|/\ A T p w q.1<=10^66*wd F T p R w^2/\A T p w q.2<=10^66*wd F T p R w^2:=by obtain⟨hw,i,j,r,K,k,g,H⟩:=mf.1 hw;rw[<-K,<-k];exact⟨hw,h.k r.g,h.V r.H,h.W _ r.g _ r.H,(UP (h.k r.g) h.m (h.P.W hw)<|h.P.a _ r.g).1.t
   <|(ag h r.g hw r.l).1 g,(UP (h.V r.H) h.m (h.P.W hw)<|h.P.b _ r.H).1.t
   <|(ag h r.H hw r.d).1 H⟩
 have L:S⊆F.CN:=fu _ _;let G:=F.P S L;have l:Dn G<|δ^3/12:=s;obtain⟨o,a,B⟩:=G.CN.aS (λw=>10^66*wd F T p R w^2)
 <|l.n (by positivity) m;refine⟨⟨S,L⟩,o,l,a,λw hw=>?_⟩;obtain⟨b,K,k,C,c,d⟩:=J o a;obtain⟨E,_,_,_,e,u⟩:=J w hw;have f:R*|T.x w-T.x o|<=4*(10^66*wd F T p R w^2):=by linarith only[K.split k C (h.P.W b)<|h.P.W E,W p T q.1 q.2 o,W p T q.1 q.2 w,c,d,e,u,B _ hw]
 have I:=K.l h.m (h.P.W b)<|h.P.W E;have M:=Al (T.Lvl p w) (T.A p q.1 w)<|T.Lvl p o;rw[aB (T.Lvl p w)<|T.A p q.1 w] at M;change _<=10^132*wd F T p R w^2;unfold D GR pT FF at*;unfold A at e c;linarith only[M,e,c,Al (T.A p q.1 w) (T.A p q.1 o)<|T.Lvl p o,I,B _ hw,f,Sn<|wd F T p R w]
lemma l (h:rO F T p R) (q:o∈F.CN) (W:w∈F.CN) (Z:z∈F.CN) (c:F.c z=F.c w) (f:D T p R o z<=10^132*wd F T p R z^2) (Q:SW T p R a) (B:SW T p R b) (H:Ht T a w) (P:Ht T b w):A T p o a<=2*A T p o b+10^133*wd F T p R z^2:=by have k:0<GR*pT:=Mp Gp<|zL.te EY;have e:=(UP Q h.m (h.P.W q) H).1;have u:=(UP B h.m (h.P.W q) P).2;have x:=Al (T.x w) (T.x z)<|T.x o;have y:=Al (T.Lvl p w) (T.Lvl p o)<|T.Lvl p z;rw[aB<|T.Lvl p o] at y;unfold D at f e;linarith only[f,e,u,Y6 x (Mp k h.pos).le,y,(ag h W Z c.s).2,AN<|T.Lvl p z-T.Lvl p o,Sn<|wd F T p R z]
lemma y (A H:E2->O) (h:SG F T t8 t8 uc) (m:∀i,0<=A i) (hδ:0<δ) (d:0<F.Pn.card) (D:Dn F δ) (f:∀w∈F.CN,A (F.a w)<=H w/\A (F.b w)<=H w) (e:∀w∈F.CN,∀z∈F.CN,F.c z=F.c w-> A (F.a w)<=2*A (F.b w)+H z/\A (F.b w)<=2*A (F.a w)+H z):∃G:Cut F,Dn G (δ^3/12)/\ ∀w∈G.CN,∀z∈G.CN,A (F.a w)<=4*H z/\A (F.b w)<=4*H z:=by
 let u w:=if A (F.a w)<=A (F.b w) then F.b w else F.a w;let v w:=if 4*A (F.a w)<A (F.b w)∨4*A (F.b w)<A (F.a w) then F.c w else if A (F.a w)<=A (F.b w) then F.a w else F.b w;have P:Par F u v:=by intro w W;unfold u v;split_ifs<;>first|exact pA F w W|exact (pA F).f w W|exact V F w W|exact BC F w W
 obtain⟨_,S,t,s,g⟩:=AC P H hδ d D;refine⟨⟨S,t⟩,s,λw hw z hz=>?_⟩;obtain⟨i,J,K,k,_⟩:=g w hw;obtain⟨j,L,l,_,hle⟩:=g z hz;have E:=l.t K.s;have B:=f _ L;have C:=e i J j L;have a:=m<|F.a i;have b:=m<|F.b i;have c:=m<|F.b j;have q:=cA A k;unfold u at q;unfold v at E;grind[h.first _ J,h.first _ L,h.scn _ J,h.scn _ L,h.t _ J,h.t _ L]
end Harbor
namespace Harbor
def Fi (F:Fm)(T:Z0)(p R:O):=∃S:O,0<S/\S<=1/\ (∀w∈F.CN,Ez T p R S (F.a w) w/\Ez T p R S (F.b w) w/\Ez T p R S (F.c w) w)/\ ∀w∈F.CN,∀z∈F.CN,|T.x z-T.x w|<=10^136*S
lemma k (h:rO F T p R) (hδ:0<δ) (u:0<F.Pn.card) (m:Dn F δ):∃G:Cut F,Dn G ((δ^3/12)^3/12)/\Fi G T p R:=by
 obtain⟨H,o,t,S,s⟩:=P h hδ u m;have g:=h.sub H;have J:=h.pos;let V w:=wd H T p R w^2;have j (w:E2):0<V w:=So<|wP J;obtain⟨G,d,K⟩:=y (A T p o) (λw=>10^133*V w) g.s (λ_=>AN _) (by positivity) u t (λw hw=>by have L:=(s w hw).t<|Y7 (by norm_num:(10:O)^132<=10^133) (j w).le;exact⟨(UP (g.k hw) h.m (g.P.W S)<|g.P.a w hw).1.t L,(UP (g.V hw) h.m (g.P.W S)<|g.P.b w hw).1.t L⟩)
 <|λw hw z hz hc=>⟨l g S hw hz hc (s z hz) (g.k hw) (g.V hw) (g.P.a w hw)<|g.P.b w hw,l g S hw hz hc (s z hz) (g.V hw) (g.k hw) (g.P.b w hw)<|g.P.a w hw⟩;obtain⟨i,a,B⟩:=G.CN.aS V<|d.n (by positivity) u;have b:∀w∈G.CN,R*|T.x w-T.x o|<=8*10^133*V i:=by intro w hw;have C:=G.u hw;have c:=(g.k C).split (g.V C) (g.W _ C _ C) (g.P.W S)<|g.P.W C;rw[aJ<|g.P.a _ C,aJ<|g.P.b _ C,sZ,Az] at c;obtain⟨D,E⟩:=K w hw i a;linarith only[D,E,W p T ((H:Fm).a w) ((H:Fm).b w) o,c]
 refine⟨H.e G,d,min (V i/R) 1,f5 (Dp (j i) J) oP,ml _ _,?_,?_⟩
 ·intro w hw;have e:=G.u hw;refine⟨λh=>ud<|(g.s.first _ e).s.t h,λh=>ud<|(g.s.scn _ e).s.t h,λ_=>?_⟩;rw[mc R,<-LI J];exact (Mn _ _).t<|DO ((B _ hw).t<|Lu (j w).le JU) J.le
 intro w hw z hz;rw[g4 _ _<|by norm_num,mo];refine le_min ?_<|(xW (g.P.W<|G.u hw)<|g.P.W<|G.u hz).t (by norm_num);rw[<-mD,LI J];have C:=Al (T.x z) (T.x o)<|T.x w;rw[aB<|T.x o] at C;linarith only[Y6 C J.le,b w hw,b z hz,j i]
lemma J{K:N}(hδ:0<δ) (hp:K<F.Pn.card) (hd:Dn F δ) (ha:AG F T p R) (hx:Me F T R∨rO F T p R):Lz ((min δ<|(δ^3/12)^3/12)^3/12) K:=by
 have t:0<F.Pn.card:=(N.zero_le K).tl hp;let d:=min δ<|(δ^3/12)^3/12;obtain⟨G,s,S,l,B,C,c⟩:∃G:Cut F,Dn G d/\Fi G T p R:=by
  rcases hx with⟨S,l,B,C,hx⟩|hx
  ·refine⟨⟨F.CN,Subset.refl _⟩,(Y7 (Mn _ _)<|Sn _).t hd,S,l,B,?_,λw hw z hz=>(hx w hw z hz).t<|Y7 (show (10:O)^20<=10^136 by norm_num) l.le⟩;intro w hw;rcases C with C|C;·exact⟨x C ha.pos,x C ha.pos,x C ha.pos⟩
   simp[Fm.P,Ez,C.first w hw,C.scn w hw,C.t w hw]
  obtain⟨G,s,D⟩:=k hx hδ t hd;exact⟨G,(Y7 (ml _ _)<|Sn _).t s,D⟩
 obtain⟨_,A,E,Q,H⟩:=AC (pA G) (λ_=>0) (by unfold d;positivity) t s;let m:Cut F:=⟨A,E.t G.u⟩;refine⟨m,T,p,R,S,hp,Q,ha.sub m,l,B,λw W=>C _<|E W,λw W z Z=>⟨(c w (E W) z<|E Z).t<|Y7 (by norm_num[NL,pT,FF,GR]) l.le,?_⟩⟩;obtain⟨i,I,b,e,_⟩:=H w W;obtain⟨j,J,a,f,_⟩:=H z Z;have g:=ha.sub G;have h (u) (U:u∈G.CN) (v) (V:v∈G.CN){a}(p:Ht T a u) (q:Ht T a v) L Y:=(UJ ha.m p q (M:=pT) (R:=R) L Y).t<|Y6 (c _ U _ V)<|mn Gp.le<|mn (zo.t EY) g.pos.le;have P:=h i I j J (g.P.b _ I) (a.t b.s▸g.P.b _ J) (g.ax _ I).scn<|a.t b.s▸(g.ax _ J).scn;have X:=h w (E W) i I (g.P.a _<|E W) (e▸g.P.a _ I) (g.ax _<|E W).first<|e▸(g.ax _ I).first;have y:=h j J z (E Z) (g.P.a _ J) (f.s▸g.P.a _ (E Z)) (g.ax _ J).first<|f.s▸(g.ax _<|E Z).first;have n:3*GR*pT*10^136<=NL:=by norm_num[NL,pT,FF,GR]
 linarith only[X,y,P,Al (T.Lvl p z) (T.Lvl p j)<|T.Lvl p w,Al (T.Lvl p j) (T.Lvl p i)<|T.Lvl p w,Y7 n (Mp g.pos l).le]
end Harbor
lemma Za (δ:O) (hδ:0<δ):∃η:O,0<η/\∀K:N0,∃N:N0,∀F:Fm,N<=F.Pn.card->Dn F δ->F.l->Lz η K:=by
 obtain⟨σ,hσ,S⟩:=Iw δ hδ;let l:=σ/qh (gM×gM×gM)/4;have J:0<l:=by unfold l;positivity
 let d:=(l^3/12)^3/12/2;have j:0<d:=by unfold d;positivity
 obtain⟨η,k,g⟩:=wG ((d/2)^3/12/4) (by positivity);refine⟨(min η<|(η^3/12)^3/12)^3/12,by positivity,λK=>?_⟩;obtain⟨N,A⟩:=g K;refine⟨xL 1 N,λV hn hV hcl=>?_⟩;obtain⟨G,T,B,C⟩:=S V (lM hn) hV;let f:=λw=>((T.carrier<|V.a w).UP,(T.carrier<|V.b w).UP,(T.carrier<|V.c w).UP);obtain⟨H,⟨a,b,c⟩,D,E⟩:=Cs G f B;have e:SG H T a b c:=by
  constructor;·exact λw hw=>cA pY<|E w hw
  ·exact λw hw=>cA (λp=>p.2.1)<|E w hw
  ·exact λw hw=>cA (λp=>p.2.2)<|E w hw
 let m:=(G.e H).g;obtain⟨L,T,s,v,h,B,I,i⟩:=ky (C.sub H.g) e (m.l hcl) D;obtain⟨F,M,B,P⟩:=Xf I v i B;have hn:xL 1 N<=#F.Pn:=by rw[M,h];exact hn
 obtain⟨H,a₀,Q,W,X⟩:=q P J (lM hn) B;rw[<-Q] at hn;obtain⟨G,x,Y,y,Z⟩:=Js X j (lM hn) W;rw[<-x] at hn;have z:=Lx hn;have r:∃U R,SL G U η K/\Range U T (gZ G T) R:=by
  obtain⟨s,t,u,o,_⟩:=y.S;rcases Z with n|hc
  ·exact A G T (gZ G T) z Y y.l y.p ⟨s,t,u,o⟩ y.a n
   <|λw hw=>⟨y.pos w hw,(y.gap w hw).1,.inl rfl⟩
  obtain⟨U,R,hu,hr⟩:=A G.f.r T (gZ G T) z Y y.l y.p.f.r ⟨s,u,t,o.f.r⟩ y.a hc<|λw hw=>⟨y.pos w hw,Lu (AN _) (by linarith only[Lj]),.inr rfl⟩;exact⟨U.f.r,R,hu.f.r,hr.pos,hr.l,hr.H,hr.c⟩
 obtain⟨U,R,hu,hr⟩:=r;obtain⟨p,hp',hx⟩:=jA y hu.toSF hr<|hu.d.n k<|(Nat.zero_le K).tl hu.i;exact Harbor.J k hu.i hu.d hp' hx
end RC.Ag
end
namespace RC.Ag
def ph:R:=GB
def PA:R:=aP/2
open FR FR.Ay
abbrev Sc:=Germ U R
def D (f:N->R):Sc:=f
def T:R→+*Sc where toFun r:=D<|λ_=>r;map_zero':=rfl;map_one':=rfl;map_add' _ _:=rfl;map_mul' _ _:=rfl
section
variable{x y:Sc}{r s:O}{f g:N->O}
lemma VE:D f=D g↔Uq λn=>f n=g n:=wb
lemma VL:D f<=D g↔Uq λn=>f n<=g n:=Germ.coe_le
lemma qv:D f<D g↔Uq λn=>f n<g n:=Germ.coe_lt
lemma j(x):∃f,D f=x:=wq x zG
def St (x:Sc)r:=x.Tendsto<|Y5 r
def Ld x:=∃r:R,St x r
def TI x:=St x 0
def X0 x:=(if h:Ld x then h.choose else 0:R)
lemma w:St (D f) r↔Lf f U (Y5 r):=Iff.rfl
lemma St.u(h:St x r)(H:St x s):r=s:=by obtain⟨_,rfl⟩:=j x;exact lU zQ<|zQ
lemma St.a(r):St (T r) r:=w.2 Tn
lemma St.zero:St 0 0:=St.a 0
lemma St.o:St 1 1:=St.a 1
lemma St.ofNat(n:N)[n.AtLeastTwo]:St ofNat(n)<|ofNat(n):=show St n n by simpa using St.a n
lemma St.l(h:St x r):Ld x:=⟨r,h⟩
abbrev Ld.st h:=(by rw[X0,Df h];grind:St x<|X0 x)
abbrev St.X0 (h:St x r):=h.l.st.u h
section
variable(T:St x r)
include T
lemma St.add(Y:St y s):St (x+y)<|r+s:=by obtain⟨f,rfl⟩:=j x;obtain⟨g,rfl⟩:=j y;exact w.2<|(w.1 T).add<|zQ
lemma St.S(Y:St y s):St (x-y)<|r-s:=by obtain⟨f,rfl⟩:=j x;obtain⟨g,rfl⟩:=j y;exact w.2<|(w.1 T).bo<|zQ
lemma St.neg:St (-x)<|-r:=by obtain⟨f,rfl⟩:=j x;exact w.2 (w.1 T).neg
lemma St.m(Y:St y s):St (x*y)<|r*s:=by obtain⟨f,rfl⟩:=j x;obtain⟨g,rfl⟩:=j y;exact w.2<|(w.1 T).mul<|zQ
lemma St.d(Y:St y s)(S:s≠0):St (x/y)<|r/s:=by obtain⟨f,rfl⟩:=j x;obtain⟨g,rfl⟩:=j y;exact w.2<|(w.1 T).div zQ S
lemma St.p(n):St (x^n)<|r^n:=by obtain⟨f,rfl⟩:=j x;exact w.2<|(w.1 T).pow n
lemma St.b:St |x| |r|:=by obtain⟨f,rfl⟩:=j x;exact w.2 (w.1 T).abs
lemma St.le(Y:St y s)(h:x<=y):r<=s:=by obtain⟨f,rfl⟩:=j x;obtain⟨g,rfl⟩:=j y;exact lO zQ zQ<|zQ
lemma St.t(Y:St y s)(h:r<s):x<y:=ln<|λH=>h.neG<|Y.le T H
abbrev St.pos h:=(St.zero.t T h:0<x)
lemma St.ne(h:r≠0):x≠0:=by grind[u,St.zero]
end
lemma Ld.o(h:|x|<=y)(Y:Ld y):Ld x:=by let⟨s,S⟩:=Y;obtain⟨f,rfl⟩:=j x;exact⟨_,w.2<|lB<|VL.1 (h.t (S.t (St.a<|s+1) zD).le)⟩
abbrev Ld.l r:=(St.a r).l
lemma Ld.e:Ld 1:=St.o.l
section
variable(T:Ld x)
include T
abbrev Ld.add (h:Ld y):=(T.st.add h.st).l
abbrev Ld.b (h:Ld y):=(T.st.S h.st).l
abbrev Ld.neg:=T.st.neg.l
abbrev Ld.m (h:Ld y):=(T.st.m h.st).l
abbrev Ld.d (h:St y s)j:=(T.st.d h j).l
abbrev Ld.p n:=(T.st.p n).l
end
lemma TI.st(X:TI x):St x 0:=X
lemma TI.l(X:TI x):Ld x:=X.st.l
lemma TI.V(X:0<=x)(h:x<=y)(Y:TI y):TI x:=by let e:=(Ld.o (by rwa[bF X]) Y.l).st;rwa[g5.1<|e.b.le Y.st zP] at e
section
variable(T:TI x)
include T
lemma TI.add(Y:TI y):TI<|x+y:=by simpa[TI] using T.st.add Y.st
lemma TI.m(Y:Ld y):TI<|x*y:=by simpa[TI] using T.st.m Y.st
end
abbrev TI.M (Y:TI y)X:=(by rw[mc];exact Y.m X:TI<|x*y)
abbrev TI.d (X:TI x)Y (S:s≠0):=(by simpa[TI,zd] using X.st.d Y S:TI<|x/y)
lemma TI.p(X:TI x){n}(h:n≠0):TI<|x^n:=by simpa[TI,g6 h] using X.st.p n
abbrev St.A (h:St x r)(j:TI y):=by simpa using h.add j.st
abbrev St.V (h:St x r)(j:TI y):=by simpa using h.S j.st
def root (x:Sc):=x.map t4
lemma St.root(X:St x r):St (root x)<|t4 r:=by obtain⟨f,rfl⟩:=j x;exact w.2 (w.1 X).sqrt
lemma Ya(X:0<=x):root x^2=x:=by obtain⟨f,rfl⟩:=j x;exact VE.2<|by grind[VL.1 X]
def cR x:=root<|1-x^2
lemma St.q(X:St x r):St (cR x)<|t4<|1-r^2:=(St.o.S<|X.p 2).root
lemma cQ(X:0<=1-x^2):cR x^2=1-x^2:=Ya X
variable{T:O}
def yr (S:PH ph PA T):=∃C:N->Ch,∀n,dY (C n)<|S.p n
end
variable{F G:Fm}
section
variable{k:O}
variable{M:O} in
lemma o(V:0<k)(a:∀K:N0,∃F:Fm,K<#F.Pn/\Dn F k/\F.l):∃M:O,0<M/\∃S:PH ph PA M,yr S:=by
 let⟨W,j,g⟩:=Za k V;let⟨M,i,c⟩:=Qb W j;have v(n:N):∃(F:Fm)(C:Ch)(Q:Gh F ph PA),n<#F.Pn/\Dn F M/\dY C Q:=by let⟨N,Z⟩:=g n;let⟨F,J,z,t⟩:=a N;let⟨G,T,p,R,S,u,b,B⟩:=Z F J.le z t;let⟨H,C,h,E⟩:=c B b zX;let⟨Q,A⟩:=E.y;exact⟨H,C,Q,u,h,A⟩
 choose F C Q hn hd hp using v;have D(n):M*(Q n).n^2<=#(F n).CN:=by apply Ln _<|hd n;unfold Gh.n;gcongr;exact(Q n).JG
 have H(n):=(hd n).n i zP;exact⟨M,i,⟨F,Q,D,H,i,by refine r5.2 λm=>?_;let b:=(2*(Gh.t ph PA*m)+1)^2;apply f1<|(((tendsto_pow_atTop (by decide:2≠0)).cp<|TA.cp<|r7 (λn=>(hn n).le) r6).const_mul_atTop i).ev<|Eg (b:R);intro n p;by_contra! hlt;exact(p.te<|hd n).neG<|by exact_mod_cast ((Q n).P.t<|by unfold b;gcongr)⟩,C,hp⟩
namespace Gm
variable{a w:E2}
def cX (x:R2):=x.1-x.2
def nX (a u:Sc):=a-u
def nY b u R t Y:=b+cR u-R*t*Y
def ag u x y:=cR u*x+u*y
structure Pin(m:O)(R t μ u Y a b q:Sc):Prop where
 n:nX a u^2+nY b u R t Y^2=1
 p:1/5<=|nY b u R t Y|
 Sl:ag u (nX a u) (nY b u R t Y)=-q*R*cR u*nY b u R t Y
 d:0<1+q
 f:nY b u R t Y<0->|t/(R*(1+q)^2)|<=μ
 l:St (q/(1+q)) m
variable{T S:Type*}
structure Ru(rA:T->F3->S) (X:T->R2)(m:S->O) where
 R:Sc
 t:Sc
 μ:Sc
 p:Sc
 P:T->Sc
 Y:T->Sc
 u:T->Sc
 a:S->Sc
 b:S->Sc
 q:T->F3->Sc
 Rp:R≠0
 Ri:Ld R
 Tp:0<t
 Tm:TI t
 μlim:TI μ
 OG:∀e,|u e|<=199/200
 HJ:∀e,u e=p+t*P e
 Pv:∀e,St (P e)<|cX<|X e
 Yv:∀e,St (Y e)<|(X e).2
 PN:∀e r,let i:=rA e r
  Pin (m i) R t μ (u e) (Y e) (a i) (b i)<|q e r
 UG:∀e,∃j,m (rA e j)≠1/\0<nY (b<|rA e j) (u e) R t (Y e)
namespace Finite
variable(C:Ch)(o:R2)(v:O)
def t:=C.S*J*v/SH
def r:=C.σ*SH*C.R
lemma s:|r C|=SH*C.R:=by rw[r,Am,Am,af eR,af C.pos,C.W,om]
def μ v:=NL*J*v
def bae:=C.T.x C.o-C.p+C.S*J*cX o/SH
def shf:=C.T.Lvl C.p C.o+C.R*C.S*J*(C.σ*o.2)
def P w:=cX<|My o v<|C.loc w
def Y w:=(My o v<|C.loc w).2
def u w:=C.T.x w-C.p
def A a:=C.T.x a-C.p
def m a:=C.T.y a-shf C o-1
lemma d(hv:0<v)(w):u C w=bae C o+t C v*P C o v w:=by let hb:=eR;let hk:=SK;let hs:=C.k;change _=_+_*((C.U w/J-o.1)/v-(C.Q w/J-o.2)/v);grind[u,bae,t,cX,Ch.U,Ch.P]
lemma W(hv:0<v)(a w):m C o a+t4 (1-u C w^2)-r C*t C v*Y C o v w=C.T.y a-C.T.y w:=by let hb:=eR;let hr:=C.pos;let hk:=SK;let hs:=C.k;change _+_-r C*_*((C.Q w/J-o.2)/v)=_;unfold m shf u t r Ch.Q Z0.Lvl sG;field_simp;linear_combination-(C.T.y w-(1-t4 (1-(C.T.x w-C.p)^2))-(C.T.y C.o-(1-t4 _)))*C.σSq
lemma n(h:Ht C.T a w):t4 (1-u C w^2)*(C.T.x a-C.T.x w)+u C w*(C.T.y a-C.T.y w)=-(C.raw a w/SH)*r C*t4 (1-u C w^2)*(C.T.y a-C.T.y w):=by let v:IS<|u C w:=Rf C.f h.W;let hr:=C.pos;let d:=eR;let hh:=v.s;change _=-(C.σ*(Sl _-u C w/t4 (1-u C w^2))/C.R/SH)*(C.σ*SH*C.R)*_*_;grind[h.s,C.σSq]
lemma e(V:0<v):0<t C v:=Dp (Mp (Mp C.k SK) V) eR
abbrev f (V:0<v)(h:C.Ac a w)(u:(C.T.carrier a).UP=uc):=(by let m:=zo.t JU;let b:=eR;let c:=SK;have L:=Y6 h.Lo C.pos.le;rw[C.K] at L;rw[av,af<|e C v V,Am,s,bF<|Sn _,DI<|Mp (Mp b C.pos)<|So h.d];unfold t μ;field_simp;apply LO _ C.pos;apply(h.n u).t;linarith only[Y6 (pW (C.pos.le.t (LX ..)) L 2) m]:|t C v/(r C*(1+C.raw a w/SH)^2)|<=μ v)
end Gm.Finite
end
namespace Gm
variable{I Lb:Type*}{δ:O}{S:PH ph PA δ}{rA:I->F3->Lb}{X:I->R2}{m:Lb->O}
lemma o(P:yr S)(B:Bp S rA X m):dk<|Ru rA X m:=by
 let⟨C,p⟩:=P;let q(e)(r):=(D λn=>(C n).raw (B.i (rA e r) n) (B.z e n)/SH:Sc);have J(e){r}(H:r=0\/r=1):m (rA e r)≠1:=by grind[ot (B.Sl e r).abs (by
   apply f2 (B.sit e)<|B.tH e r;intro n h E;rw[<-E,(p n).t _ h r];apply Oq;rcases H with rfl|rfl;·exact(p n).p.first h
   ·exact(p n).p.scn h)]
 let R:Sc:=D λn=>Finite.r<|C n;let t:Sc:=D λn=>Finite.t (C n)<|B.b n;let W:Sc:=D λn=>Finite.μ<|B.b n;let v:Sc:=D λn=>Finite.bae (C n)<|B.org n;let P(e):=(D λn=>Finite.P (C n) (B.org n) (B.b n)<|B.z e n:Sc);let Y(e):=(D λn=>Finite.Y (C n) (B.org n) (B.b n)<|B.z e n:Sc);let u(e):=(D λn=>Finite.u (C n)<|B.z e n:Sc);let a(i):=(D λn=>Finite.A (C n)<|B.i i n:Sc);let b(i):=(D λn=>Finite.m (C n) (B.org n)<|B.i i n:Sc);have Z:R≠0:=gU.1<|(qv (g:=λn=>|Finite.r<|C n|)).2 (.fa λn=>by rw[Finite.s];exact Mp eR (C n).pos);have c:Ld R:=Ld.o (y:=T<|SH*(NL*2)) ((VL (f:=λn=>|Finite.r<|C n|)).2 (.fa λn=>by rw[Finite.s];exact Y6 ((p n).p.n.B<|S.e n) eR.le))<|Ld.l _;have z:0<t:=qv.2 (.fa λn=>Finite.e _ _<|B.j n);have F:TI t:=TI.V z.le (VL.2 (.fa λn=>by rw[Finite.t,DI eR];exact (ML (B.j n).le<|mul_le_one₀ (C n).u SK.le VK).t<|le_mul_of_one_le_right (B.j n).le Ho))<|w.2 B.V;have M:TI W:=w.2 (by simpa[Finite.μ,tB] using B.V.cm _);have d(e):u e=v+t*P e:=VE.2 (.fa λn=>Finite.d _ _ _ (B.j n) _);have k(e):|u e|<=199/200:=VL.2<|f1 (B.sit e) λn E=>Rf (C n).f<|(p n).p.n.P.W E;have G(e):St (P e)<|cX<|X e:=w.2<|((B.d e).bo<|B.J e).aK (by filter_upwards with n;rw[(p n).l];rfl);have l(e):St (Y e) (X e).2:=w.2<|(B.J e).aK (by filter_upwards with n;rw[(p n).l];rfl);let U(e)(r):=λn=>(C n).T.y (B.i (rA e r) n)-(C n).T.y (B.z e n);have V(e)(r):nY (b<|rA e r) (u e) R t (Y e)=D (U e r):=VE.2 (.fa λn=>Finite.W _ _ _ (B.j n) ..);have K(e):∃j,m (rA e j)≠1/\0<nY (b<|rA e j) (u e) R t (Y e):=by
  have H:Uq λn=>0<U e 0 n∨0<U e 1 n:=by
   filter_upwards[B.sit e,B.tH e 0,B.tH e 1] with n H P Q;let h:=(p n).p.n;unfold U;rw[<-P,<-Q];rcases (h.ax _ H).top with E|E;·exact .inl<|(show (0:O)<1/5 by norm_num).te<|(h.P.a _ H).o E
   exact .inr<|(show (0:O)<1/5 by norm_num).te<|(h.P.b _ H).o E
  simp only[V];exact (qf.1 H).bD (λh=>⟨0,J e (.inl rfl),qv.2 h⟩)<|λh=>⟨1,J e (.inr rfl),qv.2 h⟩
 have x(e:I)(r:F3):let i:=rA e r
   Pin (m i) R t W (u e) (Y e) (a i) (b i)<|q e r:=by
  let i:=rA e r;let q:=V e r;let Q:nX (a i) (u e)=D _:=VE.2 (.fa λ_=>Sb ..);let h:Uq λn=>(C n).Ac (B.i i n)<|B.z e n:=f2 (B.sit e) (B.tH e r) λn H p0=>by dsimp only[i];rw[<-p0];exact (p n).p.A H r
  use ?_,?_,?_,qv.2<|f1 h λn H=>H.d,?_,(by apply w.2;apply(B.Sl e r).aK;filter_upwards[B.sit e,B.tH e r] with n H E;rw[<-E,(p n).t _ H r];have:=eR;unfold Ch.tan A;field_simp);·rw[Q,q];exact VE.2<|f1 h λn H=>(C n).T.l H.h.u
  ·rw[q];exact VL.2<|f1 h λn H=>H.h.v
  ·rw[Q,q];exact VE.2<|f1 h λn H=>Finite.n _ H.h
  ·rw[q];intro s;apply VL.2<|f2 h (qv.1 s) λn H L=>Finite.f _ _ (B.j n) H<|Bool.eq_false_iff.2 λe=>L.neG<|(show (0:O)<=1/5 by norm_num).t<|H.h.o e
 exact⟨R,t,W,v,P,Y,u,a,b,q,Z,c,z,F,M,k,d,G,l,x,K⟩
end Ag.Gm
namespace Y2
variable{E F G:Type*}[Nc E][b5 O E][Nc F][b5 O F][Nc G][b5 O G]
lemma S(D:E→ₗ[O] F):∃R:F→ₗ[O] E,∀e,D (R<|D e)=D e:=let⟨A,a⟩:=D.rangeRestrict.exists_rightInverse_of_surjective zB;by obtain⟨B,rfl⟩:=A.exists_extend;exact⟨B,λe=>cA qA<|uG a<|D.rangeRestrict e⟩
variable[FD O E]{a:Type*}{l:dA a}
section
variable(A:a->E→ₗ[O] E)(h:∀e,Lf (λn=>A n e) l<|Y5 e)
include A h
lemma p:Lf (λn=>(A n).toContinuousLinearMap) l<|Y5 (1:E→L[R] E):=by
 let b:=xr R E;let H:(c6 (xo R E)->E)→ₗ[R]E→L[R] E:=uJ.toLinearMap.comp (b.constr R).toLinearMap;let e (f:E→ₗ[R] E):H (λi=>f<|b i)=f.toContinuousLinearMap:=(by rw[b.constr_self]:uJ (b.constr R _)=_)
 let p:H b=1:=e uH;simpa[cD,e,p] using(H.an.aI b).cp<|g7.2 λi=>h<|b i
lemma Qm(v)(u)(V:Lf v l<|Y5 u):∃w:a->E,Lf w l (Y5 u)/\∀ᶠ n in l,A n (w n)=v n/\∀x,A n x=v n->x=w n:=by
 let B(n):=(A n).toContinuousLinearMap;let b:=p A h;let i:=by let c:=NormedRing.inverse_continuousAt (1:(E→L[R] E)ˣ);simpa using c.tendsto.cp b
 use λn=>Ring.inverse (B n)<|v n,((g9.clm_apply g8).aI _).cp<|i.a0 V;apply f1<|b.ev<|Units.isOpen.a8 zB;intro n hn;exact⟨(zP:(B n*Ring.inverse (B n)) (v n)=v n),λx e=>by rw[<-e];change x=(Ring.inverse (B n)*B n) x;grind⟩
end
variable[FD O G][l.NeBot]
lemma M(D:E→ₗ[O] G)(J:F→ₗ[O] E)(h:D.ker<=J.range)(A:a->E→ₗ[O] G)(B:a->F→ₗ[O] E)(T:∀x,Lf (λn=>A n x) l<|Y5<|D x)(j:∀x,Lf (λn=>B n x) l<|Y5<|J x)(c:a->O) (x:F)(X:J x=0)(g:G)(f:∀z:a->F,Lf z l (Y5 x)->Lf (λn=>c n•A n (B n<|z n)) l (Y5 g)):g∈D.range:=by
 let⟨R,Q,r,L⟩:=(show∃(R:G→ₗ[O] E)(Q:E→ₗ[O] F),(∀e,D (R<|D e)=D e)/\∀e,R (D e)+J (Q e)=e from let⟨R,r⟩:=S D;let⟨K,hK⟩:=S J;⟨R,K.comp<|uH-R.comp D,r,λe=>let m:e-R (D e)∈D.ker:=uQ.2 (by rw[Ms,r,sZ]);let⟨u,hu⟩:=h m;(zP:R (D e)+J (K<|e-R (D e))=e)⟩);let W (n):=R.comp D+(B n).comp Q;let M (e):Lf (λn=>W n e) l<|Y5 e:=by let t:=(Tn (x:=R<|D e)).add<|j<|Q e;rwa[L] at t
 let⟨y,s,Y⟩:=Qm W M _ _ (X▸j x:Lf (λn=>B n x) l<|Y5 0);let Z (n):=uH+(A n-D).comp R;let k (v:G):Lf (λn=>Z n v) l<|Y5 v:=by let t:=(Tn (x:=v)).add<|(T<|R v).bo<|Tn (x:=D<|R v);rw[sZ,b7] at t;exact t
 let p:=f (λn=>x-Q (y n)) (by simpa[cD] using (Tn (x:=x)).bo<|(Q.an.aI _).cp s);let⟨w,P,H⟩:=Qm Z k _ _ p;apply D.range.a2.mem_of_tendsto P;apply f2 Y H;intro n q V;refine⟨c n•y n,V.2 _ ?_⟩;rw[Ms,<-q.1,Mm,Mm];simp only[W,Z,uO,uN,uL,uK,r,add_sub_cancel_right,hF]
end Y2
namespace FR
variable{I o:Type*}
namespace Y1
variable(a:I->F3->o)(m:o->O)
abbrev Th:=↥(dw a m)×↥(dw a m)×↥(dw a m)
def y (Y:I->R2):(o->R)×(o->R)→ₗ[R]I->R where
 toFun w e:=DT (m∘a e)<|λr=>w.1 (a e r)+w.2 (a e r)*(Y e).1;map_add' u v:=by ext e;simp[dT];ring
 map_smul' c w:=by ext e;simp only[dT,p4,p3,tS,sE,wD];ring
def S (u v:o->R):Th a m→ₗ[R](o->R)×(o->R) where
 toFun q:=(q.1.1+v*q.2.2.1,q.2.1.1+u*q.2.2.1);map_add' q r:=by simp_all;grind
 map_smul' c q:=zB
def err (Y:I->R2)(u v:o->R)e r:=((Y e).2-u (a e r)*(Y e).1-v (a e r):R)
lemma c(Y)(u v)(q)(e):y a m Y (S a m u v q) e=-DT (m∘a e) (λr=>err a Y u v e r*q.2.2.1 (a e r)):=have h0:=rI.1 q.1.2 e;have h1:=rI.1 q.2.1.2 e;have h2:=rI.1 q.2.2.2 e;(by simp[dT,err,Cy,tQ,tW] at*;grind:DT _ (λr=>(q.1.1+v*q.2.2.1) _+(q.2.1.1+u*q.2.2.1) _*(Y e).1)=_)
end Y1
variable{ι:Type*}{l:dA ι}[l.NeBot][FT I][FT o]{rA:I->F3->o}{X:I->R2}{m h:o->O}
open Y1 in
set_option maxHeartbeats 800000 in
lemma Zz(H:Inc rA X m h)(G:Go rA X m h)(Y:ι->I->R2)(u v:ι->o->R)(t:ι->R)(x:∀e,Lf (λn=>Y n e) l<|Y5<|X e)(M:∀i,Lf (λn=>u n i) l<|Y5<|m i)(p:∀i,Lf (λn=>v n i) l<|Y5<|h i) (f g Q:o->R)(a b:I->R) (P:∀e r,let i:=rA e r
   Lf (λn=>((Y n e).2-u n i*(Y n e).1-v n i)/t n) l<|Y5<|f i+g i*(X e).1+Q i*(X e).1^2+(a e+b e*m i)):∃F q,QS rA X m F q Q:=by
 let W (e:I)(r:F3):=let i:=rA e r
  f i+g i*(X e).1+Q i*(X e).1^2+(a e+b e*m i);let A n:=y rA m<|Y n;let B n:=S rA m (u n)<|v n;let J:Th rA m:=(⟨h,Wf _ _ _ _ H⟩,⟨m,λe=>by simpa using! Rz (m∘rA e) 0 1⟩,⟨-1,λe=>by simpa using! Rz (m∘rA e) (-1) 0⟩);let D e:=DT<|m∘rA e;let z n e:=(t n)⁻¹•err rA (Y n) (u n) (v n) e;let T (e):Lf (λn=>z n e) l<|Y5<|W e:=g7.2 λr=>by simpa[z,err,dm,mc,W] using P e r
 let U:=g7.2 M;let V:=g7.2 p;let d(w):Lf (λn=>B n w) l<|Y5<|S rA m m h w:=(Tn.add<|V.mul Tn).a0<|Tn.add<|U.mul Tn;let C (w:ι->Th rA m)(e:Lf w l<|Y5 J):Lf (λn=>(t n)⁻¹•A n (B n<|w n)) l<|Y5<|λi=>D i<|W i:=g7.2 λi=>by have v:CT<|λp:Th rA m=>p.2.2.1∘rA i:=h9 λr=>(nt _).cp zW;have L:=((D i).an.aI _).cp<|(T i).mul<|(v.aI J).cp e;change Lf _ _<|Y5<|D i<|W i*-1 at L;rw[hO,mul_one,e7] at L;simpa only[cD,z,A,B,tS,c,smul_neg,smul_mul_assoc,Mm,fN] using! L.neg
 have s (w):Lf (λn=>A n w) l<|Y5<|y rA m X w:=g7.2 λe=>((D e).an.aI _).cp
 <|g7.2 λr=>(Tn (x:=w.1<|rA e r)).add<|(Tn (x:=w.2<|rA e r)).mul (x e).ay;let⟨⟨j,k⟩,K⟩:=Y2.M _ (S rA m m h) (by intro w E;let⟨u,U,v,V,z,Z,H,p⟩:=G _ _<|λe=>cF (uQ.1 E) e;exact⟨(⟨u,U⟩,⟨v,V⟩,⟨z,Z⟩),pV H.s p.s⟩) A B s d _ J (by simp[J,S]) _ C;let E(e):D e (λr=>j (rA e r)+k (rA e r)*(X e).1)=D e (W e):=cF K e;use f-j,g-k,λe=>?_;dsimp only;rw[show(λr=>(f-j) _+(g-k) (rA e r)*(X e).1+Q (rA e r)*(X e).1^2)=W e-(λr=>j (rA e r)+k (rA e r)*(X e).1)-λr=>a e+b e*(m∘rA e) r by funext r;simp;ring,Ms,Ms,E,Rz,sZ,Sz]
end FR
namespace Ag
open FR FR.Ay
namespace Gm
section
variable{J L:Type*}{A:J->F3->L}{X:J->R2}
section
variable{m h:L->O}
structure Tl(X:J->R2) where
 x:J->Sc
 y:J->Sc
 G:∀e,St (x e) (X e).1
 S:∀e,St (y e) (X e).2
def Us (A:J->F3->L):=∀i,∃e r,A e r=i
def Fi (A:J->F3->L)(m:L->R)(Y:Tl X)d (a b:J->R)i φ:=∃(M H:Sc)(f g:R),St M (m i)/\∀e r,A e r=i->St ((Y.y e-M*Y.x e-H)/d)
    (f+g*(X e).1+φ*(X e).1^2+(a e+b e*m i))
lemma Fi.r[FT J][FT L](P:Inc A X m h)(G:Go A X m h)(Q:Us A){Y:Tl X}{d}{a b}{V}(q:TI d)(D:d≠0)(F:∀i,Fi A m Y d a b i<|V i):∃f g,QS A X m f g V:=by
 choose M H f g hm hr using F;let p (i:L):St (H i)<|h i:=by obtain⟨e,r,rfl⟩:=Q i;let p:=q.M (hr (A e r) e r rfl).l;rw[Y8 _ D] at p;let T:=((Y.S e).S<|(hm<|A e r).m<|Y.G e).V p;rwa[iy,P e r,aL] at T
 choose x hx using λe=>j<|Y.x e;choose y hy using λe=>j<|Y.y e;choose u hu using λi=>j<|M i;choose v hv using λi=>j<|H i;obtain⟨t,rfl⟩:=j d;exact Zz (l:=U) P G (λS e=>(x e S,y e S)) (λS i=>u i S) (λS i=>v i S) t (λe=>by let hu:=Y.G e;let hv:=Y.S e;rw[<-hx] at hu;rw[<-hy] at hv;exact(w.1 hu).a0<|w.1 hv) (by grind[w]) (by grind[w]) f g V a b λe r=>by let T:=hr _ e r rfl;rw[<-hu,<-hv,<-hx,<-hy] at T;trivial
def aH A (X:J->R2)(m h:L->R):=∃f g F,QS A X m f g F/\es A m h F
variable{x y u:Sc}
lemma P:St 5 5:=St.ofNat 5
abbrev KY:=St.o.d P zB
lemma W:St (199/200)<|199/200:=(St.ofNat 199).d (St.ofNat 200) zB
lemma K(u:x^2+y^2=1):Ld x/\Ld y:=by
 constructor
 ·apply Ld.o _ Ld.e;grind[lQ,sQ,Sn y]
 ·apply Ld.o _ Ld.e;grind[lQ,sQ,Sn x]
end
variable{m:L->O}{R t S u Y a b q:Sc}{l:O}
namespace Pin
variable(h:Pin l R t S u Y a b q)
include h
abbrev c:=(K h.n).1
abbrev k:=(K h.n).2
end Pin
namespace Ru
variable(D:Ru A X m)
def o:=X0 D.p
def f:=t4<|1-D.o^2
lemma i(e):St (D.u e) D.o:=by
 let t:=D.Tm.m (D.Pv e).l;let b:=by let E:=(Ld.o (D.OG e) W.l).b t.l;rwa[D.HJ e,Ad] at E
 rw[D.HJ];exact b.st.A t
lemma w(e):St (cR<|D.u e) D.f:=(D.i e).q
variable[dk J]
include D in
abbrev bs:=by let e:=sj J;let T:=(D.i e).V<|D.Tm.m (D.Pv e).l;rwa[D.HJ e,Ad] at T
lemma Bo:St (cR D.p) D.f:=D.bs.q
abbrev mg:=let e:=sj J;(D.i e).b.le W<|D.OG e
lemma Dq:D.f^2=1-D.o^2:=qs (IS.r D.mg).le
lemma v:0<D.f:=IS.s D.mg
abbrev Wk:=cQ ((St.o.S<|D.bs.p 2).pos<|IS.r D.mg).le
abbrev US e:=cQ ((St.o.S<|(D.i e).p 2).pos<|IS.r D.mg).le
end Ru
namespace Ru
variable(D:Ru A X m)
def r₀:=X0 D.R
lemma vA:St D.R D.r₀:=D.Ri.st
end Ru
end
section
variable{r t S:Sc}
lemma Vy{u:Sc}(w:0<S)(U:|u|<=S):Ld<|u/S:=by apply Ld.o _ Ld.e;rwa[av,af w,iH w]
abbrev gY{u:Sc}w (U:|u|=S):=(by let h:=(Vy w U.le).st.b;rw[av,af w,U,Ds zP] at h;grind[h.u St.o]:X0 (u/S)≠0)
structure Rn(r t S:Sc):Prop where
 p:0<S
 e:TI t
 u:TI S
 m:|r*t*(r^2+t^2)|<=S
namespace Rn
variable(h:Rn r t S)
include h
lemma l{x:Sc}(H:|x|<=r^2+t^2):Ld<|r*t*x/S:=Vy h.p<|by apply Ln _ h.m;rw[Am,Am<|r*t,bF<|dd (Sn r)<|Sn t];exact Y6 H<|AN _
abbrev left:=h.l (x:=r^2)<|by rw[bF<|Sn r];exact lH<|Sn _
abbrev right:=h.l (x:=t^2)<|by rw[bF<|Sn t];exact La<|Sn _
lemma d:Ld<|(r*t)^2/S:=by rw[sq];apply h.l;rw[f0];constructor<;>nlinarith
lemma y{b d:O}(H:St r<|d^2*b)(D:0<d):X0 (r*t*t^2/S)*b=0/\X0 ((r*t)^2/S)*b=0:=by
 constructor<;>apply Ul<|pZ _ D.a9<;>rw[tB,<-ma,mc<|d^2,ma];·apply(h.right.st.m H).u;convert (h.e.M h.d).st using 1;ring
 ·apply(h.d.st.m H).u;convert (h.e.M h.left).st using 1;ring
end Rn
def ef r t S:=3/16*X0 (r*t*r^2/S)
def RG r t S:=3/16*X0 (r*t*t^2/S)
lemma Wu(w:Rn r t S)(e:S=|r*t*(r^2+t^2)|):ef r t S≠0\/RG r t S≠0:=by let H:=w.left.st.add w.right.st;rw[<-gR,<-Ma] at H;let s:=gY w.p e.s;rw[H.X0] at s;grind[ef,RG]
lemma MX{l}[FT l](G:l->Sc)(H:Ld r)(T:TI t)(q:r≠0)(Q:0<t)(g:∀i,TI<|G i):∃S,Rn r t S/\(∀i,Ld<|G i/S)/\(ef r t S≠0\/RG r t S≠0\/∃i,X0 (G i/S)≠0):=by
 let d:=r*t*(r^2+t^2);let D:0< |d|:=by unfold d;positivity
 let⟨S,w,p⟩:=(vv |d|<|lz.image<|λi=>|G i|).aq id zB;let P:=p |d| (MI ..);let W:=D.te P;let s:Rn r t S:=⟨W,T,(by
  rcases lY.1 w with h|h;·rw[h];simpa only[TI,Az] using ((T.M H).m<|(H.p 2).add<|T.l.p 2).st.b
  ·obtain⟨i,_,rfl⟩:=mi.1 h;exact(by simpa[TI,Az] using(g i).st.b)),P⟩;refine⟨S,s,λi=>Vy W<|(λi=>p _<|mr<|Mo _<|nE i) i,?_⟩;rcases lY.1 w with h|h;·exact(Wu s h).imp_right xw
 ·let⟨i,_,e⟩:=mi.1 h;exact .inr (.inr ⟨i,gY W e⟩)
end
variable{Si Lb:Type*}{rA:Si->F3->Lb}
section
variable{X:Si->R2}{m:Lb->O}
namespace Ru
variable(D:Ru rA X m)
def c:=cR D.p
def r:=D.c^2*D.R
def s:=D.t/D.c
def θ:=D.r*D.s
def od e:=cR (D.u e)-D.R*D.t*D.Y e
def k e:=D.c*D.u e-D.p*D.od e
def EX e:=D.c*D.od e+D.p*D.u e
def A i:=D.c*D.a i+D.p*D.b i
def H i:=-D.p*D.a i+D.c*D.b i
def ux (e:Si):=D.c*((1+D.c*cR (D.u e)+D.p*D.u e)/(D.c+cR (D.u e))*D.P e+D.p*D.R*D.Y e)/D.EX e
def M e:=(cR (D.u e)*D.Y e-D.R*D.t*D.Y e^2/2)/(D.c*D.EX e)
def z e:=1/D.EX e-D.θ*D.M e
def Be e:=(D.ux e^2+D.r^2*D.M e^2)/(D.z e+1)
def K i:=(D.A i^2+D.H i^2)/2
def L i:=1-D.K i
def Vj (θ Y:Sc):=Y-θ*Y^2/4
def α:=D.f*D.o*D.r₀
def ρ:=D.f^2*D.r₀
def FQ e:=cX (X e)+D.α*(X e).2
def F (i:Lb):=1-m i+D.α*m i
variable[dk Si]
lemma rv:St D.r D.ρ:=(D.Bo.p 2).m D.vA
lemma l:St D.c D.f:=D.Bo
lemma pO:0<D.c:=D.l.pos D.v
lemma cq:D.c^2+D.p^2=1:=by simp[c,D.Wk]
lemma e:D.r≠0:=Mz (So D.pO).a9 D.Rp
lemma J:0<D.s:=Dp D.Tp D.pO
lemma SY:TI D.s:=D.Tm.d D.l D.v.a9
lemma θEq:D.θ=D.c*D.R*D.t:=by let hc:=D.pO;unfold θ r s;field_simp
lemma θTiny:TI D.θ:=D.θEq.symm▸(D.Tm.M<|D.l.l.m D.Ri)
omit[dk Si] in
lemma ov(e:Si):St (D.od e) D.f:=(D.w e).V<|(D.Tm.M D.Ri).m (D.Yv e).l
lemma dv(e:Si):St (D.EX e) 1:=by let h:=(D.l.m<|D.ov e).add<|D.bs.m<|D.i e;rwa[<-sq,<-sq,D.Dq,aC] at h
lemma dp(e:Si):0<D.EX e:=(D.dv e).pos oP
lemma Ux (e:Si):St (D.ux e)<|D.FQ e:=by let h:=((St.o.add<|D.l.m<|D.w e).add<|D.bs.m<|D.i e).d (D.l.add<|D.w e) (add_pos D.v D.v).a9;convert! (D.l.m<|(h.m<|D.Pv e).add<|(D.bs.m D.vA).m<|D.Yv e).d (D.dv e) oz using 1;have hp:=D.v;unfold FQ α;field_simp;grind[D.Dq]
lemma UY (e:Si):St (D.M e)<|(X e).2:=by
 have h:=((D.w e).m<|D.Yv e).V
 <|((D.Tm.M D.Ri).m<|(D.Yv e).l.p 2).d (St.ofNat 2) (zA);simpa[M,mo,uD _ D.v.a9] using h.d (D.l.m<|D.dv e)<|by simp[D.v.a9]
lemma g(e):St (D.z e) 1:=by
 simpa[z] using(St.o.d (D.dv e) oz).V
 <|D.θTiny.m (D.UY e).l
lemma xq(e:Si):D.k e=D.s*D.ux e*D.EX e:=by have c:=D.pO;have h:=add_pos c<|(D.w e).pos D.v;have hd:=D.dp e;rw[ux,s,k,od];field_simp;linear_combination (1+D.c*cR (D.u e)+D.p*D.u e)*D.HJ e+D.u e*D.cq-D.p*D.US e
lemma yq(e):D.k e^2+D.EX e^2=1-2*D.θ*D.EX e*D.M e:=by
 let hc:=D.pO;let hd:=D.dp e;rw[M,D.θEq];field_simp;rw[(show D.k e^2+D.EX e^2=D.u e^2+D.od e^2 by unfold k EX;grind[D.cq]),od];grind[D.US e]
lemma j(e):D.z e^2=1+D.s^2*D.ux e^2+D.θ^2*D.M e^2:=by let h:=D.yq e;rw[D.xq] at h;rw[z];grind
lemma Oy(e):D.z e-1=D.s^2*D.Be e:=by let hu:=(D.g e).pos oP;rw[Be];let E:=D.j e;rw[θ] at E;grind
lemma h(e:Si)(j:F3):let i:=rA e j
  D.H i=D.s*D.ux e*D.A i+D.θ*D.L i*D.M e-D.K i*D.z e:=by
 let i:=rA e j;let u:(D.A i-D.k e)^2+(D.H i+D.EX e)^2=1:=by let p:=(D.PN e j).n;unfold A H k EX od i;unfold nX nY at p;grind[D.cq]
 apply Ul (D.dp e).a9;rw[L,z,K];let hd:=D.dp e;field_simp;linear_combination u-D.yq e+2*D.A (rA e j)*D.xq e
end Ru
namespace Ru
variable{X:Si->R2}{m:Lb->O}(D:Ru rA X m)
section
def gu e i:=D.A i-D.K i*D.s*D.ux e/D.z e
def gc e:=1+D.θ*D.M e/D.z e
def gl e i:=1-D.K i*D.gc e
variable[dk Si]
lemma HL(e:Si):St (D.gc e) 1:=St.o.A<|(D.θTiny.m (D.UY e).l).d (D.g e) oz
lemma He(e:Si)(j:F3):let i:=rA e j
  D.s*D.ux e*D.gu e i+D.θ*D.M e*D.gl e i=D.H i+D.K i/D.z e:=by let E:=D.h e j;dsimp only[L] at E;dsimp only[gu,gl,gc];grind[D.j e]
lemma Ui(e:Si)(j:F3):let i:=rA e j
  D.gu e i^2+D.gl e i^2+(D.H i+D.K i/D.z e)^2=1:=by
 let hn:=(D.g e).ne oz;let E:=D.h e j;dsimp[L] at E;let hh:2*D.K (rA e j)=D.A (rA e j)^2+(D.H<|rA e j)^2:=by unfold K;ring
 dsimp[gu,gl,gc];grind[D.j e]
lemma gb(e:Si)(j:F3):let i:=rA e j
  Ld (D.gu e i)/\Ld (D.gl e i):=by let h:=D.Ui e j;dsimp at h⊢;constructor<;>apply Ld.o _ Ld.e<;>grind[lQ,sQ,Sn]
def la i:=1-X0 (D.K i)
def fy i:=-D.f*(D.f*D.la i+D.o*X0 (D.A i))/D.f^2
lemma kv(e:Si)(j:F3):let i:=rA e j
 St (D.K i)<|1-D.la i:=by let h:=(St.o.S (D.gb e j).2.st).d (D.HL e) oz;rw[gl,iy,iN _<|(D.HL e).ne oz] at h;dsimp only[la];rw[iy,h.X0];exact h
lemma x(e:Si)(j:F3):let i:=rA e j
 St (D.gl e i)<|D.la i:=by simpa[gl] using St.o.S<|(D.kv e j).m<|D.HL e
lemma gA(e:Si)(j:F3):let i:=rA e j
 St (D.gu e i)<|X0<|D.A i:=by have u:=((D.SY.M (D.kv e j).l).m (D.Ux e).l).d (D.g e) oz;have h:=(D.gb e j).1.st.A u;rw[gu,aC] at h;exact h.l.st.V u
lemma gJ(e:Si)(j:F3):let i:=rA e j
 D.z e*D.gu e i=-D.q e j*D.R*cR (D.u e)*nY (D.b i) (D.u e) D.R D.t (D.Y e)+D.R*D.t* (D.c*D.M e*(D.c*nX (D.a i) (D.u e)+D.p*nY (D.b i) (D.u e) D.R D.t (D.Y e))-D.Y e*nX (D.a i) (D.u e)):=by let i:=rA e j;calc
  _=D.EX e*D.A i+D.k e*D.H i+D.θ*D.M e*(D.A i-D.k e):=by let h:=(D.g e).ne oz;let g:=D.dp e;change D.z e*(D.A i-_)=_;rw[mb,MD _ h];rw[D.h,L,z];field_simp;linear_combination-D.A _*D.yq e+(D.A _*D.k e+D.K _)*D.xq e
  _=_:=by rw[<-(D.PN e j).Sl,D.θEq];unfold k EX od A H ag nX nY i;linear_combination ((cR (D.u e)-D.R*D.t*D.Y e)*D.a (rA e j)+D.u e*D.b (rA e j))*D.cq
end
variable[dk Si]
lemma gh(e:Si)(j:F3):let i:=rA e j
  TI<|D.H i+D.K i/D.z e:=by
 dsimp;rw[<-D.He];exact((D.SY.m (D.Ux e).l).m (D.gb e j).1).add
 <|(D.θTiny.m (D.UY e).l).m (D.gb e j).2
lemma B(e:Si)(j:F3):let i:=rA e j
  X0 (D.A i)^2+D.la i^2=1:=by
 let h:=(((D.gA e j).p 2).add<|(D.x e j).p 2).A
 <|(D.gh e j).p (zB:2≠0);rw[D.Ui e j] at h;exact h.u St.o
lemma YN(e:Si)(j:F3):let i:=rA e j
  St (nY (D.b i) (D.u e) D.R D.t<|D.Y e)<|D.f*D.la i+D.o*X0 (D.A i):=by
 let k:=D.kv e j;let x:=(D.gA e j).A<|((D.SY.M k.l).m (D.Ux e).l).d (D.g e) oz;rw[gu] at x;let h:=(D.gh e j).st.S<|k.d (D.g e) oz;convert ((D.ov e).add<|D.bs.m x).add<|D.l.m h using 1
 ·dsimp[nY,od,A,H];grind[D.cq]
 ring
end Ru
end
namespace Ru
section
variable{X:Si->R2}{m h:Lb->O}(D:Ru rA X m)
section
def jc (z:Si):=1-D.θ*D.M z/2
def jn z i:=D.r*D.gl z i/D.jc z+T D.α*D.gu z i-D.gu z i
def jx z i:=D.gu z i/D.jn z i
def jz z i:=D.r/D.jn z i
def jw z i:=D.ux z*D.jx z i+D.jz z i*D.M z*D.gl z i
def jq z j:=1+D.q z j
variable[dk Si]{z:Si}{j:F3}
lemma jv (z:Si):St (D.jc z) 1:=St.o.V<|(D.θTiny.m (D.UY z).l).d (St.ofNat 2) zA
lemma Fn (e) (l):D.fy (rA e l)≠0:=fo (Mz (e6.2 D.v.a9)
 <|λk=>by have i:=KY.le (D.YN e l).b (D.PN e l).p;rw[k] at i;norm_num at i)<|pZ _ D.v.a9
omit[dk Si] in
abbrev iq (z:Si) (j:F3):=show St (1/D.jq z j) _ by convert St.o.S (D.PN z j).l using 1;have hq:=(D.PN z j).d;unfold jq;field_simp;ring
lemma gq(z:Si)(j:F3):let i:=rA z j
  St (D.gu z i/(D.r*D.jq z j))<|m i*D.fy i:=by
 let p:=D.PN z j;let c:=D.l.l;let y:=(D.Tm.m (D.iq z j).l).m<|((c.m (D.UY z).l).m<|(c.m p.c).add<|D.bs.l.m p.k).b<|(D.Yv z).l.m p.c;let f:=(D.w z).neg.m<|D.YN z j;let H:=((p.l.m f).A y).d ((D.g z).m<|D.l.p 2) (by simp[D.v.a9]);convert H using 1
 ·have a:=D.pO;have v:=D.Rp;have h:=(D.g z).ne oz;have q:0<D.jq z j:=p.d;let G:=D.gJ z j;dsimp at G;unfold jq at*;unfold r;field_simp;linear_combination G
 simp[fy];ring
lemma NS(z:Si)(j:F3):let i:=rA z j
 X0 (D.A i)*(1-m i)=D.ρ*m i*D.fy i:=by
 have p:=D.e;have q:0<D.jq z j:=(D.PN z j).d;apply ((D.gA z j).m<|St.o.S (D.PN z j).l).u;convert D.rv.m<|D.gq z j using 1;·unfold jq at*;field_simp;ring
 ring
lemma IU(z:Si)(j:F3):let i:=rA z j
 D.la i*(1-m i)+D.α*m i*D.fy i=-D.fy i*(1-m i):=by have h:=D.NS z j;have P:=D.v;unfold fy at*;dsimp only[ρ,α] at h⊢;field_simp at h⊢;grind
lemma nj (z:Si) (j:F3):let i:=rA z j
  St (D.jn z i/(D.r*D.jq z j))<|-D.fy i:=by
 let x:=((D.x z j).m<|D.iq z j).d (D.jv z) oz;convert (x.add<|(St.a D.α).m<|D.gq z j).S<|D.gq z j using 1
 ·let hp:=D.e;dsimp only[jn];field_simp
 rw[div_one];linear_combination-D.IU z j
lemma nJ(z:Si)(j:F3):D.jn z (rA z j)≠0:=(iO.1<|(D.nj z j).ne<|e6.2<|D.Fn z j).1
lemma jX (z:Si) (j:F3):let i:=rA z j
  St (D.jx z i)<|-m i:=by
 let n:=D.Fn z j;convert (D.gq z j).d (D.nj z j)<|e6.2 n using 1
 ·let q:0<D.jq z j:=(D.PN z j).d;dsimp only[jx];rw[div_div_div_cancel_right₀<|Mz D.e q.a9]
 field_simp
lemma JZ (z:Si) (j:F3):let i:=rA z j
  St (D.jz z i)<|-(1-m i)/D.fy i:=by
 let n:=D.Fn z j;convert (D.iq z j).d (D.nj z j)<|e6.2 n using 1
 ·have hq:0<D.jq z j:=(D.PN z j).d;dsimp[jz];field_simp
 field_simp
lemma Jz (z:Si) (j:F3):let i:=rA z j
  St (D.jz z i*D.gl z i)<|D.F i:=by convert (D.JZ z j).m<|D.x z j using 1;let hn:=D.Fn z j;unfold F;field_simp;linear_combination D.IU z j
end
section
def jf (z:Si)(i:Lb):=D.θ*D.K i/(2*D.jn z i^2*D.z z)
def zJ (z:Si)(i:Lb):=D.θ*D.r*D.K i^2/D.jn z i^3
variable[dk Si]{z:Si}{j:F3}
lemma jL(z:Si)(j:F3):Ld<|D.jn z<|rA z j:=(((D.rv.l.m (D.gb z j).2).d (D.jv z) oz).add
 <|(St.a D.α).l.m (D.gb z j).1).b (D.gb z j).1
lemma jW(z:Si)(j:F3):Ld<|D.jw z<|rA z j:=((D.Ux z).l.m (D.jX z j).l).add
 <|((D.JZ z j).l.m (D.UY z).l).m (D.gb z j).2
lemma jQ(z:Si)(j:F3):let i:=rA z j
  D.jn z i^2*(D.jx z i^2+D.s^2*D.jw z i^2)+D.gl z i^2=1:=by let e:=D.Ui z j;dsimp at e⊢;rw[<-D.He,θ] at e;let hn:=D.nJ z j;unfold jw jx jz;field_simp;grind
lemma jy(z:Si)(j:F3):TI<|D.jf z<|rA z j:=by
 have s:=(St.ofNat 2).m<|D.g z;have c:=D.HL z;have l:=D.x z j;have hs:=D.nJ z j;unfold jf;by_cases n:1+D.la (rA z j)=0
 ·have h:D.la (rA z j)=-1:=by linarith
  have e:=D.B z j;dsimp only at e;rw[h] at e;have p:X0 (D.A<|rA z j)=0:=by nlinarith
  have u:=(D.YN z j).t St.zero (by rw[h,p];linarith[D.v]);have e:|D.t/(D.R*D.jq z j^2)|<=D.μ:=(D.PN z j).f u;have g:=(Ld.o e D.μlim.l).st;have v:TI<|D.t/(D.R*D.jq z j^2):=by rwa[g5.1<|g.b.le D.μlim.st e] at g
  let a:=v.d ((D.nj z j).p 2)<|pZ _<|e6.2<|D.Fn z j;convert (((a.d (D.l.p 3)<|pZ _ D.v.a9).m (D.kv z j).l).d s zA) using 1;have t:=D.pO;have q:0<D.jq z j:=(D.PN z j).d;have hR:=D.Rp;rw[D.θEq];unfold r;field_simp
 have u:=((D.jX z j).l.p 2).add
 <|(D.SY.l.p 2).m<|(D.jW z j).p 2;have d:=s.m<|c.m<|St.o.add l;convert (D.θTiny.m u).d d<|xJ n using 1;have hp:=(St.o.add l).ne n;have hp':=c.ne oz;have q:=(D.g z).ne oz;have E:=D.jQ z j;dsimp only at E;field_simp;rw[gl] at E⊢;linear_combination-D.θ*E
lemma zT(z:Si)(j:F3):TI<|D.zJ z<|rA z j:=by convert (((D.jy z j).m (D.kv z j).l).m ((St.ofNat 2).m<|D.g z).l).m (D.JZ z j).l using 1;let hs:=(D.g z).ne oz;unfold zJ jf jz;field_simp
end
def ep (z e:Si)(i:Lb):=(D.ux e-D.ux z)*D.jn z i/D.r
def Fp (z e:Si)(i:Lb):=((D.ux e+D.ux z)*D.ep z e i+D.r*D.jn z i*(D.M e+D.M z)*(D.M e-D.M z))/(D.z e+D.z z)
def Fh (z e:Si)(i:Lb):=D.ep z e i^2+D.jn z i^2*(D.M e-D.M z)^2-D.s^2*D.Fp z e i^2
variable[dk Si]{z:Si}{j:F3}
lemma KA(e:Si){l:F3}(E:rA z j=rA e l):Ld<|D.ep z e<|rA z j:=by
 let i:=rA z j;let h:=D.e;by_cases M:m (rA z j)=1;case neg=>convert ((D.nj z j).d (D.iq z j)<|by grind).l.m ((D.Ux e).S<|D.Ux z).l using 1;have H:0<D.jq z j:=(D.PN z j).d;unfold ep;field_simp
 have g:0<D.gu z i*D.gu e i:=by let a:=D.gq e l;dsimp only at a;rw[<-E] at a;let u:=((D.gq z j).m a).pos<|i0.2<|Mz (by simp[M])<|D.Fn z j;rw[div_mul_div_comm] at u;rw[iY] at u;exact (div_pos_iff_of_pos_right<|Mp (i0.2 h)<|Mp (D.PN z j).d (D.PN e l).d).1 u
 let w:=D.g z;let v:=D.g e;let p:=w.pos oP;let q:=v.pos oP;let a:=D.z z*D.gu z i;let b:=D.z e*D.gu e i;have K:Ld<|(a+b)*(D.ux e-D.ux z)/D.r:=by
  have G:Ld<|D.gl e i:=by unfold i;rw[E];exact(D.gb e l).2
  convert ((w.l.m (D.gb z j).2).add<|v.l.m G).neg.m ((D.UY e).S<|D.UY z).l using 1;have U:=D.h z j;have Q:=D.h e l;dsimp only[L,θ] at U Q;rw[<-E] at Q;have P:=D.j e;have Z:=D.j z;rw[θ] at P Z;unfold a b i gu gl gc θ;rw[<-ek];apply mul_left_cancel₀ D.J.a9;field_simp;grind
 have L:|a|<=|a+b|:=by
  have H:0<a*b:=by unfold a b;rw[iY];exact Mp (Mp p q) g
  apply lQ _<|AN _;rw[sQ,sQ];nlinarith only[H,Sn b]
 have H:Ld<|a*(D.ux e-D.ux z)/D.r:=Ld.o (by rw[av,av,Am a,Am<|a+b];gcongr) K.st.b.l;convert H.d (w.m<|D.jX z j)<|by simp[M] using 1;let X:=(D.jX z j).ne (by simp[M]);have V:=D.nJ z j;unfold jx at X;have Y:=(iO.1 X).1;unfold ep a i jx;field_simp
lemma Gq(z e:Si)(i:Lb):D.θ*D.s*D.Fp z e i=(D.z e-D.z z)*D.jn z i:=by let hn:=((D.g e).add<|D.g z).ne (zA);let E:=D.j e;let Z:=D.j z;let hr:=D.e;unfold Fp ep;rw[θ] at E Z⊢;grind
lemma V(e:Si){l:F3}(E:rA z j=rA e l):let i:=rA z j
  2*D.z z*(D.s*D.gu z i*(D.ux e-D.ux z)+D.θ*D.gl z i*(D.M e-D.M z))=D.K i*(D.s^2*(D.ux e-D.ux z)^2+D.θ^2*(D.M e-D.M z)^2-(D.z e-D.z z)^2):=by let Z:=D.h z j;let h:=D.h e l;dsimp only[L] at Z h;rw[<-E] at h;let hn:=(D.g z).ne oz;dsimp only[gu,gl,gc];field_simp;grind[D.j e,D.j z]
lemma TQ(e:Si) {l:F3}(E:rA z j=rA e l):let i:=rA z j
  D.jx z i*D.ep z e i+D.gl z i*(D.M e-D.M z)=D.jf z i*D.Fh z e i:=by let i:=rA z j;let hn:=D.nJ z j;let hs:=(D.g z).ne oz;let t:=D.J;let hh:=D.e;have g:=D.Gq z e i;have u:=D.V e E;dsimp only[jx,jf,Fh,ep] at u⊢;rw[θ] at g u⊢;field_simp;exact Ul t.a9 zP
end
def jm (r n θ ω:Sc):=θ*r/n^3/ω
variable{n X l k C S t W P T A B s G Z d J r j:Sc} in
set_option maxHeartbeats 2300000 in
lemma jM (Y:S≠0)(H:d≠0)(q:r≠0) (ho:0<j) (Q:n≠0) (u:n^2*(X^2+t^2*W^2)+l^2=1) (v:l=1-k*C) (c:S*C=1+t^2*P+T*Z) (a:X*A+l*s=T*k/(2*n^2*S)*B) (b:B=A^2+n^2*s^2-t^2*G^2) (p:A=J*n/r) (D:d=1-T*Z/2):let i:=Z-l*(X*A-l*s)/4
  let m:=jm r n T j
  let U:=m*n^2*t^2*l
  (X*J+r/n*l/d*(Vj T (s+Z)-Vj T Z))/j*(4*d*(1+t^2*P+T*i))=d*(m*k^2*C^2*(2+l)*B+U*(W^2*(B-n^2*s^2)-X^2*G^2))-s^2*(U*P+m*n^2*T*l*(i+Z/2)):=by
 have h:2*k*C=k^2*C^2*(2+l)+n^2*l*(X^2+t^2*W^2):=by rw[v] at u⊢;linear_combination-(1-k*C)*u
 have E:(X*J+r/n*l/d*(Vj T (s+Z)-Vj T Z))/j=jm r n T j/(4*d)*(d*(2*k*B/S)-l*n^2*s^2):=by
  have e:X*J=(T*k/(2*n^2*S)*B-l*s)*r/n:=by rw[d5 Q,<-eQ q,<-eq_sub_iff_add_eq.2 a,p];ring
  rw[e];unfold jm Vj;field_simp;rw[D];ring
 have K:2*k*B/S*(1+t^2*P+T*(Z-l*(X*A-l*s)/4))=k^2*C^2*(2+l)*B+n^2*t^2*l*(W^2*(B-n^2*s^2)-X^2*G^2)+l*n^2*s^2:=by field_simp at a⊢;linear_combination 4*S*B*h-8*k*B*c+2*l*(2*S*n^2*X^2*b+2*S*n^2*s^2*u+(X*A-l*s)*a)
 dsimp only;rw[E,i1,i1,eQ zR];linear_combination 4*d*jm r n T j*(d*K+l*n^2*s^2*D)
section
variable{X:Si->R2}{m h:Lb->O}(D:Ru rA X m)[dk Si]
lemma jg(z:Si)(j:F3):let i:=rA z j
  X0 (D.jn z i)^2*(-m i)^2+D.la i^2=1:=by let h:=(D.jL z j).st.m<|D.jX z j;rw[jx,MD _<|D.nJ z j] at h;have e:=D.B z j;dsimp only at e⊢;rwa[<-(D.gA z j).X0,h.X0,mw] at e
lemma Jw (H:Inc rA X m h) (z:Si) (j:F3):let i:=rA z j
  St (D.jw z i)<|h i:=by
 dsimp[jw];rw[ui<|D.jz z _];convert ((D.Ux z).m<|D.jX z j).add
 <|(D.Jz z j).m<|D.UY z using 1;unfold FQ F cX;linear_combination-H z j
lemma jZ(z:Si)(j:F3){p:O}(H:p*D.r₀=0):let i:=rA z j
  p*(1-m i)*X0 (D.jn z i)^2=0:=by let h:=(D.Jz z j).m (D.jL z j).st;rw[jz,ui,Y8 _<|D.nJ z j] at h;let e:=h.u<|D.rv.m (D.gb z j).2.st;dsimp[ρ,F,α] at e;grind
lemma js (z:Si) (j:F3){w a:Sc}{p:O}(A:St (D.r*D.s*a/w) p) (e:p*D.r₀=0):let i:=rA z j
  St (jm D.r (D.jn z i) D.θ w*D.jn z i^2*a*D.gl z i)<|p*(1-m i):=by
 convert A.m<|D.Jz z j using 1;·dsimp[jm,jz,θ];field_simp
 unfold F α;grind
end
section
def Gi (t m h M L:O):=(M*(2+L)+3*t*(1-m)*h^2/4)/4
variable{X:Si->R2}{m:Lb->O}(D:Ru rA X m)
def Ut (e:Si):=D.ux e
def y (e:Si):=Vj D.θ<|D.M e
variable[dk Si]
lemma Vv (e:Si):St (D.y e) (X e).2:=(D.UY e).V<|(D.θTiny.m<|(D.UY e).l.p 2).d (St.ofNat 4) zA
def Tr:Tl X where
 x e:=D.Ut e-T D.α*D.y e+D.y e
 y:=D.y
 G e:=by simpa[Ut,FQ,cX] using ((D.Ux e).S<|(St.a D.α).m<|D.Vv e).add<|D.Vv e
 S:=D.Vv
end
variable{X:Si->R2}{m h:Lb->O}(D:Ru rA X m)
section
def bq (ω:Sc):=X0<|D.r*D.s*(D.r*D.s)/ω
def n (ω:Sc):=X0<|D.r*D.s*D.s^2/ω
variable[dk Si]{z:Si}{j:F3}{ω:Sc}(hi:Inc rA X m h)(hw:Rn D.r D.s ω)
include hi hw
set_option maxHeartbeats 3500000 in
lemma Jv(e:Si){l:F3}(k:rA z j=rA e l) (hu:Ld<|D.zJ z (rA z j)/ω):let i:=rA z j
  St ((D.jx z i*(D.Ut e-D.Ut z)+D.jz z i*D.gl z i/D.jc z*(D.y e-D.y z))/ω)
  <|(X0 (D.zJ z i/ω)*(2+D.la i)+D.n ω*(1-m i)*(h i^2-(-m i)^2*(cX (X z)^2/2+((cX (X e)+cX (X z))/2)^2)))* ((X e).1-(X z).1)^2/4-D.bq ω*(1-m i)*((X e).2-(X z).2)^2*((X e).2+2*(X z).2)/8:=by
 let i:=rA z j;have t:=D.jL z j;have H:=D.Ux z;have v:=D.Ux e;have Z:=D.UY z;have Y:=D.UY e;have s:=D.g z;have d:=Y.S Z;have r:=D.KA e k;have g:=(((v.add H).m r.st).add<|((D.rv.m t.st).m<|Y.add Z).m d).d ((D.g e).add s) (by norm_num);have T:=(((H.p 2).add<|(D.rv.p 2).m<|Z.p 2).d (s.add St.o)<|by norm_num);change St (D.Be z) _ at T;change St (D.Fp z e i) _ at g;have a:=r.st;have B:=((a.p 2).add<|(t.st.p 2).m<|d.p 2).V
 <|(hw.e.p (zB:2≠0)).m<|g.l.p 2;change St (D.Fh z e i) _ at B;have S:=((D.jX z j).m a).add<|(D.x z j).m d;rw[D.TQ e k] at S;have E:=S.u<|(D.jy z j).m B.l;have P:=a.m<|D.Jz z j;have I:=(v.S H).m<|D.x z j;have o:=P.u (by convert I using 1;have p:=D.e;let q:=D.nJ z j;unfold ep jz;field_simp);have A:St (jm D.r (D.jn z i) D.θ ω*D.K i^2)<|X0<|D.zJ z i/ω:=by convert hu.st using 1;unfold jm zJ i;ring
 have hc:D.z z*D.gc z=1+D.s^2*D.Be z+D.θ*D.M z:=by have x:=s.ne oz;rw[gc];field_simp;linear_combination D.Oy z
 have W:=D.jg z j;have hE:=hi e l;rw[<-k] at hE;have hD:(X e).2-(X z).2=m i*((X e).1-(X z).1):=by unfold i;rw[hE,hi z j];ring
 let⟨U,V⟩:=hw.y D.rv D.v;have w:=hw.d.st;rw[sq] at w V;have w:=D.js z j w V;have hv:=D.js z j hw.right.st U;have b:St (D.Fh z e i)<|((X e).1-(X z).1)^2:=by convert B using 1;simp only[FQ,F,cX,i] at o E hD⊢;dsimp only at W;clear*-W o E hD;grind
 dsimp only[Ut,y];rw[<-aC (D.M e)<|D.M z];have c:=St.ofNat 2;have C:=St.ofNat 4;have L:=D.x z j;have x:=D.jX z j;have K:=D.jv z;have G:=D.θTiny;have f:=Z.S<|(L.m<|(x.m a).S<|L.m d).d C zA;have u:=(St.o.A<|(hw.e.p (zB:2≠0)).m T.l).A<|G.m f.l;have M:=((A.m<|(D.HL z).p 2).m<|c.add L).m b;have Q:=hv.m<|(((D.Jw hi z j).p 2).m<|b.S<|(t.st.p 2).m<|d.p 2).S<|(x.p 2).m<|g.p 2;have J:=((K.m<|M.add Q).S<|(d.p 2).m<|(hv.m T).add<|w.m<|f.add<|Z.d c zA).d ((C.m K).m u) zA;convert J using 1
 ·apply (d5<|((C.m K).m u).ne zA).2;exact jM (s.ne oz) (K.ne oz) D.e hw.p (D.nJ z j) (D.jQ z j) rfl hc (D.TQ e k) rfl rfl rfl
 have P':=b.u B;have p:=D.jZ z j U;have q:=D.jZ z j V;dsimp only[n,bq,i] at*;by_cases h:D.r₀=0
 ·simp[FQ,α,ρ,h];rw[P'];clear*-W E p q;grind
 rw[(e8.1 U).bf h,(e8.1 V).bf h];ring
end
def jF (ω:Sc)(h:Lb->O)(z:Si)(i:Lb):=Gi (D.n ω) (m i) (h i) (X0<|D.zJ z i/ω)<|D.la i
def jR (ω:Sc)(e:Si):=D.n ω*cX (X e)^2*(X e).2^2/16-D.bq ω*(X e).2^3/8
def jb (ω:Sc)(e:Si):=-D.n ω*(cX (X e)^2*(X e).2^2+2*cX (X e)^3*(X e).2)/16+D.bq ω*(X e).2^3/8
variable[dk Si]{T:Sc}
set_option maxHeartbeats 1500000 in
lemma Jf (H:Inc rA X m h) (w:Rn D.r D.s T) (z:Si) (j:F3) (u:Ld<|D.zJ z (rA z j)/T):let i:=rA z j
  Fi rA m D.Tr T (D.jR T) (D.jb T) i<|D.jF T h z i:=by
 let i:=rA z j;let M:=-D.jx z i;let F:=D.jF T h z i;let C:=D.n T/8*(cX (X z)*h i^2-2*m i^2*cX (X z)^3)-3*D.bq T*(1-m i)*m i*(X z).2^2/8;refine⟨M,D.Tr.y z-M*D.Tr.x z,F*(X z).1^2-(D.jR T z+D.jb T z*m i)+C*(X z).1,-2*F*(X z).1-C,?_,?_⟩;·simpa[M] using (D.jX z j).neg
 intro e l E;have p:=H e l;rw[E] at p;have x:=D.Jv H w e E.s u;dsimp only at x;convert x using 1
 ·apply cA (·/T);have hn:=D.nJ z j;have hc:=(D.jv z).ne oz;dsimp only[Tr,M,jx,jz,i];field_simp;rw[jn];field_simp;ring
 dsimp[F,C,jR,jb,jF,Gi,cX,i];rw[p,H z j];ring
end Ru
variable{X:Si->R2}{m h:Lb->O}
def Us.o (u:Us rA)i:=(u i).choose
def Us.T (u:Us rA)i:=(u i).bl.choose
lemma Us.tH (u:Us rA) (i:Lb):rA (u.o i) (u.T i)=i:=(u i).bl.bl
namespace Ru
variable(D:Ru rA X m)
def zt (u:Us rA)(i:Lb):=D.zJ (u.o i) i
def ph (u:Us rA)(h:Lb->O)(ω:Sc)(i:Lb):=D.jF ω h (u.o i) i
variable[dk Si]{o:Sc}
set_option maxHeartbeats 2500000 in
lemma NV(u:Us rA)(h:Lb->O)(hw:Rn D.r D.s o)(U:∀i,Ld<|D.zt u i/o) (hu:ef D.r D.s o≠0∨RG D.r D.s o≠0∨∃i,X0 (D.zt u i/o)≠0):es rA m h<|D.ph u h o:=by
 let w:=D.s/D.r/o;let W:=X0 w;let E:=X0<|D.r*D.s*D.r^2/o;let C (x y:O):=if Ld w then x=W*y else y=0;have P{x y:Sc}{a b:O}(H:St x a)(G:St y b)(p:x=w*y):C a b:=by
  unfold C;split;·rename_i h;apply H.u;rw[p];exact h.st.m G
  rename_i h;by_contra T;apply h;have t:=H.d G T;rw[p,iN _<|G.ne T] at t;exact t.l
 have S:C E<|D.ρ^4:=P hw.left.st (D.rv.p 4) (by unfold w;have:=D.e;field_simp);let b:=D.α-1;let c:=D.ρ^2;let l:=D.la;let Z i:=X0<|D.zt u i/o;have Q (i:Lb):∃k:O,k*l i=1+b*m i/\k^2=(1+b*m i)^2+c*m i^2/\ C (Z i) (k^3*(1-l i)^2)/\Z i*k*(1*(1+l i))^2=E*((-m i)^2)^2:=by
  let z:=u.o i;let j:=u.T i;have I:rA z j=i:=u.tH i;let J:=D.JZ z j;let L:=D.x z j;let K:=D.kv z j;let B:=D.jW z j;let X:=D.jX z j;have A:=D.jQ z j;have h:=D.nJ z j;have e:=(J.m L).u<|D.Jz z j;dsimp only at A J L K X;rw[I] at A J L K X h e B;have p:=(X.p 2).A<|(hw.e.p (by decide:2≠(0:N))).m<|B.p 2;let k:=-(1-m i)/D.fy i;have x:k*l i=1+b*m i:=e.t (by unfold F b;ring);refine⟨k,x,?_,P (U i).st ((J.p 3).m<|K.p 2)<|by have:=D.e;unfold zt zJ θ jz w z;field_simp,?_⟩
  ·rw[<-x];apply (J.p 2).u;convert (((J.m L).p 2).add<|(D.rv.p 2).m p) using 1;·unfold jz;field_simp;grind
   unfold c;ring
  apply (((U i).st.m J).m<|((D.HL z).m<|St.o.add L).p 2).u;convert hw.left.st.m<|p.p 2 using 1;unfold zt zJ θ jz;change D.r*D.s*D.r*D.K i^2/D.jn z i^3/o*_*_=_;have ho:=hw.p;rw[gl] at A⊢;field_simp;grind
 have H:ef D.r D.s o≠0∨RG D.r D.s o≠0∨D.ph u h o≠0:=by
  by_contra! H;have t:=H.2.1;have v:D.n o=0:=by unfold n;unfold RG at t;linarith
  obtain⟨i,d⟩:=(hu.au<|su.2 H.1).au<|su.2 t;have e:=D.B (u.o i)<|u.T i;dsimp only at e;rw[u.tH] at e;have P:D.ph u h o i=0:=cF H.2.2 i;rw[ph,jF,Gi,v] at P;unfold zt at d;have G:2+D.la i≠0:=by nlinarith only[e,Sn<|X0<|D.A i]
  simpa[d,G] using P
 by_cases L:Ld w;case neg=>
  have r:D.r₀=0:=by unfold C ρ at S;simp[L,D.v.a9] at S;exact S
  refine .UP _ _ H<|λi hm=>?_;obtain⟨k,x,_,p,t⟩:=Q i;have N:k≠0:=by unfold b α at x;grind
  have Y:l i=1:=by unfold C at p;simp[L,N] at p;grind
  rw[Y] at t x;change (1-m i)*Gi (D.n o) (m i) (h i) (Z i) (l i)=_;rw[Y];unfold b α at x;unfold E at t;unfold Gi ef RG n;clear*-t x r;grind
 have g:D.n o=0:=by have e:=P hw.right.st ((D.rv.p 2).m (hw.e.p (by decide:2≠(0:N))).st) (by unfold w;have:=D.e;field_simp);simpa[C,L,n] using e
 simp only[C,gX L] at S Q;have M(i):D.ph u h o i=Z i*(2+l i)/4:=by rw[ph,jF,Gi,g];unfold Z l zt;ring
 have A:W*D.ρ^4≠0∨D.ph u h o≠0:=by unfold ef RG at H;change _*E≠0∨_*D.n o≠0∨_ at H;grind
 have w:W≠0:=by intro e;apply (A.au<|by simp[e]);ext i;let⟨k,_,_,p,_⟩:=Q i;rw[M,p,e];simp
 refine .finite 1 b c (2/W) oz ?_ ?_
 ·intro i;let⟨k,x,y,p,_⟩:=Q i;rw[M,p,<-y,<-x];rw[<-x] at y;field_simp;clear*-y;grind
 by_cases V:D.r₀=0
 ·have f:=A.au (by simp[ρ,V]);obtain⟨i,X⟩:=vU.1 f;let z:=u.o i;obtain⟨j,mj,s⟩:=D.UG z;let k:=rA z j;have L:l k=1:=by
   have p:X0 (D.A<|rA z j)=0:=by have h:=D.NS z j;grind[ρ]
   have q:=D.B z j;have t:=St.zero.le (D.YN z j) s.le;simp only[p,g6 (by decide:2≠(0:N)),za,tB,b7] at q t;unfold l k;nlinarith only[q,No t D.v]
  refine .inr ⟨by simp[c,ρ,V],fo zA w,z,⟨u.T i,by unfold z;rw[u.tH];exact X⟩,j,?_,?_⟩;·let⟨_,_,_,p,_⟩:=Q k;rw[M,p,L];ring
  ·unfold b α;grind
 ·left;unfold c ρ;let q:=D.v;positivity
variable[FT Si][FT Lb]
include D in
lemma ja (p:Inc rA X m h) (G:Go rA X m h) (u:Us rA):aH rA X m h:=by
 let t (i:Lb):TI<|D.zt u i:=by let H:=D.zT (u.o i)<|u.T i;rwa[u.tH] at H
 let⟨w,W,s,U⟩:=MX (D.zt u) D.rv.l D.SY D.e D.J t;have F (i:Lb):Fi rA m D.Tr w (D.jR w) (D.jb w) i<|D.ph u h w i:=by have H:=D.Jf p W (u.o i) (u.T i) (by rw[u.tH];exact s i);dsimp at H;rwa[u.tH] at H
 let⟨f,g,P⟩:=Fi.r p G u W.u W.p.a9 F;exact⟨f,g,D.ph u h w,P,D.NV u h W s U⟩
end Gm.Ru
abbrev Ee{P l}[FT P][FT l][dk P]{q}{p}{X:P->R2}{m h:l->R}(S:PH ph PA q)s (B:Bp S p X m)H (G:Go p X m h)(u:∀i,∃e r,p e r=i):=show∃_,_ from let⟨A⟩:=Gm.o s B;A.ja H G u
end Ag
namespace FR
open Ag in
lemma DJ(win:∀{η}(S:PH Ag.ph Ag.PA η),WI S):type_of%@Erdos104.erdos_104:=by apply YX;intro E e;by_contra! h;obtain⟨η,_,S,s⟩:=Ag.o (Hp e) (λK=>by
  let d:=(E/2)^3/12/2;obtain⟨N,n⟩:=eg<|4/d;obtain⟨F,f,c⟩:=h<|max (K+1) N;let⟨G,D,H⟩:=ik F (Opp F.Pn) c.le;rcases H with H|H;case inr=>exact⟨G,lM f,D,H⟩
  choose! u hu v hv L using H;have P:Par G u v:=λw W=>⟨hu w W,hv w W,by have:=(L w W).1;grind[dist_self],(L w W).2⟩;let⟨q,T,B,b,t⟩:=AC P (λ_=>0) (Hp e) (by change 0<#F.Pn;omega) D;let⟨A,a,l⟩:=ik ((G:Fm).P T B) (λw=>v w=q) b;have s:A.CN⊆G.CN:=A.u.t B;have z:#A.CN<=4*#F.Pn:=by
   rcases l with l|l;·exact(P.c _ _ {q} s<|λw W=>⟨hu _<|s W,mem_singleton.2<|l w W⟩).t<|by simp;omega
   apply CI (f:=v)<|λw W=>hv _<|s W;intro p _;by_cases r:q=p;·subst p;simp[filter_false_of_mem l]
   apply (P.c _ (F.Pn.filter λx=>dist x q=2/\dist x p=2) {p} ((fu ..).t s) ?_).t;·simpa using NM 2<|cd r 2 F.Pn
   intro w W;let⟨W,V⟩:=mf.1 W;let⟨i,I,M,X,_⟩:=t w<|A.u W;exact⟨mf.2 ⟨hu _<|s W,by grind[L i I],by grind[L w<|s W]⟩,mem_singleton.2 V⟩
  have p:d>0:=zR;have g:4<d*#F.Pn:=by rw[mc,<-Di p];exact n.te<|CL.2<|Lx f
  have Z:(#A.CN:R)<=4*#F.Pn:=by exact_mod_cast z
  change d*(#F.Pn:R)^2<=(#A.CN:R) at a;linarith only[a,Z,mul_lt_mul_of_pos_right g<|N0.cast_pos.2<|show 0<#F.Pn from zX]);exact ij (Ag.Ee S s) zP
namespace Ay
section
variable{Ω:N->Type*}[∀n,FT<|Ω n]{π:Pm Ω}
abbrev AZ (Ω:N->Type*):=∀n,Ω n->Prop
abbrev Oj (Ω:N->Type*):=∀n,(Ω n->Prop)->R
def Lh (A:AZ Ω):Vs Ω:=λn x=>AI<|A n x
def eval (J:Oj Ω)(A:AZ Ω):N->R:=λn=>J n<|A n
def Stb (π:Pm Ω)A:=Inv π<|Lh A
structure Opt(π:Pm Ω)(J:Oj Ω)(A:AZ Ω):Prop where
 s:Stb π A
 xi:∀B,Stb π B->lim (eval J B)<=lim (eval J A)
def UP (J:Oj Ω)K:=∀n A,|J n A|<=K
omit[∀n,FT<|Ω n] in
lemma gB(A:AZ Ω):BD (Lh A) 1:=λ_ _=>(bF<|gN _).le.t<|gL _
omit[∀n,FT<|Ω n] in
abbrev UP.c{J}{K}(h:UP J K)(A:AZ Ω):=show Lf (eval J A) U _ from lB (.fa λn=>h n _)
lemma Stb.all(h:Pm Ω):Stb h<|λ_ _=>True:=Na.r _
def Dy (j:N):R:=(1/(2:R))^j
lemma DY(j):0<Dy j:=by unfold Dy;simp
lemma dZ:Lf Dy aT<|Y5 0:=tendsto_pow_atTop_nhds_zero_of_lt_one zB zA
lemma Zl(H){J}{K}(h:UP J K):∃A:AZ Ω,Opt H J A:=by
 let S:=(λA=>lim<|eval J A) ''{A|Stb H A};let s:S.Nonempty:=⟨_,_,Stb.all H,rfl⟩;let w:BddAbove S:=⟨K,by rintro _⟨A,_,rfl⟩;exact ot (h.c A) (.fa λn=>(LA<|eval J A n).t<|h n<|A n)⟩;let b:=sSup S;let x (j:N):∃A,Stb H A/\b-Dy j<lim (eval J A):=by grind[fZ s<|fY b<|DY j]
 choose A v a using x;let p:=λj n=>Av (BQ H<|Lh<|A j) (Lh<|A j) n<=Dy j/\b-Dy j<eval J (A j) n;let W (j):Uq λn=>p j n:=(Na.eventually (v j)<|DY j).a4<|(To.1<|h.c<|A j).1 _<|a j;let⟨P,q,V⟩:=sw p W;let B:=λn=>A (P n) n;let T:Lf (λn=>Dy<|P n) U<|Y5 0:=dZ.cp q;use B,?_,?_
 ·apply Sq (.fa<|DN _ _) _ T;exact V.m λn Q=>(Q (P n) LR).1
 ·intro C c;apply(le_csSup w ⟨C,c,rfl⟩).t;let l:=T.const_sub b;rw[Sz] at l;exact lO l (h.c B)
  <|V.m λn Q=>(Q (P n) LR).2.le
lemma FM[∀n,dk<|Ω n](f:Vs Ω){b}(B:0<b):∃r:R,0<r/\r<b/\∀π,Inv π f->Stb π (λn x=>f n x<r):=by
 let a:=λt n=>Fq λx=>f n x<t;let c:=λt=>lim<|a t;let z (t):r4 (a t) U<|Y5<|c t:=Im (λ_=>fQ _)<|λ_=>mS ly λ_ _=>gL _;let C:Monotone c:=λt u v=>oo (z t) (z u) λn=>eL λ_ _=>ga zP;let⟨r,H,L⟩:=(C.countable_not_continuousAt.dense_compl R).exists_between B;let G:cy c r:=zP;refine⟨r,L.1,L.2,λπ h=>Na.V ?_⟩;intro e E;let J:r4 id (𝓝[>](0:R))<|Y5 0:=lW r6;let I:=J.const_add r;let K:=J.const_sub r;rw[b7] at I;rw[Sz] at K;let⟨d,D,P⟩:=(((To.1 ((G.tendsto.cp I).bo<|G.tendsto.cp K)).2 e<|by simp[E]).a4 c5).ah;let v:0<d:=P;let W:=((z<|r+d).bo<|z<|r-d).add<|Na.s (r:=1/d) h;apply f1<|(To.1 W).2 e (by simpa using D);intro n p;apply Ln _ p.le;unfold a Fq Av;rw[mx,<-Ed,<-Ea];apply eL;intro x _;unfold Lh BQ;rw[i1,one_mul];apply show∀a b r:R,|AI (b<r)-AI (a<r)|<=AI (a<r+d)-AI (a<r-d)+|b-a|/d from ?_;clear*-v;intro a b r;by_cases U:|b-a|<d
 ·have V:=dN (AN<|b-a) v.le;let L:=i2.1 U;grind[AI]
 ·let q:1<=|b-a|/d:=by rwa[le_div_iff₀ v,one_mul,<-gk]
  grind[AI]
def JL (A B:AZ Ω):AZ Ω:=λn x=>A n x/\B n x
def oM (A:AZ Ω):AZ Ω:=λn x=>¬A n x
lemma fJ(p q P Q):|AI (p/\q)-AI (P/\Q)|<=|AI p-AI P|+|AI q-AI Q|:=by grind[AI]
lemma Stb.c{A}(h:Stb π A):Stb π<|oM A:=by rwa[Stb,Inv,Na,show Av _ _=Av (BQ π<|Lh A) (Lh A) by funext n;apply Ec rfl;grind[BQ,Lh,oM]]
lemma Stb.i{A B}(a:Stb π A)(b:Stb π B):Stb π<|JL A B:=by let h:=sP a b;rw[b7] at h;apply SQ (DN _ _) _ h;intro n;unfold Av;rw[<-Ea];exact eL λ_ _=>fJ ..
section
variable{f:Vs Ω}(h:Inv π f)
include f h
lemma Inv.p{c}(H:R->R)(F:∀x y,|H x-H y|<=c*|x-y|):Inv π<|λn x=>H<|f n x:=by apply SQ (DN _ _) _<|Na.s (r:=c) h;intro n;unfold Av;rw[mx];exact eL λ_ _=>F ..
lemma Inv.a:Inv π<|λn x=>|f n x|:=h.p (c:=1) _ zP
abbrev Inv.s r:=h.p (λx=>r*x) λx y=>by rw[<-mb,Am]
end
lemma Inv.add{f g}(h:Inv π f)(p:Inv π g):Inv π<|λn x=>f n x+g n x:=by let H:=sP h p;rw[b7] at H;apply SQ (DN _ _) _ H;intro n;unfold Av;rw[<-Ea];grind[BQ,eL]
end
abbrev RO (Ω:N->Type*):=∀n,Ω n
section
variable{Ω:N->Type*}[∀n,FT<|Ω n]
def Sm (r:RO Ω)(f:Vs Ω):N->R:=λn=>f n<|r n
def HR r (f:Vs Ω):=(lim<|Sm r f:R)
def mov (π:Pm Ω)(r:RO Ω):RO Ω:=λn=>π n<|r n
def TY (P:RO Ω->Prop):Prop:=∀e:R,0<e->∃A:AZ Ω,(Uq λn=>Fq (A n)<=e)/\∀r:RO Ω,(Uq λn=>¬A n (r n))->P r
lemma UM(S:FS N):∑i∈S,Dy i<=2:=(summable_geometric_two.sum_le_tsum S<|λi _=>(DY i).le).tq tsum_geometric_two
lemma CY(j k):Dy (j+k)=Dy j*Dy k:=fp ..
variable{P Q:RO Ω->Prop}
lemma TY.o(h:∀r,P r):TY P:=λε e=>⟨λ_ _=>False,.fa<|λn=>by simp[Fq,AI,e.le],zP ⟩
lemma TY.mono(h:TY P)(h':∀r,P r->Q r):TY Q:=λε e=>let⟨A,hA,hp⟩:=h _ e;by tauto
lemma TY.and(p:TY P)(q:TY Q):TY<|λr=>P r/\Q r:=by
 intro ε e;let⟨A,a,hp'⟩:=p _<|Hp e;let⟨B,b,hq'⟩:=q _<|Hp e;use λn x=>A n x\/B n x,?_,?_;·exact f2 a b λn hn hn'=>(fq ..).t zP
 ·aesop
lemma TY.mov(h:TY P)(H):TY<|λr=>P<|Ay.mov H r:=by exact λε e=>let⟨A,a,p⟩:=h _ e;⟨λn x=>A n _,a.m λn q=>(fP _ _).le.t q,λr Q=>p _ Q⟩
lemma Un(A:N->AZ Ω)(c:N->R){e}(C:∀j,Uq λn=>Fq (A j n)<=c j)(s:∀S:FS N,∑j∈S,c j<=e):∃B:AZ Ω,(Uq λn=>Fq (B n)<=e)/\∀r:RO Ω,(Uq λn=>¬B n (r n))->∀j,Uq λn=>¬A j n (r n):=by
 let⟨H,h,v⟩:=sw _ C;use λn x=>∃j∈k8<|H n+1,A j n x,?_,?_;·exact f1 v λn p=>(Qd _<|λj=>A j n).t<|(ss zP).t<|s _
 ·intro r P j;grind[f2 P<|h.ev<|ET j]
abbrev TY.nat{T:N->RO Ω->Prop}(h:∀j,TY<|T j):=show TY _ by
 intro E e;choose A hA hT using λj=>h j _<|Mp (Hp e)<|DY j;let s (S:FS N):∑j∈S,E/2*Dy j<=E:=by rw[<-MS];exact(Y6 (UM S) zR).t zD
 let⟨B,b,u⟩:=Un A _ hA s;use B,b,λr H j=>hT j r<|u r H j
lemma TY.all{P:Type*}[dW P]{T:P->RO Ω->Prop}(h:∀i,TY<|T i):TY<|λr=>∀i,T i r:=by
 rcases isEmpty_or_nonempty P with H|H;·exact .o ze
 let⟨f,F⟩:=i3 P;apply(TY.nat<|λj=>h _).mono;intro r p i;obtain⟨j,rfl⟩:=F i;exact p j
lemma TY.exists[∀n,dk<|Ω n](h:TY P)(A:AZ Ω){D}(d:0<D)(a:Uq λn=>D<=Fq (A n)):∃r:RO Ω,P r/\Uq λn=>A n<|r n:=by let⟨B,b,hp⟩:=h _<|Hp d;let r:=λn=>sC<|λx=>A n x/\¬B n x;have he:Uq λn=>A n (r n)/\¬B n (r n):=f2 a b λn ha hb=>sy (p:=λx=>A n x/\¬B n x) (by by_contra! h';linarith[rq h']);aesop
abbrev TY.T{A:N->AZ Ω}{C}(c:0<=C)(h:∀j,Uq λn=>Fq (A j n)<=C*Dy j):=show TY _ by
 intro E e;let t:=(dZ.cm C).mul_const 2;rw[tB,tC] at t;let⟨m,M⟩:=((To.1 t).2 _ e).ah;let s (S:FS N):∑j∈S,C*Dy (m+j)<=E:=by simp[CY,<-ma,<-MS];exact(Y6 (UM S)<|mn c (DY m).le).t M.le
 let⟨B,b,H⟩:=Un (λj=>A<|m+j) _ ze s;exact⟨B,b,λr p=>f1 (ET m)<|λj J=>by simpa[uh J] using H r p<|j-m⟩
abbrev TY.r{A:AZ Ω}(h:Lf (λn=>Fq<|A n) U _):=show TY _ by exact λε e=>⟨A,((To.1 h).2 _ e).m λ_ H=>H.le,λ_ p=>p⟩
omit[∀n,FT<|Ω n] in
lemma BD.m{f}{M}(F:BD f M)(r:RO Ω):Lf (Sm r f) U<|Y5<|HR r f:=lB (.fa λn=>F n _)
omit[∀n,FT<|Ω n] in
lemma BD.H{f}{M}(F:BD f M)(r:RO Ω):|HR r f|<=M:=ot (F.m r).abs (.fa λn=>F n _)
lemma TY.f{f:Vs Ω}{M}(h:Uq λn=>BL f n<=M):TY<|λr=>Lf (Sm r f) U<|Y5<|HR r f:=by
 intro ε e;obtain⟨J,j,hJ0⟩:=(((To.1<|TA.ai _).2 _ e).a4<|Eg 0).ah;use λn x=>J< |f n x|,?_,?_;·exact f1 h<|λn H=>let p:(0:R)<J:=zG;(fv p zB zP).t<|(DO H zG).t zG
 ·exact λr P=>lB<|P.m λ_ H=>LN H
lemma Na.Ty{f g:Vs Ω}(h:Na f g):TY<|λr=>Lf (λn=>f n (r n)-g n (r n)) U<|Y5 0:=by
 let t (j):=by let H:=sS h<|Dy j;rw[zd] at H;exact SQ (λ_=>fQ _) (λn=>qD _ _ n<|DY j) H
 apply(TY.nat
 <|λj=>TY.r<|t j).mono;exact λr p=>qu.2<|λε e=>f1 (p (((To.1 dZ).2 _ e).ah).choose)<|by grind[de]
def LG (F:N->Vs Ω)(g:Vs Ω)(r:RO Ω):Prop:=∀e:R,0<e->∀ᶠ j in aT,Uq λn=>|F j n (r n)-g n (r n)|<e
lemma Prf.Ty{F}{g:Vs Ω}(h:Prf F g):TY<|LG F g:=let t i:TY<|λr=>∀ᶠ j in aT,Uq λn=>|F j n (r n)-g n (r n)|<=Dy i:=λE e=>let⟨m,M⟩:=h _ (DY i) _ e;let⟨P,H,v⟩:=sw _ M;⟨λn=>(λk n x=>∃j:N,m<=j/\j<=k/\Dy i< |F j n x-g n x|) (P n) n,v.m<|ze,λr p=>f1 (ET m)<|λj J=>f2 p (H.ev<|ET j)<|λn q hjn=>zP⟩;(TY.nat t).mono<|λr p E e=>let⟨i,hi⟩:=((To.1 dZ).2 _ e).exists;(p i).m λ_ J=>J.m zb
end
open Y3
section
variable{Ω:N->Type*}[∀n,FT<|Ω n]
structure Pl(Ω:N->Type*) where
 x:Pm Ω
 y:Pm Ω
 c:∀n,Commute (x n)<|y n
def Jq π (b:gM):=(if b then π else EK π:Pm Ω)
def Sg (b:gM)(i:N):ZZ:=if b then i else-(i:ZZ)
def RN (f:ZZ×ZZ->R)u v i:=(𝔼 b∈k8 i,𝔼 a∈k8 i,f (Sg u a,Sg v b):R)
def Rm f c:=∀u v:gM,Lf (RN f u v) aT<|Y5 c
def rf (f:ZZ×ZZ->R)k p:=(RN (λq=>f<|q+p) t8 t8 k:R)
def GH f c:=Rm f c/\∀e:R,0<e->∃k:N,0<k/\∃d:R,|d|<e/\Rm (λp=>|rf f k p-c|) d
def HG f c:=Rm f c/\(0<c->∃g b,GH g b/\∀p,f p<=0->g p<=b-c/2)
namespace Pl
variable(T:Pl Ω)
def tr (p:ZZ×ZZ):Pm Ω:=λn=>T.x n^p.1*T.y n^p.2
def fld r f p:=(HR (mov (T.tr p) r) f:R)
def Re f u v i:=(sH (Jq T.y v) (sH (Jq T.x u) f i) i:Vs Ω)
def q f k:=(T.Re f t8 t8 k:Vs Ω)
omit[∀n,FT<|Ω n] in
lemma l(p q)(n):T.tr (p+q) n=T.tr p n*T.tr q n:=by simp[tr,p5,zpow_add];grind[ma,ma<|T.x n^q.1,((T.c n).zpow_zpow q.1 p.2).eq]
omit[∀n,FT<|Ω n] in
abbrev a(r)(f)(p q):=show T.fld _ f q=T.fld r f (q+p) by rw[fld,fld,show mov (T.tr q) (mov (T.tr p) r)=mov (T.tr<|q+p) r by grind[mov,T.l,q6]]
omit[∀n,FT<|Ω n] in
lemma m(h:Pm Ω)(u)(a n:N):h n^Sg u a=Jq h u n^a:=by cases u<;>simp[Jq,Sg,EK]
omit[∀n,FT<|Ω n] in
lemma V{f}{M}(F:BD f M)(m:0<=M) (u v)(i):BD (T.Re f u v i) M:=(F.a m _ i).a m _ i
end Pl
omit[∀n,FT<|Ω n] in
lemma Pl.h(T:Pl Ω)(r:RO Ω){f}{M}(F:BD f M) (u v:gM)(i:N):HR r (T.Re f u v i)=RN (T.fld r f) u v i:=by apply sW;change Lf (λn=>T.Re f u v i n _) U _;simp[λf u v i n x=>show T.Re f u v i n x=RN (λp=>f n<|T.tr p n x) u v i by simp[Re,sH,shf,RN,tr,q6,m]];exact tA _<|λb=>tA _<|λa=>F.m _
section
variable{f g h:Vs Ω}{M:O}{T:Pl Ω}
structure Pred(T:Pl Ω)(f g:Vs Ω)(M:R):Prop where
 i:BD f M
 u:BD g M
 W:∃h:Vs Ω,BD h M/\PJ T.x f h/\PJ T.y h g/\Spd T.x f h/\Spd T.y h g
lemma pe[∀n,dk<|Ω n](T)(F:BD f M):∃g,Pred T f g M:=let⟨h,H,p,q⟩:=F.p T.x;let⟨g,G,u,v⟩:=H.p T.y;⟨g,F,G,h,H,p,u,q,v⟩
lemma Inv.V{H}(h:Inv H f)(z:ZZ):Inv (λn=>H n^z) f:=by cases z with
 |ofNat j=>exact h.t _
 |negSucc j=>exact h.i.t _
lemma Spd.o{H}(h:Spd H f g)(u):Prf (sH (Jq H u) f) g:=by cases u;exact h.r;exact h.F
namespace Pred
variable[∀n,dk<|Ω n](h:Pred T f g M)
abbrev c (h:Pred T f g M):=let⟨_,_,_,q,p,_⟩:=h.W;q.t p.c<|λn=>(T.c n).symm
abbrev V (h:Pred T f g M):=let⟨_,_,_,_,_,q⟩:=h.W;q.c
lemma F(h:Pred T f g M):TY<|λr=>∀p:ZZ×ZZ,T.fld r g p=HR r g:=TY.all<|λp=>let b:BD (BQ (T.tr p) g) M:=λn x=>h.u n _;(show Inv (T.tr p) g by exact(Na.m ((c h).V p.1)<|λn=>T.y n^p.2).trans<|(V h).V p.2).Ty.mono λr H=>ek.1<|lU ((b.m r).bo<|h.u.m r) H
lemma e(h:Pred T f g M):TY<|λr=>Rm (T.fld r f)<|HR r g:=by apply TY.all;intro u;apply TY.all;intro v;let⟨z,b,_,_,p,q⟩:=h.W;let L:Prf (T.Re f u v) g:=(q.o v).c<|nr (p.o u) h.i b;apply L.Ty.mono;intro x Q;apply Metric.tendsto_nhds.2;intro t H;apply f1<|Q _<|Hp H;intro i P;rw[de,<-T.h x h.i];exact oL (ot (((T.V h.i h.i.l _ _ _).m x).bo<|h.u.m x).abs<|P.m λ_ h=>h.le)<|Hl H
omit[∀n,dk<|Ω n] in
lemma r(h:Pred T f g M):Ar (T.q f) g:=let⟨_,_,p,q,_⟩:=h.W;p.q q
end Pred
end
variable{f g:Vs Ω}{T:Pl Ω}{M:O}
def DV (T:Pl Ω)(f g:Vs Ω)(k:N):Vs Ω:=λn x=>|T.q f (k+1) n x-g n x|
namespace Pred
variable[∀n,dk<|Ω n]
lemma v(h:Pred T f g M)(k):BD (DV T f g k)<|2*M:=λn x=>by rw[DV,abs_abs];exact(As ..).t ((aA (T.V h.i h.i.l t8 t8 (k+1) n x)
 <|h.u n x).t zD)
omit[∀n,dk<|Ω n] in
lemma l(h:Pred T f g M){E}(e:0<E):∃k,Uq λn=>BL (DV T f g k) n<=E:=by
 let j:=((h.r _ e).a4<|Eg 0).ah;rcases j with _|k;·omega
 ·use k;grind[BL,DV,Av]
lemma D(h:Pred T f g M){r}(c:∀p,T.fld r g p=HR r g)(k)(p):T.fld r (DV T f g k) p=|rf (T.fld r f) (k+1) p-HR r g|:=by
 let s:=mov (T.tr p) r;let E:T.fld r (DV T f g k) p=|HR s (T.q f<|k+1)-HR s g|:=sW<|(((T.V h.i h.i.l _ _ _).m s).bo<|h.u.m s).abs;let e:HR s g=HR r g:=c p;rw[E,e,Pl.q,T.h s h.i,rf];exact cA (λq=>|RN q t8 t8 (k+1)-HR r g|)
 <|cK<|T.a r f p
lemma m(h:Pred T f g M){p}(e:0<p):Uq λn=>BL g n<=BL f n+p:=let⟨j,J⟩:=(h.r _ e).ah;f1 J (λn H=>by linarith![(f0.1 (((show|BL (T.q f j) n-BL g n|<=Av _ g n from by unfold BL;rw[<-Ed];exact(Ae ..).t<|eL zP)).t H)).1,(Bn T.y (sH T.x f j) j n).t<|Bn T.x f j n])
lemma y{f g:N->Vs Ω}{C}(H:∀j,Pred T (f j) (g j) M)(c:0<=C)(Q:∀j,Uq λn=>BL (f j) n<=C*Dy j^2):TY<|λr=>∀ᶠ j in aT,|HR r<|g j|<=Dy j:=by
 let e j:Uq λn=>Fq ((λj n (x:Ω n)=>Dy j< |g j n x|) j n)<=(C+1)*Dy j:=let J:=DY j;f2 (Q j) ((H j).m<|pow_pos J 2) λn P H=>by apply(fv J zB<|λ_ X=>X.le).t;rw[DI J];change BL (g j) n<=_;linarith
 exact(TY.T zD e).mono λr p=>f1 p λj J=>ot ((H j).u.m r).abs<|zQ
abbrev hg (h:Pred T f g M):=show TY<|λr=>GH _<|HR r g by
 choose k H using λj=>h.l<|So<|DY j;choose D hD using λj=>pe T<|h.v<|k j;apply(h.e.and<|h.F.and<|(y hD zo λj=>by simpa using H j).and<|TY.nat<|λj=>(hD j).e).mono;intro r⟨u,l,hsmall,hrect⟩;use u;intro ε e;let⟨j,J,K⟩:=(hsmall.a4<|(To.1 dZ).2 _ e).ah;exact⟨k j+1,zG,_,zG,by rw[<-cK<|h.D l<|k j];exact zP ⟩
abbrev h (h:Pred T f g M):=show TY<|λr=>HG _<|HR r g from h.hg.mono λr H=>⟨H.1,zP ⟩
end Pred
variable[∀n,dk<|Ω n](h:Pred T f g M)(t:∀n x,0<=f n x)
include h t
lemma Pred.p:TY<|λr=>HG (T.fld r f) (HR r g)/\∀p:ZZ×ZZ,0<T.fld r f p->0<HR r g:=h.h.and ((by apply TY.all;intro p;apply(((by
 let q (j):TY<|λr=>Dy j<HR r f->0<HR r g:=by
  intro e E;let a:=DY j;let⟨r,R,u,H⟩:=FM g<|Mp E a;let A:=λn x=>g n x<r;let Z:=Lh A;refine⟨λn x=>Dy j<f n x/\A n x,?_,?_⟩
  ·let⟨_,b,p,q,_⟩:=h.W;apply f1<|(To.1 ((q.T b (gB A)<|H _ h.V).add<|p.T h.i (gB A)<|H _ h.c)).1 (r-e*Dy j) zP;intro n hn;let C:𝔼 x,Z n x*g n x<=r:=mS ly λx _=>by by_cases X:g n x<r<;>simp[Z,Lh,A,AI,X]<;>grind
   apply Ln _<|show (𝔼 x,Z n x*f n x)/Dy j<=e from (DI a).2 (by grind);exact fv a (λx=>mn (gN _)<|t n x)<|λx h=>by rw[show Z n x=1 from GE h.2,om];exact h.1.le
  ·exact λr₀ p H=>R.te<|Ge (h.u.m r₀)<|f2 p ((To.1<|h.i.m r₀).1 _ H) λn Q P=>LN<|λu=>Q ⟨P,u⟩
 exact (TY.nat q).mono<|λr p H=>let⟨j,J⟩:=((To.1 dZ).2 _ H).ah;p j J:TY<|λr=>0<HR r f->0<HR r g).mov<|T.tr p).and h.F).mono;intro r⟨l,L⟩ h';rw[<-L p];exact l h'))
end
abbrev Th (Ω:N->Type*):=λn=>Ω n×F3
section
variable{α:Type*}
def complete (A:α×F3->Prop)(x:α×F3):Prop:=∀i,A (x.1,i)
def Lc[FT α](W:α×F3->R)(A:α×F3->Prop):R:=𝔼 x,AI (A x)*W x
def ei (A R:α×F3->Prop)x:=A x/\¬R x
def rv (A R:α×F3->Prop)x:=A x/\R x
lemma ru[FT α](f:α×F3->R):𝔼 x:α×F3,∑i:F3,f (x.1,i)=3*𝔼 x,f x:=by rw[qm,qm,uM,uM f];simp[cf,nm,<-MS];ring
variable{Ω:N->Type*}[∀n,FT<|Ω n][∀n,dk<|Ω n]
def eC (A:AZ<|Th Ω):AZ<|Th Ω:=λn=>complete<|A n
def oj (W:Vs<|Th Ω)(b:R):Oj<|Th Ω:=λn A=>Fq (complete A)-9*b*Lc (W n) A
variable{π:Pm<|Th Ω}{W:Vs<|Th Ω}{A:AZ<|Th Ω}{b K:O}
lemma un1(w:∀n x,1<=W n x)(k:∀n,men W n<=K)(P:0<b)(H:9*b*K<=1/2):∃A,Opt π (oj W b) A/\UP (oj W b) 1/\1/2<=lim (men<|Lh<|eC A):=by
 let Y n A:0<=9*b*Lc (W n) A/\9*b*Lc (W n) A<=1/2:=⟨mn zR<|En λx _=>mn (gN _) zP,(Y6 ((eL λ_ _=>ML zP<|gL _).t<|k n) zP).t H⟩;let u:UP (oj W b) 1:=λn A=>by unfold oj;grind[Y n A,fQ<|complete A,show Fq (complete A)<=1 from expect_le univ_nonempty λ_ _=>gL _]
 let⟨A,a⟩:=Zl π u;let B:AZ<|Th Ω:=λ_ _=>True;refine⟨A,a,u,(Ge (u.c B) (.fa ?_)).t<|(a.xi B<|Stb.all π).t<|oo (u.c A) (gB _).M<|λn=>sub_le_self _ (Y n<|A n).1⟩;intro n;rw[eval,oj,show Fq (complete<|B n)=1 by let T (x):AI (complete (B n) x)=1:=GE<|λ_=>trivial;simp[Fq,T]];grind[Y n<|B n]
end
variable{Ω:N->Type*}[∀n,FT<|Ω n][∀n,dk<|Ω n]{π:Pm<|Th Ω}{W p:Vs<|Th Ω}{A R:AZ<|Th Ω}{b K:O}
lemma De{α}[FT α](A R:α×F3->Prop)(W p:α×F3->O)(b:O)(P:∀x,R x->p x<=2*b*W x):let a:=Fq<|complete A;let c:=Fq<|complete<|ei A R;let j:=a-9*b*Lc W A;let J:=c-9*b*Lc W (ei A R)
  a-c<=2*(J-j)-9*(𝔼 x,AI (rv A R x)*p x-𝔼 x,AI (rv A R x)*AI (complete A x)):=by
 let q:𝔼 x,AI (rv A R x)*p x<=2*b*(Lc W A-Lc W (ei A R)):=by rw[Lc,Lc,<-Ed,mx];apply eL;intro x _;by_cases h:R x<;>by_cases k:A x<;>simp[ei,rv,h,k,AI]<;>grind
 dsimp only;linarith[show Fq (complete A)-Fq (complete<|ei A R)<=3*𝔼 x,AI (rv A R x)*AI _ from by
  let f:=λx=>AI (rv A R x)*AI (complete A x);rw[<-ru f,Fq,Fq,<-Ed];apply eL;intro x _;simp[f,complete,ei,rv,Fin.forall_fin_succ,Fin.sum_univ_succ,AI];grind,q]
structure Et(π:Pm<|Th Ω)(W:Vs<|Th Ω)(b:O) where
 m:AZ<|Th Ω
 p:Vs<|Th Ω
 f:Stb π m
 Bd:BD p 1
 j:Spd π (Lh<|eC m) p
 D:1/2<=lim (men<|Lh<|eC m)
 lo:∀n x,m n x->b*W n x<=p n x
omit[∀n,dk<|Ω n] in
abbrev UN(i:Inv π W)(w)(k:∀n,men W n<=K)(P:0<b)(H):=(by
 let⟨A,a,u,S⟩:=un1 (π:=π) w k P H;let f:=Lh<|eC A;let F:BD f 1:=gB _;let⟨p,v,Q,N⟩:=F.p π;let j:=(by simpa[neg_one_mul,se] using N.c.add<|(Inv.s i b).s<|-1);let⟨r,_,z,s⟩:=FM (λn x=>p n x-b*W n x) P;let V:=s π j;let R:=λn x=>p n x-b*W n x<r;let t (n x)(h:R n x):p n x<=2*b*W n x:=by linarith[h,z,Lm P.le<|w n x]
 let C:=JL A<|oM R;let D:=JL A R;let c:=a.s.i V.c;let J:=oj W b;let Z:=Q.T F (gB D)<|a.s.i V;let e:=((u.c C).bo<|u.c A).cm 2|>.sub (Z.cm 9);let L n:=De (A n) (R n) (W n) (p n) b<|t n;let l (n):Av f (Lh<|eC C) n=men f n-men (Lh<|eC C) n:=by rw[men,men,<-Ed];exact Ec rfl λx _=>bF<|bR.2<|ga<|λh i=>(h i).1
 let B:Na f<|Lh<|eC C:=Na.V λε hε=>f1 ((To.1 e).2 _<|show 2*(lim (eval J C)-lim (eval J A))-9*0<ε by linarith[a.xi C c]) λn d=>(l n).le.t<|(L n).t d.le;refine⟨⟨C,p,c,v,N.left B,?_,?_⟩⟩
 ·rw[<-ek.1<|lU (F.M.bo (gB<|eC C).M)<|by simpa only[Na,cK l] using B];exact S
 ·intro n x X;let T:=LN X.2;grind:Nonempty<|Et π W b)
namespace Et
variable(R:Et π W b)
abbrev c:=R.j.c
end Ay.Et
namespace PH
open Ay
variable{L a t:O}(S:PH L a t)
def th (L t:R):R:=1/(18*(1+2*b L t))
def c{Ω:N->Type*}(w z:Vs Ω):Vs Ω:=λn x=>1+|w n x|+|z n x|
structure Z1 where
 w:Vs S.g
 z:Vs S.g
 u:Spd S.shf (increment S.shf S.first) w
 k:Spd S.shf (increment S.shf S.scn) z
 kj:∀n,BL w n<=b L t
 kk:∀n,BL z n<=b L t
 ke:Et (Ω:=S.t) S.shf (c w z)<|th L t
include S in
lemma ZD:0<=b L t:=(Tz _ 0).t<|S.w 0
include S in
lemma T:0<th L t:=by let h:=S.ZD;unfold th;bound
lemma kq:dk S.Z1:=by
 let⟨w,H,W⟩:=Dx S.shf S.w;let⟨z,p,Z⟩:=Dx S.shf<|λn=>(by apply Ln _<|S.P n;exact eL λf _=>Gs _ _:BL (increment S.shf S.scn) n<=b L t);let P (n x):1<=c w z n x:=(lH<|AN _).t<|lH<|AN _;let m (n):men (c w z) n<=1+2*b L t:=by unfold men c;rw[Ea,Ea,eK];let q:=W n;let Q:=Z n;unfold BL at q Q;linarith
 let⟨R⟩:=UN (((show Inv S.shf<|λ_ _=>1 from Na.r<|λ_ _=>1).add H.c.a).add p.c.a) P m S.T (by let h:=S.ZD;grind[th]);use! w,z,H,p,W,Z,R
namespace Z1
variable{S}(D:S.Z1)
def Se n x:=∀i,D.ke.m n (x,i)
def Md:Vs S.g:=Lh<|eC D.ke.m
lemma nw:Prf (sH S.shf D.Md) D.ke.p:=D.ke.j.F
lemma ki:Prf (λj=>BQ (EK S.shf)<|sH (EK S.shf) D.Md j) D.ke.p:=D.ke.j.W
end PH.Z1
open Ay
abbrev Jy d:=ZMod (2*d+1)×ZMod (2*d+1)
def ti (d:N)(p:Idx):Jy d:=(p.1,p.2)
lemma Nx(d)(p q):ti d (p+q)=ti d p+ti d q:=by simp[ti]
lemma TJ(d):qE (ti d) ↑(Y9 (0,0) d):=λp P q Q e=>let hp':=Mx.1 P;let hq':=Mx.1 Q;let a:=ZMod.intCast_eq_intCast_iff_dvd_sub;by grind[vN ((a p.1 q.1<|2*d+1).1<|cA pY e) zX,vN ((a p.2 q.2 _).1<|cA pQ e) zX]
lemma YC(d):qh (Jy d)=(2*d+1)^2:=by rw[dD,ZMod.card,sq]
def QG (d:N->N):Pl<|λn=>Jy<|d n where x _:=vr (1,0);y _:=vr (0,1);c n:=Equiv.ext<|by simp
lemma OB(d:N->N)(p:Idx)(n:N)(x):(QG d).tr p n x=x+ti _ p:=by change(vr _^p.1) ((vr _^p.2) x)=_;ext<;>simp[ti]
namespace PH
variable{L a T:O}(S:PH L a T)
def d (n:N):N:=(Gh.t L a+1)*#(S.p n).m
abbrev CS n:=Jy<|S.d n
def pl:Pl S.CS:=QG _
def W (n:N)(s:S.t n):S.CS n:=ti _<|(S.p n).S s
def r (n:N):S.CS n->S.t n:=vV<|S.W n
def J n x:=S.W n (S.r n x)=x
lemma kI(n):Ij<|S.W n:=by
 intro x y e;apply qy<|(S.p n).tj x.2 y.2<|TJ _ (bx (by grind[d])<|(S.p n).q x.2) (bx (by grind[d])<|(S.p n).q y.2) e
lemma dK(n)(s):S.r n (S.W n s)=s:=vX (S.kI n) s
lemma Yz(n)(s):S.J n<|S.W n s:=cA _<|S.dK n s
lemma km(p:Idx):Uq λn=>∀s t:S.t n,S.pl.tr p n (S.W n s)=S.W n t↔(S.p n).S s+p=(S.p n).S t:=by
 refine f1 ((S.S.mono_left UL).ev<|ET<|p.1.natAbs+p.2.natAbs) λn hn=>?_;intro s t;rw[pl,OB,W,<-Nx];use ?_,cA _;apply TJ _
 ·let hs:=Mx.1<|(S.p n).q s.2;rw[mem_coe,Mx,d,AM];simp;omega
 ·let ht:=Mx.1<|(S.p n).q t.2;rw[mem_coe,Mx,d,AM];omega
def m (f:Vs S.t):Vs S.CS:=λn x=>if S.J n x then f n<|S.r n x else 0
def q (A:AZ S.t):AZ S.CS:=λn x=>S.J n x/\A n (S.r n x)
def F (n:N):R:=(qh<|S.t n:R)/qh (S.CS n)
lemma x(n):S.F n<=1:=(DI zG).2<|by rw[om];exact_mod_cast qn _<|S.kI n
def j (L a T:R):R:=T/(2*(Gh.t L a+(1:R))+1)^2
section
variable(f:Vs S.t)(n:N)
include f n
lemma Um:∑x,S.m f n x=∑s,f n s:=by rw[<-show ∑x∈lz.image<|S.W n,S.m f n x=∑x,S.m f n x by apply nG<|zG;intro x _ X;let H:¬S.J n x:=λh=>zQ;rw[m,In H],sum_image (S.kI n).injOn];simp[λs=>(by rw[m,ip<|S.Yz n s,S.dK]:S.m f n _=f n s)]
lemma kZ:men (S.m f) n=S.F n*men f n:=by rw[men,men,qm,qm,S.Um,F];field_simp
end
lemma fK(A)(n):Fq (S.q A n)=S.F n*Fq (A n):=(by rw[show Lh _=S.m (Lh A) from by funext n x;by_cases h:S.J n x<;>simp[Lh,q,m,h,AI],kZ]:men (Lh _) n=S.F n*men (Lh A) n)
lemma xC(n)(g:S.t n->R):𝔼 f:S.g n,g f.1=𝔼 s,g s:=by rw[qm,qm,uM,dD,cf];simp only[sK,lI,cf,nm,<-MS];push_cast;ring
def Yy (i:F3)(r:RO S.CS):RO S.g:=λn=>(S.r n<|r n,i)
def V (r:RO ..):=Uq λn=>S.J n<|r n
def A r (p:Idx):=(mov (S.pl.tr p) r:RO S.CS)
lemma TE{P}(h:TY P):TY<|λr=>∀p:Idx,P<|S.A r p:=TY.all λp=>h.mov<|S.pl.tr p
lemma tE{P}(h:TY P):TY<|λr=>∀p:Idx,S.V (S.A r p)->∀i,P<|S.Yy i<|S.A r p:=by
 apply S.TE (P:=λr=>S.V r->∀i,P<|S.Yy i r);apply(TY.all λi=>(show TY<|λr:RO S.CS=>S.V r->P _ from by
  intro e hε;let⟨A,a,q⟩:=h (e/3) zP;use S.q<|λn s=>A n (s,i),?_,?_
  ·apply f1 a;intro n Q;rw[S.fK];exact(ML (fQ _)<|S.x n).t ((let f:=λx=>AI _;(by rw[<-S.xC,<-ru f];exact eL λx _=>oS (f:=λj=>f _) (λ_ _=>(λ_=>gN _) _)<|nE i:𝔼 s:S.t n,f (s,i)<=3*𝔼 x,f x)).t ((zD:3*Fq (A n)<=e)))
  ·intro r u H;apply q;apply f2 u H;intro n Q hn';tauto)).mono;tauto
namespace Z1
variable{S}(D:S.Z1)
def K:AZ S.CS:=S.q D.Se
lemma B:Uq λn=>j L a T/4<=Fq (D.K n):=by
 filter_upwards[((To.1 (gB _).M).1 (1/4)
  <|Lo zA D.ke.D).m λ_ h=>h.le] with n h;rw[λn=>(by rw[K,S.fK];exact cA _ (S.xC n<|λs=>AI _).s:Fq (D.K n)=S.F n*men D.Md n),div_eq_mul_one_div];exact Ml (by
  let h:=S.Zn n;rw[j,F,DD zR zR,rD _,YC];push_cast;apply(Y6 (pW zR (show 2*(S.d n:R)+1<=(2*(Gh.t L a+1)+1)*(S.p n).n by unfold d Gh.n;grind[Gh.n]) 2) S.z.le).t;exact Ln zP
  <|Y7 (S.ZC n)<|Sn _) h zB<|by unfold F;positivity
lemma root{P}(h:TY P):∃r:RO S.CS,P r/\S.V r/\Uq λn=>D.Se n<|S.r n<|r n:=let⟨r,q,p⟩:=h.exists D.K (Dp (by let hd:=S.z;unfold j;bound) zB) D.B;⟨r,q,p.m λ_ H=>H.1,p.m λ_ H=>H.2⟩
end PH.Z1
lemma sT{α}(f:N->α){K:FS α}(h:Uq λn=>f n∈K):∃a:α,Uq λn=>f n=a:=by induction K using Io with
 |empty=>let⟨_,H⟩:=h.ah;simp at H
 |insert a K _ ih=>
  simp at h;rcases qf.1 h with h|h;·use a
  ·exact ze
lemma IG{p q}{a b}(P:Lf p U<|Y5 a)(Q:Lf q U<|Y5 b):Lf (λn=>gp (p n)<|q n) U<|Y5<|gp a b:=(Q.ay.bo P.ay).abs.add (Q.aO.bo P.aO).abs
lemma XJ(p q z):gp (p-z) (q-z)=gp p q:=by simp[gp]
section
variable{L a J:O}{S:PH L a J}
structure RD(S:PH L a J) where
 root:RO S.CS
 Oc:S.V root
namespace RD
variable(B:RD S)
abbrev n:={p:Idx//S.V<|S.A B.root p}
abbrev Inc:=B.n×F3
def center:B.n:=⟨(0,0),B.Oc⟩
instance ZE:dk B.n:=⟨B.center⟩
def sit (p:B.n):RO S.t:=λn=>S.r n<|S.A B.root p n
def f (i:B.Inc):RO S.g:=λn=>(B.sit i.1 n,i.2)
def z p n:=(B.sit p n:E2)
def H p n:=(S.p n).loc<|B.z p n
def JV p n:=(S.p n).r<|B.H p n
def QC n:=(S.p n).S<|S.r n<|B.root n
def Mh L a:=sep L a/2
def Lk p n:=B.JV p n-la (Mh L a) (B.QC n)
def u p:=(lim<|B.Lk p:R2)
lemma MH(S:PH L a J):0<Mh L a:=Hp (S.p 0).e
lemma zM(p)(n):B.z p n∈(S.f n).CN:=(B.sit p n).2
lemma rcd(p):Uq λn=>B.QC n+p.1=(S.p n).S (B.z p n):=f3 B.Oc p.2 (S.km p) (λn H h t=>(t ..).1<|by rw[H];exact h.s)
lemma KF{p q}(h:p≠q):Uq λn=>B.z p n≠B.z q n:=by grind[f2,B.rcd p,B.rcd q]
lemma Xu(p:B.n):Uq λn=>gp (la (Mh L a) p) (B.Lk p n)<2*Mh L a:=f1 (B.rcd p) (λn H=>let h:=eE (MH S)<|B.JV p n;by change gp (la _<|(S.p n).S<|B.z p n) _<_ at h;rw[<-H,λh p q=>(by simp[la,Ma]:la h (p+q)=la h p+la h q),aD] at h;rwa[<-XJ ..,Ad] at h)
lemma ak(p):Lf (B.Lk p) U<|Y5<|B.u p:=let c:=la (Mh L a) p;let K:=2*Mh L a;lC (w3 (a:=(c.1-K,c.2-K)) (b:=(c.1+K,c.2+K))) (f1 (B.Xu p) (λn h=>let h1:=f0.1 ((GF ..).t h.le);let h2:=f0.1 ((Gs ..).t h.le);⟨⟨zD,zD⟩,⟨zD,zD⟩⟩))
lemma uC(p:B.n):gp (la (Mh L a) p) (B.u p)<=2*Mh L a:=ot (IG Tn<|B.ak p)
 <|(B.Xu p).m zP
lemma di(p q):Lf (λn=>B.JV q n-B.JV p n) U<|Y5<|B.u q-B.u p:=by simpa[Lk] using(B.ak q).bo<|B.ak p
abbrev QD p q:=by simpa[Lk,XJ] using IG (B.ak p)<|B.ak q
lemma Xz(p q):Lf (λn=>gp (B.H p n)<|B.H q n) U<|Y5 0:=by
 apply SQ (λ_=>Ga ..) _<|((B.QD p q).cm 2).div_atTop S.s;intro n;rw[LI<|S.n n,mc];let a:=(S.p n).W;exact(S.p n).Nv _ _ (a _<|B.zM p n)
 <|a _<|B.zM q n
lemma fU{i j}(h:Uq λn=>B.f i n=B.f j n):i=j:=pV (by by_contra P;let⟨n,H,p⟩:=((h.m λ_ H=>cA pY H).a4<|B.KF P).ah;exact p<|cA _ H)<|let⟨n,H⟩:=h.ah;cA (λf:S.g n=>f.2) H
lemma Xk(p)(f:RO S.g){K:R}(h:Uq λn=>gp (B.JV p n) ((S.p n).M<|f n)<=K):∃j:B.Inc,Uq λn=>B.f j n=f n:=by let⟨q,Q⟩:=(show∃q:B.n,Uq λn=>B.sit q n=(λn=>(f n).1) n from by
  let s:=λn=>(f n).1;let d:=λn=>(S.p n).S (s n)-(S.p n).S (B.z p n);let t:=Mh L a;let T:=MH S;let D:Uq λn=>d n∈Y9 (0,0) ⌈(K+4*t)/t⌉₊:=by
   apply f1 h;intro n H;let P:=S.p n;let x:=B.JV p n;let y:=P.r<|P.loc<|s n;let i:=P.S<|B.z p n;let j:=P.S<|s n;let X:gp (la t i) x<2*t:=eE T x;let Y:gp (la t j) y<2*t:=eE T y;let e:gp (la t i) (la t j)<=K+4*t:=by rw[Gc] at Y;change gp x y<=K at H;grind[Gg (la t i) x<|la t j,Gg x y<|la t j]
   let hb:=Mx.1<|MG T e;change j-i∈_;rw[Mx];simp;grind
  let⟨q,Q⟩:=sT d D;let e:Uq λn=>S.W n (s n)=S.A B.root (p.1+q) n:=f3 Q (B.rcd p) B.Oc λn H hp ho=>by let e:(S.p n).S (s n)=B.QC n+(p.1+q):=zP;rw[PH.W,e,Nx,PH.A,mov,PH.pl,OB];tauto
  refine⟨⟨p.1+q,(f1 e λn H=>H ▸ (S.Yz _ _))⟩,?_⟩;apply f1 e;intro n H;change S.r n _=s n;rw[<-H,S.dK]);let⟨i,u⟩:=sT (λn=>(f n).2) (.fa λ_=>nE _);exact⟨(q,i),(Q.a4 u).m λ_ H=>pV H.1 H.2.s⟩
end RD
end
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)
def bA i n:=lb<|B.f i n
def SM i j:=Uq λn=>B.bA i n=B.bA j n
def BO:Setoid B.Inc where r:=B.SM;iseqv:=⟨λ_=>.fa λ_=>rfl,λh=>h.m zP,λh H=>(h.a4 H).m zP ⟩
abbrev J:=Quotient B.BO
def carrier (i:B.Inc):B.J:=Quotient.mk B.BO i
def rA s r:=(B.carrier (s,r):B.J)
def p (l:B.J):B.Inc:=l.out
def rol l:=(B.p l).2
def Lq l:=B.bA<|B.p l
def Sl l:=(HR (B.f<|B.p l) S.Sl:R)
lemma rR(l):B.carrier (B.p l)=l:=Quotient.out_eq _
lemma SI{i j}:B.SM i j↔B.carrier i=B.carrier j:=(@Quotient.eq _ B.BO i j).symm
lemma lZ(i):Uq λn=>B.bA i n=B.Lq (B.carrier i) n:=B.SI.2 (B.rR _).s
lemma LD{l k}(h:l≠k):Uq λn=>B.Lq l n≠B.Lq k n:=qg.2<|λe=>h<|(B.rR l).s.t<|(B.SI.1 e).t<|B.rR k
lemma Bm(l)(n):B.Lq l n∈(S.p n).m:=(S.p n).h _
lemma KE(i):Lf (Sm (B.f i) S.Sl) U<|Y5<|B.Sl<|B.carrier i:=let j:=B.p<|B.carrier i;(by rw[<-ek.1<|gv.1<|lU ((S.sB.m<|B.f i).bo<|S.sB.m<|B.f j).abs (by let h:=(B.Xz j.1 i.1).cm L;rw[tB] at h;apply Sq zB _ h;apply f1<|B.lZ i;intro n H;let P:=S.p n;change|P.Sl (B.bA i n) _-P.Sl (B.bA j n) _|<=_;rw[H];apply(P.JR _ (P.h<|B.f j n) _ _ (P.x<|B.f j n)<|P.x<|B.f i n).t;exact Y6 (GF (B.H j.1 n)<|B.H i.1 n) P.V.le)];exact S.sB.m<|B.f i:Lf _ _<|Y5<|HR (B.f j) S.Sl)
lemma sB(l):|B.Sl l|<=L:=S.sB.H _
lemma JX{i j}(h:i.2≠j.2):a<=|B.Sl (B.carrier i)-B.Sl (B.carrier j)|:=Ge ((B.KE i).bo<|B.KE j).abs (.fa λn=>(S.p n).tN _ (B.zM _ n) _ (B.zM _ n) _ _ h)
lemma SR{i j}(h:B.carrier i=B.carrier j):i.2=j.2:=by by_contra e;let s:=B.JX e;rw[h,sZ,Az] at s;exact(S.p 0).pos.neG s
lemma YA(p)(r):B.rol (B.rA p r)=r:=B.SR<|B.rR _
lemma RJ(p):Ij<|B.rA p:=λr s h=>B.SR (i:=(p,r)) (j:=(p,s)) h
def inc l p:=∃i:F3,B.rA p i=l
lemma iA(p)(i):B.inc (B.rA p i) p:=⟨i,rfl⟩
lemma ir{l}{p}(h:B.inc l p):B.rA p (B.rol l)=l:=by obtain⟨i,rfl⟩:=h;rw[B.YA]
lemma FI{l}{p}(h:B.inc l p):Uq λn=>(S.p n).l (B.Lq l n) (B.H p n).1=(B.H p n).2:=by obtain⟨i,rfl⟩:=h;apply f1<|B.lZ (p,i);intro n H;change B.bA (p,i) n=B.Lq (B.rA p i) n at H;rw[<-H];exact((S.p n).tH _ (B.zM p n) i).2
lemma iC{l k}(Q:l≠k)(T:FS B.n)(t:∀p∈T,B.inc l p/\B.inc k p):#T<=2:=by let⟨n,H,d⟩:=(((eF T.a6).2 λp P=>(B.FI (t p P).1).a4<|(B.FI (t p P).2).and<|B.rcd p).and<|B.LD Q).ah;rw[<-lG<|λp P q u v=>let V:=(H p P).1;by change(B.H p n).1=(B.H q n).1 at v;rw[v,(H q u).1] at V;have:=(S.p n).Jm (B.zM p n) (B.zM q n)<|pV v V.s;grind[(H p P).2.2,(H q u).2.2]];apply(S.p n).KV _ (B.Bm l n) _ (B.Bm k n) d;intro y Y;obtain⟨p,P,rfl⟩:=mi.1 Y;use (S.p n).W _<|B.zM p n,zP
end RD
abbrev gu{α}A (X:FS α):=(by simp[AI]:∑x∈X,AI (A x)=(#(X.filter A):R))
section
variable{L a C:O}{S:PH L a C}
namespace PH
variable(S)
def ZA f:=Lf (Sm f S.lnh) U (Y5<|HR f S.lnh)/\Lf (Sm (mov (EK S.shf) f) S.lnh) U (Y5<|HR (mov (EK S.shf) f) S.lnh)/\Uq λn=>f n∉(S.p n).G
lemma kr:TY S.ZA:=let h:=TY.f (.fa<|λn=>(Ec rfl λx _=>bF<|Ga _ _).le.t<|S.P n);h.and<|(h.mov _).and<|TY.r (by
  apply SQ (λ_=>fQ _) _<|S.s.ai<|1/C;intro n;let P:=S.p n;let d:=S.z;let H:=S.n n;rw[Fq,eD,lI,show(1:R)/C/(S.p n).n=1/(C*(S.p n).n) by ring,DD (S.y n) zG];let e:∑f:S.g n,AI (f∈P.G)=(#P.G:R):=by rw[gu];simp
  rw[e];let c:(#P.G:R)<=P.n:=CL.2 P.ZB;linarith[Y7 c (Mp d H).le,S.D n])
end PH
namespace RD
variable(B:RD S)
structure Rt where
 next:vs B.Inc
 s:∀i,Uq λn=>B.f (next i) n=S.shf n (B.f i n)
 D:∀i,Uq λn=>B.f i n∉(S.p n).G
namespace Rt
variable{B}(R:B.Rt)
lemma f(i)(k:ZZ):∀ᶠ n in U,B.f ((R.next^k) i) n=(S.shf n^k) (B.f i n):=by induction k using Int.induction_on generalizing i with |zero=>simp |succ k ih=>apply f2 (ih<|R.next i)<|R.s i;grind[zpow_add_one,Equiv.Perm.mul_apply] |pred k ih=>apply f2 (ih _)<|(f1 (R.s<|R.next⁻¹ i) λn hn=>ze:Uq λn=>B.f (R.next⁻¹ i) n=(S.shf n)⁻¹ (B.f i n));intro n H h;rw[i4,i4,q6,q6,H,h]
lemma d(i):B.carrier (R.next i)=B.carrier i:=B.SI.1<|f1 (R.s i)<|λn h=>by rw[bA,h];exact(S.p n).ua _
lemma zI{α:Type*}(v:B.Inc->α)(h:∀i,v (R.next i)=v i)(i)(k:ZZ):v ((R.next^k) i)=v i:=by induction k using Int.induction_on generalizing i with
 |zero=>simp |succ k ih=>rw[zpow_add_one,Equiv.Perm.mul_apply,ih,h] |pred k ih=>let H:=h<|R.next⁻¹ i;rw[<-Equiv.Perm.mul_apply,Ic,Equiv.Perm.one_apply] at H;rw[zpow_sub_one,Equiv.Perm.mul_apply,ih,<-H]
abbrev CZ:=R.zI _ R.d
def P (B:RD S)(i:B.Inc):O:=(B.u i.1).1+B.Sl (B.carrier i)*(B.u i.1).2
lemma m{i j:B.Inc}(E:B.carrier i=B.carrier j)(H:Uq λn=>(S.p n).d (B.f i n)<(S.p n).d (B.f j n)):P B i+sep L a<=P B j:=by let J:=Ge ((B.di i.1 j.1).ay.add<|(B.KE i).mul (B.di i.1 j.1).aO)<|f2 H (B.SI.2 E) λn a b=>(S.p n).kB b<|((S.p n).Oi b).1 a;unfold P;rw[E] at J⊢;simp at J;linarith
lemma so(i):Uq λn=>(S.p n).d (B.f (R.next i) n)=(S.p n).d (B.f i n)+1:=f2 (R.s i) (R.D i)<|λn h H=>by rw[h];exact(S.p n).NO H
lemma u(i)(k:N):P B i+k*sep L a<=P B ((R.next^k) i):=by induction k with
 |zero=>simp |succ k ih=>rw[ps,q6,Nat.cast_succ];let x:=(R.next^k) i;linarith[m (R.d x).s<|(R.so x).m zP]
include R in
lemma o{i j}(e:B.carrier i=B.carrier j) (p:Uq λn=>(S.p n).d (B.f i n)<=(S.p n).d (B.f j n)):∃k:N,(R.next^k) i=j:=by let⟨k,K⟩:=eg<|(P B j-P B i)/sep L a;rw[Di (S.p 0).e] at K;induction k using Nat.strong_induction_on generalizing i with |h k ih=>
  by_cases q:i=j;·exact⟨0,by simpa⟩
  let V:=f3 p (B.SI.2 e) (Ultrafilter.eventually_not.2<|mt B.fU q) λn a b c=>lt_of_le_of_ne a<|λH=>c<|(S.p n).OI b H;cases k with |zero=>rw[Cz,zero_mul] at K;linarith[(S.p 0).e,m e V] |succ k=>let⟨a,A⟩:=ih k zX ((R.d i).t e) (f2 V (R.so i) zP) (by push_cast at K;linarith[m (R.d i).s<|(R.so i).m zP]);use a+1;rw[pw,Equiv.Perm.mul_apply,A]
abbrev c{i j}e:=(by
 let h:Uq λn=>(S.p n).d _<=(S.p n).d _\/(S.p n).d (B.f j n)<=(S.p n).d (B.f i n):=.fa λ_=>Lt ..;rcases qf.1 h with h|h
 ·let⟨k,K⟩:=R.o e h;tauto
 ·let⟨k,K⟩:=R.o e.s h;use-k,zG:∃k:ZZ,(R.next^k) i=j)
lemma W{α:Type*}(v:B.Inc->α)(h:∀i,v (R.next i)=v i){i j}(e:B.carrier i=B.carrier j):v i=v j:=let⟨k,q⟩:=R.c e;q▸(R.zI v h i k).s
lemma h(i)(k l)(h:k<=l):P B ((R.next^k) i)+(l-k:ZZ)*sep L a<=P B ((R.next^l) i):=by let d:=(l-k).toNat;let D:=Int.toNat_of_nonneg<|bR.2 h;let H:=R.u ((R.next^k) i) d;rw[show(R.next^d) ((R.next^k) i)=(R.next^l) i by rw[<-zn,<-q6,<-zpow_add,D,aC]] at H;rwa[<-D]
lemma kd(i):Ij<|λk:ZZ=>(R.next^k) i:=let L:StrictMono<|λk:ZZ=>P B _:=λk l K=>(i5 _<|Mp zR (S.p 0).e).te<|R.h i k l zG;λ_ _ he=>L.injective zP
lemma J(i):Ij<|λk:ZZ=>((R.next^k) i).1:=λk l e=>R.kd i<|Prod.ext e<|B.SR<|(R.CZ i k).t (R.CZ i l).s
lemma G{i j}(e:B.carrier i=B.carrier j):|P B j-P B i|<=L*gp (B.u i.1) (B.u j.1):=by
 unfold P;rw[<-e,gj,<-mb];apply(Aa ..).t;rw[Am,gp,Ma];exact aA (Lu zG<|(S.p 0).k)
 <|Y7 (B.sB _)<|AN _
lemma t(i)(k l):|((l-k:ZZ):O)| *sep L a<=L*gp (B.u ((R.next^k) i).1) (B.u ((R.next^l) i).1):=by
 apply Ln _<|G<|(R.CZ i k).t (R.CZ i l).s;rcases Lt k l with h|h
 ·rw[bF zR];grind[R.h i k l h]
 ·rw[ao (by exact_mod_cast zG:((l-k:ZZ):O)<=0)];grind[R.h i l k h]
end RD.Rt
namespace Ay
variable{Ω:N->Type*}[∀n,FT<|Ω n]{π:Pm Ω}
def et (π:Pm Ω)v r:=Lf (Sm r v) U (Y5<|HR r v)/\Lf (λn=>v n (π n<|r n)-v n (r n)) U (Y5 0)
lemma Inv.e{v}(h:Inv π v){M}(V:∀n,BL v n<=M):TY<|et π v:=(TY.f (.fa V)).and<|Na.Ty h
lemma Inv.B{v}(h:Inv π v){M}(V:BD v M):TY<|et π v:=(TY.o V.m).and<|Na.Ty h
lemma Gl(P:N->Prop):Lf (λn=>AI<|P n) U<|Y5<|AI<|Uq λn=>P n:=by
 by_cases p:Uq λn=>P n
 ·rw[GE p];exact Tn.aK<|p.m λ_ h=>(GE h).s
 ·exact Tn.aK<|(qg.2 p).m<|by grind[gO]
lemma gI{p q}(h:AI p=AI q):p↔q:=by grind[AI]
end Ay
namespace PH.Z1
variable(D:S.Z1)
structure Gdt(r:RO S.g):Prop where
 WK:S.ZA r
 w:et S.shf D.w r
 z:et S.shf D.z r
 p:et S.shf D.ke.p r
 lV:et S.shf (Lh D.ke.m) r
 xp:LG (fW S.shf S.first) D.w r
 yp:LG (fW S.shf S.scn) D.z r
 cp:LG (sH S.shf D.Md) D.ke.p r
lemma yG:TY D.Gdt:=(S.kr.and<|(((D.u.c.e D.kj).and<|D.k.c.e D.kk).and<|(D.ke.c.B D.ke.Bd).and<|Inv.B D.ke.f<|gB _).and<|(D.u.p.Ty.and D.k.p.Ty).and D.nw.Ty).mono<|by exact λr⟨h,⟨⟨j,u⟩,J,l⟩,⟨k,m⟩,M⟩=>⟨h,j,u,J,l,k,m,M⟩
end PH.Z1
namespace RD
variable(B:RD S)(D:S.Z1)
def Vu v l:=HR (B.f<|B.p l) v
def wx l:=B.Vu D.w l
def wy l:=B.Vu D.z l
def ve l:=(B.wx D l,B.wy D l)
def ra l:=B.Vu D.ke.p l
def lV l:=Uq λn=>D.ke.m n<|B.f (B.p l) n
def Se p:=Uq λn=>D.Se n<|B.sit p n
structure GD:Prop where
 all:∀i,D.Gdt<|B.f i
 m:B.Se D B.center
lemma GD.r{B:RD S}{D}(h:B.GD D):dk B.Rt:=by let h:=λi=>(h.all i).WK;let q (i:B.Inc):∃j,Uq λn=>B.f j n=S.shf n (B.f i n):=B.Xk i.1 _<|((To.1<|(h i).1).2 _<|i7 _).m λ_ H=>H.le;let Q (i:B.Inc):∃j,Uq λn=>B.f j n=(S.shf n)⁻¹ (B.f i n):=B.Xk i.1 _ (K:=HR _ S.lnh+1)<|f1 ((To.1<|(h i).2.1).2 _<|i7 _) (λn H=>let j:=(S.shf n)⁻¹<|B.f i n;by change gp _ ((S.p n).M<|S.shf n j)<_ at H;rw[show S.shf n j=B.f i n by unfold j;simp,Gc] at H;exact H.le);choose s hs' using q;choose t ht' using Q;let p (i):s (t i)=i:=B.fU<|f2 (hs'<|t i) (ht' i) (λn H P=>by simp_all);let T (i):t (s i)=i:=B.fU<|f2 (ht'<|s i) (hs' i) (λn H P=>by simp_all);use! s,t,T,p,hs',λi=>(h i).2.2
abbrev VU{v}(R:B.Rt)(h:∀i,et S.shf v<|B.f i)i:=show HR (B.f i) v=B.Vu v (_) by let V:=λj=>HR (B.f j) v;let e (j):V (R.next j)=V j:=ek.1<|tU ((h _).1.bo (h j).1) (h j).2<|f1 (R.s j) (λn H=>by simp[Sm,H]);exact R.W V e (B.rR _).s
lemma jC(l):AI (B.lV D l)=B.Vu (Lh D.ke.m) l:=(sW<|Gl _).s
namespace GD
variable{B D}(h:B.GD D)
include h
abbrev W i:=show Lf _ U<|Y5<|B.wx D<|_ by let⟨R⟩:=h.r;rw[wx,<-B.VU R (λj=>(h.all j).w) i];exact(h.all i).w.1
abbrev d i:=show Lf _ U<|Y5<|B.wy D<|_ by let⟨R⟩:=h.r;rw[wy,<-B.VU R (λj=>(h.all j).z) i];exact(h.all i).z.1
abbrev H i:=show Lf _ U<|Y5<|B.ra D<|_ by let⟨R⟩:=h.r;rw[ra,<-B.VU R (λj=>(h.all j).p) i];exact(h.all i).p.1
abbrev v i:=show B.lV D _↔Uq λn=>_ by let⟨R⟩:=h.r;apply gI;rw[B.jC,<-B.VU R (λj=>(h.all j).lV) i];exact(Gl _).limUnder_eq
lemma s{p}(P:B.Se D p)(r):B.lV D<|B.rA p r:=(h.v _).2<|P.m zQ
lemma t{l}(H:B.lV D l):PH.th L C*(1+|B.wx D l|+|B.wy D l|)<=B.ra D l:=let a:=h.all<|B.p l;lO ((((a.w.1).abs.const_add 1).add (a.z.1).abs).cm _) a.p.1<|H.m λn p=>D.ke.lo n _ p
abbrev V{l}H:=(by rw[LI S.T,mc];exact(h.t H).t<|(LA _).t<|D.ke.Bd.H _:1+|B.wx D l|+|B.wy D l|<=1/PH.th L C)
end RD.GD
end
lemma Ay.LG.trn{Ω:N->Type*}{F:N->Vs Ω}{g}{r}{a:N->R}{c}(h:LG F g r)(f:∀j,Lf (Sm r<|F j) U<|Y5<|a j)(G:Lf (Sm r g) U<|Y5 c):Lf a aT<|Y5 c:=by exact qu.2<|λε e=>f1 (h _<|Hp e)<|λj J=>(ot ((f j).bo G).abs<|J.m λ_ n=>n.le).tl<|Hl e
namespace RD.Rt
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}(R:B.Rt)
def pt i (k:ZZ):=(((R.next^k) i).1:B.n)
def q i k:=(B.u<|R.pt i k:R2)
def V (i:B.Inc)(k:ZZ):R2:=(((R.q i k).1-(B.u i.1).1)/k,((R.q i k).2-(B.u i.1).2)/k)
def l D i k:=(𝔼 j∈k8 k,AI (B.Se D<|R.pt i j):O)
def n D i k:=(𝔼 j∈k8 k,AI (B.Se D<|R.pt i<|-(j:ZZ)-1):O)
lemma H(i):R.pt i 0=i.1:=by simp[pt]
lemma p(i)(k):B.rA (R.pt i k) i.2=B.carrier i:=by let e:=R.CZ i k;unfold pt rA;grind[SR]
lemma F(i)(k):Lf (λn=>(fW S.shf S.first k n<|B.f i n,fW S.shf S.scn k n<|B.f i n)) U<|Y5<|R.V i k:=let d:=B.di i.1<|R.pt i k;((d.ay.div_const k).a0<|d.aO.div_const k).aK<|f1 (R.f i k)<|λn h=>by rw[zn<|S.shf n] at h;simp only[fW,<-h];rfl
lemma i(i)(k):Lf (λn=>(Bk S.shf S.first k n<|B.f i n,Bk S.shf S.scn k n<|B.f i n)) U<|Y5<|R.V i<|-(k:ZZ):=by let d:=B.di (R.pt i<|-k) i.1;unfold V q;rw[Int.cast_neg,vO,div_neg,div_neg,<-gG,<-gG,g2,g2];apply((d.ay.div_const k).a0<|d.aO.div_const k).aK;apply f1<|R.f i<|-k;intro n h;rw[zpow_neg<|S.shf n,zn _,<-fC _] at h;simp only[Bk,<-h];rfl
lemma K(D)(i)(k):Lf (λn=>D.Md n<|S.shf n^k<|B.f i n) U<|Y5<|AI<|B.Se D<|R.pt i k:=by apply(Gl<|λn=>D.Se n _).aK;filter_upwards[R.f i k] with n h;rw[<-h];rfl
lemma k(D)(i)(k):Lf (Sm (B.f i)<|sH S.shf D.Md k) U<|Y5<|R.l D i k:=by apply tA;intro j;simpa using R.K D i j
abbrev M (h:B.GD D)i:=show Lf (λk:N=>R.V i k) aT<|Y5<|B.ve D<|_ from((h.all i).xp.trn (λj=>(R.F i j).ay)<|h.W i).a0<|(h.all i).yp.trn (λj=>(R.F i j).aO)<|h.d i
include R in
lemma z(h:B.GD D)(l):sep L a<=B.wx D l+B.Sl l*B.wy D l:=by let i:=B.p l;let m:=R.M h i;let e:B.carrier i=l:=B.rR _;rw[e] at m;apply Ge<|m.ay.add<|m.aO.cm<|B.Sl l;apply f1<|Eg 0;intro k hk;rw[<-e];exact(by let H:=R.u i k;let c:=R.CZ i k;rw[zn] at c;unfold P at H;unfold V q pt;simp[<-mD,<-gR];rw[LI zG];grind)
end RD.Rt
namespace Ay
abbrev Jj Ω:=N->N->AZ Ω
variable{Ω:N->Type*}[∀n,FT<|Ω n]
def FU (T:Jj Ω)(j m k:N):AZ Ω:=λn x=>∃a:N,m<=a/\a<=k/\¬T j a n x
def Vad (T:Jj Ω):Prop:=∀j:N,∀d:R,0<d->∃m:N,∀k:N,Uq λn=>Fq (FU T j m k n)<=d
structure Sh(T:Jj Ω) where
 stt:N->N
 S:N->N
 V:Lf S U aT
 r:∀j,Uq λn=>Fq (FU T j (stt j) (S n) n)<=Dy j^2
lemma Prf.V{F}{g:Vs Ω}(h:Prf F g):Vad<|λj k n x=>|F k n x-g n x|<=Dy j:=λj D d=>by unfold FU;simpa using h _ (DY j) D d
lemma Vad.and{A B:Jj Ω}(h:Vad A)(Q:Vad B):Vad<|λj k n x=>A j k n x/\B j k n x:=by
 intro j δ d;let⟨a,p⟩:=h j _<|Hp d;let⟨b,P⟩:=Q j _<|Hp d;use xL a b;intro k;apply f2 (p k)<|P k;intro n q H;apply Ln _ ((fq ..).t<|(aA q H).t zD);apply rq;intro x⟨l,hl,J,u⟩;rcases not_and_or.1 u with u|u;·exact .inl ⟨l,zb,J,u⟩
 ·exact .inr ⟨l,zb,J,u⟩
lemma yD(j):Dy j<=1:=pow_le_one₀ zB zA
end Ay
section
variable{L a δ:O}{S:PH L a δ}
namespace PH.Z1
variable(D:S.Z1)
def T:Jj S.g:=λj k n f=>(|fW S.shf S.first k n f-D.w n f|<=Dy j/\|Bk S.shf S.first k n f-D.w n f|<=Dy j)/\(|fW S.shf S.scn k n f-D.z n f|<=Dy j/\|Bk S.shf S.scn k n f-D.z n f|<=Dy j)/\|sH S.shf D.Md k n f-D.ke.p n f|<=Dy j/\|BQ (EK S.shf) (sH (EK S.shf) D.Md k) n f-D.ke.p n f|<=Dy j
variable{D}(G:Sh D.T)
def M (j:N):AZ S.g:=λn=>FU D.T j (G.stt j) (G.S n) n
def Bt (j:N):AZ S.t:=λn s=>∃i,M G j n (s,i)
def l (j:N):AZ S.CS:=S.q<|Bt G j
lemma Bb(j):Uq λn=>Fq (l G j n)<=3*Dy j^2:=by
 apply f1<|G.r j;intro n H;rw[l,S.fK];apply(ML (fQ _)<|S.x n).t;apply Ln _<|Y6 H zB;let f:=λx=>AI<|M G j n x;change Fq _<=3*𝔼 x,f x;rw[<-ru f,Fq,<-S.xC];apply eL;intro x _;let F (i:F3)(_:i∈lz):0<=f (x.1,i):=gN _;by_cases h:Bt G j n x.1
 ·rw[GE h];let⟨i,p⟩:=h;exact(GE p).ge.t<|oS F<|nE i
 ·grind[gO h,sum_nonneg F]
abbrev yT:=show TY<|λr:RO S.CS=>∀ᶠ j in aT,Uq λn=>¬_ by exact TY.T (C:=3) zB<|λj=>f1 (Bb G j)<|λn h=>h.t<|Y6 (by simp[sq,DY,yD]) zB
end PH.Z1
namespace Ay
variable{Ω:N->Type*}[∀n,FT<|Ω n][∀n,dk<|Ω n]
def ob (T:Pl Ω)r (A:AZ Ω)(p:Idx):=Uq λn=>A n<|mov (T.tr p) r n
omit[∀n,FT<|Ω n][∀n,dk<|Ω n] in
abbrev UO(T:Pl Ω)(r)(A):=(by funext p;exact(Gl<|λn=>A n _).limUnder_eq:T.fld r (Lh A)=λp=>AI<|ob T r A p)
def Oa T (r:RO Ω)A:=∃c:R,HG (λp=>AI<|ob T r A p) c/\∀p:Idx,ob T r A p->0<c
lemma VH(T:Pl Ω)(A):TY<|λr=>Oa T r A:=let⟨g,G⟩:=pe T<|gB A;(G.p<|λ_ _=>gN _).mono<|by intro r⟨h,j⟩;rw[UO] at h j;exact⟨_,h,λp P=>j p<|gr.trans_eq (GE P).s⟩
lemma UZ(T)(A:N->AZ Ω){C}(H:0<=C)(h:∀j,Uq λn=>Fq (A j n)<=C*Dy j^2):TY<|λr=>∀ᶠ j in aT,∃c:R,|c|<=Dy j/\HG (λp=>AI<|ob T r (A j) p) c:=by
 choose g hg using λj=>pe T<|gB<|A j;apply((Pred.y hg H λj=>by simpa[BL,Lh,Fq,bF<|gN _] using h j).and<|TY.nat<|λj=>(hg j).h).mono;intro r⟨q,v⟩;apply f1 q;intro j J;rw[<-UO];exact⟨_,J,v j⟩
end Ay
namespace RD
open PH.Z1
variable(B:RD S){D:S.Z1}(G:Sh D.T)
def ba j p:=ob S.pl B.root (l G j) p
structure AU(R:B.Rt)(i:B.Inc)(j k:N):Prop where
 c:|(R.V i k).1-B.wx D (B.carrier i)|<=Dy j
 s:|(R.V i<|-(k:ZZ)).1-B.wx D (B.carrier i)|<=Dy j
 m:|(R.V i k).2-B.wy D (B.carrier i)|<=Dy j
 b:|(R.V i<|-(k:ZZ)).2-B.wy D (B.carrier i)|<=Dy j
 cp:|R.l D i k-B.ra D (B.carrier i)|<=Dy j
 t:|R.n D i k-B.ra D (B.carrier i)|<=Dy j
lemma Au(h:B.GD D)(R:B.Rt){i}{j k}(H:¬B.ba G j i.1.1)(p:G.stt j<=k):B.AU (D:=D) R i j k:=by
 let t:=f3 (qg.2 H) i.1.2 (G.V.ev<|ET k) λn H o K=>by by_contra t;exact H ⟨o,i.2,k,p,K,t⟩
 let u:=R.F i k;let v:=R.i i k;exact⟨ot (u.ay.bo<|h.W i).abs<|t.m λ_ e=>e.1.1,ot (v.ay.bo<|h.W i).abs<|t.m λ_ e=>e.1.2,ot (u.aO.bo<|h.d i).abs<|t.m λ_ e=>e.2.1.1,ot (v.aO.bo<|h.d i).abs<|t.m λ_ e=>e.2.1.2,ot ((R.k D i k).bo<|h.H i).abs
  <|t.m λ_ e=>e.2.2.1,ot ((show Lf _ U<|Y5<|R.n D i k by change Lf (λn=>𝔼 j∈k8 k,D.Md n ((S.shf n)⁻¹^j<|(S.shf n)⁻¹<|B.f i n)) ..;apply tA;intro j;simpa[i4,zpow_neg,zn,fC,q6] using R.K D i<|-j-1).bo<|h.H i).abs<|t.m λ_ e=>e.2.2.2⟩
lemma AV(h:B.GD D)(R:B.Rt){i}{j}{k:ZZ}(H:¬B.ba G j i.1.1)(p:G.stt j<=k.natAbs):|(R.V i k).1-B.wx D (B.carrier i)|<=Dy j/\|(R.V i k).2-B.wy D (B.carrier i)|<=Dy j:=by
 let e:=B.Au G h R H p;by_cases t:0<=k;·simpa[Int.natAbs_of_nonneg t] using And.intro e.c e.m
 simpa only[show-(k.natAbs:ZZ)=k by omega] using And.intro e.s e.b
lemma Iv{α}[dk α]{P:N->α->Prop}(h:Uq λn=>∃x,P n x):∃f:N->α,Uq λn=>P n<|f n:=⟨λn=>sC<|P n,h.m λ_ h=>sy h⟩
end RD
abbrev PU:=F3->F3->R
abbrev QA:=F3->F3->QQ
variable{D:S.Z1}
namespace PH.Z1
variable(D)
def A (n:N)(s:S.t n):PU:=λi=>![S.Sl n (s,i),D.w n (s,i),D.z n (s,i)]
def f (q:QA)(k:N):AZ S.CS:=λn x=>∀i c,|D.A n (S.r n x) i c-(q i c:R)|<Dy k
variable{D}(G:Sh D.T)
def Od (q:QA)(k j:N):AZ S.CS:=S.q<|λn s=>D.Se n s/\¬Bt G j n s/\∀i c,|D.A n s i c-(q i c:R)|<Dy k
end PH.Z1
namespace RD
open PH.Z1
variable(B:RD S)
def GQ (D:S.Z1)(p:B.n):PU:=λi=>![B.Sl<|B.rA p i,B.wx D<|B.rA p i,B.wy D<|B.rA p i]
lemma GD.J{B:RD S}(h:B.GD D)(p)(i c):Lf (λn=>D.A n (B.sit p n) i c) U<|Y5<|B.GQ D p i c:=by
 fin_cases c;·exact B.KE (p,i)
 ·exact h.W (p,i)
 ·exact h.d (p,i)
lemma OS{A}{p}(h:ob S.pl B.root (S.q A) p):∃q:B.n,q.1=p/\Uq λn=>A n<|B.sit q n:=⟨⟨p,h.m λ_ H=>H.1⟩,rfl,h.m λ_ H=>H.2⟩
lemma OA(A)(p:B.n):ob S.pl B.root (S.q A) p↔Uq λn=>A n<|B.sit p n:=⟨λh=>h.m λ_ H=>H.2,λh=>(p.2.a4 h).m λ_ H=>H⟩
variable(G:Sh D.T)
lemma Xx(p:B.n)(j):¬B.ba G j p↔Uq λn=>¬Bt G j n (B.sit p n):=by simp[ba,l,B.OA]
structure Rh:Prop where
 goo:B.GD D
 V:Oa S.pl B.root D.K
 b:∀q k j,Oa S.pl B.root<|Od G q k j
 t:∀p:Idx,∀ᶠ j in aT,¬B.ba G j p
 sparse:∀ᶠ j in aT,∃c:R,|c|<=Dy j/\HG (λp=>AI<|B.ba G j p) c
def QE D p q ε:=∀i c,|B.GQ D p i c-B.GQ D q i c|<ε
abbrev Zy (v:PU)k:=show∃q:QA,∀i c,|_|<Dy k by let h (i c):∃q:QQ,|v i c-q|<Dy k:=xS<|exists_rat_btwn<|lt_add_of_pos_right (v i c)<|DY k;choose q Q using h;use q,Q
lemma GD.fn{B:RD S}(h:B.GD D)(p:B.n){v:R}(e:0<v):∃q k,ob S.pl B.root (D.f q k) p.1/\∀{C:RD S},C.GD D->∀r:C.n,ob S.pl C.root (D.f q k) r->∀i c,|C.GQ D r i c-B.GQ D p i c|<v:=by let⟨k,hk⟩:=((To.1 dZ).2 _<|Hp e).ah;let⟨q,Q⟩:=Zy (B.GQ D p) k;refine⟨q,k,EA.2 λi=>EA.2 λc=>(To.1 ((h.J p i c).sc _).abs).2 _<|Q i c,?_⟩;intro C H r m i c;let a:|C.GQ D r i c-(q i c:R)|<=Dy k:=ot ((H.J r i c).sc _).abs<|m.m λ_ h=>(h i c).le;grind
namespace Rh
variable{B G}(h:B.Rh G)
include h
lemma dny:∃c:R,0<c/\HG (λp=>AI<|ob S.pl B.root D.K p) c:=let⟨c,H,C⟩:=h.V;⟨c,C _<|(B.OA D.Se _).2 h.goo.m,H⟩
lemma s{p}(P:B.Se D p){v}(e:0<v):∀ᶠ j in aT,∃E:Idx->Prop,∃c:R,0<c/\HG (λx=>AI<|E x) c/\∀x,E x->∃q:B.n,q.1=x/\B.Se D q/\¬B.ba G j x/\B.QE D q p v:=by let⟨q,k,a,b⟩:=h.goo.fn p e;apply f1<|h.t p;intro j J;let⟨c,u,C⟩:=h.b q k j;refine⟨_,c,C p<|by rw[Od,B.OA];exact P.a4<|((B.Xx G p j).1 J).a4 a,u,?_⟩;intro x X;obtain⟨r,rfl,H⟩:=B.OS X;exact⟨r,rfl,H.m<|λ_ n=>n.1,(B.Xx G r j).2<|H.m λ_ n=>n.2.1,b h.goo r<|H.m λ_ n=>n.2.2⟩
end RD.Rh
end
def l1 (p:R2):R:=|p.1|+|p.2|
def AO (p q:R2):R:=p.1*q.1+p.2*q.2
def det (p q:R2):R:=p.1*q.2-p.2*q.1
lemma EV(p):0<=l1 p:=dd (AN _)<|AN _
lemma Jo(p q):l1 (q-p)=gp p q:=rfl
lemma JQ(p):|p.1|<=l1 p:=lH<|AN _
lemma BY(p):|p.2|<=l1 p:=La<|AN _
lemma BP(r)(p):l1 (r•p)=|r| *l1 p:=by simp[l1,Am,Ma]
lemma JK(p q):l1 (p+q)<=l1 p+l1 q:=by simp[l1];grind
lemma dB(p q):|AO p q|<=l1 p*l1 q:=by apply(Aa ..).t;rw[Am,Am,l1,AM];grind[aA,Y6,JQ _,AN _,BY _]
namespace RD.Rt
variable{L a T:O}{S:PH L a T}{B:RD S}{D:S.Z1}
def db L T:=1/PH.th L T
lemma SP(S:PH L a T):0<db L T:=Dp zL S.T
def Gd D p i j:=det (B.ve D<|B.rA p i) (B.ve D<|B.rA p j)=0
end RD.Rt
def Ix (p:Idx):R2:=((p.1:R),(p.2:R))
lemma RH(p q):Ix (p+q)=Ix p+Ix q:=by simp[Ix]
lemma iX(p q):Ix (p-q)=Ix p-Ix q:=by simp[Ix]
namespace RD
section
variable{L a δ:O}{S:PH L a δ}(B:RD S)(D:S.Z1)
def cls (f:B.n->R)p:=(if h:S.V _ then f ⟨p,h⟩ else 0:R)
@[simp] lemma Xj(f)(p):B.cls f p.1=f p:=by rw[cls,Df p.2]
structure Ph where
 goo:B.GD D
 A:R2≃L[R]R2
 X:B.n->R2
 m:B.J->R
 bw:Bp S B.rA X B.Sl
 inc:∀p r,(X p).2=B.Sl (B.rA p r)*(X p).1+m (B.rA p r)
 h:Idx->R2
 s:Idx->N->R
abbrev W d:=B.J->c6 d->R
abbrev Ft d:=(c6 d->R)×R2
namespace Ph
variable{B D}(P:B.Ph D)
def t l:=(P.A<|(Mh L a)⁻¹•B.ve D l:R2)
def p l:=((P.t l).1:R)
def r q (T:N)p:=((T:R)⁻¹•P.A (Ix<|p-q):R2)
def o q T p:=((P.s q T)⁻¹•(P.X p-P.h q):R2)
def l q T l:=((P.m l+B.Sl l*(P.h q).1-(P.h q).2)/P.s q T:R)
structure AU(q:Idx)(T K:N)(ε:R):Prop where
 V:0<P.s q T
 sit:∀p:B.n,p.1∈Y9 q (K*T)\/l1 (P.o q T p)<=K->l1 (P.o q T p-P.r q T p.1)<=ε
structure Gm:Prop where
 G:P.h (0,0)=(0,0)
 b:∀l,0<P.p l
 V:∀l,P.t l=(P.p l,B.Sl l*P.p l)
 lo:∃c:R,0<c/\∀l,c<=P.p l
 UP:∃C:R,0<C/\∀l,B.lV D l->P.p l<=C
 M:∀K:N,∀ε:R,0<ε->Uq λT=>P.AU (0,0) T K ε
variable{d:N}(v:B.W d)
def f (l:B.J):Ft d:=(v l,B.Sl l,P.p l)
def W (r:F3)(f:Ft d->R):Idx->R:=B.cls<|λp=>if B.Se D p then f<|P.f v<|B.rA p r else 0
def q (f:(F3->Ft d)->R):Idx->R:=B.cls<|λp=>if B.Se D p then f<|P.f v∘B.rA p else 0
structure Gen:Prop where
 Bd:∃C:R,0<C/\∀l,∀j,|v l j|<=C
 T:∀f:(F3->Ft d)->R,CT f->∃c:R,HG (P.q v f) c/\((∀x,0<=f x)->∀p,B.Se D p->0<f (P.f v∘B.rA p)->0<c)
end Ph
end
namespace Rt
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}(R:B.Rt)
lemma r{A:N0->Prop}{p}(P:0<p)(t:Lf (λk:N0=>𝔼 j∈k8 k,AI (A j)) aT<|Y5 p):∀N:N0,∃k≥N,A k:=by
 intro N;by_contra! h;let e k:𝔼 j∈k8 k,AI (A j)<=N/k:=by rw[eD,cr];apply DO _ zB;rw[gu];apply CL.2;rw[<-cr N];exact Cl zP
 exact P.neG<|oo t (TA.ai _) e
abbrev ka (h:B.GD D){i}(j:B.lV D _):=r (Lo (Mp S.T zP)<|h.t j)<|(h.all i).cp.trn (R.k D i)<|h.H i
include R in
abbrev x h{l}(hl:B.lV D l):=(let⟨k,_,K⟩:=R.ka h (by rwa[B.rR]) 0;⟨_,K,(R.p _ k).t<|B.rR l⟩:∃p:B.n,B.Se D p/\B.rA p (B.rol l)=l)
end Rt
namespace Ph
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{d:N}
lemma Gen.b{P:B.Ph D}{v:B.W d}(H:P.Gen v)(r)(f:Ft d->R)(F:CT f):∃c:R,HG (P.W v r f) c/\((∀x,0<=f x)->∀l,B.rol l=r->B.lV D l->0<f (P.f v l)->0<c):=by let⟨c,C,e⟩:=H.T (λx=>f<|x r)<|F.cp<|nt r;refine⟨c,C,?_⟩;rintro u l rfl L h;let⟨Z⟩:=P.goo.r;let⟨p,q,E⟩:=Z.x P.goo L;apply e zP p q;simpa[E]
end RD.Ph
abbrev Τ:=N×N×Idx
def IP{I X Y:Type*}(V:dA I)(E:I->bJ X)(f:I->X->Y)(w:I->R)(W:∀ᶠ i in V,0<w i):dA Y where
 sets:={s|∀ε:R,0<ε->∀ᶠ i in V,(#((E i).filter λq=>f i q∉s):R)<ε*w i}
 univ_sets:=λε e=>f1 W λi h=>by simp_all
 sets_of_superset:=by intro s t H p ε e;apply f1<|H ε e;intro i r;apply oL _ r;exact CL.2<|Cl<|nH _ λ_ _ h=>λS=>h<|p S
 inter_sets:=by
  intro s t H h ε e;apply f2 (H _<|Hp e)<|h _<|Hp e;intro i a b;refine oL (b:=((#((E i).filter λq=>f i q∉s)+#((E i).filter λq=>f i q∉t):N):R)) ?_ ?_
  ·apply CL.2;refine Ln (Cl ?_) (m5 ..);intro q Q;simp at Q⊢;tauto
  rw[Ca];linarith
def Ty (K:N):dA Τ:=IP ((aT:dA N).curry U) (λi=>Y9 0<|K*i.2) (λi q=>(i.1,i.2,q)) (λi=>(i.2:R)^2)<|eventually_curry_iff.2 (.of_forall λ_=>f1 ((Eg 0).fm UL) λn h=>zR)
lemma eT{K}{P:Τ->Prop}:(∀ᶠ x in Ty K,P x)↔∀e:O,0<e->∀ᶠ T:N in aT,Uq λR=>(#((Y9 0<|K*R).filter<|λq=>¬P (T,R,q)):O)<e*(R:O)^2:=Iff.rfl
lemma TG(K):Lf (λx:Τ=>x.2.1) (Ty K) U:=by refine r8.2 λs S=>eT.2 λε hε=>?_;refine .fa λ_=>?_;filter_upwards[S,(Eg 0).fm UL] with R hr hR;simp_all
lemma tY(K):Lf (λx:Τ=>x.1) (Ty K) aT:=by refine r8.2 λs S=>eT.2 λε hε=>?_;filter_upwards[S] with T ht;simp_all[f1<|(Eg 0).fm UL]
namespace Sw
lemma va:Lf (λn:N=>(n:R)⁻¹) aT<|Y5 0:=tendsto_inv_atTop_zero.cp TA
lemma w{q:Type*}{F:dA q}{f g:q->O}{a:O}(G:Lf g F<|Y5 a)(C)(h:∀P:R,0<P->∀ᶠ i in F,|f i-g i|<=C*P):Lf f F<|Y5 a:=qu.2<|λP e=>let t:=P/2/(|C|+1);let T:0<t:=zR;f2 (h t T) (qu.1 G _<|Hp e)<|λi p H=>by rw[de];rw[de] at H;let E:(|C|+1)*t=P/2:=zP;grind[Al (f i) (g i) a,Y7 (LA C) T.le]
def k (n:N):FS<|(gM×gM)×N×N:=lz×ˢk8 n×ˢ k8 n
def a (z:(gM×gM)×N×N):Idx:=(Sg z.1.1 z.2.2,Sg z.1.2 z.2.1)
lemma P(n:N)(f:Idx->R):∑z∈k n,f (a z)=∑z:gM×gM,RN f z.1 z.2 n*n*n:=by
 rw[k,nI];apply um rfl;intro z _;by_cases h:n=0;·simp[h]
 simp[nI,a,RN,eD,cr,<-my];field_simp
lemma J{n m:N}(h:n< m)(f:Idx->R)(F:∀p,0<=f p):∑p∈Y9 0 n,f p<=∑z∈k m,f (a z):=by apply Ln _<|sum_image_le_of_nonneg (s:=k m) (g:=a)<|λp _=>F p;apply SO _ λ_ _ _=>F _;intro p P;simp[Mx] at P;exact mi.2 ⟨((decide<|0<=p.1,decide<|0<=p.2),p.2.natAbs,p.1.natAbs),by simp[k];omega,by simp[a,Sg];grind⟩
lemma EU{f:Idx->O}(F:∀p,0<=f p){c E:O}(H:Rm f c)(hc:|c|<=E)(e:0<E)(K:N):∀ᶠ R:N in aT,∑p∈Y9 0<|K*R,f p<=8*(K+1:O)^2*E*(R:O)^2:=by let h (z:gM×gM):∀ᶠ R:N in aT,RN f z.1 z.2 ((K+1)*R)*↑((K+1)*R)*↑((K+1)*R)<=2*E*((K+1:O)*R)^2:=f1 ((To.1<|(H z.1 z.2).cp<|tendsto_atTop_mono (λn=>np n<|uP K) tendsto_id).2 _<|show c<c+E by linarith) (λR ht=>by rw[CM,Ca,uq,ma,<-sq];exact Y7 zP<|Sn _);apply f2 (EA.2 h)<|Eg 0;intro R u Q;apply(J (show K*R<(K+1)*R by rw[AM,om];omega) f F).t;rw[P];apply(ss<|λz _=>u z).t;simp;grind
lemma bL{u:Idx->R}{M c}(hb:∀p,|u p|<=M)(h:Rm u c):Lf (λn:N=>(∑p∈Y9 0 n,u p)/(n:R)^2) aT<|Y5<|4*c:=by
 let H (z:gM×gM):Lf (λn:N=>RN u z.1 z.2 (n+1)*(n+1:N)*(n+1:N)/(n:R)^2) aT<|Y5 c:=by let U:=(h z.1 z.2).cp<|tendsto_add_atTop_nat 1;let v:=U.mul<|(s4 1 va).pow 2;rw[b7,dC,mo] at v;apply v.aK;filter_upwards[Eg 0] with n q;rw[Cy];push_cast;field_simp
 let t:=tf lz<|λz _=>H z;simp only[sK,lI,dD,qo,nm,<-my,<-P] at t;let Z:=((s3 4 va).add<|(s0 va 2).cm 3).cm M;norm_num at Z;refine w t 1 λP E=>?_;filter_upwards[Z.ev<|gm E,Eg 0] with n e q;rw[<-Sd,av,bF<|Sn (n:R),om];apply Ln<|DO (show|∑p∈Y9 0 n,u p-∑z∈k<|n+1,u (a z)|<=M*(4*n+3) from by let Q:=J (uz n) (λp=>M+u p) zP;let V:=J (uz n) (λp=>M-u p) zP;simp only[Sa,SD,sK,nm,rx,k,Pr,cr,lI,dD,qo] at Q V⊢;grind)<|Sn _;apply Ln _<|Ll e;exact lq<|by field_simp
end Sw
def Vo A n:=(Y9 0 n).filter A
lemma Rm.V{A}{c}(h:Rm (λp=>AI<|A p) c){E}(e:0<E):∀ᶠ n:N in aT,(4*c-E)*(n:R)^2<=#(Vo A n)/\(#(Vo A n):R)<=(4*c+E)*(n:R)^2:=by apply f2 (qu.1 (Sw.bL (M:=1) (by grind[AI]) h) _ e)<|Eg 0;intro n p H;rw[de,gu] at p;let⟨a,b⟩:=i2.1 p;unfold Vo;exact⟨(LI zR).1 zP,(DI zR).1 zP⟩
def iS (f:Idx->R)k p:=∀x∈Y9 0 k,¬0<f (p+x)
lemma Fw(J:N){f:Idx->R}{c}(h:HG f c)(C:0<c){e}(hε:0<e):∃k:N,∀ᶠ n:N in aT,(#((Y9 0<|J*n).filter<|iS f k):R)<=e*(n:R)^2:=by
 obtain⟨g,b,H,L⟩:=h.2 C;have X:=Hp C;let T:0<e*(c/2)/(8*(J+1)^2):=zG;let⟨k,K,d,D,m⟩:=H.2 _ T;use k;apply f1<|Sw.EU (λ_=>AN _) m D.le T J;intro n h;rw[MD _ zR,ui] at h;rw[<-gu,<-mul_le_mul_iff_left₀ X,Su];apply Ln _ h;apply ss;intro p _;by_cases P:iS f k p
 ·rw[GE P,om];apply Ln _<|gP _;have B:rf g k p<=b-c/2:=by unfold rf RN;apply mS zP;intro i I;apply mS zP;intro j J;apply L;rw[aD];exact LN<|P _<|by simp[Mx,Sg] at I J⊢;omega
  linarith
 ·rw[gO P,tC];exact AN _
lemma OP{A:Idx->Prop}{c}(h:HG (λp=>AI<|A p) c)(P:0<c)(C:N):∀ᶠ k:N in aT,∀z∈Y9 0<|C*k,∃p∈Y9 z<|2*k,A p:=by
 let⟨s,S⟩:=Fw (C+1) h P oP;apply f3 (ET s) (Eg 0) S;intro k t u e z Z;by_contra! H;have w:=(CL.2<|Cl (by
  intro p Q;apply mf.2;refine⟨by simpa[AM,add_comm] using mA Q Z,λq R h=>?_⟩;have E:p+q∈Y9 z (2*k):=by simp[Mx] at Q R⊢;omega
  simp[gO<|H _ E] at h)).t e;rw[rx] at w;push_cast at w;nlinarith[(cn k:(0:R)<=_)]
abbrev AE:=R2
lemma Nl(x:AE):‖x‖<=l1 x:=c0 (JQ _)<|BY _
lemma KI(x:AE):l1 x<=2*‖x‖:=by rw[p6,na,fI];exact aA (LX ..) (lr ..)
lemma LZ:l1 0=0:=by simp[l1]
lemma KQ(x:AE):l1 (-x)=l1 x:=by simp[l1]
lemma Uz{x:AE}(h:x≠0):0<l1 x:=(norm_pos_iff.2 h).te<|Nl _
lemma JO(x y z:AE):l1 (x-z)<=l1 (x-y)+l1 (y-z):=by simpa using JK (x-y)<|y-z
lemma YP:CT l1:=g9.abs.add g8.abs
variable{I:Type*}
section
variable{F:dA I}
section
include I F
lemma TD{x y}{a b:AE}(X:Lf x F<|Y5 a)(Y:Lf y F<|Y5 b):Lf (λn=>AO (x n)<|y n) F<|Y5<|AO a b:=(X.ay.mul Y.ay).add<|X.aO.mul Y.aO
lemma BI{x}{a:AE}(X:Lf x F<|Y5 a):Lf (λn=>l1<|x n) F<|Y5<|l1 a:=X.ay.abs.add X.aO.abs
lemma JI{x:I->AE}{a:AE}(h:∀E:R,0<E->∀ᶠ n in F,l1 (x n-a)<=E):Lf x F<|Y5 a:=by exact qu.2<|λE e=>f1 (h _<|Hp e)<|λn H=>((Nl _).t H).tl<|Hl e
end
lemma vL{x:N->AE}{K}(h:Uq λn=>l1 (x n)<=K):Lf x U<|Y5<|lim x:=by exact lC (w3 (a:=(-K,-K)) (b:=(K,K)))<|f1 h<|λn H=>let X:=f0.1<|(JQ _).t H;let y:=f0.1<|(BY _).t H;⟨⟨X.1,y.1⟩,⟨X.2,y.2⟩⟩
lemma ix{p q}{k}(h:p∈Y9 q k):l1 (Ix p-Ix q)<=2*k:=by
 rw[Mx] at h;simp only[l1,Ix,p8,p7,fI];apply aA
 ·rw[f0];constructor<;>exact_mod_cast zG
 ·rw[f0];constructor<;>exact_mod_cast zG
lemma bO{p q}{k:N}(h:l1 (Ix<|p-q)<=k):p∈Y9 q k:=by let H:=f0.1<|(JQ _).t h;let P:=f0.1<|(BY _).t h;change-k<=((p.1-q.1:ZZ):R)/\((p.1-q.1:ZZ):R)<=k at H;change-k<=((p.2-q.2:ZZ):R)/\((p.2-q.2:ZZ):R)<=k at P;let hh:=xF H;let hv:=xF P;rw[Mx];omega
def KR (p:AE):Idx:=(⌊p.1⌋,⌊p.2⌋)
lemma NC(p):l1 (Ix (KR p)-p)<=2:=let h x:|(⌊x⌋:R)-x|<=1:=(by grind[Int.lt_floor_add_one x,Int.floor_le x]);(aA (h _)<|h _).t zA
namespace RD
variable{L a δ:O}{S:PH L a δ}
section
variable(B:RD S)
def y (p:B.n):AE:=(Mh L a)⁻¹•B.u p
def SC (t:R)p:=(t⁻¹•B.y p:AE)
lemma eE(p):l1 (B.y p-Ix p)<=2:=by let h:=MH S;rw[show B.y p-Ix p=(Mh L a)⁻¹•(B.u p-la _ p) by let u:la _ p=Mh L a•Ix p:=rfl;rw[u,Ss,iV zP];rfl,BP,af<|b3.2 h,Jo,b2 h,mc];exact B.uC p
lemma XG{t}(T:0<t)(p):l1 (B.SC t p-t⁻¹•Ix p.1)<=2/t:=by rw[SC,<-Ss,BP,af zG,ie];exact DO (B.eE p) zG
end
variable{D:S.Z1}{G:Sh D.T}{B:RD S}
lemma Rt.st(Z:B.Rt)(i)(k:ZZ):B.y (Z.pt i k)-B.y i.1=(k:R)•(Mh L a)⁻¹•Z.V i k:=by
 by_cases n:k=0;·simp[n,Z.H]
 unfold y;rw[<-Ss,smul_comm (k:R)];congr 1;ext<;>simp[Rt.V,Rt.q]<;>field_simp
lemma Rt.ax(Z:B.Rt)(i)(k:ZZ)(t):B.SC t i.1+((k:R)/t)•(Mh L a)⁻¹•Z.V i k=B.SC t (Z.pt i k):=by unfold SC;rw[dm,mc,<-uu,<-Z.st,<-smul_add,hF]
structure Ah(B:RD S){D:S.Z1}(G:Sh D.T) where
 rh:B.Rh G
 b:B.Rt
 p:B.n
 r:∀i j:F3,i≠j->¬Rt.Gd D p i j
 V:N->N
 P:∀j,j<=V j
 E:N->Idx->Prop
 h:∀j,∃c:R,0<c/\HG (λx=>AI<|E j x) c
 T:∀j x,E j x->∃q:B.n,q.1=x/\B.Se D q/\¬B.ba G (V j) x/\B.QE D q p (Dy j)
namespace Ah
variable(A:Ah B G)
def w (i:F3):AE:=(Mh L a)⁻¹•B.ve D (B.rA A.p i)
def m i:=(B.Sl<|B.rA A.p i:R)
abbrev WD{i j}h:=(by
 let p:=A.r i j h;let hu:=(MH S).a9;unfold Rt.Gd at p;let b:=(Mh L a)⁻¹;let e (x y:AE):det (b•x) (b•y)=b*b*det x y:=by simp[det];ring
 rw[w,w];grind:det (A.w i) (A.w j)≠0)
lemma e{i j}(h:i≠j):A.m i≠A.m j:=let e:a<=|A.m i-A.m j|:=B.JX h;λH=>by rw[H,sZ,Az] at e;exact(S.p 0).pos.neG e
end RD.Ah
end
namespace RD
variable{L a δ:O}{S:PH L a δ}{D:S.Z1}{G:Sh D.T}{B:RD S}
namespace Ah
variable(A:Ah B G)
lemma bQ{t b:R}(T:0<t)(B:0<b)(y:AE):KR (t•y)∈Y9 0 (⌈b*l1 y+2⌉₊*⌈t/b⌉₊):=by let k:=⌈t/b⌉₊;let C:=b*l1 y+2;let H:t<=k*b:=(DI B).1<|Li _;let K:(1:R)<=k:=let p:0<k:=zR;xF p;apply bO;rw[Sz,CM];let h:=JK (Ix (KR<|t•y)-t•y)<|t•y;rw[aC,BP,af T] at h;apply Ln _<|Y7 (Li C)<|cn k;linarith[NC<|t•y,K,Y7 H<|EV y]
variable{r:N->R}
structure Dw(A:Ah B G)(r:N->R)(y:AE) where
 s:N->B.n
 c:N->N
 F:Lf c U aT
 M:Lf r U aT
 HT:Uq λn=>A.E (c n)<|s n
 K:Uq λn=>(G.stt<|A.V<|c n:R)/r n<=Dy (c n)
 t:Lf (λn=>B.SC (r n)<|s n) U<|Y5 y
lemma Sm(l:Lf r U aT)(y):dk<|Dw A r y:=by let e:=λj n (p:B.n)=>A.E j p/\l1 (B.SC (r n) p-y)<=Dy j;let t:=fun(j n:N)=>(G.stt<|A.V j:R)/r n<=Dy j/\∃p,e j n p;let w (j):Uq λn=>t j n:=((l.ai _).ev<|i8<|DY j).a4 (by
  let w:=Dy j;let e:=DY j;let b:=8/w;have X:0<b:=zR;let⟨_,P,m⟩:=A.h j;let k:=λn=>⌈r n/b⌉₊;let K:Lf k U aT:=tendsto_nat_ceil_atTop.cp<|l.atTop_div_const X;filter_upwards[K.ev<|OP m P ⌈b*l1 y+2⌉₊,l.ev<|Eg 0,(To.1<|l.ai 8).2 _<|Hp e] with n u H s;let⟨x,X,E⟩:=u _<|bQ H X y;let⟨p,V,_⟩:=A.T j x E;rw[<-V] at X E;let g:=ix X;rw[CM,Nat.cast_ofNat] at g;let h:l1 (B.y p-r n•y)<=4*k n+4:=by apply(JO _ (Ix p) _).t;apply(aA (B.eE p)<|(JO _ _ _).t<|aA g<|NC _).t;grind
  refine⟨p,E,?_⟩;rw[show B.SC (r n) p-y=(r n)⁻¹•(B.y p-r n•y) by rw[Ss,iV H.a9,SC],BP,af<|b3.2 H,b2 H];apply h.t;let q:(k n:R)<r n/b+1:=zG;unfold b w at q;rw[div_div_eq_mul_div] at q;rw[Di H] at s;linarith);let⟨P,Q,v⟩:=sw t w;let⟨p,V⟩:=Iv<|v.m λn H=>(H (P n) LR).2;exact⟨⟨p,P,Q,l,V.m<|λ_ H=>H.1,v.m<|λn H=>(H (P n) LR).1,JI<|λε E=>f2 V ((To.1<|dZ.cp Q).2 _ E)<|λn H hn'=>by grind⟩⟩
variable{A}{y:AE}
lemma q{x y e}{a:R}(Y:Lf y U<|Y5 a)(E:Lf e U<|Y5 0)(h:Uq λn=>|x n-y n|<=e n):Lf x U<|Y5 a:=by simpa using((tendsto_zero_iff_abs_tendsto_zero<|λn=>x n-y n).2<|Sq (.fa λ_=>AN _) h E).add Y
namespace Dw
variable(Z:Dw A r y)
lemma f:Uq λn=>¬B.ba G (A.V<|Z.c n) (Z.s n)/\B.QE D (Z.s n) A.p (Dy<|Z.c n):=f1 Z.HT<|by grind[T]
abbrev o i c:=show Lf _ U<|Y5<|B.GQ D A.p i c from q Tn (dZ.cp Z.F)
  (Z.f.m λ_ h=>(h.2 ..).le)
lemma l:Lf (λn=>Dy<|A.V<|Z.c n) U<|Y5 0:=dZ.cp<|ta U (.fa λ_=>A.P _) Z.F
abbrev P:=Z.M.ev<|Eg 0
lemma th:Lf (λn=>(G.stt<|A.V<|Z.c n:R)/r n) U<|Y5 0:=Sq (f1 Z.P λ_ h=>zG) Z.K<|dZ.cp Z.F
omit Z in
abbrev Vb s (h:Lf r U aT):=show Lf _ _ _ by apply q Tn<|h.ai 1;apply f1<|h.ev<|Eg 0;intro n H;rw[show(⌊s*r n⌋:R)/r n-s=((⌊s*r n⌋:R)-s*r n)/r n by field_simp,av,af H];exact DO (f0.2 ⟨xS<|Int.lt_floor_add_one<|s*r n,xS<|Int.floor_le<|s*r n⟩) H.le
lemma e{s}(S:s≠0):Uq λn=>G.stt (A.V<|Z.c n)<(⌊s*r n⌋).natAbs:=by let p:=(Vb s Z.M).abs;apply f2 (Z.th.eventually_lt p zP) Z.P;intro n H h;rw[av,af h,div_lt_div_iff_of_pos_right h] at H;let p:=xF H;linarith
def j i s n:=(A.b.pt (Z.s n,i) ⌊s*r n⌋:B.n)
lemma g(i)(s)(n):B.rA (Z.j i s n) i=B.rA (Z.s n) i:=A.b.p ..
set_option maxHeartbeats 600000 in
lemma V(i)(s):Lf (λn=>B.SC (r n)<|Z.j i s n) U<|Y5<|y+s•A.w i:=by
 by_cases h:s=0;·simp[h,j,Rt.H,Z.t]
 let H:=f2 (Z.e h) Z.f λn p f=>B.AV G A.rh.goo A.b (i:=(Z.s n,i)) f.1 p.le;apply(Z.t.add<|(Vb s Z.M).smul<|Tn.smul<|let X:=q (Z.o i 1) Z.l<|H.m λ_ H=>H.1;let Y:=q (Z.o i 2) Z.l<|H.m λ_ H=>H.2;X.a0 Y).aK;exact .fa λn=>A.b.ax (Z.s n,i) ⌊s*r n⌋<|r n
end RD.Ah.Dw
lemma DS{x:AE}(h:x≠0):0<AO x x:=by by_contra! h';apply h;unfold AO at h';ext<;>simp<;>nlinarith
lemma DL(s:R)(x y:AE):AO (s•x) y=s*AO x y:=by simp[AO];ring
lemma DH(s:R)(x y:AE):AO x (s•y)=s*AO x y:=by simp[AO];ring
def BS (x:AE):R:=t4<|AO x x
lemma Ot(x):0<=BS x:=Real.sqrt_nonneg _
lemma RQ(x):BS x^2=AO x x:=qs<|dd (MN _)<|MN _
lemma x(x:AE):l1 x<=2*BS x:=by
 let e:|x.1|^2+|x.2|^2=BS x^2:=by grind[AO,RQ]
 exact aA (by nlinarith[Ot x]:|x.1|<=BS x) (by nlinarith[Ot x]:|x.2|<=BS x) |>.t zD
lemma TZ(x):BS x<=l1 x:=by nlinarith[RQ x,(LA _).t<|dB x x,EV x]
lemma tR{i:Type*}{F}{x:i->AE}{a}(X:Lf x F<|Y5 a):Lf (λn=>BS<|x n) F<|Y5<|BS a:=(TD X X).sqrt
namespace RD
variable{L a δ:O}{S:PH L a δ}
section
variable(B:RD S)
def A p:=(BS<|B.y p:R)
lemma Rd{t}(T:0<t)(p):BS (B.SC t p)=B.A p/t:=by rw[SC,λs x=>(by simp[BS,DL,DH,<-ma,<-sq,Real.sqrt_mul<|Sn _,t6]:BS _=|s| *BS x),af zG,ie];rfl
lemma DX{t}{p}(h:B.A p<=t):p.1∈Y9 0 ⌈2*t+2⌉₊:=bO<|by rw[Sz];let m:=JK (-(B.y p-Ix p))<|B.y p;rw[KQ,g2,aC] at m;apply m.t<|Ln _<|Li _;unfold A at h;linarith[B.eE p,x<|B.y p]
lemma KD(t):{p|B.A p<=t}.Finite:=Set.Finite.of_injOn (λp P=>B.DX P) zB zB
end
section
variable{D:S.Z1}{G:Sh D.T}
section
variable{B:RD S}
namespace Ah
variable(A:Ah B G)
lemma iw{y w:AE}(Y:BS y<=1)(W:AO y w≠0):∃t:R,BS (y+t•w)<1:=by
 let he t:AO (y+t•w) (y+t•w)=AO y y+2*t*AO y w+t^2*AO w w:=by simp[AO];ring
 let t:=-AO y w/AO w w;let d:AO (y+t•w) (y+t•w)=AO y y-AO y w^2/AO w w:=zP;use t;nlinarith[Ot y,Y,fY (AO y y)<|Dp (qN W)<|DS<|show w≠0 by intro rfl;simp[AO] at W,d,RQ y,RQ<|y+t•w]
variable{r:N->O}
lemma l{x:N->B.n}{u}(H:Uq λn=>0<r n)(X:Lf (λn=>B.SC (r n)<|x n) U<|Y5 u)(p:BS u<1):Uq λn=>B.A (x n)<r n:=f2 H ((tR X).ev<|gm p) λn h k=>by rwa[B.Rd h,div_lt_one h] at k
lemma k{y e:AE}(Y:BS y<=1)(E:e≠0):∃z:AE,0<AO (z-y) e/\∃i j:F3,i≠j/\∃t u:R,BS (z+t•A.w i)<1/\BS (z+u•A.w j)<1:=by
 let⟨i,j,H,t,u,P,Q⟩:∃i j:F3,i≠j/\∃t u:R,BS (y+t•A.w i)<1/\BS (y+u•A.w j)<1:=by
  by_cases h:y=0;·exact⟨0,1,by decide,0,0,by simp[h,(by simp[BS,AO]:BS 0=0)]⟩
  let o{i j:F3}(e:i≠j)(hi:AO y (A.w i)=0):AO y (A.w j)≠0:=λJ=>h (by exact pV ((e8.1<|by grind[det,AO]).bf<|WD A e)<|(e8.1<|by grind[det,AO]).bf<|WD A e);suffices∃i j:F3,i≠j/\AO y (A.w i)≠0/\AO y (A.w j)≠0 by let⟨i,j,H,hi,J⟩:=this;let⟨t,P⟩:=iw Y hi;let⟨u,Q⟩:=iw Y J;grind
  by_cases w:AO y (A.w 0)=0;·exact⟨1,2,by decide,zP,o zB w⟩
  by_cases K:AO y (A.w 1)=0;·exact⟨0,2,by decide,w,o zB K⟩
  grind
 let l:Lf (λn=>y+Dy n•e) aT<|Y5 y:=by simpa using(Tn (x:=y)).add<|s6 dZ<|Tn (x:=e)
 let⟨s,S,a⟩:=((s5 (tR<|l.add_const<|t•A.w i)<|gm P).a4<|s5 (tR<|l.add_const<|u•A.w j)<|gm Q).ah;refine⟨_,?_,i,j,H,t,u,S,a⟩;rw[aL,DL];exact Mp (DY s)<|DS E
lemma i{p}{f}(F:Lf f U<|Y5 1)(h:Uq λn=>BS (p n)<=f n):∃y,Lf p U (Y5 y)/\BS y<=1:=by let H:Uq λn=>l1 (p n)<=4:=f2 h (F.ev<|gm<|show(1:R)<2 by simp) (by grind[x]);grind[vL H,lO (tR<|vL H) F h]
end Ah
end
variable(B:RD S)
def rz p n:=(l1<|B.H p n-B.H B.center n:R)
def w (s:N->R)(p:B.n)(n:N):AE:=My (B.H B.center n) (s n)<|B.H p n
lemma Ws{p}(h:p≠B.center):Uq λn=>0<B.rz p n:=f1 (B.KF h) λn H=>Uz<|λe=>H<|(S.p n).Jm (B.zM _ n) (B.zM _ n)<|ek.1 e
lemma wR(n):B.rz B.center n=0:=by simp[rz,LZ]
lemma Rs(s)(p)(n):B.w s p n=(s n)⁻¹•(B.H p n-B.H B.center n):=by ext<;>simp[w,My,ie]
lemma rN{s}(p){n}(h:0<s n):l1 (B.w s p n)=B.rz p n/s n:=by rw[Rs,BP,af zG,ie];rfl
lemma rM{s}(h:Uq λn=>0<s n){p q}{u v}(H:Lf (B.w s p) U<|Y5 u)(V:Lf (B.w s q) U<|Y5 v):0<=AO (B.y q-B.y p) (v-u):=by rw[y,y,<-Ss,DL];exact mn (b3.2<|MH S).le<|Ge (TD (B.di p q)<|V.bo H)<|f1 h<|λn P=>by rw[Rs,Rs,<-Ss,Sb,DH];exact mn zG<|let a:=S.p n;Ln (mn a.g zR)<|a.Yw _ _ (a.W _<|B.zM p n)<|a.W _<|B.zM q n
def TS{α:Type*}(p:α->B.n)(u:Ij p)(s:N->R)(J:∀n,0<s n)(k:Lf s U<|Y5 0)(X:α->AE)(m:∀i,Lf (B.w s<|p i) U<|Y5<|X i):Bp S (B.rA∘p) X B.Sl where b:=s;j:=J;V:=k;org:=B.H B.center;z:=B.z∘p;i:=B.Lq;sit i:=.fa λ_=>B.zM (p i) _;JT _ _ h:=B.KF<|u.ne h;JS _ _ h:=B.LD h;tH i r:=B.lZ (p i,r);loc i:=m i;Sl i r:=(B.KE ((p i),r)).aK<|f1 (B.lZ ((p i),r)) λn h=>cA (λl=>(S.p n).Sl l _) h
abbrev ri{s}S T{p q}{u v}(P:Lf (B.w s p) U<|Y5 u)(V:Lf (B.w s q) U<|Y5 v){i j}(H:B.rA p i=B.rA q j):=(by let X:=λx:B.n=>lim<|B.w s x;let e{x:B.n}{w:AE}(h:Lf _ U _):X x=w:=h.limUnder_eq;let Q (x:{x:B.n//x=p\/x=q}):Lf (B.w s x.1) U<|Y5<|X x.1:=zP;rw[<-e P,<-e V];exact(B.TS _ zB s S T _ Q).W (s:=⟨p,zP ⟩) (t:=⟨q,zP ⟩) (r:=i) (q:=j) H:v.2-u.2=B.Sl (B.rA p i)*(v.1-u.1))
def wc p n:=(if 0<B.rz p n then B.rz p n else 1:R)
lemma RS(p)(n):0<B.wc p n:=by grind[wc]
lemma Rq{p}(h:p≠B.center):Uq λn=>B.wc p n=B.rz p n:=(B.Ws h).m λ_ H=>ip H
lemma rZ{p}(h:p≠B.center):Lf (B.wc p) U<|Y5 0:=((B.Xz ..)).aK<|(B.Rq h).m λ_ n=>n.s
def o p:=(lim<|B.w (B.wc p) p:AE)
section
variable{p:B.n}(T:p≠B.center)
include p T
abbrev YK:=show Uq λn=>l1 (_)=1 from f1 (B.Rq T) λn h=>by rw[B.rN _<|B.RS p n,<-h,Ds (B.RS p n).a9]
abbrev QJ:=show Lf _ U<|Y5<|B.o p from vL<|(B.YK T).m λ_ n=>n.le
abbrev YJ:=tU (BI<|B.QJ T) Tn<|B.YK T
lemma YI:B.o p≠0:=λh=>let H:=B.YJ T;by grind[LZ]
end
def nr q p:=∃C:R,0<C/\Uq λn=>B.rz p n<=C*B.rz q n
lemma Kk(q):B.nr q B.center:=⟨1,oP,.fa λn=>by rw[B.wR,om];exact(EV _)⟩
lemma ng{q p u}(Q:¬B.nr q p)(H:B.nr q u):Lf (B.w (B.wc p) u) U<|Y5 0:=let⟨C,c,h⟩:=H;JI<|λε e=>f3 h (qg.2<|λE=>Q ⟨_,Dp c e,E⟩) (B.Rq<|show p≠B.center by grind[B.Kk q])<|λn H v E=>by rw[Sz,B.rN _<|B.RS p n,DI<|B.RS p n];apply Ln H;rw[<-mh,not_le,Di e] at v;grind
lemma cI{q u v p}{i j}(h:i≠j)(H:B.rA u i=B.rA p i)(J:B.rA v j=B.rA p j)(U:B.nr q u)(V:B.nr q v):B.nr q p:=by
 by_contra P;let n:p≠B.center:=by grind[B.Kk q]
 let e:=B.QJ n;let x:=B.ri (B.RS p) (B.rZ n) (B.ng P U) e H;let y:=B.ri (B.RS p) (B.rZ n) (B.ng P V) e J;simp at x y;let z:(B.o p).1=0:=by_contra λe=>(nZ.1<|gU.1<|(S.p 0).pos.te<|B.JX h) (mul_right_cancel₀ e<|x.s.t y)
 apply B.YI n<|pV z<|by rw[x,z,tB];rfl
end
section
variable(B:RD S)
lemma jD(d)(D:d≠B.center)(h:¬∃q,q≠B.center/\∀x,B.nr q x)(t):∃p q,t<B.A p/\¬B.nr q p/\∀x,B.A x<B.A p->B.nr q x:=by
 let V:=(B.KD t).toFinset;let⟨q,Q,w⟩:∃q,q≠B.center/\∀x∈V,B.nr q x:=by
  let V:=vv d V;choose p hp hu using λn=>V.aq (λx=>B.rz x n) ⟨d,MI ..⟩;let⟨q,Q⟩:=sT p (.fa hp);let e (x)(j:x∈V):Uq λn=>B.rz x n<=B.rz q n:=f1 Q λn hh=>zP;refine⟨q,?_,λx j=>⟨1,oP,?_⟩⟩
  ·intro h;let⟨n,hlt,l⟩:=((B.Ws D).a4 (e d (MI ..))).ah;rw[h,B.wR] at l;order
  ·grind
 let⟨x,j⟩:=sL.1<|λP=>h ⟨q,Q,P⟩;let T:=(B.KD<|B.A x).toFinset.filter<|λp=>¬B.nr q p;let e p:p∈T↔B.A p<=B.A x/\¬B.nr q p:=by simp[T]
 let⟨p,hp,H⟩:=T.aS B.A ⟨x,zP⟩;exact⟨p,q,ln λu=>((e p).1 hp).2<|w p<|by simpa[V] using u,zP⟩
variable{D:S.Z1}{G:Sh D.T}
lemma IA(A:Ah B G)(M:R):∃j:N,∀r:R,(j:R)<=r->∀p,B.A p<=(1+1/((j:R)+1))*r->∀e,l1 e=1->∀F:B.n->AE,(∀x u v,B.A u<r->B.A v<r->∀i E:F3,i≠E->B.rA u i=B.rA x i->B.rA v E=B.rA x E->l1 (F x)<=M/((j:R)+1)/\(0<r->0<=AO (B.SC r x-B.SC r p) (F x-e)))->False:=by
 by_contra! h;choose r u p m e g F k using h;let f:=ta U (.fa u)<|TA.a1 UL;let H:=λn=>B.SC<|r n;let w:=f.ev<|Eg 0;let t:=vL (.fa λn=>(g n).le);let b:lim e≠0:=let Q:=tU (BI t) Tn (.fa g);λW=>by rw[W,LZ] at Q;exact zN Q
 let J:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=R)).a1 UL;let K:Lf (λn:N=>1+1/((n:R)+1)) U<|Y5 1:=by simpa using J.const_add 1
 let Q:Uq λn=>BS (H n<|p n)<=1+1/((n:R)+1):=f1 w λn P=>by unfold H;rw[B.Rd P,DI P];exact m n
 let⟨y,C,X⟩:=Ah.i K Q;let⟨z,W,i,j,a,c,s,P,T⟩:=A.k X b;let⟨D⟩:=A.Sm f z;let V:=f3 w (Ah.l w (D.V i c) P) (Ah.l w (D.V j s) T) λn h l s=>let P:=(k n).1 _ _ _ l s i j a (D.g _ _ _)<|D.g _ _ _;And.intro P.1<|P.2 h;let Z:Lf (λn=>F n<|D.s n) U<|Y5 0:=by apply JI;intro ε d;let l:=J.cm M;rw[tB] at l;apply f2 V<|(To.1 l).2 _ d;intro n q H;rw[Sz];rw[mul_one_div] at H;exact q.1.t H.le
 apply W.neG;let w:=Ge (TD (s7 D.t C)<|Z.bo t)<|V.m λn q=>q.2;rw[fS] at w;simp only[AO,qa,p9,hO] at w⊢;grind
abbrev jB (A:Ah B G):=by by_contra h;let⟨j,J⟩:=IA B A 0;let⟨p,q,u,T,S⟩:=B.jD (A.b.pt (B.center,0) 1) ((A.b.J (B.center,0)).ne (by simp)∘λe=>e.t (A.b.H (B.center,0)).s) h j;apply J _ u.le p (Lu ((cn _).t u.le) zG) _ (B.YJ<|λ(e:p=B.center)=>T<|e.s▸B.Kk q)<|λ_=>0;intro x y z s K i k d Q U;rw[LZ,zero_div];refine⟨i9,?_⟩;intro t;unfold SC;rw[<-Ss,DL];apply mn (b3.2 t).le;exact B.rM (.fa<|B.RS p) (B.QJ<|by intro rfl;exact T<|B.Kk q)<|B.ng T<|B.cI d Q U (S _ s)<|S _ K
structure DW(B:RD S) where
 X:B.n->AE
 bw:Bp S B.rA X B.Sl
 ez:X B.center=0
 T:∃p,X p≠0
 kL:∀p q,0<=AO (B.y q-B.y p) (X q-X p)
namespace DW
variable{B}(Y:B.DW)
def V i:=((Y.X (B.p i).1).2-B.Sl i*(Y.X (B.p i).1).1:R)
lemma inc(p)(i):(Y.X p).2=B.Sl (B.rA p i)*(Y.X p).1+Y.V (B.rA p i):=by unfold V;grind[Y.bw.W (s:=p) (r:=i) (t:=(B.p _).1) (B.rR _).s]
end DW
namespace DW
variable{B}(Y:B.DW)
def l p:=l1<|Y.X p
def c t:=(vv 0<|(B.KD t).toFinset.image<|Y.l:FS R)
def x t:=((Y.c t).max' ⟨0,MI ..⟩:R)
lemma q(t):0<=Y.x t:=nK _ _ (MI ..)
lemma H{t}{p}(h:B.A p<=t):Y.l p<=Y.x t:=nK _ _<|mr<|Mo _ (xJ h:p∈(B.KD t).toFinset)
lemma A{t}(h:0<Y.x t):∃p,B.A p<=t/\Y.l p=Y.x t:=by let e:Y.x t∈Y.c t:=Finset.max'_mem ..;rw[c] at e;aesop
lemma J{u p}{i}(h:B.rA u i=B.rA p i){t}(U:Y.l u<=t):|(Y.X p).2-B.Sl (B.rA p i)*(Y.X p).1|<=L*t:=by
 let m:=B.Sl<|B.rA p i;rw[show(Y.X p).2-m*(Y.X p).1=(Y.X u).2-m*(Y.X u).1 by grind[Y.inc p i,Y.inc u i]];apply Ln (As ..);rw[Am];apply Ln _<|Y6 U (S.p 0).V.le;unfold l l1;rw[Ma,aD];exact aA (Y7 (B.sB _)<|AN _)
 <|Lu zG (S.p 0).k
def K (L a:R):=L/sep L a
lemma w{u v p}{i j}(h:i≠j)(Q:B.rA u i=B.rA p i)(J:B.rA v j=B.rA p j){t}(U:Y.l u<=t)(V:Y.l v<=t):Y.l p<=K L a*t:=by rw[K,vq,LI (S.p 0).e,mc];let e:=(S.p 0).Lr (B.JX h) (B.sB _) (Y.J Q U)<|Y.J J V;apply e.t;let:=(AN _).t<|Y.J Q U;linarith
end DW
end
variable{B:RD S}
namespace DW
variable(Y:B.DW)
def b (s:R)p:=s⁻¹•Y.X p
lemma f{s}(S:0<s)(p):l1 (Y.b s p)=Y.l p/s:=by rw[b,BP,af zG,ie];rfl
lemma W{r s}(h:0<r)(S:0<s)(p z):0<=AO (B.SC r z-B.SC r p) (Y.b s z-Y.b s p):=by unfold b SC;rw[<-Ss,<-Ss,DL,DH];exact mn zG<|mn zG<|Y.kL p z
variable{D:S.Z1}{G:Sh D.T}
def Str (j:N):=∀r:R,(j:R)<=r->Y.x ((1+1/((j:R)+1))*r)<=((j:R)+1)*Y.x r
lemma t(A:Ah B G):∃j,Y.Str j:=let⟨n,k⟩:=IA B A<|K L a;⟨n,λr h=>by by_contra! l;let⟨p,P,w⟩:=Y.A<|(mn zR<|Y.q _).tl l;rw[<-w] at l;let e:=(mn zR<|Y.q _).tl l;apply k _ h p P (Y.b _ p) (by rw[Y.f e,Ds e.a9])<|Y.b<|Y.l p;intro x u v U V i j D H E;refine⟨?_,λt=>Y.W t e ..⟩;rw[Y.f e,DD e zR];let c:0<=K L a:=dN (S.p 0).V.le (S.p 0).e.le;exact(Y7 (Y.w D H E (Y.H U.le)<|Y.H V.le) (zR:0<=(n:R)+1)).t zg⟩
variable{Y}
lemma Str.i{j}(h:Y.Str j){T:N}(J:j<=T)(k):Y.x ((1+1/((j:R)+1))^k*T)<=((j:R)+1)^k*Y.x T:=by induction k with |zero=>simp |succ k ih=>rw[ps,ps,ma,ma];exact(h _<|(CL.2 J).t<|Lu zG zG).t<|Y6 ih zP
variable(Y)
lemma p:Uq λn=>0<Y.x n:=let⟨p,h⟩:=Y.T;f1 ((TA.a1 UL).ev<|ET<|B.A p) λ_ P=>(Uz h).te<|Y.H P
end RD.DW
structure PL(R:AE->AE->Prop)(w:F3->AE)(m:F3->O):Prop where
 d:∀i j,i≠j->det (w i) (w j)≠0
 D:∀i j,i≠j->m i≠m j
 mono:∀{x y u v},R x u->R y v->0<=AO (y-x) (v-u)
 Bd:∀K:O,∃C:O,0<C/\∀{x u},R x u->l1 x<=K->l1 u<=C
 r:R 0 0
 n:∃x u,R x u/\u≠0
 shf:∀(x:AE),∃u,R x u/\∀(i:F3)(t:O),∃v,R (x+t•w i) v/\v.2-u.2=m i*(v.1-u.1)
namespace RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{A:Ah B G}
abbrev HW:Lf (λn:N=>(n:R)) U aT:=TA.a1 UL
abbrev Fr:=HW.ev<|Eg 0
namespace Ah
lemma o(A:Ah B G)(y):dk<|A.Dw (λn=>(n:R)) y:=A.Sm HW _
end Ah
namespace DW
variable(Y:B.DW)
lemma j(B:RD S)(p):Lf (λn:N=>B.SC n p) U<|Y5 0:=by simpa[SC] using HW.inv_tendsto_atTop.smul_const<|B.y p
def M (T:N)p:=(Y.b (Y.x T) p:AE)
def r x u:=∃p:N->B.n,Lf (λn:N=>B.SC n<|p n) U (Y5 x)/\Lf (λn=>Y.M n<|p n) U (Y5 u)
lemma k(h:Ah B G)(K):∃C:R,0<C/\Uq λn=>∀p:B.n,BS (B.SC n p)<=K->l1 (Y.M n p)<=C:=by let⟨j,J⟩:=Y.t h;let⟨k,v⟩:=pow_unbounded_of_one_lt K<|show 1<1+1/((j:R)+1) from i5 _ zG;exact⟨((j:R)+1)^k,zG,f3 ((ET j).fm UL) Fr Y.p λn H t s=>λp P=>by rw[B.Rd t,DI t] at P;rw[M,Y.f s,DI s];exact(Y.H<|P.t<|Y7 v.le<|cn _).t<|J.i H k⟩
lemma o(h:Ah B G){p:N->B.n}{x}(X:Lf (λn:N=>B.SC n<|p n) U<|Y5 x):∃u,Lf (λn=>Y.M n<|p n) U<|Y5 u:=let⟨C,_,c⟩:=Y.k h<|BS x+1;⟨_,vL (K:=C)<|by grind[f2 c<|(To.1<|tR X).2 _<|i7 _]⟩
lemma v(s){p z}{i j}(h:B.rA p i=B.rA z j):(Y.b s z).2-(Y.b s p).2=B.Sl (B.rA p i)*((Y.b s z).1-(Y.b s p).1):=by simp[b,p4,sE,<-mb,Y.bw.W h];ring
lemma pl(h:Ah B G):PL Y.r h.w h.m:=by
 refine⟨λ_ _ V=>h.WD V,λ_ _ V=>h.e V,?_,?_,?_,?_,?_⟩
 ·intro x y u v⟨p,l,H⟩⟨z,m,J⟩;apply Ge (TD (s7 m l)<|s7 J H) (f2 Fr Y.p λn P s=>Y.W P s ..)
 ·exact λK=>let⟨C,c,k⟩:=Y.k h<|K+1;⟨C,c,by intro x u⟨p,l,H⟩ hx;grind[ot<|BI H,f2 k<|(To.1<|tR l).2 _<|((TZ x).t hx).tl<|i7 _]⟩
 ·refine⟨λ_=>B.center,j _ _,?_⟩;simp[M,b,Y.ez]
 ·let⟨p,w⟩:=Iv<|Y.p.m λn P=>Y.A P;obtain⟨x,hx,_⟩:=Ah.i Tn (f2 w Fr λn P W=>by rw[B.Rd W,iH W];exact P.1);let⟨u,H⟩:=Y.o h hx;refine⟨x,u,⟨p,hx,H⟩,?_⟩;let o:=by apply tU (BI H) Tn;filter_upwards[w,Y.p] with n P s;rw[M,Y.f s,P.2,Ds s.a9]
  intro m;rw[m,LZ] at o;exact zN o
 ·intro x;let⟨Z⟩:=h.o x;let⟨u,H⟩:=Y.o h Z.t;refine⟨u,⟨Z.s,Z.t,H⟩,?_⟩;intro i t;let⟨v,J⟩:=Y.o h<|Z.V i t;refine⟨v,⟨Z.j i t,Z.V i t,J⟩,?_⟩;apply tU ((tg J).bo<|tg H) (s9 (Z.o i 0)<|(s8 J).bo<|s8 H) (.fa λn=>Y.v _ (Z.g i t n).s)
end RD.DW
structure Bh(R:AE->AE->Prop)(w:F3->AE)(m:F3->O) (F:AE->AE):Prop where
 d:PL R w m
 k:∃C:O,0<C/\∀x,l1 x<=1->l1 (F x)<=C
 P:∀{x u},R x u->∀y,0<=AO (y-x) (F y-u)
 shf:∀x i (t:O),(F<|x+t•w i).2-(F x).2=m i*((F<|x+t•w i).1-(F x).1)
namespace PL
lemma V{u v:AE}{M}(U:l1 u<=M)(V:l1 v<=M):l1 (u-v)<=2*M:=by grind[se,JK,aA,KQ]
variable{R:AE->AE->Prop}{w:F3->AE}{m:F3->O}(H:PL R w m)
include H in
lemma B(W:∀i,0<(w i).1+m i*(w i).2):∃F,Bh R w m F:=by
 obtain⟨t,T⟩:=Infinite.exists_notMem_finset<|lz.image λi=>(w i).2/(w i).1;let u:AE:=(1,t);choose g G Q using H.shf;let r(x:AE)(n):=x+Dy n•u;let a(x:AE):Lf (r x) U<|Y5 x:=by simpa[r] using(Tn (x:=x)).add<|(tp dZ UL).smul<|Tn (x:=u)
 let F(x):=lim<|g∘r x;let b(x):Lf (g∘r x) U<|Y5<|F x:=by let⟨C,_,q⟩:=H.Bd<|l1 x+1;exact vL<|f1 ((To.1<|BI<|a x).2 _<|i7 _) λn h=>q (G _) h.le
 refine⟨F,H,?_,?_,?_⟩
 ·let⟨C,c,k⟩:=H.Bd 2;exact⟨C,c,λx X=>ot (BI<|b x)<|f1 ((To.1<|BI<|a x).2 2 zD) λn h=>k (G _) h.le⟩
 ·exact λ{_ _}U y=>Ge (TD ((a y).sc _)<|(b y).sc _) (.fa λ_=>H.mono U<|G _)
 ·intro x i s;let c:=(1+m i*t)/((w i).1+m i*(w i).2);let d:=u-c•w i;have E:d.1+m i*d.2=0:=by simp[d,u,c];field_simp[(W i).a9];ring
  have D:d.2≠0:=by intro e;apply T;simp[d,u] at e E;exact mi.2 ⟨i,zB,by apply(eQ<|by grind).2;grind⟩
  let p(x:AE)(s:O):0<=AO d (F (x+s•w i)-F x):=by apply Ge<|TD Tn<|(b _).sc _;apply Filter.Eventually.of_forall;intro j;apply Ge<|TD Tn<|(b x).const_sub _;apply f1<|(To.1<|tp dZ UL).2 _<|DY j;intro n S;let z:=Dy j-Dy n;let⟨v,V,e⟩:=Q (r x n) i<|s+z*c;let f:=H.mono V<|G<|r (x+s•w i) j;rw[show r (x+s•w i) j-(r x n+(s+z*c)•w i)=z•d by unfold r d z;module,DL] at f;let f:=No f<|sub_pos.2 S;simp only[AO,Cy,p8,p7] at f⊢;linarith only[f,jd (·*d.2) e,jd (·*(v.1-(g<|r x n).1)) E]
  let a:=p x s;let b:=p (x+s•w i)<|-s;simp[AO] at a b;apply Ul D;linarith only[a,b,jd (·*((F<|x+s•w i).1-(F x).1)) E]
end PL
namespace Bh
variable{R:AE->AE->Prop}{w:F3->AE}{m:F3->O}{F:AE->AE}(H:Bh R w m F)
lemma S{u v:AE}(h:det u v≠0)(x):∃a b:O,x=a•u+b•v:=⟨det x v/det u v,det u x/det u v,by ext<;>simp<;>field_simp<;>unfold det<;>ring⟩
lemma T{x:AE}{a b}(h:a≠b)(X:x.2=a*x.1)(hy:x.2=b*x.1):x=0:=let e:x.1=0:=zP;pV e<|by simp[X,e]
include H in
lemma p(x q:AE)(i:F3)(a:O):let z:=F (x+q+a•w i)-F (x+q)-(F (x+a•w i)-F x)
  z.2=m i*z.1:=by simp[p8,H.shf,mb]
include H in
abbrev l x{i j:F3}(h:i≠j)(a b:O):=show _=F _-F x by apply ek.1;apply T (H.d.D i j h)<|H.p x _ i a;rw[λx p q (F:AE->AE)=>(by abel:F (x+q+p)-F (x+q)-(F (x+p)-F x)=F (x+p+q)-F (x+p)-(F (x+q)-F x))];exact H.p x _ j b
lemma t(i):∃j k:F3,i≠j/\i≠k/\j≠k:=by decide+revert
include H in
abbrev f x y i a:=(let⟨j,k,h,K,J⟩:=t i;by obtain⟨b,c,rfl⟩:=S (H.d.d _ _ J) y;rw[<-ew x,H.l _ K,H.l _ h]:F (x+y+a•w i)-F (x+y)=F (x+a•w i)-F x)
def n:AE→+AE where toFun x:=F x-F 0;map_zero':=zP;map_add':=λx y=>by obtain⟨b,c,rfl⟩:=S (H.d.d 0 1 zB) y;have u:=H.f 0 x 0 b;have v:=H.f (b•w 0) x 1 c;simp only[za] at u;rw[aD _ x,ew] at v;grind
lemma h:CT H.n:=by let⟨C,_,c⟩:=H.k;let e:{x:AE|l1 x<=1}∈Y5 0:=(Continuous.tendsto YP 0).ev<|i8 (by rw[LZ];simp);apply H.n.continuous_of_isBounded_nhds_zero e;exact (Metric.isBounded_iff_subset_closedBall 0).2<|⟨2*C,by rintro _⟨x,j,rfl⟩;rw[Mb,dz];exact(Nl _).t (PL.V (c x j)
 <|c 0<|by rw[LZ];simp)⟩
include H in
lemma continuous:CT F:=by let h:CT<|λx=>F x-F 0:=H.h;simpa using h.add_const<|F 0
include H in
lemma u{x u}(U:R x u):F x=u:=by
 let e:=u-F x;let i:Lf id (𝓝[>](0:O)) _:=lW r6;let p:=by apply Ge<|TD (Tn (x:=e))
  <|((H.continuous.aI x).cp<|by simpa using(Tn (x:=x)).add<|i.smul<|Tn (x:=e)).sc u;apply f1 c5;intro t P;let m:=H.P U<|x+t•e;rw[aL,DL] at m;exact No m P
 by_contra h;let P:=DS<|nZ.2<|Ne.symm h;rw[<-g2 u<|F x] at p;simp only[AO,qa,p9] at p P;grind
def r:AE→L[O] AE:=H.n.toRealLinearMap H.h
lemma a(x):H.r x=F x:=(by rw[H.u H.d.r,Sz]:F x-F 0=F x)
end Bh
namespace RD
variable{L a c:O}{S:PH L a c}(B:RD S)
def Iq (D:S.Z1)(l:B.J):AE:=(Mh L a)⁻¹•B.ve D l
variable{B}{D:S.Z1}{G:Sh D.T}{A:Ah B G}{q:N->Idx}{T:N->N}
namespace Ah
lemma d(A:Ah B G)(l):2<=(B.Iq D l).1+B.Sl l*(B.Iq D l).2:=by simp only[Iq,ve,p4,p3,sE];rw[Mc _,<-Ma,le_inv_mul_iff₀<|MH S];unfold Mh;grind[A.b.z A.rh.goo l]
end Ah
namespace DW
variable(Y:B.DW)
structure Ch(A:Ah B G) where
 m:AE≃L[R] AE
 F:∀{p:N->B.n}{x:AE},Lf (λn:N=>B.SC n<|p n) U (Y5 x)->Lf (λn=>Y.M n<|p n) U (Y5<|m x)
lemma u(A:Ah B G):dk<|Y.Ch A:=by
 let d:=Y.pl A;let⟨F,f⟩:=d.B<|λi=>Lo (zA:(0:R)<2)<|A.d<|B.rA A.p i;let M:=f.r;let m i:(M<|A.w i).2=A.m i*(M<|A.w i).1:=by simpa[M,one_smul,za,f.u d.r,Sz,f.a] using(f.shf 0 i 1)
 let P{x u}(h:Y.r x u):M x=u:=(f.a _).t<|f.u h;let Q i:(M<|A.w i).1≠0:=by
  intro e;let⟨x,u,H,X⟩:=d.n;let⟨j,k,h,K,J⟩:=Bh.t i;let R j (h:i≠j):(M x).2=A.m j*(M x).1:=by obtain⟨s,t,rfl⟩:=Bh.S (d.d _ _ h) x;simp[m i,m j,e];ring
  exact X<|(P H).s.t<|Bh.T (d.D _ _ J) (R j h)<|R k K
 let T:Sj M:=λx=>by obtain⟨s,t,hx⟩:=Bh.S (by rw[show det _ (M<|A.w 1)=(M<|A.w 0).1*(M<|A.w 1).1*(A.m 1-A.m 0) by rw[det,m 0,m 1];ring];grind[d.D 1 0 zB]) x;use s•A.w 0+t•A.w 1,ze
 refine⟨(LinearEquiv.ofBijective _ ⟨uS.2 T,T⟩).toContinuousLinearEquiv,?_⟩;intro p x X;change Lf _ U<|Y5<|M x;let⟨u,H⟩:=Y.o A X;rw[P<|show Y.r x u from⟨p,X,H⟩];exact H
variable(C:Y.Ch A)
variable{p:N->B.n}{y:AE} in
abbrev i (P:Lf (λn:N=>B.SC n<|p n) U<|Y5 y):=show Lf _ _ _ by let E:Lf (λn:N=>B.SC n (p n)-(n:R)⁻¹•Ix (p n).1) U<|Y5 0:=JI<|λε e=>f2 Fr ((To.1<|HW.ai 2).2 _ e) (λn H t=>by rw[Sz];exact(B.XG H _).t zP);simpa[cD,iy,Sz,Mm] using(C.m.continuous.aI<|y-0).cp<|P.bo E
def d:B.Ph D where goo:=A.rh.goo;A:=C.m;X:=Y.X;m:=Y.V;bw:=Y.bw;inc:=Y.inc;h:=λ_=>0;s:=λ_ n=>Y.x n
include C in
lemma z{p:N->B.n}{K}(w:Uq λn=>l1 (Y.M n<|p n)<=K):∃x,Lf (λn:N=>B.SC n<|p n) U<|Y5 x:=by
 let r:=λn:N=>B.SC n<|p n;let X:=λn=>Y.M n<|p n;let H:Lf X U<|Y5<|lim X:=vL w;by_contra e;let J:Lf (λn=>l1<|r n) U aT:=r5.2 λb=>by by_contra v;exact e ⟨_,vL (K:=b)<|(qg.2 v).m zP⟩
 let d:=λn=>(l1<|r n)⁻¹;let u:=λn=>d n•r n;let b:=J.ev<|Eg 0;let W:Uq λn=>l1 (u n)=1:=b.m λn z=>by rw[BP,af<|b3.2 z,je z.a9]
 let t:=vL<|W.m λ_ v=>v.le;let⟨D⟩:=A.o<|C.m.symm<|lim X+lim u;let V:=(C.F D.t).bo H;rw[wN,aL] at V;let j:=Ge (TD ((J.inv_tendsto_atTop.smul D.t).bo t) V)
   (f3 b Fr Y.p λn s E R=>by rw[Pi.inv_apply,<-Ss,DL];exact mn zG<|Y.W E R _ _);rw[zero_smul,fS] at j;let a:=tU (BI t) Tn W;let o:=DS (show lim u≠0 from λb=>by rw[b,LZ] at a;exact zN a);simp[AO,qa,p9,neg_mul] at j o;linarith
lemma P(K){t}(E:0<t):Uq λn=>(Y.d C).AU (0,0) n K t:=by filter_upwards[Y.p,(show Uq λn=>∀p:B.n,p.1∈Y9 0 (K*n)\/l1 (Y.M n p)<=K->l1 (Y.M n p-(n:R)⁻¹•C.m (Ix p.1))<=t from by
  by_contra e;have H:=qg.2 e;simp only[sL,sM] at H;let⟨p,P⟩:=Iv H;let⟨x,H⟩:∃x,Lf (λn:N=>B.SC n<|p n) U<|Y5 x:=by
   rcases qf.1<|P.m λ_ H=>H.1 with k|k;·exact⟨_,vL (K:=2*K+1)<|f3 Fr k ((To.1<|HW.ai 2).2 _ oP)<|λn t Q k=>let v:=(n:R)⁻¹•Ix (p n).1;let H:=JK (B.SC n (p n)-v) v;by rw[aC,aD] at H;apply H.t<|aA _<|(B.XG t _).t k.le;unfold v;rw[BP,af<|b3.2 t,ie,DI t];simpa[CM,ma,show Ix 0=0 by simp[Ix]] using ix Q⟩
   ·exact Y.z C k
  let s:=BI<|(C.F H).bo<|Y.i C H;rw[sZ,LZ] at s;let⟨n,Q,k⟩:=(P.a4<|(To.1 s).2 _ E).ah;grind)] with n s e;refine⟨s,?_⟩;simpa[Ph.o,d,Ph.r,show ((0,0):Idx)=0 from rfl,M,b] using e
lemma y(l):let t:=(Y.d C).t l;t.2=B.Sl l*t.1/\0<=t.1:=by
 let i:=B.p l;have t:Lf (λn:N=>B.SC n<|A.b.pt i n) U<|Y5<|B.Iq D l:=by let H:=(A.b.M A.rh.goo i).a1 UL;unfold i at H;rw[B.rR] at H;let u:=(j B i.1).add<|H.const_smul (Mh L a)⁻¹;rw[za] at u;exact u.congr'<|f1 Fr λn t=>by simpa only[Int.cast_natCast,Ds t.ne',one_smul] using A.b.ax i n n
 let H:=(C.F t).bo<|C.F<|j B i.1;let m:=Ge (TD (t.bo<|j B i.1) H)<|f2 Fr Y.p λn q P=>Y.W q P _ _;rw[eW,Sz] at H;have e:(C.m<|B.Iq D l).2=B.Sl l*(C.m<|B.Iq D l).1:=by apply tU H.aO<|H.ay.cm _;filter_upwards with n;have E:=Y.v (Y.x n) (p:=i.1) (i:=i.2) (A.b.p i n).s;rwa[show B.rA i.1 i.2=l from B.rR l] at E
 rw[Sz,eW,Sz,AO,e,Mc _ _,<-ma,<-AM] at m;exact⟨e,No m<|by linarith[A.d l]⟩
lemma VM(F:AE≃L[R] AE):∃C:R,0<C/\∀x,l1 (F x)<=C*l1 x:=by use 2*(‖F.toContinuousLinearMap‖+1),zR,λx=>?_;apply Ln<|KI _;rw[ma];apply Y6 _ zB;exact(F.toContinuousLinearMap.le_opNorm x).t<|Ml zG (Nl x) zG zR
lemma e:(Y.d C).Gm:=by
 let⟨M,m,H⟩:=VM C.m.symm;let hL:=(S.p 0).V;have b (l):2/((1+L)*(M*(1+L)))<=(Y.d C).p l:=by
  let u:=B.Iq D l;let s:=(Y.d C).p l;let h:0<=s:=(Y.y C l).2;let t:l1 (C.m u)<=(1+L)*s:=by rw[l1,show(C.m u).2=B.Sl l*s from (Y.y C l).1,show(C.m u).1=s from rfl,Am,bF h,AM,om];exact gd (Y7 (B.sB _) h) _
  let U:=((show 2<=AO (1,B.Sl l) u by simpa[AO] using A.d l).t<|LA _).t (dB ..);let i:=H<|C.m u;rw[wO] at i;rw[DI zR];rw[show l1 (1,B.Sl l)=1+|B.Sl l|by simp[l1]] at U;linarith[Y7 (B.sB l)<|EV u,Y6 (i.t<|Y6 t m.le)<|show 0<=1+L from zG]
 refine⟨rfl,λl=>Lo zR<|b l,λl=>pV rfl (Y.y C l).1,⟨_,zR,b⟩,?_,λK _ e=>Y.P C K e⟩;let⟨M,m,h⟩:=VM C.m;let e:=MH S;let hp:=S.T;use M*((Mh L a)⁻¹*(1/PH.th L c)),zG,λl H=>?_;apply Ln (LA _)<|(JQ<|C.m<|B.Iq D l).t<|(h _).t _;apply Y6 _ m.le;rw[Iq,BP,af<|b3.2 e];apply Y6 _ (b3.2 e).le;change|B.wx D l|+|B.wy D l|<=_;grind[A.rh.goo.V H]
end RC.FR.RD.DW
section
open MeasureTheory
namespace RC.FR.Sw
open Ay
abbrev Pt:=R2
def FA (n:N):=Icc (-(n:ZZ)) n
lemma GC(n):#(FA n)=2*n+1:=by rw[FA,vJ];omega
def Of{E}[Norm E](f:E->R)K:=∀x,K<=‖x‖->f x=0
variable{T:Type*}
section
variable{F:dA T}
variable{f:T->O}{a:O}
abbrev d C (h:∀e:R,0<e->∀ᶠ i in F,|f i-a|<=C*e):=w Tn C h
abbrev z C h:=(d C<|xJ h:Lf f F<|Y5 0)
def Cp (K:N):=(2*K+1:R)^2
lemma Mq(K):0<Cp K:=by unfold Cp;bound
lemma bX(K){R}(r:0<R)(q):(#(Y9 q<|K*R):O)<=Cp K*(R:O)^2:=by rw[rx,Cp,<-mw];push_cast;apply pW zG;grind[show(1:O)<=R by exact zG]
end
def W (q:Idx)(R:N)(p:Idx):Pt:=(R:O)⁻¹•Ix (p-q)
lemma iL{p q}{k:N}:‖Ix<|p-q‖<=k↔p∈Y9 q k:=by
 simp only[Mx,Ix,p8,p7,p6,max_le_iff,na,f0,Int.cast_sub];constructor
 ·intro h;suffices((q.1:R)-k<=p.1/\(p.1:R)<=q.1+k)/\(q.2:R)-k<=p.2/\(p.2:R)<=q.2+k by exact xF this
  grind
 ·intro h;let hh:((q.1:R)-k<=p.1/\(p.1:R)<=q.1+k)/\(q.2:R)-k<=p.2/\(p.2:R)<=q.2+k:=xF h;grind
abbrev G{p q}{K R:N}(hR:0<R):=show‖W q R p‖<=K↔p∈_ by rw[W,Ns,na,bF zG,<-jt,DI zR,<-CM,iL]
abbrev EM:=Pt≃L[R] Pt
def aP (A:EM)(M:R):N:=⌈‖A.symm.toContinuousLinearMap‖*M⌉₊+1
lemma A(A){M}{x}(h:‖A x‖<=M):‖x‖<(aP A M:R):=by
 let L:=A.symm.toContinuousLinearMap;let l:=by simpa[L] using L.le_opNorm<|A x
 apply(l.t<|Y6 h<|Nn _).tl;rw[aP,Ca,uq];grind[lt_add_of_le_of_pos,Li _]
section
variable{q:T->Idx}{R:T->N}{L a δ:O}{S:PH L a δ}{D:S.Z1}{B:RD S}
lemma sR{P:B.Ph D}{p q}{R:N}(r:0<R){M:O}(h:‖P.r q R p‖<=M):p∈Y9 q (aP P.A M*R):=by rw[<-G r];exact(A P.A<|by rwa[W,Mm]).le
abbrev rB{P:B.Ph D}{p q}{R K:N}r h:=(by rw[show P.r q R p=P.A (W q R p) by rw[W,Mm];rfl];exact(P.A.toContinuousLinearMap.le_opNorm _).t<|Y6 ((G r).2 h)<|Nn _:‖P.r q R p‖<=‖P.A.toContinuousLinearMap‖*K)
end
open RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}
variable(h:B.GD D)(Z:B.Rt){i:B.Inc}{k:ZZ}{j:N}(t:¬B.ba G j i.1.1)
include h Z i k j t
lemma MT(K:G.stt j<=k.natAbs):‖Ix ((Z.pt i k).1-i.1.1)-(k:R)•(Mh L a)⁻¹•B.ve D (B.carrier i)‖<=4+(Mh L a)⁻¹*(|(k:R)| *Dy j):=by
 let p:=Z.pt i k;let hh (q:B.n):=(Nl _).t<|B.eE q;let c:=(k:R)•(Mh L a)⁻¹•B.ve D (B.carrier i);rw[iX];let s:Ix p-Ix i.1-c=B.y i.1-Ix i.1-(B.y p-Ix p)+(B.y p-B.y i.1-c):=by abel
 let H:=B.AV G h Z (i:=i) t K;rw[s,Z.st];unfold c;refine(bW ..).t (aA ((jE ..).t zP) ?_);rw[<-Ss,<-Ss,Ns,Ns,na,na,af<|inv_pos.2<|MH S,Mc];exact Y6 (Y6 (by rw[p6,na,na];exact c0 H.1 H.2)<|AN _)<|ju.2 (MH S).le
end Sw
open Ay
lemma LW{u v:R2}(h:det u v=0):∃t:R,|t|<=1/\(u=t•v\/v=t•u):=by
 by_cases e:v=0;·exact⟨0,zB,.inr<|by simp[e]⟩
 let⟨t,T⟩:∃t:R,u=t•v:=by
  by_cases p:v.1=0
  ·let n:v.2≠0:=λn=>e<|pV p n;exact⟨u.2/v.2,pV (by simp[p];grind[det]) (Y8 _ n).s⟩
  ·exact⟨u.1/v.1,pV (Y8 _ p).s<|by simp;field_simp;grind[det]⟩
 rcases Lt |t| 1 with l|l;·exact⟨t,l,.inl T⟩
 exact⟨t⁻¹,by simp;bound,.inr<|by rw[T,iV<|zP]⟩
def jj (t:R)(s m b:N):ZZ:=⌊t*s⌋+(if⌊t*s⌋<0 then-2 else 1)*m+b
lemma jJ{t:R}{s m b:N}(T:|t|<=1)(H:b< m):m<=(jj t s m b).natAbs/\(jj t s m b).natAbs<=s+4*m/\|(jj t s m b:R)-t*s|<=4*m:=by
 have p:1<=(m:R):=by exact_mod_cast(by omega:1<=m)
 have q:(b:R)< m:=by exact_mod_cast H
 let K:|t*s|<=s:=by simpa[Am] using Y7 T<|cn s
 have E:-(s:ZZ)<=⌊t*s⌋/\⌊t*s⌋<=s:=⟨Int.le_floor.2<|by simpa using(f0.1 K).1,by simpa using vK (f0.1 K).2⟩;constructor;·unfold jj;split<;>omega
 constructor;·unfold jj;split<;>omega
 simp[jj];grind[Int.floor_le<|t*s,Int.lt_floor_add_one<|t*s]
namespace RD.Rt
variable{L a I:O}{S:PH L a I}{B:RD S}{D:S.Z1}{G:Sh D.T}(R:B.Rt)
def Ey (L a I:O):N:=⌈2*(4+(Mh L a)⁻¹)+4*((Mh L a)⁻¹*db L I)⌉₊
open Sw (MT iL)
lemma vb(h:B.GD D){l}(V:B.lV D l):‖(Mh L a)⁻¹•B.ve D l‖<=(Mh L a)⁻¹*db L I:=by let m:=inv_pos.2<|MH S;rw[Ns,na,af m];exact Y6 ((Nl _).t<|by unfold ve l1 db;grind[h.V V]) m.le
lemma trp(h:B.GD D){i}{k:ZZ}{n j:N}(p:0<n)(l:B.lV D<|B.carrier i)(b:¬B.ba G j i.1.1)(K:|(k:O)|<=n)(t:G.stt j<=k.natAbs):(R.pt i k).1∈Y9 i.1 (Ey L a I*n):=by
 let m:=inv_pos.2<|MH S;let d:=SP S;let r:(1:O)<=n:=by exact_mod_cast p
 apply iL.1;rw[CM];let c:=(k:O)•(Mh L a)⁻¹•B.ve D (B.carrier i);apply Ln _<|Y7 (Li _)<|cn _;rw[<-aC (Ix _) c];apply (norm_add_le ..).t;apply (aA ((MT h R b t).t<|aA LR<|Y6 ((mO (AN _)<|yD _).t K) m.le)<|show‖c‖<=n*((Mh L a)⁻¹*db L I) by rw[Ns,na];exact Ml K (vb h l) zR zR).t;nlinarith[mn (mn m.le d.le)<|cn n]
set_option maxHeartbeats 480000 in
lemma cls(h:B.GD D){p:B.n}{d m k s b:N}(g:¬B.ba G d p)(P:B.Se D p){i j:F3}{t:O}(T:|t|<=1)(w:B.ve D (B.rA p i)=t•B.ve D (B.rA p j))(e:Dy d*((k:O)+5)<=1)(W:G.stt d<=m)(Z:m<=s)(A:s<=m+k*m)(H:b< m):(R.pt (p,i) s).1∈Y9 p (Ey L a I*((k+5)*m))/\(R.pt (p,j)<|jj t s m b).1-(R.pt (p,i) s).1∈Y9 0 (Ey L a I*m):=by
 let z:=jj t s m b;let⟨c,q,u⟩:=jJ (s:=s) T H;let U:=(Mh L a)⁻¹;let M:=4+U;let v:=U•B.ve D (B.rA p j);let Q:=U*db L I;let J:=b3.2<|MH S;let d0:0<Q:=Mp J<|SP S;let V:‖v‖<=Q:=vb h<|h.s P j;let K:=((k+5)*m:N);let F (i:F3)(l:ZZ)(a:m<=l.natAbs)(b:l.natAbs<=K):‖Ix ((R.pt (p,i) l).1-p.1)-(l:O)•U•B.ve D (B.rA p i)‖<=M*m:=by
  apply(Sw.MT h R (i:=(p,i)) g<|W.t a).t;have E:|(l:O)|<=((k:O)+5)*m:=by simpa[K] using (CL (α:=O)).2 b
  let L:=Y7 E (DY d).le;have p:(1:O)<=m:=by exact_mod_cast(show 1<=m by omega)
  change 4+U*_<=_;unfold M;linarith[Y6 (show|(l:O)| *Dy d<=m from by linarith[L,Y7 e<|cn m]) J.le]
 let C:s+4*m<=K:=by unfold K;rw[AM];omega
 let f:s<=K:=by omega
 let X:=F i s (by simpa) (by simpa);let Y:=F j z c<|q.t C;rw[vO,w,smul_comm U,uu] at X;let G:2*M+4*Q<=(Ey L a I:O):=Li _;refine⟨trp R h (i:=(p,i)) (k:=s) (zX:0<K) (h.s P i) g (by simpa[K] using (CL (α:=O)).2 f)<|by simpa using W.t Z,?_⟩;apply Sw.iL.1;rw[Sz,CM,iX,<-Sb _ _<|Ix p];let x:=Ix<|(R.pt (p,i) s).1-p.1;let y:=Ix<|(R.pt (p,j) z).1-p.1;rw[<-iX,<-iX,show y-x=y-(z:O)•v-(x-((s:O)*t)•v)+((z:O)-t*s)•v by rw[mc t];module];apply(bW ..).t;apply(aA ((jE ..).t<|aA Y X)<|show‖((z:O)-t*s)•v‖<=4*m*Q by rw[Ns,na];exact Ml u V (Nn _) zR).t;linarith only[Y7 G<|cn m]
lemma Nu(h:B.GD D){T:FS B.n}{d m k n:N}(e:Dy d*((k:O)+5)<=1)(W:G.stt d<=m)(Nw:Ey L a I*((k+5)*m)<=n) (J:∀p∈T,p.1∈Y9 0 n/\B.Se D p/\¬B.ba G d p) (H:∀p,B.Se D p->∃i j,i≠j/\Gd D p i j):#T*(k*m*m)<=18*((2*(2*n)+1)^2*(2*(Ey L a I*m)+1)^2):=by
 choose! i j t U V C using show∀p,B.Se D p->∃i j:F3,∃t:O,i≠j/\|t|<=1/\B.ve D (B.rA p i)=t•B.ve D (B.rA p j) from by
  intro p P;let⟨i,j,h,w⟩:=H p P;let⟨t,a,b⟩:=LW w;rcases b with b|b;·exact⟨i,j,t,h,a,b⟩
  ·exact⟨j,i,t,h.s,a,b⟩
 let⟨R⟩:=h.r;let E:=(lz:FS<|F3×F3)×ˢ Y9 0 (2*n)×ˢ Y9 0 (Ey L a I*m);let f(p:B.n)(x y:B.n):=((i p,j p),x.1,y.1-x.1);let A p z:=∃x y:B.n,f p x y=z/\B.rA x (i p)=B.rA p (i p)/\B.rA y (j p)=B.rA p (j p);suffices#T*(k*m*m)<=#E*2 by simp[E,Pr,rx,cf,dD] at this;grind
 apply k5 A
 ·intro p P;let⟨K,a,g⟩:=J p P;rw[<-show#(k8 (k*m)×ˢ k8 m)=k*m*m by simp];apply cO<|λs=>f p (R.pt (p,i p) (m+s.1:N))<|R.pt (p,j p)<|jj (t p) (m+s.1) m s.2
  ·intro s q;let⟨S,u⟩:=mP.1 q;rw[lN] at S u;let⟨X,Y⟩:=R.cls h g a (V p a) (C p a) e W (zX:m<=m+s.1) zX u;exact (nQ A).2 ⟨mP.2 ⟨nE _,mP.2 ⟨bx (by omega)<|mA X K,Y⟩⟩,_,_,rfl,R.p ..,R.p ..⟩
  rintro⟨b,c⟩ _⟨r,d⟩ _ w;simp[f] at w;obtain⟨u,v⟩:=w;obtain rfl:=AF<|vQ.1<|R.J (p,i p)<|qy u;exact pV rfl<|vQ.1<|AF<|R.J (p,j p)<|qy<|by rw[u] at v;exact jG.1 v
 intro z _;rcases (T.bipartiteBelow A z).al with l|⟨p,M⟩;·simp[l]
 obtain⟨a,x,y,rfl,u,v⟩:=(nO A).1 M;apply B.iC<|(B.RJ p).ne<|U p (J p a).2.1;intro b w;obtain⟨_,q,r,e,g,d⟩:=(nO A).1 w;simp[f] at e;have c:x=q:=qy e.2.1.s;have t:y=r:=qy (by rw[c] at e;exact jG.1 e.2.2.s);rw[<-c,e.1.1] at g;rw[<-t,e.1.2] at d;exact⟨⟨i p,g.s.t u⟩,⟨j p,d.s.t v⟩⟩
lemma T{G:Sh D.T}(h:B.Rh G):∃p:B.n,B.Se D p/\∀i j:F3,i≠j->¬Gd D p i j:=by
 let⟨c,C,P⟩:∃c:R,0<c/\∀ᶠ j in aT,∀ᶠ n:N in aT,∃T:FS B.n,c*(n:R)^2<=#T/\∀p∈T,p.1∈Y9 (0,0) n/\B.Se D p/\¬B.ba G j p:=(by
  let⟨c,U,m⟩:=h.dny;let e:0<c/4:=zG;refine⟨c/4,e,?_⟩;apply f2 h.sparse<|(To.1 dZ).2 _ e;intro j J Q;let⟨d,W,s⟩:=J;let A:=ob S.pl B.root D.K;let E:=B.ba G j;apply f2 (Rm.V m.1 e)<|Rm.V s.1 e;intro n q H;let V:=Vo A n\Vo E n;let v (p)(f:p∈V):S.V<|S.A B.root p:=(mf.1 (n1.1 f).1).2.m λ_ r=>r.1;refine⟨V.subtype _,?_,?_⟩
  ·rw[card_subtype,nc v];let l:=(CL (α:=R)).2<|show#(Vo A n)<=#V+#(Vo E n) from card_le_card_sdiff_add_card;rw[Ca] at l;linarith only[mn U.le<|Sn (n:R),l,q.1,H.2,Y7 ((LA _).t<|W.t Q.le)<|Sn (n:R)]
  ·intro p f;let⟨u,t⟩:=n1.1<|nR.1 f;let⟨x,a⟩:=mf.1 u;exact⟨x,(B.OA D.Se p).1 a,λw=>t<|mf.2 ⟨x,w⟩⟩);let b:=Ey L a I;by_contra! h';let⟨k,K⟩:=eg<|450*(2*b+1)^2/c;let x:0<1/((k:R)+5):=zG;let⟨d,q,H⟩:=(P.a4<|(To.1 dZ).2 _ x).ah;let m:=G.stt d+1;let⟨n,⟨T,M,t⟩,J,v⟩:=(q.a4<|(ET<|b*((k+5)*m)).a4<|ET 1).ah;let a:=Nu h.goo ((LI (zG:0<(k:R)+5)).1 H.le) (Nat.le_succ _) J t h';let z:1<=(m:R):=by exact_mod_cast(uP _)
 let V:1<=(n:R):=by exact_mod_cast v
 let y:(#T:R)*(k*m*m)<=18*((2*(2*n)+1)^2*(2*(b*m)+1)^2):=by exact_mod_cast a
 apply (dq ((Di C).1 K) (zR:0<(n:R)^2*(m:R)^2)).neG;linarith[Y7 M (zR:0<=(k:R)*m*m),Ml (pW (zG:0<=2*(2*(n:R))+1) (zD:2*(2*(n:R))+1<=5*n) 2) (pW zR (zD:2*((b:R)*m)+1<=(2*b+1)*m) 2) (Sn _)<|Sn _]
end RD.Rt
namespace Ay
variable{Ω:N->Type*}[∀n,FT<|Ω n]
def Rgx (P:RO Ω->Prop):Prop:=∀e:R,0<e->∃A B:AZ Ω,(Uq λn=>Fq (A n)<=e)/\∀r:RO Ω,(Uq λn=>¬A n (r n))->(P r↔Uq λn=>B n<|r n)
lemma OX(A:AZ Ω):Rgx<|λr=>Uq λn=>A n<|r n:=λε e=>⟨λ_ _=>False,A,.fa λ_=>by simp[Fq,AI,e.le],λ_ _=>Iff.rfl⟩
lemma Rgx.g{P:RO Ω->Prop}(h:Rgx P):Rgx<|λr=>¬P r:=λe E=>let⟨A,B,a,b⟩:=h e E;⟨A,oM B,a,λr H=>(not_congr<|b r H).trans qg.symm⟩
variable[∀n,dk<|Ω n]
lemma Rgx.c{P:N->RO Ω->Prop}(h:∀j,Rgx<|P j){e:R}(E:0<e):∃A B:AZ Ω,∃m:N,(Uq λn=>Fq (A n)<=e)/\∀r:RO Ω,(Uq λn=>¬A n (r n))->((∃k,P k r)↔Uq λn=>B n<|r n)/\((∃k,P k r)->∃k≤ m,P k r):=by
 choose A B a b using λj=>h j _<|Mp (Hp<|Hp E)<|DY j;let⟨V,v,u⟩:=Un A _ a (e:=e/2) (λX=>by rw[<-MS];exact(Y6 (UM X) (Hp<|Hp E).le).t zD);let F(j n)(x:Ω n):=∃k:N,k<=j/\B k n x;let g(j n):=Fq<|F j n;let⟨m,M⟩:=FC g (Hp E) (λ_ _=>fQ _)<|λ_ _=>mS ly λ_ _=>gL _;let D(j n)(x:Ω n):=F (m+j) n x/\¬F m n x;have W (j):Uq λn=>Fq (D j n)<=e/2:=by apply f1<|M<|m+j;intro n H;apply Ln _ H.le;unfold g Fq;rw[<-Ed];apply eL;intro x _;let t:F m n x->F (m+j) n x:=λ⟨k,y,w⟩=>⟨k,zX,w⟩;exact(show∀P Q:Prop,(Q->P)->AI (P/\¬Q)<=AI P-AI Q by grind[AI]) _ _ t
 let⟨q,Q,Y⟩:=sw _ W;refine⟨λn x=>V n x\/D (q n) n x,F m,m,f2 v Y λn h p=>(fq ..).t<|(aA h<|p _ LR).t zD,?_⟩;intro r H;let X(j):=b j r<|u r (H.m zP) j;let C:(∃k,P k r)->Uq λn=>F m n<|r n:=by rintro⟨k,p⟩;exact f3 ((X k).1 p) (Q.ev<|ET k) H λn p h d=>by_contra λx=>d (.inr ⟨⟨k,zX,p⟩,x⟩)
 let T (f:Uq λn=>F m n<|r n):∃k≤ m,P k r:=by by_contra! h;let⟨n,K,a⟩:=(f.a4<|(eF<|fi m).2 λk t=>qg.2<|mt (X k).2<|h k t).ah;exact let⟨k,u,v⟩:=K;a k u v
 exact⟨⟨C,λp=>let⟨k,_,v⟩:=T p;⟨_,v⟩⟩,λp=>T<|C p⟩
lemma Rgx.s{P:N->RO Ω->Prop}(h:∀j,Rgx<|P j):Rgx<|λr=>∃j,P j r:=λ_ e=>let⟨A,B,_,a,b⟩:=Rgx.c h e;⟨A,B,a,λr H=>(b r H).1⟩
lemma Rgx.all{α}[dW α][dk α]{P:α->RO Ω->Prop}(h:∀j,Rgx<|P j):Rgx<|λr=>∀j,P j r:=by let⟨f,F⟩:=i3 α;simpa[F.forall] using (Rgx.s<|λj=>(h<|f j).g).g
lemma TY.t{P:N->RO Ω->Prop}(h:TY<|λr=>∃i,P i r)(p:∀i,Rgx<|P i){e}(E:0<e):∃A:AZ Ω,∃m:N,(Uq λn=>Fq (A n)<=e)/\∀r:RO Ω,(Uq λn=>¬A n (r n))->∃k≤ m,P k r:=let⟨V,v,u⟩:=h _<|Hp E;let⟨A,B,m,a,b⟩:=Rgx.c p<|Hp E;⟨λn x=>V n x\/A n x,m,f2 v a λn h p=>(fq ..).t<|(aA h p).t zD,λr H=>(b r<|H.m zP).2<|u r<|H.m zP⟩
end Ay
open Ay
namespace PH
variable{L a δ:O}(S:PH L a δ)
def mpr (n:N)(r:S.CS n):R2:=(S.p n).loc<|S.r n r
def o (n:N)(r:S.CS n)(z:Idx):R:=gp (S.mpr n r)<|S.mpr n<|S.pl.tr z n r
variable{S}
def Z1.p (D:S.Z1)(k:N)(p z:Idx)(m n:N)(r:S.CS n):Prop:=D.K n r->S.J n (S.pl.tr p n r)->S.J n (S.pl.tr z n r)->p∉Y9 0 k->S.o n r z<=m*S.o n r p
def Z1.Cp (D:S.Z1)(k:N)(r:RO S.CS):Prop:=∀p z:Idx,∃m:N,Uq λn=>D.p k p z m n<|r n
lemma Z1.y(D:S.Z1)(k):Rgx<|D.Cp k:=Rgx.all λp=>Rgx.all λz=>Rgx.s λm=>OX<|D.p k p z m
end PH
namespace RD
variable{L a δ:O}{S:PH L a δ}{D:S.Z1}{G:Sh D.T}{B:RD S}{P:B.Ph D}
def Corr (P:B.Ph D):=∃s,(∀n,0<s n)/\∀p,Lf (B.w s p) U<|Y5<|P.X p
lemma JJ{p q:B.n}(n:N):S.pl.tr (q.1-p.1) n (S.A B.root p n)=S.A B.root q n:=(by rw[<-S.pl.l,aC];rfl:(S.pl.tr _ n*S.pl.tr p n) (B.root n)=_)
lemma Hq{p q:B.n}{s}(T:∀n,0<s n)(c:∀p,Lf (B.w s p) U<|Y5<|P.X p):Lf (λn=>(s n)⁻¹*S.o n (S.A B.root p n) (q.1-p.1)) U<|Y5<|l1<|P.X q-P.X p:=(BI<|(c q).bo<|c p).aK (.fa λn=>by dsimp only[PH.o];rw[JJ,B.Rs,B.Rs,<-Ss,Sb,BP,af<|b3.2<|T n];rfl)
lemma Corr.g(h:Corr P)(u:P.Gm):∃k,D.Cp k B.root:=by
 let⟨s,t,a⟩:=h;let⟨k,K,v⟩:=(((Eg 0).fm UL).a4<|u.M 1 1 zL).ah;refine⟨Sw.aP P.A 1*k,λp z=>?_⟩;let E:=λn=>S.J n (S.A B.root p n)/\S.J n (S.A B.root z n)/\p∉Y9 0 (Sw.aP P.A 1*k);by_cases d:Uq E
 ·let i:B.n:=⟨p,d.m λ_ h=>h.1⟩;let j:B.n:=⟨z,d.m λ_ h=>h.2.1⟩;let h:P.X i≠P.X B.center:=by
   intro e;have b:P.X B.center=0:=tU (a _) Tn (.fa λn=>by rw[B.Rs,sZ,eN]);have H:P.o (0,0) k i=0:=by rw[Ph.o,e,b,u.G,show ((0,0):R2)=0 from rfl,sZ,eN]
   let⟨_,_,_,y⟩:=d.ah;apply y;apply Sw.sR (P:=P) (p:=i) (q:=(0,0)) K;simpa[H] using (Nl _).t<|v.sit i (.inr<|by simp[H,LZ])
  let N:=Uz<|nZ.2 h;let⟨m,M⟩:=eg<|l1 (P.X j-P.X B.center)/l1 (P.X i-P.X B.center);let l:=(Hq t a (p:=B.center) (q:=j)).eventually_lt ((Hq t a (p:=B.center) (q:=i)).cm (m:R))<|(Di N).1 M;simp only[show B.center.1=0 from rfl,Sz] at l;exact⟨m,f1 l λn v _ _ _ _=>LO (by rw[Mc];exact v.le)<|b3.2<|t n⟩
 exact⟨0,f1 (qg.2 d) λn e _ u v w=>x9<|e ⟨u,v,w⟩⟩
end RD
namespace RD
variable{L a δ:O}{S:PH L a δ}{D:S.Z1}{B:RD S}{P:B.Ph D}
def Ph.J (P:B.Ph D):=∀K:N,∀e:R,0<e->∃M:N,Uq λn=>∃E:FS B.n,(#E:R)<=e*(n:R)^2/\∀p:B.n,B.Se D p->p.1∈Y9 0 (K*n)->p∉E->∀V:FS B.n,(∀q∈V,P.X q=P.X p)->#V<=M
lemma Corr.rv(h:Corr P)(Z:∃u v,P.X u≠P.X v){p:B.n}{k}(H:D.Cp k<|S.A B.root p)(M:B.Se D p){q:B.n}(Q:P.X q=P.X p):q.1∈Y9 p k:=by
 by_contra v;let⟨s,t,a⟩:=h;let⟨z,b⟩:∃z,P.X z≠P.X p:=by grind
 let⟨m,u⟩:=H (q.1-p.1)<|z.1-p.1;apply(Uz<|nZ.2 b).neG;let E:=lO (Hq t a (p:=p) (q:=z)) ((Hq t a (p:=p) (q:=q)).cm (m:R)) (by
  apply f4 u ((B.OA D.Se p).2 M) q.2 z.2;intro n R h w e;let L:=R h (by rwa[JJ]) (by rwa[JJ]) (by rw[Mx] at v⊢;simp;omega);dsimp;rw[Mc];exact Y6 L (b3.2<|t n).le);rwa[Q,sZ,LZ,tB] at E
def Mi (D:S.Z1)(r:RO S.CS):=∃A:N->AZ S.CS,∃k:N->N,(∀j x,(Uq λn=>¬A j n (x n))->∃b≤k j,D.Cp b x)/\∀ᶠ j in aT,∃c:R,|c|<=Dy j/\HG (λp=>AI<|ob S.pl r (A j) p) c
lemma Corr.e(h:Corr P)(Z:∃u v,P.X u≠P.X v)(g:Mi D B.root):P.J:=λK e E=>by let⟨A,k,M,U⟩:=g;let l:=dZ.cm<|8*(K+1:R)^2;rw[tB] at l;let⟨j,⟨c,m,p⟩,v⟩:=(U.a4<|(To.1 l).2 _ E).ah;refine⟨(2*k j+1)^2,?_⟩;apply f1<|(Sw.EU (λ_=>gN _) p.1 m (DY j) K).fm UL;intro n z;rewrite[gu] at z;refine⟨((Y9 0<|K*n).filter<|ob S.pl B.root<|A j).subtype _,(CL.2<|cO qA (λp h=>nR.1 h) qB.injOn).t<|z.t<|Y7 v.le<|Sn _,?_⟩;intro x t p w T u;let⟨r,R,s⟩:=M j (S.A B.root x)<|qg.2<|show¬ob S.pl B.root (A j) x from λq=>w<|nR.2<|mf.2 ⟨p,q⟩;rw[<-rx x.1];exact cO qA (λi a=>bx R<|h.rv Z s t<|u i a) qB.injOn
lemma OV(h:TY<|λr=>∃k,D.Cp k r):TY<|Mi D:=by choose A k a b using λj=>h.t D.y<|So<|DY j;exact(UZ S.pl A zo<|λj=>by simpa using a j).mono λr u=>⟨A,k,b,u⟩
end RD
section
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}
variable{B:RD S} in
lemma Rh.p{D:S.Z1}{G:Sh D.T}(h:B.Rh G):∃P:B.Ph D,P.Gm/\Corr P/\∃u v,P.X u≠P.X v:=by let⟨A⟩:Nonempty<|Ah B G:=(by let⟨p,P,t⟩:=Rt.T h;let⟨R⟩:=h.goo.r;let H (j):=((ET j).a4<|h.s P<|DY j).ah;choose Lvl hl hu using H;choose E c hc hc' he using hu;exact⟨⟨h,R,p,t,Lvl,hl,E,λj=>⟨_,hc j,hc' j⟩,he⟩⟩);let⟨q,Q,h⟩:=B.jB A;let s:=B.wc q;let X:=λp=>lim<|B.w s p;let e (p:B.n):Lf (B.w s p) U<|Y5<|X p:=let⟨C,_,c⟩:=h p;vL (K:=C)<|f2 c (B.Rq Q) (λn H m=>by rw[B.rN _<|B.RS q n,DI<|B.RS q n,m];exact H);let y:X B.center=0:=tU (e _) Tn (.fa λn=>by rw[B.Rs,sZ,eN]);let Y:B.DW:=⟨X,B.TS id vZ s (B.RS q) (B.rZ Q) X e,y,⟨q,B.YI Q⟩,λp u=>B.rM (.fa<|B.RS q) (e p)<|e u⟩;let⟨C⟩:=Y.u A;exact⟨Y.d C,Y.e C,⟨s,B.RS q,e⟩,q,B.center,show X q≠X B.center by rw[y];exact B.YI Q⟩
variable(B:RD S)(D:S.Z1){d:N}(v:B.W d)
def kV (f:(F3->c6 d->R)->R):Idx->R:=B.cls<|λp=>if B.Se D p then f<|v∘B.rA p else 0
def RR:Prop:=∀p,B.Se D p->∀j,DT (B.Sl∘B.rA p) (λr=>v (B.rA p r) j)=0
def pN:Prop:=∀q:c6 d->R,(∀l,B.lV D l->∑j,v l j*q j=0)->q=0
def GN (z:B.n->F3->R)q t ε:=(∀p:B.n,p.1∈Y9 q t->B.Se D p->|DT (B.Sl∘B.rA p)<|z p|<=ε)/\∀p u:B.n,p.1∈Y9 q t->u.1∈Y9 q t->∀r:F3,B.rA p r=B.rA u r->B.lV D (B.rA p r)->|z p r-z u r|<=ε
def FN C (z:B.n->F3->R)q t ε:=∃Q:c6 d->R,(∀j,|Q j|<=C)/\∀p:B.n,p.1∈Y9 q t->∀r:F3,B.lV D (B.rA p r)->|z p r-∑j,v (B.rA p r) j*Q j|<=ε
def Ny J (P:N->Idx->Prop):=∀h:R,0<h->Uq λn=>(#((Y9 0<|J*n).filter λq=>¬P n q):R)<h*(n:R)^2
def eU:Prop:=∀K:R,0<K->∃C:R,0<C/\∀(J:N)(z:N->B.n->F3->R),(Uq λn=>∀p r,|z n p r|<=K)->(∀t:N,∀e:R,0<e->Ny (J+1) (λn q=>B.GN D (z n) q t e))->∀t:N,∀e:R,0<e->Ny J (λn q=>B.FN D v C (z n) q t e)
end RD
namespace Ay
variable{Ω:N->Type*}[∀n,FT<|Ω n][∀n,dk<|Ω n](T:Pl Ω){P:RO Ω->Prop}
structure Shl(T:Pl Ω)(P:RO Ω->Prop)(r:RO Ω):Prop where K:∃A:N->AZ Ω,(∀j s,¬ob T s (A j) (0,0)->P s)/\∀ᶠ j in aT,∃c:R,|c|<=Dy j/\HG (λp=>AI<|ob T r (A j) p) c
omit[∀n,FT<|Ω n][∀n,dk<|Ω n] in
lemma Ce(s)(A):ob T s A (0,0)↔Uq λn=>A n<|s n:=by rfl
def Wv (T:Pl Ω)(P:RO Ω->Prop):N->RO Ω->Prop
 | 0=>P
 |n+1=>Shl T<|Wv T P n
def PV T P (r:RO Ω):=∀n:N,Wv T P n r
lemma TY.p(h:TY P):TY<|PV T P:=TY.nat λn=>by
 induction n with
 |zero=>exact h
 |succ n ih=>exact(by choose A u hs using λj=>ih _<|So<|DY j;exact (UZ T A zo λj=>by simpa using u j).mono<|λr H=>⟨A,λj s p=>by rw[Ce] at p;aesop,H⟩)
omit[∀n,FT<|Ω n][∀n,dk<|Ω n] in
lemma PV.b{T}{r}(h:PV T P r):P r:=h 0
def UK T r (A:N->N->AZ Ω):=∀k,∀ᶠ j in aT,∃c:R,|c|<=Dy j/\HG (λp=>AI<|ob T r (A k j) p) c
omit[∀n,FT<|Ω n][∀n,dk<|Ω n] in
abbrev PV.l{T}{r}(h:PV T P r):=show∃A:_,UK T r A/\∀s,(∀k,∃j,¬ob T s (A k j) (0,0))->PV T P s by choose A ha hs using λk=>(h<|k+1).K;use A,hs,?_;intro s u k;let⟨j,hj⟩:=u k;grind
end Ay
namespace RD
open PH.Z1
variable{L a δ:O}{S:PH L a δ}{D:S.Z1}(G:Sh D.T)
def Og r:=∀h:S.V r,let B:RD S:=⟨r,h⟩
  B.Se D B.center->B.Rh G
lemma Jt:TY<|Og G:=by apply((S.tE D.yG).and<|(VH S.pl D.K).and<|(TY.all<|λq:QA=>TY.nat<|λk=>TY.nat<|λj=>VH S.pl _).and<|(S.TE<|yT G).and<|UZ S.pl (l G) (zA:(0:R)<=3)<|PH.Z1.Bb G).mono;rintro r⟨u,m,M,b,C⟩ h B c;exact⟨⟨λi=>u _ i.1.2 i.2,c⟩,m,M,λp=>f1 (b p) λj J=>qg.1 J,C⟩
def Om r:=∀h:S.V r,let B:RD S:=⟨r,h⟩
  B.Se D B.center->B.Rh G/\∃P:B.Ph D,P.Gm/\P.J
lemma fM:TY<|Om G:=by
 let P:=Jt G;let H:TY<|λr=>∃k,D.Cp k r:=by
  apply P.mono;intro r f;by_cases q:Uq λn=>D.K n<|r n
  ·let a:S.V r:=q.m λ_ h=>h.1;let⟨P,u,c,_⟩:=(f a<|q.m λ_ h=>h.2).p;exact c.g u
  exact⟨0,λx z=>⟨0,f1 (qg.2 q) λn e t=>x9<|e t⟩⟩
 apply (P.and<|OV H).mono;rintro r⟨f,s⟩ a B z;let g:=f a z;let⟨P,u,c,N⟩:=g.p;exact⟨g,P,u,c.e N s⟩
structure Z4(B:RD S):Prop where
 Se:B.Se D B.center
 P:PV S.pl (Om G) B.root
lemma Zi:∃B:RD S,Z4 G B:=by let⟨r,H,a,c⟩:=D.root<|TY.p S.pl<|fM G;exact⟨⟨r,a⟩,c,H⟩
namespace Z4
variable{G}{B:RD S}(h:Z4 G B)
include h in
lemma rh:B.Rh G:=(h.P.b B.Oc h.Se).1
include h in
lemma H:∃P:B.Ph D,P.Gm/\P.J:=(h.P.b B.Oc h.Se).2
end RD.Z4
def rH (p:Idx):N:=p.1.natAbs+p.2.natAbs
lemma VA(p q):p+q∈Y9 p (rH q):=by grind[p5,Prod.snd_add,Ca,Mx,rH]
lemma QY(p){q}{k}(h:q∈Y9 (0,0) k):p+q∈Y9 p k:=by rw[Mx] at h⊢;simp;omega
namespace Wi
variable(J:N)
def l n:=(J+1)*n
abbrev CS n:=Jy<|l J n
def pl:Pl<|CS J:=QG _
def d n:=ti<|l J n
def D (n:N)(x:CS J n):Idx:=sC<|λq=>q∈Y9 (0,0) (l J n)/\d J n q=x
lemma m(n):Y9 (0,0) (J*n)⊆Y9 (0,0) (l J n):=bx<|nM _ zP
abbrev b{n}{p}(h:p∈Y9 _ _):=show D J n _=p from let H:=sy (p:=λq=>q∈Y9 _ _/\d J n q=d J n p) zP;TJ _ H.1 h H.2
def CN (r:RO _)(n:N):=D J n<|r n
def z r:=Uq λn=>CN J r n∈Y9 (0,0) (J*n)/\d J n (CN J r n)=r n
lemma shf{r}(h:z J r)(x:Idx):Uq λn=>D J n ((pl J).tr x n<|r n)=CN J r n+x:=f2 h ((ET<|rH x).fm UL)<|λn H hk=>by rw[show(pl J).tr x n (r n)=d J n (CN J r n+x) by rw[pl,OB,<-H.2,d,Nx]];apply b;apply bx _<|mA (VA _ x) H.1;unfold l;grind
def k (E:N->FS Idx):AZ<|CS J:=λn x=>x∈(E n).image (d J n)
lemma c(E)(n):Fq (k J E n)=(#((E n).image<|d J n):R)/(2*(l J n:R)+1)^2:=by rw[Fq,qm,gu,show lz.filter _=(E n).image (d J n) by ext x;simp[k],YC];simp
structure Pu(E:N->FS Idx):Prop where
 i:Uq λn=>E n⊆Y9 (0,0) (J*n)
 s:∃η:R,0<η/\∀ᶠ n:N in U,η*(n:R)^2<=#(E n)
variable{J}{E:N->FS Idx} in
lemma Pu.Slc(h:Pu J E){P}(v:TY P):∃r:RO<|CS J,P r/\z J r/\Uq λn=>CN J r n∈E n:=by
 let⟨q,H,f⟩:∃q:R,0<q/\Uq λn=>q<=Fq (k J E n):=by let⟨q,H,u⟩:=h.s;use q/(2*(J+1)+1)^2,zR;apply f3 u h.i<|(ET 1).fm UL;intro n Q V t;let i:qE (d J n) ↑(E n):=(TJ _).mono<|V.t<|m J n;rw[c,lG i,DD zR zR];apply Ln _<|Y7 Q<|Sn _;rw[ma,<-mw];apply Y6 _ H.le;apply pW zR;let e:(1:R)<=n:=xF t;unfold l;grind
 let⟨r,w,e⟩:=v.exists _ H f;let u:Uq λn=>CN J r n∈E n/\d J n (CN J r n)=r n:=f2 e h.i λn Q V=>let⟨p,v,W⟩:=mi.1 Q;by unfold CN;rw[<-W,b _<|m _ _<|V v];grind
 use r,w,(u.a4 h.i).m zP,u.m zP
lemma xl{P:N->Idx->Prop}(e)(E:0<e)(h:Uq λn=>(#((Y9 0<|J*n).filter<|P n):R)<=e*(n:R)^2):∃B:AZ<|CS J,(Uq λn=>Fq (B n)<=e)/\∀r:RO<|CS J,z J r->(Uq λn=>¬B n (r n))->Uq λn=>¬P n (CN J r n):=by
 refine⟨k J _,by
  apply f1 h;intro n H;rw[c,DI zG];apply Ln (CL.2 m4)<|H.t _;apply Y6 _ zG;apply pW zB;let he:(n:R)<=l J n:=by exact_mod_cast np n<|uP J
  linarith,?_⟩;exact λr i p=>f2 p i λn H t=>λq=>H<|mi.2 ⟨_,zQ,t.2⟩
abbrev sparse{Ω}{T}{r:RO Ω}{A}(h:UK T r A):=by
 suffices TY<|λs:RO<|CS J=>∀k,z J s->∃j,Uq λn=>¬ob T r (A k j) (CN J s n) by exact this.mono λ_ S i k=>S k i
 apply TY.nat;intro k E e;let H:=dZ.cm<|8*((J:R)+1)^2;rw[tB] at H;let⟨j,⟨c,C,m⟩,q⟩:=((h k).a4<|(To.1 H).2 _ e).ah;let⟨B,b,u⟩:=xl J (P:=λ_=>ob T r<|A k j) E e (by apply f1<|(Sw.EU (λ_=>gN _) m.1 C (DY j) J).fm UL;intro n p;rw[gu] at p;exact p.t<|Y7 q.le<|Sn _);use B,b,zQ
abbrev w{f:Idx->R}{c}(h:HG f c)(C:0<c){e}(hε:0<e):∃k:N,Uq λn=>(#((Y9 0<|J*n).filter<|iS f k):R)<=e*(n:R)^2:=let⟨k,K⟩:=FR.Fw J h C hε;⟨k,K.fm UL⟩
lemma seen{f:Idx->R}{c}(h:HG f c)(C:0<c):TY<|λs:RO<|CS J=>z J s->∃x:Idx,Uq λn=>0<f (CN J s n+x):=by
 intro Q e;let⟨k,K⟩:=w J h C e;let⟨B,b,u⟩:=xl J Q e K;use B,b;intro s S i;let E:=λn x=>x∈Y9 0 k/\0<f (CN J s n+x);let p:=λn=>sC<|E n;let q:Uq λn=>E n<|p n:=f1 (u s i S) λn H=>by unfold iS at H;grind[Classical.epsilon_spec]
 let⟨x,X⟩:=sT p<|q.m λ_ H=>H.1;use x,(q.a4 X).m zQ
end Wi
namespace Ay
variable{Ω:N->Type*}[∀n,dk<|Ω n]
lemma eh(P:N->Prop):Uq λn=>P n↔Uq λm=>P m:=by
 by_cases h:Uq λn=>P n;·aesop
 ·grind[Ultrafilter.eventually_not]
lemma tT{t:Type*}[dW t][dk t](T)(r)(A:t->AZ Ω)(q:N->Idx):∃s:RO Ω,∀i x,ob T s (A i) x↔Uq λn=>ob T r (A i)<|q n+x:=by
 let⟨f,F⟩:=exists_surjective_nat<|t×Idx;let P(j n)(s:Ω n):=A (f j).1 n (T.tr (f j).2 n s)↔Uq λn=>ob T r (A (f j).1)<|q n+(f j).2;let H(k:N):Uq λn=>∃s,∀j≤k,P j n s:=by let⟨m,M⟩:=((eF<|fi k).2 λj _=>eh<|λm=>ob T r (A (f j).1)<|q m+(f j).2).exists;apply f1<|(eF<|fi k).2 λj _=>eh<|λn=>A (f j).1 n<|mov (T.tr<|q m+(f j).2) r n;exact λn h=>⟨T.tr (q m) n<|r n,λj J=>by apply Iff.trans _<|M _ J;rw[<-Equiv.Perm.mul_apply,<-T.l,aD];exact h j J⟩
 let⟨k,K,v⟩:=sw _ H;refine⟨λn=>Classical.epsilon<|λs=>∀j≤k n,P j n s,?_⟩;intro i x;let⟨j,J⟩:=F (i,x);have w:Uq λn=>P j n<|Classical.epsilon<|λs=>∀a≤k n,P a n s:=f2 v (Tendsto.eventually K<|ET j) λn h l=>Classical.epsilon_spec (h _ LR) j l;unfold P at w;rw[J] at w;exact (eventually_congr w).trans eventually_const
end Ay
namespace PH.Z1
variable{L a T:O}{S:PH L a T}(D:S.Z1)
def g (i:F3):AZ S.CS:=λn x=>D.ke.m n (S.r n x,i)
def h (S:PH L a T)(d:Idx)(i:F3):AZ S.CS:=λn x=>lb (S.r n x,i)=lb (S.r n<|S.pl.tr d n x,i)
abbrev G:=gM⊕F3⊕Idx×F3⊕QA×N⊕N×N
def q (A:N->N->AZ S.CS):G->AZ S.CS
 | .inl uc=>S.J
 |.inl t8=>D.K
 |.inr (.inl r)=>D.g r
 |.inr (.inr (.inl (d,r)))=>h S d r
 |.inr (.inr (.inr (.inl (r,c))))=>D.f r c
 |.inr (.inr (.inr (.inr (k,j))))=>A k j
end PH.Z1
namespace RD
variable{L a δ:O}{S:PH L a δ}{B T:RD S}{D:S.Z1}{G:Sh D.T}{q:N->Idx}
open PH.Z1
def lk (B T:RD S)(q:N->Idx)M:=∀x:Idx,ob S.pl T.root M x↔Uq λn=>ob S.pl B.root M<|q n+x
structure Z6(B T:RD S)(G:Sh D.T)(q:N->Idx):Prop where
 e:Z4 G B
 V:Z4 G T
 P:lk B T q S.J
 Md:lk B T q D.K
 lV:∀i,lk B T q<|D.g i
 r:∀d i,lk B T q<|h S d i
 b:∀i c,lk B T q<|D.f i c
abbrev Z4.t (h:Z4 G B)J:=show TY<|λr:RO<|Wi.CS J=>Wi.z J r->(Uq λn=>ob S.pl B.root D.K<|_)->∃b:RD S,Z6 B b G<|Wi.CN J r by let⟨A,a,P⟩:=h.P.l;apply(Wi.sparse J a).mono;intro r q Q m;let⟨s,H⟩:=tT S.pl B.root (D.q A)<|Wi.CN J r;let e:=(H (.inl t8) (0,0)).2<|f1 m (λn p=>by rw[show(0,0)=(0:Idx) from rfl,b7];exact p);let b:RD S:=⟨s,by exact e.m λ_ p=>p.1⟩;exact⟨b,h,by use ((b.OA D.Se b.center).1 e),P s ?_;intro k;let⟨j,u⟩:=q Q k;refine⟨j,?_⟩;intro e;let⟨n,v,h2⟩:=(((H (.inr (.inr (.inr (.inr (k,j))))) (0,0)).1 e).a4 u).ah;rw[show(0,0)=(0:Idx) from rfl,b7] at v;trivial,H (.inl uc),H (.inl t8),λi=>H (.inr (.inl i)),λd i=>H (.inr (.inr (.inl (d,i)))),λi c=>H (.inr (.inr (.inr (.inl (i,c)))))⟩
def cN (B:RD S)(q:N->Idx)(x:Idx)(n:N):B.n:=if h:S.V _ then⟨q n+x,h⟩ else B.center
namespace Z6
variable(H:Z6 B T G q)
include H in
lemma c(p:T.n):Uq λn=>(B.cN q p n).1=q n+p:=by let h:Uq λn=>S.V<|S.A _ _:=(H.P p).1 p.2;grind[cN]
include H in
lemma m(p:T.n){M}(h:lk B T q M):ob S.pl T.root M p↔Uq λn=>ob S.pl B.root M<|B.cN q p n:=by rw[h p];exact r9<|(H.c p).m zP
include H in
lemma W(p):T.Se D p↔Uq λn=>B.Se D<|B.cN q p n:=by
 rw[Se,<-T.OA D.Se p];exact(H.m p H.Md).trans
 <|r9 (.fa λ_=>B.OA D.Se _)
include H in
lemma d(p)(i):T.lV D (T.rA p i)↔Uq λn=>B.lV D<|B.rA (B.cN q p n) i:=by
 rw[rA,H.V.rh.goo.v];exact(H.m p<|H.lV i).trans
 <|r9 (.fa λn=>(H.e.rh.goo.v (B.cN q p n,i)).symm)
lemma s{C:RD S}(p z:C.n)(i:F3){d:Idx}(D:d+p.1=z.1):ob S.pl C.root (h S d i) p↔C.rA p i=C.rA z i:=by
 rw[rA,rA,<-C.SI];let e (n):S.pl.tr d n (S.A C.root p n)=S.A C.root z n:=by unfold PH.A;rw[<-D,mov,mov,S.pl.l,q6]
 apply r9 (.fa λn=>(by rw[e];rfl:lb (F:=S.f n) _=lb (F:=S.f n) (S.r n<|S.pl.tr d n<|S.A C.root p n,i)↔_))
include H in
lemma py{p z}{i j}(h:T.rA p i=T.rA z j):Uq λn=>B.rA (B.cN q p n) i=B.rA (B.cN q z n) j:=by
 have he:i=j:=T.SR (i:=(p,i)) (j:=(z,j)) h;subst j;exact(show T.rA p i=T.rA z i↔Uq λn=>B.rA _ i=B.rA _ i from by rw[<-s p z i<|aC _ _,H.m p<|H.r (z.1-p.1) i];apply r9;grind[f2 (H.c p)<|H.c z,s]).1 h
include H in
lemma o(p:T.n)(i c):Lf (λn=>B.GQ D (B.cN q p n) i c) U<|Y5<|T.GQ D p i c:=by apply Metric.tendsto_nhds.2;intro v e;let⟨t,k,P,a⟩:=H.V.rh.goo.fn p e;rw[H.m p<|H.b t k] at P;exact P.m λn h=>by rw[de];exact a H.e.rh.goo _ h i c
include H in
lemma J(p:T.n)(i):Lf (λn=>B.Sl<|B.rA (B.cN q p n) i) U
  <|Y5<|T.Sl<|T.rA p i:=H.o p i 0
end RD.Z6
namespace Ay
lemma TO(a b:R):|a|<=|b|+|a-b|:=zP
def UE (f g:Idx->R)ε:=∀p:Idx,|f p-g p|<=ε
section
variable{f g:Idx->O}{a b ε:O}
lemma UE.r(h:UE f g ε)(u v)(i):|RN f u v i-RN g u v i|<=ε:=by
 let e:=(AN _).t<|h (0,0);rcases i.eq_zero_or_pos with rfl|hi;·simp[RN,e]
 unfold RN;rw[<-Ed];apply(Ae ..).t;apply mS zP;intro y _;rw[<-Ed];apply (Ae ..).t<|mS zP λ_ _=>h _
abbrev Rm.d (h:Rm f a):=(h t8 t8).mono_left UL
lemma Rm.le(h:Rm f a)(k:Rm g b)(F:∀p,f p<=g p):a<=b:=by exact oo h.d k.d<|λn=>eL λ_ _=>eL λ_ _=>F _
lemma Zs(h:∀E:R,0<E->∃g b,UE f g E/\GH g b):∃a:R,HG f a:=by let v:=λn=>RN f t8 t8 n;let V:Lf v U<|Y5<|lim v:=let⟨g,b,e,G⟩:=h _ oP;lB (M:=|b|+2) (f1 (qu.1 G.1.d _ oP) (λn H=>by rw[de] at H;exact(TO ..).t<|by linarith[e.r t8 t8 n,H,Al (RN f t8 t8 n) (RN g t8 t8 n) b]));refine⟨lim v,(λu w=>Metric.tendsto_nhds.2 λt T=>let⟨g,b,e,G⟩:=h (t/4) zP;let c:=jH (V.bo G.1.d).abs λ_=>e.r ..;f1 (Metric.tendsto_nhds.1 (G.1 u w) (t/4) zP) λi P=>by rw[de] at P⊢;rw[aB] at c;apply oL<|Al _ b _;apply oL<|aA (Al _ (RN g u w i) _) c;linarith[T,e.r u w i,P]),?_⟩;intro C;let⟨g,b,e,G⟩:=h _<|Hp<|Hp C;let c:=jH (V.bo G.1.d).abs λ_=>e.r t8 t8 _;exact⟨_,_,G,λp H=>by linarith[(f0.1<|e p).1,(f0.1 c).2]⟩
end
open TopologicalSpace
variable{Ω:N->Type*}[∀n,FT<|Ω n][∀n,dk<|Ω n]{T:Pl Ω}
def Zq (f:Idx->R):Prop:=∃c:R,HG f c/\∀p:Idx,0<f p->0<c
variable{K:Type*}[b9 K][jS K][fX K][jO K](T)(A:AZ Ω)(v:∀n,Ω n->K)
def TV (A:AZ Ω)(v:∀n,Ω n->K)(f:K->R):Vs Ω:=λn x=>if A n x then f<|v n x else 0
omit[∀n,FT<|Ω n][∀n,dk<|Ω n][fX K][jO K] in
lemma TB(f:C(K,R)):BD (TV A v f) ‖f‖:=by
 intro n x;unfold TV;split;·exact f.norm_coe_le_norm _
 ·simp
omit[∀n,FT<|Ω n][∀n,dk<|Ω n][fX K][jO K] in
lemma TC{f g:C(K,R)}{e}(hε:0<=e)(h:∀k,|f k-g k|<=e) (r):UE (T.fld r<|TV A v f) (T.fld r<|TV A v g) e:=by intro p;let s:=mov (T.tr p) r;apply ot (((TB A v f).m s).bo<|(TB A v g).m s).abs;filter_upwards with n;grind[Sm,TV]
def ND (f:C(K,R))(j:N):C(K,R):=⟨λx=>xL (f x-Dy j) 0,(f.continuous.sub Cc).max Cc⟩
lemma cM:TY<|λr=>∀f:C(K,R),∃c:R,HG (T.fld r<|TV A v f) c/\((∀k,0<=f k)->∀p,0<T.fld r (TV A v f) p->0<c):=by
 let d:=denseSeq C(K,R);choose g hg using λi=>pe T<|TB A v<|d i;let H:=TY.nat<|λi=>(hg i).hg;apply(H.and (TY.nat (λi=>TY.nat (λj=>(show TY<|λr=>Zq _ from by
  let⟨g,hg⟩:=pe T<|TB A v<|ND (d i) j;let H (n)(x:Ω n):0<=TV A v (ND (d i) j) n x:=by
   unfold TV;split;·exact lr ..
   ·exact LR
  exact(hg.p H).mono λ_ P=>⟨_,P⟩))))).mono;intro r⟨P,J⟩ f;let V (ε:R)(hε:0<ε):∃i,∀k,|f k-d i k|<=ε:=let⟨i,h⟩:=(denseRange_denseSeq C(K,R)).exists_dist_lt f hε;⟨i,λk=>by exact(ContinuousMap.dist_apply_le_dist _).t h.le⟩;let⟨c,m⟩:=Zs (f:=T.fld r<|TV A v f) λε hε=>let⟨i,h⟩:=V ε hε;⟨_,_,TC T A v hε.le h r,P i⟩;use c,m;intro F p Q;let⟨j,hj⟩:=((To.1 dZ).2 _<|Hp Q).ah;let⟨i,h⟩:=V _<|DY j;let a:=ND (d i) j;let u (k):a k<=f k:=c0 zP<|F k;let e (k):|f k-a k|<=2*Dy j:=by rw[bF<|bR.2<|u k];let h':d i k-Dy j<=a k:=LX ..;grind
 let hw:=(f0.1<|TC T A v (by have:=DY j;positivity) e r p).2;let⟨b,U,B⟩:=J i j;apply Lo (B p ?_) (U.1.le m.1 λp=>by
  let s:=mov (T.tr p) r;apply oo ((TB A v a).m s)
  <|(TB A v f).m s;intro n;unfold Sm TV;grind);grind
def Tf{V}[b9 V](T:Pl Ω)A v r:=∀f:V->R,CT f->∃c:R,HG (T.fld r<|TV A v f) c/\((∀k,0<=f k)->∀p,0<T.fld r (TV A v f) p->0<c)
lemma bT{V}[Nc V][b4 V][jO V](v:∀n,Ω n->V){M}(m:0<M)(h:Uq λn=>∀x,A n x->‖v n x‖<=M):TY<|Tf T A v:=by
 let W:=cB (0:V) M;have:jS W:=isCompact_iff_compactSpace.1 (iB ..);let u:=λn x=>if h':‖v n x‖<=M then(⟨v n x,zQ⟩:W) else⟨0,by simpa[W] using m.le⟩;apply(cM T A u).mono;intro r Q f hf;let g:C(W,R):=⟨f∘qA,zW⟩;let⟨c,P,q⟩:=Q g;rw[(show T.fld r (TV A u g)=T.fld r (TV A v f) by
  funext p;unfold Pl.fld HR lim limUnder;apply cA;apply Filter.map_congr;apply f1 h;intro n H;unfold Sm TV;split;·rename_i a;simp[u,H _ a,g]
  ·rfl)] at P q;exact⟨c,P,λH=>q<|λx=>H x.1⟩
end Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}
section
variable(B:RD S)
abbrev Bu (d:N):=F3->(c6 d->R)×(F3->R)
abbrev Hc (d:N):=B.n->F3->c6 d->R
variable(D:S.Z1){d:N}
def bU (v:B.Hc d)(p:B.n):Bu d:=λi=>(v p i,B.GQ D p i)
def RB (v:B.W d):=B.bU D<|λp i=>v<|B.rA p i
def RV (v:B.W d)(f:Bu d->R):Idx->R:=B.cls λp=>if B.Se D p then f<|B.RB D v p else 0
structure Msrd(v:B.W d):Prop where
 Bd:∃K:R,0<K/\∀l,∀j,|v l j|<=K
 m:∀f:Bu d->R,CT f->∃c:R,HG (B.RV D v f) c/\((∀x,0<=f x)->∀p,B.Se D p->0<f (B.RB D v p)->0<c)
variable{B D}
namespace Ph
variable(P:B.Ph D)
def j{d:N}(x:(c6 d->R)×(F3->R)):Ft d:=(x.1,x.2 0,(P.A<|(Mh L a)⁻¹•(x.2 1,x.2 2)).1)
lemma k:CT<|P.j (d:=d):=by unfold j;fun_prop
lemma md{v:B.W d}(h:B.Msrd D v):P.Gen v:=⟨h.Bd,λf F=>let⟨c,K,e⟩:=h.m (λx:Bu d=>f<|P.j∘x)<|F.cp<|h9 λi=>P.k.cp<|nt i;⟨c,K,λn=>e<|λ_=>n _⟩⟩
end Ph
lemma GD.b(h:B.GD D){K:R}(hK:0<K){v:B.Hc d}(hv:∀p i j,|v p i j|<=K)(p)(q:B.Se D p):‖B.bU D v p‖<=K+L+1/PH.th L δ:=by
 let c:=K+L+1/PH.th L δ;let ht:=S.T;let hL:=(S.p 0).V;apply(ni zG).2;intro i;rw[bU];let hh:=h.V<|h.s q i;apply c0
 ·apply(ni zG).2;intro j;rw[na];grind
 ·apply(ni zG).2;intro j;rw[na];change|B.GQ D p i j|<=c;fin_cases j;·exact(B.sB _).t zP
  ·change|B.wx D _|<=c;grind
  ·change|B.wy D _|<=c;grind
end
variable{B B':RD S}{D:S.Z1}{G:Sh D.T}{q:N->Idx}
open PH.Z1
section
variable{d J:N}{V:N->B.Hc d}{v:B'.W d}
def Kp (B:RD S)(x:Idx):B.n:=if h:S.V _ then⟨x,h⟩ else B.center
def wM (B:RD S)(D:S.Z1)(J:N):AZ<|Wi.CS J:=λn x=>ob S.pl B.root D.K<|Wi.D J n x
def wa (B:RD S)(D:S.Z1){d:N}(J:N)(V:N->B.Hc d):∀n,Wi.CS J n->Bu d:=λn x=>B.bU D (V n)<|B.Kp<|Wi.D J n x
def Wg (B:RD S)(D:S.Z1){d:N}(J:N)(V:N->B.Hc d)(r:RO<|Wi.CS J):Prop:=Tf (Wi.pl J) (B.wM D J) (B.wa D J V) r
lemma GD.o(h:B.GD D)(J){K}(H:0<K)(v:Uq λn=>∀p i j,|V n p i j|<=K):TY<|Wg B D J V:=by
 apply bT _ _ _ (M:=K+L+1/PH.th L δ)
 ·have:=S.T;have:=(S.p 0).V;positivity
 ·apply f1 v;intro n V x w;let⟨p,P,e⟩:=B.OS w;unfold wa;rw[<-P,Kp,Df p.2];exact h.b H V _ e
def Qz (B B':RD S)(D:S.Z1){d:N}(q:N->Idx)(V:N->B.Hc d)(v:B'.W d):Prop:=∀p:B'.n,∀i,B'.lV D (B'.rA p i)->Lf (λn=>V n (B.cN q p n) i) U (Y5<|v<|B'.rA p i)
namespace Z6
variable{r:RO<|Wi.CS J}
lemma md(H:Z6 B B' G<|Wi.CN J r)(h:Qz B B' D (Wi.CN J r) V v)(i:Wi.z J r)(t:Wg B D J V r)(b:∃K:R,0<K/\∀l,∀j,|v l j|<=K):B'.Msrd D v:=by
 refine⟨b,?_⟩;intro f F;let⟨c,C,e⟩:=t f F;rw[(show(Wi.pl J).fld r _=B'.RV D v f from by
  funext x;let s:=mov ((Wi.pl J).tr x) r;let g:=TV (wM B D J) (B.wa D J V) f;let e:Uq λn=>Wi.D J n (s n)=Wi.CN J r n+x:=Wi.shf J i x;suffices Lf (Sm s g) U<|Y5<|B'.RV D v f x from sW this;by_cases X:ob S.pl B'.root D.K x
  ·let⟨p,a,Q⟩:=B'.OS X;subst x;rw[RV,B'.Xj,ip<|show B'.Se D p from Q];apply((F.aI _).cp<|show Lf (λn=>B.bU D (V n)<|B.cN (Wi.CN J r) p n) U<|Y5<|B'.RB D v p by exact g7.2 λi=>tu (h p i<|H.V.rh.goo.s Q i)<|g7.2<|λc=>H.o p i c).aK;apply f2 e<|(H.Md _).1 X;intro n P a;unfold Sm g TV wM wa;rw[P,ip a];rfl
  ·have z:B'.RV D v f x=0:=by
    unfold RV cls;split;·rename_i a;exact In<|mt (B'.OA D.Se ⟨x,a⟩).2 X
    rfl
   rw[z];exact Tn.aK<|f2 e (Ultrafilter.eventually_not.2<|mt (H.Md x).2 X) λn P a=>by unfold Sm g TV wM;rw[P,In a])] at C e;refine⟨c,C,?_⟩;intro u p q hf';apply e u p;rwa[RV,B'.Xj,ip q]
end Z6
end
structure iT(G:Sh D.T)(B:RD S){d:N}(v:B.W d):Prop where
 t:Z4 G B
 md:B.Msrd D v
 c:B.RR D v
 spn:B.pN D v
 Sl:∃j,∀l,B.lV D l->v l j=B.Sl l
def KP (B:RD S):B.W 1:=λl _=>B.Sl l
section
variable{d J t:N}{v:B.W d}{C ε:O}{z:N->B.n->F3->O}
def VI (B:RD S)(D:S.Z1)(q:N->Idx)(z:N->B.n->F3->R):Prop:=∀t:N,∀e:R,0<e->Uq λn=>B.GN D (z n) (q n) t e
lemma Ny.ty{J}{P}(h:Ny J P):TY<|λr:RO<|Wi.CS J=>Wi.z J r->Uq λn=>P n<|Wi.CN J r n:=by intro E e;let⟨A,a,b⟩:=Wi.xl J (P:=λn q=>¬P n q) E e ((h E e).m λ_ p=>by convert p.le using 3<;>first|rfl|apply filter_congr_decidable);exact⟨A,a,λr H i=>(b r i H).m λ_ h=>not_not.mp h⟩
lemma ZR(h:B.Rh G)(g:∀s:N,∀b:O,0<b->Ny (J+1) (λn q=>B.GN D (z n) q s b))(u:¬Ny J (λn q=>B.FN D v C (z n) q t ε)){P:RO (Wi.CS<|J+1)->Prop}(p:TY P):∃r,P r/\Wi.z (J+1) r/\(Uq λn=>ob S.pl B.root D.K<|Wi.CN (J+1) r n)/\B.VI D (Wi.CN (J+1) r) z/\∃b,Uq λn=>¬B.FN D v C (z n) (Wi.CN (J+1) r n) b ε:=by
 let F n:=(Y9 0<|J*n).filter λq=>¬B.FN D v C (z n) q t ε;let q:Wi.Pu (J+1) F:=⟨.fa<|λ_ _ a=>bx zP (mf.1 a).1,by unfold Ny at u;push Not at u;exact u⟩;let L:=TY.nat λt=>TY.nat λj=>(g t _<|DY j).ty;let⟨c,C,Z⟩:=h.dny;let⟨r,⟨A,Q⟩,k,V⟩:=q.Slc<|(TY.all λx=>(p.and L).mov<|(Wi.pl _).tr x).and<|Wi.seen _ Z C;let⟨x,X⟩:=Q k;let y:=mov ((Wi.pl<|J+1).tr x) r;let w:Uq λn=>Wi.CN (J+1) y n=Wi.CN (J+1) r n+x:=Wi.shf _ k x;let I:Wi.z (J+1) y:=by apply f4 w k V<|(ET<|rH x).fm UL;intro n a b p d;rw[a];refine⟨bx zP<|mA (VA _ x) (mf.1 p).1,?_⟩;unfold y mov Wi.pl;rw[OB,<-b.2,Wi.d,Nx]
 refine⟨y,(A x).1,I,f2 w X<|λn p q=>by rw[p];by_contra e;exact q.ne'<|gO e,?_,t+rH x,?_⟩
 ·intro t b W;let⟨j,d⟩:=((To.1 dZ).2 _ W).exists;exact ((A x).2 t j I).m λ_ h=>⟨λp P c=>(h.1 p P c).t d.le,λp q P U i H l=>(h.2 p q P U i H l).t d.le⟩
 ·apply f2 w V;intro n a p f;apply (mf.1 p).2;let⟨Q,q,H⟩:=f;rw[a] at H;exact⟨Q,q,λp P=>H p (mA P (Bc.1 (VA ..)))⟩
end
variable{d:N}{v:B.W d}{w:B'.W d}
def Cvr (B B':RD S)D{d}(v:B.W d)(w:B'.W d):=∀l,B.lV D l->∀j,∃L,B'.lV D L/\‖w L-v l‖<=Dy j
lemma Cvr.bd(h:Cvr B B' D v w){K}{q:c6 d->R}(b:∀H,B'.lV D H->|∑j,w H j*q j|<=K):∀l,B.lV D l->|∑j,v l j*q j|<=K:=λl L=>by choose u hu he using h l L;let c:CT<|λx:c6 d->R=>|∑i,x i*q i|:=zW;exact jH ((c.aI _).cp<|qu.2<|λε e=>f1 ((To.1 dZ).2 _ e)<|by grind[DQ]) λk=>b _<|hu k
lemma Cvr.spn(h:Cvr B B' D v w)(s:B.pN D v):B'.pN D w:=λθ hθ=>s θ λl L=>gv.1<|(h.bd zP l L).antisymm<|AN _
variable{z:N->B.n->F3->O}{g:B'.J->O}
def JM (B B':RD S)D q (v:B.W d)(w:B'.W d):=Qz B B' D q (λ_ p i=>v<|B.rA p i) w
def Nw (B B':RD S)D q (z:N->B.n->F3->R)(g:B'.J->R):=∀p:B'.n,∀i,B'.lV D (B'.rA p i)->Lf (λn=>z n (B.cN q p n) i) U (Y5<|g<|B'.rA p i)
lemma Msrd.r(h:B.Msrd D v)(Q:B.GD D)(J):TY<|λr:RO<|Wi.CS J=>∀l:{l:B.J//B.lV D l},∀j,Wi.z J r->∀{B':RD S}{w:B'.W d},Z6 B B' G (Wi.CN J r)->JM B B' D (Wi.CN J r) v w->∃L,B'.lV D L/\‖w L-v l‖<=Dy j:=by
 apply TY.all;intro l;apply TY.nat;intro j;let i:=B.rol l;let f:=λx:Bu d=>xL (Dy j-‖(x i).1-v l‖) 0;let⟨c,C,e⟩:=h.m f (zW);let⟨Z⟩:=Q.r;let⟨p,U,E⟩:=Z.x Q l.2;apply(Wi.seen J C (e (λ_=>lr _ _) p U (by unfold f RB bU;simp only[i,E,sZ,norm_zero,Sz];exact Lo (DY _) (LX ..)))).mono;intro r u k b w H W;let⟨x,X⟩:=u k;let p:b.n:=⟨x,(H.P x).2<|f1 X<|λn h=>by unfold RV cls at h;split at h<;>first|assumption|order⟩;let q:=Wi.CN J r;let P:Uq λn=>B.lV D (B.rA (B.cN q p n) i)/\‖v (B.rA (B.cN q p n) i)-v l‖<Dy j:=by
  apply f2 X<|H.c p;intro n h e;change _=Wi.CN J r n+x at e;rw[<-e] at h;unfold RV cls at h;rw[Df (B.cN q p n).2] at h;dsimp only at h;split at h;·rename_i u;refine⟨Q.s u _,?_⟩;unfold f RB bU at h;rw[lt_max_iff] at h;bound
  ·order
 let e:=(H.d p i).2<|P.m λ_ h=>h.1;exact⟨_,e,ot (tw (W p i e)<|v l).norm<|P.m λ_ h=>h.2.le⟩
namespace Z6
variable(H:Z6 B B' G q)
include H in
lemma x(p:B'.n){t}(T:rH p<=t):Uq λn=>(B.cN q p n).1∈Y9 (q n) t:=f1 (H.c p) λn h=>by grind[bx T (VA ..)]
include H in
abbrev i (a:B.VI D q z){p u}{i j}l (E:B'.rA p i=B'.rA u j):=(by
 have hh:i=j:=B'.SR (i:=(p,i)) (j:=(u,j)) E;subst j;apply qu.2;intro ε e;filter_upwards[a _ _<|Hp e,H.x p<|LX _<|rH u,H.x u<|lr (rH p) _,H.py E,(H.d p i).1 l] with n h P Q k v;rw[de,Sz];exact(h.2 _ _ P Q i k v).tl<|Hl e:Lf (λn=>z n (B.cN q p n) i-z n (B.cN q u n) j) U<|Y5 0)
include H in
lemma j{K}(b:Uq λn=>∀p i,|z n p i|<=K)(a:B.VI D q z):∃g:B'.J->R,Nw B B' D q z g/\∀l,|g l|<=K:=by let f:=λl n=>z n (B.cN q (B'.p l).1 n) (B'.p l).2;let e (l):Lf (f l) U _:=lB (f1 b λ_ q=>q ..);refine⟨λl=>lim<|f l,?_,λl=>ot (e l).abs (f1 b λ_ q=>q ..)⟩;intro p i P;let l:=B'.rA p i;let u:=Tendsto.add (H.i a P<|(B'.rR l).s)<|e l;rw[za] at u;apply u.aK (.fa λ_=>aC ..)
end Z6
lemma dL{x y:N->F3->R}{m u}(X:∀i,Lf (λn=>x n i) U<|Y5<|m i)(Y:∀i,Lf (λn=>y n i) U<|Y5<|u i):Lf (λn=>DT (x n)<|y n) U<|Y5<|DT m u:=((((X 1).bo<|X 2).mul<|Y 0).add<|((X 2).bo<|X 0).mul<|Y 1).add<|((X 0).bo<|X 1).mul<|Y 2
namespace Z6
variable(H:Z6 B B' G q)
include H in
abbrev n (h:Nw ..)(a:B.VI ..)p P:=(by
 let s:=λn=>B.cN q p n;let x:=λn=>B.Sl∘B.rA (s n);let y:=λn=>z n<|s n;apply lU<|dL (x:=x) (y:=y) (m:=B'.Sl∘B'.rA p) (u:=g∘B'.rA p) (H.J p)
  <|λi=>h p i<|H.V.rh.goo.s P i;exact qu.2<|λε e=>f3 (a (rH p) _<|Hp e) (H.x p LR) ((H.W p).1 P)<|λn Q M k=>by rw[de,Sz];exact(Q.1 _ M k).tl<|Hl e:DT (B'.Sl∘B'.rA p) (g∘B'.rA p)=0)
include H in
abbrev t (h:JM ..)(V:∃j,∀l,B.lV D l->v l j=B.Sl l):=(by let⟨j,J⟩:=V;use j,λl L=>?_;let p:=(B'.p l).1;let i:=(B'.p l).2;let e:=B'.rR l;let P:=e.s▸L;rw[<-e];exact tU (g7.1 (h p i P) j) (H.J p i)<|((H.d p i).1 P).m λ_ n=>J _ n:∃j,∀l,B'.lV D l->w l j=B'.Sl l)
end Z6
lemma Z6.F(H:Z6 B B' G q)(V:JM B B' D q v w)(k:Nw B B' D q z g){U:c6 d->R}(E:∀l,B'.lV D l->g l=∑j,w l j*U j){C}(c:∀j,|U j|<=C)(t){J}(e:0<J):Uq λn=>B.FN D v C (z n) (q n) t J:=by
 let P:=λn (x:Idx)(i:F3)=>∀p:B.n,p.1=q n+x->B.lV D (B.rA p i)->|z n p i-∑j,v (B.rA p i) j*U j|<=J;let Q (x:Idx)(i:F3):Uq λn=>P n x i:=by
  by_cases X:S.V<|S.A B'.root x
  ·let u:B'.n:=⟨x,X⟩;by_cases L:B'.lV D<|B'.rA u i
   ·let a:CT<|λv:c6 d->R=>∑j,v j*U j:=zW;let W:=((k u i L).bo<|(a.aI _).cp<|V u i L).abs;rw[E _ L,sZ,Az] at W;filter_upwards[H.c u,(To.1 W).2 _ e] with n h K;grind
   ·apply f2 (H.c u)<|Ultrafilter.eventually_not.2<|mt (H.d u i).2 L;intro n h K;grind
  ·apply f1<|Ultrafilter.eventually_not.2<|mt (H.P x).2 X;intro n h p e _;rw[←e] at h;exact (h p.2).elim
 apply f1<|(eF (Y9 (0,0) t).finite_toSet).2 λx _=>EA.2<|Q x;intro n h;use U,c;intro p T i L;let m:p.1-q n∈Y9 (0,0) t:=by rw[Mx] at T⊢;simp;omega
 exact h _ m i p (hF ..).s L
def TK (v:B.W d)(z:N->B.n->F3->R):N->B.Hc (d+1):=λn p i=>Fin.cons (z n p i)<|v<|B.rA p i
lemma cc{K M x:R}{y:Fin d->R}(X:|x|<=K)(Y:∀j,|y j|<=M):∀j,|(Fin.cons x y:Fin (d+1)->R) j|<=max K M:=by
 intro j;refine Fin.cases ?_ (λu=>?_) j;·exact X.t (LX ..)
 ·simp;exact .inr<|Y _
lemma iT.V(h:iT G B v){K C M}(hK:0<K)(A:∀l j,|v l j|<=M)(y:∀U:Fin d->R,(∀l,B.lV D l->|∑j,v l j*U j|<=max K M)->∀j,|U j|<=C){J}(u:Uq λn=>∀p i,|z n p i|<=K)(Y:∀t:N,∀ε:R,0<ε->Ny (J+1) (λn q=>B.GN D (z n) q t ε)){t}{ε}(e:0<ε) (hf:¬Ny J (λn q=>B.FN D v C (z n) q t ε)):∃Q:RD S,∃w':Q.W<|d+1,iT G Q w':=by
 let m:Uq λn=>∀p i j,|TK v z n p i j|<=xL K M:=f1 u λ_ h p i=>cc (h p i)<|A _;let c:0<xL K M:=zb;let⟨r,⟨I,o,hr⟩,k,x,s,t',P⟩:=ZR h.t.rh Y hf<|(h.t.t _).and<|(h.t.rh.goo.o (V:=TK v z) _ c m).and<|h.md.r (G:=G) h.t.rh.goo _;let⟨Q,H⟩:=I k x;let T (j:Fin<|d+1) n p i:=TK v z n p i j;let τ(j):B.VI D (Wi.CN (J+1) r)<|T j:=by refine Fin.cases s (λj t b e=>.fa λn=>?_) j;exact⟨λp _ P=>by change|DT _<|λi=>v (B.rA p i) j|<=_;rw[h.c p P j,Az];exact e.le,λp q _ _ i H _=>by change|v (B.rA p i) j-v (B.rA q i) j|<=_;rw[H,sZ,Az];exact e.le⟩
 choose g N b using λj=>H.j (f1 m λ_ h p i=>h p i j)<|τ j;let w:Q.W d:=λl j=>g j.succ l;let W:JM B Q D (Wi.CN (J+1) r) v w:=λp i l=>tendsto_pi_nhds.2 λj=>N j.succ p i l;let X:Cvr B Q D v w:=λl L j=>hr ⟨l,L⟩ j k H W;let E:Q.J->R:=g 0;refine⟨Q,λl j=>g j l,H.V,H.md (λp i l=>tendsto_pi_nhds.2 λj=>N j p i l) k o ⟨_,c,λl j=>b j l⟩,λp P j=>H.n (N j) (τ j) p P,?_,?_⟩
 ·intro U F;let f (l)(hl:Q.lV D l):E l*U 0+∑j:Fin d,w l j*U j.succ=0:=by simpa[Fin.sum_univ_succ,w,E] using F l hl
  have Z:U 0=0:=by
   by_contra hn;let a:Fin d->R:=λj=>-U j.succ/U 0;let R (l)(hl:Q.lV D l):E l=∑j,w l j*a j:=by simp[a,<-mD,mul_neg,<-sum_div];grind
   let⟨_,h₁,h₂⟩:=(P.and<|H.F W (N 0) R (y a<|X.bd<|λl L=>by rw[<-R _ L];exact b _ _) t' e).exists;trivial
  funext i;exact Fin.cases Z (λj=>cF (by apply X.spn h.spn;intro l hl;simpa[Z] using f l hl) j) i
 ·let⟨j,J⟩:=H.t W h.Sl;exact⟨j.succ,J⟩
end RD
end
namespace Sw
open Ay
structure Vw where
 q:Idx
 R:N
 j:N
open RD
variable{ι:Type*}{F:dA ι}
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}{d:N}
def Vw.l (w:Vw)(B:RD S)(K:N):FS B.n:=n2 _<|Y9 w.q<|K*w.R
def Vw.pos (w:Vw)(P:B.Ph D)(p:B.n):Pt:=P.r w.q w.R p.1
def Vw.sit (w:Vw)(P:B.Ph D)(p:B.n):Pt:=P.o w.q w.R p
def Vw.off (w:Vw)(P:B.Ph D)l:=(P.l w.q w.R l:O)
def Vw.V (w:Vw)(G:Sh D.T)(B:RD S)(K:N):FS B.J:=(((w.l B K).filter<|λp=>¬B.ba G w.j p.1).biUnion λp=>lz.image<|B.rA p).filter<|B.lV D
def Vw.tH (w:Vw){B:RD S}J l:=(w.l B J).filter<|B.inc l
variable{w:Vw}{J K:N}
lemma mN{p}:p∈w.l B J↔p.1∈Y9 w.q (J*w.R):=nR
lemma nU(w:Vw)(B:RD S)(K:N)(f):∑p∈w.l B K,f p=∑p∈Y9 w.q<|K*w.R,B.cls f p:=by rw[<-um (s₁:=w.l B K) (s₂:=w.l B K) (f:=λp=>B.cls f p.1) (g:=f) rfl zB,Vw.l,sum_subtype_eq_sum_filter];exact nG zG λp hp hn=>dif_neg zP
lemma MA{l}:l∈w.V G B K↔B.lV D l/\∃i:B.Inc,B.carrier i=l/\i.1∈w.l B K/\¬B.ba G w.j i.1.1:=by
 unfold Vw.V;simp only[mf,nC,mi,nE,true_and];constructor
 ·rintro⟨⟨p,⟨P,b⟩,r,h⟩,L⟩;use L,(p,r),h,P
 rintro⟨L,⟨p,r⟩,h,P,b⟩;use! p,P,b,r,h,L
lemma mT{l}{p}:p∈w.tH J l↔p∈w.l B J/\B.inc l p:=mf
lemma Vw.m(w:Vw)(P:B.Ph D){l}{p}(h:B.inc l p):(w.sit P p).2=B.Sl l*(w.sit P p).1+w.off P l:=by obtain⟨r,rfl⟩:=h;simp[Vw.sit,Vw.off,Ph.o,Ph.l,p3,p4,sE,p7,p8,P.inc p r];ring
def BN (w:Vw)(G:Sh D.T)B K:=(w.l B K).filter<|λp=>B.ba G w.j p.1
lemma mB{p}:p∈BN w G B K↔p∈w.l B K/\B.ba G w.j p.1:=mf
structure Sv(P:B.Ph D)(G:Sh D.T)(F:dA ι)(Y:ι->Vw):Prop where
 c:P.Gm
 l:Lf (λi=>(Y i).R) F aT
 t:Lf (λi=>(Y i).j) F aT
 m:Lf (λi=>(G.stt (Y i).j:O)/(Y i).R) F<|Y5 0
 b:∀K,Lf (λi=>(#(BN (Y i) G B K):O)/((Y i).R:O)^2) F<|Y5 0
 T:∀K:N,∀ε:O,0<ε->∀ᶠ i in F,P.AU (Y i).q (Y i).R K ε
section
variable(h:B.Rh G)(T:P.Gm)
include h T
lemma Zw:∃n:N->N,Sv P G U<|λi=>⟨(0,0),i,n i⟩:=by
 let J(j n:N):=(G.stt j:R)/n<=Dy j/\∀K≤j,(#(BN ⟨(0,0),n,j⟩ G B K):R)/n^2<=8*(K+1:R)^2*Dy j;have V:∀ᶠ j in aT,Uq λn=>J j n:=by apply f1 h.sparse;intro j A;let⟨d,D,H⟩:=A;let t:=va.cm (G.stt j:R);rw[tB] at t;exact ((f2 (t.ev<|gm<|DY j) ((eF<|fi j).2 λK _=>f2 (Eg 0) (EU (λ_=>gN _) H.1 D (DY j) K)<|λn q u=>by rw[gu] at u;show (#(BN ⟨(0,0),n,j⟩ G B K):R)/n^2<=8*(K+1:R)^2*Dy j;exact (DI (zR:0<(n:R)^2)).2<|(CL.2<|cO _ (λp h=>mf.2 ⟨mN.1 (mB.1 h).1,(mB.1 h).2⟩) qB.injOn).t u)<|λn a b=>show J j n from⟨by rw[dm];exact a.le,b⟩).fm UL)
 let⟨z,u,p⟩:=sw (λj n=>(Uq λn=>J j n)->J j n) λj=>if h:Uq λn=>J j n then h.m λ_ u _=>u else .fa λ_ w=>x9<|h w;let q:Uq λn=>J (z n) n:=f2 p (u.ev V) λn h a=>h _ LR a;exact⟨z,T,UL,u,Sq (.fa λ_=>zR) (q.m λ_ h=>h.1)<|dZ.cp u,λK=>Sq (.fa λ_=>zR) (f2 q (u.ev<|ET K) λ_ h j=>h.2 _ j)<|by simpa using (dZ.cp u).cm<|8*(K+1:R)^2,T.M⟩
end
lemma ins{n}{k}:k∈FA n↔|(k:R)|<=n:=by rw[FA,m9,f0];exact xF Iff.rfl
def HU L (K J:N):=⌈L*(K+(J:R)+2)⌉₊
lemma Ck(Z:B.Rt){i}(H:0<w.R)(q:i.1∈w.l B K)(J:N):w.tH J (B.carrier i)⊆(FA<|HU L K J*w.R).image (Z.pt i):=by intro p Q;let⟨P,h⟩:=mT.1 Q;obtain⟨k,rfl⟩:∃k,Z.pt i k=p:=let⟨r,u⟩:=h;let⟨k,U⟩:=Z.c (j:=(p,r)) (i:=i) u.s;⟨k,cA pY U⟩;exact mi.2 ⟨k,by
  let h:=(show|(k:R)|<=L*(‖Ix<|(Z.pt i k).1-i.1.1‖+2) by
   let p:=Z.pt i k;let m:=MH S;let h:=Z.t i 0 k;rw[Sz,zpow_zero,q5] at h;change _<=L*l1 (B.u p-B.u i.1) at h;let b:l1 (B.y p-B.y i.1)<=2*‖Ix<|p.1-i.1.1‖+4:=let t:=JO (Ix p) (Ix i.1)<|B.y i.1;by rw[<-iX,<-g2 (B.y i.1)<|Ix i.1,KQ] at t;linarith[t,JO (B.y p) (Ix p)<|B.y i.1,B.eE p,B.eE i.1,KI<|Ix<|p.1-i.1.1]
   rw[show l1 (B.u p-B.u i.1)=Mh L a*l1 (B.y p-B.y i.1) by rw[y,y,<-Ss,BP,af<|b3.2 m,mul_inv_cancel_left₀ m.a9]] at h;apply lu _ (S.p 0).e;exact h.t<|(Y6 (Y6 b m.le) ((S.p 0).V).le).tq<|by unfold Mh p;ring);let hl:=iL.2<|mA (mN.1 P)<|Bc.1<|mN.1 q;rw[ins,CM];apply h.t;apply Ln _<|Y7 (Li _)<|cn w.R;let ht:(1:O)<=w.R:=xF H;rw[ma];apply Y6 _ (S.p 0).V.le;grind,rfl⟩
lemma UA(Z:B.Rt)(l:B.J)(H:0<w.R)(J:N):(w.tH J l).card<=(2*HU L J J+1)*w.R:=by
 rcases(w.tH J l).al with h|⟨p,j⟩;·grind
 obtain⟨P,r,rfl⟩:=mT.1 j;apply(Cl<|Ck Z H P J).t;grind[GC,AM,om]
def Ah (w:Vw)(G:Sh D.T)K{B}b:=B.lV D (B.carrier b)/\b.1∈w.l B K/\¬B.ba G w.j b.1.1
lemma Af{l}:l∈w.V G B K↔∃b:B.Inc,B.carrier b=l/\Ah w G K b:=by
 rw[MA];constructor
 ·rintro⟨L,b,rfl,H,h⟩;use b,rfl,L,H
 rintro⟨b,rfl,L,H,h⟩;grind
lemma LJ(p:Pt):|p.1|<=‖p‖:=by simp[p6]
namespace Sv
variable(s:Sv P G F Y)
include s
lemma pos:∀ᶠ i in F,0<(Y i).R:=s.l.ev<|Eg 0
lemma h:Lf (λi=>((Y i).R:O)⁻¹) F<|Y5 0:=va.cp s.l
abbrev g:=(s.T 1 1 zL).m λ_ h=>h.V
abbrev Cls K{E}e:=(f1 (s.T K E e) λi h=>λp H=>by rw[DQ];exact(Nl _).t<|h.sit p (.inl<|mN.1 H):∀ᶠ i in F,∀p∈(Y i).l B K,vE ((Y i).sit P p) ((Y i).pos P p)<=E)
end Sv
lemma Sv.M(s:Sv P G F Y)(Z:B.Rt)(K N:N0){E}(e:0<E):∀ᶠ i in F,∀b:B.Inc,Ah (Y i) G K b->∀k∈FA<|N*(Y i).R,G.stt (Y i).j<=vS k->‖(Y i).pos P (Z.pt b k)-(Y i).pos P b.1-((k:O)/(Y i).R)•P.t (B.carrier b)‖<=E:=by
 let Q:=((s.h.cm 4).add<|((dZ.cp s.t).cm (N:O)).cm (Mh L a)⁻¹).cm ‖P.A.toContinuousLinearMap‖;simp at Q;filter_upwards[s.pos,Q.ev<|gm e] with i r h;intro b u k V p;let U:‖(Y i).pos P (Z.pt b k)-(Y i).pos P b.1-((k:O)/(Y i).R)•P.t (B.carrier b)‖<=‖P.A.toContinuousLinearMap‖*(4/((Y i).R:O)+(Mh L a)⁻¹*(N*Dy (Y i).j)):=by
  let w:=Y i;let r:0<(w.R:O):=by exact_mod_cast r
  let c:=(Mh L a)⁻¹•B.ve D (B.carrier b);let z:=Ix ((Z.pt b k).1-b.1.1)-(k:O)•c;let e:w.pos P (Z.pt b k)-w.pos P b.1-((k:O)/w.R)•P.t (B.carrier b)=P.A ((w.R:O)⁻¹•z):=by unfold z Vw.pos Ph.r Ph.t c;rw[<-Ss,<-Ms,<-iX,Sb,Mm P.A (w.R:O)⁻¹,Ms,Mm P.A (k:O),Ss,uu,jt]
  rw[e];apply(P.A.toContinuousLinearMap.le_opNorm _).t;apply Y6 _<|Nn _;rw[Ns,na,af<|b3.2 r,<-jt,DI r];apply(MT P.goo Z u.2.2 p).t;let H:=ins.1 V;rw[CM] at H;rw[AM,Y8 _ r.a9,ma,ui (N:O)];exact aA LR<|Y6 (Y7 H (DY _).le)<|ju.2 (MH S).le
 rw[dm (4:O)] at U;exact U.t h.le
lemma HN(W:FS B.n)(I:FS B.J):∑l∈I,(#(W.filter<|B.inc l):O)<=3*#W:=by simpa[gu,nm,mc] using(show∑l∈I,∑p∈W,AI (B.inc l p)<=∑_p∈W,(3:O) by rw[m7];apply ss;intro p _;rw[gu];exact_mod_cast (Cl<|show I.filter (λl=>B.inc l p)⊆lz.image (B.rA p) from λl h=>let⟨r,H⟩:=(mf.1 h).2;mi.2 ⟨r,nE _,H⟩).t<|m4.t<|by simp[cf])
def OF A n:=#((k8 n).filter A)
lemma Vm(A)(n):(OF A n:R)=(𝔼 k∈k8 n,AI (A k))*n:=by
 rw[eD,gu,cr];by_cases h:n=0;·simp[h,OF]
 rw[Y8 _ ze];rfl
end
lemma D{A}{p e}{a b}(h:|𝔼 k∈k8 a,AI (A k)-p|<=e)(B:|𝔼 k∈k8 b,AI (A k)-p|<=e):p*((b:R)-a)-e*((b:R)+a)<=#((Ico a b).filter A):=by apply Ln _ (show (OF A b:R)-OF A a<=#((Ico a b).filter A) by rw[f7,<-Ca];apply CL.2;apply Ln _ (m5 ..);exact Cl zP);rw[Vm,Vm];grind[Y7 (f0.1 h).2<|cn a,Y7 (f0.1 B).1<|cn b]
lemma Zt{T R N:N0}{u t p c e:O}(hR:0<R)(ht:0<t)(hT:(T:O)<=t/4*R)(hn:8<=t*R)(C:0<c)(U:c<=p)(E:0<=e)(s:e*(2*N)<=c*t/16)(hu:0<=u)(hN:u+t<=N)(A:N0->Prop) (h:∀k≥T,|𝔼 j∈k8 k,AI (A j)-p|<=e):∃V:FS N0,c*t/8*R<=#V/\∀k∈V,T<=k/\u*R<=k/\(k:O)+1<=(u+t)*R/\A k:=by
 let a:=⌈(u+t/4)*R⌉₊;let b:=⌈(u+3*t/4)*R⌉₊;let ha:(u+t/4)*R<=a:=zG;let hb:(u+3*t/4)*R<=b:=zG;let ha':(a:O)<(u+t/4)*R+1:=zG;let hb':(b:O)<(u+3*t/4)*R+1:=zG;let H:T<=a:=CL (α:=O)|>.mp zg;let q:(b:O)-a>=t/4*R:=zD;refine⟨(Ico a b).filter A,?_,?_⟩
 ·let v:(b:O)+a<=2*N*R:=zg;apply Ln _<|D (h a H)<|h b<|H.t<|CL (α:=O)|>.mp zD;linarith only[Ml U q zR (C.te U).le,Y6 v E,Y7 s<|cn (α:=O) R,mn C.le<|show 0<=t*R by positivity]
 intro k K;let⟨K,Q⟩:=mf.1 K;let⟨P,B⟩:=mem_Ico.1 K;exact⟨H.t P,by linarith[CL (α:=O)|>.mpr P],by linarith[show(k:O)+1<=b by exact_mod_cast B],Q⟩
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.W d}{w:Vw}
variable{J K:N}
def dX (u:R)(n:N):ZZ:=if 0<=u then n else-(n:ZZ)-1
abbrev RE (h:B.GD D)(Z:B.Rt){i:B.Inc}(H:Ah w G K i){N:N0}{u t:O}(r:0<w.R)(T:0<t)(U:|u|+t<=N)(P:8<=t*w.R)q s:=(by
 let A n:=B.Se D<|Z.pt i<|dX u n;let e k(l:G.stt w.j<=k):|𝔼 j∈k8 k,AI (A j)-B.ra D (B.carrier i)|<=Dy w.j:=by
  let p:=B.Au G h Z (i:=i) H.2.2 l;by_cases h:0<=u;·simpa[A,dX,ip h,Rt.l] using p.cp
  simpa[A,dX,In h,Rt.n] using p.t
 let⟨W,hw,m⟩:=Zt r T q P S.T (Ln (Lm S.T.le zP)<|h.t H.1) (DY w.j).le s (AN u) U A e;refine⟨W.image<|dX u,by rwa[n3 _<|λi j h=>by unfold dX at h;omega],?_⟩;intro k l;obtain⟨n,h,rfl⟩:=mi.1 l;let⟨l,a,b,hc⟩:=m n h;let⟨hd,hf,hg⟩:dX u n∈FA (N*w.R)/\G.stt w.j<=(dX u n).natAbs/\|(dX u n:O)/w.R-u|<=t:=(by
  let r:0<(w.R:O):=xF r;let hh:=by exact_mod_cast b.t<|Y7 U r.le
  unfold dX;rw[FA,m9,f0,le_sub_iff_add_le,f7,LI r,DI r];split_ifs with h
  ·rw[bF h] at a b;refine⟨zX,zX,?_⟩;push_cast;grind
  rw[abs_of_neg<|ln h] at a b;refine⟨zX,zX,?_⟩;push_cast;grind);tauto:∃V:FS ZZ,PH.th L δ*t/8*w.R<=#V/\∀k∈V,k∈FA (N*w.R)/\G.stt w.j<=Int.natAbs k/\|(k:O)/w.R-u|<=t/\B.Se D (Z.pt i k))
lemma Sv.s (s:Sv P G F Y)(Z:B.Rt)(K N:N0){t}(T:0<t):∀ᶠ i in F,∀b:B.Inc,Ah (Y i) G K b->∀u:O,|u|+t<=N->∃V:FS ZZ,PH.th L δ*t/8*(Y i).R<=#V/\∀k∈V,k∈FA (N*(Y i).R)/\G.stt (Y i).j<=vS k/\|(k:O)/(Y i).R-u|<=t/\B.Se D (Z.pt b k):=by let h:=(dZ.cp s.t).mul_const (2*N:O);rw[tC] at h;let he:=S.T;exact f4 s.pos ((TA.cp s.l).ev<|ET<|8/t) (s.m.ev<|gm (zP:0<t/4)) (h.ev<|gm (zG:0<PH.th L δ*t/16)) λi r n H p=>λb q u U=>RE P.goo Z q r T U ((div_le_iff₀' T).1 n) ((DI (zG:0<((Y i).R:O))).1<|Ll H)<|Ll p
lemma Sv.r(s:Sv P G F Y)(Z:B.Rt)(K):∃J:N,∃c:O,0<c/\∀t:O,0<t->t<=1->∀ᶠ i in F,∀l∈(Y i).V G B K,∀x:O,|x|<=5->∃V:FS B.n,V⊆(Y i).tH J l/\c*t*(Y i).R<=#V/\∀p∈V,B.Se D p/\B.inc l p/\|((Y i).sit P p).1-x|<=t:=by
 let⟨C,T,j⟩:=s.c.UP;let⟨m,f,g⟩:=s.c.lo;let M:=‖P.A.toContinuousLinearMap‖*K;let hM:0<=M:=zR;let⟨N,n⟩:=eg<|(5+M)/m+1;let J:=Rt.Ey L a δ*N+K;let hθ:=S.T;refine⟨J,PH.th L δ/(4*(C+1))/8,zR,?_⟩;intro t E ht';let r:=t/(4*(C+1));let A:0<r:=zR;let hh:r*(4*(C+1))=t:=zP;let q:r*C<=t/4:=zD;let e:0<t/4:=zR;let I:0<N:=by exact_mod_cast(lt_trans (show 0<(5+M)/m+1 by positivity) n)
 filter_upwards[s.pos,s.Cls J e,s.M Z K N e,s.s Z K N A] with i X y z o;intro l hl x hx;obtain⟨b,rfl,a⟩:=Af.1 hl;let w:=Y i;let g0:=w.pos P b.1;let d:=P.p<|B.carrier b;let D:=s.c.b<|B.carrier b;let u:=(x-g0.1)/d;let⟨V,hcard,hV⟩:=o b a u (by apply Ln _ n.le;apply aA _ (by linarith[Mp A T]);unfold u;rw[av,af D];exact div_le_div₀ zR ((As _ _).t<|aA hx<|(LJ _).t<|rB X<|mN.1 a.2.1) f<|g _);let Jp(k)(h:k∈V):Z.pt b k∈w.l B J:=by let⟨S,Q,_⟩:=hV k h;let W:=Rt.trp Z P.goo (i:=b) (Mp I X) a.1 a.2.2 (ins.1 S) Q;apply mN.2;rw[AM,ma];exact mA W<|mN.1 a.2.1
 refine⟨V.image<|Z.pt b,?_,?_,?_⟩;·intro p t0;obtain⟨k,h,rfl⟩:=mi.1 t0;exact mT.2 ⟨Jp k h,b.2,Z.p b k⟩
 ·rw[n3 _<|show Ij<|Z.pt b from Z.J b];apply Ln _ hcard;unfold r;exact le_of_eq<|by ring
 intro p t0;obtain⟨k,h,rfl⟩:=mi.1 t0;let⟨H,Q,U,v⟩:=hV k h;refine⟨v,⟨b.2,Z.p b k⟩,?_⟩;let w1:=w.pos P<|Z.pt b k;let Y:=(k:O)/w.R;let B1:|w1.1-g0.1-Y*d|<=t/4:=(LJ _).t<|z b a k H Q;let B2:=y _<|Jp k h;rw[DQ] at B2;let B3:|(w.sit P<|Z.pt b k).1-w1.1|<=t/4:=(LJ _).t B2;let B4:|Y*d-(x-g0.1)|<=t/4:=by rw[<-Y8 (x-g0.1) D.a9,<-sub_mul,Am,af D];exact(Ml U (j _ a.1) D.le A.le).t q
 apply f0.2;constructor<;>linarith only[f0.1 B1,f0.1 B3,f0.1 B4,E]
end
def Bw (z:Pt):R:=z.1^2+z.2^2
def dU (m h:R):R:=h^2/(1+m^2)
def Nr (m h:R):R:=-(m*h)/(1+m^2)
def mg (L t:R):R:=16*(1+L^2)*t^2
lemma nq(z):‖z‖^2<=Bw z:=by
 rw[p6,na,na,Bw];rcases Lt _ |z.2|with h|h
 ·rw[max_eq_right h,sQ];exact La<|Sn _
 rw[mQ h,sQ];exact lH<|Sn _
lemma lL{z}{m h}(he:z.2=m*z.1+h):Bw z=dU m h+(1+m^2)*(z.1-Nr m h)^2:=let hp:0<1+m^2:=zR;by unfold Bw dU Nr;grind
abbrev Uw{z}{m h}e:=(by rw[lL e];bound:dU m h<=Bw z)
lemma Er{m h}(hr:dU m h<=2):|Nr m h|<=2:=let e:=lL (m:=m) rfl;let hh:Nr m h^2<=Bw (Nr m h,m*Nr m h+h):=lH<|Sn _;f0.2 ⟨zg,zg⟩
def rk A:=aP A 3
end Sw
namespace Slope
variable{T S σ:Type*}
def KL (rA:T->F3->S)(v:S->σ->R)b:=∀p:MR σ,p.totalDegree<=b->(∀i,qO (v i) p=0)->∀e t,qO (jn (v<|rA e 0) (v<|rA e 1) t) p=0
end RC.FR.Slope
section
open MvPolynomial
namespace RC.FR.Mt
variable{σ:Type*}
abbrev Pt:=R2
abbrev AS:=cC (c6 2) R
def Vu (p:AS)(z:Pt):R:=qO ![z.1,z.2] p
def V ρ:={z:Pt|0<ρ^2-z.1^2-z.2^2}
def j (ρ:R)(z:Pt):R:=xL 0<|ρ^2-z.1^2-z.2^2
def S (m:R)(p:AS):AS:=qY 0 p+C m*qY 1 p
def prj[FT σ](a:σ->R)(G:σ->AS):AS:=∑j,C (a j)*G j
lemma q[FT σ](a:σ->R)(G)(z:Pt):Vu (prj a G) z=∑j,a j*Vu (G j) z:=by simp[prj,Vu]
lemma YG(m)(p q):S m (p+q)=S m p+S m q:=by simp[S];ring
lemma DC(m c)(p):S m (C c*p)=C c*S m p:=by simp[S];ring
def line (m h:R):AS→+*RP:=qP Polynomial.C ![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C h]
lemma K(m h)(p)(x):(line m h p).eval x=Vu p (x,m*x+h):=by
 suffices hh:(o5 x).comp _=qO _ from xD hh p;apply ringHom_ext;·simp[line]
 ·simp[line]
lemma kE(m h)(p):(line m h p).derivative=line m h (S m p):=by induction p using qQ with
 |C a=>simp[λm c=>(by simp[S]:S m (C c)=0),line] |add p q hp hq=>simp_all[YG] |mul_X p i hp=>rw[cU,o6,hp,λm p q=>(by simp[S];ring:S m (p*q)=S m p*q+p*S m q),eZ,cU,cU];fin_cases i<;>simp[line,S]
lemma Yb(m h)(p)(k):o7^[k] (line m h p)=line m h ((S m)^[k] p):=by induction k with
 |zero=>rfl |succ k ih=>rw[Iy,ih,kE,Iy]
private lemma T{p:RP}{d:N}(h:o7^[d+1] p=0):p.natDegree<=d:=by induction d generalizing p with |zero=>aesop |succ d ih=>rw[iu] at h;have hh:=ih h;simp_all
lemma Ng{m}{p}{d}(h:(S m)^[d+1] p=0)(t):(line m t p).natDegree<=d:=T<|by rw[Yb,h,eW]
end RC.FR.Mt
end
namespace RC.FR.Slope
variable{T S σ:Type*}{s:T->F3->S}
abbrev D T S:=S⊕T×R
def eV{M:Type*}[j0 M][Module R M](a:T->F3->S)(f:S->M):D T S->M:=Sum.elim f<|λw=>f (a w.1 0)+w.2•(f (a w.1 1)-f (a w.1 0))
def Ex a x:=(eV a x:D T S->σ->R)
lemma z(f)(e)(t):eV s f (.inr (e,t))=f (s e 0)+t*(f (s e 1)-f (s e 0)):=rfl
def d (a:T->F3->S)(m:S->R)e t:=((t-m (a e 0))/(m (a e 1)-m (a e 0)):R)
def y (s:T->c6 3->S)(m:S->R)(e:T)(t:R):D T S:=.inr (e,d s m e t)
end RC.FR.Slope
namespace RC.FR.HP
open Mt MvPolynomial
variable{T s σ:Type*}[FT σ]
lemma t(l n z p):(S l)^[n] (C z*p)=C z*(S l)^[n] p:=by induction n with
 |zero=>rfl |succ n ih=>simp[Iy,ih,DC]
def Gf rA (Y:T->R2)(m h:s->R)(v:s->σ->R):=∀f g u,QS rA Y m f g u->∃G:σ->AS,(∀i,(S<|m i)^[3] (prj (v i) G)=0)/\∀i x,f i+g i*x+u i*x^2=Vu (prj (v i) G) (x,m i*x+h i)
end RC.FR.HP
end
section
open MvPolynomial
namespace RC.FR.Mt
open MeasureTheory
lemma v(p):CT<|Vu p:=by apply p.continuous_eval.cp<|?_;fun_prop
lemma m(r):CT<|j r:=by unfold j;fun_prop
lemma g(r):c3<|V r:=isOpen_lt Cc zW
end RC.FR.Mt
end
open MeasureTheory
namespace RC.FR.Z2
open Mt
open Sw (Of z w)
variable{C M:O}
def BD C (q:RP):=q.natDegree<=2/\∀j≤2,|q.coeff j|<=C
abbrev GM C:=↥(cB (0:F3->R) C)
def BD.p{q:RP}(h:BD C q):GM C:=⟨λj=>q.coeff j.1,by rw[Mb,dz];exact (ni<|(AN _).t<|h.2 0 zB).2<|λj=>h.2 _<|nL j.2⟩
def pv (v:GM C)(x:R):R:=∑j:F3,v.1 j*x^j.1
lemma BD.eval{q:RP}(Q:BD C q)(x):pv Q.p x=q.eval x:=by rw[o8<|uA.2 Q.1];tauto
lemma oa(C):CT<|λw:GM C×R=>pv w.1 w.2:=j1 _ λj _=>((nt j).cp<|continuous_subtype_val.cp g9).mul zW
def b (Ω:cz Pt)M:=∀z∈Ω,‖z‖<M
lemma h(r):b (V r)<||r|+1:=λz Z=>let⟨h1,h2⟩:|z.1|<=|r|/\|z.2|<=|r|:=(by change 0<r^2-z.1^2-z.2^2 at Z;rw[<-j2,<-j2];constructor<;>nlinarith);by grind[p6,na]
end Z2
namespace Z3
open Mt Z2
def F (m h:R):=h^2/(1+m^2)
def er (L t:R):=16*(1+L^2)*t^2
end Z3
namespace Sw
open Ay RD
variable{ι:Type*}
section
variable{F:dA ι}
section
variable{L a δ:O}
section
variable{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}
section
variable{d:N}{v:B.W d}{w:Vw}{J K:N}
structure Cu(P:B.Ph D)(G:Sh D.T) where
 K:N
 iE:rk P.A<=K
 ρ:R
 t:R
 c:R
 iP:0<ρ
 lo:1<=ρ^2
 UP:ρ^2<=2
 lnh:0<t
 iU:t<=1/2
 dny:0<c
 XH:mg L t<=1/2
 r:(1+L^2)*(2*mg L t)<=(sep L a/2)^2
namespace Cu
variable(A:Cu P G)
section
variable(w:Vw)
def q l:=dU (B.Sl l)<|w.off P l
def Da l:=(BN w G B A.K).filter<|B.inc l
def rv:=(w.V G B A.K).filter λl=>A.c*w.R<#(A.Da w l)
def ke:=(w.V G B A.K).filter λl=>q (P:=P) w l<A.ρ^2/\l∉A.rv w
def V:=(w.l B A.K).filter λp=>B.Se D p/\Bw (w.sit P p)<=A.ρ^2+mg L A.t/\∀r,B.rA p r∈A.ke w
variable{w}
lemma s{l}:l∈A.ke w↔l∈w.V G B A.K/\q (P:=P) w l<A.ρ^2/\l∉A.rv w:=mf
lemma Mv{l}:l∈A.rv w↔l∈w.V G B A.K/\A.c*w.R<#(A.Da w l):=mf
lemma T{p}:p∈A.V w↔p∈w.l B A.K/\B.Se D p/\Bw (w.sit P p)<=A.ρ^2+mg L A.t/\∀r,B.rA p r∈A.ke w:=mf
abbrev lV{l}(h:l∈A.ke w):=(MA.1 (A.s.1 h).1).1
lemma Vd(s:Sv P G F Y):Lf (λi=>(#(A.rv<|Y i):O)/(Y i).R) F<|Y5 0:=by
 let h:=((s.b A.K).cm 3).div_const A.c;rw[tB,zd] at h;apply Sq (.fa λ_=>zG) _ h;apply f1 s.pos;intro i H;let hc:=A.dny;let w:=Y i;let q:(#(A.rv w):O)*(A.c*w.R)<=3*(#(BN w G B A.K):O):=by rw[<-nm,<-sK];exact(ss<|λl L=>(A.Mv.1 L).2.le).t<|HN (BN w G B A.K) _
 field_simp;nlinarith
end
def l w (p:A.V w)r:=(⟨B.rA p.1 r,(A.T.1 p.2).2.2.2 r⟩:A.ke w)
def X w (p:A.V w):=w.sit P p.1
def m w (l:A.ke w):=B.Sl l.1
def h w (l:A.ke w):=w.off P l.1
def e w (v:B.W d)(l:A.ke w):=v l.1
lemma inc(w):Inc (A.l w) (A.X w) (A.m w)<|A.h w:=λp r=>w.m P<|B.iA p.1 r
lemma nD{p}(h:p∈A.V w):Bw (w.sit P p)<=3:=by grind[T,A.UP,A.XH]
lemma Mk{m h t:R}{z:Pt}(H:|m|<=L)(e:z.2=m*z.1+h)(X:|z.1-Nr m h|<=4*t):Bw z<=dU m h+mg L t:=by rw[lL e];apply add_le_add i9<|(Ml (aA LR<|j2.2<|H.t<|LA L) (j2.2<|X.t<|LA _) (Sn _) zG).tq<|by unfold mg;ring
lemma b{F:Fm}(P:Gh F L a){m u h g t Q:R}{z:Pt}(j:|m|<=L)(k:|u|<=L)(v:a<=|m-u|)(e:z.2=m*z.1+h)(c:z.2=u*z.1+g) (X:|z.1-Nr m h|<=4*t)(q:Bw z<=Q^2+mg L t)(H:1<=Q^2)(r:mg L t<=1/2)(s:(1+L^2)*(2*mg L t)<=(sep L a/2)^2):dU u g<=Q^2-mg L t:=by
 by_contra! H';let d:=P.e;let b (m h:R)(o:|m|<=L)(f:z.2=m*z.1+h)(p:Bw z<=dU m h+2*mg L t):|z.1-m*-z.2|<=sep L a/2:=by apply lQ _ zR;rw[sQ,show (z.1-m*-z.2)^2=(1+m^2)*(Bw z-dU m h) by unfold Bw dU;rw[f];field_simp;ring];exact (Ml (aA LR<|j2.2<|o.t<|LA L) zD (bR.2<|Uw f) zG).t s
 let V:=P.Lr v j (b _ _ j e<|(Mk j e X).t<|by linarith[show 0<=mg L t by unfold mg;positivity])<|b _ _ k c zD;rw[gy] at V;let V:=Uw c;unfold Bw at V;nlinarith[mn (AN z.1)<|AN z.2,sQ z.2,sQ z.1,AN z.1,AN z.2]
lemma gap{p:B.n}{i j}(u:Bw (w.sit P p)<=A.ρ^2+mg L A.t)(f:i≠j)(t:|(w.sit P p).1-Nr (B.Sl<|B.rA p i) (w.off P<|B.rA p i)|<=4*A.t):q (P:=P) w (B.rA p j)<=A.ρ^2-mg L A.t:=b (S.p 0) (B.sB _) (B.sB _) (P.bw.t p p f) (w.m P<|B.iA p i) (w.m P<|B.iA p j) t u A.lo A.XH A.r
def g w:=∀l:A.ke w,∀T:FS<|A.ke w,l∉T->(#T:R)<=A.c*w.R->∀x,|x-Nr (A.m w l) (A.h w l)|<=3*A.t->∃p:A.V w,∃r,A.l w p r=l/\|(A.X w p).1-x|<=A.t/\∀j,A.l w p j∉T
end Cu
set_option maxHeartbeats 600000 in
lemma Sv.V{Y}(s:Sv P G U Y)(Z:B.Rt)(K)(k:rk P.A<=K):∃A:Cu P G,A.K=K/\Uq λi=>A.g<|Y i:=by
 let⟨j,c,hc',V⟩:=s.r Z K;let M:Lf (λn=>mg L<|Dy n) aT<|Y5 0:=by simpa[mg] using ((s0 dZ 2).cm<|16*(1+L^2))
 let h:=(S.p 0).e;let⟨i,T,m,u⟩:=(((To.1 dZ).2 (1/2) zR).a4<|((To.1 M).2 (1/2) zR).a4<|(To.1<|(M.cm 2).cm<|1+L^2).2 ((sep L a/2)^2)<|by simp;positivity).ah;let t:=Dy i;let q:=DY i;let A:Cu P G:=⟨K,k,1,t,c*t/10,oP,zB,zA,q,T.le,zR,m.le,u.le⟩;refine⟨A,rfl,?_⟩;filter_upwards[s.pos,s.Cls j zL,V t q zD,(A.Vd s).ev<|gm A.dny] with i Z D S f;let w:=Y i;change 0<w.R at Z;change A.g w;let Q:(#(A.rv w):O)<=A.c*w.R:=(DI zR).1<|Ll f;intro l T N y x X;obtain⟨W,d,m⟩:=A.s.1 l.2;let u:=Er<|d.le.trans A.UP;change|x-Nr (B.Sl l.1) (w.off P l.1)|<=3*A.t at X;obtain⟨V,o,c₀,C⟩:=S _ W x (by rw[abs_le];constructor<;>linarith only[A.iU,abs_le.1 X,abs_le.1 u]);let c:10*A.c*w.R<=#V:=by change _*(c*t/10)*_<=_;linarith only[c₀]
 let R':=A.rv w∪T.image Subtype.val;have I:l.1∉R':=by simp[R',m,N]
 let F:=A.Da w l.1∪R'.biUnion λi=>V.filter<|B.inc i;have q:#F<=#(A.Da w l.1)+(#(A.rv w)+#T)*2:=by apply (card_union_le ..).t;apply NA;apply card_biUnion_le.trans;apply (ss<|λi h=>B.iC (l:=l.1) (k:=i) (by intro e;exact I<|e.symm▸h) _<|λp a=>⟨(C p (mf.1 a).1).2.1,(mf.1 a).2⟩).t;rw[sK,sE];exact nM _ ((card_union_le ..).t<|NA card_image_le _)
 obtain⟨p,hp⟩:=sdiff_nonempty_of_card_lt_card (show#F<#V by
  let G:=CL (α:=R)|>.mpr q;push_cast at G;let g:(#F:R)<#V:=by linarith only[c,G,y,Q,LN<|λf=>m<|A.Mv.2 ⟨W,f⟩,A.dny,cn (α:=O) #(A.rv w),show 0<A.c*w.R by have:=A.dny;positivity]
  exact_mod_cast g);let⟨v,f⟩:=Finset.mem_sdiff.1 hp;let⟨K,t,J⟩:=C p v;let H:Bw (w.sit P p)<=A.ρ^2+mg L A.t:=(Cu.Mk (B.sB _) (w.m P t)<|(Al _ x _).t<|(aA J X).tq zO).t<|aA d.le LR;let E:p∈w.l B A.K:=by let m:‖w.sit P p‖<=2:=lQ ((nq _).t<|by linarith only[H,A.UP,A.XH]) zA;let h:=D p (mT.1<|o v).1;apply mN.2;apply bx<|nM _ A.iE;apply sR Z;change dist (w.sit P p) (w.pos P p)<=1 at h;rw[dc,DQ] at h;exact(f7.1<|nn _ _).t<|(aA h m).t zA
 have b:¬B.ba G w.j p.1:=λa=>f<|mm _<|mf.2 ⟨mB.2 ⟨E,a⟩,t⟩;let V(i):B.rA p i∉R':=λa=>f<|Mu _<|mem_biUnion.2 ⟨_,a,mf.2 ⟨v,B.iA p i⟩⟩;obtain⟨r,z⟩:=t;refine⟨⟨p,A.T.2 ⟨E,K,H,λi=>?_⟩⟩,r,Subtype.ext z,J,λj h=>V j<|Mu _<|Mo Subtype.val h⟩;by_cases g:r=i;·rw[<-g,z];exact l.2
 refine A.s.2 ⟨MA.2 ⟨P.goo.s K _,(p,i),rfl,E,b⟩,?_,λh=>V _<|mm _ h⟩;exact (A.gap H g<|by rw[z];exact(Al _ x _).t<|(aA J X).tq zO).tl<|sub_lt_self _<|by have:=A.lnh;unfold mg;positivity
namespace Cu
variable(A:Cu P G)
def lT w:=BN w G B A.K∪(A.rv w).biUnion λl=>w.tH A.K l
lemma fj(w)(Z:B.Rt)(H:0<w.R):#(A.lT w)<=#(BN w G B A.K)+#(A.rv w)*((2*HU L A.K A.K+1)*w.R):=(m5 ..).t<|NA (nB.t<|by simpa using ss<|λl _=>UA (w:=w) Z l H A.K) _
lemma WS(s:Sv P G F Y)(Z:B.Rt):Lf (λi=>(#(A.lT<|Y i):O)/((Y i).R:O)^2) F<|Y5 0:=by let h:=(s.b A.K).add<|(A.Vd s).mul_const ((2*HU L A.K A.K+1:N):O);rw[tC,za] at h;apply Sq (.fa λ_=>zG) _ h;exact f1 s.pos λi H=>(DO (CL|>.mpr (A.fj _ Z H)) zB).tq zP
section
variable{p:B.n}(T:p∈w.l B A.K)(t:Bw (w.sit P p)<A.ρ^2)(s:p∉A.lT w)
include p T t s
abbrev kt r (j:B.lV D<|B.rA p r):=A.s.2 ⟨MA.2 ⟨j,(p,r),rfl,T,λh=>s<|mm _<|mB.2 ⟨T,h⟩⟩,(Uw<|w.m P<|B.iA p r).tl t,λh=>s (Mu _ (nC.2 ⟨_,h,mT.2 ⟨T,B.iA ..⟩⟩))⟩
abbrev Md h:=A.T.2 ⟨T,h,t.le.t<|lH<|by unfold mg;bound,λr=>A.kt T t s r<|P.goo.s h _⟩
end
abbrev Ke w (p:A.V w):=(A.T.1 p.2).2.1
abbrev Ud (s:A.g w)l:=show∃p r,A.l w p r=l by let⟨p,r,P,_⟩:=s l ∅ zB (by simp;have:=A.dny;positivity) (Nr (A.m w l)<|A.h w l) (by rw[sZ,Az];exact mn zB A.lnh.le);use p,r
end Cu
def bm{E}[j3 E]z r (x:E):=(xL 0<|r-vE x z:R)
lemma bZ{E}[j3 E](z:E){r}(h:0<r):0<bm z r z:=by simp[bm,h]
lemma bP{E}[j3 E]{z x:E}{r:R}:0<bm z r x↔vE x z<r:=by simp[bm]
lemma CB{E}[j3 E](z:E)(r:R):CT<|bm z r:=by unfold bm;fun_prop
abbrev Lv (B:RD S)D:={l:B.J//B.lV D l}
abbrev iD (B:RD S)D:={p:B.n//B.Se D p}
def vec D (v:B.W d)(l:Lv B D):=(v l.1:c6 d->R)
def Sl (B:RD S)D (l:Lv B D):=B.Sl l.1
def vR (P:B.Ph D)(p:iD B D)(r:F3):Lv B D:=⟨B.rA p.1 r,P.goo.s p.2 r⟩
def Vw.h (w:Vw)(P:B.Ph D)(l:Lv B D):=w.off P l.1
def Cu.Wn (A:Cu P G)(w:Vw):FS<|Lv B D:=n2 _<|A.ke w
lemma Cu.MW(A:Cu P G){l}:l∈A.Wn w↔l.1∈A.ke w:=nR
def Vw.b (w:Vw)(G:Sh D.T)(B:RD S)(K:N):FS<|Lv B D:=n2 _<|w.V G B K
lemma MP{l}:l∈w.b G B K↔l.1∈w.V G B K:=nR
end
namespace Z7
variable{d:N}
abbrev BM d:=c6 d->R
abbrev K d:=F3->BM d
def AD (x y:BM d):R:=∑j,x j*y j
lemma Ox(x y:BM d):AD x y=AD y x:=um rfl λ_ _=>mc ..
lemma V(x:BM d):0<=AD x x:=m3 λ_ _=>MN _
def Gt x y (w:K d):=∑r,AD (w r) x*AD (w r) y
lemma Zg(x y:BM d):CT<|Gt x y:=by unfold Gt AD;fun_prop
lemma l(x y:BM d)(w):Gt x y w=Gt y x w:=um rfl λ_ _=>mc ..
lemma Zf(x:BM d)(w):0<=Gt x x w:=m3 λ_ _=>MN _
lemma gT{x:BM d}{w}{r:F3}(h:AD (w r) x≠0):0<Gt x x w:=sum_pos' (λ_ _=>MN _) ⟨r,zP,i0.2 h⟩
end Z7
end
namespace Z7
variable{d:N}{s:Type*}
def m (S:N->FS s)(w:s->K d)x y n:=((∑p∈S n,Gt x y (w p))/(n:R)^2:R)
def t (T:c6 d->BM d)(x:BM d):BM d:=λj=>AD x<|T j
def q (w:K d):R:=∑r,AD (w r) (w r)
lemma b(w:K d):0<=q w:=m3 λ_ _=>V _
end Z7
end
namespace Z7
variable{d:N}{J:Type*}{S:N->FS J}
section
variable{w:J->K d}
section
variable{g:BM d->BM d->O}
lemma Qo(T)(C):∃M:R,0<=M/\∀w:K d,(∀r j,|w r j|<=C)->q (t T∘w)<=M:=let c (j:c6 d):=∑k,C*|T j k|;⟨∑_r:F3,∑j,c j*c j,m3 λ_ _=>m3 λ_ _=>MN _,λw hw=>(ss λr _=>ss λj _=>(by rw[<-sq,<-sq];let a:=f0.1 (show|AD (w r)<|T j|<=c j by exact(AA ..).t (ss λk _=>by rw[Am];bound));exact sq_le_sq' a.1 a.2))⟩
abbrev fB T{w:K d}{m}(h:∀j,DT m (λr=>w r j)=0):=(by
 intro j;let he:(λr=>t T (w r) j)=∑k,T j k•λr=>w r k:=by funext r;simp[t,AD,sE];grind
 simp_all:∀j,DT m (λr=>t T (w r) j)=0)
def Ip (S:N->FS J)(w:J->K d):Prop:=∀i j,Lf (λn=>(∑p∈S n,∑r,w p r i*w p r j)/(n:R)^2) aT<|Y5<|if i=j then(1:R) else 0
lemma r{α β g h}(s:FS α)(t:FS β)(u:FS g)(v:FS h)(f:α->β->g->h->R):∑a∈s,∑b∈t,∑i∈u,∑j∈v,f a b i j=∑i∈u,∑j∈v,∑a∈s,∑b∈t,f a b i j:=by rw[<-n4 s t,m7];refine um rfl λi _=>?_;rw[m7];exact um rfl λj _=>n4 s t<|λa b=>f a b i j
lemma Oz(H:∀x y,Lf (m S w x y) aT<|Y5<|g x y)(P:∀x,x≠0->0<g x x):∃T:c6 d->BM d,Ip S<|λp=>t T∘w p:=by
 let u (i:c6 d):BM d:=Pi.single i 1;let M:Matrix (c6 d) (c6 d) R:=λi j=>g (u i)<|u j;let f:=Matrix.toBilin' M;have F(x y):f x y=g x y:=by
  unfold f;rw[Matrix.toBilin'_apply];apply lU _<|H x y;let a:=tf lz λi _=>tf lz λj _=>(s3 (x i)<|H (u i)<|u j).mul_const<|y j;refine a.aK (.fa λn=>?_);have h(i)(x):AD x (u i)=x i:=by simp[AD,u,Pi.single_apply]
  simp only[m,Gt,h];simp only[AD,<-mD,vq,<-my,MS,Su];congr 1;rw[r];exact um rfl λp _=>um rfl λr _=>by rw[m7];simp[mc,Mc]
 let s:uU f:=⟨λx y=>by rw[F,F];exact lU (H x y)<|(H y x).aK (.fa λn=>by simp[m,l y x])⟩;let⟨e,E⟩:=LinearMap.BilinForm.exists_orthogonal_basis s;let b:=finCongr (show xo R (BM d)=d by simp[BM]).s;let c (i:c6 d):=t4<|g (e<|b i)<|e<|b i;let q:=λi=>(c i)⁻¹•e (b i);refine⟨q,λi j=>?_⟩;suffices g (q i) (q j)=if i=j then 1 else 0 by rw[<-this];exact H ..
 unfold q;rw[<-F,map_smul,map_smul,uT,sE,sE];split
 ·subst j;let hu:=P _<|e.ne_zero<|b i;unfold c;rw[F];grind
 ·rw[show f _ _=0 from E<|b.injective.ne ‹_›];ring
end
lemma M(x y:BM d):AD x y^2=∑i,∑j,x i*x j*(y i*y j):=by rw[AD,sq,Su];refine um rfl λi _=>?_;rw[MS];ring_nf
end
def c (w:K d)i j:=(∑r,w r i*w r j:R)
def FK (w:J->K d)(x:J×F3):=w x.1 x.2
def qM (w:J->K d)(V:FS J):=∑x∈V×ˢ lz,∑y∈V×ˢ lz,AD (FK w x) (FK w y)^2
lemma Vk(w:J->K d)(V):qM w V=∑i,∑j,(∑p∈V,c (w p) i j)^2:=by unfold qM;simp_rw[M];rw[r];refine um rfl λi _=>um rfl λj _=>?_;simp[sq,MS,nI,c,FK,mc]
variable{w:J->K d}
lemma Ip.T (H:Ip S w):Lf (λn=>(∑p∈S n,q (w p))/(n:R)^2) aT<|Y5 (d:R):=by let h:=tf lz λi _=>H i i;simp at h;refine h.aK (.fa λn=>?_);simp_rw[λ(w:K d)=>(by unfold q AD;rw[m7]:q w=∑j,∑r,w r j*w r j)];rw[m7,my]
abbrev Ip.g (H:Ip S w):=show Lf _ aT<|Y5 (d:R) by let h:=tf lz λi _=>tf lz λj _=>(H i j).pow 2;simp at h;exact h.aK (.fa λn=>(show qM w (S n)/((n:R)^2)^2=∑i,∑j,((∑p∈S n,c (w p) i j)/(n:R)^2)^2 from by simp[Vk,div_pow];simp[my]).s)
lemma Ip.enl(H:Ip S w){K}(k:0<K):Lf (λn=>qM w (S<|K*n)/((n:R)^2)^2) aT<|Y5<|(K:R)^4*d:=let t:Lf (λn:N=>K*n) aT aT:=r7 (λn=>np _ k) r6;((H.g.cp t).cm _).aK (.fa λn=>by dsimp[Cy];rw[CM];field_simp)
lemma Ip.l[b6 J](H:Ip S w){V:N->FS J}(hv:∀n,V n⊆S n)(l:Lf (λn=>(#(S n\V n):R)/(n:R)^2) U<|Y5 0){M}(m:∀p,q (w p)<=M):Lf (λn=>(∑p∈V n,q (w p))/(n:R)^2) U<|Y5 (d:R):=by
 let h:Lf (λn=>(∑p∈S n\V n,q (w p))/n^2) U<|Y5 0:=let u:=l.mul_const M;by rw[tC] at u;apply SQ (λn=>dN (m3 λ_ _=>b _)<|Sn _) _ u;intro n;rw[vq];apply DO _<|Sn _;simpa using ss<|λp _=>m p
 let e:=(H.T.a1 UL).bo h;rw[Sz] at e;simp_all[Sd,iy]
end Z7
end
namespace Z7
variable{S J:Type*}
section
variable[b6 J]{d:N}
def Gn (V T:FS S)(a:S->F3->J)u:=∀p∈V,∀r,u<=(#(T.filter λx=>a x r=a p r):R)
def fld (a:S->F3->J)(v:J->BM d)(p:S):K d:=v∘a p
end
variable{d:N}{m:F3->R}{w:K d}{a L:R}
lemma Pp(h:∀j,DT m (λr=>w r j)=0)(x):(m 1-m 2)*AD (w 0) x+(m 2-m 0)*AD (w 1) x+(m 0-m 1)*AD (w 2) x=0:=by simp[AD,MS,<-Sa];apply me;intro j _;grind[h j,dT]
open Z3 (bz trn)
lemma Kd{m:F3->R}{w:K d}(l:0<L)(A:0<a)(h:∀j,|m j|<=L)(g:∀i j,i≠j->a<=|m i-m j|)(d:∀j,DT m (λr=>w r j)=0):∃r s,r≠s/\(a*q w)^2<=(12*L)^2*AD (w r) (w s)^2:=let⟨r,_,t⟩:=lF lz (λr=>AD (w r)<|w r) ly;let⟨s,j,T⟩:=bz l A (V _) h g (show DT m (λi=>AD (w i)<|w r)=0 from Pp d _) r<|LA _;by
 rw[trn,DI zR,Ox<|w s] at T;have e:q w<=3*AD (w r) (w r):=by simpa[q] using ss t
 refine⟨r,s,j,?_⟩;rw[<-sQ<|AD (w r) _,<-mw];apply pW<|mn A.le<|b _;linarith[Y6 e A.le]
end Z7
section
variable{F:dA ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}
def Fu (B:RD S)D n:=((Vw.mk (0,0) n 0).l B 1).filter<|B.Se D
lemma mH{n}{p}:p∈Fu B D n↔p.1∈Y9 0 n/\B.Se D p:=by simp only[Fu,mf,mN,om];rfl
variable{P:B.Ph D}{d:N}{v:B.W d}{w:Vw}{J K:N}
lemma Zh(h:B.Msrd D v)(f)(F:CT f):∃Q:R,Lf (λn=>(∑p∈Fu B D n,f (v∘B.rA p))/(n:R)^2) aT (Y5 Q)/\((∀x,0<=f x)->(∃p,B.Se D p/\0<f (v∘B.rA p))->0<Q):=by
 let⟨C,P,q⟩:=h.Bd;let⟨c,H,U⟩:=h.m (λx:Bu d=>f<|λr=>(x r).1) zW;let⟨M,m⟩:=(iB (0:F3->c6 d->R) C).exists_bound_of_continuousOn F.continuousOn;let b (p:Idx):|B.kV D v f p|<=xL 0 M:=by
  unfold kV cls;split
  ·dsimp only;split
   ·apply Ln _<|lr _ M;apply m;rw[Mb,dz];exact(ni zG).2 λr=>(ni zG).2<|q _
   simp
  simp
 refine⟨4*c,(bL b H.1).aK ?_,?_⟩
 ·refine .fa λn=>?_;dsimp only[Fu];rw[sF,nU,om];rfl
 rintro p⟨x,X,u⟩;exact Mp zA<|U (λ_=>p _) x X u
namespace Z7
lemma bH{V:FS B.n}{n}(h:0<n)(v:V⊆Fu B D n):(#V:R)<=9*(n:R)^2:=by
 let h1:(1:R)<=n:=zG;let h2:(#V:R)<=(2*(n:R)+1)^2:=by exact_mod_cast(by rw[<-rx 0];exact cO _ (λp P=>(mH.1<|v P).1) zB)
 nlinarith
lemma sc{V T:FS B.n}{c n}(u:0<c)(H:0<n)(P:(#V:R)<=9*n^2)(h:Gn V T B.rA<|c*n)(r:B.RR D v)(b:∀p∈V,B.Se D p)(E):c^2*a^2*((∑p∈V,q (fld B.rA (t E∘v) p))/n^2)^2<=2592*L^2*(qM (fld B.rA<|t E∘v) T/(n^2)^2):=by
 let w:=fld B.rA<|t E∘v;let X:=T×ˢ (lz:FS F3);let i (x:B.n×F3):=B.rA x.1 x.2;let K p (z:(B.n×F3)×B.n×F3):=i z.1≠i z.2/\B.inc (i z.1) p/\B.inc (i z.2) p;let F (z:(B.n×F3)×B.n×F3):=AD (FK w z.1) (FK w z.2)^2;let U (p)(e:p∈V):(c*n)^2*(a*q (w p))^2<=(12*L)^2*∑z∈X×ˢ X,if K p z then F z else 0:=by
  let⟨k,s,j,C⟩:=Kd (w:=w p) (m:=B.Sl∘B.rA p) (S.p 0).V (S.p 0).pos (λj=>B.sB _) (λj l h=>B.JX h) (by solve_by_elim[fB]);let J l:=X.filter λx=>i x=B.rA p l;let A (l):c*n<=(#(J l):R):=(h p e l).t<|CL.2<|cO (λx=>(x,l)) (λx h=>by simpa[J,i,X] using h)<|λx _ y _ h=>cA pY h;let M:J k×ˢ J s⊆(X×ˢ X).filter (K p):=by
   intro z Z;obtain⟨⟨x,g⟩,⟨y,h⟩⟩:=show (z.1∈X/\i z.1=B.rA p k)/\z.2∈X/\i z.2=B.rA p s by simpa[J] using Z
   exact mf.2 ⟨mP.2 ⟨x,y⟩,by unfold K;rw[g,h];exact⟨(B.RJ p).ne j,⟨_,rfl⟩,⟨_,rfl⟩⟩⟩
  apply(Y6 C<|Sn _).t;rw[Mc,<-sF];apply Y6 _<|Sn _;apply Ln _<|SO M λ_ _ _=>Sn _;rw[show∑z∈J k×ˢ J s,F z=∑_z∈J k×ˢ J s,AD (w p k) (w p s)^2 by refine um rfl λz hz=>?_;simp[J,i] at hz;simp[F,FK,w,fld,hz],sK,nm,Pr,CM,sq];exact Y7 (Ml (A _) (A _) zR<|cn _)<|Sn _
 let W:(c*n)^2*∑p∈V,(a*q (w p))^2<=(12*L)^2*(2*qM w T):=by
  rw[MS];apply (ss U).t;rw[<-MS,m7];apply Y6 _<|Sn _;change _<=2*∑x∈X,∑y∈X,F (x,y);rw[<-nI X X F,MS];refine ss λz _=>?_;rw[<-sF,sK,nm];apply Y7 _<|Sn _;by_cases n:i z.1=i z.2;·simp[K,n]
  exact_mod_cast B.iC n (V.filter λp=>K p z) λp h=>(mf.1 h).2.2
 have C:=Y6 (sq_sum_le_card_mul_sum_sq (s:=V) (f:=λp=>a*q (w p)))<|Sn<|c*n;rw[<-MS,Mc] at C;let ht:0<=qM w T:=by unfold qM;positivity
 let Z:=C.t<|Ml P W zR zR;change c^2*a^2*((∑p∈V,q (w p))/n^2)^2<=2592*L^2*(qM w T/(n^2)^2);field_simp;apply LO _<|So H;linarith
end Z7
end
variable{L a I:O}{S:PH L a I}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{d:N}{v:B.W d}{w:Vw}{J K:N}
namespace Z7
lemma W{c}(j:0<K)(J:0<c)(h:B.GD D)(k:B.Msrd D v)(r:B.RR D v)(s:B.pN D v){V:N->FS B.n}(H:∀n,V n⊆Fu B D n)(P:Lf (λn=>(#(Fu B D n\V n):R)/(n:R)^2) U<|Y5 0)(z:∀ᶠ n in U,Gn (V n) (Fu B D<|K*n) B.rA<|c*n):(d:R)<=2592*L^2*(K:R)^4/(c^2*a^2):=by
 obtain⟨T,t⟩:=by choose g hg hp using λx y:BM d=>Zh k (Gt x y)<|Zg x y;exact Oz hg<|λx X=>hp x x (Zf x)<|let⟨Z⟩:=h.r;by by_contra! h';apply X;apply s;intro l q;let⟨p,b,e⟩:=Z.x h q;by_contra Q;exact(gT<|by rwa[Cy,e]).neG<|h' p b
 let⟨C,_,A⟩:=k.Bd;let⟨M,_,m⟩:=Qo T C;let E (p:B.n):=m (v∘B.rA p) (λ_ _=>A ..);let f:=(S.p 0).pos;let F:=((t.l H P E).pow 2).cm<|c^2*a^2;let e:=lO F (((t.enl j).a1 UL).cm<|2592*L^2)<|f2 z ((Eg 0).fm UL) λn Q U=>sc J zR (bH U<|H n) Q r (λp hp=>(mH.1<|H n hp).2) T;rw[LI zG];rcases uj d with W|W
 ·rw[W,Cz,tC];positivity
 ·apply LO _ (uw.2 W:0<(d:R));grind
end Z7
lemma u(G:Sh D.T):∃P:N0,∀{B:RD S}{d:N0},B.Rh G->∀v:B.W d,B.Msrd D v->B.RR D v->B.pN D v->d<=P:=by
 let K:=Rt.Ey L a I+1;let c:=PH.th L I*1/8;let T:=S.T;have k:0<K:=uP _;obtain⟨N,n⟩:=eg<|2592*L^2*(K:R)^4/(c^2*a^2);refine⟨N,?_⟩;intro B d b v H r g;let⟨P,F,_⟩:=b.p;let⟨z,s⟩:=Zw b F;let⟨Z⟩:=b.goo.r;let V n:=Fu B D n\BN ⟨(0,0),n,z n⟩ G B 1;apply CL (α:=R)|>.1;apply Ln _ n.le;apply Z7.W (c:=c) (V:=V) k zR b.goo H r g<|λ_=>sdiff_subset;·exact Sq (.fa λ_=>zR) (.fa λn=>DO (CL.2<|Cl zP)<|Sn _)<|s.b 1
 filter_upwards[s.pos,s.s Z 1 1 zL] with n a h;intro p t r;let⟨l,e⟩:=n1.1 t;let⟨j,u⟩:=mH.1 l;let w:=Vw.mk (0,0) n<|z n;have f:Ah w G 1 (p,r):=⟨b.goo.s u _,(mf.1 l).1,λh=>e<|mB.2 ⟨(mf.1 l).1,h⟩⟩;let⟨W,C,E⟩:=h _ f 0 zA;apply C.t;rw[<-n3 W<|Z.J (p,r)];apply CL.2;apply Cl;intro b' J;obtain⟨k,w,rfl⟩:=mi.1 J;obtain⟨w,T,_,H⟩:=E k w;rw[om] at w;exact mf.2 ⟨mH.2 ⟨by unfold K;rw[AM,om];exact mA (Rt.trp Z b.goo (i:=(p,r)) a f.1 f.2.2 (ins.1 w) T) j,H⟩,Z.p _ _⟩
end Sw
section
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{q:N->Idx}
open PH.Z1
variable{d:N}{v:B.W d}
lemma Wj(G:Sh D.T):∃d:N,∃B:RD S,∃v:B.W d,iT G B v/\B.eU D v:=by
 let⟨m,M⟩:=Sw.u G;let A:=λn=>∃B:RD S,∃v:B.W n,iT G B v;let hmax{n}(h:A n):n<=m:=by let⟨_,v,H⟩:=h;exact M H.t.rh v H.md H.c H.spn
 let⟨B,b⟩:∃B:RD S,iT G B B.KP:=(by
  let⟨B,h⟩:=Zi G;let V:N->B.Hc 1:=λ_ p i=>B.KP<|B.rA p i;let⟨E,e,m⟩:=(show∃E,Wi.Pu 1 E/\∀n,∀p∈E n,ob S.pl B.root D.K p by
   let⟨c,C,m⟩:=h.rh.dny;refine⟨λn=>Vo (ob S.pl B.root D.K) n,⟨.fa λn=>?_,c/2,Hp C,?_⟩,λ_ _ P=>(mf.1 P).2⟩
   ·rw[om];exact λ_ P=>(mf.1 P).1
   ·filter_upwards[(Rm.V m.1<|Hp C).fm UL] with n u;exact (Y7 zP<|Sn _).t u.1);let a:=(S.p 0).V;let⟨r,⟨t,q⟩,P,Q⟩:=e.Slc<|(h.t 1).and<|h.rh.goo.o (V:=V) 1 a (.fa λn p i _=>B.sB<|B.rA p i);let⟨b,H⟩:=t P<|Q.m λn=>m n _;refine⟨b,H.V,H.md (λp i _=>g7.2 λ_=>H.J p i) P q ⟨L,a,λl _=>b.sB l⟩,λp _ _=>rI.1 (el b.rA b.Sl) p,?_,⟨0,λ_ _=>rfl⟩⟩;intro q h;funext j;rw[Subsingleton.elim j 0];change q 0=0;let m:=λi=>b.Sl<|b.rA b.center i;have e (i):m i*q 0=0:=by simpa[KP,m] using(h _<|H.V.rh.goo.s H.V.Se i)
  have u:m 0≠m 1:=nZ.1<|gU.1<|(S.p 0).pos.te<|b.JX (i:=(b.center,0)) (j:=(b.center,1)) zB;exact((mul_eq_mul_right_iff).1<|(e 0).t (e 1).s).au u);let q:A 1:=⟨B,_,b⟩;let V:=(k8<|m+1).filter A;let p (n):n∈V↔A n:=zP;let d:=V.max' ⟨1,(p _).2 q⟩;let⟨B,v,h⟩:=(p d).1 (Finset.max'_mem ..);exact⟨d,B,v,h,by
  intro K k;let⟨M,_,A⟩:=h.md.Bd;let W:=max K M;let⟨C,c,Q⟩:∃C:R,0<C/\∀θ:Fin d->R,(∀l,B.lV D l->|∑j,v l j*θ j|<=W)->∀j,|θ j|<=C:=(by
   let f:(c6 d->R)→ₗ[R] Sw.Lv B D->R:=uB λl=>∑j,v l.1 j•uW j;let e (x)(l:Sw.Lv B D):f x l=∑j,v l.1 j*x j:=by simp[f]
   let T:IsClosedEmbedding f:=uV<|eq_bot_iff.2<|λx X=>h.spn x<|λl p=>(e x ⟨l,p⟩).s.t<|cF (uQ.1 X) _;obtain⟨C,c,t⟩:=(T.isCompact_preimage<|isCompact_univ_pi (s:=λ_=>qJ (-W) W)<|λ_=>w3).isBounded.exists_pos_norm_le;refine⟨C,c,λx a j=>(j4 x j).t<|t x<|λl _=>by rw[e];exact f0.1<|a _ l.2⟩);refine⟨C,c,?_⟩;intro J z Z g t H e;by_contra F;exact(λe=>(uz d).neG<|nK _ _<|(p _).2 e)<|h.V k A Q Z g e F⟩
end RD
namespace Z3
open Mt Z2
variable{T:Type*}[FT T] in
abbrev M (T:Type*):=T->RP
section
variable{K E σ:Type*}
section
variable[FT σ]{m h:E->O}{v:E->σ->O}{a:K->F3->E}{X:K->R2}{d:N}
lemma P(b:σ->R):prj b 0=0:=by simp[prj]
lemma rj(b:σ->R)(G H):prj b (G+H)=prj b G+prj b H:=by simp[prj,Ma,Sa]
lemma Rj(b:σ->R)(z:R)(G):prj b (z•G)=MvPolynomial.C z*prj b G:=by simp[prj,<-qZ,MS];grind
lemma r(l)(n):(S l)^[n] 0=0:=by induction n with
 |zero=>rfl |succ n ih=>simp[S,ih]
lemma jK(l)(n)(p q):(S l)^[n] (p+q)=(S l)^[n] p+(S l)^[n] q:=by induction n with |zero=>rfl |succ n ih=>simp[Iy,ih,YG]
def t (m h:E->R)(v:E->σ->R):c7 R<|M E where
 carrier:={q|∃G:σ->AS,(∀i,(S<|m i)^[3] (prj (v i) G)=0)/\∀i,line (m i) (h i) (prj (v i) G)=q i};zero_mem':=⟨0,by simp[P,r]⟩
 add_mem':=by
  intro p q⟨G,j,u⟩⟨H,J,l⟩;refine⟨G+H,?_,?_⟩;·intro i;rw[rj,jK,j i,J i,b7]
  ·intro i;simp[rj,eZ,u,l]
 smul_mem':=by
  intro z p⟨G,j,u⟩;refine⟨z•G,?_,?_⟩;·intro i;rw[Rj,HP.t,j i,tB]
  ·intro i;rw[Rj,cU,u];simp[line,o9,tS]
lemma ID{p}(P:p∈t m h v)(i):(p i).natDegree<=2:=by let⟨G,D,e⟩:=P;rw[<-e];exact Ng zP _
def Vad a (X:K->R2)m (q:M E):=KU a m λe r=>(q<|a e r).eval (X e).1
lemma Vad.u{p q}(P:Vad a X m p)(Q:Vad a X m q):Vad a X m<|p-q:=λe=>by dsimp only;rw[show(λr=>((p-q) _).eval _)=(λr=>(p<|a e r).eval (X e).1)-λr=>(q<|a e r).eval (X e).1 by funext r;simp,Ms,P e,Q e,Sz]
def l (f g:R):RP:=Polynomial.C f+Polynomial.C g*Polynomial.X
def qd (f g k:R):RP:=l f g+Polynomial.C k*Polynomial.X^2
lemma Dg(f g):(l f g).natDegree<=1:=(pa ..).t<|zP
lemma i(f g x):(l f g).eval x=f+g*x:=by simp[l]
lemma YB(f g k x):(qd f g k).eval x=f+g*x+k*x^2:=by simp[qd,i]
variable[FT E]
def MV (q:M E):Prop:=∃i,∃j:F3,|(q i).coeff j.1|=1
lemma Oz{q:M E}(d:∀i,(q i).natDegree<=2)(Q:q≠0):∃z:R,(∀i,BD 1<|(z•q) i)/\MV (z•q):=let⟨i,h⟩:=vU.1 Q;let f:E×F3->R:=λw=>|(q w.1).coeff w.2.1|;let j:F3:=⟨(q i).natDegree,zP⟩;let p:0<f (i,j):=gU.2<|oU.2 h;let⟨w,_,W⟩:=(lz:FS _).aq f ⟨(i,j),nE _⟩;let s:=p.te<|W _<|nE _;⟨(f w)⁻¹,λl=>⟨(pc ..).t<|d l,λk hk=>by rw[tS,pb,sE,Am,af<|b3.2 s,b2 s,mo];exact W (l,⟨k,zX⟩)<|nE _⟩,w.1,w.2,by rw[tS,pb,sE,Am,af<|b3.2 s];grind⟩
end
def d (c:GM 1):RP:=∑j:F3,Polynomial.C (c.1 j)*Polynomial.X^j.1
lemma B(c)(x):(d c).eval x=pv c x:=by simp[d,pv,oO]
def Bf t b:=∀p:RP,BD 1 p->∀j:F3,|p.coeff j.1|=1->∀x y z:O,|x|<=2->|y|<=2->|z|<=2->t<=y-x->t<=z-y->b<=|p.eval x|\/b<=|p.eval y|\/b<=|p.eval z|
lemma T{t:R}(H:0<t):∃b:R,0<b/\Bf t b:=⟨t^2/200,zR,λp d j J x y z X Y Z u v=>by
 by_contra! h;have w (a:R):p.eval a=p.coeff 0+a*(p.coeff 1+p.coeff 2*a):=by rw[o8<|show p.natDegree<3 from uA.2 d.1];simp[m2];ring
 have q x y (m:t<=y-x)(l:|p.eval x|<t^2/200)(r:|p.eval y|<t^2/200):|p.coeff 1+p.coeff 2*(x+y)|<t/100:=by apply j5 _ H.le;apply (Y6 m<|AN _).tl;rw[<-af<|H.te m,<-Am,show (p.coeff 1+p.coeff 2*(x+y))*(y-x)=p.eval y-p.eval x by rw[w,w];ring];apply (As ..).tl;nlinarith
 have a:=q _ _ u h.1 h.2.1;have b:=q _ _ v h.2.1 h.2.2;have C:|p.coeff 2|<1/100:=by apply j5 _ (show 0<=z-x by linarith);rw[<-af<|show 0<z-x by linarith,<-Am,show p.coeff 2*(z-x)=p.coeff 1+p.coeff 2*(y+z)-(p.coeff 1+p.coeff 2*(x+y)) by ring];apply (As ..).tl;linarith[LA<|z-x]
 rw[f0] at X Y Z;rw[i2] at C a;have D:|p.coeff 1|<1/10:=by rw[i2];constructor<;>nlinarith
 have F:=h.1;rw[w,i2] at F;rw[i2] at D;have m:t<=2:=zD;fin_cases j<;>simp at J<;>rw[abs_eq zo] at J<;>rcases J with A|A<;>nlinarith[Y7 C.1.le<|Sn x,Y7 C.2.le<|Sn x]⟩
lemma v(L){t}(ht:0<t):0<er L t:=by unfold er;positivity
end
variable{T:Type*}{q:M T}{b:O} in
def CE (q:M T)b i:=∃x:O,|x|<=2/\b<=|(q i).eval x|
variable{T σ:Type*}[FT σ]{I:FS T}
def e (I:FS T)(q:I->RP)i:=if hi:i∈I then q ⟨i,hi⟩ else 0
lemma x(q)(i):e I q i.1=q i:=by simp[e]
end Z3
end
namespace Sw
open Ay RD
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{d:N}{v:B.W d}{w:Vw}{J K:N}
namespace Cu
variable(A:Cu P G){k:N}
set_option maxHeartbeats 600000 in
open Z3 Z2 in
lemma Ou{b:R}{q:M<|A.ke w}(H:A.g w)(c:0<b)(d:Bf A.t b)(Q:Vad (A.l w) (A.X w) (A.m w) q)(v:∀i,BD 1<|q i)(u:MV q):∃S:FS<|A.ke w,A.c*w.R<=(#S:R)/\∀i∈S,F (A.m w i) (A.h w i)<=A.ρ^2-er L A.t/\CE q (trn L a b) i:=by
 let⟨i,j,J⟩:=u;let f:=Nr (A.m w i)<|A.h w i;let T:=lz.filter λk=>i≠k/\F (A.m w k) (A.h w k)<=A.ρ^2-er L A.t/\CE q (trn L a b) k;refine⟨T,?_,λk K=>(mf.1 K).2.2⟩;by_contra! h;let l x (m:|x-f|<=3*A.t):∃y,|y|<=2/\|y-x|<=A.t/\|(q i).eval y|<b:=by
  obtain⟨p,r,e,X,t⟩:=H i T (by simp[T]) h.le x m;let y:=(A.X w p).1;have C:|y|<=2:=by apply lQ _ zB;rw[sQ];let h:=A.nD p.2;change (A.X w p).1^2+(A.X w p).2^2<=3 at h;unfold y;nlinarith[Sn (A.X w p).2]
  refine⟨y,C,X,?_⟩;by_contra! v;rw[<-e] at v;let⟨s,h,g⟩:=bz (zL.te (S.p 0).k) (S.p 0).pos c.le (u:=A.m w∘A.l w p) (w:=λr=>(q<|A.l w p r).eval y) (λj=>B.sB _) (λi j=>P.bw.t p.1 p.1) (Q p) r v;apply t s;refine mf.2 ⟨nE _,?_,A.gap (A.T.1 p.2).2.2.1 h ?_,y,C,g⟩;·rw[<-e];exact λq=>h<|P.bw.l p.1<|by change A.m w (A.l w p r)=A.m w (A.l w p s);exact (cA (A.m w) q)
  change|y-Nr (A.m w<|A.l w p r) (A.h w<|A.l w p r)|<=_;rw[e];exact (Al _ x f).t<|(aA X m).tq zO
 let g:=A.lnh;let⟨x,X,m,u⟩:=l (f-3*A.t) zP;let⟨y,Y,U,hv⟩:=l f zP;let⟨z,Z,W,hw⟩:=l (f+3*A.t) zP;rw[f0] at m U W;exact (d _ (v i) j J x y z X Y Z zD zD).bD u.neG zP
def Kc w (p:A.V w)r:=(vR P ⟨p.1,A.Ke w p⟩ r:Lv B D)
def Pa w (v:B.W d):=¬HP.Gf (A.l w) (A.X w) (A.m w) (A.h w) (A.e w v)
lemma Pf(w)(V:B.RR D v)(j):(λl=>A.e w v l j)∈dw (A.l w) (A.m w):=λp=>V p.1 (A.Ke w p) j
end Cu
end
variable{o:Type*}
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{w:Vw}
def bV (ν:N->N)(n:N):Vw:=⟨0,n,ν n⟩
def WT (P:B.Ph D)(w:Vw)(h:0<P.s w.q w.R)(u:P.h w.q=0):Bp S B.rA (w.sit P) B.Sl where
 b n:=P.bw.b n*P.s w.q w.R;j n:=Mp (P.bw.j n) h;V:=xS<|P.bw.V.mul_const<|P.s w.q w.R
 org:=P.bw.org;z:=P.bw.z;i:=P.bw.i;sit:=P.bw.sit;JT:=P.bw.JT;JS:=P.bw.JS;tH:=P.bw.tH;loc p:=by rw[Vw.sit,Ph.o,u,Sz];exact ((P.bw.loc p).const_smul _).aK (.fa λn=>by ext<;>simp only[My,p4,p3,sE,<-jt,div_div])
 Sl:=P.bw.Sl
namespace Cu
variable(A:Cu P G)
def bw (w:Vw)(h:0<P.s w.q w.R)(j:P.h w.q=0):Bp S (A.l w) (A.X w)<|A.m w:=(WT P w h j).r (w2 _) (w2 _) (A.l w)<|λ_ _=>rfl
end Cu
open Mt
lemma WO{r}{z:Pt}(Z:z∉V r):j r z=0:=mQ<|LN Z
def sg ρ (q:RP)(z:Pt):=t4 (j ρ z)*q.eval z.1
abbrev gf{r}{z}q Z:=(by rw[sg,WO Z,t7,tC]:sg r q z=0)
def AK ρ (b:Z2.GM 1)(z:Pt):=t4 (j ρ z)*Z2.pv b z.1
lemma PQ(r){q:RP}(h:Z2.BD 1 q):AK r h.p=sg r q:=by grind[AK,h.eval,sg]
lemma CK(r):CT<|uy<|AK r:=((m r).cp g8).sqrt.mul<|(Z2.oa 1).cp (f:=λz:Z2.GM 1×Pt=>(z.1,z.2.1)) zW
lemma i(r)(b):Of (AK r b)<||r|+1:=λz Z=>λz Z=>by rw[AK,WO Z,t7,tC] z λH=>((Z2.h r) z H).neG Z
lemma Zu(r):∃C:R,0<C/\∀q:RP,Z2.BD 1 q->∀z,|sg r q z|<=C:=by
 let⟨C,c⟩:=(j6|>.prod (iB (0:Pt)<||r|+1)).exists_bound_of_continuousOn (CK r).continuousOn;use xL 1 C,zB,λq h z=>?_;rw[<-PQ _ h];rcases Lt ‖z‖<||r|+1 with Z|Z;·exact(c (h.p,z) ⟨zB,by rwa[Mb,dz]⟩).t zG
 simp[i _ _ _ Z]
end
open Mt in
lemma Qq(r){E}(e:0<E):∃p:R,0<p/\∀q:RP,Z2.BD 1 q->∀x y,vE x y<=p->|sg r q x-sg r q y|<=E:=by let⟨D,H,d⟩:=Metric.uniformContinuous_iff.1 (by apply HasCompactSupport.uniformContinuous_of_continuous _<|CK r;exact HasCompactSupport.of_support_subset_isCompact (j6 (X:=Z2.GM 1)|>.prod (iB (0:Pt)<||r|+1))<|λw W=>⟨zP,by rw[Mb,dz];exact LN λh=>W<|(i r) _ _ zG⟩:UniformContinuous<|uy<|AK r) E e;use D/2,zG,λq h x y hxy=>?_;rw[<-PQ _ h];exact(d (a:=(h.p,x)) (b:=(h.p,y))<|by grind[pR,dist_self]).le
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{d:N}{v:B.W d}
variable{T:N->N}{Q:N->Lv B D->RP}
namespace Cu
variable(A:Cu P G)
def fld T (Q:N->Lv B D->RP)n p r:=(if h:B.lV D<|B.rA p r then sg A.ρ (Q n ⟨_,h⟩)<|(bV T n).sit P p else 0:R)
abbrev FL{n}{p}{r}(l:B.lV D _):=show A.fld T Q n p r=_ from Df l
end Cu
lemma kD(P:B.Ph D)(n:N){p q}{t}(h:p∈Y9 q t):vE (P.r 0 n p) (P.r 0 n q)<=‖P.A.toContinuousLinearMap‖*t/n:=by rw[DQ,Ph.r,Ph.r,<-Ss,<-Ms,<-iX,Sb,Ns,na,bF zG,<-jt];exact DO ((P.A.toContinuousLinearMap.le_opNorm _).t<|Y6 (iL.2 h)<|Nn _)<|cn _
lemma Ni{J}{u w}(H:Ny J u)(h:Uq λn=>∀q∈Y9 0<|J*n,u n q->w n q):Ny J w:=λe E=>f2 (H e E) h λn p hw=>oL (CL.2<|Cl zP) p
abbrev nT{J}{u:Τ->Prop}(h:∀t,Ny J<|λn q=>u (t,n,q)):=eT.2 λe E=>.fa λt=>h t e E
variable{J:N}{Q:N->Lv B D->RP}
def vD (W:N->FS B.n)t n q:=∀p:B.n,p.1∈Y9 q t->p∉W n
lemma aN{W:N->FS B.n}(h:Lf (λn=>(#(W n):R)/(n:R)^2) U<|Y5 0)(J t):Ny J<|vD W t:=by let H:=h.mul_const (((2*t+1)^2:N):R);rw[tC] at H;exact λe E=>f2 (H.ev<|gm E) ((Eg 0).fm UL)<|λn P hr=>by rw[vq,<-CM,Di zG] at P;exact oL (CL.2<|by apply(Cl<|λq Q=>let u:=(mf.1 Q).2;by unfold vD at u;push Not at u;let⟨p,v,h⟩:=u;exact nC.2 ⟨p,h,Bc.1 v⟩).t;exact nB.t<|by simp[rx,sE]) P
lemma dt{n t N}{p q}(hN:J+1<=N)(hn:t<=n)(Q:q∈Y9 0 (J*n))(P:p∈Y9 q t):p∈Y9 0 (N*n):=by apply bx _<|mA P Q;nlinarith
end
lemma ck{J}{E}[Zero E](S:E->Prop)(s:S 0)(R:Τ->E->O->Prop)(m:∀x a u w,u<=w->R x a u->R x a w)(h:∀e:O,0<e->∀ᶠ x in Ty J,∃a,S a/\R x a e):∃a:Τ->E,(∀x,S<|a x)/\∀e:O,0<e->∀ᶠ x in Ty J,R x (a x) e:=by
 let c (n:N):=1/((n:O)+1);let P (x:Τ)(n:N):=∃a,S a/\R x a (c n);let k (x:Τ):=uo (P x) x.1;let a:=λx=>if ht:P x<|k x then ht.choose else 0;use a,λx=>?_,λe p=>?_
 ·unfold a;split;grind;grind
 let⟨n,q⟩:=f6 p;apply f2 (h (c n) zG)<|(tY J).ev<|ET n;intro x H X;let ht:=uk (P:=P x) X H;rw[show a x=ht.choose from Df ht];apply m x _ _ _ _ ht.bl.2;exact Ln (one_div_le_one_div_of_le zP
 <|aA (CL.2<|Nat.le_findGreatest X H) LR) q.le
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{d:N}{v:B.W d}{K:N}{t:N->N}{Q:N->Lv B D->RP}
namespace Cu
variable(A:Cu P G)
def i t Q (v:B.W d)K (x:Τ)(a:c6 d->R)e:=∀p:B.n,p.1∈Y9 x.2.2 (K*x.1)->∀r:F3,B.lV D (B.rA p r)->|A.fld t Q x.2.1 p r-∑j,v (B.rA p r) j*a j|<=e
end Cu
def tn{T σ}(x:T->σ->R)(I:FS T)(h:T->R):=∀f g k:T->R,f∈EO x 6->g∈EO x 6->k∈EO x 6->(∀i∈I,f i+h i*g i+h i^2*k i=0)->f=0/\g=0/\k=0
end
lemma Zp(a b c)(h:∀t:R,|t|<1->a+t*b+t^2*c=0):a=0/\b=0/\c=0:=by grind[h 0 zB,h (-1/2) zA]
open Metric in
lemma sb{T σ:Type*}[FT σ](x:T->σ->O)(I:N->FS T)(h:N->T->O)(M:∀i,∀t:O,|t|<1->∀ε:O,0<ε->Uq λn=>∃l∈I n,vE (x l) (x i)<ε/\|h n l-t|<ε):Uq λn=>tn x (I n)<|h n:=by
 let V:=EO x 6;let _:Module.Finite O V:=by unfold V EO;exact Module.Finite.map _ _
 let b:=xo O V;let B:=xr O V;let q (i:c6 b):∃p:MR σ,(λt=>qO (x t) p)=(B i).1:=let⟨p,_,h⟩:=mE.1 (B i).2;⟨p,h⟩;choose p hp using q;let f:=fun(a:c6 b->O)(y:σ->O)=>∑i,a i*qO y (p i);let E:=B.equivFun.symm;let W (a t):f a (x t)=(E a).1 t:=by unfold E;rw[B.equivFun_symm_apply,rL,sa];refine um rfl λi _=>?_;rw[rG,tS,sE];grind
 let U:=(c6 b->O)×(c6 b->O)×(c6 b->O);let F (a:U)(y:(σ->O)×O):=f a.1 y.1+y.2*f a.2.1 y.1+y.2^2*f a.2.2 y.1;let hf:CT<|λy:(c6 b->O)×(σ->O)=>f y.1 y.2:=j1 _<|λi _=>((nt i).cp g9).mul<|(q0<|p i).cp g8;let S:CT<|λz:((c6 b->O)×(c6 b->O)×(c6 b->O))×(σ->O)×O=>F z.1 z.2:=by unfold F;fun_prop
 let Q:Uq λn=>∀a∈sphere (0:U) 1,∃l∈I n,F a (x l,h n l)≠0:=by
  apply(isCompact_sphere (0:U) 1).induction_on (p:=λs=>Uq λn=>∀a∈s,∃l∈I n,F a (x l,h n l)≠0);·simp
  ·exact λ_ _ h a=>a.m λ_ b i y=>b i<|h y
  ·exact λ_ _ a b=>f2 a b λn u v x hx=>Or.elim hx (u x)<|v x
  intro w H;let⟨i,t,q,z⟩:∃i,∃t:O,|t|<1/\F w (x i,t)≠0:=by
   by_contra! h;let p (i:T):(E w.1).1 i=0/\(E w.2.1).1 i=0/\(E w.2.2).1 i=0:=by apply Zp;intro t H;simpa only[F,W] using h i t H
   let X (z:c6 b->O)(h:∀i,(E z).1 i=0):z=0:=(map_eq_zero_iff E E.injective).1<|qy<|cK h;let Z:w=0:=pV (X _ λi=>(p i).1)<|pV (X _ λi=>(p i).2.1)<|X _ λi=>(p i).2.2;simp[Z] at H
  let⟨C,c,D,d,g⟩:=c1.1<|(j7 S Cc).mem_nhds z;let⟨e,G,Y⟩:=Metric.mem_nhds_iff.1 d;refine⟨C,mem_nhdsWithin_of_mem_nhds c,?_⟩;apply f1<|M i t q e G;rintro j⟨l,m,v,u⟩ b a;exact⟨l,m,g<|show (b,(x l,h j l))∈C×ˢ D from⟨a,Y<|qr.2<|by rw[pR,de];order⟩⟩
 apply f1 Q;intro j H u v w P G m k;let a:(c6 b->O)×(c6 b->O)×(c6 b->O):=(E.symm ⟨u,P⟩,E.symm ⟨v,G⟩,E.symm ⟨w,m⟩);let A:a=0:=by by_contra z;let⟨i,e,c⟩:=H (‖a‖⁻¹•a) (by rw[mem_sphere_zero_iff_norm,Ns,na,af (by positivity:0<‖a‖⁻¹),je<|norm_ne_zero_iff.2 z]);apply c;simp[F,a,W];linear_combination‖a‖⁻¹*k i e
 let r:=cA (λx:U=>((E x.1).1,(E x.2.1).1,(E x.2.2).1)) A;simpa[a] using r
variable{F:dA o}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:o->Vw}{d:N}{v:B.W d}{w:Vw}{J K:N}
namespace Cu
variable(A:Cu P G)
lemma ft(s:Sv P G F Y)(Z:B.Rt):∃C:N,∀ᶠ i in F,#(A.ke<|Y i)<=C*(Y i).R:=by
 let⟨J,c,h,H⟩:=s.r Z A.K;use⌈3*Cp J/c⌉₊;apply f2 (H 1 zL LR) s.pos;intro i Q P;let w:=Y i;let g(l)(L:l∈A.ke w):c*w.R<=(#(w.tH J l):R):=by let⟨V,p,a,_⟩:=Q l (A.s.1 L).1 0 zA;rw[mul_one] at a;exact a.t<|CL.2<|Cl p
 let D:(#(A.ke w):R)*(c*w.R)<=3*(Cp J*(w.R:R)^2):=by rw[<-nm,<-sK];exact(ss g).t<|(HN (w.l B J) _).t<|Y6 ((CL.2<|cO _ (λ_ p=>mN.1 p) zB).t<|bX J P w.q) zA
 apply (CL (α:=R)).1;rw[CM];apply Ln _<|Y7 (Li _)<|cn _;apply lu _ (show 0<c*w.R by positivity);apply D.tq;change _=3*Cp J/c*w.R*(c*w.R);field_simp
end Cu
def Ha D (v:B.W d):=∃j,∀l,B.lV D l->v l j=B.Sl l
def QX p t:=({z|qO (jn (z 0).1 (z 1).1 t) p≠0}:cz<|F3->Ft d)
end Sw
namespace HP
open Slope Mt MvPolynomial
variable{X Lb σ:Type*}
def W (rA:X->F3->Lb)(v:Lb->σ->R)(h:Lb->R):=∀f g k:D X Lb->R,f∈EO (Ex rA v) 6->g∈EO (Ex rA v) 6->k∈EO (Ex rA v) 6->(∀i,f (.inl i)+h i*g (.inl i)+h i^2*k (.inl i)=0)->f=0/\g=0/\k=0
structure Hull(rA:X->F3->Lb)(m h:Lb->R)(v:Lb->σ->R):Prop where
 u:∀i,∃e r,rA e r=i
 k:∀e,v3<|m∘rA e
 w:∀j,(λi=>v i j)∈dw rA m
 Sl:∃j,∀i,m i=v i j
 c:W rA v h
variable{rA:X->F3->Lb}{m h:Lb->O}{v:Lb->σ->O}
section
variable(H:Hull rA m h v)
include H
lemma Hull.s (e):m (rA e 1)-m (rA e 0)≠0:=nZ.2 λh=>(by decide:(1:F3)≠0)<|H.k e h
lemma Hull.a(e)(t):eV rA m (.inr (e,d rA m e t))=t:=by simp[z,d,Y8 _<|H.s e]
lemma Hull.e(e)(r):Ex rA v (.inr (e,d rA m e<|m<|rA e r))=v (rA e r):=by
 funext j;change eV rA (λi=>v i j) (.inr (e,d rA m e<|m<|rA e r))=_;rw[z,d];fin_cases r;·simp
 ·simp[Ds<|H.s e]
 ·exact(dJ (rI.1 (H.w j) e)<|λh=>H.s e zP).s
lemma Hull.x:eV rA m∈EO (Ex rA v) 1:=by let⟨j,J⟩:=H.Sl;rw[cK J,show eV rA (λi=>v i j)=λw=>Ex rA v w j by funext w;cases w<;>rfl];exact VD (Ex rA v) j
end
variable[FT σ]
lemma r{T:Type*}{x:T->σ->R}{M:T->R}(e:M∈EO x 1)(G:σ->AS)(n:N)(z):(λi=>Vu ((S<|M i)^[n]<|prj (x i) G) z)∈EO x (n+1):=by induction n generalizing G with
 |zero=>change (λi=>Vu (prj (x i) G) z)∈EO x 1;rw[show (λi=>Vu (prj (x i) G) z)=∑j,Vu (G j) z•λi=>x i j by funext i;rw[q,sa];simp[sE,mc]];solve_by_elim[rU,rT,VD] |succ n ih=>
  let w (j:c6 2)(k):=qY j<|G k;let a (i):S (M i) (prj (x i) G)=prj (x i) (w 0)+C (M i)*prj (x i) (w 1):=by simp[S,prj,w,eY]
  simp only[v5,a,Z3.jK,t,Vu,eZ,cU,eval_C];exact rQ _ (eO _ zX<|ih<|w 0)<|eO _ zX<|eM e<|ih<|w 1
lemma Hull.n(H:Hull rA m h v)(G)(L:∀i,(S<|m i)^[3] (prj (v i) G)=0)(w):(S<|eV rA m w)^[3] (prj (Ex rA v w) G)=0:=by apply q3;intro u;let e:=H.c _ 0 0 (eO _ zX<|r H.x G 3 (u 0,u 1)) zG zG (λi=>by change Vu ((S<|m i)^[3]<|prj (v i) G) _+_+_=0;simp[L,Vu]);simpa only[Vu,show ![u 0,u 1]=u by funext i;fin_cases i<;>rfl,eW,Pi.zero_apply] using cF e.1 w
def EW (t:R)(P:AS)(z:R):=Vu (S t<|S t P) (0,z)/2
lemma HO{t}{P}(H:(S t)^[3] P=0)(x z:R):Vu P (x,t*x+z)=Vu P (0,z)+x*Vu (S t P) (0,z)+x^2*EW t P z:=by
 let w (P:AS):(line t z P).coeff 0=Vu P (0,z):=by simp[oV,K]
 let a:=w<|S t P;let b:=w<|S t<|S t P;rw[<-kE,pg] at a;rw[<-kE,<-kE,pg,pg] at b;rw[<-K,o8<|nS<|Ng (d:=2) H z];norm_num[m2,EW] at a b⊢;rw[<-a,<-b,w];ring
lemma p(A B:AS)(H:∀t,(S t)^[3] (A+C t*B)=0)(m h:R):EW m (A+C m*B) h=EW m (A+C m*B) 0+h*(EW m (A+C m*B) 1-EW m (A+C m*B) 0):=by
 let t (z u:R):=m+(h-z)*u;let p z u:=A+C (t z u)*B;let f z u:=Vu (p z u) (0,z)*u^2+u*Vu (S (t z u)<|p z u) (0,z)+EW (t z u) (p z u) z;let g (z):c2<|f z:=by unfold f p t EW S;simp[Vu];fun_prop
 suffices f h 0=f 0 0+h*(f 1 0-f 0 0) by simpa[f,p,t] using this
 apply closure_minimal (s:=({0}:cz R)ᶜ) _ (isClosed_eq (g h)<|(g 0).add<|continuous_const.mul<|(g 1).sub<|g 0) zB;intro u U;let n:u≠0:=U;let e(z:R):f z u=(Vu A (u⁻¹,m*u⁻¹+h)+t z u*Vu B (u⁻¹,m*u⁻¹+h))*u^2:=by
  have F:=HO (H<|t z u) u⁻¹ z;rw[(show t z u*u⁻¹+z=m*u⁻¹+h by unfold t;field_simp;ring),show Vu (A+C (t z u)*B) (u⁻¹,m*u⁻¹+h)=Vu A (u⁻¹,m*u⁻¹+h)+t z u*Vu B (u⁻¹,m*u⁻¹+h) by simp[Vu]] at F;unfold f p;rw[F];field_simp
 change f h u=f 0 u+h*(f 1 u-f 0 u);rw[e,e,e];unfold t;ring
lemma Hull.P(H:Hull rA m h v)(G:σ->AS)(e):∃A B:AS,∀t,prj (Ex rA v<|y rA m e t) G=A+C t*B:=by let w j:=prj (v<|rA e j) G;let b:=m<|rA e 0;let B:=C (m (rA e 1)-b)⁻¹*(w 1-w 0);use w 0-C b*B,B;intro t;simp only[y,Ex,eV,Sum.elim_inr,tQ,tS,tX,sE,d,w,B,b,prj,n5,<-SD,<-Sa];refine um rfl λj _=>?_;simp only[dm,eZ,cU,Ms];ring
variable{Y:X->R2}
lemma Hull.o(H:Hull rA m h v)(Q:Gf rA Y m h v){f g u}(F:QS rA Y m f g u):∃a b:D X Lb->R,a∈EO (Ex rA v) 3/\b∈EO (Ex rA v) 3/\(∀i,u i=a (.inl i)+h i*b (.inl i))/\ ∃G:σ->AS,(∀i x,f i+g i*x+u i*x^2=Vu (prj (v i) G) (x,m i*x+h i))/\∀e,∃A B:AS,(∀j,prj (v<|rA e j) G=A+C (m<|rA e j)*B)/\∀t,(S t)^[3] (A+C t*B)=0/\∀z,EW t (A+C t*B) z=a (y rA m e t)+z*b (y rA m e t):=by
 let⟨G,L,V⟩:=Q f g u F;let P w:=prj (Ex rA v w) G;let M:=eV rA m;let c z w:=EW (M w) (P w) z;let T (z):c z∈EO (Ex rA v) 3:=by simpa only[c,P,M,EW,jt,tS,sE] using! rT _ (2:R)⁻¹<|r H.x G 2 (0,z)
 let a:=c 0;let b:=c 1-c 0;let s (e):∃A B:AS,(∀t,P (y rA m e t)=A+C t*B)/\∀t,(S t)^[3] (A+C t*B)=0/\∀z,EW t (A+C t*B) z=a (y rA m e t)+z*b (y rA m e t):=by
  let⟨A,B,W⟩:=H.P G e;let K (t):(S t)^[3] (A+C t*B)=0:=by let q:=H.n _ L<|y rA m e t;rw[W,y,H.a] at q;exact q
  refine⟨A,B,W,λt=>⟨K t,λz=>?_⟩⟩;rw[p A B K t z];simp only[a,b,c,tX,P,W,M];simp only[y,H.a]
 refine⟨a,b,T _,rW _ (T _)<|T _,?_,G,V,λe=>?_⟩
 ·intro i;rw[(show u i=EW (m i) (prj (v i) G) (h i) by let K x:=(V i x).t<|HO (L i) x<|h i;linarith only[K 0,K 1,K<|-1])];obtain⟨e,j,rfl⟩:=H.u i;let⟨A,B,w,k⟩:=s e;let J:=(k<|m<|rA e j).2<|h<|rA e j;rw[<-w] at J;simpa only[a,b,c,P,M,tX,y,H.a,H.e] using! J
 ·let⟨A,B,w,k⟩:=s e;refine⟨A,B,λj=>?_,k⟩;simpa only[P,y,H.e] using w<|m<|rA e j
lemma l(A B:AS)(H:∀t:R,(S t)^[3] (A+C t*B)=0/\∀z,EW t (A+C t*B) z=0)(x y:R):∃a b c d e:R,∀r t,Vu (A+C t*B) (r,y+t*(r-x))=a+b*t+(r-x)*(c+d*t+e*t^2):=by
 let w (P:AS):=Vu P (x,y);let D (i:c6 2)(P:AS):=w<|qY i P;use w A,w B,D 0 A,D 0 B+D 1 A,D 1 B;intro r t;let P:=A+C t*B;let u:=y-t*x;let p:=line t u P;have l:p=Polynomial.C (Vu P (0,u))+Polynomial.X*Polynomial.C (Vu (S t P) (0,u)):=pk λz=>by rw[K,HO (H t).1,(H t).2];simp[P];ring
 have e:p.eval r=p.eval x+(r-x)*p.derivative.eval x:=by rw[l];simp;ring
 unfold p at e;rw[kE,K,K,K,show t*r+u=y+t*(r-x) by unfold u;ring,show t*x+u=y by unfold u;ring] at e;rw[e];simp[P,D,w,S,Vu];ring
lemma M{α:Type*}[j8 α](f:α->R):∃c,∀i,f i≠c:=let⟨c,h⟩:=(Set.finite_range f).exists_notMem;⟨c,λi e=>h ⟨i,e⟩⟩
lemma Hull.G[j8 X][j8 Lb](H:Hull rA m h v)(U:Inc rA Y m h)(p:Gf rA Y m h v):Go rA Y m h:=by
 intro f g F;let⟨A,B,C,D,E,G,Q,P⟩:=H.o p (u:=0) (f:=f) (g:=g) (by simpa[QS] using! F);simp at Q;obtain⟨U0,U1,_⟩:=H.c _ _ 0 (eO _ zX C) (eO _ zX D) zG (λi=>by simpa using (E i).s);subst A B;let⟨r,S⟩:=M λe=>(Y e).1;let⟨z,Z⟩:=M λi=>m i*r+h i;let w i:=(f i+g i*r-Vu (prj (v i) G) (r,z))/(m i*r+h i-z);let d(e)(u:Lb->R):=DT (m∘rA e) (u∘rA e)=0;suffices∀e,d e (f-h*w)/\d e (g-m*w)/\d e w from⟨_,λe=>(this e).1,_,λe=>(this e).2.1,_,λe=>(this e).2.2,(j9 ..).s,(j9 ..).s⟩;intro e;let x:=(Y e).1;let y:=(Y e).2;let⟨L,B,u,q⟩:=P e;let⟨a,b,c,k,C,T⟩:=l L B (by simpa using q) x y;let t:=(z-y)/(r-x);have D:r-x≠0:=nZ.2 (S e).s;let α:=(b-Vu B (r,z))/(r-x)+k+C*t;have K:Vu L (r,z)+t*Vu B (r,z)=a+b*t+(r-x)*(c+k*t+C*t^2):=by rw[<-T,show y+t*(r-x)=z by unfold t;rw[Y8 _ D];ring];simp[Vu]
 have W(j):let i:=rA e j;w i=α+C*m i/\g i=c+k*m i+C*m i^2/\f i=a+b*m i-x*(c+k*m i+C*m i^2):=by
  let i:=rA e j;have I:y=m i*x+h i:=U e j;have J(s):f i+g i*s=a+b*m i+(s-x)*(c+k*m i+C*m i^2):=by rw[Q i s,u,show m i*s+h i=y+m i*(s-x) by rw[I];ring,T]
  refine⟨?_,by linarith only[J 0,J 1],by linarith only[J 0]⟩;apply (eQ<|nZ.2<|Z i).2;rw[J r,u,show m i*r+h i-z=(m i-t)*(r-x) by rw[sm,show t*(r-x)=z-y from Y8 _ D,I];ring];unfold α;simp[Vu] at K⊢;linear_combination-K-(m i-t)*Y8 (b-qO ![r,z] B) D
 let E(u:Lb->R)(a b)(h:∀j,u (rA e j)=a+b*m (rA e j)):d e u:=by unfold d;rw[show u∘rA e=λj=>a+b*(m∘rA e) j from cK h,Rz]
 refine⟨E _ (a-x*c-y*α) (b-x*k-y*C+x*α) ?_,E _ c (k-α) ?_,E _ α C<|λj=>(W j).1⟩;·intro j;let h:y=m (rA e j)*x+_:=U e j;simp only[tX,tW,(W j).1,(W j).2.2,h];ring
 intro j;simp only[tX,tW,(W j).1,(W j).2.1];ring
end HP
namespace HP
open Slope
variable{Si Lb:Type*}{σ:Type}{rA:Si->F3->Lb}{m h:Lb->O}{v:Lb->σ->O}{Y:Si->R2}[FT σ]
theorem Hull.t(H:Hull rA m h v){n}{F}(f:F∈EO (Ex rA v) n)(e):∃q:cw R,(∀t,q.eval t=F (y rA m e t))/\∀j,q.eval (m<|rA e j)=F (.inl<|rA e j):=by
  obtain⟨p,P,rfl⟩:=mE.1 f;let q:RP:=(Net.LS p (v<|rA e 0)<|v<|rA e 1).comp<|(Polynomial.X-Polynomial.C (m<|rA e 0))*Polynomial.C (m (rA e 1)-m (rA e 0))⁻¹;have w(t):q.eval t=qO (Ex rA v<|y rA m e t) p:=by simp[q,y,d,dm,<-Net.pU];rfl
  exact⟨q,w,λj=>(w _).t<|by rw[y,H.e];rfl⟩
set_option maxHeartbeats 1100000 in
theorem Hull.f[dk Si](H:Hull rA m h v)(hp:Gf rA Y m h v) (f g φ:Lb->R)(F:QS rA Y m f g φ)(hr:es rA m h φ):False:=by let⟨e⟩:=‹Nonempty Si›;let⟨A,B,Q,K,C,_⟩:=H.o hp F;let V:=Ex rA v;let M:=eV rA m;have S:M∈EO V 1:=H.x;let x:=rW (EO V 1) (vn ..) S;let E:=eP x 3;have G (i):M (.inl i)=m i:=rfl;have W (e t):M (y rA m e t)=t:=H.a e t;cases hr with
  |finite a b c d ha he hC=>
    let T:=rQ _ (rT _ a<|vn V 1)<|rT _ b S;let L:=rT _ c<|eP S 2;let J:=rQ _ (eP T 2) L;let U:=eM T L;let X:=rT _ (3/2:R) U;let P:=(EO V 3).add_mem ((EO V 3).add_mem (rT _ d Q) X)<|eP T 3;let R:=rT _ d K;let l:=rW _ (eP P 2)<|eP J 3;let U:=rT _ (2:O)<|eM P R;let⟨I,_,o⟩:=H.c _ _ _ l U (eP R 2) (by intro i;simp[sE,G];let L:=he i;rw[C] at L;linear_combination L);have Z(e):∃u:RP,u^2=(Polynomial.C (b^2+c)*Polynomial.X^2+Polynomial.C (2*a*b)*Polynomial.X+Polynomial.C (a^2))^3/\∀j,u.eval (m<|rA e j)=d*φ (rA e j)+3/2*((a+b*m (rA e j))*(c*m (rA e j)^2))+(a+b*m (rA e j))^3:=by
     let⟨u,hu,z⟩:=H.t P e;refine⟨u,?_,λj=>?_⟩;·apply pk;intro t;let F:=cF I<|y rA m e t;simp[hu,W,sE] at F⊢;linear_combination F
     have p:=cF o (.inl<|rA e j);simp[sE] at p;rw[z,C];rcases p with p|p<;>simp[sE,G,p,Mc]
    rcases hC with hC|⟨rfl,D,e,⟨r,q⟩,s,Q,N⟩
    ·let⟨u,F,_⟩:=Z e;let D:=cA px F;rw[pr,pr,pn (zR:b^2+c≠0)] at D;let⟨t,T⟩:=Forms.o u zX;let p:=cA (oQ t) F;simp[T] at p;apply (pZ 3 ?_) p.s;by_cases g:t=0;·simpa[g] using pZ 2 ha
     nlinarith[Mp hC<|qN g,Sn<|a+b*t]
    let⟨u,F,J⟩:=Z e;let T:=Polynomial.C a+Polynomial.C b*Polynomial.X;have H:u^2=(T^3)^2:=by apply pk;intro t;rw[F];simp[T];ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 H with h|h;·let E:=J r;rw[h] at E;simp[T] at E;grind
    let E:=J s;rw[h,Q] at E;simp[T] at E;exact (pZ 3 N) (by linarith) | UP α β hn he=>
    let T:=rT _ α<|eP S 4;let hpa:=eM x Q;let z:=rW _ hpa T;let hz0:=eM x z;let hq0:=eM (eP x 2) K;let hk0:=rT _ (-β) E;let l:=eO V (zX:5<=6) hz0;let U:=eO V (zX:5<=6) hq0;let k:=eO V (zX:3<=6) hk0;obtain⟨X,h2,o⟩:=H.c _ _ _ l U k (by
        intro i;simp[sE,G];by_cases L:m i=1;·simp[L]
        ·let P:=he i L;rw[C] at P;linear_combination (1-m i)*P);let n:=cF o<|y rA m e 0;simp[W] at n;have A0 (f)(L:f∈EO V 3)(d:R)(Z:∀w,(1-M w)*((1-M w)*f w-d*M w^4)=0):d=0/\∀i,f (.inl i)=0:=by
     have J(e):d=0/\∀j,f (.inl<|rA e j)=0:=by
      let⟨p,h,h'⟩:=H.t L e;have P:(1-Polynomial.X)*((1-Polynomial.X)*p-Polynomial.C d*Polynomial.X^4)=0:=by apply pk;intro t;simpa[h,M,H.a,y] using Z<|y rA m e t
      have hd:(1:RP)-Polynomial.X≠0:=by intro H;simpa using cA (oQ (0:R)) H
      let p0:=(e8.1 P).au hd;have D:d=0:=by simpa using cA (oQ (1:R)) p0
      have pz:p=0:=by simp[D,hd] at p0;exact p0
      exact⟨D,λj=>by rw[<-h',pz,n9]⟩
     exact⟨(J e).1,λi=>by obtain⟨e,j,rfl⟩:=H.u i;exact (J e).2 j⟩
    let⟨z,K₁⟩:=A0 A Q α<|λw=>cF X w;let K₂:=(A0 B K 0<|by intro w;simpa[<-jV,sq] using cF h2 w).2;exact hn.bD (λh=>h z)<|λP=>P.bD (λh=>h n) λh=>h<|cK λi=>by rw[C,K₁,K₂];simp
end HP
namespace Z3
open Mt Z2
section
variable{T S σ:Type*}
section
variable[cP σ]{m h:S->O}{v:S->σ->O}{a:T->F3->S}{X:T->O×O}
lemma c(H:Inc a X m h)(V:∀j,(λi=>v i j)∈dw a m){p:M S}(P:p∈t m h v):Vad a X m p:=let⟨G,_,E⟩:=P;λe=>by dsimp only;rw[(show (λr=>(p _).eval _)=(∑j,Vu _ _•λi=>v i j)∘a e by funext r;rw[<-E,K,<-H e r,wJ,q,Cy,sa];exact um rfl λj _=>mc ..)];exact(rI.1<|rU _ zG) e
lemma Vad.s{p:M S}(P:Vad a X m p)(z:O):Vad a X m<|z•p:=λe=>by dsimp only;rw[show(λr=>((z•p) _).eval _)=z•λr=>(p<|a e r).eval (X e).1 by bound,Mm,P e,eN]
end
lemma G{m h L r:O}(M:|m|<=L)(H:F m h<r^2):|h|<=1+r^2*(1+L^2):=by
 let h₀:=sq_le_sq' zP (f0.1 M).2;let y:r^2*(1+m^2)<=r^2*(1+L^2):=by gcongr
 grind[abs_le,(Di zR).mp H,Sn<|h-1,Sn<|h+1,Sn h]
end
variable{L T b:O}
lemma g(hL:0<L)(hs:0<T)(hb:0<b):0<trn L T b:=by unfold trn;bound
end Z3
namespace Sw
open Ay RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{T:N->N}{Q:N->Lv B D->cw O}
namespace Cu
variable(A:Cu P G)
abbrev Zr{n}{p}(ho:(bV T n).sit P p∉Mt.V A.ρ):=(by funext r;simp_all[fld,gf]:A.fld T Q n p=0)
end Sw.Cu
open Ay
end RC.FR
section
open Polynomial
open scoped fwdDiff
namespace QF
section
variable{E:Type*}
section
variable[Nc E][b5 O E]{p a b:E}{r:N}
abbrev S (E:Type*):=E×O->O
def D (a:E)(F:S E):S E:=λx=>F (x.1+x.2•a,x.2)-F x
def Z p (F:S E):=∀ᶠ x in 𝓝 (p,(0:O)),F x=0
abbrev Z.t{F}(h:Z p F)a:=(show c2<|λx:E×O=>(x.1+x.2•a,x.2) from zW).aE (x:=(p,(0:O)))|>.ev (by simpa[Z] using h)
abbrev Z.u{F}h a n:=(by induction n with
 |zero=>exact h
 |succ n ih=>rw[Iy];exact f2 (ih.t a) ih λx a b=>ek.2<|a.t b.s:Z p<|(D a)^[n] F)
lemma K(a b:E):v7 (D a)<|D b:=λF=>by funext x;grind[D]
lemma bound(F:S E){m n:N}(h:Z p<|(D a)^[m] F)(k:Z p<|(D<|a+b)^[n] F):Z p<|(D b)^[m+n] F:=by induction m generalizing n F with
 |zero=>simpa using h.u b n
 |succ m ih=>induction n generalizing F with
  |zero=>exact k.u b _
  |succ n jh=>
   let l:=ih _ (by rwa[<-iu]) (by rw[((K _ _).a3 _ _:(D<|a+b)^[n+1] _=_)];exact k.u a 1);let t:=jh _ (by rw[((K _ _).a3 _ _:(D a)^[m+1] (D (a+b) F)=_)];exact h.u _ 1)
    (by rwa[<-iu]);rw[show m+n.succ=m.succ+n by omega,(K b a).a3 _ _] at l;rw[(K b<|a+b).a3 _ _] at t;rw[N.add_succ,Iy];apply(t.a4<|l.t b).m;intro x H;simp[D,smul_add,<-ew] at H⊢;grind
def Flat r p a (f:E->O):=Z p<|(D a)^[r]<|λx=>f x.1
lemma G{f g:E->O}(h:Flat r p a f)(k:Flat r p b g)(l:Flat r p (a+b)<|f+g):Flat (r+r+r) p b f:=by
 let F:S E:=λx=>f x.1;let G:S E:=λx=>g x.1;let A(d:E)(m:N)(u v:S E):(D d)^[m] (u+v)=(D d)^[m] u+(D d)^[m] v:=by induction m with
  |zero=>rfl |succ m ih=>simp only[Iy,ih];funext x;simp[D];ring
 unfold Flat;rw[v8];exact bound _ (by rw[((K _ _).a3 r).iterate_right r F];exact Z.u h _ _) (by
  let z:Z p<|(D<|a+b)^[r]<|F+G:=l;rw[A] at z;rw[((K _ _).a3 r).iterate_right r F];let y:=z.u b r;rw[A] at y;exact(y.a4 (show Z p<|(D b)^[r]<|(D<|a+b)^[r] G by rw[((K _ _).a3 r).iterate_right r G];exact Z.u k _ _)).m λx c=>by simpa[c.2,b7] using c.1)
lemma OY(P:O[X])(h:P.natDegree<r)(s t:O):Δ_[t] ^[r] (λu=>P.eval u) s=0:=let Q:=P.comp<|C s+C t*X;let e:Q.natDegree<r:=(natDegree_comp_le.t<|NM _<|by compute_degree!).tl (by simpa using h);let k:=cF (pB e) (0:O);by simpa[kb,Q,nm,mc t] using k
end
section
variable{r:N}{a b:O}{f:O->O}
lemma F{h:O}(q:0<h)(hr:0<r)(H:∀x:O,a<=x->x<=b->Δ_[h] ^[r] f x=0):∃P:O[X],P.degree<r/\∀j:N,a+j*h<=b->f (a+j*h)=P.eval (a+j*h):=by
 let v (i:N):=a+i*h;let I:qE v ↑(k8 r):=by intro i U j V e;simpa[v,mul_left_inj' q.ne'] using e
 let P:=Lagrange.interpolate (k8 r) v<|f∘v;let Q:P.degree<r:=by grind[Lagrange.degree_interpolate_lt]
 let V:P.natDegree<r:=by
  by_cases p:P=0;·grind
  exact(pC p).2 Q
 use P,Q;intro j B;rw[<-nsmul_eq_mul,kc h f,kc h<|λx=>P.eval x];refine um rfl λk l=>cA (_•·) ?_;rcases lt_or_ge k r with t|t
 ·simp only[kb];refine um rfl λi h'=>cA (_•·) ?_;rw[nm];exact(Lagrange.eval_interpolate_at_node (f∘v) I<|lN.2<|by grind).s
 obtain⟨s,rfl⟩:=N.exists_eq_add_of_le' t;rw[v8,v8,kb,kb];refine um rfl λi m=>cA (_•·) ?_;rw[nm,H _ (lH zR)<|Ln (by gcongr;grind) B,OY P V]
lemma lattice(ha:a<b)(w:0<r) (H:∀x:O,a<=x->x<=b->cy f x/\∀t:O,0<t->t<=b-a->Δ_[t] ^[r] f x=0):∃P:O[X],∀x:O,a<x->x<b->f x=P.eval x:=by
 let h:=(b-a)/r;let p:0<h:=zR;let E:a+r*h=b:=by unfold h;field_simp;ring
 let W:h<=b-a:=zG;let⟨P,z,A⟩:=F p w λx l u=>(H x l u).2 _ p W;use P;intro x l u;let t:=(x-a)/h;let y (n:N):=a+⌊t*n⌋₊*(h/n);let L:r4 y atTop<|𝓝 x:=by
  let e:=((tendsto_nat_floor_mul_div_atTop (zR:0<=t)).cp<|TA (R:=O)).mul_const h;convert! e.const_add a using 2;·simp only[Cy,y];ring
  ·unfold t;field_simp;ring
 apply tU (((H x l.le u.le).1).tendsto.cp L)<|P.continuous.aE.tendsto.cp L;filter_upwards[Eg 0,L.ev<|gm u] with n K d;let q:0<(n:O):=zR;let j:=div_pos p q;let⟨Q,V,B⟩:=F j w λz Z D=>(H z Z D).2 _ j<|(gS p.le<|by exact_mod_cast K).t W;let G:P=Q:=by
  refine eq_of_degrees_lt_of_eval_index_eq (k8 r) (v:=λi:N=>a+i*h) (by intro i U j V e;simpa[mul_left_inj' p.ne'] using e) (by simpa) (by simpa) ?_;intro i e;let k:a+i*h<=b:=E▸(by gcongr;grind);let c:a+↑(i*n)*(h/n)=a+i*h:=by push_cast;field_simp
  let o:=B (i*n)<|c.le.t k;rw[c] at o;exact(A i k).s.t o
 rw[G];exact B _ d.le
end
section
variable[Nc E][b5 O E]{p a b:E}{r:N}{f:E->O}
def Chord r (S:cz E)a (f:E->O):=∀x∈S,∃P:O[X],P.natDegree<r/\∀t:O,x+t•a∈S->f (x+t•a)=P.eval t
abbrev B (f:E->O)a x h t r:=(by induction r generalizing t with |zero=>rfl |succ r ih=>simp[Iy,D,fwdDiff,ih,add_smul,ew]:Δ_[h] ^[r] (λu:O=>f<|x+u•a) t=(D a)^[r] (λy=>f y.1) (x+t•a,h))
variable{S:cz E}
lemma Chord.F(u:Chord r S a f)(o:c3 S)(P:p∈S):Flat r p a f:=by have H:∀ᶠ x in (𝓝 (p,(0:O))),∀i∈k8<|r+1,x.1+((i:O)*x.2)•a∈S:=(r3 _).2<|λi _=>(show c2<|λx:E×O=>x.1+((i:O)*x.2)•a by fun_prop).aE.ev<|o.mem_nhds (by simpa);apply H.m;intro x X;let⟨P,Q,W⟩:=u x.1 (by simpa using X 0<|zB);let k:=B f a x.1 x.2 0 r;simp only[zero_smul,b7] at k;rw[<-k];refine Eq.trans ?_<|OY P Q 0 x.2;rw[kb,kb];exact um rfl λi hi=>by simp only[za,nm,W _<|X i hi]
lemma ax0(p a:E):Tendsto (λt:O=>p+t•a) (𝓝 0)<|𝓝 p:=by simpa using(show Continuous<|λt:O=>p+t•a by fun_prop).tendsto (0:O)
lemma Flat.c(U:0<r)(u:Flat r p a f)(c:∀ᶠ x in 𝓝 p,cy f x):∃P:O[X],∀ᶠ t:O in 𝓝 0,f (p+t•a)=P.eval t:=by let F:=(ax0 p a).cp<|g9.aI ((0,0):O×O);let⟨d,D,h⟩:=Metric.eventually_nhds_iff.mp<|((F.a0<|g8.aI _).ev u).and<|F.ev c;let e:=d/3;let v:0<e:=zP;let⟨P,W⟩:=lattice (zD:-e<e) U (f:=λy:O=>f<|p+y•a) (by intro s l w;let J (t:O)(k:0<=t)(M:t<=e- -e):=h (y:=(s,t)) (by simp[Prod.dist_eq,abs_lt];grind);exact⟨(J 0 LR zD).2.comp (f:=λt:O=>p+t•a) zW,λt b T=>by rw[B];exact(J t b.le T).1⟩);exact⟨P,f1 (Ioo_mem_nhds (zD:-e<0) v) λt h=>W t h.1 h.2⟩
end
abbrev Pt:=O×O
abbrev Bi:=cC (c6 2) O
def V (p:Pt):Bi→ₐ[O] O:=qS ![p.1,p.2]
abbrev JE p X (P:O[X]):=(by rw[<-oq];rfl:V p (aeval X P)=P.eval (V p X))
def l (a b:Pt):O:=a.1*b.2-a.2*b.1
def d (a b p:Pt):Bi:=MvPolynomial.C (l a b)⁻¹*(MvPolynomial.C b.2*(MvPolynomial.X 0-MvPolynomial.C p.1)-MvPolynomial.C b.1*(MvPolynomial.X 1-MvPolynomial.C p.2))
lemma ax(p x a b:Pt):V x (d a b p)=(l a b)⁻¹*l (x-p) b:=by simp[d,V,l,mc]
lemma JA(p x a b:Pt)(h:l a b≠0):p+V x (d b a p)•b+V x (d a b p)•a=x:=by rw[ax,ax,show l b a=-l a b by unfold l;ring,inv_neg];unfold l at*;ext<;>simp<;>field_simp<;>ring
lemma Kv(a b p:Pt):r4 (λx=>V x<|d a b p) (𝓝 p)<|𝓝 0:=by simp_rw[ax];simpa[l] using (show c2<|λx=>(l a b)⁻¹*l (x-p) b by unfold l;fun_prop).aI p
end
lemma q{f:Pt->O}{a b p:Pt}{r:N}{S}(I:l a b≠0)(o:c3 S)(P:p∈S)(u:Chord r S a f)(w:∀x∈S,∃P:O[X],∀ᶠ t:O in 𝓝 0,f (x+t•b)=P.eval t):∃P:Bi,∀ᶠ x in 𝓝 p,f x=V x P:=by
 let⟨z,H,Z⟩:=(infinite_of_mem_nhds _<|(ax0 p a).ev<|o.eventually_mem P).exists_subset_card_eq r;choose! Q L using λi (j:i∈z)=>w _<|H j;let A:=d a b p;let B:=d b a p;refine⟨∑i∈z,aeval B (Q i)*aeval A (Lagrange.basis z id i),?_⟩;let e:=((ax0 p b).cp<|Kv b a p).ev<|o.eventually_mem P;let Y:∀ᶠ x in 𝓝 p,∀i∈z,f (p+i•a+V x B•b)=(Q i).eval (V x B)/\p+i•a+V x B•b∈S:=(Kv b a p).ev<|(eventually_all_finset _).mpr<|λi j=>(L i j).and<|(ax0 _ b).ev<|o.a8<|H j;filter_upwards[e,o.a8 P,Y] with x e X Y;let t:=V x B;let⟨P,H,J⟩:=u _ e;rw[v9] at J;let T:=J (V x A) (by rwa[JA p x a b I]);rw[JA p x a b I] at T;rw[T,eY];conv_lhs=>rw[Lagrange.eq_interpolate (s:=z) (f:=P) (Set.injOn_id _)<|by rw[Z];exact pE.tl<|by exact_mod_cast H,Lagrange.interpolate_apply,oO]
 exact sum_congr rfl λi h=>by rw[cU,JE,JE,oK,eval_C,id,<-J _<|by rw[kh];exact(Y i h).2,kh,(Y i h).1]
lemma LQ{P Q:Bi}{p:Pt}(h:∀ᶠ x in 𝓝 p,V x P=V x Q):P=Q:=by let⟨s,a,t,b,c⟩:=mem_nhds_prod_iff.1 h;apply MvPolynomial.funext_set ![s,t] (by intro i;fin_cases i;exact infinite_of_mem_nhds _ a;exact infinite_of_mem_nhds _ b);intro x X;let w:=c (a:=(x 0,x 1)) ⟨X 0 zB,X 1 zB⟩;change V (x 0,x 1) P=V (x 0,x 1) Q at w;simpa[V,q4,show ![x 0,x 1]=x by funext i;fin_cases i<;>rfl] using w
abbrev v{f:Pt->O}{S}(h:kl S)(u:∀p∈S,∃P:Bi,∀ᶠ x in 𝓝 p,f x=V x P):=(by
 rcases S.eq_empty_or_nonempty with z|⟨z,Z⟩;·use 0,by simp[z]
 choose! P W using u;let H (x)(X:x∈S):∀ᶠ y in 𝓝[S] x,P x=P y:=f2 self_mem_nhdsWithin ((W x X).eventually_nhds.fm nhdsWithin_le_nhds) λy Y e=>LQ<|f2 e (W y Y) λ_ a b=>a.symm.trans b;exact⟨P z,λx X=>by rw[h.induction₂ (λx y=>P x=P y) H zP zP Z X];exact (W x X).self_of_nhds⟩:∃P:Bi,∀x∈S,f x=V x P)
lemma i{f g:Pt->O}{a b:Pt}{S:cz Pt}{r:N}(H:0<r)(I:l a b≠0)(o:c3 S)(d:kl S) (c:f8 f S) (A:Chord r S a f)(B:Chord r S b g)(C:Chord r S (a+b)<|f+g):∃P:Bi,∀x∈S,f x=V x P:=v d λp hp=>q I o hp A λx X=>(G (A.F o X) (B.F o X)<|C.F o X).c zX<|(o.a8 X).m λx h=>(c x h).continuousAt<|o.mem_nhds h
section
variable{X I L:Type*}
def AP (x y:Pt):O:=|x.1-y.1|+|x.2-y.2|
lemma BT(x y):AP x y=AP y x:=by simp[AP,aB]
lemma nf(x y):0<=AP x y:=by unfold AP;bound
lemma BK(x y z):AP x z<=AP x y+AP y z:=by grind[AP]
def GJ (P:X->Pt)K:=∀(c:Pt) (n:N),0<n->∀s:bJ X,(∀x∈s,AP (P x) c<=50*n)->(#s:O)<=K*n^2
def Ys (P:X->Pt)(f g:X->L)(B:bJ X)i j:=∃D⊆B,D.Nonempty/\∀x∈D,f x=i/\(∀y∈D,AP (P x) (P y)<=6*#D)/\∀n:N,#D<=n->∃t:bJ X,#t=n/\∀y∈t,g y=j/\AP (P y) (P x)<=43*n
variable{P:X->Pt}{K:O}{f g:X->L}{B:bJ X}
lemma TU(k:0<=K)(h:GJ P K){t r:I->L}(J:IJ λi=>(t i,r i)){s:bJ I}(c:∀i∈s,Ys P f g B (t i)<|r i):(#s:O)<=K*#B:=by induction s using kU generalizing B with |_ s ih=>
  rcases s.al with z|w;·simp[z];positivity
  choose! D d u C using c;let⟨i,H,U⟩:=s.aq λx=>#(D x) w;let m:=#(D i);let⟨a,A⟩:=u i H;let p j:=Disjoint (D i)<|D j;let e:=s.filter λj=>¬p j;let Q:=ih (s.filter p) zP (B:=B\D i) λj v=>let⟨V,Z⟩:=mf.1 v;⟨_,λx X=>n1.2 ⟨d j V X,λb=>lv.1 Z b X⟩,u j V,C j V⟩;let l(j)(v:j∈e):t j=f a/\∃q:bJ X,#q=m/\∀x∈q,g x=r j/\AP (P x) (P a)<=50*m:=let⟨n,Z⟩:=mf.1 v;let⟨b,y,z⟩:=not_disjoint_iff.1 Z;let⟨W,_,T⟩:=C j n b z;let⟨q,M,G⟩:=T m<|U j n;⟨W.s.t<|(C i H b y).1.t (C i H a A).1.s,q,M,λx X=>⟨(G x X).1,by linarith[BK (P x) (P b)<|P a,(G x X).2,(C i H b y).2.1 a A]⟩⟩
  choose! F G W using λj v=>(l j v).2;let Z:(#e:O)<=K*m:=by let R:=h (P a) m (kT.2<|u i H) (e.biUnion F) λx X=>let⟨j,V,E⟩:=nC.1 X;(W j V x E).2;let S:(e:cz I).PairwiseDisjoint F:=λj y l' L ne=>lv.2 λx X Y=>ne<|J<|pV ((l j y).1.t (l l' L).1.s)<|(W j y x X).1.s.t (W l' L x Y).1;rw[nd S,um rfl G,sK,nm] at R;push_cast at R;exact lu (by rw[ma,<-sq];grind) (by exact_mod_cast kT.2<|u i H:0<(m:O))
  rw[<-m6 (s:=s) p,<-card_sdiff_add_card_eq_card<|d i H,Ca,Ca,Ma];exact aA Q Z
end
section
variable{X L:Type*}{P:X->Pt}{s:N}{f g:X->L}{x y:X}{R:O}{a:Pt}{U W B:bJ X}
def Du (P:X->Pt)x:=(P x).swap
lemma Kx(P:X->Pt)(x y:X):AP (Du P x) (Du P y)=AP (P x) (P y):=aD ..
lemma KJ(P:X->Pt)(x:X)(a:Pt):AP (Du P x) a.swap=AP (P x) a:=aD ..
def PE (P:X->Pt)a x y:=8*AP (P x) (P y)+AP (P x) a+AP (P y) a
lemma r(P:X->Pt)(a:Pt)(x y:X):PE (Du P) a.swap y x=PE P a x y:=by grind[PE,Kx,KJ,BT]
def JH (P:X->Pt)s (f:X->L)x:=∀(n:N),s<=n->∀u:O,|(P x).1-u| >=8*n->∃t:bJ X,#t=n/\∀z∈t,f z=f x/\AP (P z) (P x)<=3*n/\ |(P z).1-u|+|(P z).2-(P x).2|<=|(P x).1-u|-n/2
def dy P s (f:X->L)(U B:bJ X)a R:=∀x∈U,JH P s f x/\∀z,f z=f x->AP (P z) a<=18*R->z∉U->z∈B
lemma RZ (u:dy P s f U B a R)(V:x∈U)(v:JH (Du P) s g y)(h:PE P a x y<=18*R) (t:∀z∈U,f z=f x->PE P a x y<=PE P a z y) (d:|(P x).2-(P y).2|<=|(P x).1-(P y).1|) (b:16*(s+1:O)<AP (P x) (P y)):Ys P f g B (f x)<|g y:=by
 let w:=|(P x).1-(P y).1|/8;let m:=⌊w⌋₊;let e:=N0.floor_le (zR:0<=w);let l:=N0.lt_floor_add_one w;let p:s< m:=by exact_mod_cast show (s:O)< m by unfold AP at b;unfold w at l;linarith
 let H:AP (P x) (P y)<=32*m:=by
  let i:(1:O)<=m:=by exact_mod_cast zG
  unfold AP;unfold w at l;linarith
 let⟨D,k,Z⟩:=(u _ V).1 m p.le (P y).1 zP;refine⟨D,?_,kT.1 zX,λz r=>⟨(Z z r).1,?_,?_⟩⟩
 ·intro z w;let⟨F,L,M⟩:=Z z w;let j:PE P a z y<PE P a x y:=by have:=BK (P z) (P x) a;unfold PE AP at*;grind[Al (P z).2 (P x).2 (P y).2]
  exact(u _ V).2 _ F (by unfold PE at*;grind[nf (P z)<|P y,nf (P y) a])<|λq=>j.neG<|t _ q F
 ·intro l K;grind[BK (P z) (P x)<|P l,Z z r,Z l K,BT (P l)<|P x]
 ·intro n N;rw[k] at N;let⟨T,A,W⟩:=v n zX ((Du P y).1+8*n) (by rw[sub_add_cancel_left,gy,bF zR]);refine⟨T,A,λl L=>⟨(W l L).1,?_⟩⟩;let o:=(W l L).2.1;rw[Kx] at o;linarith[BK (P l) (P y)<|P x,BK (P l) (P x)<|P z,BT (P y)<|P x,BT (P z)<|P x,(Z z r).2.1,(CL.2 N:(m:O)<=n)]
def Jd P (s:N)(f g:X->L)(U W:bJ X)a R i j:=∃x∈U,∃y∈W,f x=i/\g y=j/\PE P a x y<=18*R/\AP (P x) (P y)<=16*(s+1:O)
def EG (P:X->Pt)(f:X->L)(U:bJ X)a R i:=∃x∈U,f x=i/\AP (P x) a<=R
lemma If{i j:L}(u:dy P s f U B a R)(v:dy (Du P) s g W B a.swap R) (I:EG P f U a R i)(J:EG P g W a R j) (H:¬Jd P s f g U W a R i j):Ys P f g B i j∨Ys (Du P) g f B j i:=by
 let⟨p,L,F,Z⟩:=I;let⟨q,M,G,T⟩:=J;let S:=(U×ˢ W).filter λz=>f z.1=i/\g z.2=j;let E:(p,q)∈S:=mf.2 ⟨mP.2 ⟨L,M⟩,F,G⟩;let⟨(x,y),X,h⟩:=S.aS (λz=>PE P a z.1 z.2) zP;let⟨K,I,J⟩:=mf.1 X;let⟨A,D⟩:=mP.1 K;let c:PE P a x y<=18*R:=(h _ E).t (by unfold PE;grind[BK (P p) a<|P q,BT a<|P q]);let b:=ln λe=>H ⟨x,A,y,D,I,J,c,e⟩;rw[<-I,<-J];rcases Lt _ |(P x).1-(P y).1|with m|m
 ·left;exact RZ u A (v y D).1 c (λz z' e=>h (z,y)<|mf.2 ⟨mP.2 ⟨z',D⟩,e.t I,J⟩) m b
 ·right;refine RZ v D (by rw[λP=>(rfl:Du (Du P)=P)];exact(u x A).1) (by rwa[r]) ?_ ?_ ?_
  ·intro z z' e;rw[r,r];exact h (x,z)<|mf.2 ⟨mP.2 ⟨A,z'⟩,I,e.t J⟩
  ·change|(P y).1-(P x).1|<=|(P y).2-(P x).2|;rwa[aB,aB (P y).2]
  ·rwa[Kx,BT]
lemma IK{K:O}(k:0<=K) (h:GJ P K)(u:dy P s f U B a R) (v:dy (Du P) s g W B a.swap R) (I J:bJ L) (H:∀i∈I,EG P f U a R i) (Q:∀j∈J,EG P g W a R j) (M:2*K*(#B:O)<(#I:O)*#J):∃i∈I,∃j∈J,Jd P s f g U W a R i j:=by by_contra! L';apply M.neG;rw[<-CM,<-Pr];let b:=I×ˢ J;let C (p:L×L):=Ys P f g B p.1 p.2;let e:GJ (Du P) K:=λc n m _ H=>h c.swap n m _ λl w=>(KJ P l c.swap).ge.t<|H l w;let A:=TU (t:=pY) (r:=pQ) (s:=b.filter C) (f:=f) (g:=g) k h (λ_ _ w=>w) λi I=>(mf.1 I).2;let T:=TU (B:=B) (t:=pQ) (r:=pY) (s:=b.filter λp=>¬C p) (f:=g) (g:=f) k e Prod.swap_injective λi l=>let⟨d,r⟩:=mf.1 l;let⟨x,y⟩:=mP.1 d;(If u v (H _ x) (Q _ y)<|L' _ x _ y).au r;rw[<-m6 (s:=b) C,Ca];linarith
lemma wk(p:ℤ->X)(J:IJ p)(e:∀i,f (p i)=f x)(h:∀i:ℤ,s<=|(i:O)|->AP (P<|p i) ((P x).1+i,(P x).2)<=|(i:O)|/8):JH P s f x:=by
 intro n N u Q;let c (j:N0):ℤ:=if(P x).1<=u then↑j else-↑j;use (Ico n<|2*n).image<|p∘c,?_,?_
 ·rw[n3 _<|J.comp<|λi j w=>zP,N0.card_Ico];omega
 intro z Z;obtain⟨j,A,rfl⟩:=mi.1 Z;let⟨l,r⟩:=mem_Ico.1 A;let L:(n:O)<=j:=xF l;let R':(j:O)<2*n:=xF r;let V:|(c j:O)|=j:=by unfold c;split<;>simp
 let H:=h (c j)<|((CL.2 N).t L).t V.ge;let w:Pt:=((P x).1+(c j:O),(P x).2);let q:AP w (u,(P x).2)=|(P x).1-u|-j:=by simp[AP,w,sZ,Az,b7];unfold c;split<;>push_cast<;>grind
 refine⟨e _,(BK (P<|p<|c j) w<|P x).t ?_,(BK (P<|p<|c j) w (u,(P x).2)).t ?_⟩;·rw[show AP w (P x)=j by simp[AP,w,V]];linarith
 ·linarith
end
section
variable{X Y I:Type*}
section
variable[b9 X][b9 Y]{l:dA I}{S:I->X}{v:I->Y}{K:cz Y}{x:X}{a b:Y}
def BV l (S:I->X)x:=l⊓comap S (𝓝 x)
def BZ l S (v:I->Y)(x:X):={z|MapClusterPt z (BV l S x) v}
lemma BG{p:I->Prop}:(∃ᶠ i in BV l S x,p i)↔∀U∈𝓝 x,∃ᶠ i in l,S i∈U/\p i:=by
 simp only[BV,frequently_iff,mem_inf_iff,mem_comap];constructor
 ·intro h U H T t;let⟨i,⟨j,k⟩,w⟩:=h ⟨T,t,S⁻¹' U,zP,rfl⟩;use i,j,k
 ·grind
lemma EI{l:dA I}{x:X}{H:I->X}(h:kp x l H):(BV l H x).NeBot:=by rw[BV,<-map_neBot_iff H,Filter.push_pull,inf_comm];exact h
lemma P[fX Y](h:fT K)(m:∀ᶠ i in l,v i∈K):fT<|BZ l S v x:=h.of_isClosed_subset isClosed_setOfPred_clusterPt λ_ H=>h.isClosed.mem_of_mapClusterPt H<|m.fm ku
def Mix (E:cz Y)(f g:Y->O):=∀a∈E,∀b∈E,∃z∈E,f z=f a/\g z=g b
lemma Mix.m{E:cz Y}{f g k:Y->O}{a b:O}(h:fT E)(c:c2 g)(u:Mix E f g)(w:Mix E f k)(s:∀t,k t=a*f t+b*g t) (A:a≠0)(B:b≠0){y z}(m:y∈E)(n:z∈E):f y=f z:=by
 let⟨x,H,l⟩:=h.exists_isMaxOn ⟨y,m⟩ c.continuousOn;let t{p q}(P:p∈E)(Q:q∈E):a*(f p-f q)/b<=0:=by let⟨i,I,M,N⟩:=u p P x H;let⟨j,J,R,T⟩:=w q Q i I;rw[show a*(f p-f q)/b=g j-g x by grind];exact i6.2<|l J
 grind[lA]
lemma m[fX Y](h:fT K)(m:∀ᶠ i in l,v i∈K){f g:Y->O}(c:c2 f)(d:c2 g){p q:O} (z:∀U∈𝓝 x,∀e:O,0<e->∃ᶠ i in l,S i∈U/\|f (v i)-p|<e/\|g (v i)-q|<e):∃a∈BZ l S v x,f a=p/\g a=q:=let r:kp (p,q) (BV l S x)<|λi=>(f<|v i,g<|v i):=Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 λe E=>BG.2 λU h=>(z U h e E).mono λ_ H=>⟨H.1,kx H.2.1 H.2.2⟩;let⟨U,u,t⟩:=mapClusterPt_iff_ultrafilter.1 r;let⟨a,_,H⟩:=h.bh (U.map v)<|m.fm<|u.t ku;let w:r4 v (U:dA I)<|𝓝 a:=H;⟨a,w.mapClusterPt.mono u,wF<|lU ((c.prodMk d).aE.tendsto.cp w) t⟩
end
variable{d r:N}{S:cz Pt}
abbrev c d:=c6 d->O
def row (v y:c d):=∑j,v j*y j
lemma OO(v:c d):c2<|row v:=by unfold row;fun_prop
def EZ v (F:Pt->c d)k x:=k*row v (F x)
def Eb (S:cz Pt)r (v:c d)m F:=∀s k:O,Chord r S (s•(1,m))<|EZ v F k
structure Wb(v w z:c d)(m n o a b:O):Prop where
 j:a≠0
 k:b≠0
 t:a+b=1
 Sl:a*m+b*n=o
 s:m≠n
 e:∀y,row z y=a*row v y+b*row w y
end
variable{d r:N}{S:cz Pt}{v w z:c d}{m n o a b:O}{F:Pt->c d}
lemma Wb.p(h:Wb v w z m n o a b)(q:0<r)(O:c3 S)(D:kl S) (c:f8 F S)(H:Eb S r v m F)(J:Eb S r w n F) (K:Eb S r z o F):∃P:Bi,∀x∈S,row v (F x)=V x P:=by
 let⟨P,p⟩:=i q (by change a*1*(b*n)-a*m*(b*1)≠0;grind[Mz (Mz h.j h.k)<|nZ.2 h.s.s]) O D (by unfold EZ row;fun_prop) (H _ 1) (J _<|b/a) (by
   let L:a•((1,m):Pt)+b•((1,n):Pt)=(1:R0)•(1,o):=by ext<;>simp[h.t,h.Sl]
   rw[show EZ v F 1+EZ w F (b/a)=EZ z F a⁻¹ by funext y;simp only[tQ,EZ,h.e];have:=h.j;field_simp,L];exact K _ _);use P,by simpa only[EZ,om] using p
variable{L I:Type*}{l:dA I}{t:I->Pt}{u:I->c d}{K:cz<|c d}{V':L->c d}{m':L->O}{distinguish:L->L->Prop}
structure Atlas(V:L->c d)(m:L->O)(P:L->L->Prop):Prop where
 s:∀a:c d,(∀i,row (V i) a=0)->a=0
 T:∀i,∃j k a b,P i j/\P i k/\Wb (V i) (V j) (V k) (m i) (m j) (m k) a b
lemma Atlas.i(A:Atlas V' m' distinguish)(h:fT K)(m:∀ᶠ i in l,u i∈K)(L:∀x∈S,kp x l t) (M:∀x∈S,∀i j,distinguish i j->Mix (BZ l t u x) (row<|V' i) (row<|V' j)):∃G:Pt->c d,f8 G S/\∀x∈S,r4 u (BV l t x)<|𝓝<|G x:=by
 choose! G g using λx (X:x∈S)=>(by let:(l⊓comap t (𝓝 x)).NeBot:=EI<|L x X;obtain⟨z,_,Z⟩:=h.exists_mapClusterPt_of_frequently ((m.fm ku).frequently:∃ᶠ i in BV l t x,u i∈K);exact⟨z,Z⟩:(BZ l t u x).Nonempty);let C (x)(X:x∈S)(y)(Y:y∈BZ l t u x):y=G x:=ek.1<|A.s _ λi=>by let⟨j,k,a,b,J,W,R⟩:=A.T i;simpa[row,mul_sub,SD] using ek.2<|Mix.m (P h m) (OO _) (M x X i j J) (M x X i k W) R.e R.j R.k Y<|g x X
 let R (x)(X:x∈S):r4 u (BV l t x)<|𝓝<|G x:=h.tendsto_nhds_of_unique_mapClusterPt (m.fm ku)<|λy _=>C x X y;refine⟨G,λx X=>r8.2 λU H=>?_,R⟩;let⟨V,Z,T⟩:=(hasBasis_nhds_closure _).mem_iff.1 H;let⟨W,w,_,⟨Q,q,M⟩,Y⟩:=eventually_inf.1<|(R x X).ev Z;exact f2 c5 ((eventually_eventually_nhds.2 q).fm c4) λy A B=>T<|isClosed_closure.mem_of_mapClusterPt (g y A)<|f2 (Filter.Eventually.fm ku w) ((sf.2 kz).ev B) λ_ a b=>subset_closure<|Y _ ⟨a,M b⟩
lemma Atlas.p(A:Atlas V' m' distinguish)(h:0<r)(O:c3 S)(D:kl S)(c:f8 F S)(H:∀i,Eb S r (V' i) (m' i) F):∃G:c6 d->Bi,∀x∈S,∀j,F x j=V x (G j):=(λs (A:∀i,∃P:Bi,∀x∈S,row (V' i) (F x)=V x P)=>let T:=uB λx:S=>(V x.1).toLinearMap;let f (j:c6 d):S->R0:=λx=>F x j;let H (j):f j∈uZ T:=by_contra λe=>let⟨b,B,E⟩:=r0 e kH;B (cF (s (b∘f) (λi=>by let⟨P,U⟩:=A i;let u:b (T P)∈(uZ T).map b:=⟨T P,⟨P,rfl⟩,rfl⟩;rw[E,rX,<-show∑j,V' i j•f j=T P by funext x;simp only[sa,tS,sE];exact U _ x.2,eY] at u;simpa only[Mm,sE,row,Cy] using u)) j);by choose G g usingλj=>uX.1<|H j;exact⟨G,λx X j=>cF (g j).s ⟨x,X⟩⟩) A.s<|λi=>let⟨j,k,a,b,_,_,R⟩:=A.T i;R.p h O D c (H i) (H j)<|H k
end QF
end
section
open QF
namespace RC.FR.Sw
open Ay RD
variable{ι:Type*}{F:dA ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.W d}{w:Vw}{J K:N}
namespace Air
lemma h{u v:Pt}(h:QF.l u v≠0):∃T:EM,T u=(1,0)/\T v=(0,1):=by
 let L:Pt≃ₗ[O] Pt:=
  {toFun:=λx=>((QF.l u v)⁻¹*QF.l x v,(QF.l v u)⁻¹*QF.l x u)
   invFun:=λx=>x.1•u+x.2•v
   right_inv:=by intro x;simp_all[QF.l];grind
   left_inv:=λx=>by simpa[ax,aD] using JA 0 x u v h
   map_add':=λx y=>by ext<;>simp[QF.l]<;>ring
   map_smul':=λc x=>by ext<;>simp[QF.l]<;>ring};exact⟨L.toContinuousLinearEquiv,by change(_,_)=_;unfold QF.l at*;grind,by change(_,_)=_;unfold QF.l at*;grind⟩
lemma Gy(H:P.Gm){i j:B.J}(w:B.Sl i≠B.Sl j):∃T:EM,T (P.t i)=(1,0)/\T (P.t j)=(0,1):=h<|by rw[H.V,H.V];change P.p i*(B.Sl j*P.p j)-B.Sl i*P.p i*P.p j≠0;grind[Mz (Mp (H.b i)<|H.b j).a9 _]
def tK (B:RD S)(M:EM)(p:B.n):=M<|Ix p.1
lemma XR(x y:Pt):‖x-y‖<=AP x y/\AP x y<=2*‖x-y‖:=by grind[AP,p6,p8,p7,O.a5]
lemma cx(M:EM)(D:O):∃k:N,∀{p q:Idx}{n:N},AP (M<|Ix p) (M<|Ix q)<=D*n->p∈Y9 q (k*n):=by let⟨k,h⟩:=eg<|‖M.symm.toContinuousLinearMap‖*D;use k,λ{p q n}a=>iL.1 ?_;let e:=(XR ..).1.t a;rw[<-Ms,<-iX] at e;let g:‖M.symm<|M<|Ix<|p-q‖<=‖M.symm.toContinuousLinearMap‖*‖M<|Ix<|p-q‖:=M.symm.toContinuousLinearMap.le_opNorm _;rw[M.symm_apply_apply] at g;exact g.t<|(Y6 e<|Nn _).t<|by grind[jV,Y7]
abbrev ZV (B:RD S)M:=(by
 let⟨k,H⟩:=cx M 100;use Cp k,Mq _,λc n N s e=>?_;rcases s.al with w|⟨p,h⟩;·rw[w,k3,Cz];exact mn (Mq _).le<|Sn _
 apply Ln _<|bX k N p.1;exact CL.2<|cO _ λz Z=>by grind[AP,tK] qB.injOn:∃K:O,0<K/\GJ (tK B M) K)
def ag (B:RD S)r p:=B.rA p r
def Hn (T:EM)(P:B.Ph D)i:=‖T (P.t i)-((1:O),0)‖<=1/32
lemma Kq(P:B.Ph D)(Z:B.Rt)(G:Sh D.T)(T:EM):∀ᶠ j in aT,∃m:N0,∀s≥m,∀p:B.n,∀r,¬B.ba G j p.1->Hn T P (B.rA p r)->JH (tK B<|P.A.trans T) s (ag B r) p:=by
 let M:=P.A.trans T;let C:=‖M.toContinuousLinearMap‖;let b:=(Mh L a)⁻¹;let⟨N,H⟩:=eg<|256*C;let q:0<=C:=Nn _;let W:=by simpa using dZ.cm<|C*b
 apply f1<|W.ev<|gm (show(0:O)<1/64 by norm_num);intro j J;refine⟨xL N<|G.stt j,λs h p r A E=>?_⟩;let i:=(p,r);refine wk (Z.pt i) (Z.J i) (Z.p i) ?_;intro k Q;let K:(s:O)<=k.natAbs:=xJ Q;let w:=MT P.goo Z (i:=i) A<|(lr _ _).t<|h.t<|xF K;let f:=Ix<|(Z.pt i k).1-p.1;let c:=b•B.ve D (B.rA p r);let U:=(M.toContinuousLinearMap.le_opNorm _).t<|Y6 w q;let e:=((1:O),(0:O));let V:‖(k:O)•(M c-e)‖<=|(k:O)| *(1/32):=by rw[Ns,O.a5];exact Y6 E<|AN _
 let l:‖M f-(k:O)•e‖<=|(k:O)|/16:=by rw[show M f-(k:O)•e=M (f-(k:O)•c)+(k:O)•(M c-e) by rw[Ms,Mm,Ss];abel];apply(bW _ _).t;apply(aA U V).t;let v:=H.le.t<|(CL.2<|(LX _ _).t h).t Q;linarith[v,Y6 J.le<|AN (k:O)]
 apply(XR _ _).2.t;rw[show((tK B M p).1+(k:O),(tK B M p).2)=tK B M p+(k:O)•e by ext<;>simp[e],<-sub_sub,tK,tK,<-Ms,<-iX];exact(Y6 l (zA:(0:O)<=2)).t zD
def CF (T:EM):EM:=T.trans<|wQ O O O
def loc (P:B.Ph D)n p:=P.r 0 n p
abbrev Xc (T:EM)(P:B.Ph D)x{n}(h:0<n)p:=(by rw[<-show (n:O)•T (loc P n p.1)=tK B (P.A.trans T) p by rw[loc,Ph.r,Sz,Mm,b1 (zR:(n:O)≠0)];rfl];simp[AP,p4,sE,<-mul_sub,Am,N.abs_cast,Ma]:AP (tK B (P.A.trans T) p) ((n:O)•T x)=(n:O)*AP (T<|loc P n p.val) (T x))
abbrev Kt{f}{c}(h:HG (B.cls f) c)C:=(by
  refine eT.2 λe E=>?_;let⟨k,K⟩:=Wi.w J h C<|Hp E;apply f1<|ET k;intro t T;apply f2 K<|(Eg 0).fm UL;intro n H N;refine oL (b:=(#((Y9 0<|J*n).filter _):O)) ?_<|H.tl<|dq zG zR;refine CL.2<|Cl<|nH _ λq _ M x X F=>?_;unfold cls at F;split at F;next b=>exact M ⟨⟨q+x,b⟩,bx T<|QY q X,F⟩
  exact zP:∀ᶠ i in Ty J,∃p:B.n,p.val∈Y9 i.2.2 i.1/\0<f p)
def Tk (B:RD S)J (u:N->B.n->Prop):=∃c:O,0<c/\∀ᶠ n:N in U,∃E:bJ B.n,c*(n:O)^2<=#E/\∀p∈E,p.1∈Y9 0 (J*n)/\u n p
lemma Hk{u:N0->B.n->Prop}(h:∃ᶠ i in Ty J,∃p:B.n,p.1∈Y9 i.2.2 i.1/\u i.2.1 p):Tk B (J+1) u:=by
 by_contra v;unfold Tk at v;push Not at v;let E n:=((bV id n).l B<|J+1).filter<|u n;let q:r4 (λn=>(#(E n):O)/(n:O)^2) U<|𝓝 0:=by refine qu.2 λe w=>?_;apply f2 (v e w)<|(Eg 0).fm UL;intro n a g;rw[de,Sz,bF zR,Di zR];by_contra! p;let⟨k,K,F⟩:=a (E n) p;rw[show k∈E n↔k.1∈Y9 0 ((J+1)*n)/\u n k by rw[mf,mN];rfl] at K;tauto
 apply h;apply nT;intro t;apply Ni<|aN q J t;apply f1<|(ET t).fm UL;intro n N q Q v h;let⟨p,P,R⟩:=h;apply v _ P;unfold E;rw[mf,mN];exact⟨dt LR N Q P,R⟩
lemma common{u:N->Idx->Prop}{c:O}(C:0<c)(h:∀ᶠ n:N in U,c*(n:O)^2<=(#((Y9 0<|J*n).filter<|u n):O)):∃ᶠ i in Ty J,u i.2.1 i.2.2:=λe=>let⟨t,T⟩:=(eT.1 e c C).ah;let⟨n,A,B⟩:=(h.a4 T).ah;zP
abbrev Jb{u}(h:Tk B J u):=(by let⟨c,C,H⟩:=h;exact common (u:=λn q=>∃p:B.n,p.1=q/\u n p) C<|f1 H<|λn w=>let⟨E,A,T⟩:=w;A.t<|CL.2 (cO _ (λp P=>mf.2 zP) qB.injOn):∃ᶠ i in Ty J,∃p:B.n,p.val=i.2.2/\u i.2.1 p)
section
variable{n:N}{r:F3}{c:O}{M E:bJ B.n}
def CQ L J c:=c/2/(2*HU L J J+1:O)
abbrev Cm L J (h:0<c):=(by unfold CQ;bound:0<CQ L J c)
lemma MO (Z:B.Rt) (r:F3) (N:0<n)(w:∀p∈E,p.1∈Y9 0 (J*n)) (e:c*(n:O)^2<=#E) (s:(#M:O)<=c/2*n^2):CQ L J c*n<=#((E\M).image<|ag B r):=by let U:(#E:O)<=#(E\M)+(#M:O):=xF card_le_card_sdiff_add_card;let H:=let E:=E\M;let w:∀p∈E,p.1∈Y9 0 (J*n):=λp a=>w _ (n1.1 a).1;(by let W:=bV id n;let H (l) (_:l∈E.image (ag B r)):#(E.filter λp=>ag B r p=l)<=(2*HU L J J+1)*n:=Ln (Cl<|λp P=>by let⟨a,b⟩:=mf.1 P;rw[mT,mN];use w p a,r,b)<|UA (w:=W) Z l N J;exact_mod_cast card_le_mul_card_image E _ H:(#E:O)<=(2*HU L J J+1:O)*n*#(E.image<|ag B r));unfold CQ;rw[vq,DI zR];apply lu _ (zR:0<(n:O));linarith
def b (B:RD S)J n (M:bJ ..)r (h:B.J->Prop):=((bV id n).l B J\M).filter λp=>h<|ag B r p
abbrev Mw{h}{p}:=(by rw[b,mf,n1,mN];rfl:p∈b B J n M r h↔(p.val∈Y9 0 (J*n)/\p∉M)/\h (ag B r p))
end
lemma ME (h:B.Rh G) (J:N){e:O}(E:0<e):∀ᶠ j in aT,∀{w:Τ->Prop},(∀ᶠ i in Ty J,w i)->∀ᶠ t:N in aT,∀ᶠ n:N in U,∃M:bJ B.n,(#M:O)<=e*(n:O)^2/\ ∀p:B.n,p.1∈Y9 0 (J*n)->p∉M->¬B.ba G j p.1/\w (t,n,p.1):=by
  let H:r4 (λj=>8*((J:O)+1)^2*Dy j) aT<|𝓝 0:=xS<|dZ.const_mul<|8*((J:O)+1)^2;apply f2 h.sparse<|H.ev<|gm<|Hp E;intro j A b;let⟨c,C,R⟩:=A;intro w W;apply f1<|eT.1 W _<|Hp E;intro t T;apply f2 T<|(EU (λ_=>gN _) R.1 C (DY _) J).fm UL;intro n Q Y;let V:=(Y9 0<|J*n).filter λp=>¬w (t,n,p);let X:=(Y9 0<|J*n).filter<|B.ba G j;let M:=(X∪V).subtype λq=>S.V<|S.A B.root q;use M,?_,λp hp m=>?_
  · let u:(#M:O)<=(#X:O)+(#V:O):=by exact_mod_cast (cO qA (λ_ a=>nR.1 a) qB.injOn).t<|m5 X V
    rw[gu] at Y;let Y':=Y.t<|Y7 b.le<|Sn _;linarith
  ·let P:=λa=>m<|nR.2 a;use λa=>P<|lh.2 (.inl<|mf.2 ⟨hp,a⟩),sn λa=>P<|lh.2 (.inr<|mf.2 ⟨hp,a⟩)
section
variable{T:EM}{x:Pt}{R:O}{n s:N}{M E:bJ B.n}{r:F3}{h:B.J->Prop}
def IQ (B:RD S)J T (x:Pt)n s R M E r h:=dy (tK B T) s (ag B r) (b B J n M r h) M x R/\∀i∈(E\M).image<|ag B r,EG (tK B T) (ag B r) (b B J n M r h) x R i
def center (P:B.Ph D)(i:Τ):=loc P i.2.1 i.2.2
end
def wu (P:B.Ph D)J T x r (h:N->B.J->Prop):=(∀n i,h n i->Hn T P i)/\∀b:O,0<b->Tk B (J+1) λn p=>AP (T<|loc P n p.1) (T x)<=b/\h n (ag B r p)
lemma jo(Z:B.Rt)(H:B.Rh G)(A:rk P.A<=J){T:EM}{x:Pt}{r u:F3}{h g:N0->B.J->Prop} (X:‖x‖<3)(I:wu P J T x r h)(Y:wu P J (CF T) x u g) {V:cz Pt}(v:V∈𝓝 x):∃ᶠ i in Ty J,center P i∈V/\(∃p:B.n,p.1∈Y9 i.2.2 i.1/\h i.2.1 (ag B r p))/\∃q:B.n,q.1∈Y9 i.2.2 i.1/\g i.2.1 (ag B u q):=by
 let⟨b,K,o⟩:∃b:R0,0<b/\∀y,AP (T y) (T x)<=18*b->y∈V/\‖y‖<=3:=(let⟨d,D,W⟩:=qw.1
  <|(show r4 T.symm (𝓝<|T x)<|𝓝 x by simpa using T.symm.continuous.aI<|T x).ev<|r2 v<|continuous_norm.aE.ev<|gm X;⟨d/19,zR,λy A=>by let F:=W (by rw[DQ];linarith[(XR (T y)<|T x).1]);rw[T.symm_apply_apply] at F;exact⟨F.1,F.2.le⟩⟩);let⟨c,C,E⟩:=I.2 _ K;let⟨d,D,W⟩:=Y.2 _ K;let⟨L',hl,hp⟩:=ZV B<|P.A.trans T;let e:=min (c/2)<|min (d/2)<|CQ L (J+1) c*CQ L (J+1) d/(4*L');obtain⟨j,Q,⟨m,R⟩,k,S⟩:=((ME H J<|show 0<e by have:=Cm L (J+1) C;have:=Cm L (J+1) D;positivity).a4
 <|(Kq P Z G T).a4<|Kq P Z G<|CF T).ah;let s:=xL m k;let⟨N,O⟩:=cx (P.A.trans T) 16;intro F;let⟨t,tm,MS⟩:=((ET<|N*(s+1)).a4<|Q F).ah;let⟨n,⟨E',F',B'⟩,⟨W',U',D'⟩,⟨M,ma,M'⟩,n'⟩:=(E.a4<|W.a4
 <|MS.a4<|(Eg 0).fm UL).ah;let φ(T':EM)(i:F3)(f:B.J->Prop)(E:FS B.n)(W:∀y,AP (T' y) (T' x)=AP (T y) (T x)) (By:∀(p:B.n) r,¬B.ba G j p.1->Hn T' P (B.rA p r)->JH (tK B<|P.A.trans T') s (ag B r) p) (ang:∀i,f i->Hn T' P i)(Ini:∀p∈E,AP (T'<|loc P n p.1) (T' x)<=b/\f (ag B i p)):=(by
  let l(p:B.n)(z:AP (tK B (P.A.trans T') p) ((n:R0)•T' x)<=18*(n*b)):p.1∈Y9 0 (J*n):=by rw[Xc T' P x n' p,W,Mc] at z;exact bx (nM _ A)<|sR (P:=P) n' (o _<|LO z (zR:0<(n:R0))).2
  constructor;·intro p a;let⟨⟨E,m⟩,Q⟩:=Mw.1 a;refine⟨By p _ (M' p E m).1<|ang _ Q,λz e k d=>?_⟩;by_contra v;exact d<|Mw.2 ⟨⟨l z k,v⟩,e.s▸Q⟩
  intro k I;obtain⟨p,H,rfl⟩:=mi.1 I;let⟨P₀,Q⟩:=n1.1 H;let⟨u,v⟩:=Ini _ P₀;let d:AP (tK B (P.A.trans T') p) ((n:R0)•T' x)<=n*b:=by rw[Xc T' P x n' p];exact Y6 u<|cn _
  exact⟨p,Mw.2 ⟨⟨l p<|d.t<|by linarith[nf (tK B (P.A.trans T') p)<|(n:R0)•T' x],Q⟩,v⟩,rfl,d⟩:IQ B J (P.A.trans T') ((n:R0)•T' x) n s (n*b) M E i f);let l:=φ T r (h n) E' (λ_=>rfl) (R s (LX ..)) (I.1 n)<|λp a=>(B' p a).2;let z:=φ (CF T) u (g n) W' (λ_=>aD ..) (S s (lr ..)) (Y.1 n)<|λp a=>(D' p a).2;let ms (a)(k:e<=a):=ma.t<|Y7 k<|Sn _;let a:=CQ L (J+1) c;let y:=CQ L (J+1) d;have:0<a:=Cm L (J+1) C;have hY:0<y:=Cm L (J+1) D;let P₀:=MO Z r n' (λp a=>(B' p a).1) F'<|ms _<|Mn _ _;let Q₀:=MO Z u n' (λp a=>(D' p a).1) U'<|ms _<|(ml _ _).t<|Mn _ _;let V₀:2*L'*(#M:R0)<a*n*(y*n):=by let w:=Y6 (ms _<|(ml _ _).t<|ml _ _) (zR:(0:R0)<=4*L');rw[<-jV,MD _ (zR:4*L'≠0)] at w;change 4*L'*_<=a*y*_ at w;linarith only[w,show 0<a*y*(n:R0)^2 by positivity]
 let⟨_,_,_,_,p,hp',q,hq',_,_,u,U⟩:=IK hl.le hp l.1 z.1 _ _ l.2 (λi a=>let⟨p,G,A,S⟩:=z.2 i a;⟨p,G,A,(KJ _ p _).ge.t S⟩)
 <|V₀.te<|Ml P₀ Q₀ (mn hY.le<|cn _) zR;let PE:AP (tK B (P.A.trans T) p) ((n:R0)•T x)<=18*(n*b):=by unfold PE at u;linarith[nf (tK B (P.A.trans T) p)<|tK B (P.A.trans T) q,nf (tK B (P.A.trans T) q)<|(n:R0)•T x]
 rw[QF.BT] at U;let⟨⟨P₁,P₂⟩,P₃⟩:=Mw.1 hp';rw[Xc T P x n' p,Mc] at PE;refine(M' p P₁ P₂).2 ⟨(o _<|LO PE (zR:0<(n:R0))).1,⟨p,?_,P₃⟩,q,bx tm<|O ?_,(Mw.1 hq').2⟩;·simp[Mx]
 ·push_cast;exact U
abbrev Bq J (P:B.Ph D)(x:Pt):=BV (Ty J) (center P) x
lemma trn{u:N0->N0}(s:Sv P G U<|bV u)(J:N0)(x:Pt){e:O}(h:0<e):∀ᶠ i in Bq J P x,∀p:B.n,p.1∈Y9 i.2.2 i.1->vE ((bV u i.2.1).sit P p) x<e/\vE (loc P i.2.1 p.1) x<e:=by
 let E:0<e/3:=zR;let w:∀ᶠ i in Ty J,‖P.A.toContinuousLinearMap‖*i.1/i.2.1<e/3/\i.1<=i.2.1:=eT.2 λb C=>.of_forall λt=>(let Q:r4 (λn:N0=>‖P.A.toContinuousLinearMap‖*(t:O)/n) U<|𝓝 0:=(TA.ai _).a1 UL;f3 (Q.ev<|gm E) ((ET t).fm UL) ((Eg 0).fm UL) λn A B N=>by simp only[A,B,and_self,not_true_eq_false,filter_false,k3,Cz];positivity);refine f2 ((tendsto_iff_comap.mpr inf_le_right).eventually<|Metric.ball_mem_nhds _ E) (((eT.2 λε hε=>.fa λT=>f1 ((Eg 0).fm UL)<|λR hR=>by simp_all:∀ᶠ x in Ty J,x.2.2∈Y9 0 (J*x.2.1)).and<|w.and<|by simpa only[Vw.pos,bV,loc] using(TG J).eventually<|s.Cls (J+1) E).filter_mono inf_le_left) λi a b=>?_;intro p v;let⟨q,⟨t,n⟩,m⟩:=b;let H:=(kD P i.2.1 v).tl t;let M:p∈(bV u i.2.1).l B (J+1):=by rw[mN];exact dt (J:=J) (N:=J+1) LR n q v
 let V:=m p M;let X:=(Dt (loc P i.2.1 p.1) (center P i) x).tl<|kJ H a;use (Dt _ (loc P i.2.1 p.1) _).tl<|(add_lt_add_of_le_of_lt V X).trans_eq zO,X.trans<|xK h
lemma AY(H:P.Gen v){l}(L:B.lV D l){e:O}(E:0<e):∀ᶠ i in Ty J,∃p:B.n,p.1∈Y9 i.2.2 i.1/\B.lV D (ag B (B.rol l) p)/\vE (P.f v<|ag B (B.rol l) p) (P.f v l)<e:=by
 obtain⟨c,u,W⟩:=H.b _ (bm (P.f v l) e) (CB ..);apply f1<|Kt (J:=J) u<|W (λ_=>LX _ _) l rfl L<|bZ _ E;intro i a;let⟨p,h,t⟩:=a;split at t;next v=>use p,h,P.goo.s v _,bP.1 t
 grind
def ec J (P:B.Ph D)(v:B.W d)x (u:Τ->QF.c d)(f:N->B.J->O):=∀e:O,0<e->∀ᶠ i in Bq J P x,∀p:B.n,p.1∈Y9 i.2.2 i.1->∀r,B.lV D (ag B r p)->|f i.2.1 (ag B r p)-row (v<|ag B r p) (u i)|<e
def Aw ρ (Q:N->Lv B D->cw O)x n l:=if h:B.lV D l then sg ρ (Q n ⟨l,h⟩) x else 0
lemma pe{h:N->N}{u:Τ->QF.c d}{A:Cu P G}{Q:N->Lv B D->cw O}(s:Sv P G U<|bV h)(x:Pt)(b:∀ᶠ n in U,∀l,Z2.BD 1<|Q n l) (f:∀e:O,0<e->∀ᶠ i in Ty J,A.i h Q v 1 i (u i) e):ec J P v x u<|Aw A.ρ Q x:=by intro e E;let V:0<e/3:=zG;let⟨y,Y,w⟩:=Qq A.ρ V;filter_upwards[trn s J x Y,((f _ V).a4<|(TG J).ev b).fm ku] with i R C;intro p a r H;let⟨F,L⟩:=C;let q:=F p zP r H;rw[A.FL H] at q;rw[Aw,Df H];apply oL (Al ..);apply(aA (w _ zP x _<|(dc _ _).trans_le zP) q).tl;linarith
section
variable{R:cz<|QF.c d}{u:Τ->QF.c d}{f:N->B.J->O}{x:Pt}{l:B.J}{T:EM}{e:O}{I:N->N}
lemma Je(V:fT R)(j:∀i,u i∈R)(s:Sv P G U<|bV I)(g:P.Gen v)(p:ec J P v x u f)(L:B.lV D l)(w:T (P.t l)=(1,0)) {a}(Z:a∈BZ (Ty J) (center P) u x)(E:0<e):∃h:N0->B.J->Prop,wu P J T x (B.rol l) h/\∀ᶠ i in Bq J P x,(∃z:B.n,z.1∈Y9 i.2.2 i.1/\h i.2.1 (ag B (B.rol l) z))->|row (v l) (u i)-row (v l) a|<e:=by
 let Q:0<e/6:=zR;let h(n:N0)(k:B.J):=B.lV D k/\Hn T P k/\∀y∈R,|f n k-row (v k) y|<e/6->|row (v l) y-row (v l) a|<e;refine⟨h,⟨λ_ _ W=>W.2.1,λb hb=>Hk ?_⟩,f1 (p _ Q)<|λi R H=>let⟨z,t,y,_,n⟩:=H;n _ (j i)<|R z t _ y⟩;let F:=P.f v l;let t(z:Ft d):=‖T (z.2.2,z.2.1*z.2.2)-((1:O),0)‖;let K:∀ᶠ z in 𝓝 F,∀y∈R,|row z.1 y-row (v l) y|<e/6:=V.eventually_forall_of_forall_eventually (λy _=>(show c2<|λz:Ft d×QF.c d=>|row z.1.1 z.2-row (v l) z.2| by unfold row;fun_prop).aE.ev<|gm<|by simp[F,Ph.f,Q]);let⟨δ,C,D⟩:=qw.1<|(show c2<|λz=>AP (T z)<|T x by unfold AP;fun_prop).aE.ev<|gm (show AP (T x) (T x)<b by simpa[AP]);let⟨d,c,m⟩:=qw.1<|((show c2 t by unfold t;fun_prop).aE.ev<|gm<|show t F<1/32 by rw[show t F=‖T (P.t l)-((1:O),0)‖by rw[s.c.V];rfl,w];simp).a4 K;let N:=kO.1 Z _<|(OO<|v l).aE.ev (qx _ Q)|>.mono λy h=>(de _ _).s▸h
 apply ((N.and_eventually<|(trn s J x C).a4<|(p _ Q).a4<|(AY g L c).fm ku).filter_mono ku).mono;intro i⟨q,M,r,z,u,b,w⟩;let⟨d,S⟩:=m w;refine⟨z,u,(D (M z u).2).le,b,by rw[Hn,s.c.V];exact d.le,λy Y A=>?_⟩;let z₀:=r z u (B.rol l) b;let k:=ag B (B.rol l) z;let U:∀y∈R,|row (v k) y-row (v l) y|<e/6:=S;grind[U _<|j i,U y Y]
lemma xG(V:fT R)(j:∀i,u i∈R)(s:Sv P G U<|bV I)(g:P.Gen v)(p:ec J P v x u f)(Z:B.Rt)(H:B.Rh G)(A:rk P.A<=J) (X:‖x‖<3){k}(L:B.lV D l)(K:B.lV D k)(t:B.Sl l≠B.Sl k):Mix (BZ (Ty J) (center P) u x) (row<|v l)<|row<|v k:=λa c b d=>let⟨T,F,G⟩:=Gy s.c t;m V ze (OO _) (OO _)<|λW w e C=>let⟨h,Q,q⟩:=Je V j s g p L F c C;let⟨z,R,r⟩:=Je V j s g p K (show CF T (P.t k)=(1,0) by change(T _).swap=_;rw[G];rfl) d C;let y:=(BG).2<|λ_ u=>jo Z H A X Q R u;BG.1 ((y.and_eventually<|q.a4 r).mono λ_ i=>zP) W w
end
lemma Fll{x:Pt}(P:B.Ph D) (A:rk P.A<=J)(X:‖x‖<3):kp x (Ty J)<|center P:=by
  apply kO.2;intro V h;let y:=P.A.symm x;let H:Tendsto P.A (𝓝 y)<|𝓝 x:=by simpa[y] using P.A.continuous.tendsto y
  let⟨e,w,F⟩:=Metric.eventually_nhds_iff.mp<|H.ev<|inter_mem h<|continuous_norm.continuousAt.ev<|gm X;let c:=e/2;let C:=Hp w;apply common (u:=λn p=>loc P n p∈V)<|So C;apply f1<|((TA (R:=O)).ev<|Eg<|3/c).fm UL;intro n W;let N:0<n:=by exact_mod_cast (Lo (zR:0<3/c) W.le)
  let k:=⌊c*n⌋₊;let q:=KR<|(n:O)•y;let iZ:=(div_lt_iff₀' C).1 W;let nk:(k:O)<=c*n:=N0.floor_le zR;let v:c^2*(n:O)^2<=(#(Y9 q k):O):=by rw[rx,<-mw];push_cast;apply pW zR;linarith[N0.lt_floor_add_one<|c*n]
  apply v.t;refine CL.2<|Cl ?_;intro p h;let M:vE ((n:O)⁻¹•Ix p) y<e:=by let B:=iL.mpr h;rw[iX,<-DQ] at B;let L:=(Nl _).t<|NC<|(n:O)•y;rw[<-DQ] at L;rw[<-iV (zR:(n:O)≠0) y,dist_smul₀,norm_inv,Real.norm_eq_abs,N0.abs_cast,<-jt,Di zR];unfold c at*;linarith[(Dt _ _ _).t<|aA B L]
  let U:loc P n p∈V/\‖loc P n p‖<3:=by rw[loc,Ph.r,Sz,<-Mm];exact F M
  exact mf.2 ⟨bx (nM n A)
   <|sR (P:=P) N U.2.le,U.1⟩
lemma DK(A:Cu P G){x:Pt}(X:x∈Mt.V A.ρ):‖x‖<3:=by let h:=nq x;change 0<A.ρ^2-x.1^2-x.2^2 at X;unfold Bw at h;nlinarith[A.UP]
lemma e(P:B.Ph D)(Z:B.Rt)(H:B.pN D v)(R:B.RR D v):Atlas (vec D v) (Sl B D)<|λi j=>B.Sl i.1≠B.Sl j.1:=by
 refine⟨λa h=>H a<|λi hi=>h ⟨i,hi⟩,?_⟩;intro l;let⟨p,Q,A⟩:=Z.x P.goo l.2;let m:=B.Sl∘B.rA p;let F (i):=v<|B.rA p i;let r:=B.rol l.1;let E:vR P ⟨p,Q⟩ r=l:=qy A;let I:IJ m:=P.bw.l _;let⟨s,t,W,Y,U⟩:=(show∀i:F3,∃j k,i≠j/\i≠k/\j≠k by decide) r;let b:=(m t-m r)/(m s-m r);let D:=nZ.2<|I.ne W.s;let N:=fo (nZ.2<|I.ne Y.s) D;let M:(1-b)*m r+b*m s=m t:=by unfold b;field_simp;ring
 rw[<-E];refine⟨vR P ⟨p,Q⟩ s,vR P ⟨p,Q⟩ t,1-b,b,I.ne W,I.ne Y,nZ.2 λw=>I.ne U<|by have:=(d5 D).1 w;linarith,N,aC _ _,M,I.ne W,λy=>?_⟩;change row (F t) y=(1-b)*row (F r) y+b*row (F s) y;unfold row;rw[n5,n5,<-Sa];apply um rfl;intro j _;let f (i):F i j=F 0 j+(m i-m 0)/(m 1-m 0)*(F 1 j-F 0 j):=by
  fin_cases i;·simp
  ·simp[Ds<|nZ.2<|I.ne<|show(1:F3)≠0 by decide]
  ·exact dJ (R p Q j)<|I.ne<|by decide
 rw[f t,f r,f s,<-M];ring
abbrev KO (A:Cu P G)(Z:B.Rt)(S:B.Rh G)H R (V:P.Gen v){n:N->N}(s:Sv P G U<|bV n)h{u}{C:O}(c:0<C)(b:∀i j,|u i j|<=C)(F:∀x∈Mt.V A.ρ,∃f,ec J P v x u f):=(by
 let K:=cB (0:QF.c d) C;let Q:∀i,u i∈K:=λi=>Mb.2 (by rw[dz,ni c.le];exact λj=>by simpa using b i j);let I:fT K:=iB ..;apply(e P Z H R).i I ze
 <|λx X=>Fll P h<|DK A X;exact λx X i j k=>let⟨f,g⟩:=F _ X;xG I Q s V g Z S h (DK A X) i.2 j.2 k:∃Y:Pt->QF.c d,ContinuousOn Y (Mt.V A.ρ)/\∀x∈Mt.V A.ρ,Tendsto u (Bq J P x)<|𝓝<|Y x)
section
variable{X:Type*}
def t (E:N->bJ X):dA<|N×X:=IP U E Prod.mk (λi=>i)<|f1 ((Eg 0).fm UL) λn h=>zR
variable{E:N->bJ X}{p:N×X->Prop}
lemma s:(∀ᶠ i in t E,p i)↔∀c:O,0<c->∀ᶠ n:N in U,(#((E n).filter λl=>¬p (n,l)):O)<c*n:=Iff.rfl
lemma Cd:(∃ᶠ i in t E,p i)↔∃c:O,0<c/\∀ᶠ n:N in U,∃V:bJ X,c*n<=(#V:O)/\∀l∈V,l∈E n/\p (n,l):=(by
 rw[s];push Not;constructor;·rintro⟨c,C,H⟩;use c,C,H.m λ_ V=>⟨_,V,λ_ h=>mf.1 h⟩
 rintro⟨c,C,H⟩;use c,C,H.m λ_ W=>let⟨_,h,j⟩:=W;h.t<|CL.2<|Cl λl a=>zP:(¬∀ᶠ i in t E,¬p i)↔_)
lemma GX(h:∀ᶠ n in U,∀l∈E n,p (n,l)):∀ᶠ i in t E,p i:=by rw[s];intro c C;apply f2 h<|(Eg 0).fm UL;intro n H N;rw[filter_eq_empty_iff.2<|λl a k=>k<|H l a,k3,Cz];positivity
variable{T:N->N}
abbrev HZ B (G:Sh D.T)K T:=λn=>(bV T n).b G B K
abbrev ES B (G:Sh D.T)K T:=t<|HZ B G K T
def Gv (P:B.Ph D)(v:B.W d)(T:N->N)(i:N×Lv B D):Ft d:=(v i.2.1,B.Sl i.2.1,(bV T i.1).off P i.2.1)
def line m (x:Pt):=x.2-m*x.1
end
section
variable{ν:N->N}
variable{u:N×Lv B D->Prop}{x:Pt} in
lemma Uy(s:Sv P G U<|bV ν)(Z:B.Rt)(A:J+1<=K)(j:rk P.A<=J)(g:P.Gen v)(X:‖x‖<3){l:B.J}(w:B.lV D l):kp (v l,B.Sl l,line (B.Sl l) x) (ES B G K ν)<|Gv P v ν:=by refine kO.2 λU h=>(by obtain⟨c,C,H⟩:=Hk (u:=λn p=>∃a:B.lV D<|ag B (B.rol l) p,Gv P v ν (n,⟨_,a⟩)∈U)<|?_;refine Cd.2 ⟨_,Cm L (J+1) C,?_⟩;apply f3 H ((s.b K).ev<|gm<|Hp C)<|(Eg 0).fm UL;intro n q m N;obtain⟨E,e,W⟩:=q;let M:=BN (bV ν n) G B K;let V:=(HZ B G K ν n).filter λl=>Gv P v ν (n,l)∈U;refine⟨V,?_,λl a=>mf.1 a⟩;change (#M:O)/(n:O)^2<c/2 at m;let b:=MO (M:=M) Z (B.rol l) N (λp a=>(W p a).1) e ((Di zR).1 m).le;apply b.t;apply CL.2;apply Ln _<|m4 (s:=V) (f:=qA);apply Cl;intro l L;obtain⟨p,v,rfl⟩:=mi.1 L;obtain⟨P,Q⟩:=n1.1 v;obtain⟨U,H,w⟩:=W p P;have I:p∈(bV ν n).l B K:=mN.2<|bx (nM _ A) U;let F:=λa=>Q<|mB.2 ⟨I,a⟩;exact mi.2 ⟨⟨_,H⟩,mf.2 ⟨MP.2<|MA.2 ⟨H,(p,B.rol l),rfl,I,F⟩,w⟩,rfl⟩);let f (z:Ft d×Pt):=(z.1.1,z.1.2.1,line z.1.2.1 z.2);let⟨e,E,Q⟩:=qw.1<|((show c2 f by unfold f line;fun_prop).aI (P.f v l,x)).ev h;let:(Bq J P x).NeBot:=EI<|Fll P j X;apply(((trn s J x E).a4<|(AY g w E).fm ku).frequently.filter_mono ku).mono;intro i⟨M,p,Y,H,F⟩;use p,Y,H;let k:=ag B (B.rol l) p;let y:=(bV ν i.2.1).sit P p;let R:=Q (y:=(P.f v k,y)) (by rw[pR];exact kx F (M _ Y).1);change(v k,B.Sl k,line (B.Sl k) y)∈U at R;unfold line k ag y at R;rw[Vw.m _ P<|B.iA p<|B.rol l,add_sub_cancel_left] at R;exact R
variable{b:Ft d}{Q:N->Lv B D->cw O}{x:Pt}{u:Τ->QF.c d}{y:QF.c d}{f:N->B.J->O}
abbrev kG (P:B.Ph D)G K ν v (b:Ft d):=BV (ES B G K ν) (Gv P v ν) b
lemma aj(s:Sv P G U<|bV ν)(Z:B.Rt)(A:rk P.A<=J)(X:‖x‖<3)(M:b.2.1*x.1+b.2.2=x.2) (H:ec J P v x u f)(Q:r4 u (Bq J P x)<|𝓝 y):r4 (λi:N0×Lv B D=>f i.1 i.2.1) (kG P G K ν v b)<|𝓝<|row b.1 y:=by
 apply qu.2;intro e E;let t (r:Ft d×QF.c d):=row r.1.1 r.2;let⟨T,c,W⟩:=qw.1<|((show c2 t by unfold t row;fun_prop).aI (b,y)).ev<|qx _<|Hp E;by_contra h;rw[not_eventually] at h;let⟨i,⟨p,L,l,D,w,V⟩,F,k⟩:=(((let Y:=λi=>¬dist (f i.1 ↑i.2) (row b.1 y)<e/\dist (Gv P v ν i) b<T;let o:=h.and_eventually<|(tendsto_iff_comap.mpr inf_le_right).eventually<|Metric.ball_mem_nhds _ c;(by
  refine BG.mpr λW w=>?_;let⟨e,E,D'⟩:=Metric.mem_nhds_iff.mp<|inter_mem w<|continuous_norm.continuousAt.eventually<|gm X;let k (z:Ft d×O):Pt:=(z.2,z.1.2.1*z.2+z.1.2.2);let C:=(show Continuous k by unfold k;fun_prop).tendsto (b,x.1);rw[show k (b,x.1)=x from Prod.ext rfl M] at C;let⟨T,C',F⟩:=Metric.eventually_nhds_iff.mp<|C.eventually<|Metric.ball_mem_nhds _<|Hp E;let⟨a,ha,U⟩:=Cd.mp<|BG.mp o _<|Metric.ball_mem_nhds _ C';let⟨J₀,c,hc,Q⟩:=s.r Z K;let t:=min 1<|T/2;let p n (z:B.n):=center P (0,n,z.val)∈W/\∃l:Lv B D,B.inc l.val z/\Y (n,l);have K':Tk B J p:=by
    refine⟨a*(c*t)/3,zR,?_⟩;apply f4 U (Q t zR<|Mn _ _) (s.Cls J₀<|Hp E) s.pos;intro n I q f N;let⟨I,m,L⟩:=I;choose! V hit card goo using λl i=>q l.val (MP.mp (L l i).1) x.1<|(LX _ _).t<|X.le.t zA;refine⟨I.biUnion V,?_,?_⟩
    ·let h:=HN (I.biUnion V)<|I.image Subtype.val;rw[sum_image<|Subtype.val_injective.injOn] at h;let g:∑_∈I,c*t*(n:O)<=3*#(I.biUnion V):=(ss<|λl i=>(card l i).t<|CL.2<|Cl λz Z=>mf.2 ⟨mem_biUnion.2 ⟨l,i,Z⟩,(goo l i z Z).2.1⟩).t h;rw[sum_const,nm] at g;rw[vq,DI (zA:(0:O)<3)];nlinarith only[g,Y7 m (zR:0<=c*t*n)]
    intro z Z;obtain⟨l,i,j⟩:=mem_biUnion.mp Z;obtain⟨_,h,hx⟩:=goo l i z j;let y:=(bV ν n).sit P z;let S:=F (y:=(Gv P v ν (n,l),y.1)) (by rw[Prod.dist_eq,de];exact max_lt (L l i).2.1<|hx.trans_lt<|(ml _ _).trans_lt<|Hl C');rw[show k (Gv P v ν (n,l),y.1)=y from Prod.ext rfl ((bV ν n).m P h).symm] at S;have g:dist (loc P n z.val) y<=e/2:=by rw[dc];exact f z (mT.1<|hit l i j).1
    let P:=D'<|Metric.mem_ball.mpr<|(Dt _ y _).tl<|(add_lt_add_of_le_of_lt g S).trans_eq<|add_halves _;exact⟨bx (nM _ A)<|sR N P.2.le,P.1,l,h,(L l i).2.2⟩
  apply (Jb K').mono;rintro⟨t,n,q⟩ ⟨z,rfl,h,i⟩;exact⟨h,z,rfl,i⟩:∃ᶠ i in Bq J P x,∃p:B.n,p.val=i.2.2/\∃l:Lv B D,B.inc l.val p/\Y (i.2.1,l)))).and_eventually
 <|(H _<|Hp E).a4<|Q.ev<|qx _ c).exists;let g:=F p (by rw[L];simp[Mx])<|B.rol l.1;rw[ag,B.ir D] at g;let r:=W (y:=(Gv P v ν (i.2.1,l),u i)) (by rw[pR];exact kx V k);exact w ((Dt ..).tl
 <|(kJ (by rw[de];exact g l.2) r).trans_eq<|add_halves _)
def Law (A:Cu P G)ν v (Q:N->Lv B D->cw O)(Y:Pt->QF.c d):=∀b:Ft d,∀x∈Mt.V A.ρ,b.2.1*x.1+b.2.2=x.2->r4 (λi:N×Lv B D=>(Q i.1 i.2).eval x.1) (kG P G A.K ν v b)
   (𝓝<|row b.1<|Y x)
abbrev Zd (A:Cu P G)h (s:Sv P G U<|bV ν)Z (H:∀x∈Mt.V A.ρ,ec J P v x u<|Aw A.ρ Q x){F:Pt->QF.c d}(L:f8 F<|Mt.V A.ρ)(l:∀x∈Mt.V A.ρ,r4 u (Bq J P x)<|𝓝<|F x):=(by let W (x):=O.sqrt<|Mt.j A.ρ x;let p (x)(X:x∈Mt.V A.ρ):W x≠0:=(O.sqrt_pos.2 (Lo X (lr ..))).a9;refine⟨λx=>(W x)⁻¹•F x,(((Mt.m _).sqrt).continuousOn.inv₀ p).smul L,?_⟩;intro b x X e;let E:=aj (K:=A.K) s Z h (DK A X) e (H x X)<|l x X;rw[show row b.1 ((W x)⁻¹•F x)=(W x)⁻¹*row b.1 (F x) by unfold row;rw[n5];apply um rfl;intro i _;rw[tS,sE];ring];apply(E.cm _).congr;intro i;rw[Aw,Df _,sg];exact inv_mul_cancel_left₀ (p x X) _:∃Y,ContinuousOn Y (Mt.V A.ρ)/\Law A ν v Q Y)
end
section
open Polynomial
variable{A:Cu P G}{E:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->O[X]}{k:N}{m:O}{y:QF.c d}
def M ρ m h:={t:O|(t,m*t+h)∈Mt.V ρ}
def OnLines (A:Cu P G)k (u:Pt->QF.c d)y m:=∀x∈Mt.V A.ρ,∃q:O[X],q.natDegree<=k/\∀t∈M A.ρ m<|line m x,q.eval t=row y (u (t,m*t+line m x))
lemma Law.g(H:Law A E v Q u)(s:Sv P G U<|bV E)(Z:B.Rt)(h:J+1<=A.K)(j:rk P.A<=J)(g:P.Gen v) (K:∀ᶠ n in U,∀l,(Q n l).natDegree<=k)(l:Lv B D):OnLines A k u (vec D v l)<|Sl B D l:=by
 intro x X;let b:=(v l.1,B.Sl l.1,line (B.Sl l.1) x);let N:(kG P G A.K E v b).NeBot:=EI<|Uy s Z h j g (DK A X) l.2;let T:=M A.ρ b.2.1 b.2.2;let c:∀ᶠ i in ES B G A.K E,(Q i.1 i.2).natDegree<=k:=GX<|K.m λ_ t l _=>t l;let L (z:T):=H b (z.val,_) z.2 rfl;let A:=uB λt:T=>(leval t.1).comp (degreeLT O<|k+1).subtype;let⟨q,w⟩:=(uZ A).a2.mem_of_tendsto (g7.2 L)
 <|(c.fm ku).m λi h=>⟨⟨Q i.1 i.2,pG.2<|pE.tl<|by exact_mod_cast N0.lt_succ_iff.2 h⟩,rfl⟩;refine⟨q.1,?_,λt Y=>cF w ⟨t,Y⟩⟩;by_cases e:q.1=0;·simp[e]
 exact nL<|(pC e).2<|pG.1 q.2
lemma OnLines.t(H:OnLines A k u y m):Eb (Mt.V A.ρ) (k+1) y m u:=by
 intro s c z X;let v:Pt:=s•(1,m);let⟨p,B,L⟩:=H z X;refine⟨C c*p.comp (C z.1+C v.1*Polynomial.X),?_,λt T=>?_⟩;·compute_degree!;exact natDegree_comp_le.t<|(NM _<|by compute_degree!).t<|by simpa
 let x:=z+t•v;let e:(x.1,m*x.1+line m z)=x:=by ext<;>simp[x,v,line]<;>ring
 let h:=L x.1 (show (x.1,m*x.1+line m z)∈Mt.V A.ρ by rwa[e]);rw[e] at h;change c*row y (u x)=_;rw[<-h];simp[x,mc v.1]
end
variable{A:Cu P G}{T:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->cw O}{k:N}{m:O}{y:QF.c d}{W:c6 d->Bi}
lemma Fj(r m h):c3<|M r m h:=(Mt.g _).preimage zW
lemma Gj(E:∀x∈Mt.V A.ρ,∀j,u x j=V x (W j))(h t:O)(H:t∈M A.ρ m h):(Mt.line m h<|Mt.prj y W).eval t=row y (u (t,m*t+h)):=by rw[Mt.K,Mt.q,row];refine um rfl λj _=>?_;rw[E _ H j,V,q4];rfl
lemma Eu{p q:cw O}{s}(o:c3 s)(h:s.Nonempty)(e:∀t∈s,p.eval t=q.eval t):p=q:=let⟨_,X⟩:=h;p.eq_of_infinite_eval_eq q<|(infinite_of_mem_nhds _<|o.mem_nhds X).mono λ_ h=>e _ h
abbrev OnLines.g (H:OnLines A k u y m)E:=(by
 refine LQ (p:=0)<|((Mt.g _).a8<|by have:=A.iP;simpa[Mt.V] using So this).m ?_;intro x X;let⟨q,h,f⟩:=H x X;let L:(x.1,m*x.1+line m x)=x:=by simp[line]
 let p:=Mt.prj y W;let U:Mt.line m (line m x) p=q:=Eu (Fj _ _ _) ⟨x.1,show (x.1,m*x.1+line m x)∈Mt.V A.ρ by rwa[L]⟩ λz Z=>(Gj E _ z Z).t (f z Z).s;let b:=pJ<|nS h;rw[<-U,Mt.Yb] at b;let z:=Mt.K m (line m x) ((Mt.S m)^[k+1] p) x.1;rw[L,b,n9] at z;rw[eW,V,q4];exact z.s:(Mt.S m)^[k+1] (Mt.prj y W)=0)
lemma Law.exact(H:Law A T v Q u)(s:Sv P G U<|bV T)(Z:B.Rt)(h:J+1<=A.K)(j:rk P.A<=J)(g:P.Gen v) (q:∀ᶠ n in U,∀l,(Q n l).natDegree<=k) (C:f8 u<|Mt.V A.ρ)(R:B.RR D v)(p:B.pN D v) :∃W:c6 d->Bi,(∀l:Lv B D,(Mt.S<|B.Sl l.1)^[k+1] (Mt.prj (v l.1) W)=0)/\∀x∈Mt.V A.ρ,∀j,u x j=V x (W j):=by
 let F:=H.g s Z h j g q;let⟨W,U⟩:=(e P Z p R).p (uP k) (Mt.g _) (by
  let r:=A.ρ;have E:StarConvex O (0:Pt)<|Mt.V r:=by rintro⟨x,y⟩ h u v U V W;simp[Mt.V] at h⊢;nlinarith only[h,ML (zR:0<=x^2+y^2) (by nlinarith:v^2<=1)]
  exact(E.isPathConnected<|by simpa[Mt.V] using So A.iP).isConnected.isPreconnected) C<|λi=>(F i).t;exact⟨W,λl=>(F l).g U,U⟩
end RC.FR.Sw.Air
end
namespace RC.FR.Z3
open Z2 Mt
variable{E F:Type*}[j0 E][Module O E][Nc F][b5 O F][FD O F]
lemma Nr(T:E→ₗ[O] F)(A:c7 O E)(x:E):∃p∈A,∀z:O,∀y∈A,‖T<|z•(x-p)‖<=‖T<|z•(x-p)-y‖:=by
 let V:=A.map T;let⟨_,⟨p,P,rfl⟩,e⟩:=V.a2.exists_infDist_eq_dist zQ<|T x;use p,P;intro z y Y;by_cases Z:z=0;·simp[Z]
 let h:=e.ge.t<|Metric.infDist_le_dist_of_mem (y:=T<|p+z⁻¹•y) ⟨_,A.add_mem P<|A.smul_mem _ Y,rfl⟩;rw[DQ,DQ,<-Ms,<-Ms] at h;rw[show z•(x-p)-y=z•(x-(p+z⁻¹•y)) by simp_all[sub_sub,Ss,smul_inv_smul₀ Z],Mm,Mm,Ns,Ns];exact Y6 h<|Nn _
variable{Si T σ:Type*}[cP σ][cP T]{m h:T->O}{v:T->σ->O}{a:Si->F3->T}{X:Si->O×O}
def s:M T→ₗ[O]T×F3->O where
 toFun p i:=(p i.1).coeff i.2.val;map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp
def Far m h (v:T->σ->O)q:=∀p∈t m h v,1<=‖s<|q-p‖
lemma D(u:Inc a X m h)(w:∀j,(λi=>v i j)∈dw a m)(n:¬HP.Gf a X m h v):∃q:M T,Vad a X m q/\(∀i,BD 1<|q i)/\Far m h v q:=by
 unfold HP.Gf at n;push Not at n;let⟨f,g,k,H,N⟩:=n;let q (i):=qd (f i) (g i)<|k i;have Q (i):(q i).natDegree<=2:=(pa ..).t (by grind[Dg]);have U:q∉t m h v:=by rintro⟨G,D,e⟩;let⟨i,x,F⟩:=N G D;apply F;rw[<-K,e,YB]
 have L:Vad a X m q:=by simpa[Vad,q,YB,QS] using H
 let⟨p,P,h⟩:=Nr s (t m h v) q;let⟨z,B,i,j,V⟩:=Oz (q:=q-p) (λi=>(pL ..).t<|c0 (Q i)<|ID P i)<|nZ.2 λe=>U<|e▸P;exact⟨_,(L.u<|c u w P).s z,B,λx W=>Ln (V.ge.t<|j4 (s<|z•(q-p)) (i,j))<|h z x W⟩
abbrev Far.f{q}(H:Far m h v q)(D:∀i,(q i).natDegree<=2){p}P:=(by
 let h:=H p P;let⟨z,B,U⟩:=Oz (q:=q-p) (λi=>(pL _ _).t<|c0 (D i)<|ID P i)
  (λe=>by norm_num[e] at h);refine⟨z,?_,B,U⟩;let f:‖s<|z•(q-p)‖<=1:=(ni zo).2 λi=>(B i.1).2 _ zX;rw[Mm,Ns,O.a5] at f;exact(Lm zG h).t f:∃z:O,|z|<=1/\(∀i,BD 1<|(z•(q-p)) i)/\MV (z•(q-p)))
end RC.FR.Z3
section
open QF
namespace RC.FR.Sw
open Ay RD
variable{ι:Type*}{F:dA ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.W d}{w:Vw}{J K:N}
namespace Cu
variable(A:Cu P G)
def j (w:Vw)(i:A.ke w):Lv B D:=⟨i.1,A.lV i.2⟩
def Pg w (Q:Lv B D->cw O)i:=Q<|A.j w i
structure Bare(w:Vw)(v:B.W d)(Q:Lv B D->cw O):Prop where
 Bd:∀l,Z2.BD 1<|Q l
 VQ:KU (A.Kc w) (Sl B D) λe r=>(Q<|A.Kc w e r).eval (A.X w e).1
 fA:Z3.Far (A.m w) (A.h w) (A.e w v)<|A.Pg w Q
set_option maxHeartbeats 650000 in
lemma bq{Y:N->Vw}(V:B.RR D v) (p:∀ᶠ i in U,A.Pa (Y i) v):∃Q:N->Lv B D->cw O,∀ᶠ i in U,A.Bare (Y i) v<|Q i:=by
 let W:∀ᶠ i in U,∃Q,A.Bare (Y i) v Q:=by
  filter_upwards[p] with i n;let⟨q,u,b,F⟩:=Z3.D (A.inc _) (A.Pf _ V) n;let Q (l:Lv B D):=Z3.e (A.ke<|Y i) q l.1;refine⟨Q,?_,?_,?_⟩
  ·intro l;by_cases h:l.1∈A.ke (Y i);·grind[Z3.e]
   simp[Q,Z3.e,h,Z2.BD]
  ·intro e;let w (r):Q (A.Kc (Y i) e r)=q (A.l (Y i) e r):=Z3.x q<|A.l (Y i) e r;dsimp only;simp_rw[w];exact u e
  ·let h:A.Pg (Y i) Q=q:=cK<|Z3.x q;exact h.s▸F
 exact⟨λi=>sC<|A.Bare (Y i) v,W.m λ_ h=>sy h⟩
variable{g:N->N}{Q:N->Lv B D->cw O}
lemma Bg(s:Sv P G U<|bV g)(Z:B.Rt)(j:J+1<=A.K)(h:∀ᶠ n in U,A.Bare (bV g n) v<|Q n)(t:N){e:O}(E:0<e):Ny J<|λn q=>B.GN D (A.fld g Q n) q t e:=by
 let⟨y,Y,F⟩:=Qq A.ρ E;apply Ni<|aN (W:=λn=>A.lT<|bV g n) (A.WS s Z) J t;filter_upwards[h,(by
  let d:0<y/3:=zP;apply f2 (s.Cls A.K d)<|((TA.ai _).a1 UL).ev<|gm d;intro n h E p H u q x;let w:=bV g n;exact(Dt _ _ _).t ((aA (h p H)
   ((Dt _ _ _).t (aA ((kD P n x).t<|Ll E) ((dc ..).trans_le<|h u q)))).tq zO):Uq λn=>∀p∈(bV g n).l B A.K,∀u∈(bV g n).l B A.K,p.1∈Y9 u.1 (t+t)->dist ((bV g n).sit P p) ((bV g n).sit P u)<=y),(ET t).fm UL] with n V f T;intro q h a;let H (p:B.n)(m:p.1∈Y9 q t):p∈(bV g n).l B A.K:=by rw[mN];simp[bV];exact dt j T h m
 constructor
 ·intro p m c;rw[(by
   let w:=bV g n;by_cases o:w.sit P p∈Mt.V A.ρ
   ·let e:A.V w:=⟨p,A.Md (H p m) (by unfold Bw;change 0<A.ρ^2-(w.sit P p).1^2-(w.sit P p).2^2 at o;grind) (a p m) c⟩;let c:=O.sqrt<|Mt.j A.ρ<|w.sit P p;let E:A.fld g Q n p=c•λr=>(Q n<|A.Kc w e r).eval (A.X w e).1:=by funext r;rw[A.FL _];rfl
    rw[E,Mm];exact(cA _<|V.VQ e).t<|eN _
   rw[A.Zr o,eW]:DT (B.Sl∘B.rA p) (A.fld g Q n p)=0),Az];grind
 intro p u m w r L d;let l:=L▸d;let i:(⟨B.rA p r,d⟩:Lv B D)=⟨_,l⟩:=Subtype.ext L;rw[A.FL d,A.FL l,i];exact F _ (V.Bd _) _ _<|f p (H p m) u (H u w)<|mA m<|Bc.1 w
lemma BF(s:Sv P G U<|bV g)(Z:B.Rt)(H:J+2<=A.K)(q:∀ᶠ n in U,A.Bare (bV g n) v<|Q n)(u:B.eU D v)(K:N):∃C:O,0<C/\∃θ:Τ->c6 d->O,(∀x j,|θ x j|<=C)/\∀e:O,0<e->∀ᶠ x in Ty J,A.i g Q v K x (θ x) e:=by let⟨M,m,h⟩:=Zu A.ρ;let⟨C,c,l⟩:=u M m;refine⟨C,c,ck (λθ:Fin d->R=>∀j,|θ j|<=C) (λ_=>Az.trans_le c.le) (A.i g Q v K) (λ_ _ _ _ a b p h r l=>(b p h r l).trans a) ?_⟩;intro e E;refine nT<|λt=>l J (A.fld g Q) ?_ (λr _ a=>A.Bg s Z H q r a) (K*t) e E;filter_upwards[q] with n a;intro p r;unfold fld;split;exact h _ (a.Bd _) _;grind
end Cu
namespace Air
open Z2
lemma Ek{X:Type*}[b9 X]{K:cz X}{p:ι->X->Prop}(P:fT K)(h:∃ᶠ i in F,∃z∈K,p i z):∃z∈K,∃f:ι->X,∃l:dA ι,l.NeBot/\l<=F/\r4 f l (𝓝 z)/\∀ᶠ i in l,p i<|f i:=by let⟨U,u⟩:=exists_ultrafilter_iff.2<|frequently_iff_neBot.1 h;let⟨_,x,_⟩:=h.exists;let:dk X:=⟨x⟩;choose! f g e using λi (a:∃z∈K,p i z)=>a;let H:∀ᶠ i in U,∃z∈K,p i z:=(eventually_mem_set.2<|mem_principal_self _).fm<|u.t kz;let⟨a,A,T⟩:=P.bh (U.map f)<|H.m g;exact⟨a,A,f,U,kH,u.t ku,T,H.m e⟩
abbrev JC d:=Ft d×GM 1×O
def Jc (W:c6 d->Bi)(b:Ft d):=Mt.line b.2.1 b.2.2<|Mt.prj b.1 W
def Qf W L C ρ t b:=(cB (0:QF.c d) C×ˢ cB (0:O) L×ˢ cB (0:O) (1+ρ^2*(1+L^2)))×ˢ Set.univ×ˢ cB (0:O) 2∩{z:JC d|Z3.F z.1.2.1 z.1.2.2<=ρ^2-Z3.er L t/\b<=|pv z.2.1 z.2.2-(Jc W z.1).eval z.2.2|}
variable{A:Cu P G}{ν:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->cw O}{W:c6 d->Bi}{C b:O}
def Qe (_A:Cu P G)ν v (Q:N->Lv B D->cw O)i (z:JC d):=Gv P v ν i=z.1/\∀t,(Q i.1 i.2).eval t=pv z.2.1 t
lemma Law.s (H:Law A ν v Q u)(E:∀x∈Mt.V A.ρ,∀j,u x j=V x (W j))(p:0<b):¬∃ᶠ i in ES B G A.K ν,∃z∈Qf W L C A.ρ A.t b,Qe A ν v Q i z:=by
 intro N;let⟨z,Z,f,l,I,Y,F,J⟩:=Ek (by
  let h:c2<|λz:JC d=>Z3.F z.1.2.1 z.1.2.2:=by exact Continuous.div zW zW<|λ_=>zR
  let g:c2<|λz:JC d=>pv z.2.1 z.2.2:=(oa 1).cp g8;exact(((iB _ _).prod<|(iB _ _).prod<|iB _ _).prod<|j6.prod<|iB _ _).inter_right
  <|(kQ h Cc).inter<|kQ Cc (g.sub<|by unfold Jc;simp only[Mt.K,Mt.q];exact continuous_finsetSum _ λi _=>Continuous.mul zW<|(Mt.v<|W i).comp zW).abs) N;let r:=Z.2.1.tl<|fY _<|Z3.v L A.lnh;let g:Z3.d z.2.1=Jc W z.1:=by
  refine Eu (Fj _ _ _) (let m:=z.1.2.1;let h:=z.1.2.2;by let z:Pt:=(Nr m h,m*Nr m h+h);let e:=lL (z:=z) (m:=m) (h:=h) rfl;rw[sZ,g6 (by decide:2≠0),tB,b7] at e;let K:=e.trans_lt r;use z.1;change 0<A.ρ^2-z.1^2-z.2^2;unfold Bw at K;linarith) ?_;intro t T;rw[Z3.B,Jc,Gj E _ t T];let V:=(H z.1 (t,_) T rfl).a1<|le_inf Y<|sf.1<|F.ay.aK<|J.m λ_ h=>h.1.s;exact tU (((oa 1).aI (z.2.1,t)).cp<|F.aO.ay.a0 tendsto_const_nhds) V<|J.m λ_ h=>(h.2 t).s
 let w:=Z.2.2;rw[<-g,Z3.B,sZ,Az] at w;exact p.neG w
variable{k:N}
set_option maxHeartbeats 850000 in
lemma Gx(s:∀ᶠ n in U,A.g<|bV ν n) (F:∀ᶠ n in U,A.Bare (bV ν n) v<|Q n) (R:B.RR D v)(H:∀l:Lv B D,(Mt.S<|B.Sl l.1)^[3] (Mt.prj (v l.1) W)=0) (M:0<C)(X:∀l j,|v l j|<=C)(y:0<b)(Y:Z3.Bf A.t b):∃ᶠ i in ES B G A.K ν,∃z∈Qf W L C A.ρ A.t<|Z3.trn L a b,Qe A ν v Q i z:=by
 let hL:=zL.te (S.p 0).k;let f:=A.dny;refine Cd.2 ⟨A.c,A.dny,?_⟩;apply f2 s F;intro n u J;let w:=bV ν n;let q:=A.Pg w<|Q n;let p (i:A.ke w):=Jc W<|Gv P v ν (n,A.j w i);have e:p∈Z3.t (A.m w) (A.h w) (A.e w v):=⟨W,λi=>H<|A.j w i,λ_=>rfl⟩;have Z:Z3.Vad (A.l w) (A.X w) (A.m w) q:=J.VQ;obtain⟨z,K,k,g⟩:=J.fA.f (λi=>(J.Bd<|A.j w i).1) e;let r:=(Z.u<|Z3.c (A.inc _) (A.Pf w R) e).s z;obtain⟨V,I,o⟩:=A.Ou u y Y r k g;refine⟨V.image<|A.j w,?_,?_⟩
 ·have d:IJ<|A.j w:=λi j h=>qy<|cA (λl:Lv B D=>l.1) h;rw[n3 _ d];exact I
 intro l hl;obtain⟨i,hi,rfl⟩:=mi.1 hl;obtain⟨T,h₂,_⟩:=A.s.1 i.2;obtain⟨hr,x,hx,E⟩:=o i hi;let m:=A.j w i;let c:=J.Bd m;refine⟨MP.2 T,(Gv P v ν (n,m),c.p,x),⟨⟨⟨?_,?_,?_⟩,MU _,?_⟩,hr,?_⟩,rfl,λt=>(c.eval t).s⟩
 ·rw[Mb,dz,ni M.le];exact λj=>X i.1 j
 ·rw[Mb,dz,O.a5];exact B.sB _
 ·rw[Mb,dz,O.a5];exact Z3.G (B.sB _) (A.s.1 i.2).2.1
 ·rwa[Mb,dz,O.a5]
 ·rw[c.eval];rw[tS,tX,pP,sE,pM,Am] at E;exact E.t<|ML (AN _) K
lemma r(A:Cu P G)(s:Sv P G U<|bV ν)(u:B.Rh G)(Z:B.Rt)(w:P.Gen v)(z:B.pN D v)(p:B.RR D v) (j:rk P.A<=J)(a:J+2<=A.K)(r:B.eU D v) (d:∀ᶠ n in U,A.g<|bV ν n):∀ᶠ n in U,¬A.Pa (bV ν n) v:=qg.2<|λl=>let⟨Q,q⟩:=A.bq p l;let⟨C,L,θ,t,f⟩:=A.BF s Z a q r 1;let H (x):=pe s x (q.m λ_ h=>h.Bd) f;let⟨Y,y,T⟩:=KO A Z u z p w s j L t λx _=>⟨_,H x⟩;let⟨F,m,V⟩:=Zd A j s Z (λx _=>H x) y T;let⟨W,R,E⟩:=V.exact (k:=2) s Z (show J+1<=A.K from zX) j w (q.m λ_ h l=>(h.Bd l).1) m p z;let⟨c,X,K⟩:=w.Bd;let⟨b,e,g⟩:=Z3.T A.lnh;V.s E (Z3.g (zL.te (S.p 0).k) (S.p 0).pos e)<|Gx d q p R X K e g
end RC.FR.Sw.Air
end
namespace RC.FR.Sw
open Ay RD
variable{ι:Type*}{F:dA ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Z1}{G:Sh D.T}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.W d}{w:Vw}{J K:N}{ν:N->N}
namespace Cu
variable(A:Cu P G)
open Air QF in
set_option maxHeartbeats 550000 in
lemma Wx (jj:rk P.A+1<=A.K)(s:Sv P G U<|bV ν) (Z:B.Rt) (hv:P.Gen v) (hc:P.J){p:B.n}(hp:B.Se D p) {O:cz<|c6 3->Ft d}(hu:c3 O) (ho:P.f v∘B.rA p∈O):∃(M C:N)(e:R),0<e/\∀ᶠ n in U,∃(W:FS B.n)(I:FS B.J),I⊆A.ke (bV ν n)/\#I<=C*n/\(∀b∈W,∀r,B.rA b r∈I)/\ MY I B.Sl P.m M/\e*(n:R)^2<=#W/\∀b∈W,b∈A.V (bV ν n)/\P.f v∘B.rA b∈O:=by
  let⟨E,e,t⟩:=Metric.isOpen_iff.1 hu _ ho;let f:=bm (P.f v∘B.rA p) E;let u:=λb:B.n=>if B.Se D b then f<|P.f v∘B.rA b else 0;let⟨c,T,Q⟩:=hv.T f (CB ..);let Y:0<c:=Q (λ_=>LX ..) p hp<|bZ _ e;let⟨d,H,g⟩:=Metric.eventually_nhds_iff.1<|(show Continuous Bw by unfold Bw;fun_prop).continuousAt.eventually<|gt_mem_nhds (show Bw 0<1 by norm_num[Bw]);let⟨S,hγ,K⟩:Tk B (rk P.A+1)<|λn b=>Bw ((bV ν n).sit P b)<A.ρ^2/\0<u b:=by let:(Bq (rk P.A) P 0).NeBot:=EI<|Fll P le_rfl (by simp);apply Hk;apply(((trn s (rk P.A) 0 H).and<|(Kt T Y).fm inf_le_left).frequently.filter_mono inf_le_left).mono;rintro i⟨m,p,h,t⟩;exact⟨p,h,(g (m p h).1).te A.lo,t⟩
  let α:=S/4;let L:0<α:=zR;let⟨N,hm⟩:=hc A.K _ L;let⟨C,hC⟩:=A.ft s Z;let⟨M,H⟩:=g3<|(C:R0)*C*N/α;let g:(0:ℝ)<M:=lt_of_le_of_lt zR H;refine⟨M,C,α,L,?_⟩;filter_upwards[K,hm,hC,s.pos,(A.WS s Z).ev<|gm L] with n hn hm' hC' hn' hl;let⟨F,hcard,f⟩:=hn;let w:=bV ν n;let Z₀:=A.lT w;let V:=F\Z₀;have hV b (h:b∈V):b∈A.V w/\P.f v∘B.rA b∈O:=by let⟨k,d⟩:=Finset.mem_sdiff.1 h;let⟨oo,l,m⟩:=f b k;let q:B.Se D b:=zP;rw[show u b=_ from ip q] at m;exact⟨A.Md (mN.2<|bx (nM _ jj) oo) l d q,t<|Metric.mem_ball.2<|bP.1 m⟩
  let⟨E,hE,hE'⟩:=hm';let I:=A.ke w;let F₁ l:=I.filter λk=>B.Sl k=B.Sl l/\P.m k=P.m l;let Ok (p:B.n):=∀i,#(F₁<|B.rA p i)<=M;let X:=(V\E).filter λp=>¬Ok p;let f p (a:p∈X):=n1.1 (mf.1 a).1;let J (p:B.n)(l:B.J):=(P.X p).2=B.Sl l*(P.X p).1+P.m l;let R p (z:B.J×B.J):=J p z.1/\J p z.2/\B.Sl z.1≠B.Sl z.2;have B':#X*M<=#I*#I*N:=by
   rw[<-Pr];apply k5 R
   ·intro p a;obtain⟨i,u⟩:=sL.1 (mf.1 a).2;let⟨j,h⟩:=(show∀i:c6 3,∃j,i≠j by decide) i;refine (lg u).t<|cO (λl=>(l,B.rA p j)) ?_<|λ_ _ _ _ q=>(wF q).1;intro l d;let⟨oo,m,k⟩:=mf.1 d;refine (nQ R).2 ⟨mP.2 ⟨oo,(A.T.1 (hV p (f p a).1).1).2.2.2 j⟩,?_,P.inc p j,?_⟩;·change J p l;unfold J;rw[m,k];exact P.inc p i
    change B.Sl l≠B.Sl (B.rA p j);rw[m];exact (P.bw.l p).ne h
   intro z _;rcases (X.bipartiteBelow R z).al with l|⟨p,hp⟩;·simp[l]
   let⟨a,x,y,v⟩:=(nO R).1 hp;let c:=A.T.1 (hV p (f p a).1).1;have hb:p.1∈Y9 w.q (A.K*w.R):=mN.1 c.1;apply hE' p c.2.1 hb (f p a).2;intro q hq;let⟨_,i,j,_⟩:=(nO R).1 hq;unfold J at*;apply pV<;>grind
  let iz:#I<=C*n:=hC';have ex:(#X:R0)<=S/4*(n:R0)^2:=by
   apply lu _ g;have k:(#X:R0)*M<=(C*n:R0)*(C*n)*N:=by exact_mod_cast B'.t<|nM _<|ur iz iz
   nlinarith only[k,Y7 ((Di (zR:0<S/4)).1 H).le<|Sn (n:R0)]
  let W:=(V\E)\X;let T:=I.filter λl=>#(F₁ l)<=M;refine⟨W,T,fu ..,(Cl (fu ..)).t iz,?_,?_,?_,λb h=>hV b (n1.1 (n1.1 h).1).1⟩
  ·intro b h r;let⟨i,j⟩:=n1.1 h;exact mf.2 ⟨(A.T.1 (hV b (n1.1 i).1).1).2.2.2 r,(of_not_not λu=>j<|mf.2 ⟨i,u⟩:Ok b) r⟩
  ·intro i hi;exact Ln (Cl<|λl u=>let⟨c,k⟩:=mf.1 u;mf.2 ⟨(mf.1 c).1,k⟩) (mf.1 hi).2
  ·have b:(#F:R0)<=#W+(#X:R0)+#E+#Z₀:=by exact_mod_cast zP
   change (#Z₀:R0)/(n:R0)^2<α at hl;have h:0<n:=hn';unfold α at*;linarith only[b,hcard,hE,ex,(Di (zR:0<(n:R0)^2)).1 hl]
include A in
abbrev WQ jj (s:Sv P G U<|bV ν)Z hv hc (hs:Ha D v)(hr:B.RR D v):=(by
  intro p _ V e t;by_contra S;let⟨j,a⟩:=hs;let T:={z:c6 3->Ft d|(∃i,B.Se D i/\z=P.f v∘B.rA i)/\z∈QX p t};let m:T.Nonempty:=⟨_,⟨e.1,e.2,rfl⟩,S⟩;let x (r:c6 3)(z:c6 3->Ft d):=(z r).1;let X (r):c2<|x r:=(nt r).fst;let E (z)(hz:z∈T):Net.Trp p j (x 0 z) (x 1 z)<|x 2 z:=by
    obtain⟨⟨i,c,rfl⟩,hz⟩:=hz;let y:=v∘B.rA i;let h (r):y r j=(B.Sl∘B.rA i) r:=a _<|P.goo.s c r;let F:IJ<|λr=>y r j:=by rw[show(λr=>y r j)=B.Sl∘B.rA i from cK h];exact P.bw.l _
    let f (r):qO (y r) p=0:=V ⟨_,P.goo.s c r⟩;refine⟨F.ne (by decide:(0:Fin 3)≠1),F.ne (by decide:(1:Fin 3)≠2),F.ne (by decide:(2:Fin 3)≠0),f 0,f 1,f 2,?_,t,hz⟩;change y 2=Net.line (y 0) (y 1) (Net.EH j (y 0) (y 1)<|y 2);unfold Net.EH;rw[h,h,h];exact cK λk=>dJ (hr i c k)<|(P.bw.l i).ne zB
  obtain⟨O,o,⟨z,⟨⟨i,c,rfl⟩,hz⟩,L⟩,H,hH,l,r,hl,Y⟩:=Net.c m (X 0) (X 1) (X 2) E;let⟨M,C,ε,hε,hw⟩:=A.Wx jj s Z hv hc c ((show c3<|QX p t by exact j7 ((q0 p).cp<|by unfold jn;fun_prop) Cc).inter o) ⟨hz,L⟩;let⟨N,hN⟩:=ZI (Net.Pd<|c6 d) l M C ε hε;let⟨n,hW,q⟩:=(hw.a4<|(ET N).fm UL).ah;let⟨W,I,z,hI,K,hm,hw',hf⟩:=hW;let w:=bV ν n;let⟨u,L,J⟩:=Net.r I P.m hH;let g (i:B.J):=(v i,u*P.m i);apply(not_lt_of_ge hw');apply hN n q P.bw W I P.m g r hI K hm _ hl
  .intro b q;let Q:=A.Ke w ⟨b,(hf b q).1⟩;let h (k):v (B.rA b k) j=(B.Sl∘B.rA b) k:=a _<|P.goo.s Q k;refine Y _ ⟨⟨⟨_,Q,rfl⟩,(hf b q).2.1⟩,(hf b q).2.2⟩ _ (J _<|K b q 0) _ (J _<|K b q 1) _ (J _<|K b q 2) ?_;let hx':=dJ (rI.1 (Wf _ _ _ _ P.inc) b)<|(P.bw.l b).ne zB;change u*(P.m∘B.rA b) 2=u*(P.m∘B.rA b) 0+Net.EH j (v<|B.rA b 0) (v<|B.rA b 1) (v<|B.rA b 2)*(u*(P.m∘B.rA b) 1-u*(P.m∘B.rA b) 0);unfold Net.EH;rw[h,h,h,hx'];ring
  .intro i li k lk h;refine⟨?_,Ul L<|cA pQ h⟩;rw[<-a _<|A.lV<|z li,<-a _<|A.lV<|z lk];exact cF (cA pY h) j:Slope.KL (vR P) (vec D v) 6)
open Air
lemma WN(C:rk P.A+1<=A.K)(s:Sv P G U<|bV ν)(Z:B.Rt)(q:P.Gen v):Uq λi=>tn (vec D v) (A.Wn<|bV ν i)<|(bV ν i).h P:=by
 apply sb;intro l t w e E;let X:‖((0,t):Pt)‖<3:=by rw[p6,norm_zero,O.a5];exact kx zR<|by linarith
 let H:=Uy s Z C i9 q X l.2;simp only[line,tB,Sz] at H;let⟨c,p,U⟩:=Cd.1<|kO.1 H _<|r2 (qx _ E)<|show∀ᶠ z:Ft d in Y5 (v l.1,B.Sl l.1,t),|z.2.2|<1 from ((g8.snd.abs).aI _).ev<|gm w;apply f3 U ((A.Vd s).ev<|gm p) s.pos;intro n Q h N;let⟨V,u,W⟩:=Q;let⟨i,I,M⟩:∃i∈V,i.1∉A.rv (bV ν n):=by by_contra! R;exact ((Di zR).1 h).neG<|u.t<|CL.2<|cO _ R qB.injOn
 let⟨a,g,b⟩:=W i I;let h:=(Gv P v ν (n,i)).2.2;let T:dU (B.Sl i.1) h<1:=(Uw (z:=(0,h))<|by simp).tl (by simp[Bw];change|h|<1 at b;nlinarith);let f:=qr.1 g;rw[pR,pR,de] at f;exact⟨i,A.MW.2<|A.s.2 ⟨MP.1 a,T.te A.lo,M⟩,(kR.1 f).1,(kR.1 (kR.1 f).2).2⟩
variable(h:tn (vec D v) (A.Wn w)<|w.h P)(b:Slope.KL (vR P) (vec D v) 6)
include h b
lemma x(s:Ha D v)(r:B.RR D v)(W:A.g w):HP.Hull (A.l w) (A.m w) (A.h w)<|A.e w v:=by
 let⟨j,J⟩:=s;refine⟨A.Ud W,λe=>P.bw.l e.1,A.Pf _ r,⟨j,λl=>(J l.1<|A.lV l.2).s⟩,?_⟩;intro f g k H G K z;obtain⟨p,Q,rfl⟩:=mE.1 H;obtain⟨q,u,rfl⟩:=mE.1 G;obtain⟨r,U,rfl⟩:=mE.1 K;let F (a:cC (c6 d) R)(i:Lv B D):=qO (vec D v i) a;let L (a:cC (c6 d) R)(g:a.totalDegree<=6)(Z:F a=0):(λi=>qO (Slope.Ex (A.l w) (A.e w v) i) a)=0:=by
  funext i;rcases i with l|⟨e,t⟩;·exact cF Z<|A.j w l
  ·exact b a g (cF Z) ⟨e.1,A.Ke w e⟩ t
 let⟨V,Y,X⟩:=h (F p) (F q) (F r) (mE.2 ⟨p,Q,rfl⟩) (mE.2 ⟨q,u,rfl⟩) (mE.2 ⟨r,U,rfl⟩)<|λi T=>z ⟨i.1,A.MW.1 T⟩;exact⟨L p Q V,L q u Y,L r U X⟩
end Cu
variable{g:N->N}{Q:N->Lv B D->RP}{C:O}{k:N}
namespace Cu
variable(A:Cu P G)
abbrev wins jj (s:Sv P G U<|bV g)Z (V:P.Gen v)c k r (T:∀ᶠ n in U,A.g<|bV g n)(F:∀ᶠ n in U,¬A.Pa (bV g n) v):=(by let⟨M,C,e,E,j⟩:=A.Wx jj s Z V c (p:=B.center) P.goo.m zB<|MU _;let K:=A.WQ jj s Z V c k r;obtain⟨n,Q,f,h,H,u,z⟩:=(T.a4<|F.a4<|(A.WN jj s Z V).a4<|s.g.a4<|s.pos.a4 j).ah;let⟨W,I,_,i,a,m,q,t⟩:=z;change 0<n at u;let⟨b,l⟩:=kT.1<|uw.1<|Lo zR q;let _:dk<|A.V<|bV g n:=⟨⟨b,(t b l).1⟩⟩;let w:=bV g n;intro C;let J:=A.x h K k r Q;let p:=sn f;let⟨x,y,z,Q,U⟩:=C (A.bw w H s.c.G) (A.inc w) (J.G (A.inc w) p)<|A.Ud Q;exact J.f p _ _ _ Q U:WI S)
end Cu
lemma o(h:B.Rh G)(H:P.Gm)(T:P.J)(V:P.Gen v)(j:B.pN D v)(W:B.RR D v)(m:Ha D v)(r:B.eU D v):WI S:=by let⟨Z⟩:=P.goo.r;let⟨z,s⟩:=Zw h H;let J:=rk P.A;let⟨A,hA,b⟩:=s.V Z (xL _<|J+2) (LX ..);let a:J+2<=A.K:=zP;let t:J+1<=A.K:=zX;grind[A.wins t s Z V T m W b,Air.r A s h Z V j W _ a r b]
end Sw
open Ay
lemma wins{L a d}(S:PH L a d):WI S:=by let⟨D⟩:=S.kq;let⟨G⟩:Nonempty<|Sh D.T:=(by choose m u using λj=>((D.u.p.V.and D.u.m.V).and<|(D.k.p.V.and D.k.m.V).and<|D.nw.V.and D.ki.V) j _<|pow_pos (DY j) 2;let P (k):=(eF<|fi k).2 λj _=>u j k;let⟨q,H,v⟩:=sw (λk n=>∀j≤k,Fq (FU D.T j (m j) k n)<=Dy j^2) P;exact⟨⟨m,q,H,λj=>f2 v (H.ev<|ET j)<|λn hn hj=>by tauto⟩⟩);let⟨_,B,v,h,r⟩:=RD.Wj G;let⟨P,g,p⟩:=h.t.H;exact Sw.o h.t.rh g p (P.md h.md) h.spn h.c h.Sl r
end RC.FR
end
theorem OMA.solution:type_of%@Erdos104.erdos_104:=RC.FR.DJ RC.FR.wins
